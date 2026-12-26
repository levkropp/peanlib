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
z
s 4
s 5
s 6
v n7
* 7 8
= 3 9
bot
imp 10 11
all 12
imp 13 11
v n1
s 15
+ 16 2
v n10
* 1 18
s 19
= 17 20
imp 21 11
all 22
imp 23 11
v n11
* 2 20
+ 26 15
= 25 27
imp 28 11
all 29
imp 30 11
imp 31 11
imp 24 32
imp 33 11
v n8
* 1 35
s 36
= 17 37
imp 38 11
all 39
imp 40 11
v n9
* 2 37
+ 43 15
= 42 44
imp 45 11
all 46
imp 47 11
imp 48 11
imp 41 49
imp 50 11
imp 34 51
imp 14 52
all 53
all 54
v n4
s 56
+ 57 2
v n5
= 58 59
imp 60 11
all 61
imp 62 11
v n3
s 64
+ 65 2
* 7 56
s 67
* 68 35
s 69
= 66 70
imp 71 11
all 72
imp 73 11
* 2 70
+ 75 64
= 42 76
imp 77 11
all 78
imp 79 11
imp 80 11
imp 74 81
imp 82 11
+ 67 5
s 84
* 85 35
s 86
= 3 87
imp 88 11
all 89
imp 90 11
* 2 87
+ 92 0
= 42 93
imp 94 11
all 95
imp 96 11
imp 97 11
imp 91 98
imp 99 11
+ 67 6
s 101
* 102 35
s 103
= 17 104
imp 105 11
all 106
imp 107 11
* 2 104
+ 109 15
= 42 110
imp 111 11
all 112
imp 113 11
imp 114 11
imp 108 115
imp 116 11
imp 117 11
imp 100 118
imp 119 11
imp 120 11
imp 83 121
imp 122 11
v n6
* 68 124
s 125
= 66 126
imp 127 11
all 128
imp 129 11
* 2 126
+ 131 64
= 8 132
imp 133 11
all 134
imp 135 11
imp 136 11
imp 130 137
imp 138 11
* 85 124
s 140
= 3 141
imp 142 11
all 143
imp 144 11
* 2 141
+ 146 0
= 8 147
imp 148 11
all 149
imp 150 11
imp 151 11
imp 145 152
imp 153 11
* 102 124
s 155
= 17 156
imp 157 11
all 158
imp 159 11
* 2 156
+ 161 15
= 8 162
imp 163 11
all 164
imp 165 11
imp 166 11
imp 160 167
imp 168 11
imp 169 11
imp 154 170
imp 171 11
imp 172 11
imp 139 173
imp 174 11
imp 123 175
imp 63 176
imp 55 177
all 178
all 179
all 180
all 181
all 182
all 183
all 184
all 185
all 186
imp 175 123
imp 63 188
imp 55 189
all 190
all 191
all 192
all 193
all 194
all 195
all 196
all 197
all 198
* 7 35
= 3 200
imp 201 11
all 202
imp 203 11
* 1 42
s 205
= 17 206
imp 207 11
all 208
imp 209 11
* 2 206
+ 211 15
= 18 212
imp 213 11
all 214
imp 215 11
imp 216 11
imp 210 217
imp 218 11
* 1 64
s 220
= 17 221
imp 222 11
all 223
imp 224 11
* 2 221
+ 226 15
= 56 227
imp 228 11
all 229
imp 230 11
imp 231 11
imp 225 232
imp 233 11
imp 219 234
imp 204 235
all 236
all 237
s 59
+ 239 2
* 7 124
s 241
* 242 15
s 243
= 240 244
imp 245 11
all 246
imp 247 11
* 2 244
+ 249 59
= 0 250
imp 251 11
all 252
imp 253 11
imp 254 11
imp 248 255
imp 256 11
+ 241 5
s 258
* 259 15
s 260
= 58 261
imp 262 11
all 263
imp 264 11
* 2 261
+ 266 56
= 0 267
imp 268 11
all 269
imp 270 11
imp 271 11
imp 265 272
imp 273 11
+ 241 6
s 275
* 276 15
s 277
= 66 278
imp 279 11
all 280
imp 281 11
* 2 278
+ 283 64
= 0 284
imp 285 11
all 286
imp 287 11
imp 288 11
imp 282 289
imp 290 11
imp 291 11
imp 274 292
imp 293 11
imp 294 11
imp 257 295
imp 296 11
imp 297 11
imp 238 298
imp 299 11
imp 300 11
all 301
imp 302 11
imp 303 11
all 304
imp 305 11
all 306
all 307
all 308
all 309
all 310
all 311
* 1 25
s 313
= 17 314
imp 315 11
all 316
imp 317 11
v n12
* 2 314
+ 320 15
= 319 321
imp 322 11
all 323
imp 324 11
imp 325 11
imp 318 326
imp 327 11
+ 200 0
s 329
* 330 42
s 331
= 17 332
imp 333 11
all 334
imp 335 11
* 2 332
+ 337 15
= 18 338
imp 339 11
all 340
imp 341 11
imp 342 11
imp 336 343
imp 344 11
imp 328 345
imp 14 346
all 347
all 348
* 68 42
s 350
= 66 351
imp 352 11
all 353
imp 354 11
* 2 351
+ 356 64
= 18 357
imp 358 11
all 359
imp 360 11
imp 361 11
imp 355 362
imp 363 11
* 85 42
s 365
= 3 366
imp 367 11
all 368
imp 369 11
* 2 366
+ 371 0
= 18 372
imp 373 11
all 374
imp 375 11
imp 376 11
imp 370 377
imp 378 11
* 102 42
s 380
= 17 381
imp 382 11
all 383
imp 384 11
* 2 381
+ 386 15
= 18 387
imp 388 11
all 389
imp 390 11
imp 391 11
imp 385 392
imp 393 11
imp 394 11
imp 379 395
imp 396 11
imp 397 11
imp 364 398
imp 399 11
+ 124 56
* 7 401
s 402
* 403 8
s 404
= 66 405
imp 406 11
all 407
imp 408 11
* 2 405
+ 410 64
= 35 411
imp 412 11
all 413
imp 414 11
imp 415 11
imp 409 416
imp 417 11
+ 402 5
s 419
* 420 8
s 421
= 3 422
imp 423 11
all 424
imp 425 11
* 2 422
+ 427 0
= 35 428
imp 429 11
all 430
imp 431 11
imp 432 11
imp 426 433
imp 434 11
+ 402 6
s 436
* 437 8
s 438
= 17 439
imp 440 11
all 441
imp 442 11
* 2 439
+ 444 15
= 35 445
imp 446 11
all 447
imp 448 11
imp 449 11
imp 443 450
imp 451 11
imp 452 11
imp 435 453
imp 454 11
imp 455 11
imp 418 456
imp 457 11
imp 400 458
imp 63 459
imp 349 460
all 461
all 462
all 463
all 464
all 465
all 466
all 467
all 468
all 469
all 470
imp 458 400
imp 63 472
imp 349 473
all 474
all 475
all 476
all 477
all 478
all 479
all 480
all 481
all 482
all 483
s 124
+ 485 2
s 9
* 487 35
s 488
= 486 489
imp 490 11
all 491
imp 492 11
* 2 489
+ 494 124
= 42 495
imp 496 11
all 497
imp 498 11
imp 499 11
imp 493 500
imp 501 11
+ 9 5
s 503
* 504 35
s 505
= 240 506
imp 507 11
all 508
imp 509 11
* 2 506
+ 511 59
= 42 512
imp 513 11
all 514
imp 515 11
imp 516 11
imp 510 517
imp 518 11
+ 9 6
s 520
* 521 35
s 522
= 58 523
imp 524 11
all 525
imp 526 11
* 2 523
+ 528 56
= 42 529
imp 530 11
all 531
imp 532 11
imp 533 11
imp 527 534
imp 535 11
imp 536 11
imp 519 537
imp 538 11
imp 539 11
imp 502 540
imp 541 11
= 66 489
imp 543 11
all 544
imp 545 11
+ 494 64
= 42 547
imp 548 11
all 549
imp 550 11
imp 551 11
imp 546 552
imp 553 11
= 3 506
imp 555 11
all 556
imp 557 11
+ 511 0
= 42 559
imp 560 11
all 561
imp 562 11
imp 563 11
imp 558 564
imp 565 11
= 17 523
imp 567 11
all 568
imp 569 11
+ 528 15
= 42 571
imp 572 11
all 573
imp 574 11
imp 575 11
imp 570 576
imp 577 11
imp 578 11
imp 566 579
imp 580 11
imp 581 11
imp 554 582
imp 583 11
= 59 0
= 56 15
= 64 2
imp 587 11
imp 586 588
imp 589 11
imp 590 11
imp 585 591
imp 592 11
imp 584 593
imp 542 594
all 595
all 596
all 597
all 598
all 599
all 600
all 601
all 602
all 603
imp 604 11
imp 484 605
imp 606 11
imp 607 11
imp 471 608
imp 609 11
imp 610 11
imp 312 611
imp 612 11
imp 613 11
imp 199 614
imp 615 11
imp 616 11
imp 187 617
imp 618 11"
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
* 168 739
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n10
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 264
imp 683 790
all 791
all 792
+ 512 17
s 794
* 795 112
s 796
= 7 797
imp 798 89
all 799
imp 800 89
* 1 797
+ 802 5
= 127 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 801 808
imp 809 89
imp 699 810
imp 511 811
all 812
all 813
imp 814 89
imp 793 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
all 823
all 824
all 825
all 826
all 827
all 828
s 51
s 830
* 831 519
= 169 832
imp 833 89
all 834
imp 835 89
* 168 780
s 837
= 7 838
imp 839 89
all 840
imp 841 89
v n11
* 1 838
+ 844 5
= 843 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 842 850
imp 851 89
imp 852 748
imp 836 853
all 854
all 855
= 562 364
imp 857 89
all 858
imp 859 89
* 831 127
s 861
* 862 512
s 863
= 665 864
imp 865 89
all 866
imp 867 89
* 1 864
+ 869 112
= 519 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 868 875
imp 876 89
+ 861 51
s 878
* 879 512
s 880
= 169 881
imp 882 89
all 883
imp 884 89
* 1 881
+ 886 17
= 519 887
imp 888 89
all 889
imp 890 89
imp 891 89
imp 885 892
imp 893 89
+ 861 830
s 895
* 896 512
s 897
= 7 898
imp 899 89
all 900
imp 901 89
* 1 898
+ 903 5
= 519 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 902 909
imp 910 89
imp 911 89
imp 894 912
imp 913 89
imp 914 89
imp 877 915
imp 916 89
* 862 690
s 918
= 665 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 112
= 739 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
* 879 690
s 933
= 169 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 17
= 739 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
* 896 690
s 948
= 7 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 5
= 739 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 89
imp 947 963
imp 964 89
imp 965 89
imp 932 966
imp 967 89
imp 917 968
imp 860 969
imp 856 970
all 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
all 979
* 831 690
= 169 981
imp 982 89
all 983
imp 984 89
imp 985 790
all 986
all 987
+ 563 1
* 831 512
s 990
* 991 5
s 992
= 989 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 364
= 17 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
+ 990 51
s 1007
* 1008 5
s 1009
= 562 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 127
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
+ 990 830
s 1024
* 1025 5
s 1026
= 665 1027
imp 1028 89
all 1029
imp 1030 89
* 1 1027
+ 1032 112
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1031 1038
imp 1039 89
imp 1040 89
imp 1023 1041
imp 1042 89
imp 1043 89
imp 1006 1044
imp 1045 89
imp 1046 89
imp 988 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
all 1055
all 1056
all 1057
all 1058
all 1059
all 1060
* 168 843
s 1062
= 7 1063
imp 1064 89
all 1065
imp 1066 89
v n12
* 1 1063
+ 1069 5
= 1068 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1067 1075
imp 1076 89
+ 981 17
s 1078
* 1079 739
s 1080
= 7 1081
imp 1082 89
all 1083
imp 1084 89
* 1 1081
+ 1086 5
= 780 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1085 1092
imp 1093 89
imp 1077 1094
imp 836 1095
all 1096
all 1097
* 862 739
s 1099
= 665 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 112
= 780 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
* 879 739
s 1114
= 169 1115
imp 1116 89
all 1117
imp 1118 89
* 1 1115
+ 1120 17
= 780 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1119 1126
imp 1127 89
* 896 739
s 1129
= 7 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 5
= 780 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
imp 1143 89
imp 1128 1144
imp 1145 89
imp 1146 89
imp 1113 1147
imp 1148 89
+ 512 127
* 831 1150
s 1151
* 1152 519
s 1153
= 665 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 112
= 690 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
+ 1151 51
s 1168
* 1169 519
s 1170
= 169 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 17
= 690 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
+ 1151 830
s 1185
* 1186 519
s 1187
= 7 1188
imp 1189 89
all 1190
imp 1191 89
* 1 1188
+ 1193 5
= 690 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1192 1199
imp 1200 89
imp 1201 89
imp 1184 1202
imp 1203 89
imp 1204 89
imp 1167 1205
imp 1206 89
imp 1149 1207
imp 860 1208
imp 1098 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
imp 1207 1149
imp 860 1221
imp 1098 1222
all 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
all 1230
all 1231
all 1232
s 512
+ 1234 1
s 832
* 1236 690
s 1237
= 1235 1238
imp 1239 89
all 1240
imp 1241 89
* 1 1238
+ 1243 512
= 739 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1242 1249
imp 1250 89
+ 832 51
s 1252
* 1253 690
s 1254
= 989 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 364
= 739 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
+ 832 830
s 1269
* 1270 690
s 1271
= 562 1272
imp 1273 89
all 1274
imp 1275 89
* 1 1272
+ 1277 127
= 739 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1276 1283
imp 1284 89
imp 1285 89
imp 1268 1286
imp 1287 89
imp 1288 89
imp 1251 1289
imp 1290 89
= 665 1238
imp 1292 89
all 1293
imp 1294 89
+ 1243 112
= 739 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1295 1301
imp 1302 89
= 169 1255
imp 1304 89
all 1305
imp 1306 89
+ 1260 17
= 739 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1307 1313
imp 1314 89
= 7 1272
imp 1316 89
all 1317
imp 1318 89
+ 1277 5
= 739 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
imp 1327 89
imp 1315 1328
imp 1329 89
imp 1330 89
imp 1303 1331
imp 1332 89
= 364 17
= 127 5
= 112 1
imp 1336 89
imp 1335 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
imp 1333 1342
imp 1291 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
all 1351
all 1352
imp 1353 89
imp 1233 1354
imp 1355 89
imp 1356 89
imp 1220 1357
imp 1358 89
imp 1359 89
imp 1061 1360
imp 1361 89
imp 1362 89
imp 980 1363
imp 1364 89
imp 968 917
imp 860 1366
imp 856 1367
all 1368
all 1369
all 1370
all 1371
all 1372
all 1373
all 1374
all 1375
all 1376
hyp
+ 862 1
* 831 364
= 1379 1380
imp 1381 89
all 1382
imp 1383 89
s 1380
+ 1385 1
= 1386 990
imp 1387 89
all 1388
imp 1389 89
* 1385 739
s 1391
= 7 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 5
= 780 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
* 1385 519
s 1406
= 7 1407
imp 1408 89
all 1409
imp 1410 89
* 1 1407
+ 1412 5
= 690 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1411 1418
imp 1419 89
imp 1405 1420
imp 1390 1421
* 831 112
spec 855 1423 1378
spec 1422 17 1424
* 831 561
+ 1426 1
= 1427 1380
imp 1428 89
all 1429
imp 1430 89
= 1379 1426
imp 1432 89
all 1433
imp 1434 89
* 831 563
= 1386 1436
imp 1437 89
all 1438
imp 1439 89
+ 1436 1
= 1441 5
imp 1442 89
all 1443
imp 1444 89
= 1386 5
imp 1446 89
all 1447
imp 1448 89
imp 1445 1449
imp 1440 1450
+ 991 1
= 1452 17
imp 1453 89
all 1454
imp 1455 89
= 1452 5
imp 1457 89
all 1458
imp 1459 89
imp 108 1460
imp 1456 1461
all 1462
* 831 222
s 1423
spec 125 1465 1378
spec 1463 1464 1466
spec 1451 861 1467
+ 1465 830
= 1469 1464
spec 1433 830 1378
+ 862 830
= 1472 1
+ 112 112
+ 112 1474
+ 51 1475
+ 51 1476
+ 51 1477
= 1 1426
= 1426 1
+ 51 51
+ 51 1481
+ 51 112
* 1482 1483
+ 51 127
* 1482 1485
= 1486 1
+ 51 1474
+ 51 1488
+ 1483 1489
+ 127 127
+ 51 1491
+ 51 1492
+ 1485 1493
= 1494 1
+ 112 1489
+ 51 1496
+ 127 1493
+ 51 1498
= 1499 216
= 1498 1
+ 112 1488
+ 51 1502
+ 127 1492
+ 51 1504
= 1505 216
+ 127 216
+ 51 128
= 1507 1508
+ 364 8
+ 364 1
+ 5 1511
= 1510 1512
all 1513
spec 34 112 1378
spec 1514 51 1515
spec 1509 1474 1516
refl 1503
law 1518
subst 1506 1502 1476 1517 1519
spec 1509 1488 1516
subst 1501 1503 1477 1520 1521
refl 1497
law 1523
subst 1500 1496 1477 1522 1524
+ 1485 1
= 1526 1508
+ 51 5
+ 1528 1
+ 51 8
= 1529 1530
all 1531
spec 23 51 1378
spec 1532 112 1533
spec 1527 1489 1534
subst 1495 1497 1478 1525 1535
* 51 1483
* 1481 1483
+ 1537 1538
* 51 1485
* 1481 1485
+ 1540 1541
= 1542 1
+ 1483 1538
+ 1485 1541
= 1545 1526
= 1541 1
+ 1483 1483
+ 1485 1485
= 1549 1
+ 112 1483
+ 51 1551
+ 127 1485
+ 51 1553
= 1554 216
spec 1509 112 1516
refl 1552
law 1557
subst 1555 1551 1488 1556 1558
spec 1527 1483 1534
subst 1550 1552 1489 1559 1560
+ 1537 1537
+ 1540 1540
= 1563 1
+ 1483 1537
+ 1485 1540
= 1566 1526
= 1540 1
* 51 51
* 51 112
+ 1569 1570
* 51 127
+ 1569 1572
= 1573 1
+ 51 1570
+ 51 1572
= 1576 216
spec 56 112 1378
refl 1575
law 1579
subst 1577 1570 112 1578 1580
+ 1 1572
= 1573 1582
spec 56 51 1378
refl 1571
law 1585
subst 1583 1569 51 1584 1586
subst 1574 1575 1483 1581 1587
* 51 216
+ 1569 55
= 1589 1590
* 51 8
* 51 5
+ 1593 55
= 1592 1594
all 1595
spec 74 51 1378
spec 1596 51 1597
spec 1591 112 1598
subst 1568 1571 1483 1588 1599
refl 1565
law 1601
subst 1567 1537 1483 1600 1602
+ 1 1540
= 1563 1604
refl 1562
law 1606
subst 1605 1537 1483 1600 1607
subst 1564 1565 1548 1603 1608
* 1481 1
+ 55 55
= 1610 1611
* 1528 1
+ 55 59
= 1613 1614
all 1615
spec 80 51 1378
spec 1616 51 1617
spec 1612 1483 1618
subst 1547 1562 1548 1609 1619
subst 1547 1548 1489 1561 1620
refl 1544
law 1622
subst 1546 1538 1489 1621 1623
+ 1 1541
= 1542 1625
refl 1539
law 1627
subst 1626 1537 1483 1600 1628
subst 1543 1544 1490 1624 1629
* 1482 1
+ 55 1610
= 1631 1632
spec 1616 1481 1617
spec 1633 1483 1634
subst 1487 1539 1490 1630 1635
subst 1487 1490 1478 1536 1636
* 1482 222
* 1482 561
= 1639 1631
= 561 1
+ 112 51
+ 1 127
= 128 1643
spec 15 112 1378
spec 1644 51 1645
+ 127 51
= 1 1647
= 1647 1
+ 112 0
s 1650
+ 127 0
s 1652
= 1653 193
add0 112
law 1655
refl 1651
law 1657
subst 1654 1650 112 1656 1658
addS 112 0
law 1660
subst 1649 1651 222 1659 1661
refl 1642
law 1663
subst 1648 1642 222 1662 1664
subst 1641 1642 1483 1646 1665
refl 1638
law 1667
subst 1640 222 1483 1666 1668
* 1 561
= 1426 1670
= 831 1
+ 1481 51
+ 1481 1
+ 51 216
= 1674 1675
spec 1532 51 1533
spec 1676 51 1677
s 1481
= 1 1673
= 1673 1
+ 1481 0
s 1682
= 1683 193
add0 1481
law 1685
refl 1683
law 1687
subst 1684 1682 1481 1686 1688
addS 1481 0
law 1690
subst 1681 1683 1679 1689 1691
refl 1673
law 1693
subst 1680 1673 1679 1692 1694
= 831 193
= 1 1481
= 1481 1
+ 51 0
s 1699
= 1700 193
add0 51
law 1702
refl 1700
law 1704
subst 1701 1699 51 1703 1705
addS 51 0
law 1707
subst 1698 1700 830 1706 1708
refl 1481
law 1710
subst 1697 1481 830 1709 1711
refl 831
law 1713
subst 1696 830 1481 1712 1714
subst 1672 1679 1673 1695 1715
subst 1672 1673 1482 1678 1716
refl 1464
law 1718
subst 1671 831 1482 1717 1719
subst 1480 1638 1484 1669 1720
subst 1480 1484 1478 1637 1721
subst 1479 1464 1478 1722 1719
+ 1476 1481
+ 127 1491
+ 51 1725
+ 1726 1481
= 1727 1
+ 1475 1481
+ 51 1729
+ 1725 1481
+ 51 1731
= 1732 216
= 1731 1
+ 1474 1481
+ 112 1735
+ 1491 1481
+ 127 1737
= 1738 128
= 1737 1
+ 51 1483
+ 112 1741
+ 51 1485
+ 127 1743
= 1744 1
spec 1509 1483 1516
subst 1745 1552 1489 1559 1746
+ 112 1481
+ 112 1748
+ 127 1481
+ 127 1750
= 1751 128
= 1750 1
+ 51 1642
+ 51 1647
= 1755 216
refl 1754
law 1757
subst 1756 1642 1483 1646 1758
spec 1509 51 1516
subst 1753 1754 1741 1759 1760
refl 1749
law 1762
subst 1752 1748 1741 1761 1763
+ 1491 1
+ 127 128
= 1765 1766
+ 475 1
= 1768 1510
all 1769
spec 23 112 1378
spec 1770 112 1771
spec 1767 1481 1772
subst 1740 1749 1742 1764 1773
subst 1740 1742 1489 1747 1774
refl 1736
law 1776
subst 1739 1735 1489 1775 1777
+ 1725 1
+ 127 1765
= 1779 1780
spec 1770 1474 1771
spec 1781 1481 1782
subst 1734 1736 1496 1778 1783
subst 1734 1496 1477 1522 1784
refl 1730
law 1786
subst 1733 1729 1477 1785 1787
+ 1726 1
+ 51 1779
= 1789 1790
spec 1532 1475 1533
spec 1791 1481 1792
subst 1728 1730 1478 1788 1793
+ 1476 830
+ 1726 830
= 1796 1789
refl 1795
law 1798
subst 1797 830 1481 1712 1799
+ 1 830
= 1472 1801
= 862 1
+ 1475 51
+ 1725 51
= 1805 1
+ 1474 51
+ 112 1807
+ 1491 51
+ 127 1809
= 1810 128
= 1809 1
+ 112 1642
+ 127 1647
= 1814 128
refl 1813
law 1816
subst 1815 1642 1483 1646 1817
spec 1767 51 1772
subst 1812 1813 1551 1818 1819
subst 1812 1551 1488 1556 1820
refl 1808
law 1822
subst 1811 1807 1488 1821 1823
spec 1781 51 1782
subst 1806 1808 1502 1824 1825
subst 1806 1502 1476 1517 1826
s 1475
= 1 1805
+ 1475 0
s 1830
+ 1725 0
s 1832
= 1833 193
add0 1475
law 1835
refl 1831
law 1837
subst 1834 1830 1475 1836 1838
addS 1475 0
law 1840
subst 1806 1831 1828 1839 1841
refl 1804
law 1843
subst 1829 1804 1828 1842 1844
= 862 193
= 861 1
* 1482 112
* 1482 127
= 1849 1
* 1481 112
+ 1570 1851
* 1481 127
+ 1572 1853
= 1854 1
+ 112 1851
+ 127 1853
= 1857 128
= 1853 1
+ 1570 1570
+ 1572 1572
= 1861 1
+ 112 1570
+ 127 1572
= 1864 128
refl 1863
law 1866
subst 1865 1570 112 1578 1867
= 1861 1582
refl 1860
law 1870
subst 1869 1570 112 1578 1871
subst 1862 1863 1474 1868 1872
spec 1612 112 1618
subst 1859 1860 1474 1873 1874
refl 1856
law 1876
subst 1858 1851 1474 1875 1877
+ 1 1853
= 1854 1879
refl 1852
law 1881
subst 1880 1570 112 1578 1882
subst 1855 1856 1475 1878 1883
spec 1633 112 1634
subst 1850 1852 1475 1884 1885
* 1 127
= 861 1887
refl 1423
law 1889
subst 1888 831 1482 1717 1890
subst 1847 1848 1475 1886 1891
refl 1465
law 1893
subst 1846 1423 1475 1892 1894
subst 1803 1828 1804 1845 1895
subst 1803 1804 1476 1827 1896
refl 1469
law 1898
subst 1802 1465 1476 1897 1899
subst 1473 1795 1724 1800 1900
subst 1473 1724 1478 1794 1901
subst 1473 1478 1464 1723 1902
mp 1470 1471 1903
intro 1904
mp 1435 1468 1905
+ 831 1
= 1907 831
imp 1908 89
all 1909
imp 1910 89
= 989 5
imp 1912 89
all 1913
imp 1914 89
* 831 5
= 1441 1916
imp 1917 89
all 1918
imp 1919 89
imp 1915 1920
imp 1911 1921
* 831 17
+ 1923 1
= 1924 1916
imp 1925 89
all 1926
imp 1927 89
imp 108 1928
imp 1911 1929
all 1930
= 1907 112
imp 1932 89
all 1933
imp 1934 89
= 1924 148
imp 1936 89
all 1937
imp 1938 89
imp 108 1939
imp 1935 1940
all 1941
all 1942
spec 157 831 1378
spec 1943 831 1944
spec 1931 222 1945
spec 1922 127 1946
spec 92 831 1378
mp 1911 1947 1948
mp 860 1949 1378
mp 1431 1906 1950
mp 1384 1425 1951
mp 932 1952 1378
mp 877 1378 1953
+ 879 1
= 1955 1380
imp 1956 89
all 1957
imp 1958 89
+ 1380 51
s 1960
+ 1961 1
= 1962 990
imp 1963 89
all 1964
imp 1965 89
* 1961 739
s 1967
= 7 1968
imp 1969 89
all 1970
imp 1971 89
* 1 1968
+ 1973 5
= 780 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1972 1979
imp 1980 89
* 1961 519
s 1982
= 7 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 5
= 690 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1981 1996
imp 1966 1997
+ 1423 51
spec 855 1999 1378
spec 1998 5 2000
= 1955 1426
imp 2002 89
all 2003
imp 2004 89
= 1962 1436
imp 2006 89
all 2007
imp 2008 89
= 1962 5
imp 2010 89
all 2011
imp 2012 89
imp 1445 2013
imp 2009 2014
+ 1008 1
= 2016 17
imp 2017 89
all 2018
imp 2019 89
= 2016 5
imp 2021 89
all 2022
imp 2023 89
imp 108 2024
imp 2020 2025
all 2026
s 1999
spec 125 2028 1378
spec 2027 1464 2029
spec 2015 861 2030
+ 2028 51
= 2032 1464
spec 2003 51 1378
+ 879 51
= 2035 1
+ 1477 51
+ 51 1726
+ 2038 51
= 2039 1
+ 1476 51
+ 51 2041
+ 1726 51
+ 51 2043
= 2044 216
= 2043 1
+ 51 1804
+ 51 1805
= 2048 216
refl 2047
law 2050
subst 2049 1804 1476 1827 2051
spec 1791 51 1792
subst 2046 2047 1477 2052 2053
refl 2042
law 2055
subst 2045 2041 1477 2054 2056
+ 2038 1
+ 51 1789
= 2058 2059
spec 1532 1476 1533
spec 2060 51 2061
subst 2040 2042 1478 2057 2062
+ 1 51
= 2035 2064
= 879 1
s 1476
= 1 2043
+ 1476 0
s 2069
+ 1726 0
s 2071
= 2072 193
add0 1476
law 2074
refl 2070
law 2076
subst 2073 2069 1476 2075 2077
addS 1476 0
law 2079
subst 2046 2070 2067 2078 2080
refl 2041
law 2082
subst 2068 2041 2067 2081 2083
= 879 193
= 878 1
= 878 2064
refl 1999
law 2088
subst 2087 1423 1475 1892 2089
subst 2086 1804 1476 1827 2090
refl 2028
law 2092
subst 2085 1999 1476 2091 2093
subst 2066 2067 2041 2084 2094
subst 2066 2041 1477 2054 2095
refl 2032
law 2097
subst 2065 2028 1477 2096 2098
subst 2036 2037 1478 2063 2099
subst 2036 1478 1464 1723 2100
mp 2033 2034 2101
intro 2102
mp 2005 2031 2103
mp 1431 2104 1950
mp 1959 2001 2105
mp 947 2106 1378
mp 894 1378 2107
+ 896 1
= 2109 1380
imp 2110 89
all 2111
imp 2112 89
+ 1380 830
s 2114
+ 2115 1
= 2116 990
imp 2117 89
all 2118
imp 2119 89
* 2115 739
s 2121
= 7 2122
imp 2123 89
all 2124
imp 2125 89
* 1 2122
+ 2127 5
= 780 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2126 2133
imp 2134 89
* 2115 519
s 2136
= 7 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 5
= 690 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
imp 2135 2150
imp 2120 2151
+ 1423 830
spec 855 2153 1378
spec 2152 1 2154
= 2109 1426
imp 2156 89
all 2157
imp 2158 89
= 2116 1436
imp 2160 89
all 2161
imp 2162 89
= 2116 5
imp 2164 89
all 2165
imp 2166 89
imp 1445 2167
imp 2163 2168
+ 1025 1
= 2170 17
imp 2171 89
all 2172
imp 2173 89
= 2170 5
imp 2175 89
all 2176
imp 2177 89
imp 108 2178
imp 2174 2179
all 2180
s 2153
spec 125 2182 1378
spec 2181 1464 2183
spec 2169 861 2184
+ 2182 0
= 2186 1464
spec 2157 0 1378
+ 896 0
= 2189 1
+ 1478 0
add0 1478
law 2192
+ 1 0
= 2189 2194
= 896 1
s 1477
= 1 2039
+ 1477 0
s 2199
+ 2038 0
s 2201
= 2202 193
add0 1477
law 2204
refl 2200
law 2206
subst 2203 2199 1477 2205 2207
addS 1477 0
law 2209
subst 2040 2200 2197 2208 2210
refl 2037
law 2212
subst 2198 2037 2197 2211 2213
= 896 193
= 895 1
+ 1475 830
+ 1725 830
= 2218 1779
refl 2217
law 2220
subst 2219 830 1481 1712 2221
= 895 1801
refl 2153
law 2224
subst 2223 1423 1475 1892 2225
subst 2216 2217 1729 2222 2226
subst 2216 1729 1477 1785 2227
refl 2182
law 2229
subst 2215 2153 1477 2228 2230
subst 2196 2197 2037 2214 2231
subst 2196 2037 1478 2063 2232
refl 2186
law 2234
subst 2195 2182 1478 2233 2235
subst 2190 2191 1478 2193 2236
subst 2190 1478 1464 1723 2237
mp 2187 2188 2238
intro 2239
mp 2159 2185 2240
mp 1431 2241 1950
mp 2113 2155 2242
mp 962 2243 1378
mp 911 2108 2244
intro 2245
mp 914 1954 2246
intro 2247
intro 2248
mp 962 1378 1378
intro 2250
intro 2251
mp 964 1378 2252
intro 2253
dne 2254
mp 962 2249 2255
intro 2256
mp 947 1378 1378
intro 2258
intro 2259
mp 964 1378 2260
intro 2261
dne 2262
mp 947 2257 2263
intro 2264
mp 965 1378 1378
intro 2266
intro 2267
mp 967 1378 2268
intro 2269
dne 2270
mp 965 2265 2271
intro 2272
mp 932 1378 1378
intro 2274
intro 2275
mp 967 1378 2276
intro 2277
dne 2278
mp 932 2273 2279
intro 2280
mp 968 2281 1378
intro 2282
intro 2283
intro 2284
gen 2285
gen 2286
gen 2287
gen 2288
gen 2289
gen 2290
gen 2291
gen 2292
gen 2293
mp 1377 1378 2294
imp 1077 789
imp 985 2296
all 2297
all 2298
imp 1420 1405
imp 1390 2300
imp 2299 2301
* 831 739
= 169 2303
imp 2304 89
all 2305
imp 2306 89
* 168 1068
s 2308
= 7 2309
imp 2310 89
all 2311
imp 2312 89
v n13
* 1 2309
+ 2315 5
= 2314 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2313 2321
imp 2322 89
imp 2323 852
imp 2307 2324
all 2325
all 2326
imp 748 852
imp 836 2328
imp 2327 2329
all 2330
* 168 2314
s 2332
= 7 2333
imp 2334 89
all 2335
imp 2336 89
v n14
* 1 2333
+ 2339 5
= 2338 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2337 2345
imp 2346 89
imp 2347 1077
imp 511 2348
all 2349
all 2350
imp 789 1077
imp 756 2352
imp 2351 2353
all 2354
all 2355
* 168 2338
s 2357
= 7 2358
imp 2359 89
all 2360
imp 2361 89
v n15
* 1 2358
+ 2364 5
= 2363 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2362 2370
imp 2371 89
= 2314 521
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 518 2377
imp 2378 89
imp 2372 2379
imp 511 2380
all 2381
all 2382
= 843 643
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 641 2388
imp 2389 89
imp 2390 2323
imp 756 2391
imp 2383 2392
all 2393
all 2394
all 2395
* 168 2363
s 2397
= 7 2398
imp 2399 89
all 2400
imp 2401 89
v n16
* 1 2398
+ 2404 5
= 2403 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2402 2410
imp 2411 89
imp 2412 528
imp 511 2413
all 2414
all 2415
imp 763 2347
imp 756 2417
imp 2416 2418
all 2419
all 2420
all 2421
all 2422
v n17
= 2424 741
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 738 2429
imp 2430 89
imp 2431 528
imp 511 2432
all 2433
all 2434
= 2363 521
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 518 2440
imp 2441 89
imp 763 2442
imp 756 2443
imp 2435 2444
all 2445
all 2446
all 2447
all 2448
all 2449
spec 772 690 1378
spec 2450 519 2451
spec 2423 512 2452
spec 2396 364 2453
spec 2356 861 2454
spec 2331 1423 2455
spec 2302 17 2456
mp 856 2457 1378
mp 1384 2458 1951
mp 877 2459 1378
mp 932 1378 2460
imp 1996 1981
imp 1966 2462
imp 2299 2463
spec 2331 1999 2455
spec 2464 5 2465
mp 856 2466 1378
mp 1959 2467 2105
mp 894 2468 1378
mp 947 1378 2469
imp 2150 2135
imp 2120 2471
imp 2299 2472
spec 2331 2153 2455
spec 2473 1 2474
mp 856 2475 1378
mp 2113 2476 2242
mp 911 2477 1378
mp 962 2470 2478
intro 2479
mp 965 2461 2480
intro 2481
intro 2482
mp 911 1378 1378
intro 2484
intro 2485
mp 913 1378 2486
intro 2487
dne 2488
mp 911 2483 2489
intro 2490
mp 894 1378 1378
intro 2492
intro 2493
mp 913 1378 2494
intro 2495
dne 2496
mp 894 2491 2497
intro 2498
mp 914 1378 1378
intro 2500
intro 2501
mp 916 1378 2502
intro 2503
dne 2504
mp 914 2499 2505
intro 2506
mp 877 1378 1378
intro 2508
intro 2509
mp 916 1378 2510
intro 2511
dne 2512
mp 877 2507 2513
intro 2514
mp 917 2515 1378
intro 2516
intro 2517
intro 2518
gen 2519
gen 2520
gen 2521
gen 2522
gen 2523
gen 2524
gen 2525
gen 2526
gen 2527
mp 980 1378 2528
imp 988 89
imp 1006 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
* 1236 5
s 2538
= 665 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 112
= 17 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
imp 852 264
imp 2307 2553
all 2554
all 2555
imp 2556 89
imp 2552 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 1077 264
imp 683 2566
all 2567
all 2568
imp 2569 89
imp 679 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
all 2578
= 2314 692
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 689 2584
imp 2585 89
imp 2586 264
imp 683 2587
all 2588
all 2589
imp 2590 89
imp 679 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
all 2599
all 2600
spec 715 364 1378
spec 2601 127 2602
spec 2579 1423 2603
spec 2565 17 2604
= 1235 2539
imp 2606 89
all 2607
imp 2608 89
+ 2544 512
= 17 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2609 2615
imp 2616 89
* 1253 5
s 2618
= 989 2619
imp 2620 89
all 2621
imp 2622 89
* 1 2619
+ 2624 364
= 17 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2623 2630
imp 2631 89
* 1270 5
s 2633
= 562 2634
imp 2635 89
all 2636
imp 2637 89
* 1 2634
+ 2639 127
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2638 2645
imp 2646 89
imp 2647 89
imp 2632 2648
imp 2649 89
imp 2650 89
imp 2617 2651
imp 2652 89
imp 2653 89
imp 2556 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
* 831 780
= 169 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 2566
all 2668
all 2669
s 519
+ 2671 1
s 981
* 2673 5
s 2674
= 2672 2675
imp 2676 89
all 2677
imp 2678 89
* 1 2675
+ 2680 519
= 17 2681
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2679 2686
imp 2687 89
+ 981 51
s 2689
* 2690 5
s 2691
= 1235 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 512
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
+ 981 830
s 2706
* 2707 5
s 2708
= 989 2709
imp 2710 89
all 2711
imp 2712 89
* 1 2709
+ 2714 364
= 17 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2713 2720
imp 2721 89
imp 2722 89
imp 2705 2723
imp 2724 89
imp 2725 89
imp 2688 2726
imp 2727 89
imp 2728 89
imp 2670 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
+ 2663 51
= 169 2738
imp 2739 89
all 2740
imp 2741 89
= 7 381
imp 2743 89
all 2744
imp 2745 89
* 1 381
+ 2747 5
= 512 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2746 2753
imp 2754 89
imp 2755 264
imp 2742 2756
all 2757
all 2758
imp 2759 89
imp 2705 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
+ 2303 51
s 2768
* 2769 5
s 2770
= 665 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 112
= 17 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
* 831 843
+ 2785 51
= 169 2786
imp 2787 89
all 2788
imp 2789 89
imp 528 264
imp 2790 2791
all 2792
all 2793
imp 2794 89
imp 2784 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
= 739 692
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 689 2808
imp 2809 89
imp 2810 264
imp 683 2811
all 2812
all 2813
imp 2814 89
imp 679 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
all 2823
all 2824
spec 715 5 1378
spec 2825 1 2826
spec 713 1960 2827
spec 2803 112 2828
= 169 2785
imp 2830 89
all 2831
imp 2832 89
imp 2323 264
imp 2833 2834
all 2835
all 2836
s 690
+ 2838 1
s 2303
* 2840 5
s 2841
= 2839 2842
imp 2843 89
all 2844
imp 2845 89
* 1 2842
+ 2847 690
= 17 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2846 2853
imp 2854 89
= 2672 2771
imp 2856 89
all 2857
imp 2858 89
+ 2776 519
= 17 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2859 2865
imp 2866 89
+ 2303 830
s 2868
* 2869 5
s 2870
= 1235 2871
imp 2872 89
all 2873
imp 2874 89
* 1 2871
+ 2876 512
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
imp 2884 89
imp 2867 2885
imp 2886 89
imp 2887 89
imp 2855 2888
imp 2889 89
imp 2890 89
imp 2837 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
* 831 1068
= 169 2900
imp 2901 89
all 2902
imp 2903 89
imp 2347 264
imp 2904 2905
all 2906
all 2907
s 739
+ 2909 1
s 2663
* 2911 5
s 2912
= 2910 2913
imp 2914 89
all 2915
imp 2916 89
* 1 2913
+ 2918 739
= 17 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2917 2924
imp 2925 89
s 2738
* 2927 5
s 2928
= 2839 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 690
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
+ 2663 830
s 2943
* 2944 5
s 2945
= 2672 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 519
= 17 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
imp 2959 89
imp 2942 2960
imp 2961 89
imp 2962 89
imp 2926 2963
imp 2964 89
imp 2965 89
imp 2908 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
+ 2900 830
= 169 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 2756
all 2980
all 2981
imp 2982 89
imp 2959 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
+ 2785 830
s 2991
* 2992 5
s 2993
= 665 2994
imp 2995 89
all 2996
imp 2997 89
* 1 2994
+ 2999 112
= 17 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2998 3005
imp 3006 89
* 831 2314
+ 3008 830
= 169 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 2791
all 3014
all 3015
imp 3016 89
imp 3007 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
spec 713 1269 2827
spec 3025 127 3026
= 169 3008
imp 3028 89
all 3029
imp 3030 89
imp 2372 264
imp 3031 3032
all 3033
all 3034
s 780
+ 3036 1
s 2785
* 3038 5
s 3039
= 3037 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 780
= 17 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
s 2786
* 3054 5
s 3055
= 2910 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 739
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
= 2839 2994
imp 3070 89
all 3071
imp 3072 89
+ 2999 690
= 17 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3073 3079
imp 3080 89
imp 3081 89
imp 3069 3082
imp 3083 89
imp 3084 89
imp 3053 3085
imp 3086 89
imp 3087 89
imp 3035 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
* 831 2338
= 169 3097
imp 3098 89
all 3099
imp 3100 89
imp 2412 264
imp 3101 3102
all 3103
all 3104
s 843
+ 3106 1
s 2900
* 3108 5
s 3109
= 3107 3110
imp 3111 89
all 3112
imp 3113 89
* 1 3110
+ 3115 843
= 17 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3114 3121
imp 3122 89
+ 2900 51
s 3124
* 3125 5
s 3126
= 3037 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 780
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
s 2975
* 3141 5
s 3142
= 2910 3143
imp 3144 89
all 3145
imp 3146 89
* 1 3143
+ 3148 739
= 17 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3147 3154
imp 3155 89
imp 3156 89
imp 3140 3157
imp 3158 89
imp 3159 89
imp 3123 3160
imp 3161 89
imp 3162 89
imp 3105 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
= 364 257
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 246 3176
imp 3177 89
imp 2372 3178
imp 3031 3179
all 3180
all 3181
= 112 3046
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3044 3187
imp 3188 89
= 112 3062
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3060 3194
imp 3195 89
= 112 3074
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3073 3201
imp 3202 89
imp 3203 89
imp 3196 3204
imp 3205 89
imp 3206 89
imp 3189 3207
imp 3208 89
imp 3209 89
imp 3182 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
spec 3169 5 1378
spec 3213 1 1378
= 665 3009
imp 3218 89
all 3219
imp 3220 89
* 222 512
s 3222
= 7 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 5
= 519 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
imp 3236 624
imp 3221 3237
+ 3097 830
= 169 3239
imp 3240 89
all 3241
imp 3242 89
imp 699 2755
imp 3243 3244
all 3245
spec 3246 5 1378
spec 3238 1 3247
+ 2900 1
= 3249 2975
imp 3250 89
all 3251
imp 3252 89
= 665 3008
imp 3254 89
all 3255
imp 3256 89
+ 3008 1
= 3258 5
imp 3259 89
all 3260
imp 3261 89
= 665 5
imp 3263 89
all 3264
imp 3265 89
imp 3262 3266
imp 3257 3267
= 562 17
imp 3269 89
all 3270
imp 3271 89
= 562 5
imp 3273 89
all 3274
imp 3275 89
imp 108 3276
imp 3272 3277
all 3278
spec 125 6 1378
spec 3279 2785 3280
spec 3268 2991 3281
mp 2904 3282 1378
= 2991 2991
spec 3251 830 1378
refl 2991
law 3286
mp 3284 3285 3287
intro 3288
mp 3253 3283 3289
mp 2979 3248 3290
= 169 3124
imp 3292 89
all 3293
imp 3294 89
+ 3008 51
= 665 3296
imp 3297 89
all 3298
imp 3299 89
* 222 690
s 3301
= 7 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 5
= 739 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
imp 3315 3236
imp 3300 3316
+ 3097 51
= 169 3318
imp 3319 89
all 3320
imp 3321 89
imp 789 699
imp 3322 3323
all 3324
spec 3325 5 1378
spec 3317 1 3326
= 3249 3124
imp 3328 89
all 3329
imp 3330 89
spec 3268 2786 3281
mp 2904 3332 1378
= 2786 2786
spec 3329 51 1378
refl 2786
law 3336
mp 3334 3335 3337
intro 3338
mp 3331 3333 3339
mp 3295 3327 3340
* 222 2338
s 3342
= 7 3343
imp 3344 89
all 3345
imp 3346 89
* 1 3343
+ 3348 5
= 2363 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
imp 3356 3315
imp 3257 3357
imp 2412 789
imp 3101 3359
all 3360
spec 3361 5 1378
spec 3358 1 3362
mp 2904 3363 1378
mp 2347 3364 1378
mp 699 3341 3365
mp 2755 3291 3366
intro 3367
intro 3368
gen 3369
gen 3370
mp 2908 1378 3371
* 2911 112
s 3373
= 2910 3374
imp 3375 89
all 3376
imp 3377 89
* 1 3374
+ 3379 739
= 127 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3378 3385
imp 3386 89
+ 2911 1
= 3388 2943
imp 3389 89
all 3390
imp 3391 89
+ 3038 1
= 3393 2991
imp 3394 89
all 3395
imp 3396 89
* 3038 127
s 3398
= 7 3399
imp 3400 89
all 3401
imp 3402 89
* 1 3399
+ 3404 5
= 364 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3403 3410
imp 3411 89
* 3038 17
s 3413
= 7 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 5
= 112 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
imp 3412 3427
imp 3397 3428
spec 2981 2303 1378
spec 3429 690 3430
+ 2840 51
= 3432 2868
spec 3390 51 1378
+ 2911 51
= 3435 1
+ 739 739
+ 739 3437
+ 51 3438
+ 51 3439
= 1 2943
= 2943 1
+ 3438 1481
+ 780 780
+ 780 3444
+ 3445 1481
= 3446 1
+ 51 3437
+ 51 3448
+ 739 3449
+ 51 3444
+ 51 3451
+ 780 3452
= 3453 1
+ 739 3448
+ 51 3455
+ 780 3451
+ 51 3457
= 3458 216
+ 780 216
+ 780 1
+ 51 3461
= 3460 3462
+ 843 8
+ 843 1
+ 5 3465
= 3464 3466
all 3467
spec 34 739 1378
spec 3468 51 3469
spec 3463 3437 3470
refl 3456
law 3472
subst 3459 3455 3439 3471 3473
spec 3463 3448 3470
subst 3454 3456 3440 3474 3475
+ 3437 1481
+ 739 3477
+ 3444 1481
+ 780 3479
= 3480 3461
= 3479 1
+ 51 739
+ 51 3483
+ 739 3484
+ 51 780
+ 51 3486
+ 780 3487
= 3488 1
+ 739 3483
+ 51 3490
+ 780 3486
+ 51 3492
= 3493 216
spec 3463 739 3470
refl 3491
law 3496
subst 3494 3490 3448 3495 3497
spec 3463 3483 3470
subst 3489 3491 3449 3498 3499
+ 739 1481
+ 739 3501
+ 780 1481
+ 780 3503
= 3504 3461
= 3503 1
+ 739 51
+ 51 3507
+ 780 51
+ 51 3509
= 3510 216
+ 1 780
= 3461 3512
spec 15 739 1378
spec 3513 51 3514
refl 3508
law 3516
subst 3511 3507 3483 3515 3517
spec 3463 51 3470
subst 3506 3508 3484 3518 3519
refl 3502
law 3521
subst 3505 3501 3484 3520 3522
+ 3444 1
+ 780 3461
= 3524 3525
+ 843 5
+ 3527 1
= 3528 3464
all 3529
spec 23 739 1378
spec 3530 739 3531
spec 3526 1481 3532
subst 3482 3502 3485 3523 3533
subst 3482 3485 3449 3500 3534
refl 3478
law 3536
subst 3481 3477 3449 3535 3537
+ 3445 1
+ 780 3524
= 3539 3540
spec 3530 3437 3531
spec 3541 1481 3542
subst 3447 3478 3450 3538 3543
subst 3447 3450 3440 3476 3544
+ 3438 830
+ 3445 830
= 3547 3539
refl 3546
law 3549
subst 3548 830 1481 1712 3550
= 2943 1801
= 2663 1
* 1482 739
* 1482 780
= 3555 1
* 51 739
* 1481 739
+ 3557 3558
* 51 780
* 1481 780
+ 3560 3561
= 3562 1
+ 739 3558
+ 780 3561
= 3565 3461
= 3561 1
+ 3557 3557
+ 3560 3560
= 3569 1
+ 739 3557
+ 780 3560
= 3572 3461
spec 56 739 1378
refl 3571
law 3575
subst 3573 3557 739 3574 3576
+ 1 3560
= 3569 3578
refl 3568
law 3580
subst 3579 3557 739 3574 3581
subst 3570 3571 3437 3577 3582
spec 1612 739 1618
subst 3567 3568 3437 3583 3584
refl 3564
law 3586
subst 3566 3558 3437 3585 3587
+ 1 3561
= 3562 3589
refl 3559
law 3591
subst 3590 3557 739 3574 3592
subst 3563 3564 3438 3588 3593
spec 1633 739 1634
subst 3556 3559 3438 3594 3595
* 1 780
= 2663 3597
refl 2303
law 3599
subst 3598 831 1482 1717 3600
subst 3553 3554 3438 3596 3601
refl 2868
law 3603
subst 3552 2303 3438 3602 3604
subst 3442 3546 3443 3551 3605
subst 3442 3443 3440 3545 3606
subst 3441 2868 3440 3607 3604
+ 3439 51
+ 51 3445
+ 3610 51
= 3611 1
+ 3438 51
+ 51 3613
+ 3445 51
+ 51 3615
= 3616 216
= 3615 1
+ 3437 51
+ 739 3619
+ 3444 51
+ 780 3621
= 3622 3461
= 3621 1
+ 739 3507
+ 780 3509
= 3626 3461
refl 3625
law 3628
subst 3627 3507 3483 3515 3629
spec 3526 51 3532
subst 3624 3625 3490 3630 3631
subst 3624 3490 3448 3495 3632
refl 3620
law 3634
subst 3623 3619 3448 3633 3635
spec 3541 51 3542
subst 3618 3620 3455 3636 3637
subst 3618 3455 3439 3471 3638
refl 3614
law 3640
subst 3617 3613 3439 3639 3641
+ 3610 1
+ 51 3539
= 3643 3644
spec 1532 3438 1533
spec 3645 51 3646
subst 3612 3614 3440 3642 3647
= 3435 2064
= 2911 1
s 3438
= 1 3615
+ 3438 0
s 3653
+ 3445 0
s 3655
= 3656 193
add0 3438
law 3658
refl 3654
law 3660
subst 3657 3653 3438 3659 3661
addS 3438 0
law 3663
subst 3618 3654 3651 3662 3664
refl 3613
law 3666
subst 3652 3613 3651 3665 3667
= 2911 193
refl 2840
law 3670
subst 3669 2303 3438 3602 3671
subst 3650 3651 3613 3668 3672
subst 3650 3613 3439 3639 3673
refl 3432
law 3675
subst 3649 2840 3439 3674 3676
subst 3436 3609 3440 3648 3677
subst 3436 3440 2868 3608 3678
mp 3433 3434 3679
intro 3680
mp 3392 3431 3681
* 2911 364
s 3683
= 2910 3684
imp 3685 89
all 3686
imp 3687 89
* 1 3684
+ 3689 739
= 512 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3688 3695
imp 3696 89
= 3388 2738
imp 3698 89
all 3699
imp 3700 89
= 3393 2786
imp 3702 89
all 3703
imp 3704 89
* 3038 512
s 3706
= 7 3707
imp 3708 89
all 3709
imp 3710 89
* 1 3707
+ 3712 5
= 519 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3711 3718
imp 3719 89
imp 3720 3412
imp 3705 3721
imp 3295 3244
all 3723
spec 3724 2303 1378
spec 3722 690 3725
= 2840 2768
= 3393 5
imp 3728 89
all 3729
imp 3730 89
imp 3650 3731
spec 110 2840 1378
spec 3732 2768 3733
= 1 2738
= 2738 1
= 2738 2064
refl 2768
law 3738
subst 3737 2303 3438 3602 3739
subst 3736 3613 3439 3639 3740
subst 3735 2768 3439 3741 3739
subst 3650 3439 2768 3742 3674
mp 3727 3734 3743
mp 3701 3726 3744
mp 3697 3745 1378
mp 3387 3682 3746
mp 2926 1378 3747
* 2927 112
s 3749
= 2839 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 690
= 127 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
+ 2927 1
= 3764 2943
imp 3765 89
all 3766
imp 3767 89
+ 3054 1
= 3769 2991
imp 3770 89
all 3771
imp 3772 89
* 3054 127
s 3774
= 7 3775
imp 3776 89
all 3777
imp 3778 89
* 1 3775
+ 3780 5
= 364 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3779 3786
imp 3787 89
* 3054 17
s 3789
= 7 3790
imp 3791 89
all 3792
imp 3793 89
* 1 3790
+ 3795 5
= 112 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3794 3801
imp 3802 89
imp 3788 3803
imp 3773 3804
spec 2981 2768 1378
spec 3805 519 3806
= 2769 2868
= 2927 1
= 3769 5
imp 3810 89
all 3811
imp 3812 89
imp 3809 3813
spec 110 2769 1378
spec 3814 2868 3815
s 3439
= 1 3611
+ 3439 0
s 3819
+ 3610 0
s 3821
= 3822 193
add0 3439
law 3824
refl 3820
law 3826
subst 3823 3819 3439 3825 3827
addS 3439 0
law 3829
subst 3612 3820 3817 3828 3830
refl 3609
law 3832
subst 3818 3609 3817 3831 3833
= 2927 193
refl 2769
law 3836
subst 3835 2768 3439 3741 3837
subst 3809 3817 3609 3834 3838
subst 3809 3609 3440 3648 3839
subst 3809 3440 2868 3608 3840
mp 3808 3816 3841
mp 3768 3807 3842
mp 3763 3843 1378
mp 2942 1378 3844
mp 2959 3845 1378
intro 3846
mp 2962 3748 3847
intro 3848
mp 2965 3372 3849
intro 3850
mp 2968 3217 3851
intro 3852
mp 3215 3216 3853
intro 3854
intro 3855
mp 2982 1378 1378
intro 3857
intro 3858
mp 2984 1378 3859
intro 3860
dne 3861
mp 2982 3856 3862
intro 3863
mp 2959 1378 1378
intro 3865
intro 3866
mp 2984 1378 3867
intro 3868
dne 3869
mp 2959 3864 3870
intro 3871
mp 2985 3872 1378
mp 3171 1378 3873
intro 3874
gen 3875
mp 2987 1378 3876
intro 3877
dne 3878
mp 3096 1378 3879
intro 3880
gen 3881
mp 2990 3027 3882
intro 3883
dne 3884
intro 3885
mp 2759 1378 1378
intro 3887
intro 3888
mp 2761 1378 3889
intro 3890
dne 3891
mp 2759 3886 3892
intro 3893
mp 2705 1378 1378
intro 3895
intro 3896
mp 2761 1378 3897
intro 3898
dne 3899
mp 2705 3894 3900
intro 3901
mp 2762 3902 1378
mp 2974 1378 3903
intro 3904
gen 3905
mp 2764 1378 3906
intro 3907
dne 3908
mp 2899 1378 3909
intro 3910
gen 3911
mp 2767 2829 3912
intro 3913
dne 3914
intro 3915
mp 988 1378 1378
intro 3917
intro 3918
mp 2531 1378 3919
intro 3920
dne 3921
mp 988 3916 3922
intro 3923
mp 1006 1378 1378
intro 3925
intro 3926
mp 2531 1378 3927
intro 3928
dne 3929
mp 1006 3924 3930
intro 3931
mp 2532 3932 1378
mp 2737 1378 3933
intro 3934
gen 3935
mp 2534 1378 3936
intro 3937
dne 3938
mp 2662 1378 3939
intro 3940
gen 3941
mp 2537 2605 3942
intro 3943
dne 3944
gen 3945
gen 3946
gen 3947
gen 3948
gen 3949
gen 3950
mp 1061 1378 3951
* 6 690
s 3953
= 562 3954
imp 3955 89
all 3956
imp 3957 89
* 1 3954
+ 3959 127
= 739 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3958 3965
imp 3966 89
+ 1380 1423
+ 364 112
* 831 3969
+ 990 861
= 3971 1
+ 364 364
+ 364 3973
+ 112 3974
+ 112 3975
+ 112 3976
= 1 1151
= 1151 1
+ 112 364
* 1482 3980
+ 127 512
* 1482 3982
= 3983 1
+ 112 3973
+ 112 3985
+ 3980 3986
+ 512 512
+ 127 3988
+ 127 3989
+ 3982 3990
= 3991 1
+ 364 3986
+ 112 3993
+ 512 3990
+ 127 3995
= 3996 128
= 3995 1
+ 364 3985
+ 112 3999
+ 512 3989
+ 127 4001
= 4002 128
+ 512 128
+ 512 1
+ 127 4005
= 4004 4006
+ 519 8
+ 519 1
+ 5 4009
= 4008 4010
all 4011
spec 34 364 1378
spec 4012 112 4013
spec 4007 3973 4014
refl 4000
law 4016
subst 4003 3999 3975 4015 4017
spec 4007 3985 4014
subst 3998 4000 3976 4018 4019
refl 3994
law 4021
subst 3997 3993 3976 4020 4022
+ 3982 1
= 4024 4006
spec 1770 364 1771
spec 4025 3986 4026
subst 3992 3994 3977 4023 4027
* 51 3980
* 1481 3980
+ 4029 4030
* 51 3982
* 1481 3982
+ 4032 4033
= 4034 1
+ 3980 4030
+ 3982 4033
= 4037 4024
= 4033 1
+ 3980 3980
+ 3982 3982
= 4041 1
+ 364 3980
+ 112 4043
+ 512 3982
+ 127 4045
= 4046 128
spec 4007 364 4014
refl 4044
law 4049
subst 4047 4043 3985 4048 4050
spec 4025 3980 4026
subst 4042 4044 3986 4051 4052
+ 4029 4029
+ 4032 4032
= 4055 1
+ 3980 4029
+ 3982 4032
= 4058 4024
= 4032 1
* 51 364
+ 1570 4061
* 51 512
+ 1572 4063
= 4064 1
+ 112 4061
+ 127 4063
= 4067 128
spec 56 364 1378
refl 4066
law 4070
subst 4068 4061 364 4069 4071
+ 1 4063
= 4064 4073
refl 4062
law 4075
subst 4074 1570 112 1578 4076
subst 4065 4066 3980 4072 4077
* 51 128
+ 1572 55
= 4079 4080
spec 1596 112 1597
spec 4081 364 4082
subst 4060 4062 3980 4078 4083
refl 4057
law 4085
subst 4059 4029 3980 4084 4086
+ 1 4032
= 4055 4088
refl 4054
law 4090
subst 4089 4029 3980 4084 4091
subst 4056 4057 4040 4087 4092
spec 1612 3980 1618
subst 4039 4054 4040 4093 4094
subst 4039 4040 3986 4053 4095
refl 4036
law 4097
subst 4038 4030 3986 4096 4098
+ 1 4033
= 4034 4100
refl 4031
law 4102
subst 4101 4029 3980 4084 4103
subst 4035 4036 3987 4099 4104
spec 1633 3980 1634
subst 3984 4031 3987 4105 4106
subst 3984 3987 3977 4028 4107
* 1482 3969
* 1482 1150
= 4110 1631
+ 1 512
= 4005 4112
spec 15 364 1378
spec 4113 112 4114
refl 4109
law 4116
subst 4111 3969 3980 4115 4117
* 1 1150
= 1151 4119
refl 3970
law 4121
subst 4120 831 1482 1717 4122
subst 3979 4109 3981 4118 4123
subst 3979 3981 3977 4108 4124
subst 3978 3970 3977 4125 4122
+ 3974 1475
+ 512 3988
+ 4128 1725
= 4129 1
+ 112 3986
+ 364 4131
+ 127 3990
+ 512 4133
= 4134 1
spec 4007 3986 4014
subst 4135 3994 3977 4023 4136
+ 3973 1475
+ 364 4138
+ 3988 1725
+ 512 4140
= 4141 4005
= 4140 1
+ 112 3980
+ 112 4144
+ 364 4145
+ 127 3982
+ 127 4147
+ 512 4148
= 4149 1
+ 364 4144
+ 112 4151
+ 512 4147
+ 127 4153
= 4154 128
= 4153 1
spec 4007 3980 4014
subst 4156 4044 3986 4051 4157
refl 4152
law 4159
subst 4155 4151 3986 4158 4160
spec 4007 4144 4014
subst 4150 4152 4131 4161 4162
+ 364 1475
+ 364 4164
+ 512 1725
+ 512 4166
= 4167 4005
= 4166 1
+ 364 1474
+ 112 4170
+ 512 1491
+ 127 4172
= 4173 128
= 4172 1
+ 112 3969
+ 127 1150
= 4177 128
refl 4176
law 4179
subst 4178 3969 3980 4115 4180
spec 4007 112 4014
subst 4175 4176 4144 4181 4182
refl 4171
law 4184
subst 4174 4170 4144 4183 4185
spec 4007 1474 4014
subst 4169 4171 4145 4186 4187
refl 4165
law 4189
subst 4168 4164 4145 4188 4190
+ 3988 1
+ 512 4005
= 4192 4193
+ 519 5
+ 4195 1
= 4196 4008
all 4197
spec 23 364 1378
spec 4198 364 4199
spec 4194 1475 4200
subst 4143 4165 4146 4191 4201
subst 4143 4146 4131 4163 4202
refl 4139
law 4204
subst 4142 4138 4131 4203 4205
+ 4128 1
+ 512 4192
= 4207 4208
spec 4198 3973 4199
spec 4209 1475 4210
subst 4130 4139 4132 4206 4211
subst 4130 4132 3977 4137 4212
+ 3974 1423
+ 4128 861
= 4215 4207
refl 4214
law 4217
subst 4216 1423 1475 1892 4218
+ 1 861
= 3971 4220
= 990 1
* 1482 364
* 1482 512
= 4224 1
* 1481 364
+ 4061 4226
* 1481 512
+ 4063 4228
= 4229 1
+ 364 4226
+ 512 4228
= 4232 4005
= 4228 1
+ 4061 4061
+ 4063 4063
= 4236 1
+ 364 4061
+ 512 4063
= 4239 4005
refl 4238
law 4241
subst 4240 4061 364 4069 4242
= 4236 4073
refl 4235
law 4245
subst 4244 4061 364 4069 4246
subst 4237 4238 3973 4243 4247
spec 1612 364 1618
subst 4234 4235 3973 4248 4249
refl 4231
law 4251
subst 4233 4226 3973 4250 4252
+ 1 4228
= 4229 4254
refl 4227
law 4256
subst 4255 4061 364 4069 4257
subst 4230 4231 3974 4253 4258
spec 1633 364 1634
subst 4225 4227 3974 4259 4260
* 1 512
= 990 4262
refl 1380
law 4264
subst 4263 831 1482 1717 4265
subst 4222 4223 3974 4261 4266
refl 3968
law 4268
subst 4221 1380 3974 4267 4269
subst 3972 4214 4127 4219 4270
subst 3972 4127 3977 4213 4271
subst 3972 3977 3970 4126 4272
* 1385 780
s 4274
= 7 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 5
= 843 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
+ 832 1380
s 4289
* 4290 690
s 4291
= 7 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 5
= 739 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
imp 4288 4305
imp 1390 4306
spec 1097 1423 1378
spec 4307 17 4308
mp 1384 4309 1951
mp 1113 4310 1378
subst 3967 3968 3970 4273 4311
mp 1167 1378 4312
= 665 3954
imp 4314 89
all 4315
imp 4316 89
+ 3959 112
= 739 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
+ 1380 1999
+ 3970 51
+ 990 878
= 4328 1
+ 51 3977
= 1 1168
= 1168 1
+ 3977 51
+ 127 4128
+ 127 4334
+ 127 4335
+ 4336 51
= 4337 1
+ 51 3976
+ 112 4339
spec 1509 3976 1516
+ 3976 51
+ 112 4342
+ 4335 51
+ 127 4344
= 4345 128
= 4344 1
+ 51 3975
+ 112 4348
spec 1509 3975 1516
+ 3975 51
+ 112 4351
+ 4334 51
+ 127 4353
= 4354 128
= 4353 1
+ 51 3974
+ 112 4357
spec 1509 3974 1516
+ 3974 51
+ 112 4360
+ 4128 51
+ 127 4362
= 4363 128
= 4362 1
+ 51 3973
+ 364 4366
+ 512 216
+ 51 4005
= 4368 4369
spec 4012 51 4013
spec 4370 3973 4371
+ 3973 51
+ 364 4373
+ 3988 51
+ 512 4375
= 4376 4005
= 4375 1
+ 51 364
+ 364 4379
spec 4370 364 4371
+ 364 51
+ 364 4382
+ 512 51
+ 512 4384
= 4385 4005
spec 4113 51 4114
refl 4383
law 4388
subst 4386 4382 4379 4387 4389
spec 4194 51 4200
subst 4378 4383 4380 4390 4391
subst 4378 4380 4366 4381 4392
refl 4374
law 4394
subst 4377 4373 4366 4393 4395
spec 4209 51 4210
subst 4365 4374 4367 4396 4397
subst 4365 4367 4357 4372 4398
refl 4361
law 4400
subst 4364 4360 4357 4399 4401
+ 4334 1
+ 127 4207
= 4403 4404
spec 1770 3974 1771
spec 4405 51 4406
subst 4356 4361 4358 4402 4407
subst 4356 4358 4348 4359 4408
refl 4352
law 4410
subst 4355 4351 4348 4409 4411
+ 4335 1
+ 127 4403
= 4413 4414
spec 1770 3975 1771
spec 4415 51 4416
subst 4347 4352 4349 4412 4417
subst 4347 4349 4339 4350 4418
refl 4343
law 4420
subst 4346 4342 4339 4419 4421
+ 4336 1
+ 127 4413
= 4423 4424
spec 1770 3976 1771
spec 4425 51 4426
subst 4338 4343 4340 4422 4427
subst 4338 4340 4330 4341 4428
= 1168 2064
refl 4327
law 4431
subst 4430 3970 3977 4125 4432
subst 4332 4333 4330 4429 4433
subst 4331 4327 4330 4434 4432
+ 3974 1476
+ 4128 1726
= 4437 1
+ 51 4131
+ 364 4439
+ 51 4133
+ 512 4441
= 4442 1
+ 51 4132
+ 51 4134
= 4445 216
refl 4444
law 4447
subst 4446 4132 3977 4137 4448
spec 4370 4131 4371
subst 4443 4444 4330 4449 4450
+ 3973 1476
+ 364 4452
+ 3988 1726
+ 512 4454
= 4455 4005
= 4454 1
+ 51 4145
+ 364 4458
+ 51 4148
+ 512 4460
= 4461 1
+ 51 4146
+ 51 4149
= 4464 216
refl 4463
law 4466
subst 4465 4146 4131 4163 4467
spec 4370 4145 4371
subst 4462 4463 4439 4468 4469
+ 364 1476
+ 364 4471
+ 512 1726
+ 512 4473
= 4474 4005
= 4473 1
+ 51 4164
+ 51 4166
= 4478 216
refl 4477
law 4480
subst 4479 4164 4145 4188 4481
spec 4370 1475 4371
subst 4476 4477 4458 4482 4483
refl 4472
law 4485
subst 4475 4471 4458 4484 4486
spec 4194 1476 4200
subst 4457 4472 4459 4487 4488
subst 4457 4459 4439 4470 4489
refl 4453
law 4491
subst 4456 4452 4439 4490 4492
spec 4209 1476 4210
subst 4438 4453 4440 4493 4494
subst 4438 4440 4330 4451 4495
+ 3974 1999
+ 4128 878
= 4498 4207
refl 4497
law 4500
subst 4499 1999 1476 2091 4501
+ 1 878
= 4328 4503
refl 4326
law 4505
subst 4504 1380 3974 4267 4506
subst 4329 4497 4436 4502 4507
subst 4329 4436 4330 4496 4508
subst 4329 4330 4327 4435 4509
* 1961 780
s 4511
= 7 4512
imp 4513 89
all 4514
imp 4515 89
* 1 4512
+ 4517 5
= 843 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4516 4523
imp 4524 89
+ 832 1960
s 4526
* 4527 690
s 4528
= 7 4529
imp 4530 89
all 4531
imp 4532 89
* 1 4529
+ 4534 5
= 739 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4533 4540
imp 4541 89
imp 4525 4542
imp 1966 4543
spec 1097 1999 1378
spec 4544 5 4545
mp 1959 4546 2105
mp 1128 4547 1378
subst 4325 4326 4327 4510 4548
mp 1184 1378 4549
= 169 3954
imp 4551 89
all 4552
imp 4553 89
+ 3959 17
= 739 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 4554 4560
imp 4561 89
+ 1380 2153
+ 3970 830
+ 990 895
= 4565 1
+ 51 4330
= 1 1185
= 1185 1
+ 3977 1481
+ 4336 1481
= 4571 1
+ 51 4339
+ 112 4573
+ 51 4335
+ 51 4575
+ 127 4576
= 4577 1
+ 51 4340
+ 127 4575
+ 51 4580
= 4581 216
refl 4579
law 4583
subst 4582 4340 4330 4341 4584
spec 1509 4339 1516
subst 4578 4579 4567 4585 4586
+ 3976 1481
+ 112 4588
+ 4335 1481
+ 127 4590
= 4591 128
= 4590 1
+ 51 4348
+ 112 4594
+ 51 4334
+ 51 4596
+ 127 4597
= 4598 1
+ 51 4349
+ 127 4596
+ 51 4601
= 4602 216
refl 4600
law 4604
subst 4603 4349 4339 4350 4605
spec 1509 4348 1516
subst 4599 4600 4573 4606 4607
+ 3975 1481
+ 112 4609
+ 4334 1481
+ 127 4611
= 4612 128
= 4611 1
+ 51 4357
+ 112 4615
+ 51 4128
+ 51 4617
+ 127 4618
= 4619 1
+ 51 4358
+ 127 4617
+ 51 4622
= 4623 216
refl 4621
law 4625
subst 4624 4358 4348 4359 4626
spec 1509 4357 1516
subst 4620 4621 4594 4627 4628
+ 3974 1481
+ 112 4630
+ 4128 1481
+ 127 4632
= 4633 128
= 4632 1
+ 51 4366
+ 364 4636
+ 51 3988
+ 51 4638
+ 512 4639
= 4640 1
+ 51 4367
+ 512 4638
+ 51 4643
= 4644 216
refl 4642
law 4646
subst 4645 4367 4357 4372 4647
spec 4370 4366 4371
subst 4641 4642 4615 4648 4649
+ 3973 1481
+ 364 4651
+ 3988 1481
+ 512 4653
= 4654 4005
= 4653 1
+ 51 4379
+ 364 4657
+ 51 512
+ 51 4659
+ 512 4660
= 4661 1
+ 51 4380
+ 512 4659
+ 51 4664
= 4665 216
refl 4663
law 4667
subst 4666 4380 4366 4381 4668
spec 4370 4379 4371
subst 4662 4663 4636 4669 4670
+ 364 1481
+ 364 4672
+ 512 1481
+ 512 4674
= 4675 4005
= 4674 1
+ 51 4382
+ 51 4384
= 4679 216
refl 4678
law 4681
subst 4680 4382 4379 4387 4682
spec 4370 51 4371
subst 4677 4678 4657 4683 4684
refl 4673
law 4686
subst 4676 4672 4657 4685 4687
spec 4194 1481 4200
subst 4656 4673 4658 4688 4689
subst 4656 4658 4636 4671 4690
refl 4652
law 4692
subst 4655 4651 4636 4691 4693
spec 4209 1481 4210
subst 4635 4652 4637 4694 4695
subst 4635 4637 4615 4650 4696
refl 4631
law 4698
subst 4634 4630 4615 4697 4699
spec 4405 1481 4406
subst 4614 4631 4616 4700 4701
subst 4614 4616 4594 4629 4702
refl 4610
law 4704
subst 4613 4609 4594 4703 4705
spec 4415 1481 4416
subst 4593 4610 4595 4706 4707
subst 4593 4595 4573 4608 4708
refl 4589
law 4710
subst 4592 4588 4573 4709 4711
spec 4425 1481 4426
subst 4572 4589 4574 4712 4713
subst 4572 4574 4567 4587 4714
+ 3977 830
+ 4336 830
= 4717 4423
refl 4716
law 4719
subst 4718 830 1481 1712 4720
= 1185 1801
refl 4564
law 4723
subst 4722 3970 3977 4125 4724
subst 4569 4716 4570 4721 4725
subst 4569 4570 4567 4715 4726
subst 4568 4564 4567 4727 4724
+ 3974 1477
+ 4128 2038
= 4730 1
+ 51 4439
+ 364 4732
+ 51 4441
+ 512 4734
= 4735 1
+ 51 4440
+ 51 4442
= 4738 216
refl 4737
law 4740
subst 4739 4440 4330 4451 4741
spec 4370 4439 4371
subst 4736 4737 4567 4742 4743
+ 3973 1477
+ 364 4745
+ 3988 2038
+ 512 4747
= 4748 4005
= 4747 1
+ 51 4458
+ 364 4751
+ 51 4460
+ 512 4753
= 4754 1
+ 51 4459
+ 51 4461
= 4757 216
refl 4756
law 4759
subst 4758 4459 4439 4470 4760
spec 4370 4458 4371
subst 4755 4756 4732 4761 4762
+ 364 1477
+ 364 4764
+ 512 2038
+ 512 4766
= 4767 4005
= 4766 1
+ 51 4471
+ 51 4473
= 4771 216
refl 4770
law 4773
subst 4772 4471 4458 4484 4774
spec 4370 1476 4371
subst 4769 4770 4751 4775 4776
refl 4765
law 4778
subst 4768 4764 4751 4777 4779
spec 4194 1477 4200
subst 4750 4765 4752 4780 4781
subst 4750 4752 4732 4763 4782
refl 4746
law 4784
subst 4749 4745 4732 4783 4785
spec 4209 1477 4210
subst 4731 4746 4733 4786 4787
subst 4731 4733 4567 4744 4788
+ 3974 2153
+ 4128 895
= 4791 4207
refl 4790
law 4793
subst 4792 2153 1477 2228 4794
+ 1 895
= 4565 4796
refl 4563
law 4798
subst 4797 1380 3974 4267 4799
subst 4566 4790 4729 4795 4800
subst 4566 4729 4567 4789 4801
subst 4566 4567 4564 4728 4802
* 2115 780
s 4804
= 7 4805
imp 4806 89
all 4807
imp 4808 89
* 1 4805
+ 4810 5
= 843 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4809 4816
imp 4817 89
+ 832 2114
s 4819
* 4820 690
s 4821
= 7 4822
imp 4823 89
all 4824
imp 4825 89
* 1 4822
+ 4827 5
= 739 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4826 4833
imp 4834 89
imp 4818 4835
imp 2120 4836
spec 1097 2153 1378
spec 4837 1 4838
mp 2113 4839 2242
mp 1143 4840 1378
subst 4562 4563 4564 4803 4841
mp 1201 4550 4842
intro 4843
mp 1204 4313 4844
intro 4845
intro 4846
mp 1143 1378 1378
intro 4848
intro 4849
mp 1145 1378 4850
intro 4851
dne 4852
mp 1143 4847 4853
intro 4854
mp 1128 1378 1378
intro 4856
intro 4857
mp 1145 1378 4858
intro 4859
dne 4860
mp 1128 4855 4861
intro 4862
mp 1146 1378 1378
intro 4864
intro 4865
mp 1148 1378 4866
intro 4867
dne 4868
mp 1146 4863 4869
intro 4870
mp 1113 1378 1378
intro 4872
intro 4873
mp 1148 1378 4874
intro 4875
dne 4876
mp 1113 4871 4877
intro 4878
mp 1149 4879 1378
intro 4880
intro 4881
intro 4882
gen 4883
gen 4884
gen 4885
gen 4886
gen 4887
gen 4888
gen 4889
gen 4890
gen 4891
gen 4892
mp 1220 1378 4893
imp 4288 89
all 4895
imp 1077 89
all 4897
imp 4898 89
= 2314 257
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 246 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
all 4909
spec 274 739 1378
spec 4910 690 4911
spec 4899 1423 4912
= 562 4275
imp 4914 89
all 4915
imp 4916 89
+ 4280 127
= 843 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4917 4923
imp 4924 89
* 991 843
s 4926
= 7 4927
imp 4928 89
all 4929
imp 4930 89
* 1 4927
+ 4932 5
= 1068 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4931 4938
imp 4939 89
+ 519 364
* 831 4941
s 4942
* 4943 690
s 4944
= 562 4945
imp 4946 89
all 4947
imp 4948 89
* 1 4945
+ 4950 127
= 739 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4949 4956
imp 4957 89
= 7 4945
imp 4959 89
all 4960
imp 4961 89
+ 4950 5
= 739 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4962 4968
imp 4969 89
+ 690 512
* 831 4971
s 4972
* 4973 739
s 4974
= 169 4975
imp 4976 89
all 4977
imp 4978 89
* 1 4975
+ 4980 17
= 780 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
= 7 4975
imp 4989 89
all 4990
imp 4991 89
+ 4980 5
= 780 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4992 4998
imp 4999 89
imp 5000 104
imp 4988 5001
+ 739 519
* 831 5003
s 5004
* 5005 780
s 5006
= 169 5007
imp 5008 89
all 5009
imp 5010 89
* 1 5007
+ 5012 17
= 843 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5011 5018
imp 5019 89
= 7 5007
imp 5021 89
all 5022
imp 5023 89
+ 5012 5
= 843 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5024 5030
imp 5031 89
imp 5032 104
imp 5020 5033
all 5034
* 222 843
s 5036
= 169 5037
imp 5038 89
all 5039
imp 5040 89
* 1 5037
+ 5042 17
= 1068 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
= 7 5037
imp 5051 89
all 5052
imp 5053 89
+ 5042 5
= 1068 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 5054 5060
imp 5061 89
imp 5062 104
imp 5050 5063
all 5064
all 5065
= 2314 462
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 460 5071
imp 5072 89
= 2314 617
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 616 5078
imp 5079 89
imp 5080 104
imp 5073 5081
all 5082
all 5083
all 5084
spec 630 690 1378
spec 5085 519 5086
spec 5066 1151 5087
spec 5035 1 5088
spec 5002 112 5089
* 6 739
s 5091
= 169 5092
imp 5093 89
all 5094
imp 5095 89
* 1 5092
+ 5097 17
= 780 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5096 5103
imp 5104 89
= 4289 1
= 1 4942
= 4942 1
+ 364 519
* 1482 5109
= 5110 1
+ 519 519
+ 364 5112
+ 364 5113
+ 5109 5114
= 5115 1
+ 519 5114
+ 364 5117
= 5118 1511
= 5117 1
+ 519 5113
+ 364 5121
= 5122 1511
+ 519 1511
+ 364 4009
= 5124 5125
+ 690 8
+ 690 1
+ 5 5128
= 5127 5129
all 5130
spec 34 512 1378
spec 5131 127 5132
spec 5126 3988 5133
refl 4002
law 5135
subst 5123 4001 4334 5134 5136
spec 5126 3989 5133
subst 5120 4002 4335 5137 5138
refl 3996
law 5140
subst 5119 3995 4335 5139 5141
+ 5109 1
= 5143 5125
+ 512 5
+ 5145 1
+ 512 8
= 5146 5147
all 5148
spec 23 127 1378
spec 5149 512 5150
spec 5144 3990 5151
subst 5116 3996 4336 5142 5152
* 51 5109
* 1481 5109
+ 5154 5155
= 5156 1
+ 5109 5155
= 5158 5143
= 5155 1
+ 5109 5109
= 5161 1
+ 519 5109
+ 364 5163
= 5164 1511
spec 5126 512 5133
refl 4046
law 5167
subst 5165 4045 3989 5166 5168
spec 5144 3982 5151
subst 5162 4046 3990 5169 5170
+ 5154 5154
= 5172 1
+ 5109 5154
= 5174 5143
= 5154 1
* 51 519
+ 4061 5177
= 5178 1
+ 364 5177
= 5180 1511
spec 56 512 1378
refl 4067
law 5183
subst 5181 4063 512 5182 5184
+ 1 5177
= 5178 5186
spec 56 127 1378
refl 4064
law 5189
subst 5187 1572 127 5188 5190
subst 5179 4067 3982 5185 5191
* 51 1511
+ 4061 55
= 5193 5194
spec 1596 127 1597
spec 5195 512 5196
subst 5176 4064 3982 5192 5197
refl 4058
law 5199
subst 5175 4032 3982 5198 5200
+ 1 5154
= 5172 5202
refl 4055
law 5204
subst 5203 4032 3982 5198 5205
subst 5173 4058 4041 5201 5206
spec 1612 3982 1618
subst 5160 4055 4041 5207 5208
subst 5160 4041 3990 5171 5209
refl 4037
law 5211
subst 5159 4033 3990 5210 5212
+ 1 5155
= 5156 5214
refl 4034
law 5216
subst 5215 4032 3982 5198 5217
subst 5157 4037 3991 5213 5218
spec 1633 3982 1634
subst 5111 4034 3991 5219 5220
subst 5111 3991 4336 5153 5221
* 1482 4941
= 5223 1631
+ 1 519
= 4009 5225
spec 15 512 1378
spec 5226 127 5227
refl 4110
law 5229
subst 5224 1150 3982 5228 5230
* 1 4941
= 4942 5232
refl 1151
law 5234
subst 5233 831 1482 1717 5235
subst 5108 4110 3983 5231 5236
subst 5108 3983 4336 5222 5237
subst 5107 1151 4336 5238 5235
+ 519 5112
+ 5240 3974
= 5241 1
+ 364 5114
+ 519 5243
= 5244 1
spec 5126 3990 5133
subst 5245 3996 4336 5142 5246
+ 5112 3974
+ 519 5248
= 5249 4009
= 5248 1
+ 364 5109
+ 364 5252
+ 519 5253
= 5254 1
+ 519 5252
+ 364 5256
= 5257 1511
= 5256 1
spec 5126 3982 5133
subst 5259 4046 3990 5169 5260
refl 4154
law 5262
subst 5258 4153 3990 5261 5263
spec 5126 4147 5133
subst 5255 4154 4133 5264 5265
+ 519 3974
+ 519 5267
= 5268 4009
= 5267 1
+ 519 3973
+ 364 5271
= 5272 1511
= 5271 1
+ 364 4941
= 5275 1511
refl 4177
law 5277
subst 5276 1150 3982 5228 5278
spec 5126 127 5133
subst 5274 4177 4147 5279 5280
refl 4173
law 5282
subst 5273 4172 4147 5281 5283
spec 5126 1491 5133
subst 5270 4173 4148 5284 5285
refl 4167
law 5287
subst 5269 4166 4148 5286 5288
+ 5112 1
+ 519 4009
= 5290 5291
+ 690 5
+ 5293 1
= 5294 5127
all 5295
spec 23 512 1378
spec 5296 512 5297
spec 5292 1725 5298
subst 5251 4167 4149 5289 5299
subst 5251 4149 4133 5266 5300
refl 4141
law 5302
subst 5250 4140 4133 5301 5303
+ 5240 1
+ 519 5290
= 5305 5306
spec 5296 3988 5297
spec 5307 1725 5308
subst 5242 4141 4134 5304 5309
subst 5242 4134 4336 5247 5310
+ 5240 1380
= 5312 5305
= 1380 1
= 4223 1
= 4227 1
= 4231 1511
= 4226 1
= 4235 1
= 4238 1511
refl 1864
law 5321
subst 5320 1572 127 5188 5322
+ 1 4061
= 4235 5324
refl 1861
law 5326
subst 5325 1572 127 5188 5327
subst 5319 1864 1491 5323 5328
spec 1612 127 1618
subst 5318 1861 1491 5329 5330
refl 1857
law 5332
subst 5317 1853 1491 5331 5333
+ 1 4226
= 4227 5335
refl 1854
law 5337
subst 5336 1572 127 5188 5338
subst 5316 1857 1725 5334 5339
spec 1633 127 1634
subst 5315 1854 1725 5340 5341
* 1 364
= 1380 5343
refl 861
law 5345
subst 5344 831 1482 1717 5346
subst 5314 1849 1725 5342 5347
refl 4215
law 5349
subst 5313 861 1725 5348 5350
+ 1 1380
= 4289 5352
= 832 1
* 1482 519
= 5355 1
* 1481 519
+ 5177 5357
= 5358 1
+ 519 5357
= 5360 4009
= 5357 1
+ 5177 5177
= 5363 1
+ 519 5177
= 5365 4009
refl 4239
law 5367
subst 5366 4063 512 5182 5368
= 5363 5186
refl 4236
law 5371
subst 5370 4063 512 5182 5372
subst 5364 4239 3988 5369 5373
spec 1612 512 1618
subst 5362 4236 3988 5374 5375
refl 4232
law 5377
subst 5361 4228 3988 5376 5378
+ 1 5357
= 5358 5380
refl 4229
law 5382
subst 5381 4063 512 5182 5383
subst 5359 4232 4128 5379 5384
spec 1633 512 1634
subst 5356 4229 4128 5385 5386
* 1 519
= 832 5388
refl 990
law 5390
subst 5389 831 1482 1717 5391
subst 5354 4224 4128 5387 5392
refl 3971
law 5394
subst 5353 990 4128 5393 5395
subst 5106 4215 4129 5351 5396
subst 5106 4129 4336 5311 5397
subst 5106 4336 1151 5239 5398
= 1452 832
imp 5400 89
all 5401
imp 5402 89
+ 981 990
s 5404
* 5405 739
s 5406
= 7 5407
imp 5408 89
all 5409
imp 5410 89
* 1 5407
+ 5412 5
= 780 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5411 5418
imp 5419 89
imp 4940 5420
imp 5403 5421
+ 2303 17
s 5423
* 5424 780
s 5425
= 7 5426
imp 5427 89
all 5428
imp 5429 89
* 1 5426
+ 5431 5
= 843 5432
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 5430 5437
imp 5438 89
imp 2323 5439
imp 985 5440
all 5441
spec 5442 861 1378
spec 5422 1 5443
= 1441 990
imp 5445 89
all 5446
imp 5447 89
* 831 1234
= 1452 5449
imp 5450 89
all 5451
imp 5452 89
+ 5449 1
= 5454 5
imp 5455 89
all 5456
imp 5457 89
imp 5458 1460
imp 5453 5459
+ 1236 1
= 5461 17
imp 5462 89
all 5463
imp 5464 89
= 5461 5
imp 5466 89
all 5467
imp 5468 89
imp 108 5469
imp 5465 5470
all 5471
spec 125 862 1378
spec 5472 1426 5473
spec 5460 1380 5474
= 1472 1426
spec 1438 830 1378
+ 1385 830
= 5478 1
+ 51 2038
= 1 1436
= 1436 1
* 1482 4379
= 5483 1
+ 4379 4636
= 5485 1
+ 51 4637
= 5487 216
= 4637 1
= 4642 216
+ 364 216
+ 51 1511
= 5491 5492
+ 5 4005
= 5147 5494
all 5495
spec 34 127 1378
spec 5496 51 5497
spec 5493 1491 5498
refl 1505
law 5500
subst 5490 1504 1726 5499 5501
spec 5493 1492 5498
subst 5489 1505 2038 5502 5503
refl 1499
law 5505
subst 5488 1498 2038 5504 5506
+ 4379 1
= 5508 5492
spec 1532 127 1533
spec 5509 1493 5510
subst 5486 1499 5480 5507 5511
* 51 4379
* 1481 4379
+ 5513 5514
= 5515 1
+ 4379 5514
= 5517 5508
= 5514 1
+ 4379 4379
= 5520 1
= 4663 216
spec 5493 127 5498
refl 1554
law 5524
subst 5522 1553 1492 5523 5525
spec 5509 1485 5510
subst 5521 1554 1493 5526 5527
+ 5513 5513
= 5529 1
+ 4379 5513
= 5531 5508
= 5513 1
+ 1569 4061
= 5534 1
+ 51 4061
= 5536 216
refl 1576
law 5538
subst 5537 1572 127 5188 5539
= 5534 5324
refl 1573
law 5542
subst 5541 1569 51 1584 5543
subst 5535 1576 1485 5540 5544
spec 1591 127 1598
subst 5533 1573 1485 5545 5546
refl 1566
law 5548
subst 5532 1540 1485 5547 5549
+ 1 5513
= 5529 5551
refl 1563
law 5553
subst 5552 1540 1485 5547 5554
subst 5530 1566 1549 5550 5555
spec 1612 1485 1618
subst 5519 1563 1549 5556 5557
subst 5519 1549 1493 5528 5558
refl 1545
law 5560
subst 5518 1541 1493 5559 5561
+ 1 5514
= 5515 5563
refl 1542
law 5565
subst 5564 1540 1485 5547 5566
subst 5516 1545 1494 5562 5567
spec 1633 1485 1634
subst 5484 1542 1494 5568 5569
subst 5484 1494 5480 5512 5570
* 1482 563
= 5572 1631
= 563 1
+ 1 364
= 1511 5575
spec 15 127 1378
spec 5576 51 5577
= 1 4382
= 4382 1
+ 364 0
s 5581
= 5582 193
add0 127
law 5584
refl 1653
law 5586
subst 5583 1652 127 5585 5587
addS 127 0
law 5589
subst 5580 1653 561 5588 5590
refl 1647
law 5592
subst 5579 1647 561 5591 5593
subst 5574 1647 1485 5578 5594
refl 1639
law 5596
subst 5573 561 1485 5595 5597
* 1 563
= 1436 5599
refl 1426
law 5601
subst 5600 831 1482 1717 5602
subst 5482 1639 1486 5598 5603
subst 5482 1486 5480 5571 5604
subst 5481 1426 5480 5605 5602
+ 4357 1481
= 5607 1
+ 51 4630
= 5609 216
= 4630 1
= 4652 1511
= 4651 1
= 4658 1
spec 5493 1485 5498
subst 5614 1554 1493 5526 5615
= 4673 1511
= 4672 1
= 4678 216
refl 1755
law 5620
subst 5619 1647 1485 5578 5621
spec 5493 51 5498
subst 5618 1755 1743 5622 5623
refl 1751
law 5625
subst 5617 1750 1743 5624 5626
+ 3973 1
+ 364 1511
= 5628 5629
spec 5149 127 5150
spec 5630 1481 5631
subst 5613 1751 1744 5627 5632
subst 5613 1744 1493 5616 5633
refl 1738
law 5635
subst 5612 1737 1493 5634 5636
+ 3974 1
+ 364 5628
= 5638 5639
spec 5149 1491 5150
spec 5640 1481 5641
subst 5611 1738 1498 5637 5642
subst 5611 1498 2038 5504 5643
refl 1732
law 5645
subst 5610 1731 2038 5644 5646
+ 4357 1
+ 51 5638
= 5648 5649
spec 1532 1725 1533
spec 5650 1481 5651
subst 5608 1732 5480 5647 5652
+ 4357 830
= 5654 5648
refl 1796
law 5656
subst 5655 830 1481 1712 5657
= 5478 1801
= 1385 1
= 4360 1
= 4374 1511
= 4373 1
= 4383 1511
refl 1814
law 5665
subst 5664 1647 1485 5578 5666
spec 5630 51 5631
subst 5663 1814 1553 5667 5668
subst 5663 1553 1492 5523 5669
refl 1810
law 5671
subst 5662 1809 1492 5670 5672
spec 5640 51 5641
subst 5661 1810 1504 5673 5674
subst 5661 1504 1726 5499 5675
s 1725
= 1 4360
+ 3974 0
s 5679
= 5680 193
add0 1725
law 5682
refl 1833
law 5684
subst 5681 1832 1725 5683 5685
addS 1725 0
law 5687
subst 5661 1833 5677 5686 5688
refl 1805
law 5690
subst 5678 1805 5677 5689 5691
= 1385 193
refl 862
law 5694
subst 5693 861 1725 5348 5695
subst 5660 5677 1805 5692 5696
subst 5660 1805 1726 5676 5697
refl 1472
law 5699
subst 5659 862 1726 5698 5700
subst 5479 1796 1727 5658 5701
subst 5479 1727 5480 5653 5702
subst 5479 5480 1426 5606 5703
mp 5476 5477 5704
intro 5705
mp 1440 5475 5706
= 989 512
imp 5708 89
all 5709
imp 5710 89
= 1235 5
imp 5712 89
all 5713
imp 5714 89
= 5454 1916
imp 5716 89
all 5717
imp 5718 89
imp 5715 5719
imp 1911 5720
spec 1931 561 1945
spec 5721 364 5722
mp 1911 5723 1948
mp 5711 5724 1378
mp 5448 5707 5725
mp 1390 5444 5726
mp 4288 5727 1378
subst 5105 3971 1151 5399 5728
mp 4970 5090 5729
mp 4958 5730 1378
subst 4940 1 112 5731 1378
mp 4925 1378 5732
intro 5733
gen 5734
mp 4896 4913 5735
intro 5736
dne 5737
mp 1113 1378 5738
imp 4525 89
all 5740
spec 4899 1999 4912
= 665 4512
imp 5743 89
all 5744
imp 5745 89
+ 4517 112
= 843 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
* 1008 843
s 5755
= 7 5756
imp 5757 89
all 5758
imp 5759 89
* 1 5756
+ 5761 5
= 1068 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 5760 5767
imp 5768 89
+ 4942 51
s 5770
* 5771 690
s 5772
= 665 5773
imp 5774 89
all 5775
imp 5776 89
* 1 5773
+ 5778 112
= 739 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5777 5784
imp 5785 89
= 7 5773
imp 5787 89
all 5788
imp 5789 89
+ 5778 5
= 739 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5790 5796
imp 5797 89
+ 4972 51
s 5799
* 5800 739
s 5801
= 169 5802
imp 5803 89
all 5804
imp 5805 89
* 1 5802
+ 5807 17
= 780 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5806 5813
imp 5814 89
= 7 5802
imp 5816 89
all 5817
imp 5818 89
+ 5807 5
= 780 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5819 5825
imp 5826 89
imp 5827 104
imp 5815 5828
+ 5004 51
s 5830
* 5831 780
s 5832
= 169 5833
imp 5834 89
all 5835
imp 5836 89
* 1 5833
+ 5838 17
= 843 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5837 5844
imp 5845 89
= 7 5833
imp 5847 89
all 5848
imp 5849 89
+ 5838 5
= 843 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5850 5856
imp 5857 89
imp 5858 104
imp 5846 5859
all 5860
spec 5066 1168 5087
spec 5861 1 5862
spec 5829 17 5863
= 4526 1
+ 51 4336
= 1 5770
= 5770 1
+ 364 5240
+ 364 5869
+ 364 5870
+ 5871 51
= 5872 1
spec 5493 4335 5498
+ 5870 51
+ 364 5875
= 5876 1511
= 5875 1
spec 5493 4334 5498
+ 5869 51
+ 364 5880
= 5881 1511
= 5880 1
spec 5493 4128 5498
+ 5240 51
+ 364 5885
= 5886 1511
= 5885 1
+ 519 216
+ 51 4009
= 5889 5890
spec 5131 51 5132
spec 5891 3988 5892
+ 5112 51
+ 519 5894
= 5895 4009
= 5894 1
spec 5891 512 5892
+ 519 51
+ 519 5899
= 5900 4009
spec 5226 51 5227
refl 4385
law 5903
subst 5901 4384 4659 5902 5904
spec 5292 51 5298
subst 5897 4385 4664 5905 5906
subst 5897 4664 4638 5898 5907
refl 4376
law 5909
subst 5896 4375 4638 5908 5910
spec 5307 51 5308
subst 5888 4376 4643 5911 5912
subst 5888 4643 4617 5893 5913
refl 4363
law 5915
subst 5887 4362 4617 5914 5916
+ 5869 1
+ 364 5305
= 5918 5919
spec 5149 4128 5150
spec 5920 51 5921
subst 5883 4363 4622 5917 5922
subst 5883 4622 4596 5884 5923
refl 4354
law 5925
subst 5882 4353 4596 5924 5926
+ 5870 1
+ 364 5918
= 5928 5929
spec 5149 4334 5150
spec 5930 51 5931
subst 5878 4354 4601 5927 5932
subst 5878 4601 4575 5879 5933
refl 4345
law 5935
subst 5877 4344 4575 5934 5936
+ 5871 1
+ 364 5928
= 5938 5939
spec 5149 4335 5150
spec 5940 51 5941
subst 5873 4345 4580 5937 5942
subst 5873 4580 5866 5874 5943
= 5770 2064
refl 1168
law 5946
subst 5945 1151 4336 5238 5947
subst 5868 4337 5866 5944 5948
subst 5867 1168 5866 5949 5947
+ 5240 4357
= 5951 1
+ 51 5243
+ 519 5953
= 5954 1
+ 51 5244
= 5956 216
refl 4445
law 5958
subst 5957 4134 4336 5247 5959
spec 5891 4133 5892
subst 5955 4445 5866 5960 5961
+ 5112 4357
+ 519 5963
= 5964 4009
= 5963 1
+ 51 5253
+ 519 5967
= 5968 1
+ 51 5254
= 5970 216
refl 4464
law 5972
subst 5971 4149 4133 5266 5973
spec 5891 4148 5892
subst 5969 4464 4441 5974 5975
+ 519 4357
+ 519 5977
= 5978 4009
= 5977 1
+ 51 5267
= 5981 216
refl 4478
law 5983
subst 5982 4166 4148 5286 5984
spec 5891 1725 5892
subst 5980 4478 4460 5985 5986
refl 4474
law 5988
subst 5979 4473 4460 5987 5989
spec 5292 1726 5298
subst 5966 4474 4461 5990 5991
subst 5966 4461 4441 5976 5992
refl 4455
law 5994
subst 5965 4454 4441 5993 5995
spec 5307 1726 5308
subst 5952 4455 4442 5996 5997
subst 5952 4442 5866 5962 5998
+ 5240 1960
= 6000 5305
= 1960 1
= 1960 2064
refl 878
law 6004
subst 6003 861 1725 5348 6005
subst 6002 1805 1726 5676 6006
refl 4498
law 6008
subst 6001 878 1726 6007 6009
+ 1 1960
= 4526 6011
refl 4328
law 6013
subst 6012 990 4128 5393 6014
subst 5865 4498 4437 6010 6015
subst 5865 4437 5866 5999 6016
subst 5865 5866 1168 5950 6017
= 2016 832
imp 6019 89
all 6020
imp 6021 89
+ 981 1007
s 6023
* 6024 739
s 6025
= 7 6026
imp 6027 89
all 6028
imp 6029 89
* 1 6026
+ 6031 5
= 780 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6030 6037
imp 6038 89
imp 5769 6039
imp 6022 6040
spec 5442 878 1378
spec 6041 1 6042
= 2016 5449
imp 6044 89
all 6045
imp 6046 89
imp 5458 2024
imp 6047 6048
+ 1253 1
= 6050 17
imp 6051 89
all 6052
imp 6053 89
= 6050 5
imp 6055 89
all 6056
imp 6057 89
imp 108 6058
imp 6054 6059
all 6060
spec 125 879 1378
spec 6061 1426 6062
spec 6049 1380 6063
= 2035 1426
spec 2007 51 1378
+ 1961 51
= 6067 1
+ 4615 51
= 6069 1
+ 4357 51
+ 51 6071
= 6072 216
= 6071 1
+ 51 4360
= 6075 216
refl 2048
law 6077
subst 6076 1805 1726 5676 6078
spec 5650 51 5651
subst 6074 2048 2038 6079 6080
refl 2044
law 6082
subst 6073 2043 2038 6081 6083
+ 4615 1
+ 51 5648
= 6085 6086
spec 1532 1726 1533
spec 6087 51 6088
subst 6070 2044 5480 6084 6089
= 6067 2064
= 1961 1
s 1726
= 1 6071
+ 4357 0
s 6095
= 6096 193
add0 1726
law 6098
refl 2072
law 6100
subst 6097 2071 1726 6099 6101
addS 1726 0
law 6103
subst 6074 2072 6093 6102 6104
refl 2043
law 6106
subst 6094 2043 6093 6105 6107
= 1961 193
refl 879
law 6110
subst 6109 878 1726 6007 6111
subst 6092 6093 2043 6108 6112
subst 6092 2043 2038 6081 6113
refl 2035
law 6115
subst 6091 879 2038 6114 6116
subst 6068 2039 5480 6090 6117
subst 6068 5480 1426 5606 6118
mp 6065 6066 6119
intro 6120
mp 2009 6064 6121
mp 5448 6122 5725
mp 1966 6043 6123
mp 4525 6124 1378
subst 5105 4328 1168 6018 6125
mp 5798 5864 6126
mp 5786 6127 1378
subst 5769 1 17 6128 1378
mp 5754 1378 6129
intro 6130
gen 6131
mp 5741 5742 6132
intro 6133
dne 6134
mp 1128 1378 6135
imp 4818 89
all 6137
spec 4899 2153 4912
= 169 4805
imp 6140 89
all 6141
imp 6142 89
+ 4810 17
= 843 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6143 6149
imp 6150 89
* 1025 843
s 6152
= 7 6153
imp 6154 89
all 6155
imp 6156 89
* 1 6153
+ 6158 5
= 1068 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6157 6164
imp 6165 89
+ 4942 830
s 6167
* 6168 690
s 6169
= 169 6170
imp 6171 89
all 6172
imp 6173 89
* 1 6170
+ 6175 17
= 739 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6174 6181
imp 6182 89
= 7 6170
imp 6184 89
all 6185
imp 6186 89
+ 6175 5
= 739 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6187 6193
imp 6194 89
+ 4972 830
s 6196
* 6197 739
s 6198
= 169 6199
imp 6200 89
all 6201
imp 6202 89
* 1 6199
+ 6204 17
= 780 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
= 7 6199
imp 6213 89
all 6214
imp 6215 89
+ 6204 5
= 780 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6216 6222
imp 6223 89
imp 6224 104
imp 6212 6225
+ 5004 830
s 6227
* 6228 780
s 6229
= 169 6230
imp 6231 89
all 6232
imp 6233 89
* 1 6230
+ 6235 17
= 843 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6234 6241
imp 6242 89
= 7 6230
imp 6244 89
all 6245
imp 6246 89
+ 6235 5
= 843 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6247 6253
imp 6254 89
imp 6255 104
imp 6243 6256
all 6257
spec 5066 1185 5087
spec 6258 1 6259
spec 6226 5 6260
= 4819 1
+ 51 5866
= 1 6167
= 6167 1
+ 5871 1481
= 6266 1
+ 51 5870
+ 51 6268
+ 364 6269
= 6270 1
+ 364 6268
+ 51 6272
= 6273 216
refl 4581
law 6275
subst 6274 4580 5866 5874 6276
spec 5493 4575 5498
subst 6271 4581 6263 6277 6278
+ 5870 1481
+ 364 6280
= 6281 1511
= 6280 1
+ 51 5869
+ 51 6284
+ 364 6285
= 6286 1
+ 364 6284
+ 51 6288
= 6289 216
refl 4602
law 6291
subst 6290 4601 4575 5879 6292
spec 5493 4596 5498
subst 6287 4602 4576 6293 6294
+ 5869 1481
+ 364 6296
= 6297 1511
= 6296 1
+ 51 5240
+ 51 6300
+ 364 6301
= 6302 1
+ 364 6300
+ 51 6304
= 6305 216
refl 4623
law 6307
subst 6306 4622 4596 5884 6308
spec 5493 4617 5498
subst 6303 4623 4597 6309 6310
+ 5240 1481
+ 364 6312
= 6313 1511
= 6312 1
+ 51 5112
+ 51 6316
+ 519 6317
= 6318 1
+ 519 6316
+ 51 6320
= 6321 216
refl 4644
law 6323
subst 6322 4643 4617 5893 6324
spec 5891 4638 5892
subst 6319 4644 4618 6325 6326
+ 5112 1481
+ 519 6328
= 6329 4009
= 6328 1
+ 51 519
+ 51 6332
+ 519 6333
= 6334 1
+ 519 6332
+ 51 6336
= 6337 216
refl 4665
law 6339
subst 6338 4664 4638 5898 6340
spec 5891 4659 5892
subst 6335 4665 4639 6341 6342
+ 519 1481
+ 519 6344
= 6345 4009
= 6344 1
+ 51 5899
= 6348 216
refl 4679
law 6350
subst 6349 4384 4659 5902 6351
spec 5891 51 5892
subst 6347 4679 4660 6352 6353
refl 4675
law 6355
subst 6346 4674 4660 6354 6356
spec 5292 1481 5298
subst 6331 4675 4661 6357 6358
subst 6331 4661 4639 6343 6359
refl 4654
law 6361
subst 6330 4653 4639 6360 6362
spec 5307 1481 5308
subst 6315 4654 4640 6363 6364
subst 6315 4640 4618 6327 6365
refl 4633
law 6367
subst 6314 4632 4618 6366 6368
spec 5920 1481 5921
subst 6299 4633 4619 6369 6370
subst 6299 4619 4597 6311 6371
refl 4612
law 6373
subst 6298 4611 4597 6372 6374
spec 5930 1481 5931
subst 6283 4612 4598 6375 6376
subst 6283 4598 4576 6295 6377
refl 4591
law 6379
subst 6282 4590 4576 6378 6380
spec 5940 1481 5941
subst 6267 4591 4577 6381 6382
subst 6267 4577 6263 6279 6383
+ 5871 830
= 6385 5938
refl 4717
law 6387
subst 6386 830 1481 1712 6388
= 6167 1801
refl 1185
law 6391
subst 6390 1151 4336 5238 6392
subst 6265 4717 4571 6389 6393
subst 6265 4571 6263 6384 6394
subst 6264 1185 6263 6395 6392
+ 5240 4615
= 6397 1
+ 51 5953
+ 519 6399
= 6400 1
+ 51 5954
= 6402 216
refl 4738
law 6404
subst 6403 4442 5866 5962 6405
spec 5891 4441 5892
subst 6401 4738 6263 6406 6407
+ 5112 4615
+ 519 6409
= 6410 4009
= 6409 1
+ 51 5967
+ 519 6413
= 6414 1
+ 51 5968
= 6416 216
refl 4757
law 6418
subst 6417 4461 4441 5976 6419
spec 5891 4460 5892
subst 6415 4757 4734 6420 6421
+ 519 4615
+ 519 6423
= 6424 4009
= 6423 1
+ 51 5977
= 6427 216
refl 4771
law 6429
subst 6428 4473 4460 5987 6430
spec 5891 1726 5892
subst 6426 4771 4753 6431 6432
refl 4767
law 6434
subst 6425 4766 4753 6433 6435
spec 5292 2038 5298
subst 6412 4767 4754 6436 6437
subst 6412 4754 4734 6422 6438
refl 4748
law 6440
subst 6411 4747 4734 6439 6441
spec 5307 2038 5308
subst 6398 4748 4735 6442 6443
subst 6398 4735 6263 6408 6444
+ 5240 2114
= 6446 5305
= 2114 1
+ 3974 830
= 6449 5638
refl 2218
law 6451
subst 6450 830 1481 1712 6452
= 2114 1801
refl 895
law 6455
subst 6454 861 1725 5348 6456
subst 6448 2218 1731 6453 6457
subst 6448 1731 2038 5644 6458
refl 4791
law 6460
subst 6447 895 2038 6459 6461
+ 1 2114
= 4819 6463
refl 4565
law 6465
subst 6464 990 4128 5393 6466
subst 6262 4791 4730 6462 6467
subst 6262 4730 6263 6445 6468
subst 6262 6263 1185 6396 6469
= 2170 832
imp 6471 89
all 6472
imp 6473 89
+ 981 1024
s 6475
* 6476 739
s 6477
= 7 6478
imp 6479 89
all 6480
imp 6481 89
* 1 6478
+ 6483 5
= 780 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6482 6489
imp 6490 89
imp 6166 6491
imp 6474 6492
spec 5442 895 1378
spec 6493 1 6494
= 2170 5449
imp 6496 89
all 6497
imp 6498 89
imp 5458 2178
imp 6499 6500
+ 1270 1
= 6502 17
imp 6503 89
all 6504
imp 6505 89
= 6502 5
imp 6507 89
all 6508
imp 6509 89
imp 108 6510
imp 6506 6511
all 6512
spec 125 896 1378
spec 6513 1426 6514
spec 6501 1380 6515
= 2189 1426
spec 2161 0 1378
+ 2115 0
= 6519 1
+ 5480 0
add0 5480
law 6522
= 6519 2194
= 2115 1
s 2038
= 1 6069
+ 4615 0
s 6528
= 6529 193
add0 2038
law 6531
refl 2202
law 6533
subst 6530 2201 2038 6532 6534
addS 2038 0
law 6536
subst 6070 2202 6526 6535 6537
refl 2039
law 6539
subst 6527 2039 6526 6538 6540
= 2115 193
refl 896
law 6543
subst 6542 895 2038 6459 6544
subst 6525 6526 2039 6541 6545
subst 6525 2039 5480 6090 6546
refl 2189
law 6548
subst 6524 896 5480 6547 6549
subst 6520 6521 5480 6523 6550
subst 6520 5480 1426 5606 6551
mp 6517 6518 6552
intro 6553
mp 2163 6516 6554
mp 5448 6555 5725
mp 2120 6495 6556
mp 4818 6557 1378
subst 5105 4565 1185 6470 6558
mp 6195 6261 6559
mp 6183 6560 1378
subst 6166 1 5 6561 1378
mp 6151 1378 6562
intro 6563
gen 6564
mp 6138 6139 6565
intro 6566
dne 6567
mp 1143 6136 6568
intro 6569
mp 1146 5739 6570
intro 6571
intro 6572
mp 1201 1378 1378
intro 6574
intro 6575
mp 1203 1378 6576
intro 6577
dne 6578
mp 1201 6573 6579
intro 6580
mp 1184 1378 1378
intro 6582
intro 6583
mp 1203 1378 6584
intro 6585
dne 6586
mp 1184 6581 6587
intro 6588
mp 1204 1378 1378
intro 6590
intro 6591
mp 1206 1378 6592
intro 6593
dne 6594
mp 1204 6589 6595
intro 6596
mp 1167 1378 1378
intro 6598
intro 6599
mp 1206 1378 6600
intro 6601
dne 6602
mp 1167 6597 6603
intro 6604
mp 1207 6605 1378
intro 6606
intro 6607
intro 6608
gen 6609
gen 6610
gen 6611
gen 6612
gen 6613
gen 6614
gen 6615
gen 6616
gen 6617
gen 6618
mp 1233 1378 6619
* 2673 739
s 6621
= 2672 6622
imp 6623 89
all 6624
imp 6625 89
* 1 6622
+ 6627 519
= 780 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6626 6633
imp 6634 89
= 7 6622
imp 6636 89
all 6637
imp 6638 89
+ 6627 5
= 780 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6639 6645
imp 6646 89
= 512 1
imp 6647 6648
imp 6635 6649
* 2840 780
s 6651
= 169 6652
imp 6653 89
all 6654
imp 6655 89
* 1 6652
+ 6657 17
= 843 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6656 6663
imp 6664 89
= 7 6652
imp 6666 89
all 6667
imp 6668 89
+ 6657 5
= 843 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6669 6675
imp 6676 89
imp 6677 104
imp 6665 6678
all 6679
spec 5066 990 5087
spec 6680 364 6681
spec 6650 17 6682
mp 1251 6683 1378
mp 1303 6684 1378
mp 1334 1378 6685
* 2690 739
s 6687
= 1235 6688
imp 6689 89
all 6690
imp 6691 89
* 1 6688
+ 6693 512
= 780 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6692 6699
imp 6700 89
= 7 6688
imp 6702 89
all 6703
imp 6704 89
+ 6693 5
= 780 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6705 6711
imp 6712 89
= 364 1
imp 6713 6714
imp 6701 6715
* 2769 780
s 6717
= 169 6718
imp 6719 89
all 6720
imp 6721 89
* 1 6718
+ 6723 17
= 843 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6722 6729
imp 6730 89
= 7 6718
imp 6732 89
all 6733
imp 6734 89
+ 6723 5
= 843 6736
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 6735 6741
imp 6742 89
imp 6743 104
imp 6731 6744
all 6745
spec 5066 1007 5087
spec 6746 127 6747
spec 6716 5 6748
mp 1268 6749 1378
mp 1315 6750 1378
mp 1335 1378 6751
* 2707 739
s 6753
= 989 6754
imp 6755 89
all 6756
imp 6757 89
* 1 6754
+ 6759 364
= 780 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6758 6765
imp 6766 89
= 7 6754
imp 6768 89
all 6769
imp 6770 89
+ 6759 5
= 780 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6771 6777
imp 6778 89
= 127 1
imp 6779 6780
imp 6767 6781
* 2869 780
s 6783
= 169 6784
imp 6785 89
all 6786
imp 6787 89
* 1 6784
+ 6789 17
= 843 6790
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 6788 6795
imp 6796 89
= 7 6784
imp 6798 89
all 6799
imp 6800 89
+ 6789 5
= 843 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6801 6807
imp 6808 89
imp 6809 104
imp 6797 6810
all 6811
spec 5066 1024 5087
spec 6812 112 6813
spec 6782 1 6814
mp 1285 6815 1378
mp 1327 6816 1378
mp 1336 6752 6817
intro 6818
mp 1339 6686 6819
intro 6820
intro 6821
mp 1327 1378 1378
intro 6823
intro 6824
mp 1329 1378 6825
intro 6826
dne 6827
mp 1327 6822 6828
intro 6829
mp 1315 1378 1378
intro 6831
intro 6832
mp 1329 1378 6833
intro 6834
dne 6835
mp 1315 6830 6836
intro 6837
mp 1330 1378 1378
intro 6839
intro 6840
mp 1332 1378 6841
intro 6842
dne 6843
mp 1330 6838 6844
intro 6845
mp 1303 1378 1378
intro 6847
intro 6848
mp 1332 1378 6849
intro 6850
dne 6851
mp 1303 6846 6852
intro 6853
mp 1333 6854 1378
intro 6855
mp 1285 1378 1378
intro 6857
intro 6858
mp 1287 1378 6859
intro 6860
dne 6861
mp 1285 6856 6862
intro 6863
mp 1268 1378 1378
intro 6865
intro 6866
mp 1287 1378 6867
intro 6868
dne 6869
mp 1268 6864 6870
intro 6871
mp 1288 1378 1378
intro 6873
intro 6874
mp 1290 1378 6875
intro 6876
dne 6877
mp 1288 6872 6878
intro 6879
mp 1251 1378 1378
intro 6881
intro 6882
mp 1290 1378 6883
intro 6884
dne 6885
mp 1251 6880 6886
intro 6887
mp 1291 6888 1378
intro 6889
intro 6890
gen 6891
gen 6892
gen 6893
gen 6894
gen 6895
gen 6896
gen 6897
gen 6898
gen 6899
mp 1353 6620 6900
intro 6901
mp 1356 4894 6902
intro 6903
mp 1359 3952 6904
intro 6905
mp 1362 2529 6906
intro 6907
mp 1365 2295 6908
intro 6909
intro 6910
= 169 563
imp 6912 89
all 6913
imp 6914 89
imp 6915 811
all 6916
all 6917
imp 6918 89
imp 793 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 823 6927
all 6928
imp 748 264
imp 511 6930
all 6931
all 6932
= 169 0
imp 6934 89
all 6935
imp 6936 89
+ 364 17
s 6938
* 6939 112
s 6940
= 7 6941
imp 6942 89
all 6943
imp 6944 89
* 1 6941
+ 6946 5
= 127 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6945 6952
imp 6953 89
imp 528 6954
imp 6937 6955
all 6956
all 6957
imp 6958 89
imp 6933 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
ind 823
= 169 127
imp 6969 89
all 6970
imp 6971 89
= 690 257
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 246 6977
imp 6978 89
imp 699 6979
imp 6972 6980
all 6981
all 6982
* 721 112
s 6984
= 7 6985
imp 6986 89
all 6987
imp 6988 89
* 1 6985
+ 6990 5
= 690 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6989 6996
imp 6997 89
imp 2755 6998
imp 6937 6999
all 7000
all 7001
imp 7002 89
imp 6983 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
spec 6965 127 1378
imp 528 528
imp 756 7010
all 7011
all 7012
+ 112 17
s 7014
* 7015 512
s 7016
= 7 7017
imp 7018 89
all 7019
imp 7020 89
* 1 7017
+ 7022 5
= 519 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7021 7028
imp 7029 89
imp 763 7030
imp 6937 7031
all 7032
all 7033
imp 7034 89
imp 7013 7035
imp 7036 89
spec 7006 112 1378
intro 1378
intro 7039
gen 7040
gen 7041
mp 7013 1378 7042
= 169 17
imp 7044 89
all 7045
imp 7046 89
spec 181 5 1378
= 2 17
imp 7049 89
all 7050
imp 7051 89
= 665 0
imp 7053 89
all 7054
imp 7055 89
imp 97 3266
imp 7056 7057
spec 3279 0 3280
spec 7058 5 7059
mp 6937 7060 1378
spec 97 5 1378
mp 7052 7061 7062
mp 7047 7048 7063
intro 7064
dne 7065
intro 7066
intro 7067
gen 7068
gen 7069
mp 7034 7043 7070
intro 7071
mp 7037 7038 7072
intro 7073
mp 7008 7009 7074
intro 7075
mp 6967 6968 7076
= 169 519
imp 7078 89
all 7079
imp 7080 89
imp 7081 2553
all 7082
all 7083
= 169 1234
imp 7085 89
all 7086
imp 7087 89
+ 519 17
s 7089
* 7090 112
s 7091
= 7 7092
imp 7093 89
all 7094
imp 7095 89
* 1 7092
+ 7097 5
= 127 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7096 7103
imp 7104 89
imp 748 7105
imp 7088 7106
all 7107
all 7108
imp 7109 89
imp 7084 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
= 169 690
imp 7119 89
all 7120
imp 7121 89
imp 7122 2566
all 7123
all 7124
= 169 2671
imp 7126 89
all 7127
imp 7128 89
+ 690 17
s 7130
* 7131 112
s 7132
= 7 7133
imp 7134 89
all 7135
imp 7136 89
* 1 7133
+ 7138 5
= 127 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7137 7144
imp 7145 89
imp 789 7146
imp 7129 7147
all 7148
all 7149
imp 7150 89
imp 7125 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
* 561 512
s 7160
= 7 7161
imp 7162 89
all 7163
imp 7164 89
* 1 7161
+ 7166 5
= 519 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7165 7172
imp 7173 89
imp 7174 89
all 7175
imp 699 89
all 7177
imp 7178 89
= 739 257
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 246 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
all 7189
spec 274 364 1378
spec 7190 127 7191
spec 7179 17 7192
= 169 739
imp 7194 89
all 7195
imp 7196 89
imp 7197 2834
all 7198
all 7199
= 169 2838
imp 7201 89
all 7202
imp 7203 89
+ 739 17
s 7205
* 7206 112
s 7207
= 7 7208
imp 7209 89
all 7210
imp 7211 89
* 1 7208
+ 7213 5
= 127 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7212 7219
imp 7220 89
imp 852 7221
imp 7204 7222
all 7223
all 7224
imp 7225 89
imp 7200 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
+ 519 512
s 7235
* 7236 5
s 7237
= 665 7238
imp 7239 89
all 7240
imp 7241 89
* 1 7238
+ 7243 112
= 17 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7242 7249
imp 7250 89
+ 739 690
= 169 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 2791
all 7257
all 7258
imp 7259 89
imp 7251 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
+ 690 519
s 7268
* 7269 5
s 7270
= 665 7271
imp 7272 89
all 7273
imp 7274 89
* 1 7271
+ 7276 112
= 17 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7275 7282
imp 7283 89
+ 780 739
= 169 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 700
all 7290
all 7291
imp 7292 89
imp 7284 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 683 6930
all 7302
all 7303
imp 7304 89
imp 679 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
all 7313
+ 127 112
= 780 692
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 689 7320
imp 7321 89
imp 7322 264
imp 683 7323
all 7324
all 7325
imp 7326 89
imp 679 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
all 7335
all 7336
spec 715 17 1378
spec 7337 5 7338
spec 7314 7315 7339
spec 7301 1 7340
= 169 780
imp 7342 89
all 7343
imp 7344 89
imp 7345 2905
all 7346
all 7347
= 169 2909
imp 7349 89
all 7350
imp 7351 89
+ 780 17
s 7353
* 7354 112
s 7355
= 7 7356
imp 7357 89
all 7358
imp 7359 89
* 1 7356
+ 7361 5
= 127 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7360 7367
imp 7368 89
imp 1077 7369
imp 7352 7370
all 7371
all 7372
imp 7373 89
imp 7348 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
= 169 843
imp 7383 89
all 7384
imp 7385 89
imp 7386 3032
all 7387
all 7388
= 169 3036
imp 7390 89
all 7391
imp 7392 89
+ 843 17
s 7394
* 7395 112
s 7396
= 7 7397
imp 7398 89
all 7399
imp 7400 89
* 1 7397
+ 7402 5
= 127 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 7401 7408
imp 7409 89
imp 2323 7410
imp 7393 7411
all 7412
all 7413
imp 7414 89
imp 7389 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 2347 3178
imp 7345 7424
all 7425
all 7426
= 364 7362
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7360 7432
imp 7433 89
imp 1077 7434
imp 7352 7435
all 7436
all 7437
imp 7438 89
imp 7427 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
spec 7421 5 1378
spec 7442 1 1378
= 665 7285
imp 7447 89
all 7448
imp 7449 89
* 222 519
s 7451
= 7 7452
imp 7453 89
all 7454
imp 7455 89
* 1 7452
+ 7457 5
= 690 7458
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 7456 7463
imp 7464 89
imp 7465 624
imp 7450 7466
+ 843 780
= 169 7468
imp 7469 89
all 7470
imp 7471 89
imp 748 2755
imp 7472 7473
all 7474
spec 7475 5 1378
spec 7467 1 7476
+ 739 1
= 7478 7252
imp 7479 89
all 7480
imp 7481 89
= 665 780
imp 7483 89
all 7484
imp 7485 89
= 3461 5
imp 7487 89
all 7488
imp 7489 89
imp 7490 3266
imp 7486 7491
spec 3279 690 3280
spec 7492 7268 7493
mp 7197 7494 1378
= 7268 7268
spec 7480 519 1378
refl 7268
law 7498
mp 7496 7497 7499
intro 7500
mp 7482 7495 7501
mp 7256 7477 7502
* 222 2314
s 7504
= 7 7505
imp 7506 89
all 7507
imp 7508 89
* 1 7505
+ 7510 5
= 2338 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 7509 7516
imp 7517 89
imp 7518 7465
imp 7486 7519
imp 2372 748
imp 7386 7521
all 7522
spec 7523 5 1378
spec 7520 1 7524
mp 7197 7525 1378
mp 2323 7526 1378
mp 528 7503 7527
intro 7528
intro 7529
gen 7530
gen 7531
mp 7200 1378 7532
= 5 519
imp 7534 89
* 7206 512
s 7536
= 7 7537
imp 7538 89
all 7539
imp 7540 89
* 1 7537
+ 7542 5
= 519 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7541 7548
imp 7549 89
+ 7206 1
= 7551 7252
imp 7552 89
all 7553
imp 7554 89
+ 780 112
s 7556
+ 7557 1
= 7558 7285
imp 7559 89
all 7560
imp 7561 89
* 7557 519
s 7563
= 7 7564
imp 7565 89
all 7566
imp 7567 89
* 1 7564
+ 7569 5
= 690 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7568 7575
imp 7576 89
* 7557 127
s 7578
= 7 7579
imp 7580 89
all 7581
imp 7582 89
* 1 7579
+ 7584 5
= 364 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7583 7590
imp 7591 89
imp 7577 7592
imp 7562 7593
spec 7475 5293 1378
spec 7594 1 7595
= 7558 5
imp 7597 89
all 7598
imp 7599 89
+ 519 690
= 1 7252
+ 1 739
= 7478 7603
spec 15 690 1378
spec 7604 519 7605
subst 7602 7268 7601 7606 7499
+ 739 780
= 7 7608
imp 7609 89
all 7610
imp 7611 89
+ 5 690
= 1 7205
spec 7604 5 7605
refl 5293
law 7616
subst 7614 5293 7613 7615 7617
= 7478 739
imp 7619 89
all 7620
imp 7621 89
= 665 739
imp 7623 89
all 7624
imp 7625 89
+ 112 780
s 7627
+ 7628 1
+ 739 5
= 7629 7630
imp 7631 89
all 7632
imp 7633 89
imp 7490 7634
imp 7626 7635
= 562 780
imp 7637 89
all 7638
imp 7639 89
+ 780 5
= 722 7641
imp 7642 89
all 7643
imp 7644 89
imp 108 7645
imp 7640 7646
all 7647
= 989 112
imp 7649 89
all 7650
imp 7651 89
+ 6939 1
= 7653 135
imp 7654 89
all 7655
imp 7656 89
imp 108 7657
imp 7652 7658
all 7659
all 7660
spec 731 5 1378
spec 7661 519 7662
spec 7648 690 7663
spec 7636 690 7664
mp 7122 7665 1378
spec 92 690 1378
mp 7622 7666 7667
subst 7612 7613 5293 7618 7668
subst 7600 7601 7268 7607 7669
mp 7555 7596 7670
imp 5062 7577
imp 7626 7672
* 7395 690
s 7674
= 7 7675
imp 7676 89
all 7677
imp 7678 89
* 1 7675
+ 7680 5
= 739 7681
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 7679 7686
imp 7687 89
imp 2323 7688
imp 7345 7689
all 7690
spec 7691 5 1378
spec 7673 1 7692
mp 7122 7693 1378
mp 852 7694 1378
mp 7550 7671 7695
intro 7696
= 25 690
imp 7698 89
all 7699
imp 7700 89
= 17 1
imp 7702 89
imp 7703 3266
imp 121 7704
spec 210 5 1378
spec 7705 519 7706
= 665 6
imp 7708 89
all 7709
imp 7710 89
imp 7711 121
spec 306 5 1378
spec 7712 519 7713
mp 7204 7714 1378
mp 7701 7707 7715
mp 7535 7716 1378
mp 7122 7697 7717
mp 7221 1378 7718
intro 7719
s 7641
* 7721 127
s 7722
= 169 7723
imp 7724 89
all 7725
imp 7726 89
* 1 7723
+ 7728 17
= 364 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7727 7734
imp 7735 89
= 1 17
refl 5
law 7738
subst 7737 5 519 1378 7739
s 7285
* 7741 127
s 7742
= 7 7743
imp 7744 89
all 7745
imp 7746 89
* 1 7743
+ 7748 5
= 364 7749
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 7747 7754
imp 7755 89
* 2838 780
s 7757
= 7 7758
imp 7759 89
all 7760
imp 7761 89
* 1 7758
+ 7763 5
= 843 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7762 7769
imp 7770 89
= 989 7758
imp 7772 89
all 7773
imp 7774 89
+ 7763 364
= 843 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 7775 7781
imp 7782 89
* 2909 843
s 7784
= 1235 7785
imp 7786 89
all 7787
imp 7788 89
* 1 7785
+ 7790 512
= 1068 7791
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7789 7796
imp 7797 89
= 7 7785
imp 7799 89
all 7800
imp 7801 89
+ 7790 5
= 1068 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7802 7808
imp 7809 89
imp 7810 6714
imp 7798 7811
* 3036 1068
s 7813
= 169 7814
imp 7815 89
all 7816
imp 7817 89
* 1 7814
+ 7819 17
= 2314 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7818 7825
imp 7826 89
= 7 7814
imp 7828 89
all 7829
imp 7830 89
+ 7819 5
= 2314 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 7831 7837
imp 7838 89
imp 7839 104
imp 7827 7840
all 7841
= 169 7505
imp 7843 89
all 7844
imp 7845 89
+ 7510 17
= 2338 7847
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7846 7852
imp 7853 89
imp 7518 104
imp 7854 7855
all 7856
all 7857
= 2363 462
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 460 7863
imp 7864 89
= 2363 617
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 616 7870
imp 7871 89
imp 7872 104
imp 7865 7873
all 7874
all 7875
all 7876
spec 630 780 1378
spec 7877 739 7878
spec 7858 519 7879
spec 7842 127 7880
spec 7812 1 7881
mp 7783 7882 1378
* 6 843
s 7884
= 169 7885
imp 7886 89
all 7887
imp 7888 89
* 1 7885
+ 7890 17
= 1068 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7889 7896
imp 7897 89
subst 7898 5 519 1378 1378
mp 7771 7883 7899
subst 7756 127 1 7900 1378
subst 7736 519 5 7740 7901
mp 7221 1378 7902
intro 7903
mp 7535 7720 7904
intro 7905
dne 7906
intro 7907
intro 7908
gen 7909
gen 7910
mp 7225 7533 7911
intro 7912
mp 7228 7446 7913
intro 7914
mp 7444 7445 7915
intro 7916
intro 7917
mp 7259 1378 1378
intro 7919
intro 7920
mp 7261 1378 7921
intro 7922
dne 7923
mp 7259 7918 7924
intro 7925
mp 7251 1378 1378
intro 7927
intro 7928
mp 7261 1378 7929
intro 7930
dne 7931
mp 7251 7926 7932
intro 7933
mp 7262 7934 1378
mp 7423 1378 7935
intro 7936
gen 7937
mp 7264 1378 7938
intro 7939
dne 7940
mp 7382 1378 7941
intro 7942
gen 7943
mp 7267 7341 7944
intro 7945
dne 7946
mp 7234 1378 7947
intro 7948
gen 7949
mp 7176 7193 7950
intro 7951
dne 7952
intro 7953
mp 814 1378 1378
intro 7955
intro 7956
mp 816 1378 7957
intro 7958
dne 7959
mp 814 7954 7960
intro 7961
mp 793 1378 1378
intro 7963
intro 7964
mp 816 1378 7965
intro 7966
dne 7967
mp 793 7962 7968
intro 7969
mp 817 7970 1378
mp 7159 1378 7971
intro 7972
gen 7973
mp 819 1378 7974
intro 7975
dne 7976
mp 7118 1378 7977
intro 7978
gen 7979
mp 822 1378 7980
intro 7981
dne 7982
intro 7983
gen 7984
mp 6929 7077 7985
gen 7986
gen 7987
gen 7988
gen 7989
gen 7990
mp 829 6911 7991
intro 7992
imp 7465 89
all 7994
imp 748 89
all 7996
imp 7997 89
= 780 257
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 246 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
all 8008
spec 274 512 1378
spec 8009 364 8010
spec 7998 5 8011
= 169 7452
imp 8013 89
all 8014
imp 8015 89
+ 7457 17
= 690 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8016 8022
imp 8023 89
* 561 690
s 8025
= 7 8026
imp 8027 89
all 8028
imp 8029 89
* 1 8026
+ 8031 5
= 739 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8030 8037
imp 8038 89
= 169 384
imp 8040 89
all 8041
imp 8042 89
* 1 384
+ 8044 17
= 512 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8043 8050
imp 8051 89
= 7 384
imp 8053 89
all 8054
imp 8055 89
+ 8044 5
= 512 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8056 8062
imp 8063 89
= 169 7161
imp 8065 89
all 8066
imp 8067 89
+ 7166 17
= 519 8069
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 8068 8074
imp 8075 89
imp 7174 104
imp 8076 8077
* 563 519
s 8079
= 169 8080
imp 8081 89
all 8082
imp 8083 89
* 1 8080
+ 8085 17
= 690 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8084 8091
imp 8092 89
= 7 8080
imp 8094 89
all 8095
imp 8096 89
+ 8085 5
= 690 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8097 8103
imp 8104 89
imp 8105 104
imp 8093 8106
all 8107
= 169 3302
imp 8109 89
all 8110
imp 8111 89
+ 3307 17
= 739 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8112 8118
imp 8119 89
imp 3315 104
imp 8120 8121
all 8122
all 8123
= 780 462
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 460 8129
imp 8130 89
= 780 617
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 616 8136
imp 8137 89
imp 8138 104
imp 8131 8139
all 8140
all 8141
all 8142
spec 630 364 1378
spec 8143 127 8144
spec 8124 17 8145
spec 8108 1 8146
spec 8078 5 8147
= 665 127
imp 8149 89
all 8150
imp 8151 89
imp 8039 7174
imp 860 8153
imp 683 3323
all 8155
spec 8156 17 1378
spec 8154 1 8157
mp 8152 8158 1378
mp 7465 8159 1378
mp 8064 8148 8160
mp 8052 8161 1378
subst 8039 1 5 8162 1378
mp 8024 1378 8163
intro 8164
gen 8165
mp 7995 8012 8166
intro 8167
dne 8168
intro 8169
intro 8170
intro 8171
gen 8172
gen 8173
gen 8174
gen 8175
gen 8176
gen 8177
gen 8178
mp 773 7993 8179
intro 8180
+ 561 17
+ 8182 1
= 8183 135
imp 8184 89
all 8185
imp 8186 89
= 722 8182
imp 8188 89
all 8189
imp 8190 89
s 3969
+ 8192 1
+ 563 112
= 8193 8194
imp 8195 89
all 8196
imp 8197 89
+ 8194 1
= 8199 5
imp 8200 89
all 8201
imp 8202 89
= 8193 5
imp 8204 89
all 8205
imp 8206 89
imp 8203 8207
imp 8198 8208
s 1150
+ 8210 1
= 8211 17
imp 8212 89
all 8213
imp 8214 89
= 8211 5
imp 8216 89
all 8217
imp 8218 89
imp 108 8219
imp 8215 8220
all 8221
+ 222 5
s 135
spec 125 8224 1378
spec 8222 8223 8225
spec 8209 25 8226
= 8224 8223
= 721 1
imp 8229 8207
spec 110 8224 1378
spec 8230 8223 8231
= 1 8182
s 128
= 562 8234
spec 11 112 1378
spec 8235 5 8236
refl 8223
law 8238
subst 8233 8223 8224 8237 8239
mp 8228 8232 8240
mp 8191 8227 8241
= 989 127
imp 8243 89
all 8244
imp 8245 89
+ 127 5
= 8199 8247
imp 8248 89
all 8249
imp 8250 89
imp 121 8251
imp 8246 8252
= 1235 364
imp 8254 89
all 8255
imp 8256 89
+ 1234 17
+ 8258 1
= 8259 475
imp 8260 89
all 8261
imp 8262 89
imp 108 8263
imp 8257 8264
all 8265
= 2672 112
imp 8267 89
all 8268
imp 8269 89
+ 2671 17
+ 8271 1
= 8272 135
imp 8273 89
all 8274
imp 8275 89
imp 108 8276
imp 8270 8277
all 8278
all 8279
spec 144 222 1378
spec 8280 17 8281
spec 8266 5 8282
spec 8253 1 8283
mp 720 8284 1378
mp 108 8285 1378
mp 8187 8242 8286
intro 8287
intro 8288
gen 8289
gen 8290
gen 8291
gen 8292
mp 732 8181 8293
intro 8294
imp 363 322
imp 283 8296
all 8297
+ 6938 1
= 8299 5
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 8298 8304
imp 8305 89
imp 8306 89
imp 283 8307
imp 8308 89
imp 8309 89
all 8310
+ 512 112
+ 8312 1
= 8313 5
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 325 8318
imp 8319 89
imp 8320 89
imp 283 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
spec 335 113 1378
spec 8326 5 8327
* 563 5
s 8329
= 562 8330
imp 8331 89
all 8332
imp 8333 89
* 1 8330
+ 8335 127
= 17 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8334 8341
imp 8342 89
imp 7081 6930
all 8344
all 8345
imp 8346 89
imp 8343 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 699 650
imp 683 8356
all 8357
all 8358
imp 8359 89
all 8360
= 1511 5
imp 8362 89
all 8363
imp 8364 89
= 8 364
imp 8366 89
all 8367
imp 8368 89
imp 8369 322
imp 283 8370
all 8371
= 4005 5
imp 8373 89
all 8374
imp 8375 89
imp 748 650
imp 7081 8377
all 8378
all 8379
imp 8380 89
all 8381
imp 8382 89
imp 8376 8383
imp 8372 8384
imp 283 8385
= 4009 5
imp 8387 89
all 8388
imp 8389 89
imp 789 650
imp 511 8391
all 8392
all 8393
imp 8394 89
all 8395
imp 8396 89
imp 8390 8397
imp 325 8398
imp 283 8399
all 8400
= 5128 5
imp 8402 89
all 8403
imp 8404 89
= 843 521
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 518 8410
imp 8411 89
imp 8412 650
imp 511 8413
all 8414
all 8415
imp 8416 89
all 8417
imp 8418 89
imp 8405 8419
imp 325 8420
imp 283 8421
all 8422
all 8423
spec 663 127 1378
spec 8424 112 8425
spec 8401 17 8426
spec 8386 1 8427
mp 283 8428 1378
mp 8298 8429 1378
= 1511 6938
imp 8431 89
all 8432
imp 8433 89
= 4005 8312
imp 8435 89
all 8436
imp 8437 89
imp 8317 8376
imp 8438 8439
= 4009 17
imp 8441 89
all 8442
imp 8443 89
imp 108 8390
imp 8444 8445
all 8446
spec 125 127 1378
spec 8447 8247 8448
spec 8440 1 8449
= 8247 8247
spec 8432 5 1378
refl 8247
law 8453
mp 8451 8452 8454
intro 8455
mp 8434 8450 8456
mp 8303 8457 1378
mp 8365 8430 8458
* 1234 5
s 8460
= 989 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 364
= 17 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
imp 7122 790
all 8475
all 8476
imp 8477 89
imp 8474 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
* 563 112
s 8487
= 562 8488
imp 8489 89
all 8490
imp 8491 89
* 1 8488
+ 8493 127
= 5 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
imp 8492 8499
imp 8500 89
= 127 2748
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 2746 8506
imp 8507 89
= 112 2748
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 2746 8513
imp 8514 89
imp 8508 8515
imp 7081 8516
all 8517
all 8518
imp 8519 89
imp 8501 8520
imp 8521 89
imp 8522 89
all 8523
imp 8369 416
imp 283 8525
all 8526
= 8 512
imp 8528 89
all 8529
imp 8530 89
imp 8531 497
imp 283 8532
all 8533
* 1234 127
s 8535
= 169 8536
imp 8537 89
all 8538
imp 8539 89
* 1 8536
+ 8541 17
= 5 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8540 8547
imp 8548 89
= 364 521
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 518 8554
imp 8555 89
imp 8556 535
imp 7122 8557
all 8558
all 8559
imp 8560 89
imp 8549 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 318 8566
imp 8534 8567
imp 493 8568
imp 318 368
imp 283 8570
all 8571
= 5 8045
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8043 8577
imp 8578 89
= 512 692
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 689 8584
imp 8585 89
= 112 692
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 689 8591
imp 8592 89
imp 8586 8593
imp 511 8594
all 8595
all 8596
imp 8597 89
imp 8579 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 363 8603
imp 8572 8604
imp 359 8605
all 8606
spec 551 1 1378
spec 550 5 8608
spec 8607 112 8609
spec 8569 17 8610
mp 279 8611 1378
mp 8527 8612 1378
= 8313 17
imp 8614 89
all 8615
imp 8616 89
= 113 8312
imp 8618 89
all 8619
imp 8620 89
+ 519 127
= 128 8622
imp 8623 89
all 8624
imp 8625 89
+ 8622 1
= 8627 5
imp 8628 89
all 8629
imp 8630 89
imp 8631 635
imp 8626 8632
= 1511 17
imp 8634 89
all 8635
imp 8636 89
imp 108 8365
imp 8637 8638
all 8639
spec 125 17 1378
spec 8640 6938 8641
spec 8633 5 8642
+ 17 364
= 8644 6938
spec 8619 364 1378
+ 1 112
= 113 8647
spec 15 17 1378
spec 8648 364 8649
mp 8645 8646 8650
intro 8651
mp 8621 8643 8652
mp 8617 8653 1378
mp 117 8613 8654
* 2671 5
s 8656
= 1235 8657
imp 8658 89
all 8659
imp 8660 89
* 1 8657
+ 8662 512
= 17 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 8661 8668
imp 8669 89
imp 7197 2553
all 8671
all 8672
imp 8673 89
imp 8670 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
spec 8680 1 1378
imp 748 8515
imp 7081 8684
all 8685
all 8686
imp 8687 89
imp 8501 8688
imp 8689 89
spec 8481 17 1378
mp 8501 1378 1378
= 665 690
imp 8693 89
all 8694
imp 8695 89
= 364 3229
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 3227 8701
imp 8702 89
= 127 3229
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 3227 8708
imp 8709 89
imp 8703 8710
imp 8696 8711
= 364 692
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 689 8717
imp 8718 89
imp 8586 8719
imp 7197 8720
all 8721
spec 8722 5 1378
spec 8712 1 8723
mp 7081 8724 1378
* 222 739
s 8726
= 7 8727
imp 8728 89
all 8729
imp 8730 89
* 1 8727
+ 8732 5
= 780 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 8731 8738
imp 8739 89
imp 8740 8703
imp 8696 8741
imp 852 8586
imp 7197 8743
all 8744
spec 8745 5 1378
spec 8742 1 8746
mp 7081 8747 1378
mp 748 8748 1378
mp 8508 8725 8749
intro 8750
intro 8751
gen 8752
gen 8753
mp 8687 8692 8754
intro 8755
mp 8690 8691 8756
intro 8757
mp 8483 8683 8758
intro 8759
intro 8760
mp 8519 1378 1378
intro 8762
intro 8763
mp 8521 1378 8764
intro 8765
dne 8766
mp 8519 8761 8767
intro 8768
intro 8692
intro 8770
mp 8521 1378 8771
intro 8772
dne 8773
mp 8501 8769 8774
intro 8775
mp 8522 8776 1378
mp 8682 1378 8777
intro 8778
gen 8779
mp 8524 8655 8780
intro 8781
dne 8782
mp 8486 1378 8783
intro 8784
gen 8785
mp 8361 8459 8786
intro 8787
dne 8788
intro 8789
mp 8303 1378 1378
intro 8791
intro 8792
mp 8305 1378 8793
intro 8794
dne 8795
mp 8303 8790 8796
intro 8797
mp 8298 1378 1378
intro 8799
intro 8800
mp 8305 1378 8801
intro 8802
dne 8803
mp 8298 8798 8804
intro 8805
mp 8306 1378 1378
intro 8807
intro 8808
mp 8308 1378 8809
intro 8810
dne 8811
mp 8306 8806 8812
intro 8813
mp 283 1378 1378
intro 8815
intro 8816
mp 8308 1378 8817
intro 8818
dne 8819
mp 283 8814 8820
intro 8821
mp 8309 8822 1378
mp 8355 1378 8823
intro 8824
gen 8825
mp 8311 8328 8826
intro 8827
dne 8828
gen 8829
gen 8830
gen 8831
gen 8832
mp 716 8295 8833
intro 8834
imp 699 8515
imp 6972 8836
all 8837
all 8838
imp 8839 89
all 8840
imp 8841 89
imp 318 8842
all 8843
= 25 17
imp 8845 89
all 8846
imp 8847 89
spec 8843 5 1378
spec 92 5 1378
mp 8848 8849 8850
intro 8851
= 169 561
imp 8853 89
all 8854
imp 8855 89
imp 8856 8836
all 8857
all 8858
imp 8859 89
all 8860
imp 8861 89
imp 423 8862
imp 8843 8863
all 8864
imp 6937 651
all 8866
all 8867
imp 8868 89
all 8869
imp 8870 89
imp 7052 8871
ind 8843
= 0 257
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 246 8878
imp 8879 89
imp 2755 8880
imp 6937 8881
all 8882
all 8883
spec 8869 0 1378
mp 8884 8885 7070
intro 8886
intro 8887
mp 8872 8873 8888
mp 318 1378 1378
imp 748 535
imp 6915 8891
all 8892
all 8893
imp 8894 89
all 8895
imp 8896 89
imp 3236 89
all 8898
spec 7179 5 7192
imp 789 8593
imp 7088 8901
all 8902
all 8903
imp 8904 89
all 8905
imp 8906 89
* 561 364
s 8908
= 169 8909
imp 8910 89
all 8911
imp 8912 89
* 1 8909
+ 8914 17
= 5 8915
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8913 8920
imp 8921 89
imp 8719 8593
imp 683 8923
all 8924
all 8925
imp 8926 89
imp 8922 8927
imp 8928 89
imp 8929 89
all 8930
= 216 364
imp 8932 89
all 8933
imp 8934 89
= 59 512
imp 8936 89
all 8937
imp 8938 89
imp 8369 8939
imp 283 8940
all 8941
* 563 512
s 8943
= 169 8944
imp 8945 89
all 8946
imp 8947 89
* 1 8944
+ 8949 17
= 5 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 8948 8955
imp 8956 89
= 512 741
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 738 8962
imp 8963 89
= 112 741
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 738 8969
imp 8970 89
imp 8964 8971
imp 7081 8972
all 8973
all 8974
imp 8975 89
imp 8957 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8369 8981
imp 8942 8982
imp 8935 8983
= 216 512
imp 8985 89
all 8986
imp 8987 89
= 59 519
imp 8989 89
all 8990
imp 8991 89
imp 318 8992
imp 283 8993
all 8994
= 5 8017
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 8016 9000
imp 9001 89
= 519 782
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 779 9007
imp 9008 89
= 112 782
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 779 9014
imp 9015 89
imp 9009 9016
imp 511 9017
all 9018
all 9019
imp 9020 89
imp 9002 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 8531 9026
imp 8995 9027
imp 8988 9028
all 9029
= 690 521
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 518 9035
imp 9036 89
imp 9037 535
imp 511 9038
all 9039
all 9040
imp 9041 89
imp 507 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 318 9047
imp 500 9048
imp 493 9049
all 9050
all 9051
spec 551 5 1378
spec 9052 112 9053
spec 9030 17 9054
spec 8984 1 9055
mp 359 9056 1378
= 8 519
imp 9058 89
all 9059
imp 9060 89
imp 9061 8939
imp 283 9062
spec 9063 1 1378
mp 283 9064 1378
= 128 512
imp 9066 89
all 9067
imp 9068 89
= 25 364
imp 9070 89
all 9071
imp 9072 89
imp 8365 108
imp 9073 9074
spec 125 1 1378
spec 124 112 9076
spec 9075 364 9077
mp 363 9078 1378
mp 9069 9079 1378
mp 8531 9065 9080
intro 9081
intro 9082
gen 9083
mp 371 9057 9084
= 4009 127
imp 9086 89
all 9087
imp 9088 89
imp 8405 108
imp 7701 9090
spec 124 512 9076
spec 9091 112 9092
* 561 519
s 9094
= 7 9095
imp 9096 89
all 9097
imp 9098 89
* 1 9095
+ 9100 5
= 690 9101
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 9099 9106
imp 9107 89
= 8 690
imp 9109 89
all 9110
imp 9111 89
imp 9108 9112
= 8 739
imp 9114 89
all 9115
imp 9116 89
imp 748 9117
all 9118
= 8 780
imp 9120 89
all 9121
imp 9122 89
imp 8005 9123
all 9124
all 9125
spec 556 512 1378
spec 9126 364 9127
spec 9119 17 9128
spec 9113 1 9129
mp 3236 9130 1378
mp 9061 9093 9131
mp 9089 9132 1378
mp 363 9085 9133
imp 852 8971
imp 7129 9135
all 9136
all 9137
imp 9138 89
all 9139
imp 9140 89
spec 9139 1 1378
= 5 364
imp 9143 89
= 665 519
imp 9145 89
all 9146
imp 9147 89
= 512 3308
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 3306 9153
imp 9154 89
= 127 3308
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 3306 9160
imp 9161 89
imp 9155 9162
imp 9148 9163
= 364 782
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 779 9169
imp 9170 89
imp 9009 9171
imp 7122 9172
all 9173
spec 9174 5 1378
spec 9164 1 9175
mp 683 9176 1378
* 222 780
s 9178
= 7 9179
imp 9180 89
all 9181
imp 9182 89
* 1 9179
+ 9184 5
= 843 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9183 9190
imp 9191 89
imp 9192 9155
imp 9148 9193
imp 1077 9009
imp 7122 9195
all 9196
spec 9197 5 1378
spec 9194 1 9198
mp 683 9199 1378
mp 789 9200 1378
mp 8719 9177 9201
intro 9202
= 25 512
imp 9204 89
all 9205
imp 9206 89
spec 7705 364 7706
spec 7712 364 7713
mp 7088 9209 1378
mp 9207 9208 9210
mp 9144 9211 1378
mp 683 9203 9212
mp 8593 1378 9213
intro 9214
= 127 4555
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 4554 9220
imp 9221 89
subst 7737 5 364 1378 7739
* 1234 739
s 9224
= 7 9225
imp 9226 89
all 9227
imp 9228 89
* 1 9225
+ 9230 5
= 780 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 9229 9236
imp 9237 89
* 2671 690
s 9239
= 7 9240
imp 9241 89
all 9242
imp 9243 89
* 1 9240
+ 9245 5
= 127 9246
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 9244 9251
imp 9252 89
= 562 9225
imp 9254 89
all 9255
imp 9256 89
+ 9230 127
= 780 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 9257 9263
imp 9264 89
* 2671 780
s 9266
= 989 9267
imp 9268 89
all 9269
imp 9270 89
* 1 9267
+ 9272 364
= 843 9273
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 9271 9278
imp 9279 89
= 7 9267
imp 9281 89
all 9282
imp 9283 89
+ 9272 5
= 843 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 9284 9290
imp 9291 89
imp 9292 6780
imp 9280 9293
* 2838 843
s 9295
= 169 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 17
= 1068 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
= 7 9296
imp 9310 89
all 9311
imp 9312 89
+ 9301 5
= 1068 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 9313 9319
imp 9320 89
imp 9321 104
imp 9309 9322
all 9323
* 222 1068
s 9325
= 169 9326
imp 9327 89
all 9328
imp 9329 89
* 1 9326
+ 9331 17
= 2314 9332
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 9330 9337
imp 9338 89
= 7 9326
imp 9340 89
all 9341
imp 9342 89
+ 9331 5
= 2314 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 9343 9349
imp 9350 89
imp 9351 104
imp 9339 9352
all 9353
all 9354
= 2338 462
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
imp 460 9360
imp 9361 89
= 2338 617
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
imp 616 9367
imp 9368 89
imp 9369 104
imp 9362 9370
all 9371
all 9372
all 9373
spec 630 739 1378
spec 9374 690 9375
spec 9355 364 9376
spec 9324 112 9377
spec 9294 1 9378
mp 9265 9379 1378
mp 9238 9380 1378
subst 9253 112 1 9381 1378
intro 9382
* 6 780
s 9384
= 169 9385
imp 9386 89
all 9387
imp 9388 89
* 1 9385
+ 9390 17
= 843 9391
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 9389 9396
imp 9397 89
= 1 512
refl 364
law 9400
subst 9399 364 5 9223 9401
subst 9398 5 364 9402 1378
mp 9238 9383 9403
subst 9222 364 5 9223 9404
mp 8593 1378 9405
intro 9406
mp 9144 9215 9407
intro 9408
dne 9409
intro 9410
intro 9411
gen 9412
gen 9413
mp 8904 9142 9414
intro 9415
intro 9416
mp 8926 1378 1378
intro 9418
intro 9419
mp 8928 1378 9420
intro 9421
dne 9422
mp 8926 9417 9423
intro 9424
mp 8922 1378 1378
intro 9426
intro 9427
mp 8928 1378 9428
intro 9429
dne 9430
mp 8922 9425 9431
intro 9432
mp 8929 9433 1378
mp 9141 1378 9434
intro 9435
gen 9436
mp 8931 9134 9437
intro 9438
dne 9439
mp 8907 1378 9440
intro 9441
gen 9442
mp 8899 8900 9443
intro 9444
dne 9445
mp 8897 1378 9446
intro 9447
gen 9448
mp 8841 8890 9449
intro 9450
dne 9451
intro 9452
= 25 168
imp 9454 89
all 9455
imp 9456 89
imp 186 108
imp 9457 9458
spec 124 193 9076
spec 9459 17 9460
spec 102 1 1378
mp 102 9461 9462
mp 423 9463 1378
mp 318 9453 9464
intro 9465
intro 9466
gen 9467
mp 8865 8889 9468
mp 8844 8852 9469
intro 9470
intro 9471
intro 9472
gen 9473
gen 9474
gen 9475
gen 9476
mp 664 8835 9477
intro 9478
+ 470 5
= 9480 364
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 616 9485
imp 9486 89
+ 470 17
= 9488 364
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 460 9493
imp 9494 89
= 665 8909
imp 9496 89
all 9497
imp 9498 89
* 8909 1
+ 9500 112
= 9501 512
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
imp 9499 9506
imp 9507 89
= 7 8909
imp 9509 89
all 9510
imp 9511 89
+ 9500 5
= 9513 512
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 9512 9518
imp 9519 89
imp 9520 7702
imp 9508 9521
* 8944 1
+ 9523 17
= 9524 519
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 8948 9529
imp 9530 89
= 7 8944
imp 9532 89
all 9533
imp 9534 89
+ 9523 5
= 9536 519
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 9535 9541
imp 9542 89
imp 9543 104
imp 9531 9544
all 9545
= 587 690
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 586 9551
imp 9552 89
= 228 690
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 226 9558
imp 9559 89
imp 9560 104
imp 9553 9561
all 9562
all 9563
spec 606 127 1378
spec 9564 241 9565
spec 9546 5 9566
spec 9522 1 9567
+ 8914 5
= 512 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9512 9574
imp 9575 89
imp 9576 9520
* 514 1
+ 9578 5
= 9579 519
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
imp 518 9584
imp 9585 89
imp 528 9586
all 9587
= 248 690
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 246 9593
imp 9594 89
imp 6979 9595
all 9596
all 9597
spec 611 127 1378
spec 9598 112 9599
spec 9588 17 9600
spec 9577 5 9601
mp 469 9602 1378
mp 9495 9568 9603
spec 9577 1 9601
mp 624 9605 1378
mp 9487 9604 9606
intro 9607
intro 9608
gen 9609
gen 9610
gen 9611
gen 9612
gen 9613
mp 631 9479 9614
intro 9615
mp 246 1378 1378
intro 9617
intro 9618
mp 263 1378 9619
intro 9620
dne 9621
mp 246 1378 9622
mp 261 1378 1378
intro 9624
intro 9625
mp 263 1378 9626
intro 9627
dne 9628
spec 9490 1 1378
* 428 5
+ 9631 17
= 9632 1
= 1 364
refl 127
law 9635
subst 9634 127 257 1378 9636
= 9632 42
= 470 461
spec 66 242 1378
spec 9639 1 9640
refl 248
law 9642
subst 9638 247 256 9641 9643
subst 9633 257 127 9637 9644
mp 249 9630 9645
intro 9646
mp 9492 1378 9647
intro 9648
gen 9649
mp 260 9629 9650
intro 9651
dne 9652
mp 252 9623 9653
intro 9654
intro 9655
gen 9656
gen 9657
gen 9658
gen 9659
mp 612 9616 9660
intro 9661
imp 573 89
all 9663
= 112 17
+ 568 17
= 569 9666
= 1643 8647
= 127 112
imp 9668 9669
= 5575 13
= 364 5
imp 9671 9672
all 9673
spec 46 112 1378
spec 9674 17 9675
spec 9670 568 9676
* 563 17
+ 9678 127
= 9679 1
* 563 1
+ 9681 112
+ 9678 112
= 9682 9683
= 1 5
imp 318 7702
imp 121 9686
spec 214 5 1378
spec 9687 1 9688
= 665 563
imp 9690 89
all 9691
imp 9692 89
= 562 1234
imp 9694 89
all 9695
imp 9696 89
+ 8329 112
= 9698 512
+ 9681 127
= 9700 512
imp 9701 204
imp 9699 9702
imp 9697 9703
= 989 2671
imp 9705 89
all 9706
imp 9707 89
+ 8460 127
= 9709 519
* 1234 1
+ 9711 364
= 9712 519
imp 9713 204
imp 9710 9714
imp 9708 9715
all 9716
= 1235 2838
imp 9718 89
all 9719
imp 9720 89
+ 8656 364
= 9722 690
* 2671 1
+ 9724 17
= 9725 690
imp 9726 204
imp 9723 9727
imp 9721 9728
all 9729
all 9730
= 562 2909
imp 9732 89
all 9733
imp 9734 89
* 2838 5
+ 9736 112
= 9737 739
* 2838 1
+ 9739 17
= 9740 739
imp 9741 204
imp 9738 9742
imp 9735 9743
all 9744
all 9745
all 9746
= 569 780
= 572 780
imp 9749 204
imp 9748 9750
imp 567 9751
all 9752
all 9753
all 9754
all 9755
spec 581 364 1378
spec 9756 127 9757
spec 9747 17 9758
spec 9731 112 9759
spec 9717 1 9760
spec 9704 5 9761
mp 9693 9762 1378
mp 573 9763 1378
mp 570 9764 1378
mp 108 9689 9765
= 989 1234
imp 9767 89
all 9768
imp 9769 89
= 9679 512
= 9682 512
imp 9772 318
imp 9771 9773
imp 9770 9774
= 1235 2671
imp 9776 89
all 9777
imp 9778 89
+ 8460 364
= 9780 519
+ 9711 127
= 9782 519
imp 9783 204
imp 9781 9784
imp 9779 9785
all 9786
= 2672 2838
imp 9788 89
all 9789
imp 9790 89
+ 8656 512
= 9792 690
imp 9793 9727
imp 9791 9794
all 9795
all 9796
spec 9747 112 9758
spec 9797 17 9798
spec 9787 5 9799
spec 9775 1 9800
mp 567 9801 1378
mp 570 9802 1378
mp 573 9803 1378
mp 204 9766 9804
subst 7737 5 1 9805 7739
refl 1
law 9807
subst 9685 1 5 9806 9808
refl 9666
law 9810
subst 9684 5 1 9809 9811
= 1 9698
refl 572
law 9814
subst 9813 572 364 1378 9815
subst 6648 572 9666 9812 9816
subst 9680 364 9666 9817 1378
mp 9667 9677 9818
mp 9665 1378 9819
intro 9820
gen 9821
mp 9664 1378 9822
intro 9823
dne 9824
mp 37 1378 9825
intro 9826
gen 9827
mp 590 1378 9828
intro 9829
dne 9830
intro 9831
mp 598 1378 1378
intro 9833
intro 9834
mp 600 1378 9835
intro 9836
dne 9837
mp 598 9832 9838
intro 9839
mp 226 1378 1378
intro 9841
intro 9842
mp 600 1378 9843
intro 9844
dne 9845
mp 226 9840 9846
intro 9847
mp 601 9848 1378
intro 9849
mp 591 1378 1378
intro 9851
intro 9852
mp 593 1378 9853
intro 9854
dne 9855
mp 591 9850 9856
intro 9857
mp 586 1378 1378
intro 9859
intro 9860
mp 593 1378 9861
intro 9862
dne 9863
mp 586 9858 9864
intro 9865
mp 594 9866 1378
intro 9867
intro 9868
gen 9869
gen 9870
gen 9871
gen 9872
mp 607 9662 9873
intro 9874
s 9679
+ 9876 1
= 9877 9679
imp 9878 89
all 9879
imp 9880 89
spec 181 569 1378
+ 9698 1
= 9883 9679
imp 9884 89
all 9885
imp 9886 89
= 9877 9698
imp 9888 89
all 9889
imp 9890 89
* 1234 112
+ 9892 364
s 9893
+ 9894 1
* 1234 17
+ 9896 127
= 9895 9897
imp 9898 89
all 9899
imp 9900 89
+ 9897 1
= 9902 5
imp 9903 89
all 9904
imp 9905 89
= 9895 5
imp 9907 89
all 9908
imp 9909 89
imp 9906 9910
imp 9901 9911
* 2671 127
+ 9913 512
s 9914
+ 9915 1
= 9916 17
imp 9917 89
all 9918
imp 9919 89
= 9916 5
imp 9921 89
all 9922
imp 9923 89
imp 108 9924
imp 9920 9925
all 9926
s 569
spec 125 9928 1378
spec 9927 572 9929
spec 9912 569 9930
+ 9678 563
+ 9932 1
= 9933 9698
imp 9934 89
all 9935
imp 9936 89
= 9877 9932
imp 9938 89
all 9939
imp 9940 89
+ 9892 1234
= 9895 9942
imp 9943 89
all 9944
imp 9945 89
+ 9942 1
= 9947 5
imp 9948 89
all 9949
imp 9950 89
imp 9951 9910
imp 9946 9952
+ 568 561
spec 9927 9954 9929
spec 9953 572 9955
+ 9678 561
+ 9957 1
= 9958 9932
imp 9959 89
all 9960
imp 9961 89
= 9877 9957
imp 9963 89
all 9964
imp 9965 89
+ 9892 563
= 9895 9967
imp 9968 89
all 9969
imp 9970 89
+ 9967 1
= 9972 5
imp 9973 89
all 9974
imp 9975 89
imp 9976 9910
imp 9971 9977
+ 568 222
spec 9927 9979 9929
spec 9978 9954 9980
= 9928 9979
= 9876 1
imp 9983 9910
spec 110 9928 1378
spec 9984 9979 9985
= 1 9957
addS 568 112
law 9988
refl 9979
law 9990
subst 9987 9979 9928 9989 9991
mp 9982 9986 9992
mp 9966 9981 9993
+ 9678 1
= 9995 9678
imp 9996 89
all 9997
imp 9998 89
+ 9892 1
= 10000 9892
imp 10001 89
all 10002
imp 10003 89
+ 9892 5
= 9972 10005
imp 10006 89
all 10007
imp 10008 89
imp 1915 10009
imp 10004 10010
+ 9913 1
= 10012 9913
imp 10013 89
all 10014
imp 10015 89
+ 9913 17
+ 10017 1
+ 9913 5
= 10018 10019
imp 10020 89
all 10021
imp 10022 89
imp 108 10023
imp 10016 10024
all 10025
* 2838 364
+ 10027 1
= 10028 112
imp 10029 89
all 10030
imp 10031 89
+ 10027 17
+ 10033 1
= 10034 135
imp 10035 89
all 10036
imp 10037 89
imp 108 10038
imp 10032 10039
all 10040
all 10041
spec 144 568 1378
spec 10042 568 10043
spec 10026 222 10044
spec 10011 561 10045
spec 92 568 1378
mp 9999 10046 10047
mp 567 10048 1378
mp 9962 9994 10049
mp 9941 9956 10050
+ 8329 1
= 10052 9698
imp 10053 89
all 10054
imp 10055 89
= 9933 8329
imp 10057 89
all 10058
imp 10059 89
= 9947 9896
imp 10061 89
all 10062
imp 10063 89
+ 9896 1
= 10065 5
imp 10066 89
all 10067
imp 10068 89
imp 10069 9951
imp 10064 10070
+ 9913 2671
+ 10072 1
= 10073 17
imp 10074 89
all 10075
imp 10076 89
= 10073 5
imp 10078 89
all 10079
imp 10080 89
imp 108 10081
imp 10077 10082
all 10083
spec 125 9954 1378
spec 10084 571 10085
spec 10071 572 10086
* 563 168
+ 10088 1
= 10089 8329
imp 10090 89
all 10091
imp 10092 89
= 9933 10088
imp 10094 89
all 10095
imp 10096 89
* 1234 222
= 9947 10098
imp 10099 89
all 10100
imp 10101 89
+ 10098 1
= 10103 5
imp 10104 89
all 10105
imp 10106 89
imp 10107 9951
imp 10102 10108
* 561 6
spec 10084 10110 10085
spec 10109 571 10111
= 9954 10110
= 9932 1
imp 10114 9951
spec 110 9954 1378
spec 10115 10110 10116
= 1 10088
mulS 561 5
law 10119
refl 10110
law 10121
subst 10118 10110 9954 10120 10122
mp 10113 10117 10123
mp 10097 10112 10124
= 989 563
imp 10126 89
all 10127
imp 10128 89
= 1235 1234
imp 10130 89
all 10131
imp 10132 89
= 10103 8460
imp 10134 89
all 10135
imp 10136 89
imp 3266 10137
imp 10133 10138
= 2672 2671
imp 10140 89
all 10141
imp 10142 89
* 2671 17
+ 10144 1
= 10145 8656
imp 10146 89
all 10147
imp 10148 89
imp 108 10149
imp 10143 10150
all 10151
= 2839 112
imp 10153 89
all 10154
imp 10155 89
* 2838 17
+ 10157 1
= 10158 148
imp 10159 89
all 10160
imp 10161 89
imp 108 10162
imp 10156 10163
all 10164
all 10165
spec 157 561 1378
spec 10166 561 10167
spec 10152 6 10168
spec 10139 1 10169
spec 92 561 1378
mp 10129 10170 10171
mp 186 10172 1378
mp 10093 10125 10173
mp 10060 10087 10174
= 572 572
spec 10054 17 1378
mp 10176 10177 9815
intro 10178
mp 10056 10175 10179
mp 9937 10051 10180
mp 9891 9931 10181
= 572 569
= 9698 1
imp 10184 9906
spec 110 572 1378
spec 10185 569 10186
= 1 9679
refl 569
law 10189
subst 10188 569 364 1378 10190
subst 10184 364 569 10191 1378
mp 10183 10187 10192
mp 9887 10182 10193
mp 9881 9882 10194
intro 10195
imp 204 89
spec 559 1 1378
spec 558 5 10198
mp 10197 10199 1378
mp 186 10196 10200
intro 10201
dne 10202
intro 10203
intro 10204
intro 10205
gen 10206
gen 10207
gen 10208
gen 10209
gen 10210
gen 10211
mp 582 9875 10212
intro 10213
imp 9685 89
spec 210 1 1378
spec 209 5 10216
imp 326 318
spec 206 5 1378
spec 10218 1 10219
mp 200 10220 1378
mp 204 10217 10221
imp 7702 121
spec 110 5 1378
spec 10223 1 10224
subst 9685 1 5 1378 9808
mp 104 10225 10226
mp 108 1378 10227
intro 10228
mp 10215 10222 10229
intro 10230
gen 10231
gen 10232
mp 560 10214 10233
intro 10234
+ 5 256
= 10236 127
spec 9071 256 1378
* 5 428
+ 17 10239
= 10240 1
= 25 42
spec 15 5 1378
spec 10242 256 10243
subst 10241 257 127 9637 10244
mp 10237 10238 10245
intro 10246
mp 9073 1378 10247
intro 10248
gen 10249
mp 260 9629 10250
intro 10251
dne 10252
intro 10253
gen 10254
gen 10255
gen 10256
gen 10257
mp 557 10235 10258
intro 10259
= 7 127
imp 10261 89
all 10262
imp 10263 89
* 6 364
s 10265
* 10266 1
* 8909 17
s 10268
= 10267 10269
imp 10270 89
all 10271
imp 10272 89
imp 10264 10273
all 10274
imp 10275 89
all 10276
imp 204 368
imp 283 10278
all 10279
* 6 512
s 10281
* 10282 1
* 3223 17
s 10284
= 10283 10285
imp 10286 89
all 10287
imp 10288 89
imp 423 10289
all 10290
imp 10291 89
all 10292
imp 10293 89
imp 10280 10294
imp 359 10295
spec 442 17 1378
spec 10296 5 10297
mp 493 10298 1378
mp 500 10299 1378
+ 8914 112
= 5 10301
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 9499 10306
imp 10307 89
imp 699 8593
imp 683 10309
all 10310
all 10311
imp 10312 89
imp 10308 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
s 9631
* 427 364
+ 10320 17
* 10319 10321
+ 364 10322
= 10323 462
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 460 10328
imp 10329 89
* 8944 112
s 10331
* 8943 519
+ 10333 127
* 10332 10334
+ 519 10335
= 10336 521
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 518 10341
imp 10342 89
imp 528 10343
imp 511 10344
all 10345
all 10346
imp 10347 89
imp 10330 10348
imp 10349 89
s 247
* 241 127
+ 10352 5
* 10351 10353
+ 127 10354
spec 10316 10355 1378
= 25 427
imp 10357 89
all 10358
imp 10359 89
imp 121 7711
spec 175 5 1378
spec 10361 241 10362
= 128 427
imp 10364 89
all 10365
imp 10366 89
= 25 127
imp 10368 89
all 10369
imp 10370 89
= 113 364
imp 10372 89
all 10373
imp 10374 89
imp 8365 121
imp 10375 10376
= 128 17
imp 10378 89
all 10379
imp 10380 89
imp 108 635
imp 10381 10382
all 10383
spec 125 5 1378
spec 10384 112 10385
spec 10377 241 10386
mp 10371 10387 1378
+ 1572 1
= 10389 427
imp 10390 89
all 10391
imp 10392 89
= 128 1572
imp 10394 89
all 10395
imp 10396 89
= 1511 4061
imp 10398 89
all 10399
imp 10400 89
+ 4061 1
= 10402 5
imp 10403 89
all 10404
imp 10405 89
imp 10406 8365
imp 10401 10407
= 4005 17
imp 10409 89
all 10410
imp 10411 89
imp 108 8376
imp 10412 10413
all 10414
spec 125 112 1378
spec 10415 1570 10416
spec 10408 241 10417
= 112 1570
imp 6780 8365
spec 110 112 1378
spec 10420 1570 10421
= 1 1572
refl 1570
law 10424
subst 10423 1570 112 1578 10425
mp 10419 10422 10426
mp 10397 10418 10427
= 128 127
imp 10429 89
all 10430
imp 10431 89
= 216 222
imp 10433 89
all 10434
imp 10435 89
= 216 561
imp 10437 89
all 10438
imp 10439 89
= 10402 568
imp 10441 89
all 10442
imp 10443 89
imp 8365 10444
imp 10440 10445
= 216 563
imp 10447 89
all 10448
imp 10449 89
* 51 17
+ 10451 1
= 10452 8329
imp 10453 89
all 10454
imp 10455 89
imp 108 10456
imp 10450 10457
all 10458
= 10452 148
imp 10460 89
all 10461
imp 10462 89
imp 108 10463
imp 493 10464
all 10465
all 10466
spec 157 51 1378
spec 10467 168 10468
spec 10459 112 10469
spec 10446 112 10470
spec 220 17 1378
mp 10436 10471 10472
spec 92 112 1378
mp 10432 10473 10474
mp 10393 10428 10475
mp 10367 10388 10476
mp 10360 10363 10477
mp 460 1378 10478
* 1 10353
+ 10480 127
* 10481 242
+ 10482 5
= 10355 10483
spec 10325 10481 1378
s 470
* 10486 10321
+ 364 10487
* 1 10321
+ 10489 364
* 10490 428
+ 10491 17
= 10488 10492
s 9500
* 8908 512
+ 10495 5
* 10494 10496
+ 512 10497
* 1 10496
+ 10499 512
* 10500 8909
+ 10501 5
= 10498 10502
all 10503
s 9523
* 8943 17
+ 10506 5
* 10505 10507
+ 17 10508
* 1 10507
+ 10510 17
* 10511 8944
+ 10512 5
= 10509 10513
all 10514
all 10515
spec 455 241 1378
spec 10516 127 10517
spec 10504 5 10518
spec 10493 1 10519
mp 10484 10485 10520
intro 10521
mp 10327 10479 10522
intro 10523
mp 10330 1378 10524
= 9578 10335
imp 10526 89
all 10527
imp 10528 89
* 7452 1
= 10530 5
imp 10531 89
all 10532
imp 10533 89
= 5293 8017
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 8016 10539
imp 10540 89
imp 10534 10541
imp 8024 10542
+ 10495 112
* 10269 10544
= 169 8026
imp 10546 89
all 10547
imp 10548 89
+ 8031 17
= 739 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10549 10555
imp 10556 89
* 8026 1
= 10558 5
imp 10559 89
all 10560
imp 10561 89
= 7630 10550
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
imp 10549 10567
imp 10568 89
imp 10562 10569
imp 10557 10570
all 10571
= 169 8727
imp 10573 89
all 10574
imp 10575 89
+ 8732 17
= 780 10577
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10576 10582
imp 10583 89
* 8727 1
= 10585 5
imp 10586 89
all 10587
imp 10588 89
= 7641 10577
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 10576 10594
imp 10595 89
imp 10589 10596
imp 10584 10597
all 10598
all 10599
= 843 462
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 460 10605
imp 10606 89
= 3527 462
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 460 10612
imp 10613 89
imp 474 10614
imp 10607 10615
all 10616
all 10617
all 10618
spec 488 512 1378
spec 10619 364 10620
spec 10600 5 10621
spec 10572 1 10622
spec 10543 10545 10623
mp 528 10624 1378
= 9578 10332
imp 10626 89
all 10627
imp 10628 89
* 1234 519
s 10630
* 10631 127
s 10632
= 10530 10633
imp 10634 89
all 10635
imp 10636 89
* 10633 5
= 10530 10638
imp 10639 89
all 10640
imp 10641 89
imp 10637 10642
= 10558 17
imp 10644 89
all 10645
imp 10646 89
= 10558 69
imp 10648 89
all 10649
imp 10650 89
imp 10647 10651
all 10652
spec 303 10266 1378
spec 10653 10269 10654
spec 10643 10544 10655
= 7 512
imp 10657 89
all 10658
imp 10659 89
* 6 519
s 10661
* 10662 1
= 10663 10633
imp 10664 89
all 10665
imp 10666 89
imp 10660 10667
spec 10668 5 1378
mp 511 10669 1378
mp 10629 10656 10670
mp 10529 10625 10671
intro 10672
intro 10673
gen 10674
gen 10675
mp 10347 10525 10676
intro 10677
mp 10350 10356 10678
intro 10679
mp 10318 1378 10680
intro 10681
gen 10682
mp 10277 10300 10683
intro 10684
dne 10685
intro 10686
intro 10687
intro 10688
gen 10689
gen 10690
gen 10691
gen 10692
mp 552 10260 10693
intro 10694
mp 460 1378 1378
intro 10696
intro 10697
mp 468 1378 10698
intro 10699
dne 10700
mp 460 1378 10701
mp 466 1378 1378
intro 10703
intro 10704
mp 468 1378 10705
intro 10706
dne 10707
= 794 10301
imp 10709 89
all 10710
imp 10711 89
= 9500 17
imp 10713 89
all 10714
+ 519 112
+ 8949 127
= 10716 10717
imp 10718 89
all 10719
imp 10720 89
* 8 8909
+ 10722 112
= 794 10723
spec 10719 8 1378
* 18 8944
+ 10726 127
= 8647 10727
* 5 8909
+ 10729 112
= 1 519
refl 512
law 10732
subst 10731 512 10730 1378 10733
* 17 8944
+ 10735 127
+ 10736 1
= 10737 10727
= 1 112
* 8944 5
= 1 10740
refl 9500
law 10742
subst 10741 9500 17 1378 10743
refl 17
law 10745
subst 10739 17 9500 10744 10746
+ 10736 10740
= 10748 1
* 127 364
* 1 10750
* 5 10750
* 5 364
+ 10753 112
+ 10752 10754
+ 5 10755
+ 5343 10756
+ 10751 10757
+ 1 10758
= 1 10727
= 10727 1
+ 10752 10753
+ 5 10762
+ 5343 10763
+ 10751 10764
+ 1 10765
+ 10766 112
* 364 512
* 5 10768
* 5 512
* 17 10768
* 17 512
+ 10771 10772
+ 17 10773
+ 10770 10774
+ 10769 10775
+ 5 10776
+ 10777 127
= 10778 1
+ 10765 112
+ 1 10780
+ 10776 127
+ 5 10782
= 10783 8
= 10782 1
+ 10764 112
+ 10751 10786
+ 10775 127
+ 10769 10788
+ 10769 1
= 10789 10790
= 10788 1
+ 10763 112
+ 5343 10793
+ 10774 127
+ 10770 10795
+ 10770 1
= 10796 10797
= 10795 1
+ 10762 112
+ 5 10800
+ 10773 127
+ 17 10802
= 10803 25
+ 10773 1
+ 10772 1
+ 10771 10806
= 10805 10807
* 512 519
* 112 10809
+ 10810 5
+ 10811 1
+ 10810 8
= 10812 10813
all 10814
spec 23 10752 1378
spec 10815 10753 10816
spec 10808 112 10817
refl 10801
law 10819
subst 10804 10800 10755 10818 10820
+ 10774 1
+ 17 10805
= 10822 10823
+ 112 8
= 159 10825
all 10826
spec 23 5 1378
spec 10827 10762 10828
spec 10824 112 10829
subst 10799 10801 10756 10821 10830
refl 10794
law 10832
subst 10798 10793 10756 10831 10833
+ 10775 1
+ 10770 10822
= 10835 10836
* 17 519
+ 10838 5
+ 10839 1
+ 10838 8
= 10840 10841
all 10842
spec 23 5343 1378
spec 10843 10763 10844
spec 10837 112 10845
subst 10792 10794 10757 10834 10846
refl 10787
law 10848
subst 10791 10786 10757 10847 10849
+ 10776 1
+ 10769 10835
= 10851 10852
* 17 10809
+ 10854 5
+ 10855 1
+ 10854 8
= 10856 10857
all 10858
spec 23 10751 1378
spec 10859 10764 10860
spec 10853 112 10861
subst 10785 10787 10758 10850 10862
refl 10781
law 10864
subst 10784 10780 10758 10863 10865
+ 10777 1
+ 5 10851
= 10867 10868
spec 23 1 1378
spec 22 10765 10870
spec 10869 112 10871
subst 10779 10781 10759 10866 10872
= 10727 1643
= 10726 1
+ 10750 364
+ 51 10876
* 13 10877
+ 5 17
+ 10768 512
+ 51 10880
* 10879 10881
= 10882 1
+ 10751 5343
+ 1 10884
+ 10885 10763
+ 10769 10770
+ 5 10887
+ 10888 10774
= 10889 1
+ 10884 10763
+ 1 10891
+ 10887 10774
+ 5 10893
= 10894 8
+ 10887 1
+ 10769 10797
= 10896 10897
spec 10859 5343 10860
spec 10898 10763 10899
refl 10892
law 10901
subst 10895 10891 10765 10900 10902
+ 10888 1
+ 5 10896
= 10904 10905
spec 22 10884 10870
spec 10906 10763 10907
subst 10890 10892 10766 10903 10908
* 1 10877
* 5 10877
+ 10910 10911
* 5 10881
* 17 10881
+ 10913 10914
= 10915 1
+ 10885 10911
+ 10888 10914
= 10918 10904
= 10914 1
* 5 51
* 5 10876
+ 10921 10922
* 17 51
* 17 10880
+ 10924 10925
= 10926 1
+ 5 10922
+ 17 10925
= 10929 25
+ 10768 1
* 17 10931
+ 10771 70
= 10932 10933
* 112 8
+ 148 292
= 10935 10936
all 10937
spec 74 5 1378
spec 10938 10750 10939
spec 10934 364 10940
refl 10928
law 10942
subst 10930 10922 10762 10941 10943
+ 1 10925
= 10926 10945
spec 53 5 1378
refl 10923
law 10948
subst 10946 10921 5 10947 10949
subst 10927 10928 10763 10944 10950
* 17 216
+ 10924 70
= 10952 10953
spec 10938 51 10939
spec 10954 10876 10955
subst 10920 10923 10763 10951 10956
refl 10917
law 10958
subst 10919 10911 10763 10957 10959
+ 1 10914
= 10915 10961
= 10913 1
* 1 10876
+ 52 10964
* 5 10880
+ 10921 10966
= 10967 1
+ 1 10964
+ 5 10966
= 10970 8
* 5 10931
+ 10769 59
= 10972 10973
spec 74 1 1378
spec 73 10750 10975
spec 10974 364 10976
refl 10969
law 10978
subst 10971 10964 10884 10977 10979
+ 1 10966
= 10967 10981
spec 53 1 1378
refl 10965
law 10984
subst 10982 52 1 10983 10985
subst 10968 10969 10885 10980 10986
* 5 216
+ 10921 59
= 10988 10989
spec 73 51 10975
spec 10990 10876 10991
subst 10963 10965 10885 10987 10992
refl 10912
law 10994
subst 10962 10910 10885 10993 10995
subst 10916 10917 10886 10960 10996
* 10879 1
+ 59 70
= 10998 10999
spec 80 1 1378
spec 79 5 11001
spec 11000 10877 11002
subst 10883 10912 10886 10997 11003
subst 10883 10886 10766 10909 11004
* 13 8909
* 10879 8944
= 11007 10998
= 8944 1
+ 10876 51
+ 10880 51
= 11011 1
+ 10750 4379
+ 10768 216
+ 51 10931
= 11014 11015
+ 10809 8
+ 10809 1
+ 5 11018
= 11017 11019
all 11020
spec 34 10750 1378
spec 11021 51 11022
spec 11016 364 11023
+ 10750 4382
+ 10768 4384
= 11026 10931
refl 11025
law 11028
subst 11027 4382 4379 4387 11029
+ 10880 1
+ 10768 4005
= 11031 11032
+ 10809 5
+ 11034 1
= 11035 11017
all 11036
spec 23 10750 1378
spec 11037 364 11038
spec 11033 51 11039
subst 11012 11025 11013 11030 11040
subst 11012 11013 10877 11024 11041
s 10876
= 1 11011
+ 10876 0
s 11045
+ 10880 0
s 11047
= 11048 193
add0 10876
law 11050
refl 11046
law 11052
subst 11049 11045 10876 11051 11053
addS 10876 0
law 11055
subst 11012 11046 11043 11054 11056
refl 11010
law 11058
subst 11044 11010 11043 11057 11059
= 8944 193
= 8943 1
* 1485 364
* 4379 512
= 11064 1
+ 364 10750
spec 4113 10750 4114
+ 4061 10750
+ 4063 10768
+ 1 10768
= 11069 11070
refl 11068
law 11072
subst 11071 4061 364 4069 11073
* 4379 1
* 364 1
+ 55 11076
= 11075 11077
spec 1616 127 1617
spec 11078 364 11079
subst 11065 11068 11066 11074 11080
subst 11065 11066 10876 11067 11081
= 8943 4262
refl 8908
law 11084
subst 11083 561 1485 5595 11085
subst 11062 11063 10876 11082 11086
refl 8909
law 11088
subst 11061 8908 10876 11087 11089
subst 11009 11043 11010 11060 11090
subst 11009 11010 10877 11042 11091
refl 11006
law 11093
subst 11008 8909 10877 11092 11094
= 10726 8949
spec 10242 1 10243
refl 10722
law 11098
subst 11096 8 13 11097 11099
subst 10875 11006 10878 11095 11100
subst 10875 10878 10766 11005 11101
refl 10723
law 11103
subst 10874 10722 10766 11102 11104
subst 10761 10767 10759 10873 11105
subst 10760 10723 10759 11106 11104
+ 10756 10885
+ 10772 127
+ 10771 11109
+ 17 11110
+ 11111 10888
= 11112 1
+ 5343 10755
+ 10751 11114
+ 1 11115
+ 5 11116
+ 10770 11110
+ 10769 11118
+ 5 11119
+ 17 11120
= 11121 1
+ 5 11115
+ 1 11123
+ 17 11119
+ 5 11125
= 11126 8
= 11125 1
+ 5 11114
+ 10751 11129
+ 17 11118
+ 10769 11131
= 11132 10790
+ 17 10797
+ 10770 25
= 11134 11135
+ 5 113
= 10825 11137
all 11138
spec 34 5 1378
spec 11139 5343 11140
spec 11136 10755 11141
refl 11130
law 11143
subst 11133 11129 10757 11142 11144
+ 17 10790
+ 10769 25
= 11146 11147
spec 11139 10751 11140
spec 11148 11114 11149
subst 11128 11130 10758 11145 11150
refl 11124
law 11152
subst 11127 11123 10758 11151 11153
spec 11139 1 11140
spec 32 11115 11155
subst 11122 11124 10759 11154 11156
+ 10755 10885
+ 5 11158
+ 11110 10888
+ 17 11160
= 11161 25
= 11160 1
+ 5343 10754
+ 10751 11164
+ 1 11165
+ 10752 11166
+ 10770 11109
+ 10769 11168
+ 5 11169
+ 10771 11170
= 11171 1
+ 10752 11165
+ 1 11173
+ 10771 11169
+ 5 11175
= 11176 8
= 11175 1
+ 10752 11164
+ 10751 11179
+ 10771 11168
+ 10769 11181
= 11182 10790
+ 10771 10797
+ 10771 1
+ 10770 11185
= 11184 11186
+ 10810 1
+ 5 11188
= 10813 11189
all 11190
spec 34 10752 1378
spec 11191 5343 11192
spec 11187 10754 11193
refl 11180
law 11195
subst 11183 11179 11114 11194 11196
+ 10771 10790
+ 10769 11185
= 11198 11199
spec 11191 10751 11192
spec 11200 11164 11201
subst 11178 11180 11115 11197 11202
refl 11174
law 11204
subst 11177 11173 11115 11203 11205
+ 10771 8
+ 5 11185
= 11207 11208
spec 11191 1 11192
spec 11209 11165 11210
subst 11172 11174 11116 11206 11211
+ 10754 10885
+ 10752 11213
+ 11109 10888
+ 10771 11215
= 11216 11185
= 11215 1
+ 5343 112
+ 10751 11219
+ 1 11220
+ 10753 11221
+ 10770 127
+ 10769 11223
+ 5 11224
+ 10772 11225
= 11226 1
+ 10753 11220
+ 1 11228
+ 10772 11224
+ 5 11230
= 11231 8
= 11230 1
+ 10753 11219
+ 10751 11234
+ 10772 11223
+ 10769 11236
= 11237 10790
+ 10772 10797
+ 10770 10806
= 11239 11240
* 112 519
+ 11242 8
+ 11242 1
+ 5 11244
= 11243 11245
all 11246
spec 34 10753 1378
spec 11247 5343 11248
spec 11241 112 11249
refl 11235
law 11251
subst 11238 11234 11164 11250 11252
+ 10772 10790
+ 10769 10806
= 11254 11255
spec 11247 10751 11248
spec 11256 11219 11257
subst 11233 11235 11165 11253 11258
refl 11229
law 11260
subst 11232 11228 11165 11259 11261
+ 10772 8
+ 5 10806
= 11263 11264
spec 11247 1 11248
spec 11265 11220 11266
subst 11227 11229 11166 11262 11267
+ 112 10885
+ 10753 11269
+ 127 10888
+ 10772 11271
= 11272 10806
= 11271 1
+ 112 10884
+ 1 11275
+ 127 10887
+ 5 11277
= 11278 8
= 11277 1
+ 112 5343
+ 10751 11281
+ 127 10770
+ 10769 11283
= 11284 10790
spec 1644 5343 1645
refl 11282
law 11287
subst 11285 11281 11219 11286 11288
+ 127 10790
+ 10769 128
= 11290 11291
spec 1514 10751 1515
spec 11292 5343 11293
subst 11280 11282 11220 11289 11294
refl 11276
law 11296
subst 11279 11275 11220 11295 11297
+ 127 8
+ 5 128
= 11299 11300
spec 1514 1 1515
spec 11301 10884 11302
subst 11274 11276 11221 11298 11303
refl 11270
law 11305
subst 11273 11269 11221 11304 11306
+ 11109 1
+ 10772 128
= 11308 11309
+ 11242 5
+ 11311 1
= 11312 11243
all 11313
spec 23 10753 1378
spec 11314 112 11315
spec 11310 10885 11316
subst 11218 11270 11222 11307 11317
subst 11218 11222 11166 11268 11318
refl 11214
law 11320
subst 11217 11213 11166 11319 11321
+ 11110 1
+ 10771 11308
= 11323 11324
spec 10815 10754 10816
spec 11325 10885 11326
subst 11163 11214 11167 11322 11327
subst 11163 11167 11116 11212 11328
refl 11159
law 11330
subst 11162 11158 11116 11329 11331
+ 11111 1
+ 17 11323
= 11333 11334
spec 10827 10755 10828
spec 11335 10885 11336
subst 11113 11159 11117 11332 11337
subst 11113 11117 10759 11157 11338
+ 10756 9500
+ 11111 10740
= 11341 11333
= 10740 1
* 10877 1
* 10881 5
= 11345 1
* 10876 1
+ 55 11347
* 10880 5
+ 1593 11349
= 11350 1
+ 1 11347
+ 5 11349
= 11353 8
= 11349 1
* 10750 1
+ 11356 11076
* 10768 5
* 512 5
+ 11358 11359
= 11360 1
+ 10751 11076
+ 10769 11359
= 11363 10790
* 512 1
= 11365 4262
spec 66 364 1378
spec 11366 1 11367
refl 11362
law 11369
subst 11364 11076 5343 11368 11370
+ 1 11359
= 11360 11372
= 11358 1
* 127 5343
* 364 10770
= 11376 1
* 1887 364
* 10753 1
* 5 11076
= 11379 11380
spec 86 1 1378
spec 85 127 11382
spec 11381 364 11383
* 127 1
* 11385 364
* 364 5
* 11387 512
= 11388 4262
= 11076 5343
spec 66 127 1378
spec 11390 1 11391
refl 11386
law 11393
subst 11389 11385 1887 11392 11394
= 1 11388
* 11387 1
* 364 59
= 11397 11398
* 11359 1
* 512 59
= 11400 11401
all 11402
spec 86 127 1378
spec 11403 1 11404
spec 11399 364 11405
subst 11396 11386 11375 11406 11394
subst 11377 11386 11378 11395 11407
subst 11377 11378 10751 11384 11408
* 127 11076
* 364 11359
= 11411 11076
refl 11410
law 11413
subst 11412 11076 5343 11368 11414
* 10768 1
* 364 11365
= 11416 11417
spec 11403 364 11404
spec 11418 1 11419
subst 11374 11410 11375 11415 11420
subst 11374 11375 10751 11409 11421
refl 11357
law 11423
subst 11373 11356 10751 11422 11424
subst 11361 11362 10884 11371 11425
* 10880 1
+ 11416 11365
= 11427 11428
* 11034 1
* 10809 1
+ 11431 59
= 11430 11432
all 11433
spec 80 10750 1378
spec 11434 364 11435
spec 11429 1 11436
subst 11355 11357 10884 11426 11437
refl 11352
law 11439
subst 11354 11347 10884 11438 11440
+ 1 11349
= 11350 11442
spec 56 1 1378
refl 11348
law 11445
subst 11443 55 1 11444 11446
subst 11351 11352 10885 11441 11447
* 10881 1
+ 55 11427
= 11449 11450
spec 1616 10876 1617
spec 11451 1 11452
subst 11346 11348 10885 11448 11453
= 10740 64
subst 11455 8909 10877 11092 10743
subst 11343 11344 10885 11454 11456
refl 11340
law 11458
subst 11342 9500 10885 11457 11459
+ 1 10740
= 10748 11461
= 10736 1
= 10736 1643
= 10735 1
= 10735 70
refl 10729
law 11467
subst 11466 8909 10877 11092 11468
subst 11465 10911 10763 10957 11469
refl 10730
law 11471
subst 11464 10729 10763 11470 11472
subst 11463 10793 10756 10831 11473
+ 10730 9500
refl 11475
law 11476
subst 11462 10730 10756 11474 11477
subst 10749 11340 11108 11460 11478
subst 10749 11108 10759 11339 11479
subst 10749 10759 10723 11107 11480
subst 10738 9500 17 10747 11481
subst 10728 10730 512 10734 11482
mp 10724 10725 11483
intro 11484
mp 10721 1378 11485
intro 11486
gen 11487
mp 10715 1378 11488
intro 11489
dne 11490
mp 10712 1378 11491
intro 11492
gen 11493
mp 465 10708 11494
intro 11495
dne 11496
mp 479 10702 11497
intro 11498
intro 11499
intro 11500
gen 11501
gen 11502
gen 11503
gen 11504
gen 11505
mp 489 10695 11506
intro 11507
* 127 112
+ 11509 17
* 666 11510
+ 112 11511
= 11512 1
* 5 112
* 1 11514
* 17 112
* 1 11516
* 112 112
* 17 11518
* 1 11519
+ 17 11516
+ 5 11521
+ 11520 11522
+ 11517 11523
+ 11515 11524
+ 64 11525
* 5 11510
+ 11527 112
* 11528 561
+ 11529 17
= 1 11530
= 11530 1
+ 11520 11521
+ 11517 11533
+ 11515 11534
+ 64 11535
+ 11536 5
* 5 17
* 17 127
* 5 11539
* 112 127
* 5 11541
* 127 127
* 112 11543
* 5 11544
+ 112 11541
+ 11545 11546
+ 11542 11547
+ 11540 11548
+ 11538 11549
+ 11550 17
= 11551 1
+ 11535 5
+ 64 11553
+ 11549 17
+ 11538 11555
+ 11538 1
= 11556 11557
= 11555 1
+ 11534 5
+ 11515 11560
+ 11548 17
+ 11540 11562
+ 11540 1
= 11563 11564
= 11562 1
+ 11533 5
+ 11517 11567
+ 11547 17
+ 11542 11569
+ 11542 1
= 11570 11571
= 11569 1
+ 11521 5
+ 11520 11574
+ 11546 17
+ 11545 11576
+ 11545 1
= 11577 11578
= 11576 1
+ 5 11516
+ 17 11581
+ 112 25
+ 17 113
= 11583 11584
all 11301
spec 34 17 1378
spec 11586 5 11587
spec 11585 11516 11588
+ 11516 5
+ 17 11590
+ 11541 17
+ 112 11592
= 11593 113
+ 11541 1
+ 1 11541
= 11595 11596
spec 15 11516 1378
spec 11597 5 11598
refl 11591
law 11600
subst 11594 11590 11581 11599 11601
+ 11546 1
+ 112 11595
= 11603 11604
+ 8247 1
= 11606 11299
all 11607
spec 23 17 1378
spec 11608 11516 11609
spec 11605 5 11610
subst 11580 11591 11582 11602 11611
subst 11580 11582 11522 11589 11612
refl 11575
law 11614
subst 11579 11574 11522 11613 11615
+ 11547 1
+ 11545 11603
= 11617 11618
* 364 364
* 127 11620
* 17 11621
+ 11622 5
+ 11623 1
+ 11622 8
= 11624 11625
all 11626
spec 23 11520 1378
spec 11627 11521 11628
spec 11619 5 11629
subst 11573 11575 11523 11616 11630
refl 11568
law 11632
subst 11572 11567 11523 11631 11633
+ 11548 1
+ 11542 11617
= 11635 11636
* 17 10750
+ 11638 5
+ 11639 1
+ 11638 8
= 11640 11641
all 11642
spec 23 11517 1378
spec 11643 11533 11644
spec 11637 5 11645
subst 11566 11568 11524 11634 11646
refl 11561
law 11648
subst 11565 11560 11524 11647 11649
+ 11549 1
+ 11540 11635
= 11651 11652
* 112 364
* 17 11654
+ 11655 5
+ 11656 1
+ 11655 8
= 11657 11658
all 11659
spec 23 11515 1378
spec 11660 11534 11661
spec 11653 5 11662
subst 11559 11561 11525 11650 11663
refl 11554
law 11665
subst 11558 11553 11525 11664 11666
+ 11550 1
+ 11538 11651
= 11668 11669
+ 11590 1
+ 11516 8
= 11671 11672
all 11673
spec 23 64 1378
spec 11674 11535 11675
spec 11670 5 11676
subst 11552 11554 11526 11667 11677
= 11530 42
= 11529 1
+ 11517 17
+ 64 11681
* 11682 1483
+ 11542 112
+ 11538 11684
* 11685 1485
= 11686 1
+ 64 11515
+ 11688 11534
+ 11538 11540
+ 11690 1
+ 11538 11564
= 11691 11692
spec 11674 11515 11675
spec 11693 11534 11694
* 64 1483
* 11681 1483
+ 11696 11697
* 11538 1485
* 11684 1485
+ 11699 11700
= 11701 1
+ 11688 11697
+ 11690 11700
= 11704 11691
= 11700 1
+ 11517 11520
+ 11707 11521
+ 11542 11545
+ 11709 1
+ 11542 11578
= 11710 11711
spec 11643 11520 11644
spec 11712 11521 11713
* 11517 1483
* 17 1483
+ 11715 11716
* 11542 1485
* 112 1485
+ 11718 11719
= 11720 1
+ 11707 11716
+ 11709 11719
= 11723 11710
= 11719 1
+ 10924 11516
* 112 51
+ 11727 11541
= 11728 11596
spec 53 17 1378
refl 11726
law 11731
subst 11729 10924 17 11730 11732
* 112 216
+ 11727 292
= 11734 11735
* 127 8
* 127 5
+ 11738 11385
= 11737 11739
all 11740
spec 74 17 1378
spec 11741 51 11742
spec 11736 112 11743
subst 11725 11726 11521 11733 11744
refl 11722
law 11746
subst 11724 11716 11521 11745 11747
+ 1 11719
= 11720 11749
= 11718 1
* 11517 51
* 11517 112
+ 11752 11753
* 11542 51
* 11542 127
+ 11755 11756
= 11757 1
+ 11517 11753
+ 11542 11756
= 11760 11571
= 11756 1
* 11516 112
* 1 11763
* 11541 127
* 5 11765
= 11766 59
* 11541 1
* 112 11385
= 11768 11769
* 11738 1
* 127 59
= 11771 11772
all 11773
spec 86 17 1378
spec 11774 112 11775
spec 11770 112 11776
refl 11764
law 11778
subst 11767 11763 11519 11777 11779
* 11542 1
* 5 11768
= 11781 11782
spec 85 11516 11382
spec 11783 112 11784
subst 11762 11764 11520 11780 11785
refl 11759
law 11787
subst 11761 11753 11520 11786 11788
+ 1 11756
= 11757 11790
spec 53 11517 1378
refl 11754
law 11793
subst 11791 11752 11517 11792 11794
subst 11758 11759 11707 11789 11795
* 11542 216
+ 11755 11781
= 11797 11798
* 11638 8
* 11638 5
* 11638 1
+ 11801 11802
= 11800 11803
all 11804
spec 74 11517 1378
spec 11805 51 11806
spec 11799 112 11807
subst 11751 11754 11707 11796 11808
refl 11717
law 11810
subst 11750 11715 11707 11809 11811
subst 11721 11722 11708 11748 11812
* 11684 1
+ 11781 292
= 11814 11815
* 11639 1
+ 11802 59
= 11817 11818
all 11819
spec 80 11517 1378
spec 11820 17 11821
spec 11816 1483 11822
subst 11706 11717 11708 11813 11823
subst 11706 11708 11534 11714 11824
refl 11703
law 11826
subst 11705 11697 11534 11825 11827
+ 1 11700
= 11701 11829
= 11699 1
* 64 51
* 64 112
+ 11832 11833
* 11538 51
* 11538 127
+ 11835 11836
= 11837 1
+ 64 11833
+ 11538 11836
= 11840 11557
* 11538 1
* 5 70
= 11842 11843
spec 85 5 11382
spec 11844 112 11845
refl 11839
law 11847
subst 11841 11833 11515 11846 11848
+ 1 11836
= 11837 11850
spec 53 64 1378
refl 11834
law 11853
subst 11851 11832 64 11852 11854
subst 11838 11839 11688 11849 11855
* 11538 216
+ 11835 11842
= 11857 11858
* 11516 8
* 11516 5
* 11516 1
+ 11861 11862
= 11860 11863
all 11864
spec 74 64 1378
spec 11865 51 11866
spec 11859 112 11867
subst 11831 11834 11688 11856 11868
refl 11698
law 11870
subst 11830 11696 11688 11869 11871
subst 11702 11703 11689 11828 11872
* 11685 1
+ 11842 11814
= 11874 11875
* 11590 1
+ 11862 59
= 11877 11878
all 11879
spec 80 64 1378
spec 11880 11681 11881
spec 11876 1483 11882
subst 11687 11698 11689 11873 11883
subst 11687 11689 11536 11695 11884
* 11682 222
* 11685 561
= 11887 11874
refl 11886
law 11889
subst 11888 222 1483 1666 11890
= 11529 1670
= 11528 1
+ 64 11517
+ 11894 17
+ 11538 11542
+ 11896 1
+ 11538 11571
= 11897 11898
spec 11674 11517 11675
spec 11899 17 11900
= 11528 8647
= 11527 1
* 1 11581
* 5 25
+ 11538 59
= 11905 11906
spec 73 5 10975
spec 11907 11516 11908
= 11527 59
= 11510 1
= 11510 42
= 11385 1887
spec 66 112 1378
spec 11913 17 11914
refl 445
law 11916
subst 11912 348 11516 11915 11917
subst 11911 11590 11581 11599 11918
refl 448
law 11920
subst 11910 445 11581 11919 11921
subst 11903 11904 11894 11909 11922
refl 449
law 11924
subst 11902 448 11894 11923 11925
subst 11893 11895 11682 11901 11926
refl 450
law 11928
subst 11892 449 11682 11927 11929
subst 11680 11886 11683 11891 11930
subst 11680 11683 11536 11885 11931
refl 451
law 11933
subst 11679 450 11536 11932 11934
subst 11532 11537 11526 11678 11935
subst 11531 451 11526 11936 11934
+ 11520 11581
+ 11517 11938
+ 11515 11939
+ 64 11940
+ 17 11941
+ 17 11541
+ 11545 11943
+ 11542 11944
+ 11540 11945
+ 11538 11946
+ 112 11947
= 11948 1
+ 17 11940
+ 64 11950
+ 112 11946
+ 11538 11952
= 11953 11557
= 11952 1
+ 17 11939
+ 11515 11956
+ 112 11945
+ 11540 11958
= 11959 11564
= 11958 1
+ 17 11938
+ 11517 11962
+ 112 11944
+ 11542 11964
= 11965 11571
= 11964 1
+ 11520 11582
+ 112 11943
+ 11545 11969
= 11970 11578
refl 11968
law 11972
subst 11971 11582 11522 11589 11973
+ 112 11578
+ 11545 113
= 11975 11976
spec 11586 11520 11587
spec 11977 11581 11978
subst 11967 11968 11523 11974 11979
refl 11963
law 11981
subst 11966 11962 11523 11980 11982
+ 112 11571
+ 11542 113
= 11984 11985
spec 11586 11517 11587
spec 11986 11938 11987
subst 11961 11963 11524 11983 11988
refl 11957
law 11990
subst 11960 11956 11524 11989 11991
+ 112 11564
+ 11540 113
= 11993 11994
spec 11586 11515 11587
spec 11995 11939 11996
subst 11955 11957 11525 11992 11997
refl 11951
law 11999
subst 11954 11950 11525 11998 12000
+ 112 11557
+ 11538 113
= 12002 12003
spec 11586 64 11587
spec 12004 11940 12005
subst 11949 11951 11526 12001 12006
= 11512 113
= 11511 1
* 1 112
+ 1 12010
+ 51 12011
* 12012 11581
* 5 127
+ 5 12014
+ 51 12015
* 12016 11943
= 12017 1
+ 11515 11707
+ 64 12019
+ 11581 12020
+ 11540 11709
+ 11538 12022
+ 11943 12023
= 12024 1
+ 11520 11516
+ 11517 12026
+ 11515 12027
+ 64 12028
+ 5 12029
+ 11545 11541
+ 11542 12031
+ 11540 12032
+ 11538 12033
+ 17 12034
= 12035 1
+ 5 12028
+ 64 12037
+ 17 12033
+ 11538 12039
= 12040 11557
= 12039 1
+ 5 12027
+ 11515 12043
+ 17 12032
+ 11540 12045
= 12046 11564
= 12045 1
+ 5 12026
+ 11517 12049
+ 17 12031
+ 11542 12051
= 12052 11571
+ 17 11578
+ 11545 25
= 12054 12055
spec 11139 11520 11140
spec 12056 11516 12057
refl 12050
law 12059
subst 12053 12049 11938 12058 12060
+ 17 11571
+ 11542 25
= 12062 12063
spec 11139 11517 11140
spec 12064 12026 12065
subst 12048 12050 11939 12061 12066
refl 12044
law 12068
subst 12047 12043 11939 12067 12069
+ 17 11564
+ 11540 25
= 12071 12072
spec 11139 11515 11140
spec 12073 12027 12074
subst 12042 12044 11940 12070 12075
refl 12038
law 12077
subst 12041 12037 11940 12076 12078
+ 17 11557
+ 11538 25
= 12080 12081
spec 11139 64 11140
spec 12082 12028 12083
subst 12036 12038 11941 12079 12084
+ 11516 12020
+ 5 12086
+ 11541 12023
+ 17 12088
= 12089 25
= 12088 1
+ 11516 12019
+ 64 12092
+ 11541 12022
+ 11538 12094
= 12095 11557
= 12094 1
+ 11516 11707
+ 11515 12098
+ 11541 11709
+ 11540 12100
= 12101 11564
= 12100 1
+ 11516 11520
+ 11517 12104
+ 11541 11545
+ 11542 12106
= 12107 11571
spec 11597 11520 11598
refl 12105
law 12110
subst 12108 12104 12026 12109 12111
+ 11541 11571
+ 11542 11595
= 12113 12114
+ 10750 8
+ 10750 1
+ 5 12117
= 12116 12118
all 12119
spec 34 11516 1378
spec 12120 11517 12121
spec 12115 11520 12122
subst 12103 12105 12027 12112 12123
refl 12099
law 12125
subst 12102 12098 12027 12124 12126
+ 11541 11564
+ 11540 11595
= 12128 12129
spec 12120 11515 12121
spec 12130 11707 12131
subst 12097 12099 12028 12127 12132
refl 12093
law 12134
subst 12096 12092 12028 12133 12135
+ 11541 11557
+ 11538 11595
= 12137 12138
spec 12120 64 12121
spec 12139 12019 12140
subst 12091 12093 12029 12136 12141
refl 12087
law 12143
subst 12090 12086 12029 12142 12144
+ 11943 1
+ 17 11595
= 12146 12147
spec 10827 11516 10828
spec 12148 12020 12149
subst 12025 12087 12030 12145 12150
subst 12025 12030 11941 12085 12151
* 51 11581
* 12011 11581
+ 12153 12154
* 51 11943
* 12015 11943
+ 12156 12157
= 12158 1
+ 11581 12154
+ 11943 12157
= 12161 12146
= 12157 1
+ 11515 11520
+ 11894 12164
+ 11540 11545
+ 11896 12166
= 12167 1
+ 11517 12164
+ 64 12169
+ 11542 12166
+ 11538 12171
= 12172 11557
+ 11542 11564
+ 11540 11571
= 12174 12175
+ 11638 1
+ 5 12177
= 11641 12178
all 12179
spec 34 11517 1378
spec 12180 11515 12181
spec 12176 11520 12182
refl 12170
law 12184
subst 12173 12169 12019 12183 12185
spec 11899 12164 11900
subst 12168 12170 12020 12186 12187
* 12010 11581
+ 11904 12189
* 5 11943
* 12014 11943
+ 12191 12192
= 12193 1
+ 11894 12189
+ 11896 12192
= 12196 11897
= 12192 1
* 12010 5
* 12010 11516
+ 12199 12200
* 12014 17
* 12014 11541
+ 12202 12203
= 12204 1
+ 11515 12200
+ 11540 12203
= 12207 11564
= 12203 1
* 112 11516
* 1 12210
* 127 11541
* 5 12212
= 12213 59
= 12212 1
* 348 112
* 11509 127
= 12217 1887
refl 12216
law 12219
subst 12218 348 11516 11915 12220
= 1 12217
* 11509 1
* 127 292
= 12223 12224
all 11399
spec 86 112 1378
spec 12226 17 12227
spec 12225 112 12228
subst 12222 12216 12210 12229 12220
subst 12215 12216 11763 12221 12230
subst 12215 11763 11519 11777 12231
refl 12211
law 12233
subst 12214 12210 11519 12232 12234
* 12014 1
* 5 11385
= 12236 12237
spec 85 112 11382
spec 12238 11516 12239
subst 12209 12211 11520 12235 12240
refl 12206
law 12242
subst 12208 12200 11520 12241 12243
+ 1 12203
= 12204 12245
= 12202 1
* 1 148
* 5 146
= 12249 59
spec 11913 5 11914
refl 12248
law 12252
subst 12250 148 11514 12251 12253
spec 12238 5 12239
subst 12247 12248 11515 12254 12255
refl 12201
law 12257
subst 12246 12199 11515 12256 12258
subst 12205 12206 12164 12244 12259
* 12014 25
+ 12202 12236
= 12261 12262
* 17 364
* 12264 8
* 12264 5
* 12264 1
+ 12266 12267
= 12265 12268
all 12269
spec 74 12010 1378
spec 12270 5 12271
spec 12263 11516 12272
subst 12198 12201 12164 12260 12273
refl 12195
law 12275
subst 12197 12189 12164 12274 12276
+ 1 12192
= 12193 12278
refl 12190
law 12280
subst 12279 11904 11894 11909 12281
subst 12194 12195 12165 12277 12282
* 12015 1
+ 59 12236
= 12284 12285
spec 79 12010 11001
spec 12286 11581 12287
subst 12163 12190 12165 12283 12288
subst 12163 12165 12020 12188 12289
refl 12160
law 12291
subst 12162 12154 12020 12290 12292
+ 1 12157
= 12158 12294
= 12156 1
* 51 11516
+ 1593 12297
* 51 11541
+ 10451 12299
= 12300 1
+ 5 12297
+ 17 12299
= 12303 25
spec 56 11516 1378
refl 12302
law 12306
subst 12304 12297 11516 12305 12307
+ 1 12299
= 12300 12309
spec 56 5 1378
refl 12298
law 12312
subst 12310 1593 5 12311 12313
subst 12301 12302 11581 12308 12314
* 51 25
+ 10451 55
= 12316 12317
spec 1596 5 1597
spec 12318 11516 12319
subst 12296 12298 11581 12315 12320
refl 12155
law 12322
subst 12295 12153 11581 12321 12323
subst 12159 12160 12021 12293 12324
* 12016 1
+ 55 12284
= 12326 12327
spec 1616 12011 1617
spec 12328 11581 12329
subst 12018 12155 12021 12325 12330
subst 12018 12021 11941 12152 12331
* 12012 445
* 12016 11510
= 12334 12326
refl 12333
law 12336
subst 12335 445 11581 11919 12337
* 1 11510
= 11511 12339
= 666 1
+ 12011 51
+ 12015 51
= 12343 1
+ 51 12010
+ 1 12345
+ 5 216
= 12347 1530
spec 34 1 1378
spec 33 51 12349
spec 12348 12010 12350
+ 12010 51
+ 1 12352
+ 12014 51
+ 5 12354
= 12355 8
+ 12014 1
+ 1 12014
= 12357 12358
spec 15 12010 1378
spec 12359 51 12360
refl 12353
law 12362
subst 12356 12352 12345 12361 12363
+ 12015 1
+ 5 12357
= 12365 12366
spec 22 12010 10870
spec 12367 51 12368
subst 12344 12353 12346 12364 12369
subst 12344 12346 12012 12351 12370
s 12011
= 1 12343
+ 12011 0
s 12374
+ 12015 0
s 12376
= 12377 193
add0 12011
law 12379
refl 12375
law 12381
subst 12378 12374 12011 12380 12382
addS 12011 0
law 12384
subst 12344 12375 12372 12383 12385
refl 12342
law 12387
subst 12373 12342 12372 12386 12388
= 666 193
= 568 1
* 1483 1
* 1485 5
= 12393 1
+ 55 292
+ 1593 11738
= 12396 1
+ 1 292
+ 5 11738
= 12399 8
spec 11913 1 11914
refl 12398
law 12402
subst 12400 292 12010 12401 12403
+ 1 11738
= 12396 12405
refl 12395
law 12407
subst 12406 55 1 11444 12408
subst 12397 12398 12011 12404 12409
* 1485 1
+ 55 11385
= 12411 12412
spec 1616 112 1617
spec 12413 1 12414
subst 12394 12395 12011 12410 12415
= 568 64
refl 227
law 12418
subst 12417 222 1483 1666 12419
subst 12391 12392 12011 12416 12420
refl 444
law 12422
subst 12390 227 12011 12421 12423
subst 12341 12372 12342 12389 12424
subst 12341 12342 12012 12371 12425
refl 446
law 12427
subst 12340 444 12012 12426 12428
subst 12009 12333 12013 12338 12429
subst 12009 12013 11941 12332 12430
refl 447
law 12432
subst 12008 446 11941 12431 12433
subst 11513 11942 11526 12007 12434
subst 11513 11526 451 11937 12435
gen 12436
gen 12437
gen 12438
gen 12439
mp 456 11508 12440
intro 12441
imp 423 10273
all 12443
imp 12444 89
all 12445
imp 12446 89
imp 204 12447
all 12448
spec 12448 1 1378
spec 92 1 1378
mp 92 12450 12451
intro 12452
imp 226 10273
all 12454
imp 12455 89
all 12456
imp 12457 89
imp 379 12458
imp 12448 12459
all 12460
= 7 0
imp 12462 89
all 12463
imp 12464 89
imp 12465 434
all 12466
imp 12467 89
all 12468
imp 12469 89
imp 97 12470
ind 12448
* 6 112
s 12473
* 12474 1
* 242 0
s 12476
= 12475 12477
imp 12478 89
all 12479
imp 12480 89
imp 12465 12481
all 12482
spec 12468 0 1378
spec 181 1 1378
imp 97 186
imp 6937 12486
= 665 17
imp 12488 89
all 12489
imp 12490 89
imp 108 3266
imp 12491 12492
all 12493
spec 125 193 1378
spec 12494 0 12495
spec 12487 1 12496
mp 12465 12497 1378
spec 97 1 1378
mp 97 12498 12499
mp 180 12485 12500
intro 12501
dne 12502
intro 12503
gen 12504
mp 12483 12484 12505
intro 12506
intro 12507
mp 12471 12472 12508
spec 9459 5 9460
mp 102 12510 9462
mp 379 12511 1378
mp 204 1378 12512
= 7 561
imp 12514 89
all 12515
imp 12516 89
* 8944 17
s 12518
= 10283 12519
imp 12520 89
all 12521
imp 12522 89
imp 12517 12523
all 12524
imp 12525 89
all 12526
imp 12527 89
* 384 5
= 12529 10494
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
all 12534
= 113 112
imp 12536 89
all 12537
imp 12538 89
* 514 5
= 12540 10505
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 10264 12547
imp 10432 12548
imp 8942 12549
imp 8935 12550
imp 8531 8992
imp 283 12552
all 12553
* 685 5
s 10530
= 12555 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 379 12563
imp 9073 12564
imp 12554 12565
imp 8988 12566
all 12567
= 216 519
imp 12569 89
all 12570
imp 12571 89
= 59 690
imp 12573 89
all 12574
imp 12575 89
imp 363 12576
imp 283 12577
all 12578
* 734 5
* 3302 1
s 12581
= 12580 12582
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 379 12589
imp 375 12590
imp 12579 12591
imp 12572 12592
all 12593
all 12594
spec 400 112 1378
spec 12595 17 12596
spec 12568 17 12597
spec 12551 5 12598
mp 359 12599 1378
mp 371 12600 1378
spec 92 17 1378
mp 12539 12601 12602
mp 756 12603 1378
= 7 563
imp 12605 89
all 12606
imp 12607 89
* 10631 17
s 12609
= 10663 12610
imp 12611 89
all 12612
imp 12613 89
imp 12608 12614
all 12615
imp 12616 89
all 12617
imp 12618 89
= 7 1234
imp 12620 89
all 12621
imp 12622 89
* 3954 1
* 9240 17
s 12625
= 12624 12626
imp 12627 89
all 12628
imp 12629 89
imp 12623 12630
all 12631
imp 12632 89
all 12633
imp 12634 89
* 127 12610
+ 12636 17
* 10631 12637
s 12638
= 10663 12639
imp 12640 89
all 12641
imp 12642 89
imp 12608 12643
all 12644
* 17 10494
+ 12646 1
spec 12633 12647 1378
* 734 1
= 12649 5
imp 12650 89
all 12651
imp 12652 89
s 10740
* 10332 12654
* 112 12654
+ 12656 5
* 8944 12657
s 12658
= 1 12639
* 10631 1
s 12661
* 127 12662
+ 12663 1
* 10631 12664
s 12665
* 10633 12662
= 12666 12667
* 9240 1
s 12669
* 5 12670
+ 12671 1
* 9240 12672
s 12673
* 9240 5
s 12675
* 12676 12670
= 12674 12677
all 12678
spec 411 8944 1378
spec 12679 112 12680
spec 12668 5 12681
refl 12659
law 12683
subst 12660 12659 12655 12682 12684
= 1 127
imp 12686 89
* 10633 12610
= 10663 12688
imp 12689 89
all 12690
imp 12691 89
* 9240 364
s 12693
= 12649 12694
imp 12695 89
all 12696
imp 12697 89
* 12694 5
= 12649 12699
imp 12700 89
all 12701
imp 12702 89
imp 12698 12703
= 10585 17
imp 12705 89
all 12706
imp 12707 89
= 10585 69
imp 12709 89
all 12710
imp 12711 89
imp 12708 12712
all 12713
* 193 512
s 12715
spec 303 12716 1378
spec 12714 10332 12717
spec 12704 12654 12718
= 7 364
imp 12720 89
all 12721
imp 12722 89
= 12624 12694
imp 12724 89
all 12725
imp 12726 89
imp 10660 12727
spec 12728 1 1378
spec 209 127 10216
spec 306 1 1378
spec 305 127 12731
mp 12608 12732 1378
mp 8369 12730 12733
mp 12687 12734 1378
mp 12723 12729 12735
mp 10667 12719 12736
mp 12692 1378 12737
intro 12738
* 9240 112
s 12740
* 12694 12741
= 12624 12742
imp 12743 89
all 12744
imp 12745 89
subst 9685 1 127 1378 9808
* 1234 690
s 12748
* 12749 1
= 12750 5
imp 12751 89
all 12752
imp 12753 89
* 12654 10332
= 1 12688
* 10633 1
* 1 10633
= 12757 12758
spec 66 10332 1378
spec 12759 12654 12760
refl 12655
law 12762
subst 12756 12655 12755 12761 12763
* 8080 1
= 12765 12610
imp 12766 89
all 12767
imp 12768 89
= 12750 12741
imp 12770 89
all 12771
imp 12772 89
* 12741 5
= 12750 12774
imp 12775 89
all 12776
imp 12777 89
imp 12773 12778
* 2671 739
s 12780
* 12781 1
= 12782 17
imp 12783 89
all 12784
imp 12785 89
= 12782 69
imp 12787 89
all 12788
imp 12789 89
imp 12786 12790
all 12791
spec 303 7161 1378
spec 12792 12654 12793
spec 12779 10332 12794
* 7161 17
= 12796 12654
spec 12767 17 1378
mp 12797 12798 1378
intro 12799
mp 12769 12795 12800
subst 12754 12755 12655 12764 12801
subst 12746 127 1 12747 12802
mp 12692 1378 12803
intro 12804
mp 12687 12739 12805
intro 12806
dne 12807
subst 12653 12655 12659 12685 12808
intro 12809
gen 12810
mp 12645 12648 12811
intro 12812
mp 12635 1378 12813
intro 12814
gen 12815
mp 12532 1378 12816
intro 12817
dne 12818
mp 12619 1378 12819
intro 12820
gen 12821
mp 12535 12604 12822
intro 12823
dne 12824
mp 12528 1378 12825
intro 12826
gen 12827
mp 12446 12513 12828
intro 12829
dne 12830
intro 12831
intro 12832
gen 12833
mp 12461 12509 12834
mp 12449 12453 12835
intro 12836
intro 12837
gen 12838
gen 12839
mp 443 12442 12840
intro 12841
s 148
* 17 12843
+ 12844 5
* 112 12845
s 12846
= 12847 1
* 17 17
* 5 12849
* 1 12850
* 1 17
+ 12852 11538
+ 12851 12853
+ 51 12854
s 348
* 12856 12843
= 1 12857
= 12857 1
+ 51 11538
+ 51 12852
* 12860 12861
+ 51 11516
+ 51 11514
* 12863 12864
= 12865 1
+ 12851 11538
+ 12861 12867
* 5 11519
+ 12869 11516
+ 12864 12870
= 12871 1
+ 12852 12867
+ 51 12873
+ 11514 12870
+ 51 12875
= 12876 216
+ 12869 1
+ 11514 12878
+ 11514 1
+ 12869 12880
= 12879 12881
+ 11539 8
+ 11539 1
+ 5 12884
= 12883 12885
all 12886
spec 34 12852 1378
spec 12887 12851 12888
spec 12882 11538 12889
refl 12874
law 12891
subst 12877 12873 12854 12890 12892
+ 12864 1
+ 51 12880
= 12894 12895
spec 1532 12852 1533
spec 12896 12867 12897
subst 12872 12874 12855 12893 12898
* 51 12861
* 11538 12861
+ 12900 12901
* 51 12864
* 11516 12864
+ 12903 12904
= 12905 1
+ 12861 12901
+ 12864 12904
= 12908 12894
= 12904 1
+ 11538 12851
+ 11516 1
+ 1 11516
= 12912 12913
spec 15 11538 1378
spec 12914 12851 12915
* 11538 12852
+ 11835 12917
* 11516 51
* 11516 11514
+ 12919 12920
= 12921 1
+ 11538 12917
+ 11516 12920
= 12924 12912
= 12920 1
* 1 12849
* 5 12927
* 5 11518
* 17 12929
= 12930 1
* 64 12849
spec 11844 12849 11845
* 59 12849
* 69 11518
* 1 11518
= 12935 12936
= 70 12852
spec 66 5 1378
spec 12938 1 12939
refl 12934
law 12941
subst 12937 59 64 12940 12942
= 1 12935
* 148 1
* 112 59
= 12945 12946
all 12947
spec 86 5 1378
spec 12948 1 12949
spec 84 12849 12950
subst 12944 12934 12928 12951 12942
subst 12931 12934 12932 12943 12952
subst 12931 12932 12851 12933 12953
* 17 12852
* 5 12955
* 112 11514
* 17 12957
= 12958 70
= 12957 1
* 12852 17
* 11514 1
* 5 292
= 12962 12963
spec 85 17 11382
spec 12964 17 12965
* 70 17
* 148 112
= 12968 12010
= 292 12010
spec 66 17 1378
spec 12970 1 12971
refl 12967
law 12973
subst 12969 70 12852 12972 12974
= 1 12968
spec 11774 1 11775
spec 12947 17 12977
subst 12976 12967 12955 12978 12974
subst 12960 12967 12961 12975 12979
subst 12960 12961 12927 12966 12980
refl 12956
law 12982
subst 12959 12955 12927 12981 12983
* 17 292
= 11862 12985
spec 12948 17 12949
spec 12986 12852 12987
subst 12926 12956 12928 12984 12988
subst 12926 12928 12851 12954 12989
refl 12923
law 12991
subst 12925 12917 12851 12990 12992
+ 1 12920
= 12921 12994
spec 53 11538 1378
refl 12918
law 12997
subst 12995 11835 11538 12996 12998
subst 12922 12923 12911 12993 12999
* 11516 216
+ 12919 11862
= 13001 13002
* 11541 8
* 11541 5
+ 13005 11768
= 13004 13006
all 13007
spec 74 11538 1378
spec 13008 51 13009
spec 13003 12852 13010
subst 12910 12918 12911 13000 13011
subst 12910 12911 12867 12916 13012
refl 12907
law 13014
subst 12909 12901 12867 13013 13015
+ 1 12904
= 12905 13017
= 12903 1
* 51 12852
+ 1569 13020
* 51 11514
+ 1569 13022
= 13023 1
+ 51 13020
+ 51 13022
= 13026 216
spec 56 12852 1378
refl 13025
law 13029
subst 13027 13020 12852 13028 13030
+ 1 13022
= 13023 13032
refl 13021
law 13034
subst 13033 1569 51 1584 13035
subst 13024 13025 12861 13031 13036
spec 1591 12852 1598
subst 13019 13021 12861 13037 13038
refl 12902
law 13040
subst 13018 12900 12861 13039 13041
subst 12906 12907 12868 13016 13042
* 12863 1
+ 55 11862
= 13044 13045
spec 1616 11538 1617
spec 13046 12861 13047
subst 12866 12902 12868 13043 13048
subst 12866 12868 12855 12899 13049
* 12860 402
* 12863 12843
= 13052 13044
= 12843 1
+ 12852 51
+ 1 11514
= 12880 13056
spec 15 12852 1378
spec 13057 51 13058
s 12852
+ 11514 51
= 1 13061
= 13061 1
+ 12852 0
s 13064
+ 11514 0
s 13066
= 13067 193
add0 12852
law 13069
refl 13065
law 13071
subst 13068 13064 12852 13070 13072
addS 12852 0
law 13074
subst 13063 13065 13060 13073 13075
refl 13055
law 13077
subst 13062 13055 13060 13076 13078
= 12843 193
refl 402
law 13081
subst 13080 70 12852 12972 13082
subst 13054 13060 13055 13079 13083
subst 13054 13055 12861 13059 13084
refl 13051
law 13086
subst 13053 402 12861 13085 13087
* 1 12843
= 12857 13089
= 12856 1
+ 11538 51
spec 12914 51 12915
s 11538
+ 11516 51
= 1 13095
= 13095 1
+ 11538 0
s 13098
+ 11516 0
s 13100
= 13101 193
add0 11538
law 13103
refl 13099
law 13105
subst 13102 13098 11538 13104 13106
addS 11538 0
law 13108
subst 13097 13099 13094 13107 13109
refl 13092
law 13111
subst 13096 13092 13094 13110 13112
= 12856 193
spec 12970 5 12971
refl 407
law 13116
subst 13114 69 11538 13115 13117
subst 13091 13094 13092 13113 13118
subst 13091 13092 12860 13093 13119
refl 408
law 13121
subst 13090 407 12860 13120 13122
subst 12859 13051 12862 13088 13123
subst 12859 12862 12855 13050 13124
subst 12858 408 12855 13125 13122
+ 12854 51
+ 11514 11516
+ 12869 13128
+ 13129 51
= 13130 1
+ 51 12853
+ 12851 13132
+ 12869 216
+ 51 12878
= 13134 13135
* 17 11544
+ 13137 8
+ 13137 1
+ 5 13139
= 13138 13140
all 13141
spec 34 12851 1378
spec 13142 51 13143
spec 13136 12853 13144
+ 12853 51
+ 12851 13146
+ 13128 51
+ 12869 13148
= 13149 12878
= 13148 1
+ 12852 12860
+ 11514 216
= 13153 12895
spec 12887 51 12888
spec 13154 11538 13155
+ 12852 13092
+ 11514 13095
= 13158 12880
refl 13157
law 13160
subst 13159 13092 12860 13093 13161
+ 13128 1
+ 11514 12912
= 13163 13164
+ 11539 5
+ 13166 1
= 13167 12883
all 13168
spec 23 12852 1378
spec 13169 11538 13170
spec 13165 51 13171
subst 13151 13157 13152 13162 13172
subst 13151 13152 13132 13156 13173
refl 13147
law 13175
subst 13150 13146 13132 13174 13176
+ 13129 1
+ 12869 13163
= 13178 13179
+ 13137 5
+ 13181 1
= 13182 13138
all 13183
spec 23 12851 1378
spec 13184 12853 13185
spec 13180 51 13186
subst 13131 13147 13133 13177 13187
subst 13131 13133 12855 13145 13188
s 12854
= 1 13130
+ 12854 0
s 13192
+ 13129 0
s 13194
= 13195 193
add0 12854
law 13197
refl 13193
law 13199
subst 13196 13192 12854 13198 13200
addS 12854 0
law 13202
subst 13131 13193 13190 13201 13203
refl 13127
law 13205
subst 13191 13127 13190 13204 13206
= 12847 193
= 12846 1
* 1 11538
+ 13210 5
+ 1 13211
* 17 13212
* 5 11516
+ 13214 17
+ 5 13215
* 112 13216
= 13217 1
* 17 13211
+ 70 13219
* 112 13215
+ 148 13221
= 13222 1
+ 12852 13219
+ 11514 13221
= 13225 12880
= 13221 1
* 17 13210
+ 13228 69
* 112 13214
+ 13230 348
= 13231 1
+ 12851 69
+ 12869 348
= 13234 12878
refl 13233
law 13236
subst 13235 69 11538 13115 13237
+ 1 348
= 13231 13239
= 13230 1
* 17 11538
* 1 13242
* 5 12210
= 13244 59
= 12210 1
* 11538 17
spec 12986 17 12987
* 69 17
= 12216 12010
refl 13249
law 13251
subst 13250 69 11538 13115 13252
= 1 12216
* 348 1
* 112 70
= 13255 13256
spec 11774 5 11775
spec 13257 17 13258
subst 13254 13249 13242 13259 13252
subst 13246 13249 13247 13253 13260
subst 13246 13247 12850 13248 13261
refl 13243
law 13263
subst 13245 13242 12850 13262 13264
* 12852 11538
spec 12964 11538 12965
* 70 11538
* 148 11516
= 13269 11517
refl 13268
law 13271
subst 13270 70 12852 12972 13272
= 1 13269
spec 12947 11538 12977
subst 13274 13268 13228 13275 13272
subst 13241 13268 13266 13273 13276
subst 13241 13266 13243 13267 13277
subst 13241 13243 12851 13265 13278
refl 13229
law 13280
subst 13240 13228 12851 13279 13281
subst 13232 13233 12867 13238 13282
+ 13214 1
* 112 13284
+ 13230 292
= 13285 13286
spec 11741 13210 11742
spec 13287 5 13288
subst 13227 13229 12867 13283 13289
refl 13224
law 13291
subst 13226 13219 12867 13290 13292
+ 1 13221
= 13222 13294
refl 13220
law 13296
subst 13295 70 12852 12972 13297
subst 13223 13224 12873 13293 13298
spec 11741 1 11742
spec 10937 13211 13300
subst 13218 13220 12873 13299 13301
subst 13218 12873 12854 12890 13302
= 12846 292
= 12845 1
+ 13211 1
+ 13215 5
= 13307 1
+ 13210 13
+ 13214 8
+ 5 13284
= 13310 13311
* 17 11541
+ 13313 8
+ 13313 1
+ 5 13315
= 13314 13316
all 13317
spec 34 13210 1378
spec 13318 1 13319
spec 13312 5 13320
+ 13210 8
+ 13214 18
= 13323 13284
refl 13322
law 13325
subst 13324 8 13 11097 13326
+ 13215 1
+ 13214 25
= 13328 13329
+ 13313 5
+ 13331 1
= 13332 13314
all 13333
spec 23 13210 1378
spec 13334 5 13335
spec 13330 1 13336
subst 13308 13322 13309 13327 13337
subst 13308 13309 13212 13321 13338
= 12845 13
= 12844 1
* 5 12861
* 17 12864
= 13343 1
+ 5 13210
spec 10242 13210 10243
* 5 12852
+ 10921 13347
* 17 11514
+ 10924 13349
= 13350 1
+ 5 13347
+ 17 13349
= 13353 25
= 13349 1
* 64 17
spec 11844 17 11845
* 59 17
* 69 112
= 13359 12010
refl 13358
law 13361
subst 13360 59 64 12940 13362
= 1 13359
spec 84 17 12950
subst 13364 13358 13347 13365 13362
subst 13355 13358 13356 13363 13366
subst 13355 13356 13210 13357 13367
refl 13352
law 13369
subst 13354 13347 13210 13368 13370
+ 1 13349
= 13350 13372
refl 13348
law 13374
subst 13373 10921 5 10947 13375
subst 13351 13352 13345 13371 13376
spec 10954 12852 10955
subst 13344 13348 13345 13377 13378
subst 13344 13345 13211 13346 13379
= 12844 70
refl 403
law 13382
subst 13381 402 12861 13085 13383
subst 13341 13342 13211 13380 13384
refl 404
law 13386
subst 13340 403 13211 13385 13387
subst 13305 13306 13212 13339 13388
refl 405
law 13390
subst 13304 404 13212 13389 13391
subst 13209 13213 12854 13303 13392
refl 406
law 13394
subst 13208 405 12854 13393 13395
subst 12848 13190 13127 13207 13396
subst 12848 13127 12855 13189 13397
subst 12848 12855 408 13126 13398
gen 13399
gen 13400
gen 13401
mp 412 12842 13402
intro 13403
* 3223 5
* 7161 1
s 13406
= 13405 13407
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
= 58 364
imp 13415 89
all 13416
spec 8941 193 1378
spec 220 1 1378
mp 220 13418 13419
= 113 127
imp 13421 89
all 13422
imp 13423 89
imp 635 186
imp 6972 13425
spec 12494 17 12495
spec 13426 112 13427
+ 193 5
= 13429 17
spec 421 5 1378
+ 6 17
= 13432 1
+ 51 13
+ 168 5
= 1 13435
= 13435 1
+ 51 17
+ 13438 5
= 13439 1
+ 51 18
= 13441 216
refl 1530
law 13443
subst 13442 8 13 11097 13444
+ 13438 1
+ 51 25
= 13446 13447
spec 1532 5 1533
spec 13448 1 13449
subst 13440 1530 13434 13445 13450
= 13435 13
= 168 1
+ 5 51
spec 10242 51 10243
+ 17 51
= 1 13456
= 13456 1
+ 5 0
s 13459
+ 17 0
s 13461
= 13462 193
add0 5
law 13464
refl 13460
law 13466
subst 13463 13459 5 13465 13467
addS 5 0
law 13469
subst 13458 13460 6 13468 13470
refl 13454
law 13472
subst 13457 13454 6 13471 13473
subst 13453 13454 1528 13455 13474
refl 7
law 13476
subst 13452 6 1528 13475 13477
subst 13437 1529 13434 13451 13478
subst 13436 7 13434 13479 13477
+ 216 5
spec 1532 1 1533
spec 1531 5 13482
= 13432 42
= 6 1
spec 15 1 1378
spec 14 51 13486
= 1 13454
= 13454 1
s 2194
= 13460 193
add0 1
law 13492
refl 13490
law 13494
subst 13491 2194 1 13493 13495
addS 1 0
law 13497
subst 13489 13490 193 13496 13498
refl 2064
law 13500
subst 13488 2064 193 13499 13501
subst 13485 2064 216 13487 13502
refl 13429
law 13504
subst 13484 193 216 13503 13505
subst 13433 13481 13434 13483 13506
subst 13433 13434 7 13480 13507
subst 13433 7 17 1378 13508
mp 13430 13431 13509
intro 13510
mp 423 13428 13511
mp 13424 13512 1378
mp 10264 13420 13513
* 9095 5
s 12765
= 13515 13516
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
* 3223 1
* 3222 3222
* 3222 13525
s 13526
= 13524 13527
imp 13528 89
all 13529
= 216 3222
imp 13531 89
all 13532
imp 13533 89
spec 346 380 1378
= 216 568
imp 13536 89
all 13537
imp 13538 89
imp 283 13539
imp 10440 13540
spec 290 168 1378
spec 13541 364 13542
mp 10436 13543 10472
mp 8988 13544 1378
mp 13534 13535 13545
* 563 690
s 13547
* 13548 5
s 12750
= 13549 13550
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
* 561 17
* 561 9094
* 13558 13559
+ 13560 5
* 9095 13561
= 13562 13516
imp 13563 89
all 13564
imp 13565 89
* 222 5
* 222 3222
* 13567 13568
+ 13569 1
spec 13555 13570 1378
* 3223 13570
* 7161 13569
s 13573
= 13572 13574
spec 13564 13569 1378
= 13562 1
* 3223 13569
+ 13578 13524
* 9095 13560
+ 13580 13515
= 13581 1
+ 13578 13527
* 9094 9094
* 9094 13584
s 13585
+ 13580 13586
= 13587 1
* 513 13569
s 13589
+ 13578 13590
* 7451 13560
s 13592
+ 13580 13593
= 13594 1
+ 3223 513
* 13596 13569
s 13597
+ 9095 7451
* 13599 13560
s 13600
* 1 13560
s 13602
= 13601 13603
= 1 8080
= 8080 1
+ 222 168
* 13607 512
s 13608
+ 561 222
* 13610 519
s 13611
= 13612 1
+ 3222 513
s 13614
= 1 13599
+ 9095 1
+ 9094 1
s 13618
= 13617 13619
spec 11 3222 1378
spec 13620 513 13621
refl 13596
law 13623
subst 13616 13596 13615 13622 13624
= 13612 193
* 13610 1
+ 571 227
= 13627 13628
+ 563 5
* 13630 1
+ 9681 59
= 13631 13632
all 13633
spec 80 222 1378
spec 13634 168 13635
spec 13629 512 13636
refl 13609
law 13638
subst 13626 13608 13614 13637 13639
subst 13613 13615 13596 13625 13640
s 5388
= 8080 13642
+ 222 17
s 13644
= 1 13610
addS 222 17
law 13647
refl 13607
law 13649
subst 13646 13607 13645 13648 13650
= 563 193
+ 561 112
= 1 13653
refl 13644
law 13655
subst 13654 13644 127 1378 13656
refl 561
law 13658
subst 13652 127 13644 13657 13659
subst 5574 13645 13607 13651 13660
refl 7161
law 13662
subst 13643 561 13607 13661 13663
subst 13606 13609 13596 13641 13664
subst 13605 7161 13596 13665 13663
refl 13598
law 13667
subst 13604 13596 7161 13666 13668
+ 13578 13589
s 13670
+ 13580 13592
s 13672
= 13673 193
= 1 13600
* 13599 1
* 9095 1
* 7451 1
+ 13677 13678
= 13676 13679
+ 13548 5
* 13681 1
* 13548 1
+ 13683 59
= 13682 13684
all 13685
spec 80 3223 1378
spec 13686 513 13687
spec 13680 13569 13688
refl 13597
law 13690
subst 13675 13597 13670 13689 13691
refl 13671
law 13693
subst 13674 13670 13597 13692 13694
addS 13578 13589
law 13696
subst 13595 13671 13598 13695 13697
subst 13595 13598 13574 13669 13698
+ 13580 193
= 13587 13700
= 1 13592
= 13592 1
* 168 13567
* 512 13568
* 13704 13705
* 519 13559
* 1 13707
= 13708 13585
* 222 13558
= 1 13710
= 13710 1
* 168 5
* 222 13713
* 222 17
* 561 13715
= 13716 571
refl 13714
law 13718
subst 13717 13713 512 1378 13719
+ 13214 11514
+ 11538 13721
+ 5 13722
= 1 13716
= 13716 1
+ 5 11538
* 1483 13726
* 1485 11521
= 13728 1
+ 13726 13721
+ 11521 1
+ 17 12912
= 13731 13732
spec 10827 11538 10828
spec 13733 13721 13734
* 51 13726
* 112 13726
+ 13736 13737
* 51 11521
* 127 11521
+ 13739 13740
= 13741 1
+ 13726 13737
+ 11521 13740
= 13744 13731
= 13740 1
+ 11514 13214
+ 1 11539
= 12884 13748
spec 15 11514 1378
spec 13749 13214 13750
* 112 11538
+ 148 13752
* 127 11516
+ 146 13754
= 13755 1
+ 11514 13752
+ 11539 13754
= 13758 12884
= 13754 1
* 5 348
* 17 11509
= 13762 70
refl 13761
law 13764
subst 13763 348 11516 11915 13765
* 11514 17
* 11539 1
* 17 11385
= 13768 13769
spec 12948 112 12949
spec 13770 17 13771
* 148 17
* 146 112
= 13774 12010
refl 13773
law 13776
subst 13775 148 11514 12251 13777
= 1 13774
* 146 1
* 127 70
= 13780 13781
spec 12226 5 12227
spec 13782 17 13783
subst 13779 13773 13752 13784 13777
subst 13760 13773 13767 13778 13785
subst 13760 13767 13761 13772 13786
subst 13760 13761 13214 13766 13787
refl 13757
law 13789
subst 13759 13752 13214 13788 13790
+ 1 13754
= 13755 13792
refl 13753
law 13794
subst 13793 148 11514 12251 13795
subst 13756 13757 13747 13791 13796
* 127 25
+ 146 11385
= 13798 13799
* 364 8
+ 11387 11076
= 13801 13802
all 13803
spec 74 112 1378
spec 13804 5 13805
spec 13800 11538 13806
subst 13746 13753 13747 13797 13807
subst 13746 13747 13721 13751 13808
refl 13743
law 13810
subst 13745 13737 13721 13809 13811
+ 1 13740
= 13741 13813
= 13739 1
* 51 11538
+ 1593 13816
+ 10451 12297
= 13818 1
+ 5 13816
+ 17 12297
= 13821 25
spec 56 11538 1378
refl 13820
law 13824
subst 13822 13816 11538 13823 13825
+ 1 12297
= 13818 13827
refl 13817
law 13829
subst 13828 1593 5 12311 13830
subst 13819 13820 13726 13826 13831
spec 12318 11538 12319
subst 13815 13817 13726 13832 13833
refl 13738
law 13835
subst 13814 13736 13726 13834 13836
subst 13742 13743 13730 13812 13837
spec 12413 13726 12414
subst 13729 13738 13730 13838 13839
subst 13729 13730 13723 13735 13840
* 1483 13713
* 1485 13715
= 13843 12411
= 13715 1
* 13438 5
* 1483 17
= 13847 1
+ 1593 69
+ 10451 348
= 13850 1
+ 5 69
+ 17 348
= 13853 25
refl 13852
law 13855
subst 13854 69 11538 13115 13856
= 13850 13239
refl 13849
law 13859
subst 13858 1593 5 12311 13860
subst 13851 13852 13726 13857 13861
= 12392 12395
spec 1616 17 1617
spec 13863 5 13864
subst 13848 13849 13726 13862 13865
= 13715 12852
= 222 1
spec 8648 51 8649
= 1 1642
= 1642 1
= 1651 193
add0 17
law 13873
refl 13462
law 13875
subst 13872 13461 17 13874 13876
addS 17 0
law 13878
subst 13871 13462 168 13877 13879
refl 13456
law 13881
subst 13870 13456 168 13880 13882
subst 13868 13456 13438 13869 13883
refl 13713
law 13885
subst 13867 168 13438 13884 13886
subst 13845 13846 13726 13866 13887
refl 13842
law 13889
subst 13844 13713 13726 13888 13890
* 1 13715
= 13716 13892
subst 13893 222 1483 1666 13719
subst 13725 13842 13727 13891 13894
subst 13725 13727 13723 13841 13895
subst 13724 13714 13723 13896 13719
+ 5 11514
* 13438 13898
+ 17 11539
* 1483 13900
= 13901 1
+ 11538 13214
+ 13898 13903
+ 11516 13313
+ 13900 13905
= 13906 1
+ 11514 13903
+ 5 13908
+ 11539 13905
+ 17 13910
= 13911 25
= 13910 1
+ 11538 13747
+ 11539 13313
+ 11516 13915
= 13916 12912
refl 13914
law 13918
subst 13917 13747 13721 13751 13919
+ 11539 12912
+ 11516 12884
= 13921 13922
+ 11654 8
+ 11654 1
+ 5 13925
= 13924 13926
all 13927
spec 34 11514 1378
spec 13928 11538 13929
spec 13923 13214 13930
subst 13913 13914 13722 13920 13931
refl 13909
law 13933
subst 13912 13908 13722 13932 13934
+ 13900 1
+ 17 12884
= 13936 13937
spec 10827 11514 10828
spec 13938 13903 13939
subst 13907 13909 13723 13935 13940
* 51 13898
* 17 13898
+ 13942 13943
* 51 13900
* 112 13900
+ 13945 13946
= 13947 1
+ 13898 13943
+ 13900 13946
= 13950 13936
= 13946 1
+ 69 13349
* 112 11539
+ 348 13954
= 13955 1
+ 11538 13349
+ 11516 13954
= 13958 12912
= 13954 1
* 11538 112
spec 12986 112 12987
* 348 127
= 13963 1887
refl 13359
law 13965
subst 13964 69 11538 13115 13966
= 1 13963
spec 13257 112 13258
subst 13968 13359 13349 13969 13966
subst 13960 13359 13961 13967 13970
subst 13960 13961 13214 13962 13971
refl 13957
law 13973
subst 13959 13349 13214 13972 13974
+ 1 13954
= 13955 13976
refl 13953
law 13978
subst 13977 69 11538 13115 13979
subst 13956 13957 13903 13975 13980
* 112 25
+ 348 292
= 13982 13983
spec 11741 5 11742
spec 13984 11514 13985
subst 13952 13953 13903 13981 13986
refl 13949
law 13988
subst 13951 13943 13903 13987 13989
+ 1 13946
= 13947 13991
= 13945 1
+ 1593 13022
* 51 11539
+ 10451 13995
= 13996 1
+ 5 13022
+ 17 13995
= 13999 25
spec 56 11514 1378
refl 13998
law 14002
subst 14000 13022 11514 14001 14003
+ 1 13995
= 13996 14005
refl 13994
law 14007
subst 14006 1593 5 12311 14008
subst 13997 13998 13898 14004 14009
spec 12318 11514 12319
subst 13993 13994 13898 14010 14011
refl 13944
law 14013
subst 13992 13942 13898 14012 14014
subst 13948 13949 13904 13990 14015
spec 13863 13898 13864
subst 13902 13944 13904 14016 14017
subst 13902 13904 13723 13941 14018
* 13438 13567
* 1483 13558
= 14021 12392
= 13558 1
* 1483 5
* 1485 17
= 14025 1
+ 1593 148
+ 10451 146
= 14028 1
+ 5 148
+ 17 146
= 14031 25
refl 14030
law 14033
subst 14032 148 11514 12251 14034
+ 1 146
= 14028 14036
refl 14027
law 14038
subst 14037 1593 5 12311 14039
subst 14029 14030 13898 14035 14040
spec 12413 5 12414
subst 14026 14027 13898 14041 14042
= 13558 12852
refl 13567
law 14045
subst 14044 222 1483 1666 14046
subst 14023 14024 13898 14043 14047
refl 14020
law 14049
subst 14022 13567 13898 14048 14050
* 1 13558
= 13710 14052
refl 13704
law 14054
subst 14053 168 13438 13884 14055
subst 13712 14020 13899 14051 14056
subst 13712 13899 13723 14019 14057
subst 13712 13723 13714 13897 14058
subst 13712 13714 3222 13720 14059
subst 13711 13704 3222 14060 14055
* 9094 1
= 14062 13585
= 1 13707
= 13707 1
* 512 222
* 14066 3222
* 519 561
* 14068 9094
* 1 9094
= 14069 14070
* 519 1
= 14072 5388
spec 66 512 1378
spec 14073 222 14074
refl 14067
law 14076
subst 14071 14066 3222 14075 14077
= 1 14069
* 14068 1
* 519 571
= 14080 14081
* 690 5
* 14083 1
* 690 59
= 14084 14085
all 14086
spec 86 512 1378
spec 14087 222 14088
spec 14082 3222 14089
subst 14079 14067 13705 14090 14077
subst 14065 14067 13525 14078 14091
refl 13705
law 14093
subst 14064 13705 13525 14092 14094
refl 13526
law 14096
subst 14063 13525 13705 14095 14097
subst 13709 3222 13704 14061 14098
* 13558 1
* 7451 14100
* 13710 14072
= 14101 14102
* 8025 59
* 690 1
* 568 14105
= 14104 14106
all 14107
* 9678 59
* 8329 70
= 14109 14110
all 14111
all 14112
spec 354 168 1378
spec 14113 512 14114
spec 14108 13567 14115
spec 14103 13568 14116
subst 13703 13706 13526 14099 14117
refl 13589
law 14119
subst 13702 13589 13526 14118 14120
refl 13583
law 14122
subst 13701 13526 13589 14121 14123
subst 13588 13591 13574 13699 14124
+ 13580 1
= 13581 14126
refl 13579
law 14128
subst 14127 13524 13527 1378 14129
subst 13582 13583 13574 14125 14130
+ 13560 1
* 9095 14132
+ 13580 13677
= 14133 14134
* 13548 8
+ 13549 13683
= 14136 14137
all 14138
spec 74 3223 1378
spec 14139 13569 14140
spec 14135 1 14141
subst 13577 13579 13574 14131 14142
mp 13575 13576 14143
intro 14144
mp 13566 13571 14145
intro 14146
mp 13557 1378 14147
intro 14148
gen 14149
mp 13530 13546 14150
intro 14151
dne 14152
mp 13523 1378 14153
intro 14154
gen 14155
mp 13417 13514 14156
intro 14157
dne 14158
mp 13414 1378 14159
intro 14160
gen 14161
mp 378 1378 14162
intro 14163
dne 14164
intro 14165
intro 14166
intro 14167
intro 14168
gen 14169
gen 14170
gen 14171
gen 14172
mp 401 13404 14173
intro 14174
* 11509 69
= 14176 1
* 112 83
* 112 69
* 127 14179
= 14180 1
* 112 11843
* 146 148
= 1 14183
spec 13782 70 13783
refl 350
law 14186
subst 14184 350 14182 14185 14187
= 14180 11385
= 14179 1
* 17 148
= 1 14191
= 14191 1
= 14191 70
refl 11843
law 14195
subst 14194 70 12852 12972 14196
subst 14193 13347 13210 13368 14197
subst 14192 11843 13210 14198 14196
* 17 64
= 13752 1
* 1 69
= 13761 59
refl 14202
law 14204
subst 14203 69 11538 13115 14205
* 12852 5
spec 12964 5 12965
* 70 5
= 13773 12852
refl 14209
law 14211
subst 14210 70 12852 12972 14212
= 1 13773
spec 12947 5 12977
subst 14214 14209 14200 14215 14212
subst 14201 14209 14207 14213 14216
subst 14201 14207 14202 14208 14217
subst 14201 14202 13210 14206 14218
= 14179 292
refl 83
law 14221
subst 14220 59 64 12940 14222
subst 14190 14200 13210 14219 14223
subst 14190 13210 11843 14199 14224
refl 14178
law 14226
subst 14189 83 11843 14225 14227
subst 14181 14182 350 14188 14228
spec 12225 59 12228
subst 14177 14178 350 14229 14230
gen 14231
gen 14232
gen 14233
gen 14234
mp 355 14175 14235
intro 14236
spec 337 1 1378
mp 283 14238 1378
* 168 1
* 17 12849
s 14241
= 14240 14242
imp 14243 89
all 14244
imp 14245 89
s 59
* 6 14247
= 14248 341
spec 14244 14247 1378
s 64
* 193 14251
* 1 1
* 1 14253
s 14254
= 14252 14255
subst 7737 5 193 1378 7739
s 6
* 6 5
s 14259
* 14258 14260
= 14261 1
+ 14253 14254
+ 14253 14263
+ 14253 14264
+ 1 14265
+ 1 14266
+ 1 14267
+ 51 14268
+ 51 14269
* 193 193
* 193 14271
s 14272
* 6 6
* 6 14274
s 14275
= 1 14276
= 14276 1
+ 14269 51
+ 339 340
+ 339 14280
+ 339 14281
+ 5 14282
+ 5 14283
+ 5 14284
+ 51 14285
+ 14286 51
= 14287 1
+ 14268 51
+ 51 14289
+ 14285 51
+ 51 14291
= 14292 216
= 14291 1
+ 51 14267
+ 1 14295
spec 12348 14267 12350
+ 14267 51
+ 1 14298
+ 14284 51
+ 5 14300
= 14301 8
= 14300 1
+ 51 14266
+ 1 14304
spec 12348 14266 12350
+ 14266 51
+ 1 14307
+ 14283 51
+ 5 14309
= 14310 8
= 14309 1
+ 51 14265
+ 1 14313
spec 12348 14265 12350
+ 14265 51
+ 1 14316
+ 14282 51
+ 5 14318
= 14319 8
= 14318 1
+ 51 14264
+ 14253 14322
+ 339 216
+ 339 1
+ 51 14325
= 14324 14326
+ 12849 8
+ 12849 1
+ 5 14329
= 14328 14330
all 14331
spec 34 14253 1378
spec 14332 51 14333
spec 14327 14264 14334
+ 14264 51
+ 14253 14336
+ 14281 51
+ 339 14338
= 14339 14325
= 14338 1
+ 51 14263
+ 14253 14342
spec 14327 14263 14334
+ 14263 51
+ 14253 14345
+ 14280 51
+ 339 14347
= 14348 14325
= 14347 1
+ 51 14254
+ 14253 14351
spec 14327 14254 14334
+ 14254 51
+ 14253 14354
+ 340 51
+ 339 14356
= 14357 14325
+ 340 1
+ 1 340
= 14359 14360
spec 15 14254 1378
spec 14361 51 14362
refl 14355
law 14364
subst 14358 14354 14351 14363 14365
+ 14280 1
+ 339 14359
= 14367 14368
+ 12849 5
+ 14370 1
= 14371 14328
all 14372
spec 23 14253 1378
spec 14373 14254 14374
spec 14369 51 14375
subst 14350 14355 14352 14366 14376
subst 14350 14352 14342 14353 14377
refl 14346
law 14379
subst 14349 14345 14342 14378 14380
+ 14281 1
+ 339 14367
= 14382 14383
spec 14373 14263 14374
spec 14384 51 14385
subst 14341 14346 14343 14381 14386
subst 14341 14343 14322 14344 14387
refl 14337
law 14389
subst 14340 14336 14322 14388 14390
+ 14282 1
+ 339 14382
= 14392 14393
spec 14373 14264 14374
spec 14394 51 14395
subst 14321 14337 14323 14391 14396
subst 14321 14323 14313 14335 14397
refl 14317
law 14399
subst 14320 14316 14313 14398 14400
+ 14283 1
+ 5 14392
= 14402 14403
spec 22 14265 10870
spec 14404 51 14405
subst 14312 14317 14314 14401 14406
subst 14312 14314 14304 14315 14407
refl 14308
law 14409
subst 14311 14307 14304 14408 14410
+ 14284 1
+ 5 14402
= 14412 14413
spec 22 14266 10870
spec 14414 51 14415
subst 14303 14308 14305 14411 14416
subst 14303 14305 14295 14306 14417
refl 14299
law 14419
subst 14302 14298 14295 14418 14420
+ 14285 1
+ 5 14412
= 14422 14423
spec 22 14267 10870
spec 14424 51 14425
subst 14294 14299 14296 14421 14426
subst 14294 14296 14269 14297 14427
refl 14290
law 14429
subst 14293 14289 14269 14428 14430
+ 14286 1
+ 51 14422
= 14432 14433
spec 1532 14268 1533
spec 14434 51 14435
subst 14288 14290 14270 14431 14436
s 14269
= 1 14287
+ 14269 0
s 14440
+ 14286 0
s 14442
= 14443 193
add0 14269
law 14445
refl 14441
law 14447
subst 14444 14440 14269 14446 14448
addS 14269 0
law 14450
subst 14288 14441 14438 14449 14451
refl 14279
law 14453
subst 14439 14279 14438 14452 14454
= 14276 193
= 14275 1
+ 1 14253
+ 1 14458
+ 51 14459
* 216 14460
+ 5 339
+ 5 14462
+ 51 14463
* 1528 14464
= 14465 1
+ 1 14264
+ 14460 14467
+ 5 14281
+ 14464 14469
= 14470 1
+ 14459 14467
+ 51 14472
+ 14463 14469
+ 51 14474
= 14475 216
= 14474 1
+ 14458 14467
+ 1 14478
+ 14462 14469
+ 5 14480
= 14481 8
= 14480 1
+ 14253 14467
+ 1 14484
+ 339 14469
+ 5 14486
= 14487 8
+ 339 8
+ 5 14325
= 14489 14490
spec 14332 1 14333
spec 14491 14264 14492
refl 14485
law 14494
subst 14488 14484 14266 14493 14495
+ 14462 1
= 14497 14490
spec 22 14253 10870
spec 14498 14467 14499
subst 14483 14485 14267 14496 14500
refl 14479
law 14502
subst 14482 14478 14267 14501 14503
+ 14463 1
+ 5 14497
= 14505 14506
spec 22 14458 10870
spec 14507 14467 14508
subst 14477 14479 14268 14504 14509
refl 14473
law 14511
subst 14476 14472 14268 14510 14512
+ 14464 1
+ 51 14505
= 14514 14515
spec 1532 14459 1533
spec 14516 14467 14517
subst 14471 14473 14269 14513 14518
* 51 14460
* 1 14460
+ 14520 14521
* 51 14464
* 5 14464
+ 14523 14524
= 14525 1
+ 14460 14521
+ 14464 14524
= 14528 14514
= 14524 1
* 1 14459
+ 52 14531
* 5 14463
+ 10921 14533
= 14534 1
+ 1 14531
+ 5 14533
= 14537 8
= 14533 1
* 1 14458
+ 14253 14540
* 5 14462
+ 339 14542
= 14543 14325
* 5 8
+ 339 59
= 14545 14546
spec 73 1 10975
spec 14547 14253 14548
refl 14541
law 14550
subst 14544 14540 14263 14549 14551
spec 14547 14458 14548
subst 14539 14541 14264 14552 14553
refl 14536
law 14555
subst 14538 14531 14264 14554 14556
+ 1 14533
= 14534 14558
refl 14532
law 14560
subst 14559 52 1 10983 14561
subst 14535 14536 14467 14557 14562
spec 10990 14459 10991
subst 14530 14532 14467 14563 14564
refl 14527
law 14566
subst 14529 14521 14467 14565 14567
+ 1 14524
= 14525 14569
= 14523 1
* 51 14459
+ 1569 14572
* 51 14463
+ 1569 14574
= 14575 1
+ 51 14572
+ 51 14574
= 14578 216
= 14574 1
* 51 14458
+ 55 14581
* 51 14462
+ 1593 14583
= 14584 1
+ 1 14581
+ 5 14583
= 14587 8
= 14583 1
* 51 14253
+ 55 14590
* 51 339
+ 1593 14592
= 14593 1
+ 1 14590
+ 5 14592
= 14596 8
spec 56 14253 1378
refl 14595
law 14599
subst 14597 14590 14253 14598 14600
+ 1 14592
= 14593 14602
refl 14591
law 14604
subst 14603 55 1 11444 14605
subst 14594 14595 14458 14601 14606
spec 1596 1 1597
spec 1595 14253 14608
subst 14589 14591 14458 14607 14609
refl 14586
law 14611
subst 14588 14581 14458 14610 14612
+ 1 14583
= 14584 14614
refl 14582
law 14616
subst 14615 55 1 11444 14617
subst 14585 14586 14459 14613 14618
spec 1595 14458 14608
subst 14580 14582 14459 14619 14620
refl 14577
law 14622
subst 14579 14572 14459 14621 14623
+ 1 14574
= 14575 14625
refl 14573
law 14627
subst 14626 1569 51 1584 14628
subst 14576 14577 14460 14624 14629
spec 1591 14459 1598
subst 14571 14573 14460 14630 14631
refl 14522
law 14633
subst 14570 14520 14460 14632 14634
subst 14526 14527 14468 14568 14635
spec 1616 1 1617
spec 1615 14460 14637
subst 14466 14522 14468 14636 14638
subst 14466 14468 14269 14519 14639
* 216 14271
* 1528 14274
= 14642 1613
= 14274 1
* 216 216
* 1528 1528
= 14646 1
+ 216 14458
spec 1531 14458 13482
* 1 216
+ 1589 14650
* 51 1528
* 5 1528
+ 14652 14653
= 14654 1
+ 216 14650
+ 1528 14653
= 14657 1529
= 14653 1
+ 52 14253
+ 10921 339
+ 1 339
= 14661 14662
refl 14660
law 14664
subst 14663 52 1 10983 14665
spec 10990 1 10991
subst 14659 14660 14458 14666 14667
refl 14656
law 14669
subst 14658 14650 14458 14668 14670
+ 1 14653
= 14654 14672
= 14652 1
+ 1569 1593
= 14675 1
+ 51 55
+ 51 1593
= 14678 216
refl 14677
law 14680
subst 14679 55 1 11444 14681
+ 1 1593
= 14675 14683
refl 1590
law 14685
subst 14684 1569 51 1584 14686
subst 14676 14677 216 14682 14687
spec 1591 1 1598
subst 14674 1590 216 14688 14689
refl 14651
law 14691
subst 14673 1589 216 14690 14692
subst 14655 14656 14648 14671 14693
spec 1615 216 14637
subst 14647 14651 14648 14694 14695
subst 14647 14648 14460 14649 14696
* 216 193
* 1528 6
= 14699 1613
refl 14698
law 14701
subst 14700 193 216 13503 14702
* 1 6
= 14274 14704
refl 14271
law 14706
subst 14705 193 216 13503 14707
subst 14644 14698 14645 14703 14708
subst 14644 14645 14460 14697 14709
refl 14641
law 14711
subst 14643 14271 14460 14710 14712
* 1 14274
= 14275 14714
refl 14272
law 14716
subst 14715 193 216 13503 14717
subst 14457 14641 14461 14713 14718
subst 14457 14461 14269 14640 14719
refl 14273
law 14721
subst 14456 14272 14269 14720 14722
subst 14278 14438 14279 14455 14723
subst 14278 14279 14270 14437 14724
subst 14277 14273 14270 14725 14722
+ 51 14458
* 1675 14727
+ 51 1528
+ 51 14462
* 14729 14730
= 14731 1
+ 1 14467
+ 51 14733
+ 14727 14734
+ 5 14469
+ 51 14736
+ 14730 14737
= 14738 1
+ 14458 14734
+ 51 14740
+ 14462 14737
+ 51 14742
= 14743 216
= 14742 1
+ 14253 14734
+ 1 14746
+ 339 14737
+ 5 14748
= 14749 8
= 14748 1
+ 14253 14733
+ 51 14752
+ 339 14736
+ 51 14754
= 14755 216
= 14754 1
spec 14491 14467 14492
subst 14757 14485 14267 14496 14758
refl 14753
law 14760
subst 14756 14752 14267 14759 14761
spec 14327 14733 14334
subst 14751 14753 14295 14762 14763
refl 14747
law 14765
subst 14750 14746 14295 14764 14766
spec 14498 14734 14499
subst 14745 14747 14296 14767 14768
subst 14745 14296 14269 14297 14769
refl 14741
law 14771
subst 14744 14740 14269 14770 14772
+ 14730 1
+ 51 14497
= 14774 14775
spec 1532 14458 1533
spec 14776 14734 14777
subst 14739 14741 14270 14773 14778
* 51 14727
* 216 14727
+ 14780 14781
* 51 14730
* 1528 14730
+ 14783 14784
= 14785 1
+ 14727 14781
+ 14730 14784
= 14788 14774
= 14784 1
+ 1 14263
+ 14727 14791
+ 5 14280
+ 14730 14793
= 14794 1
+ 14458 14791
+ 51 14796
+ 14462 14793
+ 51 14798
= 14799 216
= 14798 1
+ 14253 14791
+ 1 14802
+ 339 14793
+ 5 14804
= 14805 8
spec 14491 14263 14492
refl 14803
law 14808
subst 14806 14802 14467 14807 14809
spec 14498 14791 14499
subst 14801 14803 14733 14810 14811
refl 14797
law 14813
subst 14800 14796 14733 14812 14814
spec 14776 14791 14777
subst 14795 14797 14734 14815 14816
* 1 14727
+ 14780 14818
* 5 14730
+ 14783 14820
= 14821 1
+ 14727 14818
+ 14730 14820
= 14824 14774
= 14820 1
+ 52 14540
+ 10921 14542
= 14828 1
+ 1 14540
+ 5 14542
= 14831 8
refl 14830
law 14833
subst 14832 14540 14263 14549 14834
+ 1 14542
= 14828 14836
refl 14827
law 14838
subst 14837 52 1 10983 14839
subst 14829 14830 14791 14835 14840
spec 10990 14458 10991
subst 14826 14827 14791 14841 14842
refl 14823
law 14844
subst 14825 14818 14791 14843 14845
+ 1 14820
= 14821 14847
= 14783 1
+ 1569 14581
+ 1569 14583
= 14851 1
+ 51 14581
+ 51 14583
= 14854 216
refl 14853
law 14856
subst 14855 14581 14458 14610 14857
= 14851 14614
refl 14850
law 14860
subst 14859 1569 51 1584 14861
subst 14852 14853 14727 14858 14862
spec 1591 14458 1598
subst 14849 14850 14727 14863 14864
refl 14819
law 14866
subst 14848 14780 14727 14865 14867
subst 14822 14823 14792 14846 14868
spec 1615 14727 14637
subst 14790 14819 14792 14869 14870
subst 14790 14792 14734 14817 14871
refl 14787
law 14873
subst 14789 14781 14734 14872 14874
+ 1 14784
= 14785 14876
refl 14782
law 14878
subst 14877 14780 14727 14865 14879
subst 14786 14787 14735 14875 14880
* 14729 1
+ 55 1613
= 14882 14883
spec 1616 216 1617
spec 14884 14727 14885
subst 14732 14782 14735 14881 14886
subst 14732 14735 14270 14779 14887
* 193 1
s 14889
* 1675 14890
* 14729 14260
= 14892 14882
= 14260 1
+ 14458 51
+ 14462 51
= 14896 1
+ 51 14253
+ 1 14898
spec 12348 14253 12350
+ 14253 51
+ 1 14901
+ 339 51
+ 5 14903
= 14904 8
= 14325 14662
spec 15 14253 1378
spec 14906 51 14907
refl 14902
law 14909
subst 14905 14901 14898 14908 14910
spec 14498 51 14499
subst 14897 14902 14899 14911 14912
subst 14897 14899 14727 14900 14913
s 14458
= 1 14896
+ 14458 0
s 14917
+ 14462 0
s 14919
= 14920 193
add0 14458
law 14922
refl 14918
law 14924
subst 14921 14917 14458 14923 14925
addS 14458 0
law 14927
subst 14897 14918 14915 14926 14928
refl 14895
law 14930
subst 14916 14895 14915 14929 14931
= 14260 193
= 14259 1
* 216 1
* 1528 5
= 14936 1
+ 55 14253
+ 1593 339
= 14939 14662
refl 14938
law 14941
subst 14940 55 1 11444 14942
spec 1615 1 14637
subst 14937 14938 14458 14943 14944
= 14259 64
refl 14889
law 14947
subst 14946 193 216 13503 14948
subst 14934 14935 14458 14945 14949
refl 14890
law 14951
subst 14933 14889 14458 14950 14952
subst 14894 14915 14895 14932 14953
subst 14894 14895 14727 14914 14954
refl 14891
law 14956
subst 14893 14890 14727 14955 14957
* 1 14260
= 14261 14959
s 193
= 14258 1
+ 216 51
+ 1528 51
= 14964 1
+ 51 2064
+ 51 13454
= 14967 216
refl 14966
law 14969
subst 14968 2064 216 13487 14970
spec 1531 51 13482
subst 14965 14966 1675 14971 14972
s 216
= 1 14964
+ 216 0
s 14976
+ 1528 0
s 14978
= 14979 193
add0 216
law 14981
refl 14977
law 14983
subst 14980 14976 216 14982 14984
addS 216 0
law 14986
subst 14965 14977 14974 14985 14987
refl 14963
law 14989
subst 14975 14963 14974 14988 14990
= 14258 193
refl 14961
law 14993
subst 14992 193 216 13503 14994
subst 14962 14974 14963 14991 14995
subst 14962 14963 1675 14973 14996
* 14961 14890
refl 14998
law 14999
subst 14960 14961 1675 14997 15000
subst 14262 14891 14728 14958 15001
subst 14262 14728 14270 14888 15002
subst 14262 14270 14273 14726 15003
subst 14256 193 5 14257 15004
mp 14249 14250 15005
intro 15006
mp 14246 1378 15007
intro 15008
gen 15009
mp 196 14239 15010
intro 15011
dne 15012
intro 15013
gen 15014
mp 347 14237 15015
intro 15016
spec 198 1 1378
= 0 1
imp 15019 89
imp 283 15020
spec 189 0 1378
spec 15021 1 15022
mp 283 15023 1378
subst 9685 1 0 1378 9808
mp 15019 15024 15025
intro 15026
mp 192 15018 15027
intro 15028
gen 15029
mp 338 15017 15030
intro 15031
= 8 222
imp 15033 89
all 15034
imp 15035 89
imp 15036 322
imp 283 15037
all 15038
imp 15039 326
imp 15040 89
imp 15041 89
imp 283 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
imp 334 15047
all 15048
= 8 0
imp 15050 89
all 15051
imp 15052 89
imp 15053 322
imp 283 15054
all 15055
imp 15056 200
imp 15057 89
imp 15058 89
imp 283 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
ind 334
= 59 168
imp 15066 89
all 15067
imp 15068 89
imp 15053 15069
imp 283 15070
all 15071
imp 102 89
imp 15072 15073
imp 15074 89
imp 15075 89
imp 220 15076
imp 15077 89
spec 15062 193 1378
mp 220 1378 13419
= 216 0
imp 15081 89
all 15082
imp 15083 89
spec 181 0 1378
imp 108 283
imp 279 15086
all 15087
spec 125 51 1378
spec 15088 1 15089
spec 15087 0 15090
mp 283 15091 1378
mp 15053 15092 1378
mp 15084 15085 15093
intro 15094
dne 15095
intro 15096
intro 15097
gen 15098
mp 15072 1378 15099
mp 102 15100 9462
intro 15101
mp 15075 15080 15102
intro 15103
mp 15078 15079 15104
intro 15105
mp 15064 15065 15106
= 8 561
imp 15108 89
all 15109
imp 15110 89
imp 15111 322
imp 283 15112
all 15113
imp 635 89
imp 15114 15115
imp 15116 89
imp 15117 89
imp 283 15118
imp 15119 89
imp 15120 89
all 15121
imp 15122 89
* 5 168
= 216 15124
imp 15125 89
all 15126
imp 15127 89
* 17 222
= 59 15129
imp 15130 89
all 15131
imp 15132 89
imp 15036 15133
imp 283 15134
all 15135
= 113 15124
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 15136 15141
imp 15142 89
imp 15143 89
imp 15128 15144
imp 15145 89
spec 15121 14704 1378
= 216 168
imp 15148 89
all 15149
imp 15150 89
spec 290 1 1378
spec 289 6 15152
mp 283 15153 1378
spec 220 5 1378
mp 15151 15154 15155
mp 15128 1378 15156
= 1 168
imp 15158 89
= 70 112
imp 15160 89
all 15161
imp 15162 89
= 70 148
imp 15164 89
all 15165
imp 15166 89
imp 15163 15167
spec 303 1 1378
spec 302 5 15169
spec 15168 168 15170
imp 363 416
imp 283 15172
spec 15173 1 1378
mp 283 15174 1378
spec 305 17 12731
spec 209 168 10216
mp 15036 15177 1378
mp 15159 15178 1378
mp 226 15176 15179
mp 318 15175 15180
mp 322 15171 15181
mp 15133 1378 15182
intro 15183
= 64 15124
spec 15131 5 1378
= 12852 15129
subst 9685 1 168 1378 9808
* 1 222
= 227 15189
spec 66 168 1378
spec 15190 5 15191
subst 15187 168 1 15188 15192
mp 15185 15186 15193
intro 15194
mp 15133 1378 15195
intro 15196
mp 15159 15184 15197
intro 15198
dne 15199
intro 15200
intro 15201
gen 15202
mp 15136 1378 15203
= 8 15124
imp 15205 89
all 15206
imp 15207 89
spec 8640 1 8641
spec 10383 14704 15209
mp 121 15210 1378
spec 313 1 1378
spec 312 6 15212
mp 15151 15213 15155
mp 15208 15211 15214
mp 15140 15204 15215
intro 15216
mp 15143 15157 15217
intro 15218
mp 15146 15147 15219
intro 15220
intro 15221
mp 121 1378 1378
intro 15223
intro 15224
mp 327 1378 15225
intro 15226
dne 15227
mp 121 15222 15228
intro 15229
mp 325 1378 1378
intro 15231
intro 15232
mp 327 1378 15233
intro 15234
dne 15235
mp 325 15230 15236
intro 15237
mp 328 1378 1378
intro 15239
intro 15240
mp 330 1378 15241
intro 15242
dne 15243
mp 328 15238 15244
intro 15245
mp 330 1378 8817
intro 15247
dne 15248
mp 283 15246 15249
intro 15250
mp 331 15251 1378
mp 15123 1378 15252
intro 15253
gen 15254
mp 333 1378 15255
intro 15256
dne 15257
intro 15258
gen 15259
mp 15049 15107 15260
gen 15261
mp 336 15032 15262
intro 15263
+ 10924 1
= 15265 69
imp 15266 89
all 15267
imp 15268 89
= 25 10924
imp 15270 89
all 15271
imp 15272 89
= 113 11727
imp 15274 89
all 15275
imp 15276 89
+ 11727 1
= 15278 5
imp 15279 89
all 15280
imp 15281 89
imp 15282 121
imp 15277 15283
spec 10384 10921 10385
spec 15284 59 15285
= 5 10921
spec 10223 10921 10224
= 1 10924
refl 10921
law 15290
subst 15289 10921 5 10947 15291
mp 15287 15288 15292
mp 15273 15286 15293
= 15278 148
imp 15295 89
all 15296
imp 15297 89
imp 283 15298
imp 12539 15299
= 147 11738
imp 15301 89
all 15302
imp 15303 89
imp 108 15304
imp 10432 15305
all 15306
= 1511 112
imp 15308 89
all 15309
imp 15310 89
* 364 17
+ 15312 1
= 15313 148
imp 15314 89
all 15315
imp 15316 89
imp 108 15317
imp 15311 15318
all 15319
all 15320
spec 157 5 1378
spec 15321 5 15322
spec 15307 51 15323
spec 15300 1 15324
mp 8848 15325 8850
mp 283 15326 1378
mp 15269 15294 15327
intro 15328
gen 15329
gen 15330
mp 314 15264 15331
intro 15332
+ 13456 1
= 15334 13454
imp 15335 89
all 15336
imp 15337 89
= 11606 18
imp 15339 89
all 15340
imp 15341 89
imp 15342 10381
all 15343
spec 166 5 1378
spec 15344 1 15345
spec 164 51 15346
= 169 13454
imp 15348 89
all 15349
imp 15350 89
= 15334 168
imp 15352 89
all 15353
imp 15354 89
+ 1642 1
= 15356 222
imp 15357 89
all 15358
imp 15359 89
= 15356 5
imp 15361 89
all 15362
imp 15363 89
imp 3266 15364
imp 15360 15365
+ 1647 1
= 15367 17
imp 15368 89
all 15369
imp 15370 89
= 15367 5
imp 15372 89
all 15373
imp 15374 89
imp 108 15375
imp 15371 15376
all 15377
spec 125 13454 1378
spec 15378 6 15379
spec 15366 2064 15380
= 13454 6
imp 13458 15364
spec 110 13454 1378
spec 15383 6 15384
refl 6
law 15386
subst 15158 6 1528 13475 15387
subst 13458 1528 6 15388 13455
mp 15382 15385 15389
mp 15355 15381 15390
= 7 13454
imp 15392 89
all 15393
imp 15394 89
= 665 168
imp 15396 89
all 15397
imp 15398 89
imp 186 3266
imp 15399 15400
spec 3279 193 3280
spec 15401 2064 15402
mp 173 15403 1378
= 193 2064
imp 13485 186
spec 110 193 1378
spec 15406 2064 15407
subst 13488 2064 216 13487 13501
subst 13485 216 2064 15409 13503
mp 15405 15408 15410
mp 15395 15404 15411
mp 15351 15391 15412
mp 15338 15347 15413
intro 15414
gen 15415
gen 15416
mp 307 15333 15417
intro 15418
= 11385 348
imp 15420 89
all 15421
imp 15422 89
* 112 64
= 15424 69
spec 15421 64 1378
* 127 11538
= 15427 1
* 292 5
* 11738 17
= 15430 12852
refl 15429
law 15432
subst 15431 292 17 1378 15433
= 1 15430
spec 12226 1 12227
spec 11773 5 15436
subst 15435 15429 15424 15437 15433
subst 15428 15429 69 15434 15438
mp 15425 15426 15439
intro 15440
mp 15423 1378 15441
intro 15442
gen 15443
mp 295 1378 15444
intro 15445
dne 15446
intro 15447
gen 15448
gen 15449
gen 15450
mp 304 15419 15451
intro 15452
+ 1569 1
= 15454 69
imp 15455 89
all 15456
imp 15457 89
= 216 1569
imp 15459 89
all 15460
imp 15461 89
= 15454 5
imp 15463 89
all 15464
imp 15465 89
imp 15466 283
imp 15462 15467
spec 15088 1569 15089
spec 15468 59 15469
= 51 1569
= 51 1
imp 15472 283
spec 110 51 1378
spec 15473 1569 15474
= 1 1569
refl 1569
law 15477
subst 15476 1569 51 1584 15478
mp 15471 15475 15479
mp 15462 15470 15480
= 15454 148
imp 15482 89
all 15483
imp 15484 89
imp 283 15485
imp 493 15486
= 10452 11738
imp 15488 89
all 15489
imp 15490 89
imp 108 15491
imp 359 15492
all 15493
spec 10467 5 10468
spec 15494 51 15495
spec 15487 1 15496
mp 279 15497 1378
mp 283 15498 1378
mp 15458 15481 15499
intro 15500
intro 15501
gen 15502
gen 15503
mp 291 15453 15504
intro 15505
imp 255 89
all 15507
= 9480 17
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
imp 616 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
* 193 5
spec 239 15519 1378
spec 15518 17 15520
imp 624 89
all 15522
imp 15523 89
spec 15522 1 1378
imp 9487 624
* 381 1
+ 15527 5
= 15528 512
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 2746 15533
imp 15534 89
imp 15535 2755
all 15536
= 248 519
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 246 15542
imp 15543 89
= 519 257
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
imp 246 15549
imp 15550 89
imp 15544 15551
all 15552
all 15553
spec 268 112 1378
spec 15554 17 15555
spec 15537 5 15556
spec 15526 1 15557
mp 255 15558 1378
mp 264 15525 15559
intro 15560
mp 15524 1378 15561
intro 15562
gen 15563
mp 15508 15521 15564
intro 15565
dne 15566
gen 15567
gen 15568
gen 15569
mp 275 15506 15570
intro 15571
mp 254 1378 9619
intro 15573
dne 15574
mp 246 1378 15575
mp 252 1378 1378
intro 15577
intro 15578
mp 254 1378 15579
intro 15580
dne 15581
spec 464 1 1378
= 1 9632
subst 15584 248 127 1378 9643
subst 6714 248 257 9644 15585
mp 258 15583 15586
intro 15587
mp 466 1378 15588
intro 15589
gen 15590
mp 251 15582 15591
intro 15592
dne 15593
mp 261 15576 15594
intro 15595
intro 15596
gen 15597
gen 15598
gen 15599
gen 15600
mp 269 15572 15601
intro 15602
= 228 168
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
imp 226 15608
imp 15609 89
imp 15610 89
all 15611
imp 15612 89
imp 238 15613
all 15614
= 7 168
imp 15616 89
all 15617
imp 15618 89
+ 14240 5
= 15620 0
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
imp 15619 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
ind 238
+ 58 0
= 15632 0
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
imp 220 15637
imp 15638 89
spec 15628 0 1378
* 193 0
+ 15641 0
= 15642 0
spec 15634 0 1378
* 6 0
+ 15645 0
= 15646 1
mul0 193
law 15648
add0 15641
law 15650
subst 15647 15641 0 15649 15651
mp 15643 15644 15652
intro 15653
mp 15636 15080 15654
intro 15655
mp 15639 15640 15656
intro 15657
mp 15630 15631 15658
+ 571 5
= 15660 222
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 12517 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
mp 232 1378 1378
intro 15671
intro 15672
mp 234 1378 15673
intro 15674
dne 15675
+ 9681 5
= 15677 561
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
imp 12608 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
= 6 222
imp 15688 89
s 168
+ 15690 1
= 15691 561
imp 15692 89
all 15693
imp 15694 89
+ 571 168
= 15696 222
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
imp 15695 15701
imp 15702 89
spec 15685 6 1378
imp 13453 89
s 222
+ 15706 1
= 15707 5
imp 15708 89
all 15709
imp 15710 89
imp 15705 15711
imp 3266 15712
spec 210 6 1378
spec 15713 222 15714
mp 8856 15715 1378
mp 15689 15716 1378
mp 15695 1378 15717
+ 227 6
= 15719 168
spec 15698 1 1378
+ 568 168
= 15722 1
s 228
s 9666
= 15725 193
refl 15724
law 15727
subst 15726 228 17 1378 15728
addS 227 5
law 15730
subst 15723 15724 168 15729 15731
mp 15720 15721 15732
intro 15733
mp 15700 15718 15734
intro 15735
mp 15703 15704 15736
intro 15737
mp 15687 1378 15738
intro 15739
+ 571 0
= 15741 222
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
imp 10440 15746
imp 15747 89
spec 15685 0 1378
spec 220 112 1378
mp 10440 1378 15750
* 222 193
+ 15752 0
= 15753 168
spec 15743 193 1378
+ 10110 0
= 15756 1
+ 227 222
= 9954 1
+ 64 1
+ 64 168
= 15760 15761
= 1 561
subst 15158 6 222 1378 15387
refl 222
law 15765
subst 15763 222 6 15764 15766
+ 58 6
refl 15768
law 15769
subst 15762 6 222 15767 15770
subst 15759 15719 168 15732 15771
mulS 222 1
law 15773
add0 15752
law 15775
subst 15757 15752 15758 15774 15776
subst 15757 15758 168 15772 15777
mp 15754 15755 15778
intro 15779
mp 15745 15751 15780
intro 15781
mp 15748 15749 15782
intro 15783
mp 15687 1378 15784
intro 15785
mp 15689 15740 15786
intro 15787
dne 15788
mp 15687 1378 15789
intro 15790
gen 15791
mp 231 15676 15792
intro 15793
dne 15794
intro 15795
mp 234 1378 9843
intro 15797
dne 15798
mp 226 15796 15799
mp 15670 1378 15800
intro 15801
gen 15802
mp 237 1378 15803
intro 15804
dne 15805
intro 15806
gen 15807
mp 15615 15659 15808
gen 15809
mp 240 15603 15810
intro 15811
imp 97 220
spec 175 0 1378
spec 15813 1 15814
mp 97 15815 12499
gen 15816
mp 221 15812 15817
intro 15818
spec 3279 1 3280
spec 12493 5 15820
spec 7705 1 7706
mp 108 15822 1378
mp 187 15823 1378
mp 186 15821 15824
mp 204 15825 1378
mp 7047 7048 15826
intro 15827
dne 15828
intro 15829
intro 15830
gen 15831
gen 15832
mp 215 15819 15833
intro 15834
mp 192 15018 1378
spec 718 1 1378
+ 561 5
= 15838 1
= 1 133
refl 135
law 15841
subst 15840 135 17 1378 15842
subst 10739 17 135 15843 10746
= 15838 128
+ 51 8647
+ 112 193
+ 127 6
= 1 15848
= 15848 1
+ 112 216
+ 127 1528
= 15852 1
+ 51 113
+ 51 8247
= 15855 216
spec 1644 1 1645
refl 15854
law 15858
subst 15856 113 8647 15857 15859
spec 1509 1 1516
subst 15853 15854 15846 15860 15861
= 15848 128
refl 15847
law 15864
subst 15863 193 216 13503 15865
subst 15850 15851 15846 15862 15866
subst 15849 15847 15846 15867 15865
+ 1483 1
+ 1485 5
= 15870 1
spec 1527 1 1534
subst 15871 15854 15846 15860 15872
= 15838 13
refl 665
law 15875
subst 15874 222 1483 1666 15876
subst 15839 15869 15846 15873 15877
subst 15839 15846 15847 15868 15878
subst 15845 193 5 14257 15879
subst 15839 135 17 15844 15880
mp 12488 15837 15881
intro 15882
mp 720 1378 15883
intro 15884
gen 15885
mp 196 15836 15886
intro 15887
dne 15888
mp 12491 1378 15889
intro 15890
= 112 113
= 1 1650
refl 13461
law 15894
subst 15893 13461 17 13874 15895
subst 15892 0 1 15025 15896
subst 1336 25 5 1378 15897
mp 37 1378 15898
intro 15899
dne 15900
mp 12491 1378 15901
intro 15902
mp 192 15891 15903
intro 15904
dne 15905
mp 12491 1378 15906
intro 15907
gen 15908
mp 107 1378 15909
intro 15910
dne 15911
intro 15912
intro 15913
gen 15914
gen 15915
mp 211 15835 15916
intro 15917
imp 186 89
= 8 168
imp 15920 89
all 15921
imp 15922 89
imp 15919 15923
all 15924
imp 206 15925
all 15926
imp 97 89
imp 15928 15053
all 15929
ind 206
mp 97 1378 12499
intro 15932
dne 15933
intro 15934
gen 15935
mp 15930 15931 15936
= 25 222
imp 15938 89
all 15939
imp 15940 89
spec 175 1 1378
spec 174 17 15942
imp 15115 363
spec 15944 1 1378
= 562 6
imp 15946 89
all 15947
imp 15948 89
imp 635 15949
spec 175 17 1378
spec 15950 1 15951
mp 121 15952 1378
subst 3276 193 5 14257 15953
mp 12491 1378 15954
intro 15955
mp 326 15945 15956
mp 318 15943 15957
subst 15111 193 5 14257 15958
mp 15941 1378 15959
intro 15960
gen 15961
mp 196 15836 15962
intro 15963
dne 15964
mp 15923 1378 15965
intro 15966
spec 97 6 1378
subst 15036 0 1 15025 15968
mp 15923 1378 15969
intro 15970
mp 192 15967 15971
intro 15972
dne 15973
intro 15974
gen 15975
intro 15976
gen 15977
mp 15927 15937 15978
mp 207 15918 15979
intro 15980
= 193 0
imp 15982 89
= 6 193
imp 15984 89
all 15985
imp 15986 89
imp 15983 15987
imp 198 15988
all 15989
= 0 0
imp 15991 89
= 0 193
imp 15993 89
all 15994
imp 15995 89
imp 15992 15996
ind 198
refl 0
law 15999
mp 15991 1378 16000
intro 16001
dne 16002
intro 16003
mp 15997 15998 16004
= 193 193
spec 15985 1 1378
refl 193
law 16008
mp 16006 16007 16009
intro 16010
intro 16011
intro 16012
gen 16013
mp 15990 16005 16014
mp 199 15981 16015
intro 16016
mp 186 15821 1378
spec 110 1 1378
spec 109 5 16019
subst 7737 5 1 1378 7739
mp 9685 16020 16021
mp 204 16018 16022
mp 7047 7048 16023
intro 16024
intro 16025
gen 16026
gen 16027
mp 190 16017 16028
intro 16029
nz 1
law 16031
+ 5 193
= 16033 13459
+ 1 6
= 16035 2194
= 6 0
imp 16036 16037
+ 1 168
= 16039 13
= 168 5
imp 16040 16041
all 16042
spec 46 193 1378
spec 16043 0 16044
spec 16038 5 16045
+ 17 6
= 16047 1
= 1 13461
refl 13459
law 16050
subst 16049 13459 5 13465 16051
subst 13437 5 13459 16052 1378
+ 17 1528
= 16054 1
+ 17 216
= 16056 13447
spec 11139 51 11140
spec 16057 1 16058
subst 16055 1530 13434 13445 16059
= 16047 25
refl 16033
law 16062
subst 16061 193 216 13503 16063
subst 16048 12347 13434 16060 16064
subst 16048 13434 7 13480 16065
subst 16048 7 13459 16053 16066
mp 16034 16046 16067
mp 15982 16032 16068
mp 89 1378 16069
intro 16070
gen 16071
mp 179 1378 16072
intro 16073
dne 16074
intro 16075
gen 16076
mp 182 16030 16077
intro 16078
spec 15397 1 1378
= 8223 193
= 1 135
refl 25
law 16083
subst 16082 25 5 1378 16084
subst 7737 5 25 16085 7739
= 8223 1
+ 51 42
s 25
= 1 8224
= 8224 1
+ 42 51
+ 5 112
+ 16093 51
= 16094 1
+ 1 13438
spec 12348 17 12350
+ 1 13456
+ 5 1642
= 16099 8
refl 16098
law 16101
subst 16100 13456 13438 13869 16102
+ 16093 1
= 16104 11137
spec 22 17 10870
spec 16105 51 16106
subst 16095 16098 16096 16103 16107
subst 16095 16096 16088 16097 16108
s 42
= 1 16094
+ 42 0
s 16112
+ 16093 0
s 16114
= 16115 193
add0 42
law 16117
refl 16113
law 16119
subst 16116 16112 42 16118 16120
addS 42 0
law 16122
subst 16095 16113 16110 16121 16123
refl 16092
law 16125
subst 16111 16092 16110 16124 16126
= 8224 193
spec 8648 1 8649
refl 16089
law 16130
subst 16128 25 42 16129 16131
subst 16091 16110 16092 16127 16132
subst 16091 16092 16088 16109 16133
subst 16090 16089 16088 16134 16131
+ 1483 5
= 16136 1
+ 51 135
= 16138 216
refl 13447
law 16140
subst 16139 25 42 16129 16141
= 15869 15854
spec 1532 17 1533
spec 16143 1 16144
subst 16137 13447 16088 16142 16145
= 8223 13
refl 169
law 16148
subst 16147 168 13438 13884 16149
subst 16087 13446 16088 16146 16150
subst 16087 16088 16089 16135 16151
subst 16081 25 5 16086 16152
mp 170 16080 16153
intro 16154
mp 15399 1378 16155
intro 16156
gen 16157
mp 107 1378 16158
intro 16159
dne 16160
intro 16161
gen 16162
gen 16163
mp 176 16079 16164
intro 16165
spec 130 1 1378
+ 113 5
= 16168 18
= 11606 113
= 8247 112
imp 16170 16171
= 8299 8
= 6938 5
imp 16173 16174
all 16175
spec 40 113 1378
spec 16176 17 16177
spec 16172 5 16178
+ 8247 17
= 16180 1
+ 1 16093
+ 133 5
= 1 16183
= 16183 1
+ 17 127
+ 16186 5
= 16187 1
+ 5 8647
spec 32 112 11155
+ 17 8247
= 16191 25
refl 11137
law 16193
subst 16192 113 8647 15857 16194
+ 16186 1
+ 17 128
= 16196 16197
spec 10827 112 10828
spec 16198 1 16199
subst 16188 11137 16189 16195 16200
subst 16188 16189 16182 16190 16201
= 16183 13
spec 1644 5 1645
refl 159
law 16205
subst 16203 135 16093 16204 16206
subst 16185 16104 16182 16202 16207
subst 16184 159 16182 16208 16206
+ 8647 5
+ 5 127
+ 16211 17
= 16212 1
+ 1 135
+ 5 133
= 16215 8
refl 16214
law 16217
subst 16216 135 16093 16204 16218
+ 16211 1
= 16220 11300
spec 22 112 10870
spec 16221 5 16222
subst 16213 16214 16182 16219 16223
= 16180 42
refl 16168
law 16226
subst 16225 113 8647 15857 16227
subst 16181 16210 16182 16224 16228
subst 16181 16182 159 16209 16229
subst 16181 159 18 1378 16230
mp 16169 16179 16231
mp 114 16167 16232
intro 16233
mp 132 1378 16234
intro 16235
gen 16236
mp 162 1378 16237
intro 16238
dne 16239
intro 16240
gen 16241
gen 16242
gen 16243
mp 167 16166 16244
intro 16245
* 364 112
+ 16247 1
= 16248 146
imp 16249 89
all 16250
imp 16251 89
* 512 127
+ 16253 1
= 16254 16247
imp 16255 89
all 16256
imp 16257 89
+ 11514 11385
+ 16247 16259
= 16260 146
spec 16256 16259 1378
+ 11539 64
+ 16253 16263
= 16264 12010
= 1 794
refl 475
law 16267
subst 16266 475 127 1378 16268
subst 9634 127 475 16269 9636
* 794 5
+ 11539 16271
+ 16253 16272
* 794 1
= 16273 16274
= 1 8247
refl 113
law 16277
subst 16276 113 17 1378 16278
subst 10739 17 113 16279 10746
= 16273 1
+ 11514 11654
+ 5343 16282
+ 64 16283
* 475 113
* 794 8247
= 1 16286
= 16286 1
+ 5 364
* 16289 8647
+ 17 512
* 16291 16211
= 16292 1
+ 64 11514
+ 5343 11654
+ 16294 16295
+ 11538 11539
* 127 512
+ 10770 16298
+ 16297 16299
= 16300 1
+ 11514 16295
+ 64 16302
+ 11539 16299
+ 11538 16304
= 16305 11557
+ 11539 10797
+ 10770 12884
= 16307 16308
spec 13928 5343 13929
spec 16309 11654 16310
refl 16303
law 16312
subst 16306 16302 16283 16311 16313
+ 16297 1
+ 11538 12884
= 16315 16316
spec 11674 11514 11675
spec 16317 16295 16318
subst 16301 16303 16284 16314 16319
* 5 8647
* 364 8647
+ 16321 16322
* 17 16211
* 512 16211
+ 16324 16325
= 16326 1
+ 16294 16322
+ 16297 16325
= 16329 16315
= 16325 1
+ 11076 16247
+ 11359 16253
= 16333 1
+ 5343 16247
+ 10770 16253
= 16336 10797
spec 11366 112 11367
refl 16335
law 16339
subst 16337 16247 11654 16338 16340
+ 1 16253
= 16333 16342
refl 16332
law 16344
subst 16343 11076 5343 11368 16345
subst 16334 16335 16295 16341 16346
* 512 8
+ 11359 11365
= 16348 16349
* 519 8
* 519 5
+ 16352 14072
= 16351 16353
all 16354
spec 74 364 1378
spec 16355 1 16356
spec 16350 112 16357
subst 16331 16332 16295 16347 16358
refl 16328
law 16360
subst 16330 16322 16295 16359 16361
+ 1 16325
= 16326 16363
= 16324 1
+ 59 11514
+ 69 11539
= 16367 13748
refl 16366
law 16369
subst 16368 59 64 12940 16370
spec 10938 1 10939
spec 72 112 16372
subst 16365 16366 16294 16371 16373
refl 16323
law 16375
subst 16364 16321 16294 16374 16376
subst 16327 16328 16296 16362 16377
* 16291 1
+ 70 11365
= 16379 16380
* 135 1
+ 292 59
= 16382 16383
all 16384
spec 80 5 1378
spec 16385 364 16386
spec 16381 8647 16387
subst 16293 16323 16296 16378 16388
subst 16293 16296 16284 16320 16389
* 16289 113
* 16291 8247
= 16392 16379
refl 16391
law 16394
subst 16393 113 8647 15857 16395
* 1 8247
= 16286 16397
spec 4113 5 4114
refl 16285
law 16400
subst 16398 475 16289 16399 16401
subst 16288 16391 16290 16396 16402
subst 16288 16290 16284 16390 16403
subst 16287 16285 16284 16404 16401
+ 5343 11514
+ 64 16406
+ 11654 16407
+ 10770 11539
+ 11538 16409
+ 16298 16410
= 16411 1
+ 11654 16406
+ 64 16413
+ 16298 16409
+ 11538 16415
= 16416 11557
= 16415 1
+ 11654 11514
+ 5343 16419
+ 16298 11539
+ 10770 16421
= 16422 10797
+ 16298 1
+ 1 16298
= 16424 16425
spec 15 11654 1378
spec 16426 11514 16427
refl 16420
law 16429
subst 16423 16419 16282 16428 16430
+ 16298 10797
+ 10770 16424
= 16432 16433
* 364 519
+ 16435 8
+ 16435 1
+ 5 16437
= 16436 16438
all 16439
spec 34 11654 1378
spec 16440 5343 16441
spec 16434 11514 16442
subst 16418 16420 16283 16431 16443
refl 16414
law 16445
subst 16417 16413 16283 16444 16446
+ 16298 11557
+ 11538 16424
= 16448 16449
spec 16440 64 16441
spec 16450 16406 16451
subst 16412 16414 16284 16447 16452
* 475 1
+ 11514 16454
+ 11654 16455
+ 16298 16272
= 16457 16424
= 16272 1
+ 64 5343
+ 11514 16460
+ 11538 10770
+ 11539 16462
= 16463 1
+ 11514 5343
+ 64 16465
+ 11539 10770
+ 11538 16467
= 16468 11557
spec 13749 5343 13750
refl 16466
law 16471
subst 16469 16465 16406 16470 16472
+ 11539 11557
= 16474 16316
spec 13928 64 13929
spec 16475 5343 16476
subst 16464 16466 16407 16473 16477
= 16272 12884
= 16271 1
* 16289 1
* 16291 5
= 16482 1
+ 59 11076
+ 69 11359
= 16485 1
+ 64 11076
+ 11538 11359
= 16488 11557
refl 16487
law 16490
subst 16489 11076 5343 11368 16491
= 16485 11372
refl 16484
law 16494
subst 16493 59 64 12940 16495
subst 16486 16487 16460 16492 16496
spec 16381 1 16387
subst 16483 16484 16460 16497 16498
= 16271 64
refl 16454
law 16501
subst 16500 475 16289 16399 16502
subst 16480 16481 16460 16499 16503
refl 16455
law 16505
subst 16479 16454 16460 16504 16506
subst 16459 16461 16407 16478 16507
refl 16456
law 16509
subst 16458 16455 16407 16508 16510
+ 1 16272
= 16273 16512
+ 16247 16455
refl 16514
law 16515
subst 16513 16247 11654 16338 16516
subst 16281 16456 16408 16511 16517
subst 16281 16408 16284 16453 16518
subst 16281 16284 16285 16405 16519
subst 16275 113 17 16280 16520
subst 16265 475 127 16270 16521
mp 16261 16262 16522
intro 16523
mp 16258 1378 16524
intro 16525
gen 16526
mp 116 1378 16527
intro 16528
dne 16529
mp 16252 1378 16530
intro 16531
gen 16532
mp 131 1378 16533
intro 16534
dne 16535
intro 16536
intro 16537
gen 16538
gen 16539
gen 16540
gen 16541
mp 158 16246 16542
intro 16543
+ 3969 1
= 16545 133
imp 16546 89
all 16547
imp 16548 89
+ 1150 1
= 16550 3969
imp 16551 89
all 16552
imp 16553 89
+ 3969 8
= 16555 133
spec 16552 8 1378
+ 1150 18
= 16558 8647
+ 794 1
= 16558 16560
= 16558 1
+ 5 3980
+ 1 16563
+ 475 113
+ 794 8247
= 1 16566
= 16566 1
+ 16289 8647
+ 16291 16211
= 16570 1
+ 1 3980
+ 5 16572
spec 32 3980 11155
+ 364 8647
+ 5 16575
+ 512 16211
+ 17 16577
= 16578 25
= 16577 1
+ 1 3969
+ 5 1150
= 16582 8
refl 16581
law 16584
subst 16583 3969 3980 4115 16585
spec 4012 1 4013
spec 5495 112 16587
subst 16580 16581 16572 16586 16588
refl 16576
law 16590
subst 16579 16575 16572 16589 16591
+ 16291 1
+ 17 4005
= 16593 16594
spec 10827 364 10828
spec 16595 8647 16596
subst 16571 16576 16573 16592 16597
subst 16571 16573 16564 16574 16598
+ 16289 113
+ 16291 8247
= 16601 16593
refl 16600
law 16603
subst 16602 113 8647 15857 16604
+ 1 8247
= 16566 16606
refl 16565
law 16608
subst 16607 475 16289 16399 16609
subst 16568 16600 16569 16605 16610
subst 16568 16569 16564 16599 16611
subst 16567 16565 16564 16612 16609
+ 3980 13
+ 3982 10879
= 16615 1
+ 1 16289
+ 112 16617
+ 5 16291
+ 127 16619
= 16620 1
+ 112 16289
+ 1 16622
+ 127 16291
+ 5 16624
= 16625 8
+ 127 25
= 16627 16197
spec 1514 5 1515
spec 16628 364 16629
refl 16623
law 16631
subst 16626 16622 16563 16630 16632
spec 11301 16289 11302
subst 16621 16623 16564 16633 16634
+ 364 13
+ 112 16636
+ 512 10879
+ 127 16638
= 16639 128
= 16638 1
+ 1 475
+ 5 794
= 16643 8
refl 16642
law 16645
subst 16644 475 16289 16399 16646
spec 5495 5 16587
subst 16641 16642 16617 16647 16648
refl 16637
law 16650
subst 16640 16636 16617 16649 16651
spec 4025 13 4026
subst 16616 16637 16618 16652 16653
subst 16616 16618 16564 16635 16654
+ 3980 8
+ 3982 18
= 16657 4024
refl 16656
law 16659
subst 16658 8 13 11097 16660
+ 1 18
= 16558 16662
refl 16555
law 16664
subst 16663 3969 3980 4115 16665
subst 16562 16656 16614 16661 16666
subst 16562 16614 16564 16655 16667
subst 16562 16564 16565 16613 16668
subst 16561 113 17 16280 16669
subst 16559 475 127 16270 16670
mp 16556 16557 16671
intro 16672
mp 16554 1378 16673
intro 16674
gen 16675
mp 116 1378 16676
intro 16677
dne 16678
mp 16549 1378 16679
intro 16680
gen 16681
mp 131 1378 16682
intro 16683
dne 16684
intro 16685
intro 16686
gen 16687
gen 16688
gen 16689
gen 16690
mp 145 16544 16691
intro 16692
= 11299 17
spec 15309 8 1378
+ 364 18
= 16696 1
= 16696 13
= 1 6938
subst 16699 8247 112 1378 8454
refl 112
law 16701
subst 12686 112 8247 16700 16702
+ 1 16211
+ 6938 5
= 1 16705
= 16705 1
+ 8644 5
= 16708 1
+ 5 1643
spec 32 127 11155
+ 17 475
= 16712 25
spec 5576 1 5577
refl 11300
law 16715
subst 16713 128 1643 16714 16716
+ 8644 1
+ 17 1511
= 16718 16719
spec 10827 127 10828
spec 16720 1 16721
subst 16709 11300 16710 16717 16722
subst 16709 16710 16704 16711 16723
= 16705 13
spec 5576 5 5577
refl 11606
law 16727
subst 16725 8247 16211 16726 16728
subst 16707 16220 16704 16724 16729
subst 16706 11606 16704 16730 16728
+ 127 13
+ 364 10879
= 16733 1
+ 5 6938
= 16735 8
refl 16606
law 16737
subst 16736 8247 16211 16726 16738
spec 5496 1 5497
spec 1513 5 16740
subst 16734 16606 16704 16739 16741
= 16696 1511
refl 11299
law 16744
subst 16743 8 13 11097 16745
subst 16697 16732 16704 16742 16746
subst 16697 16704 11606 16731 16747
subst 16698 8247 112 16703 16748
subst 16697 113 17 16280 16749
mp 16694 16695 16750
intro 16751
mp 15311 1378 16752
intro 16753
gen 16754
mp 116 1378 16755
intro 16756
dne 16757
mp 10381 1378 16758
intro 16759
gen 16760
mp 116 1378 16761
intro 16762
dne 16763
intro 16764
intro 16765
gen 16766
gen 16767
gen 16768
mp 126 16693 16769
intro 16770
= 13459 1
spec 106 0 1378
= 13461 1
subst 16774 5 1 1378 13465
mp 16772 16773 16775
intro 16776
intro 16777
gen 16778
gen 16779
mp 111 16771 16780
intro 16781
= 2064 193
spec 100 51 1378
= 1 6
subst 16785 193 216 13503 16009
subst 13489 216 193 16786 13487
mp 16783 16784 16787
intro 16788
gen 16789
mp 103 16782 16790
intro 16791
spec 95 1 1378
spec 3 1 1378
mp 3 16793 16794
intro 16795
gen 16796
mp 98 16792 16797
intro 16798
= 2194 1
spec 90 0 1378
mp 16800 16801 13493
intro 16802
gen 16803
mp 93 16799 16804
intro 16805
* 69 193
* 5 193
* 17 16808
= 16807 16809
imp 84 16810
all 16811
* 59 0
* 1 0
* 5 16814
= 16813 16815
ind 84
* 69 0
= 16818 1
* 5 0
* 17 0
= 16821 70
= 1 16820
mul0 1
law 16824
refl 16814
law 16826
subst 16823 16814 0 16825 16827
refl 16820
law 16829
subst 16822 0 16814 16828 16830
= 1 16821
mul0 5
law 16833
subst 16832 16820 0 16834 16830
subst 15019 16820 16815 16831 16835
mul0 59
law 16837
subst 16819 0 16815 16836 16838
mp 16816 16817 16839
* 348 6
= 16841 1
+ 82 69
* 348 5
+ 16844 348
= 16845 1
+ 83 69
+ 14179 348
= 16848 1
+ 59 5
* 17 16850
+ 69 17
* 112 16852
= 16853 292
* 17 6
= 1 16855
mulS 5 1
law 16857
refl 16808
law 16859
subst 16856 16808 16850 16858 16860
refl 16851
law 16862
subst 16854 16850 16808 16861 16863
= 1 16853
+ 69 1
* 112 16866
+ 14179 292
= 16867 16868
spec 11741 59 11742
spec 16869 5 16870
subst 16865 16851 16847 16871 16863
subst 16849 16851 16809 16864 16872
= 16845 13239
refl 16843
law 16875
subst 16874 82 83 1378 16876
subst 16846 16847 16809 16873 16877
mulS 69 1
law 16879
subst 16842 16843 16809 16878 16880
intro 16881
gen 16882
mp 16812 16840 16883
gen 16884
gen 16885
mp 87 16806 16886
intro 16887
* 7014 5
= 16889 1
* 1 18
* 5 7014
= 16892 1
+ 12852 64
+ 11514 11538
= 16895 1
+ 70 64
+ 148 11538
+ 148 1
= 16898 16899
spec 66 1 1378
spec 65 5 16901
refl 16897
law 16903
subst 16900 64 59 16902 16904
+ 1 11538
= 16895 16906
spec 65 17 16901
refl 16894
law 16909
subst 16907 12852 70 16908 16910
subst 16896 16897 77 16905 16911
* 5 113
+ 11514 59
= 16913 16914
spec 73 17 10975
spec 16915 5 16916
subst 16893 16894 77 16912 16917
* 7014 1
* 1 7014
= 16919 16920
spec 66 18 1378
spec 16921 1 16922
subst 16890 16891 77 16918 16923
gen 16924
gen 16925
gen 16926
mp 81 16888 16927
intro 16928
* 17 16033
* 17 193
+ 69 16931
= 16930 16932
imp 72 16933
all 16934
* 5 2194
+ 59 16820
= 16936 16937
ind 72
* 17 13459
= 16940 1
= 69 1
+ 59 0
+ 69 0
= 16944 16866
refl 16943
law 16946
subst 16945 0 16820 16835 16947
= 1 16944
add0 59
law 16950
subst 16949 16943 59 16951 16947
subst 16942 16943 16937 16948 16952
= 16940 70
refl 16936
law 16955
subst 16954 2194 1 13493 16956
subst 16941 59 16937 16953 16957
mp 16938 16939 16958
* 112 16047
= 16960 1
* 17 9
s 18
* 112 16963
= 16964 1
+ 68 17
* 112 18
+ 16967 112
= 16968 1
+ 71 17
+ 348 148
+ 16971 112
= 16972 1
+ 70 17
+ 69 16974
+ 148 112
+ 348 16976
+ 348 1
= 16977 16978
* 112 6
= 1 16980
mulS 17 1
law 16982
refl 16931
law 16984
subst 16981 16931 16974 16983 16985
refl 16975
law 16987
subst 16979 16974 16931 16986 16988
+ 16971 1
+ 348 16899
= 16990 16991
+ 11509 5
+ 16993 1
+ 11509 8
= 16994 16995
all 16996
spec 23 69 1378
spec 16997 70 16998
spec 16992 17 16999
subst 16973 16975 16932 16989 17000
= 16968 8647
refl 16966
law 17003
subst 17002 68 71 1378 17004
subst 16969 16970 16932 17001 17005
mulS 17 8
law 17007
subst 16965 16966 16932 17006 17008
= 16960 292
addS 5 1
law 17011
refl 16930
law 17013
subst 17010 16033 9 17012 17014
subst 16961 16962 16932 17009 17015
intro 17016
gen 17017
mp 16935 16959 17018
gen 17019
gen 17020
mp 75 16929 17021
intro 17022
= 16808 15519
imp 65 17024
all 17025
= 16814 48
ind 65
= 16820 1
* 0 5
= 1 17030
spec 49 1 1378
refl 48
law 17033
subst 17031 48 0 17032 17034
subst 17029 0 48 17035 16825
mp 17027 17028 17036
= 16855 1
= 16852 1
+ 64 5
* 6 17
= 1 17041
spec 62 1 1378
spec 61 5 17043
refl 15519
law 17045
subst 17042 15519 17040 17044 17046
= 16852 42
refl 16850
law 17049
subst 17048 59 64 1378 17050
subst 17039 17040 15519 17047 17051
subst 17038 16850 15519 17052 16858
intro 17053
gen 17054
mp 17026 17037 17055
gen 17056
mp 67 17023 17057
intro 17058
* 6 193
+ 16808 193
= 17060 17061
imp 61 17062
all 17063
+ 16814 0
= 15641 17065
ind 61
= 15645 1
+ 16820 0
= 1 17069
add0 16814
law 17071
refl 17065
law 17073
subst 17070 17065 16814 17072 17074
subst 15019 16814 17065 17075 16828
subst 17068 0 17065 17076 15649
mp 17066 17067 17077
* 168 6
= 17079 1
+ 13713 168
= 17081 1
+ 60 6
+ 69 5
+ 17084 168
= 17085 1
+ 60 5
s 17087
+ 17084 17
s 17089
= 17090 1
+ 16850 1
s 17092
+ 16852 5
s 17094
= 17095 1
+ 16850 193
+ 16852 6
= 17098 16035
refl 17097
law 17100
subst 17099 16850 16808 16861 17101
= 1 17098
addS 16850 1
law 17104
subst 17103 17097 17093 17105 17101
subst 17096 17097 17061 17102 17106
= 17090 193
+ 17084 1
+ 16866 5
= 17109 17110
+ 445 1
+ 16978 5
= 17112 17113
all 17114
spec 29 59 1378
spec 17115 1 17116
spec 17111 5 17117
refl 17088
law 17119
subst 17108 17087 17092 17118 17120
subst 17091 17093 17061 17107 17121
addS 60 5
law 17123
subst 17086 17088 17061 17122 17124
= 17081 16039
subst 17126 58 60 1378 15770
subst 17082 17083 17061 17125 17127
mulS 6 1
law 17129
subst 17080 15768 17061 17128 17130
intro 17131
gen 17132
mp 17064 17078 17133
gen 17134
mp 63 17059 17135
intro 17136
* 51 193
= 17138 193
imp 56 17139
all 17140
* 51 0
= 17142 0
ind 56
mul0 51
law 17145
mp 17143 17144 17146
* 51 6
= 17148 1
+ 55 51
+ 1593 51
= 17151 1
+ 55 0
s 17153
+ 1593 0
s 17155
= 17156 1
s 55
s 1593
= 17159 193
refl 17158
law 17161
subst 17160 55 1 1378 17162
= 17156 193
add0 55
law 17165
refl 17154
law 17167
subst 17164 17153 55 17166 17168
subst 17157 17158 193 17163 17169
addS 55 0
law 17171
subst 17152 17154 193 17170 17172
mulS 51 1
law 17174
subst 17149 17150 193 17173 17175
intro 17176
gen 17177
mp 17141 17147 17178
mp 57 17137 17179
intro 17180
= 10921 1
+ 16814 1
+ 16820 5
= 17184 1
= 17184 13
refl 17183
law 17187
subst 17186 16814 0 16825 17188
subst 17185 2 1 16794 17189
mulS 1 0
law 17191
subst 17182 17183 1 17190 17192
gen 17193
mp 54 17181 17194
intro 17195
* 0 193
= 17197 0
imp 49 17198
all 17199
* 0 0
= 17201 0
ind 49
mul0 0
law 17204
mp 17202 17203 17205
* 0 6
= 17207 1
+ 48 0
+ 17030 0
= 17210 1
add0 48
law 17212
subst 17211 48 0 1378 17213
mulS 0 1
law 17215
subst 17208 17209 0 17214 17216
intro 17217
gen 17218
mp 17200 17206 17219
mp 50 17196 17220
intro 17221
= 113 25
imp 17223 9665
= 128 8
imp 17225 1335
all 17226
spec 40 17 1378
spec 17227 5 17228
spec 17224 1 17229
= 135 1
= 16093 1
spec 14 5 13486
subst 17232 13 8 17233 1378
subst 17231 42 8 17234 16129
mp 36 17230 17235
intro 17236
gen 17237
gen 17238
gen 17239
mp 47 17222 17240
intro 17241
+ 17 193
= 17243 16033
imp 17244 37
imp 38 17245
all 17246
= 13459 2194
imp 17248 104
ind 38
subst 16774 2194 1 13493 1378
subst 7702 13459 1 17251 16052
intro 17252
mp 17249 17250 17253
= 16089 9
inj 25 8
law 17256
+ 112 6
= 17258 1
subst 17259 16033 9 17012 1378
= 1 17258
addS 17 1
law 17262
refl 17243
law 17264
subst 17261 17243 16089 17263 17265
subst 16091 17243 9 17260 17266
mp 17255 17257 17267
mp 36 1378 17268
intro 17269
intro 17270
gen 17271
mp 17247 17254 17272
gen 17273
gen 17274
mp 41 17242 17275
intro 17276
+ 112 18
= 17278 1
+ 7014 5
= 17280 1
+ 10879 1
+ 17 112
+ 17283 1
= 17284 11584
spec 10827 17 10828
spec 17285 1 17286
= 17280 13
spec 8648 5 8649
refl 19
law 17290
subst 17288 18 10879 17289 17291
subst 17281 17282 31 17287 17292
= 1 17280
+ 7014 1
= 17295 11583
spec 11608 5 11609
spec 17296 1 17297
subst 17294 19 20 17298 17291
subst 17279 19 31 17293 17299
gen 17300
gen 17301
gen 17302
mp 35 17277 17303
intro 17304
+ 17 13
+ 135 17
= 1 17307
spec 11608 1 11609
spec 10826 5 17309
refl 26
law 17311
subst 17308 26 17306 17310 17312
= 17278 113
refl 20
law 17315
subst 17314 8 13 11097 17316
subst 17279 17306 26 17313 17317
subst 17281 20 26 17318 17298
gen 17319
gen 17320
gen 17321
mp 30 17305 17322
intro 17323
+ 18 193
+ 17 16033
= 17325 17326
imp 21 17327
all 17328
+ 8 0
+ 5 2194
= 17330 17331
ind 21
+ 18 0
= 17334 1
= 18 25
= 1 13459
refl 2194
law 17338
subst 17337 2194 1 13493 17339
refl 8
law 17341
subst 17336 1 2194 17340 17342
add0 8
law 17344
subst 17335 8 17331 17343 17345
mp 17332 17333 17346
+ 7014 6
= 17348 1
s 19
s 17280
= 17351 1
s 20
s 17278
= 17354 1
+ 17 9
+ 112 16963
= 17357 113
= 1 16047
subst 17359 16033 9 17012 16063
refl 17356
law 17361
subst 17358 9 16033 17360 17362
= 1 17357
addS 17 8
law 17365
subst 17364 17356 17353 17366 17362
subst 17355 17356 17326 17363 17367
= 17351 193
refl 17350
law 17370
subst 17369 19 20 1378 17371
subst 17352 17353 17326 17368 17372
addS 18 1
law 17374
subst 17349 17350 17326 17373 17375
intro 17376
gen 17377
mp 17329 17347 17378
gen 17379
gen 17380
mp 24 17324 17381
intro 17382
= 16033 13429
imp 14 17384
all 17385
= 2194 2
ind 14
+ 0 5
= 1 17389
refl 2
law 17391
subst 17390 2 1 16794 17392
subst 16772 1 2 17393 13493
mp 17387 17388 17394
= 16963 1
s 13
= 1 13432
spec 11 1 1378
spec 10 5 17399
subst 17398 13429 17397 17400 13505
= 16963 193
refl 9
law 17403
subst 17402 8 13 1378 17404
subst 17396 17397 13429 17401 17405
subst 16048 9 13429 17406 17012
intro 17407
gen 17408
mp 17386 17395 17409
gen 17410
mp 16 17383 17411
intro 17412
+ 6 193
s 16033
= 17414 17415
imp 10 17416
all 17417
+ 193 0
= 17419 13490
ind 10
+ 6 0
= 17422 1
subst 15984 1 2194 17340 16009
add0 193
law 17425
subst 17423 193 13490 17424 17426
mp 17420 17421 17427
+ 168 6
= 17429 1
s 7
s 13435
= 17432 1
s 9
s 16963
= 17435 193
refl 17434
law 17437
subst 17436 9 16033 17360 17438
= 17432 193
refl 17431
law 17441
subst 17440 7 9 1378 17442
subst 17433 17434 17415 17439 17443
addS 6 1
law 17445
subst 17430 17431 17415 17444 17446
intro 17447
gen 17448
mp 17418 17428 17449
gen 17450
mp 12 17413 17451
intro 17452
+ 0 193
= 17454 193
imp 3 17455
all 17456
+ 0 0
= 17458 0
ind 3
add0 0
law 17461
mp 17459 17460 17462
+ 0 6
= 17464 1
s 2
s 17389
= 17467 193
refl 17466
law 17469
subst 17468 2 1 1378 17470
addS 0 1
law 17472
subst 17465 17466 193 17471 17473
intro 17474
gen 17475
mp 17457 17463 17476
mp 4 17453 17477"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 7
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 7 result6
    (link Peanis.Theory.pa target part6.rest 1 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False))))) → (((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n4) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n1))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n3))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False))))) → (((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n4) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n3))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n1))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False))))) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n7))) + n3)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n4) + n10)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n4) + n10)) * n3))) + n11)) → False)) → False) → False)) → False))))) → (((∀ n10 : Nat, ((((Nat.succ n6) + n10) = n5) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ 0))) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ (Nat.succ 0)))) * n1))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6))) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6))) * n3))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ 0))) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ 0))) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ (Nat.succ 0)))) * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n4) + n10)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n4) + n10)) * n3))) + n11)) → False)) → False) → False)) → False))))) → (((∀ n10 : Nat, ((((Nat.succ n6) + n10) = n5) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6))) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6))) * n3))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ 0))) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ 0))) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ (Nat.succ 0)))) * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ 0))) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ (Nat.succ 0)))) * n1))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n1))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n1))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 = n6) → ((((n4 = n7) → ((n5 = n8) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))))))) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n4)) → ((((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n1))) + n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n1))) + n7)))) ∧ ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n1))) + n8)))))) → (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n3))) + n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n3))) + n7)))) ∧ ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n3))) + n8)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))))))) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n4)) → ((((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n3))) + n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n3))) + n7)))) ∧ ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n3))) + n8)))))) → (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)) * n1))) + n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ 0))) * n1))) + n7)))) ∧ ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n5) + (Nat.succ (Nat.succ 0)))) * n1))) + n8)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n7))) + n3)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n7))) + n4)))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n7))) + n5))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n4) + n10)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n4) + n10)) * n3))) + n11)))))))) → ((∃ n10 : Nat, (((Nat.succ n6) + n10) = n5)) → ((((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) * n1))) + n7)))) ∧ (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ 0))) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ 0))) * n1))) + n8)))) ∧ ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ (Nat.succ 0)))) * n1))) + n9)))))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6))) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6))) * n3))) + n7)))) ∧ (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ 0))) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ 0))) * n3))) + n8)))) ∧ ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ (Nat.succ 0)))) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ (Nat.succ 0)))) * n3))) + n9))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n4) + n10)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n4) + n10)) * n3))) + n11)))))))) → ((∃ n10 : Nat, (((Nat.succ n6) + n10) = n5)) → ((((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6))) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6))) * n3))) + n7)))) ∧ (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ 0))) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ 0))) * n3))) + n8)))) ∧ ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ (Nat.succ 0)))) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * (n4 + n6)) + (Nat.succ (Nat.succ 0)))) * n3))) + n9)))))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)) * n1))) + n7)))) ∧ (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ 0))) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ 0))) * n1))) + n8)))) ∧ ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) + (Nat.succ (Nat.succ 0)))) * n1))) + n9))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n1))) + n3)))) ∧ (((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n1))) + n4)))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n1))) + n5)))))) → ((((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) * n1))) + n6)))) ∧ (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ 0))) * n1))) + n7)))) ∧ ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + (Nat.succ (Nat.succ 0)))) * n1))) + n8)))))) → ((n3 = n6) ∧ ((n4 = n7) ∧ (n5 = n8))))))))))))))))))) :=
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
