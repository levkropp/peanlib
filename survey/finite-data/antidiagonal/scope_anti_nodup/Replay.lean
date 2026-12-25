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
= 13 5
imp 14 7
all 15
imp 16 7
+ 0 2
= 18 4
imp 19 7
all 20
imp 21 7
v n1
+ 11 23
= 24 0
imp 22 25
+ 4 2
= 27 0
imp 28 7
all 29
imp 30 7
z
= 23 32
imp 31 33
imp 34 7
imp 26 35
imp 36 7
+ 11 2
= 38 4
imp 39 7
all 40
imp 41 7
v n2
+ 43 2
= 44 0
imp 42 45
= 27 11
imp 47 7
all 48
imp 49 7
= 2 32
imp 50 51
imp 52 7
imp 46 53
imp 54 7
* 24 24
+ 56 11
* 44 44
+ 58 43
= 57 59
= 11 43
imp 60 61
imp 55 62
imp 37 63
imp 17 64
imp 10 65
all 66
all 67
all 68
all 69
all 70"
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
= 25 18
imp 99 89
all 100
imp 101 89
all 102
all 103
= 5 1
= 25 5
imp 106 89
all 107
imp 108 89
imp 105 109
all 110
all 111
v n3
+ 113 1
= 114 17
imp 115 89
all 116
imp 117 89
= 114 5
imp 119 89
all 120
imp 121 89
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 1
= 129 113
imp 130 89
all 131
imp 132 89
+ 128 17
+ 134 1
+ 113 5
= 135 136
imp 137 89
all 138
imp 139 89
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 17
+ 147 1
* 113 5
= 148 149
imp 150 89
all 151
imp 152 89
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 89
all 163
imp 164 89
imp 109 165
all 166
all 167
= 7 5
imp 169 89
all 170
imp 171 89
imp 172 89
all 173
= 161 5
imp 175 89
all 176
imp 177 89
imp 105 89
imp 178 179
all 180
all 181
= 1 0
imp 183 89
s 1
= 5 185
imp 186 89
all 187
imp 188 89
imp 184 189
all 190
imp 109 89
= 8 17
imp 193 89
all 194
imp 195 89
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
+ 128 113
s 204
+ 205 1
= 206 18
imp 207 89
all 208
imp 209 89
* 204 204
+ 211 128
s 212
+ 213 1
* 18 18
+ 215 17
= 214 216
imp 217 89
all 218
imp 219 89
imp 210 220
all 221
all 222
all 223
all 224
+ 113 17
* 226 226
+ 227 113
* 8 8
+ 229 5
= 228 230
= 226 8
imp 231 232
all 233
all 234
all 235
all 236
= 113 5
= 17 1
imp 239 89
imp 238 240
imp 241 89
imp 231 242
all 243
all 244
all 245
all 246
= 113 17
imp 248 179
* 136 136
+ 250 113
* 25 25
+ 252 17
= 251 253
* 134 134
+ 255 128
* 114 114
+ 257 113
= 256 258
= 128 113
imp 260 240
imp 261 89
imp 259 262
v n5
+ 264 113
* 265 265
+ 266 264
= 267 230
= 264 5
= 113 1
imp 270 89
imp 269 271
imp 272 89
imp 268 273
all 274
v n6
+ 276 17
* 277 277
+ 278 276
= 279 230
= 276 5
imp 281 240
imp 282 89
imp 280 283
all 284
all 285
hyp
spec 246 113 287
spec 286 5 288
spec 275 17 289
spec 263 1 290
mp 254 291 287
mp 248 287 287
intro 293
intro 294
mp 249 292 295
intro 296
dne 297
intro 298
intro 299
intro 300
intro 301
intro 302
gen 303
gen 304
gen 305
gen 306
gen 307
intro 308
mp 238 287 287
= 226 114
+ 1 113
= 312 13
imp 313 238
+ 1 128
= 315 13
= 128 5
imp 316 317
all 318
spec 46 17 287
spec 319 1 320
spec 314 113 321
= 204 1
+ 128 5
= 13 324
= 1 17
= 1 128
refl 113
law 328
subst 327 113 5 287 329
refl 5
law 331
subst 326 5 113 330 332
refl 114
law 334
subst 325 113 5 333 335
subst 323 8 114 336 287
mp 311 322 337
mp 239 310 338
intro 339
intro 340
+ 227 5
= 228 342
= 315 42
= 128 17
imp 344 345
+ 1 264
= 347 13
imp 348 269
all 349
spec 46 113 287
spec 350 5 351
spec 346 227 352
= 212 1
* 1 1
+ 355 17
+ 211 17
= 356 357
= 1 18
= 1 204
refl 226
law 361
subst 360 226 8 287 362
refl 8
law 364
subst 359 8 226 363 365
refl 342
law 367
subst 358 226 8 366 368
subst 354 230 342 369 287
mp 343 353 370
mp 238 341 371
intro 372
= 212 253
= 204 25
imp 374 375
+ 264 128
* 377 377
+ 378 264
= 379 230
= 377 8
imp 380 381
all 382
= 277 8
imp 280 384
all 385
all 386
spec 236 113 287
spec 387 17 388
spec 383 5 389
spec 376 1 390
mp 231 391 287
mp 232 373 392
intro 393
gen 394
gen 395
gen 396
gen 397
mp 247 309 398
intro 399
+ 204 1
= 401 18
imp 402 89
all 403
imp 404 89
imp 405 89
= 230 228
s 216
+ 408 1
= 409 212
imp 410 89
all 411
imp 412 89
s 228
+ 414 1
= 415 5
imp 416 89
all 417
imp 418 89
= 216 1
imp 420 89
imp 419 421
spec 181 230 287
spec 422 228 423
s 18
+ 425 1
= 426 204
imp 427 89
all 428
imp 429 89
s 226
+ 431 1
+ 264 5
= 432 433
imp 434 89
all 435
imp 436 89
* 433 433
+ 438 264
= 415 439
imp 440 89
all 441
imp 442 89
imp 437 443
s 265
+ 445 1
= 446 18
imp 447 89
all 448
imp 449 89
s 267
+ 451 1
= 452 216
imp 453 89
all 454
imp 455 89
imp 450 456
all 457
all 458
spec 224 5 287
spec 459 1 460
spec 222 113 461
spec 444 17 462
= 8 226
imp 464 89
= 19 204
imp 466 89
all 467
imp 468 89
+ 226 1
= 470 5
imp 471 89
all 472
imp 473 89
= 18 1
imp 475 89
= 432 5
imp 477 89
all 478
imp 479 89
imp 476 480
imp 474 481
spec 202 8 287
spec 482 226 483
+ 377 1
= 485 5
imp 486 89
all 487
imp 488 89
imp 489 89
= 8 377
imp 491 89
all 492
imp 493 89
imp 490 494
spec 198 226 287
spec 495 8 496
mp 406 497 287
mp 469 484 498
subst 359 8 226 287 365
mp 232 287 500
intro 501
mp 465 499 502
mp 430 463 503
mp 413 424 504
= 1 212
refl 228
law 507
subst 506 228 230 287 508
mp 407 505 509
mp 89 287 510
intro 511
s 379
+ 513 1
= 514 5
imp 515 89
all 516
imp 517 89
imp 354 89
imp 518 519
spec 181 228 287
spec 520 230 521
s 377
+ 523 1
= 524 136
imp 525 89
all 526
imp 527 89
= 514 251
imp 529 89
all 530
imp 531 89
imp 528 532
+ 276 264
s 534
+ 535 1
= 536 18
imp 537 89
all 538
imp 539 89
* 534 534
+ 541 276
s 542
+ 543 1
= 544 216
imp 545 89
all 546
imp 547 89
imp 540 548
all 549
v n7
+ 551 113
s 552
+ 553 1
= 554 18
imp 555 89
all 556
imp 557 89
* 552 552
+ 559 551
s 560
+ 561 1
= 562 216
imp 563 89
all 564
imp 565 89
imp 558 566
all 567
all 568
spec 224 113 287
spec 569 17 570
spec 550 5 571
spec 533 1 572
imp 232 89
imp 323 89
= 524 5
imp 576 89
all 577
imp 578 89
imp 575 579
imp 489 580
spec 202 226 287
spec 581 8 582
mp 405 583 287
mp 574 584 287
mp 210 573 585
mp 220 522 586
mp 231 587 287
mp 89 287 588
intro 589
mp 406 512 590
intro 591
dne 592
intro 593
dne 594
intro 595
gen 596
gen 597
gen 598
gen 599
mp 237 400 600
intro 601
+ 211 204
s 603
+ 604 1
= 605 216
imp 606 89
all 607
imp 608 89
= 214 604
imp 610 89
all 611
imp 612 89
+ 378 377
s 614
= 514 615
imp 616 89
all 617
imp 618 89
+ 615 1
= 620 5
imp 621 89
all 622
imp 623 89
imp 624 518
imp 619 625
= 544 17
imp 627 89
all 628
imp 629 89
= 544 5
imp 631 89
all 632
imp 633 89
imp 109 634
imp 630 635
all 636
+ 227 226
s 638
spec 126 414 287
spec 637 639 640
spec 626 230 641
+ 212 1
= 643 603
imp 644 89
all 645
imp 646 89
+ 379 1
= 648 5
imp 649 89
all 650
imp 651 89
= 514 6
imp 653 89
all 654
imp 655 89
imp 652 656
spec 167 228 287
spec 657 638 658
= 129 204
imp 660 89
all 661
imp 662 89
+ 211 1
= 664 211
imp 665 89
all 666
imp 667 89
+ 378 1
= 669 378
imp 670 89
all 671
imp 672 89
+ 264 1
= 674 5
imp 675 89
all 676
imp 677 89
+ 378 5
= 648 679
imp 680 89
all 681
imp 682 89
imp 678 683
imp 673 684
+ 541 1
= 686 541
imp 687 89
all 688
imp 689 89
+ 541 17
+ 691 1
+ 541 5
= 692 693
imp 694 89
all 695
imp 696 89
imp 109 697
imp 690 698
all 699
+ 551 276
* 701 701
+ 702 1
= 703 113
imp 704 89
all 705
imp 706 89
+ 702 17
+ 708 1
= 709 136
imp 710 89
all 711
imp 712 89
imp 109 713
imp 707 714
all 715
all 716
spec 145 227 287
spec 717 227 718
spec 700 113 719
spec 685 226 720
spec 92 227 287
mp 668 721 722
= 674 433
imp 724 89
all 725
imp 726 89
spec 103 113 287
spec 727 17 728
mp 663 723 729
mp 647 659 730
mp 613 642 731
* 205 205
+ 733 1
= 734 216
imp 735 89
all 736
imp 737 89
= 605 733
imp 739 89
all 740
imp 741 89
* 523 523
= 620 743
imp 744 89
all 745
imp 746 89
+ 743 1
= 748 5
imp 749 89
all 750
imp 751 89
imp 752 624
imp 747 753
+ 541 534
s 755
+ 756 1
= 757 17
imp 758 89
all 759
imp 760 89
= 757 5
imp 762 89
all 763
imp 764 89
imp 109 765
imp 761 766
all 767
* 431 431
spec 126 639 287
spec 768 769 770
spec 754 230 771
+ 639 226
= 773 769
spec 740 226 287
+ 604 204
= 776 1
* 17 17
* 17 113
* 113 113
+ 113 780
+ 113 781
+ 779 782
+ 779 783
+ 778 784
+ 17 785
+ 17 786
+ 51 787
= 1 733
= 733 1
+ 17 113
+ 51 791
* 792 792
+ 113 128
+ 51 794
* 795 795
= 796 1
+ 779 781
+ 779 798
+ 778 799
+ 17 800
+ 792 801
* 113 128
* 128 128
+ 128 804
+ 803 805
+ 803 806
+ 780 807
+ 113 808
+ 795 809
= 810 1
+ 791 801
+ 51 812
+ 794 809
+ 51 814
+ 51 1
= 815 816
= 814 1
+ 113 801
+ 17 819
+ 128 809
+ 113 821
= 822 114
= 821 1
+ 113 800
+ 17 825
+ 128 808
+ 113 827
= 828 114
= 827 1
+ 113 799
+ 778 831
+ 128 807
+ 780 833
+ 780 1
= 834 835
= 833 1
+ 113 798
+ 779 838
+ 128 806
+ 803 840
+ 803 1
= 841 842
+ 128 842
+ 803 129
= 844 845
+ 264 8
+ 5 674
= 847 848
all 849
spec 34 113 287
spec 850 779 851
spec 846 781 852
refl 839
law 854
subst 843 838 783 853 855
spec 846 798 852
subst 837 839 784 856 857
refl 832
law 859
subst 836 831 784 858 860
+ 128 835
+ 780 129
= 862 863
spec 850 778 851
spec 864 799 865
subst 830 832 785 861 866
refl 826
law 868
subst 829 825 785 867 869
+ 128 114
+ 113 129
= 871 872
spec 850 17 851
spec 873 800 874
subst 824 826 786 870 875
refl 820
law 877
subst 823 819 786 876 878
+ 794 1
= 880 872
+ 324 1
+ 128 8
= 882 883
all 884
spec 23 17 287
spec 885 113 886
spec 881 801 887
subst 818 820 787 879 888
refl 813
law 890
subst 817 812 787 889 891
+ 795 1
+ 51 880
= 893 894
+ 51 5
+ 896 1
+ 51 8
= 897 898
all 899
spec 23 51 287
spec 900 791 901
spec 895 801 902
subst 811 813 788 892 903
* 51 792
* 791 792
+ 905 906
* 51 795
* 794 795
+ 908 909
= 910 1
+ 792 906
+ 795 909
= 913 893
= 909 1
+ 778 779
+ 17 916
+ 917 798
+ 780 803
+ 113 919
+ 920 806
= 921 1
+ 916 798
+ 17 923
+ 919 806
+ 113 925
= 926 114
+ 919 1
+ 780 842
= 928 929
+ 804 5
+ 931 1
+ 804 8
= 932 933
all 934
spec 23 778 287
spec 935 779 936
spec 930 798 937
refl 924
law 939
subst 927 923 800 938 940
+ 920 1
+ 113 928
= 942 943
spec 885 916 886
spec 944 798 945
subst 922 924 801 941 946
* 17 792
* 113 792
+ 948 949
* 113 795
* 128 795
+ 951 952
= 953 1
+ 917 949
+ 920 952
= 956 942
= 952 1
+ 779 780
+ 113 959
spec 846 780 852
* 113 51
* 113 791
+ 962 963
* 128 51
* 128 794
+ 965 966
= 967 1
+ 113 963
+ 128 966
= 970 129
= 966 1
* 113 17
+ 973 780
* 128 113
+ 975 804
+ 1 804
= 976 977
* 128 1
* 1 128
= 979 980
spec 66 113 287
spec 981 17 982
refl 974
law 984
subst 978 973 779 983 985
* 128 114
+ 975 979
= 987 988
* 264 8
* 264 5
* 264 1
+ 991 992
= 990 993
all 994
spec 74 113 287
spec 995 17 996
spec 989 113 997
subst 972 974 959 986 998
refl 969
law 1000
subst 971 963 959 999 1001
+ 1 966
= 967 1003
spec 53 113 287
refl 964
law 1006
subst 1004 962 113 1005 1007
subst 968 969 960 1002 1008
* 128 816
+ 965 979
= 1010 1011
spec 995 51 996
spec 1012 791 1013
subst 958 964 960 1009 1014
subst 958 960 798 961 1015
refl 955
law 1017
subst 957 949 798 1016 1018
+ 1 952
= 953 1020
= 951 1
* 17 51
* 17 791
+ 1023 1024
* 113 794
+ 962 1026
= 1027 1
+ 17 1024
+ 113 1026
= 1030 114
* 113 114
* 113 1
+ 780 1033
= 1032 1034
* 128 8
* 128 5
+ 1037 979
= 1036 1038
all 1039
spec 74 17 287
spec 1040 17 1041
spec 1035 113 1042
refl 1029
law 1044
subst 1031 1024 916 1043 1045
+ 1 1026
= 1027 1047
spec 53 17 287
refl 1025
law 1050
subst 1048 1023 17 1049 1051
subst 1028 1029 917 1046 1052
* 113 816
+ 962 1033
= 1054 1055
spec 1040 51 1041
spec 1056 791 1057
subst 1022 1025 917 1053 1058
refl 950
law 1060
subst 1021 948 917 1059 1061
subst 954 955 918 1019 1062
* 794 1
+ 1033 979
= 1064 1065
* 324 1
+ 979 59
= 1067 1068
all 1069
spec 80 17 287
spec 1070 113 1071
spec 1066 792 1072
subst 915 950 918 1063 1073
subst 915 918 801 947 1074
refl 912
law 1076
subst 914 906 801 1075 1077
+ 1 909
= 910 1079
= 908 1
* 51 51
* 51 791
+ 1082 1083
* 51 794
+ 1082 1085
= 1086 1
+ 51 1083
+ 51 1085
= 1089 816
= 1085 1
* 51 17
* 51 113
+ 1092 1093
* 51 128
+ 1093 1095
= 1096 1
+ 17 1093
+ 113 1095
= 1099 114
spec 56 113 287
refl 1098
law 1102
subst 1100 1093 113 1101 1103
+ 1 1095
= 1096 1105
spec 56 17 287
refl 1094
law 1108
subst 1106 1092 17 1107 1109
subst 1097 1098 791 1104 1110
* 51 114
+ 1093 55
= 1112 1113
* 51 8
* 51 5
+ 1116 55
= 1115 1117
all 1118
spec 74 51 287
spec 1119 17 1120
spec 1114 113 1121
subst 1091 1094 791 1111 1122
refl 1088
law 1124
subst 1090 1083 791 1123 1125
+ 1 1085
= 1086 1127
spec 56 51 287
refl 1084
law 1130
subst 1128 1082 51 1129 1131
subst 1087 1088 792 1126 1132
* 51 816
+ 1082 55
= 1134 1135
spec 1119 51 1120
spec 1136 791 1137
subst 1081 1084 792 1133 1138
refl 907
law 1140
subst 1080 905 792 1139 1141
subst 911 912 802 1078 1142
* 795 1
+ 55 1064
= 1144 1145
* 896 1
+ 55 59
= 1147 1148
all 1149
spec 80 51 287
spec 1150 791 1151
spec 1146 792 1152
subst 797 907 802 1143 1153
subst 797 802 788 904 1154
* 792 431
* 795 205
= 1157 1144
= 205 1
+ 791 51
+ 794 51
= 1161 1
+ 51 113
+ 17 1163
+ 113 816
+ 51 114
= 1165 1166
+ 5 129
= 883 1168
all 1169
spec 34 17 287
spec 1170 51 1171
spec 1167 113 1172
+ 113 51
+ 17 1174
+ 128 51
+ 113 1176
= 1177 114
= 129 315
spec 15 113 287
spec 1179 51 1180
refl 1175
law 1182
subst 1178 1174 1163 1181 1183
spec 881 51 887
subst 1162 1175 1164 1184 1185
subst 1162 1164 792 1173 1186
s 791
= 1 1161
+ 791 0
s 1190
+ 794 0
s 1192
= 1193 185
add0 791
law 1195
refl 1191
law 1197
subst 1194 1190 791 1196 1198
addS 791 0
law 1200
subst 1162 1191 1188 1199 1201
refl 1160
law 1203
subst 1189 1160 1188 1202 1204
= 205 185
spec 1179 17 1180
refl 431
law 1208
subst 1206 226 791 1207 1209
subst 1159 1188 1160 1205 1210
subst 1159 1160 792 1187 1211
refl 1156
law 1213
subst 1158 431 792 1212 1214
* 1 205
= 733 1216
refl 769
law 1218
subst 1217 431 792 1212 1219
subst 790 1156 793 1215 1220
subst 790 793 788 1155 1221
subst 789 769 788 1222 1219
+ 51 801
+ 1224 791
+ 51 809
+ 1226 794
= 1227 1
+ 801 791
+ 51 1229
+ 809 794
+ 51 1231
= 1232 816
= 1231 1
+ 800 791
+ 17 1235
+ 808 794
+ 113 1237
= 1238 114
= 1237 1
+ 17 784
+ 778 1241
+ 780 114
+ 113 835
= 1243 1244
+ 804 1
+ 5 1246
= 933 1247
all 1248
spec 34 778 287
spec 1249 17 1250
spec 1245 784 1251
+ 799 791
+ 778 1253
+ 807 794
+ 780 1255
= 1256 835
= 1255 1
+ 17 783
+ 779 1259
+ 803 114
+ 113 842
= 1261 1262
* 128 264
+ 1264 8
+ 1264 1
+ 5 1266
= 1265 1267
all 1268
spec 34 779 287
spec 1269 17 1270
spec 1263 783 1271
+ 798 791
+ 779 1273
+ 806 794
+ 803 1275
= 1276 842
= 1275 1
+ 17 782
+ 779 1279
spec 1263 782 1271
+ 781 791
+ 779 1282
+ 805 794
+ 803 1284
= 1285 842
= 1284 1
+ 17 781
+ 113 1288
spec 873 781 874
+ 780 791
+ 113 1291
+ 804 794
+ 128 1293
= 1294 129
= 1293 1
+ 780 113
+ 17 1297
+ 804 128
+ 113 1299
= 1300 114
= 1246 977
spec 15 780 287
spec 1302 113 1303
refl 1298
law 1305
subst 1301 1297 781 1304 1306
+ 804 114
+ 113 1246
= 1308 1309
* 264 264
+ 1311 8
+ 1311 1
+ 5 1313
= 1312 1314
all 1315
spec 34 780 287
spec 1316 17 1317
spec 1310 113 1318
subst 1296 1298 1288 1307 1319
refl 1292
law 1321
subst 1295 1291 1288 1320 1322
+ 805 1
+ 128 1246
= 1324 1325
+ 433 1
= 1327 847
all 1328
spec 23 113 287
spec 1329 780 1330
spec 1326 791 1331
subst 1287 1292 1289 1323 1332
subst 1287 1289 1279 1290 1333
refl 1283
law 1335
subst 1286 1282 1279 1334 1336
+ 806 1
+ 803 1324
= 1338 1339
+ 1264 5
+ 1341 1
= 1342 1265
all 1343
spec 23 779 287
spec 1344 781 1345
spec 1340 791 1346
subst 1278 1283 1280 1337 1347
subst 1278 1280 1259 1281 1348
refl 1274
law 1350
subst 1277 1273 1259 1349 1351
+ 807 1
+ 803 1338
= 1353 1354
spec 1344 798 1345
spec 1355 791 1356
subst 1258 1274 1260 1352 1357
subst 1258 1260 1241 1272 1358
refl 1254
law 1360
subst 1257 1253 1241 1359 1361
+ 808 1
+ 780 1353
= 1363 1364
spec 935 799 936
spec 1365 791 1366
subst 1240 1254 1242 1362 1367
subst 1240 1242 786 1252 1368
refl 1236
law 1370
subst 1239 1235 786 1369 1371
+ 809 1
+ 113 1363
= 1373 1374
spec 885 800 886
spec 1375 791 1376
subst 1234 1236 787 1372 1377
refl 1230
law 1379
subst 1233 1229 787 1378 1380
+ 1226 1
+ 51 1373
= 1382 1383
spec 900 801 901
spec 1384 791 1385
subst 1228 1230 788 1381 1386
+ 1224 226
+ 1226 204
= 1389 1382
refl 1388
law 1391
subst 1390 226 791 1207 1392
+ 1 204
= 776 1394
= 604 1
+ 801 51
+ 809 51
= 1398 1
+ 51 800
+ 17 1400
spec 1167 800 1172
+ 800 51
+ 17 1403
+ 808 51
+ 113 1405
= 1406 114
= 1405 1
+ 51 799
+ 778 1409
+ 780 816
+ 51 835
= 1411 1412
spec 1249 51 1250
spec 1413 799 1414
+ 799 51
+ 778 1416
+ 807 51
+ 780 1418
= 1419 835
= 1418 1
+ 51 798
+ 779 1422
+ 803 816
+ 51 842
= 1424 1425
spec 1269 51 1270
spec 1426 798 1427
+ 798 51
+ 779 1429
+ 806 51
+ 803 1431
= 1432 842
= 1431 1
+ 51 781
+ 779 1435
spec 1426 781 1427
+ 781 51
+ 779 1438
+ 805 51
+ 803 1440
= 1441 842
= 1440 1
+ 51 780
+ 113 1444
+ 128 816
+ 51 129
= 1446 1447
spec 850 51 851
spec 1448 780 1449
+ 780 51
+ 113 1451
+ 804 51
+ 128 1453
= 1454 129
spec 1302 51 1303
refl 1452
law 1457
subst 1455 1451 1444 1456 1458
spec 1326 51 1331
subst 1443 1452 1445 1459 1460
subst 1443 1445 1435 1450 1461
refl 1439
law 1463
subst 1442 1438 1435 1462 1464
spec 1340 51 1346
subst 1434 1439 1436 1465 1466
subst 1434 1436 1422 1437 1467
refl 1430
law 1469
subst 1433 1429 1422 1468 1470
spec 1355 51 1356
subst 1421 1430 1423 1471 1472
subst 1421 1423 1409 1428 1473
refl 1417
law 1475
subst 1420 1416 1409 1474 1476
spec 1365 51 1366
subst 1408 1417 1410 1477 1478
subst 1408 1410 1400 1415 1479
refl 1404
law 1481
subst 1407 1403 1400 1480 1482
spec 1375 51 1376
subst 1399 1404 1401 1483 1484
subst 1399 1401 1224 1402 1485
s 801
= 1 1398
+ 801 0
s 1489
+ 809 0
s 1491
= 1492 185
add0 801
law 1494
refl 1490
law 1496
subst 1493 1489 801 1495 1497
addS 801 0
law 1499
subst 1399 1490 1487 1498 1500
refl 1397
law 1502
subst 1488 1397 1487 1501 1503
= 604 185
= 603 1
+ 779 959
+ 778 1507
+ 1508 791
+ 803 804
+ 803 1510
+ 780 1511
+ 1512 794
= 1513 1
+ 17 799
+ 778 1515
spec 1245 799 1251
+ 1507 791
+ 778 1518
+ 1511 794
+ 780 1520
= 1521 835
= 1520 1
+ 17 798
+ 779 1524
spec 1263 798 1271
+ 959 791
+ 779 1527
+ 1510 794
+ 803 1529
= 1530 842
= 1529 1
+ 779 1288
spec 1263 781 1271
+ 779 1291
+ 803 1293
= 1536 842
refl 1535
law 1538
subst 1537 1291 1288 1320 1539
+ 1510 1
+ 803 1246
= 1541 1542
spec 1344 780 1345
spec 1543 791 1544
subst 1532 1535 1533 1540 1545
subst 1532 1533 1524 1534 1546
refl 1528
law 1548
subst 1531 1527 1524 1547 1549
+ 1511 1
+ 803 1541
= 1551 1552
spec 1344 959 1345
spec 1553 791 1554
subst 1523 1528 1525 1550 1555
subst 1523 1525 1515 1526 1556
refl 1519
law 1558
subst 1522 1518 1515 1557 1559
+ 1512 1
+ 780 1551
= 1561 1562
spec 935 1507 936
spec 1563 791 1564
subst 1514 1519 1516 1560 1565
subst 1514 1516 801 1517 1566
+ 1508 226
+ 1512 204
= 1569 1561
refl 1568
law 1571
subst 1570 226 791 1207 1572
= 603 1394
= 211 1
* 791 791
* 794 794
= 1577 1
+ 916 959
spec 930 959 937
+ 1024 963
+ 1026 966
= 1582 1
+ 916 963
+ 919 966
= 1585 928
refl 1584
law 1587
subst 1586 963 959 999 1588
= 1582 1003
refl 1581
law 1591
subst 1590 1024 916 1043 1592
subst 1583 1584 1579 1589 1593
spec 1066 791 1072
subst 1578 1581 1579 1594 1595
subst 1578 1579 1508 1580 1596
* 791 226
* 794 204
= 1599 1064
refl 1598
law 1601
subst 1600 226 791 1207 1602
* 1 204
= 211 1604
refl 227
law 1606
subst 1605 226 791 1207 1607
subst 1575 1598 1576 1603 1608
subst 1575 1576 1508 1597 1609
refl 638
law 1611
subst 1574 227 1508 1610 1612
subst 1506 1568 1509 1573 1613
subst 1506 1509 801 1567 1614
refl 639
law 1616
subst 1505 638 801 1615 1617
subst 1396 1487 1397 1504 1618
subst 1396 1397 1224 1486 1619
refl 773
law 1621
subst 1395 639 1224 1620 1622
subst 777 1388 1225 1393 1623
subst 777 1225 788 1387 1624
subst 777 788 769 1223 1625
mp 774 775 1626
intro 1627
mp 742 772 1628
+ 215 1
= 1630 216
imp 1631 89
all 1632
imp 1633 89
= 734 215
imp 1635 89
all 1636
imp 1637 89
= 748 227
imp 1639 89
all 1640
imp 1641 89
+ 227 1
= 1643 5
imp 1644 89
all 1645
imp 1646 89
imp 1647 752
imp 1642 1648
* 535 535
+ 1650 1
= 1651 17
imp 1652 89
all 1653
imp 1654 89
= 1651 5
imp 1656 89
all 1657
imp 1658 89
imp 109 1659
imp 1655 1660
all 1661
spec 126 769 287
spec 1662 229 1663
spec 1649 230 1664
= 524 226
imp 1666 89
all 1667
imp 1668 89
* 226 5
= 748 1670
imp 1671 89
all 1672
imp 1673 89
imp 579 1674
imp 1669 1675
= 536 204
imp 1677 89
all 1678
imp 1679 89
* 535 17
+ 1681 1
* 204 5
= 1682 1683
imp 1684 89
all 1685
imp 1686 89
imp 109 1687
imp 1680 1688
all 1689
s 701
+ 1691 1
= 1692 113
imp 1693 89
all 1694
imp 1695 89
* 1691 17
+ 1697 1
= 1698 149
imp 1699 89
all 1700
imp 1701 89
imp 109 1702
imp 1696 1703
all 1704
all 1705
spec 158 431 287
spec 1706 8 1707
spec 1690 431 1708
spec 1676 8 1709
mp 210 1710 287
mp 210 1711 287
mp 1638 1665 1712
= 1643 342
imp 1714 89
all 1715
imp 1716 89
spec 103 229 287
spec 1717 5 1718
mp 1634 1713 1719
mp 738 1629 1720
mp 609 732 1721
intro 1722
gen 1723
gen 1724
gen 1725
gen 1726
mp 225 602 1727
intro 1728
s 113
+ 1730 1
= 1731 17
imp 1732 89
all 1733
imp 1734 89
spec 190 1 287
mp 184 1736 287
s 128
+ 1738 1
= 1739 113
imp 1740 89
all 1741
imp 1742 89
spec 1741 1 287
+ 1738 5
= 1745 1
= 1 113
= 1 134
refl 136
law 1749
subst 1748 136 17 287 1750
refl 17
law 1752
subst 1747 17 136 1751 1753
= 1745 129
subst 326 5 185 287 332
+ 51 312
+ 113 185
+ 128 6
= 1 1759
= 1759 1
+ 128 896
= 1762 1
+ 51 324
= 1764 816
spec 1179 1 1180
refl 1166
law 1767
subst 1765 114 312 1766 1768
spec 1448 1 1449
subst 1763 1166 1757 1769 1770
= 1759 129
= 6 1
+ 1 51
spec 15 1 287
spec 14 51 1775
+ 5 51
= 1 1777
= 1777 1
+ 1 0
s 1780
+ 5 0
s 1782
= 1783 185
add0 1
law 1785
refl 1781
law 1787
subst 1784 1780 1 1786 1788
addS 1 0
law 1790
subst 1779 1781 185 1789 1791
refl 1774
law 1793
subst 1778 1774 185 1792 1794
subst 1773 1774 816 1776 1795
refl 1758
law 1797
subst 1772 185 816 1796 1798
subst 1761 1165 1757 1771 1799
subst 1760 1758 1757 1800 1798
+ 1163 1
+ 51 128
+ 1803 5
= 1804 1
+ 1803 1
= 1806 1447
spec 900 113 901
spec 1807 1 1808
subst 1805 1166 1757 1769 1809
= 1745 13
= 1738 1
= 1 1176
= 1176 1
+ 113 0
s 1815
+ 128 0
s 1817
= 1818 185
add0 113
law 1820
refl 1816
law 1822
subst 1819 1815 113 1821 1823
addS 113 0
law 1825
subst 1814 1816 1730 1824 1826
refl 1174
law 1828
subst 1813 1174 1730 1827 1829
subst 1812 1174 1163 1181 1830
refl 1731
law 1832
subst 1811 1730 1163 1831 1833
subst 1746 1802 1757 1810 1834
subst 1746 1757 1758 1801 1835
subst 1755 185 5 1756 1836
subst 1746 136 17 1754 1837
mp 1732 1744 1838
intro 1839
mp 1743 287 1840
intro 1841
gen 1842
mp 188 1737 1843
intro 1844
dne 1845
mp 1735 287 1846
intro 1847
= 113 114
= 1 5
refl 1
law 1851
subst 1850 1 0 287 1852
= 1 1815
+ 17 0
add0 17
law 1856
refl 1855
law 1858
subst 1854 1855 17 1857 1859
subst 1849 0 1 1853 1860
subst 270 25 5 287 1861
mp 37 287 1862
intro 1863
dne 1864
mp 1735 287 1865
intro 1866
mp 184 1848 1867
intro 1868
dne 1869
mp 1735 287 1870
intro 1871
gen 1872
mp 108 287 1873
intro 1874
dne 1875
intro 1876
intro 1877
gen 1878
gen 1879
mp 203 1729 1880
intro 1881
imp 178 89
= 8 160
imp 1884 89
all 1885
imp 1886 89
imp 1883 1887
all 1888
imp 198 1889
all 1890
imp 97 89
= 8 0
imp 1893 89
all 1894
imp 1895 89
imp 1892 1896
all 1897
ind 198
spec 97 1 287
mp 97 287 1900
intro 1901
dne 1902
intro 1903
gen 1904
mp 1898 1899 1905
= 25 1730
imp 1907 89
all 1908
imp 1909 89
= 8 1738
imp 1911 89
all 1912
imp 1913 89
= 8 113
imp 1915 89
all 1916
imp 1917 89
spec 167 1 287
spec 166 17 1919
imp 122 89
= 129 5
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
= 8 128
imp 1927 89
all 1928
imp 1929 89
imp 1926 1930
spec 1931 1 287
= 1739 5
imp 1933 89
all 1934
imp 1935 89
= 1739 6
imp 1937 89
all 1938
imp 1939 89
imp 1925 1940
spec 167 17 287
spec 1941 1 1942
mp 122 1943 287
subst 1936 185 5 1756 1944
mp 1735 287 1945
intro 1946
mp 1921 1932 1947
mp 1918 1920 1948
subst 1914 185 5 1756 1949
mp 1910 287 1950
intro 1951
gen 1952
mp 188 1737 1953
intro 1954
dne 1955
mp 1887 287 1956
intro 1957
= 8 1730
imp 1959 89
all 1960
imp 1961 89
spec 97 6 287
subst 1962 0 1 1853 1963
mp 1887 287 1964
intro 1965
mp 184 1958 1966
intro 1967
dne 1968
intro 1969
gen 1970
intro 1971
gen 1972
mp 1891 1906 1973
mp 199 1882 1974
intro 1975
= 185 0
imp 1977 89
= 6 185
imp 1979 89
all 1980
imp 1981 89
imp 1978 1982
imp 190 1983
all 1984
= 0 0
imp 1986 89
= 0 185
imp 1988 89
all 1989
imp 1990 89
imp 1987 1991
ind 190
refl 0
law 1994
mp 1986 287 1995
intro 1996
dne 1997
intro 1998
mp 1992 1993 1999
= 185 185
spec 1980 1 287
refl 185
law 2003
mp 2001 2002 2004
intro 2005
intro 2006
intro 2007
gen 2008
mp 1985 2000 2009
mp 191 1976 2010
intro 2011
= 161 17
imp 2013 89
all 2014
imp 2015 89
spec 173 5 287
= 1731 5
imp 2018 89
all 2019
imp 2020 89
imp 109 2021
imp 1735 2022
= 1739 17
imp 2024 89
all 2025
imp 2026 89
imp 109 1936
imp 2027 2028
all 2029
spec 126 6 287
spec 2030 1 2031
spec 2023 5 2032
mp 178 2033 287
spec 111 1 287
spec 110 5 2035
subst 326 5 1 287 332
mp 1850 2036 2037
mp 196 2034 2038
mp 2016 2017 2039
intro 2040
intro 2041
gen 2042
gen 2043
mp 182 2012 2044
intro 2045
nz 1
law 2047
+ 5 185
= 2049 1782
+ 1 6
= 2051 1780
= 6 0
imp 2052 2053
+ 1 160
= 2055 13
= 160 5
imp 2056 2057
all 2058
spec 46 185 287
spec 2059 0 2060
spec 2054 5 2061
+ 17 6
= 2063 1
+ 160 5
= 2065 1
= 1 1855
add0 5
law 2068
refl 1782
law 2070
subst 2067 1782 5 2069 2071
subst 2066 5 1782 2072 287
+ 51 13
= 1 2065
+ 51 17
+ 2076 5
= 2077 1
+ 51 18
= 2079 816
= 25 42
spec 15 5 287
spec 2081 1 2082
refl 898
law 2084
subst 2080 8 13 2083 2085
+ 2076 1
+ 51 25
= 2087 2088
spec 900 5 901
spec 2089 1 2090
subst 2078 898 2074 2086 2091
= 2065 13
= 160 1
spec 2081 51 2082
+ 17 51
= 1 2096
= 2096 1
s 1855
= 2099 185
refl 1783
law 2101
subst 2100 1782 5 2069 2102
addS 5 0
law 2104
subst 2098 1783 6 2103 2105
refl 1777
law 2107
subst 2097 1777 6 2106 2108
subst 2094 1777 896 2095 2109
refl 7
law 2111
subst 2093 6 896 2110 2112
subst 2066 897 2074 2092 2113
subst 2075 7 2074 2114 2112
+ 5 816
+ 17 896
= 2117 1
+ 17 816
= 2119 2088
+ 113 8
+ 5 114
= 2121 2122
all 2123
spec 34 5 287
spec 2124 51 2125
spec 2120 1 2126
subst 2118 898 2074 2086 2127
= 2063 25
refl 2049
law 2130
subst 2129 185 816 1796 2131
subst 2064 2116 2074 2128 2132
subst 2064 2074 7 2115 2133
subst 2064 7 1782 2073 2134
mp 2050 2062 2135
mp 1977 2048 2136
mp 89 287 2137
intro 2138
gen 2139
mp 171 287 2140
intro 2141
dne 2142
intro 2143
gen 2144
mp 174 2046 2145
intro 2146
= 1731 160
imp 2148 89
all 2149
imp 2150 89
spec 2149 1 287
+ 1730 5
= 2153 185
= 1 136
refl 25
law 2156
subst 2155 25 5 287 2157
subst 326 5 25 2158 332
= 2153 1
+ 51 42
s 25
s 136
= 1 2163
= 2163 1
+ 42 51
+ 5 113
+ 2167 51
= 2168 1
+ 1 2076
= 2116 898
spec 34 1 287
spec 33 51 2172
spec 2171 17 2173
+ 1 2096
+ 5 1174
= 2176 8
= 114 312
spec 15 17 287
spec 2178 51 2179
refl 2175
law 2181
subst 2177 2096 2076 2180 2182
+ 2167 1
= 2184 2122
spec 23 1 287
spec 22 17 2186
spec 2185 51 2187
subst 2169 2175 2170 2183 2188
subst 2169 2170 2161 2174 2189
s 42
= 1 2168
+ 42 0
s 2193
+ 2167 0
s 2195
= 2196 185
add0 42
law 2198
refl 2194
law 2200
subst 2197 2193 42 2199 2201
addS 42 0
law 2203
subst 2169 2194 2191 2202 2204
refl 2166
law 2206
subst 2192 2166 2191 2205 2207
= 2163 185
spec 2178 1 2179
refl 2162
law 2211
subst 2209 25 42 2210 2212
subst 2165 2191 2166 2208 2213
subst 2165 2166 2161 2190 2214
subst 2164 2162 2161 2215 2212
+ 1163 5
= 2217 1
+ 51 136
= 2219 816
refl 2088
law 2221
subst 2220 25 42 2210 2222
= 1802 1166
spec 900 17 901
spec 2224 1 2225
subst 2218 2088 2161 2223 2226
= 2153 13
= 1730 1
= 1 1174
= 1174 1
= 1816 185
refl 2099
law 2233
subst 2232 1855 17 1857 2234
addS 17 0
law 2236
subst 2231 2099 160 2235 2237
refl 2096
law 2239
subst 2230 2096 160 2238 2240
subst 2229 2096 2076 2180 2241
refl 161
law 2243
subst 2228 160 2076 2242 2244
subst 2160 2087 2161 2227 2245
subst 2160 2161 2162 2216 2246
subst 2154 25 5 2159 2247
mp 162 2152 2248
intro 2249
mp 2151 287 2250
intro 2251
gen 2252
mp 108 287 2253
intro 2254
dne 2255
intro 2256
gen 2257
gen 2258
mp 168 2147 2259
intro 2260
* 264 113
+ 2262 1
= 2263 147
imp 2264 89
all 2265
imp 2266 89
* 276 128
+ 2268 1
= 2269 2262
imp 2270 89
all 2271
imp 2272 89
* 5 113
+ 2274 979
+ 2262 2275
= 2276 147
spec 2271 2275 287
* 17 128
+ 2279 64
+ 2268 2280
* 1 113
= 2281 2282
= 1 264
= 1 277
refl 433
law 2286
subst 2285 433 128 287 2287
refl 128
law 2289
subst 2284 128 433 2288 2290
* 277 5
+ 2279 2292
+ 2268 2293
* 277 1
= 2294 2295
= 1 324
subst 2297 114 17 287 335
subst 1747 17 114 2298 1753
= 2294 1
* 1 264
* 113 264
+ 2274 2302
+ 2301 2303
+ 64 2304
* 433 114
* 277 324
= 1 2307
= 2307 1
+ 5 264
* 2310 312
+ 17 276
+ 5 128
* 2312 2313
= 2314 1
+ 64 2274
+ 2301 2302
+ 2316 2317
* 5 17
+ 2319 2279
* 5 276
* 128 276
+ 2321 2322
+ 2320 2323
= 2324 1
+ 2274 2317
+ 64 2326
+ 2279 2323
+ 2319 2328
+ 2319 1
= 2329 2330
+ 2321 1
+ 2279 2332
+ 2279 1
+ 2321 2334
= 2333 2335
+ 2302 8
+ 2302 1
+ 5 2338
= 2337 2339
all 2340
spec 34 2274 287
spec 2341 2301 2342
spec 2336 2302 2343
refl 2327
law 2345
subst 2331 2326 2304 2344 2346
+ 2320 1
+ 2319 2334
= 2348 2349
+ 779 5
+ 2351 1
+ 779 8
= 2352 2353
all 2354
spec 23 64 287
spec 2355 2274 2356
spec 2350 2317 2357
subst 2325 2327 2305 2347 2358
* 5 312
* 264 312
+ 2360 2361
* 17 2313
* 276 2313
+ 2363 2364
= 2365 1
+ 2316 2361
+ 2320 2364
= 2368 2348
= 2364 1
+ 992 2262
* 276 5
+ 2372 2268
= 2373 1
+ 2301 2262
+ 2321 2268
= 2376 2332
* 276 1
* 1 276
= 2378 2379
spec 66 264 287
spec 2380 113 2381
refl 2375
law 2383
subst 2377 2262 2302 2382 2384
+ 1 2268
= 2373 2386
spec 2380 1 2381
refl 2371
law 2389
subst 2387 992 2301 2388 2390
subst 2374 2375 2317 2385 2391
* 276 8
+ 2372 2378
= 2393 2394
* 551 8
* 551 5
* 551 1
+ 2397 2398
= 2396 2399
all 2400
spec 74 264 287
spec 2401 1 2402
spec 2395 113 2403
subst 2370 2371 2317 2392 2404
refl 2367
law 2406
subst 2369 2361 2317 2405 2407
+ 1 2364
= 2365 2409
= 2363 1
+ 59 2274
+ 69 2279
+ 1 2279
= 2413 2414
* 1 17
= 70 2416
spec 66 5 287
spec 2417 1 2418
refl 2412
law 2420
subst 2415 59 64 2419 2421
* 113 8
+ 149 1033
= 2423 2424
all 2425
spec 74 5 287
spec 2426 1 2427
spec 72 113 2428
subst 2411 2412 2316 2422 2429
refl 2362
law 2431
subst 2410 2360 2316 2430 2432
subst 2366 2367 2318 2408 2433
* 2312 1
+ 70 2378
= 2435 2436
* 136 1
+ 1033 59
= 2438 2439
all 2440
spec 80 5 287
spec 2441 264 2442
spec 2437 312 2443
subst 2315 2362 2318 2434 2444
subst 2315 2318 2305 2359 2445
* 2310 114
* 2312 324
= 2448 2435
refl 2447
law 2450
subst 2449 114 312 1766 2451
* 1 324
= 2307 2453
+ 276 1
+ 1 276
= 2455 2456
spec 15 264 287
spec 2457 5 2458
refl 2306
law 2460
subst 2454 433 2310 2459 2461
subst 2309 2447 2311 2452 2462
subst 2309 2311 2305 2446 2463
subst 2308 2306 2305 2464 2461
+ 2301 2274
+ 64 2466
+ 2302 2467
+ 2321 2279
+ 2319 2469
+ 2322 2470
= 2471 1
+ 2302 2466
+ 64 2473
+ 2322 2469
+ 2319 2475
= 2476 2330
= 2475 1
+ 2302 2274
+ 2301 2479
+ 2322 2279
+ 2321 2481
= 2482 2332
+ 2322 1
+ 1 2322
= 2484 2485
spec 15 2302 287
spec 2486 2274 2487
refl 2480
law 2489
subst 2483 2479 2303 2488 2490
+ 2322 2332
+ 2321 2484
= 2492 2493
* 264 551
+ 2495 8
+ 2495 1
+ 5 2497
= 2496 2498
all 2499
spec 34 2302 287
spec 2500 2301 2501
spec 2494 2274 2502
subst 2478 2480 2304 2491 2503
refl 2474
law 2505
subst 2477 2473 2304 2504 2506
+ 2322 2330
+ 2319 2484
= 2508 2509
spec 2500 64 2501
spec 2510 2466 2511
subst 2472 2474 2305 2507 2512
* 433 1
+ 2274 2514
+ 2302 2515
+ 2322 2293
= 2517 2484
= 2293 1
+ 64 2301
+ 2274 2520
+ 2319 2321
+ 2279 2522
= 2523 1
+ 2274 2301
+ 64 2525
+ 2279 2321
+ 2319 2527
= 2528 2330
= 2334 2414
spec 15 2274 287
spec 2530 2301 2531
refl 2526
law 2533
subst 2529 2525 2466 2532 2534
+ 2279 2330
= 2536 2349
spec 2341 64 2342
spec 2537 2301 2538
subst 2524 2526 2467 2535 2539
= 2293 2334
= 2292 1
* 2310 1
* 2312 5
= 2544 1
+ 59 992
+ 69 2372
= 2547 1
+ 64 992
+ 2319 2372
= 2550 2330
refl 2549
law 2552
subst 2551 992 2301 2388 2553
+ 1 2372
= 2547 2555
refl 2546
law 2557
subst 2556 59 64 2419 2558
subst 2548 2549 2520 2554 2559
spec 2437 1 2443
subst 2545 2546 2520 2560 2561
= 2292 64
refl 2514
law 2564
subst 2563 433 2310 2459 2565
subst 2542 2543 2520 2562 2566
refl 2515
law 2568
subst 2541 2514 2520 2567 2569
subst 2519 2521 2467 2540 2570
refl 2516
law 2572
subst 2518 2515 2467 2571 2573
+ 1 2293
= 2294 2575
+ 2262 2515
refl 2577
law 2578
subst 2576 2262 2302 2382 2579
subst 2300 2516 2468 2574 2580
subst 2300 2468 2305 2513 2581
subst 2300 2305 2306 2465 2582
subst 2296 114 17 2299 2583
subst 2283 433 128 2291 2584
mp 2277 2278 2585
intro 2586
mp 2273 287 2587
intro 2588
gen 2589
mp 117 287 2590
intro 2591
dne 2592
mp 2267 287 2593
intro 2594
gen 2595
mp 132 287 2596
intro 2597
dne 2598
intro 2599
intro 2600
gen 2601
gen 2602
gen 2603
gen 2604
mp 159 2261 2605
intro 2606
+ 265 1
= 2608 134
imp 2609 89
all 2610
imp 2611 89
+ 276 128
+ 2613 1
= 2614 265
imp 2615 89
all 2616
imp 2617 89
+ 265 8
= 2619 134
spec 2616 8 287
+ 2613 18
= 2622 312
+ 277 1
= 2622 2624
= 2622 1
+ 113 264
+ 5 2627
+ 1 2628
+ 433 114
+ 277 324
= 1 2631
= 2631 1
+ 2310 312
+ 2312 2313
= 2635 1
+ 1 2627
+ 5 2637
spec 2124 1 2125
spec 32 2627 2639
+ 264 312
+ 5 2641
+ 276 2313
+ 17 2643
= 2644 25
= 2643 1
+ 1 265
+ 5 2613
= 2648 8
spec 2457 113 2458
refl 2647
law 2651
subst 2649 265 2627 2650 2652
+ 276 8
+ 5 2455
= 2654 2655
+ 551 8
+ 551 1
+ 5 2658
= 2657 2659
all 2660
spec 34 264 287
spec 2661 1 2662
spec 2656 113 2663
subst 2646 2647 2637 2653 2664
refl 2642
law 2666
subst 2645 2641 2637 2665 2667
+ 2312 1
+ 17 2455
= 2669 2670
+ 136 1
= 2672 2121
all 2673
spec 23 5 287
spec 2674 264 2675
spec 2671 312 2676
subst 2636 2642 2638 2668 2677
subst 2636 2638 2629 2640 2678
+ 2310 114
+ 2312 324
= 2681 2669
refl 2680
law 2683
subst 2682 114 312 1766 2684
+ 1 324
= 2631 2686
refl 2630
law 2688
subst 2687 433 2310 2459 2689
subst 2633 2680 2634 2685 2690
subst 2633 2634 2629 2679 2691
subst 2632 2630 2629 2692 2689
+ 2627 13
+ 128 276
+ 5 17
+ 2695 2696
= 2697 1
+ 1 2310
+ 113 2699
+ 5 2312
+ 128 2701
= 2702 1
+ 113 2310
+ 1 2704
+ 128 2312
+ 5 2706
= 2707 8
+ 128 25
+ 17 129
= 2709 2710
spec 850 5 851
spec 2711 264 2712
refl 2705
law 2714
subst 2708 2704 2628 2713 2715
spec 850 1 851
spec 1169 2310 2717
subst 2703 2705 2629 2716 2718
+ 264 13
+ 113 2720
+ 276 2696
+ 128 2722
= 2723 129
= 2722 1
+ 1 433
+ 5 277
= 2727 8
refl 2726
law 2729
subst 2728 433 2310 2459 2730
spec 2656 5 2663
subst 2725 2726 2699 2731 2732
refl 2721
law 2734
subst 2724 2720 2699 2733 2735
+ 2695 1
+ 128 2455
= 2737 2738
spec 1329 264 1330
spec 2739 13 2740
subst 2698 2721 2700 2736 2741
subst 2698 2700 2629 2719 2742
+ 2627 8
+ 2695 18
= 2745 2737
refl 2744
law 2747
subst 2746 8 13 2083 2748
+ 1 18
= 2622 2750
refl 2619
law 2752
subst 2751 265 2627 2650 2753
subst 2626 2744 2694 2749 2754
subst 2626 2694 2629 2743 2755
subst 2626 2629 2630 2693 2756
subst 2625 114 17 2299 2757
subst 2623 433 128 2291 2758
mp 2620 2621 2759
intro 2760
mp 2618 287 2761
intro 2762
gen 2763
mp 117 287 2764
intro 2765
dne 2766
mp 2612 287 2767
intro 2768
gen 2769
mp 132 287 2770
intro 2771
dne 2772
intro 2773
intro 2774
gen 2775
gen 2776
gen 2777
gen 2778
mp 146 2607 2779
intro 2780
= 129 17
imp 2782 89
all 2783
imp 2784 89
= 674 113
imp 2786 89
all 2787
imp 2788 89
= 883 17
spec 2787 8 287
+ 264 18
= 2792 1
= 2792 13
+ 264 17
= 1 2795
refl 324
law 2797
subst 2796 324 113 287 2798
subst 327 113 324 2799 329
+ 1 2313
+ 2795 5
= 1 2802
= 2802 1
+ 2313 1
+ 17 264
+ 2806 5
= 2807 1
+ 5 315
spec 32 128 2639
+ 17 433
= 2811 25
= 674 347
spec 15 128 287
spec 2813 1 2814
refl 1168
law 2816
subst 2812 129 315 2815 2817
+ 2806 1
+ 17 674
= 2819 2820
spec 2674 128 2675
spec 2821 1 2822
subst 2808 1168 2809 2818 2823
subst 2808 2809 2801 2810 2824
= 2802 13
spec 2813 5 2814
refl 882
law 2828
subst 2826 324 2313 2827 2829
subst 2804 2805 2801 2825 2830
subst 2803 882 2801 2831 2829
+ 128 13
+ 264 2696
= 2834 1
+ 5 2795
= 2836 8
refl 2686
law 2838
subst 2837 324 2313 2827 2839
all 2656
spec 34 128 287
spec 2841 1 2842
spec 849 5 2843
subst 2835 2686 2801 2840 2844
= 2792 674
refl 883
law 2847
subst 2846 8 13 2083 2848
subst 2793 2833 2801 2845 2849
subst 2793 2801 882 2832 2850
subst 2794 324 113 2800 2851
subst 2793 114 17 2299 2852
mp 2790 2791 2853
intro 2854
mp 2789 287 2855
intro 2856
gen 2857
mp 117 287 2858
intro 2859
dne 2860
mp 2785 287 2861
intro 2862
gen 2863
mp 117 287 2864
intro 2865
dne 2866
intro 2867
intro 2868
gen 2869
gen 2870
gen 2871
mp 127 2781 2872
intro 2873
= 1782 1
spec 107 0 287
= 1855 1
subst 2877 5 1 287 2069
mp 2875 2876 2878
intro 2879
intro 2880
gen 2881
gen 2882
mp 112 2874 2883
intro 2884
= 8 8
spec 100 1 287
mp 2886 2887 365
intro 2888
gen 2889
gen 2890
mp 104 2885 2891
intro 2892
spec 95 1 287
spec 3 1 287
mp 3 2894 2895
intro 2896
gen 2897
mp 98 2893 2898
intro 2899
= 1780 1
spec 90 0 287
mp 2901 2902 1786
intro 2903
gen 2904
mp 93 2900 2905
intro 2906
* 69 185
* 5 185
* 17 2909
= 2908 2910
imp 84 2911
all 2912
* 59 0
* 1 0
* 5 2915
= 2914 2916
ind 84
* 69 0
= 2919 1
= 0 1
* 5 0
* 17 0
= 2923 70
= 1 2922
mul0 1
law 2926
refl 2915
law 2928
subst 2925 2915 0 2927 2929
refl 2922
law 2931
subst 2924 0 2915 2930 2932
= 1 2923
mul0 5
law 2935
subst 2934 2922 0 2936 2932
subst 2921 2922 2916 2933 2937
mul0 59
law 2939
subst 2920 0 2916 2938 2940
mp 2917 2918 2941
* 973 6
= 2943 1
+ 82 69
* 973 5
+ 2946 973
= 2947 1
+ 83 69
* 113 69
+ 2950 973
= 2951 1
+ 59 5
* 17 2953
+ 69 17
* 113 2955
= 2956 1033
* 17 6
= 1 2958
mulS 5 1
law 2960
refl 2909
law 2962
subst 2959 2909 2953 2961 2963
refl 2954
law 2965
subst 2957 2953 2909 2964 2966
= 1 2956
+ 69 1
* 113 2969
+ 2950 1033
= 2970 2971
spec 1040 59 1041
spec 2972 5 2973
subst 2968 2954 2949 2974 2966
subst 2952 2954 2910 2967 2975
+ 1 973
= 2947 2977
refl 2945
law 2979
subst 2978 82 83 287 2980
subst 2948 2949 2910 2976 2981
mulS 69 1
law 2983
subst 2944 2945 2910 2982 2984
intro 2985
gen 2986
mp 2913 2942 2987
gen 2988
gen 2989
mp 87 2907 2990
intro 2991
= 1670 1
* 1 18
* 5 226
= 2995 1
+ 2416 64
+ 2274 2319
= 2998 1
+ 70 64
+ 149 2319
+ 149 1
= 3001 3002
spec 66 1 287
spec 65 5 3004
refl 3000
law 3006
subst 3003 64 59 3005 3007
+ 1 2319
= 2998 3009
spec 65 17 3004
refl 2997
law 3012
subst 3010 2416 70 3011 3013
subst 2999 3000 77 3008 3014
* 5 114
+ 2274 59
= 3016 3017
spec 74 1 287
spec 73 17 3019
spec 3018 5 3020
subst 2996 2997 77 3015 3021
* 226 1
* 1 226
= 3023 3024
spec 66 18 287
spec 3025 1 3026
subst 2993 2994 77 3022 3027
gen 3028
gen 3029
gen 3030
mp 81 2992 3031
intro 3032
* 17 2049
* 17 185
+ 69 3035
= 3034 3036
imp 72 3037
all 3038
* 5 1780
+ 59 2922
= 3040 3041
ind 72
* 17 1782
= 3044 1
= 69 1
+ 59 0
+ 69 0
= 3048 2969
refl 3047
law 3050
subst 3049 0 2922 2937 3051
= 1 3048
add0 59
law 3054
subst 3053 3047 59 3055 3051
subst 3046 3047 3041 3052 3056
= 3044 70
refl 3040
law 3059
subst 3058 1780 1 1786 3060
subst 3045 59 3041 3057 3061
mp 3042 3043 3062
* 113 2063
= 3064 1
* 17 9
* 113 425
= 3067 1
+ 68 17
* 113 18
+ 3070 113
= 3071 1
+ 71 17
+ 973 149
+ 3074 113
= 3075 1
+ 70 17
+ 69 3077
+ 149 113
+ 973 3079
+ 973 1
= 3080 3081
* 113 6
= 1 3083
mulS 17 1
law 3085
refl 3035
law 3087
subst 3084 3035 3077 3086 3088
refl 3078
law 3090
subst 3082 3077 3035 3089 3091
+ 3074 1
+ 973 3002
= 3093 3094
+ 975 5
+ 3096 1
+ 975 8
= 3097 3098
all 3099
spec 23 69 287
spec 3100 70 3101
spec 3095 17 3102
subst 3076 3078 3036 3092 3103
= 3071 312
refl 3069
law 3106
subst 3105 68 71 287 3107
subst 3072 3073 3036 3104 3108
mulS 17 8
law 3110
subst 3068 3069 3036 3109 3111
= 3064 1033
addS 5 1
law 3114
refl 3034
law 3116
subst 3113 2049 9 3115 3117
subst 3065 3066 3036 3112 3118
intro 3119
gen 3120
mp 3039 3063 3121
gen 3122
gen 3123
mp 75 3033 3124
intro 3125
* 185 5
= 2909 3127
imp 65 3128
all 3129
= 2915 48
ind 65
= 2922 1
* 0 5
= 1 3134
spec 49 1 287
refl 48
law 3137
subst 3135 48 0 3136 3138
subst 3133 0 48 3139 2927
mp 3131 3132 3140
= 2958 1
= 2955 1
+ 64 5
* 6 17
= 1 3145
spec 62 1 287
spec 61 5 3147
refl 3127
law 3149
subst 3146 3127 3144 3148 3150
= 2955 42
refl 2953
law 3153
subst 3152 59 64 287 3154
subst 3143 3144 3127 3151 3155
subst 3142 2953 3127 3156 2961
intro 3157
gen 3158
mp 3130 3141 3159
gen 3160
mp 67 3126 3161
intro 3162
* 6 185
+ 2909 185
= 3164 3165
imp 61 3166
all 3167
* 185 0
+ 2915 0
= 3169 3170
ind 61
* 6 0
= 3173 1
+ 2922 0
= 1 3175
add0 2915
law 3177
refl 3170
law 3179
subst 3176 3170 2915 3178 3180
subst 2921 2915 3170 3181 2930
mul0 185
law 3183
subst 3174 0 3170 3182 3184
mp 3171 3172 3185
* 160 6
= 3187 1
+ 58 6
* 160 5
+ 3190 160
= 3191 1
+ 60 6
+ 69 5
+ 3194 160
= 3195 1
+ 60 5
s 3197
+ 3194 17
s 3199
= 3200 1
+ 2953 1
s 3202
+ 2955 5
s 3204
= 3205 1
+ 2953 185
+ 2955 6
= 3208 2051
refl 3207
law 3210
subst 3209 2953 2909 2964 3211
= 1 3208
addS 2953 1
law 3214
subst 3213 3207 3203 3215 3211
subst 3206 3207 3165 3212 3216
= 3200 185
+ 3194 1
+ 2969 5
= 3219 3220
+ 973 5
+ 3222 1
+ 3081 5
= 3223 3224
all 3225
spec 29 59 287
spec 3226 1 3227
spec 3221 5 3228
refl 3198
law 3230
subst 3218 3197 3202 3229 3231
subst 3201 3203 3165 3217 3232
addS 60 5
law 3234
subst 3196 3198 3165 3233 3235
= 3191 2055
refl 3189
law 3238
subst 3237 58 60 287 3239
subst 3192 3193 3165 3236 3240
mulS 6 1
law 3242
subst 3188 3189 3165 3241 3243
intro 3244
gen 3245
mp 3168 3186 3246
gen 3247
mp 63 3163 3248
intro 3249
* 51 185
= 3251 185
imp 56 3252
all 3253
* 51 0
= 3255 0
ind 56
mul0 51
law 3258
mp 3256 3257 3259
* 51 6
= 3261 1
+ 55 51
+ 1116 51
= 3264 1
+ 55 0
s 3266
+ 1116 0
s 3268
= 3269 1
s 55
s 1116
= 3272 185
refl 3271
law 3274
subst 3273 55 1 287 3275
= 3269 185
add0 55
law 3278
refl 3267
law 3280
subst 3277 3266 55 3279 3281
subst 3270 3271 185 3276 3282
addS 55 0
law 3284
subst 3265 3267 185 3283 3285
mulS 51 1
law 3287
subst 3262 3263 185 3286 3288
intro 3289
gen 3290
mp 3254 3260 3291
mp 57 3250 3292
intro 3293
* 5 51
= 3295 1
+ 2915 1
+ 2922 5
= 3298 1
= 3298 13
refl 3297
law 3301
subst 3300 2915 0 2927 3302
subst 3299 2 1 2895 3303
mulS 1 0
law 3305
subst 3296 3297 1 3304 3306
gen 3307
mp 54 3294 3308
intro 3309
* 0 185
= 3311 0
imp 49 3312
all 3313
* 0 0
= 3315 0
ind 49
mul0 0
law 3318
mp 3316 3317 3319
* 0 6
= 3321 1
+ 48 0
+ 3134 0
= 3324 1
add0 48
law 3326
subst 3325 48 0 287 3327
mulS 0 1
law 3329
subst 3322 3323 0 3328 3330
intro 3331
gen 3332
mp 3314 3320 3333
mp 50 3310 3334
intro 3335
= 114 25
imp 3337 248
= 129 8
imp 3339 317
all 3340
spec 40 17 287
spec 3341 5 3342
spec 3338 1 3343
= 136 1
= 2167 1
spec 14 5 1775
subst 3346 13 8 3347 287
subst 3345 42 8 3348 2210
mp 36 3344 3349
intro 3350
gen 3351
gen 3352
gen 3353
mp 47 3336 3354
intro 3355
+ 17 185
= 3357 2049
imp 3358 37
imp 38 3359
all 3360
= 1782 1780
imp 3362 105
ind 38
subst 2877 1780 1 1786 287
subst 239 1782 1 3365 2072
intro 3366
mp 3363 3364 3367
= 2162 9
inj 25 8
law 3370
+ 113 6
= 3372 1
subst 3373 2049 9 3115 287
= 1 3372
addS 17 1
law 3376
refl 3357
law 3378
subst 3375 3357 2162 3377 3379
subst 2165 3357 9 3374 3380
mp 3369 3371 3381
mp 36 287 3382
intro 3383
intro 3384
gen 3385
mp 3361 3368 3386
gen 3387
gen 3388
mp 41 3356 3389
intro 3390
+ 113 18
= 3392 1
+ 226 5
= 3394 1
+ 2696 1
+ 791 1
+ 17 114
= 3397 3398
spec 2674 17 2675
spec 3399 1 3400
= 3394 13
spec 2178 5 2179
refl 19
law 3404
subst 3402 18 2696 3403 3405
subst 3395 3396 31 3401 3406
= 1 3394
+ 113 25
= 470 3409
spec 885 5 886
spec 3410 1 3411
subst 3408 19 20 3412 3405
subst 3393 19 31 3407 3413
gen 3414
gen 3415
gen 3416
mp 35 3391 3417
intro 3418
+ 17 13
+ 136 17
= 1 3421
spec 885 1 886
spec 2673 5 3423
refl 26
law 3425
subst 3422 26 3420 3424 3426
= 3392 114
refl 20
law 3429
subst 3428 8 13 2083 3430
subst 3393 3420 26 3427 3431
subst 3395 20 26 3432 3412
gen 3433
gen 3434
gen 3435
mp 30 3419 3436
intro 3437
+ 18 185
+ 17 2049
= 3439 3440
imp 21 3441
all 3442
+ 8 0
+ 5 1780
= 3444 3445
ind 21
+ 18 0
= 3448 1
= 18 25
= 1 1782
refl 1780
law 3452
subst 3451 1780 1 1786 3453
subst 3450 1 1780 3454 365
add0 8
law 3456
subst 3449 8 3445 3455 3457
mp 3446 3447 3458
+ 226 6
= 3460 1
s 19
s 3394
= 3463 1
s 20
s 3392
= 3466 1
+ 17 9
+ 113 425
= 3469 114
= 1 2063
subst 3471 2049 9 3115 2131
refl 3468
law 3473
subst 3470 9 2049 3472 3474
= 1 3469
addS 17 8
law 3477
subst 3476 3468 3465 3478 3474
subst 3467 3468 3440 3475 3479
= 3463 185
refl 3462
law 3482
subst 3481 19 20 287 3483
subst 3464 3465 3440 3480 3484
addS 18 1
law 3486
subst 3461 3462 3440 3485 3487
intro 3488
gen 3489
mp 3443 3459 3490
gen 3491
gen 3492
mp 24 3438 3493
intro 3494
+ 185 5
= 2049 3496
imp 14 3497
all 3498
= 1780 2
ind 14
+ 0 5
= 1 3502
refl 2
law 3504
subst 3503 2 1 2895 3505
subst 2875 1 2 3506 1786
mp 3500 3501 3507
= 425 1
s 13
+ 6 17
= 1 3511
spec 11 1 287
spec 10 5 3513
refl 3496
law 3515
subst 3512 3496 3510 3514 3516
= 425 185
refl 9
law 3519
subst 3518 8 13 287 3520
subst 3509 3510 3496 3517 3521
subst 2064 9 3496 3522 3115
intro 3523
gen 3524
mp 3499 3508 3525
gen 3526
mp 16 3495 3527
intro 3528
+ 6 185
s 2049
= 3530 3531
imp 10 3532
all 3533
+ 185 0
= 3535 1781
ind 10
+ 6 0
= 3538 1
subst 1979 1 1780 3454 2004
add0 185
law 3541
subst 3539 185 1781 3540 3542
mp 3536 3537 3543
+ 160 6
= 3545 1
s 7
s 2065
= 3548 1
s 9
s 425
= 3551 185
refl 3550
law 3553
subst 3552 9 2049 3472 3554
= 3548 185
refl 3547
law 3557
subst 3556 7 9 287 3558
subst 3549 3550 3531 3555 3559
addS 6 1
law 3561
subst 3546 3547 3531 3560 3562
intro 3563
gen 3564
mp 3534 3544 3565
gen 3566
mp 12 3529 3567
intro 3568
+ 0 185
= 3570 185
imp 3 3571
all 3572
+ 0 0
= 3574 0
ind 3
add0 0
law 3577
mp 3575 3576 3578
+ 0 6
= 3580 1
s 2
s 3502
= 3583 185
refl 3582
law 3585
subst 3584 2 1 287 3586
addS 0 1
law 3588
subst 3581 3582 185 3587 3589
intro 3590
gen 3591
mp 3573 3579 3592
mp 4 3569 3593"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ n0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ n0)) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → ((n2 + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n2) → False)) → False) → (n4 = 0)) → False)) → False) → (((((n1 + n3) * (n1 + n3)) + n1) = (((n2 + n4) * (n2 + n4)) + n2)) → (n1 = n2))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ n0))) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ n0))) → ((((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = 0))) → ((((∃ n5 : Nat, ((n2 + n5) = n0)) → ((n2 + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n2)) → (n4 = 0))) → (((((n1 + n3) * (n1 + n3)) + n1) = (((n2 + n4) * (n2 + n4)) + n2)) → (n1 = n2))))))))))) :=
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
