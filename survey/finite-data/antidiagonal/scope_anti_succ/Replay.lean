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
  peanis_table% "z
v n0
+ 0 1
v n5
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n4
s 10
= 2 11
imp 9 12
+ 4 1
= 14 0
imp 15 6
all 16
imp 17 6
= 1 0
imp 18 19
imp 20 6
imp 13 21
imp 22 6
= 1 11
imp 23 24
all 25
v n3
s 27
+ 28 1
= 29 11
imp 30 6
all 31
imp 32 6
+ 27 1
= 34 10
imp 35 6
all 36
imp 37 6
v n2
v n1
+ 39 40
= 41 27
imp 38 42
+ 10 1
= 44 27
imp 45 6
all 46
imp 47 6
= 40 0
imp 48 49
imp 50 6
imp 43 51
imp 52 6
s 39
+ 54 1
= 55 28
imp 33 56
+ 11 1
= 58 28
imp 59 6
all 60
imp 61 6
imp 62 19
imp 63 6
imp 57 64
imp 65 6
= 1 40
imp 66 67
imp 53 68
imp 33 69
imp 70 6
imp 26 71
imp 72 6
all 73
all 74
all 75
all 76"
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
+ 119 0
= 130 21
imp 131 83
all 132
imp 133 83
imp 134 101
all 135
all 136
all 137
s 20
+ 139 0
= 140 9
imp 141 83
all 142
imp 143 83
imp 92 144
all 145
all 146
= 10 8
imp 148 83
all 149
imp 150 83
imp 151 83
all 152
= 0 1
imp 154 83
s 0
= 8 156
imp 157 83
all 158
imp 159 83
imp 155 160
all 161
imp 92 83
= 11 20
imp 164 83
all 165
imp 166 83
imp 163 167
all 168
all 169
imp 88 83
= 140 8
imp 172 83
all 173
imp 174 83
imp 171 175
imp 92 176
all 177
all 178
imp 167 88
imp 92 180
all 181
all 182
= 5 20
imp 184 83
all 185
imp 186 83
imp 187 82
= 28 1
imp 189 83
all 190
imp 191 83
imp 192 154
imp 193 83
imp 188 194
imp 195 83
= 0 8
imp 196 197
all 198
all 199
= 28 96
imp 201 83
all 202
imp 203 83
imp 204 164
imp 101 154
imp 206 83
imp 205 207
imp 208 83
imp 209 205
all 210
all 211
all 212
imp 144 92
all 214
all 215
= 10 20
imp 217 83
all 218
imp 219 83
imp 163 220
all 221
all 222
imp 175 83
imp 224 167
all 225
all 226
= 96 8
= 20 0
+ 96 20
= 230 11
imp 229 231
imp 228 232
all 233
all 234
all 235
all 236
+ 54 0
= 156 238
all 239
* 1 20
+ 241 0
= 8 242
imp 88 243
all 244
all 245
all 246
v n6
v n5
+ 248 249
= 250 20
+ 111 96
= 252 8
* 248 0
+ 254 111
* 249 0
+ 256 96
+ 255 257
+ 70 8
= 258 259
imp 253 260
imp 251 261
all 262
all 263
all 264
all 265
all 266
all 267
all 268
= 21 96
s 96
= 140 271
imp 272 197
imp 270 273
all 274
all 275
all 276
all 277
+ 271 0
s 111
= 279 280
imp 281 83
all 282
imp 283 83
= 97 111
imp 285 83
all 286
imp 287 83
imp 288 270
= 8 1
imp 116 290
imp 291 83
imp 289 292
imp 293 83
imp 284 272
+ 280 0
= 296 271
imp 297 83
all 298
imp 299 83
imp 300 154
imp 301 83
imp 295 302
imp 303 83
imp 304 197
imp 294 305
imp 284 306
s 249
= 5 308
imp 309 83
all 310
imp 311 83
= 5 280
imp 312 313
+ 308 0
= 315 1
imp 316 83
all 317
imp 318 83
imp 319 154
imp 320 83
imp 314 321
imp 322 83
= 0 280
imp 323 324
all 325
hyp
s 248
= 5 328
imp 329 83
all 330
imp 331 83
imp 332 309
+ 328 0
= 334 1
imp 335 83
all 336
imp 337 83
imp 338 154
imp 339 83
imp 333 340
imp 341 83
= 0 308
imp 342 343
spec 199 280 327
spec 344 0 345
mp 323 346 327
intro 347
gen 348
mp 326 327 349
= 230 111
= 0 20
imp 281 352
imp 351 353
+ 111 8
= 355 249
= 296 308
imp 357 197
imp 356 358
all 359
= 21 248
= 140 328
imp 362 197
imp 361 363
all 364
all 365
spec 277 96 327
spec 366 20 367
spec 360 8 368
spec 354 0 369
mp 270 370 327
mp 272 371 327
intro 372
imp 357 83
all 374
imp 375 83
imp 376 281
= 315 280
imp 378 83
all 379
imp 380 83
imp 381 154
imp 382 83
imp 377 383
imp 384 83
imp 385 377
= 28 328
imp 387 83
all 388
imp 389 83
= 11 308
imp 390 391
= 334 20
imp 393 83
all 394
imp 395 83
imp 396 154
imp 397 83
imp 392 398
imp 399 83
imp 400 392
all 401
spec 212 271 327
spec 402 139 403
spec 386 0 404
mp 304 405 327
mp 284 406 327
mp 272 373 407
intro 408
= 112 249
imp 410 83
all 411
imp 412 83
imp 413 285
+ 249 0
= 415 111
imp 416 83
all 417
imp 418 83
imp 419 154
imp 420 83
imp 414 421
imp 422 83
imp 423 414
= 28 248
imp 425 83
all 426
imp 427 83
= 11 249
imp 428 429
+ 248 0
= 431 20
imp 432 83
all 433
imp 434 83
imp 435 154
imp 436 83
imp 430 437
imp 438 83
imp 439 430
all 440
spec 212 96 327
spec 441 20 442
spec 424 8 443
mp 294 444 327
= 296 9
imp 446 83
all 447
imp 448 83
= 112 8
imp 450 83
all 451
imp 452 83
imp 449 453
spec 215 20 327
spec 454 96 455
mp 284 456 327
mp 288 445 457
mp 270 409 458
intro 459
intro 460
intro 461
mp 307 350 462
intro 463
gen 464
gen 465
gen 466
gen 467
intro 468
spec 182 0 327
spec 181 8 470
= 279 8
imp 472 83
all 473
imp 474 83
imp 475 83
= 11 96
imp 477 83
all 478
imp 479 83
imp 476 480
spec 226 8 327
spec 481 0 482
+ 230 280
+ 484 8
s 485
+ 486 0
= 487 485
imp 488 83
all 489
imp 490 83
+ 21 271
+ 492 0
spec 152 493 327
+ 271 8
+ 111 495
+ 496 139
+ 497 0
= 498 485
imp 499 83
all 500
imp 501 83
= 487 497
imp 503 83
all 504
imp 505 83
+ 252 308
+ 507 20
s 508
+ 509 0
+ 280 20
+ 249 511
+ 512 271
= 510 513
imp 514 83
all 515
imp 516 83
+ 513 0
= 518 8
imp 519 83
all 520
imp 521 83
= 510 8
imp 523 83
all 524
imp 525 83
imp 522 526
imp 517 527
+ 249 111
+ 529 328
+ 530 96
s 531
+ 532 0
= 533 20
imp 534 83
all 535
imp 536 83
= 533 8
imp 538 83
all 539
imp 540 83
imp 92 541
imp 537 542
all 543
+ 96 140
+ 545 9
s 493
spec 109 547 327
spec 544 546 548
spec 528 493 549
+ 547 1
= 551 546
spec 504 1 327
+ 486 1
= 554 0
* 54 8
* 54 20
* 54 96
s 54
+ 558 559
+ 557 560
+ 556 561
+ 55 562
= 0 497
= 497 0
* 1 8
+ 558 54
+ 557 567
+ 566 568
+ 55 569
* 1 96
+ 571 54
+ 241 572
+ 556 573
+ 51 574
+ 570 575
+ 569 574
= 577 562
+ 54 1
= 579 54
* 54 111
+ 581 54
+ 558 582
+ 241 583
* 1 111
+ 585 54
+ 571 586
+ 557 587
+ 584 588
+ 581 559
+ 558 590
+ 557 591
= 589 592
+ 55 584
+ 51 588
+ 594 595
+ 55 592
= 596 597
imp 593 598
imp 580 599
* 54 249
+ 601 54
+ 581 602
+ 571 603
* 1 249
+ 605 54
+ 585 606
+ 558 607
+ 604 608
= 609 8
+ 55 604
+ 51 608
+ 611 612
+ 55 8
= 613 614
imp 610 615
imp 580 616
all 617
= 579 20
* 54 248
+ 620 54
+ 601 621
+ 585 622
* 1 248
+ 624 54
+ 605 625
+ 581 626
+ 623 627
= 628 8
+ 55 623
+ 51 627
+ 630 631
= 632 259
imp 629 633
imp 619 634
all 635
all 636
v n7
* 54 638
+ 639 54
+ 620 640
+ 605 641
+ 642 96
= 643 8
+ 55 642
+ 51 96
+ 645 646
= 647 259
imp 644 648
imp 619 649
all 650
all 651
all 652
+ 55 111
+ 654 646
= 655 259
imp 253 656
imp 619 657
all 658
all 659
all 660
all 661
+ 54 249
= 663 20
+ 654 257
= 665 259
imp 253 666
imp 664 667
all 668
all 669
all 670
all 671
all 672
spec 268 54 327
spec 673 1 674
spec 662 569 675
spec 653 574 676
spec 637 54 677
spec 618 562 678
spec 600 0 679
spec 3 54 327
mp 580 680 681
+ 568 573
= 683 561
+ 1 54
= 685 54
+ 583 587
= 687 591
+ 51 583
+ 55 587
+ 689 690
+ 55 591
= 691 692
imp 688 693
imp 686 694
+ 603 607
= 696 8
+ 51 603
+ 55 607
+ 698 699
= 700 614
imp 697 701
imp 686 702
all 703
= 685 20
+ 622 626
= 706 8
+ 51 622
+ 55 626
+ 708 709
= 710 259
imp 707 711
imp 705 712
all 713
all 714
+ 641 96
= 716 8
+ 51 641
+ 55 96
+ 718 719
= 720 259
imp 717 721
imp 705 722
all 723
all 724
all 725
+ 51 111
+ 727 719
= 728 259
imp 253 729
imp 705 730
all 731
all 732
all 733
all 734
+ 1 249
= 736 20
+ 727 257
= 738 259
imp 253 739
imp 737 740
all 741
all 742
all 743
all 744
all 745
spec 268 1 327
spec 746 54 747
spec 735 568 748
spec 726 573 749
spec 715 54 750
spec 704 561 751
spec 695 8 752
spec 6 54 327
mp 686 753 754
+ 567 572
= 756 560
+ 582 586
= 758 590
+ 55 582
+ 51 586
+ 760 761
+ 55 590
= 762 763
imp 759 764
imp 580 765
+ 602 606
= 767 8
+ 55 602
+ 51 606
+ 769 770
= 771 614
imp 768 772
imp 580 773
all 774
+ 621 625
= 776 8
+ 55 621
+ 51 625
+ 778 779
= 780 259
imp 777 781
imp 619 782
all 783
all 784
+ 640 96
= 786 8
+ 55 640
+ 788 646
= 789 259
imp 787 790
imp 619 791
all 792
all 793
all 794
spec 662 567 675
spec 795 572 796
spec 785 54 797
spec 775 560 798
spec 766 20 799
mp 580 800 681
+ 54 54
= 802 559
+ 55 54
+ 51 54
+ 804 805
+ 55 559
= 806 807
imp 803 808
imp 580 809
= 802 8
= 806 614
imp 811 812
imp 580 813
all 814
= 806 259
imp 811 816
imp 619 817
all 818
all 819
+ 54 96
= 821 8
+ 804 646
= 823 259
imp 822 824
imp 619 825
all 826
all 827
all 828
spec 662 54 675
spec 829 54 830
spec 820 54 831
spec 815 559 832
spec 810 96 833
mp 580 834 681
= 802 0
s 579
= 837 156
refl 837
law 839
subst 838 579 54 681 840
addS 54 1
law 842
subst 836 837 559 841 843
mp 803 835 844
mp 757 801 845
mp 684 755 846
mp 578 682 847
= 9 575
= 545 570
+ 556 584
= 496 851
= 139 0
+ 851 0
= 497 854
imp 853 855
imp 852 856
= 512 8
= 271 0
= 513 11
imp 859 860
imp 858 861
all 862
+ 308 96
+ 248 864
= 865 8
+ 865 20
= 867 11
imp 229 868
imp 866 869
all 870
all 871
spec 236 545 327
spec 872 9 873
spec 863 570 874
spec 857 575 875
= 496 0
+ 558 1
+ 241 878
+ 566 879
+ 51 880
+ 557 572
+ 566 882
+ 55 883
+ 881 884
+ 880 883
= 886 569
+ 581 1
+ 571 888
+ 241 889
+ 558 586
+ 241 891
+ 890 892
= 893 584
+ 51 890
+ 55 892
+ 895 896
= 897 594
imp 894 898
imp 686 899
+ 601 1
+ 585 901
+ 571 902
+ 581 606
+ 571 904
+ 903 905
= 906 8
+ 51 903
+ 55 905
+ 908 909
= 910 614
imp 907 911
imp 686 912
all 913
+ 620 1
+ 605 915
+ 585 916
+ 601 625
+ 585 918
+ 917 919
= 920 8
+ 51 917
+ 55 919
+ 922 923
= 924 259
imp 921 925
imp 705 926
all 927
all 928
+ 639 1
+ 624 930
+ 605 931
+ 932 96
= 933 8
+ 51 932
+ 935 719
= 936 259
imp 934 937
imp 705 938
all 939
all 940
all 941
spec 735 880 748
spec 942 883 943
spec 929 54 944
spec 914 569 945
spec 900 0 946
mp 686 947 754
+ 879 882
= 949 568
+ 1 1
= 951 1
+ 889 891
= 953 583
+ 51 889
+ 51 891
+ 955 956
= 957 689
imp 954 958
imp 952 959
+ 902 904
= 961 8
+ 51 902
+ 51 904
+ 963 964
+ 51 8
= 965 966
imp 962 967
imp 952 968
all 969
= 951 20
+ 916 918
= 972 8
+ 51 916
+ 51 918
+ 974 975
= 976 259
imp 973 977
imp 971 978
all 979
all 980
+ 931 96
= 982 8
+ 51 931
+ 984 646
= 985 259
imp 983 986
imp 971 987
all 988
all 989
all 990
+ 727 646
= 992 259
imp 253 993
imp 971 994
all 995
all 996
all 997
all 998
spec 746 1 747
spec 999 879 1000
spec 991 882 1001
spec 981 1 1002
spec 970 568 1003
spec 960 8 1004
spec 3 1 327
mp 952 1005 1006
+ 878 572
= 1008 567
+ 888 586
= 1010 582
+ 51 888
+ 55 586
+ 1012 1013
= 1014 760
imp 1011 1015
imp 686 1016
+ 901 606
= 1018 8
+ 51 901
+ 55 606
+ 1020 1021
= 1022 614
imp 1019 1023
imp 686 1024
all 1025
+ 915 625
= 1027 8
+ 51 915
+ 55 625
+ 1029 1030
= 1031 259
imp 1028 1032
imp 705 1033
all 1034
all 1035
+ 930 96
= 1037 8
+ 51 930
+ 1039 719
= 1040 259
imp 1038 1041
imp 705 1042
all 1043
all 1044
all 1045
spec 735 878 748
spec 1046 572 1047
spec 1036 54 1048
spec 1026 567 1049
spec 1017 20 1050
mp 686 1051 754
+ 55 1
+ 1053 805
= 1054 804
imp 686 1055
imp 580 1056
= 685 8
= 1054 614
imp 1058 1059
imp 580 1060
all 1061
= 1054 259
imp 1058 1063
imp 619 1064
all 1065
all 1066
+ 1 96
= 1068 8
+ 1053 646
= 1070 259
imp 1069 1071
imp 619 1072
all 1073
all 1074
all 1075
spec 662 1 675
spec 1076 54 1077
spec 1067 54 1078
spec 1062 54 1079
spec 1057 96 1080
mp 580 1081 681
mp 686 1082 754
mp 1009 1052 1083
mp 950 1007 1084
mp 887 948 1085
= 140 884
= 96 881
+ 566 890
= 111 1089
= 495 0
+ 1089 0
= 496 1092
imp 1091 1093
imp 1090 1094
= 249 8
= 511 0
= 512 11
imp 1097 1098
imp 1096 1099
all 1100
= 248 8
+ 248 20
= 1103 11
imp 229 1104
imp 1102 1105
all 1106
all 1107
spec 236 96 327
spec 1108 140 1109
spec 1101 881 1110
spec 1095 884 1111
= 0 1089
= 1089 0
spec 6 96 327
+ 1 880
+ 1 890
= 1117 5
= 890 0
+ 1 879
+ 1 889
= 1121 5
= 889 0
+ 1 878
+ 1 888
= 1125 5
= 888 0
+ 96 1
add0 96
law 1129
= 888 2
spec 56 96 327
refl 878
law 1133
subst 1131 558 96 1132 1134
subst 1127 1128 96 1130 1135
refl 1124
law 1137
subst 1126 878 96 1136 1138
+ 0 888
= 889 1140
spec 52 20 327
refl 879
law 1143
subst 1141 241 1 1142 1144
subst 1123 1124 1068 1139 1145
subst 1123 1068 96 1115 1146
refl 1120
law 1148
subst 1122 879 96 1147 1149
+ 0 889
= 890 1151
spec 52 8 327
refl 880
law 1154
subst 1152 566 1 1153 1155
subst 1119 1120 1068 1150 1156
subst 1119 1068 96 1115 1157
refl 1116
law 1159
subst 1118 880 96 1158 1160
+ 0 890
= 1089 1162
spec 52 0 327
refl 881
law 1165
subst 1163 51 1 1164 1166
subst 1114 1116 1068 1161 1167
subst 1114 1068 96 1115 1168
subst 1113 881 96 1169 1166
mp 1088 1112 1170
+ 51 883
+ 571 1
+ 241 1173
+ 566 1174
+ 55 1175
+ 1172 1176
+ 883 1175
= 1178 883
+ 585 1
+ 571 1180
+ 241 1181
+ 892 1182
= 1183 892
+ 51 892
+ 55 1182
+ 1185 1186
= 1187 896
imp 1184 1188
imp 686 1189
+ 605 1
+ 585 1191
+ 571 1192
+ 905 1193
= 1194 8
+ 51 905
+ 55 1193
+ 1196 1197
= 1198 614
imp 1195 1199
imp 686 1200
all 1201
+ 624 1
+ 605 1203
+ 585 1204
+ 919 1205
= 1206 8
+ 51 919
+ 55 1205
+ 1208 1209
= 1210 259
imp 1207 1211
imp 705 1212
all 1213
all 1214
* 1 638
+ 1216 54
+ 620 1217
+ 605 1218
+ 1219 96
= 1220 8
+ 51 1219
+ 1222 719
= 1223 259
imp 1221 1224
imp 705 1225
all 1226
all 1227
all 1228
spec 735 883 748
spec 1229 1175 1230
spec 1215 54 1231
spec 1202 883 1232
spec 1190 0 1233
mp 686 1234 754
+ 882 1174
= 1236 882
+ 891 1181
= 1238 891
+ 51 1181
+ 956 1240
= 1241 956
imp 1239 1242
imp 952 1243
+ 904 1192
= 1245 8
+ 51 1192
+ 964 1247
= 1248 966
imp 1246 1249
imp 952 1250
all 1251
+ 918 1204
= 1253 8
+ 51 1204
+ 975 1255
= 1256 259
imp 1254 1257
imp 971 1258
all 1259
all 1260
+ 1218 96
= 1262 8
+ 51 1218
+ 1264 646
= 1265 259
imp 1263 1266
imp 971 1267
all 1268
all 1269
all 1270
spec 999 882 1000
spec 1271 1174 1272
spec 1261 1 1273
spec 1252 882 1274
spec 1244 8 1275
mp 952 1276 1006
+ 572 1173
= 1278 572
+ 586 1180
= 1280 586
+ 51 1180
+ 1013 1282
= 1283 1013
imp 1281 1284
imp 580 1285
+ 606 1191
= 1287 8
+ 51 1191
+ 1021 1289
= 1290 614
imp 1288 1291
imp 580 1292
all 1293
+ 625 1203
= 1295 8
+ 51 1203
+ 1030 1297
= 1298 259
imp 1296 1299
imp 619 1300
all 1301
all 1302
+ 1217 96
= 1304 8
+ 55 1217
+ 1306 646
= 1307 259
imp 1305 1308
imp 619 1309
all 1310
all 1311
all 1312
spec 662 572 675
spec 1313 1173 1314
spec 1303 54 1315
spec 1294 572 1316
spec 1286 20 1317
mp 580 1318 681
+ 51 1
+ 805 1320
= 1321 805
imp 580 1322
imp 952 1323
= 579 8
= 1321 966
imp 1325 1326
imp 952 1327
all 1328
= 1321 259
imp 1325 1330
imp 971 1331
all 1332
all 1333
+ 805 646
= 1335 259
imp 822 1336
imp 971 1337
all 1338
all 1339
all 1340
spec 999 54 1000
spec 1341 1 1342
spec 1334 1 1343
spec 1329 54 1344
spec 1324 96 1345
mp 952 1346 1006
mp 580 1347 681
mp 1279 1319 1348
mp 1237 1277 1349
mp 1179 1235 1350
= 0 1176
= 139 1172
+ 566 892
= 271 1354
+ 1354 0
= 495 1356
imp 88 1357
imp 1355 1358
= 280 8
= 511 11
imp 229 1361
imp 1360 1362
all 1363
= 308 8
+ 308 20
= 1366 11
imp 229 1367
imp 1365 1368
all 1369
all 1370
spec 236 139 327
spec 1371 0 1372
spec 1364 1172 1373
spec 1359 1176 1374
+ 54 20
= 821 0
+ 566 573
+ 51 1378
+ 557 1173
+ 566 1380
+ 51 1381
+ 1379 1382
+ 1378 1381
= 1384 883
+ 241 587
+ 558 1180
+ 241 1387
+ 1386 1388
= 1389 892
+ 51 1386
+ 51 1388
+ 1391 1392
= 1393 1185
imp 1390 1394
imp 952 1395
+ 571 607
+ 581 1191
+ 571 1398
+ 1397 1399
= 1400 8
+ 51 1397
+ 51 1399
+ 1402 1403
= 1404 966
imp 1401 1405
imp 952 1406
all 1407
+ 585 626
+ 601 1203
+ 585 1410
+ 1409 1411
= 1412 8
+ 51 1409
+ 51 1411
+ 1414 1415
= 1416 259
imp 1413 1417
imp 971 1418
all 1419
all 1420
+ 624 1217
+ 605 1422
+ 1423 96
= 1424 8
+ 51 1423
+ 1426 646
= 1427 259
imp 1425 1428
imp 971 1429
all 1430
all 1431
all 1432
spec 999 1378 1000
spec 1433 1381 1434
spec 1421 1 1435
spec 1408 883 1436
spec 1396 0 1437
mp 952 1438 1006
+ 573 1380
= 1440 882
+ 587 1387
= 1442 891
+ 51 587
+ 51 1387
+ 1444 1445
= 1446 956
imp 1443 1447
imp 952 1448
+ 607 1398
= 1450 8
+ 51 607
+ 51 1398
+ 1452 1453
= 1454 966
imp 1451 1455
imp 952 1456
all 1457
+ 626 1410
= 1459 8
+ 51 626
+ 51 1410
+ 1461 1462
= 1463 259
imp 1460 1464
imp 971 1465
all 1466
all 1467
+ 1422 96
= 1469 8
+ 51 1422
+ 1471 646
= 1472 259
imp 1470 1473
imp 971 1474
all 1475
all 1476
all 1477
spec 999 573 1000
spec 1478 1380 1479
spec 1468 1 1480
spec 1458 882 1481
spec 1449 8 1482
mp 952 1483 1006
+ 55 1180
+ 761 1485
= 1486 1013
imp 1281 1487
imp 686 1488
+ 55 1191
+ 770 1490
= 1491 614
imp 1288 1492
imp 686 1493
all 1494
+ 55 1203
+ 779 1496
= 1497 259
imp 1296 1498
imp 705 1499
all 1500
all 1501
+ 51 1217
+ 1503 719
= 1504 259
imp 1305 1505
imp 705 1506
all 1507
all 1508
all 1509
spec 735 572 748
spec 1510 1173 1511
spec 1502 54 1512
spec 1495 572 1513
spec 1489 20 1514
mp 686 1515 754
mp 1279 1516 1348
mp 1441 1484 1517
mp 1385 1439 1518
= 20 1382
= 54 1379
+ 566 1386
= 54 1522
= 96 0
+ 1522 0
= 821 1525
imp 1524 1526
imp 1523 1527
= 54 8
= 111 0
+ 54 111
= 1531 11
imp 1530 1532
imp 1529 1533
all 1534
= 1376 11
imp 229 1536
imp 1529 1537
all 1538
all 1539
spec 236 54 327
spec 1540 20 1541
spec 1535 1379 1542
spec 1528 1382 1543
= 54 1378
= 54 0
+ 566 0
= 54 1547
imp 1546 1548
spec 246 0 327
spec 245 54 1550
spec 1549 1378 1551
= 54 573
= 54 242
imp 1546 1554
+ 571 0
= 8 1556
imp 88 1557
all 1558
spec 246 8 327
spec 1559 54 1560
spec 1555 573 1561
= 54 572
= 54 1556
imp 1546 1564
+ 585 0
= 8 1566
imp 88 1567
all 1568
spec 246 20 327
spec 1569 54 1570
spec 1565 572 1571
= 54 54
= 54 1566
imp 1546 1574
+ 605 0
= 8 1576
imp 88 1577
all 1578
spec 246 96 327
spec 1579 54 1580
spec 1575 54 1581
refl 54
law 1583
mp 1573 1582 1584
mp 1563 1572 1585
mp 1553 1562 1586
mp 1545 1552 1587
mp 1521 1544 1588
+ 566 1388
= 0 1590
= 1590 0
+ 1 20
spec 6 20 327
+ 1 1381
+ 1 1388
= 1596 5
= 1388 0
+ 1 1380
+ 1 1387
= 1600 5
= 1387 0
+ 20 1
add0 20
law 1604
+ 20 1173
+ 96 1180
= 1607 97
= 1180 0
add0 1
law 1610
= 1180 2
spec 52 96 327
refl 1173
law 1614
subst 1612 571 1 1613 1615
subst 1609 951 1 1611 1616
refl 1606
law 1618
subst 1608 1173 1 1617 1619
+ 0 1180
= 1387 1621
spec 56 20 327
refl 1380
law 1624
subst 1622 557 20 1623 1625
subst 1602 1606 1603 1620 1626
subst 1602 1603 20 1605 1627
refl 1599
law 1629
subst 1601 1380 20 1628 1630
+ 0 1387
= 1388 1632
refl 1381
law 1634
subst 1633 566 1 1153 1635
subst 1598 1599 1593 1631 1636
subst 1598 1593 20 1594 1637
refl 1595
law 1639
subst 1597 1381 20 1638 1640
+ 0 1388
= 1590 1642
refl 1382
law 1644
subst 1643 51 1 1164 1645
subst 1592 1595 1593 1641 1646
subst 1592 1593 20 1594 1647
subst 1591 1382 20 1648 1645
mp 1520 1589 1649
subst 1377 1383 1172 1519 1650
spec 239 20 327
subst 859 1376 1172 1651 1652
mp 1353 1375 1653
+ 556 1182
= 0 1655
= 1655 0
add0 0
law 1658
+ 0 1175
+ 8 1182
= 1661 11
= 1182 0
+ 1 1174
+ 1 1181
= 1665 5
= 1181 0
+ 1 1173
+ 1 1180
= 1669 5
refl 1668
law 1671
subst 1670 1173 1 1617 1672
= 1181 1621
refl 1174
law 1675
subst 1674 241 1 1142 1676
subst 1667 1668 951 1673 1677
subst 1667 951 1 1611 1678
refl 1664
law 1680
subst 1666 1174 1 1679 1681
+ 0 1181
= 1182 1683
refl 1175
law 1685
subst 1684 566 1 1153 1686
subst 1663 1664 951 1682 1687
subst 1663 951 1 1611 1688
refl 1660
law 1690
subst 1662 1175 1 1689 1691
+ 0 1182
= 1655 1693
spec 56 0 327
refl 1176
law 1696
subst 1694 55 0 1695 1697
subst 1657 1660 2 1692 1698
subst 1657 2 0 1659 1699
subst 1656 1176 0 1700 1697
mp 1352 1654 1701
subst 1091 1177 884 1351 1702
mp 1087 1171 1703
subst 877 885 570 1086 1704
mp 850 876 1705
+ 54 8
= 1376 0
+ 556 1174
+ 51 1709
+ 1379 1710
+ 1378 1709
= 1712 574
+ 557 1181
+ 1386 1714
= 1715 588
+ 51 1714
+ 1391 1717
= 1718 595
imp 1716 1719
imp 952 1720
+ 558 1192
+ 1397 1722
= 1723 8
+ 51 1722
+ 1402 1725
= 1726 966
imp 1724 1727
imp 952 1728
all 1729
+ 581 1204
+ 1409 1731
= 1732 8
+ 51 1731
+ 1414 1734
= 1735 259
imp 1733 1736
imp 971 1737
all 1738
all 1739
spec 1433 1709 1434
spec 1740 1 1741
spec 1730 574 1742
spec 1721 0 1743
mp 952 1744 1006
+ 573 1174
= 1746 573
+ 587 1181
= 1748 587
+ 55 1181
+ 1444 1750
= 1751 690
imp 1749 1752
imp 686 1753
+ 607 1192
= 1755 8
+ 55 1192
+ 1452 1757
= 1758 614
imp 1756 1759
imp 686 1760
all 1761
+ 626 1204
= 1763 8
+ 55 1204
+ 1461 1765
= 1766 259
imp 1764 1767
imp 705 1768
all 1769
all 1770
+ 1471 719
= 1772 259
imp 1470 1773
imp 705 1774
all 1775
all 1776
all 1777
spec 735 573 748
spec 1778 1174 1779
spec 1771 54 1780
spec 1762 573 1781
spec 1754 8 1782
mp 686 1783 754
+ 761 1282
= 1785 761
imp 1281 1786
imp 952 1787
+ 770 1289
= 1789 966
imp 1288 1790
imp 952 1791
all 1792
+ 779 1297
= 1794 259
imp 1296 1795
imp 971 1796
all 1797
all 1798
+ 1503 646
= 1800 259
imp 1305 1801
imp 971 1802
all 1803
all 1804
all 1805
spec 999 572 1000
spec 1806 1173 1807
spec 1799 1 1808
spec 1793 572 1809
spec 1788 20 1810
mp 952 1811 1006
mp 1279 1812 1348
mp 1747 1784 1813
mp 1713 1745 1814
= 8 1710
= 1376 1525
imp 229 1817
imp 1523 1818
= 821 11
imp 1524 1820
imp 1529 1821
all 1822
spec 1540 8 1541
spec 1823 1379 1824
spec 1819 1710 1825
mp 1521 1826 1588
+ 566 1714
= 0 1828
= 1828 0
+ 1 8
spec 6 8 327
+ 1 1709
+ 1 1714
= 1834 5
= 1714 0
+ 8 1
add0 8
law 1838
+ 8 1174
+ 20 1181
= 1841 28
refl 1840
law 1843
subst 1842 1174 1 1679 1844
= 1714 1683
spec 56 8 327
refl 1709
law 1848
subst 1846 556 8 1847 1849
subst 1836 1840 1837 1845 1850
subst 1836 1837 8 1839 1851
refl 1833
law 1853
subst 1835 1709 8 1852 1854
+ 0 1714
= 1828 1856
refl 1710
law 1858
subst 1857 51 1 1164 1859
subst 1830 1833 1831 1855 1860
subst 1830 1831 8 1832 1861
subst 1829 1710 8 1862 1859
mp 1816 1827 1863
subst 1708 1711 575 1815 1864
spec 239 8 327
subst 853 1707 575 1865 1866
mp 849 1706 1867
subst 565 576 563 848 1868
refl 546
law 1870
subst 564 546 563 1869 1871
+ 51 1175
+ 563 1873
+ 562 1175
= 1875 562
+ 592 1182
= 1877 592
+ 51 1182
+ 597 1879
= 1880 597
imp 1878 1881
imp 580 1882
+ 601 559
+ 581 1884
+ 558 1885
+ 1886 1193
= 1887 8
+ 55 1886
+ 51 1193
+ 1889 1890
= 1891 614
imp 1888 1892
imp 580 1893
all 1894
+ 620 559
+ 601 1896
+ 581 1897
+ 1898 1205
= 1899 8
+ 55 1898
+ 51 1205
+ 1901 1902
= 1903 259
imp 1900 1904
imp 619 1905
all 1906
all 1907
+ 639 559
+ 620 1909
+ 601 1910
+ 1911 96
= 1912 8
+ 55 1911
+ 1914 646
= 1915 259
imp 1913 1916
imp 619 1917
all 1918
all 1919
all 1920
spec 662 562 675
spec 1921 1175 1922
spec 1908 54 1923
spec 1895 562 1924
spec 1883 0 1925
mp 580 1926 681
+ 561 1174
= 1928 561
+ 591 1181
= 1930 591
+ 692 1240
= 1932 692
imp 1931 1933
imp 580 1934
+ 1885 1192
= 1936 8
+ 55 1885
+ 1938 1247
= 1939 614
imp 1937 1940
imp 580 1941
all 1942
+ 1897 1204
= 1944 8
+ 55 1897
+ 1946 1255
= 1947 259
imp 1945 1948
imp 619 1949
all 1950
all 1951
+ 1910 96
= 1953 8
+ 55 1910
+ 1955 646
= 1956 259
imp 1954 1957
imp 619 1958
all 1959
all 1960
all 1961
spec 662 561 675
spec 1962 1174 1963
spec 1952 54 1964
spec 1943 561 1965
spec 1935 8 1966
mp 580 1967 681
+ 560 1173
= 1969 560
+ 590 1180
= 1971 590
+ 763 1282
= 1973 763
imp 1972 1974
imp 580 1975
+ 1884 1191
= 1977 8
+ 55 1884
+ 1979 1289
= 1980 614
imp 1978 1981
imp 580 1982
all 1983
+ 1896 1203
= 1985 8
+ 55 1896
+ 1987 1297
= 1988 259
imp 1986 1989
imp 619 1990
all 1991
all 1992
+ 1909 96
= 1994 8
+ 55 1909
+ 1996 646
= 1997 259
imp 1995 1998
imp 619 1999
all 2000
all 2001
all 2002
spec 662 560 675
spec 2003 1173 2004
spec 1993 54 2005
spec 1984 560 2006
spec 1976 20 2007
mp 580 2008 681
+ 559 1
= 2010 559
+ 807 1320
= 2012 807
imp 2011 2013
imp 580 2014
= 2010 8
= 2012 614
imp 2016 2017
imp 580 2018
all 2019
= 2012 259
imp 2016 2021
imp 619 2022
all 2023
all 2024
+ 559 96
= 2026 8
+ 807 646
= 2028 259
imp 2027 2029
imp 619 2030
all 2031
all 2032
all 2033
spec 662 559 675
spec 2034 1 2035
spec 2025 54 2036
spec 2020 559 2037
spec 2015 96 2038
mp 580 2039 681
spec 3 559 327
mp 2011 2040 2041
mp 1970 2009 2042
mp 1929 1968 2043
mp 1876 1927 2044
= 1 1873
= 547 563
+ 556 592
= 486 2048
= 1 0
+ 2048 0
= 554 2051
imp 2050 2052
imp 2049 2053
= 509 8
+ 509 1
= 2056 11
imp 2050 2057
imp 2055 2058
all 2059
= 532 8
+ 532 20
= 2062 11
imp 229 2063
imp 2061 2064
all 2065
all 2066
spec 236 547 327
spec 2067 1 2068
spec 2060 563 2069
spec 2054 1873 2070
= 486 0
+ 54 493
+ 54 485
= 2074 0
+ 556 568
+ 55 2076
+ 1379 2077
+ 1378 2076
= 2079 562
+ 557 583
+ 1386 2081
= 2082 592
+ 55 2081
+ 1391 2084
= 2085 597
imp 2083 2086
imp 686 2087
+ 558 603
+ 1397 2089
= 2090 8
+ 55 2089
+ 1402 2092
= 2093 614
imp 2091 2094
imp 686 2095
all 2096
+ 581 622
+ 1409 2098
= 2099 8
+ 55 2098
+ 1414 2101
= 2102 259
imp 2100 2103
imp 705 2104
all 2105
all 2106
+ 1426 719
= 2108 259
imp 1425 2109
imp 705 2110
all 2111
all 2112
all 2113
spec 735 1378 748
spec 2114 2076 2115
spec 2107 54 2116
spec 2097 562 2117
spec 2088 0 2118
mp 686 2119 754
+ 573 568
= 2121 561
+ 587 583
= 2123 591
+ 55 583
+ 1444 2125
= 2126 692
imp 2124 2127
imp 686 2128
+ 607 603
= 2130 8
+ 55 603
+ 1452 2132
= 2133 614
imp 2131 2134
imp 686 2135
all 2136
+ 626 622
= 2138 8
+ 55 622
+ 1461 2140
= 2141 259
imp 2139 2142
imp 705 2143
all 2144
all 2145
spec 1778 568 1779
spec 2146 54 2147
spec 2137 561 2148
spec 2129 8 2149
mp 686 2150 754
+ 572 567
= 2152 560
+ 586 582
= 2154 590
+ 761 760
= 2156 763
imp 2155 2157
imp 686 2158
+ 606 602
= 2160 8
+ 770 769
= 2162 614
imp 2161 2163
imp 686 2164
all 2165
+ 625 621
= 2167 8
+ 779 778
= 2169 259
imp 2168 2170
imp 705 2171
all 2172
all 2173
spec 1510 567 1511
spec 2174 54 2175
spec 2166 560 2176
spec 2159 20 2177
mp 686 2178 754
+ 805 804
= 2180 807
imp 803 2181
imp 686 2182
= 2180 614
imp 811 2184
imp 686 2185
all 2186
= 2180 259
imp 811 2188
imp 705 2189
all 2190
all 2191
+ 805 719
= 2193 259
imp 822 2194
imp 705 2195
all 2196
all 2197
all 2198
spec 735 54 748
spec 2199 54 2200
spec 2192 54 2201
spec 2187 559 2202
spec 2183 96 2203
mp 686 2204 754
mp 803 2205 844
mp 2153 2179 2206
mp 2122 2151 2207
mp 2080 2120 2208
= 493 2077
= 485 0
= 2074 1525
imp 2211 2212
imp 1523 2213
= 508 0
+ 54 508
= 2216 11
imp 2215 2217
imp 1529 2218
all 2219
spec 1540 493 1541
spec 2220 1379 2221
spec 2214 2077 2222
mp 1521 2223 1588
+ 51 2076
+ 2225 1176
+ 2076 1175
= 2227 2076
+ 2081 1182
= 2229 2081
+ 51 2081
+ 2231 1186
= 2232 2084
imp 2230 2233
imp 686 2234
+ 2089 1193
= 2236 8
+ 51 2089
+ 2238 1197
= 2239 614
imp 2237 2240
imp 686 2241
all 2242
+ 2098 1205
= 2244 8
+ 51 2098
+ 2246 1209
= 2247 259
imp 2245 2248
imp 705 2249
all 2250
all 2251
+ 601 641
+ 2253 96
= 2254 8
+ 51 2253
+ 2256 719
= 2257 259
imp 2255 2258
imp 705 2259
all 2260
all 2261
all 2262
spec 735 2076 748
spec 2263 1175 2264
spec 2252 54 2265
spec 2243 2076 2266
spec 2235 0 2267
mp 686 2268 754
+ 568 1174
= 2270 568
+ 583 1181
= 2272 583
+ 2125 1240
= 2274 2125
imp 2273 2275
imp 580 2276
+ 603 1192
= 2278 8
+ 2132 1247
= 2280 614
imp 2279 2281
imp 580 2282
all 2283
+ 622 1204
= 2285 8
+ 2140 1255
= 2287 259
imp 2286 2288
imp 619 2289
all 2290
all 2291
+ 55 641
+ 2293 646
= 2294 259
imp 717 2295
imp 619 2296
all 2297
all 2298
all 2299
spec 662 568 675
spec 2300 1174 2301
spec 2292 54 2302
spec 2284 568 2303
spec 2277 8 2304
mp 580 2305 681
+ 567 1173
= 2307 567
+ 582 1180
= 2309 582
+ 760 1282
= 2311 760
imp 2310 2312
imp 580 2313
+ 602 1191
= 2315 8
+ 769 1289
= 2317 614
imp 2316 2318
imp 580 2319
all 2320
+ 621 1203
= 2322 8
+ 778 1297
= 2324 259
imp 2323 2325
imp 619 2326
all 2327
all 2328
spec 795 1173 796
spec 2329 54 2330
spec 2321 567 2331
spec 2314 20 2332
mp 580 2333 681
+ 804 1320
= 2335 804
imp 580 2336
imp 580 2337
= 2335 614
imp 1325 2339
imp 580 2340
all 2341
= 2335 259
imp 1325 2343
imp 619 2344
all 2345
all 2346
spec 829 1 830
spec 2347 54 2348
spec 2342 54 2349
spec 2338 96 2350
mp 580 2351 681
mp 580 2352 681
mp 2308 2334 2353
mp 2271 2306 2354
mp 2228 2269 2355
= 492 2225
+ 566 2081
= 484 2358
+ 2358 0
= 485 2360
imp 88 2361
imp 2359 2362
= 507 8
= 508 11
imp 229 2365
imp 2364 2366
all 2367
= 530 8
+ 530 20
= 2370 11
imp 229 2371
imp 2369 2372
all 2373
all 2374
spec 236 492 327
spec 2375 0 2376
spec 2368 2225 2377
spec 2363 1176 2378
= 484 0
+ 556 1380
+ 51 2381
+ 241 567
+ 566 2383
+ 51 2384
+ 2382 2385
+ 2381 2384
= 2387 2076
+ 557 1387
+ 571 582
+ 241 2390
+ 2389 2391
= 2392 2081
+ 51 2389
+ 51 2391
+ 2394 2395
= 2396 2231
imp 2393 2397
imp 952 2398
+ 558 1398
+ 585 602
+ 571 2401
+ 2400 2402
= 2403 8
+ 51 2400
+ 51 2402
+ 2405 2406
= 2407 966
imp 2404 2408
imp 952 2409
all 2410
+ 581 1410
+ 605 621
+ 585 2413
+ 2412 2414
= 2415 8
+ 51 2412
+ 51 2414
+ 2417 2418
= 2419 259
imp 2416 2420
imp 971 2421
all 2422
all 2423
+ 1216 1
+ 620 2425
+ 601 2426
+ 2427 96
= 2428 8
+ 51 2427
+ 2430 646
= 2431 259
imp 2429 2432
imp 971 2433
all 2434
all 2435
all 2436
spec 999 2381 1000
spec 2437 2384 2438
spec 2424 1 2439
spec 2411 2076 2440
spec 2399 0 2441
mp 952 2442 1006
+ 1380 2383
= 2444 568
+ 1387 2390
= 2446 583
+ 55 1387
+ 51 2390
+ 2448 2449
= 2450 2125
imp 2447 2451
imp 580 2452
+ 1398 2401
= 2454 8
+ 55 1398
+ 51 2401
+ 2456 2457
= 2458 614
imp 2455 2459
imp 580 2460
all 2461
+ 1410 2413
= 2463 8
+ 55 1410
+ 51 2413
+ 2465 2466
= 2467 259
imp 2464 2468
imp 619 2469
all 2470
all 2471
+ 2426 96
= 2473 8
+ 55 2426
+ 2475 646
= 2476 259
imp 2474 2477
imp 619 2478
all 2479
all 2480
all 2481
spec 662 1380 675
spec 2482 2383 2483
spec 2472 54 2484
spec 2462 568 2485
spec 2453 8 2486
mp 580 2487 681
+ 1173 567
= 2489 567
+ 1180 582
= 2491 582
+ 51 582
+ 1485 2493
= 2494 760
imp 2492 2495
imp 580 2496
+ 1191 602
= 2498 8
+ 51 602
+ 1490 2500
= 2501 614
imp 2499 2502
imp 580 2503
all 2504
+ 1203 621
= 2506 8
+ 51 621
+ 1496 2508
= 2509 259
imp 2507 2510
imp 619 2511
all 2512
all 2513
+ 2425 96
= 2515 8
+ 55 2425
+ 2517 646
= 2518 259
imp 2516 2519
imp 619 2520
all 2521
all 2522
all 2523
spec 662 1173 675
spec 2524 567 2525
spec 2514 54 2526
spec 2505 567 2527
spec 2497 20 2528
mp 580 2529 681
+ 1320 804
= 2531 804
imp 686 2532
imp 686 2533
= 2531 614
imp 1058 2535
imp 686 2536
all 2537
= 2531 259
imp 1058 2539
imp 705 2540
all 2541
all 2542
+ 1320 719
= 2544 259
imp 1069 2545
imp 705 2546
all 2547
all 2548
all 2549
spec 735 1 748
spec 2550 54 2551
spec 2543 54 2552
spec 2538 54 2553
spec 2534 96 2554
mp 686 2555 754
mp 686 2556 754
mp 2490 2530 2557
mp 2445 2488 2558
mp 2388 2443 2559
= 271 2385
= 21 2382
+ 566 2389
= 230 2563
= 280 0
+ 2563 0
= 484 2566
imp 2565 2567
imp 2564 2568
= 308 0
= 507 11
imp 2570 2571
imp 253 2572
all 2573
= 529 8
+ 529 20
= 2576 11
imp 229 2577
imp 2575 2578
all 2579
all 2580
spec 236 21 327
spec 2581 271 2582
spec 2574 2382 2583
spec 2569 2385 2584
= 230 0
+ 1382 1710
+ 1381 1709
= 2588 2381
+ 1388 1714
= 2590 2389
+ 1392 1717
= 2592 2394
imp 2591 2593
imp 952 2594
+ 1399 1722
= 2596 8
+ 1403 1725
= 2598 966
imp 2597 2599
imp 952 2600
all 2601
+ 1411 1731
= 2603 8
+ 1415 1734
= 2605 259
imp 2604 2606
imp 971 2607
all 2608
all 2609
+ 605 2426
+ 2611 96
= 2612 8
+ 51 2611
+ 2614 646
= 2615 259
imp 2613 2616
imp 971 2617
all 2618
all 2619
all 2620
spec 999 1381 1000
spec 2621 1709 2622
spec 2610 1 2623
spec 2602 2381 2624
spec 2595 0 2625
mp 952 2626 1006
+ 1380 1174
= 2628 1380
+ 1387 1181
= 2630 1387
+ 1445 1750
= 2632 2448
imp 2631 2633
imp 686 2634
+ 1398 1192
= 2636 8
+ 1453 1757
= 2638 614
imp 2637 2639
imp 686 2640
all 2641
+ 1410 1204
= 2643 8
+ 1462 1765
= 2645 259
imp 2644 2646
imp 705 2647
all 2648
all 2649
+ 51 2426
+ 2651 719
= 2652 259
imp 2474 2653
imp 705 2654
all 2655
all 2656
all 2657
spec 735 1380 748
spec 2658 1174 2659
spec 2650 54 2660
spec 2642 1380 2661
spec 2635 8 2662
mp 686 2663 754
+ 1173 1173
= 2665 1173
+ 1180 1180
= 2667 1180
+ 1485 1282
= 2669 1485
imp 2668 2670
imp 580 2671
+ 1191 1191
= 2673 8
+ 1490 1289
= 2675 614
imp 2674 2676
imp 580 2677
all 2678
+ 1203 1203
= 2680 8
+ 1496 1297
= 2682 259
imp 2681 2683
imp 619 2684
all 2685
all 2686
spec 2524 1173 2525
spec 2687 54 2688
spec 2679 1173 2689
spec 2672 20 2690
mp 580 2691 681
+ 1320 1320
= 2693 1320
imp 952 2694
imp 952 2695
= 951 8
= 2693 966
imp 2697 2698
imp 952 2699
all 2700
= 2693 259
imp 2697 2702
imp 971 2703
all 2704
all 2705
+ 1320 646
= 2707 259
imp 1069 2708
imp 971 2709
all 2710
all 2711
all 2712
spec 999 1 1000
spec 2713 1 2714
spec 2706 1 2715
spec 2701 1 2716
spec 2696 96 2717
mp 952 2718 1006
mp 952 2719 1006
mp 2666 2692 2720
mp 2629 2664 2721
mp 2589 2627 2722
= 96 1590
+ 1590 0
= 230 2725
imp 229 2726
imp 2724 2727
= 111 8
= 252 11
imp 1524 2730
imp 2729 2731
all 2732
+ 249 20
= 2734 11
imp 229 2735
imp 1096 2736
all 2737
all 2738
spec 236 20 327
spec 2739 8 2740
spec 2733 1382 2741
spec 2728 1710 2742
mp 1520 2743 1649
mp 1816 2744 1863
subst 2586 2587 2382 2723 2745
mp 2562 2585 2746
= 1531 0
+ 1379 881
+ 1378 880
= 2750 2384
+ 1386 890
= 2752 2391
+ 1391 895
= 2754 2395
imp 2753 2755
imp 952 2756
+ 1397 903
= 2758 8
+ 1402 908
= 2760 966
imp 2759 2761
imp 952 2762
all 2763
+ 1409 917
= 2765 8
+ 1414 922
= 2767 259
imp 2766 2768
imp 971 2769
all 2770
all 2771
spec 1433 880 1434
spec 2772 1 2773
spec 2764 2384 2774
spec 2757 0 2775
mp 952 2776 1006
+ 573 879
= 2778 2383
+ 587 889
= 2780 2390
+ 1444 955
= 2782 2449
imp 2781 2783
imp 952 2784
+ 607 902
= 2786 8
+ 1452 963
= 2788 966
imp 2787 2789
imp 952 2790
all 2791
+ 626 916
= 2793 8
+ 1461 974
= 2795 259
imp 2794 2796
imp 971 2797
all 2798
all 2799
spec 1478 879 1479
spec 2800 1 2801
spec 2792 2383 2802
spec 2785 8 2803
mp 952 2804 1006
+ 572 878
= 2806 567
+ 586 888
= 2808 582
+ 761 1012
= 2810 2493
imp 2809 2811
imp 952 2812
+ 606 901
= 2814 8
+ 770 1020
= 2816 966
imp 2815 2817
imp 952 2818
all 2819
+ 625 915
= 2821 8
+ 779 1029
= 2823 259
imp 2822 2824
imp 971 2825
all 2826
all 2827
spec 1806 878 1807
spec 2828 1 2829
spec 2820 567 2830
spec 2813 20 2831
mp 952 2832 1006
+ 805 1053
= 2834 804
imp 580 2835
imp 686 2836
= 2834 614
imp 1325 2838
imp 686 2839
all 2840
= 2834 259
imp 1325 2842
imp 705 2843
all 2844
all 2845
spec 2199 1 2200
spec 2846 54 2847
spec 2841 54 2848
spec 2837 96 2849
mp 686 2850 754
mp 580 2851 681
mp 2807 2833 2852
mp 2779 2805 2853
mp 2751 2777 2854
= 1531 1525
imp 1530 2856
imp 1523 2857
= 249 0
= 663 11
imp 2859 2860
imp 1529 2861
all 2862
spec 1540 96 1541
spec 2863 1379 2864
spec 2858 881 2865
mp 1521 2866 1588
mp 1088 2867 1170
subst 2748 2749 2385 2855 2868
spec 239 96 327
subst 2565 821 2385 2869 2870
mp 2561 2747 2871
subst 2380 2386 2225 2560 2872
mp 2357 2379 2873
mp 1352 2874 1701
subst 2211 2226 2077 2356 2875
mp 2210 2224 2876
subst 2075 2078 563 2209 2877
spec 239 493 327
subst 2072 2073 563 2878 2879
mp 2047 2071 2880
= 1 1175
= 1 1547
imp 2050 2883
spec 245 1 1550
spec 2884 1175 2885
= 1 1174
= 1 242
imp 2050 2888
spec 1559 1 1560
spec 2889 1174 2890
= 1 1173
= 1 1556
imp 2050 2893
spec 1569 1 1570
spec 2894 1173 2895
= 1 1
= 1 1566
imp 2050 2898
spec 1579 1 1580
spec 2899 1 2900
refl 1
law 2902
mp 2897 2901 2903
mp 2892 2896 2904
mp 2887 2891 2905
mp 2882 2886 2906
mp 2046 2881 2907
subst 555 1874 563 2045 2908
subst 555 563 546 1872 2909
mp 552 553 2910
intro 2911
mp 506 550 2912
+ 496 0
= 2914 484
imp 2915 83
all 2916
imp 2917 83
+ 512 0
= 2919 507
imp 2920 83
all 2921
imp 2922 83
+ 507 8
= 518 2924
imp 2925 83
all 2926
imp 2927 83
imp 475 2928
imp 2923 2929
+ 865 0
= 2931 530
imp 2932 83
all 2933
imp 2934 83
+ 867 0
+ 530 8
= 2936 2937
imp 2938 83
all 2939
imp 2940 83
imp 92 2941
imp 2935 2942
all 2943
+ 328 111
+ 638 2945
+ 2946 0
= 2947 96
imp 2948 83
all 2949
imp 2950 83
+ 2946 20
+ 2952 0
= 2953 119
imp 2954 83
all 2955
imp 2956 83
imp 92 2957
imp 2951 2958
all 2959
all 2960
spec 128 545 327
spec 2961 492 2962
spec 2944 9 2963
spec 2930 0 2964
+ 495 0
= 2966 280
imp 2967 83
all 2968
imp 2969 83
= 112 230
imp 2971 83
all 2972
imp 2973 83
= 415 252
imp 2975 83
all 2976
imp 2977 83
+ 511 0
= 2979 8
imp 2980 83
all 2981
imp 2982 83
+ 252 8
= 2919 2984
imp 2985 83
all 2986
imp 2987 83
imp 2983 2988
imp 2978 2989
= 431 529
imp 2991 83
all 2992
imp 2993 83
+ 1103 0
+ 529 8
= 2995 2996
imp 2997 83
all 2998
imp 2999 83
imp 92 3000
imp 2994 3001
all 3002
+ 638 0
= 3004 96
imp 3005 83
all 3006
imp 3007 83
+ 638 20
+ 3009 0
= 3010 119
imp 3011 83
all 3012
imp 3013 83
imp 92 3014
imp 3008 3015
all 3016
all 3017
spec 128 96 327
spec 3018 21 3019
spec 3003 140 3020
spec 2990 271 3021
= 96 21
= 415 8
imp 3024 83
all 3025
imp 3026 83
imp 1530 3027
spec 94 96 327
spec 3028 21 3029
= 0 230
refl 21
law 3032
subst 3031 21 96 327 3033
mp 3023 3030 3034
mp 2974 3022 3035
imp 1091 2983
spec 94 140 327
spec 3037 271 3038
mp 272 3039 327
mp 2970 3036 3040
mp 2918 2965 3041
mp 175 3042 327
mp 502 2913 3043
mp 491 494 3044
intro 3045
mp 224 483 3046
mp 167 471 3047
imp 220 83
spec 226 0 327
spec 225 8 3050
+ 496 20
s 3052
+ 3053 0
= 3054 3052
imp 3055 83
all 3056
imp 3057 83
+ 545 8
spec 152 3059 327
+ 484 9
+ 3061 0
= 3062 3052
imp 3063 83
all 3064
imp 3065 83
= 3054 3061
imp 3067 83
all 3068
imp 3069 83
+ 512 96
s 3071
+ 3072 0
+ 507 139
= 3073 3074
imp 3075 83
all 3076
imp 3077 83
+ 3074 0
= 3079 8
imp 3080 83
all 3081
imp 3082 83
= 3073 8
imp 3084 83
all 3085
imp 3086 83
imp 3083 3087
imp 3078 3088
+ 865 111
s 3090
+ 3091 0
= 3092 20
imp 3093 83
all 3094
imp 3095 83
= 3092 8
imp 3097 83
all 3098
imp 3099 83
imp 92 3100
imp 3096 3101
all 3102
+ 492 156
s 3059
spec 109 3105 327
spec 3103 3104 3106
spec 3089 3059 3107
+ 3105 1
= 3109 3104
spec 3068 1 327
+ 3053 1
= 3112 0
= 0 3061
= 3061 0
+ 55 1378
+ 2225 3116
+ 2076 1378
= 3118 562
+ 2081 1386
= 3120 592
+ 55 1386
+ 2231 3122
= 3123 597
imp 3121 3124
imp 686 3125
+ 2089 1397
= 3127 8
+ 55 1397
+ 2238 3129
= 3130 614
imp 3128 3131
imp 686 3132
all 3133
+ 2098 1409
= 3135 8
+ 55 1409
+ 2246 3137
= 3138 259
imp 3136 3139
imp 705 3140
all 3141
all 3142
spec 2263 1378 2264
spec 3143 54 3144
spec 3134 562 3145
spec 3126 0 3146
mp 686 3147 754
+ 2125 1444
= 3149 692
imp 688 3150
imp 580 3151
+ 2132 1452
= 3153 614
imp 697 3154
imp 580 3155
all 3156
+ 2140 1461
= 3158 259
imp 707 3159
imp 619 3160
all 3161
all 3162
spec 2300 573 2301
spec 3163 54 3164
spec 3157 561 3165
spec 3152 8 3166
mp 580 3167 681
mp 684 3168 846
mp 3119 3148 3169
= 156 3116
= 9 0
= 3061 2360
imp 3172 3173
imp 2359 3174
= 3074 11
imp 853 3176
imp 2364 3177
all 3178
spec 2375 156 2376
spec 3179 2225 3180
spec 3175 3116 3181
mp 2357 3182 2873
= 1707 0
+ 1379 1176
+ 1378 1175
= 3186 1378
+ 1386 1182
= 3188 1386
+ 1391 1186
= 3190 3122
imp 3189 3191
imp 686 3192
+ 1397 1193
= 3194 8
+ 1402 1197
= 3196 614
imp 3195 3197
imp 686 3198
all 3199
+ 1409 1205
= 3201 8
+ 1414 1209
= 3203 259
imp 3202 3204
imp 705 3205
all 3206
all 3207
spec 2114 1175 2115
spec 3208 54 3209
spec 3200 1378 3210
spec 3193 0 3211
mp 686 3212 754
+ 1444 1240
= 3214 1444
imp 1749 3215
imp 952 3216
+ 1452 1247
= 3218 966
imp 1756 3219
imp 952 3220
all 3221
+ 1461 1255
= 3223 259
imp 1764 3224
imp 971 3225
all 3226
all 3227
spec 1478 1174 1479
spec 3228 1 3229
spec 3222 573 3230
spec 3217 8 3231
mp 952 3232 1006
mp 1747 3233 1813
mp 3187 3213 3234
= 1707 1525
imp 88 3236
imp 1523 3237
spec 1540 0 1541
spec 1539 1379 3239
spec 3238 1176 3240
mp 1521 3241 1588
mp 1352 3242 1701
subst 3184 3185 3116 3235 3243
spec 239 0 327
subst 3172 238 3116 3244 3245
mp 3171 3183 3246
subst 3115 3117 563 3170 3247
refl 3104
law 3249
subst 3114 3104 563 3248 3250
= 3105 563
= 3053 2048
= 3112 2051
imp 2050 3254
imp 3253 3255
= 3072 8
+ 3072 1
= 3258 11
imp 2050 3259
imp 3257 3260
all 3261
= 3091 8
+ 3091 20
= 3264 11
imp 229 3265
imp 3263 3266
all 3267
all 3268
spec 236 3105 327
spec 3269 1 3270
spec 3262 563 3271
spec 3256 1873 3272
= 3053 0
+ 54 3059
+ 54 3052
= 3276 0
= 3059 2077
= 3052 0
= 3276 1525
imp 3279 3280
imp 1523 3281
= 3071 0
+ 54 3071
= 3284 11
imp 3283 3285
imp 1529 3286
all 3287
spec 1540 3059 1541
spec 3288 1379 3289
spec 3282 2077 3290
mp 1521 3291 1588
+ 570 1710
+ 569 1709
= 3294 2076
+ 584 1714
= 3296 2081
+ 594 1717
= 3298 2084
imp 3297 3299
imp 580 3300
+ 604 1722
= 3302 8
+ 611 1725
= 3304 614
imp 3303 3305
imp 580 3306
all 3307
+ 623 1731
= 3309 8
+ 630 1734
= 3311 259
imp 3310 3312
imp 619 3313
all 3314
all 3315
spec 653 1709 676
spec 3316 54 3317
spec 3308 2076 3318
spec 3301 0 3319
mp 580 3320 681
+ 689 1750
= 3322 2125
imp 2273 3323
imp 686 3324
+ 698 1757
= 3326 614
imp 2279 3327
imp 686 3328
all 3329
+ 708 1765
= 3331 259
imp 2286 3332
imp 705 3333
all 3334
all 3335
spec 726 1174 749
spec 3336 54 3337
spec 3330 568 3338
spec 3325 8 3339
mp 686 3340 754
mp 2271 3341 2354
mp 3295 3321 3342
= 3052 854
imp 229 3344
imp 852 3345
= 3071 11
imp 1524 3347
imp 858 3348
all 3349
spec 872 8 873
spec 3350 570 3351
spec 3346 1710 3352
mp 850 3353 1705
mp 1816 3354 1863
subst 3279 3293 2077 3343 3355
mp 3278 3292 3356
subst 3277 2078 563 2209 3357
spec 239 3059 327
subst 3274 3275 563 3358 3359
mp 3252 3273 3360
mp 2046 3361 2907
subst 3113 1874 563 2045 3362
subst 3113 563 3104 3251 3363
mp 3110 3111 3364
intro 3365
mp 3070 3108 3366
+ 484 0
= 3368 496
imp 3369 83
all 3370
imp 3371 83
+ 507 0
= 3373 512
imp 3374 83
all 3375
imp 3376 83
+ 512 8
= 3079 3378
imp 3379 83
all 3380
imp 3381 83
imp 175 3382
imp 3377 3383
+ 530 0
= 3385 865
imp 3386 83
all 3387
imp 3388 83
+ 2370 0
+ 865 8
= 3390 3391
imp 3392 83
all 3393
imp 3394 83
imp 92 3395
imp 3389 3396
all 3397
s 638
+ 250 3399
+ 3400 0
= 3401 96
imp 3402 83
all 3403
imp 3404 83
+ 3400 20
+ 3406 0
= 3407 119
imp 3408 83
all 3409
imp 3410 83
imp 92 3411
imp 3405 3412
all 3413
all 3414
spec 128 492 327
spec 3415 545 3416
spec 3398 156 3417
spec 3384 8 3418
= 296 495
imp 3420 83
all 3421
imp 3422 83
+ 230 0
= 3424 111
imp 3425 83
all 3426
imp 3427 83
+ 252 0
= 3429 249
imp 3430 83
all 3431
imp 3432 83
= 315 8
imp 3434 83
all 3435
imp 3436 83
+ 249 8
= 3373 3438
imp 3439 83
all 3440
imp 3441 83
imp 3437 3442
imp 3433 3443
+ 529 0
= 3445 248
imp 3446 83
all 3447
imp 3448 83
+ 2576 0
+ 248 8
= 3450 3451
imp 3452 83
all 3453
imp 3454 83
imp 92 3455
imp 3449 3456
all 3457
+ 250 0
= 3459 96
imp 3460 83
all 3461
imp 3462 83
+ 250 20
+ 3464 0
= 3465 119
imp 3466 83
all 3467
imp 3468 83
imp 92 3469
imp 3463 3470
all 3471
all 3472
spec 128 21 327
spec 3473 96 3474
spec 3458 271 3475
spec 3444 140 3476
= 3429 8
imp 3478 83
all 3479
imp 3480 83
imp 2586 3481
spec 94 21 327
spec 3482 96 3483
mp 270 3484 327
mp 3428 3477 3485
= 271 140
imp 2565 3437
spec 94 271 327
spec 3488 140 3489
= 0 495
refl 140
law 3492
subst 3491 140 271 327 3493
mp 3487 3490 3494
mp 3423 3486 3495
mp 3372 3419 3496
mp 220 3497 327
mp 3066 3367 3498
mp 3058 3060 3499
intro 3500
mp 3049 3051 3501
mp 92 3048 3502
intro 3503
intro 3504
gen 3505
gen 3506
gen 3507
gen 3508
mp 278 469 3509
intro 3510
* 638 8
+ 3512 249
* 248 8
+ 3514 111
+ 3513 3515
= 3516 0
* 250 0
+ 3518 252
+ 638 248
* 3520 8
+ 3521 529
= 3522 0
+ 70 252
* 96 8
+ 3525 529
+ 3525 0
= 3526 3527
refl 3524
law 3529
subst 3528 252 8 327 3530
+ 64 529
= 3522 3532
refl 3519
law 3534
subst 3533 250 20 327 3535
subst 3523 3524 259 3531 3536
* 0 249
* 0 248
+ 96 111
+ 3539 3540
+ 3538 3541
= 0 3522
+ 3538 3539
+ 3544 3540
* 8 248
* 8 638
+ 3546 3547
+ 3548 0
+ 3547 0
+ 3546 3550
= 3549 3551
* 20 638
+ 3553 8
+ 3554 0
+ 3553 11
= 3555 3556
all 3557
spec 26 3538 327
spec 3558 3539 3559
spec 3552 3540 3560
+ 3544 252
+ 3548 529
= 3563 3549
+ 0 249
= 415 3565
spec 18 111 327
spec 3566 96 3567
refl 3562
law 3569
subst 3564 252 3540 3568 3570
+ 0 529
= 3522 3572
= 3521 0
+ 249 248
* 3575 0
+ 248 638
* 3577 8
= 3578 0
+ 256 254
+ 3514 3512
= 3581 0
+ 3538 254
+ 3546 3512
+ 3546 0
= 3584 3585
* 638 0
* 0 638
= 3587 3588
spec 66 248 327
spec 3589 0 3590
refl 3583
law 3592
subst 3586 254 3539 3591 3593
+ 0 3512
= 3581 3595
= 254 3539
spec 66 249 327
spec 3597 0 3598
refl 3580
law 3600
subst 3596 256 3538 3599 3601
subst 3582 3583 3544 3594 3602
* 3577 0
+ 254 3587
= 3604 3605
+ 638 8
* 3607 0
+ 3587 59
= 3608 3609
all 3610
spec 80 249 327
spec 3611 248 3612
spec 3606 0 3613
subst 3579 3580 3544 3603 3614
= 3521 64
+ 0 638
= 3004 3617
spec 18 248 327
spec 3618 249 3619
refl 3518
law 3621
subst 3616 250 3575 3620 3622
subst 3574 3576 3544 3615 3623
subst 3573 3518 3544 3624 3535
subst 3523 3562 3545 3571 3625
subst 3523 3545 3542 3561 3626
subst 3543 3519 3542 3627 3535
+ 3539 111
+ 3538 96
+ 3629 3630
+ 3547 249
+ 3546 111
+ 3632 3633
= 3634 0
+ 3538 3540
+ 3539 3636
+ 3547 3585
= 3638 3551
v n8
* 20 3640
+ 3641 11
+ 3641 0
+ 8 3643
= 3642 3644
all 3645
spec 37 3539 327
spec 3646 3538 3647
spec 3639 3540 3648
+ 111 3630
+ 3539 3650
+ 249 3633
+ 3547 3652
= 3653 3550
= 3652 0
+ 3538 252
+ 3546 529
= 3657 3585
refl 3656
law 3659
subst 3658 252 3540 3568 3660
+ 249 3585
+ 3546 415
= 3662 3663
+ 248 11
+ 8 431
= 3665 3666
all 3667
spec 37 111 327
spec 3668 3538 3669
spec 3664 96 3670
subst 3655 3656 3636 3661 3671
refl 3651
law 3673
subst 3654 3650 3636 3672 3674
+ 3632 0
+ 3547 415
= 3676 3677
+ 3641 8
+ 3679 0
= 3680 3642
all 3681
spec 26 3539 327
spec 3682 111 3683
spec 3678 3630 3684
subst 3635 3651 3637 3675 3685
subst 3635 3637 3542 3649 3686
+ 3629 257
+ 3632 3515
= 3689 3676
+ 0 111
= 3515 3691
refl 257
law 3693
subst 3692 256 3538 3599 3694
refl 3688
law 3696
subst 3690 257 3630 3695 3697
+ 0 3515
= 3516 3699
= 3513 3565
refl 255
law 3702
subst 3701 254 3539 3591 3703
refl 258
law 3705
subst 3700 255 3629 3704 3706
subst 3517 3688 3631 3698 3707
subst 3517 3631 3542 3687 3708
subst 3517 3542 3519 3628 3709
subst 3517 3519 259 3537 3710
intro 3711
intro 3712
gen 3713
gen 3714
gen 3715
gen 3716
gen 3717
gen 3718
gen 3719
mp 269 3511 3720
intro 3721
+ 571 8
= 0 3723
= 3723 0
spec 6 0 327
= 3723 16
refl 242
law 3728
subst 3727 241 1 1142 3729
subst 3725 5 0 3726 3730
subst 3724 242 0 3731 3729
subst 229 0 242 3732 327
intro 3733
gen 3734
gen 3735
gen 3736
mp 247 3722 3737
intro 3738
+ 0 54
spec 18 0 327
spec 17 54 3741
+ 8 54
= 0 3743
= 3743 0
s 2
s 1837
= 3747 156
refl 3746
law 3749
subst 3748 2 0 1659 3750
addS 0 1
law 3752
subst 3745 3746 156 3751 3753
refl 3740
law 3755
subst 3744 3740 156 3754 3756
subst 3172 3740 238 3742 3757
gen 3758
mp 240 3739 3759
intro 3760
= 252 0
+ 8 20
+ 20 96
= 3764 28
refl 3763
law 3766
subst 3765 20 0 327 3767
+ 0 96
= 252 3769
refl 230
law 3771
subst 3770 96 8 327 3772
subst 3762 3763 11 3768 3773
intro 3774
intro 3775
gen 3776
gen 3777
gen 3778
gen 3779
mp 237 3761 3780
intro 3781
imp 167 83
spec 222 0 327
spec 221 8 3784
mp 3783 3785 327
mp 175 327 3786
intro 3787
dne 3788
intro 3789
gen 3790
gen 3791
mp 227 3782 3792
intro 3793
imp 197 83
spec 178 0 327
spec 177 8 3796
imp 105 83
imp 3798 480
spec 169 8 327
spec 3799 0 3800
mp 163 3801 327
mp 167 3797 3802
imp 229 105
spec 94 8 327
spec 3804 0 3805
refl 0
law 3807
subst 197 0 8 327 3808
mp 88 3806 3809
mp 92 327 3810
intro 3811
mp 3795 3803 3812
intro 3813
gen 3814
gen 3815
mp 223 3794 3816
intro 3817
+ 20 54
+ 3819 0
= 3820 3743
imp 3821 83
all 3822
imp 3823 83
+ 355 0
= 3825 21
imp 3826 83
all 3827
imp 3828 83
= 112 20
imp 3830 83
all 3831
imp 3832 83
imp 3829 3833
all 3834
spec 137 8 327
spec 3835 0 3836
spec 135 54 3837
= 140 3743
imp 3839 83
all 3840
imp 3841 83
= 3820 139
imp 3843 83
all 3844
imp 3845 83
+ 96 54
+ 3847 0
= 3848 271
imp 3849 83
all 3850
imp 3851 83
= 3848 8
imp 3853 83
all 3854
imp 3855 83
imp 475 3856
imp 3852 3857
+ 111 54
+ 3859 0
= 3860 20
imp 3861 83
all 3862
imp 3863 83
= 3860 8
imp 3865 83
all 3866
imp 3867 83
imp 92 3868
imp 3864 3869
all 3870
spec 109 3743 327
spec 3871 9 3872
spec 3858 3740 3873
= 3743 9
= 3819 0
imp 3876 3856
spec 94 3743 327
spec 3877 9 3878
= 0 139
= 28 45
spec 18 8 327
spec 3881 54 3882
= 0 3819
s 1603
= 3885 156
refl 3747
law 3887
subst 3886 1837 8 1839 3888
addS 8 1
law 3890
subst 3876 3747 9 3889 3891
refl 3743
law 3893
subst 3884 3743 9 3892 3894
subst 853 3743 1707 3883 3895
refl 9
law 3897
subst 3880 9 1707 3896 3898
subst 3876 1707 9 3899 3883
mp 3875 3879 3900
mp 3846 3874 3901
= 10 3743
imp 3903 83
all 3904
imp 3905 83
= 279 139
imp 3907 83
all 3908
imp 3909 83
imp 175 475
imp 3910 3911
= 296 20
imp 3913 83
all 3914
imp 3915 83
= 296 8
imp 3917 83
all 3918
imp 3919 83
imp 92 3920
imp 3916 3921
all 3922
spec 109 9 327
spec 3923 156 3924
spec 3912 3740 3925
mp 144 3926 327
= 156 3740
imp 3172 175
spec 94 156 327
spec 3929 3740 3930
subst 3744 3740 238 3742 3756
subst 3172 238 3740 3932 3758
mp 3928 3931 3933
mp 3906 3927 3934
mp 3842 3902 3935
mp 3824 3838 3936
intro 3937
gen 3938
gen 3939
mp 216 3818 3940
intro 3941
mp 205 327 327
intro 3943
intro 3944
mp 208 327 3945
intro 3946
dne 3947
mp 204 3948 327
intro 3949
intro 3950
gen 3951
gen 3952
gen 3953
mp 213 3942 3954
intro 3955
mp 188 327 327
intro 3957
intro 3958
mp 195 327 3959
intro 3960
dne 3961
spec 86 8 327
mp 187 3962 3963
= 0 1831
refl 5
law 3966
subst 3965 5 0 3726 3967
subst 88 5 8 3964 3968
intro 3969
gen 3970
gen 3971
mp 200 3956 3972
intro 3973
= 140 20
imp 3975 83
all 3976
imp 3977 83
spec 152 8 327
= 279 20
imp 3980 83
all 3981
imp 3982 83
imp 92 475
imp 3983 3984
spec 3923 0 3924
spec 3985 8 3986
imp 229 83
imp 3988 475
imp 105 3989
spec 178 8 327
spec 3990 0 3991
mp 92 3992 327
mp 171 3993 327
mp 175 3987 3994
mp 167 3995 327
mp 3978 3979 3996
intro 3997
dne 3998
intro 3999
intro 4000
gen 4001
gen 4002
mp 183 3974 4003
intro 4004
spec 161 0 327
mp 155 4006 327
= 296 96
imp 4008 83
all 4009
imp 4010 83
spec 4009 0 327
+ 280 8
= 4013 0
= 0 96
= 0 117
refl 119
law 4017
subst 4016 119 20 327 4018
refl 20
law 4020
subst 4015 20 119 4019 4021
= 4013 112
refl 8
law 4024
subst 352 8 156 327 4025
+ 54 3769
+ 96 156
+ 111 9
= 0 4029
= 4029 0
+ 96 238
+ 111 1707
= 4033 0
+ 54 97
+ 54 355
= 4036 238
= 112 3691
spec 18 96 327
spec 4038 0 4039
refl 4035
law 4041
subst 4037 97 3769 4040 4042
+ 111 238
+ 54 112
= 4044 4045
+ 249 11
+ 8 415
= 4047 4048
all 4049
spec 37 96 327
spec 4050 54 4051
spec 4046 0 4052
subst 4034 4035 4027 4043 4053
= 4029 112
refl 4028
law 4056
subst 4055 156 238 3758 4057
subst 4031 4032 4027 4054 4058
subst 4030 4028 4027 4059 4057
+ 821 0
+ 1531 8
= 4062 0
+ 1531 0
= 4064 4045
+ 1707 0
+ 54 11
= 4066 4067
all 4068
spec 26 54 327
spec 4069 96 4070
spec 4065 0 4071
subst 4063 4035 4027 4043 4072
= 4013 16
spec 4038 54 4039
= 0 3859
= 3859 0
s 1128
+ 111 1
s 4079
= 4080 156
refl 4078
law 4082
subst 4081 1128 96 1130 4083
addS 96 1
law 4085
subst 4077 4078 271 4084 4086
refl 3847
law 4088
subst 4076 3847 271 4087 4089
subst 2565 3847 821 4075 4090
refl 279
law 4092
subst 4074 271 821 4091 4093
subst 4014 4061 4027 4073 4094
subst 4014 4027 4028 4060 4095
subst 4023 156 8 4026 4096
subst 4014 119 20 4022 4097
mp 3980 4012 4098
intro 4099
mp 4011 327 4100
intro 4101
gen 4102
mp 159 4007 4103
intro 4104
dne 4105
mp 3983 327 4106
intro 4107
= 96 97
subst 197 0 1 327 3808
= 0 1128
refl 1603
law 4112
subst 4111 1603 20 1605 4113
subst 4109 1 0 4110 4114
subst 1524 28 8 327 4115
mp 40 327 4116
intro 4117
dne 4118
mp 3983 327 4119
intro 4120
mp 155 4108 4121
intro 4122
dne 4123
mp 3983 327 4124
intro 4125
gen 4126
mp 91 327 4127
intro 4128
dne 4129
intro 4130
intro 4131
gen 4132
gen 4133
mp 179 4005 4134
intro 4135
= 11 139
imp 4137 83
all 4138
imp 4139 83
imp 224 4140
all 4141
imp 169 4142
all 4143
imp 86 83
= 11 1
imp 4146 83
all 4147
imp 4148 83
imp 4145 4149
all 4150
ind 169
spec 86 0 327
mp 86 327 4153
intro 4154
dne 4155
intro 4156
gen 4157
mp 4151 4152 4158
= 28 271
imp 4160 83
all 4161
imp 4162 83
= 11 280
imp 4164 83
all 4165
imp 4166 83
spec 146 0 327
spec 145 20 4168
imp 453 83
= 11 111
imp 4171 83
all 4172
imp 4173 83
imp 4170 4174
spec 4175 0 327
imp 453 449
spec 146 20 327
spec 4177 0 4178
mp 105 4179 327
subst 3920 156 8 4026 4180
mp 3983 327 4181
intro 4182
mp 3798 4176 4183
mp 480 4169 4184
subst 4167 156 8 4026 4185
mp 4163 327 4186
intro 4187
gen 4188
mp 159 4007 4189
intro 4190
dne 4191
mp 4140 327 4192
intro 4193
= 11 271
imp 4195 83
all 4196
imp 4197 83
spec 86 9 327
subst 4198 1 0 4110 4199
mp 4140 327 4200
intro 4201
mp 155 4194 4202
intro 4203
dne 4204
intro 4205
gen 4206
intro 4207
gen 4208
mp 4144 4159 4209
mp 170 4136 4210
intro 4211
= 156 1
imp 4213 83
= 9 156
imp 4215 83
all 4216
imp 4217 83
imp 4214 4218
imp 161 4219
all 4220
imp 2897 83
= 1 156
imp 4223 83
all 4224
imp 4225 83
imp 4222 4226
ind 161
mp 2897 327 2903
intro 4229
dne 4230
intro 4231
mp 4227 4228 4232
= 156 156
spec 4216 0 327
refl 156
law 4236
mp 4234 4235 4237
intro 4238
intro 4239
intro 4240
gen 4241
mp 4221 4233 4242
mp 162 4212 4243
intro 4244
nz 0
law 4246
+ 8 156
= 4248 1837
+ 0 9
= 4250 2
= 9 1
imp 4251 4252
+ 0 139
= 4254 16
= 139 8
imp 4255 4256
all 4257
spec 49 156 327
spec 4258 1 4259
spec 4253 8 4260
+ 20 9
= 4262 0
+ 139 8
= 4264 0
= 0 1603
refl 1837
law 4267
subst 4266 1837 8 1839 4268
subst 4265 8 1837 4269 327
+ 54 16
= 0 4264
+ 1376 8
= 4273 0
+ 54 21
= 4275 238
spec 3881 0 3882
refl 4067
law 4278
subst 4276 11 16 4277 4279
+ 1376 0
+ 54 28
= 4281 4282
spec 4069 8 4070
spec 4283 0 4284
subst 4274 4067 4271 4280 4285
= 4264 16
refl 10
law 4288
subst 4287 9 1707 3896 4289
subst 4265 4066 4271 4286 4290
subst 4272 10 4271 4291 4289
+ 8 238
+ 20 1707
= 4294 0
+ 20 238
= 4296 4282
+ 96 11
+ 8 97
= 4298 4299
all 4300
spec 37 8 327
spec 4301 54 4302
spec 4297 0 4303
subst 4295 4067 4271 4280 4304
= 4262 28
refl 4248
law 4307
subst 4306 156 238 3758 4308
subst 4263 4293 4271 4305 4309
subst 4263 4271 10 4292 4310
subst 4263 10 1837 4270 4311
mp 4249 4261 4312
mp 4213 4247 4313
mp 83 327 4314
intro 4315
gen 4316
mp 150 327 4317
intro 4318
dne 4319
intro 4320
gen 4321
mp 153 4245 4322
intro 4323
spec 3908 0 327
= 495 156
= 0 119
refl 28
law 4328
subst 4327 28 8 327 4329
subst 352 8 28 4330 4025
+ 54 45
s 28
s 119
= 0 4334
= 4334 0
+ 45 54
+ 8 96
+ 4338 54
= 4339 0
+ 0 1376
= 4293 4067
spec 37 0 327
spec 36 54 4343
spec 4342 20 4344
+ 0 3819
+ 8 3847
= 4347 11
= 97 3769
spec 18 20 327
spec 4349 54 4350
refl 4346
law 4352
subst 4348 3819 1376 4351 4353
+ 4338 0
= 4355 4299
spec 26 0 327
spec 25 20 4357
spec 4356 54 4358
subst 4340 4346 4341 4354 4359
subst 4340 4341 4332 4345 4360
s 45
= 0 4339
+ 45 1
s 4364
+ 4338 1
s 4366
= 4367 156
add0 45
law 4369
refl 4365
law 4371
subst 4368 4364 45 4370 4372
addS 45 1
law 4374
subst 4340 4365 4362 4373 4375
refl 4337
law 4377
subst 4363 4337 4362 4376 4378
= 4334 156
spec 4349 0 4350
refl 4333
law 4382
subst 4380 28 45 4381 4383
subst 4336 4362 4337 4379 4384
subst 4336 4337 4332 4361 4385
subst 4335 4333 4332 4386 4383
+ 821 8
= 4388 0
+ 54 119
= 4390 238
refl 4282
law 4392
subst 4391 28 45 4381 4393
= 4061 4035
spec 4069 20 4070
spec 4395 0 4396
subst 4389 4282 4332 4394 4397
= 495 16
= 0 3847
= 3847 0
= 4078 156
refl 3885
law 4403
subst 4402 1603 20 1605 4404
addS 20 1
law 4406
subst 4401 3885 139 4405 4407
refl 3819
law 4409
subst 4400 3819 139 4408 4410
subst 859 3819 1376 4351 4411
subst 4399 139 1376 4412 3493
subst 1091 4281 4332 4398 4413
subst 1091 4332 4333 4387 4414
subst 4326 28 8 4331 4415
mp 141 4325 4416
intro 4417
mp 3910 327 4418
intro 4419
gen 4420
mp 91 327 4421
intro 4422
dne 4423
intro 4424
gen 4425
gen 4426
mp 147 4324 4427
intro 4428
spec 114 0 327
+ 97 8
= 4431 21
= 3825 97
= 355 96
imp 4433 4434
+ 2734 0
= 4436 11
= 2734 8
imp 4437 4438
all 4439
spec 43 97 327
spec 4440 20 4441
spec 4435 8 4442
+ 355 20
= 4444 0
+ 0 4338
+ 117 8
= 0 4447
= 4447 0
+ 20 111
+ 4450 8
= 4451 0
+ 8 3769
spec 4301 0 4302
spec 35 96 4454
+ 20 355
= 4456 28
refl 4299
law 4458
subst 4457 97 3769 4040 4459
+ 4450 0
+ 20 112
= 4461 4462
= 130 4298
all 4464
spec 26 8 327
spec 4465 96 4466
spec 4463 0 4467
subst 4452 4299 4453 4460 4468
subst 4452 4453 4446 4455 4469
= 4447 16
spec 4038 8 4039
refl 130
law 4473
subst 4471 119 4338 4472 4474
subst 4449 4355 4446 4470 4475
subst 4448 130 4446 4476 4474
+ 3769 8
+ 8 111
+ 4479 20
= 4480 0
+ 0 119
+ 8 117
= 4483 11
refl 4482
law 4485
subst 4484 119 4338 4472 4486
+ 4479 0
+ 8 112
= 4488 4489
spec 25 96 4357
spec 4490 8 4491
subst 4481 4482 4446 4487 4492
= 4444 45
refl 4431
law 4495
subst 4494 97 3769 4040 4496
subst 4445 4478 4446 4493 4497
subst 4445 4446 130 4477 4498
subst 4445 130 21 327 4499
mp 4432 4443 4500
mp 98 4430 4501
intro 4502
mp 116 327 4503
intro 4504
gen 4505
mp 133 327 4506
intro 4507
dne 4508
intro 4509
gen 4510
gen 4511
gen 4512
mp 138 4429 4513
intro 4514
+ 249 96
+ 4516 0
= 4517 117
imp 4518 83
all 4519
imp 4520 83
+ 248 111
+ 4522 0
= 4523 4516
imp 4524 83
all 4525
imp 4526 83
+ 4516 11
= 4528 117
spec 4525 11 327
+ 4522 21
= 4531 3769
= 0 249
= 0 1103
refl 3438
law 4535
subst 4534 3438 111 327 4536
refl 111
law 4538
subst 4533 111 3438 4537 4539
= 4531 2995
= 0 355
refl 97
law 4543
subst 4542 97 20 327 4544
subst 4015 20 97 4545 4021
= 4531 0
+ 96 249
+ 8 4548
+ 0 4549
+ 3438 97
+ 1103 355
= 0 4552
= 4552 0
+ 8 249
+ 4555 3769
+ 20 248
+ 4557 4479
= 4558 0
+ 0 4548
+ 8 4560
spec 35 4548 4454
+ 249 3769
+ 8 4563
+ 248 4479
+ 20 4565
= 4566 28
= 4565 0
+ 0 4516
+ 8 4522
= 4570 11
+ 0 248
= 431 4572
spec 18 249 327
spec 4573 96 4574
refl 4569
law 4576
subst 4571 4516 4548 4575 4577
+ 638 11
+ 8 3004
= 4579 4580
all 4581
spec 37 249 327
spec 4582 0 4583
spec 3667 96 4584
subst 4568 4569 4560 4578 4585
refl 4564
law 4587
subst 4567 4563 4560 4586 4588
+ 4557 0
+ 20 431
= 4590 4591
spec 4465 249 4466
spec 4592 3769 4593
subst 4559 4564 4561 4589 4594
subst 4559 4561 4550 4562 4595
+ 4555 97
+ 4557 355
= 4598 4590
refl 4597
law 4600
subst 4599 97 3769 4040 4601
+ 0 355
= 4552 4603
spec 4573 8 4574
refl 4551
law 4606
subst 4604 3438 4555 4605 4607
subst 4554 4597 4556 4602 4608
subst 4554 4556 4550 4596 4609
subst 4553 4551 4550 4610 4607
+ 4548 16
+ 111 248
+ 4613 3763
= 4614 0
+ 0 4555
+ 96 4616
+ 8 4557
+ 111 4618
= 4619 0
+ 96 4555
+ 0 4621
+ 111 4557
+ 8 4623
= 4624 11
+ 111 28
= 4626 4462
spec 4050 8 4051
spec 4627 249 4628
refl 4622
law 4630
subst 4625 4621 4549 4629 4631
+ 111 11
= 4633 4489
spec 4050 0 4051
spec 4634 4555 4635
subst 4620 4622 4550 4632 4636
+ 249 16
+ 96 4638
+ 248 3763
+ 111 4640
= 4641 112
= 4640 0
+ 0 3438
+ 8 1103
= 4645 11
refl 4644
law 4647
subst 4646 3438 4555 4605 4648
spec 3667 8 4584
subst 4643 4644 4616 4649 4650
refl 4639
law 4652
subst 4642 4638 4616 4651 4653
+ 4613 0
+ 111 431
= 4655 4656
+ 3438 0
= 4658 4047
all 4659
spec 26 96 327
spec 4660 249 4661
spec 4657 16 4662
subst 4615 4639 4617 4654 4663
subst 4615 4617 4550 4637 4664
+ 4548 11
+ 4613 21
= 4667 4655
refl 4666
law 4669
subst 4668 11 16 4277 4670
+ 0 21
= 4531 4672
refl 4528
law 4674
subst 4673 4516 4548 4575 4675
subst 4547 4666 4612 4671 4676
subst 4547 4612 4550 4665 4677
subst 4547 4550 4551 4611 4678
subst 4541 97 20 4546 4679
subst 4532 3438 111 4540 4680
mp 4529 4530 4681
intro 4682
mp 4527 327 4683
intro 4684
gen 4685
mp 100 327 4686
intro 4687
dne 4688
mp 4521 327 4689
intro 4690
gen 4691
mp 115 327 4692
intro 4693
dne 4694
intro 4695
intro 4696
gen 4697
gen 4698
gen 4699
gen 4700
mp 129 4515 4701
intro 4702
= 415 96
imp 4704 83
all 4705
imp 4706 83
= 4633 20
spec 4705 11 327
+ 249 21
= 4710 0
= 4710 16
= 0 111
= 0 2734
refl 355
law 4715
subst 4714 355 96 327 4716
refl 96
law 4718
subst 4713 96 355 4717 4719
+ 0 4479
+ 2734 8
= 0 4722
= 4722 0
+ 20 249
+ 4725 8
= 4726 0
+ 8 3691
spec 35 111 4454
+ 20 3438
= 4730 28
spec 3566 0 3567
refl 4489
law 4733
subst 4731 112 3691 4732 4734
+ 4725 0
+ 20 415
= 4736 4737
spec 4465 111 4466
spec 4738 0 4739
subst 4727 4489 4728 4735 4740
subst 4727 4728 4721 4729 4741
= 4722 16
spec 3566 8 3567
refl 3825
law 4745
subst 4743 355 4479 4744 4746
subst 4724 4488 4721 4742 4747
subst 4723 3825 4721 4748 4746
+ 111 16
+ 249 3763
= 4751 0
+ 8 2734
= 4753 11
refl 4603
law 4755
subst 4754 355 4479 4744 4756
spec 3668 0 3669
spec 4049 8 4758
subst 4752 4603 4721 4757 4759
= 4710 415
refl 4633
law 4762
subst 4761 11 16 4277 4763
subst 4711 4750 4721 4760 4764
subst 4711 4721 3825 4749 4765
subst 4712 355 96 4720 4766
subst 4711 97 20 4546 4767
mp 4708 4709 4768
intro 4769
mp 4707 327 4770
intro 4771
gen 4772
mp 100 327 4773
intro 4774
dne 4775
mp 3833 327 4776
intro 4777
gen 4778
mp 100 327 4779
intro 4780
dne 4781
intro 4782
intro 4783
gen 4784
gen 4785
gen 4786
mp 110 4703 4787
intro 4788
= 1837 0
spec 90 1 327
= 1603 0
subst 4792 8 0 327 1839
mp 4790 4791 4793
intro 4794
intro 4795
gen 4796
gen 4797
mp 95 4789 4798
intro 4799
spec 84 0 327
mp 6 4801 3726
intro 4802
gen 4803
mp 87 4800 4804
intro 4805
* 230 8
= 4807 0
* 0 21
* 8 230
= 4810 0
* 0 20
+ 4812 64
* 8 96
* 8 20
+ 4814 4815
= 4816 0
+ 70 64
+ 3525 4815
= 4819 3527
spec 66 0 327
spec 65 8 4821
refl 4818
law 4823
subst 4820 64 59 4822 4824
+ 0 4815
= 4816 4826
spec 65 20 4821
refl 4813
law 4829
subst 4827 4812 70 4828 4830
subst 4817 4818 77 4825 4831
* 8 97
+ 4814 59
= 4833 4834
spec 74 0 327
spec 73 20 4836
spec 4835 8 4837
subst 4811 4813 77 4832 4838
* 230 0
* 0 230
= 4840 4841
spec 66 21 327
spec 4842 0 4843
subst 4808 4809 77 4839 4844
gen 4845
gen 4846
gen 4847
mp 81 4806 4848
intro 4849
* 20 4248
* 20 156
+ 69 4852
= 4851 4853
imp 72 4854
all 4855
* 8 2
* 8 1
+ 59 4858
= 4857 4859
ind 72
* 20 1837
= 4862 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4866 4867
* 20 1
= 0 4869
mul0 8
law 4871
refl 4858
law 4873
subst 4870 4858 1 4872 4874
refl 4865
law 4876
subst 4868 1 4858 4875 4877
= 0 4866
add0 59
law 4880
subst 4879 4865 59 4881 4877
subst 4864 4865 4859 4878 4882
= 4862 70
refl 4857
law 4885
subst 4884 2 0 1659 4886
subst 4863 59 4859 4883 4887
mp 4860 4861 4888
* 96 4262
= 4890 0
* 20 12
s 21
* 96 4893
= 4894 0
+ 68 20
* 96 21
+ 4897 96
= 4898 0
+ 71 20
* 96 20
+ 4901 3525
+ 4902 96
= 4903 0
+ 70 20
+ 69 4905
+ 3525 96
+ 4901 4907
+ 4901 0
= 4908 4909
* 96 9
= 0 4911
mulS 20 0
law 4913
refl 4852
law 4915
subst 4912 4852 4905 4914 4916
refl 4906
law 4918
subst 4910 4905 4852 4917 4919
+ 4902 0
+ 4901 3527
= 4921 4922
* 111 96
+ 4924 8
+ 4925 0
+ 4924 11
= 4926 4927
all 4928
spec 26 69 327
spec 4929 70 4930
spec 4923 20 4931
subst 4904 4906 4853 4920 4932
= 4898 3769
refl 4896
law 4935
subst 4934 68 71 327 4936
subst 4899 4900 4853 4933 4937
mulS 20 11
law 4939
subst 4895 4896 4853 4938 4940
* 96 0
= 4890 4942
addS 8 0
law 4944
refl 4851
law 4946
subst 4943 4248 12 4945 4947
subst 4891 4892 4853 4941 4948
intro 4949
gen 4950
mp 4856 4889 4951
gen 4952
gen 4953
mp 75 4850 4954
intro 4955
* 8 156
* 156 8
= 4957 4958
imp 65 4959
all 4960
* 0 1
= 4962 51
ind 65
= 4858 0
= 0 566
refl 51
law 4967
subst 4966 51 1 1164 4968
mul0 0
law 4970
subst 4965 1 51 4969 4971
mp 4963 4964 4972
* 20 9
= 4974 0
+ 59 8
+ 69 20
= 4977 0
+ 64 8
* 9 20
= 0 4980
spec 62 0 327
spec 61 8 4982
refl 4958
law 4984
subst 4981 4958 4979 4983 4985
= 4977 45
refl 4976
law 4988
subst 4987 59 64 327 4989
subst 4978 4979 4958 4986 4990
mulS 8 0
law 4992
subst 4975 4976 4958 4991 4993
intro 4994
gen 4995
mp 4961 4973 4996
gen 4997
mp 67 4956 4998
intro 4999
* 9 156
+ 4957 156
= 5001 5002
imp 61 5003
all 5004
* 156 1
+ 4962 1
= 5006 5007
ind 61
* 9 1
= 5010 0
+ 4858 1
= 0 5012
add0 4962
law 5014
refl 5007
law 5016
subst 5013 5007 4962 5015 5017
= 0 4858
refl 4962
law 5020
subst 5019 4962 1 4971 5021
subst 2050 4962 5007 5018 5022
mul0 156
law 5024
subst 5011 1 5007 5023 5025
mp 5008 5009 5026
* 139 9
= 5028 0
+ 58 9
* 139 8
+ 5031 139
= 5032 0
+ 60 9
+ 69 8
+ 5035 139
= 5036 0
+ 60 8
s 5038
+ 5035 20
s 5040
= 5041 0
+ 4976 0
s 5043
+ 4977 8
s 5045
= 5046 0
+ 4976 156
+ 4977 9
= 5049 4250
= 0 4974
refl 4957
law 5052
subst 5051 4957 4976 4993 5053
refl 5048
law 5055
subst 5050 4976 4957 5054 5056
= 0 5049
addS 4976 0
law 5059
subst 5058 5048 5044 5060 5056
subst 5047 5048 5002 5057 5061
= 5041 156
+ 5035 0
+ 4867 8
= 5064 5065
+ 4901 8
+ 5067 0
+ 4909 8
= 5068 5069
all 5070
spec 32 59 327
spec 5071 0 5072
spec 5066 8 5073
refl 5039
law 5075
subst 5063 5038 5043 5074 5076
subst 5042 5044 5002 5062 5077
addS 60 8
law 5079
subst 5037 5039 5002 5078 5080
= 5032 4254
refl 5030
law 5083
subst 5082 58 60 327 5084
subst 5033 5034 5002 5081 5085
mulS 9 0
law 5087
subst 5029 5030 5002 5086 5088
intro 5089
gen 5090
mp 5005 5027 5091
gen 5092
mp 63 5000 5093
intro 5094
* 54 156
= 5096 156
imp 56 5097
all 5098
* 54 1
= 5100 1
ind 56
mul0 54
law 5103
mp 5101 5102 5104
* 54 9
= 5106 0
+ 556 54
= 5108 0
s 1053
+ 556 1
s 5111
= 5112 0
s 55
s 556
= 5115 156
refl 5114
law 5117
subst 5116 55 0 327 5118
= 5112 156
add0 55
law 5121
refl 5110
law 5123
subst 5120 1053 55 5122 5124
subst 5113 5114 156 5119 5125
addS 55 1
law 5127
subst 5109 5110 156 5126 5128
mulS 54 0
law 5130
subst 5107 804 156 5129 5131
intro 5132
gen 5133
mp 5099 5105 5134
mp 57 5095 5135
intro 5136
* 1 156
= 5138 1
imp 52 5139
all 5140
* 1 1
= 5142 1
ind 52
mul0 1
law 5145
mp 5143 5144 5146
* 1 9
= 5148 0
+ 566 1
= 5150 0
add0 51
law 5152
subst 5151 51 1 327 5153
mulS 1 0
law 5155
subst 5149 1320 1 5154 5156
intro 5157
gen 5158
mp 5141 5147 5159
mp 53 5137 5160
intro 5161
= 97 28
= 96 20
imp 5163 5164
= 112 11
imp 5166 2729
all 5167
spec 43 20 327
spec 5168 8 5169
spec 5165 0 5170
= 119 0
= 4338 0
spec 17 8 3741
subst 5173 16 11 5174 327
subst 5172 45 11 5175 4381
mp 39 5171 5176
intro 5177
gen 5178
gen 5179
gen 5180
mp 50 5162 5181
intro 5182
+ 20 156
= 5184 4248
imp 5185 40
imp 41 5186
all 5187
= 1837 2
imp 5189 88
ind 41
subst 4792 2 0 1659 327
subst 229 1837 0 5192 4269
intro 5193
mp 5190 5191 5194
= 4333 12
inj 28 11
law 5197
+ 96 9
= 5199 0
subst 5200 4248 12 4945 327
= 0 5199
addS 20 0
law 5203
refl 5184
law 5205
subst 5202 5184 4333 5204 5206
subst 4336 5184 12 5201 5207
mp 5196 5198 5208
mp 39 327 5209
intro 5210
intro 5211
gen 5212
mp 5188 5195 5213
gen 5214
gen 5215
mp 44 5183 5216
intro 5217
+ 96 21
= 5219 0
+ 230 8
= 5221 0
+ 3763 0
+ 3764 0
+ 20 97
= 5224 5225
spec 4465 20 4466
spec 5226 0 5227
= 5221 16
spec 4349 8 4350
refl 22
law 5231
subst 5229 21 3763 5230 5232
subst 5222 5223 34 5228 5233
= 0 5221
+ 96 28
= 3424 5236
= 3825 4633
all 5238
spec 26 20 327
spec 5239 8 5240
spec 5237 0 5241
subst 5235 22 23 5242 5232
subst 5220 22 34 5234 5243
gen 5244
gen 5245
gen 5246
mp 38 5218 5247
intro 5248
+ 20 16
+ 119 20
= 0 5251
spec 5239 0 5240
spec 4464 8 5253
refl 29
law 5255
subst 5252 29 5250 5254 5256
= 5219 97
refl 23
law 5259
subst 5258 11 16 4277 5260
subst 5220 5250 29 5257 5261
subst 5222 23 29 5262 5242
gen 5263
gen 5264
gen 5265
mp 33 5249 5266
intro 5267
+ 21 156
+ 20 4248
= 5269 5270
imp 24 5271
all 5272
+ 11 1
+ 8 2
= 5274 5275
ind 24
+ 21 1
= 5278 0
= 21 28
= 0 1837
refl 2
law 5282
subst 5281 2 0 1659 5283
refl 11
law 5285
subst 5280 0 2 5284 5286
add0 11
law 5288
subst 5279 11 5275 5287 5289
mp 5276 5277 5290
+ 230 9
= 5292 0
s 22
s 5221
= 5295 0
s 23
s 5219
= 5298 0
+ 20 12
+ 96 4893
= 5301 97
= 0 4262
subst 5303 4248 12 4945 4308
refl 5300
law 5305
subst 5302 12 4248 5304 5306
= 0 5301
addS 20 11
law 5309
subst 5308 5300 5297 5310 5306
subst 5299 5300 5270 5307 5311
= 5295 156
refl 5294
law 5314
subst 5313 22 23 327 5315
subst 5296 5297 5270 5312 5316
addS 21 0
law 5318
subst 5293 5294 5270 5317 5319
intro 5320
gen 5321
mp 5273 5291 5322
gen 5323
gen 5324
mp 27 5268 5325
intro 5326
+ 156 8
= 4248 5328
imp 17 5329
all 5330
= 2 5
ind 17
subst 4790 0 5 3968 1659
mp 5332 5333 5334
= 4893 0
s 16
+ 9 20
= 0 5338
spec 14 0 327
spec 13 8 5340
refl 5328
law 5342
subst 5339 5328 5337 5341 5343
= 4893 156
refl 12
law 5346
subst 5345 11 16 327 5347
subst 5336 5337 5328 5344 5348
subst 4263 12 5328 5349 4945
intro 5350
gen 5351
mp 5331 5335 5352
gen 5353
mp 19 5327 5354
intro 5355
+ 9 156
s 4248
= 5357 5358
imp 13 5359
all 5360
+ 156 1
= 5362 3746
ind 13
+ 9 1
= 5365 0
subst 4215 0 2 5284 4237
add0 156
law 5368
subst 5366 156 3746 5367 5369
mp 5363 5364 5370
+ 139 9
= 5372 0
s 10
s 4264
= 5375 0
s 12
s 4893
= 5378 156
refl 5377
law 5380
subst 5379 12 4248 5304 5381
= 5375 156
refl 5374
law 5384
subst 5383 10 12 327 5385
subst 5376 5377 5358 5382 5386
addS 9 0
law 5388
subst 5373 5374 5358 5387 5389
intro 5390
gen 5391
mp 5361 5371 5392
gen 5393
mp 15 5356 5394
intro 5395
+ 1 156
= 5397 156
imp 6 5398
all 5399
ind 6
mp 952 5401 1611
+ 1 9
= 5403 0
s 5
s 1831
= 5406 156
refl 5405
law 5408
subst 5407 5 0 327 5409
addS 1 0
law 5411
subst 5404 5405 156 5410 5412
intro 5413
gen 5414
mp 5400 5402 5415
mp 7 5396 5416
intro 5417
gen 1659
mp 4 5418 5419"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((0 + n5) = (Nat.succ n0)) → False)) → False) → ((0 + n4) = (Nat.succ n0))) → ((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = 0) → False)) → False) → (n4 = 0)) → False)) → False) → (n4 = (Nat.succ n0)))) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → (((Nat.succ n1) + n3) = (Nat.succ n0))) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → False)) → False) → (n3 = n2)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((((∃ n5 : Nat, ((0 + n5) = (Nat.succ n0))) → ((0 + n4) = (Nat.succ n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = 0)) → (n4 = 0))) → (n4 = (Nat.succ n0)))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = 0))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (((Nat.succ n1) + n3) = (Nat.succ n0))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0))) → (n3 = n2))))))))) :=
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
