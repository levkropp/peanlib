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
  peanis_table% "v n5
s 0
v n0
+ 1 2
= 3 1
bot
imp 4 5
all 6
imp 7 5
v n4
s 9
+ 10 2
= 11 10
imp 8 12
z
= 2 14
imp 8 15
imp 16 5
imp 13 17
imp 18 5
imp 19 15
all 20
v n3
s 22
+ 23 2
= 24 10
imp 25 5
all 26
imp 27 5
+ 22 2
= 29 9
imp 30 5
all 31
imp 32 5
v n2
v n1
+ 34 35
= 36 22
imp 33 37
+ 9 2
= 39 22
imp 40 5
all 41
imp 42 5
= 35 14
imp 43 44
imp 45 5
imp 38 46
imp 47 5
= 29 10
imp 49 5
all 50
imp 51 5
+ 34 2
= 53 23
imp 52 54
= 11 22
imp 56 5
all 57
imp 58 5
imp 59 15
imp 60 5
imp 55 61
imp 62 5
s 35
= 2 64
imp 63 65
imp 48 66
imp 28 67
imp 68 5
imp 21 69
imp 70 5
all 71
all 72
all 73
all 74"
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
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 11 9
imp 93 83
all 94
imp 95 83
all 96
= 8 0
= 28 8
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 0
= 107 20
imp 108 83
all 109
imp 110 83
= 107 8
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 0
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 20
+ 127 0
+ 106 8
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
+ 129 0
= 140 21
imp 141 83
all 142
imp 143 83
imp 144 111
all 145
all 146
all 147
s 20
+ 149 0
= 150 9
imp 151 83
all 152
imp 153 83
imp 102 154
all 155
all 156
= 10 8
imp 158 83
all 159
imp 160 83
imp 161 83
all 162
= 0 1
imp 164 83
s 0
= 8 166
imp 167 83
all 168
imp 169 83
imp 165 170
all 171
imp 102 83
= 11 20
imp 174 83
all 175
imp 176 83
imp 173 177
all 178
all 179
imp 98 83
= 150 8
imp 182 83
all 183
imp 184 83
imp 181 185
imp 102 186
all 187
all 188
imp 177 98
imp 102 190
all 191
all 192
= 28 20
imp 194 83
all 195
imp 196 83
imp 197 82
imp 197 164
imp 199 83
imp 198 200
imp 201 83
imp 202 164
all 203
all 204
= 28 106
imp 206 83
all 207
imp 208 83
imp 209 174
imp 111 164
imp 211 83
imp 210 212
imp 213 83
imp 214 210
all 215
all 216
all 217
imp 154 102
all 219
all 220
= 10 20
imp 222 83
all 223
imp 224 83
imp 173 225
all 226
all 227
imp 185 83
imp 229 177
all 230
all 231
= 106 8
= 20 0
+ 106 20
= 235 11
imp 234 236
imp 233 237
all 238
all 239
all 240
all 241
+ 54 0
= 166 243
all 244
* 1 20
+ 246 0
= 8 247
imp 98 248
all 249
all 250
all 251
v n6
v n5
+ 253 254
= 255 20
+ 121 106
= 257 8
* 253 0
+ 259 121
* 254 0
+ 261 106
+ 260 262
+ 70 8
= 263 264
imp 258 265
imp 256 266
all 267
all 268
all 269
all 270
all 271
all 272
all 273
= 21 106
s 106
= 28 276
= 0 9
imp 277 278
imp 275 279
all 280
all 281
all 282
all 283
+ 276 0
s 121
= 285 286
imp 287 83
all 288
imp 289 83
= 107 121
imp 291 83
all 292
imp 293 83
imp 294 275
= 8 1
imp 126 296
imp 297 83
imp 295 298
imp 299 83
= 107 286
imp 301 83
all 302
imp 303 83
imp 304 277
+ 286 0
= 306 106
imp 307 83
all 308
imp 309 83
imp 310 164
imp 311 83
imp 305 312
imp 313 83
imp 314 278
imp 300 315
imp 290 316
s 254
+ 318 0
= 319 318
imp 320 83
all 321
imp 322 83
= 306 286
imp 323 324
imp 323 164
imp 326 83
imp 325 327
imp 328 83
imp 329 164
all 330
hyp
s 253
+ 333 0
= 334 333
imp 335 83
all 336
imp 337 83
imp 338 320
imp 338 164
imp 340 83
imp 339 341
imp 342 83
imp 343 164
spec 204 286 332
spec 344 0 345
mp 329 346 332
intro 347
gen 348
mp 331 332 349
= 235 121
= 0 149
imp 301 352
imp 351 353
+ 121 8
= 355 254
= 122 318
imp 357 278
imp 356 358
all 359
= 21 253
= 28 333
imp 362 278
imp 361 363
all 364
all 365
spec 283 106 332
spec 366 20 367
spec 360 8 368
spec 354 0 369
mp 275 370 332
mp 277 371 332
intro 372
imp 357 83
all 374
imp 375 83
imp 376 301
= 319 121
imp 378 83
all 379
imp 380 83
imp 381 164
imp 382 83
imp 377 383
imp 384 83
imp 385 377
imp 362 83
all 387
imp 388 83
= 11 318
imp 389 390
= 334 20
imp 392 83
all 393
imp 394 83
imp 395 164
imp 396 83
imp 391 397
imp 398 83
imp 399 391
all 400
spec 217 276 332
spec 401 20 402
spec 386 0 403
mp 314 404 332
= 107 276
imp 406 83
all 407
imp 408 83
= 122 286
imp 410 83
all 411
imp 412 83
= 306 8
imp 414 83
all 415
imp 416 83
= 122 8
imp 418 83
all 419
imp 420 83
imp 417 421
imp 413 422
+ 254 0
= 424 20
imp 425 83
all 426
imp 427 83
= 424 8
imp 429 83
all 430
imp 431 83
imp 102 432
imp 428 433
all 434
spec 119 20 332
spec 435 149 436
spec 423 276 437
spec 96 20 332
mp 409 438 439
mp 290 440 332
mp 304 405 441
mp 277 373 442
intro 443
= 122 254
imp 445 83
all 446
imp 447 83
imp 448 291
= 424 121
imp 450 83
all 451
imp 452 83
imp 453 164
imp 454 83
imp 449 455
imp 456 83
imp 457 449
= 28 253
imp 459 83
all 460
imp 461 83
= 11 254
imp 462 463
+ 253 0
= 465 20
imp 466 83
all 467
imp 468 83
imp 469 164
imp 470 83
imp 464 471
imp 472 83
imp 473 464
all 474
spec 217 106 332
spec 475 20 476
spec 458 8 477
mp 300 478 332
= 306 9
imp 480 83
all 481
imp 482 83
imp 483 421
spec 220 20 332
spec 484 106 485
mp 290 486 332
mp 294 479 487
mp 275 444 488
intro 489
intro 490
intro 491
mp 317 350 492
intro 493
gen 494
gen 495
gen 496
gen 497
intro 498
= 11 149
imp 500 83
all 501
imp 502 83
spec 192 0 332
spec 191 9 504
s 149
+ 506 0
= 507 8
imp 508 83
all 509
imp 510 83
imp 511 83
s 276
+ 513 0
= 514 8
imp 515 83
all 516
imp 517 83
imp 518 83
= 11 276
imp 520 83
all 521
imp 522 83
imp 519 523
spec 231 9 332
spec 524 0 525
+ 235 286
+ 527 8
s 528
+ 529 0
= 530 528
imp 531 83
all 532
imp 533 83
+ 21 276
+ 535 0
spec 162 536 332
+ 121 129
+ 538 506
+ 539 0
= 540 528
imp 541 83
all 542
imp 543 83
= 530 539
imp 545 83
all 546
imp 547 83
+ 257 318
+ 549 20
s 550
+ 551 0
+ 254 127
+ 553 513
= 552 554
imp 555 83
all 556
imp 557 83
+ 554 0
= 559 8
imp 560 83
all 561
imp 562 83
= 552 8
imp 564 83
all 565
imp 566 83
imp 563 567
imp 558 568
+ 254 121
+ 570 333
+ 571 106
s 572
+ 573 0
= 574 20
imp 575 83
all 576
imp 577 83
= 574 8
imp 579 83
all 580
imp 581 83
imp 102 582
imp 578 583
all 584
+ 106 28
s 9
+ 586 587
s 536
spec 119 589 332
spec 585 588 590
spec 569 536 591
+ 589 1
= 593 588
spec 546 1 332
+ 529 1
= 596 0
* 54 8
* 54 20
* 54 106
s 54
+ 600 601
+ 599 602
+ 598 603
+ 55 604
= 0 539
= 539 0
* 1 8
+ 600 1
+ 599 609
+ 608 610
+ 55 611
* 1 106
+ 613 601
+ 246 614
+ 598 615
+ 51 616
+ 612 617
+ 611 616
= 619 604
+ 54 1
= 621 54
* 54 121
+ 623 1
+ 600 624
+ 246 625
* 1 121
+ 627 601
+ 613 628
+ 599 629
+ 626 630
+ 623 601
+ 600 632
+ 599 633
= 631 634
+ 55 626
+ 51 630
+ 636 637
+ 55 634
= 638 639
imp 635 640
imp 622 641
* 54 254
+ 643 1
+ 623 644
+ 613 645
* 1 254
+ 647 601
+ 627 648
+ 600 649
+ 646 650
= 651 8
+ 55 646
+ 51 650
+ 653 654
+ 55 8
= 655 656
imp 652 657
imp 622 658
all 659
= 621 20
* 54 253
+ 662 1
+ 643 663
+ 627 664
* 1 253
+ 666 601
+ 647 667
+ 623 668
+ 665 669
= 670 8
+ 55 665
+ 51 669
+ 672 673
= 674 264
imp 671 675
imp 661 676
all 677
all 678
v n7
* 54 680
+ 681 1
+ 662 682
+ 647 683
+ 684 106
= 685 8
+ 55 684
+ 51 106
+ 687 688
= 689 264
imp 686 690
imp 661 691
all 692
all 693
all 694
+ 55 121
+ 696 688
= 697 264
imp 258 698
imp 661 699
all 700
all 701
all 702
all 703
+ 54 254
= 705 20
+ 696 262
= 707 264
imp 258 708
imp 706 709
all 710
all 711
all 712
all 713
all 714
spec 273 54 332
spec 715 1 716
spec 704 611 717
spec 695 616 718
spec 679 54 719
spec 660 604 720
spec 642 0 721
spec 3 54 332
mp 622 722 723
+ 610 615
= 725 603
+ 1 54
= 727 54
+ 625 629
= 729 633
+ 51 625
+ 55 629
+ 731 732
+ 55 633
= 733 734
imp 730 735
imp 728 736
+ 645 649
= 738 8
+ 51 645
+ 55 649
+ 740 741
= 742 656
imp 739 743
imp 728 744
all 745
= 727 20
+ 664 668
= 748 8
+ 51 664
+ 55 668
+ 750 751
= 752 264
imp 749 753
imp 747 754
all 755
all 756
+ 683 106
= 758 8
+ 51 683
+ 55 106
+ 760 761
= 762 264
imp 759 763
imp 747 764
all 765
all 766
all 767
+ 51 121
+ 769 761
= 770 264
imp 258 771
imp 747 772
all 773
all 774
all 775
all 776
+ 1 254
= 778 20
+ 769 262
= 780 264
imp 258 781
imp 779 782
all 783
all 784
all 785
all 786
all 787
spec 273 1 332
spec 788 54 789
spec 777 610 790
spec 768 615 791
spec 757 54 792
spec 746 603 793
spec 737 8 794
spec 6 54 332
mp 728 795 796
+ 609 614
= 798 602
+ 624 628
= 800 632
+ 55 624
+ 51 628
+ 802 803
+ 55 632
= 804 805
imp 801 806
imp 622 807
+ 644 648
= 809 8
+ 55 644
+ 51 648
+ 811 812
= 813 656
imp 810 814
imp 622 815
all 816
+ 663 667
= 818 8
+ 55 663
+ 51 667
+ 820 821
= 822 264
imp 819 823
imp 661 824
all 825
all 826
+ 682 106
= 828 8
+ 55 682
+ 830 688
= 831 264
imp 829 832
imp 661 833
all 834
all 835
all 836
spec 704 609 717
spec 837 614 838
spec 827 54 839
spec 817 602 840
spec 808 20 841
mp 622 842 723
+ 1 601
= 844 601
+ 55 1
+ 51 601
+ 846 847
+ 55 601
= 848 849
imp 845 850
imp 622 851
= 844 8
= 848 656
imp 853 854
imp 622 855
all 856
= 848 264
imp 853 858
imp 661 859
all 860
all 861
+ 1 106
= 863 8
+ 846 688
= 865 264
imp 864 866
imp 661 867
all 868
all 869
all 870
spec 704 1 717
spec 871 601 872
spec 862 54 873
spec 857 601 874
spec 852 106 875
mp 622 876 723
spec 6 601 332
mp 845 877 878
mp 799 843 879
mp 726 797 880
mp 620 724 881
= 587 617
= 586 612
+ 598 626
= 538 885
= 506 0
+ 885 0
= 539 888
imp 887 889
imp 886 890
= 553 8
= 513 0
= 554 11
imp 893 894
imp 892 895
all 896
+ 254 106
+ 253 898
= 899 8
+ 899 20
= 901 11
imp 234 902
imp 900 903
all 904
all 905
spec 241 586 332
spec 906 587 907
spec 897 612 908
spec 891 617 909
= 538 0
+ 246 609
+ 608 912
+ 51 913
+ 613 1
+ 599 915
+ 608 916
+ 55 917
+ 914 918
+ 913 917
= 920 611
+ 613 624
+ 246 922
+ 627 1
+ 600 924
+ 246 925
+ 923 926
= 927 626
+ 51 923
+ 55 926
+ 929 930
= 931 636
imp 928 932
imp 728 933
+ 627 644
+ 613 935
+ 647 1
+ 623 937
+ 613 938
+ 936 939
= 940 8
+ 51 936
+ 55 939
+ 942 943
= 944 656
imp 941 945
imp 728 946
all 947
+ 647 663
+ 627 949
+ 666 1
+ 643 951
+ 627 952
+ 950 953
= 954 8
+ 51 950
+ 55 953
+ 956 957
= 958 264
imp 955 959
imp 747 960
all 961
all 962
+ 666 682
+ 647 964
+ 965 106
= 966 8
+ 51 965
+ 968 761
= 969 264
imp 967 970
imp 747 971
all 972
all 973
all 974
spec 777 913 790
spec 975 917 976
spec 963 54 977
spec 948 611 978
spec 934 0 979
mp 728 980 796
+ 912 916
= 982 610
+ 1 1
= 984 1
+ 922 925
= 986 625
+ 51 922
+ 51 925
+ 988 989
= 990 731
imp 987 991
imp 985 992
+ 935 938
= 994 8
+ 51 935
+ 51 938
+ 996 997
+ 51 8
= 998 999
imp 995 1000
imp 985 1001
all 1002
= 984 20
+ 949 952
= 1005 8
+ 51 949
+ 51 952
+ 1007 1008
= 1009 264
imp 1006 1010
imp 1004 1011
all 1012
all 1013
+ 964 106
= 1015 8
+ 51 964
+ 1017 688
= 1018 264
imp 1016 1019
imp 1004 1020
all 1021
all 1022
all 1023
+ 769 688
= 1025 264
imp 258 1026
imp 1004 1027
all 1028
all 1029
all 1030
all 1031
spec 788 1 789
spec 1032 912 1033
spec 1024 916 1034
spec 1014 1 1035
spec 1003 610 1036
spec 993 8 1037
spec 3 1 332
mp 985 1038 1039
+ 609 915
= 1041 609
+ 624 924
= 1043 624
+ 51 624
+ 55 924
+ 1045 1046
= 1047 802
imp 1044 1048
imp 728 1049
+ 644 937
= 1051 8
+ 51 644
+ 55 937
+ 1053 1054
= 1055 656
imp 1052 1056
imp 728 1057
all 1058
+ 663 951
= 1060 8
+ 51 663
+ 55 951
+ 1062 1063
= 1064 264
imp 1061 1065
imp 747 1066
all 1067
all 1068
+ 51 682
+ 1070 761
= 1071 264
imp 829 1072
imp 747 1073
all 1074
all 1075
all 1076
spec 777 609 790
spec 1077 915 1078
spec 1069 54 1079
spec 1059 609 1080
spec 1050 20 1081
mp 728 1082 796
+ 51 1
+ 846 1084
= 1085 846
imp 985 1086
imp 622 1087
= 984 8
= 1085 656
imp 1089 1090
imp 622 1091
all 1092
= 1085 264
imp 1089 1094
imp 661 1095
all 1096
all 1097
spec 871 1 872
spec 1098 54 1099
spec 1093 1 1100
spec 1088 106 1101
mp 622 1102 723
mp 985 1103 1039
mp 1042 1083 1104
mp 983 1040 1105
mp 921 981 1106
= 28 918
= 106 914
+ 608 923
= 121 1110
= 129 0
+ 1110 0
= 538 1113
imp 1112 1114
imp 1111 1115
= 254 8
= 127 0
= 553 11
imp 1118 1119
imp 1117 1120
all 1121
= 253 8
+ 253 20
= 1124 11
imp 234 1125
imp 1123 1126
all 1127
all 1128
spec 241 106 332
spec 1129 28 1130
spec 1122 914 1131
spec 1116 918 1132
= 0 1110
= 1110 0
spec 6 106 332
+ 1 913
+ 1 923
= 1138 5
= 923 0
+ 1 912
+ 1 922
= 1142 5
= 922 0
+ 1 609
+ 1 624
= 1146 5
= 624 0
+ 106 1
add0 106
law 1150
= 624 2
spec 56 106 332
refl 609
law 1154
subst 1152 600 106 1153 1155
subst 1148 1149 106 1151 1156
refl 1145
law 1158
subst 1147 609 106 1157 1159
+ 0 624
= 922 1161
spec 52 20 332
refl 912
law 1164
subst 1162 246 1 1163 1165
subst 1144 1145 863 1160 1166
subst 1144 863 106 1136 1167
refl 1141
law 1169
subst 1143 912 106 1168 1170
+ 0 922
= 923 1172
spec 52 8 332
refl 913
law 1175
subst 1173 608 1 1174 1176
subst 1140 1141 863 1171 1177
subst 1140 863 106 1136 1178
refl 1137
law 1180
subst 1139 913 106 1179 1181
+ 0 923
= 1110 1183
spec 52 0 332
refl 914
law 1186
subst 1184 51 1 1185 1187
subst 1135 1137 863 1182 1188
subst 1135 863 106 1136 1189
subst 1134 914 106 1190 1187
mp 1109 1133 1191
+ 51 917
+ 246 915
+ 608 1194
+ 55 1195
+ 1193 1196
+ 917 1195
= 1198 917
+ 613 924
+ 246 1200
+ 926 1201
= 1202 926
+ 51 926
+ 55 1201
+ 1204 1205
= 1206 930
imp 1203 1207
imp 728 1208
+ 627 937
+ 613 1210
+ 939 1211
= 1212 8
+ 51 939
+ 55 1211
+ 1214 1215
= 1216 656
imp 1213 1217
imp 728 1218
all 1219
+ 647 951
+ 627 1221
+ 953 1222
= 1223 8
+ 51 953
+ 55 1222
+ 1225 1226
= 1227 264
imp 1224 1228
imp 747 1229
all 1230
all 1231
* 1 680
+ 1233 1
+ 662 1234
+ 647 1235
+ 1236 106
= 1237 8
+ 51 1236
+ 1239 761
= 1240 264
imp 1238 1241
imp 747 1242
all 1243
all 1244
all 1245
spec 777 917 790
spec 1246 1195 1247
spec 1232 54 1248
spec 1220 917 1249
spec 1209 0 1250
mp 728 1251 796
+ 916 1194
= 1253 916
+ 925 1200
= 1255 925
+ 51 1200
+ 989 1257
= 1258 989
imp 1256 1259
imp 985 1260
+ 938 1210
= 1262 8
+ 51 1210
+ 997 1264
= 1265 999
imp 1263 1266
imp 985 1267
all 1268
+ 952 1221
= 1270 8
+ 51 1221
+ 1008 1272
= 1273 264
imp 1271 1274
imp 1004 1275
all 1276
all 1277
+ 1235 106
= 1279 8
+ 51 1235
+ 1281 688
= 1282 264
imp 1280 1283
imp 1004 1284
all 1285
all 1286
all 1287
spec 1032 916 1033
spec 1288 1194 1289
spec 1278 1 1290
spec 1269 916 1291
spec 1261 8 1292
mp 985 1293 1039
+ 915 915
= 1295 915
+ 924 924
= 1297 924
+ 51 924
+ 1046 1299
= 1300 1046
imp 1298 1301
imp 622 1302
+ 937 937
= 1304 8
+ 51 937
+ 1054 1306
= 1307 656
imp 1305 1308
imp 622 1309
all 1310
+ 951 951
= 1312 8
+ 51 951
+ 1063 1314
= 1315 264
imp 1313 1316
imp 661 1317
all 1318
all 1319
+ 1234 106
= 1321 8
+ 55 1234
+ 1323 688
= 1324 264
imp 1322 1325
imp 661 1326
all 1327
all 1328
all 1329
spec 704 915 717
spec 1330 915 1331
spec 1320 54 1332
spec 1311 915 1333
spec 1303 20 1334
mp 622 1335 723
+ 1084 1084
= 1337 1084
imp 985 1338
imp 985 1339
= 1337 999
imp 1089 1341
imp 985 1342
all 1343
= 1337 264
imp 1089 1345
imp 1004 1346
all 1347
all 1348
+ 1084 688
= 1350 264
imp 864 1351
imp 1004 1352
all 1353
all 1354
all 1355
spec 1032 1 1033
spec 1356 1 1357
spec 1349 1 1358
spec 1344 1 1359
spec 1340 106 1360
mp 985 1361 1039
mp 985 1362 1039
mp 1296 1336 1363
mp 1254 1294 1364
mp 1199 1252 1365
= 0 1196
= 20 1193
+ 608 926
= 106 1369
+ 1369 0
= 129 1371
imp 98 1372
imp 1370 1373
= 121 8
= 127 11
imp 234 1376
imp 1375 1377
all 1378
+ 254 20
= 1380 11
imp 234 1381
imp 1117 1382
all 1383
all 1384
spec 241 20 332
spec 1385 0 1386
spec 1379 1193 1387
spec 1374 1196 1388
= 0 1369
= 1369 0
+ 1 20
spec 6 20 332
+ 1 917
+ 1 926
= 1395 5
= 926 0
+ 1 916
+ 1 925
= 1399 5
= 925 0
+ 20 1
add0 20
law 1403
+ 20 915
+ 106 924
= 1406 107
= 924 0
add0 1
law 1409
= 924 2
spec 52 106 332
refl 915
law 1413
subst 1411 613 1 1412 1414
subst 1408 984 1 1410 1415
refl 1405
law 1417
subst 1407 915 1 1416 1418
+ 0 924
= 925 1420
spec 56 20 332
refl 916
law 1423
subst 1421 599 20 1422 1424
subst 1401 1405 1402 1419 1425
subst 1401 1402 20 1404 1426
refl 1398
law 1428
subst 1400 916 20 1427 1429
+ 0 925
= 926 1431
refl 917
law 1433
subst 1432 608 1 1174 1434
subst 1397 1398 1392 1430 1435
subst 1397 1392 20 1393 1436
refl 1394
law 1438
subst 1396 917 20 1437 1439
+ 0 926
= 1369 1441
refl 1193
law 1443
subst 1442 51 1 1185 1444
subst 1391 1394 1392 1440 1445
subst 1391 1392 20 1393 1446
subst 1390 1193 20 1447 1444
mp 1368 1389 1448
+ 598 1201
= 0 1450
= 1450 0
add0 0
law 1453
+ 0 1195
+ 8 1201
= 1456 11
= 1201 0
+ 1 1194
+ 1 1200
= 1460 5
= 1200 0
+ 1 915
+ 1 924
= 1464 5
refl 1463
law 1466
subst 1465 915 1 1416 1467
= 1200 1420
refl 1194
law 1470
subst 1469 246 1 1163 1471
subst 1462 1463 984 1468 1472
subst 1462 984 1 1410 1473
refl 1459
law 1475
subst 1461 1194 1 1474 1476
+ 0 1200
= 1201 1478
refl 1195
law 1480
subst 1479 608 1 1174 1481
subst 1458 1459 984 1477 1482
subst 1458 984 1 1410 1483
refl 1455
law 1485
subst 1457 1195 1 1484 1486
+ 0 1201
= 1450 1488
spec 56 0 332
refl 1196
law 1491
subst 1489 55 0 1490 1492
subst 1452 1455 2 1487 1493
subst 1452 2 0 1454 1494
subst 1451 1196 0 1495 1492
mp 1367 1449 1496
subst 1112 1197 918 1366 1497
mp 1108 1192 1498
subst 911 919 612 1107 1499
mp 884 910 1500
+ 54 9
+ 54 149
= 1503 0
+ 613 54
+ 246 1505
+ 608 1506
+ 51 1507
+ 598 1506
+ 51 1509
+ 1508 1510
+ 1507 1509
= 1512 616
+ 627 54
+ 613 1514
+ 246 1515
+ 599 1515
+ 1516 1517
= 1518 630
+ 51 1516
+ 51 1517
+ 1520 1521
= 1522 637
imp 1519 1523
imp 985 1524
+ 647 54
+ 627 1526
+ 613 1527
+ 600 1527
+ 1528 1529
= 1530 8
+ 51 1528
+ 51 1529
+ 1532 1533
= 1534 999
imp 1531 1535
imp 985 1536
all 1537
+ 666 54
+ 647 1539
+ 627 1540
+ 623 1540
+ 1541 1542
= 1543 8
+ 51 1541
+ 51 1542
+ 1545 1546
= 1547 264
imp 1544 1548
imp 1004 1549
all 1550
all 1551
+ 1233 54
+ 666 1553
+ 647 1554
+ 1555 106
= 1556 8
+ 51 1555
+ 1558 688
= 1559 264
imp 1557 1560
imp 1004 1561
all 1562
all 1563
all 1564
spec 1032 1507 1033
spec 1565 1509 1566
spec 1552 1 1567
spec 1538 616 1568
spec 1525 0 1569
mp 985 1570 1039
+ 1506 1506
= 1572 615
+ 1515 1515
= 1574 629
+ 51 1515
+ 55 1515
+ 1576 1577
= 1578 732
imp 1575 1579
imp 728 1580
+ 1527 1527
= 1582 8
+ 51 1527
+ 55 1527
+ 1584 1585
= 1586 656
imp 1583 1587
imp 728 1588
all 1589
+ 1540 1540
= 1591 8
+ 51 1540
+ 55 1540
+ 1593 1594
= 1595 264
imp 1592 1596
imp 747 1597
all 1598
all 1599
+ 1554 106
= 1601 8
+ 51 1554
+ 1603 761
= 1604 264
imp 1602 1605
imp 747 1606
all 1607
all 1608
all 1609
spec 777 1506 790
spec 1610 1506 1611
spec 1600 54 1612
spec 1590 615 1613
spec 1581 8 1614
mp 728 1615 796
+ 1505 1505
= 1617 614
+ 1514 1514
= 1619 628
+ 51 1514
+ 1621 1621
= 1622 803
imp 1620 1623
imp 985 1624
+ 1526 1526
= 1626 8
+ 51 1526
+ 1628 1628
= 1629 999
imp 1627 1630
imp 985 1631
all 1632
+ 1539 1539
= 1634 8
+ 51 1539
+ 1636 1636
= 1637 264
imp 1635 1638
imp 1004 1639
all 1640
all 1641
+ 1553 106
= 1643 8
+ 51 1553
+ 1645 688
= 1646 264
imp 1644 1647
imp 1004 1648
all 1649
all 1650
all 1651
spec 1032 1505 1033
spec 1652 1505 1653
spec 1642 1 1654
spec 1633 614 1655
spec 1625 20 1656
mp 985 1657 1039
+ 54 54
= 1659 601
+ 51 54
+ 1661 1661
= 1662 847
imp 1660 1663
imp 985 1664
= 1659 8
= 1662 999
imp 1666 1667
imp 985 1668
all 1669
= 1662 264
imp 1666 1671
imp 1004 1672
all 1673
all 1674
+ 54 106
= 1676 8
+ 1661 688
= 1678 264
imp 1677 1679
imp 1004 1680
all 1681
all 1682
all 1683
spec 1032 54 1033
spec 1684 54 1685
spec 1675 1 1686
spec 1670 601 1687
spec 1665 106 1688
mp 985 1689 1039
= 1659 0
s 621
= 1692 166
refl 1692
law 1694
subst 1693 621 54 723 1695
addS 54 1
law 1697
subst 1691 1692 601 1696 1698
mp 1660 1690 1699
mp 1618 1658 1700
mp 1573 1616 1701
mp 1513 1571 1702
= 9 1510
= 54 1508
+ 608 1516
= 54 1706
= 149 0
+ 1706 0
= 1503 1709
imp 1708 1710
imp 1707 1711
= 54 8
= 276 0
+ 54 276
= 1715 11
imp 1714 1716
imp 1713 1717
all 1718
+ 54 20
= 1720 11
imp 234 1721
imp 1713 1722
all 1723
all 1724
spec 241 54 332
spec 1725 9 1726
spec 1719 1508 1727
spec 1712 1510 1728
= 54 1507
= 54 0
+ 608 0
= 54 1732
imp 1731 1733
spec 251 0 332
spec 250 54 1735
spec 1734 1507 1736
= 54 1506
= 54 247
imp 1731 1739
+ 613 0
= 8 1741
imp 98 1742
all 1743
spec 251 8 332
spec 1744 54 1745
spec 1740 1506 1746
= 54 1505
= 54 1741
imp 1731 1749
+ 627 0
= 8 1751
imp 98 1752
all 1753
spec 251 20 332
spec 1754 54 1755
spec 1750 1505 1756
= 54 54
= 54 1751
imp 1731 1759
+ 647 0
= 8 1761
imp 98 1762
all 1763
spec 251 106 332
spec 1764 54 1765
spec 1760 54 1766
refl 54
law 1768
mp 1758 1767 1769
mp 1748 1757 1770
mp 1738 1747 1771
mp 1730 1737 1772
mp 1705 1729 1773
+ 54 8
= 1720 0
+ 598 1194
+ 51 1777
+ 1508 1778
+ 1507 1777
= 1780 1509
+ 599 1200
+ 1516 1782
= 1783 1517
+ 51 1782
+ 1520 1785
= 1786 1521
imp 1784 1787
imp 985 1788
+ 600 1210
+ 1528 1790
= 1791 8
+ 51 1790
+ 1532 1793
= 1794 999
imp 1792 1795
imp 985 1796
all 1797
+ 623 1221
+ 1541 1799
= 1800 8
+ 51 1799
+ 1545 1802
= 1803 264
imp 1801 1804
imp 1004 1805
all 1806
all 1807
spec 1565 1777 1566
spec 1808 1 1809
spec 1798 1509 1810
spec 1789 0 1811
mp 985 1812 1039
+ 1506 1194
= 1814 1506
+ 1515 1200
= 1816 1515
+ 55 1200
+ 1576 1818
= 1819 1577
imp 1817 1820
imp 728 1821
+ 1527 1210
= 1823 8
+ 55 1210
+ 1584 1825
= 1826 656
imp 1824 1827
imp 728 1828
all 1829
+ 1540 1221
= 1831 8
+ 55 1221
+ 1593 1833
= 1834 264
imp 1832 1835
imp 747 1836
all 1837
all 1838
spec 1610 1194 1611
spec 1839 54 1840
spec 1830 1506 1841
spec 1822 8 1842
mp 728 1843 796
+ 1505 915
= 1845 1505
+ 1514 924
= 1847 1514
+ 1621 1299
= 1849 1621
imp 1848 1850
imp 985 1851
+ 1526 937
= 1853 8
+ 1628 1306
= 1855 999
imp 1854 1856
imp 985 1857
all 1858
+ 1539 951
= 1860 8
+ 1636 1314
= 1862 264
imp 1861 1863
imp 1004 1864
all 1865
all 1866
spec 1652 915 1653
spec 1867 1 1868
spec 1859 1505 1869
spec 1852 20 1870
mp 985 1871 1039
+ 1661 1084
= 1873 1661
imp 622 1874
imp 985 1875
= 621 8
= 1873 999
imp 1877 1878
imp 985 1879
all 1880
= 1873 264
imp 1877 1882
imp 1004 1883
all 1884
all 1885
spec 1684 1 1685
spec 1886 1 1887
spec 1881 54 1888
spec 1876 106 1889
mp 985 1890 1039
mp 622 1891 723
mp 1846 1872 1892
mp 1815 1844 1893
mp 1781 1813 1894
= 8 1778
= 1720 1709
imp 234 1897
imp 1707 1898
= 106 0
= 1676 11
imp 1900 1901
imp 1713 1902
all 1903
spec 1725 8 1726
spec 1904 1508 1905
spec 1899 1778 1906
mp 1705 1907 1773
+ 608 1782
= 0 1909
= 1909 0
+ 1 8
spec 6 8 332
+ 1 1777
+ 1 1782
= 1915 5
= 1782 0
+ 8 1
add0 8
law 1919
+ 8 1194
+ 20 1200
= 1922 28
refl 1921
law 1924
subst 1923 1194 1 1474 1925
= 1782 1478
spec 56 8 332
refl 1777
law 1929
subst 1927 598 8 1928 1930
subst 1917 1921 1918 1926 1931
subst 1917 1918 8 1920 1932
refl 1914
law 1934
subst 1916 1777 8 1933 1935
+ 0 1782
= 1909 1937
refl 1778
law 1939
subst 1938 51 1 1185 1940
subst 1911 1914 1912 1936 1941
subst 1911 1912 8 1913 1942
subst 1910 1778 8 1943 1940
mp 1896 1908 1944
subst 1776 1779 1510 1895 1945
spec 244 8 332
subst 1708 1775 1510 1946 1947
mp 1704 1774 1948
subst 1504 1511 617 1703 1949
spec 244 9 332
subst 887 1502 617 1950 1951
mp 883 1501 1952
subst 607 618 605 882 1953
refl 588
law 1955
subst 606 588 605 1954 1956
+ 51 1195
+ 605 1958
+ 604 1195
= 1960 604
+ 634 1201
= 1962 634
+ 51 1201
+ 639 1964
= 1965 639
imp 1963 1966
imp 622 1967
+ 643 601
+ 623 1969
+ 600 1970
+ 1971 1211
= 1972 8
+ 55 1971
+ 51 1211
+ 1974 1975
= 1976 656
imp 1973 1977
imp 622 1978
all 1979
+ 662 601
+ 643 1981
+ 623 1982
+ 1983 1222
= 1984 8
+ 55 1983
+ 51 1222
+ 1986 1987
= 1988 264
imp 1985 1989
imp 661 1990
all 1991
all 1992
+ 681 601
+ 662 1994
+ 643 1995
+ 1996 106
= 1997 8
+ 55 1996
+ 1999 688
= 2000 264
imp 1998 2001
imp 661 2002
all 2003
all 2004
all 2005
spec 704 604 717
spec 2006 1195 2007
spec 1993 54 2008
spec 1980 604 2009
spec 1968 0 2010
mp 622 2011 723
+ 603 1194
= 2013 603
+ 633 1200
= 2015 633
+ 734 1257
= 2017 734
imp 2016 2018
imp 622 2019
+ 1970 1210
= 2021 8
+ 55 1970
+ 2023 1264
= 2024 656
imp 2022 2025
imp 622 2026
all 2027
+ 1982 1221
= 2029 8
+ 55 1982
+ 2031 1272
= 2032 264
imp 2030 2033
imp 661 2034
all 2035
all 2036
+ 1995 106
= 2038 8
+ 55 1995
+ 2040 688
= 2041 264
imp 2039 2042
imp 661 2043
all 2044
all 2045
all 2046
spec 704 603 717
spec 2047 1194 2048
spec 2037 54 2049
spec 2028 603 2050
spec 2020 8 2051
mp 622 2052 723
+ 602 915
= 2054 602
+ 632 924
= 2056 632
+ 805 1299
= 2058 805
imp 2057 2059
imp 622 2060
+ 1969 937
= 2062 8
+ 55 1969
+ 2064 1306
= 2065 656
imp 2063 2066
imp 622 2067
all 2068
+ 1981 951
= 2070 8
+ 55 1981
+ 2072 1314
= 2073 264
imp 2071 2074
imp 661 2075
all 2076
all 2077
+ 1994 106
= 2079 8
+ 55 1994
+ 2081 688
= 2082 264
imp 2080 2083
imp 661 2084
all 2085
all 2086
all 2087
spec 704 602 717
spec 2088 915 2089
spec 2078 54 2090
spec 2069 602 2091
spec 2061 20 2092
mp 622 2093 723
+ 601 1
= 2095 601
+ 849 1084
= 2097 849
imp 2096 2098
imp 622 2099
= 2095 8
= 2097 656
imp 2101 2102
imp 622 2103
all 2104
= 2097 264
imp 2101 2106
imp 661 2107
all 2108
all 2109
+ 601 106
= 2111 8
+ 849 688
= 2113 264
imp 2112 2114
imp 661 2115
all 2116
all 2117
all 2118
spec 704 601 717
spec 2119 1 2120
spec 2110 54 2121
spec 2105 601 2122
spec 2100 106 2123
mp 622 2124 723
spec 3 601 332
mp 2096 2125 2126
mp 2055 2094 2127
mp 2014 2053 2128
mp 1961 2012 2129
= 1 1958
= 589 605
+ 598 634
= 529 2133
= 1 0
+ 2133 0
= 596 2136
imp 2135 2137
imp 2134 2138
= 551 8
+ 551 1
= 2141 11
imp 2135 2142
imp 2140 2143
all 2144
= 573 8
+ 573 20
= 2147 11
imp 234 2148
imp 2146 2149
all 2150
all 2151
spec 241 589 332
spec 2152 1 2153
spec 2145 605 2154
spec 2139 1958 2155
= 529 0
+ 54 536
+ 54 528
= 2159 0
+ 600 54
+ 599 2161
+ 598 2162
+ 55 2163
+ 1508 2164
+ 1507 2163
= 2166 604
+ 623 54
+ 600 2168
+ 599 2169
+ 1516 2170
= 2171 634
+ 55 2170
+ 1520 2173
= 2174 639
imp 2172 2175
imp 728 2176
+ 643 54
+ 623 2178
+ 600 2179
+ 1528 2180
= 2181 8
+ 55 2180
+ 1532 2183
= 2184 656
imp 2182 2185
imp 728 2186
all 2187
+ 662 54
+ 643 2189
+ 623 2190
+ 1541 2191
= 2192 8
+ 55 2191
+ 1545 2194
= 2195 264
imp 2193 2196
imp 747 2197
all 2198
all 2199
+ 1558 761
= 2201 264
imp 1557 2202
imp 747 2203
all 2204
all 2205
all 2206
spec 777 1507 790
spec 2207 2163 2208
spec 2200 54 2209
spec 2188 604 2210
spec 2177 0 2211
mp 728 2212 796
+ 1506 2162
= 2214 603
+ 1515 2169
= 2216 633
+ 55 2169
+ 1576 2218
= 2219 734
imp 2217 2220
imp 728 2221
+ 1527 2179
= 2223 8
+ 55 2179
+ 1584 2225
= 2226 656
imp 2224 2227
imp 728 2228
all 2229
+ 1540 2190
= 2231 8
+ 55 2190
+ 1593 2233
= 2234 264
imp 2232 2235
imp 747 2236
all 2237
all 2238
spec 1610 2162 1611
spec 2239 54 2240
spec 2230 603 2241
spec 2222 8 2242
mp 728 2243 796
+ 1505 2161
= 2245 602
+ 1514 2168
= 2247 632
+ 55 2168
+ 1621 2249
= 2250 805
imp 2248 2251
imp 728 2252
+ 1526 2178
= 2254 8
+ 55 2178
+ 1628 2256
= 2257 656
imp 2255 2258
imp 728 2259
all 2260
+ 1539 2189
= 2262 8
+ 55 2189
+ 1636 2264
= 2265 264
imp 2263 2266
imp 747 2267
all 2268
all 2269
+ 1645 761
= 2271 264
imp 1644 2272
imp 747 2273
all 2274
all 2275
all 2276
spec 777 1505 790
spec 2277 2161 2278
spec 2270 54 2279
spec 2261 602 2280
spec 2253 20 2281
mp 728 2282 796
+ 55 54
+ 1661 2284
= 2285 849
imp 1660 2286
imp 728 2287
= 2285 656
imp 1666 2289
imp 728 2290
all 2291
= 2285 264
imp 1666 2293
imp 747 2294
all 2295
all 2296
+ 1661 761
= 2298 264
imp 1677 2299
imp 747 2300
all 2301
all 2302
all 2303
spec 777 54 790
spec 2304 54 2305
spec 2297 54 2306
spec 2292 601 2307
spec 2288 106 2308
mp 728 2309 796
mp 1660 2310 1699
mp 2246 2283 2311
mp 2215 2244 2312
mp 2167 2213 2313
= 536 2164
= 528 0
= 2159 1709
imp 2316 2317
imp 1707 2318
= 550 0
+ 54 550
= 2321 11
imp 2320 2322
imp 1713 2323
all 2324
spec 1725 536 1726
spec 2325 1508 2326
spec 2319 2164 2327
mp 1705 2328 1773
+ 51 2163
+ 2330 1196
+ 2163 1195
= 2332 2163
+ 2170 1201
= 2334 2170
+ 51 2170
+ 2336 1205
= 2337 2173
imp 2335 2338
imp 728 2339
+ 2180 1211
= 2341 8
+ 51 2180
+ 2343 1215
= 2344 656
imp 2342 2345
imp 728 2346
all 2347
+ 2191 1222
= 2349 8
+ 51 2191
+ 2351 1226
= 2352 264
imp 2350 2353
imp 747 2354
all 2355
all 2356
+ 681 54
+ 662 2358
+ 643 2359
+ 2360 106
= 2361 8
+ 51 2360
+ 2363 761
= 2364 264
imp 2362 2365
imp 747 2366
all 2367
all 2368
all 2369
spec 777 2163 790
spec 2370 1195 2371
spec 2357 54 2372
spec 2348 2163 2373
spec 2340 0 2374
mp 728 2375 796
+ 2162 1194
= 2377 2162
+ 2169 1200
= 2379 2169
+ 2218 1257
= 2381 2218
imp 2380 2382
imp 622 2383
+ 2179 1210
= 2385 8
+ 2225 1264
= 2387 656
imp 2386 2388
imp 622 2389
all 2390
+ 2190 1221
= 2392 8
+ 2233 1272
= 2394 264
imp 2393 2395
imp 661 2396
all 2397
all 2398
+ 2359 106
= 2400 8
+ 55 2359
+ 2402 688
= 2403 264
imp 2401 2404
imp 661 2405
all 2406
all 2407
all 2408
spec 704 2162 717
spec 2409 1194 2410
spec 2399 54 2411
spec 2391 2162 2412
spec 2384 8 2413
mp 622 2414 723
+ 2161 915
= 2416 2161
+ 2168 924
= 2418 2168
+ 2249 1299
= 2420 2249
imp 2419 2421
imp 622 2422
+ 2178 937
= 2424 8
+ 2256 1306
= 2426 656
imp 2425 2427
imp 622 2428
all 2429
+ 2189 951
= 2431 8
+ 2264 1314
= 2433 264
imp 2432 2434
imp 661 2435
all 2436
all 2437
+ 2358 106
= 2439 8
+ 55 2358
+ 2441 688
= 2442 264
imp 2440 2443
imp 661 2444
all 2445
all 2446
all 2447
spec 704 2161 717
spec 2448 915 2449
spec 2438 54 2450
spec 2430 2161 2451
spec 2423 20 2452
mp 622 2453 723
+ 2284 1084
= 2455 2284
imp 622 2456
imp 622 2457
= 2455 656
imp 1877 2459
imp 622 2460
all 2461
= 2455 264
imp 1877 2463
imp 661 2464
all 2465
all 2466
+ 2284 688
= 2468 264
imp 1677 2469
imp 661 2470
all 2471
all 2472
all 2473
spec 704 54 717
spec 2474 1 2475
spec 2467 54 2476
spec 2462 54 2477
spec 2458 106 2478
mp 622 2479 723
mp 622 2480 723
mp 2417 2454 2481
mp 2378 2415 2482
mp 2333 2376 2483
= 535 2330
+ 608 2170
= 527 2486
+ 2486 0
= 528 2488
imp 98 2489
imp 2487 2490
= 549 8
= 550 11
imp 234 2493
imp 2492 2494
all 2495
= 571 8
+ 571 20
= 2498 11
imp 234 2499
imp 2497 2500
all 2501
all 2502
spec 241 535 332
spec 2503 0 2504
spec 2496 2330 2505
spec 2491 1196 2506
= 527 0
+ 598 916
+ 51 2509
+ 246 2161
+ 608 2511
+ 51 2512
+ 2510 2513
+ 2509 2512
= 2515 2163
+ 599 925
+ 613 2168
+ 246 2518
+ 2517 2519
= 2520 2170
+ 51 2517
+ 51 2519
+ 2522 2523
= 2524 2336
imp 2521 2525
imp 985 2526
+ 600 938
+ 627 2178
+ 613 2529
+ 2528 2530
= 2531 8
+ 51 2528
+ 51 2530
+ 2533 2534
= 2535 999
imp 2532 2536
imp 985 2537
all 2538
+ 623 952
+ 647 2189
+ 627 2541
+ 2540 2542
= 2543 8
+ 51 2540
+ 51 2542
+ 2545 2546
= 2547 264
imp 2544 2548
imp 1004 2549
all 2550
all 2551
+ 643 1235
+ 2553 106
= 2554 8
+ 51 2553
+ 2556 688
= 2557 264
imp 2555 2558
imp 1004 2559
all 2560
all 2561
all 2562
spec 1032 2509 1033
spec 2563 2512 2564
spec 2552 1 2565
spec 2539 2163 2566
spec 2527 0 2567
mp 985 2568 1039
+ 916 2511
= 2570 2162
+ 925 2518
= 2572 2169
+ 55 925
+ 51 2518
+ 2574 2575
= 2576 2218
imp 2573 2577
imp 622 2578
+ 938 2529
= 2580 8
+ 55 938
+ 51 2529
+ 2582 2583
= 2584 656
imp 2581 2585
imp 622 2586
all 2587
+ 952 2541
= 2589 8
+ 55 952
+ 51 2541
+ 2591 2592
= 2593 264
imp 2590 2594
imp 661 2595
all 2596
all 2597
+ 55 1235
+ 2599 688
= 2600 264
imp 1280 2601
imp 661 2602
all 2603
all 2604
all 2605
spec 704 916 717
spec 2606 2511 2607
spec 2598 54 2608
spec 2588 2162 2609
spec 2579 8 2610
mp 622 2611 723
+ 915 2161
= 2613 2161
+ 924 2168
= 2615 2168
+ 51 2168
+ 1046 2617
= 2618 2249
imp 2616 2619
imp 622 2620
+ 937 2178
= 2622 8
+ 51 2178
+ 1054 2624
= 2625 656
imp 2623 2626
imp 622 2627
all 2628
+ 951 2189
= 2630 8
+ 51 2189
+ 1063 2632
= 2633 264
imp 2631 2634
imp 661 2635
all 2636
all 2637
spec 1330 2161 1331
spec 2638 54 2639
spec 2629 2161 2640
spec 2621 20 2641
mp 622 2642 723
+ 1084 2284
= 2644 2284
imp 728 2645
imp 728 2646
= 727 8
= 2644 656
imp 2648 2649
imp 728 2650
all 2651
= 2644 264
imp 2648 2653
imp 747 2654
all 2655
all 2656
+ 1084 761
= 2658 264
imp 864 2659
imp 747 2660
all 2661
all 2662
all 2663
spec 777 1 790
spec 2664 54 2665
spec 2657 54 2666
spec 2652 54 2667
spec 2647 106 2668
mp 728 2669 796
mp 728 2670 796
mp 2614 2643 2671
mp 2571 2612 2672
mp 2516 2569 2673
= 276 2513
= 21 2510
+ 608 2517
= 235 2677
= 286 0
+ 2677 0
= 527 2680
imp 2679 2681
imp 2678 2682
= 318 0
= 549 11
imp 2684 2685
imp 258 2686
all 2687
= 570 8
+ 570 20
= 2690 11
imp 234 2691
imp 2689 2692
all 2693
all 2694
spec 241 21 332
spec 2695 276 2696
spec 2688 2510 2697
spec 2683 2513 2698
= 235 0
+ 1193 1778
+ 917 1777
= 2702 2509
+ 926 1782
= 2704 2517
+ 1204 1785
= 2706 2522
imp 2705 2707
imp 985 2708
+ 939 1790
= 2710 8
+ 1214 1793
= 2712 999
imp 2711 2713
imp 985 2714
all 2715
+ 953 1799
= 2717 8
+ 1225 1802
= 2719 264
imp 2718 2720
imp 1004 2721
all 2722
all 2723
+ 1239 688
= 2725 264
imp 1238 2726
imp 1004 2727
all 2728
all 2729
all 2730
spec 1032 917 1033
spec 2731 1777 2732
spec 2724 1 2733
spec 2716 2509 2734
spec 2709 0 2735
mp 985 2736 1039
+ 989 1818
= 2738 2574
imp 1256 2739
imp 728 2740
+ 997 1825
= 2742 656
imp 1263 2743
imp 728 2744
all 2745
+ 1008 1833
= 2747 264
imp 1271 2748
imp 747 2749
all 2750
all 2751
+ 1281 761
= 2753 264
imp 1280 2754
imp 747 2755
all 2756
all 2757
all 2758
spec 777 916 790
spec 2759 1194 2760
spec 2752 54 2761
spec 2746 916 2762
spec 2741 8 2763
mp 728 2764 796
mp 1254 2765 1364
mp 2703 2737 2766
= 235 1371
imp 234 2768
imp 1370 2769
= 257 11
imp 1900 2771
imp 1375 2772
all 2773
spec 1385 8 1386
spec 2774 1193 2775
spec 2770 1778 2776
mp 1368 2777 1448
mp 1896 2778 1944
subst 2700 2701 2510 2767 2779
mp 2676 2699 2780
+ 54 121
= 2782 0
+ 1508 914
+ 1507 913
= 2785 2512
+ 1516 923
= 2787 2519
+ 1520 929
= 2789 2523
imp 2788 2790
imp 985 2791
+ 1528 936
= 2793 8
+ 1532 942
= 2795 999
imp 2794 2796
imp 985 2797
all 2798
+ 1541 950
= 2800 8
+ 1545 956
= 2802 264
imp 2801 2803
imp 1004 2804
all 2805
all 2806
spec 1565 913 1566
spec 2807 1 2808
spec 2799 2512 2809
spec 2792 0 2810
mp 985 2811 1039
+ 1506 912
= 2813 2511
+ 1515 922
= 2815 2518
+ 1576 988
= 2817 2575
imp 2816 2818
imp 985 2819
+ 1527 935
= 2821 8
+ 1584 996
= 2823 999
imp 2822 2824
imp 985 2825
all 2826
+ 1540 949
= 2828 8
+ 1593 1007
= 2830 264
imp 2829 2831
imp 1004 2832
all 2833
all 2834
+ 1603 688
= 2836 264
imp 1602 2837
imp 1004 2838
all 2839
all 2840
all 2841
spec 1032 1506 1033
spec 2842 912 2843
spec 2835 1 2844
spec 2827 2511 2845
spec 2820 8 2846
mp 985 2847 1039
+ 1505 609
= 2849 2161
+ 1514 624
= 2851 2168
+ 1621 1045
= 2853 2617
imp 2852 2854
imp 985 2855
+ 1526 644
= 2857 8
+ 1628 1053
= 2859 999
imp 2858 2860
imp 985 2861
all 2862
+ 1539 663
= 2864 8
+ 1636 1062
= 2866 264
imp 2865 2867
imp 1004 2868
all 2869
all 2870
spec 1652 609 1653
spec 2871 1 2872
spec 2863 2161 2873
spec 2856 20 2874
mp 985 2875 1039
+ 1661 846
= 2877 2284
imp 622 2878
imp 728 2879
= 2877 656
imp 1877 2881
imp 728 2882
all 2883
= 2877 264
imp 1877 2885
imp 747 2886
all 2887
all 2888
spec 2304 1 2305
spec 2889 54 2890
spec 2884 54 2891
spec 2880 106 2892
mp 728 2893 796
mp 622 2894 723
mp 2850 2876 2895
mp 2814 2848 2896
mp 2786 2812 2897
= 121 0
= 2782 1709
imp 2899 2900
imp 1707 2901
= 254 0
= 705 11
imp 2903 2904
imp 1713 2905
all 2906
spec 1725 106 1726
spec 2907 1508 2908
spec 2902 914 2909
mp 1705 2910 1773
mp 1109 2911 1191
subst 2783 2784 2513 2898 2912
spec 244 106 332
subst 2679 1676 2513 2913 2914
mp 2675 2781 2915
subst 2508 2514 2330 2674 2916
mp 2485 2507 2917
mp 1367 2918 1496
subst 2316 2331 2164 2484 2919
mp 2315 2329 2920
subst 2160 2165 605 2314 2921
spec 244 536 332
subst 2157 2158 605 2922 2923
mp 2132 2156 2924
= 1 1195
= 1 1732
imp 2135 2927
spec 250 1 1735
spec 2928 1195 2929
= 1 1194
= 1 247
imp 2135 2932
spec 1744 1 1745
spec 2933 1194 2934
= 1 915
= 1 1741
imp 2135 2937
spec 1754 1 1755
spec 2938 915 2939
= 1 1
= 1 1751
imp 2135 2942
spec 1764 1 1765
spec 2943 1 2944
refl 1
law 2946
mp 2941 2945 2947
mp 2936 2940 2948
mp 2931 2935 2949
mp 2926 2930 2950
mp 2131 2925 2951
subst 597 1959 605 2130 2952
subst 597 605 588 1957 2953
mp 594 595 2954
intro 2955
mp 548 592 2956
+ 538 0
= 2958 527
imp 2959 83
all 2960
imp 2961 83
+ 553 0
= 2963 549
imp 2964 83
all 2965
imp 2966 83
+ 549 8
= 559 2968
imp 2969 83
all 2970
imp 2971 83
imp 518 2972
imp 2967 2973
+ 899 0
= 2975 571
imp 2976 83
all 2977
imp 2978 83
+ 901 0
+ 571 8
= 2980 2981
imp 2982 83
all 2983
imp 2984 83
imp 102 2985
imp 2979 2986
all 2987
+ 253 121
+ 680 2989
+ 2990 0
= 2991 106
imp 2992 83
all 2993
imp 2994 83
+ 2990 20
+ 2996 0
= 2997 129
imp 2998 83
all 2999
imp 3000 83
imp 102 3001
imp 2995 3002
all 3003
all 3004
spec 138 586 332
spec 3005 535 3006
spec 2988 587 3007
spec 2974 0 3008
= 140 286
imp 3010 83
all 3011
imp 3012 83
= 122 235
imp 3014 83
all 3015
imp 3016 83
= 424 257
imp 3018 83
all 3019
imp 3020 83
= 128 8
imp 3022 83
all 3023
imp 3024 83
+ 257 8
= 2963 3026
imp 3027 83
all 3028
imp 3029 83
imp 3025 3030
imp 3021 3031
= 465 570
imp 3033 83
all 3034
imp 3035 83
+ 1124 0
+ 570 8
= 3037 3038
imp 3039 83
all 3040
imp 3041 83
imp 102 3042
imp 3036 3043
all 3044
+ 680 0
= 3046 106
imp 3047 83
all 3048
imp 3049 83
+ 680 20
+ 3051 0
= 3052 129
imp 3053 83
all 3054
imp 3055 83
imp 102 3056
imp 3050 3057
all 3058
all 3059
spec 138 106 332
spec 3060 21 3061
spec 3045 28 3062
spec 3032 276 3063
= 106 21
imp 2899 432
spec 104 106 332
spec 3066 21 3067
= 0 235
refl 21
law 3070
subst 3069 21 106 332 3071
mp 3065 3068 3072
mp 3017 3064 3073
imp 1112 3025
spec 104 28 332
spec 3075 276 3076
mp 277 3077 332
mp 3013 3074 3078
mp 2962 3009 3079
mp 511 3080 332
mp 544 2957 3081
mp 534 537 3082
intro 3083
mp 512 526 3084
mp 503 505 3085
= 10 149
imp 3087 83
all 3088
imp 3089 83
imp 3090 83
spec 231 0 332
spec 230 9 3092
+ 538 149
s 3094
+ 3095 0
= 3096 3094
imp 3097 83
all 3098
imp 3099 83
+ 586 9
spec 162 3101 332
+ 527 9
+ 3103 0
= 3104 3094
imp 3105 83
all 3106
imp 3107 83
= 3096 3103
imp 3109 83
all 3110
imp 3111 83
+ 553 276
s 3113
+ 3114 0
+ 549 149
= 3115 3116
imp 3117 83
all 3118
imp 3119 83
+ 3116 0
= 3121 8
imp 3122 83
all 3123
imp 3124 83
= 3115 8
imp 3126 83
all 3127
imp 3128 83
imp 3125 3129
imp 3120 3130
+ 899 286
s 3132
+ 3133 0
= 3134 20
imp 3135 83
all 3136
imp 3137 83
= 3134 8
imp 3139 83
all 3140
imp 3141 83
imp 102 3142
imp 3138 3143
all 3144
+ 535 166
s 3101
spec 119 3147 332
spec 3145 3146 3148
spec 3131 3101 3149
+ 3147 1
= 3151 3146
spec 3110 1 332
+ 3095 1
= 3154 0
= 0 3103
= 3103 0
+ 55 1507
+ 2330 3158
+ 2163 1507
= 3160 604
+ 2170 1516
= 3162 634
+ 55 1516
+ 2336 3164
= 3165 639
imp 3163 3166
imp 728 3167
+ 2180 1528
= 3169 8
+ 55 1528
+ 2343 3171
= 3172 656
imp 3170 3173
imp 728 3174
all 3175
+ 2191 1541
= 3177 8
+ 55 1541
+ 2351 3179
= 3180 264
imp 3178 3181
imp 747 3182
all 3183
all 3184
spec 2370 1507 2371
spec 3185 54 3186
spec 3176 604 3187
spec 3168 0 3188
mp 728 3189 796
+ 2162 1506
= 3191 603
+ 2169 1515
= 3193 633
+ 2218 1576
= 3195 734
imp 3194 3196
imp 622 3197
+ 2179 1527
= 3199 8
+ 2225 1584
= 3201 656
imp 3200 3202
imp 622 3203
all 3204
+ 2190 1540
= 3206 8
+ 2233 1593
= 3208 264
imp 3207 3209
imp 661 3210
all 3211
all 3212
spec 2409 1506 2410
spec 3213 54 3214
spec 3205 603 3215
spec 3198 8 3216
mp 622 3217 723
+ 2161 1505
= 3219 602
+ 2168 1514
= 3221 632
+ 2249 1621
= 3223 805
imp 3222 3224
imp 622 3225
+ 2178 1526
= 3227 8
+ 2256 1628
= 3229 656
imp 3228 3230
imp 622 3231
all 3232
+ 2189 1539
= 3234 8
+ 2264 1636
= 3236 264
imp 3235 3237
imp 661 3238
all 3239
all 3240
spec 2448 1505 2449
spec 3241 54 3242
spec 3233 602 3243
spec 3226 20 3244
mp 622 3245 723
+ 2284 1661
= 3247 849
imp 1660 3248
imp 622 3249
= 3247 656
imp 1666 3251
imp 622 3252
all 3253
= 3247 264
imp 1666 3255
imp 661 3256
all 3257
all 3258
spec 2474 54 2475
spec 3259 54 3260
spec 3254 601 3261
spec 3250 106 3262
mp 622 3263 723
mp 1660 3264 1699
mp 3220 3246 3265
mp 3192 3218 3266
mp 3161 3190 3267
= 166 3158
= 9 0
= 3103 2488
imp 3270 3271
imp 2487 3272
= 3116 11
imp 1708 3274
imp 2492 3275
all 3276
spec 2503 166 2504
spec 3277 2330 3278
spec 3273 3158 3279
mp 2485 3280 2917
= 1775 0
+ 1508 1196
+ 1507 1195
= 3284 1507
+ 1516 1201
= 3286 1516
+ 1520 1205
= 3288 3164
imp 3287 3289
imp 728 3290
+ 1528 1211
= 3292 8
+ 1532 1215
= 3294 656
imp 3293 3295
imp 728 3296
all 3297
+ 1541 1222
= 3299 8
+ 1545 1226
= 3301 264
imp 3300 3302
imp 747 3303
all 3304
all 3305
spec 2207 1195 2208
spec 3306 54 3307
spec 3298 1507 3308
spec 3291 0 3309
mp 728 3310 796
+ 1576 1257
= 3312 1576
imp 1817 3313
imp 985 3314
+ 1584 1264
= 3316 999
imp 1824 3317
imp 985 3318
all 3319
+ 1593 1272
= 3321 264
imp 1832 3322
imp 1004 3323
all 3324
all 3325
spec 2842 1194 2843
spec 3326 1 3327
spec 3320 1506 3328
spec 3315 8 3329
mp 985 3330 1039
mp 1815 3331 1893
mp 3285 3311 3332
= 1775 1709
imp 98 3334
imp 1707 3335
spec 1725 0 1726
spec 1724 1508 3337
spec 3336 1196 3338
mp 1705 3339 1773
mp 1367 3340 1496
subst 3282 3283 3158 3333 3341
spec 244 0 332
subst 3270 243 3158 3342 3343
mp 3269 3281 3344
subst 3157 3159 605 3268 3345
refl 3146
law 3347
subst 3156 3146 605 3346 3348
= 3147 605
= 3095 2133
= 3154 2136
imp 2135 3352
imp 3351 3353
= 3114 8
+ 3114 1
= 3356 11
imp 2135 3357
imp 3355 3358
all 3359
= 3133 8
+ 3133 20
= 3362 11
imp 234 3363
imp 3361 3364
all 3365
all 3366
spec 241 3147 332
spec 3367 1 3368
spec 3360 605 3369
spec 3354 1958 3370
= 3095 0
+ 54 3101
+ 54 3094
= 3374 0
= 3101 2164
= 3094 0
= 3374 1709
imp 3377 3378
imp 1707 3379
= 3113 0
+ 54 3113
= 3382 11
imp 3381 3383
imp 1713 3384
all 3385
spec 1725 3101 1726
spec 3386 1508 3387
spec 3380 2164 3388
mp 1705 3389 1773
+ 612 1510
+ 611 1509
= 3392 2163
+ 626 1517
= 3394 2170
+ 636 1521
= 3396 2173
imp 3395 3397
imp 622 3398
+ 646 1529
= 3400 8
+ 653 1533
= 3402 656
imp 3401 3403
imp 622 3404
all 3405
+ 665 1542
= 3407 8
+ 672 1546
= 3409 264
imp 3408 3410
imp 661 3411
all 3412
all 3413
spec 695 1509 718
spec 3414 54 3415
spec 3406 2163 3416
spec 3399 0 3417
mp 622 3418 723
+ 610 1506
= 3420 2162
+ 625 1515
= 3422 2169
+ 731 1577
= 3424 2218
imp 3423 3425
imp 728 3426
+ 645 1527
= 3428 8
+ 740 1585
= 3430 656
imp 3429 3431
imp 728 3432
all 3433
+ 664 1540
= 3435 8
+ 750 1594
= 3437 264
imp 3436 3438
imp 747 3439
all 3440
all 3441
spec 768 1506 791
spec 3442 54 3443
spec 3434 2162 3444
spec 3427 8 3445
mp 728 3446 796
+ 609 1505
= 3448 2161
+ 624 1514
= 3450 2168
+ 802 1621
= 3452 2249
imp 3451 3453
imp 622 3454
+ 644 1526
= 3456 8
+ 811 1628
= 3458 656
imp 3457 3459
imp 622 3460
all 3461
+ 663 1539
= 3463 8
+ 820 1636
= 3465 264
imp 3464 3466
imp 661 3467
all 3468
all 3469
spec 837 1505 838
spec 3470 54 3471
spec 3462 2161 3472
spec 3455 20 3473
mp 622 3474 723
+ 846 1661
= 3476 2284
imp 728 3477
imp 622 3478
= 3476 656
imp 2648 3480
imp 622 3481
all 3482
= 3476 264
imp 2648 3484
imp 661 3485
all 3486
all 3487
spec 871 54 872
spec 3488 54 3489
spec 3483 54 3490
spec 3479 106 3491
mp 622 3492 723
mp 728 3493 796
mp 3449 3475 3494
mp 3421 3447 3495
mp 3393 3419 3496
= 3094 888
imp 1708 3498
imp 886 3499
= 3113 11
imp 1714 3501
imp 892 3502
all 3503
spec 906 9 907
spec 3504 612 3505
spec 3500 1510 3506
mp 884 3507 1500
mp 1704 3508 1948
subst 3377 3391 2164 3497 3509
mp 3376 3390 3510
subst 3375 2165 605 2314 3511
spec 244 3101 332
subst 3372 3373 605 3512 3513
mp 3350 3371 3514
mp 2131 3515 2951
subst 3155 1959 605 2130 3516
subst 3155 605 3146 3349 3517
mp 3152 3153 3518
intro 3519
mp 3112 3150 3520
+ 527 0
= 3522 538
imp 3523 83
all 3524
imp 3525 83
+ 549 0
= 3527 553
imp 3528 83
all 3529
imp 3530 83
+ 553 8
= 3121 3532
imp 3533 83
all 3534
imp 3535 83
imp 185 3536
imp 3531 3537
+ 571 0
= 3539 899
imp 3540 83
all 3541
imp 3542 83
+ 2498 0
+ 899 8
= 3544 3545
imp 3546 83
all 3547
imp 3548 83
imp 102 3549
imp 3543 3550
all 3551
s 680
+ 255 3553
+ 3554 0
= 3555 106
imp 3556 83
all 3557
imp 3558 83
+ 3554 20
+ 3560 0
= 3561 129
imp 3562 83
all 3563
imp 3564 83
imp 102 3565
imp 3559 3566
all 3567
all 3568
spec 138 535 332
spec 3569 586 3570
spec 3552 166 3571
spec 3538 9 3572
= 306 129
imp 3574 83
all 3575
imp 3576 83
+ 235 0
= 3578 121
imp 3579 83
all 3580
imp 3581 83
+ 257 0
= 3583 254
imp 3584 83
all 3585
imp 3586 83
= 319 8
imp 3588 83
all 3589
imp 3590 83
+ 254 8
= 3527 3592
imp 3593 83
all 3594
imp 3595 83
imp 3591 3596
imp 3587 3597
+ 570 0
= 3599 253
imp 3600 83
all 3601
imp 3602 83
+ 2690 0
+ 253 8
= 3604 3605
imp 3606 83
all 3607
imp 3608 83
imp 102 3609
imp 3603 3610
all 3611
+ 255 0
= 3613 106
imp 3614 83
all 3615
imp 3616 83
+ 255 20
+ 3618 0
= 3619 129
imp 3620 83
all 3621
imp 3622 83
imp 102 3623
imp 3617 3624
all 3625
all 3626
spec 138 21 332
spec 3627 106 3628
spec 3612 276 3629
spec 3598 28 3630
= 3583 8
imp 3632 83
all 3633
imp 3634 83
imp 2700 3635
spec 104 21 332
spec 3636 106 3637
mp 275 3638 332
mp 3582 3631 3639
= 276 28
imp 2679 3591
spec 104 276 332
spec 3642 28 3643
= 0 129
refl 28
law 3646
subst 3645 28 276 332 3647
mp 3641 3644 3648
mp 3577 3640 3649
mp 3526 3573 3650
mp 3090 3651 332
mp 3108 3521 3652
mp 3100 3102 3653
intro 3654
mp 3091 3093 3655
mp 185 3086 3656
intro 3657
intro 3658
gen 3659
gen 3660
gen 3661
gen 3662
mp 284 499 3663
intro 3664
* 680 8
+ 3666 254
* 253 8
+ 3668 121
+ 3667 3669
= 3670 0
* 255 0
+ 3672 257
+ 680 253
* 3674 8
+ 3675 570
= 3676 0
+ 70 257
* 106 8
+ 3679 570
+ 3679 0
= 3680 3681
refl 3678
law 3683
subst 3682 257 8 332 3684
+ 64 570
= 3676 3686
refl 3673
law 3688
subst 3687 255 20 332 3689
subst 3677 3678 264 3685 3690
* 0 254
* 0 253
+ 106 121
+ 3693 3694
+ 3692 3695
= 0 3676
+ 3692 3693
+ 3698 3694
* 8 253
* 8 680
+ 3700 3701
+ 3702 0
+ 3701 0
+ 3700 3704
= 3703 3705
* 20 680
+ 3707 8
+ 3708 0
+ 3707 11
= 3709 3710
all 3711
spec 26 3692 332
spec 3712 3693 3713
spec 3706 3694 3714
+ 3698 257
+ 3702 570
= 3717 3703
+ 0 254
= 424 3719
spec 18 121 332
spec 3720 106 3721
refl 3716
law 3723
subst 3718 257 3694 3722 3724
+ 0 570
= 3676 3726
= 3675 0
+ 254 253
* 3729 0
+ 253 680
* 3731 8
= 3732 0
+ 261 259
+ 3668 3666
= 3735 0
+ 3692 259
+ 3700 3666
+ 3700 0
= 3738 3739
* 680 0
* 0 680
= 3741 3742
spec 66 253 332
spec 3743 0 3744
refl 3737
law 3746
subst 3740 259 3693 3745 3747
+ 0 3666
= 3735 3749
= 259 3693
spec 66 254 332
spec 3751 0 3752
refl 3734
law 3754
subst 3750 261 3692 3753 3755
subst 3736 3737 3698 3748 3756
* 3731 0
+ 259 3741
= 3758 3759
+ 680 8
* 3761 0
+ 3741 59
= 3762 3763
all 3764
spec 80 254 332
spec 3765 253 3766
spec 3760 0 3767
subst 3733 3734 3698 3757 3768
= 3675 64
+ 0 680
= 3046 3771
spec 18 253 332
spec 3772 254 3773
refl 3672
law 3775
subst 3770 255 3729 3774 3776
subst 3728 3730 3698 3769 3777
subst 3727 3672 3698 3778 3689
subst 3677 3716 3699 3725 3779
subst 3677 3699 3696 3715 3780
subst 3697 3673 3696 3781 3689
+ 3693 121
+ 3692 106
+ 3783 3784
+ 3701 254
+ 3700 121
+ 3786 3787
= 3788 0
+ 3692 3694
+ 3693 3790
+ 3701 3739
= 3792 3705
v n8
* 20 3794
+ 3795 11
+ 3795 0
+ 8 3797
= 3796 3798
all 3799
spec 37 3693 332
spec 3800 3692 3801
spec 3793 3694 3802
+ 121 3784
+ 3693 3804
+ 254 3787
+ 3701 3806
= 3807 3704
= 3806 0
+ 3692 257
+ 3700 570
= 3811 3739
refl 3810
law 3813
subst 3812 257 3694 3722 3814
+ 254 3739
+ 3700 424
= 3816 3817
+ 253 11
+ 8 465
= 3819 3820
all 3821
spec 37 121 332
spec 3822 3692 3823
spec 3818 106 3824
subst 3809 3810 3790 3815 3825
refl 3805
law 3827
subst 3808 3804 3790 3826 3828
+ 3786 0
+ 3701 424
= 3830 3831
+ 3795 8
+ 3833 0
= 3834 3796
all 3835
spec 26 3693 332
spec 3836 121 3837
spec 3832 3784 3838
subst 3789 3805 3791 3829 3839
subst 3789 3791 3696 3803 3840
+ 3783 262
+ 3786 3669
= 3843 3830
+ 0 121
= 3669 3845
refl 262
law 3847
subst 3846 261 3692 3753 3848
refl 3842
law 3850
subst 3844 262 3784 3849 3851
+ 0 3669
= 3670 3853
= 3667 3719
refl 260
law 3856
subst 3855 259 3693 3745 3857
refl 263
law 3859
subst 3854 260 3783 3858 3860
subst 3671 3842 3785 3852 3861
subst 3671 3785 3696 3841 3862
subst 3671 3696 3673 3782 3863
subst 3671 3673 264 3691 3864
intro 3865
intro 3866
gen 3867
gen 3868
gen 3869
gen 3870
gen 3871
gen 3872
gen 3873
mp 274 3665 3874
intro 3875
+ 613 8
= 0 3877
= 3877 0
spec 6 0 332
= 3877 16
refl 247
law 3882
subst 3881 246 1 1163 3883
subst 3879 5 0 3880 3884
subst 3878 247 0 3885 3883
subst 234 0 247 3886 332
intro 3887
gen 3888
gen 3889
gen 3890
mp 252 3876 3891
intro 3892
+ 0 54
spec 18 0 332
spec 17 54 3895
+ 8 54
= 0 3897
= 3897 0
s 2
s 1918
= 3901 166
refl 3900
law 3903
subst 3902 2 0 1454 3904
addS 0 1
law 3906
subst 3899 3900 166 3905 3907
refl 3894
law 3909
subst 3898 3894 166 3908 3910
subst 3270 3894 243 3896 3911
gen 3912
mp 245 3893 3913
intro 3914
= 257 0
+ 8 20
+ 20 106
= 3918 28
refl 3917
law 3920
subst 3919 20 0 332 3921
+ 0 106
= 257 3923
refl 235
law 3925
subst 3924 106 8 332 3926
subst 3916 3917 11 3922 3927
intro 3928
intro 3929
gen 3930
gen 3931
gen 3932
gen 3933
mp 242 3915 3934
intro 3935
imp 177 83
spec 227 0 332
spec 226 8 3938
mp 3937 3939 332
mp 185 332 3940
intro 3941
dne 3942
intro 3943
gen 3944
gen 3945
mp 232 3936 3946
intro 3947
= 0 8
imp 3949 83
spec 188 0 332
spec 187 8 3951
imp 115 83
= 11 106
imp 3954 83
all 3955
imp 3956 83
imp 3953 3957
spec 179 8 332
spec 3958 0 3959
mp 173 3960 332
mp 177 3952 3961
imp 234 115
spec 104 8 332
spec 3963 0 3964
refl 0
law 3966
subst 3949 0 8 332 3967
mp 98 3965 3968
mp 102 332 3969
intro 3970
mp 3950 3962 3971
intro 3972
gen 3973
gen 3974
mp 228 3948 3975
intro 3976
+ 20 54
+ 3978 0
= 3979 3897
imp 3980 83
all 3981
imp 3982 83
+ 355 0
= 3984 21
imp 3985 83
all 3986
imp 3987 83
= 122 20
imp 3989 83
all 3990
imp 3991 83
imp 3988 3992
all 3993
spec 147 8 332
spec 3994 0 3995
spec 145 54 3996
= 150 3897
imp 3998 83
all 3999
imp 4000 83
= 3979 149
imp 4002 83
all 4003
imp 4004 83
+ 106 54
+ 4006 0
= 4007 276
imp 4008 83
all 4009
imp 4010 83
= 285 8
imp 4012 83
all 4013
imp 4014 83
= 4007 8
imp 4016 83
all 4017
imp 4018 83
imp 4015 4019
imp 4011 4020
+ 121 54
+ 4022 0
= 4023 20
imp 4024 83
all 4025
imp 4026 83
= 4023 8
imp 4028 83
all 4029
imp 4030 83
imp 102 4031
imp 4027 4032
all 4033
spec 119 3897 332
spec 4034 9 4035
spec 4021 3894 4036
= 3897 9
= 3978 0
imp 4039 4019
spec 104 3897 332
spec 4040 9 4041
= 28 45
spec 18 8 332
spec 4043 54 4044
= 0 3978
s 1402
= 4047 166
refl 3901
law 4049
subst 4048 1918 8 1920 4050
addS 8 1
law 4052
subst 4039 3901 9 4051 4053
refl 3897
law 4055
subst 4046 3897 9 4054 4056
subst 1708 3897 1775 4045 4057
refl 9
law 4059
subst 352 9 1775 4058 4060
subst 4039 1775 9 4061 4045
mp 4038 4042 4062
mp 4005 4037 4063
= 10 3897
imp 4065 83
all 4066
imp 4067 83
= 285 149
imp 4069 83
all 4070
imp 4071 83
imp 185 4015
imp 4072 4073
= 306 20
imp 4075 83
all 4076
imp 4077 83
imp 102 417
imp 4078 4079
all 4080
spec 119 9 332
spec 4081 166 4082
spec 4074 3894 4083
mp 154 4084 332
= 166 3894
imp 3270 185
spec 104 166 332
spec 4087 3894 4088
subst 3898 3894 243 3896 3910
subst 3270 243 3894 4090 3912
mp 4086 4089 4091
mp 4068 4085 4092
mp 4001 4064 4093
mp 3983 3997 4094
intro 4095
gen 4096
gen 4097
mp 221 3977 4098
intro 4099
mp 210 332 332
intro 4101
intro 4102
mp 213 332 4103
intro 4104
dne 4105
mp 209 4106 332
intro 4107
intro 4108
gen 4109
gen 4110
gen 4111
mp 218 4100 4112
intro 4113
mp 199 332 332
intro 4115
intro 4116
mp 201 332 4117
intro 4118
dne 4119
spec 86 8 332
mp 197 4120 4121
intro 4122
gen 4123
gen 4124
mp 205 4114 4125
intro 4126
= 150 20
imp 4128 83
all 4129
imp 4130 83
spec 162 8 332
= 285 20
imp 4133 83
all 4134
imp 4135 83
imp 102 4015
imp 4136 4137
spec 4081 0 4082
spec 4138 8 4139
imp 234 83
imp 4141 4015
imp 115 4142
spec 188 8 332
spec 4143 0 4144
mp 102 4145 332
mp 181 4146 332
mp 185 4140 4147
mp 177 4148 332
mp 4131 4132 4149
intro 4150
dne 4151
intro 4152
intro 4153
gen 4154
gen 4155
mp 193 4127 4156
intro 4157
spec 171 0 332
mp 165 4159 332
spec 308 0 332
+ 286 8
= 4162 0
= 0 106
= 0 127
refl 129
law 4166
subst 4165 129 20 332 4167
refl 20
law 4169
subst 4164 20 129 4168 4170
= 4162 122
= 0 20
refl 8
law 4174
subst 4173 8 166 332 4175
+ 54 3923
+ 106 166
+ 121 9
= 0 4179
= 4179 0
+ 106 243
+ 121 1775
= 4183 0
+ 54 107
+ 54 355
= 4186 243
= 122 3845
spec 18 106 332
spec 4188 0 4189
refl 4185
law 4191
subst 4187 107 3923 4190 4192
+ 121 243
+ 54 122
= 4194 4195
+ 254 11
+ 8 424
= 4197 4198
all 4199
spec 37 106 332
spec 4200 54 4201
spec 4196 0 4202
subst 4184 4185 4177 4193 4203
= 4179 122
refl 4178
law 4206
subst 4205 166 243 3912 4207
subst 4181 4182 4177 4204 4208
subst 4180 4178 4177 4209 4207
+ 1676 0
+ 2782 8
= 4212 0
+ 2782 0
= 4214 4195
+ 1775 0
+ 54 11
= 4216 4217
all 4218
spec 26 54 332
spec 4219 106 4220
spec 4215 0 4221
subst 4213 4185 4177 4193 4222
= 4162 16
spec 4188 54 4189
= 0 4022
= 4022 0
s 1149
+ 121 1
s 4229
= 4230 166
refl 4228
law 4232
subst 4231 1149 106 1151 4233
addS 106 1
law 4235
subst 4227 4228 276 4234 4236
refl 4006
law 4238
subst 4226 4006 276 4237 4239
subst 2679 4006 1676 4225 4240
refl 285
law 4242
subst 4224 276 1676 4241 4243
subst 4163 4211 4177 4223 4244
subst 4163 4177 4178 4210 4245
subst 4172 166 8 4176 4246
subst 4163 129 20 4171 4247
mp 4133 4161 4248
intro 4249
mp 310 332 4250
intro 4251
gen 4252
mp 169 4160 4253
intro 4254
dne 4255
mp 4136 332 4256
intro 4257
= 106 107
subst 3949 0 1 332 3967
= 0 1149
refl 1402
law 4262
subst 4261 1402 20 1404 4263
subst 4259 1 0 4260 4264
subst 1900 28 8 332 4265
mp 40 332 4266
intro 4267
dne 4268
mp 4136 332 4269
intro 4270
mp 165 4258 4271
intro 4272
dne 4273
mp 4136 332 4274
intro 4275
gen 4276
mp 101 332 4277
intro 4278
dne 4279
intro 4280
intro 4281
gen 4282
gen 4283
mp 189 4158 4284
intro 4285
imp 229 503
all 4287
imp 179 4288
all 4289
imp 91 83
= 11 1
imp 4292 83
all 4293
imp 4294 83
imp 4291 4295
all 4296
ind 179
spec 91 0 332
mp 91 332 4299
intro 4300
dne 4301
intro 4302
gen 4303
mp 4297 4298 4304
imp 277 83
all 4306
imp 4307 83
= 11 286
imp 4309 83
all 4310
imp 4311 83
spec 156 0 332
spec 155 20 4313
imp 421 83
= 11 121
imp 4316 83
all 4317
imp 4318 83
imp 4315 4319
spec 4320 0 332
imp 421 483
spec 156 20 332
spec 4322 0 4323
mp 115 4324 332
subst 417 166 8 4176 4325
mp 4136 332 4326
intro 4327
mp 3953 4321 4328
mp 3957 4314 4329
subst 4312 166 8 4176 4330
mp 4308 332 4331
intro 4332
gen 4333
mp 169 4160 4334
intro 4335
dne 4336
mp 503 332 4337
intro 4338
spec 91 9 332
subst 523 1 0 4260 4340
mp 503 332 4341
intro 4342
mp 165 4339 4343
intro 4344
dne 4345
intro 4346
gen 4347
intro 4348
gen 4349
mp 4290 4305 4350
mp 180 4286 4351
intro 4352
= 166 1
imp 4354 83
= 9 166
imp 4356 83
all 4357
imp 4358 83
imp 4355 4359
imp 171 4360
all 4361
imp 2941 83
= 1 166
imp 4364 83
all 4365
imp 4366 83
imp 4363 4367
ind 171
mp 2941 332 2947
intro 4370
dne 4371
intro 4372
mp 4368 4369 4373
= 166 166
spec 4357 0 332
refl 166
law 4377
mp 4375 4376 4378
intro 4379
intro 4380
intro 4381
gen 4382
mp 4362 4374 4383
mp 172 4353 4384
intro 4385
nz 0
law 4387
+ 8 166
= 4389 1918
+ 0 9
= 4391 2
= 9 1
imp 4392 4393
+ 0 149
= 4395 16
= 149 8
imp 4396 4397
all 4398
spec 49 166 332
spec 4399 1 4400
spec 4394 8 4401
+ 20 9
= 4403 0
+ 149 8
= 4405 0
= 0 1402
refl 1918
law 4408
subst 4407 1918 8 1920 4409
subst 4406 8 1918 4410 332
+ 54 16
= 0 4405
+ 1720 8
= 4414 0
+ 54 21
= 4416 243
spec 4043 0 4044
refl 4217
law 4419
subst 4417 11 16 4418 4420
+ 1720 0
+ 54 28
= 4422 4423
spec 4219 8 4220
spec 4424 0 4425
subst 4415 4217 4412 4421 4426
= 4405 16
refl 10
law 4429
subst 4428 9 1775 4058 4430
subst 4406 4216 4412 4427 4431
subst 4413 10 4412 4432 4430
+ 8 243
+ 20 1775
= 4435 0
+ 20 243
= 4437 4423
+ 106 11
+ 8 107
= 4439 4440
all 4441
spec 37 8 332
spec 4442 54 4443
spec 4438 0 4444
subst 4436 4217 4412 4421 4445
= 4403 28
refl 4389
law 4448
subst 4447 166 243 3912 4449
subst 4404 4434 4412 4446 4450
subst 4404 4412 10 4433 4451
subst 4404 10 1918 4411 4452
mp 4390 4402 4453
mp 4354 4388 4454
mp 83 332 4455
intro 4456
gen 4457
mp 160 332 4458
intro 4459
dne 4460
intro 4461
gen 4462
mp 163 4386 4463
intro 4464
spec 4070 0 332
+ 276 8
= 4467 166
subst 3645 28 8 332 3647
subst 4173 8 28 4469 4175
= 4467 0
+ 54 45
s 28
s 129
= 0 4474
= 4474 0
+ 45 54
+ 8 106
+ 4478 54
= 4479 0
+ 0 1720
= 4434 4217
spec 37 0 332
spec 36 54 4483
spec 4482 20 4484
+ 0 3978
+ 8 4006
= 4487 11
= 107 3923
spec 18 20 332
spec 4489 54 4490
refl 4486
law 4492
subst 4488 3978 1720 4491 4493
+ 4478 0
= 4495 4440
spec 26 0 332
spec 25 20 4497
spec 4496 54 4498
subst 4480 4486 4481 4494 4499
subst 4480 4481 4472 4485 4500
s 45
= 0 4479
+ 45 1
s 4504
+ 4478 1
s 4506
= 4507 166
add0 45
law 4509
refl 4505
law 4511
subst 4508 4504 45 4510 4512
addS 45 1
law 4514
subst 4480 4505 4502 4513 4515
refl 4477
law 4517
subst 4503 4477 4502 4516 4518
= 4474 166
spec 4489 0 4490
refl 4473
law 4522
subst 4520 28 45 4521 4523
subst 4476 4502 4477 4519 4524
subst 4476 4477 4472 4501 4525
subst 4475 4473 4472 4526 4523
+ 1676 8
= 4528 0
+ 54 129
= 4530 243
refl 4423
law 4532
subst 4531 28 45 4521 4533
= 4211 4185
spec 4219 20 4220
spec 4535 0 4536
subst 4529 4423 4472 4534 4537
= 4467 16
= 0 4006
= 4006 0
= 4228 166
refl 4047
law 4543
subst 4542 1402 20 1404 4544
addS 20 1
law 4546
subst 4541 4047 149 4545 4547
refl 3978
law 4549
subst 4540 3978 149 4548 4550
subst 1714 3978 1720 4491 4551
refl 150
law 4553
subst 4539 149 1720 4552 4554
subst 4471 4422 4472 4538 4555
subst 4471 4472 4473 4527 4556
subst 4468 28 8 4470 4557
mp 151 4466 4558
intro 4559
mp 4072 332 4560
intro 4561
gen 4562
mp 101 332 4563
intro 4564
dne 4565
intro 4566
gen 4567
gen 4568
mp 157 4465 4569
intro 4570
spec 124 0 332
+ 107 8
= 4573 21
= 3984 107
= 355 106
imp 4575 4576
+ 1380 0
= 4578 11
= 1380 8
imp 4579 4580
all 4581
spec 43 107 332
spec 4582 20 4583
spec 4577 8 4584
+ 355 20
= 4586 0
+ 0 4478
+ 127 8
= 0 4589
= 4589 0
+ 20 121
+ 4592 8
= 4593 0
+ 8 3923
spec 4442 0 4443
spec 35 106 4596
+ 20 355
= 4598 28
refl 4440
law 4600
subst 4599 107 3923 4190 4601
+ 4592 0
+ 20 122
= 4603 4604
= 140 4439
all 4606
spec 26 8 332
spec 4607 106 4608
spec 4605 0 4609
subst 4594 4440 4595 4602 4610
subst 4594 4595 4588 4597 4611
= 4589 16
spec 4188 8 4189
refl 140
law 4615
subst 4613 129 4478 4614 4616
subst 4591 4495 4588 4612 4617
subst 4590 140 4588 4618 4616
+ 3923 8
+ 8 121
+ 4621 20
= 4622 0
+ 0 129
+ 8 127
= 4625 11
refl 4624
law 4627
subst 4626 129 4478 4614 4628
+ 4621 0
+ 8 122
= 4630 4631
spec 25 106 4497
spec 4632 8 4633
subst 4623 4624 4588 4629 4634
= 4586 45
refl 4573
law 4637
subst 4636 107 3923 4190 4638
subst 4587 4620 4588 4635 4639
subst 4587 4588 140 4619 4640
subst 4587 140 21 332 4641
mp 4574 4585 4642
mp 108 4572 4643
intro 4644
mp 126 332 4645
intro 4646
gen 4647
mp 143 332 4648
intro 4649
dne 4650
intro 4651
gen 4652
gen 4653
gen 4654
mp 148 4571 4655
intro 4656
+ 898 0
= 4658 127
imp 4659 83
all 4660
imp 4661 83
+ 2989 0
= 4663 898
imp 4664 83
all 4665
imp 4666 83
+ 898 11
= 4668 127
spec 4665 11 332
+ 2989 21
= 4671 3923
= 0 254
= 0 1124
refl 3592
law 4675
subst 4674 3592 121 332 4676
refl 121
law 4678
subst 4673 121 3592 4677 4679
= 4671 3037
= 0 355
refl 107
law 4683
subst 4682 107 20 332 4684
subst 4164 20 107 4685 4170
= 4671 0
+ 106 254
+ 8 4688
+ 0 4689
+ 3592 107
+ 1124 355
= 0 4692
= 4692 0
+ 8 254
+ 4695 3923
+ 20 253
+ 4697 4621
= 4698 0
+ 0 4688
+ 8 4700
spec 35 4688 4596
+ 254 3923
+ 8 4703
+ 253 4621
+ 20 4705
= 4706 28
= 4705 0
+ 0 898
+ 8 2989
= 4710 11
+ 0 253
= 465 4712
spec 18 254 332
spec 4713 106 4714
refl 4709
law 4716
subst 4711 898 4688 4715 4717
+ 680 11
+ 8 3046
= 4719 4720
all 4721
spec 37 254 332
spec 4722 0 4723
spec 3821 106 4724
subst 4708 4709 4700 4718 4725
refl 4704
law 4727
subst 4707 4703 4700 4726 4728
+ 4697 0
+ 20 465
= 4730 4731
spec 4607 254 4608
spec 4732 3923 4733
subst 4699 4704 4701 4729 4734
subst 4699 4701 4690 4702 4735
+ 4695 107
+ 4697 355
= 4738 4730
refl 4737
law 4740
subst 4739 107 3923 4190 4741
+ 0 355
= 4692 4743
spec 4713 8 4714
refl 4691
law 4746
subst 4744 3592 4695 4745 4747
subst 4694 4737 4696 4742 4748
subst 4694 4696 4690 4736 4749
subst 4693 4691 4690 4750 4747
+ 4688 16
+ 121 253
+ 4753 3917
= 4754 0
+ 0 4695
+ 106 4756
+ 8 4697
+ 121 4758
= 4759 0
+ 106 4695
+ 0 4761
+ 121 4697
+ 8 4763
= 4764 11
+ 121 28
= 4766 4604
spec 4200 8 4201
spec 4767 254 4768
refl 4762
law 4770
subst 4765 4761 4689 4769 4771
+ 121 11
= 4773 4631
spec 4200 0 4201
spec 4774 4695 4775
subst 4760 4762 4690 4772 4776
+ 254 16
+ 106 4778
+ 253 3917
+ 121 4780
= 4781 122
= 4780 0
+ 0 3592
+ 8 1124
= 4785 11
refl 4784
law 4787
subst 4786 3592 4695 4745 4788
spec 3821 8 4724
subst 4783 4784 4756 4789 4790
refl 4779
law 4792
subst 4782 4778 4756 4791 4793
+ 4753 0
+ 121 465
= 4795 4796
+ 3592 0
= 4798 4197
all 4799
spec 26 106 332
spec 4800 254 4801
spec 4797 16 4802
subst 4755 4779 4757 4794 4803
subst 4755 4757 4690 4777 4804
+ 4688 11
+ 4753 21
= 4807 4795
refl 4806
law 4809
subst 4808 11 16 4418 4810
+ 0 21
= 4671 4812
refl 4668
law 4814
subst 4813 898 4688 4715 4815
subst 4687 4806 4752 4811 4816
subst 4687 4752 4690 4805 4817
subst 4687 4690 4691 4751 4818
subst 4681 107 20 4686 4819
subst 4672 3592 121 4680 4820
mp 4669 4670 4821
intro 4822
mp 4667 332 4823
intro 4824
gen 4825
mp 110 332 4826
intro 4827
dne 4828
mp 4662 332 4829
intro 4830
gen 4831
mp 125 332 4832
intro 4833
dne 4834
intro 4835
intro 4836
gen 4837
gen 4838
gen 4839
gen 4840
mp 139 4657 4841
intro 4842
= 424 106
imp 4844 83
all 4845
imp 4846 83
= 4773 20
spec 4845 11 332
+ 254 21
= 4850 0
= 4850 16
= 0 121
= 0 1380
refl 355
law 4855
subst 4854 355 106 332 4856
refl 106
law 4858
subst 4853 106 355 4857 4859
+ 0 4621
+ 1380 8
= 0 4862
= 4862 0
+ 20 254
+ 4865 8
= 4866 0
+ 8 3845
spec 35 121 4596
+ 20 3592
= 4870 28
spec 3720 0 3721
refl 4631
law 4873
subst 4871 122 3845 4872 4874
+ 4865 0
+ 20 424
= 4876 4877
spec 4607 121 4608
spec 4878 0 4879
subst 4867 4631 4868 4875 4880
subst 4867 4868 4861 4869 4881
= 4862 16
spec 3720 8 3721
refl 3984
law 4885
subst 4883 355 4621 4884 4886
subst 4864 4630 4861 4882 4887
subst 4863 3984 4861 4888 4886
+ 121 16
+ 254 3917
= 4891 0
+ 8 1380
= 4893 11
refl 4743
law 4895
subst 4894 355 4621 4884 4896
spec 3822 0 3823
spec 4199 8 4898
subst 4892 4743 4861 4897 4899
= 4850 424
refl 4773
law 4902
subst 4901 11 16 4418 4903
subst 4851 4890 4861 4900 4904
subst 4851 4861 3984 4889 4905
subst 4852 355 106 4860 4906
subst 4851 107 20 4686 4907
mp 4848 4849 4908
intro 4909
mp 4847 332 4910
intro 4911
gen 4912
mp 110 332 4913
intro 4914
dne 4915
mp 3992 332 4916
intro 4917
gen 4918
mp 110 332 4919
intro 4920
dne 4921
intro 4922
intro 4923
gen 4924
gen 4925
gen 4926
mp 120 4843 4927
intro 4928
= 1918 0
spec 100 1 332
= 1402 0
subst 4932 8 0 332 1920
mp 4930 4931 4933
intro 4934
intro 4935
gen 4936
gen 4937
mp 105 4929 4938
intro 4939
= 3894 166
spec 94 54 332
subst 278 166 243 3912 4378
subst 3899 243 166 4943 3896
mp 4941 4942 4944
intro 4945
gen 4946
mp 97 4940 4947
intro 4948
spec 89 0 332
mp 6 4950 3880
intro 4951
gen 4952
mp 92 4949 4953
intro 4954
spec 84 1 332
mp 3 4956 1454
intro 4957
gen 4958
mp 87 4955 4959
intro 4960
* 235 8
= 4962 0
* 0 21
* 8 235
= 4965 0
* 0 20
+ 4967 64
* 8 106
* 8 20
+ 4969 4970
= 4971 0
+ 70 64
+ 3679 4970
= 4974 3681
spec 66 0 332
spec 65 8 4976
refl 4973
law 4978
subst 4975 64 59 4977 4979
+ 0 4970
= 4971 4981
spec 65 20 4976
refl 4968
law 4984
subst 4982 4967 70 4983 4985
subst 4972 4973 77 4980 4986
* 8 107
+ 4969 59
= 4988 4989
spec 74 0 332
spec 73 20 4991
spec 4990 8 4992
subst 4966 4968 77 4987 4993
* 235 0
* 0 235
= 4995 4996
spec 66 21 332
spec 4997 0 4998
subst 4963 4964 77 4994 4999
gen 5000
gen 5001
gen 5002
mp 81 4961 5003
intro 5004
* 20 4389
* 20 166
+ 69 5007
= 5006 5008
imp 72 5009
all 5010
* 8 2
* 8 1
+ 59 5013
= 5012 5014
ind 72
* 20 1918
= 5017 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5021 5022
* 20 1
= 0 5024
mul0 8
law 5026
refl 5013
law 5028
subst 5025 5013 1 5027 5029
refl 5020
law 5031
subst 5023 1 5013 5030 5032
= 0 5021
add0 59
law 5035
subst 5034 5020 59 5036 5032
subst 5019 5020 5014 5033 5037
= 5017 70
refl 5012
law 5040
subst 5039 2 0 1454 5041
subst 5018 59 5014 5038 5042
mp 5015 5016 5043
* 106 4403
= 5045 0
* 20 12
s 21
* 106 5048
= 5049 0
+ 68 20
* 106 21
+ 5052 106
= 5053 0
+ 71 20
* 106 20
+ 5056 3679
+ 5057 106
= 5058 0
+ 70 20
+ 69 5060
+ 3679 106
+ 5056 5062
+ 5056 0
= 5063 5064
* 106 9
= 0 5066
mulS 20 0
law 5068
refl 5007
law 5070
subst 5067 5007 5060 5069 5071
refl 5061
law 5073
subst 5065 5060 5007 5072 5074
+ 5057 0
+ 5056 3681
= 5076 5077
* 121 106
+ 5079 8
+ 5080 0
+ 5079 11
= 5081 5082
all 5083
spec 26 69 332
spec 5084 70 5085
spec 5078 20 5086
subst 5059 5061 5008 5075 5087
= 5053 3923
refl 5051
law 5090
subst 5089 68 71 332 5091
subst 5054 5055 5008 5088 5092
mulS 20 11
law 5094
subst 5050 5051 5008 5093 5095
* 106 0
= 5045 5097
addS 8 0
law 5099
refl 5006
law 5101
subst 5098 4389 12 5100 5102
subst 5046 5047 5008 5096 5103
intro 5104
gen 5105
mp 5011 5044 5106
gen 5107
gen 5108
mp 75 5005 5109
intro 5110
* 8 166
* 166 8
= 5112 5113
imp 65 5114
all 5115
* 0 1
= 5117 51
ind 65
= 5013 0
= 0 608
refl 51
law 5122
subst 5121 51 1 1185 5123
mul0 0
law 5125
subst 5120 1 51 5124 5126
mp 5118 5119 5127
* 20 9
= 5129 0
+ 59 8
+ 69 20
= 5132 0
+ 64 8
* 9 20
= 0 5135
spec 62 0 332
spec 61 8 5137
refl 5113
law 5139
subst 5136 5113 5134 5138 5140
= 5132 45
refl 5131
law 5143
subst 5142 59 64 332 5144
subst 5133 5134 5113 5141 5145
mulS 8 0
law 5147
subst 5130 5131 5113 5146 5148
intro 5149
gen 5150
mp 5116 5128 5151
gen 5152
mp 67 5111 5153
intro 5154
* 9 166
+ 5112 166
= 5156 5157
imp 61 5158
all 5159
* 166 1
+ 5117 1
= 5161 5162
ind 61
* 9 1
= 5165 0
+ 5013 1
= 0 5167
add0 5117
law 5169
refl 5162
law 5171
subst 5168 5162 5117 5170 5172
= 0 5013
refl 5117
law 5175
subst 5174 5117 1 5126 5176
subst 2135 5117 5162 5173 5177
mul0 166
law 5179
subst 5166 1 5162 5178 5180
mp 5163 5164 5181
* 149 9
= 5183 0
+ 58 9
* 149 8
+ 5186 149
= 5187 0
+ 60 9
+ 69 8
+ 5190 149
= 5191 0
+ 60 8
s 5193
+ 5190 20
s 5195
= 5196 0
+ 5131 0
s 5198
+ 5132 8
s 5200
= 5201 0
+ 5131 166
+ 5132 9
= 5204 4391
= 0 5129
refl 5112
law 5207
subst 5206 5112 5131 5148 5208
refl 5203
law 5210
subst 5205 5131 5112 5209 5211
= 0 5204
addS 5131 0
law 5214
subst 5213 5203 5199 5215 5211
subst 5202 5203 5157 5212 5216
= 5196 166
+ 5190 0
+ 5022 8
= 5219 5220
+ 5056 8
+ 5222 0
+ 5064 8
= 5223 5224
all 5225
spec 32 59 332
spec 5226 0 5227
spec 5221 8 5228
refl 5194
law 5230
subst 5218 5193 5198 5229 5231
subst 5197 5199 5157 5217 5232
addS 60 8
law 5234
subst 5192 5194 5157 5233 5235
= 5187 4395
refl 5185
law 5238
subst 5237 58 60 332 5239
subst 5188 5189 5157 5236 5240
mulS 9 0
law 5242
subst 5184 5185 5157 5241 5243
intro 5244
gen 5245
mp 5160 5182 5246
gen 5247
mp 63 5155 5248
intro 5249
* 54 166
= 5251 166
imp 56 5252
all 5253
* 54 1
= 5255 1
ind 56
mul0 54
law 5258
mp 5256 5257 5259
* 54 9
= 5261 0
+ 598 54
= 5263 0
s 846
+ 598 1
s 5266
= 5267 0
s 55
s 598
= 5270 166
refl 5269
law 5272
subst 5271 55 0 332 5273
= 5267 166
add0 55
law 5276
refl 5265
law 5278
subst 5275 846 55 5277 5279
subst 5268 5269 166 5274 5280
addS 55 1
law 5282
subst 5264 5265 166 5281 5283
mulS 54 0
law 5285
subst 5262 2284 166 5284 5286
intro 5287
gen 5288
mp 5254 5260 5289
mp 57 5250 5290
intro 5291
* 1 166
= 5293 1
imp 52 5294
all 5295
* 1 1
= 5297 1
ind 52
mul0 1
law 5300
mp 5298 5299 5301
* 1 9
= 5303 0
+ 608 1
= 5305 0
add0 51
law 5307
subst 5306 51 1 332 5308
mulS 1 0
law 5310
subst 5304 1084 1 5309 5311
intro 5312
gen 5313
mp 5296 5302 5314
mp 53 5292 5315
intro 5316
= 107 28
= 106 20
imp 5318 5319
= 122 11
imp 5321 1375
all 5322
spec 43 20 332
spec 5323 8 5324
spec 5320 0 5325
= 4478 0
spec 17 8 3895
subst 5327 16 11 5328 332
subst 1112 45 11 5329 4521
mp 39 5326 5330
intro 5331
gen 5332
gen 5333
gen 5334
mp 50 5317 5335
intro 5336
+ 20 166
= 5338 4389
imp 5339 40
imp 41 5340
all 5341
= 1918 2
imp 5343 98
ind 41
subst 4932 2 0 1454 332
subst 234 1918 0 5346 4410
intro 5347
mp 5344 5345 5348
= 4473 12
inj 28 11
law 5351
+ 106 9
= 5353 0
subst 5354 4389 12 5100 332
= 0 5353
addS 20 0
law 5357
refl 5338
law 5359
subst 5356 5338 4473 5358 5360
subst 4476 5338 12 5355 5361
mp 5350 5352 5362
mp 39 332 5363
intro 5364
intro 5365
gen 5366
mp 5342 5349 5367
gen 5368
gen 5369
mp 44 5337 5370
intro 5371
+ 106 21
= 5373 0
+ 235 8
= 5375 0
+ 3917 0
+ 3918 0
+ 20 107
= 5378 5379
spec 4607 20 4608
spec 5380 0 5381
= 5375 16
spec 4489 8 4490
refl 22
law 5385
subst 5383 21 3917 5384 5386
subst 5376 5377 34 5382 5387
= 0 5375
= 3578 586
= 3984 4773
all 5391
spec 26 20 332
spec 5392 8 5393
spec 5390 0 5394
subst 5389 22 23 5395 5386
subst 5374 22 34 5388 5396
gen 5397
gen 5398
gen 5399
mp 38 5372 5400
intro 5401
+ 20 16
+ 129 20
= 0 5404
spec 5392 0 5393
spec 4606 8 5406
refl 29
law 5408
subst 5405 29 5403 5407 5409
= 5373 107
refl 23
law 5412
subst 5411 11 16 4418 5413
subst 5374 5403 29 5410 5414
subst 5376 23 29 5415 5395
gen 5416
gen 5417
gen 5418
mp 33 5402 5419
intro 5420
+ 21 166
+ 20 4389
= 5422 5423
imp 24 5424
all 5425
+ 11 1
+ 8 2
= 5427 5428
ind 24
+ 21 1
= 5431 0
= 21 28
= 0 1918
refl 2
law 5435
subst 5434 2 0 1454 5436
refl 11
law 5438
subst 5433 0 2 5437 5439
add0 11
law 5441
subst 5432 11 5428 5440 5442
mp 5429 5430 5443
+ 235 9
= 5445 0
s 22
s 5375
= 5448 0
s 23
s 5373
= 5451 0
+ 20 12
+ 106 5048
= 5454 107
= 0 4403
subst 5456 4389 12 5100 4449
refl 5453
law 5458
subst 5455 12 4389 5457 5459
= 0 5454
addS 20 11
law 5462
subst 5461 5453 5450 5463 5459
subst 5452 5453 5423 5460 5464
= 5448 166
refl 5447
law 5467
subst 5466 22 23 332 5468
subst 5449 5450 5423 5465 5469
addS 21 0
law 5471
subst 5446 5447 5423 5470 5472
intro 5473
gen 5474
mp 5426 5444 5475
gen 5476
gen 5477
mp 27 5421 5478
intro 5479
+ 166 8
= 4389 5481
imp 17 5482
all 5483
= 2 5
ind 17
= 0 1912
refl 5
law 5488
subst 5487 5 0 3880 5489
subst 4930 0 5 5490 1454
mp 5485 5486 5491
= 5048 0
s 16
+ 9 20
= 0 5495
spec 14 0 332
spec 13 8 5497
refl 5481
law 5499
subst 5496 5481 5494 5498 5500
= 5048 166
refl 12
law 5503
subst 5502 11 16 332 5504
subst 5493 5494 5481 5501 5505
subst 4404 12 5481 5506 5100
intro 5507
gen 5508
mp 5484 5492 5509
gen 5510
mp 19 5480 5511
intro 5512
+ 9 166
s 4389
= 5514 5515
imp 13 5516
all 5517
+ 166 1
= 5519 3900
ind 13
+ 9 1
= 5522 0
subst 4356 0 2 5437 4378
add0 166
law 5525
subst 5523 166 3900 5524 5526
mp 5520 5521 5527
+ 149 9
= 5529 0
s 10
s 4405
= 5532 0
s 12
s 5048
= 5535 166
refl 5534
law 5537
subst 5536 12 4389 5457 5538
= 5532 166
refl 5531
law 5541
subst 5540 10 12 332 5542
subst 5533 5534 5515 5539 5543
addS 9 0
law 5545
subst 5530 5531 5515 5544 5546
intro 5547
gen 5548
mp 5518 5528 5549
gen 5550
mp 15 5513 5551
intro 5552
+ 1 166
= 5554 166
imp 6 5555
all 5556
ind 6
mp 985 5558 1410
+ 1 9
= 5560 0
s 5
s 1912
= 5563 166
refl 5562
law 5565
subst 5564 5 0 332 5566
addS 1 0
law 5568
subst 5561 5562 166 5567 5569
intro 5570
gen 5571
mp 5557 5559 5572
mp 7 5553 5573
intro 5574
gen 1454
mp 4 5575 5576"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ n0)) → False)) → False) → (((Nat.succ n0) + n4) = (Nat.succ n0))) → ((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ n0)) → False)) → False) → (n4 = 0)) → False)) → False) → (n4 = 0))) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n0)) → False)) → False) → ((n1 + n3) = (Nat.succ n0))) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (n3 = (Nat.succ n2))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ n0))) → (((Nat.succ n0) + n4) = (Nat.succ n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ n0))) → (n4 = 0))) → (n4 = 0))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = 0))) → ((((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n0))) → ((n1 + n3) = (Nat.succ n0))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0))) → (n3 = (Nat.succ n2)))))))))) :=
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
