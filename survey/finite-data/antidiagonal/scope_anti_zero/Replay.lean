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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
z
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
+ 0 2
= 11 4
imp 12 7
all 13
imp 14 7
v n1
+ 16 2
= 17 4
imp 15 18
+ 4 2
= 20 0
imp 21 7
all 22
imp 23 7
= 2 4
imp 24 25
imp 26 7
imp 19 27
imp 28 7
= 16 4
imp 25 7
imp 30 31
imp 32 7
imp 29 33
imp 10 34
all 35
all 36"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
+ 57 5
+ 72 1
= 73 18
imp 74 44
all 75
imp 76 44
imp 77 62
all 78
all 79
all 80
= 7 5
imp 82 44
all 83
imp 84 44
imp 85 44
all 86
= 1 0
imp 88 44
s 1
= 5 90
imp 91 44
all 92
imp 93 44
imp 89 94
all 95
imp 49 44
s 17
+ 98 1
= 99 5
imp 100 44
all 101
imp 102 44
imp 97 103
imp 53 104
all 105
all 106
= 8 17
imp 108 44
all 109
imp 110 44
imp 111 49
imp 53 112
all 113
all 114
= 8 0
imp 116 44
all 117
imp 118 44
imp 119 88
all 120
= 99 6
imp 122 44
all 123
imp 124 44
imp 125 53
all 126
all 127
= 25 57
imp 129 44
all 130
imp 131 44
imp 132 108
imp 62 88
imp 134 44
imp 133 135
imp 136 44
imp 137 134
all 138
all 139
all 140
= 5 0
hyp
= 25 0
imp 144 44
all 145
imp 146 44
spec 120 5 143
s 0
= 99 149
imp 150 44
all 151
imp 152 44
s 57
+ 154 1
= 155 6
imp 156 44
all 157
imp 158 44
imp 159 66
spec 127 5 143
spec 160 0 161
mp 153 162 143
mp 147 148 163
mp 142 143 164
= 2 17
imp 166 44
all 167
imp 168 44
imp 147 116
imp 169 88
imp 171 44
imp 170 172
imp 173 44
= 58 0
imp 175 44
all 176
imp 177 44
imp 178 144
= 2 57
imp 180 44
all 181
imp 182 44
imp 183 88
imp 184 44
imp 179 185
imp 186 44
imp 187 184
imp 174 171
all 189
spec 140 0 143
spec 190 5 191
spec 188 1 192
mp 174 193 143
spec 47 5 143
mp 169 194 195
mp 88 165 196
intro 197
intro 198
intro 199
gen 200
gen 201
intro 202
mp 134 143 143
intro 204
intro 205
mp 136 143 206
intro 207
dne 208
mp 62 209 143
intro 210
intro 211
gen 212
gen 213
gen 214
mp 141 203 215
intro 216
+ 17 149
+ 218 1
+ 5 149
= 219 220
imp 221 44
all 222
imp 223 44
v n4
+ 225 5
+ 226 1
= 227 18
imp 228 44
all 229
imp 230 44
+ 225 1
= 232 17
imp 233 44
all 234
imp 235 44
imp 231 236
all 237
spec 80 5 143
spec 238 1 239
spec 78 149 240
= 99 220
imp 242 44
all 243
imp 244 44
= 219 98
imp 246 44
all 247
imp 248 44
+ 57 149
+ 250 1
= 251 154
imp 252 44
all 253
imp 254 44
= 155 5
imp 256 44
all 257
imp 258 44
= 251 5
imp 260 44
all 261
imp 262 44
imp 259 263
imp 255 264
+ 1 149
+ 225 149
+ 267 1
= 268 17
imp 269 44
all 270
imp 271 44
= 268 5
imp 273 44
all 274
imp 275 44
imp 53 276
imp 272 277
all 278
spec 70 220 143
spec 279 6 280
spec 265 266 281
= 220 6
= 218 1
imp 284 263
spec 55 220 143
spec 285 6 286
+ 149 5
= 1 98
= 98 1
= 25 37
spec 15 5 143
spec 291 149 292
= 1 218
+ 5 0
s 295
+ 17 0
s 297
= 298 90
add0 5
law 300
refl 296
law 302
subst 299 295 5 301 303
addS 5 0
law 305
subst 284 296 6 304 306
refl 220
law 308
subst 294 220 6 307 309
subst 290 220 288 293 310
refl 6
law 312
subst 289 6 288 311 313
subst 284 288 6 314 293
mp 283 287 315
mp 249 282 316
= 7 220
imp 318 44
all 319
imp 320 44
= 155 98
imp 322 44
all 323
imp 324 44
imp 103 259
imp 325 326
s 225
+ 328 1
= 329 17
imp 330 44
all 331
imp 332 44
= 329 5
imp 334 44
all 335
imp 336 44
imp 53 337
imp 333 338
all 339
spec 70 6 143
spec 340 90 341
spec 327 266 342
mp 125 343 143
= 90 266
= 6 1
imp 346 103
spec 55 90 143
spec 347 266 348
+ 149 1
= 1 220
spec 15 1 143
spec 14 149 352
refl 266
law 354
subst 351 266 350 353 355
= 220 1
+ 1 0
s 358
= 296 90
add0 1
law 361
refl 359
law 363
subst 360 358 1 362 364
addS 1 0
law 366
subst 357 359 90 365 367
subst 351 266 90 368 355
subst 346 266 350 353 369
subst 346 350 266 356 370
mp 345 349 371
mp 321 344 372
mp 245 317 373
mp 224 241 374
intro 375
gen 376
gen 377
mp 128 217 378
intro 379
spec 114 1 143
spec 113 0 381
mp 119 382 143
spec 47 1 143
mp 47 383 384
intro 385
gen 386
mp 121 380 387
intro 388
= 99 17
imp 390 44
all 391
imp 392 44
spec 86 5 143
= 155 17
imp 395 44
all 396
imp 397 44
imp 53 259
imp 398 399
spec 340 1 341
spec 400 5 401
= 17 1
imp 403 44
imp 404 259
imp 66 405
spec 106 5 143
spec 406 1 407
mp 53 408 143
mp 97 409 143
mp 103 402 410
mp 111 411 143
mp 393 394 412
intro 413
dne 414
intro 415
intro 416
gen 417
gen 418
mp 115 389 419
intro 420
spec 95 1 143
mp 89 422 143
= 329 57
imp 424 44
all 425
imp 426 44
spec 425 1 143
+ 328 5
= 429 1
= 1 57
+ 225 17
= 1 432
refl 72
law 434
subst 433 72 17 143 435
refl 17
law 437
subst 431 17 72 436 438
= 429 232
= 1 17
refl 5
law 442
subst 441 5 90 143 443
+ 1 57
+ 149 445
+ 57 90
+ 225 6
= 1 448
= 448 1
+ 57 350
+ 225 288
= 452 1
+ 149 58
+ 149 226
= 455 350
+ 1 225
= 232 457
spec 15 57 143
spec 458 1 459
refl 454
law 461
subst 456 58 445 460 462
+ 225 350
+ 149 232
= 464 465
v n5
+ 467 8
+ 467 1
+ 5 469
= 468 470
all 471
spec 29 57 143
spec 472 149 473
spec 466 1 474
subst 453 454 446 463 475
= 448 232
refl 447
law 478
subst 477 90 350 370 479
subst 450 451 446 476 480
subst 449 447 446 481 479
+ 149 57
+ 483 1
+ 149 225
+ 485 5
= 486 1
+ 485 1
= 488 465
+ 288 1
+ 149 8
= 490 491
all 492
spec 23 149 143
spec 493 57 494
spec 489 1 495
subst 487 454 446 463 496
= 429 13
= 328 1
spec 458 149 459
= 1 267
= 267 1
+ 57 0
s 503
+ 225 0
s 505
= 506 90
add0 57
law 508
refl 504
law 510
subst 507 503 57 509 511
addS 57 0
law 513
subst 502 504 154 512 514
refl 250
law 516
subst 501 250 154 515 517
subst 499 250 483 500 518
refl 155
law 520
subst 498 154 483 519 521
subst 430 484 446 497 522
subst 430 446 447 482 523
subst 440 90 5 444 524
subst 430 72 17 439 525
mp 395 428 526
intro 527
mp 427 143 528
intro 529
gen 530
mp 93 423 531
intro 532
dne 533
mp 398 143 534
intro 535
= 57 1
= 57 58
= 1 5
refl 1
law 540
subst 539 1 0 143 541
= 1 503
add0 17
law 544
refl 297
law 546
subst 543 297 17 545 547
subst 538 0 1 542 548
subst 537 25 5 143 549
mp 32 143 550
intro 551
dne 552
mp 398 143 553
intro 554
mp 89 536 555
intro 556
dne 557
mp 398 143 558
intro 559
gen 560
mp 52 143 561
intro 562
dne 563
intro 564
intro 565
gen 566
gen 567
mp 107 421 568
intro 569
= 90 0
imp 571 44
= 6 90
imp 573 44
all 574
imp 575 44
imp 572 576
imp 95 577
all 578
= 0 0
imp 580 44
= 0 90
imp 582 44
all 583
imp 584 44
imp 581 585
ind 95
refl 0
law 588
mp 580 143 589
intro 590
dne 591
intro 592
mp 586 587 593
= 90 90
spec 574 1 143
refl 90
law 597
mp 595 596 598
intro 599
intro 600
intro 601
gen 602
mp 579 594 603
mp 96 570 604
intro 605
nz 1
law 607
+ 5 90
= 609 295
+ 1 6
= 611 358
= 6 0
imp 612 613
+ 1 98
= 615 13
= 98 5
imp 616 617
all 618
spec 41 90 143
spec 619 0 620
spec 614 5 621
+ 17 6
= 623 1
+ 98 5
= 625 1
= 1 297
refl 295
law 628
subst 627 295 5 301 629
subst 626 5 295 630 143
+ 149 13
= 1 625
+ 149 17
+ 634 5
= 635 1
+ 149 18
= 637 350
spec 291 1 292
refl 491
law 640
subst 638 8 13 639 641
+ 634 1
+ 149 25
= 643 644
spec 493 5 494
spec 645 1 646
subst 636 491 632 642 647
= 625 13
refl 7
law 650
subst 649 6 288 311 651
subst 626 490 632 648 652
subst 633 7 632 653 651
+ 5 350
+ 17 288
= 656 1
+ 17 350
= 658 644
+ 57 8
+ 5 58
= 660 661
all 662
spec 29 5 143
spec 663 149 664
spec 659 1 665
subst 657 491 632 642 666
= 623 25
refl 609
law 669
subst 668 90 350 370 670
subst 624 655 632 667 671
subst 624 632 7 654 672
subst 624 7 295 631 673
mp 610 622 674
mp 571 608 675
mp 44 143 676
intro 677
gen 678
mp 84 143 679
intro 680
dne 681
intro 682
gen 683
mp 87 606 684
intro 685
= 232 57
imp 687 44
all 688
imp 689 44
spec 688 1 143
+ 58 5
= 692 18
= 227 58
= 226 57
imp 694 695
+ 467 17
+ 697 1
= 698 8
= 697 5
imp 699 700
all 701
spec 35 58 143
spec 702 17 703
spec 696 5 704
+ 226 17
= 706 1
+ 5 57
+ 1 708
+ 432 5
= 1 710
= 710 1
+ 708 1
+ 17 225
+ 714 5
= 715 1
+ 5 445
spec 663 1 664
spec 27 57 718
+ 17 226
= 720 25
refl 661
law 722
subst 721 58 445 460 723
+ 714 1
+ 17 232
= 725 726
= 73 660
all 728
spec 23 5 143
spec 729 57 730
spec 727 1 731
subst 716 661 717 724 732
subst 716 717 709 719 733
= 710 13
spec 458 5 459
refl 73
law 737
subst 735 72 708 736 738
subst 712 713 709 734 739
subst 711 73 709 740 738
+ 445 5
+ 5 225
+ 743 17
= 744 1
+ 1 72
+ 5 432
= 747 8
refl 746
law 749
subst 748 72 708 736 750
+ 743 1
+ 5 232
= 752 753
spec 23 1 143
spec 22 57 755
spec 754 5 756
subst 745 746 709 751 757
= 706 37
refl 692
law 760
subst 759 58 445 460 761
subst 707 742 709 758 762
subst 707 709 73 741 763
subst 707 73 18 143 764
mp 693 705 765
mp 59 691 766
intro 767
mp 690 143 768
intro 769
gen 770
mp 76 143 771
intro 772
dne 773
intro 774
gen 775
gen 776
gen 777
mp 81 686 778
intro 779
= 469 57
imp 781 44
all 782
imp 783 44
+ 225 8
= 785 17
spec 782 8 143
+ 467 18
= 788 1
= 1 226
refl 58
law 791
subst 790 58 17 143 792
subst 431 17 58 793 438
= 788 13
= 1 225
= 1 697
refl 226
law 798
subst 797 226 57 143 799
refl 57
law 801
subst 796 57 226 800 802
+ 1 743
+ 697 5
= 1 805
= 805 1
+ 17 467
+ 808 5
= 809 1
+ 5 457
spec 27 225 718
+ 467 5
+ 17 813
= 814 25
+ 1 467
= 469 816
spec 15 225 143
spec 817 1 818
refl 753
law 820
subst 815 232 457 819 821
+ 808 1
+ 17 469
= 823 824
spec 729 225 730
spec 825 1 826
subst 810 753 811 822 827
subst 810 811 804 812 828
= 805 13
spec 817 5 818
refl 227
law 832
subst 830 226 743 831 833
subst 807 752 804 829 834
subst 806 227 804 835 833
+ 225 13
+ 5 17
+ 467 838
= 839 1
+ 1 226
+ 5 697
= 842 8
refl 841
law 844
subst 843 226 743 831 845
v n6
+ 847 8
+ 847 1
+ 5 849
= 848 850
all 851
spec 29 225 143
spec 852 1 853
spec 471 5 854
subst 840 841 804 846 855
= 788 469
refl 785
law 858
subst 857 8 13 639 859
subst 789 837 804 856 860
subst 789 804 227 836 861
subst 795 226 57 803 862
subst 789 58 17 794 863
mp 786 787 864
intro 865
mp 784 143 866
intro 867
gen 868
mp 61 143 869
intro 870
dne 871
mp 236 143 872
intro 873
gen 874
mp 61 143 875
intro 876
dne 877
intro 878
intro 879
gen 880
gen 881
gen 882
mp 71 780 883
intro 884
= 295 1
spec 51 0 143
= 297 1
subst 888 5 1 143 301
mp 886 887 889
intro 890
intro 891
gen 892
gen 893
mp 56 885 894
intro 895
spec 45 1 143
spec 3 1 143
mp 3 897 898
intro 899
gen 900
mp 48 896 901
intro 902
= 58 25
= 57 17
imp 904 905
= 232 8
= 225 5
imp 907 908
all 909
spec 35 17 143
spec 910 5 911
spec 906 1 912
= 72 1
= 708 1
spec 14 5 352
subst 915 13 8 916 143
= 58 445
spec 15 17 143
spec 918 1 919
subst 914 37 8 917 920
mp 31 913 921
intro 922
gen 923
gen 924
gen 925
mp 42 903 926
intro 927
+ 17 90
= 929 609
imp 930 32
imp 33 931
all 932
= 295 358
imp 934 49
ind 33
subst 888 358 1 362 143
subst 403 295 1 937 630
intro 938
mp 935 936 939
s 25
= 941 9
inj 25 8
law 943
s 72
= 945 1
+ 57 6
= 947 1
addS 5 1
law 949
subst 948 609 9 950 143
= 1 947
addS 17 1
law 953
refl 929
law 955
subst 952 929 941 954 956
subst 946 929 9 951 957
mp 942 944 958
mp 31 143 959
intro 960
intro 961
gen 962
mp 933 940 963
gen 964
gen 965
mp 36 928 966
intro 967
+ 57 18
= 969 1
+ 57 17
+ 971 5
= 972 1
+ 838 1
+ 17 57
+ 975 1
+ 17 58
= 976 977
spec 729 17 730
spec 978 1 979
= 972 13
spec 918 5 919
refl 19
law 983
subst 981 18 838 982 984
subst 973 974 26 980 985
= 1 972
+ 971 1
+ 57 25
= 988 989
= 227 785
all 991
spec 23 17 143
spec 992 5 993
spec 990 1 994
subst 987 19 20 995 984
subst 970 19 26 986 996
gen 997
gen 998
gen 999
mp 30 968 1000
intro 1001
+ 18 90
+ 17 609
= 1003 1004
imp 21 1005
all 1006
+ 8 0
+ 5 358
= 1008 1009
ind 21
+ 18 0
= 1012 1
= 18 25
= 1 295
refl 358
law 1016
subst 1015 358 1 362 1017
refl 8
law 1019
subst 1014 1 358 1018 1020
add0 8
law 1022
subst 1013 8 1009 1021 1023
mp 1010 1011 1024
+ 971 6
= 1026 1
s 19
s 972
= 1029 1
s 20
s 969
= 1032 1
+ 17 9
s 18
+ 57 1035
= 1036 58
= 1 623
subst 1038 609 9 950 670
refl 1034
law 1040
subst 1037 9 609 1039 1041
= 1 1036
addS 17 8
law 1044
subst 1043 1034 1031 1045 1041
subst 1033 1034 1004 1042 1046
= 1029 90
refl 1028
law 1049
subst 1048 19 20 143 1050
subst 1030 1031 1004 1047 1051
addS 18 1
law 1053
subst 1027 1028 1004 1052 1054
intro 1055
gen 1056
mp 1007 1025 1057
gen 1058
gen 1059
mp 24 1002 1060
intro 1061
+ 90 5
= 609 1063
imp 14 1064
all 1065
= 358 2
ind 14
+ 0 5
= 1 1069
refl 2
law 1071
subst 1070 2 1 898 1072
subst 886 1 2 1073 362
mp 1067 1068 1074
= 1035 1
s 13
+ 6 17
= 1 1078
spec 11 1 143
spec 10 5 1080
refl 1063
law 1082
subst 1079 1063 1077 1081 1083
= 1035 90
refl 9
law 1086
subst 1085 8 13 143 1087
subst 1076 1077 1063 1084 1088
subst 624 9 1063 1089 950
intro 1090
gen 1091
mp 1066 1075 1092
gen 1093
mp 16 1062 1094
intro 1095
+ 6 90
s 609
= 1097 1098
imp 10 1099
all 1100
+ 90 0
= 1102 359
ind 10
+ 6 0
= 1105 1
subst 573 1 358 1018 598
add0 90
law 1108
subst 1106 90 359 1107 1109
mp 1103 1104 1110
+ 98 6
= 1112 1
s 7
s 625
= 1115 1
s 9
s 1035
= 1118 90
refl 1117
law 1120
subst 1119 9 609 1039 1121
= 1115 90
refl 1114
law 1124
subst 1123 7 9 143 1125
subst 1116 1117 1098 1122 1126
addS 6 1
law 1128
subst 1113 1114 1098 1127 1129
intro 1130
gen 1131
mp 1101 1111 1132
gen 1133
mp 12 1096 1134
intro 1135
+ 0 90
= 1137 90
imp 3 1138
all 1139
+ 0 0
= 1141 0
ind 3
add0 0
law 1144
mp 1142 1143 1145
+ 0 6
= 1147 1
s 2
s 1069
= 1150 90
refl 1149
law 1152
subst 1151 2 1 143 1153
addS 0 1
law 1155
subst 1148 1149 90 1154 1156
intro 1157
gen 1158
mp 1140 1146 1159
mp 4 1136 1160"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ 0)) → False)) → False) → ((((((∀ n2 : Nat, (((n0 + n2) = 0) → False)) → False) → ((n0 + n1) = 0)) → ((((∀ n2 : Nat, (((0 + n2) = n0) → False)) → False) → (n1 = 0)) → False)) → False) → (((n0 = 0) → ((n1 = 0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ 0))) → ((((∃ n2 : Nat, ((n0 + n2) = 0)) → ((n0 + n1) = 0)) ∧ ((∃ n2 : Nat, ((0 + n2) = n0)) → (n1 = 0))) → ((n0 = 0) ∧ (n1 = 0)))))) :=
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
