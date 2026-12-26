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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 24 6
s 101
+ 102 2
s 24
* 104 0
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 4 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
imp 64 119
imp 30 120
all 121
all 122
imp 23 10
imp 123 124
imp 125 10
imp 126 10
imp 100 127
imp 128 10
imp 129 10
all 130
imp 131 10
imp 132 10
all 133
imp 134 10
imp 135 10
all 136
imp 137 10
all 138
* 83 14
s 140
= 85 141
imp 142 10
all 143
imp 144 10
* 2 141
+ 146 83
= 0 147
imp 148 10
all 149
imp 150 10
imp 151 10
imp 145 152
imp 153 10
= 32 141
imp 155 10
all 156
imp 157 10
+ 146 6
= 0 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 158 164
imp 165 10
= 2 83
imp 166 167
imp 154 168
all 169
all 170
all 171
+ 5 2
v n10
= 173 174
imp 175 10
all 176
imp 177 10
+ 83 2
= 179 141
imp 180 10
all 181
imp 182 10
+ 146 82
= 0 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 183 189
imp 190 10
v n5
+ 192 2
v n9
= 193 194
imp 195 10
all 196
imp 197 10
+ 4 0
= 199 40
s 194
+ 201 2
= 202 192
imp 203 10
all 204
imp 205 10
= 14 82
imp 206 207
+ 40 0
v n12
= 209 210
v n17
= 25 212
imp 213 10
all 214
imp 215 10
imp 216 120
all 217
all 218
s 192
+ 220 2
v n15
s 222
* 223 6
s 224
= 221 225
imp 226 10
all 227
imp 228 10
* 2 225
+ 230 192
= 14 231
imp 232 10
all 233
imp 234 10
imp 235 10
imp 229 236
imp 237 10
imp 238 10
imp 219 239
imp 240 10
imp 241 10
imp 100 242
imp 243 10
imp 244 10
all 245
imp 246 10
imp 247 10
all 248
imp 249 10
v n13
= 25 251
imp 252 10
all 253
imp 254 10
imp 255 120
all 256
all 257
v n11
s 259
* 260 6
s 261
= 173 262
imp 263 10
all 264
imp 265 10
* 2 262
+ 267 4
= 14 268
imp 269 10
all 270
imp 271 10
imp 272 10
imp 266 273
imp 274 10
imp 275 10
imp 258 276
imp 277 10
imp 278 10
imp 100 279
imp 280 10
imp 281 10
all 282
imp 283 10
imp 284 10
all 285
imp 286 10
= 25 40
imp 288 10
all 289
imp 290 10
imp 291 120
all 292
all 293
s 26
* 295 6
s 296
= 3 297
imp 298 10
all 299
imp 300 10
* 2 297
+ 302 0
= 14 303
imp 304 10
all 305
imp 306 10
imp 307 10
imp 301 308
imp 309 10
imp 310 10
imp 294 311
imp 312 10
imp 313 10
imp 100 314
imp 315 10
imp 316 10
all 317
imp 318 10
imp 319 10
all 320
imp 321 10
* 6 2
* 323 26
= 324 14
imp 325 10
imp 322 326
imp 327 10
imp 328 10
imp 287 329
imp 330 10
imp 331 10
imp 250 332
imp 333 10
imp 334 10
imp 211 335
imp 336 10
imp 337 10
all 338
imp 339 10
imp 340 10
all 341
imp 342 10
imp 343 10
all 344
imp 345 10
imp 346 10
all 347
imp 348 10
imp 198 349
imp 350 10
imp 208 351
imp 352 10
v n16
* 5 354
s 355
= 25 356
imp 357 10
all 358
imp 359 10
* 2 356
+ 361 14
= 212 362
imp 363 10
all 364
imp 365 10
imp 366 10
imp 360 367
imp 368 10
* 220 33
s 370
= 32 371
imp 372 10
all 373
imp 374 10
* 2 371
+ 376 6
= 40 377
imp 378 10
all 379
imp 380 10
imp 381 10
imp 375 382
imp 383 10
* 0 14
+ 6 385
s 386
+ 387 2
s 220
* 389 33
s 390
= 388 391
imp 392 10
all 393
imp 394 10
* 2 391
+ 396 386
= 40 397
imp 398 10
all 399
imp 400 10
imp 401 10
imp 395 402
imp 403 10
imp 384 404
imp 369 405
imp 353 406
imp 200 407
imp 198 408
all 409
all 410
all 411
all 412
all 413
s 5
* 415 14
s 416
= 32 417
imp 418 10
all 419
imp 420 10
* 2 417
+ 422 6
= 0 423
imp 424 10
all 425
imp 426 10
imp 427 10
imp 421 428
imp 429 10
* 415 259
s 431
= 32 432
imp 433 10
all 434
imp 435 10
* 2 432
+ 437 6
= 210 438
imp 439 10
all 440
imp 441 10
imp 442 10
imp 436 443
imp 444 10
imp 430 445
imp 414 446
imp 191 447
imp 178 448
all 449
all 450
all 451
all 452
= 221 26
imp 454 10
all 455
imp 456 10
* 83 0
s 458
= 179 459
imp 460 10
all 461
imp 462 10
* 2 459
+ 464 82
= 4 465
imp 466 10
all 467
imp 468 10
imp 469 10
imp 463 470
imp 471 10
= 193 174
imp 473 10
all 474
imp 475 10
= 199 194
s 174
+ 478 2
= 479 192
imp 480 10
all 481
imp 482 10
imp 483 207
= 209 251
v n18
= 25 486
imp 487 10
all 488
imp 489 10
imp 490 120
all 491
all 492
s 354
* 494 6
s 495
= 221 496
imp 497 10
all 498
imp 499 10
* 2 496
+ 501 192
= 14 502
imp 503 10
all 504
imp 505 10
imp 506 10
imp 500 507
imp 508 10
imp 509 10
imp 493 510
imp 511 10
imp 512 10
imp 100 513
imp 514 10
imp 515 10
all 516
imp 517 10
imp 518 10
all 519
imp 520 10
imp 521 332
imp 522 10
imp 523 10
imp 485 524
imp 525 10
imp 526 10
all 527
imp 528 10
imp 529 10
all 530
imp 531 10
imp 532 10
all 533
imp 534 10
imp 535 10
all 536
imp 537 10
imp 476 538
imp 539 10
imp 484 540
imp 541 10
* 5 210
s 543
= 25 544
imp 545 10
all 546
imp 547 10
* 2 544
+ 549 14
= 251 550
imp 551 10
all 552
imp 553 10
imp 554 10
imp 548 555
imp 556 10
* 220 40
s 558
= 32 559
imp 560 10
all 561
imp 562 10
* 2 559
+ 564 6
= 194 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 563 570
imp 571 10
* 389 40
s 573
= 388 574
imp 575 10
all 576
imp 577 10
* 2 574
+ 579 386
= 194 580
imp 581 10
all 582
imp 583 10
imp 584 10
imp 578 585
imp 586 10
imp 572 587
imp 557 588
imp 542 589
imp 477 590
imp 476 591
all 592
all 593
all 594
all 595
all 596
* 389 0
s 598
= 25 599
imp 600 10
all 601
imp 602 10
* 2 599
+ 604 14
= 4 605
imp 606 10
all 607
imp 608 10
imp 609 10
imp 603 610
imp 611 10
= 32 391
imp 613 10
all 614
imp 615 10
+ 396 6
= 40 617
imp 618 10
all 619
imp 620 10
imp 621 10
imp 616 622
imp 623 10
= 2 6
imp 624 625
imp 612 626
imp 597 627
imp 472 628
imp 457 629
imp 453 630
all 631
all 632
all 633
all 634
all 635
all 636
all 637
all 638
* 83 4
s 640
= 85 641
imp 642 10
all 643
imp 644 10
* 2 641
+ 646 83
= 192 647
imp 648 10
all 649
imp 650 10
imp 651 10
imp 645 652
imp 653 10
= 193 82
imp 655 10
all 656
imp 657 10
= 199 82
= 179 192
imp 660 10
all 661
imp 662 10
imp 663 207
= 209 82
= 25 82
imp 666 10
all 667
imp 668 10
imp 669 120
all 670
all 671
= 221 87
imp 673 10
all 674
imp 675 10
+ 92 192
= 14 677
imp 678 10
all 679
imp 680 10
imp 681 10
imp 676 682
imp 683 10
imp 684 10
imp 672 685
imp 686 10
imp 687 10
imp 100 688
imp 689 10
imp 690 10
all 691
imp 692 10
imp 693 10
all 694
imp 695 10
imp 696 332
imp 697 10
imp 698 10
imp 665 699
imp 700 10
imp 701 10
all 702
imp 703 10
imp 704 10
all 705
imp 706 10
imp 707 10
all 708
imp 709 10
imp 710 10
all 711
imp 712 10
imp 658 713
imp 714 10
imp 664 715
imp 716 10
* 5 194
s 718
= 25 719
imp 720 10
all 721
imp 722 10
* 2 719
+ 724 14
= 174 725
imp 726 10
all 727
imp 728 10
imp 729 10
imp 723 730
imp 731 10
imp 732 405
imp 717 733
imp 659 734
imp 658 735
all 736
all 737
all 738
all 739
all 740
* 84 14
s 742
= 32 743
imp 744 10
all 745
imp 746 10
* 2 743
+ 748 6
= 0 749
imp 750 10
all 751
imp 752 10
imp 753 10
imp 747 754
imp 755 10
imp 756 167
imp 741 757
imp 191 758
imp 654 759
all 760
all 761
all 762
all 763
all 764
* 84 4
s 766
= 85 767
imp 768 10
all 769
imp 770 10
* 2 767
+ 772 83
= 192 773
imp 774 10
all 775
imp 776 10
imp 777 10
imp 771 778
imp 779 10
= 193 83
imp 781 10
all 782
imp 783 10
= 199 83
= 85 192
imp 786 10
all 787
imp 788 10
imp 789 207
= 209 83
= 25 83
imp 792 10
all 793
imp 794 10
imp 795 120
all 796
all 797
* 84 6
s 799
= 221 800
imp 801 10
all 802
imp 803 10
* 2 800
+ 805 192
= 14 806
imp 807 10
all 808
imp 809 10
imp 810 10
imp 804 811
imp 812 10
imp 813 10
imp 798 814
imp 815 10
imp 816 10
imp 100 817
imp 818 10
imp 819 10
all 820
imp 821 10
imp 822 10
all 823
imp 824 10
imp 825 332
imp 826 10
imp 827 10
imp 791 828
imp 829 10
imp 830 10
all 831
imp 832 10
imp 833 10
all 834
imp 835 10
imp 836 10
all 837
imp 838 10
imp 839 10
all 840
imp 841 10
imp 784 842
imp 843 10
imp 790 844
imp 845 10
imp 846 733
imp 785 847
imp 784 848
all 849
all 850
all 851
all 852
all 853
s 84
* 855 14
s 856
= 32 857
imp 858 10
all 859
imp 860 10
* 2 857
+ 862 6
= 0 863
imp 864 10
all 865
imp 866 10
imp 867 10
imp 861 868
imp 869 10
= 2 84
imp 870 871
imp 854 872
imp 191 873
imp 780 874
imp 654 875
all 876
all 877
all 878
all 879
all 880
imp 881 10
imp 765 882
imp 883 10
imp 884 10
imp 639 885
imp 886 10
imp 887 10
imp 172 888
imp 889 10
imp 890 10
imp 139 891
imp 892 10
imp 893 10
imp 81 894
imp 895 10"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 112 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 173 108
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 112
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 121 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 112
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 168 112
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 127
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 127 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 197
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 112 17
* 363 59
* 148 70
= 364 365
all 366
all 367
all 368
all 369
= 231 127
imp 371 89
all 372
imp 373 89
= 8 127
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 112
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 168 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 112
imp 428 89
all 429
imp 430 89
imp 204 431
imp 244 432
all 433
= 7 112
imp 435 89
all 436
imp 437 89
* 6 127
s 439
* 440 1
* 298 127
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 169 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 112
imp 505 89
all 506
imp 507 89
= 59 127
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 169 379
imp 523 89
all 524
imp 525 89
v n6
* 168 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 112 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 200 394
all 573
all 574
s 127
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 112
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 204
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 169 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 127
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 127
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 104
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 104
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 128 5
imp 647 89
all 648
imp 649 89
* 168 127
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 112 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 112
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 169 527
imp 695 89
all 696
imp 697 89
* 168 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
s 51
+ 732 1
* 51 5
s 734
= 733 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 51
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 169 0
imp 749 89
all 750
imp 751 89
* 168 5
s 753
+ 754 1
s 168
* 756 112
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 753
= 127 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 340 771
imp 752 772
all 773
all 774
imp 748 89
imp 775 776
imp 777 89
imp 778 89
imp 748 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
* 168 705
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 543
imp 526 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 379 658
imp 812 89
all 813
imp 814 89
imp 815 89
imp 656 816
imp 817 89
imp 818 543
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 698 772
all 829
all 830
imp 694 89
imp 831 832
imp 833 89
imp 834 89
imp 748 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 527
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 772
all 849
all 850
* 576 112
s 852
+ 853 1
s 576
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 748 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
* 51 17
s 890
= 733 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 51
= 112 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
= 7 891
imp 905 89
all 906
imp 907 89
+ 896 5
= 112 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 908 914
imp 915 89
= 1 51
imp 916 917
imp 904 918
all 919
all 920
all 921
v n10
= 577 923
imp 924 89
all 925
imp 926 89
= 231 891
imp 928 89
all 929
imp 930 89
+ 896 0
= 112 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
+ 379 1
= 940 794
imp 941 89
all 942
imp 943 89
+ 127 112
= 945 705
s 794
+ 947 1
= 948 379
imp 949 89
all 950
imp 951 89
= 17 0
imp 952 953
+ 705 112
v n12
= 955 956
v n17
= 169 958
imp 959 89
all 960
imp 961 89
imp 962 772
all 963
all 964
+ 578 1
v n15
s 967
* 968 5
s 969
= 966 970
imp 971 89
all 972
imp 973 89
* 1 970
+ 975 379
= 17 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 974 981
imp 982 89
imp 983 89
imp 965 984
imp 985 89
imp 986 89
imp 748 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
v n13
= 169 996
imp 997 89
all 998
imp 999 89
imp 1000 772
all 1001
all 1002
v n11
s 1004
* 1005 5
s 1006
= 577 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 127
= 17 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
imp 1020 89
imp 1003 1021
imp 1022 89
imp 1023 89
imp 748 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
= 169 705
imp 1033 89
all 1034
imp 1035 89
imp 1036 772
all 1037
all 1038
* 844 5
s 1040
= 680 1041
imp 1042 89
all 1043
imp 1044 89
* 1 1041
+ 1046 112
= 17 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1045 1052
imp 1053 89
imp 1054 89
imp 1039 1055
imp 1056 89
imp 1057 89
imp 748 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
* 59 527
= 1067 17
imp 1068 89
imp 1066 1069
imp 1070 89
imp 1071 89
imp 1032 1072
imp 1073 89
imp 1074 89
imp 995 1075
imp 1076 89
imp 1077 89
imp 957 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 944 1092
imp 1093 89
imp 954 1094
imp 1095 89
v n16
* 576 1097
s 1098
= 169 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 17
= 958 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
* 578 534
s 1113
= 7 1114
imp 1115 89
all 1116
imp 1117 89
* 1 1114
+ 1119 5
= 705 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1118 1125
imp 1126 89
+ 5 363
s 1128
+ 1129 1
s 578
* 1131 534
s 1132
= 1130 1133
imp 1134 89
all 1135
imp 1136 89
* 1 1133
+ 1138 1128
= 705 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1137 1144
imp 1145 89
imp 1127 1146
imp 1112 1147
imp 1096 1148
imp 946 1149
imp 944 1150
all 1151
all 1152
all 1153
all 1154
all 1155
* 855 17
s 1157
= 7 1158
imp 1159 89
all 1160
imp 1161 89
* 1 1158
+ 1163 5
= 112 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1162 1169
imp 1170 89
* 855 1004
s 1172
= 7 1173
imp 1174 89
all 1175
imp 1176 89
* 1 1173
+ 1178 5
= 956 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
imp 1177 1184
imp 1185 89
imp 1171 1186
imp 1156 1187
imp 939 1188
imp 927 1189
all 1190
all 1191
all 1192
all 1193
= 966 527
imp 1195 89
all 1196
imp 1197 89
* 51 112
s 1199
= 231 1200
imp 1201 89
all 1202
imp 1203 89
* 1 1200
+ 1205 0
= 127 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1204 1211
imp 1212 89
= 940 923
imp 1214 89
all 1215
imp 1216 89
= 945 794
s 923
+ 1219 1
= 1220 379
imp 1221 89
all 1222
imp 1223 89
imp 1224 953
= 955 996
v n18
= 169 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 772
all 1232
all 1233
s 1097
* 1235 5
s 1236
= 966 1237
imp 1238 89
all 1239
imp 1240 89
* 1 1237
+ 1242 379
= 17 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
imp 1250 89
imp 1234 1251
imp 1252 89
imp 1253 89
imp 748 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 1075
imp 1263 89
imp 1264 89
imp 1226 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1217 1279
imp 1280 89
imp 1225 1281
imp 1282 89
* 576 956
s 1284
= 169 1285
imp 1286 89
all 1287
imp 1288 89
* 1 1285
+ 1290 17
= 996 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1289 1296
imp 1297 89
* 578 705
s 1299
= 7 1300
imp 1301 89
all 1302
imp 1303 89
* 1 1300
+ 1305 5
= 794 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1304 1311
imp 1312 89
* 1131 705
s 1314
= 1130 1315
imp 1316 89
all 1317
imp 1318 89
* 1 1315
+ 1320 1128
= 794 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1319 1326
imp 1327 89
imp 1313 1328
imp 1298 1329
imp 1283 1330
imp 1218 1331
imp 1217 1332
all 1333
all 1334
all 1335
all 1336
all 1337
* 1131 112
s 1339
= 169 1340
imp 1341 89
all 1342
imp 1343 89
* 1 1340
+ 1345 17
= 127 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
= 7 1133
imp 1354 89
all 1355
imp 1356 89
+ 1138 5
= 705 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1357 1363
imp 1364 89
= 1 5
imp 1365 1366
imp 1353 1367
imp 1338 1368
imp 1213 1369
imp 1198 1370
imp 1194 1371
all 1372
all 1373
all 1374
all 1375
all 1376
all 1377
all 1378
all 1379
= 0 0
imp 186 1381
= 945 379
= 169 923
imp 1384 89
all 1385
imp 1386 89
imp 1387 772
all 1388
all 1389
s 705
* 1391 5
s 1392
= 966 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 379
= 17 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1406 89
imp 1390 1407
imp 1408 89
imp 1409 89
imp 748 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
= 169 794
imp 1419 89
all 1420
imp 1421 89
imp 1422 772
all 1423
all 1424
s 534
* 1426 5
s 1427
= 577 1428
imp 1429 89
all 1430
imp 1431 89
* 1 1428
+ 1433 127
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1432 1439
imp 1440 89
imp 1441 89
imp 1425 1442
imp 1443 89
imp 1444 89
imp 748 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
* 59 0
= 1454 17
imp 1455 89
imp 1066 1456
imp 1457 89
imp 1458 89
imp 1453 1459
imp 1460 89
imp 1461 89
imp 1418 1462
imp 1463 89
imp 1464 89
imp 1383 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 204 1479
imp 1480 89
imp 1382 1481
imp 1482 89
imp 186 1483
all 1484
all 1485
+ 379 112
= 1487 527
= 169 1004
imp 1489 89
all 1490
imp 1491 89
imp 1492 772
all 1493
all 1494
* 947 5
s 1496
= 966 1497
imp 1498 89
all 1499
imp 1500 89
* 1 1497
+ 1502 379
= 17 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1501 1508
imp 1509 89
imp 1510 89
imp 1495 1511
imp 1512 89
imp 1513 89
imp 748 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
= 577 1393
imp 1523 89
all 1524
imp 1525 89
+ 1398 127
= 17 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1526 1532
imp 1533 89
imp 1534 89
imp 1390 1535
imp 1536 89
imp 1537 89
imp 748 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
* 59 127
= 1547 17
+ 1426 1
= 1549 527
imp 1550 89
all 1551
imp 1552 89
= 127 0
imp 1553 1554
+ 527 1
= 1556 534
imp 1557 89
all 1558
imp 1559 89
+ 794 112
= 1561 923
= 169 967
imp 1563 89
all 1564
imp 1565 89
imp 1566 772
all 1567
all 1568
s 996
* 1570 5
s 1571
= 966 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 379
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
imp 1585 89
imp 1569 1586
imp 1587 89
imp 1588 89
imp 748 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
v n14
= 169 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 772
all 1603
all 1604
s 956
* 1606 5
s 1607
= 577 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 127
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
imp 1621 89
imp 1605 1622
imp 1623 89
imp 1624 89
imp 748 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
* 59 705
= 1634 17
imp 1635 89
imp 1066 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 1641 89
imp 1597 1642
imp 1643 89
imp 1644 89
imp 1562 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1560 1659
imp 1660 89
imp 1555 1661
imp 1662 89
imp 1548 1663
imp 1066 1664
imp 1546 1665
imp 1522 1666
imp 1488 1667
all 1668
all 1669
all 1670
all 1671
all 1672
all 1673
all 1674
= 7 0
imp 1676 89
all 1677
imp 1678 89
= 51 0
imp 1679 1680
+ 0 112
= 1682 127
= 966 1428
imp 1684 89
all 1685
imp 1686 89
+ 1433 379
= 17 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1694 89
imp 1695 89
imp 1425 1696
imp 1697 89
imp 1698 89
imp 748 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
= 577 735
imp 1708 89
all 1709
imp 1710 89
+ 740 127
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
imp 1719 89
imp 775 1720
imp 1721 89
imp 1722 89
imp 748 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
* 59 51
= 1732 17
imp 1733 89
imp 1066 1734
imp 1735 89
imp 1736 89
imp 1731 1737
imp 1738 89
imp 1739 89
imp 1707 1740
imp 1741 89
imp 1742 89
imp 1683 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 97 1757
imp 1758 89
imp 1681 1759
imp 1760 89
all 1761
imp 186 89
imp 1763 204
all 1764
all 1765
= 680 735
imp 1767 89
all 1768
imp 1769 89
+ 740 112
= 17 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1770 1776
imp 1777 89
imp 1778 89
imp 775 1779
imp 1780 89
imp 1781 89
imp 748 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 917
all 1791
= 680 857
imp 1793 89
all 1794
imp 1795 89
+ 862 112
= 17 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1796 1802
imp 1803 89
imp 1804 89
imp 851 1805
imp 1806 89
imp 1807 89
imp 748 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
= 169 534
imp 1817 89
all 1818
imp 1819 89
imp 1820 772
all 1821
all 1822
* 578 5
s 1824
= 680 1825
imp 1826 89
all 1827
imp 1828 89
* 1 1825
+ 1830 112
= 17 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1829 1836
imp 1837 89
imp 1838 89
imp 1823 1839
imp 1840 89
imp 1841 89
imp 748 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
* 168 1
= 5 1851
imp 1852 89
imp 1850 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1816 1858
all 1859
all 1860
= 577 1825
imp 1862 89
all 1863
imp 1864 89
+ 1830 127
= 17 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1865 1871
imp 1872 89
imp 1873 89
imp 1823 1874
imp 1875 89
imp 1876 89
imp 748 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1850 104
imp 1885 1886
all 1887
all 1888
all 1889
imp 1066 1548
imp 1546 1891
imp 1522 1892
imp 1488 1893
imp 1663 1894
all 1895
all 1896
all 1897
all 1898
all 1899
all 1900
all 1901
+ 298 17
= 1903 127
= 966 127
imp 1905 89
all 1906
imp 1907 89
= 5 0
imp 1908 1909
= 128 379
imp 1911 89
all 1912
imp 1913 89
+ 534 112
= 1915 705
= 966 1007
imp 1917 89
all 1918
imp 1919 89
+ 1012 379
= 17 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1927 89
imp 1928 89
imp 1003 1929
imp 1930 89
imp 1931 89
imp 748 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
= 169 956
imp 1941 89
all 1942
imp 1943 89
imp 1944 772
all 1945
all 1946
* 1219 5
s 1948
= 577 1949
imp 1950 89
all 1951
imp 1952 89
* 1 1949
+ 1954 127
= 17 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1953 1960
imp 1961 89
imp 1962 89
imp 1947 1963
imp 1964 89
imp 1965 89
imp 748 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
* 59 379
= 1975 17
imp 1976 89
imp 1066 1977
imp 1978 89
imp 1979 89
imp 1974 1980
imp 1981 89
imp 1982 89
imp 1940 1983
imp 1984 89
imp 1985 89
imp 1916 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 1914 2000
imp 2001 89
imp 1910 2002
imp 2003 89
= 966 576
imp 2005 89
all 2006
imp 2007 89
imp 2008 191
= 577 379
imp 2010 89
all 2011
imp 2012 89
+ 1426 112
= 2014 705
= 169 1606
imp 2016 89
all 2017
imp 2018 89
imp 2019 772
all 2020
all 2021
s 1219
* 2023 5
s 2024
= 577 2025
imp 2026 89
all 2027
imp 2028 89
* 1 2025
+ 2030 127
= 17 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2029 2036
imp 2037 89
imp 2038 89
imp 2022 2039
imp 2040 89
imp 2041 89
imp 748 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 1548 89
imp 1066 2051
imp 2052 89
imp 2053 89
imp 2050 2054
imp 2055 89
imp 2056 89
imp 1940 2057
imp 2058 89
imp 2059 89
imp 2015 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2013 2074
imp 2075 89
imp 2009 2076
imp 2077 89
+ 1131 1
= 2079 576
imp 2080 89
all 2081
imp 2082 89
imp 2083 216
= 2014 1391
= 169 1570
imp 2086 89
all 2087
imp 2088 89
imp 2089 772
all 2090
all 2091
s 1005
* 2093 5
s 2094
= 966 2095
imp 2096 89
all 2097
imp 2098 89
* 1 2095
+ 2100 379
= 17 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2099 2106
imp 2107 89
imp 2108 89
imp 2092 2109
imp 2110 89
imp 2111 89
imp 748 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
+ 379 127
* 59 2121
= 2122 17
imp 2123 89
imp 1066 2124
imp 2125 89
imp 2126 89
imp 2050 2127
imp 2128 89
imp 2129 89
imp 2120 2130
imp 2131 89
imp 2132 89
imp 2085 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 582 2147
imp 2148 89
imp 2084 2149
imp 2150 89
imp 2078 2151
imp 2004 2152
imp 1904 2153
all 2154
all 2155
all 2156
all 2157
all 2158
imp 843 244
all 2160
all 2161
= 680 17
imp 2163 89
all 2164
imp 2165 89
imp 2166 191
imp 1546 2054
imp 2168 89
imp 2169 89
imp 1522 2170
imp 2171 89
imp 2172 89
imp 1488 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 390 2187
imp 2188 89
imp 2167 2189
imp 2190 89
imp 2191 191
imp 2166 2192
all 2193
all 2194
all 2195
= 577 112
imp 2197 89
all 2198
imp 2199 89
imp 2200 1909
= 113 127
imp 2202 89
all 2203
imp 2204 89
+ 527 112
= 2206 534
= 966 1949
imp 2208 89
all 2209
imp 2210 89
+ 1954 379
= 17 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2211 2217
imp 2218 89
imp 2219 89
imp 1947 2220
imp 2221 89
imp 2222 89
imp 748 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
= 577 1497
imp 2232 89
all 2233
imp 2234 89
+ 1502 127
= 17 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2235 2241
imp 2242 89
imp 2243 89
imp 1495 2244
imp 2245 89
imp 2246 89
imp 748 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 1980
imp 2256 89
imp 2257 89
imp 2231 2258
imp 2259 89
imp 2260 89
imp 2207 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2205 2275
imp 2276 89
imp 2201 2277
imp 2278 89
imp 2200 191
imp 2255 2054
imp 2281 89
imp 2282 89
imp 2231 2283
imp 2284 89
imp 2285 89
imp 2207 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2205 2300
imp 2301 89
imp 2280 2302
imp 2303 89
imp 2304 104
imp 2279 2305
all 2306
all 2307
all 2308
all 2309
imp 180 1680
= 945 127
imp 1453 1737
imp 2313 89
imp 2314 89
imp 1707 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 92 2332
imp 2333 89
imp 2311 2334
imp 2335 89
all 2336
= 577 298
imp 2338 89
all 2339
imp 2340 89
imp 2341 191
= 680 127
imp 2343 89
all 2344
imp 2345 89
+ 844 112
= 2347 534
= 169 1005
imp 2349 89
all 2350
imp 2351 89
imp 2352 772
all 2353
all 2354
s 947
* 2356 5
s 2357
= 577 2358
imp 2359 89
all 2360
imp 2361 89
* 1 2358
+ 2363 127
= 17 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
imp 2371 89
imp 2355 2372
imp 2373 89
imp 2374 89
imp 748 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 2054
imp 2384 89
imp 2385 89
imp 2231 2386
imp 2387 89
imp 2388 89
imp 2348 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2346 2403
imp 2404 89
imp 2342 2405
imp 2406 89
+ 855 1
= 2408 298
imp 2409 89
all 2410
imp 2411 89
imp 2412 216
= 680 576
imp 2414 89
all 2415
imp 2416 89
= 2347 1426
= 966 2025
imp 2419 89
all 2420
imp 2421 89
+ 2030 379
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 2430 89
imp 2022 2431
imp 2432 89
imp 2433 89
imp 748 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2383 2127
imp 2443 89
imp 2444 89
imp 2442 2445
imp 2446 89
imp 2447 89
imp 2418 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2417 2462
imp 2463 89
imp 2413 2464
imp 2465 89
imp 2407 2466
imp 2279 2467
all 2468
all 2469
all 2470
all 2471
imp 2191 89
all 2473
imp 2474 89
all 2475
all 2476
imp 752 191
= 2 17
imp 2479 89
all 2480
imp 2481 89
= 1682 379
imp 1731 2054
imp 2484 89
imp 2485 89
imp 1418 2486
imp 2487 89
imp 2488 89
imp 2483 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2482 2503
imp 2504 89
imp 2478 2505
imp 2506 89
imp 2507 917
all 2508
all 2509
* 51 127
s 2511
= 733 2512
imp 2513 89
all 2514
imp 2515 89
* 1 2512
+ 2517 51
= 379 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2516 2523
imp 2524 89
= 940 0
imp 2526 89
all 2527
imp 2528 89
= 945 0
= 231 379
imp 2531 89
all 2532
imp 2533 89
imp 2534 953
= 955 0
= 966 735
imp 2537 89
all 2538
imp 2539 89
+ 740 379
= 17 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2540 2546
imp 2547 89
imp 2548 89
imp 775 2549
imp 2550 89
imp 2551 89
imp 748 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 1075
imp 2561 89
imp 2562 89
imp 2536 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2529 2577
imp 2578 89
imp 2535 2579
imp 2580 89
* 576 794
s 2582
= 169 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 17
= 923 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2596 1147
imp 2581 2597
imp 2530 2598
imp 2529 2599
all 2600
all 2601
all 2602
all 2603
all 2604
* 732 17
s 2606
= 7 2607
imp 2608 89
all 2609
imp 2610 89
* 1 2607
+ 2612 5
= 112 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2611 2618
imp 2619 89
imp 2620 917
imp 2605 2621
imp 939 2622
imp 2525 2623
all 2624
all 2625
all 2626
all 2627
all 2628
= 169 17
imp 2630 89
all 2631
imp 2632 89
imp 2633 191
= 25 17
imp 2635 89
all 2636
imp 2637 89
= 1487 379
imp 1418 2170
imp 2640 89
imp 2641 89
imp 2639 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2638 2656
imp 2657 89
imp 2634 2658
imp 2659 89
imp 2660 917
all 2661
all 2662
* 732 127
s 2664
= 733 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 51
= 379 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
= 940 51
imp 2679 89
all 2680
imp 2681 89
= 945 51
= 733 379
imp 2684 89
all 2685
imp 2686 89
imp 2687 953
= 955 51
= 169 51
imp 2690 89
all 2691
imp 2692 89
imp 2693 772
all 2694
all 2695
* 732 5
s 2697
= 966 2698
imp 2699 89
all 2700
imp 2701 89
* 1 2698
+ 2703 379
= 17 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 2702 2709
imp 2710 89
imp 2711 89
imp 2696 2712
imp 2713 89
imp 2714 89
imp 748 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 1075
imp 2724 89
imp 2725 89
imp 2689 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2682 2740
imp 2741 89
imp 2688 2742
imp 2743 89
imp 2744 2597
imp 2683 2745
imp 2682 2746
all 2747
all 2748
all 2749
all 2750
all 2751
s 732
* 2753 17
s 2754
= 7 2755
imp 2756 89
all 2757
imp 2758 89
* 1 2755
+ 2760 5
= 112 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2759 2766
imp 2767 89
= 1 732
imp 2768 2769
imp 2752 2770
imp 939 2771
imp 2678 2772
imp 2525 2773
all 2774
all 2775
all 2776
all 2777
all 2778
imp 2779 89
imp 2629 2780
imp 2781 89
imp 2782 89
imp 1380 2783
imp 2784 89
imp 2785 89
imp 922 2786
imp 2787 89
imp 2788 89
imp 889 2789
imp 2790 89
hyp
mp 731 2792 2792
mp 889 2792 2792
mp 922 2792 2792
mp 1380 2792 2792
mp 2629 2792 2792
mp 2779 2797 2792
intro 2798
mp 2782 2796 2799
intro 2800
mp 2785 2795 2801
intro 2802
mp 2788 2794 2803
intro 2804
mp 2791 2793 2805
intro 2806
intro 2807
= 733 0
imp 2809 89
all 2810
imp 2811 89
imp 2812 191
= 2 51
imp 2814 89
all 2815
imp 2816 89
= 1682 51
imp 2723 2486
imp 2819 89
imp 2820 89
imp 2818 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2817 2835
imp 2836 89
imp 2813 2837
imp 2838 89
imp 2839 89
all 2840
= 733 17
imp 2842 89
all 2843
imp 2844 89
imp 2845 191
= 25 51
imp 2847 89
all 2848
imp 2849 89
= 1487 51
imp 2723 2170
imp 2852 89
imp 2853 89
imp 2851 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2850 2868
imp 2869 89
imp 2846 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
spec 2476 51 2792
spec 2875 0 2876
= 5 732
= 733 51
imp 2879 89
all 2880
imp 2881 89
imp 2882 191
= 231 51
imp 2884 89
all 2885
imp 2886 89
+ 51 112
= 2888 51
= 577 2698
imp 2890 89
all 2891
imp 2892 89
+ 2703 127
= 17 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 89
imp 2696 2902
imp 2903 89
imp 2904 89
imp 748 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 2054
imp 2914 89
imp 2915 89
imp 2723 2916
imp 2917 89
imp 2918 89
imp 2889 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2887 2933
imp 2934 89
imp 2883 2935
imp 2936 89
imp 2937 89
all 2938
spec 2875 51 2876
= 17 732
= 112 1
* 5 51
+ 0 2943
+ 2944 52
+ 0 52
+ 2946 2943
= 2947 732
= 1 17
imp 2812 1909
imp 1731 1980
imp 2951 89
imp 2952 89
imp 2723 2953
imp 2954 89
imp 2955 89
imp 2818 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2817 2970
imp 2971 89
imp 2950 2972
imp 2973 89
imp 2839 917
spec 2509 51 2792
spec 2975 5 2976
mp 2974 2977 2792
refl 5
law 2979
subst 2949 5 51 2978 2980
* 51 51
+ 0 2982
+ 2983 52
= 2984 732
imp 2937 917
spec 2662 51 2792
spec 2986 1 2987
mp 2937 2988 2792
refl 1
law 2990
subst 1366 1 51 2989 2991
+ 2983 2982
= 2993 1
+ 51 51
= 1 2995
= 2995 1
+ 51 0
s 2998
= 2999 193
add0 51
law 3001
refl 2999
law 3003
subst 3000 2998 51 3002 3004
addS 51 0
law 3006
subst 2997 2999 732 3005 3007
refl 2995
law 3009
subst 2996 2995 732 3008 3010
refl 732
law 3012
subst 2769 732 2995 3011 3013
+ 51 2982
= 3015 231
spec 56 51 2792
refl 3015
law 3018
subst 3016 2982 51 3017 3019
+ 1 2982
= 2993 3021
= 2983 1
+ 0 51
spec 3 51 2792
= 2983 2
refl 2983
law 3027
subst 3026 2982 51 3017 3028
subst 3023 3024 51 3025 3029
refl 2993
law 3031
subst 3022 2983 51 3030 3032
subst 2994 3015 2995 3020 3033
subst 2994 2995 732 3014 3034
subst 2985 51 1 2992 3035
subst 2948 51 5 2981 3036
* 17 51
+ 0 3038
+ 3039 2943
s 3040
+ 3041 1
* 2753 127
s 3043
= 3042 3044
imp 3045 89
all 3046
imp 3047 89
* 1 3044
+ 3049 3040
= 379 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3048 3055
imp 3056 89
= 680 3044
imp 3058 89
all 3059
imp 3060 89
+ 3049 112
= 379 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
* 2753 379
s 3070
= 577 3071
imp 3072 89
all 3073
imp 3074 89
* 1 3071
+ 3076 127
= 527 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3075 3082
imp 3083 89
= 7 3071
imp 3085 89
all 3086
imp 3087 89
+ 3076 5
= 527 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3088 3094
imp 3095 89
imp 3096 2942
imp 3084 3097
* 2753 527
s 3099
= 169 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 17
= 534 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
= 7 3100
imp 3114 89
all 3115
imp 3116 89
+ 3105 5
= 534 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
imp 3125 104
imp 3113 3126
all 3127
* 298 534
s 3129
= 169 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 17
= 705 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
= 7 3130
imp 3144 89
all 3145
imp 3146 89
+ 3135 5
= 705 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3147 3153
imp 3154 89
imp 3155 104
imp 3143 3156
all 3157
all 3158
= 794 477
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 475 3164
imp 3165 89
= 794 632
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 631 3171
imp 3172 89
imp 3173 104
imp 3166 3174
all 3175
all 3176
all 3177
spec 645 127 2792
spec 3178 112 3179
spec 3159 732 3180
spec 3128 17 3181
spec 3098 2945 3182
mp 3069 3183 2792
s 3039
+ 3185 1
= 3186 2665
imp 3187 89
all 3188
imp 3189 89
+ 2670 3039
= 379 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3190 3196
imp 3197 89
* 51 527
s 3199
= 733 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 51
= 534 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
= 2998 51
imp 2882 1909
imp 2913 1980
imp 3216 89
imp 3217 89
imp 2723 3218
imp 3219 89
imp 3220 89
imp 2889 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 2887 3235
imp 3236 89
imp 3215 3237
imp 3238 89
* 51 534
s 3240
= 733 3241
imp 3242 89
all 3243
imp 3244 89
* 1 3241
+ 3246 51
= 705 3247
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 3245 3252
imp 3253 89
* 732 379
s 3255
= 7 3256
imp 3257 89
all 3258
imp 3259 89
* 1 3256
+ 3261 5
= 527 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
+ 5 3038
s 3270
+ 3271 1
= 3272 3071
imp 3273 89
all 3274
imp 3275 89
+ 3076 3270
= 527 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 3269 3284
imp 3254 3285
imp 3239 3286
imp 3214 3287
imp 2887 3288
imp 2882 953
imp 2913 1072
imp 3291 89
imp 3292 89
imp 2723 3293
imp 3294 89
imp 3295 89
imp 2889 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 2887 3310
imp 3311 89
imp 3290 3312
imp 3313 89
* 51 705
s 3315
= 169 3316
imp 3317 89
all 3318
imp 3319 89
* 1 3316
+ 3321 17
= 794 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3320 3327
imp 3328 89
* 732 527
s 3330
= 7 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 5
= 534 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
= 1130 3100
imp 3345 89
all 3346
imp 3347 89
+ 3105 1128
= 534 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3348 3354
imp 3355 89
imp 3344 3356
imp 3329 3357
imp 3314 3358
imp 3214 3359
imp 2887 3360
all 3361
* 51 794
s 3363
= 169 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 17
= 923 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
* 732 534
s 3378
= 7 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 5
= 705 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
* 2753 534
s 3393
= 1130 3394
imp 3395 89
all 3396
imp 3397 89
* 1 3394
+ 3399 1128
= 705 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3398 3405
imp 3406 89
imp 3392 3407
imp 3377 3408
imp 3314 3409
imp 3214 3410
imp 2887 3411
all 3412
all 3413
* 576 923
s 3415
= 169 3416
imp 3417 89
all 3418
imp 3419 89
* 1 3416
+ 3421 17
= 1004 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3420 3427
imp 3428 89
* 732 705
s 3430
= 7 3431
imp 3432 89
all 3433
imp 3434 89
* 1 3431
+ 3436 5
= 794 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3435 3442
imp 3443 89
* 2753 705
s 3445
= 1130 3446
imp 3447 89
all 3448
imp 3449 89
* 1 3446
+ 3451 1128
= 794 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3450 3457
imp 3458 89
imp 3444 3459
imp 3429 3460
imp 3314 3461
imp 2889 3462
imp 2887 3463
all 3464
all 3465
all 3466
* 576 1004
s 3468
= 169 3469
imp 3470 89
all 3471
imp 3472 89
* 1 3469
+ 3474 17
= 956 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3473 3480
imp 3481 89
* 578 794
s 3483
= 7 3484
imp 3485 89
all 3486
imp 3487 89
* 1 3484
+ 3489 5
= 923 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
imp 3488 3495
imp 3496 89
* 1131 794
s 3498
= 1130 3499
imp 3500 89
all 3501
imp 3502 89
* 1 3499
+ 3504 1128
= 923 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3503 3510
imp 3511 89
imp 3497 3512
imp 3482 3513
imp 2744 3514
imp 2683 3515
imp 2682 3516
all 3517
all 3518
all 3519
all 3520
spec 3521 51 2792
spec 3467 0 3522
spec 3414 1 3523
spec 3362 51 3524
spec 3289 2944 3525
spec 92 51 2792
mp 2887 3526 3527
mp 3214 3528 3002
mp 2937 3529 2792
mp 3213 3530 2792
= 231 2512
imp 3532 89
all 3533
imp 3534 89
+ 2517 0
= 379 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3535 3541
imp 3542 89
= 733 3331
imp 3544 89
all 3545
imp 3546 89
+ 3336 51
= 534 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3547 3553
imp 3554 89
= 3024 51
imp 2812 953
imp 1731 1072
imp 3558 89
imp 3559 89
imp 2723 3560
imp 3561 89
imp 3562 89
imp 2818 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 2817 3577
imp 3578 89
imp 3557 3579
imp 3580 89
= 733 3379
imp 3582 89
all 3583
imp 3584 89
+ 3384 51
= 705 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3585 3591
imp 3592 89
* 51 379
s 3594
= 7 3595
imp 3596 89
all 3597
imp 3598 89
* 1 3595
+ 3600 5
= 527 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3599 3606
imp 3607 89
* 112 51
+ 5 3609
s 3610
+ 3611 1
= 3612 3256
imp 3613 89
all 3614
imp 3615 89
+ 3261 3610
= 527 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3616 3622
imp 3623 89
imp 3608 3624
imp 3593 3625
imp 3581 3626
imp 3556 3627
imp 2817 3628
= 112 0
imp 2812 3630
* 59 534
= 3632 17
imp 3633 89
imp 1066 3634
imp 3635 89
imp 3636 89
imp 1731 3637
imp 3638 89
imp 3639 89
imp 2723 3640
imp 3641 89
imp 3642 89
imp 2818 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 2817 3657
imp 3658 89
imp 3631 3659
imp 3660 89
= 169 3431
imp 3662 89
all 3663
imp 3664 89
+ 3436 17
= 794 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3665 3671
imp 3672 89
= 7 3200
imp 3674 89
all 3675
imp 3676 89
+ 3205 5
= 534 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
+ 5 146
s 3686
+ 3687 1
= 3688 3331
imp 3689 89
all 3690
imp 3691 89
+ 3336 3686
= 534 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3692 3698
imp 3699 89
imp 3685 3700
imp 3673 3701
imp 3661 3702
imp 3556 3703
imp 2817 3704
all 3705
* 732 794
s 3707
= 169 3708
imp 3709 89
all 3710
imp 3711 89
* 1 3708
+ 3713 17
= 923 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3712 3719
imp 3720 89
= 7 3241
imp 3722 89
all 3723
imp 3724 89
+ 3246 5
= 705 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
= 1130 3379
imp 3734 89
all 3735
imp 3736 89
+ 3384 1128
= 705 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3737 3743
imp 3744 89
imp 3733 3745
imp 3721 3746
imp 3581 3747
imp 3556 3748
imp 2817 3749
all 3750
all 3751
= 7 3316
imp 3753 89
all 3754
imp 3755 89
+ 3321 5
= 794 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3756 3762
imp 3763 89
= 1130 3431
imp 3765 89
all 3766
imp 3767 89
+ 3436 1128
= 794 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3768 3774
imp 3775 89
imp 3764 3776
imp 3429 3777
imp 3581 3778
imp 2818 3779
imp 2817 3780
all 3781
all 3782
all 3783
spec 3521 0 2792
spec 3784 51 3785
spec 3752 5 3786
spec 3706 51 3787
spec 3629 0 3788
spec 97 51 2792
mp 2817 3789 3790
mp 3556 3791 3025
mp 2974 3792 2792
mp 3555 3793 2792
mp 3543 3794 2792
mp 3198 3531 3795
mp 3057 3184 3796
subst 2942 2945 732 3037 3797
mp 2941 2792 3798
intro 3799
gen 3800
mp 2939 2940 3801
intro 3802
dne 3803
mp 2878 2792 3804
intro 3805
gen 3806
mp 2841 2877 3807
intro 3808
dne 3809
intro 3810
intro 3811
intro 3812
intro 3813
intro 3814
gen 3815
gen 3816
gen 3817
gen 3818
gen 3819
mp 2779 2808 3820
intro 3821
imp 2633 1680
imp 1546 1737
imp 3824 89
imp 3825 89
imp 1418 3826
imp 3827 89
imp 3828 89
imp 2639 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 2638 3843
imp 3844 89
imp 3823 3845
imp 3846 89
= 680 112
imp 3848 89
all 3849
imp 3850 89
imp 3851 1909
= 113 112
imp 3853 89
all 3854
imp 3855 89
= 2206 527
imp 1522 2258
imp 3858 89
imp 3859 89
imp 3857 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3856 3874
imp 3875 89
imp 3852 3876
imp 3877 89
imp 3851 191
imp 1522 2283
imp 3880 89
imp 3881 89
imp 3857 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3856 3896
imp 3897 89
imp 3879 3898
imp 3899 89
imp 3900 104
imp 3878 3901
= 577 127
imp 3903 89
all 3904
imp 3905 89
imp 3906 1909
= 128 127
imp 3908 89
all 3909
imp 3910 89
= 1915 534
imp 2231 1983
imp 3913 89
imp 3914 89
imp 3912 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3911 3929
imp 3930 89
imp 3907 3931
imp 3932 89
imp 3906 191
imp 1974 2054
imp 3935 89
imp 3936 89
imp 2231 3937
imp 3938 89
imp 3939 89
imp 3912 3940
imp 3941 89
imp 3942 89
all 3943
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
imp 3911 3954
imp 3955 89
imp 3934 3956
imp 3957 89
imp 3958 104
imp 3933 3959
all 3960
= 966 112
imp 3962 89
all 3963
imp 3964 89
imp 3965 1909
= 113 379
imp 3967 89
all 3968
imp 3969 89
= 2206 705
imp 1940 2258
imp 3972 89
imp 3973 89
imp 3971 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3970 3988
imp 3989 89
imp 3966 3990
imp 3991 89
imp 3965 191
imp 1940 2283
imp 3994 89
imp 3995 89
imp 3971 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 3970 4010
imp 4011 89
imp 3993 4012
imp 4013 89
imp 4014 104
imp 3992 4015
all 4016
all 4017
spec 2309 5 2792
spec 4018 5 4019
spec 3961 1 4020
spec 3902 51 4021
mp 2660 4022 2792
spec 2336 5 2792
mp 3847 4023 4024
intro 4025
gen 4026
gen 4027
mp 2663 3822 4028
intro 4029
= 231 0
imp 4031 89
all 4032
imp 4033 89
imp 4034 191
= 2 0
imp 4036 89
all 4037
imp 4038 89
= 1682 0
imp 2560 2486
imp 4041 89
imp 4042 89
imp 4040 4043
imp 4044 89
imp 4045 89
all 4046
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
imp 4039 4057
imp 4058 89
imp 4035 4059
imp 4060 89
imp 4061 89
all 4062
imp 240 191
= 25 0
imp 4065 89
all 4066
imp 4067 89
= 1487 0
imp 2560 2170
imp 4070 89
imp 4071 89
imp 4069 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4068 4086
imp 4087 89
imp 4064 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
spec 2476 0 2792
spec 4093 0 4094
= 5 51
= 17 1
= 2946 51
imp 4061 917
spec 2509 0 2792
spec 4099 1 4100
mp 4061 4101 2792
subst 1366 1 51 4102 2991
subst 4098 51 1 4103 3030
s 2944
+ 4105 1
* 732 112
s 4107
= 4106 4108
imp 4109 89
all 4110
imp 4111 89
* 1 4108
+ 4113 2944
= 127 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4112 4119
imp 4120 89
= 169 4108
imp 4122 89
all 4123
imp 4124 89
+ 4113 17
= 127 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4125 4131
imp 4132 89
= 680 2665
imp 4134 89
all 4135
imp 4136 89
+ 2670 112
= 379 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4137 4143
imp 4144 89
= 7 2665
imp 4146 89
all 4147
imp 4148 89
+ 2670 5
= 379 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4149 4155
imp 4156 89
imp 4157 4097
imp 4145 4158
= 169 3256
imp 4160 89
all 4161
imp 4162 89
+ 3261 17
= 527 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
imp 3269 104
imp 4171 4172
all 4173
* 298 527
s 4175
= 169 4176
imp 4177 89
all 4178
imp 4179 89
* 1 4176
+ 4181 17
= 534 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4180 4187
imp 4188 89
= 7 4176
imp 4190 89
all 4191
imp 4192 89
+ 4181 5
= 534 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4193 4199
imp 4200 89
imp 4201 104
imp 4189 4202
all 4203
all 4204
= 705 477
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 475 4210
imp 4211 89
= 705 632
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 631 4217
imp 4218 89
imp 4219 104
imp 4212 4220
all 4221
all 4222
all 4223
spec 645 112 2792
spec 4224 17 4225
spec 4205 51 4226
spec 4174 5 4227
spec 4159 2946 4228
mp 4133 4229 2792
= 733 3595
imp 4231 89
all 4232
imp 4233 89
+ 3600 51
= 527 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4234 4240
imp 4241 89
+ 0 0
= 4243 0
imp 4034 1909
imp 2560 2953
imp 4246 89
imp 4247 89
imp 4040 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4039 4262
imp 4263 89
imp 4245 4264
imp 4265 89
= 7 2512
imp 4267 89
all 4268
imp 4269 89
+ 2517 5
= 379 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4270 4276
imp 4277 89
= 3272 2665
imp 4279 89
all 4280
imp 4281 89
+ 2670 3270
= 379 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4282 4288
imp 4289 89
imp 4278 4290
imp 3213 4291
imp 4266 4292
imp 4244 4293
imp 4039 4294
imp 4034 953
imp 2560 3560
imp 4297 89
imp 4298 89
imp 4040 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4039 4313
imp 4314 89
imp 4296 4315
imp 4316 89
= 169 3241
imp 4318 89
all 4319
imp 4320 89
+ 3246 17
= 705 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4321 4327
imp 4328 89
= 1130 3256
imp 4330 89
all 4331
imp 4332 89
+ 3261 1128
= 527 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4333 4339
imp 4340 89
imp 3608 4341
imp 4329 4342
imp 4317 4343
imp 4244 4344
imp 4039 4345
all 4346
= 1130 3331
imp 4348 89
all 4349
imp 4350 89
+ 3336 1128
= 534 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4351 4357
imp 4358 89
imp 3685 4359
imp 3329 4360
imp 4317 4361
imp 4244 4362
imp 4039 4363
all 4364
all 4365
imp 2596 3746
imp 4317 4367
imp 4040 4368
imp 4039 4369
all 4370
all 4371
all 4372
imp 3429 1329
imp 2581 4374
imp 2530 4375
imp 2529 4376
all 4377
all 4378
all 4379
all 4380
spec 4381 0 2792
spec 4373 0 4382
spec 4366 1 4383
spec 4347 51 4384
spec 4295 0 4385
spec 92 0 2792
mp 4039 4386 4387
add0 0
law 4389
mp 4244 4388 4390
mp 4061 4391 2792
mp 4242 4392 2792
mp 1213 4393 2792
mp 4121 4230 4394
subst 4097 2946 51 4104 4395
mp 4096 2792 4396
intro 4397
gen 4398
mp 4063 4095 4399
intro 4400
dne 4401
intro 4402
intro 4403
intro 4404
intro 4405
gen 4406
gen 4407
gen 4408
gen 4409
gen 4410
mp 2629 4030 4411
intro 4412
imp 752 1680
imp 1418 1740
imp 4415 89
imp 4416 89
imp 2483 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 2482 4431
imp 4432 89
imp 4414 4433
imp 4434 89
= 680 0
imp 4436 89
all 4437
imp 4438 89
imp 4439 1909
= 2 112
imp 4441 89
all 4442
imp 4443 89
= 1682 527
imp 1522 2953
imp 4446 89
imp 4447 89
imp 4445 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4444 4462
imp 4463 89
imp 4440 4464
imp 4465 89
imp 4439 191
imp 1522 2486
imp 4468 89
imp 4469 89
imp 4445 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4444 4484
imp 4485 89
imp 4467 4486
imp 4487 89
imp 4488 104
imp 4466 4489
= 577 0
imp 4491 89
all 4492
imp 4493 89
imp 4494 1909
= 2 127
imp 4496 89
all 4497
imp 4498 89
= 1682 534
imp 2231 2953
imp 4501 89
imp 4502 89
imp 4500 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4499 4517
imp 4518 89
imp 4495 4519
imp 4520 89
imp 4494 191
imp 2231 2486
imp 4523 89
imp 4524 89
imp 4500 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4499 4539
imp 4540 89
imp 4522 4541
imp 4542 89
imp 4543 104
imp 4521 4544
all 4545
spec 4018 0 4019
spec 4546 1 4547
spec 4490 51 4548
mp 2507 4549 2792
spec 1761 5 2792
mp 4435 4550 4551
intro 4552
gen 4553
gen 4554
mp 2510 4413 4555
intro 4556
s 298
+ 4558 1
= 4559 17
imp 4560 89
all 4561
imp 4562 89
imp 4563 191
= 25 298
imp 4565 89
all 4566
imp 4567 89
= 1487 844
= 966 2358
imp 4570 89
all 4571
imp 4572 89
+ 2363 379
= 17 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4573 4579
imp 4580 89
imp 4581 89
imp 2355 4582
imp 4583 89
imp 4584 89
imp 748 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 2170
imp 4594 89
imp 4595 89
imp 4569 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4568 4610
imp 4611 89
imp 4564 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
all 4617
imp 2476 4618
all 4619
all 4093
ind 2476
imp 244 1381
imp 216 89
all 4624
imp 4625 89
imp 2560 1462
imp 4627 89
imp 4628 89
imp 2530 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4626 4643
imp 4644 89
imp 4623 4645
imp 4646 89
spec 4091 0 2792
imp 244 4647
spec 1485 0 2792
spec 4649 1 4650
= 0 1
imp 4652 89
imp 4653 244
imp 97 4654
spec 210 0 2792
spec 4655 1 4656
spec 97 1 2792
mp 97 4657 4658
refl 0
law 4660
subst 191 0 1 2792 4661
mp 191 2792 4662
intro 4663
mp 4653 4659 4664
mp 244 4651 4665
mp 4647 4648 4666
intro 4667
mp 4093 2792 4668
intro 4669
imp 244 1680
imp 2560 2315
imp 4672 89
imp 4673 89
imp 2530 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4626 4688
imp 4689 89
imp 4671 4690
imp 4691 89
spec 4091 51 2792
subst 1366 1 0 2792 2991
spec 1761 0 2792
subst 4692 0 1 4694 4695
mp 4692 4693 4696
intro 4697
mp 4093 2792 4698
intro 4699
mp 192 4670 4700
intro 4701
dne 4702
gen 4703
mp 4621 4622 4704
spec 198 1 2792
mp 192 4706 2792
= 2408 112
imp 4708 89
all 4709
imp 4710 89
imp 4711 191
= 113 576
imp 4713 89
all 4714
imp 4715 89
= 2206 1426
imp 2442 2283
imp 4718 89
imp 4719 89
imp 4717 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4716 4734
imp 4735 89
imp 4712 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
= 577 17
imp 4742 89
all 4743
imp 4744 89
imp 4745 191
= 25 127
imp 4747 89
all 4748
imp 4749 89
= 1487 534
imp 2231 2170
imp 4752 89
imp 4753 89
imp 4751 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4750 4768
imp 4769 89
imp 4746 4770
imp 4771 89
imp 4772 89
all 4773
= 966 17
imp 4775 89
all 4776
imp 4777 89
imp 4778 191
= 25 379
imp 4780 89
all 4781
imp 4782 89
= 1487 705
imp 1940 2170
imp 4785 89
imp 4786 89
imp 4784 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4783 4801
imp 4802 89
imp 4779 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
spec 4808 1 2792
= 2079 127
imp 4810 89
all 4811
imp 4812 89
imp 4813 191
= 128 578
imp 4815 89
all 4816
imp 4817 89
= 1915 1391
imp 2120 3937
imp 4820 89
imp 4821 89
imp 4819 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4818 4836
imp 4837 89
imp 4814 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
= 966 298
imp 4844 89
all 4845
imp 4846 89
imp 4847 191
= 680 379
imp 4849 89
all 4850
imp 4851 89
= 2347 705
imp 1940 2386
imp 4854 89
imp 4855 89
imp 4853 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4852 4870
imp 4871 89
imp 4848 4872
imp 4873 89
imp 4874 89
all 4875
+ 844 1
= 4877 17
imp 4878 89
all 4879
imp 4880 89
imp 4881 191
= 25 527
imp 4883 89
all 4884
imp 4885 89
= 1487 794
= 966 1608
imp 4888 89
all 4889
imp 4890 89
+ 1613 379
= 17 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4891 4897
imp 4898 89
imp 4899 89
imp 1605 4900
imp 4901 89
imp 4902 89
imp 748 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 2170
imp 4912 89
imp 4913 89
imp 4887 4914
imp 4915 89
imp 4916 89
all 4917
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
imp 4886 4928
imp 4929 89
imp 4882 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
spec 4935 6 2792
s 844
+ 4937 1
= 4938 379
imp 4939 89
all 4940
imp 4941 89
imp 4942 191
= 940 844
imp 4944 89
all 4945
imp 4946 89
= 955 947
s 1598
= 169 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 772
all 4954
all 4955
s 1606
* 4957 5
s 4958
= 966 4959
imp 4960 89
all 4961
imp 4962 89
* 1 4959
+ 4964 379
= 17 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
imp 4972 89
imp 4956 4973
imp 4974 89
imp 4975 89
imp 748 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 1032 2054
imp 4985 89
imp 4986 89
imp 4984 4987
imp 4988 89
imp 4989 89
imp 4948 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 4947 5004
imp 5005 89
imp 4943 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 4813 216
imp 1974 2127
imp 5013 89
imp 5014 89
imp 2120 5015
imp 5016 89
imp 5017 89
imp 4819 5018
imp 5019 89
imp 5020 89
all 5021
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
imp 4818 5032
imp 5033 89
imp 5012 5034
imp 5035 89
spec 5009 8 2792
= 4938 5
imp 5038 89
all 5039
imp 5040 89
= 18 0
imp 5041 5042
= 8 844
imp 5044 89
all 5045
imp 5046 89
= 945 947
+ 527 379
* 59 5049
= 5050 17
imp 5051 89
imp 1066 5052
imp 5053 89
imp 5054 89
imp 1453 5055
imp 5056 89
imp 5057 89
imp 4984 5058
imp 5059 89
imp 5060 89
imp 5048 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5047 5075
imp 5076 89
imp 5043 5077
imp 5078 89
= 1 127
refl 112
law 5081
subst 5080 112 168 2792 5082
= 4877 127
imp 5084 89
all 5085
imp 5086 89
imp 5087 953
= 128 527
imp 5089 89
all 5090
imp 5091 89
= 1915 794
imp 1974 1072
imp 5094 89
imp 5095 89
imp 4911 5096
imp 5097 89
imp 5098 89
imp 5093 5099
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
imp 5110 89
all 5111
imp 5112 89
imp 5092 5113
imp 5114 89
imp 5088 5115
imp 5116 89
= 4877 576
imp 5118 89
all 5119
imp 5120 89
imp 5121 191
= 577 527
imp 5123 89
all 5124
imp 5125 89
= 2014 794
imp 4911 2057
imp 5128 89
imp 5129 89
imp 5127 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5126 5144
imp 5145 89
imp 5122 5146
imp 5147 89
= 4938 576
imp 5149 89
all 5150
imp 5151 89
imp 5152 4065
= 577 844
imp 5154 89
all 5155
imp 5156 89
= 2014 947
+ 527 127
* 59 5159
= 5160 17
imp 5161 89
imp 1066 5162
imp 5163 89
imp 5164 89
imp 2050 5165
imp 5166 89
imp 5167 89
imp 4984 5168
imp 5169 89
imp 5170 89
imp 5158 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5157 5185
imp 5186 89
imp 5153 5187
imp 5188 89
imp 5148 5189
imp 5117 5190
= 1549 379
imp 5192 89
all 5193
imp 5194 89
imp 5195 1909
= 940 534
imp 5197 89
all 5198
imp 5199 89
= 955 923
imp 1032 1980
imp 5202 89
imp 5203 89
imp 1597 5204
imp 5205 89
imp 5206 89
imp 5201 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5200 5221
imp 5222 89
imp 5196 5223
imp 5224 89
= 1549 578
imp 5226 89
all 5227
imp 5228 89
imp 5229 191
= 966 534
imp 5231 89
all 5232
imp 5233 89
+ 1391 112
= 5235 923
= 577 2095
imp 5237 89
all 5238
imp 5239 89
+ 2100 127
= 17 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5240 5246
imp 5247 89
imp 5248 89
imp 2092 5249
imp 5250 89
imp 5251 89
imp 748 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 2054
imp 5261 89
imp 5262 89
imp 1597 5263
imp 5264 89
imp 5265 89
imp 5236 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5234 5280
imp 5281 89
imp 5230 5282
imp 5283 89
s 1426
+ 5285 1
= 5286 578
imp 5287 89
all 5288
imp 5289 89
imp 5290 216
= 966 1426
imp 5292 89
all 5293
imp 5294 89
= 5235 1219
= 169 968
imp 5297 89
all 5298
imp 5299 89
imp 5300 772
all 5301
all 5302
s 1570
* 5304 5
s 5305
= 966 5306
imp 5307 89
all 5308
imp 5309 89
* 1 5306
+ 5311 379
= 17 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5310 5317
imp 5318 89
imp 5319 89
imp 5303 5320
imp 5321 89
imp 5322 89
imp 748 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5260 2127
imp 5332 89
imp 5333 89
imp 5331 5334
imp 5335 89
imp 5336 89
imp 5296 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5295 5351
imp 5352 89
imp 5291 5353
imp 5354 89
imp 5284 5355
imp 5225 5356
all 5357
+ 1391 1
= 5359 112
imp 5360 89
all 5361
imp 5362 89
imp 5363 1909
= 113 705
imp 5365 89
all 5366
imp 5367 89
= 2206 1004
= 169 1097
imp 5370 89
all 5371
imp 5372 89
imp 5373 772
all 5374
all 5375
* 4949 5
s 5377
= 966 5378
imp 5379 89
all 5380
imp 5381 89
* 1 5378
+ 5383 379
= 17 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5382 5389
imp 5390 89
imp 5391 89
imp 5376 5392
imp 5393 89
imp 5394 89
imp 748 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 2258
imp 5404 89
imp 5405 89
imp 5369 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5368 5420
imp 5421 89
imp 5364 5422
imp 5423 89
= 5359 298
imp 5425 89
all 5426
imp 5427 89
imp 5428 191
= 680 705
imp 5430 89
all 5431
imp 5432 89
= 2347 1004
imp 5403 2386
imp 5435 89
imp 5436 89
imp 5434 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5433 5451
imp 5452 89
imp 5429 5453
imp 5454 89
s 1391
+ 5456 1
= 5457 298
imp 5458 89
all 5459
imp 5460 89
imp 5461 216
= 680 1391
imp 5463 89
all 5464
imp 5465 89
= 2347 1005
= 169 1235
imp 5468 89
all 5469
imp 5470 89
imp 5471 772
all 5472
all 5473
s 4949
* 5475 5
s 5476
= 966 5477
imp 5478 89
all 5479
imp 5480 89
* 1 5477
+ 5482 379
= 17 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5481 5488
imp 5489 89
imp 5490 89
imp 5474 5491
imp 5492 89
imp 5493 89
imp 748 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 2445
imp 5503 89
imp 5504 89
imp 5467 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5466 5519
imp 5520 89
imp 5462 5521
imp 5522 89
imp 5455 5523
imp 5424 5524
all 5525
all 5526
spec 2471 127 2792
spec 5527 17 5528
spec 5358 5 5529
spec 5191 1 5530
mp 3992 5531 2792
mp 4874 5532 2792
subst 5079 168 112 5083 5533
mp 5036 5037 5534
intro 5535
mp 5011 2792 5536
intro 5537
gen 5538
mp 4876 4936 5539
intro 5540
dne 5541
mp 4843 2792 5542
intro 5543
gen 5544
mp 4774 4809 5545
intro 5546
dne 5547
mp 4741 2792 5548
intro 5549
gen 5550
mp 196 4707 5551
intro 5552
dne 5553
mp 4617 2792 5554
intro 5555
+ 756 1
= 5557 5
imp 5558 89
all 5559
imp 5560 89
imp 5561 1680
= 8 168
imp 5563 89
all 5564
imp 5565 89
= 945 578
= 169 1219
imp 5568 89
all 5569
imp 5570 89
imp 5571 772
all 5572
all 5573
* 5456 5
s 5575
= 966 5576
imp 5577 89
all 5578
imp 5579 89
* 1 5576
+ 5581 379
= 17 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5580 5587
imp 5588 89
imp 5589 89
imp 5574 5590
imp 5591 89
imp 5592 89
imp 748 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 2315
imp 5602 89
imp 5603 89
imp 5567 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5566 5618
imp 5619 89
imp 5562 5620
imp 5621 89
spec 4615 51 2792
= 4559 5
imp 5624 89
all 5625
imp 5626 89
imp 5627 1680
= 8 298
imp 5629 89
all 5630
imp 5631 89
= 945 844
imp 4593 2315
imp 5634 89
imp 5635 89
imp 5633 5636
imp 5637 89
imp 5638 89
all 5639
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
imp 5632 5650
imp 5651 89
imp 5628 5652
imp 5653 89
spec 1761 6 2792
subst 5654 0 1 4694 5655
mp 5622 5623 5656
intro 5657
mp 4617 2792 5658
intro 5659
mp 192 5556 5660
intro 5661
dne 5662
gen 5663
intro 5664
gen 5665
mp 4620 4705 5666
mp 2477 4557 5667
intro 5668
imp 2200 89
= 112 17
imp 5671 89
= 17 112
imp 5673 89
imp 2942 89
= 577 5
imp 5676 89
all 5677
imp 5678 89
imp 5675 5679
imp 650 5680
spec 210 17 2792
spec 5681 112 5682
= 966 5
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
= 8 379
imp 5689 89
all 5690
imp 5691 89
imp 5688 5692
spec 1765 112 2792
spec 5693 17 5694
mp 5670 5695 2792
mp 2205 5683 5696
= 1 112
refl 17
law 5699
subst 5698 17 112 2792 5700
mp 5671 2792 5701
intro 5702
mp 5674 5697 5703
imp 2083 5042
imp 2050 5055
imp 5706 89
imp 5707 89
imp 2120 5708
imp 5709 89
imp 5710 89
imp 2085 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 582 5725
imp 5726 89
imp 5705 5727
imp 5728 89
imp 2008 1909
imp 2050 1980
imp 5731 89
imp 5732 89
imp 1940 5733
imp 5734 89
imp 5735 89
imp 2015 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 2013 5750
imp 5751 89
imp 5730 5752
imp 5753 89
imp 1908 953
imp 1940 5096
imp 5756 89
imp 5757 89
imp 1916 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 1914 5772
imp 5773 89
imp 5755 5774
imp 5775 89
+ 576 5
= 5777 379
= 4877 379
imp 5779 89
all 5780
imp 5781 89
imp 5782 3630
= 940 527
imp 5784 89
all 5785
imp 5786 89
= 955 794
imp 1032 3637
imp 5789 89
imp 5790 89
imp 4911 5791
imp 5792 89
imp 5793 89
imp 5788 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5787 5808
imp 5809 89
imp 5783 5810
imp 5811 89
= 4877 578
imp 5813 89
all 5814
imp 5815 89
imp 5816 191
= 5235 794
imp 4911 5263
imp 5819 89
imp 5820 89
imp 5818 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 1198 5835
imp 5836 89
imp 5817 5837
imp 5838 89
= 4938 578
imp 5840 89
all 5841
imp 5842 89
= 113 0
imp 5843 5844
= 966 844
imp 5846 89
all 5847
imp 5848 89
= 5235 947
+ 534 127
* 59 5851
= 5852 17
imp 5853 89
imp 1066 5854
imp 5855 89
imp 5856 89
imp 5260 5857
imp 5858 89
imp 5859 89
imp 4984 5860
imp 5861 89
imp 5862 89
imp 5850 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5849 5877
imp 5878 89
imp 5845 5879
imp 5880 89
imp 5839 5881
imp 5812 5882
imp 5778 5883
+ 578 17
= 5885 527
imp 1553 1909
imp 1633 1980
imp 5888 89
imp 5889 89
imp 1597 5890
imp 5891 89
imp 5892 89
imp 1562 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 1560 5907
imp 5908 89
imp 5887 5909
imp 5910 89
= 1549 844
imp 5912 89
all 5913
imp 5914 89
imp 5915 191
= 4877 534
imp 5917 89
all 5918
imp 5919 89
+ 947 112
= 5921 923
= 577 4959
imp 5923 89
all 5924
imp 5925 89
+ 4964 127
= 17 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5926 5932
imp 5933 89
imp 5934 89
imp 4956 5935
imp 5936 89
imp 5937 89
imp 748 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 2054
imp 5947 89
imp 5948 89
imp 1597 5949
imp 5950 89
imp 5951 89
imp 5922 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5920 5966
imp 5967 89
imp 5916 5968
imp 5969 89
= 5286 844
imp 5971 89
all 5972
imp 5973 89
imp 5974 216
= 4877 1426
imp 5976 89
all 5977
imp 5978 89
= 5921 1219
imp 5946 2127
imp 5981 89
imp 5982 89
imp 5331 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 5979 6000
imp 6001 89
imp 5975 6002
imp 6003 89
imp 5970 6004
imp 5911 6005
imp 5886 6006
all 6007
+ 844 17
= 6009 534
= 5359 534
imp 6011 89
all 6012
imp 6013 89
imp 6014 1909
+ 534 1
= 6016 705
imp 6017 89
all 6018
imp 6019 89
+ 923 112
= 6021 1004
= 577 1572
imp 6023 89
all 6024
imp 6025 89
+ 1577 127
= 17 6027
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 6026 6032
imp 6033 89
imp 6034 89
imp 1569 6035
imp 6036 89
imp 6037 89
imp 748 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 1980
imp 6047 89
imp 6048 89
imp 5403 6049
imp 6050 89
imp 6051 89
imp 6022 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6020 6066
imp 6067 89
imp 6015 6068
imp 6069 89
= 5359 1426
imp 6071 89
all 6072
imp 6073 89
imp 6074 191
= 1549 705
imp 6076 89
all 6077
imp 6078 89
+ 1219 112
= 6080 1004
= 577 5306
imp 6082 89
all 6083
imp 6084 89
+ 5311 127
= 17 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6085 6091
imp 6092 89
imp 6093 89
imp 5303 6094
imp 6095 89
imp 6096 89
imp 748 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 2054
imp 6106 89
imp 6107 89
imp 5403 6108
imp 6109 89
imp 6110 89
imp 6081 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6079 6125
imp 6126 89
imp 6075 6127
imp 6128 89
= 5457 1426
imp 6130 89
all 6131
imp 6132 89
imp 6133 216
= 1549 1391
imp 6135 89
all 6136
imp 6137 89
= 6080 1005
imp 6105 2127
imp 6140 89
imp 6141 89
imp 5502 6142
imp 6143 89
imp 6144 89
imp 6139 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6138 6159
imp 6160 89
imp 6134 6161
imp 6162 89
imp 6129 6163
imp 6070 6164
imp 6010 6165
all 6166
all 6167
= 1903 705
= 948 127
imp 6170 89
all 6171
imp 6172 89
imp 6173 1909
= 128 794
imp 6175 89
all 6176
imp 6177 89
= 1915 956
imp 995 1983
imp 6180 89
imp 6181 89
imp 6179 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6178 6196
imp 6197 89
imp 6174 6198
imp 6199 89
= 948 576
imp 6201 89
all 6202
imp 6203 89
imp 6204 191
= 577 794
imp 6206 89
all 6207
imp 6208 89
= 2014 956
imp 995 2057
imp 6211 89
imp 6212 89
imp 6210 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6209 6227
imp 6228 89
imp 6205 6229
imp 6230 89
+ 2356 1
= 6232 576
imp 6233 89
all 6234
imp 6235 89
imp 6236 216
= 577 947
imp 6238 89
all 6239
imp 6240 89
= 2014 1606
s 958
= 169 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 772
all 6248
all 6249
s 968
* 6251 5
s 6252
= 966 6253
imp 6254 89
all 6255
imp 6256 89
* 1 6253
+ 6258 379
= 17 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6257 6264
imp 6265 89
imp 6266 89
imp 6250 6267
imp 6268 89
imp 6269 89
imp 748 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 2130
imp 6279 89
imp 6280 89
imp 6242 6281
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
imp 6292 89
all 6293
imp 6294 89
imp 6241 6295
imp 6296 89
imp 6237 6297
imp 6298 89
imp 6231 6299
imp 6200 6300
imp 6169 6301
all 6302
all 6303
all 6304
spec 2158 127 2792
spec 6305 112 6306
spec 6168 1 6307
spec 6008 17 6308
spec 5884 5 6309
mp 2343 6310 2792
mp 5776 6311 2792
mp 5754 6312 2792
mp 5729 2792 6313
intro 6314
gen 6315
mp 2345 5704 6316
intro 6317
dne 6318
mp 2466 2792 6319
intro 6320
imp 2083 191
imp 2120 2057
imp 6323 89
imp 6324 89
imp 2085 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 582 6339
imp 6340 89
imp 6322 6341
imp 6342 89
= 1 18
= 13 51
imp 3851 1680
imp 2255 1737
imp 6347 89
imp 6348 89
imp 1522 6349
imp 6350 89
imp 6351 89
imp 3857 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 3856 6366
imp 6367 89
imp 6346 6368
imp 6369 89
imp 3906 953
imp 2231 5096
imp 6372 89
imp 6373 89
imp 3912 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 3911 6388
imp 6389 89
imp 6371 6390
imp 6391 89
imp 3958 4097
imp 6392 6393
= 966 379
imp 6395 89
all 6396
imp 6397 89
imp 6398 1909
= 940 379
imp 6400 89
all 6401
imp 6402 89
= 955 705
imp 1940 5204
imp 6405 89
imp 6406 89
imp 6404 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6403 6421
imp 6422 89
imp 6399 6423
imp 6424 89
imp 6398 191
imp 1940 4987
imp 6427 89
imp 6428 89
imp 6404 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6403 6443
imp 6444 89
imp 6426 6445
imp 6446 89
imp 6447 104
imp 6425 6448
all 6449
= 4877 112
imp 6451 89
all 6452
imp 6453 89
imp 6454 1909
= 113 527
imp 6456 89
all 6457
imp 6458 89
= 2206 794
imp 4911 2258
imp 6461 89
imp 6462 89
imp 6460 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6459 6477
imp 6478 89
imp 6455 6479
imp 6480 89
imp 6454 191
imp 4911 2283
imp 6483 89
imp 6484 89
imp 6460 6485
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
imp 6496 89
all 6497
imp 6498 89
imp 6459 6499
imp 6500 89
imp 6482 6501
imp 6502 89
imp 6503 104
imp 6481 6504
all 6505
all 6506
spec 2309 17 2792
spec 6507 17 6508
spec 6450 5 6509
spec 6394 51 6510
= 7 127
imp 6512 89
all 6513
imp 6514 89
imp 6515 953
= 1915 127
imp 1707 5096
imp 6518 89
imp 6519 89
imp 6517 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 650 6534
imp 6535 89
imp 6516 6536
imp 6537 89
subst 6538 112 17 2792 2792
mp 3878 6511 6539
spec 2336 17 2792
mp 6370 6540 6541
subst 2949 5 51 6542 2980
imp 2078 191
imp 2008 6544
imp 4932 191
imp 4881 6546
all 6547
spec 2195 112 2792
spec 6548 168 6549
spec 6545 1 6550
= 7 576
imp 6552 89
all 6553
imp 6554 89
subst 5080 112 17 2792 5082
spec 92 168 2792
subst 6555 17 112 6556 6557
mp 2341 6551 6558
mp 2407 6559 2792
subst 1366 1 0 6560 2991
subst 2884 0 1 6561 3002
subst 6345 51 5 6543 6562
refl 8
law 6564
subst 6344 8 51 6563 6565
imp 6555 1680
= 2014 127
imp 2050 1737
imp 6569 89
imp 6570 89
imp 1707 6571
imp 6572 89
imp 6573 89
imp 6568 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 5679 6588
imp 6589 89
imp 6567 6590
imp 6591 89
= 298 193
refl 168
law 6594
subst 6593 17 112 6556 6595
spec 2336 168 2792
subst 6592 168 298 6596 6597
subst 6343 51 8 6566 6598
mp 2466 2792 6599
intro 6600
mp 5672 6321 6601
intro 6602
dne 6603
mp 2466 2792 6604
intro 6605
= 13 0
imp 1908 191
imp 1940 3937
imp 6609 89
imp 6610 89
imp 1916 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 1914 6625
imp 6626 89
imp 6608 6627
imp 6628 89
imp 6629 191
imp 1908 6630
spec 6548 17 6549
spec 6631 5 6632
mp 2200 6633 2792
mp 2279 6634 2792
subst 2949 5 0 6635 2980
= 113 298
imp 6637 89
all 6638
imp 6639 89
imp 650 5687
imp 1908 6641
= 4877 5
imp 6643 89
all 6644
imp 6645 89
imp 108 6646
imp 4881 6647
all 6648
spec 125 298 2792
spec 6649 17 6650
spec 6642 168 6651
mp 2200 6652 2792
spec 102 17 2792
mp 6640 6653 6654
mp 2341 6551 6655
mp 2407 6656 2792
subst 1366 1 0 6657 2991
subst 4036 0 1 6658 4390
subst 6607 0 5 6636 6659
subst 6344 8 0 6660 6565
= 2079 5
imp 6662 89
all 6663
imp 6664 89
imp 6665 1381
= 8 578
imp 6667 89
all 6668
imp 6669 89
= 945 1391
imp 2120 1462
imp 6672 89
imp 6673 89
imp 6671 6674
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
imp 6685 89
all 6686
imp 6687 89
imp 6670 6688
imp 6689 89
imp 6666 6690
imp 6691 89
imp 6665 6692
spec 1485 298 2792
spec 6693 168 6694
= 2079 6
imp 6696 89
all 6697
imp 6698 89
imp 5687 6699
spec 175 298 2792
spec 6700 17 6701
mp 2200 6702 2792
mp 2412 6695 6703
subst 6343 0 8 6661 6704
mp 2466 2792 6705
intro 6706
mp 5670 6606 6707
intro 6708
dne 6709
intro 6710
intro 6711
gen 6712
gen 6713
gen 6714
gen 6715
mp 2472 5669 6716
intro 6717
spec 888 1 2792
* 52 51
= 6720 1
+ 5 0
= 6722 5
+ 17 0
= 6724 17
= 1732 5
imp 6726 6370
imp 1790 6727
imp 1885 6728
imp 1885 6729
imp 6725 6730
+ 112 0
= 6732 112
= 966 1041
imp 6734 89
all 6735
imp 6736 89
+ 1046 379
= 17 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6737 6743
imp 6744 89
imp 6745 89
imp 1039 6746
imp 6747 89
imp 6748 89
imp 748 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
= 577 1041
imp 6758 89
all 6759
imp 6760 89
+ 1046 127
= 17 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6761 6767
imp 6768 89
imp 6769 89
imp 1039 6770
imp 6771 89
imp 6772 89
imp 748 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 3906 1680
imp 1974 1737
imp 6783 89
imp 6784 89
imp 2231 6785
imp 6786 89
imp 6787 89
imp 3912 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 3911 6802
imp 6803 89
imp 6782 6804
imp 6805 89
imp 1733 6806
imp 1790 6807
imp 6781 6808
imp 6757 6809
imp 6733 6810
all 6811
+ 127 0
= 6813 127
imp 6398 1680
imp 1032 1737
imp 6816 89
imp 6817 89
imp 1940 6818
imp 6819 89
imp 6820 89
imp 6404 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6403 6835
imp 6836 89
imp 6815 6837
imp 6838 89
imp 1733 6839
imp 1790 6840
imp 1453 6841
imp 1707 6842
imp 6814 6843
all 6844
all 6845
= 4877 527
imp 6847 89
all 6848
imp 6849 89
imp 6850 1680
= 1556 527
imp 6852 89
all 6853
imp 6854 89
= 1561 794
imp 1633 1737
imp 6857 89
imp 6858 89
imp 4911 6859
imp 6860 89
imp 6861 89
imp 6856 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6855 6876
imp 6877 89
imp 6851 6878
imp 6879 89
imp 1733 6880
imp 1066 6881
imp 1546 6882
imp 1418 6883
imp 2639 6884
all 6885
all 6886
all 6887
= 1549 534
imp 6889 89
all 6890
imp 6891 89
imp 6892 1554
= 6016 534
imp 6894 89
all 6895
imp 6896 89
= 6021 923
imp 6046 1639
imp 6899 89
imp 6900 89
imp 1597 6901
imp 6902 89
imp 6903 89
imp 6898 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6897 6918
imp 6919 89
imp 6893 6920
imp 6921 89
imp 1548 6922
imp 1066 6923
imp 2255 6924
imp 1522 6925
imp 3857 6926
all 6927
all 6928
all 6929
all 6930
= 5359 527
imp 6932 89
all 6933
imp 6934 89
imp 6935 1554
= 1556 705
imp 6937 89
all 6938
imp 6939 89
= 1561 1004
imp 5403 1642
imp 6942 89
imp 6943 89
imp 6941 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6940 6958
imp 6959 89
imp 6936 6960
imp 6961 89
imp 1548 6962
imp 1066 6963
imp 1546 6964
imp 2231 6965
imp 4751 6966
all 6967
all 6968
all 6969
all 6970
all 6971
spec 1674 5 2792
spec 6972 5 6973
spec 6931 51 6974
spec 6888 0 6975
spec 6846 1 6976
spec 6812 1 6977
spec 6731 51 6978
add0 5
law 6980
mp 6723 6979 6981
mp 843 6982 2792
mp 843 6983 2792
mp 787 6984 2792
* 2943 51
= 6986 1
spec 53 1 2792
= 6986 52
refl 6720
law 6990
subst 6989 52 1 6988 6991
subst 6987 52 1 6988 6992
mp 6721 6985 6993
mp 3847 2792 6994
intro 6995
gen 6996
mp 887 6719 6997
intro 6998
dne 6999
gen 7000
mp 2337 6718 7001
intro 7002
= 680 1393
imp 7004 89
all 7005
imp 7006 89
+ 1398 112
= 17 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7007 7013
imp 7014 89
imp 7015 89
imp 1390 7016
imp 7017 89
imp 7018 89
imp 748 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
spec 888 127 2792
= 127 112
imp 1066 89
all 7032
spec 888 17 2792
= 379 127
= 69 193
imp 7036 89
all 7037
= 59 0
imp 7039 89
spec 198 59 2792
= 0 59
imp 244 4653
spec 189 0 2792
spec 7043 59 7044
= 231 148
imp 7046 89
all 7047
imp 7048 89
imp 244 7049
imp 508 7050
spec 251 5 2792
spec 7051 1 7052
= 680 1949
imp 7054 89
all 7055
imp 7056 89
+ 1954 112
= 17 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7057 7063
imp 7064 89
imp 7065 89
imp 1947 7066
imp 7067 89
imp 7068 89
imp 748 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 244
spec 2161 527 2792
spec 7078 5 7079
mp 2255 7080 2792
mp 240 7053 7081
= 680 1428
imp 7083 89
all 7084
imp 7085 89
+ 1433 112
= 17 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7086 7092
imp 7093 89
imp 7094 89
imp 1425 7095
imp 7096 89
imp 7097 89
imp 748 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 244
spec 2161 112 2792
spec 7107 1 7108
mp 1066 7109 2792
mp 244 7082 7110
mp 248 7045 7111
= 1 69
refl 59
law 7114
subst 7113 59 0 2792 7115
mp 7042 7112 7116
intro 7117
mp 7040 7041 7118
= 527 379
* 527 193
* 379 193
= 7121 7122
* 534 193
= 7124 7121
= 534 527
imp 7125 7126
* 705 193
= 7128 221
= 705 5
imp 7129 7130
all 7131
spec 229 527 2792
spec 7132 379 7133
spec 7127 1 7134
* 534 1
* 527 1
= 7136 7137
* 534 363
= 7139 1
* 69 527
* 379 69
* 363 534
= 7143 1
= 127 1
* 69 379
* 363 527
= 7147 1
* 17 379
* 5 7149
* 527 363
= 1 7151
= 7151 1
* 5 17
* 379 7154
* 17 112
* 527 7156
= 7157 1
* 379 17
* 5 7159
* 527 112
* 17 7161
= 7162 70
* 1 527
= 7137 7164
spec 66 379 2792
spec 7165 17 7166
refl 7160
law 7168
subst 7163 7159 7149 7167 7169
* 5 379
* 7171 17
* 17 527
* 7173 1
* 17 7137
= 7174 7175
* 148 1
* 112 59
= 7177 7178
all 7179
spec 86 5 2792
spec 7180 379 7181
spec 7176 17 7182
* 379 5
* 7184 17
* 527 17
* 7186 112
* 1 112
= 7187 7188
spec 7165 5 7166
refl 7185
law 7191
subst 7189 7184 7171 7190 7192
= 1 7187
* 7186 1
* 527 70
= 7195 7196
* 534 5
* 7198 1
* 534 59
= 7199 7200
all 7201
spec 86 379 2792
spec 7202 5 7203
spec 7197 17 7204
subst 7194 7185 7155 7205 7192
subst 7158 7185 7172 7193 7206
subst 7158 7172 7160 7183 7207
subst 7158 7160 7150 7170 7208
= 7151 7137
= 253 7188
spec 66 17 2792
spec 7211 5 7212
refl 7142
law 7214
subst 7210 69 7154 7213 7215
subst 7153 7155 7150 7209 7216
subst 7152 7142 7150 7217 7215
* 7154 379
* 7156 1
* 17 253
= 7220 7221
spec 7180 17 7181
spec 7222 379 7223
= 7147 7164
refl 7146
law 7226
subst 7225 69 7154 7213 7227
subst 7148 7219 7150 7224 7228
subst 7148 7150 7142 7218 7229
= 1 7147
= 4877 1007
imp 7232 89
all 7233
imp 7234 89
+ 1012 527
= 17 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7235 7241
imp 7242 89
imp 7243 89
imp 1003 7244
imp 7245 89
imp 7246 89
imp 748 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
= 5851 705
= 948 705
imp 7257 89
all 7258
imp 7259 89
= 379 0
imp 7260 7261
+ 705 1
= 7263 794
imp 7264 89
all 7265
imp 7266 89
+ 1004 112
= 7268 956
= 577 5378
imp 7270 89
all 7271
imp 7272 89
+ 5383 127
= 17 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7273 7279
imp 7280 89
imp 7281 89
imp 5376 7282
imp 7283 89
imp 7284 89
imp 748 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
* 59 794
= 7294 17
imp 7295 89
imp 1066 7296
imp 7297 89
imp 7298 89
imp 7293 7299
imp 7300 89
imp 7301 89
imp 995 7302
imp 7303 89
imp 7304 89
imp 7269 7305
imp 7306 89
imp 7307 89
all 7308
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
imp 7267 7319
imp 7320 89
imp 7262 7321
imp 7322 89
= 1220 794
imp 7324 89
all 7325
imp 7326 89
= 527 0
imp 7327 7328
+ 794 1
= 7330 923
imp 7331 89
all 7332
imp 7333 89
+ 956 112
= 7335 996
= 577 970
imp 7337 89
all 7338
imp 7339 89
+ 975 127
= 17 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7340 7346
imp 7347 89
imp 7348 89
imp 965 7349
imp 7350 89
imp 7351 89
imp 748 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
* 59 923
= 7361 17
imp 7362 89
imp 1066 7363
imp 7364 89
imp 7365 89
imp 7360 7366
imp 7367 89
imp 7368 89
imp 1262 7369
imp 7370 89
imp 7371 89
imp 7336 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7334 7386
imp 7387 89
imp 7329 7388
imp 7389 89
+ 705 379
= 7391 794
= 1549 1608
imp 7393 89
all 7394
imp 7395 89
+ 1613 534
= 17 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7396 7402
imp 7403 89
imp 7404 89
imp 1605 7405
imp 7406 89
imp 7407 89
imp 748 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
* 253 527
= 7417 127
imp 7027 7418
imp 7255 7419
imp 7416 7420
imp 7392 7421
imp 7390 7422
+ 1005 1
= 7424 923
imp 7425 89
all 7426
imp 7427 89
= 534 0
imp 7428 7429
+ 923 1
= 7431 1004
imp 7432 89
all 7433
imp 7434 89
+ 996 112
= 7436 1598
v n19
= 169 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 772
all 7443
all 7444
* 6243 5
s 7446
= 966 7447
imp 7448 89
all 7449
imp 7450 89
* 1 7447
+ 7452 379
= 17 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7451 7458
imp 7459 89
imp 7460 89
imp 7445 7461
imp 7462 89
imp 7463 89
imp 748 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
= 577 1237
imp 7473 89
all 7474
imp 7475 89
+ 1242 127
= 17 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7476 7482
imp 7483 89
imp 7484 89
imp 1234 7485
imp 7486 89
imp 7487 89
imp 748 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
* 59 1004
= 7497 17
imp 7498 89
imp 1066 7499
imp 7500 89
imp 7501 89
imp 7496 7502
imp 7503 89
imp 7504 89
imp 7472 7505
imp 7506 89
imp 7507 89
imp 7437 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7435 7522
imp 7523 89
imp 7430 7524
imp 7525 89
+ 794 527
= 7527 923
= 5359 1572
imp 7529 89
all 7530
imp 7531 89
+ 1577 705
= 17 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7532 7538
imp 7539 89
imp 7540 89
imp 1569 7541
imp 7542 89
imp 7543 89
imp 748 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
= 680 1497
imp 7553 89
all 7554
imp 7555 89
+ 1502 112
= 17 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7556 7562
imp 7563 89
imp 7564 89
imp 1495 7565
imp 7566 89
imp 7567 89
imp 748 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
= 3632 379
imp 7576 7577
imp 1633 7578
imp 7552 7579
imp 7528 7580
imp 7526 7581
all 7582
+ 1606 1
= 7584 1004
imp 7585 89
all 7586
imp 7587 89
= 705 0
imp 7588 7589
+ 1004 1
= 7591 956
imp 7592 89
all 7593
imp 7594 89
+ 1598 112
= 7596 967
v n20
= 169 7598
imp 7599 89
all 7600
imp 7601 89
imp 7602 772
all 7603
all 7604
s 1227
* 7606 5
s 7607
= 966 7608
imp 7609 89
all 7610
imp 7611 89
* 1 7608
+ 7613 379
= 17 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7612 7619
imp 7620 89
imp 7621 89
imp 7605 7622
imp 7623 89
imp 7624 89
imp 748 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
= 577 7447
imp 7634 89
all 7635
imp 7636 89
+ 7452 127
= 17 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 89
imp 7445 7646
imp 7647 89
imp 7648 89
imp 748 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
* 59 956
= 7658 17
imp 7659 89
imp 1066 7660
imp 7661 89
imp 7662 89
imp 7657 7663
imp 7664 89
imp 7665 89
imp 7633 7666
imp 7667 89
imp 7668 89
imp 7597 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7595 7683
imp 7684 89
imp 7590 7685
imp 7686 89
+ 923 534
= 7688 1004
imp 7077 1635
imp 6046 7690
imp 5403 7691
imp 7689 7692
imp 7687 7693
all 7694
all 7695
+ 1570 1
= 7697 956
imp 7698 89
all 7699
imp 7700 89
= 794 0
imp 7701 7702
+ 956 1
= 7704 996
imp 7705 89
all 7706
imp 7707 89
+ 967 112
= 7709 1097
v n21
= 169 7711
imp 7712 89
all 7713
imp 7714 89
imp 7715 772
all 7716
all 7717
s 7438
* 7719 5
s 7720
= 966 7721
imp 7722 89
all 7723
imp 7724 89
* 1 7721
+ 7726 379
= 17 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7725 7732
imp 7733 89
imp 7734 89
imp 7718 7735
imp 7736 89
imp 7737 89
imp 748 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
= 577 7608
imp 7747 89
all 7748
imp 7749 89
+ 7613 127
= 17 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 7750 7756
imp 7757 89
imp 7758 89
imp 7605 7759
imp 7760 89
imp 7761 89
imp 748 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
* 59 996
= 7771 17
imp 7772 89
imp 1066 7773
imp 7774 89
imp 7775 89
imp 7770 7776
imp 7777 89
imp 7778 89
imp 7746 7779
imp 7780 89
imp 7781 89
imp 7710 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7708 7796
imp 7797 89
imp 7703 7798
imp 7799 89
imp 1066 7295
imp 7293 7801
imp 995 7802
imp 7269 7803
imp 7800 7804
all 7805
all 7806
all 7807
+ 4949 1
= 7809 996
imp 7810 89
all 7811
imp 7812 89
imp 7813 1554
+ 996 1
= 7815 1598
imp 7816 89
all 7817
imp 7818 89
+ 1097 112
= 7820 958
v n22
= 169 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 772
all 7827
all 7828
s 7598
* 7830 5
s 7831
= 966 7832
imp 7833 89
all 7834
imp 7835 89
* 1 7832
+ 7837 379
= 17 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 7836 7843
imp 7844 89
imp 7845 89
imp 7829 7846
imp 7847 89
imp 7848 89
imp 748 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
= 577 7721
imp 7858 89
all 7859
imp 7860 89
+ 7726 127
= 17 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7861 7867
imp 7868 89
imp 7869 89
imp 7718 7870
imp 7871 89
imp 7872 89
imp 748 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 1639
imp 7882 89
imp 7883 89
imp 7857 7884
imp 7885 89
imp 7886 89
imp 7821 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7819 7901
imp 7902 89
imp 7814 7903
imp 7904 89
imp 7360 1891
imp 1262 7906
imp 7336 7907
imp 7905 7908
all 7909
all 7910
all 7911
all 7912
+ 968 1
= 7914 527
imp 7915 89
all 7916
imp 7917 89
imp 7918 1554
= 1556 967
imp 7920 89
all 7921
imp 7922 89
= 1561 1227
v n23
= 169 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 772
all 7930
all 7931
s 7711
* 7933 5
s 7934
= 966 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 379
= 17 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
imp 7948 89
imp 7932 7949
imp 7950 89
imp 7951 89
imp 748 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 1642
imp 7961 89
imp 7962 89
imp 7924 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7923 7977
imp 7978 89
imp 7919 7979
imp 7980 89
= 1487 1598
imp 7472 1892
imp 7982 7983
imp 7981 7984
all 7985
all 7986
all 7987
all 7988
all 7989
spec 1901 705 2792
spec 7990 534 7991
spec 7913 379 7992
spec 7808 127 7993
spec 7696 112 7994
spec 7583 17 7995
spec 7423 5 7996
mp 7323 7997 2792
mp 7256 7998 2792
mp 7255 7999 2792
mp 2231 8000 2792
mp 1453 8001 2792
subst 7231 7146 112 8002 7227
subst 7145 7146 7142 7230 8003
imp 7260 7328
imp 7293 7366
imp 8006 89
imp 8007 89
imp 995 8008
imp 8009 89
imp 8010 89
imp 7269 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 7267 8025
imp 8026 89
imp 8005 8027
imp 8028 89
imp 7327 7429
imp 7360 7502
imp 8031 89
imp 8032 89
imp 1262 8033
imp 8034 89
imp 8035 89
imp 7336 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 7334 8050
imp 8051 89
imp 8030 8052
imp 8053 89
* 253 534
= 8055 127
imp 7027 8056
imp 7255 8057
imp 7416 8058
imp 7392 8059
imp 8054 8060
imp 7428 7589
imp 7496 7663
imp 8063 89
imp 8064 89
imp 7472 8065
imp 8066 89
imp 8067 89
imp 7437 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 7435 8082
imp 8083 89
imp 8062 8084
imp 8085 89
= 1634 379
imp 7576 8087
imp 1633 8088
imp 7552 8089
imp 7528 8090
imp 8086 8091
all 8092
imp 7588 7702
imp 7657 7776
imp 8095 89
imp 8096 89
imp 7633 8097
imp 8098 89
imp 8099 89
imp 7597 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 7595 8114
imp 8115 89
imp 8094 8116
imp 8117 89
imp 7077 7295
imp 6046 8119
imp 5403 8120
imp 7689 8121
imp 8118 8122
all 8123
all 8124
= 923 0
imp 7701 8126
* 59 1598
= 8128 17
imp 8129 89
imp 1066 8130
imp 8131 89
imp 8132 89
imp 7770 8133
imp 8134 89
imp 8135 89
imp 7746 8136
imp 8137 89
imp 8138 89
imp 7710 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 7708 8153
imp 8154 89
imp 8127 8155
imp 8156 89
imp 1066 7362
imp 7293 8158
imp 995 8159
imp 7269 8160
imp 8157 8161
all 8162
all 8163
all 8164
spec 7913 527 7992
spec 8165 127 8166
spec 8125 112 8167
spec 8093 17 8168
spec 8061 5 8169
mp 8029 8170 2792
mp 7256 8171 2792
mp 7255 8172 2792
mp 2231 8173 2792
mp 1453 8174 2792
subst 7144 112 7142 8004 8175
* 5 7173
= 1 7143
* 7154 527
spec 7222 527 7223
* 1 534
= 7143 8181
refl 7141
law 8183
subst 8182 69 7154 7213 8184
subst 7144 8179 8177 8180 8185
subst 8178 7141 8177 8186 8184
* 527 7154
* 534 7156
= 8189 1
* 5 7186
* 534 112
* 17 8192
= 8193 70
= 7136 8181
spec 66 527 2792
spec 8195 17 8196
refl 8191
law 8198
subst 8194 7186 7173 8197 8199
* 5 527
* 8201 17
* 17 534
* 8203 1
* 17 7136
= 8204 8205
spec 7180 527 7181
spec 8206 17 8207
* 527 5
* 8209 17
* 534 17
* 8211 112
= 8212 7188
spec 8195 5 8196
refl 8210
law 8215
subst 8213 8209 8201 8214 8216
= 1 8212
* 8211 1
* 534 70
= 8219 8220
* 705 5
* 8222 1
* 705 59
= 8223 8224
all 8225
spec 86 527 2792
spec 8226 5 8227
spec 8221 17 8228
subst 8218 8210 8188 8229 8216
subst 8190 8210 8202 8217 8230
subst 8190 8202 8191 8208 8231
subst 8190 8191 8177 8200 8232
= 7139 7136
* 527 69
refl 8235
law 8236
subst 8234 69 7154 7213 8237
subst 7140 8188 8177 8233 8238
subst 7140 8177 7141 8187 8239
subst 7140 7141 7142 8176 8240
subst 7138 69 193 2792 8241
mp 7123 7135 8242
mp 7120 2792 8243
intro 8244
gen 8245
mp 7038 7119 8246
intro 8247
dne 8248
mp 7035 2792 8249
intro 8250
gen 8251
mp 7033 7034 8252
intro 8253
dne 8254
mp 7031 2792 8255
intro 8256
gen 8257
mp 7029 7030 8258
intro 8259
dne 8260
mp 5671 2792 8261
intro 8262
gen 8263
mp 7029 7030 8264
intro 8265
dne 8266
mp 37 2792 8267
intro 8268
gen 8269
mp 2204 5696 8270
intro 8271
dne 8272
mp 104 2792 8273
intro 8274
spec 6631 1 6632
mp 2200 8276 2792
mp 2304 8277 2792
subst 1366 1 0 8278 2991
subst 4097 0 1 8279 6635
mp 104 2792 8280
intro 8281
mp 5670 8275 8282
intro 8283
dne 8284
intro 8285
intro 8286
gen 8287
gen 8288
gen 8289
gen 8290
mp 2310 7003 8291
intro 8292
mp 2167 2792 2792
intro 8294
intro 8295
mp 2190 2792 8296
intro 8297
dne 8298
mp 2166 8299 2792
intro 8300
intro 8301
gen 8302
gen 8303
gen 8304
mp 2196 8293 8305
intro 8306
imp 1816 244
all 8308
imp 2161 8309
all 8310
imp 1790 244
all 8312
ind 2161
spec 1791 1 2792
mp 1790 8315 2792
subst 1366 1 51 8316 2991
spec 235 0 2792
subst 244 51 1 8317 8318
intro 8319
gen 8320
mp 8313 8314 8321
= 169 1426
imp 8323 89
all 8324
imp 8325 89
imp 8326 772
all 8327
all 8328
* 1131 5
s 8330
= 680 8331
imp 8332 89
all 8333
imp 8334 89
* 1 8331
+ 8336 112
= 17 8337
imp 8338 89
all 8339
imp 8340 89
imp 8341 89
imp 8335 8342
imp 8343 89
imp 8344 89
imp 8329 8345
imp 8346 89
imp 8347 89
imp 748 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
= 5 303
imp 8357 89
imp 1066 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8356 8363
spec 1860 5 2792
spec 8364 1 8365
mp 1816 8366 2792
subst 2949 5 1851 2792 2980
= 231 298
imp 8369 89
all 8370
imp 8371 89
= 231 576
imp 8373 89
all 8374
imp 8375 89
= 231 583
imp 8377 89
all 8378
imp 8379 89
imp 244 8380
imp 8376 8381
spec 251 168 2792
spec 8382 1 8383
spec 235 17 2792
mp 8372 8384 8385
imp 1066 244
spec 8387 1 2792
mp 1850 8388 2792
mp 244 8386 8389
subst 244 1851 5 8368 8390
intro 8391
mp 1852 2792 2792
intro 8393
intro 8394
mp 1854 2792 8395
intro 8396
dne 8397
mp 1852 8392 8398
intro 8399
mp 1850 2792 2792
intro 8401
intro 8402
mp 1854 2792 8403
intro 8404
dne 8405
mp 1850 8400 8406
intro 8407
mp 1855 8408 2792
mp 240 2792 8409
intro 8410
gen 8411
mp 1857 8367 8412
intro 8413
dne 8414
intro 8415
gen 8416
intro 8417
gen 8418
mp 8311 8322 8419
mp 2162 8307 8420
intro 8421
imp 5843 5042
imp 5260 5055
imp 8424 89
imp 8425 89
imp 4984 8426
imp 8427 89
imp 8428 89
imp 5850 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 5849 8443
imp 8444 89
imp 8423 8445
imp 8446 89
+ 112 17
= 8448 0
imp 5974 8449
+ 534 527
* 59 8451
= 8452 17
imp 8453 89
imp 1066 8454
imp 8455 89
imp 8456 89
imp 5946 8457
imp 8458 89
imp 8459 89
imp 5331 8460
imp 8461 89
imp 8462 89
imp 5980 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 5979 8477
imp 8478 89
imp 8450 8479
imp 8480 89
imp 6133 2530
+ 705 534
* 59 8483
= 8484 17
imp 8485 89
imp 1066 8486
imp 8487 89
imp 8488 89
imp 6105 8489
imp 8490 89
imp 8491 89
imp 5502 8492
imp 8493 89
imp 8494 89
imp 6139 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 6138 8509
imp 8510 89
imp 8482 8511
imp 8512 89
* 578 1
* 1040 8514
* 8515 945
* 1426 17
= 8516 8517
* 1391 112
s 8519
+ 8520 1
= 8521 5576
imp 8522 89
all 8523
imp 8524 89
+ 5581 8519
= 17 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8525 8531
imp 8532 89
imp 8533 89
imp 5574 8534
imp 8535 89
imp 8536 89
imp 748 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
* 947 127
s 8546
+ 8547 1
= 8548 2358
imp 8549 89
all 8550
imp 8551 89
+ 2363 8546
= 17 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8552 8558
imp 8559 89
imp 8560 89
imp 2355 8561
imp 8562 89
imp 8563 89
imp 748 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
* 1219 379
s 8573
+ 8574 1
= 8575 2025
imp 8576 89
all 8577
imp 8578 89
+ 2030 8573
= 17 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8579 8585
imp 8586 89
imp 8587 89
imp 2022 8588
imp 8589 89
imp 8590 89
imp 748 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
+ 844 578
= 8600 1426
+ 1426 844
= 8602 1391
* 1005 527
s 8604
+ 8605 1
= 8606 2095
imp 8607 89
all 8608
imp 8609 89
+ 2100 8604
= 17 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 8610 8616
imp 8617 89
imp 8618 89
imp 2092 8619
imp 8620 89
imp 8621 89
imp 748 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
= 680 2358
imp 8631 89
all 8632
imp 8633 89
+ 2363 112
= 17 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8634 8640
imp 8641 89
imp 8642 89
imp 2355 8643
imp 8644 89
imp 8645 89
imp 748 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
* 8517 1
* 8655 2121
= 8656 8519
= 6232 1391
imp 8658 89
all 8659
imp 8660 89
= 2121 0
imp 8661 8662
= 5359 947
imp 8664 89
all 8665
imp 8666 89
+ 1005 112
= 8668 1606
= 577 5477
imp 8670 89
all 8671
imp 8672 89
+ 5482 127
= 17 8674
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 8673 8679
imp 8680 89
imp 8681 89
imp 5474 8682
imp 8683 89
imp 8684 89
imp 748 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
+ 794 705
* 59 8694
= 8695 17
imp 8696 89
imp 1066 8697
imp 8698 89
imp 8699 89
imp 8693 8700
imp 8701 89
imp 8702 89
imp 6278 8703
imp 8704 89
imp 8705 89
imp 8669 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8667 8720
imp 8721 89
imp 8663 8722
imp 8723 89
imp 8657 8724
imp 8654 8725
imp 8599 8726
imp 8630 8727
imp 8603 8728
+ 1391 1426
= 8730 947
* 1606 534
s 8732
+ 8733 1
= 8734 4959
imp 8735 89
all 8736
imp 8737 89
+ 4964 8732
= 17 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8738 8744
imp 8745 89
imp 8746 89
imp 4956 8747
imp 8748 89
imp 8749 89
imp 748 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
= 680 2025
imp 8759 89
all 8760
imp 8761 89
+ 2030 112
= 17 8763
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
imp 8762 8768
imp 8769 89
imp 8770 89
imp 2022 8771
imp 8772 89
imp 8773 89
imp 748 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
= 5050 8546
+ 2023 1
= 8784 947
imp 8785 89
all 8786
imp 8787 89
= 5049 0
imp 8788 8789
= 948 1219
imp 8791 89
all 8792
imp 8793 89
+ 1606 112
= 8795 1570
= 169 7606
imp 8797 89
all 8798
imp 8799 89
imp 8800 772
all 8801
all 8802
s 1235
* 8804 5
s 8805
= 966 8806
imp 8807 89
all 8808
imp 8809 89
* 1 8806
+ 8811 379
= 17 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8810 8817
imp 8818 89
imp 8819 89
imp 8803 8820
imp 8821 89
imp 8822 89
imp 748 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
= 577 6253
imp 8832 89
all 8833
imp 8834 89
+ 6258 127
= 17 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8835 8841
imp 8842 89
imp 8843 89
imp 6250 8844
imp 8845 89
imp 8846 89
imp 748 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
+ 923 794
* 59 8856
= 8857 17
imp 8858 89
imp 1066 8859
imp 8860 89
imp 8861 89
imp 8855 8862
imp 8863 89
imp 8864 89
imp 8831 8865
imp 8866 89
imp 8867 89
imp 8796 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 8794 8882
imp 8883 89
imp 8790 8884
imp 8885 89
imp 8783 8886
imp 8782 8887
imp 5260 8888
imp 8758 8889
imp 8731 8890
all 8891
+ 947 1391
= 8893 1219
= 680 2095
imp 8895 89
all 8896
imp 8897 89
+ 2100 112
= 17 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 8898 8904
imp 8905 89
imp 8906 89
imp 2092 8907
imp 8908 89
imp 8909 89
imp 748 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
+ 2093 1
= 8919 1219
imp 8920 89
all 8921
imp 8922 89
= 8451 0
imp 8923 8924
= 1220 1005
imp 8926 89
all 8927
imp 8928 89
+ 1570 112
= 8930 4949
= 169 7719
imp 8932 89
all 8933
imp 8934 89
imp 8935 772
all 8936
all 8937
s 6243
* 8939 5
s 8940
= 966 8941
imp 8942 89
all 8943
imp 8944 89
* 1 8941
+ 8946 379
= 17 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8945 8952
imp 8953 89
imp 8954 89
imp 8938 8955
imp 8956 89
imp 8957 89
imp 748 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
= 577 8806
imp 8967 89
all 8968
imp 8969 89
+ 8811 127
= 17 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8970 8976
imp 8977 89
imp 8978 89
imp 8803 8979
imp 8980 89
imp 8981 89
imp 748 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
+ 1004 923
* 59 8991
= 8992 17
imp 8993 89
imp 1066 8994
imp 8995 89
imp 8996 89
imp 8990 8997
imp 8998 89
imp 8999 89
imp 8966 9000
imp 9001 89
imp 9002 89
imp 8931 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 8929 9017
imp 9018 89
imp 8925 9019
imp 9020 89
imp 8453 9021
imp 8918 9022
imp 5946 9023
imp 5331 9024
imp 8894 9025
all 9026
all 9027
+ 4957 1
= 9029 1005
imp 9030 89
all 9031
imp 9032 89
= 8483 0
imp 9033 9034
= 7424 1606
imp 9036 89
all 9037
imp 9038 89
+ 4949 112
= 9040 968
= 169 7830
imp 9042 89
all 9043
imp 9044 89
imp 9045 772
all 9046
all 9047
s 7606
* 9049 5
s 9050
= 966 9051
imp 9052 89
all 9053
imp 9054 89
* 1 9051
+ 9056 379
= 17 9057
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 9055 9062
imp 9063 89
imp 9064 89
imp 9048 9065
imp 9066 89
imp 9067 89
imp 748 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
= 577 8941
imp 9077 89
all 9078
imp 9079 89
+ 8946 127
= 17 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 9080 9086
imp 9087 89
imp 9088 89
imp 8938 9089
imp 9090 89
imp 9091 89
imp 748 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
+ 956 1004
* 59 9101
= 9102 17
imp 9103 89
imp 1066 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
imp 9109 89
imp 9076 9110
imp 9111 89
imp 9112 89
imp 9041 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9039 9127
imp 9128 89
imp 9035 9129
imp 9130 89
imp 8485 9131
imp 1066 9132
imp 6105 9133
imp 5502 9134
imp 6139 9135
all 9136
all 9137
all 9138
+ 5304 1
= 9140 1606
imp 9141 89
all 9142
imp 9143 89
imp 9144 1554
= 7584 1570
imp 9146 89
all 9147
imp 9148 89
+ 968 112
= 9150 1235
= 169 7933
imp 9152 89
all 9153
imp 9154 89
imp 9155 772
all 9156
all 9157
s 7719
* 9159 5
s 9160
= 966 9161
imp 9162 89
all 9163
imp 9164 89
* 1 9161
+ 9166 379
= 17 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9165 9172
imp 9173 89
imp 9174 89
imp 9158 9175
imp 9176 89
imp 9177 89
imp 748 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
= 577 9051
imp 9187 89
all 9188
imp 9189 89
+ 9056 127
= 17 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9190 9196
imp 9197 89
imp 9198 89
imp 9048 9199
imp 9200 89
imp 9201 89
imp 748 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 1639
imp 9211 89
imp 9212 89
imp 9186 9213
imp 9214 89
imp 9215 89
imp 9151 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9149 9230
imp 9231 89
imp 9145 9232
imp 9233 89
imp 1548 9234
imp 1066 9235
imp 8693 9236
imp 6278 9237
imp 8669 9238
all 9239
all 9240
all 9241
all 9242
= 1487 1570
+ 5475 1
= 9245 527
imp 9246 89
all 9247
imp 9248 89
imp 9249 1554
= 1556 4949
imp 9251 89
all 9252
imp 9253 89
= 1561 6243
s 7822
= 169 9256
imp 9257 89
all 9258
imp 9259 89
imp 9260 772
all 9261
all 9262
s 7830
* 9264 5
s 9265
= 966 9266
imp 9267 89
all 9268
imp 9269 89
* 1 9266
+ 9271 379
= 17 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9270 9277
imp 9278 89
imp 9279 89
imp 9263 9280
imp 9281 89
imp 9282 89
imp 748 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 1642
imp 9292 89
imp 9293 89
imp 9255 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9254 9308
imp 9309 89
imp 9250 9310
imp 9311 89
imp 1548 9312
imp 1066 9313
imp 1546 9314
imp 8831 9315
imp 9244 9316
all 9317
all 9318
all 9319
all 9320
all 9321
spec 1674 1426 2792
spec 9322 844 9323
spec 9243 945 9324
spec 9139 578 9325
spec 9028 8517 9326
spec 8892 1040 9327
spec 8729 8514 9328
= 8602 1
+ 844 379
s 9331
+ 1426 527
s 9333
= 9334 193
refl 9332
law 9336
subst 9335 9331 534 2792 9337
+ 379 527
+ 51 9339
+ 51 9340
= 1 9334
= 9334 1
+ 9340 51
+ 527 534
+ 51 9345
+ 9346 51
= 9347 1
+ 9339 51
+ 51 9349
+ 9345 51
+ 51 9351
= 9352 231
= 9351 1
+ 51 527
+ 379 9355
+ 527 231
+ 51 1556
= 9357 9358
+ 534 8
+ 5 6016
= 9360 9361
all 9362
spec 34 379 2792
spec 9363 51 9364
spec 9359 527 9365
+ 527 51
+ 379 9367
+ 534 51
+ 527 9369
= 9370 1556
+ 1 534
= 6016 9372
spec 15 527 2792
spec 9373 51 9374
refl 9368
law 9376
subst 9371 9367 9355 9375 9377
+ 9345 1
+ 527 6016
= 9379 9380
+ 534 5
+ 9382 1
= 9383 9360
all 9384
spec 23 379 2792
spec 9385 527 9386
spec 9381 51 9387
subst 9354 9368 9356 9378 9388
subst 9354 9356 9340 9366 9389
refl 9350
law 9391
subst 9353 9349 9340 9390 9392
+ 9346 1
+ 51 9379
= 9394 9395
+ 51 5
+ 9397 1
+ 51 8
= 9398 9399
all 9400
spec 23 51 2792
spec 9401 9339 9402
spec 9396 51 9403
subst 9348 9350 9341 9393 9404
s 9340
= 1 9347
+ 9340 0
s 9408
+ 9346 0
s 9410
= 9411 193
add0 9340
law 9413
refl 9409
law 9415
subst 9412 9408 9340 9414 9416
addS 9340 0
law 9418
subst 9348 9409 9406 9417 9419
refl 9344
law 9421
subst 9407 9344 9406 9420 9422
= 9333 1
+ 9355 379
+ 51 534
+ 9426 527
= 9427 1
+ 51 5049
+ 51 8451
= 9430 231
spec 9373 379 9374
refl 9429
law 9433
subst 9431 5049 9339 9432 9434
+ 9426 1
+ 51 6016
= 9436 9437
spec 9401 527 9402
spec 9438 379 9439
subst 9428 9429 9340 9435 9440
+ 1 527
= 9333 9442
= 1426 1
= 1 9369
= 9369 1
+ 527 0
s 9447
+ 534 0
s 9449
= 9450 193
add0 527
law 9452
refl 9448
law 9454
subst 9451 9447 527 9453 9455
addS 527 0
law 9457
subst 9446 9448 844 9456 9458
refl 9367
law 9460
subst 9445 9367 844 9459 9461
subst 9444 9367 9355 9375 9462
refl 9331
law 9464
subst 9443 844 9355 9463 9465
subst 9424 9425 9340 9441 9466
subst 9335 9331 9340 9467 9337
subst 9343 9406 9344 9423 9468
subst 9343 9344 9341 9405 9469
subst 9342 9332 9341 9470 9337
+ 51 379
+ 9355 9472
+ 9426 9355
= 9474 1
+ 527 9472
+ 51 9476
+ 534 9355
+ 51 9478
= 9479 231
= 9478 1
+ 534 231
= 9482 9437
+ 705 8
+ 5 7263
= 9484 9485
all 9486
spec 34 527 2792
spec 9487 51 9488
spec 9483 379 9489
subst 9481 9429 9340 9435 9490
refl 9477
law 9492
subst 9480 9476 9340 9491 9493
spec 9438 9472 9439
subst 9475 9477 9341 9494 9495
+ 9355 578
+ 9426 844
= 9498 9436
= 844 1
+ 379 51
= 1556 9442
spec 15 379 2792
spec 9502 51 9503
= 1 9367
= 9367 1
+ 379 0
s 9507
= 9448 193
add0 379
law 9510
refl 9508
law 9512
subst 9509 9507 379 9511 9513
addS 379 0
law 9515
subst 9506 9508 578 9514 9516
refl 9501
law 9518
subst 9505 9501 578 9517 9519
subst 9500 9501 9472 9504 9520
refl 9497
law 9522
subst 9499 578 9472 9521 9523
+ 1 844
= 8602 9525
refl 8600
law 9527
subst 9526 844 9355 9463 9528
subst 9330 9497 9473 9524 9529
subst 9330 9473 9341 9496 9530
subst 9330 9341 9332 9471 9531
subst 9330 9332 1426 9338 9532
mp 8601 9329 9533
= 680 1007
imp 9535 89
all 9536
imp 9537 89
+ 1012 112
= 17 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 89
imp 1003 9547
imp 9548 89
imp 9549 89
imp 748 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
* 1005 112
s 9559
+ 9560 1
= 9561 2095
imp 9562 89
all 9563
imp 9564 89
+ 2100 9559
= 17 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9565 9571
imp 9572 89
imp 9573 89
imp 2092 9574
imp 9575 89
imp 9576 89
imp 748 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9558 9585
spec 884 534 2792
spec 9586 17 9587
mp 2231 9588 2792
mp 8599 9534 9589
* 1219 112
s 9591
+ 9592 1
= 9593 2025
imp 9594 89
all 9595
imp 9596 89
+ 2030 9591
= 17 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9597 9603
imp 9604 89
imp 9605 89
imp 2022 9606
imp 9607 89
imp 9608 89
imp 748 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 7077 9617
spec 884 527 2792
spec 9618 5 9619
mp 2255 9620 2792
mp 8572 9590 9621
* 947 112
s 9623
+ 9624 1
= 9625 2358
imp 9626 89
all 9627
imp 9628 89
+ 2363 9623
= 17 9630
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 9629 9635
imp 9636 89
imp 9637 89
imp 2355 9638
imp 9639 89
imp 9640 89
imp 748 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 7576 9649
spec 884 379 2792
spec 9650 1 9651
mp 7027 9652 2792
mp 8545 9622 9653
* 8517 1040
* 9655 2121
= 9656 1
* 5 8514
* 9658 127
* 844 9659
* 1040 1
* 9661 112
* 578 9662
+ 9660 9663
* 17 1040
* 9665 379
* 1426 9666
* 8517 5
* 9668 127
* 844 9669
+ 9667 9670
= 9671 1
* 844 17
* 578 17
+ 9673 9674
* 1426 112
* 844 112
+ 9676 9677
* 193 112
= 9678 9679
= 1 705
= 1 9333
subst 9682 9331 534 2792 9465
refl 534
law 9684
subst 9681 534 9331 9683 9685
= 9678 1
+ 7149 7173
+ 17 9688
+ 17 9689
* 9332 17
* 9334 112
= 1 9692
= 9692 1
* 9341 17
+ 51 9346
* 9696 112
= 9697 1
* 9340 17
+ 890 9699
* 9346 112
+ 1199 9701
= 9702 1
+ 17 9699
+ 112 9701
= 9705 113
= 9701 1
* 9339 17
+ 890 9708
* 9345 112
+ 1199 9710
= 9711 1
+ 17 9708
+ 112 9710
= 9714 113
= 9710 1
+ 7159 7186
+ 7161 8192
= 9718 1
+ 7149 7186
* 112 527
+ 9721 8192
+ 9721 1
= 9722 9723
refl 9720
law 9725
subst 9724 7186 7173 8197 9726
+ 1 8192
= 9718 9728
refl 9717
law 9730
subst 9729 7159 7149 7167 9731
subst 9719 9720 9688 9727 9732
* 9345 1
+ 7137 7136
= 9734 9735
* 9382 1
+ 7136 59
= 9737 9738
all 9739
spec 80 379 2792
spec 9740 527 9741
spec 9736 17 9742
subst 9716 9717 9688 9733 9743
refl 9713
law 9745
subst 9715 9708 9688 9744 9746
+ 1 9710
= 9711 9748
spec 56 17 2792
refl 9709
law 9751
subst 9749 890 17 9750 9752
subst 9712 9713 9689 9747 9753
* 9346 1
+ 55 9734
= 9755 9756
* 9397 1
+ 55 59
= 9758 9759
all 9760
spec 80 51 2792
spec 9761 9339 9762
spec 9757 17 9763
subst 9707 9709 9689 9754 9764
refl 9704
law 9766
subst 9706 9699 9689 9765 9767
+ 1 9701
= 9702 9769
refl 9700
law 9771
subst 9770 890 17 9750 9772
subst 9703 9704 9690 9768 9773
* 9696 1
+ 55 9755
= 9775 9776
spec 9761 9340 9762
spec 9777 17 9778
subst 9698 9700 9690 9774 9779
= 9692 7188
refl 9691
law 9782
subst 9781 9332 9341 9470 9783
subst 9694 9695 9690 9780 9784
subst 9693 9691 9690 9785 9783
+ 17 7173
+ 17 7149
+ 9787 9788
* 112 534
+ 112 9790
+ 112 9721
+ 9791 9792
= 9793 1
+ 7173 9788
+ 17 9795
+ 9790 9792
+ 112 9797
= 9798 113
= 9797 1
+ 7173 7149
+ 17 9801
+ 9790 9721
+ 112 9803
= 9804 113
+ 9790 1
+ 1 9790
= 9806 9807
spec 15 7173 2792
spec 9808 7149 9809
refl 9802
law 9811
subst 9805 9801 9688 9810 9812
+ 9790 113
+ 112 9806
= 9814 9815
* 127 705
+ 9817 8
+ 9817 1
+ 5 9819
= 9818 9820
all 9821
spec 34 7173 2792
spec 9822 17 9823
spec 9816 7149 9824
subst 9800 9802 9689 9813 9825
refl 9796
law 9827
subst 9799 9795 9689 9826 9828
+ 9791 1
= 9830 9815
+ 127 5
+ 9832 1
+ 127 8
= 9833 9834
all 9835
spec 23 17 2792
spec 9836 7173 9837
spec 9831 9788 9838
subst 9794 9796 9690 9829 9839
+ 9787 9674
+ 9791 9677
= 9842 9830
= 9677 1
* 9472 17
* 9355 112
= 9846 1
+ 890 7159
+ 1199 7161
= 9849 1
+ 17 7159
+ 112 7161
= 9852 113
refl 9851
law 9854
subst 9853 7159 7149 7167 9855
+ 1 7161
= 9849 9857
refl 9848
law 9859
subst 9858 890 17 9750 9860
subst 9850 9851 9788 9856 9861
* 9355 1
+ 55 7137
= 9863 9864
spec 9761 379 9762
spec 9865 17 9866
subst 9847 9848 9788 9862 9867
= 9677 7188
refl 9674
law 9870
subst 9869 578 9472 9521 9871
subst 9844 9845 9788 9868 9872
refl 9841
law 9874
subst 9843 9674 9788 9873 9875
+ 1 9677
= 9678 9877
= 9676 1
* 9355 17
* 9426 112
= 9881 1
+ 890 7186
+ 1199 8192
= 9884 1
+ 17 7186
+ 112 8192
= 9887 113
refl 9886
law 9889
subst 9888 7186 7173 8197 9890
= 9884 9728
refl 9883
law 9893
subst 9892 890 17 9750 9894
subst 9885 9886 9787 9891 9895
* 9426 1
+ 55 7136
= 9897 9898
spec 9761 527 9762
spec 9899 17 9900
subst 9882 9883 9787 9896 9901
= 9676 7188
refl 9673
law 9904
subst 9903 844 9355 9463 9905
subst 9879 9880 9787 9902 9906
refl 9675
law 9908
subst 9878 9673 9787 9907 9909
subst 9687 9841 9789 9876 9910
subst 9687 9789 9690 9840 9911
subst 9687 9690 9691 9786 9912
subst 9680 9331 534 9686 9913
* 1426 1
+ 9915 9670
= 9916 9678
= 1 9666
+ 527 578
= 9919 534
imp 6014 1554
imp 5403 6901
imp 9922 89
imp 9923 89
imp 6022 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 6020 9938
imp 9939 89
imp 9921 9940
imp 9941 89
+ 534 844
= 9943 705
* 70 379
= 9945 112
imp 8654 9946
imp 2231 9947
imp 7255 9948
imp 9944 9949
imp 7323 9950
+ 705 1426
= 9952 794
= 1067 127
imp 8782 9954
imp 1032 9955
imp 7416 9956
imp 9953 9957
imp 7390 9958
all 9959
+ 794 1391
= 9961 923
imp 8918 3633
imp 1633 9963
imp 1597 9964
imp 9962 9965
imp 7526 9966
all 9967
all 9968
imp 1066 1635
imp 6046 9970
imp 5403 9971
imp 6022 9972
imp 7687 9973
all 9974
all 9975
all 9976
imp 7701 1554
imp 7770 1639
imp 9979 89
imp 9980 89
imp 7746 9981
imp 9982 89
imp 9983 89
imp 7710 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 7708 9998
imp 9999 89
imp 9978 10000
imp 10001 89
imp 7293 1891
imp 995 10003
imp 7269 10004
imp 10002 10005
all 10006
all 10007
all 10008
all 10009
= 7809 527
imp 10011 89
all 10012
imp 10013 89
imp 10014 1554
= 1556 1598
imp 10016 89
all 10017
imp 10018 89
= 1561 958
imp 7857 1642
imp 10021 89
imp 10022 89
imp 10020 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10019 10037
imp 10038 89
imp 10015 10039
imp 10040 89
= 1487 996
imp 1262 1892
imp 10042 10043
imp 10041 10044
all 10045
all 10046
all 10047
all 10048
all 10049
spec 1901 534 2792
spec 10050 527 10051
spec 10010 127 10052
spec 9977 578 10053
spec 9969 17 10054
spec 9960 5 10055
spec 9951 8514 10056
mp 9942 10057 2792
= 9943 1
subst 9682 9331 9340 9467 9465
= 9943 6016
refl 9919
law 10062
subst 10061 578 9472 9521 10063
subst 10059 9476 9340 9491 10064
subst 10059 9340 9331 10060 10065
subst 10059 9331 534 2792 10066
mp 9920 10058 10067
mp 2231 10068 2792
mp 2255 10069 2792
mp 8545 10070 9653
refl 9659
law 10072
subst 9918 9659 17 10071 10073
* 844 1
+ 9676 10075
= 10076 9678
= 1 9669
= 9331 534
imp 6074 3630
imp 6105 3637
imp 10081 89
imp 10082 89
imp 5403 10083
imp 10084 89
imp 10085 89
imp 6081 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 6079 10100
imp 10101 89
imp 10080 10102
imp 10103 89
= 948 1391
imp 10105 89
all 10106
imp 10107 89
imp 10108 1554
= 5359 794
imp 10110 89
all 10111
imp 10112 89
= 8668 956
imp 8693 1639
imp 10115 89
imp 10116 89
imp 995 10117
imp 10118 89
imp 10119 89
imp 10114 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10113 10134
imp 10135 89
imp 10109 10136
imp 10137 89
= 9333 705
* 8655 127
= 10140 112
imp 7576 10141
imp 8599 10142
imp 7255 10143
imp 10139 10144
imp 10138 10145
= 1220 947
imp 10147 89
all 10148
imp 10149 89
imp 10150 7261
= 948 923
imp 10152 89
all 10153
imp 10154 89
= 8795 996
imp 8855 7299
imp 10157 89
imp 10158 89
imp 1262 10159
imp 10160 89
imp 10161 89
imp 10156 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10155 10176
imp 10177 89
imp 10151 10178
imp 10179 89
+ 1391 534
= 10181 794
= 1975 127
imp 7077 10183
imp 5260 10184
imp 7416 10185
imp 10182 10186
imp 10180 10187
all 10188
= 7424 1219
imp 10190 89
all 10191
imp 10192 89
imp 10193 7328
= 1220 1004
imp 10195 89
all 10196
imp 10197 89
= 8930 1598
imp 8990 7366
imp 10200 89
imp 10201 89
imp 7472 10202
imp 10203 89
imp 10204 89
imp 10199 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10198 10219
imp 10220 89
imp 10194 10221
imp 10222 89
+ 947 705
= 10224 923
imp 9558 1068
imp 5946 10226
imp 1597 10227
imp 10225 10228
imp 10223 10229
all 10230
all 10231
= 7584 1005
imp 10233 89
all 10234
imp 10235 89
imp 10236 7429
= 7424 956
imp 10238 89
all 10239
imp 10240 89
= 9040 967
imp 9100 7502
imp 10243 89
imp 10244 89
imp 7633 10245
imp 10246 89
imp 10247 89
imp 10242 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10241 10262
imp 10263 89
imp 10237 10264
imp 10265 89
imp 1066 3633
imp 6105 10267
imp 5403 10268
imp 6081 10269
imp 10266 10270
all 10271
all 10272
all 10273
= 7697 1606
imp 10275 89
all 10276
imp 10277 89
imp 10278 1554
= 7584 996
imp 10280 89
all 10281
imp 10282 89
= 9150 1097
imp 7746 9213
imp 10285 89
imp 10286 89
imp 10284 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10283 10301
imp 10302 89
imp 10279 10303
imp 10304 89
imp 8693 1891
imp 995 10306
imp 10114 10307
imp 10305 10308
all 10309
all 10310
all 10311
all 10312
spec 10050 844 10051
spec 10313 112 10314
spec 10274 379 10315
spec 10232 17 10316
spec 10189 1040 10317
spec 10146 1 10318
mp 10104 10319 2792
mp 10079 10320 2792
mp 2231 10321 2792
mp 8572 10322 9621
mp 7027 10323 2792
refl 9662
law 10325
subst 10078 9662 17 10324 10326
subst 10077 17 9662 10327 9909
subst 9917 17 9659 10074 10328
subst 9672 9675 8517 9914 10329
* 5 112
* 1 10331
* 112 379
* 5 10333
* 1 10334
* 379 527
* 112 10336
* 5 10337
* 1 10338
* 5 9721
* 1 10340
* 5 127
* 1 10342
* 127 379
* 5 10344
* 1 10345
* 127 10336
* 5 10347
* 1 10348
* 127 527
* 5 10350
* 1 10351
+ 10349 10352
+ 10346 10353
+ 10343 10354
+ 10341 10355
+ 10339 10356
+ 10335 10357
+ 10332 10358
= 1 9671
+ 10339 10341
+ 10335 10361
+ 10332 10362
+ 10355 10363
* 17 10336
* 5 10365
* 527 534
* 379 10367
* 17 10368
* 5 10369
* 379 534
* 17 10371
* 5 10372
+ 10370 10373
+ 10366 10374
+ 7150 10375
* 17 127
* 5 10377
* 17 10350
* 5 10379
* 127 10367
* 17 10381
* 5 10382
* 127 534
* 17 10384
* 5 10385
+ 10383 10386
+ 10380 10387
+ 10378 10388
+ 10376 10389
= 10390 1
+ 10341 10354
+ 10339 10392
+ 10335 10393
+ 10332 10394
+ 10343 10395
+ 10386 10375
+ 10383 10397
+ 10380 10398
+ 10378 10399
+ 7150 10400
= 10401 1
+ 10343 10394
+ 10332 10403
+ 7150 10399
+ 10378 10405
+ 10378 1
= 10406 10407
= 10405 1
+ 10343 10393
+ 10335 10410
+ 7150 10398
+ 10380 10412
+ 10380 1
= 10413 10414
= 10412 1
+ 10343 10392
+ 10339 10417
+ 7150 10397
+ 10383 10419
+ 10383 1
= 10420 10421
+ 10386 1
+ 7150 10423
+ 7150 1
+ 10386 10425
= 10424 10426
* 17 9721
+ 10428 8
+ 10428 1
+ 5 10430
= 10429 10431
all 10432
spec 34 10343 2792
spec 10433 10341 10434
spec 10427 10354 10435
refl 10418
law 10437
subst 10422 10417 10356 10436 10438
+ 7150 10421
+ 10383 10425
= 10440 10441
spec 10433 10339 10434
spec 10442 10392 10443
subst 10416 10418 10357 10439 10444
refl 10411
law 10446
subst 10415 10410 10357 10445 10447
+ 7150 10414
+ 10380 10425
= 10449 10450
spec 10433 10335 10434
spec 10451 10393 10452
subst 10409 10411 10358 10448 10453
refl 10404
law 10455
subst 10408 10403 10358 10454 10456
+ 7150 10407
+ 10378 10425
= 10458 10459
spec 10433 10332 10434
spec 10460 10394 10461
subst 10402 10404 10359 10457 10462
+ 10354 10363
+ 10343 10464
+ 10375 10389
+ 7150 10466
= 10467 10425
= 10466 1
+ 10341 10353
+ 10339 10470
+ 10335 10471
+ 10332 10472
+ 10346 10473
+ 10386 10374
+ 10383 10475
+ 10380 10476
+ 10378 10477
+ 10366 10478
= 10479 1
+ 10346 10472
+ 10332 10481
+ 10366 10477
+ 10378 10483
= 10484 10407
= 10483 1
+ 10346 10471
+ 10335 10487
+ 10366 10476
+ 10380 10489
= 10490 10414
= 10489 1
+ 10346 10470
+ 10339 10493
+ 10366 10475
+ 10383 10495
= 10496 10421
+ 10366 10423
+ 10366 1
+ 10386 10499
= 10498 10500
* 112 10367
* 17 10502
+ 10503 8
+ 10503 1
+ 5 10505
= 10504 10506
all 10507
spec 34 10346 2792
spec 10508 10341 10509
spec 10501 10353 10510
refl 10494
law 10512
subst 10497 10493 10392 10511 10513
+ 10366 10421
+ 10383 10499
= 10515 10516
spec 10508 10339 10509
spec 10517 10470 10518
subst 10492 10494 10393 10514 10519
refl 10488
law 10521
subst 10491 10487 10393 10520 10522
+ 10366 10414
+ 10380 10499
= 10524 10525
spec 10508 10335 10509
spec 10526 10471 10527
subst 10486 10488 10394 10523 10528
refl 10482
law 10530
subst 10485 10481 10394 10529 10531
+ 10366 10407
+ 10378 10499
= 10533 10534
spec 10508 10332 10509
spec 10535 10472 10536
subst 10480 10482 10395 10532 10537
+ 10353 10363
+ 10346 10539
+ 10374 10389
+ 10366 10541
= 10542 10499
= 10541 1
+ 10341 10352
+ 10339 10545
+ 10335 10546
+ 10332 10547
+ 10349 10548
+ 10386 10373
+ 10383 10550
+ 10380 10551
+ 10378 10552
+ 10370 10553
= 10554 1
+ 10349 10547
+ 10332 10556
+ 10370 10552
+ 10378 10558
= 10559 10407
= 10558 1
+ 10349 10546
+ 10335 10562
+ 10370 10551
+ 10380 10564
= 10565 10414
= 10564 1
+ 10349 10545
+ 10339 10568
+ 10370 10550
+ 10383 10570
= 10571 10421
+ 10370 10423
+ 10370 1
+ 10386 10574
= 10573 10575
* 534 705
* 527 10577
* 112 10578
* 17 10579
+ 10580 8
+ 10580 1
+ 5 10582
= 10581 10583
all 10584
spec 34 10349 2792
spec 10585 10341 10586
spec 10576 10352 10587
refl 10569
law 10589
subst 10572 10568 10470 10588 10590
+ 10370 10421
+ 10383 10574
= 10592 10593
spec 10585 10339 10586
spec 10594 10545 10595
subst 10567 10569 10471 10591 10596
refl 10563
law 10598
subst 10566 10562 10471 10597 10599
+ 10370 10414
+ 10380 10574
= 10601 10602
spec 10585 10335 10586
spec 10603 10546 10604
subst 10561 10563 10472 10600 10605
refl 10557
law 10607
subst 10560 10556 10472 10606 10608
+ 10370 10407
+ 10378 10574
= 10610 10611
spec 10585 10332 10586
spec 10612 10547 10613
subst 10555 10557 10473 10609 10614
+ 10352 10363
+ 10349 10616
+ 10373 10389
+ 10370 10618
= 10619 10574
= 10618 1
+ 10352 10362
+ 10332 10622
+ 10373 10388
+ 10378 10624
= 10625 10407
= 10624 1
+ 10352 10361
+ 10335 10628
+ 10373 10387
+ 10380 10630
= 10631 10414
= 10630 1
+ 10352 10341
+ 10339 10634
+ 10373 10386
+ 10383 10636
= 10637 10421
+ 10373 1
+ 1 10373
= 10639 10640
spec 15 10352 2792
spec 10641 10341 10642
refl 10635
law 10644
subst 10638 10634 10545 10643 10645
+ 10373 10421
+ 10383 10639
= 10647 10648
* 527 705
* 112 10650
* 17 10651
+ 10652 8
+ 10652 1
+ 5 10654
= 10653 10655
all 10656
spec 34 10352 2792
spec 10657 10339 10658
spec 10649 10341 10659
subst 10633 10635 10546 10646 10660
refl 10629
law 10662
subst 10632 10628 10546 10661 10663
+ 10373 10414
+ 10380 10639
= 10665 10666
spec 10657 10335 10658
spec 10667 10361 10668
subst 10627 10629 10547 10664 10669
refl 10623
law 10671
subst 10626 10622 10547 10670 10672
+ 10373 10407
+ 10378 10639
= 10674 10675
spec 10657 10332 10658
spec 10676 10362 10677
subst 10621 10623 10548 10673 10678
refl 10617
law 10680
subst 10620 10616 10548 10679 10681
+ 10374 1
+ 10370 10639
= 10683 10684
+ 10580 5
+ 10686 1
= 10687 10581
all 10688
spec 23 10349 2792
spec 10689 10352 10690
spec 10685 10363 10691
subst 10544 10617 10549 10682 10692
subst 10544 10549 10473 10615 10693
refl 10540
law 10695
subst 10543 10539 10473 10694 10696
+ 10375 1
+ 10366 10683
= 10698 10699
+ 10503 5
+ 10701 1
= 10702 10504
all 10703
spec 23 10346 2792
spec 10704 10353 10705
spec 10700 10363 10706
subst 10469 10540 10474 10697 10707
subst 10469 10474 10395 10538 10708
refl 10465
law 10710
subst 10468 10464 10395 10709 10711
+ 10376 1
+ 7150 10698
= 10713 10714
+ 10428 5
+ 10716 1
= 10717 10429
all 10718
spec 23 10343 2792
spec 10719 10354 10720
spec 10715 10363 10721
subst 10391 10465 10396 10712 10722
subst 10391 10396 10359 10463 10723
+ 10355 9663
+ 10376 9670
= 10726 10713
= 9670 1
+ 10332 10341
* 9472 10729
+ 10378 10386
* 9355 10731
= 10732 1
+ 10335 10339
+ 10729 10734
+ 10380 10383
+ 10731 10736
= 10737 1
+ 10341 10734
+ 10332 10739
+ 10386 10736
+ 10378 10741
= 10742 10407
= 10741 1
+ 10341 10339
+ 10335 10745
+ 10386 10383
+ 10380 10747
= 10748 10414
+ 1 10386
= 10423 10750
spec 15 10341 2792
spec 10751 10339 10752
refl 10746
law 10754
subst 10749 10745 10361 10753 10755
+ 10386 10414
+ 10380 10423
= 10757 10758
* 379 705
* 112 10760
* 17 10761
+ 10762 8
+ 10762 1
+ 5 10764
= 10763 10765
all 10766
spec 34 10341 2792
spec 10767 10335 10768
spec 10759 10339 10769
subst 10744 10746 10362 10756 10770
refl 10740
law 10772
subst 10743 10739 10362 10771 10773
+ 10731 1
+ 10378 10423
= 10775 10776
* 17 10333
+ 10778 5
+ 10779 1
+ 10778 8
= 10780 10781
all 10782
spec 23 10332 2792
spec 10783 10341 10784
spec 10777 10734 10785
subst 10738 10740 10363 10774 10786
* 51 10729
* 379 10729
+ 10788 10789
* 51 10731
* 527 10731
+ 10791 10792
= 10793 1
+ 10729 10789
+ 10731 10792
= 10796 10775
= 10792 1
* 379 10332
* 379 10341
+ 10799 10800
* 527 10378
* 527 10386
+ 10802 10803
= 10804 1
+ 10335 10800
+ 10380 10803
= 10807 10414
= 10803 1
* 379 10340
* 1 10810
* 527 10385
* 5 10812
= 10813 59
= 10812 1
* 379 9721
* 5 10816
* 527 10384
* 17 10818
= 10819 70
= 10818 1
* 10333 527
* 10350 1
* 127 7137
= 10823 10824
* 7184 1
* 379 59
= 10826 10827
all 10828
spec 86 112 2792
spec 10829 379 10830
spec 10825 527 10831
* 379 112
* 10833 527
* 527 127
* 10835 534
= 10836 8181
spec 7165 112 7166
refl 10834
law 10839
subst 10837 10833 10333 10838 10840
= 1 10836
* 10835 1
* 127 1
* 527 10844
= 10843 10845
spec 7202 112 7203
spec 10846 527 10847
subst 10842 10834 10816 10848 10840
subst 10821 10834 10822 10841 10849
subst 10821 10822 10337 10832 10850
refl 10817
law 10852
subst 10820 10816 10337 10851 10853
* 7171 9721
spec 7176 9721 7182
* 7184 9721
* 7186 10384
* 1 10384
= 10858 10859
refl 10857
law 10861
subst 10860 7184 7171 7190 10862
= 1 10858
spec 7197 9721 7204
subst 10864 10857 10810 10865 10862
subst 10815 10857 10855 10863 10866
subst 10815 10855 10817 10856 10867
subst 10815 10817 10338 10854 10868
refl 10811
law 10870
subst 10814 10810 10338 10869 10871
* 1 379
* 10873 10340
* 8201 1
* 5 7137
= 10875 10876
spec 86 1 2792
spec 85 379 10878
spec 10877 10340 10879
* 379 1
* 10881 10340
* 8209 10385
* 1 10385
= 10883 10884
spec 7165 1 7166
refl 10882
law 10887
subst 10885 10881 10873 10886 10888
= 1 10883
* 8209 1
* 527 59
= 10891 10892
spec 7202 1 7203
spec 10893 10340 10894
subst 10890 10882 10800 10895 10888
subst 10809 10882 10874 10889 10896
subst 10809 10874 10811 10880 10897
subst 10809 10811 10339 10872 10898
refl 10806
law 10900
subst 10808 10800 10339 10899 10901
+ 1 10803
= 10804 10903
= 10802 1
* 379 10331
* 1 10906
* 527 10377
* 5 10908
= 10909 59
= 10908 1
* 5 10833
* 17 10835
= 10913 70
refl 10912
law 10915
subst 10914 10833 10333 10838 10916
* 7171 112
spec 7176 112 7182
* 7184 112
* 7186 127
* 1 127
= 10921 10922
refl 10920
law 10924
subst 10923 7184 7171 7190 10925
= 1 10921
spec 7197 112 7204
subst 10927 10920 10906 10928 10925
subst 10911 10920 10918 10926 10929
subst 10911 10918 10912 10919 10930
subst 10911 10912 10334 10917 10931
refl 10907
law 10933
subst 10910 10906 10334 10932 10934
* 10873 10331
spec 10877 10331 10879
* 10881 10331
* 8209 10377
* 1 10377
= 10939 10940
refl 10938
law 10942
subst 10941 10881 10873 10886 10943
= 1 10939
spec 10893 10331 10894
subst 10945 10938 10799 10946 10943
subst 10905 10938 10936 10944 10947
subst 10905 10936 10907 10937 10948
subst 10905 10907 10335 10935 10949
refl 10801
law 10951
subst 10904 10799 10335 10950 10952
subst 10805 10806 10734 10902 10953
* 527 10407
+ 10802 7137
= 10955 10956
* 534 8
+ 7198 7136
= 10958 10959
all 10960
spec 74 379 2792
spec 10961 10332 10962
spec 10957 10341 10963
subst 10798 10801 10734 10954 10964
refl 10795
law 10966
subst 10797 10789 10734 10965 10967
+ 1 10792
= 10793 10969
= 10791 1
* 51 10332
* 51 10341
+ 10972 10973
* 51 10378
* 51 10386
+ 10975 10976
= 10977 1
+ 10332 10973
+ 10378 10976
= 10980 10407
spec 56 10341 2792
refl 10979
law 10983
subst 10981 10973 10341 10982 10984
+ 1 10976
= 10977 10986
spec 56 10332 2792
refl 10974
law 10989
subst 10987 10972 10332 10988 10990
subst 10978 10979 10729 10985 10991
* 51 10407
+ 10975 55
= 10993 10994
* 51 8
+ 734 55
= 10996 10997
all 10998
spec 74 51 2792
spec 10999 10332 11000
spec 10995 10341 11001
subst 10971 10974 10729 10992 11002
refl 10790
law 11004
subst 10970 10788 10729 11003 11005
subst 10794 10795 10735 10968 11006
spec 9865 10729 9866
subst 10733 10790 10735 11007 11008
subst 10733 10735 10363 10787 11009
* 9472 9662
* 9355 9669
= 11012 9863
= 9669 1
* 1 8201
+ 64 11015
* 11016 112
* 5 8203
+ 7154 11018
* 11019 127
= 11020 1
* 64 112
* 11015 112
+ 11022 11023
* 7154 127
* 11018 127
+ 11025 11026
= 11027 1
+ 10332 11023
+ 10378 11026
= 11030 10407
= 11026 1
* 8201 112
* 1 11033
* 8203 127
* 5 11035
= 11036 59
= 11035 1
* 5 7161
* 534 127
* 17 11040
= 11041 70
spec 8195 112 8196
refl 11039
law 11044
subst 11042 7161 9721 11043 11045
spec 8206 112 8207
subst 11038 11039 10340 11046 11047
refl 11034
law 11049
subst 11037 11033 10340 11048 11050
* 11018 1
* 5 8204
= 11052 11053
spec 85 8201 10878
spec 11054 112 11055
subst 11032 11034 10341 11051 11056
refl 11029
law 11058
subst 11031 11023 10341 11057 11059
+ 1 11026
= 11027 11061
* 7154 1
* 5 70
= 11063 11064
spec 85 5 10878
spec 11065 112 11066
refl 11024
law 11068
subst 11062 11022 10332 11067 11069
subst 11028 11029 10729 11060 11070
* 11019 1
+ 11063 11052
= 11072 11073
+ 7156 5
* 11075 1
+ 7220 59
= 11076 11077
all 11078
spec 80 64 2792
spec 11079 11015 11080
spec 11074 112 11081
subst 11021 11024 10729 11071 11082
= 9669 10922
= 9668 1
+ 5 8201
* 11086 1
+ 17 8203
* 11088 5
= 11089 1
+ 59 10875
* 8203 5
+ 69 11092
= 11093 1
+ 64 10875
+ 7154 11092
+ 7154 1
= 11096 11097
= 11092 1
* 5 7164
* 5 534
* 17 11101
= 11102 1
* 64 527
spec 11065 527 11066
* 69 534
= 11106 8181
* 1 17
= 70 11108
spec 66 5 2792
spec 11109 1 11110
refl 1067
law 11112
subst 11107 59 64 11111 11113
= 1 11106
spec 7180 1 7181
spec 84 527 11116
subst 11115 1067 11100 11117 11113
subst 11103 1067 11104 11114 11118
subst 11103 11104 11015 11105 11119
* 17 7198
= 11121 70
spec 8195 1 8196
refl 10876
law 11124
subst 11122 7137 7164 11123 11125
spec 8206 1 8207
subst 11099 10876 11100 11126 11127
subst 11099 11100 11015 11120 11128
refl 11095
law 11130
subst 11098 10875 11015 11129 11131
+ 1 11092
= 11093 11133
refl 11091
law 11135
subst 11134 59 64 11111 11136
subst 11094 11095 11016 11132 11137
* 11088 1
+ 70 8204
= 11139 11140
* 135 1
+ 253 59
= 11142 11143
all 11144
spec 80 5 2792
spec 11145 8201 11146
spec 11141 1 11147
subst 11090 11091 11016 11138 11148
= 9668 64
= 8517 1
* 9355 5
* 9426 17
= 11153 1
+ 734 8209
+ 890 8211
= 11156 1
+ 5 8209
+ 17 8211
= 11159 25
refl 11158
law 11161
subst 11160 8209 8201 8214 11162
+ 1 8211
= 11156 11164
spec 56 5 2792
refl 11155
law 11167
subst 11165 734 5 11166 11168
subst 11157 11158 11086 11163 11169
spec 9899 5 9900
subst 11154 11155 11086 11170 11171
= 8517 11108
refl 1040
law 11174
subst 11173 844 9355 9463 11175
subst 11151 11152 11086 11172 11176
refl 9661
law 11178
subst 11150 1040 11086 11177 11179
subst 11085 11087 11016 11149 11180
subst 11084 9661 11016 11181 10326
subst 11014 11017 10729 11083 11182
refl 11011
law 11184
subst 11013 9662 10729 11183 11185
* 1 9669
= 9670 11187
refl 9663
law 11189
subst 11188 578 9472 9521 11190
subst 10728 11011 10730 11186 11191
subst 10728 10730 10363 11010 11192
refl 10725
law 11194
subst 10727 9663 10363 11193 11195
+ 1 9670
= 9671 11197
= 9667 1
+ 10343 10346
* 9355 11200
+ 7150 10366
* 9426 11202
= 11203 1
+ 11200 10353
+ 11202 1
+ 7150 10499
= 11206 11207
spec 10719 10346 10720
spec 11208 10353 11209
* 51 11200
* 527 11200
+ 11211 11212
* 51 11202
* 534 11202
+ 11214 11215
= 11216 1
+ 11200 11212
+ 11202 11215
= 11219 11206
= 11215 1
+ 10352 10349
spec 10641 10349 10642
* 527 10343
* 527 10346
+ 11224 11225
* 534 7150
* 534 10366
+ 11227 11228
= 11229 1
+ 10352 11225
+ 10373 11228
= 11232 10639
= 11228 1
* 527 10345
* 1 11235
* 534 10365
* 5 11237
= 11238 59
= 11237 1
* 527 10344
* 5 11241
* 534 10336
* 17 11243
= 11244 70
= 11243 1
* 527 379
* 127 11247
* 534 527
* 379 11249
= 11250 10881
spec 8195 379 8196
refl 11248
law 11253
subst 11251 11247 10336 11252 11254
* 10350 379
* 10371 1
* 379 7136
= 11257 11258
all 10893
spec 86 127 2792
spec 11260 527 11261
spec 11259 379 11262
* 10835 379
* 534 379
* 11265 527
= 11266 7164
spec 8195 127 8196
refl 11264
law 11269
subst 11267 10835 10350 11268 11270
= 1 11266
* 11265 1
* 534 10881
= 11273 11274
spec 8226 127 8227
spec 11275 379 11276
subst 11272 11264 11241 11277 11270
subst 11246 11264 11256 11271 11278
subst 11246 11256 11248 11263 11279
subst 11246 11248 10347 11255 11280
refl 11242
law 11282
subst 11245 11241 10347 11281 11283
* 8201 10344
spec 8206 10344 8207
* 8209 10344
* 8211 10336
* 1 10336
= 11288 11289
refl 11287
law 11291
subst 11290 8209 8201 8214 11292
= 1 11288
spec 8221 10344 8228
subst 11294 11287 11235 11295 11292
subst 11240 11287 11285 11293 11296
subst 11240 11285 11242 11286 11297
subst 11240 11242 10348 11284 11298
refl 11236
law 11300
subst 11239 11235 10348 11299 11301
* 7164 10345
* 11101 1
* 5 7136
= 11304 11305
spec 85 527 10878
spec 11306 10345 11307
* 7137 10345
* 7198 10365
* 1 10365
= 11310 11311
refl 11309
law 11313
subst 11312 7137 7164 11123 11314
= 1 11310
spec 8226 1 8227
spec 7201 10345 11317
subst 11316 11309 11225 11318 11314
subst 11234 11309 11303 11315 11319
subst 11234 11303 11236 11308 11320
subst 11234 11236 10349 11302 11321
refl 11231
law 11323
subst 11233 11225 10349 11322 11324
+ 1 11228
= 11229 11326
= 11227 1
* 527 10342
* 1 11329
* 534 7149
* 5 11331
= 11332 59
= 11331 1
* 5 10835
* 17 11265
= 11336 70
refl 11335
law 11338
subst 11337 10835 10350 11268 11339
* 8201 127
spec 8206 127 8207
* 8209 127
* 8211 379
= 11344 10873
refl 11343
law 11346
subst 11345 8209 8201 8214 11347
= 1 11344
spec 8221 127 8228
subst 11349 11343 11329 11350 11347
subst 11334 11343 11341 11348 11351
subst 11334 11341 11335 11342 11352
subst 11334 11335 10351 11340 11353
refl 11330
law 11355
subst 11333 11329 10351 11354 11356
* 7164 10342
spec 11306 10342 11307
* 7137 10342
* 7198 7149
* 1 7149
= 11361 11362
refl 11360
law 11364
subst 11363 7137 7164 11123 11365
= 1 11361
spec 7201 10342 11317
subst 11367 11360 11224 11368 11365
subst 11328 11360 11358 11366 11369
subst 11328 11358 11330 11359 11370
subst 11328 11330 10352 11357 11371
refl 11226
law 11373
subst 11327 11224 10352 11372 11374
subst 11230 11231 11222 11325 11375
* 534 10425
+ 11227 7136
= 11377 11378
* 705 8
* 705 1
+ 8222 11381
= 11380 11382
all 11383
spec 74 527 2792
spec 11384 10343 11385
spec 11379 10346 11386
subst 11221 11226 11222 11376 11387
subst 11221 11222 10353 11223 11388
refl 11218
law 11390
subst 11220 11212 10353 11389 11391
+ 1 11215
= 11216 11393
= 11214 1
* 51 10343
* 51 10346
+ 11396 11397
* 51 7150
* 51 10366
+ 11399 11400
= 11401 1
+ 10343 11397
+ 7150 11400
= 11404 10425
spec 56 10346 2792
refl 11403
law 11407
subst 11405 11397 10346 11406 11408
+ 1 11400
= 11401 11410
spec 56 10343 2792
refl 11398
law 11413
subst 11411 11396 10343 11412 11414
subst 11402 11403 11200 11409 11415
* 51 10425
+ 11399 55
= 11417 11418
spec 10999 10343 11000
spec 11419 10346 11420
subst 11395 11398 11200 11416 11421
refl 11213
law 11423
subst 11394 11211 11200 11422 11424
subst 11217 11218 11205 11392 11425
spec 9899 11200 9900
subst 11204 11213 11205 11426 11427
subst 11204 11205 10355 11210 11428
* 9355 9659
* 9426 9666
= 11431 9897
= 9666 1
* 1 7171
+ 64 11434
* 11435 127
+ 7154 8177
* 11437 379
= 11438 1
* 64 127
* 11434 127
+ 11440 11441
* 8177 379
+ 7219 11443
= 11444 1
+ 10343 11441
+ 7150 11443
= 11447 10425
= 11443 1
* 7171 127
* 1 11450
* 7173 379
* 5 11452
= 11453 59
= 11452 1
* 379 127
* 5 11456
* 17 11247
= 11458 70
spec 7165 127 7166
refl 11457
law 11461
subst 11459 11456 10344 11460 11462
spec 7176 127 7182
subst 11455 11457 10345 11463 11464
refl 11451
law 11466
subst 11454 11450 10345 11465 11467
* 8177 1
* 5 7174
= 11469 11470
spec 85 7171 10878
spec 11471 127 11472
subst 11449 11451 10346 11468 11473
refl 11446
law 11475
subst 11448 11441 10346 11474 11476
+ 1 11443
= 11444 11478
spec 11065 127 11066
refl 11442
law 11481
subst 11479 11440 10343 11480 11482
subst 11445 11446 11200 11477 11483
* 11437 1
+ 11063 11469
= 11485 11486
spec 11079 11434 11080
spec 11487 127 11488
subst 11439 11442 11200 11484 11489
= 9666 10873
= 9665 1
+ 1 10873
* 5 11493
* 17 11086
= 11495 1
* 5 10873
+ 59 11497
* 17 8201
+ 69 11499
= 11500 1
+ 64 11497
+ 7154 11499
= 11503 11097
= 11499 1
* 64 379
spec 11065 379 11066
= 7141 7164
refl 1975
law 11509
subst 11508 59 64 11111 11510
= 1 7141
spec 84 379 11116
subst 11512 1975 11497 11513 11510
subst 11505 1975 11506 11511 11514
subst 11505 11506 11434 11507 11515
refl 11502
law 11517
subst 11504 11497 11434 11516 11518
+ 1 11499
= 11500 11520
refl 11498
law 11522
subst 11521 59 64 11111 11523
subst 11501 11502 11435 11519 11524
* 112 8
+ 148 253
= 11526 11527
all 11528
spec 74 5 2792
spec 11529 1 11530
spec 72 10873 11531
subst 11496 11498 11435 11525 11532
= 9665 70
= 1040 1
* 9472 1
= 11152 1
+ 55 10881
= 11155 1
+ 1 10881
= 11158 8
refl 11540
law 11542
subst 11541 10881 10873 10886 11543
+ 1 8209
= 11155 11545
spec 56 1 2792
refl 11538
law 11548
subst 11546 55 1 11547 11549
subst 11539 11540 11493 11544 11550
spec 9865 1 9866
subst 11537 11538 11493 11551 11552
= 1040 64
refl 8514
law 11555
subst 11554 578 9472 9521 11556
subst 11535 11536 11493 11553 11557
refl 9658
law 11559
subst 11534 8514 11493 11558 11560
subst 11492 11494 11435 11533 11561
subst 11491 9658 11435 11562 10073
subst 11433 11436 11200 11490 11563
refl 11430
law 11565
subst 11432 9659 11200 11564 11566
* 1 9666
= 9667 11568
refl 9660
law 11570
subst 11569 844 9355 9463 11571
subst 11199 11430 11201 11567 11572
subst 11199 11201 10355 11429 11573
refl 9664
law 11575
subst 11198 9660 10355 11574 11576
subst 9672 10725 10364 11196 11577
subst 9672 10364 10359 10724 11578
subst 10360 9664 10359 11579 11576
* 5 10336
* 1 11581
+ 11582 11015
+ 11434 11583
+ 64 11584
+ 112 127
* 11585 11586
* 17 10367
* 5 11588
+ 11589 11018
+ 8177 11590
+ 7154 11591
+ 127 379
* 11592 11593
= 11594 1
+ 10332 10343
+ 11596 10394
+ 10378 7150
+ 11598 10399
= 11599 1
+ 11598 1
= 11601 10459
spec 10783 10343 10784
spec 11602 10394 11603
subst 11600 10404 10359 10457 11604
* 64 11586
* 11584 11586
+ 11606 11607
* 7154 11593
* 11591 11593
+ 11609 11610
= 11611 1
+ 11596 11607
+ 11598 11610
= 11614 11601
= 11610 1
+ 10335 10346
+ 11617 10471
+ 10380 10366
+ 11619 10476
= 11620 1
+ 11619 1
= 11622 10525
* 112 10371
* 17 11624
+ 11625 5
+ 11626 1
+ 11625 8
= 11627 11628
all 11629
spec 23 10335 2792
spec 11630 10346 11631
spec 11623 10471 11632
subst 11621 10488 10394 10523 11633
* 11434 11586
* 11583 11586
+ 11635 11636
* 8177 11593
* 11590 11593
+ 11638 11639
= 11640 1
+ 11617 11636
+ 11619 11639
= 11643 11622
= 11639 1
+ 10339 10349
+ 11646 10545
+ 10383 10370
+ 11648 10550
= 11649 1
+ 11648 1
= 11651 10593
* 379 10577
* 112 11653
* 17 11654
+ 11655 5
+ 11656 1
+ 11655 8
= 11657 11658
all 11659
spec 23 10339 2792
spec 11660 10349 11661
spec 11652 10545 11662
subst 11650 10569 10471 10591 11663
* 11582 11586
* 11015 11586
+ 11665 11666
* 11589 11593
* 11018 11593
+ 11668 11669
= 11670 1
+ 11646 11666
+ 11648 11669
= 11673 11651
= 11669 1
* 11015 127
+ 11023 11676
* 11018 379
+ 11026 11678
= 11679 1
+ 10341 11676
+ 10386 11678
= 11682 10423
= 11678 1
* 1 11341
* 8203 379
* 5 11686
= 11687 59
= 11686 1
subst 11689 11335 10351 11340 11342
refl 11685
law 11691
subst 11688 11341 10351 11690 11692
spec 11054 127 11055
subst 11684 11685 10352 11693 11694
refl 11681
law 11696
subst 11683 11676 10352 11695 11697
+ 1 11678
= 11679 11699
refl 11677
law 11701
subst 11700 11023 10341 11057 11702
subst 11680 11681 10545 11698 11703
* 11018 128
+ 11026 11052
= 11705 11706
* 112 705
* 17 11708
* 11709 8
* 11709 5
* 11709 1
+ 11711 11712
= 11710 11713
all 11714
spec 74 11015 2792
spec 11715 112 11716
spec 11707 127 11717
subst 11675 11677 10545 11704 11718
refl 11672
law 11720
subst 11674 11666 10545 11719 11721
+ 1 11669
= 11670 11723
= 11668 1
* 11582 112
* 11582 127
+ 11726 11727
* 11589 127
* 11589 379
+ 11729 11730
= 11731 1
+ 10339 11727
+ 10383 11730
= 11734 10421
= 11730 1
* 11581 127
* 1 11737
* 11588 379
* 5 11739
= 11740 59
= 11739 1
* 10336 127
* 5 11743
* 10367 379
* 17 11745
= 11746 70
= 11745 1
* 379 10350
* 527 10371
= 11750 1
* 10344 527
* 10336 1
* 379 7137
= 11753 11754
spec 11260 379 11261
spec 11755 527 11756
* 11456 527
* 11247 534
= 11759 8181
refl 11758
law 11761
subst 11760 11456 10344 11460 11762
= 1 11759
* 11247 1
* 527 10881
= 11765 11766
spec 7202 127 7203
spec 11767 527 11768
subst 11764 11758 11749 11769 11762
subst 11751 11758 11752 11763 11770
subst 11751 11752 10347 11757 11771
* 379 10835
* 527 11265
= 11774 7137
refl 11773
law 11776
subst 11775 10835 10350 11268 11777
* 10367 1
* 527 7136
= 11779 11780
spec 7202 527 7203
spec 11781 127 11782
subst 11748 11773 11749 11778 11783
subst 11748 11749 10347 11772 11784
refl 11744
law 11786
subst 11747 11743 10347 11785 11787
* 11588 1
* 17 11779
= 11789 11790
spec 7180 10336 7181
spec 11791 127 11792
subst 11742 11744 10348 11788 11793
refl 11738
law 11795
subst 11741 11737 10348 11794 11796
* 11589 1
* 5 11789
= 11798 11799
spec 85 11581 10878
spec 11800 127 11801
subst 11736 11738 10349 11797 11802
refl 11733
law 11804
subst 11735 11727 10349 11803 11805
+ 1 11730
= 11731 11807
= 11729 1
* 11581 112
* 1 11810
* 11588 127
* 5 11812
= 11813 59
= 11812 1
* 10336 112
* 5 11816
* 10367 127
* 17 11818
= 11819 70
= 11818 1
* 379 7161
* 527 11040
= 11823 7137
refl 11822
law 11825
subst 11824 7161 9721 11043 11826
spec 11781 112 11782
subst 11821 11822 10816 11827 11828
subst 11821 10816 10337 10851 11829
refl 11817
law 11831
subst 11820 11816 10337 11830 11832
spec 11791 112 11792
subst 11815 11817 10338 11833 11834
refl 11811
law 11836
subst 11814 11810 10338 11835 11837
spec 11800 112 11801
subst 11809 11811 10339 11838 11839
refl 11728
law 11841
subst 11808 11726 10339 11840 11842
subst 11732 11733 11646 11806 11843
* 11589 128
+ 11729 11798
= 11845 11846
* 112 10577
* 17 11848
* 11849 8
* 11849 5
* 11849 1
+ 11851 11852
= 11850 11853
all 11854
spec 74 11582 2792
spec 11855 112 11856
spec 11847 127 11857
subst 11725 11728 11646 11844 11858
refl 11667
law 11860
subst 11724 11665 11646 11859 11861
subst 11671 11672 11647 11722 11862
* 11590 1
+ 11798 11052
= 11864 11865
+ 11849 5
* 11867 1
+ 11852 59
= 11868 11869
all 11870
spec 80 11582 2792
spec 11871 11015 11872
spec 11866 11586 11873
subst 11645 11667 11647 11863 11874
subst 11645 11647 10471 11664 11875
refl 11642
law 11877
subst 11644 11636 10471 11876 11878
+ 1 11639
= 11640 11880
= 11638 1
* 11434 112
+ 11883 11441
* 8177 127
+ 11885 11443
= 11886 1
+ 10335 11441
+ 10380 11443
= 11889 10414
refl 11888
law 11891
subst 11890 11441 10346 11474 11892
= 11886 11478
= 11885 1
* 1 10918
* 7173 127
* 5 11897
= 11898 59
= 11897 1
subst 11900 10912 10334 10917 10919
refl 11896
law 11902
subst 11899 10918 10334 11901 11903
spec 11471 112 11472
subst 11895 11896 10335 11904 11905
refl 11884
law 11907
subst 11894 11883 10335 11906 11908
subst 11887 11888 11617 11893 11909
* 8177 128
+ 11885 11469
= 11911 11912
* 17 9790
* 11914 8
* 11914 5
* 11914 1
+ 11916 11917
= 11915 11918
all 11919
spec 74 11434 2792
spec 11920 112 11921
spec 11913 127 11922
subst 11882 11884 11617 11910 11923
refl 11637
law 11925
subst 11881 11635 11617 11924 11926
subst 11641 11642 11618 11879 11927
* 11591 1
+ 11469 11864
= 11929 11930
+ 11914 5
* 11932 1
+ 11917 59
= 11933 11934
all 11935
spec 80 11434 2792
spec 11936 11583 11937
spec 11931 11586 11938
subst 11616 11637 11618 11928 11939
subst 11616 11618 10394 11634 11940
refl 11613
law 11942
subst 11615 11607 10394 11941 11943
+ 1 11610
= 11611 11945
= 11609 1
+ 11022 11440
+ 11025 7219
= 11949 1
+ 10332 11440
+ 10378 7219
= 11952 10407
refl 11951
law 11954
subst 11953 11440 10343 11480 11955
+ 1 7219
= 11949 11957
refl 11948
law 11959
subst 11958 11022 10332 11067 11960
subst 11950 11951 11596 11956 11961
* 7154 128
+ 11025 11063
= 11963 11964
* 7156 8
* 7156 5
+ 11967 7220
= 11966 11968
all 11969
spec 74 64 2792
spec 11970 112 11971
spec 11965 127 11972
subst 11947 11948 11596 11962 11973
refl 11608
law 11975
subst 11946 11606 11596 11974 11976
subst 11612 11613 11597 11944 11977
* 11592 1
+ 11063 11929
= 11979 11980
spec 11079 11584 11080
spec 11981 11586 11982
subst 11595 11608 11597 11978 11983
subst 11595 11597 10359 11605 11984
* 11585 945
* 11592 2121
= 11987 11979
+ 1 379
= 940 11989
spec 15 127 2792
spec 11990 112 11991
refl 11986
law 11993
subst 11988 945 11586 11992 11994
* 1 2121
= 9656 11996
= 9655 1
* 11086 11493
* 11088 11086
= 12000 1
+ 11435 11583
+ 11437 1
+ 8177 1
+ 7154 12004
= 12003 12005
+ 11075 1
+ 7156 8
= 12007 12008
all 12009
spec 23 64 2792
spec 12010 11434 12011
spec 12006 11583 12012
* 8201 11493
+ 11494 12014
* 8203 11086
+ 11495 12016
= 12017 1
+ 11435 12014
+ 11437 12016
= 12020 12003
= 12016 1
+ 11015 11582
+ 11018 1
+ 1 11018
= 12024 12025
spec 15 11015 2792
spec 12026 11582 12027
* 8201 10873
+ 10875 12029
* 8203 8201
+ 11092 12031
= 12032 1
+ 11015 12029
+ 11018 12031
= 12035 12024
= 12031 1
* 5 11289
* 5 10367
* 17 12039
= 12040 1
* 64 10336
spec 11065 10336 11066
* 59 10336
* 69 10367
* 1 10367
= 12045 12046
refl 12044
law 12048
subst 12047 59 64 11111 12049
= 1 12045
spec 84 10336 11116
subst 12051 12044 12038 12052 12049
subst 12041 12044 12042 12050 12053
subst 12041 12042 11582 12043 12054
* 527 10873
* 5 12056
* 534 8201
* 17 12058
= 12059 70
= 12058 1
* 1 11247
* 5 11249
= 12063 59
refl 12062
law 12065
subst 12064 11247 10336 11252 12066
* 7164 379
spec 11306 379 11307
* 7137 379
* 7198 527
= 12071 7164
refl 12070
law 12073
subst 12072 7137 7164 11123 12074
= 1 12071
spec 7201 379 11317
subst 12076 12070 12056 12077 12074
subst 12061 12070 12068 12075 12078
subst 12061 12068 12062 12069 12079
subst 12061 12062 11289 12067 12080
refl 12057
law 12082
subst 12060 12056 11289 12081 12083
spec 8206 10873 8207
subst 12037 12057 12038 12084 12085
subst 12037 12038 11582 12055 12086
refl 12034
law 12088
subst 12036 12029 11582 12087 12089
+ 1 12031
= 12032 12091
refl 12030
law 12093
subst 12092 10875 11015 11129 12094
subst 12033 12034 12023 12090 12095
* 8203 8
+ 11092 8204
= 12097 12098
* 11708 8
* 11708 5
* 11708 1
+ 12101 12102
= 12100 12103
all 12104
spec 74 8201 2792
spec 12105 1 12106
spec 12099 10873 12107
subst 12022 12030 12023 12096 12108
subst 12022 12023 11583 12028 12109
refl 12019
law 12111
subst 12021 12014 11583 12110 12112
+ 1 12016
= 12017 12114
refl 12015
law 12116
subst 12115 11494 11435 11533 12117
subst 12018 12019 12002 12113 12118
spec 11141 11493 11147
subst 12001 12015 12002 12119 12120
subst 12001 12002 11585 12013 12121
* 11086 8514
* 11088 1040
= 12124 11139
refl 12123
law 12126
subst 12125 8514 11493 11558 12127
* 1 1040
= 9655 12129
refl 8515
law 12131
subst 12130 1040 11086 11177 12132
subst 11998 12123 11999 12128 12133
subst 11998 11999 11585 12122 12134
refl 8516
law 12136
subst 11997 8515 11585 12135 12137
subst 9657 11986 11587 11995 12138
subst 9657 11587 10359 11985 12139
subst 9657 10359 9664 11580 12140
subst 9657 9664 8517 10330 12141
mp 8518 9654 12142
mp 8513 2792 12143
intro 12144
gen 12145
mp 7029 7030 12146
intro 12147
dne 12148
mp 8481 2792 12149
intro 12150
gen 12151
mp 7029 7030 12152
intro 12153
dne 12154
mp 8447 2792 12155
intro 12156
gen 12157
mp 7029 7030 12158
intro 12159
dne 12160
intro 12161
intro 12162
intro 12163
gen 12164
gen 12165
gen 12166
gen 12167
gen 12168
mp 2159 8422 12169
intro 12170
mp 1660 2792 2792
intro 12172
intro 12173
mp 1662 2792 12174
intro 12175
dne 12176
spec 1558 112 2792
mp 1488 12178 2792
intro 12179
mp 1560 12177 12180
= 7146 112
= 7147 127
* 127 112
* 12184 534
= 12185 379
* 11456 705
= 12187 527
* 11247 794
= 12189 1
= 1 534
= 948 1572
imp 12192 89
all 12193
imp 12194 89
+ 1577 794
= 17 12196
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
imp 12195 12201
imp 12202 89
imp 12203 89
imp 1569 12204
imp 12205 89
imp 12206 89
imp 748 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
= 1220 5378
imp 12216 89
all 12217
imp 12218 89
+ 5383 923
= 17 12220
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 12219 12225
imp 12226 89
imp 12227 89
imp 5376 12228
imp 12229 89
imp 12230 89
imp 748 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
= 680 5378
imp 12240 89
all 12241
imp 12242 89
+ 5383 112
= 17 12244
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 12243 12249
imp 12250 89
imp 12251 89
imp 5376 12252
imp 12253 89
imp 12254 89
imp 748 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
= 534 1
imp 12263 12264
imp 12239 12265
= 680 970
imp 12267 89
all 12268
imp 12269 89
+ 975 112
= 17 12271
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12270 12276
imp 12277 89
imp 12278 89
imp 965 12279
imp 12280 89
imp 12281 89
imp 748 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12290 104
imp 7360 12291
all 12292
spec 1889 923 2792
spec 12293 527 12294
spec 12266 17 12295
mp 12215 12296 2792
mp 1597 12297 2792
refl 527
law 12299
subst 12191 527 17 12298 12300
* 10873 794
= 12302 112
= 1 527
= 5359 1608
imp 12305 89
all 12306
imp 12307 89
+ 1613 705
= 17 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12308 12314
imp 12315 89
imp 12316 89
imp 1605 12317
imp 12318 89
imp 12319 89
imp 748 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
= 680 1572
imp 12329 89
all 12330
imp 12331 89
+ 1577 112
= 17 12333
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 12332 12338
imp 12339 89
imp 12340 89
imp 1569 12341
imp 12342 89
imp 12343 89
imp 748 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
= 527 1
imp 12352 12353
imp 12215 12354
imp 12263 104
imp 7293 12356
all 12357
spec 1889 794 2792
spec 12358 379 12359
spec 12355 5 12360
mp 12328 12361 2792
mp 1633 12362 2792
refl 379
law 12364
subst 12304 379 5 12363 12365
* 70 794
= 12367 112
= 1 379
= 1549 1949
imp 12370 89
all 12371
imp 12372 89
+ 1954 534
= 17 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12373 12379
imp 12380 89
imp 12381 89
imp 1947 12382
imp 12383 89
imp 12384 89
imp 748 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
= 5359 1007
imp 12394 89
all 12395
imp 12396 89
+ 1012 705
= 17 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12397 12403
imp 12404 89
imp 12405 89
imp 1003 12406
imp 12407 89
imp 12408 89
imp 748 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
= 379 1
imp 9558 12418
imp 12417 12419
= 680 1608
imp 12421 89
all 12422
imp 12423 89
+ 1613 112
= 17 12425
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 12424 12430
imp 12431 89
imp 12432 89
imp 1605 12433
imp 12434 89
imp 12435 89
imp 748 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12444 104
imp 1633 12445
all 12446
spec 1889 534 2792
spec 12447 127 12448
spec 12420 1 12449
mp 12393 12450 2792
imp 526 772
all 12452
all 12453
* 298 5
s 12455
= 577 12456
imp 12457 89
all 12458
imp 12459 89
* 1 12456
+ 12461 127
= 17 12462
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
imp 12460 12467
imp 12468 89
imp 12469 89
imp 12454 12470
imp 12471 89
imp 12472 89
imp 748 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
+ 794 534
= 1561 12482
+ 1 127
+ 1 705
= 12484 12485
= 127 705
imp 12486 12487
= 11989 13
= 379 5
imp 12489 12490
all 12491
spec 46 112 2792
spec 12492 534 12493
spec 12488 794 12494
+ 923 127
= 12496 1
+ 923 705
= 1 12498
refl 12482
law 12500
subst 12499 12482 923 2792 12501
subst 12497 923 12482 12502 2792
mp 12483 12495 12503
subst 12481 112 534 12504 2792
mp 7077 12451 12505
refl 127
law 12507
subst 12369 127 1 12506 12508
subst 12368 1 127 12509 2792
subst 12303 5 379 12366 12510
subst 12190 17 527 12301 12511
intro 12512
mp 1635 2792 2792
intro 12514
intro 12515
mp 1637 2792 12516
intro 12517
dne 12518
mp 1635 12513 12519
intro 12520
mp 1066 2792 2792
intro 12522
intro 12523
mp 1637 2792 12524
intro 12525
dne 12526
mp 1066 12521 12527
intro 12528
mp 1638 2792 2792
intro 12530
intro 12531
mp 1640 2792 12532
intro 12533
dne 12534
mp 1638 12529 12535
intro 12536
mp 1633 2792 2792
intro 12538
intro 12539
mp 1640 2792 12540
intro 12541
dne 12542
mp 1633 12537 12543
intro 12544
mp 1641 2792 2792
intro 12546
intro 12547
mp 1643 2792 12548
intro 12549
dne 12550
mp 1641 12545 12551
intro 12552
mp 1597 2792 2792
intro 12554
intro 12555
mp 1643 2792 12556
intro 12557
dne 12558
mp 1597 12553 12559
intro 12560
mp 1644 2792 2792
intro 12562
intro 12563
mp 1646 2792 12564
intro 12565
dne 12566
mp 1644 12561 12567
intro 12568
mp 1562 2792 2792
intro 12570
intro 12571
mp 1646 2792 12572
intro 12573
dne 12574
mp 1562 12569 12575
intro 12576
mp 1647 12577 2792
mp 12188 2792 12578
intro 12579
gen 12580
mp 1649 2792 12581
intro 12582
dne 12583
mp 12186 2792 12584
intro 12585
gen 12586
mp 1652 2792 12587
intro 12588
dne 12589
mp 12183 2792 12590
intro 12591
gen 12592
mp 1655 2792 12593
intro 12594
dne 12595
mp 12182 2792 12596
intro 12597
gen 12598
mp 1658 12181 12599
intro 12600
dne 12601
intro 12602
intro 12603
intro 12604
intro 12605
intro 12606
gen 12607
gen 12608
gen 12609
gen 12610
gen 12611
gen 12612
gen 12613
mp 1902 12171 12614
intro 12615
= 577 8331
imp 12617 89
all 12618
imp 12619 89
+ 8336 127
= 17 12621
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
imp 12620 12626
imp 12627 89
imp 12628 89
imp 8329 12629
imp 12630 89
imp 12631 89
imp 748 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 8356 104
imp 12640 12641
all 12642
all 12643
imp 1889 12644
all 12645
imp 1790 104
imp 1731 12647
all 12648
all 12649
ind 1889
spec 1791 5 2792
mp 1731 12652 2792
subst 4097 51 1 8317 12653
intro 12654
intro 12655
gen 12656
gen 12657
mp 12650 12651 12658
= 17 303
imp 12660 89
imp 1066 12661
imp 12662 89
imp 12663 89
all 12664
= 169 1391
imp 12666 89
all 12667
imp 12668 89
imp 12669 772
all 12670
all 12671
* 4937 5
s 12673
= 680 12674
imp 12675 89
all 12676
imp 12677 89
* 1 12674
+ 12679 112
= 17 12680
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 12678 12685
imp 12686 89
imp 12687 89
imp 12672 12688
imp 12689 89
imp 12690 89
imp 748 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
= 5 586
imp 12700 89
imp 7106 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12699 12706
spec 1860 17 2792
spec 12707 5 12708
mp 12640 12709 2792
= 17 586
imp 12711 89
imp 7106 12712
imp 12713 89
imp 12714 89
all 12715
= 577 12674
imp 12717 89
all 12718
imp 12719 89
+ 12679 127
= 17 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 12720 12726
imp 12727 89
imp 12728 89
imp 12672 12729
imp 12730 89
imp 12731 89
imp 748 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
= 169 947
imp 12741 89
all 12742
imp 12743 89
imp 12744 772
all 12745
all 12746
* 5285 5
s 12748
= 680 12749
imp 12750 89
all 12751
imp 12752 89
* 1 12749
+ 12754 112
= 17 12755
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
imp 12753 12760
imp 12761 89
imp 12762 89
imp 12747 12763
imp 12764 89
imp 12765 89
imp 748 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
= 5 8514
imp 12775 89
imp 7027 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12774 12781
spec 1860 112 2792
spec 12782 5 12783
mp 12740 12784 2792
= 9674 1
mp 12711 2792 2792
intro 12787
intro 12788
mp 12713 2792 12789
intro 12790
dne 12791
subst 5698 17 586 12792 5700
= 9674 8514
imp 7027 4097
imp 1418 12795
imp 7576 104
imp 2255 12797
all 12798
spec 12799 5 2792
spec 12796 1 12800
= 112 583
imp 12802 89
imp 1453 12803
mp 1453 2792 2792
intro 12805
intro 12806
mp 12804 2792 12807
intro 12808
dne 12809
mp 1453 12801 12810
mp 7106 2792 2792
intro 12812
intro 12813
mp 12713 2792 12814
intro 12815
dne 12816
mp 7106 12811 12817
refl 583
law 12819
subst 12794 5 1 12818 12820
subst 12786 586 17 12793 12821
mp 12802 2792 2792
intro 12823
intro 12824
mp 12804 2792 12825
intro 12826
dne 12827
subst 7145 583 17 12822 12828
mp 5671 2792 12829
intro 12830
gen 12831
mp 12716 12785 12832
intro 12833
dne 12834
mp 37 2792 12835
intro 12836
gen 12837
mp 12665 12710 12838
intro 12839
dne 12840
intro 12841
intro 12842
gen 12843
gen 12844
intro 12845
gen 12846
mp 12646 12659 12847
mp 1890 12616 12848
intro 12849
imp 12665 89
= 112 586
imp 12852 89
imp 7106 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
s 9674
= 7 12859
imp 12860 89
all 12861
imp 12862 89
* 1 12859
+ 12864 5
= 112 12865
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 12863 12870
imp 12871 89
imp 12872 89
all 12873
= 379 333
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
imp 322 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
all 12884
spec 350 5 2792
spec 12885 1 12886
spec 348 112 12887
= 127 8514
imp 12889 89
imp 7027 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
spec 12893 1 2792
= 127 741
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 739 12901
imp 12902 89
= 527 333
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
imp 322 12908
imp 12909 89
= 527 764
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 762 12915
imp 12916 89
imp 12910 12917
imp 1036 12918
all 12919
all 12920
= 169 1041
imp 12922 89
all 12923
imp 12924 89
+ 1046 17
= 127 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12925 12931
imp 12932 89
imp 12933 89
imp 12921 12934
imp 12935 89
imp 12936 89
imp 12903 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
spec 7104 17 2792
* 756 127
s 12944
= 755 12945
imp 12946 89
all 12947
imp 12948 89
* 1 12945
+ 12950 753
= 379 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 12949 12956
imp 12957 89
imp 818 12958
imp 1820 12959
all 12960
all 12961
imp 12962 12873
imp 12963 89
imp 12964 89
imp 904 12965
imp 12966 89
spec 12940 5 2792
mp 904 2792 2792
= 7 399
imp 12970 89
all 12971
imp 12972 89
* 1 399
+ 12974 5
= 527 12975
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
imp 12973 12980
imp 12981 89
+ 12456 1
* 4558 379
s 12984
= 12983 12985
imp 12986 89
all 12987
imp 12988 89
* 1 12985
+ 12990 12455
= 527 12991
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 12989 12996
imp 12997 89
imp 12982 12998
imp 5466 12999
* 756 527
s 13001
= 755 13002
imp 13003 89
all 13004
imp 13005 89
* 1 13002
+ 13007 753
= 534 13008
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
imp 13006 13013
imp 13014 89
imp 543 13015
imp 12744 13016
all 13017
spec 13018 5 2792
spec 13000 1 13019
= 6016 1426
imp 13021 89
all 13022
imp 13023 89
= 7263 5
imp 13025 89
all 13026
imp 13027 89
= 680 5
imp 13029 89
all 13030
imp 13031 89
imp 13028 13032
imp 5433 13033
imp 108 5679
imp 4745 13035
all 13036
spec 125 6 2792
spec 13037 527 13038
spec 13034 844 13039
mp 1820 13040 2792
spec 102 527 2792
mp 13024 13041 13042
mp 8326 13020 13043
mp 818 13044 2792
intro 13045
intro 13046
gen 13047
gen 13048
mp 12962 2792 13049
mp 12872 13050 2792
intro 13051
mp 12964 12969 13052
intro 13053
mp 12967 12968 13054
intro 13055
mp 12942 12943 13056
intro 13057
mp 7106 2792 13058
+ 1825 1
* 1131 17
s 13061
= 13060 13062
imp 13063 89
all 13064
imp 13065 89
* 1 13062
+ 13067 1824
= 112 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 13066 13073
imp 13074 89
= 577 13062
imp 13076 89
all 13077
imp 13078 89
+ 13067 127
= 112 13080
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 13079 13085
imp 13086 89
* 4937 112
s 13088
= 966 13089
imp 13090 89
all 13091
imp 13092 89
* 1 13089
+ 13094 379
= 127 13095
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 13093 13100
imp 13101 89
= 7 13089
imp 13103 89
all 13104
imp 13105 89
+ 13094 5
= 127 13107
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
imp 13106 13112
imp 13113 89
imp 13114 7145
imp 13102 13115
* 5285 127
s 13117
= 169 13118
imp 13119 89
all 13120
imp 13121 89
* 1 13118
+ 13123 17
= 379 13124
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
imp 13122 13129
imp 13130 89
= 7 13118
imp 13132 89
all 13133
imp 13134 89
+ 13123 5
= 379 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13135 13141
imp 13142 89
imp 13143 104
imp 13131 13144
all 13145
= 169 399
imp 13147 89
all 13148
imp 13149 89
+ 12974 17
= 527 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 13150 13156
imp 13157 89
imp 12982 104
imp 13158 13159
all 13160
all 13161
= 534 477
imp 13163 89
all 13164
imp 13165 89
imp 13166 89
imp 475 13167
imp 13168 89
= 534 632
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 631 13174
imp 13175 89
imp 13176 104
imp 13169 13177
all 13178
all 13179
all 13180
spec 645 17 2792
spec 13181 5 13182
spec 13162 576 13183
spec 13146 112 13184
spec 13116 586 13185
mp 13087 13186 2792
= 966 578
imp 13188 89
all 13189
imp 13190 89
= 4877 844
imp 13192 89
all 13193
imp 13194 89
s 9677
= 7 13196
imp 13197 89
all 13198
imp 13199 89
* 1 13196
+ 13201 5
= 127 13202
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 13200 13207
imp 13208 89
+ 1041 1
= 13210 13089
imp 13211 89
all 13212
imp 13213 89
+ 13094 1040
= 127 13215
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
imp 13214 13220
imp 13221 89
imp 13209 13222
imp 13195 13223
imp 8326 12959
all 13225
spec 13226 127 2792
spec 13224 1 13227
spec 92 576 2792
mp 13191 13228 13229
mp 12872 13230 2792
mp 13075 13187 13231
mp 12852 13059 13232
intro 13233
mp 12855 12896 13234
intro 13235
mp 12895 2792 13236
intro 13237
gen 13238
mp 12874 12888 13239
intro 13240
dne 13241
intro 13242
mp 1804 2792 2792
intro 13244
intro 13245
mp 1806 2792 13246
intro 13247
dne 13248
mp 1804 13243 13249
intro 13250
mp 851 2792 2792
intro 13252
intro 13253
mp 1806 2792 13254
intro 13255
dne 13256
mp 851 13251 13257
intro 13258
mp 1807 2792 2792
intro 13260
intro 13261
mp 1809 2792 13262
intro 13263
dne 13264
mp 1807 13259 13265
intro 13266
mp 748 2792 2792
intro 13268
intro 13269
mp 1809 2792 13270
intro 13271
dne 13272
mp 748 13267 13273
intro 13274
mp 1810 13275 2792
mp 12858 2792 13276
intro 13277
gen 13278
mp 1812 2792 13279
intro 13280
dne 13281
mp 12851 2792 13282
intro 13283
gen 13284
mp 1815 2792 13285
intro 13286
dne 13287
intro 13288
gen 13289
gen 13290
mp 1861 12850 13291
intro 13292
= 17 51
= 577 891
imp 13295 89
all 13296
imp 13297 89
+ 896 127
= 112 13299
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
imp 13298 13304
imp 13305 89
imp 916 2942
imp 13306 13307
= 169 1200
imp 13309 89
all 13310
imp 13311 89
+ 1205 17
= 127 13313
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 13312 13318
imp 13319 89
= 7 1200
imp 13321 89
all 13322
imp 13323 89
+ 1205 5
= 127 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13324 13330
imp 13331 89
imp 13332 104
imp 13320 13333
all 13334
= 527 477
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 475 13340
imp 13341 89
= 527 632
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 631 13347
imp 13348 89
imp 13349 104
imp 13342 13350
all 13351
all 13352
all 13353
spec 645 5 2792
spec 13354 1 13355
spec 643 0 13356
spec 13335 17 13357
spec 13308 51 13358
mp 1778 13359 2792
mp 748 13360 2792
intro 13361
mp 1778 2792 2792
intro 13363
intro 13364
mp 1780 2792 13365
intro 13366
dne 13367
mp 1778 13362 13368
intro 13369
mp 775 2792 2792
intro 13371
intro 13372
mp 1780 2792 13373
intro 13374
dne 13375
mp 775 13370 13376
intro 13377
mp 1781 2792 2792
intro 13379
intro 13380
mp 1783 2792 13381
intro 13382
dne 13383
mp 1781 13378 13384
intro 13385
mp 1783 2792 13270
intro 13387
dne 13388
mp 748 13386 13389
intro 13390
mp 1784 13391 2792
mp 13294 2792 13392
intro 13393
gen 13394
mp 1786 2792 13395
intro 13396
dne 13397
mp 4096 2792 13398
intro 13399
gen 13400
mp 1789 2792 13401
intro 13402
dne 13403
intro 13404
gen 13405
mp 1792 13293 13406
intro 13407
imp 204 89
spec 574 1 2792
spec 573 5 13410
mp 13409 13411 2792
mp 186 2792 13412
intro 13413
dne 13414
intro 13415
gen 13416
gen 13417
mp 1766 13408 13418
intro 13419
* 55 51
= 13421 1
+ 0 5
= 13423 5
+ 0 17
= 13425 17
= 13421 5
imp 4439 1680
imp 1522 1740
imp 13429 89
imp 13430 89
imp 4445 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 4444 13445
imp 13446 89
imp 13428 13447
imp 13448 89
imp 13427 13449
imp 1850 13450
imp 787 13451
imp 1885 13452
imp 13426 13453
= 1682 112
imp 4494 1680
imp 2231 1740
imp 13457 89
imp 13458 89
imp 4500 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 4499 13473
imp 13474 89
imp 13456 13475
imp 13476 89
imp 1733 13477
imp 1066 13478
imp 1731 13479
imp 6757 13480
imp 13455 13481
all 13482
+ 0 127
= 13484 127
= 966 0
imp 13486 89
all 13487
imp 13488 89
imp 13489 1680
= 2 379
imp 13491 89
all 13492
imp 13493 89
= 1682 705
imp 1940 1740
imp 13496 89
imp 13497 89
imp 13495 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13494 13512
imp 13513 89
imp 13490 13514
imp 13515 89
imp 1733 13516
imp 7106 13517
imp 1731 13518
imp 1707 13519
imp 13485 13520
all 13521
all 13522
= 4877 0
imp 13524 89
all 13525
imp 13526 89
imp 13527 1680
= 2 527
imp 13529 89
all 13530
imp 13531 89
= 1682 794
imp 4911 1740
imp 13534 89
imp 13535 89
imp 13533 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 13532 13550
imp 13551 89
imp 13528 13552
imp 13553 89
imp 1733 13554
imp 1066 13555
imp 1731 13556
imp 1418 13557
imp 2483 13558
all 13559
all 13560
all 13561
= 1549 0
imp 13563 89
all 13564
imp 13565 89
imp 13566 1554
= 2 534
imp 13568 89
all 13569
imp 13570 89
= 1682 923
imp 1731 1639
imp 13573 89
imp 13574 89
imp 1597 13575
imp 13576 89
imp 13577 89
imp 13572 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 13571 13592
imp 13593 89
imp 13567 13594
imp 13595 89
imp 1548 13596
imp 1066 13597
imp 1731 13598
imp 1522 13599
imp 4445 13600
all 13601
all 13602
all 13603
all 13604
spec 6972 0 6973
spec 13605 51 13606
spec 13562 5 13607
spec 13523 1 13608
spec 13483 51 13609
spec 13454 1 13610
spec 3 5 2792
mp 13424 13611 13612
mp 843 13613 2792
mp 787 13614 2792
mp 843 13615 2792
* 734 51
= 13617 1
= 13617 52
refl 13421
law 13620
subst 13619 55 1 11547 13621
subst 13618 52 1 6988 13622
mp 13422 13616 13623
mp 4435 2792 13624
intro 13625
gen 13626
mp 887 6719 13627
intro 13628
dne 13629
gen 13630
mp 1762 13420 13631
intro 13632
spec 181 527 2792
= 6016 5
imp 13635 89
all 13636
imp 13637 89
= 5359 5
imp 13639 89
all 13640
imp 13641 89
imp 13638 13642
imp 6014 13643
= 948 17
imp 13645 89
all 13646
imp 13647 89
= 948 5
imp 13649 89
all 13650
imp 13651 89
imp 108 13652
imp 13648 13653
all 13654
spec 125 844 2792
spec 13655 379 13656
spec 13644 527 13657
mp 1553 13658 2792
mp 1560 13659 12180
mp 6892 13634 13660
intro 13661
dne 13662
intro 13663
mp 1555 2792 13664
+ 705 527
= 13666 794
imp 7576 3634
imp 13668 89
imp 13669 89
imp 1032 13670
imp 13671 89
imp 13672 89
imp 4911 13673
imp 13674 89
imp 13675 89
imp 13667 13676
imp 13677 89
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
spec 1657 112 2792
+ 534 379
= 13689 705
= 1549 1007
imp 13691 89
all 13692
imp 13693 89
+ 1012 534
= 17 13695
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 13694 13700
imp 13701 89
imp 13702 89
imp 1003 13703
imp 13704 89
imp 13705 89
imp 748 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 9954 89
imp 7027 13715
imp 13716 89
imp 13717 89
imp 1974 13718
imp 13719 89
imp 13720 89
imp 13714 13721
imp 13722 89
imp 13723 89
imp 13690 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
spec 13685 17 2792
= 5159 534
= 4877 1949
imp 13735 89
all 13736
imp 13737 89
+ 1954 527
= 17 13739
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
imp 13738 13744
imp 13745 89
imp 13746 89
imp 1947 13747
imp 13748 89
imp 13749 89
imp 748 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 9946 89
imp 7106 13759
imp 13760 89
imp 13761 89
imp 1522 13762
imp 13763 89
imp 13764 89
imp 13758 13765
imp 13766 89
imp 13767 89
imp 13734 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
spec 13730 5 2792
spec 13771 1 2792
mp 1488 2792 2792
mp 1522 2792 2792
mp 1546 2792 2792
mp 1548 12522 2792
intro 13779
mp 2053 13778 13780
intro 13781
mp 2169 13777 13782
intro 13783
mp 2172 13776 13784
intro 13785
mp 2175 13775 13786
intro 13787
mp 13773 13774 13788
intro 13789
mp 13732 13733 13790
intro 13791
mp 13687 13688 13792
intro 13793
intro 13794
mp 1660 13665 13795
intro 13796
intro 13797
intro 13798
intro 13799
intro 13800
intro 13801
gen 13802
gen 13803
gen 13804
gen 13805
gen 13806
gen 13807
gen 13808
mp 1675 13633 13809
intro 13810
intro 4661
mp 1382 2792 13812
spec 181 5 2792
imp 108 13032
imp 2166 13815
spec 13037 1 13038
spec 13816 5 13817
mp 186 13818 2792
mp 204 13819 2792
mp 2633 13814 13820
intro 13821
dne 13822
intro 13823
mp 1480 13813 13824
intro 13825
intro 13826
gen 13827
gen 13828
mp 1486 13811 13829
intro 13830
= 169 1133
imp 13832 89
all 13833
imp 13834 89
+ 1138 17
= 705 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13835 13841
imp 13842 89
* 4937 705
s 13844
= 169 13845
imp 13846 89
all 13847
imp 13848 89
* 1 13845
+ 13850 17
= 794 13851
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
imp 13849 13856
imp 13857 89
= 7 13845
imp 13859 89
all 13860
imp 13861 89
+ 13850 5
= 794 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13862 13868
imp 13869 89
imp 13870 104
imp 13858 13871
* 5285 794
s 13873
= 169 13874
imp 13875 89
all 13876
imp 13877 89
* 1 13874
+ 13879 17
= 923 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13878 13885
imp 13886 89
= 7 13874
imp 13888 89
all 13889
imp 13890 89
+ 13879 5
= 923 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 13891 13897
imp 13898 89
imp 13899 104
imp 13887 13900
all 13901
* 298 923
s 13903
= 169 13904
imp 13905 89
all 13906
imp 13907 89
* 1 13904
+ 13909 17
= 1004 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13908 13915
imp 13916 89
= 7 13904
imp 13918 89
all 13919
imp 13920 89
+ 13909 5
= 1004 13922
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 13921 13927
imp 13928 89
imp 13929 104
imp 13917 13930
all 13931
all 13932
= 956 477
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 475 13938
imp 13939 89
= 956 632
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
imp 631 13945
imp 13946 89
imp 13947 104
imp 13940 13948
all 13949
all 13950
all 13951
spec 645 534 2792
spec 13952 527 13953
spec 13933 576 13954
spec 13902 1 13955
spec 13872 5 13956
mp 1365 13957 2792
= 940 1004
imp 13959 89
all 13960
imp 13961 89
= 945 923
= 7424 379
imp 13964 89
all 13965
imp 13966 89
imp 13967 953
= 955 1598
imp 7472 1075
imp 13970 89
imp 13971 89
imp 13969 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 13962 13986
imp 13987 89
imp 13968 13988
imp 13989 89
* 576 996
s 13991
= 169 13992
imp 13993 89
all 13994
imp 13995 89
* 1 13992
+ 13997 17
= 1598 13998
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
imp 13996 14003
imp 14004 89
imp 14005 3513
imp 13990 14006
imp 13963 14007
imp 13962 14008
all 14009
all 14010
all 14011
all 14012
all 14013
* 4937 127
s 14015
= 7 14016
imp 14017 89
all 14018
imp 14019 89
* 1 14016
+ 14021 5
= 379 14022
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 14020 14027
imp 14028 89
imp 14029 13870
imp 14014 14030
imp 3543 14031
imp 5920 14032
= 527 932
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 931 14038
imp 14039 89
= 940 956
imp 14041 89
all 14042
imp 14043 89
= 945 1004
= 7584 379
imp 14046 89
all 14047
imp 14048 89
imp 14049 953
= 955 967
imp 7633 1075
imp 14052 89
imp 14053 89
imp 14051 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 14044 14068
imp 14069 89
imp 14050 14070
imp 14071 89
* 576 1598
s 14073
= 169 14074
imp 14075 89
all 14076
imp 14077 89
* 1 14074
+ 14079 17
= 967 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14078 14085
imp 14086 89
= 1004 1120
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 1118 14092
imp 14093 89
= 1004 1139
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 1137 14099
imp 14100 89
imp 14094 14101
imp 14087 14102
imp 14072 14103
imp 14045 14104
imp 14044 14105
all 14106
all 14107
all 14108
all 14109
all 14110
* 5285 17
s 14112
= 7 14113
imp 14114 89
all 14115
imp 14116 89
* 1 14113
+ 14118 5
= 527 14119
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 14117 14124
imp 14125 89
imp 14126 13899
imp 14111 14127
imp 14040 14128
imp 6079 14129
all 14130
= 940 996
imp 14132 89
all 14133
imp 14134 89
= 945 956
= 7697 379
imp 14137 89
all 14138
imp 14139 89
imp 14140 953
= 955 1097
imp 7746 1075
imp 14143 89
imp 14144 89
imp 14142 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14135 14159
imp 14160 89
imp 14141 14161
imp 14162 89
* 576 967
s 14164
= 169 14165
imp 14166 89
all 14167
imp 14168 89
* 1 14165
+ 14170 17
= 1097 14171
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 14169 14176
imp 14177 89
imp 14178 1147
imp 14163 14179
imp 14136 14180
imp 14135 14181
all 14182
all 14183
all 14184
all 14185
all 14186
* 5456 17
s 14188
= 7 14189
imp 14190 89
all 14191
imp 14192 89
* 1 14189
+ 14194 5
= 112 14195
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 14193 14200
imp 14201 89
* 5456 923
s 14203
= 7 14204
imp 14205 89
all 14206
imp 14207 89
* 1 14204
+ 14209 5
= 1004 14210
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 14208 14215
imp 14216 89
imp 14202 14217
imp 14187 14218
imp 939 14219
imp 10113 14220
all 14221
all 14222
spec 1193 127 2792
spec 14223 112 14224
spec 14131 17 14225
spec 14033 5 14226
mp 1198 14227 2792
mp 1213 14228 2792
mp 1338 14229 2792
mp 1353 14230 2792
mp 13843 13958 14231
intro 14232
intro 14233
intro 14234
intro 14235
intro 14236
intro 14237
gen 14238
gen 14239
gen 14240
gen 14241
gen 14242
gen 14243
gen 14244
gen 14245
mp 1380 13831 14246
intro 14247
= 169 2512
imp 14249 89
all 14250
imp 14251 89
+ 2517 17
= 379 14253
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 14252 14258
imp 14259 89
imp 4278 104
imp 14260 14261
all 14262
spec 13162 0 13183
spec 14263 1 14264
spec 13334 51 14265
mp 916 14266 2792
mp 904 14267 2792
intro 14268
intro 14269
gen 14270
gen 14271
gen 14272
mp 922 14248 14273
intro 14274
imp 1816 89
all 14276
imp 14277 89
imp 888 14278
all 14279
imp 1790 89
all 14281
imp 14282 89
ind 888
spec 14281 51 2792
mp 787 14285 2792
intro 14286
mp 14283 14284 14287
imp 8356 89
all 14289
imp 14290 89
spec 14289 58 2792
* 578 112
s 14293
+ 14294 1
= 14295 8331
imp 14296 89
all 14297
imp 14298 89
+ 8336 14293
= 17 14300
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
imp 14299 14305
imp 14306 89
imp 14307 89
imp 8329 14308
imp 14309 89
imp 14310 89
imp 748 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 1850 14319
spec 884 5 2792
spec 14320 1 14321
mp 843 14322 2792
mp 882 14292 14323
intro 14324
mp 14291 2792 14325
intro 14326
gen 14327
mp 887 2792 14328
intro 14329
dne 14330
intro 14331
gen 14332
mp 14280 14288 14333
mp 889 14275 14334
intro 14335
* 578 127
s 14337
+ 14338 1
= 14339 8331
imp 14340 89
all 14341
imp 14342 89
+ 8336 14337
= 17 14344
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 14343 14349
imp 14350 89
imp 14351 89
imp 8329 14352
imp 14353 89
imp 14354 89
imp 748 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
* 844 379
s 14364
+ 14365 1
= 14366 12674
imp 14367 89
all 14368
imp 14369 89
+ 12679 14364
= 17 14371
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
imp 14370 14376
imp 14377 89
imp 14378 89
imp 12672 14379
imp 14380 89
imp 14381 89
imp 748 14382
imp 14383 89
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
= 7 396
imp 14391 89
all 14392
imp 14393 89
* 1 396
+ 14395 5
= 527 14396
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
imp 14394 14401
imp 14402 89
imp 14403 340
imp 12669 14404
all 14405
all 14406
imp 14407 89
imp 14378 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
all 14414
imp 543 340
imp 12744 14416
all 14417
all 14418
imp 14419 89
imp 12762 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
* 298 17
= 794 707
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
imp 704 14434
imp 14435 89
imp 14436 340
imp 698 14437
all 14438
all 14439
imp 14440 89
imp 694 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
all 14449
all 14450
spec 730 5 2792
spec 14451 1 14452
spec 728 298 14453
spec 14428 14429 14454
* 1426 527
s 14456
+ 14457 1
= 14458 12749
imp 14459 89
all 14460
imp 14461 89
+ 12754 14456
= 17 14463
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
imp 14462 14468
imp 14469 89
imp 14470 89
imp 12747 14471
imp 14472 89
imp 14473 89
imp 748 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
* 1391 534
s 14483
+ 14484 1
= 14485 5576
imp 14486 89
all 14487
imp 14488 89
+ 5581 14483
= 17 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14489 14495
imp 14496 89
imp 14497 89
imp 5574 14498
imp 14499 89
imp 14500 89
imp 748 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
= 112 741
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 739 14514
imp 14515 89
= 379 764
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
imp 762 14521
imp 14522 89
imp 12881 14523
imp 12744 14524
all 14525
all 14526
= 112 14463
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14462 14532
imp 14533 89
imp 14534 89
imp 14527 14535
imp 14536 89
imp 14537 89
imp 14516 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
spec 14507 5 2792
spec 14541 1 2792
= 733 1200
imp 14546 89
all 14547
imp 14548 89
+ 1205 51
= 127 14550
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 14549 14555
imp 14556 89
= 231 844
imp 14558 89
all 14559
imp 14560 89
= 231 1426
imp 14562 89
all 14563
imp 14564 89
imp 4278 916
imp 14565 14566
spec 14406 0 2792
spec 14567 51 14568
spec 235 379 2792
mp 14561 14569 14570
mp 14557 14571 2792
mp 748 2792 14572
= 5 534
imp 14574 89
* 756 379
s 14576
= 755 14577
imp 14578 89
all 14579
imp 14580 89
* 1 14577
+ 14582 753
= 527 14583
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 14581 14588
imp 14589 89
= 5557 1391
imp 14591 89
all 14592
imp 14593 89
= 4559 947
imp 14595 89
all 14596
imp 14597 89
* 4558 527
s 14599
= 7 14600
imp 14601 89
all 14602
imp 14603 89
* 1 14600
+ 14605 5
= 534 14606
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
imp 14604 14611
imp 14612 89
* 4558 127
s 14614
= 7 14615
imp 14616 89
all 14617
imp 14618 89
* 1 14615
+ 14620 5
= 379 14621
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 14619 14626
imp 14627 89
imp 14613 14628
imp 14598 14629
imp 714 14403
imp 5571 14631
all 14632
spec 14633 6 2792
spec 14630 58 14634
= 4559 6
imp 14636 89
all 14637
imp 14638 89
imp 13032 14639
spec 175 6 2792
spec 14640 534 14641
mp 1036 14642 2792
mp 14594 14635 14643
= 680 794
imp 14645 89
all 14646
imp 14647 89
= 12983 14600
imp 14649 89
all 14650
imp 14651 89
+ 14605 12455
= 534 14653
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
imp 14652 14658
imp 14659 89
imp 4201 14660
imp 14648 14661
* 756 534
s 14663
= 755 14664
imp 14665 89
all 14666
imp 14667 89
* 1 14664
+ 14669 753
= 705 14670
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
imp 14668 14675
imp 14676 89
imp 714 14677
imp 1387 14678
all 14679
spec 14680 5 2792
spec 14662 1 14681
mp 1036 14682 2792
all 14633
imp 2352 804
all 14685
all 14686
= 680 947
imp 14688 89
all 14689
imp 14690 89
imp 639 4201
imp 14691 14692
imp 14687 14693
* 168 794
s 14695
= 7 14696
imp 14697 89
all 14698
imp 14699 89
* 1 14696
+ 14701 5
= 923 14702
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
imp 14700 14707
imp 14708 89
imp 14709 714
imp 2019 14710
all 14711
all 14712
imp 14403 714
imp 5571 14714
imp 14713 14715
all 14716
* 168 923
s 14718
= 7 14719
imp 14720 89
all 14721
imp 14722 89
* 1 14719
+ 14724 5
= 1004 14725
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 14723 14730
imp 14731 89
imp 14732 803
imp 526 14733
all 14734
all 14735
imp 543 803
imp 811 14737
imp 14736 14738
all 14739
all 14740
* 168 1004
s 14742
= 7 14743
imp 14744 89
all 14745
imp 14746 89
* 1 14743
+ 14748 5
= 956 14749
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 14747 14754
imp 14755 89
= 923 536
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 533 14761
imp 14762 89
imp 14756 14763
imp 526 14764
all 14765
all 14766
= 705 658
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
imp 656 14772
imp 14773 89
imp 14774 14709
imp 811 14775
imp 14767 14776
all 14777
all 14778
all 14779
* 168 956
s 14781
= 7 14782
imp 14783 89
all 14784
imp 14785 89
* 1 14782
+ 14787 5
= 996 14788
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
imp 14786 14793
imp 14794 89
imp 14795 543
imp 526 14796
all 14797
all 14798
imp 818 14732
imp 811 14800
imp 14799 14801
all 14802
all 14803
all 14804
all 14805
= 1598 796
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 793 14811
imp 14812 89
imp 14813 543
imp 526 14814
all 14815
all 14816
= 956 536
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 533 14822
imp 14823 89
imp 818 14824
imp 811 14825
imp 14817 14826
all 14827
all 14828
all 14829
all 14830
all 14831
spec 827 379 2792
spec 14832 127 14833
spec 14806 112 14834
spec 14780 17 14835
spec 14741 1426 14836
spec 14717 5 14837
spec 14694 1 14838
mp 14684 14839 2792
mp 12669 14840 2792
mp 340 14841 2792
mp 14403 14683 14842
mp 14590 14644 14843
intro 14844
= 25 705
imp 14846 89
all 14847
imp 14848 89
imp 4097 89
imp 14850 13032
imp 121 14851
spec 210 5 2792
spec 14852 534 14853
= 680 6
imp 14855 89
all 14856
imp 14857 89
imp 14858 121
spec 267 5 2792
spec 14859 534 14860
mp 12669 14861 2792
mp 14849 14854 14862
mp 14575 14863 2792
mp 1036 14845 14864
mp 771 2792 14865
intro 14866
* 6 17
s 14868
+ 14869 1
s 6
* 14871 127
s 14872
= 14870 14873
imp 14874 89
all 14875
imp 14876 89
* 1 14873
+ 14878 14868
= 379 14879
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14877 14884
imp 14885 89
subst 2949 5 534 2792 2980
+ 1497 1
* 2356 127
s 14889
= 14888 14890
imp 14891 89
all 14892
imp 14893 89
* 1 14890
+ 14895 1496
= 379 14896
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
imp 14894 14901
imp 14902 89
= 7 8520
imp 14904 89
all 14905
imp 14906 89
* 1 8520
+ 14908 5
= 127 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
imp 14907 14914
imp 14915 89
= 1549 8520
imp 14917 89
all 14918
imp 14919 89
+ 14908 534
= 127 14921
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 14920 14926
imp 14927 89
= 5359 8547
imp 14929 89
all 14930
imp 14931 89
* 1 8547
+ 14933 705
= 379 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14932 14939
imp 14940 89
= 7 8547
imp 14942 89
all 14943
imp 14944 89
+ 14933 5
= 379 14946
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 14945 14951
imp 14952 89
imp 14953 12264
imp 14941 14954
= 169 8574
imp 14956 89
all 14957
imp 14958 89
* 1 8574
+ 14960 17
= 527 14961
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
imp 14959 14966
imp 14967 89
= 7 8574
imp 14969 89
all 14970
imp 14971 89
+ 14960 5
= 527 14973
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 14972 14978
imp 14979 89
imp 14980 104
imp 14968 14981
all 14982
spec 4205 534 4226
spec 14983 527 14984
spec 14955 1 14985
* 1391 379
s 14987
= 1549 14988
imp 14989 89
all 14990
imp 14991 89
* 1 14988
+ 14993 534
= 527 14994
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
imp 14992 14999
imp 15000 89
= 5359 1391
imp 15002 89
all 15003
imp 15004 89
= 948 947
imp 15006 89
all 15007
imp 15008 89
* 947 527
s 15010
= 7 15011
imp 15012 89
all 15013
imp 15014 89
* 1 15011
+ 15016 5
= 534 15017
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 15015 15022
imp 15023 89
imp 15024 14953
imp 15009 15025
spec 14633 534 2792
spec 15026 527 15027
spec 92 1426 2792
mp 15005 15028 15029
mp 15001 15030 2792
mp 14928 14986 15031
= 169 440
imp 15033 89
all 15034
imp 15035 89
* 1 440
+ 15037 17
= 379 15038
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 15036 15043
imp 15044 89
subst 15045 5 534 2792 2792
mp 14916 15032 15046
subst 14903 527 1 15047 2792
subst 14886 534 5 14887 15048
mp 771 2792 15049
intro 15050
mp 14575 14867 15051
intro 15052
dne 15053
intro 15054
intro 15055
gen 15056
gen 15057
mp 12672 2792 15058
mp 14378 15059 2792
intro 15060
mp 14381 14573 15061
intro 15062
mp 14384 14545 15063
intro 15064
mp 14543 14544 15065
intro 15066
intro 15067
mp 14407 2792 2792
intro 15069
intro 15070
mp 14409 2792 15071
intro 15072
dne 15073
mp 14407 15068 15074
intro 15075
mp 14378 2792 2792
intro 15077
intro 15078
mp 14409 2792 15079
intro 15080
dne 15081
mp 14378 15076 15082
intro 15083
mp 14410 15084 2792
mp 14509 2792 15085
intro 15086
gen 15087
mp 14412 2792 15088
intro 15089
dne 15090
mp 14482 2792 15091
intro 15092
gen 15093
mp 14415 14455 15094
intro 15095
dne 15096
intro 15097
mp 694 2792 2792
intro 15099
intro 15100
mp 833 2792 15101
intro 15102
dne 15103
mp 694 15098 15104
intro 15105
mp 831 2792 2792
intro 15107
intro 15108
mp 833 2792 15109
intro 15110
dne 15111
mp 831 15106 15112
intro 15113
mp 834 2792 2792
intro 15115
intro 15116
mp 836 2792 15117
intro 15118
dne 15119
mp 834 15114 15120
intro 15121
mp 836 2792 13270
intro 15123
dne 15124
mp 748 15122 15125
intro 15126
mp 837 15127 2792
mp 14390 2792 15128
intro 15129
gen 15130
mp 839 2792 15131
intro 15132
dne 15133
mp 14363 2792 15134
intro 15135
gen 15136
mp 842 2792 15137
intro 15138
dne 15139
intro 15140
gen 15141
gen 15142
mp 885 14336 15143
intro 15144
imp 3155 89
all 15146
imp 803 89
all 15148
imp 15149 89
= 923 333
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
imp 322 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
all 15160
spec 350 527 2792
spec 15161 379 15162
spec 15150 5 15163
* 576 705
s 15165
= 7 15166
imp 15167 89
all 15168
imp 15169 89
* 1 15166
+ 15171 5
= 794 15172
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
imp 15170 15177
imp 15178 89
* 576 527
s 15180
= 169 15181
imp 15182 89
all 15183
imp 15184 89
* 1 15181
+ 15186 17
= 534 15187
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
imp 15185 15192
imp 15193 89
= 7 15181
imp 15195 89
all 15196
imp 15197 89
+ 15186 5
= 534 15199
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 15198 15204
imp 15205 89
imp 15206 104
imp 15194 15207
= 169 1114
imp 15209 89
all 15210
imp 15211 89
+ 1119 17
= 705 15213
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
imp 15212 15218
imp 15219 89
imp 1127 104
imp 15220 15221
all 15222
* 298 705
s 15224
= 169 15225
imp 15226 89
all 15227
imp 15228 89
* 1 15225
+ 15230 17
= 794 15231
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
imp 15229 15236
imp 15237 89
= 7 15225
imp 15239 89
all 15240
imp 15241 89
+ 15230 5
= 794 15243
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 15242 15248
imp 15249 89
imp 15250 104
imp 15238 15251
all 15252
all 15253
= 923 477
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
imp 475 15259
imp 15260 89
= 923 632
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
imp 631 15266
imp 15267 89
imp 15268 104
imp 15261 15269
all 15270
all 15271
all 15272
spec 645 379 2792
spec 15273 127 15274
spec 15254 17 15275
spec 15223 1 15276
spec 15208 5 15277
imp 15179 15206
imp 2013 15279
imp 698 14710
all 15281
spec 15282 17 2792
spec 15280 1 15283
mp 2346 15284 2792
mp 3155 15285 2792
mp 12982 15278 15286
mp 13158 15287 2792
subst 15179 1 5 15288 2792
mp 3143 2792 15289
intro 15290
gen 15291
mp 15147 15164 15292
intro 15293
dne 15294
intro 15295
intro 15296
intro 15297
gen 15298
gen 15299
gen 15300
gen 15301
gen 15302
gen 15303
gen 15304
mp 828 15145 15305
intro 15306
= 51 741
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
imp 739 15312
imp 15313 89
= 51 333
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
imp 322 15319
imp 15320 89
= 51 764
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
imp 762 15326
imp 15327 89
imp 15321 15328
imp 752 15329
all 15330
all 15331
imp 15314 89
imp 15332 15333
imp 15334 89
imp 15335 89
imp 15314 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
spec 785 51 2792
s 2982
= 733 15343
imp 15344 89
all 15345
imp 15346 89
* 1 15343
+ 15348 51
= 51 15349
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
imp 15347 15354
imp 15355 89
* 168 51
s 15357
= 7 15358
imp 15359 89
all 15360
imp 15361 89
* 1 15358
+ 15363 5
= 51 15364
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
imp 15362 15369
imp 15370 89
* 756 51
s 15372
= 755 15373
imp 15374 89
all 15375
imp 15376 89
* 1 15373
+ 15378 753
= 51 15379
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
imp 15377 15384
imp 15385 89
imp 15371 15386
imp 752 15387
all 15388
all 15389
imp 15356 89
imp 15390 15391
imp 15392 89
imp 15393 89
imp 15356 15394
imp 15395 89
spec 15339 51 2792
+ 732 0
= 15398 15343
spec 15345 0 2792
= 15398 1
= 1 15343
= 15343 1
= 15343 193
refl 15343
law 15405
subst 15404 2982 51 3017 15406
subst 15403 732 2995 3011 15407
subst 15402 15343 2995 15408 15406
+ 2995 0
add0 2995
law 15411
+ 1 0
= 15398 15413
refl 15398
law 15415
subst 15414 732 2995 3011 15416
subst 15401 15410 2995 15412 15417
subst 15401 2995 15343 15409 15418
mp 15399 15400 15419
intro 15420
mp 15347 2792 15421
* 0 15343
+ 15423 51
= 51 15424
spec 15351 0 2792
= 1 15424
= 15424 1
+ 1 51
= 15424 15429
= 15423 1
* 0 2995
spec 49 2995 2792
= 15423 48
refl 15423
law 15435
subst 15434 15343 2995 15408 15436
subst 15431 15432 0 15433 15437
refl 15424
law 15439
subst 15430 15423 0 15438 15440
subst 15428 3024 51 3025 15441
subst 15427 15424 51 15442 15440
mp 15425 15426 15443
intro 15444
mp 15353 15422 15445
intro 15446
mp 15356 2792 15447
imp 97 13032
imp 4439 15449
spec 13037 0 13038
spec 15450 5 15451
mp 752 15452 2792
spec 97 5 2792
mp 2482 15453 15454
mp 2633 13814 15455
intro 15456
dne 15457
intro 15458
intro 15459
gen 15460
gen 15461
mp 15390 2792 15462
mp 15356 15463 15447
intro 15464
mp 15393 15448 15465
intro 15466
mp 15396 15397 15467
intro 15468
mp 15341 15342 15469
intro 15470
mp 787 15307 15471
intro 15472
imp 378 283
imp 244 15474
all 15475
+ 379 17
+ 15477 1
= 15478 5
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
imp 15476 15483
imp 15484 89
imp 15485 89
imp 244 15486
imp 15487 89
imp 15488 89
all 15489
+ 2206 1
= 15491 5
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
imp 286 15496
imp 15497 89
imp 15498 89
imp 244 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
spec 296 113 2792
spec 15504 5 15505
imp 803 340
imp 1820 15507
all 15508
all 15509
imp 15510 89
imp 1873 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 714 665
imp 698 15520
all 15521
all 15522
imp 15523 89
all 15524
= 940 5
imp 15526 89
all 15527
imp 15528 89
imp 5692 283
imp 244 15530
all 15531
= 1556 5
imp 15533 89
all 15534
imp 15535 89
imp 803 665
imp 1820 15537
all 15538
all 15539
imp 15540 89
all 15541
imp 15542 89
imp 15536 15543
imp 15532 15544
imp 244 15545
imp 14709 665
imp 526 15547
all 15548
all 15549
imp 15550 89
all 15551
imp 15552 89
imp 13638 15553
imp 286 15554
imp 244 15555
all 15556
= 1004 536
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 533 15562
imp 15563 89
imp 15564 665
imp 526 15565
all 15566
all 15567
imp 15568 89
all 15569
imp 15570 89
imp 13028 15571
imp 286 15572
imp 244 15573
all 15574
all 15575
spec 678 127 2792
spec 15576 112 15577
spec 15557 17 15578
spec 15546 1 15579
mp 244 15580 2792
mp 15476 15581 2792
= 940 15477
imp 15583 89
all 15584
imp 15585 89
= 1556 2206
imp 15587 89
all 15588
imp 15589 89
imp 15495 15536
imp 15590 15591
= 6016 17
imp 15593 89
all 15594
imp 15595 89
imp 108 13638
imp 15596 15597
all 15598
spec 125 127 2792
spec 15599 9832 15600
spec 15592 1 15601
= 9832 9832
spec 15584 5 2792
refl 9832
law 15605
mp 15603 15604 15606
intro 15607
mp 15586 15602 15608
mp 15482 15609 2792
mp 15529 15582 15610
imp 14709 340
imp 1036 15612
all 15613
all 15614
imp 15615 89
imp 6745 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
= 577 14294
imp 15625 89
all 15626
imp 15627 89
* 1 14294
+ 15629 127
= 5 15630
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 15628 15635
imp 15636 89
= 127 14396
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
imp 14394 15642
imp 15643 89
= 112 14396
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 14394 15649
imp 15650 89
imp 15644 15651
imp 1820 15652
all 15653
all 15654
imp 15655 89
imp 15637 15656
imp 15657 89
imp 15658 89
all 15659
imp 5692 431
imp 244 15661
all 15662
= 8 527
imp 15664 89
all 15665
imp 15666 89
imp 15667 512
imp 244 15668
all 15669
* 844 127
s 15671
= 169 15672
imp 15673 89
all 15674
imp 15675 89
* 1 15672
+ 15677 17
= 5 15678
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
imp 15676 15683
imp 15684 89
= 379 536
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 533 15690
imp 15691 89
imp 15692 550
imp 1036 15693
all 15694
all 15695
imp 15696 89
imp 15685 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 279 15702
imp 15670 15703
imp 508 15704
imp 279 383
imp 244 15706
all 15707
= 5 13151
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
imp 13150 15713
imp 15714 89
= 527 707
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
imp 704 15720
imp 15721 89
= 112 707
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
imp 704 15727
imp 15728 89
imp 15722 15729
imp 526 15730
all 15731
all 15732
imp 15733 89
imp 15715 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 378 15739
imp 15708 15740
imp 374 15741
all 15742
spec 566 1 2792
spec 565 5 15744
spec 15743 112 15745
spec 15705 17 15746
mp 240 15747 2792
mp 15663 15748 2792
= 15491 17
imp 15750 89
all 15751
imp 15752 89
= 113 2206
imp 15754 89
all 15755
imp 15756 89
= 128 5851
imp 15758 89
all 15759
imp 15760 89
+ 5851 1
= 15762 5
imp 15763 89
all 15764
imp 15765 89
imp 15766 650
imp 15761 15767
= 940 17
imp 15769 89
all 15770
imp 15771 89
imp 108 15529
imp 15772 15773
all 15774
spec 125 17 2792
spec 15775 15477 15776
spec 15768 5 15777
+ 17 379
= 15779 15477
spec 15755 379 2792
+ 1 112
= 113 15782
spec 15 17 2792
spec 15783 379 15784
mp 15780 15781 15785
intro 15786
mp 15757 15778 15787
mp 15753 15788 2792
mp 117 15749 15789
= 4877 1428
imp 15791 89
all 15792
imp 15793 89
+ 1433 527
= 17 15795
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
imp 15794 15800
imp 15801 89
imp 14732 340
imp 1422 15803
all 15804
all 15805
imp 15806 89
imp 15802 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
all 15813
imp 15814 89
spec 15813 1 2792
imp 803 15651
imp 1820 15817
all 15818
all 15819
imp 15820 89
imp 15637 15821
imp 15822 89
spec 15619 17 2792
mp 15637 2792 2792
= 379 4194
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
imp 4193 15830
imp 15831 89
= 127 4194
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 4193 15837
imp 15838 89
imp 15832 15839
imp 5433 15840
= 379 707
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 704 15846
imp 15847 89
imp 15722 15848
imp 1422 15849
all 15850
spec 15851 5 2792
spec 15841 1 15852
mp 1820 15853 2792
* 298 794
s 15855
= 7 15856
imp 15857 89
all 15858
imp 15859 89
* 1 15856
+ 15861 5
= 923 15862
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 15860 15867
imp 15868 89
imp 15869 15832
imp 5433 15870
imp 14732 15722
imp 1422 15872
all 15873
spec 15874 5 2792
spec 15871 1 15875
mp 1820 15876 2792
mp 803 15877 2792
mp 15644 15854 15878
intro 15879
intro 15880
gen 15881
gen 15882
mp 15820 15825 15883
intro 15884
mp 15823 15824 15885
intro 15886
mp 15621 15816 15887
intro 15888
intro 15889
mp 15655 2792 2792
intro 15891
intro 15892
mp 15657 2792 15893
intro 15894
dne 15895
mp 15655 15890 15896
intro 15897
intro 15825
intro 15899
mp 15657 2792 15900
intro 15901
dne 15902
mp 15637 15898 15903
intro 15904
mp 15658 15905 2792
mp 15815 2792 15906
intro 15907
gen 15908
mp 15660 15790 15909
intro 15910
dne 15911
mp 15624 2792 15912
intro 15913
gen 15914
mp 15525 15611 15915
intro 15916
dne 15917
intro 15918
mp 15482 2792 2792
intro 15920
intro 15921
mp 15484 2792 15922
intro 15923
dne 15924
mp 15482 15919 15925
intro 15926
mp 15476 2792 2792
intro 15928
intro 15929
mp 15484 2792 15930
intro 15931
dne 15932
mp 15476 15927 15933
intro 15934
mp 15485 2792 2792
intro 15936
intro 15937
mp 15487 2792 15938
intro 15939
dne 15940
mp 15485 15935 15941
intro 15942
mp 244 2792 2792
intro 15944
intro 15945
mp 15487 2792 15946
intro 15947
dne 15948
mp 244 15943 15949
intro 15950
mp 15488 15951 2792
mp 15519 2792 15952
intro 15953
gen 15954
mp 15490 15506 15955
intro 15956
dne 15957
gen 15958
gen 15959
gen 15960
gen 15961
mp 731 15473 15962
intro 15963
= 169 127
imp 15965 89
all 15966
imp 15967 89
imp 714 15651
imp 15968 15969
all 15970
all 15971
imp 15972 89
all 15973
imp 15974 89
imp 279 15975
all 15976
spec 15976 5 2792
spec 92 5 2792
mp 2638 15978 15979
intro 15980
= 169 576
imp 15982 89
all 15983
imp 15984 89
imp 15985 15969
all 15986
all 15987
imp 15988 89
all 15989
imp 15990 89
imp 438 15991
imp 15976 15992
all 15993
imp 752 666
all 15995
all 15996
imp 15997 89
all 15998
imp 15999 89
imp 2482 16000
ind 15976
= 0 333
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
imp 322 16007
imp 16008 89
imp 14403 16009
imp 752 16010
all 16011
all 16012
spec 15998 0 2792
mp 16013 16014 15462
intro 16015
intro 16016
mp 16001 16002 16017
mp 279 2792 2792
= 169 578
imp 16020 89
all 16021
imp 16022 89
imp 803 550
imp 16023 16024
all 16025
all 16026
imp 16027 89
all 16028
imp 16029 89
imp 4201 89
all 16031
imp 714 89
all 16033
imp 16034 89
= 794 333
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
imp 322 16040
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
all 16045
spec 350 379 2792
spec 16046 127 16047
spec 16035 5 16048
imp 14709 15729
imp 848 16050
all 16051
all 16052
imp 16053 89
all 16054
imp 16055 89
* 576 379
s 16057
= 169 16058
imp 16059 89
all 16060
imp 16061 89
* 1 16058
+ 16063 17
= 5 16064
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
imp 16062 16069
imp 16070 89
imp 15848 15729
imp 698 16072
all 16073
all 16074
imp 16075 89
imp 16071 16076
imp 16077 89
imp 16078 89
all 16079
= 59 527
imp 16081 89
all 16082
imp 16083 89
imp 5692 16084
imp 244 16085
all 16086
* 578 527
s 16088
= 169 16089
imp 16090 89
all 16091
imp 16092 89
* 1 16089
+ 16094 17
= 5 16095
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 16093 16100
imp 16101 89
= 527 796
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
imp 793 16107
imp 16108 89
= 112 796
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
imp 793 16114
imp 16115 89
imp 16109 16116
imp 1820 16117
all 16118
all 16119
imp 16120 89
imp 16102 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
imp 5692 16126
imp 16087 16127
imp 2534 16128
= 231 527
imp 16130 89
all 16131
imp 16132 89
= 59 534
imp 16134 89
all 16135
imp 16136 89
imp 279 16137
imp 244 16138
all 16139
= 5 3136
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
imp 3134 16145
imp 16146 89
= 534 14702
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 14700 16152
imp 16153 89
= 112 14702
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
imp 14700 16159
imp 16160 89
imp 16154 16161
imp 526 16162
all 16163
all 16164
imp 16165 89
imp 16147 16166
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
imp 15667 16171
imp 16140 16172
imp 16133 16173
all 16174
= 705 536
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
imp 533 16180
imp 16181 89
imp 16182 550
imp 526 16183
all 16184
all 16185
imp 16186 89
imp 522 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
imp 279 16192
imp 515 16193
imp 508 16194
all 16195
all 16196
spec 566 5 2792
spec 16197 112 16198
spec 16175 17 16199
spec 16129 1 16200
mp 374 16201 2792
= 8 534
imp 16203 89
all 16204
imp 16205 89
imp 16206 16084
imp 244 16207
spec 16208 1 2792
mp 244 16209 2792
imp 15529 108
imp 4783 16211
spec 125 1 2792
spec 124 112 16213
spec 16212 379 16214
mp 378 16215 2792
mp 5092 16216 2792
mp 15667 16210 16217
intro 16218
intro 16219
gen 16220
mp 386 16202 16221
= 6016 127
imp 16223 89
all 16224
imp 16225 89
imp 13028 108
imp 14849 16227
spec 124 527 16213
spec 16228 112 16229
* 576 534
s 16231
= 7 16232
imp 16233 89
all 16234
imp 16235 89
* 1 16232
+ 16237 5
= 705 16238
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
imp 16236 16243
imp 16244 89
= 8 705
imp 16246 89
all 16247
imp 16248 89
imp 16245 16249
= 8 794
imp 16251 89
all 16252
imp 16253 89
imp 803 16254
all 16255
= 8 923
imp 16257 89
all 16258
imp 16259 89
imp 15157 16260
all 16261
all 16262
spec 571 527 2792
spec 16263 379 16264
spec 16256 17 16265
spec 16250 1 16266
mp 4201 16267 2792
mp 16206 16230 16268
mp 16226 16269 2792
mp 378 16222 16270
imp 14732 16116
imp 8326 16272
all 16273
all 16274
imp 16275 89
all 16276
imp 16277 89
spec 16276 1 2792
= 5 379
imp 16280 89
= 680 534
imp 16282 89
all 16283
imp 16284 89
= 527 15243
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
imp 15242 16290
imp 16291 89
= 127 15243
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 15242 16297
imp 16298 89
imp 16292 16299
imp 16285 16300
= 379 14702
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
imp 14700 16306
imp 16307 89
imp 16154 16308
imp 1036 16309
all 16310
spec 16311 5 2792
spec 16301 1 16312
mp 698 16313 2792
imp 13929 16292
imp 16285 16315
imp 14756 16154
imp 1036 16317
all 16318
spec 16319 5 2792
spec 16316 1 16320
mp 698 16321 2792
mp 14709 16322 2792
mp 15848 16314 16323
intro 16324
spec 14852 379 14853
spec 14859 379 14860
mp 848 16327 2792
mp 4886 16326 16328
mp 16281 16329 2792
mp 698 16325 16330
mp 15729 2792 16331
intro 16332
* 6 705
s 16334
= 169 16335
imp 16336 89
all 16337
imp 16338 89
* 1 16335
+ 16340 17
= 127 16341
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
imp 16339 16346
imp 16347 89
subst 2949 5 379 2792 2980
* 844 794
s 16350
= 7 16351
imp 16352 89
all 16353
imp 16354 89
* 1 16351
+ 16356 5
= 923 16357
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
imp 16355 16362
imp 16363 89
* 1426 705
s 16365
= 7 16366
imp 16367 89
all 16368
imp 16369 89
* 1 16366
+ 16371 5
= 127 16372
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
imp 16370 16377
imp 16378 89
= 577 16351
imp 16380 89
all 16381
imp 16382 89
+ 16356 127
= 923 16384
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
imp 16383 16389
imp 16390 89
* 1426 923
s 16392
= 966 16393
imp 16394 89
all 16395
imp 16396 89
* 1 16393
+ 16398 379
= 1004 16399
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
imp 16397 16404
imp 16405 89
= 7 16393
imp 16407 89
all 16408
imp 16409 89
+ 16398 5
= 1004 16411
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
imp 16410 16416
imp 16417 89
imp 16418 7145
imp 16406 16419
* 1391 1004
s 16421
= 169 16422
imp 16423 89
all 16424
imp 16425 89
* 1 16422
+ 16427 17
= 956 16428
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
imp 16426 16433
imp 16434 89
= 7 16422
imp 16436 89
all 16437
imp 16438 89
+ 16427 5
= 956 16440
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 16439 16445
imp 16446 89
imp 16447 104
imp 16435 16448
all 16449
* 298 956
s 16451
= 169 16452
imp 16453 89
all 16454
imp 16455 89
* 1 16452
+ 16457 17
= 996 16458
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
imp 16456 16463
imp 16464 89
= 7 16452
imp 16466 89
all 16467
imp 16468 89
+ 16457 5
= 996 16470
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
imp 16469 16475
imp 16476 89
imp 16477 104
imp 16465 16478
all 16479
all 16480
= 1598 477
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
imp 475 16486
imp 16487 89
= 1598 632
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
imp 631 16493
imp 16494 89
imp 16495 104
imp 16488 16496
all 16497
all 16498
all 16499
spec 645 794 2792
spec 16500 705 16501
spec 16481 379 16502
spec 16450 112 16503
spec 16420 1 16504
mp 16391 16505 2792
mp 16364 16506 2792
subst 16379 112 1 16507 2792
intro 16508
* 6 923
s 16510
= 169 16511
imp 16512 89
all 16513
imp 16514 89
* 1 16511
+ 16516 17
= 1004 16517
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 16515 16522
imp 16523 89
subst 12304 379 5 16349 12365
subst 16524 5 379 16525 2792
mp 16364 16509 16526
subst 16348 379 5 16349 16527
mp 15729 2792 16528
intro 16529
mp 16281 16333 16530
intro 16531
dne 16532
intro 16533
intro 16534
gen 16535
gen 16536
mp 16053 16279 16537
intro 16538
intro 16539
mp 16075 2792 2792
intro 16541
intro 16542
mp 16077 2792 16543
intro 16544
dne 16545
mp 16075 16540 16546
intro 16547
mp 16071 2792 2792
intro 16549
intro 16550
mp 16077 2792 16551
intro 16552
dne 16553
mp 16071 16548 16554
intro 16555
mp 16078 16556 2792
mp 16278 2792 16557
intro 16558
gen 16559
mp 16080 16271 16560
intro 16561
dne 16562
mp 16056 2792 16563
intro 16564
gen 16565
mp 16032 16049 16566
intro 16567
dne 16568
mp 16030 2792 16569
intro 16570
gen 16571
mp 15974 16019 16572
intro 16573
dne 16574
intro 16575
= 25 168
imp 16577 89
all 16578
imp 16579 89
imp 186 108
imp 16580 16581
spec 124 193 16213
spec 16582 17 16583
spec 102 1 2792
mp 102 16584 16585
mp 438 16586 2792
mp 279 16576 16587
intro 16588
intro 16589
gen 16590
mp 15994 16018 16591
mp 15977 15981 16592
intro 16593
intro 16594
intro 16595
gen 16596
gen 16597
gen 16598
gen 16599
mp 679 15964 16600
intro 16601
+ 485 5
= 16603 379
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
imp 631 16608
imp 16609 89
+ 485 17
= 16611 379
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
imp 475 16616
imp 16617 89
= 680 16058
imp 16619 89
all 16620
imp 16621 89
* 16058 1
+ 16623 112
= 16624 527
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
imp 16622 16629
imp 16630 89
= 7 16058
imp 16632 89
all 16633
imp 16634 89
+ 16623 5
= 16636 527
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
imp 16635 16641
imp 16642 89
imp 16643 4097
imp 16631 16644
* 16089 1
+ 16646 17
= 16647 534
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 16093 16652
imp 16653 89
= 7 16089
imp 16655 89
all 16656
imp 16657 89
+ 16646 5
= 16659 534
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
imp 16658 16664
imp 16665 89
imp 16666 104
imp 16654 16667
all 16668
= 602 705
imp 16670 89
all 16671
imp 16672 89
imp 16673 89
imp 601 16674
imp 16675 89
= 304 705
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
imp 302 16681
imp 16682 89
imp 16683 104
imp 16676 16684
all 16685
all 16686
spec 621 127 2792
spec 16687 317 16688
spec 16669 5 16689
spec 16645 1 16690
+ 16063 5
= 527 16692
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 16635 16697
imp 16698 89
imp 16699 16643
* 529 1
+ 16701 5
= 16702 534
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
imp 533 16707
imp 16708 89
imp 543 16709
all 16710
= 705 333
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
imp 322 16716
imp 16717 89
= 324 705
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
imp 322 16723
imp 16724 89
imp 16718 16725
all 16726
all 16727
spec 626 127 2792
spec 16728 112 16729
spec 16711 17 16730
spec 16700 5 16731
mp 484 16732 2792
mp 16618 16691 16733
spec 16700 1 16731
mp 639 16735 2792
mp 16610 16734 16736
intro 16737
intro 16738
gen 16739
gen 16740
gen 16741
gen 16742
gen 16743
mp 646 16602 16744
intro 16745
mp 322 2792 2792
intro 16747
intro 16748
mp 339 2792 16749
intro 16750
dne 16751
mp 322 2792 16752
mp 337 2792 2792
intro 16754
intro 16755
mp 339 2792 16756
intro 16757
dne 16758
spec 16613 1 2792
* 443 5
+ 16761 17
= 16762 1
subst 12369 127 333 2792 12508
= 16762 42
= 485 476
spec 66 318 2792
spec 16766 1 16767
refl 324
law 16769
subst 16765 323 332 16768 16770
subst 16763 333 127 16764 16771
mp 325 16760 16772
intro 16773
mp 16615 2792 16774
intro 16775
gen 16776
mp 336 16759 16777
intro 16778
dne 16779
mp 328 16753 16780
intro 16781
intro 16782
gen 16783
gen 16784
gen 16785
gen 16786
mp 627 16746 16787
intro 16788
imp 588 89
all 16790
+ 583 17
= 584 16792
= 12484 15782
imp 16794 7031
spec 12492 17 12493
spec 16795 583 16796
+ 9674 127
= 16798 1
+ 8514 112
+ 9674 112
= 16800 16801
imp 279 4097
imp 121 16803
spec 214 5 2792
spec 16804 1 16805
= 680 578
imp 16807 89
all 16808
imp 16809 89
+ 1824 112
= 16811 527
+ 8514 127
= 16813 527
imp 16814 204
imp 16812 16815
imp 5157 16816
+ 1040 127
= 16818 534
+ 10075 379
= 16820 534
imp 16821 204
imp 16819 16822
imp 5295 16823
all 16824
= 4877 1391
imp 16826 89
all 16827
imp 16828 89
+ 1427 379
= 16830 705
+ 9915 17
= 16832 705
imp 16833 204
imp 16831 16834
imp 16829 16835
all 16836
all 16837
+ 1392 112
= 16839 794
* 1391 1
+ 16841 17
= 16842 794
imp 16843 204
imp 16840 16844
imp 6241 16845
all 16846
all 16847
all 16848
= 584 923
= 587 923
imp 16851 204
imp 16850 16852
imp 582 16853
all 16854
all 16855
all 16856
all 16857
spec 596 379 2792
spec 16858 127 16859
spec 16849 17 16860
spec 16838 112 16861
spec 16825 1 16862
spec 16817 5 16863
mp 16810 16864 2792
mp 588 16865 2792
mp 585 16866 2792
mp 108 16806 16867
= 16798 527
= 16800 527
imp 16870 279
imp 16869 16871
imp 5849 16872
+ 1040 379
= 16874 534
+ 10075 127
= 16876 534
imp 16877 204
imp 16875 16878
imp 5979 16879
all 16880
+ 1427 527
= 16882 705
imp 16883 16834
imp 6138 16884
all 16885
all 16886
spec 16849 112 16860
spec 16887 17 16888
spec 16881 5 16889
spec 16873 1 16890
mp 582 16891 2792
mp 585 16892 2792
mp 588 16893 2792
mp 204 16868 16894
subst 2949 5 1 16895 2980
subst 1366 1 5 16896 2991
refl 16792
law 16898
subst 16802 5 1 16897 16899
= 1 16811
refl 587
law 16902
subst 16901 587 379 2792 16903
subst 12353 587 16792 16900 16904
subst 16799 379 16792 16905 2792
mp 16793 16797 16906
mp 5671 2792 16907
intro 16908
gen 16909
mp 16791 2792 16910
intro 16911
dne 16912
mp 37 2792 16913
intro 16914
gen 16915
mp 605 2792 16916
intro 16917
dne 16918
intro 16919
mp 613 2792 2792
intro 16921
intro 16922
mp 615 2792 16923
intro 16924
dne 16925
mp 613 16920 16926
intro 16927
mp 302 2792 2792
intro 16929
intro 16930
mp 615 2792 16931
intro 16932
dne 16933
mp 302 16928 16934
intro 16935
mp 616 16936 2792
intro 16937
mp 606 2792 2792
intro 16939
intro 16940
mp 608 2792 16941
intro 16942
dne 16943
mp 606 16938 16944
intro 16945
mp 601 2792 2792
intro 16947
intro 16948
mp 608 2792 16949
intro 16950
dne 16951
mp 601 16946 16952
intro 16953
mp 609 16954 2792
intro 16955
intro 16956
gen 16957
gen 16958
gen 16959
gen 16960
mp 622 16789 16961
intro 16962
s 16798
+ 16964 1
= 16965 16798
imp 16966 89
all 16967
imp 16968 89
spec 181 584 2792
+ 16811 1
= 16971 16798
imp 16972 89
all 16973
imp 16974 89
= 16965 16811
imp 16976 89
all 16977
imp 16978 89
+ 9677 379
s 16980
+ 16981 1
+ 9673 127
= 16982 16983
imp 16984 89
all 16985
imp 16986 89
+ 16983 1
= 16988 5
imp 16989 89
all 16990
imp 16991 89
= 16982 5
imp 16993 89
all 16994
imp 16995 89
imp 16992 16996
imp 16987 16997
* 1426 127
+ 16999 527
s 17000
+ 17001 1
= 17002 17
imp 17003 89
all 17004
imp 17005 89
= 17002 5
imp 17007 89
all 17008
imp 17009 89
imp 108 17010
imp 17006 17011
all 17012
s 584
spec 125 17014 2792
spec 17013 587 17015
spec 16998 584 17016
+ 9674 578
+ 17018 1
= 17019 16811
imp 17020 89
all 17021
imp 17022 89
= 16965 17018
imp 17024 89
all 17025
imp 17026 89
+ 9677 844
= 16982 17028
imp 17029 89
all 17030
imp 17031 89
+ 17028 1
= 17033 5
imp 17034 89
all 17035
imp 17036 89
imp 17037 16996
imp 17032 17038
+ 583 576
spec 17013 17040 17015
spec 17039 587 17041
+ 9674 576
+ 17043 1
= 17044 17018
imp 17045 89
all 17046
imp 17047 89
= 16965 17043
imp 17049 89
all 17050
imp 17051 89
+ 9677 578
= 16982 17053
imp 17054 89
all 17055
imp 17056 89
+ 17053 1
= 17058 5
imp 17059 89
all 17060
imp 17061 89
imp 17062 16996
imp 17057 17063
+ 583 298
spec 17013 17065 17015
spec 17064 17040 17066
= 17014 17065
= 16964 1
imp 17069 16996
spec 110 17014 2792
spec 17070 17065 17071
= 1 17043
addS 583 112
law 17074
refl 17065
law 17076
subst 17073 17065 17014 17075 17077
mp 17068 17072 17078
mp 17052 17067 17079
+ 9674 1
= 17081 9674
imp 17082 89
all 17083
imp 17084 89
+ 9677 1
= 17086 9677
imp 17087 89
all 17088
imp 17089 89
+ 9677 5
= 17058 17091
imp 17092 89
all 17093
imp 17094 89
imp 5687 17095
imp 17090 17096
+ 16999 1
= 17098 16999
imp 17099 89
all 17100
imp 17101 89
+ 16999 17
+ 17103 1
+ 16999 5
= 17104 17105
imp 17106 89
all 17107
imp 17108 89
imp 108 17109
imp 17102 17110
all 17111
+ 14987 1
= 17113 112
imp 17114 89
all 17115
imp 17116 89
+ 14987 17
+ 17118 1
= 17119 135
imp 17120 89
all 17121
imp 17122 89
imp 108 17123
imp 17117 17124
all 17125
all 17126
spec 144 583 2792
spec 17127 583 17128
spec 17112 298 17129
spec 17097 576 17130
spec 92 583 2792
mp 17085 17131 17132
mp 582 17133 2792
mp 17048 17080 17134
mp 17027 17042 17135
+ 1824 1
= 17137 16811
imp 17138 89
all 17139
imp 17140 89
= 17019 1824
imp 17142 89
all 17143
imp 17144 89
= 17033 9673
imp 17146 89
all 17147
imp 17148 89
+ 9673 1
= 17150 5
imp 17151 89
all 17152
imp 17153 89
imp 17154 17037
imp 17149 17155
+ 16999 1426
+ 17157 1
= 17158 17
imp 17159 89
all 17160
imp 17161 89
= 17158 5
imp 17163 89
all 17164
imp 17165 89
imp 108 17166
imp 17162 17167
all 17168
spec 125 17040 2792
spec 17169 586 17170
spec 17156 587 17171
* 578 168
+ 17173 1
= 17174 1824
imp 17175 89
all 17176
imp 17177 89
= 17019 17173
imp 17179 89
all 17180
imp 17181 89
* 844 298
= 17033 17183
imp 17184 89
all 17185
imp 17186 89
+ 17183 1
= 17188 5
imp 17189 89
all 17190
imp 17191 89
imp 17192 17037
imp 17187 17193
* 576 6
spec 17169 17195 17170
spec 17194 586 17196
= 17040 17195
= 17018 1
imp 17199 17037
spec 110 17040 2792
spec 17200 17195 17201
= 1 17173
mulS 576 5
law 17204
refl 17195
law 17206
subst 17203 17195 17040 17205 17207
mp 17198 17202 17208
mp 17182 17197 17209
= 17188 1040
imp 17211 89
all 17212
imp 17213 89
imp 13032 17214
imp 13195 17215
= 1549 1426
imp 17217 89
all 17218
imp 17219 89
+ 8517 1
= 17221 1427
imp 17222 89
all 17223
imp 17224 89
imp 108 17225
imp 17220 17226
all 17227
* 1391 17
+ 17229 1
= 17230 148
imp 17231 89
all 17232
imp 17233 89
imp 108 17234
imp 5363 17235
all 17236
all 17237
spec 157 576 2792
spec 17238 576 17239
spec 17228 6 17240
spec 17216 1 17241
mp 13191 17242 13229
mp 186 17243 2792
mp 17178 17210 17244
mp 17145 17172 17245
= 587 587
spec 17139 17 2792
mp 17247 17248 16903
intro 17249
mp 17141 17246 17250
mp 17023 17136 17251
mp 16979 17017 17252
= 587 584
= 16811 1
imp 17255 16992
spec 110 587 2792
spec 17256 584 17257
= 1 16798
refl 584
law 17260
subst 17259 584 379 2792 17261
subst 17255 379 584 17262 2792
mp 17254 17258 17263
mp 16975 17253 17264
mp 16969 16970 17265
intro 17266
mp 186 17267 13412
intro 17268
dne 17269
intro 17270
intro 17271
intro 17272
gen 17273
gen 17274
gen 17275
gen 17276
gen 17277
gen 17278
mp 597 16963 17279
intro 17280
imp 1366 89
spec 210 1 2792
spec 209 5 17283
imp 287 279
spec 206 5 2792
spec 17285 1 17286
mp 200 17287 2792
mp 204 17284 17288
imp 4097 121
spec 110 5 2792
spec 17290 1 17291
subst 1366 1 5 2792 2991
mp 104 17292 17293
mp 108 2792 17294
intro 17295
mp 17282 17289 17296
intro 17297
gen 17298
gen 17299
mp 575 17281 17300
intro 17301
+ 5 332
= 17303 127
spec 4781 332 2792
* 5 443
+ 17 17306
= 17307 1
= 25 42
spec 15 5 2792
spec 17309 332 17310
subst 17308 333 127 16764 17311
mp 17304 17305 17312
intro 17313
mp 4783 2792 17314
intro 17315
gen 17316
mp 336 16759 17317
intro 17318
dne 17319
intro 17320
gen 17321
gen 17322
gen 17323
gen 17324
mp 572 17302 17325
intro 17326
* 6 379
s 17328
* 17329 1
* 16058 17
s 17331
= 17330 17332
imp 17333 89
all 17334
imp 17335 89
imp 6515 17336
all 17337
imp 17338 89
all 17339
imp 204 383
imp 244 17341
all 17342
* 6 527
s 17344
* 17345 1
* 4176 17
s 17347
= 17346 17348
imp 17349 89
all 17350
imp 17351 89
imp 438 17352
all 17353
imp 17354 89
all 17355
imp 17356 89
imp 17343 17357
imp 374 17358
spec 457 17 2792
spec 17359 5 17360
mp 508 17361 2792
mp 515 17362 2792
+ 16063 112
= 5 17364
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 16622 17369
imp 17370 89
imp 714 15729
imp 698 17372
all 17373
all 17374
imp 17375 89
imp 17371 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
s 16761
* 442 379
+ 17383 17
* 17382 17384
+ 379 17385
= 17386 477
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
imp 475 17391
imp 17392 89
* 16089 112
s 17394
* 16088 534
+ 17396 127
* 17395 17397
+ 534 17398
= 17399 536
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
imp 533 17404
imp 17405 89
imp 543 17406
imp 526 17407
all 17408
all 17409
imp 17410 89
imp 17393 17411
imp 17412 89
s 323
* 317 127
+ 17415 5
* 17414 17416
+ 127 17417
spec 17379 17418 2792
= 25 442
imp 17420 89
all 17421
imp 17422 89
imp 121 14858
spec 175 5 2792
spec 17424 317 17425
= 128 442
imp 17427 89
all 17428
imp 17429 89
imp 15529 121
imp 3970 17431
= 128 17
imp 17433 89
all 17434
imp 17435 89
imp 108 650
imp 17436 17437
all 17438
spec 125 5 2792
spec 17439 112 17440
spec 17432 317 17441
mp 4750 17442 2792
+ 2511 1
= 17444 442
imp 17445 89
all 17446
imp 17447 89
= 128 2511
imp 17449 89
all 17450
imp 17451 89
= 940 3594
imp 17453 89
all 17454
imp 17455 89
+ 3594 1
= 17457 5
imp 17458 89
all 17459
imp 17460 89
imp 17461 15529
imp 17456 17462
= 1556 17
imp 17464 89
all 17465
imp 17466 89
imp 108 15536
imp 17467 17468
all 17469
spec 125 112 2792
spec 17470 1199 17471
spec 17463 317 17472
= 112 1199
imp 7145 15529
spec 110 112 2792
spec 17475 1199 17476
= 1 2511
spec 56 112 2792
refl 1199
law 17480
subst 17478 1199 112 17479 17481
mp 17474 17477 17482
mp 17452 17473 17483
= 17457 583
imp 17485 89
all 17486
imp 17487 89
imp 15529 17488
imp 8376 17489
= 231 578
imp 17491 89
all 17492
imp 17493 89
+ 890 1
= 17495 1824
imp 17496 89
all 17497
imp 17498 89
imp 108 17499
imp 17494 17500
all 17501
= 17495 148
imp 17503 89
all 17504
imp 17505 89
imp 108 17506
imp 508 17507
all 17508
all 17509
spec 157 51 2792
spec 17510 168 17511
spec 17502 112 17512
spec 17490 112 17513
mp 8372 17514 8385
spec 92 112 2792
mp 3911 17515 17516
mp 17448 17484 17517
mp 17430 17443 17518
mp 17423 17426 17519
mp 475 2792 17520
* 1 17416
+ 17522 127
* 17523 318
+ 17524 5
= 17418 17525
spec 17388 17523 2792
s 485
* 17528 17384
+ 379 17529
* 1 17384
+ 17531 379
* 17532 443
+ 17533 17
= 17530 17534
s 16623
* 16057 527
+ 17537 5
* 17536 17538
+ 527 17539
* 1 17538
+ 17541 527
* 17542 16058
+ 17543 5
= 17540 17544
all 17545
s 16646
* 16088 17
+ 17548 5
* 17547 17549
+ 17 17550
* 1 17549
+ 17552 17
* 17553 16089
+ 17554 5
= 17551 17555
all 17556
all 17557
spec 470 317 2792
spec 17558 127 17559
spec 17546 5 17560
spec 17535 1 17561
mp 17526 17527 17562
intro 17563
mp 17390 17521 17564
intro 17565
mp 17393 2792 17566
= 16701 17398
imp 17568 89
all 17569
imp 17570 89
* 3130 1
= 17572 5
imp 17573 89
all 17574
imp 17575 89
+ 705 5
= 17577 3136
imp 17578 89
all 17579
imp 17580 89
imp 17581 89
imp 3134 17582
imp 17583 89
imp 17576 17584
imp 3143 17585
+ 17537 112
* 17332 17587
= 169 15166
imp 17589 89
all 17590
imp 17591 89
+ 15171 17
= 794 17593
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
imp 17592 17598
imp 17599 89
* 15166 1
= 17601 5
imp 17602 89
all 17603
imp 17604 89
+ 794 5
= 17606 17593
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
imp 17592 17611
imp 17612 89
imp 17605 17613
imp 17600 17614
all 17615
= 169 15856
imp 17617 89
all 17618
imp 17619 89
+ 15861 17
= 923 17621
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
imp 17620 17626
imp 17627 89
* 15856 1
= 17629 5
imp 17630 89
all 17631
imp 17632 89
+ 923 5
= 17634 17621
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
imp 17620 17639
imp 17640 89
imp 17633 17641
imp 17628 17642
all 17643
all 17644
= 1004 477
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
imp 475 17650
imp 17651 89
+ 1004 5
= 17653 477
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 475 17658
imp 17659 89
imp 489 17660
imp 17652 17661
all 17662
all 17663
all 17664
spec 503 527 2792
spec 17665 379 17666
spec 17645 5 17667
spec 17616 1 17668
spec 17586 17588 17669
mp 543 17670 2792
= 16701 17395
imp 17672 89
all 17673
imp 17674 89
* 844 534
s 17676
* 17677 127
s 17678
= 17572 17679
imp 17680 89
all 17681
imp 17682 89
* 17679 5
= 17572 17684
imp 17685 89
all 17686
imp 17687 89
imp 17683 17688
= 17601 17
imp 17690 89
all 17691
imp 17692 89
= 17601 69
imp 17694 89
all 17695
imp 17696 89
imp 17693 17697
all 17698
spec 264 17329 2792
spec 17699 17332 17700
spec 17689 17587 17701
= 7 527
imp 17703 89
all 17704
imp 17705 89
* 6 534
s 17707
* 17708 1
= 17709 17679
imp 17710 89
all 17711
imp 17712 89
imp 17706 17713
spec 17714 5 2792
mp 526 17715 2792
mp 17675 17702 17716
mp 17571 17671 17717
intro 17718
intro 17719
gen 17720
gen 17721
mp 17410 17567 17722
intro 17723
mp 17413 17419 17724
intro 17725
mp 17381 2792 17726
intro 17727
gen 17728
mp 17340 17363 17729
intro 17730
dne 17731
intro 17732
intro 17733
intro 17734
gen 17735
gen 17736
gen 17737
gen 17738
mp 567 17327 17739
intro 17740
mp 475 2792 2792
intro 17742
intro 17743
mp 483 2792 17744
intro 17745
dne 17746
mp 475 2792 17747
mp 481 2792 2792
intro 17749
intro 17750
mp 483 2792 17751
intro 17752
dne 17753
+ 527 17
= 17755 17364
imp 17756 89
all 17757
imp 17758 89
= 16623 17
imp 17760 89
all 17761
+ 16094 127
= 1915 17763
imp 17764 89
all 17765
imp 17766 89
* 8 16058
+ 17768 112
= 17755 17769
spec 17765 8 2792
* 18 16089
+ 17772 127
= 15782 17773
* 5 16058
+ 17775 112
subst 12191 527 17776 2792 12300
* 17 16089
+ 17778 127
+ 17779 1
= 17780 17773
* 16089 5
= 1 17782
refl 16623
law 17784
subst 17783 16623 17 2792 17785
subst 5698 17 16623 17786 5700
+ 17779 17782
= 17788 1
* 1 10344
+ 7171 112
+ 10345 17791
+ 5 17792
+ 10873 17793
+ 17790 17794
+ 1 17795
= 1 17773
= 17773 1
+ 10345 7171
+ 5 17799
+ 10873 17800
+ 17790 17801
+ 1 17802
+ 17803 112
+ 10365 7173
+ 17 17805
+ 8201 17806
+ 11581 17807
+ 5 17808
+ 17809 127
= 17810 1
+ 17802 112
+ 1 17812
+ 17808 127
+ 5 17814
= 17815 8
= 17814 1
+ 17801 112
+ 17790 17818
+ 17807 127
+ 11581 17820
+ 11581 1
= 17821 17822
= 17820 1
+ 17800 112
+ 10873 17825
+ 17806 127
+ 8201 17827
+ 8201 1
= 17828 17829
= 17827 1
+ 17799 112
+ 5 17832
+ 17805 127
+ 17 17834
= 17835 25
+ 17805 1
+ 7173 1
+ 10365 17838
= 17837 17839
+ 10502 5
+ 17841 1
+ 10502 8
= 17842 17843
all 17844
spec 23 10345 2792
spec 17845 7171 17846
spec 17840 112 17847
refl 17833
law 17849
subst 17836 17832 17792 17848 17850
+ 17806 1
+ 17 17837
= 17852 17853
+ 112 8
= 159 17855
all 17856
spec 23 5 2792
spec 17857 17799 17858
spec 17854 112 17859
subst 17831 17833 17793 17851 17860
refl 17826
law 17862
subst 17830 17825 17793 17861 17863
+ 17807 1
+ 8201 17852
= 17865 17866
+ 8203 5
+ 17868 1
+ 8203 8
= 17869 17870
all 17871
spec 23 10873 2792
spec 17872 17800 17873
spec 17867 112 17874
subst 17824 17826 17794 17864 17875
refl 17819
law 17877
subst 17823 17818 17794 17876 17878
+ 17808 1
+ 11581 17865
= 17880 17881
+ 11588 5
+ 17883 1
+ 11588 8
= 17884 17885
all 17886
spec 23 17790 2792
spec 17887 17801 17888
spec 17882 112 17889
subst 17817 17819 17795 17879 17890
refl 17813
law 17892
subst 17816 17812 17795 17891 17893
+ 17809 1
+ 5 17880
= 17895 17896
spec 23 1 2792
spec 22 17802 17898
spec 17897 112 17899
subst 17811 17813 17796 17894 17900
= 17773 12484
= 17772 1
+ 10344 379
+ 51 17904
* 13 17905
+ 5 17
+ 10336 527
+ 51 17908
* 17907 17909
= 17910 1
+ 17790 10873
+ 1 17912
+ 17913 17800
+ 11581 8201
+ 5 17915
+ 17916 17806
= 17917 1
+ 17912 17800
+ 1 17919
+ 17915 17806
+ 5 17921
= 17922 8
+ 17915 1
+ 11581 17829
= 17924 17925
spec 17887 10873 17888
spec 17926 17800 17927
refl 17920
law 17929
subst 17923 17919 17802 17928 17930
+ 17916 1
+ 5 17924
= 17932 17933
spec 22 17912 17898
spec 17934 17800 17935
subst 17918 17920 17803 17931 17936
* 1 17905
* 5 17905
+ 17938 17939
* 5 17909
* 17 17909
+ 17941 17942
= 17943 1
+ 17913 17939
+ 17916 17942
= 17946 17932
= 17942 1
* 5 17904
+ 2943 17949
* 17 17908
+ 3038 17951
= 17952 1
+ 5 17949
+ 17 17951
= 17955 25
+ 10336 1
* 17 17957
+ 10365 70
= 17958 17959
spec 11529 10344 11530
spec 17960 379 17961
refl 17954
law 17963
subst 17956 17949 17799 17962 17964
+ 1 17951
= 17952 17966
spec 53 5 2792
refl 17950
law 17969
subst 17967 2943 5 17968 17970
subst 17953 17954 17800 17965 17971
* 17 231
+ 3038 70
= 17973 17974
spec 11529 51 11530
spec 17975 17904 17976
subst 17948 17950 17800 17972 17977
refl 17945
law 17979
subst 17947 17939 17800 17978 17980
+ 1 17942
= 17943 17982
= 17941 1
* 1 17904
+ 52 17985
* 5 17908
+ 2943 17987
= 17988 1
+ 1 17985
+ 5 17987
= 17991 8
* 5 17957
+ 11581 59
= 17993 17994
spec 74 1 2792
spec 73 10344 17996
spec 17995 379 17997
refl 17990
law 17999
subst 17992 17985 17912 17998 18000
+ 1 17987
= 17988 18002
refl 17986
law 18004
subst 18003 52 1 6988 18005
subst 17989 17990 17913 18001 18006
* 5 231
+ 2943 59
= 18008 18009
spec 73 51 17996
spec 18010 17904 18011
subst 17984 17986 17913 18007 18012
refl 17940
law 18014
subst 17983 17938 17913 18013 18015
subst 17944 17945 17914 17981 18016
* 17907 1
+ 59 70
= 18018 18019
spec 80 1 2792
spec 79 5 18021
spec 18020 17905 18022
subst 17911 17940 17914 18017 18023
subst 17911 17914 17803 17937 18024
* 13 16058
* 17907 16089
= 18027 18018
= 16089 1
+ 17904 51
+ 17908 51
= 18031 1
+ 10344 9472
+ 10336 231
+ 51 17957
= 18034 18035
+ 10367 8
+ 10367 1
+ 5 18038
= 18037 18039
all 18040
spec 34 10344 2792
spec 18041 51 18042
spec 18036 379 18043
+ 10344 9501
+ 10336 9367
= 18046 17957
refl 18045
law 18048
subst 18047 9501 9472 9504 18049
+ 17908 1
+ 10336 1556
= 18051 18052
+ 10367 5
+ 18054 1
= 18055 18037
all 18056
spec 23 10344 2792
spec 18057 379 18058
spec 18053 51 18059
subst 18032 18045 18033 18050 18060
subst 18032 18033 17905 18044 18061
s 17904
= 1 18031
+ 17904 0
s 18065
+ 17908 0
s 18067
= 18068 193
add0 17904
law 18070
refl 18066
law 18072
subst 18069 18065 17904 18071 18073
addS 17904 0
law 18075
subst 18032 18066 18063 18074 18076
refl 18030
law 18078
subst 18064 18030 18063 18077 18079
= 16089 193
= 16088 1
+ 51 127
* 18083 379
* 9472 527
= 18085 1
+ 379 10344
spec 9502 10344 9503
+ 3594 10344
+ 3199 10336
+ 1 10336
= 18090 18091
spec 56 379 2792
refl 18089
law 18094
subst 18092 3594 379 18093 18095
= 11536 11538
spec 9761 127 9762
spec 18097 379 18098
subst 18086 18089 18087 18096 18099
subst 18086 18087 17904 18088 18100
= 16088 7164
= 578 1
+ 127 51
spec 11990 51 11991
= 1 9501
= 9501 1
s 6813
= 9508 193
add0 127
law 18110
refl 18108
law 18112
subst 18109 6813 127 18111 18113
addS 127 0
law 18115
subst 18107 18108 576 18114 18116
refl 18104
law 18118
subst 18106 18104 576 18117 18119
subst 18103 18104 18083 18105 18120
refl 16057
law 18122
subst 18102 576 18083 18121 18123
subst 18082 18084 17904 18101 18124
refl 16058
law 18126
subst 18081 16057 17904 18125 18127
subst 18029 18063 18030 18080 18128
subst 18029 18030 17905 18062 18129
refl 18026
law 18131
subst 18028 16058 17905 18130 18132
= 17772 16094
spec 17309 1 17310
refl 17768
law 18136
subst 18134 8 13 18135 18137
subst 17903 18026 17906 18133 18138
subst 17903 17906 17803 18025 18139
refl 17769
law 18141
subst 17902 17768 17803 18140 18142
subst 17798 17804 17796 17901 18143
subst 17797 17769 17796 18144 18142
+ 17793 17913
+ 7173 127
+ 10365 18147
+ 17 18148
+ 18149 17916
= 18150 1
+ 10873 17792
+ 17790 18152
+ 1 18153
+ 5 18154
+ 8201 18148
+ 11581 18156
+ 5 18157
+ 17 18158
= 18159 1
+ 5 18153
+ 1 18161
+ 17 18157
+ 5 18163
= 18164 8
= 18163 1
+ 5 18152
+ 17790 18167
+ 17 18156
+ 11581 18169
= 18170 17822
+ 17 17829
+ 8201 25
= 18172 18173
+ 5 113
= 17855 18175
all 18176
spec 34 5 2792
spec 18177 10873 18178
spec 18174 17792 18179
refl 18168
law 18181
subst 18171 18167 17794 18180 18182
+ 17 17822
+ 11581 25
= 18184 18185
spec 18177 17790 18178
spec 18186 18152 18187
subst 18166 18168 17795 18183 18188
refl 18162
law 18190
subst 18165 18161 17795 18189 18191
spec 18177 1 18178
spec 32 18153 18193
subst 18160 18162 17796 18192 18194
+ 17792 17913
+ 5 18196
+ 18148 17916
+ 17 18198
= 18199 25
= 18198 1
+ 10873 17791
+ 17790 18202
+ 1 18203
+ 10345 18204
+ 8201 18147
+ 11581 18206
+ 5 18207
+ 10365 18208
= 18209 1
+ 10345 18203
+ 1 18211
+ 10365 18207
+ 5 18213
= 18214 8
= 18213 1
+ 10345 18202
+ 17790 18217
+ 10365 18206
+ 11581 18219
= 18220 17822
+ 10365 17829
+ 10365 1
+ 8201 18223
= 18222 18224
+ 10502 1
+ 5 18226
= 17843 18227
all 18228
spec 34 10345 2792
spec 18229 10873 18230
spec 18225 17791 18231
refl 18218
law 18233
subst 18221 18217 18152 18232 18234
+ 10365 17822
+ 11581 18223
= 18236 18237
spec 18229 17790 18230
spec 18238 18202 18239
subst 18216 18218 18153 18235 18240
refl 18212
law 18242
subst 18215 18211 18153 18241 18243
+ 10365 8
+ 5 18223
= 18245 18246
spec 18229 1 18230
spec 18247 18203 18248
subst 18210 18212 18154 18244 18249
+ 17791 17913
+ 10345 18251
+ 18147 17916
+ 10365 18253
= 18254 18223
= 18253 1
+ 10873 112
+ 17790 18257
+ 1 18258
+ 7171 18259
+ 8201 127
+ 11581 18261
+ 5 18262
+ 7173 18263
= 18264 1
+ 7171 18258
+ 1 18266
+ 7173 18262
+ 5 18268
= 18269 8
= 18268 1
+ 7171 18257
+ 17790 18272
+ 7173 18261
+ 11581 18274
= 18275 17822
+ 7173 17829
+ 8201 17838
= 18277 18278
+ 9790 8
+ 5 9806
= 18280 18281
all 18282
spec 34 7171 2792
spec 18283 10873 18284
spec 18279 112 18285
refl 18273
law 18287
subst 18276 18272 18202 18286 18288
+ 7173 17822
+ 11581 17838
= 18290 18291
spec 18283 17790 18284
spec 18292 18257 18293
subst 18271 18273 18203 18289 18294
refl 18267
law 18296
subst 18270 18266 18203 18295 18297
+ 7173 8
+ 5 17838
= 18299 18300
spec 18283 1 18284
spec 18301 18258 18302
subst 18265 18267 18204 18298 18303
+ 112 17913
+ 7171 18305
+ 127 17916
+ 7173 18307
= 18308 17838
= 18307 1
+ 112 17912
+ 1 18311
+ 127 17915
+ 5 18313
= 18314 8
= 18313 1
+ 112 10873
+ 17790 18317
+ 127 8201
+ 11581 18319
= 18320 17822
= 128 12484
spec 15 112 2792
spec 18322 10873 18323
refl 18318
law 18325
subst 18321 18317 18257 18324 18326
+ 127 17822
+ 11581 128
= 18328 18329
+ 379 8
+ 5 940
= 18331 18332
all 18333
spec 34 112 2792
spec 18334 17790 18335
spec 18330 10873 18336
subst 18316 18318 18258 18327 18337
refl 18312
law 18339
subst 18315 18311 18258 18338 18340
+ 5 128
= 9834 18342
spec 18334 1 18335
spec 18343 17912 18344
subst 18310 18312 18259 18341 18345
refl 18306
law 18347
subst 18309 18305 18259 18346 18348
+ 18147 1
+ 7173 128
= 18350 18351
+ 9790 5
+ 18353 1
= 18354 18280
all 18355
spec 23 7171 2792
spec 18356 112 18357
spec 18352 17913 18358
subst 18256 18306 18260 18349 18359
subst 18256 18260 18204 18304 18360
refl 18252
law 18362
subst 18255 18251 18204 18361 18363
+ 18148 1
+ 10365 18350
= 18365 18366
spec 17845 17791 17846
spec 18367 17913 18368
subst 18201 18252 18205 18364 18369
subst 18201 18205 18154 18250 18370
refl 18197
law 18372
subst 18200 18196 18154 18371 18373
+ 18149 1
+ 17 18365
= 18375 18376
spec 17857 17792 17858
spec 18377 17913 18378
subst 18151 18197 18155 18374 18379
subst 18151 18155 17796 18195 18380
+ 17793 16623
+ 18149 17782
= 18383 18375
= 17782 1
* 17905 1
* 17909 5
= 18387 1
* 17904 1
+ 55 18389
* 17908 5
+ 734 18391
= 18392 1
+ 1 18389
+ 5 18391
= 18395 8
= 18391 1
* 10344 1
+ 18398 10881
* 10336 5
+ 18400 8209
= 18401 1
+ 17790 10881
+ 11581 8209
= 18404 17822
refl 18403
law 18406
subst 18405 10881 10873 10886 18407
= 18401 11545
= 18400 1
* 127 10873
* 379 8201
= 18412 1
* 10922 379
* 7171 1
* 5 10881
= 18415 18416
spec 85 127 10878
spec 18417 379 18418
* 10844 379
* 7184 527
= 18421 7164
= 10881 10873
spec 66 127 2792
spec 18423 1 18424
refl 18420
law 18426
subst 18422 10844 10922 18425 18427
= 1 18421
spec 11260 1 11261
spec 10828 379 18430
subst 18429 18420 18411 18431 18427
subst 18413 18420 18414 18428 18432
subst 18413 18414 17790 18419 18433
* 127 10881
* 379 8209
= 18436 10881
refl 18435
law 18438
subst 18437 10881 10873 10886 18439
spec 11755 1 11756
subst 18410 18435 18411 18440 18441
subst 18410 18411 17790 18434 18442
refl 18399
law 18444
subst 18409 18398 17790 18443 18445
subst 18402 18403 17912 18408 18446
* 17908 1
+ 11753 7137
= 18448 18449
* 18054 1
+ 11779 59
= 18451 18452
all 18453
spec 80 10344 2792
spec 18454 379 18455
spec 18450 1 18456
subst 18397 18399 17912 18447 18457
refl 18394
law 18459
subst 18396 18389 17912 18458 18460
+ 1 18391
= 18392 18462
refl 18390
law 18464
subst 18463 55 1 11547 18465
subst 18393 18394 17913 18461 18466
* 17909 1
+ 55 18448
= 18468 18469
spec 9761 17904 9762
spec 18470 1 18471
subst 18388 18390 17913 18467 18472
= 17782 64
subst 18474 16058 17905 18130 17785
subst 18385 18386 17913 18473 18475
refl 18382
law 18477
subst 18384 16623 17913 18476 18478
+ 1 17782
= 17788 18480
= 17779 1
= 17779 12484
= 17778 1
= 17778 70
refl 17775
law 18486
subst 18485 16058 17905 18130 18487
subst 18484 17939 17800 17978 18488
refl 17776
law 18490
subst 18483 17775 17800 18489 18491
subst 18482 17825 17793 17861 18492
+ 17776 16623
refl 18494
law 18495
subst 18481 17776 17793 18493 18496
subst 17789 18382 18146 18479 18497
subst 17789 18146 17796 18381 18498
subst 17789 17796 17769 18145 18499
subst 17781 16623 17 17787 18500
subst 17774 17776 527 17777 18501
mp 17770 17771 18502
intro 18503
mp 17767 2792 18504
intro 18505
gen 18506
mp 17762 2792 18507
intro 18508
dne 18509
mp 17759 2792 18510
intro 18511
gen 18512
mp 480 17754 18513
intro 18514
dne 18515
mp 494 17748 18516
intro 18517
intro 18518
intro 18519
gen 18520
gen 18521
gen 18522
gen 18523
gen 18524
mp 504 17741 18525
intro 18526
+ 12184 17
* 681 18528
+ 112 18529
= 18530 1
* 1 7156
* 112 112
* 17 18533
* 1 18534
+ 17 7156
+ 5 18536
+ 18535 18537
+ 18532 18538
+ 10332 18539
+ 64 18540
* 5 18528
+ 18542 112
* 18543 576
+ 18544 17
= 1 18545
= 18545 1
+ 18535 18536
+ 18532 18548
+ 10332 18549
+ 64 18550
+ 18551 5
* 112 127
* 5 18553
* 127 127
* 112 18555
* 5 18556
+ 112 18553
+ 18557 18558
+ 18554 18559
+ 10378 18560
+ 7154 18561
+ 18562 17
= 18563 1
+ 18550 5
+ 64 18565
+ 18561 17
+ 7154 18567
= 18568 11097
= 18567 1
+ 18549 5
+ 10332 18571
+ 18560 17
+ 10378 18573
= 18574 10407
= 18573 1
+ 18548 5
+ 18532 18577
+ 18559 17
+ 18554 18579
+ 18554 1
= 18580 18581
= 18579 1
+ 18536 5
+ 18535 18584
+ 18558 17
+ 18557 18586
+ 18557 1
= 18587 18588
= 18586 1
+ 5 7156
+ 17 18591
+ 112 25
+ 17 113
= 18593 18594
all 18343
spec 34 17 2792
spec 18596 5 18597
spec 18595 7156 18598
+ 17 11075
+ 18553 17
+ 112 18601
= 18602 113
+ 18553 1
+ 1 18553
= 18604 18605
spec 15 7156 2792
spec 18606 5 18607
refl 18600
law 18609
subst 18603 11075 18591 18608 18610
+ 18558 1
+ 112 18604
= 18612 18613
spec 9836 7156 9837
spec 18614 5 18615
subst 18590 18600 18592 18611 18616
subst 18590 18592 18537 18599 18617
refl 18585
law 18619
subst 18589 18584 18537 18618 18620
+ 18559 1
+ 18557 18612
= 18622 18623
* 379 379
* 127 18625
* 17 18626
+ 18627 5
+ 18628 1
+ 18627 8
= 18629 18630
all 18631
spec 23 18535 2792
spec 18632 18536 18633
spec 18624 5 18634
subst 18583 18585 18538 18621 18635
refl 18578
law 18637
subst 18582 18577 18538 18636 18638
+ 18560 1
+ 18554 18622
= 18640 18641
* 17 10344
+ 18643 5
+ 18644 1
+ 18643 8
= 18645 18646
all 18647
spec 23 18532 2792
spec 18648 18548 18649
spec 18642 5 18650
subst 18576 18578 18539 18639 18651
refl 18572
law 18653
subst 18575 18571 18539 18652 18654
+ 18561 1
+ 10378 18640
= 18656 18657
spec 10783 18549 10784
spec 18658 5 18659
subst 18570 18572 18540 18655 18660
refl 18566
law 18662
subst 18569 18565 18540 18661 18663
+ 18562 1
+ 7154 18656
= 18665 18666
spec 12010 18550 12011
spec 18667 5 18668
subst 18564 18566 18541 18664 18669
= 18545 42
= 18544 1
+ 18532 17
+ 64 18673
* 18674 2888
+ 18554 112
+ 7154 18676
* 18677 18083
= 18678 1
+ 64 10332
+ 18680 18549
+ 7154 10378
+ 18682 1
+ 7154 10407
= 18683 18684
spec 12010 10332 12011
spec 18685 18549 18686
* 64 2888
* 18673 2888
+ 18688 18689
* 7154 18083
* 18676 18083
+ 18691 18692
= 18693 1
+ 18680 18689
+ 18682 18692
= 18696 18683
= 18692 1
+ 18532 18535
+ 18699 18536
+ 18554 18557
+ 18701 1
+ 18554 18588
= 18702 18703
spec 18648 18535 18649
spec 18704 18536 18705
* 18532 2888
* 17 2888
+ 18707 18708
* 18554 18083
* 112 18083
+ 18710 18711
= 18712 1
+ 18699 18708
+ 18701 18711
= 18715 18702
= 18711 1
+ 3038 7156
+ 3609 18553
= 18719 18605
spec 53 17 2792
refl 18718
law 18722
subst 18720 3038 17 18721 18723
* 112 231
+ 3609 253
= 18725 18726
* 127 8
* 127 5
+ 18729 10844
= 18728 18730
all 18731
spec 74 17 2792
spec 18732 51 18733
spec 18727 112 18734
subst 18717 18718 18536 18724 18735
refl 18714
law 18737
subst 18716 18708 18536 18736 18738
+ 1 18711
= 18712 18740
= 18710 1
* 18532 51
* 18532 112
+ 18743 18744
* 18554 51
* 18554 127
+ 18746 18747
= 18748 1
+ 18532 18744
+ 18554 18747
= 18751 18581
= 18747 1
* 7156 112
* 1 18754
* 18553 127
* 5 18756
= 18757 59
* 18553 1
* 112 10844
= 18759 18760
* 18729 1
* 127 59
= 18762 18763
all 18764
spec 86 17 2792
spec 18765 112 18766
spec 18761 112 18767
refl 18755
law 18769
subst 18758 18754 18534 18768 18770
* 18554 1
* 5 18759
= 18772 18773
spec 85 7156 10878
spec 18774 112 18775
subst 18753 18755 18535 18771 18776
refl 18750
law 18778
subst 18752 18744 18535 18777 18779
+ 1 18747
= 18748 18781
spec 53 18532 2792
refl 18745
law 18784
subst 18782 18743 18532 18783 18785
subst 18749 18750 18699 18780 18786
* 18554 231
+ 18746 18772
= 18788 18789
* 18643 8
* 18643 5
* 18643 1
+ 18792 18793
= 18791 18794
all 18795
spec 74 18532 2792
spec 18796 51 18797
spec 18790 112 18798
subst 18742 18745 18699 18787 18799
refl 18709
law 18801
subst 18741 18707 18699 18800 18802
subst 18713 18714 18700 18739 18803
* 18676 1
+ 18772 253
= 18805 18806
* 18644 1
+ 18793 59
= 18808 18809
all 18810
spec 80 18532 2792
spec 18811 17 18812
spec 18807 2888 18813
subst 18698 18709 18700 18804 18814
subst 18698 18700 18549 18706 18815
refl 18695
law 18817
subst 18697 18689 18549 18816 18818
+ 1 18692
= 18693 18820
= 18691 1
* 64 51
+ 18823 11022
* 7154 51
+ 18825 11025
= 18826 1
+ 64 11022
+ 7154 11025
= 18829 11097
refl 18828
law 18831
subst 18830 11022 10332 11067 18832
+ 1 11025
= 18826 18834
spec 53 64 2792
refl 18824
law 18837
subst 18835 18823 64 18836 18838
subst 18827 18828 18680 18833 18839
* 7154 231
+ 18825 11063
= 18841 18842
spec 11970 51 11971
spec 18843 112 18844
subst 18822 18824 18680 18840 18845
refl 18690
law 18847
subst 18821 18688 18680 18846 18848
subst 18694 18695 18681 18819 18849
* 18677 1
+ 11063 18805
= 18851 18852
spec 11079 18673 11080
spec 18853 2888 18854
subst 18679 18690 18681 18850 18855
subst 18679 18681 18551 18687 18856
* 18674 298
* 18677 576
= 18859 18851
= 576 1
+ 112 51
spec 18322 51 18323
= 1 18104
= 18104 1
s 6732
= 18108 193
add0 112
law 18868
refl 18866
law 18870
subst 18867 6732 112 18869 18871
addS 112 0
law 18873
subst 18865 18866 298 18872 18874
refl 18862
law 18876
subst 18864 18862 298 18875 18877
subst 18861 18862 2888 18863 18878
refl 18858
law 18880
subst 18860 298 2888 18879 18881
* 1 576
= 18544 18883
= 18543 1
+ 64 18532
+ 18886 17
+ 7154 18554
+ 18888 1
+ 7154 18581
= 18889 18890
spec 12010 18532 12011
spec 18891 17 18892
= 18543 15782
= 18542 1
* 1 18591
* 5 25
+ 7154 59
= 18897 18898
spec 73 5 17996
spec 18899 7156 18900
= 18542 59
= 18528 1
= 18528 42
= 10844 10922
spec 66 112 2792
spec 18905 17 18906
refl 460
law 18908
subst 18904 363 7156 18907 18909
subst 18903 11075 18591 18608 18910
refl 463
law 18912
subst 18902 460 18591 18911 18913
subst 18895 18896 18886 18901 18914
refl 464
law 18916
subst 18894 463 18886 18915 18917
subst 18885 18887 18674 18893 18918
refl 465
law 18920
subst 18884 464 18674 18919 18921
subst 18672 18858 18675 18882 18922
subst 18672 18675 18551 18857 18923
refl 466
law 18925
subst 18671 465 18551 18924 18926
subst 18547 18552 18541 18670 18927
subst 18546 466 18541 18928 18926
+ 18535 18591
+ 18532 18930
+ 10332 18931
+ 64 18932
+ 17 18933
+ 17 18553
+ 18557 18935
+ 18554 18936
+ 10378 18937
+ 7154 18938
+ 112 18939
= 18940 1
+ 17 18932
+ 64 18942
+ 112 18938
+ 7154 18944
= 18945 11097
= 18944 1
+ 17 18931
+ 10332 18948
+ 112 18937
+ 10378 18950
= 18951 10407
= 18950 1
+ 17 18930
+ 18532 18954
+ 112 18936
+ 18554 18956
= 18957 18581
= 18956 1
+ 18535 18592
+ 112 18935
+ 18557 18961
= 18962 18588
refl 18960
law 18964
subst 18963 18592 18537 18599 18965
+ 112 18588
+ 18557 113
= 18967 18968
spec 18596 18535 18597
spec 18969 18591 18970
subst 18959 18960 18538 18966 18971
refl 18955
law 18973
subst 18958 18954 18538 18972 18974
+ 112 18581
+ 18554 113
= 18976 18977
spec 18596 18532 18597
spec 18978 18930 18979
subst 18953 18955 18539 18975 18980
refl 18949
law 18982
subst 18952 18948 18539 18981 18983
+ 112 10407
+ 10378 113
= 18985 18986
spec 18596 10332 18597
spec 18987 18931 18988
subst 18947 18949 18540 18984 18989
refl 18943
law 18991
subst 18946 18942 18540 18990 18992
+ 112 11097
+ 7154 113
= 18994 18995
spec 18596 64 18597
spec 18996 18932 18997
subst 18941 18943 18541 18993 18998
= 18530 113
= 18529 1
+ 1 7188
+ 51 19002
* 19003 18591
+ 5 10342
+ 51 19005
* 19006 18935
= 19007 1
+ 10332 18699
+ 64 19009
+ 18591 19010
+ 10378 18701
+ 7154 19012
+ 18935 19013
= 19014 1
+ 18535 7156
+ 18532 19016
+ 10332 19017
+ 64 19018
+ 5 19019
+ 18557 18553
+ 18554 19021
+ 10378 19022
+ 7154 19023
+ 17 19024
= 19025 1
+ 5 19018
+ 64 19027
+ 17 19023
+ 7154 19029
= 19030 11097
= 19029 1
+ 5 19017
+ 10332 19033
+ 17 19022
+ 10378 19035
= 19036 10407
= 19035 1
+ 5 19016
+ 18532 19039
+ 17 19021
+ 18554 19041
= 19042 18581
+ 17 18588
+ 18557 25
= 19044 19045
spec 18177 18535 18178
spec 19046 7156 19047
refl 19040
law 19049
subst 19043 19039 18930 19048 19050
+ 17 18581
+ 18554 25
= 19052 19053
spec 18177 18532 18178
spec 19054 19016 19055
subst 19038 19040 18931 19051 19056
refl 19034
law 19058
subst 19037 19033 18931 19057 19059
+ 17 10407
+ 10378 25
= 19061 19062
spec 18177 10332 18178
spec 19063 19017 19064
subst 19032 19034 18932 19060 19065
refl 19028
law 19067
subst 19031 19027 18932 19066 19068
+ 17 11097
+ 7154 25
= 19070 19071
spec 18177 64 18178
spec 19072 19018 19073
subst 19026 19028 18933 19069 19074
+ 7156 19010
+ 5 19076
+ 18553 19013
+ 17 19078
= 19079 25
= 19078 1
+ 7156 19009
+ 64 19082
+ 18553 19012
+ 7154 19084
= 19085 11097
= 19084 1
+ 7156 18699
+ 10332 19088
+ 18553 18701
+ 10378 19090
= 19091 10407
= 19090 1
+ 7156 18535
+ 18532 19094
+ 18553 18557
+ 18554 19096
= 19097 18581
spec 18606 18535 18607
refl 19095
law 19100
subst 19098 19094 19016 19099 19101
+ 18553 18581
+ 18554 18604
= 19103 19104
+ 10344 8
+ 10344 1
+ 5 19107
= 19106 19108
all 19109
spec 34 7156 2792
spec 19110 18532 19111
spec 19105 18535 19112
subst 19093 19095 19017 19102 19113
refl 19089
law 19115
subst 19092 19088 19017 19114 19116
+ 18553 10407
+ 10378 18604
= 19118 19119
spec 19110 10332 19111
spec 19120 18699 19121
subst 19087 19089 19018 19117 19122
refl 19083
law 19124
subst 19086 19082 19018 19123 19125
+ 18553 11097
+ 7154 18604
= 19127 19128
spec 19110 64 19111
spec 19129 19009 19130
subst 19081 19083 19019 19126 19131
refl 19077
law 19133
subst 19080 19076 19019 19132 19134
+ 18935 1
+ 17 18604
= 19136 19137
spec 17857 7156 17858
spec 19138 19010 19139
subst 19015 19077 19020 19135 19140
subst 19015 19020 18933 19075 19141
* 51 18591
* 19002 18591
+ 19143 19144
* 51 18935
* 19005 18935
+ 19146 19147
= 19148 1
+ 18591 19144
+ 18935 19147
= 19151 19136
= 19147 1
+ 10332 18535
+ 18886 19154
+ 10378 18557
+ 18888 19156
= 19157 1
+ 18532 19154
+ 64 19159
+ 18554 19156
+ 7154 19161
= 19162 11097
+ 18554 10407
+ 10378 18581
= 19164 19165
+ 18643 1
+ 5 19167
= 18646 19168
all 19169
spec 34 18532 2792
spec 19170 10332 19171
spec 19166 18535 19172
refl 19160
law 19174
subst 19163 19159 19009 19173 19175
spec 18891 19154 18892
subst 19158 19160 19010 19176 19177
* 7188 18591
+ 18896 19179
* 5 18935
* 10342 18935
+ 19181 19182
= 19183 1
+ 18886 19179
+ 18888 19182
= 19186 18889
= 19182 1
* 7188 5
* 7188 7156
+ 19189 19190
* 10342 17
* 10342 18553
+ 19192 19193
= 19194 1
+ 10332 19190
+ 10378 19193
= 19197 10407
= 19193 1
* 112 7156
* 1 19200
* 127 18553
* 5 19202
= 19203 59
= 19202 1
* 363 112
* 12184 127
= 19207 10922
refl 19206
law 19209
subst 19208 363 7156 18907 19210
= 1 19207
* 12184 1
* 127 253
= 19213 19214
spec 10829 17 10830
spec 19215 112 19216
subst 19212 19206 19200 19217 19210
subst 19205 19206 18754 19211 19218
subst 19205 18754 18534 18768 19219
refl 19201
law 19221
subst 19204 19200 18534 19220 19222
* 10342 1
* 5 10844
= 19224 19225
spec 85 112 10878
spec 19226 7156 19227
subst 19199 19201 18535 19223 19228
refl 19196
law 19230
subst 19198 19190 18535 19229 19231
+ 1 19193
= 19194 19233
= 19192 1
* 1 148
* 5 146
= 19237 59
spec 18905 5 18906
refl 19236
law 19240
subst 19238 148 10331 19239 19241
spec 19226 5 19227
subst 19235 19236 10332 19242 19243
refl 19191
law 19245
subst 19234 19189 10332 19244 19246
subst 19195 19196 19154 19232 19247
* 10342 25
+ 19192 19224
= 19249 19250
* 7149 8
* 7149 5
* 7149 1
+ 19253 19254
= 19252 19255
all 19256
spec 74 7188 2792
spec 19257 5 19258
spec 19251 7156 19259
subst 19188 19191 19154 19248 19260
refl 19185
law 19262
subst 19187 19179 19154 19261 19263
+ 1 19182
= 19183 19265
refl 19180
law 19267
subst 19266 18896 18886 18901 19268
subst 19184 19185 19155 19264 19269
* 19005 1
+ 59 19224
= 19271 19272
spec 79 7188 18021
spec 19273 18591 19274
subst 19153 19180 19155 19270 19275
subst 19153 19155 19010 19178 19276
refl 19150
law 19278
subst 19152 19144 19010 19277 19279
+ 1 19147
= 19148 19281
= 19146 1
* 51 7156
+ 734 19284
* 51 18553
+ 890 19286
= 19287 1
+ 5 19284
+ 17 19286
= 19290 25
spec 56 7156 2792
refl 19289
law 19293
subst 19291 19284 7156 19292 19294
+ 1 19286
= 19287 19296
refl 19285
law 19298
subst 19297 734 5 11166 19299
subst 19288 19289 18591 19295 19300
* 51 25
+ 890 55
= 19302 19303
spec 10999 5 11000
spec 19304 7156 19305
subst 19283 19285 18591 19301 19306
refl 19145
law 19308
subst 19282 19143 18591 19307 19309
subst 19149 19150 19011 19280 19310
* 19006 1
+ 55 19271
= 19312 19313
spec 9761 19002 9762
spec 19314 18591 19315
subst 19008 19145 19011 19311 19316
subst 19008 19011 18933 19142 19317
* 19003 460
* 19006 18528
= 19320 19312
refl 19319
law 19322
subst 19321 460 18591 18911 19323
* 1 18528
= 18529 19325
= 681 1
+ 19002 51
+ 19005 51
= 19329 1
+ 51 7188
+ 1 19331
+ 5 231
= 19333 9399
spec 34 1 2792
spec 33 51 19335
spec 19334 7188 19336
+ 7188 51
+ 1 19338
+ 10342 51
+ 5 19340
= 19341 8
+ 10342 1
+ 1 10342
= 19343 19344
spec 15 7188 2792
spec 19345 51 19346
refl 19339
law 19348
subst 19342 19338 19331 19347 19349
+ 19005 1
+ 5 19343
= 19351 19352
spec 22 7188 17898
spec 19353 51 19354
subst 19330 19339 19332 19350 19355
subst 19330 19332 19003 19337 19356
s 19002
= 1 19329
+ 19002 0
s 19360
+ 19005 0
s 19362
= 19363 193
add0 19002
law 19365
refl 19361
law 19367
subst 19364 19360 19002 19366 19368
addS 19002 0
law 19370
subst 19330 19361 19358 19369 19371
refl 19328
law 19373
subst 19359 19328 19358 19372 19374
= 681 193
= 583 1
* 2888 1
* 18083 5
= 19379 1
+ 55 253
+ 734 18729
= 19382 1
+ 1 253
+ 5 18729
= 19385 8
spec 18905 1 18906
refl 19384
law 19388
subst 19386 253 7188 19387 19389
+ 1 18729
= 19382 19391
refl 19381
law 19393
subst 19392 55 1 11547 19394
subst 19383 19384 19002 19390 19395
* 18083 1
+ 55 10844
= 19397 19398
spec 9761 112 9762
spec 19399 1 19400
subst 19380 19381 19002 19396 19401
= 583 64
refl 303
law 19404
subst 19403 298 2888 18879 19405
subst 19377 19378 19002 19402 19406
refl 459
law 19408
subst 19376 303 19002 19407 19409
subst 19327 19358 19328 19375 19410
subst 19327 19328 19003 19357 19411
refl 461
law 19413
subst 19326 459 19003 19412 19414
subst 19001 19319 19004 19324 19415
subst 19001 19004 18933 19318 19416
refl 462
law 19418
subst 19000 461 18933 19417 19419
subst 18531 18934 18541 18999 19420
subst 18531 18541 466 18929 19421
gen 19422
gen 19423
gen 19424
gen 19425
mp 471 18527 19426
intro 19427
imp 438 17336
all 19429
imp 19430 89
all 19431
imp 19432 89
imp 204 19433
all 19434
spec 19434 1 2792
spec 92 1 2792
mp 92 19436 19437
intro 19438
imp 302 17336
all 19440
imp 19441 89
all 19442
imp 19443 89
imp 394 19444
imp 19434 19445
all 19446
imp 1679 449
all 19448
imp 19449 89
all 19450
imp 19451 89
imp 97 19452
ind 19434
* 6 112
s 19455
* 19456 1
* 318 0
s 19458
= 19457 19459
imp 19460 89
all 19461
imp 19462 89
imp 1679 19463
all 19464
spec 19450 0 2792
spec 181 1 2792
imp 97 186
imp 752 19468
all 13816
spec 125 193 2792
spec 19470 0 19471
spec 19469 1 19472
mp 1679 19473 2792
mp 97 19474 4658
mp 180 19467 19475
intro 19476
dne 19477
intro 19478
gen 19479
mp 19465 19466 19480
intro 19481
intro 19482
mp 19453 19454 19483
spec 16582 5 16583
mp 102 19485 16585
mp 394 19486 2792
mp 204 2792 19487
* 16089 17
s 19489
= 17346 19490
imp 19491 89
all 19492
imp 19493 89
imp 6555 19494
all 19495
imp 19496 89
all 19497
imp 19498 89
* 399 5
= 19500 17536
imp 19501 89
all 19502
imp 19503 89
imp 19504 89
all 19505
* 529 5
= 19507 17547
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
all 19512
imp 19513 89
imp 6515 19514
imp 3911 19515
imp 16087 19516
imp 2534 19517
imp 15667 16137
imp 244 19519
all 19520
* 700 5
s 17572
= 19522 19523
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
imp 394 19530
imp 4783 19531
imp 19521 19532
imp 16133 19533
all 19534
= 231 534
imp 19536 89
all 19537
imp 19538 89
= 59 705
imp 19540 89
all 19541
imp 19542 89
imp 378 19543
imp 244 19544
all 19545
* 789 5
* 15225 1
s 19548
= 19547 19549
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
imp 394 19556
imp 390 19557
imp 19546 19558
imp 19539 19559
all 19560
all 19561
spec 415 112 2792
spec 19562 17 19563
spec 19535 17 19564
spec 19518 5 19565
mp 374 19566 2792
mp 386 19567 2792
spec 92 17 2792
mp 3856 19568 19569
mp 811 19570 2792
= 7 578
imp 19572 89
all 19573
imp 19574 89
* 17677 17
s 19576
= 17709 19577
imp 19578 89
all 19579
imp 19580 89
imp 19575 19581
all 19582
imp 19583 89
all 19584
imp 19585 89
= 7 844
imp 19587 89
all 19588
imp 19589 89
* 16335 1
* 16366 17
s 19592
= 19591 19593
imp 19594 89
all 19595
imp 19596 89
imp 19590 19597
all 19598
imp 19599 89
all 19600
imp 19601 89
* 127 19577
+ 19603 17
* 17677 19604
s 19605
= 17709 19606
imp 19607 89
all 19608
imp 19609 89
imp 19575 19610
all 19611
* 17 17536
+ 19613 1
spec 19600 19614 2792
* 789 1
= 19616 5
imp 19617 89
all 19618
imp 19619 89
s 17782
* 17395 19621
* 112 19621
+ 19623 5
* 16089 19624
s 19625
= 1 19606
* 17677 1
s 19628
* 127 19629
+ 19630 1
* 17677 19631
s 19632
* 17679 19629
= 19633 19634
* 16366 1
s 19636
* 5 19637
+ 19638 1
* 16366 19639
s 19640
* 16366 5
s 19642
* 19643 19637
= 19641 19644
all 19645
spec 426 16089 2792
spec 19646 112 19647
spec 19635 5 19648
refl 19626
law 19650
subst 19627 19626 19622 19649 19651
imp 5080 89
* 17679 19577
= 17709 19654
imp 19655 89
all 19656
imp 19657 89
* 16366 379
s 19659
= 19616 19660
imp 19661 89
all 19662
imp 19663 89
* 19660 5
= 19616 19665
imp 19666 89
all 19667
imp 19668 89
imp 19664 19669
= 17629 17
imp 19671 89
all 19672
imp 19673 89
= 17629 69
imp 19675 89
all 19676
imp 19677 89
imp 19674 19678
all 19679
* 193 527
s 19681
spec 264 19682 2792
spec 19680 17395 19683
spec 19670 19621 19684
= 7 379
imp 19686 89
all 19687
imp 19688 89
= 19591 19660
imp 19690 89
all 19691
imp 19692 89
imp 17706 19693
spec 19694 1 2792
spec 209 127 17283
spec 267 1 2792
spec 266 127 19697
mp 19575 19698 2792
mp 5692 19696 19699
mp 19653 19700 2792
mp 19689 19695 19701
mp 17713 19685 19702
mp 19658 2792 19703
intro 19704
* 16366 112
s 19706
* 19660 19707
= 19591 19708
imp 19709 89
all 19710
imp 19711 89
subst 1366 1 127 2792 2991
* 844 705
s 19714
* 19715 1
= 19716 5
imp 19717 89
all 19718
imp 19719 89
* 19621 17395
= 1 19654
* 17679 1
* 1 17679
= 19723 19724
spec 66 17395 2792
spec 19725 19621 19726
refl 19622
law 19728
subst 19722 19622 19721 19727 19729
* 1114 1
= 19731 19577
imp 19732 89
all 19733
imp 19734 89
= 19716 19707
imp 19736 89
all 19737
imp 19738 89
* 19707 5
= 19716 19740
imp 19741 89
all 19742
imp 19743 89
imp 19739 19744
* 1426 794
s 19746
* 19747 1
= 19748 17
imp 19749 89
all 19750
imp 19751 89
= 19748 69
imp 19753 89
all 19754
imp 19755 89
imp 19752 19756
all 19757
spec 264 15181 2792
spec 19758 19621 19759
spec 19745 17395 19760
* 15181 17
= 19762 19621
spec 19733 17 2792
mp 19763 19764 2792
intro 19765
mp 19735 19761 19766
subst 19720 19721 19622 19730 19767
subst 19712 127 1 19713 19768
mp 19658 2792 19769
intro 19770
mp 19653 19705 19771
intro 19772
dne 19773
subst 19620 19622 19626 19652 19774
intro 19775
gen 19776
mp 19612 19615 19777
intro 19778
mp 19602 2792 19779
intro 19780
gen 19781
mp 19503 2792 19782
intro 19783
dne 19784
mp 19586 2792 19785
intro 19786
gen 19787
mp 19506 19571 19788
intro 19789
dne 19790
mp 19499 2792 19791
intro 19792
gen 19793
mp 19432 19488 19794
intro 19795
dne 19796
intro 19797
intro 19798
gen 19799
mp 19447 19484 19800
mp 19435 19439 19801
intro 19802
intro 19803
gen 19804
gen 19805
mp 458 19428 19806
intro 19807
s 148
* 17 19809
+ 19810 5
* 112 19811
s 19812
= 19813 1
* 17 17
* 5 19815
* 1 19816
+ 11108 7154
+ 19817 19818
+ 51 19819
s 363
* 19821 19809
= 1 19822
= 19822 1
+ 51 7154
+ 51 11108
* 19825 19826
+ 51 7156
+ 51 10331
* 19828 19829
= 19830 1
+ 19817 7154
+ 19826 19832
* 5 18534
+ 19834 7156
+ 19829 19835
= 19836 1
+ 11108 19832
+ 51 19838
+ 10331 19835
+ 51 19840
= 19841 231
+ 19834 1
+ 10331 19843
+ 10331 1
+ 19834 19845
= 19844 19846
+ 10377 8
+ 10377 1
+ 5 19849
= 19848 19850
all 19851
spec 34 11108 2792
spec 19852 19817 19853
spec 19847 7154 19854
refl 19839
law 19856
subst 19842 19838 19819 19855 19857
+ 19829 1
+ 51 19845
= 19859 19860
spec 9401 11108 9402
spec 19861 19832 19862
subst 19837 19839 19820 19858 19863
* 51 19826
* 7154 19826
+ 19865 19866
* 51 19829
* 7156 19829
+ 19868 19869
= 19870 1
+ 19826 19866
+ 19829 19869
= 19873 19859
= 19869 1
+ 7154 19817
+ 7156 1
+ 1 7156
= 19877 19878
spec 15 7154 2792
spec 19879 19817 19880
* 7154 11108
+ 18825 19882
* 7156 51
* 7156 10331
+ 19884 19885
= 19886 1
+ 7154 19882
+ 7156 19885
= 19889 19877
= 19885 1
* 1 19815
* 5 19892
* 5 18533
* 17 19894
= 19895 1
* 64 19815
spec 11065 19815 11066
* 59 19815
* 69 18533
* 1 18533
= 19900 19901
refl 19899
law 19903
subst 19902 59 64 11111 19904
= 1 19900
spec 84 19815 11116
subst 19906 19899 19893 19907 19904
subst 19896 19899 19897 19905 19908
subst 19896 19897 19817 19898 19909
* 17 11108
* 5 19911
* 112 10331
* 17 19913
= 19914 70
= 19913 1
* 11108 17
* 10331 1
* 5 253
= 19918 19919
spec 85 17 10878
spec 19920 17 19921
* 70 17
* 148 112
= 19924 7188
spec 7211 1 7212
refl 19923
law 19927
subst 19925 70 11108 19926 19928
= 1 19924
spec 18765 1 18766
spec 7179 17 19931
subst 19930 19923 19911 19932 19928
subst 19916 19923 19917 19929 19933
subst 19916 19917 19892 19922 19934
refl 19912
law 19936
subst 19915 19911 19892 19935 19937
spec 7222 11108 7223
subst 19891 19912 19893 19938 19939
subst 19891 19893 19817 19910 19940
refl 19888
law 19942
subst 19890 19882 19817 19941 19943
+ 1 19885
= 19886 19945
spec 53 7154 2792
refl 19883
law 19948
subst 19946 18825 7154 19947 19949
subst 19887 19888 19876 19944 19950
* 7156 231
+ 19884 7220
= 19952 19953
* 18553 8
* 18553 5
+ 19956 18759
= 19955 19957
all 19958
spec 74 7154 2792
spec 19959 51 19960
spec 19954 11108 19961
subst 19875 19883 19876 19951 19962
subst 19875 19876 19832 19881 19963
refl 19872
law 19965
subst 19874 19866 19832 19964 19966
+ 1 19869
= 19870 19968
= 19868 1
* 51 11108
+ 2982 19971
* 51 10331
+ 2982 19973
= 19974 1
+ 51 19971
+ 51 19973
= 19977 231
spec 56 11108 2792
refl 19976
law 19980
subst 19978 19971 11108 19979 19981
+ 1 19973
= 19974 19983
refl 19972
law 19985
subst 19984 2982 51 3017 19986
subst 19975 19976 19826 19982 19987
* 51 231
+ 2982 55
= 19989 19990
spec 10999 51 11000
spec 19991 11108 19992
subst 19970 19972 19826 19988 19993
refl 19867
law 19995
subst 19969 19865 19826 19994 19996
subst 19871 19872 19833 19967 19997
* 19828 1
+ 55 7220
= 19999 20000
spec 9761 7154 9762
spec 20001 19826 20002
subst 19831 19867 19833 19998 20003
subst 19831 19833 19820 19864 20004
* 19825 417
* 19828 19809
= 20007 19999
= 19809 1
+ 11108 51
+ 1 10331
= 19845 20011
spec 15 11108 2792
spec 20012 51 20013
s 11108
+ 10331 51
= 1 20016
= 20016 1
+ 11108 0
s 20019
+ 10331 0
s 20021
= 20022 193
add0 11108
law 20024
refl 20020
law 20026
subst 20023 20019 11108 20025 20027
addS 11108 0
law 20029
subst 20018 20020 20015 20028 20030
refl 20010
law 20032
subst 20017 20010 20015 20031 20033
= 19809 193
refl 417
law 20036
subst 20035 70 11108 19926 20037
subst 20009 20015 20010 20034 20038
subst 20009 20010 19826 20014 20039
refl 20006
law 20041
subst 20008 417 19826 20040 20042
* 1 19809
= 19822 20044
= 19821 1
+ 7154 51
spec 19879 51 19880
s 7154
+ 7156 51
= 1 20050
= 20050 1
+ 7154 0
s 20053
+ 7156 0
s 20055
= 20056 193
add0 7154
law 20058
refl 20054
law 20060
subst 20057 20053 7154 20059 20061
addS 7154 0
law 20063
subst 20052 20054 20049 20062 20064
refl 20047
law 20066
subst 20051 20047 20049 20065 20067
= 19821 193
refl 422
law 20070
subst 20069 69 7154 7213 20071
subst 20046 20049 20047 20068 20072
subst 20046 20047 19825 20048 20073
refl 423
law 20075
subst 20045 422 19825 20074 20076
subst 19824 20006 19827 20043 20077
subst 19824 19827 19820 20005 20078
subst 19823 423 19820 20079 20076
+ 19819 51
+ 10331 7156
+ 19834 20082
+ 20083 51
= 20084 1
+ 51 19818
+ 19817 20086
+ 19834 231
+ 51 19843
= 20088 20089
* 17 18556
+ 20091 8
+ 20091 1
+ 5 20093
= 20092 20094
all 20095
spec 34 19817 2792
spec 20096 51 20097
spec 20090 19818 20098
+ 19818 51
+ 19817 20100
+ 20082 51
+ 19834 20102
= 20103 19843
= 20102 1
+ 11108 19825
+ 10331 231
= 20107 19860
spec 19852 51 19853
spec 20108 7154 20109
+ 11108 20047
+ 10331 20050
= 20112 19845
refl 20111
law 20114
subst 20113 20047 19825 20048 20115
+ 20082 1
+ 10331 19877
= 20117 20118
+ 10377 5
+ 20120 1
= 20121 19848
all 20122
spec 23 11108 2792
spec 20123 7154 20124
spec 20119 51 20125
subst 20105 20111 20106 20116 20126
subst 20105 20106 20086 20110 20127
refl 20101
law 20129
subst 20104 20100 20086 20128 20130
+ 20083 1
+ 19834 20117
= 20132 20133
+ 20091 5
+ 20135 1
= 20136 20092
all 20137
spec 23 19817 2792
spec 20138 19818 20139
spec 20134 51 20140
subst 20085 20101 20087 20131 20141
subst 20085 20087 19820 20099 20142
s 19819
= 1 20084
+ 19819 0
s 20146
+ 20083 0
s 20148
= 20149 193
add0 19819
law 20151
refl 20147
law 20153
subst 20150 20146 19819 20152 20154
addS 19819 0
law 20156
subst 20085 20147 20144 20155 20157
refl 20081
law 20159
subst 20145 20081 20144 20158 20160
= 19813 193
= 19812 1
* 1 7154
+ 20164 5
+ 1 20165
* 17 20166
* 5 7156
+ 20168 17
+ 5 20169
* 112 20170
= 20171 1
* 17 20165
+ 70 20173
* 112 20169
+ 148 20175
= 20176 1
+ 11108 20173
+ 10331 20175
= 20179 19845
= 20175 1
* 17 20164
+ 20182 69
* 112 20168
+ 20184 363
= 20185 1
+ 19817 69
+ 19834 363
= 20188 19843
refl 20187
law 20190
subst 20189 69 7154 7213 20191
+ 1 363
= 20185 20193
= 20184 1
* 17 7154
* 1 20196
* 5 19200
= 20198 59
= 19200 1
* 7154 17
spec 7222 17 7223
* 69 17
= 19206 7188
refl 20203
law 20205
subst 20204 69 7154 7213 20206
= 1 19206
* 363 1
* 112 70
= 20209 20210
spec 18765 5 18766
spec 20211 17 20212
subst 20208 20203 20196 20213 20206
subst 20200 20203 20201 20207 20214
subst 20200 20201 19816 20202 20215
refl 20197
law 20217
subst 20199 20196 19816 20216 20218
* 11108 7154
spec 19920 7154 19921
* 70 7154
* 148 7156
= 20223 18532
refl 20222
law 20225
subst 20224 70 11108 19926 20226
= 1 20223
spec 7179 7154 19931
subst 20228 20222 20182 20229 20226
subst 20195 20222 20220 20227 20230
subst 20195 20220 20197 20221 20231
subst 20195 20197 19817 20219 20232
refl 20183
law 20234
subst 20194 20182 19817 20233 20235
subst 20186 20187 19832 20192 20236
+ 20168 1
* 112 20238
+ 20184 253
= 20239 20240
spec 18732 20164 18733
spec 20241 5 20242
subst 20181 20183 19832 20237 20243
refl 20178
law 20245
subst 20180 20173 19832 20244 20246
+ 1 20175
= 20176 20248
refl 20174
law 20250
subst 20249 70 11108 19926 20251
subst 20177 20178 19838 20247 20252
spec 18732 1 18733
spec 11528 20165 20254
subst 20172 20174 19838 20253 20255
subst 20172 19838 19819 19855 20256
= 19812 253
= 19811 1
+ 20165 1
+ 20169 5
= 20261 1
+ 20164 13
+ 20168 8
+ 5 20238
= 20264 20265
* 17 18553
+ 20267 8
+ 20267 1
+ 5 20269
= 20268 20270
all 20271
spec 34 20164 2792
spec 20272 1 20273
spec 20266 5 20274
+ 20164 8
+ 20168 18
= 20277 20238
refl 20276
law 20279
subst 20278 8 13 18135 20280
+ 20169 1
+ 20168 25
= 20282 20283
+ 20267 5
+ 20285 1
= 20286 20268
all 20287
spec 23 20164 2792
spec 20288 5 20289
spec 20284 1 20290
subst 20262 20276 20263 20281 20291
subst 20262 20263 20166 20275 20292
= 19811 13
= 19810 1
* 5 19826
* 17 19829
= 20297 1
+ 5 20164
spec 17309 20164 17310
* 5 11108
+ 2943 20301
* 17 10331
+ 3038 20303
= 20304 1
+ 5 20301
+ 17 20303
= 20307 25
= 20303 1
* 64 17
spec 11065 17 11066
* 59 17
* 69 112
= 20313 7188
refl 20312
law 20315
subst 20314 59 64 11111 20316
= 1 20313
spec 84 17 11116
subst 20318 20312 20301 20319 20316
subst 20309 20312 20310 20317 20320
subst 20309 20310 20164 20311 20321
refl 20306
law 20323
subst 20308 20301 20164 20322 20324
+ 1 20303
= 20304 20326
refl 20302
law 20328
subst 20327 2943 5 17968 20329
subst 20305 20306 20299 20325 20330
spec 17975 11108 17976
subst 20298 20302 20299 20331 20332
subst 20298 20299 20165 20300 20333
= 19810 70
refl 418
law 20336
subst 20335 417 19826 20040 20337
subst 20295 20296 20165 20334 20338
refl 419
law 20340
subst 20294 418 20165 20339 20341
subst 20259 20260 20166 20293 20342
refl 420
law 20344
subst 20258 419 20166 20343 20345
subst 20163 20167 19819 20257 20346
refl 421
law 20348
subst 20162 420 19819 20347 20349
subst 19814 20144 20081 20161 20350
subst 19814 20081 19820 20143 20351
subst 19814 19820 423 20080 20352
gen 20353
gen 20354
gen 20355
mp 427 19808 20356
intro 20357
* 4176 5
* 15181 1
s 20360
= 20359 20361
imp 20362 89
all 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
= 58 379
imp 20369 89
all 20370
spec 16086 193 2792
spec 235 1 2792
mp 235 20372 20373
imp 650 186
imp 15968 20375
spec 19470 17 19471
spec 20376 112 20377
+ 193 5
= 20379 17
spec 436 5 2792
+ 6 17
= 20382 1
+ 51 13
+ 168 5
= 1 20385
= 20385 1
+ 51 17
+ 20388 5
= 20389 1
+ 51 18
= 20391 231
refl 9399
law 20393
subst 20392 8 13 18135 20394
+ 20388 1
+ 51 25
= 20396 20397
spec 9401 5 9402
spec 20398 1 20399
subst 20390 9399 20384 20395 20400
= 20385 13
= 168 1
+ 5 51
spec 17309 51 17310
+ 17 51
= 1 20406
= 20406 1
s 6722
s 6724
= 20410 193
refl 20409
law 20412
subst 20411 6722 5 6981 20413
addS 5 0
law 20415
subst 20408 20409 6 20414 20416
refl 20404
law 20418
subst 20407 20404 6 20417 20419
subst 20403 20404 9397 20405 20420
refl 7
law 20422
subst 20402 6 9397 20421 20423
subst 20387 9398 20384 20401 20424
subst 20386 7 20384 20425 20423
+ 231 5
spec 9401 1 9402
spec 9400 5 20428
= 20382 42
= 6 1
spec 15 1 2792
spec 14 51 20432
= 1 20404
= 20404 1
s 15413
= 20409 193
add0 1
law 20438
refl 20436
law 20440
subst 20437 15413 1 20439 20441
addS 1 0
law 20443
subst 20435 20436 193 20442 20444
refl 15429
law 20446
subst 20434 15429 193 20445 20447
subst 20431 15429 231 20433 20448
refl 20379
law 20450
subst 20430 193 231 20449 20451
subst 20383 20427 20384 20429 20452
subst 20383 20384 7 20426 20453
subst 20383 7 17 2792 20454
mp 20380 20381 20455
intro 20456
mp 438 20378 20457
mp 2205 20458 2792
mp 6515 20374 20459
* 16232 5
s 19731
= 20461 20462
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
all 20467
imp 20468 89
* 4176 1
* 4175 4175
* 4175 20471
s 20472
= 20470 20473
imp 20474 89
all 20475
= 231 4175
imp 20477 89
all 20478
imp 20479 89
spec 361 395 2792
spec 8382 379 8383
mp 8372 20482 8385
mp 16133 20483 2792
mp 20480 20481 20484
* 1300 5
s 19716
= 20486 20487
imp 20488 89
all 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
* 576 17
* 576 16231
* 20495 20496
+ 20497 5
* 16232 20498
= 20499 20462
imp 20500 89
all 20501
imp 20502 89
* 298 4175
* 12455 20504
+ 20505 1
spec 20492 20506 2792
* 4176 20506
* 15181 20505
s 20509
= 20508 20510
spec 20501 20505 2792
= 20499 1
* 4176 20505
+ 20514 20470
* 16232 20497
+ 20516 20461
= 20517 1
+ 20514 20473
* 16231 16231
* 16231 20520
s 20521
+ 20516 20522
= 20523 1
* 528 20505
s 20525
+ 20514 20526
* 3129 20497
s 20528
+ 20516 20529
= 20530 1
+ 4176 528
* 20532 20505
s 20533
+ 16232 3129
* 20535 20497
s 20536
* 1 20497
s 20538
= 20537 20539
= 1 1114
= 1114 1
+ 298 168
* 20543 527
s 20544
+ 576 298
* 20546 534
s 20547
= 20548 1
+ 4175 528
s 20550
= 1 20535
+ 16232 1
+ 16231 1
s 20554
= 20553 20555
spec 11 4175 2792
spec 20556 528 20557
refl 20532
law 20559
subst 20552 20532 20551 20558 20560
= 20548 193
* 20546 1
+ 586 303
= 20563 20564
+ 578 5
* 20566 1
+ 8514 59
= 20567 20568
all 20569
spec 80 298 2792
spec 20570 168 20571
spec 20565 527 20572
refl 20545
law 20574
subst 20562 20544 20550 20573 20575
subst 20549 20551 20532 20561 20576
s 8181
= 1114 20578
s 1903
= 1 20546
addS 298 17
law 20582
refl 20543
law 20584
subst 20581 20543 20580 20583 20585
= 578 193
+ 576 112
= 1 20588
refl 1903
law 20590
subst 20589 1903 127 2792 20591
refl 576
law 20593
subst 20587 127 1903 20592 20594
subst 18103 20580 20543 20586 20595
refl 15181
law 20597
subst 20579 576 20543 20596 20598
subst 20542 20545 20532 20577 20599
subst 20541 15181 20532 20600 20598
refl 20534
law 20602
subst 20540 20532 15181 20601 20603
+ 20514 20525
s 20605
+ 20516 20528
s 20607
= 20608 193
= 1 20536
* 20535 1
* 16232 1
* 3129 1
+ 20612 20613
= 20611 20614
+ 1300 5
* 20616 1
* 1300 1
+ 20618 59
= 20617 20619
all 20620
spec 80 4176 2792
spec 20621 528 20622
spec 20615 20505 20623
refl 20533
law 20625
subst 20610 20533 20605 20624 20626
refl 20606
law 20628
subst 20609 20605 20533 20627 20629
addS 20514 20525
law 20631
subst 20531 20606 20534 20630 20632
subst 20531 20534 20510 20604 20633
+ 20516 193
= 20523 20635
= 1 20528
= 20528 1
* 168 12455
* 527 20504
* 20639 20640
* 534 20496
* 1 20642
= 20643 20521
* 298 20495
= 1 20645
= 20645 1
* 298 753
* 576 14429
= 20649 586
refl 20648
law 20651
subst 20650 753 527 2792 20652
+ 20168 10331
+ 7154 20654
+ 5 20655
= 1 20649
= 20649 1
+ 5 7154
* 2888 20659
* 18083 18536
= 20661 1
+ 20659 20654
+ 18536 1
+ 17 19877
= 20664 20665
spec 17857 7154 17858
spec 20666 20654 20667
* 51 20659
* 112 20659
+ 20669 20670
* 51 18536
* 127 18536
+ 20672 20673
= 20674 1
+ 20659 20670
+ 18536 20673
= 20677 20664
= 20673 1
+ 10331 20168
+ 1 10377
= 19849 20681
spec 15 10331 2792
spec 20682 20168 20683
* 112 7154
+ 148 20685
* 127 7156
+ 146 20687
= 20688 1
+ 10331 20685
+ 10377 20687
= 20691 19849
= 20687 1
* 5 363
* 17 12184
= 20695 70
refl 20694
law 20697
subst 20696 363 7156 18907 20698
* 10331 17
* 10377 1
* 17 10844
= 20701 20702
spec 7180 112 7181
spec 20703 17 20704
* 148 17
* 146 112
= 20707 7188
refl 20706
law 20709
subst 20708 148 10331 19239 20710
= 1 20707
* 146 1
* 127 70
= 20713 20714
spec 10829 5 10830
spec 20715 17 20716
subst 20712 20706 20685 20717 20710
subst 20693 20706 20700 20711 20718
subst 20693 20700 20694 20705 20719
subst 20693 20694 20168 20699 20720
refl 20690
law 20722
subst 20692 20685 20168 20721 20723
+ 1 20687
= 20688 20725
refl 20686
law 20727
subst 20726 148 10331 19239 20728
subst 20689 20690 20680 20724 20729
* 127 25
+ 146 10844
= 20731 20732
* 379 8
+ 7184 10881
= 20734 20735
all 20736
spec 74 112 2792
spec 20737 5 20738
spec 20733 7154 20739
subst 20679 20686 20680 20730 20740
subst 20679 20680 20654 20684 20741
refl 20676
law 20743
subst 20678 20670 20654 20742 20744
+ 1 20673
= 20674 20746
= 20672 1
* 51 7154
+ 734 20749
+ 890 19284
= 20751 1
+ 5 20749
+ 17 19284
= 20754 25
spec 56 7154 2792
refl 20753
law 20757
subst 20755 20749 7154 20756 20758
+ 1 19284
= 20751 20760
refl 20750
law 20762
subst 20761 734 5 11166 20763
subst 20752 20753 20659 20759 20764
spec 19304 7154 19305
subst 20748 20750 20659 20765 20766
refl 20671
law 20768
subst 20747 20669 20659 20767 20769
subst 20675 20676 20663 20745 20770
spec 19399 20659 19400
subst 20662 20671 20663 20771 20772
subst 20662 20663 20656 20668 20773
* 2888 753
* 18083 14429
= 20776 19397
= 14429 1
* 20388 5
* 2888 17
= 20780 1
+ 734 69
+ 890 363
= 20783 1
+ 5 69
+ 17 363
= 20786 25
refl 20785
law 20788
subst 20787 69 7154 7213 20789
= 20783 20193
refl 20782
law 20792
subst 20791 734 5 11166 20793
subst 20784 20785 20659 20790 20794
= 19378 19381
spec 9761 17 9762
spec 20796 5 20797
subst 20781 20782 20659 20795 20798
= 14429 11108
= 298 1
spec 15783 51 15784
= 1 18862
= 18862 1
= 18866 193
add0 17
law 20806
refl 20410
law 20808
subst 20805 6724 17 20807 20809
addS 17 0
law 20811
subst 20804 20410 168 20810 20812
refl 20406
law 20814
subst 20803 20406 168 20813 20815
subst 20801 20406 20388 20802 20816
refl 753
law 20818
subst 20800 168 20388 20817 20819
subst 20778 20779 20659 20799 20820
refl 20775
law 20822
subst 20777 753 20659 20821 20823
* 1 14429
= 20649 20825
subst 20826 298 2888 18879 20652
subst 20658 20775 20660 20824 20827
subst 20658 20660 20656 20774 20828
subst 20657 20648 20656 20829 20652
+ 5 10331
* 20388 20831
+ 17 10377
* 2888 20833
= 20834 1
+ 7154 20168
+ 20831 20836
+ 7156 20267
+ 20833 20838
= 20839 1
+ 10331 20836
+ 5 20841
+ 10377 20838
+ 17 20843
= 20844 25
= 20843 1
+ 7154 20680
+ 10377 20267
+ 7156 20848
= 20849 19877
refl 20847
law 20851
subst 20850 20680 20654 20684 20852
+ 10377 19877
+ 7156 19849
= 20854 20855
+ 10333 8
+ 10333 1
+ 5 20858
= 20857 20859
all 20860
spec 34 10331 2792
spec 20861 7154 20862
spec 20856 20168 20863
subst 20846 20847 20655 20853 20864
refl 20842
law 20866
subst 20845 20841 20655 20865 20867
+ 20833 1
+ 17 19849
= 20869 20870
spec 17857 10331 17858
spec 20871 20836 20872
subst 20840 20842 20656 20868 20873
* 51 20831
* 17 20831
+ 20875 20876
* 51 20833
* 112 20833
+ 20878 20879
= 20880 1
+ 20831 20876
+ 20833 20879
= 20883 20869
= 20879 1
+ 69 20303
* 112 10377
+ 363 20887
= 20888 1
+ 7154 20303
+ 7156 20887
= 20891 19877
= 20887 1
* 7154 112
spec 7222 112 7223
* 363 127
= 20896 10922
refl 20313
law 20898
subst 20897 69 7154 7213 20899
= 1 20896
spec 20211 112 20212
subst 20901 20313 20303 20902 20899
subst 20893 20313 20894 20900 20903
subst 20893 20894 20168 20895 20904
refl 20890
law 20906
subst 20892 20303 20168 20905 20907
+ 1 20887
= 20888 20909
refl 20886
law 20911
subst 20910 69 7154 7213 20912
subst 20889 20890 20836 20908 20913
* 112 25
+ 363 253
= 20915 20916
spec 18732 5 18733
spec 20917 10331 20918
subst 20885 20886 20836 20914 20919
refl 20882
law 20921
subst 20884 20876 20836 20920 20922
+ 1 20879
= 20880 20924
= 20878 1
+ 734 19973
* 51 10377
+ 890 20928
= 20929 1
+ 5 19973
+ 17 20928
= 20932 25
spec 56 10331 2792
refl 20931
law 20935
subst 20933 19973 10331 20934 20936
+ 1 20928
= 20929 20938
refl 20927
law 20940
subst 20939 734 5 11166 20941
subst 20930 20931 20831 20937 20942
spec 19304 10331 19305
subst 20926 20927 20831 20943 20944
refl 20877
law 20946
subst 20925 20875 20831 20945 20947
subst 20881 20882 20837 20923 20948
spec 20796 20831 20797
subst 20835 20877 20837 20949 20950
subst 20835 20837 20656 20874 20951
* 20388 12455
* 2888 20495
= 20954 19378
= 20495 1
* 2888 5
* 18083 17
= 20958 1
+ 734 148
+ 890 146
= 20961 1
+ 5 148
+ 17 146
= 20964 25
refl 20963
law 20966
subst 20965 148 10331 19239 20967
+ 1 146
= 20961 20969
refl 20960
law 20971
subst 20970 734 5 11166 20972
subst 20962 20963 20831 20968 20973
spec 19399 5 19400
subst 20959 20960 20831 20974 20975
= 20495 11108
refl 12455
law 20978
subst 20977 298 2888 18879 20979
subst 20956 20957 20831 20976 20980
refl 20953
law 20982
subst 20955 12455 20831 20981 20983
* 1 20495
= 20645 20985
refl 20639
law 20987
subst 20986 168 20388 20817 20988
subst 20647 20953 20832 20984 20989
subst 20647 20832 20656 20952 20990
subst 20647 20656 20648 20830 20991
subst 20647 20648 4175 20653 20992
subst 20646 20639 4175 20993 20988
* 16231 1
= 20995 20521
= 1 20642
= 20642 1
* 527 298
* 20999 4175
* 534 576
* 21001 16231
* 1 16231
= 21002 21003
spec 8195 298 8196
refl 21000
law 21006
subst 21004 20999 4175 21005 21007
= 1 21002
* 21001 1
* 534 586
= 21010 21011
spec 8226 298 8227
spec 21012 4175 21013
subst 21009 21000 20640 21014 21007
subst 20998 21000 20471 21008 21015
refl 20640
law 21017
subst 20997 20640 20471 21016 21018
refl 20472
law 21020
subst 20996 20471 20640 21019 21021
subst 20644 4175 20639 20994 21022
* 20495 1
* 3129 21024
* 20645 7136
= 21025 21026
* 15165 59
* 583 11381
= 21028 21029
all 21030
* 9674 59
* 1824 70
= 21032 21033
all 21034
all 21035
spec 369 168 2792
spec 21036 527 21037
spec 21031 12455 21038
spec 21027 20504 21039
subst 20638 20641 20472 21023 21040
refl 20525
law 21042
subst 20637 20525 20472 21041 21043
refl 20519
law 21045
subst 20636 20472 20525 21044 21046
subst 20524 20527 20510 20634 21047
+ 20516 1
= 20517 21049
refl 20515
law 21051
subst 21050 20470 20473 2792 21052
subst 20518 20519 20510 21048 21053
+ 20497 1
* 16232 21055
+ 20516 20612
= 21056 21057
* 1300 8
+ 20486 20618
= 21059 21060
all 21061
spec 74 4176 2792
spec 21062 20505 21063
spec 21058 1 21064
subst 20513 20515 20510 21054 21065
mp 20511 20512 21066
intro 21067
mp 20503 20507 21068
intro 21069
mp 20494 2792 21070
intro 21071
gen 21072
mp 20476 20485 21073
intro 21074
dne 21075
mp 20469 2792 21076
intro 21077
gen 21078
mp 20371 20460 21079
intro 21080
dne 21081
mp 20368 2792 21082
intro 21083
gen 21084
mp 393 2792 21085
intro 21086
dne 21087
intro 21088
intro 21089
intro 21090
intro 21091
gen 21092
gen 21093
gen 21094
gen 21095
mp 416 20358 21096
intro 21097
* 12184 69
= 21099 1
* 112 83
* 112 69
* 127 21102
= 21103 1
* 112 11064
* 146 148
= 1 21106
spec 20715 70 20716
refl 365
law 21109
subst 21107 365 21105 21108 21110
= 21103 10844
= 21102 1
* 17 148
= 1 21114
= 21114 1
= 21114 70
refl 11064
law 21118
subst 21117 70 11108 19926 21119
subst 21116 20301 20164 20322 21120
subst 21115 11064 20164 21121 21119
* 17 64
= 20685 1
* 1 69
= 20694 59
refl 21125
law 21127
subst 21126 69 7154 7213 21128
* 11108 5
spec 19920 5 19921
* 70 5
= 20706 11108
refl 21132
law 21134
subst 21133 70 11108 19926 21135
= 1 20706
spec 7179 5 19931
subst 21137 21132 21123 21138 21135
subst 21124 21132 21130 21136 21139
subst 21124 21130 21125 21131 21140
subst 21124 21125 20164 21129 21141
= 21102 253
refl 83
law 21144
subst 21143 59 64 11111 21145
subst 21113 21123 20164 21142 21146
subst 21113 20164 11064 21122 21147
refl 21101
law 21149
subst 21112 83 11064 21148 21150
subst 21104 21105 365 21111 21151
spec 19215 59 19216
subst 21100 21101 365 21152 21153
gen 21154
gen 21155
gen 21156
gen 21157
mp 370 21098 21158
intro 21159
spec 352 1 2792
mp 244 21161 2792
* 17 19815
s 21163
= 1851 21164
imp 21165 89
all 21166
imp 21167 89
s 59
* 6 21169
= 21170 356
spec 21166 21169 2792
s 64
* 193 21173
* 1 1
* 1 21175
s 21176
= 21174 21177
subst 2949 5 193 2792 2980
* 6 5
s 21180
* 14871 21181
= 21182 1
+ 21175 21176
+ 21175 21184
+ 21175 21185
+ 1 21186
+ 1 21187
+ 1 21188
+ 51 21189
+ 51 21190
* 193 193
* 193 21192
s 21193
* 6 6
* 6 21195
s 21196
= 1 21197
= 21197 1
+ 21190 51
+ 354 355
+ 354 21201
+ 354 21202
+ 5 21203
+ 5 21204
+ 5 21205
+ 51 21206
+ 21207 51
= 21208 1
+ 21189 51
+ 51 21210
+ 21206 51
+ 51 21212
= 21213 231
= 21212 1
+ 51 21188
+ 1 21216
spec 19334 21188 19336
+ 21188 51
+ 1 21219
+ 21205 51
+ 5 21221
= 21222 8
= 21221 1
+ 51 21187
+ 1 21225
spec 19334 21187 19336
+ 21187 51
+ 1 21228
+ 21204 51
+ 5 21230
= 21231 8
= 21230 1
+ 51 21186
+ 1 21234
spec 19334 21186 19336
+ 21186 51
+ 1 21237
+ 21203 51
+ 5 21239
= 21240 8
= 21239 1
+ 51 21185
+ 21175 21243
+ 354 231
+ 354 1
+ 51 21246
= 21245 21247
+ 19815 8
+ 19815 1
+ 5 21250
= 21249 21251
all 21252
spec 34 21175 2792
spec 21253 51 21254
spec 21248 21185 21255
+ 21185 51
+ 21175 21257
+ 21202 51
+ 354 21259
= 21260 21246
= 21259 1
+ 51 21184
+ 21175 21263
spec 21248 21184 21255
+ 21184 51
+ 21175 21266
+ 21201 51
+ 354 21268
= 21269 21246
= 21268 1
+ 51 21176
+ 21175 21272
spec 21248 21176 21255
+ 21176 51
+ 21175 21275
+ 355 51
+ 354 21277
= 21278 21246
+ 355 1
+ 1 355
= 21280 21281
spec 15 21176 2792
spec 21282 51 21283
refl 21276
law 21285
subst 21279 21275 21272 21284 21286
+ 21201 1
+ 354 21280
= 21288 21289
+ 19815 5
+ 21291 1
= 21292 21249
all 21293
spec 23 21175 2792
spec 21294 21176 21295
spec 21290 51 21296
subst 21271 21276 21273 21287 21297
subst 21271 21273 21263 21274 21298
refl 21267
law 21300
subst 21270 21266 21263 21299 21301
+ 21202 1
+ 354 21288
= 21303 21304
spec 21294 21184 21295
spec 21305 51 21306
subst 21262 21267 21264 21302 21307
subst 21262 21264 21243 21265 21308
refl 21258
law 21310
subst 21261 21257 21243 21309 21311
+ 21203 1
+ 354 21303
= 21313 21314
spec 21294 21185 21295
spec 21315 51 21316
subst 21242 21258 21244 21312 21317
subst 21242 21244 21234 21256 21318
refl 21238
law 21320
subst 21241 21237 21234 21319 21321
+ 21204 1
+ 5 21313
= 21323 21324
spec 22 21186 17898
spec 21325 51 21326
subst 21233 21238 21235 21322 21327
subst 21233 21235 21225 21236 21328
refl 21229
law 21330
subst 21232 21228 21225 21329 21331
+ 21205 1
+ 5 21323
= 21333 21334
spec 22 21187 17898
spec 21335 51 21336
subst 21224 21229 21226 21332 21337
subst 21224 21226 21216 21227 21338
refl 21220
law 21340
subst 21223 21219 21216 21339 21341
+ 21206 1
+ 5 21333
= 21343 21344
spec 22 21188 17898
spec 21345 51 21346
subst 21215 21220 21217 21342 21347
subst 21215 21217 21190 21218 21348
refl 21211
law 21350
subst 21214 21210 21190 21349 21351
+ 21207 1
+ 51 21343
= 21353 21354
spec 9401 21189 9402
spec 21355 51 21356
subst 21209 21211 21191 21352 21357
s 21190
= 1 21208
+ 21190 0
s 21361
+ 21207 0
s 21363
= 21364 193
add0 21190
law 21366
refl 21362
law 21368
subst 21365 21361 21190 21367 21369
addS 21190 0
law 21371
subst 21209 21362 21359 21370 21372
refl 21200
law 21374
subst 21360 21200 21359 21373 21375
= 21197 193
= 21196 1
+ 1 21175
+ 1 21379
+ 51 21380
* 231 21381
+ 5 354
+ 5 21383
+ 51 21384
* 9397 21385
= 21386 1
+ 1 21185
+ 21381 21388
+ 5 21202
+ 21385 21390
= 21391 1
+ 21380 21388
+ 51 21393
+ 21384 21390
+ 51 21395
= 21396 231
= 21395 1
+ 21379 21388
+ 1 21399
+ 21383 21390
+ 5 21401
= 21402 8
= 21401 1
+ 21175 21388
+ 1 21405
+ 354 21390
+ 5 21407
= 21408 8
+ 354 8
+ 5 21246
= 21410 21411
spec 21253 1 21254
spec 21412 21185 21413
refl 21406
law 21415
subst 21409 21405 21187 21414 21416
+ 21383 1
= 21418 21411
spec 22 21175 17898
spec 21419 21388 21420
subst 21404 21406 21188 21417 21421
refl 21400
law 21423
subst 21403 21399 21188 21422 21424
+ 21384 1
+ 5 21418
= 21426 21427
spec 22 21379 17898
spec 21428 21388 21429
subst 21398 21400 21189 21425 21430
refl 21394
law 21432
subst 21397 21393 21189 21431 21433
+ 21385 1
+ 51 21426
= 21435 21436
spec 9401 21380 9402
spec 21437 21388 21438
subst 21392 21394 21190 21434 21439
* 51 21381
* 1 21381
+ 21441 21442
* 51 21385
* 5 21385
+ 21444 21445
= 21446 1
+ 21381 21442
+ 21385 21445
= 21449 21435
= 21445 1
* 1 21380
+ 52 21452
* 5 21384
+ 2943 21454
= 21455 1
+ 1 21452
+ 5 21454
= 21458 8
= 21454 1
* 1 21379
+ 21175 21461
* 5 21383
+ 354 21463
= 21464 21246
* 5 8
+ 354 59
= 21466 21467
spec 73 1 17996
spec 21468 21175 21469
refl 21462
law 21471
subst 21465 21461 21184 21470 21472
spec 21468 21379 21469
subst 21460 21462 21185 21473 21474
refl 21457
law 21476
subst 21459 21452 21185 21475 21477
+ 1 21454
= 21455 21479
refl 21453
law 21481
subst 21480 52 1 6988 21482
subst 21456 21457 21388 21478 21483
spec 18010 21380 18011
subst 21451 21453 21388 21484 21485
refl 21448
law 21487
subst 21450 21442 21388 21486 21488
+ 1 21445
= 21446 21490
= 21444 1
* 51 21380
+ 2982 21493
* 51 21384
+ 2982 21495
= 21496 1
+ 51 21493
+ 51 21495
= 21499 231
= 21495 1
* 51 21379
+ 55 21502
* 51 21383
+ 734 21504
= 21505 1
+ 1 21502
+ 5 21504
= 21508 8
= 21504 1
* 51 21175
+ 55 21511
* 51 354
+ 734 21513
= 21514 1
+ 1 21511
+ 5 21513
= 21517 8
spec 56 21175 2792
refl 21516
law 21520
subst 21518 21511 21175 21519 21521
+ 1 21513
= 21514 21523
refl 21512
law 21525
subst 21524 55 1 11547 21526
subst 21515 21516 21379 21522 21527
spec 10999 1 11000
spec 10998 21175 21529
subst 21510 21512 21379 21528 21530
refl 21507
law 21532
subst 21509 21502 21379 21531 21533
+ 1 21504
= 21505 21535
refl 21503
law 21537
subst 21536 55 1 11547 21538
subst 21506 21507 21380 21534 21539
spec 10998 21379 21529
subst 21501 21503 21380 21540 21541
refl 21498
law 21543
subst 21500 21493 21380 21542 21544
+ 1 21495
= 21496 21546
refl 21494
law 21548
subst 21547 2982 51 3017 21549
subst 21497 21498 21381 21545 21550
spec 19991 21380 19992
subst 21492 21494 21381 21551 21552
refl 21443
law 21554
subst 21491 21441 21381 21553 21555
subst 21447 21448 21389 21489 21556
spec 9761 1 9762
spec 9760 21381 21558
subst 21387 21443 21389 21557 21559
subst 21387 21389 21190 21440 21560
* 231 21192
* 9397 21195
= 21563 9758
= 21195 1
* 231 231
* 9397 9397
= 21567 1
+ 231 21379
spec 9400 21379 20428
* 1 231
+ 19989 21571
* 51 9397
* 5 9397
+ 21573 21574
= 21575 1
+ 231 21571
+ 9397 21574
= 21578 9398
= 21574 1
+ 52 21175
+ 2943 354
+ 1 354
= 21582 21583
refl 21581
law 21585
subst 21584 52 1 6988 21586
spec 18010 1 18011
subst 21580 21581 21379 21587 21588
refl 21577
law 21590
subst 21579 21571 21379 21589 21591
+ 1 21574
= 21575 21593
= 21573 1
+ 2982 734
= 21596 1
+ 51 55
+ 51 734
= 21599 231
refl 21598
law 21601
subst 21600 55 1 11547 21602
+ 1 734
= 21596 21604
refl 19990
law 21606
subst 21605 2982 51 3017 21607
subst 21597 21598 231 21603 21608
spec 19991 1 19992
subst 21595 19990 231 21609 21610
refl 21572
law 21612
subst 21594 19989 231 21611 21613
subst 21576 21577 21569 21592 21614
spec 9760 231 21558
subst 21568 21572 21569 21615 21616
subst 21568 21569 21381 21570 21617
* 231 193
* 9397 6
= 21620 9758
refl 21619
law 21622
subst 21621 193 231 20449 21623
* 1 6
= 21195 21625
refl 21192
law 21627
subst 21626 193 231 20449 21628
subst 21565 21619 21566 21624 21629
subst 21565 21566 21381 21618 21630
refl 21562
law 21632
subst 21564 21192 21381 21631 21633
* 1 21195
= 21196 21635
refl 21193
law 21637
subst 21636 193 231 20449 21638
subst 21378 21562 21382 21634 21639
subst 21378 21382 21190 21561 21640
refl 21194
law 21642
subst 21377 21193 21190 21641 21643
subst 21199 21359 21200 21376 21644
subst 21199 21200 21191 21358 21645
subst 21198 21194 21191 21646 21643
+ 51 231
+ 51 21379
* 21648 21649
+ 51 9397
+ 51 21383
* 21651 21652
= 21653 1
+ 1 21388
+ 51 21655
+ 21649 21656
+ 5 21390
+ 51 21658
+ 21652 21659
= 21660 1
+ 21379 21656
+ 51 21662
+ 21383 21659
+ 51 21664
= 21665 231
= 21664 1
+ 21175 21656
+ 1 21668
+ 354 21659
+ 5 21670
= 21671 8
= 21670 1
+ 21175 21655
+ 51 21674
+ 354 21658
+ 51 21676
= 21677 231
= 21676 1
spec 21412 21388 21413
subst 21679 21406 21188 21417 21680
refl 21675
law 21682
subst 21678 21674 21188 21681 21683
spec 21248 21655 21255
subst 21673 21675 21216 21684 21685
refl 21669
law 21687
subst 21672 21668 21216 21686 21688
spec 21419 21656 21420
subst 21667 21669 21217 21689 21690
subst 21667 21217 21190 21218 21691
refl 21663
law 21693
subst 21666 21662 21190 21692 21694
+ 21652 1
+ 51 21418
= 21696 21697
spec 9401 21379 9402
spec 21698 21656 21699
subst 21661 21663 21191 21695 21700
* 51 21649
* 231 21649
+ 21702 21703
* 51 21652
* 9397 21652
+ 21705 21706
= 21707 1
+ 21649 21703
+ 21652 21706
= 21710 21696
= 21706 1
+ 1 21184
+ 21649 21713
+ 5 21201
+ 21652 21715
= 21716 1
+ 21379 21713
+ 51 21718
+ 21383 21715
+ 51 21720
= 21721 231
= 21720 1
+ 21175 21713
+ 1 21724
+ 354 21715
+ 5 21726
= 21727 8
spec 21412 21184 21413
refl 21725
law 21730
subst 21728 21724 21388 21729 21731
spec 21419 21713 21420
subst 21723 21725 21655 21732 21733
refl 21719
law 21735
subst 21722 21718 21655 21734 21736
spec 21698 21713 21699
subst 21717 21719 21656 21737 21738
* 1 21649
+ 21702 21740
* 5 21652
+ 21705 21742
= 21743 1
+ 21649 21740
+ 21652 21742
= 21746 21696
= 21742 1
+ 52 21461
+ 2943 21463
= 21750 1
+ 1 21461
+ 5 21463
= 21753 8
refl 21752
law 21755
subst 21754 21461 21184 21470 21756
+ 1 21463
= 21750 21758
refl 21749
law 21760
subst 21759 52 1 6988 21761
subst 21751 21752 21713 21757 21762
spec 18010 21379 18011
subst 21748 21749 21713 21763 21764
refl 21745
law 21766
subst 21747 21740 21713 21765 21767
+ 1 21742
= 21743 21769
= 21705 1
+ 2982 21502
+ 2982 21504
= 21773 1
+ 51 21502
+ 51 21504
= 21776 231
refl 21775
law 21778
subst 21777 21502 21379 21531 21779
= 21773 21535
refl 21772
law 21782
subst 21781 2982 51 3017 21783
subst 21774 21775 21649 21780 21784
spec 19991 21379 19992
subst 21771 21772 21649 21785 21786
refl 21741
law 21788
subst 21770 21702 21649 21787 21789
subst 21744 21745 21714 21768 21790
spec 9760 21649 21558
subst 21712 21741 21714 21791 21792
subst 21712 21714 21656 21739 21793
refl 21709
law 21795
subst 21711 21703 21656 21794 21796
+ 1 21706
= 21707 21798
refl 21704
law 21800
subst 21799 21702 21649 21787 21801
subst 21708 21709 21657 21797 21802
* 21651 1
+ 55 9758
= 21804 21805
spec 9761 231 9762
spec 21806 21649 21807
subst 21654 21704 21657 21803 21808
subst 21654 21657 21191 21701 21809
* 193 1
s 21811
* 21648 21812
* 21651 21181
= 21814 21804
= 21181 1
+ 21379 51
+ 21383 51
= 21818 1
+ 51 21175
+ 1 21820
spec 19334 21175 19336
+ 21175 51
+ 1 21823
+ 354 51
+ 5 21825
= 21826 8
= 21246 21583
spec 15 21175 2792
spec 21828 51 21829
refl 21824
law 21831
subst 21827 21823 21820 21830 21832
spec 21419 51 21420
subst 21819 21824 21821 21833 21834
subst 21819 21821 21649 21822 21835
s 21379
= 1 21818
+ 21379 0
s 21839
+ 21383 0
s 21841
= 21842 193
add0 21379
law 21844
refl 21840
law 21846
subst 21843 21839 21379 21845 21847
addS 21379 0
law 21849
subst 21819 21840 21837 21848 21850
refl 21817
law 21852
subst 21838 21817 21837 21851 21853
= 21181 193
= 21180 1
* 231 1
* 9397 5
= 21858 1
+ 55 21175
+ 734 354
= 21861 21583
refl 21860
law 21863
subst 21862 55 1 11547 21864
spec 9760 1 21558
subst 21859 21860 21379 21865 21866
= 21180 64
refl 21811
law 21869
subst 21868 193 231 20449 21870
subst 21856 21857 21379 21867 21871
refl 21812
law 21873
subst 21855 21811 21379 21872 21874
subst 21816 21837 21817 21854 21875
subst 21816 21817 21649 21836 21876
refl 21813
law 21878
subst 21815 21812 21649 21877 21879
* 1 21181
= 21182 21881
s 193
= 14871 1
+ 231 51
+ 9397 51
= 21886 1
+ 51 15429
+ 51 20404
= 21889 231
refl 21888
law 21891
subst 21890 15429 231 20433 21892
spec 9400 51 20428
subst 21887 21888 21648 21893 21894
s 231
= 1 21886
+ 231 0
s 21898
+ 9397 0
s 21900
= 21901 193
add0 231
law 21903
refl 21899
law 21905
subst 21902 21898 231 21904 21906
addS 231 0
law 21908
subst 21887 21899 21896 21907 21909
refl 21885
law 21911
subst 21897 21885 21896 21910 21912
= 14871 193
refl 21883
law 21915
subst 21914 193 231 20449 21916
subst 21884 21896 21885 21913 21917
subst 21884 21885 21648 21895 21918
* 21883 21812
refl 21920
law 21921
subst 21882 21883 21648 21919 21922
subst 21183 21813 21650 21880 21923
subst 21183 21650 21191 21810 21924
subst 21183 21191 21194 21647 21925
subst 21178 193 5 21179 21926
mp 21171 21172 21927
intro 21928
mp 21168 2792 21929
intro 21930
gen 21931
mp 196 21162 21932
intro 21933
dne 21934
intro 21935
gen 21936
mp 362 21160 21937
intro 21938
spec 7043 1 7044
mp 244 21940 2792
mp 4652 21941 4694
intro 21942
mp 192 4706 21943
intro 21944
gen 21945
mp 353 21939 21946
intro 21947
imp 331 89
all 21949
= 16603 17
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 631 21955
imp 21956 89
imp 21957 89
all 21958
imp 21959 89
* 193 5
spec 315 21961 2792
spec 21960 17 21962
imp 639 89
all 21964
imp 21965 89
spec 21964 1 2792
imp 16610 639
* 396 1
+ 21969 5
= 21970 527
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
imp 14394 21975
imp 21976 89
imp 21977 14403
all 21978
= 324 534
imp 21980 89
all 21981
imp 21982 89
imp 21983 89
imp 322 21984
imp 21985 89
= 534 333
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
imp 322 21991
imp 21992 89
imp 21986 21993
all 21994
all 21995
spec 344 112 2792
spec 21996 17 21997
spec 21979 5 21998
spec 21968 1 21999
mp 331 22000 2792
mp 340 21967 22001
intro 22002
mp 21966 2792 22003
intro 22004
gen 22005
mp 21950 21963 22006
intro 22007
dne 22008
gen 22009
gen 22010
gen 22011
mp 351 21948 22012
intro 22013
mp 330 2792 16749
intro 22015
dne 22016
mp 322 2792 22017
mp 328 2792 2792
intro 22019
intro 22020
mp 330 2792 22021
intro 22022
dne 22023
spec 479 1 2792
= 1 16762
subst 22026 324 127 2792 16770
subst 12418 324 333 16771 22027
mp 334 22025 22028
intro 22029
mp 481 2792 22030
intro 22031
gen 22032
mp 327 22024 22033
intro 22034
dne 22035
mp 337 22018 22036
intro 22037
intro 22038
gen 22039
gen 22040
gen 22041
gen 22042
mp 345 22014 22043
intro 22044
= 304 168
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
imp 302 22050
imp 22051 89
imp 22052 89
all 22053
imp 22054 89
imp 314 22055
all 22056
= 7 168
imp 22058 89
all 22059
imp 22060 89
+ 1851 5
= 22062 0
imp 22063 89
all 22064
imp 22065 89
imp 22066 89
imp 22061 22067
imp 22068 89
imp 22069 89
all 22070
imp 22071 89
ind 314
+ 58 0
= 22074 0
imp 22075 89
all 22076
imp 22077 89
imp 22078 89
imp 235 22079
imp 22080 89
spec 22070 0 2792
mp 235 2792 20373
* 193 0
+ 22084 0
= 22085 0
spec 22076 0 2792
* 6 0
+ 22088 0
= 22089 1
mul0 193
law 22091
add0 22084
law 22093
subst 22090 22084 0 22092 22094
mp 22086 22087 22095
intro 22096
mp 22078 22083 22097
intro 22098
mp 22081 22082 22099
intro 22100
mp 22072 22073 22101
+ 586 5
= 22103 298
imp 22104 89
all 22105
imp 22106 89
imp 22107 89
imp 6555 22108
imp 22109 89
imp 22110 89
all 22111
imp 22112 89
mp 308 2792 2792
intro 22114
intro 22115
mp 310 2792 22116
intro 22117
dne 22118
+ 8514 5
= 22120 576
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
imp 19575 22125
imp 22126 89
imp 22127 89
all 22128
imp 22129 89
= 6 298
imp 22131 89
= 5557 576
imp 22133 89
all 22134
imp 22135 89
+ 586 168
= 22137 298
imp 22138 89
all 22139
imp 22140 89
imp 22141 89
imp 22136 22142
imp 22143 89
spec 22128 6 2792
imp 20403 89
imp 22146 5627
imp 13032 22147
spec 210 6 2792
spec 22148 298 22149
mp 15985 22150 2792
mp 22132 22151 2792
mp 22136 2792 22152
+ 303 6
= 22154 168
spec 22139 1 2792
+ 583 168
= 22157 1
s 304
s 16792
= 22160 193
refl 22159
law 22162
subst 22161 304 17 2792 22163
addS 303 5
law 22165
subst 22158 22159 168 22164 22166
mp 22155 22156 22167
intro 22168
mp 22141 22153 22169
intro 22170
mp 22144 22145 22171
intro 22172
mp 22130 2792 22173
intro 22174
+ 586 0
= 22176 298
imp 22177 89
all 22178
imp 22179 89
imp 22180 89
imp 8376 22181
imp 22182 89
spec 22128 0 2792
spec 235 112 2792
mp 8376 2792 22185
* 298 193
+ 22187 0
= 22188 168
spec 22178 193 2792
+ 17195 0
= 22191 1
+ 303 298
= 17040 1
+ 64 1
+ 64 168
= 22195 22196
= 1 576
= 1 168
refl 6
law 22200
subst 22199 6 298 2792 22201
refl 298
law 22203
subst 22198 298 6 22202 22204
+ 58 6
refl 22206
law 22207
subst 22197 6 298 22205 22208
subst 22194 22154 168 22167 22209
mulS 298 1
law 22211
add0 22187
law 22213
subst 22192 22187 22193 22212 22214
subst 22192 22193 168 22210 22215
mp 22189 22190 22216
intro 22217
mp 22180 22186 22218
intro 22219
mp 22183 22184 22220
intro 22221
mp 22130 2792 22222
intro 22223
mp 22132 22175 22224
intro 22225
dne 22226
mp 22130 2792 22227
intro 22228
gen 22229
mp 307 22119 22230
intro 22231
dne 22232
intro 22233
mp 310 2792 16931
intro 22235
dne 22236
mp 302 22234 22237
mp 22113 2792 22238
intro 22239
gen 22240
mp 313 2792 22241
intro 22242
dne 22243
intro 22244
gen 22245
mp 22057 22102 22246
gen 22247
mp 316 22045 22248
intro 22249
imp 5632 283
imp 244 22251
all 22252
imp 22253 287
imp 22254 89
imp 22255 89
imp 244 22256
imp 22257 89
imp 22258 89
all 22259
imp 22260 89
imp 295 22261
all 22262
imp 4626 283
imp 244 22264
all 22265
imp 22266 200
imp 22267 89
imp 22268 89
imp 244 22269
imp 22270 89
imp 22271 89
all 22272
imp 22273 89
ind 295
= 59 168
imp 22276 89
all 22277
imp 22278 89
imp 4626 22279
imp 244 22280
all 22281
imp 102 89
imp 22282 22283
imp 22284 89
imp 22285 89
imp 235 22286
imp 22287 89
spec 22272 193 2792
spec 181 0 2792
imp 108 244
imp 240 22291
all 22292
spec 125 51 2792
spec 22293 1 22294
spec 22292 0 22295
mp 244 22296 2792
mp 4626 22297 2792
mp 4034 22290 22298
intro 22299
dne 22300
intro 22301
intro 22302
gen 22303
mp 22282 2792 22304
mp 102 22305 16585
intro 22306
mp 22285 22083 22307
intro 22308
mp 22288 22289 22309
intro 22310
mp 22274 22275 22311
= 8 576
imp 22313 89
all 22314
imp 22315 89
imp 22316 283
imp 244 22317
all 22318
imp 650 89
imp 22319 22320
imp 22321 89
imp 22322 89
imp 244 22323
imp 22324 89
imp 22325 89
all 22326
imp 22327 89
* 5 168
= 231 22329
imp 22330 89
all 22331
imp 22332 89
* 17 298
= 59 22334
imp 22335 89
all 22336
imp 22337 89
imp 5632 22338
imp 244 22339
all 22340
= 113 22329
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
imp 22341 22346
imp 22347 89
imp 22348 89
imp 22333 22349
imp 22350 89
spec 22326 21625 2792
= 231 168
imp 22353 89
all 22354
imp 22355 89
spec 251 1 2792
spec 250 6 22357
mp 244 22358 2792
spec 235 5 2792
mp 22356 22359 22360
mp 22333 2792 22361
imp 22199 89
= 70 112
imp 22364 89
all 22365
imp 22366 89
= 70 148
imp 22368 89
all 22369
imp 22370 89
imp 22367 22371
spec 264 1 2792
spec 263 5 22373
spec 22372 168 22374
imp 378 431
imp 244 22376
spec 22377 1 2792
mp 244 22378 2792
spec 266 17 19697
spec 209 168 17283
mp 5632 22381 2792
mp 22363 22382 2792
mp 302 22380 22383
mp 279 22379 22384
mp 283 22375 22385
mp 22338 2792 22386
intro 22387
= 64 22329
spec 22336 5 2792
= 11108 22334
subst 1366 1 168 2792 2991
* 1 298
= 303 22393
spec 66 168 2792
spec 22394 5 22395
subst 22391 168 1 22392 22396
mp 22389 22390 22397
intro 22398
mp 22338 2792 22399
intro 22400
mp 22363 22388 22401
intro 22402
dne 22403
intro 22404
intro 22405
gen 22406
mp 22341 2792 22407
= 8 22329
imp 22409 89
all 22410
imp 22411 89
spec 15775 1 15776
spec 17438 21625 22413
mp 121 22414 2792
spec 274 1 2792
spec 273 6 22416
mp 22356 22417 22360
mp 22412 22415 22418
mp 22345 22408 22419
intro 22420
mp 22348 22362 22421
intro 22422
mp 22351 22352 22423
intro 22424
intro 22425
mp 121 2792 2792
intro 22427
intro 22428
mp 288 2792 22429
intro 22430
dne 22431
mp 121 22426 22432
intro 22433
mp 286 2792 2792
intro 22435
intro 22436
mp 288 2792 22437
intro 22438
dne 22439
mp 286 22434 22440
intro 22441
mp 289 2792 2792
intro 22443
intro 22444
mp 291 2792 22445
intro 22446
dne 22447
mp 289 22442 22448
intro 22449
mp 291 2792 15946
intro 22451
dne 22452
mp 244 22450 22453
intro 22454
mp 292 22455 2792
mp 22328 2792 22456
intro 22457
gen 22458
mp 294 2792 22459
intro 22460
dne 22461
intro 22462
gen 22463
mp 22263 22312 22464
gen 22465
mp 297 22250 22466
intro 22467
+ 3038 1
= 22469 69
imp 22470 89
all 22471
imp 22472 89
= 25 3038
imp 22474 89
all 22475
imp 22476 89
= 113 3609
imp 22478 89
all 22479
imp 22480 89
+ 3609 1
= 22482 5
imp 22483 89
all 22484
imp 22485 89
imp 22486 121
imp 22481 22487
spec 17439 2943 17440
spec 22488 59 22489
= 5 2943
spec 17290 2943 17291
= 1 3038
refl 2943
law 22494
subst 22493 2943 5 17968 22495
mp 22491 22492 22496
mp 22477 22490 22497
= 22482 148
imp 22499 89
all 22500
imp 22501 89
imp 244 22502
imp 3856 22503
= 147 18729
imp 22505 89
all 22506
imp 22507 89
imp 108 22508
imp 3911 22509
all 22510
= 940 112
imp 22512 89
all 22513
imp 22514 89
+ 7159 1
= 22516 148
imp 22517 89
all 22518
imp 22519 89
imp 108 22520
imp 22515 22521
all 22522
all 22523
spec 157 5 2792
spec 22524 5 22525
spec 22511 51 22526
spec 22504 1 22527
mp 2638 22528 15979
mp 244 22529 2792
mp 22473 22498 22530
intro 22531
gen 22532
gen 22533
mp 275 22468 22534
intro 22535
+ 20406 1
= 22537 20404
imp 22538 89
all 22539
imp 22540 89
= 9833 18
imp 22542 89
all 22543
imp 22544 89
imp 22545 17436
all 22546
spec 166 5 2792
spec 22547 1 22548
spec 164 51 22549
= 169 20404
imp 22551 89
all 22552
imp 22553 89
= 22537 168
imp 22555 89
all 22556
imp 22557 89
+ 18862 1
= 22559 298
imp 22560 89
all 22561
imp 22562 89
= 22559 5
imp 22564 89
all 22565
imp 22566 89
imp 13032 22567
imp 22563 22568
+ 18104 1
= 22570 17
imp 22571 89
all 22572
imp 22573 89
= 22570 5
imp 22575 89
all 22576
imp 22577 89
imp 108 22578
imp 22574 22579
all 22580
spec 125 20404 2792
spec 22581 6 22582
spec 22569 15429 22583
= 20404 6
imp 20408 22567
spec 110 20404 2792
spec 22586 6 22587
subst 22199 6 9397 20421 22201
subst 20408 9397 6 22589 20405
mp 22585 22588 22590
mp 22558 22584 22591
= 7 20404
imp 22593 89
all 22594
imp 22595 89
= 680 168
imp 22597 89
all 22598
imp 22599 89
imp 186 13032
imp 22600 22601
spec 13037 193 13038
spec 22602 15429 22603
mp 173 22604 2792
= 193 15429
imp 20431 186
spec 110 193 2792
spec 22607 15429 22608
subst 20434 15429 231 20433 20447
subst 20431 231 15429 22610 20449
mp 22606 22609 22611
mp 22596 22605 22612
mp 22554 22592 22613
mp 22541 22550 22614
intro 22615
gen 22616
gen 22617
mp 268 22536 22618
intro 22619
= 10844 363
imp 22621 89
all 22622
imp 22623 89
* 112 64
= 22625 69
spec 22622 64 2792
* 127 7154
= 22628 1
* 253 5
* 18729 17
= 22631 11108
refl 22630
law 22633
subst 22632 253 17 2792 22634
= 1 22631
spec 10829 1 10830
spec 18764 5 22637
subst 22636 22630 22625 22638 22634
subst 22629 22630 69 22635 22639
mp 22626 22627 22640
intro 22641
mp 22624 2792 22642
intro 22643
gen 22644
mp 256 2792 22645
intro 22646
dne 22647
intro 22648
gen 22649
gen 22650
gen 22651
mp 265 22620 22652
intro 22653
+ 2982 1
= 22655 69
imp 22656 89
all 22657
imp 22658 89
= 231 2982
imp 22660 89
all 22661
imp 22662 89
= 22655 5
imp 22664 89
all 22665
imp 22666 89
imp 22667 244
imp 22663 22668
spec 22293 2982 22294
spec 22669 59 22670
= 51 2982
= 51 1
imp 22673 244
spec 110 51 2792
spec 22674 2982 22675
= 1 2982
refl 2982
law 22678
subst 22677 2982 51 3017 22679
mp 22672 22676 22680
mp 22663 22671 22681
= 22655 148
imp 22683 89
all 22684
imp 22685 89
imp 244 22686
imp 508 22687
= 17495 18729
imp 22689 89
all 22690
imp 22691 89
imp 108 22692
imp 374 22693
all 22694
spec 17510 5 17511
spec 22695 51 22696
spec 22688 1 22697
mp 240 22698 2792
mp 244 22699 2792
mp 22659 22682 22700
intro 22701
intro 22702
gen 22703
gen 22704
mp 252 22654 22705
intro 22706
imp 97 235
spec 175 0 2792
spec 22708 1 22709
mp 97 22710 4658
gen 22711
mp 236 22707 22712
intro 22713
imp 117 89
= 221 220
* 112 193
= 220 22717
imp 22718 5673
imp 2205 22719
= 22717 221
= 112 5
imp 22721 22722
imp 17436 22723
all 22724
spec 226 5 2792
spec 22725 17 22726
spec 22720 1 22727
imp 22320 378
spec 206 17 2792
spec 22729 5 22730
mp 22715 22731 2792
mp 390 22728 22732
* 112 6
= 1 22734
refl 220
law 22736
subst 22735 220 221 2792 22737
mp 22716 22733 22738
subst 2949 5 17 22739 2980
mp 37 2792 22740
intro 22741
= 22717 220
imp 22743 5671
imp 132 22744
* 127 193
= 22746 221
= 127 5
imp 22747 22748
imp 15772 22749
all 22750
spec 226 17 2792
spec 22751 5 22752
spec 22745 1 22753
mp 117 22754 2792
mp 222 22755 2792
mp 37 2792 22756
intro 22757
mp 22715 22742 22758
intro 22759
dne 22760
intro 22761
gen 22762
gen 22763
gen 22764
mp 230 22714 22765
intro 22766
= 21625 0
= 127 128
= 1 6813
refl 6732
law 22771
subst 22770 6732 112 18869 22772
subst 22769 0 1 4694 22773
subst 7145 113 17 2792 22774
intro 22775
= 22195 0
= 11097 0
imp 22778 191
spec 218 64 2792
spec 22779 1 22780
+ 7154 5
= 22782 1
= 1 22329
mulS 1 5
law 22785
refl 21625
law 22787
subst 22784 21625 22195 22786 22788
subst 22783 21625 0 2792 22789
mp 22777 22781 22790
mp 191 22776 22791
intro 22792
+ 22734 21625
+ 22734 0
= 22794 22795
+ 1 22329
= 22797 15413
= 22329 0
imp 22798 22799
+ 1 22334
= 22801 13
= 22334 5
imp 22802 22803
all 22804
spec 46 21625 2792
spec 22805 0 22806
spec 22800 22734 22807
* 127 168
+ 22809 22329
= 22810 1
* 113 6
* 9832 168
= 22813 1
* 17 6
* 112 168
= 22816 1
+ 22809 0
= 1 22818
add0 22734
law 22820
refl 22795
law 22822
subst 22819 22795 22734 22821 22823
= 1 22809
refl 22734
law 22826
subst 22825 22734 22815 2792 22827
subst 22817 22734 22795 22824 22828
* 1 168
= 22813 22830
refl 22812
law 22832
subst 22831 113 17 2792 22833
subst 22814 22815 22795 22829 22834
+ 10331 112
+ 64 22836
+ 1 22837
= 1 22813
* 15782 9397
+ 5 127
* 22841 20388
= 22842 1
+ 1 64
+ 22844 22836
+ 20659 1
+ 5 11097
= 22846 22847
spec 22 64 17898
spec 22848 22836 22849
* 1 9397
* 112 9397
+ 22851 22852
* 5 20388
* 127 20388
+ 22854 22855
= 22856 1
+ 22844 22852
+ 20659 22855
= 22859 22846
= 22855 1
+ 112 10331
spec 18322 10331 18323
+ 3609 148
* 127 51
+ 22865 146
= 22866 1
+ 112 148
+ 127 146
= 22869 128
refl 22868
law 22871
subst 22870 148 10331 19239 22872
= 22866 20969
spec 53 112 2792
refl 22864
law 22876
subst 22874 3609 112 22875 22877
subst 22867 22868 22862 22873 22878
* 127 231
+ 22865 10844
= 22880 22881
spec 20737 51 20738
spec 22882 5 22883
subst 22861 22864 22862 22879 22884
subst 22861 22862 22836 22863 22885
refl 22858
law 22887
subst 22860 22852 22836 22886 22888
+ 1 22855
= 22856 22890
= 22854 1
+ 52 64
+ 2943 7154
+ 1 7154
= 22894 22895
refl 22893
law 22897
subst 22896 52 1 6988 22898
spec 18010 5 18011
subst 22892 22893 22844 22899 22900
refl 22853
law 22902
subst 22891 22851 22844 22901 22903
subst 22857 22858 22845 22889 22904
* 22841 1
+ 59 10844
= 22906 22907
spec 79 112 18021
spec 22908 9397 22909
subst 22843 22853 22845 22905 22910
subst 22843 22845 22838 22850 22911
* 15782 6
* 22841 168
= 22914 22906
refl 22913
law 22916
subst 22915 6 9397 20421 22917
spec 18322 1 18323
subst 22831 113 15782 22919 22833
subst 22814 22913 22840 22918 22920
subst 22814 22840 22838 22912 22921
subst 22839 22812 22838 22922 22833
+ 22836 22844
+ 10377 127
+ 22925 20659
= 22926 1
+ 64 112
+ 1 22928
+ 10331 22929
+ 7154 127
+ 5 22931
+ 10377 22932
= 22933 1
+ 10331 22928
+ 1 22935
+ 10377 22931
+ 5 22937
= 22938 8
+ 10377 11097
+ 7154 19849
= 22940 22941
spec 20861 64 20862
spec 22942 112 22943
refl 22936
law 22945
subst 22939 22935 22837 22944 22946
spec 20861 1 20862
spec 19851 22928 22948
subst 22934 22936 22838 22947 22949
+ 112 22844
+ 10331 22951
+ 127 20659
+ 10377 22953
= 22954 19849
= 22953 1
+ 112 64
+ 1 22957
+ 127 7154
+ 5 22959
= 22960 8
spec 18322 64 18323
refl 22958
law 22963
subst 22961 22957 22928 22962 22964
spec 18343 64 18344
subst 22956 22958 22929 22965 22966
refl 22952
law 22968
subst 22955 22951 22929 22967 22969
+ 22925 1
+ 10377 128
= 22971 22972
+ 10333 5
+ 22974 1
= 22975 20857
all 22976
spec 23 10331 2792
spec 22977 112 22978
spec 22973 22844 22979
subst 22927 22952 22930 22970 22980
subst 22927 22930 22838 22950 22981
+ 22836 21625
+ 22925 22329
= 22984 22971
= 22329 1
= 22329 59
subst 22987 6 9397 20421 22788
subst 22986 22851 22844 22901 22988
refl 22983
law 22990
subst 22985 21625 22844 22989 22991
= 22810 22797
= 22809 1
= 22809 10844
subst 22995 6 9397 20421 22827
subst 22994 22852 22836 22886 22996
refl 22794
law 22998
subst 22993 22734 22836 22997 22999
subst 22811 22983 22924 22992 23000
subst 22811 22924 22838 22982 23001
subst 22811 22838 22812 22923 23002
subst 22811 22812 22795 22835 23003
mp 22796 22808 23004
mp 22768 22793 23005
mp 5671 2792 23006
intro 23007
gen 23008
mp 116 2792 23009
intro 23010
dne 23011
intro 23012
intro 23013
gen 23014
gen 23015
gen 23016
mp 227 22767 23017
intro 23018
+ 5 193
= 23020 0
= 193 0
imp 23021 23022
imp 217 23023
all 23024
= 15413 0
imp 23026 1381
ind 217
mp 23027 23028 13812
= 9 0
nz 8
law 23031
s 18
= 23033 1
+ 17 6
= 1 23035
addS 5 1
law 23037
refl 23020
law 23039
subst 23036 23020 9 23038 23040
subst 23034 23020 0 2792 23041
mp 23030 23032 23042
intro 23043
dne 23044
intro 23045
intro 23046
gen 23047
mp 23025 23029 23048
gen 23049
mp 219 23019 23050
intro 23051
spec 14852 1 14853
mp 108 23053 2792
mp 187 23054 2792
mp 186 13818 23055
mp 204 23056 2792
mp 2633 13814 23057
intro 23058
dne 23059
intro 23060
intro 23061
gen 23062
gen 23063
mp 215 23052 23064
intro 23065
spec 2198 1 2792
= 5777 1
= 1 133
refl 135
law 23070
subst 23069 135 17 2792 23071
subst 5698 17 135 23072 5700
= 5777 128
+ 51 15782
+ 112 193
+ 127 6
= 1 23077
= 23077 1
+ 112 231
+ 127 9397
= 23081 1
+ 51 113
+ 51 9832
= 23084 231
refl 23083
law 23086
subst 23085 113 15782 22919 23087
+ 127 231
+ 51 128
= 23089 23090
spec 18334 51 18335
spec 23091 1 23092
subst 23082 23083 23075 23088 23093
= 23077 128
refl 23076
law 23096
subst 23095 193 231 20449 23097
subst 23079 23080 23075 23094 23098
subst 23078 23076 23075 23099 23097
+ 2888 1
+ 18083 5
= 23102 1
+ 18083 1
= 23104 23090
spec 9401 112 9402
spec 23105 1 23106
subst 23103 23083 23075 23088 23107
= 5777 13
refl 680
law 23110
subst 23109 298 2888 18879 23111
subst 23068 23101 23075 23108 23112
subst 23068 23075 23076 23100 23113
subst 23074 193 5 21179 23114
subst 23068 135 17 23073 23115
mp 2163 23067 23116
intro 23117
mp 2200 2792 23118
intro 23119
gen 23120
mp 196 4707 23121
intro 23122
dne 23123
mp 2166 2792 23124
intro 23125
= 112 113
= 1 6732
refl 6724
law 23129
subst 23128 6724 17 20807 23130
subst 23127 0 1 4694 23131
subst 2942 25 5 2792 23132
mp 37 2792 23133
intro 23134
dne 23135
mp 2166 2792 23136
intro 23137
mp 192 23126 23138
intro 23139
dne 23140
mp 2166 2792 23141
intro 23142
gen 23143
mp 107 2792 23144
intro 23145
dne 23146
intro 23147
intro 23148
gen 23149
gen 23150
mp 211 23066 23151
intro 23152
imp 1763 5566
all 23154
imp 206 23155
all 23156
imp 97 89
imp 23158 4626
all 23159
ind 206
mp 97 2792 4658
intro 23162
dne 23163
intro 23164
gen 23165
mp 23160 23161 23166
spec 175 1 2792
spec 174 17 23168
spec 22729 1 2792
= 577 6
imp 23171 89
all 23172
imp 23173 89
imp 650 23174
spec 175 17 2792
spec 23175 1 23176
mp 121 23177 2792
subst 5679 193 5 21179 23178
mp 2166 2792 23179
intro 23180
mp 287 23170 23181
mp 279 23169 23182
subst 22316 193 5 21179 23183
mp 4568 2792 23184
intro 23185
gen 23186
mp 196 4707 23187
intro 23188
dne 23189
mp 5566 2792 23190
intro 23191
spec 97 6 2792
subst 5632 0 1 4694 23193
mp 5566 2792 23194
intro 23195
mp 192 23192 23196
intro 23197
dne 23198
intro 23199
gen 23200
intro 23201
gen 23202
mp 23157 23167 23203
mp 207 23153 23204
intro 23205
imp 23022 89
= 6 193
imp 23208 89
all 23209
imp 23210 89
imp 23207 23211
imp 198 23212
all 23213
imp 1381 89
= 0 193
imp 23216 89
all 23217
imp 23218 89
imp 23215 23219
ind 198
mp 1381 2792 4661
intro 23222
dne 23223
intro 23224
mp 23220 23221 23225
= 193 193
spec 23209 1 2792
refl 193
law 23229
mp 23227 23228 23230
intro 23231
intro 23232
intro 23233
gen 23234
mp 23214 23226 23235
mp 199 23206 23236
intro 23237
spec 110 1 2792
spec 109 5 23239
subst 2949 5 1 2792 2980
mp 1366 23240 23241
mp 204 13819 23242
mp 2633 13814 23243
intro 23244
intro 23245
gen 23246
gen 23247
mp 190 23238 23248
intro 23249
nz 1
law 23251
= 23020 6722
+ 1 6
= 23254 15413
= 6 0
imp 23255 23256
+ 1 168
= 23258 13
= 168 5
imp 23259 23260
all 23261
spec 46 193 2792
spec 23262 0 23263
spec 23257 5 23264
= 23035 1
= 1 6724
refl 6722
law 23268
subst 23267 6722 5 6981 23269
subst 20387 5 6722 23270 2792
+ 17 9397
= 23272 1
+ 17 231
= 23274 20397
spec 18177 51 18178
spec 23275 1 23276
subst 23273 9399 20384 20395 23277
= 23035 25
subst 23279 193 231 20449 23040
subst 23266 19333 20384 23278 23280
subst 23266 20384 7 20426 23281
subst 23266 7 6722 23271 23282
mp 23253 23265 23283
mp 23022 23252 23284
mp 89 2792 23285
intro 23286
gen 23287
mp 179 2792 23288
intro 23289
dne 23290
intro 23291
gen 23292
mp 182 23250 23293
intro 23294
spec 22598 1 2792
+ 298 5
= 23297 193
= 1 135
refl 25
law 23300
subst 23299 25 5 2792 23301
subst 2949 5 25 23302 2980
= 23297 1
+ 51 42
s 25
s 135
= 1 23307
= 23307 1
+ 42 51
+ 5 112
+ 23311 51
= 23312 1
+ 1 20388
spec 19334 17 19336
+ 1 20406
+ 5 18862
= 23317 8
refl 23316
law 23319
subst 23318 20406 20388 20802 23320
+ 23311 1
= 23322 18175
spec 22 17 17898
spec 23323 51 23324
subst 23313 23316 23314 23321 23325
subst 23313 23314 23305 23315 23326
s 42
= 1 23312
+ 42 0
s 23330
+ 23311 0
s 23332
= 23333 193
add0 42
law 23335
refl 23331
law 23337
subst 23334 23330 42 23336 23338
addS 42 0
law 23340
subst 23313 23331 23328 23339 23341
refl 23310
law 23343
subst 23329 23310 23328 23342 23344
= 23307 193
spec 15783 1 15784
refl 23306
law 23348
subst 23346 25 42 23347 23349
subst 23309 23328 23310 23345 23350
subst 23309 23310 23305 23327 23351
subst 23308 23306 23305 23352 23349
+ 2888 5
= 23354 1
+ 51 135
= 23356 231
refl 20397
law 23358
subst 23357 25 42 23347 23359
= 23101 23083
spec 9401 17 9402
spec 23361 1 23362
subst 23355 20397 23305 23360 23363
= 23297 13
refl 169
law 23366
subst 23365 168 20388 20817 23367
subst 23304 20396 23305 23364 23368
subst 23304 23305 23306 23353 23369
subst 23298 25 5 23303 23370
mp 170 23296 23371
intro 23372
mp 22600 2792 23373
intro 23374
gen 23375
mp 107 2792 23376
intro 23377
dne 23378
intro 23379
gen 23380
gen 23381
mp 176 23295 23382
intro 23383
spec 130 1 2792
+ 113 5
= 23386 18
= 9833 113
= 9832 112
imp 23388 23389
= 15478 8
= 15477 5
imp 23391 23392
all 23393
spec 40 113 2792
spec 23394 17 23395
spec 23390 5 23396
+ 9832 17
= 23398 1
+ 1 23311
+ 133 5
= 1 23401
= 23401 1
+ 17 127
+ 23404 5
= 23405 1
+ 5 15782
spec 32 112 18193
+ 17 9832
= 23409 25
refl 18175
law 23411
subst 23410 113 15782 22919 23412
+ 23404 1
+ 17 128
= 23414 23415
spec 17857 112 17858
spec 23416 1 23417
subst 23406 18175 23407 23413 23418
subst 23406 23407 23400 23408 23419
= 23401 13
spec 18322 5 18323
refl 159
law 23423
subst 23421 135 23311 23422 23424
subst 23403 23322 23400 23420 23425
subst 23402 159 23400 23426 23424
+ 15782 5
+ 22841 17
= 23429 1
+ 1 135
+ 5 133
= 23432 8
refl 23431
law 23434
subst 23433 135 23311 23422 23435
+ 22841 1
= 23437 18342
spec 22 112 17898
spec 23438 5 23439
subst 23430 23431 23400 23436 23440
= 23398 42
refl 23386
law 23443
subst 23442 113 15782 22919 23444
subst 23399 23428 23400 23441 23445
subst 23399 23400 159 23427 23446
subst 23399 159 18 2792 23447
mp 23387 23397 23448
mp 114 23385 23449
intro 23450
mp 132 2792 23451
intro 23452
gen 23453
mp 162 2792 23454
intro 23455
dne 23456
intro 23457
gen 23458
gen 23459
gen 23460
mp 167 23384 23461
intro 23462
+ 10833 1
= 23464 146
imp 23465 89
all 23466
imp 23467 89
+ 10835 1
= 23469 10833
imp 23470 89
all 23471
imp 23472 89
+ 10331 10844
+ 10833 23474
= 23475 146
spec 23471 23474 2792
+ 10377 64
+ 10835 23478
= 23479 7188
= 1 17755
refl 490
law 23482
subst 23481 490 127 2792 23483
subst 12369 127 490 23484 12508
* 17755 5
+ 10377 23486
+ 10835 23487
* 17755 1
= 23488 23489
= 1 9832
refl 113
law 23492
subst 23491 113 17 2792 23493
subst 5698 17 113 23494 5700
= 23488 1
+ 10331 10333
+ 10873 23497
+ 64 23498
* 490 113
* 17755 9832
= 1 23501
= 23501 1
+ 5 379
* 23504 15782
+ 17 527
* 23506 22841
= 23507 1
+ 64 10331
+ 10873 10333
+ 23509 23510
+ 7154 10377
+ 8201 10350
+ 23512 23513
= 23514 1
+ 10331 23510
+ 64 23516
+ 10377 23513
+ 7154 23518
= 23519 11097
+ 10377 17829
+ 8201 19849
= 23521 23522
spec 20861 10873 20862
spec 23523 10333 23524
refl 23517
law 23526
subst 23520 23516 23498 23525 23527
+ 23512 1
= 23529 22941
spec 12010 10331 12011
spec 23530 23510 23531
subst 23515 23517 23499 23528 23532
* 5 15782
* 379 15782
+ 23534 23535
* 17 22841
* 527 22841
+ 23537 23538
= 23539 1
+ 23509 23535
+ 23512 23538
= 23542 23529
= 23538 1
+ 10881 10833
+ 8209 10835
= 23546 1
+ 10873 10833
+ 8201 10835
= 23549 17829
refl 23548
law 23551
subst 23550 10833 10333 10838 23552
+ 1 10835
= 23546 23554
refl 23545
law 23556
subst 23555 10881 10873 10886 23557
subst 23547 23548 23510 23553 23558
* 527 8
+ 8209 7137
= 23560 23561
spec 10961 1 10962
spec 23562 112 23563
subst 23544 23545 23510 23559 23564
refl 23541
law 23566
subst 23543 23535 23510 23565 23567
+ 1 23538
= 23539 23569
= 23537 1
+ 59 10331
+ 69 10377
= 23573 20681
refl 23572
law 23575
subst 23574 59 64 11111 23576
spec 72 112 11531
subst 23571 23572 23509 23577 23578
refl 23536
law 23580
subst 23570 23534 23509 23579 23581
subst 23540 23541 23511 23568 23582
* 23506 1
+ 70 7137
= 23584 23585
spec 11145 379 11146
spec 23586 15782 23587
subst 23508 23536 23511 23583 23588
subst 23508 23511 23499 23533 23589
* 23504 113
* 23506 9832
= 23592 23584
refl 23591
law 23594
subst 23593 113 15782 22919 23595
* 1 9832
= 23501 23597
spec 9502 5 9503
refl 23500
law 23600
subst 23598 490 23504 23599 23601
subst 23503 23591 23505 23596 23602
subst 23503 23505 23499 23590 23603
subst 23502 23500 23499 23604 23601
+ 10873 10331
+ 64 23606
+ 10333 23607
+ 8201 10377
+ 7154 23609
+ 10350 23610
= 23611 1
+ 10333 23606
+ 64 23613
+ 10350 23609
+ 7154 23615
= 23616 11097
= 23615 1
+ 10333 10331
+ 10873 23619
+ 10350 10377
+ 8201 23621
= 23622 17829
+ 10350 1
+ 1 10350
= 23624 23625
spec 15 10333 2792
spec 23626 10331 23627
refl 23620
law 23629
subst 23623 23619 23497 23628 23630
+ 10350 17829
+ 8201 23624
= 23632 23633
+ 10371 8
+ 10371 1
+ 5 23636
= 23635 23637
all 23638
spec 34 10333 2792
spec 23639 10873 23640
spec 23634 10331 23641
subst 23618 23620 23498 23631 23642
refl 23614
law 23644
subst 23617 23613 23498 23643 23645
+ 10350 11097
+ 7154 23624
= 23647 23648
spec 23639 64 23640
spec 23649 23606 23650
subst 23612 23614 23499 23646 23651
* 490 1
+ 10331 23653
+ 10333 23654
+ 10350 23487
= 23656 23624
= 23487 1
+ 64 10873
+ 10331 23659
+ 7154 8201
+ 10377 23661
= 23662 1
+ 10331 10873
+ 64 23664
+ 10377 8201
+ 7154 23666
= 23667 11097
spec 20682 10873 20683
refl 23665
law 23670
subst 23668 23664 23606 23669 23671
spec 22942 10873 22943
subst 23663 23665 23607 23672 23673
= 23487 19849
= 23486 1
* 23504 1
* 23506 5
= 23678 1
+ 59 10881
+ 69 8209
= 23681 1
+ 64 10881
+ 7154 8209
= 23684 11097
refl 23683
law 23686
subst 23685 10881 10873 10886 23687
= 23681 11545
refl 23680
law 23690
subst 23689 59 64 11111 23691
subst 23682 23683 23659 23688 23692
spec 23586 1 23587
subst 23679 23680 23659 23693 23694
= 23486 64
refl 23653
law 23697
subst 23696 490 23504 23599 23698
subst 23676 23677 23659 23695 23699
refl 23654
law 23701
subst 23675 23653 23659 23700 23702
subst 23658 23660 23607 23674 23703
refl 23655
law 23705
subst 23657 23654 23607 23704 23706
+ 1 23487
= 23488 23708
+ 10833 23654
refl 23710
law 23711
subst 23709 10833 10333 10838 23712
subst 23496 23655 23608 23707 23713
subst 23496 23608 23499 23652 23714
subst 23496 23499 23500 23605 23715
subst 23490 113 17 23495 23716
subst 23480 490 127 23485 23717
mp 23476 23477 23718
intro 23719
mp 23473 2792 23720
intro 23721
gen 23722
mp 116 2792 23723
intro 23724
dne 23725
mp 23468 2792 23726
intro 23727
gen 23728
mp 131 2792 23729
intro 23730
dne 23731
intro 23732
intro 23733
gen 23734
gen 23735
gen 23736
gen 23737
mp 158 23463 23738
intro 23739
+ 1487 1
= 23741 133
imp 23742 89
all 23743
imp 23744 89
+ 5159 1
= 23746 1487
imp 23747 89
all 23748
imp 23749 89
+ 1487 8
= 23751 133
spec 23748 8 2792
+ 5159 18
= 23754 15782
+ 17755 1
= 23754 23756
= 23754 1
+ 112 379
+ 5 23759
+ 1 23760
+ 490 113
+ 17755 9832
= 1 23763
= 23763 1
+ 23504 15782
+ 23506 22841
= 23767 1
+ 1 23759
+ 5 23769
spec 32 23759 18193
+ 379 15782
+ 5 23772
+ 527 22841
+ 17 23774
= 23775 25
= 23774 1
+ 1 1487
+ 5 5159
= 23779 8
spec 9502 112 9503
refl 23778
law 23782
subst 23780 1487 23759 23781 23783
+ 527 8
+ 5 1556
= 23785 23786
spec 9363 1 9364
spec 23787 112 23788
subst 23777 23778 23769 23784 23789
refl 23773
law 23791
subst 23776 23772 23769 23790 23792
+ 23506 1
+ 17 1556
= 23794 23795
spec 17857 379 17858
spec 23796 15782 23797
subst 23768 23773 23770 23793 23798
subst 23768 23770 23761 23771 23799
+ 23504 113
+ 23506 9832
= 23802 23794
refl 23801
law 23804
subst 23803 113 15782 22919 23805
+ 1 9832
= 23763 23807
refl 23762
law 23809
subst 23808 490 23504 23599 23810
subst 23765 23801 23766 23806 23811
subst 23765 23766 23761 23800 23812
subst 23764 23762 23761 23813 23810
+ 23759 13
+ 127 527
+ 23816 17907
= 23817 1
+ 1 23504
+ 112 23819
+ 5 23506
+ 127 23821
= 23822 1
+ 112 23504
+ 1 23824
+ 127 23506
+ 5 23826
= 23827 8
+ 127 25
= 23829 23415
spec 18334 5 18335
spec 23830 379 23831
refl 23825
law 23833
subst 23828 23824 23760 23832 23834
spec 18343 23504 18344
subst 23823 23825 23761 23835 23836
+ 379 13
+ 112 23838
+ 527 17907
+ 127 23840
= 23841 128
= 23840 1
+ 1 490
+ 5 17755
= 23845 8
refl 23844
law 23847
subst 23846 490 23504 23599 23848
spec 23787 5 23788
subst 23843 23844 23819 23849 23850
refl 23839
law 23852
subst 23842 23838 23819 23851 23853
+ 23816 1
+ 127 1556
= 23855 23856
+ 490 1
= 23858 18331
all 23859
spec 23 112 2792
spec 23860 379 23861
spec 23857 13 23862
subst 23818 23839 23820 23854 23863
subst 23818 23820 23761 23837 23864
+ 23759 8
+ 23816 18
= 23867 23855
refl 23866
law 23869
subst 23868 8 13 18135 23870
+ 1 18
= 23754 23872
refl 23751
law 23874
subst 23873 1487 23759 23781 23875
subst 23758 23866 23815 23871 23876
subst 23758 23815 23761 23865 23877
subst 23758 23761 23762 23814 23878
subst 23757 113 17 23495 23879
subst 23755 490 127 23485 23880
mp 23752 23753 23881
intro 23882
mp 23750 2792 23883
intro 23884
gen 23885
mp 116 2792 23886
intro 23887
dne 23888
mp 23745 2792 23889
intro 23890
gen 23891
mp 131 2792 23892
intro 23893
dne 23894
intro 23895
intro 23896
gen 23897
gen 23898
gen 23899
gen 23900
mp 145 23740 23901
intro 23902
= 9834 17
spec 22513 8 2792
+ 379 18
= 23906 1
= 23906 13
= 1 15477
subst 23909 9832 112 2792 15606
subst 5080 112 9832 23910 5082
+ 1 22841
+ 15477 5
= 1 23913
= 23913 1
+ 15779 5
= 23916 1
+ 5 12484
spec 32 127 18193
+ 17 490
= 23920 25
spec 11990 1 11991
refl 18342
law 23923
subst 23921 128 12484 23922 23924
+ 15779 1
+ 17 940
= 23926 23927
spec 17857 127 17858
spec 23928 1 23929
subst 23917 18342 23918 23925 23930
subst 23917 23918 23912 23919 23931
= 23913 13
spec 11990 5 11991
refl 9833
law 23935
subst 23933 9832 22841 23934 23936
subst 23915 23437 23912 23932 23937
subst 23914 9833 23912 23938 23936
+ 127 13
+ 379 17907
= 23941 1
+ 5 15477
= 23943 8
refl 23807
law 23945
subst 23944 9832 22841 23934 23946
all 23787
spec 34 127 2792
spec 23948 1 23949
spec 18333 5 23950
subst 23942 23807 23912 23947 23951
= 23906 940
refl 9834
law 23954
subst 23953 8 13 18135 23955
subst 23907 23940 23912 23952 23956
subst 23907 23912 9833 23939 23957
subst 23908 9832 112 23911 23958
subst 23907 113 17 23495 23959
mp 23904 23905 23960
intro 23961
mp 22515 2792 23962
intro 23963
gen 23964
mp 116 2792 23965
intro 23966
dne 23967
mp 17436 2792 23968
intro 23969
gen 23970
mp 116 2792 23971
intro 23972
dne 23973
intro 23974
intro 23975
gen 23976
gen 23977
gen 23978
mp 126 23903 23979
intro 23980
= 6722 1
spec 106 0 2792
= 6724 1
subst 23984 5 1 2792 6981
mp 23982 23983 23985
intro 23986
intro 23987
gen 23988
gen 23989
mp 111 23981 23990
intro 23991
= 15429 193
spec 100 51 2792
= 1 6
subst 23995 193 231 20449 23230
subst 20435 231 193 23996 20433
mp 23993 23994 23997
intro 23998
gen 23999
mp 103 23992 24000
intro 24001
spec 95 1 2792
spec 3 1 2792
mp 3 24003 24004
intro 24005
gen 24006
mp 98 24002 24007
intro 24008
= 15413 1
spec 90 0 2792
mp 24010 24011 20439
intro 24012
gen 24013
mp 93 24009 24014
intro 24015
* 69 193
* 17 221
= 24017 24018
imp 84 24019
all 24020
* 1 0
* 5 24022
= 1454 24023
ind 84
* 69 0
= 24026 1
* 5 0
* 17 0
= 24029 70
= 1 24028
mul0 1
law 24032
refl 24022
law 24034
subst 24031 24022 0 24033 24035
refl 24028
law 24037
subst 24030 0 24022 24036 24038
= 1 24029
mul0 5
law 24041
subst 24040 24028 0 24042 24038
subst 4652 24028 24023 24039 24043
mul0 59
law 24045
subst 24027 0 24023 24044 24046
mp 24024 24025 24047
* 363 6
= 24049 1
+ 82 69
* 363 5
+ 24052 363
= 24053 1
+ 83 69
+ 21102 363
= 24056 1
+ 59 5
* 17 24058
+ 69 17
* 112 24060
= 24061 253
= 1 22815
mulS 5 1
law 24064
refl 221
law 24066
subst 24063 221 24058 24065 24067
refl 24059
law 24069
subst 24062 24058 221 24068 24070
= 1 24061
+ 69 1
* 112 24073
+ 21102 253
= 24074 24075
spec 18732 59 18733
spec 24076 5 24077
subst 24072 24059 24055 24078 24070
subst 24057 24059 24018 24071 24079
= 24053 20193
refl 24051
law 24082
subst 24081 82 83 2792 24083
subst 24054 24055 24018 24080 24084
mulS 69 1
law 24086
subst 24050 24051 24018 24085 24087
intro 24088
gen 24089
mp 24021 24048 24090
gen 24091
gen 24092
mp 87 24016 24093
intro 24094
* 8448 5
= 24096 1
* 1 18
* 5 8448
= 24099 1
+ 11108 64
+ 10331 7154
= 24102 1
+ 70 64
+ 148 7154
+ 148 1
= 24105 24106
spec 66 1 2792
spec 65 5 24108
refl 24104
law 24110
subst 24107 64 59 24109 24111
= 24102 22895
spec 65 17 24108
refl 24101
law 24115
subst 24113 11108 70 24114 24116
subst 24103 24104 77 24112 24117
* 5 113
+ 10331 59
= 24119 24120
spec 73 17 17996
spec 24121 5 24122
subst 24100 24101 77 24118 24123
* 8448 1
* 1 8448
= 24125 24126
spec 66 18 2792
spec 24127 1 24128
subst 24097 24098 77 24124 24129
gen 24130
gen 24131
gen 24132
mp 81 24095 24133
intro 24134
* 17 23020
+ 69 220
= 24136 24137
imp 72 24138
all 24139
* 5 15413
+ 59 24028
= 24141 24142
ind 72
* 17 6722
= 24145 1
= 69 1
+ 59 0
+ 69 0
= 24149 24073
refl 24148
law 24151
subst 24150 0 24028 24043 24152
= 1 24149
add0 59
law 24155
subst 24154 24148 59 24156 24152
subst 24147 24148 24142 24153 24157
= 24145 70
refl 24141
law 24160
subst 24159 15413 1 20439 24161
subst 24146 59 24142 24158 24162
mp 24143 24144 24163
* 112 23035
= 24165 1
* 17 9
* 112 23033
= 24168 1
+ 68 17
* 112 18
+ 24171 112
= 24172 1
+ 71 17
+ 363 148
+ 24175 112
= 24176 1
+ 70 17
+ 69 24178
+ 148 112
+ 363 24180
+ 363 1
= 24181 24182
mulS 17 1
law 24184
subst 22735 220 24178 24185 22737
refl 24179
law 24187
subst 24183 24178 220 24186 24188
+ 24175 1
+ 363 24106
= 24190 24191
+ 12184 5
+ 24193 1
+ 12184 8
= 24194 24195
all 24196
spec 23 69 2792
spec 24197 70 24198
spec 24192 17 24199
subst 24177 24179 24137 24189 24200
= 24172 15782
refl 24170
law 24203
subst 24202 68 71 2792 24204
subst 24173 24174 24137 24201 24205
mulS 17 8
law 24207
subst 24169 24170 24137 24206 24208
= 24165 253
refl 24136
law 24211
subst 24210 23020 9 23038 24212
subst 24166 24167 24137 24209 24213
intro 24214
gen 24215
mp 24140 24164 24216
gen 24217
gen 24218
mp 75 24135 24219
intro 24220
= 221 21961
imp 65 24222
all 24223
= 24022 48
ind 65
= 24028 1
* 0 5
= 1 24228
spec 49 1 2792
refl 48
law 24231
subst 24229 48 0 24230 24232
subst 24227 0 48 24233 24033
mp 24225 24226 24234
= 22815 1
= 24060 1
+ 64 5
= 1 14868
spec 62 1 2792
spec 61 5 24240
refl 21961
law 24242
subst 24239 21961 24238 24241 24243
= 24060 42
refl 24058
law 24246
subst 24245 59 64 2792 24247
subst 24237 24238 21961 24244 24248
subst 24236 24058 21961 24249 24065
intro 24250
gen 24251
mp 24224 24235 24252
gen 24253
mp 67 24221 24254
intro 24255
* 6 193
+ 221 193
= 24257 24258
imp 61 24259
all 24260
+ 24022 0
= 22084 24262
ind 61
= 22088 1
+ 24028 0
= 1 24266
add0 24022
law 24268
refl 24262
law 24270
subst 24267 24262 24022 24269 24271
subst 4652 24022 24262 24272 24036
subst 24265 0 24262 24273 22092
mp 24263 24264 24274
* 168 6
= 24276 1
+ 753 168
= 24278 1
+ 60 6
+ 69 5
+ 24281 168
= 24282 1
+ 60 5
s 24284
+ 24281 17
s 24286
= 24287 1
+ 24058 1
s 24289
+ 24060 5
s 24291
= 24292 1
+ 24058 193
+ 24060 6
= 24295 23254
refl 24294
law 24297
subst 24296 24058 221 24068 24298
= 1 24295
addS 24058 1
law 24301
subst 24300 24294 24290 24302 24298
subst 24293 24294 24258 24299 24303
= 24287 193
+ 24281 1
+ 24073 5
= 24306 24307
+ 460 1
+ 24182 5
= 24309 24310
all 24311
spec 29 59 2792
spec 24312 1 24313
spec 24308 5 24314
refl 24285
law 24316
subst 24305 24284 24289 24315 24317
subst 24288 24290 24258 24304 24318
addS 60 5
law 24320
subst 24283 24285 24258 24319 24321
= 24278 23258
subst 24323 58 60 2792 22208
subst 24279 24280 24258 24322 24324
mulS 6 1
law 24326
subst 24277 22206 24258 24325 24327
intro 24328
gen 24329
mp 24261 24275 24330
gen 24331
mp 63 24256 24332
intro 24333
* 51 193
= 24335 193
imp 56 24336
all 24337
* 51 0
= 24339 0
ind 56
mul0 51
law 24342
mp 24340 24341 24343
* 51 6
= 24345 1
+ 55 51
+ 734 51
= 24348 1
+ 55 0
s 24350
+ 734 0
s 24352
= 24353 1
s 55
= 735 193
refl 24355
law 24357
subst 24356 55 1 2792 24358
= 24353 193
add0 55
law 24361
refl 24351
law 24363
subst 24360 24350 55 24362 24364
subst 24354 24355 193 24359 24365
addS 55 0
law 24367
subst 24349 24351 193 24366 24368
mulS 51 1
law 24370
subst 24346 24347 193 24369 24371
intro 24372
gen 24373
mp 24338 24344 24374
mp 57 24334 24375
intro 24376
= 2943 1
+ 24022 1
+ 24028 5
= 24380 1
= 24380 13
refl 24379
law 24383
subst 24382 24022 0 24033 24384
subst 24381 2 1 24004 24385
mulS 1 0
law 24387
subst 24378 24379 1 24386 24388
gen 24389
mp 54 24377 24390
intro 24391
* 0 193
= 24393 0
imp 49 24394
all 24395
* 0 0
= 24397 0
ind 49
mul0 0
law 24400
mp 24398 24399 24401
* 0 6
= 24403 1
+ 48 0
+ 24228 0
= 24406 1
add0 48
law 24408
subst 24407 48 0 2792 24409
mulS 0 1
law 24411
subst 24404 24405 0 24410 24412
intro 24413
gen 24414
mp 24396 24402 24415
mp 50 24392 24416
intro 24417
= 113 25
imp 24419 5671
= 128 8
imp 24421 22748
all 24422
spec 40 17 2792
spec 24423 5 24424
spec 24420 1 24425
= 135 1
= 23311 1
spec 14 5 20432
subst 24428 13 8 24429 2792
subst 24427 42 8 24430 23347
mp 36 24426 24431
intro 24432
gen 24433
gen 24434
gen 24435
mp 47 24418 24436
intro 24437
+ 17 193
= 24439 23020
imp 24440 37
imp 38 24441
all 24442
= 6722 15413
imp 24444 104
ind 38
subst 23984 15413 1 20439 2792
subst 4097 6722 1 24447 23270
intro 24448
mp 24445 24446 24449
= 23306 9
inj 25 8
law 24452
+ 112 6
= 24454 1
subst 24455 23020 9 23038 2792
= 1 24454
addS 17 1
law 24458
refl 24439
law 24460
subst 24457 24439 23306 24459 24461
subst 23309 24439 9 24456 24462
mp 24451 24453 24463
mp 36 2792 24464
intro 24465
intro 24466
gen 24467
mp 24443 24450 24468
gen 24469
gen 24470
mp 41 24438 24471
intro 24472
+ 112 18
= 24474 1
+ 8448 5
= 24476 1
+ 17907 1
+ 17 112
+ 24479 1
= 24480 18594
spec 17857 17 17858
spec 24481 1 24482
= 24476 13
spec 15783 5 15784
refl 19
law 24486
subst 24484 18 17907 24485 24487
subst 24477 24478 31 24483 24488
= 1 24476
+ 8448 1
= 24491 18593
spec 9836 5 9837
spec 24492 1 24493
subst 24490 19 20 24494 24487
subst 24475 19 31 24489 24495
gen 24496
gen 24497
gen 24498
mp 35 24473 24499
intro 24500
+ 17 13
+ 135 17
= 1 24503
spec 9836 1 9837
spec 17856 5 24505
refl 26
law 24507
subst 24504 26 24502 24506 24508
= 24474 113
refl 20
law 24511
subst 24510 8 13 18135 24512
subst 24475 24502 26 24509 24513
subst 24477 20 26 24514 24494
gen 24515
gen 24516
gen 24517
mp 30 24501 24518
intro 24519
+ 18 193
+ 17 23020
= 24521 24522
imp 21 24523
all 24524
+ 8 0
+ 5 15413
= 24526 24527
ind 21
+ 18 0
= 24530 1
= 18 25
= 1 6722
refl 15413
law 24534
subst 24533 15413 1 20439 24535
subst 24532 1 15413 24536 6565
add0 8
law 24538
subst 24531 8 24527 24537 24539
mp 24528 24529 24540
+ 8448 6
= 24542 1
s 19
s 24476
= 24545 1
s 20
s 24474
= 24548 1
+ 17 9
+ 112 23033
= 24551 113
refl 24550
law 24553
subst 24552 9 23020 23041 24554
= 1 24551
addS 17 8
law 24557
subst 24556 24550 24547 24558 24554
subst 24549 24550 24522 24555 24559
= 24545 193
refl 24544
law 24562
subst 24561 19 20 2792 24563
subst 24546 24547 24522 24560 24564
addS 18 1
law 24566
subst 24543 24544 24522 24565 24567
intro 24568
gen 24569
mp 24525 24541 24570
gen 24571
gen 24572
mp 24 24520 24573
intro 24574
= 23020 20379
imp 14 24576
all 24577
= 15413 2
ind 14
= 1 13423
refl 2
law 24582
subst 24581 2 1 24004 24583
subst 23982 1 2 24584 20439
mp 24579 24580 24585
s 13
= 1 20382
spec 11 1 2792
spec 10 5 24589
subst 24588 20379 24587 24590 20451
= 23033 193
refl 9
law 24593
subst 24592 8 13 2792 24594
subst 23034 24587 20379 24591 24595
subst 23266 9 20379 24596 23038
intro 24597
gen 24598
mp 24578 24586 24599
gen 24600
mp 16 24575 24601
intro 24602
+ 6 193
s 23020
= 24604 24605
imp 10 24606
all 24607
+ 193 0
= 24609 20436
ind 10
+ 6 0
= 24612 1
subst 23208 1 15413 24536 23230
add0 193
law 24615
subst 24613 193 20436 24614 24616
mp 24610 24611 24617
+ 168 6
= 24619 1
s 7
s 20385
= 24622 1
s 9
s 23033
= 24625 193
refl 24624
law 24627
subst 24626 9 23020 23041 24628
= 24622 193
refl 24621
law 24631
subst 24630 7 9 2792 24632
subst 24623 24624 24605 24629 24633
addS 6 1
law 24635
subst 24620 24621 24605 24634 24636
intro 24637
gen 24638
mp 24608 24618 24639
gen 24640
mp 12 24603 24641
intro 24642
+ 0 193
= 24644 193
imp 3 24645
all 24646
ind 3
mp 4244 24648 4390
+ 0 6
= 24650 1
s 2
s 13423
= 24653 193
refl 24652
law 24655
subst 24654 2 1 2792 24656
addS 0 1
law 24658
subst 24651 24652 193 24657 24659
intro 24660
gen 24661
mp 24647 24649 24662
mp 4 24643 24663"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 11
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 11 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n12 : Nat, ((n9 = ((n12 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, (((n12 + n17) = n8) → False)) → False) → (((n12 + n13) = n8) → ((((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = n12) → False)) → False) → (n14 = 0)) → ((((∀ n17 : Nat, (((n12 + n17) = n8) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n12 + n17) = n8) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n8) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n8) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n12) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n12) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n12) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n14) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n10))) → False)) → False) → (((∀ n17 : Nat, ((n9 = ((n17 * (Nat.succ ((Nat.succ n12) * n10))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 + (n14 * n15))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n10))) → False)) → False) → (((∀ n17 : Nat, ((n9 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n10))) + (n16 + (n14 * n15)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n10))) → False)) → False) → (((∀ n12 : Nat, ((n9 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n10))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n11)) → False)) → False) → False)) → False))))))))) → (((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n8 + n13) = n3) → False)) → False) → (((n8 + n9) = n3) → ((((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = n8) → False)) → False) → (n10 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = n3) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = n3) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n3) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n3) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n3) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n10) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 + (n10 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (n12 + (n10 * n11)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n7)) → False)) → False) → False)) → False) → (n7 = n6))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((n5 + n10) = 0) → False)) → False) → (((n5 + n6) = 0) → ((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (n7 = 0)) → ((((∀ n10 : Nat, (((n5 + n10) = 0) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n5 + n10) = 0) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = 0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n5) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n7) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n4)) → False)) → False) → False)) → False) → (n4 = (Nat.succ 0))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((n5 + n10) = (Nat.succ 0)) → False)) → False) → (((n5 + n6) = (Nat.succ 0)) → ((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n5) → False)) → False) → (n7 = 0)) → ((((∀ n10 : Nat, (((n5 + n10) = (Nat.succ 0)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n5 + n10) = (Nat.succ 0)) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ 0)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n5) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n7) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n4)) → False)) → False) → False)) → False) → (n4 = (Nat.succ (Nat.succ 0))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (n2 = (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n12 : Nat, (n9 = ((n12 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, ((n12 + n17) = n8)) → (((n12 + n13) = n8) → ((((∃ n17 : Nat, (((Nat.succ n8) + n17) = n12)) → (n14 = 0)) ∧ ((∃ n17 : Nat, ((n12 + n17) = n8)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n12 + n17) = n8) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n8)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n8) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n12)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n12) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n12) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n14) = n18))))))))))) → (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n15)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n12) * n10)))) ∧ (∃ n17 : Nat, (n9 = ((n17 * (Nat.succ ((Nat.succ n12) * n10))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 + (n14 * n15))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n10)))) ∧ (∃ n17 : Nat, (n9 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n10))) + (n16 + (n14 * n15)))))))))))))))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n10)))) ∧ (∃ n12 : Nat, (n9 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n10))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n11)))))))))))) → ((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n8 + n13) = n3)) → (((n8 + n9) = n3) → ((((∃ n13 : Nat, (((Nat.succ n3) + n13) = n8)) → (n10 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n3)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = n3) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n3)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n3) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n3) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n10) = n14))))))))))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 + (n10 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (n12 + (n10 * n11)))))))))))))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n7)))) → (n7 = n6))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, ((n5 + n10) = 0)) → (((n5 + n6) = 0) → ((((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (n7 = 0)) ∧ ((∃ n10 : Nat, ((n5 + n10) = 0)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n5 + n10) = 0) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = 0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n5)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n7) = n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n4)))) → (n4 = (Nat.succ 0))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, ((n5 + n10) = (Nat.succ 0))) → (((n5 + n6) = (Nat.succ 0)) → ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n5)) → (n7 = 0)) ∧ ((∃ n10 : Nat, ((n5 + n10) = (Nat.succ 0))) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n5 + n10) = (Nat.succ 0)) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n5)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n7) = n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n4)))) → (n4 = (Nat.succ (Nat.succ 0)))))))))))))))))) :=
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
