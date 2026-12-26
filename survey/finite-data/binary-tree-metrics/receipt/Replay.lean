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
+ 4 2
= 82 40
imp 83 10
all 84
imp 85 10
v n13
* 5 87
s 88
= 3 89
imp 90 10
all 91
imp 92 10
v n14
* 2 89
+ 95 0
= 94 96
imp 97 10
all 98
imp 99 10
imp 100 10
imp 93 101
imp 102 10
v n11
* 5 104
s 105
= 25 106
imp 107 10
all 108
imp 109 10
v n12
* 2 106
+ 112 14
= 111 113
imp 114 10
all 115
imp 116 10
imp 117 10
imp 110 118
imp 119 10
v n9
* 5 121
s 122
= 32 123
imp 124 10
all 125
imp 126 10
v n10
* 2 123
+ 129 6
= 128 130
imp 131 10
all 132
imp 133 10
imp 134 10
imp 127 135
imp 136 10
z
= 14 138
s 138
= 6 140
= 2 138
imp 142 10
imp 141 143
imp 144 10
imp 145 10
imp 139 146
imp 147 10
imp 148 10
s 40
+ 150 2
= 151 111
imp 152 10
all 153
imp 154 10
s 33
+ 156 2
= 157 111
imp 158 10
all 159
imp 160 10
s 26
+ 162 2
v n21
* 150 164
s 165
= 163 166
imp 167 10
all 168
imp 169 10
v n22
* 2 166
+ 172 26
= 171 173
imp 174 10
all 175
imp 176 10
imp 177 10
imp 170 178
imp 179 10
v n5
s 181
+ 182 2
* 156 164
s 184
= 183 185
imp 186 10
all 187
imp 188 10
* 2 185
+ 190 181
= 171 191
imp 192 10
all 193
imp 194 10
imp 195 10
imp 189 196
imp 197 10
+ 5 2
v n19
* 150 200
s 201
= 199 202
imp 203 10
all 204
imp 205 10
v n20
* 2 202
+ 208 4
= 207 209
imp 210 10
all 211
imp 212 10
imp 213 10
imp 206 214
imp 215 10
* 156 200
s 217
= 3 218
imp 219 10
all 220
imp 221 10
* 2 218
+ 223 0
= 207 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 222 229
imp 230 10
v n17
* 150 232
s 233
= 25 234
imp 235 10
all 236
imp 237 10
v n18
* 2 234
+ 240 14
= 239 241
imp 242 10
all 243
imp 244 10
imp 245 10
imp 238 246
imp 247 10
* 156 232
s 249
= 32 250
imp 251 10
all 252
imp 253 10
* 2 250
+ 255 6
= 239 256
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
+ 181 4
s 264
= 128 265
+ 0 14
= 121 267
= 40 31
imp 269 10
s 2
= 40 271
imp 270 272
imp 273 10
imp 268 274
imp 275 10
imp 276 10
imp 266 277
imp 278 10
imp 279 10
imp 263 280
imp 281 10
imp 282 10
imp 248 283
imp 284 10
imp 285 10
imp 231 286
imp 287 10
imp 288 10
imp 216 289
imp 290 10
imp 291 10
imp 198 292
imp 293 10
imp 294 10
imp 180 295
imp 296 10
imp 297 10
imp 161 298
imp 299 10
imp 300 10
imp 155 301
imp 302 10
imp 303 10
all 304
imp 305 10
imp 306 10
all 307
imp 308 10
imp 309 10
all 310
imp 311 10
imp 312 10
all 313
imp 314 10
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
imp 321 10
all 322
imp 323 10
imp 324 10
all 325
imp 326 10
imp 149 327
imp 137 328
imp 120 329
imp 103 330
imp 86 331
all 332
all 333
all 334
all 335
= 3 123
imp 337 10
all 338
imp 339 10
+ 129 0
= 128 341
imp 342 10
all 343
imp 344 10
imp 345 10
imp 340 346
imp 347 10
* 5 33
s 349
= 25 350
imp 351 10
all 352
imp 353 10
* 2 350
+ 355 14
= 40 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 354 361
imp 362 10
* 5 181
s 364
= 32 365
imp 366 10
all 367
imp 368 10
* 2 365
+ 370 6
= 26 371
imp 372 10
all 373
imp 374 10
imp 375 10
imp 369 376
imp 377 10
= 6 24
+ 140 2
= 380 14
imp 381 10
all 382
imp 383 10
+ 6 2
= 385 0
imp 386 10
all 387
imp 388 10
imp 389 10
imp 384 390
imp 391 10
imp 392 10
imp 379 393
imp 394 10
imp 378 395
imp 363 396
imp 348 397
imp 336 398
all 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
all 407
all 408
imp 409 10
imp 81 410
imp 411 10"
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
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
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
imp 229 369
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
* 283 364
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
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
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
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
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
imp 264 497
imp 229 498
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
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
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
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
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
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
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
imp 699 325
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
= 128 690
imp 717 89
all 718
imp 719 89
v n13
* 561 721
s 722
= 665 723
imp 724 89
all 725
imp 726 89
v n14
* 1 723
+ 729 112
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
v n11
* 561 738
s 739
= 169 740
imp 741 89
all 742
imp 743 89
v n12
* 1 740
+ 746 17
= 745 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 744 752
imp 753 89
v n9
* 561 755
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n10
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
= 17 0
= 5 51
imp 773 192
imp 774 89
imp 775 89
imp 772 776
imp 777 89
imp 778 89
s 690
+ 780 1
= 781 745
imp 782 89
all 783
imp 784 89
s 519
+ 786 1
= 787 745
imp 788 89
all 789
imp 790 89
s 512
+ 792 1
v n21
* 780 794
s 795
= 793 796
imp 797 89
all 798
imp 799 89
v n22
* 1 796
+ 802 512
= 801 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 800 808
imp 809 89
+ 563 1
* 786 794
s 812
= 811 813
imp 814 89
all 815
imp 816 89
* 1 813
+ 818 364
= 801 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 817 824
imp 825 89
v n19
* 780 827
s 828
= 562 829
imp 830 89
all 831
imp 832 89
v n20
* 1 829
+ 835 127
= 834 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 833 841
imp 842 89
* 786 827
s 844
= 665 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 112
= 834 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
v n17
* 780 859
s 860
= 169 861
imp 862 89
all 863
imp 864 89
v n18
* 1 861
+ 867 17
= 866 868
imp 869 89
all 870
imp 871 89
imp 872 89
imp 865 873
imp 874 89
* 786 859
s 876
= 7 877
imp 878 89
all 879
imp 880 89
* 1 877
+ 882 5
= 866 883
imp 884 89
all 885
imp 886 89
imp 887 89
imp 881 888
imp 889 89
+ 364 127
s 891
= 762 892
+ 112 17
= 755 894
= 690 6
imp 896 89
= 690 193
imp 897 898
imp 899 89
imp 895 900
imp 901 89
imp 902 89
imp 893 903
imp 904 89
imp 905 89
imp 890 906
imp 907 89
imp 908 89
imp 875 909
imp 910 89
imp 911 89
imp 858 912
imp 913 89
imp 914 89
imp 843 915
imp 916 89
imp 917 89
imp 826 918
imp 919 89
imp 920 89
imp 810 921
imp 922 89
imp 923 89
imp 791 924
imp 925 89
imp 926 89
imp 785 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 779 953
imp 771 954
imp 754 955
imp 737 956
imp 720 957
all 958
all 959
all 960
all 961
= 665 757
imp 963 89
all 964
imp 965 89
+ 763 112
= 762 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 966 972
imp 973 89
* 561 519
s 975
= 169 976
imp 977 89
all 978
imp 979 89
* 1 976
+ 981 17
= 690 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 980 987
imp 988 89
* 561 364
s 990
= 7 991
imp 992 89
all 993
imp 994 89
* 1 991
+ 996 5
= 512 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 995 1002
imp 1003 89
= 5 168
imp 264 89
imp 225 1006
imp 1007 89
imp 1008 89
imp 1005 1009
imp 1010 89
imp 1004 1011
imp 989 1012
imp 974 1013
imp 962 1014
all 1015
all 1016
all 1017
all 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
hyp
mp 716 1026 1026
mp 1025 1027 1026
intro 1028
intro 1029
= 128 127
imp 1031 89
all 1032
imp 1033 89
+ 364 1
= 1035 364
imp 1036 89
all 1037
imp 1038 89
* 563 762
s 1040
= 562 1041
imp 1042 89
all 1043
imp 1044 89
* 1 1041
+ 1046 127
= 738 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1045 1052
imp 1053 89
* 563 690
s 1055
= 665 1056
imp 1057 89
all 1058
imp 1059 89
* 1 1056
+ 1061 112
= 755 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1060 1067
imp 1068 89
* 563 512
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 519 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 17 283
imp 363 89
imp 493 1086
imp 1087 89
imp 1088 89
imp 1085 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
imp 1054 1093
imp 1039 1094
+ 512 1
= 1096 512
imp 1097 89
all 1098
imp 1099 89
* 792 738
s 1101
= 811 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 364
= 745 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
* 792 755
s 1116
= 169 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 17
= 762 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
* 792 519
s 1131
= 7 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 5
= 690 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
= 5 561
= 8 364
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 225 1151
imp 1152 89
imp 1153 89
imp 1146 1154
imp 1155 89
imp 1145 1156
imp 1130 1157
imp 1115 1158
imp 1100 1159
all 1160
+ 519 1
= 1162 519
imp 1163 89
all 1164
imp 1165 89
* 786 745
s 1167
= 665 1168
imp 1169 89
all 1170
imp 1171 89
* 1 1168
+ 1173 112
= 721 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1172 1179
imp 1180 89
* 786 762
s 1182
= 169 1183
imp 1184 89
all 1185
imp 1186 89
* 1 1183
+ 1188 17
= 738 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
* 786 690
s 1197
= 7 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 5
= 755 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1211 1011
imp 1196 1212
imp 1181 1213
imp 1166 1214
all 1215
all 1216
imp 771 1011
imp 754 1218
imp 737 1219
imp 720 1220
all 1221
all 1222
all 1223
= 128 755
imp 1225 89
all 1226
imp 1227 89
* 561 728
s 1229
= 665 1230
imp 1231 89
all 1232
imp 1233 89
v n15
* 1 1230
+ 1236 112
= 1235 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1234 1242
imp 1243 89
* 561 745
s 1245
= 169 1246
imp 1247 89
all 1248
imp 1249 89
* 1 1246
+ 1251 17
= 721 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1250 1257
imp 1258 89
* 561 762
s 1260
= 7 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 5
= 738 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 1274 1011
imp 1259 1275
imp 1244 1276
imp 1228 1277
all 1278
all 1279
all 1280
imp 379 1281
all 1282
all 1283
= 7 6
imp 1285 89
all 1286
imp 1287 89
= 7 168
imp 1289 89
all 1290
imp 1291 89
imp 1292 1281
= 128 762
imp 1294 89
all 1295
imp 1296 89
* 561 1235
s 1298
= 665 1299
imp 1300 89
all 1301
imp 1302 89
v n16
* 1 1299
+ 1305 112
= 1304 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1303 1311
imp 1312 89
= 169 723
imp 1314 89
all 1315
imp 1316 89
+ 729 17
= 728 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1317 1323
imp 1324 89
= 7 740
imp 1326 89
all 1327
imp 1328 89
+ 746 5
= 745 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 1011
imp 1325 1338
imp 1313 1339
imp 1297 1340
all 1341
all 1342
all 1343
imp 379 1344
all 1345
spec 1346 193 1026
spec 1293 1 1347
spec 92 193 1026
mp 1288 1348 1349
gen 1350
intro 1351
all 1293
imp 1283 1353
all 1354
= 7 0
imp 1356 89
all 1357
imp 1358 89
imp 1359 1224
all 1360
ind 1283
spec 181 1 1026
= 169 0
imp 1364 89
all 1365
imp 1366 89
imp 97 186
imp 1367 1368
= 665 17
imp 1370 89
all 1371
imp 1372 89
= 665 5
imp 1374 89
all 1375
imp 1376 89
imp 108 1377
imp 1373 1378
all 1379
spec 125 193 1026
spec 1380 0 1381
spec 1369 1 1382
mp 1359 1383 1026
spec 97 1 1026
mp 97 1384 1385
mp 180 1363 1386
intro 1387
dne 1388
intro 1389
gen 1390
mp 1361 1362 1391
* 780 801
s 1393
= 793 1394
imp 1395 89
all 1396
imp 1397 89
v n23
* 1 1394
+ 1400 512
= 1399 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1398 1406
imp 1407 89
* 786 801
s 1409
= 811 1410
imp 1411 89
all 1412
imp 1413 89
* 1 1410
+ 1415 364
= 1399 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1414 1421
imp 1422 89
* 780 834
s 1424
= 562 1425
imp 1426 89
all 1427
imp 1428 89
* 1 1425
+ 1430 127
= 794 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1429 1436
imp 1437 89
* 786 834
s 1439
= 665 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 112
= 794 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
* 780 866
s 1454
= 169 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 17
= 827 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
* 786 866
s 1469
= 7 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 5
= 827 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
imp 1483 906
imp 1484 89
imp 1485 89
imp 1468 1486
imp 1487 89
imp 1488 89
imp 1453 1489
imp 1490 89
imp 1491 89
imp 1438 1492
imp 1493 89
imp 1494 89
imp 1423 1495
imp 1496 89
imp 1497 89
imp 1408 1498
imp 1499 89
imp 1500 89
imp 791 1501
imp 1502 89
imp 1503 89
imp 785 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
= 1035 762
imp 1530 89
all 1531
imp 1532 89
* 563 1235
s 1534
= 562 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 127
= 1304 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
* 563 721
s 1549
= 665 1550
imp 1551 89
all 1552
imp 1553 89
* 1 1550
+ 1555 112
= 728 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
* 563 738
s 1564
= 7 1565
imp 1566 89
all 1567
imp 1568 89
* 1 1565
+ 1570 5
= 745 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1569 1576
imp 1577 89
= 112 0
= 17 51
imp 1580 192
imp 1581 89
imp 1582 89
imp 1579 1583
imp 1584 89
imp 1585 89
= 781 721
imp 1587 89
all 1588
imp 1589 89
= 787 721
imp 1591 89
all 1592
imp 1593 89
* 780 1399
s 1595
= 793 1596
imp 1597 89
all 1598
imp 1599 89
v n24
* 1 1596
+ 1602 512
= 1601 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1600 1608
imp 1609 89
* 786 1399
s 1611
= 811 1612
imp 1613 89
all 1614
imp 1615 89
* 1 1612
+ 1617 364
= 1601 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1616 1623
imp 1624 89
= 562 796
imp 1626 89
all 1627
imp 1628 89
+ 802 127
= 801 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
imp 1629 1635
imp 1636 89
= 665 813
imp 1638 89
all 1639
imp 1640 89
+ 818 112
= 801 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1641 1647
imp 1648 89
= 169 829
imp 1650 89
all 1651
imp 1652 89
+ 835 17
= 834 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1653 1659
imp 1660 89
= 7 845
imp 1662 89
all 1663
imp 1664 89
+ 850 5
= 834 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
= 738 892
= 762 894
imp 1675 900
imp 1676 89
imp 1677 89
imp 1674 1678
imp 1679 89
imp 1680 89
imp 1673 1681
imp 1682 89
imp 1683 89
imp 1661 1684
imp 1685 89
imp 1686 89
imp 1649 1687
imp 1688 89
imp 1689 89
imp 1637 1690
imp 1691 89
imp 1692 89
imp 1625 1693
imp 1694 89
imp 1695 89
imp 1610 1696
imp 1697 89
imp 1698 89
imp 1594 1699
imp 1700 89
imp 1701 89
imp 1590 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1586 1728
imp 1578 1729
imp 1563 1730
imp 1548 1731
imp 1533 1732
= 1096 738
imp 1734 89
all 1735
imp 1736 89
* 792 1304
s 1738
= 811 1739
imp 1740 89
all 1741
imp 1742 89
* 1 1739
+ 1744 364
= 859 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
* 792 728
s 1753
= 169 1754
imp 1755 89
all 1756
imp 1757 89
* 1 1754
+ 1759 17
= 1235 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1758 1765
imp 1766 89
* 792 745
s 1768
= 7 1769
imp 1770 89
all 1771
imp 1772 89
* 1 1769
+ 1774 5
= 721 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1773 1780
imp 1781 89
= 127 0
imp 1783 776
imp 1784 89
imp 1785 89
= 781 728
imp 1787 89
all 1788
imp 1789 89
= 787 728
imp 1791 89
all 1792
imp 1793 89
* 780 1601
s 1795
= 793 1796
imp 1797 89
all 1798
imp 1799 89
v n25
* 1 1796
+ 1802 512
= 1801 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1800 1808
imp 1809 89
* 786 1601
s 1811
= 811 1812
imp 1813 89
all 1814
imp 1815 89
* 1 1812
+ 1817 364
= 1801 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1816 1823
imp 1824 89
= 562 1394
imp 1826 89
all 1827
imp 1828 89
+ 1400 127
= 1399 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1829 1835
imp 1836 89
= 665 1410
imp 1838 89
all 1839
imp 1840 89
+ 1415 112
= 1399 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
= 169 1425
imp 1850 89
all 1851
imp 1852 89
+ 1430 17
= 794 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1853 1859
imp 1860 89
= 7 1440
imp 1862 89
all 1863
imp 1864 89
+ 1445 5
= 794 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1865 1871
imp 1872 89
= 745 892
imp 1874 903
imp 1875 89
imp 1876 89
imp 1873 1877
imp 1878 89
imp 1879 89
imp 1861 1880
imp 1881 89
imp 1882 89
imp 1849 1883
imp 1884 89
imp 1885 89
imp 1837 1886
imp 1887 89
imp 1888 89
imp 1825 1889
imp 1890 89
imp 1891 89
imp 1810 1892
imp 1893 89
imp 1894 89
imp 1794 1895
imp 1896 89
imp 1897 89
imp 1790 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1786 1924
imp 1782 1925
imp 1767 1926
imp 1752 1927
imp 1737 1928
all 1929
= 1162 745
imp 1931 89
all 1932
imp 1933 89
= 665 877
imp 1935 89
all 1936
imp 1937 89
+ 882 112
= 866 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
* 786 1235
s 1947
= 169 1948
imp 1949 89
all 1950
imp 1951 89
* 1 1948
+ 1953 17
= 1304 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1952 1959
imp 1960 89
* 786 721
s 1962
= 7 1963
imp 1964 89
all 1965
imp 1966 89
* 1 1963
+ 1968 5
= 728 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1967 1974
imp 1975 89
= 781 1235
imp 1977 89
all 1978
imp 1979 89
= 787 1235
imp 1981 89
all 1982
imp 1983 89
* 780 1801
s 1985
= 793 1986
imp 1987 89
all 1988
imp 1989 89
v n26
* 1 1986
+ 1992 512
= 1991 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1990 1998
imp 1999 89
* 786 1801
s 2001
= 811 2002
imp 2003 89
all 2004
imp 2005 89
* 1 2002
+ 2007 364
= 1991 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2006 2013
imp 2014 89
= 562 1596
imp 2016 89
all 2017
imp 2018 89
+ 1602 127
= 1601 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2019 2025
imp 2026 89
= 665 1612
imp 2028 89
all 2029
imp 2030 89
+ 1617 112
= 1601 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2031 2037
imp 2038 89
= 169 796
imp 2040 89
all 2041
imp 2042 89
+ 802 17
= 801 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2043 2049
imp 2050 89
= 7 813
imp 2052 89
all 2053
imp 2054 89
+ 818 5
= 801 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2062 89
imp 2063 906
imp 2064 89
imp 2065 89
imp 2051 2066
imp 2067 89
imp 2068 89
imp 2039 2069
imp 2070 89
imp 2071 89
imp 2027 2072
imp 2073 89
imp 2074 89
imp 2015 2075
imp 2076 89
imp 2077 89
imp 2000 2078
imp 2079 89
imp 2080 89
imp 1984 2081
imp 2082 89
imp 2083 89
imp 1980 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 779 2110
imp 1976 2111
imp 1961 2112
imp 1946 2113
imp 1934 2114
all 2115
all 2116
= 128 721
imp 2118 89
all 2119
imp 2120 89
* 561 866
s 2122
= 665 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 112
= 827 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
* 561 1304
s 2137
= 169 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 17
= 859 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
= 7 1230
imp 2152 89
all 2153
imp 2154 89
+ 1236 5
= 1235 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
* 780 1991
s 2164
= 793 2165
imp 2166 89
all 2167
imp 2168 89
v n27
* 1 2165
+ 2171 512
= 2170 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2169 2177
imp 2178 89
* 786 1991
s 2180
= 811 2181
imp 2182 89
all 2183
imp 2184 89
* 1 2181
+ 2186 364
= 2170 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
= 562 1796
imp 2195 89
all 2196
imp 2197 89
+ 1802 127
= 1801 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
= 665 1812
imp 2207 89
all 2208
imp 2209 89
+ 1817 112
= 1801 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
= 169 1394
imp 2219 89
all 2220
imp 2221 89
+ 1400 17
= 1399 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2222 2228
imp 2229 89
= 7 1410
imp 2231 89
all 2232
imp 2233 89
+ 1415 5
= 1399 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2234 2240
imp 2241 89
imp 2242 906
imp 2243 89
imp 2244 89
imp 2230 2245
imp 2246 89
imp 2247 89
imp 2218 2248
imp 2249 89
imp 2250 89
imp 2206 2251
imp 2252 89
imp 2253 89
imp 2194 2254
imp 2255 89
imp 2256 89
imp 2179 2257
imp 2258 89
imp 2259 89
imp 791 2260
imp 2261 89
imp 2262 89
imp 785 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 779 2289
imp 2163 2290
imp 2151 2291
imp 2136 2292
imp 2121 2293
all 2294
all 2295
all 2296
spec 2297 112 1026
spec 2117 17 2298
spec 1930 5 2299
spec 1733 1 2300
mp 1228 2301 1026
mp 1244 2302 1026
mp 1259 2303 1026
mp 1274 2304 1026
mp 779 2305 1026
= 25 127
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 493 2311
imp 2312 89
imp 2313 89
imp 1085 2314
imp 2315 89
= 112 561
= 113 364
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 359 2322
imp 2323 89
imp 2324 89
imp 2317 2325
imp 2326 89
= 127 563
= 216 364
imp 2329 89
all 2330
imp 2331 89
= 128 512
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2332 2337
imp 2338 89
imp 2339 89
imp 2328 2340
imp 2341 89
= 364 792
= 216 512
imp 2344 89
all 2345
imp 2346 89
= 1035 519
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2347 2352
imp 2353 89
imp 2354 89
imp 2343 2355
imp 2356 89
= 512 786
= 216 519
imp 2359 89
all 2360
imp 2361 89
= 1096 690
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 2362 2367
imp 2368 89
imp 2369 89
imp 2358 2370
imp 2371 89
= 519 780
= 216 690
imp 2374 89
all 2375
imp 2376 89
= 1162 755
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2377 2382
imp 2383 89
imp 2384 89
imp 2373 2385
imp 2386 89
s 755
= 690 2388
= 216 755
imp 2390 89
all 2391
imp 2392 89
+ 690 1
= 2394 762
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 2401 89
imp 2389 2402
imp 2403 89
s 762
= 755 2405
= 216 762
imp 2407 89
all 2408
imp 2409 89
+ 755 1
= 2411 738
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2410 2416
imp 2417 89
imp 2418 89
imp 2406 2419
imp 2420 89
= 112 563
= 25 512
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 359 2427
imp 2428 89
imp 2429 89
imp 2422 2430
imp 2431 89
= 17 561
imp 493 1151
imp 2434 89
imp 2435 89
imp 2433 2436
imp 2437 89
= 762 1
+ 127 112
= 2440 1
+ 563 17
+ 792 112
= 2443 1
+ 563 561
+ 792 563
= 2446 1
s 892
s 738
= 193 2449
+ 512 364
s 2451
= 1 2452
= 1 738
refl 762
law 2455
subst 2454 762 892 1026 2456
refl 892
law 2458
subst 2453 892 762 2457 2459
refl 2405
law 2461
subst 2450 762 892 2460 2462
+ 127 364
+ 51 2464
+ 51 2465
s 2452
= 1 2467
= 2467 1
+ 2465 51
+ 364 512
+ 51 2471
+ 2472 51
= 2473 1
+ 2464 51
+ 51 2475
+ 2471 51
+ 51 2477
= 2478 216
= 2477 1
+ 51 364
+ 127 2481
+ 364 216
+ 51 1035
= 2483 2484
+ 512 8
+ 5 1096
= 2486 2487
all 2488
spec 34 127 1026
spec 2489 51 2490
spec 2485 364 2491
+ 364 51
+ 127 2493
+ 512 51
+ 364 2495
= 2496 1035
+ 1 512
= 1096 2498
spec 15 364 1026
spec 2499 51 2500
refl 2494
law 2502
subst 2497 2493 2481 2501 2503
+ 2471 1
+ 364 1096
= 2505 2506
+ 512 5
+ 2508 1
= 2509 2486
all 2510
spec 23 127 1026
spec 2511 364 2512
spec 2507 51 2513
subst 2480 2494 2482 2504 2514
subst 2480 2482 2465 2492 2515
refl 2476
law 2517
subst 2479 2475 2465 2516 2518
+ 2472 1
+ 51 2505
= 2520 2521
+ 51 5
+ 2523 1
+ 51 8
= 2524 2525
all 2526
spec 23 51 1026
spec 2527 2464 2528
spec 2522 51 2529
subst 2474 2476 2466 2519 2530
s 2465
= 1 2473
+ 2465 0
s 2534
+ 2472 0
s 2536
= 2537 193
add0 2465
law 2539
refl 2535
law 2541
subst 2538 2534 2465 2540 2542
addS 2465 0
law 2544
subst 2474 2535 2532 2543 2545
refl 2470
law 2547
subst 2533 2470 2532 2546 2548
= 2467 193
= 2452 1
s 2464
= 1 2477
+ 2464 0
s 2554
+ 2471 0
s 2556
= 2557 193
add0 2464
law 2559
refl 2555
law 2561
subst 2558 2554 2464 2560 2562
addS 2464 0
law 2564
subst 2480 2555 2552 2563 2565
refl 2475
law 2567
subst 2553 2475 2552 2566 2568
= 2452 193
spec 2499 127 2500
subst 2570 891 2464 2571 2459
subst 2551 2552 2475 2569 2572
subst 2551 2475 2465 2516 2573
refl 2448
law 2575
subst 2550 892 2465 2574 2576
subst 2469 2532 2470 2549 2577
subst 2469 2470 2466 2531 2578
subst 2468 2448 2466 2579 2576
+ 51 127
+ 2481 2581
+ 51 512
+ 2583 2481
= 2584 1
+ 364 2581
+ 51 2586
+ 512 2481
+ 51 2588
= 2589 216
= 2588 1
+ 51 891
+ 51 2451
= 2593 216
refl 2592
law 2595
subst 2594 891 2464 2571 2596
+ 512 216
+ 51 1096
= 2598 2599
+ 519 8
+ 5 1162
= 2601 2602
all 2603
spec 34 364 1026
spec 2604 51 2605
spec 2600 127 2606
subst 2591 2592 2465 2597 2607
refl 2587
law 2609
subst 2590 2586 2465 2608 2610
+ 2583 1
= 2612 2599
spec 2527 364 2528
spec 2613 2581 2614
subst 2585 2587 2466 2611 2615
+ 2481 561
+ 2583 563
= 2618 2612
= 563 1
+ 127 51
+ 1 364
= 1035 2622
spec 15 127 1026
spec 2623 51 2624
= 1 2493
= 2493 1
+ 127 0
s 2628
+ 364 0
s 2630
= 2631 193
add0 127
law 2633
refl 2629
law 2635
subst 2632 2628 127 2634 2636
addS 127 0
law 2638
subst 2627 2629 561 2637 2639
refl 2621
law 2641
subst 2626 2621 561 2640 2642
subst 2620 2621 2581 2625 2643
refl 2617
law 2645
subst 2619 561 2581 2644 2646
+ 1 563
= 2446 2648
= 792 1
= 1 2495
= 2495 1
+ 512 0
s 2653
= 2654 193
add0 364
law 2656
refl 2631
law 2658
subst 2655 2630 364 2657 2659
addS 364 0
law 2661
subst 2652 2631 563 2660 2662
refl 2493
law 2664
subst 2651 2493 563 2663 2665
subst 2650 2493 2481 2501 2666
refl 2445
law 2668
subst 2649 563 2481 2667 2669
subst 2447 2617 2582 2647 2670
subst 2447 2582 2466 2616 2671
subst 2447 2466 2448 2580 2672
subst 2447 2448 2405 2463 2673
= 793 2446
= 1 112
refl 17
law 2677
subst 2676 17 561 1026 2678
subst 2675 561 17 2679 2669
subst 2444 2445 2405 2674 2680
+ 1 112
= 2682 2443
= 1 127
refl 112
law 2685
subst 2684 112 563 1026 2686
refl 2442
law 2688
subst 2683 563 112 2687 2689
subst 2441 2442 2405 2681 2690
subst 2439 894 2405 2691 1026
mp 2406 1026 2692
= 1 762
refl 755
law 2695
subst 2694 755 2405 2692 2696
spec 220 762 1026
subst 229 2405 755 2697 2698
mp 2410 1026 2699
= 7 738
imp 2701 89
all 2702
imp 2703 89
= 2411 6
imp 2705 89
all 2706
imp 2707 89
+ 762 1
= 2709 168
imp 2710 89
all 2711
imp 2712 89
= 2709 5
imp 2714 89
all 2715
imp 2716 89
imp 186 2717
imp 2713 2718
+ 738 1
= 2720 17
imp 2721 89
all 2722
imp 2723 89
= 2720 5
imp 2725 89
all 2726
imp 2727 89
imp 108 2728
imp 2724 2729
all 2730
spec 125 690 1026
spec 2731 193 2732
spec 2719 762 2733
= 755 1
imp 2735 2717
spec 110 690 1026
spec 2736 193 2737
mp 898 2738 1026
mp 2708 2734 2739
+ 2452 1
= 2741 738
imp 2742 89
all 2743
imp 2744 89
= 7 2452
imp 2746 89
all 2747
imp 2748 89
+ 519 512
s 2750
= 169 2751
imp 2752 89
all 2753
imp 2754 89
+ 2751 1
= 2756 5
imp 2757 89
all 2758
imp 2759 89
imp 2760 186
imp 2755 2761
spec 1380 892 1381
spec 2762 762 2763
= 8 2451
imp 2765 89
all 2766
imp 2767 89
spec 175 1 1026
spec 174 891 2769
= 1035 2451
imp 2771 89
all 2772
imp 2773 89
= 1096 5
imp 2775 89
all 2776
imp 2777 89
imp 2778 108
imp 2426 2779
spec 125 1 1026
spec 124 127 2781
spec 2780 891 2782
mp 1150 2783 1026
= 2464 891
spec 2772 364 1026
= 1 2451
refl 891
law 2788
subst 2787 891 2464 2571 2789
mp 2785 2786 2790
intro 2791
mp 2774 2784 2792
mp 2768 2770 2793
mp 2749 2764 2794
= 892 762
imp 2551 2760
spec 110 892 1026
spec 2797 762 2798
mp 2796 2799 2457
mp 2745 2795 2800
mp 2704 2740 2801
intro 2802
mp 897 1026 1026
mp 898 2803 2804
mp 2415 1026 2805
intro 2806
= 169 738
imp 2808 89
all 2809
imp 2810 89
= 2411 168
imp 2812 89
all 2813
imp 2814 89
= 2709 283
imp 2816 89
all 2817
imp 2818 89
imp 1377 2717
imp 2819 2820
spec 2731 6 2732
spec 2821 762 2822
spec 2736 6 2737
mp 896 2824 1026
mp 2815 2823 2825
= 169 2452
imp 2827 89
all 2828
imp 2829 89
= 665 2751
imp 2831 89
all 2832
imp 2833 89
imp 2760 1377
imp 2834 2835
= 562 17
imp 2837 89
all 2838
imp 2839 89
= 562 5
imp 2841 89
all 2842
imp 2843 89
imp 108 2844
imp 2840 2845
all 2846
spec 125 6 1026
spec 2847 892 2848
spec 2836 762 2849
= 25 2451
imp 2851 89
all 2852
imp 2853 89
= 665 6
imp 2855 89
all 2856
imp 2857 89
imp 121 2858
spec 175 5 1026
spec 2859 891 2860
= 1096 2451
imp 2862 89
all 2863
imp 2864 89
= 113 519
imp 2866 89
all 2867
imp 2868 89
= 1162 5
imp 2870 89
all 2871
imp 2872 89
imp 2873 121
imp 2869 2874
= 128 17
imp 2876 89
all 2877
imp 2878 89
imp 108 635
imp 2879 2880
all 2881
spec 125 5 1026
spec 2882 364 2883
spec 2875 891 2884
mp 2426 2885 1026
= 891 891
spec 2863 127 1026
mp 2887 2888 2789
intro 2889
mp 2865 2886 2890
mp 2854 2861 2891
mp 2830 2850 2892
mp 2745 2893 2800
mp 2811 2826 2894
mp 2415 1026 2895
intro 2896
mp 897 2807 2897
intro 2898
dne 2899
mp 2415 2700 2900
intro 2901
mp 2418 2693 2902
intro 2903
intro 2904
mp 1150 1026 1026
intro 2906
intro 2907
mp 2434 1026 2908
intro 2909
dne 2910
mp 1150 2905 2911
intro 2912
mp 493 1026 1026
intro 2914
intro 2915
mp 2434 1026 2916
intro 2917
dne 2918
mp 493 2913 2919
intro 2920
mp 2435 1026 1026
intro 2922
intro 2923
mp 2437 1026 2924
intro 2925
dne 2926
mp 2435 2921 2927
intro 2928
mp 2433 1026 1026
intro 2930
intro 2931
mp 2437 1026 2932
intro 2933
dne 2934
mp 2433 2929 2935
intro 2936
= 1162 859
imp 2938 89
all 2939
imp 2940 89
= 2394 866
imp 2942 89
all 2943
imp 2944 89
= 7 829
imp 2946 89
all 2947
imp 2948 89
+ 835 5
= 834 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
= 8 512
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 359 2962
imp 2963 89
imp 2964 89
imp 2422 2965
imp 2966 89
imp 2957 2967
imp 1637 2968
imp 1610 2969
imp 2945 2970
= 2411 827
imp 2972 89
all 2973
imp 2974 89
* 2388 1601
s 2976
= 787 2977
imp 2978 89
all 2979
imp 2980 89
* 1 2977
+ 2982 519
= 1801 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2981 2988
imp 2989 89
* 2388 801
s 2991
= 169 2992
imp 2993 89
all 2994
imp 2995 89
* 1 2992
+ 2997 17
= 1399 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2996 3003
imp 3004 89
* 2388 834
s 3006
= 7 3007
imp 3008 89
all 3009
imp 3010 89
* 1 3007
+ 3012 5
= 794 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3011 3018
imp 3019 89
= 5 792
= 8 519
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 225 3026
imp 3027 89
imp 3028 89
imp 3021 3029
imp 3030 89
imp 3020 3031
imp 3005 3032
imp 2990 3033
imp 2975 3034
all 3035
= 2709 834
imp 3037 89
all 3038
imp 3039 89
* 2405 1801
s 3041
= 665 3042
imp 3043 89
all 3044
imp 3045 89
* 1 3042
+ 3047 112
= 1991 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3046 3053
imp 3054 89
* 2405 1399
s 3056
= 169 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 17
= 1601 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
* 2405 794
s 3071
= 7 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 5
= 801 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
imp 3085 1011
imp 3070 3086
imp 3055 3087
imp 3040 3088
all 3089
all 3090
= 7 721
imp 3092 89
all 3093
imp 3094 89
= 128 794
imp 3096 89
all 3097
imp 3098 89
* 561 1991
s 3100
= 665 3101
imp 3102 89
all 3103
imp 3104 89
* 1 3101
+ 3106 112
= 2170 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3105 3112
imp 3113 89
* 561 1601
s 3115
= 169 3116
imp 3117 89
all 3118
imp 3119 89
* 1 3116
+ 3121 17
= 1801 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3120 3127
imp 3128 89
* 561 801
s 3130
= 7 3131
imp 3132 89
all 3133
imp 3134 89
* 1 3131
+ 3136 5
= 1399 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
imp 3144 1011
imp 3129 3145
imp 3114 3146
imp 3099 3147
all 3148
all 3149
all 3150
imp 3095 3151
spec 3152 512 1026
mp 791 3153 1026
spec 3091 127 3154
spec 3036 17 3155
spec 2971 1 3156
= 787 859
imp 3158 89
all 3159
imp 3160 89
= 1162 786
imp 3162 89
all 3163
imp 3164 89
= 2394 780
imp 3166 89
all 3167
imp 3168 89
= 781 5
imp 3170 89
all 3171
imp 3172 89
= 2394 5
imp 3174 89
all 3175
imp 3176 89
imp 3173 3177
imp 3169 3178
= 2411 17
imp 3180 89
all 3181
imp 3182 89
= 2411 5
imp 3184 89
all 3185
imp 3186 89
imp 108 3187
imp 3183 3188
all 3189
spec 125 512 1026
spec 3190 792 3191
spec 3179 1304 3192
spec 102 512 1026
mp 3165 3193 3194
+ 745 1
= 3196 859
imp 3197 89
all 3198
imp 3199 89
+ 721 1
= 3201 5
imp 3202 89
all 3203
imp 3204 89
imp 3205 3173
imp 1590 3206
+ 2388 1
= 3208 17
imp 3209 89
all 3210
imp 3211 89
= 3208 5
imp 3213 89
all 3214
imp 3215 89
imp 108 3216
imp 3212 3217
all 3218
spec 125 792 1026
spec 3219 738 3220
spec 3207 1304 3221
mp 791 3222 1026
mp 3200 3223 1026
mp 3161 3195 3224
mp 2941 3157 3225
mp 1423 3226 1026
mp 1453 3227 1026
mp 1483 3228 1026
mp 2438 2937 3229
intro 3230
mp 2426 1026 1026
intro 3232
intro 3233
mp 2428 1026 3234
intro 3235
dne 3236
mp 2426 3231 3237
intro 3238
mp 359 1026 1026
intro 3240
intro 3241
mp 2428 1026 3242
intro 3243
dne 3244
mp 359 3239 3245
intro 3246
mp 2429 1026 1026
intro 3248
intro 3249
mp 2431 1026 3250
intro 3251
dne 3252
mp 2429 3247 3253
intro 3254
mp 2422 1026 1026
intro 3256
intro 3257
mp 2431 1026 3258
intro 3259
dne 3260
mp 2422 3255 3261
intro 3262
= 2394 859
imp 3264 89
all 3265
imp 3266 89
= 2411 866
imp 3268 89
all 3269
imp 3270 89
* 2388 1399
s 3272
= 787 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 519
= 1601 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
* 2388 794
s 3287
= 811 3288
imp 3289 89
all 3290
imp 3291 89
* 1 3288
+ 3293 364
= 801 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3292 3299
imp 3300 89
* 2388 827
s 3302
= 7 3303
imp 3304 89
all 3305
imp 3306 89
* 1 3303
+ 3308 5
= 834 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3307 3314
imp 3315 89
= 127 792
imp 2332 3026
imp 3318 89
imp 3319 89
imp 3317 3320
imp 3321 89
imp 3316 3322
imp 3301 3323
imp 3286 3324
imp 3271 3325
= 2709 827
imp 3327 89
all 3328
imp 3329 89
* 2405 1601
s 3331
= 781 3332
imp 3333 89
all 3334
imp 3335 89
* 1 3332
+ 3337 690
= 1801 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
* 2405 801
s 3346
= 169 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 17
= 1399 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
* 2405 834
s 3361
= 7 3362
imp 3363 89
all 3364
imp 3365 89
* 1 3362
+ 3367 5
= 794 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3366 3373
imp 3374 89
= 5 786
= 8 690
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 225 3381
imp 3382 89
imp 3383 89
imp 3376 3384
imp 3385 89
imp 3375 3386
imp 3360 3387
imp 3345 3388
imp 3330 3389
all 3390
= 2720 834
imp 3392 89
all 3393
imp 3394 89
* 2449 1801
s 3396
= 665 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 112
= 1991 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
* 2449 1399
s 3411
= 169 3412
imp 3413 89
all 3414
imp 3415 89
* 1 3412
+ 3417 17
= 1601 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3416 3423
imp 3424 89
* 2449 794
s 3426
= 7 3427
imp 3428 89
all 3429
imp 3430 89
* 1 3427
+ 3432 5
= 801 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3431 3438
imp 3439 89
imp 3440 1011
imp 3425 3441
imp 3410 3442
imp 3395 3443
all 3444
all 3445
spec 3152 519 1026
mp 785 3447 1026
spec 3446 364 3448
spec 3391 112 3449
spec 3326 5 3450
= 781 859
imp 3452 89
all 3453
imp 3454 89
= 2411 2388
imp 3456 89
all 3457
imp 3458 89
imp 3216 3187
imp 3459 3460
= 2709 17
imp 3462 89
all 3463
imp 3464 89
imp 108 2717
imp 3465 3466
all 3467
spec 125 519 1026
spec 3468 786 3469
spec 3461 1304 3470
spec 102 519 1026
mp 3169 3471 3472
= 3208 721
imp 3474 89
all 3475
imp 3476 89
imp 3205 3216
imp 3477 3478
+ 2405 1
= 3480 17
imp 3481 89
all 3482
imp 3483 89
= 3480 5
imp 3485 89
all 3486
imp 3487 89
imp 108 3488
imp 3484 3489
all 3490
spec 125 786 1026
spec 3491 738 3492
spec 3479 1304 3493
mp 785 3494 1026
mp 3200 3495 1026
mp 3455 3473 3496
mp 3267 3451 3497
mp 1408 3498 1026
mp 1438 3499 1026
mp 1468 3500 1026
mp 2432 3263 3501
intro 3502
mp 899 1026 1026
intro 3504
intro 3505
mp 901 1026 3506
intro 3507
dne 3508
mp 899 3503 3509
intro 3510
mp 895 1026 1026
intro 3512
intro 3513
mp 901 1026 3514
intro 3515
dne 3516
mp 895 3511 3517
intro 3518
mp 902 1026 1026
intro 3520
intro 3521
mp 904 1026 3522
intro 3523
dne 3524
mp 902 3519 3525
intro 3526
mp 893 1026 1026
intro 3528
intro 3529
mp 904 1026 3530
intro 3531
dne 3532
mp 893 3527 3533
intro 3534
mp 905 1026 1026
intro 3536
intro 3537
mp 1484 1026 3538
intro 3539
dne 3540
mp 905 3535 3541
intro 3542
mp 1483 1026 1026
intro 3544
intro 3545
mp 1484 1026 3546
intro 3547
dne 3548
mp 1483 3543 3549
intro 3550
mp 1485 1026 1026
intro 3552
intro 3553
mp 1487 1026 3554
intro 3555
dne 3556
mp 1485 3551 3557
intro 3558
mp 1468 1026 1026
intro 3560
intro 3561
mp 1487 1026 3562
intro 3563
dne 3564
mp 1468 3559 3565
intro 3566
mp 1488 1026 1026
intro 3568
intro 3569
mp 1490 1026 3570
intro 3571
dne 3572
mp 1488 3567 3573
intro 3574
mp 1453 1026 1026
intro 3576
intro 3577
mp 1490 1026 3578
intro 3579
dne 3580
mp 1453 3575 3581
intro 3582
mp 1491 1026 1026
intro 3584
intro 3585
mp 1493 1026 3586
intro 3587
dne 3588
mp 1491 3583 3589
intro 3590
mp 1438 1026 1026
intro 3592
intro 3593
mp 1493 1026 3594
intro 3595
dne 3596
mp 1438 3591 3597
intro 3598
mp 1494 1026 1026
intro 3600
intro 3601
mp 1496 1026 3602
intro 3603
dne 3604
mp 1494 3599 3605
intro 3606
mp 1423 1026 1026
intro 3608
intro 3609
mp 1496 1026 3610
intro 3611
dne 3612
mp 1423 3607 3613
intro 3614
mp 1497 1026 1026
intro 3616
intro 3617
mp 1499 1026 3618
intro 3619
dne 3620
mp 1497 3615 3621
intro 3622
mp 1408 1026 1026
intro 3624
intro 3625
mp 1499 1026 3626
intro 3627
dne 3628
mp 1408 3623 3629
intro 3630
mp 1500 1026 1026
intro 3632
intro 3633
mp 1502 1026 3634
intro 3635
dne 3636
mp 1500 3631 3637
intro 3638
mp 791 1026 1026
intro 3640
intro 3641
mp 1502 1026 3642
intro 3643
dne 3644
mp 791 3639 3645
intro 3646
mp 1503 1026 1026
intro 3648
intro 3649
mp 1505 1026 3650
intro 3651
dne 3652
mp 1503 3647 3653
intro 3654
mp 785 1026 1026
intro 3656
intro 3657
mp 1505 1026 3658
intro 3659
dne 3660
mp 785 3655 3661
intro 3662
mp 1506 3663 1026
mp 2421 1026 3664
intro 3665
gen 3666
mp 1508 1026 3667
intro 3668
dne 3669
mp 2404 1026 3670
intro 3671
gen 3672
mp 1511 1026 3673
intro 3674
dne 3675
mp 2387 1026 3676
intro 3677
gen 3678
mp 1514 1026 3679
intro 3680
dne 3681
mp 2372 1026 3682
intro 3683
gen 3684
mp 1517 1026 3685
intro 3686
dne 3687
mp 2357 1026 3688
intro 3689
gen 3690
mp 1520 1026 3691
intro 3692
dne 3693
mp 2342 1026 3694
intro 3695
gen 3696
mp 1523 1026 3697
intro 3698
dne 3699
mp 2327 1026 3700
intro 3701
gen 3702
mp 1526 1026 3703
intro 3704
dne 3705
mp 2316 1026 3706
intro 3707
gen 3708
mp 1529 2306 3709
intro 3710
dne 3711
mp 1011 1026 3712
intro 3713
= 17 1
= 51 193
subst 2676 17 0 1026 2678
refl 51
law 3718
subst 3716 0 17 3717 3719
subst 3715 51 168 3720 1026
mp 1005 1026 3721
= 1 17
refl 5
law 3724
subst 3723 5 51 1026 3725
spec 220 0 1026
subst 229 51 5 3726 3727
mp 225 1026 3728
= 1 5
refl 1
law 3731
subst 3730 1 0 1026 3732
spec 97 17 1026
subst 363 0 1 3733 3734
mp 264 3729 3735
intro 3736
mp 1008 3722 3737
intro 3738
intro 3739
mp 191 1026 1026
intro 3741
intro 3742
mp 774 1026 3743
intro 3744
dne 3745
mp 191 3740 3746
intro 3747
mp 773 1026 1026
intro 3749
intro 3750
mp 774 1026 3751
intro 3752
dne 3753
mp 773 3748 3754
intro 3755
mp 775 1026 1026
intro 3757
intro 3758
mp 777 1026 3759
intro 3760
dne 3761
mp 775 3756 3762
intro 3763
mp 772 1026 1026
intro 3765
intro 3766
mp 777 1026 3767
intro 3768
dne 3769
mp 772 3764 3770
intro 3771
mp 778 3772 1026
mp 1011 1026 3773
intro 3774
mp 779 3714 3775
intro 3776
dne 3777
intro 3778
intro 3779
intro 3780
intro 3781
gen 3782
gen 3783
gen 3784
intro 3785
= 7 127
imp 3787 89
all 3788
imp 3789 89
= 128 738
imp 3791 89
all 3792
imp 3793 89
= 665 2138
imp 3795 89
all 3796
imp 3797 89
+ 2143 112
= 859 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3798 3804
imp 3805 89
= 169 1230
imp 3807 89
all 3808
imp 3809 89
+ 1236 17
= 1235 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3810 3816
imp 3817 89
= 7 1246
imp 3819 89
all 3820
imp 3821 89
+ 1251 5
= 721 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 1011
imp 3818 3831
imp 3806 3832
imp 3794 3833
all 3834
all 3835
all 3836
imp 3790 3837
spec 3838 1 1026
= 169 112
imp 3840 89
all 3841
imp 3842 89
imp 121 186
imp 3843 3844
spec 1380 5 1381
spec 3845 17 3846
mp 379 3847 1026
imp 2858 121
spec 252 5 1026
spec 3849 17 3850
mp 586 3851 1026
mp 375 3848 3852
mp 423 3839 3853
intro 3854
gen 3855
mp 1346 3786 3856
intro 3857
gen 3858
intro 3859
gen 3860
mp 1355 1392 3861
mp 1284 1352 3862
spec 1224 112 3863
spec 1217 17 3864
spec 1161 5 3865
spec 1095 1 3866
spec 92 112 1026
mp 1034 3867 3868
mp 974 3869 1026
mp 989 3870 1026
mp 1004 3871 1026
intro 3872
intro 3873
intro 3874
intro 3875
gen 3876
gen 3877
gen 3878
gen 3879
gen 3880
gen 3881
gen 3882
gen 3883
gen 3884
gen 3885
mp 1025 1030 3886
intro 3887
imp 363 268
imp 229 3889
all 3890
+ 364 17
+ 3892 1
= 3893 5
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 3891 3898
imp 3899 89
imp 3900 89
imp 229 3901
imp 3902 89
imp 3903 89
all 3904
+ 512 112
+ 3906 1
= 3907 5
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 271 3912
imp 3913 89
imp 3914 89
imp 229 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
spec 281 113 1026
spec 3920 5 3921
* 563 5
s 3923
= 562 3924
imp 3925 89
all 3926
imp 3927 89
* 1 3924
+ 3929 127
= 17 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3928 3935
imp 3936 89
= 169 519
imp 3938 89
all 3939
imp 3940 89
* 168 690
s 3942
= 7 3943
imp 3944 89
all 3945
imp 3946 89
* 1 3943
+ 3948 5
= 755 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3947 3954
imp 3955 89
imp 3956 325
imp 3941 3957
all 3958
all 3959
imp 3960 89
imp 3937 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 699 650
imp 683 3970
all 3971
all 3972
imp 3973 89
all 3974
= 1035 5
imp 3976 89
all 3977
imp 3978 89
imp 1150 268
imp 229 3980
all 3981
imp 3956 650
imp 3941 3983
all 3984
all 3985
imp 3986 89
all 3987
imp 3988 89
imp 2778 3989
imp 3982 3990
imp 229 3991
* 168 755
s 3993
= 7 3994
imp 3995 89
all 3996
imp 3997 89
* 1 3994
+ 3999 5
= 762 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3998 4005
imp 4006 89
imp 4007 650
imp 511 4008
all 4009
all 4010
imp 4011 89
all 4012
imp 4013 89
imp 2873 4014
imp 271 4015
imp 229 4016
all 4017
= 738 521
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 518 4023
imp 4024 89
imp 4025 650
imp 511 4026
all 4027
all 4028
imp 4029 89
all 4030
imp 4031 89
imp 3177 4032
imp 271 4033
imp 229 4034
all 4035
all 4036
spec 663 127 1026
spec 4037 112 4038
spec 4018 17 4039
spec 3992 1 4040
mp 229 4041 1026
mp 3891 4042 1026
= 1035 3892
imp 4044 89
all 4045
imp 4046 89
= 1096 3906
imp 4048 89
all 4049
imp 4050 89
imp 3911 2778
imp 4051 4052
= 1162 17
imp 4054 89
all 4055
imp 4056 89
imp 108 2873
imp 4057 4058
all 4059
+ 127 5
spec 125 127 1026
spec 4060 4061 4062
spec 4053 1 4063
= 4061 4061
spec 4045 5 1026
refl 4061
law 4067
mp 4065 4066 4068
intro 4069
mp 4047 4064 4070
mp 3897 4071 1026
mp 3979 4043 4072
* 792 5
s 4074
= 811 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 364
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
= 169 690
imp 4089 89
all 4090
imp 4091 89
imp 4007 325
imp 4092 4093
all 4094
all 4095
imp 4096 89
imp 4088 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
* 563 112
s 4106
= 562 4107
imp 4108 89
all 4109
imp 4110 89
* 1 4107
+ 4112 127
= 5 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4111 4118
imp 4119 89
= 7 381
imp 4121 89
all 4122
imp 4123 89
* 1 381
+ 4125 5
= 127 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4124 4131
imp 4132 89
= 112 4126
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 4124 4138
imp 4139 89
imp 4133 4140
imp 3941 4141
all 4142
all 4143
imp 4144 89
imp 4120 4145
imp 4146 89
imp 4147 89
all 4148
imp 1150 416
imp 229 4150
all 4151
imp 2961 497
imp 229 4153
all 4154
* 792 127
s 4156
= 169 4157
imp 4158 89
all 4159
imp 4160 89
* 1 4157
+ 4162 17
= 5 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
= 364 521
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 518 4175
imp 4176 89
imp 4177 535
imp 4092 4178
all 4179
all 4180
imp 4181 89
imp 4170 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 264 4187
imp 4155 4188
imp 493 4189
imp 264 368
imp 229 4191
all 4192
= 169 384
imp 4194 89
all 4195
imp 4196 89
* 1 384
+ 4198 17
= 5 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4197 4204
imp 4205 89
= 512 692
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 689 4211
imp 4212 89
= 112 692
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 689 4218
imp 4219 89
imp 4213 4220
imp 511 4221
all 4222
all 4223
imp 4224 89
imp 4206 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 363 4230
imp 4193 4231
imp 359 4232
all 4233
spec 551 1 1026
spec 550 5 4235
spec 4234 112 4236
spec 4190 17 4237
mp 225 4238 1026
mp 4152 4239 1026
= 3907 17
imp 4241 89
all 4242
imp 4243 89
= 113 3906
imp 4245 89
all 4246
imp 4247 89
+ 519 127
= 128 4249
imp 4250 89
all 4251
imp 4252 89
+ 4249 1
= 4254 5
imp 4255 89
all 4256
imp 4257 89
imp 4258 635
imp 4253 4259
= 1035 17
imp 4261 89
all 4262
imp 4263 89
imp 108 3979
imp 4264 4265
all 4266
spec 125 17 1026
spec 4267 3892 4268
spec 4260 5 4269
+ 17 364
= 4271 3892
spec 4246 364 1026
= 113 2682
spec 15 17 1026
spec 4274 364 4275
mp 4272 4273 4276
intro 4277
mp 4248 4270 4278
mp 4244 4279 1026
mp 117 4240 4280
* 786 5
s 4282
= 793 4283
imp 4284 89
all 4285
imp 4286 89
* 1 4283
+ 4288 512
= 17 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4287 4294
imp 4295 89
= 169 755
imp 4297 89
all 4298
imp 4299 89
* 168 762
s 4301
= 7 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 5
= 738 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
imp 4315 325
imp 4300 4316
all 4317
all 4318
imp 4319 89
imp 4296 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
spec 4326 1 1026
imp 3956 4140
imp 3941 4330
all 4331
all 4332
imp 4333 89
imp 4120 4334
imp 4335 89
spec 4100 17 1026
mp 4120 1026 1026
= 665 690
imp 4339 89
all 4340
imp 4341 89
* 283 512
s 4343
= 7 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 5
= 364 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
= 127 4350
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4348 4362
imp 4363 89
imp 4357 4364
imp 4342 4365
= 364 692
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 689 4371
imp 4372 89
imp 4213 4373
imp 4300 4374
all 4375
spec 4376 5 1026
spec 4366 1 4377
mp 3941 4378 1026
* 283 755
s 4380
= 7 4381
imp 4382 89
all 4383
imp 4384 89
* 1 4381
+ 4386 5
= 762 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4385 4392
imp 4393 89
imp 4394 4357
imp 4342 4395
imp 4315 4213
imp 4300 4397
all 4398
spec 4399 5 1026
spec 4396 1 4400
mp 3941 4401 1026
mp 3956 4402 1026
mp 4133 4379 4403
intro 4404
intro 4405
gen 4406
gen 4407
mp 4333 4338 4408
intro 4409
mp 4336 4337 4410
intro 4411
mp 4102 4329 4412
intro 4413
intro 4414
mp 4144 1026 1026
intro 4416
intro 4417
mp 4146 1026 4418
intro 4419
dne 4420
mp 4144 4415 4421
intro 4422
intro 4338
intro 4424
mp 4146 1026 4425
intro 4426
dne 4427
mp 4120 4423 4428
intro 4429
mp 4147 4430 1026
mp 4328 1026 4431
intro 4432
gen 4433
mp 4149 4281 4434
intro 4435
dne 4436
mp 4105 1026 4437
intro 4438
gen 4439
mp 3975 4073 4440
intro 4441
dne 4442
intro 4443
mp 3897 1026 1026
intro 4445
intro 4446
mp 3899 1026 4447
intro 4448
dne 4449
mp 3897 4444 4450
intro 4451
mp 3891 1026 1026
intro 4453
intro 4454
mp 3899 1026 4455
intro 4456
dne 4457
mp 3891 4452 4458
intro 4459
mp 3900 1026 1026
intro 4461
intro 4462
mp 3902 1026 4463
intro 4464
dne 4465
mp 3900 4460 4466
intro 4467
mp 229 1026 1026
intro 4469
intro 4470
mp 3902 1026 4471
intro 4472
dne 4473
mp 229 4468 4474
intro 4475
mp 3903 4476 1026
mp 3969 1026 4477
intro 4478
gen 4479
mp 3905 3922 4480
intro 4481
dne 4482
gen 4483
gen 4484
gen 4485
gen 4486
mp 716 3888 4487
intro 4488
= 169 127
imp 4490 89
all 4491
imp 4492 89
imp 699 4140
imp 4493 4494
all 4495
all 4496
imp 4497 89
all 4498
imp 4499 89
imp 264 4500
all 4501
= 25 17
imp 4503 89
all 4504
imp 4505 89
spec 4501 5 1026
spec 92 5 1026
mp 4506 4507 4508
intro 4509
= 169 561
imp 4511 89
all 4512
imp 4513 89
imp 4514 4494
all 4515
all 4516
imp 4517 89
all 4518
imp 4519 89
imp 423 4520
imp 4501 4521
all 4522
= 2 17
imp 4524 89
all 4525
imp 4526 89
imp 1367 651
all 4528
all 4529
imp 4530 89
all 4531
imp 4532 89
imp 4527 4533
ind 4501
= 512 4126
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4124 4540
imp 4541 89
= 0 318
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 307 4547
imp 4548 89
imp 4542 4549
imp 1367 4550
all 4551
all 4552
spec 4531 0 1026
= 169 17
imp 4555 89
all 4556
imp 4557 89
spec 181 5 1026
= 665 0
imp 4560 89
all 4561
imp 4562 89
imp 97 1377
imp 4563 4564
spec 2847 0 2848
spec 4565 5 4566
mp 1367 4567 1026
spec 97 5 1026
mp 4527 4568 4569
mp 4558 4559 4570
intro 4571
dne 4572
intro 4573
intro 4574
gen 4575
gen 4576
mp 4553 4554 4577
intro 4578
intro 4579
mp 4534 4535 4580
mp 264 1026 1026
= 169 563
imp 4583 89
all 4584
imp 4585 89
imp 3956 535
imp 4586 4587
all 4588
all 4589
imp 4590 89
all 4591
imp 4592 89
= 519 4350
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
imp 4348 4598
imp 4599 89
imp 4600 89
all 4601
imp 699 89
all 4603
imp 4604 89
= 755 318
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 307 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
all 4615
spec 335 364 1026
spec 4616 127 4617
spec 4605 5 4618
= 169 792
imp 4620 89
all 4621
imp 4622 89
imp 4007 4220
imp 4623 4624
all 4625
all 4626
imp 4627 89
all 4628
imp 4629 89
= 169 991
imp 4631 89
all 4632
imp 4633 89
+ 996 17
= 5 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4634 4640
imp 4641 89
imp 4373 4220
imp 683 4643
all 4644
all 4645
imp 4646 89
imp 4642 4647
imp 4648 89
imp 4649 89
all 4650
= 59 512
imp 4652 89
all 4653
imp 4654 89
imp 1150 4655
imp 229 4656
all 4657
= 169 1071
imp 4659 89
all 4660
imp 4661 89
+ 1076 17
= 5 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4662 4668
imp 4669 89
= 512 3949
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 3947 4675
imp 4676 89
= 112 3949
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 3947 4682
imp 4683 89
imp 4677 4684
imp 3941 4685
all 4686
all 4687
imp 4688 89
imp 4670 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 1150 4694
imp 4658 4695
imp 2332 4696
= 59 519
imp 4698 89
all 4699
imp 4700 89
imp 264 4701
imp 229 4702
all 4703
* 283 519
s 4705
= 169 4706
imp 4707 89
all 4708
imp 4709 89
* 1 4706
+ 4711 17
= 5 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4710 4717
imp 4718 89
= 519 4000
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 3998 4724
imp 4725 89
= 112 4000
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 3998 4731
imp 4732 89
imp 4726 4733
imp 511 4734
all 4735
all 4736
imp 4737 89
imp 4719 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 2961 4743
imp 4704 4744
imp 2347 4745
all 4746
= 690 521
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 518 4752
imp 4753 89
imp 4754 535
imp 511 4755
all 4756
all 4757
imp 4758 89
imp 507 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 264 4764
imp 500 4765
imp 493 4766
all 4767
all 4768
spec 551 5 1026
spec 4769 112 4770
spec 4747 17 4771
spec 4697 1 4772
mp 359 4773 1026
imp 3025 4655
imp 229 4775
spec 4776 1 1026
mp 229 4777 1026
= 25 364
imp 4779 89
all 4780
imp 4781 89
imp 3979 108
imp 4782 4783
spec 124 112 2781
spec 4784 364 4785
mp 363 4786 1026
mp 2336 4787 1026
mp 2961 4778 4788
intro 4789
intro 4790
gen 4791
mp 371 4774 4792
= 1162 127
imp 4794 89
all 4795
imp 4796 89
= 25 690
imp 4798 89
all 4799
imp 4800 89
imp 3177 108
imp 4801 4802
spec 124 512 2781
spec 4803 112 4804
= 7 976
imp 4806 89
all 4807
imp 4808 89
+ 981 5
= 690 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4809 4815
imp 4816 89
imp 4817 3380
= 8 755
imp 4819 89
all 4820
imp 4821 89
imp 3956 4822
all 4823
= 762 318
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 307 4829
imp 4830 89
= 8 762
imp 4832 89
all 4833
imp 4834 89
imp 4831 4835
all 4836
all 4837
spec 556 512 1026
spec 4838 364 4839
spec 4824 17 4840
spec 4818 1 4841
mp 4600 4842 1026
mp 3025 4805 4843
mp 4797 4844 1026
mp 363 4793 4845
= 169 786
imp 4847 89
all 4848
imp 4849 89
imp 4315 4684
imp 4850 4851
all 4852
all 4853
imp 4854 89
all 4855
imp 4856 89
spec 4855 1 1026
= 5 364
imp 4859 89
= 665 519
imp 4861 89
all 4862
imp 4863 89
* 283 690
s 4865
= 7 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 5
= 512 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
= 127 4872
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4870 4884
imp 4885 89
imp 4879 4886
imp 4864 4887
= 364 4000
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 3998 4893
imp 4894 89
imp 4726 4895
imp 4092 4896
all 4897
spec 4898 5 1026
spec 4888 1 4899
mp 683 4900 1026
* 283 762
s 4902
= 7 4903
imp 4904 89
all 4905
imp 4906 89
* 1 4903
+ 4908 5
= 738 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4907 4914
imp 4915 89
imp 4916 4879
imp 4864 4917
* 168 738
s 4919
= 7 4920
imp 4921 89
all 4922
imp 4923 89
* 1 4920
+ 4925 5
= 745 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
imp 4933 4726
imp 4092 4934
all 4935
spec 4936 5 1026
spec 4918 1 4937
mp 683 4938 1026
mp 4007 4939 1026
mp 4373 4901 4940
intro 4941
imp 3715 89
imp 4943 1377
imp 121 4944
spec 210 5 1026
spec 4945 364 4946
spec 3849 364 3850
mp 4623 4948 1026
mp 2426 4947 4949
mp 4860 4950 1026
mp 683 4942 4951
mp 4220 1026 4952
intro 4953
* 6 690
s 4955
= 169 4956
imp 4957 89
all 4958
imp 4959 89
* 1 4956
+ 4961 17
= 127 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4960 4967
imp 4968 89
subst 3723 5 364 1026 3725
= 7 1117
imp 4971 89
all 4972
imp 4973 89
+ 1122 5
= 762 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4974 4980
imp 4981 89
= 127 1204
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 1202 4987
imp 4988 89
= 562 1117
imp 4990 89
all 4991
imp 4992 89
+ 1122 127
= 762 4994
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 4993 4999
imp 5000 89
= 811 1183
imp 5002 89
all 5003
imp 5004 89
+ 1188 364
= 738 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5005 5011
imp 5012 89
= 7 1183
imp 5014 89
all 5015
imp 5016 89
+ 1188 5
= 738 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
= 127 1
imp 5025 5026
imp 5013 5027
* 780 738
s 5029
= 169 5030
imp 5031 89
all 5032
imp 5033 89
* 1 5030
+ 5035 17
= 745 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5034 5041
imp 5042 89
= 7 5030
imp 5044 89
all 5045
imp 5046 89
+ 5035 5
= 745 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5047 5053
imp 5054 89
imp 5055 104
imp 5043 5056
all 5057
* 283 745
s 5059
= 169 5060
imp 5061 89
all 5062
imp 5063 89
* 1 5060
+ 5065 17
= 721 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 5064 5071
imp 5072 89
= 7 5060
imp 5074 89
all 5075
imp 5076 89
+ 5065 5
= 721 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5077 5083
imp 5084 89
imp 5085 104
imp 5073 5086
all 5087
all 5088
= 728 462
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 460 5094
imp 5095 89
= 728 617
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 616 5101
imp 5102 89
imp 5103 104
imp 5096 5104
all 5105
all 5106
all 5107
spec 630 755 1026
spec 5108 690 5109
spec 5089 364 5110
spec 5058 112 5111
spec 5028 1 5112
mp 5001 5113 1026
mp 4982 5114 1026
subst 4989 112 1 5115 1026
intro 5116
* 6 762
s 5118
= 169 5119
imp 5120 89
all 5121
imp 5122 89
* 1 5119
+ 5124 17
= 738 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5123 5130
imp 5131 89
= 1 512
refl 364
law 5134
subst 5133 364 5 4970 5135
subst 5132 5 364 5136 1026
mp 4982 5117 5137
subst 4969 364 5 4970 5138
mp 4220 1026 5139
intro 5140
mp 4860 4954 5141
intro 5142
dne 5143
intro 5144
intro 5145
gen 5146
gen 5147
mp 4627 4858 5148
intro 5149
intro 5150
mp 4646 1026 1026
intro 5152
intro 5153
mp 4648 1026 5154
intro 5155
dne 5156
mp 4646 5151 5157
intro 5158
mp 4642 1026 1026
intro 5160
intro 5161
mp 4648 1026 5162
intro 5163
dne 5164
mp 4642 5159 5165
intro 5166
mp 4649 5167 1026
mp 4857 1026 5168
intro 5169
gen 5170
mp 4651 4846 5171
intro 5172
dne 5173
mp 4630 1026 5174
intro 5175
gen 5176
mp 4602 4619 5177
intro 5178
dne 5179
mp 4593 1026 5180
intro 5181
gen 5182
mp 4499 4582 5183
intro 5184
dne 5185
intro 5186
= 25 168
imp 5188 89
all 5189
imp 5190 89
imp 186 108
imp 5191 5192
spec 124 193 2781
spec 5193 17 5194
spec 102 1 1026
mp 102 5195 5196
mp 423 5197 1026
mp 264 5187 5198
intro 5199
intro 5200
gen 5201
mp 4523 4581 5202
mp 4502 4510 5203
intro 5204
intro 5205
intro 5206
gen 5207
gen 5208
gen 5209
gen 5210
mp 664 4489 5211
intro 5212
+ 470 5
= 5214 364
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 616 5219
imp 5220 89
+ 470 17
= 5222 364
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 460 5227
imp 5228 89
= 665 991
imp 5230 89
all 5231
imp 5232 89
* 991 1
+ 5234 112
= 5235 512
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 5233 5240
imp 5241 89
+ 5234 5
= 5243 512
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 995 5248
imp 5249 89
imp 5250 3715
imp 5242 5251
* 1071 1
+ 5253 17
= 5254 519
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 4662 5259
imp 5260 89
+ 5253 5
= 5262 519
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 1075 5267
imp 5268 89
imp 5269 104
imp 5261 5270
all 5271
= 587 690
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 586 5277
imp 5278 89
= 289 690
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 287 5284
imp 5285 89
imp 5286 104
imp 5279 5287
all 5288
all 5289
spec 606 127 1026
spec 5290 302 5291
spec 5272 5 5292
spec 5252 1 5293
imp 1004 5250
* 514 1
+ 5296 5
= 5297 519
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 518 5302
imp 5303 89
imp 528 5304
all 5305
= 690 318
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 307 5311
imp 5312 89
= 309 690
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 307 5318
imp 5319 89
imp 5313 5320
all 5321
all 5322
spec 611 127 1026
spec 5323 112 5324
spec 5306 17 5325
spec 5295 5 5326
mp 469 5327 1026
mp 5229 5294 5328
spec 5295 1 5326
mp 624 5330 1026
mp 5221 5329 5331
intro 5332
intro 5333
gen 5334
gen 5335
gen 5336
gen 5337
gen 5338
mp 631 5213 5339
intro 5340
mp 307 1026 1026
intro 5342
intro 5343
mp 324 1026 5344
intro 5345
dne 5346
mp 307 1026 5347
mp 322 1026 1026
intro 5349
intro 5350
mp 324 1026 5351
intro 5352
dne 5353
spec 5224 1 1026
* 428 5
+ 5356 17
= 5357 1
= 1 364
refl 127
law 5360
subst 5359 127 318 1026 5361
= 5357 42
= 470 461
spec 66 303 1026
spec 5364 1 5365
refl 309
law 5367
subst 5363 308 317 5366 5368
subst 5358 318 127 5362 5369
mp 310 5355 5370
intro 5371
mp 5226 1026 5372
intro 5373
gen 5374
mp 321 5354 5375
intro 5376
dne 5377
mp 313 5348 5378
intro 5379
intro 5380
gen 5381
gen 5382
gen 5383
gen 5384
mp 612 5341 5385
intro 5386
imp 573 89
all 5388
= 112 17
+ 568 17
= 569 5391
+ 1 127
= 5393 2682
= 127 112
imp 5394 5395
= 2622 13
= 364 5
imp 5397 5398
all 5399
spec 46 112 1026
spec 5400 17 5401
spec 5396 568 5402
* 563 17
+ 5404 127
= 5405 1
= 512 1
* 563 1
+ 5408 112
+ 5404 112
= 5409 5410
imp 264 3715
imp 121 5412
spec 214 5 1026
spec 5413 1 5414
= 665 563
imp 5416 89
all 5417
imp 5418 89
= 562 792
imp 5420 89
all 5421
imp 5422 89
+ 3923 112
= 5424 512
+ 5408 127
= 5426 512
imp 5427 204
imp 5425 5428
imp 5423 5429
= 811 786
imp 5431 89
all 5432
imp 5433 89
+ 4074 127
= 5435 519
* 792 1
+ 5437 364
= 5438 519
imp 5439 204
imp 5436 5440
imp 5434 5441
all 5442
= 793 780
imp 5444 89
all 5445
imp 5446 89
+ 4282 364
= 5448 690
* 786 1
+ 5450 17
= 5451 690
imp 5452 204
imp 5449 5453
imp 5447 5454
all 5455
all 5456
= 562 2388
imp 5458 89
all 5459
imp 5460 89
* 780 5
+ 5462 112
= 5463 755
* 780 1
+ 5465 17
= 5466 755
imp 5467 204
imp 5464 5468
imp 5461 5469
all 5470
all 5471
all 5472
= 569 762
= 572 762
imp 5475 204
imp 5474 5476
imp 567 5477
all 5478
all 5479
all 5480
all 5481
spec 581 364 1026
spec 5482 127 5483
spec 5473 17 5484
spec 5457 112 5485
spec 5443 1 5486
spec 5430 5 5487
mp 5419 5488 1026
mp 573 5489 1026
mp 570 5490 1026
mp 108 5415 5491
= 811 792
imp 5493 89
all 5494
imp 5495 89
= 5405 512
= 5409 512
imp 5498 264
imp 5497 5499
imp 5496 5500
= 793 786
imp 5502 89
all 5503
imp 5504 89
+ 4074 364
= 5506 519
+ 5437 127
= 5508 519
imp 5509 204
imp 5507 5510
imp 5505 5511
all 5512
= 787 780
imp 5514 89
all 5515
imp 5516 89
+ 4282 512
= 5518 690
imp 5519 5453
imp 5517 5520
all 5521
all 5522
spec 5473 112 5484
spec 5523 17 5524
spec 5513 5 5525
spec 5501 1 5526
mp 567 5527 1026
mp 570 5528 1026
mp 573 5529 1026
mp 204 5492 5530
subst 3723 5 1 5531 3725
subst 3730 1 5 5532 3732
refl 5391
law 5534
subst 5411 5 1 5533 5535
= 1 5424
refl 572
law 5538
subst 5537 572 364 1026 5539
subst 5407 572 5391 5536 5540
subst 5406 364 5391 5541 1026
mp 5392 5403 5542
mp 5390 1026 5543
intro 5544
gen 5545
mp 5389 1026 5546
intro 5547
dne 5548
mp 37 1026 5549
intro 5550
gen 5551
mp 590 1026 5552
intro 5553
dne 5554
intro 5555
mp 598 1026 1026
intro 5557
intro 5558
mp 600 1026 5559
intro 5560
dne 5561
mp 598 5556 5562
intro 5563
mp 287 1026 1026
intro 5565
intro 5566
mp 600 1026 5567
intro 5568
dne 5569
mp 287 5564 5570
intro 5571
mp 601 5572 1026
intro 5573
mp 591 1026 1026
intro 5575
intro 5576
mp 593 1026 5577
intro 5578
dne 5579
mp 591 5574 5580
intro 5581
mp 586 1026 1026
intro 5583
intro 5584
mp 593 1026 5585
intro 5586
dne 5587
mp 586 5582 5588
intro 5589
mp 594 5590 1026
intro 5591
intro 5592
gen 5593
gen 5594
gen 5595
gen 5596
mp 607 5387 5597
intro 5598
s 5405
+ 5600 1
= 5601 5405
imp 5602 89
all 5603
imp 5604 89
spec 181 569 1026
+ 5424 1
= 5607 5405
imp 5608 89
all 5609
imp 5610 89
= 5601 5424
imp 5612 89
all 5613
imp 5614 89
* 792 112
+ 5616 364
s 5617
+ 5618 1
* 792 17
+ 5620 127
= 5619 5621
imp 5622 89
all 5623
imp 5624 89
+ 5621 1
= 5626 5
imp 5627 89
all 5628
imp 5629 89
= 5619 5
imp 5631 89
all 5632
imp 5633 89
imp 5630 5634
imp 5625 5635
* 786 127
+ 5637 512
s 5638
+ 5639 1
= 5640 17
imp 5641 89
all 5642
imp 5643 89
= 5640 5
imp 5645 89
all 5646
imp 5647 89
imp 108 5648
imp 5644 5649
all 5650
s 569
spec 125 5652 1026
spec 5651 572 5653
spec 5636 569 5654
+ 5404 563
+ 5656 1
= 5657 5424
imp 5658 89
all 5659
imp 5660 89
= 5601 5656
imp 5662 89
all 5663
imp 5664 89
+ 5616 792
= 5619 5666
imp 5667 89
all 5668
imp 5669 89
+ 5666 1
= 5671 5
imp 5672 89
all 5673
imp 5674 89
imp 5675 5634
imp 5670 5676
+ 568 561
spec 5651 5678 5653
spec 5677 572 5679
+ 5404 561
+ 5681 1
= 5682 5656
imp 5683 89
all 5684
imp 5685 89
= 5601 5681
imp 5687 89
all 5688
imp 5689 89
+ 5616 563
= 5619 5691
imp 5692 89
all 5693
imp 5694 89
+ 5691 1
= 5696 5
imp 5697 89
all 5698
imp 5699 89
imp 5700 5634
imp 5695 5701
+ 568 283
spec 5651 5703 5653
spec 5702 5678 5704
= 5652 5703
= 5600 1
imp 5707 5634
spec 110 5652 1026
spec 5708 5703 5709
= 1 5681
addS 568 112
law 5712
refl 5703
law 5714
subst 5711 5703 5652 5713 5715
mp 5706 5710 5716
mp 5690 5705 5717
+ 5404 1
= 5719 5404
imp 5720 89
all 5721
imp 5722 89
+ 5616 1
= 5724 5616
imp 5725 89
all 5726
imp 5727 89
= 811 5
imp 5729 89
all 5730
imp 5731 89
+ 5616 5
= 5696 5733
imp 5734 89
all 5735
imp 5736 89
imp 5732 5737
imp 5728 5738
+ 5637 1
= 5740 5637
imp 5741 89
all 5742
imp 5743 89
+ 5637 17
+ 5745 1
+ 5637 5
= 5746 5747
imp 5748 89
all 5749
imp 5750 89
imp 108 5751
imp 5744 5752
all 5753
* 780 364
+ 5755 1
= 5756 112
imp 5757 89
all 5758
imp 5759 89
+ 5755 17
+ 5761 1
= 5762 135
imp 5763 89
all 5764
imp 5765 89
imp 108 5766
imp 5760 5767
all 5768
all 5769
spec 144 568 1026
spec 5770 568 5771
spec 5754 283 5772
spec 5739 561 5773
spec 92 568 1026
mp 5723 5774 5775
mp 567 5776 1026
mp 5686 5718 5777
mp 5665 5680 5778
+ 3923 1
= 5780 5424
imp 5781 89
all 5782
imp 5783 89
= 5657 3923
imp 5785 89
all 5786
imp 5787 89
= 5671 5620
imp 5789 89
all 5790
imp 5791 89
+ 5620 1
= 5793 5
imp 5794 89
all 5795
imp 5796 89
imp 5797 5675
imp 5792 5798
+ 5637 786
+ 5800 1
= 5801 17
imp 5802 89
all 5803
imp 5804 89
= 5801 5
imp 5806 89
all 5807
imp 5808 89
imp 108 5809
imp 5805 5810
all 5811
spec 125 5678 1026
spec 5812 571 5813
spec 5799 572 5814
* 563 168
+ 5816 1
= 5817 3923
imp 5818 89
all 5819
imp 5820 89
= 5657 5816
imp 5822 89
all 5823
imp 5824 89
* 792 283
= 5671 5826
imp 5827 89
all 5828
imp 5829 89
+ 5826 1
= 5831 5
imp 5832 89
all 5833
imp 5834 89
imp 5835 5675
imp 5830 5836
* 561 6
spec 5812 5838 5813
spec 5837 571 5839
= 5678 5838
= 5656 1
imp 5842 5675
spec 110 5678 1026
spec 5843 5838 5844
= 1 5816
mulS 561 5
law 5847
refl 5838
law 5849
subst 5846 5838 5678 5848 5850
mp 5841 5845 5851
mp 5825 5840 5852
= 811 563
imp 5854 89
all 5855
imp 5856 89
= 793 792
imp 5858 89
all 5859
imp 5860 89
= 5831 4074
imp 5862 89
all 5863
imp 5864 89
imp 1377 5865
imp 5861 5866
= 787 786
imp 5868 89
all 5869
imp 5870 89
* 786 17
+ 5872 1
= 5873 4282
imp 5874 89
all 5875
imp 5876 89
imp 108 5877
imp 5871 5878
all 5879
= 781 112
imp 5881 89
all 5882
imp 5883 89
* 780 17
+ 5885 1
= 5886 148
imp 5887 89
all 5888
imp 5889 89
imp 108 5890
imp 5884 5891
all 5892
all 5893
spec 157 561 1026
spec 5894 561 5895
spec 5880 6 5896
spec 5867 1 5897
spec 92 561 1026
mp 5857 5898 5899
mp 186 5900 1026
mp 5821 5853 5901
mp 5788 5815 5902
= 572 572
spec 5782 17 1026
mp 5904 5905 5539
intro 5906
mp 5784 5903 5907
mp 5661 5779 5908
mp 5615 5655 5909
= 572 569
= 5424 1
imp 5912 5630
spec 110 572 1026
spec 5913 569 5914
= 1 5405
refl 569
law 5917
subst 5916 569 364 1026 5918
subst 5912 364 569 5919 1026
mp 5911 5915 5920
mp 5611 5910 5921
mp 5605 5606 5922
intro 5923
imp 204 89
spec 559 1 1026
spec 558 5 5926
mp 5925 5927 1026
mp 186 5924 5928
intro 5929
dne 5930
intro 5931
intro 5932
intro 5933
gen 5934
gen 5935
gen 5936
gen 5937
gen 5938
gen 5939
mp 582 5599 5940
intro 5941
imp 3730 89
spec 210 1 1026
spec 209 5 5944
imp 272 264
spec 206 5 1026
spec 5946 1 5947
mp 200 5948 1026
mp 204 5945 5949
imp 3715 121
spec 110 5 1026
spec 5951 1 5952
subst 3730 1 5 1026 3732
mp 104 5953 5954
mp 108 1026 5955
intro 5956
mp 5943 5950 5957
intro 5958
gen 5959
gen 5960
mp 560 5942 5961
intro 5962
+ 5 317
= 5964 127
spec 4780 317 1026
* 5 428
+ 17 5967
= 5968 1
= 25 42
spec 15 5 1026
spec 5970 317 5971
subst 5969 318 127 5362 5972
mp 5965 5966 5973
intro 5974
mp 4782 1026 5975
intro 5976
gen 5977
mp 321 5354 5978
intro 5979
dne 5980
intro 5981
gen 5982
gen 5983
gen 5984
gen 5985
mp 557 5963 5986
intro 5987
* 6 364
s 5989
* 5990 1
* 991 17
s 5992
= 5991 5993
imp 5994 89
all 5995
imp 5996 89
imp 3790 5997
all 5998
imp 5999 89
all 6000
imp 204 368
imp 229 6002
all 6003
* 6 512
s 6005
* 6006 1
* 4344 17
s 6008
= 6007 6009
imp 6010 89
all 6011
imp 6012 89
imp 423 6013
all 6014
imp 6015 89
all 6016
imp 6017 89
imp 6004 6018
imp 359 6019
spec 442 17 1026
spec 6020 5 6021
mp 493 6022 1026
mp 500 6023 1026
+ 996 112
= 5 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 5233 6030
imp 6031 89
imp 699 4220
imp 683 6033
all 6034
all 6035
imp 6036 89
imp 6032 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
s 5356
* 427 364
+ 6044 17
* 6043 6045
+ 364 6046
= 6047 462
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 460 6052
imp 6053 89
* 1071 112
s 6055
* 1070 519
+ 6057 127
* 6056 6058
+ 519 6059
= 6060 521
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 518 6065
imp 6066 89
imp 528 6067
imp 511 6068
all 6069
all 6070
imp 6071 89
imp 6054 6072
imp 6073 89
s 308
* 302 127
+ 6076 5
* 6075 6077
+ 127 6078
spec 6040 6079 1026
= 25 427
imp 6081 89
all 6082
imp 6083 89
spec 2859 302 2860
= 128 427
imp 6086 89
all 6087
imp 6088 89
imp 3979 121
imp 2321 6090
spec 2882 112 2883
spec 6091 302 6092
mp 2310 6093 1026
* 51 127
+ 6095 1
= 6096 427
imp 6097 89
all 6098
imp 6099 89
= 128 6095
imp 6101 89
all 6102
imp 6103 89
* 51 364
= 1035 6105
imp 6106 89
all 6107
imp 6108 89
+ 6105 1
= 6110 5
imp 6111 89
all 6112
imp 6113 89
imp 6114 3979
imp 6109 6115
= 1096 17
imp 6117 89
all 6118
imp 6119 89
imp 108 2778
imp 6120 6121
all 6122
* 51 112
spec 125 112 1026
spec 6123 6124 6125
spec 6116 302 6126
= 112 6124
imp 5026 3979
spec 110 112 1026
spec 6129 6124 6130
= 1 6095
spec 56 112 1026
refl 6124
law 6134
subst 6132 6124 112 6133 6135
mp 6128 6131 6136
mp 6104 6127 6137
= 216 283
imp 6139 89
all 6140
imp 6141 89
= 216 561
imp 6143 89
all 6144
imp 6145 89
= 6110 568
imp 6147 89
all 6148
imp 6149 89
imp 3979 6150
imp 6146 6151
= 216 563
imp 6153 89
all 6154
imp 6155 89
* 51 17
+ 6157 1
= 6158 3923
imp 6159 89
all 6160
imp 6161 89
imp 108 6162
imp 6156 6163
all 6164
= 6158 148
imp 6166 89
all 6167
imp 6168 89
imp 108 6169
imp 493 6170
all 6171
all 6172
spec 157 51 1026
spec 6173 168 6174
spec 6165 112 6175
spec 6152 112 6176
spec 220 17 1026
mp 6142 6177 6178
mp 1034 6179 3868
mp 6100 6138 6180
mp 6089 6094 6181
mp 6084 6085 6182
mp 460 1026 6183
* 1 6077
+ 6185 127
* 6186 303
+ 6187 5
= 6079 6188
spec 6049 6186 1026
s 470
* 6191 6045
+ 364 6192
* 1 6045
+ 6194 364
* 6195 428
+ 6196 17
= 6193 6197
s 5234
* 990 512
+ 6200 5
* 6199 6201
+ 512 6202
* 1 6201
+ 6204 512
* 6205 991
+ 6206 5
= 6203 6207
all 6208
s 5253
* 1070 17
+ 6211 5
* 6210 6212
+ 17 6213
* 1 6212
+ 6215 17
* 6216 1071
+ 6217 5
= 6214 6218
all 6219
all 6220
spec 455 302 1026
spec 6221 127 6222
spec 6209 5 6223
spec 6198 1 6224
mp 6189 6190 6225
intro 6226
mp 6051 6184 6227
intro 6228
mp 6054 1026 6229
= 5296 6059
imp 6231 89
all 6232
imp 6233 89
= 690 4712
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 4710 6239
imp 6240 89
* 4706 1
= 6242 5
imp 6243 89
all 6244
imp 6245 89
+ 690 5
= 6247 4712
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 4710 6252
imp 6253 89
imp 6246 6254
imp 6241 6255
+ 6200 112
* 5993 6257
* 561 690
s 6259
= 169 6260
imp 6261 89
all 6262
imp 6263 89
* 1 6260
+ 6265 17
= 755 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6264 6271
imp 6272 89
* 6260 1
= 6274 5
imp 6275 89
all 6276
imp 6277 89
+ 755 5
= 6279 6266
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6264 6284
imp 6285 89
imp 6278 6286
imp 6273 6287
all 6288
= 169 4381
imp 6290 89
all 6291
imp 6292 89
+ 4386 17
= 762 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6293 6299
imp 6300 89
* 4381 1
= 6302 5
imp 6303 89
all 6304
imp 6305 89
+ 762 5
= 6307 6294
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6293 6312
imp 6313 89
imp 6306 6314
imp 6301 6315
all 6316
all 6317
= 738 462
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 460 6323
imp 6324 89
+ 738 5
= 6326 462
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 460 6331
imp 6332 89
imp 474 6333
imp 6325 6334
all 6335
all 6336
all 6337
spec 488 512 1026
spec 6338 364 6339
spec 6318 5 6340
spec 6289 1 6341
spec 6256 6258 6342
mp 528 6343 1026
= 5296 6056
imp 6345 89
all 6346
imp 6347 89
* 1132 127
s 6349
= 6242 6350
imp 6351 89
all 6352
imp 6353 89
* 6350 5
= 6242 6355
imp 6356 89
all 6357
imp 6358 89
imp 6354 6359
= 6274 17
imp 6361 89
all 6362
imp 6363 89
= 6274 69
imp 6365 89
all 6366
imp 6367 89
imp 6364 6368
all 6369
spec 249 5990 1026
spec 6370 5993 6371
spec 6360 6257 6372
= 7 512
imp 6374 89
all 6375
imp 6376 89
* 6 519
s 6378
* 6379 1
= 6380 6350
imp 6381 89
all 6382
imp 6383 89
imp 6377 6384
spec 6385 5 1026
mp 511 6386 1026
mp 6348 6373 6387
mp 6234 6344 6388
intro 6389
intro 6390
gen 6391
gen 6392
mp 6071 6230 6393
intro 6394
mp 6074 6080 6395
intro 6396
mp 6042 1026 6397
intro 6398
gen 6399
mp 6001 6024 6400
intro 6401
dne 6402
intro 6403
intro 6404
intro 6405
gen 6406
gen 6407
gen 6408
gen 6409
mp 552 5988 6410
intro 6411
mp 460 1026 1026
intro 6413
intro 6414
mp 468 1026 6415
intro 6416
dne 6417
mp 460 1026 6418
mp 466 1026 1026
intro 6420
intro 6421
mp 468 1026 6422
intro 6423
dne 6424
+ 512 17
= 6426 6025
imp 6427 89
all 6428
imp 6429 89
= 5234 17
imp 6431 89
all 6432
+ 519 112
+ 1076 127
= 6434 6435
imp 6436 89
all 6437
imp 6438 89
* 8 991
+ 6440 112
= 6426 6441
spec 6437 8 1026
* 18 1071
+ 6444 127
= 2682 6445
* 5 991
+ 6447 112
= 1 519
refl 512
law 6450
subst 6449 512 6448 1026 6451
* 17 1071
+ 6453 127
+ 6454 1
= 6455 6445
* 1071 5
= 1 6457
refl 5234
law 6459
subst 6458 5234 17 1026 6460
subst 2676 17 5234 6461 2678
+ 6454 6457
= 6463 1
* 127 364
* 1 6465
* 1 364
* 5 6465
* 5 364
+ 6469 112
+ 6468 6470
+ 5 6471
+ 6467 6472
+ 6466 6473
+ 1 6474
= 1 6445
= 6445 1
+ 6468 6469
+ 5 6478
+ 6467 6479
+ 6466 6480
+ 1 6481
+ 6482 112
* 364 512
* 5 6484
* 5 512
* 17 6484
* 17 512
+ 6487 6488
+ 17 6489
+ 6486 6490
+ 6485 6491
+ 5 6492
+ 6493 127
= 6494 1
+ 6481 112
+ 1 6496
+ 6492 127
+ 5 6498
= 6499 8
= 6498 1
+ 6480 112
+ 6466 6502
+ 6491 127
+ 6485 6504
+ 6485 1
= 6505 6506
= 6504 1
+ 6479 112
+ 6467 6509
+ 6490 127
+ 6486 6511
+ 6486 1
= 6512 6513
= 6511 1
+ 6478 112
+ 5 6516
+ 6489 127
+ 17 6518
= 6519 25
+ 6489 1
+ 6488 1
+ 6487 6522
= 6521 6523
* 512 519
* 112 6525
+ 6526 5
+ 6527 1
+ 6526 8
= 6528 6529
all 6530
spec 23 6468 1026
spec 6531 6469 6532
spec 6524 112 6533
refl 6517
law 6535
subst 6520 6516 6471 6534 6536
+ 6490 1
+ 17 6521
= 6538 6539
+ 112 8
= 159 6541
all 6542
spec 23 5 1026
spec 6543 6478 6544
spec 6540 112 6545
subst 6515 6517 6472 6537 6546
refl 6510
law 6548
subst 6514 6509 6472 6547 6549
+ 6491 1
+ 6486 6538
= 6551 6552
* 17 519
+ 6554 5
+ 6555 1
+ 6554 8
= 6556 6557
all 6558
spec 23 6467 1026
spec 6559 6479 6560
spec 6553 112 6561
subst 6508 6510 6473 6550 6562
refl 6503
law 6564
subst 6507 6502 6473 6563 6565
+ 6492 1
+ 6485 6551
= 6567 6568
* 17 6525
+ 6570 5
+ 6571 1
+ 6570 8
= 6572 6573
all 6574
spec 23 6466 1026
spec 6575 6480 6576
spec 6569 112 6577
subst 6501 6503 6474 6566 6578
refl 6497
law 6580
subst 6500 6496 6474 6579 6581
+ 6493 1
+ 5 6567
= 6583 6584
spec 23 1 1026
spec 22 6481 6586
spec 6585 112 6587
subst 6495 6497 6475 6582 6588
= 6445 5393
= 6444 1
+ 6465 364
+ 51 6592
* 13 6593
+ 5 17
+ 6484 512
+ 51 6596
* 6595 6597
= 6598 1
+ 6466 6467
+ 1 6600
+ 6601 6479
+ 6485 6486
+ 5 6603
+ 6604 6490
= 6605 1
+ 6600 6479
+ 1 6607
+ 6603 6490
+ 5 6609
= 6610 8
+ 6603 1
+ 6485 6513
= 6612 6613
spec 6575 6467 6576
spec 6614 6479 6615
refl 6608
law 6617
subst 6611 6607 6481 6616 6618
+ 6604 1
+ 5 6612
= 6620 6621
spec 22 6600 6586
spec 6622 6479 6623
subst 6606 6608 6482 6619 6624
* 1 6593
* 5 6593
+ 6626 6627
* 5 6597
* 17 6597
+ 6629 6630
= 6631 1
+ 6601 6627
+ 6604 6630
= 6634 6620
= 6630 1
* 5 51
* 5 6592
+ 6637 6638
* 17 51
* 17 6596
+ 6640 6641
= 6642 1
+ 5 6638
+ 17 6641
= 6645 25
+ 6484 1
* 17 6647
+ 6487 70
= 6648 6649
* 112 8
+ 148 238
= 6651 6652
all 6653
spec 74 5 1026
spec 6654 6465 6655
spec 6650 364 6656
refl 6644
law 6658
subst 6646 6638 6478 6657 6659
+ 1 6641
= 6642 6661
spec 53 5 1026
refl 6639
law 6664
subst 6662 6637 5 6663 6665
subst 6643 6644 6479 6660 6666
* 17 216
+ 6640 70
= 6668 6669
spec 6654 51 6655
spec 6670 6592 6671
subst 6636 6639 6479 6667 6672
refl 6633
law 6674
subst 6635 6627 6479 6673 6675
+ 1 6630
= 6631 6677
= 6629 1
* 1 6592
+ 52 6680
* 5 6596
+ 6637 6682
= 6683 1
+ 1 6680
+ 5 6682
= 6686 8
* 5 6647
+ 6485 59
= 6688 6689
spec 74 1 1026
spec 73 6465 6691
spec 6690 364 6692
refl 6685
law 6694
subst 6687 6680 6600 6693 6695
+ 1 6682
= 6683 6697
spec 53 1 1026
refl 6681
law 6700
subst 6698 52 1 6699 6701
subst 6684 6685 6601 6696 6702
* 5 216
+ 6637 59
= 6704 6705
spec 73 51 6691
spec 6706 6592 6707
subst 6679 6681 6601 6703 6708
refl 6628
law 6710
subst 6678 6626 6601 6709 6711
subst 6632 6633 6602 6676 6712
* 6595 1
+ 59 70
= 6714 6715
spec 80 1 1026
spec 79 5 6717
spec 6716 6593 6718
subst 6599 6628 6602 6713 6719
subst 6599 6602 6482 6625 6720
* 13 991
* 6595 1071
= 6723 6714
= 1071 1
+ 6592 51
+ 6596 51
= 6727 1
+ 6465 2481
+ 6484 216
+ 51 6647
= 6730 6731
+ 6525 8
+ 6525 1
+ 5 6734
= 6733 6735
all 6736
spec 34 6465 1026
spec 6737 51 6738
spec 6732 364 6739
+ 6465 2493
+ 6484 2495
= 6742 6647
refl 6741
law 6744
subst 6743 2493 2481 2501 6745
+ 6596 1
+ 6484 1096
= 6747 6748
+ 6525 5
+ 6750 1
= 6751 6733
all 6752
spec 23 6465 1026
spec 6753 364 6754
spec 6749 51 6755
subst 6728 6741 6729 6746 6756
subst 6728 6729 6593 6740 6757
s 6592
= 1 6727
+ 6592 0
s 6761
+ 6596 0
s 6763
= 6764 193
add0 6592
law 6766
refl 6762
law 6768
subst 6765 6761 6592 6767 6769
addS 6592 0
law 6771
subst 6728 6762 6759 6770 6772
refl 6726
law 6774
subst 6760 6726 6759 6773 6775
= 1071 193
= 1070 1
* 2581 364
* 2481 512
= 6780 1
+ 364 6465
spec 2499 6465 2500
+ 6105 6465
* 51 512
+ 6785 6484
+ 1 6484
= 6786 6787
spec 56 364 1026
refl 6784
law 6790
subst 6788 6105 364 6789 6791
* 2481 1
* 364 1
+ 55 6794
= 6793 6795
* 2523 1
+ 55 59
= 6797 6798
all 6799
spec 80 51 1026
spec 6800 127 6801
spec 6796 364 6802
subst 6781 6784 6782 6792 6803
subst 6781 6782 6592 6783 6804
* 1 512
= 1070 6806
refl 990
law 6808
subst 6807 561 2581 2644 6809
subst 6778 6779 6592 6805 6810
refl 991
law 6812
subst 6777 990 6592 6811 6813
subst 6725 6759 6726 6776 6814
subst 6725 6726 6593 6758 6815
refl 6722
law 6817
subst 6724 991 6593 6816 6818
= 6444 1076
spec 5970 1 5971
refl 6440
law 6822
subst 6820 8 13 6821 6823
subst 6591 6722 6594 6819 6824
subst 6591 6594 6482 6721 6825
refl 6441
law 6827
subst 6590 6440 6482 6826 6828
subst 6477 6483 6475 6589 6829
subst 6476 6441 6475 6830 6828
+ 6472 6601
+ 6488 127
+ 6487 6833
+ 17 6834
+ 6835 6604
= 6836 1
+ 6467 6471
+ 6466 6838
+ 1 6839
+ 5 6840
+ 6486 6834
+ 6485 6842
+ 5 6843
+ 17 6844
= 6845 1
+ 5 6839
+ 1 6847
+ 17 6843
+ 5 6849
= 6850 8
= 6849 1
+ 5 6838
+ 6466 6853
+ 17 6842
+ 6485 6855
= 6856 6506
+ 17 6513
+ 6486 25
= 6858 6859
+ 5 113
= 6541 6861
all 6862
spec 34 5 1026
spec 6863 6467 6864
spec 6860 6471 6865
refl 6854
law 6867
subst 6857 6853 6473 6866 6868
+ 17 6506
+ 6485 25
= 6870 6871
spec 6863 6466 6864
spec 6872 6838 6873
subst 6852 6854 6474 6869 6874
refl 6848
law 6876
subst 6851 6847 6474 6875 6877
spec 6863 1 6864
spec 32 6839 6879
subst 6846 6848 6475 6878 6880
+ 6471 6601
+ 5 6882
+ 6834 6604
+ 17 6884
= 6885 25
= 6884 1
+ 6467 6470
+ 6466 6888
+ 1 6889
+ 6468 6890
+ 6486 6833
+ 6485 6892
+ 5 6893
+ 6487 6894
= 6895 1
+ 6468 6889
+ 1 6897
+ 6487 6893
+ 5 6899
= 6900 8
= 6899 1
+ 6468 6888
+ 6466 6903
+ 6487 6892
+ 6485 6905
= 6906 6506
+ 6487 6513
+ 6487 1
+ 6486 6909
= 6908 6910
+ 6526 1
+ 5 6912
= 6529 6913
all 6914
spec 34 6468 1026
spec 6915 6467 6916
spec 6911 6470 6917
refl 6904
law 6919
subst 6907 6903 6838 6918 6920
+ 6487 6506
+ 6485 6909
= 6922 6923
spec 6915 6466 6916
spec 6924 6888 6925
subst 6902 6904 6839 6921 6926
refl 6898
law 6928
subst 6901 6897 6839 6927 6929
+ 6487 8
+ 5 6909
= 6931 6932
spec 6915 1 6916
spec 6933 6889 6934
subst 6896 6898 6840 6930 6935
+ 6470 6601
+ 6468 6937
+ 6833 6604
+ 6487 6939
= 6940 6909
= 6939 1
+ 6467 112
+ 6466 6943
+ 1 6944
+ 6469 6945
+ 6486 127
+ 6485 6947
+ 5 6948
+ 6488 6949
= 6950 1
+ 6469 6944
+ 1 6952
+ 6488 6948
+ 5 6954
= 6955 8
= 6954 1
+ 6469 6943
+ 6466 6958
+ 6488 6947
+ 6485 6960
= 6961 6506
+ 6488 6513
+ 6486 6522
= 6963 6964
* 112 519
+ 6966 8
+ 6966 1
+ 5 6968
= 6967 6969
all 6970
spec 34 6469 1026
spec 6971 6467 6972
spec 6965 112 6973
refl 6959
law 6975
subst 6962 6958 6888 6974 6976
+ 6488 6506
+ 6485 6522
= 6978 6979
spec 6971 6466 6972
spec 6980 6943 6981
subst 6957 6959 6889 6977 6982
refl 6953
law 6984
subst 6956 6952 6889 6983 6985
+ 6488 8
+ 5 6522
= 6987 6988
spec 6971 1 6972
spec 6989 6944 6990
subst 6951 6953 6890 6986 6991
+ 112 6601
+ 6469 6993
+ 127 6604
+ 6488 6995
= 6996 6522
= 6995 1
+ 112 6600
+ 1 6999
+ 127 6603
+ 5 7001
= 7002 8
= 7001 1
+ 112 6467
+ 6466 7005
+ 127 6486
+ 6485 7007
= 7008 6506
= 128 5393
spec 15 112 1026
spec 7010 6467 7011
refl 7006
law 7013
subst 7009 7005 6943 7012 7014
+ 127 6506
+ 6485 128
= 7016 7017
+ 364 8
+ 5 1035
= 7019 7020
all 7021
spec 34 112 1026
spec 7022 6466 7023
spec 7018 6467 7024
subst 7004 7006 6944 7015 7025
refl 7000
law 7027
subst 7003 6999 6944 7026 7028
+ 127 8
+ 5 128
= 7030 7031
spec 7022 1 7023
spec 7032 6600 7033
subst 6998 7000 6945 7029 7034
refl 6994
law 7036
subst 6997 6993 6945 7035 7037
+ 6833 1
+ 6488 128
= 7039 7040
+ 6966 5
+ 7042 1
= 7043 6967
all 7044
spec 23 6469 1026
spec 7045 112 7046
spec 7041 6601 7047
subst 6942 6994 6946 7038 7048
subst 6942 6946 6890 6992 7049
refl 6938
law 7051
subst 6941 6937 6890 7050 7052
+ 6834 1
+ 6487 7039
= 7054 7055
spec 6531 6470 6532
spec 7056 6601 7057
subst 6887 6938 6891 7053 7058
subst 6887 6891 6840 6936 7059
refl 6883
law 7061
subst 6886 6882 6840 7060 7062
+ 6835 1
+ 17 7054
= 7064 7065
spec 6543 6471 6544
spec 7066 6601 7067
subst 6837 6883 6841 7063 7068
subst 6837 6841 6475 6881 7069
+ 6472 5234
+ 6835 6457
= 7072 7064
= 6457 1
* 6593 1
* 6597 5
= 7076 1
* 6592 1
+ 55 7078
* 51 5
* 6596 5
+ 7080 7081
= 7082 1
+ 1 7078
+ 5 7081
= 7085 8
= 7081 1
* 6465 1
+ 7088 6794
* 6484 5
* 512 5
+ 7090 7091
= 7092 1
+ 6466 6794
+ 6485 7091
= 7095 6506
* 512 1
= 7097 6806
spec 66 364 1026
spec 7098 1 7099
refl 7094
law 7101
subst 7096 6794 6467 7100 7102
+ 1 7091
= 7092 7104
= 7090 1
* 127 6467
* 364 6486
= 7108 1
* 1 127
* 7110 364
* 6469 1
* 5 6794
= 7112 7113
spec 86 1 1026
spec 85 127 7115
spec 7114 364 7116
* 127 1
* 7118 364
* 364 5
* 7120 512
= 7121 6806
= 6794 6467
spec 66 127 1026
spec 7123 1 7124
refl 7119
law 7126
subst 7122 7118 7110 7125 7127
= 1 7121
* 7120 1
* 364 59
= 7130 7131
* 7091 1
* 512 59
= 7133 7134
all 7135
spec 86 127 1026
spec 7136 1 7137
spec 7132 364 7138
subst 7129 7119 7107 7139 7127
subst 7109 7119 7111 7128 7140
subst 7109 7111 6466 7117 7141
* 127 6794
* 364 7091
= 7144 6794
refl 7143
law 7146
subst 7145 6794 6467 7100 7147
* 6484 1
* 364 7097
= 7149 7150
spec 7136 364 7137
spec 7151 1 7152
subst 7106 7143 7107 7148 7153
subst 7106 7107 6466 7142 7154
refl 7089
law 7156
subst 7105 7088 6466 7155 7157
subst 7093 7094 6600 7103 7158
* 6596 1
+ 7149 7097
= 7160 7161
* 6750 1
* 6525 1
+ 7164 59
= 7163 7165
all 7166
spec 80 6465 1026
spec 7167 364 7168
spec 7162 1 7169
subst 7087 7089 6600 7159 7170
refl 7084
law 7172
subst 7086 7078 6600 7171 7173
+ 1 7081
= 7082 7175
spec 56 1 1026
refl 7079
law 7178
subst 7176 55 1 7177 7179
subst 7083 7084 6601 7174 7180
* 6597 1
+ 55 7160
= 7182 7183
spec 6800 6592 6801
spec 7184 1 7185
subst 7077 7079 6601 7181 7186
= 6457 64
subst 7188 991 6593 6816 6460
subst 7074 7075 6601 7187 7189
refl 7071
law 7191
subst 7073 5234 6601 7190 7192
+ 1 6457
= 6463 7194
= 6454 1
= 6454 5393
= 6453 1
= 6453 70
refl 6447
law 7200
subst 7199 991 6593 6816 7201
subst 7198 6627 6479 6673 7202
refl 6448
law 7204
subst 7197 6447 6479 7203 7205
subst 7196 6509 6472 6547 7206
+ 6448 5234
refl 7208
law 7209
subst 7195 6448 6472 7207 7210
subst 6464 7071 6832 7193 7211
subst 6464 6832 6475 7070 7212
subst 6464 6475 6441 6831 7213
subst 6456 5234 17 6462 7214
subst 6446 6448 512 6452 7215
mp 6442 6443 7216
intro 7217
mp 6439 1026 7218
intro 7219
gen 7220
mp 6433 1026 7221
intro 7222
dne 7223
mp 6430 1026 7224
intro 7225
gen 7226
mp 465 6425 7227
intro 7228
dne 7229
mp 479 6419 7230
intro 7231
intro 7232
intro 7233
gen 7234
gen 7235
gen 7236
gen 7237
gen 7238
mp 489 6412 7239
intro 7240
* 127 112
+ 7242 17
* 666 7243
+ 112 7244
= 7245 1
* 5 112
* 1 7247
* 17 112
* 1 7249
* 112 112
* 17 7251
* 1 7252
+ 17 7249
+ 5 7254
+ 7253 7255
+ 7250 7256
+ 7248 7257
+ 64 7258
* 5 7243
+ 7260 112
* 7261 561
+ 7262 17
= 1 7263
= 7263 1
+ 7253 7254
+ 7250 7266
+ 7248 7267
+ 64 7268
+ 7269 5
* 5 17
* 17 127
* 5 7272
* 112 127
* 5 7274
* 127 127
* 112 7276
* 5 7277
+ 112 7274
+ 7278 7279
+ 7275 7280
+ 7273 7281
+ 7271 7282
+ 7283 17
= 7284 1
+ 7268 5
+ 64 7286
+ 7282 17
+ 7271 7288
+ 7271 1
= 7289 7290
= 7288 1
+ 7267 5
+ 7248 7293
+ 7281 17
+ 7273 7295
+ 7273 1
= 7296 7297
= 7295 1
+ 7266 5
+ 7250 7300
+ 7280 17
+ 7275 7302
+ 7275 1
= 7303 7304
= 7302 1
+ 7254 5
+ 7253 7307
+ 7279 17
+ 7278 7309
+ 7278 1
= 7310 7311
= 7309 1
+ 5 7249
+ 17 7314
+ 112 25
+ 17 113
= 7316 7317
all 7032
spec 34 17 1026
spec 7319 5 7320
spec 7318 7249 7321
+ 7249 5
+ 17 7323
+ 7274 17
+ 112 7325
= 7326 113
+ 7274 1
+ 1 7274
= 7328 7329
spec 15 7249 1026
spec 7330 5 7331
refl 7324
law 7333
subst 7327 7323 7314 7332 7334
+ 7279 1
+ 112 7328
= 7336 7337
+ 4061 1
= 7339 7030
all 7340
spec 23 17 1026
spec 7341 7249 7342
spec 7338 5 7343
subst 7313 7324 7315 7335 7344
subst 7313 7315 7255 7322 7345
refl 7308
law 7347
subst 7312 7307 7255 7346 7348
+ 7280 1
+ 7278 7336
= 7350 7351
* 364 364
* 127 7353
* 17 7354
+ 7355 5
+ 7356 1
+ 7355 8
= 7357 7358
all 7359
spec 23 7253 1026
spec 7360 7254 7361
spec 7352 5 7362
subst 7306 7308 7256 7349 7363
refl 7301
law 7365
subst 7305 7300 7256 7364 7366
+ 7281 1
+ 7275 7350
= 7368 7369
* 17 6465
+ 7371 5
+ 7372 1
+ 7371 8
= 7373 7374
all 7375
spec 23 7250 1026
spec 7376 7266 7377
spec 7370 5 7378
subst 7299 7301 7257 7367 7379
refl 7294
law 7381
subst 7298 7293 7257 7380 7382
+ 7282 1
+ 7273 7368
= 7384 7385
* 112 364
* 17 7387
+ 7388 5
+ 7389 1
+ 7388 8
= 7390 7391
all 7392
spec 23 7248 1026
spec 7393 7267 7394
spec 7386 5 7395
subst 7292 7294 7258 7383 7396
refl 7287
law 7398
subst 7291 7286 7258 7397 7399
+ 7283 1
+ 7271 7384
= 7401 7402
+ 7323 1
+ 7249 8
= 7404 7405
all 7406
spec 23 64 1026
spec 7407 7268 7408
spec 7403 5 7409
subst 7285 7287 7259 7400 7410
= 7263 42
= 7262 1
+ 7250 17
+ 64 7414
+ 51 112
* 7415 7416
+ 7275 112
+ 7271 7418
* 7419 2581
= 7420 1
+ 64 7248
+ 7422 7267
+ 7271 7273
+ 7424 1
+ 7271 7297
= 7425 7426
spec 7407 7248 7408
spec 7427 7267 7428
* 64 7416
* 7414 7416
+ 7430 7431
* 7271 2581
* 7418 2581
+ 7433 7434
= 7435 1
+ 7422 7431
+ 7424 7434
= 7438 7425
= 7434 1
+ 7250 7253
+ 7441 7254
+ 7275 7278
+ 7443 1
+ 7275 7311
= 7444 7445
spec 7376 7253 7377
spec 7446 7254 7447
* 7250 7416
* 17 7416
+ 7449 7450
* 7275 2581
* 112 2581
+ 7452 7453
= 7454 1
+ 7441 7450
+ 7443 7453
= 7457 7444
= 7453 1
+ 6640 7249
* 112 51
+ 7461 7274
= 7462 7329
spec 53 17 1026
refl 7460
law 7465
subst 7463 6640 17 7464 7466
* 112 216
+ 7461 238
= 7468 7469
* 127 8
* 127 5
+ 7472 7118
= 7471 7473
all 7474
spec 74 17 1026
spec 7475 51 7476
spec 7470 112 7477
subst 7459 7460 7254 7467 7478
refl 7456
law 7480
subst 7458 7450 7254 7479 7481
+ 1 7453
= 7454 7483
= 7452 1
* 7250 51
* 7250 112
+ 7486 7487
* 7275 51
* 7275 127
+ 7489 7490
= 7491 1
+ 7250 7487
+ 7275 7490
= 7494 7304
= 7490 1
* 7249 112
* 1 7497
* 7274 127
* 5 7499
= 7500 59
* 7274 1
* 112 7118
= 7502 7503
* 7472 1
* 127 59
= 7505 7506
all 7507
spec 86 17 1026
spec 7508 112 7509
spec 7504 112 7510
refl 7498
law 7512
subst 7501 7497 7252 7511 7513
* 7275 1
* 5 7502
= 7515 7516
spec 85 7249 7115
spec 7517 112 7518
subst 7496 7498 7253 7514 7519
refl 7493
law 7521
subst 7495 7487 7253 7520 7522
+ 1 7490
= 7491 7524
spec 53 7250 1026
refl 7488
law 7527
subst 7525 7486 7250 7526 7528
subst 7492 7493 7441 7523 7529
* 7275 216
+ 7489 7515
= 7531 7532
* 7371 8
* 7371 5
* 7371 1
+ 7535 7536
= 7534 7537
all 7538
spec 74 7250 1026
spec 7539 51 7540
spec 7533 112 7541
subst 7485 7488 7441 7530 7542
refl 7451
law 7544
subst 7484 7449 7441 7543 7545
subst 7455 7456 7442 7482 7546
* 7418 1
+ 7515 238
= 7548 7549
* 7372 1
+ 7536 59
= 7551 7552
all 7553
spec 80 7250 1026
spec 7554 17 7555
spec 7550 7416 7556
subst 7440 7451 7442 7547 7557
subst 7440 7442 7267 7448 7558
refl 7437
law 7560
subst 7439 7431 7267 7559 7561
+ 1 7434
= 7435 7563
= 7433 1
* 64 51
* 64 112
+ 7566 7567
* 7271 51
* 7271 127
+ 7569 7570
= 7571 1
+ 64 7567
+ 7271 7570
= 7574 7290
* 7271 1
* 5 70
= 7576 7577
spec 85 5 7115
spec 7578 112 7579
refl 7573
law 7581
subst 7575 7567 7248 7580 7582
+ 1 7570
= 7571 7584
spec 53 64 1026
refl 7568
law 7587
subst 7585 7566 64 7586 7588
subst 7572 7573 7422 7583 7589
* 7271 216
+ 7569 7576
= 7591 7592
* 7249 8
* 7249 5
* 7249 1
+ 7595 7596
= 7594 7597
all 7598
spec 74 64 1026
spec 7599 51 7600
spec 7593 112 7601
subst 7565 7568 7422 7590 7602
refl 7432
law 7604
subst 7564 7430 7422 7603 7605
subst 7436 7437 7423 7562 7606
* 7419 1
+ 7576 7548
= 7608 7609
* 7323 1
+ 7596 59
= 7611 7612
all 7613
spec 80 64 1026
spec 7614 7414 7615
spec 7610 7416 7616
subst 7421 7432 7423 7607 7617
subst 7421 7423 7269 7429 7618
* 7415 283
* 7419 561
= 7621 7608
= 561 1
+ 112 51
spec 7010 51 7011
= 1 2621
= 2621 1
+ 112 0
s 7628
= 2629 193
add0 112
law 7631
refl 7629
law 7633
subst 7630 7628 112 7632 7634
addS 112 0
law 7636
subst 7627 7629 283 7635 7637
refl 7624
law 7639
subst 7626 7624 283 7638 7640
subst 7623 7624 7416 7625 7641
refl 7620
law 7643
subst 7622 283 7416 7642 7644
* 1 561
= 7262 7646
= 7261 1
+ 64 7250
+ 7649 17
+ 7271 7275
+ 7651 1
+ 7271 7304
= 7652 7653
spec 7407 7250 7408
spec 7654 17 7655
= 7261 2682
= 7260 1
* 1 7314
* 5 25
+ 7271 59
= 7660 7661
spec 73 5 6691
spec 7662 7249 7663
= 7260 59
= 7243 1
= 7243 42
= 7118 7110
spec 66 112 1026
spec 7668 17 7669
refl 445
law 7671
subst 7667 348 7249 7670 7672
subst 7666 7323 7314 7332 7673
refl 448
law 7675
subst 7665 445 7314 7674 7676
subst 7658 7659 7649 7664 7677
refl 449
law 7679
subst 7657 448 7649 7678 7680
subst 7648 7650 7415 7656 7681
refl 450
law 7683
subst 7647 449 7415 7682 7684
subst 7413 7620 7417 7645 7685
subst 7413 7417 7269 7619 7686
refl 451
law 7688
subst 7412 450 7269 7687 7689
subst 7265 7270 7259 7411 7690
subst 7264 451 7259 7691 7689
+ 7253 7314
+ 7250 7693
+ 7248 7694
+ 64 7695
+ 17 7696
+ 17 7274
+ 7278 7698
+ 7275 7699
+ 7273 7700
+ 7271 7701
+ 112 7702
= 7703 1
+ 17 7695
+ 64 7705
+ 112 7701
+ 7271 7707
= 7708 7290
= 7707 1
+ 17 7694
+ 7248 7711
+ 112 7700
+ 7273 7713
= 7714 7297
= 7713 1
+ 17 7693
+ 7250 7717
+ 112 7699
+ 7275 7719
= 7720 7304
= 7719 1
+ 7253 7315
+ 112 7698
+ 7278 7724
= 7725 7311
refl 7723
law 7727
subst 7726 7315 7255 7322 7728
+ 112 7311
+ 7278 113
= 7730 7731
spec 7319 7253 7320
spec 7732 7314 7733
subst 7722 7723 7256 7729 7734
refl 7718
law 7736
subst 7721 7717 7256 7735 7737
+ 112 7304
+ 7275 113
= 7739 7740
spec 7319 7250 7320
spec 7741 7693 7742
subst 7716 7718 7257 7738 7743
refl 7712
law 7745
subst 7715 7711 7257 7744 7746
+ 112 7297
+ 7273 113
= 7748 7749
spec 7319 7248 7320
spec 7750 7694 7751
subst 7710 7712 7258 7747 7752
refl 7706
law 7754
subst 7709 7705 7258 7753 7755
+ 112 7290
+ 7271 113
= 7757 7758
spec 7319 64 7320
spec 7759 7695 7760
subst 7704 7706 7259 7756 7761
= 7245 113
= 7244 1
* 1 112
+ 1 7765
+ 51 7766
* 7767 7314
* 5 127
+ 5 7769
+ 51 7770
* 7771 7698
= 7772 1
+ 7248 7441
+ 64 7774
+ 7314 7775
+ 7273 7443
+ 7271 7777
+ 7698 7778
= 7779 1
+ 7253 7249
+ 7250 7781
+ 7248 7782
+ 64 7783
+ 5 7784
+ 7278 7274
+ 7275 7786
+ 7273 7787
+ 7271 7788
+ 17 7789
= 7790 1
+ 5 7783
+ 64 7792
+ 17 7788
+ 7271 7794
= 7795 7290
= 7794 1
+ 5 7782
+ 7248 7798
+ 17 7787
+ 7273 7800
= 7801 7297
= 7800 1
+ 5 7781
+ 7250 7804
+ 17 7786
+ 7275 7806
= 7807 7304
+ 17 7311
+ 7278 25
= 7809 7810
spec 6863 7253 6864
spec 7811 7249 7812
refl 7805
law 7814
subst 7808 7804 7693 7813 7815
+ 17 7304
+ 7275 25
= 7817 7818
spec 6863 7250 6864
spec 7819 7781 7820
subst 7803 7805 7694 7816 7821
refl 7799
law 7823
subst 7802 7798 7694 7822 7824
+ 17 7297
+ 7273 25
= 7826 7827
spec 6863 7248 6864
spec 7828 7782 7829
subst 7797 7799 7695 7825 7830
refl 7793
law 7832
subst 7796 7792 7695 7831 7833
+ 17 7290
+ 7271 25
= 7835 7836
spec 6863 64 6864
spec 7837 7783 7838
subst 7791 7793 7696 7834 7839
+ 7249 7775
+ 5 7841
+ 7274 7778
+ 17 7843
= 7844 25
= 7843 1
+ 7249 7774
+ 64 7847
+ 7274 7777
+ 7271 7849
= 7850 7290
= 7849 1
+ 7249 7441
+ 7248 7853
+ 7274 7443
+ 7273 7855
= 7856 7297
= 7855 1
+ 7249 7253
+ 7250 7859
+ 7274 7278
+ 7275 7861
= 7862 7304
spec 7330 7253 7331
refl 7860
law 7865
subst 7863 7859 7781 7864 7866
+ 7274 7304
+ 7275 7328
= 7868 7869
+ 6465 8
+ 6465 1
+ 5 7872
= 7871 7873
all 7874
spec 34 7249 1026
spec 7875 7250 7876
spec 7870 7253 7877
subst 7858 7860 7782 7867 7878
refl 7854
law 7880
subst 7857 7853 7782 7879 7881
+ 7274 7297
+ 7273 7328
= 7883 7884
spec 7875 7248 7876
spec 7885 7441 7886
subst 7852 7854 7783 7882 7887
refl 7848
law 7889
subst 7851 7847 7783 7888 7890
+ 7274 7290
+ 7271 7328
= 7892 7893
spec 7875 64 7876
spec 7894 7774 7895
subst 7846 7848 7784 7891 7896
refl 7842
law 7898
subst 7845 7841 7784 7897 7899
+ 7698 1
+ 17 7328
= 7901 7902
spec 6543 7249 6544
spec 7903 7775 7904
subst 7780 7842 7785 7900 7905
subst 7780 7785 7696 7840 7906
* 51 7314
* 7766 7314
+ 7908 7909
* 51 7698
* 7770 7698
+ 7911 7912
= 7913 1
+ 7314 7909
+ 7698 7912
= 7916 7901
= 7912 1
+ 7248 7253
+ 7649 7919
+ 7273 7278
+ 7651 7921
= 7922 1
+ 7250 7919
+ 64 7924
+ 7275 7921
+ 7271 7926
= 7927 7290
+ 7275 7297
+ 7273 7304
= 7929 7930
+ 7371 1
+ 5 7932
= 7374 7933
all 7934
spec 34 7250 1026
spec 7935 7248 7936
spec 7931 7253 7937
refl 7925
law 7939
subst 7928 7924 7774 7938 7940
spec 7654 7919 7655
subst 7923 7925 7775 7941 7942
* 7765 7314
+ 7659 7944
* 5 7698
* 7769 7698
+ 7946 7947
= 7948 1
+ 7649 7944
+ 7651 7947
= 7951 7652
= 7947 1
* 7765 5
* 7765 7249
+ 7954 7955
* 7769 17
* 7769 7274
+ 7957 7958
= 7959 1
+ 7248 7955
+ 7273 7958
= 7962 7297
= 7958 1
* 112 7249
* 1 7965
* 127 7274
* 5 7967
= 7968 59
= 7967 1
* 348 112
* 7242 127
= 7972 7110
refl 7971
law 7974
subst 7973 348 7249 7670 7975
= 1 7972
* 7242 1
* 127 238
= 7978 7979
all 7132
spec 86 112 1026
spec 7981 17 7982
spec 7980 112 7983
subst 7977 7971 7965 7984 7975
subst 7970 7971 7497 7976 7985
subst 7970 7497 7252 7511 7986
refl 7966
law 7988
subst 7969 7965 7252 7987 7989
* 7769 1
* 5 7118
= 7991 7992
spec 85 112 7115
spec 7993 7249 7994
subst 7964 7966 7253 7990 7995
refl 7961
law 7997
subst 7963 7955 7253 7996 7998
+ 1 7958
= 7959 8000
= 7957 1
* 1 148
* 5 146
= 8004 59
spec 7668 5 7669
refl 8003
law 8007
subst 8005 148 7247 8006 8008
spec 7993 5 7994
subst 8002 8003 7248 8009 8010
refl 7956
law 8012
subst 8001 7954 7248 8011 8013
subst 7960 7961 7919 7999 8014
* 7769 25
+ 7957 7991
= 8016 8017
* 17 364
* 8019 8
* 8019 5
* 8019 1
+ 8021 8022
= 8020 8023
all 8024
spec 74 7765 1026
spec 8025 5 8026
spec 8018 7249 8027
subst 7953 7956 7919 8015 8028
refl 7950
law 8030
subst 7952 7944 7919 8029 8031
+ 1 7947
= 7948 8033
refl 7945
law 8035
subst 8034 7659 7649 7664 8036
subst 7949 7950 7920 8032 8037
* 7770 1
+ 59 7991
= 8039 8040
spec 79 7765 6717
spec 8041 7314 8042
subst 7918 7945 7920 8038 8043
subst 7918 7920 7775 7943 8044
refl 7915
law 8046
subst 7917 7909 7775 8045 8047
+ 1 7912
= 7913 8049
= 7911 1
* 51 7249
+ 7080 8052
* 51 7274
+ 6157 8054
= 8055 1
+ 5 8052
+ 17 8054
= 8058 25
spec 56 7249 1026
refl 8057
law 8061
subst 8059 8052 7249 8060 8062
+ 1 8054
= 8055 8064
spec 56 5 1026
refl 8053
law 8067
subst 8065 7080 5 8066 8068
subst 8056 8057 7314 8063 8069
* 51 25
+ 6157 55
= 8071 8072
* 51 8
+ 7080 55
= 8074 8075
all 8076
spec 74 51 1026
spec 8077 5 8078
spec 8073 7249 8079
subst 8051 8053 7314 8070 8080
refl 7910
law 8082
subst 8050 7908 7314 8081 8083
subst 7914 7915 7776 8048 8084
* 7771 1
+ 55 8039
= 8086 8087
spec 6800 7766 6801
spec 8088 7314 8089
subst 7773 7910 7776 8085 8090
subst 7773 7776 7696 7907 8091
* 7767 445
* 7771 7243
= 8094 8086
refl 8093
law 8096
subst 8095 445 7314 7674 8097
* 1 7243
= 7244 8099
= 666 1
+ 7766 51
+ 7770 51
= 8103 1
+ 51 7765
+ 1 8105
+ 5 216
= 8107 2525
spec 34 1 1026
spec 33 51 8109
spec 8108 7765 8110
+ 7765 51
+ 1 8112
+ 7769 51
+ 5 8114
= 8115 8
+ 7769 1
+ 1 7769
= 8117 8118
spec 15 7765 1026
spec 8119 51 8120
refl 8113
law 8122
subst 8116 8112 8105 8121 8123
+ 7770 1
+ 5 8117
= 8125 8126
spec 22 7765 6586
spec 8127 51 8128
subst 8104 8113 8106 8124 8129
subst 8104 8106 7767 8111 8130
s 7766
= 1 8103
+ 7766 0
s 8134
+ 7770 0
s 8136
= 8137 193
add0 7766
law 8139
refl 8135
law 8141
subst 8138 8134 7766 8140 8142
addS 7766 0
law 8144
subst 8104 8135 8132 8143 8145
refl 8102
law 8147
subst 8133 8102 8132 8146 8148
= 666 193
= 568 1
* 7416 1
* 2581 5
= 8153 1
+ 55 238
+ 7080 7472
= 8156 1
+ 1 238
+ 5 7472
= 8159 8
spec 7668 1 7669
refl 8158
law 8162
subst 8160 238 7765 8161 8163
+ 1 7472
= 8156 8165
refl 8155
law 8167
subst 8166 55 1 7177 8168
subst 8157 8158 7766 8164 8169
* 2581 1
+ 55 7118
= 8171 8172
spec 6800 112 6801
spec 8173 1 8174
subst 8154 8155 7766 8170 8175
= 568 64
refl 288
law 8178
subst 8177 283 7416 7642 8179
subst 8151 8152 7766 8176 8180
refl 444
law 8182
subst 8150 288 7766 8181 8183
subst 8101 8132 8102 8149 8184
subst 8101 8102 7767 8131 8185
refl 446
law 8187
subst 8100 444 7767 8186 8188
subst 7764 8093 7768 8098 8189
subst 7764 7768 7696 8092 8190
refl 447
law 8192
subst 7763 446 7696 8191 8193
subst 7246 7697 7259 7762 8194
subst 7246 7259 451 7692 8195
gen 8196
gen 8197
gen 8198
gen 8199
mp 456 7241 8200
intro 8201
imp 423 5997
all 8203
imp 8204 89
all 8205
imp 8206 89
imp 204 8207
all 8208
spec 8208 1 1026
spec 92 1 1026
mp 92 8210 8211
intro 8212
imp 287 5997
all 8214
imp 8215 89
all 8216
imp 8217 89
imp 379 8218
imp 8208 8219
all 8220
imp 1359 434
all 8222
imp 8223 89
all 8224
imp 8225 89
imp 97 8226
ind 8208
* 6 112
s 8229
* 8230 1
* 303 0
s 8232
= 8231 8233
imp 8234 89
all 8235
imp 8236 89
imp 1359 8237
all 8238
spec 8224 0 1026
mp 8239 8240 1391
intro 8241
intro 8242
mp 8227 8228 8243
spec 5193 5 5194
mp 102 8245 5196
mp 379 8246 1026
mp 204 1026 8247
= 7 561
imp 8249 89
all 8250
imp 8251 89
* 1071 17
s 8253
= 6007 8254
imp 8255 89
all 8256
imp 8257 89
imp 8252 8258
all 8259
imp 8260 89
all 8261
imp 8262 89
* 384 5
= 8264 6199
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
= 113 112
imp 8271 89
all 8272
imp 8273 89
* 514 5
= 8275 6210
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 3790 8282
imp 1034 8283
imp 4658 8284
imp 2332 8285
imp 2961 4701
imp 229 8287
all 8288
* 685 5
s 6242
= 8290 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 379 8298
imp 4782 8299
imp 8289 8300
imp 2347 8301
all 8302
= 59 690
imp 8304 89
all 8305
imp 8306 89
imp 363 8307
imp 229 8308
all 8309
* 3943 5
* 4866 1
s 8312
= 8311 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 379 8320
imp 375 8321
imp 8310 8322
imp 2362 8323
all 8324
all 8325
spec 400 112 1026
spec 8326 17 8327
spec 8303 17 8328
spec 8286 5 8329
mp 359 8330 1026
mp 371 8331 1026
spec 92 17 1026
mp 8274 8332 8333
mp 3843 8334 1026
= 7 563
imp 8336 89
all 8337
imp 8338 89
* 1132 17
s 8340
= 6380 8341
imp 8342 89
all 8343
imp 8344 89
imp 8339 8345
all 8346
imp 8347 89
all 8348
imp 8349 89
= 7 792
imp 8351 89
all 8352
imp 8353 89
* 4956 1
* 1198 17
s 8356
= 8355 8357
imp 8358 89
all 8359
imp 8360 89
imp 8354 8361
all 8362
imp 8363 89
all 8364
imp 8365 89
* 127 8341
+ 8367 17
* 1132 8368
s 8369
= 6380 8370
imp 8371 89
all 8372
imp 8373 89
imp 8339 8374
all 8375
* 17 6199
+ 8377 1
spec 8364 8378 1026
* 3943 1
= 8380 5
imp 8381 89
all 8382
imp 8383 89
s 6457
* 6056 8385
* 112 8385
+ 8387 5
* 1071 8388
s 8389
= 1 8370
* 1132 1
s 8392
* 127 8393
+ 8394 1
* 1132 8395
s 8396
* 6350 8393
= 8397 8398
* 1198 1
s 8400
* 5 8401
+ 8402 1
* 1198 8403
s 8404
* 1198 5
s 8406
* 8407 8401
= 8405 8408
all 8409
spec 411 1071 1026
spec 8410 112 8411
spec 8399 5 8412
refl 8390
law 8414
subst 8391 8390 8386 8413 8415
imp 2684 89
* 6350 8341
= 6380 8418
imp 8419 89
all 8420
imp 8421 89
* 1198 364
s 8423
= 8380 8424
imp 8425 89
all 8426
imp 8427 89
* 8424 5
= 8380 8429
imp 8430 89
all 8431
imp 8432 89
imp 8428 8433
= 6302 17
imp 8435 89
all 8436
imp 8437 89
= 6302 69
imp 8439 89
all 8440
imp 8441 89
imp 8438 8442
all 8443
* 193 512
s 8445
spec 249 8446 1026
spec 8444 6056 8447
spec 8434 8385 8448
= 7 364
imp 8450 89
all 8451
imp 8452 89
= 8355 8424
imp 8454 89
all 8455
imp 8456 89
imp 6377 8457
spec 8458 1 1026
spec 209 127 5944
spec 252 1 1026
spec 251 127 8461
mp 8339 8462 1026
mp 1150 8460 8463
mp 8417 8464 1026
mp 8453 8459 8465
mp 6384 8449 8466
mp 8422 1026 8467
intro 8468
* 1198 112
s 8470
* 8424 8471
= 8355 8472
imp 8473 89
all 8474
imp 8475 89
subst 3730 1 127 1026 3732
* 792 690
s 8478
* 8479 1
= 8480 5
imp 8481 89
all 8482
imp 8483 89
* 8385 6056
= 1 8418
* 6350 1
* 1 6350
= 8487 8488
spec 66 6056 1026
spec 8489 8385 8490
refl 8386
law 8492
subst 8486 8386 8485 8491 8493
* 563 519
s 8495
* 8496 1
= 8497 8341
imp 8498 89
all 8499
imp 8500 89
= 8480 8471
imp 8502 89
all 8503
imp 8504 89
* 8471 5
= 8480 8506
imp 8507 89
all 8508
imp 8509 89
imp 8505 8510
* 786 755
s 8512
* 8513 1
= 8514 17
imp 8515 89
all 8516
imp 8517 89
= 8514 69
imp 8519 89
all 8520
imp 8521 89
imp 8518 8522
all 8523
* 561 512
s 8525
spec 249 8526 1026
spec 8524 8385 8527
spec 8511 6056 8528
* 8526 17
= 8530 8385
spec 8499 17 1026
mp 8531 8532 1026
intro 8533
mp 8501 8529 8534
subst 8484 8485 8386 8494 8535
subst 8476 127 1 8477 8536
mp 8422 1026 8537
intro 8538
mp 8417 8469 8539
intro 8540
dne 8541
subst 8384 8386 8390 8416 8542
intro 8543
gen 8544
mp 8376 8379 8545
intro 8546
mp 8366 1026 8547
intro 8548
gen 8549
mp 8267 1026 8550
intro 8551
dne 8552
mp 8350 1026 8553
intro 8554
gen 8555
mp 8270 8335 8556
intro 8557
dne 8558
mp 8263 1026 8559
intro 8560
gen 8561
mp 8206 8248 8562
intro 8563
dne 8564
intro 8565
intro 8566
gen 8567
mp 8221 8244 8568
mp 8209 8213 8569
intro 8570
intro 8571
gen 8572
gen 8573
mp 443 8202 8574
intro 8575
s 148
* 17 8577
+ 8578 5
* 112 8579
s 8580
= 8581 1
* 17 17
* 5 8583
* 1 8584
* 1 17
+ 8586 7271
+ 8585 8587
+ 51 8588
s 348
* 8590 8577
= 1 8591
= 8591 1
+ 51 7271
+ 51 8586
* 8594 8595
+ 51 7249
+ 51 7247
* 8597 8598
= 8599 1
+ 8585 7271
+ 8595 8601
* 5 7252
+ 8603 7249
+ 8598 8604
= 8605 1
+ 8586 8601
+ 51 8607
+ 7247 8604
+ 51 8609
= 8610 216
+ 8603 1
+ 7247 8612
+ 7247 1
+ 8603 8614
= 8613 8615
+ 7272 8
+ 7272 1
+ 5 8618
= 8617 8619
all 8620
spec 34 8586 1026
spec 8621 8585 8622
spec 8616 7271 8623
refl 8608
law 8625
subst 8611 8607 8588 8624 8626
+ 8598 1
+ 51 8614
= 8628 8629
spec 2527 8586 2528
spec 8630 8601 8631
subst 8606 8608 8589 8627 8632
* 51 8595
* 7271 8595
+ 8634 8635
* 51 8598
* 7249 8598
+ 8637 8638
= 8639 1
+ 8595 8635
+ 8598 8638
= 8642 8628
= 8638 1
+ 7271 8585
+ 7249 1
+ 1 7249
= 8646 8647
spec 15 7271 1026
spec 8648 8585 8649
* 7271 8586
+ 7569 8651
* 7249 51
* 7249 7247
+ 8653 8654
= 8655 1
+ 7271 8651
+ 7249 8654
= 8658 8646
= 8654 1
* 1 8583
* 5 8661
* 5 7251
* 17 8663
= 8664 1
* 64 8583
spec 7578 8583 7579
* 59 8583
* 69 7251
* 1 7251
= 8669 8670
= 70 8586
spec 66 5 1026
spec 8672 1 8673
refl 8668
law 8675
subst 8671 59 64 8674 8676
= 1 8669
* 148 1
* 112 59
= 8679 8680
all 8681
spec 86 5 1026
spec 8682 1 8683
spec 84 8583 8684
subst 8678 8668 8662 8685 8676
subst 8665 8668 8666 8677 8686
subst 8665 8666 8585 8667 8687
* 17 8586
* 5 8689
* 112 7247
* 17 8691
= 8692 70
= 8691 1
* 8586 17
* 7247 1
* 5 238
= 8696 8697
spec 85 17 7115
spec 8698 17 8699
* 70 17
* 148 112
= 8702 7765
= 238 7765
spec 66 17 1026
spec 8704 1 8705
refl 8701
law 8707
subst 8703 70 8586 8706 8708
= 1 8702
spec 7508 1 7509
spec 8681 17 8711
subst 8710 8701 8689 8712 8708
subst 8694 8701 8695 8709 8713
subst 8694 8695 8661 8700 8714
refl 8690
law 8716
subst 8693 8689 8661 8715 8717
* 17 238
= 7596 8719
spec 8682 17 8683
spec 8720 8586 8721
subst 8660 8690 8662 8718 8722
subst 8660 8662 8585 8688 8723
refl 8657
law 8725
subst 8659 8651 8585 8724 8726
+ 1 8654
= 8655 8728
spec 53 7271 1026
refl 8652
law 8731
subst 8729 7569 7271 8730 8732
subst 8656 8657 8645 8727 8733
* 7249 216
+ 8653 7596
= 8735 8736
* 7274 8
* 7274 5
+ 8739 7502
= 8738 8740
all 8741
spec 74 7271 1026
spec 8742 51 8743
spec 8737 8586 8744
subst 8644 8652 8645 8734 8745
subst 8644 8645 8601 8650 8746
refl 8641
law 8748
subst 8643 8635 8601 8747 8749
+ 1 8638
= 8639 8751
= 8637 1
* 51 51
* 51 8586
+ 8754 8755
* 51 7247
+ 8754 8757
= 8758 1
+ 51 8755
+ 51 8757
= 8761 216
spec 56 8586 1026
refl 8760
law 8764
subst 8762 8755 8586 8763 8765
+ 1 8757
= 8758 8767
spec 56 51 1026
refl 8756
law 8770
subst 8768 8754 51 8769 8771
subst 8759 8760 8595 8766 8772
* 51 216
+ 8754 55
= 8774 8775
spec 8077 51 8078
spec 8776 8586 8777
subst 8753 8756 8595 8773 8778
refl 8636
law 8780
subst 8752 8634 8595 8779 8781
subst 8640 8641 8602 8750 8782
* 8597 1
+ 55 7596
= 8784 8785
spec 6800 7271 6801
spec 8786 8595 8787
subst 8600 8636 8602 8783 8788
subst 8600 8602 8589 8633 8789
* 8594 402
* 8597 8577
= 8792 8784
= 8577 1
+ 8586 51
+ 1 7247
= 8614 8796
spec 15 8586 1026
spec 8797 51 8798
s 8586
+ 7247 51
= 1 8801
= 8801 1
+ 8586 0
s 8804
+ 7247 0
s 8806
= 8807 193
add0 8586
law 8809
refl 8805
law 8811
subst 8808 8804 8586 8810 8812
addS 8586 0
law 8814
subst 8803 8805 8800 8813 8815
refl 8795
law 8817
subst 8802 8795 8800 8816 8818
= 8577 193
refl 402
law 8821
subst 8820 70 8586 8706 8822
subst 8794 8800 8795 8819 8823
subst 8794 8795 8595 8799 8824
refl 8791
law 8826
subst 8793 402 8595 8825 8827
* 1 8577
= 8591 8829
= 8590 1
+ 7271 51
spec 8648 51 8649
s 7271
+ 7249 51
= 1 8835
= 8835 1
+ 7271 0
s 8838
+ 7249 0
s 8840
= 8841 193
add0 7271
law 8843
refl 8839
law 8845
subst 8842 8838 7271 8844 8846
addS 7271 0
law 8848
subst 8837 8839 8834 8847 8849
refl 8832
law 8851
subst 8836 8832 8834 8850 8852
= 8590 193
spec 8704 5 8705
refl 407
law 8856
subst 8854 69 7271 8855 8857
subst 8831 8834 8832 8853 8858
subst 8831 8832 8594 8833 8859
refl 408
law 8861
subst 8830 407 8594 8860 8862
subst 8593 8791 8596 8828 8863
subst 8593 8596 8589 8790 8864
subst 8592 408 8589 8865 8862
+ 8588 51
+ 7247 7249
+ 8603 8868
+ 8869 51
= 8870 1
+ 51 8587
+ 8585 8872
+ 8603 216
+ 51 8612
= 8874 8875
* 17 7277
+ 8877 8
+ 8877 1
+ 5 8879
= 8878 8880
all 8881
spec 34 8585 1026
spec 8882 51 8883
spec 8876 8587 8884
+ 8587 51
+ 8585 8886
+ 8868 51
+ 8603 8888
= 8889 8612
= 8888 1
+ 8586 8594
+ 7247 216
= 8893 8629
spec 8621 51 8622
spec 8894 7271 8895
+ 8586 8832
+ 7247 8835
= 8898 8614
refl 8897
law 8900
subst 8899 8832 8594 8833 8901
+ 8868 1
+ 7247 8646
= 8903 8904
+ 7272 5
+ 8906 1
= 8907 8617
all 8908
spec 23 8586 1026
spec 8909 7271 8910
spec 8905 51 8911
subst 8891 8897 8892 8902 8912
subst 8891 8892 8872 8896 8913
refl 8887
law 8915
subst 8890 8886 8872 8914 8916
+ 8869 1
+ 8603 8903
= 8918 8919
+ 8877 5
+ 8921 1
= 8922 8878
all 8923
spec 23 8585 1026
spec 8924 8587 8925
spec 8920 51 8926
subst 8871 8887 8873 8917 8927
subst 8871 8873 8589 8885 8928
s 8588
= 1 8870
+ 8588 0
s 8932
+ 8869 0
s 8934
= 8935 193
add0 8588
law 8937
refl 8933
law 8939
subst 8936 8932 8588 8938 8940
addS 8588 0
law 8942
subst 8871 8933 8930 8941 8943
refl 8867
law 8945
subst 8931 8867 8930 8944 8946
= 8581 193
= 8580 1
* 1 7271
+ 8950 5
+ 1 8951
* 17 8952
* 5 7249
+ 8954 17
+ 5 8955
* 112 8956
= 8957 1
* 17 8951
+ 70 8959
* 112 8955
+ 148 8961
= 8962 1
+ 8586 8959
+ 7247 8961
= 8965 8614
= 8961 1
* 17 8950
+ 8968 69
* 112 8954
+ 8970 348
= 8971 1
+ 8585 69
+ 8603 348
= 8974 8612
refl 8973
law 8976
subst 8975 69 7271 8855 8977
+ 1 348
= 8971 8979
= 8970 1
* 17 7271
* 1 8982
* 5 7965
= 8984 59
= 7965 1
* 7271 17
spec 8720 17 8721
* 69 17
= 7971 7765
refl 8989
law 8991
subst 8990 69 7271 8855 8992
= 1 7971
* 348 1
* 112 70
= 8995 8996
spec 7508 5 7509
spec 8997 17 8998
subst 8994 8989 8982 8999 8992
subst 8986 8989 8987 8993 9000
subst 8986 8987 8584 8988 9001
refl 8983
law 9003
subst 8985 8982 8584 9002 9004
* 8586 7271
spec 8698 7271 8699
* 70 7271
* 148 7249
= 9009 7250
refl 9008
law 9011
subst 9010 70 8586 8706 9012
= 1 9009
spec 8681 7271 8711
subst 9014 9008 8968 9015 9012
subst 8981 9008 9006 9013 9016
subst 8981 9006 8983 9007 9017
subst 8981 8983 8585 9005 9018
refl 8969
law 9020
subst 8980 8968 8585 9019 9021
subst 8972 8973 8601 8978 9022
+ 8954 1
* 112 9024
+ 8970 238
= 9025 9026
spec 7475 8950 7476
spec 9027 5 9028
subst 8967 8969 8601 9023 9029
refl 8964
law 9031
subst 8966 8959 8601 9030 9032
+ 1 8961
= 8962 9034
refl 8960
law 9036
subst 9035 70 8586 8706 9037
subst 8963 8964 8607 9033 9038
spec 7475 1 7476
spec 6653 8951 9040
subst 8958 8960 8607 9039 9041
subst 8958 8607 8588 8624 9042
= 8580 238
= 8579 1
+ 8951 1
+ 8955 5
= 9047 1
+ 8950 13
+ 8954 8
+ 5 9024
= 9050 9051
* 17 7274
+ 9053 8
+ 9053 1
+ 5 9055
= 9054 9056
all 9057
spec 34 8950 1026
spec 9058 1 9059
spec 9052 5 9060
+ 8950 8
+ 8954 18
= 9063 9024
refl 9062
law 9065
subst 9064 8 13 6821 9066
+ 8955 1
+ 8954 25
= 9068 9069
+ 9053 5
+ 9071 1
= 9072 9054
all 9073
spec 23 8950 1026
spec 9074 5 9075
spec 9070 1 9076
subst 9048 9062 9049 9067 9077
subst 9048 9049 8952 9061 9078
= 8579 13
= 8578 1
* 5 8595
* 17 8598
= 9083 1
+ 5 8950
spec 5970 8950 5971
* 5 8586
+ 6637 9087
* 17 7247
+ 6640 9089
= 9090 1
+ 5 9087
+ 17 9089
= 9093 25
= 9089 1
* 64 17
spec 7578 17 7579
* 59 17
* 69 112
= 9099 7765
refl 9098
law 9101
subst 9100 59 64 8674 9102
= 1 9099
spec 84 17 8684
subst 9104 9098 9087 9105 9102
subst 9095 9098 9096 9103 9106
subst 9095 9096 8950 9097 9107
refl 9092
law 9109
subst 9094 9087 8950 9108 9110
+ 1 9089
= 9090 9112
refl 9088
law 9114
subst 9113 6637 5 6663 9115
subst 9091 9092 9085 9111 9116
spec 6670 8586 6671
subst 9084 9088 9085 9117 9118
subst 9084 9085 8951 9086 9119
= 8578 70
refl 403
law 9122
subst 9121 402 8595 8825 9123
subst 9081 9082 8951 9120 9124
refl 404
law 9126
subst 9080 403 8951 9125 9127
subst 9045 9046 8952 9079 9128
refl 405
law 9130
subst 9044 404 8952 9129 9131
subst 8949 8953 8588 9043 9132
refl 406
law 9134
subst 8948 405 8588 9133 9135
subst 8582 8930 8867 8947 9136
subst 8582 8867 8589 8929 9137
subst 8582 8589 408 8866 9138
gen 9139
gen 9140
gen 9141
mp 412 8576 9142
intro 9143
* 4344 5
* 8526 1
s 9146
= 9145 9147
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
= 58 364
imp 9155 89
all 9156
spec 4657 193 1026
spec 220 1 1026
mp 220 9158 9159
= 113 127
imp 9161 89
all 9162
imp 9163 89
imp 635 186
imp 4493 9165
spec 1380 17 1381
spec 9166 112 9167
+ 193 5
= 9169 17
spec 421 5 1026
+ 6 17
= 9172 1
+ 51 13
+ 168 5
= 1 9175
= 9175 1
+ 51 17
+ 9178 5
= 9179 1
+ 51 18
= 9181 216
refl 2525
law 9183
subst 9182 8 13 6821 9184
+ 9178 1
+ 51 25
= 9186 9187
spec 2527 5 2528
spec 9188 1 9189
subst 9180 2525 9174 9185 9190
= 9175 13
= 168 1
+ 5 51
spec 5970 51 5971
+ 17 51
= 1 9196
= 9196 1
+ 5 0
s 9199
+ 17 0
s 9201
= 9202 193
add0 5
law 9204
refl 9200
law 9206
subst 9203 9199 5 9205 9207
addS 5 0
law 9209
subst 9198 9200 6 9208 9210
refl 9194
law 9212
subst 9197 9194 6 9211 9213
subst 9193 9194 2523 9195 9214
refl 7
law 9216
subst 9192 6 2523 9215 9217
subst 9177 2524 9174 9191 9218
subst 9176 7 9174 9219 9217
+ 216 5
spec 2527 1 2528
spec 2526 5 9222
= 9172 42
= 6 1
+ 1 51
spec 15 1 1026
spec 14 51 9227
= 1 9194
= 9194 1
+ 1 0
s 9231
= 9200 193
add0 1
law 9234
refl 9232
law 9236
subst 9233 9231 1 9235 9237
addS 1 0
law 9239
subst 9230 9232 193 9238 9240
refl 9226
law 9242
subst 9229 9226 193 9241 9243
subst 9225 9226 216 9228 9244
refl 9169
law 9246
subst 9224 193 216 9245 9247
subst 9173 9221 9174 9223 9248
subst 9173 9174 7 9220 9249
subst 9173 7 17 1026 9250
mp 9170 9171 9251
intro 9252
mp 423 9168 9253
mp 9164 9254 1026
mp 3790 9160 9255
* 976 5
s 8497
= 9257 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
* 4344 1
* 4343 4343
* 4343 9267
s 9268
= 9266 9269
imp 9270 89
all 9271
= 216 4343
imp 9273 89
all 9274
imp 9275 89
spec 346 380 1026
= 216 568
imp 9278 89
all 9279
imp 9280 89
imp 229 9281
imp 6146 9282
spec 236 168 1026
spec 9283 364 9284
mp 6142 9285 6178
mp 2347 9286 1026
mp 9276 9277 9287
* 1056 5
s 8480
= 9289 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
* 561 17
* 561 975
* 9298 9299
+ 9300 5
* 976 9301
= 9302 9258
imp 9303 89
all 9304
imp 9305 89
* 283 5
* 283 4343
* 9307 9308
+ 9309 1
spec 9295 9310 1026
* 4344 9310
* 8526 9309
s 9313
= 9312 9314
spec 9304 9309 1026
= 9302 1
* 4344 9309
+ 9318 9266
* 976 9300
+ 9320 9257
= 9321 1
+ 9318 9269
* 975 975
* 975 9324
s 9325
+ 9320 9326
= 9327 1
* 513 9309
s 9329
+ 9318 9330
* 4705 9300
s 9332
+ 9320 9333
= 9334 1
+ 4344 513
* 9336 9309
s 9337
+ 976 4705
* 9339 9300
s 9340
* 1 9300
s 9342
= 9341 9343
= 1 8496
= 8496 1
+ 283 168
* 9347 512
s 9348
+ 561 283
* 9350 519
s 9351
= 9352 1
+ 4343 513
s 9354
= 1 9339
+ 976 1
+ 975 1
s 9358
= 9357 9359
spec 11 4343 1026
spec 9360 513 9361
refl 9336
law 9363
subst 9356 9336 9355 9362 9364
= 9352 193
* 9350 1
+ 571 288
= 9367 9368
+ 563 5
* 9370 1
+ 5408 59
= 9371 9372
all 9373
spec 80 283 1026
spec 9374 168 9375
spec 9369 512 9376
refl 9349
law 9378
subst 9366 9348 9354 9377 9379
subst 9353 9355 9336 9365 9380
* 1 519
s 9382
= 8496 9383
+ 283 17
s 9385
= 1 9350
addS 283 17
law 9388
refl 9347
law 9390
subst 9387 9347 9386 9389 9391
= 563 193
+ 561 112
= 1 9394
refl 9385
law 9396
subst 9395 9385 127 1026 9397
refl 561
law 9399
subst 9393 127 9385 9398 9400
subst 2620 9386 9347 9392 9401
refl 8526
law 9403
subst 9384 561 9347 9402 9404
subst 9346 9349 9336 9381 9405
subst 9345 8526 9336 9406 9404
refl 9338
law 9408
subst 9344 9336 8526 9407 9409
+ 9318 9329
s 9411
+ 9320 9332
s 9413
= 9414 193
= 1 9340
* 9339 1
* 976 1
* 4705 1
+ 9418 9419
= 9417 9420
+ 1056 5
* 9422 1
* 1056 1
+ 9424 59
= 9423 9425
all 9426
spec 80 4344 1026
spec 9427 513 9428
spec 9421 9309 9429
refl 9337
law 9431
subst 9416 9337 9411 9430 9432
refl 9412
law 9434
subst 9415 9411 9337 9433 9435
addS 9318 9329
law 9437
subst 9335 9412 9338 9436 9438
subst 9335 9338 9314 9410 9439
+ 9320 193
= 9327 9441
= 1 9332
= 9332 1
* 168 9307
* 512 9308
* 9445 9446
* 519 9299
* 1 9448
= 9449 9325
* 283 9298
= 1 9451
= 9451 1
* 168 5
* 283 9454
* 283 17
* 561 9456
= 9457 571
refl 9455
law 9459
subst 9458 9454 512 1026 9460
+ 8954 7247
+ 7271 9462
+ 5 9463
= 1 9457
= 9457 1
+ 5 7271
* 7416 9467
* 2581 7254
= 9469 1
+ 9467 9462
+ 7254 1
+ 17 8646
= 9472 9473
spec 6543 7271 6544
spec 9474 9462 9475
* 51 9467
* 112 9467
+ 9477 9478
* 51 7254
* 127 7254
+ 9480 9481
= 9482 1
+ 9467 9478
+ 7254 9481
= 9485 9472
= 9481 1
+ 7247 8954
+ 1 7272
= 8618 9489
spec 15 7247 1026
spec 9490 8954 9491
* 112 7271
+ 148 9493
* 127 7249
+ 146 9495
= 9496 1
+ 7247 9493
+ 7272 9495
= 9499 8618
= 9495 1
* 5 348
* 17 7242
= 9503 70
refl 9502
law 9505
subst 9504 348 7249 7670 9506
* 7247 17
* 7272 1
* 17 7118
= 9509 9510
spec 8682 112 8683
spec 9511 17 9512
* 148 17
* 146 112
= 9515 7765
refl 9514
law 9517
subst 9516 148 7247 8006 9518
= 1 9515
* 146 1
* 127 70
= 9521 9522
spec 7981 5 7982
spec 9523 17 9524
subst 9520 9514 9493 9525 9518
subst 9501 9514 9508 9519 9526
subst 9501 9508 9502 9513 9527
subst 9501 9502 8954 9507 9528
refl 9498
law 9530
subst 9500 9493 8954 9529 9531
+ 1 9495
= 9496 9533
refl 9494
law 9535
subst 9534 148 7247 8006 9536
subst 9497 9498 9488 9532 9537
* 127 25
+ 146 7118
= 9539 9540
* 364 8
+ 7120 6794
= 9542 9543
all 9544
spec 74 112 1026
spec 9545 5 9546
spec 9541 7271 9547
subst 9487 9494 9488 9538 9548
subst 9487 9488 9462 9492 9549
refl 9484
law 9551
subst 9486 9478 9462 9550 9552
+ 1 9481
= 9482 9554
= 9480 1
* 51 7271
+ 7080 9557
+ 6157 8052
= 9559 1
+ 5 9557
+ 17 8052
= 9562 25
spec 56 7271 1026
refl 9561
law 9565
subst 9563 9557 7271 9564 9566
+ 1 8052
= 9559 9568
refl 9558
law 9570
subst 9569 7080 5 8066 9571
subst 9560 9561 9467 9567 9572
spec 8073 7271 8079
subst 9556 9558 9467 9573 9574
refl 9479
law 9576
subst 9555 9477 9467 9575 9577
subst 9483 9484 9471 9553 9578
spec 8173 9467 8174
subst 9470 9479 9471 9579 9580
subst 9470 9471 9464 9476 9581
* 7416 9454
* 2581 9456
= 9584 8171
= 9456 1
* 9178 5
* 7416 17
= 9588 1
+ 7080 69
+ 6157 348
= 9591 1
+ 5 69
+ 17 348
= 9594 25
refl 9593
law 9596
subst 9595 69 7271 8855 9597
= 9591 8979
refl 9590
law 9600
subst 9599 7080 5 8066 9601
subst 9592 9593 9467 9598 9602
= 8152 8155
spec 6800 17 6801
spec 9604 5 9605
subst 9589 9590 9467 9603 9606
= 9456 8586
= 283 1
spec 4274 51 4275
= 1 7624
= 7624 1
= 7629 193
add0 17
law 9614
refl 9202
law 9616
subst 9613 9201 17 9615 9617
addS 17 0
law 9619
subst 9612 9202 168 9618 9620
refl 9196
law 9622
subst 9611 9196 168 9621 9623
subst 9609 9196 9178 9610 9624
refl 9454
law 9626
subst 9608 168 9178 9625 9627
subst 9586 9587 9467 9607 9628
refl 9583
law 9630
subst 9585 9454 9467 9629 9631
* 1 9456
= 9457 9633
subst 9634 283 7416 7642 9460
subst 9466 9583 9468 9632 9635
subst 9466 9468 9464 9582 9636
subst 9465 9455 9464 9637 9460
+ 5 7247
* 9178 9639
+ 17 7272
* 7416 9641
= 9642 1
+ 7271 8954
+ 9639 9644
+ 7249 9053
+ 9641 9646
= 9647 1
+ 7247 9644
+ 5 9649
+ 7272 9646
+ 17 9651
= 9652 25
= 9651 1
+ 7271 9488
+ 7272 9053
+ 7249 9656
= 9657 8646
refl 9655
law 9659
subst 9658 9488 9462 9492 9660
+ 7272 8646
+ 7249 8618
= 9662 9663
+ 7387 8
+ 7387 1
+ 5 9666
= 9665 9667
all 9668
spec 34 7247 1026
spec 9669 7271 9670
spec 9664 8954 9671
subst 9654 9655 9463 9661 9672
refl 9650
law 9674
subst 9653 9649 9463 9673 9675
+ 9641 1
+ 17 8618
= 9677 9678
spec 6543 7247 6544
spec 9679 9644 9680
subst 9648 9650 9464 9676 9681
* 51 9639
* 17 9639
+ 9683 9684
* 51 9641
* 112 9641
+ 9686 9687
= 9688 1
+ 9639 9684
+ 9641 9687
= 9691 9677
= 9687 1
+ 69 9089
* 112 7272
+ 348 9695
= 9696 1
+ 7271 9089
+ 7249 9695
= 9699 8646
= 9695 1
* 7271 112
spec 8720 112 8721
* 348 127
= 9704 7110
refl 9099
law 9706
subst 9705 69 7271 8855 9707
= 1 9704
spec 8997 112 8998
subst 9709 9099 9089 9710 9707
subst 9701 9099 9702 9708 9711
subst 9701 9702 8954 9703 9712
refl 9698
law 9714
subst 9700 9089 8954 9713 9715
+ 1 9695
= 9696 9717
refl 9694
law 9719
subst 9718 69 7271 8855 9720
subst 9697 9698 9644 9716 9721
* 112 25
+ 348 238
= 9723 9724
spec 7475 5 7476
spec 9725 7247 9726
subst 9693 9694 9644 9722 9727
refl 9690
law 9729
subst 9692 9684 9644 9728 9730
+ 1 9687
= 9688 9732
= 9686 1
+ 7080 8757
* 51 7272
+ 6157 9736
= 9737 1
+ 5 8757
+ 17 9736
= 9740 25
spec 56 7247 1026
refl 9739
law 9743
subst 9741 8757 7247 9742 9744
+ 1 9736
= 9737 9746
refl 9735
law 9748
subst 9747 7080 5 8066 9749
subst 9738 9739 9639 9745 9750
spec 8073 7247 8079
subst 9734 9735 9639 9751 9752
refl 9685
law 9754
subst 9733 9683 9639 9753 9755
subst 9689 9690 9645 9731 9756
spec 9604 9639 9605
subst 9643 9685 9645 9757 9758
subst 9643 9645 9464 9682 9759
* 9178 9307
* 7416 9298
= 9762 8152
= 9298 1
* 7416 5
* 2581 17
= 9766 1
+ 7080 148
+ 6157 146
= 9769 1
+ 5 148
+ 17 146
= 9772 25
refl 9771
law 9774
subst 9773 148 7247 8006 9775
+ 1 146
= 9769 9777
refl 9768
law 9779
subst 9778 7080 5 8066 9780
subst 9770 9771 9639 9776 9781
spec 8173 5 8174
subst 9767 9768 9639 9782 9783
= 9298 8586
refl 9307
law 9786
subst 9785 283 7416 7642 9787
subst 9764 9765 9639 9784 9788
refl 9761
law 9790
subst 9763 9307 9639 9789 9791
* 1 9298
= 9451 9793
refl 9445
law 9795
subst 9794 168 9178 9625 9796
subst 9453 9761 9640 9792 9797
subst 9453 9640 9464 9760 9798
subst 9453 9464 9455 9638 9799
subst 9453 9455 4343 9461 9800
subst 9452 9445 4343 9801 9796
* 975 1
= 9803 9325
= 1 9448
= 9448 1
* 512 283
* 9807 4343
* 519 561
* 9809 975
* 1 975
= 9810 9811
* 519 1
= 9813 9382
spec 66 512 1026
spec 9814 283 9815
refl 9808
law 9817
subst 9812 9807 4343 9816 9818
= 1 9810
* 9809 1
* 519 571
= 9821 9822
* 690 5
* 9824 1
* 690 59
= 9825 9826
all 9827
spec 86 512 1026
spec 9828 283 9829
spec 9823 4343 9830
subst 9820 9808 9446 9831 9818
subst 9806 9808 9267 9819 9832
refl 9446
law 9834
subst 9805 9446 9267 9833 9835
refl 9268
law 9837
subst 9804 9267 9446 9836 9838
subst 9450 4343 9445 9802 9839
* 9298 1
* 4705 9841
* 9451 9813
= 9842 9843
* 6259 59
* 690 1
* 568 9846
= 9845 9847
all 9848
* 5404 59
* 3923 70
= 9850 9851
all 9852
all 9853
spec 354 168 1026
spec 9854 512 9855
spec 9849 9307 9856
spec 9844 9308 9857
subst 9444 9447 9268 9840 9858
refl 9329
law 9860
subst 9443 9329 9268 9859 9861
refl 9323
law 9863
subst 9442 9268 9329 9862 9864
subst 9328 9331 9314 9440 9865
+ 9320 1
= 9321 9867
refl 9319
law 9869
subst 9868 9266 9269 1026 9870
subst 9322 9323 9314 9866 9871
+ 9300 1
* 976 9873
+ 9320 9418
= 9874 9875
* 1056 8
+ 9289 9424
= 9877 9878
all 9879
spec 74 4344 1026
spec 9880 9309 9881
spec 9876 1 9882
subst 9317 9319 9314 9872 9883
mp 9315 9316 9884
intro 9885
mp 9306 9311 9886
intro 9887
mp 9297 1026 9888
intro 9889
gen 9890
mp 9272 9288 9891
intro 9892
dne 9893
mp 9265 1026 9894
intro 9895
gen 9896
mp 9157 9256 9897
intro 9898
dne 9899
mp 9154 1026 9900
intro 9901
gen 9902
mp 378 1026 9903
intro 9904
dne 9905
intro 9906
intro 9907
intro 9908
intro 9909
gen 9910
gen 9911
gen 9912
gen 9913
mp 401 9144 9914
intro 9915
* 7242 69
= 9917 1
* 112 83
* 112 69
* 127 9920
= 9921 1
* 112 7577
* 146 148
= 1 9924
spec 9523 70 9524
refl 350
law 9927
subst 9925 350 9923 9926 9928
= 9921 7118
= 9920 1
* 17 148
= 1 9932
= 9932 1
= 9932 70
refl 7577
law 9936
subst 9935 70 8586 8706 9937
subst 9934 9087 8950 9108 9938
subst 9933 7577 8950 9939 9937
* 17 64
= 9493 1
* 1 69
= 9502 59
refl 9943
law 9945
subst 9944 69 7271 8855 9946
* 8586 5
spec 8698 5 8699
* 70 5
= 9514 8586
refl 9950
law 9952
subst 9951 70 8586 8706 9953
= 1 9514
spec 8681 5 8711
subst 9955 9950 9941 9956 9953
subst 9942 9950 9948 9954 9957
subst 9942 9948 9943 9949 9958
subst 9942 9943 8950 9947 9959
= 9920 238
refl 83
law 9962
subst 9961 59 64 8674 9963
subst 9931 9941 8950 9960 9964
subst 9931 8950 7577 9940 9965
refl 9919
law 9967
subst 9930 83 7577 9966 9968
subst 9922 9923 350 9929 9969
spec 7980 59 7983
subst 9918 9919 350 9970 9971
gen 9972
gen 9973
gen 9974
gen 9975
mp 355 9916 9976
intro 9977
spec 337 1 1026
mp 229 9979 1026
* 168 1
* 17 8583
s 9982
= 9981 9983
imp 9984 89
all 9985
imp 9986 89
s 59
* 6 9988
= 9989 341
spec 9985 9988 1026
s 64
* 193 9992
* 1 1
* 1 9994
s 9995
= 9993 9996
subst 3723 5 193 1026 3725
s 6
* 6 5
s 10000
* 9999 10001
= 10002 1
+ 9994 9995
+ 9994 10004
+ 9994 10005
+ 1 10006
+ 1 10007
+ 1 10008
+ 51 10009
+ 51 10010
* 193 193
* 193 10012
s 10013
* 6 6
* 6 10015
s 10016
= 1 10017
= 10017 1
+ 10010 51
+ 339 340
+ 339 10021
+ 339 10022
+ 5 10023
+ 5 10024
+ 5 10025
+ 51 10026
+ 10027 51
= 10028 1
+ 10009 51
+ 51 10030
+ 10026 51
+ 51 10032
= 10033 216
= 10032 1
+ 51 10008
+ 1 10036
spec 8108 10008 8110
+ 10008 51
+ 1 10039
+ 10025 51
+ 5 10041
= 10042 8
= 10041 1
+ 51 10007
+ 1 10045
spec 8108 10007 8110
+ 10007 51
+ 1 10048
+ 10024 51
+ 5 10050
= 10051 8
= 10050 1
+ 51 10006
+ 1 10054
spec 8108 10006 8110
+ 10006 51
+ 1 10057
+ 10023 51
+ 5 10059
= 10060 8
= 10059 1
+ 51 10005
+ 9994 10063
+ 339 216
+ 339 1
+ 51 10066
= 10065 10067
+ 8583 8
+ 8583 1
+ 5 10070
= 10069 10071
all 10072
spec 34 9994 1026
spec 10073 51 10074
spec 10068 10005 10075
+ 10005 51
+ 9994 10077
+ 10022 51
+ 339 10079
= 10080 10066
= 10079 1
+ 51 10004
+ 9994 10083
spec 10068 10004 10075
+ 10004 51
+ 9994 10086
+ 10021 51
+ 339 10088
= 10089 10066
= 10088 1
+ 51 9995
+ 9994 10092
spec 10068 9995 10075
+ 9995 51
+ 9994 10095
+ 340 51
+ 339 10097
= 10098 10066
+ 340 1
+ 1 340
= 10100 10101
spec 15 9995 1026
spec 10102 51 10103
refl 10096
law 10105
subst 10099 10095 10092 10104 10106
+ 10021 1
+ 339 10100
= 10108 10109
+ 8583 5
+ 10111 1
= 10112 10069
all 10113
spec 23 9994 1026
spec 10114 9995 10115
spec 10110 51 10116
subst 10091 10096 10093 10107 10117
subst 10091 10093 10083 10094 10118
refl 10087
law 10120
subst 10090 10086 10083 10119 10121
+ 10022 1
+ 339 10108
= 10123 10124
spec 10114 10004 10115
spec 10125 51 10126
subst 10082 10087 10084 10122 10127
subst 10082 10084 10063 10085 10128
refl 10078
law 10130
subst 10081 10077 10063 10129 10131
+ 10023 1
+ 339 10123
= 10133 10134
spec 10114 10005 10115
spec 10135 51 10136
subst 10062 10078 10064 10132 10137
subst 10062 10064 10054 10076 10138
refl 10058
law 10140
subst 10061 10057 10054 10139 10141
+ 10024 1
+ 5 10133
= 10143 10144
spec 22 10006 6586
spec 10145 51 10146
subst 10053 10058 10055 10142 10147
subst 10053 10055 10045 10056 10148
refl 10049
law 10150
subst 10052 10048 10045 10149 10151
+ 10025 1
+ 5 10143
= 10153 10154
spec 22 10007 6586
spec 10155 51 10156
subst 10044 10049 10046 10152 10157
subst 10044 10046 10036 10047 10158
refl 10040
law 10160
subst 10043 10039 10036 10159 10161
+ 10026 1
+ 5 10153
= 10163 10164
spec 22 10008 6586
spec 10165 51 10166
subst 10035 10040 10037 10162 10167
subst 10035 10037 10010 10038 10168
refl 10031
law 10170
subst 10034 10030 10010 10169 10171
+ 10027 1
+ 51 10163
= 10173 10174
spec 2527 10009 2528
spec 10175 51 10176
subst 10029 10031 10011 10172 10177
s 10010
= 1 10028
+ 10010 0
s 10181
+ 10027 0
s 10183
= 10184 193
add0 10010
law 10186
refl 10182
law 10188
subst 10185 10181 10010 10187 10189
addS 10010 0
law 10191
subst 10029 10182 10179 10190 10192
refl 10020
law 10194
subst 10180 10020 10179 10193 10195
= 10017 193
= 10016 1
+ 1 9994
+ 1 10199
+ 51 10200
* 216 10201
+ 5 339
+ 5 10203
+ 51 10204
* 2523 10205
= 10206 1
+ 1 10005
+ 10201 10208
+ 5 10022
+ 10205 10210
= 10211 1
+ 10200 10208
+ 51 10213
+ 10204 10210
+ 51 10215
= 10216 216
= 10215 1
+ 10199 10208
+ 1 10219
+ 10203 10210
+ 5 10221
= 10222 8
= 10221 1
+ 9994 10208
+ 1 10225
+ 339 10210
+ 5 10227
= 10228 8
+ 339 8
+ 5 10066
= 10230 10231
spec 10073 1 10074
spec 10232 10005 10233
refl 10226
law 10235
subst 10229 10225 10007 10234 10236
+ 10203 1
= 10238 10231
spec 22 9994 6586
spec 10239 10208 10240
subst 10224 10226 10008 10237 10241
refl 10220
law 10243
subst 10223 10219 10008 10242 10244
+ 10204 1
+ 5 10238
= 10246 10247
spec 22 10199 6586
spec 10248 10208 10249
subst 10218 10220 10009 10245 10250
refl 10214
law 10252
subst 10217 10213 10009 10251 10253
+ 10205 1
+ 51 10246
= 10255 10256
spec 2527 10200 2528
spec 10257 10208 10258
subst 10212 10214 10010 10254 10259
* 51 10201
* 1 10201
+ 10261 10262
* 51 10205
* 5 10205
+ 10264 10265
= 10266 1
+ 10201 10262
+ 10205 10265
= 10269 10255
= 10265 1
* 1 10200
+ 52 10272
* 5 10204
+ 6637 10274
= 10275 1
+ 1 10272
+ 5 10274
= 10278 8
= 10274 1
* 1 10199
+ 9994 10281
* 5 10203
+ 339 10283
= 10284 10066
* 5 8
+ 339 59
= 10286 10287
spec 73 1 6691
spec 10288 9994 10289
refl 10282
law 10291
subst 10285 10281 10004 10290 10292
spec 10288 10199 10289
subst 10280 10282 10005 10293 10294
refl 10277
law 10296
subst 10279 10272 10005 10295 10297
+ 1 10274
= 10275 10299
refl 10273
law 10301
subst 10300 52 1 6699 10302
subst 10276 10277 10208 10298 10303
spec 6706 10200 6707
subst 10271 10273 10208 10304 10305
refl 10268
law 10307
subst 10270 10262 10208 10306 10308
+ 1 10265
= 10266 10310
= 10264 1
* 51 10200
+ 8754 10313
* 51 10204
+ 8754 10315
= 10316 1
+ 51 10313
+ 51 10315
= 10319 216
= 10315 1
* 51 10199
+ 55 10322
* 51 10203
+ 7080 10324
= 10325 1
+ 1 10322
+ 5 10324
= 10328 8
= 10324 1
* 51 9994
+ 55 10331
* 51 339
+ 7080 10333
= 10334 1
+ 1 10331
+ 5 10333
= 10337 8
spec 56 9994 1026
refl 10336
law 10340
subst 10338 10331 9994 10339 10341
+ 1 10333
= 10334 10343
refl 10332
law 10345
subst 10344 55 1 7177 10346
subst 10335 10336 10199 10342 10347
spec 8077 1 8078
spec 8076 9994 10349
subst 10330 10332 10199 10348 10350
refl 10327
law 10352
subst 10329 10322 10199 10351 10353
+ 1 10324
= 10325 10355
refl 10323
law 10357
subst 10356 55 1 7177 10358
subst 10326 10327 10200 10354 10359
spec 8076 10199 10349
subst 10321 10323 10200 10360 10361
refl 10318
law 10363
subst 10320 10313 10200 10362 10364
+ 1 10315
= 10316 10366
refl 10314
law 10368
subst 10367 8754 51 8769 10369
subst 10317 10318 10201 10365 10370
spec 8776 10200 8777
subst 10312 10314 10201 10371 10372
refl 10263
law 10374
subst 10311 10261 10201 10373 10375
subst 10267 10268 10209 10309 10376
spec 6800 1 6801
spec 6799 10201 10378
subst 10207 10263 10209 10377 10379
subst 10207 10209 10010 10260 10380
* 216 10012
* 2523 10015
= 10383 6797
= 10015 1
* 216 216
* 2523 2523
= 10387 1
+ 216 10199
spec 2526 10199 9222
* 1 216
+ 8774 10391
* 51 2523
* 5 2523
+ 10393 10394
= 10395 1
+ 216 10391
+ 2523 10394
= 10398 2524
= 10394 1
+ 52 9994
+ 6637 339
+ 1 339
= 10402 10403
refl 10401
law 10405
subst 10404 52 1 6699 10406
spec 6706 1 6707
subst 10400 10401 10199 10407 10408
refl 10397
law 10410
subst 10399 10391 10199 10409 10411
+ 1 10394
= 10395 10413
= 10393 1
+ 8754 7080
= 10416 1
+ 51 55
+ 51 7080
= 10419 216
refl 10418
law 10421
subst 10420 55 1 7177 10422
+ 1 7080
= 10416 10424
refl 8775
law 10426
subst 10425 8754 51 8769 10427
subst 10417 10418 216 10423 10428
spec 8776 1 8777
subst 10415 8775 216 10429 10430
refl 10392
law 10432
subst 10414 8774 216 10431 10433
subst 10396 10397 10389 10412 10434
spec 6799 216 10378
subst 10388 10392 10389 10435 10436
subst 10388 10389 10201 10390 10437
* 216 193
* 2523 6
= 10440 6797
refl 10439
law 10442
subst 10441 193 216 9245 10443
* 1 6
= 10015 10445
refl 10012
law 10447
subst 10446 193 216 9245 10448
subst 10385 10439 10386 10444 10449
subst 10385 10386 10201 10438 10450
refl 10382
law 10452
subst 10384 10012 10201 10451 10453
* 1 10015
= 10016 10455
refl 10013
law 10457
subst 10456 193 216 9245 10458
subst 10198 10382 10202 10454 10459
subst 10198 10202 10010 10381 10460
refl 10014
law 10462
subst 10197 10013 10010 10461 10463
subst 10019 10179 10020 10196 10464
subst 10019 10020 10011 10178 10465
subst 10018 10014 10011 10466 10463
+ 51 216
+ 51 10199
* 10468 10469
+ 51 2523
+ 51 10203
* 10471 10472
= 10473 1
+ 1 10208
+ 51 10475
+ 10469 10476
+ 5 10210
+ 51 10478
+ 10472 10479
= 10480 1
+ 10199 10476
+ 51 10482
+ 10203 10479
+ 51 10484
= 10485 216
= 10484 1
+ 9994 10476
+ 1 10488
+ 339 10479
+ 5 10490
= 10491 8
= 10490 1
+ 9994 10475
+ 51 10494
+ 339 10478
+ 51 10496
= 10497 216
= 10496 1
spec 10232 10208 10233
subst 10499 10226 10008 10237 10500
refl 10495
law 10502
subst 10498 10494 10008 10501 10503
spec 10068 10475 10075
subst 10493 10495 10036 10504 10505
refl 10489
law 10507
subst 10492 10488 10036 10506 10508
spec 10239 10476 10240
subst 10487 10489 10037 10509 10510
subst 10487 10037 10010 10038 10511
refl 10483
law 10513
subst 10486 10482 10010 10512 10514
+ 10472 1
+ 51 10238
= 10516 10517
spec 2527 10199 2528
spec 10518 10476 10519
subst 10481 10483 10011 10515 10520
* 51 10469
* 216 10469
+ 10522 10523
* 51 10472
* 2523 10472
+ 10525 10526
= 10527 1
+ 10469 10523
+ 10472 10526
= 10530 10516
= 10526 1
+ 1 10004
+ 10469 10533
+ 5 10021
+ 10472 10535
= 10536 1
+ 10199 10533
+ 51 10538
+ 10203 10535
+ 51 10540
= 10541 216
= 10540 1
+ 9994 10533
+ 1 10544
+ 339 10535
+ 5 10546
= 10547 8
spec 10232 10004 10233
refl 10545
law 10550
subst 10548 10544 10208 10549 10551
spec 10239 10533 10240
subst 10543 10545 10475 10552 10553
refl 10539
law 10555
subst 10542 10538 10475 10554 10556
spec 10518 10533 10519
subst 10537 10539 10476 10557 10558
* 1 10469
+ 10522 10560
* 5 10472
+ 10525 10562
= 10563 1
+ 10469 10560
+ 10472 10562
= 10566 10516
= 10562 1
+ 52 10281
+ 6637 10283
= 10570 1
+ 1 10281
+ 5 10283
= 10573 8
refl 10572
law 10575
subst 10574 10281 10004 10290 10576
+ 1 10283
= 10570 10578
refl 10569
law 10580
subst 10579 52 1 6699 10581
subst 10571 10572 10533 10577 10582
spec 6706 10199 6707
subst 10568 10569 10533 10583 10584
refl 10565
law 10586
subst 10567 10560 10533 10585 10587
+ 1 10562
= 10563 10589
= 10525 1
+ 8754 10322
+ 8754 10324
= 10593 1
+ 51 10322
+ 51 10324
= 10596 216
refl 10595
law 10598
subst 10597 10322 10199 10351 10599
= 10593 10355
refl 10592
law 10602
subst 10601 8754 51 8769 10603
subst 10594 10595 10469 10600 10604
spec 8776 10199 8777
subst 10591 10592 10469 10605 10606
refl 10561
law 10608
subst 10590 10522 10469 10607 10609
subst 10564 10565 10534 10588 10610
spec 6799 10469 10378
subst 10532 10561 10534 10611 10612
subst 10532 10534 10476 10559 10613
refl 10529
law 10615
subst 10531 10523 10476 10614 10616
+ 1 10526
= 10527 10618
refl 10524
law 10620
subst 10619 10522 10469 10607 10621
subst 10528 10529 10477 10617 10622
* 10471 1
+ 55 6797
= 10624 10625
spec 6800 216 6801
spec 10626 10469 10627
subst 10474 10524 10477 10623 10628
subst 10474 10477 10011 10521 10629
* 193 1
s 10631
* 10468 10632
* 10471 10001
= 10634 10624
= 10001 1
+ 10199 51
+ 10203 51
= 10638 1
+ 51 9994
+ 1 10640
spec 8108 9994 8110
+ 9994 51
+ 1 10643
+ 339 51
+ 5 10645
= 10646 8
= 10066 10403
spec 15 9994 1026
spec 10648 51 10649
refl 10644
law 10651
subst 10647 10643 10640 10650 10652
spec 10239 51 10240
subst 10639 10644 10641 10653 10654
subst 10639 10641 10469 10642 10655
s 10199
= 1 10638
+ 10199 0
s 10659
+ 10203 0
s 10661
= 10662 193
add0 10199
law 10664
refl 10660
law 10666
subst 10663 10659 10199 10665 10667
addS 10199 0
law 10669
subst 10639 10660 10657 10668 10670
refl 10637
law 10672
subst 10658 10637 10657 10671 10673
= 10001 193
= 10000 1
* 216 1
* 2523 5
= 10678 1
+ 55 9994
+ 7080 339
= 10681 10403
refl 10680
law 10683
subst 10682 55 1 7177 10684
spec 6799 1 10378
subst 10679 10680 10199 10685 10686
= 10000 64
refl 10631
law 10689
subst 10688 193 216 9245 10690
subst 10676 10677 10199 10687 10691
refl 10632
law 10693
subst 10675 10631 10199 10692 10694
subst 10636 10657 10637 10674 10695
subst 10636 10637 10469 10656 10696
refl 10633
law 10698
subst 10635 10632 10469 10697 10699
* 1 10001
= 10002 10701
s 193
= 9999 1
+ 216 51
+ 2523 51
= 10706 1
+ 51 9226
+ 51 9194
= 10709 216
refl 10708
law 10711
subst 10710 9226 216 9228 10712
spec 2526 51 9222
subst 10707 10708 10468 10713 10714
s 216
= 1 10706
+ 216 0
s 10718
+ 2523 0
s 10720
= 10721 193
add0 216
law 10723
refl 10719
law 10725
subst 10722 10718 216 10724 10726
addS 216 0
law 10728
subst 10707 10719 10716 10727 10729
refl 10705
law 10731
subst 10717 10705 10716 10730 10732
= 9999 193
refl 10703
law 10735
subst 10734 193 216 9245 10736
subst 10704 10716 10705 10733 10737
subst 10704 10705 10468 10715 10738
* 10703 10632
refl 10740
law 10741
subst 10702 10703 10468 10739 10742
subst 10003 10633 10470 10700 10743
subst 10003 10470 10011 10630 10744
subst 10003 10011 10014 10467 10745
subst 9997 193 5 9998 10746
mp 9990 9991 10747
intro 10748
mp 9987 1026 10749
intro 10750
gen 10751
mp 196 9980 10752
intro 10753
dne 10754
intro 10755
gen 10756
mp 347 9978 10757
intro 10758
spec 198 1 1026
= 0 1
imp 10761 89
imp 229 10762
spec 189 0 1026
spec 10763 1 10764
mp 229 10765 1026
mp 10761 10766 3733
intro 10767
mp 192 10760 10768
intro 10769
gen 10770
mp 338 10759 10771
intro 10772
imp 316 89
all 10774
= 5214 17
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 616 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
* 193 5
spec 300 10786 1026
spec 10785 17 10787
imp 624 89
all 10789
imp 10790 89
spec 10789 1 1026
imp 5221 624
* 381 1
+ 10794 5
= 10795 512
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
imp 4124 10800
imp 10801 89
imp 10802 4542
all 10803
= 309 519
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 307 10809
imp 10810 89
= 519 318
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 307 10816
imp 10817 89
imp 10811 10818
all 10819
all 10820
spec 329 112 1026
spec 10821 17 10822
spec 10804 5 10823
spec 10793 1 10824
mp 316 10825 1026
mp 325 10792 10826
intro 10827
mp 10791 1026 10828
intro 10829
gen 10830
mp 10775 10788 10831
intro 10832
dne 10833
gen 10834
gen 10835
gen 10836
mp 336 10773 10837
intro 10838
mp 315 1026 5344
intro 10840
dne 10841
mp 307 1026 10842
mp 313 1026 1026
intro 10844
intro 10845
mp 315 1026 10846
intro 10847
dne 10848
spec 464 1 1026
= 364 1
= 1 5357
subst 10852 309 127 1026 5368
subst 10851 309 318 5369 10853
mp 319 10850 10854
intro 10855
mp 466 1026 10856
intro 10857
gen 10858
mp 312 10849 10859
intro 10860
dne 10861
mp 322 10843 10862
intro 10863
intro 10864
gen 10865
gen 10866
gen 10867
gen 10868
mp 330 10839 10869
intro 10870
= 289 168
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 287 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 299 10881
all 10882
+ 9981 5
= 10884 0
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 1292 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
ind 299
+ 58 0
= 10896 0
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 220 10901
imp 10902 89
spec 10892 0 1026
mp 220 1026 9159
* 193 0
+ 10906 0
= 10907 0
spec 10898 0 1026
* 6 0
+ 10910 0
= 10911 1
mul0 193
law 10913
add0 10906
law 10915
subst 10912 10906 0 10914 10916
mp 10908 10909 10917
intro 10918
mp 10900 10905 10919
intro 10920
mp 10903 10904 10921
intro 10922
mp 10894 10895 10923
+ 571 5
= 10925 283
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
imp 8252 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
mp 293 1026 1026
intro 10936
intro 10937
mp 295 1026 10938
intro 10939
dne 10940
+ 5408 5
= 10942 561
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 8339 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
= 6 283
imp 10953 89
s 168
+ 10955 1
= 10956 561
imp 10957 89
all 10958
imp 10959 89
+ 571 168
= 10961 283
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 10960 10966
imp 10967 89
spec 10950 6 1026
imp 9193 89
s 283
+ 10971 1
= 10972 5
imp 10973 89
all 10974
imp 10975 89
imp 10970 10976
imp 1377 10977
spec 210 6 1026
spec 10978 283 10979
mp 4514 10980 1026
mp 10954 10981 1026
mp 10960 1026 10982
+ 288 6
= 10984 168
spec 10963 1 1026
+ 568 168
= 10987 1
s 289
s 5391
= 10990 193
refl 10989
law 10992
subst 10991 289 17 1026 10993
addS 288 5
law 10995
subst 10988 10989 168 10994 10996
mp 10985 10986 10997
intro 10998
mp 10965 10983 10999
intro 11000
mp 10968 10969 11001
intro 11002
mp 10952 1026 11003
intro 11004
+ 571 0
= 11006 283
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 6146 11011
imp 11012 89
spec 10950 0 1026
spec 220 112 1026
mp 6146 1026 11015
* 283 193
+ 11017 0
= 11018 168
spec 11008 193 1026
+ 5838 0
= 11021 1
+ 288 283
= 5678 1
+ 64 1
+ 64 168
= 11025 11026
= 1 561
= 1 168
refl 6
law 11030
subst 11029 6 283 1026 11031
refl 283
law 11033
subst 11028 283 6 11032 11034
+ 58 6
refl 11036
law 11037
subst 11027 6 283 11035 11038
subst 11024 10984 168 10997 11039
mulS 283 1
law 11041
add0 11017
law 11043
subst 11022 11017 11023 11042 11044
subst 11022 11023 168 11040 11045
mp 11019 11020 11046
intro 11047
mp 11010 11016 11048
intro 11049
mp 11013 11014 11050
intro 11051
mp 10952 1026 11052
intro 11053
mp 10954 11005 11054
intro 11055
dne 11056
mp 10952 1026 11057
intro 11058
gen 11059
mp 292 10941 11060
intro 11061
dne 11062
intro 11063
mp 295 1026 5567
intro 11065
dne 11066
mp 287 11064 11067
mp 10935 1026 11068
intro 11069
gen 11070
mp 298 1026 11071
intro 11072
dne 11073
intro 11074
gen 11075
mp 10883 10924 11076
gen 11077
mp 301 10871 11078
intro 11079
= 8 283
imp 11081 89
all 11082
imp 11083 89
imp 11084 268
imp 229 11085
all 11086
imp 11087 272
imp 11088 89
imp 11089 89
imp 229 11090
imp 11091 89
imp 11092 89
all 11093
imp 11094 89
imp 280 11095
all 11096
= 8 0
imp 11098 89
all 11099
imp 11100 89
imp 11101 268
imp 229 11102
all 11103
imp 11104 200
imp 11105 89
imp 11106 89
imp 229 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
ind 280
= 59 168
imp 11114 89
all 11115
imp 11116 89
imp 11101 11117
imp 229 11118
all 11119
imp 102 89
imp 11120 11121
imp 11122 89
imp 11123 89
imp 220 11124
imp 11125 89
spec 11110 193 1026
= 216 0
imp 11128 89
all 11129
imp 11130 89
spec 181 0 1026
imp 108 229
imp 225 11133
all 11134
spec 125 51 1026
spec 11135 1 11136
spec 11134 0 11137
mp 229 11138 1026
mp 11101 11139 1026
mp 11131 11132 11140
intro 11141
dne 11142
intro 11143
intro 11144
gen 11145
mp 11120 1026 11146
mp 102 11147 5196
intro 11148
mp 11123 10905 11149
intro 11150
mp 11126 11127 11151
intro 11152
mp 11112 11113 11153
= 8 561
imp 11155 89
all 11156
imp 11157 89
imp 11158 268
imp 229 11159
all 11160
imp 635 89
imp 11161 11162
imp 11163 89
imp 11164 89
imp 229 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
* 5 168
= 216 11171
imp 11172 89
all 11173
imp 11174 89
* 17 283
= 59 11176
imp 11177 89
all 11178
imp 11179 89
imp 11084 11180
imp 229 11181
all 11182
= 113 11171
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
imp 11183 11188
imp 11189 89
imp 11190 89
imp 11175 11191
imp 11192 89
spec 11168 10445 1026
= 216 168
imp 11195 89
all 11196
imp 11197 89
spec 236 1 1026
spec 235 6 11199
mp 229 11200 1026
spec 220 5 1026
mp 11198 11201 11202
mp 11175 1026 11203
imp 11029 89
= 70 112
imp 11206 89
all 11207
imp 11208 89
= 70 148
imp 11210 89
all 11211
imp 11212 89
imp 11209 11213
spec 249 1 1026
spec 248 5 11215
spec 11214 168 11216
imp 363 416
imp 229 11218
spec 11219 1 1026
mp 229 11220 1026
spec 251 17 8461
spec 209 168 5944
mp 11084 11223 1026
mp 11205 11224 1026
mp 287 11222 11225
mp 264 11221 11226
mp 268 11217 11227
mp 11180 1026 11228
intro 11229
= 64 11171
spec 11178 5 1026
= 8586 11176
subst 3730 1 168 1026 3732
* 1 283
= 288 11235
spec 66 168 1026
spec 11236 5 11237
subst 11233 168 1 11234 11238
mp 11231 11232 11239
intro 11240
mp 11180 1026 11241
intro 11242
mp 11205 11230 11243
intro 11244
dne 11245
intro 11246
intro 11247
gen 11248
mp 11183 1026 11249
= 8 11171
imp 11251 89
all 11252
imp 11253 89
spec 4267 1 4268
spec 2881 10445 11255
mp 121 11256 1026
spec 259 1 1026
spec 258 6 11258
mp 11198 11259 11202
mp 11254 11257 11260
mp 11187 11250 11261
intro 11262
mp 11190 11204 11263
intro 11264
mp 11193 11194 11265
intro 11266
intro 11267
mp 121 1026 1026
intro 11269
intro 11270
mp 273 1026 11271
intro 11272
dne 11273
mp 121 11268 11274
intro 11275
mp 271 1026 1026
intro 11277
intro 11278
mp 273 1026 11279
intro 11280
dne 11281
mp 271 11276 11282
intro 11283
mp 274 1026 1026
intro 11285
intro 11286
mp 276 1026 11287
intro 11288
dne 11289
mp 274 11284 11290
intro 11291
mp 276 1026 4471
intro 11293
dne 11294
mp 229 11292 11295
intro 11296
mp 277 11297 1026
mp 11170 1026 11298
intro 11299
gen 11300
mp 279 1026 11301
intro 11302
dne 11303
intro 11304
gen 11305
mp 11097 11154 11306
gen 11307
mp 282 11080 11308
intro 11309
+ 6640 1
= 11311 69
imp 11312 89
all 11313
imp 11314 89
= 25 6640
imp 11316 89
all 11317
imp 11318 89
= 113 7461
imp 11320 89
all 11321
imp 11322 89
+ 7461 1
= 11324 5
imp 11325 89
all 11326
imp 11327 89
imp 11328 121
imp 11323 11329
spec 2882 6637 2883
spec 11330 59 11331
= 5 6637
spec 5951 6637 5952
= 1 6640
refl 6637
law 11336
subst 11335 6637 5 6663 11337
mp 11333 11334 11338
mp 11319 11332 11339
= 11324 148
imp 11341 89
all 11342
imp 11343 89
imp 229 11344
imp 8274 11345
= 147 7472
imp 11347 89
all 11348
imp 11349 89
imp 108 11350
imp 1034 11351
all 11352
= 1035 112
imp 11354 89
all 11355
imp 11356 89
* 364 17
+ 11358 1
= 11359 148
imp 11360 89
all 11361
imp 11362 89
imp 108 11363
imp 11357 11364
all 11365
all 11366
spec 157 5 1026
spec 11367 5 11368
spec 11353 51 11369
spec 11346 1 11370
mp 4506 11371 4508
mp 229 11372 1026
mp 11315 11340 11373
intro 11374
gen 11375
gen 11376
mp 260 11310 11377
intro 11378
+ 9196 1
= 11380 9194
imp 11381 89
all 11382
imp 11383 89
= 7339 18
imp 11385 89
all 11386
imp 11387 89
imp 11388 2879
all 11389
spec 166 5 1026
spec 11390 1 11391
spec 164 51 11392
= 169 9194
imp 11394 89
all 11395
imp 11396 89
= 11380 168
imp 11398 89
all 11399
imp 11400 89
+ 7624 1
= 11402 283
imp 11403 89
all 11404
imp 11405 89
= 11402 5
imp 11407 89
all 11408
imp 11409 89
imp 1377 11410
imp 11406 11411
+ 2621 1
= 11413 17
imp 11414 89
all 11415
imp 11416 89
= 11413 5
imp 11418 89
all 11419
imp 11420 89
imp 108 11421
imp 11417 11422
all 11423
spec 125 9194 1026
spec 11424 6 11425
spec 11412 9226 11426
= 9194 6
imp 9198 11410
spec 110 9194 1026
spec 11429 6 11430
subst 11029 6 2523 9215 11031
subst 9198 2523 6 11432 9195
mp 11428 11431 11433
mp 11401 11427 11434
= 7 9194
imp 11436 89
all 11437
imp 11438 89
= 665 168
imp 11440 89
all 11441
imp 11442 89
imp 186 1377
imp 11443 11444
spec 2847 193 2848
spec 11445 9226 11446
mp 173 11447 1026
= 193 9226
imp 9225 186
spec 110 193 1026
spec 11450 9226 11451
subst 9229 9226 216 9228 9243
subst 9225 216 9226 11453 9245
mp 11449 11452 11454
mp 11439 11448 11455
mp 11397 11435 11456
mp 11384 11393 11457
intro 11458
gen 11459
gen 11460
mp 253 11379 11461
intro 11462
= 7118 348
imp 11464 89
all 11465
imp 11466 89
* 112 64
= 11468 69
spec 11465 64 1026
* 127 7271
= 11471 1
* 238 5
* 7472 17
= 11474 8586
refl 11473
law 11476
subst 11475 238 17 1026 11477
= 1 11474
spec 7981 1 7982
spec 7507 5 11480
subst 11479 11473 11468 11481 11477
subst 11472 11473 69 11478 11482
mp 11469 11470 11483
intro 11484
mp 11467 1026 11485
intro 11486
gen 11487
mp 241 1026 11488
intro 11489
dne 11490
intro 11491
gen 11492
gen 11493
gen 11494
mp 250 11463 11495
intro 11496
+ 8754 1
= 11498 69
imp 11499 89
all 11500
imp 11501 89
= 216 8754
imp 11503 89
all 11504
imp 11505 89
= 11498 5
imp 11507 89
all 11508
imp 11509 89
imp 11510 229
imp 11506 11511
spec 11135 8754 11136
spec 11512 59 11513
= 51 8754
= 51 1
imp 11516 229
spec 110 51 1026
spec 11517 8754 11518
= 1 8754
refl 8754
law 11521
subst 11520 8754 51 8769 11522
mp 11515 11519 11523
mp 11506 11514 11524
= 11498 148
imp 11526 89
all 11527
imp 11528 89
imp 229 11529
imp 493 11530
= 6158 7472
imp 11532 89
all 11533
imp 11534 89
imp 108 11535
imp 359 11536
all 11537
spec 6173 5 6174
spec 11538 51 11539
spec 11531 1 11540
mp 225 11541 1026
mp 229 11542 1026
mp 11502 11525 11543
intro 11544
intro 11545
gen 11546
gen 11547
mp 237 11497 11548
intro 11549
imp 97 220
spec 175 0 1026
spec 11551 1 11552
mp 97 11553 1385
gen 11554
mp 221 11550 11555
intro 11556
spec 2847 1 2848
spec 1379 5 11558
spec 4945 1 4946
mp 108 11560 1026
mp 187 11561 1026
mp 186 11559 11562
mp 204 11563 1026
mp 4558 4559 11564
intro 11565
dne 11566
intro 11567
intro 11568
gen 11569
gen 11570
mp 215 11557 11571
intro 11572
mp 192 10760 1026
= 562 112
imp 11575 89
all 11576
imp 11577 89
spec 11576 1 1026
+ 561 5
= 11580 1
= 1 133
refl 135
law 11583
subst 11582 135 17 1026 11584
subst 2676 17 135 11585 2678
= 11580 128
+ 51 2682
+ 112 193
+ 127 6
= 1 11590
= 11590 1
+ 112 216
+ 127 2523
= 11594 1
+ 51 113
+ 51 4061
= 11597 216
spec 7010 1 7011
refl 11596
law 11600
subst 11598 113 2682 11599 11601
+ 127 216
+ 51 128
= 11603 11604
spec 7022 51 7023
spec 11605 1 11606
subst 11595 11596 11588 11602 11607
= 11590 128
refl 11589
law 11610
subst 11609 193 216 9245 11611
subst 11592 11593 11588 11608 11612
subst 11591 11589 11588 11613 11611
+ 7416 1
+ 2581 5
= 11616 1
+ 2581 1
= 11618 11604
spec 2527 112 2528
spec 11619 1 11620
subst 11617 11596 11588 11602 11621
= 11580 13
refl 665
law 11624
subst 11623 283 7416 7642 11625
subst 11581 11615 11588 11622 11626
subst 11581 11588 11589 11614 11627
subst 11587 193 5 9998 11628
subst 11581 135 17 11586 11629
mp 1370 11579 11630
intro 11631
mp 11578 1026 11632
intro 11633
gen 11634
mp 196 11574 11635
intro 11636
dne 11637
mp 1373 1026 11638
intro 11639
= 112 1
= 112 113
= 1 7628
refl 9201
law 11644
subst 11643 9201 17 9615 11645
subst 11642 0 1 3733 11646
subst 11641 25 5 1026 11647
mp 37 1026 11648
intro 11649
dne 11650
mp 1373 1026 11651
intro 11652
mp 192 11640 11653
intro 11654
dne 11655
mp 1373 1026 11656
intro 11657
gen 11658
mp 107 1026 11659
intro 11660
dne 11661
intro 11662
intro 11663
gen 11664
gen 11665
mp 211 11573 11666
intro 11667
imp 186 89
= 8 168
imp 11670 89
all 11671
imp 11672 89
imp 11669 11673
all 11674
imp 206 11675
all 11676
imp 97 89
imp 11678 11101
all 11679
ind 206
mp 97 1026 1385
intro 11682
dne 11683
intro 11684
gen 11685
mp 11680 11681 11686
= 25 283
imp 11688 89
all 11689
imp 11690 89
spec 174 17 2769
imp 11162 363
spec 11693 1 1026
= 562 6
imp 11695 89
all 11696
imp 11697 89
imp 635 11698
spec 175 17 1026
spec 11699 1 11700
mp 121 11701 1026
subst 2844 193 5 9998 11702
mp 1373 1026 11703
intro 11704
mp 272 11694 11705
mp 264 11692 11706
subst 11158 193 5 9998 11707
mp 11691 1026 11708
intro 11709
gen 11710
mp 196 11574 11711
intro 11712
dne 11713
mp 11673 1026 11714
intro 11715
spec 97 6 1026
subst 11084 0 1 3733 11717
mp 11673 1026 11718
intro 11719
mp 192 11716 11720
intro 11721
dne 11722
intro 11723
gen 11724
intro 11725
gen 11726
mp 11677 11687 11727
mp 207 11668 11728
intro 11729
= 193 0
imp 11731 89
= 6 193
imp 11733 89
all 11734
imp 11735 89
imp 11732 11736
imp 198 11737
all 11738
= 0 0
imp 11740 89
= 0 193
imp 11742 89
all 11743
imp 11744 89
imp 11741 11745
ind 198
refl 0
law 11748
mp 11740 1026 11749
intro 11750
dne 11751
intro 11752
mp 11746 11747 11753
= 193 193
spec 11734 1 1026
refl 193
law 11757
mp 11755 11756 11758
intro 11759
intro 11760
intro 11761
gen 11762
mp 11739 11754 11763
mp 199 11730 11764
intro 11765
mp 186 11559 1026
spec 110 1 1026
spec 109 5 11768
subst 3723 5 1 1026 3725
mp 3730 11769 11770
mp 204 11767 11771
mp 4558 4559 11772
intro 11773
intro 11774
gen 11775
gen 11776
mp 190 11766 11777
intro 11778
nz 1
law 11780
+ 5 193
= 11782 9199
+ 1 6
= 11784 9231
= 6 0
imp 11785 11786
+ 1 168
= 11788 13
= 168 5
imp 11789 11790
all 11791
spec 46 193 1026
spec 11792 0 11793
spec 11787 5 11794
+ 17 6
= 11796 1
= 1 9201
refl 9199
law 11799
subst 11798 9199 5 9205 11800
subst 9177 5 9199 11801 1026
+ 17 2523
= 11803 1
+ 17 216
= 11805 9187
spec 6863 51 6864
spec 11806 1 11807
subst 11804 2525 9174 9185 11808
= 11796 25
refl 11782
law 11811
subst 11810 193 216 9245 11812
subst 11797 8107 9174 11809 11813
subst 11797 9174 7 9220 11814
subst 11797 7 9199 11802 11815
mp 11783 11795 11816
mp 11731 11781 11817
mp 89 1026 11818
intro 11819
gen 11820
mp 179 1026 11821
intro 11822
dne 11823
intro 11824
gen 11825
mp 182 11779 11826
intro 11827
spec 11441 1 1026
+ 283 5
= 11830 193
= 1 135
refl 25
law 11833
subst 11832 25 5 1026 11834
subst 3723 5 25 11835 3725
= 11830 1
+ 51 42
s 25
s 135
= 1 11840
= 11840 1
+ 42 51
+ 5 112
+ 11844 51
= 11845 1
+ 1 9178
spec 8108 17 8110
+ 1 9196
+ 5 7624
= 11850 8
refl 11849
law 11852
subst 11851 9196 9178 9610 11853
+ 11844 1
= 11855 6861
spec 22 17 6586
spec 11856 51 11857
subst 11846 11849 11847 11854 11858
subst 11846 11847 11838 11848 11859
s 42
= 1 11845
+ 42 0
s 11863
+ 11844 0
s 11865
= 11866 193
add0 42
law 11868
refl 11864
law 11870
subst 11867 11863 42 11869 11871
addS 42 0
law 11873
subst 11846 11864 11861 11872 11874
refl 11843
law 11876
subst 11862 11843 11861 11875 11877
= 11840 193
spec 4274 1 4275
refl 11839
law 11881
subst 11879 25 42 11880 11882
subst 11842 11861 11843 11878 11883
subst 11842 11843 11838 11860 11884
subst 11841 11839 11838 11885 11882
+ 7416 5
= 11887 1
+ 51 135
= 11889 216
refl 9187
law 11891
subst 11890 25 42 11880 11892
= 11615 11596
spec 2527 17 2528
spec 11894 1 11895
subst 11888 9187 11838 11893 11896
= 11830 13
refl 169
law 11899
subst 11898 168 9178 9625 11900
subst 11837 9186 11838 11897 11901
subst 11837 11838 11839 11886 11902
subst 11831 25 5 11836 11903
mp 170 11829 11904
intro 11905
mp 11443 1026 11906
intro 11907
gen 11908
mp 107 1026 11909
intro 11910
dne 11911
intro 11912
gen 11913
gen 11914
mp 176 11828 11915
intro 11916
spec 130 1 1026
+ 113 5
= 11919 18
= 7339 113
= 4061 112
imp 11921 11922
= 3893 8
= 3892 5
imp 11924 11925
all 11926
spec 40 113 1026
spec 11927 17 11928
spec 11923 5 11929
+ 4061 17
= 11931 1
+ 1 11844
+ 133 5
= 1 11934
= 11934 1
+ 17 127
+ 11937 5
= 11938 1
+ 5 2682
spec 32 112 6879
+ 17 4061
= 11942 25
refl 6861
law 11944
subst 11943 113 2682 11599 11945
+ 11937 1
+ 17 128
= 11947 11948
spec 6543 112 6544
spec 11949 1 11950
subst 11939 6861 11940 11946 11951
subst 11939 11940 11933 11941 11952
= 11934 13
spec 7010 5 7011
refl 159
law 11956
subst 11954 135 11844 11955 11957
subst 11936 11855 11933 11953 11958
subst 11935 159 11933 11959 11957
+ 2682 5
+ 5 127
+ 11962 17
= 11963 1
+ 1 135
+ 5 133
= 11966 8
refl 11965
law 11968
subst 11967 135 11844 11955 11969
+ 11962 1
= 11971 7031
spec 22 112 6586
spec 11972 5 11973
subst 11964 11965 11933 11970 11974
= 11931 42
refl 11919
law 11977
subst 11976 113 2682 11599 11978
subst 11932 11961 11933 11975 11979
subst 11932 11933 159 11960 11980
subst 11932 159 18 1026 11981
mp 11920 11930 11982
mp 114 11918 11983
intro 11984
mp 132 1026 11985
intro 11986
gen 11987
mp 162 1026 11988
intro 11989
dne 11990
intro 11991
gen 11992
gen 11993
gen 11994
mp 167 11917 11995
intro 11996
* 364 112
+ 11998 1
= 11999 146
imp 12000 89
all 12001
imp 12002 89
* 512 127
+ 12004 1
= 12005 11998
imp 12006 89
all 12007
imp 12008 89
+ 7247 7118
+ 11998 12010
= 12011 146
spec 12007 12010 1026
+ 7272 64
+ 12004 12014
= 12015 7765
= 1 6426
refl 475
law 12018
subst 12017 475 127 1026 12019
subst 5359 127 475 12020 5361
* 6426 5
+ 7272 12022
+ 12004 12023
* 6426 1
= 12024 12025
= 1 4061
refl 113
law 12028
subst 12027 113 17 1026 12029
subst 2676 17 113 12030 2678
= 12024 1
+ 7247 7387
+ 6467 12033
+ 64 12034
* 475 113
* 6426 4061
= 1 12037
= 12037 1
+ 5 364
* 12040 2682
+ 17 512
* 12042 11962
= 12043 1
+ 64 7247
+ 6467 7387
+ 12045 12046
+ 7271 7272
* 127 512
+ 6486 12049
+ 12048 12050
= 12051 1
+ 7247 12046
+ 64 12053
+ 7272 12050
+ 7271 12055
= 12056 7290
+ 7272 6513
+ 6486 8618
= 12058 12059
spec 9669 6467 9670
spec 12060 7387 12061
refl 12054
law 12063
subst 12057 12053 12034 12062 12064
+ 12048 1
+ 7271 8618
= 12066 12067
spec 7407 7247 7408
spec 12068 12046 12069
subst 12052 12054 12035 12065 12070
* 5 2682
* 364 2682
+ 12072 12073
* 17 11962
* 512 11962
+ 12075 12076
= 12077 1
+ 12045 12073
+ 12048 12076
= 12080 12066
= 12076 1
+ 6794 11998
+ 7091 12004
= 12084 1
+ 6467 11998
+ 6486 12004
= 12087 6513
spec 7098 112 7099
refl 12086
law 12090
subst 12088 11998 7387 12089 12091
+ 1 12004
= 12084 12093
refl 12083
law 12095
subst 12094 6794 6467 7100 12096
subst 12085 12086 12046 12092 12097
* 512 8
+ 7091 7097
= 12099 12100
* 519 8
* 519 5
+ 12103 9813
= 12102 12104
all 12105
spec 74 364 1026
spec 12106 1 12107
spec 12101 112 12108
subst 12082 12083 12046 12098 12109
refl 12079
law 12111
subst 12081 12073 12046 12110 12112
+ 1 12076
= 12077 12114
= 12075 1
+ 59 7247
+ 69 7272
= 12118 9489
refl 12117
law 12120
subst 12119 59 64 8674 12121
spec 6654 1 6655
spec 72 112 12123
subst 12116 12117 12045 12122 12124
refl 12074
law 12126
subst 12115 12072 12045 12125 12127
subst 12078 12079 12047 12113 12128
* 12042 1
+ 70 7097
= 12130 12131
* 135 1
+ 238 59
= 12133 12134
all 12135
spec 80 5 1026
spec 12136 364 12137
spec 12132 2682 12138
subst 12044 12074 12047 12129 12139
subst 12044 12047 12035 12071 12140
* 12040 113
* 12042 4061
= 12143 12130
refl 12142
law 12145
subst 12144 113 2682 11599 12146
* 1 4061
= 12037 12148
spec 2499 5 2500
refl 12036
law 12151
subst 12149 475 12040 12150 12152
subst 12039 12142 12041 12147 12153
subst 12039 12041 12035 12141 12154
subst 12038 12036 12035 12155 12152
+ 6467 7247
+ 64 12157
+ 7387 12158
+ 6486 7272
+ 7271 12160
+ 12049 12161
= 12162 1
+ 7387 12157
+ 64 12164
+ 12049 12160
+ 7271 12166
= 12167 7290
= 12166 1
+ 7387 7247
+ 6467 12170
+ 12049 7272
+ 6486 12172
= 12173 6513
+ 12049 1
+ 1 12049
= 12175 12176
spec 15 7387 1026
spec 12177 7247 12178
refl 12171
law 12180
subst 12174 12170 12033 12179 12181
+ 12049 6513
+ 6486 12175
= 12183 12184
* 364 519
+ 12186 8
+ 12186 1
+ 5 12188
= 12187 12189
all 12190
spec 34 7387 1026
spec 12191 6467 12192
spec 12185 7247 12193
subst 12169 12171 12034 12182 12194
refl 12165
law 12196
subst 12168 12164 12034 12195 12197
+ 12049 7290
+ 7271 12175
= 12199 12200
spec 12191 64 12192
spec 12201 12157 12202
subst 12163 12165 12035 12198 12203
* 475 1
+ 7247 12205
+ 7387 12206
+ 12049 12023
= 12208 12175
= 12023 1
+ 64 6467
+ 7247 12211
+ 7271 6486
+ 7272 12213
= 12214 1
+ 7247 6467
+ 64 12216
+ 7272 6486
+ 7271 12218
= 12219 7290
spec 9490 6467 9491
refl 12217
law 12222
subst 12220 12216 12157 12221 12223
+ 7272 7290
= 12225 12067
spec 9669 64 9670
spec 12226 6467 12227
subst 12215 12217 12158 12224 12228
= 12023 8618
= 12022 1
* 12040 1
* 12042 5
= 12233 1
+ 59 6794
+ 69 7091
= 12236 1
+ 64 6794
+ 7271 7091
= 12239 7290
refl 12238
law 12241
subst 12240 6794 6467 7100 12242
= 12236 7104
refl 12235
law 12245
subst 12244 59 64 8674 12246
subst 12237 12238 12211 12243 12247
spec 12132 1 12138
subst 12234 12235 12211 12248 12249
= 12022 64
refl 12205
law 12252
subst 12251 475 12040 12150 12253
subst 12231 12232 12211 12250 12254
refl 12206
law 12256
subst 12230 12205 12211 12255 12257
subst 12210 12212 12158 12229 12258
refl 12207
law 12260
subst 12209 12206 12158 12259 12261
+ 1 12023
= 12024 12263
+ 11998 12206
refl 12265
law 12266
subst 12264 11998 7387 12089 12267
subst 12032 12207 12159 12262 12268
subst 12032 12159 12035 12204 12269
subst 12032 12035 12036 12156 12270
subst 12026 113 17 12031 12271
subst 12016 475 127 12021 12272
mp 12012 12013 12273
intro 12274
mp 12009 1026 12275
intro 12276
gen 12277
mp 116 1026 12278
intro 12279
dne 12280
mp 12003 1026 12281
intro 12282
gen 12283
mp 131 1026 12284
intro 12285
dne 12286
intro 12287
intro 12288
gen 12289
gen 12290
gen 12291
gen 12292
mp 158 11997 12293
intro 12294
+ 364 112
+ 12296 1
= 12297 133
imp 12298 89
all 12299
imp 12300 89
+ 512 127
+ 12302 1
= 12303 12296
imp 12304 89
all 12305
imp 12306 89
+ 12296 8
= 12308 133
spec 12305 8 1026
+ 12302 18
= 12311 2682
+ 6426 1
= 12311 12313
= 12311 1
+ 112 364
+ 5 12316
+ 1 12317
+ 475 113
+ 6426 4061
= 1 12320
= 12320 1
+ 12040 2682
+ 12042 11962
= 12324 1
+ 1 12316
+ 5 12326
spec 32 12316 6879
+ 364 2682
+ 5 12329
+ 512 11962
+ 17 12331
= 12332 25
= 12331 1
+ 1 12296
+ 5 12302
= 12336 8
spec 2499 112 2500
refl 12335
law 12339
subst 12337 12296 12316 12338 12340
spec 2604 1 2605
spec 2488 112 12342
subst 12334 12335 12326 12341 12343
refl 12330
law 12345
subst 12333 12329 12326 12344 12346
+ 12042 1
+ 17 1096
= 12348 12349
spec 6543 364 6544
spec 12350 2682 12351
subst 12325 12330 12327 12347 12352
subst 12325 12327 12318 12328 12353
+ 12040 113
+ 12042 4061
= 12356 12348
refl 12355
law 12358
subst 12357 113 2682 11599 12359
+ 1 4061
= 12320 12361
refl 12319
law 12363
subst 12362 475 12040 12150 12364
subst 12322 12355 12323 12360 12365
subst 12322 12323 12318 12354 12366
subst 12321 12319 12318 12367 12364
+ 12316 13
+ 127 512
+ 12370 6595
= 12371 1
+ 1 12040
+ 112 12373
+ 5 12042
+ 127 12375
= 12376 1
+ 112 12040
+ 1 12378
+ 127 12042
+ 5 12380
= 12381 8
+ 127 25
= 12383 11948
spec 7022 5 7023
spec 12384 364 12385
refl 12379
law 12387
subst 12382 12378 12317 12386 12388
spec 7032 12040 7033
subst 12377 12379 12318 12389 12390
+ 364 13
+ 112 12392
+ 512 6595
+ 127 12394
= 12395 128
= 12394 1
+ 1 475
+ 5 6426
= 12399 8
refl 12398
law 12401
subst 12400 475 12040 12150 12402
spec 2488 5 12342
subst 12397 12398 12373 12403 12404
refl 12393
law 12406
subst 12396 12392 12373 12405 12407
+ 12370 1
+ 127 1096
= 12409 12410
+ 475 1
= 12412 7019
all 12413
spec 23 112 1026
spec 12414 364 12415
spec 12411 13 12416
subst 12372 12393 12374 12408 12417
subst 12372 12374 12318 12391 12418
+ 12316 8
+ 12370 18
= 12421 12409
refl 12420
law 12423
subst 12422 8 13 6821 12424
+ 1 18
= 12311 12426
refl 12308
law 12428
subst 12427 12296 12316 12338 12429
subst 12315 12420 12369 12425 12430
subst 12315 12369 12318 12419 12431
subst 12315 12318 12319 12368 12432
subst 12314 113 17 12031 12433
subst 12312 475 127 12021 12434
mp 12309 12310 12435
intro 12436
mp 12307 1026 12437
intro 12438
gen 12439
mp 116 1026 12440
intro 12441
dne 12442
mp 12301 1026 12443
intro 12444
gen 12445
mp 131 1026 12446
intro 12447
dne 12448
intro 12449
intro 12450
gen 12451
gen 12452
gen 12453
gen 12454
mp 145 12295 12455
intro 12456
= 7030 17
spec 11355 8 1026
+ 364 18
= 12460 1
= 12460 13
= 1 3892
subst 12463 4061 112 1026 4068
subst 2684 112 4061 12464 2686
+ 1 11962
+ 3892 5
= 1 12467
= 12467 1
+ 4271 5
= 12470 1
+ 5 5393
spec 32 127 6879
+ 17 475
= 12474 25
spec 2623 1 2624
refl 7031
law 12477
subst 12475 128 5393 12476 12478
+ 4271 1
+ 17 1035
= 12480 12481
spec 6543 127 6544
spec 12482 1 12483
subst 12471 7031 12472 12479 12484
subst 12471 12472 12466 12473 12485
= 12467 13
spec 2623 5 2624
refl 7339
law 12489
subst 12487 4061 11962 12488 12490
subst 12469 11971 12466 12486 12491
subst 12468 7339 12466 12492 12490
+ 127 13
+ 364 6595
= 12495 1
+ 5 3892
= 12497 8
refl 12361
law 12499
subst 12498 4061 11962 12488 12500
spec 2489 1 2490
spec 7021 5 12502
subst 12496 12361 12466 12501 12503
= 12460 1035
refl 7030
law 12506
subst 12505 8 13 6821 12507
subst 12461 12494 12466 12504 12508
subst 12461 12466 7339 12493 12509
subst 12462 4061 112 12465 12510
subst 12461 113 17 12031 12511
mp 12458 12459 12512
intro 12513
mp 11357 1026 12514
intro 12515
gen 12516
mp 116 1026 12517
intro 12518
dne 12519
mp 2879 1026 12520
intro 12521
gen 12522
mp 116 1026 12523
intro 12524
dne 12525
intro 12526
intro 12527
gen 12528
gen 12529
gen 12530
mp 126 12457 12531
intro 12532
= 9199 1
spec 106 0 1026
= 9201 1
subst 12536 5 1 1026 9205
mp 12534 12535 12537
intro 12538
intro 12539
gen 12540
gen 12541
mp 111 12533 12542
intro 12543
= 9226 193
spec 100 51 1026
= 1 6
subst 12547 193 216 9245 11758
subst 9230 216 193 12548 9228
mp 12545 12546 12549
intro 12550
gen 12551
mp 103 12544 12552
intro 12553
spec 95 1 1026
spec 3 1 1026
mp 3 12555 12556
intro 12557
gen 12558
mp 98 12554 12559
intro 12560
= 9231 1
spec 90 0 1026
mp 12562 12563 9235
intro 12564
gen 12565
mp 93 12561 12566
intro 12567
* 69 193
* 5 193
* 17 12570
= 12569 12571
imp 84 12572
all 12573
* 59 0
* 1 0
* 5 12576
= 12575 12577
ind 84
* 69 0
= 12580 1
* 5 0
* 17 0
= 12583 70
= 1 12582
mul0 1
law 12586
refl 12576
law 12588
subst 12585 12576 0 12587 12589
refl 12582
law 12591
subst 12584 0 12576 12590 12592
= 1 12583
mul0 5
law 12595
subst 12594 12582 0 12596 12592
subst 10761 12582 12577 12593 12597
mul0 59
law 12599
subst 12581 0 12577 12598 12600
mp 12578 12579 12601
* 348 6
= 12603 1
+ 82 69
* 348 5
+ 12606 348
= 12607 1
+ 83 69
+ 9920 348
= 12610 1
+ 59 5
* 17 12612
+ 69 17
* 112 12614
= 12615 238
* 17 6
= 1 12617
mulS 5 1
law 12619
refl 12570
law 12621
subst 12618 12570 12612 12620 12622
refl 12613
law 12624
subst 12616 12612 12570 12623 12625
= 1 12615
+ 69 1
* 112 12628
+ 9920 238
= 12629 12630
spec 7475 59 7476
spec 12631 5 12632
subst 12627 12613 12609 12633 12625
subst 12611 12613 12571 12626 12634
= 12607 8979
refl 12605
law 12637
subst 12636 82 83 1026 12638
subst 12608 12609 12571 12635 12639
mulS 69 1
law 12641
subst 12604 12605 12571 12640 12642
intro 12643
gen 12644
mp 12574 12602 12645
gen 12646
gen 12647
mp 87 12568 12648
intro 12649
* 894 5
= 12651 1
* 1 18
* 5 894
= 12654 1
+ 8586 64
+ 7247 7271
= 12657 1
+ 70 64
+ 148 7271
+ 148 1
= 12660 12661
spec 66 1 1026
spec 65 5 12663
refl 12659
law 12665
subst 12662 64 59 12664 12666
+ 1 7271
= 12657 12668
spec 65 17 12663
refl 12656
law 12671
subst 12669 8586 70 12670 12672
subst 12658 12659 77 12667 12673
* 5 113
+ 7247 59
= 12675 12676
spec 73 17 6691
spec 12677 5 12678
subst 12655 12656 77 12674 12679
* 894 1
* 1 894
= 12681 12682
spec 66 18 1026
spec 12683 1 12684
subst 12652 12653 77 12680 12685
gen 12686
gen 12687
gen 12688
mp 81 12650 12689
intro 12690
* 17 11782
* 17 193
+ 69 12693
= 12692 12694
imp 72 12695
all 12696
* 5 9231
+ 59 12582
= 12698 12699
ind 72
* 17 9199
= 12702 1
= 69 1
+ 59 0
+ 69 0
= 12706 12628
refl 12705
law 12708
subst 12707 0 12582 12597 12709
= 1 12706
add0 59
law 12712
subst 12711 12705 59 12713 12709
subst 12704 12705 12699 12710 12714
= 12702 70
refl 12698
law 12717
subst 12716 9231 1 9235 12718
subst 12703 59 12699 12715 12719
mp 12700 12701 12720
* 112 11796
= 12722 1
* 17 9
s 18
* 112 12725
= 12726 1
+ 68 17
* 112 18
+ 12729 112
= 12730 1
+ 71 17
+ 348 148
+ 12733 112
= 12734 1
+ 70 17
+ 69 12736
+ 148 112
+ 348 12738
+ 348 1
= 12739 12740
* 112 6
= 1 12742
mulS 17 1
law 12744
refl 12693
law 12746
subst 12743 12693 12736 12745 12747
refl 12737
law 12749
subst 12741 12736 12693 12748 12750
+ 12733 1
+ 348 12661
= 12752 12753
+ 7242 5
+ 12755 1
+ 7242 8
= 12756 12757
all 12758
spec 23 69 1026
spec 12759 70 12760
spec 12754 17 12761
subst 12735 12737 12694 12751 12762
= 12730 2682
refl 12728
law 12765
subst 12764 68 71 1026 12766
subst 12731 12732 12694 12763 12767
mulS 17 8
law 12769
subst 12727 12728 12694 12768 12770
= 12722 238
addS 5 1
law 12773
refl 12692
law 12775
subst 12772 11782 9 12774 12776
subst 12723 12724 12694 12771 12777
intro 12778
gen 12779
mp 12697 12721 12780
gen 12781
gen 12782
mp 75 12691 12783
intro 12784
= 12570 10786
imp 65 12786
all 12787
= 12576 48
ind 65
= 12582 1
* 0 5
= 1 12792
spec 49 1 1026
refl 48
law 12795
subst 12793 48 0 12794 12796
subst 12791 0 48 12797 12587
mp 12789 12790 12798
= 12617 1
= 12614 1
+ 64 5
* 6 17
= 1 12803
spec 62 1 1026
spec 61 5 12805
refl 10786
law 12807
subst 12804 10786 12802 12806 12808
= 12614 42
refl 12612
law 12811
subst 12810 59 64 1026 12812
subst 12801 12802 10786 12809 12813
subst 12800 12612 10786 12814 12620
intro 12815
gen 12816
mp 12788 12799 12817
gen 12818
mp 67 12785 12819
intro 12820
* 6 193
+ 12570 193
= 12822 12823
imp 61 12824
all 12825
+ 12576 0
= 10906 12827
ind 61
= 10910 1
+ 12582 0
= 1 12831
add0 12576
law 12833
refl 12827
law 12835
subst 12832 12827 12576 12834 12836
subst 10761 12576 12827 12837 12590
subst 12830 0 12827 12838 10914
mp 12828 12829 12839
* 168 6
= 12841 1
+ 9454 168
= 12843 1
+ 60 6
+ 69 5
+ 12846 168
= 12847 1
+ 60 5
s 12849
+ 12846 17
s 12851
= 12852 1
+ 12612 1
s 12854
+ 12614 5
s 12856
= 12857 1
+ 12612 193
+ 12614 6
= 12860 11784
refl 12859
law 12862
subst 12861 12612 12570 12623 12863
= 1 12860
addS 12612 1
law 12866
subst 12865 12859 12855 12867 12863
subst 12858 12859 12823 12864 12868
= 12852 193
+ 12846 1
+ 12628 5
= 12871 12872
+ 445 1
+ 12740 5
= 12874 12875
all 12876
spec 29 59 1026
spec 12877 1 12878
spec 12873 5 12879
refl 12850
law 12881
subst 12870 12849 12854 12880 12882
subst 12853 12855 12823 12869 12883
addS 60 5
law 12885
subst 12848 12850 12823 12884 12886
= 12843 11788
subst 12888 58 60 1026 11038
subst 12844 12845 12823 12887 12889
mulS 6 1
law 12891
subst 12842 11036 12823 12890 12892
intro 12893
gen 12894
mp 12826 12840 12895
gen 12896
mp 63 12821 12897
intro 12898
* 51 193
= 12900 193
imp 56 12901
all 12902
* 51 0
= 12904 0
ind 56
mul0 51
law 12907
mp 12905 12906 12908
* 51 6
= 12910 1
+ 55 51
+ 7080 51
= 12913 1
+ 55 0
s 12915
+ 7080 0
s 12917
= 12918 1
s 55
s 7080
= 12921 193
refl 12920
law 12923
subst 12922 55 1 1026 12924
= 12918 193
add0 55
law 12927
refl 12916
law 12929
subst 12926 12915 55 12928 12930
subst 12919 12920 193 12925 12931
addS 55 0
law 12933
subst 12914 12916 193 12932 12934
mulS 51 1
law 12936
subst 12911 12912 193 12935 12937
intro 12938
gen 12939
mp 12903 12909 12940
mp 57 12899 12941
intro 12942
= 6637 1
+ 12576 1
+ 12582 5
= 12946 1
= 12946 13
refl 12945
law 12949
subst 12948 12576 0 12587 12950
subst 12947 2 1 12556 12951
mulS 1 0
law 12953
subst 12944 12945 1 12952 12954
gen 12955
mp 54 12943 12956
intro 12957
* 0 193
= 12959 0
imp 49 12960
all 12961
* 0 0
= 12963 0
ind 49
mul0 0
law 12966
mp 12964 12965 12967
* 0 6
= 12969 1
+ 48 0
+ 12792 0
= 12972 1
add0 48
law 12974
subst 12973 48 0 1026 12975
mulS 0 1
law 12977
subst 12970 12971 0 12976 12978
intro 12979
gen 12980
mp 12962 12968 12981
mp 50 12958 12982
intro 12983
= 113 25
imp 12985 5390
= 128 8
= 127 5
imp 12987 12988
all 12989
spec 40 17 1026
spec 12990 5 12991
spec 12986 1 12992
= 135 1
= 11844 1
spec 14 5 9227
subst 12995 13 8 12996 1026
subst 12994 42 8 12997 11880
mp 36 12993 12998
intro 12999
gen 13000
gen 13001
gen 13002
mp 47 12984 13003
intro 13004
+ 17 193
= 13006 11782
imp 13007 37
imp 38 13008
all 13009
= 9199 9231
imp 13011 104
ind 38
subst 12536 9231 1 9235 1026
subst 3715 9199 1 13014 11801
intro 13015
mp 13012 13013 13016
= 11839 9
inj 25 8
law 13019
+ 112 6
= 13021 1
subst 13022 11782 9 12774 1026
= 1 13021
addS 17 1
law 13025
refl 13006
law 13027
subst 13024 13006 11839 13026 13028
subst 11842 13006 9 13023 13029
mp 13018 13020 13030
mp 36 1026 13031
intro 13032
intro 13033
gen 13034
mp 13010 13017 13035
gen 13036
gen 13037
mp 41 13005 13038
intro 13039
+ 112 18
= 13041 1
+ 894 5
= 13043 1
+ 6595 1
+ 17 112
+ 13046 1
= 13047 7317
spec 6543 17 6544
spec 13048 1 13049
= 13043 13
spec 4274 5 4275
refl 19
law 13053
subst 13051 18 6595 13052 13054
subst 13044 13045 31 13050 13055
= 1 13043
+ 894 1
= 13058 7316
spec 7341 5 7342
spec 13059 1 13060
subst 13057 19 20 13061 13054
subst 13042 19 31 13056 13062
gen 13063
gen 13064
gen 13065
mp 35 13040 13066
intro 13067
+ 17 13
+ 135 17
= 1 13070
spec 7341 1 7342
spec 6542 5 13072
refl 26
law 13074
subst 13071 26 13069 13073 13075
= 13041 113
refl 20
law 13078
subst 13077 8 13 6821 13079
subst 13042 13069 26 13076 13080
subst 13044 20 26 13081 13061
gen 13082
gen 13083
gen 13084
mp 30 13068 13085
intro 13086
+ 18 193
+ 17 11782
= 13088 13089
imp 21 13090
all 13091
+ 8 0
+ 5 9231
= 13093 13094
ind 21
+ 18 0
= 13097 1
= 18 25
= 1 9199
refl 9231
law 13101
subst 13100 9231 1 9235 13102
refl 8
law 13104
subst 13099 1 9231 13103 13105
add0 8
law 13107
subst 13098 8 13094 13106 13108
mp 13095 13096 13109
+ 894 6
= 13111 1
s 19
s 13043
= 13114 1
s 20
s 13041
= 13117 1
+ 17 9
+ 112 12725
= 13120 113
= 1 11796
subst 13122 11782 9 12774 11812
refl 13119
law 13124
subst 13121 9 11782 13123 13125
= 1 13120
addS 17 8
law 13128
subst 13127 13119 13116 13129 13125
subst 13118 13119 13089 13126 13130
= 13114 193
refl 13113
law 13133
subst 13132 19 20 1026 13134
subst 13115 13116 13089 13131 13135
addS 18 1
law 13137
subst 13112 13113 13089 13136 13138
intro 13139
gen 13140
mp 13092 13110 13141
gen 13142
gen 13143
mp 24 13087 13144
intro 13145
= 11782 9169
imp 14 13147
all 13148
= 9231 2
ind 14
+ 0 5
= 1 13152
refl 2
law 13154
subst 13153 2 1 12556 13155
subst 12534 1 2 13156 9235
mp 13150 13151 13157
= 12725 1
s 13
= 1 9172
spec 11 1 1026
spec 10 5 13162
subst 13161 9169 13160 13163 9247
= 12725 193
refl 9
law 13166
subst 13165 8 13 1026 13167
subst 13159 13160 9169 13164 13168
subst 11797 9 9169 13169 12774
intro 13170
gen 13171
mp 13149 13158 13172
gen 13173
mp 16 13146 13174
intro 13175
+ 6 193
s 11782
= 13177 13178
imp 10 13179
all 13180
+ 193 0
= 13182 9232
ind 10
+ 6 0
= 13185 1
subst 11733 1 9231 13103 11758
add0 193
law 13188
subst 13186 193 9232 13187 13189
mp 13183 13184 13190
+ 168 6
= 13192 1
s 7
s 9175
= 13195 1
s 9
s 12725
= 13198 193
refl 13197
law 13200
subst 13199 9 11782 13123 13201
= 13195 193
refl 13194
law 13204
subst 13203 7 9 1026 13205
subst 13196 13197 13178 13202 13206
addS 6 1
law 13208
subst 13193 13194 13178 13207 13209
intro 13210
gen 13211
mp 13181 13191 13212
gen 13213
mp 12 13176 13214
intro 13215
+ 0 193
= 13217 193
imp 3 13218
all 13219
+ 0 0
= 13221 0
ind 3
add0 0
law 13224
mp 13222 13223 13225
+ 0 6
= 13227 1
s 2
s 13152
= 13230 193
refl 13229
law 13232
subst 13231 2 1 1026 13233
addS 0 1
law 13235
subst 13228 13229 193 13234 13236
intro 13237
gen 13238
mp 13220 13226 13239
mp 4 13216 13240"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n10 + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n10) * n5))) + n13)) → False)) → False) → False)) → False) → (((((n11 = 0) → ((((n12 = (Nat.succ 0)) → ((n13 = 0) → False)) → False) → False)) → False) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((∀ n22 : Nat, ((((Nat.succ n14) + n22) = n10) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n15) + n22) = n10) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n16) + n22) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ n14) * n1))) + n16)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ n15) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ n15) * n1))) + n17)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n22 : Nat, ((n2 = ((n22 * (Nat.succ ((Nat.succ n14) * n3))) + n18)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n15) * n3))) → False)) → False) → (((∀ n22 : Nat, ((n2 = ((n22 * (Nat.succ ((Nat.succ n15) * n3))) + n19)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n14) * n5))) → False)) → False) → (((∀ n22 : Nat, ((n4 = ((n22 * (Nat.succ ((Nat.succ n14) * n5))) + n20)) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n15) * n5))) → False)) → False) → (((∀ n22 : Nat, ((n4 = ((n22 * (Nat.succ ((Nat.succ n15) * n5))) + n21)) → False)) → False) → False)) → False) → ((((n11 = (Nat.succ (n16 + n17))) → ((((n12 = (n18 + n19)) → ((((n13 = (Nat.succ n20)) → False) → (n13 = (Nat.succ n21))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n9)) → False)) → False) → False)) → False) → (((n8 = (Nat.succ n7)) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n8) → False)) → False) → (((∀ n10 : Nat, (((n9 + n10) = n7) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n10 + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n10) * n5))) + n13)))) → ((((n11 = 0) ∧ ((n12 = (Nat.succ 0)) ∧ (n13 = 0))) → False) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n14) + n22) = n10)) ∧ ((∃ n22 : Nat, (((Nat.succ n15) + n22) = n10)) ∧ (((∃ n22 : Nat, (((Nat.succ n16) + n22) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ n14) * n1))) + n16)))) ∧ (((∃ n22 : Nat, (((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ n15) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ n15) * n1))) + n17)))) ∧ (((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n22 : Nat, (n2 = ((n22 * (Nat.succ ((Nat.succ n14) * n3))) + n18)))) ∧ (((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n15) * n3)))) ∧ (∃ n22 : Nat, (n2 = ((n22 * (Nat.succ ((Nat.succ n15) * n3))) + n19)))) ∧ (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n14) * n5)))) ∧ (∃ n22 : Nat, (n4 = ((n22 * (Nat.succ ((Nat.succ n14) * n5))) + n20)))) ∧ (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n15) * n5)))) ∧ (∃ n22 : Nat, (n4 = ((n22 * (Nat.succ ((Nat.succ n15) * n5))) + n21)))) ∧ ((n11 = (Nat.succ (n16 + n17))) ∧ ((n12 = (n18 + n19)) ∧ (((n13 = (Nat.succ n20)) → False) → (n13 = (Nat.succ n21)))))))))))))))))))))))))))))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n9)))) → ((n8 = (Nat.succ n7)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n8)) ∧ (∃ n10 : Nat, ((n9 + n10) = n7))))))))))))))))))) :=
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
