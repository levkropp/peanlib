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
+ 83 2
* 83 33
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 40 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
v n5
* 83 100
s 101
= 84 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 82
= 26 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
* 5 33
s 116
= 25 117
imp 118 10
all 119
imp 120 10
* 2 117
+ 122 14
= 40 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 121 128
imp 129 10
* 5 100
s 131
= 32 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 6
= 26 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
= 3 33
imp 146 10
all 147
imp 148 10
v n10
* 1 150
s 151
= 25 152
imp 153 10
all 154
imp 155 10
v n11
* 2 152
+ 158 14
= 157 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 156 164
imp 165 10
* 1 40
s 167
= 32 168
imp 169 10
all 170
imp 171 10
v n9
* 2 168
+ 174 6
= 173 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 172 180
imp 181 10
= 33 82
= 14 82
imp 183 184
= 84 40
imp 186 10
all 187
imp 188 10
= 32 173
imp 190 10
all 191
imp 192 10
* 40 0
+ 194 2
= 195 6
imp 196 10
imp 193 197
imp 198 10
imp 199 10
all 200
imp 201 10
imp 189 202
imp 203 10
imp 185 204
imp 205 10
= 6 2
imp 183 207
= 25 40
imp 209 10
all 210
imp 211 10
* 40 2
+ 213 14
= 214 6
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
imp 189 221
imp 222 10
imp 208 223
imp 224 10
* 40 4
+ 14 226
s 227
+ 228 2
s 100
s 230
v n12
* 231 232
s 233
= 229 234
imp 235 10
all 236
imp 237 10
v n13
* 2 234
+ 240 227
= 239 241
imp 242 10
all 243
imp 244 10
imp 245 10
imp 238 246
imp 247 10
* 231 150
s 249
= 32 250
imp 251 10
all 252
imp 253 10
* 2 250
+ 255 6
= 157 256
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
imp 263 10
imp 248 264
imp 265 10
imp 266 10
imp 225 267
imp 268 10
imp 269 10
imp 206 270
imp 271 10
imp 272 10
all 273
imp 274 10
imp 275 10
all 276
imp 277 10
imp 182 278
imp 166 279
imp 149 280
all 281
all 282
all 283
imp 284 207
imp 145 285
imp 130 286
imp 115 287
imp 99 288
all 289
all 290
all 291
all 292
all 293
all 294
all 295
all 296
* 83 0
s 298
= 84 299
imp 300 10
all 301
imp 302 10
* 2 299
+ 304 82
= 4 305
imp 306 10
all 307
imp 308 10
imp 309 10
imp 303 310
imp 311 10
= 25 4
imp 313 10
all 314
imp 315 10
* 24 100
s 317
= 32 318
imp 319 10
all 320
imp 321 10
* 2 318
+ 323 6
= 26 324
imp 325 10
all 326
imp 327 10
imp 328 10
imp 322 329
imp 330 10
* 83 6
+ 83 332
s 333
+ 334 2
s 24
* 336 100
s 337
= 335 338
imp 339 10
all 340
imp 341 10
* 2 338
+ 343 333
= 26 344
imp 345 10
all 346
imp 347 10
imp 348 10
imp 342 349
imp 350 10
imp 331 351
imp 316 352
all 353
all 354
= 2 6
imp 355 356
imp 64 357
imp 312 358
all 359
all 360
all 361
all 362
* 82 82
+ 2 364
= 365 2
all 366
* 83 26
s 368
= 84 369
imp 370 10
all 371
imp 372 10
* 2 369
+ 374 82
= 33 375
imp 376 10
all 377
imp 378 10
imp 379 10
imp 373 380
imp 381 10
* 83 4
s 383
= 84 384
imp 385 10
all 386
imp 387 10
* 2 384
+ 389 82
= 100 390
imp 391 10
all 392
imp 393 10
imp 394 10
imp 388 395
imp 396 10
* 1 26
s 398
= 25 399
imp 400 10
all 401
imp 402 10
* 2 399
+ 404 14
= 33 405
imp 406 10
all 407
imp 408 10
imp 409 10
imp 403 410
imp 411 10
* 1 4
s 413
= 32 414
imp 415 10
all 416
imp 417 10
* 2 414
+ 419 6
= 100 420
imp 421 10
all 422
imp 423 10
imp 424 10
imp 418 425
imp 426 10
= 3 26
imp 428 10
all 429
imp 430 10
* 1 173
s 432
= 25 433
imp 434 10
all 435
imp 436 10
* 2 433
+ 438 14
= 150 439
imp 440 10
all 441
imp 442 10
imp 443 10
imp 437 444
imp 445 10
* 1 33
s 447
= 32 448
imp 449 10
all 450
imp 451 10
* 2 448
+ 453 6
= 40 454
imp 455 10
all 456
imp 457 10
imp 458 10
imp 452 459
imp 460 10
+ 6 0
s 462
+ 463 2
s 5
* 465 150
s 466
= 464 467
imp 468 10
all 469
imp 470 10
* 2 467
+ 472 462
= 157 473
imp 474 10
all 475
imp 476 10
imp 477 10
imp 471 478
imp 479 10
s 83
* 481 6
+ 482 14
s 483
+ 484 2
* 465 40
s 486
= 485 487
imp 488 10
all 489
imp 490 10
* 2 487
+ 492 483
= 173 493
imp 494 10
all 495
imp 496 10
imp 497 10
imp 491 498
imp 499 10
imp 500 10
imp 480 501
imp 502 10
imp 503 10
all 504
imp 505 10
imp 461 506
imp 446 507
imp 431 508
all 509
all 510
all 511
= 2 482
imp 512 513
imp 427 514
imp 412 515
imp 397 516
imp 382 517
all 518
all 519
all 520
all 521
all 522
all 523
all 524
= 84 14
imp 526 10
all 527
imp 528 10
= 32 399
imp 530 10
all 531
imp 532 10
+ 404 6
= 33 534
imp 535 10
all 536
imp 537 10
imp 538 10
imp 533 539
imp 540 10
* 100 14
+ 6 542
s 543
+ 544 2
s 1
* 546 173
s 547
= 545 548
imp 549 10
all 550
imp 551 10
* 2 548
+ 553 543
= 150 554
imp 555 10
all 556
imp 557 10
imp 558 10
imp 552 559
imp 560 10
imp 461 561
imp 446 562
imp 431 563
all 564
all 565
all 566
= 25 100
imp 568 10
all 569
imp 570 10
* 24 26
s 572
= 32 573
imp 574 10
all 575
imp 576 10
* 2 573
+ 578 6
= 33 579
imp 580 10
all 581
imp 582 10
imp 583 10
imp 577 584
imp 585 10
+ 6 2
= 587 0
imp 588 10
all 589
imp 590 10
imp 586 591
imp 571 592
all 593
all 594
imp 567 595
imp 541 596
imp 382 597
imp 529 598
all 599
all 600
all 601
all 602
all 603
all 604
all 605
imp 606 10
imp 525 607
imp 608 10
imp 609 10
imp 367 610
imp 611 10
imp 612 10
imp 363 613
imp 614 10
imp 615 10
imp 297 616
imp 617 10
imp 618 10
imp 81 619
imp 620 10"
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
= 665 364
imp 717 89
all 718
imp 719 89
* 127 112
+ 721 17
= 722 364
imp 723 89
imp 720 724
imp 725 89
= 7 364
imp 727 89
all 728
imp 729 89
* 127 5
+ 731 1
= 732 364
imp 733 89
imp 730 734
imp 735 89
= 112 5
= 17 1
imp 738 89
imp 737 739
imp 740 89
imp 736 741
imp 726 742
all 743
all 744
all 745
all 746
all 747
all 748
= 17 0
= 5 0
imp 750 751
= 7 127
imp 753 89
all 754
imp 755 89
+ 348 1
= 757 127
imp 758 89
imp 756 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 493 764
imp 765 89
imp 752 766
imp 767 89
= 1 112
imp 750 769
+ 238 5
= 771 127
imp 772 89
all 773
imp 774 89
imp 775 89
imp 423 776
imp 777 89
imp 493 778
imp 779 89
imp 770 780
imp 781 89
+ 69 1
= 783 112
imp 784 89
imp 423 785
imp 786 89
imp 782 787
imp 768 788
imp 493 789
all 790
all 791
all 792
all 793
imp 782 784
imp 768 795
all 796
all 797
all 798
all 799
* 51 519
s 801
= 216 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 0
= 690 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
* 51 364
s 816
= 216 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 0
= 512 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
* 561 519
s 831
= 169 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 17
= 690 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
* 561 364
s 846
= 7 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 5
= 512 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 665 519
imp 861 89
all 862
imp 863 89
v n10
* 283 865
s 866
= 169 867
imp 868 89
all 869
imp 870 89
v n11
* 1 867
+ 873 17
= 872 874
imp 875 89
all 876
imp 877 89
imp 878 89
imp 871 879
imp 880 89
* 283 690
s 882
= 7 883
imp 884 89
all 885
imp 886 89
v n9
* 1 883
+ 889 5
= 888 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 887 895
imp 896 89
= 519 0
imp 898 750
= 216 690
imp 900 89
all 901
imp 902 89
= 7 888
imp 904 89
all 905
imp 906 89
* 690 112
+ 908 1
= 909 5
imp 910 89
imp 907 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 903 916
imp 917 89
imp 899 918
imp 919 89
imp 898 104
= 169 690
imp 922 89
all 923
imp 924 89
* 690 1
+ 926 17
= 927 5
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 903 934
imp 935 89
imp 921 936
imp 937 89
* 690 127
+ 17 939
s 940
+ 941 1
s 563
v n12
* 943 944
s 945
= 942 946
imp 947 89
all 948
imp 949 89
v n13
* 1 946
+ 952 940
= 951 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 950 958
imp 959 89
* 943 865
s 961
= 7 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 5
= 872 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 960 976
imp 977 89
imp 978 89
imp 938 979
imp 980 89
imp 981 89
imp 920 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 897 990
imp 881 991
imp 864 992
all 993
all 994
all 995
imp 996 104
imp 860 997
imp 845 998
imp 830 999
imp 815 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
* 51 112
s 1010
= 216 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 0
= 127 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
= 169 127
imp 1025 89
all 1026
imp 1027 89
= 7 381
imp 1029 89
all 1030
imp 1031 89
* 1 381
+ 1033 5
= 512 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 51 5
+ 51 1042
s 1043
+ 1044 1
s 168
* 1046 364
s 1047
= 1045 1048
imp 1049 89
all 1050
imp 1051 89
* 1 1048
+ 1053 1043
= 512 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1052 1059
imp 1060 89
imp 1041 1061
imp 1028 1062
all 1063
all 1064
= 1 5
imp 1065 1066
imp 325 1067
imp 1024 1068
all 1069
all 1070
all 1071
all 1072
* 0 0
+ 1 1074
= 1075 1
all 1076
* 51 512
s 1078
= 216 1079
imp 1080 89
all 1081
imp 1082 89
* 1 1079
+ 1084 0
= 519 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1083 1090
imp 1091 89
* 51 127
s 1093
= 216 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 0
= 364 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
* 283 512
s 1108
= 169 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 17
= 519 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
= 665 512
imp 1123 89
all 1124
imp 1125 89
* 283 888
s 1127
= 169 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 17
= 865 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
* 283 519
s 1142
= 7 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 5
= 690 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
+ 5 112
s 1157
+ 1158 1
s 561
* 1160 865
s 1161
= 1159 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 1157
= 872 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
s 51
* 1176 5
+ 1177 17
s 1178
+ 1179 1
* 1160 690
s 1181
= 1180 1182
imp 1183 89
all 1184
imp 1185 89
* 1 1182
+ 1187 1178
= 888 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1186 1193
imp 1194 89
imp 1195 89
imp 1175 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1156 1201
imp 1141 1202
imp 1126 1203
all 1204
all 1205
all 1206
= 1 1177
imp 1207 1208
imp 624 1209
imp 1122 1210
imp 1107 1211
imp 1092 1212
all 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
= 7 1109
imp 1221 89
all 1222
imp 1223 89
+ 1114 5
= 519 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1224 1230
imp 1231 89
* 364 17
+ 5 1233
s 1234
+ 1235 1
s 283
* 1237 888
s 1238
= 1236 1239
imp 1240 89
all 1241
imp 1242 89
* 1 1239
+ 1244 1234
= 865 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
imp 1156 1252
imp 1141 1253
imp 1126 1254
all 1255
all 1256
all 1257
imp 528 264
imp 511 1259
all 1260
all 1261
imp 1258 1262
imp 1232 1263
imp 1092 1264
imp 225 1265
all 1266
all 1267
all 1268
all 1269
all 1270
all 1271
all 1272
imp 1273 89
imp 1220 1274
imp 1275 89
imp 1276 89
imp 1077 1277
imp 1278 89
imp 1279 89
imp 1073 1280
imp 1281 89
imp 1282 89
imp 1009 1283
imp 1284 89
hyp
mp 716 1286 1286
mp 1009 1286 1286
mp 1073 1286 1286
mp 1077 1286 1286
mp 1220 1286 1286
mp 1273 1291 1286
intro 1292
mp 1276 1290 1293
intro 1294
mp 1279 1289 1295
intro 1296
mp 1282 1288 1297
intro 1298
mp 1285 1287 1299
intro 1300
intro 1301
* 168 690
s 1303
= 7 1304
imp 1305 89
all 1306
imp 1307 89
* 1 1304
+ 1309 5
= 888 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1308 1315
imp 1316 89
imp 1317 264
imp 1028 1318
all 1319
all 1320
imp 1317 1321
all 1322
imp 363 1323
all 1324
= 7 832
imp 1326 89
all 1327
imp 1328 89
+ 837 5
= 690 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 699 264
imp 683 1338
all 1339
all 1340
imp 1337 1341
= 113 112
imp 1343 89
all 1344
imp 1345 89
spec 1324 17 1286
spec 92 17 1286
mp 1346 1347 1348
spec 1342 1 1349
mp 1232 1350 1286
intro 1351
* 1046 690
s 1353
= 7 1354
imp 1355 89
all 1356
imp 1357 89
* 1 1354
+ 1359 5
= 888 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1358 1365
imp 1366 89
= 169 561
imp 1368 89
all 1369
imp 1370 89
imp 1371 1318
all 1372
all 1373
imp 1367 1374
all 1375
imp 756 1376
imp 1324 1377
all 1378
= 2 112
imp 1380 89
all 1381
imp 1382 89
= 7 802
imp 1384 89
all 1385
imp 1386 89
+ 807 5
= 690 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1387 1393
imp 1394 89
= 169 0
imp 1396 89
all 1397
imp 1398 89
imp 1399 1338
all 1400
all 1401
imp 1395 1402
all 1403
imp 1383 1404
ind 1324
= 169 17
imp 1407 89
all 1408
imp 1409 89
spec 181 5 1286
= 2 17
imp 1412 89
all 1413
imp 1414 89
= 665 0
imp 1416 89
all 1417
imp 1418 89
= 665 5
imp 1420 89
all 1421
imp 1422 89
imp 97 1423
imp 1419 1424
= 562 17
imp 1426 89
all 1427
imp 1428 89
= 562 5
imp 1430 89
all 1431
imp 1432 89
imp 108 1433
imp 1429 1434
all 1435
spec 125 6 1286
spec 1436 0 1437
spec 1425 5 1438
mp 1399 1439 1286
spec 97 5 1286
mp 1415 1440 1441
mp 1410 1411 1442
intro 1443
dne 1444
intro 1445
intro 1446
gen 1447
gen 1448
intro 1449
gen 1450
intro 1451
mp 1405 1406 1452
* 563 872
s 1454
= 7 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 5
= 944 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
imp 1468 89
all 1469
* 168 944
s 1471
= 7 1472
imp 1473 89
all 1474
imp 1475 89
* 1 1472
+ 1477 5
= 951 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1476 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
v n14
= 1489 318
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 307 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
all 1499
spec 335 865 1286
spec 1500 888 1501
spec 1488 112 1502
= 25 127
imp 1504 89
all 1505
imp 1506 89
s 512
* 1508 865
s 1509
= 7 1510
imp 1511 89
all 1512
imp 1513 89
* 1 1510
+ 1515 5
= 872 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1514 1521
imp 1522 89
imp 1523 89
all 1524
* 168 872
s 1526
= 7 1527
imp 1528 89
all 1529
imp 1530 89
* 1 1527
+ 1532 5
= 944 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1531 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 951 318
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 307 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
all 1553
spec 335 888 1286
spec 1554 690 1555
spec 1543 127 1556
= 113 364
imp 1558 89
all 1559
imp 1560 89
= 112 364
imp 1562 89
* 519 5
+ 1 1564
+ 563 1
s 1508
* 1567 944
s 1568
= 1566 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 364
= 951 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
* 690 17
+ 5 1583
s 1584
+ 1585 1
= 1586 1569
imp 1587 89
all 1588
imp 1589 89
+ 1574 1584
= 951 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
* 888 112
+ 17 1599
s 1600
+ 1601 1
s 519
s 1603
* 1604 951
s 1605
= 1602 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 1600
= 1489 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
= 7 1606
imp 1620 89
all 1621
imp 1622 89
+ 1611 5
= 1489 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1630 89
= 1584 1
imp 1631 1632
imp 1619 1633
s 690
s 1635
* 1636 1489
s 1637
= 169 1638
imp 1639 89
all 1640
imp 1641 89
v n15
* 1 1638
+ 1644 17
= 1643 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1642 1650
imp 1651 89
= 7 1638
imp 1653 89
all 1654
imp 1655 89
+ 1644 5
= 1643 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 104
imp 1652 1665
all 1666
* 283 1643
s 1668
= 169 1669
imp 1670 89
all 1671
imp 1672 89
v n16
* 1 1669
+ 1675 17
= 1674 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1673 1681
imp 1682 89
= 7 1669
imp 1684 89
all 1685
imp 1686 89
+ 1675 5
= 1674 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1694 89
imp 1695 104
imp 1683 1696
all 1697
all 1698
v n17
= 1700 462
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 460 1705
imp 1706 89
= 1700 617
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 616 1712
imp 1713 89
imp 1714 104
imp 1707 1715
all 1716
all 1717
all 1718
spec 630 944 1286
spec 1719 872 1720
spec 1699 563 1721
spec 1667 1565 1722
spec 1634 127 1723
* 1508 944
s 1725
= 169 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 17
= 951 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
+ 1508 1
= 1740 888
imp 1741 89
all 1742
imp 1743 89
+ 1603 1
= 1745 865
imp 1746 89
all 1747
imp 1748 89
* 1603 951
s 1750
= 665 1751
imp 1752 89
all 1753
imp 1754 89
* 1 1751
+ 1756 112
= 1489 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1755 1762
imp 1763 89
* 1603 872
s 1765
= 7 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 5
= 944 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
+ 5 1599
s 1780
+ 1781 1
= 1782 1606
imp 1783 89
all 1784
imp 1785 89
+ 1611 1780
= 1489 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1779 1794
imp 1764 1795
imp 1749 1796
+ 1635 1
= 1798 872
imp 1799 89
all 1800
imp 1801 89
* 1635 1489
s 1803
= 169 1804
imp 1805 89
all 1806
imp 1807 89
* 1 1804
+ 1809 17
= 1643 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1808 1815
imp 1816 89
* 1635 944
s 1818
= 7 1819
imp 1820 89
all 1821
imp 1822 89
* 1 1819
+ 1824 5
= 951 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1823 1830
imp 1831 89
* 865 17
+ 5 1833
s 1834
+ 1835 1
= 1836 1638
imp 1837 89
all 1838
imp 1839 89
+ 1644 1834
= 1643 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1840 1846
imp 1847 89
imp 1832 1848
imp 1817 1849
imp 1802 1850
all 1851
= 665 944
imp 1853 89
all 1854
imp 1855 89
* 283 951
s 1857
= 7 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 5
= 1489 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
* 872 17
+ 5 1872
s 1873
+ 1874 1
* 1237 1643
s 1876
= 1875 1877
imp 1878 89
all 1879
imp 1880 89
* 1 1877
+ 1882 1873
= 1674 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1881 1888
imp 1889 89
imp 1871 1890
imp 1683 1891
imp 1856 1892
all 1893
all 1894
spec 1895 364 1286
spec 1852 5 1896
spec 1797 1 1897
mp 1744 1898 1286
mp 1739 1899 1286
mp 1523 1900 1286
mp 1598 1724 1901
mp 1582 1902 1286
= 25 1584
imp 1904 89
all 1905
imp 1906 89
imp 121 635
imp 132 1908
+ 364 1
= 1910 17
imp 1911 89
all 1912
imp 1913 89
= 1910 5
imp 1915 89
all 1916
imp 1917 89
imp 108 1918
imp 1914 1919
all 1920
spec 125 17 1286
spec 1921 5 1922
spec 1909 1565 1923
* 561 865
s 1925
= 665 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 112
= 872 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
= 562 512
imp 1940 89
all 1941
imp 1942 89
= 1566 519
imp 1944 89
all 1945
imp 1946 89
imp 1468 264
imp 1947 1948
imp 1485 363
imp 925 1950
all 1951
= 7 1751
imp 1953 89
all 1954
imp 1955 89
+ 1756 5
= 1489 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
= 169 888
imp 1965 89
all 1966
imp 1967 89
* 168 951
s 1969
= 7 1970
imp 1971 89
all 1972
imp 1973 89
* 1 1970
+ 1975 5
= 1489 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1974 1981
imp 1982 89
imp 1983 264
imp 1968 1984
all 1985
all 1986
imp 1964 1987
+ 512 1
= 1989 888
imp 1990 89
all 1991
imp 1992 89
= 1989 1508
imp 1994 89
all 1995
imp 1996 89
+ 519 1
= 1998 1603
imp 1999 89
all 2000
imp 2001 89
= 1745 5
imp 2003 89
all 2004
imp 2005 89
= 1998 5
imp 2007 89
all 2008
imp 2009 89
imp 2006 2010
imp 2002 2011
+ 690 1
= 2013 17
imp 2014 89
all 2015
imp 2016 89
= 2013 5
imp 2018 89
all 2019
imp 2020 89
imp 108 2021
imp 2017 2022
all 2023
spec 125 364 1286
spec 2024 563 2025
spec 2012 690 2026
spec 102 364 1286
mp 1997 2027 2028
mp 1744 2029 1286
mp 1993 1286 2030
spec 1988 5 2031
mp 1739 2032 1286
spec 1952 112 2033
spec 1949 17 2034
= 128 512
imp 2036 89
all 2037
imp 2038 89
= 127 1
imp 2040 89
= 1566 5
imp 2042 89
all 2043
imp 2044 89
imp 2041 2045
imp 1918 2046
spec 210 112 1286
spec 2047 364 2048
= 562 1508
imp 2050 89
all 2051
imp 2052 89
= 1566 6
imp 2054 89
all 2055
imp 2056 89
imp 2057 1918
spec 252 112 1286
spec 2058 364 2059
mp 2053 2060 1286
mp 2039 2049 2061
mp 1563 2062 1286
mp 1943 2035 2063
mp 1939 2064 1286
mp 117 1924 2065
* 51 17
+ 2067 1
= 2068 1584
imp 2069 89
all 2070
imp 2071 89
= 25 2067
imp 2073 89
all 2074
imp 2075 89
= 113 1010
imp 2077 89
all 2078
imp 2079 89
+ 1010 1
= 2081 5
imp 2082 89
all 2083
imp 2084 89
imp 2085 121
imp 2080 2086
= 128 17
imp 2088 89
all 2089
imp 2090 89
imp 108 635
imp 2091 2092
all 2093
spec 125 5 1286
spec 2094 1042 2095
spec 2087 1565 2096
= 5 1042
imp 738 121
spec 110 5 1286
spec 2099 1042 2100
= 1 2067
spec 56 5 1286
refl 1042
law 2104
subst 2102 1042 5 2103 2105
mp 2098 2101 2106
mp 2076 2097 2107
+ 1584 1
= 2109 1584
imp 2110 89
all 2111
imp 2112 89
= 2081 1600
imp 2114 89
all 2115
imp 2116 89
+ 1600 1
= 2118 5
imp 2119 89
all 2120
imp 2121 89
imp 2122 2085
imp 2117 2123
+ 1093 1
= 2125 17
imp 2126 89
all 2127
imp 2128 89
= 2125 5
imp 2130 89
all 2131
imp 2132 89
imp 108 2133
imp 2129 2134
all 2135
spec 125 1042 1286
spec 2136 1565 2137
spec 2124 1565 2138
+ 1583 1
= 2140 1584
imp 2141 89
all 2142
imp 2143 89
= 2068 1583
imp 2145 89
all 2146
imp 2147 89
= 2081 1599
imp 2149 89
all 2150
imp 2151 89
+ 1599 1
= 2153 5
imp 2154 89
all 2155
imp 2156 89
imp 2157 2085
imp 2152 2158
spec 2136 1564 2137
spec 2159 1565 2160
= 25 17
imp 2162 89
all 2163
imp 2164 89
= 216 888
imp 2166 89
all 2167
imp 2168 89
* 888 5
= 2081 2170
imp 2171 89
all 2172
imp 2173 89
imp 121 2174
imp 2169 2175
= 216 865
imp 2177 89
all 2178
imp 2179 89
* 865 5
= 2068 2181
imp 2182 89
all 2183
imp 2184 89
imp 108 2185
imp 2180 2186
all 2187
= 2068 148
imp 2189 89
all 2190
imp 2191 89
imp 108 2192
imp 493 2193
all 2194
all 2195
spec 157 51 1286
spec 2196 519 2197
spec 2188 5 2198
spec 2176 5 2199
mp 903 2200 1286
spec 92 5 1286
mp 2165 2201 2202
mp 2148 2161 2203
+ 1564 1
= 2205 1565
spec 2142 1 1286
+ 1583 5
= 2208 1
* 5 519
+ 1 2210
= 1 1584
= 1584 8
* 1 690
= 926 2214
spec 66 519 1286
spec 2215 5 2216
refl 1565
law 2218
subst 2213 1564 2210 2217 2219
subst 2212 1565 2211 2220 2219
+ 2210 1
* 17 690
+ 2223 1
+ 1 2223
= 2224 2225
spec 15 2210 1286
spec 2226 1 2227
= 2208 13
refl 2205
law 2230
subst 2229 1564 2210 2217 2231
subst 2209 2222 2211 2228 2232
subst 2209 2211 1565 2221 2233
mp 2206 2207 2234
intro 2235
mp 2144 2204 2236
mp 2072 2139 2237
= 1565 1565
imp 1632 2122
spec 110 1565 1286
spec 2240 1565 2241
mp 2239 2242 2219
mp 2113 2238 2243
mp 2072 2108 2244
mp 1907 2066 2245
subst 635 1565 127 1903 2246
mp 1561 1286 2247
intro 2248
= 8 512
imp 2250 89
all 2251
imp 2252 89
= 665 1510
imp 2254 89
all 2255
imp 2256 89
+ 1515 112
= 872 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2257 2263
imp 2264 89
= 562 1766
imp 2266 89
all 2267
imp 2268 89
+ 1771 127
= 944 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
= 112 1
imp 1779 2278
imp 2277 2279
= 169 1819
imp 2281 89
all 2282
imp 2283 89
+ 1824 17
= 951 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2284 2290
imp 2291 89
imp 1832 104
imp 2292 2293
all 2294
= 169 1858
imp 2296 89
all 2297
imp 2298 89
+ 1863 17
= 1489 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2299 2305
imp 2306 89
imp 1871 104
imp 2307 2308
all 2309
all 2310
= 1643 462
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 460 2316
imp 2317 89
= 1643 617
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 616 2323
imp 2324 89
imp 2325 104
imp 2318 2326
all 2327
all 2328
all 2329
spec 630 865 1286
spec 2330 888 2331
spec 2311 364 2332
spec 2295 17 2333
spec 2280 1 2334
* 6 872
s 2336
= 562 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 127
= 944 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
subst 2350 112 364 1286 1286
mp 2265 2335 2351
mp 1523 2352 1286
refl 17
law 2354
subst 769 17 1 2353 2355
= 8 1584
imp 2357 89
spec 2358 1564 1286
mp 2239 2359 2219
intro 2360
subst 108 1565 127 1903 2361
subst 2253 1 17 2356 2362
mp 1561 1286 2363
intro 2364
mp 1563 2249 2365
intro 2366
dne 2367
mp 1561 1286 2368
intro 2369
gen 2370
mp 1525 1557 2371
intro 2372
dne 2373
mp 1507 1286 2374
intro 2375
gen 2376
mp 1470 1503 2377
intro 2378
dne 2379
intro 2380
intro 2381
gen 2382
gen 2383
intro 2384
gen 2385
intro 2386
intro 2387
gen 2388
mp 1379 1453 2389
mp 1325 1352 2390
intro 2391
intro 2392
intro 2393
intro 2394
gen 2395
gen 2396
gen 2397
gen 2398
gen 2399
gen 2400
gen 2401
mp 1273 1302 2402
intro 2403
imp 1156 1208
imp 1141 2405
all 2406
all 2407
imp 363 2408
all 2409
= 665 832
imp 2411 89
all 2412
imp 2413 89
+ 837 112
= 690 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2414 2420
imp 2421 89
* 1176 17
= 1 2423
imp 860 2424
imp 2422 2425
* 563 690
s 2427
= 169 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 17
= 888 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
* 563 512
s 2442
= 7 2443
imp 2444 89
all 2445
imp 2446 89
* 1 2443
+ 2448 5
= 519 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2447 2454
imp 2455 89
imp 2456 1208
imp 2441 2457
all 2458
spec 2409 17 1286
mp 1346 2460 1348
spec 2459 5 2461
spec 2426 1 2462
mp 1122 2463 1286
mp 624 2464 1286
intro 2465
= 169 1239
imp 2467 89
all 2468
imp 2469 89
+ 1244 17
= 865 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2470 2476
imp 2477 89
* 1237 519
s 2479
= 7 2480
imp 2481 89
all 2482
imp 2483 89
* 1 2480
+ 2485 5
= 690 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2484 2491
imp 2492 89
imp 2493 1208
imp 2478 2494
all 2495
all 2496
imp 756 2497
imp 2409 2498
all 2499
* 51 690
s 2501
= 169 2502
imp 2503 89
all 2504
imp 2505 89
* 1 2502
+ 2507 17
= 888 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2506 2513
imp 2514 89
= 7 1079
imp 2516 89
all 2517
imp 2518 89
+ 1084 5
= 519 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2519 2525
imp 2526 89
imp 2527 1208
imp 2515 2528
all 2529
all 2530
imp 1383 2531
ind 2409
= 0 1
imp 1395 2534
imp 815 2535
= 7 2502
imp 2537 89
all 2538
imp 2539 89
+ 2507 5
= 888 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2540 2546
imp 2547 89
imp 2548 104
imp 2515 2549
all 2550
= 7 1128
imp 2552 89
all 2553
imp 2554 89
+ 1133 5
= 865 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2555 2561
imp 2562 89
imp 2563 104
imp 1141 2564
all 2565
all 2566
= 872 462
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 460 2572
imp 2573 89
= 872 617
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 616 2579
imp 2580 89
imp 2581 104
imp 2574 2582
all 2583
all 2584
all 2585
spec 630 512 1286
spec 2586 364 2587
spec 2567 0 2588
spec 2551 0 2589
spec 2536 1 2590
mp 1092 2591 1286
mp 2527 2592 1286
* 1176 1
= 0 2594
= 216 2502
imp 2596 89
all 2597
imp 2598 89
+ 2507 0
= 888 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
* 51 888
s 2608
= 216 2609
imp 2610 89
all 2611
imp 2612 89
* 1 2609
+ 2614 0
= 865 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2613 2620
imp 2621 89
= 7 2609
imp 2623 89
all 2624
imp 2625 89
+ 2614 5
= 865 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2626 2632
imp 2633 89
imp 2634 2534
imp 2622 2635
* 51 865
s 2637
= 169 2638
imp 2639 89
all 2640
imp 2641 89
* 1 2638
+ 2643 17
= 872 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2642 2649
imp 2650 89
= 7 2638
imp 2652 89
all 2653
imp 2654 89
+ 2643 5
= 872 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2655 2661
imp 2662 89
imp 2663 104
imp 2651 2664
all 2665
* 283 872
s 2667
= 169 2668
imp 2669 89
all 2670
imp 2671 89
* 1 2668
+ 2673 17
= 944 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2672 2679
imp 2680 89
= 7 2668
imp 2682 89
all 2683
imp 2684 89
+ 2673 5
= 944 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2685 2691
imp 2692 89
imp 2693 104
imp 2681 2694
all 2695
all 2696
= 951 462
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 460 2702
imp 2703 89
= 951 617
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 616 2709
imp 2710 89
imp 2711 104
imp 2704 2712
all 2713
all 2714
all 2715
spec 630 690 1286
spec 2716 519 2717
spec 2697 0 2718
spec 2666 0 2719
spec 2636 5 2720
mp 2607 2721 1286
mp 2515 2722 1286
* 1176 0
= 1 2724
= 2724 1
+ 51 51
* 2727 0
mul0 2727
law 2729
* 1 0
= 2724 2731
= 1 2727
= 2727 1
+ 51 0
s 2735
= 2736 193
add0 51
law 2738
refl 2736
law 2740
subst 2737 2735 51 2739 2741
addS 51 0
law 2743
subst 2734 2736 1176 2742 2744
refl 2727
law 2746
subst 2733 2727 1176 2745 2747
refl 2724
law 2749
subst 2732 1176 2727 2748 2750
subst 2726 2728 0 2730 2751
subst 2725 2724 0 2752 2750
subst 2595 0 5 2723 2753
subst 2424 0 1 2593 2754
intro 2755
intro 2756
gen 2757
gen 2758
intro 2759
mp 2532 2533 2760
= 7 1926
imp 2762 89
all 2763
imp 2764 89
+ 1931 5
= 872 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 89
all 2774
spec 1543 17 1556
= 5 2423
* 563 888
s 2778
= 7 2779
imp 2780 89
all 2781
imp 2782 89
* 1 2779
+ 2784 5
= 865 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2783 2790
imp 2791 89
imp 2792 89
all 2793
* 168 865
s 2795
= 7 2796
imp 2797 89
all 2798
imp 2799 89
* 1 2796
+ 2801 5
= 872 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2800 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
= 944 318
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 307 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
all 2822
spec 335 690 1286
spec 2823 519 2824
spec 2812 112 2825
* 1176 112
= 17 2827
= 1159 1569
imp 2829 89
all 2830
imp 2831 89
+ 1574 1157
= 951 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
* 1567 865
s 2841
= 1180 2842
imp 2843 89
all 2844
imp 2845 89
* 1 2842
+ 2847 1178
= 872 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2846 2853
imp 2854 89
imp 2855 89
imp 2840 2856
imp 2857 89
imp 2858 89
all 2859
= 169 1455
imp 2861 89
all 2862
imp 2863 89
+ 1460 17
= 944 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
imp 2864 2870
imp 2871 89
= 1566 690
imp 2873 89
all 2874
imp 2875 89
= 665 1726
imp 2877 89
all 2878
imp 2879 89
+ 1731 112
= 951 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2880 2886
imp 2887 89
+ 5 127
s 2889
+ 2890 1
= 2891 1606
imp 2892 89
all 2893
imp 2894 89
+ 1611 2889
= 1489 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
* 1604 872
s 2904
= 1180 2905
imp 2906 89
all 2907
imp 2908 89
* 1 2905
+ 2910 1178
= 944 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2909 2916
imp 2917 89
imp 2918 89
imp 2903 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 1523 2924
imp 2888 2925
imp 1744 2926
= 169 1751
imp 2928 89
all 2929
imp 2930 89
+ 1756 17
= 1489 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2931 2937
imp 2938 89
= 1159 1638
imp 2940 89
all 2941
imp 2942 89
+ 1644 1157
= 1643 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2943 2949
imp 2950 89
* 1636 944
s 2952
= 1180 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 1178
= 951 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
imp 2966 89
imp 2951 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 1779 2972
imp 2939 2973
imp 1749 2974
all 2975
= 665 872
imp 2977 89
all 2978
imp 2979 89
* 283 1489
s 2981
= 169 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 17
= 1643 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
* 283 944
s 2996
= 7 2997
imp 2998 89
all 2999
imp 3000 89
* 1 2997
+ 3002 5
= 951 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3001 3008
imp 3009 89
* 1160 1643
s 3011
= 1159 3012
imp 3013 89
all 3014
imp 3015 89
* 1 3012
+ 3017 1157
= 1674 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3016 3023
imp 3024 89
* 1160 951
s 3026
= 1180 3027
imp 3028 89
all 3029
imp 3030 89
* 1 3027
+ 3032 1178
= 1489 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3031 3038
imp 3039 89
imp 3040 89
imp 3025 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3010 3046
imp 2995 3047
imp 2980 3048
all 3049
all 3050
spec 3051 127 1286
spec 2976 5 3052
spec 2927 1 3053
mp 2876 3054 1286
mp 2872 3055 1286
mp 2792 3056 1286
* 1176 127
= 112 3058
* 1176 364
= 1 3060
+ 2594 5
= 562 2842
imp 3063 89
all 3064
imp 3065 89
+ 2847 127
= 872 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3066 3072
imp 3073 89
+ 2423 112
s 3075
+ 3076 1
= 3077 2905
imp 3078 89
all 3079
imp 3080 89
+ 2910 3075
= 944 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
= 7 2905
imp 3090 89
all 3091
imp 3092 89
+ 2910 5
= 944 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3093 3099
imp 3100 89
= 1178 1
imp 3101 3102
imp 3089 3103
= 169 2953
imp 3105 89
all 3106
imp 3107 89
+ 2958 17
= 951 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3108 3114
imp 3115 89
= 7 2953
imp 3117 89
all 3118
imp 3119 89
+ 2958 5
= 951 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3120 3126
imp 3127 89
imp 3128 104
imp 3116 3129
all 3130
spec 2311 563 2332
spec 3131 3062 3132
spec 3104 112 3133
mp 2855 3134 1286
mp 3074 3135 1286
= 1178 2594
+ 17 127
s 3138
+ 3139 1
= 3140 1606
imp 3141 89
all 3142
imp 3143 89
+ 1611 3138
= 1489 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
= 1157 1
imp 1631 3153
imp 3152 3154
spec 1667 42 1722
spec 3155 127 3156
mp 2840 3157 1286
mp 1582 3158 1286
+ 1177 1
* 1176 1157
= 3160 3161
= 1 17
= 169 1510
imp 3164 89
all 3165
imp 3166 89
+ 1515 17
= 872 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
= 562 1751
imp 3176 89
all 3177
imp 3178 89
+ 1756 127
= 1489 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
= 1 2827
imp 1779 3188
imp 3187 3189
imp 1832 1208
imp 1817 3191
all 3192
spec 3193 17 2031
spec 3190 5 3194
mp 2888 3195 1286
mp 3175 3196 1286
refl 5
law 3198
subst 3163 5 2423 3197 3199
+ 1177 2827
= 3201 1
+ 17 17
+ 1 3203
+ 1 3204
* 1176 42
= 1 3161
= 3161 1
* 2727 42
* 2727 1157
= 3210 1
+ 42 42
+ 1157 1157
= 3213 1
+ 17 42
+ 1 3215
+ 112 1157
+ 5 3217
= 3218 8
+ 112 8
+ 5 113
= 3220 3221
+ 127 8
+ 5 128
= 3223 3224
all 3225
spec 34 17 1286
spec 3226 1 3227
spec 3222 17 3228
refl 3216
law 3230
subst 3219 3215 3204 3229 3231
+ 1157 1
= 3233 3221
spec 23 1 1286
spec 22 17 3235
spec 3234 42 3236
subst 3214 3216 3205 3232 3237
* 51 42
+ 3239 3239
* 51 1157
+ 3241 3241
= 3242 1
+ 42 3239
+ 1157 3241
= 3245 3233
= 3241 1
+ 55 2067
+ 1042 1010
= 3249 1
+ 1 2067
+ 5 1010
= 3252 8
spec 56 17 1286
refl 3251
law 3255
subst 3253 2067 17 3254 3256
+ 1 1010
= 3249 3258
spec 56 1 1286
refl 3248
law 3261
subst 3259 55 1 3260 3262
subst 3250 3251 42 3257 3263
* 51 8
+ 1042 55
= 3265 3266
all 3267
spec 74 51 1286
spec 3268 1 3269
spec 3267 17 3270
subst 3247 3248 42 3264 3271
refl 3244
law 3273
subst 3246 3239 42 3272 3274
+ 1 3241
= 3242 3276
refl 3240
law 3278
subst 3277 3239 42 3272 3279
subst 3243 3244 3212 3275 3280
* 2727 1
+ 55 55
= 3282 3283
+ 51 5
* 3285 1
+ 55 59
= 3286 3287
all 3288
spec 80 51 1286
spec 3289 51 3290
spec 3284 42 3291
subst 3211 3240 3212 3281 3292
subst 3211 3212 3205 3238 3293
* 1 1157
= 3161 3295
refl 3206
law 3297
subst 3296 1176 2727 2748 3298
subst 3208 3209 3205 3294 3299
subst 3207 3206 3205 3300 3298
+ 1 1
+ 3302 3203
+ 5 5
+ 3304 1
+ 5 8
= 3305 3306
spec 22 1 3235
spec 3307 3203 3308
+ 3302 2423
+ 3304 2827
= 3311 3305
= 2827 1
* 2727 17
* 2727 112
= 3315 1
+ 2067 2067
+ 1010 1010
= 3318 1
+ 17 2067
+ 112 1010
= 3321 113
refl 3320
law 3323
subst 3322 2067 17 3254 3324
= 3318 3258
refl 3317
law 3327
subst 3326 2067 17 3254 3328
subst 3319 3320 3203 3325 3329
spec 3284 17 3291
subst 3316 3317 3203 3330 3331
* 1 112
= 2827 3333
refl 2423
law 3335
subst 3334 1176 2727 2748 3336
subst 3313 3314 3203 3332 3337
refl 3310
law 3339
subst 3312 2423 3203 3338 3340
+ 1 2827
= 3201 3342
= 1177 1
* 2727 5
= 3345 1
+ 1042 1042
= 3347 1
+ 1 55
+ 5 1042
= 3350 8
refl 3349
law 3352
subst 3351 55 1 3260 3353
+ 1 1042
= 3347 3355
refl 3283
law 3357
subst 3356 55 1 3260 3358
subst 3348 3349 3302 3354 3359
spec 3284 1 3291
subst 3346 3283 3302 3360 3361
= 1177 64
refl 2594
law 3364
subst 3363 1176 2727 2748 3365
subst 3344 3282 3302 3362 3366
+ 2594 2423
refl 3368
law 3369
subst 3343 2594 3302 3367 3370
subst 3202 3310 3303 3341 3371
subst 3202 3303 3205 3309 3372
subst 3202 3205 3206 3301 3373
subst 3162 2423 5 3200 3374
subst 3137 42 127 3159 3375
subst 3061 3062 112 3136 3376
intro 3377
mp 2855 1286 1286
intro 3379
intro 3380
mp 2857 1286 3381
intro 3382
dne 3383
mp 2855 3378 3384
intro 3385
mp 2840 1286 1286
intro 3387
intro 3388
mp 2857 1286 3389
intro 3390
dne 3391
mp 2840 3386 3392
intro 3393
mp 2858 3394 1286
mp 3059 1286 3395
intro 3396
gen 3397
mp 2860 3057 3398
intro 3399
dne 3400
mp 2828 1286 3401
intro 3402
gen 3403
mp 2794 2826 3404
intro 3405
dne 3406
mp 2777 1286 3407
intro 3408
gen 3409
mp 2775 2776 3410
intro 3411
dne 3412
intro 3413
intro 3414
gen 3415
gen 3416
intro 3417
intro 3418
gen 3419
mp 2500 2761 3420
mp 2410 2466 3421
intro 3422
intro 3423
intro 3424
intro 3425
intro 3426
gen 3427
gen 3428
gen 3429
gen 3430
gen 3431
gen 3432
gen 3433
mp 1220 2404 3434
intro 3435
+ 5 1074
= 3437 1
+ 1 0
add0 1
law 3440
= 3437 8
mul0 0
law 3443
refl 1075
law 3445
subst 3442 1074 0 3444 3446
subst 3438 3439 1 3441 3447
gen 3448
mp 1077 3436 3449
intro 3450
= 7 425
imp 3452 89
all 3453
imp 3454 89
* 1 425
+ 3456 5
= 364 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
imp 264 3464
all 3465
= 169 303
imp 3467 89
all 3468
imp 3469 89
+ 317 17
= 127 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
= 169 847
imp 3479 89
all 3480
imp 3481 89
+ 852 17
= 512 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
imp 860 104
imp 3490 3491
all 3492
imp 1232 104
imp 1122 3494
all 3495
all 3496
= 690 462
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 460 3502
imp 3503 89
= 690 617
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 616 3509
imp 3510 89
imp 3511 104
imp 3504 3512
all 3513
all 3514
all 3515
spec 630 112 1286
spec 3516 17 3517
spec 3497 5 3518
spec 3493 1 3519
spec 626 5 3520
mp 325 3521 1286
spec 3465 5 1286
mp 2165 3523 2202
mp 3478 3522 3524
intro 3525
s 6
+ 3527 1
* 3527 127
s 3529
= 3528 3530
imp 3531 89
all 3532
imp 3533 89
* 1 3530
+ 3535 6
= 364 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3534 3541
imp 3542 89
imp 423 3543
imp 3465 3544
all 3545
imp 1415 1024
ind 3465
intro 1286
mp 3547 3548 3549
= 7 1048
imp 3551 89
all 3552
imp 3553 89
+ 1053 5
= 512 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
+ 51 55
= 1043 1
= 1 6
= 6 1
+ 1 51
spec 15 1 1286
spec 14 51 3568
+ 5 51
= 1 3570
= 3570 1
s 3439
+ 5 0
s 3574
= 3575 193
refl 3573
law 3577
subst 3576 3439 1 3441 3578
addS 1 0
law 3580
subst 3572 3573 193 3579 3581
refl 3567
law 3583
subst 3571 3567 193 3582 3584
subst 3566 3567 216 3569 3585
refl 193
law 3587
subst 3565 193 216 3586 3588
= 1043 216
refl 3563
law 3591
subst 3590 55 1 3260 3592
subst 3564 216 193 3589 3593
* 1046 512
s 3595
= 1045 3596
imp 3597 89
all 3598
imp 3599 89
* 1 3596
+ 3601 1043
= 519 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 3600 3607
imp 3608 89
imp 528 3609
imp 511 3610
all 3611
spec 3612 1 1286
spec 1063 1 3613
mp 423 3614 1286
= 25 168
imp 3616 89
all 3617
imp 3618 89
imp 186 108
imp 3619 3620
spec 125 1 1286
spec 124 193 3622
spec 3621 17 3623
spec 102 1 1286
mp 102 3624 3625
mp 423 3626 1286
mp 264 1286 3627
mp 3464 3615 3628
subst 3562 3563 193 3594 3629
intro 3630
intro 3631
gen 3632
mp 3546 3550 3633
mp 3466 3526 3634
intro 3635
intro 3636
intro 3637
gen 3638
gen 3639
gen 3640
gen 3641
mp 1073 3451 3642
intro 3643
= 8 364
imp 3645 89
all 3646
imp 3647 89
imp 897 104
imp 881 3649
all 3650
all 3651
imp 3648 3652
all 3653
= 665 2428
imp 3655 89
all 3656
imp 3657 89
+ 2433 112
= 888 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3658 3664
imp 3665 89
imp 2456 738
imp 3666 3667
* 1508 888
s 3669
= 169 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 17
= 865 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
* 1508 519
s 3684
= 7 3685
imp 3686 89
all 3687
imp 3688 89
* 1 3685
+ 3690 5
= 690 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
imp 3698 104
imp 3683 3699
all 3700
= 128 127
imp 3702 89
all 3703
imp 3704 89
spec 3653 112 1286
spec 92 112 1286
mp 3705 3706 3707
spec 3701 5 3708
spec 3668 1 3709
mp 845 3710 1286
mp 860 3711 1286
intro 3712
* 1237 865
s 3714
= 169 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 17
= 872 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
* 1237 690
s 3729
= 7 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 5
= 888 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
imp 3743 104
imp 3728 3744
all 3745
all 3746
imp 730 3747
imp 3653 3748
all 3749
= 2 127
imp 3751 89
all 3752
imp 3753 89
= 169 2609
imp 3755 89
all 3756
imp 3757 89
+ 2614 17
= 865 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 1395 104
imp 3766 3767
all 3768
all 3769
imp 3754 3770
ind 3653
imp 2634 104
imp 3766 3773
all 3774
= 7 867
imp 3776 89
all 3777
imp 3778 89
+ 873 5
= 872 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 3787 104
imp 881 3788
all 3789
all 3790
= 944 462
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 460 3796
imp 3797 89
= 944 617
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 616 3803
imp 3804 89
imp 3805 104
imp 3798 3806
all 3807
all 3808
all 3809
spec 630 519 1286
spec 3810 512 3811
spec 3791 0 3812
spec 3775 1 3813
spec 2550 0 3814
mp 1395 3815 1286
mp 815 3816 1286
refl 1
law 3818
subst 1066 1 0 3817 3819
= 665 2638
imp 3821 89
all 3822
imp 3823 89
+ 2643 112
= 872 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3824 3830
imp 3831 89
imp 2663 738
imp 3832 3833
* 51 872
s 3835
= 169 3836
imp 3837 89
all 3838
imp 3839 89
* 1 3836
+ 3841 17
= 944 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3840 3847
imp 3848 89
= 7 3836
imp 3850 89
all 3851
imp 3852 89
+ 3841 5
= 944 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3853 3859
imp 3860 89
imp 3861 104
imp 3849 3862
all 3863
= 169 2997
imp 3865 89
all 3866
imp 3867 89
+ 3002 17
= 951 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3868 3874
imp 3875 89
imp 3010 104
imp 3876 3877
all 3878
all 3879
= 1489 462
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 460 3885
imp 3886 89
= 1489 617
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 616 3892
imp 3893 89
imp 3894 104
imp 3887 3895
all 3896
all 3897
all 3898
spec 630 888 1286
spec 3899 690 3900
spec 3880 0 3901
spec 3864 5 3902
spec 3834 0 3903
mp 3766 3904 1286
mp 2622 3905 1286
subst 738 0 1 3820 3906
intro 3907
intro 3908
gen 3909
gen 3910
intro 3911
mp 3771 3772 3912
* 561 872
s 3914
= 7 3915
imp 3916 89
all 3917
imp 3918 89
* 1 3915
+ 3920 5
= 944 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3919 3926
imp 3927 89
imp 3928 89
all 3929
spec 1488 17 1502
* 563 865
s 3932
= 7 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 5
= 872 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
imp 3946 89
all 3947
spec 1543 112 1556
= 112 17
= 888 0
imp 3951 750
= 7 872
imp 3953 89
all 3954
imp 3955 89
* 865 112
+ 3957 1
= 3958 5
imp 3959 89
imp 3956 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 2180 3965
imp 3966 89
imp 3952 3967
imp 3968 89
imp 3951 104
= 169 865
imp 3971 89
all 3972
imp 3973 89
* 865 1
+ 3975 17
= 3976 5
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
imp 2180 3983
imp 3984 89
imp 3970 3985
imp 3986 89
* 865 127
+ 17 3988
s 3989
+ 3990 1
* 1604 1489
s 3992
= 3991 3993
imp 3994 89
all 3995
imp 3996 89
* 1 3993
+ 3998 3989
= 1643 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3997 4004
imp 4005 89
* 1604 944
s 4007
= 7 4008
imp 4009 89
all 4010
imp 4011 89
* 1 4008
+ 4013 5
= 951 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4012 4019
imp 4020 89
imp 4021 89
imp 4006 4022
imp 4023 89
imp 4024 89
imp 3987 4025
imp 4026 89
imp 4027 89
imp 3969 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
* 563 944
s 4036
= 169 4037
imp 4038 89
all 4039
imp 4040 89
* 1 4037
+ 4042 17
= 951 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4041 4048
imp 4049 89
= 1566 888
imp 4051 89
all 4052
imp 4053 89
= 1740 865
imp 4055 89
all 4056
imp 4057 89
* 1508 951
s 4059
= 665 4060
imp 4061 89
all 4062
imp 4063 89
* 1 4060
+ 4065 112
= 1489 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4064 4071
imp 4072 89
* 1508 872
s 4074
= 7 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 5
= 944 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
= 865 0
imp 4089 750
= 216 872
imp 4091 89
all 4092
imp 4093 89
= 7 944
imp 4095 89
all 4096
imp 4097 89
* 872 112
+ 4099 1
= 4100 5
imp 4101 89
imp 4098 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4094 4107
imp 4108 89
imp 4090 4109
imp 4110 89
imp 4089 104
= 169 872
imp 4113 89
all 4114
imp 4115 89
* 872 1
+ 4117 17
= 4118 5
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
imp 4094 4125
imp 4126 89
imp 4112 4127
imp 4128 89
* 872 364
+ 17 4130
s 4131
+ 4132 1
* 1636 1643
s 4134
= 4133 4135
imp 4136 89
all 4137
imp 4138 89
* 1 4135
+ 4140 4131
= 1674 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
* 1636 951
s 4149
= 7 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 5
= 1489 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
imp 4163 89
imp 4148 4164
imp 4165 89
imp 4166 89
imp 4129 4167
imp 4168 89
imp 4169 89
imp 4111 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4088 4178
imp 4073 4179
imp 4058 4180
= 1745 872
imp 4182 89
all 4183
imp 4184 89
* 1603 1489
s 4186
= 169 4187
imp 4188 89
all 4189
imp 4190 89
* 1 4187
+ 4192 17
= 1643 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4191 4198
imp 4199 89
* 1603 944
s 4201
= 7 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 5
= 951 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
= 872 0
imp 4216 750
= 216 944
imp 4218 89
all 4219
imp 4220 89
= 7 951
imp 4222 89
all 4223
imp 4224 89
* 944 112
+ 4226 1
= 4227 5
imp 4228 89
imp 4225 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4221 4234
imp 4235 89
imp 4217 4236
imp 4237 89
imp 4216 104
= 169 944
imp 4240 89
all 4241
imp 4242 89
* 944 1
+ 4244 17
= 4245 5
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4243 4250
imp 4251 89
imp 4221 4252
imp 4253 89
imp 4239 4254
imp 4255 89
* 944 127
+ 17 4257
s 4258
+ 4259 1
s 888
s 4261
* 4262 1674
s 4263
= 4260 4264
imp 4265 89
all 4266
imp 4267 89
* 1 4264
+ 4269 4258
= 1700 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4268 4275
imp 4276 89
* 4262 1489
s 4278
= 7 4279
imp 4280 89
all 4281
imp 4282 89
* 1 4279
+ 4284 5
= 1643 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4283 4290
imp 4291 89
imp 4292 89
imp 4277 4293
imp 4294 89
imp 4295 89
imp 4256 4296
imp 4297 89
imp 4298 89
imp 4238 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4215 4307
imp 4200 4308
imp 4185 4309
all 4310
= 944 0
imp 4312 750
= 216 951
imp 4314 89
all 4315
imp 4316 89
= 7 1489
imp 4318 89
all 4319
imp 4320 89
* 951 112
+ 4322 1
= 4323 5
imp 4324 89
imp 4321 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4317 4330
imp 4331 89
imp 4313 4332
imp 4333 89
imp 4312 104
= 169 951
imp 4336 89
all 4337
imp 4338 89
* 951 1
+ 4340 17
= 4341 5
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4339 4346
imp 4347 89
imp 4317 4348
imp 4349 89
imp 4335 4350
imp 4351 89
* 951 127
+ 17 4353
s 4354
+ 4355 1
* 943 1700
s 4357
= 4356 4358
imp 4359 89
all 4360
imp 4361 89
v n18
* 1 4358
+ 4364 4354
= 4363 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4362 4370
imp 4371 89
* 943 1643
s 4373
= 7 4374
imp 4375 89
all 4376
imp 4377 89
* 1 4374
+ 4379 5
= 1674 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4378 4385
imp 4386 89
imp 4387 89
imp 4372 4388
imp 4389 89
imp 4390 89
imp 4352 4391
imp 4392 89
imp 4393 89
imp 4334 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 1871 4402
imp 1683 4403
imp 1856 4404
all 4405
all 4406
spec 4407 127 1286
spec 4311 5 4408
spec 4181 1 4409
mp 4054 4410 1286
mp 4050 4411 1286
mp 3946 4412 1286
= 127 112
= 364 127
= 512 1
= 3989 1
* 888 17
+ 5 4418
+ 17 3957
= 4420 1
+ 4418 5
+ 3957 17
= 4423 1
= 1566 4008
imp 4425 89
all 4426
imp 4427 89
+ 4013 364
= 951 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4428 4434
imp 4435 89
= 169 4150
imp 4437 89
all 4438
imp 4439 89
+ 4155 17
= 1489 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4440 4446
imp 4447 89
imp 4163 104
imp 4448 4449
= 169 4279
imp 4451 89
all 4452
imp 4453 89
+ 4284 17
= 1643 4455
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 4454 4460
imp 4461 89
imp 4292 104
imp 4462 4463
all 4464
spec 1699 1508 1721
spec 4465 1 4466
spec 4450 127 4467
mp 4021 4468 1286
mp 4436 4469 1286
= 112 0
imp 4089 4471
* 872 127
+ 4473 1
= 4474 17
imp 4475 89
imp 4098 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4094 4481
imp 4482 89
imp 4472 4483
imp 4484 89
imp 4089 1066
+ 4117 5
= 4487 17
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 3956 4492
imp 4493 89
imp 4094 4494
imp 4495 89
imp 4486 4496
imp 4497 89
imp 4498 3959
imp 4485 4499
imp 4216 751
* 944 17
+ 4502 1
= 4503 112
imp 4504 89
imp 4225 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4221 4510
imp 4511 89
imp 4501 4512
imp 4513 89
imp 4216 3163
+ 4244 5
= 4516 112
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4098 4521
imp 4522 89
imp 4221 4523
imp 4524 89
imp 4515 4525
imp 4526 89
* 872 5
+ 4528 1
= 4529 17
imp 4527 4530
imp 4514 4531
all 4532
spec 799 1 1286
spec 798 888 4534
spec 4533 17 4535
spec 4500 5 4536
mp 3969 4537 1286
mp 3987 4538 1286
subst 4424 1 127 4470 4539
* 17 888
+ 5 4541
= 1 4423
+ 4541 5
* 112 865
+ 4545 1
+ 1 4545
= 4546 4547
spec 15 4541 1286
spec 4548 5 4549
= 4423 42
* 1 865
= 3975 4552
spec 66 888 1286
spec 4553 17 4554
refl 4422
law 4556
subst 4551 4418 4541 4555 4557
subst 4424 4544 4542 4550 4558
subst 4543 4422 4542 4559 4557
= 4420 25
refl 4419
law 4562
subst 4561 4418 4541 4555 4563
subst 4421 4542 4422 4560 4564
subst 4421 4422 127 4540 4565
+ 17 3975
= 4567 4420
= 1 127
= 665 4202
imp 4570 89
all 4571
imp 4572 89
+ 4207 112
= 951 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4573 4579
imp 4580 89
= 562 4187
imp 4582 89
all 4583
imp 4584 89
+ 4192 127
= 1643 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4585 4591
imp 4592 89
* 1635 1643
s 4594
= 1566 4595
imp 4596 89
all 4597
imp 4598 89
* 1 4595
+ 4600 364
= 1674 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4599 4606
imp 4607 89
* 1635 951
s 4609
= 7 4610
imp 4611 89
all 4612
imp 4613 89
* 1 4610
+ 4615 5
= 1489 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4614 4621
imp 4622 89
imp 4623 2040
imp 4608 4624
* 4261 1674
s 4626
= 169 4627
imp 4628 89
all 4629
imp 4630 89
* 1 4627
+ 4632 17
= 1700 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4631 4638
imp 4639 89
* 4261 1489
s 4641
= 7 4642
imp 4643 89
all 4644
imp 4645 89
* 1 4642
+ 4647 5
= 1643 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4646 4653
imp 4654 89
imp 4655 104
imp 4640 4656
all 4657
= 1998 872
imp 4659 89
all 4660
imp 4661 89
= 2013 1635
imp 4663 89
all 4664
imp 4665 89
= 1798 5
imp 4667 89
all 4668
imp 4669 89
imp 4670 2021
imp 4666 4671
+ 888 1
= 4673 17
imp 4674 89
all 4675
imp 4676 89
= 4673 5
imp 4678 89
all 4679
imp 4680 89
imp 108 4681
imp 4677 4682
all 4683
spec 125 512 1286
spec 4684 1508 4685
spec 4672 865 4686
spec 102 512 1286
mp 2002 4687 4688
mp 4185 4689 1286
mp 4662 1286 4690
spec 4658 112 4691
spec 4625 17 4692
mp 4593 4693 1286
mp 4581 4694 1286
refl 112
law 4696
subst 4569 112 17 4695 4697
subst 4568 17 112 4698 4563
subst 4417 4419 127 4566 4699
= 1740 3993
imp 4701 89
all 4702
imp 4703 89
+ 3998 512
= 1643 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4704 4710
imp 4711 89
= 1745 4135
imp 4713 89
all 4714
imp 4715 89
+ 4140 519
= 1674 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4716 4722
imp 4723 89
= 7 4135
imp 4725 89
all 4726
imp 4727 89
+ 4140 5
= 1674 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4728 4734
imp 4735 89
imp 4736 4416
imp 4724 4737
= 169 4264
imp 4739 89
all 4740
imp 4741 89
+ 4269 17
= 1700 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
= 7 4264
imp 4751 89
all 4752
imp 4753 89
+ 4269 5
= 1700 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4754 4760
imp 4761 89
imp 4762 104
imp 4750 4763
all 4764
* 283 1700
s 4766
= 169 4767
imp 4768 89
all 4769
imp 4770 89
* 1 4767
+ 4772 17
= 4363 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4771 4778
imp 4779 89
= 7 4767
imp 4781 89
all 4782
imp 4783 89
+ 4772 5
= 4363 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4784 4790
imp 4791 89
imp 4792 104
imp 4780 4793
all 4794
all 4795
v n19
= 4797 462
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 460 4802
imp 4803 89
= 4797 617
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 616 4809
imp 4810 89
imp 4811 104
imp 4804 4812
all 4813
all 4814
all 4815
spec 630 1489 1286
spec 4816 951 4817
spec 4796 1508 4818
spec 4765 364 4819
spec 4738 1780 4820
mp 4712 4821 1286
mp 4006 4822 1286
subst 4416 1780 127 4700 4823
intro 4824
mp 4021 1286 1286
intro 4826
intro 4827
mp 4023 1286 4828
intro 4829
dne 4830
mp 4021 4825 4831
intro 4832
mp 4006 1286 1286
intro 4834
intro 4835
mp 4023 1286 4836
intro 4837
dne 4838
mp 4006 4833 4839
intro 4840
mp 4024 1286 1286
intro 4842
intro 4843
mp 4026 1286 4844
intro 4845
dne 4846
mp 4024 4841 4847
intro 4848
mp 3987 1286 1286
intro 4850
intro 4851
mp 4026 1286 4852
intro 4853
dne 4854
mp 3987 4849 4855
intro 4856
mp 4027 1286 1286
intro 4858
intro 4859
mp 4029 1286 4860
intro 4861
dne 4862
mp 4027 4857 4863
intro 4864
mp 3969 1286 1286
intro 4866
intro 4867
mp 4029 1286 4868
intro 4869
dne 4870
mp 3969 4865 4871
intro 4872
mp 4030 4873 1286
mp 4415 1286 4874
intro 4875
gen 4876
mp 4032 1286 4877
intro 4878
dne 4879
mp 4414 1286 4880
intro 4881
gen 4882
mp 4035 4413 4883
intro 4884
dne 4885
mp 3950 1286 4886
intro 4887
gen 4888
mp 3948 3949 4889
intro 4890
dne 4891
mp 37 1286 4892
intro 4893
gen 4894
mp 3930 3931 4895
intro 4896
dne 4897
intro 4898
intro 4899
gen 4900
gen 4901
intro 4902
intro 4903
gen 4904
mp 3750 3913 4905
mp 3654 3713 4906
intro 4907
intro 4908
intro 4909
intro 4910
intro 4911
gen 4912
gen 4913
gen 4914
gen 4915
gen 4916
gen 4917
gen 4918
gen 4919
mp 1009 3644 4920
intro 4921
imp 750 89
imp 4471 750
+ 721 1
= 4925 364
imp 4926 89
imp 730 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 359 4932
imp 4933 89
imp 4924 4934
imp 4935 89
imp 4471 4569
* 127 1
+ 4938 5
= 4939 364
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 756 4944
imp 4945 89
imp 359 4946
imp 4947 89
imp 4937 4948
imp 4949 89
imp 4950 761
imp 4936 4951
imp 359 4952
= 216 364
imp 4954 89
all 4955
imp 4956 89
= 127 0
imp 4958 751
= 7 512
imp 4960 89
all 4961
imp 4962 89
+ 1233 1
= 4964 512
imp 4965 89
imp 4963 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4957 4971
imp 4972 89
imp 4959 4973
imp 4974 89
= 1 364
imp 4958 4976
* 364 1
+ 4978 5
= 4979 512
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 730 4984
imp 4985 89
imp 4957 4986
imp 4987 89
imp 4977 4988
imp 4989 89
imp 4990 736
imp 4975 4991
imp 4957 4992
all 4993
= 757 519
imp 4995 89
imp 756 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 493 5001
imp 5002 89
imp 752 5003
imp 5004 89
= 1 512
imp 750 5006
= 771 519
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 423 5012
imp 5013 89
imp 493 5014
imp 5015 89
imp 5007 5016
imp 5017 89
= 783 512
imp 5019 89
imp 423 5020
imp 5021 89
imp 5018 5022
imp 5005 5023
imp 493 5024
all 5025
all 5026
spec 793 112 1286
spec 5027 17 5028
spec 4994 5 5029
spec 4953 1 5030
= 0 17
imp 5032 89
imp 2534 89
imp 5034 229
imp 97 5035
spec 210 0 1286
spec 5036 17 5037
spec 97 17 1286
mp 1383 5038 5039
refl 0
law 5041
subst 191 0 17 1286 5042
mp 750 1286 5043
intro 5044
mp 5033 5040 5045
mp 493 5031 5046
mp 768 5047 1286
mp 782 5048 1286
mp 784 1286 1286
intro 5050
intro 5051
mp 786 5049 5052
intro 5053
dne 5054
mp 784 1286 5055
intro 5056
= 445 1
mp 770 1286 1286
intro 5059
intro 5060
mp 781 1286 5061
intro 5062
dne 5063
mp 750 5064 1286
spec 3 1 1286
= 445 13
= 348 1
* 0 5
spec 49 5 1286
* 1 17
= 348 5071
refl 69
law 5073
subst 5072 17 0 1286 5074
subst 5068 5069 0 5070 5075
refl 783
law 5077
subst 5067 69 0 5076 5078
subst 5058 2 1 5066 5079
subst 5058 1 112 5065 5080
mp 784 1286 5081
intro 5082
mp 4923 5057 5083
intro 5084
dne 5085
intro 5086
intro 5087
gen 5088
gen 5089
gen 5090
gen 5091
mp 800 4922 5092
intro 5093
mp 765 1286 1286
intro 5095
intro 5096
mp 767 1286 5097
intro 5098
dne 5099
mp 493 5100 1286
= 445 127
imp 5102 89
imp 1028 5103
imp 5104 89
+ 4938 17
= 5106 364
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 1028 5111
imp 5112 89
imp 720 5108
imp 5114 89
* 364 127
+ 5116 1
= 5117 512
imp 5118 89
imp 4963 5119
imp 5120 89
= 5 17
imp 5122 89
imp 2278 5123
+ 721 5
= 5125 364
imp 5126 89
imp 511 5127
imp 5128 89
+ 5116 17
= 5130 512
imp 5131 89
imp 1126 5132
imp 5133 89
* 364 5
+ 5135 1
= 5136 512
imp 5137 89
imp 4963 5138
imp 5139 89
= 127 5
imp 5141 739
imp 5142 89
imp 5140 5143
imp 5134 5144
= 562 519
imp 5146 89
all 5147
imp 5148 89
* 512 364
+ 5150 112
= 5151 519
imp 5152 89
imp 5149 5153
imp 5154 89
= 7 519
imp 5156 89
all 5157
imp 5158 89
* 512 5
+ 5160 1
= 5161 519
imp 5162 89
imp 5159 5163
imp 5164 89
= 364 5
imp 2278 89
imp 5166 5167
imp 5168 89
imp 5165 5169
imp 5155 5170
all 5171
= 665 690
imp 5173 89
all 5174
imp 5175 89
* 519 512
+ 5177 17
= 5178 690
imp 5179 89
imp 5176 5180
imp 5181 89
= 7 690
imp 5183 89
all 5184
imp 5185 89
= 2205 690
imp 5187 89
imp 5186 5188
imp 5189 89
= 512 5
imp 5191 739
imp 5192 89
imp 5190 5193
imp 5182 5194
all 5195
all 5196
= 665 888
imp 5198 89
all 5199
imp 5200 89
+ 908 17
= 5202 888
imp 5203 89
imp 5201 5204
imp 5205 89
* 690 5
+ 5207 1
= 5208 888
imp 5209 89
imp 907 5210
imp 5211 89
imp 5212 741
imp 5206 5213
all 5214
all 5215
all 5216
= 722 865
imp 5218 89
imp 720 5219
imp 5220 89
= 732 865
imp 5222 89
imp 730 5223
imp 5224 89
imp 5225 741
imp 5221 5226
all 5227
all 5228
all 5229
all 5230
spec 748 364 1286
spec 5231 127 5232
spec 5217 112 5233
spec 5197 5 5234
spec 5172 1 5235
spec 5145 17 5236
mp 5129 5237 1286
mp 5115 5238 1286
mp 5122 1286 1286
intro 5240
intro 5241
mp 5124 5239 5242
intro 5243
dne 5244
subst 5121 5 17 5245 1286
intro 5246
mp 720 1286 1286
mp 5107 5248 1286
intro 5249
mp 5115 5247 5250
mp 726 1286 5251
intro 5252
gen 5253
mp 5109 1286 5254
intro 5255
dne 5256
intro 5257
mp 5110 1286 1286
intro 5259
intro 5260
mp 5112 1286 5261
intro 5262
dne 5263
mp 5110 5258 5264
intro 5265
mp 1028 1286 1286
intro 5267
intro 5268
mp 5112 1286 5269
intro 5270
dne 5271
mp 1028 5266 5272
intro 5273
= 5 127
imp 4471 5275
imp 359 5113
imp 5277 89
imp 5276 5278
mp 5277 1286 1286
intro 5280
intro 5281
mp 5279 1286 5282
intro 5283
dne 5284
mp 359 5285 1286
mp 5113 5274 5286
intro 5287
mp 758 1286 1286
intro 5289
intro 5290
mp 760 1286 5291
intro 5292
dne 5293
mp 758 5288 5294
intro 5295
mp 756 1286 1286
intro 5297
intro 5298
mp 760 1286 5299
intro 5300
dne 5301
mp 756 5296 5302
intro 5303
mp 761 5304 1286
mp 5105 1286 5305
intro 5306
gen 5307
mp 763 5101 5308
intro 5309
dne 5310
intro 5311
intro 5312
intro 5313
gen 5314
gen 5315
gen 5316
gen 5317
mp 794 5094 5318
intro 5319
= 364 193
imp 5321 89
all 5322
spec 337 127 1286
= 216 283
imp 5325 89
all 5326
imp 5327 89
= 216 561
imp 5329 89
all 5330
imp 5331 89
imp 1433 229
imp 5332 5333
imp 108 229
imp 225 5335
all 5336
spec 125 51 1286
spec 5337 168 5338
spec 5334 127 5339
imp 97 220
spec 175 0 1286
spec 5341 17 5342
mp 1383 5343 5039
mp 5328 5340 5344
intro 5248
intro 5346
mp 725 1286 5347
intro 5348
dne 5349
mp 720 5345 5350
mp 4957 5324 5351
= 127 17
imp 737 89
imp 5353 5354
imp 5355 89
= 562 6
imp 5357 89
all 5358
imp 5359 89
* 193 127
+ 5361 112
= 5362 512
imp 5363 89
imp 5360 5364
imp 5365 89
* 193 17
+ 5367 5
= 5368 512
imp 5369 89
imp 173 5370
imp 5371 89
= 1910 112
imp 5373 89
all 5374
imp 5375 89
= 1989 5
imp 5377 89
all 5378
imp 5379 89
= 364 1
imp 2253 5381
imp 5380 5382
spec 214 127 1286
spec 5383 17 5384
= 665 168
imp 5386 89
all 5387
imp 5388 89
* 6 112
+ 5390 17
= 5391 519
+ 58 127
= 5393 519
imp 5394 363
imp 5392 5395
imp 5389 5396
= 562 283
imp 5398 89
all 5399
imp 5400 89
* 168 5
+ 5402 112
= 5403 690
* 168 1
+ 5405 364
= 5406 690
imp 5407 204
imp 5404 5408
imp 5401 5409
all 5410
= 1566 561
imp 5412 89
all 5413
imp 5414 89
* 283 5
+ 5416 127
= 5417 888
= 587 888
imp 5419 204
imp 5418 5420
imp 5415 5421
all 5422
all 5423
= 569 865
= 572 865
imp 5426 204
imp 5425 5427
imp 567 5428
all 5429
all 5430
all 5431
= 569 872
= 572 872
imp 5434 204
imp 5433 5435
imp 567 5436
all 5437
all 5438
all 5439
all 5440
spec 581 512 1286
spec 5441 1 5442
spec 5432 5 5443
spec 5424 112 5444
spec 5411 17 5445
spec 5397 127 5446
mp 173 5447 1286
mp 5369 5448 1286
mp 5363 5449 1286
mp 5376 5385 5450
= 1566 168
imp 5452 89
all 5453
imp 5454 89
* 6 364
+ 5456 127
= 5457 519
+ 58 17
= 5459 519
imp 5460 2253
imp 5458 5461
imp 5455 5462
= 1740 283
imp 5464 89
all 5465
imp 5466 89
+ 5402 364
= 5468 690
+ 5405 112
= 5470 690
imp 5471 204
imp 5469 5472
imp 5467 5473
all 5474
= 1745 561
imp 5476 89
all 5477
imp 5478 89
+ 5416 512
= 5480 888
imp 5481 5420
imp 5479 5482
all 5483
all 5484
spec 5432 112 5443
spec 5485 5 5486
spec 5475 127 5487
spec 5463 17 5488
mp 5360 5489 1286
mp 5363 5490 1286
mp 5369 5491 1286
mp 1561 5451 5492
mp 5353 1286 5493
+ 5361 5
= 5362 5495
+ 1 127
= 5497 42
imp 5498 5353
+ 1 364
= 5500 13
imp 5501 5166
all 5502
spec 46 112 1286
spec 5503 5 5504
spec 5499 5361 5505
= 5457 1
= 519 1
= 5391 5459
refl 127
law 5510
subst 4976 127 17 5493 5511
refl 5368
law 5513
subst 5509 17 127 5512 5514
= 1 5391
subst 5516 5368 512 1286 5514
subst 5508 5368 5495 5515 5517
subst 5507 512 5495 5518 1286
mp 5496 5506 5519
mp 737 5494 5520
intro 5521
intro 5522
mp 5369 1286 1286
intro 5524
intro 5525
mp 5371 1286 5526
intro 5527
dne 5528
mp 5369 5523 5529
intro 5530
mp 173 1286 1286
intro 5532
intro 5533
mp 5371 1286 5534
intro 5535
dne 5536
mp 173 5531 5537
intro 5538
+ 3333 17
= 5540 519
imp 5541 89
imp 1423 5542
imp 5543 89
subst 5544 364 193 1286 1286
mp 5372 5539 5545
intro 5546
mp 5363 1286 1286
intro 5548
intro 5549
mp 5365 1286 5550
intro 5551
dne 5552
mp 5363 5547 5553
intro 5554
mp 5360 1286 1286
intro 5556
intro 5557
mp 5365 1286 5558
intro 5559
dne 5560
mp 5360 5555 5561
intro 5562
* 1 364
+ 5564 127
= 5565 519
imp 5566 89
imp 2045 5567
imp 5568 89
subst 5569 364 193 1286 1286
mp 5366 5563 5570
mp 5356 1286 5571
intro 5572
gen 5573
mp 5323 5352 5574
intro 5575
dne 5576
intro 5577
intro 5578
gen 5579
gen 5580
gen 5581
gen 5582
gen 5583
gen 5584
mp 749 5320 5585
intro 5586
imp 363 268
imp 229 5588
all 5589
+ 364 17
+ 5591 1
= 5592 5
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 5590 5597
imp 5598 89
imp 5599 89
imp 229 5600
imp 5601 89
imp 5602 89
all 5603
+ 512 112
+ 5605 1
= 5606 5
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 271 5611
imp 5612 89
imp 5613 89
imp 229 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
spec 281 113 1286
spec 5619 5 5620
* 563 5
s 5622
= 562 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 127
= 17 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
= 169 519
imp 5637 89
all 5638
imp 5639 89
imp 1317 325
imp 5640 5641
all 5642
all 5643
imp 5644 89
imp 5636 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 699 650
imp 683 5654
all 5655
all 5656
imp 5657 89
all 5658
imp 3648 268
imp 229 5660
all 5661
imp 1317 650
imp 5640 5663
all 5664
all 5665
imp 5666 89
all 5667
imp 5668 89
imp 5380 5669
imp 5662 5670
imp 229 5671
* 168 888
s 5673
= 7 5674
imp 5675 89
all 5676
imp 5677 89
* 1 5674
+ 5679 5
= 865 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5678 5685
imp 5686 89
imp 5687 650
imp 511 5688
all 5689
all 5690
imp 5691 89
all 5692
imp 5693 89
imp 2010 5694
imp 271 5695
imp 229 5696
all 5697
= 872 521
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 518 5703
imp 5704 89
imp 5705 650
imp 511 5706
all 5707
all 5708
imp 5709 89
all 5710
imp 5711 89
imp 2021 5712
imp 271 5713
imp 229 5714
all 5715
all 5716
spec 663 127 1286
spec 5717 112 5718
spec 5698 17 5719
spec 5672 1 5720
mp 229 5721 1286
mp 5590 5722 1286
= 1910 5591
imp 5724 89
all 5725
imp 5726 89
= 1989 5605
imp 5728 89
all 5729
imp 5730 89
imp 5610 5380
imp 5731 5732
= 1998 17
imp 5734 89
all 5735
imp 5736 89
imp 108 2010
imp 5737 5738
all 5739
+ 127 5
spec 125 127 1286
spec 5740 5741 5742
spec 5733 1 5743
= 5741 5741
spec 5725 5 1286
refl 5741
law 5747
mp 5745 5746 5748
intro 5749
mp 5727 5744 5750
mp 5596 5751 1286
mp 1918 5723 5752
* 1508 5
s 5754
= 1566 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 364
= 17 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
imp 5687 325
imp 925 5769
all 5770
all 5771
imp 5772 89
imp 5768 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
* 563 112
s 5782
= 562 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 127
= 5 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
= 127 1034
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 1032 5801
imp 5802 89
= 112 1034
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 1032 5808
imp 5809 89
imp 5803 5810
imp 5640 5811
all 5812
all 5813
imp 5814 89
imp 5796 5815
imp 5816 89
imp 5817 89
all 5818
imp 3648 416
imp 229 5820
all 5821
imp 2253 497
imp 229 5823
all 5824
* 1508 127
s 5826
= 169 5827
imp 5828 89
all 5829
imp 5830 89
* 1 5827
+ 5832 17
= 5 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5831 5838
imp 5839 89
= 364 521
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 518 5845
imp 5846 89
imp 5847 535
imp 925 5848
all 5849
all 5850
imp 5851 89
imp 5840 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 264 5857
imp 5825 5858
imp 493 5859
imp 264 368
imp 229 5861
all 5862
= 169 384
imp 5864 89
all 5865
imp 5866 89
* 1 384
+ 5868 17
= 5 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5867 5874
imp 5875 89
= 512 692
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 689 5881
imp 5882 89
= 112 692
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 689 5888
imp 5889 89
imp 5883 5890
imp 511 5891
all 5892
all 5893
imp 5894 89
imp 5876 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 363 5900
imp 5863 5901
imp 359 5902
all 5903
spec 551 1 1286
spec 550 5 5905
spec 5904 112 5906
spec 5860 17 5907
mp 225 5908 1286
mp 5822 5909 1286
= 5606 17
imp 5911 89
all 5912
imp 5913 89
= 113 5605
imp 5915 89
all 5916
imp 5917 89
+ 519 127
= 128 5919
imp 5920 89
all 5921
imp 5922 89
+ 5919 1
= 5924 5
imp 5925 89
all 5926
imp 5927 89
imp 5928 635
imp 5923 5929
spec 1921 5591 1922
spec 5930 5 5931
+ 17 364
= 5933 5591
spec 5916 364 1286
+ 1 112
= 113 5936
spec 15 17 1286
spec 5937 364 5938
mp 5934 5935 5939
intro 5940
mp 5918 5932 5941
mp 5914 5942 1286
mp 117 5910 5943
* 1603 5
s 5945
= 1740 5946
imp 5947 89
all 5948
imp 5949 89
* 1 5946
+ 5951 512
= 17 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5950 5957
imp 5958 89
imp 2809 325
imp 1968 5960
all 5961
all 5962
imp 5963 89
imp 5959 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
spec 5970 1 1286
imp 1317 5810
imp 5640 5974
all 5975
all 5976
imp 5977 89
imp 5796 5978
imp 5979 89
spec 5776 17 1286
mp 5796 1286 1286
= 364 1225
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 1224 5987
imp 5988 89
= 127 1225
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 1224 5994
imp 5995 89
imp 5989 5996
imp 5176 5997
= 364 692
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 689 6003
imp 6004 89
imp 5883 6005
imp 1968 6006
all 6007
spec 6008 5 1286
spec 5998 1 6009
mp 5640 6010 1286
imp 2563 5989
imp 5176 6012
imp 2809 5883
imp 1968 6014
all 6015
spec 6016 5 1286
spec 6013 1 6017
mp 5640 6018 1286
mp 1317 6019 1286
mp 5803 6011 6020
intro 6021
intro 6022
gen 6023
gen 6024
mp 5977 5982 6025
intro 6026
mp 5980 5981 6027
intro 6028
mp 5778 5973 6029
intro 6030
intro 6031
mp 5814 1286 1286
intro 6033
intro 6034
mp 5816 1286 6035
intro 6036
dne 6037
mp 5814 6032 6038
intro 6039
intro 5982
intro 6041
mp 5816 1286 6042
intro 6043
dne 6044
mp 5796 6040 6045
intro 6046
mp 5817 6047 1286
mp 5972 1286 6048
intro 6049
gen 6050
mp 5819 5944 6051
intro 6052
dne 6053
mp 5781 1286 6054
intro 6055
gen 6056
mp 5659 5753 6057
intro 6058
dne 6059
intro 6060
mp 5596 1286 1286
intro 6062
intro 6063
mp 5598 1286 6064
intro 6065
dne 6066
mp 5596 6061 6067
intro 6068
mp 5590 1286 1286
intro 6070
intro 6071
mp 5598 1286 6072
intro 6073
dne 6074
mp 5590 6069 6075
intro 6076
mp 5599 1286 1286
intro 6078
intro 6079
mp 5601 1286 6080
intro 6081
dne 6082
mp 5599 6077 6083
intro 6084
mp 229 1286 1286
intro 6086
intro 6087
mp 5601 1286 6088
intro 6089
dne 6090
mp 229 6085 6091
intro 6092
mp 5602 6093 1286
mp 5653 1286 6094
intro 6095
gen 6096
mp 5604 5621 6097
intro 6098
dne 6099
gen 6100
gen 6101
gen 6102
gen 6103
mp 716 5587 6104
intro 6105
imp 699 5810
imp 1028 6107
all 6108
all 6109
imp 6110 89
all 6111
imp 6112 89
imp 264 6113
all 6114
spec 6114 5 1286
mp 2165 6116 2202
intro 6117
imp 1371 6107
all 6119
all 6120
imp 6121 89
all 6122
imp 6123 89
imp 423 6124
imp 6114 6125
all 6126
imp 1399 651
all 6128
all 6129
imp 6130 89
all 6131
imp 6132 89
imp 1415 6133
ind 6114
= 0 318
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 307 6140
imp 6141 89
imp 1041 6142
imp 1399 6143
all 6144
all 6145
spec 6131 0 1286
mp 6146 6147 1449
intro 6148
intro 6149
mp 6134 6135 6150
mp 264 1286 1286
= 169 563
imp 6153 89
all 6154
imp 6155 89
imp 1317 535
imp 6156 6157
all 6158
all 6159
imp 6160 89
all 6161
imp 6162 89
imp 1232 89
all 6164
imp 699 89
all 6166
imp 6167 89
= 888 318
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 307 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
all 6178
spec 335 364 1286
spec 6179 127 6180
spec 6168 5 6181
= 169 1508
imp 6183 89
all 6184
imp 6185 89
imp 5687 5890
imp 6186 6187
all 6188
all 6189
imp 6190 89
all 6191
imp 6192 89
= 5 3483
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 3482 6198
imp 6199 89
imp 6005 5890
imp 683 6201
all 6202
all 6203
imp 6204 89
imp 6200 6205
imp 6206 89
imp 6207 89
all 6208
= 59 512
imp 6210 89
all 6211
imp 6212 89
imp 3648 6213
imp 229 6214
all 6215
= 169 2443
imp 6217 89
all 6218
imp 6219 89
+ 2448 17
= 5 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
= 512 1310
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 1308 6233
imp 6234 89
= 112 1310
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 1308 6240
imp 6241 89
imp 6235 6242
imp 5640 6243
all 6244
all 6245
imp 6246 89
imp 6228 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 3648 6252
imp 6216 6253
imp 4957 6254
= 216 512
imp 6256 89
all 6257
imp 6258 89
= 59 519
imp 6260 89
all 6261
imp 6262 89
imp 264 6263
imp 229 6264
all 6265
= 169 1143
imp 6267 89
all 6268
imp 6269 89
+ 1148 17
= 5 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6270 6276
imp 6277 89
= 519 5680
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 5678 6283
imp 6284 89
= 112 5680
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 5678 6290
imp 6291 89
imp 6285 6292
imp 511 6293
all 6294
all 6295
imp 6296 89
imp 6278 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 2253 6302
imp 6266 6303
imp 6259 6304
all 6305
= 690 521
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 518 6311
imp 6312 89
imp 6313 535
imp 511 6314
all 6315
all 6316
imp 6317 89
imp 507 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 264 6323
imp 500 6324
imp 493 6325
all 6326
all 6327
spec 551 5 1286
spec 6328 112 6329
spec 6306 17 6330
spec 6255 1 6331
mp 359 6332 1286
= 8 519
imp 6334 89
all 6335
imp 6336 89
imp 6337 6213
imp 229 6338
spec 6339 1 1286
mp 229 6340 1286
= 25 364
imp 6342 89
all 6343
imp 6344 89
imp 1918 108
imp 6345 6346
spec 124 112 3622
spec 6347 364 6348
mp 363 6349 1286
mp 2039 6350 1286
mp 2253 6341 6351
intro 6352
intro 6353
gen 6354
mp 371 6333 6355
= 1998 127
imp 6357 89
all 6358
imp 6359 89
= 25 690
imp 6361 89
all 6362
imp 6363 89
imp 2021 108
imp 6364 6365
spec 124 512 3622
spec 6366 112 6367
= 8 690
imp 6369 89
all 6370
imp 6371 89
imp 1337 6372
= 8 888
imp 6374 89
all 6375
imp 6376 89
imp 1317 6377
all 6378
= 865 318
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 307 6384
imp 6385 89
= 8 865
imp 6387 89
all 6388
imp 6389 89
imp 6386 6390
all 6391
all 6392
spec 556 512 1286
spec 6393 364 6394
spec 6379 17 6395
spec 6373 1 6396
mp 1232 6397 1286
mp 6337 6368 6398
mp 6360 6399 1286
mp 363 6356 6400
= 169 1603
imp 6402 89
all 6403
imp 6404 89
imp 2809 6242
imp 6405 6406
all 6407
all 6408
imp 6409 89
all 6410
imp 6411 89
spec 6410 1 1286
= 5 364
imp 6414 89
= 512 890
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 887 6420
imp 6421 89
= 127 890
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 887 6427
imp 6428 89
imp 6422 6429
imp 864 6430
= 364 5680
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 5678 6436
imp 6437 89
imp 6285 6438
imp 925 6439
all 6440
spec 6441 5 1286
spec 6431 1 6442
mp 683 6443 1286
imp 3787 6422
imp 864 6445
imp 1540 6285
imp 925 6447
all 6448
spec 6449 5 1286
spec 6446 1 6450
mp 683 6451 1286
mp 5687 6452 1286
mp 6005 6444 6453
intro 6454
= 25 512
imp 6456 89
all 6457
imp 6458 89
imp 739 1423
imp 121 6460
spec 210 5 1286
spec 6461 364 6462
= 665 6
imp 6464 89
all 6465
imp 6466 89
imp 6467 121
spec 252 5 1286
spec 6468 364 6469
mp 6186 6470 1286
mp 6459 6463 6471
mp 6415 6472 1286
mp 683 6455 6473
mp 5890 1286 6474
intro 6475
* 6 690
s 6477
= 169 6478
imp 6479 89
all 6480
imp 6481 89
* 1 6478
+ 6483 17
= 127 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6482 6489
imp 6490 89
subst 3163 5 364 1286 3199
= 7 3670
imp 6493 89
all 6494
imp 6495 89
+ 3675 5
= 865 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6496 6502
imp 6503 89
* 1603 690
s 6505
= 7 6506
imp 6507 89
all 6508
imp 6509 89
* 1 6506
+ 6511 5
= 127 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6510 6517
imp 6518 89
= 562 3670
imp 6520 89
all 6521
imp 6522 89
+ 3675 127
= 865 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6523 6529
imp 6530 89
* 1603 865
s 6532
= 1566 6533
imp 6534 89
all 6535
imp 6536 89
* 1 6533
+ 6538 364
= 872 6539
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 6537 6544
imp 6545 89
= 7 6533
imp 6547 89
all 6548
imp 6549 89
+ 6538 5
= 872 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 6550 6556
imp 6557 89
imp 6558 2040
imp 6546 6559
* 1635 872
s 6561
= 169 6562
imp 6563 89
all 6564
imp 6565 89
* 1 6562
+ 6567 17
= 944 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6566 6573
imp 6574 89
= 7 6562
imp 6576 89
all 6577
imp 6578 89
+ 6567 5
= 944 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6579 6585
imp 6586 89
imp 6587 104
imp 6575 6588
all 6589
spec 3880 364 3901
spec 6590 112 6591
spec 6560 1 6592
mp 6531 6593 1286
mp 6504 6594 1286
subst 6519 112 1 6595 1286
intro 6596
* 6 865
s 6598
= 169 6599
imp 6600 89
all 6601
imp 6602 89
* 1 6599
+ 6604 17
= 872 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6603 6610
imp 6611 89
refl 364
law 6613
subst 5006 364 5 6492 6614
subst 6612 5 364 6615 1286
mp 6504 6597 6616
subst 6491 364 5 6492 6617
mp 5890 1286 6618
intro 6619
mp 6415 6476 6620
intro 6621
dne 6622
intro 6623
intro 6624
gen 6625
gen 6626
mp 6190 6413 6627
intro 6628
intro 6629
mp 6204 1286 1286
intro 6631
intro 6632
mp 6206 1286 6633
intro 6634
dne 6635
mp 6204 6630 6636
intro 6637
mp 6200 1286 1286
intro 6639
intro 6640
mp 6206 1286 6641
intro 6642
dne 6643
mp 6200 6638 6644
intro 6645
mp 6207 6646 1286
mp 6412 1286 6647
intro 6648
gen 6649
mp 6209 6401 6650
intro 6651
dne 6652
mp 6193 1286 6653
intro 6654
gen 6655
mp 6165 6182 6656
intro 6657
dne 6658
mp 6163 1286 6659
intro 6660
gen 6661
mp 6112 6152 6662
intro 6663
dne 6664
intro 6665
mp 264 6666 3627
intro 6667
intro 6668
gen 6669
mp 6127 6151 6670
mp 6115 6118 6671
intro 6672
intro 6673
intro 6674
gen 6675
gen 6676
gen 6677
gen 6678
mp 664 6106 6679
intro 6680
+ 470 5
= 6682 364
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 616 6687
imp 6688 89
+ 470 17
= 6690 364
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 460 6695
imp 6696 89
= 665 847
imp 6698 89
all 6699
imp 6700 89
* 847 1
+ 6702 112
= 6703 512
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
+ 6702 5
= 6711 512
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 851 6716
imp 6717 89
imp 6718 738
imp 6710 6719
* 2443 1
+ 6721 17
= 6722 519
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6220 6727
imp 6728 89
+ 6721 5
= 6730 519
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 2447 6735
imp 6736 89
imp 6737 104
imp 6729 6738
all 6739
= 587 690
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 586 6745
imp 6746 89
= 289 690
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 287 6752
imp 6753 89
imp 6754 104
imp 6747 6755
all 6756
all 6757
spec 606 127 1286
spec 6758 302 6759
spec 6740 5 6760
spec 6720 1 6761
imp 860 6718
* 514 1
+ 6764 5
= 6765 519
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 518 6770
imp 6771 89
imp 528 6772
all 6773
= 690 318
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 307 6779
imp 6780 89
= 309 690
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 307 6786
imp 6787 89
imp 6781 6788
all 6789
all 6790
spec 611 127 1286
spec 6791 112 6792
spec 6774 17 6793
spec 6763 5 6794
mp 469 6795 1286
mp 6697 6762 6796
spec 6763 1 6794
mp 624 6798 1286
mp 6689 6797 6799
intro 6800
intro 6801
gen 6802
gen 6803
gen 6804
gen 6805
gen 6806
mp 631 6681 6807
intro 6808
mp 307 1286 1286
intro 6810
intro 6811
mp 324 1286 6812
intro 6813
dne 6814
mp 307 1286 6815
mp 322 1286 1286
intro 6817
intro 6818
mp 324 1286 6819
intro 6820
dne 6821
spec 6692 1 1286
* 428 5
+ 6824 17
= 6825 1
subst 4976 127 318 1286 5511
= 6825 42
= 470 461
spec 66 303 1286
spec 6829 1 6830
refl 309
law 6832
subst 6828 308 317 6831 6833
subst 6826 318 127 6827 6834
mp 310 6823 6835
intro 6836
mp 6694 1286 6837
intro 6838
gen 6839
mp 321 6822 6840
intro 6841
dne 6842
mp 313 6816 6843
intro 6844
intro 6845
gen 6846
gen 6847
gen 6848
gen 6849
mp 612 6809 6850
intro 6851
imp 573 89
all 6853
+ 568 17
= 569 6855
= 5497 5936
imp 6857 4414
spec 5503 17 5504
spec 6858 568 6859
* 563 17
+ 6861 127
= 6862 1
* 563 1
+ 6864 112
+ 6861 112
= 6865 6866
imp 264 738
imp 121 6868
spec 214 5 1286
spec 6869 1 6870
= 665 563
imp 6872 89
all 6873
imp 6874 89
+ 5622 112
= 6876 512
+ 6864 127
= 6878 512
imp 6879 204
imp 6877 6880
imp 2053 6881
= 1566 1603
imp 6883 89
all 6884
imp 6885 89
+ 5754 127
= 6887 519
* 1508 1
+ 6889 364
= 6890 519
imp 6891 204
imp 6888 6892
imp 6886 6893
all 6894
= 1740 1635
imp 6896 89
all 6897
imp 6898 89
+ 5945 364
= 6900 690
* 1603 1
+ 6902 17
= 6903 690
imp 6904 204
imp 6901 6905
imp 6899 6906
all 6907
all 6908
= 562 4261
imp 6910 89
all 6911
imp 6912 89
* 1635 5
+ 6914 112
= 6915 888
* 1635 1
+ 6917 17
= 6918 888
imp 6919 204
imp 6916 6920
imp 6913 6921
all 6922
all 6923
all 6924
all 5432
spec 581 364 1286
spec 6926 127 6927
spec 6925 17 6928
spec 6909 112 6929
spec 6895 1 6930
spec 6882 5 6931
mp 6875 6932 1286
mp 573 6933 1286
mp 570 6934 1286
mp 108 6871 6935
= 1566 1508
imp 6937 89
all 6938
imp 6939 89
= 6862 512
= 6865 512
imp 6942 264
imp 6941 6943
imp 6940 6944
= 1740 1603
imp 6946 89
all 6947
imp 6948 89
+ 5754 364
= 6950 519
+ 6889 127
= 6952 519
imp 6953 204
imp 6951 6954
imp 6949 6955
all 6956
= 1745 1635
imp 6958 89
all 6959
imp 6960 89
+ 5945 512
= 6962 690
imp 6963 6905
imp 6961 6964
all 6965
all 6966
spec 6925 112 6928
spec 6967 17 6968
spec 6957 5 6969
spec 6945 1 6970
mp 567 6971 1286
mp 570 6972 1286
mp 573 6973 1286
mp 204 6936 6974
subst 3163 5 1 6975 3199
subst 1066 1 5 6976 3819
refl 6855
law 6978
subst 6867 5 1 6977 6979
= 1 6876
refl 572
law 6982
subst 6981 572 364 1286 6983
subst 4416 572 6855 6980 6984
subst 6863 364 6855 6985 1286
mp 6856 6860 6986
mp 3950 1286 6987
intro 6988
gen 6989
mp 6854 1286 6990
intro 6991
dne 6992
mp 37 1286 6993
intro 6994
gen 6995
mp 590 1286 6996
intro 6997
dne 6998
intro 6999
mp 598 1286 1286
intro 7001
intro 7002
mp 600 1286 7003
intro 7004
dne 7005
mp 598 7000 7006
intro 7007
mp 287 1286 1286
intro 7009
intro 7010
mp 600 1286 7011
intro 7012
dne 7013
mp 287 7008 7014
intro 7015
mp 601 7016 1286
intro 7017
mp 591 1286 1286
intro 7019
intro 7020
mp 593 1286 7021
intro 7022
dne 7023
mp 591 7018 7024
intro 7025
mp 586 1286 1286
intro 7027
intro 7028
mp 593 1286 7029
intro 7030
dne 7031
mp 586 7026 7032
intro 7033
mp 594 7034 1286
intro 7035
intro 7036
gen 7037
gen 7038
gen 7039
gen 7040
mp 607 6852 7041
intro 7042
s 6862
+ 7044 1
= 7045 6862
imp 7046 89
all 7047
imp 7048 89
spec 181 569 1286
+ 6876 1
= 7051 6862
imp 7052 89
all 7053
imp 7054 89
= 7045 6876
imp 7056 89
all 7057
imp 7058 89
* 1508 112
+ 7060 364
s 7061
+ 7062 1
* 1508 17
+ 7064 127
= 7063 7065
imp 7066 89
all 7067
imp 7068 89
+ 7065 1
= 7070 5
imp 7071 89
all 7072
imp 7073 89
= 7063 5
imp 7075 89
all 7076
imp 7077 89
imp 7074 7078
imp 7069 7079
* 1603 127
+ 7081 512
s 7082
+ 7083 1
= 7084 17
imp 7085 89
all 7086
imp 7087 89
= 7084 5
imp 7089 89
all 7090
imp 7091 89
imp 108 7092
imp 7088 7093
all 7094
s 569
spec 125 7096 1286
spec 7095 572 7097
spec 7080 569 7098
+ 6861 563
+ 7100 1
= 7101 6876
imp 7102 89
all 7103
imp 7104 89
= 7045 7100
imp 7106 89
all 7107
imp 7108 89
+ 7060 1508
= 7063 7110
imp 7111 89
all 7112
imp 7113 89
+ 7110 1
= 7115 5
imp 7116 89
all 7117
imp 7118 89
imp 7119 7078
imp 7114 7120
+ 568 561
spec 7095 7122 7097
spec 7121 572 7123
+ 6861 561
+ 7125 1
= 7126 7100
imp 7127 89
all 7128
imp 7129 89
= 7045 7125
imp 7131 89
all 7132
imp 7133 89
+ 7060 563
= 7063 7135
imp 7136 89
all 7137
imp 7138 89
+ 7135 1
= 7140 5
imp 7141 89
all 7142
imp 7143 89
imp 7144 7078
imp 7139 7145
+ 568 283
spec 7095 7147 7097
spec 7146 7122 7148
= 7096 7147
= 7044 1
imp 7151 7078
spec 110 7096 1286
spec 7152 7147 7153
= 1 7125
addS 568 112
law 7156
refl 7147
law 7158
subst 7155 7147 7096 7157 7159
mp 7150 7154 7160
mp 7134 7149 7161
+ 6861 1
= 7163 6861
imp 7164 89
all 7165
imp 7166 89
+ 7060 1
= 7168 7060
imp 7169 89
all 7170
imp 7171 89
+ 7060 5
= 7140 7173
imp 7174 89
all 7175
imp 7176 89
imp 2045 7177
imp 7172 7178
+ 7081 1
= 7180 7081
imp 7181 89
all 7182
imp 7183 89
+ 7081 17
+ 7185 1
+ 7081 5
= 7186 7187
imp 7188 89
all 7189
imp 7190 89
imp 108 7191
imp 7184 7192
all 7193
* 1635 364
+ 7195 1
= 7196 112
imp 7197 89
all 7198
imp 7199 89
+ 7195 17
+ 7201 1
= 7202 135
imp 7203 89
all 7204
imp 7205 89
imp 108 7206
imp 7200 7207
all 7208
all 7209
spec 144 568 1286
spec 7210 568 7211
spec 7194 283 7212
spec 7179 561 7213
spec 92 568 1286
mp 7167 7214 7215
mp 567 7216 1286
mp 7130 7162 7217
mp 7109 7124 7218
+ 5622 1
= 7220 6876
imp 7221 89
all 7222
imp 7223 89
= 7101 5622
imp 7225 89
all 7226
imp 7227 89
= 7115 7064
imp 7229 89
all 7230
imp 7231 89
+ 7064 1
= 7233 5
imp 7234 89
all 7235
imp 7236 89
imp 7237 7119
imp 7232 7238
+ 7081 1603
+ 7240 1
= 7241 17
imp 7242 89
all 7243
imp 7244 89
= 7241 5
imp 7246 89
all 7247
imp 7248 89
imp 108 7249
imp 7245 7250
all 7251
spec 125 7122 1286
spec 7252 571 7253
spec 7239 572 7254
* 563 168
+ 7256 1
= 7257 5622
imp 7258 89
all 7259
imp 7260 89
= 7101 7256
imp 7262 89
all 7263
imp 7264 89
* 1508 283
= 7115 7266
imp 7267 89
all 7268
imp 7269 89
+ 7266 1
= 7271 5
imp 7272 89
all 7273
imp 7274 89
imp 7275 7119
imp 7270 7276
* 561 6
spec 7252 7278 7253
spec 7277 571 7279
= 7122 7278
= 7100 1
imp 7282 7119
spec 110 7122 1286
spec 7283 7278 7284
= 1 7256
mulS 561 5
law 7287
refl 7278
law 7289
subst 7286 7278 7122 7288 7290
mp 7281 7285 7291
mp 7265 7280 7292
= 1566 563
imp 7294 89
all 7295
imp 7296 89
= 1740 1508
imp 7298 89
all 7299
imp 7300 89
= 7271 5754
imp 7302 89
all 7303
imp 7304 89
imp 1423 7305
imp 7301 7306
= 1745 1603
imp 7308 89
all 7309
imp 7310 89
* 1603 17
+ 7312 1
= 7313 5945
imp 7314 89
all 7315
imp 7316 89
imp 108 7317
imp 7311 7318
all 7319
= 1798 112
imp 7321 89
all 7322
imp 7323 89
* 1635 17
+ 7325 1
= 7326 148
imp 7327 89
all 7328
imp 7329 89
imp 108 7330
imp 7324 7331
all 7332
all 7333
spec 157 561 1286
spec 7334 561 7335
spec 7320 6 7336
spec 7307 1 7337
spec 92 561 1286
mp 7297 7338 7339
mp 186 7340 1286
mp 7261 7293 7341
mp 7228 7255 7342
= 572 572
spec 7222 17 1286
mp 7344 7345 6983
intro 7346
mp 7224 7343 7347
mp 7105 7219 7348
mp 7059 7099 7349
= 572 569
= 6876 1
imp 7352 7074
spec 110 572 1286
spec 7353 569 7354
= 1 6862
refl 569
law 7357
subst 7356 569 364 1286 7358
subst 7352 364 569 7359 1286
mp 7351 7355 7360
mp 7055 7350 7361
mp 7049 7050 7362
intro 7363
imp 204 89
spec 559 1 1286
spec 558 5 7366
mp 7365 7367 1286
mp 186 7364 7368
intro 7369
dne 7370
intro 7371
intro 7372
intro 7373
gen 7374
gen 7375
gen 7376
gen 7377
gen 7378
gen 7379
mp 582 7043 7380
intro 7381
imp 1066 89
spec 210 1 1286
spec 209 5 7384
imp 272 264
spec 206 5 1286
spec 7386 1 7387
mp 200 7388 1286
mp 204 7385 7389
spec 2099 1 2100
subst 1066 1 5 1286 3819
mp 104 7391 7392
mp 108 1286 7393
intro 7394
mp 7383 7390 7395
intro 7396
gen 7397
gen 7398
mp 560 7382 7399
intro 7400
+ 5 317
= 7402 127
spec 6343 317 1286
* 5 428
+ 17 7405
= 7406 1
= 25 42
spec 15 5 1286
spec 7408 317 7409
subst 7407 318 127 6827 7410
mp 7403 7404 7411
intro 7412
mp 6345 1286 7413
intro 7414
gen 7415
mp 321 6822 7416
intro 7417
dne 7418
intro 7419
gen 7420
gen 7421
gen 7422
gen 7423
mp 557 7401 7424
intro 7425
s 5456
* 7427 1
* 847 17
s 7429
= 7428 7430
imp 7431 89
all 7432
imp 7433 89
imp 756 7434
all 7435
imp 7436 89
all 7437
imp 204 368
imp 229 7439
all 7440
* 6 512
s 7442
* 7443 1
* 1109 17
s 7445
= 7444 7446
imp 7447 89
all 7448
imp 7449 89
imp 423 7450
all 7451
imp 7452 89
all 7453
imp 7454 89
imp 7441 7455
imp 359 7456
spec 442 17 1286
spec 7457 5 7458
mp 493 7459 1286
mp 500 7460 1286
+ 852 112
= 5 7462
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
imp 6701 7467
imp 7468 89
imp 699 5890
imp 683 7470
all 7471
all 7472
imp 7473 89
imp 7469 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
s 6824
* 427 364
+ 7481 17
* 7480 7482
+ 364 7483
= 7484 462
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 460 7489
imp 7490 89
* 2443 112
s 7492
* 2442 519
+ 7494 127
* 7493 7495
+ 519 7496
= 7497 521
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 518 7502
imp 7503 89
imp 528 7504
imp 511 7505
all 7506
all 7507
imp 7508 89
imp 7491 7509
imp 7510 89
s 308
* 302 127
+ 7513 5
* 7512 7514
+ 127 7515
spec 7477 7516 1286
= 25 427
imp 7518 89
all 7519
imp 7520 89
imp 121 6467
spec 175 5 1286
spec 7522 302 7523
= 128 427
imp 7525 89
all 7526
imp 7527 89
imp 1918 121
imp 1561 7529
spec 2094 112 2095
spec 7530 302 7531
mp 1507 7532 1286
= 2125 427
imp 7534 89
all 7535
imp 7536 89
= 128 1093
imp 7538 89
all 7539
imp 7540 89
= 1910 816
imp 7542 89
all 7543
imp 7544 89
+ 816 1
= 7546 5
imp 7547 89
all 7548
imp 7549 89
imp 7550 1918
imp 7545 7551
= 1989 17
imp 7553 89
all 7554
imp 7555 89
imp 108 5380
imp 7556 7557
all 7558
spec 125 112 1286
spec 7559 1010 7560
spec 7552 302 7561
= 112 1010
imp 2040 1918
spec 110 112 1286
spec 7564 1010 7565
= 1 1093
spec 56 112 1286
refl 1010
law 7569
subst 7567 1010 112 7568 7570
mp 7563 7566 7571
mp 7541 7562 7572
= 7546 568
imp 7574 89
all 7575
imp 7576 89
imp 1918 7577
imp 5332 7578
= 216 563
imp 7580 89
all 7581
imp 7582 89
= 2068 5622
imp 7584 89
all 7585
imp 7586 89
imp 108 7587
imp 7583 7588
all 7589
spec 2196 168 2197
spec 7590 112 7591
spec 7579 112 7592
spec 220 17 1286
mp 5328 7593 7594
mp 3705 7595 3707
mp 7537 7573 7596
mp 7528 7533 7597
mp 7521 7524 7598
mp 460 1286 7599
* 1 7514
+ 7601 127
* 7602 303
+ 7603 5
= 7516 7604
spec 7486 7602 1286
s 470
* 7607 7482
+ 364 7608
* 1 7482
+ 7610 364
* 7611 428
+ 7612 17
= 7609 7613
s 6702
* 846 512
+ 7616 5
* 7615 7617
+ 512 7618
* 1 7617
+ 7620 512
* 7621 847
+ 7622 5
= 7619 7623
all 7624
s 6721
* 2442 17
+ 7627 5
* 7626 7628
+ 17 7629
* 1 7628
+ 7631 17
* 7632 2443
+ 7633 5
= 7630 7634
all 7635
all 7636
spec 455 302 1286
spec 7637 127 7638
spec 7625 5 7639
spec 7614 1 7640
mp 7605 7606 7641
intro 7642
mp 7488 7600 7643
intro 7644
mp 7491 1286 7645
= 6764 7496
imp 7647 89
all 7648
imp 7649 89
= 690 6271
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 6270 7655
imp 7656 89
* 1143 1
= 7658 5
imp 7659 89
all 7660
imp 7661 89
+ 690 5
= 7663 6271
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 6270 7668
imp 7669 89
imp 7662 7670
imp 7657 7671
+ 7616 112
* 7430 7673
* 561 690
s 7675
= 169 7676
imp 7677 89
all 7678
imp 7679 89
* 1 7676
+ 7681 17
= 888 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7680 7687
imp 7688 89
* 7676 1
= 7690 5
imp 7691 89
all 7692
imp 7693 89
+ 888 5
= 7695 7682
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7680 7700
imp 7701 89
imp 7694 7702
imp 7689 7703
all 7704
* 1128 1
= 7706 5
imp 7707 89
all 7708
imp 7709 89
+ 865 5
= 7711 1134
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 1132 7716
imp 7717 89
imp 7710 7718
imp 1141 7719
all 7720
all 7721
+ 872 5
= 7723 462
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 460 7728
imp 7729 89
imp 474 7730
imp 2574 7731
all 7732
all 7733
all 7734
spec 488 512 1286
spec 7735 364 7736
spec 7722 5 7737
spec 7705 1 7738
spec 7672 7674 7739
mp 528 7740 1286
= 6764 7493
imp 7742 89
all 7743
imp 7744 89
* 3685 127
s 7746
= 7658 7747
imp 7748 89
all 7749
imp 7750 89
* 7747 5
= 7658 7752
imp 7753 89
all 7754
imp 7755 89
imp 7751 7756
= 7690 17
imp 7758 89
all 7759
imp 7760 89
= 7690 69
imp 7762 89
all 7763
imp 7764 89
imp 7761 7765
all 7766
spec 249 7427 1286
spec 7767 7430 7768
spec 7757 7673 7769
* 6 519
s 7771
* 7772 1
= 7773 7747
imp 7774 89
all 7775
imp 7776 89
imp 4963 7777
spec 7778 5 1286
mp 511 7779 1286
mp 7745 7770 7780
mp 7650 7741 7781
intro 7782
intro 7783
gen 7784
gen 7785
mp 7508 7646 7786
intro 7787
mp 7511 7517 7788
intro 7789
mp 7479 1286 7790
intro 7791
gen 7792
mp 7438 7461 7793
intro 7794
dne 7795
intro 7796
intro 7797
intro 7798
gen 7799
gen 7800
gen 7801
gen 7802
mp 552 7426 7803
intro 7804
mp 460 1286 1286
intro 7806
intro 7807
mp 468 1286 7808
intro 7809
dne 7810
mp 460 1286 7811
mp 466 1286 1286
intro 7813
intro 7814
mp 468 1286 7815
intro 7816
dne 7817
+ 512 17
= 7819 7462
imp 7820 89
all 7821
imp 7822 89
= 6702 17
imp 7824 89
all 7825
+ 519 112
+ 2448 127
= 7827 7828
imp 7829 89
all 7830
imp 7831 89
* 8 847
+ 7833 112
= 7819 7834
spec 7830 8 1286
* 18 2443
+ 7837 127
= 5936 7838
* 5 847
+ 7840 112
= 1 519
refl 512
law 7843
subst 7842 512 7841 1286 7844
* 17 2443
+ 7846 127
+ 7847 1
= 7848 7838
* 2443 5
= 1 7850
refl 6702
law 7852
subst 7851 6702 17 1286 7853
subst 769 17 6702 7854 2355
+ 7847 7850
= 7856 1
* 127 364
* 1 7858
* 5 7858
* 5 364
+ 7861 112
+ 7860 7862
+ 5 7863
+ 5564 7864
+ 7859 7865
+ 1 7866
= 1 7838
= 7838 1
+ 7860 7861
+ 5 7870
+ 5564 7871
+ 7859 7872
+ 1 7873
+ 7874 112
* 364 512
* 5 7876
* 5 512
* 17 7876
* 17 512
+ 7879 7880
+ 17 7881
+ 7878 7882
+ 7877 7883
+ 5 7884
+ 7885 127
= 7886 1
+ 7873 112
+ 1 7888
+ 7884 127
+ 5 7890
= 7891 8
= 7890 1
+ 7872 112
+ 7859 7894
+ 7883 127
+ 7877 7896
+ 7877 1
= 7897 7898
= 7896 1
+ 7871 112
+ 5564 7901
+ 7882 127
+ 7878 7903
+ 7878 1
= 7904 7905
= 7903 1
+ 7870 112
+ 5 7908
+ 7881 127
+ 17 7910
= 7911 25
+ 7881 1
+ 7880 1
+ 7879 7914
= 7913 7915
* 512 519
* 112 7917
+ 7918 5
+ 7919 1
+ 7918 8
= 7920 7921
all 7922
spec 23 7860 1286
spec 7923 7861 7924
spec 7916 112 7925
refl 7909
law 7927
subst 7912 7908 7863 7926 7928
+ 7882 1
+ 17 7913
= 7930 7931
= 159 3220
all 7933
spec 23 5 1286
spec 7934 7870 7935
spec 7932 112 7936
subst 7907 7909 7864 7929 7937
refl 7902
law 7939
subst 7906 7901 7864 7938 7940
+ 7883 1
+ 7878 7930
= 7942 7943
* 17 519
+ 7945 5
+ 7946 1
+ 7945 8
= 7947 7948
all 7949
spec 23 5564 1286
spec 7950 7871 7951
spec 7944 112 7952
subst 7900 7902 7865 7941 7953
refl 7895
law 7955
subst 7899 7894 7865 7954 7956
+ 7884 1
+ 7877 7942
= 7958 7959
* 17 7917
+ 7961 5
+ 7962 1
+ 7961 8
= 7963 7964
all 7965
spec 23 7859 1286
spec 7966 7872 7967
spec 7960 112 7968
subst 7893 7895 7866 7957 7969
refl 7889
law 7971
subst 7892 7888 7866 7970 7972
+ 7885 1
+ 5 7958
= 7974 7975
spec 22 7873 3235
spec 7976 112 7977
subst 7887 7889 7867 7973 7978
= 7838 5497
= 7837 1
+ 7858 364
+ 51 7982
* 13 7983
+ 5 17
+ 7876 512
+ 51 7986
* 7985 7987
= 7988 1
+ 7859 5564
+ 1 7990
+ 7991 7871
+ 7877 7878
+ 5 7993
+ 7994 7882
= 7995 1
+ 7990 7871
+ 1 7997
+ 7993 7882
+ 5 7999
= 8000 8
+ 7993 1
+ 7877 7905
= 8002 8003
spec 7966 5564 7967
spec 8004 7871 8005
refl 7998
law 8007
subst 8001 7997 7873 8006 8008
+ 7994 1
+ 5 8002
= 8010 8011
spec 22 7990 3235
spec 8012 7871 8013
subst 7996 7998 7874 8009 8014
* 1 7983
* 5 7983
+ 8016 8017
* 5 7987
* 17 7987
+ 8019 8020
= 8021 1
+ 7991 8017
+ 7994 8020
= 8024 8010
= 8020 1
* 5 51
* 5 7982
+ 8027 8028
* 17 51
* 17 7986
+ 8030 8031
= 8032 1
+ 5 8028
+ 17 8031
= 8035 25
+ 7876 1
* 17 8037
+ 7879 70
= 8038 8039
* 112 8
+ 148 238
= 8041 8042
all 8043
spec 74 5 1286
spec 8044 7858 8045
spec 8040 364 8046
refl 8034
law 8048
subst 8036 8028 7870 8047 8049
+ 1 8031
= 8032 8051
spec 53 5 1286
refl 8029
law 8054
subst 8052 8027 5 8053 8055
subst 8033 8034 7871 8050 8056
* 17 216
+ 8030 70
= 8058 8059
spec 8044 51 8045
spec 8060 7982 8061
subst 8026 8029 7871 8057 8062
refl 8023
law 8064
subst 8025 8017 7871 8063 8065
+ 1 8020
= 8021 8067
= 8019 1
* 1 7982
+ 52 8070
* 5 7986
+ 8027 8072
= 8073 1
+ 1 8070
+ 5 8072
= 8076 8
* 5 8037
+ 7877 59
= 8078 8079
spec 74 1 1286
spec 73 7858 8081
spec 8080 364 8082
refl 8075
law 8084
subst 8077 8070 7990 8083 8085
+ 1 8072
= 8073 8087
spec 53 1 1286
refl 8071
law 8090
subst 8088 52 1 8089 8091
subst 8074 8075 7991 8086 8092
* 5 216
+ 8027 59
= 8094 8095
spec 73 51 8081
spec 8096 7982 8097
subst 8069 8071 7991 8093 8098
refl 8018
law 8100
subst 8068 8016 7991 8099 8101
subst 8022 8023 7992 8066 8102
* 7985 1
+ 59 70
= 8104 8105
spec 80 1 1286
spec 79 5 8107
spec 8106 7983 8108
subst 7989 8018 7992 8103 8109
subst 7989 7992 7874 8015 8110
* 13 847
* 7985 2443
= 8113 8104
= 2443 1
+ 7982 51
+ 7986 51
= 8117 1
+ 51 364
+ 7858 8119
+ 7876 216
+ 51 8037
= 8121 8122
+ 7917 8
+ 7917 1
+ 5 8125
= 8124 8126
all 8127
spec 34 7858 1286
spec 8128 51 8129
spec 8123 364 8130
+ 364 51
+ 7858 8132
+ 512 51
+ 7876 8134
= 8135 8037
+ 1 512
= 1989 8137
spec 15 364 1286
spec 8138 51 8139
refl 8133
law 8141
subst 8136 8132 8119 8140 8142
+ 7986 1
+ 7876 1989
= 8144 8145
+ 7917 5
+ 8147 1
= 8148 8124
all 8149
spec 23 7858 1286
spec 8150 364 8151
spec 8146 51 8152
subst 8118 8133 8120 8143 8153
subst 8118 8120 7983 8131 8154
s 7982
= 1 8117
+ 7982 0
s 8158
+ 7986 0
s 8160
= 8161 193
add0 7982
law 8163
refl 8159
law 8165
subst 8162 8158 7982 8164 8166
addS 7982 0
law 8168
subst 8118 8159 8156 8167 8169
refl 8116
law 8171
subst 8157 8116 8156 8170 8172
= 2443 193
= 2442 1
+ 51 127
* 8176 364
* 8119 512
= 8178 1
+ 364 7858
spec 8138 7858 8139
+ 816 7858
+ 1078 7876
+ 1 7876
= 8183 8184
spec 56 364 1286
refl 8182
law 8187
subst 8185 816 364 8186 8188
* 8119 1
+ 55 4978
= 8190 8191
spec 3289 127 3290
spec 8192 364 8193
subst 8179 8182 8180 8189 8194
subst 8179 8180 7982 8181 8195
* 1 512
= 2442 8197
= 563 1
+ 127 51
= 1910 5500
spec 15 127 1286
spec 8201 51 8202
= 1 8132
= 8132 1
+ 127 0
s 8206
+ 364 0
s 8208
= 8209 193
add0 127
law 8211
refl 8207
law 8213
subst 8210 8206 127 8212 8214
addS 127 0
law 8216
subst 8205 8207 561 8215 8217
refl 8200
law 8219
subst 8204 8200 561 8218 8220
subst 8199 8200 8176 8203 8221
refl 846
law 8223
subst 8198 561 8176 8222 8224
subst 8175 8177 7982 8196 8225
refl 847
law 8227
subst 8174 846 7982 8226 8228
subst 8115 8156 8116 8173 8229
subst 8115 8116 7983 8155 8230
refl 8112
law 8232
subst 8114 847 7983 8231 8233
= 7837 2448
spec 7408 1 7409
refl 7833
law 8237
subst 8235 8 13 8236 8238
subst 7981 8112 7984 8234 8239
subst 7981 7984 7874 8111 8240
refl 7834
law 8242
subst 7980 7833 7874 8241 8243
subst 7869 7875 7867 7979 8244
subst 7868 7834 7867 8245 8243
+ 7864 7991
+ 7880 127
+ 7879 8248
+ 17 8249
+ 8250 7994
= 8251 1
+ 5564 7863
+ 7859 8253
+ 1 8254
+ 5 8255
+ 7878 8249
+ 7877 8257
+ 5 8258
+ 17 8259
= 8260 1
+ 5 8254
+ 1 8262
+ 17 8258
+ 5 8264
= 8265 8
= 8264 1
+ 5 8253
+ 7859 8268
+ 17 8257
+ 7877 8270
= 8271 7898
+ 17 7905
+ 7878 25
= 8273 8274
all 3222
spec 34 5 1286
spec 8276 5564 8277
spec 8275 7863 8278
refl 8269
law 8280
subst 8272 8268 7865 8279 8281
+ 17 7898
+ 7877 25
= 8283 8284
spec 8276 7859 8277
spec 8285 8253 8286
subst 8267 8269 7866 8282 8287
refl 8263
law 8289
subst 8266 8262 7866 8288 8290
spec 8276 1 8277
spec 32 8254 8292
subst 8261 8263 7867 8291 8293
+ 7863 7991
+ 5 8295
+ 8249 7994
+ 17 8297
= 8298 25
= 8297 1
+ 5564 7862
+ 7859 8301
+ 1 8302
+ 7860 8303
+ 7878 8248
+ 7877 8305
+ 5 8306
+ 7879 8307
= 8308 1
+ 7860 8302
+ 1 8310
+ 7879 8306
+ 5 8312
= 8313 8
= 8312 1
+ 7860 8301
+ 7859 8316
+ 7879 8305
+ 7877 8318
= 8319 7898
+ 7879 7905
+ 7879 1
+ 7878 8322
= 8321 8323
+ 7918 1
+ 5 8325
= 7921 8326
all 8327
spec 34 7860 1286
spec 8328 5564 8329
spec 8324 7862 8330
refl 8317
law 8332
subst 8320 8316 8253 8331 8333
+ 7879 7898
+ 7877 8322
= 8335 8336
spec 8328 7859 8329
spec 8337 8301 8338
subst 8315 8317 8254 8334 8339
refl 8311
law 8341
subst 8314 8310 8254 8340 8342
+ 7879 8
+ 5 8322
= 8344 8345
spec 8328 1 8329
spec 8346 8302 8347
subst 8309 8311 8255 8343 8348
+ 7862 7991
+ 7860 8350
+ 8248 7994
+ 7879 8352
= 8353 8322
= 8352 1
+ 5564 112
+ 7859 8356
+ 1 8357
+ 7861 8358
+ 7878 127
+ 7877 8360
+ 5 8361
+ 7880 8362
= 8363 1
+ 7861 8357
+ 1 8365
+ 7880 8361
+ 5 8367
= 8368 8
= 8367 1
+ 7861 8356
+ 7859 8371
+ 7880 8360
+ 7877 8373
= 8374 7898
+ 7880 7905
+ 7878 7914
= 8376 8377
* 112 519
+ 8379 8
+ 8379 1
+ 5 8381
= 8380 8382
all 8383
spec 34 7861 1286
spec 8384 5564 8385
spec 8378 112 8386
refl 8372
law 8388
subst 8375 8371 8301 8387 8389
+ 7880 7898
+ 7877 7914
= 8391 8392
spec 8384 7859 8385
spec 8393 8356 8394
subst 8370 8372 8302 8390 8395
refl 8366
law 8397
subst 8369 8365 8302 8396 8398
+ 7880 8
+ 5 7914
= 8400 8401
spec 8384 1 8385
spec 8402 8357 8403
subst 8364 8366 8303 8399 8404
+ 112 7991
+ 7861 8406
+ 127 7994
+ 7880 8408
= 8409 7914
= 8408 1
+ 112 7990
+ 1 8412
+ 127 7993
+ 5 8414
= 8415 8
= 8414 1
+ 112 5564
+ 7859 8418
+ 127 7878
+ 7877 8420
= 8421 7898
= 128 5497
spec 15 112 1286
spec 8423 5564 8424
refl 8419
law 8426
subst 8422 8418 8356 8425 8427
+ 127 7898
+ 7877 128
= 8429 8430
+ 364 8
+ 5 1910
= 8432 8433
all 8434
spec 34 112 1286
spec 8435 7859 8436
spec 8431 5564 8437
subst 8417 8419 8357 8428 8438
refl 8413
law 8440
subst 8416 8412 8357 8439 8441
spec 8435 1 8436
spec 3225 7990 8443
subst 8411 8413 8358 8442 8444
refl 8407
law 8446
subst 8410 8406 8358 8445 8447
+ 8248 1
+ 7880 128
= 8449 8450
+ 8379 5
+ 8452 1
= 8453 8380
all 8454
spec 23 7861 1286
spec 8455 112 8456
spec 8451 7991 8457
subst 8355 8407 8359 8448 8458
subst 8355 8359 8303 8405 8459
refl 8351
law 8461
subst 8354 8350 8303 8460 8462
+ 8249 1
+ 7879 8449
= 8464 8465
spec 7923 7862 7924
spec 8466 7991 8467
subst 8300 8351 8304 8463 8468
subst 8300 8304 8255 8349 8469
refl 8296
law 8471
subst 8299 8295 8255 8470 8472
+ 8250 1
+ 17 8464
= 8474 8475
spec 7934 7863 7935
spec 8476 7991 8477
subst 8252 8296 8256 8473 8478
subst 8252 8256 7867 8294 8479
+ 7864 6702
+ 8250 7850
= 8482 8474
= 7850 1
* 7983 1
* 7987 5
= 8486 1
* 7982 1
+ 55 8488
* 7986 5
+ 1042 8490
= 8491 1
+ 1 8488
+ 5 8490
= 8494 8
= 8490 1
* 7858 1
+ 8497 4978
* 7876 5
+ 8499 5160
= 8500 1
+ 7859 4978
+ 7877 5160
= 8503 7898
* 512 1
= 8505 8197
spec 66 364 1286
spec 8506 1 8507
refl 8502
law 8509
subst 8504 4978 5564 8508 8510
+ 1 5160
= 8500 8512
= 8499 1
* 127 5564
* 364 7878
= 8516 1
* 1 127
* 8518 364
* 7861 1
* 5 4978
= 8520 8521
spec 86 1 1286
spec 85 127 8523
spec 8522 364 8524
* 4938 364
* 5135 512
= 8527 8197
= 4978 5564
spec 66 127 1286
spec 8529 1 8530
refl 8526
law 8532
subst 8528 4938 8518 8531 8533
= 1 8527
* 5135 1
* 364 59
= 8536 8537
* 5160 1
* 512 59
= 8539 8540
all 8541
spec 86 127 1286
spec 8542 1 8543
spec 8538 364 8544
subst 8535 8526 8515 8545 8533
subst 8517 8526 8519 8534 8546
subst 8517 8519 7859 8525 8547
* 127 4978
* 364 5160
= 8550 4978
refl 8549
law 8552
subst 8551 4978 5564 8508 8553
* 7876 1
* 364 8505
= 8555 8556
spec 8542 364 8543
spec 8557 1 8558
subst 8514 8549 8515 8554 8559
subst 8514 8515 7859 8548 8560
refl 8498
law 8562
subst 8513 8497 7859 8561 8563
subst 8501 8502 7990 8511 8564
* 7986 1
+ 8555 8505
= 8566 8567
* 8147 1
* 7917 1
+ 8570 59
= 8569 8571
all 8572
spec 80 7858 1286
spec 8573 364 8574
spec 8568 1 8575
subst 8496 8498 7990 8565 8576
refl 8493
law 8578
subst 8495 8488 7990 8577 8579
+ 1 8490
= 8491 8581
refl 8489
law 8583
subst 8582 55 1 3260 8584
subst 8492 8493 7991 8580 8585
* 7987 1
+ 55 8566
= 8587 8588
spec 3289 7982 3290
spec 8589 1 8590
subst 8487 8489 7991 8586 8591
= 7850 64
subst 8593 847 7983 8231 7853
subst 8484 8485 7991 8592 8594
refl 8481
law 8596
subst 8483 6702 7991 8595 8597
+ 1 7850
= 7856 8599
= 7847 1
= 7847 5497
= 7846 1
= 7846 70
refl 7840
law 8605
subst 8604 847 7983 8231 8606
subst 8603 8017 7871 8063 8607
refl 7841
law 8609
subst 8602 7840 7871 8608 8610
subst 8601 7901 7864 7938 8611
+ 7841 6702
refl 8613
law 8614
subst 8600 7841 7864 8612 8615
subst 7857 8481 8247 8598 8616
subst 7857 8247 7867 8480 8617
subst 7857 7867 7834 8246 8618
subst 7849 6702 17 7855 8619
subst 7839 7841 512 7845 8620
mp 7835 7836 8621
intro 8622
mp 7832 1286 8623
intro 8624
gen 8625
mp 7826 1286 8626
intro 8627
dne 8628
mp 7823 1286 8629
intro 8630
gen 8631
mp 465 7818 8632
intro 8633
dne 8634
mp 479 7812 8635
intro 8636
intro 8637
intro 8638
gen 8639
gen 8640
gen 8641
gen 8642
gen 8643
mp 489 7805 8644
intro 8645
* 666 722
+ 112 8647
= 8648 1
* 5 112
* 1 8650
* 17 112
* 1 8652
* 112 112
* 17 8654
* 1 8655
+ 17 8652
+ 5 8657
+ 8656 8658
+ 8653 8659
+ 8651 8660
+ 64 8661
* 5 722
+ 8663 112
* 8664 561
+ 8665 17
= 1 8666
= 8666 1
+ 8656 8657
+ 8653 8669
+ 8651 8670
+ 64 8671
+ 8672 5
* 5 17
* 17 127
* 5 8675
* 112 127
* 5 8677
* 127 127
* 112 8679
* 5 8680
+ 112 8677
+ 8681 8682
+ 8678 8683
+ 8676 8684
+ 8674 8685
+ 8686 17
= 8687 1
+ 8671 5
+ 64 8689
+ 8685 17
+ 8674 8691
+ 8674 1
= 8692 8693
= 8691 1
+ 8670 5
+ 8651 8696
+ 8684 17
+ 8676 8698
+ 8676 1
= 8699 8700
= 8698 1
+ 8669 5
+ 8653 8703
+ 8683 17
+ 8678 8705
+ 8678 1
= 8706 8707
= 8705 1
+ 8657 5
+ 8656 8710
+ 8682 17
+ 8681 8712
+ 8681 1
= 8713 8714
= 8712 1
+ 5 8652
+ 17 8717
+ 112 25
+ 17 113
= 8719 8720
spec 3226 5 3227
spec 8721 8652 8722
+ 8652 5
+ 17 8724
+ 8677 17
+ 112 8726
= 8727 113
+ 8677 1
+ 1 8677
= 8729 8730
spec 15 8652 1286
spec 8731 5 8732
refl 8725
law 8734
subst 8728 8724 8717 8733 8735
+ 8682 1
+ 112 8729
= 8737 8738
+ 5741 1
= 8740 3223
all 8741
spec 23 17 1286
spec 8742 8652 8743
spec 8739 5 8744
subst 8716 8725 8718 8736 8745
subst 8716 8718 8658 8723 8746
refl 8711
law 8748
subst 8715 8710 8658 8747 8749
+ 8683 1
+ 8681 8737
= 8751 8752
* 364 364
* 127 8754
* 17 8755
+ 8756 5
+ 8757 1
+ 8756 8
= 8758 8759
all 8760
spec 23 8656 1286
spec 8761 8657 8762
spec 8753 5 8763
subst 8709 8711 8659 8750 8764
refl 8704
law 8766
subst 8708 8703 8659 8765 8767
+ 8684 1
+ 8678 8751
= 8769 8770
* 17 7858
+ 8772 5
+ 8773 1
+ 8772 8
= 8774 8775
all 8776
spec 23 8653 1286
spec 8777 8669 8778
spec 8771 5 8779
subst 8702 8704 8660 8768 8780
refl 8697
law 8782
subst 8701 8696 8660 8781 8783
+ 8685 1
+ 8676 8769
= 8785 8786
* 112 364
* 17 8788
+ 8789 5
+ 8790 1
+ 8789 8
= 8791 8792
all 8793
spec 23 8651 1286
spec 8794 8670 8795
spec 8787 5 8796
subst 8695 8697 8661 8784 8797
refl 8690
law 8799
subst 8694 8689 8661 8798 8800
+ 8686 1
+ 8674 8785
= 8802 8803
+ 8724 1
+ 8652 8
= 8805 8806
all 8807
spec 23 64 1286
spec 8808 8671 8809
spec 8804 5 8810
subst 8688 8690 8662 8801 8811
= 8666 42
= 8665 1
+ 8653 17
+ 64 8815
+ 51 112
* 8816 8817
+ 8678 112
+ 8674 8819
* 8820 8176
= 8821 1
+ 64 8651
+ 8823 8670
+ 8674 8676
+ 8825 1
+ 8674 8700
= 8826 8827
spec 8808 8651 8809
spec 8828 8670 8829
* 64 8817
* 8815 8817
+ 8831 8832
* 8674 8176
* 8819 8176
+ 8834 8835
= 8836 1
+ 8823 8832
+ 8825 8835
= 8839 8826
= 8835 1
+ 8653 8656
+ 8842 8657
+ 8678 8681
+ 8844 1
+ 8678 8714
= 8845 8846
spec 8777 8656 8778
spec 8847 8657 8848
* 8653 8817
* 17 8817
+ 8850 8851
* 8678 8176
* 112 8176
+ 8853 8854
= 8855 1
+ 8842 8851
+ 8844 8854
= 8858 8845
= 8854 1
+ 8030 8652
* 112 51
+ 8862 8677
= 8863 8730
spec 53 17 1286
refl 8861
law 8866
subst 8864 8030 17 8865 8867
* 112 216
+ 8862 238
= 8869 8870
* 127 8
+ 731 4938
= 8872 8873
all 8874
spec 74 17 1286
spec 8875 51 8876
spec 8871 112 8877
subst 8860 8861 8657 8868 8878
refl 8857
law 8880
subst 8859 8851 8657 8879 8881
+ 1 8854
= 8855 8883
= 8853 1
* 8653 51
* 8653 112
+ 8886 8887
* 8678 51
* 8678 127
+ 8889 8890
= 8891 1
+ 8653 8887
+ 8678 8890
= 8894 8707
= 8890 1
* 8652 112
* 1 8897
* 8677 127
* 5 8899
= 8900 59
* 8677 1
* 112 4938
= 8902 8903
* 731 1
* 127 59
= 8905 8906
all 8907
spec 86 17 1286
spec 8908 112 8909
spec 8904 112 8910
refl 8898
law 8912
subst 8901 8897 8655 8911 8913
* 8678 1
* 5 8902
= 8915 8916
spec 85 8652 8523
spec 8917 112 8918
subst 8896 8898 8656 8914 8919
refl 8893
law 8921
subst 8895 8887 8656 8920 8922
+ 1 8890
= 8891 8924
spec 53 8653 1286
refl 8888
law 8927
subst 8925 8886 8653 8926 8928
subst 8892 8893 8842 8923 8929
* 8678 216
+ 8889 8915
= 8931 8932
* 8772 8
* 8772 5
* 8772 1
+ 8935 8936
= 8934 8937
all 8938
spec 74 8653 1286
spec 8939 51 8940
spec 8933 112 8941
subst 8885 8888 8842 8930 8942
refl 8852
law 8944
subst 8884 8850 8842 8943 8945
subst 8856 8857 8843 8882 8946
* 8819 1
+ 8915 238
= 8948 8949
* 8773 1
+ 8936 59
= 8951 8952
all 8953
spec 80 8653 1286
spec 8954 17 8955
spec 8950 8817 8956
subst 8841 8852 8843 8947 8957
subst 8841 8843 8670 8849 8958
refl 8838
law 8960
subst 8840 8832 8670 8959 8961
+ 1 8835
= 8836 8963
= 8834 1
* 64 51
* 64 112
+ 8966 8967
* 8674 51
* 8674 127
+ 8969 8970
= 8971 1
+ 64 8967
+ 8674 8970
= 8974 8693
* 8674 1
* 5 70
= 8976 8977
spec 85 5 8523
spec 8978 112 8979
refl 8973
law 8981
subst 8975 8967 8651 8980 8982
+ 1 8970
= 8971 8984
spec 53 64 1286
refl 8968
law 8987
subst 8985 8966 64 8986 8988
subst 8972 8973 8823 8983 8989
* 8674 216
+ 8969 8976
= 8991 8992
* 8652 8
* 8652 5
* 8652 1
+ 8995 8996
= 8994 8997
all 8998
spec 74 64 1286
spec 8999 51 9000
spec 8993 112 9001
subst 8965 8968 8823 8990 9002
refl 8833
law 9004
subst 8964 8831 8823 9003 9005
subst 8837 8838 8824 8962 9006
* 8820 1
+ 8976 8948
= 9008 9009
* 8724 1
+ 8996 59
= 9011 9012
all 9013
spec 80 64 1286
spec 9014 8815 9015
spec 9010 8817 9016
subst 8822 8833 8824 9007 9017
subst 8822 8824 8672 8830 9018
* 8816 283
* 8820 561
= 9021 9008
= 561 1
+ 112 51
spec 8423 51 8424
= 1 8200
= 8200 1
+ 112 0
s 9028
= 8207 193
add0 112
law 9031
refl 9029
law 9033
subst 9030 9028 112 9032 9034
addS 112 0
law 9036
subst 9027 9029 283 9035 9037
refl 9024
law 9039
subst 9026 9024 283 9038 9040
subst 9023 9024 8817 9025 9041
refl 9020
law 9043
subst 9022 283 8817 9042 9044
* 1 561
= 8665 9046
= 8664 1
+ 64 8653
+ 9049 17
+ 8674 8678
+ 9051 1
+ 8674 8707
= 9052 9053
spec 8808 8653 8809
spec 9054 17 9055
= 8664 5936
= 8663 1
* 1 8717
* 5 25
+ 8674 59
= 9060 9061
spec 73 5 8081
spec 9062 8652 9063
= 8663 59
= 722 1
= 722 42
= 4938 8518
spec 66 112 1286
spec 9068 17 9069
refl 445
law 9071
subst 9067 348 8652 9070 9072
subst 9066 8724 8717 8733 9073
refl 448
law 9075
subst 9065 445 8717 9074 9076
subst 9058 9059 9049 9064 9077
refl 449
law 9079
subst 9057 448 9049 9078 9080
subst 9048 9050 8816 9056 9081
refl 450
law 9083
subst 9047 449 8816 9082 9084
subst 8814 9020 8818 9045 9085
subst 8814 8818 8672 9019 9086
refl 451
law 9088
subst 8813 450 8672 9087 9089
subst 8668 8673 8662 8812 9090
subst 8667 451 8662 9091 9089
+ 8656 8717
+ 8653 9093
+ 8651 9094
+ 64 9095
+ 17 9096
+ 17 8677
+ 8681 9098
+ 8678 9099
+ 8676 9100
+ 8674 9101
+ 112 9102
= 9103 1
+ 17 9095
+ 64 9105
+ 112 9101
+ 8674 9107
= 9108 8693
= 9107 1
+ 17 9094
+ 8651 9111
+ 112 9100
+ 8676 9113
= 9114 8700
= 9113 1
+ 17 9093
+ 8653 9117
+ 112 9099
+ 8678 9119
= 9120 8707
= 9119 1
+ 8656 8718
+ 112 9098
+ 8681 9124
= 9125 8714
refl 9123
law 9127
subst 9126 8718 8658 8723 9128
+ 112 8714
+ 8681 113
= 9130 9131
spec 3226 8656 3227
spec 9132 8717 9133
subst 9122 9123 8659 9129 9134
refl 9118
law 9136
subst 9121 9117 8659 9135 9137
+ 112 8707
+ 8678 113
= 9139 9140
spec 3226 8653 3227
spec 9141 9093 9142
subst 9116 9118 8660 9138 9143
refl 9112
law 9145
subst 9115 9111 8660 9144 9146
+ 112 8700
+ 8676 113
= 9148 9149
spec 3226 8651 3227
spec 9150 9094 9151
subst 9110 9112 8661 9147 9152
refl 9106
law 9154
subst 9109 9105 8661 9153 9155
+ 112 8693
+ 8674 113
= 9157 9158
spec 3226 64 3227
spec 9159 9095 9160
subst 9104 9106 8662 9156 9161
= 8648 113
= 8647 1
+ 1 3333
+ 51 9165
* 9166 8717
* 5 127
+ 5 9168
+ 51 9169
* 9170 9098
= 9171 1
+ 8651 8842
+ 64 9173
+ 8717 9174
+ 8676 8844
+ 8674 9176
+ 9098 9177
= 9178 1
+ 8656 8652
+ 8653 9180
+ 8651 9181
+ 64 9182
+ 5 9183
+ 8681 8677
+ 8678 9185
+ 8676 9186
+ 8674 9187
+ 17 9188
= 9189 1
+ 5 9182
+ 64 9191
+ 17 9187
+ 8674 9193
= 9194 8693
= 9193 1
+ 5 9181
+ 8651 9197
+ 17 9186
+ 8676 9199
= 9200 8700
= 9199 1
+ 5 9180
+ 8653 9203
+ 17 9185
+ 8678 9205
= 9206 8707
+ 17 8714
+ 8681 25
= 9208 9209
spec 8276 8656 8277
spec 9210 8652 9211
refl 9204
law 9213
subst 9207 9203 9093 9212 9214
+ 17 8707
+ 8678 25
= 9216 9217
spec 8276 8653 8277
spec 9218 9180 9219
subst 9202 9204 9094 9215 9220
refl 9198
law 9222
subst 9201 9197 9094 9221 9223
+ 17 8700
+ 8676 25
= 9225 9226
spec 8276 8651 8277
spec 9227 9181 9228
subst 9196 9198 9095 9224 9229
refl 9192
law 9231
subst 9195 9191 9095 9230 9232
+ 17 8693
+ 8674 25
= 9234 9235
spec 8276 64 8277
spec 9236 9182 9237
subst 9190 9192 9096 9233 9238
+ 8652 9174
+ 5 9240
+ 8677 9177
+ 17 9242
= 9243 25
= 9242 1
+ 8652 9173
+ 64 9246
+ 8677 9176
+ 8674 9248
= 9249 8693
= 9248 1
+ 8652 8842
+ 8651 9252
+ 8677 8844
+ 8676 9254
= 9255 8700
= 9254 1
+ 8652 8656
+ 8653 9258
+ 8677 8681
+ 8678 9260
= 9261 8707
spec 8731 8656 8732
refl 9259
law 9264
subst 9262 9258 9180 9263 9265
+ 8677 8707
+ 8678 8729
= 9267 9268
+ 7858 8
+ 7858 1
+ 5 9271
= 9270 9272
all 9273
spec 34 8652 1286
spec 9274 8653 9275
spec 9269 8656 9276
subst 9257 9259 9181 9266 9277
refl 9253
law 9279
subst 9256 9252 9181 9278 9280
+ 8677 8700
+ 8676 8729
= 9282 9283
spec 9274 8651 9275
spec 9284 8842 9285
subst 9251 9253 9182 9281 9286
refl 9247
law 9288
subst 9250 9246 9182 9287 9289
+ 8677 8693
+ 8674 8729
= 9291 9292
spec 9274 64 9275
spec 9293 9173 9294
subst 9245 9247 9183 9290 9295
refl 9241
law 9297
subst 9244 9240 9183 9296 9298
+ 9098 1
+ 17 8729
= 9300 9301
spec 7934 8652 7935
spec 9302 9174 9303
subst 9179 9241 9184 9299 9304
subst 9179 9184 9096 9239 9305
* 51 8717
* 9165 8717
+ 9307 9308
* 51 9098
* 9169 9098
+ 9310 9311
= 9312 1
+ 8717 9308
+ 9098 9311
= 9315 9300
= 9311 1
+ 8651 8656
+ 9049 9318
+ 8676 8681
+ 9051 9320
= 9321 1
+ 8653 9318
+ 64 9323
+ 8678 9320
+ 8674 9325
= 9326 8693
+ 8678 8700
+ 8676 8707
= 9328 9329
+ 8772 1
+ 5 9331
= 8775 9332
all 9333
spec 34 8653 1286
spec 9334 8651 9335
spec 9330 8656 9336
refl 9324
law 9338
subst 9327 9323 9173 9337 9339
spec 9054 9318 9055
subst 9322 9324 9174 9340 9341
* 3333 8717
+ 9059 9343
* 5 9098
* 9168 9098
+ 9345 9346
= 9347 1
+ 9049 9343
+ 9051 9346
= 9350 9052
= 9346 1
* 3333 5
* 3333 8652
+ 9353 9354
* 9168 17
* 9168 8677
+ 9356 9357
= 9358 1
+ 8651 9354
+ 8676 9357
= 9361 8700
= 9357 1
* 112 8652
* 1 9364
* 127 8677
* 5 9366
= 9367 59
= 9366 1
* 348 112
* 721 127
= 9371 8518
refl 9370
law 9373
subst 9372 348 8652 9070 9374
= 1 9371
* 721 1
* 127 238
= 9377 9378
all 8538
spec 86 112 1286
spec 9380 17 9381
spec 9379 112 9382
subst 9376 9370 9364 9383 9374
subst 9369 9370 8897 9375 9384
subst 9369 8897 8655 8911 9385
refl 9365
law 9387
subst 9368 9364 8655 9386 9388
* 9168 1
* 5 4938
= 9390 9391
spec 85 112 8523
spec 9392 8652 9393
subst 9363 9365 8656 9389 9394
refl 9360
law 9396
subst 9362 9354 8656 9395 9397
+ 1 9357
= 9358 9399
= 9356 1
* 1 148
* 5 146
= 9403 59
spec 9068 5 9069
refl 9402
law 9406
subst 9404 148 8650 9405 9407
spec 9392 5 9393
subst 9401 9402 8651 9408 9409
refl 9355
law 9411
subst 9400 9353 8651 9410 9412
subst 9359 9360 9318 9398 9413
* 9168 25
+ 9356 9390
= 9415 9416
* 17 364
* 9418 8
* 9418 5
* 9418 1
+ 9420 9421
= 9419 9422
all 9423
spec 74 3333 1286
spec 9424 5 9425
spec 9417 8652 9426
subst 9352 9355 9318 9414 9427
refl 9349
law 9429
subst 9351 9343 9318 9428 9430
+ 1 9346
= 9347 9432
refl 9344
law 9434
subst 9433 9059 9049 9064 9435
subst 9348 9349 9319 9431 9436
* 9169 1
+ 59 9390
= 9438 9439
spec 79 3333 8107
spec 9440 8717 9441
subst 9317 9344 9319 9437 9442
subst 9317 9319 9174 9342 9443
refl 9314
law 9445
subst 9316 9308 9174 9444 9446
+ 1 9311
= 9312 9448
= 9310 1
* 51 8652
+ 1042 9451
* 51 8677
+ 2067 9453
= 9454 1
+ 5 9451
+ 17 9453
= 9457 25
spec 56 8652 1286
refl 9456
law 9460
subst 9458 9451 8652 9459 9461
+ 1 9453
= 9454 9463
refl 9452
law 9465
subst 9464 1042 5 2103 9466
subst 9455 9456 8717 9462 9467
* 51 25
+ 2067 55
= 9469 9470
spec 3268 5 3269
spec 9471 8652 9472
subst 9450 9452 8717 9468 9473
refl 9309
law 9475
subst 9449 9307 8717 9474 9476
subst 9313 9314 9175 9447 9477
* 9170 1
+ 55 9438
= 9479 9480
spec 3289 9165 3290
spec 9481 8717 9482
subst 9172 9309 9175 9478 9483
subst 9172 9175 9096 9306 9484
* 9166 445
* 9170 722
= 9487 9479
refl 9486
law 9489
subst 9488 445 8717 9074 9490
* 1 722
= 8647 9492
= 666 1
+ 9165 51
+ 9169 51
= 9496 1
+ 51 3333
+ 1 9498
+ 5 216
+ 51 8
= 9500 9501
spec 34 1 1286
spec 33 51 9503
spec 9502 3333 9504
+ 3333 51
+ 1 9506
+ 9168 51
+ 5 9508
= 9509 8
+ 9168 1
+ 1 9168
= 9511 9512
spec 15 3333 1286
spec 9513 51 9514
refl 9507
law 9516
subst 9510 9506 9498 9515 9517
+ 9169 1
+ 5 9511
= 9519 9520
spec 22 3333 3235
spec 9521 51 9522
subst 9497 9507 9499 9518 9523
subst 9497 9499 9166 9505 9524
s 9165
= 1 9496
+ 9165 0
s 9528
+ 9169 0
s 9530
= 9531 193
add0 9165
law 9533
refl 9529
law 9535
subst 9532 9528 9165 9534 9536
addS 9165 0
law 9538
subst 9497 9529 9526 9537 9539
refl 9495
law 9541
subst 9527 9495 9526 9540 9542
= 666 193
= 568 1
* 8817 1
* 8176 5
= 9547 1
+ 55 238
+ 1042 731
= 9550 1
+ 1 238
+ 5 731
= 9553 8
spec 9068 1 9069
refl 9552
law 9556
subst 9554 238 3333 9555 9557
+ 1 731
= 9550 9559
refl 9549
law 9561
subst 9560 55 1 3260 9562
subst 9551 9552 9165 9558 9563
* 8176 1
+ 55 4938
= 9565 9566
spec 3289 112 3290
spec 9567 1 9568
subst 9548 9549 9165 9564 9569
= 568 64
refl 288
law 9572
subst 9571 283 8817 9042 9573
subst 9545 9546 9165 9570 9574
refl 444
law 9576
subst 9544 288 9165 9575 9577
subst 9494 9526 9495 9543 9578
subst 9494 9495 9166 9525 9579
refl 446
law 9581
subst 9493 444 9166 9580 9582
subst 9164 9486 9167 9491 9583
subst 9164 9167 9096 9485 9584
refl 447
law 9586
subst 9163 446 9096 9585 9587
subst 8649 9097 8662 9162 9588
subst 8649 8662 451 9092 9589
gen 9590
gen 9591
gen 9592
gen 9593
mp 456 8646 9594
intro 9595
imp 423 7434
all 9597
imp 9598 89
all 9599
imp 9600 89
imp 204 9601
all 9602
spec 9602 1 1286
spec 92 1 1286
mp 92 9604 9605
intro 9606
imp 287 7434
all 9608
imp 9609 89
all 9610
imp 9611 89
imp 379 9612
imp 9602 9613
all 9614
= 7 0
imp 9616 89
all 9617
imp 9618 89
imp 9619 434
all 9620
imp 9621 89
all 9622
imp 9623 89
imp 97 9624
ind 9602
s 5390
* 9627 1
* 303 0
s 9629
= 9628 9630
imp 9631 89
all 9632
imp 9633 89
imp 9619 9634
all 9635
spec 9622 0 1286
spec 181 1 1286
imp 97 186
imp 1399 9639
= 665 17
imp 9641 89
all 9642
imp 9643 89
imp 108 1423
imp 9644 9645
all 9646
spec 125 193 1286
spec 9647 0 9648
spec 9640 1 9649
mp 9619 9650 1286
spec 97 1 1286
mp 97 9651 9652
mp 180 9638 9653
intro 9654
dne 9655
intro 9656
gen 9657
mp 9636 9637 9658
intro 9659
intro 9660
mp 9625 9626 9661
spec 3621 5 3623
mp 102 9663 3625
mp 379 9664 1286
mp 204 1286 9665
= 7 561
imp 9667 89
all 9668
imp 9669 89
* 2443 17
s 9671
= 7444 9672
imp 9673 89
all 9674
imp 9675 89
imp 9670 9676
all 9677
imp 9678 89
all 9679
imp 9680 89
* 384 5
= 9682 7615
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
= 169 112
imp 9689 89
all 9690
imp 9691 89
* 514 5
= 9693 7626
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 756 9700
imp 3705 9701
imp 6216 9702
imp 4957 9703
imp 2253 6263
imp 229 9705
all 9706
* 685 5
s 7658
= 9708 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 379 9716
imp 6345 9717
imp 9707 9718
imp 6259 9719
all 9720
= 216 519
imp 9722 89
all 9723
imp 9724 89
= 59 690
imp 9726 89
all 9727
imp 9728 89
imp 363 9729
imp 229 9730
all 9731
* 1304 5
* 883 1
s 9734
= 9733 9735
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 379 9742
imp 375 9743
imp 9732 9744
imp 9725 9745
all 9746
all 9747
spec 400 112 1286
spec 9748 17 9749
spec 9721 17 9750
spec 9704 5 9751
mp 359 9752 1286
mp 371 9753 1286
mp 1346 9754 1348
mp 9692 9755 1286
= 7 563
imp 9757 89
all 9758
imp 9759 89
* 3685 17
s 9761
= 7773 9762
imp 9763 89
all 9764
imp 9765 89
imp 9760 9766
all 9767
imp 9768 89
all 9769
imp 9770 89
= 7 1508
imp 9772 89
all 9773
imp 9774 89
* 6478 1
* 6506 17
s 9777
= 9776 9778
imp 9779 89
all 9780
imp 9781 89
imp 9775 9782
all 9783
imp 9784 89
all 9785
imp 9786 89
* 127 9762
+ 9788 17
* 3685 9789
s 9790
= 7773 9791
imp 9792 89
all 9793
imp 9794 89
imp 9760 9795
all 9796
* 17 7615
+ 9798 1
spec 9785 9799 1286
* 1304 1
= 9801 5
imp 9802 89
all 9803
imp 9804 89
s 7850
* 7493 9806
* 112 9806
+ 9808 5
* 2443 9809
s 9810
= 1 9791
* 3685 1
s 9813
* 127 9814
+ 9815 1
* 3685 9816
s 9817
* 7747 9814
= 9818 9819
* 6506 1
s 9821
* 5 9822
+ 9823 1
* 6506 9824
s 9825
* 6506 5
s 9827
* 9828 9822
= 9826 9829
all 9830
spec 411 2443 1286
spec 9831 112 9832
spec 9820 5 9833
refl 9811
law 9835
subst 9812 9811 9807 9834 9836
imp 4569 89
* 7747 9762
= 7773 9839
imp 9840 89
all 9841
imp 9842 89
* 6506 364
s 9844
= 9801 9845
imp 9846 89
all 9847
imp 9848 89
* 9845 5
= 9801 9850
imp 9851 89
all 9852
imp 9853 89
imp 9849 9854
= 7706 17
imp 9856 89
all 9857
imp 9858 89
= 7706 69
imp 9860 89
all 9861
imp 9862 89
imp 9859 9863
all 9864
* 193 512
s 9866
spec 249 9867 1286
spec 9865 7493 9868
spec 9855 9806 9869
= 9776 9845
imp 9871 89
all 9872
imp 9873 89
imp 4963 9874
spec 9875 1 1286
spec 209 127 7384
spec 252 1 1286
spec 251 127 9878
mp 9760 9879 1286
mp 3648 9877 9880
mp 9838 9881 1286
mp 730 9876 9882
mp 7777 9870 9883
mp 9843 1286 9884
intro 9885
* 6506 112
s 9887
* 9845 9888
= 9776 9889
imp 9890 89
all 9891
imp 9892 89
subst 1066 1 127 1286 3819
* 1508 690
s 9895
* 9896 1
= 9897 5
imp 9898 89
all 9899
imp 9900 89
* 9806 7493
= 1 9839
* 7747 1
* 1 7747
= 9904 9905
spec 66 7493 1286
spec 9906 9806 9907
refl 9807
law 9909
subst 9903 9807 9902 9908 9910
* 563 519
s 9912
* 9913 1
= 9914 9762
imp 9915 89
all 9916
imp 9917 89
= 9897 9888
imp 9919 89
all 9920
imp 9921 89
* 9888 5
= 9897 9923
imp 9924 89
all 9925
imp 9926 89
imp 9922 9927
* 1603 888
s 9929
* 9930 1
= 9931 17
imp 9932 89
all 9933
imp 9934 89
= 9931 69
imp 9936 89
all 9937
imp 9938 89
imp 9935 9939
all 9940
* 561 512
s 9942
spec 249 9943 1286
spec 9941 9806 9944
spec 9928 7493 9945
* 9943 17
= 9947 9806
spec 9916 17 1286
mp 9948 9949 1286
intro 9950
mp 9918 9946 9951
subst 9901 9902 9807 9911 9952
subst 9893 127 1 9894 9953
mp 9843 1286 9954
intro 9955
mp 9838 9886 9956
intro 9957
dne 9958
subst 9805 9807 9811 9837 9959
intro 9960
gen 9961
mp 9797 9800 9962
intro 9963
mp 9787 1286 9964
intro 9965
gen 9966
mp 9685 1286 9967
intro 9968
dne 9969
mp 9771 1286 9970
intro 9971
gen 9972
mp 9688 9756 9973
intro 9974
dne 9975
mp 9681 1286 9976
intro 9977
gen 9978
mp 9600 9666 9979
intro 9980
dne 9981
intro 9982
intro 9983
gen 9984
mp 9615 9662 9985
mp 9603 9607 9986
intro 9987
intro 9988
gen 9989
gen 9990
mp 443 9596 9991
intro 9992
s 148
* 17 9994
+ 9995 5
* 112 9996
s 9997
= 9998 1
* 17 17
* 5 10000
* 1 10001
+ 5071 8674
+ 10002 10003
+ 51 10004
s 348
* 10006 9994
= 1 10007
= 10007 1
+ 51 8674
+ 51 5071
* 10010 10011
+ 51 8652
+ 51 8650
* 10013 10014
= 10015 1
+ 10002 8674
+ 10011 10017
* 5 8655
+ 10019 8652
+ 10014 10020
= 10021 1
+ 5071 10017
+ 51 10023
+ 8650 10020
+ 51 10025
= 10026 216
+ 10019 1
+ 8650 10028
+ 8650 1
+ 10019 10030
= 10029 10031
+ 8675 8
+ 8675 1
+ 5 10034
= 10033 10035
all 10036
spec 34 5071 1286
spec 10037 10002 10038
spec 10032 8674 10039
refl 10024
law 10041
subst 10027 10023 10004 10040 10042
+ 10014 1
+ 51 10030
= 10044 10045
+ 3285 1
= 10047 9501
all 10048
spec 23 51 1286
spec 10049 5071 10050
spec 10046 10017 10051
subst 10022 10024 10005 10043 10052
* 51 10011
* 8674 10011
+ 10054 10055
* 51 10014
* 8652 10014
+ 10057 10058
= 10059 1
+ 10011 10055
+ 10014 10058
= 10062 10044
= 10058 1
+ 8674 10002
+ 8652 1
+ 1 8652
= 10066 10067
spec 15 8674 1286
spec 10068 10002 10069
* 8674 5071
+ 8969 10071
* 8652 51
* 8652 8650
+ 10073 10074
= 10075 1
+ 8674 10071
+ 8652 10074
= 10078 10066
= 10074 1
* 1 10000
* 5 10081
* 5 8654
* 17 10083
= 10084 1
* 64 10000
spec 8978 10000 8979
* 59 10000
* 69 8654
* 1 8654
= 10089 10090
= 70 5071
spec 66 5 1286
spec 10092 1 10093
refl 10088
law 10095
subst 10091 59 64 10094 10096
= 1 10089
* 148 1
* 112 59
= 10099 10100
all 10101
spec 86 5 1286
spec 10102 1 10103
spec 84 10000 10104
subst 10098 10088 10082 10105 10096
subst 10085 10088 10086 10097 10106
subst 10085 10086 10002 10087 10107
* 17 5071
* 5 10109
* 112 8650
* 17 10111
= 10112 70
= 10111 1
* 5071 17
* 8650 1
* 5 238
= 10116 10117
spec 85 17 8523
spec 10118 17 10119
* 70 17
* 148 112
= 10122 3333
= 238 3333
spec 66 17 1286
spec 10124 1 10125
refl 10121
law 10127
subst 10123 70 5071 10126 10128
= 1 10122
spec 8908 1 8909
spec 10101 17 10131
subst 10130 10121 10109 10132 10128
subst 10114 10121 10115 10129 10133
subst 10114 10115 10081 10120 10134
refl 10110
law 10136
subst 10113 10109 10081 10135 10137
* 17 238
= 8996 10139
spec 10102 17 10103
spec 10140 5071 10141
subst 10080 10110 10082 10138 10142
subst 10080 10082 10002 10108 10143
refl 10077
law 10145
subst 10079 10071 10002 10144 10146
+ 1 10074
= 10075 10148
spec 53 8674 1286
refl 10072
law 10151
subst 10149 8969 8674 10150 10152
subst 10076 10077 10065 10147 10153
* 8652 216
+ 10073 8996
= 10155 10156
* 8677 8
* 8677 5
+ 10159 8902
= 10158 10160
all 10161
spec 74 8674 1286
spec 10162 51 10163
spec 10157 5071 10164
subst 10064 10072 10065 10154 10165
subst 10064 10065 10017 10070 10166
refl 10061
law 10168
subst 10063 10055 10017 10167 10169
+ 1 10058
= 10059 10171
= 10057 1
* 51 51
* 51 5071
+ 10174 10175
* 51 8650
+ 10174 10177
= 10178 1
+ 51 10175
+ 51 10177
= 10181 216
spec 56 5071 1286
refl 10180
law 10184
subst 10182 10175 5071 10183 10185
+ 1 10177
= 10178 10187
spec 56 51 1286
refl 10176
law 10190
subst 10188 10174 51 10189 10191
subst 10179 10180 10011 10186 10192
* 51 216
+ 10174 55
= 10194 10195
spec 3268 51 3269
spec 10196 5071 10197
subst 10173 10176 10011 10193 10198
refl 10056
law 10200
subst 10172 10054 10011 10199 10201
subst 10060 10061 10018 10170 10202
* 10013 1
+ 55 8996
= 10204 10205
spec 3289 8674 3290
spec 10206 10011 10207
subst 10016 10056 10018 10203 10208
subst 10016 10018 10005 10053 10209
* 10010 402
* 10013 9994
= 10212 10204
= 9994 1
+ 5071 51
+ 1 8650
= 10030 10216
spec 15 5071 1286
spec 10217 51 10218
s 5071
+ 8650 51
= 1 10221
= 10221 1
+ 5071 0
s 10224
+ 8650 0
s 10226
= 10227 193
add0 5071
law 10229
refl 10225
law 10231
subst 10228 10224 5071 10230 10232
addS 5071 0
law 10234
subst 10223 10225 10220 10233 10235
refl 10215
law 10237
subst 10222 10215 10220 10236 10238
= 9994 193
refl 402
law 10241
subst 10240 70 5071 10126 10242
subst 10214 10220 10215 10239 10243
subst 10214 10215 10011 10219 10244
refl 10211
law 10246
subst 10213 402 10011 10245 10247
* 1 9994
= 10007 10249
= 10006 1
+ 8674 51
spec 10068 51 10069
s 8674
+ 8652 51
= 1 10255
= 10255 1
+ 8674 0
s 10258
+ 8652 0
s 10260
= 10261 193
add0 8674
law 10263
refl 10259
law 10265
subst 10262 10258 8674 10264 10266
addS 8674 0
law 10268
subst 10257 10259 10254 10267 10269
refl 10252
law 10271
subst 10256 10252 10254 10270 10272
= 10006 193
spec 10124 5 10125
refl 407
law 10276
subst 10274 69 8674 10275 10277
subst 10251 10254 10252 10273 10278
subst 10251 10252 10010 10253 10279
refl 408
law 10281
subst 10250 407 10010 10280 10282
subst 10009 10211 10012 10248 10283
subst 10009 10012 10005 10210 10284
subst 10008 408 10005 10285 10282
+ 10004 51
+ 8650 8652
+ 10019 10288
+ 10289 51
= 10290 1
+ 51 10003
+ 10002 10292
+ 10019 216
+ 51 10028
= 10294 10295
* 17 8680
+ 10297 8
+ 10297 1
+ 5 10299
= 10298 10300
all 10301
spec 34 10002 1286
spec 10302 51 10303
spec 10296 10003 10304
+ 10003 51
+ 10002 10306
+ 10288 51
+ 10019 10308
= 10309 10028
= 10308 1
+ 5071 10010
+ 8650 216
= 10313 10045
spec 10037 51 10038
spec 10314 8674 10315
+ 5071 10252
+ 8650 10255
= 10318 10030
refl 10317
law 10320
subst 10319 10252 10010 10253 10321
+ 10288 1
+ 8650 10066
= 10323 10324
+ 8675 5
+ 10326 1
= 10327 10033
all 10328
spec 23 5071 1286
spec 10329 8674 10330
spec 10325 51 10331
subst 10311 10317 10312 10322 10332
subst 10311 10312 10292 10316 10333
refl 10307
law 10335
subst 10310 10306 10292 10334 10336
+ 10289 1
+ 10019 10323
= 10338 10339
+ 10297 5
+ 10341 1
= 10342 10298
all 10343
spec 23 10002 1286
spec 10344 10003 10345
spec 10340 51 10346
subst 10291 10307 10293 10337 10347
subst 10291 10293 10005 10305 10348
s 10004
= 1 10290
+ 10004 0
s 10352
+ 10289 0
s 10354
= 10355 193
add0 10004
law 10357
refl 10353
law 10359
subst 10356 10352 10004 10358 10360
addS 10004 0
law 10362
subst 10291 10353 10350 10361 10363
refl 10287
law 10365
subst 10351 10287 10350 10364 10366
= 9998 193
= 9997 1
* 1 8674
+ 10370 5
+ 1 10371
* 17 10372
* 5 8652
+ 10374 17
+ 5 10375
* 112 10376
= 10377 1
* 17 10371
+ 70 10379
* 112 10375
+ 148 10381
= 10382 1
+ 5071 10379
+ 8650 10381
= 10385 10030
= 10381 1
* 17 10370
+ 10388 69
* 112 10374
+ 10390 348
= 10391 1
+ 10002 69
+ 10019 348
= 10394 10028
refl 10393
law 10396
subst 10395 69 8674 10275 10397
+ 1 348
= 10391 10399
= 10390 1
* 17 8674
* 1 10402
* 5 9364
= 10404 59
= 9364 1
* 8674 17
spec 10140 17 10141
* 69 17
= 9370 3333
refl 10409
law 10411
subst 10410 69 8674 10275 10412
= 1 9370
* 348 1
* 112 70
= 10415 10416
spec 8908 5 8909
spec 10417 17 10418
subst 10414 10409 10402 10419 10412
subst 10406 10409 10407 10413 10420
subst 10406 10407 10001 10408 10421
refl 10403
law 10423
subst 10405 10402 10001 10422 10424
* 5071 8674
spec 10118 8674 10119
* 70 8674
* 148 8652
= 10429 8653
refl 10428
law 10431
subst 10430 70 5071 10126 10432
= 1 10429
spec 10101 8674 10131
subst 10434 10428 10388 10435 10432
subst 10401 10428 10426 10433 10436
subst 10401 10426 10403 10427 10437
subst 10401 10403 10002 10425 10438
refl 10389
law 10440
subst 10400 10388 10002 10439 10441
subst 10392 10393 10017 10398 10442
+ 10374 1
* 112 10444
+ 10390 238
= 10445 10446
spec 8875 10370 8876
spec 10447 5 10448
subst 10387 10389 10017 10443 10449
refl 10384
law 10451
subst 10386 10379 10017 10450 10452
+ 1 10381
= 10382 10454
refl 10380
law 10456
subst 10455 70 5071 10126 10457
subst 10383 10384 10023 10453 10458
spec 8875 1 8876
spec 8043 10371 10460
subst 10378 10380 10023 10459 10461
subst 10378 10023 10004 10040 10462
= 9997 238
= 9996 1
+ 10371 1
+ 10375 5
= 10467 1
+ 10370 13
+ 10374 8
+ 5 10444
= 10470 10471
* 17 8677
+ 10473 8
+ 10473 1
+ 5 10475
= 10474 10476
all 10477
spec 34 10370 1286
spec 10478 1 10479
spec 10472 5 10480
+ 10370 8
+ 10374 18
= 10483 10444
refl 10482
law 10485
subst 10484 8 13 8236 10486
+ 10375 1
+ 10374 25
= 10488 10489
+ 10473 5
+ 10491 1
= 10492 10474
all 10493
spec 23 10370 1286
spec 10494 5 10495
spec 10490 1 10496
subst 10468 10482 10469 10487 10497
subst 10468 10469 10372 10481 10498
= 9996 13
= 9995 1
* 5 10011
* 17 10014
= 10503 1
+ 5 10370
spec 7408 10370 7409
* 5 5071
+ 8027 10507
* 17 8650
+ 8030 10509
= 10510 1
+ 5 10507
+ 17 10509
= 10513 25
= 10509 1
* 64 17
spec 8978 17 8979
* 59 17
* 69 112
= 10519 3333
refl 10518
law 10521
subst 10520 59 64 10094 10522
= 1 10519
spec 84 17 10104
subst 10524 10518 10507 10525 10522
subst 10515 10518 10516 10523 10526
subst 10515 10516 10370 10517 10527
refl 10512
law 10529
subst 10514 10507 10370 10528 10530
+ 1 10509
= 10510 10532
refl 10508
law 10534
subst 10533 8027 5 8053 10535
subst 10511 10512 10505 10531 10536
spec 8060 5071 8061
subst 10504 10508 10505 10537 10538
subst 10504 10505 10371 10506 10539
= 9995 70
refl 403
law 10542
subst 10541 402 10011 10245 10543
subst 10501 10502 10371 10540 10544
refl 404
law 10546
subst 10500 403 10371 10545 10547
subst 10465 10466 10372 10499 10548
refl 405
law 10550
subst 10464 404 10372 10549 10551
subst 10369 10373 10004 10463 10552
refl 406
law 10554
subst 10368 405 10004 10553 10555
subst 9999 10350 10287 10367 10556
subst 9999 10287 10005 10349 10557
subst 9999 10005 408 10286 10558
gen 10559
gen 10560
gen 10561
mp 412 9993 10562
intro 10563
* 1109 5
* 9943 1
s 10566
= 10565 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
= 58 364
imp 10575 89
all 10576
spec 6215 193 1286
spec 220 1 1286
mp 220 10578 10579
= 113 127
imp 10581 89
all 10582
imp 10583 89
imp 635 186
imp 1028 10585
spec 9647 17 9648
spec 10586 112 10587
+ 193 5
= 10589 17
spec 421 5 1286
+ 6 17
= 10592 1
+ 51 13
+ 168 5
= 1 10595
= 10595 1
+ 51 17
+ 10598 5
= 10599 1
+ 51 18
= 10601 216
refl 9501
law 10603
subst 10602 8 13 8236 10604
+ 10598 1
+ 51 25
= 10606 10607
spec 10049 5 10050
spec 10608 1 10609
subst 10600 9501 10594 10605 10610
= 10595 13
= 168 1
spec 7408 51 7409
+ 17 51
= 1 10615
= 10615 1
+ 17 0
s 10618
= 10619 193
add0 5
law 10621
refl 3575
law 10623
subst 10620 3574 5 10622 10624
addS 5 0
law 10626
subst 10617 3575 6 10625 10627
refl 3570
law 10629
subst 10616 3570 6 10628 10630
subst 10613 3570 3285 10614 10631
refl 7
law 10633
subst 10612 6 3285 10632 10634
subst 10597 10047 10594 10611 10635
subst 10596 7 10594 10636 10634
+ 216 5
spec 10049 1 10050
spec 10048 5 10639
= 10592 42
refl 10589
law 10642
subst 10641 193 216 3586 10643
subst 10593 10638 10594 10640 10644
subst 10593 10594 7 10637 10645
subst 10593 7 17 1286 10646
mp 10590 10591 10647
intro 10648
mp 423 10588 10649
mp 10584 10650 1286
mp 756 10580 10651
* 832 5
s 9914
= 10653 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
* 1109 1
* 1108 1108
* 1108 10663
s 10664
= 10662 10665
imp 10666 89
all 10667
= 216 1108
imp 10669 89
all 10670
imp 10671 89
spec 346 380 1286
= 216 568
imp 10674 89
all 10675
imp 10676 89
imp 229 10677
imp 5332 10678
spec 236 168 1286
spec 10679 364 10680
mp 5328 10681 7594
mp 6259 10682 1286
mp 10672 10673 10683
* 2428 5
s 9897
= 10685 10686
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
* 561 17
* 561 831
* 10694 10695
+ 10696 5
* 832 10697
= 10698 10654
imp 10699 89
all 10700
imp 10701 89
* 283 1108
* 5416 10703
+ 10704 1
spec 10691 10705 1286
* 1109 10705
* 9943 10704
s 10708
= 10707 10709
spec 10700 10704 1286
= 10698 1
* 1109 10704
+ 10713 10662
* 832 10696
+ 10715 10653
= 10716 1
+ 10713 10665
* 831 831
* 831 10719
s 10720
+ 10715 10721
= 10722 1
* 513 10704
s 10724
+ 10713 10725
* 1142 10696
s 10727
+ 10715 10728
= 10729 1
+ 1109 513
* 10731 10704
s 10732
+ 832 1142
* 10734 10696
s 10735
* 1 10696
s 10737
= 10736 10738
= 1 9913
= 9913 1
+ 283 168
* 10742 512
s 10743
+ 561 283
* 10745 519
s 10746
= 10747 1
+ 1108 513
s 10749
= 1 10734
+ 832 1
+ 831 1
s 10753
= 10752 10754
spec 11 1108 1286
spec 10755 513 10756
refl 10731
law 10758
subst 10751 10731 10750 10757 10759
= 10747 193
* 10745 1
+ 571 288
= 10762 10763
+ 563 5
* 10765 1
+ 6864 59
= 10766 10767
all 10768
spec 80 283 1286
spec 10769 168 10770
spec 10764 512 10771
refl 10744
law 10773
subst 10761 10743 10749 10772 10774
subst 10748 10750 10731 10760 10775
* 1 519
s 10777
= 9913 10778
+ 283 17
s 10780
= 1 10745
addS 283 17
law 10783
refl 10742
law 10785
subst 10782 10742 10781 10784 10786
= 563 193
+ 561 112
= 1 10789
refl 10780
law 10791
subst 10790 10780 127 1286 10792
refl 561
law 10794
subst 10788 127 10780 10793 10795
subst 8199 10781 10742 10787 10796
refl 9943
law 10798
subst 10779 561 10742 10797 10799
subst 10741 10744 10731 10776 10800
subst 10740 9943 10731 10801 10799
refl 10733
law 10803
subst 10739 10731 9943 10802 10804
+ 10713 10724
s 10806
+ 10715 10727
s 10808
= 10809 193
= 1 10735
* 10734 1
* 832 1
* 1142 1
+ 10813 10814
= 10812 10815
+ 2428 5
* 10817 1
* 2428 1
+ 10819 59
= 10818 10820
all 10821
spec 80 1109 1286
spec 10822 513 10823
spec 10816 10704 10824
refl 10732
law 10826
subst 10811 10732 10806 10825 10827
refl 10807
law 10829
subst 10810 10806 10732 10828 10830
addS 10713 10724
law 10832
subst 10730 10807 10733 10831 10833
subst 10730 10733 10709 10805 10834
+ 10715 193
= 10722 10836
= 1 10727
= 10727 1
* 168 5416
* 512 10703
* 10840 10841
* 519 10695
* 1 10843
= 10844 10720
* 283 10694
= 1 10846
= 10846 1
* 283 5402
* 283 17
* 561 10850
= 10851 571
refl 10849
law 10853
subst 10852 5402 512 1286 10854
+ 10374 8650
+ 8674 10856
+ 5 10857
= 1 10851
= 10851 1
+ 5 8674
* 8817 10861
* 8176 8657
= 10863 1
+ 10861 10856
+ 8657 1
+ 17 10066
= 10866 10867
spec 7934 8674 7935
spec 10868 10856 10869
* 51 10861
* 112 10861
+ 10871 10872
* 51 8657
* 127 8657
+ 10874 10875
= 10876 1
+ 10861 10872
+ 8657 10875
= 10879 10866
= 10875 1
+ 8650 10374
+ 1 8675
= 10034 10883
spec 15 8650 1286
spec 10884 10374 10885
* 112 8674
+ 148 10887
* 127 8652
+ 146 10889
= 10890 1
+ 8650 10887
+ 8675 10889
= 10893 10034
= 10889 1
* 5 348
* 17 721
= 10897 70
refl 10896
law 10899
subst 10898 348 8652 9070 10900
* 8650 17
* 8675 1
* 17 4938
= 10903 10904
spec 10102 112 10103
spec 10905 17 10906
* 148 17
* 146 112
= 10909 3333
refl 10908
law 10911
subst 10910 148 8650 9405 10912
= 1 10909
* 146 1
* 127 70
= 10915 10916
spec 9380 5 9381
spec 10917 17 10918
subst 10914 10908 10887 10919 10912
subst 10895 10908 10902 10913 10920
subst 10895 10902 10896 10907 10921
subst 10895 10896 10374 10901 10922
refl 10892
law 10924
subst 10894 10887 10374 10923 10925
+ 1 10889
= 10890 10927
refl 10888
law 10929
subst 10928 148 8650 9405 10930
subst 10891 10892 10882 10926 10931
* 127 25
+ 146 4938
= 10933 10934
* 364 8
+ 5135 4978
= 10936 10937
all 10938
spec 74 112 1286
spec 10939 5 10940
spec 10935 8674 10941
subst 10881 10888 10882 10932 10942
subst 10881 10882 10856 10886 10943
refl 10878
law 10945
subst 10880 10872 10856 10944 10946
+ 1 10875
= 10876 10948
= 10874 1
* 51 8674
+ 1042 10951
+ 2067 9451
= 10953 1
+ 5 10951
+ 17 9451
= 10956 25
spec 56 8674 1286
refl 10955
law 10959
subst 10957 10951 8674 10958 10960
+ 1 9451
= 10953 10962
refl 10952
law 10964
subst 10963 1042 5 2103 10965
subst 10954 10955 10861 10961 10966
spec 9471 8674 9472
subst 10950 10952 10861 10967 10968
refl 10873
law 10970
subst 10949 10871 10861 10969 10971
subst 10877 10878 10865 10947 10972
spec 9567 10861 9568
subst 10864 10873 10865 10973 10974
subst 10864 10865 10858 10870 10975
* 8817 5402
* 8176 10850
= 10978 9565
= 10850 1
* 10598 5
* 8817 17
= 10982 1
+ 1042 69
+ 2067 348
= 10985 1
+ 5 69
+ 17 348
= 10988 25
refl 10987
law 10990
subst 10989 69 8674 10275 10991
= 10985 10399
refl 10984
law 10994
subst 10993 1042 5 2103 10995
subst 10986 10987 10861 10992 10996
= 9546 9549
spec 3289 17 3290
spec 10998 5 10999
subst 10983 10984 10861 10997 11000
= 10850 5071
= 283 1
spec 5937 51 5938
= 1 9024
= 9024 1
= 9029 193
add0 17
law 11008
refl 10619
law 11010
subst 11007 10618 17 11009 11011
addS 17 0
law 11013
subst 11006 10619 168 11012 11014
refl 10615
law 11016
subst 11005 10615 168 11015 11017
subst 11003 10615 10598 11004 11018
refl 5402
law 11020
subst 11002 168 10598 11019 11021
subst 10980 10981 10861 11001 11022
refl 10977
law 11024
subst 10979 5402 10861 11023 11025
* 1 10850
= 10851 11027
subst 11028 283 8817 9042 10854
subst 10860 10977 10862 11026 11029
subst 10860 10862 10858 10976 11030
subst 10859 10849 10858 11031 10854
+ 5 8650
* 10598 11033
+ 17 8675
* 8817 11035
= 11036 1
+ 8674 10374
+ 11033 11038
+ 8652 10473
+ 11035 11040
= 11041 1
+ 8650 11038
+ 5 11043
+ 8675 11040
+ 17 11045
= 11046 25
= 11045 1
+ 8674 10882
+ 8675 10473
+ 8652 11050
= 11051 10066
refl 11049
law 11053
subst 11052 10882 10856 10886 11054
+ 8675 10066
+ 8652 10034
= 11056 11057
+ 8788 8
+ 8788 1
+ 5 11060
= 11059 11061
all 11062
spec 34 8650 1286
spec 11063 8674 11064
spec 11058 10374 11065
subst 11048 11049 10857 11055 11066
refl 11044
law 11068
subst 11047 11043 10857 11067 11069
+ 11035 1
+ 17 10034
= 11071 11072
spec 7934 8650 7935
spec 11073 11038 11074
subst 11042 11044 10858 11070 11075
* 51 11033
* 17 11033
+ 11077 11078
* 51 11035
* 112 11035
+ 11080 11081
= 11082 1
+ 11033 11078
+ 11035 11081
= 11085 11071
= 11081 1
+ 69 10509
* 112 8675
+ 348 11089
= 11090 1
+ 8674 10509
+ 8652 11089
= 11093 10066
= 11089 1
* 8674 112
spec 10140 112 10141
* 348 127
= 11098 8518
refl 10519
law 11100
subst 11099 69 8674 10275 11101
= 1 11098
spec 10417 112 10418
subst 11103 10519 10509 11104 11101
subst 11095 10519 11096 11102 11105
subst 11095 11096 10374 11097 11106
refl 11092
law 11108
subst 11094 10509 10374 11107 11109
+ 1 11089
= 11090 11111
refl 11088
law 11113
subst 11112 69 8674 10275 11114
subst 11091 11092 11038 11110 11115
* 112 25
+ 348 238
= 11117 11118
spec 8875 5 8876
spec 11119 8650 11120
subst 11087 11088 11038 11116 11121
refl 11084
law 11123
subst 11086 11078 11038 11122 11124
+ 1 11081
= 11082 11126
= 11080 1
+ 1042 10177
* 51 8675
+ 2067 11130
= 11131 1
+ 5 10177
+ 17 11130
= 11134 25
spec 56 8650 1286
refl 11133
law 11137
subst 11135 10177 8650 11136 11138
+ 1 11130
= 11131 11140
refl 11129
law 11142
subst 11141 1042 5 2103 11143
subst 11132 11133 11033 11139 11144
spec 9471 8650 9472
subst 11128 11129 11033 11145 11146
refl 11079
law 11148
subst 11127 11077 11033 11147 11149
subst 11083 11084 11039 11125 11150
spec 10998 11033 10999
subst 11037 11079 11039 11151 11152
subst 11037 11039 10858 11076 11153
* 10598 5416
* 8817 10694
= 11156 9546
= 10694 1
* 8817 5
* 8176 17
= 11160 1
+ 1042 148
+ 2067 146
= 11163 1
+ 5 148
+ 17 146
= 11166 25
refl 11165
law 11168
subst 11167 148 8650 9405 11169
+ 1 146
= 11163 11171
refl 11162
law 11173
subst 11172 1042 5 2103 11174
subst 11164 11165 11033 11170 11175
spec 9567 5 9568
subst 11161 11162 11033 11176 11177
= 10694 5071
refl 5416
law 11180
subst 11179 283 8817 9042 11181
subst 11158 11159 11033 11178 11182
refl 11155
law 11184
subst 11157 5416 11033 11183 11185
* 1 10694
= 10846 11187
refl 10840
law 11189
subst 11188 168 10598 11019 11190
subst 10848 11155 11034 11186 11191
subst 10848 11034 10858 11154 11192
subst 10848 10858 10849 11032 11193
subst 10848 10849 1108 10855 11194
subst 10847 10840 1108 11195 11190
* 831 1
= 11197 10720
= 1 10843
= 10843 1
* 512 283
* 11201 1108
* 519 561
* 11203 831
* 1 831
= 11204 11205
* 519 1
= 11207 10777
spec 66 512 1286
spec 11208 283 11209
refl 11202
law 11211
subst 11206 11201 1108 11210 11212
= 1 11204
* 11203 1
* 519 571
= 11215 11216
* 5207 1
* 690 59
= 11218 11219
all 11220
spec 86 512 1286
spec 11221 283 11222
spec 11217 1108 11223
subst 11214 11202 10841 11224 11212
subst 11200 11202 10663 11213 11225
refl 10841
law 11227
subst 11199 10841 10663 11226 11228
refl 10664
law 11230
subst 11198 10663 10841 11229 11231
subst 10845 1108 10840 11196 11232
* 10694 1
* 1142 11234
* 10846 11207
= 11235 11236
* 7675 59
* 568 926
= 11238 11239
all 11240
* 6861 59
* 5622 70
= 11242 11243
all 11244
all 11245
spec 354 168 1286
spec 11246 512 11247
spec 11241 5416 11248
spec 11237 10703 11249
subst 10839 10842 10664 11233 11250
refl 10724
law 11252
subst 10838 10724 10664 11251 11253
refl 10718
law 11255
subst 10837 10664 10724 11254 11256
subst 10723 10726 10709 10835 11257
+ 10715 1
= 10716 11259
refl 10714
law 11261
subst 11260 10662 10665 1286 11262
subst 10717 10718 10709 11258 11263
+ 10696 1
* 832 11265
+ 10715 10813
= 11266 11267
* 2428 8
+ 10685 10819
= 11269 11270
all 11271
spec 74 1109 1286
spec 11272 10704 11273
spec 11268 1 11274
subst 10712 10714 10709 11264 11275
mp 10710 10711 11276
intro 11277
mp 10702 10706 11278
intro 11279
mp 10693 1286 11280
intro 11281
gen 11282
mp 10668 10684 11283
intro 11284
dne 11285
mp 10661 1286 11286
intro 11287
gen 11288
mp 10577 10652 11289
intro 11290
dne 11291
mp 10574 1286 11292
intro 11293
gen 11294
mp 378 1286 11295
intro 11296
dne 11297
intro 11298
intro 11299
intro 11300
intro 11301
gen 11302
gen 11303
gen 11304
gen 11305
mp 401 10564 11306
intro 11307
* 721 69
= 11309 1
* 112 83
* 112 69
* 127 11312
= 11313 1
* 112 8977
* 146 148
= 1 11316
spec 10917 70 10918
refl 350
law 11319
subst 11317 350 11315 11318 11320
= 11313 4938
= 11312 1
* 17 148
= 1 11324
= 11324 1
= 11324 70
refl 8977
law 11328
subst 11327 70 5071 10126 11329
subst 11326 10507 10370 10528 11330
subst 11325 8977 10370 11331 11329
* 17 64
= 10887 1
* 1 69
= 10896 59
refl 11335
law 11337
subst 11336 69 8674 10275 11338
* 5071 5
spec 10118 5 10119
* 70 5
= 10908 5071
refl 11342
law 11344
subst 11343 70 5071 10126 11345
= 1 10908
spec 10101 5 10131
subst 11347 11342 11333 11348 11345
subst 11334 11342 11340 11346 11349
subst 11334 11340 11335 11341 11350
subst 11334 11335 10370 11339 11351
= 11312 238
refl 83
law 11354
subst 11353 59 64 10094 11355
subst 11323 11333 10370 11352 11356
subst 11323 10370 8977 11332 11357
refl 11311
law 11359
subst 11322 83 8977 11358 11360
subst 11314 11315 350 11321 11361
spec 9379 59 9382
subst 11310 11311 350 11362 11363
gen 11364
gen 11365
gen 11366
gen 11367
mp 355 11308 11368
intro 11369
spec 337 1 1286
mp 229 11371 1286
* 17 10000
s 11373
= 5405 11374
imp 11375 89
all 11376
imp 11377 89
s 59
* 6 11379
= 11380 341
spec 11376 11379 1286
s 64
* 193 11383
* 1 1
* 1 11385
s 11386
= 11384 11387
subst 3163 5 193 1286 3199
* 6 5
s 11390
* 3527 11391
= 11392 1
+ 11385 11386
+ 11385 11394
+ 11385 11395
+ 1 11396
+ 1 11397
+ 1 11398
+ 51 11399
+ 51 11400
* 193 193
* 193 11402
s 11403
* 6 6
* 6 11405
s 11406
= 1 11407
= 11407 1
+ 11400 51
+ 339 340
+ 339 11411
+ 339 11412
+ 5 11413
+ 5 11414
+ 5 11415
+ 51 11416
+ 11417 51
= 11418 1
+ 11399 51
+ 51 11420
+ 11416 51
+ 51 11422
= 11423 216
= 11422 1
+ 51 11398
+ 1 11426
spec 9502 11398 9504
+ 11398 51
+ 1 11429
+ 11415 51
+ 5 11431
= 11432 8
= 11431 1
+ 51 11397
+ 1 11435
spec 9502 11397 9504
+ 11397 51
+ 1 11438
+ 11414 51
+ 5 11440
= 11441 8
= 11440 1
+ 51 11396
+ 1 11444
spec 9502 11396 9504
+ 11396 51
+ 1 11447
+ 11413 51
+ 5 11449
= 11450 8
= 11449 1
+ 51 11395
+ 11385 11453
+ 339 216
+ 339 1
+ 51 11456
= 11455 11457
+ 10000 8
+ 10000 1
+ 5 11460
= 11459 11461
all 11462
spec 34 11385 1286
spec 11463 51 11464
spec 11458 11395 11465
+ 11395 51
+ 11385 11467
+ 11412 51
+ 339 11469
= 11470 11456
= 11469 1
+ 51 11394
+ 11385 11473
spec 11458 11394 11465
+ 11394 51
+ 11385 11476
+ 11411 51
+ 339 11478
= 11479 11456
= 11478 1
+ 51 11386
+ 11385 11482
spec 11458 11386 11465
+ 11386 51
+ 11385 11485
+ 340 51
+ 339 11487
= 11488 11456
+ 340 1
+ 1 340
= 11490 11491
spec 15 11386 1286
spec 11492 51 11493
refl 11486
law 11495
subst 11489 11485 11482 11494 11496
+ 11411 1
+ 339 11490
= 11498 11499
+ 10000 5
+ 11501 1
= 11502 11459
all 11503
spec 23 11385 1286
spec 11504 11386 11505
spec 11500 51 11506
subst 11481 11486 11483 11497 11507
subst 11481 11483 11473 11484 11508
refl 11477
law 11510
subst 11480 11476 11473 11509 11511
+ 11412 1
+ 339 11498
= 11513 11514
spec 11504 11394 11505
spec 11515 51 11516
subst 11472 11477 11474 11512 11517
subst 11472 11474 11453 11475 11518
refl 11468
law 11520
subst 11471 11467 11453 11519 11521
+ 11413 1
+ 339 11513
= 11523 11524
spec 11504 11395 11505
spec 11525 51 11526
subst 11452 11468 11454 11522 11527
subst 11452 11454 11444 11466 11528
refl 11448
law 11530
subst 11451 11447 11444 11529 11531
+ 11414 1
+ 5 11523
= 11533 11534
spec 22 11396 3235
spec 11535 51 11536
subst 11443 11448 11445 11532 11537
subst 11443 11445 11435 11446 11538
refl 11439
law 11540
subst 11442 11438 11435 11539 11541
+ 11415 1
+ 5 11533
= 11543 11544
spec 22 11397 3235
spec 11545 51 11546
subst 11434 11439 11436 11542 11547
subst 11434 11436 11426 11437 11548
refl 11430
law 11550
subst 11433 11429 11426 11549 11551
+ 11416 1
+ 5 11543
= 11553 11554
spec 22 11398 3235
spec 11555 51 11556
subst 11425 11430 11427 11552 11557
subst 11425 11427 11400 11428 11558
refl 11421
law 11560
subst 11424 11420 11400 11559 11561
+ 11417 1
+ 51 11553
= 11563 11564
spec 10049 11399 10050
spec 11565 51 11566
subst 11419 11421 11401 11562 11567
s 11400
= 1 11418
+ 11400 0
s 11571
+ 11417 0
s 11573
= 11574 193
add0 11400
law 11576
refl 11572
law 11578
subst 11575 11571 11400 11577 11579
addS 11400 0
law 11581
subst 11419 11572 11569 11580 11582
refl 11410
law 11584
subst 11570 11410 11569 11583 11585
= 11407 193
= 11406 1
+ 1 11385
+ 1 11589
+ 51 11590
* 216 11591
+ 5 339
+ 5 11593
+ 51 11594
* 3285 11595
= 11596 1
+ 1 11395
+ 11591 11598
+ 5 11412
+ 11595 11600
= 11601 1
+ 11590 11598
+ 51 11603
+ 11594 11600
+ 51 11605
= 11606 216
= 11605 1
+ 11589 11598
+ 1 11609
+ 11593 11600
+ 5 11611
= 11612 8
= 11611 1
+ 11385 11598
+ 1 11615
+ 339 11600
+ 5 11617
= 11618 8
+ 339 8
+ 5 11456
= 11620 11621
spec 11463 1 11464
spec 11622 11395 11623
refl 11616
law 11625
subst 11619 11615 11397 11624 11626
+ 11593 1
= 11628 11621
spec 22 11385 3235
spec 11629 11598 11630
subst 11614 11616 11398 11627 11631
refl 11610
law 11633
subst 11613 11609 11398 11632 11634
+ 11594 1
+ 5 11628
= 11636 11637
spec 22 11589 3235
spec 11638 11598 11639
subst 11608 11610 11399 11635 11640
refl 11604
law 11642
subst 11607 11603 11399 11641 11643
+ 11595 1
+ 51 11636
= 11645 11646
spec 10049 11590 10050
spec 11647 11598 11648
subst 11602 11604 11400 11644 11649
* 51 11591
* 1 11591
+ 11651 11652
* 51 11595
* 5 11595
+ 11654 11655
= 11656 1
+ 11591 11652
+ 11595 11655
= 11659 11645
= 11655 1
* 1 11590
+ 52 11662
* 5 11594
+ 8027 11664
= 11665 1
+ 1 11662
+ 5 11664
= 11668 8
= 11664 1
* 1 11589
+ 11385 11671
* 5 11593
+ 339 11673
= 11674 11456
* 5 8
+ 339 59
= 11676 11677
spec 73 1 8081
spec 11678 11385 11679
refl 11672
law 11681
subst 11675 11671 11394 11680 11682
spec 11678 11589 11679
subst 11670 11672 11395 11683 11684
refl 11667
law 11686
subst 11669 11662 11395 11685 11687
+ 1 11664
= 11665 11689
refl 11663
law 11691
subst 11690 52 1 8089 11692
subst 11666 11667 11598 11688 11693
spec 8096 11590 8097
subst 11661 11663 11598 11694 11695
refl 11658
law 11697
subst 11660 11652 11598 11696 11698
+ 1 11655
= 11656 11700
= 11654 1
* 51 11590
+ 10174 11703
* 51 11594
+ 10174 11705
= 11706 1
+ 51 11703
+ 51 11705
= 11709 216
= 11705 1
* 51 11589
+ 55 11712
* 51 11593
+ 1042 11714
= 11715 1
+ 1 11712
+ 5 11714
= 11718 8
= 11714 1
* 51 11385
+ 55 11721
* 51 339
+ 1042 11723
= 11724 1
+ 1 11721
+ 5 11723
= 11727 8
spec 56 11385 1286
refl 11726
law 11730
subst 11728 11721 11385 11729 11731
+ 1 11723
= 11724 11733
refl 11722
law 11735
subst 11734 55 1 3260 11736
subst 11725 11726 11589 11732 11737
spec 3267 11385 3270
subst 11720 11722 11589 11738 11739
refl 11717
law 11741
subst 11719 11712 11589 11740 11742
+ 1 11714
= 11715 11744
refl 11713
law 11746
subst 11745 55 1 3260 11747
subst 11716 11717 11590 11743 11748
spec 3267 11589 3270
subst 11711 11713 11590 11749 11750
refl 11708
law 11752
subst 11710 11703 11590 11751 11753
+ 1 11705
= 11706 11755
refl 11704
law 11757
subst 11756 10174 51 10189 11758
subst 11707 11708 11591 11754 11759
spec 10196 11590 10197
subst 11702 11704 11591 11760 11761
refl 11653
law 11763
subst 11701 11651 11591 11762 11764
subst 11657 11658 11599 11699 11765
spec 3289 1 3290
spec 3288 11591 11767
subst 11597 11653 11599 11766 11768
subst 11597 11599 11400 11650 11769
* 216 11402
* 3285 11405
= 11772 3286
= 11405 1
* 216 216
* 3285 3285
= 11776 1
+ 216 11589
spec 10048 11589 10639
* 1 216
+ 10194 11780
* 51 3285
* 5 3285
+ 11782 11783
= 11784 1
+ 216 11780
+ 3285 11783
= 11787 10047
= 11783 1
+ 52 11385
+ 8027 339
+ 1 339
= 11791 11792
refl 11790
law 11794
subst 11793 52 1 8089 11795
spec 8096 1 8097
subst 11789 11790 11589 11796 11797
refl 11786
law 11799
subst 11788 11780 11589 11798 11800
+ 1 11783
= 11784 11802
= 11782 1
+ 10174 1042
= 11805 1
= 11805 3355
refl 10195
law 11808
subst 11807 10174 51 10189 11809
subst 11806 3563 216 3593 11810
spec 10196 1 10197
subst 11804 10195 216 11811 11812
refl 11781
law 11814
subst 11803 10194 216 11813 11815
subst 11785 11786 11778 11801 11816
spec 3288 216 11767
subst 11777 11781 11778 11817 11818
subst 11777 11778 11591 11779 11819
* 216 193
* 3285 6
= 11822 3286
refl 11821
law 11824
subst 11823 193 216 3586 11825
* 1 6
= 11405 11827
refl 11402
law 11829
subst 11828 193 216 3586 11830
subst 11774 11821 11775 11826 11831
subst 11774 11775 11591 11820 11832
refl 11771
law 11834
subst 11773 11402 11591 11833 11835
* 1 11405
= 11406 11837
refl 11403
law 11839
subst 11838 193 216 3586 11840
subst 11588 11771 11592 11836 11841
subst 11588 11592 11400 11770 11842
refl 11404
law 11844
subst 11587 11403 11400 11843 11845
subst 11409 11569 11410 11586 11846
subst 11409 11410 11401 11568 11847
subst 11408 11404 11401 11848 11845
+ 51 216
+ 51 11589
* 11850 11851
+ 51 3285
+ 51 11593
* 11853 11854
= 11855 1
+ 1 11598
+ 51 11857
+ 11851 11858
+ 5 11600
+ 51 11860
+ 11854 11861
= 11862 1
+ 11589 11858
+ 51 11864
+ 11593 11861
+ 51 11866
= 11867 216
= 11866 1
+ 11385 11858
+ 1 11870
+ 339 11861
+ 5 11872
= 11873 8
= 11872 1
+ 11385 11857
+ 51 11876
+ 339 11860
+ 51 11878
= 11879 216
= 11878 1
spec 11622 11598 11623
subst 11881 11616 11398 11627 11882
refl 11877
law 11884
subst 11880 11876 11398 11883 11885
spec 11458 11857 11465
subst 11875 11877 11426 11886 11887
refl 11871
law 11889
subst 11874 11870 11426 11888 11890
spec 11629 11858 11630
subst 11869 11871 11427 11891 11892
subst 11869 11427 11400 11428 11893
refl 11865
law 11895
subst 11868 11864 11400 11894 11896
+ 11854 1
+ 51 11628
= 11898 11899
spec 10049 11589 10050
spec 11900 11858 11901
subst 11863 11865 11401 11897 11902
* 51 11851
* 216 11851
+ 11904 11905
* 51 11854
* 3285 11854
+ 11907 11908
= 11909 1
+ 11851 11905
+ 11854 11908
= 11912 11898
= 11908 1
+ 1 11394
+ 11851 11915
+ 5 11411
+ 11854 11917
= 11918 1
+ 11589 11915
+ 51 11920
+ 11593 11917
+ 51 11922
= 11923 216
= 11922 1
+ 11385 11915
+ 1 11926
+ 339 11917
+ 5 11928
= 11929 8
spec 11622 11394 11623
refl 11927
law 11932
subst 11930 11926 11598 11931 11933
spec 11629 11915 11630
subst 11925 11927 11857 11934 11935
refl 11921
law 11937
subst 11924 11920 11857 11936 11938
spec 11900 11915 11901
subst 11919 11921 11858 11939 11940
* 1 11851
+ 11904 11942
* 5 11854
+ 11907 11944
= 11945 1
+ 11851 11942
+ 11854 11944
= 11948 11898
= 11944 1
+ 52 11671
+ 8027 11673
= 11952 1
+ 1 11671
+ 5 11673
= 11955 8
refl 11954
law 11957
subst 11956 11671 11394 11680 11958
+ 1 11673
= 11952 11960
refl 11951
law 11962
subst 11961 52 1 8089 11963
subst 11953 11954 11915 11959 11964
spec 8096 11589 8097
subst 11950 11951 11915 11965 11966
refl 11947
law 11968
subst 11949 11942 11915 11967 11969
+ 1 11944
= 11945 11971
= 11907 1
+ 10174 11712
+ 10174 11714
= 11975 1
+ 51 11712
+ 51 11714
= 11978 216
refl 11977
law 11980
subst 11979 11712 11589 11740 11981
= 11975 11744
refl 11974
law 11984
subst 11983 10174 51 10189 11985
subst 11976 11977 11851 11982 11986
spec 10196 11589 10197
subst 11973 11974 11851 11987 11988
refl 11943
law 11990
subst 11972 11904 11851 11989 11991
subst 11946 11947 11916 11970 11992
spec 3288 11851 11767
subst 11914 11943 11916 11993 11994
subst 11914 11916 11858 11941 11995
refl 11911
law 11997
subst 11913 11905 11858 11996 11998
+ 1 11908
= 11909 12000
refl 11906
law 12002
subst 12001 11904 11851 11989 12003
subst 11910 11911 11859 11999 12004
* 11853 1
+ 55 3286
= 12006 12007
spec 3289 216 3290
spec 12008 11851 12009
subst 11856 11906 11859 12005 12010
subst 11856 11859 11401 11903 12011
* 193 1
s 12013
* 11850 12014
* 11853 11391
= 12016 12006
= 11391 1
+ 11589 51
+ 11593 51
= 12020 1
+ 51 11385
+ 1 12022
spec 9502 11385 9504
+ 11385 51
+ 1 12025
+ 339 51
+ 5 12027
= 12028 8
= 11456 11792
spec 15 11385 1286
spec 12030 51 12031
refl 12026
law 12033
subst 12029 12025 12022 12032 12034
spec 11629 51 11630
subst 12021 12026 12023 12035 12036
subst 12021 12023 11851 12024 12037
s 11589
= 1 12020
+ 11589 0
s 12041
+ 11593 0
s 12043
= 12044 193
add0 11589
law 12046
refl 12042
law 12048
subst 12045 12041 11589 12047 12049
addS 11589 0
law 12051
subst 12021 12042 12039 12050 12052
refl 12019
law 12054
subst 12040 12019 12039 12053 12055
= 11391 193
= 11390 1
* 216 1
* 3285 5
= 12060 1
+ 55 11385
+ 1042 339
= 12063 11792
refl 12062
law 12065
subst 12064 55 1 3260 12066
spec 3288 1 11767
subst 12061 12062 11589 12067 12068
= 11390 64
refl 12013
law 12071
subst 12070 193 216 3586 12072
subst 12058 12059 11589 12069 12073
refl 12014
law 12075
subst 12057 12013 11589 12074 12076
subst 12018 12039 12019 12056 12077
subst 12018 12019 11851 12038 12078
refl 12015
law 12080
subst 12017 12014 11851 12079 12081
* 1 11391
= 11392 12083
s 193
= 3527 1
+ 216 51
+ 3285 51
= 12088 1
+ 51 3567
+ 51 3570
= 12091 216
refl 12090
law 12093
subst 12092 3567 216 3569 12094
spec 10048 51 10639
subst 12089 12090 11850 12095 12096
s 216
= 1 12088
+ 216 0
s 12100
+ 3285 0
s 12102
= 12103 193
add0 216
law 12105
refl 12101
law 12107
subst 12104 12100 216 12106 12108
addS 216 0
law 12110
subst 12089 12101 12098 12109 12111
refl 12087
law 12113
subst 12099 12087 12098 12112 12114
= 3527 193
refl 12085
law 12117
subst 12116 193 216 3586 12118
subst 12086 12098 12087 12115 12119
subst 12086 12087 11850 12097 12120
* 12085 12014
refl 12122
law 12123
subst 12084 12085 11850 12121 12124
subst 11393 12015 11852 12082 12125
subst 11393 11852 11401 12012 12126
subst 11393 11401 11404 11849 12127
subst 11388 193 5 11389 12128
mp 11381 11382 12129
intro 12130
mp 11378 1286 12131
intro 12132
gen 12133
mp 196 11372 12134
intro 12135
dne 12136
intro 12137
gen 12138
mp 347 11370 12139
intro 12140
spec 198 1 1286
imp 229 5034
spec 189 0 1286
spec 12143 1 12144
mp 229 12145 1286
subst 1066 1 0 1286 3819
mp 2534 12146 12147
intro 12148
mp 192 12142 12149
intro 12150
gen 12151
mp 338 12141 12152
intro 12153
imp 316 89
all 12155
= 6682 17
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 616 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
* 193 5
spec 300 12167 1286
spec 12166 17 12168
imp 624 89
all 12170
imp 12171 89
spec 12170 1 1286
imp 6689 624
* 381 1
+ 12175 5
= 12176 512
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
imp 1032 12181
imp 12182 89
imp 12183 1041
all 12184
= 309 519
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
imp 307 12190
imp 12191 89
= 519 318
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 307 12197
imp 12198 89
imp 12192 12199
all 12200
all 12201
spec 329 112 1286
spec 12202 17 12203
spec 12185 5 12204
spec 12174 1 12205
mp 316 12206 1286
mp 325 12173 12207
intro 12208
mp 12172 1286 12209
intro 12210
gen 12211
mp 12156 12169 12212
intro 12213
dne 12214
gen 12215
gen 12216
gen 12217
mp 336 12154 12218
intro 12219
mp 315 1286 6812
intro 12221
dne 12222
mp 307 1286 12223
mp 313 1286 1286
intro 12225
intro 12226
mp 315 1286 12227
intro 12228
dne 12229
spec 464 1 1286
= 1 6825
subst 12232 309 127 1286 6833
subst 5381 309 318 6834 12233
mp 319 12231 12234
intro 12235
mp 466 1286 12236
intro 12237
gen 12238
mp 312 12230 12239
intro 12240
dne 12241
mp 322 12224 12242
intro 12243
intro 12244
gen 12245
gen 12246
gen 12247
gen 12248
mp 330 12220 12249
intro 12250
= 289 168
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 287 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 299 12261
all 12262
= 7 168
imp 12264 89
all 12265
imp 12266 89
+ 5405 5
= 12268 0
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
imp 12267 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
ind 299
+ 58 0
= 12280 0
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
imp 220 12285
imp 12286 89
spec 12276 0 1286
mp 220 1286 10579
* 193 0
+ 12290 0
= 12291 0
spec 12282 0 1286
* 6 0
+ 12294 0
= 12295 1
mul0 193
law 12297
add0 12290
law 12299
subst 12296 12290 0 12298 12300
mp 12292 12293 12301
intro 12302
mp 12284 12289 12303
intro 12304
mp 12287 12288 12305
intro 12306
mp 12278 12279 12307
+ 571 5
= 12309 283
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 9670 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
mp 293 1286 1286
intro 12320
intro 12321
mp 295 1286 12322
intro 12323
dne 12324
+ 6864 5
= 12326 561
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
imp 9760 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
= 6 283
imp 12337 89
+ 1046 1
= 12339 561
imp 12340 89
all 12341
imp 12342 89
+ 571 168
= 12344 283
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 12343 12349
imp 12350 89
spec 12334 6 1286
imp 10613 89
+ 1237 1
= 12354 5
imp 12355 89
all 12356
imp 12357 89
imp 12353 12358
imp 1423 12359
spec 210 6 1286
spec 12360 283 12361
mp 1371 12362 1286
mp 12338 12363 1286
mp 12343 1286 12364
+ 288 6
= 12366 168
spec 12346 1 1286
+ 568 168
= 12369 1
s 289
s 6855
= 12372 193
refl 12371
law 12374
subst 12373 289 17 1286 12375
addS 288 5
law 12377
subst 12370 12371 168 12376 12378
mp 12367 12368 12379
intro 12380
mp 12348 12365 12381
intro 12382
mp 12351 12352 12383
intro 12384
mp 12336 1286 12385
intro 12386
+ 571 0
= 12388 283
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 5332 12393
imp 12394 89
spec 12334 0 1286
spec 220 112 1286
mp 5332 1286 12397
* 283 193
+ 12399 0
= 12400 168
spec 12390 193 1286
+ 7278 0
= 12403 1
+ 288 283
= 7122 1
+ 64 1
+ 64 168
= 12407 12408
= 1 561
= 1 168
refl 6
law 12412
subst 12411 6 283 1286 12413
refl 283
law 12415
subst 12410 283 6 12414 12416
+ 58 6
refl 12418
law 12419
subst 12409 6 283 12417 12420
subst 12406 12366 168 12379 12421
mulS 283 1
law 12423
add0 12399
law 12425
subst 12404 12399 12405 12424 12426
subst 12404 12405 168 12422 12427
mp 12401 12402 12428
intro 12429
mp 12392 12398 12430
intro 12431
mp 12395 12396 12432
intro 12433
mp 12336 1286 12434
intro 12435
mp 12338 12387 12436
intro 12437
dne 12438
mp 12336 1286 12439
intro 12440
gen 12441
mp 292 12325 12442
intro 12443
dne 12444
intro 12445
mp 295 1286 7011
intro 12447
dne 12448
mp 287 12446 12449
mp 12319 1286 12450
intro 12451
gen 12452
mp 298 1286 12453
intro 12454
dne 12455
intro 12456
gen 12457
mp 12263 12308 12458
gen 12459
mp 301 12251 12460
intro 12461
= 8 283
imp 12463 89
all 12464
imp 12465 89
imp 12466 268
imp 229 12467
all 12468
imp 12469 272
imp 12470 89
imp 12471 89
imp 229 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 280 12477
all 12478
= 8 0
imp 12480 89
all 12481
imp 12482 89
imp 12483 268
imp 229 12484
all 12485
imp 12486 200
imp 12487 89
imp 12488 89
imp 229 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
ind 280
= 59 168
imp 12496 89
all 12497
imp 12498 89
imp 12483 12499
imp 229 12500
all 12501
imp 102 89
imp 12502 12503
imp 12504 89
imp 12505 89
imp 220 12506
imp 12507 89
spec 12492 193 1286
= 216 0
imp 12510 89
all 12511
imp 12512 89
spec 181 0 1286
spec 5337 1 5338
spec 5336 0 12515
mp 229 12516 1286
mp 12483 12517 1286
mp 12513 12514 12518
intro 12519
dne 12520
intro 12521
intro 12522
gen 12523
mp 12502 1286 12524
mp 102 12525 3625
intro 12526
mp 12505 12289 12527
intro 12528
mp 12508 12509 12529
intro 12530
mp 12494 12495 12531
= 8 561
imp 12533 89
all 12534
imp 12535 89
imp 12536 268
imp 229 12537
all 12538
imp 635 89
imp 12539 12540
imp 12541 89
imp 12542 89
imp 229 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
* 5 168
= 216 12549
imp 12550 89
all 12551
imp 12552 89
* 17 283
= 59 12554
imp 12555 89
all 12556
imp 12557 89
imp 12466 12558
imp 229 12559
all 12560
= 113 12549
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
imp 12561 12566
imp 12567 89
imp 12568 89
imp 12553 12569
imp 12570 89
spec 12546 11827 1286
= 216 168
imp 12573 89
all 12574
imp 12575 89
spec 236 1 1286
spec 235 6 12577
mp 229 12578 1286
spec 220 5 1286
mp 12576 12579 12580
mp 12553 1286 12581
imp 12411 89
= 70 112
imp 12584 89
all 12585
imp 12586 89
= 70 148
imp 12588 89
all 12589
imp 12590 89
imp 12587 12591
spec 249 1 1286
spec 248 5 12593
spec 12592 168 12594
imp 363 416
imp 229 12596
spec 12597 1 1286
mp 229 12598 1286
spec 251 17 9878
spec 209 168 7384
mp 12466 12601 1286
mp 12583 12602 1286
mp 287 12600 12603
mp 264 12599 12604
mp 268 12595 12605
mp 12558 1286 12606
intro 12607
= 64 12549
spec 12556 5 1286
= 5071 12554
subst 1066 1 168 1286 3819
* 1 283
= 288 12613
spec 66 168 1286
spec 12614 5 12615
subst 12611 168 1 12612 12616
mp 12609 12610 12617
intro 12618
mp 12558 1286 12619
intro 12620
mp 12583 12608 12621
intro 12622
dne 12623
intro 12624
intro 12625
gen 12626
mp 12561 1286 12627
= 8 12549
imp 12629 89
all 12630
imp 12631 89
spec 1921 1 1922
spec 2093 11827 12633
mp 121 12634 1286
spec 259 1 1286
spec 258 6 12636
mp 12576 12637 12580
mp 12632 12635 12638
mp 12565 12628 12639
intro 12640
mp 12568 12582 12641
intro 12642
mp 12571 12572 12643
intro 12644
intro 12645
mp 121 1286 1286
intro 12647
intro 12648
mp 273 1286 12649
intro 12650
dne 12651
mp 121 12646 12652
intro 12653
mp 271 1286 1286
intro 12655
intro 12656
mp 273 1286 12657
intro 12658
dne 12659
mp 271 12654 12660
intro 12661
mp 274 1286 1286
intro 12663
intro 12664
mp 276 1286 12665
intro 12666
dne 12667
mp 274 12662 12668
intro 12669
mp 276 1286 6088
intro 12671
dne 12672
mp 229 12670 12673
intro 12674
mp 277 12675 1286
mp 12548 1286 12676
intro 12677
gen 12678
mp 279 1286 12679
intro 12680
dne 12681
intro 12682
gen 12683
mp 12479 12532 12684
gen 12685
mp 282 12462 12686
intro 12687
+ 8030 1
= 12689 69
imp 12690 89
all 12691
imp 12692 89
= 25 8030
imp 12694 89
all 12695
imp 12696 89
= 113 8862
imp 12698 89
all 12699
imp 12700 89
+ 8862 1
= 12702 5
imp 12703 89
all 12704
imp 12705 89
imp 12706 121
imp 12701 12707
spec 2094 8027 2095
spec 12708 59 12709
= 5 8027
spec 2099 8027 2100
= 1 8030
refl 8027
law 12714
subst 12713 8027 5 8053 12715
mp 12711 12712 12716
mp 12697 12710 12717
= 12702 148
imp 12719 89
all 12720
imp 12721 89
imp 229 12722
imp 1346 12723
= 147 731
imp 12725 89
all 12726
imp 12727 89
imp 108 12728
imp 3705 12729
all 12730
= 4964 148
imp 12732 89
all 12733
imp 12734 89
imp 108 12735
imp 5376 12736
all 12737
all 12738
spec 157 5 1286
spec 12739 5 12740
spec 12731 51 12741
spec 12724 1 12742
mp 2165 12743 2202
mp 229 12744 1286
mp 12693 12718 12745
intro 12746
gen 12747
gen 12748
mp 260 12688 12749
intro 12750
+ 10615 1
= 12752 3570
imp 12753 89
all 12754
imp 12755 89
= 8740 18
imp 12757 89
all 12758
imp 12759 89
imp 12760 2091
all 12761
spec 166 5 1286
spec 12762 1 12763
spec 164 51 12764
= 169 3570
imp 12766 89
all 12767
imp 12768 89
= 12752 168
imp 12770 89
all 12771
imp 12772 89
+ 9024 1
= 12774 283
imp 12775 89
all 12776
imp 12777 89
= 12774 5
imp 12779 89
all 12780
imp 12781 89
imp 1423 12782
imp 12778 12783
+ 8200 1
= 12785 17
imp 12786 89
all 12787
imp 12788 89
= 12785 5
imp 12790 89
all 12791
imp 12792 89
imp 108 12793
imp 12789 12794
all 12795
spec 125 3570 1286
spec 12796 6 12797
spec 12784 3567 12798
= 3570 6
imp 10617 12782
spec 110 3570 1286
spec 12801 6 12802
subst 12411 6 3285 10632 12413
subst 10617 3285 6 12804 10614
mp 12800 12803 12805
mp 12773 12799 12806
= 7 3570
imp 12808 89
all 12809
imp 12810 89
imp 186 1423
imp 5389 12812
spec 1436 193 1437
spec 12813 3567 12814
mp 173 12815 1286
= 193 3567
imp 3566 186
spec 110 193 1286
spec 12818 3567 12819
subst 3571 3567 216 3569 3584
subst 3566 216 3567 12821 3586
mp 12817 12820 12822
mp 12811 12816 12823
mp 12769 12807 12824
mp 12756 12765 12825
intro 12826
gen 12827
gen 12828
mp 253 12751 12829
intro 12830
= 4938 348
imp 12832 89
all 12833
imp 12834 89
* 112 64
= 12836 69
spec 12833 64 1286
* 127 8674
= 12839 1
* 238 5
* 731 17
= 12842 5071
refl 12841
law 12844
subst 12843 238 17 1286 12845
= 1 12842
spec 9380 1 9381
spec 8907 5 12848
subst 12847 12841 12836 12849 12845
subst 12840 12841 69 12846 12850
mp 12837 12838 12851
intro 12852
mp 12835 1286 12853
intro 12854
gen 12855
mp 241 1286 12856
intro 12857
dne 12858
intro 12859
gen 12860
gen 12861
gen 12862
mp 250 12831 12863
intro 12864
+ 10174 1
= 12866 69
imp 12867 89
all 12868
imp 12869 89
= 216 10174
imp 12871 89
all 12872
imp 12873 89
= 12866 5
imp 12875 89
all 12876
imp 12877 89
imp 12878 229
imp 12874 12879
spec 5337 10174 5338
spec 12880 59 12881
= 51 10174
= 51 1
imp 12884 229
spec 110 51 1286
spec 12885 10174 12886
= 1 10174
refl 10174
law 12889
subst 12888 10174 51 10189 12890
mp 12883 12887 12891
mp 12874 12882 12892
= 12866 148
imp 12894 89
all 12895
imp 12896 89
imp 229 12897
imp 493 12898
= 2068 731
imp 12900 89
all 12901
imp 12902 89
imp 108 12903
imp 359 12904
all 12905
spec 2196 5 2197
spec 12906 51 12907
spec 12899 1 12908
mp 225 12909 1286
mp 229 12910 1286
mp 12870 12893 12911
intro 12912
intro 12913
gen 12914
gen 12915
mp 237 12865 12916
intro 12917
spec 5341 1 5342
mp 97 12919 9652
gen 12920
mp 221 12918 12921
intro 12922
spec 1436 1 1437
spec 9646 5 12924
spec 6461 1 6462
mp 108 12926 1286
mp 187 12927 1286
mp 186 12925 12928
mp 204 12929 1286
mp 1410 1411 12930
intro 12931
dne 12932
intro 12933
intro 12934
gen 12935
gen 12936
mp 215 12923 12937
intro 12938
mp 192 12142 1286
= 562 112
imp 12941 89
all 12942
imp 12943 89
spec 12942 1 1286
+ 561 5
= 12946 1
= 1 133
refl 135
law 12949
subst 12948 135 17 1286 12950
subst 769 17 135 12951 2355
= 12946 128
+ 51 5936
+ 112 193
+ 127 6
= 1 12956
= 12956 1
+ 112 216
+ 127 3285
= 12960 1
+ 51 113
+ 51 5741
= 12963 216
spec 8423 1 8424
refl 12962
law 12966
subst 12964 113 5936 12965 12967
+ 127 216
+ 51 128
= 12969 12970
spec 8435 51 8436
spec 12971 1 12972
subst 12961 12962 12954 12968 12973
= 12956 128
refl 12955
law 12976
subst 12975 193 216 3586 12977
subst 12958 12959 12954 12974 12978
subst 12957 12955 12954 12979 12977
+ 8817 1
+ 8176 5
= 12982 1
+ 8176 1
= 12984 12970
spec 10049 112 10050
spec 12985 1 12986
subst 12983 12962 12954 12968 12987
= 12946 13
refl 665
law 12990
subst 12989 283 8817 9042 12991
subst 12947 12981 12954 12988 12992
subst 12947 12954 12955 12980 12993
subst 12953 193 5 11389 12994
subst 12947 135 17 12952 12995
mp 9641 12945 12996
intro 12997
mp 12944 1286 12998
intro 12999
gen 13000
mp 196 12940 13001
intro 13002
dne 13003
mp 9644 1286 13004
intro 13005
= 112 113
= 1 9028
refl 10618
law 13009
subst 13008 10618 17 11009 13010
subst 13007 0 1 12147 13011
subst 2278 25 5 1286 13012
mp 37 1286 13013
intro 13014
dne 13015
mp 9644 1286 13016
intro 13017
mp 192 13006 13018
intro 13019
dne 13020
mp 9644 1286 13021
intro 13022
gen 13023
mp 107 1286 13024
intro 13025
dne 13026
intro 13027
intro 13028
gen 13029
gen 13030
mp 211 12939 13031
intro 13032
imp 186 89
= 8 168
imp 13035 89
all 13036
imp 13037 89
imp 13034 13038
all 13039
imp 206 13040
all 13041
imp 97 89
imp 13043 12483
all 13044
ind 206
mp 97 1286 9652
intro 13047
dne 13048
intro 13049
gen 13050
mp 13045 13046 13051
= 25 283
imp 13053 89
all 13054
imp 13055 89
spec 175 1 1286
spec 174 17 13057
imp 12540 363
spec 13059 1 1286
imp 635 5360
spec 175 17 1286
spec 13061 1 13062
mp 121 13063 1286
subst 1433 193 5 11389 13064
mp 9644 1286 13065
intro 13066
mp 272 13060 13067
mp 264 13058 13068
subst 12536 193 5 11389 13069
mp 13056 1286 13070
intro 13071
gen 13072
mp 196 12940 13073
intro 13074
dne 13075
mp 13038 1286 13076
intro 13077
spec 97 6 1286
subst 12466 0 1 12147 13079
mp 13038 1286 13080
intro 13081
mp 192 13078 13082
intro 13083
dne 13084
intro 13085
gen 13086
intro 13087
gen 13088
mp 13042 13052 13089
mp 207 13033 13090
intro 13091
= 193 0
imp 13093 89
= 6 193
imp 13095 89
all 13096
imp 13097 89
imp 13094 13098
imp 198 13099
all 13100
= 0 0
imp 13102 89
= 0 193
imp 13104 89
all 13105
imp 13106 89
imp 13103 13107
ind 198
mp 13102 1286 5042
intro 13110
dne 13111
intro 13112
mp 13108 13109 13113
= 193 193
spec 13096 1 1286
mp 13115 13116 3588
intro 13117
intro 13118
intro 13119
gen 13120
mp 13101 13114 13121
mp 199 13092 13122
intro 13123
mp 186 12925 1286
spec 110 1 1286
spec 109 5 13126
subst 3163 5 1 1286 3199
mp 1066 13127 13128
mp 204 13125 13129
mp 1410 1411 13130
intro 13131
intro 13132
gen 13133
gen 13134
mp 190 13124 13135
intro 13136
nz 1
law 13138
+ 5 193
= 13140 3574
+ 1 6
= 13142 3439
= 6 0
imp 13143 13144
+ 1 168
= 13146 13
= 168 5
imp 13147 13148
all 13149
spec 46 193 1286
spec 13150 0 13151
spec 13145 5 13152
+ 17 6
= 13154 1
= 1 10618
refl 3574
law 13157
subst 13156 3574 5 10622 13158
subst 10597 5 3574 13159 1286
+ 17 3285
= 13161 1
+ 17 216
= 13163 10607
spec 8276 51 8277
spec 13164 1 13165
subst 13162 9501 10594 10605 13166
= 13154 25
refl 13140
law 13169
subst 13168 193 216 3586 13170
subst 13155 9500 10594 13167 13171
subst 13155 10594 7 10637 13172
subst 13155 7 3574 13160 13173
mp 13141 13153 13174
mp 13093 13139 13175
mp 89 1286 13176
intro 13177
gen 13178
mp 179 1286 13179
intro 13180
dne 13181
intro 13182
gen 13183
mp 182 13137 13184
intro 13185
spec 5387 1 1286
+ 283 5
= 13188 193
= 1 135
refl 25
law 13191
subst 13190 25 5 1286 13192
subst 3163 5 25 13193 3199
= 13188 1
+ 51 42
s 25
s 135
= 1 13198
= 13198 1
+ 42 51
+ 1157 51
= 13202 1
+ 1 10598
spec 9502 17 9504
+ 1 10615
+ 5 9024
= 13207 8
refl 13206
law 13209
subst 13208 10615 10598 11004 13210
spec 3234 51 3236
subst 13203 13206 13204 13211 13212
subst 13203 13204 13196 13205 13213
s 42
= 1 13202
+ 42 0
s 13217
+ 1157 0
s 13219
= 13220 193
add0 42
law 13222
refl 13218
law 13224
subst 13221 13217 42 13223 13225
addS 42 0
law 13227
subst 13203 13218 13215 13226 13228
refl 13201
law 13230
subst 13216 13201 13215 13229 13231
= 13198 193
spec 5937 1 5938
refl 13197
law 13235
subst 13233 25 42 13234 13236
subst 13200 13215 13201 13232 13237
subst 13200 13201 13196 13214 13238
subst 13199 13197 13196 13239 13236
+ 8817 5
= 13241 1
+ 51 135
= 13243 216
refl 10607
law 13245
subst 13244 25 42 13234 13246
= 12981 12962
spec 10049 17 10050
spec 13248 1 13249
subst 13242 10607 13196 13247 13250
= 13188 13
refl 169
law 13253
subst 13252 168 10598 11019 13254
subst 13195 10606 13196 13251 13255
subst 13195 13196 13197 13240 13256
subst 13189 25 5 13194 13257
mp 170 13187 13258
intro 13259
mp 5389 1286 13260
intro 13261
gen 13262
mp 107 1286 13263
intro 13264
dne 13265
intro 13266
gen 13267
gen 13268
mp 176 13186 13269
intro 13270
spec 130 1 1286
+ 113 5
= 13273 18
= 8740 113
= 5741 112
imp 13275 13276
= 5592 8
= 5591 5
imp 13278 13279
all 13280
spec 40 113 1286
spec 13281 17 13282
spec 13277 5 13283
+ 5741 17
= 13285 1
+ 1 1157
+ 133 5
= 1 13288
= 13288 1
+ 3138 5
= 13291 1
+ 5 5936
spec 32 112 8292
+ 17 5741
= 13295 25
refl 3221
law 13297
subst 13296 113 5936 12965 13298
+ 3138 1
+ 17 128
= 13300 13301
spec 7934 112 7935
spec 13302 1 13303
subst 13292 3221 13293 13299 13304
subst 13292 13293 13287 13294 13305
= 13288 13
spec 8423 5 8424
refl 159
law 13309
subst 13307 135 1157 13308 13310
subst 13290 3233 13287 13306 13311
subst 13289 159 13287 13312 13310
+ 5936 5
+ 2889 17
= 13315 1
+ 1 135
+ 5 133
= 13318 8
refl 13317
law 13320
subst 13319 135 1157 13308 13321
+ 2889 1
= 13323 3224
spec 22 112 3235
spec 13324 5 13325
subst 13316 13317 13287 13322 13326
= 13285 42
refl 13273
law 13329
subst 13328 113 5936 12965 13330
subst 13286 13314 13287 13327 13331
subst 13286 13287 159 13313 13332
subst 13286 159 18 1286 13333
mp 13274 13284 13334
mp 114 13272 13335
intro 13336
mp 132 1286 13337
intro 13338
gen 13339
mp 162 1286 13340
intro 13341
dne 13342
intro 13343
gen 13344
gen 13345
gen 13346
mp 167 13271 13347
intro 13348
* 364 112
+ 13350 1
= 13351 146
imp 13352 89
all 13353
imp 13354 89
* 512 127
+ 13356 1
= 13357 13350
imp 13358 89
all 13359
imp 13360 89
+ 8650 4938
+ 13350 13362
= 13363 146
spec 13359 13362 1286
+ 8675 64
+ 13356 13366
= 13367 3333
= 1 7819
refl 475
law 13370
subst 13369 475 127 1286 13371
subst 4976 127 475 13372 5511
* 7819 5
+ 8675 13374
+ 13356 13375
* 7819 1
= 13376 13377
= 1 5741
refl 113
law 13380
subst 13379 113 17 1286 13381
subst 769 17 113 13382 2355
= 13376 1
+ 8650 8788
+ 5564 13385
+ 64 13386
* 475 113
* 7819 5741
= 1 13389
= 13389 1
+ 5 364
* 13392 5936
+ 17 512
* 13394 2889
= 13395 1
+ 64 8650
+ 5564 8788
+ 13397 13398
+ 8674 8675
* 127 512
+ 7878 13401
+ 13400 13402
= 13403 1
+ 8650 13398
+ 64 13405
+ 8675 13402
+ 8674 13407
= 13408 8693
+ 8675 7905
+ 7878 10034
= 13410 13411
spec 11063 5564 11064
spec 13412 8788 13413
refl 13406
law 13415
subst 13409 13405 13386 13414 13416
+ 13400 1
+ 8674 10034
= 13418 13419
spec 8808 8650 8809
spec 13420 13398 13421
subst 13404 13406 13387 13417 13422
* 5 5936
* 364 5936
+ 13424 13425
* 17 2889
* 512 2889
+ 13427 13428
= 13429 1
+ 13397 13425
+ 13400 13428
= 13432 13418
= 13428 1
+ 4978 13350
+ 5160 13356
= 13436 1
+ 5564 13350
+ 7878 13356
= 13439 7905
spec 8506 112 8507
refl 13438
law 13442
subst 13440 13350 8788 13441 13443
+ 1 13356
= 13436 13445
refl 13435
law 13447
subst 13446 4978 5564 8508 13448
subst 13437 13438 13398 13444 13449
* 512 8
+ 5160 8505
= 13451 13452
* 519 8
+ 1564 11207
= 13454 13455
all 13456
spec 74 364 1286
spec 13457 1 13458
spec 13453 112 13459
subst 13434 13435 13398 13450 13460
refl 13431
law 13462
subst 13433 13425 13398 13461 13463
+ 1 13428
= 13429 13465
= 13427 1
+ 59 8650
+ 69 8675
= 13469 10883
refl 13468
law 13471
subst 13470 59 64 10094 13472
spec 8044 1 8045
spec 72 112 13474
subst 13467 13468 13397 13473 13475
refl 13426
law 13477
subst 13466 13424 13397 13476 13478
subst 13430 13431 13399 13464 13479
* 13394 1
+ 70 8505
= 13481 13482
* 135 1
+ 238 59
= 13484 13485
all 13486
spec 80 5 1286
spec 13487 364 13488
spec 13483 5936 13489
subst 13396 13426 13399 13480 13490
subst 13396 13399 13387 13423 13491
* 13392 113
* 13394 5741
= 13494 13481
refl 13493
law 13496
subst 13495 113 5936 12965 13497
* 1 5741
= 13389 13499
spec 8138 5 8139
refl 13388
law 13502
subst 13500 475 13392 13501 13503
subst 13391 13493 13393 13498 13504
subst 13391 13393 13387 13492 13505
subst 13390 13388 13387 13506 13503
+ 5564 8650
+ 64 13508
+ 8788 13509
+ 7878 8675
+ 8674 13511
+ 13401 13512
= 13513 1
+ 8788 13508
+ 64 13515
+ 13401 13511
+ 8674 13517
= 13518 8693
= 13517 1
+ 8788 8650
+ 5564 13521
+ 13401 8675
+ 7878 13523
= 13524 7905
+ 13401 1
+ 1 13401
= 13526 13527
spec 15 8788 1286
spec 13528 8650 13529
refl 13522
law 13531
subst 13525 13521 13385 13530 13532
+ 13401 7905
+ 7878 13526
= 13534 13535
* 364 519
+ 13537 8
+ 13537 1
+ 5 13539
= 13538 13540
all 13541
spec 34 8788 1286
spec 13542 5564 13543
spec 13536 8650 13544
subst 13520 13522 13386 13533 13545
refl 13516
law 13547
subst 13519 13515 13386 13546 13548
+ 13401 8693
+ 8674 13526
= 13550 13551
spec 13542 64 13543
spec 13552 13508 13553
subst 13514 13516 13387 13549 13554
* 475 1
+ 8650 13556
+ 8788 13557
+ 13401 13375
= 13559 13526
= 13375 1
+ 64 5564
+ 8650 13562
+ 8674 7878
+ 8675 13564
= 13565 1
+ 8650 5564
+ 64 13567
+ 8675 7878
+ 8674 13569
= 13570 8693
spec 10884 5564 10885
refl 13568
law 13573
subst 13571 13567 13508 13572 13574
+ 8675 8693
= 13576 13419
spec 11063 64 11064
spec 13577 5564 13578
subst 13566 13568 13509 13575 13579
= 13375 10034
= 13374 1
* 13392 1
* 13394 5
= 13584 1
+ 59 4978
+ 69 5160
= 13587 1
+ 64 4978
+ 8674 5160
= 13590 8693
refl 13589
law 13592
subst 13591 4978 5564 8508 13593
= 13587 8512
refl 13586
law 13596
subst 13595 59 64 10094 13597
subst 13588 13589 13562 13594 13598
spec 13483 1 13489
subst 13585 13586 13562 13599 13600
= 13374 64
refl 13556
law 13603
subst 13602 475 13392 13501 13604
subst 13582 13583 13562 13601 13605
refl 13557
law 13607
subst 13581 13556 13562 13606 13608
subst 13561 13563 13509 13580 13609
refl 13558
law 13611
subst 13560 13557 13509 13610 13612
+ 1 13375
= 13376 13614
+ 13350 13557
refl 13616
law 13617
subst 13615 13350 8788 13441 13618
subst 13384 13558 13510 13613 13619
subst 13384 13510 13387 13555 13620
subst 13384 13387 13388 13507 13621
subst 13378 113 17 13383 13622
subst 13368 475 127 13373 13623
mp 13364 13365 13624
intro 13625
mp 13361 1286 13626
intro 13627
gen 13628
mp 116 1286 13629
intro 13630
dne 13631
mp 13355 1286 13632
intro 13633
gen 13634
mp 131 1286 13635
intro 13636
dne 13637
intro 13638
intro 13639
gen 13640
gen 13641
gen 13642
gen 13643
mp 158 13349 13644
intro 13645
+ 364 112
+ 13647 1
= 13648 133
imp 13649 89
all 13650
imp 13651 89
+ 512 127
+ 13653 1
= 13654 13647
imp 13655 89
all 13656
imp 13657 89
+ 13647 8
= 13659 133
spec 13656 8 1286
+ 13653 18
= 13662 5936
+ 7819 1
= 13662 13664
= 13662 1
+ 112 364
+ 5 13667
+ 1 13668
+ 475 113
+ 7819 5741
= 1 13671
= 13671 1
+ 13392 5936
+ 13394 2889
= 13675 1
+ 1 13667
+ 5 13677
spec 32 13667 8292
+ 364 5936
+ 5 13680
+ 512 2889
+ 17 13682
= 13683 25
= 13682 1
+ 1 13647
+ 5 13653
= 13687 8
spec 8138 112 8139
refl 13686
law 13690
subst 13688 13647 13667 13689 13691
+ 512 8
+ 5 1989
= 13693 13694
+ 519 8
+ 5 1998
= 13696 13697
all 13698
spec 34 364 1286
spec 13699 1 13700
spec 13695 112 13701
subst 13685 13686 13677 13692 13702
refl 13681
law 13704
subst 13684 13680 13677 13703 13705
+ 13394 1
+ 17 1989
= 13707 13708
spec 7934 364 7935
spec 13709 5936 13710
subst 13676 13681 13678 13706 13711
subst 13676 13678 13669 13679 13712
+ 13392 113
+ 13394 5741
= 13715 13707
refl 13714
law 13717
subst 13716 113 5936 12965 13718
+ 1 5741
= 13671 13720
refl 13670
law 13722
subst 13721 475 13392 13501 13723
subst 13673 13714 13674 13719 13724
subst 13673 13674 13669 13713 13725
subst 13672 13670 13669 13726 13723
+ 13667 13
+ 127 512
+ 13729 7985
= 13730 1
+ 1 13392
+ 112 13732
+ 5 13394
+ 127 13734
= 13735 1
+ 112 13392
+ 1 13737
+ 127 13394
+ 5 13739
= 13740 8
+ 127 25
= 13742 13301
spec 8435 5 8436
spec 13743 364 13744
refl 13738
law 13746
subst 13741 13737 13668 13745 13747
spec 3225 13392 8443
subst 13736 13738 13669 13748 13749
+ 364 13
+ 112 13751
+ 512 7985
+ 127 13753
= 13754 128
= 13753 1
+ 1 475
+ 5 7819
= 13758 8
refl 13757
law 13760
subst 13759 475 13392 13501 13761
spec 13695 5 13701
subst 13756 13757 13732 13762 13763
refl 13752
law 13765
subst 13755 13751 13732 13764 13766
+ 13729 1
+ 127 1989
= 13768 13769
+ 475 1
= 13771 8432
all 13772
spec 23 112 1286
spec 13773 364 13774
spec 13770 13 13775
subst 13731 13752 13733 13767 13776
subst 13731 13733 13669 13750 13777
+ 13667 8
+ 13729 18
= 13780 13768
refl 13779
law 13782
subst 13781 8 13 8236 13783
+ 1 18
= 13662 13785
refl 13659
law 13787
subst 13786 13647 13667 13689 13788
subst 13666 13779 13728 13784 13789
subst 13666 13728 13669 13778 13790
subst 13666 13669 13670 13727 13791
subst 13665 113 17 13383 13792
subst 13663 475 127 13373 13793
mp 13660 13661 13794
intro 13795
mp 13658 1286 13796
intro 13797
gen 13798
mp 116 1286 13799
intro 13800
dne 13801
mp 13652 1286 13802
intro 13803
gen 13804
mp 131 1286 13805
intro 13806
dne 13807
intro 13808
intro 13809
gen 13810
gen 13811
gen 13812
gen 13813
mp 145 13646 13814
intro 13815
= 3223 17
spec 5374 8 1286
+ 364 18
= 13819 1
= 13819 13
= 1 5591
subst 13822 5741 112 1286 5748
subst 4569 112 5741 13823 4697
+ 1 2889
+ 5591 5
= 1 13826
= 13826 1
+ 5933 5
= 13829 1
+ 5 5497
spec 32 127 8292
+ 17 475
= 13833 25
spec 8201 1 8202
refl 3224
law 13836
subst 13834 128 5497 13835 13837
+ 5933 1
+ 17 1910
= 13839 13840
spec 7934 127 7935
spec 13841 1 13842
subst 13830 3224 13831 13838 13843
subst 13830 13831 13825 13832 13844
= 13826 13
spec 8201 5 8202
refl 8740
law 13848
subst 13846 5741 2889 13847 13849
subst 13828 13323 13825 13845 13850
subst 13827 8740 13825 13851 13849
+ 127 13
+ 364 7985
= 13854 1
+ 5 5591
= 13856 8
refl 13720
law 13858
subst 13857 5741 2889 13847 13859
all 13695
spec 34 127 1286
spec 13861 1 13862
spec 8434 5 13863
subst 13855 13720 13825 13860 13864
= 13819 1910
refl 3223
law 13867
subst 13866 8 13 8236 13868
subst 13820 13853 13825 13865 13869
subst 13820 13825 8740 13852 13870
subst 13821 5741 112 13824 13871
subst 13820 113 17 13383 13872
mp 13817 13818 13873
intro 13874
mp 5376 1286 13875
intro 13876
gen 13877
mp 116 1286 13878
intro 13879
dne 13880
mp 2091 1286 13881
intro 13882
gen 13883
mp 116 1286 13884
intro 13885
dne 13886
intro 13887
intro 13888
gen 13889
gen 13890
gen 13891
mp 126 13816 13892
intro 13893
= 3574 1
spec 106 0 1286
= 10618 1
subst 13897 5 1 1286 10622
mp 13895 13896 13898
intro 13899
intro 13900
gen 13901
gen 13902
mp 111 13894 13903
intro 13904
= 3567 193
spec 100 51 1286
subst 3572 216 193 3589 3569
mp 13906 13907 13908
intro 13909
gen 13910
mp 103 13905 13911
intro 13912
spec 95 1 1286
mp 3 13914 5066
intro 13915
gen 13916
mp 98 13913 13917
intro 13918
= 3439 1
spec 90 0 1286
mp 13920 13921 3441
intro 13922
gen 13923
mp 93 13919 13924
intro 13925
* 69 193
* 5 193
* 17 13928
= 13927 13929
imp 84 13930
all 13931
* 59 0
* 5 2731
= 13933 13934
ind 84
* 69 0
= 13937 1
* 5 0
* 17 0
= 13940 70
= 1 13939
mul0 1
law 13943
refl 2731
law 13945
subst 13942 2731 0 13944 13946
refl 13939
law 13948
subst 13941 0 2731 13947 13949
= 1 13940
mul0 5
law 13952
subst 13951 13939 0 13953 13949
subst 2534 13939 13934 13950 13954
mul0 59
law 13956
subst 13938 0 13934 13955 13957
mp 13935 13936 13958
* 348 6
= 13960 1
+ 82 69
* 348 5
+ 13963 348
= 13964 1
+ 83 69
+ 11312 348
= 13967 1
+ 59 5
* 17 13969
+ 69 17
* 112 13971
= 13972 238
* 17 6
= 1 13974
mulS 5 1
law 13976
refl 13928
law 13978
subst 13975 13928 13969 13977 13979
refl 13970
law 13981
subst 13973 13969 13928 13980 13982
= 1 13972
* 112 783
+ 11312 238
= 13985 13986
spec 8875 59 8876
spec 13987 5 13988
subst 13984 13970 13966 13989 13982
subst 13968 13970 13929 13983 13990
= 13964 10399
refl 13962
law 13993
subst 13992 82 83 1286 13994
subst 13965 13966 13929 13991 13995
mulS 69 1
law 13997
subst 13961 13962 13929 13996 13998
intro 13999
gen 14000
mp 13932 13959 14001
gen 14002
gen 14003
mp 87 13926 14004
intro 14005
+ 112 17
* 14007 5
= 14008 1
* 1 18
* 5 14007
= 14011 1
+ 5071 64
+ 8650 8674
= 14014 1
+ 70 64
+ 148 8674
+ 148 1
= 14017 14018
spec 66 1 1286
spec 65 5 14020
refl 14016
law 14022
subst 14019 64 59 14021 14023
+ 1 8674
= 14014 14025
spec 65 17 14020
refl 14013
law 14028
subst 14026 5071 70 14027 14029
subst 14015 14016 77 14024 14030
* 5 113
+ 8650 59
= 14032 14033
spec 73 17 8081
spec 14034 5 14035
subst 14012 14013 77 14031 14036
* 14007 1
* 1 14007
= 14038 14039
spec 66 18 1286
spec 14040 1 14041
subst 14009 14010 77 14037 14042
gen 14043
gen 14044
gen 14045
mp 81 14006 14046
intro 14047
* 17 13140
* 17 193
+ 69 14050
= 14049 14051
imp 72 14052
all 14053
* 5 3439
+ 59 13939
= 14055 14056
ind 72
* 17 3574
= 14059 1
= 69 1
+ 59 0
+ 69 0
= 14063 783
refl 14062
law 14065
subst 14064 0 13939 13954 14066
= 1 14063
add0 59
law 14069
subst 14068 14062 59 14070 14066
subst 14061 14062 14056 14067 14071
= 14059 70
refl 14055
law 14074
subst 14073 3439 1 3441 14075
subst 14060 59 14056 14072 14076
mp 14057 14058 14077
* 112 13154
= 14079 1
* 17 9
s 18
* 112 14082
= 14083 1
+ 68 17
* 112 18
+ 14086 112
= 14087 1
+ 71 17
+ 348 148
+ 14090 112
= 14091 1
+ 70 17
+ 69 14093
+ 148 112
+ 348 14095
= 14096 757
* 112 6
= 1 14098
mulS 17 1
law 14100
refl 14050
law 14102
subst 14099 14050 14093 14101 14103
refl 14094
law 14105
subst 14097 14093 14050 14104 14106
+ 14090 1
+ 348 14018
= 14108 14109
+ 5125 1
+ 721 8
= 14111 14112
all 14113
spec 23 69 1286
spec 14114 70 14115
spec 14110 17 14116
subst 14092 14094 14051 14107 14117
= 14087 5936
refl 14085
law 14120
subst 14119 68 71 1286 14121
subst 14088 14089 14051 14118 14122
mulS 17 8
law 14124
subst 14084 14085 14051 14123 14125
= 14079 238
addS 5 1
law 14128
refl 14049
law 14130
subst 14127 13140 9 14129 14131
subst 14080 14081 14051 14126 14132
intro 14133
gen 14134
mp 14054 14078 14135
gen 14136
gen 14137
mp 75 14048 14138
intro 14139
= 13928 12167
imp 65 14141
all 14142
= 2731 48
ind 65
= 13939 1
= 1 5069
spec 49 1 1286
refl 48
law 14149
subst 14147 48 0 14148 14150
subst 14146 0 48 14151 13944
mp 14144 14145 14152
= 13974 1
= 13971 1
+ 64 5
* 6 17
= 1 14157
spec 62 1 1286
spec 61 5 14159
refl 12167
law 14161
subst 14158 12167 14156 14160 14162
= 13971 42
refl 13969
law 14165
subst 14164 59 64 1286 14166
subst 14155 14156 12167 14163 14167
subst 14154 13969 12167 14168 13977
intro 14169
gen 14170
mp 14143 14153 14171
gen 14172
mp 67 14140 14173
intro 14174
* 6 193
+ 13928 193
= 14176 14177
imp 61 14178
all 14179
+ 2731 0
= 12290 14181
ind 61
= 12294 1
+ 13939 0
= 1 14185
add0 2731
law 14187
refl 14181
law 14189
subst 14186 14181 2731 14188 14190
subst 2534 2731 14181 14191 13947
subst 14184 0 14181 14192 12298
mp 14182 14183 14193
* 168 6
= 14195 1
+ 5402 168
= 14197 1
+ 60 6
+ 69 5
+ 14200 168
= 14201 1
+ 60 5
s 14203
+ 14200 17
s 14205
= 14206 1
+ 13969 1
s 14208
+ 13971 5
s 14210
= 14211 1
+ 13969 193
+ 13971 6
= 14214 13142
refl 14213
law 14216
subst 14215 13969 13928 13980 14217
= 1 14214
addS 13969 1
law 14220
subst 14219 14213 14209 14221 14217
subst 14212 14213 14177 14218 14222
= 14206 193
+ 14200 1
+ 783 5
= 14225 14226
+ 445 1
+ 757 5
= 14228 14229
all 14230
spec 29 59 1286
spec 14231 1 14232
spec 14227 5 14233
refl 14204
law 14235
subst 14224 14203 14208 14234 14236
subst 14207 14209 14177 14223 14237
addS 60 5
law 14239
subst 14202 14204 14177 14238 14240
= 14197 13146
subst 14242 58 60 1286 12420
subst 14198 14199 14177 14241 14243
mulS 6 1
law 14245
subst 14196 12418 14177 14244 14246
intro 14247
gen 14248
mp 14180 14194 14249
gen 14250
mp 63 14175 14251
intro 14252
* 51 193
= 14254 193
imp 56 14255
all 14256
* 51 0
= 14258 0
ind 56
mul0 51
law 14261
mp 14259 14260 14262
* 51 6
= 14264 1
+ 55 51
+ 1042 51
= 14267 1
+ 55 0
s 14269
+ 1042 0
s 14271
= 14272 1
s 55
s 1042
= 14275 193
refl 14274
law 14277
subst 14276 55 1 1286 14278
= 14272 193
add0 55
law 14281
refl 14270
law 14283
subst 14280 14269 55 14282 14284
subst 14273 14274 193 14279 14285
addS 55 0
law 14287
subst 14268 14270 193 14286 14288
mulS 51 1
law 14290
subst 14265 14266 193 14289 14291
intro 14292
gen 14293
mp 14257 14263 14294
mp 57 14253 14295
intro 14296
= 8027 1
+ 2731 1
+ 13939 5
= 14300 1
= 14300 13
refl 14299
law 14303
subst 14302 2731 0 13944 14304
subst 14301 2 1 5066 14305
mulS 1 0
law 14307
subst 14298 14299 1 14306 14308
gen 14309
mp 54 14297 14310
intro 14311
* 0 193
= 14313 0
imp 49 14314
all 14315
= 1074 0
ind 49
mp 14317 14318 3444
* 0 6
= 14320 1
+ 48 0
+ 5069 0
= 14323 1
add0 48
law 14325
subst 14324 48 0 1286 14326
mulS 0 1
law 14328
subst 14321 14322 0 14327 14329
intro 14330
gen 14331
mp 14316 14319 14332
mp 50 14312 14333
intro 14334
= 113 25
imp 14336 3950
= 128 8
imp 14338 5141
all 14339
spec 40 17 1286
spec 14340 5 14341
spec 14337 1 14342
= 135 1
spec 14 5 3568
subst 3153 13 8 14345 1286
subst 14344 42 8 14346 13234
mp 36 14343 14347
intro 14348
gen 14349
gen 14350
gen 14351
mp 47 14335 14352
intro 14353
+ 17 193
= 14355 13140
imp 14356 37
imp 38 14357
all 14358
= 3574 3439
imp 14360 104
ind 38
subst 13897 3439 1 3441 1286
subst 738 3574 1 14363 13159
intro 14364
mp 14361 14362 14365
= 13197 9
inj 25 8
law 14368
+ 112 6
= 14370 1
subst 14371 13140 9 14129 1286
= 1 14370
addS 17 1
law 14374
refl 14355
law 14376
subst 14373 14355 13197 14375 14377
subst 13200 14355 9 14372 14378
mp 14367 14369 14379
mp 36 1286 14380
intro 14381
intro 14382
gen 14383
mp 14359 14366 14384
gen 14385
gen 14386
mp 41 14354 14387
intro 14388
+ 112 18
= 14390 1
+ 14007 5
= 14392 1
+ 7985 1
+ 17 112
+ 14395 1
= 14396 8720
spec 7934 17 7935
spec 14397 1 14398
= 14392 13
spec 5937 5 5938
refl 19
law 14402
subst 14400 18 7985 14401 14403
subst 14393 14394 31 14399 14404
= 1 14392
+ 14007 1
= 14407 8719
spec 8742 5 8743
spec 14408 1 14409
subst 14406 19 20 14410 14403
subst 14391 19 31 14405 14411
gen 14412
gen 14413
gen 14414
mp 35 14389 14415
intro 14416
+ 17 13
+ 135 17
= 1 14419
spec 8742 1 8743
spec 7933 5 14421
refl 26
law 14423
subst 14420 26 14418 14422 14424
= 14390 113
refl 20
law 14427
subst 14426 8 13 8236 14428
subst 14391 14418 26 14425 14429
subst 14393 20 26 14430 14410
gen 14431
gen 14432
gen 14433
mp 30 14417 14434
intro 14435
+ 18 193
+ 17 13140
= 14437 14438
imp 21 14439
all 14440
+ 8 0
+ 5 3439
= 14442 14443
ind 21
+ 18 0
= 14446 1
= 18 25
= 1 3574
refl 3439
law 14450
subst 14449 3439 1 3441 14451
refl 8
law 14453
subst 14448 1 3439 14452 14454
add0 8
law 14456
subst 14447 8 14443 14455 14457
mp 14444 14445 14458
+ 14007 6
= 14460 1
s 19
s 14392
= 14463 1
s 20
s 14390
= 14466 1
+ 17 9
+ 112 14082
= 14469 113
= 1 13154
subst 14471 13140 9 14129 13170
refl 14468
law 14473
subst 14470 9 13140 14472 14474
= 1 14469
addS 17 8
law 14477
subst 14476 14468 14465 14478 14474
subst 14467 14468 14438 14475 14479
= 14463 193
refl 14462
law 14482
subst 14481 19 20 1286 14483
subst 14464 14465 14438 14480 14484
addS 18 1
law 14486
subst 14461 14462 14438 14485 14487
intro 14488
gen 14489
mp 14441 14459 14490
gen 14491
gen 14492
mp 24 14436 14493
intro 14494
= 13140 10589
imp 14 14496
all 14497
= 3439 2
ind 14
+ 0 5
= 1 14501
refl 2
law 14503
subst 14502 2 1 5066 14504
subst 13895 1 2 14505 3441
mp 14499 14500 14506
= 14082 1
s 13
= 1 10592
spec 11 1 1286
spec 10 5 14511
subst 14510 10589 14509 14512 10643
= 14082 193
refl 9
law 14515
subst 14514 8 13 1286 14516
subst 14508 14509 10589 14513 14517
subst 13155 9 10589 14518 14129
intro 14519
gen 14520
mp 14498 14507 14521
gen 14522
mp 16 14495 14523
intro 14524
+ 6 193
s 13140
= 14526 14527
imp 10 14528
all 14529
+ 193 0
= 14531 3573
ind 10
+ 6 0
= 14534 1
subst 13095 1 3439 14452 3588
add0 193
law 14537
subst 14535 193 3573 14536 14538
mp 14532 14533 14539
+ 168 6
= 14541 1
s 7
s 10595
= 14544 1
s 9
s 14082
= 14547 193
refl 14546
law 14549
subst 14548 9 13140 14472 14550
= 14544 193
refl 14543
law 14553
subst 14552 7 9 1286 14554
subst 14545 14546 14527 14551 14555
addS 6 1
law 14557
subst 14542 14543 14527 14556 14558
intro 14559
gen 14560
mp 14530 14540 14561
gen 14562
mp 12 14525 14563
intro 14564
+ 0 193
= 14566 193
imp 3 14567
all 14568
+ 0 0
= 14570 0
ind 3
add0 0
law 14573
mp 14571 14572 14574
+ 0 6
= 14576 1
s 2
s 14501
= 14579 193
refl 14578
law 14581
subst 14580 2 1 1286 14582
addS 0 1
law 14584
subst 14577 14578 193 14583 14585
intro 14586
gen 14587
mp 14569 14575 14588
mp 4 14565 14589"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((n5 = 0) → (n10 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((((n5 * n10) + n13) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((n5 = 0) → (n11 = n12)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n11) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = n7)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))) → False)) → False) → False)) → False))))) → (n3 = n2)))))))) → ((((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (n10 + n8)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 + n8))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n10) + n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (((Nat.succ (Nat.succ 0)) * n10) + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = ((Nat.succ (Nat.succ 0)) * n5)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 + (n5 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 + (n5 * n8)))) → False)) → False) → False)) → False))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((n8 + n9) = n6) → False)) → False)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (∃ n12 : Nat, ((((n5 = 0) → (n10 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) ∧ (((n5 * n10) + n13) = n12))))) ∧ ((((n5 = 0) → (n11 = n12)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n11) = n12))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12))))))))))))))) → (n6 = n7)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))))))))) → (n3 = n2)))))))) ∧ ((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (n10 + n8)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 + n8))))) ∧ ((∃ n11 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n10) + n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + (((Nat.succ (Nat.succ 0)) * n10) + n9))))))))))))) → (n6 = ((Nat.succ (Nat.succ 0)) * n5)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 + (n5 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 + (n5 * n8)))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, ((n8 + n9) = n6)))))))))))))))))))))) :=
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
