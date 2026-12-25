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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
s 4
= 11 12
imp 13 6
all 14
imp 15 6
imp 9 16
all 17
all 18
z
s 20
+ 21 2
= 22 12
imp 23 6
all 24
imp 25 6
all 26
imp 27 6
imp 19 28
imp 29 6"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
+ 39 1
= 95 6
imp 96 77
all 97
imp 98 77
all 99
= 87 5
imp 101 77
all 102
imp 103 77
s 86
+ 105 1
= 106 6
imp 107 77
all 108
imp 109 77
imp 104 110
all 111
all 112
hyp
v n3
s 115
+ 116 1
= 117 5
imp 118 77
all 119
imp 120 77
s 116
+ 122 1
= 123 6
imp 124 77
all 125
imp 126 77
imp 121 127
spec 93 6 114
spec 128 1 129
mp 104 130 114
intro 131
gen 132
gen 133
mp 113 114 134
spec 99 1 114
gen 136
mp 100 135 137
intro 138
intro 139
imp 80 99
spec 93 0 114
spec 141 1 142
spec 80 1 114
mp 80 143 144
gen 145
mp 100 140 146
intro 147
= 117 86
imp 149 77
all 150
imp 151 77
spec 150 1 114
+ 116 5
s 1
= 154 155
= 1 17
+ 115 5
= 1 158
refl 25
law 160
subst 159 25 5 114 161
refl 5
law 163
subst 157 5 25 162 164
= 154 1
+ 1 17
+ 39 167
s 25
s 158
= 1 170
= 170 1
+ 167 39
+ 5 115
+ 174 39
= 175 1
+ 39 17
+ 1 177
+ 5 95
+ 39 8
= 179 180
spec 34 1 114
spec 33 39 182
spec 181 17 183
+ 17 39
+ 1 185
+ 115 39
+ 5 187
= 188 8
+ 115 1
+ 1 115
= 190 191
spec 15 17 114
spec 192 39 193
refl 186
law 195
subst 189 185 177 194 196
+ 174 1
+ 5 190
= 198 199
spec 23 1 114
spec 22 17 201
spec 200 39 202
subst 176 186 178 197 203
subst 176 178 168 184 204
s 167
= 1 175
+ 167 0
s 208
+ 174 0
s 210
= 211 155
add0 167
law 213
refl 209
law 215
subst 212 208 167 214 216
addS 167 0
law 218
subst 176 209 206 217 219
refl 173
law 221
subst 207 173 206 220 222
= 170 155
spec 192 1 193
refl 169
law 226
subst 224 25 167 225 227
subst 172 206 173 223 228
subst 172 173 168 205 229
subst 171 169 168 230 227
+ 177 1
+ 39 115
+ 233 5
= 234 1
+ 39 25
+ 39 158
= 237 95
refl 236
law 239
subst 238 25 167 225 240
+ 233 1
+ 39 190
= 242 243
+ 39 5
+ 245 1
= 246 180
all 247
spec 23 39 114
spec 248 17 249
spec 244 1 250
subst 235 236 168 241 251
= 154 13
= 116 1
= 1 187
= 187 1
+ 17 0
s 257
+ 115 0
s 259
= 260 155
add0 17
law 262
refl 258
law 264
subst 261 257 17 263 265
addS 17 0
law 267
subst 256 258 86 266 268
refl 185
law 270
subst 255 185 86 269 271
subst 254 185 177 194 272
refl 87
law 274
subst 253 86 177 273 275
subst 166 232 168 252 276
subst 166 168 169 231 277
subst 156 25 5 165 278
mp 88 153 279
intro 280
mp 152 114 281
intro 282
gen 283
mp 84 114 284
intro 285
dne 286
intro 287
gen 288
gen 289
mp 94 148 290
intro 291
spec 78 1 114
spec 3 1 114
mp 3 293 294
intro 295
gen 296
mp 81 292 297
intro 298
* 57 155
* 5 155
* 17 301
= 300 302
imp 72 303
all 304
* 47 0
* 1 0
* 5 307
= 306 308
ind 72
* 57 0
= 311 1
= 0 1
* 5 0
* 17 0
= 315 58
= 1 314
mul0 1
law 318
refl 307
law 320
subst 317 307 0 319 321
refl 314
law 323
subst 316 0 307 322 324
= 1 315
mul0 5
law 327
subst 326 314 0 328 324
subst 313 314 308 325 329
mul0 47
law 331
subst 312 0 308 330 332
mp 309 310 333
* 115 17
* 335 6
= 336 1
+ 70 57
* 335 5
+ 339 335
= 340 1
+ 71 57
* 115 57
+ 343 335
= 344 1
+ 47 5
* 17 346
+ 57 17
* 115 348
* 115 1
= 349 350
* 17 6
= 1 352
mulS 5 1
law 354
refl 301
law 356
subst 353 301 346 355 357
refl 347
law 359
subst 351 346 301 358 360
= 1 349
+ 57 1
* 115 363
+ 343 350
= 364 365
v n4
* 367 8
* 367 5
* 367 1
+ 369 370
= 368 371
all 372
spec 62 17 114
spec 373 47 374
spec 366 5 375
subst 362 347 342 376 360
subst 345 347 302 361 377
+ 1 335
= 340 379
refl 338
law 381
subst 380 70 71 114 382
subst 341 342 302 378 383
mulS 57 1
law 385
subst 337 338 302 384 386
intro 387
gen 388
mp 305 334 389
gen 390
gen 391
mp 75 299 392
intro 393
+ 115 17
* 395 5
= 396 1
* 1 18
* 5 395
= 399 1
* 1 17
+ 401 52
* 5 115
* 5 17
+ 403 404
= 405 1
+ 58 52
* 115 5
+ 408 404
+ 408 1
= 409 410
spec 54 1 114
spec 53 5 412
refl 407
law 414
subst 411 52 47 413 415
+ 1 404
= 405 417
spec 53 17 412
refl 402
law 420
subst 418 401 58 419 421
subst 406 407 65 416 422
* 5 190
+ 403 47
= 424 425
spec 62 1 114
spec 61 17 427
spec 426 5 428
subst 400 402 65 423 429
* 395 1
* 1 395
= 431 432
spec 54 18 114
spec 433 1 434
subst 397 398 65 430 435
gen 436
gen 437
gen 438
mp 69 394 439
intro 440
+ 5 155
* 17 442
* 17 155
+ 57 444
= 443 445
imp 60 446
all 447
+ 1 0
* 5 449
+ 47 314
= 450 451
ind 60
+ 5 0
* 17 454
= 455 1
= 57 1
+ 47 0
+ 57 0
= 459 363
refl 458
law 461
subst 460 0 314 329 462
= 1 459
add0 47
law 465
subst 464 458 47 466 462
subst 457 458 451 463 467
= 455 58
add0 1
law 470
refl 450
law 472
subst 469 449 1 471 473
subst 456 47 451 468 474
mp 452 453 475
+ 17 6
* 115 477
= 478 1
* 17 9
s 18
* 115 481
= 482 1
+ 56 17
* 115 18
+ 485 115
= 486 1
+ 59 17
+ 335 408
+ 489 115
= 490 1
+ 58 17
+ 57 492
+ 408 115
+ 335 494
+ 335 1
= 495 496
* 115 6
= 1 498
mulS 17 1
law 500
refl 444
law 502
subst 499 444 492 501 503
refl 493
law 505
subst 497 492 444 504 506
+ 489 1
+ 335 410
= 508 509
* 367 115
+ 511 5
+ 512 1
+ 511 8
= 513 514
all 515
spec 23 57 114
spec 516 58 517
spec 510 17 518
subst 491 493 445 507 519
= 486 191
refl 484
law 522
subst 521 56 59 114 523
subst 487 488 445 520 524
mulS 17 8
law 526
subst 483 484 445 525 527
= 478 350
addS 5 1
law 530
refl 443
law 532
subst 529 442 9 531 533
subst 479 480 445 528 534
intro 535
gen 536
mp 448 476 537
gen 538
gen 539
mp 63 441 540
intro 541
* 155 5
= 301 543
imp 53 544
all 545
= 307 36
ind 53
= 314 1
* 0 5
= 1 550
spec 37 1 114
refl 36
law 553
subst 551 36 0 552 554
subst 549 0 36 555 319
mp 547 548 556
= 352 1
= 348 1
+ 52 5
* 6 17
= 1 561
spec 50 1 114
spec 49 5 563
refl 543
law 565
subst 562 543 560 564 566
= 348 167
refl 346
law 569
subst 568 47 52 114 570
subst 559 560 543 567 571
subst 558 346 543 572 355
intro 573
gen 574
mp 546 557 575
gen 576
mp 55 542 577
intro 578
* 6 155
+ 301 155
= 580 581
imp 49 582
all 583
* 155 0
+ 307 0
= 585 586
ind 49
* 6 0
= 589 1
+ 314 0
= 1 591
add0 307
law 593
refl 586
law 595
subst 592 586 307 594 596
subst 313 307 586 597 322
mul0 155
law 599
subst 590 0 586 598 600
mp 587 588 601
* 86 6
= 603 1
+ 46 6
* 86 5
+ 606 86
= 607 1
+ 48 6
+ 57 5
+ 610 86
= 611 1
+ 48 5
s 613
+ 610 17
s 615
= 616 1
+ 346 1
s 618
+ 348 5
s 620
= 621 1
+ 346 155
+ 348 6
+ 1 6
= 624 625
refl 623
law 627
subst 626 346 301 358 628
= 1 624
addS 346 1
law 631
subst 630 623 619 632 628
subst 622 623 581 629 633
= 616 155
+ 610 1
+ 363 5
= 636 637
+ 335 5
+ 639 1
+ 496 5
= 640 641
all 642
spec 29 47 114
spec 643 1 644
spec 638 5 645
refl 614
law 647
subst 635 613 618 646 648
subst 617 619 581 634 649
addS 48 5
law 651
subst 612 614 581 650 652
+ 1 86
= 607 654
refl 605
law 656
subst 655 46 48 114 657
subst 608 609 581 653 658
mulS 6 1
law 660
subst 604 605 581 659 661
intro 662
gen 663
mp 584 602 664
gen 665
mp 51 579 666
intro 667
* 39 155
= 669 155
imp 44 670
all 671
* 39 0
= 673 0
ind 44
mul0 39
law 676
mp 674 675 677
* 39 6
= 679 1
+ 43 39
* 39 5
+ 682 39
= 683 1
+ 43 0
s 685
+ 682 0
s 687
= 688 1
s 43
s 682
= 691 155
refl 690
law 693
subst 692 43 1 114 694
= 688 155
add0 43
law 697
refl 686
law 699
subst 696 685 43 698 700
subst 689 690 155 695 701
addS 43 0
law 703
subst 684 686 155 702 704
mulS 39 1
law 706
subst 680 681 155 705 707
intro 708
gen 709
mp 672 678 710
mp 45 668 711
intro 712
* 5 39
= 714 1
+ 307 1
+ 314 5
= 717 1
= 717 13
refl 716
law 720
subst 719 307 0 319 721
subst 718 2 1 294 722
mulS 1 0
law 724
subst 715 716 1 723 725
gen 726
mp 42 713 727
intro 728
* 0 155
= 730 0
imp 37 731
all 732
* 0 0
= 734 0
ind 37
mul0 0
law 737
mp 735 736 738
* 0 6
= 740 1
+ 36 0
+ 550 0
= 743 1
add0 36
law 745
subst 744 36 0 114 746
mulS 0 1
law 748
subst 741 742 0 747 749
intro 750
gen 751
mp 733 739 752
mp 38 729 753
intro 754
+ 115 18
= 756 1
+ 395 5
= 758 1
+ 5 17
+ 760 1
+ 17 115
+ 762 1
+ 17 190
= 763 764
+ 158 1
+ 115 8
= 766 767
all 768
spec 23 5 114
spec 769 17 770
spec 765 1 771
= 758 13
spec 192 5 193
refl 19
law 775
subst 773 18 760 774 776
subst 759 761 31 772 777
= 1 758
+ 395 1
+ 115 25
= 780 781
+ 367 5
+ 783 1
+ 367 8
= 784 785
all 786
spec 23 17 114
spec 787 5 788
spec 782 1 789
subst 779 19 20 790 776
subst 757 19 31 778 791
gen 792
gen 793
gen 794
mp 35 755 795
intro 796
+ 17 13
+ 158 17
= 1 799
spec 787 1 788
spec 768 5 801
refl 26
law 803
subst 800 26 798 802 804
= 756 190
= 25 167
spec 15 5 114
spec 807 1 808
refl 20
law 810
subst 806 8 13 809 811
subst 757 798 26 805 812
subst 759 20 26 813 790
gen 814
gen 815
gen 816
mp 30 797 817
intro 818
+ 18 155
+ 17 442
= 820 821
imp 21 822
all 823
+ 8 0
+ 5 449
= 825 826
ind 21
+ 18 0
= 829 1
= 18 25
= 1 454
refl 449
law 833
subst 832 449 1 471 834
refl 8
law 836
subst 831 1 449 835 837
add0 8
law 839
subst 830 8 826 838 840
mp 827 828 841
+ 395 6
= 843 1
s 19
s 758
= 846 1
s 20
s 756
= 849 1
+ 17 9
+ 115 481
= 852 190
= 1 477
refl 442
law 855
subst 854 442 9 531 856
refl 851
law 858
subst 853 9 442 857 859
= 1 852
addS 17 8
law 862
subst 861 851 848 863 859
subst 850 851 821 860 864
= 846 155
refl 845
law 867
subst 866 19 20 114 868
subst 847 848 821 865 869
addS 18 1
law 871
subst 844 845 821 870 872
intro 873
gen 874
mp 824 842 875
gen 876
gen 877
mp 24 819 878
intro 879
+ 155 5
= 442 881
imp 14 882
all 883
= 449 2
ind 14
= 454 1
+ 0 5
= 1 888
refl 2
law 890
subst 889 2 1 294 891
subst 887 1 2 892 471
mp 885 886 893
= 477 1
= 481 1
s 13
+ 6 17
= 1 898
spec 11 1 114
spec 10 5 900
refl 881
law 902
subst 899 881 897 901 903
= 481 155
refl 9
law 906
subst 905 8 13 114 907
subst 896 897 881 904 908
subst 895 9 881 909 531
intro 910
gen 911
mp 884 894 912
gen 913
mp 16 880 914
intro 915
+ 6 155
s 442
= 917 918
imp 10 919
all 920
+ 155 0
s 449
= 922 923
ind 10
+ 6 0
= 926 1
= 6 155
refl 155
law 929
subst 928 1 449 835 930
add0 155
law 932
subst 927 155 923 931 933
mp 924 925 934
+ 86 6
= 936 1
s 7
+ 86 5
s 939
= 940 1
s 9
s 481
= 943 155
refl 942
law 945
subst 944 9 442 857 946
= 940 155
refl 938
law 949
subst 948 7 9 114 950
subst 941 942 918 947 951
addS 6 1
law 953
subst 937 938 918 952 954
intro 955
gen 956
mp 921 935 957
gen 958
mp 12 916 959
intro 960
+ 0 155
= 962 155
imp 3 963
all 964
+ 0 0
= 966 0
ind 3
add0 0
law 969
mp 967 968 970
+ 0 6
= 972 1
s 2
s 888
= 975 155
refl 974
law 977
subst 976 2 1 114 978
addS 0 1
law 980
subst 973 974 155 979 981
intro 982
gen 983
mp 965 971 984
mp 4 961 985"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + n2) = (Nat.succ n1)) → False)) → False)))) → ((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0)) → False)) → False)) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n0)) + n2) = (Nat.succ n1)))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ n0))))) :=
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
