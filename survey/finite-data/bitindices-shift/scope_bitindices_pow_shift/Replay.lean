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
* 83 40
s 84
= 3 85
imp 86 10
all 87
imp 88 10
v n9
* 2 85
+ 91 0
= 90 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 89 97
imp 98 10
s 83
+ 100 2
* 83 26
s 102
= 101 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 83
= 33 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
v n5
s 117
* 118 40
s 119
= 25 120
imp 121 10
all 122
imp 123 10
* 2 120
+ 125 14
= 90 126
imp 127 10
all 128
imp 129 10
imp 130 10
imp 124 131
imp 132 10
* 118 26
s 134
= 32 135
imp 136 10
all 137
imp 138 10
* 2 135
+ 140 6
= 33 141
imp 142 10
all 143
imp 144 10
imp 145 10
imp 139 146
imp 147 10
= 3 40
imp 149 10
all 150
imp 151 10
v n11
* 1 153
s 154
= 25 155
imp 156 10
all 157
imp 158 10
v n12
* 2 155
+ 161 14
= 160 162
imp 163 10
all 164
imp 165 10
imp 166 10
imp 159 167
imp 168 10
* 1 90
s 170
= 32 171
imp 172 10
all 173
imp 174 10
v n10
* 2 171
+ 177 6
= 176 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 175 183
imp 184 10
* 40 0
* 6 33
+ 186 187
s 188
+ 189 2
s 5
* 191 160
s 192
= 190 193
imp 194 10
all 195
imp 196 10
v n13
* 2 193
+ 199 188
= 198 200
imp 201 10
all 202
imp 203 10
imp 204 10
imp 197 205
imp 206 10
* 14 40
+ 208 6
s 209
+ 210 2
* 191 176
s 212
= 211 213
imp 214 10
all 215
imp 216 10
* 2 213
+ 218 209
= 153 219
imp 220 10
all 221
imp 222 10
imp 223 10
imp 217 224
imp 225 10
imp 226 10
imp 207 227
imp 228 10
imp 229 10
all 230
imp 231 10
imp 185 232
imp 169 233
imp 152 234
all 235
all 236
all 237
* 2 14
= 6 239
imp 238 240
imp 148 241
imp 133 242
imp 116 243
imp 99 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
all 253
= 100 82
= 6 82
imp 255 256
+ 83 2
= 258 100
imp 259 10
all 260
imp 261 10
= 32 100
imp 263 10
all 264
imp 265 10
* 100 14
+ 267 2
* 100 0
= 268 269
imp 270 10
imp 266 271
imp 272 10
imp 273 10
all 274
imp 275 10
imp 262 276
imp 277 10
imp 257 278
imp 279 10
= 2 267
imp 255 281
* 100 2
+ 283 6
= 284 269
imp 285 10
all 286
imp 287 10
imp 288 10
imp 266 289
imp 290 10
imp 262 291
imp 292 10
imp 282 293
imp 294 10
= 6 14
= 2 82
imp 297 10
imp 296 298
imp 299 10
imp 295 300
imp 280 301
all 302
all 303
all 304
imp 305 10
imp 254 306
imp 307 10
imp 308 10
imp 81 309
imp 310 10"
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
* 51 690
s 717
= 665 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 112
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
s 51
+ 733 1
* 51 512
s 735
= 734 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 51
= 519 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
* 563 690
s 750
= 169 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 17
= 723 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
* 563 512
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 519 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
= 665 690
imp 780 89
all 781
imp 782 89
v n11
* 283 784
s 785
= 169 786
imp 787 89
all 788
imp 789 89
v n12
* 1 786
+ 792 17
= 791 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 790 798
imp 799 89
* 283 723
s 801
= 7 802
imp 803 89
all 804
imp 805 89
v n10
* 1 802
+ 808 5
= 807 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 806 814
imp 815 89
* 690 112
* 5 519
+ 817 818
s 819
+ 820 1
s 561
* 822 791
s 823
= 821 824
imp 825 89
all 826
imp 827 89
v n13
* 1 824
+ 830 819
= 829 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 828 836
imp 837 89
* 17 690
+ 839 5
s 840
+ 841 1
* 822 807
s 843
= 842 844
imp 845 89
all 846
imp 847 89
* 1 844
+ 849 840
= 784 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 848 855
imp 856 89
imp 857 89
imp 838 858
imp 859 89
imp 860 89
all 861
imp 862 89
imp 816 863
imp 800 864
imp 783 865
all 866
all 867
all 868
* 1 17
= 5 870
imp 869 871
imp 779 872
imp 764 873
imp 749 874
imp 732 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
all 883
all 884
= 665 364
imp 886 89
all 887
imp 888 89
* 127 112
+ 890 17
= 891 364
imp 892 89
imp 889 893
imp 894 89
= 7 364
imp 896 89
all 897
imp 898 89
* 127 5
+ 900 1
= 901 364
imp 902 89
imp 899 903
imp 904 89
= 112 5
= 17 1
imp 907 89
imp 906 908
imp 909 89
imp 905 910
imp 895 911
all 912
all 913
all 914
all 915
all 916
all 917
= 17 0
= 5 0
imp 919 920
= 7 127
imp 922 89
all 923
imp 924 89
+ 348 1
= 926 127
imp 927 89
imp 925 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 493 933
imp 934 89
imp 921 935
imp 936 89
imp 919 191
+ 148 1
= 939 127
imp 940 89
imp 925 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 493 946
imp 947 89
imp 938 948
imp 949 89
imp 950 104
imp 937 951
all 952
all 953
all 954
all 955
+ 69 1
= 957 112
imp 958 89
imp 423 959
imp 960 89
imp 961 937
all 962
all 963
all 964
all 965
= 5 112
imp 919 967
= 169 112
imp 969 89
all 970
imp 971 89
+ 238 17
= 973 127
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 493 980
imp 981 89
imp 968 982
imp 983 89
= 1 112
imp 919 985
+ 238 5
= 987 127
imp 988 89
all 989
imp 990 89
imp 991 89
imp 423 992
imp 993 89
imp 493 994
imp 995 89
imp 986 996
imp 997 89
imp 998 104
imp 984 999
all 1000
all 1001
all 1002
all 1003
imp 961 998
all 1005
all 1006
all 1007
all 1008
= 733 0
imp 1010 920
= 216 733
imp 1012 89
all 1013
imp 1014 89
= 7 733
imp 1016 89
all 1017
imp 1018 89
* 733 17
+ 1020 1
* 733 112
= 1021 1022
imp 1023 89
imp 1019 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1015 1029
imp 1030 89
imp 1011 1031
imp 1032 89
= 1 1020
imp 1010 1034
* 733 1
+ 1036 5
= 1037 1022
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1019 1042
imp 1043 89
imp 1015 1044
imp 1045 89
imp 1035 1046
imp 1047 89
= 5 17
imp 1049 192
imp 1050 89
imp 1048 1051
imp 1033 1052
all 1053
all 1054
all 1055
imp 1056 89
imp 885 1057
imp 1058 89
hyp
mp 716 1060 1060
mp 885 1060 1060
mp 1056 1062 1060
intro 1063
mp 1059 1061 1064
intro 1065
intro 1066
imp 1010 919
+ 1022 1
= 1069 1022
imp 1070 89
imp 1019 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1015 1076
imp 1077 89
imp 1068 1078
imp 1079 89
* 733 127
= 1069 1081
imp 1082 89
imp 1019 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1015 1088
imp 1089 89
imp 1068 1090
imp 1091 89
imp 1010 191
* 733 5
+ 1094 1
= 1095 1081
imp 1096 89
imp 1019 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1015 1102
imp 1103 89
imp 1093 1104
imp 1105 89
imp 1106 907
imp 1092 1107
* 733 364
= 1021 1109
imp 1110 89
imp 1019 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1015 1116
imp 1117 89
imp 1011 1118
imp 1119 89
= 1095 1109
imp 1121 89
imp 1019 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1015 1127
imp 1128 89
imp 1093 1129
imp 1130 89
imp 1131 104
imp 1120 1132
all 1133
* 733 512
= 926 1135
imp 1136 89
imp 925 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 493 1142
imp 1143 89
imp 921 1144
imp 1145 89
= 939 1135
imp 1147 89
imp 925 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 493 1153
imp 1154 89
imp 938 1155
imp 1156 89
imp 1157 104
imp 1146 1158
all 1159
all 1160
spec 955 1020 1060
spec 1161 733 1162
spec 1134 5 1163
spec 1108 17 1164
mp 1033 1165 1060
+ 1020 0
= 1167 1020
imp 1168 89
imp 1015 1169
imp 1170 89
= 112 0
imp 1010 1172
+ 1081 1
= 1174 1081
imp 1175 89
imp 1019 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1015 1181
imp 1182 89
imp 1173 1183
imp 1184 89
imp 1073 1185
imp 1099 1120
all 1187
= 957 1109
imp 1189 89
imp 423 1190
imp 1191 89
imp 1192 1146
all 1193
all 1194
spec 965 1020 1060
spec 1195 733 1196
spec 1188 17 1197
spec 1186 0 1198
spec 220 51 1060
mp 1015 1060 1200
+ 1022 0
= 1202 1
+ 17 17
= 1 1022
= 1022 1
+ 51 51
* 1207 17
* 1207 112
= 1209 1
* 51 17
+ 1211 1211
* 51 112
+ 1213 1213
= 1214 1
+ 17 1211
+ 112 1213
= 1217 113
spec 56 17 1060
refl 1216
law 1220
subst 1218 1211 17 1219 1221
+ 1 1213
= 1214 1223
refl 1212
law 1225
subst 1224 1211 17 1219 1226
subst 1215 1216 1204 1222 1227
* 1207 1
+ 55 55
= 1229 1230
+ 51 5
* 1232 1
+ 55 59
= 1233 1234
all 1235
spec 80 51 1060
spec 1236 51 1237
spec 1231 17 1238
subst 1210 1212 1204 1228 1239
* 1 112
= 1022 1241
= 1 1207
= 1207 1
+ 51 0
s 1245
= 1246 193
add0 51
law 1248
refl 1246
law 1250
subst 1247 1245 51 1249 1251
addS 51 0
law 1253
subst 1244 1246 733 1252 1254
refl 1207
law 1256
subst 1243 1207 733 1255 1257
refl 1020
law 1259
subst 1242 733 1207 1258 1260
subst 1206 1208 1204 1240 1261
subst 1205 1020 1204 1262 1260
+ 1204 0
add0 1204
law 1265
+ 1 0
= 1202 1267
refl 1167
law 1269
subst 1268 1020 1204 1262 1270
subst 1203 1264 1204 1266 1271
subst 1203 1204 1020 1263 1272
mp 1168 1201 1273
intro 1274
mp 1171 1199 1275
mp 1080 1166 1276
mp 1049 1060 1277
= 0 1020
imp 1010 1279
+ 1036 0
= 1281 1022
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1015 1286
imp 1287 89
imp 1015 1288
imp 1289 89
imp 1280 1290
imp 1291 89
= 5 1022
imp 1010 1293
= 169 733
imp 1295 89
all 1296
imp 1297 89
+ 1036 17
= 1299 1081
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1298 1304
imp 1305 89
imp 1015 1306
imp 1307 89
imp 1294 1308
imp 1309 89
imp 1010 1205
= 1037 1081
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1019 1316
imp 1317 89
imp 1015 1318
imp 1319 89
imp 1311 1320
imp 1321 89
imp 1322 104
imp 1310 1323
= 5 1081
imp 1010 1325
= 1299 1109
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1298 1331
imp 1332 89
imp 1015 1333
imp 1334 89
imp 1326 1335
imp 1336 89
= 1 1081
imp 1010 1338
= 1037 1109
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1019 1344
imp 1345 89
imp 1015 1346
imp 1347 89
imp 1339 1348
imp 1349 89
imp 1350 104
imp 1337 1351
all 1352
= 5 1109
imp 919 1354
= 973 1135
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 972 1360
imp 1361 89
imp 493 1362
imp 1363 89
imp 1355 1364
imp 1365 89
= 1 1109
imp 919 1367
= 987 1135
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 423 1373
imp 1374 89
imp 493 1375
imp 1376 89
imp 1368 1377
imp 1378 89
imp 1379 104
imp 1366 1380
all 1381
all 1382
spec 1003 1020 1060
spec 1383 733 1384
spec 1353 1 1385
spec 1324 0 1386
mp 1048 1387 1060
imp 1073 1322
imp 1099 1350
all 1390
imp 1192 1379
all 1392
all 1393
spec 1008 1020 1060
spec 1394 733 1395
spec 1391 17 1396
spec 1389 0 1397
mp 1171 1398 1275
mp 1292 1388 1399
mp 191 1278 1400
intro 1401
intro 1402
intro 1403
gen 1404
gen 1405
gen 1406
mp 1056 1067 1407
intro 1408
= 0 17
= 0 1
imp 1411 89
imp 229 1412
spec 189 0 1060
spec 1413 17 1414
= 216 168
imp 1416 89
all 1417
imp 1418 89
imp 186 229
imp 1419 1420
imp 108 229
imp 225 1422
all 1423
spec 125 51 1060
spec 1424 193 1425
spec 1421 17 1426
imp 97 220
spec 175 0 1060
spec 1428 1 1429
spec 97 1 1060
mp 97 1430 1431
mp 220 1427 1432
mp 423 1060 1060
intro 1434
intro 1435
mp 960 1060 1436
intro 1437
dne 1438
mp 423 1433 1439
mp 493 1415 1440
refl 17
law 1442
subst 985 17 0 1060 1443
mp 1410 1441 1444
intro 1445
dne 1446
intro 1447
mp 986 1060 1448
mp 423 1060 1439
spec 989 5 1060
mp 958 1060 1060
intro 1452
intro 1453
mp 960 1060 1454
intro 1455
dne 1456
mp 958 1451 1457
intro 1458
mp 991 1450 1459
intro 1460
intro 1461
mp 995 1449 1462
intro 1463
intro 1464
gen 1465
gen 1466
gen 1467
gen 1468
mp 1009 1409 1469
intro 1470
imp 919 89
= 665 127
imp 1473 89
all 1474
imp 1475 89
imp 1476 975
imp 1477 89
= 169 127
imp 1479 89
all 1480
imp 1481 89
* 127 1
+ 1483 17
= 1484 364
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
= 112 17
imp 889 1486
imp 1493 89
imp 1492 89
imp 104 1495
= 562 364
imp 1497 89
all 1498
imp 1499 89
+ 900 112
= 1501 364
imp 1502 89
imp 1500 1503
imp 1504 89
+ 563 1
= 1506 512
imp 1507 89
all 1508
imp 1509 89
* 364 17
+ 1511 127
= 1512 512
imp 1513 89
imp 1510 1514
imp 1515 89
= 7 512
imp 1517 89
all 1518
imp 1519 89
* 364 5
+ 1521 1
= 1522 512
imp 1523 89
imp 1520 1524
imp 1525 89
= 127 1
imp 1527 89
imp 37 1528
imp 1529 89
imp 1526 1530
imp 1516 1531
s 512
+ 1533 1
= 1534 519
imp 1535 89
all 1536
imp 1537 89
* 512 112
+ 1539 364
= 1540 519
imp 1541 89
imp 1538 1542
imp 1543 89
= 7 519
imp 1545 89
all 1546
imp 1547 89
* 512 5
+ 1549 1
= 1550 519
imp 1551 89
imp 1548 1552
imp 1553 89
= 364 1
imp 1555 89
imp 906 1556
imp 1557 89
imp 1554 1558
imp 1544 1559
all 1560
* 519 127
+ 1562 17
= 1563 690
imp 1564 89
imp 783 1565
imp 1566 89
= 7 690
imp 1568 89
all 1569
imp 1570 89
* 519 5
+ 1572 1
= 1573 690
imp 1574 89
imp 1571 1575
imp 1576 89
= 127 5
imp 1578 908
imp 1579 89
imp 1577 1580
imp 1567 1581
all 1582
all 1583
= 665 723
imp 1585 89
all 1586
imp 1587 89
+ 817 17
= 1589 723
imp 1590 89
imp 1588 1591
imp 1592 89
= 7 723
imp 1594 89
all 1595
imp 1596 89
* 690 5
+ 1598 1
= 1599 723
imp 1600 89
imp 1597 1601
imp 1602 89
imp 1603 910
imp 1593 1604
all 1605
all 1606
all 1607
= 891 807
imp 1609 89
imp 889 1610
imp 1611 89
= 901 807
imp 1613 89
imp 899 1614
imp 1615 89
imp 1616 910
imp 1612 1617
all 1618
all 1619
all 1620
all 1621
spec 917 364 1060
spec 1622 127 1623
spec 1608 5 1624
spec 1584 112 1625
spec 1561 1 1626
spec 1532 17 1627
mp 1505 1628 1060
mp 1494 1629 1060
mp 1492 1060 1060
intro 1631
intro 1632
mp 1496 1630 1633
intro 1634
dne 1635
intro 1636
mp 889 1060 1060
mp 1485 1638 1060
intro 1639
mp 1494 1637 1640
mp 1492 1060 1641
intro 1642
gen 1643
mp 1487 1060 1644
intro 1645
dne 1646
intro 1647
mp 1488 1060 1060
intro 1649
intro 1650
mp 1490 1060 1651
intro 1652
dne 1653
mp 1488 1648 1654
intro 1655
mp 1482 1060 1060
intro 1657
intro 1658
mp 1490 1060 1659
intro 1660
dne 1661
mp 1482 1656 1662
intro 1663
= 5 127
imp 1172 1665
imp 359 1491
imp 1667 89
imp 1666 1668
mp 1667 1060 1060
intro 1670
intro 1671
mp 1669 1060 1672
intro 1673
dne 1674
= 0 112
imp 1676 89
= 2 127
imp 1678 89
all 1679
imp 1680 89
imp 1412 229
imp 97 1682
spec 210 0 1060
spec 1683 112 1684
spec 97 112 1060
mp 1681 1685 1686
refl 0
law 1688
subst 191 0 112 1060 1689
mp 1172 1060 1690
intro 1691
mp 1677 1687 1692
mp 359 1675 1693
mp 1491 1664 1694
intro 1695
mp 1476 1060 1060
mp 974 1697 1060
intro 1698
mp 1478 1696 1699
mp 37 1060 1700
intro 1701
gen 1702
mp 976 1060 1703
intro 1704
dne 1705
intro 1706
mp 977 1060 1060
intro 1708
intro 1709
mp 979 1060 1710
intro 1711
dne 1712
mp 977 1707 1713
intro 1714
mp 972 1060 1060
intro 1716
intro 1717
mp 979 1060 1718
intro 1719
dne 1720
mp 972 1715 1721
intro 1722
mp 981 1060 1060
intro 1724
intro 1725
mp 983 1060 1726
intro 1727
dne 1728
imp 1410 89
= 2 112
imp 1731 89
all 1732
imp 1733 89
spec 1683 17 1684
spec 97 17 1060
mp 1734 1735 1736
subst 191 0 17 1060 1689
mp 919 1060 1738
intro 1739
mp 1730 1737 1740
mp 493 1729 1741
mp 980 1723 1742
mp 104 1060 1743
intro 1744
= 1 5
mp 986 1060 1060
intro 1747
intro 1748
mp 997 1060 1749
intro 1750
dne 1751
mp 919 1752 1060
refl 1
law 1754
subst 1746 1 112 1753 1755
mp 968 1060 1060
intro 1757
intro 1758
mp 983 1060 1759
intro 1760
dne 1761
mp 919 1762 1060
subst 907 112 1 1756 1763
mp 104 1060 1764
intro 1765
mp 1472 1745 1766
intro 1767
dne 1768
intro 1769
intro 1770
gen 1771
gen 1772
gen 1773
gen 1774
mp 1004 1471 1775
intro 1776
mp 921 1060 1448
spec 931 1 1060
mp 961 1779 1060
intro 1780
intro 1781
mp 934 1778 1782
intro 1783
intro 1784
gen 1785
gen 1786
gen 1787
gen 1788
mp 966 1777 1789
intro 1790
mp 934 1060 1060
intro 1792
intro 1793
mp 936 1060 1794
intro 1795
dne 1796
mp 493 1797 1741
= 147 364
imp 1799 89
imp 899 1800
imp 1801 89
imp 1802 89
all 1803
imp 1172 920
imp 1804 89
imp 359 1806
imp 1807 89
imp 1805 1808
mp 1807 1060 1060
intro 1810
intro 1811
mp 1809 1060 1812
intro 1813
dne 1814
mp 359 1815 1693
imp 1492 187
+ 890 5
= 1818 364
imp 1819 89
imp 511 1820
imp 1821 89
= 665 512
imp 1823 89
all 1824
imp 1825 89
* 364 127
+ 1827 17
= 1828 512
imp 1829 89
imp 1826 1830
imp 1831 89
* 364 112
+ 1833 1
= 1834 512
imp 1835 89
imp 1520 1836
imp 1837 89
= 127 112
imp 1839 908
imp 1840 89
imp 1838 1841
imp 1832 1842
= 562 519
imp 1844 89
all 1845
imp 1846 89
* 512 364
+ 1848 112
= 1849 519
imp 1850 89
imp 1847 1851
imp 1852 89
= 364 5
= 112 1
imp 1855 89
imp 1854 1856
imp 1857 89
imp 1554 1858
imp 1853 1859
all 1860
* 519 512
+ 1862 17
= 1863 690
imp 1864 89
imp 783 1865
imp 1866 89
= 512 5
imp 1868 908
imp 1869 89
imp 1577 1870
imp 1867 1871
all 1872
all 1873
spec 1608 112 1624
spec 1874 5 1875
spec 1861 17 1876
spec 1843 1 1877
mp 1822 1878 1060
mp 1802 1879 1060
mp 1817 1880 1633
intro 1881
dne 1882
intro 1883
mp 1799 1060 1060
intro 1885
intro 1886
mp 1801 1060 1887
intro 1888
dne 1889
mp 1799 1884 1890
intro 1891
mp 899 1060 1060
intro 1893
intro 1894
mp 1801 1060 1895
intro 1896
dne 1897
mp 899 1892 1898
intro 1899
mp 1802 1900 1060
mp 1492 1060 1901
intro 1902
gen 1903
mp 1804 1816 1904
intro 1905
dne 1906
intro 1907
mp 927 1060 1060
intro 1909
intro 1910
mp 929 1060 1911
intro 1912
dne 1913
mp 927 1908 1914
intro 1915
mp 925 1060 1060
intro 1917
intro 1918
mp 929 1060 1919
intro 1920
dne 1921
mp 925 1916 1922
intro 1923
mp 930 1924 1060
mp 37 1060 1925
intro 1926
gen 1927
mp 932 1798 1928
intro 1929
dne 1930
mp 104 1060 1931
intro 1932
mp 938 1060 1060
intro 1934
intro 1935
mp 949 1060 1936
intro 1937
dne 1938
mp 919 1939 1060
subst 1746 1 0 1940 1755
mp 921 1060 1060
intro 1942
intro 1943
mp 936 1060 1944
intro 1945
dne 1946
mp 919 1947 1060
subst 907 0 1 1941 1948
mp 104 1060 1949
intro 1950
mp 1472 1933 1951
intro 1952
dne 1953
intro 1954
intro 1955
gen 1956
gen 1957
gen 1958
gen 1959
mp 956 1791 1960
intro 1961
= 364 193
imp 1963 89
all 1964
= 216 364
imp 1966 89
all 1967
imp 1968 89
spec 337 127 1060
= 216 283
imp 1971 89
all 1972
imp 1973 89
= 216 561
imp 1975 89
all 1976
imp 1977 89
= 562 5
imp 1979 89
all 1980
imp 1981 89
imp 1982 229
imp 1978 1983
spec 1424 168 1425
spec 1984 127 1985
spec 1428 17 1429
mp 1734 1987 1736
mp 1974 1986 1988
intro 1638
intro 1990
mp 894 1060 1991
intro 1992
dne 1993
mp 889 1989 1994
mp 1969 1970 1995
= 127 17
imp 906 89
imp 1997 1998
imp 1999 89
= 562 6
imp 2001 89
all 2002
imp 2003 89
* 193 127
+ 2005 112
= 2006 512
imp 2007 89
imp 2004 2008
imp 2009 89
* 193 17
+ 2011 5
= 2012 512
imp 2013 89
imp 173 2014
imp 2015 89
= 113 364
imp 2017 89
all 2018
imp 2019 89
+ 364 1
= 2021 112
imp 2022 89
all 2023
imp 2024 89
+ 512 1
= 2026 5
imp 2027 89
all 2028
imp 2029 89
= 8 512
imp 2031 89
all 2032
imp 2033 89
imp 2034 1555
imp 2030 2035
spec 214 127 1060
spec 2036 17 2037
= 665 168
imp 2039 89
all 2040
imp 2041 89
* 6 112
+ 2043 17
= 2044 519
+ 58 127
= 2046 519
imp 2047 363
imp 2045 2048
imp 2042 2049
= 562 283
imp 2051 89
all 2052
imp 2053 89
* 168 5
+ 2055 112
= 2056 690
* 168 1
+ 2058 364
= 2059 690
imp 2060 204
imp 2057 2061
imp 2054 2062
all 2063
= 1506 561
imp 2065 89
all 2066
imp 2067 89
* 283 5
+ 2069 127
= 2070 723
= 587 723
imp 2072 204
imp 2071 2073
imp 2068 2074
all 2075
all 2076
= 569 807
= 572 807
imp 2079 204
imp 2078 2080
imp 567 2081
all 2082
all 2083
all 2084
= 569 784
= 572 784
imp 2087 204
imp 2086 2088
imp 567 2089
all 2090
all 2091
all 2092
all 2093
spec 581 512 1060
spec 2094 1 2095
spec 2085 5 2096
spec 2077 112 2097
spec 2064 17 2098
spec 2050 127 2099
mp 173 2100 1060
mp 2013 2101 1060
mp 2007 2102 1060
mp 2025 2038 2103
= 1506 168
imp 2105 89
all 2106
imp 2107 89
* 6 364
+ 2109 127
= 2110 519
+ 58 17
= 2112 519
imp 2113 2034
imp 2111 2114
imp 2108 2115
= 1534 283
imp 2117 89
all 2118
imp 2119 89
+ 2055 364
= 2121 690
+ 2058 112
= 2123 690
imp 2124 204
imp 2122 2125
imp 2120 2126
all 2127
s 519
+ 2129 1
= 2130 561
imp 2131 89
all 2132
imp 2133 89
+ 2069 512
= 2135 723
imp 2136 2073
imp 2134 2137
all 2138
all 2139
spec 2085 112 2096
spec 2140 5 2141
spec 2128 127 2142
spec 2116 17 2143
mp 2004 2144 1060
mp 2007 2145 1060
mp 2013 2146 1060
mp 2020 2104 2147
mp 1997 1060 2148
+ 2005 5
= 2006 2150
+ 1 127
= 2152 42
imp 2153 1997
+ 1 364
= 2155 13
imp 2156 1854
all 2157
spec 46 112 1060
spec 2158 5 2159
spec 2154 2005 2160
= 2110 1
= 519 1
= 2044 2112
= 1 364
refl 127
law 2166
subst 2165 127 17 2148 2167
refl 2012
law 2169
subst 2164 17 127 2168 2170
= 1 2044
subst 2172 2012 512 1060 2170
subst 2163 2012 2150 2171 2173
subst 2162 512 2150 2174 1060
mp 2151 2161 2175
mp 906 2149 2176
intro 2177
intro 2178
mp 2013 1060 1060
intro 2180
intro 2181
mp 2015 1060 2182
intro 2183
dne 2184
mp 2013 2179 2185
intro 2186
mp 173 1060 1060
intro 2188
intro 2189
mp 2015 1060 2190
intro 2191
dne 2192
mp 173 2187 2193
intro 2194
= 665 5
imp 2196 89
all 2197
imp 2198 89
+ 1241 17
= 2200 519
imp 2201 89
imp 2199 2202
imp 2203 89
subst 2204 364 193 1060 1060
mp 2016 2195 2205
intro 2206
mp 2007 1060 1060
intro 2208
intro 2209
mp 2009 1060 2210
intro 2211
dne 2212
mp 2007 2207 2213
intro 2214
mp 2004 1060 1060
intro 2216
intro 2217
mp 2009 1060 2218
intro 2219
dne 2220
mp 2004 2215 2221
intro 2222
= 1506 5
imp 2224 89
all 2225
imp 2226 89
* 1 364
+ 2228 127
= 2229 519
imp 2230 89
imp 2227 2231
imp 2232 89
subst 2233 364 193 1060 1060
mp 2010 2223 2234
mp 2000 1060 2235
intro 2236
gen 2237
mp 1965 1996 2238
intro 2239
dne 2240
intro 2241
intro 2242
gen 2243
gen 2244
gen 2245
gen 2246
gen 2247
gen 2248
mp 918 1962 2249
intro 2250
= 5 2228
imp 816 2252
imp 800 2253
all 2254
all 2255
imp 2034 2256
all 2257
* 1533 723
s 2259
= 665 2260
imp 2261 89
all 2262
imp 2263 89
* 1 2260
+ 2265 112
= 807 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2264 2271
imp 2272 89
* 1533 519
s 2274
= 7 2275
imp 2276 89
all 2277
imp 2278 89
* 1 2275
+ 2280 5
= 690 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2279 2286
imp 2287 89
= 17 1241
imp 2288 2289
imp 2273 2290
* 2129 807
s 2292
= 169 2293
imp 2294 89
all 2295
imp 2296 89
* 1 2293
+ 2298 17
= 784 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2297 2304
imp 2305 89
* 2129 690
s 2307
= 7 2308
imp 2309 89
all 2310
imp 2311 89
* 1 2308
+ 2313 5
= 723 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2312 2319
imp 2320 89
* 1 127
= 5 2322
imp 2321 2323
imp 2306 2324
all 2325
= 2021 364
imp 2327 89
all 2328
imp 2329 89
spec 2257 127 1060
spec 92 127 1060
mp 2330 2331 2332
spec 2326 5 2333
spec 2291 1 2334
mp 764 2335 1060
mp 779 2336 1060
intro 2337
s 283
* 2339 784
s 2340
= 169 2341
imp 2342 89
all 2343
imp 2344 89
* 1 2341
+ 2346 17
= 791 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2345 2352
imp 2353 89
* 2339 723
s 2355
= 7 2356
imp 2357 89
all 2358
imp 2359 89
* 1 2356
+ 2361 5
= 807 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 2360 2367
imp 2368 89
imp 2369 2252
imp 2354 2370
all 2371
all 2372
imp 1520 2373
imp 2257 2374
all 2375
= 2 364
imp 2377 89
all 2378
imp 2379 89
* 51 807
s 2381
= 169 2382
imp 2383 89
all 2384
imp 2385 89
* 1 2382
+ 2387 17
= 784 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2386 2393
imp 2394 89
= 7 718
imp 2396 89
all 2397
imp 2398 89
+ 724 5
= 723 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2399 2405
imp 2406 89
imp 2407 2323
imp 2395 2408
all 2409
all 2410
imp 2380 2411
ind 2257
= 17 2228
= 734 718
imp 2415 89
all 2416
imp 2417 89
+ 724 51
= 723 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2418 2424
imp 2425 89
* 51 723
s 2427
= 734 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 51
= 807 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
= 7 2428
imp 2442 89
all 2443
imp 2444 89
+ 2433 5
= 807 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2445 2451
imp 2452 89
= 51 1
imp 2453 2454
imp 2441 2455
= 7 2382
imp 2457 89
all 2458
imp 2459 89
+ 2387 5
= 784 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2460 2466
imp 2467 89
imp 2468 104
imp 2395 2469
all 2470
= 7 786
imp 2472 89
all 2473
imp 2474 89
+ 792 5
= 791 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 2483 104
imp 800 2484
all 2485
all 2486
= 829 462
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 460 2492
imp 2493 89
= 829 617
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 616 2499
imp 2500 89
imp 2501 104
imp 2494 2502
all 2503
all 2504
all 2505
spec 630 690 1060
spec 2506 519 2507
spec 2487 0 2508
spec 2471 51 2509
spec 2456 1 2510
mp 2426 2511 1060
mp 2407 2512 1060
* 51 364
= 1 2514
= 1506 2382
imp 2516 89
all 2517
imp 2518 89
+ 2387 364
= 784 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2519 2525
imp 2526 89
* 51 784
s 2528
= 1534 2529
imp 2530 89
all 2531
imp 2532 89
* 1 2529
+ 2534 512
= 791 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2533 2540
imp 2541 89
= 7 2529
imp 2543 89
all 2544
imp 2545 89
+ 2534 5
= 791 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2546 2552
imp 2553 89
imp 2554 1555
imp 2542 2555
* 51 791
s 2557
= 169 2558
imp 2559 89
all 2560
imp 2561 89
* 1 2558
+ 2563 17
= 829 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2562 2569
imp 2570 89
= 7 2558
imp 2572 89
all 2573
imp 2574 89
+ 2563 5
= 829 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2575 2581
imp 2582 89
imp 2583 104
imp 2571 2584
all 2585
* 283 829
s 2587
= 169 2588
imp 2589 89
all 2590
imp 2591 89
v n14
* 1 2588
+ 2594 17
= 2593 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2592 2600
imp 2601 89
= 7 2588
imp 2603 89
all 2604
imp 2605 89
+ 2594 5
= 2593 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2606 2612
imp 2613 89
imp 2614 104
imp 2602 2615
all 2616
all 2617
v n15
= 2619 462
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 460 2624
imp 2625 89
= 2619 617
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 616 2631
imp 2632 89
imp 2633 104
imp 2626 2634
all 2635
all 2636
all 2637
spec 630 807 1060
spec 2638 723 2639
spec 2618 0 2640
spec 2586 127 2641
spec 2556 5 2642
mp 2527 2643 1060
mp 2395 2644 1060
* 51 127
spec 56 127 1060
refl 2646
law 2648
subst 2515 2646 127 2647 2649
subst 2515 127 5 2645 2650
subst 2414 51 1 2513 2651
intro 2652
intro 2653
gen 2654
gen 2655
intro 2656
mp 2412 2413 2657
* 561 791
s 2659
= 7 2660
imp 2661 89
all 2662
imp 2663 89
* 1 2660
+ 2665 5
= 829 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2664 2671
imp 2672 89
imp 2673 89
all 2674
* 168 829
s 2676
= 7 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 5
= 2593 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
= 2619 318
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 307 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
all 2703
spec 335 784 1060
spec 2704 807 2705
spec 2693 17 2706
* 5 512
= 17 2708
* 563 784
s 2710
= 7 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 5
= 791 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
imp 2724 89
all 2725
* 168 791
s 2727
= 7 2728
imp 2729 89
all 2730
imp 2731 89
* 1 2728
+ 2733 5
= 829 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2732 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
= 2593 318
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 307 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
all 2754
spec 335 807 1060
spec 2755 723 2756
spec 2744 112 2757
* 17 519
= 112 2759
* 807 112
* 5 723
+ 2761 2762
s 2763
+ 2764 1
s 1533
* 2766 2593
s 2767
= 2765 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 2763
= 2619 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
* 17 807
+ 2782 5
s 2783
+ 2784 1
* 2766 791
s 2786
= 2785 2787
imp 2788 89
all 2789
imp 2790 89
* 1 2787
+ 2792 2783
= 829 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2791 2798
imp 2799 89
imp 2800 89
imp 2781 2801
imp 2802 89
imp 2803 89
all 2804
* 563 829
s 2806
= 169 2807
imp 2808 89
all 2809
imp 2810 89
* 1 2807
+ 2812 17
= 2593 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2811 2818
imp 2819 89
= 1506 807
imp 2821 89
all 2822
imp 2823 89
= 1534 784
imp 2825 89
all 2826
imp 2827 89
* 1533 2593
s 2829
= 665 2830
imp 2831 89
all 2832
imp 2833 89
* 1 2830
+ 2835 112
= 2619 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2834 2841
imp 2842 89
* 1533 791
s 2844
= 7 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 5
= 829 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
* 784 127
* 5 807
+ 2859 2860
s 2861
+ 2862 1
s 2129
* 2864 2619
s 2865
= 2863 2866
imp 2867 89
all 2868
imp 2869 89
v n16
* 1 2866
+ 2872 2861
= 2871 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2870 2878
imp 2879 89
* 17 784
+ 2881 5
s 2882
+ 2883 1
* 2864 829
s 2885
= 2884 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 2882
= 2593 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
imp 2899 89
imp 2880 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2858 2905
imp 2843 2906
imp 2828 2907
= 2130 791
imp 2909 89
all 2910
imp 2911 89
* 2129 2619
s 2913
= 169 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 17
= 2871 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
* 2129 829
s 2928
= 7 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 5
= 2593 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
* 791 112
* 5 784
+ 2943 2944
s 2945
+ 2946 1
s 690
s 2948
* 2949 2871
s 2950
= 2947 2951
imp 2952 89
all 2953
imp 2954 89
v n17
* 1 2951
+ 2957 2945
= 2956 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2955 2963
imp 2964 89
* 17 791
+ 2966 5
s 2967
+ 2968 1
* 2949 2593
s 2970
= 2969 2971
imp 2972 89
all 2973
imp 2974 89
* 1 2971
+ 2976 2967
= 2619 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2975 2982
imp 2983 89
imp 2984 89
imp 2965 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2942 2990
imp 2927 2991
imp 2912 2992
all 2993
= 665 829
imp 2995 89
all 2996
imp 2997 89
* 283 2871
s 2999
= 169 3000
imp 3001 89
all 3002
imp 3003 89
* 1 3000
+ 3005 17
= 2956 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3004 3011
imp 3012 89
* 283 2593
s 3014
= 7 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 5
= 2619 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
* 829 112
* 5 791
+ 3029 3030
s 3031
+ 3032 1
* 822 2956
s 3034
= 3033 3035
imp 3036 89
all 3037
imp 3038 89
v n18
* 1 3035
+ 3041 3031
= 3040 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3039 3047
imp 3048 89
* 17 829
+ 3050 5
s 3051
+ 3052 1
* 822 2619
s 3054
= 3053 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 3051
= 2871 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
imp 3068 89
imp 3049 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3028 3074
imp 3013 3075
imp 2998 3076
all 3077
all 3078
spec 3079 127 1060
spec 2994 5 3080
spec 2908 1 3081
mp 2824 3082 1060
mp 2820 3083 1060
mp 2724 3084 1060
* 112 690
= 127 3086
* 1 723
= 364 3088
+ 2762 1
= 562 2787
imp 3091 89
all 3092
imp 3093 89
+ 2792 127
= 829 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3094 3100
imp 3101 89
* 112 784
+ 3103 17
s 3104
+ 3105 1
= 3106 2886
imp 3107 89
all 3108
imp 3109 89
+ 2891 3104
= 2593 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3110 3116
imp 3117 89
= 7 2886
imp 3119 89
all 3120
imp 3121 89
+ 2891 5
= 2593 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3122 3128
imp 3129 89
= 2783 1
imp 3130 3131
imp 3118 3132
= 169 2971
imp 3134 89
all 3135
imp 3136 89
+ 2976 17
= 2619 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3137 3143
imp 3144 89
= 7 2971
imp 3146 89
all 3147
imp 3148 89
+ 2976 5
= 2619 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3149 3155
imp 3156 89
imp 3157 104
imp 3145 3158
all 3159
* 283 2619
s 3161
= 169 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 17
= 2871 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
= 7 3162
imp 3176 89
all 3177
imp 3178 89
+ 3167 5
= 2871 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 104
imp 3175 3188
all 3189
all 3190
= 2956 462
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 460 3196
imp 3197 89
= 2956 617
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 616 3203
imp 3204 89
imp 3205 104
imp 3198 3206
all 3207
all 3208
all 3209
spec 630 791 1060
spec 3210 784 3211
spec 3191 563 3212
spec 3160 3090 3213
spec 3133 112 3214
mp 2800 3215 1060
mp 3102 3216 1060
* 2783 723
= 1 3218
* 723 17
* 1 690
+ 3220 3221
= 1506 2768
imp 3223 89
all 3224
imp 3225 89
+ 2773 364
= 2619 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3226 3232
imp 3233 89
+ 2859 2782
s 3235
+ 3236 1
= 3237 2866
imp 3238 89
all 3239
imp 3240 89
+ 2872 3235
= 2871 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3241 3247
imp 3248 89
= 7 2866
imp 3250 89
all 3251
imp 3252 89
+ 2872 5
= 2871 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3253 3259
imp 3260 89
= 2763 1
imp 3261 3262
imp 3249 3263
= 169 2951
imp 3265 89
all 3266
imp 3267 89
+ 2957 17
= 2956 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3268 3274
imp 3275 89
= 7 2951
imp 3277 89
all 3278
imp 3279 89
+ 2957 5
= 2956 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3280 3286
imp 3287 89
imp 3288 104
imp 3276 3289
all 3290
* 283 2956
s 3292
= 169 3293
imp 3294 89
all 3295
imp 3296 89
* 1 3293
+ 3298 17
= 3040 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3297 3304
imp 3305 89
= 7 3293
imp 3307 89
all 3308
imp 3309 89
+ 3298 5
= 3040 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3310 3316
imp 3317 89
imp 3318 104
imp 3306 3319
all 3320
all 3321
v n19
= 3323 462
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 460 3328
imp 3329 89
= 3323 617
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 616 3335
imp 3336 89
imp 3337 104
imp 3330 3338
all 3339
all 3340
all 3341
spec 630 2593 1060
spec 3342 829 3343
spec 3322 563 3344
spec 3291 3222 3345
spec 3264 127 3346
mp 2781 3347 1060
mp 3234 3348 1060
* 807 1
+ 3350 2762
= 3351 3218
* 5 690
= 169 2845
imp 3354 89
all 3355
imp 3356 89
+ 2850 17
= 829 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3357 3363
imp 3364 89
= 562 2914
imp 3366 89
all 3367
imp 3368 89
+ 2919 127
= 2871 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3369 3375
imp 3376 89
= 112 3088
imp 2942 3378
imp 3377 3379
* 2948 2871
s 3381
= 169 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 17
= 2956 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
* 2948 2593
s 3396
= 7 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 5
= 2619 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
* 1 807
= 5 3411
imp 3410 3412
imp 3395 3413
all 3414
= 2026 784
imp 3416 89
all 3417
imp 3418 89
= 2026 1533
imp 3420 89
all 3421
imp 3422 89
+ 519 1
= 3424 2129
imp 3425 89
all 3426
imp 3427 89
= 2130 5
imp 3429 89
all 3430
imp 3431 89
= 3424 5
imp 3433 89
all 3434
imp 3435 89
imp 3432 3436
imp 3428 3437
+ 690 1
= 3439 17
imp 3440 89
all 3441
imp 3442 89
= 3439 5
imp 3444 89
all 3445
imp 3446 89
imp 108 3447
imp 3443 3448
all 3449
spec 125 364 1060
spec 3450 563 3451
spec 3438 807 3452
spec 102 364 1060
mp 3423 3453 3454
mp 2828 3455 1060
mp 3419 1060 3456
spec 3415 17 3457
spec 3380 5 3458
mp 2843 3459 1060
mp 3365 3460 1060
subst 985 17 3353 3461 1443
* 17 723
* 807 3463
+ 3464 2762
= 3465 1
* 690 723
* 5 3467
+ 3221 3468
* 3090 690
= 3218 1
+ 1 2762
* 3472 690
+ 5 2782
* 3474 723
= 3475 1
* 2762 690
+ 3221 3477
* 2782 723
+ 2762 3479
= 3480 3090
= 3479 1
* 723 690
* 5 3483
* 807 723
* 17 3485
= 3486 70
= 3350 3411
spec 66 723 1060
spec 3488 690 3489
refl 3484
law 3491
subst 3487 3483 3467 3490 3492
* 2782 1
* 17 3350
= 3494 3495
* 148 1
* 112 59
= 3497 3498
all 3499
spec 86 5 1060
spec 3500 723 3501
spec 3496 690 3502
subst 3482 3484 3468 3493 3503
refl 3478
law 3505
subst 3481 3477 3468 3504 3506
* 3474 1
+ 59 3494
= 3508 3509
spec 80 1 1060
spec 79 2762 3511
spec 3510 690 3512
subst 3476 3478 3469 3507 3513
= 3218 3088
+ 2782 1
+ 1 2782
= 3516 3517
spec 15 2762 1060
spec 3518 1 3519
refl 3470
law 3521
subst 3515 3090 3472 3520 3522
subst 3471 3473 3469 3514 3523
subst 3219 3470 3469 3524 3522
+ 3468 3221
* 723 807
* 17 3527
+ 3528 1
+ 1 3528
= 3529 3530
spec 15 3468 1060
spec 3531 3221 3532
= 3465 3472
* 723 3353
= 3464 1
* 723 5
* 3537 690
* 807 17
* 3539 723
= 3540 3088
spec 3488 5 3489
refl 3538
law 3543
subst 3541 3537 2762 3542 3544
= 1 3540
* 3539 1
* 807 70
= 3547 3548
* 784 5
* 3550 1
* 784 59
= 3551 3552
all 3553
spec 86 723 1060
spec 3554 5 3555
spec 3549 690 3556
subst 3546 3538 3535 3557 3544
subst 3536 3538 3477 3545 3558
subst 3536 3477 3484 3503 3559
subst 3536 3484 3468 3493 3560
+ 3535 3221
refl 3562
law 3563
subst 3534 3535 3468 3561 3564
subst 3466 3526 3469 3533 3565
subst 3466 3469 3470 3525 3566
subst 3352 3353 17 3462 3567
subst 3219 3222 127 3349 3568
subst 3089 3090 112 3217 3569
intro 3570
mp 2800 1060 1060
intro 3572
intro 3573
mp 2802 1060 3574
intro 3575
dne 3576
mp 2800 3571 3577
intro 3578
mp 2781 1060 1060
intro 3580
intro 3581
mp 2802 1060 3582
intro 3583
dne 3584
mp 2781 3579 3585
intro 3586
mp 2803 3587 1060
mp 3087 1060 3588
intro 3589
gen 3590
mp 2805 3085 3591
intro 3592
dne 3593
mp 2760 1060 3594
intro 3595
gen 3596
mp 2726 2758 3597
intro 3598
dne 3599
mp 2709 1060 3600
intro 3601
gen 3602
mp 2675 2707 3603
intro 3604
dne 3605
intro 3606
intro 3607
gen 3608
gen 3609
intro 3610
intro 3611
gen 3612
mp 2376 2658 3613
mp 2258 2338 3614
intro 3615
intro 3616
intro 3617
intro 3618
intro 3619
gen 3620
gen 3621
gen 3622
gen 3623
gen 3624
gen 3625
gen 3626
gen 3627
gen 3628
mp 885 2251 3629
intro 3630
imp 363 268
imp 229 3632
all 3633
+ 364 17
+ 3635 1
= 3636 5
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
imp 3643 89
imp 229 3644
imp 3645 89
imp 3646 89
all 3647
+ 512 112
+ 3649 1
= 3650 5
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 271 3655
imp 3656 89
imp 3657 89
imp 229 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
spec 281 113 1060
spec 3663 5 3664
* 563 5
s 3666
= 562 3667
imp 3668 89
all 3669
imp 3670 89
* 1 3667
+ 3672 127
= 17 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3671 3678
imp 3679 89
= 169 519
imp 3681 89
all 3682
imp 3683 89
* 168 690
s 3685
= 7 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 5
= 723 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 325
imp 3684 3700
all 3701
all 3702
imp 3703 89
imp 3680 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 699 650
imp 683 3713
all 3714
all 3715
imp 3716 89
all 3717
= 2021 5
imp 3719 89
all 3720
imp 3721 89
= 8 364
imp 3723 89
all 3724
imp 3725 89
imp 3726 268
imp 229 3727
all 3728
imp 3699 650
imp 3684 3730
all 3731
all 3732
imp 3733 89
all 3734
imp 3735 89
imp 2030 3736
imp 3729 3737
imp 229 3738
* 168 723
s 3740
= 7 3741
imp 3742 89
all 3743
imp 3744 89
* 1 3741
+ 3746 5
= 807 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
imp 3754 650
imp 511 3755
all 3756
all 3757
imp 3758 89
all 3759
imp 3760 89
imp 3436 3761
imp 271 3762
imp 229 3763
all 3764
= 784 521
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 518 3770
imp 3771 89
imp 3772 650
imp 511 3773
all 3774
all 3775
imp 3776 89
all 3777
imp 3778 89
imp 3447 3779
imp 271 3780
imp 229 3781
all 3782
all 3783
spec 663 127 1060
spec 3784 112 3785
spec 3765 17 3786
spec 3739 1 3787
mp 229 3788 1060
mp 3634 3789 1060
= 2021 3635
imp 3791 89
all 3792
imp 3793 89
= 2026 3649
imp 3795 89
all 3796
imp 3797 89
imp 3654 2030
imp 3798 3799
= 3424 17
imp 3801 89
all 3802
imp 3803 89
imp 108 3436
imp 3804 3805
all 3806
+ 127 5
spec 125 127 1060
spec 3807 3808 3809
spec 3800 1 3810
= 3808 3808
spec 3792 5 1060
refl 3808
law 3814
mp 3812 3813 3815
intro 3816
mp 3794 3811 3817
mp 3640 3818 1060
mp 3722 3790 3819
* 1533 5
s 3821
= 1506 3822
imp 3823 89
all 3824
imp 3825 89
* 1 3822
+ 3827 364
= 17 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 3826 3833
imp 3834 89
= 169 690
imp 3836 89
all 3837
imp 3838 89
imp 3754 325
imp 3839 3840
all 3841
all 3842
imp 3843 89
imp 3835 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
* 563 112
s 3853
= 562 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 127
= 5 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
= 7 381
imp 3868 89
all 3869
imp 3870 89
* 1 381
+ 3872 5
= 127 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3871 3878
imp 3879 89
= 112 3873
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3871 3885
imp 3886 89
imp 3880 3887
imp 3684 3888
all 3889
all 3890
imp 3891 89
imp 3867 3892
imp 3893 89
imp 3894 89
all 3895
imp 3726 416
imp 229 3897
all 3898
imp 2034 497
imp 229 3900
all 3901
* 1533 127
s 3903
= 169 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 17
= 5 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
= 364 521
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 518 3922
imp 3923 89
imp 3924 535
imp 3839 3925
all 3926
all 3927
imp 3928 89
imp 3917 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 264 3934
imp 3902 3935
imp 493 3936
imp 264 368
imp 229 3938
all 3939
= 169 384
imp 3941 89
all 3942
imp 3943 89
* 1 384
+ 3945 17
= 5 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
= 512 692
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 689 3958
imp 3959 89
= 112 692
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 689 3965
imp 3966 89
imp 3960 3967
imp 511 3968
all 3969
all 3970
imp 3971 89
imp 3953 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 363 3977
imp 3940 3978
imp 359 3979
all 3980
spec 551 1 1060
spec 550 5 3982
spec 3981 112 3983
spec 3937 17 3984
mp 225 3985 1060
mp 3899 3986 1060
= 3650 17
imp 3988 89
all 3989
imp 3990 89
= 113 3649
imp 3992 89
all 3993
imp 3994 89
+ 519 127
= 128 3996
imp 3997 89
all 3998
imp 3999 89
+ 3996 1
= 4001 5
imp 4002 89
all 4003
imp 4004 89
imp 4005 635
imp 4000 4006
= 2021 17
imp 4008 89
all 4009
imp 4010 89
imp 108 3722
imp 4011 4012
all 4013
spec 125 17 1060
spec 4014 3635 4015
spec 4007 5 4016
+ 17 364
= 4018 3635
spec 3993 364 1060
+ 1 112
= 113 4021
spec 15 17 1060
spec 4022 364 4023
mp 4019 4020 4024
intro 4025
mp 3995 4017 4026
mp 3991 4027 1060
mp 117 3987 4028
* 2129 5
s 4030
= 1534 4031
imp 4032 89
all 4033
imp 4034 89
* 1 4031
+ 4036 512
= 17 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4035 4042
imp 4043 89
= 169 723
imp 4045 89
all 4046
imp 4047 89
* 168 807
s 4049
= 7 4050
imp 4051 89
all 4052
imp 4053 89
* 1 4050
+ 4055 5
= 784 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4054 4061
imp 4062 89
imp 4063 325
imp 4048 4064
all 4065
all 4066
imp 4067 89
imp 4044 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
spec 4074 1 1060
imp 3699 3887
imp 3684 4078
all 4079
all 4080
imp 4081 89
imp 3867 4082
imp 4083 89
spec 3847 17 1060
mp 3867 1060 1060
* 283 512
s 4087
= 7 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 5
= 364 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
= 127 4094
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4092 4106
imp 4107 89
imp 4101 4108
imp 783 4109
= 364 692
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 689 4115
imp 4116 89
imp 3960 4117
imp 4048 4118
all 4119
spec 4120 5 1060
spec 4110 1 4121
mp 3684 4122 1060
imp 816 4101
imp 783 4124
imp 4063 3960
imp 4048 4126
all 4127
spec 4128 5 1060
spec 4125 1 4129
mp 3684 4130 1060
mp 3699 4131 1060
mp 3880 4123 4132
intro 4133
intro 4134
gen 4135
gen 4136
mp 4081 4086 4137
intro 4138
mp 4084 4085 4139
intro 4140
mp 3849 4077 4141
intro 4142
intro 4143
mp 3891 1060 1060
intro 4145
intro 4146
mp 3893 1060 4147
intro 4148
dne 4149
mp 3891 4144 4150
intro 4151
intro 4086
intro 4153
mp 3893 1060 4154
intro 4155
dne 4156
mp 3867 4152 4157
intro 4158
mp 3894 4159 1060
mp 4076 1060 4160
intro 4161
gen 4162
mp 3896 4029 4163
intro 4164
dne 4165
mp 3852 1060 4166
intro 4167
gen 4168
mp 3718 3820 4169
intro 4170
dne 4171
intro 4172
mp 3640 1060 1060
intro 4174
intro 4175
mp 3642 1060 4176
intro 4177
dne 4178
mp 3640 4173 4179
intro 4180
mp 3634 1060 1060
intro 4182
intro 4183
mp 3642 1060 4184
intro 4185
dne 4186
mp 3634 4181 4187
intro 4188
mp 3643 1060 1060
intro 4190
intro 4191
mp 3645 1060 4192
intro 4193
dne 4194
mp 3643 4189 4195
intro 4196
mp 229 1060 1060
intro 4198
intro 4199
mp 3645 1060 4200
intro 4201
dne 4202
mp 229 4197 4203
intro 4204
mp 3646 4205 1060
mp 3712 1060 4206
intro 4207
gen 4208
mp 3648 3665 4209
intro 4210
dne 4211
gen 4212
gen 4213
gen 4214
gen 4215
mp 716 3631 4216
intro 4217
imp 699 3887
imp 1482 4219
all 4220
all 4221
imp 4222 89
all 4223
imp 4224 89
imp 264 4225
all 4226
= 25 17
imp 4228 89
all 4229
imp 4230 89
spec 4226 5 1060
spec 92 5 1060
mp 4231 4232 4233
intro 4234
= 169 561
imp 4236 89
all 4237
imp 4238 89
imp 4239 4219
all 4240
all 4241
imp 4242 89
all 4243
imp 4244 89
imp 423 4245
imp 4226 4246
all 4247
= 2 17
imp 4249 89
all 4250
imp 4251 89
= 169 0
imp 4253 89
all 4254
imp 4255 89
imp 4256 651
all 4257
all 4258
imp 4259 89
all 4260
imp 4261 89
imp 4252 4262
ind 4226
= 512 3873
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 3871 4269
imp 4270 89
= 0 318
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 307 4276
imp 4277 89
imp 4271 4278
imp 4256 4279
all 4280
all 4281
spec 4260 0 1060
= 169 17
imp 4284 89
all 4285
imp 4286 89
spec 181 5 1060
= 665 0
imp 4289 89
all 4290
imp 4291 89
imp 97 2199
imp 4292 4293
= 562 17
imp 4295 89
all 4296
imp 4297 89
imp 108 1982
imp 4298 4299
all 4300
spec 125 6 1060
spec 4301 0 4302
spec 4294 5 4303
mp 4256 4304 1060
spec 97 5 1060
mp 4252 4305 4306
mp 4287 4288 4307
intro 4308
dne 4309
intro 4310
intro 4311
gen 4312
gen 4313
mp 4282 4283 4314
intro 4315
intro 4316
mp 4263 4264 4317
mp 264 1060 1060
= 169 563
imp 4320 89
all 4321
imp 4322 89
imp 3699 535
imp 4323 4324
all 4325
all 4326
imp 4327 89
all 4328
imp 4329 89
= 519 4094
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4092 4335
imp 4336 89
imp 4337 89
all 4338
imp 699 89
all 4340
imp 4341 89
= 723 318
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 307 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
all 4352
spec 335 364 1060
spec 4353 127 4354
spec 4342 5 4355
= 169 1533
imp 4357 89
all 4358
imp 4359 89
imp 3754 3967
imp 4360 4361
all 4362
all 4363
imp 4364 89
all 4365
imp 4366 89
* 561 364
s 4368
= 169 4369
imp 4370 89
all 4371
imp 4372 89
* 1 4369
+ 4374 17
= 5 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 4373 4380
imp 4381 89
imp 4117 3967
imp 683 4383
all 4384
all 4385
imp 4386 89
imp 4382 4387
imp 4388 89
imp 4389 89
all 4390
= 59 512
imp 4392 89
all 4393
imp 4394 89
imp 3726 4395
imp 229 4396
all 4397
= 169 766
imp 4399 89
all 4400
imp 4401 89
+ 771 17
= 5 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4402 4408
imp 4409 89
= 512 3692
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 3690 4415
imp 4416 89
= 112 3692
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 3690 4422
imp 4423 89
imp 4417 4424
imp 3684 4425
all 4426
all 4427
imp 4428 89
imp 4410 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 3726 4434
imp 4398 4435
imp 1969 4436
= 216 512
imp 4438 89
all 4439
imp 4440 89
= 59 519
imp 4442 89
all 4443
imp 4444 89
imp 264 4445
imp 229 4446
all 4447
* 283 519
s 4449
= 169 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 17
= 5 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
= 519 3747
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 3745 4468
imp 4469 89
= 112 3747
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 3745 4475
imp 4476 89
imp 4470 4477
imp 511 4478
all 4479
all 4480
imp 4481 89
imp 4463 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 2034 4487
imp 4448 4488
imp 4441 4489
all 4490
= 690 521
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 518 4496
imp 4497 89
imp 4498 535
imp 511 4499
all 4500
all 4501
imp 4502 89
imp 507 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 264 4508
imp 500 4509
imp 493 4510
all 4511
all 4512
spec 551 5 1060
spec 4513 112 4514
spec 4491 17 4515
spec 4437 1 4516
mp 359 4517 1060
= 8 519
imp 4519 89
all 4520
imp 4521 89
imp 4522 4395
imp 229 4523
spec 4524 1 1060
mp 229 4525 1060
= 128 512
imp 4527 89
all 4528
imp 4529 89
= 25 364
imp 4531 89
all 4532
imp 4533 89
imp 3722 108
imp 4534 4535
spec 125 1 1060
spec 124 112 4537
spec 4536 364 4538
mp 363 4539 1060
mp 4530 4540 1060
mp 2034 4526 4541
intro 4542
intro 4543
gen 4544
mp 371 4518 4545
= 3424 127
imp 4547 89
all 4548
imp 4549 89
= 25 690
imp 4551 89
all 4552
imp 4553 89
imp 3447 108
imp 4554 4555
spec 124 512 4537
spec 4556 112 4557
* 561 519
s 4559
= 7 4560
imp 4561 89
all 4562
imp 4563 89
* 1 4560
+ 4565 5
= 690 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4564 4571
imp 4572 89
= 8 690
imp 4574 89
all 4575
imp 4576 89
imp 4573 4577
= 8 723
imp 4579 89
all 4580
imp 4581 89
imp 3699 4582
all 4583
= 807 318
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 307 4589
imp 4590 89
= 8 807
imp 4592 89
all 4593
imp 4594 89
imp 4591 4595
all 4596
all 4597
spec 556 512 1060
spec 4598 364 4599
spec 4584 17 4600
spec 4578 1 4601
mp 4337 4602 1060
mp 4522 4558 4603
mp 4550 4604 1060
mp 363 4546 4605
= 169 2129
imp 4607 89
all 4608
imp 4609 89
imp 4063 4424
imp 4610 4611
all 4612
all 4613
imp 4614 89
all 4615
imp 4616 89
spec 4615 1 1060
= 5 364
imp 4619 89
= 665 519
imp 4621 89
all 4622
imp 4623 89
* 283 690
s 4625
= 7 4626
imp 4627 89
all 4628
imp 4629 89
* 1 4626
+ 4631 5
= 512 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4630 4637
imp 4638 89
= 127 4632
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4630 4644
imp 4645 89
imp 4639 4646
imp 4624 4647
= 364 3747
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 3745 4653
imp 4654 89
imp 4470 4655
imp 3839 4656
all 4657
spec 4658 5 1060
spec 4648 1 4659
mp 683 4660 1060
* 283 807
s 4662
= 7 4663
imp 4664 89
all 4665
imp 4666 89
* 1 4663
+ 4668 5
= 784 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4667 4674
imp 4675 89
imp 4676 4639
imp 4624 4677
* 168 784
s 4679
= 7 4680
imp 4681 89
all 4682
imp 4683 89
* 1 4680
+ 4685 5
= 791 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4684 4691
imp 4692 89
imp 4693 4470
imp 3839 4694
all 4695
spec 4696 5 1060
spec 4678 1 4697
mp 683 4698 1060
mp 3754 4699 1060
mp 4117 4661 4700
intro 4701
= 25 512
imp 4703 89
all 4704
imp 4705 89
imp 908 2199
imp 121 4707
spec 210 5 1060
spec 4708 364 4709
= 665 6
imp 4711 89
all 4712
imp 4713 89
imp 4714 121
spec 252 5 1060
spec 4715 364 4716
mp 4360 4717 1060
mp 4706 4710 4718
mp 4620 4719 1060
mp 683 4702 4720
mp 3967 1060 4721
intro 4722
* 6 690
s 4724
= 169 4725
imp 4726 89
all 4727
imp 4728 89
* 1 4725
+ 4730 17
= 127 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4729 4736
imp 4737 89
= 1 17
refl 5
law 4740
subst 4739 5 364 1060 4741
= 7 2260
imp 4743 89
all 4744
imp 4745 89
+ 2265 5
= 807 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4746 4752
imp 4753 89
= 127 2314
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 2312 4759
imp 4760 89
= 562 2260
imp 4762 89
all 4763
imp 4764 89
+ 2265 127
= 807 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4765 4771
imp 4772 89
= 1506 2293
imp 4774 89
all 4775
imp 4776 89
+ 2298 364
= 784 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4777 4783
imp 4784 89
= 7 2293
imp 4786 89
all 4787
imp 4788 89
+ 2298 5
= 784 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4789 4795
imp 4796 89
imp 4797 1527
imp 4785 4798
* 2948 784
s 4800
= 169 4801
imp 4802 89
all 4803
imp 4804 89
* 1 4801
+ 4806 17
= 791 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4805 4812
imp 4813 89
= 7 4801
imp 4815 89
all 4816
imp 4817 89
+ 4806 5
= 791 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4818 4824
imp 4825 89
imp 4826 104
imp 4814 4827
all 4828
* 283 791
s 4830
= 169 4831
imp 4832 89
all 4833
imp 4834 89
* 1 4831
+ 4836 17
= 829 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4835 4842
imp 4843 89
= 7 4831
imp 4845 89
all 4846
imp 4847 89
+ 4836 5
= 829 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4848 4854
imp 4855 89
imp 4856 104
imp 4844 4857
all 4858
all 4859
= 2593 462
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 460 4865
imp 4866 89
= 2593 617
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 616 4872
imp 4873 89
imp 4874 104
imp 4867 4875
all 4876
all 4877
all 4878
spec 630 723 1060
spec 4879 690 4880
spec 4860 364 4881
spec 4829 112 4882
spec 4799 1 4883
mp 4773 4884 1060
mp 4754 4885 1060
subst 4761 112 1 4886 1060
intro 4887
* 6 807
s 4889
= 169 4890
imp 4891 89
all 4892
imp 4893 89
* 1 4890
+ 4895 17
= 784 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4894 4901
imp 4902 89
= 1 512
refl 364
law 4905
subst 4904 364 5 4742 4906
subst 4903 5 364 4907 1060
mp 4754 4888 4908
subst 4738 364 5 4742 4909
mp 3967 1060 4910
intro 4911
mp 4620 4723 4912
intro 4913
dne 4914
intro 4915
intro 4916
gen 4917
gen 4918
mp 4364 4618 4919
intro 4920
intro 4921
mp 4386 1060 1060
intro 4923
intro 4924
mp 4388 1060 4925
intro 4926
dne 4927
mp 4386 4922 4928
intro 4929
mp 4382 1060 1060
intro 4931
intro 4932
mp 4388 1060 4933
intro 4934
dne 4935
mp 4382 4930 4936
intro 4937
mp 4389 4938 1060
mp 4617 1060 4939
intro 4940
gen 4941
mp 4391 4606 4942
intro 4943
dne 4944
mp 4367 1060 4945
intro 4946
gen 4947
mp 4339 4356 4948
intro 4949
dne 4950
mp 4330 1060 4951
intro 4952
gen 4953
mp 4224 4319 4954
intro 4955
dne 4956
intro 4957
= 25 168
imp 4959 89
all 4960
imp 4961 89
imp 186 108
imp 4962 4963
spec 124 193 4537
spec 4964 17 4965
spec 102 1 1060
mp 102 4966 4967
mp 423 4968 1060
mp 264 4958 4969
intro 4970
intro 4971
gen 4972
mp 4248 4318 4973
mp 4227 4235 4974
intro 4975
intro 4976
intro 4977
gen 4978
gen 4979
gen 4980
gen 4981
mp 664 4218 4982
intro 4983
+ 470 5
= 4985 364
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 616 4990
imp 4991 89
+ 470 17
= 4993 364
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 460 4998
imp 4999 89
= 665 4369
imp 5001 89
all 5002
imp 5003 89
* 4369 1
+ 5005 112
= 5006 512
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5004 5011
imp 5012 89
= 7 4369
imp 5014 89
all 5015
imp 5016 89
+ 5005 5
= 5018 512
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
imp 5025 907
imp 5013 5026
* 766 1
+ 5028 17
= 5029 519
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 4402 5034
imp 5035 89
+ 5028 5
= 5037 519
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 770 5042
imp 5043 89
imp 5044 104
imp 5036 5045
all 5046
= 587 690
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 586 5052
imp 5053 89
= 289 690
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 287 5059
imp 5060 89
imp 5061 104
imp 5054 5062
all 5063
all 5064
spec 606 127 1060
spec 5065 302 5066
spec 5047 5 5067
spec 5027 1 5068
+ 4374 5
= 512 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5017 5075
imp 5076 89
imp 5077 5025
* 514 1
+ 5079 5
= 5080 519
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 518 5085
imp 5086 89
imp 528 5087
all 5088
= 690 318
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 307 5094
imp 5095 89
= 309 690
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 307 5101
imp 5102 89
imp 5096 5103
all 5104
all 5105
spec 611 127 1060
spec 5106 112 5107
spec 5089 17 5108
spec 5078 5 5109
mp 469 5110 1060
mp 5000 5069 5111
spec 5078 1 5109
mp 624 5113 1060
mp 4992 5112 5114
intro 5115
intro 5116
gen 5117
gen 5118
gen 5119
gen 5120
gen 5121
mp 631 4984 5122
intro 5123
mp 307 1060 1060
intro 5125
intro 5126
mp 324 1060 5127
intro 5128
dne 5129
mp 307 1060 5130
mp 322 1060 1060
intro 5132
intro 5133
mp 324 1060 5134
intro 5135
dne 5136
spec 4995 1 1060
* 428 5
+ 5139 17
= 5140 1
subst 2165 127 318 1060 2167
= 5140 42
= 470 461
spec 66 303 1060
spec 5144 1 5145
refl 309
law 5147
subst 5143 308 317 5146 5148
subst 5141 318 127 5142 5149
mp 310 5138 5150
intro 5151
mp 4997 1060 5152
intro 5153
gen 5154
mp 321 5137 5155
intro 5156
dne 5157
mp 313 5131 5158
intro 5159
intro 5160
gen 5161
gen 5162
gen 5163
gen 5164
mp 612 5124 5165
intro 5166
imp 573 89
all 5168
+ 568 17
= 569 5170
= 2152 4021
imp 5172 1839
spec 2158 17 2159
spec 5173 568 5174
* 563 17
+ 5176 127
= 5177 1
= 512 1
* 563 1
+ 5180 112
+ 5176 112
= 5181 5182
imp 264 907
imp 121 5184
spec 214 5 1060
spec 5185 1 5186
= 665 563
imp 5188 89
all 5189
imp 5190 89
= 562 1533
imp 5192 89
all 5193
imp 5194 89
+ 3666 112
= 5196 512
+ 5180 127
= 5198 512
imp 5199 204
imp 5197 5200
imp 5195 5201
= 1506 2129
imp 5203 89
all 5204
imp 5205 89
+ 3821 127
= 5207 519
* 1533 1
+ 5209 364
= 5210 519
imp 5211 204
imp 5208 5212
imp 5206 5213
all 5214
= 1534 2948
imp 5216 89
all 5217
imp 5218 89
+ 4030 364
= 5220 690
* 2129 1
+ 5222 17
= 5223 690
imp 5224 204
imp 5221 5225
imp 5219 5226
all 5227
all 5228
s 723
= 562 5230
imp 5231 89
all 5232
imp 5233 89
* 2948 5
+ 5235 112
= 5236 723
* 2948 1
+ 5238 17
= 5239 723
imp 5240 204
imp 5237 5241
imp 5234 5242
all 5243
all 5244
all 5245
all 2085
spec 581 364 1060
spec 5247 127 5248
spec 5246 17 5249
spec 5229 112 5250
spec 5215 1 5251
spec 5202 5 5252
mp 5191 5253 1060
mp 573 5254 1060
mp 570 5255 1060
mp 108 5187 5256
= 1506 1533
imp 5258 89
all 5259
imp 5260 89
= 5177 512
= 5181 512
imp 5263 264
imp 5262 5264
imp 5261 5265
= 1534 2129
imp 5267 89
all 5268
imp 5269 89
+ 3821 364
= 5271 519
+ 5209 127
= 5273 519
imp 5274 204
imp 5272 5275
imp 5270 5276
all 5277
= 2130 2948
imp 5279 89
all 5280
imp 5281 89
+ 4030 512
= 5283 690
imp 5284 5225
imp 5282 5285
all 5286
all 5287
spec 5246 112 5249
spec 5288 17 5289
spec 5278 5 5290
spec 5266 1 5291
mp 567 5292 1060
mp 570 5293 1060
mp 573 5294 1060
mp 204 5257 5295
subst 4739 5 1 5296 4741
subst 1746 1 5 5297 1755
refl 5170
law 5299
subst 5183 5 1 5298 5300
= 1 5196
refl 572
law 5303
subst 5302 572 364 1060 5304
subst 5179 572 5170 5301 5305
subst 5178 364 5170 5306 1060
mp 5171 5175 5307
mp 1492 1060 5308
intro 5309
gen 5310
mp 5169 1060 5311
intro 5312
dne 5313
mp 37 1060 5314
intro 5315
gen 5316
mp 590 1060 5317
intro 5318
dne 5319
intro 5320
mp 598 1060 1060
intro 5322
intro 5323
mp 600 1060 5324
intro 5325
dne 5326
mp 598 5321 5327
intro 5328
mp 287 1060 1060
intro 5330
intro 5331
mp 600 1060 5332
intro 5333
dne 5334
mp 287 5329 5335
intro 5336
mp 601 5337 1060
intro 5338
mp 591 1060 1060
intro 5340
intro 5341
mp 593 1060 5342
intro 5343
dne 5344
mp 591 5339 5345
intro 5346
mp 586 1060 1060
intro 5348
intro 5349
mp 593 1060 5350
intro 5351
dne 5352
mp 586 5347 5353
intro 5354
mp 594 5355 1060
intro 5356
intro 5357
gen 5358
gen 5359
gen 5360
gen 5361
mp 607 5167 5362
intro 5363
s 5177
+ 5365 1
= 5366 5177
imp 5367 89
all 5368
imp 5369 89
spec 181 569 1060
+ 5196 1
= 5372 5177
imp 5373 89
all 5374
imp 5375 89
= 5366 5196
imp 5377 89
all 5378
imp 5379 89
* 1533 112
+ 5381 364
s 5382
+ 5383 1
* 1533 17
+ 5385 127
= 5384 5386
imp 5387 89
all 5388
imp 5389 89
+ 5386 1
= 5391 5
imp 5392 89
all 5393
imp 5394 89
= 5384 5
imp 5396 89
all 5397
imp 5398 89
imp 5395 5399
imp 5390 5400
* 2129 127
+ 5402 512
s 5403
+ 5404 1
= 5405 17
imp 5406 89
all 5407
imp 5408 89
= 5405 5
imp 5410 89
all 5411
imp 5412 89
imp 108 5413
imp 5409 5414
all 5415
s 569
spec 125 5417 1060
spec 5416 572 5418
spec 5401 569 5419
+ 5176 563
+ 5421 1
= 5422 5196
imp 5423 89
all 5424
imp 5425 89
= 5366 5421
imp 5427 89
all 5428
imp 5429 89
+ 5381 1533
= 5384 5431
imp 5432 89
all 5433
imp 5434 89
+ 5431 1
= 5436 5
imp 5437 89
all 5438
imp 5439 89
imp 5440 5399
imp 5435 5441
+ 568 561
spec 5416 5443 5418
spec 5442 572 5444
+ 5176 561
+ 5446 1
= 5447 5421
imp 5448 89
all 5449
imp 5450 89
= 5366 5446
imp 5452 89
all 5453
imp 5454 89
+ 5381 563
= 5384 5456
imp 5457 89
all 5458
imp 5459 89
+ 5456 1
= 5461 5
imp 5462 89
all 5463
imp 5464 89
imp 5465 5399
imp 5460 5466
+ 568 283
spec 5416 5468 5418
spec 5467 5443 5469
= 5417 5468
= 5365 1
imp 5472 5399
spec 110 5417 1060
spec 5473 5468 5474
= 1 5446
addS 568 112
law 5477
refl 5468
law 5479
subst 5476 5468 5417 5478 5480
mp 5471 5475 5481
mp 5455 5470 5482
+ 5176 1
= 5484 5176
imp 5485 89
all 5486
imp 5487 89
+ 5381 1
= 5489 5381
imp 5490 89
all 5491
imp 5492 89
+ 5381 5
= 5461 5494
imp 5495 89
all 5496
imp 5497 89
imp 2227 5498
imp 5493 5499
+ 5402 1
= 5501 5402
imp 5502 89
all 5503
imp 5504 89
+ 5402 17
+ 5506 1
+ 5402 5
= 5507 5508
imp 5509 89
all 5510
imp 5511 89
imp 108 5512
imp 5505 5513
all 5514
* 2948 364
+ 5516 1
= 5517 112
imp 5518 89
all 5519
imp 5520 89
+ 5516 17
+ 5522 1
= 5523 135
imp 5524 89
all 5525
imp 5526 89
imp 108 5527
imp 5521 5528
all 5529
all 5530
spec 144 568 1060
spec 5531 568 5532
spec 5515 283 5533
spec 5500 561 5534
spec 92 568 1060
mp 5488 5535 5536
mp 567 5537 1060
mp 5451 5483 5538
mp 5430 5445 5539
+ 3666 1
= 5541 5196
imp 5542 89
all 5543
imp 5544 89
= 5422 3666
imp 5546 89
all 5547
imp 5548 89
= 5436 5385
imp 5550 89
all 5551
imp 5552 89
+ 5385 1
= 5554 5
imp 5555 89
all 5556
imp 5557 89
imp 5558 5440
imp 5553 5559
+ 5402 2129
+ 5561 1
= 5562 17
imp 5563 89
all 5564
imp 5565 89
= 5562 5
imp 5567 89
all 5568
imp 5569 89
imp 108 5570
imp 5566 5571
all 5572
spec 125 5443 1060
spec 5573 571 5574
spec 5560 572 5575
* 563 168
+ 5577 1
= 5578 3666
imp 5579 89
all 5580
imp 5581 89
= 5422 5577
imp 5583 89
all 5584
imp 5585 89
* 1533 283
= 5436 5587
imp 5588 89
all 5589
imp 5590 89
+ 5587 1
= 5592 5
imp 5593 89
all 5594
imp 5595 89
imp 5596 5440
imp 5591 5597
* 561 6
spec 5573 5599 5574
spec 5598 571 5600
= 5443 5599
= 5421 1
imp 5603 5440
spec 110 5443 1060
spec 5604 5599 5605
= 1 5577
mulS 561 5
law 5608
refl 5599
law 5610
subst 5607 5599 5443 5609 5611
mp 5602 5606 5612
mp 5586 5601 5613
= 1506 563
imp 5615 89
all 5616
imp 5617 89
= 1534 1533
imp 5619 89
all 5620
imp 5621 89
= 5592 3821
imp 5623 89
all 5624
imp 5625 89
imp 2199 5626
imp 5622 5627
= 2130 2129
imp 5629 89
all 5630
imp 5631 89
* 2129 17
+ 5633 1
= 5634 4030
imp 5635 89
all 5636
imp 5637 89
imp 108 5638
imp 5632 5639
all 5640
+ 2948 1
= 5642 112
imp 5643 89
all 5644
imp 5645 89
* 2948 17
+ 5647 1
= 5648 148
imp 5649 89
all 5650
imp 5651 89
imp 108 5652
imp 5646 5653
all 5654
all 5655
spec 157 561 1060
spec 5656 561 5657
spec 5641 6 5658
spec 5628 1 5659
spec 92 561 1060
mp 5618 5660 5661
mp 186 5662 1060
mp 5582 5614 5663
mp 5549 5576 5664
= 572 572
spec 5543 17 1060
mp 5666 5667 5304
intro 5668
mp 5545 5665 5669
mp 5426 5540 5670
mp 5380 5420 5671
= 572 569
= 5196 1
imp 5674 5395
spec 110 572 1060
spec 5675 569 5676
= 1 5177
refl 569
law 5679
subst 5678 569 364 1060 5680
subst 5674 364 569 5681 1060
mp 5673 5677 5682
mp 5376 5672 5683
mp 5370 5371 5684
intro 5685
imp 204 89
spec 559 1 1060
spec 558 5 5688
mp 5687 5689 1060
mp 186 5686 5690
intro 5691
dne 5692
intro 5693
intro 5694
intro 5695
gen 5696
gen 5697
gen 5698
gen 5699
gen 5700
gen 5701
mp 582 5364 5702
intro 5703
imp 1746 89
spec 210 1 1060
spec 209 5 5706
imp 272 264
spec 206 5 1060
spec 5708 1 5709
mp 200 5710 1060
mp 204 5707 5711
imp 907 121
spec 110 5 1060
spec 5713 1 5714
subst 1746 1 5 1060 1755
mp 104 5715 5716
mp 108 1060 5717
intro 5718
mp 5705 5712 5719
intro 5720
gen 5721
gen 5722
mp 560 5704 5723
intro 5724
+ 5 317
= 5726 127
spec 4532 317 1060
* 5 428
+ 17 5729
= 5730 1
= 25 42
spec 15 5 1060
spec 5732 317 5733
subst 5731 318 127 5142 5734
mp 5727 5728 5735
intro 5736
mp 4534 1060 5737
intro 5738
gen 5739
mp 321 5137 5740
intro 5741
dne 5742
intro 5743
gen 5744
gen 5745
gen 5746
gen 5747
mp 557 5725 5748
intro 5749
s 2109
* 5751 1
* 4369 17
s 5753
= 5752 5754
imp 5755 89
all 5756
imp 5757 89
imp 925 5758
all 5759
imp 5760 89
all 5761
imp 204 368
imp 229 5763
all 5764
* 6 512
s 5766
* 5767 1
* 4088 17
s 5769
= 5768 5770
imp 5771 89
all 5772
imp 5773 89
imp 423 5774
all 5775
imp 5776 89
all 5777
imp 5778 89
imp 5765 5779
imp 359 5780
spec 442 17 1060
spec 5781 5 5782
mp 493 5783 1060
mp 500 5784 1060
+ 4374 112
= 5 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5004 5791
imp 5792 89
imp 699 3967
imp 683 5794
all 5795
all 5796
imp 5797 89
imp 5793 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
s 5139
* 427 364
+ 5805 17
* 5804 5806
+ 364 5807
= 5808 462
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 460 5813
imp 5814 89
* 766 112
s 5816
* 765 519
+ 5818 127
* 5817 5819
+ 519 5820
= 5821 521
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 518 5826
imp 5827 89
imp 528 5828
imp 511 5829
all 5830
all 5831
imp 5832 89
imp 5815 5833
imp 5834 89
s 308
* 302 127
+ 5837 5
* 5836 5838
+ 127 5839
spec 5801 5840 1060
= 25 427
imp 5842 89
all 5843
imp 5844 89
imp 121 4714
spec 175 5 1060
spec 5846 302 5847
= 128 427
imp 5849 89
all 5850
imp 5851 89
= 25 127
imp 5853 89
all 5854
imp 5855 89
imp 3722 121
imp 2020 5857
= 128 17
imp 5859 89
all 5860
imp 5861 89
imp 108 635
imp 5862 5863
all 5864
spec 125 5 1060
spec 5865 112 5866
spec 5858 302 5867
mp 5856 5868 1060
+ 2646 1
= 5870 427
imp 5871 89
all 5872
imp 5873 89
= 128 2646
imp 5875 89
all 5876
imp 5877 89
= 2021 2514
imp 5879 89
all 5880
imp 5881 89
+ 2514 1
= 5883 5
imp 5884 89
all 5885
imp 5886 89
imp 5887 3722
imp 5882 5888
= 2026 17
imp 5890 89
all 5891
imp 5892 89
imp 108 2030
imp 5893 5894
all 5895
spec 125 112 1060
spec 5896 1213 5897
spec 5889 302 5898
= 112 1213
imp 1527 3722
spec 110 112 1060
spec 5901 1213 5902
= 1 2646
spec 56 112 1060
refl 1213
law 5906
subst 5904 1213 112 5905 5907
mp 5900 5903 5908
mp 5878 5899 5909
= 128 127
imp 5911 89
all 5912
imp 5913 89
= 5883 568
imp 5915 89
all 5916
imp 5917 89
imp 3722 5918
imp 1978 5919
= 216 563
imp 5921 89
all 5922
imp 5923 89
+ 1211 1
= 5925 3666
imp 5926 89
all 5927
imp 5928 89
imp 108 5929
imp 5924 5930
all 5931
= 5925 148
imp 5933 89
all 5934
imp 5935 89
imp 108 5936
imp 493 5937
all 5938
all 5939
spec 157 51 1060
spec 5940 168 5941
spec 5932 112 5942
spec 5920 112 5943
spec 220 17 1060
mp 1974 5944 5945
spec 92 112 1060
mp 5914 5946 5947
mp 5874 5910 5948
mp 5852 5869 5949
mp 5845 5848 5950
mp 460 1060 5951
* 1 5838
+ 5953 127
* 5954 303
+ 5955 5
= 5840 5956
spec 5810 5954 1060
s 470
* 5959 5806
+ 364 5960
* 1 5806
+ 5962 364
* 5963 428
+ 5964 17
= 5961 5965
s 5005
* 4368 512
+ 5968 5
* 5967 5969
+ 512 5970
* 1 5969
+ 5972 512
* 5973 4369
+ 5974 5
= 5971 5975
all 5976
s 5028
* 765 17
+ 5979 5
* 5978 5980
+ 17 5981
* 1 5980
+ 5983 17
* 5984 766
+ 5985 5
= 5982 5986
all 5987
all 5988
spec 455 302 1060
spec 5989 127 5990
spec 5977 5 5991
spec 5966 1 5992
mp 5957 5958 5993
intro 5994
mp 5812 5952 5995
intro 5996
mp 5815 1060 5997
= 5079 5820
imp 5999 89
all 6000
imp 6001 89
= 690 4456
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 4454 6007
imp 6008 89
* 4450 1
= 6010 5
imp 6011 89
all 6012
imp 6013 89
+ 690 5
= 6015 4456
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 4454 6020
imp 6021 89
imp 6014 6022
imp 6009 6023
+ 5968 112
* 5754 6025
* 561 690
s 6027
= 169 6028
imp 6029 89
all 6030
imp 6031 89
* 1 6028
+ 6033 17
= 723 6034
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
imp 6032 6039
imp 6040 89
* 6028 1
= 6042 5
imp 6043 89
all 6044
imp 6045 89
+ 723 5
= 6047 6034
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6032 6052
imp 6053 89
imp 6046 6054
imp 6041 6055
all 6056
= 169 802
imp 6058 89
all 6059
imp 6060 89
+ 808 17
= 807 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6061 6067
imp 6068 89
* 802 1
= 6070 5
imp 6071 89
all 6072
imp 6073 89
+ 807 5
= 6075 6062
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6061 6080
imp 6081 89
imp 6074 6082
imp 6069 6083
all 6084
all 6085
= 784 462
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 460 6091
imp 6092 89
+ 784 5
= 6094 462
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 460 6099
imp 6100 89
imp 474 6101
imp 6093 6102
all 6103
all 6104
all 6105
spec 488 512 1060
spec 6106 364 6107
spec 6086 5 6108
spec 6057 1 6109
spec 6024 6026 6110
mp 528 6111 1060
= 5079 5817
imp 6113 89
all 6114
imp 6115 89
* 2275 127
s 6117
= 6010 6118
imp 6119 89
all 6120
imp 6121 89
* 6118 5
= 6010 6123
imp 6124 89
all 6125
imp 6126 89
imp 6122 6127
= 6042 17
imp 6129 89
all 6130
imp 6131 89
= 6042 69
imp 6133 89
all 6134
imp 6135 89
imp 6132 6136
all 6137
spec 249 5751 1060
spec 6138 5754 6139
spec 6128 6025 6140
* 6 519
s 6142
* 6143 1
= 6144 6118
imp 6145 89
all 6146
imp 6147 89
imp 1520 6148
spec 6149 5 1060
mp 511 6150 1060
mp 6116 6141 6151
mp 6002 6112 6152
intro 6153
intro 6154
gen 6155
gen 6156
mp 5832 5998 6157
intro 6158
mp 5835 5841 6159
intro 6160
mp 5803 1060 6161
intro 6162
gen 6163
mp 5762 5785 6164
intro 6165
dne 6166
intro 6167
intro 6168
intro 6169
gen 6170
gen 6171
gen 6172
gen 6173
mp 552 5750 6174
intro 6175
mp 460 1060 1060
intro 6177
intro 6178
mp 468 1060 6179
intro 6180
dne 6181
mp 460 1060 6182
mp 466 1060 1060
intro 6184
intro 6185
mp 468 1060 6186
intro 6187
dne 6188
+ 512 17
= 6190 5786
imp 6191 89
all 6192
imp 6193 89
= 5005 17
imp 6195 89
all 6196
+ 519 112
+ 771 127
= 6198 6199
imp 6200 89
all 6201
imp 6202 89
* 8 4369
+ 6204 112
= 6190 6205
spec 6201 8 1060
* 18 766
+ 6208 127
= 4021 6209
* 5 4369
+ 6211 112
= 1 519
refl 512
law 6214
subst 6213 512 6212 1060 6215
* 17 766
+ 6217 127
+ 6218 1
= 6219 6209
* 766 5
= 1 6221
refl 5005
law 6223
subst 6222 5005 17 1060 6224
subst 985 17 5005 6225 1443
+ 6218 6221
= 6227 1
* 127 364
* 1 6229
* 5 6229
* 5 364
+ 6232 112
+ 6231 6233
+ 5 6234
+ 2228 6235
+ 6230 6236
+ 1 6237
= 1 6209
= 6209 1
+ 6231 6232
+ 5 6241
+ 2228 6242
+ 6230 6243
+ 1 6244
+ 6245 112
* 364 512
* 5 6247
* 17 6247
* 17 512
+ 6249 6250
+ 17 6251
+ 2708 6252
+ 6248 6253
+ 5 6254
+ 6255 127
= 6256 1
+ 6244 112
+ 1 6258
+ 6254 127
+ 5 6260
= 6261 8
= 6260 1
+ 6243 112
+ 6230 6264
+ 6253 127
+ 6248 6266
+ 6248 1
= 6267 6268
= 6266 1
+ 6242 112
+ 2228 6271
+ 6252 127
+ 2708 6273
+ 2708 1
= 6274 6275
= 6273 1
+ 6241 112
+ 5 6278
+ 6251 127
+ 17 6280
= 6281 25
+ 6251 1
+ 6250 1
+ 6249 6284
= 6283 6285
* 512 519
* 112 6287
+ 6288 5
+ 6289 1
+ 6288 8
= 6290 6291
all 6292
spec 23 6231 1060
spec 6293 6232 6294
spec 6286 112 6295
refl 6279
law 6297
subst 6282 6278 6234 6296 6298
+ 6252 1
+ 17 6283
= 6300 6301
+ 112 8
= 159 6303
all 6304
spec 23 5 1060
spec 6305 6241 6306
spec 6302 112 6307
subst 6277 6279 6235 6299 6308
refl 6272
law 6310
subst 6276 6271 6235 6309 6311
+ 6253 1
+ 2708 6300
= 6313 6314
+ 2759 5
+ 6316 1
+ 2759 8
= 6317 6318
all 6319
spec 23 2228 1060
spec 6320 6242 6321
spec 6315 112 6322
subst 6270 6272 6236 6312 6323
refl 6265
law 6325
subst 6269 6264 6236 6324 6326
+ 6254 1
+ 6248 6313
= 6328 6329
* 17 6287
+ 6331 5
+ 6332 1
+ 6331 8
= 6333 6334
all 6335
spec 23 6230 1060
spec 6336 6243 6337
spec 6330 112 6338
subst 6263 6265 6237 6327 6339
refl 6259
law 6341
subst 6262 6258 6237 6340 6342
+ 6255 1
+ 5 6328
= 6344 6345
spec 23 1 1060
spec 22 6244 6347
spec 6346 112 6348
subst 6257 6259 6238 6343 6349
= 6209 2152
= 6208 1
+ 6229 364
+ 51 6353
* 13 6354
+ 5 17
+ 6247 512
+ 51 6357
* 6356 6358
= 6359 1
+ 6230 2228
+ 1 6361
+ 6362 6242
+ 6248 2708
+ 5 6364
+ 6365 6252
= 6366 1
+ 6361 6242
+ 1 6368
+ 6364 6252
+ 5 6370
= 6371 8
+ 6364 1
+ 6248 6275
= 6373 6374
spec 6336 2228 6337
spec 6375 6242 6376
refl 6369
law 6378
subst 6372 6368 6244 6377 6379
+ 6365 1
+ 5 6373
= 6381 6382
spec 22 6361 6347
spec 6383 6242 6384
subst 6367 6369 6245 6380 6385
* 1 6354
* 5 6354
+ 6387 6388
* 5 6358
* 17 6358
+ 6390 6391
= 6392 1
+ 6362 6388
+ 6365 6391
= 6395 6381
= 6391 1
* 5 51
* 5 6353
+ 6398 6399
* 17 51
* 17 6357
+ 6401 6402
= 6403 1
+ 5 6399
+ 17 6402
= 6406 25
+ 6247 1
* 17 6408
+ 6249 70
= 6409 6410
* 112 8
+ 148 238
= 6412 6413
all 6414
spec 74 5 1060
spec 6415 6229 6416
spec 6411 364 6417
refl 6405
law 6419
subst 6407 6399 6241 6418 6420
+ 1 6402
= 6403 6422
spec 53 5 1060
refl 6400
law 6425
subst 6423 6398 5 6424 6426
subst 6404 6405 6242 6421 6427
* 17 216
+ 6401 70
= 6429 6430
spec 6415 51 6416
spec 6431 6353 6432
subst 6397 6400 6242 6428 6433
refl 6394
law 6435
subst 6396 6388 6242 6434 6436
+ 1 6391
= 6392 6438
= 6390 1
* 1 6353
+ 52 6441
* 5 6357
+ 6398 6443
= 6444 1
+ 1 6441
+ 5 6443
= 6447 8
* 5 6408
+ 6248 59
= 6449 6450
spec 74 1 1060
spec 73 6229 6452
spec 6451 364 6453
refl 6446
law 6455
subst 6448 6441 6361 6454 6456
+ 1 6443
= 6444 6458
spec 53 1 1060
refl 6442
law 6461
subst 6459 52 1 6460 6462
subst 6445 6446 6362 6457 6463
* 5 216
+ 6398 59
= 6465 6466
spec 73 51 6452
spec 6467 6353 6468
subst 6440 6442 6362 6464 6469
refl 6389
law 6471
subst 6439 6387 6362 6470 6472
subst 6393 6394 6363 6437 6473
* 6356 1
+ 59 70
= 6475 6476
spec 79 5 3511
spec 6477 6354 6478
subst 6360 6389 6363 6474 6479
subst 6360 6363 6245 6386 6480
* 13 4369
* 6356 766
= 6483 6475
= 766 1
+ 6353 51
+ 6357 51
= 6487 1
+ 51 364
+ 6229 6489
+ 6247 216
+ 51 6408
= 6491 6492
+ 6287 8
+ 6287 1
+ 5 6495
= 6494 6496
all 6497
spec 34 6229 1060
spec 6498 51 6499
spec 6493 364 6500
+ 364 51
+ 6229 6502
+ 512 51
+ 6247 6504
= 6505 6408
+ 1 512
= 2026 6507
spec 15 364 1060
spec 6508 51 6509
refl 6503
law 6511
subst 6506 6502 6489 6510 6512
+ 6357 1
+ 6247 2026
= 6514 6515
+ 6287 5
+ 6517 1
= 6518 6494
all 6519
spec 23 6229 1060
spec 6520 364 6521
spec 6516 51 6522
subst 6488 6503 6490 6513 6523
subst 6488 6490 6354 6501 6524
s 6353
= 1 6487
+ 6353 0
s 6528
+ 6357 0
s 6530
= 6531 193
add0 6353
law 6533
refl 6529
law 6535
subst 6532 6528 6353 6534 6536
addS 6353 0
law 6538
subst 6488 6529 6526 6537 6539
refl 6486
law 6541
subst 6527 6486 6526 6540 6542
= 766 193
= 765 1
+ 51 127
* 6546 364
* 6489 512
= 6548 1
+ 364 6229
spec 6508 6229 6509
+ 2514 6229
+ 735 6247
+ 1 6247
= 6553 6554
spec 56 364 1060
refl 6552
law 6557
subst 6555 2514 364 6556 6558
* 6489 1
* 364 1
+ 55 6561
= 6560 6562
spec 1236 127 1237
spec 6563 364 6564
subst 6549 6552 6550 6559 6565
subst 6549 6550 6353 6551 6566
* 1 512
= 765 6568
= 563 1
+ 127 51
= 2021 2155
spec 15 127 1060
spec 6572 51 6573
= 1 6502
= 6502 1
+ 127 0
s 6577
+ 364 0
s 6579
= 6580 193
add0 127
law 6582
refl 6578
law 6584
subst 6581 6577 127 6583 6585
addS 127 0
law 6587
subst 6576 6578 561 6586 6588
refl 6571
law 6590
subst 6575 6571 561 6589 6591
subst 6570 6571 6546 6574 6592
refl 4368
law 6594
subst 6569 561 6546 6593 6595
subst 6545 6547 6353 6567 6596
refl 4369
law 6598
subst 6544 4368 6353 6597 6599
subst 6485 6526 6486 6543 6600
subst 6485 6486 6354 6525 6601
refl 6482
law 6603
subst 6484 4369 6354 6602 6604
= 6208 771
spec 5732 1 5733
refl 6204
law 6608
subst 6606 8 13 6607 6609
subst 6352 6482 6355 6605 6610
subst 6352 6355 6245 6481 6611
refl 6205
law 6613
subst 6351 6204 6245 6612 6614
subst 6240 6246 6238 6350 6615
subst 6239 6205 6238 6616 6614
+ 6235 6362
+ 6250 127
+ 6249 6619
+ 17 6620
+ 6621 6365
= 6622 1
+ 2228 6234
+ 6230 6624
+ 1 6625
+ 5 6626
+ 2708 6620
+ 6248 6628
+ 5 6629
+ 17 6630
= 6631 1
+ 5 6625
+ 1 6633
+ 17 6629
+ 5 6635
= 6636 8
= 6635 1
+ 5 6624
+ 6230 6639
+ 17 6628
+ 6248 6641
= 6642 6268
+ 17 6275
+ 2708 25
= 6644 6645
+ 5 113
= 6303 6647
all 6648
spec 34 5 1060
spec 6649 2228 6650
spec 6646 6234 6651
refl 6640
law 6653
subst 6643 6639 6236 6652 6654
+ 17 6268
+ 6248 25
= 6656 6657
spec 6649 6230 6650
spec 6658 6624 6659
subst 6638 6640 6237 6655 6660
refl 6634
law 6662
subst 6637 6633 6237 6661 6663
spec 6649 1 6650
spec 32 6625 6665
subst 6632 6634 6238 6664 6666
+ 6234 6362
+ 5 6668
+ 6620 6365
+ 17 6670
= 6671 25
= 6670 1
+ 2228 6233
+ 6230 6674
+ 1 6675
+ 6231 6676
+ 2708 6619
+ 6248 6678
+ 5 6679
+ 6249 6680
= 6681 1
+ 6231 6675
+ 1 6683
+ 6249 6679
+ 5 6685
= 6686 8
= 6685 1
+ 6231 6674
+ 6230 6689
+ 6249 6678
+ 6248 6691
= 6692 6268
+ 6249 6275
+ 6249 1
+ 2708 6695
= 6694 6696
+ 6288 1
+ 5 6698
= 6291 6699
all 6700
spec 34 6231 1060
spec 6701 2228 6702
spec 6697 6233 6703
refl 6690
law 6705
subst 6693 6689 6624 6704 6706
+ 6249 6268
+ 6248 6695
= 6708 6709
spec 6701 6230 6702
spec 6710 6674 6711
subst 6688 6690 6625 6707 6712
refl 6684
law 6714
subst 6687 6683 6625 6713 6715
+ 6249 8
+ 5 6695
= 6717 6718
spec 6701 1 6702
spec 6719 6675 6720
subst 6682 6684 6626 6716 6721
+ 6233 6362
+ 6231 6723
+ 6619 6365
+ 6249 6725
= 6726 6695
= 6725 1
+ 2228 112
+ 6230 6729
+ 1 6730
+ 6232 6731
+ 2708 127
+ 6248 6733
+ 5 6734
+ 6250 6735
= 6736 1
+ 6232 6730
+ 1 6738
+ 6250 6734
+ 5 6740
= 6741 8
= 6740 1
+ 6232 6729
+ 6230 6744
+ 6250 6733
+ 6248 6746
= 6747 6268
+ 6250 6275
+ 2708 6284
= 6749 6750
* 112 519
+ 6752 8
+ 6752 1
+ 5 6754
= 6753 6755
all 6756
spec 34 6232 1060
spec 6757 2228 6758
spec 6751 112 6759
refl 6745
law 6761
subst 6748 6744 6674 6760 6762
+ 6250 6268
+ 6248 6284
= 6764 6765
spec 6757 6230 6758
spec 6766 6729 6767
subst 6743 6745 6675 6763 6768
refl 6739
law 6770
subst 6742 6738 6675 6769 6771
+ 6250 8
+ 5 6284
= 6773 6774
spec 6757 1 6758
spec 6775 6730 6776
subst 6737 6739 6676 6772 6777
+ 112 6362
+ 6232 6779
+ 127 6365
+ 6250 6781
= 6782 6284
= 6781 1
+ 112 6361
+ 1 6785
+ 127 6364
+ 5 6787
= 6788 8
= 6787 1
+ 112 2228
+ 6230 6791
+ 127 2708
+ 6248 6793
= 6794 6268
= 128 2152
spec 15 112 1060
spec 6796 2228 6797
refl 6792
law 6799
subst 6795 6791 6729 6798 6800
+ 127 6268
+ 6248 128
= 6802 6803
+ 364 8
+ 5 2021
= 6805 6806
all 6807
spec 34 112 1060
spec 6808 6230 6809
spec 6804 2228 6810
subst 6790 6792 6730 6801 6811
refl 6786
law 6813
subst 6789 6785 6730 6812 6814
+ 127 8
+ 5 128
= 6816 6817
spec 6808 1 6809
spec 6818 6361 6819
subst 6784 6786 6731 6815 6820
refl 6780
law 6822
subst 6783 6779 6731 6821 6823
+ 6619 1
+ 6250 128
= 6825 6826
+ 6752 5
+ 6828 1
= 6829 6753
all 6830
spec 23 6232 1060
spec 6831 112 6832
spec 6827 6362 6833
subst 6728 6780 6732 6824 6834
subst 6728 6732 6676 6778 6835
refl 6724
law 6837
subst 6727 6723 6676 6836 6838
+ 6620 1
+ 6249 6825
= 6840 6841
spec 6293 6233 6294
spec 6842 6362 6843
subst 6673 6724 6677 6839 6844
subst 6673 6677 6626 6722 6845
refl 6669
law 6847
subst 6672 6668 6626 6846 6848
+ 6621 1
+ 17 6840
= 6850 6851
spec 6305 6234 6306
spec 6852 6362 6853
subst 6623 6669 6627 6849 6854
subst 6623 6627 6238 6667 6855
+ 6235 5005
+ 6621 6221
= 6858 6850
= 6221 1
* 6354 1
* 6358 5
= 6862 1
* 6353 1
+ 55 6864
* 51 5
* 6357 5
+ 6866 6867
= 6868 1
+ 1 6864
+ 5 6867
= 6871 8
= 6867 1
* 6229 1
+ 6874 6561
* 6247 5
+ 6876 1549
= 6877 1
+ 6230 6561
+ 6248 1549
= 6880 6268
* 512 1
= 6882 6568
spec 66 364 1060
spec 6883 1 6884
refl 6879
law 6886
subst 6881 6561 2228 6885 6887
+ 1 1549
= 6877 6889
= 6876 1
* 127 2228
* 364 2708
= 6893 1
* 2322 364
* 6232 1
* 5 6561
= 6896 6897
spec 86 1 1060
spec 85 127 6899
spec 6898 364 6900
* 1483 364
* 1521 512
= 6903 6568
= 6561 2228
spec 66 127 1060
spec 6905 1 6906
refl 6902
law 6908
subst 6904 1483 2322 6907 6909
= 1 6903
* 1521 1
* 364 59
= 6912 6913
* 1549 1
* 512 59
= 6915 6916
all 6917
spec 86 127 1060
spec 6918 1 6919
spec 6914 364 6920
subst 6911 6902 6892 6921 6909
subst 6894 6902 6895 6910 6922
subst 6894 6895 6230 6901 6923
* 127 6561
* 364 1549
= 6926 6561
refl 6925
law 6928
subst 6927 6561 2228 6885 6929
* 6247 1
* 364 6882
= 6931 6932
spec 6918 364 6919
spec 6933 1 6934
subst 6891 6925 6892 6930 6935
subst 6891 6892 6230 6924 6936
refl 6875
law 6938
subst 6890 6874 6230 6937 6939
subst 6878 6879 6361 6888 6940
* 6357 1
+ 6931 6882
= 6942 6943
* 6517 1
* 6287 1
+ 6946 59
= 6945 6947
all 6948
spec 80 6229 1060
spec 6949 364 6950
spec 6944 1 6951
subst 6873 6875 6361 6941 6952
refl 6870
law 6954
subst 6872 6864 6361 6953 6955
+ 1 6867
= 6868 6957
spec 56 1 1060
refl 6865
law 6960
subst 6958 55 1 6959 6961
subst 6869 6870 6362 6956 6962
* 6358 1
+ 55 6942
= 6964 6965
spec 1236 6353 1237
spec 6966 1 6967
subst 6863 6865 6362 6963 6968
= 6221 64
subst 6970 4369 6354 6602 6224
subst 6860 6861 6362 6969 6971
refl 6857
law 6973
subst 6859 5005 6362 6972 6974
+ 1 6221
= 6227 6976
= 6218 1
= 6218 2152
= 6217 1
= 6217 70
refl 6211
law 6982
subst 6981 4369 6354 6602 6983
subst 6980 6388 6242 6434 6984
refl 6212
law 6986
subst 6979 6211 6242 6985 6987
subst 6978 6271 6235 6309 6988
+ 6212 5005
refl 6990
law 6991
subst 6977 6212 6235 6989 6992
subst 6228 6857 6618 6975 6993
subst 6228 6618 6238 6856 6994
subst 6228 6238 6205 6617 6995
subst 6220 5005 17 6226 6996
subst 6210 6212 512 6216 6997
mp 6206 6207 6998
intro 6999
mp 6203 1060 7000
intro 7001
gen 7002
mp 6197 1060 7003
intro 7004
dne 7005
mp 6194 1060 7006
intro 7007
gen 7008
mp 465 6189 7009
intro 7010
dne 7011
mp 479 6183 7012
intro 7013
intro 7014
intro 7015
gen 7016
gen 7017
gen 7018
gen 7019
gen 7020
mp 489 6176 7021
intro 7022
* 666 891
+ 112 7024
= 7025 1
* 5 112
* 1 7027
* 17 112
* 1 7029
* 112 112
* 17 7031
* 1 7032
+ 17 7029
+ 5 7034
+ 7033 7035
+ 7030 7036
+ 7028 7037
+ 64 7038
* 5 891
+ 7040 112
* 7041 561
+ 7042 17
= 1 7043
= 7043 1
+ 7033 7034
+ 7030 7046
+ 7028 7047
+ 64 7048
+ 7049 5
* 5 17
* 17 127
* 5 7052
* 112 127
* 5 7054
* 127 127
* 112 7056
* 5 7057
+ 112 7054
+ 7058 7059
+ 7055 7060
+ 7053 7061
+ 7051 7062
+ 7063 17
= 7064 1
+ 7048 5
+ 64 7066
+ 7062 17
+ 7051 7068
+ 7051 1
= 7069 7070
= 7068 1
+ 7047 5
+ 7028 7073
+ 7061 17
+ 7053 7075
+ 7053 1
= 7076 7077
= 7075 1
+ 7046 5
+ 7030 7080
+ 7060 17
+ 7055 7082
+ 7055 1
= 7083 7084
= 7082 1
+ 7034 5
+ 7033 7087
+ 7059 17
+ 7058 7089
+ 7058 1
= 7090 7091
= 7089 1
+ 5 7029
+ 17 7094
+ 112 25
+ 17 113
= 7096 7097
all 6818
spec 34 17 1060
spec 7099 5 7100
spec 7098 7029 7101
+ 7029 5
+ 17 7103
+ 7054 17
+ 112 7105
= 7106 113
+ 7054 1
+ 1 7054
= 7108 7109
spec 15 7029 1060
spec 7110 5 7111
refl 7104
law 7113
subst 7107 7103 7094 7112 7114
+ 7059 1
+ 112 7108
= 7116 7117
+ 3808 1
= 7119 6816
all 7120
spec 23 17 1060
spec 7121 7029 7122
spec 7118 5 7123
subst 7093 7104 7095 7115 7124
subst 7093 7095 7035 7102 7125
refl 7088
law 7127
subst 7092 7087 7035 7126 7128
+ 7060 1
+ 7058 7116
= 7130 7131
* 364 364
* 127 7133
* 17 7134
+ 7135 5
+ 7136 1
+ 7135 8
= 7137 7138
all 7139
spec 23 7033 1060
spec 7140 7034 7141
spec 7132 5 7142
subst 7086 7088 7036 7129 7143
refl 7081
law 7145
subst 7085 7080 7036 7144 7146
+ 7061 1
+ 7055 7130
= 7148 7149
* 17 6229
+ 7151 5
+ 7152 1
+ 7151 8
= 7153 7154
all 7155
spec 23 7030 1060
spec 7156 7046 7157
spec 7150 5 7158
subst 7079 7081 7037 7147 7159
refl 7074
law 7161
subst 7078 7073 7037 7160 7162
+ 7062 1
+ 7053 7148
= 7164 7165
* 112 364
* 17 7167
+ 7168 5
+ 7169 1
+ 7168 8
= 7170 7171
all 7172
spec 23 7028 1060
spec 7173 7047 7174
spec 7166 5 7175
subst 7072 7074 7038 7163 7176
refl 7067
law 7178
subst 7071 7066 7038 7177 7179
+ 7063 1
+ 7051 7164
= 7181 7182
+ 7103 1
+ 7029 8
= 7184 7185
all 7186
spec 23 64 1060
spec 7187 7048 7188
spec 7183 5 7189
subst 7065 7067 7039 7180 7190
= 7043 42
= 7042 1
+ 7030 17
+ 64 7194
+ 51 112
* 7195 7196
+ 7055 112
+ 7051 7198
* 7199 6546
= 7200 1
+ 64 7028
+ 7202 7047
+ 7051 7053
+ 7204 1
+ 7051 7077
= 7205 7206
spec 7187 7028 7188
spec 7207 7047 7208
* 64 7196
* 7194 7196
+ 7210 7211
* 7051 6546
* 7198 6546
+ 7213 7214
= 7215 1
+ 7202 7211
+ 7204 7214
= 7218 7205
= 7214 1
+ 7030 7033
+ 7221 7034
+ 7055 7058
+ 7223 1
+ 7055 7091
= 7224 7225
spec 7156 7033 7157
spec 7226 7034 7227
* 7030 7196
* 17 7196
+ 7229 7230
* 7055 6546
* 112 6546
+ 7232 7233
= 7234 1
+ 7221 7230
+ 7223 7233
= 7237 7224
= 7233 1
+ 6401 7029
* 112 51
+ 7241 7054
= 7242 7109
spec 53 17 1060
refl 7240
law 7245
subst 7243 6401 17 7244 7246
* 112 216
+ 7241 238
= 7248 7249
* 127 8
+ 900 1483
= 7251 7252
all 7253
spec 74 17 1060
spec 7254 51 7255
spec 7250 112 7256
subst 7239 7240 7034 7247 7257
refl 7236
law 7259
subst 7238 7230 7034 7258 7260
+ 1 7233
= 7234 7262
= 7232 1
* 7030 51
* 7030 112
+ 7265 7266
* 7055 51
* 7055 127
+ 7268 7269
= 7270 1
+ 7030 7266
+ 7055 7269
= 7273 7084
= 7269 1
* 7029 112
* 1 7276
* 7054 127
* 5 7278
= 7279 59
* 7054 1
* 112 1483
= 7281 7282
* 900 1
* 127 59
= 7284 7285
all 7286
spec 86 17 1060
spec 7287 112 7288
spec 7283 112 7289
refl 7277
law 7291
subst 7280 7276 7032 7290 7292
* 7055 1
* 5 7281
= 7294 7295
spec 85 7029 6899
spec 7296 112 7297
subst 7275 7277 7033 7293 7298
refl 7272
law 7300
subst 7274 7266 7033 7299 7301
+ 1 7269
= 7270 7303
spec 53 7030 1060
refl 7267
law 7306
subst 7304 7265 7030 7305 7307
subst 7271 7272 7221 7302 7308
* 7055 216
+ 7268 7294
= 7310 7311
* 7151 8
* 7151 5
* 7151 1
+ 7314 7315
= 7313 7316
all 7317
spec 74 7030 1060
spec 7318 51 7319
spec 7312 112 7320
subst 7264 7267 7221 7309 7321
refl 7231
law 7323
subst 7263 7229 7221 7322 7324
subst 7235 7236 7222 7261 7325
* 7198 1
+ 7294 238
= 7327 7328
* 7152 1
+ 7315 59
= 7330 7331
all 7332
spec 80 7030 1060
spec 7333 17 7334
spec 7329 7196 7335
subst 7220 7231 7222 7326 7336
subst 7220 7222 7047 7228 7337
refl 7217
law 7339
subst 7219 7211 7047 7338 7340
+ 1 7214
= 7215 7342
= 7213 1
* 64 51
* 64 112
+ 7345 7346
* 7051 51
* 7051 127
+ 7348 7349
= 7350 1
+ 64 7346
+ 7051 7349
= 7353 7070
* 7051 1
* 5 70
= 7355 7356
spec 85 5 6899
spec 7357 112 7358
refl 7352
law 7360
subst 7354 7346 7028 7359 7361
+ 1 7349
= 7350 7363
spec 53 64 1060
refl 7347
law 7366
subst 7364 7345 64 7365 7367
subst 7351 7352 7202 7362 7368
* 7051 216
+ 7348 7355
= 7370 7371
* 7029 8
* 7029 5
* 7029 1
+ 7374 7375
= 7373 7376
all 7377
spec 74 64 1060
spec 7378 51 7379
spec 7372 112 7380
subst 7344 7347 7202 7369 7381
refl 7212
law 7383
subst 7343 7210 7202 7382 7384
subst 7216 7217 7203 7341 7385
* 7199 1
+ 7355 7327
= 7387 7388
* 7103 1
+ 7375 59
= 7390 7391
all 7392
spec 80 64 1060
spec 7393 7194 7394
spec 7389 7196 7395
subst 7201 7212 7203 7386 7396
subst 7201 7203 7049 7209 7397
* 7195 283
* 7199 561
= 7400 7387
= 561 1
+ 112 51
spec 6796 51 6797
= 1 6571
= 6571 1
+ 112 0
s 7407
= 6578 193
add0 112
law 7410
refl 7408
law 7412
subst 7409 7407 112 7411 7413
addS 112 0
law 7415
subst 7406 7408 283 7414 7416
refl 7403
law 7418
subst 7405 7403 283 7417 7419
subst 7402 7403 7196 7404 7420
refl 7399
law 7422
subst 7401 283 7196 7421 7423
* 1 561
= 7042 7425
= 7041 1
+ 64 7030
+ 7428 17
+ 7051 7055
+ 7430 1
+ 7051 7084
= 7431 7432
spec 7187 7030 7188
spec 7433 17 7434
= 7041 4021
= 7040 1
* 1 7094
* 5 25
+ 7051 59
= 7439 7440
spec 73 5 6452
spec 7441 7029 7442
= 7040 59
= 891 1
= 891 42
= 1483 2322
spec 66 112 1060
spec 7447 17 7448
refl 445
law 7450
subst 7446 348 7029 7449 7451
subst 7445 7103 7094 7112 7452
refl 448
law 7454
subst 7444 445 7094 7453 7455
subst 7437 7438 7428 7443 7456
refl 449
law 7458
subst 7436 448 7428 7457 7459
subst 7427 7429 7195 7435 7460
refl 450
law 7462
subst 7426 449 7195 7461 7463
subst 7193 7399 7197 7424 7464
subst 7193 7197 7049 7398 7465
refl 451
law 7467
subst 7192 450 7049 7466 7468
subst 7045 7050 7039 7191 7469
subst 7044 451 7039 7470 7468
+ 7033 7094
+ 7030 7472
+ 7028 7473
+ 64 7474
+ 17 7475
+ 17 7054
+ 7058 7477
+ 7055 7478
+ 7053 7479
+ 7051 7480
+ 112 7481
= 7482 1
+ 17 7474
+ 64 7484
+ 112 7480
+ 7051 7486
= 7487 7070
= 7486 1
+ 17 7473
+ 7028 7490
+ 112 7479
+ 7053 7492
= 7493 7077
= 7492 1
+ 17 7472
+ 7030 7496
+ 112 7478
+ 7055 7498
= 7499 7084
= 7498 1
+ 7033 7095
+ 112 7477
+ 7058 7503
= 7504 7091
refl 7502
law 7506
subst 7505 7095 7035 7102 7507
+ 112 7091
+ 7058 113
= 7509 7510
spec 7099 7033 7100
spec 7511 7094 7512
subst 7501 7502 7036 7508 7513
refl 7497
law 7515
subst 7500 7496 7036 7514 7516
+ 112 7084
+ 7055 113
= 7518 7519
spec 7099 7030 7100
spec 7520 7472 7521
subst 7495 7497 7037 7517 7522
refl 7491
law 7524
subst 7494 7490 7037 7523 7525
+ 112 7077
+ 7053 113
= 7527 7528
spec 7099 7028 7100
spec 7529 7473 7530
subst 7489 7491 7038 7526 7531
refl 7485
law 7533
subst 7488 7484 7038 7532 7534
+ 112 7070
+ 7051 113
= 7536 7537
spec 7099 64 7100
spec 7538 7474 7539
subst 7483 7485 7039 7535 7540
= 7025 113
= 7024 1
+ 1 1241
+ 51 7544
* 7545 7094
* 5 127
+ 5 7547
+ 51 7548
* 7549 7477
= 7550 1
+ 7028 7221
+ 64 7552
+ 7094 7553
+ 7053 7223
+ 7051 7555
+ 7477 7556
= 7557 1
+ 7033 7029
+ 7030 7559
+ 7028 7560
+ 64 7561
+ 5 7562
+ 7058 7054
+ 7055 7564
+ 7053 7565
+ 7051 7566
+ 17 7567
= 7568 1
+ 5 7561
+ 64 7570
+ 17 7566
+ 7051 7572
= 7573 7070
= 7572 1
+ 5 7560
+ 7028 7576
+ 17 7565
+ 7053 7578
= 7579 7077
= 7578 1
+ 5 7559
+ 7030 7582
+ 17 7564
+ 7055 7584
= 7585 7084
+ 17 7091
+ 7058 25
= 7587 7588
spec 6649 7033 6650
spec 7589 7029 7590
refl 7583
law 7592
subst 7586 7582 7472 7591 7593
+ 17 7084
+ 7055 25
= 7595 7596
spec 6649 7030 6650
spec 7597 7559 7598
subst 7581 7583 7473 7594 7599
refl 7577
law 7601
subst 7580 7576 7473 7600 7602
+ 17 7077
+ 7053 25
= 7604 7605
spec 6649 7028 6650
spec 7606 7560 7607
subst 7575 7577 7474 7603 7608
refl 7571
law 7610
subst 7574 7570 7474 7609 7611
+ 17 7070
+ 7051 25
= 7613 7614
spec 6649 64 6650
spec 7615 7561 7616
subst 7569 7571 7475 7612 7617
+ 7029 7553
+ 5 7619
+ 7054 7556
+ 17 7621
= 7622 25
= 7621 1
+ 7029 7552
+ 64 7625
+ 7054 7555
+ 7051 7627
= 7628 7070
= 7627 1
+ 7029 7221
+ 7028 7631
+ 7054 7223
+ 7053 7633
= 7634 7077
= 7633 1
+ 7029 7033
+ 7030 7637
+ 7054 7058
+ 7055 7639
= 7640 7084
spec 7110 7033 7111
refl 7638
law 7643
subst 7641 7637 7559 7642 7644
+ 7054 7084
+ 7055 7108
= 7646 7647
+ 6229 8
+ 6229 1
+ 5 7650
= 7649 7651
all 7652
spec 34 7029 1060
spec 7653 7030 7654
spec 7648 7033 7655
subst 7636 7638 7560 7645 7656
refl 7632
law 7658
subst 7635 7631 7560 7657 7659
+ 7054 7077
+ 7053 7108
= 7661 7662
spec 7653 7028 7654
spec 7663 7221 7664
subst 7630 7632 7561 7660 7665
refl 7626
law 7667
subst 7629 7625 7561 7666 7668
+ 7054 7070
+ 7051 7108
= 7670 7671
spec 7653 64 7654
spec 7672 7552 7673
subst 7624 7626 7562 7669 7674
refl 7620
law 7676
subst 7623 7619 7562 7675 7677
+ 7477 1
+ 17 7108
= 7679 7680
spec 6305 7029 6306
spec 7681 7553 7682
subst 7558 7620 7563 7678 7683
subst 7558 7563 7475 7618 7684
* 51 7094
* 7544 7094
+ 7686 7687
* 51 7477
* 7548 7477
+ 7689 7690
= 7691 1
+ 7094 7687
+ 7477 7690
= 7694 7679
= 7690 1
+ 7028 7033
+ 7428 7697
+ 7053 7058
+ 7430 7699
= 7700 1
+ 7030 7697
+ 64 7702
+ 7055 7699
+ 7051 7704
= 7705 7070
+ 7055 7077
+ 7053 7084
= 7707 7708
+ 7151 1
+ 5 7710
= 7154 7711
all 7712
spec 34 7030 1060
spec 7713 7028 7714
spec 7709 7033 7715
refl 7703
law 7717
subst 7706 7702 7552 7716 7718
spec 7433 7697 7434
subst 7701 7703 7553 7719 7720
* 1241 7094
+ 7438 7722
* 5 7477
* 7547 7477
+ 7724 7725
= 7726 1
+ 7428 7722
+ 7430 7725
= 7729 7431
= 7725 1
* 1241 5
* 1241 7029
+ 7732 7733
* 7547 17
* 7547 7054
+ 7735 7736
= 7737 1
+ 7028 7733
+ 7053 7736
= 7740 7077
= 7736 1
* 112 7029
* 1 7743
* 127 7054
* 5 7745
= 7746 59
= 7745 1
* 348 112
* 890 127
= 7750 2322
refl 7749
law 7752
subst 7751 348 7029 7449 7753
= 1 7750
* 890 1
* 127 238
= 7756 7757
all 6914
spec 86 112 1060
spec 7759 17 7760
spec 7758 112 7761
subst 7755 7749 7743 7762 7753
subst 7748 7749 7276 7754 7763
subst 7748 7276 7032 7290 7764
refl 7744
law 7766
subst 7747 7743 7032 7765 7767
* 7547 1
* 5 1483
= 7769 7770
spec 85 112 6899
spec 7771 7029 7772
subst 7742 7744 7033 7768 7773
refl 7739
law 7775
subst 7741 7733 7033 7774 7776
+ 1 7736
= 7737 7778
= 7735 1
* 1 148
* 5 146
= 7782 59
spec 7447 5 7448
refl 7781
law 7785
subst 7783 148 7027 7784 7786
spec 7771 5 7772
subst 7780 7781 7028 7787 7788
refl 7734
law 7790
subst 7779 7732 7028 7789 7791
subst 7738 7739 7697 7777 7792
* 7547 25
+ 7735 7769
= 7794 7795
* 17 364
* 7797 8
* 7797 5
* 7797 1
+ 7799 7800
= 7798 7801
all 7802
spec 74 1241 1060
spec 7803 5 7804
spec 7796 7029 7805
subst 7731 7734 7697 7793 7806
refl 7728
law 7808
subst 7730 7722 7697 7807 7809
+ 1 7725
= 7726 7811
refl 7723
law 7813
subst 7812 7438 7428 7443 7814
subst 7727 7728 7698 7810 7815
* 7548 1
+ 59 7769
= 7817 7818
spec 79 1241 3511
spec 7819 7094 7820
subst 7696 7723 7698 7816 7821
subst 7696 7698 7553 7721 7822
refl 7693
law 7824
subst 7695 7687 7553 7823 7825
+ 1 7690
= 7691 7827
= 7689 1
* 51 7029
+ 6866 7830
* 51 7054
+ 1211 7832
= 7833 1
+ 5 7830
+ 17 7832
= 7836 25
spec 56 7029 1060
refl 7835
law 7839
subst 7837 7830 7029 7838 7840
+ 1 7832
= 7833 7842
spec 56 5 1060
refl 7831
law 7845
subst 7843 6866 5 7844 7846
subst 7834 7835 7094 7841 7847
* 51 25
+ 1211 55
= 7849 7850
* 51 8
+ 6866 55
= 7852 7853
all 7854
spec 74 51 1060
spec 7855 5 7856
spec 7851 7029 7857
subst 7829 7831 7094 7848 7858
refl 7688
law 7860
subst 7828 7686 7094 7859 7861
subst 7692 7693 7554 7826 7862
* 7549 1
+ 55 7817
= 7864 7865
spec 1236 7544 1237
spec 7866 7094 7867
subst 7551 7688 7554 7863 7868
subst 7551 7554 7475 7685 7869
* 7545 445
* 7549 891
= 7872 7864
refl 7871
law 7874
subst 7873 445 7094 7453 7875
* 1 891
= 7024 7877
= 666 1
+ 7544 51
+ 7548 51
= 7881 1
+ 51 1241
+ 1 7883
+ 5 216
+ 51 8
= 7885 7886
spec 34 1 1060
spec 33 51 7888
spec 7887 1241 7889
+ 1241 51
+ 1 7891
+ 7547 51
+ 5 7893
= 7894 8
+ 7547 1
+ 1 7547
= 7896 7897
spec 15 1241 1060
spec 7898 51 7899
refl 7892
law 7901
subst 7895 7891 7883 7900 7902
+ 7548 1
+ 5 7896
= 7904 7905
spec 22 1241 6347
spec 7906 51 7907
subst 7882 7892 7884 7903 7908
subst 7882 7884 7545 7890 7909
s 7544
= 1 7881
+ 7544 0
s 7913
+ 7548 0
s 7915
= 7916 193
add0 7544
law 7918
refl 7914
law 7920
subst 7917 7913 7544 7919 7921
addS 7544 0
law 7923
subst 7882 7914 7911 7922 7924
refl 7880
law 7926
subst 7912 7880 7911 7925 7927
= 666 193
= 568 1
* 7196 1
* 6546 5
= 7932 1
+ 55 238
+ 6866 900
= 7935 1
+ 1 238
+ 5 900
= 7938 8
spec 7447 1 7448
refl 7937
law 7941
subst 7939 238 1241 7940 7942
+ 1 900
= 7935 7944
refl 7934
law 7946
subst 7945 55 1 6959 7947
subst 7936 7937 7544 7943 7948
* 6546 1
+ 55 1483
= 7950 7951
spec 1236 112 1237
spec 7952 1 7953
subst 7933 7934 7544 7949 7954
= 568 64
refl 288
law 7957
subst 7956 283 7196 7421 7958
subst 7930 7931 7544 7955 7959
refl 444
law 7961
subst 7929 288 7544 7960 7962
subst 7879 7911 7880 7928 7963
subst 7879 7880 7545 7910 7964
refl 446
law 7966
subst 7878 444 7545 7965 7967
subst 7543 7871 7546 7876 7968
subst 7543 7546 7475 7870 7969
refl 447
law 7971
subst 7542 446 7475 7970 7972
subst 7026 7476 7039 7541 7973
subst 7026 7039 451 7471 7974
gen 7975
gen 7976
gen 7977
gen 7978
mp 456 7023 7979
intro 7980
imp 423 5758
all 7982
imp 7983 89
all 7984
imp 7985 89
imp 204 7986
all 7987
spec 7987 1 1060
spec 92 1 1060
mp 92 7989 7990
intro 7991
imp 287 5758
all 7993
imp 7994 89
all 7995
imp 7996 89
imp 379 7997
imp 7987 7998
all 7999
= 7 0
imp 8001 89
all 8002
imp 8003 89
imp 8004 434
all 8005
imp 8006 89
all 8007
imp 8008 89
imp 97 8009
ind 7987
s 2043
* 8012 1
* 303 0
s 8014
= 8013 8015
imp 8016 89
all 8017
imp 8018 89
imp 8004 8019
all 8020
spec 8007 0 1060
spec 181 1 1060
imp 97 186
imp 4256 8024
= 665 17
imp 8026 89
all 8027
imp 8028 89
imp 108 2199
imp 8029 8030
all 8031
spec 125 193 1060
spec 8032 0 8033
spec 8025 1 8034
mp 8004 8035 1060
mp 97 8036 1431
mp 180 8023 8037
intro 8038
dne 8039
intro 8040
gen 8041
mp 8021 8022 8042
intro 8043
intro 8044
mp 8010 8011 8045
spec 4964 5 4965
mp 102 8047 4967
mp 379 8048 1060
mp 204 1060 8049
= 7 561
imp 8051 89
all 8052
imp 8053 89
* 766 17
s 8055
= 5768 8056
imp 8057 89
all 8058
imp 8059 89
imp 8054 8060
all 8061
imp 8062 89
all 8063
imp 8064 89
* 384 5
= 8066 5967
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
= 113 112
imp 8073 89
all 8074
imp 8075 89
* 514 5
= 8077 5978
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 925 8084
imp 5914 8085
imp 4398 8086
imp 1969 8087
imp 2034 4445
imp 229 8089
all 8090
* 685 5
s 6010
= 8092 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 379 8100
imp 4534 8101
imp 8091 8102
imp 4441 8103
all 8104
= 216 519
imp 8106 89
all 8107
imp 8108 89
= 59 690
imp 8110 89
all 8111
imp 8112 89
imp 363 8113
imp 229 8114
all 8115
* 3686 5
* 4626 1
s 8118
= 8117 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 379 8126
imp 375 8127
imp 8116 8128
imp 8109 8129
all 8130
all 8131
spec 400 112 1060
spec 8132 17 8133
spec 8105 17 8134
spec 8088 5 8135
mp 359 8136 1060
mp 371 8137 1060
spec 92 17 1060
mp 8076 8138 8139
mp 972 8140 1060
= 7 563
imp 8142 89
all 8143
imp 8144 89
* 2275 17
s 8146
= 6144 8147
imp 8148 89
all 8149
imp 8150 89
imp 8145 8151
all 8152
imp 8153 89
all 8154
imp 8155 89
= 7 1533
imp 8157 89
all 8158
imp 8159 89
* 4725 1
* 2308 17
s 8162
= 8161 8163
imp 8164 89
all 8165
imp 8166 89
imp 8160 8167
all 8168
imp 8169 89
all 8170
imp 8171 89
* 127 8147
+ 8173 17
* 2275 8174
s 8175
= 6144 8176
imp 8177 89
all 8178
imp 8179 89
imp 8145 8180
all 8181
* 17 5967
+ 8183 1
spec 8170 8184 1060
* 3686 1
= 8186 5
imp 8187 89
all 8188
imp 8189 89
s 6221
* 5817 8191
* 112 8191
+ 8193 5
* 766 8194
s 8195
= 1 8176
* 2275 1
s 8198
* 127 8199
+ 8200 1
* 2275 8201
s 8202
* 6118 8199
= 8203 8204
* 2308 1
s 8206
* 5 8207
+ 8208 1
* 2308 8209
s 8210
* 2308 5
s 8212
* 8213 8207
= 8211 8214
all 8215
spec 411 766 1060
spec 8216 112 8217
spec 8205 5 8218
refl 8196
law 8220
subst 8197 8196 8192 8219 8221
= 1 127
imp 8223 89
* 6118 8147
= 6144 8225
imp 8226 89
all 8227
imp 8228 89
* 2308 364
s 8230
= 8186 8231
imp 8232 89
all 8233
imp 8234 89
* 8231 5
= 8186 8236
imp 8237 89
all 8238
imp 8239 89
imp 8235 8240
= 6070 17
imp 8242 89
all 8243
imp 8244 89
= 6070 69
imp 8246 89
all 8247
imp 8248 89
imp 8245 8249
all 8250
* 193 512
s 8252
spec 249 8253 1060
spec 8251 5817 8254
spec 8241 8191 8255
= 8161 8231
imp 8257 89
all 8258
imp 8259 89
imp 1520 8260
spec 8261 1 1060
spec 209 127 5706
spec 252 1 1060
spec 251 127 8264
mp 8145 8265 1060
mp 3726 8263 8266
mp 8224 8267 1060
mp 899 8262 8268
mp 6148 8256 8269
mp 8229 1060 8270
intro 8271
* 2308 112
s 8273
* 8231 8274
= 8161 8275
imp 8276 89
all 8277
imp 8278 89
subst 1746 1 127 1060 1755
* 1533 690
s 8281
* 8282 1
= 8283 5
imp 8284 89
all 8285
imp 8286 89
* 8191 5817
= 1 8225
* 6118 1
* 1 6118
= 8290 8291
spec 66 5817 1060
spec 8292 8191 8293
refl 8192
law 8295
subst 8289 8192 8288 8294 8296
* 563 519
s 8298
* 8299 1
= 8300 8147
imp 8301 89
all 8302
imp 8303 89
= 8283 8274
imp 8305 89
all 8306
imp 8307 89
* 8274 5
= 8283 8309
imp 8310 89
all 8311
imp 8312 89
imp 8308 8313
* 2129 723
s 8315
* 8316 1
= 8317 17
imp 8318 89
all 8319
imp 8320 89
= 8317 69
imp 8322 89
all 8323
imp 8324 89
imp 8321 8325
all 8326
* 561 512
s 8328
spec 249 8329 1060
spec 8327 8191 8330
spec 8314 5817 8331
* 8329 17
= 8333 8191
spec 8302 17 1060
mp 8334 8335 1060
intro 8336
mp 8304 8332 8337
subst 8287 8288 8192 8297 8338
subst 8279 127 1 8280 8339
mp 8229 1060 8340
intro 8341
mp 8224 8272 8342
intro 8343
dne 8344
subst 8190 8192 8196 8222 8345
intro 8346
gen 8347
mp 8182 8185 8348
intro 8349
mp 8172 1060 8350
intro 8351
gen 8352
mp 8069 1060 8353
intro 8354
dne 8355
mp 8156 1060 8356
intro 8357
gen 8358
mp 8072 8141 8359
intro 8360
dne 8361
mp 8065 1060 8362
intro 8363
gen 8364
mp 7985 8050 8365
intro 8366
dne 8367
intro 8368
intro 8369
gen 8370
mp 8000 8046 8371
mp 7988 7992 8372
intro 8373
intro 8374
gen 8375
gen 8376
mp 443 7981 8377
intro 8378
s 148
* 17 8380
+ 8381 5
* 112 8382
s 8383
= 8384 1
* 17 17
* 5 8386
* 1 8387
+ 870 7051
+ 8388 8389
+ 51 8390
s 348
* 8392 8380
= 1 8393
= 8393 1
+ 51 7051
+ 51 870
* 8396 8397
+ 51 7029
+ 51 7027
* 8399 8400
= 8401 1
+ 8388 7051
+ 8397 8403
* 5 7032
+ 8405 7029
+ 8400 8406
= 8407 1
+ 870 8403
+ 51 8409
+ 7027 8406
+ 51 8411
= 8412 216
+ 8405 1
+ 7027 8414
+ 7027 1
+ 8405 8416
= 8415 8417
+ 7052 8
+ 7052 1
+ 5 8420
= 8419 8421
all 8422
spec 34 870 1060
spec 8423 8388 8424
spec 8418 7051 8425
refl 8410
law 8427
subst 8413 8409 8390 8426 8428
+ 8400 1
+ 51 8416
= 8430 8431
+ 1232 1
= 8433 7886
all 8434
spec 23 51 1060
spec 8435 870 8436
spec 8432 8403 8437
subst 8408 8410 8391 8429 8438
* 51 8397
* 7051 8397
+ 8440 8441
* 51 8400
* 7029 8400
+ 8443 8444
= 8445 1
+ 8397 8441
+ 8400 8444
= 8448 8430
= 8444 1
+ 7051 8388
+ 7029 1
+ 1 7029
= 8452 8453
spec 15 7051 1060
spec 8454 8388 8455
* 7051 870
+ 7348 8457
* 7029 51
* 7029 7027
+ 8459 8460
= 8461 1
+ 7051 8457
+ 7029 8460
= 8464 8452
= 8460 1
* 1 8386
* 5 8467
* 5 7031
* 17 8469
= 8470 1
* 64 8386
spec 7357 8386 7358
* 59 8386
* 69 7031
* 1 7031
= 8475 8476
= 70 870
spec 66 5 1060
spec 8478 1 8479
refl 8474
law 8481
subst 8477 59 64 8480 8482
= 1 8475
spec 3500 1 3501
spec 84 8386 8485
subst 8484 8474 8468 8486 8482
subst 8471 8474 8472 8483 8487
subst 8471 8472 8388 8473 8488
* 17 870
* 5 8490
* 112 7027
* 17 8492
= 8493 70
= 8492 1
* 870 17
* 7027 1
* 5 238
= 8497 8498
spec 85 17 6899
spec 8499 17 8500
* 70 17
* 148 112
= 8503 1241
= 238 1241
spec 66 17 1060
spec 8505 1 8506
refl 8502
law 8508
subst 8504 70 870 8507 8509
= 1 8503
spec 7287 1 7288
spec 3499 17 8512
subst 8511 8502 8490 8513 8509
subst 8495 8502 8496 8510 8514
subst 8495 8496 8467 8501 8515
refl 8491
law 8517
subst 8494 8490 8467 8516 8518
* 17 238
= 7375 8520
spec 3500 17 3501
spec 8521 870 8522
subst 8466 8491 8468 8519 8523
subst 8466 8468 8388 8489 8524
refl 8463
law 8526
subst 8465 8457 8388 8525 8527
+ 1 8460
= 8461 8529
spec 53 7051 1060
refl 8458
law 8532
subst 8530 7348 7051 8531 8533
subst 8462 8463 8451 8528 8534
* 7029 216
+ 8459 7375
= 8536 8537
* 7054 8
* 7054 5
+ 8540 7281
= 8539 8541
all 8542
spec 74 7051 1060
spec 8543 51 8544
spec 8538 870 8545
subst 8450 8458 8451 8535 8546
subst 8450 8451 8403 8456 8547
refl 8447
law 8549
subst 8449 8441 8403 8548 8550
+ 1 8444
= 8445 8552
= 8443 1
* 51 51
* 51 870
+ 8555 8556
* 51 7027
+ 8555 8558
= 8559 1
+ 51 8556
+ 51 8558
= 8562 216
spec 56 870 1060
refl 8561
law 8565
subst 8563 8556 870 8564 8566
+ 1 8558
= 8559 8568
spec 56 51 1060
refl 8557
law 8571
subst 8569 8555 51 8570 8572
subst 8560 8561 8397 8567 8573
* 51 216
+ 8555 55
= 8575 8576
spec 7855 51 7856
spec 8577 870 8578
subst 8554 8557 8397 8574 8579
refl 8442
law 8581
subst 8553 8440 8397 8580 8582
subst 8446 8447 8404 8551 8583
* 8399 1
+ 55 7375
= 8585 8586
spec 1236 7051 1237
spec 8587 8397 8588
subst 8402 8442 8404 8584 8589
subst 8402 8404 8391 8439 8590
* 8396 402
* 8399 8380
= 8593 8585
= 8380 1
+ 870 51
+ 1 7027
= 8416 8597
spec 15 870 1060
spec 8598 51 8599
s 870
+ 7027 51
= 1 8602
= 8602 1
+ 870 0
s 8605
+ 7027 0
s 8607
= 8608 193
add0 870
law 8610
refl 8606
law 8612
subst 8609 8605 870 8611 8613
addS 870 0
law 8615
subst 8604 8606 8601 8614 8616
refl 8596
law 8618
subst 8603 8596 8601 8617 8619
= 8380 193
refl 402
law 8622
subst 8621 70 870 8507 8623
subst 8595 8601 8596 8620 8624
subst 8595 8596 8397 8600 8625
refl 8592
law 8627
subst 8594 402 8397 8626 8628
* 1 8380
= 8393 8630
= 8392 1
+ 7051 51
spec 8454 51 8455
s 7051
+ 7029 51
= 1 8636
= 8636 1
+ 7051 0
s 8639
+ 7029 0
s 8641
= 8642 193
add0 7051
law 8644
refl 8640
law 8646
subst 8643 8639 7051 8645 8647
addS 7051 0
law 8649
subst 8638 8640 8635 8648 8650
refl 8633
law 8652
subst 8637 8633 8635 8651 8653
= 8392 193
spec 8505 5 8506
refl 407
law 8657
subst 8655 69 7051 8656 8658
subst 8632 8635 8633 8654 8659
subst 8632 8633 8396 8634 8660
refl 408
law 8662
subst 8631 407 8396 8661 8663
subst 8395 8592 8398 8629 8664
subst 8395 8398 8391 8591 8665
subst 8394 408 8391 8666 8663
+ 8390 51
+ 7027 7029
+ 8405 8669
+ 8670 51
= 8671 1
+ 51 8389
+ 8388 8673
+ 8405 216
+ 51 8414
= 8675 8676
* 17 7057
+ 8678 8
+ 8678 1
+ 5 8680
= 8679 8681
all 8682
spec 34 8388 1060
spec 8683 51 8684
spec 8677 8389 8685
+ 8389 51
+ 8388 8687
+ 8669 51
+ 8405 8689
= 8690 8414
= 8689 1
+ 870 8396
+ 7027 216
= 8694 8431
spec 8423 51 8424
spec 8695 7051 8696
+ 870 8633
+ 7027 8636
= 8699 8416
refl 8698
law 8701
subst 8700 8633 8396 8634 8702
+ 8669 1
+ 7027 8452
= 8704 8705
+ 7052 5
+ 8707 1
= 8708 8419
all 8709
spec 23 870 1060
spec 8710 7051 8711
spec 8706 51 8712
subst 8692 8698 8693 8703 8713
subst 8692 8693 8673 8697 8714
refl 8688
law 8716
subst 8691 8687 8673 8715 8717
+ 8670 1
+ 8405 8704
= 8719 8720
+ 8678 5
+ 8722 1
= 8723 8679
all 8724
spec 23 8388 1060
spec 8725 8389 8726
spec 8721 51 8727
subst 8672 8688 8674 8718 8728
subst 8672 8674 8391 8686 8729
s 8390
= 1 8671
+ 8390 0
s 8733
+ 8670 0
s 8735
= 8736 193
add0 8390
law 8738
refl 8734
law 8740
subst 8737 8733 8390 8739 8741
addS 8390 0
law 8743
subst 8672 8734 8731 8742 8744
refl 8668
law 8746
subst 8732 8668 8731 8745 8747
= 8384 193
= 8383 1
* 1 7051
+ 8751 5
+ 1 8752
* 17 8753
* 5 7029
+ 8755 17
+ 5 8756
* 112 8757
= 8758 1
* 17 8752
+ 70 8760
* 112 8756
+ 148 8762
= 8763 1
+ 870 8760
+ 7027 8762
= 8766 8416
= 8762 1
* 17 8751
+ 8769 69
* 112 8755
+ 8771 348
= 8772 1
+ 8388 69
+ 8405 348
= 8775 8414
refl 8774
law 8777
subst 8776 69 7051 8656 8778
+ 1 348
= 8772 8780
= 8771 1
* 17 7051
* 1 8783
* 5 7743
= 8785 59
= 7743 1
* 7051 17
spec 8521 17 8522
* 69 17
= 7749 1241
refl 8790
law 8792
subst 8791 69 7051 8656 8793
= 1 7749
* 348 1
* 112 70
= 8796 8797
spec 7287 5 7288
spec 8798 17 8799
subst 8795 8790 8783 8800 8793
subst 8787 8790 8788 8794 8801
subst 8787 8788 8387 8789 8802
refl 8784
law 8804
subst 8786 8783 8387 8803 8805
* 870 7051
spec 8499 7051 8500
* 70 7051
* 148 7029
= 8810 7030
refl 8809
law 8812
subst 8811 70 870 8507 8813
= 1 8810
spec 3499 7051 8512
subst 8815 8809 8769 8816 8813
subst 8782 8809 8807 8814 8817
subst 8782 8807 8784 8808 8818
subst 8782 8784 8388 8806 8819
refl 8770
law 8821
subst 8781 8769 8388 8820 8822
subst 8773 8774 8403 8779 8823
+ 8755 1
* 112 8825
+ 8771 238
= 8826 8827
spec 7254 8751 7255
spec 8828 5 8829
subst 8768 8770 8403 8824 8830
refl 8765
law 8832
subst 8767 8760 8403 8831 8833
+ 1 8762
= 8763 8835
refl 8761
law 8837
subst 8836 70 870 8507 8838
subst 8764 8765 8409 8834 8839
spec 7254 1 7255
spec 6414 8752 8841
subst 8759 8761 8409 8840 8842
subst 8759 8409 8390 8426 8843
= 8383 238
= 8382 1
+ 8752 1
+ 8756 5
= 8848 1
+ 8751 13
+ 8755 8
+ 5 8825
= 8851 8852
* 17 7054
+ 8854 8
+ 8854 1
+ 5 8856
= 8855 8857
all 8858
spec 34 8751 1060
spec 8859 1 8860
spec 8853 5 8861
+ 8751 8
+ 8755 18
= 8864 8825
refl 8863
law 8866
subst 8865 8 13 6607 8867
+ 8756 1
+ 8755 25
= 8869 8870
+ 8854 5
+ 8872 1
= 8873 8855
all 8874
spec 23 8751 1060
spec 8875 5 8876
spec 8871 1 8877
subst 8849 8863 8850 8868 8878
subst 8849 8850 8753 8862 8879
= 8382 13
= 8381 1
* 5 8397
* 17 8400
= 8884 1
+ 5 8751
spec 5732 8751 5733
* 5 870
+ 6398 8888
* 17 7027
+ 6401 8890
= 8891 1
+ 5 8888
+ 17 8890
= 8894 25
= 8890 1
* 64 17
spec 7357 17 7358
* 59 17
* 69 112
= 8900 1241
refl 8899
law 8902
subst 8901 59 64 8480 8903
= 1 8900
spec 84 17 8485
subst 8905 8899 8888 8906 8903
subst 8896 8899 8897 8904 8907
subst 8896 8897 8751 8898 8908
refl 8893
law 8910
subst 8895 8888 8751 8909 8911
+ 1 8890
= 8891 8913
refl 8889
law 8915
subst 8914 6398 5 6424 8916
subst 8892 8893 8886 8912 8917
spec 6431 870 6432
subst 8885 8889 8886 8918 8919
subst 8885 8886 8752 8887 8920
= 8381 70
refl 403
law 8923
subst 8922 402 8397 8626 8924
subst 8882 8883 8752 8921 8925
refl 404
law 8927
subst 8881 403 8752 8926 8928
subst 8846 8847 8753 8880 8929
refl 405
law 8931
subst 8845 404 8753 8930 8932
subst 8750 8754 8390 8844 8933
refl 406
law 8935
subst 8749 405 8390 8934 8936
subst 8385 8731 8668 8748 8937
subst 8385 8668 8391 8730 8938
subst 8385 8391 408 8667 8939
gen 8940
gen 8941
gen 8942
mp 412 8379 8943
intro 8944
* 4088 5
* 8329 1
s 8947
= 8946 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
= 58 364
imp 8956 89
all 8957
spec 4397 193 1060
spec 220 1 1060
mp 220 8959 8960
= 113 127
imp 8962 89
all 8963
imp 8964 89
imp 635 186
imp 1482 8966
spec 8032 17 8033
spec 8967 112 8968
+ 193 5
= 8970 17
spec 421 5 1060
+ 6 17
= 8973 1
+ 51 13
+ 168 5
= 1 8976
= 8976 1
+ 51 17
+ 8979 5
= 8980 1
+ 51 18
= 8982 216
refl 7886
law 8984
subst 8983 8 13 6607 8985
+ 8979 1
+ 51 25
= 8987 8988
spec 8435 5 8436
spec 8989 1 8990
subst 8981 7886 8975 8986 8991
= 8976 13
= 168 1
+ 5 51
spec 5732 51 5733
+ 17 51
= 1 8997
= 8997 1
+ 5 0
s 9000
+ 17 0
s 9002
= 9003 193
add0 5
law 9005
refl 9001
law 9007
subst 9004 9000 5 9006 9008
addS 5 0
law 9010
subst 8999 9001 6 9009 9011
refl 8995
law 9013
subst 8998 8995 6 9012 9014
subst 8994 8995 1232 8996 9015
refl 7
law 9017
subst 8993 6 1232 9016 9018
subst 8978 8433 8975 8992 9019
subst 8977 7 8975 9020 9018
+ 216 5
spec 8435 1 8436
spec 8434 5 9023
= 8973 42
= 6 1
+ 1 51
spec 15 1 1060
spec 14 51 9028
= 1 8995
= 8995 1
s 1267
= 9001 193
add0 1
law 9034
refl 9032
law 9036
subst 9033 1267 1 9035 9037
addS 1 0
law 9039
subst 9031 9032 193 9038 9040
refl 9027
law 9042
subst 9030 9027 193 9041 9043
subst 9026 9027 216 9029 9044
refl 8970
law 9046
subst 9025 193 216 9045 9047
subst 8974 9022 8975 9024 9048
subst 8974 8975 7 9021 9049
subst 8974 7 17 1060 9050
mp 8971 8972 9051
intro 9052
mp 423 8969 9053
mp 8965 9054 1060
mp 925 8961 9055
* 4560 5
s 8300
= 9057 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
* 4088 1
* 4087 4087
* 4087 9067
s 9068
= 9066 9069
imp 9070 89
all 9071
= 216 4087
imp 9073 89
all 9074
imp 9075 89
spec 346 380 1060
= 216 568
imp 9078 89
all 9079
imp 9080 89
imp 229 9081
imp 1978 9082
spec 236 168 1060
spec 9083 364 9084
mp 1974 9085 5945
mp 4441 9086 1060
mp 9076 9077 9087
* 751 5
s 8283
= 9089 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
* 561 17
* 561 4559
* 9098 9099
+ 9100 5
* 4560 9101
= 9102 9058
imp 9103 89
all 9104
imp 9105 89
* 283 4087
* 2069 9107
+ 9108 1
spec 9095 9109 1060
* 4088 9109
* 8329 9108
s 9112
= 9111 9113
spec 9104 9108 1060
= 9102 1
* 4088 9108
+ 9117 9066
* 4560 9100
+ 9119 9057
= 9120 1
+ 9117 9069
* 4559 4559
* 4559 9123
s 9124
+ 9119 9125
= 9126 1
* 513 9108
s 9128
+ 9117 9129
* 4449 9100
s 9131
+ 9119 9132
= 9133 1
+ 4088 513
* 9135 9108
s 9136
+ 4560 4449
* 9138 9100
s 9139
* 1 9100
s 9141
= 9140 9142
= 1 8299
= 8299 1
+ 283 168
* 9146 512
s 9147
+ 561 283
* 9149 519
s 9150
= 9151 1
+ 4087 513
s 9153
= 1 9138
+ 4560 1
+ 4559 1
s 9157
= 9156 9158
spec 11 4087 1060
spec 9159 513 9160
refl 9135
law 9162
subst 9155 9135 9154 9161 9163
= 9151 193
* 9149 1
+ 571 288
= 9166 9167
+ 563 5
* 9169 1
+ 5180 59
= 9170 9171
all 9172
spec 80 283 1060
spec 9173 168 9174
spec 9168 512 9175
refl 9148
law 9177
subst 9165 9147 9153 9176 9178
subst 9152 9154 9135 9164 9179
* 1 519
s 9181
= 8299 9182
+ 283 17
s 9184
= 1 9149
addS 283 17
law 9187
refl 9146
law 9189
subst 9186 9146 9185 9188 9190
= 563 193
+ 561 112
= 1 9193
refl 9184
law 9195
subst 9194 9184 127 1060 9196
refl 561
law 9198
subst 9192 127 9184 9197 9199
subst 6570 9185 9146 9191 9200
refl 8329
law 9202
subst 9183 561 9146 9201 9203
subst 9145 9148 9135 9180 9204
subst 9144 8329 9135 9205 9203
refl 9137
law 9207
subst 9143 9135 8329 9206 9208
+ 9117 9128
s 9210
+ 9119 9131
s 9212
= 9213 193
= 1 9139
* 9138 1
* 4560 1
* 4449 1
+ 9217 9218
= 9216 9219
+ 751 5
* 9221 1
* 751 1
+ 9223 59
= 9222 9224
all 9225
spec 80 4088 1060
spec 9226 513 9227
spec 9220 9108 9228
refl 9136
law 9230
subst 9215 9136 9210 9229 9231
refl 9211
law 9233
subst 9214 9210 9136 9232 9234
addS 9117 9128
law 9236
subst 9134 9211 9137 9235 9237
subst 9134 9137 9113 9209 9238
+ 9119 193
= 9126 9240
= 1 9131
= 9131 1
* 168 2069
* 512 9107
* 9244 9245
* 519 9099
* 1 9247
= 9248 9124
* 283 9098
= 1 9250
= 9250 1
* 283 2055
* 283 17
* 561 9254
= 9255 571
refl 9253
law 9257
subst 9256 2055 512 1060 9258
+ 8755 7027
+ 7051 9260
+ 5 9261
= 1 9255
= 9255 1
+ 5 7051
* 7196 9265
* 6546 7034
= 9267 1
+ 9265 9260
+ 7034 1
+ 17 8452
= 9270 9271
spec 6305 7051 6306
spec 9272 9260 9273
* 51 9265
* 112 9265
+ 9275 9276
* 51 7034
* 127 7034
+ 9278 9279
= 9280 1
+ 9265 9276
+ 7034 9279
= 9283 9270
= 9279 1
+ 7027 8755
+ 1 7052
= 8420 9287
spec 15 7027 1060
spec 9288 8755 9289
* 112 7051
+ 148 9291
* 127 7029
+ 146 9293
= 9294 1
+ 7027 9291
+ 7052 9293
= 9297 8420
= 9293 1
* 5 348
* 17 890
= 9301 70
refl 9300
law 9303
subst 9302 348 7029 7449 9304
* 7027 17
* 7052 1
* 17 1483
= 9307 9308
spec 3500 112 3501
spec 9309 17 9310
* 148 17
* 146 112
= 9313 1241
refl 9312
law 9315
subst 9314 148 7027 7784 9316
= 1 9313
* 146 1
* 127 70
= 9319 9320
spec 7759 5 7760
spec 9321 17 9322
subst 9318 9312 9291 9323 9316
subst 9299 9312 9306 9317 9324
subst 9299 9306 9300 9311 9325
subst 9299 9300 8755 9305 9326
refl 9296
law 9328
subst 9298 9291 8755 9327 9329
+ 1 9293
= 9294 9331
refl 9292
law 9333
subst 9332 148 7027 7784 9334
subst 9295 9296 9286 9330 9335
* 127 25
+ 146 1483
= 9337 9338
* 364 8
+ 1521 6561
= 9340 9341
all 9342
spec 74 112 1060
spec 9343 5 9344
spec 9339 7051 9345
subst 9285 9292 9286 9336 9346
subst 9285 9286 9260 9290 9347
refl 9282
law 9349
subst 9284 9276 9260 9348 9350
+ 1 9279
= 9280 9352
= 9278 1
* 51 7051
+ 6866 9355
+ 1211 7830
= 9357 1
+ 5 9355
+ 17 7830
= 9360 25
spec 56 7051 1060
refl 9359
law 9363
subst 9361 9355 7051 9362 9364
+ 1 7830
= 9357 9366
refl 9356
law 9368
subst 9367 6866 5 7844 9369
subst 9358 9359 9265 9365 9370
spec 7851 7051 7857
subst 9354 9356 9265 9371 9372
refl 9277
law 9374
subst 9353 9275 9265 9373 9375
subst 9281 9282 9269 9351 9376
spec 7952 9265 7953
subst 9268 9277 9269 9377 9378
subst 9268 9269 9262 9274 9379
* 7196 2055
* 6546 9254
= 9382 7950
= 9254 1
* 8979 5
* 7196 17
= 9386 1
+ 6866 69
+ 1211 348
= 9389 1
+ 5 69
+ 17 348
= 9392 25
refl 9391
law 9394
subst 9393 69 7051 8656 9395
= 9389 8780
refl 9388
law 9398
subst 9397 6866 5 7844 9399
subst 9390 9391 9265 9396 9400
= 7931 7934
spec 1236 17 1237
spec 9402 5 9403
subst 9387 9388 9265 9401 9404
= 9254 870
= 283 1
spec 4022 51 4023
= 1 7403
= 7403 1
= 7408 193
add0 17
law 9412
refl 9003
law 9414
subst 9411 9002 17 9413 9415
addS 17 0
law 9417
subst 9410 9003 168 9416 9418
refl 8997
law 9420
subst 9409 8997 168 9419 9421
subst 9407 8997 8979 9408 9422
refl 2055
law 9424
subst 9406 168 8979 9423 9425
subst 9384 9385 9265 9405 9426
refl 9381
law 9428
subst 9383 2055 9265 9427 9429
* 1 9254
= 9255 9431
subst 9432 283 7196 7421 9258
subst 9264 9381 9266 9430 9433
subst 9264 9266 9262 9380 9434
subst 9263 9253 9262 9435 9258
+ 5 7027
* 8979 9437
+ 17 7052
* 7196 9439
= 9440 1
+ 7051 8755
+ 9437 9442
+ 7029 8854
+ 9439 9444
= 9445 1
+ 7027 9442
+ 5 9447
+ 7052 9444
+ 17 9449
= 9450 25
= 9449 1
+ 7051 9286
+ 7052 8854
+ 7029 9454
= 9455 8452
refl 9453
law 9457
subst 9456 9286 9260 9290 9458
+ 7052 8452
+ 7029 8420
= 9460 9461
+ 7167 8
+ 7167 1
+ 5 9464
= 9463 9465
all 9466
spec 34 7027 1060
spec 9467 7051 9468
spec 9462 8755 9469
subst 9452 9453 9261 9459 9470
refl 9448
law 9472
subst 9451 9447 9261 9471 9473
+ 9439 1
+ 17 8420
= 9475 9476
spec 6305 7027 6306
spec 9477 9442 9478
subst 9446 9448 9262 9474 9479
* 51 9437
* 17 9437
+ 9481 9482
* 51 9439
* 112 9439
+ 9484 9485
= 9486 1
+ 9437 9482
+ 9439 9485
= 9489 9475
= 9485 1
+ 69 8890
* 112 7052
+ 348 9493
= 9494 1
+ 7051 8890
+ 7029 9493
= 9497 8452
= 9493 1
* 7051 112
spec 8521 112 8522
* 348 127
= 9502 2322
refl 8900
law 9504
subst 9503 69 7051 8656 9505
= 1 9502
spec 8798 112 8799
subst 9507 8900 8890 9508 9505
subst 9499 8900 9500 9506 9509
subst 9499 9500 8755 9501 9510
refl 9496
law 9512
subst 9498 8890 8755 9511 9513
+ 1 9493
= 9494 9515
refl 9492
law 9517
subst 9516 69 7051 8656 9518
subst 9495 9496 9442 9514 9519
* 112 25
+ 348 238
= 9521 9522
spec 7254 5 7255
spec 9523 7027 9524
subst 9491 9492 9442 9520 9525
refl 9488
law 9527
subst 9490 9482 9442 9526 9528
+ 1 9485
= 9486 9530
= 9484 1
+ 6866 8558
* 51 7052
+ 1211 9534
= 9535 1
+ 5 8558
+ 17 9534
= 9538 25
spec 56 7027 1060
refl 9537
law 9541
subst 9539 8558 7027 9540 9542
+ 1 9534
= 9535 9544
refl 9533
law 9546
subst 9545 6866 5 7844 9547
subst 9536 9537 9437 9543 9548
spec 7851 7027 7857
subst 9532 9533 9437 9549 9550
refl 9483
law 9552
subst 9531 9481 9437 9551 9553
subst 9487 9488 9443 9529 9554
spec 9402 9437 9403
subst 9441 9483 9443 9555 9556
subst 9441 9443 9262 9480 9557
* 8979 2069
* 7196 9098
= 9560 7931
= 9098 1
* 7196 5
* 6546 17
= 9564 1
+ 6866 148
+ 1211 146
= 9567 1
+ 5 148
+ 17 146
= 9570 25
refl 9569
law 9572
subst 9571 148 7027 7784 9573
+ 1 146
= 9567 9575
refl 9566
law 9577
subst 9576 6866 5 7844 9578
subst 9568 9569 9437 9574 9579
spec 7952 5 7953
subst 9565 9566 9437 9580 9581
= 9098 870
refl 2069
law 9584
subst 9583 283 7196 7421 9585
subst 9562 9563 9437 9582 9586
refl 9559
law 9588
subst 9561 2069 9437 9587 9589
* 1 9098
= 9250 9591
refl 9244
law 9593
subst 9592 168 8979 9423 9594
subst 9252 9559 9438 9590 9595
subst 9252 9438 9262 9558 9596
subst 9252 9262 9253 9436 9597
subst 9252 9253 4087 9259 9598
subst 9251 9244 4087 9599 9594
* 4559 1
= 9601 9124
= 1 9247
= 9247 1
* 512 283
* 9605 4087
* 519 561
* 9607 4559
* 1 4559
= 9608 9609
* 519 1
= 9611 9181
spec 66 512 1060
spec 9612 283 9613
refl 9606
law 9615
subst 9610 9605 4087 9614 9616
= 1 9608
* 9607 1
* 519 571
= 9619 9620
* 1598 1
* 690 59
= 9622 9623
all 9624
spec 86 512 1060
spec 9625 283 9626
spec 9621 4087 9627
subst 9618 9606 9245 9628 9616
subst 9604 9606 9067 9617 9629
refl 9245
law 9631
subst 9603 9245 9067 9630 9632
refl 9068
law 9634
subst 9602 9067 9245 9633 9635
subst 9249 4087 9244 9600 9636
* 9098 1
* 4449 9638
* 9250 9611
= 9639 9640
* 6027 59
* 690 1
* 568 9643
= 9642 9644
all 9645
* 5176 59
* 3666 70
= 9647 9648
all 9649
all 9650
spec 354 168 1060
spec 9651 512 9652
spec 9646 2069 9653
spec 9641 9107 9654
subst 9243 9246 9068 9637 9655
refl 9128
law 9657
subst 9242 9128 9068 9656 9658
refl 9122
law 9660
subst 9241 9068 9128 9659 9661
subst 9127 9130 9113 9239 9662
+ 9119 1
= 9120 9664
refl 9118
law 9666
subst 9665 9066 9069 1060 9667
subst 9121 9122 9113 9663 9668
+ 9100 1
* 4560 9670
+ 9119 9217
= 9671 9672
* 751 8
+ 9089 9223
= 9674 9675
all 9676
spec 74 4088 1060
spec 9677 9108 9678
spec 9673 1 9679
subst 9116 9118 9113 9669 9680
mp 9114 9115 9681
intro 9682
mp 9106 9110 9683
intro 9684
mp 9097 1060 9685
intro 9686
gen 9687
mp 9072 9088 9688
intro 9689
dne 9690
mp 9065 1060 9691
intro 9692
gen 9693
mp 8958 9056 9694
intro 9695
dne 9696
mp 8955 1060 9697
intro 9698
gen 9699
mp 378 1060 9700
intro 9701
dne 9702
intro 9703
intro 9704
intro 9705
intro 9706
gen 9707
gen 9708
gen 9709
gen 9710
mp 401 8945 9711
intro 9712
* 890 69
= 9714 1
* 112 83
* 112 69
* 127 9717
= 9718 1
* 112 7356
* 146 148
= 1 9721
spec 9321 70 9322
refl 350
law 9724
subst 9722 350 9720 9723 9725
= 9718 1483
= 9717 1
* 17 148
= 1 9729
= 9729 1
= 9729 70
refl 7356
law 9733
subst 9732 70 870 8507 9734
subst 9731 8888 8751 8909 9735
subst 9730 7356 8751 9736 9734
* 17 64
= 9291 1
* 1 69
= 9300 59
refl 9740
law 9742
subst 9741 69 7051 8656 9743
* 870 5
spec 8499 5 8500
* 70 5
= 9312 870
refl 9747
law 9749
subst 9748 70 870 8507 9750
= 1 9312
spec 3499 5 8512
subst 9752 9747 9738 9753 9750
subst 9739 9747 9745 9751 9754
subst 9739 9745 9740 9746 9755
subst 9739 9740 8751 9744 9756
= 9717 238
refl 83
law 9759
subst 9758 59 64 8480 9760
subst 9728 9738 8751 9757 9761
subst 9728 8751 7356 9737 9762
refl 9716
law 9764
subst 9727 83 7356 9763 9765
subst 9719 9720 350 9726 9766
spec 7758 59 7761
subst 9715 9716 350 9767 9768
gen 9769
gen 9770
gen 9771
gen 9772
mp 355 9713 9773
intro 9774
spec 337 1 1060
mp 229 9776 1060
* 17 8386
s 9778
= 2058 9779
imp 9780 89
all 9781
imp 9782 89
s 59
* 6 9784
= 9785 341
spec 9781 9784 1060
s 64
* 193 9788
* 1 1
* 1 9790
s 9791
= 9789 9792
subst 4739 5 193 1060 4741
s 6
* 6 5
s 9796
* 9795 9797
= 9798 1
+ 9790 9791
+ 9790 9800
+ 9790 9801
+ 1 9802
+ 1 9803
+ 1 9804
+ 51 9805
+ 51 9806
* 193 193
* 193 9808
s 9809
* 6 6
* 6 9811
s 9812
= 1 9813
= 9813 1
+ 9806 51
+ 339 340
+ 339 9817
+ 339 9818
+ 5 9819
+ 5 9820
+ 5 9821
+ 51 9822
+ 9823 51
= 9824 1
+ 9805 51
+ 51 9826
+ 9822 51
+ 51 9828
= 9829 216
= 9828 1
+ 51 9804
+ 1 9832
spec 7887 9804 7889
+ 9804 51
+ 1 9835
+ 9821 51
+ 5 9837
= 9838 8
= 9837 1
+ 51 9803
+ 1 9841
spec 7887 9803 7889
+ 9803 51
+ 1 9844
+ 9820 51
+ 5 9846
= 9847 8
= 9846 1
+ 51 9802
+ 1 9850
spec 7887 9802 7889
+ 9802 51
+ 1 9853
+ 9819 51
+ 5 9855
= 9856 8
= 9855 1
+ 51 9801
+ 9790 9859
+ 339 216
+ 339 1
+ 51 9862
= 9861 9863
+ 8386 8
+ 8386 1
+ 5 9866
= 9865 9867
all 9868
spec 34 9790 1060
spec 9869 51 9870
spec 9864 9801 9871
+ 9801 51
+ 9790 9873
+ 9818 51
+ 339 9875
= 9876 9862
= 9875 1
+ 51 9800
+ 9790 9879
spec 9864 9800 9871
+ 9800 51
+ 9790 9882
+ 9817 51
+ 339 9884
= 9885 9862
= 9884 1
+ 51 9791
+ 9790 9888
spec 9864 9791 9871
+ 9791 51
+ 9790 9891
+ 340 51
+ 339 9893
= 9894 9862
+ 340 1
+ 1 340
= 9896 9897
spec 15 9791 1060
spec 9898 51 9899
refl 9892
law 9901
subst 9895 9891 9888 9900 9902
+ 9817 1
+ 339 9896
= 9904 9905
+ 8386 5
+ 9907 1
= 9908 9865
all 9909
spec 23 9790 1060
spec 9910 9791 9911
spec 9906 51 9912
subst 9887 9892 9889 9903 9913
subst 9887 9889 9879 9890 9914
refl 9883
law 9916
subst 9886 9882 9879 9915 9917
+ 9818 1
+ 339 9904
= 9919 9920
spec 9910 9800 9911
spec 9921 51 9922
subst 9878 9883 9880 9918 9923
subst 9878 9880 9859 9881 9924
refl 9874
law 9926
subst 9877 9873 9859 9925 9927
+ 9819 1
+ 339 9919
= 9929 9930
spec 9910 9801 9911
spec 9931 51 9932
subst 9858 9874 9860 9928 9933
subst 9858 9860 9850 9872 9934
refl 9854
law 9936
subst 9857 9853 9850 9935 9937
+ 9820 1
+ 5 9929
= 9939 9940
spec 22 9802 6347
spec 9941 51 9942
subst 9849 9854 9851 9938 9943
subst 9849 9851 9841 9852 9944
refl 9845
law 9946
subst 9848 9844 9841 9945 9947
+ 9821 1
+ 5 9939
= 9949 9950
spec 22 9803 6347
spec 9951 51 9952
subst 9840 9845 9842 9948 9953
subst 9840 9842 9832 9843 9954
refl 9836
law 9956
subst 9839 9835 9832 9955 9957
+ 9822 1
+ 5 9949
= 9959 9960
spec 22 9804 6347
spec 9961 51 9962
subst 9831 9836 9833 9958 9963
subst 9831 9833 9806 9834 9964
refl 9827
law 9966
subst 9830 9826 9806 9965 9967
+ 9823 1
+ 51 9959
= 9969 9970
spec 8435 9805 8436
spec 9971 51 9972
subst 9825 9827 9807 9968 9973
s 9806
= 1 9824
+ 9806 0
s 9977
+ 9823 0
s 9979
= 9980 193
add0 9806
law 9982
refl 9978
law 9984
subst 9981 9977 9806 9983 9985
addS 9806 0
law 9987
subst 9825 9978 9975 9986 9988
refl 9816
law 9990
subst 9976 9816 9975 9989 9991
= 9813 193
= 9812 1
+ 1 9790
+ 1 9995
+ 51 9996
* 216 9997
+ 5 339
+ 5 9999
+ 51 10000
* 1232 10001
= 10002 1
+ 1 9801
+ 9997 10004
+ 5 9818
+ 10001 10006
= 10007 1
+ 9996 10004
+ 51 10009
+ 10000 10006
+ 51 10011
= 10012 216
= 10011 1
+ 9995 10004
+ 1 10015
+ 9999 10006
+ 5 10017
= 10018 8
= 10017 1
+ 9790 10004
+ 1 10021
+ 339 10006
+ 5 10023
= 10024 8
+ 339 8
+ 5 9862
= 10026 10027
spec 9869 1 9870
spec 10028 9801 10029
refl 10022
law 10031
subst 10025 10021 9803 10030 10032
+ 9999 1
= 10034 10027
spec 22 9790 6347
spec 10035 10004 10036
subst 10020 10022 9804 10033 10037
refl 10016
law 10039
subst 10019 10015 9804 10038 10040
+ 10000 1
+ 5 10034
= 10042 10043
spec 22 9995 6347
spec 10044 10004 10045
subst 10014 10016 9805 10041 10046
refl 10010
law 10048
subst 10013 10009 9805 10047 10049
+ 10001 1
+ 51 10042
= 10051 10052
spec 8435 9996 8436
spec 10053 10004 10054
subst 10008 10010 9806 10050 10055
* 51 9997
* 1 9997
+ 10057 10058
* 51 10001
* 5 10001
+ 10060 10061
= 10062 1
+ 9997 10058
+ 10001 10061
= 10065 10051
= 10061 1
* 1 9996
+ 52 10068
* 5 10000
+ 6398 10070
= 10071 1
+ 1 10068
+ 5 10070
= 10074 8
= 10070 1
* 1 9995
+ 9790 10077
* 5 9999
+ 339 10079
= 10080 9862
* 5 8
+ 339 59
= 10082 10083
spec 73 1 6452
spec 10084 9790 10085
refl 10078
law 10087
subst 10081 10077 9800 10086 10088
spec 10084 9995 10085
subst 10076 10078 9801 10089 10090
refl 10073
law 10092
subst 10075 10068 9801 10091 10093
+ 1 10070
= 10071 10095
refl 10069
law 10097
subst 10096 52 1 6460 10098
subst 10072 10073 10004 10094 10099
spec 6467 9996 6468
subst 10067 10069 10004 10100 10101
refl 10064
law 10103
subst 10066 10058 10004 10102 10104
+ 1 10061
= 10062 10106
= 10060 1
* 51 9996
+ 8555 10109
* 51 10000
+ 8555 10111
= 10112 1
+ 51 10109
+ 51 10111
= 10115 216
= 10111 1
* 51 9995
+ 55 10118
* 51 9999
+ 6866 10120
= 10121 1
+ 1 10118
+ 5 10120
= 10124 8
= 10120 1
* 51 9790
+ 55 10127
* 51 339
+ 6866 10129
= 10130 1
+ 1 10127
+ 5 10129
= 10133 8
spec 56 9790 1060
refl 10132
law 10136
subst 10134 10127 9790 10135 10137
+ 1 10129
= 10130 10139
refl 10128
law 10141
subst 10140 55 1 6959 10142
subst 10131 10132 9995 10138 10143
spec 7855 1 7856
spec 7854 9790 10145
subst 10126 10128 9995 10144 10146
refl 10123
law 10148
subst 10125 10118 9995 10147 10149
+ 1 10120
= 10121 10151
refl 10119
law 10153
subst 10152 55 1 6959 10154
subst 10122 10123 9996 10150 10155
spec 7854 9995 10145
subst 10117 10119 9996 10156 10157
refl 10114
law 10159
subst 10116 10109 9996 10158 10160
+ 1 10111
= 10112 10162
refl 10110
law 10164
subst 10163 8555 51 8570 10165
subst 10113 10114 9997 10161 10166
spec 8577 9996 8578
subst 10108 10110 9997 10167 10168
refl 10059
law 10170
subst 10107 10057 9997 10169 10171
subst 10063 10064 10005 10105 10172
spec 1236 1 1237
spec 1235 9997 10174
subst 10003 10059 10005 10173 10175
subst 10003 10005 9806 10056 10176
* 216 9808
* 1232 9811
= 10179 1233
= 9811 1
* 216 216
* 1232 1232
= 10183 1
+ 216 9995
spec 8434 9995 9023
* 1 216
+ 8575 10187
* 51 1232
* 5 1232
+ 10189 10190
= 10191 1
+ 216 10187
+ 1232 10190
= 10194 8433
= 10190 1
+ 52 9790
+ 6398 339
+ 1 339
= 10198 10199
refl 10197
law 10201
subst 10200 52 1 6460 10202
spec 6467 1 6468
subst 10196 10197 9995 10203 10204
refl 10193
law 10206
subst 10195 10187 9995 10205 10207
+ 1 10190
= 10191 10209
= 10189 1
+ 8555 6866
= 10212 1
+ 51 55
+ 51 6866
= 10215 216
refl 10214
law 10217
subst 10216 55 1 6959 10218
+ 1 6866
= 10212 10220
refl 8576
law 10222
subst 10221 8555 51 8570 10223
subst 10213 10214 216 10219 10224
spec 8577 1 8578
subst 10211 8576 216 10225 10226
refl 10188
law 10228
subst 10210 8575 216 10227 10229
subst 10192 10193 10185 10208 10230
spec 1235 216 10174
subst 10184 10188 10185 10231 10232
subst 10184 10185 9997 10186 10233
* 216 193
* 1232 6
= 10236 1233
refl 10235
law 10238
subst 10237 193 216 9045 10239
* 1 6
= 9811 10241
refl 9808
law 10243
subst 10242 193 216 9045 10244
subst 10181 10235 10182 10240 10245
subst 10181 10182 9997 10234 10246
refl 10178
law 10248
subst 10180 9808 9997 10247 10249
* 1 9811
= 9812 10251
refl 9809
law 10253
subst 10252 193 216 9045 10254
subst 9994 10178 9998 10250 10255
subst 9994 9998 9806 10177 10256
refl 9810
law 10258
subst 9993 9809 9806 10257 10259
subst 9815 9975 9816 9992 10260
subst 9815 9816 9807 9974 10261
subst 9814 9810 9807 10262 10259
+ 51 216
+ 51 9995
* 10264 10265
+ 51 1232
+ 51 9999
* 10267 10268
= 10269 1
+ 1 10004
+ 51 10271
+ 10265 10272
+ 5 10006
+ 51 10274
+ 10268 10275
= 10276 1
+ 9995 10272
+ 51 10278
+ 9999 10275
+ 51 10280
= 10281 216
= 10280 1
+ 9790 10272
+ 1 10284
+ 339 10275
+ 5 10286
= 10287 8
= 10286 1
+ 9790 10271
+ 51 10290
+ 339 10274
+ 51 10292
= 10293 216
= 10292 1
spec 10028 10004 10029
subst 10295 10022 9804 10033 10296
refl 10291
law 10298
subst 10294 10290 9804 10297 10299
spec 9864 10271 9871
subst 10289 10291 9832 10300 10301
refl 10285
law 10303
subst 10288 10284 9832 10302 10304
spec 10035 10272 10036
subst 10283 10285 9833 10305 10306
subst 10283 9833 9806 9834 10307
refl 10279
law 10309
subst 10282 10278 9806 10308 10310
+ 10268 1
+ 51 10034
= 10312 10313
spec 8435 9995 8436
spec 10314 10272 10315
subst 10277 10279 9807 10311 10316
* 51 10265
* 216 10265
+ 10318 10319
* 51 10268
* 1232 10268
+ 10321 10322
= 10323 1
+ 10265 10319
+ 10268 10322
= 10326 10312
= 10322 1
+ 1 9800
+ 10265 10329
+ 5 9817
+ 10268 10331
= 10332 1
+ 9995 10329
+ 51 10334
+ 9999 10331
+ 51 10336
= 10337 216
= 10336 1
+ 9790 10329
+ 1 10340
+ 339 10331
+ 5 10342
= 10343 8
spec 10028 9800 10029
refl 10341
law 10346
subst 10344 10340 10004 10345 10347
spec 10035 10329 10036
subst 10339 10341 10271 10348 10349
refl 10335
law 10351
subst 10338 10334 10271 10350 10352
spec 10314 10329 10315
subst 10333 10335 10272 10353 10354
* 1 10265
+ 10318 10356
* 5 10268
+ 10321 10358
= 10359 1
+ 10265 10356
+ 10268 10358
= 10362 10312
= 10358 1
+ 52 10077
+ 6398 10079
= 10366 1
+ 1 10077
+ 5 10079
= 10369 8
refl 10368
law 10371
subst 10370 10077 9800 10086 10372
+ 1 10079
= 10366 10374
refl 10365
law 10376
subst 10375 52 1 6460 10377
subst 10367 10368 10329 10373 10378
spec 6467 9995 6468
subst 10364 10365 10329 10379 10380
refl 10361
law 10382
subst 10363 10356 10329 10381 10383
+ 1 10358
= 10359 10385
= 10321 1
+ 8555 10118
+ 8555 10120
= 10389 1
+ 51 10118
+ 51 10120
= 10392 216
refl 10391
law 10394
subst 10393 10118 9995 10147 10395
= 10389 10151
refl 10388
law 10398
subst 10397 8555 51 8570 10399
subst 10390 10391 10265 10396 10400
spec 8577 9995 8578
subst 10387 10388 10265 10401 10402
refl 10357
law 10404
subst 10386 10318 10265 10403 10405
subst 10360 10361 10330 10384 10406
spec 1235 10265 10174
subst 10328 10357 10330 10407 10408
subst 10328 10330 10272 10355 10409
refl 10325
law 10411
subst 10327 10319 10272 10410 10412
+ 1 10322
= 10323 10414
refl 10320
law 10416
subst 10415 10318 10265 10403 10417
subst 10324 10325 10273 10413 10418
* 10267 1
+ 55 1233
= 10420 10421
spec 1236 216 1237
spec 10422 10265 10423
subst 10270 10320 10273 10419 10424
subst 10270 10273 9807 10317 10425
* 193 1
s 10427
* 10264 10428
* 10267 9797
= 10430 10420
= 9797 1
+ 9995 51
+ 9999 51
= 10434 1
+ 51 9790
+ 1 10436
spec 7887 9790 7889
+ 9790 51
+ 1 10439
+ 339 51
+ 5 10441
= 10442 8
= 9862 10199
spec 15 9790 1060
spec 10444 51 10445
refl 10440
law 10447
subst 10443 10439 10436 10446 10448
spec 10035 51 10036
subst 10435 10440 10437 10449 10450
subst 10435 10437 10265 10438 10451
s 9995
= 1 10434
+ 9995 0
s 10455
+ 9999 0
s 10457
= 10458 193
add0 9995
law 10460
refl 10456
law 10462
subst 10459 10455 9995 10461 10463
addS 9995 0
law 10465
subst 10435 10456 10453 10464 10466
refl 10433
law 10468
subst 10454 10433 10453 10467 10469
= 9797 193
= 9796 1
* 216 1
* 1232 5
= 10474 1
+ 55 9790
+ 6866 339
= 10477 10199
refl 10476
law 10479
subst 10478 55 1 6959 10480
spec 1235 1 10174
subst 10475 10476 9995 10481 10482
= 9796 64
refl 10427
law 10485
subst 10484 193 216 9045 10486
subst 10472 10473 9995 10483 10487
refl 10428
law 10489
subst 10471 10427 9995 10488 10490
subst 10432 10453 10433 10470 10491
subst 10432 10433 10265 10452 10492
refl 10429
law 10494
subst 10431 10428 10265 10493 10495
* 1 9797
= 9798 10497
s 193
= 9795 1
+ 216 51
+ 1232 51
= 10502 1
+ 51 9027
+ 51 8995
= 10505 216
refl 10504
law 10507
subst 10506 9027 216 9029 10508
spec 8434 51 9023
subst 10503 10504 10264 10509 10510
s 216
= 1 10502
+ 216 0
s 10514
+ 1232 0
s 10516
= 10517 193
add0 216
law 10519
refl 10515
law 10521
subst 10518 10514 216 10520 10522
addS 216 0
law 10524
subst 10503 10515 10512 10523 10525
refl 10501
law 10527
subst 10513 10501 10512 10526 10528
= 9795 193
refl 10499
law 10531
subst 10530 193 216 9045 10532
subst 10500 10512 10501 10529 10533
subst 10500 10501 10264 10511 10534
* 10499 10428
refl 10536
law 10537
subst 10498 10499 10264 10535 10538
subst 9799 10429 10266 10496 10539
subst 9799 10266 9807 10426 10540
subst 9799 9807 9810 10263 10541
subst 9793 193 5 9794 10542
mp 9786 9787 10543
intro 10544
mp 9783 1060 10545
intro 10546
gen 10547
mp 196 9777 10548
intro 10549
dne 10550
intro 10551
gen 10552
mp 347 9775 10553
intro 10554
spec 198 1 1060
spec 1413 1 1414
mp 229 10557 1060
subst 1746 1 0 1060 1755
mp 1411 10558 10559
intro 10560
mp 192 10556 10561
intro 10562
gen 10563
mp 338 10555 10564
intro 10565
imp 316 89
all 10567
= 4985 17
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 616 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
* 193 5
spec 300 10579 1060
spec 10578 17 10580
imp 624 89
all 10582
imp 10583 89
spec 10582 1 1060
imp 4992 624
* 381 1
+ 10587 5
= 10588 512
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 3871 10593
imp 10594 89
imp 10595 4271
all 10596
= 309 519
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 307 10602
imp 10603 89
= 519 318
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 307 10609
imp 10610 89
imp 10604 10611
all 10612
all 10613
spec 329 112 1060
spec 10614 17 10615
spec 10597 5 10616
spec 10586 1 10617
mp 316 10618 1060
mp 325 10585 10619
intro 10620
mp 10584 1060 10621
intro 10622
gen 10623
mp 10568 10581 10624
intro 10625
dne 10626
gen 10627
gen 10628
gen 10629
mp 336 10566 10630
intro 10631
mp 315 1060 5127
intro 10633
dne 10634
mp 307 1060 10635
mp 313 1060 1060
intro 10637
intro 10638
mp 315 1060 10639
intro 10640
dne 10641
spec 464 1 1060
= 1 5140
subst 10644 309 127 1060 5148
subst 1555 309 318 5149 10645
mp 319 10643 10646
intro 10647
mp 466 1060 10648
intro 10649
gen 10650
mp 312 10642 10651
intro 10652
dne 10653
mp 322 10636 10654
intro 10655
intro 10656
gen 10657
gen 10658
gen 10659
gen 10660
mp 330 10632 10661
intro 10662
= 289 168
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 287 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 299 10673
all 10674
= 7 168
imp 10676 89
all 10677
imp 10678 89
+ 2058 5
= 10680 0
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 10679 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
ind 299
+ 58 0
= 10692 0
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
imp 220 10697
imp 10698 89
spec 10688 0 1060
mp 220 1060 8960
* 193 0
+ 10702 0
= 10703 0
spec 10694 0 1060
* 6 0
+ 10706 0
= 10707 1
mul0 193
law 10709
add0 10702
law 10711
subst 10708 10702 0 10710 10712
mp 10704 10705 10713
intro 10714
mp 10696 10701 10715
intro 10716
mp 10699 10700 10717
intro 10718
mp 10690 10691 10719
+ 571 5
= 10721 283
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 8054 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
mp 293 1060 1060
intro 10732
intro 10733
mp 295 1060 10734
intro 10735
dne 10736
+ 5180 5
= 10738 561
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
imp 8145 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
= 6 283
imp 10749 89
s 168
+ 10751 1
= 10752 561
imp 10753 89
all 10754
imp 10755 89
+ 571 168
= 10757 283
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 10756 10762
imp 10763 89
spec 10746 6 1060
imp 8994 89
+ 2339 1
= 10767 5
imp 10768 89
all 10769
imp 10770 89
imp 10766 10771
imp 2199 10772
spec 210 6 1060
spec 10773 283 10774
mp 4239 10775 1060
mp 10750 10776 1060
mp 10756 1060 10777
+ 288 6
= 10779 168
spec 10759 1 1060
+ 568 168
= 10782 1
s 289
s 5170
= 10785 193
refl 10784
law 10787
subst 10786 289 17 1060 10788
addS 288 5
law 10790
subst 10783 10784 168 10789 10791
mp 10780 10781 10792
intro 10793
mp 10761 10778 10794
intro 10795
mp 10764 10765 10796
intro 10797
mp 10748 1060 10798
intro 10799
+ 571 0
= 10801 283
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 1978 10806
imp 10807 89
spec 10746 0 1060
spec 220 112 1060
mp 1978 1060 10810
* 283 193
+ 10812 0
= 10813 168
spec 10803 193 1060
+ 5599 0
= 10816 1
+ 288 283
= 5443 1
+ 64 1
+ 64 168
= 10820 10821
= 1 561
= 1 168
refl 6
law 10825
subst 10824 6 283 1060 10826
refl 283
law 10828
subst 10823 283 6 10827 10829
+ 58 6
refl 10831
law 10832
subst 10822 6 283 10830 10833
subst 10819 10779 168 10792 10834
mulS 283 1
law 10836
add0 10812
law 10838
subst 10817 10812 10818 10837 10839
subst 10817 10818 168 10835 10840
mp 10814 10815 10841
intro 10842
mp 10805 10811 10843
intro 10844
mp 10808 10809 10845
intro 10846
mp 10748 1060 10847
intro 10848
mp 10750 10800 10849
intro 10850
dne 10851
mp 10748 1060 10852
intro 10853
gen 10854
mp 292 10737 10855
intro 10856
dne 10857
intro 10858
mp 295 1060 5332
intro 10860
dne 10861
mp 287 10859 10862
mp 10731 1060 10863
intro 10864
gen 10865
mp 298 1060 10866
intro 10867
dne 10868
intro 10869
gen 10870
mp 10675 10720 10871
gen 10872
mp 301 10663 10873
intro 10874
= 8 283
imp 10876 89
all 10877
imp 10878 89
imp 10879 268
imp 229 10880
all 10881
imp 10882 272
imp 10883 89
imp 10884 89
imp 229 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 280 10890
all 10891
= 8 0
imp 10893 89
all 10894
imp 10895 89
imp 10896 268
imp 229 10897
all 10898
imp 10899 200
imp 10900 89
imp 10901 89
imp 229 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
ind 280
= 59 168
imp 10909 89
all 10910
imp 10911 89
imp 10896 10912
imp 229 10913
all 10914
imp 102 89
imp 10915 10916
imp 10917 89
imp 10918 89
imp 220 10919
imp 10920 89
spec 10905 193 1060
= 216 0
imp 10923 89
all 10924
imp 10925 89
spec 181 0 1060
spec 1424 1 1425
spec 1423 0 10928
mp 229 10929 1060
mp 10896 10930 1060
mp 10926 10927 10931
intro 10932
dne 10933
intro 10934
intro 10935
gen 10936
mp 10915 1060 10937
mp 102 10938 4967
intro 10939
mp 10918 10701 10940
intro 10941
mp 10921 10922 10942
intro 10943
mp 10907 10908 10944
= 8 561
imp 10946 89
all 10947
imp 10948 89
imp 10949 268
imp 229 10950
all 10951
imp 635 89
imp 10952 10953
imp 10954 89
imp 10955 89
imp 229 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
* 5 168
= 216 10962
imp 10963 89
all 10964
imp 10965 89
* 17 283
= 59 10967
imp 10968 89
all 10969
imp 10970 89
imp 10879 10971
imp 229 10972
all 10973
= 113 10962
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 10974 10979
imp 10980 89
imp 10981 89
imp 10966 10982
imp 10983 89
spec 10959 10241 1060
spec 236 1 1060
spec 235 6 10986
mp 229 10987 1060
spec 220 5 1060
mp 1419 10988 10989
mp 10966 1060 10990
imp 10824 89
= 70 112
imp 10993 89
all 10994
imp 10995 89
= 70 148
imp 10997 89
all 10998
imp 10999 89
imp 10996 11000
spec 249 1 1060
spec 248 5 11002
spec 11001 168 11003
imp 363 416
imp 229 11005
spec 11006 1 1060
mp 229 11007 1060
spec 251 17 8264
spec 209 168 5706
mp 10879 11010 1060
mp 10992 11011 1060
mp 287 11009 11012
mp 264 11008 11013
mp 268 11004 11014
mp 10971 1060 11015
intro 11016
= 64 10962
spec 10969 5 1060
= 870 10967
subst 1746 1 168 1060 1755
* 1 283
= 288 11022
spec 66 168 1060
spec 11023 5 11024
subst 11020 168 1 11021 11025
mp 11018 11019 11026
intro 11027
mp 10971 1060 11028
intro 11029
mp 10992 11017 11030
intro 11031
dne 11032
intro 11033
intro 11034
gen 11035
mp 10974 1060 11036
= 8 10962
imp 11038 89
all 11039
imp 11040 89
spec 4014 1 4015
spec 5864 10241 11042
mp 121 11043 1060
spec 259 1 1060
spec 258 6 11045
mp 1419 11046 10989
mp 11041 11044 11047
mp 10978 11037 11048
intro 11049
mp 10981 10991 11050
intro 11051
mp 10984 10985 11052
intro 11053
intro 11054
mp 121 1060 1060
intro 11056
intro 11057
mp 273 1060 11058
intro 11059
dne 11060
mp 121 11055 11061
intro 11062
mp 271 1060 1060
intro 11064
intro 11065
mp 273 1060 11066
intro 11067
dne 11068
mp 271 11063 11069
intro 11070
mp 274 1060 1060
intro 11072
intro 11073
mp 276 1060 11074
intro 11075
dne 11076
mp 274 11071 11077
intro 11078
mp 276 1060 4200
intro 11080
dne 11081
mp 229 11079 11082
intro 11083
mp 277 11084 1060
mp 10961 1060 11085
intro 11086
gen 11087
mp 279 1060 11088
intro 11089
dne 11090
intro 11091
gen 11092
mp 10892 10945 11093
gen 11094
mp 282 10875 11095
intro 11096
+ 6401 1
= 11098 69
imp 11099 89
all 11100
imp 11101 89
= 25 6401
imp 11103 89
all 11104
imp 11105 89
= 113 7241
imp 11107 89
all 11108
imp 11109 89
+ 7241 1
= 11111 5
imp 11112 89
all 11113
imp 11114 89
imp 11115 121
imp 11110 11116
spec 5865 6398 5866
spec 11117 59 11118
= 5 6398
spec 5713 6398 5714
= 1 6401
refl 6398
law 11123
subst 11122 6398 5 6424 11124
mp 11120 11121 11125
mp 11106 11119 11126
= 11111 148
imp 11128 89
all 11129
imp 11130 89
imp 229 11131
imp 8076 11132
= 147 900
imp 11134 89
all 11135
imp 11136 89
imp 108 11137
imp 5914 11138
all 11139
+ 1511 1
= 11141 148
imp 11142 89
all 11143
imp 11144 89
imp 108 11145
imp 2025 11146
all 11147
all 11148
spec 157 5 1060
spec 11149 5 11150
spec 11140 51 11151
spec 11133 1 11152
mp 4231 11153 4233
mp 229 11154 1060
mp 11102 11127 11155
intro 11156
gen 11157
gen 11158
mp 260 11097 11159
intro 11160
+ 8997 1
= 11162 8995
imp 11163 89
all 11164
imp 11165 89
= 7119 18
imp 11167 89
all 11168
imp 11169 89
imp 11170 5862
all 11171
spec 166 5 1060
spec 11172 1 11173
spec 164 51 11174
= 169 8995
imp 11176 89
all 11177
imp 11178 89
= 11162 168
imp 11180 89
all 11181
imp 11182 89
+ 7403 1
= 11184 283
imp 11185 89
all 11186
imp 11187 89
= 11184 5
imp 11189 89
all 11190
imp 11191 89
imp 2199 11192
imp 11188 11193
+ 6571 1
= 11195 17
imp 11196 89
all 11197
imp 11198 89
= 11195 5
imp 11200 89
all 11201
imp 11202 89
imp 108 11203
imp 11199 11204
all 11205
spec 125 8995 1060
spec 11206 6 11207
spec 11194 9027 11208
= 8995 6
imp 8999 11192
spec 110 8995 1060
spec 11211 6 11212
subst 10824 6 1232 9016 10826
subst 8999 1232 6 11214 8996
mp 11210 11213 11215
mp 11183 11209 11216
= 7 8995
imp 11218 89
all 11219
imp 11220 89
imp 186 2199
imp 2042 11222
spec 4301 193 4302
spec 11223 9027 11224
mp 173 11225 1060
= 193 9027
imp 9026 186
spec 110 193 1060
spec 11228 9027 11229
subst 9030 9027 216 9029 9043
subst 9026 216 9027 11231 9045
mp 11227 11230 11232
mp 11221 11226 11233
mp 11179 11217 11234
mp 11166 11175 11235
intro 11236
gen 11237
gen 11238
mp 253 11161 11239
intro 11240
= 1483 348
imp 11242 89
all 11243
imp 11244 89
* 112 64
= 11246 69
spec 11243 64 1060
* 127 7051
= 11249 1
* 238 5
* 900 17
= 11252 870
refl 11251
law 11254
subst 11253 238 17 1060 11255
= 1 11252
spec 7759 1 7760
spec 7286 5 11258
subst 11257 11251 11246 11259 11255
subst 11250 11251 69 11256 11260
mp 11247 11248 11261
intro 11262
mp 11245 1060 11263
intro 11264
gen 11265
mp 241 1060 11266
intro 11267
dne 11268
intro 11269
gen 11270
gen 11271
gen 11272
mp 250 11241 11273
intro 11274
+ 8555 1
= 11276 69
imp 11277 89
all 11278
imp 11279 89
= 216 8555
imp 11281 89
all 11282
imp 11283 89
= 11276 5
imp 11285 89
all 11286
imp 11287 89
imp 11288 229
imp 11284 11289
spec 1424 8555 1425
spec 11290 59 11291
= 51 8555
imp 2454 229
spec 110 51 1060
spec 11294 8555 11295
= 1 8555
refl 8555
law 11298
subst 11297 8555 51 8570 11299
mp 11293 11296 11300
mp 11284 11292 11301
= 11276 148
imp 11303 89
all 11304
imp 11305 89
imp 229 11306
imp 493 11307
= 5925 900
imp 11309 89
all 11310
imp 11311 89
imp 108 11312
imp 359 11313
all 11314
spec 5940 5 5941
spec 11315 51 11316
spec 11308 1 11317
mp 225 11318 1060
mp 229 11319 1060
mp 11280 11302 11320
intro 11321
intro 11322
gen 11323
gen 11324
mp 237 11275 11325
intro 11326
gen 1432
mp 221 11327 11328
intro 11329
spec 4301 1 4302
spec 8031 5 11331
spec 4708 1 4709
mp 108 11333 1060
mp 187 11334 1060
mp 186 11332 11335
mp 204 11336 1060
mp 4287 4288 11337
intro 11338
dne 11339
intro 11340
intro 11341
gen 11342
gen 11343
mp 215 11330 11344
intro 11345
mp 192 10556 1060
= 562 112
imp 11348 89
all 11349
imp 11350 89
spec 11349 1 1060
+ 561 5
= 11353 1
= 1 133
refl 135
law 11356
subst 11355 135 17 1060 11357
subst 985 17 135 11358 1443
= 11353 128
+ 51 4021
+ 112 193
+ 127 6
= 1 11363
= 11363 1
+ 112 216
+ 127 1232
= 11367 1
+ 51 113
+ 51 3808
= 11370 216
spec 6796 1 6797
refl 11369
law 11373
subst 11371 113 4021 11372 11374
+ 127 216
+ 51 128
= 11376 11377
spec 6808 51 6809
spec 11378 1 11379
subst 11368 11369 11361 11375 11380
= 11363 128
refl 11362
law 11383
subst 11382 193 216 9045 11384
subst 11365 11366 11361 11381 11385
subst 11364 11362 11361 11386 11384
+ 7196 1
+ 6546 5
= 11389 1
+ 6546 1
= 11391 11377
spec 8435 112 8436
spec 11392 1 11393
subst 11390 11369 11361 11375 11394
= 11353 13
refl 665
law 11397
subst 11396 283 7196 7421 11398
subst 11354 11388 11361 11395 11399
subst 11354 11361 11362 11387 11400
subst 11360 193 5 9794 11401
subst 11354 135 17 11359 11402
mp 8026 11352 11403
intro 11404
mp 11351 1060 11405
intro 11406
gen 11407
mp 196 11347 11408
intro 11409
dne 11410
mp 8029 1060 11411
intro 11412
= 112 113
= 1 7407
refl 9002
law 11416
subst 11415 9002 17 9413 11417
subst 11414 0 1 10559 11418
subst 1855 25 5 1060 11419
mp 37 1060 11420
intro 11421
dne 11422
mp 8029 1060 11423
intro 11424
mp 192 11413 11425
intro 11426
dne 11427
mp 8029 1060 11428
intro 11429
gen 11430
mp 107 1060 11431
intro 11432
dne 11433
intro 11434
intro 11435
gen 11436
gen 11437
mp 211 11346 11438
intro 11439
imp 186 89
= 8 168
imp 11442 89
all 11443
imp 11444 89
imp 11441 11445
all 11446
imp 206 11447
all 11448
imp 97 89
imp 11450 10896
all 11451
ind 206
mp 97 1060 1431
intro 11454
dne 11455
intro 11456
gen 11457
mp 11452 11453 11458
= 25 283
imp 11460 89
all 11461
imp 11462 89
spec 175 1 1060
spec 174 17 11464
imp 10953 363
spec 11466 1 1060
imp 635 2004
spec 175 17 1060
spec 11468 1 11469
mp 121 11470 1060
subst 1982 193 5 9794 11471
mp 8029 1060 11472
intro 11473
mp 272 11467 11474
mp 264 11465 11475
subst 10949 193 5 9794 11476
mp 11463 1060 11477
intro 11478
gen 11479
mp 196 11347 11480
intro 11481
dne 11482
mp 11445 1060 11483
intro 11484
spec 97 6 1060
subst 10879 0 1 10559 11486
mp 11445 1060 11487
intro 11488
mp 192 11485 11489
intro 11490
dne 11491
intro 11492
gen 11493
intro 11494
gen 11495
mp 11449 11459 11496
mp 207 11440 11497
intro 11498
= 193 0
imp 11500 89
= 6 193
imp 11502 89
all 11503
imp 11504 89
imp 11501 11505
imp 198 11506
all 11507
= 0 0
imp 11509 89
= 0 193
imp 11511 89
all 11512
imp 11513 89
imp 11510 11514
ind 198
mp 11509 1060 1689
intro 11517
dne 11518
intro 11519
mp 11515 11516 11520
= 193 193
spec 11503 1 1060
refl 193
law 11524
mp 11522 11523 11525
intro 11526
intro 11527
intro 11528
gen 11529
mp 11508 11521 11530
mp 199 11499 11531
intro 11532
mp 186 11332 1060
spec 110 1 1060
spec 109 5 11535
subst 4739 5 1 1060 4741
mp 1746 11536 11537
mp 204 11534 11538
mp 4287 4288 11539
intro 11540
intro 11541
gen 11542
gen 11543
mp 190 11533 11544
intro 11545
nz 1
law 11547
+ 5 193
= 11549 9000
+ 1 6
= 11551 1267
= 6 0
imp 11552 11553
+ 1 168
= 11555 13
= 168 5
imp 11556 11557
all 11558
spec 46 193 1060
spec 11559 0 11560
spec 11554 5 11561
+ 17 6
= 11563 1
= 1 9002
refl 9000
law 11566
subst 11565 9000 5 9006 11567
subst 8978 5 9000 11568 1060
+ 17 1232
= 11570 1
+ 17 216
= 11572 8988
spec 6649 51 6650
spec 11573 1 11574
subst 11571 7886 8975 8986 11575
= 11563 25
refl 11549
law 11578
subst 11577 193 216 9045 11579
subst 11564 7885 8975 11576 11580
subst 11564 8975 7 9021 11581
subst 11564 7 9000 11569 11582
mp 11550 11562 11583
mp 11500 11548 11584
mp 89 1060 11585
intro 11586
gen 11587
mp 179 1060 11588
intro 11589
dne 11590
intro 11591
gen 11592
mp 182 11546 11593
intro 11594
spec 2040 1 1060
+ 283 5
= 11597 193
= 1 135
refl 25
law 11600
subst 11599 25 5 1060 11601
subst 4739 5 25 11602 4741
= 11597 1
+ 51 42
s 25
s 135
= 1 11607
= 11607 1
+ 42 51
+ 5 112
+ 11611 51
= 11612 1
+ 1 8979
spec 7887 17 7889
+ 1 8997
+ 5 7403
= 11617 8
refl 11616
law 11619
subst 11618 8997 8979 9408 11620
+ 11611 1
= 11622 6647
spec 22 17 6347
spec 11623 51 11624
subst 11613 11616 11614 11621 11625
subst 11613 11614 11605 11615 11626
s 42
= 1 11612
+ 42 0
s 11630
+ 11611 0
s 11632
= 11633 193
add0 42
law 11635
refl 11631
law 11637
subst 11634 11630 42 11636 11638
addS 42 0
law 11640
subst 11613 11631 11628 11639 11641
refl 11610
law 11643
subst 11629 11610 11628 11642 11644
= 11607 193
spec 4022 1 4023
refl 11606
law 11648
subst 11646 25 42 11647 11649
subst 11609 11628 11610 11645 11650
subst 11609 11610 11605 11627 11651
subst 11608 11606 11605 11652 11649
+ 7196 5
= 11654 1
+ 51 135
= 11656 216
refl 8988
law 11658
subst 11657 25 42 11647 11659
= 11388 11369
spec 8435 17 8436
spec 11661 1 11662
subst 11655 8988 11605 11660 11663
= 11597 13
refl 169
law 11666
subst 11665 168 8979 9423 11667
subst 11604 8987 11605 11664 11668
subst 11604 11605 11606 11653 11669
subst 11598 25 5 11603 11670
mp 170 11596 11671
intro 11672
mp 2042 1060 11673
intro 11674
gen 11675
mp 107 1060 11676
intro 11677
dne 11678
intro 11679
gen 11680
gen 11681
mp 176 11595 11682
intro 11683
spec 130 1 1060
+ 113 5
= 11686 18
= 7119 113
= 3808 112
imp 11688 11689
= 3636 8
= 3635 5
imp 11691 11692
all 11693
spec 40 113 1060
spec 11694 17 11695
spec 11690 5 11696
+ 3808 17
= 11698 1
+ 1 11611
+ 133 5
= 1 11701
= 11701 1
+ 17 127
+ 11704 5
= 11705 1
+ 5 4021
spec 32 112 6665
+ 17 3808
= 11709 25
refl 6647
law 11711
subst 11710 113 4021 11372 11712
+ 11704 1
+ 17 128
= 11714 11715
spec 6305 112 6306
spec 11716 1 11717
subst 11706 6647 11707 11713 11718
subst 11706 11707 11700 11708 11719
= 11701 13
spec 6796 5 6797
refl 159
law 11723
subst 11721 135 11611 11722 11724
subst 11703 11622 11700 11720 11725
subst 11702 159 11700 11726 11724
+ 4021 5
+ 5 127
+ 11729 17
= 11730 1
+ 1 135
+ 5 133
= 11733 8
refl 11732
law 11735
subst 11734 135 11611 11722 11736
+ 11729 1
= 11738 6817
spec 22 112 6347
spec 11739 5 11740
subst 11731 11732 11700 11737 11741
= 11698 42
refl 11686
law 11744
subst 11743 113 4021 11372 11745
subst 11699 11728 11700 11742 11746
subst 11699 11700 159 11727 11747
subst 11699 159 18 1060 11748
mp 11687 11697 11749
mp 114 11685 11750
intro 11751
mp 132 1060 11752
intro 11753
gen 11754
mp 162 1060 11755
intro 11756
dne 11757
intro 11758
gen 11759
gen 11760
gen 11761
mp 167 11684 11762
intro 11763
= 1834 146
imp 11765 89
all 11766
imp 11767 89
* 512 127
+ 11769 1
= 11770 1833
imp 11771 89
all 11772
imp 11773 89
+ 7027 1483
+ 1833 11775
= 11776 146
spec 11772 11775 1060
+ 7052 64
+ 11769 11779
= 11780 1241
= 1 6190
refl 475
law 11783
subst 11782 475 127 1060 11784
subst 2165 127 475 11785 2167
* 6190 5
+ 7052 11787
+ 11769 11788
* 6190 1
= 11789 11790
= 1 3808
refl 113
law 11793
subst 11792 113 17 1060 11794
subst 985 17 113 11795 1443
= 11789 1
+ 7027 7167
+ 2228 11798
+ 64 11799
* 475 113
* 6190 3808
= 1 11802
= 11802 1
+ 5 364
* 11805 4021
+ 17 512
* 11807 11729
= 11808 1
+ 64 7027
+ 2228 7167
+ 11810 11811
+ 7051 7052
* 127 512
+ 2708 11814
+ 11813 11815
= 11816 1
+ 7027 11811
+ 64 11818
+ 7052 11815
+ 7051 11820
= 11821 7070
+ 7052 6275
+ 2708 8420
= 11823 11824
spec 9467 2228 9468
spec 11825 7167 11826
refl 11819
law 11828
subst 11822 11818 11799 11827 11829
+ 11813 1
+ 7051 8420
= 11831 11832
spec 7187 7027 7188
spec 11833 11811 11834
subst 11817 11819 11800 11830 11835
* 5 4021
* 364 4021
+ 11837 11838
* 17 11729
* 512 11729
+ 11840 11841
= 11842 1
+ 11810 11838
+ 11813 11841
= 11845 11831
= 11841 1
+ 6561 1833
+ 1549 11769
= 11849 1
+ 2228 1833
+ 2708 11769
= 11852 6275
spec 6883 112 6884
refl 11851
law 11855
subst 11853 1833 7167 11854 11856
+ 1 11769
= 11849 11858
refl 11848
law 11860
subst 11859 6561 2228 6885 11861
subst 11850 11851 11811 11857 11862
* 512 8
+ 1549 6882
= 11864 11865
* 519 8
+ 1572 9611
= 11867 11868
all 11869
spec 74 364 1060
spec 11870 1 11871
spec 11866 112 11872
subst 11847 11848 11811 11863 11873
refl 11844
law 11875
subst 11846 11838 11811 11874 11876
+ 1 11841
= 11842 11878
= 11840 1
+ 59 7027
+ 69 7052
= 11882 9287
refl 11881
law 11884
subst 11883 59 64 8480 11885
spec 6415 1 6416
spec 72 112 11887
subst 11880 11881 11810 11886 11888
refl 11839
law 11890
subst 11879 11837 11810 11889 11891
subst 11843 11844 11812 11877 11892
* 11807 1
+ 70 6882
= 11894 11895
* 135 1
+ 238 59
= 11897 11898
all 11899
spec 80 5 1060
spec 11900 364 11901
spec 11896 4021 11902
subst 11809 11839 11812 11893 11903
subst 11809 11812 11800 11836 11904
* 11805 113
* 11807 3808
= 11907 11894
refl 11906
law 11909
subst 11908 113 4021 11372 11910
* 1 3808
= 11802 11912
spec 6508 5 6509
refl 11801
law 11915
subst 11913 475 11805 11914 11916
subst 11804 11906 11806 11911 11917
subst 11804 11806 11800 11905 11918
subst 11803 11801 11800 11919 11916
+ 2228 7027
+ 64 11921
+ 7167 11922
+ 2708 7052
+ 7051 11924
+ 11814 11925
= 11926 1
+ 7167 11921
+ 64 11928
+ 11814 11924
+ 7051 11930
= 11931 7070
= 11930 1
+ 7167 7027
+ 2228 11934
+ 11814 7052
+ 2708 11936
= 11937 6275
+ 11814 1
+ 1 11814
= 11939 11940
spec 15 7167 1060
spec 11941 7027 11942
refl 11935
law 11944
subst 11938 11934 11798 11943 11945
+ 11814 6275
+ 2708 11939
= 11947 11948
* 364 519
+ 11950 8
+ 11950 1
+ 5 11952
= 11951 11953
all 11954
spec 34 7167 1060
spec 11955 2228 11956
spec 11949 7027 11957
subst 11933 11935 11799 11946 11958
refl 11929
law 11960
subst 11932 11928 11799 11959 11961
+ 11814 7070
+ 7051 11939
= 11963 11964
spec 11955 64 11956
spec 11965 11921 11966
subst 11927 11929 11800 11962 11967
* 475 1
+ 7027 11969
+ 7167 11970
+ 11814 11788
= 11972 11939
= 11788 1
+ 64 2228
+ 7027 11975
+ 7051 2708
+ 7052 11977
= 11978 1
+ 7027 2228
+ 64 11980
+ 7052 2708
+ 7051 11982
= 11983 7070
spec 9288 2228 9289
refl 11981
law 11986
subst 11984 11980 11921 11985 11987
+ 7052 7070
= 11989 11832
spec 9467 64 9468
spec 11990 2228 11991
subst 11979 11981 11922 11988 11992
= 11788 8420
= 11787 1
* 11805 1
* 11807 5
= 11997 1
+ 59 6561
+ 69 1549
= 12000 1
+ 64 6561
+ 7051 1549
= 12003 7070
refl 12002
law 12005
subst 12004 6561 2228 6885 12006
= 12000 6889
refl 11999
law 12009
subst 12008 59 64 8480 12010
subst 12001 12002 11975 12007 12011
spec 11896 1 11902
subst 11998 11999 11975 12012 12013
= 11787 64
refl 11969
law 12016
subst 12015 475 11805 11914 12017
subst 11995 11996 11975 12014 12018
refl 11970
law 12020
subst 11994 11969 11975 12019 12021
subst 11974 11976 11922 11993 12022
refl 11971
law 12024
subst 11973 11970 11922 12023 12025
+ 1 11788
= 11789 12027
+ 1833 11970
refl 12029
law 12030
subst 12028 1833 7167 11854 12031
subst 11797 11971 11923 12026 12032
subst 11797 11923 11800 11968 12033
subst 11797 11800 11801 11920 12034
subst 11791 113 17 11796 12035
subst 11781 475 127 11786 12036
mp 11777 11778 12037
intro 12038
mp 11774 1060 12039
intro 12040
gen 12041
mp 116 1060 12042
intro 12043
dne 12044
mp 11768 1060 12045
intro 12046
gen 12047
mp 131 1060 12048
intro 12049
dne 12050
intro 12051
intro 12052
gen 12053
gen 12054
gen 12055
gen 12056
mp 158 11764 12057
intro 12058
+ 364 112
+ 12060 1
= 12061 133
imp 12062 89
all 12063
imp 12064 89
+ 512 127
+ 12066 1
= 12067 12060
imp 12068 89
all 12069
imp 12070 89
+ 12060 8
= 12072 133
spec 12069 8 1060
+ 12066 18
= 12075 4021
+ 6190 1
= 12075 12077
= 12075 1
+ 112 364
+ 5 12080
+ 1 12081
+ 475 113
+ 6190 3808
= 1 12084
= 12084 1
+ 11805 4021
+ 11807 11729
= 12088 1
+ 1 12080
+ 5 12090
spec 32 12080 6665
+ 364 4021
+ 5 12093
+ 512 11729
+ 17 12095
= 12096 25
= 12095 1
+ 1 12060
+ 5 12066
= 12100 8
spec 6508 112 6509
refl 12099
law 12103
subst 12101 12060 12080 12102 12104
+ 512 8
+ 5 2026
= 12106 12107
+ 519 8
+ 5 3424
= 12109 12110
all 12111
spec 34 364 1060
spec 12112 1 12113
spec 12108 112 12114
subst 12098 12099 12090 12105 12115
refl 12094
law 12117
subst 12097 12093 12090 12116 12118
+ 11807 1
+ 17 2026
= 12120 12121
spec 6305 364 6306
spec 12122 4021 12123
subst 12089 12094 12091 12119 12124
subst 12089 12091 12082 12092 12125
+ 11805 113
+ 11807 3808
= 12128 12120
refl 12127
law 12130
subst 12129 113 4021 11372 12131
+ 1 3808
= 12084 12133
refl 12083
law 12135
subst 12134 475 11805 11914 12136
subst 12086 12127 12087 12132 12137
subst 12086 12087 12082 12126 12138
subst 12085 12083 12082 12139 12136
+ 12080 13
+ 127 512
+ 12142 6356
= 12143 1
+ 1 11805
+ 112 12145
+ 5 11807
+ 127 12147
= 12148 1
+ 112 11805
+ 1 12150
+ 127 11807
+ 5 12152
= 12153 8
+ 127 25
= 12155 11715
spec 6808 5 6809
spec 12156 364 12157
refl 12151
law 12159
subst 12154 12150 12081 12158 12160
spec 6818 11805 6819
subst 12149 12151 12082 12161 12162
+ 364 13
+ 112 12164
+ 512 6356
+ 127 12166
= 12167 128
= 12166 1
+ 1 475
+ 5 6190
= 12171 8
refl 12170
law 12173
subst 12172 475 11805 11914 12174
spec 12108 5 12114
subst 12169 12170 12145 12175 12176
refl 12165
law 12178
subst 12168 12164 12145 12177 12179
+ 12142 1
+ 127 2026
= 12181 12182
+ 475 1
= 12184 6805
all 12185
spec 23 112 1060
spec 12186 364 12187
spec 12183 13 12188
subst 12144 12165 12146 12180 12189
subst 12144 12146 12082 12163 12190
+ 12080 8
+ 12142 18
= 12193 12181
refl 12192
law 12195
subst 12194 8 13 6607 12196
+ 1 18
= 12075 12198
refl 12072
law 12200
subst 12199 12060 12080 12102 12201
subst 12079 12192 12141 12197 12202
subst 12079 12141 12082 12191 12203
subst 12079 12082 12083 12140 12204
subst 12078 113 17 11796 12205
subst 12076 475 127 11786 12206
mp 12073 12074 12207
intro 12208
mp 12071 1060 12209
intro 12210
gen 12211
mp 116 1060 12212
intro 12213
dne 12214
mp 12065 1060 12215
intro 12216
gen 12217
mp 131 1060 12218
intro 12219
dne 12220
intro 12221
intro 12222
gen 12223
gen 12224
gen 12225
gen 12226
mp 145 12059 12227
intro 12228
= 6816 17
spec 2023 8 1060
+ 364 18
= 12232 1
= 12232 13
= 1 3635
subst 12235 3808 112 1060 3815
refl 112
law 12237
subst 8223 112 3808 12236 12238
+ 1 11729
+ 3635 5
= 1 12241
= 12241 1
+ 4018 5
= 12244 1
+ 5 2152
spec 32 127 6665
+ 17 475
= 12248 25
spec 6572 1 6573
refl 6817
law 12251
subst 12249 128 2152 12250 12252
+ 4018 1
+ 17 2021
= 12254 12255
spec 6305 127 6306
spec 12256 1 12257
subst 12245 6817 12246 12253 12258
subst 12245 12246 12240 12247 12259
= 12241 13
spec 6572 5 6573
refl 7119
law 12263
subst 12261 3808 11729 12262 12264
subst 12243 11738 12240 12260 12265
subst 12242 7119 12240 12266 12264
+ 127 13
+ 364 6356
= 12269 1
+ 5 3635
= 12271 8
refl 12133
law 12273
subst 12272 3808 11729 12262 12274
all 12108
spec 34 127 1060
spec 12276 1 12277
spec 6807 5 12278
subst 12270 12133 12240 12275 12279
= 12232 2021
refl 6816
law 12282
subst 12281 8 13 6607 12283
subst 12233 12268 12240 12280 12284
subst 12233 12240 7119 12267 12285
subst 12234 3808 112 12239 12286
subst 12233 113 17 11796 12287
mp 12230 12231 12288
intro 12289
mp 2025 1060 12290
intro 12291
gen 12292
mp 116 1060 12293
intro 12294
dne 12295
mp 5862 1060 12296
intro 12297
gen 12298
mp 116 1060 12299
intro 12300
dne 12301
intro 12302
intro 12303
gen 12304
gen 12305
gen 12306
mp 126 12229 12307
intro 12308
= 9000 1
spec 106 0 1060
= 9002 1
subst 12312 5 1 1060 9006
mp 12310 12311 12313
intro 12314
intro 12315
gen 12316
gen 12317
mp 111 12309 12318
intro 12319
= 9027 193
spec 100 51 1060
= 1 6
subst 12323 193 216 9045 11525
subst 9031 216 193 12324 9029
mp 12321 12322 12325
intro 12326
gen 12327
mp 103 12320 12328
intro 12329
spec 95 1 1060
spec 3 1 1060
mp 3 12331 12332
intro 12333
gen 12334
mp 98 12330 12335
intro 12336
= 1267 1
spec 90 0 1060
mp 12338 12339 9035
intro 12340
gen 12341
mp 93 12337 12342
intro 12343
* 69 193
* 5 193
* 17 12346
= 12345 12347
imp 84 12348
all 12349
* 59 0
* 1 0
* 5 12352
= 12351 12353
ind 84
* 69 0
= 12356 1
* 5 0
* 17 0
= 12359 70
= 1 12358
mul0 1
law 12362
refl 12352
law 12364
subst 12361 12352 0 12363 12365
refl 12358
law 12367
subst 12360 0 12352 12366 12368
= 1 12359
mul0 5
law 12371
subst 12370 12358 0 12372 12368
subst 1411 12358 12353 12369 12373
mul0 59
law 12375
subst 12357 0 12353 12374 12376
mp 12354 12355 12377
* 348 6
= 12379 1
+ 82 69
* 348 5
+ 12382 348
= 12383 1
+ 83 69
+ 9717 348
= 12386 1
+ 59 5
* 17 12388
+ 69 17
* 112 12390
= 12391 238
* 17 6
= 1 12393
mulS 5 1
law 12395
refl 12346
law 12397
subst 12394 12346 12388 12396 12398
refl 12389
law 12400
subst 12392 12388 12346 12399 12401
= 1 12391
* 112 957
+ 9717 238
= 12404 12405
spec 7254 59 7255
spec 12406 5 12407
subst 12403 12389 12385 12408 12401
subst 12387 12389 12347 12402 12409
= 12383 8780
refl 12381
law 12412
subst 12411 82 83 1060 12413
subst 12384 12385 12347 12410 12414
mulS 69 1
law 12416
subst 12380 12381 12347 12415 12417
intro 12418
gen 12419
mp 12350 12378 12420
gen 12421
gen 12422
mp 87 12344 12423
intro 12424
+ 112 17
* 12426 5
= 12427 1
* 1 18
* 5 12426
= 12430 1
+ 870 64
+ 7027 7051
= 12433 1
+ 70 64
+ 148 7051
= 12436 939
spec 66 1 1060
spec 65 5 12438
refl 12435
law 12440
subst 12437 64 59 12439 12441
+ 1 7051
= 12433 12443
spec 65 17 12438
refl 12432
law 12446
subst 12444 870 70 12445 12447
subst 12434 12435 77 12442 12448
* 5 113
+ 7027 59
= 12450 12451
spec 73 17 6452
spec 12452 5 12453
subst 12431 12432 77 12449 12454
* 12426 1
* 1 12426
= 12456 12457
spec 66 18 1060
spec 12458 1 12459
subst 12428 12429 77 12455 12460
gen 12461
gen 12462
gen 12463
mp 81 12425 12464
intro 12465
* 17 11549
* 17 193
+ 69 12468
= 12467 12469
imp 72 12470
all 12471
* 5 1267
+ 59 12358
= 12473 12474
ind 72
* 17 9000
= 12477 1
= 69 1
+ 59 0
+ 69 0
= 12481 957
refl 12480
law 12483
subst 12482 0 12358 12373 12484
= 1 12481
add0 59
law 12487
subst 12486 12480 59 12488 12484
subst 12479 12480 12474 12485 12489
= 12477 70
refl 12473
law 12492
subst 12491 1267 1 9035 12493
subst 12478 59 12474 12490 12494
mp 12475 12476 12495
* 112 11563
= 12497 1
* 17 9
s 18
* 112 12500
= 12501 1
+ 68 17
* 112 18
+ 12504 112
= 12505 1
+ 71 17
+ 348 148
+ 12508 112
= 12509 1
+ 70 17
+ 69 12511
+ 148 112
+ 348 12513
= 12514 926
* 112 6
= 1 12516
mulS 17 1
law 12518
refl 12468
law 12520
subst 12517 12468 12511 12519 12521
refl 12512
law 12523
subst 12515 12511 12468 12522 12524
+ 12508 1
+ 348 939
= 12526 12527
+ 1818 1
+ 890 8
= 12529 12530
all 12531
spec 23 69 1060
spec 12532 70 12533
spec 12528 17 12534
subst 12510 12512 12469 12525 12535
= 12505 4021
refl 12503
law 12538
subst 12537 68 71 1060 12539
subst 12506 12507 12469 12536 12540
mulS 17 8
law 12542
subst 12502 12503 12469 12541 12543
= 12497 238
addS 5 1
law 12546
refl 12467
law 12548
subst 12545 11549 9 12547 12549
subst 12498 12499 12469 12544 12550
intro 12551
gen 12552
mp 12472 12496 12553
gen 12554
gen 12555
mp 75 12466 12556
intro 12557
= 12346 10579
imp 65 12559
all 12560
= 12352 48
ind 65
= 12358 1
* 0 5
= 1 12565
spec 49 1 1060
refl 48
law 12568
subst 12566 48 0 12567 12569
subst 12564 0 48 12570 12363
mp 12562 12563 12571
= 12393 1
= 12390 1
+ 64 5
* 6 17
= 1 12576
spec 62 1 1060
spec 61 5 12578
refl 10579
law 12580
subst 12577 10579 12575 12579 12581
= 12390 42
refl 12388
law 12584
subst 12583 59 64 1060 12585
subst 12574 12575 10579 12582 12586
subst 12573 12388 10579 12587 12396
intro 12588
gen 12589
mp 12561 12572 12590
gen 12591
mp 67 12558 12592
intro 12593
* 6 193
+ 12346 193
= 12595 12596
imp 61 12597
all 12598
+ 12352 0
= 10702 12600
ind 61
= 10706 1
+ 12358 0
= 1 12604
add0 12352
law 12606
refl 12600
law 12608
subst 12605 12600 12352 12607 12609
subst 1411 12352 12600 12610 12366
subst 12603 0 12600 12611 10710
mp 12601 12602 12612
* 168 6
= 12614 1
+ 2055 168
= 12616 1
+ 60 6
+ 69 5
+ 12619 168
= 12620 1
+ 60 5
s 12622
+ 12619 17
s 12624
= 12625 1
+ 12388 1
s 12627
+ 12390 5
s 12629
= 12630 1
+ 12388 193
+ 12390 6
= 12633 11551
refl 12632
law 12635
subst 12634 12388 12346 12399 12636
= 1 12633
addS 12388 1
law 12639
subst 12638 12632 12628 12640 12636
subst 12631 12632 12596 12637 12641
= 12625 193
+ 12619 1
+ 957 5
= 12644 12645
+ 445 1
+ 926 5
= 12647 12648
all 12649
spec 29 59 1060
spec 12650 1 12651
spec 12646 5 12652
refl 12623
law 12654
subst 12643 12622 12627 12653 12655
subst 12626 12628 12596 12642 12656
addS 60 5
law 12658
subst 12621 12623 12596 12657 12659
= 12616 11555
subst 12661 58 60 1060 10833
subst 12617 12618 12596 12660 12662
mulS 6 1
law 12664
subst 12615 10831 12596 12663 12665
intro 12666
gen 12667
mp 12599 12613 12668
gen 12669
mp 63 12594 12670
intro 12671
* 51 193
= 12673 193
imp 56 12674
all 12675
* 51 0
= 12677 0
ind 56
mul0 51
law 12680
mp 12678 12679 12681
* 51 6
= 12683 1
+ 55 51
+ 6866 51
= 12686 1
+ 55 0
s 12688
+ 6866 0
s 12690
= 12691 1
s 55
s 6866
= 12694 193
refl 12693
law 12696
subst 12695 55 1 1060 12697
= 12691 193
add0 55
law 12700
refl 12689
law 12702
subst 12699 12688 55 12701 12703
subst 12692 12693 193 12698 12704
addS 55 0
law 12706
subst 12687 12689 193 12705 12707
mulS 51 1
law 12709
subst 12684 12685 193 12708 12710
intro 12711
gen 12712
mp 12676 12682 12713
mp 57 12672 12714
intro 12715
= 6398 1
+ 12352 1
+ 12358 5
= 12719 1
= 12719 13
refl 12718
law 12722
subst 12721 12352 0 12363 12723
subst 12720 2 1 12332 12724
mulS 1 0
law 12726
subst 12717 12718 1 12725 12727
gen 12728
mp 54 12716 12729
intro 12730
* 0 193
= 12732 0
imp 49 12733
all 12734
* 0 0
= 12736 0
ind 49
mul0 0
law 12739
mp 12737 12738 12740
* 0 6
= 12742 1
+ 48 0
+ 12565 0
= 12745 1
add0 48
law 12747
subst 12746 48 0 1060 12748
mulS 0 1
law 12750
subst 12743 12744 0 12749 12751
intro 12752
gen 12753
mp 12735 12741 12754
mp 50 12731 12755
intro 12756
= 113 25
imp 12758 1492
= 128 8
imp 12760 1578
all 12761
spec 40 17 1060
spec 12762 5 12763
spec 12759 1 12764
= 135 1
= 11611 1
spec 14 5 9028
subst 12767 13 8 12768 1060
subst 12766 42 8 12769 11647
mp 36 12765 12770
intro 12771
gen 12772
gen 12773
gen 12774
mp 47 12757 12775
intro 12776
+ 17 193
= 12778 11549
imp 12779 37
imp 38 12780
all 12781
= 9000 1267
imp 12783 104
ind 38
subst 12312 1267 1 9035 1060
subst 907 9000 1 12786 11568
intro 12787
mp 12784 12785 12788
= 11606 9
inj 25 8
law 12791
+ 112 6
= 12793 1
subst 12794 11549 9 12547 1060
= 1 12793
addS 17 1
law 12797
refl 12778
law 12799
subst 12796 12778 11606 12798 12800
subst 11609 12778 9 12795 12801
mp 12790 12792 12802
mp 36 1060 12803
intro 12804
intro 12805
gen 12806
mp 12782 12789 12807
gen 12808
gen 12809
mp 41 12777 12810
intro 12811
+ 112 18
= 12813 1
+ 12426 5
= 12815 1
+ 6356 1
+ 17 112
+ 12818 1
= 12819 7097
spec 6305 17 6306
spec 12820 1 12821
= 12815 13
spec 4022 5 4023
refl 19
law 12825
subst 12823 18 6356 12824 12826
subst 12816 12817 31 12822 12827
= 1 12815
+ 12426 1
= 12830 7096
spec 7121 5 7122
spec 12831 1 12832
subst 12829 19 20 12833 12826
subst 12814 19 31 12828 12834
gen 12835
gen 12836
gen 12837
mp 35 12812 12838
intro 12839
+ 17 13
+ 135 17
= 1 12842
spec 7121 1 7122
spec 6304 5 12844
refl 26
law 12846
subst 12843 26 12841 12845 12847
= 12813 113
refl 20
law 12850
subst 12849 8 13 6607 12851
subst 12814 12841 26 12848 12852
subst 12816 20 26 12853 12833
gen 12854
gen 12855
gen 12856
mp 30 12840 12857
intro 12858
+ 18 193
+ 17 11549
= 12860 12861
imp 21 12862
all 12863
+ 8 0
+ 5 1267
= 12865 12866
ind 21
+ 18 0
= 12869 1
= 18 25
= 1 9000
refl 1267
law 12873
subst 12872 1267 1 9035 12874
refl 8
law 12876
subst 12871 1 1267 12875 12877
add0 8
law 12879
subst 12870 8 12866 12878 12880
mp 12867 12868 12881
+ 12426 6
= 12883 1
s 19
s 12815
= 12886 1
s 20
s 12813
= 12889 1
+ 17 9
+ 112 12500
= 12892 113
= 1 11563
subst 12894 11549 9 12547 11579
refl 12891
law 12896
subst 12893 9 11549 12895 12897
= 1 12892
addS 17 8
law 12900
subst 12899 12891 12888 12901 12897
subst 12890 12891 12861 12898 12902
= 12886 193
refl 12885
law 12905
subst 12904 19 20 1060 12906
subst 12887 12888 12861 12903 12907
addS 18 1
law 12909
subst 12884 12885 12861 12908 12910
intro 12911
gen 12912
mp 12864 12882 12913
gen 12914
gen 12915
mp 24 12859 12916
intro 12917
= 11549 8970
imp 14 12919
all 12920
= 1267 2
ind 14
+ 0 5
= 1 12924
refl 2
law 12926
subst 12925 2 1 12332 12927
subst 12310 1 2 12928 9035
mp 12922 12923 12929
= 12500 1
s 13
= 1 8973
spec 11 1 1060
spec 10 5 12934
subst 12933 8970 12932 12935 9047
= 12500 193
refl 9
law 12938
subst 12937 8 13 1060 12939
subst 12931 12932 8970 12936 12940
subst 11564 9 8970 12941 12547
intro 12942
gen 12943
mp 12921 12930 12944
gen 12945
mp 16 12918 12946
intro 12947
+ 6 193
s 11549
= 12949 12950
imp 10 12951
all 12952
+ 193 0
= 12954 9032
ind 10
+ 6 0
= 12957 1
subst 11502 1 1267 12875 11525
add0 193
law 12960
subst 12958 193 9032 12959 12961
mp 12955 12956 12962
+ 168 6
= 12964 1
s 7
s 8976
= 12967 1
s 9
s 12500
= 12970 193
refl 12969
law 12972
subst 12971 9 11549 12895 12973
= 12967 193
refl 12966
law 12976
subst 12975 7 9 1060 12977
subst 12968 12969 12950 12974 12978
addS 6 1
law 12980
subst 12965 12966 12950 12979 12981
intro 12982
gen 12983
mp 12953 12963 12984
gen 12985
mp 12 12948 12986
intro 12987
+ 0 193
= 12989 193
imp 3 12990
all 12991
+ 0 0
= 12993 0
ind 3
add0 0
law 12996
mp 12994 12995 12997
+ 0 6
= 12999 1
s 2
s 12924
= 13002 193
refl 13001
law 13004
subst 13003 2 1 1060 13005
addS 0 1
law 13007
subst 13000 13001 193 13006 13008
intro 13009
gen 13010
mp 12992 12998 13011
mp 4 12988 13012"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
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
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ ((n5 * n10) + (n12 * n6))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + ((n5 * n10) + (n12 * n6)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ ((n11 * n5) + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + ((n11 * n5) + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n7 = (n8 * n6)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = ((Nat.succ (Nat.succ 0)) * n0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((n1 = n0) → ((n2 = 0) → False)) → False)))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + n6)))) → (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ ((n5 * n10) + (n12 * n6))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + ((n5 * n10) + (n12 * n6)))))) ∧ ((∃ n13 : Nat, (((Nat.succ ((n11 * n5) + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + ((n11 * n5) + n12))))))))))))) → (n7 = (n8 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((n1 = n0) ∧ (n2 = 0))))))))) :=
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
