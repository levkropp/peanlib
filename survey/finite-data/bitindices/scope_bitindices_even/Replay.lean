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
s 0
s 1
= 2 0
v n1
= 4 0
imp 3 5
v n0
+ 1 7
= 8 2
bot
imp 9 10
all 11
imp 12 10
s 4
+ 14 7
= 15 2
imp 16 10
all 17
imp 18 10
v n2
* 2 20
+ 21 7
v n3
* 2 23
= 22 24
imp 25 10
imp 19 26
imp 27 10
imp 28 10
all 29
imp 30 10
imp 13 31
imp 32 10
imp 6 33
imp 34 10
= 7 21
imp 3 36
* 2 7
+ 38 4
= 39 24
imp 40 10
all 41
imp 42 10
imp 43 10
imp 19 44
imp 45 10
imp 13 46
imp 47 10
imp 37 48
imp 49 10
= 4 20
= 7 0
imp 52 10
imp 51 53
imp 54 10
imp 50 55
imp 35 56
all 57
all 58
all 59"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
+ 51 1
= 193 5
imp 194 80
all 195
imp 196 80
imp 197 174
all 198
= 7 17
imp 200 80
all 201
imp 202 80
imp 177 203
all 204
all 205
s 113
+ 207 1
v n5
s 209
= 208 210
imp 211 80
all 212
imp 213 80
* 207 5
+ 215 98
= 216 209
* 207 1
+ 218 17
= 219 209
imp 220 181
imp 217 221
imp 214 222
all 223
all 224
all 225
all 226
all 227
all 228
s 98
+ 230 1
= 231 209
imp 232 80
all 233
imp 234 80
* 113 98
+ 236 17
= 237 209
imp 238 80
imp 235 239
imp 240 80
= 7 209
imp 242 80
all 243
imp 244 80
* 113 5
+ 246 1
= 247 209
imp 248 80
imp 245 249
imp 250 80
= 98 5
= 17 1
imp 253 80
imp 252 254
imp 255 80
imp 251 256
imp 241 257
all 258
all 259
all 260
all 261
all 262
all 263
= 17 0
= 5 0
imp 265 266
= 193 98
imp 268 80
all 269
imp 270 80
= 7 113
imp 272 80
all 273
imp 274 80
* 98 17
+ 276 1
= 277 113
imp 278 80
imp 275 279
imp 280 80
imp 281 80
all 282
imp 283 80
imp 271 284
imp 285 80
imp 267 286
imp 287 80
imp 265 168
+ 134 1
= 290 113
imp 291 80
imp 275 292
imp 293 80
imp 294 80
all 295
imp 296 80
imp 271 297
imp 298 80
imp 289 299
imp 300 80
imp 301 90
imp 288 302
all 303
all 304
all 305
all 306
= 7 98
imp 308 80
all 309
imp 310 80
+ 66 1
= 312 98
imp 313 80
imp 311 314
imp 315 80
imp 316 288
all 317
all 318
all 319
all 320
= 193 6
imp 322 80
all 323
imp 324 80
all 325
= 5 98
imp 265 327
= 146 98
imp 329 80
all 330
imp 331 80
* 98 1
+ 333 17
= 334 113
imp 335 80
all 336
imp 337 80
imp 338 80
imp 332 339
imp 340 80
imp 271 341
imp 342 80
imp 328 343
imp 344 80
= 1 98
imp 265 346
+ 333 5
= 348 113
imp 349 80
all 350
imp 351 80
imp 352 80
imp 311 353
imp 354 80
imp 271 355
imp 356 80
imp 347 357
imp 358 80
imp 359 90
imp 345 360
all 361
all 362
all 363
all 364
imp 316 359
all 366
all 367
all 368
all 369
= 5 17
hyp
s 51
= 373 0
imp 374 265
= 193 373
imp 376 80
all 377
imp 378 80
= 7 373
imp 380 80
all 381
imp 382 80
* 373 98
+ 384 1
= 385 384
imp 386 80
imp 383 387
imp 388 80
imp 389 80
all 390
imp 391 80
imp 379 392
imp 393 80
imp 375 394
imp 395 80
imp 374 266
* 373 17
+ 398 1
= 399 384
imp 400 80
imp 383 401
imp 402 80
imp 403 80
all 404
imp 405 80
imp 379 406
imp 407 80
imp 397 408
imp 409 80
* 373 113
= 385 411
imp 412 80
imp 383 413
imp 414 80
imp 415 80
all 416
imp 417 80
imp 379 418
imp 419 80
imp 375 420
imp 421 80
imp 374 168
* 373 5
+ 424 1
= 425 411
imp 426 80
imp 383 427
imp 428 80
imp 429 80
all 430
imp 431 80
imp 379 432
imp 433 80
imp 423 434
imp 435 80
imp 436 253
imp 422 437
* 373 209
= 399 439
imp 440 80
imp 383 441
imp 442 80
imp 443 80
all 444
imp 445 80
imp 379 446
imp 447 80
imp 397 448
imp 449 80
= 425 439
imp 451 80
imp 383 452
imp 453 80
imp 454 80
all 455
imp 456 80
imp 379 457
imp 458 80
imp 423 459
imp 460 80
imp 461 90
imp 450 462
all 463
v n6
* 373 465
= 277 466
imp 467 80
imp 275 468
imp 469 80
imp 470 80
all 471
imp 472 80
imp 271 473
imp 474 80
imp 267 475
imp 476 80
= 290 466
imp 478 80
imp 275 479
imp 480 80
imp 481 80
all 482
imp 483 80
imp 271 484
imp 485 80
imp 289 486
imp 487 80
imp 488 90
imp 477 489
all 490
all 491
spec 306 398 372
spec 492 373 493
spec 464 5 494
spec 438 17 495
mp 410 496 372
+ 398 0
= 498 398
imp 499 80
imp 379 500
imp 501 80
= 98 0
imp 374 503
+ 411 1
= 505 411
imp 506 80
imp 383 507
imp 508 80
imp 509 80
all 510
imp 511 80
imp 379 512
imp 513 80
imp 504 514
imp 515 80
imp 389 516
imp 429 450
all 518
= 312 439
imp 520 80
imp 311 521
imp 522 80
imp 523 477
all 524
all 525
spec 320 398 372
spec 526 373 527
spec 519 17 528
spec 517 0 529
spec 325 51 372
mp 379 372 531
+ 384 0
= 533 1
+ 17 17
= 1 384
= 384 1
+ 51 51
* 538 17
* 538 98
= 540 1
* 51 17
+ 542 542
* 51 98
+ 544 544
= 545 1
+ 17 542
+ 98 544
= 548 99
spec 53 17 372
refl 547
law 551
subst 549 542 17 550 552
+ 1 544
= 545 554
refl 543
law 556
subst 555 542 17 550 557
subst 546 547 535 553 558
* 538 1
+ 52 52
= 560 561
+ 51 5
* 563 1
+ 52 56
= 564 565
all 566
spec 77 51 372
spec 567 51 568
spec 562 17 569
subst 541 543 535 559 570
* 1 98
= 384 572
= 1 538
= 538 1
+ 51 0
s 576
= 577 170
add0 51
law 579
refl 577
law 581
subst 578 576 51 580 582
addS 51 0
law 584
subst 575 577 373 583 585
refl 538
law 587
subst 574 538 373 586 588
refl 398
law 590
subst 573 373 538 589 591
subst 537 539 535 571 592
subst 536 398 535 593 591
+ 535 0
add0 535
law 596
+ 1 0
= 533 598
refl 498
law 600
subst 599 398 535 593 601
subst 534 595 535 597 602
subst 534 535 398 594 603
mp 499 532 604
intro 605
mp 502 530 606
mp 396 497 607
mp 371 372 608
= 0 398
imp 374 610
* 373 1
+ 612 0
= 613 384
imp 614 80
all 615
imp 616 80
imp 617 80
imp 379 618
imp 619 80
imp 379 620
imp 621 80
imp 611 622
imp 623 80
= 1 398
imp 374 625
+ 612 5
= 627 384
imp 628 80
all 629
imp 630 80
imp 631 80
imp 383 632
imp 633 80
imp 379 634
imp 635 80
imp 626 636
imp 637 80
= 5 384
imp 374 639
= 146 373
imp 641 80
all 642
imp 643 80
+ 612 17
= 645 411
imp 646 80
all 647
imp 648 80
imp 649 80
imp 644 650
imp 651 80
imp 379 652
imp 653 80
imp 640 654
imp 655 80
imp 374 536
= 627 411
imp 658 80
all 659
imp 660 80
imp 661 80
imp 383 662
imp 663 80
imp 379 664
imp 665 80
imp 657 666
imp 667 80
imp 668 90
imp 656 669
= 5 411
imp 374 671
= 645 439
imp 673 80
all 674
imp 675 80
imp 676 80
imp 644 677
imp 678 80
imp 379 679
imp 680 80
imp 672 681
imp 682 80
= 1 411
imp 374 684
= 627 439
imp 686 80
all 687
imp 688 80
imp 689 80
imp 383 690
imp 691 80
imp 379 692
imp 693 80
imp 685 694
imp 695 80
imp 696 90
imp 683 697
all 698
= 5 439
imp 265 700
= 334 466
imp 702 80
all 703
imp 704 80
imp 705 80
imp 332 706
imp 707 80
imp 271 708
imp 709 80
imp 701 710
imp 711 80
= 1 439
imp 265 713
= 348 466
imp 715 80
all 716
imp 717 80
imp 718 80
imp 311 719
imp 720 80
imp 271 721
imp 722 80
imp 714 723
imp 724 80
imp 725 90
imp 712 726
all 727
all 728
spec 364 398 372
spec 729 373 730
spec 699 1 731
spec 670 0 732
mp 638 733 372
imp 389 668
imp 429 696
all 736
imp 523 725
all 738
all 739
spec 369 398 372
spec 740 373 741
spec 737 17 742
spec 735 0 743
mp 502 744 606
mp 624 734 745
mp 168 609 746
intro 747
intro 748
intro 749
gen 750
gen 751
gen 752
intro 753
= 0 17
= 0 1
imp 756 80
imp 197 757
spec 166 0 372
spec 758 17 759
= 193 145
imp 761 80
all 762
imp 763 80
imp 163 197
imp 764 765
= 193 17
imp 767 80
all 768
imp 769 80
imp 94 197
imp 770 771
all 772
spec 111 51 372
spec 773 170 774
spec 766 17 775
imp 88 325
spec 152 0 372
spec 777 1 778
spec 88 1 372
mp 88 779 780
mp 325 776 781
mp 311 372 372
intro 783
intro 784
mp 315 372 785
intro 786
dne 787
mp 311 782 788
mp 271 760 789
refl 17
law 791
subst 346 17 0 372 792
mp 755 790 793
intro 794
dne 795
intro 796
mp 347 372 797
mp 311 372 788
spec 350 5 372
mp 313 372 372
intro 801
intro 802
mp 315 372 803
intro 804
dne 805
mp 313 800 806
intro 807
mp 352 799 808
intro 809
intro 810
mp 356 798 811
intro 812
intro 813
gen 814
gen 815
gen 816
gen 817
mp 370 754 818
intro 819
imp 265 80
= 231 113
imp 822 80
all 823
imp 824 80
imp 825 336
imp 826 80
= 146 113
imp 828 80
all 829
imp 830 80
* 113 1
+ 832 17
= 833 209
imp 834 80
all 835
imp 836 80
imp 837 80
imp 831 838
imp 839 80
= 98 17
imp 235 835
imp 842 80
imp 841 80
imp 90 844
= 208 209
imp 846 80
all 847
imp 848 80
+ 246 98
= 850 209
imp 851 80
imp 849 852
imp 853 80
+ 210 1
= 855 465
imp 856 80
all 857
imp 858 80
* 209 17
+ 860 113
= 861 465
imp 862 80
imp 859 863
imp 864 80
= 7 465
imp 866 80
all 867
imp 868 80
* 209 5
+ 870 1
= 871 465
imp 872 80
imp 869 873
imp 874 80
= 113 1
imp 876 80
imp 37 877
imp 878 80
imp 875 879
imp 865 880
s 465
+ 882 1
v n7
= 883 884
imp 885 80
all 886
imp 887 80
* 465 98
+ 889 209
= 890 884
imp 891 80
imp 888 892
imp 893 80
= 7 884
imp 895 80
all 896
imp 897 80
* 465 5
+ 899 1
= 900 884
imp 901 80
imp 898 902
imp 903 80
= 209 1
imp 905 80
imp 252 906
imp 907 80
imp 904 908
imp 894 909
all 910
v n8
= 231 912
imp 913 80
all 914
imp 915 80
* 884 113
+ 917 17
= 918 912
imp 919 80
imp 916 920
imp 921 80
= 7 912
imp 923 80
all 924
imp 925 80
* 884 5
+ 927 1
= 928 912
imp 929 80
imp 926 930
imp 931 80
= 113 5
imp 933 254
imp 934 80
imp 932 935
imp 922 936
all 937
all 938
v n9
= 231 940
imp 941 80
all 942
imp 943 80
* 912 98
+ 945 17
= 946 940
imp 947 80
imp 944 948
imp 949 80
= 7 940
imp 951 80
all 952
imp 953 80
* 912 5
+ 955 1
= 956 940
imp 957 80
imp 954 958
imp 959 80
imp 960 256
imp 950 961
all 962
all 963
all 964
v n10
= 237 966
imp 967 80
imp 235 968
imp 969 80
= 247 966
imp 971 80
imp 245 972
imp 973 80
imp 974 256
imp 970 975
all 976
all 977
all 978
all 979
spec 263 209 372
spec 980 113 981
spec 965 5 982
spec 939 98 983
spec 911 1 984
spec 881 17 985
mp 854 986 372
mp 843 987 372
mp 841 372 372
intro 989
intro 990
mp 845 988 991
intro 992
dne 993
intro 994
mp 235 372 372
mp 834 996 372
intro 997
mp 843 995 998
mp 841 372 999
intro 1000
gen 1001
mp 836 372 1002
intro 1003
dne 1004
intro 1005
mp 837 372 372
intro 1007
intro 1008
mp 839 372 1009
intro 1010
dne 1011
mp 837 1006 1012
intro 1013
mp 831 372 372
intro 1015
intro 1016
mp 839 372 1017
intro 1018
dne 1019
mp 831 1014 1020
intro 1021
= 193 113
imp 1023 80
all 1024
imp 1025 80
= 5 113
imp 503 1027
imp 1026 840
imp 1029 80
imp 1028 1030
mp 1029 372 372
intro 1032
intro 1033
mp 1031 372 1034
intro 1035
dne 1036
= 0 98
imp 1038 80
= 2 113
imp 1040 80
all 1041
imp 1042 80
imp 757 197
imp 88 1044
spec 187 0 372
spec 1045 98 1046
spec 88 98 372
mp 1043 1047 1048
refl 0
law 1050
subst 168 0 98 372 1051
mp 503 372 1052
intro 1053
mp 1039 1049 1054
mp 1026 1037 1055
mp 840 1022 1056
intro 1057
mp 825 372 372
mp 335 1059 372
intro 1060
mp 827 1058 1061
mp 37 372 1062
intro 1063
gen 1064
mp 337 372 1065
intro 1066
dne 1067
intro 1068
mp 338 372 372
intro 1070
intro 1071
mp 340 372 1072
intro 1073
dne 1074
mp 338 1069 1075
intro 1076
mp 332 372 372
intro 1078
intro 1079
mp 340 372 1080
intro 1081
dne 1082
mp 332 1077 1083
intro 1084
mp 342 372 372
intro 1086
intro 1087
mp 344 372 1088
intro 1089
dne 1090
imp 755 80
= 2 98
imp 1093 80
all 1094
imp 1095 80
spec 1045 17 1046
spec 88 17 372
mp 1096 1097 1098
subst 168 0 17 372 1051
mp 265 372 1100
intro 1101
mp 1092 1099 1102
mp 271 1091 1103
mp 341 1085 1104
mp 90 372 1105
intro 1106
= 1 5
mp 347 372 372
intro 1109
intro 1110
mp 358 372 1111
intro 1112
dne 1113
mp 265 1114 372
refl 1
law 1116
subst 1108 1 98 1115 1117
mp 328 372 372
intro 1119
intro 1120
mp 344 372 1121
intro 1122
dne 1123
mp 265 1124 372
subst 253 98 1 1118 1125
mp 90 372 1126
intro 1127
mp 821 1107 1128
intro 1129
dne 1130
intro 1131
intro 1132
gen 1133
gen 1134
gen 1135
gen 1136
mp 365 820 1137
intro 1138
gen 781
mp 326 1139 1140
intro 1141
mp 267 372 797
spec 282 1 372
mp 316 1144 372
intro 1145
intro 1146
mp 285 1143 1147
intro 1148
intro 1149
gen 1150
gen 1151
gen 1152
gen 1153
mp 321 1142 1154
intro 1155
mp 285 372 372
intro 1157
intro 1158
mp 287 372 1159
intro 1160
dne 1161
mp 271 1162 1103
= 133 209
imp 1164 80
imp 245 1165
imp 1166 80
imp 1167 80
all 1168
imp 503 266
imp 1169 80
imp 1026 1171
imp 1172 80
imp 1170 1173
mp 1172 372 372
intro 1175
intro 1176
mp 1174 372 1177
intro 1178
dne 1179
mp 1026 1180 1055
imp 841 164
= 146 209
imp 1183 80
all 1184
imp 1185 80
+ 236 5
= 1187 209
imp 1188 80
imp 1186 1189
imp 1190 80
= 231 465
imp 1192 80
all 1193
imp 1194 80
* 209 113
+ 1196 17
= 1197 465
imp 1198 80
imp 1195 1199
imp 1200 80
* 209 98
+ 1202 1
= 1203 465
imp 1204 80
imp 869 1205
imp 1206 80
= 113 98
imp 1208 254
imp 1209 80
imp 1207 1210
imp 1201 1211
= 208 884
imp 1213 80
all 1214
imp 1215 80
* 465 209
+ 1217 98
= 1218 884
imp 1219 80
imp 1216 1220
imp 1221 80
= 209 5
= 98 1
imp 1224 80
imp 1223 1225
imp 1226 80
imp 904 1227
imp 1222 1228
all 1229
* 884 465
+ 1231 17
= 1232 912
imp 1233 80
imp 916 1234
imp 1235 80
= 465 5
imp 1237 254
imp 1238 80
imp 932 1239
imp 1236 1240
all 1241
all 1242
spec 965 98 982
spec 1243 5 1244
spec 1230 17 1245
spec 1212 1 1246
mp 1191 1247 372
mp 1167 1248 372
mp 1182 1249 991
intro 1250
dne 1251
intro 1252
mp 1164 372 372
intro 1254
intro 1255
mp 1166 372 1256
intro 1257
dne 1258
mp 1164 1253 1259
intro 1260
mp 245 372 372
intro 1262
intro 1263
mp 1166 372 1264
intro 1265
dne 1266
mp 245 1261 1267
intro 1268
mp 1167 1269 372
mp 841 372 1270
intro 1271
gen 1272
mp 1169 1181 1273
intro 1274
dne 1275
intro 1276
mp 278 372 372
intro 1278
intro 1279
mp 280 372 1280
intro 1281
dne 1282
mp 278 1277 1283
intro 1284
mp 275 372 372
intro 1286
intro 1287
mp 280 372 1288
intro 1289
dne 1290
mp 275 1285 1291
intro 1292
mp 281 1293 372
mp 37 372 1294
intro 1295
gen 1296
mp 283 1163 1297
intro 1298
dne 1299
mp 90 372 1300
intro 1301
mp 289 372 372
intro 1303
intro 1304
mp 300 372 1305
intro 1306
dne 1307
mp 265 1308 372
subst 1108 1 0 1309 1117
mp 267 372 372
intro 1311
intro 1312
mp 287 372 1313
intro 1314
dne 1315
mp 265 1316 372
subst 253 0 1 1310 1317
mp 90 372 1318
intro 1319
mp 821 1302 1320
intro 1321
dne 1322
intro 1323
intro 1324
gen 1325
gen 1326
gen 1327
gen 1328
mp 307 1156 1329
intro 1330
= 209 170
imp 1332 80
all 1333
= 193 209
imp 1335 80
all 1336
imp 1337 80
spec 198 113 372
= 193 230
imp 1340 80
all 1341
imp 1342 80
= 193 207
imp 1344 80
all 1345
imp 1346 80
= 208 5
imp 1348 80
all 1349
imp 1350 80
imp 1351 197
imp 1347 1352
spec 773 145 774
spec 1353 113 1354
spec 777 17 778
mp 1096 1356 1098
mp 1343 1355 1357
intro 996
intro 1359
mp 240 372 1360
intro 1361
dne 1362
mp 235 1358 1363
mp 1338 1339 1364
= 113 17
imp 252 80
imp 1366 1367
imp 1368 80
= 208 6
imp 1370 80
all 1371
imp 1372 80
* 170 113
+ 1374 98
= 1375 465
imp 1376 80
imp 1373 1377
imp 1378 80
* 170 17
+ 1380 5
= 1381 465
imp 1382 80
imp 150 1383
imp 1384 80
= 99 209
imp 1386 80
all 1387
imp 1388 80
+ 209 1
= 1390 98
imp 1391 80
all 1392
imp 1393 80
+ 465 1
= 1395 5
imp 1396 80
all 1397
imp 1398 80
= 8 465
imp 1400 80
all 1401
imp 1402 80
imp 1403 905
imp 1399 1404
spec 191 113 372
spec 1405 17 1406
= 231 145
imp 1408 80
all 1409
imp 1410 80
* 6 98
+ 1412 17
= 1413 884
+ 55 113
= 1415 884
= 8 113
imp 1417 80
all 1418
imp 1419 80
imp 1416 1420
imp 1414 1421
imp 1411 1422
= 208 230
imp 1424 80
all 1425
imp 1426 80
* 145 5
+ 1428 98
= 1429 912
* 145 1
+ 1431 209
= 1432 912
imp 1433 181
imp 1430 1434
imp 1427 1435
all 1436
= 855 207
imp 1438 80
all 1439
imp 1440 80
* 230 5
+ 1442 113
= 1443 940
* 230 1
+ 1445 17
= 1446 940
imp 1447 181
imp 1444 1448
imp 1441 1449
all 1450
all 1451
= 216 966
= 219 966
imp 1454 181
imp 1453 1455
imp 214 1456
all 1457
all 1458
all 1459
v n11
= 216 1461
= 219 1461
imp 1463 181
imp 1462 1464
imp 214 1465
all 1466
all 1467
all 1468
all 1469
spec 228 465 372
spec 1470 1 1471
spec 1460 5 1472
spec 1452 98 1473
spec 1437 17 1474
spec 1423 113 1475
mp 150 1476 372
mp 1382 1477 372
mp 1376 1478 372
mp 1394 1407 1479
= 855 145
imp 1481 80
all 1482
imp 1483 80
* 6 209
+ 1485 113
= 1486 884
+ 55 17
= 1488 884
imp 1489 1403
imp 1487 1490
imp 1484 1491
= 883 230
imp 1493 80
all 1494
imp 1495 80
+ 1428 209
= 1497 912
+ 1431 98
= 1499 912
imp 1500 181
imp 1498 1501
imp 1496 1502
all 1503
s 884
+ 1505 1
= 1506 207
imp 1507 80
all 1508
imp 1509 80
+ 1442 465
= 1511 940
imp 1512 1448
imp 1510 1513
all 1514
all 1515
spec 1460 98 1472
spec 1516 5 1517
spec 1504 113 1518
spec 1492 17 1519
mp 1373 1520 372
mp 1376 1521 372
mp 1382 1522 372
mp 1389 1480 1523
mp 1366 372 1524
+ 1374 5
= 1375 1526
+ 1 113
= 1528 42
imp 1529 1366
+ 1 209
= 1531 13
imp 1532 1223
all 1533
spec 46 98 372
spec 1534 5 1535
spec 1530 1374 1536
= 1486 1
= 884 1
= 1413 1488
= 1 209
refl 113
law 1542
subst 1541 113 17 1524 1543
refl 1381
law 1545
subst 1540 17 113 1544 1546
= 1 1413
subst 1548 1381 465 372 1546
subst 1539 1381 1526 1547 1549
subst 1538 465 1526 1550 372
mp 1527 1537 1551
mp 252 1525 1552
intro 1553
intro 1554
mp 1382 372 372
intro 1556
intro 1557
mp 1384 372 1558
intro 1559
dne 1560
mp 1382 1555 1561
intro 1562
mp 150 372 372
intro 1564
intro 1565
mp 1384 372 1566
intro 1567
dne 1568
mp 150 1563 1569
intro 1570
= 231 5
imp 1572 80
all 1573
imp 1574 80
+ 572 17
= 1576 884
imp 1577 80
imp 1575 1578
imp 1579 80
subst 1580 209 170 372 372
mp 1385 1571 1581
intro 1582
mp 1376 372 372
intro 1584
intro 1585
mp 1378 372 1586
intro 1587
dne 1588
mp 1376 1583 1589
intro 1590
mp 1373 372 372
intro 1592
intro 1593
mp 1378 372 1594
intro 1595
dne 1596
mp 1373 1591 1597
intro 1598
= 855 5
imp 1600 80
all 1601
imp 1602 80
* 1 209
+ 1604 113
= 1605 884
imp 1606 80
imp 1603 1607
imp 1608 80
subst 1609 209 170 372 372
mp 1379 1599 1610
mp 1369 372 1611
intro 1612
gen 1613
mp 1334 1365 1614
intro 1615
dne 1616
intro 1617
intro 1618
gen 1619
gen 1620
gen 1621
gen 1622
gen 1623
gen 1624
mp 264 1331 1625
intro 1626
* 210 17
+ 1628 113
s 1629
+ 1630 1
= 1631 1629
imp 1632 80
all 1633
imp 1634 80
spec 158 216 372
* 210 5
+ 1637 98
+ 1638 1
= 1639 1629
imp 1640 80
all 1641
imp 1642 80
= 1631 1638
imp 1644 80
all 1645
imp 1646 80
* 882 98
+ 1648 209
s 1649
+ 1650 1
* 882 17
+ 1652 113
= 1651 1653
imp 1654 80
all 1655
imp 1656 80
+ 1653 1
= 1658 5
imp 1659 80
all 1660
imp 1661 80
= 1651 5
imp 1663 80
all 1664
imp 1665 80
imp 1662 1666
imp 1657 1667
* 1505 113
+ 1669 465
s 1670
+ 1671 1
= 1672 17
imp 1673 80
all 1674
imp 1675 80
= 1672 5
imp 1677 80
all 1678
imp 1679 80
imp 94 1680
imp 1676 1681
all 1682
s 216
spec 111 1684 372
spec 1683 219 1685
spec 1668 216 1686
+ 1628 210
+ 1688 1
= 1689 1638
imp 1690 80
all 1691
imp 1692 80
= 1631 1688
imp 1694 80
all 1695
imp 1696 80
+ 1648 882
= 1651 1698
imp 1699 80
all 1700
imp 1701 80
+ 1698 1
= 1703 5
imp 1704 80
all 1705
imp 1706 80
imp 1707 1666
imp 1702 1708
+ 215 207
spec 1683 1710 1685
spec 1709 219 1711
+ 1628 207
+ 1713 1
= 1714 1688
imp 1715 80
all 1716
imp 1717 80
= 1631 1713
imp 1719 80
all 1720
imp 1721 80
+ 1648 210
= 1651 1723
imp 1724 80
all 1725
imp 1726 80
+ 1723 1
= 1728 5
imp 1729 80
all 1730
imp 1731 80
imp 1732 1666
imp 1727 1733
+ 215 230
spec 1683 1735 1685
spec 1734 1710 1736
= 1684 1735
= 1630 1
imp 1739 1666
spec 96 1684 372
spec 1740 1735 1741
= 1 1713
addS 215 98
law 1744
refl 1735
law 1746
subst 1743 1735 1684 1745 1747
mp 1738 1742 1748
mp 1722 1737 1749
+ 1628 1
= 1751 1628
imp 1752 80
all 1753
imp 1754 80
+ 1648 1
= 1756 1648
imp 1757 80
all 1758
imp 1759 80
+ 1648 5
= 1728 1761
imp 1762 80
all 1763
imp 1764 80
imp 1603 1765
imp 1760 1766
+ 1669 1
= 1768 1669
imp 1769 80
all 1770
imp 1771 80
+ 1669 17
+ 1773 1
+ 1669 5
= 1774 1775
imp 1776 80
all 1777
imp 1778 80
imp 94 1779
imp 1772 1780
all 1781
s 912
* 1783 209
+ 1784 1
= 1785 98
imp 1786 80
all 1787
imp 1788 80
+ 1784 17
+ 1790 1
= 1791 121
imp 1792 80
all 1793
imp 1794 80
imp 94 1795
imp 1789 1796
all 1797
all 1798
spec 130 215 372
spec 1799 215 1800
spec 1782 230 1801
spec 1767 207 1802
spec 83 215 372
mp 1755 1803 1804
mp 214 1805 372
mp 1718 1750 1806
mp 1697 1712 1807
+ 1637 1
= 1809 1638
imp 1810 80
all 1811
imp 1812 80
= 1689 1637
imp 1814 80
all 1815
imp 1816 80
= 1703 1652
imp 1818 80
all 1819
imp 1820 80
+ 1652 1
= 1822 5
imp 1823 80
all 1824
imp 1825 80
imp 1826 1707
imp 1821 1827
+ 1669 1505
+ 1829 1
= 1830 17
imp 1831 80
all 1832
imp 1833 80
= 1830 5
imp 1835 80
all 1836
imp 1837 80
imp 94 1838
imp 1834 1839
all 1840
spec 111 1710 372
spec 1841 218 1842
spec 1828 219 1843
* 210 145
+ 1845 1
= 1846 1637
imp 1847 80
all 1848
imp 1849 80
= 1689 1845
imp 1851 80
all 1852
imp 1853 80
* 882 230
= 1703 1855
imp 1856 80
all 1857
imp 1858 80
+ 1855 1
= 1860 5
imp 1861 80
all 1862
imp 1863 80
imp 1864 1707
imp 1859 1865
* 207 6
spec 1841 1867 1842
spec 1866 218 1868
= 1710 1867
= 1688 1
imp 1871 1707
spec 96 1710 372
spec 1872 1867 1873
= 1 1845
mulS 207 5
law 1876
refl 1867
law 1878
subst 1875 1867 1710 1877 1879
mp 1870 1874 1880
mp 1854 1869 1881
= 855 210
imp 1883 80
all 1884
imp 1885 80
= 883 882
imp 1887 80
all 1888
imp 1889 80
* 882 5
= 1860 1891
imp 1892 80
all 1893
imp 1894 80
imp 1575 1895
imp 1890 1896
= 1506 1505
imp 1898 80
all 1899
imp 1900 80
* 1505 17
+ 1902 1
* 1505 5
= 1903 1904
imp 1905 80
all 1906
imp 1907 80
imp 94 1908
imp 1901 1909
all 1910
+ 1783 1
= 1912 98
imp 1913 80
all 1914
imp 1915 80
* 1783 17
+ 1917 1
= 1918 134
imp 1919 80
all 1920
imp 1921 80
imp 94 1922
imp 1916 1923
all 1924
all 1925
spec 143 207 372
spec 1926 207 1927
spec 1911 6 1928
spec 1897 1 1929
spec 83 207 372
mp 1886 1930 1931
mp 163 1932 372
mp 1850 1882 1933
mp 1817 1844 1934
= 219 219
spec 1811 17 372
refl 219
law 1938
mp 1936 1937 1939
intro 1940
mp 1813 1935 1941
mp 1693 1808 1942
mp 1647 1687 1943
= 219 216
= 1638 1
imp 1946 1662
spec 96 219 372
spec 1947 216 1948
= 1 1629
refl 216
law 1951
subst 1950 216 209 372 1952
subst 1946 209 216 1953 372
mp 1945 1949 1954
mp 1643 1944 1955
mp 1635 1636 1956
intro 1957
imp 181 80
spec 205 1 372
spec 204 5 1960
mp 1959 1961 372
mp 163 1958 1962
intro 1963
dne 1964
intro 1965
intro 1966
intro 1967
gen 1968
gen 1969
gen 1970
gen 1971
gen 1972
gen 1973
mp 229 1627 1974
intro 1975
imp 1108 80
spec 187 1 372
spec 186 5 1978
imp 107 80
= 8 98
imp 1981 80
all 1982
imp 1983 80
imp 1980 1984
spec 183 5 372
spec 1985 1 1986
mp 177 1987 372
mp 181 1979 1988
imp 253 107
spec 96 5 372
spec 1990 1 1991
subst 1108 1 5 372 1117
mp 90 1992 1993
mp 94 372 1994
intro 1995
mp 1977 1989 1996
intro 1997
gen 1998
gen 1999
mp 206 1976 2000
intro 2001
spec 175 1 372
spec 758 1 759
mp 197 2004 372
subst 1108 1 0 372 1117
mp 756 2005 2006
intro 2007
mp 169 2003 2008
intro 2009
gen 2010
mp 199 2002 2011
intro 2012
= 146 17
imp 2014 80
all 2015
imp 2016 80
spec 158 5 372
= 231 17
imp 2019 80
all 2020
imp 2021 80
imp 94 1575
imp 2022 2023
= 208 17
imp 2025 80
all 2026
imp 2027 80
imp 94 1351
imp 2028 2029
all 2030
spec 111 6 372
spec 2031 1 2032
spec 2024 5 2033
imp 254 1575
imp 107 2035
spec 187 5 372
spec 2036 1 2037
mp 94 2038 372
mp 164 2039 372
mp 163 2034 2040
mp 181 2041 372
mp 2017 2018 2042
intro 2043
dne 2044
intro 2045
intro 2046
gen 2047
gen 2048
mp 192 2013 2049
intro 2050
mp 169 2003 372
= 208 98
imp 2053 80
all 2054
imp 2055 80
spec 2054 1 372
+ 207 5
= 2058 1
= 1 119
refl 121
law 2061
subst 2060 121 17 372 2062
subst 346 17 121 2063 792
= 2058 114
= 1 17
refl 5
law 2067
subst 2066 5 170 372 2068
+ 1 98
+ 51 2070
+ 98 170
+ 113 6
= 1 2073
= 2073 1
+ 98 193
+ 113 563
= 2077 1
+ 51 99
+ 113 5
+ 51 2080
= 2081 193
= 114 1528
spec 15 98 372
spec 2083 1 2084
refl 2079
law 2086
subst 2082 99 2070 2085 2087
+ 113 193
+ 51 114
= 2089 2090
+ 209 8
+ 5 1390
= 2092 2093
all 2094
spec 34 98 372
spec 2095 51 2096
spec 2091 1 2097
subst 2078 2079 2071 2088 2098
= 2073 114
= 6 1
+ 1 51
spec 15 1 372
spec 14 51 2103
+ 5 51
= 1 2105
= 2105 1
s 598
+ 5 0
s 2109
= 2110 170
add0 1
law 2112
refl 2108
law 2114
subst 2111 598 1 2113 2115
addS 1 0
law 2117
subst 2107 2108 170 2116 2118
refl 2102
law 2120
subst 2106 2102 170 2119 2121
subst 2101 2102 193 2104 2122
refl 2072
law 2124
subst 2100 170 193 2123 2125
subst 2075 2076 2071 2099 2126
subst 2074 2072 2071 2127 2125
+ 51 98
+ 2129 1
+ 51 113
+ 2131 5
= 2132 1
+ 2131 1
= 2134 2090
+ 563 1
+ 51 8
= 2136 2137
all 2138
spec 23 51 372
spec 2139 98 2140
spec 2135 1 2141
subst 2133 2079 2071 2088 2142
= 2058 13
= 207 1
+ 98 51
spec 2083 51 2084
+ 113 51
= 1 2148
= 2148 1
+ 98 0
s 2151
+ 113 0
s 2153
= 2154 170
add0 98
law 2156
refl 2152
law 2158
subst 2155 2151 98 2157 2159
addS 98 0
law 2161
subst 2150 2152 230 2160 2162
refl 2146
law 2164
subst 2149 2146 230 2163 2165
subst 2145 2146 2129 2147 2166
refl 231
law 2168
subst 2144 230 2129 2167 2169
subst 2059 2130 2071 2143 2170
subst 2059 2071 2072 2128 2171
subst 2065 170 5 2069 2172
subst 2059 121 17 2064 2173
mp 2019 2057 2174
intro 2175
mp 2056 372 2176
intro 2177
gen 2178
mp 173 2052 2179
intro 2180
dne 2181
mp 2022 372 2182
intro 2183
= 98 99
= 1 2151
+ 17 0
add0 17
law 2188
refl 2187
law 2190
subst 2186 2187 17 2189 2191
subst 2185 0 1 2006 2192
subst 1224 25 5 372 2193
mp 37 372 2194
intro 2195
dne 2196
mp 2022 372 2197
intro 2198
mp 169 2184 2199
intro 2200
dne 2201
mp 2022 372 2202
intro 2203
gen 2204
mp 93 372 2205
intro 2206
dne 2207
intro 2208
intro 2209
gen 2210
gen 2211
mp 188 2051 2212
intro 2213
imp 163 80
= 8 145
imp 2216 80
all 2217
imp 2218 80
imp 2215 2219
all 2220
imp 183 2221
all 2222
imp 88 80
= 8 0
imp 2225 80
all 2226
imp 2227 80
imp 2224 2228
all 2229
ind 183
mp 88 372 780
intro 2232
dne 2233
intro 2234
gen 2235
mp 2230 2231 2236
= 25 230
imp 2238 80
all 2239
imp 2240 80
= 8 207
imp 2242 80
all 2243
imp 2244 80
spec 152 1 372
spec 151 17 2246
= 114 5
imp 2248 80
all 2249
imp 2250 80
imp 2251 80
imp 2252 1420
spec 2253 1 372
imp 2251 1373
spec 152 17 372
spec 2255 1 2256
mp 107 2257 372
subst 1351 170 5 2069 2258
mp 2022 372 2259
intro 2260
mp 1980 2254 2261
mp 1984 2247 2262
subst 2245 170 5 2069 2263
mp 2241 372 2264
intro 2265
gen 2266
mp 173 2052 2267
intro 2268
dne 2269
mp 2219 372 2270
intro 2271
= 8 230
imp 2273 80
all 2274
imp 2275 80
spec 88 6 372
subst 2276 0 1 2006 2277
mp 2219 372 2278
intro 2279
mp 169 2272 2280
intro 2281
dne 2282
intro 2283
gen 2284
intro 2285
gen 2286
mp 2223 2237 2287
mp 184 2214 2288
intro 2289
= 170 0
imp 2291 80
= 6 170
imp 2293 80
all 2294
imp 2295 80
imp 2292 2296
imp 175 2297
all 2298
= 0 0
imp 2300 80
= 0 170
imp 2302 80
all 2303
imp 2304 80
imp 2301 2305
ind 175
mp 2300 372 1051
intro 2308
dne 2309
intro 2310
mp 2306 2307 2311
= 170 170
spec 2294 1 372
refl 170
law 2315
mp 2313 2314 2316
intro 2317
intro 2318
intro 2319
gen 2320
mp 2299 2312 2321
mp 176 2290 2322
intro 2323
mp 163 2034 372
spec 96 1 372
spec 95 5 2326
subst 2066 5 1 372 2068
mp 1108 2327 2328
mp 181 2325 2329
mp 2017 2018 2330
intro 2331
intro 2332
gen 2333
gen 2334
mp 167 2324 2335
intro 2336
nz 1
law 2338
+ 5 170
= 2340 2109
+ 1 6
= 2342 598
= 6 0
imp 2343 2344
+ 1 145
= 2346 13
= 145 5
imp 2347 2348
all 2349
spec 46 170 372
spec 2350 0 2351
spec 2345 5 2352
+ 17 6
= 2354 1
+ 145 5
= 2356 1
= 1 2187
add0 5
law 2359
refl 2109
law 2361
subst 2358 2109 5 2360 2362
subst 2357 5 2109 2363 372
+ 51 13
= 1 2356
+ 51 17
+ 2367 5
= 2368 1
+ 51 18
= 2370 193
= 25 42
spec 15 5 372
spec 2372 1 2373
refl 2137
law 2375
subst 2371 8 13 2374 2376
+ 2367 1
+ 51 25
= 2378 2379
spec 2139 5 2140
spec 2380 1 2381
subst 2369 2137 2365 2377 2382
= 2356 13
= 145 1
spec 2372 51 2373
+ 17 51
= 1 2387
= 2387 1
s 2187
= 2390 170
refl 2110
law 2392
subst 2391 2109 5 2360 2393
addS 5 0
law 2395
subst 2389 2110 6 2394 2396
refl 2105
law 2398
subst 2388 2105 6 2397 2399
subst 2385 2105 563 2386 2400
refl 7
law 2402
subst 2384 6 563 2401 2403
subst 2357 2136 2365 2383 2404
subst 2366 7 2365 2405 2403
+ 5 193
+ 17 563
= 2408 1
+ 17 193
= 2410 2379
+ 98 8
+ 5 99
= 2412 2413
all 2414
spec 34 5 372
spec 2415 51 2416
spec 2411 1 2417
subst 2409 2137 2365 2377 2418
= 2354 25
refl 2340
law 2421
subst 2420 170 193 2123 2422
subst 2355 2407 2365 2419 2423
subst 2355 2365 7 2406 2424
subst 2355 7 2109 2364 2425
mp 2341 2353 2426
mp 2291 2339 2427
mp 80 372 2428
intro 2429
gen 2430
mp 156 372 2431
intro 2432
dne 2433
intro 2434
gen 2435
mp 159 2337 2436
intro 2437
spec 1409 1 372
+ 230 5
= 2440 170
= 1 121
refl 25
law 2443
subst 2442 25 5 372 2444
subst 2066 5 25 2445 2068
= 2440 1
+ 51 42
s 25
s 121
= 1 2450
= 2450 1
+ 42 51
+ 5 98
+ 2454 51
= 2455 1
+ 1 2367
= 2407 2137
spec 34 1 372
spec 33 51 2459
spec 2458 17 2460
+ 1 2387
+ 5 2146
= 2463 8
= 99 2070
spec 15 17 372
spec 2465 51 2466
refl 2462
law 2468
subst 2464 2387 2367 2467 2469
+ 2454 1
= 2471 2413
spec 23 1 372
spec 22 17 2473
spec 2472 51 2474
subst 2456 2462 2457 2470 2475
subst 2456 2457 2448 2461 2476
s 42
= 1 2455
+ 42 0
s 2480
+ 2454 0
s 2482
= 2483 170
add0 42
law 2485
refl 2481
law 2487
subst 2484 2480 42 2486 2488
addS 42 0
law 2490
subst 2456 2481 2478 2489 2491
refl 2453
law 2493
subst 2479 2453 2478 2492 2494
= 2450 170
spec 2465 1 2466
refl 2449
law 2498
subst 2496 25 42 2497 2499
subst 2452 2478 2453 2495 2500
subst 2452 2453 2448 2477 2501
subst 2451 2449 2448 2502 2499
+ 2129 5
= 2504 1
+ 51 121
= 2506 193
refl 2379
law 2508
subst 2507 25 42 2497 2509
= 2130 2079
spec 2139 17 2140
spec 2511 1 2512
subst 2505 2379 2448 2510 2513
= 2440 13
= 230 1
= 1 2146
= 2146 1
= 2152 170
refl 2390
law 2520
subst 2519 2187 17 2189 2521
addS 17 0
law 2523
subst 2518 2390 145 2522 2524
refl 2387
law 2526
subst 2517 2387 145 2525 2527
subst 2516 2387 2367 2467 2528
refl 146
law 2530
subst 2515 145 2367 2529 2531
subst 2447 2378 2448 2514 2532
subst 2447 2448 2449 2503 2533
subst 2441 25 5 2446 2534
mp 147 2439 2535
intro 2536
mp 1411 372 2537
intro 2538
gen 2539
mp 93 372 2540
intro 2541
dne 2542
intro 2543
gen 2544
gen 2545
mp 153 2438 2546
intro 2547
= 1203 132
imp 2549 80
all 2550
imp 2551 80
* 465 113
+ 2553 1
= 2554 1202
imp 2555 80
all 2556
imp 2557 80
* 5 98
+ 2559 832
+ 1202 2560
= 2561 132
spec 2556 2560 372
* 17 113
+ 2564 61
+ 2553 2565
= 2566 572
+ 209 5
+ 465 17
= 1 2569
refl 2568
law 2571
subst 2570 2568 113 372 2572
subst 1541 113 2568 2573 1543
* 2569 5
+ 2564 2575
+ 2553 2576
* 2569 1
= 2577 2578
= 1 2080
refl 99
law 2581
subst 2580 99 17 372 2582
subst 346 17 99 2583 792
= 2577 1
* 98 209
+ 2559 2586
+ 1604 2587
+ 61 2588
* 2568 99
* 2569 2080
= 1 2591
= 2591 1
+ 5 209
* 2594 2070
+ 17 465
+ 5 113
* 2596 2597
= 2598 1
+ 61 2559
+ 1604 2586
+ 2600 2601
* 5 17
+ 2603 2564
* 5 465
* 113 465
+ 2605 2606
+ 2604 2607
= 2608 1
+ 2559 2601
+ 61 2610
+ 2564 2607
+ 2603 2612
+ 2603 1
= 2613 2614
+ 2605 1
+ 2564 2616
+ 2564 1
+ 2605 2618
= 2617 2619
+ 2586 8
+ 2586 1
+ 5 2622
= 2621 2623
all 2624
spec 34 2559 372
spec 2625 1604 2626
spec 2620 2586 2627
refl 2611
law 2629
subst 2615 2610 2588 2628 2630
+ 2604 1
+ 2603 2618
= 2632 2633
* 17 98
+ 2635 5
+ 2636 1
+ 2635 8
= 2637 2638
all 2639
spec 23 61 372
spec 2640 2559 2641
spec 2634 2601 2642
subst 2609 2611 2589 2631 2643
* 5 2070
* 209 2070
+ 2645 2646
* 17 2597
* 465 2597
+ 2648 2649
= 2650 1
+ 2600 2646
+ 2604 2649
= 2653 2632
= 2649 1
* 209 1
+ 2656 1202
+ 899 2553
= 2658 1
+ 1604 1202
+ 2605 2553
= 2661 2616
* 465 1
* 1 465
= 2663 2664
spec 63 209 372
spec 2665 98 2666
refl 2660
law 2668
subst 2662 1202 2586 2667 2669
+ 1 2553
= 2658 2671
spec 2665 1 2666
refl 2657
law 2674
subst 2672 2656 1604 2673 2675
subst 2659 2660 2601 2670 2676
* 465 8
+ 899 2663
= 2678 2679
* 884 8
* 884 1
+ 927 2682
= 2681 2683
all 2684
spec 71 209 372
spec 2685 1 2686
spec 2680 98 2687
subst 2655 2657 2601 2677 2688
refl 2652
law 2690
subst 2654 2646 2601 2689 2691
+ 1 2649
= 2650 2693
= 2648 1
+ 56 2559
+ 66 2564
+ 1 2564
= 2697 2698
* 1 17
= 67 2700
spec 63 5 372
spec 2701 1 2702
refl 2696
law 2704
subst 2699 56 61 2703 2705
* 98 8
+ 134 333
= 2707 2708
all 2709
spec 71 5 372
spec 2710 1 2711
spec 69 98 2712
subst 2695 2696 2600 2706 2713
refl 2647
law 2715
subst 2694 2645 2600 2714 2716
subst 2651 2652 2602 2692 2717
* 2596 1
+ 67 2663
= 2719 2720
* 121 1
+ 333 56
= 2722 2723
all 2724
spec 77 5 372
spec 2725 209 2726
spec 2721 2070 2727
subst 2599 2647 2602 2718 2728
subst 2599 2602 2589 2644 2729
* 2594 99
* 2596 2080
= 2732 2719
refl 2731
law 2734
subst 2733 99 2070 2085 2735
* 1 2080
= 2591 2737
+ 1 465
= 1395 2739
spec 15 209 372
spec 2740 5 2741
refl 2590
law 2743
subst 2738 2568 2594 2742 2744
subst 2593 2731 2595 2736 2745
subst 2593 2595 2589 2730 2746
subst 2592 2590 2589 2747 2744
+ 1604 2559
+ 61 2749
+ 2586 2750
+ 2605 2564
+ 2603 2752
+ 2606 2753
= 2754 1
+ 2586 2749
+ 61 2756
+ 2606 2752
+ 2603 2758
= 2759 2614
= 2758 1
+ 2586 2559
+ 1604 2762
+ 2606 2564
+ 2605 2764
= 2765 2616
+ 2606 1
+ 1 2606
= 2767 2768
spec 15 2586 372
spec 2769 2559 2770
refl 2763
law 2772
subst 2766 2762 2587 2771 2773
+ 2606 2616
+ 2605 2767
= 2775 2776
* 209 884
+ 2778 8
+ 2778 1
+ 5 2780
= 2779 2781
all 2782
spec 34 2586 372
spec 2783 1604 2784
spec 2777 2559 2785
subst 2761 2763 2588 2774 2786
refl 2757
law 2788
subst 2760 2756 2588 2787 2789
+ 2606 2614
+ 2603 2767
= 2791 2792
spec 2783 61 2784
spec 2793 2749 2794
subst 2755 2757 2589 2790 2795
* 2568 1
+ 2559 2797
+ 2586 2798
+ 2606 2576
= 2800 2767
= 2576 1
+ 61 1604
+ 2559 2803
+ 2603 2605
+ 2564 2805
= 2806 1
+ 2559 1604
+ 61 2808
+ 2564 2605
+ 2603 2810
= 2811 2614
= 2618 2698
spec 15 2559 372
spec 2813 1604 2814
refl 2809
law 2816
subst 2812 2808 2749 2815 2817
+ 2564 2614
= 2819 2633
spec 2625 61 2626
spec 2820 1604 2821
subst 2807 2809 2750 2818 2822
= 2576 2618
= 2575 1
* 2594 1
* 2596 5
= 2827 1
+ 56 2656
+ 66 899
= 2830 1
+ 61 2656
+ 2603 899
= 2833 2614
refl 2832
law 2835
subst 2834 2656 1604 2673 2836
+ 1 899
= 2830 2838
refl 2829
law 2840
subst 2839 56 61 2703 2841
subst 2831 2832 2803 2837 2842
spec 2721 1 2727
subst 2828 2829 2803 2843 2844
= 2575 61
refl 2797
law 2847
subst 2846 2568 2594 2742 2848
subst 2825 2826 2803 2845 2849
refl 2798
law 2851
subst 2824 2797 2803 2850 2852
subst 2802 2804 2750 2823 2853
refl 2799
law 2855
subst 2801 2798 2750 2854 2856
+ 1 2576
= 2577 2858
+ 1202 2798
refl 2860
law 2861
subst 2859 1202 2586 2667 2862
subst 2585 2799 2751 2857 2863
subst 2585 2751 2589 2796 2864
subst 2585 2589 2590 2748 2865
subst 2579 99 17 2584 2866
subst 2567 2568 113 2574 2867
mp 2562 2563 2868
intro 2869
mp 2558 372 2870
intro 2871
gen 2872
mp 102 372 2873
intro 2874
dne 2875
mp 2552 372 2876
intro 2877
gen 2878
mp 117 372 2879
intro 2880
dne 2881
intro 2882
intro 2883
gen 2884
gen 2885
gen 2886
gen 2887
mp 144 2548 2888
intro 2889
+ 209 98
+ 2891 1
= 2892 119
imp 2893 80
all 2894
imp 2895 80
+ 465 113
+ 2897 1
= 2898 2891
imp 2899 80
all 2900
imp 2901 80
+ 2891 8
= 2903 119
spec 2900 8 372
+ 2897 18
= 2906 2070
+ 2569 1
= 2906 2908
= 2906 1
+ 98 209
+ 5 2911
+ 1 2912
+ 2568 99
+ 2569 2080
= 1 2915
= 2915 1
+ 2594 2070
+ 2596 2597
= 2919 1
+ 1 2911
+ 5 2921
spec 2415 1 2416
spec 32 2911 2923
+ 209 2070
+ 5 2925
+ 465 2597
+ 17 2927
= 2928 25
= 2927 1
+ 1 2891
+ 5 2897
= 2932 8
spec 2740 98 2741
refl 2931
law 2935
subst 2933 2891 2911 2934 2936
+ 465 8
+ 5 1395
= 2938 2939
+ 884 8
+ 884 1
+ 5 2942
= 2941 2943
all 2944
spec 34 209 372
spec 2945 1 2946
spec 2940 98 2947
subst 2930 2931 2921 2937 2948
refl 2926
law 2950
subst 2929 2925 2921 2949 2951
+ 2596 1
+ 17 1395
= 2953 2954
+ 121 1
= 2956 2412
all 2957
spec 23 5 372
spec 2958 209 2959
spec 2955 2070 2960
subst 2920 2926 2922 2952 2961
subst 2920 2922 2913 2924 2962
+ 2594 99
+ 2596 2080
= 2965 2953
refl 2964
law 2967
subst 2966 99 2070 2085 2968
+ 1 2080
= 2915 2970
refl 2914
law 2972
subst 2971 2568 2594 2742 2973
subst 2917 2964 2918 2969 2974
subst 2917 2918 2913 2963 2975
subst 2916 2914 2913 2976 2973
+ 2911 13
+ 113 465
+ 5 17
+ 2979 2980
= 2981 1
+ 1 2594
+ 98 2983
+ 5 2596
+ 113 2985
= 2986 1
+ 98 2594
+ 1 2988
+ 113 2596
+ 5 2990
= 2991 8
+ 113 25
+ 17 114
= 2993 2994
spec 2095 5 2096
spec 2995 209 2996
refl 2989
law 2998
subst 2992 2988 2912 2997 2999
+ 113 8
+ 5 114
= 3001 3002
spec 2095 1 2096
spec 3003 2594 3004
subst 2987 2989 2913 3000 3005
+ 209 13
+ 98 3007
+ 465 2980
+ 113 3009
= 3010 114
= 3009 1
+ 1 2568
+ 5 2569
= 3014 8
refl 3013
law 3016
subst 3015 2568 2594 2742 3017
spec 2940 5 2947
subst 3012 3013 2983 3018 3019
refl 3008
law 3021
subst 3011 3007 2983 3020 3022
+ 2979 1
+ 113 1395
= 3024 3025
+ 2568 1
= 3027 2092
all 3028
spec 23 98 372
spec 3029 209 3030
spec 3026 13 3031
subst 2982 3008 2984 3023 3032
subst 2982 2984 2913 3006 3033
+ 2911 8
+ 2979 18
= 3036 3024
refl 3035
law 3038
subst 3037 8 13 2374 3039
+ 1 18
= 2906 3041
refl 2903
law 3043
subst 3042 2891 2911 2934 3044
subst 2910 3035 2978 3040 3045
subst 2910 2978 2913 3034 3046
subst 2910 2913 2914 2977 3047
subst 2909 99 17 2584 3048
subst 2907 2568 113 2574 3049
mp 2904 2905 3050
intro 3051
mp 2902 372 3052
intro 3053
gen 3054
mp 102 372 3055
intro 3056
dne 3057
mp 2896 372 3058
intro 3059
gen 3060
mp 117 372 3061
intro 3062
dne 3063
intro 3064
intro 3065
gen 3066
gen 3067
gen 3068
gen 3069
mp 131 2890 3070
intro 3071
= 114 17
imp 3073 80
all 3074
imp 3075 80
= 3001 17
spec 1392 8 372
+ 209 18
= 3079 1
= 3079 13
= 1 113
+ 209 17
= 1 3083
refl 2080
law 3085
subst 3084 2080 98 372 3086
refl 98
law 3088
subst 3082 98 2080 3087 3089
+ 1 2597
+ 2080 1
+ 3083 5
= 1 3093
= 3093 1
+ 2597 1
+ 17 209
+ 3097 5
= 3098 1
+ 5 1528
spec 32 113 2923
+ 17 2568
= 3102 25
= 1390 1531
spec 15 113 372
spec 3104 1 3105
refl 3002
law 3107
subst 3103 114 1528 3106 3108
+ 3097 1
+ 17 1390
= 3110 3111
spec 2958 113 2959
spec 3112 1 3113
subst 3099 3002 3100 3109 3114
subst 3099 3100 3091 3101 3115
= 3093 13
spec 3104 5 3105
refl 3092
law 3119
subst 3117 2080 2597 3118 3120
subst 3095 3096 3091 3116 3121
subst 3094 3092 3091 3122 3120
+ 113 13
+ 209 2980
= 3125 1
+ 5 3083
= 3127 8
refl 2970
law 3129
subst 3128 2080 2597 3118 3130
all 2940
spec 34 113 372
spec 3132 1 3133
spec 2094 5 3134
subst 3126 2970 3091 3131 3135
= 3079 1390
refl 3001
law 3138
subst 3137 8 13 2374 3139
subst 3080 3124 3091 3136 3140
subst 3080 3091 3092 3123 3141
subst 3081 2080 98 3090 3142
subst 3080 99 17 2584 3143
mp 3077 3078 3144
intro 3145
mp 1394 372 3146
intro 3147
gen 3148
mp 102 372 3149
intro 3150
dne 3151
mp 3076 372 3152
intro 3153
gen 3154
mp 102 372 3155
intro 3156
dne 3157
intro 3158
intro 3159
gen 3160
gen 3161
gen 3162
mp 112 3072 3163
intro 3164
= 2109 1
spec 92 0 372
= 2187 1
subst 3168 5 1 372 2360
mp 3166 3167 3169
intro 3170
intro 3171
gen 3172
gen 3173
mp 97 3165 3174
intro 3175
spec 86 1 372
spec 3 1 372
mp 3 3177 3178
intro 3179
gen 3180
mp 89 3176 3181
intro 3182
= 598 1
spec 81 0 372
mp 3184 3185 2113
intro 3186
gen 3187
mp 84 3183 3188
intro 3189
+ 98 17
* 3191 5
= 3192 1
* 1 18
* 5 3191
= 3195 1
+ 2700 61
+ 2559 2603
= 3198 1
+ 67 61
+ 134 2603
= 3201 290
spec 63 1 372
spec 62 5 3203
refl 3200
law 3205
subst 3202 61 56 3204 3206
+ 1 2603
= 3198 3208
spec 62 17 3203
refl 3197
law 3211
subst 3209 2700 67 3210 3212
subst 3199 3200 74 3207 3213
* 5 99
+ 2559 56
= 3215 3216
spec 71 1 372
spec 70 17 3218
spec 3217 5 3219
subst 3196 3197 74 3214 3220
* 3191 1
* 1 3191
= 3222 3223
spec 63 18 372
spec 3224 1 3225
subst 3193 3194 74 3221 3226
gen 3227
gen 3228
gen 3229
mp 78 3190 3230
intro 3231
* 17 2340
* 17 170
+ 66 3234
= 3233 3235
imp 69 3236
all 3237
* 5 598
* 5 0
+ 56 3240
= 3239 3241
ind 69
* 17 2109
= 3244 1
= 66 1
+ 56 0
+ 66 0
= 3248 312
* 17 0
= 1 3250
mul0 5
law 3252
refl 3240
law 3254
subst 3251 3240 0 3253 3255
refl 3247
law 3257
subst 3249 0 3240 3256 3258
= 1 3248
add0 56
law 3261
subst 3260 3247 56 3262 3258
subst 3246 3247 3241 3259 3263
= 3244 67
refl 3239
law 3266
subst 3265 598 1 2113 3267
subst 3245 56 3241 3264 3268
mp 3242 3243 3269
* 98 2354
= 3271 1
* 17 9
s 18
* 98 3274
= 3275 1
+ 65 17
* 98 18
+ 3278 98
= 3279 1
+ 68 17
+ 276 134
+ 3282 98
= 3283 1
+ 67 17
+ 66 3285
+ 134 98
+ 276 3287
= 3288 277
* 98 6
= 1 3290
mulS 17 1
law 3292
refl 3234
law 3294
subst 3291 3234 3285 3293 3295
refl 3286
law 3297
subst 3289 3285 3234 3296 3298
+ 3282 1
+ 276 290
= 3300 3301
+ 1187 1
+ 236 8
= 3303 3304
all 3305
spec 23 66 372
spec 3306 67 3307
spec 3302 17 3308
subst 3284 3286 3235 3299 3309
= 3279 2070
refl 3277
law 3312
subst 3311 65 68 372 3313
subst 3280 3281 3235 3310 3314
mulS 17 8
law 3316
subst 3276 3277 3235 3315 3317
= 3271 333
addS 5 1
law 3320
refl 3233
law 3322
subst 3319 2340 9 3321 3323
subst 3272 3273 3235 3318 3324
intro 3325
gen 3326
mp 3238 3270 3327
gen 3328
gen 3329
mp 72 3232 3330
intro 3331
* 5 170
* 170 5
= 3333 3334
imp 62 3335
all 3336
* 1 0
= 3338 48
ind 62
= 3240 1
* 0 5
= 1 3342
spec 49 1 372
refl 48
law 3345
subst 3343 48 0 3344 3346
mul0 1
law 3348
subst 3341 0 48 3347 3349
mp 3339 3340 3350
* 17 6
= 3352 1
+ 56 5
+ 66 17
= 3355 1
+ 61 5
* 6 17
= 1 3358
spec 59 1 372
spec 58 5 3360
refl 3334
law 3362
subst 3359 3334 3357 3361 3363
= 3355 42
refl 3354
law 3366
subst 3365 56 61 372 3367
subst 3356 3357 3334 3364 3368
mulS 5 1
law 3370
subst 3353 3354 3334 3369 3371
intro 3372
gen 3373
mp 3337 3351 3374
gen 3375
mp 64 3332 3376
intro 3377
* 6 170
+ 3333 170
= 3379 3380
imp 58 3381
all 3382
* 170 0
+ 3338 0
= 3384 3385
ind 58
* 6 0
= 3388 1
+ 3240 0
= 1 3390
add0 3338
law 3392
refl 3385
law 3394
subst 3391 3385 3338 3393 3395
= 1 3240
refl 3338
law 3398
subst 3397 3338 0 3349 3399
subst 756 3338 3385 3396 3400
mul0 170
law 3402
subst 3389 0 3385 3401 3403
mp 3386 3387 3404
* 145 6
= 3406 1
+ 55 6
+ 1428 145
= 3409 1
+ 57 6
+ 66 5
+ 3412 145
= 3413 1
+ 57 5
s 3415
+ 3412 17
s 3417
= 3418 1
+ 3354 1
s 3420
+ 3355 5
s 3422
= 3423 1
+ 3354 170
+ 3355 6
= 3426 2342
= 1 3352
refl 3333
law 3429
subst 3428 3333 3354 3371 3430
refl 3425
law 3432
subst 3427 3354 3333 3431 3433
= 1 3426
addS 3354 1
law 3436
subst 3435 3425 3421 3437 3433
subst 3424 3425 3380 3434 3438
= 3418 170
+ 3412 1
+ 312 5
= 3441 3442
+ 276 5
+ 3444 1
+ 277 5
= 3445 3446
all 3447
spec 29 56 372
spec 3448 1 3449
spec 3443 5 3450
refl 3416
law 3452
subst 3440 3415 3420 3451 3453
subst 3419 3421 3380 3439 3454
addS 57 5
law 3456
subst 3414 3416 3380 3455 3457
= 3409 2346
refl 3408
law 3460
subst 3459 55 57 372 3461
subst 3410 3411 3380 3458 3462
mulS 6 1
law 3464
subst 3407 3408 3380 3463 3465
intro 3466
gen 3467
mp 3383 3405 3468
gen 3469
mp 60 3378 3470
intro 3471
* 51 170
= 3473 170
imp 53 3474
all 3475
* 51 0
= 3477 0
ind 53
mul0 51
law 3480
mp 3478 3479 3481
* 51 6
= 3483 1
+ 52 51
* 51 5
+ 3486 51
= 3487 1
+ 52 0
s 3489
+ 3486 0
s 3491
= 3492 1
s 52
s 3486
= 3495 170
refl 3494
law 3497
subst 3496 52 1 372 3498
= 3492 170
add0 52
law 3501
refl 3490
law 3503
subst 3500 3489 52 3502 3504
subst 3493 3494 170 3499 3505
addS 52 0
law 3507
subst 3488 3490 170 3506 3508
mulS 51 1
law 3510
subst 3484 3485 170 3509 3511
intro 3512
gen 3513
mp 3476 3482 3514
mp 54 3472 3515
intro 3516
* 0 170
= 3518 0
imp 49 3519
all 3520
* 0 0
= 3522 0
ind 49
mul0 0
law 3525
mp 3523 3524 3526
* 0 6
= 3528 1
+ 48 0
+ 3342 0
= 3531 1
add0 48
law 3533
subst 3532 48 0 372 3534
mulS 0 1
law 3536
subst 3529 3530 0 3535 3537
intro 3538
gen 3539
mp 3521 3527 3540
mp 50 3517 3541
intro 3542
= 99 25
imp 3544 841
= 114 8
imp 3546 933
all 3547
spec 40 17 372
spec 3548 5 3549
spec 3545 1 3550
= 121 1
= 2454 1
spec 14 5 2103
subst 3553 13 8 3554 372
subst 3552 42 8 3555 2497
mp 36 3551 3556
intro 3557
gen 3558
gen 3559
gen 3560
mp 47 3543 3561
intro 3562
+ 17 170
= 3564 2340
imp 3565 37
imp 38 3566
all 3567
= 2109 598
imp 3569 90
ind 38
subst 3168 598 1 2113 372
subst 253 2109 1 3572 2363
intro 3573
mp 3570 3571 3574
= 2449 9
inj 25 8
law 3577
+ 98 6
= 3579 1
subst 3580 2340 9 3321 372
= 1 3579
addS 17 1
law 3583
refl 3564
law 3585
subst 3582 3564 2449 3584 3586
subst 2452 3564 9 3581 3587
mp 3576 3578 3588
mp 36 372 3589
intro 3590
intro 3591
gen 3592
mp 3568 3575 3593
gen 3594
gen 3595
mp 41 3563 3596
intro 3597
+ 98 18
= 3599 1
+ 3191 5
= 3601 1
+ 2980 1
+ 17 98
+ 3604 1
+ 17 99
= 3605 3606
spec 2958 17 2959
spec 3607 1 3608
= 3601 13
spec 2465 5 2466
refl 19
law 3612
subst 3610 18 2980 3611 3613
subst 3602 3603 31 3609 3614
= 1 3601
+ 3191 1
+ 98 25
= 3617 3618
= 3092 3001
all 3620
spec 23 17 372
spec 3621 5 3622
spec 3619 1 3623
subst 3616 19 20 3624 3613
subst 3600 19 31 3615 3625
gen 3626
gen 3627
gen 3628
mp 35 3598 3629
intro 3630
+ 17 13
+ 121 17
= 1 3633
spec 3621 1 3622
spec 2957 5 3635
refl 26
law 3637
subst 3634 26 3632 3636 3638
= 3599 99
refl 20
law 3641
subst 3640 8 13 2374 3642
subst 3600 3632 26 3639 3643
subst 3602 20 26 3644 3624
gen 3645
gen 3646
gen 3647
mp 30 3631 3648
intro 3649
+ 18 170
+ 17 2340
= 3651 3652
imp 21 3653
all 3654
+ 8 0
+ 5 598
= 3656 3657
ind 21
+ 18 0
= 3660 1
= 18 25
= 1 2109
refl 598
law 3664
subst 3663 598 1 2113 3665
refl 8
law 3667
subst 3662 1 598 3666 3668
add0 8
law 3670
subst 3661 8 3657 3669 3671
mp 3658 3659 3672
+ 3191 6
= 3674 1
s 19
s 3601
= 3677 1
s 20
s 3599
= 3680 1
+ 17 9
+ 98 3274
= 3683 99
= 1 2354
subst 3685 2340 9 3321 2422
refl 3682
law 3687
subst 3684 9 2340 3686 3688
= 1 3683
addS 17 8
law 3691
subst 3690 3682 3679 3692 3688
subst 3681 3682 3652 3689 3693
= 3677 170
refl 3676
law 3696
subst 3695 19 20 372 3697
subst 3678 3679 3652 3694 3698
addS 18 1
law 3700
subst 3675 3676 3652 3699 3701
intro 3702
gen 3703
mp 3655 3673 3704
gen 3705
gen 3706
mp 24 3650 3707
intro 3708
+ 170 5
= 2340 3710
imp 14 3711
all 3712
= 598 2
ind 14
+ 0 5
= 1 3716
refl 2
law 3718
subst 3717 2 1 3178 3719
subst 3166 1 2 3720 2113
mp 3714 3715 3721
= 3274 1
s 13
+ 6 17
= 1 3725
spec 11 1 372
spec 10 5 3727
refl 3710
law 3729
subst 3726 3710 3724 3728 3730
= 3274 170
refl 9
law 3733
subst 3732 8 13 372 3734
subst 3723 3724 3710 3731 3735
subst 2355 9 3710 3736 3321
intro 3737
gen 3738
mp 3713 3722 3739
gen 3740
mp 16 3709 3741
intro 3742
+ 6 170
s 2340
= 3744 3745
imp 10 3746
all 3747
+ 170 0
= 3749 2108
ind 10
+ 6 0
= 3752 1
subst 2293 1 598 3666 2316
add0 170
law 3755
subst 3753 170 2108 3754 3756
mp 3750 3751 3757
+ 145 6
= 3759 1
s 7
s 2356
= 3762 1
s 9
s 3274
= 3765 170
refl 3764
law 3767
subst 3766 9 2340 3686 3768
= 3762 170
refl 3761
law 3771
subst 3770 7 9 372 3772
subst 3763 3764 3745 3769 3773
addS 6 1
law 3775
subst 3760 3761 3745 3774 3776
intro 3777
gen 3778
mp 3748 3758 3779
gen 3780
mp 12 3743 3781
intro 3782
+ 0 170
= 3784 170
imp 3 3785
all 3786
+ 0 0
= 3788 0
ind 3
add0 0
law 3791
mp 3789 3790 3792
+ 0 6
= 3794 1
s 2
s 3716
= 3797 170
refl 3796
law 3799
subst 3798 2 1 372 3800
addS 0 1
law 3802
subst 3795 3796 170 3801 3803
intro 3804
gen 3805
mp 3787 3793 3806
mp 4 3783 3807"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = ((Nat.succ (Nat.succ 0)) * n0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((n1 = n0) → ((n2 = 0) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((n1 = n0) ∧ (n2 = 0))))))) :=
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
