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
+ 5 2
v n5
= 155 156
imp 157 10
all 158
imp 159 10
+ 83 2
= 161 141
imp 162 10
all 163
imp 164 10
+ 146 82
= 0 166
imp 167 10
all 168
imp 169 10
imp 170 10
imp 165 171
imp 172 10
+ 156 2
v n9
= 174 175
imp 176 10
all 177
imp 178 10
+ 4 0
= 180 40
s 156
v n11
* 182 183
s 184
= 3 185
imp 186 10
all 187
imp 188 10
v n12
* 2 185
+ 191 0
= 190 192
imp 193 10
all 194
imp 195 10
imp 196 10
imp 189 197
imp 198 10
* 5 183
s 200
= 25 201
imp 202 10
all 203
imp 204 10
* 2 201
+ 206 14
= 190 207
imp 208 10
all 209
imp 210 10
imp 211 10
imp 205 212
imp 213 10
* 182 33
s 215
= 32 216
imp 217 10
all 218
imp 219 10
* 2 216
+ 221 6
= 40 222
imp 223 10
all 224
imp 225 10
imp 226 10
imp 220 227
imp 228 10
* 0 14
+ 6 230
s 231
+ 232 2
s 182
* 234 33
s 235
= 233 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 231
= 40 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 229 249
imp 214 250
imp 199 251
imp 181 252
imp 179 253
all 254
all 255
all 256
all 257
all 258
s 5
* 260 14
s 261
= 32 262
imp 263 10
all 264
imp 265 10
* 2 262
+ 267 6
= 0 268
imp 269 10
all 270
imp 271 10
imp 272 10
imp 266 273
imp 274 10
* 260 26
s 276
= 32 277
imp 278 10
all 279
imp 280 10
* 2 277
+ 282 6
= 33 283
imp 284 10
all 285
imp 286 10
imp 287 10
imp 281 288
imp 289 10
imp 275 290
imp 259 291
imp 173 292
imp 160 293
all 294
all 295
all 296
all 297
= 32 14
imp 299 10
all 300
imp 301 10
imp 275 10
imp 259 303
imp 304 10
imp 305 10
imp 173 306
imp 307 10
imp 308 10
all 309
imp 310 10
imp 311 10
all 312
imp 313 10
imp 314 10
all 315
imp 316 10
imp 302 317
all 318
+ 0 2
= 320 4
imp 321 10
all 322
imp 323 10
= 320 156
imp 325 10
all 326
imp 327 10
* 1 26
s 329
= 25 330
imp 331 10
all 332
imp 333 10
* 2 330
+ 335 14
= 33 336
imp 337 10
all 338
imp 339 10
imp 340 10
imp 334 341
imp 342 10
* 84 0
s 344
+ 345 2
= 346 0
imp 347 10
all 348
imp 349 10
= 2 82
imp 350 351
= 320 344
imp 353 10
all 354
imp 355 10
+ 26 0
* 84 26
= 357 358
* 84 183
= 25 360
imp 361 10
all 362
imp 363 10
imp 364 120
all 365
all 366
+ 182 2
* 84 175
s 369
* 370 6
s 371
= 368 372
imp 373 10
all 374
imp 375 10
* 2 372
+ 377 156
= 14 378
imp 379 10
all 380
imp 381 10
imp 382 10
imp 376 383
imp 384 10
imp 385 10
imp 367 386
imp 387 10
imp 388 10
imp 100 389
imp 390 10
imp 391 10
all 392
imp 393 10
imp 394 10
all 395
imp 396 10
= 25 183
imp 398 10
all 399
imp 400 10
imp 401 120
all 402
all 403
s 175
* 405 6
s 406
= 155 407
imp 408 10
all 409
imp 410 10
* 2 407
+ 412 4
= 14 413
imp 414 10
all 415
imp 416 10
imp 417 10
imp 411 418
imp 419 10
imp 420 10
imp 404 421
imp 422 10
imp 423 10
imp 100 424
imp 425 10
imp 426 10
all 427
imp 428 10
imp 429 10
all 430
imp 431 10
= 25 40
imp 433 10
all 434
imp 435 10
imp 436 120
all 437
all 438
s 26
* 440 6
s 441
= 3 442
imp 443 10
all 444
imp 445 10
* 2 442
+ 447 0
= 14 448
imp 449 10
all 450
imp 451 10
imp 452 10
imp 446 453
imp 454 10
imp 455 10
imp 439 456
imp 457 10
imp 458 10
imp 100 459
imp 460 10
imp 461 10
all 462
imp 463 10
imp 464 10
all 465
imp 466 10
* 6 2
* 468 4
= 469 14
imp 470 10
imp 467 471
imp 472 10
imp 473 10
imp 432 474
imp 475 10
imp 476 10
imp 397 477
imp 478 10
imp 479 10
imp 359 480
imp 481 10
imp 482 10
all 483
imp 484 10
imp 485 10
all 486
imp 487 10
imp 488 10
all 489
imp 490 10
imp 491 10
all 492
imp 493 10
imp 356 494
imp 495 10
imp 352 496
imp 497 10
= 101 2
imp 498 499
imp 343 500
imp 328 501
imp 324 502
all 503
all 504
all 505
all 506
imp 319 507
imp 298 508
imp 154 509
all 510
all 511
all 512
* 1 14
= 514 6
= 1 82
imp 516 351
= 161 5
imp 518 10
all 519
imp 520 10
= 32 182
imp 522 10
all 523
imp 524 10
+ 7 2
= 526 14
imp 527 10
imp 525 528
imp 529 10
imp 530 10
all 531
imp 532 10
imp 521 533
imp 534 10
imp 517 535
imp 536 10
= 14 2
imp 537 538
imp 515 539
all 540
all 541
all 542
all 543
imp 544 10
imp 513 545
imp 546 10
imp 547 10
imp 139 548
imp 549 10
imp 550 10
imp 81 551
imp 552 10"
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
imp 186 89
imp 890 204
all 891
all 892
= 680 735
imp 894 89
all 895
imp 896 89
+ 740 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 775 906
imp 907 89
imp 908 89
imp 748 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 680 857
imp 921 89
all 922
imp 923 89
+ 862 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 851 933
imp 934 89
imp 935 89
imp 748 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 534
imp 945 89
all 946
imp 947 89
imp 948 772
all 949
all 950
* 578 5
s 952
= 680 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 748 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 843 244
all 990
all 991
= 577 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 748 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 534
+ 1022 1
= 1023 527
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 527 1
= 1030 534
imp 1031 89
all 1032
imp 1033 89
+ 794 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 772
all 1043
all 1044
+ 578 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 379
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 748 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 772
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 577 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 748 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 705
imp 1113 89
all 1114
imp 1115 89
imp 1116 772
all 1117
all 1118
* 844 5
s 1120
= 680 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 748 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 705
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 379 112
= 1177 527
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 772
all 1184
all 1185
s 794
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 379
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 748 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 772
all 1219
all 1220
s 705
* 1222 5
s 1223
= 577 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 748 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 680 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 390 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 577 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 527 112
= 1312 534
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 772
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 379
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 748 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 577 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 748 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 379
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1251 1176
imp 1146 1434
imp 1249 1435
imp 1214 1436
imp 1178 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
= 7 0
imp 1446 89
all 1447
imp 1448 89
= 51 0
imp 1449 1450
+ 0 112
= 1452 127
= 169 794
imp 1454 89
all 1455
imp 1456 89
imp 1457 772
all 1458
all 1459
* 1022 5
s 1461
= 1046 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 379
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1466 1473
imp 1474 89
imp 1475 89
imp 1460 1476
imp 1477 89
imp 1478 89
imp 748 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
= 577 735
imp 1488 89
all 1489
imp 1490 89
+ 740 127
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 775 1500
imp 1501 89
imp 1502 89
imp 748 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
* 59 51
= 1512 17
imp 1513 89
imp 1146 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1487 1520
imp 1521 89
imp 1522 89
imp 1453 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 97 1537
imp 1538 89
imp 1451 1539
imp 1540 89
all 1541
* 732 0
s 1543
+ 1544 1
= 1545 0
imp 1546 89
all 1547
imp 1548 89
imp 1549 191
= 2 1543
imp 1551 89
all 1552
imp 1553 89
= 1452 1543
= 169 1543
imp 1556 89
all 1557
imp 1558 89
imp 1559 772
all 1560
all 1561
* 1544 5
s 1563
= 1046 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 379
= 17 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
imp 1577 89
imp 1562 1578
imp 1579 89
imp 1580 89
imp 748 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1511 1272
imp 1590 89
imp 1591 89
imp 1589 1592
imp 1593 89
imp 1594 89
imp 1555 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1554 1609
imp 1610 89
imp 1550 1611
imp 1612 89
imp 1613 918
all 1614
= 0 0
imp 186 1616
+ 127 112
= 1618 379
= 1046 1224
imp 1620 89
all 1621
imp 1622 89
+ 1229 379
= 17 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1630 89
imp 1631 89
imp 1221 1632
imp 1633 89
imp 1634 89
imp 748 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
= 577 1462
imp 1644 89
all 1645
imp 1646 89
+ 1467 127
= 17 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1654 89
imp 1655 89
imp 1460 1656
imp 1657 89
imp 1658 89
imp 748 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
* 59 0
= 1668 17
imp 1669 89
imp 1146 1670
imp 1671 89
imp 1672 89
imp 1667 1673
imp 1674 89
imp 1675 89
imp 1643 1676
imp 1677 89
imp 1678 89
imp 1619 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 204 1693
imp 1694 89
imp 1617 1695
imp 1696 89
imp 186 1697
all 1698
all 1699
+ 298 17
= 1701 127
= 1046 127
imp 1703 89
all 1704
imp 1705 89
imp 1706 1306
= 128 379
imp 1708 89
all 1709
imp 1710 89
+ 534 112
= 1712 705
= 169 1047
imp 1714 89
all 1715
imp 1716 89
imp 1717 772
all 1718
all 1719
s 1179
* 1721 5
s 1722
= 1046 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 379
= 17 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
imp 1736 89
imp 1720 1737
imp 1738 89
imp 1739 89
imp 748 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
= 577 1323
imp 1749 89
all 1750
imp 1751 89
+ 1328 127
= 17 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1752 1758
imp 1759 89
imp 1760 89
imp 1320 1761
imp 1762 89
imp 1763 89
imp 748 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 1378
imp 1773 89
imp 1774 89
imp 1748 1775
imp 1776 89
imp 1777 89
imp 1713 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1711 1792
imp 1793 89
imp 1707 1794
imp 1795 89
= 1046 576
imp 1797 89
all 1798
imp 1799 89
imp 1800 191
= 577 379
imp 1802 89
all 1803
imp 1804 89
+ 1022 112
= 1806 705
= 169 1085
imp 1808 89
all 1809
imp 1810 89
imp 1811 772
all 1812
all 1813
s 1321
* 1815 5
s 1816
= 577 1817
imp 1818 89
all 1819
imp 1820 89
* 1 1817
+ 1822 127
= 17 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
imp 1830 89
imp 1814 1831
imp 1832 89
imp 1833 89
imp 748 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 1272
imp 1843 89
imp 1844 89
imp 1748 1845
imp 1846 89
imp 1847 89
imp 1807 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1805 1862
imp 1863 89
imp 1801 1864
imp 1865 89
s 578
+ 1867 1
= 1868 576
imp 1869 89
all 1870
imp 1871 89
imp 1872 216
= 1806 1222
= 169 1048
imp 1875 89
all 1876
imp 1877 89
imp 1878 772
all 1879
all 1880
s 1721
* 1882 5
s 1883
= 1046 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 379
= 17 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
imp 1897 89
imp 1881 1898
imp 1899 89
imp 1900 89
imp 748 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
+ 379 127
* 59 1910
= 1911 17
imp 1912 89
imp 1146 1913
imp 1914 89
imp 1915 89
imp 1842 1916
imp 1917 89
imp 1918 89
imp 1909 1919
imp 1920 89
imp 1921 89
imp 1874 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 582 1936
imp 1937 89
imp 1873 1938
imp 1939 89
imp 1866 1940
imp 1796 1941
imp 1702 1942
all 1943
all 1944
all 1945
all 1946
all 1947
imp 180 1450
= 1618 127
imp 1667 1517
imp 1951 89
imp 1952 89
imp 1487 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 92 1970
imp 1971 89
imp 1949 1972
imp 1973 89
all 1974
= 577 298
imp 1976 89
all 1977
imp 1978 89
imp 1979 191
= 680 127
imp 1981 89
all 1982
imp 1983 89
+ 844 112
= 1985 534
= 169 1721
imp 1987 89
all 1988
imp 1989 89
imp 1990 772
all 1991
all 1992
s 1187
* 1994 5
s 1995
= 577 1996
imp 1997 89
all 1998
imp 1999 89
* 1 1996
+ 2001 127
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2000 2007
imp 2008 89
imp 2009 89
imp 1993 2010
imp 2011 89
imp 2012 89
imp 748 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 1272
imp 2022 89
imp 2023 89
imp 1348 2024
imp 2025 89
imp 2026 89
imp 1986 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1984 2041
imp 2042 89
imp 1980 2043
imp 2044 89
+ 855 1
= 2046 298
imp 2047 89
all 2048
imp 2049 89
imp 2050 216
= 680 576
imp 2052 89
all 2053
imp 2054 89
= 1985 1022
= 1046 1817
imp 2057 89
all 2058
imp 2059 89
+ 1822 379
= 17 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2060 2066
imp 2067 89
imp 2068 89
imp 1814 2069
imp 2070 89
imp 2071 89
imp 748 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2021 1916
imp 2081 89
imp 2082 89
imp 2080 2083
imp 2084 89
imp 2085 89
imp 2056 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2055 2100
imp 2101 89
imp 2051 2102
imp 2103 89
imp 2045 2104
imp 1402 2105
all 2106
all 2107
all 2108
all 2109
imp 1296 89
all 2111
imp 2112 89
all 2113
all 2114
* 732 17
s 2116
+ 2117 1
= 2118 17
imp 2119 89
all 2120
imp 2121 89
imp 2122 191
= 25 2116
imp 2124 89
all 2125
imp 2126 89
* 732 379
= 1177 2128
* 732 1036
= 169 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 772
all 2135
all 2136
* 732 705
s 2138
* 2139 5
s 2140
= 1046 2141
imp 2142 89
all 2143
imp 2144 89
* 1 2141
+ 2146 379
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2145 2152
imp 2153 89
imp 2154 89
imp 2137 2155
imp 2156 89
imp 2157 89
imp 748 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 1275
imp 2167 89
imp 2168 89
imp 2129 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2127 2183
imp 2184 89
imp 2123 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
all 2190
* 732 112
s 2192
+ 2193 1
= 2194 112
imp 2195 89
all 2196
imp 2197 89
imp 2198 1306
= 113 2192
imp 2200 89
all 2201
imp 2202 89
* 732 527
= 1312 2204
* 732 1179
= 169 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 772
all 2211
all 2212
* 732 794
s 2214
* 2215 5
s 2216
= 1046 2217
imp 2218 89
all 2219
imp 2220 89
* 1 2217
+ 2222 379
= 17 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2221 2228
imp 2229 89
imp 2230 89
imp 2213 2231
imp 2232 89
imp 2233 89
imp 748 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 1381
imp 2243 89
imp 2244 89
imp 2205 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2203 2259
imp 2260 89
imp 2199 2261
imp 2262 89
imp 2198 191
imp 2242 1406
imp 2265 89
imp 2266 89
imp 2205 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2203 2281
imp 2282 89
imp 2264 2283
imp 2284 89
imp 2285 104
imp 2263 2286
all 2287
all 2288
all 2289
= 17 0
imp 1872 2291
* 59 527
= 2293 17
imp 2294 89
imp 1146 2295
imp 2296 89
imp 2297 89
imp 1842 2298
imp 2299 89
imp 2300 89
imp 1909 2301
imp 2302 89
imp 2303 89
imp 1874 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 582 2318
imp 2319 89
imp 2292 2320
imp 2321 89
= 17 8
imp 1866 2323
imp 1796 2324
imp 2322 2325
all 2326
all 2327
all 2328
all 2329
all 2330
= 18 112
= 577 17
imp 2333 89
all 2334
imp 2335 89
imp 2336 191
= 25 127
imp 2338 89
all 2339
imp 2340 89
= 1177 534
imp 1348 1275
imp 2343 89
imp 2344 89
imp 2342 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2341 2359
imp 2360 89
imp 2337 2361
imp 2362 89
imp 1427 2363
imp 2332 2364
all 2365
all 2366
all 2367
all 2368
s 2193
+ 2370 1
= 2371 298
imp 2372 89
all 2373
imp 2374 89
imp 2375 1306
= 680 2193
imp 2377 89
all 2378
imp 2379 89
s 2204
= 1985 2381
s 2206
= 169 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 772
all 2388
all 2389
s 2215
* 2391 5
s 2392
= 1046 2393
imp 2394 89
all 2395
imp 2396 89
* 1 2393
+ 2398 379
= 17 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2397 2404
imp 2405 89
imp 2406 89
imp 2390 2407
imp 2408 89
imp 2409 89
imp 748 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2021 1378
imp 2419 89
imp 2420 89
imp 2418 2421
imp 2422 89
imp 2423 89
imp 2382 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2380 2438
imp 2439 89
imp 2376 2440
imp 2441 89
+ 112 51
* 732 2443
s 2444
+ 2445 1
= 2446 2443
imp 2447 89
all 2448
imp 2449 89
imp 2450 191
+ 2443 1
= 2452 2444
imp 2453 89
all 2454
imp 2455 89
+ 527 51
+ 2457 112
* 732 2457
= 2458 2459
+ 1179 51
* 732 2461
= 169 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 772
all 2467
all 2468
+ 794 51
* 732 2470
s 2471
* 2472 5
s 2473
= 1046 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 379
= 17 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
imp 2487 89
imp 2469 2488
imp 2489 89
imp 2490 89
imp 748 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
= 169 2461
imp 2500 89
all 2501
imp 2502 89
imp 2503 772
all 2504
all 2505
s 2470
* 2507 5
s 2508
= 577 2509
imp 2510 89
all 2511
imp 2512 89
* 1 2509
+ 2514 127
= 17 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2513 2520
imp 2521 89
imp 2522 89
imp 2506 2523
imp 2524 89
imp 2525 89
imp 748 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 1272
imp 2535 89
imp 2536 89
imp 2499 2537
imp 2538 89
imp 2539 89
imp 2460 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2456 2554
imp 2555 89
imp 2451 2556
imp 2557 89
* 732 5
= 1 2559
imp 2558 2560
imp 2442 2561
all 2562
all 2563
all 2564
imp 2050 191
imp 2080 2024
imp 2567 89
imp 2568 89
imp 2056 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2055 2583
imp 2584 89
imp 2566 2585
imp 2586 89
* 298 5
* 1 168
= 2588 2589
imp 2587 2590
imp 1402 2591
all 2592
all 2593
all 2594
all 2595
imp 2450 1306
imp 2534 1378
imp 2598 89
imp 2599 89
imp 2499 2600
imp 2601 89
imp 2602 89
imp 2460 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2456 2617
imp 2618 89
imp 2597 2619
imp 2620 89
+ 17 51
* 2622 5
+ 2116 51
* 732 2624
* 2625 1
= 2623 2626
imp 2285 2627
imp 2621 2628
all 2629
all 2630
all 2631
* 732 1
* 5 2633
* 732 59
= 2634 2635
all 2636
all 2637
+ 5 112
+ 17 127
= 2639 2640
* 732 127
* 2642 112
* 1 193
+ 2643 2644
* 1 127
+ 2645 2646
* 1 112
+ 2559 2648
* 2642 127
+ 2649 2650
= 2647 2651
* 2642 17
+ 2653 2644
+ 2654 64
* 732 576
* 2656 5
* 1 17
+ 2657 2658
= 2655 2659
imp 2652 2660
imp 2641 2661
all 2662
all 2663
all 2664
all 2665
all 2666
+ 2559 51
* 2668 193
+ 2669 1
+ 2633 51
* 6 2671
+ 2672 5
= 2670 2673
all 2674
all 2675
* 2559 1
s 9
* 9 2678
+ 2677 2679
* 9 5
+ 2680 2681
* 732 2669
* 9 1
+ 2683 2684
* 2559 5
+ 2685 2686
= 2682 2687
all 2688
all 2689
* 732 2671
* 6 2691
* 2559 2692
* 732 9
* 2694 2678
+ 2693 2695
* 732 2668
* 2697 193
* 9 2698
+ 2696 2699
* 732 6
* 2701 2698
* 9 2692
+ 2702 2703
= 2700 2704
all 2705
all 2706
= 113 534
imp 2708 89
all 2709
imp 2710 89
* 298 705
s 2712
= 169 2713
imp 2714 89
all 2715
imp 2716 89
* 1 2713
+ 2718 17
= 794 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2717 2724
imp 2725 89
= 753 1
imp 2285 2727
imp 2726 2728
imp 2711 2729
all 2730
all 2731
all 2732
s 2656
+ 2734 1
= 2735 576
imp 2736 89
all 2737
imp 2738 89
imp 2739 191
= 577 2656
imp 2741 89
all 2742
imp 2743 89
* 732 1022
= 1806 2745
* 732 1085
= 169 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 772
all 2752
all 2753
* 732 1321
s 2755
* 2756 5
s 2757
= 1046 2758
imp 2759 89
all 2760
imp 2761 89
* 1 2758
+ 2763 379
= 17 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2762 2769
imp 2770 89
imp 2771 89
imp 2754 2772
imp 2773 89
imp 2774 89
imp 748 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 1845
imp 2784 89
imp 2785 89
imp 2746 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2744 2800
imp 2801 89
imp 2740 2802
imp 2803 89
* 51 17
s 2805
= 231 2806
imp 2807 89
all 2808
imp 2809 89
* 1 2806
+ 2811 0
= 112 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2810 2817
imp 2818 89
+ 379 1
= 2820 794
imp 2821 89
all 2822
imp 2823 89
= 1618 705
* 578 1036
s 2826
= 680 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 112
= 1179 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
* 576 1036
s 2841
= 169 2842
imp 2843 89
all 2844
imp 2845 89
* 1 2842
+ 2847 17
= 1179 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2846 2853
imp 2854 89
* 578 534
s 2856
= 7 2857
imp 2858 89
all 2859
imp 2860 89
* 1 2857
+ 2862 5
= 705 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2861 2868
imp 2869 89
+ 5 363
s 2871
+ 2872 1
* 1867 534
s 2874
= 2873 2875
imp 2876 89
all 2877
imp 2878 89
* 1 2875
+ 2880 2871
= 705 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2879 2886
imp 2887 89
imp 2870 2888
imp 2855 2889
imp 2840 2890
imp 2825 2891
imp 2824 2892
all 2893
all 2894
all 2895
all 2896
all 2897
= 8 578
imp 2899 89
all 2900
imp 2901 89
= 1618 1222
s 2128
+ 2904 1
= 2905 379
imp 2906 89
all 2907
imp 2908 89
imp 2909 2291
= 2820 2128
imp 2911 89
all 2912
imp 2913 89
+ 705 112
= 2915 2138
* 732 1047
= 169 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 772
all 2922
all 2923
* 2383 5
s 2925
= 1046 2926
imp 2927 89
all 2928
imp 2929 89
* 1 2926
+ 2931 379
= 17 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2930 2937
imp 2938 89
imp 2939 89
imp 2924 2940
imp 2941 89
imp 2942 89
imp 748 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
= 577 1723
imp 2952 89
all 2953
imp 2954 89
+ 1728 127
= 17 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2955 2961
imp 2962 89
imp 2963 89
imp 1720 2964
imp 2965 89
imp 2966 89
imp 748 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 2298
imp 2976 89
imp 2977 89
imp 2951 2978
imp 2979 89
imp 2980 89
imp 2916 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2914 2995
imp 2996 89
imp 2910 2997
imp 2998 89
s 2642
+ 3000 1
= 3001 127
imp 3002 89
all 3003
imp 3004 89
imp 3005 1306
= 128 2642
imp 3007 89
all 3008
imp 3009 89
* 732 534
= 1712 3011
* 732 1084
= 169 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 772
all 3018
all 3019
s 2130
* 3021 5
s 3022
= 1046 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 379
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
imp 3036 89
imp 3020 3037
imp 3038 89
imp 3039 89
imp 748 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 1775
imp 3049 89
imp 3050 89
imp 3012 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3010 3065
imp 3066 89
imp 3006 3067
imp 3068 89
* 732 1222
s 1222
* 3070 3071
* 3072 1
* 1222 69
+ 3073 3074
* 2642 69
* 1222 379
+ 3076 3077
= 3075 3078
imp 2870 3079
imp 3069 3080
imp 2999 3081
imp 2903 3082
all 3083
all 3084
all 3085
all 3086
imp 2902 3087
all 3088
imp 2898 3089
imp 2819 3090
imp 2804 3091
imp 2733 3092
all 3093
all 3094
all 3095
all 3096
all 3097
all 3098
= 113 705
imp 3100 89
all 3101
imp 3102 89
* 298 794
s 3104
= 169 3105
imp 3106 89
all 3107
imp 3108 89
* 1 3105
+ 3110 17
= 1036 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3109 3116
imp 3117 89
imp 3118 2728
imp 3103 3119
all 3120
all 3121
all 3122
* 732 578
s 3124
+ 3125 1
= 3126 578
imp 3127 89
all 3128
imp 3129 89
imp 3130 1306
= 1046 3124
imp 3132 89
all 3133
imp 3134 89
+ 1222 112
= 3136 3070
* 732 1048
= 169 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 772
all 3143
all 3144
* 732 1721
s 3146
* 3147 5
s 3148
= 1046 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 379
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
imp 3162 89
imp 3145 3163
imp 3164 89
imp 3165 89
imp 748 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
= 577 1884
imp 3175 89
all 3176
imp 3177 89
+ 1889 127
= 17 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3178 3184
imp 3185 89
imp 3186 89
imp 1881 3187
imp 3188 89
imp 3189 89
imp 748 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 1378
imp 3199 89
imp 3200 89
imp 3174 3201
imp 3202 89
imp 3203 89
imp 3137 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3135 3218
imp 3219 89
imp 3131 3220
imp 3221 89
* 51 112
s 3223
= 231 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 0
= 127 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
= 2820 1036
imp 3238 89
all 3239
imp 3240 89
= 1618 794
* 578 1179
s 3243
= 680 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 112
= 1084 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
* 576 1179
s 3258
= 169 3259
imp 3260 89
all 3261
imp 3262 89
* 1 3259
+ 3264 17
= 1084 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3263 3270
imp 3271 89
* 578 705
s 3273
= 7 3274
imp 3275 89
all 3276
imp 3277 89
* 1 3274
+ 3279 5
= 794 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3278 3285
imp 3286 89
* 1867 705
s 3288
= 2873 3289
imp 3290 89
all 3291
imp 3292 89
* 1 3289
+ 3294 2871
= 794 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3293 3300
imp 3301 89
imp 3287 3302
imp 3272 3303
imp 3257 3304
imp 3242 3305
imp 3241 3306
all 3307
all 3308
all 3309
all 3310
all 3311
* 1867 112
s 3313
= 7 3314
imp 3315 89
all 3316
imp 3317 89
* 1 3314
+ 3319 5
= 127 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3318 3325
imp 3326 89
* 855 1
= 3328 5
imp 3327 3329
imp 3312 3330
imp 3237 3331
imp 3222 3332
imp 3123 3333
all 3334
all 3335
all 3336
all 3337
all 3338
all 3339
all 3340
= 733 2806
imp 3342 89
all 3343
imp 3344 89
+ 2811 51
= 112 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3345 3351
imp 3352 89
imp 3272 2889
imp 3257 3354
imp 2825 3355
imp 2824 3356
all 3357
all 3358
all 3359
all 3360
all 3361
* 855 17
s 3363
= 7 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 5
= 112 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
* 855 527
s 3378
= 7 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 5
= 534 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
imp 3377 3392
imp 3362 3393
imp 2819 3394
imp 1805 3395
all 3396
all 3397
all 3398
all 3399
imp 3377 89
imp 3362 3401
imp 3402 89
imp 3403 89
imp 2819 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 394 3415
all 3416
= 113 379
imp 3418 89
all 3419
imp 3420 89
* 298 527
s 3422
= 169 3423
imp 3424 89
all 3425
imp 3426 89
* 1 3423
+ 3428 17
= 534 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3427 3434
imp 3435 89
imp 3436 2728
imp 3421 3437
imp 1311 3438
all 3439
all 3440
all 3441
all 3442
imp 3417 3443
imp 3400 3444
imp 3353 3445
all 3446
all 3447
all 3448
= 680 379
imp 3450 89
all 3451
imp 3452 89
* 127 112
+ 3454 17
= 3455 379
imp 3456 89
imp 3453 3457
imp 3458 89
= 7 379
imp 3460 89
all 3461
imp 3462 89
* 127 5
+ 3464 1
= 3465 379
imp 3466 89
imp 3463 3467
imp 3468 89
= 112 5
= 17 1
imp 3471 89
imp 3470 3472
imp 3473 89
imp 3469 3474
imp 3459 3475
all 3476
all 3477
all 3478
all 3479
all 3480
all 3481
imp 2291 1306
= 7 127
imp 3484 89
all 3485
imp 3486 89
+ 363 1
= 3488 127
imp 3489 89
imp 3487 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 508 3495
imp 3496 89
imp 3483 3497
imp 3498 89
imp 2291 191
+ 148 1
= 3501 127
imp 3502 89
imp 3487 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 508 3508
imp 3509 89
imp 3500 3510
imp 3511 89
imp 3512 104
imp 3499 3513
all 3514
all 3515
all 3516
all 3517
+ 69 1
= 3519 112
imp 3520 89
imp 438 3521
imp 3522 89
imp 3523 3499
all 3524
all 3525
all 3526
all 3527
= 3501 17
imp 3529 89
imp 3487 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 508 3535
imp 3536 89
imp 3500 3537
imp 3538 89
= 70 5
imp 3539 3540
imp 257 3541
all 3542
all 3543
all 3544
* 298 17
= 3546 5
= 298 0
imp 3548 191
= 231 576
imp 3550 89
all 3551
imp 3552 89
= 7 578
imp 3554 89
all 3555
imp 3556 89
+ 583 1
= 3558 17
imp 3559 89
imp 3557 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3553 3565
imp 3566 89
imp 3549 3567
imp 3568 89
imp 3569 3471
imp 3547 3570
all 3571
all 3572
all 3573
all 3574
imp 3575 89
imp 3449 3576
imp 3577 89
imp 3578 89
imp 889 3579
imp 3580 89
hyp
mp 731 3582 3582
mp 889 3582 3582
mp 3449 3582 3582
mp 3575 3585 3582
intro 3586
mp 3578 3584 3587
intro 3588
mp 3581 3583 3589
intro 3590
intro 3591
= 576 193
imp 3593 89
all 3594
imp 3548 89
spec 198 298 3582
= 0 298
= 0 1
imp 3599 89
imp 244 3600
spec 189 0 3582
spec 3601 298 3602
spec 235 112 3582
mp 3553 3603 3604
= 1 576
refl 298
law 3607
subst 3606 298 0 3582 3608
mp 3598 3605 3609
intro 3610
mp 3596 3597 3611
* 112 193
= 3613 221
* 127 193
= 3615 220
= 127 17
imp 3616 3617
* 379 193
= 3619 221
= 379 5
imp 3620 3621
all 3622
spec 229 112 3582
spec 3623 5 3624
spec 3618 1 3625
* 127 1
= 3627 70
* 127 578
= 3629 1
* 5 576
= 112 1
* 578 17
= 3633 1
* 5 127
+ 5 3635
* 17 578
= 1 3637
= 3637 1
+ 51 127
* 5 3640
+ 51 379
* 17 3642
= 3643 1
* 5 51
+ 3645 3635
* 17 51
* 17 379
+ 3647 3648
+ 1 3648
= 3649 3650
spec 53 5 3582
refl 3646
law 3653
subst 3651 3645 5 3652 3654
* 17 231
+ 3647 70
= 3656 3657
* 112 8
+ 148 253
= 3659 3660
all 3661
spec 74 5 3582
spec 3662 51 3663
spec 3658 127 3664
subst 3644 3646 3636 3655 3665
= 3637 70
= 578 1
+ 127 51
+ 1 379
= 2820 3670
spec 15 127 3582
spec 3671 51 3672
+ 379 51
= 1 3674
= 3674 1
+ 127 0
s 3677
+ 379 0
s 3679
= 3680 193
add0 127
law 3682
refl 3678
law 3684
subst 3681 3677 127 3683 3685
addS 127 0
law 3687
subst 3676 3678 576 3686 3688
refl 3669
law 3690
subst 3675 3669 576 3689 3691
subst 3668 3669 3640 3673 3692
refl 3631
law 3694
subst 3667 576 3640 3693 3695
subst 3639 3641 3636 3666 3696
subst 3638 3631 3636 3697 3695
* 3640 5
* 3642 17
= 3700 1
+ 734 3464
* 379 17
+ 2805 3703
= 3704 1
+ 5 3464
+ 17 3703
= 3707 25
* 379 1
* 1 379
= 3709 3710
spec 66 127 3582
spec 3711 5 3712
refl 3706
law 3714
subst 3708 3464 3635 3713 3715
+ 1 3703
= 3704 3717
spec 56 5 3582
refl 3702
law 3720
subst 3718 734 5 3719 3721
subst 3705 3706 3636 3716 3722
* 3642 1
+ 55 3709
= 3724 3725
+ 51 5
* 3727 1
+ 55 59
= 3728 3729
all 3730
spec 80 51 3582
spec 3731 127 3732
spec 3726 5 3733
subst 3701 3702 3636 3723 3734
= 3633 2658
refl 583
law 3737
subst 3736 576 3640 3693 3738
subst 3634 3699 3636 3735 3739
subst 3634 3636 3631 3698 3740
= 1 3633
= 576 0
imp 3743 1306
= 231 578
imp 3745 89
all 3746
imp 3747 89
= 7 844
imp 3749 89
all 3750
imp 3751 89
+ 3633 1
= 3753 112
imp 3754 89
imp 3752 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3748 3760
imp 3761 89
imp 3744 3762
imp 3763 89
* 578 1
= 3765 112
imp 3766 89
all 3767
imp 3768 89
* 844 1
= 3770 127
imp 3771 89
all 3772
imp 3773 89
= 578 0
imp 3775 191
= 231 844
imp 3777 89
all 3778
imp 3779 89
= 7 1022
imp 3781 89
all 3782
imp 3783 89
+ 1120 1
= 3785 127
imp 3786 89
imp 3784 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3780 3792
imp 3793 89
imp 3776 3794
imp 3795 89
imp 3796 3766
imp 3774 3797
* 1022 1
= 3799 17
imp 3800 89
all 3801
imp 3802 89
= 844 0
imp 3804 191
= 231 1022
imp 3806 89
all 3807
imp 3808 89
= 7 1222
imp 3810 89
all 3811
imp 3812 89
+ 1461 1
= 3814 17
imp 3815 89
imp 3813 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3809 3821
imp 3822 89
imp 3805 3823
imp 3824 89
= 3770 5
imp 3825 3826
imp 3803 3827
all 3828
spec 3544 576 3582
spec 3829 17 3830
spec 3798 5 3831
= 852 17
spec 3767 112 3582
* 578 127
= 3835 1
refl 852
law 3837
subst 3836 852 17 3582 3838
mp 3833 3834 3839
intro 3840
mp 3769 3832 3841
mp 3764 3842 3582
subst 3742 583 17 3843 3738
subst 3632 583 3631 3741 3844
* 112 127
+ 112 3846
= 1 3835
* 3640 112
* 3642 127
= 3850 1
+ 3223 3454
* 51 127
* 379 127
+ 3853 3854
= 3855 1
+ 112 3454
+ 127 3854
= 3858 128
spec 3711 112 3712
refl 3857
law 3861
subst 3859 3454 3846 3860 3862
+ 1 3854
= 3855 3864
spec 56 112 3582
refl 3852
law 3867
subst 3865 3223 112 3866 3868
subst 3856 3857 3847 3863 3869
spec 3726 112 3733
subst 3851 3852 3847 3870 3871
= 3835 2646
subst 3873 576 3640 3693 3838
subst 3836 3849 3847 3872 3874
subst 3848 852 3847 3875 3838
* 112 3640
* 127 3642
= 3878 1
* 112 51
+ 3880 3846
* 127 51
* 127 379
+ 3882 3883
+ 1 3883
= 3884 3885
spec 53 112 3582
refl 3881
law 3888
subst 3886 3880 112 3887 3889
* 127 231
+ 3882 3627
= 3891 3892
* 379 8
* 379 5
+ 3895 3709
= 3894 3896
all 3897
spec 74 112 3582
spec 3898 51 3899
spec 3893 127 3900
subst 3879 3881 3847 3890 3901
= 3629 3627
* 112 576
refl 3904
law 3905
subst 3903 576 3640 3693 3906
subst 3630 3877 3847 3902 3907
subst 3630 3847 852 3876 3908
subst 3630 852 17 3582 3909
subst 3630 17 3631 3845 3910
subst 3628 576 193 3582 3911
mp 3614 3626 3912
mp 3470 3582 3913
intro 3914
gen 3915
mp 3595 3612 3916
intro 3917
dne 3918
intro 3919
intro 3920
gen 3921
gen 3922
gen 3923
gen 3924
mp 3575 3592 3925
intro 3926
= 148 17
= 112 0
imp 3929 89
= 146 1
= 146 3627
imp 3929 191
= 3465 112
imp 3934 89
imp 3463 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 374 3940
imp 3941 89
imp 3933 3942
imp 3943 89
imp 3929 1306
= 147 112
imp 3946 89
imp 3463 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 374 3952
imp 3953 89
imp 3945 3954
imp 3955 89
imp 1028 2291
= 231 379
imp 3958 89
all 3959
imp 3960 89
= 7 527
imp 3962 89
all 3963
imp 3964 89
* 379 112
+ 3966 1
= 3967 127
imp 3968 89
imp 3965 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3961 3974
imp 3975 89
imp 3957 3976
imp 3977 89
imp 1028 191
+ 3895 1
= 3980 127
imp 3981 89
imp 3965 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3961 3987
imp 3988 89
imp 3979 3989
imp 3990 89
imp 3991 3471
imp 3978 3992
= 379 0
imp 3994 1306
= 231 527
imp 3996 89
all 3997
imp 3998 89
= 7 534
imp 4000 89
all 4001
imp 4002 89
* 527 17
+ 4004 1
= 4005 379
imp 4006 89
imp 4003 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 3999 4012
imp 4013 89
imp 3995 4014
imp 4015 89
imp 3994 191
* 527 5
+ 4018 1
= 4019 379
imp 4020 89
imp 4003 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 3999 4026
imp 4027 89
imp 4017 4028
imp 4029 89
imp 4030 104
imp 4016 4031
all 4032
= 3488 527
imp 4034 89
imp 3487 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 508 4040
imp 4041 89
imp 3483 4042
imp 4043 89
= 3501 527
imp 4045 89
imp 3487 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 508 4051
imp 4052 89
imp 3500 4053
imp 4054 89
imp 4055 104
imp 4044 4056
all 4057
all 4058
spec 3517 17 3582
spec 4059 112 4060
spec 4033 5 4061
spec 3993 1 4062
mp 3956 4063 3582
+ 253 0
= 4065 17
imp 4066 89
imp 374 4067
imp 4068 89
imp 1028 1306
+ 3703 1
= 4071 127
imp 4072 89
imp 3965 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 3961 4078
imp 4079 89
imp 4070 4080
imp 4081 89
imp 3937 4082
imp 3984 4016
all 4084
= 3519 379
imp 4086 89
imp 438 4087
imp 4088 89
imp 4089 4044
all 4090
all 4091
spec 3527 17 3582
spec 4092 112 4093
spec 4085 1 4094
spec 4083 0 4095
= 0 112
imp 4097 89
= 2 127
imp 4099 89
all 4100
imp 4101 89
imp 3600 244
imp 97 4103
spec 210 0 3582
spec 4104 112 4105
spec 97 112 3582
mp 4102 4106 4107
refl 0
law 4109
subst 191 0 112 3582 4110
mp 3929 3582 4111
intro 4112
mp 4098 4108 4113
mp 374 3582 4114
+ 3464 0
= 4116 1
= 1 3464
= 3627 2646
spec 66 112 3582
spec 4119 1 4120
refl 253
law 4122
subst 4118 253 2648 4121 4123
+ 2648 0
add0 2648
law 4126
+ 1 0
= 4116 4128
refl 4065
law 4130
subst 4129 253 2648 4121 4131
subst 4117 4125 2648 4127 4132
subst 4117 2648 253 4124 4133
subst 4117 253 17 3582 4134
mp 4066 4115 4135
intro 4136
mp 4069 4096 4137
mp 3944 4064 4138
refl 148
law 4140
subst 3932 5 1 4139 4141
subst 3931 253 17 3582 4142
mp 3928 3582 4143
intro 4144
* 0 5
* 0 17
= 4147 1
= 4146 1
= 4146 64
= 1 127
refl 112
law 4152
subst 4151 112 0 3582 4153
refl 48
law 4155
subst 4150 0 112 4154 4156
subst 4149 253 17 3582 4157
= 1 4146
spec 49 1 3582
subst 4159 48 0 4160 4156
spec 49 5 3582
subst 4148 0 48 4161 4162
subst 4148 48 17 4158 4163
= 146 2658
subst 4165 112 0 3582 4141
subst 3931 4146 17 4164 4166
mp 3928 3582 4167
intro 4168
mp 3930 4145 4169
intro 4170
dne 4171
mp 3928 3582 4172
intro 4173
gen 4174
mp 256 3582 4175
intro 4176
dne 4177
intro 4178
intro 4179
gen 4180
gen 4181
gen 4182
mp 3545 3927 4183
intro 4184
= 0 17
spec 3601 17 3602
= 231 168
imp 4188 89
all 4189
imp 4190 89
imp 186 244
imp 4191 4192
imp 108 244
imp 240 4194
all 4195
spec 125 51 3582
spec 4196 193 4197
spec 4193 17 4198
imp 97 235
spec 175 0 3582
spec 4200 1 4201
spec 97 1 3582
mp 97 4202 4203
mp 235 4199 4204
mp 438 3582 3582
intro 4206
intro 4207
mp 3522 3582 4208
intro 4209
dne 4210
mp 438 4205 4211
mp 508 4187 4212
= 1 112
refl 17
law 4215
subst 4214 17 0 3582 4216
mp 4186 4213 4217
intro 4218
dne 4219
intro 4220
mp 3483 3582 4221
spec 3493 1 3582
mp 3523 4223 3582
intro 4224
intro 4225
mp 3496 4222 4226
intro 4227
intro 4228
gen 4229
gen 4230
gen 4231
gen 4232
mp 3528 4185 4233
intro 4234
imp 2291 89
mp 3496 3582 3582
intro 4237
intro 4238
mp 3498 3582 4239
intro 4240
dne 4241
imp 4186 89
= 2 112
imp 4244 89
all 4245
imp 4246 89
spec 4104 17 4105
spec 97 17 3582
mp 4247 4248 4249
subst 191 0 17 3582 4110
mp 2291 3582 4251
intro 4252
mp 4243 4250 4253
mp 508 4242 4254
= 147 379
imp 4256 89
imp 3463 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 374 4262
imp 4263 89
imp 3945 4264
mp 4263 3582 3582
intro 4266
intro 4267
mp 4265 3582 4268
intro 4269
dne 4270
mp 374 4271 4114
= 112 17
imp 4273 187
+ 3454 5
= 4275 379
imp 4276 89
imp 526 4277
imp 4278 89
= 680 527
imp 4280 89
all 4281
imp 4282 89
+ 3854 17
= 4284 527
imp 4285 89
imp 4283 4286
imp 4287 89
= 3967 527
imp 4289 89
imp 3965 4290
imp 4291 89
= 127 112
imp 4293 3472
imp 4294 89
imp 4292 4295
imp 4288 4296
= 577 534
imp 4298 89
all 4299
imp 4300 89
* 527 379
+ 4302 112
= 4303 534
imp 4304 89
imp 4301 4305
imp 4306 89
= 4019 534
imp 4308 89
imp 4003 4309
imp 4310 89
imp 3632 89
imp 3621 4312
imp 4313 89
imp 4311 4314
imp 4307 4315
all 4316
= 680 705
imp 4318 89
all 4319
imp 4320 89
* 534 527
+ 4322 17
= 4323 705
imp 4324 89
imp 4321 4325
imp 4326 89
= 7 705
imp 4328 89
all 4329
imp 4330 89
* 534 5
+ 4332 1
= 4333 705
imp 4334 89
imp 4331 4335
imp 4336 89
= 527 5
imp 4338 3472
imp 4339 89
imp 4337 4340
imp 4327 4341
all 4342
all 4343
= 680 794
imp 4345 89
all 4346
imp 4347 89
* 705 112
+ 4349 17
= 4350 794
imp 4351 89
imp 4348 4352
imp 4353 89
= 7 794
imp 4355 89
all 4356
imp 4357 89
* 705 5
+ 4359 1
= 4360 794
imp 4361 89
imp 4358 4362
imp 4363 89
imp 4364 3474
imp 4354 4365
all 4366
all 4367
all 4368
= 3455 1036
imp 4370 89
imp 3453 4371
imp 4372 89
= 3465 1036
imp 4374 89
imp 3463 4375
imp 4376 89
imp 4377 3474
imp 4373 4378
all 4379
all 4380
all 4381
all 4382
spec 3481 379 3582
spec 4383 127 4384
spec 4369 112 4385
spec 4344 5 4386
spec 4317 17 4387
spec 4297 1 4388
mp 4279 4389 3582
mp 4259 4390 3582
mp 4273 3582 3582
intro 4392
intro 4393
mp 4274 4391 4394
intro 4395
dne 4396
intro 4397
mp 4256 3582 3582
intro 4399
intro 4400
mp 4258 3582 4401
intro 4402
dne 4403
mp 4256 4398 4404
intro 4405
mp 3463 3582 3582
intro 4407
intro 4408
mp 4258 3582 4409
intro 4410
dne 4411
mp 3463 4406 4412
intro 4413
mp 4259 4414 3582
mp 4273 3582 4415
intro 4416
gen 4417
mp 4261 4272 4418
intro 4419
dne 4420
intro 4421
mp 3489 3582 3582
intro 4423
intro 4424
mp 3491 3582 4425
intro 4426
dne 4427
mp 3489 4422 4428
intro 4429
mp 3487 3582 3582
intro 4431
intro 4432
mp 3491 3582 4433
intro 4434
dne 4435
mp 3487 4430 4436
intro 4437
mp 3492 4438 3582
mp 37 3582 4439
intro 4440
gen 4441
mp 3494 4255 4442
intro 4443
dne 4444
mp 104 3582 4445
intro 4446
= 1 5
mp 3500 3582 3582
intro 4449
intro 4450
mp 3511 3582 4451
intro 4452
dne 4453
mp 2291 4454 3582
refl 1
law 4456
subst 4448 1 0 4455 4457
mp 3483 3582 3582
intro 4459
intro 4460
mp 3498 3582 4461
intro 4462
dne 4463
mp 2291 4464 3582
subst 3471 0 1 4458 4465
mp 104 3582 4466
intro 4467
mp 4236 4447 4468
intro 4469
dne 4470
intro 4471
intro 4472
gen 4473
gen 4474
gen 4475
gen 4476
mp 3518 4235 4477
intro 4478
= 379 193
imp 4480 89
all 4481
spec 352 127 3582
= 231 298
imp 4484 89
all 4485
imp 4486 89
= 577 5
imp 4488 89
all 4489
imp 4490 89
imp 4491 244
imp 3553 4492
spec 4196 168 4197
spec 4493 127 4494
spec 4200 17 4201
mp 4247 4496 4249
mp 4487 4495 4497
mp 3453 3582 3582
intro 4499
intro 4500
mp 3458 3582 4501
intro 4502
dne 4503
mp 3453 4498 4504
mp 3961 4483 4505
imp 3470 89
imp 3617 4507
imp 4508 89
= 577 6
imp 4510 89
all 4511
imp 4512 89
* 193 127
+ 4514 112
= 4515 527
imp 4516 89
imp 4513 4517
imp 4518 89
* 193 17
+ 4520 5
= 4521 527
imp 4522 89
imp 173 4523
imp 4524 89
= 2820 112
imp 4526 89
all 4527
imp 4528 89
= 1030 5
imp 4530 89
all 4531
imp 4532 89
= 8 527
imp 4534 89
all 4535
imp 4536 89
= 379 1
imp 4537 4538
imp 4533 4539
spec 214 127 3582
spec 4540 17 4541
= 680 168
imp 4543 89
all 4544
imp 4545 89
* 6 112
+ 4547 17
= 4548 534
+ 58 127
= 4550 534
imp 4551 378
imp 4549 4552
imp 4546 4553
+ 753 112
= 4555 705
+ 979 379
= 4557 705
imp 4558 204
imp 4556 4559
imp 1979 4560
all 4561
+ 2588 127
= 4563 794
= 602 794
imp 4565 204
imp 4564 4566
imp 1800 4567
all 4568
all 4569
= 584 1036
= 587 1036
imp 4572 204
imp 4571 4573
imp 582 4574
all 4575
all 4576
all 4577
= 584 1179
= 587 1179
imp 4580 204
imp 4579 4581
imp 582 4582
all 4583
all 4584
all 4585
all 4586
spec 596 527 3582
spec 4587 1 4588
spec 4578 5 4589
spec 4570 112 4590
spec 4562 17 4591
spec 4554 127 4592
mp 173 4593 3582
mp 4522 4594 3582
mp 4516 4595 3582
mp 4529 4542 4596
= 1046 168
imp 4598 89
all 4599
imp 4600 89
* 6 379
+ 4602 127
= 4603 534
+ 58 17
= 4605 534
imp 4606 4537
imp 4604 4607
imp 4601 4608
+ 844 1
= 4610 298
imp 4611 89
all 4612
imp 4613 89
+ 753 379
= 4615 705
+ 979 112
= 4617 705
imp 4618 204
imp 4616 4619
imp 4614 4620
all 4621
= 1023 576
imp 4623 89
all 4624
imp 4625 89
+ 2588 527
= 4627 794
imp 4628 4566
imp 4626 4629
all 4630
all 4631
spec 4578 112 4589
spec 4632 5 4633
spec 4622 127 4634
spec 4609 17 4635
mp 4513 4636 3582
mp 4516 4637 3582
mp 4522 4638 3582
mp 3421 4597 4639
mp 3617 3582 4640
+ 4514 5
= 4515 4642
+ 1 127
= 4644 42
imp 4645 3617
= 3670 13
imp 4647 3621
all 4648
spec 46 112 3582
spec 4649 5 4650
spec 4646 4514 4651
= 4603 1
= 534 1
= 4548 4605
= 1 379
refl 127
law 4657
subst 4656 127 17 4640 4658
refl 4521
law 4660
subst 4655 17 127 4659 4661
= 1 4548
subst 4663 4521 527 3582 4661
subst 4654 4521 4642 4662 4664
subst 4653 527 4642 4665 3582
mp 4643 4652 4666
mp 3470 4641 4667
intro 4668
intro 4669
mp 4522 3582 3582
intro 4671
intro 4672
mp 4524 3582 4673
intro 4674
dne 4675
mp 4522 4670 4676
intro 4677
mp 173 3582 3582
intro 4679
intro 4680
mp 4524 3582 4681
intro 4682
dne 4683
mp 173 4678 4684
intro 4685
= 680 5
imp 4687 89
all 4688
imp 4689 89
+ 2648 17
= 4691 534
imp 4692 89
imp 4690 4693
imp 4694 89
subst 4695 379 193 3582 3582
mp 4525 4686 4696
intro 4697
mp 4516 3582 3582
intro 4699
intro 4700
mp 4518 3582 4701
intro 4702
dne 4703
mp 4516 4698 4704
intro 4705
mp 4513 3582 3582
intro 4707
intro 4708
mp 4518 3582 4709
intro 4710
dne 4711
mp 4513 4706 4712
intro 4713
= 1046 5
imp 4715 89
all 4716
imp 4717 89
+ 3710 127
= 4719 534
imp 4720 89
imp 4718 4721
imp 4722 89
subst 4723 379 193 3582 3582
mp 4519 4714 4724
mp 4509 3582 4725
intro 4726
gen 4727
mp 4482 4506 4728
intro 4729
dne 4730
intro 4731
intro 4732
gen 4733
gen 4734
gen 4735
gen 4736
gen 4737
gen 4738
mp 3482 4479 4739
intro 4740
= 113 576
imp 4742 89
all 4743
imp 4744 89
imp 4745 3438
all 4746
all 4747
all 4748
imp 3442 4749
all 4750
= 113 0
imp 4752 89
all 4753
imp 4754 89
= 169 399
imp 4756 89
all 4757
imp 4758 89
* 1 399
+ 4760 17
= 527 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4759 4766
imp 4767 89
imp 4768 2728
imp 1311 4769
imp 4755 4770
all 4771
all 4772
all 4773
ind 3442
= 4520 5
imp 378 3632
imp 650 4777
spec 214 17 3582
spec 4778 0 4779
mp 4755 4780 3582
mp 4247 4781 4249
subst 4214 17 0 4782 4216
= 55 5
= 1 17
* 51 379
s 4786
= 733 4787
imp 4788 89
all 4789
imp 4790 89
* 1 4787
+ 4792 51
= 527 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4791 4798
imp 4799 89
= 169 4787
imp 4801 89
all 4802
imp 4803 89
+ 4792 17
= 527 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4804 4810
imp 4811 89
* 51 527
s 4813
= 680 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 112
= 534 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
= 7 4814
imp 4828 89
all 4829
imp 4830 89
+ 4819 5
= 534 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
imp 4839 3471
imp 4827 4840
* 51 534
s 4842
= 169 4843
imp 4844 89
all 4845
imp 4846 89
* 1 4843
+ 4848 17
= 705 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4847 4854
imp 4855 89
= 7 4843
imp 4857 89
all 4858
imp 4859 89
+ 4848 5
= 705 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4860 4866
imp 4867 89
imp 4868 104
imp 4856 4869
all 4870
= 7 2713
imp 4872 89
all 4873
imp 4874 89
+ 2718 5
= 794 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4875 4881
imp 4882 89
imp 4883 104
imp 2726 4884
all 4885
all 4886
= 1036 477
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 475 4892
imp 4893 89
= 1036 632
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 631 4899
imp 4900 89
imp 4901 104
imp 4894 4902
all 4903
all 4904
all 4905
spec 645 379 3582
spec 4906 127 4907
spec 4887 0 4908
spec 4871 5 4909
spec 4841 51 4910
* 6 527
s 4912
= 680 4913
imp 4914 89
all 4915
imp 4916 89
* 1 4913
+ 4918 112
= 534 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
imp 4917 4924
imp 4925 89
subst 4926 17 0 4782 3582
mp 4812 4911 4927
mp 4800 4928 3582
refl 5
law 4930
subst 4785 5 51 4929 4931
* 51 51
= 4933 1
spec 1614 1 3582
s 2559
+ 4936 1
= 4937 5
imp 4938 89
all 4939
imp 4940 89
imp 4941 1306
= 8 2559
imp 4943 89
all 4944
imp 4945 89
= 1618 2642
= 169 2214
imp 4948 89
all 4949
imp 4950 89
imp 4951 772
all 4952
all 4953
s 3011
* 4955 5
s 4956
= 1046 4957
imp 4958 89
all 4959
imp 4960 89
* 1 4957
+ 4962 379
= 17 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
imp 4970 89
imp 4954 4971
imp 4972 89
imp 4973 89
imp 748 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 1667 1378
imp 4983 89
imp 4984 89
imp 4982 4985
imp 4986 89
imp 4987 89
imp 4947 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 4946 5002
imp 5003 89
imp 4942 5004
imp 5005 89
subst 5006 17 0 4782 3582
mp 1613 4935 5007
subst 4448 1 51 5008 4457
spec 56 51 3582
subst 4934 51 1 5009 5010
subst 4784 51 5 4932 5011
subst 4776 0 17 4783 5012
intro 5013
intro 5014
intro 5015
intro 5016
gen 5017
gen 5018
gen 5019
mp 4774 4775 5020
= 17 298
imp 5022 89
= 128 527
imp 5024 89
all 5025
imp 5026 89
* 576 534
s 5028
= 680 5029
imp 5030 89
all 5031
imp 5032 89
* 1 5029
+ 5034 112
= 705 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5033 5040
imp 5041 89
imp 3005 191
imp 1772 1272
imp 5044 89
imp 5045 89
imp 3048 5046
imp 5047 89
imp 5048 89
imp 3012 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 3010 5063
imp 5064 89
imp 5043 5065
imp 5066 89
= 3546 1
imp 5067 5068
imp 5042 5069
imp 5027 5070
imp 1711 5071
= 2820 527
imp 5073 89
all 5074
imp 5075 89
= 2820 534
imp 5077 89
all 5078
imp 5079 89
= 169 3274
imp 5081 89
all 5082
imp 5083 89
+ 3279 17
= 794 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 2909 191
imp 2975 1272
imp 5094 89
imp 5095 89
imp 2951 5096
imp 5097 89
imp 5098 89
imp 2916 5099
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
imp 2914 5113
imp 5114 89
imp 5093 5115
imp 5116 89
= 583 1
imp 5117 5118
imp 5092 5119
imp 5080 5120
imp 5076 5121
all 5122
imp 2711 3120
all 5124
all 5125
spec 5126 17 3582
spec 5123 5 5127
spec 5072 1 5128
imp 4513 650
spec 267 17 3582
spec 5130 112 5131
imp 4312 4491
imp 650 5133
spec 210 17 3582
spec 5134 298 5135
mp 4745 5136 3582
mp 5023 5137 3582
mp 2055 5132 5138
mp 1311 5129 5139
mp 3421 5140 3582
mp 3436 5141 3582
mp 2285 5142 3582
mp 2727 3582 5143
intro 5144
= 2820 1084
imp 5146 89
all 5147
imp 5148 89
= 1618 1179
* 578 1076
s 5151
= 680 5152
imp 5153 89
all 5154
imp 5155 89
* 1 5152
+ 5157 112
= 1038 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 5156 5163
imp 5164 89
* 576 1076
s 5166
= 169 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 17
= 1038 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
imp 5180 2889
imp 5165 5181
imp 5150 5182
imp 5149 5183
all 5184
all 5185
all 5186
all 5187
all 5188
s 1022
* 5190 17
s 5191
= 7 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 5
= 112 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
imp 5205 89
imp 5189 5206
imp 5207 89
imp 5208 89
imp 2819 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
* 578 1038
s 5220
= 680 5221
imp 5222 89
all 5223
imp 5224 89
v n16
* 1 5221
+ 5227 112
= 5226 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 5225 5233
imp 5234 89
* 576 1038
s 5236
= 169 5237
imp 5238 89
all 5239
imp 5240 89
* 1 5237
+ 5242 17
= 5226 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5241 5248
imp 5249 89
imp 5250 2889
imp 5235 5251
imp 2825 5252
imp 2824 5253
all 5254
all 5255
all 5256
all 5257
all 5258
imp 5259 3401
imp 5260 89
imp 5261 89
imp 2819 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 3965 5273
spec 5274 112 3582
subst 4537 17 298 3582 3582
mp 1805 5275 5276
= 3835 112
* 193 379
= 5279 127
= 1 527
refl 379
law 5282
subst 5281 379 844 3582 5283
* 5190 1
= 5285 127
* 5190 794
s 5287
= 7 5288
imp 5289 89
all 5290
imp 5291 89
* 1 5288
+ 5293 5
= 1036 5294
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 5292 5299
imp 5300 89
= 1046 5288
imp 5302 89
all 5303
imp 5304 89
+ 5293 379
= 1036 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
* 3071 1036
s 5314
= 4610 5315
imp 5316 89
all 5317
imp 5318 89
* 1 5315
+ 5320 527
= 1179 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5319 5326
imp 5327 89
= 7 5315
imp 5329 89
all 5330
imp 5331 89
+ 5320 5
= 1179 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5332 5338
imp 5339 89
imp 5340 4538
imp 5328 5341
* 1994 1179
s 5343
= 169 5344
imp 5345 89
all 5346
imp 5347 89
* 1 5344
+ 5349 17
= 1084 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5348 5355
imp 5356 89
= 7 5344
imp 5358 89
all 5359
imp 5360 89
+ 5349 5
= 1084 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5361 5367
imp 5368 89
imp 5369 104
imp 5357 5370
all 5371
* 298 1084
s 5373
= 169 5374
imp 5375 89
all 5376
imp 5377 89
* 1 5374
+ 5379 17
= 1047 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
= 7 5374
imp 5388 89
all 5389
imp 5390 89
+ 5379 5
= 1047 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
imp 5399 104
imp 5387 5400
all 5401
all 5402
= 1076 477
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 475 5408
imp 5409 89
= 1076 632
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 631 5415
imp 5416 89
imp 5417 104
imp 5410 5418
all 5419
all 5420
all 5421
spec 645 794 3582
spec 5422 705 5423
spec 5403 844 5424
spec 5372 127 5425
spec 5342 1 5426
* 6 1036
s 5428
= 4610 5429
imp 5430 89
all 5431
imp 5432 89
* 1 5429
+ 5434 527
= 1179 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5433 5440
imp 5441 89
subst 5442 379 844 3582 3582
mp 5313 5427 5443
= 1023 705
imp 5445 89
all 5446
imp 5447 89
+ 1222 1
= 5449 794
imp 5450 89
all 5451
imp 5452 89
= 2820 1047
imp 5454 89
all 5455
imp 5456 89
= 1618 1084
imp 5250 3303
imp 5235 5459
imp 5458 5460
imp 5457 5461
all 5462
all 5463
all 5464
all 5465
all 5466
* 3071 112
s 5468
= 7 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 5
= 127 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
imp 5482 5340
imp 5467 5483
imp 3237 5484
imp 5453 5485
+ 1187 1
= 5487 1036
imp 5488 89
all 5489
imp 5490 89
= 379 2812
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 2810 5496
imp 5497 89
= 2820 1076
imp 5499 89
all 5500
imp 5501 89
= 1618 1047
* 578 5226
s 5504
= 680 5505
imp 5506 89
all 5507
imp 5508 89
v n17
* 1 5505
+ 5511 112
= 5510 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5509 5517
imp 5518 89
* 576 5226
s 5520
= 169 5521
imp 5522 89
all 5523
imp 5524 89
* 1 5521
+ 5526 17
= 5510 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5525 5532
imp 5533 89
= 1036 2863
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 2861 5539
imp 5540 89
= 1036 2881
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 2879 5546
imp 5547 89
imp 5541 5548
imp 5534 5549
imp 5519 5550
imp 5503 5551
imp 5502 5552
all 5553
all 5554
all 5555
all 5556
all 5557
* 1994 17
s 5559
= 7 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 5
= 379 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
imp 5573 5369
imp 5558 5574
imp 5498 5575
imp 5491 5576
all 5577
+ 1321 1
= 5579 1179
imp 5580 89
all 5581
imp 5582 89
= 2820 1038
imp 5584 89
all 5585
imp 5586 89
= 1618 1076
* 578 5510
s 5589
= 680 5590
imp 5591 89
all 5592
imp 5593 89
v n18
* 1 5590
+ 5596 112
= 5595 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5594 5602
imp 5603 89
* 576 5510
s 5605
= 169 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 17
= 5595 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
imp 5619 2889
imp 5604 5620
imp 5588 5621
imp 5587 5622
all 5623
all 5624
all 5625
all 5626
all 5627
* 1815 17
s 5629
= 7 5630
imp 5631 89
all 5632
imp 5633 89
* 1 5630
+ 5635 5
= 112 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5634 5641
imp 5642 89
* 1815 1084
s 5644
= 7 5645
imp 5646 89
all 5647
imp 5648 89
* 1 5645
+ 5650 5
= 1047 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5649 5656
imp 5657 89
imp 5643 5658
imp 5628 5659
imp 2819 5660
imp 5583 5661
all 5662
all 5663
= 577 1084
imp 5665 89
all 5666
imp 5667 89
* 578 5595
s 5669
= 680 5670
imp 5671 89
all 5672
imp 5673 89
v n19
* 1 5670
+ 5676 112
= 5675 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5674 5682
imp 5683 89
* 576 5595
s 5685
= 169 5686
imp 5687 89
all 5688
imp 5689 89
* 1 5686
+ 5691 17
= 5675 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5690 5697
imp 5698 89
imp 5699 2889
imp 5684 5700
imp 2825 5701
imp 2824 5702
all 5703
all 5704
all 5705
all 5706
all 5707
* 855 1047
s 5709
= 7 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 5
= 1076 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
imp 3377 5723
imp 5708 5724
imp 2819 5725
imp 5668 5726
all 5727
all 5728
all 5729
spec 5730 527 3582
spec 5664 17 5731
spec 5578 5 5732
spec 5486 1 5733
= 8 794
imp 5735 89
all 5736
imp 5737 89
subst 5738 379 844 3582 3582
mp 5448 5734 5739
mp 2819 5740 3582
mp 5189 5741 3582
mp 5205 5742 3582
mp 5301 5444 5743
subst 4656 127 1 5744 4658
s 2745
+ 5746 1
= 5747 1022
imp 5748 89
all 5749
imp 5750 89
imp 5751 3929
= 1023 2745
imp 5753 89
all 5754
imp 5755 89
+ 1321 112
= 5757 2755
s 1038
* 732 5759
= 169 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 772
all 5765
all 5766
s 3138
* 5768 5
s 5769
= 1046 5770
imp 5771 89
all 5772
imp 5773 89
* 1 5770
+ 5775 379
= 17 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5774 5781
imp 5782 89
imp 5783 89
imp 5767 5784
imp 5785 89
imp 5786 89
imp 748 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
= 169 5759
imp 5796 89
all 5797
imp 5798 89
imp 5799 772
all 5800
all 5801
s 1048
* 5803 5
s 5804
= 577 5805
imp 5806 89
all 5807
imp 5808 89
* 1 5805
+ 5810 127
= 17 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5809 5816
imp 5817 89
imp 5818 89
imp 5802 5819
imp 5820 89
imp 5821 89
imp 748 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
* 59 534
= 5831 17
imp 5832 89
imp 1146 5833
imp 5834 89
imp 5835 89
imp 5830 5836
imp 5837 89
imp 5838 89
imp 5795 5839
imp 5840 89
imp 5841 89
imp 5758 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5756 5856
imp 5857 89
imp 5752 5858
imp 5859 89
= 113 1036
imp 5861 89
all 5862
imp 5863 89
imp 5387 2728
imp 5864 5865
all 5866
all 5867
all 5868
= 113 1179
imp 5870 89
all 5871
imp 5872 89
* 298 1047
s 5874
= 169 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 17
= 1076 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
imp 5888 2728
imp 5873 5889
all 5890
all 5891
all 5892
s 3070
+ 5894 1
= 5895 1222
imp 5896 89
all 5897
imp 5898 89
imp 5899 1028
= 5449 3070
imp 5901 89
all 5902
imp 5903 89
+ 1721 112
= 5905 3146
s 5226
* 732 5907
= 169 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 772
all 5913
all 5914
s 1076
* 732 5916
s 5917
* 5918 5
s 5919
= 1046 5920
imp 5921 89
all 5922
imp 5923 89
* 1 5920
+ 5925 379
= 17 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5924 5931
imp 5932 89
imp 5933 89
imp 5915 5934
imp 5935 89
imp 5936 89
imp 748 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
= 169 5907
imp 5946 89
all 5947
imp 5948 89
imp 5949 772
all 5950
all 5951
s 5916
* 5953 5
s 5954
= 577 5955
imp 5956 89
all 5957
imp 5958 89
* 1 5955
+ 5960 127
= 17 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5959 5966
imp 5967 89
imp 5968 89
imp 5952 5969
imp 5970 89
imp 5971 89
imp 748 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 1152
imp 5981 89
imp 5982 89
imp 5945 5983
imp 5984 89
imp 5985 89
imp 5906 5986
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
imp 5904 6000
imp 6001 89
imp 5900 6002
imp 6003 89
imp 5482 5286
imp 5467 6005
imp 3237 6006
imp 6004 6007
imp 5893 6008
= 113 1084
imp 6010 89
all 6011
imp 6012 89
* 298 1076
s 6014
= 169 6015
imp 6016 89
all 6017
imp 6018 89
* 1 6015
+ 6020 17
= 1038 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 6019 6026
imp 6027 89
imp 6028 2728
imp 6013 6029
all 6030
all 6031
all 6032
* 732 1187
s 6034
+ 6035 1
= 6036 1187
imp 6037 89
all 6038
imp 6039 89
imp 6040 1306
= 5487 6034
imp 6042 89
all 6043
imp 6044 89
+ 1085 112
= 6046 2747
s 5510
* 732 6048
= 169 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 772
all 6054
all 6055
s 5760
* 6057 5
s 6058
= 1046 6059
imp 6060 89
all 6061
imp 6062 89
* 1 6059
+ 6064 379
= 17 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6063 6070
imp 6071 89
imp 6072 89
imp 6056 6073
imp 6074 89
imp 6075 89
imp 748 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
= 169 6048
imp 6085 89
all 6086
imp 6087 89
imp 6088 772
all 6089
all 6090
s 5759
* 6092 5
s 6093
= 577 6094
imp 6095 89
all 6096
imp 6097 89
* 1 6094
+ 6099 127
= 17 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6098 6105
imp 6106 89
imp 6107 89
imp 6091 6108
imp 6109 89
imp 6110 89
imp 748 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 1378
imp 6120 89
imp 6121 89
imp 6084 6122
imp 6123 89
imp 6124 89
imp 6047 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6045 6139
imp 6140 89
imp 6041 6141
imp 6142 89
s 3853
= 231 6144
imp 6145 89
all 6146
imp 6147 89
* 1 6144
+ 6149 0
= 379 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6148 6155
imp 6156 89
* 578 794
s 6158
= 7 6159
imp 6160 89
all 6161
imp 6162 89
* 1 6159
+ 6164 5
= 1036 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6163 6170
imp 6171 89
* 1867 794
s 6173
= 2873 6174
imp 6175 89
all 6176
imp 6177 89
* 1 6174
+ 6179 2871
= 1036 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6178 6185
imp 6186 89
imp 6172 6187
imp 5534 6188
imp 5519 6189
imp 5503 6190
imp 5502 6191
all 6192
all 6193
all 6194
all 6195
all 6196
* 1994 127
s 6198
= 7 6199
imp 6200 89
all 6201
imp 6202 89
* 1 6199
+ 6204 5
= 379 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
* 3071 1
= 6213 5
imp 6212 6214
imp 6197 6215
imp 6157 6216
imp 6143 6217
imp 6033 6218
all 6219
= 113 1047
imp 6221 89
all 6222
imp 6223 89
* 298 1038
s 6225
= 169 6226
imp 6227 89
all 6228
imp 6229 89
* 1 6226
+ 6231 17
= 5226 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6230 6237
imp 6238 89
imp 6239 2728
imp 6224 6240
all 6241
all 6242
all 6243
+ 2756 1
= 6245 1321
imp 6246 89
all 6247
imp 6248 89
imp 6249 1306
= 5579 2755
imp 6251 89
all 6252
imp 6253 89
+ 1048 112
= 6255 3138
s 5595
* 732 6257
= 169 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 772
all 6263
all 6264
s 5908
* 6266 5
s 6267
= 1046 6268
imp 6269 89
all 6270
imp 6271 89
* 1 6268
+ 6273 379
= 17 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 6272 6279
imp 6280 89
imp 6281 89
imp 6265 6282
imp 6283 89
imp 6284 89
imp 748 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
= 169 6257
imp 6294 89
all 6295
imp 6296 89
imp 6297 772
all 6298
all 6299
s 5907
* 6301 5
s 6302
= 577 6303
imp 6304 89
all 6305
imp 6306 89
* 1 6303
+ 6308 127
= 17 6309
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 6307 6314
imp 6315 89
imp 6316 89
imp 6300 6317
imp 6318 89
imp 6319 89
imp 748 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 1378
imp 6329 89
imp 6330 89
imp 6293 6331
imp 6332 89
imp 6333 89
imp 6256 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6254 6348
imp 6349 89
imp 6250 6350
imp 6351 89
= 527 3230
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 3228 6357
imp 6358 89
= 1179 3280
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 3278 6364
imp 6365 89
= 1179 3295
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 3293 6371
imp 6372 89
imp 6366 6373
imp 5619 6374
imp 5604 6375
imp 5588 6376
imp 5587 6377
all 6378
all 6379
all 6380
all 6381
all 6382
* 1815 112
s 6384
= 7 6385
imp 6386 89
all 6387
imp 6388 89
* 1 6385
+ 6390 5
= 527 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6389 6396
imp 6397 89
* 1994 1
= 6399 5
imp 6398 6400
imp 6383 6401
imp 6359 6402
imp 6352 6403
imp 6244 6404
all 6405
all 6406
= 113 1076
imp 6408 89
all 6409
imp 6410 89
* 298 5226
s 6412
= 169 6413
imp 6414 89
all 6415
imp 6416 89
* 1 6413
+ 6418 17
= 5510 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6417 6424
imp 6425 89
imp 6426 2728
imp 6411 6427
all 6428
all 6429
all 6430
+ 3147 1
= 6432 1721
imp 6433 89
all 6434
imp 6435 89
imp 6436 1306
+ 1721 1
= 6438 3146
imp 6439 89
all 6440
imp 6441 89
+ 5916 112
= 6443 5917
s 5675
* 732 6445
= 169 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 772
all 6451
all 6452
s 6049
* 6454 5
s 6455
= 1046 6456
imp 6457 89
all 6458
imp 6459 89
* 1 6456
+ 6461 379
= 17 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6460 6467
imp 6468 89
imp 6469 89
imp 6453 6470
imp 6471 89
imp 6472 89
imp 748 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
= 169 6445
imp 6482 89
all 6483
imp 6484 89
imp 6485 772
all 6486
all 6487
s 6048
* 6489 5
s 6490
= 577 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 127
= 17 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
imp 6504 89
imp 6488 6505
imp 6506 89
imp 6507 89
imp 748 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 1378
imp 6517 89
imp 6518 89
imp 6481 6519
imp 6520 89
imp 6521 89
imp 6444 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6442 6536
imp 6537 89
imp 6437 6538
imp 6539 89
= 2820 5226
imp 6541 89
all 6542
imp 6543 89
= 1618 1038
imp 5699 3303
imp 5684 6546
imp 6545 6547
imp 6544 6548
all 6549
all 6550
all 6551
all 6552
all 6553
* 1882 112
s 6555
= 7 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 5
= 127 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
* 1815 1
= 6570 5
imp 6569 6571
imp 6554 6572
imp 3237 6573
imp 6540 6574
imp 6431 6575
all 6576
all 6577
all 6578
* 298 5510
s 6580
= 169 6581
imp 6582 89
all 6583
imp 6584 89
* 1 6581
+ 6586 17
= 5595 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6585 6592
imp 6593 89
imp 6594 2728
imp 3103 6595
all 6596
all 6597
all 6598
* 578 5675
s 6600
= 680 6601
imp 6602 89
all 6603
imp 6604 89
v n20
* 1 6601
+ 6607 112
= 6606 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6605 6613
imp 6614 89
* 576 5675
s 6616
= 169 6617
imp 6618 89
all 6619
imp 6620 89
* 1 6617
+ 6622 17
= 6606 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6621 6628
imp 6629 89
imp 6630 3303
imp 6615 6631
imp 3242 6632
imp 3241 6633
all 6634
all 6635
all 6636
all 6637
all 6638
imp 6639 3330
imp 3237 6640
imp 3222 6641
imp 6599 6642
all 6643
all 6644
all 6645
all 6646
= 5675 3111
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 3109 6652
imp 6653 89
imp 6654 2728
imp 3103 6655
all 6656
all 6657
all 6658
v n21
= 6660 3250
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 3248 6665
imp 6666 89
= 6660 3265
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 3263 6672
imp 6673 89
imp 6674 3303
imp 6667 6675
imp 3242 6676
imp 3241 6677
all 6678
all 6679
all 6680
all 6681
all 6682
imp 6683 3330
imp 3237 6684
imp 3222 6685
imp 6659 6686
all 6687
all 6688
all 6689
all 6690
all 6691
spec 3340 794 3582
spec 6692 705 6693
spec 6647 527 6694
spec 6579 17 6695
spec 6407 5 6696
spec 6220 112 6697
spec 6009 1 6698
= 128 1179
imp 6700 89
all 6701
imp 6702 89
= 128 1084
imp 6704 89
all 6705
imp 6706 89
* 576 1047
s 6708
= 680 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 112
= 1076 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
imp 6722 5069
imp 6707 6723
imp 6703 6724
= 169 5152
imp 6726 89
all 6727
imp 6728 89
+ 5157 17
= 1038 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6729 6735
imp 6736 89
imp 6737 5119
imp 5457 6738
imp 5149 6739
all 6740
imp 6411 6240
imp 6224 6742
all 6743
all 6744
spec 6745 17 3582
spec 6741 5 6746
spec 6725 1 6747
mp 5864 6748 3582
+ 1036 1
= 6750 1179
imp 6751 89
all 6752
imp 6753 89
+ 1179 1
= 6755 5
imp 6756 89
all 6757
imp 6758 89
imp 6759 650
imp 6703 6760
= 2820 17
imp 6762 89
all 6763
imp 6764 89
= 2820 5
imp 6766 89
all 6767
imp 6768 89
imp 108 6769
imp 6765 6770
all 6771
spec 125 17 3582
spec 6772 794 6773
spec 6761 1036 6774
mp 5864 6775 3582
= 6750 1321
imp 6777 89
all 6778
imp 6779 89
= 6755 1721
imp 6781 89
all 6782
imp 6783 89
= 6438 5
imp 6785 89
all 6786
imp 6787 89
imp 6788 6759
imp 6784 6789
+ 1084 1
= 6791 17
imp 6792 89
all 6793
imp 6794 89
= 6791 5
imp 6796 89
all 6797
imp 6798 89
imp 108 6799
imp 6795 6800
all 6801
spec 125 794 3582
spec 6802 1187 6803
spec 6790 1036 6804
spec 102 794 3582
mp 6780 6805 6806
= 8 1084
imp 6808 89
all 6809
imp 6810 89
subst 6811 705 1187 3582 3582
mp 5583 6807 6812
mp 6754 6776 6813
mp 5873 6749 6814
mp 5387 6815 3582
mp 2285 6816 3582
intro 6817
intro 6818
intro 6819
gen 6820
gen 6821
gen 6822
mp 5869 6699 6823
imp 4941 1028
imp 1667 1152
imp 6826 89
imp 6827 89
imp 4982 6828
imp 6829 89
imp 6830 89
imp 4947 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 4946 6845
imp 6846 89
imp 6825 6847
imp 6848 89
subst 6849 379 844 3582 3582
mp 5860 6824 6850
mp 2819 6851 3582
mp 5189 6852 3582
mp 5205 6853 3582
subst 5286 1 127 5745 6854
subst 5280 844 379 5284 6855
intro 6856
mp 5205 3582 3582
intro 6858
intro 6859
mp 5207 3582 6860
intro 6861
dne 6862
mp 5205 6857 6863
intro 6864
mp 5189 3582 3582
intro 6866
intro 6867
mp 5207 3582 6868
intro 6869
dne 6870
mp 5189 6865 6871
intro 6872
mp 5208 3582 3582
intro 6874
intro 6875
mp 5210 3582 6876
intro 6877
dne 6878
mp 5208 6873 6879
intro 6880
mp 2819 3582 3582
intro 6882
intro 6883
mp 5210 3582 6884
intro 6885
dne 6886
mp 2819 6881 6887
intro 6888
mp 5211 6889 3582
mp 5278 3582 6890
intro 6891
gen 6892
mp 5213 3582 6893
intro 6894
dne 6895
mp 3833 3582 6896
intro 6897
gen 6898
mp 5216 3582 6899
intro 6900
dne 6901
mp 3547 3582 6902
intro 6903
gen 6904
mp 5219 5277 6905
intro 6906
dne 6907
mp 2727 3582 6908
intro 6909
mp 5023 5145 6910
intro 6911
dne 6912
intro 6913
intro 6914
intro 6915
intro 6916
gen 6917
gen 6918
gen 6919
intro 6920
gen 6921
mp 4751 5021 6922
intro 6923
intro 6924
intro 6925
gen 6926
gen 6927
gen 6928
mp 3449 4741 6929
intro 6930
imp 1613 89
all 6932
spec 2190 0 3582
* 1867 5
= 6935 17
* 732 844
= 6937 193
imp 6938 89
all 6939
= 3124 0
imp 6941 89
spec 198 3124 3582
= 0 3124
= 231 6937
imp 6945 89
all 6946
imp 6947 89
spec 3601 3124 3602
= 231 732
imp 6950 89
all 6951
imp 6952 89
= 231 2559
imp 6954 89
all 6955
imp 6956 89
imp 244 6957
imp 6953 6958
spec 251 732 3582
spec 6959 578 6960
spec 235 51 3582
mp 6953 6961 6962
spec 235 379 3582
mp 3780 6963 6964
mp 6948 6949 6965
= 1 6937
refl 3124
law 6968
subst 6967 3124 0 3582 6969
mp 6944 6966 6970
intro 6971
mp 6942 6943 6972
s 844
* 6974 17
= 6975 112
* 6975 193
= 6977 3613
* 5190 112
* 6979 193
= 6980 3615
= 6979 127
imp 6981 6982
* 3071 127
* 6984 193
= 6985 221
= 6984 5
imp 6986 6987
all 6988
spec 229 6975 3582
spec 6989 112 6990
spec 6983 1 6991
* 6979 1
= 6993 3627
* 6979 2745
= 6995 1
* 6937 6974
* 6997 17
* 112 6937
* 2745 5190
* 7000 112
= 7001 1
* 6937 112
* 2745 127
= 7004 1
* 112 527
+ 7006 7006
+ 112 7007
+ 112 7008
* 127 2745
= 1 7010
= 7010 1
+ 527 527
+ 51 7013
+ 51 7014
* 112 7015
+ 534 534
+ 51 7017
+ 51 7018
* 127 7019
= 7020 1
* 112 7014
+ 3880 7022
* 127 7018
+ 3882 7024
= 7025 1
+ 112 7022
+ 127 7024
= 7028 128
= 7024 1
* 112 7013
+ 3880 7031
* 127 7017
+ 3882 7033
= 7034 1
+ 112 7031
+ 127 7033
= 7037 128
+ 534 1
* 127 7039
* 127 534
+ 7041 3627
= 7040 7042
spec 3898 527 3899
spec 7043 527 7044
refl 7036
law 7046
subst 7038 7031 7007 7045 7047
+ 1 7033
= 7034 7049
refl 7032
law 7051
subst 7050 3880 112 3887 7052
subst 7035 7036 7008 7048 7053
spec 3893 7013 3900
subst 7030 7032 7008 7054 7055
refl 7027
law 7057
subst 7029 7022 7008 7056 7058
+ 1 7024
= 7025 7060
refl 7023
law 7062
subst 7061 3880 112 3887 7063
subst 7026 7027 7009 7059 7064
spec 3893 7014 3900
subst 7021 7023 7009 7065 7066
= 7010 3627
= 2745 1
+ 51 51
+ 51 527
* 7070 7071
+ 51 534
* 7070 7073
= 7074 1
+ 7071 7071
+ 7073 7073
= 7077 1
+ 527 7071
+ 51 7079
+ 534 7073
+ 51 7081
= 7082 231
+ 534 231
+ 51 7039
= 7084 7085
+ 705 8
+ 705 1
+ 5 7088
= 7087 7089
all 7090
spec 34 527 3582
spec 7091 51 7092
spec 7086 527 7093
refl 7080
law 7095
subst 7083 7079 7014 7094 7096
+ 7073 1
= 7098 7085
+ 3727 1
+ 51 8
= 7100 7101
all 7102
spec 23 51 3582
spec 7103 527 7104
spec 7099 7071 7105
subst 7078 7080 7015 7097 7106
* 51 7071
+ 7108 7108
* 51 7073
+ 7110 7110
= 7111 1
+ 7071 7108
+ 7073 7110
= 7114 7098
= 7110 1
+ 4933 4813
+ 4933 4842
= 7118 1
+ 51 4813
+ 51 4842
= 7121 231
spec 56 527 3582
refl 7120
law 7124
subst 7122 4813 527 7123 7125
+ 1 4842
= 7118 7127
refl 7117
law 7129
subst 7128 4933 51 5010 7130
subst 7119 7120 7071 7126 7131
* 51 231
+ 4933 55
= 7133 7134
* 51 8
+ 734 55
= 7136 7137
all 7138
spec 74 51 3582
spec 7139 51 7140
spec 7135 527 7141
subst 7116 7117 7071 7132 7142
refl 7113
law 7144
subst 7115 7108 7071 7143 7145
+ 1 7110
= 7111 7147
refl 7109
law 7149
subst 7148 7108 7071 7143 7150
subst 7112 7113 7076 7146 7151
* 7070 1
+ 55 55
= 7153 7154
spec 3731 51 3732
spec 7155 7071 7156
subst 7075 7109 7076 7152 7157
subst 7075 7076 7015 7107 7158
* 7070 844
* 7070 1022
= 7161 7153
= 1022 1
+ 1 534
= 7039 7164
spec 15 527 3582
spec 7165 51 7166
+ 534 51
= 1 7168
= 7168 1
+ 527 0
s 7171
+ 534 0
s 7173
= 7174 193
add0 527
law 7176
refl 7172
law 7178
subst 7175 7171 527 7177 7179
addS 527 0
law 7181
subst 7170 7172 844 7180 7182
refl 2457
law 7184
subst 7169 2457 844 7183 7185
subst 7163 2457 7071 7167 7186
refl 7160
law 7188
subst 7162 844 7071 7187 7189
* 1 1022
= 2745 7191
= 1 7070
= 7070 1
+ 51 0
s 7195
= 7196 193
add0 51
law 7198
refl 7196
law 7200
subst 7197 7195 51 7199 7201
addS 51 0
law 7203
subst 7194 7196 732 7202 7204
refl 7070
law 7206
subst 7193 7070 732 7205 7207
refl 6937
law 7209
subst 7192 732 7070 7208 7210
subst 7069 7160 7072 7190 7211
subst 7069 7072 7015 7159 7212
refl 6999
law 7214
subst 7068 6937 7015 7213 7215
subst 7012 7016 7009 7067 7216
subst 7011 6999 7009 7217 7215
* 7015 112
* 7019 127
= 7220 1
* 7014 112
+ 3223 7222
* 7018 127
+ 3853 7224
= 7225 1
+ 112 7222
+ 127 7224
= 7228 128
= 7224 1
* 7013 112
+ 3223 7231
* 7017 127
+ 3853 7233
= 7234 1
+ 112 7231
+ 127 7233
= 7237 128
= 7233 1
* 527 112
+ 7240 7240
* 534 127
+ 7242 7242
= 7243 1
+ 7006 7240
+ 7041 7242
+ 7041 1
= 7246 7247
* 534 1
* 1 534
= 7249 7250
spec 66 527 3582
spec 7251 112 7252
refl 7245
law 7254
subst 7248 7240 7006 7253 7255
+ 1 7242
= 7243 7257
refl 7241
law 7259
subst 7258 7240 7006 7253 7260
subst 7244 7245 7007 7256 7261
* 7017 1
+ 7249 7249
= 7263 7264
+ 705 5
* 7266 1
* 705 1
+ 7268 59
= 7267 7269
all 7270
spec 80 527 3582
spec 7271 527 7272
spec 7265 112 7273
subst 7239 7241 7007 7262 7274
refl 7236
law 7276
subst 7238 7231 7007 7275 7277
+ 1 7233
= 7234 7279
refl 7232
law 7281
subst 7280 3223 112 3866 7282
subst 7235 7236 7008 7278 7283
* 7018 1
+ 55 7263
= 7285 7286
spec 3731 7013 3732
spec 7287 112 7288
subst 7230 7232 7008 7284 7289
refl 7227
law 7291
subst 7229 7222 7008 7290 7292
+ 1 7224
= 7225 7294
refl 7223
law 7296
subst 7295 3223 112 3866 7297
subst 7226 7227 7009 7293 7298
* 7019 1
+ 55 7285
= 7300 7301
spec 3731 7014 3732
spec 7302 112 7303
subst 7221 7223 7009 7299 7304
= 7004 2646
refl 7003
law 7307
subst 7306 6937 7015 7213 7308
subst 7005 7219 7009 7305 7309
subst 7005 7009 6999 7218 7310
* 844 112
+ 6998 7312
+ 7003 7312
= 7313 7314
+ 7001 1
+ 7004 1
= 7316 7317
= 7001 7004
imp 7318 7319
* 3072 127
+ 7321 1
= 7322 8
= 7321 5
imp 7323 7324
all 7325
spec 40 6998 3582
spec 7326 7003 7327
spec 7320 7312 7328
* 1022 127
+ 7001 7330
= 7331 1
* 844 3880
+ 6998 7333
* 1022 3882
+ 7001 7335
= 7336 1
* 6937 3880
+ 7338 7312
* 2745 3882
+ 7340 7330
= 7341 1
+ 7006 7007
+ 112 7343
+ 112 7344
+ 112 7345
+ 7004 7330
= 1 7347
= 7347 1
+ 112 7006
+ 7009 7350
+ 7041 7041
+ 127 7352
+ 127 7353
+ 127 7041
+ 7354 7355
= 7356 1
+ 7008 7350
+ 112 7358
+ 7353 7355
+ 127 7360
= 7361 128
= 7360 1
+ 7007 7350
+ 112 7364
+ 7352 7355
+ 127 7366
= 7367 128
= 7366 1
+ 7006 7008
+ 7041 128
+ 127 7247
= 7371 7372
* 379 705
+ 7374 8
+ 7374 1
+ 5 7376
= 7375 7377
all 7378
spec 34 7006 3582
spec 7379 112 7380
spec 7373 7007 7381
+ 7006 7350
+ 7006 7383
+ 7041 7355
+ 7041 7385
= 7386 7247
spec 7373 7006 7381
refl 7384
law 7389
subst 7387 7383 7008 7388 7390
+ 7352 1
+ 7041 7247
= 7392 7393
+ 7374 5
+ 7395 1
= 7396 7375
all 7397
spec 23 7006 3582
spec 7398 7006 7399
spec 7394 7350 7400
subst 7369 7384 7370 7391 7401
subst 7369 7370 7344 7382 7402
refl 7365
law 7404
subst 7368 7364 7344 7403 7405
+ 7353 1
+ 127 7392
= 7407 7408
+ 490 1
+ 379 8
= 7410 7411
all 7412
spec 23 112 3582
spec 7413 7007 7414
spec 7409 7350 7415
subst 7363 7365 7345 7406 7416
refl 7359
law 7418
subst 7362 7358 7345 7417 7419
+ 7354 1
+ 127 7407
= 7421 7422
spec 7413 7008 7414
spec 7423 7350 7424
subst 7357 7359 7346 7420 7425
+ 7009 7312
+ 7354 7330
= 7428 7421
= 7330 1
* 7071 112
* 7073 127
= 7432 1
+ 3223 7240
+ 3853 7242
= 7435 1
+ 112 7240
+ 127 7242
= 7438 128
refl 7437
law 7440
subst 7439 7240 7006 7253 7441
= 7435 7257
refl 7434
law 7444
subst 7443 3223 112 3866 7445
subst 7436 7437 7350 7442 7446
* 7073 1
+ 55 7249
= 7448 7449
spec 3731 527 3732
spec 7450 112 7451
subst 7433 7434 7350 7447 7452
= 7330 2646
refl 7312
law 7455
subst 7454 844 7071 7187 7456
subst 7430 7431 7350 7453 7457
refl 7427
law 7459
subst 7429 7312 7350 7458 7460
+ 1 7330
= 7347 7462
refl 7314
law 7464
subst 7463 7003 7009 7310 7465
subst 7349 7427 7351 7461 7466
subst 7349 7351 7346 7426 7467
subst 7348 7314 7346 7468 7465
= 7341 7462
= 7340 1
* 7015 3880
* 7019 3882
= 7473 7300
refl 7472
law 7475
subst 7474 3880 112 3887 7476
* 1 3882
= 7340 7478
refl 7338
law 7480
subst 7479 6937 7015 7213 7481
subst 7471 7472 7219 7477 7482
subst 7471 7219 7009 7305 7483
refl 7339
law 7485
subst 7470 7338 7009 7484 7486
subst 7342 7427 7351 7461 7487
subst 7342 7351 7346 7426 7488
subst 7342 7346 7314 7469 7489
* 1022 3627
+ 7001 7491
* 2745 3627
+ 7493 7330
= 7492 7494
imp 1549 1306
imp 1511 1378
imp 7497 89
imp 7498 89
imp 1589 7499
imp 7500 89
imp 7501 89
imp 1555 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 1554 7516
imp 7517 89
imp 7496 7518
imp 7519 89
spec 1614 5 3582
mp 7520 7521 3582
* 5190 379
s 7523
= 680 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 112
= 527 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
+ 844 0
= 7538 844
+ 1022 0
= 7540 1022
imp 1549 2291
imp 1511 2298
imp 7543 89
imp 7544 89
imp 1589 7545
imp 7546 89
imp 7547 89
imp 1555 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 1554 7562
imp 7563 89
imp 7542 7564
imp 7565 89
* 3071 527
s 7567
= 7 7568
imp 7569 89
all 7570
imp 7571 89
* 1 7568
+ 7573 5
= 534 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7572 7579
imp 7580 89
* 7000 1
* 1022 146
+ 7582 7583
* 2745 146
+ 7585 7330
= 7584 7586
imp 7581 7587
imp 7566 7588
imp 6004 7589
imp 7541 7590
+ 1222 0
= 7592 1222
imp 6040 3994
* 59 794
= 7595 17
imp 7596 89
imp 1146 7597
imp 7598 89
imp 7599 89
imp 6119 7600
imp 7601 89
imp 7602 89
imp 6084 7603
imp 7604 89
imp 7605 89
imp 6047 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 6045 7620
imp 7621 89
imp 7594 7622
imp 7623 89
* 1994 534
s 7625
= 7 7626
imp 7627 89
all 7628
imp 7629 89
* 1 7626
+ 7631 5
= 705 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7630 7637
imp 7638 89
* 1222 3895
+ 3073 7640
* 3070 3895
+ 7642 3077
= 7641 7643
imp 7639 7644
imp 7520 7645
imp 7624 7646
imp 7593 7647
all 7648
+ 1187 0
= 7650 1187
imp 6249 2291
imp 6328 2298
imp 7653 89
imp 7654 89
imp 6293 7655
imp 7656 89
imp 7657 89
imp 6256 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 6254 7672
imp 7673 89
imp 7652 7674
imp 7675 89
* 1815 705
s 7677
= 7 7678
imp 7679 89
all 7680
imp 7681 89
* 1 7678
+ 7683 5
= 794 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7682 7689
imp 7690 89
* 6034 1994
* 7692 1
* 1187 69
+ 7693 7694
* 6034 69
* 1187 527
+ 7696 7697
= 7695 7698
imp 7691 7699
imp 7520 7700
imp 7676 7701
imp 7651 7702
all 7703
all 7704
= 5757 1321
imp 6436 2291
imp 6516 2298
imp 7708 89
imp 7709 89
imp 6481 7710
imp 7711 89
imp 7712 89
imp 6444 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 6442 7727
imp 7728 89
imp 7707 7729
imp 7730 89
* 1882 794
s 7732
= 7 7733
imp 7734 89
all 7735
imp 7736 89
* 1 7733
+ 7738 5
= 1036 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7737 7744
imp 7745 89
* 2755 1815
* 7747 1
* 1321 69
+ 7748 7749
* 2755 69
* 1321 534
+ 7751 7752
= 7750 7753
imp 7746 7754
imp 3069 7755
imp 7731 7756
imp 7706 7757
all 7758
all 7759
all 7760
= 1023 1022
imp 7762 89
all 7763
imp 7764 89
= 8 1222
imp 7766 89
all 7767
imp 7768 89
= 1618 1721
= 7 2827
imp 7771 89
all 7772
imp 7773 89
+ 2832 5
= 1179 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7774 7780
imp 7781 89
* 3146 1882
* 7783 1
* 1721 69
+ 7784 7785
* 1721 705
+ 3076 7787
= 7786 7788
imp 7782 7789
imp 3069 7790
imp 2999 7791
imp 7770 7792
all 7793
all 7794
all 7795
all 7796
imp 7769 7797
* 578 1047
s 7799
= 680 7800
imp 7801 89
all 7802
imp 7803 89
* 1 7800
+ 7805 112
= 1076 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7804 7811
imp 7812 89
= 169 6709
imp 7814 89
all 7815
imp 7816 89
+ 6714 17
= 1076 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7817 7823
imp 7824 89
* 1867 1036
s 7826
= 2873 7827
imp 7828 89
all 7829
imp 7830 89
* 1 7827
+ 7832 2871
= 1179 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7831 7838
imp 7839 89
imp 7782 7840
imp 7825 7841
imp 7813 7842
imp 5150 7843
imp 5149 7844
all 7845
all 7846
all 7847
all 7848
all 7849
= 231 4787
imp 7851 89
all 7852
imp 7853 89
+ 4792 0
= 527 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7854 7860
imp 7861 89
* 298 1179
s 7863
= 169 7864
imp 7865 89
all 7866
imp 7867 89
* 1 7864
+ 7869 17
= 1084 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7868 7875
imp 7876 89
imp 7877 2728
imp 5864 7878
all 7879
all 7880
all 7881
imp 5873 5865
all 7883
all 7884
all 7885
imp 5899 191
imp 5980 1272
imp 7888 89
imp 7889 89
imp 5945 7890
imp 7891 89
imp 7892 89
imp 5906 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 5904 7907
imp 7908 89
imp 7887 7909
imp 7910 89
= 231 4814
imp 7912 89
all 7913
imp 7914 89
+ 4819 0
= 534 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7915 7921
imp 7922 89
= 7 3244
imp 7924 89
all 7925
imp 7926 89
+ 3249 5
= 1084 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 7927 7933
imp 7934 89
* 1867 1179
s 7936
= 2873 7937
imp 7938 89
all 7939
imp 7940 89
* 1 7937
+ 7942 2871
= 1084 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7941 7948
imp 7949 89
imp 7935 7950
imp 5180 7951
imp 5165 7952
imp 5458 7953
imp 5457 7954
all 7955
all 7956
all 7957
all 7958
all 7959
= 8 1187
imp 7961 89
all 7962
imp 7963 89
= 1618 1085
s 1085
* 2747 7966
* 7967 1
* 1085 69
+ 7968 7969
* 1085 379
+ 3076 7971
= 7970 7972
imp 7935 7973
imp 3069 7974
imp 2999 7975
imp 7965 7976
all 7977
all 7978
all 7979
all 7980
imp 7964 7981
all 7982
imp 7960 7983
imp 7923 7984
imp 7911 7985
imp 7886 7986
imp 6013 5889
all 7988
all 7989
all 7990
imp 6040 191
imp 6119 1272
imp 7993 89
imp 7994 89
imp 6084 7995
imp 7996 89
imp 7997 89
imp 6047 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 6045 8012
imp 8013 89
imp 7992 8014
imp 8015 89
= 705 2812
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 2810 8021
imp 8022 89
= 1047 2863
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 2861 8028
imp 8029 89
= 1047 2881
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 2879 8035
imp 8036 89
imp 8030 8037
imp 5250 8038
imp 5235 8039
imp 5503 8040
imp 5502 8041
all 8042
all 8043
all 8044
all 8045
all 8046
= 8 1321
imp 8048 89
all 8049
imp 8050 89
= 1618 1048
* 3138 5803
* 8053 1
* 1048 69
+ 8054 8055
* 1048 379
+ 3076 8057
= 8056 8058
imp 8030 8059
imp 3069 8060
imp 2999 8061
imp 8052 8062
all 8063
all 8064
all 8065
all 8066
imp 8051 8067
all 8068
imp 8047 8069
imp 8023 8070
imp 8016 8071
imp 7991 8072
all 8073
imp 6224 6029
all 8075
all 8076
all 8077
imp 6249 191
imp 6328 1272
imp 8080 89
imp 8081 89
imp 6293 8082
imp 8083 89
imp 8084 89
imp 6256 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 6254 8099
imp 8100 89
imp 8079 8101
imp 8102 89
imp 5534 2889
imp 5519 8104
imp 5588 8105
imp 5587 8106
all 8107
all 8108
all 8109
all 8110
all 8111
= 8 1721
imp 8113 89
all 8114
imp 8115 89
= 1618 5916
* 5917 5953
* 8118 1
* 5916 69
+ 8119 8120
* 5916 379
+ 3076 8122
= 8121 8123
imp 2870 8124
imp 3069 8125
imp 2999 8126
imp 8117 8127
all 8128
all 8129
all 8130
all 8131
imp 8116 8132
all 8133
imp 8112 8134
imp 2819 8135
imp 8103 8136
imp 8078 8137
all 8138
all 8139
imp 2711 6240
all 8141
all 8142
all 8143
imp 2825 5621
imp 2824 8145
all 8146
all 8147
all 8148
all 8149
all 8150
imp 8151 3089
imp 2819 8152
imp 2804 8153
imp 8144 8154
all 8155
all 8156
all 8157
= 5510 2719
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 2717 8163
imp 8164 89
imp 8165 2728
imp 2711 8166
all 8167
all 8168
all 8169
= 5675 2833
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 2831 8175
imp 8176 89
= 5675 2848
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 2846 8182
imp 8183 89
imp 8184 2889
imp 8177 8185
imp 2825 8186
imp 2824 8187
all 8188
all 8189
all 8190
all 8191
all 8192
imp 8193 3089
imp 2819 8194
imp 2804 8195
imp 8170 8196
all 8197
all 8198
all 8199
all 8200
spec 3098 705 3582
spec 8201 534 8202
spec 8158 527 8203
spec 8140 379 8204
spec 8074 127 8205
spec 7987 112 8206
mp 7882 8207 3582
mp 5860 8208 3582
mp 7862 8209 3582
mp 7850 8210 3582
spec 7798 844 8211
spec 92 844 3582
mp 7765 8212 8213
spec 7761 0 8214
spec 7705 112 8215
spec 7649 5 8216
spec 7591 17 8217
= 7540 1
= 1 1022
refl 844
law 8221
subst 8220 844 7071 7187 8222
+ 7071 0
add0 7071
law 8225
= 7540 4128
refl 7538
law 8228
subst 8227 844 7071 7187 8229
subst 8219 8224 7071 8226 8230
subst 8219 7071 844 8223 8231
mp 7539 8218 8232
mp 5860 8233 3582
mp 7520 8234 3582
mp 7537 8235 3582
subst 7495 5 51 7522 8236
subst 7337 7339 7314 7490 8237
* 17 527
* 527 527
* 17 8240
+ 8241 7350
+ 8241 8242
+ 8239 8243
+ 8239 8244
+ 8239 8245
+ 8239 8246
+ 8239 8247
+ 8239 8248
+ 17 8249
+ 17 8250
+ 17 8251
+ 17 8252
= 1 7336
+ 8241 8241
+ 8239 8255
+ 8239 8256
+ 8239 8257
+ 8239 8258
+ 8239 8259
+ 8239 8260
+ 17 8261
+ 17 8262
+ 17 8263
+ 17 8264
+ 8265 7350
* 112 534
* 534 534
* 112 8268
+ 8269 8269
+ 8267 8270
+ 8267 8271
+ 8267 8272
+ 8267 8273
+ 8267 8274
+ 8267 8275
+ 112 8276
+ 112 8277
+ 112 8278
+ 112 8279
+ 8280 7355
= 8281 1
+ 8264 7350
+ 17 8283
+ 8279 7355
+ 112 8285
= 8286 113
= 8285 1
+ 8263 7350
+ 17 8289
+ 8278 7355
+ 112 8291
= 8292 113
= 8291 1
+ 8262 7350
+ 17 8295
+ 8277 7355
+ 112 8297
= 8298 113
= 8297 1
+ 8261 7350
+ 17 8301
+ 8276 7355
+ 112 8303
= 8304 113
= 8303 1
+ 8260 7350
+ 8239 8307
+ 8275 7355
+ 8267 8309
+ 8267 1
= 8310 8311
= 8309 1
+ 8259 7350
+ 8239 8314
+ 8274 7355
+ 8267 8316
= 8317 8311
= 8316 1
+ 8258 7350
+ 8239 8320
+ 8273 7355
+ 8267 8322
= 8323 8311
= 8322 1
+ 8257 7350
+ 8239 8326
+ 8272 7355
+ 8267 8328
= 8329 8311
= 8328 1
+ 8256 7350
+ 8239 8332
+ 8271 7355
+ 8267 8334
= 8335 8311
= 8334 1
+ 8255 7350
+ 8239 8338
+ 8270 7355
+ 8267 8340
= 8341 8311
+ 8270 1
+ 8269 1
+ 8269 8344
= 8343 8345
* 705 705
* 127 8347
+ 8348 5
+ 8349 1
+ 8348 8
= 8350 8351
all 8352
spec 23 8241 3582
spec 8353 8241 8354
spec 8346 7350 8355
refl 8339
law 8357
subst 8342 8338 8243 8356 8358
+ 8271 1
+ 8267 8343
= 8360 8361
* 127 705
+ 8363 5
+ 8364 1
+ 8363 8
= 8365 8366
all 8367
spec 23 8239 3582
spec 8368 8255 8369
spec 8362 7350 8370
subst 8337 8339 8244 8359 8371
refl 8333
law 8373
subst 8336 8332 8244 8372 8374
+ 8272 1
+ 8267 8360
= 8376 8377
spec 8368 8256 8369
spec 8378 7350 8379
subst 8331 8333 8245 8375 8380
refl 8327
law 8382
subst 8330 8326 8245 8381 8383
+ 8273 1
+ 8267 8376
= 8385 8386
spec 8368 8257 8369
spec 8387 7350 8388
subst 8325 8327 8246 8384 8389
refl 8321
law 8391
subst 8324 8320 8246 8390 8392
+ 8274 1
+ 8267 8385
= 8394 8395
spec 8368 8258 8369
spec 8396 7350 8397
subst 8319 8321 8247 8393 8398
refl 8315
law 8400
subst 8318 8314 8247 8399 8401
+ 8275 1
+ 8267 8394
= 8403 8404
spec 8368 8259 8369
spec 8405 7350 8406
subst 8313 8315 8248 8402 8407
refl 8308
law 8409
subst 8312 8307 8248 8408 8410
+ 8276 1
+ 8267 8403
= 8412 8413
spec 8368 8260 8369
spec 8414 7350 8415
subst 8306 8308 8249 8411 8416
refl 8302
law 8418
subst 8305 8301 8249 8417 8419
+ 8277 1
+ 112 8412
= 8421 8422
+ 127 5
+ 8424 1
+ 127 8
= 8425 8426
all 8427
spec 23 17 3582
spec 8428 8261 8429
spec 8423 7350 8430
subst 8300 8302 8250 8420 8431
refl 8296
law 8433
subst 8299 8295 8250 8432 8434
+ 8278 1
+ 112 8421
= 8436 8437
spec 8428 8262 8429
spec 8438 7350 8439
subst 8294 8296 8251 8435 8440
refl 8290
law 8442
subst 8293 8289 8251 8441 8443
+ 8279 1
+ 112 8436
= 8445 8446
spec 8428 8263 8429
spec 8447 7350 8448
subst 8288 8290 8252 8444 8449
refl 8284
law 8451
subst 8287 8283 8252 8450 8452
+ 8280 1
+ 112 8445
= 8454 8455
spec 8428 8264 8429
spec 8456 7350 8457
subst 8282 8284 8253 8453 8458
+ 8265 7333
+ 8280 7335
= 8461 8454
= 7335 1
* 7071 3880
* 7073 3882
= 8465 7448
refl 8464
law 8467
subst 8466 3880 112 3887 8468
= 7335 7478
refl 7333
law 8471
subst 8470 844 7071 7187 8472
subst 8463 8464 7431 8469 8473
subst 8463 7431 7350 7453 8474
refl 8460
law 8476
subst 8462 7333 7350 8475 8477
+ 1 7335
= 7336 8479
+ 8240 8240
+ 527 8481
+ 527 8482
+ 527 8483
+ 527 8484
+ 527 8485
+ 527 8486
+ 51 8487
+ 51 8488
+ 51 8489
+ 51 8490
* 8491 17
+ 8268 8268
+ 534 8493
+ 534 8494
+ 534 8495
+ 534 8496
+ 534 8497
+ 534 8498
+ 51 8499
+ 51 8500
+ 51 8501
+ 51 8502
* 8503 112
= 8504 1
* 8490 17
+ 2805 8506
* 8502 112
+ 3223 8508
= 8509 1
+ 17 8506
+ 112 8508
= 8512 113
= 8508 1
* 8489 17
+ 2805 8515
* 8501 112
+ 3223 8517
= 8518 1
+ 17 8515
+ 112 8517
= 8521 113
= 8517 1
* 8488 17
+ 2805 8524
* 8500 112
+ 3223 8526
= 8527 1
+ 17 8524
+ 112 8526
= 8530 113
= 8526 1
* 8487 17
+ 2805 8533
* 8499 112
+ 3223 8535
= 8536 1
+ 17 8533
+ 112 8535
= 8539 113
= 8535 1
* 8486 17
+ 4004 8542
* 534 112
* 8498 112
+ 8544 8545
= 8546 1
+ 8239 8542
+ 8267 8545
= 8549 8311
= 8545 1
* 8485 17
+ 4004 8552
* 8497 112
+ 8544 8554
= 8555 1
+ 8239 8552
+ 8267 8554
= 8558 8311
= 8554 1
* 8484 17
+ 4004 8561
* 8496 112
+ 8544 8563
= 8564 1
+ 8239 8561
+ 8267 8563
= 8567 8311
= 8563 1
* 8483 17
+ 4004 8570
* 8495 112
+ 8544 8572
= 8573 1
+ 8239 8570
+ 8267 8572
= 8576 8311
= 8572 1
* 8482 17
+ 4004 8579
* 8494 112
+ 8544 8581
= 8582 1
+ 8239 8579
+ 8267 8581
= 8585 8311
= 8581 1
* 8481 17
+ 4004 8588
* 8493 112
+ 8544 8590
= 8591 1
+ 8239 8588
+ 8267 8590
= 8594 8311
= 8590 1
* 8240 17
+ 8597 8597
* 8268 112
+ 8599 8599
= 8600 1
+ 8241 8597
+ 8269 8599
= 8603 8344
= 8599 1
* 527 8239
* 534 8267
= 8607 1
* 8239 527
* 8267 1
* 112 7249
= 8610 8611
* 3464 1
* 127 59
= 8613 8614
all 8615
spec 86 17 3582
spec 8616 527 8617
spec 8612 527 8618
* 4004 527
* 8544 534
= 8621 7250
spec 7251 17 7252
refl 8620
law 8624
subst 8622 4004 8239 8623 8625
= 1 8621
* 8544 1
* 534 253
= 8628 8629
* 4359 1
* 705 59
= 8631 8632
all 8633
spec 86 527 3582
spec 8634 17 8635
spec 8630 527 8636
subst 8627 8620 8606 8637 8625
subst 8608 8620 8609 8626 8638
subst 8608 8609 8241 8619 8639
* 527 4004
* 534 8544
= 8642 7249
refl 8641
law 8644
subst 8643 4004 8239 8623 8645
* 8268 1
* 534 7249
= 8647 8648
spec 8634 527 8635
spec 8649 17 8650
subst 8605 8641 8606 8646 8651
subst 8605 8606 8241 8640 8652
refl 8602
law 8654
subst 8604 8597 8241 8653 8655
+ 1 8599
= 8600 8657
refl 8598
law 8659
subst 8658 8597 8241 8653 8660
subst 8601 8602 8255 8656 8661
* 8493 1
+ 8647 8647
= 8663 8664
+ 8347 5
* 8666 1
* 8347 1
+ 8668 59
= 8667 8669
all 8670
spec 80 8240 3582
spec 8671 8240 8672
spec 8665 17 8673
subst 8596 8598 8255 8662 8674
refl 8593
law 8676
subst 8595 8588 8255 8675 8677
+ 1 8590
= 8591 8679
refl 8589
law 8681
subst 8680 4004 8239 8623 8682
subst 8592 8593 8256 8678 8683
* 8494 1
+ 7249 8663
= 8685 8686
spec 7271 8481 7272
spec 8687 17 8688
subst 8587 8589 8256 8684 8689
refl 8584
law 8691
subst 8586 8579 8256 8690 8692
+ 1 8581
= 8582 8694
refl 8580
law 8696
subst 8695 4004 8239 8623 8697
subst 8583 8584 8257 8693 8698
* 8495 1
+ 7249 8685
= 8700 8701
spec 7271 8482 7272
spec 8702 17 8703
subst 8578 8580 8257 8699 8704
refl 8575
law 8706
subst 8577 8570 8257 8705 8707
+ 1 8572
= 8573 8709
refl 8571
law 8711
subst 8710 4004 8239 8623 8712
subst 8574 8575 8258 8708 8713
* 8496 1
+ 7249 8700
= 8715 8716
spec 7271 8483 7272
spec 8717 17 8718
subst 8569 8571 8258 8714 8719
refl 8566
law 8721
subst 8568 8561 8258 8720 8722
+ 1 8563
= 8564 8724
refl 8562
law 8726
subst 8725 4004 8239 8623 8727
subst 8565 8566 8259 8723 8728
* 8497 1
+ 7249 8715
= 8730 8731
spec 7271 8484 7272
spec 8732 17 8733
subst 8560 8562 8259 8729 8734
refl 8557
law 8736
subst 8559 8552 8259 8735 8737
+ 1 8554
= 8555 8739
refl 8553
law 8741
subst 8740 4004 8239 8623 8742
subst 8556 8557 8260 8738 8743
* 8498 1
+ 7249 8730
= 8745 8746
spec 7271 8485 7272
spec 8747 17 8748
subst 8551 8553 8260 8744 8749
refl 8548
law 8751
subst 8550 8542 8260 8750 8752
+ 1 8545
= 8546 8754
refl 8543
law 8756
subst 8755 4004 8239 8623 8757
subst 8547 8548 8261 8753 8758
* 8499 1
+ 7249 8745
= 8760 8761
spec 7271 8486 7272
spec 8762 17 8763
subst 8541 8543 8261 8759 8764
refl 8538
law 8766
subst 8540 8533 8261 8765 8767
+ 1 8535
= 8536 8769
spec 56 17 3582
refl 8534
law 8772
subst 8770 2805 17 8771 8773
subst 8537 8538 8262 8768 8774
* 8500 1
+ 55 8760
= 8776 8777
spec 3731 8487 3732
spec 8778 17 8779
subst 8532 8534 8262 8775 8780
refl 8529
law 8782
subst 8531 8524 8262 8781 8783
+ 1 8526
= 8527 8785
refl 8525
law 8787
subst 8786 2805 17 8771 8788
subst 8528 8529 8263 8784 8789
* 8501 1
+ 55 8776
= 8791 8792
spec 3731 8488 3732
spec 8793 17 8794
subst 8523 8525 8263 8790 8795
refl 8520
law 8797
subst 8522 8515 8263 8796 8798
+ 1 8517
= 8518 8800
refl 8516
law 8802
subst 8801 2805 17 8771 8803
subst 8519 8520 8264 8799 8804
* 8502 1
+ 55 8791
= 8806 8807
spec 3731 8489 3732
spec 8808 17 8809
subst 8514 8516 8264 8805 8810
refl 8511
law 8812
subst 8513 8506 8264 8811 8813
+ 1 8508
= 8509 8815
refl 8507
law 8817
subst 8816 2805 17 8771 8818
subst 8510 8511 8265 8814 8819
* 8503 1
+ 55 8806
= 8821 8822
spec 3731 8490 3732
spec 8823 17 8824
subst 8505 8507 8265 8820 8825
= 7001 2648
= 7000 1
+ 51 7071
* 7015 8829
+ 51 7073
* 7019 8831
= 8832 1
+ 51 8486
+ 51 8834
+ 8829 8835
+ 51 8498
+ 51 8837
+ 8831 8838
= 8839 1
+ 7071 8835
+ 51 8841
+ 7073 8838
+ 51 8843
= 8844 231
= 8843 1
+ 527 8835
+ 51 8847
+ 534 8838
+ 51 8849
= 8850 231
= 8849 1
+ 527 8834
+ 51 8853
+ 534 8837
+ 51 8855
= 8856 231
spec 7086 8486 7093
refl 8854
law 8859
subst 8857 8853 8488 8858 8860
spec 7086 8834 7093
subst 8852 8854 8489 8861 8862
refl 8848
law 8864
subst 8851 8847 8489 8863 8865
spec 7099 8835 7105
subst 8846 8848 8490 8866 8867
refl 8842
law 8869
subst 8845 8841 8490 8868 8870
+ 8831 1
+ 51 7098
= 8872 8873
spec 7103 7071 7104
spec 8874 8835 8875
subst 8840 8842 8491 8871 8876
* 51 8829
* 7014 8829
+ 8878 8879
* 51 8831
* 7018 8831
+ 8881 8882
= 8883 1
+ 8829 8879
+ 8831 8882
= 8886 8872
= 8882 1
+ 8829 8485
+ 8831 8497
= 8890 1
+ 7071 8485
+ 51 8892
+ 7073 8497
+ 51 8894
= 8895 231
spec 7099 8485 7105
refl 8893
law 8898
subst 8896 8892 8834 8897 8899
spec 8874 8485 8875
subst 8891 8893 8835 8900 8901
* 7013 8829
+ 8878 8903
* 7017 8831
+ 8881 8905
= 8906 1
+ 8829 8903
+ 8831 8905
= 8909 8872
= 8905 1
+ 527 8240
+ 527 8912
+ 8913 8913
+ 534 8268
+ 534 8915
+ 8916 8916
= 8917 1
+ 8912 8913
+ 527 8919
+ 8915 8916
+ 534 8921
= 8922 7039
= 8921 1
+ 8240 8913
+ 527 8925
+ 8268 8916
+ 534 8927
= 8928 7039
= 8927 1
+ 8240 8912
+ 527 8931
+ 8268 8915
+ 534 8933
= 8934 7039
+ 8268 7039
+ 8268 1
+ 534 8937
= 8936 8938
+ 8347 8
+ 8347 1
+ 5 8941
= 8940 8942
all 8943
spec 34 8240 3582
spec 8944 527 8945
spec 8939 8240 8946
refl 8932
law 8948
subst 8935 8931 8482 8947 8949
spec 8939 8912 8946
subst 8930 8932 8483 8950 8951
refl 8926
law 8953
subst 8929 8925 8483 8952 8954
+ 8915 1
= 8956 8938
+ 7266 1
= 8958 7087
all 8959
spec 23 527 3582
spec 8960 8240 8961
spec 8957 8913 8962
subst 8924 8926 8484 8955 8963
refl 8920
law 8965
subst 8923 8919 8484 8964 8966
+ 8916 1
+ 534 8956
= 8968 8969
spec 8960 8912 8961
spec 8970 8913 8971
subst 8918 8920 8485 8967 8972
* 527 8829
+ 8974 8974
* 534 8831
+ 8976 8976
= 8977 1
+ 8913 8974
+ 8916 8976
= 8980 8968
= 8976 1
* 527 51
* 527 7071
+ 8983 8984
* 534 51
* 534 7073
+ 8986 8987
= 8988 1
+ 527 8984
+ 534 8987
= 8991 7039
= 8987 1
+ 8983 8240
+ 8986 8268
+ 1 8268
= 8995 8996
spec 53 527 3582
refl 8994
law 8999
subst 8997 8983 527 8998 9000
* 534 231
+ 8986 7249
= 9002 9003
* 705 8
+ 4359 7268
= 9005 9006
all 9007
spec 74 527 3582
spec 9008 51 9009
spec 9004 527 9010
subst 8993 8994 8912 9001 9011
refl 8990
law 9013
subst 8992 8984 8912 9012 9014
+ 1 8987
= 8988 9016
refl 8985
law 9018
subst 9017 8983 527 8998 9019
subst 8989 8990 8913 9015 9020
spec 9004 7071 9010
subst 8982 8985 8913 9021 9022
refl 8979
law 9024
subst 8981 8974 8913 9023 9025
+ 1 8976
= 8977 9027
refl 8975
law 9029
subst 9028 8974 8913 9023 9030
subst 8978 8979 8914 9026 9031
spec 7265 8829 7273
subst 8911 8975 8914 9032 9033
subst 8911 8914 8485 8973 9034
refl 8908
law 9036
subst 8910 8903 8485 9035 9037
+ 1 8905
= 8906 9039
= 8881 1
+ 4933 7108
+ 4933 7110
= 9043 1
+ 51 7108
+ 51 7110
= 9046 231
refl 9045
law 9048
subst 9047 7108 7071 7143 9049
= 9043 7147
refl 9042
law 9052
subst 9051 4933 51 5010 9053
subst 9044 9045 8829 9050 9054
spec 7135 7071 7141
subst 9041 9042 8829 9055 9056
refl 8904
law 9058
subst 9040 8878 8829 9057 9059
subst 8907 8908 8889 9038 9060
spec 7287 8829 7288
subst 8888 8904 8889 9061 9062
subst 8888 8889 8835 8902 9063
refl 8885
law 9065
subst 8887 8879 8835 9064 9066
+ 1 8882
= 8883 9068
refl 8880
law 9070
subst 9069 8878 8829 9057 9071
subst 8884 8885 8836 9067 9072
spec 7302 8829 7303
subst 8833 8880 8836 9073 9074
subst 8833 8836 8491 8877 9075
* 7015 6974
* 7019 5190
= 9078 7300
= 5190 1
+ 7071 51
+ 7073 51
= 9082 1
+ 51 2457
+ 51 7168
= 9085 231
refl 9084
law 9087
subst 9086 2457 7071 7167 9088
spec 7099 51 7105
subst 9083 9084 8829 9089 9090
s 7071
= 1 9082
s 8224
+ 7073 0
s 9095
= 9096 193
refl 9094
law 9098
subst 9097 8224 7071 8226 9099
addS 7071 0
law 9101
subst 9083 9094 9092 9100 9102
refl 9081
law 9104
subst 9093 9081 9092 9103 9105
= 5190 193
refl 6974
law 9108
subst 9107 844 7071 7187 9109
subst 9080 9092 9081 9106 9110
subst 9080 9081 8829 9091 9111
refl 9077
law 9113
subst 9079 6974 8829 9112 9114
* 1 5190
= 7000 9116
refl 6997
law 9118
subst 9117 6937 7015 7213 9119
subst 8828 9077 8830 9115 9120
subst 8828 8830 8491 9076 9121
refl 6998
law 9123
subst 8827 6997 8491 9122 9124
subst 7002 8492 8265 8826 9125
refl 7334
law 9127
subst 8480 6998 8265 9126 9128
subst 7337 8460 8266 8478 9129
subst 7337 8266 8253 8459 9130
subst 8254 7334 8253 9131 9128
+ 8265 7312
+ 8280 7330
= 9134 8454
refl 9133
law 9136
subst 9135 7312 7350 7458 9137
= 7331 7462
refl 7313
law 9140
subst 9139 6998 8265 9126 9141
subst 7332 9133 8266 9138 9142
subst 7332 8266 8253 8459 9143
subst 7332 8253 7334 9132 9144
subst 7332 7334 7314 8238 9145
mp 7315 7329 9146
subst 7002 7003 6999 7311 9147
= 1 7001
subst 9149 6998 8265 9126 9124
+ 17 8239
+ 17 9151
* 9152 7015
+ 112 8267
+ 112 9154
* 9155 7019
= 9156 1
+ 8239 8239
+ 17 9158
+ 17 9159
+ 17 8259
+ 17 9161
+ 9160 9162
+ 8267 8267
+ 112 9164
+ 112 9165
+ 112 8274
+ 112 9167
+ 9166 9168
= 9169 1
+ 9159 9162
+ 17 9171
+ 9165 9168
+ 112 9173
= 9174 113
= 9173 1
+ 9158 9162
+ 17 9177
+ 9164 9168
+ 112 9179
= 9180 113
= 9179 1
+ 17 8260
+ 17 9183
+ 8239 9184
+ 112 8275
+ 112 9186
+ 8267 9187
= 9188 1
+ 8239 9183
+ 17 9190
+ 8267 9186
+ 112 9192
= 9193 113
+ 8267 113
+ 112 8311
= 9195 9196
+ 8363 1
+ 5 9198
= 8366 9199
all 9200
spec 34 8239 3582
spec 9201 17 9202
spec 9197 8260 9203
refl 9191
law 9205
subst 9194 9190 8262 9204 9206
spec 9197 9183 9203
subst 9189 9191 8263 9207 9208
+ 8239 9162
+ 8239 9210
+ 8267 9168
+ 8267 9212
= 9213 8311
= 9212 1
+ 8239 9161
+ 17 9216
+ 8267 9167
+ 112 9218
= 9219 113
spec 9197 8259 9203
refl 9217
law 9222
subst 9220 9216 9183 9221 9223
spec 9197 9161 9203
subst 9215 9217 9184 9224 9225
refl 9211
law 9227
subst 9214 9210 9184 9226 9228
+ 9164 1
+ 8267 8311
= 9230 9231
spec 8368 8239 8369
spec 9232 9162 9233
subst 9182 9211 9185 9229 9234
subst 9182 9185 8263 9209 9235
refl 9178
law 9237
subst 9181 9177 8263 9236 9238
+ 9165 1
+ 112 9230
= 9240 9241
spec 8428 9158 8429
spec 9242 9162 9243
subst 9176 9178 8264 9239 9244
refl 9172
law 9246
subst 9175 9171 8264 9245 9247
+ 9166 1
+ 112 9240
= 9249 9250
spec 8428 9159 8429
spec 9251 9162 9252
subst 9170 9172 8265 9248 9253
* 17 7015
* 9151 7015
+ 9255 9256
* 112 7019
* 9154 7019
+ 9258 9259
= 9260 1
+ 9160 9256
+ 9166 9259
= 9263 9249
= 9259 1
+ 9160 8257
+ 9166 8272
= 9267 1
+ 9159 8257
+ 17 9269
+ 9165 8272
+ 112 9271
= 9272 113
= 9271 1
+ 9158 8257
+ 17 9275
+ 9164 8272
+ 112 9277
= 9278 113
spec 9232 8257 9233
refl 9276
law 9281
subst 9279 9275 8259 9280 9282
spec 9242 8257 9243
subst 9274 9276 9161 9283 9284
refl 9270
law 9286
subst 9273 9269 9161 9285 9287
spec 9251 8257 9252
subst 9268 9270 9162 9288 9289
* 8239 7015
+ 9255 9291
* 8267 7019
+ 9258 9293
= 9294 1
+ 9160 9291
+ 9166 9293
= 9297 9249
= 9293 1
* 8239 51
* 8239 7014
+ 9300 9301
* 8267 51
* 8267 7018
+ 9303 9304
= 9305 1
+ 8239 9301
+ 8267 9304
= 9308 8311
= 9304 1
* 8239 7013
+ 9300 9311
* 8267 7017
+ 9303 9313
= 9314 1
+ 8239 9311
+ 8267 9313
= 9317 8311
= 9313 1
+ 8609 8609
* 8267 534
+ 9321 9321
= 9322 1
+ 8241 8609
+ 8269 9321
= 9325 8344
refl 9324
law 9327
subst 9326 8609 8241 8619 9328
+ 1 9321
= 9322 9330
refl 9320
law 9332
subst 9331 8609 8241 8619 9333
subst 9323 9324 8255 9329 9334
* 8267 7039
+ 9321 8610
= 9336 9337
* 8363 8
* 8363 5
* 8363 1
+ 9340 9341
= 9339 9342
all 9343
spec 74 8239 3582
spec 9344 527 9345
spec 9338 527 9346
subst 9319 9320 8255 9335 9347
refl 9316
law 9349
subst 9318 9311 8255 9348 9350
+ 1 9313
= 9314 9352
spec 53 8239 3582
refl 9312
law 9355
subst 9353 9300 8239 9354 9356
subst 9315 9316 8256 9351 9357
* 8267 231
+ 9303 8610
= 9359 9360
spec 9344 51 9345
spec 9361 7013 9362
subst 9310 9312 8256 9358 9363
refl 9307
law 9365
subst 9309 9301 8256 9364 9366
+ 1 9304
= 9305 9368
refl 9302
law 9370
subst 9369 9300 8239 9354 9371
subst 9306 9307 8257 9367 9372
spec 9361 7014 9362
subst 9299 9302 8257 9373 9374
refl 9296
law 9376
subst 9298 9291 8257 9375 9377
+ 1 9293
= 9294 9379
= 9258 1
* 17 7014
+ 3647 9382
* 112 7018
+ 3880 9384
= 9385 1
+ 17 9382
+ 112 9384
= 9388 113
= 9384 1
* 17 7013
+ 3647 9391
* 112 7017
+ 3880 9393
= 9394 1
+ 17 9391
+ 112 9393
= 9397 113
* 112 7039
+ 8267 253
= 9399 9400
* 127 8
+ 3464 3627
= 9402 9403
all 9404
spec 74 17 3582
spec 9405 527 9406
spec 9401 527 9407
refl 9396
law 9409
subst 9398 9391 9158 9408 9410
+ 1 9393
= 9394 9412
spec 53 17 3582
refl 9392
law 9415
subst 9413 3647 17 9414 9416
subst 9395 9396 9159 9411 9417
* 112 231
+ 3880 253
= 9419 9420
spec 9405 51 9406
spec 9421 7013 9422
subst 9390 9392 9159 9418 9423
refl 9387
law 9425
subst 9389 9382 9159 9424 9426
+ 1 9384
= 9385 9428
refl 9383
law 9430
subst 9429 3647 17 9414 9431
subst 9386 9387 9160 9427 9432
spec 9421 7014 9422
subst 9381 9383 9160 9433 9434
refl 9292
law 9436
subst 9380 9255 9160 9435 9437
subst 9295 9296 9266 9378 9438
* 9154 1
+ 253 8610
= 9440 9441
* 8424 1
+ 3627 59
= 9443 9444
all 9445
spec 80 17 3582
spec 9446 8239 9447
spec 9442 7015 9448
subst 9265 9292 9266 9439 9449
subst 9265 9266 9162 9290 9450
refl 9262
law 9452
subst 9264 9256 9162 9451 9453
+ 1 9259
= 9260 9455
refl 9257
law 9457
subst 9456 9255 9160 9435 9458
subst 9261 9262 9163 9454 9459
* 9155 1
+ 253 9440
= 9461 9462
spec 9446 9151 9447
spec 9463 7015 9464
subst 9157 9257 9163 9460 9465
subst 9157 9163 8265 9254 9466
* 9152 6937
* 9155 2745
= 9469 9461
refl 9468
law 9471
subst 9470 6937 7015 7213 9472
* 1 2745
= 6995 9474
= 6979 1
* 8829 17
* 8831 112
= 9478 1
* 7071 17
+ 2805 9480
* 7073 112
+ 3223 9482
= 9483 1
+ 17 9480
+ 112 9482
= 9486 113
= 9482 1
+ 2805 4004
+ 3223 8544
= 9490 1
+ 17 4004
+ 112 8544
= 9493 113
refl 9492
law 9495
subst 9494 4004 8239 8623 9496
+ 1 8544
= 9490 9498
refl 9489
law 9500
subst 9499 2805 17 8771 9501
subst 9491 9492 9151 9497 9502
spec 7450 17 7451
subst 9488 9489 9151 9503 9504
refl 9485
law 9506
subst 9487 9480 9151 9505 9507
+ 1 9482
= 9483 9509
refl 9481
law 9511
subst 9510 2805 17 8771 9512
subst 9484 9485 9152 9508 9513
* 8831 1
+ 55 7448
= 9515 9516
spec 3731 7071 3732
spec 9517 17 9518
subst 9479 9481 9152 9514 9519
= 6979 2648
refl 6975
law 9522
subst 9521 6974 8829 9112 9523
subst 9476 9477 9152 9520 9524
* 6975 6937
refl 9526
law 9527
subst 9475 6975 9152 9525 9528
subst 6996 9468 9153 9473 9529
subst 6996 9153 8265 9467 9530
subst 6996 8265 6998 9150 9531
subst 6996 6998 6999 9148 9532
subst 6994 6937 193 3582 9533
mp 6978 6992 9534
mp 6976 3582 9535
intro 9536
gen 9537
mp 6940 6973 9538
intro 9539
dne 9540
mp 6936 3582 9541
intro 9542
gen 9543
mp 6933 6934 9544
intro 9545
dne 9546
intro 9547
intro 9548
intro 9549
intro 9550
intro 9551
gen 9552
gen 9553
gen 9554
gen 9555
gen 9556
gen 9557
gen 9558
mp 3341 6931 9559
intro 9560
+ 576 112
= 9562 1222
imp 3130 2291
imp 3198 2298
imp 9565 89
imp 9566 89
imp 3174 9567
imp 9568 89
imp 9569 89
imp 3137 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 3135 9584
imp 9585 89
imp 9564 9586
imp 9587 89
= 7 2875
imp 9589 89
all 9590
imp 9591 89
+ 2880 5
= 705 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9592 9598
imp 9599 89
* 2656 69
+ 9601 3077
= 3075 9602
imp 9600 9603
imp 3069 9604
imp 9588 9605
imp 9563 9606
all 9607
all 9608
all 9609
all 9610
imp 3557 9611
imp 3088 9612
all 9613
= 2 576
imp 9615 89
all 9616
imp 9617 89
= 1452 1022
* 1022 69
+ 7582 9620
* 1543 69
+ 9622 7330
= 9621 9623
imp 4839 9624
imp 3069 9625
imp 7566 9626
imp 9619 9627
all 9628
all 9629
all 9630
all 9631
imp 9618 9632
ind 3088
* 3072 5
* 1222 2658
+ 9635 9636
* 1543 2658
+ 9638 3077
= 9637 9639
spec 1614 17 3582
mp 7566 9641 3582
subst 4214 17 51 9642 4216
* 1222 55
+ 9635 9644
* 1543 55
+ 9646 3077
= 9645 9647
imp 5899 1306
imp 5980 1378
imp 9650 89
imp 9651 89
imp 5945 9652
imp 9653 89
imp 9654 89
imp 5906 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 5904 9669
imp 9670 89
imp 9649 9671
imp 9672 89
imp 6040 2291
imp 6119 2298
imp 9675 89
imp 9676 89
imp 6084 9677
imp 9678 89
imp 9679 89
imp 6047 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 6045 9694
imp 9695 89
imp 9674 9696
imp 9697 89
imp 8016 3471
imp 9698 9699
imp 8103 104
imp 6352 9701
all 9702
spec 2289 1022 3582
spec 9703 5 9704
spec 9700 127 9705
imp 4941 2291
imp 1667 2298
imp 9708 89
imp 9709 89
imp 4982 9710
imp 9711 89
imp 9712 89
imp 4947 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 4946 9727
imp 9728 89
imp 9707 9729
imp 9730 89
= 127 1
+ 0 127
= 1 9733
spec 3 112 3582
refl 1452
law 9736
subst 9734 1452 112 9735 9737
subst 9732 1452 1022 3582 9738
subst 9731 112 1022 9739 3582
mp 9673 9706 9740
mp 6004 9741 3582
subst 4785 5 127 9742 4931
* 1222 4786
+ 3073 9744
* 1543 4786
+ 9746 3077
= 9745 9747
* 51 705
s 9749
= 169 9750
imp 9751 89
all 9752
imp 9753 89
* 1 9750
+ 9755 17
= 794 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9754 9761
imp 9762 89
= 7 9750
imp 9764 89
all 9765
imp 9766 89
+ 9755 5
= 794 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9767 9773
imp 9774 89
imp 9775 104
imp 9763 9776
all 9777
= 7 3105
imp 9779 89
all 9780
imp 9781 89
+ 3110 5
= 1036 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 9782 9788
imp 9789 89
imp 9790 104
imp 3118 9791
all 9792
all 9793
= 1179 477
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
imp 475 9799
imp 9800 89
= 1179 632
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 631 9806
imp 9807 89
imp 9808 104
imp 9801 9809
all 9810
all 9811
all 9812
spec 645 527 3582
spec 9813 379 9814
spec 9794 0 9815
spec 9778 1 9816
spec 4870 0 9817
mp 4839 9818 3582
mp 7923 9819 3582
subst 4448 1 0 9820 4457
* 3072 0
+ 9822 9744
= 9823 1
* 1543 3853
+ 9825 7330
= 1 9747
= 9747 1
+ 0 7355
spec 3 7355 3582
+ 0 7330
+ 0 3077
= 9832 2
= 3077 1
+ 51 705
* 9835 379
= 9836 1
* 705 379
+ 4786 9838
= 9839 1
+ 379 9838
= 9841 2820
* 1 705
= 7268 9843
spec 66 534 3582
spec 9844 127 9845
refl 7438
law 9847
subst 9842 7242 7041 9846 9848
+ 1 9838
= 9839 9850
spec 56 127 3582
refl 7435
law 9853
subst 9851 3853 127 9852 9854
subst 9840 7438 7355 9849 9855
* 9835 1
+ 55 7268
= 9857 9858
spec 3731 534 3732
spec 9859 127 9860
subst 9837 7435 7355 9856 9861
= 3077 3710
= 1222 1
+ 1 705
= 7088 9865
spec 15 534 3582
spec 9866 51 9867
+ 705 51
= 1 9869
= 9869 1
+ 705 0
s 9872
= 9873 193
add0 534
law 9875
refl 7174
law 9877
subst 9874 7173 534 9876 9878
addS 534 0
law 9880
subst 9871 7174 1022 9879 9881
refl 7168
law 9883
subst 9870 7168 1022 9882 9884
subst 9864 7168 7073 9868 9885
refl 7330
law 9887
subst 9863 1022 7073 9886 9888
subst 9834 7432 7355 9862 9889
refl 9831
law 9891
subst 9833 7330 7355 9890 9892
+ 1 3077
= 9747 9894
= 9746 1
* 0 127
spec 49 127 3582
* 0 3853
* 0 4786
= 9900 48
refl 9899
law 9902
subst 9901 3853 127 9852 9903
* 1 4786
= 9746 9905
= 1543 1
* 7070 0
mul0 7070
law 9909
* 1 0
= 1543 9911
refl 1543
law 9913
subst 9912 732 7070 7208 9914
subst 9907 9908 0 9910 9915
refl 9825
law 9917
subst 9906 1543 0 9916 9918
subst 9896 9899 9897 9904 9919
subst 9896 9897 0 9898 9920
refl 9826
law 9922
subst 9895 9825 0 9921 9923
subst 9828 9831 9829 9893 9924
subst 9828 9829 7355 9830 9925
subst 9827 9826 7355 9926 9923
* 1022 3853
+ 0 9928
+ 0 9744
= 9930 2
= 9744 1
* 7073 3853
* 9835 4786
= 9934 9857
refl 9933
law 9936
subst 9935 3853 127 9852 9937
= 9744 9905
refl 9928
law 9940
subst 9939 1022 7073 9886 9941
subst 9932 9933 7432 9938 9942
subst 9932 7432 7355 9862 9943
refl 9929
law 9945
subst 9931 9928 7355 9944 9946
+ 1 9744
= 9823 9948
* 7000 0
= 9822 1
* 8503 0
mul0 8503
law 9953
= 9822 9911
= 3072 1
+ 705 705
+ 51 9957
+ 51 9958
+ 51 9835
* 9959 9960
= 9961 1
+ 8347 8347
+ 705 9963
+ 705 9964
+ 705 9965
+ 705 9966
+ 705 9967
+ 51 9968
+ 51 9969
+ 9960 9970
= 9971 1
+ 9835 9970
+ 51 9973
= 9974 231
= 9973 1
+ 705 9970
+ 51 9977
= 9978 231
= 9977 1
+ 705 9969
+ 51 9981
= 9982 231
+ 705 231
+ 51 7088
= 9984 9985
+ 794 8
+ 794 1
+ 5 9988
= 9987 9989
all 9990
spec 34 534 3582
spec 9991 51 9992
spec 9986 8498 9993
refl 8856
law 9995
subst 9983 8855 8500 9994 9996
spec 9986 8837 9993
subst 9980 8856 8501 9997 9998
refl 8850
law 10000
subst 9979 8849 8501 9999 10001
+ 9835 1
= 10003 9985
spec 7103 534 7104
spec 10004 8838 10005
subst 9976 8850 8502 10002 10006
refl 8844
law 10008
subst 9975 8843 8502 10007 10009
+ 9960 1
+ 51 10003
= 10011 10012
spec 7103 7073 7104
spec 10013 8838 10014
subst 9972 8844 8503 10010 10015
* 51 9960
* 9958 9960
+ 10017 10018
= 10019 1
+ 9960 10018
= 10021 10011
= 10018 1
+ 9960 9967
= 10024 1
+ 9835 9967
+ 51 10026
= 10027 231
spec 10004 8497 10005
refl 8895
law 10030
subst 10028 8894 8837 10029 10031
spec 10013 8497 10014
subst 10025 8895 8838 10032 10033
* 9957 9960
+ 10017 10035
= 10036 1
+ 9960 10035
= 10038 10011
= 10035 1
+ 705 8347
+ 705 10041
+ 10042 10042
= 10043 1
+ 10041 10042
+ 705 10045
= 10046 7088
= 10045 1
+ 8347 10042
+ 705 10049
= 10050 7088
= 10049 1
+ 8347 10041
+ 705 10053
= 10054 7088
+ 8347 7088
+ 705 8941
= 10056 10057
* 794 794
+ 10059 8
+ 10059 1
+ 5 10061
= 10060 10062
all 10063
spec 34 8268 3582
spec 10064 534 10065
spec 10058 8268 10066
refl 8934
law 10068
subst 10055 8933 8494 10067 10069
spec 10058 8915 10066
subst 10052 8934 8495 10070 10071
refl 8928
law 10073
subst 10051 8927 8495 10072 10074
+ 10041 1
= 10076 10057
+ 794 5
+ 10078 1
= 10079 9987
all 10080
spec 23 534 3582
spec 10081 8268 10082
spec 10077 8916 10083
subst 10048 8928 8496 10075 10084
refl 8922
law 10086
subst 10047 8921 8496 10085 10087
+ 10042 1
+ 705 10076
= 10089 10090
spec 10081 8915 10082
spec 10091 8916 10092
subst 10044 8922 8497 10088 10093
* 705 9960
+ 10095 10095
= 10096 1
+ 10042 10095
= 10098 10089
= 10095 1
* 705 51
* 705 9835
+ 10101 10102
= 10103 1
+ 705 10102
= 10105 7088
= 10102 1
+ 10101 8347
+ 1 8347
= 10108 10109
spec 53 534 3582
refl 8995
law 10112
subst 10110 8986 534 10111 10113
* 705 231
+ 10101 7268
= 10115 10116
* 794 8
* 794 5
* 794 1
+ 10119 10120
= 10118 10121
all 10122
spec 74 534 3582
spec 10123 51 10124
spec 10117 534 10125
subst 10107 8995 8915 10114 10126
refl 8991
law 10128
subst 10106 8987 8915 10127 10129
+ 1 10102
= 10103 10131
refl 8988
law 10133
subst 10132 8986 534 10111 10134
subst 10104 8991 8916 10130 10135
spec 10117 7073 10125
subst 10100 8988 8916 10136 10137
refl 8980
law 10139
subst 10099 8976 8916 10138 10140
+ 1 10095
= 10096 10142
refl 8977
law 10144
subst 10143 8976 8916 10138 10145
subst 10097 8980 8917 10141 10146
* 9957 1
+ 7268 7268
= 10148 10149
* 10078 1
+ 10120 59
= 10151 10152
all 10153
spec 80 534 3582
spec 10154 534 10155
spec 10150 8831 10156
subst 10040 8977 8917 10147 10157
subst 10040 8917 8497 10094 10158
refl 8909
law 10160
subst 10039 8905 8497 10159 10161
+ 1 10035
= 10036 10163
= 10017 1
* 51 9835
+ 4933 10166
= 10167 1
+ 51 10166
= 10169 231
= 10166 1
+ 4933 9749
= 10172 1
+ 51 9749
= 10174 231
spec 56 534 3582
refl 7121
law 10177
subst 10175 4842 534 10176 10178
+ 1 9749
= 10172 10180
refl 7118
law 10182
subst 10181 4933 51 5010 10183
subst 10173 7121 7073 10179 10184
spec 7135 534 7141
subst 10171 7118 7073 10185 10186
refl 9046
law 10188
subst 10170 7110 7073 10187 10189
+ 1 10166
= 10167 10191
refl 9043
law 10193
subst 10192 4933 51 5010 10194
subst 10168 9046 8831 10190 10195
spec 7135 7073 7141
subst 10165 9043 8831 10196 10197
refl 8906
law 10199
subst 10164 8881 8831 10198 10200
subst 10037 8909 8890 10162 10201
* 9958 1
+ 55 10148
= 10203 10204
spec 3731 7017 3732
spec 10205 8831 10206
subst 10023 8906 8890 10202 10207
subst 10023 8890 8838 10034 10208
refl 8886
law 10210
subst 10022 8882 8838 10209 10211
+ 1 10018
= 10019 10213
refl 8883
law 10215
subst 10214 8881 8831 10198 10216
subst 10020 8886 8839 10212 10217
* 9959 1
+ 55 10203
= 10219 10220
spec 3731 7018 3732
spec 10221 8831 10222
subst 9962 8883 8839 10218 10223
subst 9962 8839 8503 10016 10224
* 9959 3071
= 10226 10219
= 3071 1
+ 9835 51
= 10229 1
+ 51 9869
= 10231 231
refl 9085
law 10233
subst 10232 7168 7073 9868 10234
spec 10004 51 10005
subst 10230 9085 8831 10235 10236
s 7073
= 1 10229
+ 9835 0
s 10240
= 10241 193
add0 7073
law 10243
refl 9096
law 10245
subst 10242 9095 7073 10244 10246
addS 7073 0
law 10248
subst 10230 9096 10238 10247 10249
refl 9082
law 10251
subst 10239 9082 10238 10250 10252
= 3071 193
refl 5190
law 10255
subst 10254 1022 7073 9886 10256
subst 10228 10238 9082 10253 10257
subst 10228 9082 8831 10237 10258
refl 9078
law 10260
subst 10227 5190 8831 10259 10261
* 1 3071
= 3072 10263
= 3070 1
* 7070 9835
= 10266 1
+ 9835 9835
= 10268 1
+ 705 9835
+ 51 10270
= 10271 231
spec 9986 534 9993
refl 7082
law 10274
subst 10272 7081 7018 10273 10275
spec 10004 7073 10005
subst 10269 7082 7019 10276 10277
+ 10166 10166
= 10279 1
+ 9835 10166
= 10281 10003
refl 7114
law 10283
subst 10282 7110 7073 10187 10284
= 10279 10191
refl 7111
law 10287
subst 10286 7110 7073 10187 10288
subst 10280 7114 7077 10285 10289
spec 7155 7073 7156
subst 10267 7111 7077 10290 10291
subst 10267 7077 7019 10278 10292
* 7070 1222
= 10294 7153
refl 7161
law 10296
subst 10295 1022 7073 9886 10297
* 1 1222
= 3070 10299
refl 2745
law 10301
subst 10300 732 7070 7208 10302
subst 10265 7161 7074 10298 10303
subst 10265 7074 7019 10293 10304
refl 7000
law 10306
subst 10264 2745 7019 10305 10307
subst 9956 9078 8832 10262 10308
subst 9956 8832 8503 10225 10309
refl 9950
law 10311
subst 9955 7000 8503 10310 10312
subst 9951 9952 0 9954 10313
+ 9950 9928
refl 10315
law 10316
subst 9949 9950 0 10314 10317
subst 9824 9929 9829 9947 10318
subst 9824 9829 7355 9830 10319
subst 9824 7355 9826 9927 10320
subst 9748 0 1 9821 10321
subst 9648 127 5 9743 10322
subst 9640 51 17 9643 10323
intro 10324
intro 10325
intro 10326
intro 10327
gen 10328
gen 10329
gen 10330
gen 10331
intro 10332
mp 9633 9634 10333
+ 2381 1
= 10335 527
imp 10336 89
all 10337
imp 10338 89
imp 10339 191
= 1030 2204
imp 10341 89
all 10342
imp 10343 89
= 1035 2214
* 732 1076
= 169 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 772
all 10351
all 10352
s 3013
* 10354 5
s 10355
= 1046 10356
imp 10357 89
all 10358
imp 10359 89
* 1 10356
+ 10361 379
= 17 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
imp 10360 10367
imp 10368 89
imp 10369 89
imp 10353 10370
imp 10371 89
imp 10372 89
imp 748 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 1112 1272
imp 10382 89
imp 10383 89
imp 10381 10384
imp 10385 89
imp 10386 89
imp 10345 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10344 10401
imp 10402 89
imp 10340 10403
imp 10404 89
imp 10405 89
all 10406
spec 2190 127 3582
* 7692 5
* 1187 363
+ 10409 10410
* 3124 363
+ 10412 7697
= 10411 10413
s 6937
+ 10415 1
= 10416 844
imp 10417 89
all 10418
imp 10419 89
imp 10420 191
= 4610 6937
imp 10422 89
all 10423
imp 10424 89
+ 1187 112
= 10426 6034
= 169 5917
imp 10428 89
all 10429
imp 10430 89
imp 10431 772
all 10432
all 10433
s 2747
* 10435 5
s 10436
= 1046 10437
imp 10438 89
all 10439
imp 10440 89
* 1 10437
+ 10442 379
= 17 10443
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
imp 10441 10448
imp 10449 89
imp 10450 89
imp 10434 10451
imp 10452 89
imp 10453 89
imp 748 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
= 169 5916
imp 10463 89
all 10464
imp 10465 89
imp 10466 772
all 10467
all 10468
* 7966 5
s 10470
= 577 10471
imp 10472 89
all 10473
imp 10474 89
* 1 10471
+ 10476 127
= 17 10477
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 10475 10482
imp 10483 89
imp 10484 89
imp 10469 10485
imp 10486 89
imp 10487 89
imp 748 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 1272
imp 10497 89
imp 10498 89
imp 10462 10499
imp 10500 89
imp 10501 89
imp 10427 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10425 10516
imp 10517 89
imp 10421 10518
imp 10519 89
imp 10520 89
all 10521
spec 2190 576 3582
* 7747 17
* 1321 3454
+ 10524 10525
* 6937 3454
+ 10527 7752
= 10526 10528
* 1222 1047
s 10530
= 7 10531
imp 10532 89
all 10533
imp 10534 89
* 1 10531
+ 10536 5
= 1076 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10535 10542
imp 10543 89
imp 10544 89
all 10545
* 168 1076
s 10547
= 7 10548
imp 10549 89
all 10550
imp 10551 89
* 1 10548
+ 10553 5
= 1038 10554
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
imp 10552 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
= 5226 333
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 322 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
all 10574
spec 350 1084 3582
spec 10575 1179 10576
spec 10564 527 10577
* 7783 112
* 1721 3854
+ 10579 10580
* 2745 3854
+ 10582 7787
= 10581 10583
* 1222 1076
s 10585
= 7 10586
imp 10587 89
all 10588
imp 10589 89
* 1 10586
+ 10591 5
= 1038 10592
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
imp 10590 10597
imp 10598 89
imp 10599 89
all 10600
* 168 1038
s 10602
= 7 10603
imp 10604 89
all 10605
imp 10606 89
* 1 10603
+ 10608 5
= 5226 10609
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 10607 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
= 5510 333
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 322 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
all 10629
spec 350 1047 3582
spec 10630 1084 10631
spec 10619 527 10632
* 7967 127
* 1085 4302
+ 10634 10635
* 3070 4302
* 1085 794
+ 10637 10638
= 10636 10639
* 1321 1084
s 10641
= 7 10642
imp 10643 89
all 10644
imp 10645 89
* 1 10642
+ 10647 5
= 1047 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10646 10653
imp 10654 89
imp 10655 89
all 10656
* 168 1047
s 10658
= 7 10659
imp 10660 89
all 10661
imp 10662 89
* 1 10659
+ 10664 5
= 1076 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10663 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
= 1038 333
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 322 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
all 10685
spec 350 1179 3582
spec 10686 1036 10687
spec 10675 705 10688
* 8053 379
* 1048 4322
+ 10690 10691
* 6034 4322
* 1048 1036
+ 10693 10694
= 10692 10695
* 1048 3454
+ 10692 10697
+ 10695 10697
= 10698 10699
* 8118 527
* 705 534
* 5916 10702
+ 10701 10703
+ 10704 1
* 2755 10702
* 5916 1179
+ 10706 10707
+ 10708 1
= 10705 10709
= 10704 10708
imp 10710 10711
* 5760 6092
* 10713 534
* 794 705
* 5759 10715
+ 10714 10716
+ 10717 1
= 10718 8
= 10717 5
imp 10719 10720
all 10721
spec 40 10692 3582
spec 10722 10695 10723
spec 10712 10697 10724
* 5916 3854
+ 10704 10726
= 10727 1
+ 1 69
* 8053 10729
+ 10730 10691
+ 10731 10697
* 8118 2871
+ 10733 10703
+ 10734 10726
= 10735 1
+ 8054 10697
* 8053 69
+ 10738 10691
+ 10737 10739
* 8118 5
+ 10741 10726
* 8118 363
+ 10743 10703
+ 10742 10744
= 10745 1
* 2214 3454
+ 10747 10694
+ 10748 10739
* 2130 3854
+ 10750 10707
+ 10751 10744
= 10752 1
+ 10747 10738
+ 10754 10691
+ 10755 10694
+ 10750 10743
+ 10757 10703
+ 10758 10707
= 10759 1
+ 10693 10697
+ 10761 10694
+ 10706 10726
+ 10763 10707
= 10764 1
* 127 1047
* 112 10766
* 527 534
* 534 794
* 527 10769
* 1036 1047
+ 1036 10771
+ 10770 10772
+ 10770 10773
+ 10768 10774
+ 10768 10775
+ 10767 10776
+ 3846 10777
+ 10708 10726
= 1 10779
= 10779 1
+ 3846 10767
+ 10776 10782
* 534 705
* 705 1036
* 534 10785
* 1179 1076
+ 1179 10787
+ 10786 10788
+ 10786 10789
+ 10784 10790
+ 10784 10791
* 379 1076
* 127 10793
+ 3883 10794
+ 10792 10795
= 10796 1
+ 10767 10775
+ 3846 10798
+ 10768 10799
+ 10794 10791
+ 3883 10801
+ 10784 10802
= 10803 1
+ 10768 10798
+ 3846 10805
+ 10784 10801
+ 3883 10807
+ 3883 1
= 10808 10809
+ 10794 1
+ 10784 10811
+ 10784 1
+ 10794 10813
= 10812 10814
* 705 794
+ 10816 8
+ 10816 1
+ 5 10818
= 10817 10819
all 10820
spec 34 10768 3582
spec 10821 10767 10822
spec 10815 10775 10823
refl 10806
law 10825
subst 10810 10805 10777 10824 10826
+ 10784 10809
+ 3883 10813
= 10828 10829
spec 10821 3846 10822
spec 10830 10798 10831
subst 10804 10806 10778 10827 10832
+ 10775 10782
+ 10768 10834
+ 10791 10795
+ 10784 10836
= 10837 10813
= 10836 1
+ 10767 10774
+ 3846 10840
+ 10768 10841
+ 10794 10790
+ 3883 10843
+ 10784 10844
= 10845 1
+ 10768 10840
+ 3846 10847
+ 10784 10843
+ 3883 10849
= 10850 10809
spec 10815 10774 10823
refl 10848
law 10853
subst 10851 10847 10798 10852 10854
spec 10830 10840 10831
subst 10846 10848 10799 10855 10856
+ 10774 10782
+ 10768 10858
+ 10790 10795
+ 10784 10860
= 10861 10813
= 10860 1
+ 10767 10773
+ 3846 10864
+ 10770 10865
+ 10794 10789
+ 3883 10867
+ 10786 10868
= 10869 1
+ 10770 10864
+ 3846 10871
+ 10786 10867
+ 3883 10873
= 10874 10809
+ 10786 10811
+ 10786 1
+ 10794 10877
= 10876 10878
* 794 1179
* 705 10880
+ 10881 8
+ 10881 1
+ 5 10883
= 10882 10884
all 10885
spec 34 10770 3582
spec 10886 10767 10887
spec 10879 10773 10888
refl 10872
law 10890
subst 10875 10871 10840 10889 10891
+ 10786 10809
+ 3883 10877
= 10893 10894
spec 10886 3846 10887
spec 10895 10864 10896
subst 10870 10872 10841 10892 10897
+ 10773 10782
+ 10770 10899
+ 10789 10795
+ 10786 10901
= 10902 10877
= 10901 1
+ 10767 10772
+ 3846 10905
+ 10770 10906
+ 10794 10788
+ 3883 10908
+ 10786 10909
= 10910 1
+ 10770 10905
+ 3846 10912
+ 10786 10908
+ 3883 10914
= 10915 10809
spec 10879 10772 10888
refl 10913
law 10918
subst 10916 10912 10864 10917 10919
spec 10895 10905 10896
subst 10911 10913 10865 10920 10921
+ 10772 10782
+ 10770 10923
+ 10788 10795
+ 10786 10925
= 10926 10877
= 10925 1
+ 10767 10771
+ 3846 10929
+ 1036 10930
+ 10794 10787
+ 3883 10932
+ 1179 10933
= 10934 1
+ 1036 10929
+ 3846 10936
+ 1179 10932
+ 3883 10938
= 10939 10809
+ 1179 10811
+ 10794 6755
= 10941 10942
+ 1084 8
+ 5 6791
= 10944 10945
all 10946
spec 34 1036 3582
spec 10947 10767 10948
spec 10943 10771 10949
refl 10937
law 10951
subst 10940 10936 10905 10950 10952
+ 1179 10809
+ 3883 6755
= 10954 10955
spec 10947 3846 10948
spec 10956 10929 10957
subst 10935 10937 10906 10953 10958
+ 10771 10782
+ 1036 10960
+ 10787 10795
+ 1179 10962
= 10963 6755
= 10962 1
+ 10771 10767
+ 3846 10966
+ 10787 10794
+ 3883 10968
= 10969 10809
+ 10787 1
+ 1 10787
= 10971 10972
spec 15 10771 3582
spec 10973 10767 10974
refl 10967
law 10976
subst 10970 10966 10929 10975 10977
+ 10787 10809
+ 3883 10971
= 10979 10980
* 1084 1038
+ 10982 8
+ 10982 1
+ 5 10984
= 10983 10985
all 10986
spec 34 10771 3582
spec 10987 3846 10988
spec 10981 10767 10989
subst 10965 10967 10930 10978 10990
refl 10961
law 10992
subst 10964 10960 10930 10991 10993
+ 10788 1
+ 1179 10971
= 10995 10996
+ 1084 5
+ 10998 1
= 10999 10944
all 11000
spec 23 1036 3582
spec 11001 10771 11002
spec 10997 10782 11003
subst 10928 10961 10931 10994 11004
subst 10928 10931 10906 10959 11005
refl 10924
law 11007
subst 10927 10923 10906 11006 11008
+ 10789 1
+ 10786 10995
= 11010 11011
+ 10881 5
+ 11013 1
= 11014 10882
all 11015
spec 23 10770 3582
spec 11016 10772 11017
spec 11012 10782 11018
subst 10904 10924 10907 11009 11019
subst 10904 10907 10865 10922 11020
refl 10900
law 11022
subst 10903 10899 10865 11021 11023
+ 10790 1
+ 10786 11010
= 11025 11026
spec 11016 10773 11017
spec 11027 10782 11028
subst 10863 10900 10866 11024 11029
subst 10863 10866 10841 10898 11030
refl 10859
law 11032
subst 10862 10858 10841 11031 11033
+ 10791 1
+ 10784 11025
= 11035 11036
+ 10816 5
+ 11038 1
= 11039 10817
all 11040
spec 23 10768 3582
spec 11041 10774 11042
spec 11037 10782 11043
subst 10839 10859 10842 11034 11044
subst 10839 10842 10799 10857 11045
refl 10835
law 11047
subst 10838 10834 10799 11046 11048
+ 10792 1
+ 10784 11035
= 11050 11051
spec 11041 10775 11042
spec 11052 10782 11053
subst 10797 10835 10800 11049 11054
subst 10797 10800 10778 10833 11055
+ 10776 10697
+ 10792 10726
= 11058 11050
= 10726 1
+ 51 1047
* 11061 3846
+ 51 1076
* 11063 3883
= 11064 1
* 51 3846
* 1047 3846
+ 11066 11067
* 51 3883
* 1076 3883
+ 11069 11070
= 11071 1
+ 3846 11067
+ 3883 11070
= 11074 10809
= 11070 1
* 1047 127
* 112 11077
* 1076 379
* 127 11079
= 11080 3627
* 1076 1
* 1 1076
= 11082 11083
spec 66 1047 3582
spec 11084 127 11085
refl 11078
law 11087
subst 11081 11077 10766 11086 11088
* 112 1047
* 11090 127
* 127 1076
* 11092 1
* 127 11082
= 11093 11094
* 3895 1
* 379 59
= 11096 11097
all 11098
spec 86 112 3582
spec 11099 1047 11100
spec 11095 127 11101
* 1047 112
* 11103 127
* 1076 127
* 11105 379
= 11106 3710
spec 11084 112 11085
refl 11104
law 11109
subst 11107 11103 11090 11108 11110
= 1 11106
* 11105 1
* 1076 3627
= 11113 11114
* 1038 5
* 11116 1
* 1038 59
= 11117 11118
all 11119
spec 86 1047 3582
spec 11120 112 11121
spec 11115 127 11122
subst 11112 11104 11067 11123 11110
subst 11076 11104 11091 11111 11124
subst 11076 11091 11078 11102 11125
subst 11076 11078 10767 11089 11126
refl 11073
law 11128
subst 11075 11067 10767 11127 11129
+ 1 11070
= 11071 11131
spec 56 3846 3582
refl 11068
law 11134
subst 11132 11066 3846 11133 11135
subst 11072 11073 10782 11130 11136
* 11063 1
+ 55 11082
= 11138 11139
spec 3731 1047 3732
spec 11140 3846 11141
subst 11065 11068 10782 11137 11142
* 11061 3454
* 11063 3854
= 11145 11138
refl 11144
law 11147
subst 11146 3454 3846 3860 11148
* 1 3854
= 10726 11150
= 5916 1
+ 1047 51
+ 1076 1
+ 1 1076
= 11154 11155
spec 15 1047 3582
spec 11156 51 11157
+ 1076 51
= 1 11159
= 11159 1
+ 1047 0
s 11162
+ 1076 0
s 11164
= 11165 193
add0 1047
law 11167
refl 11163
law 11169
subst 11166 11162 1047 11168 11170
addS 1047 0
law 11172
subst 11161 11163 1048 11171 11173
refl 11153
law 11175
subst 11160 11153 1048 11174 11176
subst 11152 11153 11061 11158 11177
refl 10697
law 11179
subst 11151 1048 11061 11178 11180
subst 11060 11144 11062 11149 11181
subst 11060 11062 10782 11143 11182
refl 11057
law 11184
subst 11059 10697 10782 11183 11185
+ 1 10726
= 10779 11187
= 10708 1
+ 10770 10770
+ 10768 11190
+ 10768 11191
+ 11192 10772
+ 10786 10786
+ 10784 11194
+ 10784 11195
+ 11196 10788
= 11197 1
+ 11191 10772
+ 10768 11199
+ 11195 10788
+ 10784 11201
= 11202 10813
= 11201 1
+ 11190 10772
+ 10768 11205
+ 11194 10788
+ 10784 11207
= 11208 10813
+ 11194 1
+ 10786 10877
= 11210 11211
spec 11016 10770 11017
spec 11212 10772 11213
refl 11206
law 11215
subst 11209 11205 10774 11214 11216
+ 11195 1
+ 10784 11210
= 11218 11219
spec 11041 11190 11042
spec 11220 10772 11221
subst 11204 11206 10775 11217 11222
refl 11200
law 11224
subst 11203 11199 10775 11223 11225
+ 11196 1
+ 10784 11218
= 11227 11228
spec 11041 11191 11042
spec 11229 10772 11230
subst 11198 11200 10776 11226 11231
+ 11192 10694
+ 11196 10707
= 11234 11227
= 10707 1
* 11061 1036
* 11063 1179
= 11238 1
* 51 1036
* 1047 1036
+ 11240 11241
* 51 1179
* 1076 1179
+ 11243 11244
= 11245 1
+ 1036 11241
+ 1179 11244
= 11248 6755
spec 11084 1036 11085
refl 11247
law 11251
subst 11249 11241 10771 11250 11252
+ 1 11244
= 11245 11254
spec 56 1036 3582
refl 11242
law 11257
subst 11255 11240 1036 11256 11258
subst 11246 11247 10772 11253 11259
spec 11140 1036 11141
subst 11239 11242 10772 11260 11261
* 1 1179
= 10707 11263
refl 10694
law 11265
subst 11264 1048 11061 11178 11266
subst 11236 11237 10772 11262 11267
refl 11233
law 11269
subst 11235 10694 10772 11268 11270
+ 1 10707
= 10708 11272
= 10706 1
+ 794 794
+ 51 11275
+ 51 11276
* 11277 10768
+ 1036 1036
+ 51 11279
+ 51 11280
* 11281 10784
= 11282 1
* 51 10768
* 11276 10768
+ 11284 11285
* 51 10784
* 11280 10784
+ 11287 11288
= 11289 1
+ 10768 11285
+ 10784 11288
= 11292 10813
= 11288 1
* 11275 10768
+ 11284 11295
* 11279 10784
+ 11287 11297
= 11298 1
+ 10768 11295
+ 10784 11297
= 11301 10813
= 11297 1
* 794 10768
+ 11304 11304
* 1036 10784
+ 11306 11306
= 11307 1
+ 10770 11304
+ 10786 11306
= 11310 10877
= 11306 1
* 794 534
* 527 11313
* 1036 705
* 534 11315
= 11316 7249
* 1036 1
* 1 1036
= 11318 11319
spec 66 794 3582
spec 11320 534 11321
refl 11314
law 11323
subst 11317 11313 10769 11322 11324
* 527 794
* 11326 534
* 534 1036
* 11328 1
* 534 11318
= 11329 11330
spec 8634 794 8635
spec 11331 534 11332
* 794 527
* 11334 534
* 1036 534
* 11336 705
= 11337 9843
spec 11320 527 11321
refl 11335
law 11340
subst 11338 11334 11326 11339 11341
= 1 11337
* 11336 1
* 1036 7249
= 11344 11345
* 1179 5
* 11347 1
* 1179 59
= 11348 11349
all 11350
spec 86 794 3582
spec 11351 527 11352
spec 11346 534 11353
subst 11343 11335 11304 11354 11341
subst 11312 11335 11327 11342 11355
subst 11312 11327 11314 11333 11356
subst 11312 11314 10770 11325 11357
refl 11309
law 11359
subst 11311 11304 10770 11358 11360
+ 1 11306
= 11307 11362
refl 11305
law 11364
subst 11363 11304 10770 11358 11365
subst 11308 11309 11190 11361 11366
* 11279 1
+ 11318 11318
= 11368 11369
+ 1179 5
* 11371 1
* 1179 1
+ 11373 59
= 11372 11374
all 11375
spec 80 794 3582
spec 11376 794 11377
spec 11370 10768 11378
subst 11303 11305 11190 11367 11379
refl 11300
law 11381
subst 11302 11295 11190 11380 11382
+ 1 11297
= 11298 11384
spec 56 10768 3582
refl 11296
law 11387
subst 11385 11284 10768 11386 11388
subst 11299 11300 11191 11383 11389
* 11280 1
+ 55 11368
= 11391 11392
spec 3731 11275 3732
spec 11393 10768 11394
subst 11294 11296 11191 11390 11395
refl 11291
law 11397
subst 11293 11285 11191 11396 11398
+ 1 11288
= 11289 11400
refl 11286
law 11402
subst 11401 11284 10768 11386 11403
subst 11290 11291 11192 11399 11404
* 11281 1
+ 55 11391
= 11406 11407
spec 3731 11276 3732
spec 11408 10768 11409
subst 11283 11286 11192 11405 11410
* 11277 4322
* 11281 10702
= 11413 11406
spec 9844 527 9845
refl 11412
law 11416
subst 11414 4322 10768 11415 11417
* 1 10702
= 10706 11419
= 2755 1
+ 51 794
* 7070 11422
+ 51 1036
* 7070 11424
= 11425 1
+ 11422 11422
+ 11424 11424
= 11428 1
+ 794 11422
+ 51 11430
+ 1036 11424
+ 51 11432
= 11433 231
+ 1036 231
+ 51 6750
= 11435 11436
+ 1179 8
+ 5 6755
= 11438 11439
all 11440
spec 34 794 3582
spec 11441 51 11442
spec 11437 794 11443
refl 11431
law 11445
subst 11434 11430 11276 11444 11446
+ 11424 1
= 11448 11436
spec 7103 794 7104
spec 11449 11422 11450
subst 11429 11431 11277 11447 11451
* 51 11422
+ 11453 11453
* 51 11424
+ 11455 11455
= 11456 1
+ 11422 11453
+ 11424 11455
= 11459 11448
= 11455 1
* 51 794
+ 4933 11462
+ 4933 11240
= 11464 1
+ 51 11462
+ 51 11240
= 11467 231
spec 56 794 3582
refl 11466
law 11470
subst 11468 11462 794 11469 11471
+ 1 11240
= 11464 11473
refl 11463
law 11475
subst 11474 4933 51 5010 11476
subst 11465 11466 11422 11472 11477
spec 7135 794 7141
subst 11461 11463 11422 11478 11479
refl 11458
law 11481
subst 11460 11453 11422 11480 11482
+ 1 11455
= 11456 11484
refl 11454
law 11486
subst 11485 11453 11422 11480 11487
subst 11457 11458 11427 11483 11488
spec 7155 11422 7156
subst 11426 11454 11427 11489 11490
subst 11426 11427 11277 11452 11491
* 7070 1187
* 7070 1321
= 11494 7153
= 1321 1
+ 1 1036
= 6750 11497
spec 15 794 3582
spec 11498 51 11499
+ 1036 51
= 1 11501
= 11501 1
+ 794 0
s 11504
+ 1036 0
s 11506
= 11507 193
add0 794
law 11509
refl 11505
law 11511
subst 11508 11504 794 11510 11512
addS 794 0
law 11514
subst 11503 11505 1187 11513 11515
refl 2470
law 11517
subst 11502 2470 1187 11516 11518
subst 11496 2470 11422 11500 11519
refl 11493
law 11521
subst 11495 1187 11422 11520 11522
* 1 1321
= 2755 11524
refl 6034
law 11526
subst 11525 732 7070 7208 11527
subst 11421 11493 11423 11523 11528
subst 11421 11423 11277 11492 11529
refl 10693
law 11531
subst 11420 6034 11277 11530 11532
subst 11274 11412 11278 11418 11533
subst 11274 11278 11192 11411 11534
refl 10695
law 11536
subst 11273 10693 11192 11535 11537
subst 11189 11233 11193 11271 11538
subst 11189 11193 10776 11232 11539
refl 10699
law 11541
subst 11188 10695 10776 11540 11542
subst 10781 11057 10783 11186 11543
subst 10781 10783 10778 11056 11544
subst 10780 10699 10778 11545 11542
+ 10767 11192
+ 3846 11547
+ 11548 10772
+ 10794 11196
+ 3883 11550
+ 11551 10788
= 11552 1
+ 11547 10772
+ 3846 11554
+ 11550 10788
+ 3883 11556
= 11557 10809
= 11556 1
+ 10767 11193
+ 10794 11197
= 11561 10811
refl 11560
law 11563
subst 11562 11193 10776 11232 11564
+ 11550 1
+ 10794 11227
= 11566 11567
* 527 1038
* 379 11569
+ 11570 5
+ 11571 1
+ 11570 8
= 11572 11573
all 11574
spec 23 10767 3582
spec 11575 11192 11576
spec 11568 10772 11577
subst 11559 11560 10777 11565 11578
refl 11555
law 11580
subst 11558 11554 10777 11579 11581
+ 11551 1
+ 3883 11566
= 11583 11584
* 379 527
+ 11586 5
+ 11587 1
+ 11586 8
= 11588 11589
all 11590
spec 23 3846 3582
spec 11591 11547 11592
spec 11585 10772 11593
subst 11553 11555 10778 11582 11594
+ 11548 10694
+ 11551 10707
= 11597 11583
refl 11596
law 11599
subst 11598 10694 10772 11268 11600
= 10764 11272
= 10763 1
+ 11192 10782
+ 11196 10795
= 11605 1
+ 10767 11191
+ 3846 11607
+ 10768 11608
+ 10794 11195
+ 3883 11610
+ 10784 11611
= 11612 1
+ 10768 11607
+ 3846 11614
+ 10784 11610
+ 3883 11616
= 11617 10809
spec 10815 11191 10823
refl 11615
law 11620
subst 11618 11614 11547 11619 11621
spec 10830 11607 10831
subst 11613 11615 11548 11622 11623
+ 11191 10782
+ 10768 11625
+ 11195 10795
+ 10784 11627
= 11628 10813
= 11627 1
+ 10767 11190
+ 3846 11631
+ 10768 11632
+ 10794 11194
+ 3883 11634
+ 10784 11635
= 11636 1
+ 10768 11631
+ 3846 11638
+ 10784 11634
+ 3883 11640
= 11641 10809
spec 10815 11190 10823
refl 11639
law 11644
subst 11642 11638 11607 11643 11645
spec 10830 11631 10831
subst 11637 11639 11608 11646 11647
+ 11190 10782
+ 10768 11649
+ 11194 10795
+ 10784 11651
= 11652 10813
= 11651 1
+ 10767 10770
+ 3846 11655
+ 10770 11656
+ 10794 10786
+ 3883 11658
+ 10786 11659
= 11660 1
+ 10770 11655
+ 3846 11662
+ 10786 11658
+ 3883 11664
= 11665 10809
spec 10879 10770 10888
refl 11663
law 11668
subst 11666 11662 11631 11667 11669
spec 10895 11655 10896
subst 11661 11663 11632 11670 11671
+ 10770 10782
+ 10770 11673
+ 10786 10795
+ 10786 11675
= 11676 10877
= 11675 1
+ 10770 10767
+ 3846 11679
+ 10786 10794
+ 3883 11681
= 11682 10809
+ 1 10786
= 10877 11684
spec 15 10770 3582
spec 11685 10767 11686
refl 11680
law 11688
subst 11683 11679 11655 11687 11689
spec 10895 10767 10896
subst 11678 11680 11656 11690 11691
refl 11674
law 11693
subst 11677 11673 11656 11692 11694
spec 11212 10782 11213
subst 11654 11674 11657 11695 11696
subst 11654 11657 11632 11672 11697
refl 11650
law 11699
subst 11653 11649 11632 11698 11700
spec 11220 10782 11221
subst 11630 11650 11633 11701 11702
subst 11630 11633 11608 11648 11703
refl 11626
law 11705
subst 11629 11625 11608 11704 11706
spec 11229 10782 11230
subst 11606 11626 11609 11707 11708
subst 11606 11609 11548 11624 11709
+ 11192 10697
+ 11196 10726
= 11712 11227
refl 11711
law 11714
subst 11713 10697 10782 11183 11715
= 10763 11187
refl 10761
law 11718
subst 11717 10693 11192 11535 11719
subst 11603 11711 11604 11716 11720
subst 11603 11604 11548 11710 11721
refl 10762
law 11723
subst 11602 10761 11548 11722 11724
subst 10765 11596 11549 11601 11725
subst 10765 11549 10778 11595 11726
subst 10765 10778 10699 11546 11727
= 11272 10764
= 1 10758
= 10758 1
+ 2138 51
* 732 11732
* 1187 11733
* 11734 69
* 2214 11735
+ 11736 10738
+ 2214 51
* 732 11738
* 11739 1222
* 11740 69
* 1048 11741
+ 11737 11742
* 1321 11739
* 11744 363
* 2130 11745
+ 11746 10743
+ 2130 51
* 732 11748
* 11749 1187
* 11750 363
* 5916 11751
+ 11747 11752
= 11753 1
* 2214 11734
+ 11755 8053
* 1048 11740
+ 11756 11757
* 11758 69
* 2130 11744
+ 11760 8118
* 5916 11750
+ 11761 11762
* 11763 363
= 11764 1
* 6034 11740
* 1048 11734
+ 11766 11767
* 11768 69
* 2755 11750
* 5916 11744
+ 11770 11771
* 11772 363
= 11773 1
* 6034 11741
* 1048 11735
+ 11775 11776
* 2755 11751
* 5916 11745
+ 11778 11779
* 5916 1
+ 10706 11781
= 11780 11782
= 1 3854
= 2646 11745
* 1187 17
* 1321 112
= 1 11787
+ 3021 1
= 11789 1036
imp 11790 89
all 11791
imp 11792 89
imp 11793 1028
= 6750 2130
imp 11795 89
all 11796
imp 11797 89
+ 1047 112
= 11799 2917
* 732 5595
= 169 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 772
all 11806
all 11807
* 732 5226
s 11809
* 11810 5
s 11811
= 1046 11812
imp 11813 89
all 11814
imp 11815 89
* 1 11812
+ 11817 379
= 17 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11816 11823
imp 11824 89
imp 11825 89
imp 11808 11826
imp 11827 89
imp 11828 89
imp 748 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
= 169 5595
imp 11838 89
all 11839
imp 11840 89
imp 11841 772
all 11842
all 11843
* 5907 5
s 11845
= 577 11846
imp 11847 89
all 11848
imp 11849 89
* 1 11846
+ 11851 127
= 17 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 11850 11857
imp 11858 89
imp 11859 89
imp 11844 11860
imp 11861 89
imp 11862 89
imp 748 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 1152
imp 11872 89
imp 11873 89
imp 11837 11874
imp 11875 89
imp 11876 89
imp 11800 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11798 11891
imp 11892 89
imp 11794 11893
imp 11894 89
* 1321 1038
s 11896
= 680 11897
imp 11898 89
all 11899
imp 11900 89
* 1 11897
+ 11902 112
= 5226 11903
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
imp 11901 11908
imp 11909 89
= 6750 1076
imp 11911 89
all 11912
imp 11913 89
= 6755 1038
imp 11915 89
all 11916
imp 11917 89
* 1721 5226
s 11919
= 577 11920
imp 11921 89
all 11922
imp 11923 89
* 1 11920
+ 11925 127
= 5510 11926
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 11924 11931
imp 11932 89
+ 2383 1
= 11934 1179
imp 11935 89
all 11936
imp 11937 89
imp 11938 191
= 6755 2206
imp 11940 89
all 11941
imp 11942 89
+ 1076 112
= 11944 10346
* 732 5675
= 169 11946
imp 11947 89
all 11948
imp 11949 89
imp 11950 772
all 11951
all 11952
* 732 5510
s 11954
* 11955 5
s 11956
= 1046 11957
imp 11958 89
all 11959
imp 11960 89
* 1 11957
+ 11962 379
= 17 11963
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 11961 11968
imp 11969 89
imp 11970 89
imp 11953 11971
imp 11972 89
imp 11973 89
imp 748 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
= 169 5675
imp 11983 89
all 11984
imp 11985 89
imp 11986 772
all 11987
all 11988
* 6048 5
s 11990
= 577 11991
imp 11992 89
all 11993
imp 11994 89
* 1 11991
+ 11996 127
= 17 11997
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 11995 12002
imp 12003 89
imp 12004 89
imp 11989 12005
imp 12006 89
imp 12007 89
imp 748 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12016 1272
imp 12017 89
imp 12018 89
imp 11982 12019
imp 12020 89
imp 12021 89
imp 11945 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 11943 12036
imp 12037 89
imp 11939 12038
imp 12039 89
= 11787 1
imp 12040 12041
imp 11933 12042
imp 11918 12043
= 6791 5226
imp 12045 89
all 12046
imp 12047 89
* 1085 5510
s 12049
= 169 12050
imp 12051 89
all 12052
imp 12053 89
* 1 12050
+ 12055 17
= 5595 12056
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 12054 12061
imp 12062 89
+ 10354 1
= 12064 1084
imp 12065 89
all 12066
imp 12067 89
imp 12068 191
= 6791 3013
imp 12070 89
all 12071
imp 12072 89
+ 1038 112
* 732 1038
= 12074 12075
* 732 6606
= 169 12077
imp 12078 89
all 12079
imp 12080 89
imp 12081 772
all 12082
all 12083
s 11801
* 12085 5
s 12086
= 1046 12087
imp 12088 89
all 12089
imp 12090 89
* 1 12087
+ 12092 379
= 17 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12091 12098
imp 12099 89
imp 12100 89
imp 12084 12101
imp 12102 89
imp 12103 89
imp 748 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
= 169 6606
imp 12113 89
all 12114
imp 12115 89
imp 12116 772
all 12117
all 12118
* 6257 5
s 12120
= 577 12121
imp 12122 89
all 12123
imp 12124 89
* 1 12121
+ 12126 127
= 17 12127
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 12125 12132
imp 12133 89
imp 12134 89
imp 12119 12135
imp 12136 89
imp 12137 89
imp 748 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 12146 1272
imp 12147 89
imp 12148 89
imp 12112 12149
imp 12150 89
imp 12151 89
imp 12076 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12073 12166
imp 12167 89
imp 12069 12168
imp 12169 89
= 1722 1
imp 12170 12171
imp 12063 12172
imp 12048 12173
all 12174
= 113 5510
imp 12176 89
all 12177
imp 12178 89
* 298 5595
s 12180
= 169 12181
imp 12182 89
all 12183
imp 12184 89
* 1 12181
+ 12186 17
= 5675 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 12185 12192
imp 12193 89
imp 12194 2728
imp 12179 12195
all 12196
all 12197
spec 12198 794 3582
spec 12175 17 12199
spec 12044 127 12200
+ 794 705
+ 12202 51
= 12203 11153
+ 1036 794
+ 12205 1
= 12206 11154
= 12205 1076
imp 12207 12208
+ 1179 1036
+ 12210 1
= 12211 8
= 12210 5
imp 12212 12213
all 12214
spec 40 12202 3582
spec 12215 1047 12216
spec 12209 51 12217
+ 12205 51
= 12219 1
+ 1187 705
+ 1321 794
= 12222 1
subst 11160 11153 11061 11158 11176
subst 11152 11061 11153 12224 11178
subst 12223 1048 11153 12225 3582
+ 705 794
+ 51 12227
= 1 12222
+ 11422 705
+ 11424 794
= 12231 1
+ 51 12202
+ 51 12205
= 12234 231
spec 11498 705 11499
refl 12233
law 12237
subst 12235 12202 12227 12236 12238
spec 11449 705 11450
subst 12232 12233 12228 12239 12240
+ 1 794
= 12222 12242
refl 12221
law 12244
subst 12243 1187 11422 11520 12245
subst 12223 12230 12228 12241 12246
subst 12229 12221 12228 12247 12245
+ 12227 51
+ 794 1036
+ 12250 51
= 12251 1
+ 705 11422
+ 794 231
+ 51 9988
= 12254 12255
+ 1036 8
+ 5 6750
= 12257 12258
all 12259
spec 34 705 3582
spec 12260 51 12261
spec 12256 794 12262
+ 705 2470
+ 794 11501
= 12265 9988
refl 12264
law 12267
subst 12266 2470 11422 11500 12268
+ 12250 1
+ 794 6750
= 12270 12271
+ 1036 5
+ 12273 1
= 12274 12257
all 12275
spec 23 705 3582
spec 12276 794 12277
spec 12272 51 12278
subst 12252 12264 12253 12269 12279
subst 12252 12253 12228 12263 12280
+ 1 51
= 12219 12282
refl 12203
law 12284
subst 12283 12202 12227 12236 12285
subst 12220 12249 12228 12281 12286
subst 12220 12228 12221 12248 12287
subst 12220 12221 11153 12226 12288
mp 12204 12218 12289
= 12202 12202
= 6750 12205
imp 12292 89
spec 12293 705 3582
refl 12202
law 12295
mp 12291 12294 12296
intro 12297
subst 6759 12202 1047 12290 12298
mp 11914 12201 12299
mp 11910 12300 3582
mp 11895 12301 3582
refl 11786
law 12303
subst 11788 11786 127 12302 12304
subst 4656 127 11786 12305 4658
* 11787 1
= 12307 11745
* 11733 5
= 1187 193
imp 12310 89
all 12311
= 1222 0
imp 12313 89
spec 198 1222 3582
= 0 1222
= 231 1187
imp 12317 89
all 12318
imp 12319 89
spec 3601 1222 3602
spec 235 705 3582
mp 12320 12321 12322
= 1 1187
refl 1222
law 12325
subst 12324 1222 0 3582 12326
mp 12316 12323 12327
intro 12328
mp 12314 12315 12329
* 11739 17
= 127 12331
* 12331 193
= 3615 12333
* 11749 112
* 12335 193
= 3619 12336
= 379 12335
imp 12337 12338
* 527 193
= 12340 221
imp 12341 4338
all 12342
spec 229 127 3582
spec 12343 12331 12344
spec 12339 1 12345
* 12335 1
= 3709 12347
* 379 1321
= 12349 1
* 2470 127
* 12331 1187
* 11501 379
= 12353 1
* 11739 534
* 11749 1
* 12335 1321
= 12356 12357
= 1 705
= 534 0
imp 11793 12360
* 59 1179
= 12362 17
imp 12363 89
imp 1146 12364
imp 12365 89
imp 12366 89
imp 11871 12367
imp 12368 89
imp 12369 89
imp 11837 12370
imp 12371 89
imp 12372 89
imp 11800 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 11798 12387
imp 12388 89
imp 12361 12389
imp 12390 89
* 1321 5226
s 12392
= 680 12393
imp 12394 89
all 12395
imp 12396 89
* 1 12393
+ 12398 112
= 5510 12399
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
imp 12397 12404
imp 12405 89
= 6750 1038
imp 12407 89
all 12408
imp 12409 89
= 6755 5226
imp 12411 89
all 12412
imp 12413 89
* 1721 5510
s 12415
= 577 12416
imp 12417 89
all 12418
imp 12419 89
* 1 12416
+ 12421 127
= 5595 12422
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 12420 12427
imp 12428 89
imp 12429 12042
imp 12414 12430
= 6791 5510
imp 12432 89
all 12433
imp 12434 89
* 1085 5595
s 12436
= 169 12437
imp 12438 89
all 12439
imp 12440 89
* 1 12437
+ 12442 17
= 5675 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12441 12448
imp 12449 89
imp 12450 12172
imp 12435 12451
all 12452
= 113 5595
imp 12454 89
all 12455
imp 12456 89
* 298 5675
s 12458
= 169 12459
imp 12460 89
all 12461
imp 12462 89
* 1 12459
+ 12464 17
= 6606 12465
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
imp 12463 12470
imp 12471 89
imp 12472 2728
imp 12457 12473
all 12474
all 12475
spec 12476 794 3582
spec 12453 17 12477
spec 12431 534 12478
= 12219 11159
+ 1038 1
= 12211 12481
= 12210 1038
imp 12482 12483
+ 1084 1179
+ 12485 1
= 12486 8
= 12485 5
imp 12487 12488
all 12489
spec 40 12205 3582
spec 12490 1076 12491
spec 12484 51 12492
+ 12210 51
= 12494 1
+ 1721 1036
= 12496 1
= 5759 1
+ 1038 51
= 1 12499
+ 1 1038
= 12481 12501
spec 15 1076 3582
spec 12502 51 12503
refl 11159
law 12505
subst 12500 11159 11063 12504 12506
= 12499 1
+ 1038 0
s 12509
= 12510 193
add0 1076
law 12512
refl 11165
law 12514
subst 12511 11164 1076 12513 12515
addS 1076 0
law 12517
subst 12508 11165 5916 12516 12518
subst 12500 11159 5916 12519 12506
subst 12498 11159 11063 12504 12520
subst 12498 11063 11159 12507 12521
subst 12497 5916 11159 12522 3582
+ 51 12250
= 1 12496
+ 51 1179
+ 12526 1036
= 12527 1
+ 51 12210
= 12529 231
+ 1 1179
= 6755 12531
spec 15 1036 3582
spec 12532 794 12533
refl 12234
law 12535
subst 12530 12205 12250 12534 12536
+ 12526 1
+ 51 6755
= 12538 12539
spec 7103 1036 7104
spec 12540 794 12541
subst 12528 12234 12524 12537 12542
= 12496 11497
= 1721 1
spec 12532 51 12533
= 1 2461
= 2461 1
+ 1179 0
s 12549
= 12550 193
add0 1036
law 12552
refl 11507
law 12554
subst 12551 11506 1036 12553 12555
addS 1036 0
law 12557
subst 12548 11507 1321 12556 12558
refl 11501
law 12560
subst 12547 11501 1321 12559 12561
subst 12545 11501 11424 12546 12562
refl 12222
law 12564
subst 12544 1321 11424 12563 12565
subst 12497 12231 12524 12543 12566
subst 12525 12222 12524 12567 12565
+ 1036 1179
+ 12569 51
= 12570 1
+ 794 11424
spec 11437 1036 11443
+ 1036 2461
= 12574 6750
refl 12265
law 12576
subst 12575 11501 11424 12546 12577
+ 12569 1
+ 1036 6755
= 12579 12580
+ 11371 1
= 12582 11438
all 12583
spec 23 794 3582
spec 12584 1036 12585
spec 12581 51 12586
subst 12571 12265 12572 12578 12587
subst 12571 12572 12524 12573 12588
= 12494 12282
refl 12219
law 12591
subst 12590 12205 12250 12534 12592
subst 12495 12251 12524 12589 12593
subst 12495 12524 12222 12568 12594
subst 12495 12222 11159 12523 12595
mp 12480 12493 12596
= 1 12210
refl 12205
law 12599
subst 12598 12205 12250 12534 12600
= 12250 12250
= 6750 12569
imp 12603 89
spec 12604 1036 3582
refl 12250
law 12606
mp 12602 12605 12607
intro 12608
subst 6759 12250 12205 12601 12609
subst 6759 12205 1076 12597 12610
mp 12410 12479 12611
mp 12406 12612 3582
mp 12391 12613 3582
subst 11788 11786 534 12614 12304
refl 534
law 12616
subst 12359 534 11786 12615 12617
* 11749 11787
= 12619 1
* 17 794
* 17 10059
+ 12622 12622
+ 12622 12623
+ 12622 12624
+ 12621 12625
+ 12621 12626
+ 12621 12627
+ 12621 12628
+ 12621 12629
+ 12621 12630
+ 17 12631
+ 17 12632
= 1 12357
= 12357 1
+ 12621 12621
+ 12621 12636
+ 12621 12637
+ 17 12638
+ 17 12639
* 12640 11422
* 112 1036
+ 12642 12642
+ 12642 12643
+ 12642 12644
+ 112 12645
+ 112 12646
* 12647 11424
= 12648 1
+ 17 12621
+ 17 12630
+ 12650 12651
+ 112 12642
* 1036 1036
* 112 12654
+ 12655 12655
+ 12655 12656
+ 12655 12657
+ 12642 12658
+ 12642 12659
+ 12642 12660
+ 12642 12661
+ 12642 12662
+ 112 12663
+ 12653 12664
= 12665 1
+ 12621 12651
+ 17 12667
+ 12642 12664
+ 112 12669
= 12670 113
+ 12642 113
+ 12642 1
+ 112 12673
= 12672 12674
* 127 1179
+ 12676 8
+ 12676 1
+ 5 12678
= 12677 12679
all 12680
spec 34 12621 3582
spec 12681 17 12682
spec 12675 12630 12683
refl 12668
law 12685
subst 12671 12667 12632 12684 12686
+ 12653 1
= 12688 12674
spec 8428 12621 8429
spec 12689 12651 12690
subst 12666 12668 12633 12687 12691
* 17 11422
* 12639 11422
+ 12693 12694
* 112 11424
* 12646 11424
+ 12696 12697
= 12698 1
+ 12650 12694
+ 12653 12697
= 12701 12688
= 12697 1
+ 12650 12629
spec 12689 12629 12690
* 12638 11422
+ 12693 12706
* 12645 11424
+ 12696 12708
= 12709 1
+ 12650 12706
+ 12653 12708
= 12712 12688
= 12708 1
+ 12621 12622
+ 12621 12624
+ 12621 12716
+ 12621 12717
+ 12715 12718
+ 12642 12655
+ 12642 12657
+ 12642 12721
+ 12642 12722
+ 12720 12723
= 12724 1
+ 12622 12718
+ 12621 12726
+ 12655 12723
+ 12642 12728
= 12729 12673
= 12728 1
+ 12622 12717
+ 12621 12732
+ 12655 12722
+ 12642 12734
= 12735 12673
= 12734 1
+ 12622 12716
+ 12621 12738
+ 12655 12721
+ 12642 12740
= 12741 12673
+ 12655 12673
+ 12655 1
+ 12642 12744
= 12743 12745
* 1179 1179
* 127 12747
+ 12748 8
+ 12748 1
+ 5 12750
= 12749 12751
all 12752
spec 34 12622 3582
spec 12753 12621 12754
spec 12746 12624 12755
refl 12739
law 12757
subst 12742 12738 12626 12756 12758
spec 12746 12716 12755
subst 12737 12739 12627 12759 12760
refl 12733
law 12762
subst 12736 12732 12627 12761 12763
spec 12746 12717 12755
subst 12731 12733 12628 12764 12765
refl 12727
law 12767
subst 12730 12726 12628 12766 12768
+ 12720 1
= 12770 12745
+ 12676 5
+ 12772 1
= 12773 12677
all 12774
spec 23 12621 3582
spec 12775 12622 12776
spec 12771 12718 12777
subst 12725 12727 12629 12769 12778
* 12621 11422
* 12637 11422
+ 12780 12781
* 12642 11424
* 12644 11424
+ 12783 12784
= 12785 1
+ 12715 12781
+ 12720 12784
= 12788 12770
= 12784 1
+ 12621 12623
+ 12621 12791
+ 12715 12792
+ 12642 12656
+ 12642 12794
+ 12720 12795
= 12796 1
+ 12622 12792
+ 12621 12798
+ 12655 12795
+ 12642 12800
= 12801 12673
= 12800 1
+ 12622 12791
+ 12621 12804
+ 12655 12794
+ 12642 12806
= 12807 12673
spec 12746 12623 12755
refl 12805
law 12810
subst 12808 12804 12716 12809 12811
spec 12746 12791 12755
subst 12803 12805 12717 12812 12813
refl 12799
law 12815
subst 12802 12798 12717 12814 12816
spec 12771 12792 12777
subst 12797 12799 12718 12817 12818
* 12636 11422
+ 12780 12820
* 12643 11424
+ 12783 12822
= 12823 1
+ 12715 12820
+ 12720 12822
= 12826 12770
= 12822 1
+ 12715 12715
+ 12720 12720
= 12830 1
+ 12622 12715
+ 12621 12832
+ 12655 12720
+ 12642 12834
= 12835 12673
spec 12746 12622 12755
refl 12833
law 12838
subst 12836 12832 12791 12837 12839
spec 12771 12715 12777
subst 12831 12833 12792 12840 12841
+ 12780 12780
+ 12783 12783
= 12844 1
+ 12715 12780
+ 12720 12783
= 12847 12770
= 12783 1
* 12621 51
* 12621 794
+ 12850 12851
* 12642 51
* 12642 1036
+ 12853 12854
= 12855 1
+ 12621 12851
+ 12642 12854
= 12858 12673
* 12642 1
* 112 11318
= 12860 12861
spec 8616 794 8617
spec 12862 794 12863
refl 12857
law 12865
subst 12859 12851 12622 12864 12866
+ 1 12854
= 12855 12868
spec 53 12621 3582
refl 12852
law 12871
subst 12869 12850 12621 12870 12872
subst 12856 12857 12715 12867 12873
* 12642 231
+ 12853 12860
= 12875 12876
* 12676 8
* 12676 5
* 12676 1
+ 12879 12880
= 12878 12881
all 12882
spec 74 12621 3582
spec 12883 51 12884
spec 12877 794 12885
subst 12849 12852 12715 12874 12886
refl 12846
law 12888
subst 12848 12780 12715 12887 12889
+ 1 12783
= 12844 12891
refl 12843
law 12893
subst 12892 12780 12715 12887 12894
subst 12845 12846 12829 12890 12895
* 12643 1
+ 12860 12860
= 12897 12898
* 12772 1
+ 12880 59
= 12900 12901
all 12902
spec 80 12621 3582
spec 12903 12621 12904
spec 12899 11422 12905
subst 12828 12843 12829 12896 12906
subst 12828 12829 12792 12842 12907
refl 12825
law 12909
subst 12827 12820 12792 12908 12910
+ 1 12822
= 12823 12912
refl 12821
law 12914
subst 12913 12780 12715 12887 12915
subst 12824 12825 12793 12911 12916
* 12644 1
+ 12860 12897
= 12918 12919
spec 12903 12636 12904
spec 12920 11422 12921
subst 12790 12821 12793 12917 12922
subst 12790 12793 12718 12819 12923
refl 12787
law 12925
subst 12789 12781 12718 12924 12926
+ 1 12784
= 12785 12928
refl 12782
law 12930
subst 12929 12780 12715 12887 12931
subst 12786 12787 12719 12927 12932
* 12645 1
+ 12860 12918
= 12934 12935
spec 12903 12637 12904
spec 12936 11422 12937
subst 12714 12782 12719 12933 12938
subst 12714 12719 12629 12779 12939
refl 12711
law 12941
subst 12713 12706 12629 12940 12942
+ 1 12708
= 12709 12944
= 12696 1
+ 3647 12621
+ 3880 12642
+ 1 12642
= 12948 12949
refl 12947
law 12951
subst 12950 3647 17 9414 12952
spec 9421 794 9422
subst 12946 12947 12650 12953 12954
refl 12707
law 12956
subst 12945 12693 12650 12955 12957
subst 12710 12711 12704 12943 12958
* 12646 1
+ 253 12934
= 12960 12961
spec 9446 12638 9447
spec 12962 11422 12963
subst 12703 12707 12704 12959 12964
subst 12703 12704 12651 12705 12965
refl 12700
law 12967
subst 12702 12694 12651 12966 12968
+ 1 12697
= 12698 12970
refl 12695
law 12972
subst 12971 12693 12650 12955 12973
subst 12699 12700 12652 12969 12974
* 12647 1
+ 253 12960
= 12976 12977
spec 9446 12639 9447
spec 12978 11422 12979
subst 12649 12695 12652 12975 12980
subst 12649 12652 12633 12692 12981
* 12640 1187
* 12647 1321
= 12984 12976
refl 12983
law 12986
subst 12985 1187 11422 11520 12987
= 12357 11524
= 12335 1
+ 794 11275
+ 794 12991
+ 51 12992
+ 51 12993
* 12994 17
+ 1036 11279
+ 1036 12996
+ 51 12997
+ 51 12998
* 12999 112
= 13000 1
* 12993 17
+ 2805 13002
* 12998 112
+ 3223 13004
= 13005 1
+ 17 13002
+ 112 13004
= 13008 113
= 13004 1
* 12992 17
+ 2805 13011
* 12997 112
+ 3223 13013
= 13014 1
+ 17 13011
+ 112 13013
= 13017 113
= 13013 1
* 794 17
* 12991 17
+ 13020 13021
* 1036 112
* 12996 112
+ 13023 13024
= 13025 1
+ 12621 13021
+ 12642 13024
= 13028 12673
= 13024 1
* 11275 17
+ 13020 13031
* 11279 112
+ 13023 13033
= 13034 1
+ 12621 13031
+ 12642 13033
= 13037 12673
= 13033 1
+ 13020 13020
+ 13023 13023
= 13041 1
+ 12621 13020
+ 12642 13023
= 13044 12673
spec 11320 17 11321
refl 13043
law 13047
subst 13045 13020 12621 13046 13048
+ 1 13023
= 13041 13050
refl 13040
law 13052
subst 13051 13020 12621 13046 13053
subst 13042 13043 12636 13049 13054
spec 11370 17 11378
subst 13039 13040 12636 13055 13056
refl 13036
law 13058
subst 13038 13031 12636 13057 13059
+ 1 13033
= 13034 13061
refl 13032
law 13063
subst 13062 13020 12621 13046 13064
subst 13035 13036 12637 13060 13065
* 12996 1
+ 11318 11368
= 13067 13068
spec 11376 11275 11377
spec 13069 17 13070
subst 13030 13032 12637 13066 13071
refl 13027
law 13073
subst 13029 13021 12637 13072 13074
+ 1 13024
= 13025 13076
refl 13022
law 13078
subst 13077 13020 12621 13046 13079
subst 13026 13027 12638 13075 13080
* 12997 1
+ 11318 13067
= 13082 13083
spec 11376 12991 11377
spec 13084 17 13085
subst 13019 13022 12638 13081 13086
refl 13016
law 13088
subst 13018 13011 12638 13087 13089
+ 1 13013
= 13014 13091
refl 13012
law 13093
subst 13092 2805 17 8771 13094
subst 13015 13016 12639 13090 13095
* 12998 1
+ 55 13082
= 13097 13098
spec 3731 12992 3732
spec 13099 17 13100
subst 13010 13012 12639 13096 13101
refl 13007
law 13103
subst 13009 13002 12639 13102 13104
+ 1 13004
= 13005 13106
refl 13003
law 13108
subst 13107 2805 17 8771 13109
subst 13006 13007 12640 13105 13110
* 12999 1
+ 55 13097
= 13112 13113
spec 3731 12993 3732
spec 13114 17 13115
subst 13001 13003 12640 13111 13116
= 12335 2648
= 11749 1
* 7070 11276
* 7070 11280
= 13121 1
+ 11276 11276
+ 11280 11280
= 13124 1
+ 11275 11276
+ 51 13126
+ 11279 11280
+ 51 13128
= 13129 231
= 13128 1
+ 51 12991
+ 794 13132
spec 11437 12991 11443
+ 794 11276
+ 794 13135
+ 1036 11280
+ 1036 13137
= 13138 6750
spec 11437 11275 11443
refl 13136
law 13141
subst 13139 13135 13132 13140 13142
+ 11279 1
+ 1036 6750
= 13144 13145
spec 12584 794 12585
spec 13146 11276 13147
subst 13131 13136 13133 13143 13148
subst 13131 13133 12993 13134 13149
refl 13127
law 13151
subst 13130 13126 12993 13150 13152
+ 11280 1
+ 51 13144
= 13154 13155
spec 7103 11275 7104
spec 13156 11276 13157
subst 13125 13127 12994 13153 13158
* 51 11276
+ 13160 13160
* 51 11280
+ 13162 13162
= 13163 1
+ 11276 13160
+ 11280 13162
= 13166 13154
= 13162 1
* 51 11275
+ 4933 13169
* 51 11279
+ 4933 13171
= 13172 1
+ 51 13169
+ 51 13171
= 13175 231
= 13171 1
+ 11462 11462
+ 11240 11240
= 13179 1
+ 794 11462
+ 1036 11240
= 13182 6750
refl 13181
law 13184
subst 13183 11462 794 11469 13185
= 13179 11473
refl 13178
law 13188
subst 13187 11462 794 11469 13189
subst 13180 13181 11275 13186 13190
* 51 6750
+ 11240 55
= 13192 13193
spec 7139 794 7140
spec 13194 794 13195
subst 13177 13178 11275 13191 13196
refl 13174
law 13198
subst 13176 13169 11275 13197 13199
+ 1 13171
= 13172 13201
refl 13170
law 13203
subst 13202 4933 51 5010 13204
subst 13173 13174 11276 13200 13205
spec 7135 11275 7141
subst 13168 13170 11276 13206 13207
refl 13165
law 13209
subst 13167 13160 11276 13208 13210
+ 1 13162
= 13163 13212
refl 13161
law 13214
subst 13213 13160 11276 13208 13215
subst 13164 13165 13123 13211 13216
spec 7155 11276 7156
subst 13122 13161 13123 13217 13218
subst 13122 13123 12994 13159 13219
* 7070 11738
* 7070 11748
= 13222 7153
= 11748 1
+ 11275 51
+ 11279 51
= 13226 1
+ 794 2470
+ 1036 11501
= 13229 6750
refl 13228
law 13231
subst 13230 2470 11422 11500 13232
spec 13146 51 13147
subst 13227 13228 11430 13233 13234
subst 13227 11430 11276 11444 13235
= 11748 12282
= 2130 1
* 7070 794
* 7070 1036
= 13240 1
spec 7155 794 7156
subst 13241 13178 11275 13191 13242
= 2130 11319
refl 2214
law 13245
subst 13244 732 7070 7208 13246
subst 13238 13239 11275 13243 13247
refl 11738
law 13249
subst 13237 2214 11275 13248 13250
subst 13224 13225 11276 13236 13251
refl 13221
law 13253
subst 13223 11738 11276 13252 13254
* 1 11748
= 11749 13256
refl 11739
law 13258
subst 13257 732 7070 7208 13259
subst 13119 13221 13120 13255 13260
subst 13119 13120 12994 13220 13261
refl 12331
law 13263
subst 13118 11739 12994 13262 13264
subst 12990 12995 12640 13117 13265
refl 12352
law 13267
subst 12989 12331 12640 13266 13268
subst 12635 12983 12641 12988 13269
subst 12635 12641 12633 12982 13270
subst 12634 12352 12633 13271 13268
* 12994 12650
* 12999 12653
= 13274 1
* 51 12650
* 12993 12650
+ 13276 13277
* 51 12653
* 12998 12653
+ 13279 13280
= 13281 1
+ 12650 13277
+ 12653 13280
= 13284 12688
= 13280 1
* 12992 12650
+ 13276 13287
* 12997 12653
+ 13279 13289
= 13290 1
+ 12650 13287
+ 12653 13289
= 13293 12688
= 13289 1
* 794 12650
* 12991 12650
+ 13296 13297
* 1036 12653
* 12996 12653
+ 13299 13300
= 13301 1
+ 12715 13297
+ 12720 13300
= 13304 12770
= 13300 1
* 11275 12650
+ 13296 13307
* 11279 12653
+ 13299 13309
= 13310 1
+ 12715 13307
+ 12720 13309
= 13313 12770
= 13309 1
+ 13296 13296
+ 13299 13299
= 13317 1
+ 12715 13296
+ 12720 13299
= 13320 12770
= 13299 1
* 794 12621
+ 13020 13323
* 1036 12642
+ 13023 13325
= 13326 1
+ 12621 13323
+ 12642 13325
= 13329 12673
= 13325 1
* 13020 794
* 13023 1036
= 13333 11319
refl 13332
law 13335
subst 13334 13020 12621 13046 13336
= 1 13333
* 13023 1
* 1036 253
= 13339 13340
spec 11351 17 11352
spec 13341 794 13342
subst 13338 13332 13323 13343 13336
subst 13331 13332 12851 13337 13344
subst 13331 12851 12622 12864 13345
refl 13328
law 13347
subst 13330 13323 12622 13346 13348
+ 1 13325
= 13326 13350
refl 13324
law 13352
subst 13351 13020 12621 13046 13353
subst 13327 13328 12715 13349 13354
* 1036 113
+ 13023 11318
= 13356 13357
* 1179 8
+ 11347 11373
= 13359 13360
all 13361
spec 74 794 3582
spec 13362 17 13363
spec 13358 12621 13364
subst 13322 13324 12715 13355 13365
refl 13319
law 13367
subst 13321 13296 12715 13366 13368
+ 1 13299
= 13317 13370
refl 13316
law 13372
subst 13371 13296 12715 13366 13373
subst 13318 13319 12829 13369 13374
spec 11370 12650 11378
subst 13315 13316 12829 13375 13376
subst 13315 12829 12792 12842 13377
refl 13312
law 13379
subst 13314 13307 12792 13378 13380
+ 1 13309
= 13310 13382
refl 13308
law 13384
subst 13383 13296 12715 13366 13385
subst 13311 13312 12793 13381 13386
spec 13069 12650 13070
subst 13306 13308 12793 13387 13388
subst 13306 12793 12718 12819 13389
refl 13303
law 13391
subst 13305 13297 12718 13390 13392
+ 1 13300
= 13301 13394
refl 13298
law 13396
subst 13395 13296 12715 13366 13397
subst 13302 13303 12719 13393 13398
spec 13084 12650 13085
subst 13295 13298 12719 13399 13400
subst 13295 12719 12629 12779 13401
refl 13292
law 13403
subst 13294 13287 12629 13402 13404
+ 1 13289
= 13290 13406
= 13279 1
* 51 12621
+ 2805 13409
* 51 12642
+ 3223 13411
= 13412 1
+ 17 13409
+ 112 13411
= 13415 113
spec 56 12621 3582
refl 13414
law 13418
subst 13416 13409 12621 13417 13419
+ 1 13411
= 13412 13421
refl 13410
law 13423
subst 13422 2805 17 8771 13424
subst 13413 13414 12650 13420 13425
* 51 113
+ 3223 55
= 13427 13428
spec 7139 17 7140
spec 13429 12621 13430
subst 13408 13410 12650 13426 13431
refl 13288
law 13433
subst 13407 13276 12650 13432 13434
subst 13291 13292 12704 13405 13435
spec 13099 12650 13100
subst 13286 13288 12704 13436 13437
subst 13286 12704 12651 12705 13438
refl 13283
law 13440
subst 13285 13277 12651 13439 13441
+ 1 13280
= 13281 13443
refl 13278
law 13445
subst 13444 13276 12650 13432 13446
subst 13282 13283 12652 13442 13447
spec 13114 12650 13115
subst 13275 13278 12652 13448 13449
subst 13275 12652 12633 12692 13450
* 12994 11786
* 12999 11787
= 13453 13112
* 11422 17
* 11424 112
= 13456 1
+ 2805 13020
+ 3223 13023
= 13459 1
+ 17 13020
+ 112 13023
= 13462 113
refl 13461
law 13464
subst 13463 13020 12621 13046 13465
= 13459 13050
refl 13458
law 13468
subst 13467 2805 17 8771 13469
subst 13460 13461 12650 13466 13470
* 11424 1
+ 55 11318
= 13472 13473
spec 3731 794 3732
spec 13474 17 13475
subst 13457 13458 12650 13471 13476
= 11787 2648
subst 13478 1187 11422 11520 12304
subst 12041 13455 12650 13477 13479
refl 13452
law 13481
subst 13454 11786 12650 13480 13482
* 1 11787
= 12619 13484
* 11739 11786
refl 13486
law 13487
subst 13485 11739 12994 13262 13488
subst 12620 13452 13273 13483 13489
subst 12620 13273 12633 13451 13490
subst 12620 12633 12352 13272 13491
subst 12358 11786 534 12618 13492
* 732 11501
s 13494
+ 13495 1
= 13496 11501
imp 13497 89
all 13498
imp 13499 89
imp 13500 1028
+ 11501 1
= 13502 13494
imp 13503 89
all 13504
imp 13505 89
+ 11153 112
* 732 11153
= 13507 13508
+ 5595 51
* 732 13510
= 169 13511
imp 13512 89
all 13513
imp 13514 89
imp 13515 772
all 13516
all 13517
+ 5226 51
* 732 13519
s 13520
* 13521 5
s 13522
= 1046 13523
imp 13524 89
all 13525
imp 13526 89
* 1 13523
+ 13528 379
= 17 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 13527 13534
imp 13535 89
imp 13536 89
imp 13518 13537
imp 13538 89
imp 13539 89
imp 748 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
= 169 13510
imp 13549 89
all 13550
imp 13551 89
imp 13552 772
all 13553
all 13554
s 13519
* 13556 5
s 13557
= 577 13558
imp 13559 89
all 13560
imp 13561 89
* 1 13558
+ 13563 127
= 17 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13562 13569
imp 13570 89
imp 13571 89
imp 13555 13572
imp 13573 89
imp 13574 89
imp 748 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 1152
imp 13584 89
imp 13585 89
imp 13548 13586
imp 13587 89
imp 13588 89
imp 13509 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
imp 13506 13603
imp 13604 89
imp 13501 13605
imp 13606 89
s 2462
+ 13608 1
= 13609 2461
imp 13610 89
all 13611
imp 13612 89
imp 13613 3994
+ 2461 1
= 13615 2462
imp 13616 89
all 13617
imp 13618 89
+ 11159 112
* 732 11159
= 13620 13621
+ 5675 51
* 732 13623
= 169 13624
imp 13625 89
all 13626
imp 13627 89
imp 13628 772
all 13629
all 13630
+ 5510 51
* 732 13632
s 13633
* 13634 5
s 13635
= 1046 13636
imp 13637 89
all 13638
imp 13639 89
* 1 13636
+ 13641 379
= 17 13642
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
imp 13640 13647
imp 13648 89
imp 13649 89
imp 13631 13650
imp 13651 89
imp 13652 89
imp 748 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
= 169 13623
imp 13662 89
all 13663
imp 13664 89
imp 13665 772
all 13666
all 13667
s 13632
* 13669 5
s 13670
= 577 13671
imp 13672 89
all 13673
imp 13674 89
* 1 13671
+ 13676 127
= 17 13677
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13675 13682
imp 13683 89
imp 13684 89
imp 13668 13685
imp 13686 89
imp 13687 89
imp 748 13688
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 13696 7600
imp 13697 89
imp 13698 89
imp 13661 13699
imp 13700 89
imp 13701 89
imp 13622 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13619 13716
imp 13717 89
imp 13614 13718
imp 13719 89
= 12353 12356
imp 12040 13721
imp 13720 13722
+ 1084 51
* 732 13724
s 13725
+ 13726 1
= 13727 13724
imp 13728 89
all 13729
imp 13730 89
imp 13731 1306
+ 13724 1
= 13733 13725
imp 13734 89
all 13735
imp 13736 89
+ 12499 112
* 732 12499
= 13738 13739
+ 6606 51
* 732 13741
= 169 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 772
all 13747
all 13748
s 13511
* 13750 5
s 13751
= 1046 13752
imp 13753 89
all 13754
imp 13755 89
* 1 13752
+ 13757 379
= 17 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13756 13763
imp 13764 89
imp 13765 89
imp 13749 13766
imp 13767 89
imp 13768 89
imp 748 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
= 169 13741
imp 13778 89
all 13779
imp 13780 89
imp 13781 772
all 13782
all 13783
s 13510
* 13785 5
s 13786
= 577 13787
imp 13788 89
all 13789
imp 13790 89
* 1 13787
+ 13792 127
= 17 13793
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 13791 13798
imp 13799 89
imp 13800 89
imp 13784 13801
imp 13802 89
imp 13803 89
imp 748 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 1378
imp 13813 89
imp 13814 89
imp 13777 13815
imp 13816 89
imp 13817 89
imp 13740 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13737 13832
imp 13833 89
imp 13732 13834
imp 13835 89
* 2461 5
+ 2206 51
* 732 13838
* 13839 1
= 13837 13840
imp 12170 13841
imp 13836 13842
all 13843
spec 2631 794 3582
spec 13844 127 13845
spec 13723 534 13846
imp 4941 3994
imp 1667 7600
imp 13849 89
imp 13850 89
imp 4982 13851
imp 13852 89
imp 13853 89
imp 4947 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
imp 4946 13868
imp 13869 89
imp 13848 13870
imp 13871 89
subst 11502 2470 11422 11500 11518
subst 11496 11422 2470 13873 11520
subst 13872 1187 2470 13874 3582
mp 13607 13847 13875
mp 12391 13876 3582
subst 12354 12355 12352 13493 13877
* 127 794
+ 127 13879
= 1 12353
* 11422 127
* 11424 379
= 13883 1
* 794 127
+ 3853 13885
* 1036 379
+ 4786 13887
= 13888 1
+ 127 13885
+ 379 13887
= 13891 2820
spec 11320 127 11321
refl 13890
law 13894
subst 13892 13885 13879 13893 13895
+ 1 13887
= 13888 13897
refl 13886
law 13899
subst 13898 3853 127 9852 13900
subst 13889 13890 13880 13896 13901
spec 13474 127 13475
subst 13884 13886 13880 13902 13903
= 12353 3710
refl 12351
law 13906
subst 13905 2470 11422 11500 13907
subst 12354 13882 13880 13904 13908
subst 13881 12351 13880 13909 13907
* 127 11422
* 379 11424
= 13912 1
+ 3882 13879
* 379 51
* 379 1036
+ 13915 13916
+ 1 13916
= 13917 13918
spec 53 127 3582
refl 13914
law 13921
subst 13919 3882 127 13920 13922
* 379 231
+ 13915 3709
= 13924 13925
* 527 8
* 527 1
+ 4018 13928
= 13927 13929
all 13930
spec 74 127 3582
spec 13931 51 13932
spec 13926 794 13933
subst 13913 13914 13880 13923 13934
= 12349 3709
* 127 1187
refl 13937
law 13938
subst 13936 1187 11422 11520 13939
subst 12350 13911 13880 13935 13940
subst 12350 13880 12351 13910 13941
subst 12350 12351 12352 13878 13942
subst 12348 1187 193 3582 13943
mp 12334 12346 13944
mp 12332 3582 13945
intro 13946
gen 13947
mp 12312 12330 13948
intro 13949
dne 13950
subst 4151 112 12309 13951 4153
* 11787 12331
= 13953 1
* 5 17
* 17 705
* 5 13956
* 17 10816
* 5 13958
* 5 12621
+ 13960 13960
+ 13959 13961
+ 13959 13962
+ 13959 13963
+ 13959 13964
+ 13957 13965
+ 13957 13966
+ 13957 13967
+ 13957 13968
+ 13955 13969
+ 13955 13970
= 1 11745
= 11745 1
+ 10816 11275
+ 10816 13974
+ 10816 13975
+ 10816 13976
+ 705 13977
+ 705 13978
+ 705 13979
+ 705 13980
+ 51 13981
+ 51 13982
* 13983 13955
* 794 1036
+ 13985 11279
+ 13985 13986
+ 13985 13987
+ 13985 13988
+ 794 13989
+ 794 13990
+ 794 13991
+ 794 13992
+ 51 13993
+ 51 13994
* 17 112
* 13995 13996
= 13997 1
* 51 13955
* 13982 13955
+ 13999 14000
* 51 13996
* 13994 13996
+ 14002 14003
= 14004 1
+ 13955 14000
+ 13996 14003
+ 13996 1
= 14007 14008
= 14003 1
* 13981 13955
+ 13999 14011
* 13993 13996
+ 14002 14013
= 14014 1
+ 13955 14011
+ 13996 14013
= 14017 14008
= 14013 1
* 705 13955
* 13980 13955
+ 14020 14021
* 794 13996
* 13992 13996
+ 14023 14024
= 14025 1
+ 13957 14021
* 112 794
* 17 14028
+ 14029 14024
+ 14029 1
= 14030 14031
= 14024 1
* 13979 13955
+ 14020 14034
* 13991 13996
+ 14023 14036
= 14037 1
+ 13957 14034
+ 14029 14036
= 14040 14031
= 14036 1
* 13978 13955
+ 14020 14043
* 13990 13996
+ 14023 14045
= 14046 1
+ 13957 14043
+ 14029 14045
= 14049 14031
= 14045 1
* 13977 13955
+ 14020 14052
* 13989 13996
+ 14023 14054
= 14055 1
+ 13957 14052
+ 14029 14054
= 14058 14031
= 14054 1
* 10816 13955
* 13976 13955
+ 14061 14062
* 13985 13996
* 13988 13996
+ 14064 14065
= 14066 1
+ 13959 14062
* 112 13985
* 17 14069
+ 14070 14065
+ 14070 1
= 14071 14072
= 14065 1
* 13975 13955
+ 14061 14075
* 13987 13996
+ 14064 14077
= 14078 1
+ 13959 14075
+ 14070 14077
= 14081 14072
= 14077 1
* 13974 13955
+ 14061 14084
* 13986 13996
+ 14064 14086
= 14087 1
+ 13959 14084
+ 14070 14086
= 14090 14072
= 14086 1
* 11275 13955
+ 14061 14093
* 11279 13996
+ 14064 14095
= 14096 1
+ 13959 14093
+ 14070 14095
= 14099 14072
= 14095 1
* 794 13955
+ 14102 14102
* 1036 13996
+ 14104 14104
= 14105 1
+ 13960 14102
* 17 12642
+ 14108 14104
+ 14108 1
= 14109 14110
= 14104 1
* 5 13020
* 17 13023
= 14114 70
refl 14113
law 14116
subst 14115 13020 12621 13046 14117
* 5 794
* 14119 17
* 17 1036
* 14121 1
* 17 11318
= 14122 14123
* 148 1
* 112 59
= 14125 14126
all 14127
spec 86 5 3582
spec 14128 794 14129
spec 14124 17 14130
* 10119 17
* 1036 17
* 14133 112
= 14134 2648
spec 11320 5 11321
refl 14132
law 14137
subst 14135 10119 14119 14136 14138
= 1 14134
* 14133 1
* 1036 70
= 14141 14142
spec 11351 5 11352
spec 14143 17 14144
subst 14140 14132 14102 14145 14138
subst 14112 14132 14120 14139 14146
subst 14112 14120 14113 14131 14147
subst 14112 14113 13960 14118 14148
refl 14107
law 14150
subst 14111 14102 13960 14149 14151
+ 1 14104
= 14105 14153
refl 14103
law 14155
subst 14154 14102 13960 14149 14156
subst 14106 14107 13961 14152 14157
spec 11370 13955 11378
subst 14101 14103 13961 14158 14159
refl 14098
law 14161
subst 14100 14093 13961 14160 14162
+ 1 14095
= 14096 14164
= 14064 1
* 705 13960
* 794 14108
= 14168 1
* 705 12621
* 5 14170
* 794 12642
* 17 14172
= 14173 70
= 14172 1
* 13956 794
* 14028 1
* 112 10120
= 14177 14178
spec 8616 705 8617
spec 14179 794 14180
* 705 17
* 14182 794
* 794 112
* 14184 1036
= 14185 11319
* 1 794
= 10120 14187
spec 66 705 3582
spec 14188 17 14189
refl 14183
law 14191
subst 14186 14182 13956 14190 14192
= 1 14185
* 14184 1
* 794 253
= 14195 14196
* 1036 5
* 14198 1
* 1036 59
= 14199 14200
all 14201
spec 86 705 3582
spec 14202 17 14203
spec 14197 794 14204
subst 14194 14183 14170 14205 14192
subst 14175 14183 14176 14193 14206
subst 14175 14176 13958 14181 14207
refl 14171
law 14209
subst 14174 14170 13958 14208 14210
* 5 705
* 14212 12621
* 12621 1
* 17 10120
= 14214 14215
spec 14128 705 14129
spec 14216 12621 14217
* 4359 12621
* 13020 12642
* 1 12642
= 14220 14221
spec 14188 5 14189
refl 14219
law 14224
subst 14222 4359 14212 14223 14225
= 1 14220
* 13020 1
* 794 70
= 14228 14229
spec 14202 5 14203
spec 14230 12621 14231
subst 14227 14219 14167 14232 14225
subst 14169 14219 14213 14226 14233
subst 14169 14213 14171 14218 14234
subst 14169 14171 13959 14211 14235
* 705 14102
* 794 14104
= 14238 10120
refl 14237
law 14240
subst 14239 14102 13960 14149 14241
* 13985 1
* 794 11318
= 14243 14244
spec 14202 794 14203
spec 14245 13955 14246
subst 14166 14237 14167 14242 14247
subst 14166 14167 13959 14236 14248
refl 14094
law 14250
subst 14165 14061 13959 14249 14251
subst 14097 14098 13962 14163 14252
* 13986 1
+ 14243 11368
= 14254 14255
* 1036 1179
+ 14257 5
* 14258 1
* 14257 1
+ 14260 59
= 14259 14261
all 14262
spec 80 10816 3582
spec 14263 11275 14264
spec 14256 13955 14265
subst 14092 14094 13962 14253 14266
refl 14089
law 14268
subst 14091 14084 13962 14267 14269
+ 1 14086
= 14087 14271
refl 14085
law 14273
subst 14272 14061 13959 14249 14274
subst 14088 14089 13963 14270 14275
* 13987 1
+ 14243 14254
= 14277 14278
spec 14263 13974 14264
spec 14279 13955 14280
subst 14083 14085 13963 14276 14281
refl 14080
law 14283
subst 14082 14075 13963 14282 14284
+ 1 14077
= 14078 14286
refl 14076
law 14288
subst 14287 14061 13959 14249 14289
subst 14079 14080 13964 14285 14290
* 13988 1
+ 14243 14277
= 14292 14293
spec 14263 13975 14264
spec 14294 13955 14295
subst 14074 14076 13964 14291 14296
refl 14068
law 14298
subst 14073 14062 13964 14297 14299
+ 1 14065
= 14066 14301
refl 14063
law 14303
subst 14302 14061 13959 14249 14304
subst 14067 14068 13965 14300 14305
* 13989 1
+ 14243 14292
= 14307 14308
spec 14263 13976 14264
spec 14309 13955 14310
subst 14060 14063 13965 14306 14311
refl 14057
law 14313
subst 14059 14052 13965 14312 14314
+ 1 14054
= 14055 14316
= 14023 1
* 5 14182
* 17 14184
= 14320 70
refl 14319
law 14322
subst 14321 14182 13956 14190 14323
* 14212 17
spec 14216 17 14217
* 4359 17
* 13020 112
= 14328 2648
refl 14327
law 14330
subst 14329 4359 14212 14223 14331
= 1 14328
spec 14230 17 14231
subst 14333 14327 14020 14334 14331
subst 14318 14327 14325 14332 14335
subst 14318 14325 14319 14326 14336
subst 14318 14319 13957 14324 14337
refl 14053
law 14339
subst 14317 14020 13957 14338 14340
subst 14056 14057 13966 14315 14341
* 13990 1
+ 10120 14307
= 14343 14344
* 12273 1
+ 11318 59
= 14346 14347
all 14348
spec 80 705 3582
spec 14349 13977 14350
spec 14345 13955 14351
subst 14051 14053 13966 14342 14352
refl 14048
law 14354
subst 14050 14043 13966 14353 14355
+ 1 14045
= 14046 14357
refl 14044
law 14359
subst 14358 14020 13957 14338 14360
subst 14047 14048 13967 14356 14361
* 13991 1
+ 10120 14343
= 14363 14364
spec 14349 13978 14350
spec 14365 13955 14366
subst 14042 14044 13967 14362 14367
refl 14039
law 14369
subst 14041 14034 13967 14368 14370
+ 1 14036
= 14037 14372
refl 14035
law 14374
subst 14373 14020 13957 14338 14375
subst 14038 14039 13968 14371 14376
* 13992 1
+ 10120 14363
= 14378 14379
spec 14349 13979 14350
spec 14380 13955 14381
subst 14033 14035 13968 14377 14382
refl 14027
law 14384
subst 14032 14021 13968 14383 14385
+ 1 14024
= 14025 14387
refl 14022
law 14389
subst 14388 14020 13957 14338 14390
subst 14026 14027 13969 14386 14391
* 13993 1
+ 10120 14378
= 14393 14394
spec 14349 13980 14350
spec 14395 13955 14396
subst 14019 14022 13969 14392 14397
refl 14016
law 14399
subst 14018 14011 13969 14398 14400
+ 1 14013
= 14014 14402
spec 56 13955 3582
refl 14012
law 14405
subst 14403 13999 13955 14404 14406
subst 14015 14016 13970 14401 14407
* 13994 1
+ 55 14393
= 14409 14410
spec 3731 13981 3732
spec 14411 13955 14412
subst 14010 14012 13970 14408 14413
refl 14006
law 14415
subst 14009 14000 13970 14414 14416
+ 1 14003
= 14004 14418
refl 14001
law 14420
subst 14419 13999 13955 14404 14421
subst 14005 14006 13971 14417 14422
* 13995 1
+ 55 14409
= 14424 14425
spec 3731 13982 3732
spec 14426 13955 14427
subst 13998 14001 13971 14423 14428
* 13983 69
* 13995 363
= 14431 14424
= 253 2648
spec 66 17 3582
spec 14433 5 14434
refl 14430
law 14436
subst 14432 69 13955 14435 14437
* 1 363
= 11745 14439
= 11744 1
+ 705 9957
+ 705 14442
+ 51 14443
+ 51 14444
* 11422 14445
* 11424 12994
= 14447 1
+ 14445 13977
+ 12994 13989
= 14450 1
+ 14444 13977
+ 51 14452
+ 12993 13989
+ 51 14454
= 14455 231
= 14454 1
+ 14443 13977
+ 51 14458
+ 12992 13989
+ 51 14460
= 14461 231
= 14460 1
+ 14442 13977
+ 705 14464
+ 12991 13989
+ 794 14466
= 14467 9988
= 14466 1
+ 9957 13977
+ 705 14470
+ 11275 13989
+ 794 14472
= 14473 9988
+ 11275 1
+ 794 9988
= 14475 14476
spec 12276 705 12277
spec 14477 13977 14478
refl 14471
law 14480
subst 14474 14470 13979 14479 14481
+ 12991 1
+ 794 14475
= 14483 14484
spec 12276 9957 12277
spec 14485 13977 14486
subst 14469 14471 13980 14482 14487
refl 14465
law 14489
subst 14468 14464 13980 14488 14490
+ 12992 1
+ 794 14483
= 14492 14493
spec 12276 14442 12277
spec 14494 13977 14495
subst 14463 14465 13981 14491 14496
refl 14459
law 14498
subst 14462 14458 13981 14497 14499
+ 12993 1
+ 51 14492
= 14501 14502
spec 7103 14443 7104
spec 14503 13977 14504
subst 14457 14459 13982 14500 14505
refl 14453
law 14507
subst 14456 14452 13982 14506 14508
+ 12994 1
+ 51 14501
= 14510 14511
spec 7103 14444 7104
spec 14512 13977 14513
subst 14451 14453 13983 14509 14514
* 51 14445
* 794 14445
+ 14516 14517
* 51 12994
* 1036 12994
+ 14519 14520
= 14521 1
+ 14445 14517
+ 12994 14520
= 14524 14510
= 14520 1
+ 10816 794
+ 10816 14527
+ 10816 14528
+ 10816 14529
+ 794 14530
+ 13985 1036
+ 13985 14532
+ 13985 14533
+ 13985 14534
+ 1036 14535
= 14536 1
+ 794 14529
+ 10816 14538
+ 1036 14534
+ 13985 14540
+ 13985 1
= 14541 14542
= 14540 1
+ 794 14528
+ 10816 14545
+ 1036 14533
+ 13985 14547
= 14548 14542
= 14547 1
+ 794 14527
+ 10816 14551
+ 1036 14532
+ 13985 14553
= 14554 14542
+ 1036 14542
+ 13985 6750
= 14556 14557
spec 11441 10816 11442
spec 14558 794 14559
refl 14552
law 14561
subst 14555 14551 13974 14560 14562
spec 14558 14527 14559
subst 14550 14552 13975 14563 14564
refl 14546
law 14566
subst 14549 14545 13975 14565 14567
spec 14558 14528 14559
subst 14544 14546 13976 14568 14569
refl 14539
law 14571
subst 14543 14538 13976 14570 14572
spec 14558 14529 14559
subst 14537 14539 13977 14573 14574
* 794 51
* 794 14444
+ 14576 14577
* 1036 51
* 1036 12993
+ 14579 14580
= 14581 1
+ 794 14577
+ 1036 14580
= 14584 6750
= 14580 1
+ 10816 10816
+ 10816 14587
+ 10816 14588
+ 794 14589
+ 13985 13985
+ 13985 14591
+ 13985 14592
+ 1036 14593
= 14594 1
+ 794 14588
+ 10816 14596
+ 1036 14592
+ 13985 14598
= 14599 14542
= 14598 1
+ 794 14587
+ 10816 14602
+ 1036 14591
+ 13985 14604
= 14605 14542
= 14604 1
+ 794 10816
+ 10816 14608
+ 1036 13985
+ 13985 14610
= 14611 14542
spec 11498 10816 11499
refl 14609
law 14614
subst 14612 14608 14527 14613 14615
spec 14558 10816 14559
subst 14607 14609 14528 14616 14617
refl 14603
law 14619
subst 14606 14602 14528 14618 14620
spec 14558 14587 14559
subst 14601 14603 14529 14621 14622
refl 14597
law 14624
subst 14600 14596 14529 14623 14625
spec 14558 14588 14559
subst 14595 14597 14530 14626 14627
* 794 14443
+ 14576 14629
* 1036 12992
+ 14579 14631
= 14632 1
+ 794 14629
+ 1036 14631
= 14635 6750
= 14631 1
* 794 14442
+ 10715 14638
* 1036 794
* 1036 12991
+ 14640 14641
= 14642 1
+ 10816 14638
+ 13985 14641
= 14645 14542
= 14641 1
* 794 9957
+ 10715 14648
* 1036 11275
+ 14640 14650
= 14651 1
+ 10816 14648
+ 13985 14650
= 14654 14542
= 14650 1
+ 10715 10715
+ 14640 14640
= 14658 1
+ 10816 10715
+ 13985 14640
= 14661 14542
spec 11320 705 11321
refl 14660
law 14664
subst 14662 10715 10816 14663 14665
+ 1 14640
= 14658 14667
refl 14657
law 14669
subst 14668 10715 10816 14663 14670
subst 14659 14660 14587 14666 14671
* 1036 9988
+ 14640 11318
= 14673 14674
spec 13362 705 13363
spec 14675 705 14676
subst 14656 14657 14587 14672 14677
refl 14653
law 14679
subst 14655 14648 14587 14678 14680
+ 1 14650
= 14651 14682
refl 14649
law 14684
subst 14683 10715 10816 14663 14685
subst 14652 14653 14588 14681 14686
spec 14675 9957 14676
subst 14647 14649 14588 14687 14688
refl 14644
law 14690
subst 14646 14638 14588 14689 14691
+ 1 14641
= 14642 14693
refl 14639
law 14695
subst 14694 10715 10816 14663 14696
subst 14643 14644 14589 14692 14697
spec 14675 14442 14676
subst 14637 14639 14589 14698 14699
refl 14634
law 14701
subst 14636 14629 14589 14700 14702
+ 1 14631
= 14632 14704
spec 53 794 3582
refl 14630
law 14707
subst 14705 14576 794 14706 14708
subst 14633 14634 14590 14703 14709
* 1036 231
+ 14579 11318
= 14711 14712
spec 13362 51 13363
spec 14713 14443 14714
subst 14586 14630 14590 14710 14715
subst 14586 14590 14530 14628 14716
refl 14583
law 14718
subst 14585 14577 14530 14717 14719
+ 1 14580
= 14581 14721
refl 14578
law 14723
subst 14722 14576 794 14706 14724
subst 14582 14583 14531 14720 14725
spec 14713 14444 14714
subst 14526 14578 14531 14726 14727
subst 14526 14531 13977 14575 14728
refl 14523
law 14730
subst 14525 14517 13977 14729 14731
+ 1 14520
= 14521 14733
= 14519 1
* 51 14444
+ 4933 14736
* 51 12993
+ 4933 14738
= 14739 1
+ 51 14736
+ 51 14738
= 14742 231
= 14738 1
* 51 14443
+ 4933 14745
* 51 12992
+ 4933 14747
= 14748 1
+ 51 14745
+ 51 14747
= 14751 231
= 14747 1
* 51 14442
+ 9749 14754
* 51 12991
+ 11462 14756
= 14757 1
+ 705 14754
+ 794 14756
= 14760 9988
= 14756 1
* 51 9957
+ 9749 14763
+ 11462 13169
= 14765 1
+ 705 14763
+ 794 13169
= 14768 9988
= 13169 1
+ 9749 9749
= 13178 1
+ 705 9749
= 13181 9988
spec 56 705 3582
refl 14773
law 14776
subst 14774 9749 705 14775 14777
+ 1 11462
= 13178 14779
refl 14771
law 14781
subst 14780 9749 705 14775 14782
subst 14772 14773 9957 14778 14783
* 51 9988
+ 11462 55
= 14785 14786
spec 7139 705 7140
spec 14787 705 14788
subst 14770 14771 9957 14784 14789
refl 14767
law 14791
subst 14769 14763 9957 14790 14792
+ 1 13169
= 14765 14794
refl 14764
law 14796
subst 14795 9749 705 14775 14797
subst 14766 14767 14442 14793 14798
spec 14787 9957 14788
subst 14762 14764 14442 14799 14800
refl 14759
law 14802
subst 14761 14754 14442 14801 14803
+ 1 14756
= 14757 14805
refl 14755
law 14807
subst 14806 9749 705 14775 14808
subst 14758 14759 14443 14804 14809
spec 14787 14442 14788
subst 14753 14755 14443 14810 14811
refl 14750
law 14813
subst 14752 14745 14443 14812 14814
+ 1 14747
= 14748 14816
refl 14746
law 14818
subst 14817 4933 51 5010 14819
subst 14749 14750 14444 14815 14820
spec 7135 14443 7141
subst 14744 14746 14444 14821 14822
refl 14741
law 14824
subst 14743 14736 14444 14823 14825
+ 1 14738
= 14739 14827
refl 14737
law 14829
subst 14828 4933 51 5010 14830
subst 14740 14741 14445 14826 14831
spec 7135 14444 7141
subst 14735 14737 14445 14832 14833
refl 14518
law 14835
subst 14734 14516 14445 14834 14836
subst 14522 14523 14449 14732 14837
spec 13474 14445 13475
subst 14448 14518 14449 14838 14839
subst 14448 14449 13983 14515 14840
* 11422 11733
* 11424 11739
= 14843 13472
= 11739 1
* 7070 9958
= 13120 1
+ 9958 9958
= 13123 1
+ 9957 9958
+ 51 14850
= 13127 231
= 13126 1
+ 51 14442
+ 705 14854
spec 12256 14442 12262
+ 705 9958
+ 705 14857
= 13136 9988
spec 12256 9957 12262
refl 14858
law 14861
subst 14859 14857 14854 14860 14862
spec 14477 9958 14478
subst 14853 14858 14855 14863 14864
subst 14853 14855 14444 14856 14865
refl 14851
law 14867
subst 14852 14850 14444 14866 14868
+ 11276 1
+ 51 14475
= 14870 14871
spec 7103 9957 7104
spec 14872 9958 14873
subst 14849 14851 14445 14869 14874
* 51 9958
+ 14876 14876
= 13161 1
+ 9958 14876
= 13165 14870
= 13160 1
+ 4933 14763
= 13170 1
+ 51 14763
= 13174 231
refl 14884
law 14886
subst 14885 14763 9957 14790 14887
= 13170 14794
refl 14882
law 14890
subst 14889 4933 51 5010 14891
subst 14883 14884 9958 14888 14892
spec 7135 9957 7141
subst 14881 14882 9958 14893 14894
refl 14879
law 14896
subst 14880 14876 9958 14895 14897
+ 1 13160
= 13161 14899
refl 14877
law 14901
subst 14900 14876 9958 14895 14902
subst 14878 14879 14848 14898 14903
spec 7155 9958 7156
subst 14847 14877 14848 14904 14905
subst 14847 14848 14445 14875 14906
* 7070 11732
= 13221 7153
= 11738 1
+ 9957 51
= 13225 1
spec 12256 705 12262
+ 705 9869
= 13228 9988
= 9988 12242
spec 15 705 3582
spec 14916 51 14917
refl 14914
law 14919
subst 14915 9869 9835 14918 14920
spec 14477 51 14478
subst 14912 14914 10270 14921 14922
subst 14912 10270 9958 14913 14923
= 11738 12282
= 2214 1
* 7070 705
= 13239 1
spec 7155 705 7156
subst 14928 14771 9957 14784 14929
= 2214 14187
refl 2138
law 14932
subst 14931 732 7070 7208 14933
subst 14926 14927 9957 14930 14934
refl 11732
law 14936
subst 14925 2138 9957 14935 14937
subst 14910 14911 9958 14924 14938
refl 14908
law 14940
subst 14909 11732 9958 14939 14941
* 1 11738
= 11739 14943
refl 11733
law 14945
subst 14944 732 7070 7208 14946
subst 14845 14908 14846 14942 14947
subst 14845 14846 14445 14907 14948
refl 14842
law 14950
subst 14844 11733 14445 14949 14951
* 1 11739
= 11744 14953
refl 11734
law 14955
subst 14954 1187 11422 11520 14956
subst 14441 14842 14446 14952 14957
subst 14441 14446 13983 14841 14958
refl 11735
law 14960
subst 14440 11734 13983 14959 14961
subst 13973 14430 13984 14438 14962
subst 13973 13984 13971 14429 14963
subst 13972 11735 13971 14964 14961
+ 14212 14212
+ 14212 14966
+ 14212 14967
+ 5 14968
+ 5 14969
* 12650 14970
* 12653 12640
= 14972 1
+ 13957 13957
+ 13957 14974
+ 13957 14975
+ 13955 14976
+ 13955 14977
+ 14978 13965
+ 14029 14029
+ 14029 14980
+ 14029 14981
+ 13996 14982
+ 13996 14983
+ 14108 14108
+ 14070 14985
+ 14070 14986
+ 14070 14987
+ 14070 14988
+ 14984 14989
= 14990 1
+ 14977 13965
+ 13955 14992
+ 14983 14989
+ 13996 14994
= 14995 14008
= 14994 1
+ 14976 13965
+ 13955 14998
+ 14982 14989
+ 13996 15000
= 15001 14008
= 15000 1
+ 14975 13965
+ 13957 15004
+ 14981 14989
+ 14029 15006
= 15007 14031
= 15006 1
+ 14974 13965
+ 13957 15010
+ 14980 14989
+ 14029 15012
= 15013 14031
+ 14980 1
+ 14029 14031
= 15015 15016
* 127 1036
* 112 15018
+ 15019 5
+ 15020 1
+ 15019 8
= 15021 15022
all 15023
spec 23 13957 3582
spec 15024 13957 15025
spec 15017 13965 15026
refl 15011
law 15028
subst 15014 15010 13967 15027 15029
+ 14981 1
+ 14029 15015
= 15031 15032
spec 15024 14974 15025
spec 15033 13965 15034
subst 15009 15011 13968 15030 15035
refl 15005
law 15037
subst 15008 15004 13968 15036 15038
+ 14982 1
+ 14029 15031
= 15040 15041
spec 15024 14975 15025
spec 15042 13965 15043
subst 15003 15005 13969 15039 15044
refl 14999
law 15046
subst 15002 14998 13969 15045 15047
+ 14983 1
+ 13996 15040
= 15049 15050
+ 3846 5
+ 15052 1
+ 3846 8
= 15053 15054
all 15055
spec 23 13955 3582
spec 15056 14976 15057
spec 15051 13965 15058
subst 14997 14999 13970 15048 15059
refl 14993
law 15061
subst 14996 14992 13970 15060 15062
+ 14984 1
+ 13996 15049
= 15064 15065
spec 15056 14977 15057
spec 15066 13965 15067
subst 14991 14993 13971 15063 15068
* 17 14970
* 12621 14970
+ 15070 15071
* 112 12640
* 12642 12640
+ 15073 15074
= 15075 1
+ 14978 15071
+ 14984 15074
= 15078 15064
= 15074 1
+ 13959 13960
+ 13959 15081
+ 13959 15082
+ 13959 15083
+ 13960 15084
+ 14070 14108
+ 14070 15086
+ 14070 15087
+ 14070 15088
+ 14108 15089
= 15090 1
+ 13960 15083
+ 13959 15092
+ 14108 15088
+ 14070 15094
= 15095 14072
= 15094 1
+ 13960 15082
+ 13959 15098
+ 14108 15087
+ 14070 15100
= 15101 14072
= 15100 1
+ 13960 15081
+ 13959 15104
+ 14108 15086
+ 14070 15106
= 15107 14072
+ 14108 14072
+ 14070 14110
= 15109 15110
* 112 12676
+ 15112 8
+ 15112 1
+ 5 15114
= 15113 15115
all 15116
spec 34 13960 3582
spec 15117 13959 15118
spec 15111 13960 15119
refl 15105
law 15121
subst 15108 15104 13962 15120 15122
spec 15111 15081 15119
subst 15103 15105 13963 15123 15124
refl 15099
law 15126
subst 15102 15098 13963 15125 15127
spec 15111 15082 15119
subst 15097 15099 13964 15128 15129
refl 15093
law 15131
subst 15096 15092 13964 15130 15132
spec 15111 15083 15119
subst 15091 15093 13965 15133 15134
* 12621 5
* 12621 14969
+ 15136 15137
* 12642 17
* 12642 12639
+ 15139 15140
= 15141 1
+ 13960 15137
+ 14108 15140
= 15144 14110
= 15140 1
+ 13959 13959
+ 13959 15147
+ 13959 15148
+ 13960 15149
+ 14070 14070
+ 14070 15151
+ 14070 15152
+ 14108 15153
= 15154 1
+ 13960 15148
+ 13959 15156
+ 14108 15152
+ 14070 15158
= 15159 14072
= 15158 1
+ 13960 15147
+ 13959 15162
+ 14108 15151
+ 14070 15164
= 15165 14072
= 15164 1
+ 13960 13959
+ 13959 15168
+ 14108 14070
+ 14070 15170
= 15171 14072
+ 1 14108
= 14110 15173
spec 15 13960 3582
spec 15174 13959 15175
refl 15169
law 15177
subst 15172 15168 15081 15176 15178
spec 15111 13959 15119
subst 15167 15169 15082 15179 15180
refl 15163
law 15182
subst 15166 15162 15082 15181 15183
spec 15111 15147 15119
subst 15161 15163 15083 15184 15185
refl 15157
law 15187
subst 15160 15156 15083 15186 15188
spec 15111 15148 15119
subst 15155 15157 15084 15189 15190
* 12621 14968
+ 15136 15192
* 12642 12638
+ 15139 15194
= 15195 1
+ 13960 15192
+ 14108 15194
= 15198 14110
= 15194 1
* 12621 14212
* 12621 14967
+ 15201 15202
* 12642 12621
* 12642 12637
+ 15204 15205
= 15206 1
+ 13959 15202
+ 14070 15205
= 15209 14072
= 15205 1
* 12621 14966
+ 15201 15212
* 12642 12636
+ 15204 15214
= 15215 1
+ 13959 15212
+ 14070 15214
= 15218 14072
= 15214 1
+ 15201 15201
+ 15204 15204
= 15222 1
+ 13959 15201
+ 14070 15204
= 15225 14072
= 15204 1
* 5 10816
* 17 15228
* 17 13985
* 112 15230
= 15231 1
* 13955 10816
* 13996 1
* 17 253
= 15234 15235
spec 14128 17 14129
spec 15236 10816 15237
* 69 10816
* 363 13985
* 1 13985
= 15240 15241
refl 15239
law 15243
subst 15242 69 13955 14435 15244
= 1 15240
* 363 1
* 112 70
= 15247 15248
spec 8616 5 8617
spec 15249 10816 15250
subst 15246 15239 15229 15251 15244
subst 15232 15239 15233 15245 15252
subst 15232 15233 13959 15238 15253
* 794 14212
* 17 15255
* 1036 12621
* 112 15257
= 15258 253
= 15257 1
* 5 10715
* 17 14640
= 15262 70
refl 15261
law 15264
subst 15263 10715 10816 14663 15265
* 14119 705
spec 14124 705 14130
* 10119 705
* 14133 794
= 15270 14187
refl 15269
law 15272
subst 15271 10119 14119 14136 15273
= 1 15270
spec 14143 705 14144
subst 15275 15269 15255 15276 15273
subst 15260 15269 15267 15274 15277
subst 15260 15267 15261 15268 15278
subst 15260 15261 15228 15266 15279
refl 15256
law 15281
subst 15259 15255 15228 15280 15282
spec 12862 14212 12863
subst 15227 15256 15229 15283 15284
subst 15227 15229 13959 15254 15285
refl 15224
law 15287
subst 15226 15201 13959 15286 15288
+ 1 15204
= 15222 15290
refl 15221
law 15292
subst 15291 15201 13959 15286 15293
subst 15223 15224 15147 15289 15294
+ 12621 1
* 12642 15296
+ 15204 12860
= 15297 15298
spec 12883 14212 12884
spec 15299 14212 15300
subst 15220 15221 15147 15295 15301
refl 15217
law 15303
subst 15219 15212 15147 15302 15304
+ 1 15214
= 15215 15306
refl 15213
law 15308
subst 15307 15201 13959 15286 15309
subst 15216 15217 15148 15305 15310
spec 15299 14966 15300
subst 15211 15213 15148 15311 15312
refl 15208
law 15314
subst 15210 15202 15148 15313 15315
+ 1 15205
= 15206 15317
refl 15203
law 15319
subst 15318 15201 13959 15286 15320
subst 15207 15208 15149 15316 15321
spec 15299 14967 15300
subst 15200 15203 15149 15322 15323
refl 15197
law 15325
subst 15199 15192 15149 15324 15326
+ 1 15194
= 15195 15328
= 15139 1
* 17 14119
* 112 14121
= 15332 1
* 13955 794
spec 15236 794 15237
* 69 794
* 363 1036
= 15337 11319
refl 15336
law 15339
subst 15338 69 13955 14435 15340
= 1 15337
spec 15249 794 15250
subst 15342 15336 15331 15343 15340
subst 15333 15336 15334 15341 15344
subst 15333 15334 13960 15335 15345
* 17 10119
* 112 14133
= 15348 253
refl 15347
law 15350
subst 15349 10119 14119 14136 15351
spec 12862 5 12863
subst 15330 15347 15331 15352 15353
subst 15330 15331 13960 15346 15354
refl 15193
law 15356
subst 15329 15136 13960 15355 15357
subst 15196 15197 15150 15327 15358
* 12642 25
+ 15139 12860
= 15360 15361
spec 12883 5 12884
spec 15362 14968 15363
subst 15146 15193 15150 15359 15364
subst 15146 15150 15084 15191 15365
refl 15143
law 15367
subst 15145 15137 15084 15366 15368
+ 1 15140
= 15141 15370
refl 15138
law 15372
subst 15371 15136 13960 15355 15373
subst 15142 15143 15085 15369 15374
spec 15362 14969 15363
subst 15080 15138 15085 15375 15376
subst 15080 15085 13965 15135 15377
refl 15077
law 15379
subst 15079 15071 13965 15378 15380
+ 1 15074
= 15075 15382
= 15073 1
* 17 14969
+ 69 15385
* 112 12639
+ 363 15387
= 15388 1
+ 13955 15385
+ 13996 15387
= 15391 14008
= 15387 1
* 17 14968
+ 69 15394
* 112 12638
+ 363 15396
= 15397 1
+ 13955 15394
+ 13996 15396
= 15400 14008
= 15396 1
* 17 14212
* 17 14967
+ 15403 15404
* 112 12621
* 112 12637
+ 15406 15407
= 15408 1
+ 13957 15404
+ 14029 15407
= 15411 14031
= 15407 1
* 17 14966
+ 15403 15414
* 112 12636
+ 15406 15416
= 15417 1
+ 13957 15414
+ 14029 15416
= 15420 14031
= 15416 1
+ 15403 15403
+ 15406 15406
= 15424 1
+ 13957 15403
+ 14029 15406
= 15427 14031
= 15406 1
* 13955 705
spec 15236 705 15237
* 69 705
* 363 794
= 15433 14187
refl 15432
law 15435
subst 15434 69 13955 14435 15436
= 1 15433
spec 15249 705 15250
subst 15438 15432 15403 15439 15436
subst 15429 15432 15430 15437 15440
subst 15429 15430 13957 15431 15441
refl 15426
law 15443
subst 15428 15403 13957 15442 15444
+ 1 15406
= 15424 15446
refl 15423
law 15448
subst 15447 15403 13957 15442 15449
subst 15425 15426 14974 15445 15450
* 112 15296
+ 15406 253
= 15452 15453
spec 9405 14212 9406
spec 15454 14212 15455
subst 15422 15423 14974 15451 15456
refl 15419
law 15458
subst 15421 15414 14974 15457 15459
+ 1 15416
= 15417 15461
refl 15415
law 15463
subst 15462 15403 13957 15442 15464
subst 15418 15419 14975 15460 15465
spec 15454 14966 15455
subst 15413 15415 14975 15466 15467
refl 15410
law 15469
subst 15412 15404 14975 15468 15470
+ 1 15407
= 15408 15472
refl 15405
law 15474
subst 15473 15403 13957 15442 15475
subst 15409 15410 14976 15471 15476
spec 15454 14967 15455
subst 15402 15405 14976 15477 15478
refl 15399
law 15480
subst 15401 15394 14976 15479 15481
+ 1 15396
= 15397 15483
refl 15395
law 15485
subst 15484 69 13955 14435 15486
subst 15398 15399 14977 15482 15487
* 112 25
+ 363 253
= 15489 15490
spec 9405 5 9406
spec 15491 14968 15492
subst 15393 15395 14977 15488 15493
refl 15390
law 15495
subst 15392 15385 14977 15494 15496
+ 1 15387
= 15388 15498
refl 15386
law 15500
subst 15499 69 13955 14435 15501
subst 15389 15390 14978 15497 15502
spec 15491 14969 15492
subst 15384 15386 14978 15503 15504
refl 15072
law 15506
subst 15383 15070 14978 15505 15507
subst 15076 15077 14979 15381 15508
* 12653 1
+ 253 12860
= 15510 15511
spec 9446 12621 9447
spec 15512 14970 15513
subst 14973 15072 14979 15509 15514
subst 14973 14979 13971 15069 15515
* 12650 12309
* 12653 12331
= 15518 15510
= 12331 1
* 14445 5
= 12995 1
* 14444 5
+ 734 15523
= 13003 1
+ 5 15523
= 13007 25
= 13002 1
* 14443 5
+ 734 15529
= 13012 1
+ 5 15529
= 13016 25
= 13011 1
* 14442 5
+ 4359 15535
= 13022 1
+ 14212 15535
= 13027 15296
= 13021 1
* 9957 5
+ 4359 15541
= 13032 1
+ 14212 15541
= 13036 15296
= 13031 1
+ 4359 4359
= 13040 1
+ 14212 4359
= 13043 15296
refl 15549
law 15551
subst 15550 4359 14212 14223 15552
+ 1 13020
= 13040 15554
refl 15547
law 15556
subst 15555 4359 14212 14223 15557
subst 15548 15549 14966 15553 15558
* 11275 1
+ 10120 10120
= 15560 15561
spec 14349 705 14350
spec 15562 5 15563
subst 15546 15547 14966 15559 15564
refl 15544
law 15566
subst 15545 15541 14966 15565 15567
+ 1 13031
= 13032 15569
refl 15542
law 15571
subst 15570 4359 14212 14223 15572
subst 15543 15544 14967 15568 15573
* 12991 1
+ 10120 15560
= 15575 15576
spec 14349 9957 14350
spec 15577 5 15578
subst 15540 15542 14967 15574 15579
refl 15538
law 15581
subst 15539 15535 14967 15580 15582
+ 1 13021
= 13022 15584
refl 15536
law 15586
subst 15585 4359 14212 14223 15587
subst 15537 15538 14968 15583 15588
* 12992 1
+ 10120 15575
= 15590 15591
spec 14349 14442 14350
spec 15592 5 15593
subst 15534 15536 14968 15589 15594
refl 15532
law 15596
subst 15533 15529 14968 15595 15597
+ 1 13011
= 13012 15599
refl 15530
law 15601
subst 15600 734 5 3719 15602
subst 15531 15532 14969 15598 15603
* 12993 1
+ 55 15590
= 15605 15606
spec 3731 14443 3732
spec 15607 5 15608
subst 15528 15530 14969 15604 15609
refl 15526
law 15611
subst 15527 15523 14969 15610 15612
+ 1 13002
= 13003 15614
refl 15524
law 15616
subst 15615 734 5 3719 15617
subst 15525 15526 14970 15613 15618
* 12994 1
+ 55 15605
= 15620 15621
spec 3731 14444 3732
spec 15622 5 15623
subst 15522 15524 14970 15619 15624
= 12331 2658
refl 12309
law 15627
subst 15626 11733 14445 14949 15628
subst 15520 15521 14970 15625 15629
refl 15517
law 15631
subst 15519 12309 14970 15630 15632
* 1 12331
= 13953 15634
* 11786 12309
refl 15636
law 15637
subst 15635 11786 12650 13480 15638
subst 13954 15517 14971 15633 15639
subst 13954 14971 13971 15516 15640
subst 13954 13971 11735 14965 15641
subst 12308 12309 112 13952 15642
subst 11785 11786 127 12306 15643
refl 3454
law 15645
subst 11784 3454 11735 15644 15646
* 2755 1
+ 15648 11779
= 11780 15649
= 1 10702
= 7250 11751
= 1321 193
imp 15653 89
all 15654
= 1187 0
imp 15656 89
spec 198 1187 3582
= 0 1187
= 231 1321
imp 15660 89
all 15661
imp 15662 89
spec 3601 1187 3602
spec 235 794 3582
mp 15663 15664 15665
= 1 1321
refl 1187
law 15668
subst 15667 1187 0 3582 15669
mp 15659 15666 15670
intro 15671
mp 15657 15658 15672
= 705 12335
* 705 193
= 15675 12336
* 794 193
* 13839 127
* 15678 193
= 15677 15679
= 794 15678
imp 15680 15681
* 1036 193
= 15683 221
= 1036 5
imp 15684 15685
all 15686
spec 229 705 3582
spec 15687 12335 15688
spec 15682 1 15689
* 15678 1
= 10120 15691
* 794 1721
= 15693 1
* 11501 705
* 2461 794
= 15696 1
* 11749 379
* 15678 1721
= 13840 15699
* 1721 127
= 1 15701
imp 11938 3994
imp 12016 7600
imp 15704 89
imp 15705 89
imp 11982 15706
imp 15707 89
imp 15708 89
imp 11945 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 11943 15723
imp 15724 89
imp 15703 15725
imp 15726 89
= 1046 12050
imp 15728 89
all 15729
imp 15730 89
+ 12055 379
= 5595 15732
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
imp 15731 15737
imp 15738 89
= 15701 1
imp 12170 15740
imp 15739 15741
imp 12048 15742
+ 1047 1
= 15744 5510
imp 15745 89
all 15746
imp 15747 89
* 1048 5595
s 15749
= 169 15750
imp 15751 89
all 15752
imp 15753 89
* 1 15750
+ 15755 17
= 5675 15756
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
imp 15754 15761
imp 15762 89
s 2917
+ 15764 1
= 15765 1047
imp 15766 89
all 15767
imp 15768 89
imp 15769 191
= 15744 2917
imp 15771 89
all 15772
imp 15773 89
+ 5226 112
= 15775 11809
* 732 6660
= 169 15777
imp 15778 89
all 15779
imp 15780 89
imp 15781 772
all 15782
all 15783
s 11946
* 15785 5
s 15786
= 1046 15787
imp 15788 89
all 15789
imp 15790 89
* 1 15787
+ 15792 379
= 17 15793
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
imp 15791 15798
imp 15799 89
imp 15800 89
imp 15784 15801
imp 15802 89
imp 15803 89
imp 748 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
= 169 6660
imp 15813 89
all 15814
imp 15815 89
imp 15816 772
all 15817
all 15818
* 6445 5
s 15820
= 577 15821
imp 15822 89
all 15823
imp 15824 89
* 1 15821
+ 15826 127
= 17 15827
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
imp 15825 15832
imp 15833 89
imp 15834 89
imp 15819 15835
imp 15836 89
imp 15837 89
imp 748 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 15846 1272
imp 15847 89
imp 15848 89
imp 15812 15849
imp 15850 89
imp 15851 89
imp 15776 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15774 15866
imp 15867 89
imp 15770 15868
imp 15869 89
= 1086 1
imp 15870 15871
imp 15763 15872
imp 15748 15873
all 15874
spec 12476 1036 3582
spec 15875 112 15876
spec 15743 379 15877
= 12205 12205
= 6755 12210
imp 15880 89
spec 15881 794 3582
mp 15879 15882 12600
intro 15883
subst 6799 12205 1076 12597 15884
mp 11918 15878 15885
mp 11933 15886 3582
mp 15727 15887 3582
refl 11787
law 15889
subst 15702 11787 379 15888 15890
subst 5281 379 11787 15891 5283
* 13839 15701
= 15893 1
+ 12642 12663
+ 112 15895
+ 112 15896
= 1 15699
= 15699 1
+ 12676 12676
+ 12676 15900
+ 12676 15901
+ 127 15902
+ 127 15903
* 15904 12526
= 15905 1
+ 127 12676
+ 12748 12748
+ 12748 15908
+ 12748 15909
+ 12676 15910
+ 12676 15911
+ 12676 15912
+ 12676 15913
+ 12676 15914
+ 127 15915
+ 15907 15916
= 15917 1
+ 12676 15916
+ 127 15919
= 15920 128
+ 12676 128
+ 127 12678
= 15922 15923
* 379 1084
+ 15925 8
+ 15925 1
+ 5 15927
= 15926 15928
all 15929
spec 34 12642 3582
spec 15930 112 15931
spec 15924 12663 15932
refl 12670
law 15934
subst 15921 12669 15896 15933 15935
+ 15907 1
= 15937 15923
spec 7413 12642 7414
spec 15938 12664 15939
subst 15918 12670 15897 15936 15940
* 127 12526
* 15903 12526
+ 15942 15943
= 15944 1
+ 15907 15943
= 15946 15937
= 15943 1
+ 12653 12662
spec 15938 12662 15939
* 15902 12526
+ 15942 15951
= 15952 1
+ 15907 15951
= 15954 15937
= 15951 1
+ 12676 12748
+ 12676 15909
+ 12676 15958
+ 12676 15959
+ 15957 15960
= 15961 1
+ 12748 15960
+ 12676 15963
= 15964 12678
= 15963 1
+ 12748 15959
+ 12676 15967
= 15968 12678
= 15967 1
+ 12748 15958
+ 12676 15971
= 15972 12678
+ 12748 12678
+ 12676 12750
= 15974 15975
* 1084 1084
* 379 15977
+ 15978 8
+ 15978 1
+ 5 15980
= 15979 15981
all 15982
spec 34 12655 3582
spec 15983 12642 15984
spec 15976 12657 15985
refl 12741
law 15987
subst 15973 12740 12659 15986 15988
spec 15976 12721 15985
subst 15970 12741 12660 15989 15990
refl 12735
law 15992
subst 15969 12734 12660 15991 15993
spec 15976 12722 15985
subst 15966 12735 12661 15994 15995
refl 12729
law 15997
subst 15965 12728 12661 15996 15998
+ 15957 1
= 16000 15975
+ 15925 5
+ 16002 1
= 16003 15926
all 16004
spec 23 12642 3582
spec 16005 12655 16006
spec 16001 12723 16007
subst 15962 12729 12662 15999 16008
* 12676 12526
* 15901 12526
+ 16010 16011
= 16012 1
+ 15957 16011
= 16014 16000
= 16011 1
+ 12676 15908
+ 12676 16017
+ 15957 16018
= 16019 1
+ 12748 16018
+ 12676 16021
= 16022 12678
= 16021 1
+ 12748 16017
+ 12676 16025
= 16026 12678
spec 15976 12656 15985
refl 12807
law 16029
subst 16027 12806 12721 16028 16030
spec 15976 12794 15985
subst 16024 12807 12722 16031 16032
refl 12801
law 16034
subst 16023 12800 12722 16033 16035
spec 16001 12795 16007
subst 16020 12801 12723 16036 16037
* 15900 12526
+ 16010 16039
= 16040 1
+ 15957 16039
= 16042 16000
= 16039 1
+ 15957 15957
= 16045 1
+ 12748 15957
+ 12676 16047
= 16048 12678
spec 15976 12655 15985
refl 12835
law 16051
subst 16049 12834 12794 16050 16052
spec 16001 12720 16007
subst 16046 12835 12795 16053 16054
+ 16010 16010
= 16056 1
+ 15957 16010
= 16058 16000
= 16010 1
* 12676 51
* 12676 1179
+ 16061 16062
= 16063 1
+ 12676 16062
= 16065 12678
* 127 11373
= 12880 16067
spec 11099 1036 11100
spec 16068 1036 16069
refl 12858
law 16071
subst 16066 12854 12655 16070 16072
+ 1 16062
= 16063 16074
spec 53 12642 3582
refl 12855
law 16077
subst 16075 12853 12642 16076 16078
subst 16064 12858 12720 16073 16079
* 12676 231
+ 16061 12880
= 16081 16082
* 15925 8
* 15925 5
* 15925 1
+ 16085 16086
= 16084 16087
all 16088
spec 74 12642 3582
spec 16089 51 16090
spec 16083 1036 16091
subst 16060 12855 12720 16080 16092
refl 12847
law 16094
subst 16059 12783 12720 16093 16095
+ 1 16010
= 16056 16097
refl 12844
law 16099
subst 16098 12783 12720 16093 16100
subst 16057 12847 12830 16096 16101
* 15900 1
+ 12880 12880
= 16103 16104
* 16002 1
+ 16086 59
= 16106 16107
all 16108
spec 80 12642 3582
spec 16109 12642 16110
spec 16105 11424 16111
subst 16044 12844 12830 16102 16112
subst 16044 12830 12795 16055 16113
refl 12826
law 16115
subst 16043 12822 12795 16114 16116
+ 1 16039
= 16040 16118
refl 12823
law 16120
subst 16119 12783 12720 16093 16121
subst 16041 12826 12796 16117 16122
* 15901 1
+ 12880 16103
= 16124 16125
spec 16109 12643 16110
spec 16126 11424 16127
subst 16016 12823 12796 16123 16128
subst 16016 12796 12723 16038 16129
refl 12788
law 16131
subst 16015 12784 12723 16130 16132
+ 1 16011
= 16012 16134
refl 12785
law 16136
subst 16135 12783 12720 16093 16137
subst 16013 12788 12724 16133 16138
* 15902 1
+ 12880 16124
= 16140 16141
spec 16109 12644 16110
spec 16142 11424 16143
subst 15956 12785 12724 16139 16144
subst 15956 12724 12662 16009 16145
refl 12712
law 16147
subst 15955 12708 12662 16146 16148
+ 1 15951
= 15952 16150
= 15942 1
+ 3882 12676
+ 1 12676
= 16153 16154
refl 12948
law 16156
subst 16155 3880 112 3887 16157
spec 3893 1036 3900
subst 16152 12948 12653 16158 16159
refl 12709
law 16161
subst 16151 12696 12653 16160 16162
subst 15953 12712 15949 16149 16163
* 15903 1
+ 3627 16140
= 16165 16166
* 490 1
+ 3709 59
= 16168 16169
all 16170
spec 80 112 3582
spec 16171 12645 16172
spec 16167 11424 16173
subst 15948 12709 15949 16164 16174
subst 15948 15949 12664 15950 16175
refl 12701
law 16177
subst 15947 12697 12664 16176 16178
+ 1 15943
= 15944 16180
refl 12698
law 16182
subst 16181 12696 12653 16160 16183
subst 15945 12701 12665 16179 16184
* 15904 1
+ 3627 16165
= 16186 16187
spec 16171 12646 16172
spec 16188 11424 16189
subst 15906 12698 12665 16185 16190
subst 15906 12665 15897 15941 16191
* 15904 1721
= 16193 16186
refl 12984
law 16195
subst 16194 1321 11424 12563 16196
* 1 1721
= 15699 16198
= 15678 1
+ 1179 1179
+ 1179 16201
+ 1179 16202
+ 51 16203
+ 51 16204
* 16205 127
= 16206 1
* 16204 127
+ 3853 16208
= 16209 1
+ 127 16208
= 16211 128
= 16208 1
* 16203 127
+ 3853 16214
= 16215 1
+ 127 16214
= 16217 128
= 16214 1
* 1179 127
* 16202 127
+ 16220 16221
= 16222 1
+ 12676 16221
= 16224 12678
= 16221 1
* 16201 127
+ 16220 16227
= 16228 1
+ 12676 16227
= 16230 12678
= 16227 1
+ 16220 16220
= 16233 1
+ 12676 16220
= 16235 12678
= 11373 11263
spec 66 1036 3582
spec 16237 112 16238
refl 13044
law 16240
subst 16236 13023 12642 16239 16241
+ 1 16220
= 16233 16243
refl 13041
law 16245
subst 16244 13023 12642 16239 16246
subst 16234 13044 12643 16242 16247
* 16201 1
+ 11373 11373
= 16249 16250
* 10998 1
* 1084 1
+ 16253 59
= 16252 16254
all 16255
spec 80 1036 3582
spec 16256 1036 16257
spec 16251 112 16258
subst 16232 13041 12643 16248 16259
refl 13037
law 16261
subst 16231 13033 12643 16260 16262
+ 1 16227
= 16228 16264
refl 13034
law 16266
subst 16265 13023 12642 16239 16267
subst 16229 13037 12644 16263 16268
* 16202 1
+ 11373 16249
= 16270 16271
spec 16256 11279 16257
spec 16272 112 16273
subst 16226 13034 12644 16269 16274
refl 13028
law 16276
subst 16225 13024 12644 16275 16277
+ 1 16221
= 16222 16279
refl 13025
law 16281
subst 16280 13023 12642 16239 16282
subst 16223 13028 12645 16278 16283
* 16203 1
+ 11373 16270
= 16285 16286
spec 16256 12996 16257
spec 16287 112 16288
subst 16219 13025 12645 16284 16289
refl 13017
law 16291
subst 16218 13013 12645 16290 16292
+ 1 16214
= 16215 16294
refl 13014
law 16296
subst 16295 3223 112 3866 16297
subst 16216 13017 12646 16293 16298
* 16204 1
+ 55 16285
= 16300 16301
spec 3731 12997 3732
spec 16302 112 16303
subst 16213 13014 12646 16299 16304
refl 13008
law 16306
subst 16212 13004 12646 16305 16307
+ 1 16208
= 16209 16309
refl 13005
law 16311
subst 16310 3223 112 3866 16312
subst 16210 13008 12647 16308 16313
* 16205 1
+ 55 16300
= 16315 16316
spec 3731 12998 3732
spec 16317 112 16318
subst 16207 13005 12647 16314 16319
= 15678 2646
= 13839 1
+ 51 16201
* 7070 16323
= 16324 1
+ 16323 16323
= 16326 1
+ 16201 16323
+ 51 16328
= 16329 231
= 16328 1
+ 51 12996
+ 1036 16332
+ 1179 231
= 16334 12539
spec 10947 51 10948
spec 16335 12996 16336
+ 1179 16323
+ 1179 16338
= 16339 6755
spec 16335 11279 16336
refl 13138
law 16342
subst 16340 13137 16332 16341 16343
+ 16201 1
+ 1179 6755
= 16345 16346
spec 11001 1036 11002
spec 16347 11280 16348
subst 16331 13138 16333 16344 16349
subst 16331 16333 12998 16337 16350
refl 13129
law 16352
subst 16330 13128 12998 16351 16353
+ 16323 1
+ 51 16345
= 16355 16356
spec 7103 11279 7104
spec 16357 11280 16358
subst 16327 13129 12999 16354 16359
* 51 16323
+ 16361 16361
= 16362 1
+ 16323 16361
= 16364 16355
= 16361 1
* 51 16201
+ 4933 16367
= 16368 1
+ 51 16367
= 16370 231
= 16367 1
+ 11243 11243
= 16373 1
+ 1179 11243
= 16375 6755
refl 13182
law 16377
subst 16376 11240 1036 11256 16378
+ 1 11243
= 16373 16380
refl 13179
law 16382
subst 16381 11240 1036 11256 16383
subst 16374 13182 11279 16379 16384
* 51 6755
+ 11243 55
= 16386 16387
spec 7139 1036 7140
spec 16388 1036 16389
subst 16372 13179 11279 16385 16390
refl 13175
law 16392
subst 16371 13171 11279 16391 16393
+ 1 16367
= 16368 16395
refl 13172
law 16397
subst 16396 4933 51 5010 16398
subst 16369 13175 11280 16394 16399
spec 7135 11279 7141
subst 16366 13172 11280 16400 16401
refl 13166
law 16403
subst 16365 13162 11280 16402 16404
+ 1 16361
= 16362 16406
refl 13163
law 16408
subst 16407 13162 11280 16402 16409
subst 16363 13166 13124 16405 16410
spec 7155 11280 7156
subst 16325 13163 13124 16411 16412
subst 16325 13124 12999 16360 16413
* 7070 13838
= 16415 7153
= 13838 1
+ 16201 51
= 16418 1
spec 16335 1036 16336
+ 1179 2461
= 16421 6755
refl 13229
law 16423
subst 16422 11501 11424 12546 16424
spec 16347 51 16348
subst 16419 13229 11432 16425 16426
subst 16419 11432 11280 16420 16427
= 13838 12282
= 2206 1
* 7070 1179
= 16431 1
spec 7155 1036 7156
subst 16432 13179 11279 16385 16433
= 2206 11263
refl 2130
law 16436
subst 16435 732 7070 7208 16437
subst 16430 13240 11279 16434 16438
refl 11748
law 16440
subst 16429 2130 11279 16439 16441
subst 16417 13226 11280 16428 16442
refl 13222
law 16444
subst 16416 11748 11280 16443 16445
* 1 13838
= 13839 16447
refl 11749
law 16449
subst 16448 732 7070 7208 16450
subst 16322 13222 13121 16446 16451
subst 16322 13121 12999 16414 16452
refl 12335
law 16454
subst 16321 11749 12999 16453 16455
subst 16200 13000 12647 16320 16456
refl 12357
law 16458
subst 16199 12335 12647 16457 16459
subst 15899 12984 12648 16197 16460
subst 15899 12648 15897 16192 16461
subst 15898 12357 15897 16462 16459
* 16205 15907
= 16464 1
* 51 15907
* 16204 15907
+ 16466 16467
= 16468 1
+ 15907 16467
= 16470 15937
= 16467 1
* 16203 15907
+ 16466 16473
= 16474 1
+ 15907 16473
= 16476 15937
= 16473 1
* 1179 15907
* 16202 15907
+ 16479 16480
= 16481 1
+ 15957 16480
= 16483 16000
= 16480 1
* 16201 15907
+ 16479 16486
= 16487 1
+ 15957 16486
= 16489 16000
= 16486 1
+ 16479 16479
= 16492 1
+ 15957 16479
= 16494 16000
= 16479 1
* 1179 12676
+ 16220 16497
= 16498 1
+ 12676 16497
= 16500 12678
= 16497 1
* 16220 1179
= 16503 11263
refl 13333
law 16505
subst 16504 13023 12642 16239 16506
= 1 16503
* 16220 1
* 1179 3627
= 16509 16510
* 1084 5
* 16512 1
* 1084 59
= 16513 16514
all 16515
spec 86 1036 3582
spec 16516 112 16517
spec 16511 1036 16518
subst 16508 13333 13325 16519 16506
subst 16502 13333 12854 16507 16520
subst 16502 12854 12655 16070 16521
refl 13329
law 16523
subst 16501 13325 12655 16522 16524
+ 1 16497
= 16498 16526
refl 13326
law 16528
subst 16527 13023 12642 16239 16529
subst 16499 13329 12720 16525 16530
* 1179 128
+ 16220 11373
= 16532 16533
* 1084 8
+ 16512 16253
= 16535 16536
all 16537
spec 74 1036 3582
spec 16538 112 16539
spec 16534 12642 16540
subst 16496 13326 12720 16531 16541
refl 13320
law 16543
subst 16495 13299 12720 16542 16544
+ 1 16479
= 16492 16546
refl 13317
law 16548
subst 16547 13299 12720 16542 16549
subst 16493 13320 12830 16545 16550
spec 16251 12653 16258
subst 16491 13317 12830 16551 16552
subst 16491 12830 12795 16055 16553
refl 13313
law 16555
subst 16490 13309 12795 16554 16556
+ 1 16486
= 16487 16558
refl 13310
law 16560
subst 16559 13299 12720 16542 16561
subst 16488 13313 12796 16557 16562
spec 16272 12653 16273
subst 16485 13310 12796 16563 16564
subst 16485 12796 12723 16038 16565
refl 13304
law 16567
subst 16484 13300 12723 16566 16568
+ 1 16480
= 16481 16570
refl 13301
law 16572
subst 16571 13299 12720 16542 16573
subst 16482 13304 12724 16569 16574
spec 16287 12653 16288
subst 16478 13301 12724 16575 16576
subst 16478 12724 12662 16009 16577
refl 13293
law 16579
subst 16477 13289 12662 16578 16580
+ 1 16473
= 16474 16582
= 16466 1
* 51 12676
+ 3853 16585
= 16586 1
+ 127 16585
= 16588 128
spec 56 12642 3582
refl 13415
law 16591
subst 16589 13411 12642 16590 16592
+ 1 16585
= 16586 16594
refl 13412
law 16596
subst 16595 3223 112 3866 16597
subst 16587 13415 12653 16593 16598
* 51 128
+ 3853 55
= 16600 16601
spec 7139 112 7140
spec 16602 12642 16603
subst 16584 13412 12653 16599 16604
refl 13290
law 16606
subst 16583 13279 12653 16605 16607
subst 16475 13293 15949 16581 16608
spec 16302 12653 16303
subst 16472 13290 15949 16609 16610
subst 16472 15949 12664 15950 16611
refl 13284
law 16613
subst 16471 13280 12664 16612 16614
+ 1 16467
= 16468 16616
refl 13281
law 16618
subst 16617 13279 12653 16605 16619
subst 16469 13284 12665 16615 16620
spec 16317 12653 16318
subst 16465 13281 12665 16621 16622
subst 16465 12665 15897 15941 16623
* 16205 15701
= 16625 16315
* 12526 127
= 16627 1
+ 3853 16220
= 16629 1
+ 127 16220
= 16631 128
refl 13462
law 16633
subst 16632 13023 12642 16239 16634
= 16629 16243
refl 13459
law 16637
subst 16636 3223 112 3866 16638
subst 16630 13462 12653 16635 16639
* 12526 1
+ 55 11373
= 16641 16642
spec 3731 1036 3732
spec 16643 112 16644
subst 16628 13459 12653 16640 16645
= 15701 2646
subst 16647 1321 11424 12563 15890
subst 15740 13456 12653 16646 16648
refl 13453
law 16650
subst 16626 11787 12653 16649 16651
* 1 15701
= 15893 16653
refl 12619
law 16655
subst 16654 11749 12999 16453 16656
subst 15894 13453 13274 16652 16657
subst 15894 13274 15897 16624 16658
subst 15894 15897 12357 16463 16659
subst 15700 11787 379 15892 16660
= 705 0
imp 13613 16662
* 59 1084
= 16664 17
imp 16665 89
imp 1146 16666
imp 16667 89
imp 16668 89
imp 13696 16669
imp 16670 89
imp 16671 89
imp 13661 16672
imp 16673 89
imp 16674 89
imp 13622 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 13619 16689
imp 16690 89
imp 16663 16691
imp 16692 89
= 794 0
imp 13731 16694
* 59 1047
= 16696 17
imp 16697 89
imp 1146 16698
imp 16699 89
imp 16700 89
imp 13812 16701
imp 16702 89
imp 16703 89
imp 13777 16704
imp 16705 89
imp 16706 89
imp 13740 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 13737 16721
imp 16722 89
imp 16695 16723
imp 16724 89
= 15696 13840
imp 12170 16726
imp 16725 16727
s 13508
+ 16729 1
= 16730 11153
imp 16731 89
all 16732
imp 16733 89
imp 16734 1306
+ 11153 1
= 16736 13508
imp 16737 89
all 16738
imp 16739 89
+ 13519 112
= 16741 13520
+ 6660 51
* 732 16743
= 169 16744
imp 16745 89
all 16746
imp 16747 89
imp 16748 772
all 16749
all 16750
s 13624
* 16752 5
s 16753
= 1046 16754
imp 16755 89
all 16756
imp 16757 89
* 1 16754
+ 16759 379
= 17 16760
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
imp 16758 16765
imp 16766 89
imp 16767 89
imp 16751 16768
imp 16769 89
imp 16770 89
imp 748 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
= 169 16743
imp 16780 89
all 16781
imp 16782 89
imp 16783 772
all 16784
all 16785
s 13623
* 16787 5
s 16788
= 577 16789
imp 16790 89
all 16791
imp 16792 89
* 1 16789
+ 16794 127
= 17 16795
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
imp 16793 16800
imp 16801 89
imp 16802 89
imp 16786 16803
imp 16804 89
imp 16805 89
imp 748 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
imp 16814 1378
imp 16815 89
imp 16816 89
imp 16779 16817
imp 16818 89
imp 16819 89
imp 16742 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
imp 16740 16834
imp 16835 89
imp 16735 16836
imp 16837 89
* 13724 5
+ 3013 51
* 732 16840
* 16841 1
= 16839 16842
imp 15870 16843
imp 16838 16844
all 16845
spec 2631 1036 3582
spec 16846 705 16847
spec 16728 379 16848
imp 4941 16694
imp 1667 16701
imp 16851 89
imp 16852 89
imp 4982 16853
imp 16854 89
imp 16855 89
imp 4947 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 4946 16870
imp 16871 89
imp 16850 16872
imp 16873 89
subst 12547 11501 11424 12546 12561
subst 12545 11424 11501 16875 12563
subst 16874 1321 11501 16876 3582
mp 16693 16849 16877
mp 15727 16878 3582
subst 15697 15698 12357 16661 16879
+ 705 10785
= 1 15696
* 11424 705
* 12526 794
= 16884 1
+ 9749 11315
* 1179 794
+ 11462 16887
= 16888 1
+ 705 11315
+ 794 16887
= 16891 9988
spec 16237 705 16238
refl 16890
law 16894
subst 16892 11315 10785 16893 16895
+ 1 16887
= 16888 16897
refl 16886
law 16899
subst 16898 9749 705 14775 16900
subst 16889 16890 16881 16896 16901
spec 16643 705 16644
subst 16885 16886 16881 16902 16903
= 15696 14187
refl 15695
law 16906
subst 16905 11501 11424 12546 16907
subst 15697 16883 16881 16904 16908
subst 16882 15695 16881 16909 16907
* 705 11424
* 794 12526
= 16912 1
+ 10101 10785
+ 14576 10880
+ 1 10880
= 16915 16916
spec 53 705 3582
refl 16914
law 16919
subst 16917 10101 705 16918 16920
* 794 231
+ 14576 10120
= 16922 16923
* 1036 8
+ 14198 11318
= 16925 16926
all 16927
spec 74 705 3582
spec 16928 51 16929
spec 16924 1036 16930
subst 16913 16914 16881 16921 16931
= 15693 10120
* 705 1321
refl 16934
law 16935
subst 16933 1321 11424 12563 16936
subst 15694 16911 16881 16932 16937
subst 15694 16881 15695 16910 16938
subst 15694 15695 12357 16880 16939
subst 15692 1321 193 3582 16940
mp 15676 15690 16941
mp 15674 3582 16942
intro 16943
gen 16944
mp 15655 15673 16945
intro 16946
dne 16947
subst 12359 534 12331 16948 12617
= 12347 11751
= 1 534
= 1 11786
+ 2215 1
= 16953 794
imp 16954 89
all 16955
imp 16956 89
= 527 0
imp 16957 16958
= 9988 2214
imp 16960 89
all 16961
imp 16962 89
+ 1084 112
= 16964 3013
= 169 11954
imp 16966 89
all 16967
imp 16968 89
imp 16969 772
all 16970
all 16971
s 12075
* 16973 5
s 16974
= 1046 16975
imp 16976 89
all 16977
imp 16978 89
* 1 16975
+ 16980 379
= 17 16981
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
imp 16979 16986
imp 16987 89
imp 16988 89
imp 16972 16989
imp 16990 89
imp 16991 89
imp 748 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
= 169 5510
imp 17001 89
all 17002
imp 17003 89
imp 17004 772
all 17005
all 17006
* 5759 5
s 17008
= 577 17009
imp 17010 89
all 17011
imp 17012 89
* 1 17009
+ 17014 127
= 17 17015
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
imp 17013 17020
imp 17021 89
imp 17022 89
imp 17007 17023
imp 17024 89
imp 17025 89
imp 748 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
* 59 1036
= 17035 17
imp 17036 89
imp 1146 17037
imp 17038 89
imp 17039 89
imp 17034 17040
imp 17041 89
imp 17042 89
imp 17000 17043
imp 17044 89
imp 17045 89
imp 16965 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
all 17058
imp 17059 89
imp 16963 17060
imp 17061 89
imp 16959 17062
imp 17063 89
* 1187 1038
s 17065
= 169 17066
imp 17067 89
all 17068
imp 17069 89
* 1 17066
+ 17071 17
= 5226 17072
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
imp 17070 17077
imp 17078 89
= 9988 1076
imp 17080 89
all 17081
imp 17082 89
imp 11793 191
imp 11871 1272
imp 17085 89
imp 17086 89
imp 11837 17087
imp 17088 89
imp 17089 89
imp 11800 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 11798 17104
imp 17105 89
imp 17084 17106
imp 17107 89
= 11786 1
imp 17108 17109
imp 12406 17110
imp 12410 17111
= 169 12416
imp 17113 89
all 17114
imp 17115 89
+ 12421 17
= 5595 17117
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
imp 17116 17122
imp 17123 89
= 1322 1
imp 12040 17125
imp 17124 17126
imp 12414 17127
all 17128
spec 12198 705 3582
spec 17129 5 17130
spec 17112 527 17131
= 6750 5
imp 17133 89
all 17134
imp 17135 89
= 1 12205
subst 17137 12202 12227 12236 12296
= 12227 12227
= 9988 12250
imp 17140 89
spec 17141 794 3582
refl 12227
law 17143
mp 17139 17142 17144
intro 17145
subst 17136 12227 12202 17138 17146
subst 17136 12202 1047 12290 17147
mp 17083 17132 17148
mp 17079 17149 3582
mp 17064 17150 3582
refl 1223
law 17152
subst 16952 1223 527 17151 17153
refl 527
law 17155
subst 16951 527 1223 17154 17156
* 12335 11786
= 17158 1
+ 13960 13961
+ 13960 17160
+ 13959 17161
+ 13959 17162
+ 13959 17163
+ 13959 17164
+ 13957 17165
+ 13957 17166
+ 13955 17167
+ 13955 17168
= 1 11751
= 11751 1
+ 10816 12992
+ 10816 17172
+ 10816 17173
+ 10816 17174
+ 705 17175
+ 705 17176
+ 51 17177
+ 51 17178
* 17179 13955
+ 13985 12997
+ 13985 17181
+ 13985 17182
+ 13985 17183
+ 794 17184
+ 794 17185
+ 51 17186
+ 51 17187
* 17188 13996
= 17189 1
* 17178 13955
+ 13999 17191
* 17187 13996
+ 14002 17193
= 17194 1
+ 13955 17191
+ 13996 17193
= 17197 14008
= 17193 1
* 17177 13955
+ 13999 17200
* 17186 13996
+ 14002 17202
= 17203 1
+ 13955 17200
+ 13996 17202
= 17206 14008
= 17202 1
* 17176 13955
+ 14020 17209
* 17185 13996
+ 14023 17211
= 17212 1
+ 13957 17209
+ 14029 17211
= 17215 14031
= 17211 1
* 17175 13955
+ 14020 17218
* 17184 13996
+ 14023 17220
= 17221 1
+ 13957 17218
+ 14029 17220
= 17224 14031
= 17220 1
* 17174 13955
+ 14061 17227
* 17183 13996
+ 14064 17229
= 17230 1
+ 13959 17227
+ 14070 17229
= 17233 14072
= 17229 1
* 17173 13955
+ 14061 17236
* 17182 13996
+ 14064 17238
= 17239 1
+ 13959 17236
+ 14070 17238
= 17242 14072
= 17238 1
* 17172 13955
+ 14061 17245
* 17181 13996
+ 14064 17247
= 17248 1
+ 13959 17245
+ 14070 17247
= 17251 14072
= 17247 1
* 12992 13955
+ 14061 17254
* 12997 13996
+ 14064 17256
= 17257 1
+ 13959 17254
+ 14070 17256
= 17260 14072
= 17256 1
* 12991 13955
+ 14102 17263
* 12996 13996
+ 14104 17265
= 17266 1
+ 13960 17263
+ 14108 17265
= 17269 14110
= 17265 1
+ 14102 14093
+ 14104 14095
= 17273 1
+ 13960 14093
+ 14108 14095
= 17276 14110
refl 17275
law 17278
subst 17277 14093 13961 14160 17279
= 17273 14164
refl 17272
law 17282
subst 17281 14102 13960 14149 17283
subst 17274 17275 17160 17280 17284
spec 13069 13955 13070
subst 17271 17272 17160 17285 17286
refl 17268
law 17288
subst 17270 17263 17160 17287 17289
+ 1 17265
= 17266 17291
refl 17264
law 17293
subst 17292 14102 13960 14149 17294
subst 17267 17268 17161 17290 17295
spec 13084 13955 13085
subst 17262 17264 17161 17296 17297
refl 17259
law 17299
subst 17261 17254 17161 17298 17300
+ 1 17256
= 17257 17302
refl 17255
law 17304
subst 17303 14061 13959 14249 17305
subst 17258 17259 17162 17301 17306
* 17181 1
+ 14243 13082
= 17308 17309
spec 14263 12992 14264
spec 17310 13955 17311
subst 17253 17255 17162 17307 17312
refl 17250
law 17314
subst 17252 17245 17162 17313 17315
+ 1 17247
= 17248 17317
refl 17246
law 17319
subst 17318 14061 13959 14249 17320
subst 17249 17250 17163 17316 17321
* 17182 1
+ 14243 17308
= 17323 17324
spec 14263 17172 14264
spec 17325 13955 17326
subst 17244 17246 17163 17322 17327
refl 17241
law 17329
subst 17243 17236 17163 17328 17330
+ 1 17238
= 17239 17332
refl 17237
law 17334
subst 17333 14061 13959 14249 17335
subst 17240 17241 17164 17331 17336
* 17183 1
+ 14243 17323
= 17338 17339
spec 14263 17173 14264
spec 17340 13955 17341
subst 17235 17237 17164 17337 17342
refl 17232
law 17344
subst 17234 17227 17164 17343 17345
+ 1 17229
= 17230 17347
refl 17228
law 17349
subst 17348 14061 13959 14249 17350
subst 17231 17232 17165 17346 17351
* 17184 1
+ 14243 17338
= 17353 17354
spec 14263 17174 14264
spec 17355 13955 17356
subst 17226 17228 17165 17352 17357
refl 17223
law 17359
subst 17225 17218 17165 17358 17360
+ 1 17220
= 17221 17362
refl 17219
law 17364
subst 17363 14020 13957 14338 17365
subst 17222 17223 17166 17361 17366
* 17185 1
+ 10120 17353
= 17368 17369
spec 14349 17175 14350
spec 17370 13955 17371
subst 17217 17219 17166 17367 17372
refl 17214
law 17374
subst 17216 17209 17166 17373 17375
+ 1 17211
= 17212 17377
refl 17210
law 17379
subst 17378 14020 13957 14338 17380
subst 17213 17214 17167 17376 17381
* 17186 1
+ 10120 17368
= 17383 17384
spec 14349 17176 14350
spec 17385 13955 17386
subst 17208 17210 17167 17382 17387
refl 17205
law 17389
subst 17207 17200 17167 17388 17390
+ 1 17202
= 17203 17392
refl 17201
law 17394
subst 17393 13999 13955 14404 17395
subst 17204 17205 17168 17391 17396
* 17187 1
+ 55 17383
= 17398 17399
spec 3731 17177 3732
spec 17400 13955 17401
subst 17199 17201 17168 17397 17402
refl 17196
law 17404
subst 17198 17191 17168 17403 17405
+ 1 17193
= 17194 17407
refl 17192
law 17409
subst 17408 13999 13955 14404 17410
subst 17195 17196 17169 17406 17411
* 17188 1
+ 55 17398
= 17413 17414
spec 3731 17178 3732
spec 17415 13955 17416
subst 17190 17192 17169 17412 17417
* 17179 69
* 17188 363
= 17420 17413
refl 17419
law 17422
subst 17421 69 13955 14435 17423
= 11751 14439
= 11750 1
* 12994 9835
* 12999 11422
= 17428 1
+ 51 17176
+ 9835 17430
+ 51 17185
+ 11422 17432
= 17433 1
+ 705 17430
+ 51 17435
+ 794 17432
+ 51 17437
= 17438 231
spec 12256 17176 12262
refl 17436
law 17441
subst 17439 17435 17178 17440 17442
+ 11422 1
= 17444 12255
spec 7103 705 7104
spec 17445 17430 17446
subst 17434 17436 17179 17443 17447
* 12993 9835
+ 10166 17449
* 12998 11422
+ 11453 17451
= 17452 1
+ 9835 17449
+ 11422 17451
= 17455 17444
= 17451 1
+ 9835 17175
spec 17445 17175 17446
* 12992 9835
+ 10166 17460
* 12997 11422
+ 11453 17462
= 17463 1
+ 9835 17460
+ 11422 17462
= 17466 17444
= 17462 1
+ 10816 12991
+ 10816 17469
+ 10816 17470
+ 14527 17471
+ 13985 12996
+ 13985 17473
+ 13985 17474
+ 14532 17475
= 17476 1
+ 794 17471
+ 10816 17478
+ 1036 17475
+ 13985 17480
= 17481 14542
= 17480 1
+ 794 17470
+ 10816 17484
+ 1036 17474
+ 13985 17486
= 17487 14542
= 17486 1
+ 794 17469
+ 10816 17490
+ 1036 17473
+ 13985 17492
= 17493 14542
spec 14558 12991 14559
refl 17491
law 17496
subst 17494 17490 17172 17495 17497
spec 14558 17469 14559
subst 17489 17491 17173 17498 17499
refl 17485
law 17501
subst 17488 17484 17173 17500 17502
spec 14558 17470 14559
subst 17483 17485 17174 17503 17504
refl 17479
law 17506
subst 17482 17478 17174 17505 17507
+ 14532 1
= 17509 14557
+ 14258 1
+ 14257 8
= 17511 17512
all 17513
spec 23 10816 3582
spec 17514 794 17515
spec 17510 17471 17516
subst 17477 17479 17175 17508 17517
* 794 9835
* 12991 9835
+ 17519 17520
* 1036 11422
* 12996 11422
+ 17522 17523
= 17524 1
+ 14527 17520
+ 14532 17523
= 17527 17509
= 17523 1
+ 14527 13975
+ 14532 13987
= 17531 1
+ 794 13975
+ 10816 17533
+ 1036 13987
+ 13985 17535
= 17536 14542
= 17535 1
+ 794 13974
+ 10816 17539
+ 1036 13986
+ 13985 17541
= 17542 14542
spec 14558 11275 14559
refl 17540
law 17545
subst 17543 17539 17469 17544 17546
spec 14558 13974 14559
subst 17538 17540 17470 17547 17548
refl 17534
law 17550
subst 17537 17533 17470 17549 17551
spec 17510 13975 17516
subst 17532 17534 17471 17552 17553
* 11275 9835
+ 17519 17555
* 11279 11422
+ 17522 17557
= 17558 1
+ 14527 17555
+ 14532 17557
= 17561 17509
= 17557 1
+ 14527 14527
+ 14532 14532
= 17565 1
spec 17510 14527 17516
subst 17566 14552 13975 14563 17567
+ 17519 17519
+ 17522 17522
= 17570 1
+ 14527 17519
+ 14532 17522
= 17573 17509
= 17522 1
+ 14576 10715
+ 14579 14640
= 17577 1
+ 794 10715
+ 1036 14640
= 17580 6750
refl 17579
law 17582
subst 17581 10715 10816 14663 17583
= 17577 14667
refl 17576
law 17586
subst 17585 14576 794 14706 17587
subst 17578 17579 14608 17584 17588
spec 14713 705 14714
subst 17575 17576 14608 17589 17590
subst 17575 14608 14527 14613 17591
refl 17572
law 17593
subst 17574 17519 14527 17592 17594
+ 1 17522
= 17570 17596
refl 17569
law 17598
subst 17597 17519 14527 17592 17599
subst 17571 17572 17564 17595 17600
spec 11370 9835 11378
subst 17563 17569 17564 17601 17602
subst 17563 17564 13975 17568 17603
refl 17560
law 17605
subst 17562 17555 13975 17604 17606
+ 1 17557
= 17558 17608
refl 17556
law 17610
subst 17609 17519 14527 17592 17611
subst 17559 17560 17530 17607 17612
spec 13069 9835 13070
subst 17529 17556 17530 17613 17614
subst 17529 17530 17471 17554 17615
refl 17526
law 17617
subst 17528 17520 17471 17616 17618
+ 1 17523
= 17524 17620
refl 17521
law 17622
subst 17621 17519 14527 17592 17623
subst 17525 17526 17472 17619 17624
spec 13084 9835 13085
subst 17468 17521 17472 17625 17626
subst 17468 17472 17175 17518 17627
refl 17465
law 17629
subst 17467 17460 17175 17628 17630
+ 1 17462
= 17463 17632
= 11453 1
= 11463 1
= 11466 231
refl 10174
law 17637
subst 17636 9749 705 14775 17638
= 11463 14779
refl 10172
law 17641
subst 17640 4933 51 5010 17642
subst 17635 10174 9835 17639 17643
spec 7135 705 7141
subst 17634 10172 9835 17644 17645
refl 17461
law 17647
subst 17633 10166 9835 17646 17648
subst 17464 17465 17458 17631 17649
spec 13099 9835 13100
subst 17457 17461 17458 17650 17651
subst 17457 17458 17430 17459 17652
refl 17454
law 17654
subst 17456 17449 17430 17653 17655
+ 1 17451
= 17452 17657
refl 17450
law 17659
subst 17658 10166 9835 17646 17660
subst 17453 17454 17431 17656 17661
spec 13114 9835 13115
subst 17429 17450 17431 17662 17663
subst 17429 17431 17179 17448 17664
* 12994 1222
* 12999 1187
= 17667 13112
= 1187 1
= 1 2470
= 2470 1
= 11505 193
add0 705
law 17673
refl 9873
law 17675
subst 17672 9872 705 17674 17676
addS 705 0
law 17678
subst 17671 9873 1222 17677 17679
refl 9869
law 17681
subst 17670 9869 1222 17680 17682
subst 17669 9869 9835 14918 17683
refl 17666
law 17685
subst 17668 1222 9835 17684 17686
* 1 1187
= 11750 17688
refl 11740
law 17690
subst 17689 11739 12994 13262 17691
subst 17426 17666 17427 17687 17692
subst 17426 17427 17179 17665 17693
refl 11741
law 17695
subst 17425 11740 17179 17694 17696
subst 17171 17419 17180 17424 17697
subst 17171 17180 17169 17418 17698
subst 17170 11741 17169 17699 17696
+ 5 14212
* 12640 17701
* 12647 12650
= 17703 1
+ 13955 13957
+ 13955 17166
+ 17705 17706
+ 13996 14029
+ 14108 14985
+ 14108 17709
+ 14070 17710
+ 14070 17711
+ 14070 17712
+ 14070 17713
+ 14029 17714
+ 13996 17715
+ 17708 17716
= 17717 1
+ 13957 17706
+ 13955 17719
+ 14029 17716
+ 13996 17721
= 17722 14008
+ 14029 14008
+ 13996 14031
= 17724 17725
+ 15019 1
+ 5 17727
= 15022 17728
all 17729
spec 34 13957 3582
spec 17730 13955 17731
spec 17726 17166 17732
refl 17720
law 17734
subst 17723 17719 17168 17733 17735
+ 17708 1
= 17737 17725
spec 15056 13957 15057
spec 17738 17706 17739
subst 17718 17720 17169 17736 17740
* 17 17701
* 12639 17701
+ 17742 17743
* 112 12650
* 12646 12650
+ 17745 17746
= 17747 1
+ 17705 17743
+ 17708 17746
= 17750 17737
= 17746 1
+ 17705 17165
spec 17738 17165 17739
* 12638 17701
+ 17742 17755
* 12645 12650
+ 17745 17757
= 17758 1
+ 17705 17755
+ 17708 17757
= 17761 17737
= 17757 1
+ 13959 17160
+ 13959 17764
+ 13959 17765
+ 15081 17766
+ 14070 17709
+ 14070 17768
+ 14070 17769
+ 15086 17770
= 17771 1
+ 13960 17766
+ 13959 17773
+ 14108 17770
+ 14070 17775
= 17776 14072
= 17775 1
+ 13960 17765
+ 13959 17779
+ 14108 17769
+ 14070 17781
= 17782 14072
= 17781 1
+ 13960 17764
+ 13959 17785
+ 14108 17768
+ 14070 17787
= 17788 14072
spec 15111 17160 15119
refl 17786
law 17791
subst 17789 17785 17162 17790 17792
spec 15111 17764 15119
subst 17784 17786 17163 17793 17794
refl 17780
law 17796
subst 17783 17779 17163 17795 17797
spec 15111 17765 15119
subst 17778 17780 17164 17798 17799
refl 17774
law 17801
subst 17777 17773 17164 17800 17802
+ 15086 1
= 17804 15110
* 127 14257
* 112 17806
+ 17807 5
+ 17808 1
+ 17807 8
= 17809 17810
all 17811
spec 23 13959 3582
spec 17812 13960 17813
spec 17805 17766 17814
subst 17772 17774 17165 17803 17815
* 12621 17701
* 12637 17701
+ 17817 17818
* 12642 12650
* 12644 12650
+ 17820 17821
= 17822 1
+ 15081 17818
+ 15086 17821
= 17825 17804
= 17821 1
+ 15081 13963
+ 15086 14987
= 17829 1
+ 13960 13963
+ 13959 17831
+ 14108 14987
+ 14070 17833
= 17834 14072
= 17833 1
+ 13960 13962
+ 13959 17837
+ 14108 14986
+ 14070 17839
= 17840 14072
spec 15111 13961 15119
refl 17838
law 17843
subst 17841 17837 17764 17842 17844
spec 15111 13962 15119
subst 17836 17838 17765 17845 17846
refl 17832
law 17848
subst 17835 17831 17765 17847 17849
spec 17805 13963 17814
subst 17830 17832 17766 17850 17851
* 12636 17701
+ 17817 17853
* 12643 12650
+ 17820 17855
= 17856 1
+ 15081 17853
+ 15086 17855
= 17859 17804
= 17855 1
+ 15081 15081
+ 15086 15086
= 17863 1
spec 17805 15081 17814
subst 17864 15105 13963 15123 17865
+ 17817 17817
+ 17820 17820
= 17868 1
+ 15081 17817
+ 15086 17820
= 17871 17804
= 17820 1
+ 15136 15201
+ 15139 15204
= 17875 1
+ 13960 15201
+ 14108 15204
= 17878 14110
refl 17877
law 17880
subst 17879 15201 13959 15286 17881
= 17875 15290
refl 17874
law 17884
subst 17883 15136 13960 15355 17885
subst 17876 17877 15168 17882 17886
spec 15362 14212 15363
subst 17873 17874 15168 17887 17888
subst 17873 15168 15081 15176 17889
refl 17870
law 17891
subst 17872 17817 15081 17890 17892
+ 1 17820
= 17868 17894
refl 17867
law 17896
subst 17895 17817 15081 17890 17897
subst 17869 17870 17862 17893 17898
spec 12899 17701 12905
subst 17861 17867 17862 17899 17900
subst 17861 17862 13963 17866 17901
refl 17858
law 17903
subst 17860 17853 13963 17902 17904
+ 1 17855
= 17856 17906
refl 17854
law 17908
subst 17907 17817 15081 17890 17909
subst 17857 17858 17828 17905 17910
spec 12920 17701 12921
subst 17827 17854 17828 17911 17912
subst 17827 17828 17766 17852 17913
refl 17824
law 17915
subst 17826 17818 17766 17914 17916
+ 1 17821
= 17822 17918
refl 17819
law 17920
subst 17919 17817 15081 17890 17921
subst 17823 17824 17767 17917 17922
spec 12936 17701 12937
subst 17763 17819 17767 17923 17924
subst 17763 17767 17165 17816 17925
refl 17760
law 17927
subst 17762 17755 17165 17926 17928
+ 1 17757
= 17758 17930
= 17745 1
+ 69 15403
+ 363 15406
= 17934 1
+ 13955 15403
+ 13996 15406
= 17937 14008
refl 17936
law 17939
subst 17938 15403 13957 15442 17940
= 17934 15446
refl 17933
law 17943
subst 17942 69 13955 14435 17944
subst 17935 17936 17705 17941 17945
spec 15491 14212 15492
subst 17932 17933 17705 17946 17947
refl 17756
law 17949
subst 17931 17742 17705 17948 17950
subst 17759 17760 17753 17929 17951
spec 12962 17701 12963
subst 17752 17756 17753 17952 17953
subst 17752 17753 17706 17754 17954
refl 17749
law 17956
subst 17751 17743 17706 17955 17957
+ 1 17746
= 17747 17959
refl 17744
law 17961
subst 17960 17742 17705 17948 17962
subst 17748 17749 17707 17958 17963
spec 12978 17701 12979
subst 17704 17744 17707 17964 17965
subst 17704 17707 17169 17741 17966
* 12640 1223
* 12647 11786
= 17969 12976
* 9835 5
= 13455 1
+ 734 4359
= 13458 1
+ 5 4359
= 13461 25
refl 17975
law 17977
subst 17976 4359 14212 14223 17978
= 13458 15554
refl 17973
law 17981
subst 17980 734 5 3719 17982
subst 17974 17975 17701 17979 17983
* 11422 1
+ 55 10120
= 17985 17986
spec 3731 705 3732
spec 17987 5 17988
subst 17972 17973 17701 17984 17989
= 11786 2658
subst 17991 1222 9835 17684 17153
subst 17109 17971 17701 17990 17992
refl 17968
law 17994
subst 17970 1223 17701 17993 17995
* 1 11786
= 17158 17997
* 12331 1223
refl 17999
law 18000
subst 17998 12331 12640 13266 18001
subst 17159 17968 17702 17996 18002
subst 17159 17702 17169 17967 18003
subst 17159 17169 11741 17700 18004
subst 16950 1223 527 17157 18005
subst 15652 12331 534 16949 18006
refl 4322
law 18008
subst 15651 4322 11741 18007 18009
refl 11777
law 18011
subst 15650 11741 4322 18010 18012
subst 11783 11735 3454 15647 18013
= 1 11780
= 11780 1
* 11766 69
* 11767 69
+ 18017 18018
= 1 11773
* 11772 1
* 11770 1
* 11771 1
+ 18022 18023
= 18021 18024
* 13839 1321
* 3146 18026
+ 18027 5
* 18028 1
* 18027 1
+ 18030 59
= 18029 18031
all 18032
spec 80 11766 3582
spec 18033 11767 18034
spec 18025 69 18035
refl 11769
law 18037
subst 18020 11769 18019 18036 18038
+ 1 11779
* 11770 363
* 11771 363
+ 18041 18042
= 18040 18043
= 1 11778
= 1 18041
* 11750 1
* 2755 18047
= 18022 18048
* 3146 5
* 18050 1
* 3146 59
= 18051 18052
all 18053
spec 86 6034 3582
spec 18054 11740 18055
spec 18049 69 18056
refl 18017
law 18058
subst 18046 18017 11775 18057 18059
refl 11775
law 18061
subst 18045 11775 18017 18060 18062
+ 18041 1
= 18064 18043
= 1 11779
= 1 18042
* 11744 1
* 5916 18068
= 18023 18069
* 17008 1
* 5759 59
= 18071 18072
all 18073
spec 86 1048 3582
spec 18074 11734 18075
spec 18070 69 18076
refl 18018
law 18078
subst 18067 18018 11776 18077 18079
refl 11776
law 18081
subst 18066 11776 18018 18080 18082
refl 18019
law 18084
subst 18065 18018 11776 18083 18085
subst 18044 18017 11775 18063 18086
subst 18016 18019 11769 18039 18087
subst 18015 11777 11769 18088 18012
subst 11774 11777 10761 18014 18089
= 14439 11773
= 1 11763
* 732 193
s 193
* 18093 18094
+ 11760 18095
* 193 11750
+ 18096 18097
* 193 11744
+ 11770 18099
= 18098 18100
= 1 1076
subst 17137 12202 1047 12290 12296
refl 1047
law 18104
subst 18102 1047 12202 18103 18105
* 1321 2691
* 2130 18107
s 6750
* 732 18109
s 18109
* 18110 18111
+ 18108 18112
* 11749 193
* 18109 18114
+ 18113 18115
* 2755 18114
* 18109 18107
+ 18117 18118
= 18116 18119
spec 2706 794 3582
spec 18120 705 18121
subst 18101 12202 1047 18106 18122
refl 11758
law 18124
subst 18092 11758 11768 18123 18125
subst 18091 11768 11758 18126 18038
subst 11765 11769 10761 18090 18127
* 11755 69
+ 18129 10738
* 11757 69
+ 18130 18131
* 11760 363
+ 18133 10743
* 11762 363
+ 18134 18135
= 18136 1
* 11756 69
+ 18138 18131
= 1 11764
* 11763 1
* 11761 1
* 11762 1
+ 18142 18143
= 18141 18144
* 1721 11749
* 2206 18146
+ 18147 10713
+ 18148 5
* 18149 1
* 18148 1
+ 18151 59
= 18150 18152
all 18153
spec 80 11756 3582
spec 18154 11757 18155
spec 18145 69 18156
refl 11759
law 18158
subst 18140 11759 18139 18157 18159
+ 1 18135
* 11761 363
+ 18162 18135
= 18161 18163
= 1 18134
= 1 18162
* 11760 1
+ 18167 8119
= 18142 18168
+ 18147 5
* 18170 1
* 18147 1
+ 18172 59
= 18171 18173
all 18174
spec 80 11755 3582
spec 18175 8053 18176
spec 18169 69 18177
refl 18138
law 18179
subst 18166 18138 18130 18178 18180
refl 18130
law 18182
subst 18165 18130 18138 18181 18183
refl 18139
law 18185
subst 18164 18138 18130 18184 18186
subst 18137 18139 11759 18160 18187
+ 1 10743
+ 18189 11752
= 18190 18136
= 1 11746
= 1 18133
* 2130 18068
= 18167 18194
* 2206 5
* 18196 1
* 2206 59
= 18197 18198
all 18199
spec 86 2214 3582
spec 18200 11734 18201
spec 18195 69 18202
refl 18129
law 18204
subst 18193 18129 11736 18203 18205
refl 11736
law 18207
subst 18192 11736 18129 18206 18208
+ 18134 1
= 18210 18136
= 1 11752
= 1 18135
* 5916 18047
= 18143 18214
spec 18074 11740 18075
spec 18215 69 18216
refl 18131
law 18218
subst 18213 18131 11742 18217 18219
refl 11742
law 18221
subst 18212 11742 18131 18220 18222
refl 18132
law 18224
subst 18211 18131 11742 18223 18225
subst 18191 18129 11736 18209 18226
subst 11754 18132 11759 18188 18227
subst 11754 11759 10761 18128 18228
* 2130 1
+ 18230 10743
+ 18231 10703
= 18232 11753
+ 11747 11781
= 18234 11753
refl 11743
law 18236
subst 18235 11741 4322 18010 18237
subst 18233 11735 3454 15647 18238
subst 11731 11743 10761 18229 18239
refl 10755
law 18241
subst 11730 10755 10761 18240 18242
subst 11729 10761 10755 18243 11724
subst 10760 10762 10699 11728 18244
* 17 1047
* 5 18246
* 1047 1047
* 17 18248
* 5 18249
* 112 13879
* 534 1047
* 527 18252
+ 18253 10772
+ 10768 18254
+ 18251 18255
+ 18251 18256
+ 18250 18257
+ 18250 18258
+ 18247 18259
+ 18247 18260
+ 18247 18261
+ 18247 18262
+ 18247 18263
+ 18247 18264
+ 13955 18265
+ 13955 18266
+ 13955 18267
+ 13955 18268
= 1 10759
+ 10768 18253
+ 18251 18271
+ 18251 18272
+ 18250 18273
+ 18250 18274
+ 18247 18275
+ 18247 18276
+ 18247 18277
+ 18247 18278
+ 18247 18279
+ 18247 18280
+ 13955 18281
+ 13955 18282
+ 13955 18283
+ 13955 18284
+ 18285 10772
* 112 1076
* 17 18287
* 1076 1076
* 112 18289
* 17 18290
* 127 13916
* 705 1076
* 534 18293
+ 10784 18294
+ 18292 18295
+ 18292 18296
+ 18291 18297
+ 18291 18298
+ 18288 18299
+ 18288 18300
+ 18288 18301
+ 18288 18302
+ 18288 18303
+ 18288 18304
+ 13996 18305
+ 13996 18306
+ 13996 18307
+ 13996 18308
+ 18309 10788
= 18310 1
+ 18284 10772
+ 13955 18312
+ 18308 10788
+ 13996 18314
= 18315 14008
= 18314 1
+ 18283 10772
+ 13955 18318
+ 18307 10788
+ 13996 18320
= 18321 14008
= 18320 1
+ 18282 10772
+ 13955 18324
+ 18306 10788
+ 13996 18326
= 18327 14008
= 18326 1
+ 18281 10772
+ 13955 18330
+ 18305 10788
+ 13996 18332
= 18333 14008
= 18332 1
+ 18280 10772
+ 18247 18336
+ 18304 10788
+ 18288 18338
+ 18288 1
= 18339 18340
= 18338 1
+ 18279 10772
+ 18247 18343
+ 18303 10788
+ 18288 18345
= 18346 18340
= 18345 1
+ 18278 10772
+ 18247 18349
+ 18302 10788
+ 18288 18351
= 18352 18340
= 18351 1
+ 18277 10772
+ 18247 18355
+ 18301 10788
+ 18288 18357
= 18358 18340
= 18357 1
+ 18276 10772
+ 18247 18361
+ 18300 10788
+ 18288 18363
= 18364 18340
= 18363 1
+ 18275 10772
+ 18247 18367
+ 18299 10788
+ 18288 18369
= 18370 18340
= 18369 1
+ 18274 10772
+ 18250 18373
+ 18298 10788
+ 18291 18375
+ 18291 1
= 18376 18377
= 18375 1
+ 18273 10772
+ 18250 18380
+ 18297 10788
+ 18291 18382
= 18383 18377
= 18382 1
+ 18272 10772
+ 18251 18386
+ 18296 10788
+ 18292 18388
+ 18292 1
= 18389 18390
= 18388 1
+ 18271 10772
+ 18251 18393
+ 18295 10788
+ 18292 18395
= 18396 18390
+ 18295 1
+ 18294 1
+ 10784 18399
= 18398 18400
spec 11041 18253 11042
spec 18401 10772 18402
refl 18394
law 18404
subst 18397 18393 18255 18403 18405
+ 18296 1
+ 18292 18398
= 18407 18408
* 527 1179
* 379 18410
+ 18411 5
+ 18412 1
+ 18411 8
= 18413 18414
all 18415
spec 23 18251 3582
spec 18416 18271 18417
spec 18409 10772 18418
subst 18392 18394 18256 18406 18419
refl 18387
law 18421
subst 18391 18386 18256 18420 18422
+ 18297 1
+ 18292 18407
= 18424 18425
spec 18416 18272 18417
spec 18426 10772 18427
subst 18385 18387 18257 18423 18428
refl 18381
law 18430
subst 18384 18380 18257 18429 18431
+ 18298 1
+ 18291 18424
= 18433 18434
* 1038 1038
* 127 18436
* 112 18437
+ 18438 5
+ 18439 1
+ 18438 8
= 18440 18441
all 18442
spec 23 18250 3582
spec 18443 18273 18444
spec 18435 10772 18445
subst 18379 18381 18258 18432 18446
refl 18374
law 18448
subst 18378 18373 18258 18447 18449
+ 18299 1
+ 18291 18433
= 18451 18452
spec 18443 18274 18444
spec 18453 10772 18454
subst 18372 18374 18259 18450 18455
refl 18368
law 18457
subst 18371 18367 18259 18456 18458
+ 18300 1
+ 18288 18451
= 18460 18461
* 127 1038
* 112 18463
+ 18464 5
+ 18465 1
+ 18464 8
= 18466 18467
all 18468
spec 23 18247 3582
spec 18469 18275 18470
spec 18462 10772 18471
subst 18366 18368 18260 18459 18472
refl 18362
law 18474
subst 18365 18361 18260 18473 18475
+ 18301 1
+ 18288 18460
= 18477 18478
spec 18469 18276 18470
spec 18479 10772 18480
subst 18360 18362 18261 18476 18481
refl 18356
law 18483
subst 18359 18355 18261 18482 18484
+ 18302 1
+ 18288 18477
= 18486 18487
spec 18469 18277 18470
spec 18488 10772 18489
subst 18354 18356 18262 18485 18490
refl 18350
law 18492
subst 18353 18349 18262 18491 18493
+ 18303 1
+ 18288 18486
= 18495 18496
spec 18469 18278 18470
spec 18497 10772 18498
subst 18348 18350 18263 18494 18499
refl 18344
law 18501
subst 18347 18343 18263 18500 18502
+ 18304 1
+ 18288 18495
= 18504 18505
spec 18469 18279 18470
spec 18506 10772 18507
subst 18342 18344 18264 18503 18508
refl 18337
law 18510
subst 18341 18336 18264 18509 18511
+ 18305 1
+ 18288 18504
= 18513 18514
spec 18469 18280 18470
spec 18515 10772 18516
subst 18335 18337 18265 18512 18517
refl 18331
law 18519
subst 18334 18330 18265 18518 18520
+ 18306 1
+ 13996 18513
= 18522 18523
spec 15056 18281 15057
spec 18524 10772 18525
subst 18329 18331 18266 18521 18526
refl 18325
law 18528
subst 18328 18324 18266 18527 18529
+ 18307 1
+ 13996 18522
= 18531 18532
spec 15056 18282 15057
spec 18533 10772 18534
subst 18323 18325 18267 18530 18535
refl 18319
law 18537
subst 18322 18318 18267 18536 18538
+ 18308 1
+ 13996 18531
= 18540 18541
spec 15056 18283 15057
spec 18542 10772 18543
subst 18317 18319 18268 18539 18544
refl 18313
law 18546
subst 18316 18312 18268 18545 18547
+ 18309 1
+ 13996 18540
= 18549 18550
spec 15056 18284 15057
spec 18551 10772 18552
subst 18311 18313 18269 18548 18553
+ 18285 10694
+ 18309 10707
= 18556 18549
refl 18555
law 18558
subst 18557 10694 10772 11268 18559
= 10759 11272
+ 18251 18251
+ 18250 18562
+ 18250 18563
+ 18247 18564
+ 18247 18565
+ 18247 18566
+ 18247 18567
+ 18247 18568
+ 18247 18569
+ 13955 18570
+ 13955 18571
+ 13955 18572
+ 13955 18573
+ 18574 18271
+ 18292 18292
+ 18291 18576
+ 18291 18577
+ 18288 18578
+ 18288 18579
+ 18288 18580
+ 18288 18581
+ 18288 18582
+ 18288 18583
+ 13996 18584
+ 13996 18585
+ 13996 18586
+ 13996 18587
+ 18588 18295
= 18589 1
+ 18573 18271
+ 13955 18591
+ 18587 18295
+ 13996 18593
= 18594 14008
= 18593 1
+ 18572 18271
+ 13955 18597
+ 18586 18295
+ 13996 18599
= 18600 14008
= 18599 1
+ 18571 18271
+ 13955 18603
+ 18585 18295
+ 13996 18605
= 18606 14008
= 18605 1
+ 18570 18271
+ 13955 18609
+ 18584 18295
+ 13996 18611
= 18612 14008
= 18611 1
+ 18569 18271
+ 18247 18615
+ 18583 18295
+ 18288 18617
= 18618 18340
= 18617 1
+ 18568 18271
+ 18247 18621
+ 18582 18295
+ 18288 18623
= 18624 18340
= 18623 1
+ 18567 18271
+ 18247 18627
+ 18581 18295
+ 18288 18629
= 18630 18340
= 18629 1
+ 18566 18271
+ 18247 18633
+ 18580 18295
+ 18288 18635
= 18636 18340
= 18635 1
+ 18565 18271
+ 18247 18639
+ 18579 18295
+ 18288 18641
= 18642 18340
= 18641 1
+ 18564 18271
+ 18247 18645
+ 18578 18295
+ 18288 18647
= 18648 18340
= 18647 1
+ 18563 18271
+ 18250 18651
+ 18577 18295
+ 18291 18653
= 18654 18377
= 18653 1
+ 18562 18271
+ 18250 18657
+ 18576 18295
+ 18291 18659
= 18660 18377
+ 18576 1
+ 18292 18390
= 18662 18663
spec 18416 18251 18417
spec 18664 18271 18665
refl 18658
law 18667
subst 18661 18657 18273 18666 18668
+ 18577 1
+ 18291 18662
= 18670 18671
spec 18443 18562 18444
spec 18672 18271 18673
subst 18656 18658 18274 18669 18674
refl 18652
law 18676
subst 18655 18651 18274 18675 18677
+ 18578 1
+ 18291 18670
= 18679 18680
spec 18443 18563 18444
spec 18681 18271 18682
subst 18650 18652 18275 18678 18683
refl 18646
law 18685
subst 18649 18645 18275 18684 18686
+ 18579 1
+ 18288 18679
= 18688 18689
spec 18469 18564 18470
spec 18690 18271 18691
subst 18644 18646 18276 18687 18692
refl 18640
law 18694
subst 18643 18639 18276 18693 18695
+ 18580 1
+ 18288 18688
= 18697 18698
spec 18469 18565 18470
spec 18699 18271 18700
subst 18638 18640 18277 18696 18701
refl 18634
law 18703
subst 18637 18633 18277 18702 18704
+ 18581 1
+ 18288 18697
= 18706 18707
spec 18469 18566 18470
spec 18708 18271 18709
subst 18632 18634 18278 18705 18710
refl 18628
law 18712
subst 18631 18627 18278 18711 18713
+ 18582 1
+ 18288 18706
= 18715 18716
spec 18469 18567 18470
spec 18717 18271 18718
subst 18626 18628 18279 18714 18719
refl 18622
law 18721
subst 18625 18621 18279 18720 18722
+ 18583 1
+ 18288 18715
= 18724 18725
spec 18469 18568 18470
spec 18726 18271 18727
subst 18620 18622 18280 18723 18728
refl 18616
law 18730
subst 18619 18615 18280 18729 18731
+ 18584 1
+ 18288 18724
= 18733 18734
spec 18469 18569 18470
spec 18735 18271 18736
subst 18614 18616 18281 18732 18737
refl 18610
law 18739
subst 18613 18609 18281 18738 18740
+ 18585 1
+ 13996 18733
= 18742 18743
spec 15056 18570 15057
spec 18744 18271 18745
subst 18608 18610 18282 18741 18746
refl 18604
law 18748
subst 18607 18603 18282 18747 18749
+ 18586 1
+ 13996 18742
= 18751 18752
spec 15056 18571 15057
spec 18753 18271 18754
subst 18602 18604 18283 18750 18755
refl 18598
law 18757
subst 18601 18597 18283 18756 18758
+ 18587 1
+ 13996 18751
= 18760 18761
spec 15056 18572 15057
spec 18762 18271 18763
subst 18596 18598 18284 18759 18764
refl 18592
law 18766
subst 18595 18591 18284 18765 18767
+ 18588 1
+ 13996 18760
= 18769 18770
spec 15056 18573 15057
spec 18771 18271 18772
subst 18590 18592 18285 18768 18773
+ 18574 10691
+ 18588 10703
= 18776 18769
= 10703 1
* 11061 10768
* 11063 10784
= 18780 1
* 1047 10768
+ 11284 18782
* 1076 10784
+ 11287 18784
= 18785 1
+ 10768 18782
+ 10784 18784
= 18788 10813
= 18784 1
* 1047 534
* 527 18791
* 1076 705
* 534 18793
= 18794 7249
spec 11084 534 11085
refl 18792
law 18797
subst 18795 18791 18252 18796 18798
* 527 1047
* 18800 534
* 534 1076
* 18802 1
* 534 11082
= 18803 18804
spec 8634 1047 8635
spec 18805 534 18806
* 1047 527
* 18808 534
* 1076 534
* 18810 705
= 18811 9843
spec 11084 527 11085
refl 18809
law 18814
subst 18812 18808 18800 18813 18815
= 1 18811
* 18810 1
* 1076 7249
= 18818 18819
spec 11120 527 11121
spec 18820 534 18821
subst 18817 18809 18782 18822 18815
subst 18790 18809 18801 18816 18823
subst 18790 18801 18792 18807 18824
subst 18790 18792 18253 18799 18825
refl 18787
law 18827
subst 18789 18782 18253 18826 18828
+ 1 18784
= 18785 18830
refl 18783
law 18832
subst 18831 11284 10768 11386 18833
subst 18786 18787 18271 18829 18834
spec 11140 10768 11141
subst 18781 18783 18271 18835 18836
* 11061 4322
* 11063 10702
= 18839 11138
refl 18838
law 18841
subst 18840 4322 10768 11415 18842
= 10703 11419
refl 10691
law 18845
subst 18844 1048 11061 11178 18846
subst 18778 18838 18779 18843 18847
subst 18778 18779 18271 18837 18848
refl 18775
law 18850
subst 18777 10691 18271 18849 18851
+ 1 10703
= 10758 18853
= 10757 1
+ 18250 18250
+ 18247 18856
+ 18247 18857
+ 18247 18858
+ 18247 18859
+ 18247 18860
+ 18247 18861
+ 13955 18862
+ 13955 18863
+ 13955 18864
+ 13955 18865
+ 18562 18866
+ 18291 18291
+ 18288 18868
+ 18288 18869
+ 18288 18870
+ 18288 18871
+ 18288 18872
+ 18288 18873
+ 13996 18874
+ 13996 18875
+ 13996 18876
+ 13996 18877
+ 18576 18878
= 18879 1
+ 18250 18251
+ 18250 18881
+ 18247 18882
+ 18247 18883
+ 18247 18884
+ 18247 18885
+ 18247 18886
+ 18247 18887
+ 13955 18888
+ 13955 18889
+ 13955 18890
+ 13955 18891
+ 18251 18892
+ 18291 18292
+ 18291 18894
+ 18288 18895
+ 18288 18896
+ 18288 18897
+ 18288 18898
+ 18288 18899
+ 18288 18900
+ 13996 18901
+ 13996 18902
+ 13996 18903
+ 13996 18904
+ 18292 18905
= 18906 1
+ 18251 18891
+ 13955 18908
+ 18292 18904
+ 13996 18910
= 18911 14008
= 18910 1
+ 18251 18890
+ 13955 18914
+ 18292 18903
+ 13996 18916
= 18917 14008
= 18916 1
+ 18251 18889
+ 13955 18920
+ 18292 18902
+ 13996 18922
= 18923 14008
= 18922 1
+ 18251 18888
+ 13955 18926
+ 18292 18901
+ 13996 18928
= 18929 14008
= 18928 1
+ 18251 18887
+ 18247 18932
+ 18292 18900
+ 18288 18934
= 18935 18340
= 18934 1
+ 18251 18886
+ 18247 18938
+ 18292 18899
+ 18288 18940
= 18941 18340
= 18940 1
+ 18251 18885
+ 18247 18944
+ 18292 18898
+ 18288 18946
= 18947 18340
= 18946 1
+ 18251 18884
+ 18247 18950
+ 18292 18897
+ 18288 18952
= 18953 18340
= 18952 1
+ 18251 18883
+ 18247 18956
+ 18292 18896
+ 18288 18958
= 18959 18340
= 18958 1
+ 18251 18882
+ 18247 18962
+ 18292 18895
+ 18288 18964
= 18965 18340
= 18964 1
+ 18251 18881
+ 18250 18968
+ 18292 18894
+ 18291 18970
= 18971 18377
+ 18292 18377
+ 18291 18390
= 18973 18974
+ 18411 1
+ 5 18976
= 18414 18977
all 18978
spec 34 18251 3582
spec 18979 18250 18980
spec 18975 18251 18981
refl 18969
law 18983
subst 18972 18968 18563 18982 18984
spec 18975 18881 18981
subst 18967 18969 18564 18985 18986
refl 18963
law 18988
subst 18966 18962 18564 18987 18989
+ 18292 18340
+ 18288 18390
= 18991 18992
spec 18979 18247 18980
spec 18993 18882 18994
subst 18961 18963 18565 18990 18995
refl 18957
law 18997
subst 18960 18956 18565 18996 18998
spec 18993 18883 18994
subst 18955 18957 18566 18999 19000
refl 18951
law 19002
subst 18954 18950 18566 19001 19003
spec 18993 18884 18994
subst 18949 18951 18567 19004 19005
refl 18945
law 19007
subst 18948 18944 18567 19006 19008
spec 18993 18885 18994
subst 18943 18945 18568 19009 19010
refl 18939
law 19012
subst 18942 18938 18568 19011 19013
spec 18993 18886 18994
subst 18937 18939 18569 19014 19015
refl 18933
law 19017
subst 18936 18932 18569 19016 19018
spec 18993 18887 18994
subst 18931 18933 18570 19019 19020
refl 18927
law 19022
subst 18930 18926 18570 19021 19023
+ 18292 14008
+ 13996 18390
= 19025 19026
spec 18979 13955 18980
spec 19027 18888 19028
subst 18925 18927 18571 19024 19029
refl 18921
law 19031
subst 18924 18920 18571 19030 19032
spec 19027 18889 19028
subst 18919 18921 18572 19033 19034
refl 18915
law 19036
subst 18918 18914 18572 19035 19037
spec 19027 18890 19028
subst 18913 18915 18573 19038 19039
refl 18909
law 19041
subst 18912 18908 18573 19040 19042
spec 19027 18891 19028
subst 18907 18909 18574 19043 19044
+ 18251 18866
+ 18251 19046
+ 18292 18878
+ 18292 19048
= 19049 18390
= 19048 1
+ 18251 18865
+ 13955 19052
+ 18292 18877
+ 13996 19054
= 19055 14008
= 19054 1
+ 18251 18864
+ 13955 19058
+ 18292 18876
+ 13996 19060
= 19061 14008
= 19060 1
+ 18251 18863
+ 13955 19064
+ 18292 18875
+ 13996 19066
= 19067 14008
= 19066 1
+ 18251 18862
+ 13955 19070
+ 18292 18874
+ 13996 19072
= 19073 14008
= 19072 1
+ 18251 18861
+ 18247 19076
+ 18292 18873
+ 18288 19078
= 19079 18340
= 19078 1
+ 18251 18860
+ 18247 19082
+ 18292 18872
+ 18288 19084
= 19085 18340
= 19084 1
+ 18251 18859
+ 18247 19088
+ 18292 18871
+ 18288 19090
= 19091 18340
= 19090 1
+ 18251 18858
+ 18247 19094
+ 18292 18870
+ 18288 19096
= 19097 18340
= 19096 1
+ 18251 18857
+ 18247 19100
+ 18292 18869
+ 18288 19102
= 19103 18340
= 19102 1
+ 18251 18856
+ 18247 19106
+ 18292 18868
+ 18288 19108
= 19109 18340
= 19108 1
+ 18251 18250
+ 18250 19112
+ 18292 18291
+ 18291 19114
= 19115 18377
+ 1 18292
= 18390 19117
spec 15 18251 3582
spec 19118 18250 19119
refl 19113
law 19121
subst 19116 19112 18881 19120 19122
spec 18975 18250 18981
subst 19111 19113 18882 19123 19124
refl 19107
law 19126
subst 19110 19106 18882 19125 19127
spec 18993 18856 18994
subst 19105 19107 18883 19128 19129
refl 19101
law 19131
subst 19104 19100 18883 19130 19132
spec 18993 18857 18994
subst 19099 19101 18884 19133 19134
refl 19095
law 19136
subst 19098 19094 18884 19135 19137
spec 18993 18858 18994
subst 19093 19095 18885 19138 19139
refl 19089
law 19141
subst 19092 19088 18885 19140 19142
spec 18993 18859 18994
subst 19087 19089 18886 19143 19144
refl 19083
law 19146
subst 19086 19082 18886 19145 19147
spec 18993 18860 18994
subst 19081 19083 18887 19148 19149
refl 19077
law 19151
subst 19080 19076 18887 19150 19152
spec 18993 18861 18994
subst 19075 19077 18888 19153 19154
refl 19071
law 19156
subst 19074 19070 18888 19155 19157
spec 19027 18862 19028
subst 19069 19071 18889 19158 19159
refl 19065
law 19161
subst 19068 19064 18889 19160 19162
spec 19027 18863 19028
subst 19063 19065 18890 19163 19164
refl 19059
law 19166
subst 19062 19058 18890 19165 19167
spec 19027 18864 19028
subst 19057 19059 18891 19168 19169
refl 19053
law 19171
subst 19056 19052 18891 19170 19172
spec 19027 18865 19028
subst 19051 19053 18892 19173 19174
refl 19047
law 19176
subst 19050 19046 18892 19175 19177
spec 18664 18866 18665
subst 18880 19047 18893 19178 19179
subst 18880 18893 18574 19045 19180
+ 18562 10738
+ 18576 10743
= 19183 18662
= 10743 1
+ 18248 18248
+ 1047 19186
+ 1047 19187
+ 1047 19188
+ 1047 19189
+ 1047 19190
+ 1047 19191
+ 51 19192
+ 51 19193
+ 51 19194
+ 51 19195
* 19196 13955
+ 18289 18289
+ 1076 19198
+ 1076 19199
+ 1076 19200
+ 1076 19201
+ 1076 19202
+ 1076 19203
+ 51 19204
+ 51 19205
+ 51 19206
+ 51 19207
* 19208 13996
= 19209 1
* 19195 13955
+ 13999 19211
* 19207 13996
+ 14002 19213
= 19214 1
+ 13955 19211
+ 13996 19213
= 19217 14008
= 19213 1
* 19194 13955
+ 13999 19220
* 19206 13996
+ 14002 19222
= 19223 1
+ 13955 19220
+ 13996 19222
= 19226 14008
= 19222 1
* 19193 13955
+ 13999 19229
* 19205 13996
+ 14002 19231
= 19232 1
+ 13955 19229
+ 13996 19231
= 19235 14008
= 19231 1
* 19192 13955
+ 13999 19238
* 19204 13996
+ 14002 19240
= 19241 1
+ 13955 19238
+ 13996 19240
= 19244 14008
= 19240 1
* 1047 13955
* 19191 13955
+ 19247 19248
* 1076 13996
* 19203 13996
+ 19250 19251
= 19252 1
+ 18247 19248
+ 18288 19251
= 19255 18340
= 19251 1
* 19190 13955
+ 19247 19258
* 19202 13996
+ 19250 19260
= 19261 1
+ 18247 19258
+ 18288 19260
= 19264 18340
= 19260 1
* 19189 13955
+ 19247 19267
* 19201 13996
+ 19250 19269
= 19270 1
+ 18247 19267
+ 18288 19269
= 19273 18340
= 19269 1
* 19188 13955
+ 19247 19276
* 19200 13996
+ 19250 19278
= 19279 1
+ 18247 19276
+ 18288 19278
= 19282 18340
= 19278 1
* 19187 13955
+ 19247 19285
* 19199 13996
+ 19250 19287
= 19288 1
+ 18247 19285
+ 18288 19287
= 19291 18340
= 19287 1
* 19186 13955
+ 19247 19294
* 19198 13996
+ 19250 19296
= 19297 1
+ 18247 19294
+ 18288 19296
= 19300 18340
= 19296 1
* 18248 13955
+ 19303 19303
* 18289 13996
+ 19305 19305
= 19306 1
+ 18250 19303
+ 18291 19305
= 19309 18377
= 19305 1
* 1047 18247
* 1076 18288
= 19313 1
* 1047 18246
* 5 19315
* 1076 18287
* 17 19317
= 19318 70
= 19317 1
* 18246 1047
* 18287 1
* 112 11082
= 19322 19323
spec 8616 1047 8617
spec 19324 1047 19325
* 1047 17
* 19327 1047
* 1076 112
* 19329 1076
= 19330 11083
spec 11084 17 11085
refl 19328
law 19333
subst 19331 19327 18246 19332 19334
= 1 19330
* 19329 1
* 1076 253
= 19337 19338
spec 11120 17 11121
spec 19339 1047 19340
subst 19336 19328 19315 19341 19334
subst 19320 19328 19321 19335 19342
subst 19320 19321 18249 19326 19343
refl 19316
law 19345
subst 19319 19315 18249 19344 19346
* 5 1047
* 19348 18246
* 17 1076
* 19350 1
* 17 11082
= 19351 19352
spec 14128 1047 14129
spec 19353 18246 19354
* 1047 5
* 19356 18246
* 1076 17
* 19358 18287
* 1 18287
= 19359 19360
spec 11084 5 11085
refl 19357
law 19363
subst 19361 19356 19348 19362 19364
= 1 19359
* 19358 1
* 1076 70
= 19367 19368
spec 11120 5 11121
spec 19369 18246 19370
subst 19366 19357 19312 19371 19364
subst 19314 19357 19349 19365 19372
subst 19314 19349 19316 19355 19373
subst 19314 19316 18250 19347 19374
* 1047 19247
* 1076 19250
= 19377 11082
= 19250 1
* 5 19327
* 17 19329
= 19381 70
refl 19380
law 19383
subst 19382 19327 18246 19332 19384
* 19348 17
spec 19353 17 19354
* 19356 17
* 19358 112
= 19389 2648
refl 19388
law 19391
subst 19390 19356 19348 19362 19392
= 1 19389
spec 19369 17 19370
subst 19394 19388 19247 19395 19392
subst 19379 19388 19386 19393 19396
subst 19379 19386 19380 19387 19397
subst 19379 19380 18247 19385 19398
refl 19376
law 19400
subst 19378 19247 18247 19399 19401
* 18289 1
* 1076 11082
= 19403 19404
spec 11120 1047 11121
spec 19405 13955 19406
subst 19311 19376 19312 19402 19407
subst 19311 19312 18250 19375 19408
refl 19308
law 19410
subst 19310 19303 18250 19409 19411
+ 1 19305
= 19306 19413
refl 19304
law 19415
subst 19414 19303 18250 19409 19416
subst 19307 19308 18856 19412 19417
* 19198 1
+ 19403 19403
= 19419 19420
+ 18436 5
* 19422 1
* 18436 1
+ 19424 59
= 19423 19425
all 19426
spec 80 18248 3582
spec 19427 18248 19428
spec 19421 13955 19429
subst 19302 19304 18856 19418 19430
refl 19299
law 19432
subst 19301 19294 18856 19431 19433
+ 1 19296
= 19297 19435
refl 19295
law 19437
subst 19436 19247 18247 19399 19438
subst 19298 19299 18857 19434 19439
* 19199 1
+ 11082 19419
= 19441 19442
+ 1038 5
* 19444 1
* 1038 1
+ 19446 59
= 19445 19447
all 19448
spec 80 1047 3582
spec 19449 19186 19450
spec 19443 13955 19451
subst 19293 19295 18857 19440 19452
refl 19290
law 19454
subst 19292 19285 18857 19453 19455
+ 1 19287
= 19288 19457
refl 19286
law 19459
subst 19458 19247 18247 19399 19460
subst 19289 19290 18858 19456 19461
* 19200 1
+ 11082 19441
= 19463 19464
spec 19449 19187 19450
spec 19465 13955 19466
subst 19284 19286 18858 19462 19467
refl 19281
law 19469
subst 19283 19276 18858 19468 19470
+ 1 19278
= 19279 19472
refl 19277
law 19474
subst 19473 19247 18247 19399 19475
subst 19280 19281 18859 19471 19476
* 19201 1
+ 11082 19463
= 19478 19479
spec 19449 19188 19450
spec 19480 13955 19481
subst 19275 19277 18859 19477 19482
refl 19272
law 19484
subst 19274 19267 18859 19483 19485
+ 1 19269
= 19270 19487
refl 19268
law 19489
subst 19488 19247 18247 19399 19490
subst 19271 19272 18860 19486 19491
* 19202 1
+ 11082 19478
= 19493 19494
spec 19449 19189 19450
spec 19495 13955 19496
subst 19266 19268 18860 19492 19497
refl 19263
law 19499
subst 19265 19258 18860 19498 19500
+ 1 19260
= 19261 19502
refl 19259
law 19504
subst 19503 19247 18247 19399 19505
subst 19262 19263 18861 19501 19506
* 19203 1
+ 11082 19493
= 19508 19509
spec 19449 19190 19450
spec 19510 13955 19511
subst 19257 19259 18861 19507 19512
refl 19254
law 19514
subst 19256 19248 18861 19513 19515
+ 1 19251
= 19252 19517
refl 19249
law 19519
subst 19518 19247 18247 19399 19520
subst 19253 19254 18862 19516 19521
* 19204 1
+ 11082 19508
= 19523 19524
spec 19449 19191 19450
spec 19525 13955 19526
subst 19246 19249 18862 19522 19527
refl 19243
law 19529
subst 19245 19238 18862 19528 19530
+ 1 19240
= 19241 19532
refl 19239
law 19534
subst 19533 13999 13955 14404 19535
subst 19242 19243 18863 19531 19536
* 19205 1
+ 55 19523
= 19538 19539
spec 3731 19192 3732
spec 19540 13955 19541
subst 19237 19239 18863 19537 19542
refl 19234
law 19544
subst 19236 19229 18863 19543 19545
+ 1 19231
= 19232 19547
refl 19230
law 19549
subst 19548 13999 13955 14404 19550
subst 19233 19234 18864 19546 19551
* 19206 1
+ 55 19538
= 19553 19554
spec 3731 19193 3732
spec 19555 13955 19556
subst 19228 19230 18864 19552 19557
refl 19225
law 19559
subst 19227 19220 18864 19558 19560
+ 1 19222
= 19223 19562
refl 19221
law 19564
subst 19563 13999 13955 14404 19565
subst 19224 19225 18865 19561 19566
* 19207 1
+ 55 19553
= 19568 19569
spec 3731 19194 3732
spec 19570 13955 19571
subst 19219 19221 18865 19567 19572
refl 19216
law 19574
subst 19218 19211 18865 19573 19575
+ 1 19213
= 19214 19577
refl 19212
law 19579
subst 19578 13999 13955 14404 19580
subst 19215 19216 18866 19576 19581
* 19208 1
+ 55 19568
= 19583 19584
spec 3731 19195 3732
spec 19585 13955 19586
subst 19210 19212 18866 19582 19587
* 19196 69
* 19208 363
= 19590 19583
refl 19589
law 19592
subst 19591 69 13955 14435 19593
= 10743 14439
= 8118 1
+ 1047 1047
+ 51 19597
+ 51 19598
+ 51 11061
* 19599 19600
+ 1076 1076
+ 51 19602
+ 51 19603
+ 51 11063
* 19604 19605
= 19606 1
+ 51 19191
+ 51 19608
+ 19600 19609
+ 51 19203
+ 51 19611
+ 19605 19612
= 19613 1
+ 11061 19609
+ 51 19615
+ 11063 19612
+ 51 19617
= 19618 231
= 19617 1
+ 1047 19609
+ 51 19621
+ 1076 19612
+ 51 19623
= 19624 231
= 19623 1
+ 1047 19608
+ 51 19627
+ 1076 19611
+ 51 19629
= 19630 231
+ 1076 231
+ 51 11154
= 19632 19633
+ 1038 8
+ 5 12481
= 19635 19636
all 19637
spec 34 1047 3582
spec 19638 51 19639
spec 19634 19191 19640
refl 19628
law 19642
subst 19631 19627 19193 19641 19643
spec 19634 19608 19640
subst 19626 19628 19194 19644 19645
refl 19622
law 19647
subst 19625 19621 19194 19646 19648
+ 11063 1
= 19650 19633
spec 7103 1047 7104
spec 19651 19609 19652
subst 19620 19622 19195 19649 19653
refl 19616
law 19655
subst 19619 19615 19195 19654 19656
+ 19605 1
+ 51 19650
= 19658 19659
spec 7103 11061 7104
spec 19660 19609 19661
subst 19614 19616 19196 19657 19662
* 51 19600
* 19598 19600
+ 19664 19665
* 51 19605
* 19603 19605
+ 19667 19668
= 19669 1
+ 19600 19665
+ 19605 19668
= 19672 19658
= 19668 1
+ 19600 19190
+ 19605 19202
= 19676 1
+ 11061 19190
+ 51 19678
+ 11063 19202
+ 51 19680
= 19681 231
spec 19651 19190 19652
refl 19679
law 19684
subst 19682 19678 19608 19683 19685
spec 19660 19190 19661
subst 19677 19679 19609 19686 19687
* 19597 19600
+ 19664 19689
* 19602 19605
+ 19667 19691
= 19692 1
+ 19600 19689
+ 19605 19691
= 19695 19658
= 19691 1
+ 1047 18248
+ 1047 19698
+ 19699 19699
+ 1076 18289
+ 1076 19701
+ 19702 19702
= 19703 1
+ 19698 19699
+ 1047 19705
+ 19701 19702
+ 1076 19707
= 19708 11154
= 19707 1
+ 18248 19699
+ 1047 19711
+ 18289 19702
+ 1076 19713
= 19714 11154
= 19713 1
+ 18248 19698
+ 1047 19717
+ 18289 19701
+ 1076 19719
= 19720 11154
+ 18289 11154
+ 18289 1
+ 1076 19723
= 19722 19724
+ 18436 8
+ 18436 1
+ 5 19727
= 19726 19728
all 19729
spec 34 18248 3582
spec 19730 1047 19731
spec 19725 18248 19732
refl 19718
law 19734
subst 19721 19717 19187 19733 19735
spec 19725 19698 19732
subst 19716 19718 19188 19736 19737
refl 19712
law 19739
subst 19715 19711 19188 19738 19740
+ 19701 1
= 19742 19724
+ 19444 1
= 19744 19635
all 19745
spec 23 1047 3582
spec 19746 18248 19747
spec 19743 19699 19748
subst 19710 19712 19189 19741 19749
refl 19706
law 19751
subst 19709 19705 19189 19750 19752
+ 19702 1
+ 1076 19742
= 19754 19755
spec 19746 19698 19747
spec 19756 19699 19757
subst 19704 19706 19190 19753 19758
* 1047 19600
+ 19760 19760
* 1076 19605
+ 19762 19762
= 19763 1
+ 19699 19760
+ 19702 19762
= 19766 19754
= 19762 1
* 1047 51
* 1047 11061
+ 19769 19770
* 1076 51
* 1076 11063
+ 19772 19773
= 19774 1
+ 1047 19770
+ 1076 19773
= 19777 11154
= 19773 1
+ 19769 18248
+ 19772 18289
+ 1 18289
= 19781 19782
spec 53 1047 3582
refl 19780
law 19785
subst 19783 19769 1047 19784 19786
* 1076 231
+ 19772 11082
= 19788 19789
* 1038 8
+ 11116 19446
= 19791 19792
all 19793
spec 74 1047 3582
spec 19794 51 19795
spec 19790 1047 19796
subst 19779 19780 19698 19787 19797
refl 19776
law 19799
subst 19778 19770 19698 19798 19800
+ 1 19773
= 19774 19802
refl 19771
law 19804
subst 19803 19769 1047 19784 19805
subst 19775 19776 19699 19801 19806
spec 19790 11061 19796
subst 19768 19771 19699 19807 19808
refl 19765
law 19810
subst 19767 19760 19699 19809 19811
+ 1 19762
= 19763 19813
refl 19761
law 19815
subst 19814 19760 19699 19809 19816
subst 19764 19765 19700 19812 19817
* 19602 1
+ 11082 11082
= 19819 19820
spec 19449 1047 19450
spec 19821 19600 19822
subst 19697 19761 19700 19818 19823
subst 19697 19700 19190 19759 19824
refl 19694
law 19826
subst 19696 19689 19190 19825 19827
+ 1 19691
= 19692 19829
= 19667 1
* 51 11061
+ 4933 19832
* 51 11063
+ 4933 19834
= 19835 1
+ 51 19832
+ 51 19834
= 19838 231
= 19834 1
* 51 1047
+ 4933 19841
* 51 1076
+ 4933 19843
= 19844 1
+ 51 19841
+ 51 19843
= 19847 231
spec 56 1047 3582
refl 19846
law 19850
subst 19848 19841 1047 19849 19851
+ 1 19843
= 19844 19853
refl 19842
law 19855
subst 19854 4933 51 5010 19856
subst 19845 19846 11061 19852 19857
spec 7135 1047 7141
subst 19840 19842 11061 19858 19859
refl 19837
law 19861
subst 19839 19832 11061 19860 19862
+ 1 19834
= 19835 19864
refl 19833
law 19866
subst 19865 4933 51 5010 19867
subst 19836 19837 19600 19863 19868
spec 7135 11061 7141
subst 19831 19833 19600 19869 19870
refl 19690
law 19872
subst 19830 19664 19600 19871 19873
subst 19693 19694 19675 19828 19874
* 19603 1
+ 55 19819
= 19876 19877
spec 3731 19597 3732
spec 19878 19600 19879
subst 19674 19690 19675 19875 19880
subst 19674 19675 19609 19688 19881
refl 19671
law 19883
subst 19673 19665 19609 19882 19884
+ 1 19668
= 19669 19886
refl 19666
law 19888
subst 19887 19664 19600 19871 19889
subst 19670 19671 19610 19885 19890
* 19604 1
+ 55 19876
= 19892 19893
spec 3731 19598 3732
spec 19894 19600 19895
subst 19607 19666 19610 19891 19896
subst 19607 19610 19196 19663 19897
* 19599 5803
* 19604 5953
= 19900 19892
= 5953 1
+ 11061 51
+ 11063 51
= 19904 1
+ 51 11153
+ 51 11159
= 19907 231
refl 19906
law 19909
subst 19908 11153 11061 11158 19910
spec 19651 51 19652
subst 19905 19906 19600 19911 19912
s 11061
= 1 19904
+ 11061 0
s 19916
+ 11063 0
s 19918
= 19919 193
add0 11061
law 19921
refl 19917
law 19923
subst 19920 19916 11061 19922 19924
addS 11061 0
law 19926
subst 19905 19917 19914 19925 19927
refl 19903
law 19929
subst 19915 19903 19914 19928 19930
= 5953 193
refl 5803
law 19933
subst 19932 1048 11061 11178 19934
subst 19902 19914 19903 19931 19935
subst 19902 19903 19600 19913 19936
refl 19899
law 19938
subst 19901 5803 19600 19937 19939
* 1 5953
= 8118 19941
= 5917 1
* 7070 11061
* 7070 11063
= 19945 1
+ 11061 11061
+ 11063 11063
= 19948 1
+ 1047 11061
+ 51 19950
+ 1076 11063
+ 51 19952
= 19953 231
spec 19634 1047 19640
refl 19951
law 19956
subst 19954 19950 19598 19955 19957
spec 19651 11061 19652
subst 19949 19951 19599 19958 19959
+ 19832 19832
+ 19834 19834
= 19962 1
+ 11061 19832
+ 11063 19834
= 19965 19650
refl 19964
law 19967
subst 19966 19832 11061 19860 19968
= 19962 19864
refl 19961
law 19971
subst 19970 19832 11061 19860 19972
subst 19963 19964 19947 19969 19973
spec 7155 11061 7156
subst 19946 19961 19947 19974 19975
subst 19946 19947 19599 19960 19976
* 7070 1048
* 7070 5916
= 19979 7153
refl 19978
law 19981
subst 19980 1048 11061 11178 19982
* 1 5916
= 5917 19984
refl 3138
law 19986
subst 19985 732 7070 7208 19987
subst 19943 19978 19944 19983 19988
subst 19943 19944 19599 19977 19989
refl 8053
law 19991
subst 19942 3138 19599 19990 19992
subst 19596 19899 19601 19940 19993
subst 19596 19601 19196 19898 19994
refl 10738
law 19996
subst 19595 8053 19196 19995 19997
subst 19185 19589 19197 19594 19998
subst 19185 19197 18866 19588 19999
refl 19182
law 20001
subst 19184 10738 18866 20000 20002
= 10757 18189
= 10750 1
* 11275 3846
* 11279 3883
= 20007 1
* 794 3846
+ 20009 20009
* 1036 3883
+ 20011 20011
= 20012 1
+ 18251 20009
+ 18292 20011
= 20015 18390
= 20011 1
* 112 13885
* 127 13887
= 20019 3627
refl 20018
law 20021
subst 20020 13885 13879 13893 20022
* 14028 127
* 15018 1
* 127 11318
= 20025 20026
spec 11099 794 11100
spec 20027 127 20028
* 14184 127
* 1036 127
* 20031 379
= 20032 3710
spec 11320 112 11321
refl 20030
law 20035
subst 20033 14184 14028 20034 20036
= 1 20032
* 20031 1
* 1036 3627
= 20039 20040
spec 11351 112 11352
spec 20041 127 20042
subst 20038 20030 20009 20043 20036
subst 20017 20030 20024 20037 20044
subst 20017 20024 20018 20029 20045
subst 20017 20018 18251 20023 20046
refl 20014
law 20048
subst 20016 20009 18251 20047 20049
+ 1 20011
= 20012 20051
refl 20010
law 20053
subst 20052 20009 18251 20047 20054
subst 20013 20014 18562 20050 20055
spec 11370 3846 11378
subst 20008 20010 18562 20056 20057
* 11275 3454
* 11279 3854
= 20060 11368
refl 20059
law 20062
subst 20061 3454 3846 3860 20063
= 10750 11150
refl 10747
law 20066
subst 20065 2214 11275 13248 20067
subst 20005 20059 20006 20064 20068
subst 20005 20006 18562 20058 20069
refl 10754
law 20071
subst 20004 10747 18562 20070 20072
subst 18855 19182 18867 20003 20073
subst 18855 18867 18574 19181 20074
subst 18854 10754 18574 20075 18242
subst 11731 18775 18575 18852 20076
subst 11731 18575 18285 18774 20077
refl 10756
law 20079
subst 18561 10755 18285 20078 20080
subst 10760 18555 18286 18560 20081
subst 10760 18286 18269 18554 20082
subst 18270 10756 18269 20083 20080
+ 18251 10772
+ 18251 20085
+ 18250 18271
+ 18250 20087
+ 18247 20088
+ 18247 20089
+ 18247 20090
+ 18247 20091
+ 18247 20092
+ 18247 20093
+ 13955 20094
+ 13955 20095
+ 13955 20096
+ 13955 20097
+ 20086 20098
+ 18292 10788
+ 18292 20100
+ 18291 18295
+ 18291 20102
+ 18288 20103
+ 18288 20104
+ 18288 20105
+ 18288 20106
+ 18288 20107
+ 18288 20108
+ 13996 20109
+ 13996 20110
+ 13996 20111
+ 13996 20112
+ 20101 20113
= 20114 1
+ 18250 18256
+ 18250 20116
+ 18247 20117
+ 18247 20118
+ 18247 20119
+ 18247 20120
+ 18247 20121
+ 18247 20122
+ 13955 20123
+ 13955 20124
+ 13955 20125
+ 13955 20126
+ 18251 20127
+ 18294 10788
+ 10784 20129
+ 18292 20130
+ 18291 20131
+ 18291 20132
+ 18288 20133
+ 18288 20134
+ 18288 20135
+ 18288 20136
+ 18288 20137
+ 18288 20138
+ 13996 20139
+ 13996 20140
+ 13996 20141
+ 13996 20142
+ 18292 20143
= 20144 1
+ 18251 20126
+ 13955 20146
+ 18292 20142
+ 13996 20148
= 20149 14008
= 20148 1
+ 18251 20125
+ 13955 20152
+ 18292 20141
+ 13996 20154
= 20155 14008
= 20154 1
+ 18251 20124
+ 13955 20158
+ 18292 20140
+ 13996 20160
= 20161 14008
= 20160 1
+ 18251 20123
+ 13955 20164
+ 18292 20139
+ 13996 20166
= 20167 14008
= 20166 1
+ 18251 20122
+ 18247 20170
+ 18292 20138
+ 18288 20172
= 20173 18340
= 20172 1
+ 18251 20121
+ 18247 20176
+ 18292 20137
+ 18288 20178
= 20179 18340
= 20178 1
+ 18251 20120
+ 18247 20182
+ 18292 20136
+ 18288 20184
= 20185 18340
= 20184 1
+ 18251 20119
+ 18247 20188
+ 18292 20135
+ 18288 20190
= 20191 18340
= 20190 1
+ 18251 20118
+ 18247 20194
+ 18292 20134
+ 18288 20196
= 20197 18340
= 20196 1
+ 18251 20117
+ 18247 20200
+ 18292 20133
+ 18288 20202
= 20203 18340
= 20202 1
+ 18251 20116
+ 18250 20206
+ 18292 20132
+ 18291 20208
= 20209 18377
spec 18975 18256 18981
refl 20207
law 20212
subst 20210 20206 18258 20211 20213
spec 18975 20116 18981
subst 20205 20207 18259 20214 20215
refl 20201
law 20217
subst 20204 20200 18259 20216 20218
spec 18993 20117 18994
subst 20199 20201 18260 20219 20220
refl 20195
law 20222
subst 20198 20194 18260 20221 20223
spec 18993 20118 18994
subst 20193 20195 18261 20224 20225
refl 20189
law 20227
subst 20192 20188 18261 20226 20228
spec 18993 20119 18994
subst 20187 20189 18262 20229 20230
refl 20183
law 20232
subst 20186 20182 18262 20231 20233
spec 18993 20120 18994
subst 20181 20183 18263 20234 20235
refl 20177
law 20237
subst 20180 20176 18263 20236 20238
spec 18993 20121 18994
subst 20175 20177 18264 20239 20240
refl 20171
law 20242
subst 20174 20170 18264 20241 20243
spec 18993 20122 18994
subst 20169 20171 18265 20244 20245
refl 20165
law 20247
subst 20168 20164 18265 20246 20248
spec 19027 20123 19028
subst 20163 20165 18266 20249 20250
refl 20159
law 20252
subst 20162 20158 18266 20251 20253
spec 19027 20124 19028
subst 20157 20159 18267 20254 20255
refl 20153
law 20257
subst 20156 20152 18267 20256 20258
spec 19027 20125 19028
subst 20151 20153 18268 20259 20260
refl 20147
law 20262
subst 20150 20146 18268 20261 20263
spec 19027 20126 19028
subst 20145 20147 18269 20264 20265
+ 20085 20098
+ 18251 20267
+ 20100 20113
+ 18292 20269
= 20270 18390
= 20269 1
+ 18250 18255
+ 18250 20273
+ 18247 20274
+ 18247 20275
+ 18247 20276
+ 18247 20277
+ 18247 20278
+ 18247 20279
+ 13955 20280
+ 13955 20281
+ 13955 20282
+ 13955 20283
+ 18251 20284
+ 18291 20130
+ 18291 20286
+ 18288 20287
+ 18288 20288
+ 18288 20289
+ 18288 20290
+ 18288 20291
+ 18288 20292
+ 13996 20293
+ 13996 20294
+ 13996 20295
+ 13996 20296
+ 18292 20297
= 20298 1
+ 18251 20283
+ 13955 20300
+ 18292 20296
+ 13996 20302
= 20303 14008
= 20302 1
+ 18251 20282
+ 13955 20306
+ 18292 20295
+ 13996 20308
= 20309 14008
= 20308 1
+ 18251 20281
+ 13955 20312
+ 18292 20294
+ 13996 20314
= 20315 14008
= 20314 1
+ 18251 20280
+ 13955 20318
+ 18292 20293
+ 13996 20320
= 20321 14008
= 20320 1
+ 18251 20279
+ 18247 20324
+ 18292 20292
+ 18288 20326
= 20327 18340
= 20326 1
+ 18251 20278
+ 18247 20330
+ 18292 20291
+ 18288 20332
= 20333 18340
= 20332 1
+ 18251 20277
+ 18247 20336
+ 18292 20290
+ 18288 20338
= 20339 18340
= 20338 1
+ 18251 20276
+ 18247 20342
+ 18292 20289
+ 18288 20344
= 20345 18340
= 20344 1
+ 18251 20275
+ 18247 20348
+ 18292 20288
+ 18288 20350
= 20351 18340
= 20350 1
+ 18251 20274
+ 18247 20354
+ 18292 20287
+ 18288 20356
= 20357 18340
= 20356 1
+ 18251 20273
+ 18250 20360
+ 18292 20286
+ 18291 20362
= 20363 18377
spec 18975 18255 18981
refl 20361
law 20366
subst 20364 20360 20116 20365 20367
spec 18975 20273 18981
subst 20359 20361 20117 20368 20369
refl 20355
law 20371
subst 20358 20354 20117 20370 20372
spec 18993 20274 18994
subst 20353 20355 20118 20373 20374
refl 20349
law 20376
subst 20352 20348 20118 20375 20377
spec 18993 20275 18994
subst 20347 20349 20119 20378 20379
refl 20343
law 20381
subst 20346 20342 20119 20380 20382
spec 18993 20276 18994
subst 20341 20343 20120 20383 20384
refl 20337
law 20386
subst 20340 20336 20120 20385 20387
spec 18993 20277 18994
subst 20335 20337 20121 20388 20389
refl 20331
law 20391
subst 20334 20330 20121 20390 20392
spec 18993 20278 18994
subst 20329 20331 20122 20393 20394
refl 20325
law 20396
subst 20328 20324 20122 20395 20397
spec 18993 20279 18994
subst 20323 20325 20123 20398 20399
refl 20319
law 20401
subst 20322 20318 20123 20400 20402
spec 19027 20280 19028
subst 20317 20319 20124 20403 20404
refl 20313
law 20406
subst 20316 20312 20124 20405 20407
spec 19027 20281 19028
subst 20311 20313 20125 20408 20409
refl 20307
law 20411
subst 20310 20306 20125 20410 20412
spec 19027 20282 19028
subst 20305 20307 20126 20413 20414
refl 20301
law 20416
subst 20304 20300 20126 20415 20417
spec 19027 20283 19028
subst 20299 20301 20127 20418 20419
+ 10772 20098
+ 18251 20421
+ 10788 20113
+ 18292 20423
= 20424 18390
= 20423 1
+ 18253 10771
+ 10768 20427
+ 18250 20428
+ 18250 20429
+ 18247 20430
+ 18247 20431
+ 18247 20432
+ 18247 20433
+ 18247 20434
+ 18247 20435
+ 13955 20436
+ 13955 20437
+ 13955 20438
+ 13955 20439
+ 1036 20440
+ 18294 10787
+ 10784 20442
+ 18291 20443
+ 18291 20444
+ 18288 20445
+ 18288 20446
+ 18288 20447
+ 18288 20448
+ 18288 20449
+ 18288 20450
+ 13996 20451
+ 13996 20452
+ 13996 20453
+ 13996 20454
+ 1179 20455
= 20456 1
+ 1036 20439
+ 13955 20458
+ 1179 20454
+ 13996 20460
= 20461 14008
= 20460 1
+ 1036 20438
+ 13955 20464
+ 1179 20453
+ 13996 20466
= 20467 14008
= 20466 1
+ 1036 20437
+ 13955 20470
+ 1179 20452
+ 13996 20472
= 20473 14008
= 20472 1
+ 1036 20436
+ 13955 20476
+ 1179 20451
+ 13996 20478
= 20479 14008
= 20478 1
+ 1036 20435
+ 18247 20482
+ 1179 20450
+ 18288 20484
= 20485 18340
= 20484 1
+ 1036 20434
+ 18247 20488
+ 1179 20449
+ 18288 20490
= 20491 18340
= 20490 1
+ 1036 20433
+ 18247 20494
+ 1179 20448
+ 18288 20496
= 20497 18340
= 20496 1
+ 1036 20432
+ 18247 20500
+ 1179 20447
+ 18288 20502
= 20503 18340
= 20502 1
+ 1036 20431
+ 18247 20506
+ 1179 20446
+ 18288 20508
= 20509 18340
= 20508 1
+ 1036 20430
+ 18247 20512
+ 1179 20445
+ 18288 20514
= 20515 18340
= 20514 1
+ 1036 20429
+ 18250 20518
+ 1179 20444
+ 18291 20520
= 20521 18377
= 20520 1
+ 1036 20428
+ 18250 20524
+ 1179 20443
+ 18291 20526
= 20527 18377
= 20526 1
+ 1036 20427
+ 10768 20530
+ 1179 20442
+ 10784 20532
= 20533 10813
+ 1179 18399
+ 18294 6755
= 20535 20536
spec 10947 18253 10948
spec 20537 10771 20538
refl 20531
law 20540
subst 20534 20530 18254 20539 20541
+ 1179 10813
+ 10784 6755
= 20543 20544
spec 10947 10768 10948
spec 20545 20427 20546
subst 20529 20531 18255 20542 20547
refl 20525
law 20549
subst 20528 20524 18255 20548 20550
+ 1179 18377
+ 18291 6755
= 20552 20553
spec 10947 18250 10948
spec 20554 20428 20555
subst 20523 20525 20273 20551 20556
refl 20519
law 20558
subst 20522 20518 20273 20557 20559
spec 20554 20429 20555
subst 20517 20519 20274 20560 20561
refl 20513
law 20563
subst 20516 20512 20274 20562 20564
+ 1179 18340
+ 18288 6755
= 20566 20567
spec 10947 18247 10948
spec 20568 20430 20569
subst 20511 20513 20275 20565 20570
refl 20507
law 20572
subst 20510 20506 20275 20571 20573
spec 20568 20431 20569
subst 20505 20507 20276 20574 20575
refl 20501
law 20577
subst 20504 20500 20276 20576 20578
spec 20568 20432 20569
subst 20499 20501 20277 20579 20580
refl 20495
law 20582
subst 20498 20494 20277 20581 20583
spec 20568 20433 20569
subst 20493 20495 20278 20584 20585
refl 20489
law 20587
subst 20492 20488 20278 20586 20588
spec 20568 20434 20569
subst 20487 20489 20279 20589 20590
refl 20483
law 20592
subst 20486 20482 20279 20591 20593
spec 20568 20435 20569
subst 20481 20483 20280 20594 20595
refl 20477
law 20597
subst 20480 20476 20280 20596 20598
+ 1179 14008
+ 13996 6755
= 20600 20601
spec 10947 13955 10948
spec 20602 20436 20603
subst 20475 20477 20281 20599 20604
refl 20471
law 20606
subst 20474 20470 20281 20605 20607
spec 20602 20437 20603
subst 20469 20471 20282 20608 20609
refl 20465
law 20611
subst 20468 20464 20282 20610 20612
spec 20602 20438 20603
subst 20463 20465 20283 20613 20614
refl 20459
law 20616
subst 20462 20458 20283 20615 20617
spec 20602 20439 20603
subst 20457 20459 20284 20618 20619
+ 10771 20098
+ 1036 20621
+ 10787 20113
+ 1179 20623
= 20624 6755
= 20623 1
+ 10771 20097
+ 13955 20627
+ 10787 20112
+ 13996 20629
= 20630 14008
= 20629 1
+ 10771 20096
+ 13955 20633
+ 10787 20111
+ 13996 20635
= 20636 14008
= 20635 1
+ 10771 20095
+ 13955 20639
+ 10787 20110
+ 13996 20641
= 20642 14008
= 20641 1
+ 10771 20094
+ 13955 20645
+ 10787 20109
+ 13996 20647
= 20648 14008
= 20647 1
+ 10771 20093
+ 18247 20651
+ 10787 20108
+ 18288 20653
= 20654 18340
= 20653 1
+ 10771 20092
+ 18247 20657
+ 10787 20107
+ 18288 20659
= 20660 18340
= 20659 1
+ 10771 20091
+ 18247 20663
+ 10787 20106
+ 18288 20665
= 20666 18340
= 20665 1
+ 10771 20090
+ 18247 20669
+ 10787 20105
+ 18288 20671
= 20672 18340
= 20671 1
+ 10771 20089
+ 18247 20675
+ 10787 20104
+ 18288 20677
= 20678 18340
= 20677 1
+ 10771 20088
+ 18247 20681
+ 10787 20103
+ 18288 20683
= 20684 18340
= 20683 1
+ 10771 20087
+ 18250 20687
+ 10787 20102
+ 18291 20689
= 20690 18377
= 20689 1
+ 10771 18271
+ 18250 20693
+ 10787 18295
+ 18291 20695
= 20696 18377
= 20695 1
+ 10771 18253
+ 10768 20699
+ 10787 18294
+ 10784 20701
= 20702 10813
spec 10973 18253 10974
refl 20700
law 20705
subst 20703 20699 20427 20704 20706
+ 10787 10813
+ 10784 10971
= 20708 20709
spec 10987 10768 10988
spec 20710 18253 20711
subst 20698 20700 20428 20707 20712
refl 20694
law 20714
subst 20697 20693 20428 20713 20715
+ 10787 18377
+ 18291 10971
= 20717 20718
spec 10987 18250 10988
spec 20719 18271 20720
subst 20692 20694 20429 20716 20721
refl 20688
law 20723
subst 20691 20687 20429 20722 20724
spec 20719 20087 20720
subst 20686 20688 20430 20725 20726
refl 20682
law 20728
subst 20685 20681 20430 20727 20729
+ 10787 18340
+ 18288 10971
= 20731 20732
spec 10987 18247 10988
spec 20733 20088 20734
subst 20680 20682 20431 20730 20735
refl 20676
law 20737
subst 20679 20675 20431 20736 20738
spec 20733 20089 20734
subst 20674 20676 20432 20739 20740
refl 20670
law 20742
subst 20673 20669 20432 20741 20743
spec 20733 20090 20734
subst 20668 20670 20433 20744 20745
refl 20664
law 20747
subst 20667 20663 20433 20746 20748
spec 20733 20091 20734
subst 20662 20664 20434 20749 20750
refl 20658
law 20752
subst 20661 20657 20434 20751 20753
spec 20733 20092 20734
subst 20656 20658 20435 20754 20755
refl 20652
law 20757
subst 20655 20651 20435 20756 20758
spec 20733 20093 20734
subst 20650 20652 20436 20759 20760
refl 20646
law 20762
subst 20649 20645 20436 20761 20763
+ 10787 14008
+ 13996 10971
= 20765 20766
spec 10987 13955 10988
spec 20767 20094 20768
subst 20644 20646 20437 20764 20769
refl 20640
law 20771
subst 20643 20639 20437 20770 20772
spec 20767 20095 20768
subst 20638 20640 20438 20773 20774
refl 20634
law 20776
subst 20637 20633 20438 20775 20777
spec 20767 20096 20768
subst 20632 20634 20439 20778 20779
refl 20628
law 20781
subst 20631 20627 20439 20780 20782
spec 20767 20097 20768
subst 20626 20628 20440 20783 20784
refl 20622
law 20786
subst 20625 20621 20440 20785 20787
spec 10997 20098 11003
subst 20426 20622 20441 20788 20789
subst 20426 20441 20284 20620 20790
refl 20422
law 20792
subst 20425 20421 20284 20791 20793
+ 20100 1
+ 18292 10995
= 20795 20796
spec 18416 10772 18417
spec 20797 20098 20798
subst 20272 20422 20285 20794 20799
subst 20272 20285 20127 20420 20800
refl 20268
law 20802
subst 20271 20267 20127 20801 20803
+ 20101 1
+ 18292 20795
= 20805 20806
spec 18416 20085 18417
spec 20807 20098 20808
subst 20115 20268 20128 20804 20809
subst 20115 20128 18269 20266 20810
+ 20086 10739
+ 20101 10744
= 20813 20805
= 10744 1
+ 18866 18271
+ 18878 18295
= 20817 1
+ 18865 18271
+ 13955 20819
+ 18877 18295
+ 13996 20821
= 20822 14008
= 20821 1
+ 18864 18271
+ 13955 20825
+ 18876 18295
+ 13996 20827
= 20828 14008
= 20827 1
+ 18863 18271
+ 13955 20831
+ 18875 18295
+ 13996 20833
= 20834 14008
= 20833 1
+ 18862 18271
+ 13955 20837
+ 18874 18295
+ 13996 20839
= 20840 14008
= 20839 1
+ 18861 18271
+ 18247 20843
+ 18873 18295
+ 18288 20845
= 20846 18340
= 20845 1
+ 18860 18271
+ 18247 20849
+ 18872 18295
+ 18288 20851
= 20852 18340
= 20851 1
+ 18859 18271
+ 18247 20855
+ 18871 18295
+ 18288 20857
= 20858 18340
= 20857 1
+ 18858 18271
+ 18247 20861
+ 18870 18295
+ 18288 20863
= 20864 18340
= 20863 1
+ 18857 18271
+ 18247 20867
+ 18869 18295
+ 18288 20869
= 20870 18340
= 20869 1
+ 18856 18271
+ 18247 20873
+ 18868 18295
+ 18288 20875
= 20876 18340
+ 18868 1
+ 18291 18377
= 20878 20879
spec 18443 18250 18444
spec 20880 18271 20881
refl 20874
law 20883
subst 20877 20873 20088 20882 20884
+ 18869 1
+ 18288 20878
= 20886 20887
spec 18469 18856 18470
spec 20888 18271 20889
subst 20872 20874 20089 20885 20890
refl 20868
law 20892
subst 20871 20867 20089 20891 20893
+ 18870 1
+ 18288 20886
= 20895 20896
spec 18469 18857 18470
spec 20897 18271 20898
subst 20866 20868 20090 20894 20899
refl 20862
law 20901
subst 20865 20861 20090 20900 20902
+ 18871 1
+ 18288 20895
= 20904 20905
spec 18469 18858 18470
spec 20906 18271 20907
subst 20860 20862 20091 20903 20908
refl 20856
law 20910
subst 20859 20855 20091 20909 20911
+ 18872 1
+ 18288 20904
= 20913 20914
spec 18469 18859 18470
spec 20915 18271 20916
subst 20854 20856 20092 20912 20917
refl 20850
law 20919
subst 20853 20849 20092 20918 20920
+ 18873 1
+ 18288 20913
= 20922 20923
spec 18469 18860 18470
spec 20924 18271 20925
subst 20848 20850 20093 20921 20926
refl 20844
law 20928
subst 20847 20843 20093 20927 20929
+ 18874 1
+ 18288 20922
= 20931 20932
spec 18469 18861 18470
spec 20933 18271 20934
subst 20842 20844 20094 20930 20935
refl 20838
law 20937
subst 20841 20837 20094 20936 20938
+ 18875 1
+ 13996 20931
= 20940 20941
spec 15056 18862 15057
spec 20942 18271 20943
subst 20836 20838 20095 20939 20944
refl 20832
law 20946
subst 20835 20831 20095 20945 20947
+ 18876 1
+ 13996 20940
= 20949 20950
spec 15056 18863 15057
spec 20951 18271 20952
subst 20830 20832 20096 20948 20953
refl 20826
law 20955
subst 20829 20825 20096 20954 20956
+ 18877 1
+ 13996 20949
= 20958 20959
spec 15056 18864 15057
spec 20960 18271 20961
subst 20824 20826 20097 20957 20962
refl 20820
law 20964
subst 20823 20819 20097 20963 20965
+ 18878 1
+ 13996 20958
= 20967 20968
spec 15056 18865 15057
spec 20969 18271 20970
subst 20818 20820 20098 20966 20971
+ 18866 10691
+ 18878 10703
= 20974 20967
refl 20973
law 20976
subst 20975 10691 18271 18849 20977
= 10744 18853
refl 10739
law 20980
subst 20979 10738 18866 20000 20981
subst 20815 20973 20816 20978 20982
subst 20815 20816 20098 20972 20983
refl 20812
law 20985
subst 20814 10739 20098 20984 20986
+ 1 10744
= 10752 20988
= 10751 1
+ 18562 10772
spec 18664 10772 18665
+ 18562 10694
+ 18576 10707
= 20994 18662
refl 20993
law 20996
subst 20995 10694 10772 11268 20997
= 10751 11272
refl 10748
law 21000
subst 20999 10747 18562 20070 21001
subst 20990 20993 20991 20998 21002
subst 20990 20991 20086 20992 21003
refl 10749
law 21005
subst 20989 10748 20086 21004 21006
subst 10753 20812 20099 20987 21007
subst 10753 20099 18269 20811 21008
subst 10753 18269 10756 20084 21009
subst 10753 10756 10699 18245 21010
= 20988 10752
= 1 10742
imp 6040 3929
imp 6119 5836
imp 21015 89
imp 21016 89
imp 6084 21017
imp 21018 89
imp 21019 89
imp 6047 21020
imp 21021 89
imp 21022 89
all 21023
imp 21024 89
imp 21025 89
all 21026
imp 21027 89
imp 21028 89
all 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
imp 6045 21034
imp 21035 89
imp 21014 21036
imp 21037 89
+ 794 1222
= 21039 1048
+ 1036 1187
= 21041 5916
imp 6249 1028
imp 6328 1152
imp 21044 89
imp 21045 89
imp 6293 21046
imp 21047 89
imp 21048 89
imp 6256 21049
imp 21050 89
imp 21051 89
all 21052
imp 21053 89
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
imp 6254 21063
imp 21064 89
imp 21043 21065
imp 21066 89
* 1721 1047
s 21068
= 7 21069
imp 21070 89
all 21071
imp 21072 89
* 1 21069
+ 21074 5
= 1076 21075
imp 21076 89
all 21077
imp 21078 89
imp 21079 89
imp 21073 21080
imp 21081 89
+ 8119 10726
= 21083 10751
imp 21082 21084
imp 21067 21085
imp 15727 21086
imp 21042 21087
+ 1179 1321
= 21089 5759
imp 12068 16958
imp 12146 17040
imp 21092 89
imp 21093 89
imp 12112 21094
imp 21095 89
imp 21096 89
imp 12076 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
imp 21108 89
all 21109
imp 21110 89
imp 12073 21111
imp 21112 89
imp 21091 21113
imp 21114 89
* 1085 1076
s 21116
= 7 21117
imp 21118 89
all 21119
imp 21120 89
* 1 21117
+ 21122 5
= 1038 21123
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
imp 21121 21128
imp 21129 89
* 10713 1
* 5759 4018
+ 21131 21132
* 2206 4018
* 5759 1084
+ 21134 21135
= 21133 21136
imp 21130 21137
imp 6540 21138
imp 21115 21139
imp 21090 21140
all 21141
+ 1084 1721
= 21143 5907
imp 15769 2291
imp 15846 2298
imp 21146 89
imp 21147 89
imp 15812 21148
imp 21149 89
imp 21150 89
imp 15776 21151
imp 21152 89
imp 21153 89
all 21154
imp 21155 89
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
all 21160
imp 21161 89
imp 21162 89
all 21163
imp 21164 89
imp 15774 21165
imp 21166 89
imp 21145 21167
imp 21168 89
+ 10435 1
= 21170 1085
imp 21171 89
all 21172
imp 21173 89
imp 21174 1306
+ 1085 1
= 21176 2747
imp 21177 89
all 21178
imp 21179 89
+ 5759 112
= 21181 5760
s 6606
* 732 21183
= 169 21184
imp 21185 89
all 21186
imp 21187 89
imp 21188 772
all 21189
all 21190
s 6258
* 21192 5
s 21193
= 1046 21194
imp 21195 89
all 21196
imp 21197 89
* 1 21194
+ 21199 379
= 17 21200
imp 21201 89
all 21202
imp 21203 89
imp 21204 89
imp 21198 21205
imp 21206 89
imp 21207 89
imp 21191 21208
imp 21209 89
imp 21210 89
imp 748 21211
imp 21212 89
imp 21213 89
all 21214
imp 21215 89
imp 21216 89
all 21217
imp 21218 89
= 169 21183
imp 21220 89
all 21221
imp 21222 89
imp 21223 772
all 21224
all 21225
s 6257
* 21227 5
s 21228
= 577 21229
imp 21230 89
all 21231
imp 21232 89
* 1 21229
+ 21234 127
= 17 21235
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
imp 21233 21240
imp 21241 89
imp 21242 89
imp 21226 21243
imp 21244 89
imp 21245 89
imp 748 21246
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
imp 21251 89
all 21252
imp 21253 89
imp 21254 1378
imp 21255 89
imp 21256 89
imp 21219 21257
imp 21258 89
imp 21259 89
imp 21182 21260
imp 21261 89
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
all 21266
imp 21267 89
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
all 21272
imp 21273 89
imp 21180 21274
imp 21275 89
imp 21175 21276
imp 21277 89
* 1048 1038
s 21279
= 7 21280
imp 21281 89
all 21282
imp 21283 89
* 1 21280
+ 21285 5
= 5226 21286
imp 21287 89
all 21288
imp 21289 89
imp 21290 89
imp 21284 21291
imp 21292 89
* 5908 6301
* 21294 1
* 5907 69
+ 21295 21296
* 3013 69
* 5907 1047
+ 21298 21299
= 21297 21300
imp 21293 21301
imp 21278 21302
imp 21169 21303
imp 21144 21304
all 21305
all 21306
= 11799 6048
s 10346
+ 21309 1
= 21310 1076
imp 21311 89
all 21312
imp 21313 89
imp 21314 2291
= 11154 10346
imp 21316 89
all 21317
imp 21318 89
+ 5510 112
= 21320 11954
v n22
* 732 21322
= 169 21323
imp 21324 89
all 21325
imp 21326 89
imp 21327 772
all 21328
all 21329
s 12077
* 21331 5
s 21332
= 1046 21333
imp 21334 89
all 21335
imp 21336 89
* 1 21333
+ 21338 379
= 17 21339
imp 21340 89
all 21341
imp 21342 89
imp 21343 89
imp 21337 21344
imp 21345 89
imp 21346 89
imp 21330 21347
imp 21348 89
imp 21349 89
imp 748 21350
imp 21351 89
imp 21352 89
all 21353
imp 21354 89
imp 21355 89
all 21356
imp 21357 89
= 169 21322
imp 21359 89
all 21360
imp 21361 89
imp 21362 772
all 21363
all 21364
* 21183 5
s 21366
= 577 21367
imp 21368 89
all 21369
imp 21370 89
* 1 21367
+ 21372 127
= 17 21373
imp 21374 89
all 21375
imp 21376 89
imp 21377 89
imp 21371 21378
imp 21379 89
imp 21380 89
imp 21365 21381
imp 21382 89
imp 21383 89
imp 748 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
all 21390
imp 21391 89
imp 21392 2298
imp 21393 89
imp 21394 89
imp 21358 21395
imp 21396 89
imp 21397 89
imp 21321 21398
imp 21399 89
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
all 21410
imp 21411 89
imp 21319 21412
imp 21413 89
imp 21315 21414
imp 21415 89
* 5916 5226
s 21417
= 7 21418
imp 21419 89
all 21420
imp 21421 89
* 1 21418
+ 21423 5
= 5510 21424
imp 21425 89
all 21426
imp 21427 89
imp 21428 89
imp 21422 21429
imp 21430 89
* 6049 6489
* 21432 1
* 6048 69
+ 21433 21434
* 2917 69
* 6048 1076
+ 21436 21437
= 21435 21438
imp 21431 21439
imp 3069 21440
imp 21416 21441
imp 21308 21442
all 21443
all 21444
all 21445
= 6750 5916
imp 21447 89
all 21448
imp 21449 89
= 5579 5916
imp 21451 89
all 21452
imp 21453 89
spec 6790 1048 6804
mp 6780 21455 6806
mp 21454 21456 3582
mp 21450 3582 21457
spec 21446 1222 21458
spec 21307 127 21459
spec 21142 112 21460
spec 21088 1 21461
= 21041 1
+ 794 9835
+ 1036 11422
= 21465 1
spec 11437 705 11443
subst 21466 12233 12228 12239 21467
= 21041 6750
refl 21039
law 21470
subst 21469 1222 9835 17684 21471
subst 21463 21464 12228 21468 21472
subst 21463 12228 12221 12248 21473
subst 21463 12221 1048 3582 21474
mp 21040 21462 21475
mp 11895 21476 3582
mp 21038 21477 3582
mp 10655 21478 3582
refl 10737
law 21480
subst 21013 10737 10748 21479 21481
subst 21012 10748 10737 21482 21006
subst 10746 10749 10699 21011 21483
* 1 1047
* 1 18248
+ 10767 18271
+ 3846 21487
+ 18250 21488
+ 18250 21489
+ 18247 21490
+ 18247 21491
+ 18247 21492
+ 18247 21493
+ 18247 21494
+ 18247 21495
+ 13955 21496
+ 13955 21497
+ 13955 21498
+ 13955 21499
+ 21486 21500
+ 21486 21501
+ 21485 21502
+ 21485 21503
+ 21485 21504
+ 21485 21505
+ 21485 21506
+ 21485 21507
+ 1 21508
+ 1 21509
+ 1 21510
+ 1 21511
= 1 10745
+ 21486 10782
+ 21486 21514
+ 21485 21515
+ 21485 21516
+ 21485 21517
+ 21485 21518
+ 21485 21519
+ 21485 21520
+ 1 21521
+ 1 21522
+ 1 21523
+ 1 21524
+ 21525 20098
* 5 1076
* 5 18289
+ 21528 10795
+ 21528 21529
+ 21527 21530
+ 21527 21531
+ 21527 21532
+ 21527 21533
+ 21527 21534
+ 21527 21535
+ 5 21536
+ 5 21537
+ 5 21538
+ 5 21539
+ 21540 20113
= 21541 1
+ 21524 20098
+ 1 21543
+ 21539 20113
+ 5 21545
= 21546 8
= 21545 1
+ 21523 20098
+ 1 21549
+ 21538 20113
+ 5 21551
= 21552 8
= 21551 1
+ 21522 20098
+ 1 21555
+ 21537 20113
+ 5 21557
= 21558 8
= 21557 1
+ 21521 20098
+ 1 21561
+ 21536 20113
+ 5 21563
= 21564 8
= 21563 1
+ 21520 20098
+ 21485 21567
+ 21535 20113
+ 21527 21569
+ 21527 1
= 21570 21571
= 21569 1
+ 21519 20098
+ 21485 21574
+ 21534 20113
+ 21527 21576
= 21577 21571
= 21576 1
+ 21518 20098
+ 21485 21580
+ 21533 20113
+ 21527 21582
= 21583 21571
= 21582 1
+ 21517 20098
+ 21485 21586
+ 21532 20113
+ 21527 21588
= 21589 21571
= 21588 1
+ 21516 20098
+ 21485 21592
+ 21531 20113
+ 21527 21594
= 21595 21571
= 21594 1
+ 21515 20098
+ 21485 21598
+ 21530 20113
+ 21527 21600
= 21601 21571
= 21600 1
+ 21514 20098
+ 21486 21604
+ 21529 20113
+ 21528 21606
+ 21528 1
= 21607 21608
= 21606 1
+ 10782 20098
+ 21486 21611
+ 10795 20113
+ 21528 21613
= 21614 21608
= 21613 1
+ 18250 21487
+ 18250 21617
+ 18247 21618
+ 18247 21619
+ 18247 21620
+ 18247 21621
+ 18247 21622
+ 18247 21623
+ 13955 21624
+ 13955 21625
+ 13955 21626
+ 13955 21627
+ 3846 21628
+ 10794 18295
+ 18291 21630
+ 18291 21631
+ 18288 21632
+ 18288 21633
+ 18288 21634
+ 18288 21635
+ 18288 21636
+ 18288 21637
+ 13996 21638
+ 13996 21639
+ 13996 21640
+ 13996 21641
+ 3883 21642
= 21643 1
+ 3846 21627
+ 13955 21645
+ 3883 21641
+ 13996 21647
= 21648 14008
= 21647 1
+ 3846 21626
+ 13955 21651
+ 3883 21640
+ 13996 21653
= 21654 14008
= 21653 1
+ 3846 21625
+ 13955 21657
+ 3883 21639
+ 13996 21659
= 21660 14008
= 21659 1
+ 3846 21624
+ 13955 21663
+ 3883 21638
+ 13996 21665
= 21666 14008
= 21665 1
+ 3846 21623
+ 18247 21669
+ 3883 21637
+ 18288 21671
= 21672 18340
= 21671 1
+ 3846 21622
+ 18247 21675
+ 3883 21636
+ 18288 21677
= 21678 18340
= 21677 1
+ 3846 21621
+ 18247 21681
+ 3883 21635
+ 18288 21683
= 21684 18340
= 21683 1
+ 3846 21620
+ 18247 21687
+ 3883 21634
+ 18288 21689
= 21690 18340
= 21689 1
+ 3846 21619
+ 18247 21693
+ 3883 21633
+ 18288 21695
= 21696 18340
= 21695 1
+ 3846 21618
+ 18247 21699
+ 3883 21632
+ 18288 21701
= 21702 18340
= 21701 1
+ 3846 21617
+ 18250 21705
+ 3883 21631
+ 18291 21707
= 21708 18377
+ 3883 18377
+ 18291 10809
= 21710 21711
+ 11586 1
+ 5 21713
= 11589 21714
all 21715
spec 34 3846 3582
spec 21716 18250 21717
spec 21712 21487 21718
refl 21706
law 21720
subst 21709 21705 21489 21719 21721
spec 21712 21617 21718
subst 21704 21706 21490 21722 21723
refl 21700
law 21725
subst 21703 21699 21490 21724 21726
+ 3883 18340
+ 18288 10809
= 21728 21729
spec 21716 18247 21717
spec 21730 21618 21731
subst 21698 21700 21491 21727 21732
refl 21694
law 21734
subst 21697 21693 21491 21733 21735
spec 21730 21619 21731
subst 21692 21694 21492 21736 21737
refl 21688
law 21739
subst 21691 21687 21492 21738 21740
spec 21730 21620 21731
subst 21686 21688 21493 21741 21742
refl 21682
law 21744
subst 21685 21681 21493 21743 21745
spec 21730 21621 21731
subst 21680 21682 21494 21746 21747
refl 21676
law 21749
subst 21679 21675 21494 21748 21750
spec 21730 21622 21731
subst 21674 21676 21495 21751 21752
refl 21670
law 21754
subst 21673 21669 21495 21753 21755
spec 21730 21623 21731
subst 21668 21670 21496 21756 21757
refl 21664
law 21759
subst 21667 21663 21496 21758 21760
+ 3883 14008
+ 13996 10809
= 21762 21763
spec 21716 13955 21717
spec 21764 21624 21765
subst 21662 21664 21497 21761 21766
refl 21658
law 21768
subst 21661 21657 21497 21767 21769
spec 21764 21625 21765
subst 21656 21658 21498 21770 21771
refl 21652
law 21773
subst 21655 21651 21498 21772 21774
spec 21764 21626 21765
subst 21650 21652 21499 21775 21776
refl 21646
law 21778
subst 21649 21645 21499 21777 21779
spec 21764 21627 21765
subst 21644 21646 21500 21780 21781
+ 10767 20098
+ 3846 21783
+ 10794 20113
+ 3883 21785
= 21786 10809
= 21785 1
+ 10767 20097
+ 13955 21789
+ 10794 20112
+ 13996 21791
= 21792 14008
= 21791 1
+ 10767 20096
+ 13955 21795
+ 10794 20111
+ 13996 21797
= 21798 14008
= 21797 1
+ 10767 20095
+ 13955 21801
+ 10794 20110
+ 13996 21803
= 21804 14008
= 21803 1
+ 10767 20094
+ 13955 21807
+ 10794 20109
+ 13996 21809
= 21810 14008
= 21809 1
+ 10767 20093
+ 18247 21813
+ 10794 20108
+ 18288 21815
= 21816 18340
= 21815 1
+ 10767 20092
+ 18247 21819
+ 10794 20107
+ 18288 21821
= 21822 18340
= 21821 1
+ 10767 20091
+ 18247 21825
+ 10794 20106
+ 18288 21827
= 21828 18340
= 21827 1
+ 10767 20090
+ 18247 21831
+ 10794 20105
+ 18288 21833
= 21834 18340
= 21833 1
+ 10767 20089
+ 18247 21837
+ 10794 20104
+ 18288 21839
= 21840 18340
= 21839 1
+ 10767 20088
+ 18247 21843
+ 10794 20103
+ 18288 21845
= 21846 18340
= 21845 1
+ 10767 20087
+ 18250 21849
+ 10794 20102
+ 18291 21851
= 21852 18377
+ 10794 18377
+ 18291 10811
= 21854 21855
+ 11570 1
+ 5 21857
= 11573 21858
all 21859
spec 34 10767 3582
spec 21860 18250 21861
spec 21856 18271 21862
refl 21850
law 21864
subst 21853 21849 21617 21863 21865
spec 21856 20087 21862
subst 21848 21850 21618 21866 21867
refl 21844
law 21869
subst 21847 21843 21618 21868 21870
+ 10794 18340
+ 18288 10811
= 21872 21873
spec 21860 18247 21861
spec 21874 20088 21875
subst 21842 21844 21619 21871 21876
refl 21838
law 21878
subst 21841 21837 21619 21877 21879
spec 21874 20089 21875
subst 21836 21838 21620 21880 21881
refl 21832
law 21883
subst 21835 21831 21620 21882 21884
spec 21874 20090 21875
subst 21830 21832 21621 21885 21886
refl 21826
law 21888
subst 21829 21825 21621 21887 21889
spec 21874 20091 21875
subst 21824 21826 21622 21890 21891
refl 21820
law 21893
subst 21823 21819 21622 21892 21894
spec 21874 20092 21875
subst 21818 21820 21623 21895 21896
refl 21814
law 21898
subst 21817 21813 21623 21897 21899
spec 21874 20093 21875
subst 21812 21814 21624 21900 21901
refl 21808
law 21903
subst 21811 21807 21624 21902 21904
+ 10794 14008
+ 13996 10811
= 21906 21907
spec 21860 13955 21861
spec 21908 20094 21909
subst 21806 21808 21625 21905 21910
refl 21802
law 21912
subst 21805 21801 21625 21911 21913
spec 21908 20095 21909
subst 21800 21802 21626 21914 21915
refl 21796
law 21917
subst 21799 21795 21626 21916 21918
spec 21908 20096 21909
subst 21794 21796 21627 21919 21920
refl 21790
law 21922
subst 21793 21789 21627 21921 21923
spec 21908 20097 21909
subst 21788 21790 21628 21924 21925
refl 21784
law 21927
subst 21787 21783 21628 21926 21928
+ 10795 1
+ 3883 10811
= 21930 21931
spec 11591 10767 11592
spec 21932 20098 21933
subst 21616 21784 21629 21929 21934
subst 21616 21629 21500 21782 21935
refl 21612
law 21937
subst 21615 21611 21500 21936 21938
+ 21529 1
+ 21528 21930
= 21940 21941
* 17 18436
+ 21943 5
+ 21944 1
+ 21943 8
= 21945 21946
all 21947
spec 23 21486 3582
spec 21948 10782 21949
spec 21942 20098 21950
subst 21610 21612 21501 21939 21951
refl 21605
law 21953
subst 21609 21604 21501 21952 21954
+ 21530 1
+ 21528 21940
= 21956 21957
spec 21948 21514 21949
spec 21958 20098 21959
subst 21603 21605 21502 21955 21960
refl 21599
law 21962
subst 21602 21598 21502 21961 21963
+ 21531 1
+ 21527 21956
= 21965 21966
* 17 1038
+ 21968 5
+ 21969 1
+ 21968 8
= 21970 21971
all 21972
spec 23 21485 3582
spec 21973 21515 21974
spec 21967 20098 21975
subst 21597 21599 21503 21964 21976
refl 21593
law 21978
subst 21596 21592 21503 21977 21979
+ 21532 1
+ 21527 21965
= 21981 21982
spec 21973 21516 21974
spec 21983 20098 21984
subst 21591 21593 21504 21980 21985
refl 21587
law 21987
subst 21590 21586 21504 21986 21988
+ 21533 1
+ 21527 21981
= 21990 21991
spec 21973 21517 21974
spec 21992 20098 21993
subst 21585 21587 21505 21989 21994
refl 21581
law 21996
subst 21584 21580 21505 21995 21997
+ 21534 1
+ 21527 21990
= 21999 22000
spec 21973 21518 21974
spec 22001 20098 22002
subst 21579 21581 21506 21998 22003
refl 21575
law 22005
subst 21578 21574 21506 22004 22006
+ 21535 1
+ 21527 21999
= 22008 22009
spec 21973 21519 21974
spec 22010 20098 22011
subst 21573 21575 21507 22007 22012
refl 21568
law 22014
subst 21572 21567 21507 22013 22015
+ 21536 1
+ 21527 22008
= 22017 22018
spec 21973 21520 21974
spec 22019 20098 22020
subst 21566 21568 21508 22016 22021
refl 21562
law 22023
subst 21565 21561 21508 22022 22024
+ 21537 1
+ 5 22017
= 22026 22027
spec 23 1 3582
spec 22 21521 22029
spec 22028 20098 22030
subst 21560 21562 21509 22025 22031
refl 21556
law 22033
subst 21559 21555 21509 22032 22034
+ 21538 1
+ 5 22026
= 22036 22037
spec 22 21522 22029
spec 22038 20098 22039
subst 21554 21556 21510 22035 22040
refl 21550
law 22042
subst 21553 21549 21510 22041 22043
+ 21539 1
+ 5 22036
= 22045 22046
spec 22 21523 22029
spec 22047 20098 22048
subst 21548 21550 21511 22044 22049
refl 21544
law 22051
subst 21547 21543 21511 22050 22052
+ 21540 1
+ 5 22045
= 22054 22055
spec 22 21524 22029
spec 22056 20098 22057
subst 21542 21544 21512 22053 22058
+ 21525 10739
+ 21540 10744
= 22061 22054
refl 22060
law 22063
subst 22062 10739 20098 20984 22064
= 10745 20988
= 10742 1
+ 21486 21486
+ 21485 22068
+ 21485 22069
+ 21485 22070
+ 21485 22071
+ 21485 22072
+ 21485 22073
+ 1 22074
+ 1 22075
+ 1 22076
+ 1 22077
+ 22078 10782
+ 21528 21528
+ 21527 22080
+ 21527 22081
+ 21527 22082
+ 21527 22083
+ 21527 22084
+ 21527 22085
+ 5 22086
+ 5 22087
+ 5 22088
+ 5 22089
+ 22090 10795
= 22091 1
+ 22077 10782
+ 1 22093
+ 22089 10795
+ 5 22095
= 22096 8
= 22095 1
+ 22076 10782
+ 1 22099
+ 22088 10795
+ 5 22101
= 22102 8
= 22101 1
+ 22075 10782
+ 1 22105
+ 22087 10795
+ 5 22107
= 22108 8
= 22107 1
+ 22074 10782
+ 1 22111
+ 22086 10795
+ 5 22113
= 22114 8
= 22113 1
+ 22073 10782
+ 21485 22117
+ 22085 10795
+ 21527 22119
= 22120 21571
= 22119 1
+ 22072 10782
+ 21485 22123
+ 22084 10795
+ 21527 22125
= 22126 21571
= 22125 1
+ 22071 10782
+ 21485 22129
+ 22083 10795
+ 21527 22131
= 22132 21571
= 22131 1
+ 22070 10782
+ 21485 22135
+ 22082 10795
+ 21527 22137
= 22138 21571
= 22137 1
+ 22069 10782
+ 21485 22141
+ 22081 10795
+ 21527 22143
= 22144 21571
= 22143 1
+ 22068 10782
+ 21485 22147
+ 22080 10795
+ 21527 22149
= 22150 21571
+ 22080 1
+ 21528 21608
= 22152 22153
spec 21948 21486 21949
spec 22154 10782 22155
refl 22148
law 22157
subst 22151 22147 21515 22156 22158
+ 22081 1
+ 21527 22152
= 22160 22161
spec 21973 22068 21974
spec 22162 10782 22163
subst 22146 22148 21516 22159 22164
refl 22142
law 22166
subst 22145 22141 21516 22165 22167
+ 22082 1
+ 21527 22160
= 22169 22170
spec 21973 22069 21974
spec 22171 10782 22172
subst 22140 22142 21517 22168 22173
refl 22136
law 22175
subst 22139 22135 21517 22174 22176
+ 22083 1
+ 21527 22169
= 22178 22179
spec 21973 22070 21974
spec 22180 10782 22181
subst 22134 22136 21518 22177 22182
refl 22130
law 22184
subst 22133 22129 21518 22183 22185
+ 22084 1
+ 21527 22178
= 22187 22188
spec 21973 22071 21974
spec 22189 10782 22190
subst 22128 22130 21519 22186 22191
refl 22124
law 22193
subst 22127 22123 21519 22192 22194
+ 22085 1
+ 21527 22187
= 22196 22197
spec 21973 22072 21974
spec 22198 10782 22199
subst 22122 22124 21520 22195 22200
refl 22118
law 22202
subst 22121 22117 21520 22201 22203
+ 22086 1
+ 21527 22196
= 22205 22206
spec 21973 22073 21974
spec 22207 10782 22208
subst 22116 22118 21521 22204 22209
refl 22112
law 22211
subst 22115 22111 21521 22210 22212
+ 22087 1
+ 5 22205
= 22214 22215
spec 22 22074 22029
spec 22216 10782 22217
subst 22110 22112 21522 22213 22218
refl 22106
law 22220
subst 22109 22105 21522 22219 22221
+ 22088 1
+ 5 22214
= 22223 22224
spec 22 22075 22029
spec 22225 10782 22226
subst 22104 22106 21523 22222 22227
refl 22100
law 22229
subst 22103 22099 21523 22228 22230
+ 22089 1
+ 5 22223
= 22232 22233
spec 22 22076 22029
spec 22234 10782 22235
subst 22098 22100 21524 22231 22236
refl 22094
law 22238
subst 22097 22093 21524 22237 22239
+ 22090 1
+ 5 22232
= 22241 22242
spec 22 22077 22029
spec 22243 10782 22244
subst 22092 22094 21525 22240 22245
+ 22078 10697
+ 22090 10726
= 22248 22241
refl 22247
law 22250
subst 22249 10697 10782 11183 22251
= 10742 11187
= 10741 1
* 19196 1
* 19208 5
= 22256 1
* 19195 1
+ 55 22258
* 19207 5
+ 734 22260
= 22261 1
+ 1 22258
+ 5 22260
= 22264 8
= 22260 1
* 19194 1
+ 55 22267
* 19206 5
+ 734 22269
= 22270 1
+ 1 22267
+ 5 22269
= 22273 8
= 22269 1
* 19193 1
+ 55 22276
* 19205 5
+ 734 22278
= 22279 1
+ 1 22276
+ 5 22278
= 22282 8
= 22278 1
* 19192 1
+ 55 22285
* 19204 5
+ 734 22287
= 22288 1
+ 1 22285
+ 5 22287
= 22291 8
= 22287 1
* 1047 1
* 19191 1
+ 22294 22295
* 1076 5
* 19203 5
+ 22297 22298
= 22299 1
+ 21485 22295
+ 21527 22298
= 22302 21571
= 22298 1
* 19190 1
+ 22294 22305
* 19202 5
+ 22297 22307
= 22308 1
+ 21485 22305
+ 21527 22307
= 22311 21571
= 22307 1
* 19189 1
+ 22294 22314
* 19201 5
+ 22297 22316
= 22317 1
+ 21485 22314
+ 21527 22316
= 22320 21571
= 22316 1
* 19188 1
+ 22294 22323
* 19200 5
+ 22297 22325
= 22326 1
+ 21485 22323
+ 21527 22325
= 22329 21571
= 22325 1
* 19187 1
+ 22294 22332
* 19199 5
+ 22297 22334
= 22335 1
+ 21485 22332
+ 21527 22334
= 22338 21571
= 22334 1
* 19186 1
+ 22294 22341
* 19198 5
+ 22297 22343
= 22344 1
+ 21485 22341
+ 21527 22343
= 22347 21571
= 22343 1
* 18248 1
+ 22350 22350
* 18289 5
+ 22352 22352
= 22353 1
+ 21486 22350
+ 21528 22352
= 22356 21608
= 22352 1
* 1047 21485
* 1076 21527
= 22360 1
* 21485 1047
* 21527 1
* 5 11082
= 22363 22364
spec 86 1 3582
spec 85 1047 22366
spec 22365 1047 22367
* 22294 1047
* 22297 1076
= 22370 11083
spec 11084 1 11085
refl 22369
law 22373
subst 22371 22294 21485 22372 22374
= 1 22370
* 22297 1
* 1076 59
= 22377 22378
spec 11120 1 11121
spec 22379 1047 22380
subst 22376 22369 22359 22381 22374
subst 22361 22369 22362 22375 22382
subst 22361 22362 21486 22368 22383
* 1047 22294
* 1076 22297
= 22386 11082
refl 22385
law 22388
subst 22387 22294 21485 22372 22389
spec 19405 1 19406
subst 22358 22385 22359 22390 22391
subst 22358 22359 21486 22384 22392
refl 22355
law 22394
subst 22357 22350 21486 22393 22395
+ 1 22352
= 22353 22397
refl 22351
law 22399
subst 22398 22350 21486 22393 22400
subst 22354 22355 22068 22396 22401
spec 19421 1 19429
subst 22349 22351 22068 22402 22403
refl 22346
law 22405
subst 22348 22341 22068 22404 22406
+ 1 22343
= 22344 22408
refl 22342
law 22410
subst 22409 22294 21485 22372 22411
subst 22345 22346 22069 22407 22412
spec 19443 1 19451
subst 22340 22342 22069 22413 22414
refl 22337
law 22416
subst 22339 22332 22069 22415 22417
+ 1 22334
= 22335 22419
refl 22333
law 22421
subst 22420 22294 21485 22372 22422
subst 22336 22337 22070 22418 22423
spec 19465 1 19466
subst 22331 22333 22070 22424 22425
refl 22328
law 22427
subst 22330 22323 22070 22426 22428
+ 1 22325
= 22326 22430
refl 22324
law 22432
subst 22431 22294 21485 22372 22433
subst 22327 22328 22071 22429 22434
spec 19480 1 19481
subst 22322 22324 22071 22435 22436
refl 22319
law 22438
subst 22321 22314 22071 22437 22439
+ 1 22316
= 22317 22441
refl 22315
law 22443
subst 22442 22294 21485 22372 22444
subst 22318 22319 22072 22440 22445
spec 19495 1 19496
subst 22313 22315 22072 22446 22447
refl 22310
law 22449
subst 22312 22305 22072 22448 22450
+ 1 22307
= 22308 22452
refl 22306
law 22454
subst 22453 22294 21485 22372 22455
subst 22309 22310 22073 22451 22456
spec 19510 1 19511
subst 22304 22306 22073 22457 22458
refl 22301
law 22460
subst 22303 22295 22073 22459 22461
+ 1 22298
= 22299 22463
refl 22296
law 22465
subst 22464 22294 21485 22372 22466
subst 22300 22301 22074 22462 22467
spec 19525 1 19526
subst 22293 22296 22074 22468 22469
refl 22290
law 22471
subst 22292 22285 22074 22470 22472
+ 1 22287
= 22288 22474
spec 56 1 3582
refl 22286
law 22477
subst 22475 55 1 22476 22478
subst 22289 22290 22075 22473 22479
spec 19540 1 19541
subst 22284 22286 22075 22480 22481
refl 22281
law 22483
subst 22283 22276 22075 22482 22484
+ 1 22278
= 22279 22486
refl 22277
law 22488
subst 22487 55 1 22476 22489
subst 22280 22281 22076 22485 22490
spec 19555 1 19556
subst 22275 22277 22076 22491 22492
refl 22272
law 22494
subst 22274 22267 22076 22493 22495
+ 1 22269
= 22270 22497
refl 22268
law 22499
subst 22498 55 1 22476 22500
subst 22271 22272 22077 22496 22501
spec 19570 1 19571
subst 22266 22268 22077 22502 22503
refl 22263
law 22505
subst 22265 22258 22077 22504 22506
+ 1 22260
= 22261 22508
refl 22259
law 22510
subst 22509 55 1 22476 22511
subst 22262 22263 22078 22507 22512
spec 19585 1 19586
subst 22257 22259 22078 22513 22514
= 10741 64
refl 8054
law 22517
subst 22516 8053 19196 19995 22518
subst 22254 22255 22078 22515 22519
subst 22253 8054 22078 22520 21481
subst 22067 22247 22079 22252 22521
subst 22067 22079 21525 22246 22522
refl 10740
law 22524
subst 22066 10737 21525 22523 22525
subst 10746 22060 21526 22065 22526
subst 10746 21526 21512 22059 22527
subst 21513 10740 21512 22528 22525
+ 21486 20098
+ 21486 22530
+ 21485 22531
+ 21485 22532
+ 21485 22533
+ 21485 22534
+ 21485 22535
+ 21485 22536
+ 1 22537
+ 1 22538
+ 1 22539
+ 1 22540
+ 22541 10782
+ 21528 20113
+ 21528 22543
+ 21527 22544
+ 21527 22545
+ 21527 22546
+ 21527 22547
+ 21527 22548
+ 21527 22549
+ 5 22550
+ 5 22551
+ 5 22552
+ 5 22553
+ 22554 10795
= 22555 1
+ 22540 10782
+ 1 22557
+ 22553 10795
+ 5 22559
= 22560 8
= 22559 1
+ 22539 10782
+ 1 22563
+ 22552 10795
+ 5 22565
= 22566 8
= 22565 1
+ 22538 10782
+ 1 22569
+ 22551 10795
+ 5 22571
= 22572 8
= 22571 1
+ 22537 10782
+ 1 22575
+ 22550 10795
+ 5 22577
= 22578 8
= 22577 1
+ 22536 10782
+ 21485 22581
+ 22549 10795
+ 21527 22583
= 22584 21571
= 22583 1
+ 22535 10782
+ 21485 22587
+ 22548 10795
+ 21527 22589
= 22590 21571
= 22589 1
+ 22534 10782
+ 21485 22593
+ 22547 10795
+ 21527 22595
= 22596 21571
= 22595 1
+ 22533 10782
+ 21485 22599
+ 22546 10795
+ 21527 22601
= 22602 21571
= 22601 1
+ 22532 10782
+ 21485 22605
+ 22545 10795
+ 21527 22607
= 22608 21571
= 22607 1
+ 22531 10782
+ 21485 22611
+ 22544 10795
+ 21527 22613
= 22614 21571
= 22613 1
+ 22530 10782
+ 21486 22617
+ 22543 10795
+ 21528 22619
= 22620 21608
= 22619 1
+ 20098 10782
+ 21486 22623
+ 20113 10795
+ 21528 22625
= 22626 21608
= 22625 1
+ 20097 10782
+ 13955 22629
+ 20112 10795
+ 13996 22631
= 22632 14008
= 22631 1
+ 20096 10782
+ 13955 22635
+ 20111 10795
+ 13996 22637
= 22638 14008
= 22637 1
+ 20095 10782
+ 13955 22641
+ 20110 10795
+ 13996 22643
= 22644 14008
= 22643 1
+ 20094 10782
+ 13955 22647
+ 20109 10795
+ 13996 22649
= 22650 14008
= 22649 1
+ 20093 10782
+ 18247 22653
+ 20108 10795
+ 18288 22655
= 22656 18340
= 22655 1
+ 20092 10782
+ 18247 22659
+ 20107 10795
+ 18288 22661
= 22662 18340
= 22661 1
+ 20091 10782
+ 18247 22665
+ 20106 10795
+ 18288 22667
= 22668 18340
= 22667 1
+ 20090 10782
+ 18247 22671
+ 20105 10795
+ 18288 22673
= 22674 18340
= 22673 1
+ 20089 10782
+ 18247 22677
+ 20104 10795
+ 18288 22679
= 22680 18340
= 22679 1
+ 20088 10782
+ 18247 22683
+ 20103 10795
+ 18288 22685
= 22686 18340
= 22685 1
+ 20087 10782
+ 18250 22689
+ 20102 10795
+ 18291 22691
= 22692 18377
= 22691 1
+ 18271 10782
+ 18250 22695
+ 18295 10795
+ 18291 22697
= 22698 18377
= 22697 1
+ 10767 18253
+ 3846 22701
+ 10768 22702
+ 10794 18294
+ 3883 22704
+ 10784 22705
= 22706 1
+ 10768 22701
+ 3846 22708
+ 10784 22704
+ 3883 22710
= 22711 10809
spec 10815 18253 10823
refl 22709
law 22714
subst 22712 22708 21487 22713 22715
spec 10830 22701 10831
subst 22707 22709 21488 22716 22717
+ 18253 10782
+ 10768 22719
+ 18294 10795
+ 10784 22721
= 22722 10813
= 22721 1
+ 18253 10767
+ 3846 22725
+ 18294 10794
+ 3883 22727
= 22728 10809
+ 1 18294
= 18399 22730
spec 15 18253 3582
spec 22731 10767 22732
refl 22726
law 22734
subst 22729 22725 22701 22733 22735
+ 18294 10809
+ 3883 18399
= 22737 22738
* 794 1038
* 705 22740
+ 22741 8
+ 22741 1
+ 5 22743
= 22742 22744
all 22745
spec 34 18253 3582
spec 22746 3846 22747
spec 22739 10767 22748
subst 22724 22726 22702 22736 22749
refl 22720
law 22751
subst 22723 22719 22702 22750 22752
spec 18401 10782 18402
subst 22700 22720 22703 22753 22754
subst 22700 22703 21488 22718 22755
refl 22696
law 22757
subst 22699 22695 21488 22756 22758
+ 20102 1
+ 18291 18398
= 22760 22761
spec 18443 18271 18444
spec 22762 10782 22763
subst 22694 22696 21489 22759 22764
refl 22690
law 22766
subst 22693 22689 21489 22765 22767
+ 20103 1
+ 18291 22760
= 22769 22770
spec 18443 20087 18444
spec 22771 10782 22772
subst 22688 22690 21490 22768 22773
refl 22684
law 22775
subst 22687 22683 21490 22774 22776
+ 20104 1
+ 18288 22769
= 22778 22779
spec 18469 20088 18470
spec 22780 10782 22781
subst 22682 22684 21491 22777 22782
refl 22678
law 22784
subst 22681 22677 21491 22783 22785
+ 20105 1
+ 18288 22778
= 22787 22788
spec 18469 20089 18470
spec 22789 10782 22790
subst 22676 22678 21492 22786 22791
refl 22672
law 22793
subst 22675 22671 21492 22792 22794
+ 20106 1
+ 18288 22787
= 22796 22797
spec 18469 20090 18470
spec 22798 10782 22799
subst 22670 22672 21493 22795 22800
refl 22666
law 22802
subst 22669 22665 21493 22801 22803
+ 20107 1
+ 18288 22796
= 22805 22806
spec 18469 20091 18470
spec 22807 10782 22808
subst 22664 22666 21494 22804 22809
refl 22660
law 22811
subst 22663 22659 21494 22810 22812
+ 20108 1
+ 18288 22805
= 22814 22815
spec 18469 20092 18470
spec 22816 10782 22817
subst 22658 22660 21495 22813 22818
refl 22654
law 22820
subst 22657 22653 21495 22819 22821
+ 20109 1
+ 18288 22814
= 22823 22824
spec 18469 20093 18470
spec 22825 10782 22826
subst 22652 22654 21496 22822 22827
refl 22648
law 22829
subst 22651 22647 21496 22828 22830
+ 20110 1
+ 13996 22823
= 22832 22833
spec 15056 20094 15057
spec 22834 10782 22835
subst 22646 22648 21497 22831 22836
refl 22642
law 22838
subst 22645 22641 21497 22837 22839
+ 20111 1
+ 13996 22832
= 22841 22842
spec 15056 20095 15057
spec 22843 10782 22844
subst 22640 22642 21498 22840 22845
refl 22636
law 22847
subst 22639 22635 21498 22846 22848
+ 20112 1
+ 13996 22841
= 22850 22851
spec 15056 20096 15057
spec 22852 10782 22853
subst 22634 22636 21499 22849 22854
refl 22630
law 22856
subst 22633 22629 21499 22855 22857
+ 20113 1
+ 13996 22850
= 22859 22860
spec 15056 20097 15057
spec 22861 10782 22862
subst 22628 22630 21500 22858 22863
refl 22624
law 22865
subst 22627 22623 21500 22864 22866
+ 22543 1
+ 21528 22859
= 22868 22869
spec 21948 20098 21949
spec 22870 10782 22871
subst 22622 22624 21501 22867 22872
refl 22618
law 22874
subst 22621 22617 21501 22873 22875
+ 22544 1
+ 21528 22868
= 22877 22878
spec 21948 22530 21949
spec 22879 10782 22880
subst 22616 22618 21502 22876 22881
refl 22612
law 22883
subst 22615 22611 21502 22882 22884
+ 22545 1
+ 21527 22877
= 22886 22887
spec 21973 22531 21974
spec 22888 10782 22889
subst 22610 22612 21503 22885 22890
refl 22606
law 22892
subst 22609 22605 21503 22891 22893
+ 22546 1
+ 21527 22886
= 22895 22896
spec 21973 22532 21974
spec 22897 10782 22898
subst 22604 22606 21504 22894 22899
refl 22600
law 22901
subst 22603 22599 21504 22900 22902
+ 22547 1
+ 21527 22895
= 22904 22905
spec 21973 22533 21974
spec 22906 10782 22907
subst 22598 22600 21505 22903 22908
refl 22594
law 22910
subst 22597 22593 21505 22909 22911
+ 22548 1
+ 21527 22904
= 22913 22914
spec 21973 22534 21974
spec 22915 10782 22916
subst 22592 22594 21506 22912 22917
refl 22588
law 22919
subst 22591 22587 21506 22918 22920
+ 22549 1
+ 21527 22913
= 22922 22923
spec 21973 22535 21974
spec 22924 10782 22925
subst 22586 22588 21507 22921 22926
refl 22582
law 22928
subst 22585 22581 21507 22927 22929
+ 22550 1
+ 21527 22922
= 22931 22932
spec 21973 22536 21974
spec 22933 10782 22934
subst 22580 22582 21508 22930 22935
refl 22576
law 22937
subst 22579 22575 21508 22936 22938
+ 22551 1
+ 5 22931
= 22940 22941
spec 22 22537 22029
spec 22942 10782 22943
subst 22574 22576 21509 22939 22944
refl 22570
law 22946
subst 22573 22569 21509 22945 22947
+ 22552 1
+ 5 22940
= 22949 22950
spec 22 22538 22029
spec 22951 10782 22952
subst 22568 22570 21510 22948 22953
refl 22564
law 22955
subst 22567 22563 21510 22954 22956
+ 22553 1
+ 5 22949
= 22958 22959
spec 22 22539 22029
spec 22960 10782 22961
subst 22562 22564 21511 22957 22962
refl 22558
law 22964
subst 22561 22557 21511 22963 22965
+ 22554 1
+ 5 22958
= 22967 22968
spec 22 22540 22029
spec 22969 10782 22970
subst 22556 22558 21512 22966 22971
+ 22541 10697
+ 22554 10726
= 22974 22967
refl 22973
law 22976
subst 22975 10697 10782 11183 22977
= 10735 11187
= 10734 1
+ 21486 18866
+ 21486 22981
+ 21485 22982
+ 21485 22983
+ 21485 22984
+ 21485 22985
+ 21485 22986
+ 21485 22987
+ 1 22988
+ 1 22989
+ 1 22990
+ 1 22991
+ 22992 18271
+ 21528 18878
+ 21528 22994
+ 21527 22995
+ 21527 22996
+ 21527 22997
+ 21527 22998
+ 21527 22999
+ 21527 23000
+ 5 23001
+ 5 23002
+ 5 23003
+ 5 23004
+ 23005 18295
= 23006 1
+ 22991 18271
+ 1 23008
+ 23004 18295
+ 5 23010
= 23011 8
= 23010 1
+ 22990 18271
+ 1 23014
+ 23003 18295
+ 5 23016
= 23017 8
= 23016 1
+ 22989 18271
+ 1 23020
+ 23002 18295
+ 5 23022
= 23023 8
= 23022 1
+ 22988 18271
+ 1 23026
+ 23001 18295
+ 5 23028
= 23029 8
= 23028 1
+ 22987 18271
+ 21485 23032
+ 23000 18295
+ 21527 23034
= 23035 21571
= 23034 1
+ 22986 18271
+ 21485 23038
+ 22999 18295
+ 21527 23040
= 23041 21571
= 23040 1
+ 22985 18271
+ 21485 23044
+ 22998 18295
+ 21527 23046
= 23047 21571
= 23046 1
+ 22984 18271
+ 21485 23050
+ 22997 18295
+ 21527 23052
= 23053 21571
= 23052 1
+ 22983 18271
+ 21485 23056
+ 22996 18295
+ 21527 23058
= 23059 21571
= 23058 1
+ 22982 18271
+ 21485 23062
+ 22995 18295
+ 21527 23064
= 23065 21571
= 23064 1
+ 22981 18271
+ 21486 23068
+ 22994 18295
+ 21528 23070
= 23071 21608
= 23070 1
+ 21486 20816
+ 21528 20817
= 23075 21608
refl 23074
law 23077
subst 23076 20816 20098 20972 23078
+ 22994 1
+ 21528 20967
= 23080 23081
spec 21948 18866 21949
spec 23082 18271 23083
subst 23073 23074 22530 23079 23084
refl 23069
law 23086
subst 23072 23068 22530 23085 23087
+ 22995 1
+ 21528 23080
= 23089 23090
spec 21948 22981 21949
spec 23091 18271 23092
subst 23067 23069 22531 23088 23093
refl 23063
law 23095
subst 23066 23062 22531 23094 23096
+ 22996 1
+ 21527 23089
= 23098 23099
spec 21973 22982 21974
spec 23100 18271 23101
subst 23061 23063 22532 23097 23102
refl 23057
law 23104
subst 23060 23056 22532 23103 23105
+ 22997 1
+ 21527 23098
= 23107 23108
spec 21973 22983 21974
spec 23109 18271 23110
subst 23055 23057 22533 23106 23111
refl 23051
law 23113
subst 23054 23050 22533 23112 23114
+ 22998 1
+ 21527 23107
= 23116 23117
spec 21973 22984 21974
spec 23118 18271 23119
subst 23049 23051 22534 23115 23120
refl 23045
law 23122
subst 23048 23044 22534 23121 23123
+ 22999 1
+ 21527 23116
= 23125 23126
spec 21973 22985 21974
spec 23127 18271 23128
subst 23043 23045 22535 23124 23129
refl 23039
law 23131
subst 23042 23038 22535 23130 23132
+ 23000 1
+ 21527 23125
= 23134 23135
spec 21973 22986 21974
spec 23136 18271 23137
subst 23037 23039 22536 23133 23138
refl 23033
law 23140
subst 23036 23032 22536 23139 23141
+ 23001 1
+ 21527 23134
= 23143 23144
spec 21973 22987 21974
spec 23145 18271 23146
subst 23031 23033 22537 23142 23147
refl 23027
law 23149
subst 23030 23026 22537 23148 23150
+ 23002 1
+ 5 23143
= 23152 23153
spec 22 22988 22029
spec 23154 18271 23155
subst 23025 23027 22538 23151 23156
refl 23021
law 23158
subst 23024 23020 22538 23157 23159
+ 23003 1
+ 5 23152
= 23161 23162
spec 22 22989 22029
spec 23163 18271 23164
subst 23019 23021 22539 23160 23165
refl 23015
law 23167
subst 23018 23014 22539 23166 23168
+ 23004 1
+ 5 23161
= 23170 23171
spec 22 22990 22029
spec 23172 18271 23173
subst 23013 23015 22540 23169 23174
refl 23009
law 23176
subst 23012 23008 22540 23175 23177
+ 23005 1
+ 5 23170
= 23179 23180
spec 22 22991 22029
spec 23181 18271 23182
subst 23007 23009 22541 23178 23183
+ 22992 10691
+ 23005 10703
= 23186 23179
refl 23185
law 23188
subst 23187 10691 18271 18849 23189
= 10734 18853
= 10733 1
+ 1 13955
* 19196 23193
+ 5 13996
* 19208 23195
= 23196 1
+ 21486 18865
+ 21486 23198
+ 21485 23199
+ 21485 23200
+ 21485 23201
+ 21485 23202
+ 21485 23203
+ 21485 23204
+ 1 23205
+ 1 23206
+ 1 23207
+ 23193 23208
+ 21528 18877
+ 21528 23210
+ 21527 23211
+ 21527 23212
+ 21527 23213
+ 21527 23214
+ 21527 23215
+ 21527 23216
+ 5 23217
+ 5 23218
+ 5 23219
+ 23195 23220
= 23221 1
+ 13955 23208
+ 1 23223
+ 13996 23220
+ 5 23225
= 23226 8
= 23225 1
+ 13955 23207
+ 1 23229
+ 13996 23219
+ 5 23231
= 23232 8
= 23231 1
+ 13955 23206
+ 1 23235
+ 13996 23218
+ 5 23237
= 23238 8
= 23237 1
+ 13955 23205
+ 1 23241
+ 13996 23217
+ 5 23243
= 23244 8
= 23243 1
+ 13955 23204
+ 21485 23247
+ 13996 23216
+ 21527 23249
= 23250 21571
= 23249 1
+ 13955 23203
+ 21485 23253
+ 13996 23215
+ 21527 23255
= 23256 21571
= 23255 1
+ 13955 23202
+ 21485 23259
+ 13996 23214
+ 21527 23261
= 23262 21571
= 23261 1
+ 13955 23201
+ 21485 23265
+ 13996 23213
+ 21527 23267
= 23268 21571
= 23267 1
+ 13955 23200
+ 21485 23271
+ 13996 23212
+ 21527 23273
= 23274 21571
= 23273 1
+ 13955 23199
+ 21485 23277
+ 13996 23211
+ 21527 23279
= 23280 21571
= 23279 1
+ 13955 23198
+ 21486 23283
+ 13996 23210
+ 21528 23285
= 23286 21608
+ 13996 21608
+ 21528 14008
= 23288 23289
+ 3846 1
+ 5 23291
= 15054 23292
all 23293
spec 34 13955 3582
spec 23294 21486 23295
spec 23290 18865 23296
refl 23284
law 23298
subst 23287 23283 22981 23297 23299
spec 23290 23198 23296
subst 23282 23284 22982 23300 23301
refl 23278
law 23303
subst 23281 23277 22982 23302 23304
+ 13996 21571
+ 21527 14008
= 23306 23307
spec 23294 21485 23295
spec 23308 23199 23309
subst 23276 23278 22983 23305 23310
refl 23272
law 23312
subst 23275 23271 22983 23311 23313
spec 23308 23200 23309
subst 23270 23272 22984 23314 23315
refl 23266
law 23317
subst 23269 23265 22984 23316 23318
spec 23308 23201 23309
subst 23264 23266 22985 23319 23320
refl 23260
law 23322
subst 23263 23259 22985 23321 23323
spec 23308 23202 23309
subst 23258 23260 22986 23324 23325
refl 23254
law 23327
subst 23257 23253 22986 23326 23328
spec 23308 23203 23309
subst 23252 23254 22987 23329 23330
refl 23248
law 23332
subst 23251 23247 22987 23331 23333
spec 23308 23204 23309
subst 23246 23248 22988 23334 23335
refl 23242
law 23337
subst 23245 23241 22988 23336 23338
+ 13996 8
+ 5 14008
= 23340 23341
spec 23294 1 23295
spec 23342 23205 23343
subst 23240 23242 22989 23339 23344
refl 23236
law 23346
subst 23239 23235 22989 23345 23347
spec 23342 23206 23343
subst 23234 23236 22990 23348 23349
refl 23230
law 23351
subst 23233 23229 22990 23350 23352
spec 23342 23207 23343
subst 23228 23230 22991 23353 23354
refl 23224
law 23356
subst 23227 23223 22991 23355 23357
+ 23195 1
= 23359 23341
spec 22 13955 22029
spec 23360 23208 23361
subst 23222 23224 22992 23358 23362
* 51 23193
* 19195 23193
+ 23364 23365
* 51 23195
* 19207 23195
+ 23367 23368
= 23369 1
+ 23193 23365
+ 23195 23368
= 23372 23359
= 23368 1
+ 21486 18864
+ 21486 23375
+ 21485 23376
+ 21485 23377
+ 21485 23378
+ 21485 23379
+ 21485 23380
+ 21485 23381
+ 1 23382
+ 1 23383
+ 23193 23384
+ 21528 18876
+ 21528 23386
+ 21527 23387
+ 21527 23388
+ 21527 23389
+ 21527 23390
+ 21527 23391
+ 21527 23392
+ 5 23393
+ 5 23394
+ 23195 23395
= 23396 1
+ 13955 23384
+ 1 23398
+ 13996 23395
+ 5 23400
= 23401 8
= 23400 1
+ 13955 23383
+ 1 23404
+ 13996 23394
+ 5 23406
= 23407 8
= 23406 1
+ 13955 23382
+ 1 23410
+ 13996 23393
+ 5 23412
= 23413 8
= 23412 1
+ 13955 23381
+ 21485 23416
+ 13996 23392
+ 21527 23418
= 23419 21571
= 23418 1
+ 13955 23380
+ 21485 23422
+ 13996 23391
+ 21527 23424
= 23425 21571
= 23424 1
+ 13955 23379
+ 21485 23428
+ 13996 23390
+ 21527 23430
= 23431 21571
= 23430 1
+ 13955 23378
+ 21485 23434
+ 13996 23389
+ 21527 23436
= 23437 21571
= 23436 1
+ 13955 23377
+ 21485 23440
+ 13996 23388
+ 21527 23442
= 23443 21571
= 23442 1
+ 13955 23376
+ 21485 23446
+ 13996 23387
+ 21527 23448
= 23449 21571
= 23448 1
+ 13955 23375
+ 21486 23452
+ 13996 23386
+ 21528 23454
= 23455 21608
spec 23290 18864 23296
refl 23453
law 23458
subst 23456 23452 23198 23457 23459
spec 23290 23375 23296
subst 23451 23453 23199 23460 23461
refl 23447
law 23463
subst 23450 23446 23199 23462 23464
spec 23308 23376 23309
subst 23445 23447 23200 23465 23466
refl 23441
law 23468
subst 23444 23440 23200 23467 23469
spec 23308 23377 23309
subst 23439 23441 23201 23470 23471
refl 23435
law 23473
subst 23438 23434 23201 23472 23474
spec 23308 23378 23309
subst 23433 23435 23202 23475 23476
refl 23429
law 23478
subst 23432 23428 23202 23477 23479
spec 23308 23379 23309
subst 23427 23429 23203 23480 23481
refl 23423
law 23483
subst 23426 23422 23203 23482 23484
spec 23308 23380 23309
subst 23421 23423 23204 23485 23486
refl 23417
law 23488
subst 23420 23416 23204 23487 23489
spec 23308 23381 23309
subst 23415 23417 23205 23490 23491
refl 23411
law 23493
subst 23414 23410 23205 23492 23494
spec 23342 23382 23343
subst 23409 23411 23206 23495 23496
refl 23405
law 23498
subst 23408 23404 23206 23497 23499
spec 23342 23383 23343
subst 23403 23405 23207 23500 23501
refl 23399
law 23503
subst 23402 23398 23207 23502 23504
spec 23360 23384 23361
subst 23397 23399 23208 23505 23506
* 19194 23193
+ 23364 23508
* 19206 23195
+ 23367 23510
= 23511 1
+ 23193 23508
+ 23195 23510
= 23514 23359
= 23510 1
+ 21486 18863
+ 21486 23517
+ 21485 23518
+ 21485 23519
+ 21485 23520
+ 21485 23521
+ 21485 23522
+ 21485 23523
+ 1 23524
+ 23193 23525
+ 21528 18875
+ 21528 23527
+ 21527 23528
+ 21527 23529
+ 21527 23530
+ 21527 23531
+ 21527 23532
+ 21527 23533
+ 5 23534
+ 23195 23535
= 23536 1
+ 13955 23525
+ 1 23538
+ 13996 23535
+ 5 23540
= 23541 8
= 23540 1
+ 13955 23524
+ 1 23544
+ 13996 23534
+ 5 23546
= 23547 8
= 23546 1
+ 13955 23523
+ 21485 23550
+ 13996 23533
+ 21527 23552
= 23553 21571
= 23552 1
+ 13955 23522
+ 21485 23556
+ 13996 23532
+ 21527 23558
= 23559 21571
= 23558 1
+ 13955 23521
+ 21485 23562
+ 13996 23531
+ 21527 23564
= 23565 21571
= 23564 1
+ 13955 23520
+ 21485 23568
+ 13996 23530
+ 21527 23570
= 23571 21571
= 23570 1
+ 13955 23519
+ 21485 23574
+ 13996 23529
+ 21527 23576
= 23577 21571
= 23576 1
+ 13955 23518
+ 21485 23580
+ 13996 23528
+ 21527 23582
= 23583 21571
= 23582 1
+ 13955 23517
+ 21486 23586
+ 13996 23527
+ 21528 23588
= 23589 21608
spec 23290 18863 23296
refl 23587
law 23592
subst 23590 23586 23375 23591 23593
spec 23290 23517 23296
subst 23585 23587 23376 23594 23595
refl 23581
law 23597
subst 23584 23580 23376 23596 23598
spec 23308 23518 23309
subst 23579 23581 23377 23599 23600
refl 23575
law 23602
subst 23578 23574 23377 23601 23603
spec 23308 23519 23309
subst 23573 23575 23378 23604 23605
refl 23569
law 23607
subst 23572 23568 23378 23606 23608
spec 23308 23520 23309
subst 23567 23569 23379 23609 23610
refl 23563
law 23612
subst 23566 23562 23379 23611 23613
spec 23308 23521 23309
subst 23561 23563 23380 23614 23615
refl 23557
law 23617
subst 23560 23556 23380 23616 23618
spec 23308 23522 23309
subst 23555 23557 23381 23619 23620
refl 23551
law 23622
subst 23554 23550 23381 23621 23623
spec 23308 23523 23309
subst 23549 23551 23382 23624 23625
refl 23545
law 23627
subst 23548 23544 23382 23626 23628
spec 23342 23524 23343
subst 23543 23545 23383 23629 23630
refl 23539
law 23632
subst 23542 23538 23383 23631 23633
spec 23360 23525 23361
subst 23537 23539 23384 23634 23635
* 19193 23193
+ 23364 23637
* 19205 23195
+ 23367 23639
= 23640 1
+ 23193 23637
+ 23195 23639
= 23643 23359
= 23639 1
+ 21486 18862
+ 21486 23646
+ 21485 23647
+ 21485 23648
+ 21485 23649
+ 21485 23650
+ 21485 23651
+ 21485 23652
+ 23193 23653
+ 21528 18874
+ 21528 23655
+ 21527 23656
+ 21527 23657
+ 21527 23658
+ 21527 23659
+ 21527 23660
+ 21527 23661
+ 23195 23662
= 23663 1
+ 13955 23653
+ 1 23665
+ 13996 23662
+ 5 23667
= 23668 8
= 23667 1
+ 13955 23652
+ 21485 23671
+ 13996 23661
+ 21527 23673
= 23674 21571
= 23673 1
+ 13955 23651
+ 21485 23677
+ 13996 23660
+ 21527 23679
= 23680 21571
= 23679 1
+ 13955 23650
+ 21485 23683
+ 13996 23659
+ 21527 23685
= 23686 21571
= 23685 1
+ 13955 23649
+ 21485 23689
+ 13996 23658
+ 21527 23691
= 23692 21571
= 23691 1
+ 13955 23648
+ 21485 23695
+ 13996 23657
+ 21527 23697
= 23698 21571
= 23697 1
+ 13955 23647
+ 21485 23701
+ 13996 23656
+ 21527 23703
= 23704 21571
= 23703 1
+ 13955 23646
+ 21486 23707
+ 13996 23655
+ 21528 23709
= 23710 21608
spec 23290 18862 23296
refl 23708
law 23713
subst 23711 23707 23517 23712 23714
spec 23290 23646 23296
subst 23706 23708 23518 23715 23716
refl 23702
law 23718
subst 23705 23701 23518 23717 23719
spec 23308 23647 23309
subst 23700 23702 23519 23720 23721
refl 23696
law 23723
subst 23699 23695 23519 23722 23724
spec 23308 23648 23309
subst 23694 23696 23520 23725 23726
refl 23690
law 23728
subst 23693 23689 23520 23727 23729
spec 23308 23649 23309
subst 23688 23690 23521 23730 23731
refl 23684
law 23733
subst 23687 23683 23521 23732 23734
spec 23308 23650 23309
subst 23682 23684 23522 23735 23736
refl 23678
law 23738
subst 23681 23677 23522 23737 23739
spec 23308 23651 23309
subst 23676 23678 23523 23740 23741
refl 23672
law 23743
subst 23675 23671 23523 23742 23744
spec 23308 23652 23309
subst 23670 23672 23524 23745 23746
refl 23666
law 23748
subst 23669 23665 23524 23747 23749
spec 23360 23653 23361
subst 23664 23666 23525 23750 23751
* 19192 23193
+ 23364 23753
* 19204 23195
+ 23367 23755
= 23756 1
+ 23193 23753
+ 23195 23755
= 23759 23359
= 23755 1
+ 21485 18247
+ 21486 18861
+ 21486 23763
+ 21485 23764
+ 21485 23765
+ 21485 23766
+ 21485 23767
+ 21485 23768
+ 23762 23769
+ 21527 18288
+ 21528 18873
+ 21528 23772
+ 21527 23773
+ 21527 23774
+ 21527 23775
+ 21527 23776
+ 21527 23777
+ 23771 23778
= 23779 1
+ 18247 23769
+ 21485 23781
+ 18288 23778
+ 21527 23783
= 23784 21571
= 23783 1
+ 18247 23768
+ 21485 23787
+ 18288 23777
+ 21527 23789
= 23790 21571
= 23789 1
+ 18247 23767
+ 21485 23793
+ 18288 23776
+ 21527 23795
= 23796 21571
= 23795 1
+ 18247 23766
+ 21485 23799
+ 18288 23775
+ 21527 23801
= 23802 21571
= 23801 1
+ 18247 23765
+ 21485 23805
+ 18288 23774
+ 21527 23807
= 23808 21571
= 23807 1
+ 18247 23764
+ 21485 23811
+ 18288 23773
+ 21527 23813
= 23814 21571
= 23813 1
+ 18247 23763
+ 21486 23817
+ 18288 23772
+ 21528 23819
= 23820 21608
+ 18288 21608
+ 21528 18340
= 23822 23823
+ 18464 1
+ 5 23825
= 18467 23826
all 23827
spec 34 18247 3582
spec 23828 21486 23829
spec 23824 18861 23830
refl 23818
law 23832
subst 23821 23817 23646 23831 23833
spec 23824 23763 23830
subst 23816 23818 23647 23834 23835
refl 23812
law 23837
subst 23815 23811 23647 23836 23838
+ 18288 21571
+ 21527 18340
= 23840 23841
spec 23828 21485 23829
spec 23842 23764 23843
subst 23810 23812 23648 23839 23844
refl 23806
law 23846
subst 23809 23805 23648 23845 23847
spec 23842 23765 23843
subst 23804 23806 23649 23848 23849
refl 23800
law 23851
subst 23803 23799 23649 23850 23852
spec 23842 23766 23843
subst 23798 23800 23650 23853 23854
refl 23794
law 23856
subst 23797 23793 23650 23855 23857
spec 23842 23767 23843
subst 23792 23794 23651 23858 23859
refl 23788
law 23861
subst 23791 23787 23651 23860 23862
spec 23842 23768 23843
subst 23786 23788 23652 23863 23864
refl 23782
law 23866
subst 23785 23781 23652 23865 23867
+ 23771 1
= 23869 23841
spec 21973 18247 21974
spec 23870 23769 23871
subst 23780 23782 23653 23868 23872
* 1047 23193
* 19191 23193
+ 23874 23875
* 1076 23195
* 19203 23195
+ 23877 23878
= 23879 1
+ 23762 23875
+ 23771 23878
= 23882 23869
= 23878 1
+ 21486 18860
+ 21486 23885
+ 21485 23886
+ 21485 23887
+ 21485 23888
+ 21485 23889
+ 23762 23890
+ 21528 18872
+ 21528 23892
+ 21527 23893
+ 21527 23894
+ 21527 23895
+ 21527 23896
+ 23771 23897
= 23898 1
+ 18247 23890
+ 21485 23900
+ 18288 23897
+ 21527 23902
= 23903 21571
= 23902 1
+ 18247 23889
+ 21485 23906
+ 18288 23896
+ 21527 23908
= 23909 21571
= 23908 1
+ 18247 23888
+ 21485 23912
+ 18288 23895
+ 21527 23914
= 23915 21571
= 23914 1
+ 18247 23887
+ 21485 23918
+ 18288 23894
+ 21527 23920
= 23921 21571
= 23920 1
+ 18247 23886
+ 21485 23924
+ 18288 23893
+ 21527 23926
= 23927 21571
= 23926 1
+ 18247 23885
+ 21486 23930
+ 18288 23892
+ 21528 23932
= 23933 21608
spec 23824 18860 23830
refl 23931
law 23936
subst 23934 23930 23763 23935 23937
spec 23824 23885 23830
subst 23929 23931 23764 23938 23939
refl 23925
law 23941
subst 23928 23924 23764 23940 23942
spec 23842 23886 23843
subst 23923 23925 23765 23943 23944
refl 23919
law 23946
subst 23922 23918 23765 23945 23947
spec 23842 23887 23843
subst 23917 23919 23766 23948 23949
refl 23913
law 23951
subst 23916 23912 23766 23950 23952
spec 23842 23888 23843
subst 23911 23913 23767 23953 23954
refl 23907
law 23956
subst 23910 23906 23767 23955 23957
spec 23842 23889 23843
subst 23905 23907 23768 23958 23959
refl 23901
law 23961
subst 23904 23900 23768 23960 23962
spec 23870 23890 23871
subst 23899 23901 23769 23963 23964
* 19190 23193
+ 23874 23966
* 19202 23195
+ 23877 23968
= 23969 1
+ 23762 23966
+ 23771 23968
= 23972 23869
= 23968 1
+ 21486 18859
+ 21486 23975
+ 21485 23976
+ 21485 23977
+ 21485 23978
+ 23762 23979
+ 21528 18871
+ 21528 23981
+ 21527 23982
+ 21527 23983
+ 21527 23984
+ 23771 23985
= 23986 1
+ 18247 23979
+ 21485 23988
+ 18288 23985
+ 21527 23990
= 23991 21571
= 23990 1
+ 18247 23978
+ 21485 23994
+ 18288 23984
+ 21527 23996
= 23997 21571
= 23996 1
+ 18247 23977
+ 21485 24000
+ 18288 23983
+ 21527 24002
= 24003 21571
= 24002 1
+ 18247 23976
+ 21485 24006
+ 18288 23982
+ 21527 24008
= 24009 21571
= 24008 1
+ 18247 23975
+ 21486 24012
+ 18288 23981
+ 21528 24014
= 24015 21608
spec 23824 18859 23830
refl 24013
law 24018
subst 24016 24012 23885 24017 24019
spec 23824 23975 23830
subst 24011 24013 23886 24020 24021
refl 24007
law 24023
subst 24010 24006 23886 24022 24024
spec 23842 23976 23843
subst 24005 24007 23887 24025 24026
refl 24001
law 24028
subst 24004 24000 23887 24027 24029
spec 23842 23977 23843
subst 23999 24001 23888 24030 24031
refl 23995
law 24033
subst 23998 23994 23888 24032 24034
spec 23842 23978 23843
subst 23993 23995 23889 24035 24036
refl 23989
law 24038
subst 23992 23988 23889 24037 24039
spec 23870 23979 23871
subst 23987 23989 23890 24040 24041
* 19189 23193
+ 23874 24043
* 19201 23195
+ 23877 24045
= 24046 1
+ 23762 24043
+ 23771 24045
= 24049 23869
= 24045 1
+ 21486 18858
+ 21486 24052
+ 21485 24053
+ 21485 24054
+ 23762 24055
+ 21528 18870
+ 21528 24057
+ 21527 24058
+ 21527 24059
+ 23771 24060
= 24061 1
+ 18247 24055
+ 21485 24063
+ 18288 24060
+ 21527 24065
= 24066 21571
= 24065 1
+ 18247 24054
+ 21485 24069
+ 18288 24059
+ 21527 24071
= 24072 21571
= 24071 1
+ 18247 24053
+ 21485 24075
+ 18288 24058
+ 21527 24077
= 24078 21571
= 24077 1
+ 18247 24052
+ 21486 24081
+ 18288 24057
+ 21528 24083
= 24084 21608
spec 23824 18858 23830
refl 24082
law 24087
subst 24085 24081 23975 24086 24088
spec 23824 24052 23830
subst 24080 24082 23976 24089 24090
refl 24076
law 24092
subst 24079 24075 23976 24091 24093
spec 23842 24053 23843
subst 24074 24076 23977 24094 24095
refl 24070
law 24097
subst 24073 24069 23977 24096 24098
spec 23842 24054 23843
subst 24068 24070 23978 24099 24100
refl 24064
law 24102
subst 24067 24063 23978 24101 24103
spec 23870 24055 23871
subst 24062 24064 23979 24104 24105
* 19188 23193
+ 23874 24107
* 19200 23195
+ 23877 24109
= 24110 1
+ 23762 24107
+ 23771 24109
= 24113 23869
= 24109 1
+ 21486 18857
+ 21486 24116
+ 21485 24117
+ 23762 24118
+ 21528 18869
+ 21528 24120
+ 21527 24121
+ 23771 24122
= 24123 1
+ 18247 24118
+ 21485 24125
+ 18288 24122
+ 21527 24127
= 24128 21571
= 24127 1
+ 18247 24117
+ 21485 24131
+ 18288 24121
+ 21527 24133
= 24134 21571
= 24133 1
+ 18247 24116
+ 21486 24137
+ 18288 24120
+ 21528 24139
= 24140 21608
spec 23824 18857 23830
refl 24138
law 24143
subst 24141 24137 24052 24142 24144
spec 23824 24116 23830
subst 24136 24138 24053 24145 24146
refl 24132
law 24148
subst 24135 24131 24053 24147 24149
spec 23842 24117 23843
subst 24130 24132 24054 24150 24151
refl 24126
law 24153
subst 24129 24125 24054 24152 24154
spec 23870 24118 23871
subst 24124 24126 24055 24155 24156
* 19187 23193
+ 23874 24158
* 19199 23195
+ 23877 24160
= 24161 1
+ 23762 24158
+ 23771 24160
= 24164 23869
= 24160 1
+ 21486 18856
+ 21486 24167
+ 23762 24168
+ 21528 18868
+ 21528 24170
+ 23771 24171
= 24172 1
+ 18247 24168
+ 21485 24174
+ 18288 24171
+ 21527 24176
= 24177 21571
= 24176 1
+ 18247 24167
+ 21486 24180
+ 18288 24170
+ 21528 24182
= 24183 21608
spec 23824 18856 23830
refl 24181
law 24186
subst 24184 24180 24116 24185 24187
spec 23824 24167 23830
subst 24179 24181 24117 24188 24189
refl 24175
law 24191
subst 24178 24174 24117 24190 24192
spec 23870 24168 23871
subst 24173 24175 24118 24193 24194
* 19186 23193
+ 23874 24196
* 19198 23195
+ 23877 24198
= 24199 1
+ 23762 24196
+ 23771 24198
= 24202 23869
= 24198 1
+ 21486 18250
+ 24205 24205
+ 21528 18291
+ 24207 24207
= 24208 1
+ 18250 24205
+ 21486 24210
+ 18291 24207
+ 21528 24212
= 24213 21608
+ 18291 21608
+ 21528 18377
= 24215 24216
+ 18438 1
+ 5 24218
= 18441 24219
all 24220
spec 34 18250 3582
spec 24221 21486 24222
spec 24217 18250 24223
refl 24211
law 24225
subst 24214 24210 24167 24224 24226
+ 24207 1
= 24228 24216
spec 21948 18250 21949
spec 24229 24205 24230
subst 24209 24211 24168 24227 24231
* 18248 23193
+ 24233 24233
* 18289 23195
+ 24235 24235
= 24236 1
+ 24205 24233
+ 24207 24235
= 24239 24228
= 24235 1
+ 22350 19303
+ 22352 19305
= 24243 1
+ 21486 19303
+ 21528 19305
= 24246 21608
refl 24245
law 24248
subst 24247 19303 18250 19409 24249
= 24243 19413
refl 24242
law 24252
subst 24251 22350 21486 22393 24253
subst 24244 24245 24205 24250 24254
* 18289 8
+ 22352 19403
= 24256 24257
* 18436 8
* 18436 5
+ 24260 19424
= 24259 24261
all 24262
spec 74 18248 3582
spec 24263 1 24264
spec 24258 13955 24265
subst 24241 24242 24205 24255 24266
refl 24238
law 24268
subst 24240 24233 24205 24267 24269
+ 1 24235
= 24236 24271
refl 24234
law 24273
subst 24272 24233 24205 24267 24274
subst 24237 24238 24206 24270 24275
spec 19421 23193 19429
subst 24204 24234 24206 24276 24277
subst 24204 24206 24168 24232 24278
refl 24201
law 24280
subst 24203 24196 24168 24279 24281
+ 1 24198
= 24199 24283
= 23877 1
+ 22294 19247
+ 22297 19250
= 24287 1
+ 21485 19247
+ 21527 19250
= 24290 21571
refl 24289
law 24292
subst 24291 19247 18247 19399 24293
+ 1 19250
= 24287 24295
refl 24286
law 24297
subst 24296 22294 21485 22372 24298
subst 24288 24289 23762 24294 24299
* 1076 8
+ 22297 11082
= 24301 24302
spec 19794 1 19795
spec 24303 13955 24304
subst 24285 24286 23762 24300 24305
refl 24197
law 24307
subst 24284 23874 23762 24306 24308
subst 24200 24201 24169 24282 24309
spec 19443 23193 19451
subst 24166 24197 24169 24310 24311
subst 24166 24169 24118 24195 24312
refl 24163
law 24314
subst 24165 24158 24118 24313 24315
+ 1 24160
= 24161 24317
refl 24159
law 24319
subst 24318 23874 23762 24306 24320
subst 24162 24163 24119 24316 24321
spec 19465 23193 19466
subst 24115 24159 24119 24322 24323
subst 24115 24119 24055 24157 24324
refl 24112
law 24326
subst 24114 24107 24055 24325 24327
+ 1 24109
= 24110 24329
refl 24108
law 24331
subst 24330 23874 23762 24306 24332
subst 24111 24112 24056 24328 24333
spec 19480 23193 19481
subst 24051 24108 24056 24334 24335
subst 24051 24056 23979 24106 24336
refl 24048
law 24338
subst 24050 24043 23979 24337 24339
+ 1 24045
= 24046 24341
refl 24044
law 24343
subst 24342 23874 23762 24306 24344
subst 24047 24048 23980 24340 24345
spec 19495 23193 19496
subst 23974 24044 23980 24346 24347
subst 23974 23980 23890 24042 24348
refl 23971
law 24350
subst 23973 23966 23890 24349 24351
+ 1 23968
= 23969 24353
refl 23967
law 24355
subst 24354 23874 23762 24306 24356
subst 23970 23971 23891 24352 24357
spec 19510 23193 19511
subst 23884 23967 23891 24358 24359
subst 23884 23891 23769 23965 24360
refl 23881
law 24362
subst 23883 23875 23769 24361 24363
+ 1 23878
= 23879 24365
refl 23876
law 24367
subst 24366 23874 23762 24306 24368
subst 23880 23881 23770 24364 24369
spec 19525 23193 19526
subst 23761 23876 23770 24370 24371
subst 23761 23770 23653 23873 24372
refl 23758
law 24374
subst 23760 23753 23653 24373 24375
+ 1 23755
= 23756 24377
= 23367 1
+ 55 13999
+ 734 14002
= 24381 1
+ 1 13999
+ 5 14002
= 24384 8
refl 24383
law 24386
subst 24385 13999 13955 14404 24387
+ 1 14002
= 24381 24389
refl 24380
law 24391
subst 24390 55 1 22476 24392
subst 24382 24383 23193 24388 24393
spec 7139 1 7140
spec 7138 13955 24395
subst 24379 24380 23193 24394 24396
refl 23754
law 24398
subst 24378 23364 23193 24397 24399
subst 23757 23758 23654 24376 24400
spec 19540 23193 19541
subst 23645 23754 23654 24401 24402
subst 23645 23654 23525 23752 24403
refl 23642
law 24405
subst 23644 23637 23525 24404 24406
+ 1 23639
= 23640 24408
refl 23638
law 24410
subst 24409 23364 23193 24397 24411
subst 23641 23642 23526 24407 24412
spec 19555 23193 19556
subst 23516 23638 23526 24413 24414
subst 23516 23526 23384 23636 24415
refl 23513
law 24417
subst 23515 23508 23384 24416 24418
+ 1 23510
= 23511 24420
refl 23509
law 24422
subst 24421 23364 23193 24397 24423
subst 23512 23513 23385 24419 24424
spec 19570 23193 19571
subst 23374 23509 23385 24425 24426
subst 23374 23385 23208 23507 24427
refl 23371
law 24429
subst 23373 23365 23208 24428 24430
+ 1 23368
= 23369 24432
refl 23366
law 24434
subst 24433 23364 23193 24397 24435
subst 23370 23371 23209 24431 24436
spec 19585 23193 19586
subst 23197 23366 23209 24437 24438
subst 23197 23209 22992 23363 24439
* 19196 10729
* 19208 2871
= 24442 19583
= 2871 8
refl 10729
law 24445
subst 24444 69 13955 14435 24446
refl 24441
law 24448
subst 24443 10729 23193 24447 24449
* 1 2871
= 10733 24451
refl 10730
law 24453
subst 24452 8053 19196 19995 24454
subst 23192 24441 23194 24450 24455
subst 23192 23194 22992 24440 24456
refl 10731
law 24458
subst 23191 10730 22992 24457 24459
subst 22980 23185 22993 23190 24460
subst 22980 22993 22541 23184 24461
refl 10732
law 24463
subst 22979 10731 22541 24462 24464
subst 10736 22973 22542 22978 24465
subst 10736 22542 21512 22972 24466
subst 10736 21512 10740 22529 24467
subst 10736 10740 10699 21484 24468
+ 8119 10703
+ 24470 10726
= 24471 10735
= 2873 5645
imp 24473 89
all 24474
imp 24475 89
+ 5650 2871
= 1047 24477
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
imp 24476 24482
imp 24483 89
= 4610 5645
imp 24485 89
all 24486
imp 24487 89
+ 5650 527
= 1047 24489
imp 24490 89
all 24491
imp 24492 89
imp 24493 89
imp 24488 24494
imp 24495 89
* 1882 1047
s 24497
= 1023 24498
imp 24499 89
all 24500
imp 24501 89
* 1 24498
+ 24503 534
= 1076 24504
imp 24505 89
all 24506
imp 24507 89
imp 24508 89
imp 24502 24509
imp 24510 89
= 7 24498
imp 24512 89
all 24513
imp 24514 89
+ 24503 5
= 1076 24516
imp 24517 89
all 24518
imp 24519 89
imp 24520 89
imp 24515 24521
imp 24522 89
= 527 1
imp 24523 24524
imp 24511 24525
* 7966 1076
s 24527
= 169 24528
imp 24529 89
all 24530
imp 24531 89
* 1 24528
+ 24533 17
= 1038 24534
imp 24535 89
all 24536
imp 24537 89
imp 24538 89
imp 24532 24539
imp 24540 89
= 7 24528
imp 24542 89
all 24543
imp 24544 89
+ 24533 5
= 1038 24546
imp 24547 89
all 24548
imp 24549 89
imp 24550 89
imp 24545 24551
imp 24552 89
imp 24553 104
imp 24541 24554
all 24555
= 7 6226
imp 24557 89
all 24558
imp 24559 89
+ 6231 5
= 5226 24561
imp 24562 89
all 24563
imp 24564 89
imp 24565 89
imp 24560 24566
imp 24567 89
imp 24568 104
imp 6239 24569
all 24570
all 24571
= 5510 477
imp 24573 89
all 24574
imp 24575 89
imp 24576 89
imp 475 24577
imp 24578 89
= 5510 632
imp 24580 89
all 24581
imp 24582 89
imp 24583 89
imp 631 24584
imp 24585 89
imp 24586 104
imp 24579 24587
all 24588
all 24589
all 24590
spec 645 1084 3582
spec 24591 1179 24592
spec 24572 1187 24593
spec 24556 379 24594
spec 24526 10729 24595
mp 24496 24596 3582
= 12202 1047
+ 5 3454
s 24599
+ 24600 1
= 24601 24498
imp 24602 89
all 24603
imp 24604 89
+ 24503 24599
= 1076 24606
imp 24607 89
all 24608
imp 24609 89
imp 24610 89
imp 24605 24611
imp 24612 89
imp 21082 24613
imp 12406 24614
imp 11933 24615
imp 12208 24616
imp 11918 24617
+ 5 3703
s 24619
+ 24620 1
= 24621 24528
imp 24622 89
all 24623
imp 24624 89
+ 24533 24619
= 1038 24626
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
imp 24625 24631
imp 24632 89
imp 21130 24633
imp 17124 24634
imp 15739 24635
imp 12483 24636
imp 12048 24637
all 24638
= 12485 5226
= 680 15750
imp 24641 89
all 24642
imp 24643 89
+ 15755 112
= 5675 24645
imp 24646 89
all 24647
imp 24648 89
imp 24649 89
imp 24644 24650
imp 24651 89
* 5803 1038
s 24653
= 2873 24654
imp 24655 89
all 24656
imp 24657 89
* 1 24654
+ 24659 2871
= 5226 24660
imp 24661 89
all 24662
imp 24663 89
imp 24664 89
imp 24658 24665
imp 24666 89
imp 21293 24667
imp 12450 24668
imp 24652 24669
imp 24640 24670
imp 15748 24671
all 24672
all 24673
= 11154 5595
imp 24675 89
all 24676
imp 24677 89
= 11799 5510
* 5916 5675
s 24680
= 680 24681
imp 24682 89
all 24683
imp 24684 89
* 1 24681
+ 24686 112
= 6606 24687
imp 24688 89
all 24689
imp 24690 89
imp 24691 89
imp 24685 24692
imp 24693 89
* 5953 5226
s 24695
= 2873 24696
imp 24697 89
all 24698
imp 24699 89
* 1 24696
+ 24701 2871
= 5510 24702
imp 24703 89
all 24704
imp 24705 89
imp 24706 89
imp 24700 24707
imp 24708 89
imp 21431 24709
imp 6630 24710
imp 24694 24711
imp 24679 24712
imp 24678 24713
all 24714
all 24715
all 24716
= 2820 5675
imp 24718 89
all 24719
imp 24720 89
= 1618 5595
* 578 6606
s 24723
= 680 24724
imp 24725 89
all 24726
imp 24727 89
* 1 24724
+ 24729 112
= 6660 24730
imp 24731 89
all 24732
imp 24733 89
imp 24734 89
imp 24728 24735
imp 24736 89
* 576 6606
s 24738
= 169 24739
imp 24740 89
all 24741
imp 24742 89
* 1 24739
+ 24744 17
= 6660 24745
imp 24746 89
all 24747
imp 24748 89
imp 24749 89
imp 24743 24750
imp 24751 89
= 7 5590
imp 24753 89
all 24754
imp 24755 89
+ 5596 5
= 5595 24757
imp 24758 89
all 24759
imp 24760 89
imp 24761 89
imp 24756 24762
imp 24763 89
* 1867 5510
s 24765
= 2873 24766
imp 24767 89
all 24768
imp 24769 89
* 1 24766
+ 24771 2871
= 5595 24772
imp 24773 89
all 24774
imp 24775 89
imp 24776 89
imp 24770 24777
imp 24778 89
imp 24764 24779
imp 24752 24780
imp 24737 24781
imp 24722 24782
imp 24721 24783
all 24784
all 24785
all 24786
all 24787
spec 24788 794 3582
spec 24717 705 24789
spec 24674 17 24790
spec 24639 5 24791
spec 24618 1 24792
mp 11914 24793 12299
mp 24598 24794 12290
mp 11910 24795 3582
mp 17079 24796 3582
mp 10655 24797 3582
mp 24484 24597 24798
subst 5281 379 10729 24799 5283
subst 24472 10729 379 24800 24464
subst 10728 10732 10699 24469 24801
mp 10700 10725 24802
mp 10696 3582 24803
intro 24804
gen 24805
mp 10657 10689 24806
intro 24807
dne 24808
mp 10640 3582 24809
intro 24810
gen 24811
mp 10601 10633 24812
intro 24813
dne 24814
mp 10584 3582 24815
intro 24816
gen 24817
mp 10546 10578 24818
intro 24819
dne 24820
mp 10529 3582 24821
intro 24822
gen 24823
mp 10522 10523 24824
intro 24825
dne 24826
mp 10414 3582 24827
intro 24828
gen 24829
mp 10407 10408 24830
intro 24831
dne 24832
intro 24833
intro 24834
intro 24835
intro 24836
gen 24837
gen 24838
gen 24839
gen 24840
intro 24841
intro 24842
gen 24843
mp 9614 10334 24844
intro 24845
intro 24846
intro 24847
intro 24848
gen 24849
gen 24850
gen 24851
gen 24852
gen 24853
gen 24854
mp 3099 9561 24855
intro 24856
* 168 2697
* 2116 24858
s 18
* 732 24860
s 24860
* 24861 24862
+ 24859 24863
* 2625 6
* 24860 24865
+ 24864 24866
= 24867 1
* 2559 2672
+ 24869 2679
* 9 2669
+ 24870 24871
* 732 24872
* 168 2668
* 2116 24874
* 24860 24862
+ 24875 24876
* 2624 6
* 24860 24878
+ 24877 24879
* 732 24880
= 24881 1
* 2701 2669
* 9 2672
+ 24883 24884
* 732 24885
* 732 168
* 24887 24865
* 24860 24858
+ 24888 24889
= 1 24890
+ 1 24889
* 24887 24878
* 24860 24874
+ 24893 24894
* 732 24895
= 24892 24896
* 732 24883
= 1 24888
* 24887 1
* 732 24893
= 24900 24901
= 1 24865
= 24865 1
refl 2683
law 24905
+ 5 5
+ 5 24907
+ 5 24908
+ 64 24909
+ 64 24910
+ 64 24911
+ 64 24912
+ 1 24913
+ 1 24914
+ 51 24915
+ 51 24916
* 732 24878
= 1 24918
= 24918 1
+ 64 24907
+ 64 24921
+ 1 24922
+ 51 24923
* 7070 24924
+ 17 17
+ 13955 24926
+ 13955 24927
+ 5 24928
+ 51 24929
* 7070 24930
= 24931 1
+ 24924 24924
+ 24930 24930
= 24934 1
+ 24923 24924
+ 51 24936
+ 24929 24930
+ 51 24938
= 24939 231
= 24938 1
+ 51 24914
+ 1 24942
+ 5 231
= 24944 7101
spec 34 1 3582
spec 33 51 24946
spec 24945 24914 24947
+ 24922 24924
+ 1 24949
+ 24928 24930
+ 5 24951
= 24952 8
= 24951 1
+ 1 24912
+ 51 24955
+ 64 24956
+ 17 24926
+ 17 24958
+ 13955 24959
+ 13955 24960
+ 13955 24961
+ 5 24962
+ 51 24963
+ 13955 24964
= 24965 1
+ 64 24955
+ 51 24967
+ 13955 24963
+ 51 24969
= 24970 231
+ 13955 8
+ 13955 1
+ 5 24973
= 24972 24974
all 23342
spec 34 64 3582
spec 24976 1 24977
spec 24975 24912 24978
refl 24968
law 24980
subst 24971 24967 24914 24979 24981
+ 13955 231
+ 51 24973
= 24983 24984
spec 24976 51 24977
spec 24985 24955 24986
subst 24966 24968 24942 24982 24987
+ 24921 24924
+ 64 24989
+ 24927 24930
+ 13955 24991
= 24992 24973
= 24991 1
+ 1 24911
+ 51 24995
+ 64 24996
+ 5 24961
+ 51 24998
+ 13955 24999
= 25000 1
+ 64 24995
+ 51 25002
+ 13955 24998
+ 51 25004
= 25005 231
spec 24975 24911 24978
refl 25003
law 25008
subst 25006 25002 24955 25007 25009
spec 24985 24995 24986
subst 25001 25003 24956 25010 25011
+ 24907 24924
+ 64 25013
+ 24926 24930
+ 13955 25015
= 25016 24973
= 25015 1
+ 64 24908
+ 64 25019
+ 1 25020
+ 51 25021
+ 5 25022
+ 13955 24958
+ 13955 25024
+ 5 25025
+ 51 25026
+ 17 25027
= 25028 1
+ 5 25021
+ 51 25030
+ 17 25026
+ 51 25032
= 25033 231
= 25032 1
+ 5 25020
+ 1 25036
+ 17 25025
+ 5 25038
= 25039 8
= 25038 1
+ 5 25019
+ 64 25042
+ 17 25024
+ 13955 25044
= 25045 24973
+ 17 24973
+ 13955 25
= 25047 25048
+ 112 8
+ 5 113
= 25050 25051
all 25052
spec 34 5 3582
spec 25053 64 25054
spec 25049 24908 25055
refl 25043
law 25057
subst 25046 25042 24910 25056 25058
spec 25049 25019 25055
subst 25041 25043 24911 25059 25060
refl 25037
law 25062
subst 25040 25036 24911 25061 25063
spec 25053 1 25054
spec 32 25020 25065
subst 25035 25037 24995 25064 25066
refl 25031
law 25068
subst 25034 25030 24995 25067 25069
+ 17 231
+ 51 25
= 25071 25072
spec 25053 51 25054
spec 25073 25021 25074
subst 25029 25031 24996 25070 25075
+ 5 24924
+ 5 25077
+ 17 24930
+ 17 25079
= 25080 25
= 25079 1
+ 5 24923
+ 51 25083
+ 17 24929
+ 51 25085
= 25086 231
= 25085 1
+ 5 24922
+ 1 25089
+ 17 24928
+ 5 25091
= 25092 8
= 25091 1
+ 5 24921
+ 64 25095
+ 17 24927
+ 13955 25097
= 25098 24973
spec 25049 24907 25055
refl 25096
law 25101
subst 25099 25095 25019 25100 25102
spec 25049 24921 25055
subst 25094 25096 25020 25103 25104
refl 25090
law 25106
subst 25093 25089 25020 25105 25107
spec 32 24922 25065
subst 25088 25090 25021 25108 25109
refl 25084
law 25111
subst 25087 25083 25021 25110 25112
spec 25073 24923 25074
subst 25082 25084 25022 25113 25114
refl 25078
law 25116
subst 25081 25077 25022 25115 25117
+ 24926 1
+ 17 25
= 25119 25120
= 159 25050
all 25122
spec 23 5 3582
spec 25123 5 25124
spec 25121 24924 25125
subst 25018 25078 25023 25118 25126
subst 25018 25023 24996 25076 25127
refl 25014
law 25129
subst 25017 25013 24996 25128 25130
+ 24927 1
+ 13955 25119
= 25132 25133
+ 13996 5
+ 25135 1
= 25136 23340
all 25137
spec 23 64 3582
spec 25138 24907 25139
spec 25134 24924 25140
subst 24994 25014 24997 25131 25141
subst 24994 24997 24956 25012 25142
refl 24990
law 25144
subst 24993 24989 24956 25143 25145
+ 24928 1
+ 13955 25132
= 25147 25148
spec 25138 24921 25139
spec 25149 24924 25150
subst 24954 24990 24957 25146 25151
subst 24954 24957 24942 24988 25152
refl 24950
law 25154
subst 24953 24949 24942 25153 25155
+ 24929 1
+ 5 25147
= 25157 25158
spec 22 24922 22029
spec 25159 24924 25160
subst 24941 24950 24943 25156 25161
subst 24941 24943 24916 24948 25162
refl 24937
law 25164
subst 24940 24936 24916 25163 25165
+ 24930 1
+ 51 25157
= 25167 25168
spec 7103 24923 7104
spec 25169 24924 25170
subst 24935 24937 24917 25166 25171
* 51 24924
+ 25173 25173
* 51 24930
+ 25175 25175
= 25176 1
+ 24924 25173
+ 24930 25175
= 25179 25167
= 25175 1
* 51 24923
+ 4933 25182
* 51 24929
+ 4933 25184
= 25185 1
+ 51 25182
+ 51 25184
= 25188 231
= 25184 1
* 51 24922
+ 55 25191
* 51 24928
+ 734 25193
= 25194 1
+ 1 25191
+ 5 25193
= 25197 8
= 25193 1
* 51 64
* 51 24921
+ 25200 25201
* 51 24927
+ 13999 25203
= 25204 1
+ 64 25201
+ 13955 25203
= 25207 24973
= 25203 1
* 51 24907
+ 25200 25210
* 51 24926
+ 13999 25212
= 25213 1
+ 64 25210
+ 13955 25212
= 25216 24973
= 25212 1
+ 734 734
+ 2805 2805
= 25220 1
+ 5 734
+ 17 2805
= 25223 25
refl 25222
law 25225
subst 25224 734 5 3719 25226
+ 1 2805
= 25220 25228
refl 25219
law 25230
subst 25229 734 5 3719 25231
subst 25221 25222 24907 25227 25232
* 51 25
+ 2805 55
= 25234 25235
spec 7139 5 7140
spec 25236 5 25237
subst 25218 25219 24907 25233 25238
refl 25215
law 25240
subst 25217 25210 24907 25239 25241
+ 1 25212
= 25213 25243
spec 56 64 3582
refl 25211
law 25246
subst 25244 25200 64 25245 25247
subst 25214 25215 24921 25242 25248
* 51 24973
+ 13999 55
= 25250 25251
spec 7139 64 7140
spec 25252 24907 25253
subst 25209 25211 24921 25249 25254
refl 25206
law 25256
subst 25208 25201 24921 25255 25257
+ 1 25203
= 25204 25259
refl 25202
law 25261
subst 25260 25200 64 25245 25262
subst 25205 25206 24922 25258 25263
spec 25252 24921 25253
subst 25199 25202 24922 25264 25265
refl 25196
law 25267
subst 25198 25191 24922 25266 25268
+ 1 25193
= 25194 25270
refl 25192
law 25272
subst 25271 55 1 22476 25273
subst 25195 25196 24923 25269 25274
spec 7138 24922 24395
subst 25190 25192 24923 25275 25276
refl 25187
law 25278
subst 25189 25182 24923 25277 25279
+ 1 25184
= 25185 25281
refl 25183
law 25283
subst 25282 4933 51 5010 25284
subst 25186 25187 24924 25280 25285
spec 7135 24923 7141
subst 25181 25183 24924 25286 25287
refl 25178
law 25289
subst 25180 25173 24924 25288 25290
+ 1 25175
= 25176 25292
refl 25174
law 25294
subst 25293 25173 24924 25288 25295
subst 25177 25178 24933 25291 25296
spec 7155 24924 7156
subst 24932 25174 24933 25297 25298
subst 24932 24933 24917 25172 25299
* 7070 2669
* 7070 24878
= 25302 7153
= 24878 1
+ 51 24907
* 25305 231
+ 51 24926
* 25307 3727
= 25308 1
+ 231 24922
spec 7103 1 7104
spec 7102 24922 25311
* 24907 231
+ 7133 25313
* 51 3727
* 24926 3727
+ 25315 25316
= 25317 1
+ 231 25313
+ 3727 25316
= 25320 7100
= 25316 1
+ 64 5
+ 25323 25323
+ 13955 17
+ 25325 25325
= 25326 1
+ 5 25323
+ 64 25328
+ 17 25325
+ 13955 25330
= 25331 24973
spec 25049 5 25055
refl 25329
law 25334
subst 25332 25328 24921 25333 25335
+ 25325 1
= 25337 25048
spec 25138 5 25139
spec 25338 25323 25339
subst 25327 25329 24922 25336 25340
* 5 231
+ 25342 25342
* 17 3727
+ 25344 25344
= 25345 1
+ 25323 25342
+ 25325 25344
= 25348 25337
= 25344 1
+ 5 64
= 25 42
spec 15 5 3582
spec 25352 64 25353
+ 3645 59
+ 3647 69
= 25356 1
+ 5 59
+ 17 69
= 25359 25
= 70 2658
spec 66 5 3582
spec 25361 1 25362
refl 25358
law 25364
subst 25360 59 64 25363 25365
= 25356 10729
refl 25355
law 25368
subst 25367 3645 5 3652 25369
subst 25357 25358 25351 25366 25370
spec 3658 1 3664
subst 25350 25355 25351 25371 25372
subst 25350 25351 25323 25354 25373
refl 25347
law 25375
subst 25349 25342 25323 25374 25376
+ 1 25344
= 25345 25378
refl 25343
law 25380
subst 25379 25342 25323 25374 25381
subst 25346 25347 25324 25377 25382
* 24926 1
+ 70 70
= 25384 25385
* 135 1
+ 253 59
= 25387 25388
all 25389
spec 80 5 3582
spec 25390 5 25391
spec 25386 231 25392
subst 25322 25343 25324 25383 25393
subst 25322 25324 24922 25341 25394
refl 25319
law 25396
subst 25321 25313 24922 25395 25397
+ 1 25316
= 25317 25399
= 25315 1
+ 4933 734
= 25402 1
+ 51 55
+ 51 734
= 25405 231
refl 25404
law 25407
subst 25406 55 1 22476 25408
+ 1 734
= 25402 25410
refl 7134
law 25412
subst 25411 4933 51 5010 25413
subst 25403 25404 231 25409 25414
spec 7135 1 7141
subst 25401 7134 231 25415 25416
refl 25314
law 25418
subst 25400 7133 231 25417 25419
subst 25318 25319 25310 25398 25420
* 25307 1
+ 55 25384
= 25422 25423
spec 3731 24907 3732
spec 25424 231 25425
subst 25309 25314 25310 25421 25426
subst 25309 25310 24924 25312 25427
* 25305 193
* 25307 6
= 25430 25422
= 6 1
spec 15 1 3582
spec 14 51 25433
+ 5 51
= 1 25435
= 25435 1
s 4128
+ 5 0
s 25439
= 25440 193
add0 1
law 25442
refl 25438
law 25444
subst 25441 4128 1 25443 25445
addS 1 0
law 25447
subst 25437 25438 193 25446 25448
refl 12282
law 25450
subst 25436 12282 193 25449 25451
subst 25432 12282 231 25434 25452
refl 25429
law 25454
subst 25431 193 231 25453 25455
* 1 6
= 24878 25457
= 2624 1
+ 24907 51
+ 24926 51
= 25461 1
+ 5 3727
spec 25073 5 25074
+ 5 25435
+ 17 2622
= 25466 25
spec 25352 51 25353
refl 25465
law 25469
subst 25467 25435 3727 25468 25470
spec 25121 51 25125
subst 25462 25465 25463 25471 25472
subst 25462 25463 25305 25464 25473
= 2624 12282
= 2116 1
* 7070 5
* 7070 17
= 25478 1
spec 7155 5 7156
subst 25479 25219 24907 25233 25480
= 2116 2658
refl 2559
law 25483
subst 25482 732 7070 7208 25484
subst 25476 25477 24907 25481 25485
refl 2668
law 25487
subst 25475 2559 24907 25486 25488
subst 25459 25460 25305 25474 25489
refl 2669
law 25491
subst 25458 2668 25305 25490 25492
subst 25304 25429 25306 25456 25493
subst 25304 25306 24924 25428 25494
refl 25301
law 25496
subst 25303 2669 24924 25495 25497
* 1 24878
= 24918 25499
subst 25500 732 7070 7208 24906
subst 24920 25301 24925 25498 25501
subst 24920 24925 24917 25300 25502
subst 24919 2683 24917 25503 24906
+ 51 24909
+ 51 25505
* 25506 231
+ 51 24959
+ 51 25508
* 25509 3727
= 25510 1
+ 231 24942
+ 13955 24962
+ 5 25513
+ 51 25514
+ 3727 25515
= 25516 1
+ 51 24943
+ 5 25515
+ 51 25519
= 25520 231
refl 25518
law 25522
subst 25521 24943 24916 24948 25523
spec 7102 24942 25311
subst 25517 25518 24917 25524 25525
* 25505 231
+ 7133 25527
* 25508 3727
+ 25315 25529
= 25530 1
+ 231 25527
+ 3727 25529
= 25533 7100
= 25529 1
+ 231 24913
spec 7102 24913 25311
* 24909 231
+ 7133 25538
* 24959 3727
+ 25315 25540
= 25541 1
+ 231 25538
+ 3727 25540
= 25544 7100
= 25540 1
+ 64 25020
+ 25323 25547
+ 13955 25025
+ 25325 25549
= 25550 1
+ 5 25547
+ 64 25552
+ 17 25549
+ 13955 25554
= 25555 24973
= 25554 1
+ 64 25036
+ 13955 25038
= 25559 24973
refl 25558
law 25561
subst 25560 25036 24911 25061 25562
spec 25049 25020 25055
subst 25557 25558 24912 25563 25564
refl 25553
law 25566
subst 25556 25552 24912 25565 25567
spec 25338 25547 25339
subst 25551 25553 24913 25568 25569
* 24908 231
+ 25342 25571
* 24958 3727
+ 25344 25573
= 25574 1
+ 25323 25571
+ 25325 25573
= 25577 25337
= 25573 1
+ 25323 24922
+ 25325 24928
= 25581 1
+ 64 25089
+ 13955 25091
= 25584 24973
refl 25583
law 25586
subst 25585 25089 25020 25105 25587
spec 25338 24922 25339
subst 25582 25583 25547 25588 25589
+ 25342 25313
+ 25344 25316
= 25592 1
+ 25323 25313
+ 25325 25316
= 25595 25337
refl 25594
law 25597
subst 25596 25313 24922 25395 25598
= 25592 25399
refl 25591
law 25601
subst 25600 25342 25323 25374 25602
subst 25593 25594 25580 25599 25603
* 24958 1
+ 70 25384
= 25605 25606
spec 25390 24907 25391
spec 25607 231 25608
subst 25579 25591 25580 25604 25609
subst 25579 25580 25547 25590 25610
refl 25576
law 25612
subst 25578 25571 25547 25611 25613
+ 1 25573
= 25574 25615
refl 25572
law 25617
subst 25616 25342 25323 25374 25618
subst 25575 25576 25548 25614 25619
* 24959 1
+ 70 25605
= 25621 25622
spec 25390 24908 25391
spec 25623 231 25624
subst 25546 25572 25548 25620 25625
subst 25546 25548 24913 25570 25626
refl 25543
law 25628
subst 25545 25538 24913 25627 25629
+ 1 25540
= 25541 25631
refl 25539
law 25633
subst 25632 7133 231 25417 25634
subst 25542 25543 25536 25630 25635
* 25508 1
+ 55 25621
= 25637 25638
spec 3731 24909 3732
spec 25639 231 25640
subst 25535 25539 25536 25636 25641
subst 25535 25536 24942 25537 25642
refl 25532
law 25644
subst 25534 25527 24942 25643 25645
+ 1 25529
= 25530 25647
refl 25528
law 25649
subst 25648 7133 231 25417 25650
subst 25531 25532 25512 25646 25651
* 25509 1
+ 55 25637
= 25653 25654
spec 3731 25505 3732
spec 25655 231 25656
subst 25511 25528 25512 25652 25657
subst 25511 25512 24917 25526 25658
* 25506 193
* 25509 6
= 25661 25653
refl 25660
law 25663
subst 25662 193 231 25453 25664
= 24865 25457
= 2625 1
* 7070 25305
* 7070 25307
= 25669 1
+ 25305 25305
+ 25307 25307
= 25672 1
+ 24907 25305
+ 51 25674
+ 24926 25307
+ 51 25676
= 25677 231
= 25676 1
+ 51 24908
+ 5 25680
spec 25073 24908 25074
+ 5 25305
+ 5 25683
+ 17 25307
+ 17 25685
= 25686 25
spec 25073 24907 25074
refl 25684
law 25689
subst 25687 25683 25680 25688 25690
spec 25121 25305 25125
subst 25679 25684 25681 25691 25692
subst 25679 25681 25505 25682 25693
refl 25675
law 25695
subst 25678 25674 25505 25694 25696
+ 25307 1
+ 51 25119
= 25698 25699
spec 7103 24907 7104
spec 25700 25305 25701
subst 25673 25675 25506 25697 25702
* 51 25305
+ 25704 25704
* 51 25307
+ 25706 25706
= 25707 1
+ 25305 25704
+ 25307 25706
= 25710 25698
= 25706 1
+ 4933 25210
+ 4933 25212
= 25714 1
+ 51 25210
+ 51 25212
= 25717 231
refl 25716
law 25719
subst 25718 25210 24907 25239 25720
= 25714 25243
refl 25713
law 25723
subst 25722 4933 51 5010 25724
subst 25715 25716 25305 25721 25725
spec 7135 24907 7141
subst 25712 25713 25305 25726 25727
refl 25709
law 25729
subst 25711 25704 25305 25728 25730
+ 1 25706
= 25707 25732
refl 25705
law 25734
subst 25733 25704 25305 25728 25735
subst 25708 25709 25671 25731 25736
spec 7155 25305 7156
subst 25670 25705 25671 25737 25738
subst 25670 25671 25506 25703 25739
* 7070 2668
* 7070 2624
= 25742 7153
refl 25741
law 25744
subst 25743 2668 25305 25490 25745
* 1 2624
= 2625 25747
refl 2697
law 25749
subst 25748 732 7070 7208 25750
subst 25667 25741 25668 25746 25751
subst 25667 25668 25506 25740 25752
refl 2698
law 25754
subst 25666 2697 25506 25753 25755
subst 24904 25660 25507 25665 25756
subst 24904 25507 24917 25659 25757
subst 24904 24917 2683 25504 25758
subst 24904 2683 2683 24906 25759
subst 24903 2698 2683 25760 25755
* 24887 2633
* 732 24900
= 25762 25763
spec 2637 2701 3582
spec 25764 2669 25765
subst 24902 2683 2698 25761 25766
refl 2702
law 25768
subst 24899 2702 24898 25767 25769
+ 24901 1
= 25771 24896
* 732 24884
= 1 24889
* 24860 1
* 732 24894
= 25775 25776
* 732 2672
= 1 24858
= 24858 1
refl 25778
law 25781
+ 64 24922
+ 64 25783
+ 1 25784
+ 1 25785
+ 1 25786
+ 1 25787
+ 51 25788
+ 51 25789
* 732 24874
= 1 25791
= 25791 1
+ 64 25323
+ 1 25794
+ 1 25795
+ 51 25796
* 7070 25797
+ 13955 25325
+ 5 25799
+ 5 25800
+ 51 25801
* 7070 25802
= 25803 1
+ 25797 25797
+ 25802 25802
= 25806 1
+ 25796 25797
+ 51 25808
+ 25801 25802
+ 51 25810
= 25811 231
= 25810 1
+ 51 25787
+ 1 25814
spec 24945 25787 24947
+ 25795 25797
+ 1 25817
+ 25800 25802
+ 5 25819
= 25820 8
= 25819 1
+ 51 25786
+ 1 25823
spec 24945 25786 24947
+ 25794 25797
+ 1 25826
+ 25799 25802
+ 5 25828
= 25829 8
= 25828 1
+ 1 25783
+ 1 25832
+ 51 25833
+ 64 25834
+ 13955 24928
+ 5 25836
+ 5 25837
+ 51 25838
+ 13955 25839
= 25840 1
+ 64 25833
+ 51 25842
+ 13955 25838
+ 51 25844
= 25845 231
= 25844 1
+ 64 25832
+ 1 25848
+ 13955 25837
+ 5 25850
= 25851 8
spec 24975 25783 24978
refl 25849
law 25854
subst 25852 25848 25785 25853 25855
spec 24975 25832 24978
subst 25847 25849 25786 25856 25857
refl 25843
law 25859
subst 25846 25842 25786 25858 25860
spec 24985 25833 24986
subst 25841 25843 25823 25861 25862
+ 25323 25797
+ 64 25864
+ 25325 25802
+ 13955 25866
= 25867 24973
= 25866 1
+ 1 24923
+ 51 25870
+ 64 25871
+ 5 24929
+ 51 25873
+ 13955 25874
= 25875 1
+ 64 25870
+ 51 25877
+ 13955 25873
+ 51 25879
= 25880 231
= 25879 1
+ 64 24923
+ 1 25883
+ 13955 24929
+ 5 25885
= 25886 8
spec 24975 24922 24978
refl 25884
law 25889
subst 25887 25883 25832 25888 25890
spec 24975 24923 24978
subst 25882 25884 25833 25891 25892
refl 25878
law 25894
subst 25881 25877 25833 25893 25895
spec 24985 25870 24986
subst 25876 25878 25834 25896 25897
+ 5 25797
+ 64 25899
+ 17 25802
+ 13955 25901
= 25902 24973
= 25901 1
+ 5 25796
+ 51 25905
+ 17 25801
+ 51 25907
= 25908 231
= 25907 1
+ 5 25795
+ 1 25911
+ 17 25800
+ 5 25913
= 25914 8
= 25913 1
+ 5 25794
+ 1 25917
+ 17 25799
+ 5 25919
= 25920 8
= 25919 1
spec 25049 25323 25055
subst 25922 25329 24922 25336 25923
refl 25918
law 25925
subst 25921 25917 24922 25924 25926
spec 32 25794 25065
subst 25916 25918 24923 25927 25928
refl 25912
law 25930
subst 25915 25911 24923 25929 25931
spec 32 25795 25065
subst 25910 25912 25870 25932 25933
refl 25906
law 25935
subst 25909 25905 25870 25934 25936
spec 25073 25796 25074
subst 25904 25906 25871 25937 25938
refl 25900
law 25940
subst 25903 25899 25871 25939 25941
spec 25338 25797 25339
subst 25869 25900 25872 25942 25943
subst 25869 25872 25834 25898 25944
refl 25865
law 25946
subst 25868 25864 25834 25945 25947
+ 25799 1
+ 13955 25337
= 25949 25950
spec 25138 25323 25139
spec 25951 25797 25952
subst 25831 25865 25835 25948 25953
subst 25831 25835 25823 25863 25954
refl 25827
law 25956
subst 25830 25826 25823 25955 25957
+ 25800 1
+ 5 25949
= 25959 25960
spec 22 25794 22029
spec 25961 25797 25962
subst 25822 25827 25824 25958 25963
subst 25822 25824 25814 25825 25964
refl 25818
law 25966
subst 25821 25817 25814 25965 25967
+ 25801 1
+ 5 25959
= 25969 25970
spec 22 25795 22029
spec 25971 25797 25972
subst 25813 25818 25815 25968 25973
subst 25813 25815 25789 25816 25974
refl 25809
law 25976
subst 25812 25808 25789 25975 25977
+ 25802 1
+ 51 25969
= 25979 25980
spec 7103 25796 7104
spec 25981 25797 25982
subst 25807 25809 25790 25978 25983
* 51 25797
+ 25985 25985
* 51 25802
+ 25987 25987
= 25988 1
+ 25797 25985
+ 25802 25987
= 25991 25979
= 25987 1
* 51 25796
+ 4933 25994
* 51 25801
+ 4933 25996
= 25997 1
+ 51 25994
+ 51 25996
= 26000 231
= 25996 1
* 51 25795
+ 55 26003
* 51 25800
+ 734 26005
= 26006 1
+ 1 26003
+ 5 26005
= 26009 8
= 26005 1
* 51 25794
+ 55 26012
* 51 25799
+ 734 26014
= 26015 1
+ 1 26012
+ 5 26014
= 26018 8
= 26014 1
* 51 25323
+ 25200 26021
* 51 25325
+ 13999 26023
= 26024 1
+ 64 26021
+ 13955 26023
= 26027 24973
= 26023 1
+ 25200 734
+ 13999 2805
= 26031 1
+ 64 734
+ 13955 2805
= 26034 24973
refl 26033
law 26036
subst 26035 734 5 3719 26037
= 26031 25228
refl 26030
law 26040
subst 26039 25200 64 25245 26041
subst 26032 26033 25323 26038 26042
spec 25252 5 25253
subst 26029 26030 25323 26043 26044
refl 26026
law 26046
subst 26028 26021 25323 26045 26047
+ 1 26023
= 26024 26049
refl 26022
law 26051
subst 26050 25200 64 25245 26052
subst 26025 26026 25794 26048 26053
spec 25252 25323 25253
subst 26020 26022 25794 26054 26055
refl 26017
law 26057
subst 26019 26012 25794 26056 26058
+ 1 26014
= 26015 26060
refl 26013
law 26062
subst 26061 55 1 22476 26063
subst 26016 26017 25795 26059 26064
spec 7138 25794 24395
subst 26011 26013 25795 26065 26066
refl 26008
law 26068
subst 26010 26003 25795 26067 26069
+ 1 26005
= 26006 26071
refl 26004
law 26073
subst 26072 55 1 22476 26074
subst 26007 26008 25796 26070 26075
spec 7138 25795 24395
subst 26002 26004 25796 26076 26077
refl 25999
law 26079
subst 26001 25994 25796 26078 26080
+ 1 25996
= 25997 26082
refl 25995
law 26084
subst 26083 4933 51 5010 26085
subst 25998 25999 25797 26081 26086
spec 7135 25796 7141
subst 25993 25995 25797 26087 26088
refl 25990
law 26090
subst 25992 25985 25797 26089 26091
+ 1 25987
= 25988 26093
refl 25986
law 26095
subst 26094 25985 25797 26089 26096
subst 25989 25990 25805 26092 26097
spec 7155 25797 7156
subst 25804 25986 25805 26098 26099
subst 25804 25805 25790 25984 26100
* 7070 2672
* 7070 24874
= 26103 7153
= 24874 1
+ 1 1
+ 51 26106
* 3727 26107
+ 51 17
* 26109 25305
= 26110 1
+ 26107 25794
+ 25305 25799
= 26113 1
+ 26106 25794
+ 51 26115
+ 24907 25799
+ 51 26117
= 26118 231
+ 24907 1
+ 5 8
= 26120 26121
spec 22 1 22029
spec 26122 25794 26123
refl 26116
law 26125
subst 26119 26115 25796 26124 26126
+ 25305 1
+ 51 26120
= 26128 26129
spec 7103 26106 7104
spec 26130 25794 26131
subst 26114 26116 25797 26127 26132
* 51 26107
* 5 26107
+ 26134 26135
* 17 25305
+ 25704 26137
= 26138 1
+ 26107 26135
+ 25305 26137
= 26141 26128
= 26137 1
+ 64 64
+ 5 26144
+ 13955 13955
+ 17 26146
= 26147 1
+ 64 25351
+ 17 13955
+ 13955 26150
= 26151 24973
refl 26149
law 26153
subst 26152 25351 25323 25354 26154
spec 25049 64 25055
subst 26148 26149 25794 26155 26156
* 5 26106
+ 3645 26158
* 17 24907
+ 3647 26160
= 26161 1
+ 5 26158
+ 17 26160
= 26164 25
= 26160 1
+ 59 59
+ 69 69
= 26168 1
+ 64 59
+ 13955 69
= 26171 24973
refl 26170
law 26173
subst 26172 59 64 25363 26174
= 26168 10729
refl 26167
law 26177
subst 26176 59 64 25363 26178
subst 26169 26170 26144 26175 26179
spec 3662 1 3663
spec 72 1 26181
subst 26166 26167 26144 26180 26182
refl 26163
law 26184
subst 26165 26158 26144 26183 26185
+ 1 26160
= 26161 26187
refl 26159
law 26189
subst 26188 3645 5 3652 26190
subst 26162 26163 26145 26186 26191
spec 3658 26106 3664
subst 26143 26159 26145 26192 26193
subst 26143 26145 25794 26157 26194
refl 26140
law 26196
subst 26142 26135 25794 26195 26197
+ 1 26137
= 26138 26199
= 25704 1
* 51 26106
+ 4933 26202
= 25713 1
+ 51 26202
= 25716 231
= 25210 1
= 25219 1
+ 1 55
= 25222 8
refl 26209
law 26211
subst 26210 55 1 22476 26212
= 25219 25410
refl 7154
law 26215
subst 26214 55 1 22476 26216
subst 26208 26209 26106 26213 26217
spec 7138 1 24395
subst 26207 7154 26106 26218 26219
refl 26205
law 26221
subst 26206 26202 26106 26220 26222
+ 1 25210
= 25713 26224
refl 26203
law 26226
subst 26225 4933 51 5010 26227
subst 26204 26205 26107 26223 26228
spec 7135 26106 7141
subst 26201 26203 26107 26229 26230
refl 26136
law 26232
subst 26200 26134 26107 26231 26233
subst 26139 26140 26112 26198 26234
* 26109 1
+ 55 70
= 26236 26237
spec 3731 5 3732
spec 26238 26107 26239
subst 26111 26136 26112 26235 26240
subst 26111 26112 25797 26133 26241
* 3727 2671
* 26109 2668
= 26244 26236
= 2668 1
+ 26106 51
= 25460 1
+ 1 231
spec 24945 1 24947
+ 1 12282
= 25465 8
refl 26251
law 26253
subst 26252 12282 231 25434 26254
spec 26122 51 26123
subst 26248 26251 26249 26255 26256
subst 26248 26249 26107 26250 26257
= 2668 12282
= 2559 1
= 25477 1
spec 7155 1 7156
subst 26261 7154 26106 26218 26262
= 2559 64
refl 2633
law 26265
subst 26264 732 7070 7208 26266
subst 26260 7153 26106 26263 26267
refl 2671
law 26269
subst 26259 2633 26106 26268 26270
subst 26246 26247 26107 26258 26271
refl 26243
law 26273
subst 26245 2671 26107 26272 26274
* 1 2668
= 24874 26276
= 168 1
= 1 2622
= 2622 1
+ 17 0
s 26281
= 26282 193
add0 5
law 26284
refl 25440
law 26286
subst 26283 25439 5 26285 26287
addS 5 0
law 26289
subst 26280 25440 6 26288 26290
refl 25435
law 26292
subst 26279 25435 6 26291 26293
subst 26278 25435 3727 25468 26294
refl 2672
law 26296
subst 26277 6 3727 26295 26297
subst 26105 26243 26108 26275 26298
subst 26105 26108 25797 26242 26299
refl 26102
law 26301
subst 26104 2672 25797 26300 26302
* 1 24874
= 25791 26304
subst 26305 732 7070 7208 25782
subst 25793 26102 25798 26303 26306
subst 25793 25798 25790 26101 26307
subst 25792 25778 25790 26308 25782
+ 1 26106
+ 1 26310
+ 51 26311
+ 51 26312
* 3727 26313
* 26109 25506
= 26315 1
+ 26313 25784
+ 13955 25836
+ 25506 26318
= 26319 1
+ 26312 25784
+ 51 26321
+ 25505 26318
+ 51 26323
= 26324 231
= 26323 1
+ 26311 25784
+ 51 26327
+ 24909 26318
+ 51 26329
= 26330 231
= 26329 1
+ 26310 25784
+ 1 26333
+ 24908 26318
+ 5 26335
= 26336 8
= 26335 1
+ 26106 25784
+ 1 26339
+ 24907 26318
+ 5 26341
= 26342 8
spec 26122 25784 26123
refl 26340
law 26345
subst 26343 26339 25786 26344 26346
+ 24908 1
+ 5 26120
= 26348 26349
spec 22 26106 22029
spec 26350 25784 26351
subst 26338 26340 25787 26347 26352
refl 26334
law 26354
subst 26337 26333 25787 26353 26355
+ 24909 1
+ 5 26348
= 26357 26358
spec 22 26310 22029
spec 26359 25784 26360
subst 26332 26334 25788 26356 26361
refl 26328
law 26363
subst 26331 26327 25788 26362 26364
+ 25505 1
+ 51 26357
= 26366 26367
spec 7103 26311 7104
spec 26368 25784 26369
subst 26326 26328 25789 26365 26370
refl 26322
law 26372
subst 26325 26321 25789 26371 26373
+ 25506 1
+ 51 26366
= 26375 26376
spec 7103 26312 7104
spec 26377 25784 26378
subst 26320 26322 25790 26374 26379
* 51 26313
* 5 26313
+ 26381 26382
* 51 25506
* 17 25506
+ 26384 26385
= 26386 1
+ 26313 26382
+ 25506 26385
= 26389 26375
= 26385 1
+ 64 25794
+ 64 26392
+ 5 26393
+ 13955 25799
+ 13955 26395
+ 17 26396
= 26397 1
+ 5 26392
+ 64 26399
+ 17 26395
+ 13955 26401
= 26402 24973
= 26401 1
+ 64 25917
+ 13955 25919
= 26406 24973
refl 26405
law 26408
subst 26407 25917 24922 25924 26409
spec 25049 25794 25055
subst 26404 26405 25783 26410 26411
refl 26400
law 26413
subst 26403 26399 25783 26412 26414
spec 25049 26392 25055
subst 26398 26400 25784 26415 26416
* 5 26312
+ 3645 26418
* 17 25505
+ 3647 26420
= 26421 1
+ 5 26418
+ 17 26420
= 26424 25
= 26420 1
+ 64 26144
+ 64 26427
+ 5 26428
+ 13955 26146
+ 13955 26430
+ 17 26431
= 26432 1
+ 5 26427
+ 64 26434
+ 17 26430
+ 13955 26436
= 26437 24973
= 26436 1
+ 64 26145
+ 13955 26147
= 26441 24973
refl 26440
law 26443
subst 26442 26145 25794 26157 26444
spec 25049 26144 25055
subst 26439 26440 26392 26445 26446
refl 26435
law 26448
subst 26438 26434 26392 26447 26449
spec 25049 26427 25055
subst 26433 26435 26393 26450 26451
* 5 26311
+ 3645 26453
* 17 24909
+ 3647 26455
= 26456 1
+ 5 26453
+ 17 26455
= 26459 25
= 26455 1
* 5 26310
+ 59 26462
* 17 24908
+ 69 26464
= 26465 1
+ 64 26462
+ 13955 26464
= 26468 24973
= 26464 1
+ 59 26158
+ 69 26160
= 26472 1
+ 64 26158
+ 13955 26160
= 26475 24973
refl 26474
law 26477
subst 26476 26158 26144 26183 26478
= 26472 26187
refl 26471
law 26481
subst 26480 59 64 25363 26482
subst 26473 26474 26427 26479 26483
spec 72 26106 26181
subst 26470 26471 26427 26484 26485
refl 26467
law 26487
subst 26469 26462 26427 26486 26488
+ 1 26464
= 26465 26490
refl 26463
law 26492
subst 26491 59 64 25363 26493
subst 26466 26467 26428 26489 26494
spec 72 26310 26181
subst 26461 26463 26428 26495 26496
refl 26458
law 26498
subst 26460 26453 26428 26497 26499
+ 1 26455
= 26456 26501
refl 26454
law 26503
subst 26502 3645 5 3652 26504
subst 26457 26458 26429 26500 26505
spec 3658 26311 3664
subst 26426 26454 26429 26506 26507
subst 26426 26429 26393 26452 26508
refl 26423
law 26510
subst 26425 26418 26393 26509 26511
+ 1 26420
= 26421 26513
refl 26419
law 26515
subst 26514 3645 5 3652 26516
subst 26422 26423 26394 26512 26517
spec 3658 26312 3664
subst 26391 26419 26394 26518 26519
subst 26391 26394 25784 26417 26520
refl 26388
law 26522
subst 26390 26382 25784 26521 26523
+ 1 26385
= 26386 26525
= 26384 1
* 51 26312
+ 4933 26528
* 51 25505
+ 4933 26530
= 26531 1
+ 51 26528
+ 51 26530
= 26534 231
= 26530 1
* 51 26311
+ 4933 26537
* 51 24909
+ 4933 26539
= 26540 1
+ 51 26537
+ 51 26539
= 26543 231
= 26539 1
* 51 26310
+ 55 26546
* 51 24908
+ 734 26548
= 26549 1
+ 1 26546
+ 5 26548
= 26552 8
= 26548 1
+ 55 26202
+ 734 25210
= 26556 1
+ 1 26202
+ 5 25210
= 26559 8
refl 26558
law 26561
subst 26560 26202 26106 26220 26562
= 26556 26224
refl 26555
law 26565
subst 26564 55 1 22476 26566
subst 26557 26558 26310 26563 26567
spec 7138 26106 24395
subst 26554 26555 26310 26568 26569
refl 26551
law 26571
subst 26553 26546 26310 26570 26572
+ 1 26548
= 26549 26574
refl 26547
law 26576
subst 26575 55 1 22476 26577
subst 26550 26551 26311 26573 26578
spec 7138 26310 24395
subst 26545 26547 26311 26579 26580
refl 26542
law 26582
subst 26544 26537 26311 26581 26583
+ 1 26539
= 26540 26585
refl 26538
law 26587
subst 26586 4933 51 5010 26588
subst 26541 26542 26312 26584 26589
spec 7135 26311 7141
subst 26536 26538 26312 26590 26591
refl 26533
law 26593
subst 26535 26528 26312 26592 26594
+ 1 26530
= 26531 26596
refl 26529
law 26598
subst 26597 4933 51 5010 26599
subst 26532 26533 26313 26595 26600
spec 7135 26312 7141
subst 26527 26529 26313 26601 26602
refl 26383
law 26604
subst 26526 26381 26313 26603 26605
subst 26387 26388 26317 26524 26606
spec 26238 26313 26239
subst 26316 26383 26317 26607 26608
subst 26316 26317 25790 26380 26609
* 3727 2691
* 26109 2697
= 26612 26236
= 2697 1
* 7070 26107
= 25668 1
+ 26107 26107
= 25671 1
+ 26106 26107
+ 51 26619
= 25675 231
= 25674 1
+ 51 26310
+ 1 26623
spec 24945 26310 24947
+ 1 26107
+ 1 26626
= 25684 8
spec 24945 26106 24947
refl 26627
law 26630
subst 26628 26626 26623 26629 26631
spec 26122 26107 26123
subst 26622 26627 26624 26632 26633
subst 26622 26624 26312 26625 26634
refl 26620
law 26636
subst 26621 26619 26312 26635 26637
spec 26130 26107 26131
subst 26618 26620 26313 26638 26639
+ 26134 26134
= 25705 1
+ 26107 26134
= 25709 26128
refl 26643
law 26645
subst 26644 26134 26107 26231 26646
+ 1 25704
= 25705 26648
refl 26641
law 26650
subst 26649 26134 26107 26231 26651
subst 26642 26643 26617 26647 26652
spec 7155 26107 7156
subst 26616 26641 26617 26653 26654
subst 26616 26617 26313 26640 26655
* 7070 2671
= 25741 7153
refl 26657
law 26659
subst 26658 2671 26107 26272 26660
= 2697 26276
refl 2691
law 26663
subst 26662 732 7070 7208 26664
subst 26614 26657 26615 26661 26665
subst 26614 26615 26313 26656 26666
refl 26611
law 26668
subst 26613 2691 26313 26667 26669
* 1 2697
= 24858 26671
refl 2692
law 26673
subst 26672 6 3727 26295 26674
subst 25780 26611 26314 26670 26675
subst 25780 26314 25790 26610 26676
subst 25780 25790 25778 26309 26677
subst 25780 25778 25778 25782 26678
subst 25779 2692 25778 26679 26674
* 24860 2633
* 732 25775
= 26681 26682
spec 2637 9 3582
spec 26683 2672 26684
subst 25777 25778 2692 26680 26685
refl 2703
law 26687
subst 25774 2703 25773 26686 26688
= 1 24896
+ 24898 25773
+ 24893 1
* 732 26692
+ 24901 2633
= 26693 26694
* 732 8
+ 2559 2633
= 26696 26697
all 26698
spec 74 732 3582
spec 26699 24883 26700
spec 26695 24884 26701
refl 24886
law 26703
subst 26690 24886 26691 26702 26704
subst 25772 25773 2703 26689 26705
subst 24897 24898 2702 25770 26706
refl 2704
law 26708
subst 24891 2704 24886 26707 26709
= 24881 2633
+ 24878 5
+ 24874 17
= 26712 26713
* 2116 5
+ 26715 2644
+ 26716 2658
+ 24918 64
* 2116 17
+ 26718 26719
= 26717 26720
+ 24875 2644
+ 26722 25499
+ 24893 26304
= 26723 26724
imp 26721 26725
imp 26714 26726
+ 5 17
* 298 2624
+ 26729 112
= 26728 26730
* 2192 17
+ 26732 2644
+ 26733 2648
+ 2559 2658
* 2192 112
+ 26735 26736
= 26734 26737
* 2192 26729
+ 26739 2644
+ 26740 64
* 732 298
* 26742 5
* 1 26729
+ 26743 26744
= 26741 26745
imp 26738 26746
imp 26731 26747
all 26748
+ 17 379
= 2639 26750
* 2128 112
+ 26752 2644
+ 26753 3710
* 2128 379
+ 2649 26755
= 26754 26756
* 2128 17
+ 26758 2644
+ 26759 64
* 3124 5
+ 26761 2658
= 26760 26762
imp 26757 26763
imp 26751 26764
all 26765
all 26766
all 26767
spec 2666 5 3582
spec 26768 1 26769
spec 2664 2672 26770
spec 26749 2669 26771
spec 26727 9 26772
* 2624 193
+ 26774 1
* 168 2671
+ 26776 17
= 26775 26777
spec 2675 5 3582
spec 26778 1 26779
mp 2674 26773 26780
* 2116 1
s 25
s 26783
* 26783 26784
+ 26782 26785
* 26783 17
+ 26786 26787
* 732 26774
* 26783 1
+ 26789 26790
+ 26791 26719
= 26788 26792
spec 2689 5 3582
spec 26793 1 26794
mp 2688 26781 26795
refl 24873
law 26797
subst 26711 24872 24885 26796 26798
subst 24882 24886 2704 26710 26799
+ 1 24863
+ 26801 24866
= 26802 24881
* 732 24869
= 1 24859
* 732 24875
= 26782 26806
* 2116 2633
* 732 26782
= 26808 26809
spec 2637 2559 3582
spec 26810 2672 26811
subst 26807 25778 2692 26680 26812
refl 2693
law 26814
subst 26805 2693 26804 26813 26815
+ 26806 1
+ 26817 24866
= 26818 24881
* 732 2679
= 1 24863
* 24861 1
= 26822 26682
= 2677 2635
all 26824
spec 86 732 3582
spec 26825 9 26826
spec 26823 2678 26827
refl 2695
law 26829
subst 26821 2695 26820 26828 26830
* 732 24876
+ 26806 26832
+ 26833 1
= 26834 24881
* 732 24871
= 1 24866
* 732 24879
= 25775 26838
spec 26683 2669 26684
subst 26839 2683 2698 25761 26840
refl 2699
law 26842
subst 26837 2699 26836 26841 26843
+ 1 26838
= 26845 24881
* 732 24870
+ 26804 26820
= 1 26833
* 732 24877
= 1 26850
+ 24875 1
* 732 26852
+ 26806 2633
= 26853 26854
spec 26699 24869 26700
spec 26855 2679 26856
refl 26847
law 26858
subst 26851 26847 26848 26857 26859
refl 26848
law 26861
subst 26849 26848 26847 26860 26862
= 1 24881
+ 26847 26836
+ 24877 1
* 732 26866
+ 26850 2633
= 26867 26868
spec 26699 24870 26700
spec 26869 24871 26870
subst 26864 24873 26865 26871 26798
subst 26846 26847 26848 26863 26872
subst 26835 26836 2699 26844 26873
subst 26819 26820 2695 26831 26874
subst 26803 26804 2693 26816 26875
subst 24868 24873 2704 26800 26876
gen 26877
gen 26878
mp 2707 24857 26879
intro 26880
+ 26715 24876
* 24860 17
+ 26882 26883
= 26884 1
* 1 1
+ 354 354
+ 5 26887
+ 5 26888
+ 5 26889
+ 5 26890
+ 64 26891
+ 64 26892
+ 64 26893
+ 64 26894
+ 64 26895
+ 26886 26896
+ 1 26897
+ 1 26898
+ 1 26899
+ 51 26900
+ 51 26901
* 24860 5
+ 24918 26903
+ 26904 26719
= 1 26905
= 26905 1
+ 64 24913
+ 26886 26908
+ 1 26909
+ 1 26910
+ 1 26911
+ 51 26912
+ 51 26913
+ 26914 26887
+ 13955 25513
+ 354 26916
+ 5 26917
+ 5 26918
+ 5 26919
+ 51 26920
+ 51 26921
* 17 17
+ 26923 26923
+ 26922 26924
= 26925 1
+ 26913 26887
+ 51 26927
+ 26921 26924
+ 51 26929
= 26930 231
= 26929 1
+ 26912 26887
+ 51 26933
+ 26920 26924
+ 51 26935
= 26936 231
= 26935 1
+ 26911 26887
+ 1 26939
+ 26919 26924
+ 5 26941
= 26942 8
= 26941 1
+ 26910 26887
+ 1 26945
+ 26918 26924
+ 5 26947
= 26948 8
= 26947 1
+ 26909 26887
+ 1 26951
+ 26917 26924
+ 5 26953
= 26954 8
= 26953 1
+ 26908 26887
+ 26886 26957
+ 26916 26924
+ 354 26959
+ 354 1
= 26960 26961
= 26959 1
+ 24913 26887
+ 64 26964
+ 25513 26924
+ 13955 26966
= 26967 24973
= 26966 1
+ 24912 26887
+ 64 26970
+ 24962 26924
+ 13955 26972
= 26973 24973
= 26972 1
+ 24911 26887
+ 64 26976
+ 24961 26924
+ 13955 26978
= 26979 24973
= 26978 1
+ 24910 26887
+ 64 26982
+ 24960 26924
+ 13955 26984
= 26985 24973
= 26984 1
+ 24909 26887
+ 64 26988
+ 24959 26924
+ 13955 26990
= 26991 24973
= 26990 1
+ 24908 26887
+ 5 26994
+ 24958 26924
+ 17 26996
= 26997 25
= 26996 1
+ 24907 26887
+ 5 27000
+ 24926 26924
+ 17 27002
= 27003 25
spec 25121 26887 25125
refl 27001
law 27006
subst 27004 27000 26889 27005 27007
+ 24958 1
+ 17 25119
= 27009 27010
spec 25123 24907 25124
spec 27011 26887 27012
subst 26999 27001 26890 27008 27013
refl 26995
law 27015
subst 26998 26994 26890 27014 27016
+ 24959 1
+ 17 27009
= 27018 27019
spec 25123 24908 25124
spec 27020 26887 27021
subst 26993 26995 26891 27017 27022
refl 26989
law 27024
subst 26992 26988 26891 27023 27025
+ 24960 1
+ 13955 27018
= 27027 27028
spec 25138 24909 25139
spec 27029 26887 27030
subst 26987 26989 26892 27026 27031
refl 26983
law 27033
subst 26986 26982 26892 27032 27034
+ 24961 1
+ 13955 27027
= 27036 27037
spec 25138 24910 25139
spec 27038 26887 27039
subst 26981 26983 26893 27035 27040
refl 26977
law 27042
subst 26980 26976 26893 27041 27043
+ 24962 1
+ 13955 27036
= 27045 27046
spec 25138 24911 25139
spec 27047 26887 27048
subst 26975 26977 26894 27044 27049
refl 26971
law 27051
subst 26974 26970 26894 27050 27052
+ 25513 1
+ 13955 27045
= 27054 27055
spec 25138 24912 25139
spec 27056 26887 27057
subst 26969 26971 26895 27053 27058
refl 26965
law 27060
subst 26968 26964 26895 27059 27061
+ 26916 1
+ 13955 27054
= 27063 27064
spec 25138 24913 25139
spec 27065 26887 27066
subst 26963 26965 26896 27062 27067
refl 26958
law 27069
subst 26962 26957 26896 27068 27070
+ 26917 1
+ 354 27063
= 27072 27073
+ 26923 5
+ 27075 1
+ 26923 8
= 27076 27077
all 27078
spec 23 26886 3582
spec 27079 26908 27080
spec 27074 26887 27081
subst 26956 26958 26897 27071 27082
refl 26952
law 27084
subst 26955 26951 26897 27083 27085
+ 26918 1
+ 5 27072
= 27087 27088
spec 22 26909 22029
spec 27089 26887 27090
subst 26950 26952 26898 27086 27091
refl 26946
law 27093
subst 26949 26945 26898 27092 27094
+ 26919 1
+ 5 27087
= 27096 27097
spec 22 26910 22029
spec 27098 26887 27099
subst 26944 26946 26899 27095 27100
refl 26940
law 27102
subst 26943 26939 26899 27101 27103
+ 26920 1
+ 5 27096
= 27105 27106
spec 22 26911 22029
spec 27107 26887 27108
subst 26938 26940 26900 27104 27109
refl 26934
law 27111
subst 26937 26933 26900 27110 27112
+ 26921 1
+ 51 27105
= 27114 27115
spec 7103 26912 7104
spec 27116 26887 27117
subst 26932 26934 26901 27113 27118
refl 26928
law 27120
subst 26931 26927 26901 27119 27121
+ 26922 1
+ 51 27114
= 27123 27124
spec 7103 26913 7104
spec 27125 26887 27126
subst 26926 26928 26902 27122 27127
+ 26914 2686
+ 26922 26719
= 27130 27123
= 26719 1
* 24907 5
spec 25386 5 25392
= 26719 2658
refl 2686
law 27136
subst 27135 2559 24907 25486 27137
subst 27132 27133 26887 27134 27138
refl 27129
law 27140
subst 27131 2686 26887 27139 27141
+ 1 26719
= 26905 27143
= 26904 1
+ 26886 64
+ 1 27146
+ 24917 27147
+ 5 25514
+ 51 27149
+ 51 27150
+ 354 13955
+ 5 27152
+ 27151 27153
= 27154 1
+ 24916 27147
+ 51 27156
+ 27150 27153
+ 51 27158
= 27159 231
= 27158 1
+ 24915 27147
+ 51 27162
+ 27149 27153
+ 51 27164
= 27165 231
= 27164 1
+ 24914 27147
+ 1 27168
+ 25514 27153
+ 5 27170
= 27171 8
= 27170 1
+ 24913 27147
+ 1 27174
+ 25513 27153
+ 5 27176
= 27177 8
= 27176 1
+ 26886 24913
+ 1 27180
+ 64 27181
+ 354 25513
+ 5 27183
+ 13955 27184
= 27185 1
+ 64 27180
+ 1 27187
+ 13955 27183
+ 5 27189
= 27190 8
+ 13955 26961
+ 354 24973
= 27192 27193
spec 24976 26886 24977
spec 27194 24913 27195
refl 27188
law 27197
subst 27191 27187 26909 27196 27198
spec 24975 27180 24978
subst 27186 27188 26910 27199 27200
+ 24912 27147
+ 64 27202
+ 24962 27153
+ 13955 27204
= 27205 24973
= 27204 1
+ 26886 24912
+ 1 27208
+ 64 27209
+ 354 24962
+ 5 27211
+ 13955 27212
= 27213 1
+ 64 27208
+ 1 27215
+ 13955 27211
+ 5 27217
= 27218 8
spec 27194 24912 27195
refl 27216
law 27221
subst 27219 27215 27180 27220 27222
spec 24975 27208 24978
subst 27214 27216 27181 27223 27224
+ 24911 27147
+ 64 27226
+ 24961 27153
+ 13955 27228
= 27229 24973
= 27228 1
+ 26886 24911
+ 1 27232
+ 64 27233
+ 354 24961
+ 5 27235
+ 13955 27236
= 27237 1
+ 64 27232
+ 1 27239
+ 13955 27235
+ 5 27241
= 27242 8
spec 27194 24911 27195
refl 27240
law 27245
subst 27243 27239 27208 27244 27246
spec 24975 27232 24978
subst 27238 27240 27209 27247 27248
+ 24910 27147
+ 64 27250
+ 24960 27153
+ 13955 27252
= 27253 24973
= 27252 1
+ 26886 24910
+ 1 27256
+ 64 27257
+ 354 24960
+ 5 27259
+ 13955 27260
= 27261 1
+ 64 27256
+ 1 27263
+ 13955 27259
+ 5 27265
= 27266 8
spec 27194 24910 27195
refl 27264
law 27269
subst 27267 27263 27232 27268 27270
spec 24975 27256 24978
subst 27262 27264 27233 27271 27272
+ 24909 27147
+ 64 27274
+ 24959 27153
+ 13955 27276
= 27277 24973
= 27276 1
+ 26886 25019
+ 1 27280
+ 5 27281
+ 354 25024
+ 5 27283
+ 17 27284
= 27285 1
+ 5 27280
+ 1 27287
+ 17 27283
+ 5 27289
= 27290 8
= 27289 1
+ 26886 25042
+ 354 25044
= 27294 26961
refl 27293
law 27296
subst 27295 25042 24910 25056 27297
+ 17 26961
+ 354 25
= 27299 27300
spec 25053 26886 25054
spec 27301 25019 27302
subst 27292 27293 27256 27298 27303
refl 27288
law 27305
subst 27291 27287 27256 27304 27306
spec 32 27280 25065
subst 27286 27288 27257 27307 27308
+ 24908 27147
+ 5 27310
+ 24958 27153
+ 17 27312
= 27313 25
= 27312 1
+ 26886 24921
+ 1 27316
+ 5 27317
+ 354 24927
+ 5 27319
+ 17 27320
= 27321 1
+ 5 27316
+ 1 27323
+ 17 27319
+ 5 27325
= 27326 8
= 27325 1
+ 26886 25095
+ 354 25097
= 27330 26961
refl 27329
law 27332
subst 27331 25095 25019 25100 27333
spec 27301 24921 27302
subst 27328 27329 27280 27334 27335
refl 27324
law 27337
subst 27327 27323 27280 27336 27338
spec 32 27316 25065
subst 27322 27324 27281 27339 27340
+ 24907 27147
+ 5 27342
+ 24926 27153
+ 17 27344
= 27345 25
= 27344 1
+ 26886 25323
+ 1 27348
+ 5 27349
+ 354 25325
+ 5 27351
+ 17 27352
= 27353 1
+ 5 27348
+ 1 27355
+ 17 27351
+ 5 27357
= 27358 8
= 27357 1
+ 26886 25328
+ 354 25330
= 27362 26961
refl 27361
law 27364
subst 27363 25328 24921 25333 27365
spec 27301 25323 27302
subst 27360 27361 27316 27366 27367
refl 27356
law 27369
subst 27359 27355 27316 27368 27370
spec 32 27348 25065
subst 27354 27356 27317 27371 27372
+ 5 27147
+ 5 27374
+ 17 27153
+ 17 27376
= 27377 25
= 27376 1
+ 5 27146
+ 1 27380
+ 17 27152
+ 5 27382
= 27383 8
= 27382 1
+ 26886 25351
+ 354 26150
= 27387 26961
refl 27386
law 27389
subst 27388 25351 25323 25354 27390
spec 27301 64 27302
subst 27385 27386 27348 27391 27392
refl 27381
law 27394
subst 27384 27380 27348 27393 27395
spec 32 27146 25065
subst 27379 27381 27349 27396 27397
refl 27375
law 27399
subst 27378 27374 27349 27398 27400
spec 25121 27147 25125
subst 27347 27375 27350 27401 27402
subst 27347 27350 27317 27373 27403
refl 27343
law 27405
subst 27346 27342 27317 27404 27406
spec 27011 27147 27012
subst 27315 27343 27318 27407 27408
subst 27315 27318 27281 27341 27409
refl 27311
law 27411
subst 27314 27310 27281 27410 27412
spec 27020 27147 27021
subst 27279 27311 27282 27413 27414
subst 27279 27282 27257 27309 27415
refl 27275
law 27417
subst 27278 27274 27257 27416 27418
spec 27029 27147 27030
subst 27255 27275 27258 27419 27420
subst 27255 27258 27233 27273 27421
refl 27251
law 27423
subst 27254 27250 27233 27422 27424
spec 27038 27147 27039
subst 27231 27251 27234 27425 27426
subst 27231 27234 27209 27249 27427
refl 27227
law 27429
subst 27230 27226 27209 27428 27430
spec 27047 27147 27048
subst 27207 27227 27210 27431 27432
subst 27207 27210 27181 27225 27433
refl 27203
law 27435
subst 27206 27202 27181 27434 27436
spec 27056 27147 27057
subst 27179 27203 27182 27437 27438
subst 27179 27182 26910 27201 27439
refl 27175
law 27441
subst 27178 27174 26910 27440 27442
+ 25514 1
+ 5 27054
= 27444 27445
spec 22 24913 22029
spec 27446 27147 27447
subst 27173 27175 26911 27443 27448
refl 27169
law 27450
subst 27172 27168 26911 27449 27451
+ 27149 1
+ 5 27444
= 27453 27454
spec 22 24914 22029
spec 27455 27147 27456
subst 27167 27169 26912 27452 27457
refl 27163
law 27459
subst 27166 27162 26912 27458 27460
+ 27150 1
+ 51 27453
= 27462 27463
spec 7103 24915 7104
spec 27464 27147 27465
subst 27161 27163 26913 27461 27466
refl 27157
law 27468
subst 27160 27156 26913 27467 27469
+ 27151 1
+ 51 27462
= 27471 27472
spec 7103 24916 7104
spec 27473 27147 27474
subst 27155 27157 26914 27470 27475
+ 24917 2684
+ 27151 26903
= 27478 27471
= 26903 1
+ 51 13
* 27481 1
+ 51 26728
* 27483 5
= 27484 1
* 13 1
+ 55 27486
* 26728 5
+ 734 27488
= 27489 1
+ 1 27486
+ 5 27488
= 27492 8
= 27488 1
+ 26886 59
+ 354 69
= 27496 26961
refl 27495
law 27498
subst 27497 59 64 25363 27499
* 26728 1
+ 59 70
= 27501 27502
spec 80 1 3582
spec 79 5 27504
spec 27503 1 27505
subst 27494 27495 27146 27500 27506
refl 27491
law 27508
subst 27493 27486 27146 27507 27509
+ 1 27488
= 27489 27511
refl 27487
law 27513
subst 27512 55 1 22476 27514
subst 27490 27491 27147 27510 27515
* 27483 1
+ 55 27501
= 27517 27518
spec 3731 13 3732
spec 27519 1 27520
subst 27485 27487 27147 27516 27521
= 26903 64
= 24860 1
+ 13 51
+ 26728 51
= 27526 1
+ 1 3727
spec 24945 5 24947
+ 1 25435
+ 5 2622
= 27531 8
refl 27530
law 27533
subst 27532 25435 3727 25468 27534
+ 26728 1
= 27536 31
spec 22 5 22029
spec 27537 51 27538
subst 27527 27530 27528 27535 27539
subst 27527 27528 27481 27529 27540
s 13
= 1 27526
+ 13 0
s 27544
+ 26728 0
s 27546
= 27547 193
add0 13
law 27549
refl 27545
law 27551
subst 27548 27544 13 27550 27552
addS 13 0
law 27554
subst 27527 27545 27542 27553 27555
refl 27525
law 27557
subst 27543 27525 27542 27556 27558
= 24860 193
spec 25352 1 25353
refl 9
law 27562
subst 27560 8 13 27561 27563
subst 27524 27542 27525 27559 27564
subst 27524 27525 27481 27541 27565
refl 2684
law 27567
subst 27523 9 27481 27566 27568
subst 27480 27482 27147 27522 27569
refl 27477
law 27571
subst 27479 2684 27147 27570 27572
+ 1 26903
= 26904 27574
refl 2685
law 27576
subst 27575 2683 24917 25503 27577
subst 27145 27477 27148 27573 27578
subst 27145 27148 26914 27476 27579
refl 2687
law 27581
subst 27144 2685 26914 27580 27582
subst 26907 27129 26915 27142 27583
subst 26907 26915 26902 27128 27584
subst 26906 2687 26902 27585 27582
+ 5 354
+ 5 27587
+ 5 27588
+ 64 27589
+ 64 27590
+ 64 27591
+ 64 27592
+ 26886 27593
+ 1 27594
+ 1 27595
+ 1 27596
+ 51 27597
+ 51 27598
+ 64 27587
+ 27599 27600
+ 17 26923
+ 17 27602
+ 17 27603
+ 13955 27604
+ 13955 27605
+ 13955 27606
+ 13955 27607
+ 354 27608
+ 5 27609
+ 5 27610
+ 5 27611
+ 51 27612
+ 51 27613
+ 13955 27602
+ 27614 27615
= 27616 1
+ 27598 27600
+ 51 27618
+ 27613 27615
+ 51 27620
= 27621 231
= 27620 1
+ 27597 27600
+ 51 27624
+ 27612 27615
+ 51 27626
= 27627 231
= 27626 1
+ 27596 27600
+ 1 27630
+ 27611 27615
+ 5 27632
= 27633 8
= 27632 1
+ 27595 27600
+ 1 27636
+ 27610 27615
+ 5 27638
= 27639 8
= 27638 1
+ 27594 27600
+ 1 27642
+ 27609 27615
+ 5 27644
= 27645 8
= 27644 1
+ 27593 27600
+ 26886 27648
+ 27608 27615
+ 354 27650
= 27651 26961
= 27650 1
+ 27592 27600
+ 64 27654
+ 27607 27615
+ 13955 27656
= 27657 24973
= 27656 1
+ 27591 27600
+ 64 27660
+ 27606 27615
+ 13955 27662
= 27663 24973
= 27662 1
+ 27590 27600
+ 64 27666
+ 27605 27615
+ 13955 27668
= 27669 24973
= 27668 1
+ 27589 27600
+ 64 27672
+ 27604 27615
+ 13955 27674
= 27675 24973
= 27674 1
+ 64 26890
+ 5 27678
spec 25049 26890 25055
+ 27588 27600
+ 5 27681
+ 27603 27615
+ 17 27683
= 27684 25
= 27683 1
+ 64 26889
+ 5 27687
spec 25049 26889 25055
+ 27587 27600
+ 5 27690
+ 27602 27615
+ 17 27692
= 27693 25
= 27692 1
+ 64 26888
+ 5 27696
spec 25049 26888 25055
+ 354 27600
+ 5 27699
+ 26923 27615
+ 17 27701
= 27702 25
= 27701 1
+ 354 27587
+ 64 27705
+ 26923 27602
+ 13955 27707
= 27708 24973
+ 26923 25
+ 26923 1
+ 17 27711
= 27710 27712
* 112 112
+ 27714 8
+ 27714 1
+ 5 27716
= 27715 27717
all 27718
spec 34 354 3582
spec 27719 5 27720
spec 27713 354 27721
refl 27706
law 27723
subst 27709 27705 26888 27722 27724
+ 26923 24973
+ 13955 27711
= 27726 27727
spec 27719 64 27720
spec 27728 27587 27729
subst 27704 27706 27696 27725 27730
refl 27700
law 27732
subst 27703 27699 27696 27731 27733
+ 27602 1
= 27735 27712
spec 25123 354 25124
spec 27736 27600 27737
subst 27695 27700 27697 27734 27738
subst 27695 27697 27687 27698 27739
refl 27691
law 27741
subst 27694 27690 27687 27740 27742
+ 27603 1
+ 17 27735
= 27744 27745
spec 25123 27587 25124
spec 27746 27600 27747
subst 27686 27691 27688 27743 27748
subst 27686 27688 27678 27689 27749
refl 27682
law 27751
subst 27685 27681 27678 27750 27752
+ 27604 1
+ 17 27744
= 27754 27755
spec 25123 27588 25124
spec 27756 27600 27757
subst 27677 27682 27679 27753 27758
subst 27677 27679 26892 27680 27759
refl 27673
law 27761
subst 27676 27672 26892 27760 27762
+ 27605 1
+ 13955 27754
= 27764 27765
spec 25138 27589 25139
spec 27766 27600 27767
subst 27671 27673 26893 27763 27768
refl 27667
law 27770
subst 27670 27666 26893 27769 27771
+ 27606 1
+ 13955 27764
= 27773 27774
spec 25138 27590 25139
spec 27775 27600 27776
subst 27665 27667 26894 27772 27777
refl 27661
law 27779
subst 27664 27660 26894 27778 27780
+ 27607 1
+ 13955 27773
= 27782 27783
spec 25138 27591 25139
spec 27784 27600 27785
subst 27659 27661 26895 27781 27786
refl 27655
law 27788
subst 27658 27654 26895 27787 27789
+ 27608 1
+ 13955 27782
= 27791 27792
spec 25138 27592 25139
spec 27793 27600 27794
subst 27653 27655 26896 27790 27795
refl 27649
law 27797
subst 27652 27648 26896 27796 27798
+ 27609 1
+ 354 27791
= 27800 27801
spec 27079 27593 27080
spec 27802 27600 27803
subst 27647 27649 26897 27799 27804
refl 27643
law 27806
subst 27646 27642 26897 27805 27807
+ 27610 1
+ 5 27800
= 27809 27810
spec 22 27594 22029
spec 27811 27600 27812
subst 27641 27643 26898 27808 27813
refl 27637
law 27815
subst 27640 27636 26898 27814 27816
+ 27611 1
+ 5 27809
= 27818 27819
spec 22 27595 22029
spec 27820 27600 27821
subst 27635 27637 26899 27817 27822
refl 27631
law 27824
subst 27634 27630 26899 27823 27825
+ 27612 1
+ 5 27818
= 27827 27828
spec 22 27596 22029
spec 27829 27600 27830
subst 27629 27631 26900 27826 27831
refl 27625
law 27833
subst 27628 27624 26900 27832 27834
+ 27613 1
+ 51 27827
= 27836 27837
spec 7103 27597 7104
spec 27838 27600 27839
subst 27623 27625 26901 27835 27840
refl 27619
law 27842
subst 27622 27618 26901 27841 27843
+ 27614 1
+ 51 27836
= 27845 27846
spec 7103 27598 7104
spec 27847 27600 27848
subst 27617 27619 26902 27844 27849
+ 27599 2681
+ 27614 26883
= 27852 27845
= 26883 1
* 27481 5
* 27483 17
= 27856 1
+ 64 354
+ 5 27858
spec 25049 354 25055
* 13 5
+ 734 27861
* 26728 17
+ 2805 27863
= 27864 1
+ 5 27861
+ 17 27863
= 27867 25
spec 27503 5 27505
refl 27866
law 27870
subst 27868 27861 27858 27869 27871
+ 1 27863
= 27864 27873
refl 27862
law 27875
subst 27874 734 5 3719 27876
subst 27865 27866 27859 27872 27877
spec 27519 5 27520
subst 27857 27862 27859 27878 27879
subst 27857 27859 27600 27860 27880
= 26883 2658
refl 2681
law 27883
subst 27882 9 27481 27566 27884
subst 27854 27855 27600 27881 27885
refl 27851
law 27887
subst 27853 2681 27600 27886 27888
+ 1 26883
= 26884 27890
= 26882 1
+ 26886 27591
+ 1 27893
+ 1 27894
+ 1 27895
+ 51 27896
+ 51 27897
+ 26144 27898
+ 354 27606
+ 5 27900
+ 5 27901
+ 5 27902
+ 51 27903
+ 51 27904
+ 26146 27905
= 27906 1
+ 26886 27592
+ 1 27908
+ 1 27909
+ 1 27910
+ 51 27911
+ 51 27912
+ 64 27913
+ 354 27607
+ 5 27915
+ 5 27916
+ 5 27917
+ 51 27918
+ 51 27919
+ 13955 27920
= 27921 1
+ 64 27912
+ 51 27923
+ 13955 27919
+ 51 27925
= 27926 231
= 27925 1
+ 64 27911
+ 51 27929
+ 13955 27918
+ 51 27931
= 27932 231
= 27931 1
+ 64 27910
+ 1 27935
+ 13955 27917
+ 5 27937
= 27938 8
= 27937 1
+ 64 27909
+ 1 27941
+ 13955 27916
+ 5 27943
= 27944 8
= 27943 1
+ 64 27908
+ 1 27947
+ 13955 27915
+ 5 27949
= 27950 8
spec 27194 27592 27195
refl 27948
law 27953
subst 27951 27947 27594 27952 27954
spec 24975 27908 24978
subst 27946 27948 27595 27955 27956
refl 27942
law 27958
subst 27945 27941 27595 27957 27959
spec 24975 27909 24978
subst 27940 27942 27596 27960 27961
refl 27936
law 27963
subst 27939 27935 27596 27962 27964
spec 24975 27910 24978
subst 27934 27936 27597 27965 27966
refl 27930
law 27968
subst 27933 27929 27597 27967 27969
spec 24985 27911 24986
subst 27928 27930 27598 27970 27971
refl 27924
law 27973
subst 27927 27923 27598 27972 27974
spec 24985 27912 24986
subst 27922 27924 27599 27975 27976
+ 64 27898
+ 64 27978
+ 13955 27905
+ 13955 27980
= 27981 24973
= 27980 1
+ 64 27897
+ 51 27984
+ 13955 27904
+ 51 27986
= 27987 231
= 27986 1
+ 64 27896
+ 51 27990
+ 13955 27903
+ 51 27992
= 27993 231
= 27992 1
+ 64 27895
+ 1 27996
+ 13955 27902
+ 5 27998
= 27999 8
= 27998 1
+ 64 27894
+ 1 28002
+ 13955 27901
+ 5 28004
= 28005 8
= 28004 1
+ 64 27893
+ 1 28008
+ 13955 27900
+ 5 28010
= 28011 8
spec 27194 27591 27195
refl 28009
law 28014
subst 28012 28008 27908 28013 28015
spec 24975 27893 24978
subst 28007 28009 27909 28016 28017
refl 28003
law 28019
subst 28006 28002 27909 28018 28020
spec 24975 27894 24978
subst 28001 28003 27910 28021 28022
refl 27997
law 28024
subst 28000 27996 27910 28023 28025
spec 24975 27895 24978
subst 27995 27997 27911 28026 28027
refl 27991
law 28029
subst 27994 27990 27911 28028 28030
spec 24985 27896 24986
subst 27989 27991 27912 28031 28032
refl 27985
law 28034
subst 27988 27984 27912 28033 28035
spec 24985 27897 24986
subst 27983 27985 27913 28036 28037
refl 27979
law 28039
subst 27982 27978 27913 28038 28040
+ 26146 1
+ 13955 24973
= 28042 28043
spec 25138 64 25139
spec 28044 27898 28045
subst 27907 27979 27914 28041 28046
subst 27907 27914 27599 27977 28047
+ 26144 2679
+ 26146 24876
= 28050 28042
= 24876 1
+ 51 27481
* 27481 28053
+ 51 27483
* 27483 28055
= 28056 1
+ 64 27588
+ 64 28058
+ 26886 28059
+ 1 28060
+ 1 28061
+ 28053 28062
+ 13955 27603
+ 13955 28064
+ 354 28065
+ 5 28066
+ 5 28067
+ 28055 28068
= 28069 1
+ 27481 28062
+ 51 28071
+ 27483 28068
+ 51 28073
= 28074 231
= 28073 1
+ 13 28062
+ 51 28077
+ 26728 28068
+ 51 28079
= 28080 231
= 28079 1
+ 5 28062
+ 1 28083
+ 17 28068
+ 5 28085
= 28086 8
= 28085 1
+ 5 28061
+ 1 28089
+ 17 28067
+ 5 28091
= 28092 8
= 28091 1
+ 5 28060
+ 1 28095
+ 17 28066
+ 5 28097
= 28098 8
= 28097 1
+ 5 28059
+ 26886 28101
+ 17 28065
+ 354 28103
= 28104 26961
= 28103 1
+ 5 28058
+ 64 28107
+ 17 28064
+ 13955 28109
= 28110 24973
spec 25049 27588 25055
refl 28108
law 28113
subst 28111 28107 27590 28112 28114
spec 25049 28058 25055
subst 28106 28108 27591 28115 28116
refl 28102
law 28118
subst 28105 28101 27591 28117 28119
spec 27301 28059 27302
subst 28100 28102 27893 28120 28121
refl 28096
law 28123
subst 28099 28095 27893 28122 28124
spec 32 28060 25065
subst 28094 28096 27894 28125 28126
refl 28090
law 28128
subst 28093 28089 27894 28127 28129
spec 32 28061 25065
subst 28088 28090 27895 28130 28131
refl 28084
law 28133
subst 28087 28083 27895 28132 28134
spec 27537 28062 27538
subst 28082 28084 27896 28135 28136
refl 28078
law 28138
subst 28081 28077 27896 28137 28139
+ 27483 1
+ 51 27536
= 28141 28142
spec 7103 13 7104
spec 28143 28062 28144
subst 28076 28078 27897 28140 28145
refl 28072
law 28147
subst 28075 28071 27897 28146 28148
+ 28055 1
+ 51 28141
= 28150 28151
spec 7103 27481 7104
spec 28152 28062 28153
subst 28070 28072 27898 28149 28154
* 51 28053
* 13 28053
+ 28156 28157
* 51 28055
* 26728 28055
+ 28159 28160
= 28161 1
+ 28053 28157
+ 28055 28160
= 28164 28150
= 28160 1
+ 1 27147
+ 28167 28058
+ 5 27153
+ 28169 28064
= 28170 1
+ 27147 28058
+ 1 28172
+ 27153 28064
+ 5 28174
= 28175 8
= 28174 1
+ 27146 28058
+ 1 28178
+ 27152 28064
+ 5 28180
= 28181 8
+ 27152 1
= 28183 27193
spec 27079 64 27080
spec 28184 28058 28185
refl 28179
law 28187
subst 28182 28178 28060 28186 28188
+ 27153 1
+ 5 28183
= 28190 28191
spec 22 27146 22029
spec 28192 28058 28193
subst 28177 28179 28061 28189 28194
refl 28173
law 28196
subst 28176 28172 28061 28195 28197
+ 28169 1
+ 5 28190
= 28199 28200
spec 22 27147 22029
spec 28201 28058 28202
subst 28171 28173 28062 28198 28203
* 1 28053
* 5 28053
+ 28205 28206
* 5 28055
* 17 28055
+ 28208 28209
= 28210 1
+ 28167 28206
+ 28169 28209
= 28213 28199
= 28209 1
+ 5 27600
spec 25049 27587 25055
* 5 27481
+ 3645 28218
* 17 27483
+ 3647 28220
= 28221 1
+ 5 28218
+ 17 28220
= 28224 25
= 28220 1
* 5 13
+ 3645 28227
* 17 26728
+ 3647 28229
= 28230 1
+ 5 28227
+ 17 28229
= 28233 25
= 28229 1
+ 59 354
+ 69 26923
+ 1 26923
= 28237 28238
refl 28236
law 28240
subst 28239 59 64 25363 28241
spec 72 5 26181
subst 28235 28236 27858 28242 28243
refl 28232
law 28245
subst 28234 28227 27858 28244 28246
+ 1 28229
= 28230 28248
refl 28228
law 28250
subst 28249 3645 5 3652 28251
subst 28231 28232 27859 28247 28252
spec 3658 13 3664
subst 28226 28228 27859 28253 28254
subst 28226 27859 27600 27860 28255
refl 28223
law 28257
subst 28225 28218 27600 28256 28258
+ 1 28220
= 28221 28260
refl 28219
law 28262
subst 28261 3645 5 3652 28263
subst 28222 28223 28216 28259 28264
spec 3658 27481 3664
subst 28215 28219 28216 28265 28266
subst 28215 28216 28058 28217 28267
refl 28212
law 28269
subst 28214 28206 28058 28268 28270
+ 1 28209
= 28210 28272
= 28208 1
* 1 27481
+ 52 28275
* 5 27483
+ 3645 28277
= 28278 1
+ 1 28275
+ 5 28277
= 28281 8
= 28277 1
* 1 13
+ 52 28284
* 5 26728
+ 3645 28286
= 28287 1
+ 1 28284
+ 5 28286
= 28290 8
* 5 8
+ 354 59
= 28292 28293
spec 74 1 3582
spec 73 1 28295
spec 28294 5 28296
refl 28289
law 28298
subst 28291 28284 27146 28297 28299
+ 1 28286
= 28287 28301
spec 53 1 3582
refl 28285
law 28304
subst 28302 52 1 28303 28305
subst 28288 28289 27147 28300 28306
= 25342 25355
spec 73 51 28295
spec 28308 13 28309
subst 28283 28285 27147 28307 28310
refl 28280
law 28312
subst 28282 28275 27147 28311 28313
+ 1 28277
= 28278 28315
refl 28276
law 28317
subst 28316 52 1 28303 28318
subst 28279 28280 28167 28314 28319
spec 28308 27481 28309
subst 28274 28276 28167 28320 28321
refl 28207
law 28323
subst 28273 28205 28167 28322 28324
subst 28211 28212 28168 28271 28325
spec 27503 28053 27505
subst 28166 28207 28168 28326 28327
subst 28166 28168 28062 28204 28328
refl 28163
law 28330
subst 28165 28157 28062 28329 28331
+ 1 28160
= 28161 28333
= 28159 1
* 51 27481
+ 4933 28336
* 51 27483
+ 4933 28338
= 28339 1
+ 51 28336
+ 51 28338
= 28342 231
= 28338 1
* 51 13
+ 4933 28345
* 51 26728
+ 4933 28347
= 28348 1
+ 51 28345
+ 51 28347
= 28351 231
= 28347 1
+ 55 734
+ 734 2805
= 28355 1
+ 5 2805
= 28357 8
refl 25410
law 28359
subst 28358 734 5 3719 28360
= 28355 25228
refl 28354
law 28363
subst 28362 55 1 22476 28364
subst 28356 25410 13 28361 28365
spec 7138 5 24395
subst 28353 28354 13 28366 28367
refl 28350
law 28369
subst 28352 28345 13 28368 28370
+ 1 28347
= 28348 28372
refl 28346
law 28374
subst 28373 4933 51 5010 28375
subst 28349 28350 27481 28371 28376
spec 7135 13 7141
subst 28344 28346 27481 28377 28378
refl 28341
law 28380
subst 28343 28336 27481 28379 28381
+ 1 28338
= 28339 28383
refl 28337
law 28385
subst 28384 4933 51 5010 28386
subst 28340 28341 28053 28382 28387
spec 7135 27481 7141
subst 28335 28337 28053 28388 28389
refl 28158
law 28391
subst 28334 28156 28053 28390 28392
subst 28162 28163 28063 28332 28393
spec 27519 28053 27520
subst 28057 28158 28063 28394 28395
subst 28057 28063 27898 28155 28396
* 27481 2678
* 27483 24862
= 28399 27517
= 24862 1
+ 27481 51
+ 27483 51
= 28403 1
+ 51 27525
+ 51 27526
= 28406 231
refl 28405
law 28408
subst 28407 27525 27481 27541 28409
spec 28143 51 28144
subst 28404 28405 28053 28410 28411
s 27481
= 1 28403
+ 27481 0
s 28415
+ 27483 0
s 28417
= 28418 193
add0 27481
law 28420
refl 28416
law 28422
subst 28419 28415 27481 28421 28423
addS 27481 0
law 28425
subst 28404 28416 28413 28424 28426
refl 28402
law 28428
subst 28414 28402 28413 28427 28429
= 24862 193
refl 2678
law 28432
subst 28431 9 27481 27566 28433
subst 28401 28413 28402 28430 28434
subst 28401 28402 28053 28412 28435
refl 28398
law 28437
subst 28400 2678 28053 28436 28438
* 1 24862
= 24876 28440
refl 2679
law 28442
subst 28441 9 27481 27566 28443
subst 28052 28398 28054 28439 28444
subst 28052 28054 27898 28397 28445
refl 28049
law 28447
subst 28051 2679 27898 28446 28448
+ 1 24876
= 26882 28450
= 26715 1
* 24907 1
* 24926 5
= 28454 1
spec 25386 1 25392
subst 28455 26167 26144 26180 28456
= 26715 64
refl 2677
law 28459
subst 28458 2559 24907 25486 28460
subst 28452 28453 26144 28457 28461
refl 2680
law 28463
subst 28451 2677 26144 28462 28464
subst 27892 28049 27899 28449 28465
subst 27892 27899 27599 28048 28466
refl 2682
law 28468
subst 27891 2680 27599 28467 28469
subst 26885 27851 27601 27889 28470
subst 26885 27601 26902 27850 28471
subst 26885 26902 2687 27586 28472
gen 28473
gen 28474
mp 2690 26881 28475
intro 28476
= 26712 1
= 1 26713
= 26713 1
+ 25797 5
+ 25802 17
= 28482 1
+ 25796 5
+ 51 28484
+ 25801 17
+ 51 28486
= 28487 231
= 28486 1
+ 25795 5
+ 1 28490
+ 25800 17
+ 5 28492
= 28493 8
= 28492 1
+ 25794 5
+ 1 28496
+ 25799 17
+ 5 28498
= 28499 8
= 28498 1
+ 25323 5
+ 64 28502
+ 25325 17
+ 13955 28504
= 28505 24973
spec 25338 5 25339
refl 28503
law 28508
subst 28506 28502 24921 28507 28509
spec 25951 5 25952
subst 28501 28503 24922 28510 28511
refl 28497
law 28513
subst 28500 28496 24922 28512 28514
spec 25961 5 25962
subst 28495 28497 24923 28515 28516
refl 28491
law 28518
subst 28494 28490 24923 28517 28519
spec 25971 5 25972
subst 28489 28491 25870 28520 28521
refl 28485
law 28523
subst 28488 28484 25870 28522 28524
spec 25981 5 25982
subst 28483 28485 25871 28525 28526
= 26713 42
refl 2673
law 28529
subst 28528 2672 25797 26300 28530
subst 28480 28481 25871 28527 28531
subst 28479 2673 25871 28532 28530
+ 24924 1
+ 24930 5
= 28535 1
+ 24923 1
+ 51 28537
+ 24929 5
+ 51 28539
= 28540 231
= 28539 1
+ 24922 1
+ 1 28543
+ 24928 5
+ 5 28545
= 28546 8
= 28545 1
+ 1 24921
+ 64 28549
spec 24975 24921 24978
+ 24921 1
+ 64 28552
+ 24927 5
+ 13955 28554
= 28555 24973
= 28554 1
+ 1 24907
+ 64 28558
spec 24975 24907 24978
+ 64 26120
+ 24926 5
+ 13955 28562
= 28563 24973
= 28562 1
+ 5 13
spec 32 5 25065
+ 17 18
= 28568 25
refl 26121
law 28570
subst 28569 8 13 27561 28571
spec 25121 1 25125
subst 28565 26121 28566 28572 28573
subst 28565 28566 28558 28567 28574
refl 28561
law 28576
subst 28564 26120 28558 28575 28577
spec 25134 1 25140
subst 28557 28561 28559 28578 28579
subst 28557 28559 28549 28560 28580
refl 28553
law 28582
subst 28556 28552 28549 28581 28583
spec 25149 1 25150
subst 28548 28553 28550 28584 28585
subst 28548 28550 24923 28551 28586
refl 28544
law 28588
subst 28547 28543 24923 28587 28589
spec 25159 1 25160
subst 28542 28544 25870 28590 28591
refl 28538
law 28593
subst 28541 28537 25870 28592 28594
spec 25169 1 25170
subst 28536 28538 25871 28595 28596
= 26712 13
refl 2670
law 28599
subst 28598 2669 24924 25495 28600
subst 28478 28534 25871 28597 28601
subst 28478 25871 2673 28533 28602
gen 28603
gen 28604
mp 2676 28477 28605
intro 28606
+ 2648 2650
+ 2655 28608
+ 2659 28608
= 28609 28610
* 5 6
+ 26752 28612
+ 28613 13955
+ 28614 1
* 3124 17
* 5 112
+ 28616 28617
+ 28618 1
= 28615 28619
= 28614 28618
imp 28620 28621
* 2204 127
* 17 168
+ 28623 28624
+ 28625 13996
+ 28626 1
= 28627 8
= 28626 5
imp 28628 28629
all 28630
spec 40 2655 3582
spec 28631 2659 28632
spec 28622 28608 28633
+ 3635 26755
+ 28614 28635
= 28636 1
+ 2653 2650
+ 64 2648
+ 2644 28639
+ 28638 28640
+ 26752 26755
+ 13955 3635
+ 28612 28643
+ 28642 28644
= 28645 1
* 2642 5
+ 28647 2643
+ 2658 2646
+ 2644 28649
+ 28648 28650
* 2128 127
+ 26758 28652
* 5 379
+ 28617 28654
+ 28612 28655
+ 28653 28656
= 28657 1
+ 28647 2658
+ 28659 2647
+ 26758 28617
+ 28652 28612
+ 28662 28654
+ 28661 28663
= 28664 1
+ 28659 2651
+ 2116 3635
+ 28667 26755
+ 28661 28668
= 28669 1
* 127 127
+ 28671 28671
+ 3635 28672
+ 3635 28673
+ 5 28674
+ 5 28675
+ 2648 28676
+ 2658 28677
+ 28618 28635
= 1 28679
= 28679 1
+ 3635 3635
+ 5 28682
+ 5 28683
+ 2658 28684
+ 2648 28672
+ 28685 28686
+ 3648 3648
+ 17 28688
+ 17 28689
+ 28617 28690
* 379 379
+ 28692 28692
+ 3635 28693
+ 28691 28694
= 28695 1
+ 28684 28686
+ 2658 28697
+ 28690 28694
+ 28617 28699
+ 28617 1
= 28700 28701
= 28699 1
+ 2648 28675
+ 5 28704
+ 3635 1
+ 17 28706
+ 3635 25
= 28707 28708
spec 25053 2648 25054
spec 28709 28675 28710
+ 28683 28686
+ 5 28712
+ 28689 28694
+ 17 28714
= 28715 25
= 28714 1
+ 2648 28674
+ 5 28718
spec 28709 28674 28710
+ 28682 28686
+ 5 28721
+ 28688 28694
+ 17 28723
= 28724 25
= 28723 1
+ 2648 28673
+ 3635 28727
+ 3648 28706
+ 3648 1
+ 3635 28730
= 28729 28731
+ 7006 8
+ 7006 1
+ 5 28734
= 28733 28735
all 28736
spec 34 3635 3582
spec 28737 2648 28738
spec 28732 28673 28739
+ 3635 28686
+ 3635 28741
+ 3648 28694
+ 3648 28743
= 28744 28730
spec 28732 28672 28739
refl 28742
law 28747
subst 28745 28741 28727 28746 28748
+ 28688 1
+ 3648 28730
= 28750 28751
+ 7006 5
+ 28753 1
= 28754 28733
all 28755
spec 23 3635 3582
spec 28756 3635 28757
spec 28752 28686 28758
subst 28726 28742 28728 28749 28759
subst 28726 28728 28718 28740 28760
refl 28722
law 28762
subst 28725 28721 28718 28761 28763
+ 28689 1
+ 17 28750
= 28765 28766
spec 25123 28682 25124
spec 28767 28686 28768
subst 28717 28722 28719 28764 28769
subst 28717 28719 28704 28720 28770
refl 28713
law 28772
subst 28716 28712 28704 28771 28773
+ 28690 1
+ 17 28765
= 28775 28776
spec 25123 28683 25124
spec 28777 28686 28778
subst 28703 28713 28705 28774 28779
subst 28703 28705 28677 28711 28780
refl 28698
law 28782
subst 28702 28697 28677 28781 28783
+ 28691 1
+ 28617 28775
= 28785 28786
* 17 127
+ 28788 5
+ 28789 1
+ 28788 8
= 28790 28791
all 28792
spec 23 2658 3582
spec 28793 28684 28794
spec 28787 28686 28795
subst 28696 28698 28678 28784 28796
+ 28685 28608
+ 28691 28635
= 28799 28785
= 28635 28706
= 26755 1
+ 127 127
* 28803 127
+ 379 379
* 28805 1
+ 3709 3709
= 28806 28807
+ 527 5
* 28809 1
+ 13928 59
= 28810 28811
all 28812
spec 80 127 3582
spec 28813 127 28814
spec 28808 127 28815
= 26755 3710
= 2128 1
* 7070 127
* 7070 379
= 28820 1
+ 3853 3853
+ 4786 4786
= 28823 1
+ 127 3853
+ 379 4786
= 28826 2820
refl 28825
law 28828
subst 28827 3853 127 9852 28829
+ 1 4786
= 28823 28831
refl 28822
law 28833
subst 28832 3853 127 9852 28834
subst 28824 28825 28803 28830 28835
spec 7155 127 7156
subst 28821 28822 28803 28836 28837
= 2128 3710
refl 2642
law 28840
subst 28839 732 7070 7208 28841
subst 28818 28819 28803 28838 28842
refl 2650
law 28844
subst 28817 2642 28803 28843 28845
subst 28802 28804 28672 28816 28846
refl 28608
law 28848
subst 28801 2650 28672 28847 28849
refl 28798
law 28851
subst 28800 28608 28686 28850 28852
+ 1 28635
= 28679 28854
= 28618 1
+ 28684 2658
+ 28690 28617
= 28858 1
+ 2658 28683
+ 5 28860
+ 17 28701
+ 28617 25
= 28862 28863
spec 25053 2658 25054
spec 28864 28683 28865
+ 28683 2658
+ 5 28867
+ 28689 28617
+ 17 28869
= 28870 25
= 28869 1
+ 2658 28682
+ 5 28873
spec 28864 28682 28865
+ 28682 2658
+ 5 28876
+ 28688 28617
+ 17 28878
= 28879 25
= 28878 1
+ 2658 3635
+ 3635 28882
+ 3648 28701
+ 28617 28730
= 28884 28885
spec 28737 2658 28738
spec 28886 3635 28887
+ 3635 2658
+ 3635 28889
+ 3648 28617
+ 3648 28891
= 28892 28730
= 28730 3650
spec 15 3635 3582
spec 28894 2658 28895
refl 28890
law 28897
subst 28893 28889 28882 28896 28898
spec 28752 2658 28758
subst 28881 28890 28883 28899 28900
subst 28881 28883 28873 28888 28901
refl 28877
law 28903
subst 28880 28876 28873 28902 28904
spec 28767 2658 28768
subst 28872 28877 28874 28905 28906
subst 28872 28874 28860 28875 28907
refl 28868
law 28909
subst 28871 28867 28860 28908 28910
spec 28777 2658 28778
subst 28859 28868 28861 28911 28912
subst 28859 28861 28685 28866 28913
+ 1 28617
= 28618 28915
= 28616 1
+ 51 28803
+ 51 28918
* 28919 5
+ 51 28805
+ 51 28921
* 28922 17
= 28923 1
* 28918 5
+ 734 28925
* 28921 17
+ 2805 28927
= 28928 1
+ 5 28925
+ 17 28927
= 28931 25
= 28927 1
* 28803 5
+ 734 28934
* 28805 17
+ 2805 28936
= 28937 1
+ 5 28934
+ 17 28936
= 28940 25
= 28936 1
+ 3464 3464
+ 3703 3703
= 28944 1
+ 3635 3464
+ 3648 3703
= 28947 28730
refl 28946
law 28949
subst 28948 3464 3635 3713 28950
= 28944 3717
refl 28943
law 28953
subst 28952 3464 3635 3713 28954
subst 28945 28946 28682 28951 28955
spec 28808 5 28815
subst 28942 28943 28682 28956 28957
refl 28939
law 28959
subst 28941 28934 28682 28958 28960
+ 1 28936
= 28937 28962
refl 28935
law 28964
subst 28963 734 5 3719 28965
subst 28938 28939 28683 28961 28966
* 28921 1
+ 55 28806
= 28968 28969
spec 3731 28803 3732
spec 28970 5 28971
subst 28933 28935 28683 28967 28972
refl 28930
law 28974
subst 28932 28925 28683 28973 28975
+ 1 28927
= 28928 28977
refl 28926
law 28979
subst 28978 734 5 3719 28980
subst 28929 28930 28684 28976 28981
* 28922 1
+ 55 28968
= 28983 28984
spec 3731 28918 3732
spec 28985 5 28986
subst 28924 28926 28684 28982 28987
= 28616 2658
= 3124 1
* 7070 3640
* 7070 3642
= 28992 1
+ 3640 3640
+ 3642 3642
= 28995 1
+ 127 3640
+ 51 28997
+ 379 3642
+ 51 28999
= 29000 231
+ 379 231
+ 51 2820
= 29002 29003
+ 527 8
+ 5 1030
= 29005 29006
all 29007
spec 34 127 3582
spec 29008 51 29009
spec 29004 127 29010
refl 28998
law 29012
subst 29001 28997 28918 29011 29013
+ 3642 1
= 29015 29003
spec 7103 127 7104
spec 29016 3640 29017
subst 28996 28998 28919 29014 29018
* 51 3640
+ 29020 29020
* 51 3642
+ 29022 29022
= 29023 1
+ 3640 29020
+ 3642 29022
= 29026 29015
= 29022 1
+ 4933 3853
+ 4933 4786
= 29030 1
+ 51 3853
+ 51 4786
= 29033 231
refl 29032
law 29035
subst 29034 3853 127 9852 29036
= 29030 28831
refl 29029
law 29039
subst 29038 4933 51 5010 29040
subst 29031 29032 3640 29037 29041
spec 7135 127 7141
subst 29028 29029 3640 29042 29043
refl 29025
law 29045
subst 29027 29020 3640 29044 29046
+ 1 29022
= 29023 29048
refl 29021
law 29050
subst 29049 29020 3640 29044 29051
subst 29024 29025 28994 29047 29052
spec 7155 3640 7156
subst 28993 29021 28994 29053 29054
subst 28993 28994 28919 29019 29055
* 7070 576
* 7070 578
= 29058 7153
refl 29057
law 29060
subst 29059 576 3640 3693 29061
* 1 578
= 3124 29063
refl 2656
law 29065
subst 29064 732 7070 7208 29066
subst 28990 29057 28991 29062 29067
subst 28990 28991 28919 29056 29068
refl 2657
law 29070
subst 28989 2656 28919 29069 29071
subst 28917 28920 28684 28988 29072
refl 2659
law 29074
subst 28916 2657 28684 29073 29075
subst 28856 28857 28685 28914 29076
refl 28610
law 29078
subst 28855 2659 28685 29077 29079
subst 28681 28798 28687 28853 29080
subst 28681 28687 28678 28797 29081
subst 28680 28610 28678 29082 29079
+ 5 28672
+ 5 29084
+ 2648 29085
+ 28873 29086
+ 28617 28688
+ 17 28693
+ 17 29089
+ 3635 29090
+ 29088 29091
= 29092 1
+ 28682 29086
+ 2658 29094
+ 28688 29091
+ 28617 29096
= 29097 28701
= 29096 1
+ 5 28673
+ 5 29100
+ 2648 29101
+ 3635 29102
+ 3648 28693
+ 17 29104
+ 17 29105
+ 3635 29106
+ 3648 29107
= 29108 1
+ 3635 29101
+ 2648 29110
+ 3648 29106
+ 3635 29112
= 29113 28706
= 29112 1
+ 3635 29100
+ 5 29116
+ 3648 29105
+ 17 29118
= 29119 25
+ 3648 25
+ 17 28730
= 29121 29122
spec 28737 5 28738
spec 29123 28673 29124
refl 29117
law 29126
subst 29120 29116 28675 29125 29127
spec 29123 29100 29124
subst 29115 29117 28676 29128 29129
refl 29111
law 29131
subst 29114 29110 28676 29130 29132
spec 28732 29101 28739
subst 29109 29111 28677 29133 29134
+ 3635 29086
+ 3635 29136
+ 3648 29091
+ 3648 29138
= 29139 28730
= 29138 1
+ 3635 29085
+ 2648 29142
+ 3648 29090
+ 3635 29144
= 29145 28706
= 29144 1
+ 3635 29084
+ 5 29148
+ 3648 29089
+ 17 29150
= 29151 25
spec 29123 28672 29124
refl 29149
law 29154
subst 29152 29148 29100 29153 29155
spec 29123 29084 29124
subst 29147 29149 29101 29156 29157
refl 29143
law 29159
subst 29146 29142 29101 29158 29160
spec 28732 29085 28739
subst 29141 29143 29102 29161 29162
refl 29137
law 29164
subst 29140 29136 29102 29163 29165
spec 28752 29086 28758
subst 29099 29137 29103 29166 29167
subst 29099 29103 28677 29135 29168
refl 29095
law 29170
subst 29098 29094 28677 29169 29171
+ 29088 1
+ 28617 28750
= 29173 29174
spec 28793 28682 28794
spec 29175 29086 29176
subst 29093 29095 28678 29172 29177
+ 28873 2651
+ 29088 28668
= 29180 29173
= 28668 1
+ 2648 24907
+ 29183 28672
+ 3635 24926
+ 29185 28693
= 29186 1
+ 24907 28672
+ 2648 29188
+ 24926 28693
+ 3635 29190
= 29191 28706
spec 25121 28672 25125
refl 29189
law 29194
subst 29192 29188 29085 29193 29195
+ 29185 1
+ 3635 25119
= 29197 29198
+ 3648 5
+ 29200 1
+ 3648 8
= 29201 29202
all 29203
spec 23 2648 3582
spec 29204 24907 29205
spec 29199 28672 29206
subst 29187 29189 29086 29196 29207
+ 29183 2650
+ 29185 26755
= 29210 29197
refl 29209
law 29212
subst 29211 2650 28672 28847 29213
+ 1 26755
= 28668 29215
= 28667 1
+ 24907 2648
+ 24926 3635
= 29219 1
+ 2648 5
+ 5 29221
spec 28709 5 28710
+ 5 2648
+ 5 29224
+ 17 3635
+ 17 29226
= 29227 25
spec 25352 2648 25353
refl 29225
law 29230
subst 29228 29224 29221 29229 29231
spec 25121 2648 25125
subst 29220 29225 29222 29232 29233
subst 29220 29222 29183 29223 29234
+ 1 3635
= 28667 29236
refl 2649
law 29238
subst 29237 2559 24907 25486 29239
subst 29217 29218 29183 29235 29240
refl 2651
law 29242
subst 29216 2649 29183 29241 29243
subst 29182 29209 29184 29214 29244
subst 29182 29184 29086 29208 29245
refl 29179
law 29247
subst 29181 2651 29086 29246 29248
+ 1 28668
= 28669 29250
= 28661 1
= 28661 28915
= 26758 1
= 26758 2658
refl 28647
law 29256
subst 29255 2642 28803 28843 29257
subst 29254 28934 28682 28958 29258
refl 28659
law 29260
subst 29253 28647 28682 29259 29261
subst 29252 28876 28873 28902 29262
refl 28666
law 29264
subst 29251 28659 28873 29263 29265
subst 28670 29179 29087 29249 29266
subst 28670 29087 28678 29178 29267
subst 28670 28678 28610 29083 29268
+ 28661 1
= 29270 28669
= 1 28663
refl 2647
law 29273
subst 29272 2647 2651 3582 29274
subst 29271 2651 2647 29275 29265
subst 28665 28666 28610 29269 29276
+ 3846 3846
+ 3635 29278
+ 3635 29279
+ 2646 29280
+ 2658 29281
+ 26886 29282
+ 1 29283
= 1 28664
+ 2646 29278
+ 26886 29286
+ 1 29287
+ 28873 29288
+ 3883 3883
+ 28654 29290
+ 354 29291
+ 5 29292
+ 29088 29293
= 29294 1
+ 26886 29281
+ 1 29296
+ 2658 29297
+ 3648 29290
+ 3648 29299
+ 28654 29300
+ 354 29301
+ 5 29302
+ 28617 29303
= 29304 1
+ 2658 29296
+ 1 29306
+ 28617 29302
+ 5 29308
= 29309 8
+ 28617 26961
+ 354 28701
= 29311 29312
+ 28788 1
+ 5 29314
= 28791 29315
all 29316
spec 34 2658 3582
spec 29317 26886 29318
spec 29313 29281 29319
refl 29307
law 29321
subst 29310 29306 29283 29320 29322
+ 28617 8
+ 5 28701
= 29324 29325
spec 29317 1 29318
spec 29326 29296 29327
subst 29305 29307 29284 29323 29328
+ 28682 29288
+ 2658 29330
+ 28688 29293
+ 28617 29332
= 29333 28701
= 29332 1
+ 2646 29279
+ 26886 29336
+ 1 29337
+ 3635 29338
+ 28654 29299
+ 354 29340
+ 5 29341
+ 3648 29342
= 29343 1
+ 3635 29337
+ 1 29345
+ 3648 29341
+ 5 29347
= 29348 8
= 29347 1
+ 3635 29336
+ 26886 29351
+ 3648 29340
+ 354 29353
= 29354 26961
+ 28654 1
+ 3648 29356
+ 28654 28730
= 29357 29358
spec 28737 2646 28738
spec 29359 29279 29360
refl 29352
law 29362
subst 29355 29351 29281 29361 29363
+ 3648 26961
+ 354 28730
= 29365 29366
spec 28737 26886 28738
spec 29367 29336 29368
subst 29350 29352 29296 29364 29369
refl 29346
law 29371
subst 29349 29345 29296 29370 29372
+ 5 28730
= 29202 29374
spec 28737 1 28738
spec 29375 29337 29376
subst 29344 29346 29297 29373 29377
+ 3635 29288
+ 3635 29379
+ 3648 29293
+ 3648 29381
= 29382 28730
= 29381 1
+ 3635 29287
+ 1 29385
+ 3648 29292
+ 5 29387
= 29388 8
= 29387 1
+ 3635 29286
+ 26886 29391
+ 3648 29291
+ 354 29393
= 29394 26961
spec 29359 29278 29360
refl 29392
law 29397
subst 29395 29391 29336 29396 29398
spec 29367 29286 29368
subst 29390 29392 29337 29399 29400
refl 29386
law 29402
subst 29389 29385 29337 29401 29403
spec 29375 29287 29376
subst 29384 29386 29338 29404 29405
refl 29380
law 29407
subst 29383 29379 29338 29406 29408
spec 28752 29288 28758
subst 29335 29380 29339 29409 29410
subst 29335 29339 29297 29378 29411
refl 29331
law 29413
subst 29334 29330 29297 29412 29414
spec 29175 29288 29176
subst 29295 29331 29298 29415 29416
subst 29295 29298 29284 29329 29417
+ 28873 2647
+ 29088 28663
= 29420 29173
= 28663 1
+ 26886 29278
+ 1 29423
+ 29424 2646
+ 354 29290
+ 5 29426
+ 29427 28654
= 29428 1
+ 29423 2646
+ 1 29430
+ 29426 28654
+ 5 29432
= 29433 8
= 29432 1
+ 29278 2646
+ 26886 29436
+ 29290 28654
+ 354 29438
= 29439 26961
= 29438 1
+ 2646 3846
+ 3846 29442
+ 3883 29356
+ 28654 10809
= 29444 29445
spec 21716 2646 21717
spec 29446 3846 29447
+ 3846 2646
+ 3846 29449
+ 3883 28654
+ 3883 29451
= 29452 10809
= 10809 3885
spec 15 3846 3582
spec 29454 2646 29455
refl 29450
law 29457
subst 29453 29449 29442 29456 29458
+ 29290 1
+ 3883 10809
= 29460 29461
spec 11591 3846 11592
spec 29462 2646 29463
subst 29441 29450 29443 29459 29464
subst 29441 29443 29286 29448 29465
refl 29437
law 29467
subst 29440 29436 29286 29466 29468
+ 29426 1
+ 354 29460
= 29470 29471
spec 27079 29278 27080
spec 29472 2646 29473
subst 29435 29437 29287 29469 29474
refl 29431
law 29476
subst 29434 29430 29287 29475 29477
+ 29427 1
+ 5 29470
= 29479 29480
spec 22 29423 22029
spec 29481 2646 29482
subst 29429 29431 29288 29478 29483
+ 1 28654
= 28663 29485
= 28662 1
+ 1 26886
+ 29278 29488
+ 29290 27587
= 29490 1
+ 26886 3846
+ 1 29492
+ 3846 29493
+ 354 3883
+ 5 29495
+ 3883 29496
= 29497 1
+ 3846 29492
+ 1 29499
+ 3883 29495
+ 5 29501
= 29502 8
+ 3883 26961
+ 354 10809
= 29504 29505
spec 21716 26886 21717
spec 29506 3846 29507
refl 29500
law 29509
subst 29503 29499 29423 29508 29510
+ 3883 8
+ 5 10809
= 29512 29513
spec 21716 1 21717
spec 29514 29492 29515
subst 29498 29500 29424 29511 29516
+ 3846 29488
+ 3846 29518
+ 3883 27587
+ 3883 29520
= 29521 10809
= 29520 1
+ 3846 26886
+ 1 29524
+ 3883 354
+ 5 29526
= 29527 8
spec 29454 26886 29455
refl 29525
law 29530
subst 29528 29524 29492 29529 29531
spec 29514 26886 29515
subst 29523 29525 29493 29532 29533
refl 29519
law 29535
subst 29522 29518 29493 29534 29536
spec 29462 29488 29463
subst 29491 29519 29494 29537 29538
subst 29491 29494 29424 29517 29539
+ 29278 2644
+ 29290 28612
= 29542 29460
= 28612 1
* 1 231
* 5 3727
= 29546 1
+ 52 26886
+ 3645 354
+ 1 354
= 29549 29550
refl 29548
law 29552
subst 29551 52 1 28303 29553
spec 28308 1 28309
subst 29547 29548 29488 29554 29555
= 28612 59
refl 2644
law 29558
subst 29557 193 231 25453 29559
subst 29544 29545 29488 29556 29560
refl 29541
law 29562
subst 29543 2644 29488 29561 29563
+ 1 28612
= 28662 29565
= 28652 1
* 28803 112
* 28805 127
= 29569 1
+ 3454 3454
+ 3854 3854
= 29572 1
+ 3846 3454
+ 3883 3854
= 29575 10809
refl 29574
law 29577
subst 29576 3454 3846 3860 29578
= 29572 3864
refl 29571
law 29581
subst 29580 3454 3846 3860 29582
subst 29573 29574 29278 29579 29583
spec 28808 112 28815
subst 29570 29571 29278 29584 29585
= 28652 2646
refl 2643
law 29588
subst 29587 2642 28803 28843 29589
subst 29567 29568 29278 29586 29590
refl 2645
law 29592
subst 29566 2643 29278 29591 29593
subst 29487 29541 29489 29564 29594
subst 29487 29489 29424 29540 29595
subst 29486 2645 29424 29596 29274
subst 29422 29425 29288 29484 29597
refl 29419
law 29599
subst 29421 2647 29288 29598 29600
+ 1 28663
= 28664 29602
refl 28660
law 29604
subst 29603 28659 28873 29263 29605
subst 28665 29419 29289 29601 29606
subst 28665 29289 29284 29418 29607
subst 29285 28660 29284 29608 29605
+ 26886 28649
+ 1 29610
+ 29280 29611
+ 354 28655
+ 5 29613
+ 29300 29614
= 29615 1
+ 2658 29336
+ 26886 29617
+ 1 29618
+ 3635 29619
+ 28617 29340
+ 354 29621
+ 5 29622
+ 3648 29623
= 29624 1
+ 3635 29618
+ 1 29626
+ 3648 29622
+ 5 29628
= 29629 8
= 29628 1
+ 3635 29617
+ 26886 29632
+ 3648 29621
+ 354 29634
= 29635 26961
= 29634 1
+ 2658 29351
+ 28617 29353
= 29639 28701
refl 29638
law 29641
subst 29640 29351 29281 29361 29642
spec 28886 29336 28887
subst 29637 29638 29282 29643 29644
refl 29633
law 29646
subst 29636 29632 29282 29645 29647
spec 29367 29617 29368
subst 29631 29633 29283 29648 29649
refl 29627
law 29651
subst 29630 29626 29283 29650 29652
spec 29375 29618 29376
subst 29625 29627 29284 29653 29654
+ 29279 29611
+ 3635 29656
+ 29299 29614
+ 3648 29658
= 29659 28730
= 29658 1
+ 2658 29286
+ 26886 29662
+ 1 29663
+ 3635 29664
+ 28617 29291
+ 354 29666
+ 5 29667
+ 3648 29668
= 29669 1
+ 3635 29663
+ 1 29671
+ 3648 29667
+ 5 29673
= 29674 8
= 29673 1
+ 3635 29662
+ 26886 29677
+ 3648 29666
+ 354 29679
= 29680 26961
= 29679 1
+ 2658 29391
+ 28617 29393
= 29684 28701
refl 29683
law 29686
subst 29685 29391 29336 29396 29687
spec 28886 29286 28887
subst 29682 29683 29617 29688 29689
refl 29678
law 29691
subst 29681 29677 29617 29690 29692
spec 29367 29662 29368
subst 29676 29678 29618 29693 29694
refl 29672
law 29696
subst 29675 29671 29618 29695 29697
spec 29375 29663 29376
subst 29670 29672 29619 29698 29699
+ 29278 29611
+ 3635 29701
+ 29290 29614
+ 3648 29703
= 29704 28730
= 29703 1
+ 2658 29442
+ 26886 29707
+ 1 29708
+ 3846 29709
+ 28654 3883
+ 28617 29711
+ 354 29712
+ 5 29713
+ 3883 29714
= 29715 1
+ 3846 29708
+ 1 29717
+ 3883 29713
+ 5 29719
= 29720 8
= 29719 1
+ 3846 29707
+ 26886 29723
+ 3883 29712
+ 354 29725
= 29726 26961
= 29725 1
+ 2658 29443
+ 3883 29711
+ 28617 29730
= 29731 28701
refl 29729
law 29733
subst 29732 29443 29286 29448 29734
+ 3883 28701
+ 28617 10809
= 29736 29737
spec 21716 2658 21717
spec 29738 29442 29739
subst 29728 29729 29662 29735 29740
refl 29724
law 29742
subst 29727 29723 29662 29741 29743
spec 29506 29707 29507
subst 29722 29724 29663 29744 29745
refl 29718
law 29747
subst 29721 29717 29663 29746 29748
spec 29514 29708 29515
subst 29716 29718 29664 29749 29750
+ 3846 29611
+ 3846 29752
+ 3883 29614
+ 3883 29754
= 29755 10809
= 29754 1
+ 3846 29610
+ 1 29758
+ 3883 29613
+ 5 29760
= 29761 8
= 29760 1
+ 3846 28649
+ 26886 29764
+ 3883 28655
+ 354 29766
= 29767 26961
= 29766 1
+ 2658 29449
+ 28617 29451
= 29771 28701
refl 29770
law 29773
subst 29772 29449 29442 29456 29774
spec 29738 2646 29739
subst 29769 29770 29707 29775 29776
refl 29765
law 29778
subst 29768 29764 29707 29777 29779
spec 29506 28649 29507
subst 29763 29765 29708 29780 29781
refl 29759
law 29783
subst 29762 29758 29708 29782 29784
spec 29514 29610 29515
subst 29757 29759 29709 29785 29786
refl 29753
law 29788
subst 29756 29752 29709 29787 29789
spec 29462 29611 29463
subst 29706 29753 29710 29790 29791
subst 29706 29710 29664 29751 29792
refl 29702
law 29794
subst 29705 29701 29664 29793 29795
+ 29299 1
+ 3648 29460
= 29797 29798
spec 28756 29278 28757
spec 29799 29611 29800
subst 29661 29702 29665 29796 29801
subst 29661 29665 29619 29700 29802
refl 29657
law 29804
subst 29660 29656 29619 29803 29805
+ 29300 1
+ 3648 29797
= 29807 29808
spec 28756 29279 28757
spec 29809 29611 29810
subst 29616 29657 29620 29806 29811
subst 29616 29620 29284 29655 29812
+ 29280 28650
+ 29300 28656
= 29815 29807
= 28656 1
+ 29488 28649
+ 27587 1
+ 5 26961
= 29819 29820
spec 22 26886 22029
spec 29821 28649 29822
+ 1 28655
= 28656 29824
refl 28650
law 29826
subst 29825 2644 29488 29561 29827
subst 29817 29818 29611 29823 29828
refl 29814
law 29830
subst 29816 28650 29611 29829 29831
+ 1 28656
= 28657 29833
= 28653 1
+ 28682 29278
spec 28752 29278 28758
+ 28682 2643
+ 28688 28652
= 29839 28750
refl 29838
law 29841
subst 29840 2643 29278 29591 29842
+ 1 28652
= 28653 29844
refl 28648
law 29846
subst 29845 28647 28682 29259 29847
subst 29835 29838 29836 29843 29848
subst 29835 29836 29280 29837 29849
refl 28651
law 29851
subst 29834 28648 29280 29850 29852
subst 28658 29814 29612 29832 29853
subst 28658 29612 29284 29813 29854
subst 28658 29284 28660 29609 29855
subst 28658 28660 28610 29277 29856
+ 1 28644
= 29858 28657
= 1 28642
= 1 28653
* 2642 2639
* 2128 2640
= 29863 1
* 2642 2640
+ 112 379
* 2128 29866
= 29867 1
+ 28788 28672
+ 28788 29869
= 28642 1
+ 28788 28788
+ 29872 28672
* 112 379
+ 29874 29874
+ 29875 1
+ 29874 1
+ 29874 29877
= 29876 29878
* 127 527
+ 29880 5
+ 29881 1
+ 29880 8
= 29882 29883
all 29884
spec 23 28788 3582
spec 29885 28788 29886
spec 29879 28672 29887
+ 29872 2650
+ 29875 26755
= 29890 29876
refl 29889
law 29892
subst 29891 2650 28672 28847 29893
= 28642 29215
= 26752 1
* 28803 17
* 28805 112
= 29898 1
+ 146 146
+ 3966 3966
= 29901 1
+ 28788 146
+ 29874 3966
= 29904 29877
spec 3711 17 3712
refl 29903
law 29907
subst 29905 146 28788 29906 29908
+ 1 3966
= 29901 29910
refl 29900
law 29912
subst 29911 146 28788 29906 29913
subst 29902 29903 29872 29909 29914
spec 28808 17 28815
subst 29899 29900 29872 29915 29916
= 26752 2648
refl 2653
law 29919
subst 29918 2642 28803 28843 29920
subst 29896 29897 29872 29917 29921
refl 28638
law 29923
subst 29895 2653 29872 29922 29924
subst 29871 29889 29873 29894 29925
subst 29871 29873 29870 29888 29926
subst 29860 28638 29870 29927 29924
* 28803 2640
* 28805 29866
= 29930 1
+ 28788 28671
+ 29932 29932
+ 29874 28692
+ 29934 29934
= 29935 1
+ 28671 29932
+ 28788 29937
+ 28692 29934
+ 29874 29939
= 29940 29877
+ 28692 29877
+ 28692 1
+ 29874 29943
= 29942 29944
+ 8240 8
+ 8240 1
+ 5 29947
= 29946 29948
all 29949
spec 34 28671 3582
spec 29950 28788 29951
spec 29945 28671 29952
refl 29938
law 29954
subst 29941 29937 29869 29953 29955
+ 29934 1
= 29957 29944
spec 29885 28671 29886
spec 29958 29932 29959
subst 29936 29938 29870 29956 29960
* 127 2640
+ 29962 29962
* 379 29866
+ 29964 29964
= 29965 1
+ 29932 29962
+ 29934 29964
= 29968 29957
= 29964 1
+ 146 28671
+ 3966 28692
+ 1 28692
= 29972 29973
refl 29971
law 29975
subst 29974 146 28788 29906 29976
* 379 113
+ 3966 3709
= 29978 29979
spec 13931 17 13932
spec 29980 127 29981
subst 29970 29971 29932 29977 29982
refl 29967
law 29984
subst 29969 29962 29932 29983 29985
+ 1 29964
= 29965 29987
refl 29963
law 29989
subst 29988 29962 29932 29983 29990
subst 29966 29967 29933 29986 29991
spec 28808 2640 28815
subst 29931 29963 29933 29992 29993
subst 29931 29933 29870 29961 29994
* 1 29866
= 29867 29996
refl 29865
law 29998
subst 29997 2642 28803 28843 29999
subst 29868 29929 29870 29995 30000
subst 29868 29870 28638 29928 30001
* 2128 1
= 29863 30003
refl 29862
law 30005
subst 30004 2639 2640 3582 30006
subst 29864 29865 28638 30002 30007
= 1 29863
* 28803 2639
* 28805 2640
= 30011 1
+ 3635 3846
+ 30013 30013
+ 3648 3883
+ 30015 30015
= 30016 1
+ 3846 30013
+ 3635 30018
+ 3883 30015
+ 3648 30020
= 30021 28730
+ 3883 28730
+ 3648 10809
= 30023 30024
spec 21716 3635 21717
spec 30025 3846 30026
refl 30019
law 30028
subst 30022 30018 29279 30027 30029
+ 30015 1
= 30031 30024
spec 28756 3846 28757
spec 30032 30013 30033
subst 30017 30019 29280 30030 30034
* 127 2639
+ 30036 30036
* 379 2640
+ 30038 30038
= 30039 1
+ 30013 30036
+ 30015 30038
= 30042 30031
= 30038 1
+ 3464 3454
+ 3703 3854
= 30046 1
+ 3635 3454
+ 3648 3854
= 30049 28730
refl 30048
law 30051
subst 30050 3454 3846 3860 30052
= 30046 3864
refl 30045
law 30055
subst 30054 3464 3635 3713 30056
subst 30047 30048 30013 30053 30057
* 379 25
+ 3703 3709
= 30059 30060
spec 13931 5 13932
spec 30061 112 30062
subst 30044 30045 30013 30058 30063
refl 30041
law 30065
subst 30043 30036 30013 30064 30066
+ 1 30038
= 30039 30068
refl 30037
law 30070
subst 30069 30036 30013 30064 30071
subst 30040 30041 30014 30067 30072
spec 28808 2639 28815
subst 30012 30037 30014 30073 30074
subst 30012 30014 29280 30035 30075
* 1 2640
= 29863 30077
subst 30078 2642 28803 28843 30006
subst 29864 30010 29280 30076 30079
subst 30009 29862 29280 30080 30006
subst 29835 29280 29862 30081 29850
subst 29835 29862 28638 30008 30082
subst 29861 28648 28638 30083 29847
subst 29860 28638 28648 30084 29924
+ 28612 1
+ 28653 30086
= 30087 28657
= 1 28643
= 28643 1
* 1 2639
* 5 2640
= 30092 1
* 5 113
+ 28617 59
= 30094 30095
spec 73 17 28295
spec 30096 127 30097
= 30092 59
refl 30091
law 30100
subst 30099 2639 2640 3582 30101
subst 30093 30077 28649 30098 30102
= 1 30092
* 5 25
+ 13955 59
= 30105 30106
spec 73 5 28295
spec 30107 112 30108
subst 30104 30091 28639 30109 30101
subst 30090 30091 28649 30103 30110
refl 28639
law 30112
subst 30089 28639 28649 30111 30113
subst 30088 28649 28639 30114 29852
subst 29859 28648 28638 30085 30115
subst 28646 28651 28610 29857 30116
+ 2648 29870
+ 64 30118
+ 26886 30119
+ 1 30120
= 1 28645
+ 26886 28639
+ 1 30123
+ 29870 30124
+ 29874 28693
+ 29874 30126
+ 354 28643
+ 5 30128
+ 30127 30129
= 30130 1
+ 2648 29869
+ 64 30132
+ 26886 30133
+ 1 30134
+ 28788 30135
+ 3635 30126
+ 13955 30137
+ 354 30138
+ 5 30139
+ 29874 30140
= 30141 1
+ 28788 30134
+ 1 30143
+ 29874 30139
+ 5 30145
= 30146 8
= 30145 1
+ 28788 30133
+ 26886 30149
+ 29874 30138
+ 354 30151
= 30152 26961
= 30151 1
+ 28788 30132
+ 64 30155
+ 29874 30137
+ 13955 30157
= 30158 24973
+ 29874 28706
+ 3635 29877
= 30160 30161
+ 29880 1
+ 5 30163
= 29883 30164
all 30165
spec 34 28788 3582
spec 30166 2648 30167
spec 30162 29869 30168
refl 30156
law 30170
subst 30159 30155 30118 30169 30171
+ 29874 24973
+ 13955 29877
= 30173 30174
spec 30166 64 30167
spec 30175 30132 30176
subst 30154 30156 30119 30172 30177
refl 30150
law 30179
subst 30153 30149 30119 30178 30180
+ 29874 26961
+ 354 29877
= 30182 30183
spec 30166 26886 30167
spec 30184 30133 30185
subst 30148 30150 30120 30181 30186
refl 30144
law 30188
subst 30147 30143 30120 30187 30189
+ 29874 8
+ 5 29877
= 30191 30192
spec 30166 1 30167
spec 30193 30134 30194
subst 30142 30144 30121 30190 30195
+ 29869 30124
+ 28788 30197
+ 30126 30129
+ 29874 30199
= 30200 29877
= 30199 1
+ 64 28686
+ 26886 30203
+ 1 30204
+ 28788 30205
+ 13955 28694
+ 354 30207
+ 5 30208
+ 29874 30209
= 30210 1
+ 28788 30204
+ 1 30212
+ 29874 30208
+ 5 30214
= 30215 8
= 30214 1
+ 28788 30203
+ 26886 30218
+ 29874 30207
+ 354 30220
= 30221 26961
= 30220 1
+ 28788 28686
+ 64 30224
+ 29874 28694
+ 13955 30226
= 30227 24973
spec 30162 28672 30168
refl 30225
law 30230
subst 30228 30224 30132 30229 30231
spec 30175 28686 30176
subst 30223 30225 30133 30232 30233
refl 30219
law 30235
subst 30222 30218 30133 30234 30236
spec 30184 30203 30185
subst 30217 30219 30134 30237 30238
refl 30213
law 30240
subst 30216 30212 30134 30239 30241
spec 30193 30204 30194
subst 30211 30213 30135 30242 30243
+ 28672 30124
+ 28788 30245
+ 28693 30129
+ 29874 30247
= 30248 29877
= 30247 1
+ 2648 28671
+ 64 30251
+ 26886 30252
+ 1 30253
+ 28671 30254
+ 3635 28692
+ 13955 30256
+ 354 30257
+ 5 30258
+ 28692 30259
= 30260 1
+ 28671 30253
+ 1 30262
+ 28692 30258
+ 5 30264
= 30265 8
= 30264 1
+ 28671 30252
+ 26886 30268
+ 28692 30257
+ 354 30270
= 30271 26961
= 30270 1
+ 28671 30251
+ 64 30274
+ 28692 30256
+ 13955 30276
= 30277 24973
+ 28692 28706
+ 3635 29943
= 30279 30280
spec 29950 2648 29951
spec 30281 28671 30282
refl 30275
law 30284
subst 30278 30274 28686 30283 30285
+ 28692 24973
+ 13955 29943
= 30287 30288
spec 29950 64 29951
spec 30289 30251 30290
subst 30273 30275 30203 30286 30291
refl 30269
law 30293
subst 30272 30268 30203 30292 30294
+ 28692 26961
+ 354 29943
= 30296 30297
spec 29950 26886 29951
spec 30298 30252 30299
subst 30267 30269 30204 30295 30300
refl 30263
law 30302
subst 30266 30262 30204 30301 30303
+ 28692 8
+ 5 29943
= 30305 30306
spec 29950 1 29951
spec 30307 30253 30308
subst 30261 30263 30205 30304 30309
+ 28671 30124
+ 28671 30311
+ 28692 30129
+ 28692 30313
= 30314 29943
= 30313 1
+ 28671 30123
+ 1 30317
+ 28692 30128
+ 5 30319
= 30320 8
= 30319 1
+ 28671 28639
+ 26886 30323
+ 28692 28643
+ 354 30325
= 30326 26961
= 30325 1
+ 28671 2648
+ 64 30329
+ 28692 3635
+ 13955 30331
= 30332 24973
= 29943 29973
spec 15 28671 3582
spec 30334 2648 30335
refl 30330
law 30337
subst 30333 30329 30251 30336 30338
spec 30289 2648 30290
subst 30328 30330 30252 30339 30340
refl 30324
law 30342
subst 30327 30323 30252 30341 30343
spec 30298 28639 30299
subst 30322 30324 30253 30344 30345
refl 30318
law 30347
subst 30321 30317 30253 30346 30348
spec 30307 30123 30308
subst 30316 30318 30254 30349 30350
refl 30312
law 30352
subst 30315 30311 30254 30351 30353
+ 28693 1
+ 28692 29943
= 30355 30356
+ 8240 5
+ 30358 1
= 30359 29946
all 30360
spec 23 28671 3582
spec 30361 28671 30362
spec 30357 30124 30363
subst 30250 30312 30255 30354 30364
subst 30250 30255 30205 30310 30365
refl 30246
law 30367
subst 30249 30245 30205 30366 30368
+ 30126 1
+ 29874 30355
= 30370 30371
spec 29885 28672 29886
spec 30372 30124 30373
subst 30202 30246 30206 30369 30374
subst 30202 30206 30135 30244 30375
refl 30198
law 30377
subst 30201 30197 30135 30376 30378
+ 30127 1
+ 29874 30370
= 30380 30381
spec 29885 29869 29886
spec 30382 30124 30383
subst 30131 30198 30136 30379 30384
subst 30131 30136 30121 30196 30385
+ 29870 28640
+ 30127 28644
= 30388 30380
= 28644 1
+ 29488 28639
spec 29821 28639 29822
+ 1 28643
= 28644 30393
refl 28640
law 30395
subst 30394 2644 29488 29561 30396
subst 30390 30391 30124 30392 30397
refl 30387
law 30399
subst 30389 28640 30124 30398 30400
= 28645 29858
refl 28641
law 30403
subst 30402 28638 29870 29927 30404
subst 28646 30387 30125 30401 30405
subst 28646 30125 30121 30386 30406
subst 30122 28641 30121 30407 30404
+ 64 29872
+ 26886 30409
+ 1 30410
+ 30411 28686
+ 13955 29875
+ 354 30413
+ 5 30414
+ 30415 28694
= 30416 1
+ 30410 28686
+ 1 30418
+ 30414 28694
+ 5 30420
= 30421 8
= 30420 1
+ 30409 28686
+ 26886 30424
+ 30413 28694
+ 354 30426
= 30427 26961
= 30426 1
+ 29872 28686
+ 64 30430
+ 29875 28694
+ 13955 30432
= 30433 24973
= 30432 1
+ 28788 30224
+ 29874 30226
= 30437 29877
refl 30436
law 30439
subst 30438 30224 30132 30229 30440
spec 29879 28686 29887
subst 30435 30436 30155 30441 30442
subst 30435 30155 30118 30169 30443
refl 30431
law 30445
subst 30434 30430 30118 30444 30446
+ 30413 1
+ 13955 29876
= 30448 30449
spec 25138 29872 25139
spec 30450 28686 30451
subst 30429 30431 30119 30447 30452
refl 30425
law 30454
subst 30428 30424 30119 30453 30455
+ 30414 1
+ 354 30448
= 30457 30458
spec 27079 30409 27080
spec 30459 28686 30460
subst 30423 30425 30120 30456 30461
refl 30419
law 30463
subst 30422 30418 30120 30462 30464
+ 30415 1
+ 5 30457
= 30466 30467
spec 22 30410 22029
spec 30468 28686 30469
subst 30417 30419 30121 30465 30470
+ 30411 28608
+ 30415 28635
= 30473 30466
refl 30472
law 30475
subst 30474 28608 28686 28850 30476
= 28636 28854
= 28614 1
+ 26886 29872
+ 1 30480
+ 30481 64
+ 354 29875
+ 5 30483
+ 30484 13955
= 30485 1
+ 30480 64
+ 1 30487
+ 30483 13955
+ 5 30489
= 30490 8
= 30489 1
+ 29872 64
+ 26886 30493
+ 29875 13955
+ 354 30495
= 30496 26961
= 30495 1
+ 64 28788
+ 28788 30499
spec 30175 28788 30176
+ 28788 64
+ 28788 30502
+ 29874 13955
+ 29874 30504
= 30505 29877
+ 1 29874
= 29877 30507
spec 15 28788 3582
spec 30508 64 30509
refl 30503
law 30511
subst 30506 30502 30499 30510 30512
spec 29879 64 29887
subst 30498 30503 30500 30513 30514
subst 30498 30500 30409 30501 30515
refl 30494
law 30517
subst 30497 30493 30409 30516 30518
+ 30483 1
+ 354 29876
= 30520 30521
spec 27079 29872 27080
spec 30522 64 30523
subst 30492 30494 30410 30519 30524
refl 30488
law 30526
subst 30491 30487 30410 30525 30527
+ 30484 1
+ 5 30520
= 30529 30530
spec 22 30480 22029
spec 30531 64 30532
subst 30486 30488 30411 30528 30533
= 28614 23193
= 28613 1
+ 29872 29488
+ 29875 27587
= 30538 1
+ 26886 28788
+ 1 30540
+ 28788 30541
+ 354 29874
+ 5 30543
+ 29874 30544
= 30545 1
+ 28788 30540
+ 1 30547
+ 29874 30543
+ 5 30549
= 30550 8
spec 30184 28788 30185
refl 30548
law 30553
subst 30551 30547 30480 30552 30554
spec 30193 30540 30194
subst 30546 30548 30481 30555 30556
+ 28788 29488
+ 28788 30558
+ 29874 27587
+ 29874 30560
= 30561 29877
= 30560 1
+ 28788 26886
+ 1 30564
+ 29874 354
+ 5 30566
= 30567 8
spec 30508 26886 30509
refl 30565
law 30570
subst 30568 30564 30540 30569 30571
spec 30193 26886 30194
subst 30563 30565 30541 30572 30573
refl 30559
law 30575
subst 30562 30558 30541 30574 30576
spec 29879 29488 29887
subst 30539 30559 30542 30577 30578
subst 30539 30542 30481 30557 30579
+ 29872 2644
+ 29875 28612
= 30582 29876
refl 30581
law 30584
subst 30583 2644 29488 29561 30585
= 28613 29565
refl 2654
law 30588
subst 30587 2653 29872 29922 30589
subst 30536 30581 30537 30586 30590
subst 30536 30537 30481 30580 30591
refl 2655
law 30593
subst 30535 2654 30481 30592 30594
subst 30479 30482 30411 30534 30595
refl 28609
law 30597
subst 30478 2655 30411 30596 30598
subst 28637 30472 30412 30477 30599
subst 28637 30412 30121 30471 30600
subst 28637 30121 28641 30408 30601
subst 28637 28641 28610 30117 30602
mp 28611 28634 30603
intro 30604
intro 30605
gen 30606
gen 30607
gen 30608
gen 30609
gen 30610
mp 2667 28607 30611
intro 30612
* 17 2559
= 30614 1
* 732 69
= 1 30616
= 30616 1
* 7070 64
* 7070 13955
= 30620 1
+ 25200 25200
+ 13999 13999
= 30623 1
+ 64 25200
+ 13955 13999
= 30626 24973
refl 30625
law 30628
subst 30627 25200 64 25245 30629
= 30623 24383
refl 30622
law 30632
subst 30631 25200 64 25245 30633
subst 30624 30625 26144 30630 30634
spec 7155 64 7156
subst 30621 30622 26144 30635 30636
* 7070 59
* 7070 69
= 30639 7153
refl 30638
law 30641
subst 30640 59 64 25363 30642
* 1 69
= 30616 30644
refl 2635
law 30646
subst 30645 732 7070 7208 30647
subst 30618 30638 30619 30643 30648
subst 30618 30619 26144 30637 30649
subst 30617 2635 26144 30650 30647
= 30614 70
refl 2634
law 30653
subst 30652 2633 26106 26268 30654
subst 30615 26158 26144 26183 30655
subst 30615 26144 2635 30651 30656
gen 30657
gen 30658
mp 2638 30613 30659
intro 30660
s 3000
+ 30662 1
= 30663 576
imp 30664 89
all 30665
imp 30666 89
imp 30667 191
= 577 3000
imp 30669 89
all 30670
imp 30671 89
= 1806 4955
= 169 10354
imp 30674 89
all 30675
imp 30676 89
imp 30677 772
all 30678
all 30679
s 3021
* 30681 5
s 30682
= 1046 30683
imp 30684 89
all 30685
imp 30686 89
* 1 30683
+ 30688 379
= 17 30689
imp 30690 89
all 30691
imp 30692 89
imp 30693 89
imp 30687 30694
imp 30695 89
imp 30696 89
imp 30680 30697
imp 30698 89
imp 30699 89
imp 748 30700
imp 30701 89
imp 30702 89
all 30703
imp 30704 89
imp 30705 89
all 30706
imp 30707 89
imp 30708 1845
imp 30709 89
imp 30710 89
imp 30673 30711
imp 30712 89
imp 30713 89
all 30714
imp 30715 89
imp 30716 89
all 30717
imp 30718 89
imp 30719 89
all 30720
imp 30721 89
imp 30722 89
all 30723
imp 30724 89
imp 30672 30725
imp 30726 89
imp 30668 30727
imp 30728 89
imp 30729 89
all 30730
s 2904
+ 30732 1
= 30733 17
imp 30734 89
all 30735
imp 30736 89
imp 30737 191
= 25 2904
imp 30739 89
all 30740
imp 30741 89
= 1177 2139
= 169 15764
imp 30744 89
all 30745
imp 30746 89
imp 30747 772
all 30748
all 30749
s 2383
* 30751 5
s 30752
= 1046 30753
imp 30754 89
all 30755
imp 30756 89
* 1 30753
+ 30758 379
= 17 30759
imp 30760 89
all 30761
imp 30762 89
imp 30763 89
imp 30757 30764
imp 30765 89
imp 30766 89
imp 30750 30767
imp 30768 89
imp 30769 89
imp 748 30770
imp 30771 89
imp 30772 89
all 30773
imp 30774 89
imp 30775 89
all 30776
imp 30777 89
imp 30778 1275
imp 30779 89
imp 30780 89
imp 30743 30781
imp 30782 89
imp 30783 89
all 30784
imp 30785 89
imp 30786 89
all 30787
imp 30788 89
imp 30789 89
all 30790
imp 30791 89
imp 30792 89
all 30793
imp 30794 89
imp 30742 30795
imp 30796 89
imp 30738 30797
imp 30798 89
imp 30799 89
all 30800
imp 30801 89
spec 2114 2117 3582
spec 30802 168 30803
* 2443 17
+ 2192 51
* 732 30806
* 30807 5
= 30805 30808
* 3669 112
= 30810 1
* 2443 2633
* 3669 2559
= 30813 1
* 1 298
* 732 30815
* 732 3631
= 30817 1
* 2193 5
* 732 30819
* 3000 17
* 732 30821
= 30822 1
+ 28617 28617
+ 28617 30824
+ 28617 30825
+ 5 30826
+ 5 30827
+ 2642 51
* 732 30829
* 30830 17
= 1 30831
= 30831 1
+ 112 112
+ 112 30834
+ 112 30835
+ 51 30836
+ 51 30837
* 30838 5
+ 127 28803
+ 127 30840
+ 51 30841
+ 51 30842
* 30843 17
= 30844 1
* 30837 5
+ 734 30846
* 30842 17
+ 2805 30848
= 30849 1
+ 5 30846
+ 17 30848
= 30852 25
= 30848 1
* 30836 5
+ 734 30855
* 30841 17
+ 2805 30857
= 30858 1
+ 5 30855
+ 17 30857
= 30861 25
= 30857 1
* 30835 5
+ 148 30864
* 30840 17
+ 146 30866
= 30867 1
+ 28617 30864
+ 28788 30866
= 30870 29314
= 30866 1
* 30834 5
+ 148 30873
+ 146 29897
= 30875 1
+ 28617 30873
+ 28788 29897
= 30878 29314
= 29897 1
+ 148 148
= 29900 1
+ 28617 148
= 29903 29314
spec 4119 5 4120
refl 30883
law 30886
subst 30884 148 28617 30885 30887
+ 1 146
= 29900 30889
refl 30881
law 30891
subst 30890 148 28617 30885 30892
subst 30882 30883 30824 30888 30893
* 28803 1
+ 3627 3627
= 30895 30896
spec 16171 112 16172
spec 30897 5 30898
subst 30880 30881 30824 30894 30899
refl 30877
law 30901
subst 30879 30873 30824 30900 30902
+ 1 29897
= 30875 30904
refl 30874
law 30906
subst 30905 148 28617 30885 30907
subst 30876 30877 30825 30903 30908
* 30840 1
+ 3627 30895
= 30910 30911
spec 16171 30834 16172
spec 30912 5 30913
subst 30872 30874 30825 30909 30914
refl 30869
law 30916
subst 30871 30864 30825 30915 30917
+ 1 30866
= 30867 30919
refl 30865
law 30921
subst 30920 148 28617 30885 30922
subst 30868 30869 30826 30918 30923
* 30841 1
+ 3627 30910
= 30925 30926
spec 16171 30835 16172
spec 30927 5 30928
subst 30863 30865 30826 30924 30929
refl 30860
law 30931
subst 30862 30855 30826 30930 30932
+ 1 30857
= 30858 30934
refl 30856
law 30936
subst 30935 734 5 3719 30937
subst 30859 30860 30827 30933 30938
* 30842 1
+ 55 30925
= 30940 30941
spec 3731 30836 3732
spec 30942 5 30943
subst 30854 30856 30827 30939 30944
refl 30851
law 30946
subst 30853 30846 30827 30945 30947
+ 1 30848
= 30849 30949
refl 30847
law 30951
subst 30950 734 5 3719 30952
subst 30850 30851 30828 30948 30953
* 30843 1
+ 55 30940
= 30955 30956
spec 3731 30837 3732
spec 30957 5 30958
subst 30845 30847 30828 30954 30959
= 30831 2658
= 30830 1
+ 51 30834
* 7070 30963
* 7070 28918
= 30965 1
+ 30963 30963
+ 28918 28918
= 30968 1
+ 30834 30963
+ 51 30970
+ 28803 28918
+ 51 30972
= 30973 231
= 30972 1
+ 51 30835
+ 112 30976
+ 127 231
+ 51 128
= 30978 30979
+ 5 2820
= 7411 30981
all 30982
spec 34 112 3582
spec 30983 51 30984
spec 30980 30835 30985
+ 112 30963
+ 112 30987
+ 127 28918
+ 127 30989
= 30990 128
spec 30980 30834 30985
refl 30988
law 30993
subst 30991 30987 30976 30992 30994
+ 28803 1
+ 127 128
= 30996 30997
spec 7413 112 7414
spec 30998 30963 30999
subst 30975 30988 30977 30995 31000
subst 30975 30977 30837 30986 31001
refl 30971
law 31003
subst 30974 30970 30837 31002 31004
+ 28918 1
+ 51 30996
= 31006 31007
spec 7103 30834 7104
spec 31008 30963 31009
subst 30969 30971 30838 31005 31010
* 51 30963
+ 31012 31012
* 51 28918
+ 31014 31014
= 31015 1
+ 30963 31012
+ 28918 31014
= 31018 31006
= 31014 1
* 51 30834
+ 4933 31021
* 51 28803
+ 4933 31023
= 31024 1
+ 51 31021
+ 51 31023
= 31027 231
= 31023 1
+ 3223 3223
= 28822 1
+ 112 3223
= 28825 128
refl 31032
law 31034
subst 31033 3223 112 3866 31035
+ 1 3853
= 28822 31037
refl 31030
law 31039
subst 31038 3223 112 3866 31040
subst 31031 31032 30834 31036 31041
spec 16602 112 16603
subst 31029 31030 30834 31042 31043
refl 31026
law 31045
subst 31028 31021 30834 31044 31046
+ 1 31023
= 31024 31048
refl 31022
law 31050
subst 31049 4933 51 5010 31051
subst 31025 31026 30963 31047 31052
spec 7135 30834 7141
subst 31020 31022 30963 31053 31054
refl 31017
law 31056
subst 31019 31012 30963 31055 31057
+ 1 31014
= 31015 31059
refl 31013
law 31061
subst 31060 31012 30963 31055 31062
subst 31016 31017 30967 31058 31063
spec 7155 30963 7156
subst 30966 31013 30967 31064 31065
subst 30966 30967 30838 31011 31066
* 7070 30806
* 7070 30829
= 31069 7153
= 30829 1
+ 30834 51
+ 28803 51
= 31073 1
+ 51 112
+ 112 31075
spec 30980 112 30985
+ 112 2443
+ 127 3669
= 31079 128
= 128 4644
spec 15 112 3582
spec 31081 51 31082
refl 31078
law 31084
subst 31080 2443 31075 31083 31085
spec 30998 51 30999
subst 31074 31078 31076 31086 31087
subst 31074 31076 30963 31077 31088
= 30829 12282
= 2642 1
* 7070 112
= 28819 1
spec 7155 112 7156
subst 31093 31030 30834 31042 31094
= 2642 2646
refl 2192
law 31097
subst 31096 732 7070 7208 31098
subst 31091 31092 30834 31095 31099
refl 30806
law 31101
subst 31090 2192 30834 31100 31102
subst 31071 31072 30963 31089 31103
refl 31068
law 31105
subst 31070 30806 30963 31104 31106
* 1 30829
= 30830 31108
refl 30807
law 31110
subst 31109 732 7070 7208 31111
subst 30962 31068 30964 31107 31112
subst 30962 30964 30838 31067 31113
refl 30808
law 31115
subst 30961 30807 30838 31114 31116
subst 30833 30839 30828 30960 31117
subst 30832 30808 30828 31118 31116
+ 5 30824
* 7070 31120
+ 17 29872
* 7070 31122
= 31123 1
+ 31120 31120
+ 31122 31122
= 31126 1
+ 30824 31120
+ 5 31128
+ 29872 31122
+ 17 31130
= 31131 25
= 31130 1
+ 5 30825
+ 28617 31134
+ 28788 25
+ 17 29314
= 31136 31137
all 30193
spec 34 28617 3582
spec 31139 5 31140
spec 31138 30825 31141
+ 28617 31120
+ 28617 31143
+ 28788 31122
+ 28788 31145
= 31146 29314
spec 31138 30824 31141
refl 31144
law 31149
subst 31147 31143 31134 31148 31150
+ 29872 1
+ 28788 29314
= 31152 31153
+ 29874 5
+ 31155 1
= 31156 30191
all 31157
spec 23 28617 3582
spec 31158 28617 31159
spec 31154 31120 31160
subst 31133 31144 31135 31151 31161
subst 31133 31135 30827 31142 31162
refl 31129
law 31164
subst 31132 31128 30827 31163 31165
+ 31122 1
+ 17 31152
= 31167 31168
spec 25123 30824 25124
spec 31169 31120 31170
subst 31127 31129 30828 31166 31171
* 51 31120
+ 31173 31173
* 51 31122
+ 31175 31175
= 31176 1
+ 31120 31173
+ 31122 31175
= 31179 31167
= 31175 1
* 51 30824
+ 734 31182
* 51 29872
+ 2805 31184
= 31185 1
+ 5 31182
+ 17 31184
= 31188 25
= 31184 1
* 51 28617
+ 31191 31191
* 51 28788
+ 31193 31193
= 31194 1
+ 28617 31191
+ 28788 31193
= 31197 29314
spec 56 28617 3582
refl 31196
law 31200
subst 31198 31191 28617 31199 31201
+ 1 31193
= 31194 31203
refl 31192
law 31205
subst 31204 31191 28617 31199 31206
subst 31195 31196 30824 31202 31207
* 51 29314
+ 31193 55
= 31209 31210
spec 7139 28617 7140
spec 31211 28617 31212
subst 31190 31192 30824 31208 31213
refl 31187
law 31215
subst 31189 31182 30824 31214 31216
+ 1 31184
= 31185 31218
refl 31183
law 31220
subst 31219 734 5 3719 31221
subst 31186 31187 31120 31217 31222
spec 25236 30824 25237
subst 31181 31183 31120 31223 31224
refl 31178
law 31226
subst 31180 31173 31120 31225 31227
+ 1 31175
= 31176 31229
refl 31174
law 31231
subst 31230 31173 31120 31225 31232
subst 31177 31178 31125 31228 31233
spec 7155 31120 7156
subst 31124 31174 31125 31234 31235
subst 31124 31125 30828 31172 31236
* 7070 30819
* 7070 30821
= 31239 7153
= 30821 1
* 30963 5
* 28918 17
= 31243 1
+ 734 30873
+ 2805 29897
= 31246 1
+ 5 30873
+ 17 29897
= 31249 25
refl 31248
law 31251
subst 31250 30873 30824 30900 31252
= 31246 30904
refl 31245
law 31255
subst 31254 734 5 3719 31256
subst 31247 31248 31120 31253 31257
* 28918 1
+ 55 30895
= 31259 31260
spec 3731 30834 3732
spec 31261 5 31262
subst 31244 31245 31120 31258 31263
= 30821 2658
= 3000 1
s 30834
= 1 31073
+ 30834 0
s 31269
+ 28803 0
s 31271
= 31272 193
add0 30834
law 31274
refl 31270
law 31276
subst 31273 31269 30834 31275 31277
addS 30834 0
law 31279
subst 31074 31270 31267 31278 31280
refl 31072
law 31282
subst 31268 31072 31267 31281 31283
= 3000 193
refl 2193
law 31286
subst 31285 2192 30834 31100 31287
subst 31266 31267 31072 31284 31288
subst 31266 31072 30963 31089 31289
refl 30819
law 31291
subst 31265 2193 30963 31290 31292
subst 31241 31242 31120 31264 31293
refl 31238
law 31295
subst 31240 30819 31120 31294 31296
* 1 30821
= 30822 31298
refl 30820
law 31300
subst 31299 732 7070 7208 31301
subst 30823 31238 31121 31297 31302
subst 30823 31121 30828 31237 31303
subst 30823 30828 30808 31119 31304
= 30817 2633
= 1 30821
= 30733 578
imp 31308 89
all 31309
imp 31310 89
imp 31311 191
= 1046 2904
imp 31313 89
all 31314
imp 31315 89
= 3136 2139
imp 3198 1272
imp 31318 89
imp 31319 89
imp 30778 31320
imp 31321 89
imp 31322 89
imp 31317 31323
imp 31324 89
imp 31325 89
all 31326
imp 31327 89
imp 31328 89
all 31329
imp 31330 89
imp 31331 89
all 31332
imp 31333 89
imp 31334 89
all 31335
imp 31336 89
imp 31316 31337
imp 31338 89
imp 31312 31339
imp 31340 89
* 1 576
= 30821 31342
imp 31341 31343
imp 2999 31344
imp 10339 1306
imp 1112 1378
imp 31347 89
imp 31348 89
imp 10381 31349
imp 31350 89
imp 31351 89
imp 10345 31352
imp 31353 89
imp 31354 89
all 31355
imp 31356 89
imp 31357 89
all 31358
imp 31359 89
imp 31360 89
all 31361
imp 31362 89
imp 31363 89
all 31364
imp 31365 89
imp 10344 31366
imp 31367 89
imp 31346 31368
imp 31369 89
s 2381
+ 31371 1
= 31372 844
imp 31373 89
all 31374
imp 31375 89
imp 31376 191
= 4610 2381
imp 31378 89
all 31379
imp 31380 89
= 10426 2215
= 169 21309
imp 31383 89
all 31384
imp 31385 89
imp 31386 772
all 31387
all 31388
s 10354
* 31390 5
s 31391
= 1046 31392
imp 31393 89
all 31394
imp 31395 89
* 1 31392
+ 31397 379
= 17 31398
imp 31399 89
all 31400
imp 31401 89
imp 31402 89
imp 31396 31403
imp 31404 89
imp 31405 89
imp 31389 31406
imp 31407 89
imp 31408 89
imp 748 31409
imp 31410 89
imp 31411 89
all 31412
imp 31413 89
imp 31414 89
all 31415
imp 31416 89
imp 31417 10499
imp 31418 89
imp 31419 89
imp 31382 31420
imp 31421 89
imp 31422 89
all 31423
imp 31424 89
imp 31425 89
all 31426
imp 31427 89
imp 31428 89
all 31429
imp 31430 89
imp 31431 89
all 31432
imp 31433 89
imp 31381 31434
imp 31435 89
imp 31377 31436
imp 31437 89
* 2904 5
= 31439 29063
imp 31438 31440
imp 31370 31441
all 31442
+ 4955 1
= 31444 112
imp 31445 89
all 31446
imp 31447 89
imp 31448 1306
= 113 3011
imp 31450 89
all 31451
imp 31452 89
= 1312 2130
= 169 12075
imp 31455 89
all 31456
imp 31457 89
imp 31458 772
all 31459
all 31460
* 15764 5
s 31462
= 1046 31463
imp 31464 89
all 31465
imp 31466 89
* 1 31463
+ 31468 379
= 17 31469
imp 31470 89
all 31471
imp 31472 89
imp 31473 89
imp 31467 31474
imp 31475 89
imp 31476 89
imp 31461 31477
imp 31478 89
imp 31479 89
imp 748 31480
imp 31481 89
imp 31482 89
all 31483
imp 31484 89
imp 31485 89
all 31486
imp 31487 89
imp 31488 1381
imp 31489 89
imp 31490 89
imp 31454 31491
imp 31492 89
imp 31493 89
all 31494
imp 31495 89
imp 31496 89
all 31497
imp 31498 89
imp 31499 89
all 31500
imp 31501 89
imp 31502 89
all 31503
imp 31504 89
imp 31453 31505
imp 31506 89
imp 31449 31507
imp 31508 89
s 4955
+ 31510 1
= 31511 298
imp 31512 89
all 31513
imp 31514 89
imp 31515 191
= 680 4955
imp 31517 89
all 31518
imp 31519 89
= 1985 3021
= 169 16973
imp 31522 89
all 31523
imp 31524 89
imp 31525 772
all 31526
all 31527
s 15764
* 31529 5
s 31530
= 1046 31531
imp 31532 89
all 31533
imp 31534 89
* 1 31531
+ 31536 379
= 17 31537
imp 31538 89
all 31539
imp 31540 89
imp 31541 89
imp 31535 31542
imp 31543 89
imp 31544 89
imp 31528 31545
imp 31546 89
imp 31547 89
imp 748 31548
imp 31549 89
imp 31550 89
all 31551
imp 31552 89
imp 31553 89
all 31554
imp 31555 89
imp 31556 2024
imp 31557 89
imp 31558 89
imp 31521 31559
imp 31560 89
imp 31561 89
all 31562
imp 31563 89
imp 31564 89
all 31565
imp 31566 89
imp 31567 89
all 31568
imp 31569 89
imp 31570 89
all 31571
imp 31572 89
imp 31520 31573
imp 31574 89
imp 31516 31575
imp 31576 89
* 2381 5
= 31578 2589
imp 31577 31579
imp 31509 31580
all 31581
all 31582
spec 2595 2192 3582
spec 31583 112 31584
spec 31443 5 31585
spec 31345 1 31586
mp 3069 31587 3582
mp 30729 31588 3582
subst 31307 30819 30815 31589 31292
refl 30816
law 31591
subst 31306 30815 30819 31590 31592
subst 30818 30820 30808 31305 31593
+ 2648 2648
+ 1 31595
+ 1 31596
= 1 30817
+ 1 2648
* 7070 31599
* 7070 3636
= 31601 1
+ 31599 31599
+ 3636 3636
= 31604 1
+ 2648 31599
+ 1 31606
+ 3635 3636
+ 5 31608
= 31609 8
+ 3635 8
+ 5 28706
= 31611 31612
all 29375
spec 34 2648 3582
spec 31614 1 31615
spec 31613 2648 31616
refl 31607
law 31618
subst 31610 31606 31596 31617 31619
+ 3636 1
= 31621 31612
spec 22 2648 22029
spec 31622 31599 31623
subst 31605 31607 31597 31620 31624
* 51 31599
+ 31626 31626
* 51 3636
+ 31628 31628
= 31629 1
+ 31599 31626
+ 3636 31628
= 31632 31621
= 31628 1
* 51 2648
+ 55 31635
* 51 3635
+ 734 31637
= 31638 1
+ 1 31635
+ 5 31637
= 31641 8
spec 56 2648 3582
refl 31640
law 31644
subst 31642 31635 2648 31643 31645
+ 1 31637
= 31638 31647
refl 31636
law 31649
subst 31648 55 1 22476 31650
subst 31639 31640 31599 31646 31651
spec 7138 2648 24395
subst 31634 31636 31599 31652 31653
refl 31631
law 31655
subst 31633 31626 31599 31654 31656
+ 1 31628
= 31629 31658
refl 31627
law 31660
subst 31659 31626 31599 31654 31661
subst 31630 31631 31603 31657 31662
spec 7155 31599 7156
subst 31602 31627 31603 31663 31664
subst 31602 31603 31597 31625 31665
* 7070 30815
* 7070 3631
= 31668 7153
= 3631 1
* 1 31075
= 3641 1
+ 52 2648
= 3646 29236
refl 31673
law 31675
subst 31674 52 1 28303 31676
spec 28308 112 28309
subst 31672 31673 31599 31677 31678
= 3631 59
= 576 1
= 1 3669
= 3669 1
+ 112 0
s 31684
= 3678 193
add0 112
law 31687
refl 31685
law 31689
subst 31686 31684 112 31688 31690
addS 112 0
law 31692
subst 31683 31685 298 31691 31693
refl 2443
law 31695
subst 31682 2443 298 31694 31696
subst 31681 2443 31075 31083 31697
refl 30815
law 31699
subst 31680 298 31075 31698 31700
subst 31670 31671 31599 31679 31701
refl 31667
law 31703
subst 31669 30815 31599 31702 31704
* 1 3631
= 30817 31706
subst 31707 732 7070 7208 31592
subst 30818 31667 31600 31705 31708
subst 30818 31600 31597 31666 31709
subst 31598 30816 31597 31710 31592
* 31075 26106
* 3640 24907
= 31713 1
+ 26106 31595
spec 26122 31595 26123
* 112 26106
+ 26202 31717
* 127 24907
+ 25210 31719
= 31720 1
+ 26106 31717
+ 24907 31719
= 31723 26120
= 31719 1
+ 253 253
= 28943 1
+ 2648 253
= 28946 28706
refl 31728
law 31730
subst 31729 253 2648 4121 31731
+ 1 3464
= 28943 31733
refl 31726
law 31735
subst 31734 253 2648 4121 31736
subst 31727 31728 31595 31732 31737
spec 3898 1 3899
spec 9404 1 31739
subst 31725 31726 31595 31738 31740
refl 31722
law 31742
subst 31724 31717 31595 31741 31743
+ 1 31719
= 31720 31745
refl 31718
law 31747
subst 31746 26202 26106 26220 31748
subst 31721 31722 31715 31744 31749
* 3640 1
+ 55 3627
= 31751 31752
spec 3731 112 3732
spec 31753 26106 31754
subst 31714 31718 31715 31750 31755
subst 31714 31715 31597 31716 31756
* 31075 2633
* 3640 2559
= 31759 31751
refl 31758
law 31761
subst 31760 2633 26106 26268 31762
* 1 2559
= 30813 31764
refl 30812
law 31766
subst 31765 2443 31075 31083 31767
subst 30814 31758 31712 31763 31768
subst 30814 31712 31597 31757 31769
subst 30814 31597 30816 31711 31770
subst 30814 30816 30808 31594 31771
* 3669 1
= 31773 30813
* 732 3669
s 31775
+ 31776 1
= 31777 3669
imp 31778 89
all 31779
imp 31780 89
imp 31781 2291
+ 3669 1
= 31783 31775
imp 31784 89
all 31785
imp 31786 89
+ 7168 112
* 732 7168
= 31788 31789
= 169 13725
imp 31791 89
all 31792
imp 31793 89
imp 31794 772
all 31795
all 31796
* 13495 5
s 31798
= 1046 31799
imp 31800 89
all 31801
imp 31802 89
* 1 31799
+ 31804 379
= 17 31805
imp 31806 89
all 31807
imp 31808 89
imp 31809 89
imp 31803 31810
imp 31811 89
imp 31812 89
imp 31797 31813
imp 31814 89
imp 31815 89
imp 748 31816
imp 31817 89
imp 31818 89
all 31819
imp 31820 89
imp 31821 89
all 31822
imp 31823 89
= 169 13724
imp 31825 89
all 31826
imp 31827 89
imp 31828 772
all 31829
all 31830
s 11501
* 31832 5
s 31833
= 577 31834
imp 31835 89
all 31836
imp 31837 89
* 1 31834
+ 31839 127
= 17 31840
imp 31841 89
all 31842
imp 31843 89
imp 31844 89
imp 31838 31845
imp 31846 89
imp 31847 89
imp 31831 31848
imp 31849 89
imp 31850 89
imp 748 31851
imp 31852 89
imp 31853 89
all 31854
imp 31855 89
imp 31856 89
all 31857
imp 31858 89
imp 31859 2298
imp 31860 89
imp 31861 89
imp 31824 31862
imp 31863 89
imp 31864 89
imp 31790 31865
imp 31866 89
imp 31867 89
all 31868
imp 31869 89
imp 31870 89
all 31871
imp 31872 89
imp 31873 89
all 31874
imp 31875 89
imp 31876 89
all 31877
imp 31878 89
imp 31787 31879
imp 31880 89
imp 31782 31881
imp 31882 89
imp 31311 1306
imp 30778 3201
imp 31885 89
imp 31886 89
imp 31317 31887
imp 31888 89
imp 31889 89
all 31890
imp 31891 89
imp 31892 89
all 31893
imp 31894 89
imp 31895 89
all 31896
imp 31897 89
imp 31898 89
all 31899
imp 31900 89
imp 31316 31901
imp 31902 89
imp 31884 31903
imp 31904 89
* 732 3674
s 31906
+ 31907 1
= 31908 3674
imp 31909 89
all 31910
imp 31911 89
imp 31912 191
+ 3674 1
= 31914 31906
imp 31915 89
all 31916
imp 31917 89
+ 9869 112
* 732 9869
= 31919 31920
= 169 13508
imp 31922 89
all 31923
imp 31924 89
imp 31925 772
all 31926
all 31927
* 13608 5
s 31929
= 1046 31930
imp 31931 89
all 31932
imp 31933 89
* 1 31930
+ 31935 379
= 17 31936
imp 31937 89
all 31938
imp 31939 89
imp 31940 89
imp 31934 31941
imp 31942 89
imp 31943 89
imp 31928 31944
imp 31945 89
imp 31946 89
imp 748 31947
imp 31948 89
imp 31949 89
all 31950
imp 31951 89
imp 31952 89
all 31953
imp 31954 89
= 169 11153
imp 31956 89
all 31957
imp 31958 89
imp 31959 772
all 31960
all 31961
s 2461
* 31963 5
s 31964
= 577 31965
imp 31966 89
all 31967
imp 31968 89
* 1 31965
+ 31970 127
= 17 31971
imp 31972 89
all 31973
imp 31974 89
imp 31975 89
imp 31969 31976
imp 31977 89
imp 31978 89
imp 31962 31979
imp 31980 89
imp 31981 89
imp 748 31982
imp 31983 89
imp 31984 89
all 31985
imp 31986 89
imp 31987 89
all 31988
imp 31989 89
imp 31990 1272
imp 31991 89
imp 31992 89
imp 31955 31993
imp 31994 89
imp 31995 89
imp 31921 31996
imp 31997 89
imp 31998 89
all 31999
imp 32000 89
imp 32001 89
all 32002
imp 32003 89
imp 32004 89
all 32005
imp 32006 89
imp 32007 89
all 32008
imp 32009 89
imp 31918 32010
imp 32011 89
imp 31913 32012
imp 32013 89
imp 32014 2560
imp 31905 32015
imp 31376 1306
imp 10496 1378
imp 32018 89
imp 32019 89
imp 31417 32020
imp 32021 89
imp 32022 89
imp 31382 32023
imp 32024 89
imp 32025 89
all 32026
imp 32027 89
imp 32028 89
all 32029
imp 32030 89
imp 32031 89
all 32032
imp 32033 89
imp 32034 89
all 32035
imp 32036 89
imp 31381 32037
imp 32038 89
imp 32017 32039
imp 32040 89
s 2459
+ 32042 1
= 32043 2457
imp 32044 89
all 32045
imp 32046 89
imp 32047 191
+ 2457 1
= 32049 2459
imp 32050 89
all 32051
imp 32052 89
+ 2470 112
= 32054 2471
= 169 13621
imp 32056 89
all 32057
imp 32058 89
imp 32059 772
all 32060
all 32061
* 13726 5
s 32063
= 1046 32064
imp 32065 89
all 32066
imp 32067 89
* 1 32064
+ 32069 379
= 17 32070
imp 32071 89
all 32072
imp 32073 89
imp 32074 89
imp 32068 32075
imp 32076 89
imp 32077 89
imp 32062 32078
imp 32079 89
imp 32080 89
imp 748 32081
imp 32082 89
imp 32083 89
all 32084
imp 32085 89
imp 32086 89
all 32087
imp 32088 89
= 169 11159
imp 32090 89
all 32091
imp 32092 89
imp 32093 772
all 32094
all 32095
s 13724
* 32097 5
s 32098
= 577 32099
imp 32100 89
all 32101
imp 32102 89
* 1 32099
+ 32104 127
= 17 32105
imp 32106 89
all 32107
imp 32108 89
imp 32109 89
imp 32103 32110
imp 32111 89
imp 32112 89
imp 32096 32113
imp 32114 89
imp 32115 89
imp 748 32116
imp 32117 89
imp 32118 89
all 32119
imp 32120 89
imp 32121 89
all 32122
imp 32123 89
imp 32124 1272
imp 32125 89
imp 32126 89
imp 32089 32127
imp 32128 89
imp 32129 89
imp 32055 32130
imp 32131 89
imp 32132 89
all 32133
imp 32134 89
imp 32135 89
all 32136
imp 32137 89
imp 32138 89
all 32139
imp 32140 89
imp 32141 89
all 32142
imp 32143 89
imp 32053 32144
imp 32145 89
imp 32048 32146
imp 32147 89
imp 32148 2560
imp 32041 32149
all 32150
spec 2564 112 3582
spec 32151 1 32152
spec 32016 17 32153
mp 30729 32154 3582
mp 31883 32155 3582
subst 4214 17 2633 32156 4216
subst 31774 2633 17 32157 31767
subst 30811 30812 30808 31772 32158
mp 30809 3582 32159
intro 32160
gen 32161
mp 30731 30804 32162
intro 32163
dne 32164
intro 32165
intro 32166
gen 32167
gen 32168
gen 32169
mp 2632 30661 32170
intro 32171
imp 1305 89
imp 4718 89
= 8 379
imp 32175 89
all 32176
imp 32177 89
imp 32174 32178
spec 892 112 3582
spec 32179 17 32180
mp 32173 32181 3582
* 576 17
* 5 298
= 32183 32184
= 680 1224
imp 32186 89
all 32187
imp 32188 89
+ 1229 112
= 17 32190
imp 32191 89
all 32192
imp 32193 89
imp 32194 89
imp 32189 32195
imp 32196 89
imp 32197 89
imp 1221 32198
imp 32199 89
imp 32200 89
imp 748 32201
imp 32202 89
imp 32203 89
all 32204
imp 32205 89
imp 32206 89
all 32207
imp 32208 89
imp 32209 89
all 32210
spec 888 127 3582
* 578 112
* 17 576
= 32213 32214
* 844 127
* 112 578
= 32216 32217
imp 1146 89
all 32219
spec 888 17 3582
* 1022 379
* 127 844
= 32222 32223
= 69 193
imp 32225 89
all 32226
= 59 0
imp 32228 89
spec 198 59 3582
= 0 59
spec 3601 59 3602
= 231 148
imp 32233 89
all 32234
imp 32235 89
imp 244 32236
imp 508 32237
spec 251 5 3582
spec 32238 1 32239
= 680 1323
imp 32241 89
all 32242
imp 32243 89
+ 1328 112
= 17 32245
imp 32246 89
all 32247
imp 32248 89
imp 32249 89
imp 32244 32250
imp 32251 89
imp 32252 89
imp 1320 32253
imp 32254 89
imp 32255 89
imp 748 32256
imp 32257 89
imp 32258 89
all 32259
imp 32260 89
imp 32261 89
all 32262
imp 32263 89
imp 32264 244
spec 991 527 3582
spec 32265 5 32266
mp 1372 32267 3582
mp 240 32240 32268
= 680 1462
imp 32270 89
all 32271
imp 32272 89
+ 1467 112
= 17 32274
imp 32275 89
all 32276
imp 32277 89
imp 32278 89
imp 32273 32279
imp 32280 89
imp 32281 89
imp 1460 32282
imp 32283 89
imp 32284 89
imp 748 32285
imp 32286 89
imp 32287 89
all 32288
imp 32289 89
imp 32290 89
all 32291
imp 32292 89
imp 32293 244
spec 991 112 3582
spec 32294 1 32295
mp 1146 32296 3582
mp 244 32269 32297
mp 248 32232 32298
= 1 69
refl 59
law 32301
subst 32300 59 0 3582 32302
mp 32231 32299 32303
intro 32304
mp 32229 32230 32305
* 1222 527
* 379 1022
= 32307 32308
* 32307 193
* 32308 193
= 32310 32311
* 1187 534
* 32313 193
* 527 1222
* 32315 193
= 32314 32316
= 32313 32315
imp 32317 32318
* 1321 705
* 32320 193
= 32321 221
= 32320 5
imp 32322 32323
all 32324
spec 229 32307 3582
spec 32325 32308 32326
spec 32319 1 32327
* 32313 1
* 32315 1
= 32329 32330
* 32313 363
= 32332 1
* 69 527
* 1222 32334
* 32308 69
* 363 534
* 1187 32337
= 32338 1
* 1222 112
* 1187 127
= 32341 1
* 1022 17
* 32343 5
* 32344 379
* 32340 17
* 32346 527
= 32347 1
* 5 3648
* 379 534
* 17 32350
* 5 32351
+ 32349 32352
* 32315 363
= 1 32354
= 32354 1
+ 379 32350
* 32357 13955
* 527 705
+ 527 32359
* 32360 13996
= 32361 1
* 379 13955
* 32350 13955
+ 32363 32364
* 527 13996
* 32359 13996
+ 32366 32367
= 32368 1
+ 32349 32364
* 17 7006
+ 32371 32367
+ 32371 1
= 32372 32373
= 32367 1
* 17 534
* 5 32376
* 379 32377
* 112 705
* 17 32379
* 527 32380
= 32381 1
* 379 32376
* 5 32383
* 527 32379
* 17 32385
= 32386 70
= 32385 1
* 3648 534
* 7006 1
* 112 13928
= 32390 32391
spec 8616 379 8617
spec 32392 534 32393
* 3703 534
* 7240 705
= 32396 9843
* 1 527
= 13928 32398
spec 66 379 3582
spec 32399 17 32400
refl 32395
law 32402
subst 32397 3703 3648 32401 32403
= 1 32396
* 7240 1
* 527 253
= 32406 32407
* 4332 1
* 534 59
= 32409 32410
all 32411
spec 86 379 3582
spec 32412 17 32413
spec 32408 534 32414
subst 32405 32395 32383 32415 32403
subst 32388 32395 32389 32404 32416
subst 32388 32389 32351 32394 32417
refl 32384
law 32419
subst 32387 32383 32351 32418 32420
* 28654 32376
* 8239 1
* 17 13928
= 32423 32424
spec 14128 379 14129
spec 32425 32376 32426
* 3895 32376
* 4004 32379
* 1 32379
= 32429 32430
spec 32399 5 32400
refl 32428
law 32433
subst 32431 3895 28654 32432 32434
= 1 32429
* 4004 1
* 527 70
= 32437 32438
spec 32412 5 32413
spec 32439 32376 32440
subst 32436 32428 32378 32441 32434
subst 32382 32428 32422 32435 32442
subst 32382 32422 32384 32427 32443
subst 32382 32384 32352 32421 32444
* 534 13955
* 379 32446
* 705 13996
* 527 32448
= 32449 13928
= 32448 1
* 534 17
* 5 32452
* 17 4349
= 32454 70
spec 9844 17 9845
refl 32453
law 32457
subst 32455 32452 32376 32456 32458
* 5 534
* 32460 17
* 13956 1
* 17 7268
= 32462 32463
spec 14128 534 14129
spec 32464 17 32465
* 4332 17
* 14182 112
= 32468 2648
spec 9844 5 9845
refl 32467
law 32471
subst 32469 4332 32460 32470 32472
= 1 32468
* 14182 1
* 705 70
= 32475 32476
* 10119 1
* 794 59
= 32478 32479
all 32480
spec 86 534 3582
spec 32481 5 32482
spec 32477 17 32483
subst 32474 32467 32446 32484 32472
subst 32451 32467 32461 32473 32485
subst 32451 32461 32453 32466 32486
subst 32451 32453 32377 32459 32487
refl 32447
law 32489
subst 32450 32446 32377 32488 32490
* 32359 1
* 527 7268
= 32492 32493
spec 32412 534 32413
spec 32494 13955 32495
subst 32375 32447 32378 32491 32496
subst 32375 32378 32352 32445 32497
refl 32370
law 32499
subst 32374 32364 32352 32498 32500
+ 1 32367
= 32368 32502
= 32366 1
* 5 3703
* 17 7240
= 32506 70
refl 32505
law 32508
subst 32507 3703 3648 32401 32509
* 28654 17
spec 32425 17 32426
* 3895 17
* 4004 112
= 32514 2648
refl 32513
law 32516
subst 32515 3895 28654 32432 32517
= 1 32514
spec 32439 17 32440
subst 32519 32513 32363 32520 32517
subst 32504 32513 32511 32518 32521
subst 32504 32511 32505 32512 32522
subst 32504 32505 32349 32510 32523
refl 32365
law 32525
subst 32503 32363 32349 32524 32526
subst 32369 32370 32353 32501 32527
* 32360 1
+ 13928 32492
= 32529 32530
+ 534 5
* 32532 1
+ 7249 59
= 32533 32534
all 32535
spec 80 379 3582
spec 32536 32350 32537
spec 32531 13955 32538
subst 32362 32365 32353 32528 32539
* 32357 69
* 32360 363
= 32542 32529
refl 32541
law 32544
subst 32543 69 13955 14435 32545
= 32354 14439
= 32315 1
* 379 7073
* 527 9835
= 32550 1
+ 13915 32350
+ 8983 32359
+ 1 32359
= 32553 32554
spec 53 379 3582
refl 32552
law 32557
subst 32555 13915 379 32556 32558
* 527 231
+ 8983 13928
= 32560 32561
* 534 8
+ 4332 7249
= 32563 32564
all 32565
spec 74 379 3582
spec 32566 51 32567
spec 32562 534 32568
subst 32551 32552 32357 32559 32569
= 32315 13928
refl 32308
law 32572
subst 32571 1022 7073 9886 32573
subst 32548 32549 32357 32570 32574
refl 32336
law 32576
subst 32547 32308 32357 32575 32577
subst 32356 32541 32358 32546 32578
subst 32356 32358 32353 32540 32579
subst 32355 32336 32353 32580 32577
+ 13955 32377
* 32582 379
+ 13996 32380
* 32584 527
= 32585 1
* 13955 379
* 32377 379
+ 32587 32588
* 13996 527
* 32380 527
+ 32590 32591
= 32592 1
+ 32349 32588
+ 32371 32591
= 32595 32373
= 32591 1
* 32376 379
* 5 32598
* 32379 527
* 17 32600
= 32601 70
= 32600 1
* 534 379
* 17 32604
* 705 527
* 112 32606
= 32607 253
spec 9844 379 9845
refl 32605
law 32610
subst 32608 32604 32350 32609 32611
* 32379 1
* 112 7268
= 32613 32614
spec 8616 534 8617
spec 32615 379 32616
subst 32603 32605 32351 32612 32617
refl 32599
law 32619
subst 32602 32598 32351 32618 32620
* 32380 1
* 17 32613
= 32622 32623
spec 14128 32376 14129
spec 32624 379 32625
subst 32597 32599 32352 32621 32626
refl 32594
law 32628
subst 32596 32588 32352 32627 32629
+ 1 32591
= 32592 32631
spec 15236 379 15237
refl 32589
law 32634
subst 32632 32587 32349 32633 32635
subst 32593 32594 32353 32630 32636
* 32584 1
+ 15234 32622
= 32638 32639
* 15052 1
* 3846 1
+ 32642 59
= 32641 32643
all 32644
spec 80 13955 3582
spec 32645 32377 32646
spec 32640 379 32647
subst 32586 32589 32353 32637 32648
= 32347 32398
= 32346 1
+ 17 32376
* 32652 5
+ 112 32379
* 32654 17
= 32655 1
* 32376 5
+ 69 32657
* 32379 17
+ 363 32659
= 32660 1
+ 13955 32657
+ 13996 32659
= 32663 14008
= 32659 1
* 17 32460
* 112 13956
= 32667 1
* 13955 534
spec 15236 534 15237
* 69 534
* 363 705
= 32672 9843
refl 32671
law 32674
subst 32673 69 13955 14435 32675
= 1 32672
spec 15249 534 15250
subst 32677 32671 32666 32678 32675
subst 32668 32671 32669 32676 32679
subst 32668 32669 32377 32670 32680
* 17 4332
* 112 14182
= 32683 253
refl 32682
law 32685
subst 32684 4332 32460 32470 32686
spec 32615 5 32616
subst 32665 32682 32666 32687 32688
subst 32665 32666 32377 32681 32689
refl 32662
law 32691
subst 32664 32657 32377 32690 32692
+ 1 32659
= 32660 32694
refl 32658
law 32696
subst 32695 69 13955 14435 32697
subst 32661 32662 32582 32693 32698
* 32654 1
+ 253 32613
= 32700 32701
spec 9446 32376 9447
spec 32702 5 32703
subst 32656 32658 32582 32699 32704
= 32346 2658
= 32340 1
* 7073 17
* 9835 112
= 32709 1
+ 2805 32452
+ 3223 4349
= 32712 1
+ 17 32452
+ 112 4349
= 32715 113
refl 32714
law 32717
subst 32716 32452 32376 32456 32718
+ 1 4349
= 32712 32720
refl 32711
law 32722
subst 32721 2805 17 8771 32723
subst 32713 32714 32652 32719 32724
spec 9859 17 9860
subst 32710 32711 32652 32725 32726
= 32340 2648
refl 32343
law 32729
subst 32728 1022 7073 9886 32730
subst 32707 32708 32652 32727 32731
refl 32344
law 32733
subst 32706 32343 32652 32732 32734
subst 32651 32653 32582 32705 32735
refl 32345
law 32737
subst 32650 32344 32582 32736 32738
subst 32348 32583 32353 32649 32739
subst 32348 32353 32336 32581 32740
= 1 32347
* 1321 379
s 32743
+ 32744 1
= 32745 1817
imp 32746 89
all 32747
imp 32748 89
+ 1822 32743
= 17 32750
imp 32751 89
all 32752
imp 32753 89
imp 32754 89
imp 32749 32755
imp 32756 89
imp 32757 89
imp 1814 32758
imp 32759 89
imp 32760 89
imp 748 32761
imp 32762 89
imp 32763 89
all 32764
imp 32765 89
imp 32766 89
all 32767
imp 32768 89
* 1721 527
s 32770
+ 32771 1
= 32772 1884
imp 32773 89
all 32774
imp 32775 89
+ 1889 32770
= 17 32777
imp 32778 89
all 32779
imp 32780 89
imp 32781 89
imp 32776 32782
imp 32783 89
imp 32784 89
imp 1881 32785
imp 32786 89
imp 32787 89
imp 748 32788
imp 32789 89
imp 32790 89
all 32791
imp 32792 89
imp 32793 89
all 32794
imp 32795 89
+ 1022 127
= 32797 1222
+ 1994 1
= 32799 1222
imp 32800 89
all 32801
imp 32802 89
imp 32803 3994
= 5449 1187
imp 32805 89
all 32806
imp 32807 89
= 5905 1085
= 1046 6094
imp 32810 89
all 32811
imp 32812 89
+ 6099 379
= 17 32814
imp 32815 89
all 32816
imp 32817 89
imp 32818 89
imp 32813 32819
imp 32820 89
imp 32821 89
imp 6091 32822
imp 32823 89
imp 32824 89
imp 748 32825
imp 32826 89
imp 32827 89
all 32828
imp 32829 89
imp 32830 89
all 32831
imp 32832 89
imp 5980 7600
imp 32834 89
imp 32835 89
imp 32833 32836
imp 32837 89
imp 32838 89
imp 32809 32839
imp 32840 89
imp 32841 89
all 32842
imp 32843 89
imp 32844 89
all 32845
imp 32846 89
imp 32847 89
all 32848
imp 32849 89
imp 32850 89
all 32851
imp 32852 89
imp 32808 32853
imp 32854 89
imp 32804 32855
imp 32856 89
+ 1815 1
= 32858 1187
imp 32859 89
all 32860
imp 32861 89
imp 32862 16958
= 5487 1321
imp 32864 89
all 32865
imp 32866 89
= 6046 1048
= 1046 6303
imp 32869 89
all 32870
imp 32871 89
+ 6308 379
= 17 32873
imp 32874 89
all 32875
imp 32876 89
imp 32877 89
imp 32872 32878
imp 32879 89
imp 32880 89
imp 6300 32881
imp 32882 89
imp 32883 89
imp 748 32884
imp 32885 89
imp 32886 89
all 32887
imp 32888 89
imp 32889 89
all 32890
imp 32891 89
imp 6119 17040
imp 32893 89
imp 32894 89
imp 32892 32895
imp 32896 89
imp 32897 89
imp 32868 32898
imp 32899 89
imp 32900 89
all 32901
imp 32902 89
imp 32903 89
all 32904
imp 32905 89
imp 32906 89
all 32907
imp 32908 89
imp 32909 89
all 32910
imp 32911 89
imp 32867 32912
imp 32913 89
imp 32863 32914
imp 32915 89
+ 1222 379
= 32917 1187
* 1085 534
s 32919
+ 32920 1
= 32921 10471
imp 32922 89
all 32923
imp 32924 89
+ 10476 32919
= 17 32926
imp 32927 89
all 32928
imp 32929 89
imp 32930 89
imp 32925 32931
imp 32932 89
imp 32933 89
imp 10469 32934
imp 32935 89
imp 32936 89
imp 748 32937
imp 32938 89
imp 32939 89
all 32940
imp 32941 89
imp 32942 89
all 32943
imp 32944 89
* 32340 1
* 32946 527
= 32947 32341
imp 32209 32948
imp 32796 32949
imp 32945 32950
imp 32918 32951
imp 32916 32952
+ 1882 1
= 32954 1321
imp 32955 89
all 32956
imp 32957 89
imp 32958 12360
= 5579 1721
imp 32960 89
all 32961
imp 32962 89
= 6255 5916
= 1046 6491
imp 32965 89
all 32966
imp 32967 89
+ 6496 379
= 17 32969
imp 32970 89
all 32971
imp 32972 89
imp 32973 89
imp 32968 32974
imp 32975 89
imp 32976 89
imp 6488 32977
imp 32978 89
imp 32979 89
imp 748 32980
imp 32981 89
imp 32982 89
all 32983
imp 32984 89
imp 32985 89
all 32986
imp 32987 89
imp 6328 12367
imp 32989 89
imp 32990 89
imp 32988 32991
imp 32992 89
imp 32993 89
imp 32964 32994
imp 32995 89
imp 32996 89
all 32997
imp 32998 89
imp 32999 89
all 33000
imp 33001 89
imp 33002 89
all 33003
imp 33004 89
imp 33005 89
all 33006
imp 33007 89
imp 32963 33008
imp 33009 89
imp 32959 33010
imp 33011 89
+ 1187 527
= 33013 1321
* 1048 705
s 33015
+ 33016 1
= 33017 5805
imp 33018 89
all 33019
imp 33020 89
+ 5810 33015
= 17 33022
imp 33023 89
all 33024
imp 33025 89
imp 33026 89
imp 33021 33027
imp 33028 89
imp 33029 89
imp 5802 33030
imp 33031 89
imp 33032 89
imp 748 33033
imp 33034 89
imp 33035 89
all 33036
imp 33037 89
imp 33038 89
all 33039
imp 33040 89
= 680 1189
imp 33042 89
all 33043
imp 33044 89
+ 1194 112
= 17 33046
imp 33047 89
all 33048
imp 33049 89
imp 33050 89
imp 33045 33051
imp 33052 89
imp 33053 89
imp 1186 33054
imp 33055 89
imp 33056 89
imp 748 33057
imp 33058 89
imp 33059 89
all 33060
imp 33061 89
imp 33062 89
all 33063
imp 33064 89
= 5831 32743
imp 33065 33066
imp 10496 33067
imp 33041 33068
imp 33014 33069
imp 33012 33070
all 33071
+ 7966 1
= 33073 1721
imp 33074 89
all 33075
imp 33076 89
imp 33077 16662
= 6438 1085
imp 33079 89
all 33080
imp 33081 89
= 6443 5759
= 1046 21229
imp 33084 89
all 33085
imp 33086 89
+ 21234 379
= 17 33088
imp 33089 89
all 33090
imp 33091 89
imp 33092 89
imp 33087 33093
imp 33094 89
imp 33095 89
imp 21226 33096
imp 33097 89
imp 33098 89
imp 748 33099
imp 33100 89
imp 33101 89
all 33102
imp 33103 89
imp 33104 89
all 33105
imp 33106 89
imp 6516 16669
imp 33108 89
imp 33109 89
imp 33107 33110
imp 33111 89
imp 33112 89
imp 33083 33113
imp 33114 89
imp 33115 89
all 33116
imp 33117 89
imp 33118 89
all 33119
imp 33120 89
imp 33121 89
all 33122
imp 33123 89
imp 33124 89
all 33125
imp 33126 89
imp 33082 33127
imp 33128 89
imp 33078 33129
imp 33130 89
+ 1321 534
= 33132 1721
= 1046 5955
imp 33134 89
all 33135
imp 33136 89
+ 5960 379
= 17 33138
imp 33139 89
all 33140
imp 33141 89
imp 33142 89
imp 33137 33143
imp 33144 89
imp 33145 89
imp 5952 33146
imp 33147 89
imp 33148 89
imp 748 33149
imp 33150 89
imp 33151 89
all 33152
imp 33153 89
imp 33154 89
all 33155
imp 33156 89
imp 32264 1148
imp 5830 33158
imp 33157 33159
imp 33133 33160
imp 33131 33161
all 33162
all 33163
+ 5803 1
= 33165 1085
imp 33166 89
all 33167
imp 33168 89
imp 33169 16694
= 21176 1048
imp 33171 89
all 33172
imp 33173 89
= 21181 5907
s 6660
= 169 33176
imp 33177 89
all 33178
imp 33179 89
imp 33180 772
all 33181
all 33182
s 6445
* 33184 5
s 33185
= 1046 33186
imp 33187 89
all 33188
imp 33189 89
* 1 33186
+ 33191 379
= 17 33192
imp 33193 89
all 33194
imp 33195 89
imp 33196 89
imp 33190 33197
imp 33198 89
imp 33199 89
imp 33183 33200
imp 33201 89
imp 33202 89
imp 748 33203
imp 33204 89
imp 33205 89
all 33206
imp 33207 89
imp 33208 89
all 33209
imp 33210 89
imp 21254 16701
imp 33212 89
imp 33213 89
imp 33211 33214
imp 33215 89
imp 33216 89
imp 33175 33217
imp 33218 89
imp 33219 89
all 33220
imp 33221 89
imp 33222 89
all 33223
imp 33224 89
imp 33225 89
all 33226
imp 33227 89
imp 33228 89
all 33229
imp 33230 89
imp 33174 33231
imp 33232 89
imp 33170 33233
imp 33234 89
imp 1146 7596
imp 5980 33236
imp 32833 33237
imp 32809 33238
imp 33235 33239
all 33240
all 33241
all 33242
+ 5953 1
= 33244 1048
imp 33245 89
all 33246
imp 33247 89
imp 33248 1028
+ 1048 1
= 33250 5916
imp 33251 89
all 33252
imp 33253 89
+ 5907 112
= 33255 6048
s 21322
= 169 33257
imp 33258 89
all 33259
imp 33260 89
imp 33261 772
all 33262
all 33263
s 21183
* 33265 5
s 33266
= 1046 33267
imp 33268 89
all 33269
imp 33270 89
* 1 33267
+ 33272 379
= 17 33273
imp 33274 89
all 33275
imp 33276 89
imp 33277 89
imp 33271 33278
imp 33279 89
imp 33280 89
imp 33264 33281
imp 33282 89
imp 33283 89
imp 748 33284
imp 33285 89
imp 33286 89
all 33287
imp 33288 89
imp 33289 89
all 33290
imp 33291 89
= 577 33186
imp 33293 89
all 33294
imp 33295 89
+ 33191 127
= 17 33297
imp 33298 89
all 33299
imp 33300 89
imp 33301 89
imp 33296 33302
imp 33303 89
imp 33304 89
imp 33183 33305
imp 33306 89
imp 33307 89
imp 748 33308
imp 33309 89
imp 33310 89
all 33311
imp 33312 89
imp 33313 89
all 33314
imp 33315 89
imp 33316 1152
imp 33317 89
imp 33318 89
imp 33292 33319
imp 33320 89
imp 33321 89
imp 33256 33322
imp 33323 89
imp 33324 89
all 33325
imp 33326 89
imp 33327 89
all 33328
imp 33329 89
imp 33330 89
all 33331
imp 33332 89
imp 33333 89
all 33334
imp 33335 89
imp 33254 33336
imp 33337 89
imp 33249 33338
imp 33339 89
imp 6119 1252
imp 32892 33341
imp 32868 33342
imp 33340 33343
all 33344
all 33345
all 33346
all 33347
+ 6092 1
= 33349 527
imp 33350 89
all 33351
imp 33352 89
imp 33353 1028
= 1030 5759
imp 33355 89
all 33356
imp 33357 89
= 1035 6257
v n23
s 33360
= 169 33361
imp 33362 89
all 33363
imp 33364 89
imp 33365 772
all 33366
all 33367
s 33176
* 33369 5
s 33370
= 1046 33371
imp 33372 89
all 33373
imp 33374 89
* 1 33371
+ 33376 379
= 17 33377
imp 33378 89
all 33379
imp 33380 89
imp 33381 89
imp 33375 33382
imp 33383 89
imp 33384 89
imp 33368 33385
imp 33386 89
imp 33387 89
imp 748 33388
imp 33389 89
imp 33390 89
all 33391
imp 33392 89
imp 33393 89
all 33394
imp 33395 89
imp 33396 1155
imp 33397 89
imp 33398 89
imp 33359 33399
imp 33400 89
imp 33401 89
all 33402
imp 33403 89
imp 33404 89
all 33405
imp 33406 89
imp 33407 89
all 33408
imp 33409 89
imp 33410 89
all 33411
imp 33412 89
imp 33358 33413
imp 33414 89
imp 33354 33415
imp 33416 89
= 1177 5916
imp 32988 1253
imp 33418 33419
imp 33417 33420
all 33421
all 33422
all 33423
all 33424
all 33425
spec 1262 1222 3582
spec 33426 1022 33427
spec 33348 379 33428
spec 33243 127 33429
spec 33164 32340 33430
spec 33072 32343 33431
spec 32953 5 33432
mp 32857 33433 3582
= 32917 1
+ 534 127
s 33436
+ 705 379
s 33438
= 33439 193
refl 33437
law 33441
subst 33440 33436 705 3582 33442
+ 127 534
+ 51 33444
= 1 33439
= 33439 1
+ 33444 51
+ 379 705
+ 33449 51
= 33450 1
+ 127 7073
spec 29004 534 29010
+ 127 7168
+ 379 9869
= 33455 2820
refl 33454
law 33457
subst 33456 7168 7073 9868 33458
+ 33449 1
+ 379 7088
= 33460 33461
+ 28809 1
= 33463 29005
all 33464
spec 23 127 3582
spec 33465 534 33466
spec 33462 51 33467
subst 33451 33454 33452 33459 33468
subst 33451 33452 33445 33453 33469
s 33444
= 1 33450
+ 33444 0
s 33473
+ 33449 0
s 33475
= 33476 193
add0 33444
law 33478
refl 33474
law 33480
subst 33477 33473 33444 33479 33481
addS 33444 0
law 33483
subst 33451 33474 33471 33482 33484
refl 33448
law 33486
subst 33472 33448 33471 33485 33487
spec 9866 127 9867
subst 33440 33436 33444 33489 33442
subst 33447 33471 33448 33488 33490
subst 33447 33448 33445 33470 33491
subst 33446 33437 33445 33492 33442
+ 7073 127
+ 9835 379
= 33495 1
+ 51 33436
+ 51 33438
= 33498 231
refl 33497
law 33500
subst 33499 33436 33444 33489 33501
spec 10004 127 10005
subst 33496 33497 33445 33502 33503
= 32917 3670
refl 32797
law 33506
subst 33505 1022 7073 9886 33507
subst 33435 33494 33445 33504 33508
subst 33435 33445 33437 33493 33509
subst 33435 33437 1222 33443 33510
mp 32798 33434 33511
= 4610 1723
imp 33513 89
all 33514
imp 33515 89
+ 1728 527
= 17 33517
imp 33518 89
all 33519
imp 33520 89
imp 33521 89
imp 33516 33522
imp 33523 89
imp 33524 89
imp 1720 33525
imp 33526 89
imp 33527 89
imp 748 33528
imp 33529 89
imp 33530 89
all 33531
imp 33532 89
imp 33533 89
all 33534
imp 33535 89
= 680 1087
imp 33537 89
all 33538
imp 33539 89
+ 1092 112
= 17 33541
imp 33542 89
all 33543
imp 33544 89
imp 33545 89
imp 33540 33546
imp 33547 89
imp 33548 89
imp 1083 33549
imp 33550 89
imp 33551 89
imp 748 33552
imp 33553 89
imp 33554 89
all 33555
imp 33556 89
imp 33557 89
all 33558
imp 33559 89
* 1085 112
s 33561
+ 33562 1
= 33563 10471
imp 33564 89
all 33565
imp 33566 89
+ 10476 33561
= 17 33568
imp 33569 89
all 33570
imp 33571 89
imp 33572 89
imp 33567 33573
imp 33574 89
imp 33575 89
imp 10469 33576
imp 33577 89
imp 33578 89
imp 748 33579
imp 33580 89
imp 33581 89
all 33582
imp 33583 89
imp 33584 89
all 33585
imp 33586 89
imp 33560 33587
spec 884 705 3582
spec 33588 112 33589
mp 33536 33590 3582
mp 32796 33512 33591
= 680 1723
imp 33593 89
all 33594
imp 33595 89
+ 1728 112
= 17 33597
imp 33598 89
all 33599
imp 33600 89
imp 33601 89
imp 33596 33602
imp 33603 89
imp 33604 89
imp 1720 33605
imp 33606 89
imp 33607 89
imp 748 33608
imp 33609 89
imp 33610 89
all 33611
imp 33612 89
imp 33613 89
all 33614
imp 33615 89
* 1721 112
s 33617
+ 33618 1
= 33619 1884
imp 33620 89
all 33621
imp 33622 89
+ 1889 33617
= 17 33624
imp 33625 89
all 33626
imp 33627 89
imp 33628 89
imp 33623 33629
imp 33630 89
imp 33631 89
imp 1881 33632
imp 33633 89
imp 33634 89
imp 748 33635
imp 33636 89
imp 33637 89
all 33638
imp 33639 89
imp 33640 89
all 33641
imp 33642 89
imp 33616 33643
spec 884 534 3582
spec 33644 17 33645
mp 1348 33646 3582
mp 32769 33592 33647
mp 1667 33648 3582
subst 32742 32345 32340 33649 32738
subst 32342 32345 32336 32741 33650
* 1187 1
= 32338 33652
= 33436 705
= 5487 705
imp 33655 89
all 33656
imp 33657 89
imp 33658 16958
= 7088 794
imp 33660 89
all 33661
imp 33662 89
+ 1179 112
= 33664 1084
= 1046 17009
imp 33666 89
all 33667
imp 33668 89
+ 17014 379
= 17 33670
imp 33671 89
all 33672
imp 33673 89
imp 33674 89
imp 33669 33675
imp 33676 89
imp 33677 89
imp 17007 33678
imp 33679 89
imp 33680 89
imp 748 33681
imp 33682 89
imp 33683 89
all 33684
imp 33685 89
imp 33686 89
all 33687
imp 33688 89
= 169 5226
imp 33690 89
all 33691
imp 33692 89
imp 33693 772
all 33694
all 33695
* 5916 5
s 33697
= 577 33698
imp 33699 89
all 33700
imp 33701 89
* 1 33698
+ 33703 127
= 17 33704
imp 33705 89
all 33706
imp 33707 89
imp 33708 89
imp 33702 33709
imp 33710 89
imp 33711 89
imp 33696 33712
imp 33713 89
imp 33714 89
imp 748 33715
imp 33716 89
imp 33717 89
all 33718
imp 33719 89
imp 33720 89
all 33721
imp 33722 89
imp 33723 17040
imp 33724 89
imp 33725 89
imp 33689 33726
imp 33727 89
imp 33728 89
imp 33665 33729
imp 33730 89
imp 33731 89
all 33732
imp 33733 89
imp 33734 89
all 33735
imp 33736 89
imp 33737 89
all 33738
imp 33739 89
imp 33740 89
all 33741
imp 33742 89
imp 33663 33743
imp 33744 89
imp 33659 33745
imp 33746 89
= 5579 794
imp 33748 89
all 33749
imp 33750 89
imp 33751 12360
= 9988 1036
imp 33753 89
all 33754
imp 33755 89
= 16964 1047
= 1046 11846
imp 33758 89
all 33759
imp 33760 89
+ 11851 379
= 17 33762
imp 33763 89
all 33764
imp 33765 89
imp 33766 89
imp 33761 33767
imp 33768 89
imp 33769 89
imp 11844 33770
imp 33771 89
imp 33772 89
imp 748 33773
imp 33774 89
imp 33775 89
all 33776
imp 33777 89
imp 33778 89
all 33779
imp 33780 89
imp 17034 12367
imp 33782 89
imp 33783 89
imp 33781 33784
imp 33785 89
imp 33786 89
imp 33757 33787
imp 33788 89
imp 33789 89
all 33790
imp 33791 89
imp 33792 89
all 33793
imp 33794 89
imp 33795 89
all 33796
imp 33797 89
imp 33798 89
all 33799
imp 33800 89
imp 33756 33801
imp 33802 89
imp 33752 33803
imp 33804 89
= 33438 794
= 1023 1087
imp 33807 89
all 33808
imp 33809 89
+ 1092 534
= 17 33811
imp 33812 89
all 33813
imp 33814 89
imp 33815 89
imp 33810 33816
imp 33817 89
imp 33818 89
imp 1083 33819
imp 33820 89
imp 33821 89
imp 748 33822
imp 33823 89
imp 33824 89
all 33825
imp 33826 89
imp 33827 89
all 33828
imp 33829 89
* 253 534
= 33831 127
imp 32209 33832
imp 33536 33833
imp 33830 33834
imp 33806 33835
imp 33805 33836
= 6438 1036
imp 33838 89
all 33839
imp 33840 89
imp 33841 16662
= 11799 1076
= 1046 11991
imp 33844 89
all 33845
imp 33846 89
+ 11996 379
= 17 33848
imp 33849 89
all 33850
imp 33851 89
imp 33852 89
imp 33847 33853
imp 33854 89
imp 33855 89
imp 11989 33856
imp 33857 89
imp 33858 89
imp 748 33859
imp 33860 89
imp 33861 89
all 33862
imp 33863 89
imp 33864 89
all 33865
imp 33866 89
imp 11871 16669
imp 33868 89
imp 33869 89
imp 33867 33870
imp 33871 89
imp 33872 89
imp 33843 33873
imp 33874 89
imp 33875 89
all 33876
imp 33877 89
imp 33878 89
all 33879
imp 33880 89
imp 33881 89
all 33882
imp 33883 89
imp 33884 89
all 33885
imp 33886 89
imp 6754 33887
imp 33888 89
imp 33842 33889
imp 33890 89
+ 794 527
= 33892 1036
= 5449 1050
imp 33894 89
all 33895
imp 33896 89
+ 1055 705
= 17 33898
imp 33899 89
all 33900
imp 33901 89
imp 33902 89
imp 33897 33903
imp 33904 89
imp 33905 89
imp 1045 33906
imp 33907 89
imp 33908 89
imp 748 33909
imp 33910 89
imp 33911 89
all 33912
imp 33913 89
imp 33914 89
all 33915
imp 33916 89
= 1147 379
imp 33065 33918
imp 1112 33919
imp 33917 33920
imp 33893 33921
imp 33891 33922
all 33923
= 21176 1179
imp 33925 89
all 33926
imp 33927 89
imp 33928 16694
= 6755 1084
imp 33930 89
all 33931
imp 33932 89
= 11944 1038
= 1046 12121
imp 33935 89
all 33936
imp 33937 89
+ 12126 379
= 17 33939
imp 33940 89
all 33941
imp 33942 89
imp 33943 89
imp 33938 33944
imp 33945 89
imp 33946 89
imp 12119 33947
imp 33948 89
imp 33949 89
imp 748 33950
imp 33951 89
imp 33952 89
all 33953
imp 33954 89
imp 33955 89
all 33956
imp 33957 89
imp 12016 16701
imp 33959 89
imp 33960 89
imp 33958 33961
imp 33962 89
imp 33963 89
imp 33934 33964
imp 33965 89
imp 33966 89
all 33967
imp 33968 89
imp 33969 89
all 33970
imp 33971 89
imp 33972 89
all 33973
imp 33974 89
imp 33975 89
all 33976
imp 33977 89
imp 33933 33978
imp 33979 89
imp 33929 33980
imp 33981 89
+ 1036 534
= 33983 1179
= 1046 33698
imp 33985 89
all 33986
imp 33987 89
+ 33703 379
= 17 33989
imp 33990 89
all 33991
imp 33992 89
imp 33993 89
imp 33988 33994
imp 33995 89
imp 33996 89
imp 33696 33997
imp 33998 89
imp 33999 89
imp 748 34000
imp 34001 89
imp 34002 89
all 34003
imp 34004 89
imp 34005 89
all 34006
imp 34007 89
= 577 1050
imp 34009 89
all 34010
imp 34011 89
+ 1055 127
= 17 34013
imp 34014 89
all 34015
imp 34016 89
imp 34017 89
imp 34012 34018
imp 34019 89
imp 34020 89
imp 1045 34021
imp 34022 89
imp 34023 89
imp 748 34024
imp 34025 89
imp 34026 89
all 34027
imp 34028 89
imp 34029 89
all 34030
imp 34031 89
imp 32264 7596
imp 34032 34033
imp 34008 34034
imp 33984 34035
imp 33982 34036
all 34037
all 34038
= 33250 1084
imp 34040 89
all 34041
imp 34042 89
= 1036 0
imp 34043 34044
= 6791 1047
imp 34046 89
all 34047
imp 34048 89
= 12074 5226
= 1046 15821
imp 34051 89
all 34052
imp 34053 89
+ 15826 379
= 17 34055
imp 34056 89
all 34057
imp 34058 89
imp 34059 89
imp 34054 34060
imp 34061 89
imp 34062 89
imp 15819 34063
imp 34064 89
imp 34065 89
imp 748 34066
imp 34067 89
imp 34068 89
all 34069
imp 34070 89
imp 34071 89
all 34072
imp 34073 89
* 59 1076
= 34075 17
imp 34076 89
imp 1146 34077
imp 34078 89
imp 34079 89
imp 12146 34080
imp 34081 89
imp 34082 89
imp 34074 34083
imp 34084 89
imp 34085 89
imp 34050 34086
imp 34087 89
imp 34088 89
all 34089
imp 34090 89
imp 34091 89
all 34092
imp 34093 89
imp 34094 89
all 34095
imp 34096 89
imp 34097 89
all 34098
imp 34099 89
imp 34049 34100
imp 34101 89
imp 34045 34102
imp 34103 89
imp 1146 17036
imp 33723 34105
imp 33689 34106
imp 33665 34107
imp 34104 34108
all 34109
all 34110
all 34111
+ 5916 1
= 34113 1047
imp 34114 89
all 34115
imp 34116 89
imp 34117 1028
= 15744 1076
imp 34119 89
all 34120
imp 34121 89
= 15775 5510
= 1046 21367
imp 34124 89
all 34125
imp 34126 89
+ 21372 379
= 17 34128
imp 34129 89
all 34130
imp 34131 89
imp 34132 89
imp 34127 34133
imp 34134 89
imp 34135 89
imp 21365 34136
imp 34137 89
imp 34138 89
imp 748 34139
imp 34140 89
imp 34141 89
all 34142
imp 34143 89
imp 34144 89
all 34145
imp 34146 89
imp 15846 1152
imp 34148 89
imp 34149 89
imp 34147 34150
imp 34151 89
imp 34152 89
imp 34123 34153
imp 34154 89
imp 34155 89
all 34156
imp 34157 89
imp 34158 89
all 34159
imp 34160 89
imp 34161 89
all 34162
imp 34163 89
imp 34164 89
all 34165
imp 34166 89
imp 34122 34167
imp 34168 89
imp 34118 34169
imp 34170 89
imp 17034 1252
imp 33781 34172
imp 33757 34173
imp 34171 34174
all 34175
all 34176
all 34177
all 34178
+ 5759 1
= 34180 527
imp 34181 89
all 34182
imp 34183 89
imp 34184 1028
= 1030 1038
imp 34186 89
all 34187
imp 34188 89
= 1035 5595
= 169 33360
imp 34191 89
all 34192
imp 34193 89
imp 34194 772
all 34195
all 34196
* 33176 5
s 34198
= 1046 34199
imp 34200 89
all 34201
imp 34202 89
* 1 34199
+ 34204 379
= 17 34205
imp 34206 89
all 34207
imp 34208 89
imp 34209 89
imp 34203 34210
imp 34211 89
imp 34212 89
imp 34197 34213
imp 34214 89
imp 34215 89
imp 748 34216
imp 34217 89
imp 34218 89
all 34219
imp 34220 89
imp 34221 89
all 34222
imp 34223 89
imp 34224 1155
imp 34225 89
imp 34226 89
imp 34190 34227
imp 34228 89
imp 34229 89
all 34230
imp 34231 89
imp 34232 89
all 34233
imp 34234 89
imp 34235 89
all 34236
imp 34237 89
imp 34238 89
all 34239
imp 34240 89
imp 34189 34241
imp 34242 89
imp 34185 34243
imp 34244 89
= 1177 1076
imp 33867 1253
imp 34246 34247
imp 34245 34248
all 34249
all 34250
all 34251
all 34252
all 34253
spec 1262 705 3582
spec 34254 534 34255
spec 34179 527 34256
spec 34112 127 34257
spec 34039 112 34258
spec 33924 17 34259
spec 33837 5 34260
mp 33747 34261 3582
mp 33654 34262 3582
mp 33536 34263 3582
mp 1348 34264 3582
mp 1667 34265 3582
refl 32335
law 34267
subst 33653 32334 112 34266 34268
subst 32339 32340 32336 33651 34269
* 5 8239
* 17 32359
* 5 34272
+ 34271 34273
= 1 32338
* 9835 34271
* 17 8267
* 11422 34277
= 34278 1
* 51 34271
* 705 34271
+ 34280 34281
* 51 34277
* 794 34277
+ 34283 34284
= 34285 1
+ 34271 34281
+ 34277 34284
+ 34277 1
= 34288 34289
= 34284 1
* 705 8239
* 5 34292
* 794 8267
* 17 34294
= 34295 70
= 34294 1
* 17 32606
* 112 11313
= 34299 253
spec 14188 527 14189
refl 34298
law 34302
subst 34300 32606 32359 34301 34303
* 13956 527
spec 14179 527 14180
* 14182 527
* 14184 534
= 34308 7250
refl 34307
law 34310
subst 34309 14182 13956 14190 34311
= 1 34308
spec 14197 527 14204
subst 34313 34307 34292 34314 34311
subst 34297 34307 34305 34312 34315
subst 34297 34305 34298 34306 34316
subst 34297 34298 34272 34304 34317
refl 34293
law 34319
subst 34296 34292 34272 34318 34320
* 14212 8239
spec 14216 8239 14217
* 4359 8239
* 13020 8267
* 1 8267
= 34325 34326
refl 34324
law 34328
subst 34327 4359 14212 14223 34329
= 1 34325
spec 14230 8239 14231
subst 34331 34324 34281 34332 34329
subst 34291 34324 34322 34330 34333
subst 34291 34322 34293 34323 34334
subst 34291 34293 34273 34321 34335
refl 34287
law 34337
subst 34290 34281 34273 34336 34338
+ 1 34284
= 34285 34340
spec 56 34271 3582
refl 34282
law 34343
subst 34341 34280 34271 34342 34344
subst 34286 34287 34274 34339 34345
spec 17987 34271 17988
subst 34279 34282 34274 34346 34347
* 9835 32334
* 11422 32337
= 34350 17985
= 32337 1
* 13955 527
spec 15236 527 15237
= 32337 7250
refl 32334
law 34356
subst 34355 69 13955 14435 34357
subst 34352 34353 34271 34354 34358
refl 34349
law 34360
subst 34351 32334 34271 34359 34361
* 1 32337
= 32338 34363
subst 34364 1222 9835 17684 34268
subst 32339 34349 34276 34362 34365
subst 32339 34276 34274 34348 34366
subst 34275 32335 34274 34367 34268
* 32360 13955
+ 534 10769
* 34370 13996
= 34371 1
* 527 13955
* 32359 13955
+ 34373 34374
* 534 13996
* 10769 13996
+ 34376 34377
= 34378 1
+ 34271 34374
+ 34277 34377
= 34381 34289
= 34377 1
* 527 13957
* 534 14029
= 34385 1
* 527 13956
* 5 34387
* 534 14028
* 17 34389
= 34390 70
= 34389 1
* 8239 705
spec 8612 705 8618
* 4004 705
* 8544 794
= 34396 14187
refl 34395
law 34398
subst 34397 4004 8239 8623 34399
= 1 34396
spec 8630 705 8636
subst 34401 34395 34387 34402 34399
subst 34392 34395 34393 34400 34403
subst 34392 34393 34272 34394 34404
refl 34388
law 34406
subst 34391 34387 34272 34405 34407
* 5 527
* 34409 13956
* 32376 1
* 17 7249
= 34411 34412
spec 14128 527 14129
spec 34413 13956 34414
* 4018 13956
* 32452 14028
* 1 14028
= 34417 34418
spec 7251 5 7252
refl 34416
law 34421
subst 34419 4018 34409 34420 34422
= 1 34417
* 32452 1
* 534 70
= 34425 34426
spec 8634 5 8635
spec 34427 13956 34428
subst 34424 34416 34384 34429 34422
subst 34386 34416 34410 34423 34430
subst 34386 34410 34388 34415 34431
subst 34386 34388 34273 34408 34432
* 527 14020
* 534 14023
= 34435 7249
refl 34434
law 34437
subst 34436 14020 13957 14338 34438
* 10769 1
* 534 10120
= 34440 34441
spec 8634 705 8635
spec 34442 13955 34443
subst 34383 34434 34384 34439 34444
subst 34383 34384 34273 34433 34445
refl 34380
law 34447
subst 34382 34374 34273 34446 34448
+ 1 34377
= 34378 34450
= 34376 1
* 5 4004
* 17 8544
= 34454 70
refl 34453
law 34456
subst 34455 4004 8239 8623 34457
* 34409 17
spec 34413 17 34414
* 4018 17
* 32452 112
= 34462 2648
refl 34461
law 34464
subst 34463 4018 34409 34420 34465
= 1 34462
spec 34427 17 34428
subst 34467 34461 34373 34468 34465
subst 34452 34461 34459 34466 34469
subst 34452 34459 34453 34460 34470
subst 34452 34453 34271 34458 34471
refl 34375
law 34473
subst 34451 34373 34271 34472 34474
subst 34379 34380 34274 34449 34475
* 34370 1
+ 7249 34440
= 34477 34478
spec 7271 32359 7272
spec 34479 13955 34480
subst 34372 34375 34274 34476 34481
* 32360 69
* 34370 363
= 34484 34477
refl 34483
law 34486
subst 34485 69 13955 14435 34487
= 32332 14439
= 32313 1
* 9835 527
* 11422 534
= 34492 1
+ 4813 32606
+ 4842 11313
= 34495 1
+ 527 32606
+ 534 11313
= 34498 7039
refl 34497
law 34500
subst 34499 32606 32359 34301 34501
+ 1 11313
= 34495 34503
refl 34494
law 34505
subst 34504 4813 527 7123 34506
subst 34496 34497 32360 34502 34507
spec 17987 527 17988
subst 34493 34494 32360 34508 34509
= 32313 7250
refl 32307
law 34512
subst 34511 1222 9835 17684 34513
subst 34490 34491 32360 34510 34514
* 32307 69
refl 34516
law 34517
subst 34489 32307 32360 34515 34518
subst 32333 34483 34369 34488 34519
subst 32333 34369 34274 34482 34520
subst 32333 34274 32335 34368 34521
subst 32333 32335 32336 34270 34522
subst 32331 69 193 3582 34523
mp 32312 32328 34524
mp 32309 3582 34525
intro 34526
gen 34527
mp 32227 32306 34528
intro 34529
dne 34530
mp 32224 3582 34531
intro 34532
gen 34533
mp 32220 32221 34534
intro 34535
dne 34536
mp 32218 3582 34537
intro 34538
gen 34539
mp 32211 32212 34540
intro 34541
dne 34542
mp 32215 3582 34543
intro 34544
gen 34545
mp 32211 32212 34546
intro 34547
dne 34548
mp 32185 3582 34549
intro 34550
gen 34551
mp 1310 32182 34552
intro 34553
dne 34554
mp 2590 3582 34555
intro 34556
= 586 32184
imp 1706 191
imp 1748 5046
imp 34560 89
imp 34561 89
imp 1713 34562
imp 34563 89
imp 34564 89
all 34565
imp 34566 89
imp 34567 89
all 34568
imp 34569 89
imp 34570 89
all 34571
imp 34572 89
imp 34573 89
all 34574
imp 34575 89
imp 1711 34576
imp 34577 89
imp 34559 34578
imp 34579 89
imp 34580 191
imp 1706 34581
= 4610 17
imp 34583 89
all 34584
imp 34585 89
imp 34586 191
= 25 527
imp 34588 89
all 34589
imp 34590 89
= 1177 794
= 1046 1087
imp 34593 89
all 34594
imp 34595 89
+ 1092 379
= 17 34597
imp 34598 89
all 34599
imp 34600 89
imp 34601 89
imp 34596 34602
imp 34603 89
imp 34604 89
imp 1083 34605
imp 34606 89
imp 34607 89
imp 748 34608
imp 34609 89
imp 34610 89
all 34611
imp 34612 89
imp 34613 89
all 34614
imp 34615 89
imp 34616 1275
imp 34617 89
imp 34618 89
imp 34592 34619
imp 34620 89
imp 34621 89
all 34622
imp 34623 89
imp 34624 89
all 34625
imp 34626 89
imp 34627 89
all 34628
imp 34629 89
imp 34630 89
all 34631
imp 34632 89
imp 34591 34633
imp 34634 89
imp 34587 34635
imp 34636 89
imp 34637 191
imp 34586 34638
all 34639
spec 1300 112 3582
spec 34640 17 34641
spec 34582 5 34642
mp 1305 34643 3582
mp 1402 34644 3582
subst 4785 5 0 34645 4931
* 576 0
= 34647 30815
imp 1872 191
imp 1909 1845
imp 34650 89
imp 34651 89
imp 1874 34652
imp 34653 89
imp 34654 89
all 34655
imp 34656 89
imp 34657 89
all 34658
imp 34659 89
imp 34660 89
all 34661
imp 34662 89
imp 34663 89
all 34664
imp 34665 89
imp 582 34666
imp 34667 89
imp 34649 34668
imp 34669 89
imp 34670 191
imp 1872 34671
+ 6974 1
= 34673 17
imp 34674 89
all 34675
imp 34676 89
imp 34677 191
= 25 844
imp 34679 89
all 34680
imp 34681 89
= 1177 1187
= 1046 10471
imp 34684 89
all 34685
imp 34686 89
+ 10476 379
= 17 34688
imp 34689 89
all 34690
imp 34691 89
imp 34692 89
imp 34687 34693
imp 34694 89
imp 34695 89
imp 10469 34696
imp 34697 89
imp 34698 89
imp 748 34699
imp 34700 89
imp 34701 89
all 34702
imp 34703 89
imp 34704 89
all 34705
imp 34706 89
imp 34707 1275
imp 34708 89
imp 34709 89
imp 34683 34710
imp 34711 89
imp 34712 89
all 34713
imp 34714 89
imp 34715 89
all 34716
imp 34717 89
imp 34718 89
all 34719
imp 34720 89
imp 34721 89
all 34722
imp 34723 89
imp 34682 34724
imp 34725 89
imp 34678 34726
imp 34727 89
imp 34728 191
imp 34677 34729
all 34730
spec 1300 298 3582
spec 34731 168 34732
spec 34672 1 34733
= 1868 6
imp 34735 89
all 34736
imp 34737 89
imp 4718 34738
spec 175 298 3582
spec 34739 17 34740
mp 1305 34741 3582
mp 2050 34734 34742
mp 2587 34743 3582
subst 4448 1 0 34744 4457
= 34647 1
* 0 168
* 0 298
= 1 34748
= 34748 1
* 0 26109
spec 49 26109 3582
= 34748 48
= 298 1
+ 1 112
= 113 34755
spec 15 17 3582
spec 34756 51 34757
= 1 2443
= 2443 1
= 31685 193
add0 17
law 34762
refl 26282
law 34764
subst 34761 26281 17 34763 34765
addS 17 0
law 34767
subst 34760 26282 168 34766 34768
refl 2622
law 34770
subst 34759 2622 168 34769 34771
subst 34754 2622 26109 34758 34772
refl 34747
law 34774
subst 34753 168 26109 34773 34775
subst 34750 34751 0 34752 34776
subst 34749 34747 0 34777 34775
* 31075 0
mul0 31075
law 34780
= 34647 9911
* 298 0
refl 34783
law 34784
subst 34782 298 31075 31698 34785
subst 34746 34779 0 34781 34786
subst 34746 0 34747 34778 34787
subst 34648 0 1 34745 34788
subst 34558 0 5 34646 34789
mp 2590 3582 34790
intro 34791
mp 32173 34557 34792
intro 34793
dne 34794
intro 34795
intro 34796
gen 34797
gen 34798
gen 34799
gen 34800
mp 2596 32172 34801
intro 34802
= 1 2116
subst 34804 2559 24907 25486 25484
= 2371 112
imp 34806 89
all 34807
imp 34808 89
imp 34809 1306
= 113 2193
imp 34811 89
all 34812
imp 34813 89
= 1312 2381
imp 2418 1381
imp 34816 89
imp 34817 89
imp 34815 34818
imp 34819 89
imp 34820 89
all 34821
imp 34822 89
imp 34823 89
all 34824
imp 34825 89
imp 34826 89
all 34827
imp 34828 89
imp 34829 89
all 34830
imp 34831 89
imp 34814 34832
imp 34833 89
imp 34810 34834
imp 34835 89
s 2370
+ 34837 1
= 34838 298
imp 34839 89
all 34840
imp 34841 89
imp 34842 191
= 680 2370
imp 34844 89
all 34845
imp 34846 89
= 1985 31371
= 169 30751
imp 34849 89
all 34850
imp 34851 89
imp 34852 772
all 34853
all 34854
s 2391
* 34856 5
s 34857
= 1046 34858
imp 34859 89
all 34860
imp 34861 89
* 1 34858
+ 34863 379
= 17 34864
imp 34865 89
all 34866
imp 34867 89
imp 34868 89
imp 34862 34869
imp 34870 89
imp 34871 89
imp 34855 34872
imp 34873 89
imp 34874 89
imp 748 34875
imp 34876 89
imp 34877 89
all 34878
imp 34879 89
imp 34880 89
all 34881
imp 34882 89
imp 34883 2024
imp 34884 89
imp 34885 89
imp 34848 34886
imp 34887 89
imp 34888 89
all 34889
imp 34890 89
imp 34891 89
all 34892
imp 34893 89
imp 34894 89
all 34895
imp 34896 89
imp 34897 89
all 34898
imp 34899 89
imp 34847 34900
imp 34901 89
imp 34843 34902
imp 34903 89
s 30662
+ 34905 1
= 34906 576
imp 34907 89
all 34908
imp 34909 89
imp 34910 1306
= 577 30662
imp 34912 89
all 34913
imp 34914 89
= 1806 31510
= 169 31390
imp 34917 89
all 34918
imp 34919 89
imp 34920 772
all 34921
all 34922
s 30681
* 34924 5
s 34925
= 1046 34926
imp 34927 89
all 34928
imp 34929 89
* 1 34926
+ 34931 379
= 17 34932
imp 34933 89
all 34934
imp 34935 89
imp 34936 89
imp 34930 34937
imp 34938 89
imp 34939 89
imp 34923 34940
imp 34941 89
imp 34942 89
imp 748 34943
imp 34944 89
imp 34945 89
all 34946
imp 34947 89
imp 34948 89
all 34949
imp 34950 89
imp 1842 1378
imp 34952 89
imp 34953 89
imp 34951 34954
imp 34955 89
imp 34956 89
imp 34916 34957
imp 34958 89
imp 34959 89
all 34960
imp 34961 89
imp 34962 89
all 34963
imp 34964 89
imp 34965 89
all 34966
imp 34967 89
imp 34968 89
all 34969
imp 34970 89
imp 34915 34971
imp 34972 89
imp 34911 34973
imp 34974 89
= 30663 127
imp 34976 89
all 34977
imp 34978 89
imp 34979 2291
= 128 3000
imp 34981 89
all 34982
imp 34983 89
= 1712 4955
imp 1772 2298
imp 34986 89
imp 34987 89
imp 30708 34988
imp 34989 89
imp 34990 89
imp 34985 34991
imp 34992 89
imp 34993 89
all 34994
imp 34995 89
imp 34996 89
all 34997
imp 34998 89
imp 34999 89
all 35000
imp 35001 89
imp 35002 89
all 35003
imp 35004 89
imp 34984 35005
imp 35006 89
imp 34980 35007
imp 35008 89
= 5 25
imp 30729 35010
imp 35009 35011
imp 34975 35012
s 30732
+ 35014 1
= 35015 578
imp 35016 89
all 35017
imp 35018 89
imp 35019 2291
= 1046 30732
imp 35021 89
all 35022
imp 35023 89
s 2139
= 3136 35025
= 169 31529
imp 35027 89
all 35028
imp 35029 89
imp 35030 772
all 35031
all 35032
s 30751
* 35034 5
s 35035
= 1046 35036
imp 35037 89
all 35038
imp 35039 89
* 1 35036
+ 35041 379
= 17 35042
imp 35043 89
all 35044
imp 35045 89
imp 35046 89
imp 35040 35047
imp 35048 89
imp 35049 89
imp 35033 35050
imp 35051 89
imp 35052 89
imp 748 35053
imp 35054 89
imp 35055 89
all 35056
imp 35057 89
imp 35058 89
all 35059
imp 35060 89
imp 35061 9567
imp 35062 89
imp 35063 89
imp 35026 35064
imp 35065 89
imp 35066 89
all 35067
imp 35068 89
imp 35069 89
all 35070
imp 35071 89
imp 35072 89
all 35073
imp 35074 89
imp 35075 89
all 35076
imp 35077 89
imp 35024 35078
imp 35079 89
imp 35020 35080
imp 35081 89
= 30733 379
imp 35083 89
all 35084
imp 35085 89
imp 35086 1306
= 2820 2904
imp 35088 89
all 35089
imp 35090 89
= 2915 2139
imp 2975 1378
imp 35093 89
imp 35094 89
imp 30778 35095
imp 35096 89
imp 35097 89
imp 35092 35098
imp 35099 89
imp 35100 89
all 35101
imp 35102 89
imp 35103 89
all 35104
imp 35105 89
imp 35106 89
all 35107
imp 35108 89
imp 35109 89
all 35110
imp 35111 89
imp 35091 35112
imp 35113 89
imp 35087 35114
imp 35115 89
imp 31341 2323
imp 35116 35117
imp 35082 35118
all 35119
s 31371
+ 35121 1
= 35122 844
imp 35123 89
all 35124
imp 35125 89
imp 35126 2291
= 4610 31371
imp 35128 89
all 35129
imp 35130 89
= 10426 2391
s 21309
= 169 35133
imp 35134 89
all 35135
imp 35136 89
imp 35137 772
all 35138
all 35139
s 31390
* 35141 5
s 35142
= 1046 35143
imp 35144 89
all 35145
imp 35146 89
* 1 35143
+ 35148 379
= 17 35149
imp 35150 89
all 35151
imp 35152 89
imp 35153 89
imp 35147 35154
imp 35155 89
imp 35156 89
imp 35140 35157
imp 35158 89
imp 35159 89
imp 748 35160
imp 35161 89
imp 35162 89
all 35163
imp 35164 89
imp 35165 89
all 35166
imp 35167 89
imp 10496 2298
imp 35169 89
imp 35170 89
imp 35168 35171
imp 35172 89
imp 35173 89
imp 35132 35174
imp 35175 89
imp 35176 89
all 35177
imp 35178 89
imp 35179 89
all 35180
imp 35181 89
imp 35182 89
all 35183
imp 35184 89
imp 35185 89
all 35186
imp 35187 89
imp 35131 35188
imp 35189 89
imp 35127 35190
imp 35191 89
= 31372 527
imp 35193 89
all 35194
imp 35195 89
imp 35196 1306
= 1030 2381
imp 35198 89
all 35199
imp 35200 89
= 1035 2215
imp 31417 31349
imp 35203 89
imp 35204 89
imp 35202 35205
imp 35206 89
imp 35207 89
all 35208
imp 35209 89
imp 35210 89
all 35211
imp 35212 89
imp 35213 89
all 35214
imp 35215 89
imp 35216 89
all 35217
imp 35218 89
imp 35201 35219
imp 35220 89
imp 35197 35221
imp 35222 89
imp 31438 2323
imp 35223 35224
imp 35192 35225
all 35226
all 35227
s 31510
+ 35229 1
= 35230 576
imp 35231 89
all 35232
imp 35233 89
imp 35234 2291
= 577 31510
imp 35236 89
all 35237
imp 35238 89
= 1806 30681
s 16973
= 169 35241
imp 35242 89
all 35243
imp 35244 89
imp 35245 772
all 35246
all 35247
s 31529
* 35249 5
s 35250
= 1046 35251
imp 35252 89
all 35253
imp 35254 89
* 1 35251
+ 35256 379
= 17 35257
imp 35258 89
all 35259
imp 35260 89
imp 35261 89
imp 35255 35262
imp 35263 89
imp 35264 89
imp 35248 35265
imp 35266 89
imp 35267 89
imp 748 35268
imp 35269 89
imp 35270 89
all 35271
imp 35272 89
imp 35273 89
all 35274
imp 35275 89
imp 35276 2301
imp 35277 89
imp 35278 89
imp 35240 35279
imp 35280 89
imp 35281 89
all 35282
imp 35283 89
imp 35284 89
all 35285
imp 35286 89
imp 35287 89
all 35288
imp 35289 89
imp 35290 89
all 35291
imp 35292 89
imp 35239 35293
imp 35294 89
imp 35235 35295
imp 35296 89
= 31511 127
imp 35298 89
all 35299
imp 35300 89
imp 35301 1306
= 128 4955
imp 35303 89
all 35304
imp 35305 89
= 1712 3021
imp 31556 1775
imp 35308 89
imp 35309 89
imp 35307 35310
imp 35311 89
imp 35312 89
all 35313
imp 35314 89
imp 35315 89
all 35316
imp 35317 89
imp 35318 89
all 35319
imp 35320 89
imp 35321 89
all 35322
imp 35323 89
imp 35306 35324
imp 35325 89
imp 35302 35326
imp 35327 89
= 31511 576
imp 35329 89
all 35330
imp 35331 89
imp 35332 191
= 577 4955
imp 35334 89
all 35335
imp 35336 89
= 1806 3021
imp 31556 1845
imp 35339 89
imp 35340 89
imp 35338 35341
imp 35342 89
imp 35343 89
all 35344
imp 35345 89
imp 35346 89
all 35347
imp 35348 89
imp 35349 89
all 35350
imp 35351 89
imp 35352 89
all 35353
imp 35354 89
imp 35337 35355
imp 35356 89
imp 35333 35357
imp 35358 89
imp 35359 2323
imp 35328 35360
imp 35297 35361
all 35362
all 35363
all 35364
spec 2330 2117 3582
spec 35365 17 35366
spec 35228 1 35367
spec 35120 5 35368
spec 35013 5 35369
= 34906 5
imp 35371 89
all 35372
imp 35373 89
imp 35374 1306
= 8 30662
imp 35376 89
all 35377
imp 35378 89
= 1618 31510
imp 34951 4985
imp 35381 89
imp 35382 89
imp 35380 35383
imp 35384 89
imp 35385 89
all 35386
imp 35387 89
imp 35388 89
all 35389
imp 35390 89
imp 35391 89
all 35392
imp 35393 89
imp 35394 89
all 35395
imp 35396 89
imp 35379 35397
imp 35398 89
imp 35375 35399
imp 35400 89
= 1 298
refl 168
law 35403
subst 35402 168 26109 34773 35404
subst 34760 26109 168 35405 34758
= 7 3669
imp 35407 89
all 35408
imp 35409 89
imp 35410 1306
= 31783 5
imp 35412 89
all 35413
imp 35414 89
= 31788 127
imp 31859 1378
imp 35417 89
imp 35418 89
imp 1487 35419
imp 35420 89
imp 35421 89
imp 35416 35422
imp 35423 89
imp 35424 89
all 35425
imp 35426 89
imp 35427 89
all 35428
imp 35429 89
imp 35430 89
all 35431
imp 35432 89
imp 35433 89
all 35434
imp 35435 89
imp 35415 35436
imp 35437 89
imp 35411 35438
imp 35439 89
* 732 2622
s 2117
= 2444 1
+ 51 25307
= 1 2370
= 2370 1
+ 25307 51
+ 30963 51
= 35448 1
+ 51 25461
+ 51 31072
= 35451 231
= 31072 1
+ 17 26109
+ 112 231
+ 51 113
= 35455 35456
+ 5 128
= 8426 35458
all 35459
spec 34 17 3582
spec 35460 51 35461
spec 35457 17 35462
= 31078 113
refl 25466
law 35465
subst 35464 2622 26109 34758 35466
+ 30834 1
+ 112 113
= 35468 35469
spec 8428 17 8429
spec 35470 51 35471
subst 35453 25466 35454 35467 35472
subst 35453 35454 25307 35463 35473
refl 35450
law 35475
subst 35452 25461 25307 35474 35476
+ 30963 1
+ 51 35468
= 35478 35479
spec 7103 24926 7104
spec 35480 51 35481
subst 35449 35450 35444 35477 35482
s 25307
= 1 35448
+ 25307 0
s 35486
+ 30963 0
s 35488
= 35489 193
add0 25307
law 35491
refl 35487
law 35493
subst 35490 35486 25307 35492 35494
addS 25307 0
law 35496
subst 35449 35487 35484 35495 35497
refl 35447
law 35499
subst 35485 35447 35484 35498 35500
= 2370 193
= 2193 1
s 24926
= 1 31072
+ 24926 0
s 35506
= 31270 193
add0 24926
law 35509
refl 35507
law 35511
subst 35508 35506 24926 35510 35512
addS 24926 0
law 35514
subst 35453 35507 35504 35513 35515
refl 25461
law 35517
subst 35505 25461 35504 35516 35518
= 2193 193
= 2192 1
= 31092 1
= 31030 1
= 31032 113
refl 25223
law 35525
subst 35524 2805 17 8771 35526
+ 1 3223
= 31030 35528
refl 25220
law 35530
subst 35529 2805 17 8771 35531
subst 35523 25223 24926 35527 35532
spec 7155 17 7156
subst 35522 25220 24926 35533 35534
= 2192 2648
refl 2116
law 35537
subst 35536 732 7070 7208 35538
subst 35521 25478 24926 35535 35539
refl 2117
law 35541
subst 35520 2116 24926 35540 35542
subst 35503 35504 25461 35519 35543
subst 35503 25461 25307 35474 35544
refl 35442
law 35546
subst 35502 2117 25307 35545 35547
subst 35446 35484 35447 35501 35548
subst 35446 35447 35444 35483 35549
subst 35445 35442 35444 35550 35547
* 7070 26109
* 7070 31075
= 35553 1
+ 26109 26109
+ 31075 31075
= 35556 1
+ 51 35454
+ 51 31076
= 35559 231
refl 35558
law 35561
subst 35560 35454 25307 35463 35562
+ 31075 1
= 35564 35456
spec 7103 17 7104
spec 35565 26109 35566
subst 35557 35558 35444 35563 35567
* 51 26109
+ 35569 35569
* 51 31075
+ 35571 35571
= 35572 1
+ 26109 35569
+ 31075 35571
= 35575 35564
= 35571 1
+ 4933 2805
+ 4933 3223
= 35579 1
+ 51 2805
+ 51 3223
= 35582 231
refl 35581
law 35584
subst 35583 2805 17 8771 35585
= 35579 35528
refl 35578
law 35588
subst 35587 4933 51 5010 35589
subst 35580 35581 26109 35586 35590
spec 7135 17 7141
subst 35577 35578 26109 35591 35592
refl 35574
law 35594
subst 35576 35569 26109 35593 35595
+ 1 35571
= 35572 35597
refl 35570
law 35599
subst 35598 35569 26109 35593 35600
subst 35573 35574 35555 35596 35601
spec 7155 26109 7156
subst 35554 35570 35555 35602 35603
subst 35554 35555 35444 35568 35604
* 7070 2622
* 7070 2443
= 35607 7153
refl 35606
law 35609
subst 35608 2622 26109 34758 35610
* 1 2443
= 2444 35612
refl 35441
law 35614
subst 35613 732 7070 7208 35615
subst 35443 35606 35552 35611 35616
subst 35443 35552 35444 35605 35617
subst 35443 35444 35442 35551 35618
subst 35440 35441 35442 35619 3582
subst 35401 2622 168 35406 35620
mp 34904 35370 35621
+ 168 17
= 35623 2117
+ 298 112
= 35625 2193
imp 34979 191
imp 30708 5046
imp 35628 89
imp 35629 89
imp 34985 35630
imp 35631 89
imp 35632 89
all 35633
imp 35634 89
imp 35635 89
all 35636
imp 35637 89
imp 35638 89
all 35639
imp 35640 89
imp 35641 89
all 35642
imp 35643 89
imp 34984 35644
imp 35645 89
imp 35627 35646
imp 35647 89
imp 30729 35648
imp 35626 35649
+ 576 5
= 35651 3000
imp 31341 30799
imp 35652 35653
all 35654
= 18 2904
= 31372 112
imp 35657 89
all 35658
imp 35659 89
imp 35660 191
= 113 2381
imp 35662 89
all 35663
imp 35664 89
= 1312 2215
imp 31417 1406
imp 35667 89
imp 35668 89
imp 35666 35669
imp 35670 89
imp 35671 89
all 35672
imp 35673 89
imp 35674 89
all 35675
imp 35676 89
imp 35677 89
all 35678
imp 35679 89
imp 35680 89
all 35681
imp 35682 89
imp 35665 35683
imp 35684 89
imp 35661 35685
imp 35686 89
= 31372 17
imp 35688 89
all 35689
imp 35690 89
imp 35691 191
= 25 2381
imp 35693 89
all 35694
imp 35695 89
= 1177 2215
imp 31417 1275
imp 35698 89
imp 35699 89
imp 35697 35700
imp 35701 89
imp 35702 89
all 35703
imp 35704 89
imp 35705 89
all 35706
imp 35707 89
imp 35708 89
all 35709
imp 35710 89
imp 35711 89
all 35712
imp 35713 89
imp 35696 35714
imp 35715 89
imp 35692 35716
imp 35717 89
imp 35687 35718
imp 35656 35719
all 35720
all 35721
spec 2368 2117 3582
spec 35722 168 35723
spec 35655 17 35724
spec 35650 5 35725
= 35625 1
= 1 2193
subst 35728 2117 25307 35545 35542
+ 26109 17
spec 35565 17 35566
= 35625 34755
refl 35623
law 35733
subst 35732 168 26109 34773 35734
subst 35727 35730 25307 35731 35735
subst 35727 25307 2117 35729 35736
mp 35624 35726 35737
mp 2442 35738 3582
mp 34836 35622 35739
mp 2442 35740 3582
subst 104 24907 2559 34805 35741
intro 35742
intro 35743
gen 35744
gen 35745
gen 35746
mp 2565 34803 35747
intro 35748
imp 32293 89
all 35750
spec 888 112 3582
= 1046 112
imp 35753 89
all 35754
imp 35755 89
imp 35756 1306
= 1312 705
imp 1748 1381
imp 35759 89
imp 35760 89
imp 35758 35761
imp 35762 89
imp 35763 89
all 35764
imp 35765 89
imp 35766 89
all 35767
imp 35768 89
imp 35769 89
all 35770
imp 35771 89
imp 35772 89
all 35773
imp 35774 89
imp 3421 35775
imp 35776 89
imp 35757 35777
imp 35778 89
= 4610 127
imp 35780 89
all 35781
imp 35782 89
imp 35783 2291
= 1712 794
imp 34616 34988
imp 35786 89
imp 35787 89
imp 35785 35788
imp 35789 89
imp 35790 89
all 35791
imp 35792 89
imp 35793 89
all 35794
imp 35795 89
imp 35796 89
all 35797
imp 35798 89
imp 35799 89
all 35800
imp 35801 89
imp 5027 35802
imp 35803 89
imp 35784 35804
imp 35805 89
= 1023 379
imp 35807 89
all 35808
imp 35809 89
imp 35810 3929
= 2915 1036
imp 2975 5836
imp 35813 89
imp 35814 89
imp 1075 35815
imp 35816 89
imp 35817 89
imp 35812 35818
imp 35819 89
imp 35820 89
all 35821
imp 35822 89
imp 35823 89
all 35824
imp 35825 89
imp 35826 89
all 35827
imp 35828 89
imp 35829 89
all 35830
imp 35831 89
imp 5080 35832
imp 35833 89
imp 35811 35834
imp 35835 89
* 64 112
= 35837 17
+ 127 379
= 35839 527
+ 379 527
= 35841 534
= 4610 1323
imp 35843 89
all 35844
imp 35845 89
+ 1328 527
= 17 35847
imp 35848 89
all 35849
imp 35850 89
imp 35851 89
imp 35846 35852
imp 35853 89
imp 35854 89
imp 1320 35855
imp 35856 89
imp 35857 89
imp 748 35858
imp 35859 89
imp 35860 89
all 35861
imp 35862 89
imp 35863 89
all 35864
imp 35865 89
= 1250 112
= 5449 527
imp 35868 89
all 35869
imp 35870 89
imp 35871 1028
= 1030 705
imp 35873 89
all 35874
imp 35875 89
= 1035 1179
imp 34008 1155
imp 35878 89
imp 35879 89
imp 35877 35880
imp 35881 89
imp 35882 89
all 35883
imp 35884 89
imp 35885 89
all 35886
imp 35887 89
imp 35888 89
all 35889
imp 35890 89
imp 35891 89
all 35892
imp 35893 89
imp 35876 35894
imp 35895 89
imp 35872 35896
imp 35897 89
imp 35867 35898
imp 33065 35899
imp 1249 35900
imp 35866 35901
imp 35842 35902
+ 527 534
= 35904 705
= 1023 1723
imp 35906 89
all 35907
imp 35908 89
+ 1728 534
= 17 35910
imp 35911 89
all 35912
imp 35913 89
imp 35914 89
imp 35909 35915
imp 35916 89
imp 35917 89
imp 1720 35918
imp 35919 89
imp 35920 89
imp 748 35921
imp 35922 89
imp 35923 89
all 35924
imp 35925 89
imp 35926 89
all 35927
imp 35928 89
= 1373 127
= 5487 534
imp 35931 89
all 35932
imp 35933 89
imp 35934 3994
= 7039 794
imp 35936 89
all 35937
imp 35938 89
+ 1036 112
= 35940 1084
imp 34032 7600
imp 35942 89
imp 35943 89
imp 33689 35944
imp 35945 89
imp 35946 89
imp 35941 35947
imp 35948 89
imp 35949 89
all 35950
imp 35951 89
imp 35952 89
all 35953
imp 35954 89
imp 35955 89
all 35956
imp 35957 89
imp 35958 89
all 35959
imp 35960 89
imp 35939 35961
imp 35962 89
imp 35935 35963
imp 35964 89
imp 35930 35965
imp 32264 35966
imp 1372 35967
imp 35929 35968
imp 35905 35969
all 35970
+ 534 705
= 35972 794
= 5579 705
imp 35974 89
all 35975
imp 35976 89
imp 35977 16958
= 7088 1036
imp 35979 89
all 35980
imp 35981 89
= 33664 1047
imp 33781 33726
imp 35984 89
imp 35985 89
imp 35983 35986
imp 35987 89
imp 35988 89
all 35989
imp 35990 89
imp 35991 89
all 35992
imp 35993 89
imp 35994 89
all 35995
imp 35996 89
imp 35997 89
all 35998
imp 35999 89
imp 35982 36000
imp 36001 89
imp 35978 36002
imp 36003 89
imp 2294 36004
imp 33616 36005
imp 1772 36006
imp 34616 36007
imp 35973 36008
all 36009
all 36010
= 6438 794
imp 36012 89
all 36013
imp 36014 89
imp 36015 12360
= 9988 1179
imp 36017 89
all 36018
imp 36019 89
= 16964 1076
imp 33867 33784
imp 36022 89
imp 36023 89
imp 36021 36024
imp 36025 89
imp 36026 89
all 36027
imp 36028 89
imp 36029 89
all 36030
imp 36031 89
imp 36032 89
all 36033
imp 36034 89
imp 36035 89
all 36036
imp 36037 89
imp 36020 36038
imp 36039 89
imp 36016 36040
imp 36041 89
imp 5832 36042
imp 1146 36043
imp 2975 36044
imp 1075 36045
imp 35812 36046
all 36047
all 36048
all 36049
= 21176 1036
imp 36051 89
all 36052
imp 36053 89
imp 36054 1028
= 6750 1084
imp 36056 89
all 36057
imp 36058 89
= 11799 1038
imp 33958 11874
imp 36061 89
imp 36062 89
imp 36060 36063
imp 36064 89
imp 36065 89
all 36066
imp 36067 89
imp 36068 89
all 36069
imp 36070 89
imp 36071 89
all 36072
imp 36073 89
imp 36074 89
all 36075
imp 36076 89
imp 36059 36077
imp 36078 89
imp 36055 36079
imp 36080 89
imp 1251 36081
imp 1146 36082
imp 1112 36083
imp 34008 36084
imp 35877 36085
all 36086
all 36087
all 36088
all 36089
= 1177 1084
= 33250 527
imp 36092 89
all 36093
imp 36094 89
imp 36095 1028
= 1030 1047
imp 36097 89
all 36098
imp 36099 89
= 1035 5226
imp 34074 1155
imp 36102 89
imp 36103 89
imp 36101 36104
imp 36105 89
imp 36106 89
all 36107
imp 36108 89
imp 36109 89
all 36110
imp 36111 89
imp 36112 89
all 36113
imp 36114 89
imp 36115 89
all 36116
imp 36117 89
imp 36100 36118
imp 36119 89
imp 36096 36120
imp 36121 89
imp 1251 36122
imp 1146 36123
imp 1249 36124
imp 33689 36125
imp 36091 36126
all 36127
all 36128
all 36129
all 36130
all 36131
spec 1444 527 3582
spec 36132 127 36133
spec 36090 112 36134
spec 36050 379 36135
spec 36011 17 36136
spec 35971 1 36137
spec 35903 5 36138
= 35841 1
+ 527 379
= 1 36141
+ 1 527
= 1030 36143
spec 15 379 3582
spec 36144 127 36145
refl 1910
law 36147
subst 36142 1910 35839 36146 36148
subst 36140 1910 527 3582 36149
mp 35840 36139 36150
mp 1214 36151 3582
mp 32293 36152 3582
mp 1249 36153 3582
* 13955 127
= 36155 1
* 59 112
= 1910 527
imp 1027 3929
imp 1112 5836
imp 36160 89
imp 36161 89
imp 1075 36162
imp 36163 89
imp 36164 89
imp 1037 36165
imp 36166 89
imp 36167 89
all 36168
imp 36169 89
imp 36170 89
all 36171
imp 36172 89
imp 36173 89
all 36174
imp 36175 89
imp 36176 89
all 36177
imp 36178 89
imp 1034 36179
imp 36180 89
imp 36159 36181
imp 36182 89
= 5449 534
imp 36184 89
all 36185
imp 36186 89
imp 36187 1028
= 7039 705
imp 36189 89
all 36190
imp 36191 89
= 35940 1179
imp 34032 1152
imp 36194 89
imp 36195 89
imp 34008 36196
imp 36197 89
imp 36198 89
imp 36193 36199
imp 36200 89
imp 36201 89
all 36202
imp 36203 89
imp 36204 89
all 36205
imp 36206 89
imp 36207 89
all 36208
imp 36209 89
imp 36210 89
all 36211
imp 36212 89
imp 36192 36213
imp 36214 89
imp 36188 36215
imp 36216 89
= 36141 534
* 70 127
= 36219 112
imp 32209 36220
imp 1214 36221
imp 35866 36222
imp 36218 36223
imp 36217 36224
imp 33658 3994
imp 33723 7600
imp 36227 89
imp 36228 89
imp 33689 36229
imp 36230 89
imp 36231 89
imp 33665 36232
imp 36233 89
imp 36234 89
all 36235
imp 36236 89
imp 36237 89
all 36238
imp 36239 89
imp 36240 89
all 36241
imp 36242 89
imp 36243 89
all 36244
imp 36245 89
imp 33663 36246
imp 36247 89
imp 36226 36248
imp 36249 89
+ 534 527
= 36251 705
imp 33065 35930
imp 1772 36253
imp 35929 36254
imp 36252 36255
imp 36250 36256
all 36257
imp 33751 16958
imp 33781 17043
imp 36260 89
imp 36261 89
imp 33757 36262
imp 36263 89
imp 36264 89
all 36265
imp 36266 89
imp 36267 89
all 36268
imp 36269 89
imp 36270 89
all 36271
imp 36272 89
imp 36273 89
all 36274
imp 36275 89
imp 33756 36276
imp 36277 89
imp 36259 36278
imp 36279 89
+ 705 534
= 36281 794
imp 32264 2294
imp 2975 36283
imp 34616 36284
imp 36282 36285
imp 36280 36286
all 36287
all 36288
imp 33841 12360
imp 33867 12370
imp 36291 89
imp 36292 89
imp 33843 36293
imp 36294 89
imp 36295 89
all 36296
imp 36297 89
imp 36298 89
all 36299
imp 36300 89
imp 36301 89
all 36302
imp 36303 89
imp 36304 89
all 36305
imp 36306 89
imp 6754 36307
imp 36308 89
imp 36290 36309
imp 36310 89
imp 1146 5832
imp 1112 36312
imp 1075 36313
imp 1037 36314
imp 36311 36315
all 36316
all 36317
all 36318
imp 33928 1028
imp 12016 1152
imp 36321 89
imp 36322 89
imp 33958 36323
imp 36324 89
imp 36325 89
imp 33934 36326
imp 36327 89
imp 36328 89
all 36329
imp 36330 89
imp 36331 89
all 36332
imp 36333 89
imp 36334 89
all 36335
imp 36336 89
imp 36337 89
all 36338
imp 36339 89
imp 33933 36340
imp 36341 89
imp 36320 36342
imp 36343 89
imp 34032 1252
imp 34008 36345
imp 36193 36346
imp 36344 36347
all 36348
all 36349
all 36350
all 36351
imp 33689 1253
imp 36091 36353
imp 36122 36354
all 36355
all 36356
all 36357
all 36358
all 36359
spec 1262 527 3582
spec 36360 379 36361
spec 36352 112 36362
spec 36319 127 36363
spec 36289 17 36364
spec 36258 5 36365
spec 36225 1 36366
mp 36183 36367 3582
mp 36158 36368 3582
mp 1214 36369 3582
mp 1249 36370 3582
mp 32293 36371 3582
* 1 28617
* 69 127
= 1 36374
= 36374 1
* 13955 1
* 5 70
= 36377 36378
spec 85 5 22366
spec 36379 112 36380
= 36374 2646
refl 36157
law 36383
subst 36382 59 64 25363 36384
subst 36376 35837 36373 36381 36385
subst 36375 36157 36373 36386 36384
subst 36156 36373 36157 36387 36381
subst 36156 36157 17 36372 36388
mp 35838 36154 36389
mp 35836 3582 36390
intro 36391
gen 36392
mp 35751 35752 36393
intro 36394
dne 36395
mp 35806 3582 36396
intro 36397
gen 36398
mp 35751 35752 36399
intro 36400
dne 36401
mp 35779 3582 36402
intro 36403
gen 36404
mp 35751 35752 36405
intro 36406
dne 36407
intro 36408
intro 36409
gen 36410
gen 36411
gen 36412
gen 36413
mp 2369 35749 36414
intro 36415
= 34673 578
imp 36417 89
all 36418
imp 36419 89
imp 36420 3929
= 1046 844
imp 36422 89
all 36423
imp 36424 89
= 3136 1187
imp 3198 5836
imp 36427 89
imp 36428 89
imp 34707 36429
imp 36430 89
imp 36431 89
imp 36426 36432
imp 36433 89
imp 36434 89
all 36435
imp 36436 89
imp 36437 89
all 36438
imp 36439 89
imp 36440 89
all 36441
imp 36442 89
imp 36443 89
all 36444
imp 36445 89
imp 36425 36446
imp 36447 89
imp 36421 36448
imp 36449 89
imp 36420 191
imp 34707 31320
imp 36452 89
imp 36453 89
imp 36426 36454
imp 36455 89
imp 36456 89
all 36457
imp 36458 89
imp 36459 89
all 36460
imp 36461 89
imp 36462 89
all 36463
imp 36464 89
imp 36465 89
all 36466
imp 36467 89
imp 36425 36468
imp 36469 89
imp 36451 36470
imp 36471 89
imp 36472 3632
imp 36450 36473
+ 5190 1
= 36475 844
imp 36476 89
all 36477
imp 36478 89
imp 36479 1306
= 4610 1022
imp 36481 89
all 36482
imp 36483 89
= 10426 1321
= 1046 5805
imp 36486 89
all 36487
imp 36488 89
+ 5810 379
= 17 36490
imp 36491 89
all 36492
imp 36493 89
imp 36494 89
imp 36489 36495
imp 36496 89
imp 36497 89
imp 5802 36498
imp 36499 89
imp 36500 89
imp 748 36501
imp 36502 89
imp 36503 89
all 36504
imp 36505 89
imp 36506 89
all 36507
imp 36508 89
imp 36509 32020
imp 36510 89
imp 36511 89
imp 36485 36512
imp 36513 89
imp 36514 89
all 36515
imp 36516 89
imp 36517 89
all 36518
imp 36519 89
imp 36520 89
all 36521
imp 36522 89
imp 36523 89
all 36524
imp 36525 89
imp 36484 36526
imp 36527 89
imp 36480 36528
imp 36529 89
imp 36479 191
imp 36509 10499
imp 36532 89
imp 36533 89
imp 36485 36534
imp 36535 89
imp 36536 89
all 36537
imp 36538 89
imp 36539 89
all 36540
imp 36541 89
imp 36542 89
all 36543
imp 36544 89
imp 36545 89
all 36546
imp 36547 89
imp 36484 36548
imp 36549 89
imp 36531 36550
imp 36551 89
imp 36552 104
imp 36530 36553
all 36554
+ 3071 1
= 36556 112
imp 36557 89
all 36558
imp 36559 89
imp 36560 1306
= 113 1222
imp 36562 89
all 36563
imp 36564 89
= 1312 1721
imp 33157 1381
imp 36567 89
imp 36568 89
imp 36566 36569
imp 36570 89
imp 36571 89
all 36572
imp 36573 89
imp 36574 89
all 36575
imp 36576 89
imp 36577 89
all 36578
imp 36579 89
imp 36580 89
all 36581
imp 36582 89
imp 36565 36583
imp 36584 89
imp 36561 36585
imp 36586 89
imp 36560 191
imp 33157 1406
imp 36589 89
imp 36590 89
imp 36566 36591
imp 36592 89
imp 36593 89
all 36594
imp 36595 89
imp 36596 89
all 36597
imp 36598 89
imp 36599 89
all 36600
imp 36601 89
imp 36602 89
all 36603
imp 36604 89
imp 36565 36605
imp 36606 89
imp 36588 36607
imp 36608 89
imp 36609 104
imp 36587 36610
all 36611
all 36612
spec 1432 576 3582
spec 36613 298 36614
spec 36555 17 36615
spec 36474 8 36616
mp 2322 36617 3582
= 4610 379
imp 36619 89
all 36620
imp 36621 89
imp 36622 2291
= 2915 794
imp 34616 2978
imp 36625 89
imp 36626 89
imp 36624 36627
imp 36628 89
imp 36629 89
all 36630
imp 36631 89
imp 36632 89
all 36633
imp 36634 89
imp 36635 89
all 36636
imp 36637 89
imp 36638 89
all 36639
imp 36640 89
imp 5076 36641
imp 36642 89
imp 36623 36643
imp 36644 89
= 4610 578
imp 36646 89
all 36647
imp 36648 89
imp 36649 191
= 1046 527
imp 36651 89
all 36652
imp 36653 89
= 3136 794
imp 34616 31320
imp 36656 89
imp 36657 89
imp 36655 36658
imp 36659 89
imp 36660 89
all 36661
imp 36662 89
imp 36663 89
all 36664
imp 36665 89
imp 36666 89
all 36667
imp 36668 89
imp 36669 89
all 36670
imp 36671 89
imp 36654 36672
imp 36673 89
imp 36650 36674
imp 36675 89
= 25 0
imp 36420 36677
+ 527 127
* 59 36679
= 36680 17
imp 36681 89
imp 1146 36682
imp 36683 89
imp 36684 89
imp 3198 36685
imp 36686 89
imp 36687 89
imp 34707 36688
imp 36689 89
imp 36690 89
imp 36426 36691
imp 36692 89
imp 36693 89
all 36694
imp 36695 89
imp 36696 89
all 36697
imp 36698 89
imp 36699 89
all 36700
imp 36701 89
imp 36702 89
all 36703
imp 36704 89
imp 36425 36705
imp 36706 89
imp 36678 36707
imp 36708 89
imp 36676 36709
imp 36645 36710
imp 1027 1306
imp 1075 31349
imp 36713 89
imp 36714 89
imp 1037 36715
imp 36716 89
imp 36717 89
all 36718
imp 36719 89
imp 36720 89
all 36721
imp 36722 89
imp 36723 89
all 36724
imp 36725 89
imp 36726 89
all 36727
imp 36728 89
imp 1034 36729
imp 36730 89
imp 36712 36731
imp 36732 89
= 1023 844
imp 36734 89
all 36735
imp 36736 89
imp 36737 191
= 4610 534
imp 36739 89
all 36740
imp 36741 89
= 10426 1036
imp 1075 10499
imp 36744 89
imp 36745 89
imp 36743 36746
imp 36747 89
imp 36748 89
all 36749
imp 36750 89
imp 36751 89
all 36752
imp 36753 89
imp 36754 89
all 36755
imp 36756 89
imp 36757 89
all 36758
imp 36759 89
imp 36742 36760
imp 36761 89
imp 36738 36762
imp 36763 89
imp 36479 216
imp 10496 1916
imp 36766 89
imp 36767 89
imp 36509 36768
imp 36769 89
imp 36770 89
imp 36485 36771
imp 36772 89
imp 36773 89
all 36774
imp 36775 89
imp 36776 89
all 36777
imp 36778 89
imp 36779 89
all 36780
imp 36781 89
imp 36782 89
all 36783
imp 36784 89
imp 36484 36785
imp 36786 89
imp 36765 36787
imp 36788 89
imp 36764 36789
imp 36733 36790
all 36791
= 5449 112
imp 36793 89
all 36794
imp 36795 89
imp 36796 1306
= 1312 1179
imp 34008 1381
imp 36799 89
imp 36800 89
imp 36798 36801
imp 36802 89
imp 36803 89
all 36804
imp 36805 89
imp 36806 89
all 36807
imp 36808 89
imp 36809 89
all 36810
imp 36811 89
imp 36812 89
all 36813
imp 36814 89
imp 3103 36815
imp 36816 89
imp 36797 36817
imp 36818 89
= 5449 298
imp 36820 89
all 36821
imp 36822 89
imp 36823 191
= 1985 1179
imp 34008 2024
imp 36826 89
imp 36827 89
imp 36825 36828
imp 36829 89
imp 36830 89
all 36831
imp 36832 89
imp 36833 89
all 36834
imp 36835 89
imp 36836 89
all 36837
imp 36838 89
imp 36839 89
all 36840
imp 36841 89
imp 4321 36842
imp 36843 89
imp 36824 36844
imp 36845 89
= 36556 298
imp 36847 89
all 36848
imp 36849 89
imp 36850 216
= 680 1222
imp 36852 89
all 36853
imp 36854 89
= 1985 1721
imp 33157 2083
imp 36857 89
imp 36858 89
imp 36856 36859
imp 36860 89
imp 36861 89
all 36862
imp 36863 89
imp 36864 89
all 36865
imp 36866 89
imp 36867 89
all 36868
imp 36869 89
imp 36870 89
all 36871
imp 36872 89
imp 36855 36873
imp 36874 89
imp 36851 36875
imp 36876 89
imp 36846 36877
imp 36819 36878
all 36879
all 36880
spec 2109 127 3582
spec 36881 112 36882
spec 36792 5 36883
spec 36711 1 36884
mp 1796 36885 3582
mp 1866 36886 3582
mp 1940 36618 36887
intro 36888
intro 36889
intro 36890
gen 36891
gen 36892
gen 36893
gen 36894
gen 36895
mp 2331 36416 36896
intro 36897
imp 3005 2291
imp 3048 34988
imp 36900 89
imp 36901 89
imp 3012 36902
imp 36903 89
imp 36904 89
all 36905
imp 36906 89
imp 36907 89
all 36908
imp 36909 89
imp 36910 89
all 36911
imp 36912 89
imp 36913 89
all 36914
imp 36915 89
imp 3010 36916
imp 36917 89
imp 36899 36918
imp 36919 89
imp 5067 3471
imp 36920 36921
imp 2909 1306
imp 2951 35095
imp 36924 89
imp 36925 89
imp 2916 36926
imp 36927 89
imp 36928 89
all 36929
imp 36930 89
imp 36931 89
all 36932
imp 36933 89
imp 36934 89
all 36935
imp 36936 89
imp 36937 89
all 36938
imp 36939 89
imp 2914 36940
imp 36941 89
imp 36923 36942
imp 36943 89
imp 5117 104
imp 36944 36945
all 36946
= 10335 112
imp 36948 89
all 36949
imp 36950 89
imp 36951 1306
= 113 2204
imp 36953 89
all 36954
imp 36955 89
= 1312 2214
imp 10381 1381
imp 36958 89
imp 36959 89
imp 36957 36960
imp 36961 89
imp 36962 89
all 36963
imp 36964 89
imp 36965 89
all 36966
imp 36967 89
imp 36968 89
all 36969
imp 36970 89
imp 36971 89
all 36972
imp 36973 89
imp 36956 36974
imp 36975 89
imp 36952 36976
imp 36977 89
imp 36951 191
imp 10381 1406
imp 36980 89
imp 36981 89
imp 36957 36982
imp 36983 89
imp 36984 89
all 36985
imp 36986 89
imp 36987 89
all 36988
imp 36989 89
imp 36990 89
all 36991
imp 36992 89
imp 36993 89
all 36994
imp 36995 89
imp 36956 36996
imp 36997 89
imp 36979 36998
imp 36999 89
imp 37000 104
imp 36978 37001
all 37002
all 37003
spec 1432 2116 3582
spec 37004 17 37005
spec 36947 5 37006
spec 36922 1 37007
mp 2263 37008 3582
mp 2285 37009 3582
intro 37010
intro 37011
gen 37012
gen 37013
gen 37014
mp 2290 36898 37015
intro 37016
= 2194 17
imp 37018 89
all 37019
imp 37020 89
imp 37021 191
= 25 2192
imp 37023 89
all 37024
imp 37025 89
= 1177 2204
imp 2242 1275
imp 37028 89
imp 37029 89
imp 37027 37030
imp 37031 89
imp 37032 89
all 37033
imp 37034 89
imp 37035 89
all 37036
imp 37037 89
imp 37038 89
all 37039
imp 37040 89
imp 37041 89
all 37042
imp 37043 89
imp 37026 37044
imp 37045 89
imp 37022 37046
imp 37047 89
imp 37048 89
all 37049
imp 37050 89
spec 2114 2633 3582
spec 37051 1 37052
gen 37053
mp 2191 37017 37054
intro 37055
s 298
+ 37057 1
= 37058 17
imp 37059 89
all 37060
imp 37061 89
imp 37062 191
= 25 298
imp 37064 89
all 37065
imp 37066 89
= 1177 844
= 1046 1996
imp 37069 89
all 37070
imp 37071 89
+ 2001 379
= 17 37073
imp 37074 89
all 37075
imp 37076 89
imp 37077 89
imp 37072 37078
imp 37079 89
imp 37080 89
imp 1993 37081
imp 37082 89
imp 37083 89
imp 748 37084
imp 37085 89
imp 37086 89
all 37087
imp 37088 89
imp 37089 89
all 37090
imp 37091 89
imp 37092 1275
imp 37093 89
imp 37094 89
imp 37068 37095
imp 37096 89
imp 37097 89
all 37098
imp 37099 89
imp 37100 89
all 37101
imp 37102 89
imp 37103 89
all 37104
imp 37105 89
imp 37106 89
all 37107
imp 37108 89
imp 37067 37109
imp 37110 89
imp 37063 37111
imp 37112 89
imp 37113 89
all 37114
imp 37115 89
all 37116
imp 2114 37117
all 37118
imp 240 191
imp 36677 89
all 37121
imp 37122 89
= 1177 0
= 1046 735
imp 37125 89
all 37126
imp 37127 89
+ 740 379
= 17 37129
imp 37130 89
all 37131
imp 37132 89
imp 37133 89
imp 37128 37134
imp 37135 89
imp 37136 89
imp 775 37137
imp 37138 89
imp 37139 89
imp 748 37140
imp 37141 89
imp 37142 89
all 37143
imp 37144 89
imp 37145 89
all 37146
imp 37147 89
imp 37148 1275
imp 37149 89
imp 37150 89
imp 37124 37151
imp 37152 89
imp 37153 89
all 37154
imp 37155 89
imp 37156 89
all 37157
imp 37158 89
imp 37159 89
all 37160
imp 37161 89
imp 37162 89
all 37163
imp 37164 89
imp 37123 37165
imp 37166 89
imp 37120 37167
imp 37168 89
imp 37169 89
all 37170
imp 37171 89
all 37172
ind 2114
imp 244 1616
imp 216 89
all 37176
imp 37177 89
= 1618 0
imp 37148 1676
imp 37180 89
imp 37181 89
imp 37179 37182
imp 37183 89
imp 37184 89
all 37185
imp 37186 89
imp 37187 89
all 37188
imp 37189 89
imp 37190 89
all 37191
imp 37192 89
imp 37193 89
all 37194
imp 37195 89
imp 37178 37196
imp 37197 89
imp 37175 37198
imp 37199 89
spec 37170 0 3582
imp 244 37200
spec 1699 0 3582
spec 37202 1 37203
spec 4104 1 4105
mp 97 37205 4203
subst 191 0 1 3582 4110
mp 191 3582 37207
intro 37208
mp 3600 37206 37209
mp 244 37204 37210
mp 37200 37201 37211
intro 37212
mp 37172 3582 37213
intro 37214
imp 244 1450
imp 37148 1953
imp 37217 89
imp 37218 89
imp 37179 37219
imp 37220 89
imp 37221 89
all 37222
imp 37223 89
imp 37224 89
all 37225
imp 37226 89
imp 37227 89
all 37228
imp 37229 89
imp 37230 89
all 37231
imp 37232 89
imp 37178 37233
imp 37234 89
imp 37216 37235
imp 37236 89
spec 37170 51 3582
subst 4448 1 0 3582 4457
spec 1541 0 3582
subst 37237 0 1 37239 37240
mp 37237 37238 37241
intro 37242
mp 37172 3582 37243
intro 37244
mp 192 37215 37245
intro 37246
dne 37247
gen 37248
mp 37173 37174 37249
spec 198 1 3582
mp 192 37251 3582
= 2046 112
imp 37253 89
all 37254
imp 37255 89
imp 37256 191
= 1312 1022
imp 2080 1406
imp 37259 89
imp 37260 89
imp 37258 37261
imp 37262 89
imp 37263 89
all 37264
imp 37265 89
imp 37266 89
all 37267
imp 37268 89
imp 37269 89
all 37270
imp 37271 89
imp 37272 89
all 37273
imp 37274 89
imp 4745 37275
imp 37276 89
imp 37257 37277
imp 37278 89
imp 37279 89
all 37280
imp 37281 89
imp 2363 89
all 37283
= 1046 17
imp 37285 89
all 37286
imp 37287 89
imp 37288 191
= 25 379
imp 37290 89
all 37291
imp 37292 89
= 1177 705
imp 1748 1275
imp 37295 89
imp 37296 89
imp 37294 37297
imp 37298 89
imp 37299 89
all 37300
imp 37301 89
imp 37302 89
all 37303
imp 37304 89
imp 37305 89
all 37306
imp 37307 89
imp 37308 89
all 37309
imp 37310 89
imp 37293 37311
imp 37312 89
imp 37289 37313
imp 37314 89
imp 37315 89
all 37316
imp 37317 89
spec 37318 1 3582
= 1868 127
imp 37320 89
all 37321
imp 37322 89
imp 37323 191
= 128 578
imp 37325 89
all 37326
imp 37327 89
= 1712 1222
imp 1909 5046
imp 37330 89
imp 37331 89
imp 37329 37332
imp 37333 89
imp 37334 89
all 37335
imp 37336 89
imp 37337 89
all 37338
imp 37339 89
imp 37340 89
all 37341
imp 37342 89
imp 37343 89
all 37344
imp 37345 89
imp 37328 37346
imp 37347 89
imp 37324 37348
imp 37349 89
imp 37350 89
all 37351
imp 37352 89
= 1046 298
imp 37354 89
all 37355
imp 37356 89
imp 37357 191
= 1985 705
imp 1748 2024
imp 37360 89
imp 37361 89
imp 37359 37362
imp 37363 89
imp 37364 89
all 37365
imp 37366 89
imp 37367 89
all 37368
imp 37369 89
imp 37370 89
all 37371
imp 37372 89
imp 37373 89
all 37374
imp 37375 89
imp 3453 37376
imp 37377 89
imp 37358 37378
imp 37379 89
imp 37380 89
all 37381
imp 34637 89
all 37383
imp 37384 89
spec 37385 6 3582
= 34673 379
imp 37387 89
all 37388
imp 37389 89
imp 37390 191
= 2820 844
imp 37392 89
all 37393
imp 37394 89
= 2915 1187
imp 34707 5096
imp 37397 89
imp 37398 89
imp 37396 37399
imp 37400 89
imp 37401 89
all 37402
imp 37403 89
imp 37404 89
all 37405
imp 37406 89
imp 37407 89
all 37408
imp 37409 89
imp 37410 89
all 37411
imp 37412 89
imp 37395 37413
imp 37414 89
imp 37391 37415
imp 37416 89
imp 37417 89
all 37418
imp 37419 89
imp 37323 216
imp 1772 1916
imp 37422 89
imp 37423 89
imp 1909 37424
imp 37425 89
imp 37426 89
imp 37329 37427
imp 37428 89
imp 37429 89
all 37430
imp 37431 89
imp 37432 89
all 37433
imp 37434 89
imp 37435 89
all 37436
imp 37437 89
imp 37438 89
all 37439
imp 37440 89
imp 37328 37441
imp 37442 89
imp 37421 37443
imp 37444 89
spec 37418 8 3582
= 34673 5
imp 37447 89
all 37448
imp 37449 89
= 18 0
imp 37450 37451
= 8 844
imp 37453 89
all 37454
imp 37455 89
= 1618 1187
* 59 36141
= 37458 17
imp 37459 89
imp 1146 37460
imp 37461 89
imp 37462 89
imp 1667 37463
imp 37464 89
imp 37465 89
imp 34707 37466
imp 37467 89
imp 37468 89
imp 37457 37469
imp 37470 89
imp 37471 89
all 37472
imp 37473 89
imp 37474 89
all 37475
imp 37476 89
imp 37477 89
all 37478
imp 37479 89
imp 37480 89
all 37481
imp 37482 89
imp 37456 37483
imp 37484 89
imp 37452 37485
imp 37486 89
subst 4151 112 168 3582 4153
= 4610 576
imp 37489 89
all 37490
imp 37491 89
imp 37492 191
= 577 527
imp 37494 89
all 37495
imp 37496 89
= 1806 794
imp 34616 1845
imp 37499 89
imp 37500 89
imp 37498 37501
imp 37502 89
imp 37503 89
all 37504
imp 37505 89
imp 37506 89
all 37507
imp 37508 89
imp 37509 89
all 37510
imp 37511 89
imp 37512 89
all 37513
imp 37514 89
imp 37497 37515
imp 37516 89
imp 37493 37517
imp 37518 89
= 34673 576
imp 37520 89
all 37521
imp 37522 89
imp 37523 36677
= 577 844
imp 37525 89
all 37526
imp 37527 89
= 1806 1187
imp 1842 36685
imp 37530 89
imp 37531 89
imp 34707 37532
imp 37533 89
imp 37534 89
imp 37529 37535
imp 37536 89
imp 37537 89
all 37538
imp 37539 89
imp 37540 89
all 37541
imp 37542 89
imp 37543 89
all 37544
imp 37545 89
imp 37546 89
all 37547
imp 37548 89
imp 37528 37549
imp 37550 89
imp 37524 37551
imp 37552 89
imp 37519 37553
imp 35806 37554
imp 35810 1306
imp 1075 35095
imp 37557 89
imp 37558 89
imp 35812 37559
imp 37560 89
imp 37561 89
all 37562
imp 37563 89
imp 37564 89
all 37565
imp 37566 89
imp 37567 89
all 37568
imp 37569 89
imp 37570 89
all 37571
imp 37572 89
imp 5080 37573
imp 37574 89
imp 37556 37575
imp 37576 89
= 1023 578
imp 37578 89
all 37579
imp 37580 89
imp 37581 191
= 1046 534
imp 37583 89
all 37584
imp 37585 89
= 3136 1036
imp 1075 31320
imp 37588 89
imp 37589 89
imp 37587 37590
imp 37591 89
imp 37592 89
all 37593
imp 37594 89
imp 37595 89
all 37596
imp 37597 89
imp 37598 89
all 37599
imp 37600 89
imp 37601 89
all 37602
imp 37603 89
imp 37586 37604
imp 37605 89
imp 37582 37606
imp 37607 89
= 36475 578
imp 37609 89
all 37610
imp 37611 89
imp 37612 216
= 1046 1022
imp 37614 89
all 37615
imp 37616 89
= 3136 1321
imp 3198 1916
imp 37619 89
imp 37620 89
imp 36509 37621
imp 37622 89
imp 37623 89
imp 37618 37624
imp 37625 89
imp 37626 89
all 37627
imp 37628 89
imp 37629 89
all 37630
imp 37631 89
imp 37632 89
all 37633
imp 37634 89
imp 37635 89
all 37636
imp 37637 89
imp 37617 37638
imp 37639 89
imp 37613 37640
imp 37641 89
imp 37608 37642
imp 37577 37643
all 37644
spec 36881 17 36882
spec 37645 5 37646
spec 37555 1 37647
mp 35779 37648 3582
mp 37380 37649 3582
subst 37487 168 112 37488 37650
mp 37445 37446 37651
intro 37652
mp 37420 3582 37653
intro 37654
gen 37655
mp 37382 37386 37656
intro 37657
dne 37658
mp 37353 3582 37659
intro 37660
gen 37661
mp 37284 37319 37662
intro 37663
dne 37664
mp 37282 3582 37665
intro 37666
gen 37667
mp 196 37252 37668
intro 37669
dne 37670
mp 37116 3582 37671
intro 37672
+ 756 1
= 37674 5
imp 37675 89
all 37676
imp 37677 89
imp 37678 1450
= 8 168
imp 37680 89
all 37681
imp 37682 89
= 1618 578
= 169 1321
imp 37685 89
all 37686
imp 37687 89
imp 37688 772
all 37689
all 37690
* 3071 5
s 37692
= 1046 37693
imp 37694 89
all 37695
imp 37696 89
* 1 37693
+ 37698 379
= 17 37699
imp 37700 89
all 37701
imp 37702 89
imp 37703 89
imp 37697 37704
imp 37705 89
imp 37706 89
imp 37691 37707
imp 37708 89
imp 37709 89
imp 748 37710
imp 37711 89
imp 37712 89
all 37713
imp 37714 89
imp 37715 89
all 37716
imp 37717 89
imp 37718 1953
imp 37719 89
imp 37720 89
imp 37684 37721
imp 37722 89
imp 37723 89
all 37724
imp 37725 89
imp 37726 89
all 37727
imp 37728 89
imp 37729 89
all 37730
imp 37731 89
imp 37732 89
all 37733
imp 37734 89
imp 37683 37735
imp 37736 89
imp 37679 37737
imp 37738 89
spec 37114 51 3582
= 37058 5
imp 37741 89
all 37742
imp 37743 89
imp 37744 1450
= 8 298
imp 37746 89
all 37747
imp 37748 89
= 1618 844
imp 37092 1953
imp 37751 89
imp 37752 89
imp 37750 37753
imp 37754 89
imp 37755 89
all 37756
imp 37757 89
imp 37758 89
all 37759
imp 37760 89
imp 37761 89
all 37762
imp 37763 89
imp 37764 89
all 37765
imp 37766 89
imp 37749 37767
imp 37768 89
imp 37745 37769
imp 37770 89
spec 1541 6 3582
subst 37771 0 1 37239 37772
mp 37739 37740 37773
intro 37774
mp 37116 3582 37775
intro 37776
mp 192 37673 37777
intro 37778
dne 37779
gen 37780
intro 37781
gen 37782
mp 37119 37250 37783
mp 2115 37056 37784
intro 37785
imp 4273 89
= 17 112
imp 37788 89
spec 5134 112 5135
mp 1311 37790 32182
subst 4214 17 112 3582 4216
mp 4273 3582 37792
intro 37793
mp 37789 37791 37794
imp 1872 37451
imp 1842 37463
imp 37797 89
imp 37798 89
imp 1909 37799
imp 37800 89
imp 37801 89
imp 1874 37802
imp 37803 89
imp 37804 89
all 37805
imp 37806 89
imp 37807 89
all 37808
imp 37809 89
imp 37810 89
all 37811
imp 37812 89
imp 37813 89
all 37814
imp 37815 89
imp 582 37816
imp 37817 89
imp 37796 37818
imp 37819 89
imp 1800 1306
imp 1748 34954
imp 37822 89
imp 37823 89
imp 1807 37824
imp 37825 89
imp 37826 89
all 37827
imp 37828 89
imp 37829 89
all 37830
imp 37831 89
imp 37832 89
all 37833
imp 37834 89
imp 37835 89
all 37836
imp 37837 89
imp 1805 37838
imp 37839 89
imp 37821 37840
imp 37841 89
imp 1706 2291
imp 1748 34988
imp 37844 89
imp 37845 89
imp 1713 37846
imp 37847 89
imp 37848 89
all 37849
imp 37850 89
imp 37851 89
all 37852
imp 37853 89
imp 37854 89
all 37855
imp 37856 89
imp 37857 89
all 37858
imp 37859 89
imp 1711 37860
imp 37861 89
imp 37843 37862
imp 37863 89
= 35651 379
imp 36622 3929
imp 34616 35815
imp 37867 89
imp 37868 89
imp 36624 37869
imp 37870 89
imp 37871 89
all 37872
imp 37873 89
imp 37874 89
all 37875
imp 37876 89
imp 37877 89
all 37878
imp 37879 89
imp 37880 89
all 37881
imp 37882 89
imp 5076 37883
imp 37884 89
imp 37866 37885
imp 37886 89
imp 36420 4752
* 59 33436
= 37889 17
imp 37890 89
imp 1146 37891
imp 37892 89
imp 37893 89
imp 3198 37894
imp 37895 89
imp 37896 89
imp 34707 37897
imp 37898 89
imp 37899 89
imp 36426 37900
imp 37901 89
imp 37902 89
all 37903
imp 37904 89
imp 37905 89
all 37906
imp 37907 89
imp 37908 89
all 37909
imp 37910 89
imp 37911 89
all 37912
imp 37913 89
imp 36425 37914
imp 37915 89
imp 37888 37916
imp 37917 89
imp 36676 37918
imp 37887 37919
imp 37865 37920
+ 578 17
= 37922 527
imp 37923 36791
all 37924
+ 844 17
= 37926 534
imp 36187 1306
imp 34032 1378
imp 37929 89
imp 37930 89
imp 34008 37931
imp 37932 89
imp 37933 89
imp 36193 37934
imp 37935 89
imp 37936 89
all 37937
imp 37938 89
imp 37939 89
all 37940
imp 37941 89
imp 37942 89
all 37943
imp 37944 89
imp 37945 89
all 37946
imp 37947 89
imp 36192 37948
imp 37949 89
imp 37928 37950
imp 37951 89
= 5449 1022
imp 37953 89
all 37954
imp 37955 89
imp 37956 191
= 5757 1179
imp 5830 1272
imp 37959 89
imp 37960 89
imp 34008 37961
imp 37962 89
imp 37963 89
imp 37958 37964
imp 37965 89
imp 37966 89
all 37967
imp 37968 89
imp 37969 89
all 37970
imp 37971 89
imp 37972 89
all 37973
imp 37974 89
imp 37975 89
all 37976
imp 37977 89
imp 5448 37978
imp 37979 89
imp 37957 37980
imp 37981 89
= 36556 1022
imp 37983 89
all 37984
imp 37985 89
imp 37986 216
= 1023 1222
imp 37988 89
all 37989
imp 37990 89
= 5757 1721
imp 5830 1916
imp 37993 89
imp 37994 89
imp 33157 37995
imp 37996 89
imp 37997 89
imp 37992 37998
imp 37999 89
imp 38000 89
all 38001
imp 38002 89
imp 38003 89
all 38004
imp 38005 89
imp 38006 89
all 38007
imp 38008 89
imp 38009 89
all 38010
imp 38011 89
imp 37991 38012
imp 38013 89
imp 37987 38014
imp 38015 89
imp 37982 38016
imp 37952 38017
imp 37927 38018
all 38019
all 38020
= 1701 705
= 5487 127
imp 38023 89
all 38024
imp 38025 89
imp 38026 1306
= 128 794
imp 38028 89
all 38029
imp 38030 89
= 1712 1084
imp 33689 1775
imp 38033 89
imp 38034 89
imp 38032 38035
imp 38036 89
imp 38037 89
all 38038
imp 38039 89
imp 38040 89
all 38041
imp 38042 89
imp 38043 89
all 38044
imp 38045 89
imp 38046 89
all 38047
imp 38048 89
imp 38031 38049
imp 38050 89
imp 38027 38051
imp 38052 89
= 5487 576
imp 38054 89
all 38055
imp 38056 89
imp 38057 191
= 577 794
imp 38059 89
all 38060
imp 38061 89
= 1806 1084
imp 33689 1845
imp 38064 89
imp 38065 89
imp 38063 38066
imp 38067 89
imp 38068 89
all 38069
imp 38070 89
imp 38071 89
all 38072
imp 38073 89
imp 38074 89
all 38075
imp 38076 89
imp 38077 89
all 38078
imp 38079 89
imp 38062 38080
imp 38081 89
imp 38058 38082
imp 38083 89
= 32799 576
imp 38085 89
all 38086
imp 38087 89
imp 38088 216
= 577 1187
imp 38090 89
all 38091
imp 38092 89
= 1806 1085
imp 32833 1919
imp 38095 89
imp 38096 89
imp 38094 38097
imp 38098 89
imp 38099 89
all 38100
imp 38101 89
imp 38102 89
all 38103
imp 38104 89
imp 38105 89
all 38106
imp 38107 89
imp 38108 89
all 38109
imp 38110 89
imp 38093 38111
imp 38112 89
imp 38089 38113
imp 38114 89
imp 38084 38115
imp 38053 38116
imp 38022 38117
all 38118
all 38119
all 38120
spec 1947 127 3582
spec 38121 112 38122
spec 38021 1 38123
spec 37925 17 38124
spec 37921 5 38125
mp 1981 38126 3582
mp 37864 38127 3582
mp 37842 38128 3582
mp 37820 3582 38129
intro 38130
gen 38131
mp 1983 37795 38132
intro 38133
dne 38134
mp 2104 3582 38135
intro 38136
= 1 18
= 13 51
= 680 112
imp 38140 89
all 38141
imp 38142 89
imp 38143 1450
= 113 112
imp 38145 89
all 38146
imp 38147 89
= 1312 527
imp 1372 1517
imp 38150 89
imp 38151 89
imp 1214 38152
imp 38153 89
imp 38154 89
imp 38149 38155
imp 38156 89
imp 38157 89
all 38158
imp 38159 89
imp 38160 89
all 38161
imp 38162 89
imp 38163 89
all 38164
imp 38165 89
imp 38166 89
all 38167
imp 38168 89
imp 38148 38169
imp 38170 89
imp 38144 38171
imp 38172 89
imp 38143 1306
imp 1214 1381
imp 38175 89
imp 38176 89
imp 38149 38177
imp 38178 89
imp 38179 89
all 38180
imp 38181 89
imp 38182 89
all 38183
imp 38184 89
imp 38185 89
all 38186
imp 38187 89
imp 38188 89
all 38189
imp 38190 89
imp 38148 38191
imp 38192 89
imp 38174 38193
imp 38194 89
= 577 127
imp 38196 89
all 38197
imp 38198 89
imp 38199 2291
= 128 127
imp 38201 89
all 38202
imp 38203 89
= 1712 534
imp 1348 34988
imp 38206 89
imp 38207 89
imp 38205 38208
imp 38209 89
imp 38210 89
all 38211
imp 38212 89
imp 38213 89
all 38214
imp 38215 89
imp 38216 89
all 38217
imp 38218 89
imp 38219 89
all 38220
imp 38221 89
imp 38204 38222
imp 38223 89
imp 38200 38224
imp 38225 89
imp 38199 191
imp 1348 5046
imp 38228 89
imp 38229 89
imp 38205 38230
imp 38231 89
imp 38232 89
all 38233
imp 38234 89
imp 38235 89
all 38236
imp 38237 89
imp 38238 89
all 38239
imp 38240 89
imp 38241 89
all 38242
imp 38243 89
imp 38204 38244
imp 38245 89
imp 38227 38246
imp 38247 89
imp 38248 3471
imp 38226 38249
= 1046 379
imp 38251 89
all 38252
imp 38253 89
imp 38254 1306
= 2820 379
imp 38256 89
all 38257
imp 38258 89
= 2915 705
imp 1748 35095
imp 38261 89
imp 38262 89
imp 38260 38263
imp 38264 89
imp 38265 89
all 38266
imp 38267 89
imp 38268 89
all 38269
imp 38270 89
imp 38271 89
all 38272
imp 38273 89
imp 38274 89
all 38275
imp 38276 89
imp 38259 38277
imp 38278 89
imp 38255 38279
imp 38280 89
imp 38254 191
imp 1748 5096
imp 38283 89
imp 38284 89
imp 38260 38285
imp 38286 89
imp 38287 89
all 38288
imp 38289 89
imp 38290 89
all 38291
imp 38292 89
imp 38293 89
all 38294
imp 38295 89
imp 38296 89
all 38297
imp 38298 89
imp 38259 38299
imp 38300 89
imp 38282 38301
imp 38302 89
imp 38303 104
imp 38281 38304
all 38305
= 4610 112
imp 38307 89
all 38308
imp 38309 89
imp 38310 1306
= 113 527
imp 38312 89
all 38313
imp 38314 89
= 1312 794
imp 34616 1381
imp 38317 89
imp 38318 89
imp 38316 38319
imp 38320 89
imp 38321 89
all 38322
imp 38323 89
imp 38324 89
all 38325
imp 38326 89
imp 38327 89
all 38328
imp 38329 89
imp 38330 89
all 38331
imp 38332 89
imp 38315 38333
imp 38334 89
imp 38311 38335
imp 38336 89
imp 38310 191
imp 34616 1406
imp 38339 89
imp 38340 89
imp 38316 38341
imp 38342 89
imp 38343 89
all 38344
imp 38345 89
imp 38346 89
all 38347
imp 38348 89
imp 38349 89
all 38350
imp 38351 89
imp 38352 89
all 38353
imp 38354 89
imp 38315 38355
imp 38356 89
imp 38338 38357
imp 38358 89
imp 38359 104
imp 38337 38360
all 38361
all 38362
spec 1432 17 3582
spec 38363 17 38364
spec 38306 5 38365
spec 38250 51 38366
imp 3487 2291
= 1712 127
imp 1487 34988
imp 38370 89
imp 38371 89
imp 38369 38372
imp 38373 89
imp 38374 89
all 38375
imp 38376 89
imp 38377 89
all 38378
imp 38379 89
imp 38380 89
all 38381
imp 38382 89
imp 38383 89
all 38384
imp 38385 89
imp 650 38386
imp 38387 89
imp 38368 38388
imp 38389 89
subst 38390 112 17 3582 3582
mp 38195 38367 38391
spec 1974 17 3582
mp 38173 38392 38393
subst 4785 5 51 38394 4931
= 231 51
imp 1866 191
imp 1800 38397
spec 34640 168 34641
spec 38398 1 38399
= 7 576
imp 38401 89
all 38402
imp 38403 89
subst 4151 112 17 3582 4153
spec 92 168 3582
subst 38404 17 112 38405 38406
mp 1979 38400 38407
mp 2045 38408 3582
subst 4448 1 0 38409 4457
subst 38396 0 1 38410 7199
subst 38139 51 5 38395 38411
refl 8
law 38413
subst 38138 8 51 38412 38414
imp 38404 1450
= 1806 127
imp 1842 1517
imp 38418 89
imp 38419 89
imp 1487 38420
imp 38421 89
imp 38422 89
imp 38417 38423
imp 38424 89
imp 38425 89
all 38426
imp 38427 89
imp 38428 89
all 38429
imp 38430 89
imp 38431 89
all 38432
imp 38433 89
imp 38434 89
all 38435
imp 38436 89
imp 4491 38437
imp 38438 89
imp 38416 38439
imp 38440 89
= 298 193
subst 38442 17 112 38405 35404
spec 1974 168 3582
subst 38441 168 298 38443 38444
subst 34670 51 8 38415 38445
mp 2104 3582 38446
intro 38447
mp 37787 38137 38448
intro 38449
dne 38450
mp 2104 3582 38451
intro 38452
= 13 0
= 2 0
= 113 298
imp 38456 89
all 38457
imp 38458 89
imp 650 4718
imp 1706 38460
= 4610 5
imp 38462 89
all 38463
imp 38464 89
imp 108 38465
imp 34586 38466
all 38467
spec 125 298 3582
spec 38468 17 38469
spec 38461 168 38470
mp 1305 38471 3582
spec 102 17 3582
mp 38459 38472 38473
mp 1979 38400 38474
mp 2045 38475 3582
subst 4448 1 0 38476 4457
add0 0
law 38478
subst 38455 0 1 38477 38479
subst 38454 0 5 34646 38480
subst 38138 8 0 38481 38414
= 1868 5
imp 38483 89
all 38484
imp 38485 89
imp 38486 1616
imp 1909 1676
imp 38488 89
imp 38489 89
imp 2903 38490
imp 38491 89
imp 38492 89
all 38493
imp 38494 89
imp 38495 89
all 38496
imp 38497 89
imp 38498 89
all 38499
imp 38500 89
imp 38501 89
all 38502
imp 38503 89
imp 2902 38504
imp 38505 89
imp 38487 38506
imp 38507 89
imp 38486 38508
spec 1699 298 3582
spec 38509 168 38510
mp 2050 38511 34742
subst 34670 0 8 38482 38512
mp 2104 3582 38513
intro 38514
mp 32173 38453 38515
intro 38516
dne 38517
intro 38518
intro 38519
gen 38520
gen 38521
gen 38522
gen 38523
mp 2110 37786 38524
intro 38525
spec 888 1 3582
= 169 17
imp 38528 89
all 38529
imp 38530 89
imp 38531 1450
= 25 17
imp 38533 89
all 38534
imp 38535 89
= 1177 379
imp 1249 1517
imp 38538 89
imp 38539 89
imp 1643 38540
imp 38541 89
imp 38542 89
imp 38537 38543
imp 38544 89
imp 38545 89
all 38546
imp 38547 89
imp 38548 89
all 38549
imp 38550 89
imp 38551 89
all 38552
imp 38553 89
imp 38554 89
all 38555
imp 38556 89
imp 38536 38557
imp 38558 89
imp 38532 38559
imp 38560 89
* 52 51
= 38562 1
= 25439 5
= 26281 17
= 1512 5
imp 38566 38173
imp 917 38567
imp 1016 38568
imp 1016 38569
imp 38565 38570
= 31684 112
= 1046 1121
imp 38573 89
all 38574
imp 38575 89
+ 1126 379
= 17 38577
imp 38578 89
all 38579
imp 38580 89
imp 38581 89
imp 38576 38582
imp 38583 89
imp 38584 89
imp 1119 38585
imp 38586 89
imp 38587 89
imp 748 38588
imp 38589 89
imp 38590 89
all 38591
imp 38592 89
imp 38593 89
all 38594
imp 38595 89
= 577 1121
imp 38597 89
all 38598
imp 38599 89
+ 1126 127
= 17 38601
imp 38602 89
all 38603
imp 38604 89
imp 38605 89
imp 38600 38606
imp 38607 89
imp 38608 89
imp 1119 38609
imp 38610 89
imp 38611 89
imp 748 38612
imp 38613 89
imp 38614 89
all 38615
imp 38616 89
imp 38617 89
all 38618
imp 38619 89
imp 38199 1450
imp 1772 1517
imp 38622 89
imp 38623 89
imp 1348 38624
imp 38625 89
imp 38626 89
imp 38205 38627
imp 38628 89
imp 38629 89
all 38630
imp 38631 89
imp 38632 89
all 38633
imp 38634 89
imp 38635 89
all 38636
imp 38637 89
imp 38638 89
all 38639
imp 38640 89
imp 38204 38641
imp 38642 89
imp 38621 38643
imp 38644 89
imp 1513 38645
imp 917 38646
imp 38620 38647
imp 38596 38648
imp 38572 38649
all 38650
= 3677 127
imp 38254 1450
imp 2975 1517
imp 38654 89
imp 38655 89
imp 1748 38656
imp 38657 89
imp 38658 89
imp 38260 38659
imp 38660 89
imp 38661 89
all 38662
imp 38663 89
imp 38664 89
all 38665
imp 38666 89
imp 38667 89
all 38668
imp 38669 89
imp 38670 89
all 38671
imp 38672 89
imp 38259 38673
imp 38674 89
imp 38653 38675
imp 38676 89
imp 1513 38677
imp 917 38678
imp 1667 38679
imp 1487 38680
imp 38652 38681
all 38682
all 38683
= 4610 527
imp 38685 89
all 38686
imp 38687 89
imp 38688 1450
= 1030 527
imp 38690 89
all 38691
imp 38692 89
= 1035 794
imp 1112 1517
imp 38695 89
imp 38696 89
imp 34616 38697
imp 38698 89
imp 38699 89
imp 38694 38700
imp 38701 89
imp 38702 89
all 38703
imp 38704 89
imp 38705 89
all 38706
imp 38707 89
imp 38708 89
all 38709
imp 38710 89
imp 38711 89
all 38712
imp 38713 89
imp 38693 38714
imp 38715 89
imp 38689 38716
imp 38717 89
imp 1513 38718
imp 1146 38719
imp 1249 38720
imp 1643 38721
imp 38537 38722
all 38723
all 38724
all 38725
= 1023 534
imp 38727 89
all 38728
imp 38729 89
imp 38730 1028
= 7039 534
imp 38732 89
all 38733
imp 38734 89
= 35940 1036
imp 1075 36196
imp 38737 89
imp 38738 89
imp 38736 38739
imp 38740 89
imp 38741 89
all 38742
imp 38743 89
imp 38744 89
all 38745
imp 38746 89
imp 38747 89
all 38748
imp 38749 89
imp 38750 89
all 38751
imp 38752 89
imp 38735 38753
imp 38754 89
imp 38731 38755
imp 38756 89
imp 1251 38757
imp 1146 38758
imp 1372 38759
imp 1214 38760
imp 38149 38761
all 38762
all 38763
all 38764
all 38765
imp 1251 35898
imp 1146 38767
imp 1249 38768
imp 1348 38769
imp 2342 38770
all 38771
all 38772
all 38773
all 38774
all 38775
spec 1444 5 3582
spec 38776 5 38777
spec 38766 51 38778
spec 38726 0 38779
spec 38684 1 38780
spec 38651 1 38781
spec 38571 51 38782
mp 38564 38783 26285
mp 843 38784 3582
mp 843 38785 3582
mp 787 38786 3582
* 3645 51
= 38788 1
= 38788 52
refl 38562
law 38791
subst 38790 52 1 28303 38792
subst 38789 52 1 28303 38793
mp 38563 38787 38794
mp 38561 3582 38795
intro 38796
gen 38797
mp 887 38527 38798
intro 38799
dne 38800
gen 38801
mp 1975 38526 38802
intro 38803
imp 36420 37451
imp 3198 37463
imp 38806 89
imp 38807 89
imp 34707 38808
imp 38809 89
imp 38810 89
imp 36426 38811
imp 38812 89
imp 38813 89
all 38814
imp 38815 89
imp 38816 89
all 38817
imp 38818 89
imp 38819 89
all 38820
imp 38821 89
imp 38822 89
all 38823
imp 38824 89
imp 36425 38825
imp 38826 89
imp 38805 38827
imp 38828 89
+ 112 17
= 38830 0
imp 36479 38831
* 59 36251
= 38833 17
imp 38834 89
imp 1146 38835
imp 38836 89
imp 38837 89
imp 10496 38838
imp 38839 89
imp 38840 89
imp 36509 38841
imp 38842 89
imp 38843 89
imp 36485 38844
imp 38845 89
imp 38846 89
all 38847
imp 38848 89
imp 38849 89
all 38850
imp 38851 89
imp 38852 89
all 38853
imp 38854 89
imp 38855 89
all 38856
imp 38857 89
imp 36484 38858
imp 38859 89
imp 38832 38860
imp 38861 89
imp 37986 37179
* 59 36281
= 38864 17
imp 38865 89
imp 1146 38866
imp 38867 89
imp 38868 89
imp 5830 38869
imp 38870 89
imp 38871 89
imp 33157 38872
imp 38873 89
imp 38874 89
imp 37992 38875
imp 38876 89
imp 38877 89
all 38878
imp 38879 89
imp 38880 89
all 38881
imp 38882 89
imp 38883 89
all 38884
imp 38885 89
imp 38886 89
all 38887
imp 38888 89
imp 37991 38889
imp 38890 89
imp 38863 38891
imp 38892 89
* 1120 3765
* 38894 1618
= 38895 32343
s 32340
+ 38897 1
= 38898 37693
imp 38899 89
all 38900
imp 38901 89
+ 37698 32340
= 17 38903
imp 38904 89
all 38905
imp 38906 89
imp 38907 89
imp 38902 38908
imp 38909 89
imp 38910 89
imp 37691 38911
imp 38912 89
imp 38913 89
imp 748 38914
imp 38915 89
imp 38916 89
all 38917
imp 38918 89
imp 38919 89
all 38920
imp 38921 89
s 32341
+ 38923 1
= 38924 1996
imp 38925 89
all 38926
imp 38927 89
+ 2001 32341
= 17 38929
imp 38930 89
all 38931
imp 38932 89
imp 38933 89
imp 38928 38934
imp 38935 89
imp 38936 89
imp 1993 38937
imp 38938 89
imp 38939 89
imp 748 38940
imp 38941 89
imp 38942 89
all 38943
imp 38944 89
imp 38945 89
all 38946
imp 38947 89
+ 844 578
= 38949 1022
+ 1022 844
= 38951 1222
= 680 1996
imp 38953 89
all 38954
imp 38955 89
+ 2001 112
= 17 38957
imp 38958 89
all 38959
imp 38960 89
imp 38961 89
imp 38956 38962
imp 38963 89
imp 38964 89
imp 1993 38965
imp 38966 89
imp 38967 89
imp 748 38968
imp 38969 89
imp 38970 89
all 38971
imp 38972 89
imp 38973 89
all 38974
imp 38975 89
* 32343 1
* 38977 1910
= 38978 32340
= 1910 0
imp 32803 38980
* 59 12202
= 38982 17
imp 38983 89
imp 1146 38984
imp 38985 89
imp 38986 89
imp 5980 38987
imp 38988 89
imp 38989 89
imp 32833 38990
imp 38991 89
imp 38992 89
imp 32809 38993
imp 38994 89
imp 38995 89
all 38996
imp 38997 89
imp 38998 89
all 38999
imp 39000 89
imp 39001 89
all 39002
imp 39003 89
imp 39004 89
all 39005
imp 39006 89
imp 32808 39007
imp 39008 89
imp 38981 39009
imp 39010 89
imp 38979 39011
imp 38976 39012
imp 32769 39013
imp 32796 39014
imp 38952 39015
+ 1222 1022
= 39017 1187
= 680 1817
imp 39019 89
all 39020
imp 39021 89
+ 1822 112
= 17 39023
imp 39024 89
all 39025
imp 39026 89
imp 39027 89
imp 39022 39028
imp 39029 89
imp 39030 89
imp 1814 39031
imp 39032 89
imp 39033 89
imp 748 39034
imp 39035 89
imp 39036 89
all 39037
imp 39038 89
imp 39039 89
all 39040
imp 39041 89
= 37458 32341
= 36141 0
imp 32862 39044
* 59 12205
= 39046 17
imp 39047 89
imp 1146 39048
imp 39049 89
imp 39050 89
imp 6119 39051
imp 39052 89
imp 39053 89
imp 32892 39054
imp 39055 89
imp 39056 89
imp 32868 39057
imp 39058 89
imp 39059 89
all 39060
imp 39061 89
imp 39062 89
all 39063
imp 39064 89
imp 39065 89
all 39066
imp 39067 89
imp 39068 89
all 39069
imp 39070 89
imp 32867 39071
imp 39072 89
imp 39045 39073
imp 39074 89
imp 39043 39075
imp 39042 39076
imp 3198 39077
imp 32945 39078
imp 39018 39079
all 39080
+ 1187 1222
= 39082 1321
= 680 1884
imp 39084 89
all 39085
imp 39086 89
+ 1889 112
= 17 39088
imp 39089 89
all 39090
imp 39091 89
imp 39092 89
imp 39087 39093
imp 39094 89
imp 39095 89
imp 1881 39096
imp 39097 89
imp 39098 89
imp 748 39099
imp 39100 89
imp 39101 89
all 39102
imp 39103 89
imp 39104 89
all 39105
imp 39106 89
= 36251 0
imp 32958 39108
* 59 12210
= 39110 17
imp 39111 89
imp 1146 39112
imp 39113 89
imp 39114 89
imp 6328 39115
imp 39116 89
imp 39117 89
imp 32988 39118
imp 39119 89
imp 39120 89
imp 32964 39121
imp 39122 89
imp 39123 89
all 39124
imp 39125 89
imp 39126 89
all 39127
imp 39128 89
imp 39129 89
all 39130
imp 39131 89
imp 39132 89
all 39133
imp 39134 89
imp 32963 39135
imp 39136 89
imp 39109 39137
imp 39138 89
imp 38834 39139
imp 39107 39140
imp 10496 39141
imp 36509 39142
imp 39083 39143
all 39144
all 39145
= 36281 0
imp 33077 39147
* 59 12485
= 39149 17
imp 39150 89
imp 1146 39151
imp 39152 89
imp 39153 89
imp 6516 39154
imp 39155 89
imp 39156 89
imp 33107 39157
imp 39158 89
imp 39159 89
imp 33083 39160
imp 39161 89
imp 39162 89
all 39163
imp 39164 89
imp 39165 89
all 39166
imp 39167 89
imp 39168 89
all 39169
imp 39170 89
imp 39171 89
all 39172
imp 39173 89
imp 33082 39174
imp 39175 89
imp 39148 39176
imp 39177 89
imp 38865 39178
imp 1146 39179
imp 5830 39180
imp 33157 39181
imp 37992 39182
all 39183
all 39184
all 39185
imp 33169 1028
imp 21254 1152
imp 39188 89
imp 39189 89
imp 33211 39190
imp 39191 89
imp 39192 89
imp 33175 39193
imp 39194 89
imp 39195 89
all 39196
imp 39197 89
imp 39198 89
all 39199
imp 39200 89
imp 39201 89
all 39202
imp 39203 89
imp 39204 89
all 39205
imp 39206 89
imp 33174 39207
imp 39208 89
imp 39187 39209
imp 39210 89
imp 1251 39211
imp 1146 39212
imp 5980 39213
imp 32833 39214
imp 32809 39215
all 39216
all 39217
all 39218
all 39219
= 1177 1048
= 33244 527
imp 39222 89
all 39223
imp 39224 89
imp 39225 1028
= 1030 5916
imp 39227 89
all 39228
imp 39229 89
= 1035 6048
imp 33292 1155
imp 39232 89
imp 39233 89
imp 39231 39234
imp 39235 89
imp 39236 89
all 39237
imp 39238 89
imp 39239 89
all 39240
imp 39241 89
imp 39242 89
all 39243
imp 39244 89
imp 39245 89
all 39246
imp 39247 89
imp 39230 39248
imp 39249 89
imp 39226 39250
imp 39251 89
imp 1251 39252
imp 1146 39253
imp 1249 39254
imp 32892 39255
imp 39221 39256
all 39257
all 39258
all 39259
all 39260
all 39261
spec 1444 1022 3582
spec 39262 844 39263
spec 39220 1618 39264
spec 39186 578 39265
spec 39146 32343 39266
spec 39081 1120 39267
spec 39016 3765 39268
= 38951 1
+ 844 379
s 39271
+ 1022 527
s 39273
= 39274 193
refl 39272
law 39276
subst 39275 39271 534 3582 39277
+ 51 35841
+ 51 39279
= 1 39274
= 39274 1
+ 39279 51
+ 51 35904
+ 39284 51
= 39285 1
+ 35841 51
+ 51 39287
+ 35904 51
+ 51 39289
= 39290 231
= 39289 1
+ 379 7071
+ 527 231
+ 51 1030
= 39294 39295
+ 534 8
+ 5 7039
= 39297 39298
all 39299
spec 34 379 3582
spec 39300 51 39301
spec 39296 527 39302
+ 379 2457
+ 527 7168
= 39305 1030
refl 39304
law 39307
subst 39306 2457 7071 7167 39308
+ 35904 1
+ 527 7039
= 39310 39311
+ 32532 1
= 39313 39297
all 39314
spec 23 379 3582
spec 39315 527 39316
spec 39312 51 39317
subst 39292 39304 39293 39309 39318
subst 39292 39293 39279 39303 39319
refl 39288
law 39321
subst 39291 39287 39279 39320 39322
+ 39284 1
+ 51 39310
= 39324 39325
spec 7103 35841 7104
spec 39326 51 39327
subst 39286 39288 39280 39323 39328
s 39279
= 1 39285
+ 39279 0
s 39332
+ 39284 0
s 39334
= 39335 193
add0 39279
law 39337
refl 39333
law 39339
subst 39336 39332 39279 39338 39340
addS 39279 0
law 39342
subst 39286 39333 39330 39341 39343
refl 39283
law 39345
subst 39331 39283 39330 39344 39346
= 39273 1
+ 7071 379
+ 7073 527
= 39350 1
+ 51 36141
+ 51 36251
= 39353 231
spec 7165 379 7166
refl 39352
law 39356
subst 39354 36141 35841 39355 39357
spec 7099 379 7105
subst 39351 39352 39279 39358 39359
= 39273 36143
refl 39271
law 39362
subst 39361 844 7071 7187 39363
subst 39348 39349 39279 39360 39364
subst 39275 39271 39279 39365 39277
subst 39282 39330 39283 39347 39366
subst 39282 39283 39280 39329 39367
subst 39281 39272 39280 39368 39277
+ 7071 3642
+ 7073 7071
= 39371 1
+ 527 3642
+ 51 39373
+ 534 7071
+ 51 39375
= 39376 231
= 39375 1
spec 7086 379 7093
subst 39378 39352 39279 39358 39379
refl 39374
law 39381
subst 39377 39373 39279 39380 39382
spec 7099 3642 7105
subst 39372 39374 39280 39383 39384
+ 7071 578
+ 7073 844
= 39387 7098
= 844 1
spec 36144 51 36145
= 1 2457
= 2457 1
= 7172 193
add0 379
law 39394
refl 3680
law 39396
subst 39393 3679 379 39395 39397
addS 379 0
law 39399
subst 39392 3680 578 39398 39400
refl 3674
law 39402
subst 39391 3674 578 39401 39403
subst 39389 3674 3642 39390 39404
refl 39386
law 39406
subst 39388 578 3642 39405 39407
+ 1 844
= 38951 39409
refl 38949
law 39411
subst 39410 844 7071 7187 39412
subst 39270 39386 39370 39408 39413
subst 39270 39370 39280 39385 39414
subst 39270 39280 39272 39369 39415
subst 39270 39272 1022 39278 39416
mp 38950 39269 39417
mp 32769 39418 33647
s 11787
+ 39420 1
= 39421 1817
imp 39422 89
all 39423
imp 39424 89
+ 1822 11787
= 17 39426
imp 39427 89
all 39428
imp 39429 89
imp 39430 89
imp 39425 39431
imp 39432 89
imp 39433 89
imp 1814 39434
imp 39435 89
imp 39436 89
imp 748 39437
imp 39438 89
imp 39439 89
all 39440
imp 39441 89
imp 39442 89
all 39443
imp 39444 89
imp 32264 39445
spec 884 527 3582
spec 39446 5 39447
mp 1372 39448 3582
mp 38948 39419 39449
* 1187 112
s 39451
+ 39452 1
= 39453 1996
imp 39454 89
all 39455
imp 39456 89
+ 2001 39451
= 17 39458
imp 39459 89
all 39460
imp 39461 89
imp 39462 89
imp 39457 39463
imp 39464 89
imp 39465 89
imp 1993 39466
imp 39467 89
imp 39468 89
imp 748 39469
imp 39470 89
imp 39471 89
all 39472
imp 39473 89
imp 39474 89
all 39475
imp 39476 89
imp 33065 39477
spec 884 379 3582
spec 39478 1 39479
mp 32209 39480 3582
mp 38922 39450 39481
* 32343 1120
* 39483 1910
= 39484 1
* 5 3765
* 39486 127
* 844 39487
* 1120 1
* 39489 112
* 578 39490
+ 39488 39491
* 17 1120
* 39493 379
* 1022 39494
* 32344 127
* 844 39496
+ 39495 39497
= 39498 1
* 844 17
+ 39500 3633
* 1022 112
+ 39502 7312
* 193 112
= 39503 39504
= 1 39273
subst 39506 39271 534 3582 39363
subst 12359 534 39271 39507 12617
= 39503 1
+ 3648 8239
+ 17 39510
+ 17 39511
* 39272 17
* 39274 112
= 1 39514
= 39514 1
* 39280 17
+ 51 39284
* 39518 112
= 39519 1
* 39279 17
+ 2805 39521
* 39284 112
+ 3223 39523
= 39524 1
+ 17 39521
+ 112 39523
= 39527 113
= 39523 1
* 35841 17
+ 2805 39530
* 35904 112
+ 3223 39532
= 39533 1
+ 17 39530
+ 112 39532
= 39536 113
= 39532 1
+ 3703 4004
+ 7240 8544
= 39540 1
+ 3648 4004
+ 7006 8544
= 39543 28734
refl 39542
law 39545
subst 39544 4004 8239 8623 39546
= 39540 9498
refl 39539
law 39549
subst 39548 3703 3648 32401 39550
subst 39541 39542 39510 39547 39551
* 35904 1
+ 13928 7249
= 39553 39554
spec 32536 527 32537
spec 39555 17 39556
subst 39538 39539 39510 39552 39557
refl 39535
law 39559
subst 39537 39530 39510 39558 39560
+ 1 39532
= 39533 39562
refl 39531
law 39564
subst 39563 2805 17 8771 39565
subst 39534 39535 39511 39561 39566
* 39284 1
+ 55 39553
= 39568 39569
spec 3731 35841 3732
spec 39570 17 39571
subst 39529 39531 39511 39567 39572
refl 39526
law 39574
subst 39528 39521 39511 39573 39575
+ 1 39523
= 39524 39577
refl 39522
law 39579
subst 39578 2805 17 8771 39580
subst 39525 39526 39512 39576 39581
* 39518 1
+ 55 39568
= 39583 39584
spec 3731 39279 3732
spec 39585 17 39586
subst 39520 39522 39512 39582 39587
= 39514 2648
refl 39513
law 39590
subst 39589 39272 39280 39368 39591
subst 39516 39517 39512 39588 39592
subst 39515 39513 39512 39593 39591
+ 17 3648
+ 9151 39595
+ 9154 7350
= 39597 1
+ 8239 39595
+ 17 39599
+ 8267 7350
+ 112 39601
= 39602 113
= 39601 1
+ 8239 3648
+ 17 39605
+ 8267 7006
+ 112 39607
= 39608 113
+ 1 8267
= 8311 39610
spec 15 8239 3582
spec 39611 3648 39612
refl 39606
law 39614
subst 39609 39605 39510 39613 39615
spec 9197 3648 9203
subst 39604 39606 39511 39616 39617
refl 39600
law 39619
subst 39603 39599 39511 39618 39620
+ 9154 1
= 39622 9196
spec 8428 8239 8429
spec 39623 39595 39624
subst 39598 39600 39512 39621 39625
+ 9151 3633
+ 9154 7312
= 39628 39622
= 7312 1
= 7431 1
= 7434 1
= 7437 113
refl 3707
law 39634
subst 39633 3703 3648 32401 39635
+ 1 7240
= 7434 39637
refl 3704
law 39639
subst 39638 2805 17 8771 39640
subst 39632 3707 39595 39636 39641
* 7071 1
+ 55 13928
= 39643 39644
spec 3731 379 3732
spec 39645 17 39646
subst 39631 3704 39595 39642 39647
= 7312 2648
refl 3633
law 39650
subst 39649 578 3642 39405 39651
subst 39630 3700 39595 39648 39652
refl 39627
law 39654
subst 39629 3633 39595 39653 39655
+ 1 7312
= 39503 39657
= 39502 1
= 39502 2648
refl 39500
law 39661
subst 39660 844 7071 7187 39662
subst 39659 9480 9151 9505 39663
refl 39501
law 39665
subst 39658 39500 9151 39664 39666
subst 39509 39627 39596 39656 39667
subst 39509 39596 39512 39626 39668
subst 39509 39512 39513 39594 39669
subst 39505 39271 534 39508 39670
+ 3799 39497
= 39672 39503
= 1 39494
+ 527 578
= 39675 534
+ 534 844
= 39677 705
* 70 379
= 39679 112
imp 38976 39680
imp 1348 39681
imp 33536 39682
imp 39678 39683
imp 36250 39684
+ 705 1022
= 39686 794
= 2293 127
imp 39042 39688
imp 2975 39689
imp 33830 39690
imp 39687 39691
imp 36280 39692
all 39693
= 21039 1036
imp 39107 5832
imp 1112 39696
imp 1075 39697
imp 39695 39698
imp 36311 39699
all 39700
all 39701
imp 33928 16662
imp 12016 16669
imp 39704 89
imp 39705 89
imp 33958 39706
imp 39707 89
imp 39708 89
imp 33934 39709
imp 39710 89
imp 39711 89
all 39712
imp 39713 89
imp 39714 89
all 39715
imp 39716 89
imp 39717 89
all 39718
imp 39719 89
imp 39720 89
all 39721
imp 39722 89
imp 33933 39723
imp 39724 89
imp 39703 39725
imp 39726 89
imp 1146 1148
imp 34032 39728
imp 34008 39729
imp 36193 39730
imp 39727 39731
all 39732
all 39733
all 39734
imp 34043 1028
imp 12146 1152
imp 39737 89
imp 39738 89
imp 34074 39739
imp 39740 89
imp 39741 89
imp 34050 39742
imp 39743 89
imp 39744 89
all 39745
imp 39746 89
imp 39747 89
all 39748
imp 39749 89
imp 39750 89
all 39751
imp 39752 89
imp 39753 89
all 39754
imp 39755 89
imp 34049 39756
imp 39757 89
imp 39736 39758
imp 39759 89
imp 33723 1252
imp 33689 39761
imp 33665 39762
imp 39760 39763
all 39764
all 39765
all 39766
all 39767
= 34113 527
imp 39769 89
all 39770
imp 39771 89
imp 39772 1028
= 1030 1076
imp 39774 89
all 39775
imp 39776 89
= 1035 5510
imp 34147 1155
imp 39779 89
imp 39780 89
imp 39778 39781
imp 39782 89
imp 39783 89
all 39784
imp 39785 89
imp 39786 89
all 39787
imp 39788 89
imp 39789 89
all 39790
imp 39791 89
imp 39792 89
all 39793
imp 39794 89
imp 39777 39795
imp 39796 89
imp 39773 39797
imp 39798 89
= 1177 1047
imp 33781 1253
imp 39800 39801
imp 39799 39802
all 39803
all 39804
all 39805
all 39806
all 39807
spec 1262 534 3582
spec 39808 527 39809
spec 39768 127 39810
spec 39735 578 39811
spec 39702 17 39812
spec 39694 5 39813
spec 39685 3765 39814
mp 36217 39815 3582
= 39677 1
subst 39506 39271 39279 39365 39363
= 39677 7039
refl 39675
law 39820
subst 39819 578 3642 39405 39821
subst 39817 39373 39279 39380 39822
subst 39817 39279 39271 39818 39823
subst 39817 39271 534 3582 39824
mp 39676 39816 39825
mp 1348 39826 3582
mp 1372 39827 3582
mp 38922 39828 39481
refl 39487
law 39830
subst 39674 39487 17 39829 39831
+ 39502 3770
= 39833 39503
= 1 39496
= 39271 534
imp 37956 3929
imp 34008 5839
imp 39838 89
imp 39839 89
imp 37958 39840
imp 39841 89
imp 39842 89
all 39843
imp 39844 89
imp 39845 89
all 39846
imp 39847 89
imp 39848 89
all 39849
imp 39850 89
imp 39851 89
all 39852
imp 39853 89
imp 5448 39854
imp 39855 89
imp 39837 39856
imp 39857 89
= 5487 1222
imp 39859 89
all 39860
imp 39861 89
imp 39862 1028
= 5905 1084
imp 33689 5983
imp 39865 89
imp 39866 89
imp 39864 39867
imp 39868 89
imp 39869 89
all 39870
imp 39871 89
imp 39872 89
all 39873
imp 39874 89
imp 39875 89
all 39876
imp 39877 89
imp 39878 89
all 39879
imp 39880 89
imp 5453 39881
imp 39882 89
imp 39863 39883
imp 39884 89
= 39273 705
* 38977 127
= 39887 112
imp 33065 39888
imp 32769 39889
imp 33536 39890
imp 39886 39891
imp 39885 39892
= 5579 1187
imp 39894 89
all 39895
imp 39896 89
imp 39897 3994
= 6046 1047
imp 33781 7603
imp 39900 89
imp 39901 89
imp 39899 39902
imp 39903 89
imp 39904 89
all 39905
imp 39906 89
imp 39907 89
all 39908
imp 39909 89
imp 39910 89
all 39911
imp 39912 89
imp 39913 89
all 39914
imp 39915 89
imp 5491 39916
imp 39917 89
imp 39898 39918
imp 39919 89
+ 1222 534
= 39921 794
imp 32264 35930
imp 3198 39923
imp 33830 39924
imp 39922 39925
imp 39920 39926
all 39927
= 6438 1321
imp 39929 89
all 39930
imp 39931 89
imp 39932 16958
= 6255 1076
imp 6328 17040
imp 39935 89
imp 39936 89
imp 33867 39937
imp 39938 89
imp 39939 89
imp 39934 39940
imp 39941 89
imp 39942 89
all 39943
imp 39944 89
imp 39945 89
all 39946
imp 39947 89
imp 39948 89
all 39949
imp 39950 89
imp 39951 89
all 39952
imp 39953 89
imp 5583 39954
imp 39955 89
imp 39933 39956
imp 39957 89
= 12221 1036
imp 33616 2294
imp 10496 39960
imp 1075 39961
imp 39959 39962
imp 39958 39963
all 39964
all 39965
= 21176 1721
imp 39967 89
all 39968
imp 39969 89
imp 39970 12360
= 6438 1084
imp 39972 89
all 39973
imp 39974 89
= 6443 1038
imp 6516 12367
imp 39977 89
imp 39978 89
imp 33958 39979
imp 39980 89
imp 39981 89
imp 39976 39982
imp 39983 89
imp 39984 89
all 39985
imp 39986 89
imp 39987 89
all 39988
imp 39989 89
imp 39990 89
all 39991
imp 39992 89
imp 39993 89
all 39994
imp 39995 89
imp 39975 39996
imp 39997 89
imp 39971 39998
imp 39999 89
imp 5830 36312
imp 34008 40001
imp 37958 40002
imp 40000 40003
all 40004
all 40005
all 40006
= 33250 1085
imp 40008 89
all 40009
imp 40010 89
imp 40011 1028
= 21176 1047
imp 40013 89
all 40014
imp 40015 89
= 21181 5226
imp 34074 39190
imp 40018 89
imp 40019 89
imp 40017 40020
imp 40021 89
imp 40022 89
all 40023
imp 40024 89
imp 40025 89
all 40026
imp 40027 89
imp 40028 89
all 40029
imp 40030 89
imp 40031 89
all 40032
imp 40033 89
imp 40016 40034
imp 40035 89
imp 40012 40036
imp 40037 89
imp 5980 1252
imp 33689 40039
imp 39864 40040
imp 40038 40041
all 40042
all 40043
all 40044
all 40045
spec 39808 844 39809
spec 40046 112 40047
spec 40007 379 40048
spec 39966 17 40049
spec 39928 1120 40050
spec 39893 1 40051
mp 39858 40052 3582
mp 39836 40053 3582
mp 1348 40054 3582
mp 38948 40055 39449
mp 32209 40056 3582
refl 39490
law 40058
subst 39835 39490 17 40057 40059
subst 39834 17 39490 40060 39666
subst 39673 17 39487 39832 40061
subst 39499 39501 32343 39671 40062
* 5 29874
* 1 40064
* 112 11586
* 5 40066
* 1 40067
* 5 7006
* 1 40069
* 1 3635
* 5 3883
* 1 40072
* 127 11586
* 5 40074
* 1 40075
* 5 29880
* 1 40077
+ 40076 40078
+ 40073 40079
+ 40071 40080
+ 40070 40081
+ 40068 40082
+ 40065 40083
+ 36373 40084
= 1 39498
+ 40068 40070
+ 40065 40087
+ 36373 40088
+ 40081 40089
* 17 11586
* 5 40091
* 379 10768
* 17 40093
* 5 40094
+ 40095 32352
+ 40092 40096
+ 32349 40097
* 5 28788
* 17 29880
* 5 40100
* 127 10768
* 17 40102
* 5 40103
* 17 7041
* 5 40105
+ 40104 40106
+ 40101 40107
+ 40099 40108
+ 40098 40109
= 40110 1
+ 40070 40080
+ 40068 40112
+ 40065 40113
+ 36373 40114
+ 40071 40115
+ 40106 40097
+ 40104 40117
+ 40101 40118
+ 40099 40119
+ 32349 40120
= 40121 1
+ 40071 40114
+ 36373 40123
+ 32349 40119
+ 40099 40125
+ 40099 1
= 40126 40127
= 40125 1
+ 40071 40113
+ 40065 40130
+ 32349 40118
+ 40101 40132
+ 40101 1
= 40133 40134
= 40132 1
+ 40071 40112
+ 40068 40137
+ 32349 40117
+ 40104 40139
+ 40104 1
= 40140 40141
+ 40106 1
+ 32349 40143
+ 32349 1
+ 40106 40145
= 40144 40146
+ 32371 8
+ 5 32373
= 40148 40149
all 40150
spec 34 40071 3582
spec 40151 40070 40152
spec 40147 40080 40153
refl 40138
law 40155
subst 40142 40137 40082 40154 40156
+ 32349 40141
+ 40104 40145
= 40158 40159
spec 40151 40068 40152
spec 40160 40112 40161
subst 40136 40138 40083 40157 40162
refl 40131
law 40164
subst 40135 40130 40083 40163 40165
+ 32349 40134
+ 40101 40145
= 40167 40168
spec 40151 40065 40152
spec 40169 40113 40170
subst 40129 40131 40084 40166 40171
refl 40124
law 40173
subst 40128 40123 40084 40172 40174
+ 32349 40127
+ 40099 40145
= 40176 40177
spec 40151 36373 40152
spec 40178 40114 40179
subst 40122 40124 40085 40175 40180
+ 40080 40089
+ 40071 40182
+ 40097 40109
+ 32349 40184
= 40185 40145
= 40184 1
+ 40070 40079
+ 40068 40188
+ 40065 40189
+ 36373 40190
+ 40073 40191
+ 40106 40096
+ 40104 40193
+ 40101 40194
+ 40099 40195
+ 40092 40196
= 40197 1
+ 40073 40190
+ 36373 40199
+ 40092 40195
+ 40099 40201
= 40202 40127
= 40201 1
+ 40073 40189
+ 40065 40205
+ 40092 40194
+ 40101 40207
= 40208 40134
= 40207 1
+ 40073 40188
+ 40068 40211
+ 40092 40193
+ 40104 40213
= 40214 40141
+ 40092 40143
+ 40092 1
+ 40106 40217
= 40216 40218
* 112 10768
* 17 40220
+ 40221 8
+ 40221 1
+ 5 40223
= 40222 40224
all 40225
spec 34 40073 3582
spec 40226 40070 40227
spec 40219 40079 40228
refl 40212
law 40230
subst 40215 40211 40112 40229 40231
+ 40092 40141
+ 40104 40217
= 40233 40234
spec 40226 40068 40227
spec 40235 40188 40236
subst 40210 40212 40113 40232 40237
refl 40206
law 40239
subst 40209 40205 40113 40238 40240
+ 40092 40134
+ 40101 40217
= 40242 40243
spec 40226 40065 40227
spec 40244 40189 40245
subst 40204 40206 40114 40241 40246
refl 40200
law 40248
subst 40203 40199 40114 40247 40249
+ 40092 40127
+ 40099 40217
= 40251 40252
spec 40226 36373 40227
spec 40253 40190 40254
subst 40198 40200 40115 40250 40255
+ 40079 40089
+ 40073 40257
+ 40096 40109
+ 40092 40259
= 40260 40217
= 40259 1
+ 40070 40078
+ 40068 40263
+ 40065 40264
+ 36373 40265
+ 40076 40266
+ 40106 32352
+ 40104 40268
+ 40101 40269
+ 40099 40270
+ 40095 40271
= 40272 1
+ 40076 40265
+ 36373 40274
+ 40095 40270
+ 40099 40276
= 40277 40127
= 40276 1
+ 40076 40264
+ 40065 40280
+ 40095 40269
+ 40101 40282
= 40283 40134
= 40282 1
+ 40076 40263
+ 40068 40286
+ 40095 40268
+ 40104 40288
= 40289 40141
+ 40095 40143
+ 40095 1
+ 40106 40292
= 40291 40293
* 527 10784
* 112 40295
* 17 40296
+ 40297 8
+ 40297 1
+ 5 40299
= 40298 40300
all 40301
spec 34 40076 3582
spec 40302 40070 40303
spec 40294 40078 40304
refl 40287
law 40306
subst 40290 40286 40188 40305 40307
+ 40095 40141
+ 40104 40292
= 40309 40310
spec 40302 40068 40303
spec 40311 40263 40312
subst 40285 40287 40189 40308 40313
refl 40281
law 40315
subst 40284 40280 40189 40314 40316
+ 40095 40134
+ 40101 40292
= 40318 40319
spec 40302 40065 40303
spec 40320 40264 40321
subst 40279 40281 40190 40317 40322
refl 40275
law 40324
subst 40278 40274 40190 40323 40325
+ 40095 40127
+ 40099 40292
= 40327 40328
spec 40302 36373 40303
spec 40329 40265 40330
subst 40273 40275 40191 40326 40331
+ 40078 40089
+ 40076 40333
+ 32352 40109
+ 40095 40335
= 40336 40292
= 40335 1
+ 40078 40088
+ 36373 40339
+ 32352 40108
+ 40099 40341
= 40342 40127
= 40341 1
+ 40078 40087
+ 40065 40345
+ 32352 40107
+ 40101 40347
= 40348 40134
= 40347 1
+ 40078 40070
+ 40068 40351
+ 32352 40106
+ 40104 40353
= 40354 40141
+ 32352 1
+ 1 32352
= 40356 40357
spec 15 40078 3582
spec 40358 40070 40359
refl 40352
law 40361
subst 40355 40351 40263 40360 40362
+ 32352 40141
+ 40104 40356
= 40364 40365
* 112 32359
* 17 40367
+ 40368 8
+ 40368 1
+ 5 40370
= 40369 40371
all 40372
spec 34 40078 3582
spec 40373 40068 40374
spec 40366 40070 40375
subst 40350 40352 40264 40363 40376
refl 40346
law 40378
subst 40349 40345 40264 40377 40379
+ 32352 40134
+ 40101 40356
= 40381 40382
spec 40373 40065 40374
spec 40383 40087 40384
subst 40344 40346 40265 40380 40385
refl 40340
law 40387
subst 40343 40339 40265 40386 40388
+ 32352 40127
+ 40099 40356
= 40390 40391
spec 40373 36373 40374
spec 40392 40088 40393
subst 40338 40340 40266 40389 40394
refl 40334
law 40396
subst 40337 40333 40266 40395 40397
+ 40096 1
+ 40095 40356
= 40399 40400
+ 40297 5
+ 40402 1
= 40403 40298
all 40404
spec 23 40076 3582
spec 40405 40078 40406
spec 40401 40089 40407
subst 40262 40334 40267 40398 40408
subst 40262 40267 40191 40332 40409
refl 40258
law 40411
subst 40261 40257 40191 40410 40412
+ 40097 1
+ 40092 40399
= 40414 40415
+ 40221 5
+ 40417 1
= 40418 40222
all 40419
spec 23 40073 3582
spec 40420 40079 40421
spec 40416 40089 40422
subst 40187 40258 40192 40413 40423
subst 40187 40192 40115 40256 40424
refl 40183
law 40426
subst 40186 40182 40115 40425 40427
+ 40098 1
+ 32349 40414
= 40429 40430
+ 32371 5
+ 40432 1
= 40433 40148
all 40434
spec 23 40071 3582
spec 40435 40080 40436
spec 40431 40089 40437
subst 40111 40183 40116 40428 40438
subst 40111 40116 40085 40181 40439
+ 40081 39491
+ 40098 39497
= 40442 40429
= 39497 1
+ 36373 40070
* 3642 40445
+ 40099 40106
* 7071 40447
= 40448 1
+ 40065 40068
+ 40445 40450
+ 40101 40104
+ 40447 40452
= 40453 1
+ 40070 40450
+ 36373 40455
+ 40106 40452
+ 40099 40457
= 40458 40127
= 40457 1
+ 40070 40068
+ 40065 40461
+ 40106 40104
+ 40101 40463
= 40464 40134
+ 1 40106
= 40143 40466
spec 15 40070 3582
spec 40467 40068 40468
refl 40462
law 40470
subst 40465 40461 40087 40469 40471
+ 40106 40134
+ 40101 40143
= 40473 40474
* 112 7374
* 17 40476
+ 40477 8
+ 40477 1
+ 5 40479
= 40478 40480
all 40481
spec 34 40070 3582
spec 40482 40065 40483
spec 40475 40068 40484
subst 40460 40462 40088 40472 40485
refl 40456
law 40487
subst 40459 40455 40088 40486 40488
+ 40447 1
+ 40099 40143
= 40490 40491
* 17 29874
+ 40493 5
+ 40494 1
+ 40493 8
= 40495 40496
all 40497
spec 23 36373 3582
spec 40498 40070 40499
spec 40492 40450 40500
subst 40454 40456 40089 40489 40501
* 51 40445
* 379 40445
+ 40503 40504
* 51 40447
* 527 40447
+ 40506 40507
= 40508 1
+ 40445 40504
+ 40447 40507
= 40511 40490
= 40507 1
* 379 36373
* 379 40070
+ 40514 40515
* 527 40099
* 527 40106
+ 40517 40518
= 40519 1
+ 40065 40515
+ 40101 40518
= 40522 40134
= 40518 1
* 379 40069
* 1 40525
* 527 40105
* 5 40527
= 40528 59
= 40527 1
* 379 7006
* 5 40531
* 527 7041
* 17 40533
= 40534 70
= 40533 1
* 29874 527
* 29880 1
* 127 13928
= 40538 40539
spec 11099 379 11100
spec 40540 527 40541
* 3966 527
* 527 127
* 40544 534
= 40545 7250
spec 32399 112 32400
refl 40543
law 40548
subst 40546 3966 29874 40547 40549
= 1 40545
* 40544 1
* 527 3627
= 40552 40553
spec 32412 112 32413
spec 40554 527 40555
subst 40551 40543 40531 40556 40549
subst 40536 40543 40537 40550 40557
subst 40536 40537 40066 40542 40558
refl 40532
law 40560
subst 40535 40531 40066 40559 40561
* 28654 7006
spec 32425 7006 32426
* 3895 7006
* 4004 7041
* 1 7041
= 40566 40567
refl 40565
law 40569
subst 40568 3895 28654 32432 40570
= 1 40566
spec 32439 7006 32440
subst 40572 40565 40525 40573 40570
subst 40530 40565 40563 40571 40574
subst 40530 40563 40532 40564 40575
subst 40530 40532 40067 40562 40576
refl 40526
law 40578
subst 40529 40525 40067 40577 40579
* 3710 40069
* 34409 1
* 5 13928
= 40582 40583
spec 85 379 22366
spec 40584 40069 40585
* 3709 40069
* 4018 40105
* 1 40105
= 40588 40589
spec 32399 1 32400
refl 40587
law 40592
subst 40590 3709 3710 40591 40593
= 1 40588
* 4018 1
* 527 59
= 40596 40597
spec 32412 1 32413
spec 40598 40069 40599
subst 40595 40587 40515 40600 40593
subst 40524 40587 40581 40594 40601
subst 40524 40581 40526 40586 40602
subst 40524 40526 40068 40580 40603
refl 40521
law 40605
subst 40523 40515 40068 40604 40606
+ 1 40518
= 40519 40608
= 40517 1
* 379 28617
* 1 40611
* 527 28788
* 5 40613
= 40614 59
= 40613 1
* 5 3966
* 17 40544
= 40618 70
refl 40617
law 40620
subst 40619 3966 29874 40547 40621
* 28654 112
spec 32425 112 32426
* 3895 112
* 4004 127
= 40626 2646
refl 40625
law 40628
subst 40627 3895 28654 32432 40629
= 1 40626
spec 32439 112 32440
subst 40631 40625 40611 40632 40629
subst 40616 40625 40623 40630 40633
subst 40616 40623 40617 40624 40634
subst 40616 40617 40064 40622 40635
refl 40612
law 40637
subst 40615 40611 40064 40636 40638
* 3710 28617
spec 40584 28617 40585
* 3709 28617
* 4018 28788
* 1 28788
= 40643 40644
refl 40642
law 40646
subst 40645 3709 3710 40591 40647
= 1 40643
spec 40598 28617 40599
subst 40649 40642 40514 40650 40647
subst 40610 40642 40640 40648 40651
subst 40610 40640 40612 40641 40652
subst 40610 40612 40065 40639 40653
refl 40516
law 40655
subst 40609 40514 40065 40654 40656
subst 40520 40521 40450 40607 40657
* 527 40127
+ 40517 13928
= 40659 40660
spec 32566 36373 32567
spec 40661 40070 40662
subst 40513 40516 40450 40658 40663
refl 40510
law 40665
subst 40512 40504 40450 40664 40666
+ 1 40507
= 40508 40668
= 40506 1
* 51 36373
* 51 40070
+ 40671 40672
* 51 40099
* 51 40106
+ 40674 40675
= 40676 1
+ 36373 40672
+ 40099 40675
= 40679 40127
spec 56 40070 3582
refl 40678
law 40682
subst 40680 40672 40070 40681 40683
+ 1 40675
= 40676 40685
spec 56 36373 3582
refl 40673
law 40688
subst 40686 40671 36373 40687 40689
subst 40677 40678 40445 40684 40690
* 51 40127
+ 40674 55
= 40692 40693
spec 7139 36373 7140
spec 40694 40070 40695
subst 40670 40673 40445 40691 40696
refl 40505
law 40698
subst 40669 40503 40445 40697 40699
subst 40509 40510 40451 40667 40700
spec 39645 40445 39646
subst 40449 40505 40451 40701 40702
subst 40449 40451 40089 40502 40703
* 3642 39490
* 7071 39496
= 40706 39643
= 39496 1
* 1 34409
+ 64 40709
* 40710 112
* 32582 127
= 40712 1
* 40709 112
+ 35837 40714
* 32377 127
+ 36155 40716
= 40717 1
+ 36373 40714
+ 40099 40716
= 40720 40127
= 40716 1
* 34409 112
* 1 40723
* 32376 127
* 5 40725
= 40726 59
= 40725 1
* 5 7240
* 17 7242
= 40730 70
refl 40729
law 40732
subst 40731 7240 7006 7253 40733
spec 34413 112 34414
subst 40728 40729 40069 40734 40735
refl 40724
law 40737
subst 40727 40723 40069 40736 40738
* 32377 1
* 5 34411
= 40740 40741
spec 85 34409 22366
spec 40742 112 40743
subst 40722 40724 40070 40739 40744
refl 40719
law 40746
subst 40721 40714 40070 40745 40747
+ 1 40716
= 40717 40749
refl 40715
law 40751
subst 40750 35837 36373 36381 40752
subst 40718 40719 40445 40748 40753
* 32582 1
+ 36377 40740
= 40755 40756
* 25135 1
+ 15234 59
= 40758 40759
all 40760
spec 80 64 3582
spec 40761 40709 40762
spec 40757 112 40763
subst 40713 40715 40445 40754 40764
= 39496 2646
= 32344 1
+ 5 34409
* 40768 1
= 32653 1
+ 59 40582
= 32658 1
+ 64 40582
= 32662 24973
= 32657 1
* 5 32398
= 32666 1
* 64 527
spec 36379 527 36380
= 32671 7250
refl 2293
law 40781
subst 40780 59 64 25363 40782
= 1 32671
spec 14128 1 14129
spec 84 527 40785
subst 40784 2293 40776 40786 40782
subst 40777 2293 40778 40783 40787
subst 40777 40778 40709 40779 40788
= 32682 70
spec 7251 1 7252
refl 40583
law 40792
subst 40790 13928 32398 40791 40793
spec 34413 1 34414
subst 40775 40583 40776 40794 40795
subst 40775 40776 40709 40789 40796
refl 40773
law 40798
subst 40774 40582 40709 40797 40799
+ 1 32657
= 32658 40801
refl 40771
law 40803
subst 40802 59 64 25363 40804
subst 40772 40773 40710 40800 40805
* 32652 1
+ 70 34411
= 40807 40808
spec 25390 34409 25391
spec 40809 1 40810
subst 40770 40771 40710 40806 40811
= 32344 64
= 32343 1
* 7071 5
= 32708 1
+ 734 4018
= 32711 1
+ 5 4018
= 32714 25
refl 40819
law 40821
subst 40820 4018 34409 34420 40822
+ 1 32452
= 32711 40824
refl 40817
law 40826
subst 40825 734 5 3719 40827
subst 40818 40819 40768 40823 40828
spec 7450 5 7451
subst 40816 40817 40768 40829 40830
= 32343 2658
refl 1120
law 40833
subst 40832 844 7071 7187 40834
subst 40814 40815 40768 40831 40835
refl 39489
law 40837
subst 40813 1120 40768 40836 40838
subst 40767 40769 40710 40812 40839
subst 40766 39489 40710 40840 40059
subst 40708 40711 40445 40765 40841
refl 40705
law 40843
subst 40707 39490 40445 40842 40844
* 1 39496
= 39497 40846
refl 39491
law 40848
subst 40847 578 3642 39405 40849
subst 40444 40705 40446 40845 40850
subst 40444 40446 40089 40704 40851
refl 40441
law 40853
subst 40443 39491 40089 40852 40854
+ 1 39497
= 39498 40856
= 39495 1
+ 40071 40073
* 7071 40859
+ 32349 40092
* 7073 40861
= 40862 1
+ 40859 40079
+ 40861 1
+ 32349 40217
= 40865 40866
spec 40435 40073 40436
spec 40867 40079 40868
* 51 40859
* 527 40859
+ 40870 40871
* 51 40861
* 534 40861
+ 40873 40874
= 40875 1
+ 40859 40871
+ 40861 40874
= 40878 40865
= 40874 1
+ 40078 40076
spec 40358 40076 40359
* 527 40071
* 527 40073
+ 40883 40884
* 534 32349
* 534 40092
+ 40886 40887
= 40888 1
+ 40078 40884
+ 32352 40887
= 40891 40356
= 40887 1
* 527 40072
* 1 40894
* 534 40091
* 5 40896
= 40897 59
= 40896 1
* 527 3883
* 5 40900
* 534 11586
* 17 40902
= 40903 70
= 40902 1
* 127 4302
* 379 4322
= 40907 3709
spec 7251 379 7252
refl 40906
law 40910
subst 40908 4302 11586 40909 40911
* 29880 379
* 32350 1
* 379 7249
= 40914 40915
all 40598
spec 86 127 3582
spec 40917 527 40918
spec 40916 379 40919
* 40544 379
* 32604 527
= 40922 32398
spec 7251 127 7252
refl 40921
law 40925
subst 40923 40544 29880 40924 40926
= 1 40922
* 32604 1
* 534 3709
= 40929 40930
spec 8634 127 8635
spec 40931 379 40932
subst 40928 40921 40900 40933 40926
subst 40905 40921 40913 40927 40934
subst 40905 40913 40906 40920 40935
subst 40905 40906 40074 40912 40936
refl 40901
law 40938
subst 40904 40900 40074 40937 40939
* 34409 3883
spec 34413 3883 34414
* 4018 3883
* 32452 11586
* 1 11586
= 40944 40945
refl 40943
law 40947
subst 40946 4018 34409 34420 40948
= 1 40944
spec 34427 3883 34428
subst 40950 40943 40894 40951 40948
subst 40899 40943 40941 40949 40952
subst 40899 40941 40901 40942 40953
subst 40899 40901 40075 40940 40954
refl 40895
law 40956
subst 40898 40894 40075 40955 40957
* 32398 40072
* 32460 1
* 5 7249
= 40960 40961
spec 85 527 22366
spec 40962 40072 40963
* 13928 40072
* 4332 40091
* 1 40091
= 40966 40967
refl 40965
law 40969
subst 40968 13928 32398 40791 40970
= 1 40966
spec 8634 1 8635
spec 32411 40072 40973
subst 40972 40965 40884 40974 40970
subst 40893 40965 40959 40971 40975
subst 40893 40959 40895 40964 40976
subst 40893 40895 40076 40958 40977
refl 40890
law 40979
subst 40892 40884 40076 40978 40980
+ 1 40887
= 40888 40982
= 40886 1
* 527 3635
* 1 40985
* 534 3648
* 5 40987
= 40988 59
= 40987 1
* 5 40544
= 32605 70
refl 40991
law 40993
subst 40992 40544 29880 40924 40994
* 34409 127
spec 34413 127 34414
* 4018 127
* 32452 379
= 40999 3710
refl 40998
law 41001
subst 41000 4018 34409 34420 41002
= 1 40999
spec 34427 127 34428
subst 41004 40998 40985 41005 41002
subst 40990 40998 40996 41003 41006
subst 40990 40996 40991 40997 41007
subst 40990 40991 40077 40995 41008
refl 40986
law 41010
subst 40989 40985 40077 41009 41011
* 32398 3635
spec 40962 3635 40963
* 13928 3635
* 4332 3648
* 1 3648
= 41016 41017
refl 41015
law 41019
subst 41018 13928 32398 40791 41020
= 1 41016
spec 32411 3635 40973
subst 41022 41015 40883 41023 41020
subst 40984 41015 41013 41021 41024
subst 40984 41013 40986 41014 41025
subst 40984 40986 40078 41012 41026
refl 40885
law 41028
subst 40983 40883 40078 41027 41029
subst 40889 40890 40881 40981 41030
* 534 40145
+ 40886 7249
= 41032 41033
spec 9008 40071 9009
spec 41034 40073 41035
subst 40880 40885 40881 41031 41036
subst 40880 40881 40079 40882 41037
refl 40877
law 41039
subst 40879 40871 40079 41038 41040
+ 1 40874
= 40875 41042
= 40873 1
* 51 40071
* 51 40073
+ 41045 41046
* 51 32349
* 51 40092
+ 41048 41049
= 41050 1
+ 40071 41046
+ 32349 41049
= 41053 40145
spec 56 40073 3582
refl 41052
law 41056
subst 41054 41046 40073 41055 41057
+ 1 41049
= 41050 41059
spec 56 40071 3582
refl 41047
law 41062
subst 41060 41045 40071 41061 41063
subst 41051 41052 40859 41058 41064
* 51 40145
+ 41048 55
= 41066 41067
spec 7139 40071 7140
spec 41068 40073 41069
subst 41044 41047 40859 41065 41070
refl 40872
law 41072
subst 41043 40870 40859 41071 41073
subst 40876 40877 40864 41041 41074
spec 7450 40859 7451
subst 40863 40872 40864 41075 41076
subst 40863 40864 40081 40869 41077
* 7071 39487
* 7073 39494
= 41080 7448
= 39494 1
* 1 28654
+ 64 41083
* 41084 127
+ 13955 34271
* 41086 379
= 41087 1
* 64 127
* 41083 127
+ 41089 41090
* 34271 379
+ 32587 41092
= 41093 1
+ 40071 41090
+ 32349 41092
= 41096 40145
= 41092 1
* 28654 127
* 1 41099
* 8239 379
* 5 41101
= 41102 59
= 41101 1
* 5 3854
* 17 4302
= 41106 70
spec 32399 127 32400
refl 41105
law 41109
subst 41107 3854 3883 41108 41110
spec 32425 127 32426
subst 41104 41105 40072 41111 41112
refl 41100
law 41114
subst 41103 41099 40072 41113 41115
* 34271 1
* 5 32423
= 41117 41118
spec 85 28654 22366
spec 41119 127 41120
subst 41098 41100 40073 41116 41121
refl 41095
law 41123
subst 41097 41090 40073 41122 41124
+ 1 41092
= 41093 41126
spec 36379 127 36380
refl 41091
law 41129
subst 41127 41089 40071 41128 41130
subst 41094 41095 40859 41125 41131
* 41086 1
+ 36377 41117
= 41133 41134
spec 40761 41083 40762
spec 41135 127 41136
subst 41088 41091 40859 41132 41137
= 39494 3710
= 39493 1
+ 1 3710
* 5 41141
* 17 40768
= 41143 1
* 5 3710
+ 59 41145
* 17 34409
+ 69 41147
= 41148 1
+ 64 41145
+ 13955 41147
= 41151 24973
= 41147 1
* 64 379
spec 36379 379 36380
= 32334 32398
refl 1373
law 41157
subst 41156 59 64 25363 41158
= 1 32334
spec 84 379 40785
subst 41160 1373 41145 41161 41158
subst 41153 1373 41154 41159 41162
subst 41153 41154 41083 41155 41163
refl 41150
law 41165
subst 41152 41145 41083 41164 41166
+ 1 41147
= 41148 41168
refl 41146
law 41170
subst 41169 59 64 25363 41171
subst 41149 41150 41084 41167 41172
spec 72 3710 26181
subst 41144 41146 41084 41173 41174
= 39493 70
= 1120 1
= 40815 1
= 40817 1
+ 1 3709
= 40819 8
refl 41180
law 41182
subst 41181 3709 3710 40591 41183
+ 1 4018
= 40817 41185
refl 3725
law 41187
subst 41186 55 1 22476 41188
subst 41179 41180 41141 41184 41189
spec 39645 1 39646
subst 41178 3725 41141 41190 41191
= 1120 64
refl 3765
law 41194
subst 41193 578 3642 39405 41195
subst 41177 3724 41141 41192 41196
refl 39486
law 41198
subst 41176 3765 41141 41197 41199
subst 41140 41142 41084 41175 41200
subst 41139 39486 41084 41201 39831
subst 41082 41085 40859 41138 41202
refl 41079
law 41204
subst 41081 39487 40859 41203 41205
* 1 39494
= 39495 41207
refl 39488
law 41209
subst 41208 844 7071 7187 41210
subst 40858 41079 40860 41206 41211
subst 40858 40860 40081 41078 41212
refl 39492
law 41214
subst 40857 39488 40081 41213 41215
subst 39499 40441 40090 40855 41216
subst 39499 40090 40085 40440 41217
subst 40086 39492 40085 41218 41215
* 5 11586
* 1 41220
+ 41221 40709
+ 41083 41222
+ 64 41223
+ 112 127
* 41224 41225
* 17 10768
* 5 41227
+ 41228 32377
+ 34271 41229
+ 13955 41230
* 41231 35839
= 41232 1
+ 36373 40071
+ 41234 40114
+ 40099 32349
+ 41236 40119
= 41237 1
+ 41236 1
= 41239 40177
spec 40498 40071 40499
spec 41240 40114 41241
subst 41238 40124 40085 40175 41242
* 64 41225
* 41223 41225
+ 41244 41245
* 13955 35839
* 41230 35839
+ 41247 41248
= 41249 1
+ 41234 41245
+ 41236 41248
= 41252 41239
= 41248 1
+ 40065 40073
+ 41255 40189
+ 40101 40092
+ 41257 40194
= 41258 1
+ 41257 1
= 41260 40243
* 112 32350
* 17 41262
+ 41263 5
+ 41264 1
+ 41263 8
= 41265 41266
all 41267
spec 23 40065 3582
spec 41268 40073 41269
spec 41261 40189 41270
subst 41259 40206 40114 40241 41271
* 41083 41225
* 41222 41225
+ 41273 41274
* 34271 35839
* 41229 35839
+ 41276 41277
= 41278 1
+ 41255 41274
+ 41257 41277
= 41281 41260
= 41277 1
+ 40068 40076
+ 41284 40263
+ 40104 40095
+ 41286 40268
= 41287 1
+ 41286 1
= 41289 40310
* 379 10784
* 112 41291
* 17 41292
+ 41293 5
+ 41294 1
+ 41293 8
= 41295 41296
all 41297
spec 23 40068 3582
spec 41298 40076 41299
spec 41290 40263 41300
subst 41288 40287 40189 40308 41301
* 41221 41225
* 40709 41225
+ 41303 41304
* 41228 35839
* 32377 35839
+ 41306 41307
= 41308 1
+ 41284 41304
+ 41286 41307
= 41311 41289
= 41307 1
* 40709 127
+ 40714 41314
+ 40716 32588
= 41316 1
+ 40070 41314
+ 40106 32588
= 41319 40143
= 32588 1
* 1 40996
= 32599 59
= 32598 1
subst 41324 40991 40077 40995 40997
refl 41322
law 41326
subst 41323 40996 40077 41325 41327
spec 40742 127 40743
subst 41321 41322 40078 41328 41329
refl 41318
law 41331
subst 41320 41314 40078 41330 41332
+ 1 32588
= 41316 41334
refl 41315
law 41336
subst 41335 40714 40070 40745 41337
subst 41317 41318 40263 41333 41338
* 32377 128
+ 40716 40740
= 41340 41341
* 32380 8
* 32380 5
+ 41344 32622
= 41343 41345
all 41346
spec 74 40709 3582
spec 41347 112 41348
spec 41342 127 41349
subst 41313 41315 40263 41339 41350
refl 41310
law 41352
subst 41312 41304 40263 41351 41353
+ 1 41307
= 41308 41355
= 41306 1
* 41221 112
* 41221 127
+ 41358 41359
* 41228 127
* 41228 379
+ 41361 41362
= 41363 1
+ 40068 41359
+ 40104 41362
= 41366 40141
= 41362 1
* 41220 127
* 1 41369
* 41227 379
* 5 41371
= 41372 59
= 41371 1
* 11586 127
* 5 41375
* 10768 379
* 17 41377
= 41378 70
= 41377 1
* 379 29880
* 527 32350
= 41382 1
* 3883 527
* 11586 1
* 379 13928
= 41385 41386
spec 40917 379 40918
spec 41387 527 41388
* 3854 527
* 4302 534
= 41391 7250
refl 41390
law 41393
subst 41392 3854 3883 41108 41394
= 1 41391
* 4302 1
* 527 3709
= 41397 41398
spec 32412 127 32413
spec 41399 527 41400
subst 41396 41390 41381 41401 41394
subst 41383 41390 41384 41395 41402
subst 41383 41384 40074 41389 41403
* 379 40544
* 527 32604
= 41406 13928
refl 41405
law 41408
subst 41407 40544 29880 40924 41409
* 10768 1
* 527 7249
= 41411 41412
spec 32412 527 32413
spec 41413 127 41414
subst 41380 41405 41381 41410 41415
subst 41380 41381 40074 41404 41416
refl 41376
law 41418
subst 41379 41375 40074 41417 41419
* 41227 1
* 17 41411
= 41421 41422
spec 14128 11586 14129
spec 41423 127 41424
subst 41374 41376 40075 41420 41425
refl 41370
law 41427
subst 41373 41369 40075 41426 41428
* 41228 1
* 5 41421
= 41430 41431
spec 85 41220 22366
spec 41432 127 41433
subst 41368 41370 40076 41429 41434
refl 41365
law 41436
subst 41367 41359 40076 41435 41437
+ 1 41362
= 41363 41439
= 41361 1
* 41220 112
* 1 41442
* 41227 127
* 5 41444
= 41445 59
= 41444 1
* 11586 112
* 5 41448
* 10768 127
* 17 41450
= 41451 70
= 41450 1
* 379 7240
* 527 7242
= 41455 13928
refl 41454
law 41457
subst 41456 7240 7006 7253 41458
spec 41413 112 41414
subst 41453 41454 40531 41459 41460
subst 41453 40531 40066 40559 41461
refl 41449
law 41463
subst 41452 41448 40066 41462 41464
spec 41423 112 41424
subst 41447 41449 40067 41465 41466
refl 41443
law 41468
subst 41446 41442 40067 41467 41469
spec 41432 112 41433
subst 41441 41443 40068 41470 41471
refl 41360
law 41473
subst 41440 41358 40068 41472 41474
subst 41364 41365 41284 41438 41475
* 41228 128
+ 41361 41430
= 41477 41478
* 112 10784
* 17 41480
* 41481 8
* 41481 5
* 41481 1
+ 41483 41484
= 41482 41485
all 41486
spec 74 41221 3582
spec 41487 112 41488
spec 41479 127 41489
subst 41357 41360 41284 41476 41490
refl 41305
law 41492
subst 41356 41303 41284 41491 41493
subst 41309 41310 41285 41354 41494
* 41229 1
+ 41430 40740
= 41496 41497
+ 41481 5
* 41499 1
+ 41484 59
= 41500 41501
all 41502
spec 80 41221 3582
spec 41503 40709 41504
spec 41498 41225 41505
subst 41283 41305 41285 41495 41506
subst 41283 41285 40189 41302 41507
refl 41280
law 41509
subst 41282 41274 40189 41508 41510
+ 1 41277
= 41278 41512
= 41276 1
* 41083 112
+ 41515 41090
* 34271 127
+ 41517 41092
= 41518 1
+ 40065 41090
+ 40101 41092
= 41521 40134
refl 41520
law 41523
subst 41522 41090 40073 41122 41524
= 41518 41126
= 41517 1
* 1 40623
* 8239 127
* 5 41529
= 41530 59
= 41529 1
subst 41532 40617 40064 40622 40624
refl 41528
law 41534
subst 41531 40623 40064 41533 41535
spec 41119 112 41120
subst 41527 41528 40065 41536 41537
refl 41516
law 41539
subst 41526 41515 40065 41538 41540
subst 41519 41520 41255 41525 41541
* 34271 128
+ 41517 41117
= 41543 41544
* 34277 8
* 34277 5
* 34277 1
+ 41547 41548
= 41546 41549
all 41550
spec 74 41083 3582
spec 41551 112 41552
spec 41545 127 41553
subst 41514 41516 41255 41542 41554
refl 41275
law 41556
subst 41513 41273 41255 41555 41557
subst 41279 41280 41256 41511 41558
* 41230 1
+ 41117 41496
= 41560 41561
+ 34277 5
* 41563 1
+ 41548 59
= 41564 41565
all 41566
spec 80 41083 3582
spec 41567 41222 41568
spec 41562 41225 41569
subst 41254 41275 41256 41559 41570
subst 41254 41256 40114 41272 41571
refl 41251
law 41573
subst 41253 41245 40114 41572 41574
+ 1 41248
= 41249 41576
= 41247 1
+ 35837 41089
+ 36155 32587
= 41580 1
+ 36373 41089
+ 40099 32587
= 41583 40127
refl 41582
law 41585
subst 41584 41089 40071 41128 41586
+ 1 32587
= 41580 41588
refl 41579
law 41590
subst 41589 35837 36373 36381 41591
subst 41581 41582 41234 41587 41592
* 13955 128
+ 36155 36377
= 41594 41595
* 13996 8
* 13996 5
+ 41598 15234
= 41597 41599
all 41600
spec 74 64 3582
spec 41601 112 41602
spec 41596 127 41603
subst 41578 41579 41234 41593 41604
refl 41246
law 41606
subst 41577 41244 41234 41605 41607
subst 41250 41251 41235 41575 41608
* 41231 1
+ 36377 41560
= 41610 41611
spec 40761 41223 40762
spec 41612 41225 41613
subst 41233 41246 41235 41609 41614
subst 41233 41235 40085 41243 41615
* 41224 1618
* 41231 1910
= 41618 41610
spec 3671 112 3672
refl 41617
law 41621
subst 41619 1618 41225 41620 41622
* 1 1910
= 39484 41624
= 39483 1
* 40768 41141
* 32652 40768
= 41628 1
+ 41084 41222
+ 41086 1
+ 34271 1
+ 13955 41632
= 41631 41633
spec 25138 41083 25139
spec 41634 41222 41635
* 34409 41141
+ 41142 41637
* 32376 40768
+ 41143 41639
= 41640 1
+ 41084 41637
+ 41086 41639
= 41643 41631
= 41639 1
+ 40709 41221
+ 32377 1
+ 1 32377
= 41647 41648
spec 15 40709 3582
spec 41649 41221 41650
* 34409 3710
+ 40582 41652
* 32376 34409
+ 32657 41654
= 41655 1
+ 40709 41652
+ 32377 41654
= 41658 41647
= 41654 1
* 5 40945
* 5 10768
* 17 41662
= 41663 1
* 64 11586
spec 36379 11586 36380
* 59 11586
* 69 10768
* 1 10768
= 41668 41669
refl 41667
law 41671
subst 41670 59 64 25363 41672
= 1 41668
spec 84 11586 40785
subst 41674 41667 41661 41675 41672
subst 41664 41667 41665 41673 41676
subst 41664 41665 41221 41666 41677
* 527 3710
* 5 41679
* 534 34409
* 17 41681
= 41682 70
= 41681 1
* 1 4302
* 5 4322
= 41686 59
refl 41685
law 41688
subst 41687 4302 11586 40909 41689
* 32398 379
spec 40962 379 40963
* 13928 379
* 4332 527
= 41694 32398
refl 41693
law 41696
subst 41695 13928 32398 40791 41697
= 1 41694
spec 32411 379 40973
subst 41699 41693 41679 41700 41697
subst 41684 41693 41691 41698 41701
subst 41684 41691 41685 41692 41702
subst 41684 41685 40945 41690 41703
refl 41680
law 41705
subst 41683 41679 40945 41704 41706
spec 34413 3710 34414
subst 41660 41680 41661 41707 41708
subst 41660 41661 41221 41678 41709
refl 41657
law 41711
subst 41659 41652 41221 41710 41712
+ 1 41654
= 41655 41714
refl 41653
law 41716
subst 41715 40582 40709 40797 41717
subst 41656 41657 41646 41713 41718
* 32376 8
+ 32657 34411
= 41720 41721
* 32379 8
* 32379 5
+ 41724 32613
= 41723 41725
all 41726
spec 74 34409 3582
spec 41727 1 41728
spec 41722 3710 41729
subst 41645 41653 41646 41719 41730
subst 41645 41646 41222 41651 41731
refl 41642
law 41733
subst 41644 41637 41222 41732 41734
+ 1 41639
= 41640 41736
refl 41638
law 41738
subst 41737 41142 41084 41175 41739
subst 41641 41642 41630 41735 41740
spec 40809 41141 40810
subst 41629 41638 41630 41741 41742
subst 41629 41630 41224 41636 41743
* 40768 3765
* 32652 1120
= 41746 40807
refl 41745
law 41748
subst 41747 3765 41141 41197 41749
* 1 1120
= 39483 41751
refl 38894
law 41753
subst 41752 1120 40768 40836 41754
subst 41626 41745 41627 41750 41755
subst 41626 41627 41224 41744 41756
refl 38895
law 41758
subst 41625 38894 41224 41757 41759
subst 39485 41617 41226 41623 41760
subst 39485 41226 40085 41616 41761
subst 39485 40085 39492 41219 41762
subst 39485 39492 32343 40063 41763
mp 38896 39482 41764
mp 38893 3582 41765
intro 41766
gen 41767
mp 32211 32212 41768
intro 41769
dne 41770
mp 38862 3582 41771
intro 41772
gen 41773
mp 32211 32212 41774
intro 41775
dne 41776
mp 38829 3582 41777
intro 41778
gen 41779
mp 32211 32212 41780
intro 41781
dne 41782
intro 41783
intro 41784
intro 41785
gen 41786
gen 41787
gen 41788
gen 41789
gen 41790
mp 1948 38804 41791
intro 41792
intro 4110
mp 1617 3582 41794
spec 181 5 3582
imp 108 4690
imp 1267 41797
imp 108 4491
imp 2336 41799
all 41800
spec 125 6 3582
spec 41801 1 41802
spec 41798 5 41803
mp 186 41804 3582
mp 204 41805 3582
mp 38531 41796 41806
intro 41807
dne 41808
intro 41809
mp 1694 41795 41810
intro 41811
intro 41812
gen 41813
gen 41814
mp 1700 41793 41815
intro 41816
imp 1549 1450
imp 1589 1520
imp 41819 89
imp 41820 89
imp 1555 41821
imp 41822 89
imp 41823 89
all 41824
imp 41825 89
imp 41826 89
all 41827
imp 41828 89
imp 41829 89
all 41830
imp 41831 89
imp 41832 89
all 41833
imp 41834 89
imp 1554 41835
imp 41836 89
imp 41818 41837
imp 41838 89
imp 1613 104
imp 7520 41840
all 41841
= 1545 112
imp 41843 89
all 41844
imp 41845 89
imp 41846 1306
= 113 1543
imp 41848 89
all 41849
imp 41850 89
= 1312 1543
imp 1589 1381
imp 41853 89
imp 41854 89
imp 41852 41855
imp 41856 89
imp 41857 89
all 41858
imp 41859 89
imp 41860 89
all 41861
imp 41862 89
imp 41863 89
all 41864
imp 41865 89
imp 41866 89
all 41867
imp 41868 89
imp 41851 41869
imp 41870 89
imp 41847 41871
imp 41872 89
imp 41846 191
imp 1589 1406
imp 41875 89
imp 41876 89
imp 41852 41877
imp 41878 89
imp 41879 89
all 41880
imp 41881 89
imp 41882 89
all 41883
imp 41884 89
imp 41885 89
all 41886
imp 41887 89
imp 41888 89
all 41889
imp 41890 89
imp 41851 41891
imp 41892 89
imp 41874 41893
imp 41894 89
imp 41895 104
imp 41873 41896
all 41897
all 41898
spec 1432 1543 3582
spec 41899 0 41900
spec 41842 1 41901
spec 41841 51 41902
mp 1613 41903 3582
spec 1541 1543 3582
mp 41839 41904 41905
intro 41906
gen 41907
mp 1615 41817 41908
intro 41909
imp 752 1450
= 2 17
imp 41912 89
all 41913
imp 41914 89
= 1452 379
imp 1643 1520
imp 41917 89
imp 41918 89
imp 41916 41919
imp 41920 89
imp 41921 89
all 41922
imp 41923 89
imp 41924 89
all 41925
imp 41926 89
imp 41927 89
all 41928
imp 41929 89
imp 41930 89
all 41931
imp 41932 89
imp 41915 41933
imp 41934 89
imp 41911 41935
imp 41936 89
* 55 51
= 41938 1
+ 0 5
= 41940 5
+ 0 17
= 41942 17
= 41938 5
= 680 0
imp 41945 89
all 41946
imp 41947 89
imp 41948 1450
= 1452 527
imp 1214 1520
imp 41951 89
imp 41952 89
imp 41950 41953
imp 41954 89
imp 41955 89
all 41956
imp 41957 89
imp 41958 89
all 41959
imp 41960 89
imp 41961 89
all 41962
imp 41963 89
imp 41964 89
all 41965
imp 41966 89
imp 4247 41967
imp 41968 89
imp 41949 41969
imp 41970 89
imp 41944 41971
imp 978 41972
imp 787 41973
imp 1016 41974
imp 41943 41975
= 1452 112
= 577 0
imp 41978 89
all 41979
imp 41980 89
imp 41981 1450
= 1452 534
imp 1348 1520
imp 41984 89
imp 41985 89
imp 41983 41986
imp 41987 89
imp 41988 89
all 41989
imp 41990 89
imp 41991 89
all 41992
imp 41993 89
imp 41994 89
all 41995
imp 41996 89
imp 41997 89
all 41998
imp 41999 89
imp 4102 42000
imp 42001 89
imp 41982 42002
imp 42003 89
imp 1513 42004
imp 1146 42005
imp 1511 42006
imp 38596 42007
imp 41977 42008
all 42009
= 9733 127
= 1046 0
imp 42012 89
all 42013
imp 42014 89
imp 42015 1450
= 2 379
imp 42017 89
all 42018
imp 42019 89
= 1452 705
imp 1748 1520
imp 42022 89
imp 42023 89
imp 42021 42024
imp 42025 89
imp 42026 89
all 42027
imp 42028 89
imp 42029 89
all 42030
imp 42031 89
imp 42032 89
all 42033
imp 42034 89
imp 42035 89
all 42036
imp 42037 89
imp 42020 42038
imp 42039 89
imp 42016 42040
imp 42041 89
imp 1513 42042
imp 32293 42043
imp 1511 42044
imp 1487 42045
imp 42011 42046
all 42047
all 42048
= 4610 0
imp 42050 89
all 42051
imp 42052 89
imp 42053 1450
= 2 527
imp 42055 89
all 42056
imp 42057 89
= 1452 794
imp 34616 1520
imp 42060 89
imp 42061 89
imp 42059 42062
imp 42063 89
imp 42064 89
all 42065
imp 42066 89
imp 42067 89
all 42068
imp 42069 89
imp 42070 89
all 42071
imp 42072 89
imp 42073 89
all 42074
imp 42075 89
imp 42058 42076
imp 42077 89
imp 42054 42078
imp 42079 89
imp 1513 42080
imp 1146 42081
imp 1511 42082
imp 1643 42083
imp 41916 42084
all 42085
all 42086
all 42087
= 1023 0
imp 42089 89
all 42090
imp 42091 89
imp 42092 1028
= 2 534
imp 42094 89
all 42095
imp 42096 89
= 1452 1036
imp 1511 1152
imp 42099 89
imp 42100 89
imp 1075 42101
imp 42102 89
imp 42103 89
imp 42098 42104
imp 42105 89
imp 42106 89
all 42107
imp 42108 89
imp 42109 89
all 42110
imp 42111 89
imp 42112 89
all 42113
imp 42114 89
imp 42115 89
all 42116
imp 42117 89
imp 42097 42118
imp 42119 89
imp 42093 42120
imp 42121 89
imp 1251 42122
imp 1146 42123
imp 1511 42124
imp 1214 42125
imp 41950 42126
all 42127
all 42128
all 42129
all 42130
spec 38776 0 38777
spec 42131 51 42132
spec 42088 5 42133
spec 42049 1 42134
spec 42010 51 42135
spec 41976 1 42136
spec 3 5 3582
mp 41941 42137 42138
mp 843 42139 3582
mp 787 42140 3582
mp 843 42141 3582
* 734 51
= 42143 1
= 42143 52
refl 41938
law 42146
subst 42145 55 1 22476 42147
subst 42144 52 1 28303 42148
mp 41939 42142 42149
mp 41937 3582 42150
intro 42151
gen 42152
mp 887 38527 42153
intro 42154
dne 42155
gen 42156
mp 1542 41910 42157
intro 42158
spec 181 527 3582
= 7039 5
imp 42161 89
all 42162
imp 42163 89
= 5449 5
imp 42165 89
all 42166
imp 42167 89
imp 42164 42168
imp 36187 42169
= 5487 17
imp 42171 89
all 42172
imp 42173 89
= 5487 5
imp 42175 89
all 42176
imp 42177 89
imp 108 42178
imp 42174 42179
all 42180
spec 125 844 3582
spec 42181 379 42182
spec 42170 527 42183
mp 1027 42184 3582
spec 1032 112 3582
mp 1178 42186 3582
intro 42187
mp 1034 42185 42188
mp 38730 42160 42189
intro 42190
dne 42191
intro 42192
mp 1029 3582 42193
+ 705 527
= 42195 794
imp 33065 5833
imp 42197 89
imp 42198 89
imp 2975 42199
imp 42200 89
imp 42201 89
imp 34616 42202
imp 42203 89
imp 42204 89
imp 42196 42205
imp 42206 89
imp 42207 89
all 42208
imp 42209 89
imp 42210 89
all 42211
imp 42212 89
imp 42213 89
all 42214
imp 42215 89
spec 1170 112 3582
+ 534 379
= 42218 705
imp 39688 89
imp 32209 42220
imp 42221 89
imp 42222 89
imp 1772 42223
imp 42224 89
imp 42225 89
imp 35929 42226
imp 42227 89
imp 42228 89
imp 42219 42229
imp 42230 89
imp 42231 89
all 42232
imp 42233 89
imp 42234 89
all 42235
imp 42236 89
spec 42214 17 3582
= 36679 534
imp 39680 89
imp 32293 42240
imp 42241 89
imp 42242 89
imp 1214 42243
imp 42244 89
imp 42245 89
imp 35866 42246
imp 42247 89
imp 42248 89
imp 42239 42249
imp 42250 89
imp 42251 89
all 42252
imp 42253 89
spec 42235 5 3582
spec 42252 1 3582
mp 1178 3582 3582
mp 1214 3582 3582
mp 1249 3582 3582
mp 1146 3582 3582
mp 1251 42260 3582
intro 42261
mp 1271 42259 42262
intro 42263
mp 1274 42258 42264
intro 42265
mp 1277 42257 42266
intro 42267
mp 1280 42256 42268
intro 42269
mp 42254 42255 42270
intro 42271
mp 42237 42238 42272
intro 42273
mp 42216 42217 42274
intro 42275
intro 42276
mp 1173 42194 42277
intro 42278
intro 42279
intro 42280
intro 42281
intro 42282
intro 42283
gen 42284
gen 42285
gen 42286
gen 42287
gen 42288
gen 42289
gen 42290
mp 1445 42159 42291
intro 42292
= 379 127
= 527 379
= 12340 3619
* 534 193
= 42297 12340
= 534 527
imp 42298 42299
= 15675 221
= 705 5
imp 42301 42302
all 42303
spec 229 527 3582
spec 42304 379 42305
spec 42300 1 42306
= 7249 13928
* 534 363
= 42309 1
* 379 69
* 69 379
* 363 527
= 42313 1
* 527 363
= 1 42315
= 42315 1
= 42315 13928
refl 42311
law 42319
subst 42318 69 13955 14435 42320
subst 42317 32363 32349 32524 42321
subst 42316 42311 32349 42322 42320
= 42313 32398
refl 42312
law 42325
subst 42324 69 13955 14435 42326
subst 42314 32587 32349 32633 42327
subst 42314 32349 42311 42323 42328
= 1 42313
* 253 527
= 42331 127
imp 32209 42332
imp 33536 42333
imp 33830 42334
imp 33806 42335
imp 36280 42336
= 5831 379
imp 33065 42338
imp 1112 42339
imp 33917 42340
imp 33893 42341
imp 36311 42342
all 42343
imp 34032 33158
imp 34008 42345
imp 33984 42346
imp 39727 42347
all 42348
all 42349
imp 34043 16694
imp 12146 16701
imp 42352 89
imp 42353 89
imp 34074 42354
imp 42355 89
imp 42356 89
imp 34050 42357
imp 42358 89
imp 42359 89
all 42360
imp 42361 89
imp 42362 89
all 42363
imp 42364 89
imp 42365 89
all 42366
imp 42367 89
imp 42368 89
all 42369
imp 42370 89
imp 34049 42371
imp 42372 89
imp 42351 42373
imp 42374 89
imp 33723 33236
imp 33689 42376
imp 33665 42377
imp 42375 42378
all 42379
all 42380
all 42381
spec 34179 379 34256
spec 42382 127 42383
spec 42350 112 42384
spec 42344 17 42385
spec 42337 5 42386
mp 36250 42387 3582
mp 33654 42388 3582
mp 33536 42389 3582
mp 1348 42390 3582
mp 1667 42391 3582
subst 42330 42312 112 42392 42326
subst 9732 42312 42311 42329 42393
subst 34352 112 42311 42394 34266
= 1 32337
subst 42396 32334 34271 34359 34357
= 42309 7249
* 527 69
refl 42399
law 42400
subst 42398 69 13955 14435 42401
subst 42310 34373 34271 34472 42402
subst 42310 34271 32334 42397 42403
subst 42310 32334 42311 42395 42404
subst 42308 69 193 3582 42405
mp 42296 42307 42406
mp 42295 3582 42407
intro 42408
gen 42409
mp 32227 32306 42410
intro 42411
dne 42412
mp 42294 3582 42413
intro 42414
gen 42415
mp 32220 32221 42416
intro 42417
dne 42418
mp 4293 3582 42419
intro 42420
gen 42421
mp 32211 32212 42422
intro 42423
dne 42424
mp 4273 3582 42425
intro 42426
gen 42427
mp 32211 32212 42428
intro 42429
dne 42430
mp 37 3582 42431
intro 42432
gen 42433
mp 1310 32182 42434
intro 42435
dne 42436
mp 104 3582 42437
intro 42438
spec 34582 1 34642
mp 1305 42440 3582
mp 1427 42441 3582
subst 4448 1 0 42442 4457
subst 3471 0 1 42443 34645
mp 104 3582 42444
intro 42445
mp 32173 42439 42446
intro 42447
dne 42448
intro 42449
intro 42450
gen 42451
gen 42452
gen 42453
gen 42454
mp 1433 42293 42455
intro 42456
mp 1268 3582 3582
intro 42458
intro 42459
mp 1295 3582 42460
intro 42461
dne 42462
mp 1267 42463 3582
intro 42464
intro 42465
gen 42466
gen 42467
gen 42468
mp 1301 42457 42469
intro 42470
mp 1173 3582 3582
intro 42472
intro 42473
mp 1175 3582 42474
intro 42475
dne 42476
mp 1034 42477 42188
= 42312 112
= 42313 127
* 3454 534
= 42481 379
* 3854 705
= 42483 527
* 4302 794
= 42485 1
= 5487 1050
imp 42487 89
all 42488
imp 42489 89
+ 1055 794
= 17 42491
imp 42492 89
all 42493
imp 42494 89
imp 42495 89
imp 42490 42496
imp 42497 89
imp 42498 89
imp 1045 42499
imp 42500 89
imp 42501 89
imp 748 42502
imp 42503 89
imp 42504 89
all 42505
imp 42506 89
imp 42507 89
all 42508
imp 42509 89
= 5579 33698
imp 42511 89
all 42512
imp 42513 89
+ 33703 1036
= 17 42515
imp 42516 89
all 42517
imp 42518 89
imp 42519 89
imp 42514 42520
imp 42521 89
imp 42522 89
imp 33696 42523
imp 42524 89
imp 42525 89
imp 748 42526
imp 42527 89
imp 42528 89
all 42529
imp 42530 89
imp 42531 89
all 42532
imp 42533 89
= 680 33698
imp 42535 89
all 42536
imp 42537 89
+ 33703 112
= 17 42539
imp 42540 89
all 42541
imp 42542 89
imp 42543 89
imp 42538 42544
imp 42545 89
imp 42546 89
imp 33696 42547
imp 42548 89
imp 42549 89
imp 748 42550
imp 42551 89
imp 42552 89
all 42553
imp 42554 89
imp 42555 89
all 42556
imp 42557 89
imp 42558 4654
imp 42534 42559
= 680 17009
imp 42561 89
all 42562
imp 42563 89
+ 17014 112
= 17 42565
imp 42566 89
all 42567
imp 42568 89
imp 42569 89
imp 42564 42570
imp 42571 89
imp 42572 89
imp 17007 42573
imp 42574 89
imp 42575 89
imp 748 42576
imp 42577 89
imp 42578 89
all 42579
imp 42580 89
imp 42581 89
all 42582
imp 42583 89
imp 42584 104
imp 17034 42585
all 42586
spec 1020 1036 3582
spec 42587 527 42588
spec 42560 17 42589
mp 42510 42590 3582
mp 1075 42591 3582
subst 16951 527 17 42592 17156
* 3710 794
= 42594 112
= 5449 1087
imp 42596 89
all 42597
imp 42598 89
+ 1092 705
= 17 42600
imp 42601 89
all 42602
imp 42603 89
imp 42604 89
imp 42599 42605
imp 42606 89
imp 42607 89
imp 1083 42608
imp 42609 89
imp 42610 89
imp 748 42611
imp 42612 89
imp 42613 89
all 42614
imp 42615 89
imp 42616 89
all 42617
imp 42618 89
= 680 1050
imp 42620 89
all 42621
imp 42622 89
+ 1055 112
= 17 42624
imp 42625 89
all 42626
imp 42627 89
imp 42628 89
imp 42623 42629
imp 42630 89
imp 42631 89
imp 1045 42632
imp 42633 89
imp 42634 89
imp 748 42635
imp 42636 89
imp 42637 89
all 42638
imp 42639 89
imp 42640 89
all 42641
imp 42642 89
imp 42643 24524
imp 42510 42644
imp 42558 104
imp 33723 42646
all 42647
spec 1020 794 3582
spec 42648 379 42649
spec 42645 5 42650
mp 42619 42651 3582
mp 1112 42652 3582
subst 5281 379 5 42653 5283
* 70 794
= 42655 112
= 1023 1323
imp 42657 89
all 42658
imp 42659 89
+ 1328 534
= 17 42661
imp 42662 89
all 42663
imp 42664 89
imp 42665 89
imp 42660 42666
imp 42667 89
imp 42668 89
imp 1320 42669
imp 42670 89
imp 42671 89
imp 748 42672
imp 42673 89
imp 42674 89
all 42675
imp 42676 89
imp 42677 89
all 42678
imp 42679 89
= 5449 1723
imp 42681 89
all 42682
imp 42683 89
+ 1728 705
= 17 42685
imp 42686 89
all 42687
imp 42688 89
imp 42689 89
imp 42684 42690
imp 42691 89
imp 42692 89
imp 1720 42693
imp 42694 89
imp 42695 89
imp 748 42696
imp 42697 89
imp 42698 89
all 42699
imp 42700 89
imp 42701 89
all 42702
imp 42703 89
imp 33616 4538
imp 42704 42705
imp 33560 104
imp 1112 42707
all 42708
spec 1020 534 3582
spec 42709 127 42710
spec 42706 1 42711
mp 42680 42712 3582
imp 526 772
all 42714
all 42715
s 2588
= 577 42717
imp 42718 89
all 42719
imp 42720 89
* 1 42717
+ 42722 127
= 17 42723
imp 42724 89
all 42725
imp 42726 89
imp 42727 89
imp 42721 42728
imp 42729 89
imp 42730 89
imp 42716 42731
imp 42732 89
imp 42733 89
imp 748 42734
imp 42735 89
imp 42736 89
all 42737
imp 42738 89
imp 42739 89
all 42740
imp 42741 89
+ 794 534
= 1035 42743
= 4644 9865
= 127 705
imp 42745 42746
spec 4649 534 4650
spec 42747 794 42748
+ 1036 127
= 42750 1
+ 1036 705
= 1 42752
refl 42743
law 42754
subst 42753 42743 1036 3582 42755
subst 42751 1036 42743 42756 3582
mp 42744 42749 42757
subst 42742 112 534 42758 3582
mp 32264 42713 42759
subst 4656 127 1 42760 4658
subst 42656 1 127 42761 3582
subst 42595 5 379 42654 42762
subst 42486 17 527 42593 42763
intro 42764
mp 1148 3582 3582
intro 42766
intro 42767
mp 1150 3582 42768
intro 42769
dne 42770
mp 1148 42765 42771
intro 42772
intro 42260
intro 42774
mp 1150 3582 42775
intro 42776
dne 42777
mp 1146 42773 42778
intro 42779
mp 1151 3582 3582
intro 42781
intro 42782
mp 1153 3582 42783
intro 42784
dne 42785
mp 1151 42780 42786
intro 42787
mp 1112 3582 3582
intro 42789
intro 42790
mp 1153 3582 42791
intro 42792
dne 42793
mp 1112 42788 42794
intro 42795
mp 1154 3582 3582
intro 42797
intro 42798
mp 1156 3582 42799
intro 42800
dne 42801
mp 1154 42796 42802
intro 42803
mp 1075 3582 3582
intro 42805
intro 42806
mp 1156 3582 42807
intro 42808
dne 42809
mp 1075 42804 42810
intro 42811
mp 1157 3582 3582
intro 42813
intro 42814
mp 1159 3582 42815
intro 42816
dne 42817
mp 1157 42812 42818
intro 42819
mp 1037 3582 3582
intro 42821
intro 42822
mp 1159 3582 42823
intro 42824
dne 42825
mp 1037 42820 42826
intro 42827
mp 1160 42828 3582
mp 42484 3582 42829
intro 42830
gen 42831
mp 1162 3582 42832
intro 42833
dne 42834
mp 42482 3582 42835
intro 42836
gen 42837
mp 1165 3582 42838
intro 42839
dne 42840
mp 42480 3582 42841
intro 42842
gen 42843
mp 1168 3582 42844
intro 42845
dne 42846
mp 42479 3582 42847
intro 42848
gen 42849
mp 1171 42478 42850
intro 42851
dne 42852
intro 42853
intro 42854
intro 42855
intro 42856
intro 42857
gen 42858
gen 42859
gen 42860
gen 42861
gen 42862
gen 42863
gen 42864
mp 1263 42471 42865
intro 42866
= 169 1022
imp 42868 89
all 42869
imp 42870 89
imp 42871 772
all 42872
all 42873
s 6935
= 577 42875
imp 42876 89
all 42877
imp 42878 89
* 1 42875
+ 42880 127
= 17 42881
imp 42882 89
all 42883
imp 42884 89
imp 42885 89
imp 42879 42886
imp 42887 89
imp 42888 89
imp 42874 42889
imp 42890 89
imp 42891 89
imp 748 42892
imp 42893 89
imp 42894 89
all 42895
imp 42896 89
imp 42897 89
all 42898
imp 42899 89
= 680 42875
imp 42901 89
all 42902
imp 42903 89
+ 42880 112
= 17 42905
imp 42906 89
all 42907
imp 42908 89
imp 42909 89
imp 42904 42910
imp 42911 89
imp 42912 89
imp 42874 42913
imp 42914 89
imp 42915 89
imp 748 42916
imp 42917 89
imp 42918 89
all 42919
imp 42920 89
imp 42921 89
all 42922
imp 42923 89
imp 42924 104
imp 42900 42925
all 42926
all 42927
imp 1020 42928
all 42929
imp 917 104
imp 1511 42931
all 42932
all 42933
ind 1020
spec 919 1 3582
mp 917 42936 3582
subst 4448 1 51 42937 4457
spec 919 5 3582
mp 1511 42939 3582
subst 3471 51 1 42938 42940
intro 42941
intro 42942
gen 42943
gen 42944
mp 42934 42935 42945
= 17 303
imp 42947 89
imp 1146 42948
imp 42949 89
imp 42950 89
all 42951
= 169 1222
imp 42953 89
all 42954
imp 42955 89
imp 42956 772
all 42957
all 42958
* 6974 5
s 42960
= 680 42961
imp 42962 89
all 42963
imp 42964 89
* 1 42961
+ 42966 112
= 17 42967
imp 42968 89
all 42969
imp 42970 89
imp 42971 89
imp 42965 42972
imp 42973 89
imp 42974 89
imp 42959 42975
imp 42976 89
imp 42977 89
imp 748 42978
imp 42979 89
imp 42980 89
all 42981
imp 42982 89
imp 42983 89
all 42984
imp 42985 89
= 5 586
imp 42987 89
imp 32293 42988
imp 42989 89
imp 42990 89
all 42991
imp 42992 89
imp 42986 42993
spec 988 17 3582
spec 42994 5 42995
mp 42900 42996 3582
= 17 586
imp 42998 89
imp 32293 42999
imp 43000 89
imp 43001 89
all 43002
= 577 42961
imp 43004 89
all 43005
imp 43006 89
+ 42966 127
= 17 43008
imp 43009 89
all 43010
imp 43011 89
imp 43012 89
imp 43007 43013
imp 43014 89
imp 43015 89
imp 42959 43016
imp 43017 89
imp 43018 89
imp 748 43019
imp 43020 89
imp 43021 89
all 43022
imp 43023 89
imp 43024 89
all 43025
imp 43026 89
= 169 1187
imp 43028 89
all 43029
imp 43030 89
imp 43031 772
all 43032
all 43033
* 5190 5
s 43035
= 680 43036
imp 43037 89
all 43038
imp 43039 89
* 1 43036
+ 43041 112
= 17 43042
imp 43043 89
all 43044
imp 43045 89
imp 43046 89
imp 43040 43047
imp 43048 89
imp 43049 89
imp 43034 43050
imp 43051 89
imp 43052 89
imp 748 43053
imp 43054 89
imp 43055 89
all 43056
imp 43057 89
imp 43058 89
all 43059
imp 43060 89
= 5 3765
imp 43062 89
imp 32209 43063
imp 43064 89
imp 43065 89
all 43066
imp 43067 89
imp 43061 43068
spec 988 112 3582
spec 43069 5 43070
mp 43027 43071 3582
mp 42998 3582 3582
intro 43073
intro 43074
mp 43000 3582 43075
intro 43076
dne 43077
subst 4214 17 586 43078 4216
= 3633 3765
imp 32209 3471
imp 1643 43081
imp 33065 104
imp 1372 43083
all 43084
spec 43085 5 3582
spec 43082 1 43086
= 112 583
imp 43088 89
imp 1667 43089
mp 1667 3582 3582
intro 43091
intro 43092
mp 43090 3582 43093
intro 43094
dne 43095
mp 1667 43087 43096
mp 32293 3582 3582
intro 43098
intro 43099
mp 43000 3582 43100
intro 43101
dne 43102
mp 32293 43097 43103
subst 43080 5 1 43104 3738
subst 3634 586 17 43079 43105
mp 43088 3582 3582
intro 43107
intro 43108
mp 43090 3582 43109
intro 43110
dne 43111
subst 9732 583 17 43106 43112
mp 4273 3582 43113
intro 43114
gen 43115
mp 43003 43072 43116
intro 43117
dne 43118
mp 37 3582 43119
intro 43120
gen 43121
mp 42952 42997 43122
intro 43123
dne 43124
intro 43125
intro 43126
gen 43127
gen 43128
intro 43129
gen 43130
mp 42930 42946 43131
mp 1021 42867 43132
intro 43133
imp 944 244
all 43135
imp 991 43136
all 43137
imp 917 244
all 43139
ind 991
spec 235 0 3582
subst 244 51 1 42938 43142
intro 43143
gen 43144
mp 43140 43141 43145
= 5 303
imp 43147 89
imp 1146 43148
imp 43149 89
imp 43150 89
all 43151
imp 43152 89
imp 42924 43153
spec 988 5 3582
spec 43154 1 43155
mp 944 43156 3582
subst 4785 5 979 3582 4931
= 231 583
imp 43159 89
all 43160
imp 43161 89
imp 244 43162
imp 3553 43163
spec 251 168 3582
spec 43164 1 43165
spec 235 17 3582
mp 4487 43166 43167
imp 1146 244
spec 43169 1 3582
mp 978 43170 3582
mp 244 43168 43171
subst 244 979 5 43158 43172
intro 43173
mp 980 3582 3582
intro 43175
intro 43176
mp 982 3582 43177
intro 43178
dne 43179
mp 980 43174 43180
intro 43181
mp 978 3582 3582
intro 43183
intro 43184
mp 982 3582 43185
intro 43186
dne 43187
mp 978 43182 43188
intro 43189
mp 983 43190 3582
mp 240 3582 43191
intro 43192
gen 43193
mp 985 43157 43194
intro 43195
dne 43196
intro 43197
gen 43198
intro 43199
gen 43200
mp 43138 43146 43201
mp 992 43134 43202
intro 43203
imp 42952 89
= 112 586
imp 43206 89
imp 32293 43207
imp 43208 89
imp 43209 89
all 43210
imp 43211 89
s 3633
= 7 43213
imp 43214 89
all 43215
imp 43216 89
* 1 43213
+ 43218 5
= 112 43219
imp 43220 89
all 43221
imp 43222 89
imp 43223 89
imp 43217 43224
imp 43225 89
imp 43226 89
all 43227
= 379 333
imp 43229 89
all 43230
imp 43231 89
imp 43232 89
imp 322 43233
imp 43234 89
imp 43235 89
all 43236
imp 43237 89
all 43238
spec 350 5 3582
spec 43239 1 43240
spec 348 112 43241
= 127 3765
imp 43243 89
imp 32209 43244
imp 43245 89
imp 43246 89
all 43247
imp 43248 89
spec 43247 1 3582
= 127 741
imp 43251 89
all 43252
imp 43253 89
imp 43254 89
imp 739 43255
imp 43256 89
= 527 333
imp 43258 89
all 43259
imp 43260 89
imp 43261 89
imp 322 43262
imp 43263 89
= 527 764
imp 43265 89
all 43266
imp 43267 89
imp 43268 89
imp 762 43269
imp 43270 89
imp 43264 43271
imp 1116 43272
all 43273
all 43274
= 169 1121
imp 43276 89
all 43277
imp 43278 89
+ 1126 17
= 127 43280
imp 43281 89
all 43282
imp 43283 89
imp 43284 89
imp 43279 43285
imp 43286 89
imp 43287 89
imp 43275 43288
imp 43289 89
imp 43290 89
imp 43257 43291
imp 43292 89
imp 43293 89
all 43294
imp 43295 89
spec 32291 17 3582
* 756 127
s 43298
= 755 43299
imp 43300 89
all 43301
imp 43302 89
* 1 43299
+ 43304 753
= 379 43305
imp 43306 89
all 43307
imp 43308 89
imp 43309 89
imp 43303 43310
imp 43311 89
imp 818 43312
imp 948 43313
all 43314
all 43315
imp 43316 43227
imp 43317 89
imp 43318 89
imp 3353 43319
imp 43320 89
spec 43294 5 3582
mp 3353 3582 3582
= 7 399
imp 43324 89
all 43325
imp 43326 89
+ 4760 5
= 527 43328
imp 43329 89
all 43330
imp 43331 89
imp 43332 89
imp 43327 43333
imp 43334 89
+ 42717 1
* 37057 379
s 43337
= 43336 43338
imp 43339 89
all 43340
imp 43341 89
* 1 43338
+ 43343 2588
= 527 43344
imp 43345 89
all 43346
imp 43347 89
imp 43348 89
imp 43342 43349
imp 43350 89
imp 43335 43351
imp 36855 43352
* 756 527
s 43354
= 755 43355
imp 43356 89
all 43357
imp 43358 89
* 1 43355
+ 43360 753
= 534 43361
imp 43362 89
all 43363
imp 43364 89
imp 43365 89
imp 43359 43366
imp 43367 89
imp 543 43368
imp 43031 43369
all 43370
spec 43371 5 3582
spec 43353 1 43372
= 7039 1022
imp 43374 89
all 43375
imp 43376 89
= 7088 5
imp 43378 89
all 43379
imp 43380 89
imp 43381 4690
imp 4321 43382
spec 41801 527 41802
spec 43383 844 43384
mp 948 43385 3582
spec 102 527 3582
mp 43377 43386 43387
mp 42871 43373 43388
mp 818 43389 3582
intro 43390
intro 43391
gen 43392
gen 43393
mp 43316 3582 43394
mp 43226 43395 3582
intro 43396
mp 43318 43323 43397
intro 43398
mp 43321 43322 43399
intro 43400
mp 43296 43297 43401
intro 43402
mp 32293 3582 43403
+ 953 1
* 1867 17
s 43406
= 43405 43407
imp 43408 89
all 43409
imp 43410 89
* 1 43407
+ 43412 952
= 112 43413
imp 43414 89
all 43415
imp 43416 89
imp 43417 89
imp 43411 43418
imp 43419 89
= 577 43407
imp 43421 89
all 43422
imp 43423 89
+ 43412 127
= 112 43425
imp 43426 89
all 43427
imp 43428 89
imp 43429 89
imp 43424 43430
imp 43431 89
* 6974 112
s 43433
= 1046 43434
imp 43435 89
all 43436
imp 43437 89
* 1 43434
+ 43439 379
= 127 43440
imp 43441 89
all 43442
imp 43443 89
imp 43444 89
imp 43438 43445
imp 43446 89
= 7 43434
imp 43448 89
all 43449
imp 43450 89
+ 43439 5
= 127 43452
imp 43453 89
all 43454
imp 43455 89
imp 43456 89
imp 43451 43457
imp 43458 89
imp 43459 9732
imp 43447 43460
* 5190 127
s 43462
= 169 43463
imp 43464 89
all 43465
imp 43466 89
* 1 43463
+ 43468 17
= 379 43469
imp 43470 89
all 43471
imp 43472 89
imp 43473 89
imp 43467 43474
imp 43475 89
= 7 43463
imp 43477 89
all 43478
imp 43479 89
+ 43468 5
= 379 43481
imp 43482 89
all 43483
imp 43484 89
imp 43485 89
imp 43480 43486
imp 43487 89
imp 43488 104
imp 43476 43489
all 43490
imp 43335 104
imp 4768 43492
all 43493
all 43494
= 534 477
imp 43496 89
all 43497
imp 43498 89
imp 43499 89
imp 475 43500
imp 43501 89
= 534 632
imp 43503 89
all 43504
imp 43505 89
imp 43506 89
imp 631 43507
imp 43508 89
imp 43509 104
imp 43502 43510
all 43511
all 43512
all 43513
spec 645 17 3582
spec 43514 5 43515
spec 43495 576 43516
spec 43491 112 43517
spec 43461 586 43518
mp 43432 43519 3582
= 1046 578
imp 43521 89
all 43522
imp 43523 89
= 4610 844
imp 43525 89
all 43526
imp 43527 89
s 7312
= 7 43529
imp 43530 89
all 43531
imp 43532 89
* 1 43529
+ 43534 5
= 127 43535
imp 43536 89
all 43537
imp 43538 89
imp 43539 89
imp 43533 43540
imp 43541 89
+ 1121 1
= 43543 43434
imp 43544 89
all 43545
imp 43546 89
+ 43439 1120
= 127 43548
imp 43549 89
all 43550
imp 43551 89
imp 43552 89
imp 43547 43553
imp 43554 89
imp 43542 43555
imp 43528 43556
imp 42871 43313
all 43558
spec 43559 127 3582
spec 43557 1 43560
spec 92 576 3582
mp 43524 43561 43562
mp 43226 43563 3582
mp 43420 43520 43564
mp 43206 43404 43565
intro 43566
mp 43209 43250 43567
intro 43568
mp 43249 3582 43569
intro 43570
gen 43571
mp 43228 43242 43572
intro 43573
dne 43574
intro 43575
mp 932 3582 3582
intro 43577
intro 43578
mp 934 3582 43579
intro 43580
dne 43581
mp 932 43576 43582
intro 43583
mp 851 3582 3582
intro 43585
intro 43586
mp 934 3582 43587
intro 43588
dne 43589
mp 851 43584 43590
intro 43591
mp 935 3582 3582
intro 43593
intro 43594
mp 937 3582 43595
intro 43596
dne 43597
mp 935 43592 43598
intro 43599
mp 748 3582 3582
intro 43601
intro 43602
mp 937 3582 43603
intro 43604
dne 43605
mp 748 43600 43606
intro 43607
mp 938 43608 3582
mp 43212 3582 43609
intro 43610
gen 43611
mp 940 3582 43612
intro 43613
dne 43614
mp 43205 3582 43615
intro 43616
gen 43617
mp 943 3582 43618
intro 43619
dne 43620
intro 43621
gen 43622
gen 43623
mp 989 43204 43624
intro 43625
= 5 51
= 17 51
= 577 2806
imp 43629 89
all 43630
imp 43631 89
+ 2811 127
= 112 43633
imp 43634 89
all 43635
imp 43636 89
imp 43637 89
imp 43632 43638
imp 43639 89
= 7 2806
imp 43641 89
all 43642
imp 43643 89
+ 2811 5
= 112 43645
imp 43646 89
all 43647
imp 43648 89
imp 43649 89
imp 43644 43650
imp 43651 89
imp 43652 3632
imp 43640 43653
= 169 3224
imp 43655 89
all 43656
imp 43657 89
+ 3229 17
= 127 43659
imp 43660 89
all 43661
imp 43662 89
imp 43663 89
imp 43658 43664
imp 43665 89
= 7 3224
imp 43667 89
all 43668
imp 43669 89
+ 3229 5
= 127 43671
imp 43672 89
all 43673
imp 43674 89
imp 43675 89
imp 43670 43676
imp 43677 89
imp 43678 104
imp 43666 43679
all 43680
= 527 477
imp 43682 89
all 43683
imp 43684 89
imp 43685 89
imp 475 43686
imp 43687 89
= 527 632
imp 43689 89
all 43690
imp 43691 89
imp 43692 89
imp 631 43693
imp 43694 89
imp 43695 104
imp 43688 43696
all 43697
all 43698
all 43699
spec 645 5 3582
spec 43700 1 43701
spec 643 0 43702
spec 43681 17 43703
spec 43654 51 43704
mp 905 43705 3582
mp 748 43706 3582
intro 43707
mp 905 3582 3582
intro 43709
intro 43710
mp 907 3582 43711
intro 43712
dne 43713
mp 905 43708 43714
intro 43715
mp 775 3582 3582
intro 43717
intro 43718
mp 907 3582 43719
intro 43720
dne 43721
mp 775 43716 43722
intro 43723
mp 908 3582 3582
intro 43725
intro 43726
mp 910 3582 43727
intro 43728
dne 43729
mp 908 43724 43730
intro 43731
mp 910 3582 43603
intro 43733
dne 43734
mp 748 43732 43735
intro 43736
mp 911 43737 3582
mp 43628 3582 43738
intro 43739
gen 43740
mp 913 3582 43741
intro 43742
dne 43743
mp 43627 3582 43744
intro 43745
gen 43746
mp 916 3582 43747
intro 43748
dne 43749
intro 43750
gen 43751
mp 920 43626 43752
intro 43753
imp 204 89
spec 574 1 3582
spec 573 5 43756
mp 43755 43757 3582
mp 186 3582 43758
intro 43759
dne 43760
intro 43761
gen 43762
gen 43763
mp 893 43754 43764
intro 43765
imp 944 89
all 43767
imp 43768 89
imp 888 43769
all 43770
imp 917 89
all 43772
imp 43773 89
ind 888
spec 43772 51 3582
mp 787 43776 3582
intro 43777
mp 43774 43775 43778
imp 42924 89
all 43780
imp 43781 89
spec 43780 58 3582
s 32213
+ 43784 1
= 43785 42875
imp 43786 89
all 43787
imp 43788 89
+ 42880 32213
= 17 43790
imp 43791 89
all 43792
imp 43793 89
imp 43794 89
imp 43789 43795
imp 43796 89
imp 43797 89
imp 42874 43798
imp 43799 89
imp 43800 89
imp 748 43801
imp 43802 89
imp 43803 89
all 43804
imp 43805 89
imp 43806 89
all 43807
imp 43808 89
imp 978 43809
spec 884 5 3582
spec 43810 1 43811
mp 843 43812 3582
mp 882 43783 43813
intro 43814
mp 43782 3582 43815
intro 43816
gen 43817
mp 887 3582 43818
intro 43819
dne 43820
intro 43821
gen 43822
mp 43771 43779 43823
mp 889 43766 43824
intro 43825
s 3835
+ 43827 1
= 43828 42875
imp 43829 89
all 43830
imp 43831 89
+ 42880 3835
= 17 43833
imp 43834 89
all 43835
imp 43836 89
imp 43837 89
imp 43832 43838
imp 43839 89
imp 43840 89
imp 42874 43841
imp 43842 89
imp 43843 89
imp 748 43844
imp 43845 89
imp 43846 89
all 43847
imp 43848 89
imp 43849 89
all 43850
imp 43851 89
* 844 379
s 43853
+ 43854 1
= 43855 42961
imp 43856 89
all 43857
imp 43858 89
+ 42966 43853
= 17 43860
imp 43861 89
all 43862
imp 43863 89
imp 43864 89
imp 43859 43865
imp 43866 89
imp 43867 89
imp 42959 43868
imp 43869 89
imp 43870 89
imp 748 43871
imp 43872 89
imp 43873 89
all 43874
imp 43875 89
imp 43876 89
all 43877
imp 43878 89
= 7 396
imp 43880 89
all 43881
imp 43882 89
* 1 396
+ 43884 5
= 527 43885
imp 43886 89
all 43887
imp 43888 89
imp 43889 89
imp 43883 43890
imp 43891 89
imp 43892 340
imp 42956 43893
all 43894
all 43895
imp 43896 89
imp 43867 43897
imp 43898 89
imp 43899 89
all 43900
imp 43901 89
imp 43902 89
all 43903
imp 543 340
imp 43031 43905
all 43906
all 43907
imp 43908 89
imp 43049 43909
imp 43910 89
imp 43911 89
all 43912
imp 43913 89
imp 43914 89
all 43915
imp 43916 89
= 794 707
imp 43918 89
all 43919
imp 43920 89
imp 43921 89
imp 704 43922
imp 43923 89
imp 43924 340
imp 698 43925
all 43926
all 43927
imp 43928 89
imp 694 43929
imp 43930 89
imp 43931 89
all 43932
imp 43933 89
imp 43934 89
all 43935
imp 43936 89
all 43937
all 43938
spec 730 5 3582
spec 43939 1 43940
spec 728 298 43941
spec 43917 3546 43942
* 1022 527
s 43944
+ 43945 1
= 43946 43036
imp 43947 89
all 43948
imp 43949 89
+ 43041 43944
= 17 43951
imp 43952 89
all 43953
imp 43954 89
imp 43955 89
imp 43950 43956
imp 43957 89
imp 43958 89
imp 43034 43959
imp 43960 89
imp 43961 89
imp 748 43962
imp 43963 89
imp 43964 89
all 43965
imp 43966 89
imp 43967 89
all 43968
imp 43969 89
* 1222 534
s 43971
+ 43972 1
= 43973 37693
imp 43974 89
all 43975
imp 43976 89
+ 37698 43971
= 17 43978
imp 43979 89
all 43980
imp 43981 89
imp 43982 89
imp 43977 43983
imp 43984 89
imp 43985 89
imp 37691 43986
imp 43987 89
imp 43988 89
imp 748 43989
imp 43990 89
imp 43991 89
all 43992
imp 43993 89
imp 43994 89
all 43995
imp 43996 89
= 112 741
imp 43998 89
all 43999
imp 44000 89
imp 44001 89
imp 739 44002
imp 44003 89
= 379 764
imp 44005 89
all 44006
imp 44007 89
imp 44008 89
imp 762 44009
imp 44010 89
imp 43235 44011
imp 43031 44012
all 44013
all 44014
= 112 43951
imp 44016 89
all 44017
imp 44018 89
imp 44019 89
imp 43950 44020
imp 44021 89
imp 44022 89
imp 44015 44023
imp 44024 89
imp 44025 89
imp 44004 44026
imp 44027 89
imp 44028 89
all 44029
imp 44030 89
spec 43995 5 3582
spec 44029 1 3582
= 733 3224
imp 44034 89
all 44035
imp 44036 89
+ 3229 51
= 127 44038
imp 44039 89
all 44040
imp 44041 89
imp 44042 89
imp 44037 44043
imp 44044 89
= 7 6144
imp 44046 89
all 44047
imp 44048 89
+ 6149 5
= 379 44050
imp 44051 89
all 44052
imp 44053 89
imp 44054 89
imp 44049 44055
imp 44056 89
imp 44057 43652
imp 3809 44058
spec 43895 0 3582
spec 44059 51 44060
mp 3780 44061 6964
mp 44045 44062 3582
mp 748 3582 44063
= 5 534
imp 44065 89
* 756 379
s 44067
= 755 44068
imp 44069 89
all 44070
imp 44071 89
* 1 44068
+ 44073 753
= 527 44074
imp 44075 89
all 44076
imp 44077 89
imp 44078 89
imp 44072 44079
imp 44080 89
= 37674 1222
imp 44082 89
all 44083
imp 44084 89
= 37058 1187
imp 44086 89
all 44087
imp 44088 89
* 37057 527
s 44090
= 7 44091
imp 44092 89
all 44093
imp 44094 89
* 1 44091
+ 44096 5
= 534 44097
imp 44098 89
all 44099
imp 44100 89
imp 44101 89
imp 44095 44102
imp 44103 89
* 37057 127
s 44105
= 7 44106
imp 44107 89
all 44108
imp 44109 89
* 1 44106
+ 44111 5
= 379 44112
imp 44113 89
all 44114
imp 44115 89
imp 44116 89
imp 44110 44117
imp 44118 89
imp 44104 44119
imp 44089 44120
imp 714 43892
imp 37688 44122
all 44123
spec 44124 6 3582
spec 44121 58 44125
= 37058 6
imp 44127 89
all 44128
imp 44129 89
imp 4690 44130
spec 175 6 3582
spec 44131 534 44132
mp 1116 44133 3582
mp 44085 44126 44134
= 7 3423
imp 44136 89
all 44137
imp 44138 89
+ 3428 5
= 534 44140
imp 44141 89
all 44142
imp 44143 89
imp 44144 89
imp 44139 44145
imp 44146 89
= 43336 44091
imp 44148 89
all 44149
imp 44150 89
+ 44096 2588
= 534 44152
imp 44153 89
all 44154
imp 44155 89
imp 44156 89
imp 44151 44157
imp 44158 89
imp 44147 44159
imp 4348 44160
* 756 534
s 44162
= 755 44163
imp 44164 89
all 44165
imp 44166 89
* 1 44163
+ 44168 753
= 705 44169
imp 44170 89
all 44171
imp 44172 89
imp 44173 89
imp 44167 44174
imp 44175 89
imp 714 44176
imp 1218 44177
all 44178
spec 44179 5 3582
spec 44161 1 44180
mp 1116 44181 3582
all 44124
imp 1990 804
all 44184
all 44185
= 680 1187
imp 44187 89
all 44188
imp 44189 89
imp 639 44147
imp 44190 44191
imp 44186 44192
* 168 794
s 44194
= 7 44195
imp 44196 89
all 44197
imp 44198 89
* 1 44195
+ 44200 5
= 1036 44201
imp 44202 89
all 44203
imp 44204 89
imp 44205 89
imp 44199 44206
imp 44207 89
imp 44208 714
imp 1811 44209
all 44210
all 44211
imp 43892 714
imp 37688 44213
imp 44212 44214
all 44215
* 168 1036
s 44217
= 7 44218
imp 44219 89
all 44220
imp 44221 89
* 1 44218
+ 44223 5
= 1179 44224
imp 44225 89
all 44226
imp 44227 89
imp 44228 89
imp 44222 44229
imp 44230 89
imp 44231 803
imp 526 44232
all 44233
all 44234
imp 543 803
imp 811 44236
imp 44235 44237
all 44238
all 44239
* 168 1179
s 44241
= 7 44242
imp 44243 89
all 44244
imp 44245 89
* 1 44242
+ 44247 5
= 1084 44248
imp 44249 89
all 44250
imp 44251 89
imp 44252 89
imp 44246 44253
imp 44254 89
= 1036 536
imp 44256 89
all 44257
imp 44258 89
imp 44259 89
imp 533 44260
imp 44261 89
imp 44255 44262
imp 526 44263
all 44264
all 44265
= 705 658
imp 44267 89
all 44268
imp 44269 89
imp 44270 89
imp 656 44271
imp 44272 89
imp 44273 44208
imp 811 44274
imp 44266 44275
all 44276
all 44277
all 44278
* 168 1084
s 44280
= 7 44281
imp 44282 89
all 44283
imp 44284 89
* 1 44281
+ 44286 5
= 1047 44287
imp 44288 89
all 44289
imp 44290 89
imp 44291 89
imp 44285 44292
imp 44293 89
imp 44294 543
imp 526 44295
all 44296
all 44297
imp 818 44231
imp 811 44299
imp 44298 44300
all 44301
all 44302
all 44303
all 44304
= 1076 796
imp 44306 89
all 44307
imp 44308 89
imp 44309 89
imp 793 44310
imp 44311 89
imp 44312 543
imp 526 44313
all 44314
all 44315
= 1084 536
imp 44317 89
all 44318
imp 44319 89
imp 44320 89
imp 533 44321
imp 44322 89
imp 818 44323
imp 811 44324
imp 44316 44325
all 44326
all 44327
all 44328
all 44329
all 44330
spec 827 379 3582
spec 44331 127 44332
spec 44305 112 44333
spec 44279 17 44334
spec 44240 1022 44335
spec 44216 5 44336
spec 44193 1 44337
mp 44183 44338 3582
mp 42956 44339 3582
mp 340 44340 3582
mp 43892 44182 44341
mp 44081 44135 44342
intro 44343
= 25 705
imp 44345 89
all 44346
imp 44347 89
imp 3472 4690
imp 121 44349
spec 210 5 3582
spec 44350 534 44351
= 680 6
imp 44353 89
all 44354
imp 44355 89
imp 44356 121
spec 267 5 3582
spec 44357 534 44358
mp 42956 44359 3582
mp 44348 44352 44360
mp 44066 44361 3582
mp 1116 44344 44362
mp 771 3582 44363
intro 44364
* 6 17
s 44366
+ 44367 1
s 6
* 44369 127
s 44370
= 44368 44371
imp 44372 89
all 44373
imp 44374 89
* 1 44371
+ 44376 44366
= 379 44377
imp 44378 89
all 44379
imp 44380 89
imp 44381 89
imp 44375 44382
imp 44383 89
subst 4785 5 534 3582 4931
+ 1189 1
= 44386 6199
imp 44387 89
all 44388
imp 44389 89
+ 6204 1188
= 379 44391
imp 44392 89
all 44393
imp 44394 89
imp 44395 89
imp 44390 44396
imp 44397 89
= 7 38897
imp 44399 89
all 44400
imp 44401 89
* 1 38897
+ 44403 5
= 127 44404
imp 44405 89
all 44406
imp 44407 89
imp 44408 89
imp 44402 44409
imp 44410 89
= 1023 38897
imp 44412 89
all 44413
imp 44414 89
+ 44403 534
= 127 44416
imp 44417 89
all 44418
imp 44419 89
imp 44420 89
imp 44415 44421
imp 44422 89
= 5449 38923
imp 44424 89
all 44425
imp 44426 89
* 1 38923
+ 44428 705
= 379 44429
imp 44430 89
all 44431
imp 44432 89
imp 44433 89
imp 44427 44434
imp 44435 89
= 7 38923
imp 44437 89
all 44438
imp 44439 89
+ 44428 5
= 379 44441
imp 44442 89
all 44443
imp 44444 89
imp 44445 89
imp 44440 44446
imp 44447 89
imp 44448 4654
imp 44436 44449
= 169 32744
imp 44451 89
all 44452
imp 44453 89
* 1 32744
+ 44455 17
= 527 44456
imp 44457 89
all 44458
imp 44459 89
imp 44460 89
imp 44454 44461
imp 44462 89
= 7 32744
imp 44464 89
all 44465
imp 44466 89
+ 44455 5
= 527 44468
imp 44469 89
all 44470
imp 44471 89
imp 44472 89
imp 44467 44473
imp 44474 89
imp 44475 104
imp 44463 44476
all 44477
imp 44147 104
imp 3436 44479
all 44480
all 44481
= 705 477
imp 44483 89
all 44484
imp 44485 89
imp 44486 89
imp 475 44487
imp 44488 89
= 705 632
imp 44490 89
all 44491
imp 44492 89
imp 44493 89
imp 631 44494
imp 44495 89
imp 44496 104
imp 44489 44497
all 44498
all 44499
all 44500
spec 645 112 3582
spec 44501 17 44502
spec 44482 534 44503
spec 44478 527 44504
spec 44450 1 44505
s 3077
= 1023 44507
imp 44508 89
all 44509
imp 44510 89
* 1 44507
+ 44512 534
= 527 44513
imp 44514 89
all 44515
imp 44516 89
imp 44517 89
imp 44511 44518
imp 44519 89
= 5449 1222
imp 44521 89
all 44522
imp 44523 89
= 5487 1187
imp 44525 89
all 44526
imp 44527 89
s 7697
= 7 44529
imp 44530 89
all 44531
imp 44532 89
* 1 44529
+ 44534 5
= 534 44535
imp 44536 89
all 44537
imp 44538 89
imp 44539 89
imp 44533 44540
imp 44541 89
imp 44542 44448
imp 44528 44543
spec 44124 534 3582
spec 44544 527 44545
spec 92 1022 3582
mp 44524 44546 44547
mp 44520 44548 3582
mp 44423 44506 44549
= 169 440
imp 44551 89
all 44552
imp 44553 89
* 1 440
+ 44555 17
= 379 44556
imp 44557 89
all 44558
imp 44559 89
imp 44560 89
imp 44554 44561
imp 44562 89
subst 44563 5 534 3582 3582
mp 44411 44550 44564
subst 44398 527 1 44565 3582
subst 44384 534 5 44385 44566
mp 771 3582 44567
intro 44568
mp 44066 44365 44569
intro 44570
dne 44571
intro 44572
intro 44573
gen 44574
gen 44575
mp 42959 3582 44576
mp 43867 44577 3582
intro 44578
mp 43870 44064 44579
intro 44580
mp 43873 44033 44581
intro 44582
mp 44031 44032 44583
intro 44584
intro 44585
mp 43896 3582 3582
intro 44587
intro 44588
mp 43898 3582 44589
intro 44590
dne 44591
mp 43896 44586 44592
intro 44593
mp 43867 3582 3582
intro 44595
intro 44596
mp 43898 3582 44597
intro 44598
dne 44599
mp 43867 44594 44600
intro 44601
mp 43899 44602 3582
mp 43997 3582 44603
intro 44604
gen 44605
mp 43901 3582 44606
intro 44607
dne 44608
mp 43970 3582 44609
intro 44610
gen 44611
mp 43904 43943 44612
intro 44613
dne 44614
intro 44615
mp 694 3582 3582
intro 44617
intro 44618
mp 833 3582 44619
intro 44620
dne 44621
mp 694 44616 44622
intro 44623
mp 831 3582 3582
intro 44625
intro 44626
mp 833 3582 44627
intro 44628
dne 44629
mp 831 44624 44630
intro 44631
mp 834 3582 3582
intro 44633
intro 44634
mp 836 3582 44635
intro 44636
dne 44637
mp 834 44632 44638
intro 44639
mp 836 3582 43603
intro 44641
dne 44642
mp 748 44640 44643
intro 44644
mp 837 44645 3582
mp 43879 3582 44646
intro 44647
gen 44648
mp 839 3582 44649
intro 44650
dne 44651
mp 43852 3582 44652
intro 44653
gen 44654
mp 842 3582 44655
intro 44656
dne 44657
intro 44658
gen 44659
gen 44660
mp 885 43826 44661
intro 44662
* 298 534
s 44664
= 7 44665
imp 44666 89
all 44667
imp 44668 89
* 1 44665
+ 44670 5
= 705 44671
imp 44672 89
all 44673
imp 44674 89
imp 44675 89
imp 44669 44676
imp 44677 89
imp 44678 89
all 44679
imp 803 89
all 44681
imp 44682 89
= 1036 333
imp 44684 89
all 44685
imp 44686 89
imp 44687 89
imp 322 44688
imp 44689 89
imp 44690 89
all 44691
imp 44692 89
all 44693
spec 350 527 3582
spec 44694 379 44695
spec 44683 5 44696
= 169 44665
imp 44698 89
all 44699
imp 44700 89
+ 44670 17
= 705 44702
imp 44703 89
all 44704
imp 44705 89
imp 44706 89
imp 44701 44707
imp 44708 89
* 576 705
s 44710
= 7 44711
imp 44712 89
all 44713
imp 44714 89
* 1 44711
+ 44716 5
= 794 44717
imp 44718 89
all 44719
imp 44720 89
imp 44721 89
imp 44715 44722
imp 44723 89
* 576 527
s 44725
= 169 44726
imp 44727 89
all 44728
imp 44729 89
* 1 44726
+ 44731 17
= 534 44732
imp 44733 89
all 44734
imp 44735 89
imp 44736 89
imp 44730 44737
imp 44738 89
= 7 44726
imp 44740 89
all 44741
imp 44742 89
+ 44731 5
= 534 44744
imp 44745 89
all 44746
imp 44747 89
imp 44748 89
imp 44743 44749
imp 44750 89
imp 44751 104
imp 44739 44752
= 169 2857
imp 44754 89
all 44755
imp 44756 89
+ 2862 17
= 705 44758
imp 44759 89
all 44760
imp 44761 89
imp 44762 89
imp 44757 44763
imp 44764 89
imp 2870 104
imp 44765 44766
all 44767
spec 4887 17 4908
spec 44768 1 44769
spec 44753 5 44770
imp 44724 44751
imp 1805 44772
imp 698 44209
all 44774
spec 44775 17 3582
spec 44773 1 44776
mp 1984 44777 3582
mp 44678 44778 3582
mp 43335 44771 44779
mp 4768 44780 3582
subst 44724 1 5 44781 3582
mp 44709 3582 44782
intro 44783
gen 44784
mp 44680 44697 44785
intro 44786
dne 44787
intro 44788
intro 44789
intro 44790
gen 44791
gen 44792
gen 44793
gen 44794
gen 44795
gen 44796
gen 44797
mp 828 44663 44798
intro 44799
= 51 741
imp 44801 89
all 44802
imp 44803 89
imp 44804 89
imp 739 44805
imp 44806 89
= 51 333
imp 44808 89
all 44809
imp 44810 89
imp 44811 89
imp 322 44812
imp 44813 89
= 51 764
imp 44815 89
all 44816
imp 44817 89
imp 44818 89
imp 762 44819
imp 44820 89
imp 44814 44821
imp 752 44822
all 44823
all 44824
imp 44807 89
imp 44825 44826
imp 44827 89
imp 44828 89
imp 44807 44829
imp 44830 89
imp 44831 89
all 44832
imp 44833 89
spec 785 51 3582
s 4933
= 733 44836
imp 44837 89
all 44838
imp 44839 89
* 1 44836
+ 44841 51
= 51 44842
imp 44843 89
all 44844
imp 44845 89
imp 44846 89
imp 44840 44847
imp 44848 89
* 168 51
s 44850
= 7 44851
imp 44852 89
all 44853
imp 44854 89
* 1 44851
+ 44856 5
= 51 44857
imp 44858 89
all 44859
imp 44860 89
imp 44861 89
imp 44855 44862
imp 44863 89
* 756 51
s 44865
= 755 44866
imp 44867 89
all 44868
imp 44869 89
* 1 44866
+ 44871 753
= 51 44872
imp 44873 89
all 44874
imp 44875 89
imp 44876 89
imp 44870 44877
imp 44878 89
imp 44864 44879
imp 752 44880
all 44881
all 44882
imp 44849 89
imp 44883 44884
imp 44885 89
imp 44886 89
imp 44849 44887
imp 44888 89
spec 44832 51 3582
+ 732 0
= 44891 44836
spec 44838 0 3582
= 44891 1
= 1 44836
= 44836 1
= 44836 193
refl 44836
law 44898
subst 44897 4933 51 5010 44899
subst 44896 732 7070 7208 44900
subst 44895 44836 7070 44901 44899
+ 7070 0
add0 7070
law 44904
= 44891 4128
refl 44891
law 44907
subst 44906 732 7070 7208 44908
subst 44894 44903 7070 44905 44909
subst 44894 7070 44836 44902 44910
mp 44892 44893 44911
intro 44912
mp 44840 3582 44913
* 0 44836
+ 44915 51
= 51 44916
spec 44844 0 3582
= 1 44916
= 44916 1
+ 0 51
spec 3 51 3582
= 44916 12282
= 44915 1
* 0 7070
spec 49 7070 3582
= 44915 48
refl 44915
law 44928
subst 44927 44836 7070 44901 44929
subst 44924 44925 0 44926 44930
refl 44916
law 44932
subst 44923 44915 0 44931 44933
subst 44920 44921 51 44922 44934
subst 44919 44916 51 44935 44933
mp 44917 44918 44936
intro 44937
mp 44846 44914 44938
intro 44939
mp 44849 3582 44940
imp 97 4690
imp 41948 44942
spec 41801 0 41802
spec 44943 5 44944
mp 752 44945 3582
spec 97 5 3582
mp 41915 44946 44947
mp 38531 41796 44948
intro 44949
dne 44950
intro 44951
intro 44952
gen 44953
gen 44954
mp 44883 3582 44955
mp 44849 44956 44940
intro 44957
mp 44886 44941 44958
intro 44959
mp 44889 44890 44960
intro 44961
mp 44834 44835 44962
intro 44963
mp 787 44800 44964
intro 44965
imp 378 283
imp 244 44967
all 44968
+ 379 17
+ 44970 1
= 44971 5
imp 44972 89
all 44973
imp 44974 89
imp 44975 89
imp 44969 44976
imp 44977 89
imp 44978 89
imp 244 44979
imp 44980 89
imp 44981 89
all 44982
+ 1312 1
= 44984 5
imp 44985 89
all 44986
imp 44987 89
imp 44988 89
imp 286 44989
imp 44990 89
imp 44991 89
imp 244 44992
imp 44993 89
imp 44994 89
all 44995
imp 44996 89
spec 296 113 3582
spec 44997 5 44998
imp 803 340
imp 948 45000
all 45001
all 45002
imp 45003 89
imp 1004 45004
imp 45005 89
imp 45006 89
all 45007
imp 45008 89
imp 45009 89
all 45010
imp 45011 89
imp 714 665
imp 698 45013
all 45014
all 45015
imp 45016 89
all 45017
imp 32178 283
imp 244 45019
all 45020
imp 803 665
imp 948 45022
all 45023
all 45024
imp 45025 89
all 45026
imp 45027 89
imp 4533 45028
imp 45021 45029
imp 244 45030
imp 44208 665
imp 526 45032
all 45033
all 45034
imp 45035 89
all 45036
imp 45037 89
imp 42164 45038
imp 286 45039
imp 244 45040
all 45041
= 1179 536
imp 45043 89
all 45044
imp 45045 89
imp 45046 89
imp 533 45047
imp 45048 89
imp 45049 665
imp 526 45050
all 45051
all 45052
imp 45053 89
all 45054
imp 45055 89
imp 43381 45056
imp 286 45057
imp 244 45058
all 45059
all 45060
spec 678 127 3582
spec 45061 112 45062
spec 45042 17 45063
spec 45031 1 45064
mp 244 45065 3582
mp 44969 45066 3582
= 2820 44970
imp 45068 89
all 45069
imp 45070 89
= 1030 1312
imp 45072 89
all 45073
imp 45074 89
imp 44988 4533
imp 45075 45076
= 7039 17
imp 45078 89
all 45079
imp 45080 89
imp 108 42164
imp 45081 45082
all 45083
spec 125 127 3582
spec 45084 8424 45085
spec 45077 1 45086
= 8424 8424
spec 45069 5 3582
refl 8424
law 45090
mp 45088 45089 45091
intro 45092
mp 45071 45087 45093
mp 44975 45094 3582
mp 6769 45067 45095
imp 44208 340
imp 1116 45097
all 45098
all 45099
imp 45100 89
imp 38584 45101
imp 45102 89
imp 45103 89
all 45104
imp 45105 89
imp 45106 89
all 45107
imp 45108 89
= 577 43784
imp 45110 89
all 45111
imp 45112 89
* 1 43784
+ 45114 127
= 5 45115
imp 45116 89
all 45117
imp 45118 89
imp 45119 89
imp 45113 45120
imp 45121 89
= 127 43885
imp 45123 89
all 45124
imp 45125 89
imp 45126 89
imp 43883 45127
imp 45128 89
= 112 43885
imp 45130 89
all 45131
imp 45132 89
imp 45133 89
imp 43883 45134
imp 45135 89
imp 45129 45136
imp 948 45137
all 45138
all 45139
imp 45140 89
imp 45122 45141
imp 45142 89
imp 45143 89
all 45144
imp 32178 431
imp 244 45146
all 45147
imp 4537 512
imp 244 45149
all 45150
s 32216
= 169 45152
imp 45153 89
all 45154
imp 45155 89
* 1 45152
+ 45157 17
= 5 45158
imp 45159 89
all 45160
imp 45161 89
imp 45162 89
imp 45156 45163
imp 45164 89
= 379 536
imp 45166 89
all 45167
imp 45168 89
imp 45169 89
imp 533 45170
imp 45171 89
imp 45172 550
imp 1116 45173
all 45174
all 45175
imp 45176 89
imp 45165 45177
imp 45178 89
imp 45179 89
all 45180
imp 45181 89
imp 279 45182
imp 45151 45183
imp 508 45184
imp 279 383
imp 244 45186
all 45187
= 5 4761
imp 45189 89
all 45190
imp 45191 89
imp 45192 89
imp 4759 45193
imp 45194 89
= 527 707
imp 45196 89
all 45197
imp 45198 89
imp 45199 89
imp 704 45200
imp 45201 89
= 112 707
imp 45203 89
all 45204
imp 45205 89
imp 45206 89
imp 704 45207
imp 45208 89
imp 45202 45209
imp 526 45210
all 45211
all 45212
imp 45213 89
imp 45195 45214
imp 45215 89
imp 45216 89
all 45217
imp 45218 89
imp 378 45219
imp 45188 45220
imp 374 45221
all 45222
spec 566 1 3582
spec 565 5 45224
spec 45223 112 45225
spec 45185 17 45226
mp 240 45227 3582
mp 45148 45228 3582
= 44984 17
imp 45230 89
all 45231
imp 45232 89
= 113 1312
imp 45234 89
all 45235
imp 45236 89
= 128 33436
imp 45238 89
all 45239
imp 45240 89
+ 33436 1
= 45242 5
imp 45243 89
all 45244
imp 45245 89
imp 45246 650
imp 45241 45247
spec 6772 44970 6773
spec 45248 5 45249
= 26750 44970
spec 45235 379 3582
spec 34756 379 34757
mp 45251 45252 45253
intro 45254
mp 45237 45250 45255
mp 45233 45256 3582
mp 117 45229 45257
= 4610 1462
imp 45259 89
all 45260
imp 45261 89
+ 1467 527
= 17 45263
imp 45264 89
all 45265
imp 45266 89
imp 45267 89
imp 45262 45268
imp 45269 89
imp 44231 340
imp 1457 45271
all 45272
all 45273
imp 45274 89
imp 45270 45275
imp 45276 89
imp 45277 89
all 45278
imp 45279 89
imp 45280 89
all 45281
imp 45282 89
spec 45281 1 3582
imp 803 45136
imp 948 45285
all 45286
all 45287
imp 45288 89
imp 45122 45289
imp 45290 89
spec 45104 17 3582
mp 45122 3582 3582
= 379 44140
imp 45294 89
all 45295
imp 45296 89
imp 45297 89
imp 44139 45298
imp 45299 89
= 127 44140
imp 45301 89
all 45302
imp 45303 89
imp 45304 89
imp 44139 45305
imp 45306 89
imp 45300 45307
imp 4321 45308
= 379 707
imp 45310 89
all 45311
imp 45312 89
imp 45313 89
imp 704 45314
imp 45315 89
imp 45202 45316
imp 1457 45317
all 45318
spec 45319 5 3582
spec 45309 1 45320
mp 948 45321 3582
imp 9790 45300
imp 4321 45323
imp 44231 45202
imp 1457 45325
all 45326
spec 45327 5 3582
spec 45324 1 45328
mp 948 45329 3582
mp 803 45330 3582
mp 45129 45322 45331
intro 45332
intro 45333
gen 45334
gen 45335
mp 45288 45293 45336
intro 45337
mp 45291 45292 45338
intro 45339
mp 45106 45284 45340
intro 45341
intro 45342
mp 45140 3582 3582
intro 45344
intro 45345
mp 45142 3582 45346
intro 45347
dne 45348
mp 45140 45343 45349
intro 45350
intro 45293
intro 45352
mp 45142 3582 45353
intro 45354
dne 45355
mp 45122 45351 45356
intro 45357
mp 45143 45358 3582
mp 45283 3582 45359
intro 45360
gen 45361
mp 45145 45258 45362
intro 45363
dne 45364
mp 45109 3582 45365
intro 45366
gen 45367
mp 45018 45096 45368
intro 45369
dne 45370
intro 45371
mp 44975 3582 3582
intro 45373
intro 45374
mp 44977 3582 45375
intro 45376
dne 45377
mp 44975 45372 45378
intro 45379
mp 44969 3582 3582
intro 45381
intro 45382
mp 44977 3582 45383
intro 45384
dne 45385
mp 44969 45380 45386
intro 45387
mp 44978 3582 3582
intro 45389
intro 45390
mp 44980 3582 45391
intro 45392
dne 45393
mp 44978 45388 45394
intro 45395
mp 244 3582 3582
intro 45397
intro 45398
mp 44980 3582 45399
intro 45400
dne 45401
mp 244 45396 45402
intro 45403
mp 44981 45404 3582
mp 45012 3582 45405
intro 45406
gen 45407
mp 44983 44999 45408
intro 45409
dne 45410
gen 45411
gen 45412
gen 45413
gen 45414
mp 731 44966 45415
intro 45416
= 169 127
imp 45418 89
all 45419
imp 45420 89
imp 714 45136
imp 45421 45422
all 45423
all 45424
imp 45425 89
all 45426
imp 45427 89
imp 279 45428
all 45429
spec 45429 5 3582
spec 92 5 3582
mp 38536 45431 45432
intro 45433
= 169 576
imp 45435 89
all 45436
imp 45437 89
imp 45438 45422
all 45439
all 45440
imp 45441 89
all 45442
imp 45443 89
imp 438 45444
imp 45429 45445
all 45446
imp 752 666
all 45448
all 45449
imp 45450 89
all 45451
imp 45452 89
imp 41915 45453
ind 45429
= 0 333
imp 45456 89
all 45457
imp 45458 89
imp 45459 89
imp 322 45460
imp 45461 89
imp 43892 45462
imp 752 45463
all 45464
all 45465
spec 45451 0 3582
mp 45466 45467 44955
intro 45468
intro 45469
mp 45454 45455 45470
mp 279 3582 3582
= 169 578
imp 45473 89
all 45474
imp 45475 89
imp 803 550
imp 45476 45477
all 45478
all 45479
imp 45480 89
all 45481
imp 45482 89
imp 44147 89
all 45484
imp 714 89
all 45486
imp 45487 89
= 794 333
imp 45489 89
all 45490
imp 45491 89
imp 45492 89
imp 322 45493
imp 45494 89
imp 45495 89
all 45496
imp 45497 89
all 45498
spec 350 379 3582
spec 45499 127 45500
spec 45488 5 45501
imp 44208 45209
imp 848 45503
all 45504
all 45505
imp 45506 89
all 45507
imp 45508 89
* 576 379
s 45510
= 169 45511
imp 45512 89
all 45513
imp 45514 89
* 1 45511
+ 45516 17
= 5 45517
imp 45518 89
all 45519
imp 45520 89
imp 45521 89
imp 45515 45522
imp 45523 89
imp 45316 45209
imp 698 45525
all 45526
all 45527
imp 45528 89
imp 45524 45529
imp 45530 89
imp 45531 89
all 45532
= 59 527
imp 45534 89
all 45535
imp 45536 89
imp 32178 45537
imp 244 45538
all 45539
* 578 527
s 45541
= 169 45542
imp 45543 89
all 45544
imp 45545 89
* 1 45542
+ 45547 17
= 5 45548
imp 45549 89
all 45550
imp 45551 89
imp 45552 89
imp 45546 45553
imp 45554 89
= 527 796
imp 45556 89
all 45557
imp 45558 89
imp 45559 89
imp 793 45560
imp 45561 89
= 112 796
imp 45563 89
all 45564
imp 45565 89
imp 45566 89
imp 793 45567
imp 45568 89
imp 45562 45569
imp 948 45570
all 45571
all 45572
imp 45573 89
imp 45555 45574
imp 45575 89
imp 45576 89
all 45577
imp 45578 89
imp 32178 45579
imp 45540 45580
imp 3961 45581
= 59 534
imp 45583 89
all 45584
imp 45585 89
imp 279 45586
imp 244 45587
all 45588
= 5 44702
imp 45590 89
all 45591
imp 45592 89
imp 45593 89
imp 44701 45594
imp 45595 89
= 534 44201
imp 45597 89
all 45598
imp 45599 89
imp 45600 89
imp 44199 45601
imp 45602 89
= 112 44201
imp 45604 89
all 45605
imp 45606 89
imp 45607 89
imp 44199 45608
imp 45609 89
imp 45603 45610
imp 526 45611
all 45612
all 45613
imp 45614 89
imp 45596 45615
imp 45616 89
imp 45617 89
all 45618
imp 45619 89
imp 4537 45620
imp 45589 45621
imp 3999 45622
all 45623
= 705 536
imp 45625 89
all 45626
imp 45627 89
imp 45628 89
imp 533 45629
imp 45630 89
imp 45631 550
imp 526 45632
all 45633
all 45634
imp 45635 89
imp 522 45636
imp 45637 89
imp 45638 89
all 45639
imp 45640 89
imp 279 45641
imp 515 45642
imp 508 45643
all 45644
all 45645
spec 566 5 3582
spec 45646 112 45647
spec 45624 17 45648
spec 45582 1 45649
mp 374 45650 3582
= 8 534
imp 45652 89
all 45653
imp 45654 89
imp 45655 45537
imp 244 45656
spec 45657 1 3582
mp 244 45658 3582
imp 6769 108
imp 37293 45660
spec 125 1 3582
spec 124 112 45662
spec 45661 379 45663
mp 378 45664 3582
mp 5027 45665 3582
mp 4537 45659 45666
intro 45667
intro 45668
gen 45669
mp 386 45651 45670
= 7039 127
imp 45672 89
all 45673
imp 45674 89
imp 43381 108
imp 44348 45676
spec 124 527 45662
spec 45677 112 45678
= 7 5029
imp 45680 89
all 45681
imp 45682 89
+ 5034 5
= 705 45684
imp 45685 89
all 45686
imp 45687 89
imp 45688 89
imp 45683 45689
imp 45690 89
= 8 705
imp 45692 89
all 45693
imp 45694 89
imp 45691 45695
imp 803 5738
all 45697
= 8 1036
imp 45699 89
all 45700
imp 45701 89
imp 44690 45702
all 45703
all 45704
spec 571 527 3582
spec 45705 379 45706
spec 45698 17 45707
spec 45696 1 45708
mp 44147 45709 3582
mp 45655 45679 45710
mp 45675 45711 3582
mp 378 45671 45712
imp 44231 45569
imp 42871 45714
all 45715
all 45716
imp 45717 89
all 45718
imp 45719 89
spec 45718 1 3582
= 5 379
imp 45722 89
= 680 534
imp 45724 89
all 45725
imp 45726 89
= 527 4876
imp 45728 89
all 45729
imp 45730 89
imp 45731 89
imp 4875 45732
imp 45733 89
= 127 4876
imp 45735 89
all 45736
imp 45737 89
imp 45738 89
imp 4875 45739
imp 45740 89
imp 45734 45741
imp 45727 45742
= 379 44201
imp 45744 89
all 45745
imp 45746 89
imp 45747 89
imp 44199 45748
imp 45749 89
imp 45603 45750
imp 1116 45751
all 45752
spec 45753 5 3582
spec 45743 1 45754
mp 698 45755 3582
* 298 1036
s 45757
= 7 45758
imp 45759 89
all 45760
imp 45761 89
* 1 45758
+ 45763 5
= 1179 45764
imp 45765 89
all 45766
imp 45767 89
imp 45768 89
imp 45762 45769
imp 45770 89
imp 45771 45734
imp 45727 45772
imp 44255 45603
imp 1116 45774
all 45775
spec 45776 5 3582
spec 45773 1 45777
mp 698 45778 3582
mp 44208 45779 3582
mp 45316 45756 45780
intro 45781
spec 44350 379 44351
spec 44357 379 44358
mp 848 45784 3582
mp 34591 45783 45785
mp 45723 45786 3582
mp 698 45782 45787
mp 45209 3582 45788
intro 45789
* 6 705
s 45791
= 169 45792
imp 45793 89
all 45794
imp 45795 89
* 1 45792
+ 45797 17
= 127 45798
imp 45799 89
all 45800
imp 45801 89
imp 45802 89
imp 45796 45803
imp 45804 89
subst 4785 5 379 3582 4931
* 844 794
s 45807
= 7 45808
imp 45809 89
all 45810
imp 45811 89
* 1 45808
+ 45813 5
= 1036 45814
imp 45815 89
all 45816
imp 45817 89
imp 45818 89
imp 45812 45819
imp 45820 89
* 1022 705
s 45822
= 7 45823
imp 45824 89
all 45825
imp 45826 89
* 1 45823
+ 45828 5
= 127 45829
imp 45830 89
all 45831
imp 45832 89
imp 45833 89
imp 45827 45834
imp 45835 89
= 577 45808
imp 45837 89
all 45838
imp 45839 89
+ 45813 127
= 1036 45841
imp 45842 89
all 45843
imp 45844 89
imp 45845 89
imp 45840 45846
imp 45847 89
* 1022 1036
s 45849
= 1046 45850
imp 45851 89
all 45852
imp 45853 89
* 1 45850
+ 45855 379
= 1179 45856
imp 45857 89
all 45858
imp 45859 89
imp 45860 89
imp 45854 45861
imp 45862 89
= 7 45850
imp 45864 89
all 45865
imp 45866 89
+ 45855 5
= 1179 45868
imp 45869 89
all 45870
imp 45871 89
imp 45872 89
imp 45867 45873
imp 45874 89
imp 45875 9732
imp 45863 45876
* 1222 1179
s 45878
= 169 45879
imp 45880 89
all 45881
imp 45882 89
* 1 45879
+ 45884 17
= 1084 45885
imp 45886 89
all 45887
imp 45888 89
imp 45889 89
imp 45883 45890
imp 45891 89
= 7 45879
imp 45893 89
all 45894
imp 45895 89
+ 45884 5
= 1084 45897
imp 45898 89
all 45899
imp 45900 89
imp 45901 89
imp 45896 45902
imp 45903 89
imp 45904 104
imp 45892 45905
all 45906
spec 5403 379 5424
spec 45907 112 45908
spec 45877 1 45909
mp 45848 45910 3582
mp 45821 45911 3582
subst 45836 112 1 45912 3582
intro 45913
= 169 5429
imp 45915 89
all 45916
imp 45917 89
+ 5434 17
= 1179 45919
imp 45920 89
all 45921
imp 45922 89
imp 45923 89
imp 45918 45924
imp 45925 89
subst 5281 379 5 45806 5283
subst 45926 5 379 45927 3582
mp 45821 45914 45928
subst 45805 379 5 45806 45929
mp 45209 3582 45930
intro 45931
mp 45723 45790 45932
intro 45933
dne 45934
intro 45935
intro 45936
gen 45937
gen 45938
mp 45506 45721 45939
intro 45940
intro 45941
mp 45528 3582 3582
intro 45943
intro 45944
mp 45530 3582 45945
intro 45946
dne 45947
mp 45528 45942 45948
intro 45949
mp 45524 3582 3582
intro 45951
intro 45952
mp 45530 3582 45953
intro 45954
dne 45955
mp 45524 45950 45956
intro 45957
mp 45531 45958 3582
mp 45720 3582 45959
intro 45960
gen 45961
mp 45533 45713 45962
intro 45963
dne 45964
mp 45509 3582 45965
intro 45966
gen 45967
mp 45485 45502 45968
intro 45969
dne 45970
mp 45483 3582 45971
intro 45972
gen 45973
mp 45427 45472 45974
intro 45975
dne 45976
intro 45977
= 25 168
imp 45979 89
all 45980
imp 45981 89
imp 186 108
imp 45982 45983
spec 124 193 45662
spec 45984 17 45985
spec 102 1 3582
mp 102 45986 45987
mp 438 45988 3582
mp 279 45978 45989
intro 45990
intro 45991
gen 45992
mp 45447 45471 45993
mp 45430 45434 45994
intro 45995
intro 45996
intro 45997
gen 45998
gen 45999
gen 46000
gen 46001
mp 679 45417 46002
intro 46003
+ 485 5
= 46005 379
imp 46006 89
all 46007
imp 46008 89
imp 46009 89
imp 631 46010
imp 46011 89
+ 485 17
= 46013 379
imp 46014 89
all 46015
imp 46016 89
imp 46017 89
imp 475 46018
imp 46019 89
= 680 45511
imp 46021 89
all 46022
imp 46023 89
* 45511 1
+ 46025 112
= 46026 527
imp 46027 89
all 46028
imp 46029 89
imp 46030 89
imp 46024 46031
imp 46032 89
= 7 45511
imp 46034 89
all 46035
imp 46036 89
+ 46025 5
= 46038 527
imp 46039 89
all 46040
imp 46041 89
imp 46042 89
imp 46037 46043
imp 46044 89
imp 46045 3471
imp 46033 46046
* 45542 1
+ 46048 17
= 46049 534
imp 46050 89
all 46051
imp 46052 89
imp 46053 89
imp 45546 46054
imp 46055 89
= 7 45542
imp 46057 89
all 46058
imp 46059 89
+ 46048 5
= 46061 534
imp 46062 89
all 46063
imp 46064 89
imp 46065 89
imp 46060 46066
imp 46067 89
imp 46068 104
imp 46056 46069
all 46070
= 602 705
imp 46072 89
all 46073
imp 46074 89
imp 46075 89
imp 601 46076
imp 46077 89
= 304 705
imp 46079 89
all 46080
imp 46081 89
imp 46082 89
imp 302 46083
imp 46084 89
imp 46085 104
imp 46078 46086
all 46087
all 46088
spec 621 127 3582
spec 46089 317 46090
spec 46071 5 46091
spec 46047 1 46092
+ 45516 5
= 527 46094
imp 46095 89
all 46096
imp 46097 89
imp 46098 89
imp 46037 46099
imp 46100 89
imp 46101 46045
* 529 1
+ 46103 5
= 46104 534
imp 46105 89
all 46106
imp 46107 89
imp 46108 89
imp 533 46109
imp 46110 89
imp 543 46111
all 46112
= 705 333
imp 46114 89
all 46115
imp 46116 89
imp 46117 89
imp 322 46118
imp 46119 89
= 324 705
imp 46121 89
all 46122
imp 46123 89
imp 46124 89
imp 322 46125
imp 46126 89
imp 46120 46127
all 46128
all 46129
spec 626 127 3582
spec 46130 112 46131
spec 46113 17 46132
spec 46102 5 46133
mp 484 46134 3582
mp 46020 46093 46135
spec 46102 1 46133
mp 639 46137 3582
mp 46012 46136 46138
intro 46139
intro 46140
gen 46141
gen 46142
gen 46143
gen 46144
gen 46145
mp 646 46004 46146
intro 46147
mp 322 3582 3582
intro 46149
intro 46150
mp 339 3582 46151
intro 46152
dne 46153
mp 322 3582 46154
mp 337 3582 3582
intro 46156
intro 46157
mp 339 3582 46158
intro 46159
dne 46160
spec 46015 1 3582
* 443 5
+ 46163 17
= 46164 1
subst 4656 127 333 3582 4658
= 46164 42
= 485 476
spec 66 318 3582
spec 46168 1 46169
refl 324
law 46171
subst 46167 323 332 46170 46172
subst 46165 333 127 46166 46173
mp 325 46162 46174
intro 46175
mp 46017 3582 46176
intro 46177
gen 46178
mp 336 46161 46179
intro 46180
dne 46181
mp 328 46155 46182
intro 46183
intro 46184
gen 46185
gen 46186
gen 46187
gen 46188
mp 627 46148 46189
intro 46190
imp 588 89
all 46192
+ 583 17
= 584 46194
= 4644 34755
imp 46196 4293
spec 4649 17 4650
spec 46197 583 46198
+ 3633 127
= 46200 1
+ 3765 112
+ 3633 112
= 46202 46203
imp 279 3471
imp 121 46205
spec 214 5 3582
spec 46206 1 46207
= 680 578
imp 46209 89
all 46210
imp 46211 89
+ 952 112
= 46213 527
+ 3765 127
= 46215 527
imp 46216 204
imp 46214 46217
imp 37528 46218
+ 1120 127
= 46220 534
+ 3770 379
= 46222 534
imp 46223 204
imp 46221 46224
imp 37617 46225
all 46226
= 4610 1222
imp 46228 89
all 46229
imp 46230 89
+ 1461 379
= 46232 705
+ 3799 17
= 46234 705
imp 46235 204
imp 46233 46236
imp 46231 46237
all 46238
all 46239
+ 1223 112
= 46241 794
* 1222 1
+ 46243 17
= 46244 794
imp 46245 204
imp 46242 46246
imp 38093 46247
all 46248
all 46249
all 46250
all 4578
spec 596 379 3582
spec 46252 127 46253
spec 46251 17 46254
spec 46240 112 46255
spec 46227 1 46256
spec 46219 5 46257
mp 46212 46258 3582
mp 588 46259 3582
mp 585 46260 3582
mp 108 46208 46261
= 46200 527
= 46202 527
imp 46264 279
imp 46263 46265
imp 36425 46266
+ 1120 379
= 46268 534
+ 3770 127
= 46270 534
imp 46271 204
imp 46269 46272
imp 36484 46273
all 46274
+ 1461 527
= 46276 705
imp 46277 46236
imp 37991 46278
all 46279
all 46280
spec 46251 112 46254
spec 46281 17 46282
spec 46275 5 46283
spec 46267 1 46284
mp 582 46285 3582
mp 585 46286 3582
mp 588 46287 3582
mp 204 46262 46288
subst 4785 5 1 46289 4931
subst 4448 1 5 46290 4457
refl 46194
law 46292
subst 46204 5 1 46291 46293
= 1 46213
refl 587
law 46296
subst 46295 587 379 3582 46297
subst 24524 587 46194 46294 46298
subst 46201 379 46194 46299 3582
mp 46195 46199 46300
mp 4273 3582 46301
intro 46302
gen 46303
mp 46193 3582 46304
intro 46305
dne 46306
mp 37 3582 46307
intro 46308
gen 46309
mp 605 3582 46310
intro 46311
dne 46312
intro 46313
mp 613 3582 3582
intro 46315
intro 46316
mp 615 3582 46317
intro 46318
dne 46319
mp 613 46314 46320
intro 46321
mp 302 3582 3582
intro 46323
intro 46324
mp 615 3582 46325
intro 46326
dne 46327
mp 302 46322 46328
intro 46329
mp 616 46330 3582
intro 46331
mp 606 3582 3582
intro 46333
intro 46334
mp 608 3582 46335
intro 46336
dne 46337
mp 606 46332 46338
intro 46339
mp 601 3582 3582
intro 46341
intro 46342
mp 608 3582 46343
intro 46344
dne 46345
mp 601 46340 46346
intro 46347
mp 609 46348 3582
intro 46349
intro 46350
gen 46351
gen 46352
gen 46353
gen 46354
mp 622 46191 46355
intro 46356
s 46200
+ 46358 1
= 46359 46200
imp 46360 89
all 46361
imp 46362 89
spec 181 584 3582
+ 46213 1
= 46365 46200
imp 46366 89
all 46367
imp 46368 89
= 46359 46213
imp 46370 89
all 46371
imp 46372 89
+ 7312 379
s 46374
+ 46375 1
+ 39500 127
= 46376 46377
imp 46378 89
all 46379
imp 46380 89
+ 46377 1
= 46382 5
imp 46383 89
all 46384
imp 46385 89
= 46376 5
imp 46387 89
all 46388
imp 46389 89
imp 46386 46390
imp 46381 46391
+ 7330 527
s 46393
+ 46394 1
= 46395 17
imp 46396 89
all 46397
imp 46398 89
= 46395 5
imp 46400 89
all 46401
imp 46402 89
imp 108 46403
imp 46399 46404
all 46405
s 584
spec 125 46407 3582
spec 46406 587 46408
spec 46392 584 46409
+ 3633 578
+ 46411 1
= 46412 46213
imp 46413 89
all 46414
imp 46415 89
= 46359 46411
imp 46417 89
all 46418
imp 46419 89
+ 7312 844
= 46376 46421
imp 46422 89
all 46423
imp 46424 89
+ 46421 1
= 46426 5
imp 46427 89
all 46428
imp 46429 89
imp 46430 46390
imp 46425 46431
+ 583 576
spec 46406 46433 46408
spec 46432 587 46434
+ 3633 576
+ 46436 1
= 46437 46411
imp 46438 89
all 46439
imp 46440 89
= 46359 46436
imp 46442 89
all 46443
imp 46444 89
+ 7312 578
= 46376 46446
imp 46447 89
all 46448
imp 46449 89
+ 46446 1
= 46451 5
imp 46452 89
all 46453
imp 46454 89
imp 46455 46390
imp 46450 46456
+ 583 298
spec 46406 46458 46408
spec 46457 46433 46459
= 46407 46458
= 46358 1
imp 46462 46390
spec 110 46407 3582
spec 46463 46458 46464
= 1 46436
addS 583 112
law 46467
refl 46458
law 46469
subst 46466 46458 46407 46468 46470
mp 46461 46465 46471
mp 46445 46460 46472
= 3753 3633
imp 46474 89
all 46475
imp 46476 89
+ 7312 1
= 46478 7312
imp 46479 89
all 46480
imp 46481 89
+ 7312 5
= 46451 46483
imp 46484 89
all 46485
imp 46486 89
imp 4718 46487
imp 46482 46488
+ 7330 1
= 46490 7330
imp 46491 89
all 46492
imp 46493 89
+ 7330 17
+ 46495 1
+ 7330 5
= 46496 46497
imp 46498 89
all 46499
imp 46500 89
imp 108 46501
imp 46494 46502
all 46503
+ 3077 1
= 46505 112
imp 46506 89
all 46507
imp 46508 89
+ 3077 17
+ 46510 1
= 46511 135
imp 46512 89
all 46513
imp 46514 89
imp 108 46515
imp 46509 46516
all 46517
all 46518
spec 144 583 3582
spec 46519 583 46520
spec 46504 298 46521
spec 46489 576 46522
spec 92 583 3582
mp 46477 46523 46524
mp 582 46525 3582
mp 46441 46473 46526
mp 46420 46435 46527
+ 952 1
= 46529 46213
imp 46530 89
all 46531
imp 46532 89
= 46412 952
imp 46534 89
all 46535
imp 46536 89
= 46426 39500
imp 46538 89
all 46539
imp 46540 89
+ 39500 1
= 46542 5
imp 46543 89
all 46544
imp 46545 89
imp 46546 46430
imp 46541 46547
+ 7330 1022
+ 46549 1
= 46550 17
imp 46551 89
all 46552
imp 46553 89
= 46550 5
imp 46555 89
all 46556
imp 46557 89
imp 108 46558
imp 46554 46559
all 46560
spec 125 46433 3582
spec 46561 586 46562
spec 46548 587 46563
* 578 168
+ 46565 1
= 46566 952
imp 46567 89
all 46568
imp 46569 89
= 46412 46565
imp 46571 89
all 46572
imp 46573 89
* 844 298
= 46426 46575
imp 46576 89
all 46577
imp 46578 89
+ 46575 1
= 46580 5
imp 46581 89
all 46582
imp 46583 89
imp 46584 46430
imp 46579 46585
* 576 6
spec 46561 46587 46562
spec 46586 586 46588
= 46433 46587
= 46411 1
imp 46591 46430
spec 110 46433 3582
spec 46592 46587 46593
= 1 46565
mulS 576 5
law 46596
refl 46587
law 46598
subst 46595 46587 46433 46597 46599
mp 46590 46594 46600
mp 46574 46589 46601
= 46580 1120
imp 46603 89
all 46604
imp 46605 89
imp 4690 46606
imp 43528 46607
+ 32343 1
= 46609 1461
imp 46610 89
all 46611
imp 46612 89
imp 108 46613
imp 7765 46614
all 46615
* 1222 17
+ 46617 1
= 46618 148
imp 46619 89
all 46620
imp 46621 89
imp 108 46622
imp 36796 46623
all 46624
all 46625
spec 157 576 3582
spec 46626 576 46627
spec 46616 6 46628
spec 46608 1 46629
mp 43524 46630 43562
mp 186 46631 3582
mp 46570 46602 46632
mp 46537 46564 46633
= 587 587
spec 46531 17 3582
mp 46635 46636 46297
intro 46637
mp 46533 46634 46638
mp 46416 46528 46639
mp 46373 46410 46640
= 587 584
= 46213 1
imp 46643 46386
spec 110 587 3582
spec 46644 584 46645
= 1 46200
refl 584
law 46648
subst 46647 584 379 3582 46649
subst 46643 379 584 46650 3582
mp 46642 46646 46651
mp 46369 46641 46652
mp 46363 46364 46653
intro 46654
mp 186 46655 43758
intro 46656
dne 46657
intro 46658
intro 46659
intro 46660
gen 46661
gen 46662
gen 46663
gen 46664
gen 46665
gen 46666
mp 597 46357 46667
intro 46668
imp 4448 89
spec 210 1 3582
spec 209 5 46671
imp 287 279
spec 206 5 3582
spec 46673 1 46674
mp 200 46675 3582
mp 204 46672 46676
imp 3471 121
spec 110 5 3582
spec 46678 1 46679
subst 4448 1 5 3582 4457
mp 104 46680 46681
mp 108 3582 46682
intro 46683
mp 46670 46677 46684
intro 46685
gen 46686
gen 46687
mp 575 46669 46688
intro 46689
+ 5 332
= 46691 127
spec 37291 332 3582
* 5 443
+ 17 46694
= 46695 1
spec 25352 332 25353
subst 46696 333 127 46166 46697
mp 46692 46693 46698
intro 46699
mp 37293 3582 46700
intro 46701
gen 46702
mp 336 46161 46703
intro 46704
dne 46705
intro 46706
gen 46707
gen 46708
gen 46709
gen 46710
mp 572 46690 46711
intro 46712
s 4602
* 46714 1
* 45511 17
s 46716
= 46715 46717
imp 46718 89
all 46719
imp 46720 89
imp 3487 46721
all 46722
imp 46723 89
all 46724
imp 204 383
imp 244 46726
all 46727
* 4913 1
* 3423 17
s 46730
= 46729 46731
imp 46732 89
all 46733
imp 46734 89
imp 438 46735
all 46736
imp 46737 89
all 46738
imp 46739 89
imp 46728 46740
imp 374 46741
spec 457 17 3582
spec 46742 5 46743
mp 508 46744 3582
mp 515 46745 3582
+ 45516 112
= 5 46747
imp 46748 89
all 46749
imp 46750 89
imp 46751 89
imp 46024 46752
imp 46753 89
imp 714 45209
imp 698 46755
all 46756
all 46757
imp 46758 89
imp 46754 46759
imp 46760 89
imp 46761 89
all 46762
imp 46763 89
s 46163
* 442 379
+ 46766 17
* 46765 46767
+ 379 46768
= 46769 477
imp 46770 89
all 46771
imp 46772 89
imp 46773 89
imp 475 46774
imp 46775 89
* 45542 112
s 46777
* 45541 534
+ 46779 127
* 46778 46780
+ 534 46781
= 46782 536
imp 46783 89
all 46784
imp 46785 89
imp 46786 89
imp 533 46787
imp 46788 89
imp 543 46789
imp 526 46790
all 46791
all 46792
imp 46793 89
imp 46776 46794
imp 46795 89
s 323
* 317 127
+ 46798 5
* 46797 46799
+ 127 46800
spec 46762 46801 3582
= 25 442
imp 46803 89
all 46804
imp 46805 89
imp 121 44356
spec 175 5 3582
spec 46807 317 46808
= 128 442
imp 46810 89
all 46811
imp 46812 89
imp 6769 121
imp 3421 46814
= 128 17
imp 46816 89
all 46817
imp 46818 89
imp 108 650
imp 46819 46820
all 46821
spec 125 5 3582
spec 46822 112 46823
spec 46815 317 46824
mp 2341 46825 3582
+ 3853 1
= 46827 442
imp 46828 89
all 46829
imp 46830 89
= 128 3853
imp 46832 89
all 46833
imp 46834 89
= 2820 4786
imp 46836 89
all 46837
imp 46838 89
+ 4786 1
= 46840 5
imp 46841 89
all 46842
imp 46843 89
imp 46844 6769
imp 46839 46845
= 1030 17
imp 46847 89
all 46848
imp 46849 89
imp 108 4533
imp 46850 46851
all 46852
spec 125 112 3582
spec 46853 3223 46854
spec 46846 317 46855
= 112 3223
imp 9732 6769
spec 110 112 3582
spec 46858 3223 46859
= 1 3853
refl 3223
law 46862
subst 46861 3223 112 3866 46863
mp 46857 46860 46864
mp 46835 46856 46865
= 46840 583
imp 46867 89
all 46868
imp 46869 89
imp 6769 46870
imp 3553 46871
+ 2805 1
= 46873 952
imp 46874 89
all 46875
imp 46876 89
imp 108 46877
imp 3748 46878
all 46879
= 46873 148
imp 46881 89
all 46882
imp 46883 89
imp 108 46884
imp 508 46885
all 46886
all 46887
spec 157 51 3582
spec 46888 168 46889
spec 46880 112 46890
spec 46872 112 46891
mp 4487 46892 43167
spec 92 112 3582
mp 38204 46893 46894
mp 46831 46866 46895
mp 46813 46826 46896
mp 46806 46809 46897
mp 475 3582 46898
* 1 46799
+ 46900 127
* 46901 318
+ 46902 5
= 46801 46903
spec 46771 46901 3582
s 485
* 46906 46767
+ 379 46907
* 1 46767
+ 46909 379
* 46910 443
+ 46911 17
= 46908 46912
s 46025
* 45510 527
+ 46915 5
* 46914 46916
+ 527 46917
* 1 46916
+ 46919 527
* 46920 45511
+ 46921 5
= 46918 46922
all 46923
s 46048
* 45541 17
+ 46926 5
* 46925 46927
+ 17 46928
* 1 46927
+ 46930 17
* 46931 45542
+ 46932 5
= 46929 46933
all 46934
all 46935
spec 470 317 3582
spec 46936 127 46937
spec 46924 5 46938
spec 46913 1 46939
mp 46904 46905 46940
intro 46941
mp 46773 46899 46942
intro 46943
mp 46776 3582 46944
= 46103 46781
imp 46946 89
all 46947
imp 46948 89
* 44665 1
= 46950 5
imp 46951 89
all 46952
imp 46953 89
= 7266 44702
imp 46955 89
all 46956
imp 46957 89
imp 46958 89
imp 44701 46959
imp 46960 89
imp 46954 46961
imp 44709 46962
+ 46915 112
* 46717 46964
= 169 44711
imp 46966 89
all 46967
imp 46968 89
+ 44716 17
= 794 46970
imp 46971 89
all 46972
imp 46973 89
imp 46974 89
imp 46969 46975
imp 46976 89
* 44711 1
= 46978 5
imp 46979 89
all 46980
imp 46981 89
= 10078 46970
imp 46983 89
all 46984
imp 46985 89
imp 46986 89
imp 46969 46987
imp 46988 89
imp 46982 46989
imp 46977 46990
all 46991
* 3105 1
= 46993 5
imp 46994 89
all 46995
imp 46996 89
= 12273 3111
imp 46998 89
all 46999
imp 47000 89
imp 47001 89
imp 3109 47002
imp 47003 89
imp 46997 47004
imp 3118 47005
all 47006
all 47007
= 11371 477
imp 47009 89
all 47010
imp 47011 89
imp 47012 89
imp 475 47013
imp 47014 89
imp 489 47015
imp 9801 47016
all 47017
all 47018
all 47019
spec 503 527 3582
spec 47020 379 47021
spec 47008 5 47022
spec 46992 1 47023
spec 46963 46965 47024
mp 543 47025 3582
= 46103 46778
imp 47027 89
all 47028
imp 47029 89
* 844 534
s 47031
* 47032 127
s 47033
= 46950 47034
imp 47035 89
all 47036
imp 47037 89
* 47034 5
= 46950 47039
imp 47040 89
all 47041
imp 47042 89
imp 47038 47043
= 46978 17
imp 47045 89
all 47046
imp 47047 89
= 46978 69
imp 47049 89
all 47050
imp 47051 89
imp 47048 47052
all 47053
spec 264 46714 3582
spec 47054 46717 47055
spec 47044 46964 47056
* 6 534
s 47058
* 47059 1
= 47060 47034
imp 47061 89
all 47062
imp 47063 89
imp 3965 47064
spec 47065 5 3582
mp 526 47066 3582
mp 47030 47057 47067
mp 46949 47026 47068
intro 47069
intro 47070
gen 47071
gen 47072
mp 46793 46945 47073
intro 47074
mp 46796 46802 47075
intro 47076
mp 46764 3582 47077
intro 47078
gen 47079
mp 46725 46746 47080
intro 47081
dne 47082
intro 47083
intro 47084
intro 47085
gen 47086
gen 47087
gen 47088
gen 47089
mp 567 46713 47090
intro 47091
mp 475 3582 3582
intro 47093
intro 47094
mp 483 3582 47095
intro 47096
dne 47097
mp 475 3582 47098
mp 481 3582 3582
intro 47100
intro 47101
mp 483 3582 47102
intro 47103
dne 47104
+ 527 17
= 47106 46747
imp 47107 89
all 47108
imp 47109 89
= 46025 17
imp 47111 89
all 47112
+ 45547 127
= 1712 47114
imp 47115 89
all 47116
imp 47117 89
* 8 45511
+ 47119 112
= 47106 47120
spec 47116 8 3582
* 18 45542
+ 47123 127
= 34755 47124
* 5 45511
+ 47126 112
subst 16951 527 47127 3582 17156
* 17 45542
+ 47129 127
+ 47130 1
= 47131 47124
* 45542 5
= 1 47133
refl 46025
law 47135
subst 47134 46025 17 3582 47136
subst 4214 17 46025 47137 4216
+ 47130 47133
= 47139 1
* 1 3883
+ 28654 112
+ 40072 47142
+ 5 47143
+ 3710 47144
+ 47141 47145
+ 1 47146
= 1 47124
= 47124 1
+ 40072 28654
+ 5 47150
+ 3710 47151
+ 47141 47152
+ 1 47153
+ 47154 112
+ 40091 8239
+ 17 47156
+ 34409 47157
+ 41220 47158
+ 5 47159
+ 47160 127
= 47161 1
+ 47153 112
+ 1 47163
+ 47159 127
+ 5 47165
= 47166 8
= 47165 1
+ 47152 112
+ 47141 47169
+ 47158 127
+ 41220 47171
+ 41220 1
= 47172 47173
= 47171 1
+ 47151 112
+ 3710 47176
+ 47157 127
+ 34409 47178
+ 34409 1
= 47179 47180
= 47178 1
+ 47150 112
+ 5 47183
+ 47156 127
+ 17 47185
= 47186 25
+ 47156 1
+ 8239 1
+ 40091 47189
= 47188 47190
+ 40220 5
+ 47192 1
+ 40220 8
= 47193 47194
all 47195
spec 23 40072 3582
spec 47196 28654 47197
spec 47191 112 47198
refl 47184
law 47200
subst 47187 47183 47143 47199 47201
+ 47157 1
+ 17 47188
= 47203 47204
spec 25123 47150 25124
spec 47205 112 47206
subst 47182 47184 47144 47202 47207
refl 47177
law 47209
subst 47181 47176 47144 47208 47210
+ 47158 1
+ 34409 47203
= 47212 47213
+ 32376 5
+ 47215 1
+ 32376 8
= 47216 47217
all 47218
spec 23 3710 3582
spec 47219 47151 47220
spec 47214 112 47221
subst 47175 47177 47145 47211 47222
refl 47170
law 47224
subst 47174 47169 47145 47223 47225
+ 47159 1
+ 41220 47212
= 47227 47228
+ 41227 5
+ 47230 1
+ 41227 8
= 47231 47232
all 47233
spec 23 47141 3582
spec 47234 47152 47235
spec 47229 112 47236
subst 47168 47170 47146 47226 47237
refl 47164
law 47239
subst 47167 47163 47146 47238 47240
+ 47160 1
+ 5 47227
= 47242 47243
spec 22 47153 22029
spec 47244 112 47245
subst 47162 47164 47147 47241 47246
= 47124 4644
= 47123 1
+ 3883 379
+ 51 47250
* 13 47251
+ 11586 527
+ 51 47253
* 26728 47254
= 47255 1
+ 47141 3710
+ 1 47257
+ 47258 47151
+ 41220 34409
+ 5 47260
+ 47261 47157
= 47262 1
+ 47257 47151
+ 1 47264
+ 47260 47157
+ 5 47266
= 47267 8
+ 47260 1
+ 41220 47180
= 47269 47270
spec 47234 3710 47235
spec 47271 47151 47272
refl 47265
law 47274
subst 47268 47264 47153 47273 47275
+ 47261 1
+ 5 47269
= 47277 47278
spec 22 47257 22029
spec 47279 47151 47280
subst 47263 47265 47154 47276 47281
* 1 47251
* 5 47251
+ 47283 47284
* 5 47254
* 17 47254
+ 47286 47287
= 47288 1
+ 47258 47284
+ 47261 47287
= 47291 47277
= 47287 1
* 5 47250
+ 3645 47294
* 17 47253
+ 3647 47296
= 47297 1
+ 5 47294
+ 17 47296
= 47300 25
* 17 21713
+ 40091 70
= 47302 47303
spec 3662 3883 3663
spec 47304 379 47305
refl 47299
law 47307
subst 47301 47294 47150 47306 47308
+ 1 47296
= 47297 47310
refl 47295
law 47312
subst 47311 3645 5 3652 47313
subst 47298 47299 47151 47309 47314
spec 3658 47250 3664
subst 47293 47295 47151 47315 47316
refl 47290
law 47318
subst 47292 47284 47151 47317 47319
+ 1 47287
= 47288 47321
= 47286 1
* 1 47250
+ 52 47324
* 5 47253
+ 3645 47326
= 47327 1
+ 1 47324
+ 5 47326
= 47330 8
* 5 21713
+ 41220 59
= 47332 47333
spec 73 3883 28295
spec 47334 379 47335
refl 47329
law 47337
subst 47331 47324 47257 47336 47338
+ 1 47326
= 47327 47340
refl 47325
law 47342
subst 47341 52 1 28303 47343
subst 47328 47329 47258 47339 47344
spec 28308 47250 28309
subst 47323 47325 47258 47345 47346
refl 47285
law 47348
subst 47322 47283 47258 47347 47349
subst 47289 47290 47259 47320 47350
spec 27503 47251 27505
subst 47256 47285 47259 47351 47352
subst 47256 47259 47154 47282 47353
* 13 45511
* 26728 45542
= 47356 27501
= 45542 1
+ 47250 51
+ 47253 51
= 47360 1
+ 3883 3642
+ 11586 231
+ 51 21713
= 47363 47364
+ 10768 8
+ 10768 1
+ 5 47367
= 47366 47368
all 47369
spec 34 3883 3582
spec 47370 51 47371
spec 47365 379 47372
+ 3883 3674
+ 11586 2457
= 47375 21713
refl 47374
law 47377
subst 47376 3674 3642 39390 47378
+ 47253 1
+ 11586 1030
= 47380 47381
+ 10768 5
+ 47383 1
= 47384 47366
all 47385
spec 23 3883 3582
spec 47386 379 47387
spec 47382 51 47388
subst 47361 47374 47362 47379 47389
subst 47361 47362 47251 47373 47390
s 47250
= 1 47360
+ 47250 0
s 47394
+ 47253 0
s 47396
= 47397 193
add0 47250
law 47399
refl 47395
law 47401
subst 47398 47394 47250 47400 47402
addS 47250 0
law 47404
subst 47361 47395 47392 47403 47405
refl 47359
law 47407
subst 47393 47359 47392 47406 47408
= 45542 193
= 45541 1
* 3640 379
* 3642 527
= 47413 1
+ 379 3883
spec 36144 3883 36145
+ 4786 3883
+ 4813 11586
+ 1 11586
= 47418 47419
spec 56 379 3582
refl 47417
law 47422
subst 47420 4786 379 47421 47423
spec 3726 379 3733
subst 47414 47417 47415 47424 47425
subst 47414 47415 47250 47416 47426
= 45541 32398
refl 45510
law 47429
subst 47428 576 3640 3693 47430
subst 47411 47412 47250 47427 47431
refl 45511
law 47433
subst 47410 45510 47250 47432 47434
subst 47358 47392 47359 47409 47435
subst 47358 47359 47251 47391 47436
refl 47355
law 47438
subst 47357 45511 47251 47437 47439
= 47123 45547
refl 47119
law 47442
subst 47441 8 13 27561 47443
subst 47249 47355 47252 47440 47444
subst 47249 47252 47154 47354 47445
refl 47120
law 47447
subst 47248 47119 47154 47446 47448
subst 47149 47155 47147 47247 47449
subst 47148 47120 47147 47450 47448
+ 47144 47258
+ 8239 127
+ 40091 47453
+ 17 47454
+ 47455 47261
= 47456 1
+ 3710 47143
+ 47141 47458
+ 1 47459
+ 5 47460
+ 34409 47454
+ 41220 47462
+ 5 47463
+ 17 47464
= 47465 1
+ 5 47459
+ 1 47467
+ 17 47463
+ 5 47469
= 47470 8
= 47469 1
+ 5 47458
+ 47141 47473
+ 17 47462
+ 41220 47475
= 47476 47173
+ 17 47180
+ 34409 25
= 47478 47479
spec 25053 3710 25054
spec 47480 47143 47481
refl 47474
law 47483
subst 47477 47473 47145 47482 47484
+ 17 47173
+ 41220 25
= 47486 47487
spec 25053 47141 25054
spec 47488 47458 47489
subst 47472 47474 47146 47485 47490
refl 47468
law 47492
subst 47471 47467 47146 47491 47493
spec 32 47459 25065
subst 47466 47468 47147 47494 47495
+ 47143 47258
+ 5 47497
+ 47454 47261
+ 17 47499
= 47500 25
= 47499 1
+ 3710 47142
+ 47141 47503
+ 1 47504
+ 40072 47505
+ 34409 47453
+ 41220 47507
+ 5 47508
+ 40091 47509
= 47510 1
+ 40072 47504
+ 1 47512
+ 40091 47508
+ 5 47514
= 47515 8
= 47514 1
+ 40072 47503
+ 47141 47518
+ 40091 47507
+ 41220 47520
= 47521 47173
+ 40091 47180
+ 40091 1
+ 34409 47524
= 47523 47525
+ 40220 1
+ 5 47527
= 47194 47528
all 47529
spec 34 40072 3582
spec 47530 3710 47531
spec 47526 47142 47532
refl 47519
law 47534
subst 47522 47518 47458 47533 47535
+ 40091 47173
+ 41220 47524
= 47537 47538
spec 47530 47141 47531
spec 47539 47503 47540
subst 47517 47519 47459 47536 47541
refl 47513
law 47543
subst 47516 47512 47459 47542 47544
+ 40091 8
+ 5 47524
= 47546 47547
spec 47530 1 47531
spec 47548 47504 47549
subst 47511 47513 47460 47545 47550
+ 47142 47258
+ 40072 47552
+ 47453 47261
+ 40091 47554
= 47555 47524
= 47554 1
+ 3710 112
+ 47141 47558
+ 1 47559
+ 28654 47560
+ 34409 127
+ 41220 47562
+ 5 47563
+ 8239 47564
= 47565 1
+ 28654 47559
+ 1 47567
+ 8239 47563
+ 5 47569
= 47570 8
= 47569 1
+ 28654 47558
+ 47141 47573
+ 8239 47562
+ 41220 47575
= 47576 47173
+ 8239 47180
+ 34409 47189
= 47578 47579
+ 8267 8
+ 5 8311
= 47581 47582
all 47583
spec 34 28654 3582
spec 47584 3710 47585
spec 47580 112 47586
refl 47574
law 47588
subst 47577 47573 47503 47587 47589
+ 8239 47173
+ 41220 47189
= 47591 47592
spec 47584 47141 47585
spec 47593 47558 47594
subst 47572 47574 47504 47590 47595
refl 47568
law 47597
subst 47571 47567 47504 47596 47598
+ 8239 8
+ 5 47189
= 47600 47601
spec 47584 1 47585
spec 47602 47559 47603
subst 47566 47568 47505 47599 47604
+ 112 47258
+ 28654 47606
+ 127 47261
+ 8239 47608
= 47609 47189
= 47608 1
+ 112 47257
+ 1 47612
+ 127 47260
+ 5 47614
= 47615 8
= 47614 1
+ 112 3710
+ 47141 47618
+ 127 34409
+ 41220 47620
= 47621 47173
spec 31081 3710 31082
refl 47619
law 47624
subst 47622 47618 47558 47623 47625
+ 127 47173
+ 41220 128
= 47627 47628
spec 30983 47141 30984
spec 47629 3710 47630
subst 47617 47619 47559 47626 47631
refl 47613
law 47633
subst 47616 47612 47559 47632 47634
spec 30983 1 30984
spec 35459 47257 47636
subst 47611 47613 47560 47635 47637
refl 47607
law 47639
subst 47610 47606 47560 47638 47640
+ 47453 1
+ 8239 128
= 47642 47643
+ 8267 5
+ 47645 1
= 47646 47581
all 47647
spec 23 28654 3582
spec 47648 112 47649
spec 47644 47258 47650
subst 47557 47607 47561 47641 47651
subst 47557 47561 47505 47605 47652
refl 47553
law 47654
subst 47556 47552 47505 47653 47655
+ 47454 1
+ 40091 47642
= 47657 47658
spec 47196 47142 47197
spec 47659 47258 47660
subst 47502 47553 47506 47656 47661
subst 47502 47506 47460 47551 47662
refl 47498
law 47664
subst 47501 47497 47460 47663 47665
+ 47455 1
+ 17 47657
= 47667 47668
spec 25123 47143 25124
spec 47669 47258 47670
subst 47457 47498 47461 47666 47671
subst 47457 47461 47147 47496 47672
+ 47144 46025
+ 47455 47133
= 47675 47667
= 47133 1
* 47251 1
* 47254 5
= 47679 1
* 47250 1
+ 55 47681
* 47253 5
+ 734 47683
= 47684 1
+ 1 47681
+ 5 47683
= 47687 8
= 47683 1
* 3883 1
+ 47690 3709
* 11586 5
+ 47692 4018
= 47693 1
+ 47141 3709
+ 41220 4018
= 47696 47173
refl 47695
law 47698
subst 47697 3709 3710 40591 47699
= 47693 41185
= 47692 1
* 127 3710
* 379 34409
= 47704 1
* 2646 379
* 28654 1
* 5 3709
= 47707 47708
spec 85 127 22366
spec 47709 379 47710
* 3627 379
* 3895 527
= 47713 32398
spec 3711 1 3712
refl 47712
law 47716
subst 47714 3627 2646 47715 47717
= 1 47713
spec 40917 1 40918
spec 11098 379 47720
subst 47719 47712 47703 47721 47717
subst 47705 47712 47706 47718 47722
subst 47705 47706 47141 47711 47723
* 127 3709
* 379 4018
= 47726 3709
refl 47725
law 47728
subst 47727 3709 3710 40591 47729
spec 41387 1 41388
subst 47702 47725 47703 47730 47731
subst 47702 47703 47141 47724 47732
refl 47691
law 47734
subst 47701 47690 47141 47733 47735
subst 47694 47695 47257 47700 47736
* 47253 1
+ 41385 13928
= 47738 47739
* 47383 1
+ 41411 59
= 47741 47742
all 47743
spec 80 3883 3582
spec 47744 379 47745
spec 47740 1 47746
subst 47689 47691 47257 47737 47747
refl 47686
law 47749
subst 47688 47681 47257 47748 47750
+ 1 47683
= 47684 47752
refl 47682
law 47754
subst 47753 55 1 22476 47755
subst 47685 47686 47258 47751 47756
* 47254 1
+ 55 47738
= 47758 47759
spec 3731 47250 3732
spec 47760 1 47761
subst 47680 47682 47258 47757 47762
= 47133 64
subst 47764 45511 47251 47437 47136
subst 47677 47678 47258 47763 47765
refl 47674
law 47767
subst 47676 46025 47258 47766 47768
+ 1 47133
= 47139 47770
= 47130 1
= 47130 4644
= 47129 1
= 47129 70
refl 47126
law 47776
subst 47775 45511 47251 47437 47777
subst 47774 47284 47151 47317 47778
refl 47127
law 47780
subst 47773 47126 47151 47779 47781
subst 47772 47176 47144 47208 47782
+ 47127 46025
refl 47784
law 47785
subst 47771 47127 47144 47783 47786
subst 47140 47674 47452 47769 47787
subst 47140 47452 47147 47673 47788
subst 47140 47147 47120 47451 47789
subst 47132 46025 17 47138 47790
subst 47125 47127 527 47128 47791
mp 47121 47122 47792
intro 47793
mp 47118 3582 47794
intro 47795
gen 47796
mp 47113 3582 47797
intro 47798
dne 47799
mp 47110 3582 47800
intro 47801
gen 47802
mp 480 47105 47803
intro 47804
dne 47805
mp 494 47099 47806
intro 47807
intro 47808
intro 47809
gen 47810
gen 47811
gen 47812
gen 47813
gen 47814
mp 504 47092 47815
intro 47816
* 681 3455
+ 112 47818
= 47819 1
* 1 13996
* 17 27714
* 1 47822
+ 17 13996
+ 5 47824
+ 47823 47825
+ 47821 47826
+ 36373 47827
+ 64 47828
* 5 3455
+ 47830 112
* 47831 576
+ 47832 17
= 1 47833
= 47833 1
+ 47823 47824
+ 47821 47836
+ 36373 47837
+ 64 47838
+ 47839 5
* 5 3846
* 112 28671
* 5 47842
+ 47843 3847
+ 47841 47844
+ 40099 47845
+ 13955 47846
+ 47847 17
= 47848 1
+ 47838 5
+ 64 47850
+ 47846 17
+ 13955 47852
= 47853 24973
= 47852 1
+ 47837 5
+ 36373 47856
+ 47845 17
+ 40099 47858
= 47859 40127
= 47858 1
+ 47836 5
+ 47821 47862
+ 47844 17
+ 47841 47864
+ 47841 1
= 47865 47866
= 47864 1
+ 47824 5
+ 47823 47869
+ 3847 17
+ 47843 47871
+ 47843 1
= 47872 47873
= 47871 1
+ 17 23195
+ 112 25
+ 17 113
= 47877 47878
spec 35460 5 35461
spec 47879 13996 47880
+ 17 25135
+ 3846 17
+ 112 47883
= 47884 113
+ 1 3846
= 23291 47886
spec 15 13996 3582
spec 47887 5 47888
refl 47882
law 47890
subst 47885 25135 23195 47889 47891
+ 3847 1
+ 112 23291
= 47893 47894
spec 8428 13996 8429
spec 47895 5 47896
subst 47875 47882 47876 47892 47897
subst 47875 47876 47825 47881 47898
refl 47870
law 47900
subst 47874 47869 47825 47899 47901
+ 47844 1
+ 47843 47893
= 47903 47904
* 127 28692
* 17 47906
+ 47907 5
+ 47908 1
+ 47907 8
= 47909 47910
all 47911
spec 23 47823 3582
spec 47912 47824 47913
spec 47905 5 47914
subst 47868 47870 47826 47902 47915
refl 47863
law 47917
subst 47867 47862 47826 47916 47918
+ 47845 1
+ 47841 47903
= 47920 47921
* 17 3883
+ 47923 5
+ 47924 1
+ 47923 8
= 47925 47926
all 47927
spec 23 47821 3582
spec 47928 47836 47929
spec 47922 5 47930
subst 47861 47863 47827 47919 47931
refl 47857
law 47933
subst 47860 47856 47827 47932 47934
+ 47846 1
+ 40099 47920
= 47936 47937
spec 40498 47837 40499
spec 47938 5 47939
subst 47855 47857 47828 47935 47940
refl 47851
law 47942
subst 47854 47850 47828 47941 47943
+ 47847 1
+ 13955 47936
= 47945 47946
spec 25138 47838 25139
spec 47947 5 47948
subst 47849 47851 47829 47944 47949
= 47833 42
= 47832 1
+ 47821 17
+ 64 47953
* 47954 31075
+ 47841 112
+ 13955 47956
* 47957 3640
= 47958 1
+ 64 36373
+ 47960 47837
+ 13955 40099
+ 47962 1
+ 13955 40127
= 47963 47964
spec 25138 36373 25139
spec 47965 47837 47966
* 64 31075
* 47953 31075
+ 47968 47969
* 13955 3640
* 47956 3640
+ 47971 47972
= 47973 1
+ 47960 47969
+ 47962 47972
= 47976 47963
= 47972 1
+ 47821 47823
+ 47979 47824
+ 47841 47843
+ 47981 1
+ 47841 47873
= 47982 47983
spec 47928 47823 47929
spec 47984 47824 47985
* 47821 31075
* 17 31075
+ 47987 47988
* 47841 3640
+ 47990 3877
= 47991 1
+ 47979 47988
+ 47981 3877
= 47994 47982
= 3877 1
+ 3647 13996
= 3881 47886
refl 47997
law 47999
subst 47998 3647 17 9414 48000
spec 9421 112 9422
subst 47996 47997 47824 48001 48002
refl 47993
law 48004
subst 47995 47988 47824 48003 48005
+ 1 3877
= 47991 48007
= 47990 1
* 47821 51
* 47821 112
+ 48010 48011
* 47841 51
* 47841 127
+ 48013 48014
= 48015 1
+ 47821 48011
+ 47841 48014
= 48018 47866
= 48014 1
* 13996 112
* 1 48021
* 3846 127
* 5 48023
= 48024 59
* 112 3627
= 32642 48026
spec 8616 112 8617
spec 48027 112 48028
refl 48022
law 48030
subst 48025 48021 47822 48029 48031
* 47841 1
* 5 32642
= 48033 48034
spec 85 13996 22366
spec 48035 112 48036
subst 48020 48022 47823 48032 48037
refl 48017
law 48039
subst 48019 48011 47823 48038 48040
+ 1 48014
= 48015 48042
spec 53 47821 3582
refl 48012
law 48045
subst 48043 48010 47821 48044 48046
subst 48016 48017 47979 48041 48047
* 47841 231
+ 48013 48033
= 48049 48050
* 47923 8
* 47923 5
* 47923 1
+ 48053 48054
= 48052 48055
all 48056
spec 74 47821 3582
spec 48057 51 48058
spec 48051 112 48059
subst 48009 48012 47979 48048 48060
refl 47989
law 48062
subst 48008 47987 47979 48061 48063
subst 47992 47993 47980 48006 48064
* 47956 1
+ 48033 253
= 48066 48067
* 47924 1
+ 48054 59
= 48069 48070
all 48071
spec 80 47821 3582
spec 48072 17 48073
spec 48068 31075 48074
subst 47978 47989 47980 48065 48075
subst 47978 47980 47837 47986 48076
refl 47975
law 48078
subst 47977 47969 47837 48077 48079
+ 1 47972
= 47973 48081
= 47971 1
* 64 51
+ 48084 35837
* 13955 51
+ 48086 36155
= 48087 1
+ 64 35837
+ 13955 36155
= 48090 24973
refl 48089
law 48092
subst 48091 35837 36373 36381 48093
+ 1 36155
= 48087 48095
spec 53 64 3582
refl 48085
law 48098
subst 48096 48084 64 48097 48099
subst 48088 48089 47960 48094 48100
* 13955 231
+ 48086 36377
= 48102 48103
spec 41601 51 41602
spec 48104 112 48105
subst 48083 48085 47960 48101 48106
refl 47970
law 48108
subst 48082 47968 47960 48107 48109
subst 47974 47975 47961 48080 48110
* 47957 1
+ 36377 48066
= 48112 48113
spec 40761 47953 40762
spec 48114 31075 48115
subst 47959 47970 47961 48111 48116
subst 47959 47961 47839 47967 48117
* 47954 298
* 47957 576
= 48120 48112
refl 48119
law 48122
subst 48121 298 31075 31698 48123
= 47832 31342
= 47831 1
+ 64 47821
+ 48127 17
+ 13955 47841
+ 48129 1
+ 13955 47866
= 48130 48131
spec 25138 47821 25139
spec 48132 17 48133
= 47831 34755
= 47830 1
* 1 23195
spec 30107 13996 30108
= 47830 59
= 3455 1
= 3455 42
spec 4119 17 4120
refl 460
law 48143
subst 48141 363 13996 48142 48144
subst 48140 25135 23195 47889 48145
refl 463
law 48147
subst 48139 460 23195 48146 48148
subst 48136 48137 48127 48138 48149
refl 464
law 48151
subst 48135 463 48127 48150 48152
subst 48126 48128 47954 48134 48153
refl 465
law 48155
subst 48125 464 47954 48154 48156
subst 47952 48119 47955 48124 48157
subst 47952 47955 47839 48118 48158
refl 466
law 48160
subst 47951 465 47839 48159 48161
subst 47835 47840 47829 47950 48162
subst 47834 466 47829 48163 48161
+ 47823 23195
+ 47821 48165
+ 36373 48166
+ 64 48167
+ 17 48168
+ 17 3846
+ 47843 48170
+ 47841 48171
+ 40099 48172
+ 13955 48173
+ 112 48174
= 48175 1
+ 17 48167
+ 64 48177
+ 112 48173
+ 13955 48179
= 48180 24973
= 48179 1
+ 17 48166
+ 36373 48183
+ 112 48172
+ 40099 48185
= 48186 40127
= 48185 1
+ 17 48165
+ 47821 48189
+ 112 48171
+ 47841 48191
= 48192 47866
= 48191 1
+ 47823 47876
+ 112 48170
+ 47843 48196
= 48197 47873
refl 48195
law 48199
subst 48198 47876 47825 47881 48200
+ 112 47873
+ 47843 113
= 48202 48203
spec 35460 47823 35461
spec 48204 23195 48205
subst 48194 48195 47826 48201 48206
refl 48190
law 48208
subst 48193 48189 47826 48207 48209
+ 112 47866
+ 47841 113
= 48211 48212
spec 35460 47821 35461
spec 48213 48165 48214
subst 48188 48190 47827 48210 48215
refl 48184
law 48217
subst 48187 48183 47827 48216 48218
+ 112 40127
+ 40099 113
= 48220 48221
spec 35460 36373 35461
spec 48222 48166 48223
subst 48182 48184 47828 48219 48224
refl 48178
law 48226
subst 48181 48177 47828 48225 48227
+ 112 24973
+ 13955 113
= 48229 48230
spec 35460 64 35461
spec 48231 48167 48232
subst 48176 48178 47829 48228 48233
= 47819 113
= 47818 1
+ 51 31599
* 48237 23195
+ 51 3636
* 48239 48170
= 48240 1
+ 36373 47979
+ 64 48242
+ 23195 48243
+ 40099 47981
+ 13955 48245
+ 48170 48246
= 48247 1
+ 47823 13996
+ 47821 48249
+ 36373 48250
+ 64 48251
+ 5 48252
+ 47843 3846
+ 47841 48254
+ 40099 48255
+ 13955 48256
+ 17 48257
= 48258 1
+ 5 48251
+ 64 48260
+ 17 48256
+ 13955 48262
= 48263 24973
= 48262 1
+ 5 48250
+ 36373 48266
+ 17 48255
+ 40099 48268
= 48269 40127
= 48268 1
+ 5 48249
+ 47821 48272
+ 17 48254
+ 47841 48274
= 48275 47866
+ 17 47873
+ 47843 25
= 48277 48278
spec 25053 47823 25054
spec 48279 13996 48280
refl 48273
law 48282
subst 48276 48272 48165 48281 48283
+ 17 47866
+ 47841 25
= 48285 48286
spec 25053 47821 25054
spec 48287 48249 48288
subst 48271 48273 48166 48284 48289
refl 48267
law 48291
subst 48270 48266 48166 48290 48292
+ 17 40127
+ 40099 25
= 48294 48295
spec 25053 36373 25054
spec 48296 48250 48297
subst 48265 48267 48167 48293 48298
refl 48261
law 48300
subst 48264 48260 48167 48299 48301
spec 25049 48251 25055
subst 48259 48261 48168 48302 48303
+ 13996 48243
+ 5 48305
+ 3846 48246
+ 17 48307
= 48308 25
= 48307 1
+ 13996 48242
+ 64 48311
+ 3846 48245
+ 13955 48313
= 48314 24973
= 48313 1
+ 13996 47979
+ 36373 48317
+ 3846 47981
+ 40099 48319
= 48320 40127
= 48319 1
+ 13996 47823
+ 47821 48323
+ 3846 47843
+ 47841 48325
= 48326 47866
spec 47887 47823 47888
refl 48324
law 48329
subst 48327 48323 48249 48328 48330
+ 3846 47866
+ 47841 23291
= 48332 48333
all 29514
spec 34 13996 3582
spec 48335 47821 48336
spec 48334 47823 48337
subst 48322 48324 48250 48331 48338
refl 48318
law 48340
subst 48321 48317 48250 48339 48341
+ 3846 40127
+ 40099 23291
= 48343 48344
spec 48335 36373 48336
spec 48345 47979 48346
subst 48316 48318 48251 48342 48347
refl 48312
law 48349
subst 48315 48311 48251 48348 48350
+ 3846 24973
+ 13955 23291
= 48352 48353
spec 48335 64 48336
spec 48354 48242 48355
subst 48310 48312 48252 48351 48356
refl 48306
law 48358
subst 48309 48305 48252 48357 48359
+ 48170 1
+ 17 23291
= 48361 48362
spec 25123 13996 25124
spec 48363 48243 48364
subst 48248 48306 48253 48360 48365
subst 48248 48253 48168 48304 48366
* 31599 23195
+ 23367 48368
* 51 48170
* 3636 48170
+ 48370 48371
= 48372 1
+ 23195 48368
+ 48170 48371
= 48375 48361
= 48371 1
+ 36373 47823
+ 48127 48378
+ 40099 47843
+ 48129 48380
= 48381 1
+ 47821 48378
+ 64 48383
+ 47841 48380
+ 13955 48385
= 48386 24973
+ 47841 40127
+ 40099 47866
= 48388 48389
+ 47923 1
+ 5 48391
= 47926 48392
all 48393
spec 34 47821 3582
spec 48394 36373 48395
spec 48390 47823 48396
refl 48384
law 48398
subst 48387 48383 48242 48397 48399
spec 48132 48378 48133
subst 48382 48384 48243 48400 48401
* 2648 23195
+ 48137 48403
* 5 48170
* 3635 48170
+ 48405 48406
= 48407 1
+ 48127 48403
+ 48129 48406
= 48410 48130
= 48406 1
* 2648 5
* 2648 13996
+ 48413 48414
* 3635 17
* 3635 3846
+ 48416 48417
= 48418 1
+ 36373 48414
+ 40099 48417
= 48421 40127
= 48417 1
* 112 13996
* 1 48424
* 127 3846
* 5 48426
= 48427 59
= 48426 1
* 363 112
* 3454 127
= 48431 2646
refl 48430
law 48433
subst 48432 363 13996 48142 48434
= 1 48431
* 3454 1
* 127 253
= 48437 48438
spec 11099 17 11100
spec 48439 112 48440
subst 48436 48430 48424 48441 48434
subst 48429 48430 48021 48435 48442
subst 48429 48021 47822 48029 48443
refl 48425
law 48445
subst 48428 48424 47822 48444 48446
* 3635 1
* 5 3627
= 48448 48449
spec 85 112 22366
spec 48450 13996 48451
subst 48423 48425 47823 48447 48452
refl 48420
law 48454
subst 48422 48414 47823 48453 48455
+ 1 48417
= 48418 48457
= 48416 1
* 1 148
* 5 146
= 48461 59
refl 48460
law 48463
subst 48462 148 28617 30885 48464
spec 48450 5 48451
subst 48459 48460 36373 48465 48466
refl 48415
law 48468
subst 48458 48413 36373 48467 48469
subst 48419 48420 48378 48456 48470
* 3635 25
+ 48416 48448
= 48472 48473
* 3648 8
* 3648 5
* 3648 1
+ 48476 48477
= 48475 48478
all 48479
spec 74 2648 3582
spec 48480 5 48481
spec 48474 13996 48482
subst 48412 48415 48378 48471 48483
refl 48409
law 48485
subst 48411 48403 48378 48484 48486
+ 1 48406
= 48407 48488
refl 48404
law 48490
subst 48489 48137 48127 48138 48491
subst 48408 48409 48379 48487 48492
* 3636 1
+ 59 48448
= 48494 48495
spec 79 2648 27504
spec 48496 23195 48497
subst 48377 48404 48379 48493 48498
subst 48377 48379 48243 48402 48499
refl 48374
law 48501
subst 48376 48368 48243 48500 48502
+ 1 48371
= 48372 48504
= 48370 1
+ 2805 11066
= 48507 1
+ 17 11066
= 48509 25
spec 56 13996 3582
refl 24384
law 48512
subst 48510 14002 13996 48511 48513
+ 1 11066
= 48507 48515
refl 24381
law 48517
subst 48516 734 5 3719 48518
subst 48508 24384 23195 48514 48519
spec 25236 13996 25237
subst 48506 24381 23195 48520 48521
refl 48369
law 48523
subst 48505 23367 23195 48522 48524
subst 48373 48374 48244 48503 48525
* 48239 1
+ 55 48494
= 48527 48528
spec 3731 31599 3732
spec 48529 23195 48530
subst 48241 48369 48244 48526 48531
subst 48241 48244 48168 48367 48532
* 48237 460
* 48239 3455
= 48535 48527
refl 48534
law 48537
subst 48536 460 23195 48146 48538
* 1 3455
= 47818 48540
= 681 1
+ 31599 51
+ 3636 51
= 48544 1
+ 51 2648
+ 1 48546
spec 24945 2648 24947
+ 2648 51
+ 1 48549
+ 3635 51
+ 5 48551
= 48552 8
= 28706 29236
spec 15 2648 3582
spec 48554 51 48555
refl 48550
law 48557
subst 48553 48549 48546 48556 48558
spec 31622 51 31623
subst 48545 48550 48547 48559 48560
subst 48545 48547 48237 48548 48561
s 31599
= 1 48544
+ 31599 0
s 48565
+ 3636 0
s 48567
= 48568 193
add0 31599
law 48570
refl 48566
law 48572
subst 48569 48565 31599 48571 48573
addS 31599 0
law 48575
subst 48545 48566 48563 48574 48576
refl 48543
law 48578
subst 48564 48543 48563 48577 48579
= 681 193
* 31075 1
= 3699 1
+ 55 253
= 3702 1
+ 1 253
= 3706 8
refl 48586
law 48588
subst 48587 253 2648 4121 48589
= 3702 31733
refl 48584
law 48592
subst 48591 55 1 22476 48593
subst 48585 48586 31599 48590 48594
spec 31753 1 31754
subst 48583 48584 31599 48595 48596
= 583 64
refl 303
law 48599
subst 48598 298 31075 31698 48600
subst 5118 48582 31599 48597 48601
refl 459
law 48603
subst 48581 303 31599 48602 48604
subst 48542 48563 48543 48580 48605
subst 48542 48543 48237 48562 48606
refl 461
law 48608
subst 48541 459 48237 48607 48609
subst 48236 48534 48238 48539 48610
subst 48236 48238 48168 48533 48611
refl 462
law 48613
subst 48235 461 48168 48612 48614
subst 47820 48169 47829 48234 48615
subst 47820 47829 466 48164 48616
gen 48617
gen 48618
gen 48619
gen 48620
mp 471 47817 48621
intro 48622
imp 438 46721
all 48624
imp 48625 89
all 48626
imp 48627 89
imp 204 48628
all 48629
spec 48629 1 3582
spec 92 1 3582
mp 92 48631 48632
intro 48633
imp 302 46721
all 48635
imp 48636 89
all 48637
imp 48638 89
imp 394 48639
imp 48629 48640
all 48641
imp 1449 449
all 48643
imp 48644 89
all 48645
imp 48646 89
imp 97 48647
ind 48629
s 4547
* 48650 1
* 318 0
s 48652
= 48651 48653
imp 48654 89
all 48655
imp 48656 89
imp 1449 48657
all 48658
spec 48645 0 3582
spec 181 1 3582
imp 97 186
imp 752 48662
all 41798
spec 125 193 3582
spec 48664 0 48665
spec 48663 1 48666
mp 1449 48667 3582
mp 97 48668 4203
mp 180 48661 48669
intro 48670
dne 48671
intro 48672
gen 48673
mp 48659 48660 48674
intro 48675
intro 48676
mp 48648 48649 48677
spec 45984 5 45985
mp 102 48679 45987
mp 394 48680 3582
mp 204 3582 48681
* 45542 17
s 48683
= 46729 48684
imp 48685 89
all 48686
imp 48687 89
imp 38404 48688
all 48689
imp 48690 89
all 48691
imp 48692 89
* 399 5
= 48694 46914
imp 48695 89
all 48696
imp 48697 89
imp 48698 89
all 48699
* 529 5
= 48701 46925
imp 48702 89
all 48703
imp 48704 89
imp 48705 89
all 48706
imp 48707 89
imp 3487 48708
imp 38204 48709
imp 45540 48710
imp 3961 48711
imp 4537 45586
imp 244 48713
all 48714
* 700 5
s 46950
= 48716 48717
imp 48718 89
all 48719
imp 48720 89
imp 48721 89
all 48722
imp 48723 89
imp 394 48724
imp 37293 48725
imp 48715 48726
imp 3999 48727
all 48728
= 231 534
imp 48730 89
all 48731
imp 48732 89
= 59 705
imp 48734 89
all 48735
imp 48736 89
imp 378 48737
imp 244 48738
all 48739
* 789 5
* 2713 1
s 48742
= 48741 48743
imp 48744 89
all 48745
imp 48746 89
imp 48747 89
all 48748
imp 48749 89
imp 394 48750
imp 390 48751
imp 48740 48752
imp 48733 48753
all 48754
all 48755
spec 415 112 3582
spec 48756 17 48757
spec 48729 17 48758
spec 48712 5 48759
mp 374 48760 3582
mp 386 48761 3582
spec 92 17 3582
mp 38148 48762 48763
mp 811 48764 3582
* 47032 17
s 48766
= 47060 48767
imp 48768 89
all 48769
imp 48770 89
imp 3557 48771
all 48772
imp 48773 89
all 48774
imp 48775 89
* 45792 1
* 45823 17
s 48778
= 48777 48779
imp 48780 89
all 48781
imp 48782 89
imp 3752 48783
all 48784
imp 48785 89
all 48786
imp 48787 89
* 127 48767
+ 48789 17
* 47032 48790
s 48791
= 47060 48792
imp 48793 89
all 48794
imp 48795 89
imp 3557 48796
all 48797
* 17 46914
+ 48799 1
spec 48786 48800 3582
* 789 1
= 48802 5
imp 48803 89
all 48804
imp 48805 89
s 47133
* 46778 48807
* 112 48807
+ 48809 5
* 45542 48810
s 48811
= 1 48792
* 47032 1
s 48814
* 127 48815
+ 48816 1
* 47032 48817
s 48818
* 47034 48815
= 48819 48820
* 45823 1
s 48822
* 5 48823
+ 48824 1
* 45823 48825
s 48826
* 45823 5
s 48828
* 48829 48823
= 48827 48830
all 48831
spec 426 45542 3582
spec 48832 112 48833
spec 48821 5 48834
refl 48812
law 48836
subst 48813 48812 48808 48835 48837
imp 4151 89
* 47034 48767
= 47060 48840
imp 48841 89
all 48842
imp 48843 89
* 45823 379
s 48845
= 48802 48846
imp 48847 89
all 48848
imp 48849 89
* 48846 5
= 48802 48851
imp 48852 89
all 48853
imp 48854 89
imp 48850 48855
= 46993 17
imp 48857 89
all 48858
imp 48859 89
= 46993 69
imp 48861 89
all 48862
imp 48863 89
imp 48860 48864
all 48865
* 193 527
s 48867
spec 264 48868 3582
spec 48866 46778 48869
spec 48856 48807 48870
= 48777 48846
imp 48872 89
all 48873
imp 48874 89
imp 3965 48875
spec 48876 1 3582
spec 209 127 46671
spec 267 1 3582
spec 266 127 48879
mp 3557 48880 3582
mp 32178 48878 48881
mp 48839 48882 3582
mp 3463 48877 48883
mp 47064 48871 48884
mp 48844 3582 48885
intro 48886
* 45823 112
s 48888
* 48846 48889
= 48777 48890
imp 48891 89
all 48892
imp 48893 89
subst 4448 1 127 3582 4457
* 844 705
s 48896
* 48897 1
= 48898 5
imp 48899 89
all 48900
imp 48901 89
* 48807 46778
= 1 48840
* 47034 1
* 1 47034
= 48905 48906
spec 66 46778 3582
spec 48907 48807 48908
refl 48808
law 48910
subst 48904 48808 48903 48909 48911
* 2857 1
= 48913 48767
imp 48914 89
all 48915
imp 48916 89
= 48898 48889
imp 48918 89
all 48919
imp 48920 89
* 48889 5
= 48898 48922
imp 48923 89
all 48924
imp 48925 89
imp 48921 48926
* 1022 794
s 48928
* 48929 1
= 48930 17
imp 48931 89
all 48932
imp 48933 89
= 48930 69
imp 48935 89
all 48936
imp 48937 89
imp 48934 48938
all 48939
spec 264 44726 3582
spec 48940 48807 48941
spec 48927 46778 48942
* 44726 17
= 48944 48807
spec 48915 17 3582
mp 48945 48946 3582
intro 48947
mp 48917 48943 48948
subst 48902 48903 48808 48912 48949
subst 48894 127 1 48895 48950
mp 48844 3582 48951
intro 48952
mp 48839 48887 48953
intro 48954
dne 48955
subst 48806 48808 48812 48838 48956
intro 48957
gen 48958
mp 48798 48801 48959
intro 48960
mp 48788 3582 48961
intro 48962
gen 48963
mp 48697 3582 48964
intro 48965
dne 48966
mp 48776 3582 48967
intro 48968
gen 48969
mp 48700 48765 48970
intro 48971
dne 48972
mp 48693 3582 48973
intro 48974
gen 48975
mp 48627 48682 48976
intro 48977
dne 48978
intro 48979
intro 48980
gen 48981
mp 48642 48678 48982
mp 48630 48634 48983
intro 48984
intro 48985
gen 48986
gen 48987
mp 458 48623 48988
intro 48989
s 148
* 17 48991
+ 48992 5
* 112 48993
s 48994
= 48995 1
* 5 26923
* 1 48997
+ 2658 13955
+ 48998 48999
+ 51 49000
s 363
* 49002 48991
= 1 49003
= 49003 1
+ 51 13955
+ 51 2658
* 49006 49007
+ 51 13996
+ 51 28617
* 49009 49010
= 49011 1
+ 48998 13955
+ 49007 49013
* 5 47822
+ 49015 13996
+ 49010 49016
= 49017 1
+ 2658 49013
+ 51 49019
+ 28617 49016
+ 51 49021
= 49022 231
+ 49015 1
+ 28617 49024
+ 49015 28701
= 49025 49026
spec 29317 48998 29318
spec 49027 13955 49028
refl 49020
law 49030
subst 49023 49019 49000 49029 49031
+ 49010 1
+ 51 28701
= 49033 49034
spec 7103 2658 7104
spec 49035 49013 49036
subst 49018 49020 49001 49032 49037
* 51 49007
* 13955 49007
+ 49039 49040
* 51 49010
* 13996 49010
+ 49042 49043
= 49044 1
+ 49007 49040
+ 49010 49043
= 49047 49033
= 49043 1
+ 13955 48998
+ 1 13996
= 14008 49051
spec 15 13955 3582
spec 49052 48998 49053
* 13955 2658
+ 48086 49055
* 13996 51
* 13996 28617
+ 49057 49058
= 49059 1
+ 13955 49055
+ 13996 49058
= 49062 14008
= 49058 1
* 1 26923
* 5 49065
* 5 27714
* 17 49067
= 49068 1
* 64 26923
spec 36379 26923 36380
* 59 26923
* 69 27714
* 1 27714
= 49073 49074
refl 49072
law 49076
subst 49075 59 64 25363 49077
= 1 49073
spec 84 26923 40785
subst 49079 49072 49066 49080 49077
subst 49069 49072 49070 49078 49081
subst 49069 49070 48998 49071 49082
* 17 2658
* 5 49084
* 112 28617
* 17 49086
= 49087 70
= 49086 1
* 2658 17
* 28617 1
* 5 253
= 49091 49092
spec 85 17 22366
spec 49093 17 49094
* 70 17
* 148 112
= 49097 2648
spec 14433 1 14434
refl 49096
law 49100
subst 49098 70 2658 49099 49101
= 1 49097
spec 8616 1 8617
spec 14127 17 49104
subst 49103 49096 49084 49105 49101
subst 49089 49096 49090 49102 49106
subst 49089 49090 49065 49095 49107
refl 49085
law 49109
subst 49088 49084 49065 49108 49110
spec 15236 2658 15237
subst 49064 49085 49066 49111 49112
subst 49064 49066 48998 49083 49113
refl 49061
law 49115
subst 49063 49055 48998 49114 49116
+ 1 49058
= 49059 49118
spec 53 13955 3582
refl 49056
law 49121
subst 49119 48086 13955 49120 49122
subst 49060 49061 49050 49117 49123
* 13996 231
+ 49057 15234
= 49125 49126
* 3846 8
* 3846 5
+ 49129 32642
= 49128 49130
all 49131
spec 74 13955 3582
spec 49132 51 49133
spec 49127 2658 49134
subst 49049 49056 49050 49124 49135
subst 49049 49050 49013 49054 49136
refl 49046
law 49138
subst 49048 49040 49013 49137 49139
+ 1 49043
= 49044 49141
= 49042 1
* 51 2658
+ 4933 49144
+ 4933 31191
= 49146 1
+ 51 49144
+ 51 31191
= 49149 231
spec 56 2658 3582
refl 49148
law 49152
subst 49150 49144 2658 49151 49153
+ 1 31191
= 49146 49155
refl 49145
law 49157
subst 49156 4933 51 5010 49158
subst 49147 49148 49007 49154 49159
spec 7135 2658 7141
subst 49143 49145 49007 49160 49161
refl 49041
law 49163
subst 49142 49039 49007 49162 49164
subst 49045 49046 49014 49140 49165
* 49009 1
+ 55 15234
= 49167 49168
spec 3731 13955 3732
spec 49169 49007 49170
subst 49012 49041 49014 49166 49171
subst 49012 49014 49001 49038 49172
* 49006 417
* 49009 48991
= 49175 49167
= 48991 1
+ 2658 51
= 28701 28915
spec 15 2658 3582
spec 49179 51 49180
s 2658
+ 28617 51
= 1 49183
= 49183 1
+ 2658 0
s 49186
+ 28617 0
s 49188
= 49189 193
add0 2658
law 49191
refl 49187
law 49193
subst 49190 49186 2658 49192 49194
addS 2658 0
law 49196
subst 49185 49187 49182 49195 49197
refl 49178
law 49199
subst 49184 49178 49182 49198 49200
= 48991 193
refl 417
law 49203
subst 49202 70 2658 49099 49204
subst 49177 49182 49178 49201 49205
subst 49177 49178 49007 49181 49206
refl 49174
law 49208
subst 49176 417 49007 49207 49209
* 1 48991
= 49003 49211
= 49002 1
+ 13955 51
spec 49052 51 49053
s 13955
+ 13996 51
= 1 49217
= 49217 1
+ 13955 0
s 49220
+ 13996 0
s 49222
= 49223 193
add0 13955
law 49225
refl 49221
law 49227
subst 49224 49220 13955 49226 49228
addS 13955 0
law 49230
subst 49219 49221 49216 49229 49231
refl 49214
law 49233
subst 49218 49214 49216 49232 49234
= 49002 193
refl 422
law 49237
subst 49236 69 13955 14435 49238
subst 49213 49216 49214 49235 49239
subst 49213 49214 49006 49215 49240
refl 423
law 49242
subst 49212 422 49006 49241 49243
subst 49005 49174 49008 49210 49244
subst 49005 49008 49001 49173 49245
subst 49004 423 49001 49246 49243
+ 49000 51
+ 28617 13996
+ 49015 49249
+ 49250 51
= 49251 1
+ 51 48999
+ 48998 49253
+ 49015 231
+ 51 49024
= 49255 49256
* 17 47842
+ 49258 8
+ 49258 1
+ 5 49260
= 49259 49261
all 49262
spec 34 48998 3582
spec 49263 51 49264
spec 49257 48999 49265
+ 48999 51
+ 48998 49267
+ 49249 51
+ 49015 49269
= 49270 49024
= 49269 1
+ 2658 49006
+ 28617 231
= 49274 49034
spec 29317 51 29318
spec 49275 13955 49276
+ 2658 49214
+ 28617 49217
= 49279 28701
refl 49278
law 49281
subst 49280 49214 49006 49215 49282
+ 49249 1
+ 28617 14008
= 49284 49285
spec 28793 13955 28794
spec 49286 51 49287
subst 49272 49278 49273 49283 49288
subst 49272 49273 49253 49277 49289
refl 49268
law 49291
subst 49271 49267 49253 49290 49292
+ 49250 1
+ 49015 49284
= 49294 49295
+ 49258 5
+ 49297 1
= 49298 49259
all 49299
spec 23 48998 3582
spec 49300 48999 49301
spec 49296 51 49302
subst 49252 49268 49254 49293 49303
subst 49252 49254 49001 49266 49304
s 49000
= 1 49251
+ 49000 0
s 49308
+ 49250 0
s 49310
= 49311 193
add0 49000
law 49313
refl 49309
law 49315
subst 49312 49308 49000 49314 49316
addS 49000 0
law 49318
subst 49252 49309 49306 49317 49319
refl 49248
law 49321
subst 49307 49248 49306 49320 49322
= 48995 193
= 48994 1
* 1 13955
+ 49326 5
+ 1 49327
* 17 49328
* 5 13996
+ 49330 17
+ 5 49331
* 112 49332
= 49333 1
* 17 49327
+ 70 49335
* 112 49331
+ 148 49337
= 49338 1
+ 2658 49335
+ 28617 49337
= 49341 28701
= 49337 1
* 17 49326
+ 49344 69
* 112 49330
+ 49346 363
= 49347 1
+ 48998 69
+ 49015 363
= 49350 49024
refl 49349
law 49352
subst 49351 69 13955 14435 49353
+ 1 363
= 49347 49355
= 49346 1
* 17 13955
* 1 49358
* 5 48424
= 49360 59
= 48424 1
* 13955 17
spec 15236 17 15237
* 69 17
= 48430 2648
refl 49365
law 49367
subst 49366 69 13955 14435 49368
= 1 48430
spec 15249 17 15250
subst 49370 49365 49358 49371 49368
subst 49362 49365 49363 49369 49372
subst 49362 49363 48997 49364 49373
refl 49359
law 49375
subst 49361 49358 48997 49374 49376
* 2658 13955
spec 49093 13955 49094
* 70 13955
* 148 13996
= 49381 47821
refl 49380
law 49383
subst 49382 70 2658 49099 49384
= 1 49381
spec 14127 13955 49104
subst 49386 49380 49344 49387 49384
subst 49357 49380 49378 49385 49388
subst 49357 49378 49359 49379 49389
subst 49357 49359 48998 49377 49390
refl 49345
law 49392
subst 49356 49344 48998 49391 49393
subst 49348 49349 49013 49354 49394
+ 49330 1
* 112 49396
+ 49346 253
= 49397 49398
spec 9405 49326 9406
spec 49399 5 49400
subst 49343 49345 49013 49395 49401
refl 49340
law 49403
subst 49342 49335 49013 49402 49404
+ 1 49337
= 49338 49406
refl 49336
law 49408
subst 49407 70 2658 49099 49409
subst 49339 49340 49019 49405 49410
spec 9405 1 9406
spec 3661 49327 49412
subst 49334 49336 49019 49411 49413
subst 49334 49019 49000 49029 49414
= 48994 253
= 48993 1
+ 49327 1
+ 49331 5
= 49419 1
+ 49326 13
+ 49330 8
+ 5 49396
= 49422 49423
* 17 3846
+ 49425 8
+ 49425 1
+ 5 49427
= 49426 49428
all 49429
spec 34 49326 3582
spec 49430 1 49431
spec 49424 5 49432
+ 49326 8
+ 49330 18
= 49435 49396
refl 49434
law 49437
subst 49436 8 13 27561 49438
+ 49331 1
+ 49330 25
= 49440 49441
+ 49425 5
+ 49443 1
= 49444 49426
all 49445
spec 23 49326 3582
spec 49446 5 49447
spec 49442 1 49448
subst 49420 49434 49421 49439 49449
subst 49420 49421 49328 49433 49450
= 48993 13
= 48992 1
* 5 49007
* 17 49010
= 49455 1
+ 5 49326
spec 25352 49326 25353
* 5 2658
+ 3645 49459
* 17 28617
+ 3647 49461
= 49462 1
+ 5 49459
+ 17 49461
= 49465 25
= 49461 1
* 64 17
spec 36379 17 36380
* 59 17
* 69 112
= 49471 2648
refl 49470
law 49473
subst 49472 59 64 25363 49474
= 1 49471
spec 84 17 40785
subst 49476 49470 49459 49477 49474
subst 49467 49470 49468 49475 49478
subst 49467 49468 49326 49469 49479
refl 49464
law 49481
subst 49466 49459 49326 49480 49482
+ 1 49461
= 49462 49484
refl 49460
law 49486
subst 49485 3645 5 3652 49487
subst 49463 49464 49457 49483 49488
spec 3658 2658 3664
subst 49456 49460 49457 49489 49490
subst 49456 49457 49327 49458 49491
= 48992 70
refl 418
law 49494
subst 49493 417 49007 49207 49495
subst 49453 49454 49327 49492 49496
refl 419
law 49498
subst 49452 418 49327 49497 49499
subst 49417 49418 49328 49451 49500
refl 420
law 49502
subst 49416 419 49328 49501 49503
subst 49325 49329 49000 49415 49504
refl 421
law 49506
subst 49324 420 49000 49505 49507
subst 48996 49306 49248 49323 49508
subst 48996 49248 49001 49305 49509
subst 48996 49001 423 49247 49510
gen 49511
gen 49512
gen 49513
mp 427 48990 49514
intro 49515
* 3423 5
* 44726 1
s 49518
= 49517 49519
imp 49520 89
all 49521
imp 49522 89
imp 49523 89
all 49524
imp 49525 89
= 58 379
imp 49527 89
all 49528
spec 45539 193 3582
spec 235 1 3582
mp 235 49530 49531
imp 650 186
imp 45421 49533
spec 48664 17 48665
spec 49534 112 49535
+ 193 5
= 49537 17
spec 436 5 3582
+ 6 17
= 49540 1
+ 168 5
= 1 49542
= 49542 1
+ 26109 5
= 49545 1
+ 51 18
= 49547 231
refl 7101
law 49549
subst 49548 8 13 27561 49550
+ 26109 1
= 49552 25072
spec 7103 5 7104
spec 49553 1 49554
subst 49546 7101 27481 49551 49555
= 49542 13
refl 7
law 49558
subst 49557 6 3727 26295 49559
subst 49544 7100 27481 49556 49560
subst 49543 7 27481 49561 49559
+ 231 5
spec 7102 5 25311
= 49540 42
refl 49537
law 49566
subst 49565 193 231 25453 49567
subst 49541 49563 27481 49564 49568
subst 49541 27481 7 49562 49569
subst 49541 7 17 3582 49570
mp 49538 49539 49571
intro 49572
mp 438 49536 49573
mp 1311 49574 3582
mp 3487 49532 49575
* 5029 5
s 48913
= 49577 49578
imp 49579 89
all 49580
imp 49581 89
imp 49582 89
all 49583
imp 49584 89
* 3423 1
* 3422 3422
* 3422 49587
s 49588
= 49586 49589
imp 49590 89
all 49591
= 231 3422
imp 49593 89
all 49594
imp 49595 89
spec 361 395 3582
spec 43164 379 43165
mp 4487 49598 43167
mp 3999 49599 3582
mp 49596 49597 49600
* 3274 5
s 48898
= 49602 49603
imp 49604 89
all 49605
imp 49606 89
imp 49607 89
all 49608
imp 49609 89
* 576 5028
* 32183 49611
+ 49612 5
* 5029 49613
= 49614 49578
imp 49615 89
all 49616
imp 49617 89
* 298 3422
* 2588 49619
+ 49620 1
spec 49608 49621 3582
* 3423 49621
* 44726 49620
s 49624
= 49623 49625
spec 49616 49620 3582
= 49614 1
* 3423 49620
+ 49629 49586
* 5029 49612
+ 49631 49577
= 49632 1
+ 49629 49589
* 5028 5028
* 5028 49635
s 49636
+ 49631 49637
= 49638 1
* 528 49620
s 49640
+ 49629 49641
* 44664 49612
s 49643
+ 49631 49644
= 49645 1
+ 3423 528
* 49647 49620
s 49648
+ 5029 44664
* 49650 49612
s 49651
* 1 49612
s 49653
= 49652 49654
= 1 2857
= 2857 1
+ 298 168
* 49658 527
s 49659
+ 576 298
* 49661 534
s 49662
= 49663 1
+ 3422 528
s 49665
= 1 49650
+ 5029 1
+ 5028 1
s 49669
= 49668 49670
spec 11 3422 3582
spec 49671 528 49672
refl 49647
law 49674
subst 49667 49647 49666 49673 49675
= 49663 193
* 49661 1
+ 586 303
= 49678 49679
+ 578 5
* 49681 1
+ 3765 59
= 49682 49683
all 49684
spec 80 298 3582
spec 49685 168 49686
spec 49680 527 49687
refl 49660
law 49689
subst 49677 49659 49665 49688 49690
subst 49664 49666 49647 49676 49691
s 7250
= 2857 49693
s 1701
= 1 49661
addS 298 17
law 49697
refl 49658
law 49699
subst 49696 49658 49695 49698 49700
= 578 193
= 1 9562
refl 1701
law 49704
subst 49703 1701 127 3582 49705
refl 576
law 49707
subst 49702 127 1701 49706 49708
subst 3668 49695 49658 49701 49709
refl 44726
law 49711
subst 49694 576 49658 49710 49712
subst 49657 49660 49647 49692 49713
subst 49656 44726 49647 49714 49712
refl 49649
law 49716
subst 49655 49647 44726 49715 49717
+ 49629 49640
s 49719
+ 49631 49643
s 49721
= 49722 193
= 1 49651
* 49650 1
* 5029 1
* 44664 1
+ 49726 49727
= 49725 49728
+ 3274 5
* 49730 1
* 3274 1
+ 49732 59
= 49731 49733
all 49734
spec 80 3423 3582
spec 49735 528 49736
spec 49729 49620 49737
refl 49648
law 49739
subst 49724 49648 49719 49738 49740
refl 49720
law 49742
subst 49723 49719 49648 49741 49743
addS 49629 49640
law 49745
subst 49646 49720 49649 49744 49746
subst 49646 49649 49625 49718 49747
+ 49631 193
= 49638 49749
= 1 49643
= 49643 1
* 168 2588
* 527 49619
* 49753 49754
* 534 49611
* 1 49756
= 49757 49636
* 298 32183
= 1 49759
= 49759 1
* 298 753
* 576 3546
= 49763 586
refl 49762
law 49765
subst 49764 753 527 3582 49766
+ 49330 28617
+ 13955 49768
+ 5 49769
= 1 49763
= 49763 1
+ 5 13955
* 31075 49773
* 3640 47824
= 49775 1
+ 49773 49768
+ 47824 1
+ 17 14008
= 49778 49779
spec 25123 13955 25124
spec 49780 49768 49781
* 51 49773
* 112 49773
+ 49783 49784
* 51 47824
* 127 47824
+ 49786 49787
= 49788 1
+ 49773 49784
+ 47824 49787
= 49791 49778
= 49787 1
+ 28617 49330
+ 1 28788
= 29314 49795
spec 15 28617 3582
spec 49796 49330 49797
* 112 13955
+ 148 49799
* 127 13996
+ 146 49801
= 49802 1
+ 28617 49799
+ 28788 49801
= 49805 29314
= 49801 1
* 5 363
* 17 3454
= 49809 70
refl 49808
law 49811
subst 49810 363 13996 48142 49812
* 28617 17
* 28788 1
* 17 3627
= 49815 49816
spec 14128 112 14129
spec 49817 17 49818
* 148 17
* 146 112
= 49821 2648
refl 49820
law 49823
subst 49822 148 28617 30885 49824
= 1 49821
* 146 1
* 127 70
= 49827 49828
spec 11099 5 11100
spec 49829 17 49830
subst 49826 49820 49799 49831 49824
subst 49807 49820 49814 49825 49832
subst 49807 49814 49808 49819 49833
subst 49807 49808 49330 49813 49834
refl 49804
law 49836
subst 49806 49799 49330 49835 49837
+ 1 49801
= 49802 49839
refl 49800
law 49841
subst 49840 148 28617 30885 49842
subst 49803 49804 49794 49838 49843
* 127 25
+ 146 3627
= 49845 49846
spec 3898 5 3899
spec 49847 13955 49848
subst 49793 49800 49794 49844 49849
subst 49793 49794 49768 49798 49850
refl 49790
law 49852
subst 49792 49784 49768 49851 49853
+ 1 49787
= 49788 49855
= 49786 1
+ 734 13999
+ 2805 14002
= 49859 1
+ 5 13999
+ 17 14002
= 49862 25
refl 49861
law 49864
subst 49863 13999 13955 14404 49865
= 49859 24389
refl 49858
law 49868
subst 49867 734 5 3719 49869
subst 49860 49861 49773 49866 49870
spec 25236 13955 25237
subst 49857 49858 49773 49871 49872
refl 49785
law 49874
subst 49856 49783 49773 49873 49875
subst 49789 49790 49777 49854 49876
spec 31753 49773 31754
subst 49776 49785 49777 49877 49878
subst 49776 49777 49770 49782 49879
* 31075 753
* 3640 3546
= 49882 31751
* 26109 5
* 31075 17
= 49885 1
+ 734 69
+ 2805 363
= 49888 1
+ 5 69
+ 17 363
= 49891 25
refl 49890
law 49893
subst 49892 69 13955 14435 49894
= 49888 49355
refl 49887
law 49897
subst 49896 734 5 3719 49898
subst 49889 49890 49773 49895 49899
= 48582 48584
spec 3731 17 3732
spec 49901 5 49902
subst 49886 49887 49773 49900 49903
= 3546 2658
refl 753
law 49906
subst 49905 168 26109 34773 49907
subst 5068 49884 49773 49904 49908
refl 49881
law 49910
subst 49883 753 49773 49909 49911
* 1 3546
= 49763 49913
subst 49914 298 31075 31698 49766
subst 49772 49881 49774 49912 49915
subst 49772 49774 49770 49880 49916
subst 49771 49762 49770 49917 49766
+ 5 28617
* 26109 49919
+ 17 28788
* 31075 49921
= 49922 1
+ 13955 49330
+ 49919 49924
+ 13996 49425
+ 49921 49926
= 49927 1
+ 28617 49924
+ 5 49929
+ 28788 49926
+ 17 49931
= 49932 25
= 49931 1
+ 13955 49794
+ 28788 49425
+ 13996 49936
= 49937 14008
refl 49935
law 49939
subst 49938 49794 49768 49798 49940
+ 28788 14008
+ 13996 29314
= 49942 49943
spec 31139 13955 31140
spec 49944 49330 49945
subst 49934 49935 49769 49941 49946
refl 49930
law 49948
subst 49933 49929 49769 49947 49949
+ 49921 1
= 49951 31137
spec 25123 28617 25124
spec 49952 49924 49953
subst 49928 49930 49770 49950 49954
* 51 49919
* 17 49919
+ 49956 49957
* 51 49921
* 112 49921
+ 49959 49960
= 49961 1
+ 49919 49957
+ 49921 49960
= 49964 49951
= 49960 1
+ 69 49461
* 112 28788
+ 363 49968
= 49969 1
+ 13955 49461
+ 13996 49968
= 49972 14008
= 49968 1
* 13955 112
spec 15236 112 15237
* 363 127
= 49977 2646
refl 49471
law 49979
subst 49978 69 13955 14435 49980
= 1 49977
spec 15249 112 15250
subst 49982 49471 49461 49983 49980
subst 49974 49471 49975 49981 49984
subst 49974 49975 49330 49976 49985
refl 49971
law 49987
subst 49973 49461 49330 49986 49988
+ 1 49968
= 49969 49990
refl 49967
law 49992
subst 49991 69 13955 14435 49993
subst 49970 49971 49924 49989 49994
spec 15491 28617 15492
subst 49966 49967 49924 49995 49996
refl 49963
law 49998
subst 49965 49957 49924 49997 49999
+ 1 49960
= 49961 50001
= 49959 1
+ 734 31191
+ 2805 31193
= 50005 1
+ 5 31191
+ 17 31193
= 50008 25
refl 50007
law 50010
subst 50009 31191 28617 31199 50011
= 50005 31203
refl 50004
law 50014
subst 50013 734 5 3719 50015
subst 50006 50007 49919 50012 50016
spec 25236 28617 25237
subst 50003 50004 49919 50017 50018
refl 49958
law 50020
subst 50002 49956 49919 50019 50021
subst 49962 49963 49925 50000 50022
spec 49901 49919 49902
subst 49923 49958 49925 50023 50024
subst 49923 49925 49770 49955 50025
* 26109 2588
* 31075 32183
= 50028 48582
= 32183 1
* 31075 5
* 3640 17
= 50032 1
+ 734 148
+ 2805 146
= 50035 1
+ 5 148
+ 17 146
= 50038 25
refl 50037
law 50040
subst 50039 148 28617 30885 50041
= 50035 30889
refl 50034
law 50044
subst 50043 734 5 3719 50045
subst 50036 50037 49919 50042 50046
spec 31753 5 31754
subst 50033 50034 49919 50047 50048
= 32183 2658
refl 2588
law 50051
subst 50050 298 31075 31698 50052
subst 50030 50031 49919 50049 50053
refl 50027
law 50055
subst 50029 2588 49919 50054 50056
* 1 32183
= 49759 50058
refl 49753
law 50060
subst 50059 168 26109 34773 50061
subst 49761 50027 49920 50057 50062
subst 49761 49920 49770 50026 50063
subst 49761 49770 49762 49918 50064
subst 49761 49762 3422 49767 50065
subst 49760 49753 3422 50066 50061
* 5028 1
= 50068 49636
= 1 49756
= 49756 1
* 527 298
* 50072 3422
* 534 576
* 50074 5028
* 1 5028
= 50075 50076
spec 7251 298 7252
refl 50073
law 50079
subst 50077 50072 3422 50078 50080
= 1 50075
* 50074 1
* 534 586
= 50083 50084
spec 8634 298 8635
spec 50085 3422 50086
subst 50082 50073 49754 50087 50080
subst 50071 50073 49587 50081 50088
refl 49754
law 50090
subst 50070 49754 49587 50089 50091
refl 49588
law 50093
subst 50069 49587 49754 50092 50094
subst 49758 3422 49753 50067 50095
* 32183 1
* 44664 50097
* 49759 7249
= 50098 50099
* 44710 59
* 583 7268
= 50101 50102
all 50103
* 3633 59
* 952 70
= 50105 50106
all 50107
all 50108
spec 369 168 3582
spec 50109 527 50110
spec 50104 2588 50111
spec 50100 49619 50112
subst 49752 49755 49588 50096 50113
refl 49640
law 50115
subst 49751 49640 49588 50114 50116
refl 49634
law 50118
subst 49750 49588 49640 50117 50119
subst 49639 49642 49625 49748 50120
+ 49631 1
= 49632 50122
refl 49630
law 50124
subst 50123 49586 49589 3582 50125
subst 49633 49634 49625 50121 50126
+ 49612 1
* 5029 50128
+ 49631 49726
= 50129 50130
* 3274 8
+ 49602 49732
= 50132 50133
all 50134
spec 74 3423 3582
spec 50135 49620 50136
spec 50131 1 50137
subst 49628 49630 49625 50127 50138
mp 49626 49627 50139
intro 50140
mp 49618 49622 50141
intro 50142
mp 49610 3582 50143
intro 50144
gen 50145
mp 49592 49601 50146
intro 50147
dne 50148
mp 49585 3582 50149
intro 50150
gen 50151
mp 49529 49576 50152
intro 50153
dne 50154
mp 49526 3582 50155
intro 50156
gen 50157
mp 393 3582 50158
intro 50159
dne 50160
intro 50161
intro 50162
intro 50163
intro 50164
gen 50165
gen 50166
gen 50167
gen 50168
mp 416 49516 50169
intro 50170
* 3454 69
= 50172 1
* 112 83
* 112 69
* 127 50175
= 50176 1
* 112 36378
* 146 148
= 1 50179
spec 49829 70 49830
refl 365
law 50182
subst 50180 365 50178 50181 50183
= 50176 3627
= 50175 1
* 17 148
= 1 50187
= 50187 1
= 50187 70
refl 36378
law 50191
subst 50190 70 2658 49099 50192
subst 50189 49459 49326 49480 50193
subst 50188 36378 49326 50194 50192
* 17 64
= 49799 1
= 49808 59
refl 30644
law 50199
subst 50198 69 13955 14435 50200
* 2658 5
spec 49093 5 49094
* 70 5
= 49820 2658
refl 50204
law 50206
subst 50205 70 2658 49099 50207
= 1 49820
spec 14127 5 49104
subst 50209 50204 50196 50210 50207
subst 50197 50204 50202 50208 50211
subst 50197 50202 30644 50203 50212
subst 50197 30644 49326 50201 50213
= 50175 253
refl 83
law 50216
subst 50215 59 64 25363 50217
subst 50186 50196 49326 50214 50218
subst 50186 49326 36378 50195 50219
refl 50174
law 50221
subst 50185 83 36378 50220 50222
subst 50177 50178 365 50184 50223
spec 48439 59 48440
subst 50173 50174 365 50224 50225
gen 50226
gen 50227
gen 50228
gen 50229
mp 370 50171 50230
intro 50231
spec 352 1 3582
mp 244 50233 3582
* 17 26923
s 50235
= 979 50236
imp 50237 89
all 50238
imp 50239 89
s 59
* 6 50241
= 50242 356
spec 50238 50241 3582
s 64
* 193 50245
* 1 26886
s 50247
= 50246 50248
subst 4785 5 193 3582 4931
* 6 5
s 50251
* 44369 50252
= 50253 1
+ 26886 50247
+ 26886 50255
+ 26886 50256
+ 1 50257
+ 1 50258
+ 1 50259
+ 51 50260
+ 51 50261
* 193 193
* 193 50263
s 50264
* 6 6
* 6 50266
s 50267
= 1 50268
= 50268 1
+ 50261 51
+ 354 355
+ 354 50272
+ 354 50273
+ 5 50274
+ 5 50275
+ 5 50276
+ 51 50277
+ 50278 51
= 50279 1
+ 50260 51
+ 51 50281
+ 50277 51
+ 51 50283
= 50284 231
= 50283 1
+ 51 50259
+ 1 50287
spec 24945 50259 24947
+ 50259 51
+ 1 50290
+ 50276 51
+ 5 50292
= 50293 8
= 50292 1
+ 51 50258
+ 1 50296
spec 24945 50258 24947
+ 50258 51
+ 1 50299
+ 50275 51
+ 5 50301
= 50302 8
= 50301 1
+ 51 50257
+ 1 50305
spec 24945 50257 24947
+ 50257 51
+ 1 50308
+ 50274 51
+ 5 50310
= 50311 8
= 50310 1
+ 51 50256
+ 26886 50314
+ 354 231
+ 51 26961
= 50316 50317
+ 5 27711
= 27077 50319
all 50320
spec 34 26886 3582
spec 50321 51 50322
spec 50318 50256 50323
+ 50256 51
+ 26886 50325
+ 50273 51
+ 354 50327
= 50328 26961
= 50327 1
+ 51 50255
+ 26886 50331
spec 50318 50255 50323
+ 50255 51
+ 26886 50334
+ 50272 51
+ 354 50336
= 50337 26961
= 50336 1
+ 51 50247
+ 26886 50340
spec 50318 50247 50323
+ 50247 51
+ 26886 50343
+ 355 51
+ 354 50345
= 50346 26961
+ 355 1
+ 1 355
= 50348 50349
spec 15 50247 3582
spec 50350 51 50351
refl 50344
law 50353
subst 50347 50343 50340 50352 50354
+ 50272 1
+ 354 50348
= 50356 50357
spec 27079 50247 27080
spec 50358 51 50359
subst 50339 50344 50341 50355 50360
subst 50339 50341 50331 50342 50361
refl 50335
law 50363
subst 50338 50334 50331 50362 50364
+ 50273 1
+ 354 50356
= 50366 50367
spec 27079 50255 27080
spec 50368 51 50369
subst 50330 50335 50332 50365 50370
subst 50330 50332 50314 50333 50371
refl 50326
law 50373
subst 50329 50325 50314 50372 50374
+ 50274 1
+ 354 50366
= 50376 50377
spec 27079 50256 27080
spec 50378 51 50379
subst 50313 50326 50315 50375 50380
subst 50313 50315 50305 50324 50381
refl 50309
law 50383
subst 50312 50308 50305 50382 50384
+ 50275 1
+ 5 50376
= 50386 50387
spec 22 50257 22029
spec 50388 51 50389
subst 50304 50309 50306 50385 50390
subst 50304 50306 50296 50307 50391
refl 50300
law 50393
subst 50303 50299 50296 50392 50394
+ 50276 1
+ 5 50386
= 50396 50397
spec 22 50258 22029
spec 50398 51 50399
subst 50295 50300 50297 50395 50400
subst 50295 50297 50287 50298 50401
refl 50291
law 50403
subst 50294 50290 50287 50402 50404
+ 50277 1
+ 5 50396
= 50406 50407
spec 22 50259 22029
spec 50408 51 50409
subst 50286 50291 50288 50405 50410
subst 50286 50288 50261 50289 50411
refl 50282
law 50413
subst 50285 50281 50261 50412 50414
+ 50278 1
+ 51 50406
= 50416 50417
spec 7103 50260 7104
spec 50418 51 50419
subst 50280 50282 50262 50415 50420
s 50261
= 1 50279
+ 50261 0
s 50424
+ 50278 0
s 50426
= 50427 193
add0 50261
law 50429
refl 50425
law 50431
subst 50428 50424 50261 50430 50432
addS 50261 0
law 50434
subst 50280 50425 50422 50433 50435
refl 50271
law 50437
subst 50423 50271 50422 50436 50438
= 50268 193
= 50267 1
+ 1 29488
+ 51 50442
* 231 50443
+ 51 27588
* 3727 50445
= 50446 1
+ 1 50256
+ 50443 50448
+ 5 50273
+ 50445 50450
= 50451 1
+ 50442 50448
+ 51 50453
+ 27588 50450
+ 51 50455
= 50456 231
= 50455 1
+ 29488 50448
+ 1 50459
+ 27587 50450
+ 5 50461
= 50462 8
= 50461 1
+ 26886 50448
+ 1 50465
+ 354 50450
+ 5 50467
= 50468 8
+ 354 8
= 50470 29820
spec 50321 1 50322
spec 50471 50256 50472
refl 50466
law 50474
subst 50469 50465 50258 50473 50475
spec 29821 50448 29822
subst 50464 50466 50259 50476 50477
refl 50460
law 50479
subst 50463 50459 50259 50478 50480
+ 27588 1
+ 5 29819
= 50482 50483
spec 22 29488 22029
spec 50484 50448 50485
subst 50458 50460 50260 50481 50486
refl 50454
law 50488
subst 50457 50453 50260 50487 50489
+ 50445 1
+ 51 50482
= 50491 50492
spec 7103 50442 7104
spec 50493 50448 50494
subst 50452 50454 50261 50490 50495
* 51 50443
* 1 50443
+ 50497 50498
* 51 50445
* 5 50445
+ 50500 50501
= 50502 1
+ 50443 50498
+ 50445 50501
= 50505 50491
= 50501 1
* 1 50442
+ 52 50508
* 5 27588
+ 3645 50510
= 50511 1
+ 1 50508
+ 5 50510
= 50514 8
= 50510 1
* 1 29488
+ 26886 50517
* 5 27587
+ 354 50519
= 50520 26961
spec 28294 26886 28296
refl 50518
law 50523
subst 50521 50517 50255 50522 50524
spec 28294 29488 28296
subst 50516 50518 50256 50525 50526
refl 50513
law 50528
subst 50515 50508 50256 50527 50529
+ 1 50510
= 50511 50531
refl 50509
law 50533
subst 50532 52 1 28303 50534
subst 50512 50513 50448 50530 50535
spec 28308 50442 28309
subst 50507 50509 50448 50536 50537
refl 50504
law 50539
subst 50506 50498 50448 50538 50540
+ 1 50501
= 50502 50542
= 50500 1
* 51 50442
+ 4933 50545
* 51 27588
+ 4933 50547
= 50548 1
+ 51 50545
+ 51 50547
= 50551 231
= 50547 1
* 51 29488
+ 55 50554
* 51 27587
+ 734 50556
= 50557 1
+ 1 50554
+ 5 50556
= 50560 8
= 50556 1
* 51 26886
+ 55 50563
* 51 354
+ 734 50565
= 50566 1
+ 1 50563
+ 5 50565
= 50569 8
spec 56 26886 3582
refl 50568
law 50572
subst 50570 50563 26886 50571 50573
+ 1 50565
= 50566 50575
refl 50564
law 50577
subst 50576 55 1 22476 50578
subst 50567 50568 29488 50574 50579
spec 7138 26886 24395
subst 50562 50564 29488 50580 50581
refl 50559
law 50583
subst 50561 50554 29488 50582 50584
+ 1 50556
= 50557 50586
refl 50555
law 50588
subst 50587 55 1 22476 50589
subst 50558 50559 50442 50585 50590
spec 7138 29488 24395
subst 50553 50555 50442 50591 50592
refl 50550
law 50594
subst 50552 50545 50442 50593 50595
+ 1 50547
= 50548 50597
refl 50546
law 50599
subst 50598 4933 51 5010 50600
subst 50549 50550 50443 50596 50601
spec 7135 50442 7141
subst 50544 50546 50443 50602 50603
refl 50499
law 50605
subst 50543 50497 50443 50604 50606
subst 50503 50504 50449 50541 50607
spec 3731 1 3732
spec 3730 50443 50609
subst 50447 50499 50449 50608 50610
subst 50447 50449 50261 50496 50611
* 231 50263
* 3727 50266
= 50614 3728
= 50266 1
* 231 231
* 3727 3727
= 50618 1
+ 231 29488
spec 7102 29488 25311
+ 7133 29545
+ 25315 29546
= 50623 1
+ 231 29545
+ 3727 29546
= 50626 7100
refl 50625
law 50628
subst 50627 29545 29488 29556 50629
+ 1 29546
= 50623 50631
refl 50622
law 50633
subst 50632 7133 231 25417 50634
subst 50624 50625 50620 50630 50635
spec 3730 231 50609
subst 50619 50622 50620 50636 50637
subst 50619 50620 50443 50621 50638
* 231 193
* 3727 6
= 50641 3728
refl 50640
law 50643
subst 50642 193 231 25453 50644
= 50266 25457
refl 50263
law 50647
subst 50646 193 231 25453 50648
subst 50616 50640 50617 50645 50649
subst 50616 50617 50443 50639 50650
refl 50613
law 50652
subst 50615 50263 50443 50651 50653
* 1 50266
= 50267 50655
refl 50264
law 50657
subst 50656 193 231 25453 50658
subst 50441 50613 50444 50654 50659
subst 50441 50444 50261 50612 50660
refl 50265
law 50662
subst 50440 50264 50261 50661 50663
subst 50270 50422 50271 50439 50664
subst 50270 50271 50262 50421 50665
subst 50269 50265 50262 50666 50663
+ 51 231
+ 51 29488
* 50668 50669
+ 51 3727
+ 51 27587
* 50671 50672
= 50673 1
+ 1 50448
+ 51 50675
+ 50669 50676
+ 5 50450
+ 51 50678
+ 50672 50679
= 50680 1
+ 29488 50676
+ 51 50682
+ 27587 50679
+ 51 50684
= 50685 231
= 50684 1
+ 26886 50676
+ 1 50688
+ 354 50679
+ 5 50690
= 50691 8
= 50690 1
+ 26886 50675
+ 51 50694
+ 354 50678
+ 51 50696
= 50697 231
= 50696 1
spec 50471 50448 50472
subst 50699 50466 50259 50476 50700
refl 50695
law 50702
subst 50698 50694 50259 50701 50703
spec 50318 50675 50323
subst 50693 50695 50287 50704 50705
refl 50689
law 50707
subst 50692 50688 50287 50706 50708
spec 29821 50676 29822
subst 50687 50689 50288 50709 50710
subst 50687 50288 50261 50289 50711
refl 50683
law 50713
subst 50686 50682 50261 50712 50714
+ 50672 1
+ 51 29819
= 50716 50717
spec 7103 29488 7104
spec 50718 50676 50719
subst 50681 50683 50262 50715 50720
* 51 50669
* 231 50669
+ 50722 50723
* 51 50672
* 3727 50672
+ 50725 50726
= 50727 1
+ 50669 50723
+ 50672 50726
= 50730 50716
= 50726 1
+ 1 50255
+ 50669 50733
+ 5 50272
+ 50672 50735
= 50736 1
+ 29488 50733
+ 51 50738
+ 27587 50735
+ 51 50740
= 50741 231
= 50740 1
+ 26886 50733
+ 1 50744
+ 354 50735
+ 5 50746
= 50747 8
spec 50471 50255 50472
refl 50745
law 50750
subst 50748 50744 50448 50749 50751
spec 29821 50733 29822
subst 50743 50745 50675 50752 50753
refl 50739
law 50755
subst 50742 50738 50675 50754 50756
spec 50718 50733 50719
subst 50737 50739 50676 50757 50758
* 1 50669
+ 50722 50760
* 5 50672
+ 50725 50762
= 50763 1
+ 50669 50760
+ 50672 50762
= 50766 50716
= 50762 1
+ 52 50517
+ 3645 50519
= 50770 1
+ 1 50517
+ 5 50519
= 50773 8
refl 50772
law 50775
subst 50774 50517 50255 50522 50776
+ 1 50519
= 50770 50778
refl 50769
law 50780
subst 50779 52 1 28303 50781
subst 50771 50772 50733 50777 50782
spec 28308 29488 28309
subst 50768 50769 50733 50783 50784
refl 50765
law 50786
subst 50767 50760 50733 50785 50787
+ 1 50762
= 50763 50789
= 50725 1
+ 4933 50554
+ 4933 50556
= 50793 1
+ 51 50554
+ 51 50556
= 50796 231
refl 50795
law 50798
subst 50797 50554 29488 50582 50799
= 50793 50586
refl 50792
law 50802
subst 50801 4933 51 5010 50803
subst 50794 50795 50669 50800 50804
spec 7135 29488 7141
subst 50791 50792 50669 50805 50806
refl 50761
law 50808
subst 50790 50722 50669 50807 50809
subst 50764 50765 50734 50788 50810
spec 3730 50669 50609
subst 50732 50761 50734 50811 50812
subst 50732 50734 50676 50759 50813
refl 50729
law 50815
subst 50731 50723 50676 50814 50816
+ 1 50726
= 50727 50818
refl 50724
law 50820
subst 50819 50722 50669 50807 50821
subst 50728 50729 50677 50817 50822
* 50671 1
+ 55 3728
= 50824 50825
spec 3731 231 3732
spec 50826 50669 50827
subst 50674 50724 50677 50823 50828
subst 50674 50677 50262 50721 50829
* 193 1
s 50831
* 50668 50832
* 50671 50252
= 50834 50824
= 50252 1
+ 29488 51
+ 27587 51
= 50838 1
+ 51 26886
+ 1 50840
spec 24945 26886 24947
+ 26886 51
+ 1 50843
+ 354 51
+ 5 50845
= 50846 8
= 26961 29550
spec 15 26886 3582
spec 50848 51 50849
refl 50844
law 50851
subst 50847 50843 50840 50850 50852
spec 29821 51 29822
subst 50839 50844 50841 50853 50854
subst 50839 50841 50669 50842 50855
s 29488
= 1 50838
+ 29488 0
s 50859
+ 27587 0
s 50861
= 50862 193
add0 29488
law 50864
refl 50860
law 50866
subst 50863 50859 29488 50865 50867
addS 29488 0
law 50869
subst 50839 50860 50857 50868 50870
refl 50837
law 50872
subst 50858 50837 50857 50871 50873
= 50252 193
= 50251 1
* 231 1
* 3727 5
= 50878 1
+ 55 26886
+ 734 354
= 50881 29550
refl 50880
law 50883
subst 50882 55 1 22476 50884
spec 3730 1 50609
subst 50879 50880 29488 50885 50886
= 50251 64
refl 50831
law 50889
subst 50888 193 231 25453 50890
subst 50876 50877 29488 50887 50891
refl 50832
law 50893
subst 50875 50831 29488 50892 50894
subst 50836 50857 50837 50874 50895
subst 50836 50837 50669 50856 50896
refl 50833
law 50898
subst 50835 50832 50669 50897 50899
* 1 50252
= 50253 50901
= 44369 1
+ 231 51
+ 3727 51
= 50905 1
+ 51 12282
+ 51 25435
= 50908 231
refl 50907
law 50910
subst 50909 12282 231 25434 50911
spec 7102 51 25311
subst 50906 50907 50668 50912 50913
s 231
= 1 50905
+ 231 0
s 50917
+ 3727 0
s 50919
= 50920 193
add0 231
law 50922
refl 50918
law 50924
subst 50921 50917 231 50923 50925
addS 231 0
law 50927
subst 50906 50918 50915 50926 50928
refl 50904
law 50930
subst 50916 50904 50915 50929 50931
= 44369 193
refl 18094
law 50934
subst 50933 193 231 25453 50935
subst 50903 50915 50904 50932 50936
subst 50903 50904 50668 50914 50937
* 18094 50832
refl 50939
law 50940
subst 50902 18094 50668 50938 50941
subst 50254 50833 50670 50900 50942
subst 50254 50670 50262 50830 50943
subst 50254 50262 50265 50667 50944
subst 50249 193 5 50250 50945
mp 50243 50244 50946
intro 50947
mp 50240 3582 50948
intro 50949
gen 50950
mp 196 50234 50951
intro 50952
dne 50953
intro 50954
gen 50955
mp 362 50232 50956
intro 50957
spec 3601 1 3602
mp 244 50959 3582
mp 3599 50960 37239
intro 50961
mp 192 37251 50962
intro 50963
gen 50964
mp 353 50958 50965
intro 50966
imp 331 89
all 50968
= 46005 17
imp 50970 89
all 50971
imp 50972 89
imp 50973 89
imp 631 50974
imp 50975 89
imp 50976 89
all 50977
imp 50978 89
* 193 5
spec 315 50980 3582
spec 50979 17 50981
imp 639 89
all 50983
imp 50984 89
spec 50983 1 3582
imp 46012 639
* 396 1
+ 50988 5
= 50989 527
imp 50990 89
all 50991
imp 50992 89
imp 50993 89
imp 43883 50994
imp 50995 89
imp 50996 43892
all 50997
= 324 534
imp 50999 89
all 51000
imp 51001 89
imp 51002 89
imp 322 51003
imp 51004 89
= 534 333
imp 51006 89
all 51007
imp 51008 89
imp 51009 89
imp 322 51010
imp 51011 89
imp 51005 51012
all 51013
all 51014
spec 344 112 3582
spec 51015 17 51016
spec 50998 5 51017
spec 50987 1 51018
mp 331 51019 3582
mp 340 50986 51020
intro 51021
mp 50985 3582 51022
intro 51023
gen 51024
mp 50969 50982 51025
intro 51026
dne 51027
gen 51028
gen 51029
gen 51030
mp 351 50967 51031
intro 51032
mp 330 3582 46151
intro 51034
dne 51035
mp 322 3582 51036
mp 328 3582 3582
intro 51038
intro 51039
mp 330 3582 51040
intro 51041
dne 51042
spec 479 1 3582
= 1 46164
subst 51045 324 127 3582 46172
subst 4538 324 333 46173 51046
mp 334 51044 51047
intro 51048
mp 481 3582 51049
intro 51050
gen 51051
mp 327 51043 51052
intro 51053
dne 51054
mp 337 51037 51055
intro 51056
intro 51057
gen 51058
gen 51059
gen 51060
gen 51061
mp 345 51033 51062
intro 51063
= 304 168
imp 51065 89
all 51066
imp 51067 89
imp 51068 89
imp 302 51069
imp 51070 89
imp 51071 89
all 51072
imp 51073 89
imp 314 51074
all 51075
= 7 168
imp 51077 89
all 51078
imp 51079 89
+ 979 5
= 51081 0
imp 51082 89
all 51083
imp 51084 89
imp 51085 89
imp 51080 51086
imp 51087 89
imp 51088 89
all 51089
imp 51090 89
ind 314
+ 58 0
= 51093 0
imp 51094 89
all 51095
imp 51096 89
imp 51097 89
imp 235 51098
imp 51099 89
spec 51089 0 3582
mp 235 3582 49531
* 193 0
+ 51103 0
= 51104 0
spec 51095 0 3582
* 6 0
+ 51107 0
= 51108 1
mul0 193
law 51110
add0 51103
law 51112
subst 51109 51103 0 51111 51113
mp 51105 51106 51114
intro 51115
mp 51097 51102 51116
intro 51117
mp 51100 51101 51118
intro 51119
mp 51091 51092 51120
+ 586 5
= 51122 298
imp 51123 89
all 51124
imp 51125 89
imp 51126 89
imp 38404 51127
imp 51128 89
imp 51129 89
all 51130
imp 51131 89
mp 308 3582 3582
intro 51133
intro 51134
mp 310 3582 51135
intro 51136
dne 51137
+ 3765 5
= 51139 576
imp 51140 89
all 51141
imp 51142 89
imp 51143 89
imp 3557 51144
imp 51145 89
imp 51146 89
all 51147
imp 51148 89
= 6 298
imp 51150 89
= 37674 576
imp 51152 89
all 51153
imp 51154 89
+ 586 168
= 51156 298
imp 51157 89
all 51158
imp 51159 89
imp 51160 89
imp 51155 51161
imp 51162 89
spec 51147 6 3582
imp 26278 89
imp 51165 37744
imp 4690 51166
spec 210 6 3582
spec 51167 298 51168
mp 45438 51169 3582
mp 51151 51170 3582
mp 51155 3582 51171
+ 303 6
= 51173 168
spec 51158 1 3582
+ 583 168
= 51176 1
s 304
s 46194
= 51179 193
refl 51178
law 51181
subst 51180 304 17 3582 51182
addS 303 5
law 51184
subst 51177 51178 168 51183 51185
mp 51174 51175 51186
intro 51187
mp 51160 51172 51188
intro 51189
mp 51163 51164 51190
intro 51191
mp 51149 3582 51192
intro 51193
+ 586 0
= 51195 298
imp 51196 89
all 51197
imp 51198 89
imp 51199 89
imp 3553 51200
imp 51201 89
spec 51147 0 3582
mp 3553 3582 3604
* 298 193
+ 51205 0
= 51206 168
spec 51197 193 3582
+ 46587 0
= 51209 1
+ 303 298
= 46433 1
+ 64 1
+ 64 168
= 51213 51214
= 1 168
refl 6
law 51217
subst 51216 6 298 3582 51218
subst 3606 298 6 51219 3608
+ 58 6
refl 51221
law 51222
subst 51215 6 298 51220 51223
subst 51212 51173 168 51186 51224
mulS 298 1
law 51226
add0 51205
law 51228
subst 51210 51205 51211 51227 51229
subst 51210 51211 168 51225 51230
mp 51207 51208 51231
intro 51232
mp 51199 51204 51233
intro 51234
mp 51202 51203 51235
intro 51236
mp 51149 3582 51237
intro 51238
mp 51151 51194 51239
intro 51240
dne 51241
mp 51149 3582 51242
intro 51243
gen 51244
mp 307 51138 51245
intro 51246
dne 51247
intro 51248
mp 310 3582 46325
intro 51250
dne 51251
mp 302 51249 51252
mp 51132 3582 51253
intro 51254
gen 51255
mp 313 3582 51256
intro 51257
dne 51258
intro 51259
gen 51260
mp 51076 51121 51261
gen 51262
mp 316 51064 51263
intro 51264
imp 37749 283
imp 244 51266
all 51267
imp 51268 287
imp 51269 89
imp 51270 89
imp 244 51271
imp 51272 89
imp 51273 89
all 51274
imp 51275 89
imp 295 51276
all 51277
imp 37178 283
imp 244 51279
all 51280
imp 51281 200
imp 51282 89
imp 51283 89
imp 244 51284
imp 51285 89
imp 51286 89
all 51287
imp 51288 89
ind 295
= 59 168
imp 51291 89
all 51292
imp 51293 89
imp 37178 51294
imp 244 51295
all 51296
imp 102 89
imp 51297 51298
imp 51299 89
imp 51300 89
imp 235 51301
imp 51302 89
spec 51287 193 3582
= 231 0
imp 51305 89
all 51306
imp 51307 89
spec 181 0 3582
spec 4196 1 4197
spec 4195 0 51310
mp 244 51311 3582
mp 37178 51312 3582
mp 51308 51309 51313
intro 51314
dne 51315
intro 51316
intro 51317
gen 51318
mp 51297 3582 51319
mp 102 51320 45987
intro 51321
mp 51300 51102 51322
intro 51323
mp 51303 51304 51324
intro 51325
mp 51289 51290 51326
= 8 576
imp 51328 89
all 51329
imp 51330 89
imp 51331 283
imp 244 51332
all 51333
imp 650 89
imp 51334 51335
imp 51336 89
imp 51337 89
imp 244 51338
imp 51339 89
imp 51340 89
all 51341
imp 51342 89
* 5 168
= 231 51344
imp 51345 89
all 51346
imp 51347 89
* 17 298
= 59 51349
imp 51350 89
all 51351
imp 51352 89
imp 37749 51353
imp 244 51354
all 51355
= 113 51344
imp 51357 89
all 51358
imp 51359 89
imp 51360 89
imp 51356 51361
imp 51362 89
imp 51363 89
imp 51348 51364
imp 51365 89
spec 51341 25457 3582
spec 251 1 3582
spec 250 6 51368
mp 244 51369 3582
spec 235 5 3582
mp 4191 51370 51371
mp 51348 3582 51372
imp 51216 89
= 70 112
imp 51375 89
all 51376
imp 51377 89
= 70 148
imp 51379 89
all 51380
imp 51381 89
imp 51378 51382
spec 264 1 3582
spec 263 5 51384
spec 51383 168 51385
imp 378 431
imp 244 51387
spec 51388 1 3582
mp 244 51389 3582
spec 266 17 48879
spec 209 168 46671
mp 37749 51392 3582
mp 51374 51393 3582
mp 302 51391 51394
mp 279 51390 51395
mp 283 51386 51396
mp 51353 3582 51397
intro 51398
= 64 51344
spec 51351 5 3582
= 2658 51349
subst 4448 1 168 3582 4457
= 303 30815
spec 66 168 3582
spec 51404 5 51405
subst 51402 168 1 51403 51406
mp 51400 51401 51407
intro 51408
mp 51353 3582 51409
intro 51410
mp 51374 51399 51411
intro 51412
dne 51413
intro 51414
intro 51415
gen 51416
mp 51356 3582 51417
= 8 51344
imp 51419 89
all 51420
imp 51421 89
spec 6772 1 6773
spec 46821 25457 51423
mp 121 51424 3582
spec 274 1 3582
spec 273 6 51426
mp 4191 51427 51371
mp 51422 51425 51428
mp 51360 51418 51429
intro 51430
mp 51363 51373 51431
intro 51432
mp 51366 51367 51433
intro 51434
intro 51435
mp 121 3582 3582
intro 51437
intro 51438
mp 288 3582 51439
intro 51440
dne 51441
mp 121 51436 51442
intro 51443
mp 286 3582 3582
intro 51445
intro 51446
mp 288 3582 51447
intro 51448
dne 51449
mp 286 51444 51450
intro 51451
mp 289 3582 3582
intro 51453
intro 51454
mp 291 3582 51455
intro 51456
dne 51457
mp 289 51452 51458
intro 51459
mp 291 3582 45399
intro 51461
dne 51462
mp 244 51460 51463
intro 51464
mp 292 51465 3582
mp 51343 3582 51466
intro 51467
gen 51468
mp 294 3582 51469
intro 51470
dne 51471
intro 51472
gen 51473
mp 51278 51327 51474
gen 51475
mp 297 51265 51476
intro 51477
+ 3647 1
= 51479 69
imp 51480 89
all 51481
imp 51482 89
= 25 3647
imp 51484 89
all 51485
imp 51486 89
= 113 3880
imp 51488 89
all 51489
imp 51490 89
+ 3880 1
= 51492 5
imp 51493 89
all 51494
imp 51495 89
imp 51496 121
imp 51491 51497
spec 46822 3645 46823
spec 51498 59 51499
= 5 3645
spec 46678 3645 46679
= 1 3647
refl 3645
law 51504
subst 51503 3645 5 3652 51505
mp 51501 51502 51506
mp 51487 51500 51507
= 51492 148
imp 51509 89
all 51510
imp 51511 89
imp 244 51512
imp 38148 51513
= 147 3464
imp 51515 89
all 51516
imp 51517 89
imp 108 51518
imp 38204 51519
all 51520
= 4071 148
imp 51522 89
all 51523
imp 51524 89
imp 108 51525
imp 4529 51526
all 51527
all 51528
spec 157 5 3582
spec 51529 5 51530
spec 51521 51 51531
spec 51514 1 51532
mp 38536 51533 45432
mp 244 51534 3582
mp 51483 51508 51535
intro 51536
gen 51537
gen 51538
mp 275 51478 51539
intro 51540
+ 2622 1
= 51542 25435
imp 51543 89
all 51544
imp 51545 89
= 8425 18
imp 51547 89
all 51548
imp 51549 89
imp 51550 46819
all 51551
spec 166 5 3582
spec 51552 1 51553
spec 164 51 51554
= 169 25435
imp 51556 89
all 51557
imp 51558 89
= 51542 168
imp 51560 89
all 51561
imp 51562 89
= 2452 298
imp 51564 89
all 51565
imp 51566 89
= 2452 5
imp 51568 89
all 51569
imp 51570 89
imp 4690 51571
imp 51567 51572
= 31783 17
imp 51574 89
all 51575
imp 51576 89
imp 108 35415
imp 51577 51578
all 51579
spec 125 25435 3582
spec 51580 6 51581
spec 51573 12282 51582
= 25435 6
imp 26280 51571
spec 110 25435 3582
spec 51585 6 51586
subst 51216 6 3727 26295 51218
subst 26280 3727 6 51588 25468
mp 51584 51587 51589
mp 51563 51583 51590
= 7 25435
imp 51592 89
all 51593
imp 51594 89
imp 186 4690
imp 4546 51596
spec 41801 193 41802
spec 51597 12282 51598
mp 173 51599 3582
= 193 12282
imp 25432 186
spec 110 193 3582
spec 51602 12282 51603
subst 25436 12282 231 25434 25451
subst 25432 231 12282 51605 25453
mp 51601 51604 51606
mp 51595 51600 51607
mp 51559 51591 51608
mp 51546 51555 51609
intro 51610
gen 51611
gen 51612
mp 268 51541 51613
intro 51614
= 3627 363
imp 51616 89
all 51617
imp 51618 89
* 112 64
= 51620 69
spec 51617 64 3582
* 127 13955
= 51623 1
* 253 5
* 3464 17
= 51626 2658
refl 51625
law 51628
subst 51627 253 17 3582 51629
= 1 51626
spec 11099 1 11100
spec 8615 5 51632
subst 51631 51625 51620 51633 51629
subst 51624 51625 69 51630 51634
mp 51621 51622 51635
intro 51636
mp 51619 3582 51637
intro 51638
gen 51639
mp 256 3582 51640
intro 51641
dne 51642
intro 51643
gen 51644
gen 51645
gen 51646
mp 265 51615 51647
intro 51648
+ 4933 1
= 51650 69
imp 51651 89
all 51652
imp 51653 89
= 231 4933
imp 51655 89
all 51656
imp 51657 89
= 51650 5
imp 51659 89
all 51660
imp 51661 89
imp 51662 244
imp 51658 51663
spec 4196 4933 4197
spec 51664 59 51665
= 51 4933
= 51 1
imp 51668 244
spec 110 51 3582
spec 51669 4933 51670
= 1 4933
refl 4933
law 51673
subst 51672 4933 51 5010 51674
mp 51667 51671 51675
mp 51658 51666 51676
= 51650 148
imp 51678 89
all 51679
imp 51680 89
imp 244 51681
imp 508 51682
= 46873 3464
imp 51684 89
all 51685
imp 51686 89
imp 108 51687
imp 374 51688
all 51689
spec 46888 5 46889
spec 51690 51 51691
spec 51683 1 51692
mp 240 51693 3582
mp 244 51694 3582
mp 51654 51677 51695
intro 51696
intro 51697
gen 51698
gen 51699
mp 252 51649 51700
intro 51701
gen 4204
mp 236 51702 51703
intro 51704
imp 117 89
= 221 220
= 220 3613
imp 51708 37788
imp 1311 51709
imp 3614 3470
imp 46819 51711
all 51712
spec 226 5 3582
spec 51713 17 51714
spec 51710 1 51715
imp 51335 378
spec 206 17 3582
spec 51717 5 51718
mp 51706 51719 3582
mp 390 51716 51720
* 112 6
= 1 51722
refl 220
law 51724
subst 51723 220 221 3582 51725
mp 51707 51721 51726
subst 4785 5 17 51727 4931
mp 37 3582 51728
intro 51729
= 3613 220
imp 51731 4273
imp 132 51732
= 3615 221
= 127 5
imp 51734 51735
imp 6765 51736
all 51737
spec 226 17 3582
spec 51738 5 51739
spec 51733 1 51740
mp 117 51741 3582
mp 222 51742 3582
mp 37 3582 51743
intro 51744
mp 51706 51730 51745
intro 51746
dne 51747
intro 51748
gen 51749
gen 51750
gen 51751
mp 230 51705 51752
intro 51753
= 25457 0
= 127 128
= 1 3677
refl 31684
law 51758
subst 51757 31684 112 31688 51759
subst 51756 0 1 37239 51760
subst 9732 113 17 3582 51761
intro 51762
= 51213 0
= 24973 0
imp 51765 191
spec 218 64 3582
spec 51766 1 51767
+ 13955 5
= 51769 1
= 1 51344
mulS 1 5
law 51772
refl 25457
law 51774
subst 51771 25457 51213 51773 51775
subst 51770 25457 0 3582 51776
mp 51764 51768 51777
mp 191 51763 51778
intro 51779
+ 51722 25457
+ 51722 0
= 51781 51782
+ 1 51344
= 51784 4128
= 51344 0
imp 51785 51786
+ 1 51349
= 51788 13
= 51349 5
imp 51789 51790
all 51791
spec 46 25457 3582
spec 51792 0 51793
spec 51787 51722 51794
* 127 168
+ 51796 51344
= 51797 1
* 113 6
* 8424 168
= 51800 1
* 17 6
* 112 168
= 51803 1
+ 51796 0
= 1 51805
add0 51722
law 51807
refl 51782
law 51809
subst 51806 51782 51722 51808 51810
= 1 51796
refl 51722
law 51813
subst 51812 51722 51802 3582 51814
subst 51804 51722 51782 51811 51815
= 51800 2589
refl 51799
law 51818
subst 51817 113 17 3582 51819
subst 51801 51802 51782 51816 51820
+ 28617 112
+ 64 51822
+ 1 51823
= 1 51800
* 34755 3727
+ 5 127
* 51827 26109
= 51828 1
+ 1 64
+ 51830 51822
+ 49773 1
= 51832 24974
spec 22 64 22029
spec 51833 51822 51834
* 1 3727
* 112 3727
+ 51836 51837
* 5 26109
* 127 26109
+ 51839 51840
= 51841 1
+ 51830 51837
+ 49773 51840
= 51844 51832
= 51840 1
+ 112 28617
spec 31081 28617 31082
+ 3880 148
+ 3882 146
= 51850 1
+ 112 148
+ 127 146
= 51853 128
refl 51852
law 51855
subst 51854 148 28617 30885 51856
= 51850 30889
refl 51849
law 51859
subst 51858 3880 112 3887 51860
subst 51851 51852 51847 51857 51861
spec 3893 5 3900
subst 51846 51849 51847 51862 51863
subst 51846 51847 51822 51848 51864
refl 51843
law 51866
subst 51845 51837 51822 51865 51867
+ 1 51840
= 51841 51869
= 51839 1
+ 52 64
+ 3645 13955
= 51873 23193
refl 51872
law 51875
subst 51874 52 1 28303 51876
spec 28308 5 28309
subst 51871 51872 51830 51877 51878
refl 51838
law 51880
subst 51870 51836 51830 51879 51881
subst 51842 51843 51831 51868 51882
* 51827 1
+ 59 3627
= 51884 51885
spec 79 112 27504
spec 51886 3727 51887
subst 51829 51838 51831 51883 51888
subst 51829 51831 51824 51835 51889
* 34755 6
* 51827 168
= 51892 51884
refl 51891
law 51894
subst 51893 6 3727 26295 51895
spec 31081 1 31082
subst 51817 113 34755 51897 51819
subst 51801 51891 51826 51896 51898
subst 51801 51826 51824 51890 51899
subst 51825 51799 51824 51900 51819
+ 51822 51830
+ 28788 127
+ 51903 49773
= 51904 1
+ 64 112
+ 1 51906
+ 28617 51907
+ 13955 127
+ 5 51909
+ 28788 51910
= 51911 1
+ 28617 51906
+ 1 51913
+ 28788 51909
+ 5 51915
= 51916 8
+ 28788 24973
+ 13955 29314
= 51918 51919
spec 31139 64 31140
spec 51920 112 51921
refl 51914
law 51923
subst 51917 51913 51823 51922 51924
spec 31139 1 31140
spec 29316 51906 51926
subst 51912 51914 51824 51925 51927
+ 112 51830
+ 28617 51929
+ 127 49773
+ 28788 51931
= 51932 29314
= 51931 1
+ 112 64
+ 1 51935
+ 127 13955
+ 5 51937
= 51938 8
spec 31081 64 31082
refl 51936
law 51941
subst 51939 51935 51906 51940 51942
spec 35459 64 47636
subst 51934 51936 51907 51943 51944
refl 51930
law 51946
subst 51933 51929 51907 51945 51947
+ 51903 1
+ 28788 128
= 51949 51950
spec 31158 112 31159
spec 51951 51830 51952
subst 51905 51930 51908 51948 51953
subst 51905 51908 51824 51928 51954
+ 51822 25457
+ 51903 51344
= 51957 51949
= 51344 1
= 51344 59
subst 51960 6 3727 26295 51775
subst 51959 51836 51830 51879 51961
refl 51956
law 51963
subst 51958 25457 51830 51962 51964
= 51797 51784
= 51796 1
= 51796 3627
subst 51968 6 3727 26295 51814
subst 51967 51837 51822 51865 51969
refl 51781
law 51971
subst 51966 51722 51822 51970 51972
subst 51798 51956 51902 51965 51973
subst 51798 51902 51824 51955 51974
subst 51798 51824 51799 51901 51975
subst 51798 51799 51782 51821 51976
mp 51783 51795 51977
mp 51755 51780 51978
mp 4273 3582 51979
intro 51980
gen 51981
mp 116 3582 51982
intro 51983
dne 51984
intro 51985
intro 51986
gen 51987
gen 51988
gen 51989
mp 227 51754 51990
intro 51991
+ 5 193
= 51993 0
= 193 0
imp 51994 51995
imp 217 51996
all 51997
= 4128 0
imp 51999 1616
ind 217
mp 52000 52001 41794
= 9 0
nz 8
law 52004
+ 17 6
= 1 52006
addS 5 1
law 52008
refl 51993
law 52010
subst 52007 51993 9 52009 52011
subst 27524 51993 0 3582 52012
mp 52003 52005 52013
intro 52014
dne 52015
intro 52016
intro 52017
gen 52018
mp 51998 52002 52019
gen 52020
mp 219 51992 52021
intro 52022
spec 44350 1 44351
mp 108 52024 3582
mp 187 52025 3582
mp 186 41804 52026
mp 204 52027 3582
mp 38531 41796 52028
intro 52029
dne 52030
intro 52031
intro 52032
gen 52033
gen 52034
mp 215 52023 52035
intro 52036
spec 1303 1 3582
= 35651 1
= 1 133
refl 135
law 52041
subst 52040 135 17 3582 52042
subst 4214 17 135 52043 4216
= 35651 128
+ 51 34755
+ 112 193
+ 127 6
= 1 52048
= 52048 1
+ 127 3727
= 52051 1
+ 51 8424
= 52053 231
refl 35456
law 52055
subst 52054 113 34755 51897 52056
spec 30980 1 30985
subst 52052 35456 52046 52057 52058
= 52048 128
refl 52047
law 52061
subst 52060 193 231 25453 52062
subst 52050 35455 52046 52059 52063
subst 52049 52047 52046 52064 52062
+ 3640 5
= 52066 1
+ 3640 1
= 52068 30979
spec 7103 112 7104
spec 52069 1 52070
subst 52067 35456 52046 52057 52071
= 35651 13
refl 680
law 52074
subst 52073 298 31075 31698 52075
subst 52039 35564 52046 52072 52076
subst 52039 52046 52047 52065 52077
subst 52045 193 5 50250 52078
subst 52039 135 17 52044 52079
mp 1264 52038 52080
intro 52081
mp 1305 3582 52082
intro 52083
gen 52084
mp 196 37252 52085
intro 52086
dne 52087
mp 1267 3582 52088
intro 52089
= 112 113
= 1 31684
refl 26281
law 52093
subst 52092 26281 17 34763 52094
subst 52091 0 1 37239 52095
subst 3632 25 5 3582 52096
mp 37 3582 52097
intro 52098
dne 52099
mp 1267 3582 52100
intro 52101
mp 192 52090 52102
intro 52103
dne 52104
mp 1267 3582 52105
intro 52106
gen 52107
mp 107 3582 52108
intro 52109
dne 52110
intro 52111
intro 52112
gen 52113
gen 52114
mp 211 52037 52115
intro 52116
imp 890 37683
all 52118
imp 206 52119
all 52120
imp 97 89
imp 52122 37178
all 52123
ind 206
mp 97 3582 4203
intro 52126
dne 52127
intro 52128
gen 52129
mp 52124 52125 52130
spec 175 1 3582
spec 174 17 52132
spec 51717 1 3582
imp 650 4513
spec 175 17 3582
spec 52135 1 52136
mp 121 52137 3582
subst 4491 193 5 50250 52138
mp 1267 3582 52139
intro 52140
mp 287 52134 52141
mp 279 52133 52142
subst 51331 193 5 50250 52143
mp 37067 3582 52144
intro 52145
gen 52146
mp 196 37252 52147
intro 52148
dne 52149
mp 37683 3582 52150
intro 52151
spec 97 6 3582
subst 37749 0 1 37239 52153
mp 37683 3582 52154
intro 52155
mp 192 52152 52156
intro 52157
dne 52158
intro 52159
gen 52160
intro 52161
gen 52162
mp 52121 52131 52163
mp 207 52117 52164
intro 52165
imp 51995 89
= 6 193
imp 52168 89
all 52169
imp 52170 89
imp 52167 52171
imp 198 52172
all 52173
imp 1616 89
= 0 193
imp 52176 89
all 52177
imp 52178 89
imp 52175 52179
ind 198
mp 1616 3582 4110
intro 52182
dne 52183
intro 52184
mp 52180 52181 52185
= 193 193
spec 52169 1 3582
refl 193
law 52189
mp 52187 52188 52190
intro 52191
intro 52192
intro 52193
gen 52194
mp 52174 52186 52195
mp 199 52166 52196
intro 52197
spec 110 1 3582
spec 109 5 52199
subst 4785 5 1 3582 4931
mp 4448 52200 52201
mp 204 41805 52202
mp 38531 41796 52203
intro 52204
intro 52205
gen 52206
gen 52207
mp 190 52198 52208
intro 52209
nz 1
law 52211
= 51993 25439
+ 1 6
= 52214 4128
= 6 0
imp 52215 52216
+ 1 168
= 52218 13
= 168 5
imp 52219 52220
all 52221
spec 46 193 3582
spec 52222 0 52223
spec 52217 5 52224
= 52006 1
= 1 26281
refl 25439
law 52228
subst 52227 25439 5 26285 52229
subst 49544 5 25439 52230 3582
+ 17 3727
= 52232 1
spec 25073 1 25074
subst 52233 7101 27481 49551 52234
= 52006 25
subst 52236 193 231 25453 52011
subst 52226 24944 27481 52235 52237
subst 52226 27481 7 49562 52238
subst 52226 7 25439 52231 52239
mp 52213 52225 52240
mp 51995 52212 52241
mp 89 3582 52242
intro 52243
gen 52244
mp 179 3582 52245
intro 52246
dne 52247
intro 52248
gen 52249
mp 182 52210 52250
intro 52251
spec 4544 1 3582
+ 298 5
= 52254 193
= 1 135
refl 25
law 52257
subst 52256 25 5 3582 52258
subst 4785 5 25 52259 4931
= 52254 1
+ 51 42
s 135
= 1 52263
= 52263 1
+ 42 51
+ 2639 51
= 52267 1
+ 1 26109
spec 24945 17 24947
+ 1 2622
+ 5 2443
= 52272 8
refl 52271
law 52274
subst 52273 2622 26109 34758 52275
+ 2639 1
= 52277 25051
spec 22 17 22029
spec 52278 51 52279
subst 52268 52271 52269 52276 52280
subst 52268 52269 52262 52270 52281
s 42
= 1 52267
+ 42 0
s 52285
+ 2639 0
s 52287
= 52288 193
add0 42
law 52290
refl 52286
law 52292
subst 52289 52285 42 52291 52293
addS 42 0
law 52295
subst 52268 52286 52283 52294 52296
refl 52266
law 52298
subst 52284 52266 52283 52297 52299
= 52263 193
spec 34756 1 34757
refl 26783
law 52303
subst 52301 25 42 52302 52304
subst 52265 52283 52266 52300 52305
subst 52265 52266 52262 52282 52306
subst 52264 26783 52262 52307 52304
+ 31075 5
= 52309 1
+ 51 135
= 52311 231
refl 25072
law 52313
subst 52312 25 42 52302 52314
spec 35565 1 35566
subst 52310 25072 52262 52315 52316
= 52254 13
refl 169
law 52319
subst 52318 168 26109 34773 52320
subst 52261 49552 52262 52317 52321
subst 52261 52262 26783 52308 52322
subst 52255 25 5 52260 52323
mp 170 52253 52324
intro 52325
mp 4546 3582 52326
intro 52327
gen 52328
mp 107 3582 52329
intro 52330
dne 52331
intro 52332
gen 52333
gen 52334
mp 176 52252 52335
intro 52336
spec 130 1 3582
+ 113 5
= 52339 18
= 8425 113
= 8424 112
imp 52341 52342
= 44971 8
= 44970 5
imp 52344 52345
all 52346
spec 40 113 3582
spec 52347 17 52348
spec 52343 5 52349
+ 8424 17
= 52351 1
+ 1 2639
+ 133 5
= 1 52354
= 52354 1
+ 2640 5
= 52357 1
+ 5 34755
spec 32 112 25065
+ 17 8424
= 52361 25
refl 25051
law 52363
subst 52362 113 34755 51897 52364
+ 2640 1
+ 17 128
= 52366 52367
spec 25123 112 25124
spec 52368 1 52369
subst 52358 25051 52359 52365 52370
subst 52358 52359 52353 52360 52371
= 52354 13
spec 31081 5 31082
refl 159
law 52375
subst 52373 135 2639 52374 52376
subst 52356 52277 52353 52372 52377
subst 52355 159 52353 52378 52376
+ 34755 5
+ 51827 17
= 52381 1
+ 1 135
+ 5 133
= 52384 8
refl 52383
law 52386
subst 52385 135 2639 52374 52387
+ 51827 1
= 52389 35458
spec 22 112 22029
spec 52390 5 52391
subst 52382 52383 52353 52388 52392
= 52351 42
refl 52339
law 52395
subst 52394 113 34755 51897 52396
subst 52352 52380 52353 52393 52397
subst 52352 52353 159 52379 52398
subst 52352 159 18 3582 52399
mp 52340 52350 52400
mp 114 52338 52401
intro 52402
mp 132 3582 52403
intro 52404
gen 52405
mp 162 3582 52406
intro 52407
dne 52408
intro 52409
gen 52410
gen 52411
gen 52412
mp 167 52337 52413
intro 52414
= 3967 146
imp 52416 89
all 52417
imp 52418 89
+ 40544 1
= 52420 3966
imp 52421 89
all 52422
imp 52423 89
+ 28617 3627
+ 3966 52425
= 52426 146
spec 52422 52425 3582
+ 40544 30502
= 52429 2648
= 1 47106
refl 490
law 52432
subst 52431 490 127 3582 52433
subst 4656 127 490 52434 4658
* 47106 5
+ 28788 52436
+ 40544 52437
* 47106 1
= 52438 52439
= 1 8424
refl 113
law 52442
subst 52441 113 17 3582 52443
subst 4214 17 113 52444 4216
= 52438 1
+ 28617 29874
+ 3710 52447
+ 64 52448
* 490 113
* 47106 8424
= 1 52451
= 52451 1
+ 5 379
* 52454 34755
+ 17 527
* 52456 51827
= 52457 1
+ 64 28617
+ 3710 29874
+ 52459 52460
+ 13955 28788
+ 34409 29880
+ 52462 52463
= 52464 1
+ 28617 52460
+ 64 52466
+ 28788 52463
+ 13955 52468
= 52469 24973
+ 28788 47180
+ 34409 29314
= 52471 52472
spec 31139 3710 31140
spec 52473 29874 52474
refl 52467
law 52476
subst 52470 52466 52448 52475 52477
+ 52462 1
= 52479 51919
spec 25138 28617 25139
spec 52480 52460 52481
subst 52465 52467 52449 52478 52482
* 5 34755
* 379 34755
+ 52484 52485
* 17 51827
* 527 51827
+ 52487 52488
= 52489 1
+ 52459 52485
+ 52462 52488
= 52492 52479
= 52488 1
+ 3709 3966
+ 4018 40544
= 52496 1
+ 3710 3966
+ 34409 40544
= 52499 47180
refl 52498
law 52501
subst 52500 3966 29874 40547 52502
+ 1 40544
= 52496 52504
refl 52495
law 52506
subst 52505 3709 3710 40591 52507
subst 52497 52498 52460 52503 52508
spec 32566 1 32567
spec 13930 112 52510
subst 52494 52495 52460 52509 52511
refl 52491
law 52513
subst 52493 52485 52460 52512 52514
+ 1 52488
= 52489 52516
= 52487 1
+ 59 28617
+ 69 28788
= 52520 49795
refl 52519
law 52522
subst 52521 59 64 25363 52523
spec 72 112 26181
subst 52518 52519 52459 52524 52525
refl 52486
law 52527
subst 52517 52484 52459 52526 52528
subst 52490 52491 52461 52515 52529
* 52456 1
+ 70 13928
= 52531 52532
spec 25390 379 25391
spec 52533 34755 52534
subst 52458 52486 52461 52530 52535
subst 52458 52461 52449 52483 52536
* 52454 113
* 52456 8424
= 52539 52531
refl 52538
law 52541
subst 52540 113 34755 51897 52542
* 1 8424
= 52451 52544
spec 36144 5 36145
refl 52450
law 52547
subst 52545 490 52454 52546 52548
subst 52453 52538 52455 52543 52549
subst 52453 52455 52449 52537 52550
subst 52452 52450 52449 52551 52548
+ 3710 28617
+ 64 52553
+ 29874 52554
+ 34409 28788
+ 13955 52556
+ 29880 52557
= 52558 1
+ 29874 52553
+ 64 52560
+ 29880 52556
+ 13955 52562
= 52563 24973
= 52562 1
+ 29874 28617
+ 3710 52566
+ 29880 28788
+ 34409 52568
= 52569 47180
+ 1 29880
= 30163 52571
spec 15 29874 3582
spec 52572 28617 52573
refl 52567
law 52575
subst 52570 52566 52447 52574 52576
+ 29880 47180
+ 34409 30163
= 52578 52579
+ 32350 8
+ 32350 1
+ 5 52582
= 52581 52583
all 52584
spec 34 29874 3582
spec 52585 3710 52586
spec 52580 28617 52587
subst 52565 52567 52448 52577 52588
refl 52561
law 52590
subst 52564 52560 52448 52589 52591
+ 29880 24973
+ 13955 30163
= 52593 52594
spec 52585 64 52586
spec 52595 52553 52596
subst 52559 52561 52449 52592 52597
+ 28617 16168
+ 29874 52599
+ 29880 52437
= 52601 30163
= 52437 1
+ 64 3710
+ 28617 52604
+ 13955 34409
+ 28788 52606
= 52607 1
+ 28617 3710
+ 64 52609
+ 28788 34409
+ 13955 52611
= 52612 24973
spec 49796 3710 49797
refl 52610
law 52615
subst 52613 52609 52553 52614 52616
spec 51920 3710 51921
subst 52608 52610 52554 52617 52618
= 52437 29314
= 52436 1
* 52454 1
* 52456 5
= 52623 1
+ 59 3709
+ 69 4018
= 52626 1
+ 64 3709
+ 13955 4018
= 52629 24973
refl 52628
law 52631
subst 52630 3709 3710 40591 52632
= 52626 41185
refl 52625
law 52635
subst 52634 59 64 25363 52636
subst 52627 52628 52604 52633 52637
spec 52533 1 52534
subst 52624 52625 52604 52638 52639
= 52436 64
refl 16168
law 52642
subst 52641 490 52454 52546 52643
subst 52621 52622 52604 52640 52644
refl 52599
law 52646
subst 52620 16168 52604 52645 52647
subst 52603 52605 52554 52619 52648
refl 52600
law 52650
subst 52602 52599 52554 52649 52651
+ 1 52437
= 52438 52653
+ 3966 52599
refl 52655
law 52656
subst 52654 3966 29874 40547 52657
subst 52446 52600 52555 52652 52658
subst 52446 52555 52449 52598 52659
subst 52446 52449 52450 52552 52660
subst 52440 113 17 52445 52661
subst 52430 490 127 52435 52662
mp 52427 52428 52663
intro 52664
mp 52424 3582 52665
intro 52666
gen 52667
mp 116 3582 52668
intro 52669
dne 52670
mp 52419 3582 52671
intro 52672
gen 52673
mp 131 3582 52674
intro 52675
dne 52676
intro 52677
intro 52678
gen 52679
gen 52680
gen 52681
gen 52682
mp 158 52415 52683
intro 52684
+ 1177 1
= 52686 133
imp 52687 89
all 52688
imp 52689 89
+ 36679 1
= 52691 1177
imp 52692 89
all 52693
imp 52694 89
+ 1177 8
= 52696 133
spec 52693 8 3582
+ 36679 18
= 52699 34755
+ 47106 1
= 52699 52701
= 52699 1
+ 5 29866
+ 1 52704
+ 490 113
+ 47106 8424
= 1 52707
= 52707 1
+ 52454 34755
+ 52456 51827
= 52711 1
+ 1 29866
+ 5 52713
spec 32 29866 25065
+ 379 34755
+ 5 52716
+ 527 51827
+ 17 52718
= 52719 25
= 52718 1
+ 1 1177
+ 5 36679
= 52723 8
spec 36144 112 36145
refl 52722
law 52726
subst 52724 1177 29866 52725 52727
spec 39300 1 39301
spec 29007 112 52729
subst 52721 52722 52713 52728 52730
refl 52717
law 52732
subst 52720 52716 52713 52731 52733
+ 52456 1
+ 17 1030
= 52735 52736
spec 25123 379 25124
spec 52737 34755 52738
subst 52712 52717 52714 52734 52739
subst 52712 52714 52705 52715 52740
+ 52454 113
+ 52456 8424
= 52743 52735
refl 52742
law 52745
subst 52744 113 34755 51897 52746
+ 1 8424
= 52707 52748
refl 52706
law 52750
subst 52749 490 52454 52546 52751
subst 52709 52742 52710 52747 52752
subst 52709 52710 52705 52741 52753
subst 52708 52706 52705 52754 52751
+ 29866 13
+ 127 527
+ 52757 26728
= 52758 1
+ 1 52454
+ 112 52760
+ 5 52456
+ 127 52762
= 52763 1
+ 112 52454
+ 1 52765
+ 127 52456
+ 5 52767
= 52768 8
+ 127 25
= 52770 52367
spec 30983 5 30984
spec 52771 379 52772
refl 52766
law 52774
subst 52769 52765 52704 52773 52775
spec 35459 52454 47636
subst 52764 52766 52705 52776 52777
+ 379 13
+ 112 52779
+ 527 26728
+ 127 52781
= 52782 128
= 52781 1
+ 1 490
+ 5 47106
= 52786 8
refl 52785
law 52788
subst 52787 490 52454 52546 52789
spec 29007 5 52729
subst 52784 52785 52760 52790 52791
refl 52780
law 52793
subst 52783 52779 52760 52792 52794
+ 52757 1
+ 127 1030
= 52796 52797
spec 7413 379 7414
spec 52798 13 52799
subst 52759 52780 52761 52795 52800
subst 52759 52761 52705 52778 52801
+ 29866 8
+ 52757 18
= 52804 52796
refl 52803
law 52806
subst 52805 8 13 27561 52807
+ 1 18
= 52699 52809
refl 52696
law 52811
subst 52810 1177 29866 52725 52812
subst 52703 52803 52756 52808 52813
subst 52703 52756 52705 52802 52814
subst 52703 52705 52706 52755 52815
subst 52702 113 17 52445 52816
subst 52700 490 127 52435 52817
mp 52697 52698 52818
intro 52819
mp 52695 3582 52820
intro 52821
gen 52822
mp 116 3582 52823
intro 52824
dne 52825
mp 52690 3582 52826
intro 52827
gen 52828
mp 131 3582 52829
intro 52830
dne 52831
intro 52832
intro 52833
gen 52834
gen 52835
gen 52836
gen 52837
mp 145 52685 52838
intro 52839
= 8426 17
spec 4527 8 3582
+ 379 18
= 52843 1
= 52843 13
= 1 44970
subst 52846 8424 112 3582 45091
subst 4151 112 8424 52847 4153
+ 1 51827
+ 44970 5
= 1 52850
= 52850 1
+ 26750 5
= 52853 1
+ 5 4644
spec 32 127 25065
+ 17 490
= 52857 25
spec 3671 1 3672
refl 35458
law 52860
subst 52858 128 4644 52859 52861
+ 26750 1
+ 17 2820
= 52863 52864
spec 25123 127 25124
spec 52865 1 52866
subst 52854 35458 52855 52862 52867
subst 52854 52855 52849 52856 52868
= 52850 13
spec 3671 5 3672
refl 8425
law 52872
subst 52870 8424 51827 52871 52873
subst 52852 52389 52849 52869 52874
subst 52851 8425 52849 52875 52873
+ 127 13
+ 379 26728
= 52878 1
+ 5 44970
= 52880 8
refl 52748
law 52882
subst 52881 8424 51827 52871 52883
spec 29008 1 29009
spec 30982 5 52885
subst 52879 52748 52849 52884 52886
= 52843 2820
refl 8426
law 52889
subst 52888 8 13 27561 52890
subst 52844 52877 52849 52887 52891
subst 52844 52849 8425 52876 52892
subst 52845 8424 112 52848 52893
subst 52844 113 17 52445 52894
mp 52841 52842 52895
intro 52896
mp 4529 3582 52897
intro 52898
gen 52899
mp 116 3582 52900
intro 52901
dne 52902
mp 46819 3582 52903
intro 52904
gen 52905
mp 116 3582 52906
intro 52907
dne 52908
intro 52909
intro 52910
gen 52911
gen 52912
gen 52913
mp 126 52840 52914
intro 52915
= 25439 1
spec 106 0 3582
= 26281 1
subst 52919 5 1 3582 26285
mp 52917 52918 52920
intro 52921
intro 52922
gen 52923
gen 52924
mp 111 52916 52925
intro 52926
= 12282 193
spec 100 51 3582
= 1 6
subst 52930 193 231 25453 52190
subst 25437 231 193 52931 25434
mp 52928 52929 52932
intro 52933
gen 52934
mp 103 52927 52935
intro 52936
spec 95 1 3582
spec 3 1 3582
mp 3 52938 52939
intro 52940
gen 52941
mp 98 52937 52942
intro 52943
= 4128 1
spec 90 0 3582
mp 52945 52946 25443
intro 52947
gen 52948
mp 93 52944 52949
intro 52950
* 69 193
* 17 221
= 52952 52953
imp 84 52954
all 52955
* 5 9911
= 1668 52957
ind 84
* 69 0
= 52960 1
* 5 0
* 17 0
= 52963 70
= 1 52962
mul0 1
law 52966
refl 9911
law 52968
subst 52965 9911 0 52967 52969
refl 52962
law 52971
subst 52964 0 9911 52970 52972
= 1 52963
mul0 5
law 52975
subst 52974 52962 0 52976 52972
subst 3599 52962 52957 52973 52977
mul0 59
law 52979
subst 52961 0 52957 52978 52980
mp 52958 52959 52981
* 363 6
= 52983 1
+ 82 69
* 363 5
+ 52986 363
= 52987 1
+ 83 69
+ 50175 363
= 52990 1
+ 59 5
* 17 52992
+ 69 17
* 112 52994
= 52995 253
= 1 51802
mulS 5 1
law 52998
refl 221
law 53000
subst 52997 221 52992 52999 53001
refl 52993
law 53003
subst 52996 52992 221 53002 53004
= 1 52995
* 112 3519
+ 50175 253
= 53007 53008
spec 9405 59 9406
spec 53009 5 53010
subst 53006 52993 52989 53011 53004
subst 52991 52993 52953 53005 53012
= 52987 49355
refl 52985
law 53015
subst 53014 82 83 3582 53016
subst 52988 52989 52953 53013 53017
mulS 69 1
law 53019
subst 52984 52985 52953 53018 53020
intro 53021
gen 53022
mp 52956 52982 53023
gen 53024
gen 53025
mp 87 52951 53026
intro 53027
* 38830 5
= 53029 1
* 1 18
* 5 38830
= 53032 1
+ 2658 64
+ 28617 13955
= 53035 1
+ 70 64
+ 148 13955
= 53038 3501
spec 66 1 3582
spec 65 5 53040
refl 53037
law 53042
subst 53039 64 59 53041 53043
= 53035 23193
spec 65 17 53040
refl 53034
law 53047
subst 53045 2658 70 53046 53048
subst 53036 53037 77 53044 53049
spec 30096 5 30097
subst 53033 53034 77 53050 53051
* 38830 1
* 1 38830
= 53053 53054
spec 66 18 3582
spec 53055 1 53056
subst 53030 53031 77 53052 53057
gen 53058
gen 53059
gen 53060
mp 81 53028 53061
intro 53062
* 17 51993
+ 69 220
= 53064 53065
imp 72 53066
all 53067
* 5 4128
+ 59 52962
= 53069 53070
ind 72
* 17 25439
= 53073 1
= 69 1
+ 59 0
+ 69 0
= 53077 3519
refl 53076
law 53079
subst 53078 0 52962 52977 53080
= 1 53077
add0 59
law 53083
subst 53082 53076 59 53084 53080
subst 53075 53076 53070 53081 53085
= 53073 70
refl 53069
law 53088
subst 53087 4128 1 25443 53089
subst 53074 59 53070 53086 53090
mp 53071 53072 53091
* 112 52006
= 53093 1
* 17 9
* 112 24860
= 53096 1
+ 68 17
* 112 18
+ 53099 112
= 53100 1
+ 71 17
+ 363 148
+ 53103 112
= 53104 1
+ 70 17
+ 69 53106
+ 148 112
+ 363 53108
= 53109 3488
mulS 17 1
law 53111
subst 51723 220 53106 53112 51725
refl 53107
law 53114
subst 53110 53106 220 53113 53115
+ 53103 1
+ 363 3501
= 53117 53118
+ 4275 1
+ 3454 8
= 53120 53121
all 53122
spec 23 69 3582
spec 53123 70 53124
spec 53119 17 53125
subst 53105 53107 53065 53116 53126
= 53100 34755
refl 53098
law 53129
subst 53128 68 71 3582 53130
subst 53101 53102 53065 53127 53131
mulS 17 8
law 53133
subst 53097 53098 53065 53132 53134
= 53093 253
refl 53064
law 53137
subst 53136 51993 9 52009 53138
subst 53094 53095 53065 53135 53139
intro 53140
gen 53141
mp 53068 53092 53142
gen 53143
gen 53144
mp 75 53063 53145
intro 53146
= 221 50980
imp 65 53148
all 53149
= 9911 48
ind 65
= 52962 1
subst 53153 0 48 4161 52967
mp 53151 53152 53154
= 51802 1
= 52994 1
= 1 44366
spec 62 1 3582
spec 61 5 53159
refl 50980
law 53161
subst 53158 50980 25323 53160 53162
= 52994 42
refl 52992
law 53165
subst 53164 59 64 3582 53166
subst 53157 25323 50980 53163 53167
subst 53156 52992 50980 53168 52999
intro 53169
gen 53170
mp 53150 53155 53171
gen 53172
mp 67 53147 53173
intro 53174
* 6 193
+ 221 193
= 53176 53177
imp 61 53178
all 53179
+ 9911 0
= 51103 53181
ind 61
= 51107 1
+ 52962 0
= 1 53185
add0 9911
law 53187
refl 53181
law 53189
subst 53186 53181 9911 53188 53190
subst 3599 9911 53181 53191 52970
subst 53184 0 53181 53192 51111
mp 53182 53183 53193
* 168 6
= 53195 1
+ 753 168
= 53197 1
+ 60 6
+ 69 5
+ 53200 168
= 53201 1
+ 60 5
s 53203
+ 53200 17
s 53205
= 53206 1
+ 52992 1
s 53208
+ 52994 5
s 53210
= 53211 1
+ 52992 193
+ 52994 6
= 53214 52214
refl 53213
law 53216
subst 53215 52992 221 53002 53217
= 1 53214
addS 52992 1
law 53220
subst 53219 53213 53209 53221 53217
subst 53212 53213 53177 53218 53222
= 53206 193
+ 53200 1
+ 3519 5
= 53225 53226
+ 460 1
+ 3488 5
= 53228 53229
all 53230
spec 29 59 3582
spec 53231 1 53232
spec 53227 5 53233
refl 53204
law 53235
subst 53224 53203 53208 53234 53236
subst 53207 53209 53177 53223 53237
addS 60 5
law 53239
subst 53202 53204 53177 53238 53240
= 53197 52218
subst 53242 58 60 3582 51223
subst 53198 53199 53177 53241 53243
mulS 6 1
law 53245
subst 53196 51221 53177 53244 53246
intro 53247
gen 53248
mp 53180 53194 53249
gen 53250
mp 63 53175 53251
intro 53252
* 51 193
= 53254 193
imp 56 53255
all 53256
* 51 0
= 53258 0
ind 56
mul0 51
law 53261
mp 53259 53260 53262
* 51 6
= 53264 1
+ 55 51
+ 734 51
= 53267 1
+ 55 0
s 53269
+ 734 0
s 53271
= 53272 1
s 55
= 735 193
refl 53274
law 53276
subst 53275 55 1 3582 53277
= 53272 193
add0 55
law 53280
refl 53270
law 53282
subst 53279 53269 55 53281 53283
subst 53273 53274 193 53278 53284
addS 55 0
law 53286
subst 53268 53270 193 53285 53287
mulS 51 1
law 53289
subst 53265 53266 193 53288 53290
intro 53291
gen 53292
mp 53257 53263 53293
mp 57 53253 53294
intro 53295
= 3645 1
+ 9911 1
+ 52962 5
= 53299 1
= 53299 13
refl 53298
law 53302
subst 53301 9911 0 52967 53303
subst 53300 2 1 52939 53304
mulS 1 0
law 53306
subst 53297 53298 1 53305 53307
gen 53308
mp 54 53296 53309
intro 53310
* 0 193
= 53312 0
imp 49 53313
all 53314
* 0 0
= 53316 0
ind 49
mul0 0
law 53319
mp 53317 53318 53320
* 0 6
= 53322 1
+ 48 0
+ 4146 0
= 53325 1
add0 48
law 53327
subst 53326 48 0 3582 53328
mulS 0 1
law 53330
subst 53323 53324 0 53329 53331
intro 53332
gen 53333
mp 53315 53321 53334
mp 50 53311 53335
intro 53336
= 113 25
imp 53338 4273
= 128 8
imp 53340 51735
all 53341
spec 40 17 3582
spec 53342 5 53343
spec 53339 1 53344
= 135 1
= 2639 1
spec 14 5 25433
subst 53347 13 8 53348 3582
subst 53346 42 8 53349 52302
mp 36 53345 53350
intro 53351
gen 53352
gen 53353
gen 53354
mp 47 53337 53355
intro 53356
+ 17 193
= 53358 51993
imp 53359 37
imp 38 53360
all 53361
= 25439 4128
imp 53363 104
ind 38
subst 52919 4128 1 25443 3582
subst 3471 25439 1 53366 52230
intro 53367
mp 53364 53365 53368
= 26783 9
inj 25 8
law 53371
+ 112 6
= 53373 1
subst 53374 51993 9 52009 3582
= 1 53373
addS 17 1
law 53377
refl 53358
law 53379
subst 53376 53358 26783 53378 53380
subst 52265 53358 9 53375 53381
mp 53370 53372 53382
mp 36 3582 53383
intro 53384
intro 53385
gen 53386
mp 53362 53369 53387
gen 53388
gen 53389
mp 41 53357 53390
intro 53391
+ 112 18
= 53393 1
+ 38830 5
= 53395 1
+ 17 112
+ 53397 1
= 53398 47878
spec 25123 17 25124
spec 53399 1 53400
= 53395 13
spec 34756 5 34757
refl 19
law 53404
subst 53402 18 26728 53403 53405
subst 53396 27536 31 53401 53406
= 1 53395
+ 38830 1
= 53409 47877
spec 8428 5 8429
spec 53410 1 53411
subst 53408 19 20 53412 53405
subst 53394 19 31 53407 53413
gen 53414
gen 53415
gen 53416
mp 35 53392 53417
intro 53418
+ 17 13
+ 135 17
= 1 53421
spec 8428 1 8429
spec 25122 5 53423
refl 26
law 53425
subst 53422 26 53420 53424 53426
= 53393 113
refl 20
law 53429
subst 53428 8 13 27561 53430
subst 53394 53420 26 53427 53431
subst 53396 20 26 53432 53412
gen 53433
gen 53434
gen 53435
mp 30 53419 53436
intro 53437
+ 18 193
+ 17 51993
= 53439 53440
imp 21 53441
all 53442
+ 8 0
+ 5 4128
= 53444 53445
ind 21
+ 18 0
= 53448 1
= 18 25
= 1 25439
refl 4128
law 53452
subst 53451 4128 1 25443 53453
subst 53450 1 4128 53454 38414
add0 8
law 53456
subst 53449 8 53445 53455 53457
mp 53446 53447 53458
+ 38830 6
= 53460 1
s 19
s 53395
= 53463 1
s 20
s 53393
= 53466 1
+ 17 9
+ 112 24860
= 53469 113
refl 53468
law 53471
subst 53470 9 51993 52012 53472
= 1 53469
addS 17 8
law 53475
subst 53474 53468 53465 53476 53472
subst 53467 53468 53440 53473 53477
= 53463 193
refl 53462
law 53480
subst 53479 19 20 3582 53481
subst 53464 53465 53440 53478 53482
addS 18 1
law 53484
subst 53461 53462 53440 53483 53485
intro 53486
gen 53487
mp 53443 53459 53488
gen 53489
gen 53490
mp 24 53438 53491
intro 53492
= 51993 49537
imp 14 53494
all 53495
= 4128 2
ind 14
= 1 41940
refl 2
law 53500
subst 53499 2 1 52939 53501
subst 52917 1 2 53502 25443
mp 53497 53498 53503
= 1 49540
spec 11 1 3582
spec 10 5 53506
subst 53505 49537 27542 53507 49567
subst 27560 8 13 3582 27563
subst 27524 27542 49537 53508 53509
subst 52226 9 49537 53510 52009
intro 53511
gen 53512
mp 53496 53504 53513
gen 53514
mp 16 53493 53515
intro 53516
+ 6 193
s 51993
= 53518 53519
imp 10 53520
all 53521
+ 193 0
= 53523 25438
ind 10
+ 6 0
= 53526 1
subst 52168 1 4128 53454 52190
add0 193
law 53529
subst 53527 193 25438 53528 53530
mp 53524 53525 53531
+ 168 6
= 53533 1
s 7
s 49542
= 53536 1
subst 28431 9 51993 52012 28433
= 53536 193
refl 53535
law 53540
subst 53539 7 9 3582 53541
subst 53537 2678 53519 53538 53542
addS 6 1
law 53544
subst 53534 53535 53519 53543 53545
intro 53546
gen 53547
mp 53522 53532 53548
gen 53549
mp 12 53517 53550
intro 53551
+ 0 193
= 53553 193
imp 3 53554
all 53555
+ 0 0
= 53557 0
ind 3
mp 53558 53559 38479
+ 0 6
= 53561 1
s 2
s 41940
= 53564 193
refl 53563
law 53566
subst 53565 2 1 3582 53567
addS 0 1
law 53569
subst 53562 53563 193 53568 53570
intro 53571
gen 53572
mp 53556 53560 53573
mp 4 53552 53574"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 5
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 1
theorem result21 : part21.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part21.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 1 result17
    (link Peanis.Theory.pa target part17.rest 1 result18
    (link Peanis.Theory.pa target part18.rest 1 result19
    (link Peanis.Theory.pa target part19.rest 5 result20
    (link Peanis.Theory.pa target part20.rest 1 result21 bodyOk))))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n7 + n12) = n3) → False)) → False) → (((n7 + n8) = n3) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n7) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + (n9 * n10))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + (n11 + (n9 * n10)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n6)) → False)) → False) → False)) → False))))))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n7 + n12) = n3) → False)) → False) → (((n7 + n8) = n3) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n7) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + (n9 * n10))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + (n11 + (n9 * n10)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + n7) = n3) → False)) → False) → (((∀ n7 : Nat, (((n4 + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) + n7) = n4) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n4 + n7) = ((Nat.succ (Nat.succ 0)) * n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n4 + n7) = ((Nat.succ (Nat.succ 0)) * n4)) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = ((Nat.succ (Nat.succ 0)) * n4)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n4) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((Nat.succ n4) * n5) = n6))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((Nat.succ n0) * n1) = n2) → ((((((Nat.succ n0) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ n0)) → False)) → False) → (((((Nat.succ n0) * n3) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n3))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n7 + n12) = n3)) → (((n7 + n8) = n3) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n7) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + (n9 * n10))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + (n11 + (n9 * n10)))))))))))))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n6)))))))))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n7 + n12) = n3)) → (((n7 + n8) = n3) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n7) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + (n9 * n10))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + (n11 + (n9 * n10)))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6))))))))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n4 + n7) = n3)) → ((∃ n7 : Nat, ((n4 + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((((∃ n7 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) + n7) = n4)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n4 + n7) = ((Nat.succ (Nat.succ 0)) * n4))) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n4 + n7) = ((Nat.succ (Nat.succ 0)) * n4)) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = ((Nat.succ (Nat.succ 0)) * n4))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n4)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (((Nat.succ n4) * n5) = n6))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((Nat.succ n0) * n1) = n2) → (((((Nat.succ n0) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ n0))) ∧ ((((Nat.succ n0) * n3) + n4) = n2))))) → (n1 = n3)))))))))) :=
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
