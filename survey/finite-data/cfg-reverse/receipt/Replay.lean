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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n3
v n2
+ 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
= 3 4
imp 12 8
all 13
imp 14 8
imp 15 8
+ 4 2
= 0 17
imp 18 8
imp 15 19
imp 20 8
imp 21 8
all 22
imp 23 8
imp 16 24
imp 11 25
all 26
all 27
all 28
= 3 5
imp 30 8
all 31
imp 32 8
+ 0 2
z
s 35
+ 34 36
= 37 5
imp 38 8
all 39
imp 40 8
imp 33 41
all 42
all 43
imp 44 8
imp 29 45
imp 46 8"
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
= 2 5
bot
imp 37 38
all 39
imp 40 38
all 41
= 5 1
= 25 5
imp 44 38
all 45
imp 46 38
imp 43 47
all 48
all 49
v n3
+ 51 1
= 52 17
imp 53 38
all 54
imp 55 38
= 52 5
imp 57 38
all 58
imp 59 38
imp 47 60
imp 56 61
all 62
all 63
all 64
+ 51 5
+ 66 1
= 67 18
imp 68 38
all 69
imp 70 38
imp 71 56
all 72
all 73
all 74
s 17
+ 76 1
= 77 6
imp 78 38
all 79
imp 80 38
imp 47 81
all 82
all 83
= 1 0
imp 85 38
s 1
= 5 87
imp 88 38
all 89
imp 90 38
imp 86 91
all 92
imp 47 38
= 8 17
imp 95 38
all 96
imp 97 38
imp 94 98
all 99
all 100
imp 43 38
= 77 5
imp 103 38
all 104
imp 105 38
imp 102 106
imp 47 107
all 108
all 109
= 7 17
imp 111 38
all 112
imp 113 38
imp 94 114
all 115
all 116
imp 106 38
imp 118 98
all 119
all 120
s 66
+ 122 1
= 123 18
imp 124 38
all 125
imp 126 38
s 51
+ 128 1
= 129 17
imp 130 38
all 131
imp 132 38
imp 127 133
all 134
all 135
all 136
+ 51 17
= 7 138
imp 139 38
all 140
imp 141 38
= 7 51
imp 143 38
all 144
imp 145 38
imp 146 38
= 5 52
imp 148 38
imp 146 149
imp 150 38
imp 151 38
all 152
imp 153 38
imp 147 154
imp 142 155
all 156
all 157
all 158
s 0
+ 8 160
= 161 17
imp 162 38
all 163
imp 164 38
imp 114 165
all 166
all 167
hyp
mp 159 169 169
mp 168 170 169
intro 171
intro 172
+ 25 160
= 174 51
imp 175 38
all 176
imp 177 38
spec 176 1 169
= 1 51
+ 76 5
= 181 1
+ 160 13
+ 18 160
= 1 184
= 184 1
+ 13 160
+ 5 17
+ 188 160
= 189 1
+ 160 5
+ 1 191
+ 160 1
+ 5 193
+ 160 8
= 194 195
spec 29 1 169
spec 28 160 197
spec 196 5 198
+ 5 160
+ 1 200
+ 17 160
+ 5 202
= 203 8
+ 1 17
= 25 205
spec 15 5 169
spec 206 160 207
refl 201
law 209
subst 204 200 191 208 210
+ 188 1
= 212 26
spec 23 1 169
spec 22 5 214
spec 213 160 215
subst 190 201 192 211 216
subst 190 192 183 199 217
+ 1 160
= 184 219
spec 206 1 207
refl 161
law 222
subst 220 8 13 221 223
subst 186 187 183 218 224
subst 185 161 183 225 223
+ 191 1
+ 160 17
+ 228 5
= 229 1
+ 160 18
= 231 193
refl 195
law 233
subst 232 8 13 221 234
+ 228 1
+ 160 25
= 236 237
= 227 195
all 239
spec 23 160 169
spec 240 5 241
spec 238 1 242
subst 230 195 183 235 243
= 181 13
= 76 1
= 1 202
= 202 1
+ 5 0
s 249
+ 17 0
s 251
= 252 87
add0 5
law 254
refl 250
law 256
subst 253 249 5 255 257
addS 5 0
law 259
subst 248 250 6 258 260
refl 200
law 262
subst 247 200 6 261 263
subst 246 200 191 208 264
refl 7
law 266
subst 245 6 191 265 267
subst 182 227 183 244 268
subst 182 183 161 226 269
subst 180 7 161 270 169
mp 162 179 271
intro 272
mp 178 169 273
intro 274
gen 275
mp 113 169 276
intro 277
dne 278
intro 279
gen 280
gen 281
mp 168 173 282
intro 283
spec 120 1 169
spec 119 17 285
mp 147 286 169
v n4
= 7 288
imp 289 38
all 290
imp 291 38
+ 288 1
= 17 293
imp 294 38
imp 292 295
imp 296 38
imp 297 38
all 298
imp 299 38
spec 298 1 169
+ 5 288
s 302
+ 303 1
+ 51 288
= 304 305
imp 306 38
all 307
imp 308 38
s 18
+ 310 1
+ 288 5
= 311 312
imp 313 38
all 314
imp 315 38
= 77 288
imp 317 38
all 318
imp 319 38
imp 316 320
spec 136 1 169
spec 135 17 322
spec 321 51 323
v n5
+ 17 325
s 326
+ 327 1
= 328 5
imp 329 38
all 330
imp 331 38
+ 17 51
+ 1 288
= 293 334
spec 15 51 169
spec 335 17 336
+ 325 288
= 7 338
imp 339 38
all 340
imp 341 38
+ 1 51
spec 335 1 336
= 1 312
refl 52
law 346
subst 345 52 5 169 347
subst 342 5 52 348 169
subst 342 52 343 344 349
subst 332 138 333 337 350
mp 309 324 351
mp 146 169 352
mp 148 353 348
intro 354
mp 151 301 355
intro 356
mp 300 169 357
intro 358
gen 359
mp 59 287 360
intro 361
dne 362
intro 363
intro 364
gen 365
gen 366
gen 367
mp 159 284 368
intro 369
+ 128 5
+ 371 1
= 372 18
imp 373 38
all 374
imp 375 38
s 288
+ 377 5
+ 378 1
= 379 66
imp 380 38
all 381
imp 382 38
+ 377 1
= 384 51
imp 385 38
all 386
imp 387 38
imp 383 388
s 325
+ 390 5
+ 391 1
= 392 18
imp 393 38
all 394
imp 395 38
+ 390 1
= 397 17
imp 398 38
all 399
imp 400 38
imp 396 401
all 402
spec 74 76 169
spec 403 5 404
spec 389 1 405
= 372 122
imp 407 38
all 408
imp 409 38
+ 377 17
+ 411 1
+ 288 17
s 413
= 412 414
imp 415 38
all 416
imp 417 38
+ 414 1
= 419 5
imp 420 38
all 421
imp 422 38
= 412 5
imp 424 38
all 425
imp 426 38
imp 423 427
imp 418 428
+ 390 51
+ 430 1
= 431 17
imp 432 38
all 433
imp 434 38
= 431 5
imp 436 38
all 437
imp 438 38
imp 47 439
imp 435 440
all 441
s 25
spec 64 77 169
spec 442 443 444
spec 429 8 445
= 77 443
= 371 1
imp 448 427
spec 49 77 169
spec 449 443 450
s 52
= 129 452
spec 11 17 169
spec 453 1 454
mp 447 451 455
mp 410 446 456
mp 127 457 169
mp 376 406 458
intro 459
gen 460
gen 461
gen 462
mp 137 370 463
intro 464
imp 98 38
spec 116 1 169
spec 115 5 467
mp 466 468 169
mp 106 169 469
intro 470
dne 471
intro 472
gen 473
gen 474
mp 121 465 475
intro 476
= 1 5
imp 478 38
spec 109 1 169
spec 108 5 480
imp 60 38
= 8 51
imp 483 38
all 484
imp 485 38
imp 482 486
spec 100 5 169
spec 487 1 488
mp 94 489 169
mp 98 481 490
= 17 1
imp 492 60
spec 49 5 169
spec 493 1 494
refl 1
law 496
subst 478 1 5 169 497
mp 43 495 498
mp 47 169 499
intro 500
mp 479 491 501
intro 502
gen 503
gen 504
mp 117 477 505
intro 506
spec 92 1 169
mp 86 508 169
spec 386 1 169
= 378 1
= 1 413
refl 66
law 513
subst 512 66 17 169 514
refl 17
law 516
subst 180 17 66 515 517
= 378 293
= 1 17
refl 5
law 521
subst 520 5 87 169 522
+ 160 343
+ 51 87
+ 288 6
= 1 526
= 526 1
+ 51 193
+ 288 191
= 530 1
+ 160 52
+ 160 312
= 533 193
refl 532
law 535
subst 534 52 343 344 536
+ 288 193
+ 160 293
= 538 539
+ 325 8
+ 325 1
+ 5 542
= 541 543
all 544
spec 29 51 169
spec 545 160 546
spec 540 1 547
subst 531 532 524 537 548
= 526 293
= 6 1
spec 15 1 169
spec 14 160 552
= 1 200
= 200 1
+ 1 0
s 556
= 250 87
add0 1
law 559
refl 557
law 561
subst 558 556 1 560 562
addS 1 0
law 564
subst 555 557 87 563 565
refl 219
law 567
subst 554 219 87 566 568
subst 551 219 193 553 569
refl 525
law 571
subst 550 87 193 570 572
subst 528 529 524 549 573
subst 527 525 524 574 572
+ 160 51
+ 576 1
+ 160 288
+ 578 5
= 579 1
+ 578 1
= 581 539
spec 240 51 241
spec 582 1 583
subst 580 532 524 537 584
= 378 13
= 377 1
+ 51 160
spec 335 160 336
+ 288 160
= 1 590
= 590 1
+ 51 0
s 593
+ 288 0
s 595
= 596 87
add0 51
law 598
refl 594
law 600
subst 597 593 51 599 601
addS 51 0
law 603
subst 592 594 128 602 604
refl 588
law 606
subst 591 588 128 605 607
subst 587 588 576 589 608
refl 129
law 610
subst 586 128 576 609 611
subst 511 577 524 585 612
subst 511 524 525 575 613
subst 519 87 5 523 614
subst 511 66 17 518 615
mp 130 510 616
intro 617
mp 388 169 618
intro 619
gen 620
mp 90 509 621
intro 622
dne 623
mp 133 169 624
intro 625
= 51 1
= 51 52
subst 478 1 0 169 497
= 1 593
add0 17
law 631
refl 251
law 633
subst 630 251 17 632 634
subst 628 0 1 629 635
subst 627 25 5 169 636
mp 32 169 637
intro 638
dne 639
mp 133 169 640
intro 641
mp 86 626 642
intro 643
dne 644
mp 133 169 645
intro 646
gen 647
mp 46 169 648
intro 649
dne 650
intro 651
intro 652
gen 653
gen 654
mp 110 507 655
intro 656
= 8 76
imp 658 38
all 659
imp 660 38
imp 118 661
all 662
imp 100 663
all 664
imp 41 38
= 8 0
imp 667 38
all 668
imp 669 38
imp 666 670
all 671
ind 100
spec 41 1 169
mp 41 169 674
intro 675
dne 676
intro 677
gen 678
mp 672 673 679
= 25 128
imp 681 38
all 682
imp 683 38
= 8 377
imp 685 38
all 686
imp 687 38
spec 83 1 169
spec 82 17 689
= 293 5
imp 691 38
all 692
imp 693 38
imp 694 38
= 8 288
imp 696 38
all 697
imp 698 38
imp 695 699
spec 700 1 169
= 384 5
imp 702 38
all 703
imp 704 38
= 384 6
imp 706 38
all 707
imp 708 38
imp 694 709
spec 83 17 169
spec 710 1 711
mp 60 712 169
subst 705 87 5 523 713
mp 133 169 714
intro 715
mp 482 701 716
mp 486 690 717
subst 688 87 5 523 718
mp 684 169 719
intro 720
gen 721
mp 90 509 722
intro 723
dne 724
mp 661 169 725
intro 726
= 8 128
imp 728 38
all 729
imp 730 38
spec 41 6 169
subst 731 0 1 629 732
mp 661 169 733
intro 734
mp 86 727 735
intro 736
dne 737
intro 738
gen 739
intro 740
gen 741
mp 665 680 742
mp 101 657 743
intro 744
= 87 0
imp 746 38
= 6 87
imp 748 38
all 749
imp 750 38
imp 747 751
imp 92 752
all 753
= 0 0
imp 755 38
= 0 87
imp 757 38
all 758
imp 759 38
imp 756 760
ind 92
refl 0
law 763
mp 755 169 764
intro 765
dne 766
intro 767
mp 761 762 768
= 87 87
spec 749 1 169
refl 87
law 772
mp 770 771 773
intro 774
intro 775
intro 776
gen 777
mp 754 769 778
mp 93 745 779
intro 780
= 129 76
imp 782 38
all 783
imp 784 38
spec 783 1 169
= 371 87
= 1 66
refl 25
law 789
subst 788 25 5 169 790
subst 520 5 25 791 522
+ 160 205
= 1 122
= 122 1
+ 205 160
+ 5 51
+ 797 160
= 798 1
+ 1 228
spec 196 17 198
+ 1 202
+ 5 588
= 803 8
= 52 343
spec 15 17 169
spec 805 160 806
refl 802
law 808
subst 804 202 228 807 809
+ 797 1
+ 5 52
= 811 812
spec 22 17 214
spec 813 160 814
subst 799 802 800 810 815
subst 799 800 793 801 816
s 205
= 1 798
+ 205 0
s 820
+ 797 0
s 822
= 823 87
add0 205
law 825
refl 821
law 827
subst 824 820 205 826 828
addS 205 0
law 830
subst 799 821 818 829 831
refl 796
law 833
subst 819 796 818 832 834
= 122 87
spec 805 1 806
refl 443
law 838
subst 836 25 205 837 839
subst 795 818 796 835 840
subst 795 796 793 817 841
subst 794 443 793 842 839
+ 576 5
= 844 1
+ 160 66
= 846 193
refl 237
law 848
subst 847 25 205 837 849
= 577 532
spec 240 17 241
spec 851 1 852
subst 845 237 793 850 853
= 371 13
= 128 1
= 1 588
= 588 1
= 594 87
refl 252
law 860
subst 859 251 17 632 861
addS 17 0
law 863
subst 858 252 76 862 864
refl 202
law 866
subst 857 202 76 865 867
subst 856 202 228 807 868
refl 77
law 870
subst 855 76 228 869 871
subst 448 236 793 854 872
subst 448 793 443 843 873
subst 787 25 5 792 874
mp 78 786 875
intro 876
mp 785 169 877
intro 878
gen 879
mp 46 169 880
intro 881
dne 882
intro 883
gen 884
gen 885
mp 84 781 886
intro 887
= 293 51
imp 889 38
all 890
imp 891 38
spec 890 1 169
+ 52 5
= 894 18
+ 312 1
= 896 52
= 312 51
imp 897 898
+ 325 17
+ 900 1
= 901 8
= 900 5
imp 902 903
all 904
spec 35 52 169
spec 905 17 906
spec 899 5 907
+ 312 17
= 909 1
+ 1 797
+ 413 5
= 1 912
= 912 1
+ 17 288
+ 915 5
= 916 1
+ 5 343
+ 51 8
= 919 812
all 920
spec 29 5 169
spec 921 1 922
spec 27 51 923
+ 17 312
= 925 25
refl 812
law 927
subst 926 52 343 344 928
+ 915 1
+ 17 293
= 930 931
= 67 919
all 933
spec 23 5 169
spec 934 51 935
spec 932 1 936
subst 917 812 918 929 937
subst 917 918 911 924 938
= 912 13
spec 335 5 336
refl 67
law 942
subst 940 66 797 941 943
subst 914 811 911 939 944
subst 913 67 911 945 943
+ 343 5
+ 302 17
= 948 1
+ 1 66
+ 5 413
= 951 8
refl 950
law 953
subst 952 66 797 941 954
+ 302 1
+ 5 293
= 956 957
spec 22 51 214
spec 958 5 959
subst 949 950 911 955 960
= 909 205
refl 894
law 963
subst 962 52 343 344 964
subst 910 947 911 961 965
subst 910 911 67 946 966
subst 910 67 18 169 967
mp 895 908 968
mp 53 893 969
intro 970
mp 892 169 971
intro 972
gen 973
mp 70 169 974
intro 975
dne 976
intro 977
gen 978
gen 979
gen 980
mp 75 888 981
intro 982
= 293 17
imp 984 38
all 985
imp 986 38
= 542 51
imp 988 38
all 989
imp 990 38
+ 288 8
= 992 17
spec 989 8 169
+ 325 18
= 995 1
subst 345 52 17 169 347
subst 180 17 52 997 517
= 995 13
= 1 288
= 1 900
refl 312
law 1002
subst 1001 312 51 169 1003
refl 51
law 1005
subst 1000 51 312 1004 1006
+ 1 302
+ 900 5
= 1 1009
= 1009 1
+ 326 5
= 1012 1
+ 5 334
spec 27 288 923
+ 325 5
+ 17 1016
= 1017 25
+ 1 325
= 542 1019
spec 15 288 169
spec 1020 1 1021
refl 957
law 1023
subst 1018 293 334 1022 1024
+ 326 1
+ 17 542
= 1026 1027
spec 934 288 935
spec 1028 1 1029
subst 1013 957 1014 1025 1030
subst 1013 1014 1008 1015 1031
= 1009 13
spec 1020 5 1021
refl 896
law 1035
subst 1033 312 302 1034 1036
subst 1011 956 1008 1032 1037
subst 1010 896 1008 1038 1036
+ 288 13
+ 325 188
= 1041 1
+ 1 312
+ 5 900
= 1044 8
refl 1043
law 1046
subst 1045 312 302 1034 1047
v n6
+ 1049 8
+ 1049 1
+ 5 1051
= 1050 1052
all 1053
spec 29 288 169
spec 1054 1 1055
spec 544 5 1056
subst 1042 1043 1008 1048 1057
= 995 542
refl 992
law 1060
subst 1059 8 13 221 1061
subst 996 1040 1008 1058 1062
subst 996 1008 896 1039 1063
subst 999 312 51 1007 1064
subst 996 52 17 998 1065
mp 993 994 1066
intro 1067
mp 991 169 1068
intro 1069
gen 1070
mp 55 169 1071
intro 1072
dne 1073
mp 987 169 1074
intro 1075
gen 1076
mp 55 169 1077
intro 1078
dne 1079
intro 1080
intro 1081
gen 1082
gen 1083
gen 1084
mp 65 983 1085
intro 1086
= 249 1
spec 45 0 169
= 251 1
subst 1090 5 1 169 255
mp 1088 1089 1091
intro 1092
intro 1093
gen 1094
gen 1095
mp 50 1087 1096
intro 1097
spec 39 1 169
spec 3 1 169
mp 3 1099 1100
intro 1101
gen 1102
mp 42 1098 1103
intro 1104
+ 17 87
+ 5 87
= 1106 1107
imp 1108 32
imp 33 1109
all 1110
= 249 556
imp 1112 43
ind 33
subst 1090 556 1 560 169
= 1 251
refl 249
law 1117
subst 1116 249 5 255 1118
subst 492 249 1 1115 1119
intro 1120
mp 1113 1114 1121
= 443 9
inj 25 8
law 1124
+ 51 6
= 1126 1
addS 5 1
law 1128
subst 1127 1107 9 1129 169
= 1 1126
addS 17 1
law 1132
refl 1106
law 1134
subst 1131 1106 443 1133 1135
subst 795 1106 9 1130 1136
mp 1123 1125 1137
mp 31 169 1138
intro 1139
intro 1140
gen 1141
mp 1111 1122 1142
gen 1143
gen 1144
mp 36 1105 1145
intro 1146
+ 51 18
= 1148 1
+ 138 5
= 1150 1
+ 333 1
+ 17 52
= 1152 1153
spec 934 17 935
spec 1154 1 1155
= 1150 13
spec 805 5 806
refl 19
law 1159
subst 1157 18 188 1158 1160
subst 1151 212 26 1156 1161
= 1 1150
+ 138 1
+ 51 25
= 1164 1165
= 896 992
all 1167
spec 23 17 169
spec 1168 5 1169
spec 1166 1 1170
subst 1163 19 20 1171 1160
subst 1149 19 26 1162 1172
gen 1173
gen 1174
gen 1175
mp 30 1147 1176
intro 1177
+ 18 87
+ 17 1107
= 1179 1180
imp 21 1181
all 1182
+ 8 0
+ 5 556
= 1184 1185
ind 21
+ 18 0
= 1188 1
= 18 25
= 1 249
refl 556
law 1192
subst 1191 556 1 560 1193
refl 8
law 1195
subst 1190 1 556 1194 1196
add0 8
law 1198
subst 1189 8 1185 1197 1199
mp 1186 1187 1200
+ 138 6
= 1202 1
s 19
s 1150
= 1205 1
s 20
s 1148
= 1208 1
+ 17 9
+ 51 310
= 1211 52
+ 17 6
= 1 1213
refl 1107
law 1215
subst 1214 1107 9 1129 1216
refl 1210
law 1218
subst 1212 9 1107 1217 1219
= 1 1211
addS 17 8
law 1222
subst 1221 1210 1207 1223 1219
subst 1209 1210 1180 1220 1224
= 1205 87
refl 1204
law 1227
subst 1226 19 20 169 1228
subst 1206 1207 1180 1225 1229
addS 18 1
law 1231
subst 1203 1204 1180 1230 1232
intro 1233
gen 1234
mp 1183 1201 1235
gen 1236
gen 1237
mp 24 1178 1238
intro 1239
+ 87 5
= 1107 1241
imp 14 1242
all 1243
= 556 2
ind 14
+ 0 5
= 1 1247
refl 2
law 1249
subst 1248 2 1 1100 1250
subst 1088 1 2 1251 560
mp 1245 1246 1252
= 1213 1
= 310 1
s 13
+ 6 17
= 1 1257
spec 11 1 169
spec 10 5 1259
refl 1241
law 1261
subst 1258 1241 1256 1260 1262
= 310 87
refl 9
law 1265
subst 1264 8 13 169 1266
subst 1255 1256 1241 1263 1267
subst 1254 9 1241 1268 1129
intro 1269
gen 1270
mp 1244 1253 1271
gen 1272
mp 16 1240 1273
intro 1274
+ 6 87
s 1107
= 1276 1277
imp 10 1278
all 1279
+ 87 0
= 1281 557
ind 10
+ 6 0
= 1284 1
subst 748 1 556 1194 773
add0 87
law 1287
subst 1285 87 557 1286 1288
mp 1282 1283 1289
+ 76 6
= 1291 1
s 7
s 181
= 1294 1
s 9
s 310
= 1297 87
refl 1296
law 1299
subst 1298 9 1107 1217 1300
= 1294 87
refl 1293
law 1303
subst 1302 7 9 169 1304
subst 1295 1296 1277 1301 1305
addS 6 1
law 1307
subst 1292 1293 1277 1306 1308
intro 1309
gen 1310
mp 1280 1290 1311
gen 1312
mp 12 1275 1313
intro 1314
+ 0 87
= 1316 87
imp 3 1317
all 1318
+ 0 0
= 1320 0
ind 3
add0 0
law 1323
mp 1321 1322 1324
+ 0 6
= 1326 1
s 2
s 1247
= 1329 87
refl 1328
law 1331
subst 1330 2 1 169 1332
addS 0 1
law 1334
subst 1327 1328 87 1333 1335
intro 1336
gen 1337
mp 1319 1325 1338
mp 4 1315 1339"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((n2 = (n0 + n3)) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((n1 + n2) + (Nat.succ 0)) = n0) → False)) → False)))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + n1))) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → False) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (n2 = (n0 + n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((n1 + n2) + (Nat.succ 0)) = n0)))))) :=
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
