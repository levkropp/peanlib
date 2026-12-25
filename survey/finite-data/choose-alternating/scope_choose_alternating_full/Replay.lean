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
+ 2 2
= 31 140
imp 141 10
all 142
imp 143 10
= 6 140
imp 145 10
all 146
imp 147 10
imp 148 10
imp 144 149
imp 149 144
imp 151 10
imp 150 152
imp 153 10
all 154
+ 83 2
* 83 26
s 157
= 156 158
imp 159 10
all 160
imp 161 10
* 2 158
+ 163 82
= 33 164
imp 165 10
all 166
imp 167 10
imp 168 10
imp 162 169
imp 170 10
* 83 4
s 172
= 156 173
imp 174 10
all 175
imp 176 10
v n5
* 2 173
+ 179 82
= 178 180
imp 181 10
all 182
imp 183 10
imp 184 10
imp 177 185
imp 186 10
+ 5 2
v n12
s 189
= 188 190
imp 191 10
all 192
imp 193 10
v n10
* 5 195
s 196
= 3 197
imp 198 10
all 199
imp 200 10
v n11
* 2 197
+ 203 0
= 202 204
imp 205 10
all 206
imp 207 10
imp 208 10
imp 201 209
imp 210 10
* 5 40
s 212
= 25 213
imp 214 10
all 215
imp 216 10
v n9
* 2 213
+ 219 14
= 218 220
imp 221 10
all 222
imp 223 10
imp 224 10
imp 217 225
imp 226 10
v n13
s 228
s 229
+ 230 2
= 231 4
imp 232 10
all 233
imp 234 10
= 2 82
imp 235 236
+ 4 2
= 238 229
imp 239 10
all 240
imp 241 10
+ 33 0
v n16
s 244
= 243 245
v n21
s 247
= 25 248
imp 249 10
all 250
imp 251 10
imp 252 120
all 253
all 254
s 178
+ 256 2
v n19
s 258
s 259
* 260 6
s 261
= 257 262
imp 263 10
all 264
imp 265 10
* 2 262
+ 267 178
= 14 268
imp 269 10
all 270
imp 271 10
imp 272 10
imp 266 273
imp 274 10
imp 275 10
imp 255 276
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
= 25 189
imp 288 10
all 289
imp 290 10
imp 291 120
all 292
all 293
s 195
* 295 6
s 296
= 188 297
imp 298 10
all 299
imp 300 10
* 2 297
+ 302 4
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
= 25 40
imp 323 10
all 324
imp 325 10
imp 326 120
all 327
all 328
s 26
* 330 6
s 331
= 3 332
imp 333 10
all 334
imp 335 10
* 2 332
+ 337 0
= 14 338
imp 339 10
all 340
imp 341 10
imp 342 10
imp 336 343
imp 344 10
imp 345 10
imp 329 346
imp 347 10
imp 348 10
imp 100 349
imp 350 10
imp 351 10
all 352
imp 353 10
imp 354 10
all 355
imp 356 10
* 6 2
* 358 4
= 359 14
imp 360 10
imp 357 361
imp 362 10
imp 363 10
imp 322 364
imp 365 10
imp 366 10
imp 287 367
imp 368 10
imp 369 10
imp 246 370
imp 371 10
imp 372 10
all 373
imp 374 10
imp 375 10
all 376
imp 377 10
imp 378 10
all 379
imp 380 10
imp 381 10
all 382
imp 383 10
imp 242 384
imp 385 10
imp 237 386
imp 387 10
= 4 140
imp 389 10
all 390
imp 391 10
+ 0 6
s 393
+ 394 2
s 5
* 396 195
s 397
= 395 398
imp 399 10
all 400
imp 401 10
* 2 398
+ 403 393
= 202 404
imp 405 10
all 406
imp 407 10
imp 408 10
imp 402 409
imp 410 10
* 396 40
s 412
= 25 413
imp 414 10
all 415
imp 416 10
* 2 413
+ 418 14
= 218 419
imp 420 10
all 421
imp 422 10
imp 423 10
imp 417 424
imp 425 10
imp 426 10
imp 411 427
imp 428 10
imp 392 429
imp 392 10
= 3 398
imp 432 10
all 433
imp 434 10
+ 403 0
= 202 436
imp 437 10
all 438
imp 439 10
imp 440 10
imp 435 441
imp 442 10
+ 14 6
s 444
+ 445 2
= 446 413
imp 447 10
all 448
imp 449 10
+ 418 444
= 218 451
imp 452 10
all 453
imp 454 10
imp 455 10
imp 450 456
imp 457 10
imp 458 10
imp 443 459
imp 460 10
imp 431 461
imp 462 10
imp 430 463
imp 464 10
imp 388 465
imp 227 466
imp 211 467
imp 194 468
all 469
all 470
all 471
all 472
s 40
s 474
* 475 26
s 476
= 3 477
imp 478 10
all 479
imp 480 10
* 2 477
+ 482 0
= 33 483
imp 484 10
all 485
imp 486 10
imp 487 10
imp 481 488
imp 489 10
* 475 4
s 491
= 25 492
imp 493 10
all 494
imp 495 10
* 2 492
+ 497 14
= 178 498
imp 499 10
all 500
imp 501 10
imp 502 10
imp 496 503
imp 504 10
s 218
+ 506 2
= 507 40
imp 508 10
all 509
imp 510 10
imp 511 236
+ 40 2
= 513 218
imp 514 10
all 515
imp 516 10
+ 202 0
= 518 189
v n17
= 25 520
imp 521 10
all 522
imp 523 10
imp 524 120
all 525
all 526
v n15
s 528
* 529 6
s 530
= 257 531
imp 532 10
all 533
imp 534 10
* 2 531
+ 536 178
= 14 537
imp 538 10
all 539
imp 540 10
imp 541 10
imp 535 542
imp 543 10
imp 544 10
imp 527 545
imp 546 10
imp 547 10
imp 100 548
imp 549 10
imp 550 10
all 551
imp 552 10
imp 553 10
all 554
imp 555 10
= 25 244
imp 557 10
all 558
imp 559 10
imp 560 120
all 561
all 562
v n14
s 564
* 565 6
s 566
= 188 567
imp 568 10
all 569
imp 570 10
* 2 567
+ 572 4
= 14 573
imp 574 10
all 575
imp 576 10
imp 577 10
imp 571 578
imp 579 10
imp 580 10
imp 563 581
imp 582 10
imp 583 10
imp 100 584
imp 585 10
imp 586 10
all 587
imp 588 10
imp 589 10
all 590
imp 591 10
imp 592 364
imp 593 10
imp 594 10
imp 556 595
imp 596 10
imp 597 10
imp 519 598
imp 599 10
imp 600 10
all 601
imp 602 10
imp 603 10
all 604
imp 605 10
imp 606 10
all 607
imp 608 10
imp 609 10
all 610
imp 611 10
imp 517 612
imp 613 10
imp 512 614
imp 615 10
= 40 140
imp 617 10
all 618
imp 619 10
+ 6 2
= 14 621
imp 620 622
imp 620 10
+ 14 2
= 6 625
imp 624 626
imp 627 10
imp 623 628
imp 629 10
imp 616 630
imp 505 631
imp 490 632
imp 473 633
imp 187 634
imp 171 635
all 636
all 637
all 638
all 639
all 640
all 641
all 642
all 643
all 644
imp 645 10
imp 155 646
imp 647 10
imp 648 10
imp 139 649
imp 650 10
imp 651 10
imp 81 652
imp 653 10"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
+ 51 1
= 236 6
imp 237 89
all 238
imp 239 89
all 240
= 236 17
imp 242 89
all 243
imp 244 89
= 236 5
imp 246 89
all 247
imp 248 89
= 236 69
imp 250 89
all 251
imp 252 89
imp 249 253
imp 245 254
all 255
all 256
* 117 1
= 258 17
imp 259 89
all 260
imp 261 89
= 258 69
imp 263 89
all 264
imp 265 89
imp 262 266
all 267
all 268
all 269
imp 178 113
all 271
all 272
= 25 69
imp 274 89
all 275
imp 276 89
imp 249 277
all 278
all 279
= 8 117
imp 281 89
all 282
imp 283 89
= 59 17
imp 285 89
all 286
imp 287 89
imp 284 288
imp 249 289
all 290
imp 126 89
imp 291 292
imp 293 89
imp 294 89
imp 249 295
imp 296 89
imp 297 89
all 298
imp 299 89
all 300
all 301
s 117
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 17
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
imp 316 89
all 317
imp 318 89
all 319
all 320
* 173 117
s 322
= 7 323
imp 324 89
all 325
imp 326 89
* 323 1
+ 328 5
= 329 132
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
* 1 323
+ 337 5
= 132 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 327 343
imp 344 89
imp 336 345
all 346
all 347
all 348
all 349
imp 345 89
all 351
imp 352 89
all 353
all 354
all 355
imp 249 202
all 357
* 5 5
* 5 359
s 360
= 58 361
imp 362 89
all 363
imp 364 89
imp 249 365
all 366
* 117 17
* 368 59
* 153 70
= 369 370
all 371
all 372
all 373
all 374
= 236 132
imp 376 89
all 377
imp 378 89
= 8 132
imp 380 89
all 381
imp 382 89
v n5
= 59 384
imp 385 89
all 386
imp 387 89
imp 383 388
imp 249 389
all 390
= 25 117
imp 392 89
all 393
imp 394 89
= 7 17
imp 396 89
all 397
imp 398 89
* 173 384
s 400
* 401 5
* 303 384
s 403
* 404 1
s 405
= 402 406
imp 407 89
all 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 399 413
imp 395 414
imp 391 415
imp 379 416
all 417
all 418
all 419
all 420
s 70
* 5 422
+ 423 1
* 17 424
s 425
s 69
* 427 422
= 426 428
all 429
all 430
all 431
= 59 117
imp 433 89
all 434
imp 435 89
imp 209 436
imp 249 437
all 438
= 7 117
imp 440 89
all 441
imp 442 89
* 6 132
s 444
* 445 1
* 303 132
s 447
* 448 17
s 449
= 446 450
imp 451 89
all 452
imp 453 89
imp 443 454
all 455
imp 456 89
all 457
imp 458 89
imp 439 459
imp 245 460
all 461
all 462
s 308
+ 368 5
* 464 465
+ 17 466
* 1 465
+ 468 17
* 469 303
+ 470 5
= 467 471
all 472
all 473
all 474
all 475
= 174 448
imp 477 89
all 478
imp 479 89
* 1 448
+ 481 17
= 384 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
* 448 1
= 490 5
imp 491 89
all 492
imp 493 89
+ 384 5
= 495 482
imp 496 89
all 497
imp 498 89
imp 499 89
imp 480 500
imp 501 89
imp 494 502
imp 489 503
all 504
all 505
all 506
all 507
all 508
= 236 117
imp 510 89
all 511
imp 512 89
= 59 132
imp 514 89
all 515
imp 516 89
imp 284 517
imp 249 518
all 519
= 5 482
imp 521 89
all 522
imp 523 89
imp 524 89
imp 480 525
imp 526 89
= 174 384
imp 528 89
all 529
imp 530 89
v n6
* 173 532
s 533
= 7 534
imp 535 89
all 536
imp 537 89
v n7
* 1 534
+ 540 5
= 539 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 538 546
imp 547 89
= 117 541
imp 549 89
all 550
imp 551 89
imp 552 89
imp 538 553
imp 554 89
imp 548 555
imp 531 556
all 557
all 558
imp 559 89
imp 527 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 284 565
imp 520 566
imp 513 567
all 568
all 569
all 570
all 571
imp 345 383
all 573
all 574
all 575
all 576
imp 205 399
all 578
all 579
s 132
+ 581 1
s 384
= 582 583
imp 584 89
all 585
imp 586 89
* 581 5
+ 588 117
= 589 384
* 581 1
+ 591 17
= 592 384
imp 593 209
imp 590 594
imp 587 595
all 596
all 597
all 598
all 599
all 600
all 601
= 174 303
imp 603 89
all 604
imp 605 89
+ 308 17
= 607 132
imp 608 89
all 609
imp 610 89
imp 611 89
imp 606 612
imp 613 89
= 309 132
imp 615 89
all 616
imp 617 89
imp 618 89
imp 307 619
imp 620 89
imp 621 109
imp 614 622
all 623
all 624
all 625
all 626
imp 345 336
all 628
all 629
all 630
all 631
= 7 448
imp 633 89
all 634
imp 635 89
+ 481 5
= 384 637
imp 638 89
all 639
imp 640 89
imp 641 89
imp 636 642
imp 643 89
imp 644 109
imp 489 645
all 646
all 647
all 648
all 649
all 650
= 133 5
imp 652 89
all 653
imp 654 89
* 173 132
s 656
= 7 657
imp 658 89
all 659
imp 660 89
* 1 657
+ 662 5
= 117 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 661 668
imp 669 89
imp 548 670
imp 531 671
all 672
all 673
imp 674 89
all 675
imp 676 89
imp 655 677
imp 291 678
imp 249 679
all 680
all 681
all 682
all 683
+ 303 1
s 588
= 685 686
imp 687 89
all 688
imp 689 89
* 1 686
+ 691 117
= 17 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 690 697
imp 698 89
= 174 532
imp 700 89
all 701
imp 702 89
* 173 539
s 704
= 7 705
imp 706 89
all 707
imp 708 89
v n8
* 1 705
+ 711 5
= 710 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 709 717
imp 718 89
imp 719 345
imp 703 720
all 721
all 722
imp 723 89
imp 699 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
all 732
all 733
all 734
all 735
s 51
+ 737 1
* 51 5
s 739
= 738 740
imp 741 89
all 742
imp 743 89
* 1 740
+ 745 51
= 17 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 744 751
imp 752 89
= 174 0
imp 754 89
all 755
imp 756 89
* 173 5
s 758
+ 759 1
s 173
* 761 117
s 762
= 760 763
imp 764 89
all 765
imp 766 89
* 1 763
+ 768 758
= 132 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 767 774
imp 775 89
imp 345 776
imp 757 777
all 778
all 779
imp 753 89
imp 780 781
imp 782 89
imp 783 89
imp 753 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 89
all 790
imp 791 89
* 173 710
s 793
= 7 794
imp 795 89
all 796
imp 797 89
v n9
* 1 794
+ 800 5
= 799 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 798 806
imp 807 89
imp 808 548
imp 531 809
all 810
all 811
= 174 117
imp 813 89
all 814
imp 815 89
= 384 663
imp 817 89
all 818
imp 819 89
imp 820 89
imp 661 821
imp 822 89
imp 823 548
imp 816 824
imp 812 825
all 826
all 827
all 828
all 829
all 830
all 831
all 832
imp 703 777
all 834
all 835
imp 699 89
imp 836 837
imp 838 89
imp 839 89
imp 753 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 89
all 846
imp 847 89
s 532
= 174 849
imp 850 89
all 851
imp 852 89
imp 853 777
all 854
all 855
* 581 117
s 857
+ 858 1
s 581
* 860 5
s 861
= 859 862
imp 863 89
all 864
imp 865 89
* 1 862
+ 867 857
= 17 868
imp 869 89
all 870
imp 871 89
imp 872 89
imp 866 873
imp 874 89
imp 875 89
imp 856 876
imp 877 89
imp 878 89
imp 753 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 848 887
all 888
all 889
imp 848 89
all 891
imp 892 89
all 893
= 737 0
= 1 5
imp 895 896
= 236 737
imp 898 89
all 899
imp 900 89
= 7 737
imp 902 89
all 903
imp 904 89
* 737 1
+ 906 5
= 907 17
imp 908 89
all 909
imp 910 89
imp 911 89
imp 905 912
imp 913 89
imp 901 914
imp 915 89
imp 897 916
imp 917 89
= 1 51
imp 197 919
imp 918 920
all 921
all 922
+ 1 1
= 5 924
imp 925 89
all 926
imp 927 89
= 906 5
imp 929 89
all 930
imp 931 89
imp 928 932
imp 932 928
imp 934 89
imp 933 935
imp 936 89
all 937
imp 221 89
all 939
imp 940 89
imp 941 196
all 942
= 258 18
imp 944 89
all 945
imp 946 89
= 258 5
imp 948 89
all 949
imp 950 89
imp 947 951
imp 262 952
all 953
all 954
all 955
imp 947 262
imp 951 957
all 958
all 959
all 960
+ 17 153
+ 0 258
= 962 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
= 70 5
imp 971 89
all 972
imp 973 89
imp 970 974
all 975
all 976
* 132 5
+ 117 978
* 132 1
+ 17 980
= 979 981
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
+ 17 978
+ 117 980
= 989 990
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 988 997
all 998
all 999
all 1000
+ 69 1
= 1002 117
imp 1003 89
imp 443 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 249 1012
all 1013
all 1014
= 17 0
= 5 0
imp 1016 1017
= 7 132
imp 1019 89
all 1020
imp 1021 89
+ 368 1
= 1023 132
imp 1024 89
imp 1022 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 513 1030
imp 1031 89
imp 1018 1032
imp 1033 89
imp 1006 1034
all 1035
all 1036
all 1037
all 1038
imp 1017 196
imp 245 1009
imp 1041 89
imp 1040 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
all 1047
all 1048
= 685 384
imp 1050 89
all 1051
imp 1052 89
* 132 117
+ 1054 17
= 1055 384
imp 1056 89
imp 1053 1057
imp 1058 89
= 7 384
imp 1060 89
all 1061
imp 1062 89
+ 978 1
= 1064 384
imp 1065 89
imp 1063 1066
imp 1067 89
= 117 5
= 17 1
imp 1070 89
imp 1069 1071
imp 1072 89
imp 1068 1073
imp 1059 1074
all 1075
all 1076
all 1077
all 1078
all 1079
all 1080
= 1 117
imp 1016 1082
+ 258 5
= 1084 132
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 443 1089
imp 1090 89
imp 513 1091
imp 1092 89
imp 1083 1093
imp 1094 89
imp 1095 1006
imp 1034 1096
imp 513 1097
all 1098
all 1099
all 1100
all 1101
imp 1095 1003
imp 1034 1103
all 1104
all 1105
all 1106
all 1107
= 1 17
imp 1017 1109
+ 70 5
= 1111 117
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 399 1116
imp 1117 89
imp 245 1118
imp 1119 89
imp 1110 1120
imp 1121 89
+ 132 258
= 962 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1122 1130
all 1131
all 1132
all 1133
imp 1006 1095
all 1135
all 1136
all 1137
all 1138
imp 1122 89
all 1140
imp 1141 89
all 1142
all 1143
imp 197 113
imp 974 1145
all 1146
all 1147
+ 17 132
* 384 5
+ 1149 1150
+ 17 117
* 384 1
+ 1152 1153
= 1151 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
+ 132 1150
+ 117 1153
= 1162 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1161 1170
all 1171
all 1172
all 1173
all 1174
imp 1170 1161
all 1176
all 1177
all 1178
all 1179
imp 974 970
all 1181
all 1182
+ 117 17
+ 1184 980
= 979 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 951
imp 951 1192
imp 1194 89
imp 1193 1195
imp 1196 89
all 1197
all 1198
all 1199
+ 1152 1
= 1201 5
imp 1202 89
all 1203
imp 1204 89
imp 191 1205
imp 988 1206
all 1207
all 1208
all 1209
+ 5 117
= 174 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 113
imp 988 1216
all 1217
all 1218
all 1219
imp 443 109
imp 816 1221
imp 988 1222
all 1223
all 1224
all 1225
+ 117 1150
+ 17 1153
= 1227 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
= 1162 1228
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1235 1242
imp 1170 1243
all 1244
all 1245
all 1246
all 1247
+ 17 258
= 962 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
all 1256
all 1257
* 0 5
+ 117 1259
+ 17 48
= 1260 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 109
imp 109 1268
imp 1270 89
imp 1269 1271
imp 1272 89
all 1273
all 1274
= 132 0
= 5 117
imp 1276 1277
= 236 384
imp 1279 89
all 1280
imp 1281 89
+ 1153 17
= 1283 132
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 531 1288
imp 1289 89
imp 1282 1290
imp 1291 89
imp 1278 1292
imp 1293 89
imp 1276 1109
+ 1153 5
= 1296 117
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1063 1301
imp 1302 89
imp 1282 1303
imp 1304 89
imp 1295 1305
imp 1306 89
* 532 5
+ 384 1308
* 532 1
+ 132 1310
= 1309 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 109
imp 109 1318
imp 1320 89
imp 1319 1321
imp 1322 89
imp 1307 1323
imp 1294 1324
all 1325
all 1326
all 1327
all 1328
all 1329
imp 1016 1277
+ 258 17
= 1332 132
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 816 1337
imp 1338 89
imp 513 1339
imp 1340 89
imp 1331 1341
imp 1342 89
imp 1095 109
imp 1343 1344
all 1345
all 1346
all 1347
all 1348
= 1111 0
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 399 1354
imp 1355 89
imp 245 1356
imp 1357 89
imp 1040 1358
imp 1359 89
imp 1360 196
all 1361
all 1362
= 70 117
imp 1364 89
all 1365
imp 1366 89
imp 196 1367
imp 1367 196
imp 1369 89
imp 1368 1370
imp 1371 89
imp 1122 1372
all 1373
all 1374
all 1375
+ 132 69
+ 117 70
= 1377 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1017 1082
= 1111 132
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 399 1391
imp 1392 89
imp 245 1393
imp 1394 89
imp 1386 1395
imp 1396 89
imp 1397 1109
all 1398
imp 191 1399
imp 1385 1400
all 1401
all 1402
all 1403
imp 918 196
all 1405
imp 928 1406
imp 1406 928
imp 1408 89
imp 1407 1409
imp 1410 89
all 1411
imp 928 89
imp 918 919
all 1414
imp 1413 1415
imp 1415 1413
imp 1417 89
imp 1416 1418
imp 1419 89
all 1420
= 51 924
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
* 737 5
+ 117 1427
+ 17 906
= 1428 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
= 17 924
imp 1437 89
all 1438
imp 1439 89
imp 1440 928
imp 928 1440
imp 1442 89
imp 1441 1443
imp 1444 89
imp 1436 1445
imp 1445 1436
imp 1447 89
imp 1446 1448
imp 1449 89
all 1450
all 1451
+ 138 1150
+ 1184 1153
= 1453 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 1170
all 1462
all 1463
all 1464
all 1465
imp 1170 1461
all 1467
all 1468
all 1469
all 1470
= 18 924
imp 1472 89
all 1473
imp 1474 89
imp 1475 1445
imp 1445 1475
imp 1477 89
imp 1476 1478
imp 1479 89
all 1480
all 1481
+ 5 51
= 1483 924
imp 1484 89
all 1485
imp 1486 89
imp 1487 1413
imp 1413 1487
imp 1489 89
imp 1488 1490
imp 1491 89
all 1492
= 6 924
imp 1494 89
all 1495
imp 1496 89
imp 1497 1413
imp 1413 1497
imp 1499 89
imp 1498 1500
imp 1501 89
all 1502
+ 384 117
= 1504 532
v n11
= 174 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 777
all 1511
all 1512
+ 583 1
s 799
* 1515 5
s 1516
= 1514 1517
imp 1518 89
all 1519
imp 1520 89
* 1 1517
+ 1522 384
= 17 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1521 1528
imp 1529 89
imp 1530 89
imp 1513 1531
imp 1532 89
imp 1533 89
imp 753 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
v n10
= 174 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 777
all 1548
all 1549
s 710
* 1551 5
s 1552
= 582 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 132
= 17 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 89
imp 1550 1567
imp 1568 89
imp 1569 89
imp 753 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 174 710
imp 1579 89
all 1580
imp 1581 89
imp 1582 777
all 1583
all 1584
* 849 5
s 1586
= 685 1587
imp 1588 89
all 1589
imp 1590 89
* 1 1587
+ 1592 117
= 17 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1591 1598
imp 1599 89
imp 1600 89
imp 1585 1601
imp 1602 89
imp 1603 89
imp 753 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
* 59 132
= 1613 17
s 539
+ 1615 1
= 1616 532
imp 1617 89
all 1618
imp 1619 89
imp 1620 1276
+ 532 1
= 1622 539
imp 1623 89
all 1624
imp 1625 89
+ 799 117
= 1627 1543
v n15
= 174 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 777
all 1634
all 1635
v n13
s 1637
* 1638 5
s 1639
= 1514 1640
imp 1641 89
all 1642
imp 1643 89
* 1 1640
+ 1645 384
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1644 1651
imp 1652 89
imp 1653 89
imp 1636 1654
imp 1655 89
imp 1656 89
imp 753 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
v n14
= 174 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 777
all 1671
all 1672
v n12
s 1674
* 1675 5
s 1676
= 582 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 132
= 17 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
imp 1690 89
imp 1673 1691
imp 1692 89
imp 1693 89
imp 753 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
* 59 710
= 1703 17
imp 1704 89
imp 1612 1705
imp 1706 89
imp 1707 89
imp 1702 1708
imp 1709 89
imp 1710 89
imp 1665 1711
imp 1712 89
imp 1713 89
imp 1628 1714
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
imp 1626 1728
imp 1729 89
imp 1621 1730
imp 1731 89
imp 1614 1732
imp 1612 1733
imp 1578 1734
imp 1542 1735
imp 1505 1736
all 1737
all 1738
all 1739
all 1740
all 1741
all 1742
all 1743
= 7 0
imp 1745 89
all 1746
imp 1747 89
= 51 0
imp 1748 1749
+ 0 117
= 1751 132
= 174 799
imp 1753 89
all 1754
imp 1755 89
imp 1756 777
all 1757
all 1758
* 1615 5
s 1760
= 1514 1761
imp 1762 89
all 1763
imp 1764 89
* 1 1761
+ 1766 384
= 17 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1765 1772
imp 1773 89
imp 1774 89
imp 1759 1775
imp 1776 89
imp 1777 89
imp 753 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
= 582 740
imp 1787 89
all 1788
imp 1789 89
+ 745 132
= 17 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1790 1796
imp 1797 89
imp 1798 89
imp 780 1799
imp 1800 89
imp 1801 89
imp 753 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
* 59 51
= 1811 17
imp 1812 89
imp 1612 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1786 1819
imp 1820 89
imp 1821 89
imp 1752 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 102 1836
imp 1837 89
imp 1750 1838
imp 1839 89
all 1840
imp 191 89
imp 1842 209
all 1843
all 1844
= 685 740
imp 1846 89
all 1847
imp 1848 89
+ 745 117
= 17 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1849 1855
imp 1856 89
imp 1857 89
imp 780 1858
imp 1859 89
imp 1860 89
imp 753 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 919
all 1870
= 685 862
imp 1872 89
all 1873
imp 1874 89
+ 867 117
= 17 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1875 1881
imp 1882 89
imp 1883 89
imp 856 1884
imp 1885 89
imp 1886 89
imp 753 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
= 174 539
imp 1896 89
all 1897
imp 1898 89
imp 1899 777
all 1900
all 1901
* 583 5
s 1903
= 685 1904
imp 1905 89
all 1906
imp 1907 89
* 1 1904
+ 1909 117
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1908 1915
imp 1916 89
imp 1917 89
imp 1902 1918
imp 1919 89
imp 1920 89
imp 753 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
* 173 1
= 5 1930
imp 1931 89
imp 1929 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1895 1937
all 1938
all 1939
imp 848 249
all 1941
all 1942
= 582 1904
imp 1944 89
all 1945
imp 1946 89
+ 1909 132
= 17 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1947 1953
imp 1954 89
imp 1955 89
imp 1902 1956
imp 1957 89
imp 1958 89
imp 753 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1929 109
imp 1967 1968
all 1969
all 1970
all 1971
imp 1612 1614
imp 1578 1973
imp 1542 1974
imp 1505 1975
imp 1732 1976
all 1977
all 1978
all 1979
all 1980
all 1981
all 1982
all 1983
= 685 17
imp 1985 89
all 1986
imp 1987 89
imp 1988 196
imp 1614 89
imp 1612 1990
imp 1991 89
imp 1992 89
imp 1578 1993
imp 1994 89
imp 1995 89
imp 1542 1996
imp 1997 89
imp 1998 89
imp 1505 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 395 2013
imp 2014 89
imp 1989 2015
imp 2016 89
imp 2017 196
imp 1988 2018
all 2019
all 2020
all 2021
= 582 117
imp 2023 89
all 2024
imp 2025 89
imp 2026 1017
= 118 132
imp 2028 89
all 2029
imp 2030 89
+ 532 117
= 2032 539
= 174 1674
imp 2034 89
all 2035
imp 2036 89
imp 2037 777
all 2038
all 2039
s 1543
* 2041 5
s 2042
= 1514 2043
imp 2044 89
all 2045
imp 2046 89
* 1 2043
+ 2048 384
= 17 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2047 2054
imp 2055 89
imp 2056 89
imp 2040 2057
imp 2058 89
imp 2059 89
imp 753 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
= 582 1517
imp 2069 89
all 2070
imp 2071 89
+ 1522 132
= 17 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2072 2078
imp 2079 89
imp 2080 89
imp 1513 2081
imp 2082 89
imp 2083 89
imp 753 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
* 59 384
= 2093 17
imp 2094 89
imp 1612 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
imp 2100 89
imp 2068 2101
imp 2102 89
imp 2103 89
imp 2033 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2031 2118
imp 2119 89
imp 2027 2120
imp 2121 89
imp 2026 196
imp 2092 1993
imp 2124 89
imp 2125 89
imp 2068 2126
imp 2127 89
imp 2128 89
imp 2033 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2031 2143
imp 2144 89
imp 2123 2145
imp 2146 89
imp 2147 109
imp 2122 2148
all 2149
all 2150
all 2151
all 2152
= 0 0
imp 191 2154
+ 132 117
= 2156 384
= 1514 1553
imp 2158 89
all 2159
imp 2160 89
+ 1558 384
= 17 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2161 2167
imp 2168 89
imp 2169 89
imp 1550 2170
imp 2171 89
imp 2172 89
imp 753 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
= 582 1761
imp 2182 89
all 2183
imp 2184 89
+ 1766 132
= 17 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2185 2191
imp 2192 89
imp 2193 89
imp 1759 2194
imp 2195 89
imp 2196 89
imp 753 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
* 59 0
= 2206 17
imp 2207 89
imp 1612 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
imp 2213 89
imp 2181 2214
imp 2215 89
imp 2216 89
imp 2157 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 209 2231
imp 2232 89
imp 2155 2233
imp 2234 89
imp 191 2235
all 2236
all 2237
+ 303 17
= 2239 132
= 1514 132
imp 2241 89
all 2242
imp 2243 89
imp 2244 1017
= 133 384
imp 2246 89
all 2247
imp 2248 89
+ 539 117
= 2250 710
= 174 1637
imp 2252 89
all 2253
imp 2254 89
imp 2255 777
all 2256
all 2257
s 1506
* 2259 5
s 2260
= 1514 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 384
= 17 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
imp 2274 89
imp 2258 2275
imp 2276 89
imp 2277 89
imp 753 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
= 582 2043
imp 2287 89
all 2288
imp 2289 89
+ 2048 132
= 17 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
imp 2298 89
imp 2040 2299
imp 2300 89
imp 2301 89
imp 753 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 2098
imp 2311 89
imp 2312 89
imp 2286 2313
imp 2314 89
imp 2315 89
imp 2251 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2249 2330
imp 2331 89
imp 2245 2332
imp 2333 89
= 1514 581
imp 2335 89
all 2336
imp 2337 89
imp 2338 196
= 582 384
imp 2340 89
all 2341
imp 2342 89
+ 1615 117
= 2344 710
= 174 1675
imp 2346 89
all 2347
imp 2348 89
imp 2349 777
all 2350
all 2351
s 2041
* 2353 5
s 2354
= 582 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 132
= 17 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
imp 2368 89
imp 2352 2369
imp 2370 89
imp 2371 89
imp 753 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 1993
imp 2381 89
imp 2382 89
imp 2286 2383
imp 2384 89
imp 2385 89
imp 2345 2386
imp 2387 89
imp 2388 89
all 2389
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
imp 2343 2400
imp 2401 89
imp 2339 2402
imp 2403 89
s 583
+ 2405 1
= 2406 581
imp 2407 89
all 2408
imp 2409 89
imp 2410 221
= 2344 1551
= 174 1638
imp 2413 89
all 2414
imp 2415 89
imp 2416 777
all 2417
all 2418
s 2259
* 2420 5
s 2421
= 1514 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 384
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 2419 2436
imp 2437 89
imp 2438 89
imp 753 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
+ 384 132
* 59 2448
= 2449 17
imp 2450 89
imp 1612 2451
imp 2452 89
imp 2453 89
imp 2380 2454
imp 2455 89
imp 2456 89
imp 2447 2457
imp 2458 89
imp 2459 89
imp 2412 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 587 2474
imp 2475 89
imp 2411 2476
imp 2477 89
imp 2404 2478
imp 2334 2479
imp 2240 2480
all 2481
all 2482
all 2483
all 2484
all 2485
imp 185 1749
= 2156 132
imp 2205 1816
imp 2489 89
imp 2490 89
imp 1786 2491
imp 2492 89
imp 2493 89
imp 2488 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 97 2508
imp 2509 89
imp 2487 2510
imp 2511 89
all 2512
= 582 303
imp 2514 89
all 2515
imp 2516 89
imp 2517 196
= 685 132
imp 2519 89
all 2520
imp 2521 89
+ 849 117
= 2523 539
= 174 2259
imp 2525 89
all 2526
imp 2527 89
imp 2528 777
all 2529
all 2530
s 1515
* 2532 5
s 2533
= 582 2534
imp 2535 89
all 2536
imp 2537 89
* 1 2534
+ 2539 132
= 17 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2538 2545
imp 2546 89
imp 2547 89
imp 2531 2548
imp 2549 89
imp 2550 89
imp 753 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 1993
imp 2560 89
imp 2561 89
imp 2068 2562
imp 2563 89
imp 2564 89
imp 2524 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2522 2579
imp 2580 89
imp 2518 2581
imp 2582 89
+ 860 1
= 2584 303
imp 2585 89
all 2586
imp 2587 89
imp 2588 221
= 685 581
imp 2590 89
all 2591
imp 2592 89
= 2523 1615
= 1514 2355
imp 2595 89
all 2596
imp 2597 89
+ 2360 384
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2598 2604
imp 2605 89
imp 2606 89
imp 2352 2607
imp 2608 89
imp 2609 89
imp 753 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2559 2454
imp 2619 89
imp 2620 89
imp 2618 2621
imp 2622 89
imp 2623 89
imp 2594 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2593 2638
imp 2639 89
imp 2589 2640
imp 2641 89
imp 2583 2642
imp 2122 2643
all 2644
all 2645
all 2646
all 2647
imp 2017 89
all 2649
imp 2650 89
all 2651
all 2652
* 51 532
s 2654
= 236 2655
imp 2656 89
all 2657
imp 2658 89
* 1 2655
+ 2660 0
= 539 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2659 2666
imp 2667 89
* 51 132
s 2669
= 236 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 0
= 384 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
= 582 1675
imp 2684 89
all 2685
imp 2686 89
* 581 1543
s 2688
= 685 2689
imp 2690 89
all 2691
imp 2692 89
* 1 2689
+ 2694 117
= 1506 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2693 2700
imp 2701 89
* 581 710
s 2703
= 174 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 17
= 799 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
s 1638
+ 2718 1
= 2719 132
imp 2720 89
all 2721
imp 2722 89
imp 2723 196
= 133 1638
imp 2725 89
all 2726
imp 2727 89
v n16
s 2729
= 2250 2730
v n21
s 2732
= 174 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 777
all 2738
all 2739
v n19
s 2741
s 2742
* 2743 5
s 2744
= 1514 2745
imp 2746 89
all 2747
imp 2748 89
* 1 2745
+ 2750 384
= 17 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2749 2756
imp 2757 89
imp 2758 89
imp 2740 2759
imp 2760 89
imp 2761 89
imp 753 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2310 1993
imp 2771 89
imp 2772 89
imp 2770 2773
imp 2774 89
imp 2775 89
imp 2731 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2728 2790
imp 2791 89
imp 2724 2792
imp 2793 89
= 132 924
imp 2795 89
all 2796
imp 2797 89
s 140
+ 2799 1
* 860 1543
s 2801
= 2800 2802
imp 2803 89
all 2804
imp 2805 89
* 1 2802
+ 2807 140
= 1506 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
* 860 710
s 2816
= 174 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 17
= 799 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
imp 2830 89
imp 2815 2831
imp 2832 89
imp 2798 2833
imp 2798 89
= 685 2802
imp 2836 89
all 2837
imp 2838 89
+ 2807 117
= 1506 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2839 2845
imp 2846 89
s 18
+ 2848 1
= 2849 2817
imp 2850 89
all 2851
imp 2852 89
+ 2822 18
= 799 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2853 2859
imp 2860 89
imp 2861 89
imp 2847 2862
imp 2863 89
imp 2835 2864
imp 2865 89
imp 2834 2866
imp 2867 89
imp 2794 2868
imp 2717 2869
imp 2702 2870
imp 2687 2871
all 2872
all 2873
all 2874
all 2875
s 1551
* 2877 532
s 2878
= 685 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 117
= 539 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
* 2877 132
s 2893
= 174 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 17
= 384 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
+ 1515 1
= 2908 710
imp 2909 89
all 2910
imp 2911 89
imp 2912 196
+ 710 1
= 2914 799
imp 2915 89
all 2916
imp 2917 89
+ 1506 117
= 2919 1674
v n17
= 174 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 777
all 2926
all 2927
s 1629
* 2929 5
s 2930
= 1514 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 384
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2944 89
imp 2928 2945
imp 2946 89
imp 2947 89
imp 753 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
= 174 2729
imp 2957 89
all 2958
imp 2959 89
imp 2960 777
all 2961
all 2962
s 1666
* 2964 5
s 2965
= 582 2966
imp 2967 89
all 2968
imp 2969 89
* 1 2966
+ 2971 132
= 17 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2970 2977
imp 2978 89
imp 2979 89
imp 2963 2980
imp 2981 89
imp 2982 89
imp 753 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 1993
imp 2992 89
imp 2993 89
imp 2956 2994
imp 2995 89
imp 2996 89
imp 2920 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 2918 3011
imp 3012 89
imp 2913 3013
imp 3014 89
= 710 924
imp 3016 89
all 3017
imp 3018 89
= 17 8
imp 3019 3020
imp 3019 89
= 5 25
imp 3022 3023
imp 3024 89
imp 3021 3025
imp 3026 89
imp 3015 3027
imp 2907 3028
imp 2892 3029
imp 2876 3030
imp 2683 3031
imp 2668 3032
all 3033
all 3034
all 3035
all 3036
all 3037
all 3038
all 3039
all 3040
all 3041
imp 3042 89
imp 1503 3043
imp 3044 89
imp 3045 89
imp 894 3046
imp 3047 89
hyp
mp 736 3049 3049
mp 894 3049 3049
mp 1503 3049 3049
mp 3042 3052 3049
intro 3053
mp 3045 3051 3054
intro 3055
mp 3048 3050 3056
intro 3057
intro 3058
= 8 799
imp 3060 89
all 3061
imp 3062 89
+ 1638 1
= 3064 132
imp 3065 89
all 3066
imp 3067 89
imp 3068 196
= 133 1637
imp 3070 89
all 3071
imp 3072 89
= 2250 2729
= 174 2732
imp 3075 89
all 3076
imp 3077 89
imp 3078 777
all 3079
all 3080
* 2742 5
s 3082
= 1514 3083
imp 3084 89
all 3085
imp 3086 89
* 1 3083
+ 3088 384
= 17 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3087 3094
imp 3095 89
imp 3096 89
imp 3081 3097
imp 3098 89
imp 3099 89
imp 753 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 2773
imp 3109 89
imp 3110 89
imp 3074 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3073 3125
imp 3126 89
imp 3069 3127
imp 3128 89
imp 2798 3020
imp 2835 3023
imp 3131 89
imp 3130 3132
imp 3133 89
imp 3129 3134
imp 2830 3135
imp 2847 3136
all 3137
all 3138
all 3139
imp 3063 3140
all 3141
* 2532 539
s 3143
= 582 3144
imp 3145 89
all 3146
imp 3147 89
* 1 3144
+ 3149 132
= 710 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3148 3155
imp 3156 89
* 2532 384
s 3158
= 685 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 117
= 532 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
+ 2041 1
= 3173 799
imp 3174 89
all 3175
imp 3176 89
imp 3177 196
+ 799 1
= 3179 1543
imp 3180 89
all 3181
imp 3182 89
+ 1674 117
= 3184 1637
v n18
= 174 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 777
all 3191
all 3192
* 2730 5
s 3194
= 1514 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 384
= 17 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
imp 3208 89
imp 3193 3209
imp 3210 89
imp 3211 89
imp 753 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
= 582 2931
imp 3221 89
all 3222
imp 3223 89
+ 2936 132
= 17 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3224 3230
imp 3231 89
imp 3232 89
imp 2928 3233
imp 3234 89
imp 3235 89
imp 753 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 1993
imp 3245 89
imp 3246 89
imp 3220 3247
imp 3248 89
imp 3249 89
imp 3185 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3183 3264
imp 3265 89
imp 3178 3266
imp 3267 89
= 799 924
imp 3269 89
all 3270
imp 3271 89
= 117 25
imp 3272 3273
imp 3272 89
= 17 118
imp 3275 3276
imp 3277 89
imp 3274 3278
imp 3279 89
imp 3268 3280
imp 3172 3281
imp 3157 3282
* 2353 710
s 3284
= 1514 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 384
= 799 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
* 2353 532
s 3299
= 174 3300
imp 3301 89
all 3302
imp 3303 89
* 1 3300
+ 3305 17
= 539 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3304 3311
imp 3312 89
+ 2259 1
= 3314 1543
imp 3315 89
all 3316
imp 3317 89
imp 3318 196
+ 1543 1
= 3320 1506
imp 3321 89
all 3322
imp 3323 89
+ 1637 117
= 3325 1666
= 174 2741
imp 3327 89
all 3328
imp 3329 89
imp 3330 777
all 3331
all 3332
s 2921
* 3334 5
s 3335
= 1514 3336
imp 3337 89
all 3338
imp 3339 89
* 1 3336
+ 3341 384
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3340 3347
imp 3348 89
imp 3349 89
imp 3333 3350
imp 3351 89
imp 3352 89
imp 753 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
= 582 3195
imp 3362 89
all 3363
imp 3364 89
+ 3200 132
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 3373 89
imp 3193 3374
imp 3375 89
imp 3376 89
imp 753 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 1993
imp 3386 89
imp 3387 89
imp 3361 3388
imp 3389 89
imp 3390 89
imp 3326 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3324 3405
imp 3406 89
imp 3319 3407
imp 3408 89
= 1543 924
imp 3410 89
all 3411
imp 3412 89
= 132 8
imp 3413 3414
imp 3413 89
= 5 133
imp 3416 3417
imp 3418 89
imp 3415 3419
imp 3420 89
imp 3409 3421
imp 3313 3422
imp 3298 3423
all 3424
* 2420 799
s 3426
= 685 3427
imp 3428 89
all 3429
imp 3430 89
* 1 3427
+ 3432 117
= 1543 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3431 3438
imp 3439 89
* 2420 539
s 3441
= 174 3442
imp 3443 89
all 3444
imp 3445 89
* 1 3442
+ 3447 17
= 710 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3446 3453
imp 3454 89
+ 1675 1
= 3456 1506
imp 3457 89
all 3458
imp 3459 89
imp 3460 196
+ 1506 1
= 3462 1674
imp 3463 89
all 3464
imp 3465 89
+ 1666 117
= 3467 1629
v n20
= 174 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 777
all 3474
all 3475
s 3186
* 3477 5
s 3478
= 1514 3479
imp 3480 89
all 3481
imp 3482 89
* 1 3479
+ 3484 384
= 17 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3483 3490
imp 3491 89
imp 3492 89
imp 3476 3493
imp 3494 89
imp 3495 89
imp 753 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
= 582 3336
imp 3505 89
all 3506
imp 3507 89
+ 3341 132
= 17 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3508 3514
imp 3515 89
imp 3516 89
imp 3333 3517
imp 3518 89
imp 3519 89
imp 753 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 1993
imp 3529 89
imp 3530 89
imp 3504 3531
imp 3532 89
imp 3533 89
imp 3468 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3466 3548
imp 3549 89
imp 3461 3550
imp 3551 89
= 1506 924
imp 3553 89
all 3554
imp 3555 89
imp 3556 3020
imp 3556 89
imp 3558 3023
imp 3559 89
imp 3557 3560
imp 3561 89
imp 3552 3562
imp 3455 3563
imp 3440 3564
all 3565
all 3566
= 2914 710
imp 3568 89
all 3569
imp 3570 89
spec 3141 539 3049
spec 97 539 3049
mp 3571 3572 3573
spec 3567 17 3574
spec 3425 5 3575
spec 3283 1 3576
mp 2892 3577 3049
mp 2907 3578 3049
mp 3015 3579 3049
intro 3580
= 7 799
imp 3582 89
all 3583
imp 3584 89
s 860
* 3586 1543
s 3587
= 685 3588
imp 3589 89
all 3590
imp 3591 89
* 1 3588
+ 3593 117
= 1506 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3592 3599
imp 3600 89
* 3586 710
s 3602
= 174 3603
imp 3604 89
all 3605
imp 3606 89
* 1 3603
+ 3608 17
= 799 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3607 3614
imp 3615 89
= 3064 581
imp 3617 89
all 3618
imp 3619 89
imp 3620 196
= 582 1637
imp 3622 89
all 3623
imp 3624 89
= 2344 2729
imp 3108 2383
imp 3627 89
imp 3628 89
imp 3626 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3625 3643
imp 3644 89
imp 3621 3645
imp 3646 89
= 581 924
imp 3648 89
all 3649
imp 3650 89
imp 3651 3020
imp 3651 89
imp 3653 3023
imp 3654 89
imp 3652 3655
imp 3656 89
imp 3647 3657
imp 3616 3658
imp 3601 3659
all 3660
all 3661
all 3662
imp 3585 3663
imp 3141 3664
all 3665
= 2 710
imp 3667 89
all 3668
imp 3669 89
* 737 799
s 3671
= 685 3672
imp 3673 89
all 3674
imp 3675 89
* 1 3672
+ 3677 117
= 1543 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3676 3683
imp 3684 89
* 737 539
s 3686
= 174 3687
imp 3688 89
all 3689
imp 3690 89
* 1 3687
+ 3692 17
= 710 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3691 3698
imp 3699 89
= 3456 0
imp 3701 89
all 3702
imp 3703 89
imp 3704 196
= 2 1674
imp 3706 89
all 3707
imp 3708 89
= 1751 1629
imp 1810 1993
imp 3711 89
imp 3712 89
imp 3504 3713
imp 3714 89
imp 3715 89
imp 3710 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3709 3730
imp 3731 89
imp 3705 3732
imp 3733 89
= 0 924
imp 3735 89
all 3736
imp 3737 89
imp 3738 3020
imp 3738 89
imp 3740 3023
imp 3741 89
imp 3739 3742
imp 3743 89
imp 3734 3744
imp 3700 3745
imp 3685 3746
all 3747
all 3748
all 3749
imp 3670 3750
ind 3141
= 1 18
= 738 3672
imp 3754 89
all 3755
imp 3756 89
+ 3677 51
= 1543 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3757 3763
imp 3764 89
* 737 1543
s 3766
= 582 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 132
= 1506 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
= 7 3767
imp 3781 89
all 3782
imp 3783 89
+ 3772 5
= 1506 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3784 3790
imp 3791 89
= 117 1
imp 3792 3793
imp 3780 3794
* 737 1506
s 3796
= 174 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 17
= 1674 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
= 7 3797
imp 3811 89
all 3812
imp 3813 89
+ 3802 5
= 1674 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
imp 3822 109
imp 3810 3823
all 3824
* 303 1674
s 3826
= 174 3827
imp 3828 89
all 3829
imp 3830 89
* 1 3827
+ 3832 17
= 1637 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3831 3838
imp 3839 89
= 7 3827
imp 3841 89
all 3842
imp 3843 89
+ 3832 5
= 1637 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3844 3850
imp 3851 89
imp 3852 109
imp 3840 3853
all 3854
all 3855
= 1666 482
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 480 3861
imp 3862 89
= 1666 637
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 636 3868
imp 3869 89
imp 3870 109
imp 3863 3871
all 3872
all 3873
all 3874
spec 650 799 3049
spec 3875 710 3876
spec 3856 51 3877
spec 3825 17 3878
spec 3795 51 3879
mp 3685 3880 3049
+ 0 51
spec 3 51 3049
s 3882
+ 3884 1
= 3885 3672
imp 3886 89
all 3887
imp 3888 89
+ 3677 3882
= 1543 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3889 3895
imp 3896 89
= 236 3687
imp 3898 89
all 3899
imp 3900 89
+ 3692 0
= 710 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3901 3907
imp 3908 89
imp 3909 89
imp 3897 3910
imp 3911 89
imp 3738 3912
= 236 3672
imp 3914 89
all 3915
imp 3916 89
+ 3677 0
= 1543 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3917 3923
imp 3924 89
= 3885 3687
imp 3926 89
all 3927
imp 3928 89
+ 3692 3882
= 710 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3929 3935
imp 3936 89
imp 3937 89
imp 3925 3938
imp 3939 89
imp 3740 3940
imp 3941 89
imp 3913 3942
s 1675
+ 3944 1
= 3945 0
imp 3946 89
all 3947
imp 3948 89
imp 3949 1749
= 2 1675
imp 3951 89
all 3952
imp 3953 89
= 1751 2929
s 3469
= 174 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 777
all 3961
all 3962
s 3477
* 3964 5
s 3965
= 1514 3966
imp 3967 89
all 3968
imp 3969 89
* 1 3966
+ 3971 384
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3970 3977
imp 3978 89
imp 3979 89
imp 3963 3980
imp 3981 89
imp 3982 89
imp 753 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 1819
imp 3992 89
imp 3993 89
imp 3955 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 3954 4008
imp 4009 89
imp 3950 4010
imp 4011 89
* 51 539
s 4013
= 236 4014
imp 4015 89
all 4016
imp 4017 89
* 1 4014
+ 4019 0
= 710 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 4018 4025
imp 4026 89
* 51 799
s 4028
= 236 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 0
= 1543 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
= 236 2259
imp 4043 89
all 4044
imp 4045 89
= 236 1675
imp 4047 89
all 4048
imp 4049 89
* 51 1543
s 4051
= 236 4052
imp 4053 89
all 4054
imp 4055 89
* 1 4052
+ 4057 0
= 1506 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4056 4063
imp 4064 89
* 51 710
s 4066
= 236 4067
imp 4068 89
all 4069
imp 4070 89
* 1 4067
+ 4072 0
= 799 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4071 4078
imp 4079 89
= 2719 0
imp 4081 89
all 4082
imp 4083 89
imp 4084 196
= 2 1638
imp 4086 89
all 4087
imp 4088 89
= 1751 2730
imp 2770 3713
imp 4091 89
imp 4092 89
imp 4090 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4089 4107
imp 4108 89
imp 4085 4109
imp 4110 89
+ 0 5
s 4112
+ 4113 1
= 4114 3767
imp 4115 89
all 4116
imp 4117 89
+ 3772 4112
= 1506 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 4118 4124
imp 4125 89
* 737 710
s 4127
= 236 4128
imp 4129 89
all 4130
imp 4131 89
* 1 4128
+ 4133 0
= 799 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4132 4139
imp 4140 89
imp 4141 89
imp 4126 4142
imp 4143 89
imp 3738 4144
= 236 3767
imp 4146 89
all 4147
imp 4148 89
+ 3772 0
= 1506 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4149 4155
imp 4156 89
= 4114 4128
imp 4158 89
all 4159
imp 4160 89
+ 4133 4112
= 799 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4161 4167
imp 4168 89
imp 4169 89
imp 4157 4170
imp 4171 89
imp 3740 4172
imp 4173 89
imp 4145 4174
imp 4175 89
imp 4111 4176
imp 4080 4177
imp 4065 4178
imp 4050 4179
= 236 1638
imp 4181 89
all 4182
imp 4183 89
* 51 1506
s 4185
= 236 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 0
= 1674 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
= 174 4029
imp 4200 89
all 4201
imp 4202 89
+ 4034 17
= 1543 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
s 2964
+ 4212 1
= 4213 0
imp 4214 89
all 4215
imp 4216 89
imp 4217 196
= 2 2964
imp 4219 89
all 4220
imp 4221 89
= 1751 3334
v n22
s 4224
= 174 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 777
all 4230
all 4231
s 3956
* 4233 5
s 4234
= 1514 4235
imp 4236 89
all 4237
imp 4238 89
* 1 4235
+ 4240 384
= 17 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4239 4246
imp 4247 89
imp 4248 89
imp 4232 4249
imp 4250 89
imp 4251 89
imp 753 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 3713
imp 4261 89
imp 4262 89
imp 4223 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4222 4277
imp 4278 89
imp 4218 4279
imp 4280 89
= 4114 3797
imp 4282 89
all 4283
imp 4284 89
+ 3802 4112
= 1674 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
= 174 3672
imp 4294 89
all 4295
imp 4296 89
+ 3677 17
= 1543 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4297 4303
imp 4304 89
imp 4305 89
imp 4293 4306
imp 4307 89
imp 3738 4308
= 236 3797
imp 4310 89
all 4311
imp 4312 89
+ 3802 0
= 1674 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4313 4319
imp 4320 89
= 2849 3672
imp 4322 89
all 4323
imp 4324 89
+ 3677 18
= 1543 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4325 4331
imp 4332 89
imp 4333 89
imp 4321 4334
imp 4335 89
imp 3740 4336
imp 4337 89
imp 4309 4338
imp 4339 89
imp 4281 4340
imp 4211 4341
imp 4199 4342
imp 4184 4343
all 4344
= 236 2964
imp 4346 89
all 4347
imp 4348 89
* 51 1674
s 4350
= 685 4351
imp 4352 89
all 4353
imp 4354 89
* 1 4351
+ 4356 117
= 1637 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4355 4362
imp 4363 89
= 174 4052
imp 4365 89
all 4366
imp 4367 89
+ 4057 17
= 1506 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
s 2929
+ 4377 1
= 4378 0
imp 4379 89
all 4380
imp 4381 89
imp 4382 196
= 2 2929
imp 4384 89
all 4385
imp 4386 89
= 1751 3477
v n23
s 4389
= 174 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 777
all 4395
all 4396
s 2733
* 4398 5
s 4399
= 1514 4400
imp 4401 89
all 4402
imp 4403 89
* 1 4400
+ 4405 384
= 17 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4404 4411
imp 4412 89
imp 4413 89
imp 4397 4414
imp 4415 89
imp 4416 89
imp 753 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 3713
imp 4426 89
imp 4427 89
imp 4388 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4387 4442
imp 4443 89
imp 4383 4444
imp 4445 89
* 737 1674
s 4447
= 2800 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 140
= 1637 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
= 174 3767
imp 4462 89
all 4463
imp 4464 89
+ 3772 17
= 1506 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4465 4471
imp 4472 89
imp 4473 89
imp 4461 4474
imp 4475 89
imp 3738 4476
= 685 4448
imp 4478 89
all 4479
imp 4480 89
+ 4453 117
= 1637 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4481 4487
imp 4488 89
= 2849 3767
imp 4490 89
all 4491
imp 4492 89
+ 3772 18
= 1506 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4493 4499
imp 4500 89
imp 4501 89
imp 4489 4502
imp 4503 89
imp 3740 4504
imp 4505 89
imp 4477 4506
imp 4507 89
imp 4446 4508
imp 4376 4509
imp 4364 4510
imp 4349 4511
all 4512
all 4513
= 582 2929
imp 4515 89
all 4516
imp 4517 89
* 581 1637
s 4519
= 685 4520
imp 4521 89
all 4522
imp 4523 89
* 1 4520
+ 4525 117
= 1666 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4524 4531
imp 4532 89
* 581 1506
s 4534
= 174 4535
imp 4536 89
all 4537
imp 4538 89
* 1 4535
+ 4540 17
= 1674 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4539 4546
imp 4547 89
s 2730
+ 4549 1
= 4550 132
imp 4551 89
all 4552
imp 4553 89
imp 4554 196
= 133 2730
imp 4556 89
all 4557
imp 4558 89
= 2250 2742
v n24
s 4561
= 174 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 777
all 4567
all 4568
s 4225
* 4570 5
s 4571
= 1514 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 384
= 17 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
imp 4585 89
imp 4569 4586
imp 4587 89
imp 4588 89
imp 753 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 2773
imp 4598 89
imp 4599 89
imp 4560 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4559 4614
imp 4615 89
imp 4555 4616
imp 4617 89
* 860 1637
s 4619
= 2800 4620
imp 4621 89
all 4622
imp 4623 89
* 1 4620
+ 4625 140
= 1666 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4624 4631
imp 4632 89
* 860 1506
s 4634
= 174 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 17
= 1674 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4648 89
imp 4633 4649
imp 4650 89
imp 2798 4651
= 685 4620
imp 4653 89
all 4654
imp 4655 89
+ 4625 117
= 1666 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
= 2849 4635
imp 4665 89
all 4666
imp 4667 89
+ 4640 18
= 1674 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4668 4674
imp 4675 89
imp 4676 89
imp 4664 4677
imp 4678 89
imp 2835 4679
imp 4680 89
imp 4652 4681
imp 4682 89
imp 4618 4683
imp 4548 4684
imp 4533 4685
imp 4518 4686
all 4687
all 4688
all 4689
spec 4690 0 3049
spec 4514 0 4691
spec 4345 0 4692
spec 4180 51 4693
spec 240 1543 3049
mp 4046 4694 4695
mp 4042 4696 3049
mp 4027 4697 3049
spec 1840 2259 3049
mp 4012 4698 4699
mp 3913 3049 3049
intro 4701
intro 4702
mp 3943 4700 4703
intro 4704
dne 4705
+ 0 0
= 0 4707
spec 3736 0 3049
= 1 4707
add0 0
law 4711
refl 4707
law 4713
subst 4710 4707 0 4712 4714
mp 4708 4709 4715
intro 4716
mp 3738 4706 4717
mp 3897 3049 3049
intro 4719
intro 4720
mp 3911 4718 4721
intro 4722
dne 4723
subst 3792 3882 51 3883 4724
mp 3765 3881 4725
refl 17
law 4727
subst 1082 17 51 4726 4728
= 51 13
= 685 4128
imp 4731 89
all 4732
imp 4733 89
+ 4133 117
= 799 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4734 4740
imp 4741 89
= 7 4128
imp 4743 89
all 4744
imp 4745 89
+ 4133 5
= 799 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4746 4752
imp 4753 89
imp 4754 1070
imp 4742 4755
= 7 3672
imp 4757 89
all 4758
imp 4759 89
+ 3677 5
= 1543 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4760 4766
imp 4767 89
imp 4768 109
imp 4305 4769
all 4770
* 303 1543
s 4772
= 174 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 17
= 1506 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
= 7 4773
imp 4787 89
all 4788
imp 4789 89
+ 4778 5
= 1506 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4790 4796
imp 4797 89
imp 4798 109
imp 4786 4799
all 4800
all 4801
= 1674 482
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 480 4807
imp 4808 89
= 1674 637
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 636 4814
imp 4815 89
imp 4816 109
imp 4809 4817
all 4818
all 4819
all 4820
spec 650 539 3049
spec 4821 532 4822
spec 4802 51 4823
spec 4771 5 4824
spec 4756 0 4825
mp 3700 4826 3049
mp 3909 3049 3049
intro 4828
intro 4829
mp 3911 4718 4830
intro 4831
dne 4832
mp 3909 4827 4833
refl 5
law 4835
subst 1109 5 0 4834 4836
= 51 2
imp 3704 1749
imp 3504 1819
imp 4840 89
imp 4841 89
imp 3710 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 3709 4856
imp 4857 89
imp 4839 4858
imp 4859 89
= 3064 0
imp 4861 89
all 4862
imp 4863 89
imp 4864 1017
= 2 1637
imp 4866 89
all 4867
imp 4868 89
= 1751 2729
imp 1810 2098
imp 4871 89
imp 4872 89
imp 3108 4873
imp 4874 89
imp 4875 89
imp 4870 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4869 4890
imp 4891 89
imp 4865 4892
imp 4893 89
imp 4864 196
imp 3108 3713
imp 4896 89
imp 4897 89
imp 4870 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4869 4912
imp 4913 89
imp 4895 4914
imp 4915 89
imp 4916 109
imp 4894 4917
+ 2964 1
= 4919 0
imp 4920 89
all 4921
imp 4922 89
imp 4923 1017
= 2 1666
imp 4925 89
all 4926
imp 4927 89
= 1751 2921
= 174 4224
imp 4930 89
all 4931
imp 4932 89
imp 4933 777
all 4934
all 4935
* 3956 5
s 4937
= 1514 4938
imp 4939 89
all 4940
imp 4941 89
* 1 4938
+ 4943 384
= 17 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4942 4949
imp 4950 89
imp 4951 89
imp 4936 4952
imp 4953 89
imp 4954 89
imp 753 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 4873
imp 4964 89
imp 4965 89
imp 4929 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4928 4980
imp 4981 89
imp 4924 4982
imp 4983 89
imp 4923 196
imp 4963 3713
imp 4986 89
imp 4987 89
imp 4929 4988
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
imp 4928 5002
imp 5003 89
imp 4985 5004
imp 5005 89
imp 5006 109
imp 4984 5007
all 5008
+ 2929 1
= 5010 117
imp 5011 89
all 5012
imp 5013 89
imp 5014 1017
= 118 1629
imp 5016 89
all 5017
imp 5018 89
= 2032 3186
= 174 4389
imp 5021 89
all 5022
imp 5023 89
imp 5024 777
all 5025
all 5026
* 2733 5
s 5028
= 1514 5029
imp 5030 89
all 5031
imp 5032 89
* 1 5029
+ 5034 384
= 17 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5033 5040
imp 5041 89
imp 5042 89
imp 5027 5043
imp 5044 89
imp 5045 89
imp 753 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 2101
imp 5055 89
imp 5056 89
imp 5020 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5019 5071
imp 5072 89
imp 5015 5073
imp 5074 89
imp 5014 196
imp 5054 2126
imp 5077 89
imp 5078 89
imp 5020 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5019 5093
imp 5094 89
imp 5076 5095
imp 5096 89
imp 5097 109
imp 5075 5098
all 5099
all 5100
spec 2152 1506 3049
spec 5101 0 5102
spec 5009 1 5103
spec 4918 51 5104
mp 3734 5105 3049
spec 1840 1506 3049
mp 4860 5106 5107
refl 1
law 5109
subst 896 1 51 5108 5110
= 1 3882
refl 3882
law 5113
subst 5112 3882 51 3883 5114
subst 4838 51 1 5111 5115
subst 4730 0 5 4837 5116
subst 3753 51 17 4729 5117
intro 5118
mp 3739 3049 5119
mp 3738 3049 4717
intro 5121
dne 5122
intro 5123
mp 3741 5120 5124
intro 5125
intro 5126
intro 5127
intro 5128
gen 5129
gen 5130
gen 5131
intro 5132
mp 3751 3752 5133
* 2405 1506
s 5135
= 7 5136
imp 5137 89
all 5138
imp 5139 89
* 1 5136
+ 5141 5
= 1674 5142
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 5140 5147
imp 5148 89
imp 5149 89
all 5150
* 173 1674
s 5152
= 7 5153
imp 5154 89
all 5155
imp 5156 89
* 1 5153
+ 5158 5
= 1637 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5157 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
= 1666 338
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 327 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
all 5179
spec 355 1543 3049
spec 5180 799 5181
spec 5169 303 5182
= 583 924
imp 5184 89
all 5185
imp 5186 89
= 117 18
imp 5187 5188
imp 5187 89
= 17 140
imp 5190 5191
imp 5192 89
imp 5189 5193
imp 5194 89
s 849
* 5196 1543
s 5197
= 7 5198
imp 5199 89
all 5200
imp 5201 89
* 1 5198
+ 5203 5
= 1506 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5202 5209
imp 5210 89
imp 5211 89
all 5212
* 173 1506
s 5214
= 7 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 5
= 1674 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
= 1637 338
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 327 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
all 5241
spec 355 799 3049
spec 5242 710 5243
spec 5231 581 5244
= 849 924
imp 5246 89
all 5247
imp 5248 89
= 132 1184
imp 5249 5250
imp 5249 89
= 117 138
imp 5252 5253
imp 5254 89
imp 5251 5255
imp 5256 89
+ 2730 1
= 5258 539
imp 5259 89
all 5260
imp 5261 89
imp 5262 196
+ 539 1
= 5264 2729
imp 5265 89
all 5266
imp 5267 89
+ 1543 117
= 5269 2741
= 174 4561
imp 5271 89
all 5272
imp 5273 89
imp 5274 777
all 5275
all 5276
* 4225 5
s 5278
= 1514 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 384
= 17 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
imp 5292 89
imp 5277 5293
imp 5294 89
imp 5295 89
imp 753 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
= 582 1640
imp 5305 89
all 5306
imp 5307 89
+ 1645 132
= 17 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5308 5314
imp 5315 89
imp 5316 89
imp 1636 5317
imp 5318 89
imp 5319 89
imp 753 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 1993
imp 5329 89
imp 5330 89
imp 5304 5331
imp 5332 89
imp 5333 89
imp 5270 5334
imp 5335 89
imp 5336 89
all 5337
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
imp 5268 5348
imp 5349 89
imp 5263 5350
imp 5351 89
imp 5352 89
all 5353
+ 3334 1
= 5355 17
imp 5356 89
all 5357
imp 5358 89
imp 5359 196
= 25 2921
imp 5361 89
all 5362
imp 5363 89
= 1504 3469
v n25
= 174 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 777
all 5371
all 5372
* 4390 5
s 5374
= 1514 5375
imp 5376 89
all 5377
imp 5378 89
* 1 5375
+ 5380 384
= 17 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5379 5386
imp 5387 89
imp 5388 89
imp 5373 5389
imp 5390 89
imp 5391 89
imp 753 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 1996
imp 5401 89
imp 5402 89
imp 5365 5403
imp 5404 89
imp 5405 89
all 5406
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
imp 5364 5417
imp 5418 89
imp 5360 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
spec 2652 1666 3049
spec 5424 384 5425
= 1615 924
imp 5427 89
all 5428
imp 5429 89
= 384 2156
imp 5430 5431
imp 5430 89
= 132 1504
imp 5433 5434
imp 5435 89
imp 5432 5436
imp 5437 89
= 539 924
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
= 1 2448
+ 1 117
+ 17 5445
= 1 532
+ 5 132
+ 117 5448
s 5449
+ 5450 1
s 1615
s 5452
* 5453 1637
s 5454
= 5451 5455
imp 5456 89
all 5457
imp 5458 89
* 1 5455
+ 5460 5449
= 1666 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5459 5466
imp 5467 89
+ 849 1
= 5469 5455
imp 5470 89
all 5471
imp 5472 89
+ 5460 532
= 1666 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5473 5479
imp 5480 89
s 2877
* 5482 1666
s 5483
= 1616 5484
imp 5485 89
all 5486
imp 5487 89
* 1 5484
+ 5489 539
= 1629 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5488 5495
imp 5496 89
= 7 5484
imp 5498 89
all 5499
imp 5500 89
+ 5489 5
= 1629 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5501 5507
imp 5508 89
= 532 1
imp 5509 5510
imp 5497 5511
s 2532
* 5513 1629
s 5514
= 174 5515
imp 5516 89
all 5517
imp 5518 89
* 1 5515
+ 5520 17
= 2729 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5519 5526
imp 5527 89
= 7 5515
imp 5529 89
all 5530
imp 5531 89
+ 5520 5
= 2729 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5532 5538
imp 5539 89
imp 5540 109
imp 5528 5541
all 5542
* 303 2729
s 5544
= 174 5545
imp 5546 89
all 5547
imp 5548 89
* 1 5545
+ 5550 17
= 2921 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5549 5556
imp 5557 89
= 7 5545
imp 5559 89
all 5560
imp 5561 89
+ 5550 5
= 2921 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5570 109
imp 5558 5571
all 5572
all 5573
= 3186 482
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 480 5579
imp 5580 89
= 3186 637
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 636 5586
imp 5587 89
imp 5588 109
imp 5581 5589
all 5590
all 5591
all 5592
spec 650 1637 3049
spec 5593 1674 5594
spec 5574 5196 5595
spec 5543 384 5596
spec 5512 5446 5597
mp 5481 5598 3049
* 5453 1506
s 5600
= 174 5601
imp 5602 89
all 5603
imp 5604 89
* 1 5601
+ 5606 17
= 1674 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5605 5612
imp 5613 89
imp 5614 89
imp 5468 5615
imp 5616 89
imp 5430 5617
= 685 5455
imp 5619 89
all 5620
imp 5621 89
+ 5460 117
= 1666 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5622 5628
imp 5629 89
+ 17 5448
s 5631
+ 5632 1
= 5633 5601
imp 5634 89
all 5635
imp 5636 89
+ 5606 5631
= 1674 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 5637 5643
imp 5644 89
imp 5645 89
imp 5630 5646
imp 5647 89
imp 5433 5648
imp 5649 89
imp 5618 5650
= 4550 1615
imp 5652 89
all 5653
imp 5654 89
= 5445 0
imp 5655 5656
= 1616 2730
imp 5658 89
all 5659
imp 5660 89
+ 2041 117
= 5662 2742
= 174 2929
imp 5664 89
all 5665
imp 5666 89
imp 5667 777
all 5668
all 5669
* 2718 5
s 5671
= 582 5672
imp 5673 89
all 5674
imp 5675 89
* 1 5672
+ 5677 132
= 17 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5676 5683
imp 5684 89
imp 5685 89
imp 5670 5686
imp 5687 89
imp 5688 89
imp 753 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
+ 132 539
* 59 5698
= 5699 17
imp 5700 89
imp 1612 5701
imp 5702 89
imp 5703 89
imp 5697 5704
imp 5705 89
imp 5706 89
imp 4597 5707
imp 5708 89
imp 5709 89
imp 5663 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5661 5724
imp 5725 89
imp 5657 5726
imp 5727 89
* 5452 1506
s 5729
= 174 5730
imp 5731 89
all 5732
imp 5733 89
* 1 5730
+ 5735 17
= 1674 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5734 5741
imp 5742 89
* 5452 1637
s 5744
= 685 5745
imp 5746 89
all 5747
imp 5748 89
* 1 5745
+ 5750 117
= 1666 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5749 5756
imp 5757 89
+ 5452 1
= 5759 2929
imp 5760 89
all 5761
imp 5762 89
+ 2877 1
= 5764 2730
imp 5765 89
all 5766
imp 5767 89
* 2877 1666
s 5769
= 582 5770
imp 5771 89
all 5772
imp 5773 89
* 1 5770
+ 5775 132
= 1629 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5774 5781
imp 5782 89
* 2877 1674
s 5784
= 685 5785
imp 5786 89
all 5787
imp 5788 89
* 1 5785
+ 5790 117
= 1637 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5789 5796
imp 5797 89
s 3334
+ 5799 1
= 5800 1551
imp 5801 89
all 5802
imp 5803 89
imp 5804 196
+ 1551 1
= 5806 3334
imp 5807 89
all 5808
imp 5809 89
+ 2259 117
= 5811 3956
s 5366
= 174 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 777
all 5818
all 5819
s 4390
* 5821 5
s 5822
= 1514 5823
imp 5824 89
all 5825
imp 5826 89
* 1 5823
+ 5828 384
= 17 5829
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 5827 5834
imp 5835 89
imp 5836 89
imp 5820 5837
imp 5838 89
imp 5839 89
imp 753 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
= 174 2730
imp 5849 89
all 5850
imp 5851 89
imp 5852 777
all 5853
all 5854
* 4212 5
s 5856
= 582 5857
imp 5858 89
all 5859
imp 5860 89
* 1 5857
+ 5862 132
= 17 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5861 5868
imp 5869 89
imp 5870 89
imp 5855 5871
imp 5872 89
imp 5873 89
imp 753 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 1993
imp 5883 89
imp 5884 89
imp 5848 5885
imp 5886 89
imp 5887 89
imp 5812 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5810 5902
imp 5903 89
imp 5805 5904
imp 5905 89
= 1551 924
imp 5907 89
all 5908
imp 5909 89
+ 132 5
s 5911
+ 5912 1
= 5913 5484
imp 5914 89
all 5915
imp 5916 89
+ 5489 5911
= 1629 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5917 5923
imp 5924 89
* 5482 1674
s 5926
= 685 5927
imp 5928 89
all 5929
imp 5930 89
* 1 5927
+ 5932 117
= 1637 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5931 5938
imp 5939 89
imp 5940 89
imp 5925 5941
imp 5942 89
imp 5910 5943
imp 5910 89
= 582 5484
imp 5946 89
all 5947
imp 5948 89
+ 5489 132
= 1629 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 5949 5955
imp 5956 89
= 2800 5927
imp 5958 89
all 5959
imp 5960 89
+ 5932 140
= 1637 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5961 5967
imp 5968 89
imp 5969 89
imp 5957 5970
imp 5971 89
imp 5945 5972
imp 5973 89
imp 5944 5974
imp 5975 89
imp 5906 5976
imp 5798 5977
imp 5783 5978
imp 5768 5979
+ 2532 1
= 5981 3334
imp 5982 89
all 5983
imp 5984 89
* 2532 1629
s 5986
= 1514 5987
imp 5988 89
all 5989
imp 5990 89
* 1 5987
+ 5992 384
= 2729 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 5991 5998
imp 5999 89
* 2532 1637
s 6001
= 174 6002
imp 6003 89
all 6004
imp 6005 89
* 1 6002
+ 6007 17
= 1666 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6006 6013
imp 6014 89
+ 3964 1
= 6016 1515
imp 6017 89
all 6018
imp 6019 89
imp 6020 196
= 2908 3477
imp 6022 89
all 6023
imp 6024 89
+ 1675 117
= 6026 2733
v n26
s 6028
= 174 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 777
all 6034
all 6035
s 4562
* 6037 5
s 6038
= 1514 6039
imp 6040 89
all 6041
imp 6042 89
* 1 6039
+ 6044 384
= 17 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6043 6050
imp 6051 89
imp 6052 89
imp 6036 6053
imp 6054 89
imp 6055 89
imp 753 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
= 174 3334
imp 6065 89
all 6066
imp 6067 89
imp 6068 777
all 6069
all 6070
* 4377 5
s 6072
= 582 6073
imp 6074 89
all 6075
imp 6076 89
* 1 6073
+ 6078 132
= 17 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6077 6084
imp 6085 89
imp 6086 89
imp 6071 6087
imp 6088 89
imp 6089 89
imp 753 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 1993
imp 6099 89
imp 6100 89
imp 6064 6101
imp 6102 89
imp 6103 89
imp 6027 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6025 6118
imp 6119 89
imp 6021 6120
imp 6121 89
= 1515 924
imp 6123 89
all 6124
imp 6125 89
s 495
+ 6127 1
= 6128 5515
imp 6129 89
all 6130
imp 6131 89
+ 5520 495
= 2729 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6132 6138
imp 6139 89
* 5513 1637
s 6141
= 174 6142
imp 6143 89
all 6144
imp 6145 89
* 1 6142
+ 6147 17
= 1666 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6146 6153
imp 6154 89
imp 6155 89
imp 6140 6156
imp 6157 89
imp 6126 6158
imp 6126 89
= 1514 5515
imp 6161 89
all 6162
imp 6163 89
+ 5520 384
= 2729 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
= 2849 6142
imp 6173 89
all 6174
imp 6175 89
+ 6147 18
= 1666 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 6176 6182
imp 6183 89
imp 6184 89
imp 6172 6185
imp 6186 89
imp 6160 6187
imp 6188 89
imp 6159 6189
imp 6190 89
imp 6122 6191
imp 6015 6192
imp 6000 6193
imp 5985 6194
all 6195
+ 2353 1
= 6197 3477
imp 6198 89
all 6199
imp 6200 89
* 2353 2729
s 6202
= 685 6203
imp 6204 89
all 6205
imp 6206 89
* 1 6203
+ 6208 117
= 2921 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6207 6214
imp 6215 89
* 2353 1666
s 6217
= 174 6218
imp 6219 89
all 6220
imp 6221 89
* 1 6218
+ 6223 17
= 1629 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6222 6229
imp 6230 89
+ 2743 1
= 6232 2041
imp 6233 89
all 6234
imp 6235 89
imp 6236 196
= 3173 2742
imp 6238 89
all 6239
imp 6240 89
+ 1638 117
= 6242 4225
v n27
s 6244
= 174 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 777
all 6250
all 6251
s 5813
* 6253 5
s 6254
= 1514 6255
imp 6256 89
all 6257
imp 6258 89
* 1 6255
+ 6260 384
= 17 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6259 6266
imp 6267 89
imp 6268 89
imp 6252 6269
imp 6270 89
imp 6271 89
imp 753 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
= 174 3477
imp 6281 89
all 6282
imp 6283 89
imp 6284 777
all 6285
all 6286
* 4549 5
s 6288
= 582 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 132
= 17 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
imp 6302 89
imp 6287 6303
imp 6304 89
imp 6305 89
imp 753 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 1993
imp 6315 89
imp 6316 89
imp 6280 6317
imp 6318 89
imp 6319 89
imp 6243 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6241 6334
imp 6335 89
imp 6237 6336
imp 6337 89
= 2041 924
imp 6339 89
all 6340
imp 6341 89
s 2353
* 6343 2729
s 6344
= 2800 6345
imp 6346 89
all 6347
imp 6348 89
* 1 6345
+ 6350 140
= 2921 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6349 6356
imp 6357 89
* 6343 1666
s 6359
= 174 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 17
= 1629 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
imp 6373 89
imp 6358 6374
imp 6375 89
imp 6342 6376
imp 6342 89
= 685 6345
imp 6379 89
all 6380
imp 6381 89
+ 6350 117
= 2921 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6382 6388
imp 6389 89
= 2849 6360
imp 6391 89
all 6392
imp 6393 89
+ 6365 18
= 1629 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6394 6400
imp 6401 89
imp 6402 89
imp 6390 6403
imp 6404 89
imp 6378 6405
imp 6406 89
imp 6377 6407
imp 6408 89
imp 6338 6409
imp 6231 6410
imp 6216 6411
imp 6201 6412
all 6413
all 6414
= 582 2742
imp 6416 89
all 6417
imp 6418 89
* 581 2921
s 6420
= 685 6421
imp 6422 89
all 6423
imp 6424 89
* 1 6421
+ 6426 117
= 3186 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6425 6432
imp 6433 89
* 581 1629
s 6435
= 174 6436
imp 6437 89
all 6438
imp 6439 89
* 1 6436
+ 6441 17
= 2729 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6440 6447
imp 6448 89
+ 4233 1
= 6450 132
imp 6451 89
all 6452
imp 6453 89
imp 6454 196
= 133 3956
imp 6456 89
all 6457
imp 6458 89
= 2250 4390
v n28
s 6461
= 174 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 777
all 6467
all 6468
s 6029
* 6470 5
s 6471
= 1514 6472
imp 6473 89
all 6474
imp 6475 89
* 1 6472
+ 6477 384
= 17 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6476 6483
imp 6484 89
imp 6485 89
imp 6469 6486
imp 6487 89
imp 6488 89
imp 753 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 2773
imp 6498 89
imp 6499 89
imp 6460 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6459 6514
imp 6515 89
imp 6455 6516
imp 6517 89
* 860 2921
s 6519
= 2800 6520
imp 6521 89
all 6522
imp 6523 89
* 1 6520
+ 6525 140
= 3186 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6524 6531
imp 6532 89
* 860 1629
s 6534
= 174 6535
imp 6536 89
all 6537
imp 6538 89
* 1 6535
+ 6540 17
= 2729 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6539 6546
imp 6547 89
imp 6548 89
imp 6533 6549
imp 6550 89
imp 2798 6551
= 685 6520
imp 6553 89
all 6554
imp 6555 89
+ 6525 117
= 3186 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6556 6562
imp 6563 89
= 2849 6535
imp 6565 89
all 6566
imp 6567 89
+ 6540 18
= 2729 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6568 6574
imp 6575 89
imp 6576 89
imp 6564 6577
imp 6578 89
imp 2835 6579
imp 6580 89
imp 6552 6581
imp 6582 89
imp 6518 6583
imp 6449 6584
imp 6434 6585
imp 6419 6586
all 6587
all 6588
all 6589
spec 6590 849 3049
spec 6415 17 6591
spec 6196 5 6592
spec 5980 5445 6593
= 1616 1629
imp 6595 89
all 6596
imp 6597 89
= 5806 5
imp 6599 89
all 6600
imp 6601 89
= 5764 6
imp 6603 89
all 6604
imp 6605 89
imp 6602 6606
spec 180 849 3049
spec 6607 1666 6608
mp 6598 6609 3049
mp 5763 6594 6610
mp 5758 6611 3049
mp 5743 6612 3049
= 5258 1615
imp 6614 89
all 6615
imp 6616 89
= 117 0
imp 6617 6618
= 1616 2729
imp 6620 89
all 6621
imp 6622 89
= 5662 2741
* 59 539
= 6625 17
imp 6626 89
imp 1612 6627
imp 6628 89
imp 6629 89
imp 5697 6630
imp 6631 89
imp 6632 89
imp 5304 6633
imp 6634 89
imp 6635 89
imp 6624 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6623 6650
imp 6651 89
imp 6619 6652
imp 6653 89
= 5355 710
imp 6655 89
all 6656
imp 6657 89
imp 6658 1017
= 2914 2921
imp 6660 89
all 6661
imp 6662 89
= 2919 3469
imp 2991 2098
imp 6665 89
imp 6666 89
imp 5400 6667
imp 6668 89
imp 6669 89
imp 6664 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6663 6684
imp 6685 89
imp 6659 6686
imp 6687 89
= 5355 1551
imp 6689 89
all 6690
imp 6691 89
imp 6692 196
= 5806 2921
imp 6694 89
all 6695
imp 6696 89
= 5811 3469
imp 5400 5885
imp 6699 89
imp 6700 89
imp 6698 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6697 6715
imp 6716 89
imp 6693 6717
imp 6718 89
imp 5804 221
imp 5882 2454
imp 6721 89
imp 6722 89
imp 5848 6723
imp 6724 89
imp 6725 89
imp 5812 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 5810 6740
imp 6741 89
imp 6720 6742
imp 6743 89
imp 6719 6744
imp 6688 6745
+ 3477 1
= 6747 799
imp 6748 89
all 6749
imp 6750 89
imp 6751 1017
= 3179 3186
imp 6753 89
all 6754
imp 6755 89
= 3184 2732
= 174 6028
imp 6758 89
all 6759
imp 6760 89
imp 6761 777
all 6762
all 6763
* 4562 5
s 6765
= 1514 6766
imp 6767 89
all 6768
imp 6769 89
* 1 6766
+ 6771 384
= 17 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6770 6777
imp 6778 89
imp 6779 89
imp 6764 6780
imp 6781 89
imp 6782 89
imp 753 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 3244 2098
imp 6792 89
imp 6793 89
imp 6791 6794
imp 6795 89
imp 6796 89
imp 6757 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6756 6811
imp 6812 89
imp 6752 6813
imp 6814 89
= 6747 1515
imp 6816 89
all 6817
imp 6818 89
imp 6819 196
= 2908 3186
imp 6821 89
all 6822
imp 6823 89
= 6026 2732
imp 6791 6101
imp 6826 89
imp 6827 89
imp 6825 6828
imp 6829 89
imp 6830 89
all 6831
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
imp 6824 6842
imp 6843 89
imp 6820 6844
imp 6845 89
imp 6020 221
imp 6098 2454
imp 6848 89
imp 6849 89
imp 6064 6850
imp 6851 89
imp 6852 89
imp 6027 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6025 6867
imp 6868 89
imp 6847 6869
imp 6870 89
imp 6846 6871
imp 6815 6872
all 6873
+ 2742 1
= 6875 117
imp 6876 89
all 6877
imp 6878 89
imp 6879 1017
= 118 2741
imp 6881 89
all 6882
imp 6883 89
= 2032 4224
= 174 6244
imp 6886 89
all 6887
imp 6888 89
imp 6889 777
all 6890
all 6891
* 5813 5
s 6893
= 1514 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 384
= 17 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
imp 6907 89
imp 6892 6908
imp 6909 89
imp 6910 89
imp 753 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 2101
imp 6920 89
imp 6921 89
imp 6885 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6884 6936
imp 6937 89
imp 6880 6938
imp 6939 89
= 6875 303
imp 6941 89
all 6942
imp 6943 89
imp 6944 196
= 685 2741
imp 6946 89
all 6947
imp 6948 89
= 2523 4224
imp 6919 2562
imp 6951 89
imp 6952 89
imp 6950 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6949 6967
imp 6968 89
imp 6945 6969
imp 6970 89
= 6232 303
imp 6972 89
all 6973
imp 6974 89
imp 6975 221
= 685 2742
imp 6977 89
all 6978
imp 6979 89
= 2523 4225
imp 6280 2621
imp 6982 89
imp 6983 89
imp 6981 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6980 6998
imp 6999 89
imp 6976 7000
imp 7001 89
imp 6971 7002
imp 6940 7003
all 7004
all 7005
spec 2647 1629 3049
spec 7006 532 7007
spec 6874 1 7008
spec 6746 117 7009
mp 5352 7010 3049
mp 6654 7011 3049
mp 5728 6613 7012
mp 5618 3049 3049
intro 7014
intro 7015
mp 5651 7013 7016
intro 7017
dne 7018
imp 5430 5443
imp 5443 5430
imp 7021 89
imp 7020 7022
spec 1502 532 3049
mp 7021 3049 3049
intro 7025
intro 7026
mp 7023 7024 7027
intro 7028
dne 7029
mp 5443 7030 3049
mp 5430 7019 7031
mp 5468 3049 3049
intro 7033
intro 7034
mp 5616 7032 7035
intro 7036
dne 7037
mp 5468 5599 7038
refl 384
law 7040
subst 5447 384 5446 7039 7041
+ 1 132
= 5449 7043
= 1 384
= 1514 5601
imp 7046 89
all 7047
imp 7048 89
+ 5606 384
= 1674 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7049 7055
imp 7056 89
= 5469 5927
imp 7058 89
all 7059
imp 7060 89
+ 5932 532
= 1637 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7061 7067
imp 7068 89
= 7 5927
imp 7070 89
all 7071
imp 7072 89
+ 5932 5
= 1637 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 7073 7079
imp 7080 89
= 384 1
imp 7081 7082
imp 7069 7083
= 7 6142
imp 7085 89
all 7086
imp 7087 89
+ 6147 5
= 1666 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7088 7094
imp 7095 89
imp 7096 109
imp 6155 7097
all 7098
* 303 1666
s 7100
= 174 7101
imp 7102 89
all 7103
imp 7104 89
* 1 7101
+ 7106 17
= 1629 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7105 7112
imp 7113 89
= 7 7101
imp 7115 89
all 7116
imp 7117 89
+ 7106 5
= 1629 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
imp 7126 109
imp 7114 7127
all 7128
all 7129
= 2729 482
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 480 7135
imp 7136 89
= 2729 637
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 636 7142
imp 7143 89
imp 7144 109
imp 7137 7145
all 7146
all 7147
all 7148
spec 650 1506 3049
spec 7149 1543 7150
spec 7130 5196 7151
spec 7099 132 7152
spec 7084 5 7153
mp 7057 7154 3049
mp 5614 3049 3049
intro 7156
intro 7157
mp 5616 7032 7158
intro 7159
dne 7160
mp 5614 7155 7161
refl 132
law 7163
subst 7045 132 5 7162 7164
imp 5442 3020
imp 5443 3023
imp 7167 89
imp 7166 7168
imp 6658 196
imp 5400 2994
imp 7171 89
imp 7172 89
imp 6664 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 6663 7187
imp 7188 89
imp 7170 7189
imp 7190 89
imp 3019 3273
imp 3022 3276
imp 7193 89
imp 7192 7194
imp 7195 89
imp 7191 7196
imp 5798 7197
imp 5783 7198
imp 6751 196
imp 6791 3247
imp 7201 89
imp 7202 89
imp 6757 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 6756 7217
imp 7218 89
imp 7200 7219
imp 7220 89
imp 3272 3414
imp 3275 3417
imp 7223 89
imp 7222 7224
imp 7225 89
imp 7221 7226
imp 6015 7227
imp 6000 7228
all 7229
= 6875 1543
imp 7231 89
all 7232
imp 7233 89
imp 7234 196
= 3320 2741
imp 7236 89
all 7237
imp 7238 89
= 3325 4224
imp 6919 3388
imp 7241 89
imp 7242 89
imp 7240 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7239 7257
imp 7258 89
imp 7235 7259
imp 7260 89
imp 3413 3020
imp 3416 3023
imp 7263 89
imp 7262 7264
imp 7265 89
imp 7261 7266
imp 6231 7267
imp 6216 7268
all 7269
all 7270
= 5264 1629
imp 7272 89
all 7273
imp 7274 89
= 5264 1615
imp 7276 89
all 7277
imp 7278 89
= 2914 1551
imp 7280 89
all 7281
imp 7282 89
= 2914 5
imp 7284 89
all 7285
imp 7286 89
imp 6602 7287
imp 7283 7288
= 3179 17
imp 7290 89
all 7291
imp 7292 89
= 3179 5
imp 7294 89
all 7295
imp 7296 89
imp 113 7297
imp 7293 7298
all 7299
spec 130 532 3049
spec 7300 849 7301
spec 7289 1666 7302
spec 107 532 3049
mp 7279 7303 7304
mp 6598 7305 3049
mp 7275 3049 7306
spec 7271 17 7307
spec 7230 5 7308
spec 7199 1 7309
mp 5758 7310 3049
mp 5743 7311 3049
mp 5352 7312 3049
mp 7167 3049 3049
intro 7314
intro 7315
mp 7169 7313 7316
intro 7317
dne 7318
mp 5443 7319 3049
subst 1109 5 25 7320 4836
= 5449 1
+ 1 1152
+ 25 117
+ 140 132
= 1 7325
= 7325 1
+ 42 117
+ 1211 1
+ 5 118
= 7329 7330
spec 23 1 3049
spec 22 17 7332
spec 7331 117 7333
= 7325 7043
= 118 5445
spec 15 17 3049
spec 7336 1 7337
refl 7324
law 7339
subst 7335 25 42 7338 7340
subst 7327 7328 7323 7334 7341
subst 7326 7324 7323 7342 7340
+ 117 8
= 7344 7330
+ 132 8
+ 5 133
= 7346 7347
all 7348
spec 34 17 3049
spec 7349 1 7350
spec 7345 117 7351
subst 7322 7323 7324 7343 7352
subst 7044 25 5 7321 7353
subst 7044 5 132 7165 7354
subst 5444 5446 384 7042 7355
intro 7356
mp 5432 3049 7357
mp 5430 3049 7031
intro 7359
dne 7360
intro 7361
mp 5435 7358 7362
intro 7363
mp 5438 3049 7364
intro 7365
mp 7020 3049 3049
intro 7367
intro 7368
mp 7023 7024 7369
intro 7370
dne 7371
mp 5430 7372 3049
mp 5442 7373 3049
intro 7374
mp 5430 7375 3049
intro 7376
dne 7377
intro 7378
mp 5432 3049 7379
= 384 7043
spec 5512 17 5597
mp 5481 7382 3049
mp 5649 3049 3049
intro 7384
intro 7385
mp 5651 7013 7386
intro 7387
dne 7388
mp 5433 7389 7375
mp 5630 3049 3049
intro 7391
intro 7392
mp 5647 7390 7393
intro 7394
dne 7395
mp 5630 7383 7396
subst 5447 384 17 7397 7041
+ 117 132
= 1 7399
+ 5 5445
spec 7084 7401 7153
mp 7057 7402 3049
mp 5645 3049 3049
intro 7404
intro 7405
mp 5647 7390 7406
intro 7407
dne 7408
mp 5645 7403 7409
subst 7045 132 7401 7410 7164
= 5631 7043
mp 7166 3049 3049
intro 7413
intro 7414
mp 7169 7313 7415
intro 7416
dne 7417
mp 5442 7418 3049
subst 1082 17 8 7419 4728
= 5631 1
+ 1 1211
+ 8 117
+ 18 132
= 1 7424
= 7424 1
+ 13 117
+ 5 17
+ 7428 1
= 7429 31
spec 22 5 7332
spec 7430 117 7431
= 7424 7043
= 25 42
spec 15 5 3049
spec 7434 1 7435
refl 7423
law 7437
subst 7433 8 13 7436 7438
subst 7426 7427 7422 7432 7439
subst 7425 7423 7422 7440 7438
all 7345
spec 34 5 3049
spec 7442 1 7443
spec 32 117 7444
subst 7421 7422 7423 7441 7445
subst 7412 8 17 7420 7446
subst 7400 7401 132 7411 7447
subst 7381 17 384 7398 7448
intro 7449
mp 5435 7380 7450
intro 7451
mp 5438 3049 7452
intro 7453
mp 5443 7366 7454
intro 7455
dne 7456
mp 5438 3049 7457
intro 7458
gen 7459
mp 5354 5426 7460
intro 7461
dne 7462
mp 5257 3049 7463
intro 7464
gen 7465
mp 5213 5245 7466
intro 7467
dne 7468
mp 5195 3049 7469
intro 7470
gen 7471
mp 5151 5183 7472
intro 7473
dne 7474
intro 7475
intro 7476
intro 7477
gen 7478
gen 7479
gen 7480
intro 7481
intro 7482
gen 7483
mp 3666 5134 7484
mp 3142 3581 7485
intro 7486
intro 7487
intro 7488
intro 7489
intro 7490
intro 7491
gen 7492
gen 7493
gen 7494
gen 7495
gen 7496
gen 7497
gen 7498
gen 7499
gen 7500
mp 3042 3059 7501
intro 7502
s 303
+ 7504 1
= 7505 17
imp 7506 89
all 7507
imp 7508 89
imp 7509 196
= 25 303
imp 7511 89
all 7512
imp 7513 89
= 1504 849
= 1514 2534
imp 7516 89
all 7517
imp 7518 89
+ 2539 384
= 17 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7519 7525
imp 7526 89
imp 7527 89
imp 2531 7528
imp 7529 89
imp 7530 89
imp 753 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 1996
imp 7540 89
imp 7541 89
imp 7515 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7514 7556
imp 7557 89
imp 7510 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
all 7563
imp 2652 7564
all 7565
imp 245 196
= 25 0
imp 7568 89
all 7569
imp 7570 89
= 1504 0
= 1514 740
imp 7573 89
all 7574
imp 7575 89
+ 745 384
= 17 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7576 7582
imp 7583 89
imp 7584 89
imp 780 7585
imp 7586 89
imp 7587 89
imp 753 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 1996
imp 7597 89
imp 7598 89
imp 7572 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7571 7613
imp 7614 89
imp 7567 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
all 7620
ind 2652
imp 249 2154
= 2156 0
imp 7596 2214
imp 7625 89
imp 7626 89
imp 7624 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 941 7641
imp 7642 89
imp 7623 7643
imp 7644 89
spec 7618 0 3049
imp 249 7645
spec 2237 0 3049
spec 7647 1 7648
= 0 1
imp 7650 89
imp 7651 249
imp 102 7652
spec 215 0 3049
spec 7653 1 7654
spec 102 1 3049
mp 102 7655 7656
refl 0
law 7658
subst 196 0 1 3049 7659
mp 196 3049 7660
intro 7661
mp 7651 7657 7662
mp 249 7649 7663
mp 7645 7646 7664
intro 7665
mp 7620 3049 7666
intro 7667
imp 249 1749
imp 7596 2491
imp 7670 89
imp 7671 89
imp 7624 7672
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
imp 7683 89
all 7684
imp 7685 89
imp 941 7686
imp 7687 89
imp 7669 7688
imp 7689 89
spec 7618 51 3049
subst 896 1 0 3049 5110
spec 1840 0 3049
subst 7690 0 1 7692 7693
mp 7690 7691 7694
intro 7695
mp 7620 3049 7696
intro 7697
mp 197 7668 7698
intro 7699
dne 7700
gen 7701
mp 7621 7622 7702
spec 203 1 3049
mp 197 7704 3049
= 2584 117
imp 7706 89
all 7707
imp 7708 89
imp 7709 196
= 118 581
imp 7711 89
all 7712
imp 7713 89
= 2032 1615
imp 2618 2126
imp 7716 89
imp 7717 89
imp 7715 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7714 7732
imp 7733 89
imp 7710 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
= 582 17
imp 7740 89
all 7741
imp 7742 89
imp 7743 196
= 25 132
imp 7745 89
all 7746
imp 7747 89
= 1504 539
imp 2068 1996
imp 7750 89
imp 7751 89
imp 7749 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7748 7766
imp 7767 89
imp 7744 7768
imp 7769 89
imp 7770 89
all 7771
= 1514 17
imp 7773 89
all 7774
imp 7775 89
imp 7776 196
= 25 384
imp 7778 89
all 7779
imp 7780 89
= 1504 710
imp 2286 1996
imp 7783 89
imp 7784 89
imp 7782 7785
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
imp 7796 89
all 7797
imp 7798 89
imp 7781 7799
imp 7800 89
imp 7777 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
spec 7806 1 3049
= 2406 132
imp 7808 89
all 7809
imp 7810 89
imp 7811 196
= 133 583
imp 7813 89
all 7814
imp 7815 89
= 2250 1551
imp 2447 2773
imp 7818 89
imp 7819 89
imp 7817 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7816 7834
imp 7835 89
imp 7812 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
= 1514 303
imp 7842 89
all 7843
imp 7844 89
imp 7845 196
= 2523 710
imp 2286 2562
imp 7848 89
imp 7849 89
imp 7847 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 1053 7864
imp 7865 89
imp 7846 7866
imp 7867 89
imp 7868 89
all 7869
= 5469 17
imp 7871 89
all 7872
imp 7873 89
imp 7874 196
= 25 532
imp 7876 89
all 7877
imp 7878 89
= 1504 799
= 1514 1677
imp 7881 89
all 7882
imp 7883 89
+ 1682 384
= 17 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7884 7890
imp 7891 89
imp 7892 89
imp 1673 7893
imp 7894 89
imp 7895 89
imp 753 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 1996
imp 7905 89
imp 7906 89
imp 7880 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7879 7921
imp 7922 89
imp 7875 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
spec 7928 6 3049
+ 5196 1
= 7930 384
imp 7931 89
all 7932
imp 7933 89
imp 7934 196
+ 384 1
= 7936 849
imp 7937 89
all 7938
imp 7939 89
+ 710 117
= 7941 1515
= 174 2964
imp 7943 89
all 7944
imp 7945 89
imp 7946 777
all 7947
all 7948
* 3944 5
s 7950
= 1514 7951
imp 7952 89
all 7953
imp 7954 89
* 1 7951
+ 7956 384
= 17 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7955 7962
imp 7963 89
imp 7964 89
imp 7949 7965
imp 7966 89
imp 7967 89
imp 753 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
= 582 2261
imp 7977 89
all 7978
imp 7979 89
+ 2266 132
= 17 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7980 7986
imp 7987 89
imp 7988 89
imp 2258 7989
imp 7990 89
imp 7991 89
imp 753 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 8000 1993
imp 8001 89
imp 8002 89
imp 7976 8003
imp 8004 89
imp 8005 89
imp 7942 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 7940 8020
imp 8021 89
imp 7935 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 7811 221
imp 2310 2454
imp 8029 89
imp 8030 89
imp 2447 8031
imp 8032 89
imp 8033 89
imp 7817 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 7816 8048
imp 8049 89
imp 8028 8050
imp 8051 89
spec 8025 8 3049
= 7930 5
imp 8054 89
all 8055
imp 8056 89
= 18 0
imp 8057 8058
= 8 849
imp 8060 89
all 8061
imp 8062 89
= 2156 1515
+ 532 384
* 59 8065
= 8066 17
imp 8067 89
imp 1612 8068
imp 8069 89
imp 8070 89
imp 2205 8071
imp 8072 89
imp 8073 89
imp 7976 8074
imp 8075 89
imp 8076 89
imp 8064 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8063 8091
imp 8092 89
imp 8059 8093
imp 8094 89
= 1 132
refl 117
law 8097
subst 8096 117 173 3049 8098
= 1514 117
imp 8100 89
all 8101
imp 8102 89
imp 8103 1017
= 118 384
imp 8105 89
all 8106
imp 8107 89
= 2032 710
imp 2286 2101
imp 8110 89
imp 8111 89
imp 8109 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8108 8126
imp 8127 89
imp 8104 8128
imp 8129 89
= 5469 132
imp 8131 89
all 8132
imp 8133 89
imp 8134 1016
= 133 532
imp 8136 89
all 8137
imp 8138 89
= 2250 799
* 59 532
= 8141 17
imp 8142 89
imp 1612 8143
imp 8144 89
imp 8145 89
imp 2310 8146
imp 8147 89
imp 8148 89
imp 7904 8149
imp 8150 89
imp 8151 89
imp 8140 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8139 8166
imp 8167 89
imp 8135 8168
imp 8169 89
= 5469 581
imp 8171 89
all 8172
imp 8173 89
imp 8174 196
= 582 532
imp 8176 89
all 8177
imp 8178 89
= 2344 799
imp 7904 2383
imp 8181 89
imp 8182 89
imp 8180 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8179 8197
imp 8198 89
imp 8175 8199
imp 8200 89
= 7930 581
imp 8202 89
all 8203
imp 8204 89
imp 8205 7568
= 582 849
imp 8207 89
all 8208
imp 8209 89
= 2344 1515
+ 532 132
* 59 8212
= 8213 17
imp 8214 89
imp 1612 8215
imp 8216 89
imp 8217 89
imp 2380 8218
imp 8219 89
imp 8220 89
imp 7976 8221
imp 8222 89
imp 8223 89
imp 8211 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8210 8238
imp 8239 89
imp 8206 8240
imp 8241 89
imp 8201 8242
imp 8170 8243
= 1616 384
imp 8245 89
all 8246
imp 8247 89
imp 8248 1017
= 7936 539
imp 8250 89
all 8251
imp 8252 89
= 7941 1543
imp 8000 2098
imp 8255 89
imp 8256 89
imp 1665 8257
imp 8258 89
imp 8259 89
imp 8254 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8253 8274
imp 8275 89
imp 8249 8276
imp 8277 89
= 1616 583
imp 8279 89
all 8280
imp 8281 89
imp 8282 196
= 1514 539
imp 8284 89
all 8285
imp 8286 89
+ 1551 117
= 8288 1543
= 582 2422
imp 8290 89
all 8291
imp 8292 89
+ 2427 132
= 17 8294
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 8293 8299
imp 8300 89
imp 8301 89
imp 2419 8302
imp 8303 89
imp 8304 89
imp 753 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 1993
imp 8314 89
imp 8315 89
imp 1665 8316
imp 8317 89
imp 8318 89
imp 8289 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8287 8333
imp 8334 89
imp 8283 8335
imp 8336 89
= 5759 583
imp 8338 89
all 8339
imp 8340 89
imp 8341 221
= 1514 1615
imp 8343 89
all 8344
imp 8345 89
= 8288 2041
= 1514 5672
imp 8348 89
all 8349
imp 8350 89
+ 5677 384
= 17 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
imp 8359 89
imp 5670 8360
imp 8361 89
imp 8362 89
imp 753 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8313 2454
imp 8372 89
imp 8373 89
imp 8371 8374
imp 8375 89
imp 8376 89
imp 8347 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8346 8391
imp 8392 89
imp 8342 8393
imp 8394 89
imp 8337 8395
imp 8278 8396
all 8397
= 5806 117
imp 8399 89
all 8400
imp 8401 89
imp 8402 1017
= 118 710
imp 8404 89
all 8405
imp 8406 89
= 2032 1506
= 1514 2966
imp 8409 89
all 8410
imp 8411 89
+ 2971 384
= 17 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8412 8418
imp 8419 89
imp 8420 89
imp 2963 8421
imp 8422 89
imp 8423 89
imp 753 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 2101
imp 8433 89
imp 8434 89
imp 8408 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8407 8449
imp 8450 89
imp 8403 8451
imp 8452 89
= 5806 303
imp 8454 89
all 8455
imp 8456 89
imp 8457 196
= 685 710
imp 8459 89
all 8460
imp 8461 89
= 2523 1506
imp 8432 2562
imp 8464 89
imp 8465 89
imp 8463 8466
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
imp 8477 89
all 8478
imp 8479 89
imp 8462 8480
imp 8481 89
imp 8458 8482
imp 8483 89
= 5764 303
imp 8485 89
all 8486
imp 8487 89
imp 8488 221
= 685 1551
imp 8490 89
all 8491
imp 8492 89
= 2523 2259
= 1514 5857
imp 8495 89
all 8496
imp 8497 89
+ 5862 384
= 17 8499
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 8498 8504
imp 8505 89
imp 8506 89
imp 5855 8507
imp 8508 89
imp 8509 89
imp 753 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 2621
imp 8519 89
imp 8520 89
imp 8494 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8493 8535
imp 8536 89
imp 8489 8537
imp 8538 89
imp 8484 8539
imp 8453 8540
all 8541
all 8542
spec 2647 132 3049
spec 8543 17 8544
spec 8398 5 8545
spec 8244 1 8546
mp 8130 8547 3049
mp 7868 8548 3049
subst 8095 173 117 8099 8549
mp 8052 8053 8550
intro 8551
mp 8027 3049 8552
intro 8553
gen 8554
mp 7870 7929 8555
intro 8556
dne 8557
mp 7841 3049 8558
intro 8559
gen 8560
mp 7772 7807 8561
intro 8562
dne 8563
mp 7739 3049 8564
intro 8565
gen 8566
mp 201 7705 8567
intro 8568
dne 8569
mp 7563 3049 8570
intro 8571
+ 761 1
= 8573 5
imp 8574 89
all 8575
imp 8576 89
imp 8577 1749
= 8 173
imp 8579 89
all 8580
imp 8581 89
= 2156 583
= 174 2041
imp 8584 89
all 8585
imp 8586 89
imp 8587 777
all 8588
all 8589
* 2877 5
s 8591
= 1514 8592
imp 8593 89
all 8594
imp 8595 89
* 1 8592
+ 8597 384
= 17 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8596 8603
imp 8604 89
imp 8605 89
imp 8590 8606
imp 8607 89
imp 8608 89
imp 753 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 2491
imp 8618 89
imp 8619 89
imp 8583 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8582 8634
imp 8635 89
imp 8578 8636
imp 8637 89
spec 7561 51 3049
= 7505 5
imp 8640 89
all 8641
imp 8642 89
imp 8643 1749
= 8 303
imp 8645 89
all 8646
imp 8647 89
= 2156 849
imp 7539 2491
imp 8650 89
imp 8651 89
imp 8649 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8648 8666
imp 8667 89
imp 8644 8668
imp 8669 89
spec 1840 6 3049
subst 8670 0 1 7692 8671
mp 8638 8639 8672
intro 8673
mp 7563 3049 8674
intro 8675
mp 197 8572 8676
intro 8677
dne 8678
gen 8679
intro 8680
gen 8681
mp 7566 7703 8682
mp 2653 7503 8683
intro 8684
imp 2026 89
= 117 17
imp 8687 89
= 17 117
imp 8689 89
imp 3793 89
= 582 5
imp 8692 89
all 8693
imp 8694 89
imp 8691 8695
imp 655 8696
spec 215 17 3049
spec 8697 117 8698
= 1514 5
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
= 8 384
imp 8705 89
all 8706
imp 8707 89
imp 8704 8708
spec 1844 117 3049
spec 8709 17 8710
mp 8686 8711 3049
mp 2031 8699 8712
subst 1082 17 117 3049 4728
mp 8687 3049 8714
intro 8715
mp 8690 8713 8716
imp 2410 8058
imp 2380 8071
imp 8719 89
imp 8720 89
imp 2447 8721
imp 8722 89
imp 8723 89
imp 2412 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 587 8738
imp 8739 89
imp 8718 8740
imp 8741 89
imp 2338 1017
imp 2380 2098
imp 8744 89
imp 8745 89
imp 2286 8746
imp 8747 89
imp 8748 89
imp 2345 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 2343 8763
imp 8764 89
imp 8743 8765
imp 8766 89
imp 2244 1016
imp 2286 8149
imp 8769 89
imp 8770 89
imp 2251 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 2249 8785
imp 8786 89
imp 8768 8787
imp 8788 89
+ 581 5
= 8790 384
= 5469 384
imp 8792 89
all 8793
imp 8794 89
imp 8795 6618
= 7936 532
imp 8797 89
all 8798
imp 8799 89
= 7941 799
imp 8000 6630
imp 8802 89
imp 8803 89
imp 7904 8804
imp 8805 89
imp 8806 89
imp 8801 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 8800 8821
imp 8822 89
imp 8796 8823
imp 8824 89
= 5469 583
imp 8826 89
all 8827
imp 8828 89
imp 8829 196
= 1514 532
imp 8831 89
all 8832
imp 8833 89
= 8288 799
imp 7904 8316
imp 8836 89
imp 8837 89
imp 8835 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8834 8852
imp 8853 89
imp 8830 8854
imp 8855 89
= 7930 583
imp 8857 89
all 8858
imp 8859 89
= 118 0
imp 8860 8861
= 1514 849
imp 8863 89
all 8864
imp 8865 89
= 8288 1515
+ 539 132
* 59 8868
= 8869 17
imp 8870 89
imp 1612 8871
imp 8872 89
imp 8873 89
imp 8313 8874
imp 8875 89
imp 8876 89
imp 7976 8877
imp 8878 89
imp 8879 89
imp 8867 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8866 8894
imp 8895 89
imp 8862 8896
imp 8897 89
imp 8856 8898
imp 8825 8899
imp 8791 8900
+ 583 17
= 8902 532
imp 1620 1017
imp 1702 2098
imp 8905 89
imp 8906 89
imp 1665 8907
imp 8908 89
imp 8909 89
imp 1628 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 1626 8924
imp 8925 89
imp 8904 8926
imp 8927 89
= 1616 849
imp 8929 89
all 8930
imp 8931 89
imp 8932 196
= 5469 539
imp 8934 89
all 8935
imp 8936 89
+ 1515 117
= 8938 1543
= 582 7951
imp 8940 89
all 8941
imp 8942 89
+ 7956 132
= 17 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8943 8949
imp 8950 89
imp 8951 89
imp 7949 8952
imp 8953 89
imp 8954 89
imp 753 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 1993
imp 8964 89
imp 8965 89
imp 1665 8966
imp 8967 89
imp 8968 89
imp 8939 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8937 8983
imp 8984 89
imp 8933 8985
imp 8986 89
= 5759 849
imp 8988 89
all 8989
imp 8990 89
imp 8991 221
= 5469 1615
imp 8993 89
all 8994
imp 8995 89
= 8938 2041
imp 8963 2454
imp 8998 89
imp 8999 89
imp 8371 9000
imp 9001 89
imp 9002 89
imp 8997 9003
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
imp 8996 9017
imp 9018 89
imp 8992 9019
imp 9020 89
imp 8987 9021
imp 8928 9022
imp 8903 9023
all 9024
+ 849 17
= 9026 539
= 5806 539
imp 9028 89
all 9029
imp 9030 89
imp 9031 1017
= 5264 710
imp 9033 89
all 9034
imp 9035 89
= 5269 1506
imp 5328 2098
imp 9038 89
imp 9039 89
imp 8432 9040
imp 9041 89
imp 9042 89
imp 9037 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9036 9057
imp 9058 89
imp 9032 9059
imp 9060 89
= 5806 1615
imp 9062 89
all 9063
imp 9064 89
imp 9065 196
= 1616 710
imp 9067 89
all 9068
imp 9069 89
= 5662 1506
imp 5697 1993
imp 9072 89
imp 9073 89
imp 8432 9074
imp 9075 89
imp 9076 89
imp 9071 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9070 9091
imp 9092 89
imp 9066 9093
imp 9094 89
= 5764 1615
imp 9096 89
all 9097
imp 9098 89
imp 9099 221
= 1616 1551
imp 9101 89
all 9102
imp 9103 89
= 5662 2259
imp 5697 2454
imp 9106 89
imp 9107 89
imp 8518 9108
imp 9109 89
imp 9110 89
imp 9105 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9104 9125
imp 9126 89
imp 9100 9127
imp 9128 89
imp 9095 9129
imp 9061 9130
imp 9027 9131
all 9132
all 9133
= 2239 710
= 2908 132
imp 9136 89
all 9137
imp 9138 89
imp 9139 1017
= 133 799
imp 9141 89
all 9142
imp 9143 89
= 2250 1674
imp 2956 2313
imp 9146 89
imp 9147 89
imp 9145 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9144 9162
imp 9163 89
imp 9140 9164
imp 9165 89
= 2908 581
imp 9167 89
all 9168
imp 9169 89
imp 9170 196
= 582 799
imp 9172 89
all 9173
imp 9174 89
= 2344 1674
imp 2956 2383
imp 9177 89
imp 9178 89
imp 9176 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9175 9193
imp 9194 89
imp 9171 9195
imp 9196 89
= 5981 581
imp 9198 89
all 9199
imp 9200 89
imp 9201 221
= 582 1515
imp 9203 89
all 9204
imp 9205 89
= 2344 1675
= 1514 6073
imp 9208 89
all 9209
imp 9210 89
+ 6078 384
= 17 9212
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 9211 9217
imp 9218 89
imp 9219 89
imp 6071 9220
imp 9221 89
imp 9222 89
imp 753 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 2457
imp 9232 89
imp 9233 89
imp 9207 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9206 9248
imp 9249 89
imp 9202 9250
imp 9251 89
imp 9197 9252
imp 9166 9253
imp 9135 9254
all 9255
all 9256
all 9257
spec 2485 132 3049
spec 9258 117 9259
spec 9134 1 9260
spec 9025 17 9261
spec 8901 5 9262
mp 2519 9263 3049
mp 8789 9264 3049
mp 8767 9265 3049
mp 8742 3049 9266
intro 9267
gen 9268
mp 2521 8717 9269
intro 9270
dne 9271
mp 2642 3049 9272
intro 9273
imp 2410 196
imp 2447 2383
imp 9276 89
imp 9277 89
imp 2412 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 587 9292
imp 9293 89
imp 9275 9294
imp 9295 89
= 13 51
= 685 117
imp 9298 89
all 9299
imp 9300 89
imp 9301 1749
= 118 117
imp 9303 89
all 9304
imp 9305 89
= 2032 532
imp 2092 1816
imp 9308 89
imp 9309 89
imp 1542 9310
imp 9311 89
imp 9312 89
imp 9307 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9306 9327
imp 9328 89
imp 9302 9329
imp 9330 89
imp 9301 1017
imp 1542 2101
imp 9333 89
imp 9334 89
imp 9307 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9306 9349
imp 9350 89
imp 9332 9351
imp 9352 89
= 582 132
imp 9354 89
all 9355
imp 9356 89
imp 9357 1016
= 133 132
imp 9359 89
all 9360
imp 9361 89
= 2250 539
imp 2068 8149
imp 9364 89
imp 9365 89
imp 9363 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9362 9380
imp 9381 89
imp 9358 9382
imp 9383 89
imp 9357 196
imp 2068 2773
imp 9386 89
imp 9387 89
imp 9363 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9362 9402
imp 9403 89
imp 9385 9404
imp 9405 89
imp 9406 1070
imp 9384 9407
= 1514 384
imp 9409 89
all 9410
imp 9411 89
imp 9412 1017
= 7936 384
imp 9414 89
all 9415
imp 9416 89
= 7941 710
imp 2286 8257
imp 9419 89
imp 9420 89
imp 9418 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9417 9435
imp 9436 89
imp 9413 9437
imp 9438 89
imp 9412 196
imp 2286 8003
imp 9441 89
imp 9442 89
imp 9418 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9417 9457
imp 9458 89
imp 9440 9459
imp 9460 89
imp 9461 109
imp 9439 9462
all 9463
= 5469 117
imp 9465 89
all 9466
imp 9467 89
imp 9468 1017
= 118 532
imp 9470 89
all 9471
imp 9472 89
= 2032 799
imp 7904 2101
imp 9475 89
imp 9476 89
imp 9474 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9473 9491
imp 9492 89
imp 9469 9493
imp 9494 89
imp 9468 196
imp 7904 2126
imp 9497 89
imp 9498 89
imp 9474 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9473 9513
imp 9514 89
imp 9496 9515
imp 9516 89
imp 9517 109
imp 9495 9518
all 9519
all 9520
spec 2152 17 3049
spec 9521 17 9522
spec 9464 5 9523
spec 9408 51 9524
imp 1022 1016
= 2250 132
imp 1786 8149
imp 9528 89
imp 9529 89
imp 9527 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 655 9544
imp 9545 89
imp 9526 9546
imp 9547 89
subst 9548 117 17 3049 3049
mp 9353 9525 9549
spec 2512 17 3049
mp 9331 9550 9551
subst 1109 5 51 9552 4836
= 236 51
imp 2404 196
imp 2338 9555
imp 7925 196
imp 7874 9557
all 9558
spec 2021 117 3049
spec 9559 173 9560
spec 9556 1 9561
= 7 581
imp 9563 89
all 9564
imp 9565 89
subst 8096 117 17 3049 8098
spec 97 173 3049
subst 9566 17 117 9567 9568
mp 2517 9562 9569
mp 2583 9570 3049
subst 896 1 0 9571 5110
add0 51
law 9573
subst 9554 0 1 9572 9574
subst 9297 51 5 9553 9575
refl 8
law 9577
subst 3753 8 51 9576 9578
imp 9566 1749
= 2344 132
imp 2380 1816
imp 9582 89
imp 9583 89
imp 1786 9584
imp 9585 89
imp 9586 89
imp 9581 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 8695 9601
imp 9602 89
imp 9580 9603
imp 9604 89
= 303 198
refl 173
law 9607
subst 9606 17 117 9567 9608
spec 2512 173 3049
subst 9605 173 303 9609 9610
subst 9296 51 8 9579 9611
mp 2642 3049 9612
intro 9613
mp 8688 9274 9614
intro 9615
dne 9616
mp 2642 3049 9617
intro 9618
= 13 0
imp 2244 196
imp 2286 2773
imp 9622 89
imp 9623 89
imp 2251 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 2249 9638
imp 9639 89
imp 9621 9640
imp 9641 89
imp 9642 196
imp 2244 9643
spec 9559 17 9560
spec 9644 5 9645
mp 2026 9646 3049
mp 2122 9647 3049
subst 1109 5 0 9648 4836
= 2 0
= 118 303
imp 9651 89
all 9652
imp 9653 89
imp 655 8703
imp 2244 9655
= 5469 5
imp 9657 89
all 9658
imp 9659 89
imp 113 9660
imp 7874 9661
all 9662
spec 130 303 3049
spec 9663 17 9664
spec 9656 173 9665
mp 2026 9666 3049
spec 107 17 3049
mp 9654 9667 9668
mp 2517 9562 9669
mp 2583 9670 3049
subst 896 1 0 9671 5110
subst 9650 0 1 9672 4712
subst 9620 0 5 9649 9673
subst 3753 8 0 9674 9578
= 2406 5
imp 9676 89
all 9677
imp 9678 89
imp 9679 2154
= 8 583
imp 9681 89
all 9682
imp 9683 89
= 2156 1551
imp 2447 2214
imp 9686 89
imp 9687 89
imp 9685 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9684 9702
imp 9703 89
imp 9680 9704
imp 9705 89
imp 9679 9706
spec 2237 303 3049
spec 9707 173 9708
= 2406 6
imp 9710 89
all 9711
imp 9712 89
imp 8703 9713
spec 180 303 3049
spec 9714 17 9715
mp 2026 9716 3049
mp 2588 9709 9717
subst 9296 0 8 9675 9718
mp 2642 3049 9719
intro 9720
mp 8686 9619 9721
intro 9722
dne 9723
intro 9724
intro 9725
gen 9726
gen 9727
gen 9728
gen 9729
mp 2648 8685 9730
intro 9731
spec 893 1 3049
= 174 17
imp 9734 89
all 9735
imp 9736 89
imp 9737 1749
= 25 17
imp 9739 89
all 9740
imp 9741 89
= 1504 384
imp 1578 1816
imp 9744 89
imp 9745 89
imp 2181 9746
imp 9747 89
imp 9748 89
imp 9743 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9742 9763
imp 9764 89
imp 9738 9765
imp 9766 89
* 52 51
= 9768 1
+ 5 0
= 9770 5
+ 17 0
= 9772 17
= 1811 5
imp 9774 9331
imp 1869 9775
imp 1967 9776
imp 1967 9777
imp 9773 9778
+ 117 0
= 9780 117
= 1514 1587
imp 9782 89
all 9783
imp 9784 89
+ 1592 384
= 17 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9785 9791
imp 9792 89
imp 9793 89
imp 1585 9794
imp 9795 89
imp 9796 89
imp 753 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
= 582 1587
imp 9806 89
all 9807
imp 9808 89
+ 1592 132
= 17 9810
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 9809 9815
imp 9816 89
imp 9817 89
imp 1585 9818
imp 9819 89
imp 9820 89
imp 753 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9357 1749
imp 2310 1816
imp 9831 89
imp 9832 89
imp 2068 9833
imp 9834 89
imp 9835 89
imp 9363 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9362 9850
imp 9851 89
imp 9830 9852
imp 9853 89
imp 1812 9854
imp 1869 9855
imp 9829 9856
imp 9805 9857
imp 9781 9858
all 9859
+ 132 0
= 9861 132
imp 9412 1749
imp 8000 1816
imp 9864 89
imp 9865 89
imp 2286 9866
imp 9867 89
imp 9868 89
imp 9418 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9417 9883
imp 9884 89
imp 9863 9885
imp 9886 89
imp 1812 9887
imp 1869 9888
imp 2205 9889
imp 1786 9890
imp 9862 9891
all 9892
all 9893
= 5469 532
imp 9895 89
all 9896
imp 9897 89
imp 9898 1749
= 1622 532
imp 9900 89
all 9901
imp 9902 89
= 1627 799
imp 1702 1816
imp 9905 89
imp 9906 89
imp 7904 9907
imp 9908 89
imp 9909 89
imp 9904 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9903 9924
imp 9925 89
imp 9899 9926
imp 9927 89
imp 1812 9928
imp 1612 9929
imp 1578 9930
imp 2181 9931
imp 9743 9932
all 9933
all 9934
all 9935
= 1616 539
imp 9937 89
all 9938
imp 9939 89
imp 9940 1276
= 5264 539
imp 9942 89
all 9943
imp 9944 89
= 5269 1543
imp 5328 1708
imp 9947 89
imp 9948 89
imp 1665 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9945 9966
imp 9967 89
imp 9941 9968
imp 9969 89
imp 1614 9970
imp 1612 9971
imp 2092 9972
imp 1542 9973
imp 9307 9974
all 9975
all 9976
all 9977
all 9978
= 5806 532
imp 9980 89
all 9981
imp 9982 89
imp 9983 1276
= 1622 710
imp 9985 89
all 9986
imp 9987 89
= 1627 1506
imp 8432 1711
imp 9990 89
imp 9991 89
imp 9989 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 9988 10006
imp 10007 89
imp 9984 10008
imp 10009 89
imp 1614 10010
imp 1612 10011
imp 1578 10012
imp 2068 10013
imp 7749 10014
all 10015
all 10016
all 10017
all 10018
all 10019
spec 1743 5 3049
spec 10020 5 10021
spec 9979 51 10022
spec 9936 0 10023
spec 9894 1 10024
spec 9860 1 10025
spec 9779 51 10026
add0 5
law 10028
mp 9771 10027 10029
mp 848 10030 3049
mp 848 10031 3049
mp 792 10032 3049
* 5 51
* 10034 51
= 10035 1
spec 53 1 3049
= 10035 52
refl 9768
law 10039
subst 10038 52 1 10037 10040
subst 10036 52 1 10037 10041
mp 9769 10033 10042
mp 9767 3049 10043
intro 10044
gen 10045
mp 892 9733 10046
intro 10047
dne 10048
gen 10049
mp 2513 9732 10050
intro 10051
= 685 1553
imp 10053 89
all 10054
imp 10055 89
+ 1558 117
= 17 10057
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 10056 10062
imp 10063 89
imp 10064 89
imp 1550 10065
imp 10066 89
imp 10067 89
imp 753 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
all 10077
spec 893 132 3049
imp 8860 8058
imp 8313 8071
imp 10081 89
imp 10082 89
imp 7976 10083
imp 10084 89
imp 10085 89
imp 8867 10086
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
imp 8866 10100
imp 10101 89
imp 10080 10102
imp 10103 89
= 1184 0
imp 8991 10105
+ 539 532
* 59 10107
= 10108 17
imp 10109 89
imp 1612 10110
imp 10111 89
imp 10112 89
imp 8963 10113
imp 10114 89
imp 10115 89
imp 8371 10116
imp 10117 89
imp 10118 89
imp 8997 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 8996 10133
imp 10134 89
imp 10106 10135
imp 10136 89
imp 9099 7624
+ 710 539
* 59 10139
= 10140 17
imp 10141 89
imp 1612 10142
imp 10143 89
imp 10144 89
imp 5697 10145
imp 10146 89
imp 10147 89
imp 8518 10148
imp 10149 89
imp 10150 89
imp 9105 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 9104 10165
imp 10166 89
imp 10138 10167
imp 10168 89
* 583 1
* 1586 10170
* 10171 2156
* 1615 17
= 10172 10173
* 1551 117
s 10175
+ 10176 1
= 10177 8592
imp 10178 89
all 10179
imp 10180 89
+ 8597 10175
= 17 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 10181 10187
imp 10188 89
imp 10189 89
imp 8590 10190
imp 10191 89
imp 10192 89
imp 753 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
* 1515 132
s 10202
+ 10203 1
= 10204 2534
imp 10205 89
all 10206
imp 10207 89
+ 2539 10202
= 17 10209
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10208 10214
imp 10215 89
imp 10216 89
imp 2531 10217
imp 10218 89
imp 10219 89
imp 753 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
* 2041 384
s 10229
+ 10230 1
= 10231 2355
imp 10232 89
all 10233
imp 10234 89
+ 2360 10229
= 17 10236
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 10235 10241
imp 10242 89
imp 10243 89
imp 2352 10244
imp 10245 89
imp 10246 89
imp 753 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
+ 849 583
= 10256 1615
+ 1615 849
= 10258 1551
* 2259 532
s 10260
+ 10261 1
= 10262 2422
imp 10263 89
all 10264
imp 10265 89
+ 2427 10260
= 17 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10266 10272
imp 10273 89
imp 10274 89
imp 2419 10275
imp 10276 89
imp 10277 89
imp 753 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
= 685 2534
imp 10287 89
all 10288
imp 10289 89
+ 2539 117
= 17 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 10290 10296
imp 10297 89
imp 10298 89
imp 2531 10299
imp 10300 89
imp 10301 89
imp 753 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
* 10173 1
* 10311 2448
= 10312 10175
= 5981 1551
imp 10314 89
all 10315
imp 10316 89
= 2448 0
imp 10317 10318
= 5806 1515
imp 10320 89
all 10321
imp 10322 89
= 5811 1675
+ 799 710
* 59 10325
= 10326 17
imp 10327 89
imp 1612 10328
imp 10329 89
imp 10330 89
imp 5882 10331
imp 10332 89
imp 10333 89
imp 9231 10334
imp 10335 89
imp 10336 89
imp 10324 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10323 10351
imp 10352 89
imp 10319 10353
imp 10354 89
imp 10313 10355
imp 10310 10356
imp 10255 10357
imp 10286 10358
imp 10259 10359
+ 1551 1615
= 10361 1515
* 1675 539
s 10363
+ 10364 1
= 10365 7951
imp 10366 89
all 10367
imp 10368 89
+ 7956 10363
= 17 10370
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
imp 10369 10375
imp 10376 89
imp 10377 89
imp 7949 10378
imp 10379 89
imp 10380 89
imp 753 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
= 685 2355
imp 10390 89
all 10391
imp 10392 89
+ 2360 117
= 17 10394
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 10393 10399
imp 10400 89
imp 10401 89
imp 2352 10402
imp 10403 89
imp 10404 89
imp 753 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
= 8066 10202
= 6197 1515
imp 10415 89
all 10416
imp 10417 89
= 8065 0
imp 10418 10419
= 2908 2041
imp 10421 89
all 10422
imp 10423 89
= 6026 1638
= 1514 6289
imp 10426 89
all 10427
imp 10428 89
+ 6294 384
= 17 10430
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 10429 10435
imp 10436 89
imp 10437 89
imp 6287 10438
imp 10439 89
imp 10440 89
imp 753 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
+ 1543 799
* 59 10450
= 10451 17
imp 10452 89
imp 1612 10453
imp 10454 89
imp 10455 89
imp 6098 10456
imp 10457 89
imp 10458 89
imp 10449 10459
imp 10460 89
imp 10461 89
imp 10425 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10424 10476
imp 10477 89
imp 10420 10478
imp 10479 89
imp 10414 10480
imp 10413 10481
imp 8313 10482
imp 10389 10483
imp 10362 10484
all 10485
+ 1515 1551
= 10487 2041
= 685 2422
imp 10489 89
all 10490
imp 10491 89
+ 2427 117
= 17 10493
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 10492 10498
imp 10499 89
imp 10500 89
imp 2419 10501
imp 10502 89
imp 10503 89
imp 753 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
+ 2420 1
= 10513 2041
imp 10514 89
all 10515
imp 10516 89
= 10107 0
imp 10517 10518
= 3173 2259
imp 10520 89
all 10521
imp 10522 89
= 6242 2964
= 174 2742
imp 10525 89
all 10526
imp 10527 89
imp 10528 777
all 10529
all 10530
* 5799 5
s 10532
= 1514 10533
imp 10534 89
all 10535
imp 10536 89
* 1 10533
+ 10538 384
= 17 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 10537 10544
imp 10545 89
imp 10546 89
imp 10531 10547
imp 10548 89
imp 10549 89
imp 753 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
+ 1506 1543
* 59 10559
= 10560 17
imp 10561 89
imp 1612 10562
imp 10563 89
imp 10564 89
imp 6314 10565
imp 10566 89
imp 10567 89
imp 10558 10568
imp 10569 89
imp 10570 89
imp 10524 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10523 10585
imp 10586 89
imp 10519 10587
imp 10588 89
imp 10109 10589
imp 10512 10590
imp 8963 10591
imp 8371 10592
imp 10488 10593
all 10594
all 10595
= 3945 2259
imp 10597 89
all 10598
imp 10599 89
= 10139 0
imp 10600 10601
= 3314 1675
imp 10603 89
all 10604
imp 10605 89
+ 2964 117
= 10607 2929
= 582 10533
imp 10609 89
all 10610
imp 10611 89
+ 10538 132
= 17 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10612 10618
imp 10619 89
imp 10620 89
imp 10531 10621
imp 10622 89
imp 10623 89
imp 753 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
+ 1674 1506
* 59 10633
= 10634 17
imp 10635 89
imp 1612 10636
imp 10637 89
imp 10638 89
imp 10632 10639
imp 10640 89
imp 10641 89
imp 3991 10642
imp 10643 89
imp 10644 89
imp 10608 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 10606 10659
imp 10660 89
imp 10602 10661
imp 10662 89
imp 10141 10663
imp 1612 10664
imp 5697 10665
imp 8518 10666
imp 9105 10667
all 10668
all 10669
all 10670
= 2719 1675
imp 10672 89
all 10673
imp 10674 89
imp 10675 1276
= 3456 1638
imp 10677 89
all 10678
imp 10679 89
+ 2929 117
= 10681 2730
= 582 3966
imp 10683 89
all 10684
imp 10685 89
+ 3971 132
= 17 10687
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
imp 10686 10692
imp 10693 89
imp 10694 89
imp 3963 10695
imp 10696 89
imp 10697 89
imp 753 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 1708
imp 10707 89
imp 10708 89
imp 2770 10709
imp 10710 89
imp 10711 89
imp 10682 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10680 10726
imp 10727 89
imp 10676 10728
imp 10729 89
imp 1614 10730
imp 1612 10731
imp 5882 10732
imp 9231 10733
imp 10324 10734
all 10735
all 10736
all 10737
all 10738
= 1504 1638
= 4213 532
imp 10741 89
all 10742
imp 10743 89
imp 10744 1276
= 1622 2964
imp 10746 89
all 10747
imp 10748 89
= 1627 3334
imp 4260 1711
imp 10751 89
imp 10752 89
imp 10750 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10749 10767
imp 10768 89
imp 10745 10769
imp 10770 89
imp 1614 10771
imp 1612 10772
imp 1578 10773
imp 10449 10774
imp 10740 10775
all 10776
all 10777
all 10778
all 10779
all 10780
spec 1743 1615 3049
spec 10781 849 10782
spec 10739 2156 10783
spec 10671 583 10784
spec 10596 10173 10785
spec 10486 1586 10786
spec 10360 10170 10787
= 10258 1
+ 849 384
s 10790
+ 1615 532
s 10792
= 10793 198
refl 10791
law 10795
subst 10794 10790 539 3049 10796
+ 384 532
+ 51 10798
+ 51 10799
= 1 10793
= 10793 1
+ 10799 51
+ 532 539
+ 51 10804
+ 10805 51
= 10806 1
+ 10798 51
+ 51 10808
+ 10804 51
+ 51 10810
= 10811 236
= 10810 1
+ 51 532
+ 384 10814
+ 532 236
+ 51 1622
= 10816 10817
+ 539 8
+ 5 5264
= 10819 10820
all 10821
spec 34 384 3049
spec 10822 51 10823
spec 10818 532 10824
+ 532 51
+ 384 10826
+ 539 51
+ 532 10828
= 10829 1622
+ 1 539
= 5264 10831
spec 15 532 3049
spec 10832 51 10833
refl 10827
law 10835
subst 10830 10826 10814 10834 10836
+ 10804 1
+ 532 5264
= 10838 10839
+ 539 5
+ 10841 1
= 10842 10819
all 10843
spec 23 384 3049
spec 10844 532 10845
spec 10840 51 10846
subst 10813 10827 10815 10837 10847
subst 10813 10815 10799 10825 10848
refl 10809
law 10850
subst 10812 10808 10799 10849 10851
+ 10805 1
+ 51 10838
= 10853 10854
+ 51 5
+ 10856 1
+ 51 8
= 10857 10858
all 10859
spec 23 51 3049
spec 10860 10798 10861
spec 10855 51 10862
subst 10807 10809 10800 10852 10863
s 10799
= 1 10806
+ 10799 0
s 10867
+ 10805 0
s 10869
= 10870 198
add0 10799
law 10872
refl 10868
law 10874
subst 10871 10867 10799 10873 10875
addS 10799 0
law 10877
subst 10807 10868 10865 10876 10878
refl 10803
law 10880
subst 10866 10803 10865 10879 10881
= 10792 1
+ 10814 384
+ 51 539
+ 10885 532
= 10886 1
+ 51 8065
+ 51 10107
= 10889 236
spec 10832 384 10833
refl 10888
law 10892
subst 10890 8065 10798 10891 10893
+ 10885 1
+ 51 5264
= 10895 10896
spec 10860 532 10861
spec 10897 384 10898
subst 10887 10888 10799 10894 10899
+ 1 532
= 10792 10901
= 1615 1
= 1 10828
= 10828 1
+ 532 0
s 10906
+ 539 0
s 10908
= 10909 198
add0 532
law 10911
refl 10907
law 10913
subst 10910 10906 532 10912 10914
addS 532 0
law 10916
subst 10905 10907 849 10915 10917
refl 10826
law 10919
subst 10904 10826 849 10918 10920
subst 10903 10826 10814 10834 10921
refl 10790
law 10923
subst 10902 849 10814 10922 10924
subst 10883 10884 10799 10900 10925
subst 10794 10790 10799 10926 10796
subst 10802 10865 10803 10882 10927
subst 10802 10803 10800 10864 10928
subst 10801 10791 10800 10929 10796
+ 51 384
+ 10814 10931
+ 10885 10814
= 10933 1
+ 532 10931
+ 51 10935
+ 539 10814
+ 51 10937
= 10938 236
= 10937 1
+ 539 236
= 10941 10896
+ 710 8
+ 5 2914
= 10943 10944
all 10945
spec 34 532 3049
spec 10946 51 10947
spec 10942 384 10948
subst 10940 10888 10799 10894 10949
refl 10936
law 10951
subst 10939 10935 10799 10950 10952
spec 10897 10931 10898
subst 10934 10936 10800 10953 10954
+ 10814 583
+ 10885 849
= 10957 10895
= 849 1
+ 384 51
= 1622 10901
spec 15 384 3049
spec 10961 51 10962
= 1 10826
= 10826 1
+ 384 0
s 10966
= 10907 198
add0 384
law 10969
refl 10967
law 10971
subst 10968 10966 384 10970 10972
addS 384 0
law 10974
subst 10965 10967 583 10973 10975
refl 10960
law 10977
subst 10964 10960 583 10976 10978
subst 10959 10960 10931 10963 10979
refl 10956
law 10981
subst 10958 583 10931 10980 10982
+ 1 849
= 10258 10984
refl 10256
law 10986
subst 10985 849 10814 10922 10987
subst 10789 10956 10932 10983 10988
subst 10789 10932 10800 10955 10989
subst 10789 10800 10791 10930 10990
subst 10789 10791 1615 10797 10991
mp 10257 10788 10992
= 685 2261
imp 10994 89
all 10995
imp 10996 89
+ 2266 117
= 17 10998
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
imp 10997 11003
imp 11004 89
imp 11005 89
imp 2258 11006
imp 11007 89
imp 11008 89
imp 753 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
* 2259 117
s 11018
+ 11019 1
= 11020 2422
imp 11021 89
all 11022
imp 11023 89
+ 2427 11018
= 17 11025
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 11024 11030
imp 11031 89
imp 11032 89
imp 2419 11033
imp 11034 89
imp 11035 89
imp 753 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11017 11044
spec 889 539 3049
spec 11045 17 11046
mp 2068 11047 3049
mp 10255 10993 11048
= 685 2043
imp 11050 89
all 11051
imp 11052 89
+ 2048 117
= 17 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11053 11059
imp 11060 89
imp 11061 89
imp 2040 11062
imp 11063 89
imp 11064 89
imp 753 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
* 2041 117
s 11074
+ 11075 1
= 11076 2355
imp 11077 89
all 11078
imp 11079 89
+ 2360 11074
= 17 11081
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 11080 11086
imp 11087 89
imp 11088 89
imp 2352 11089
imp 11090 89
imp 11091 89
imp 753 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11073 11100
spec 889 532 3049
spec 11101 5 11102
mp 2092 11103 3049
mp 10228 11049 11104
= 685 1517
imp 11106 89
all 11107
imp 11108 89
+ 1522 117
= 17 11110
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 11109 11115
imp 11116 89
imp 11117 89
imp 1513 11118
imp 11119 89
imp 11120 89
imp 753 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
* 1515 117
s 11130
+ 11131 1
= 11132 2534
imp 11133 89
all 11134
imp 11135 89
+ 2539 11130
= 17 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11136 11142
imp 11143 89
imp 11144 89
imp 2531 11145
imp 11146 89
imp 11147 89
imp 753 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11129 11156
spec 889 384 3049
spec 11157 1 11158
mp 10076 11159 3049
mp 10201 11105 11160
* 10173 1586
* 11162 2448
= 11163 1
* 5 10170
* 11165 132
* 849 11166
* 1586 1
* 11168 117
* 583 11169
+ 11167 11170
* 17 1586
* 11172 384
* 1615 11173
* 10173 5
* 11175 132
* 849 11176
+ 11174 11177
= 11178 1
* 849 17
* 583 17
+ 11180 11181
* 1615 117
* 849 117
+ 11183 11184
* 198 117
= 11185 11186
= 1 710
= 1 10792
subst 11189 10790 539 3049 10924
refl 539
law 11191
subst 11188 539 10790 11190 11192
= 11185 1
* 17 384
* 17 532
+ 11195 11196
+ 17 11197
+ 17 11198
* 10791 17
* 10793 117
= 1 11201
= 11201 1
* 10800 17
+ 51 10805
* 11205 117
= 11206 1
* 51 17
* 10799 17
+ 11208 11209
* 51 117
* 10805 117
+ 11211 11212
= 11213 1
+ 17 11209
+ 117 11212
= 11216 118
= 11212 1
* 10798 17
+ 11208 11219
* 10804 117
+ 11211 11221
= 11222 1
+ 17 11219
+ 117 11221
= 11225 118
= 11221 1
* 384 17
* 532 17
+ 11228 11229
* 532 117
* 539 117
+ 11231 11232
= 11233 1
+ 11195 11229
* 117 532
+ 11236 11232
+ 11236 1
= 11237 11238
* 539 1
* 1 539
= 11240 11241
spec 66 532 3049
spec 11242 17 11243
refl 11235
law 11245
subst 11239 11229 11196 11244 11246
+ 1 11232
= 11233 11248
* 1 532
= 1310 11250
spec 66 384 3049
spec 11251 17 11252
refl 11230
law 11254
subst 11249 11228 11195 11253 11255
subst 11234 11235 11197 11247 11256
* 10804 1
+ 1310 11240
= 11258 11259
* 10841 1
+ 11240 59
= 11261 11262
all 11263
spec 80 384 3049
spec 11264 532 11265
spec 11260 17 11266
subst 11227 11230 11197 11257 11267
refl 11224
law 11269
subst 11226 11219 11197 11268 11270
+ 1 11221
= 11222 11272
spec 56 17 3049
refl 11220
law 11275
subst 11273 11208 17 11274 11276
subst 11223 11224 11198 11271 11277
* 10805 1
+ 55 11258
= 11279 11280
* 10856 1
+ 55 59
= 11282 11283
all 11284
spec 80 51 3049
spec 11285 10798 11286
spec 11281 17 11287
subst 11218 11220 11198 11278 11288
refl 11215
law 11290
subst 11217 11209 11198 11289 11291
+ 1 11212
= 11213 11293
refl 11210
law 11295
subst 11294 11208 17 11274 11296
subst 11214 11215 11199 11292 11297
* 11205 1
+ 55 11279
= 11299 11300
spec 11285 10799 11286
spec 11301 17 11302
subst 11207 11210 11199 11298 11303
* 1 117
= 11201 11305
refl 11200
law 11307
subst 11306 10791 10800 10929 11308
subst 11203 11204 11199 11304 11309
subst 11202 11200 11199 11310 11308
+ 17 11196
+ 17 11195
+ 11312 11313
* 117 539
+ 117 11315
+ 117 11236
+ 11316 11317
= 11318 1
+ 11196 11313
+ 17 11320
+ 11315 11317
+ 117 11322
= 11323 118
= 11322 1
+ 11196 11195
+ 17 11326
+ 11315 11236
+ 117 11328
= 11329 118
+ 11315 1
+ 1 11315
= 11331 11332
spec 15 11196 3049
spec 11333 11195 11334
refl 11327
law 11336
subst 11330 11326 11197 11335 11337
+ 11315 118
+ 117 11331
= 11339 11340
* 132 710
+ 11342 8
+ 11342 1
+ 5 11344
= 11343 11345
all 11346
spec 34 11196 3049
spec 11347 17 11348
spec 11341 11195 11349
subst 11325 11327 11198 11338 11350
refl 11321
law 11352
subst 11324 11320 11198 11351 11353
+ 11316 1
= 11355 11340
+ 5911 1
= 11357 7346
all 11358
spec 23 17 3049
spec 11359 11196 11360
spec 11356 11313 11361
subst 11319 11321 11199 11354 11362
+ 11312 11181
+ 11316 11184
= 11365 11355
= 11184 1
* 10931 17
* 10814 117
= 11369 1
+ 11208 11228
+ 11211 11231
= 11372 1
+ 17 11228
+ 117 11231
= 11375 118
refl 11374
law 11377
subst 11376 11228 11195 11253 11378
+ 1 11231
= 11372 11380
refl 11371
law 11382
subst 11381 11208 17 11274 11383
subst 11373 11374 11313 11379 11384
* 10814 1
+ 55 1310
= 11386 11387
spec 11285 384 11286
spec 11388 17 11389
subst 11370 11371 11313 11385 11390
= 11184 11305
refl 11181
law 11393
subst 11392 583 10931 10980 11394
subst 11367 11368 11313 11391 11395
refl 11364
law 11397
subst 11366 11181 11313 11396 11398
+ 1 11184
= 11185 11400
= 11183 1
* 10814 17
* 10885 117
= 11404 1
+ 11208 11229
+ 11211 11232
= 11407 1
+ 17 11229
+ 117 11232
= 11410 118
refl 11409
law 11412
subst 11411 11229 11196 11244 11413
= 11407 11248
refl 11406
law 11416
subst 11415 11208 17 11274 11417
subst 11408 11409 11312 11414 11418
* 10885 1
+ 55 11240
= 11420 11421
spec 11285 532 11286
spec 11422 17 11423
subst 11405 11406 11312 11419 11424
= 11183 11305
refl 11180
law 11427
subst 11426 849 10814 10922 11428
subst 11402 11403 11312 11425 11429
refl 11182
law 11431
subst 11401 11180 11312 11430 11432
subst 11194 11364 11314 11399 11433
subst 11194 11314 11199 11363 11434
subst 11194 11199 11200 11311 11435
subst 11187 10790 539 11193 11436
* 1615 1
+ 11438 11177
= 11439 11185
= 1 11173
+ 532 583
= 11442 539
imp 9031 1276
imp 8432 9949
imp 11445 89
imp 11446 89
imp 9037 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 9036 11461
imp 11462 89
imp 11444 11463
imp 11464 89
= 384 0
imp 2912 11466
* 59 799
= 11468 17
imp 11469 89
imp 1612 11470
imp 11471 89
imp 11472 89
imp 2991 11473
imp 11474 89
imp 11475 89
imp 2956 11476
imp 11477 89
imp 11478 89
imp 2920 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 2918 11493
imp 11494 89
imp 11467 11495
imp 11496 89
+ 539 849
= 11498 710
= 5469 2261
imp 11500 89
all 11501
imp 11502 89
+ 2266 532
= 17 11504
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
imp 11503 11509
imp 11510 89
imp 11511 89
imp 2258 11512
imp 11513 89
imp 11514 89
imp 753 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
* 70 384
= 11524 117
imp 10310 11525
imp 2068 11526
imp 11523 11527
imp 11499 11528
imp 11497 11529
= 532 0
imp 3177 11531
* 59 1543
= 11533 17
imp 11534 89
imp 1612 11535
imp 11536 89
imp 11537 89
imp 3244 11538
imp 11539 89
imp 11540 89
imp 3220 11541
imp 11542 89
imp 11543 89
imp 3185 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 3183 11558
imp 11559 89
imp 11532 11560
imp 11561 89
+ 710 1615
= 11563 799
= 1616 1677
imp 11565 89
all 11566
imp 11567 89
+ 1682 539
= 17 11569
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 11568 11574
imp 11575 89
imp 11576 89
imp 1673 11577
imp 11578 89
imp 11579 89
imp 753 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
= 8141 132
imp 10413 11589
imp 8000 11590
imp 11588 11591
imp 11564 11592
imp 11562 11593
all 11594
= 539 0
imp 3318 11596
* 59 1506
= 11598 17
imp 11599 89
imp 1612 11600
imp 11601 89
imp 11602 89
imp 3385 11603
imp 11604 89
imp 11605 89
imp 3361 11606
imp 11607 89
imp 11608 89
imp 3326 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 3324 11623
imp 11624 89
imp 11597 11625
imp 11626 89
+ 799 1551
= 11628 1543
imp 10512 6626
imp 1702 11630
imp 1665 11631
imp 11629 11632
imp 11627 11633
all 11634
all 11635
= 710 0
imp 3460 11637
* 59 1674
= 11639 17
imp 11640 89
imp 1612 11641
imp 11642 89
imp 11643 89
imp 3528 11644
imp 11645 89
imp 11646 89
imp 3504 11647
imp 11648 89
imp 11649 89
imp 3468 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 3466 11664
imp 11665 89
imp 11638 11666
imp 11667 89
imp 1612 1704
imp 5328 11669
imp 8432 11670
imp 9037 11671
imp 11668 11672
all 11673
all 11674
all 11675
= 3064 1674
imp 11677 89
all 11678
imp 11679 89
imp 11680 1276
+ 1674 1
= 11682 1637
imp 11683 89
all 11684
imp 11685 89
+ 1629 117
= 11687 2729
= 582 3479
imp 11689 89
all 11690
imp 11691 89
+ 3484 132
= 17 11693
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 11692 11698
imp 11699 89
imp 11700 89
imp 3476 11701
imp 11702 89
imp 11703 89
imp 753 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 11712 1708
imp 11713 89
imp 11714 89
imp 3108 11715
imp 11716 89
imp 11717 89
imp 11688 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11686 11732
imp 11733 89
imp 11681 11734
imp 11735 89
imp 2991 1973
imp 2956 11737
imp 2920 11738
imp 11736 11739
all 11740
all 11741
all 11742
all 11743
= 4919 532
imp 11745 89
all 11746
imp 11747 89
imp 11748 1276
= 1622 1666
imp 11750 89
all 11751
imp 11752 89
= 1627 2921
imp 4963 1711
imp 11755 89
imp 11756 89
imp 11754 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
imp 11753 11771
imp 11772 89
imp 11749 11773
imp 11774 89
= 1504 1637
imp 3220 1974
imp 11776 11777
imp 11775 11778
all 11779
all 11780
all 11781
all 11782
all 11783
spec 1983 539 3049
spec 11784 532 11785
spec 11744 132 11786
spec 11676 583 11787
spec 11636 17 11788
spec 11595 5 11789
spec 11530 10170 11790
mp 11465 11791 3049
= 11498 1
subst 11189 10790 10799 10926 10924
= 11498 5264
refl 11442
law 11796
subst 11795 583 10931 10980 11797
subst 11793 10935 10799 10950 11798
subst 11793 10799 10790 11794 11799
subst 11793 10790 539 3049 11800
mp 11443 11792 11801
mp 2068 11802 3049
mp 2092 11803 3049
mp 10201 11804 11160
refl 11166
law 11806
subst 11441 11166 17 11805 11807
* 849 1
+ 11183 11809
= 11810 11185
= 1 11176
= 10790 539
imp 9065 6618
imp 8432 6633
imp 11815 89
imp 11816 89
imp 9071 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 9070 11831
imp 11832 89
imp 11814 11833
imp 11834 89
= 2908 1551
imp 11836 89
all 11837
imp 11838 89
imp 11839 1276
= 5806 799
imp 11841 89
all 11842
imp 11843 89
= 5811 1674
imp 5882 1708
imp 11846 89
imp 11847 89
imp 2956 11848
imp 11849 89
imp 11850 89
imp 11845 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11844 11865
imp 11866 89
imp 11840 11867
imp 11868 89
= 10792 710
* 10311 132
= 11871 117
imp 11129 11872
imp 10255 11873
imp 11523 11874
imp 11870 11875
imp 11869 11876
= 3173 1515
imp 11878 89
all 11879
imp 11880 89
imp 11881 11466
= 2908 1543
imp 11883 89
all 11884
imp 11885 89
= 6026 1637
imp 6098 11473
imp 11888 89
imp 11889 89
imp 3220 11890
imp 11891 89
imp 11892 89
imp 11887 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
imp 11886 11907
imp 11908 89
imp 11882 11909
imp 11910 89
+ 1551 539
= 11912 799
= 2093 132
imp 11073 11914
imp 8313 11915
imp 11588 11916
imp 11913 11917
imp 11911 11918
all 11919
= 3314 2041
imp 11921 89
all 11922
imp 11923 89
imp 11924 11531
= 3173 1506
imp 11926 89
all 11927
imp 11928 89
= 6242 1666
imp 6314 11538
imp 11931 89
imp 11932 89
imp 3361 11933
imp 11934 89
imp 11935 89
imp 11930 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11929 11950
imp 11951 89
imp 11925 11952
imp 11953 89
+ 1515 710
= 11955 1543
imp 11017 8142
imp 8963 11957
imp 1665 11958
imp 11956 11959
imp 11954 11960
all 11961
all 11962
= 3456 2259
imp 11964 89
all 11965
imp 11966 89
imp 11967 11596
= 3314 1674
imp 11969 89
all 11970
imp 11971 89
= 10607 1629
imp 10632 11603
imp 11974 89
imp 11975 89
imp 3504 11976
imp 11977 89
imp 11978 89
imp 11973 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11972 11993
imp 11994 89
imp 11968 11995
imp 11996 89
imp 1612 6626
imp 5697 11998
imp 8432 11999
imp 9071 12000
imp 11997 12001
all 12002
all 12003
all 12004
= 3064 1675
imp 12006 89
all 12007
imp 12008 89
imp 12009 1276
= 3456 1637
imp 12011 89
all 12012
imp 12013 89
= 10681 2729
imp 3108 10709
imp 12016 89
imp 12017 89
imp 12015 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12014 12032
imp 12033 89
imp 12010 12034
imp 12035 89
imp 5882 1973
imp 2956 12037
imp 11845 12038
imp 12036 12039
all 12040
all 12041
all 12042
all 12043
spec 11784 849 11785
spec 12044 117 12045
spec 12005 384 12046
spec 11963 17 12047
spec 11920 1586 12048
spec 11877 1 12049
mp 11835 12050 3049
mp 11813 12051 3049
mp 2068 12052 3049
mp 10228 12053 11104
mp 10076 12054 3049
refl 11169
law 12056
subst 11812 11169 17 12055 12057
subst 11811 17 11169 12058 11432
subst 11440 17 11166 11808 12059
subst 11179 11182 10173 11437 12060
* 5 117
* 1 12062
* 117 384
* 5 12064
* 1 12065
* 384 532
* 117 12067
* 5 12068
* 1 12069
* 5 11236
* 1 12071
* 5 132
* 1 12073
* 132 384
* 5 12075
* 1 12076
* 132 12067
* 5 12078
* 1 12079
* 132 532
* 5 12081
* 1 12082
+ 12080 12083
+ 12077 12084
+ 12074 12085
+ 12072 12086
+ 12070 12087
+ 12066 12088
+ 12063 12089
= 1 11178
+ 12070 12072
+ 12066 12092
+ 12063 12093
+ 12086 12094
* 5 11195
* 17 12067
* 5 12097
* 532 539
* 384 12099
* 17 12100
* 5 12101
* 384 539
* 17 12103
* 5 12104
+ 12102 12105
+ 12098 12106
+ 12096 12107
* 17 132
* 5 12109
* 17 12081
* 5 12111
* 132 12099
* 17 12113
* 5 12114
* 132 539
* 17 12116
* 5 12117
+ 12115 12118
+ 12112 12119
+ 12110 12120
+ 12108 12121
= 12122 1
+ 12072 12085
+ 12070 12124
+ 12066 12125
+ 12063 12126
+ 12074 12127
+ 12118 12107
+ 12115 12129
+ 12112 12130
+ 12110 12131
+ 12096 12132
= 12133 1
+ 12074 12126
+ 12063 12135
+ 12096 12131
+ 12110 12137
+ 12110 1
= 12138 12139
= 12137 1
+ 12074 12125
+ 12066 12142
+ 12096 12130
+ 12112 12144
+ 12112 1
= 12145 12146
= 12144 1
+ 12074 12124
+ 12070 12149
+ 12096 12129
+ 12115 12151
+ 12115 1
= 12152 12153
+ 12118 1
+ 12096 12155
+ 12096 1
+ 12118 12157
= 12156 12158
* 17 11236
+ 12160 8
+ 12160 1
+ 5 12162
= 12161 12163
all 12164
spec 34 12074 3049
spec 12165 12072 12166
spec 12159 12085 12167
refl 12150
law 12169
subst 12154 12149 12087 12168 12170
+ 12096 12153
+ 12115 12157
= 12172 12173
spec 12165 12070 12166
spec 12174 12124 12175
subst 12148 12150 12088 12171 12176
refl 12143
law 12178
subst 12147 12142 12088 12177 12179
+ 12096 12146
+ 12112 12157
= 12181 12182
spec 12165 12066 12166
spec 12183 12125 12184
subst 12141 12143 12089 12180 12185
refl 12136
law 12187
subst 12140 12135 12089 12186 12188
+ 12096 12139
+ 12110 12157
= 12190 12191
spec 12165 12063 12166
spec 12192 12126 12193
subst 12134 12136 12090 12189 12194
+ 12085 12094
+ 12074 12196
+ 12107 12121
+ 12096 12198
= 12199 12157
= 12198 1
+ 12072 12084
+ 12070 12202
+ 12066 12203
+ 12063 12204
+ 12077 12205
+ 12118 12106
+ 12115 12207
+ 12112 12208
+ 12110 12209
+ 12098 12210
= 12211 1
+ 12077 12204
+ 12063 12213
+ 12098 12209
+ 12110 12215
= 12216 12139
= 12215 1
+ 12077 12203
+ 12066 12219
+ 12098 12208
+ 12112 12221
= 12222 12146
= 12221 1
+ 12077 12202
+ 12070 12225
+ 12098 12207
+ 12115 12227
= 12228 12153
+ 12098 12155
+ 12098 1
+ 12118 12231
= 12230 12232
* 117 12099
* 17 12234
+ 12235 8
+ 12235 1
+ 5 12237
= 12236 12238
all 12239
spec 34 12077 3049
spec 12240 12072 12241
spec 12233 12084 12242
refl 12226
law 12244
subst 12229 12225 12124 12243 12245
+ 12098 12153
+ 12115 12231
= 12247 12248
spec 12240 12070 12241
spec 12249 12202 12250
subst 12224 12226 12125 12246 12251
refl 12220
law 12253
subst 12223 12219 12125 12252 12254
+ 12098 12146
+ 12112 12231
= 12256 12257
spec 12240 12066 12241
spec 12258 12203 12259
subst 12218 12220 12126 12255 12260
refl 12214
law 12262
subst 12217 12213 12126 12261 12263
+ 12098 12139
+ 12110 12231
= 12265 12266
spec 12240 12063 12241
spec 12267 12204 12268
subst 12212 12214 12127 12264 12269
+ 12084 12094
+ 12077 12271
+ 12106 12121
+ 12098 12273
= 12274 12231
= 12273 1
+ 12072 12083
+ 12070 12277
+ 12066 12278
+ 12063 12279
+ 12080 12280
+ 12118 12105
+ 12115 12282
+ 12112 12283
+ 12110 12284
+ 12102 12285
= 12286 1
+ 12080 12279
+ 12063 12288
+ 12102 12284
+ 12110 12290
= 12291 12139
= 12290 1
+ 12080 12278
+ 12066 12294
+ 12102 12283
+ 12112 12296
= 12297 12146
= 12296 1
+ 12080 12277
+ 12070 12300
+ 12102 12282
+ 12115 12302
= 12303 12153
+ 12102 12155
+ 12102 1
+ 12118 12306
= 12305 12307
* 539 710
* 532 12309
* 117 12310
* 17 12311
+ 12312 8
+ 12312 1
+ 5 12314
= 12313 12315
all 12316
spec 34 12080 3049
spec 12317 12072 12318
spec 12308 12083 12319
refl 12301
law 12321
subst 12304 12300 12202 12320 12322
+ 12102 12153
+ 12115 12306
= 12324 12325
spec 12317 12070 12318
spec 12326 12277 12327
subst 12299 12301 12203 12323 12328
refl 12295
law 12330
subst 12298 12294 12203 12329 12331
+ 12102 12146
+ 12112 12306
= 12333 12334
spec 12317 12066 12318
spec 12335 12278 12336
subst 12293 12295 12204 12332 12337
refl 12289
law 12339
subst 12292 12288 12204 12338 12340
+ 12102 12139
+ 12110 12306
= 12342 12343
spec 12317 12063 12318
spec 12344 12279 12345
subst 12287 12289 12205 12341 12346
+ 12083 12094
+ 12080 12348
+ 12105 12121
+ 12102 12350
= 12351 12306
= 12350 1
+ 12083 12093
+ 12063 12354
+ 12105 12120
+ 12110 12356
= 12357 12139
= 12356 1
+ 12083 12092
+ 12066 12360
+ 12105 12119
+ 12112 12362
= 12363 12146
= 12362 1
+ 12083 12072
+ 12070 12366
+ 12105 12118
+ 12115 12368
= 12369 12153
+ 12105 1
+ 1 12105
= 12371 12372
spec 15 12083 3049
spec 12373 12072 12374
refl 12367
law 12376
subst 12370 12366 12277 12375 12377
+ 12105 12153
+ 12115 12371
= 12379 12380
* 532 710
* 117 12382
* 17 12383
+ 12384 8
+ 12384 1
+ 5 12386
= 12385 12387
all 12388
spec 34 12083 3049
spec 12389 12070 12390
spec 12381 12072 12391
subst 12365 12367 12278 12378 12392
refl 12361
law 12394
subst 12364 12360 12278 12393 12395
+ 12105 12146
+ 12112 12371
= 12397 12398
spec 12389 12066 12390
spec 12399 12092 12400
subst 12359 12361 12279 12396 12401
refl 12355
law 12403
subst 12358 12354 12279 12402 12404
+ 12105 12139
+ 12110 12371
= 12406 12407
spec 12389 12063 12390
spec 12408 12093 12409
subst 12353 12355 12280 12405 12410
refl 12349
law 12412
subst 12352 12348 12280 12411 12413
+ 12106 1
+ 12102 12371
= 12415 12416
+ 12312 5
+ 12418 1
= 12419 12313
all 12420
spec 23 12080 3049
spec 12421 12083 12422
spec 12417 12094 12423
subst 12276 12349 12281 12414 12424
subst 12276 12281 12205 12347 12425
refl 12272
law 12427
subst 12275 12271 12205 12426 12428
+ 12107 1
+ 12098 12415
= 12430 12431
+ 12235 5
+ 12433 1
= 12434 12236
all 12435
spec 23 12077 3049
spec 12436 12084 12437
spec 12432 12094 12438
subst 12201 12272 12206 12429 12439
subst 12201 12206 12127 12270 12440
refl 12197
law 12442
subst 12200 12196 12127 12441 12443
+ 12108 1
+ 12096 12430
= 12445 12446
+ 12160 5
+ 12448 1
= 12449 12161
all 12450
spec 23 12074 3049
spec 12451 12085 12452
spec 12447 12094 12453
subst 12123 12197 12128 12444 12454
subst 12123 12128 12090 12195 12455
+ 12086 11170
+ 12108 11177
= 12458 12445
= 11177 1
+ 12063 12072
* 10931 12461
+ 12110 12118
* 10814 12463
= 12464 1
+ 12066 12070
+ 12461 12466
+ 12112 12115
+ 12463 12468
= 12469 1
+ 12072 12466
+ 12063 12471
+ 12118 12468
+ 12110 12473
= 12474 12139
= 12473 1
+ 12072 12070
+ 12066 12477
+ 12118 12115
+ 12112 12479
= 12480 12146
+ 1 12118
= 12155 12482
spec 15 12072 3049
spec 12483 12070 12484
refl 12478
law 12486
subst 12481 12477 12092 12485 12487
+ 12118 12146
+ 12112 12155
= 12489 12490
* 384 710
* 117 12492
* 17 12493
+ 12494 8
+ 12494 1
+ 5 12496
= 12495 12497
all 12498
spec 34 12072 3049
spec 12499 12066 12500
spec 12491 12070 12501
subst 12476 12478 12093 12488 12502
refl 12472
law 12504
subst 12475 12471 12093 12503 12505
+ 12463 1
+ 12110 12155
= 12507 12508
* 17 12064
+ 12510 5
+ 12511 1
+ 12510 8
= 12512 12513
all 12514
spec 23 12063 3049
spec 12515 12072 12516
spec 12509 12466 12517
subst 12470 12472 12094 12506 12518
* 51 12461
* 384 12461
+ 12520 12521
* 51 12463
* 532 12463
+ 12523 12524
= 12525 1
+ 12461 12521
+ 12463 12524
= 12528 12507
= 12524 1
* 384 12063
* 384 12072
+ 12531 12532
* 532 12110
* 532 12118
+ 12534 12535
= 12536 1
+ 12066 12532
+ 12112 12535
= 12539 12146
= 12535 1
* 384 12071
* 1 12542
* 532 12117
* 5 12544
= 12545 59
= 12544 1
* 384 11236
* 5 12548
* 532 12116
* 17 12550
= 12551 70
= 12550 1
* 12064 532
* 12081 1
* 132 1310
= 12555 12556
* 1150 1
* 384 59
= 12558 12559
all 12560
spec 86 117 3049
spec 12561 384 12562
spec 12557 532 12563
* 384 117
* 12565 532
* 532 132
* 12567 539
= 12568 11241
spec 11251 117 11252
refl 12566
law 12571
subst 12569 12565 12064 12570 12572
= 1 12568
* 12567 1
* 532 980
= 12575 12576
* 539 5
* 12578 1
* 539 59
= 12579 12580
all 12581
spec 86 384 3049
spec 12582 117 12583
spec 12577 532 12584
subst 12574 12566 12548 12585 12572
subst 12553 12566 12554 12573 12586
subst 12553 12554 12068 12564 12587
refl 12549
law 12589
subst 12552 12548 12068 12588 12590
* 5 384
* 12592 11236
* 11196 1
* 17 1310
= 12594 12595
* 153 1
* 117 59
= 12597 12598
all 12599
spec 86 5 3049
spec 12600 384 12601
spec 12596 11236 12602
* 1150 11236
* 11229 12116
* 1 12116
= 12605 12606
spec 11251 5 11252
refl 12604
law 12609
subst 12607 1150 12592 12608 12610
= 1 12605
* 11229 1
* 532 70
= 12613 12614
spec 12582 5 12583
spec 12615 11236 12616
subst 12612 12604 12542 12617 12610
subst 12547 12604 12593 12611 12618
subst 12547 12593 12549 12603 12619
subst 12547 12549 12069 12591 12620
refl 12543
law 12622
subst 12546 12542 12069 12621 12623
* 1 384
* 12625 12071
* 5 532
* 12627 1
* 5 1310
= 12628 12629
spec 86 1 3049
spec 85 384 12631
spec 12630 12071 12632
* 1153 12071
* 1308 12117
* 1 12117
= 12635 12636
spec 11251 1 11252
refl 12634
law 12639
subst 12637 1153 12625 12638 12640
= 1 12635
* 1308 1
* 532 59
= 12643 12644
spec 12582 1 12583
spec 12645 12071 12646
subst 12642 12634 12532 12647 12640
subst 12541 12634 12626 12641 12648
subst 12541 12626 12543 12633 12649
subst 12541 12543 12070 12624 12650
refl 12538
law 12652
subst 12540 12532 12070 12651 12653
+ 1 12535
= 12536 12655
= 12534 1
* 384 12062
* 1 12658
* 532 12109
* 5 12660
= 12661 59
= 12660 1
* 5 12565
* 17 12567
= 12665 70
refl 12664
law 12667
subst 12666 12565 12064 12570 12668
* 12592 117
spec 12596 117 12602
* 1150 117
* 11229 132
* 1 132
= 12673 12674
refl 12672
law 12676
subst 12675 1150 12592 12608 12677
= 1 12673
spec 12615 117 12616
subst 12679 12672 12658 12680 12677
subst 12663 12672 12670 12678 12681
subst 12663 12670 12664 12671 12682
subst 12663 12664 12065 12669 12683
refl 12659
law 12685
subst 12662 12658 12065 12684 12686
* 12625 12062
spec 12630 12062 12632
* 1153 12062
* 1308 12109
* 1 12109
= 12691 12692
refl 12690
law 12694
subst 12693 1153 12625 12638 12695
= 1 12691
spec 12645 12062 12646
subst 12697 12690 12531 12698 12695
subst 12657 12690 12688 12696 12699
subst 12657 12688 12659 12689 12700
subst 12657 12659 12066 12687 12701
refl 12533
law 12703
subst 12656 12531 12066 12702 12704
subst 12537 12538 12466 12654 12705
* 532 12139
+ 12534 1310
= 12707 12708
* 539 8
+ 12578 11240
= 12710 12711
all 12712
spec 74 384 3049
spec 12713 12063 12714
spec 12709 12072 12715
subst 12530 12533 12466 12706 12716
refl 12527
law 12718
subst 12529 12521 12466 12717 12719
+ 1 12524
= 12525 12721
= 12523 1
* 51 12063
* 51 12072
+ 12724 12725
* 51 12110
* 51 12118
+ 12727 12728
= 12729 1
+ 12063 12725
+ 12110 12728
= 12732 12139
spec 56 12072 3049
refl 12731
law 12735
subst 12733 12725 12072 12734 12736
+ 1 12728
= 12729 12738
spec 56 12063 3049
refl 12726
law 12741
subst 12739 12724 12063 12740 12742
subst 12730 12731 12461 12737 12743
* 51 12139
+ 12727 55
= 12745 12746
* 51 8
+ 739 55
= 12748 12749
all 12750
spec 74 51 3049
spec 12751 12063 12752
spec 12747 12072 12753
subst 12723 12726 12461 12744 12754
refl 12522
law 12756
subst 12722 12520 12461 12755 12757
subst 12526 12527 12467 12720 12758
spec 11388 12461 11389
subst 12465 12522 12467 12759 12760
subst 12465 12467 12094 12519 12761
* 10931 11169
* 10814 11176
= 12764 11386
= 11176 1
* 1 12627
+ 64 12767
* 12768 117
* 5 17
* 17 539
* 5 12771
+ 12770 12772
* 12773 132
= 12774 1
* 64 117
* 12767 117
+ 12776 12777
* 12770 132
* 12772 132
+ 12779 12780
= 12781 1
+ 12063 12777
+ 12110 12780
= 12784 12139
= 12780 1
* 12627 117
* 1 12787
* 12771 132
* 5 12789
= 12790 59
= 12789 1
* 5 11231
* 539 132
* 17 12794
= 12795 70
spec 11242 117 11243
refl 12793
law 12798
subst 12796 11231 11236 12797 12799
* 12771 1
* 17 11240
= 12801 12802
spec 12600 532 12601
spec 12803 117 12804
subst 12792 12793 12071 12800 12805
refl 12788
law 12807
subst 12791 12787 12071 12806 12808
* 12772 1
* 5 12801
= 12810 12811
spec 85 12627 12631
spec 12812 117 12813
subst 12786 12788 12072 12809 12814
refl 12783
law 12816
subst 12785 12777 12072 12815 12817
+ 1 12780
= 12781 12819
* 12770 1
* 5 70
= 12821 12822
spec 85 5 12631
spec 12823 117 12824
refl 12778
law 12826
subst 12820 12776 12063 12825 12827
subst 12782 12783 12461 12818 12828
* 12773 1
+ 12821 12810
= 12830 12831
* 17 117
+ 12833 5
* 12834 1
* 12833 1
+ 12836 59
= 12835 12837
all 12838
spec 80 64 3049
spec 12839 12767 12840
spec 12832 117 12841
subst 12775 12778 12461 12829 12842
= 11176 12674
= 11175 1
+ 5 12627
* 12846 1
+ 17 12771
* 12848 5
= 12849 1
+ 59 12628
* 12771 5
+ 69 12852
= 12853 1
+ 64 12628
+ 12770 12852
+ 12770 1
= 12856 12857
= 12852 1
* 5 11250
* 5 539
* 17 12861
= 12862 1
* 64 532
spec 12823 532 12824
* 69 539
= 12866 11241
* 1 17
= 70 12868
spec 66 5 3049
spec 12869 1 12870
refl 8141
law 12872
subst 12867 59 64 12871 12873
= 1 12866
spec 12600 1 12601
spec 84 532 12876
subst 12875 8141 12860 12877 12873
subst 12863 8141 12864 12874 12878
subst 12863 12864 12767 12865 12879
* 17 12578
= 12881 70
spec 11242 1 11243
refl 12629
law 12884
subst 12882 1310 11250 12883 12885
spec 12803 1 12804
subst 12859 12629 12860 12886 12887
subst 12859 12860 12767 12880 12888
refl 12855
law 12890
subst 12858 12628 12767 12889 12891
+ 1 12852
= 12853 12893
refl 12851
law 12895
subst 12894 59 64 12871 12896
subst 12854 12855 12768 12892 12897
* 12848 1
+ 70 12801
= 12899 12900
* 140 1
+ 258 59
= 12902 12903
all 12904
spec 80 5 3049
spec 12905 12627 12906
spec 12901 1 12907
subst 12850 12851 12768 12898 12908
= 11175 64
= 10173 1
* 10814 5
* 10885 17
= 12913 1
+ 739 1308
* 539 17
+ 11208 12916
= 12917 1
+ 5 1308
+ 17 12916
= 12920 25
spec 11242 5 11243
refl 12919
law 12923
subst 12921 1308 12627 12922 12924
+ 1 12916
= 12917 12926
spec 56 5 3049
refl 12915
law 12929
subst 12927 739 5 12928 12930
subst 12918 12919 12846 12925 12931
spec 11422 5 11423
subst 12914 12915 12846 12932 12933
= 10173 12868
refl 1586
law 12936
subst 12935 849 10814 10922 12937
subst 12911 12912 12846 12934 12938
refl 11168
law 12940
subst 12910 1586 12846 12939 12941
subst 12845 12847 12768 12909 12942
subst 12844 11168 12768 12943 12057
subst 12766 12769 12461 12843 12944
refl 12763
law 12946
subst 12765 11169 12461 12945 12947
* 1 11176
= 11177 12949
refl 11170
law 12951
subst 12950 583 10931 10980 12952
subst 12460 12763 12462 12948 12953
subst 12460 12462 12094 12762 12954
refl 12457
law 12956
subst 12459 11170 12094 12955 12957
+ 1 11177
= 11178 12959
= 11174 1
+ 12074 12077
* 10814 12962
+ 12096 12098
* 10885 12964
= 12965 1
+ 12962 12084
+ 12964 1
+ 12096 12231
= 12968 12969
spec 12451 12077 12452
spec 12970 12084 12971
* 51 12962
* 532 12962
+ 12973 12974
* 51 12964
* 539 12964
+ 12976 12977
= 12978 1
+ 12962 12974
+ 12964 12977
= 12981 12968
= 12977 1
+ 12083 12080
spec 12373 12080 12374
* 532 12074
* 532 12077
+ 12986 12987
* 539 12096
* 539 12098
+ 12989 12990
= 12991 1
+ 12083 12987
+ 12105 12990
= 12994 12371
= 12990 1
* 532 12076
* 1 12997
* 539 12097
* 5 12999
= 13000 59
= 12999 1
* 532 12075
* 5 13003
* 539 12067
* 17 13005
= 13006 70
= 13005 1
* 532 384
* 132 13009
* 539 532
* 384 13011
= 13012 1153
spec 11242 384 11243
refl 13010
law 13015
subst 13013 13009 12067 13014 13016
* 12081 384
* 12103 1
* 384 11240
= 13019 13020
all 12645
spec 86 132 3049
spec 13022 532 13023
spec 13021 384 13024
* 12567 384
* 539 384
* 13027 532
= 13028 11250
spec 11242 132 11243
refl 13026
law 13031
subst 13029 12567 12081 13030 13032
= 1 13028
* 13027 1
* 539 1153
= 13035 13036
* 710 5
* 13038 1
* 710 59
= 13039 13040
all 13041
spec 86 532 3049
spec 13042 132 13043
spec 13037 384 13044
subst 13034 13026 13003 13045 13032
subst 13008 13026 13018 13033 13046
subst 13008 13018 13010 13025 13047
subst 13008 13010 12078 13017 13048
refl 13004
law 13050
subst 13007 13003 12078 13049 13051
* 12627 12075
spec 12803 12075 12804
* 1308 12075
* 12916 12067
* 1 12067
= 13056 13057
refl 13055
law 13059
subst 13058 1308 12627 12922 13060
= 1 13056
* 12916 1
* 539 70
= 13063 13064
spec 13042 5 13043
spec 13065 12075 13066
subst 13062 13055 12997 13067 13060
subst 13002 13055 13053 13061 13068
subst 13002 13053 13004 13054 13069
subst 13002 13004 12079 13052 13070
refl 12998
law 13072
subst 13001 12997 12079 13071 13073
* 11250 12076
* 12861 1
* 5 11240
= 13076 13077
spec 85 532 12631
spec 13078 12076 13079
* 1310 12076
* 12578 12097
* 1 12097
= 13082 13083
refl 13081
law 13085
subst 13084 1310 11250 12883 13086
= 1 13082
spec 13042 1 13043
spec 12581 12076 13089
subst 13088 13081 12987 13090 13086
subst 12996 13081 13075 13087 13091
subst 12996 13075 12998 13080 13092
subst 12996 12998 12080 13074 13093
refl 12993
law 13095
subst 12995 12987 12080 13094 13096
+ 1 12990
= 12991 13098
= 12989 1
* 532 12073
* 1 13101
* 539 11195
* 5 13103
= 13104 59
= 13103 1
* 5 12567
* 17 13027
= 13108 70
refl 13107
law 13110
subst 13109 12567 12081 13030 13111
* 12627 132
spec 12803 132 12804
* 1308 132
* 12916 384
= 13116 12625
refl 13115
law 13118
subst 13117 1308 12627 12922 13119
= 1 13116
spec 13065 132 13066
subst 13121 13115 13101 13122 13119
subst 13106 13115 13113 13120 13123
subst 13106 13113 13107 13114 13124
subst 13106 13107 12082 13112 13125
refl 13102
law 13127
subst 13105 13101 12082 13126 13128
* 11250 12073
spec 13078 12073 13079
* 1310 12073
* 12578 11195
* 1 11195
= 13133 13134
refl 13132
law 13136
subst 13135 1310 11250 12883 13137
= 1 13133
spec 12581 12073 13089
subst 13139 13132 12986 13140 13137
subst 13100 13132 13130 13138 13141
subst 13100 13130 13102 13131 13142
subst 13100 13102 12083 13129 13143
refl 12988
law 13145
subst 13099 12986 12083 13144 13146
subst 12992 12993 12984 13097 13147
* 539 12157
+ 12989 11240
= 13149 13150
* 710 8
* 710 1
+ 13038 13153
= 13152 13154
all 13155
spec 74 532 3049
spec 13156 12074 13157
spec 13151 12077 13158
subst 12983 12988 12984 13148 13159
subst 12983 12984 12084 12985 13160
refl 12980
law 13162
subst 12982 12974 12084 13161 13163
+ 1 12977
= 12978 13165
= 12976 1
* 51 12074
* 51 12077
+ 13168 13169
* 51 12096
* 51 12098
+ 13171 13172
= 13173 1
+ 12074 13169
+ 12096 13172
= 13176 12157
spec 56 12077 3049
refl 13175
law 13179
subst 13177 13169 12077 13178 13180
+ 1 13172
= 13173 13182
spec 56 12074 3049
refl 13170
law 13185
subst 13183 13168 12074 13184 13186
subst 13174 13175 12962 13181 13187
* 51 12157
+ 13171 55
= 13189 13190
spec 12751 12074 12752
spec 13191 12077 13192
subst 13167 13170 12962 13188 13193
refl 12975
law 13195
subst 13166 12973 12962 13194 13196
subst 12979 12980 12967 13164 13197
spec 11422 12962 11423
subst 12966 12975 12967 13198 13199
subst 12966 12967 12086 12972 13200
* 10814 11166
* 10885 11173
= 13203 11420
= 11173 1
* 1 12592
+ 64 13206
* 13207 132
* 5 11196
+ 12770 13209
* 13210 384
= 13211 1
* 64 132
* 13206 132
+ 13213 13214
* 12770 384
* 13209 384
+ 13216 13217
= 13218 1
+ 12074 13214
+ 12096 13217
= 13221 12157
= 13217 1
* 12592 132
* 1 13224
* 11196 384
* 5 13226
= 13227 59
= 13226 1
* 384 132
* 5 13230
* 17 13009
= 13232 70
spec 11251 132 11252
refl 13231
law 13235
subst 13233 13230 12075 13234 13236
spec 12596 132 12602
subst 13229 13231 12076 13237 13238
refl 13225
law 13240
subst 13228 13224 12076 13239 13241
* 13209 1
* 5 12594
= 13243 13244
spec 85 12592 12631
spec 13245 132 13246
subst 13223 13225 12077 13242 13247
refl 13220
law 13249
subst 13222 13214 12077 13248 13250
+ 1 13217
= 13218 13252
spec 12823 132 12824
refl 13215
law 13255
subst 13253 13213 12074 13254 13256
subst 13219 13220 12962 13251 13257
* 13210 1
+ 12821 13243
= 13259 13260
spec 12839 13206 12840
spec 13261 132 13262
subst 13212 13215 12962 13258 13263
= 11173 12625
= 11172 1
+ 1 12625
* 5 13267
* 17 12846
= 13269 1
* 5 12625
+ 59 13271
* 17 12627
+ 69 13273
= 13274 1
+ 64 13271
+ 12770 13273
= 13277 12857
= 13273 1
* 64 384
spec 12823 384 12824
* 69 532
= 13282 11250
refl 2093
law 13284
subst 13283 59 64 12871 13285
= 1 13282
spec 84 384 12876
subst 13287 2093 13271 13288 13285
subst 13279 2093 13280 13286 13289
subst 13279 13280 13206 13281 13290
refl 13276
law 13292
subst 13278 13271 13206 13291 13293
+ 1 13273
= 13274 13295
refl 13272
law 13297
subst 13296 59 64 12871 13298
subst 13275 13276 13207 13294 13299
* 117 8
+ 153 258
= 13301 13302
all 13303
spec 74 5 3049
spec 13304 1 13305
spec 72 12625 13306
subst 13270 13272 13207 13300 13307
= 11172 70
= 1586 1
* 10931 1
= 12912 1
+ 55 1153
= 12915 1
+ 1 1153
= 12919 8
refl 13315
law 13317
subst 13316 1153 12625 12638 13318
+ 1 1308
= 12915 13320
spec 56 1 3049
refl 13313
law 13323
subst 13321 55 1 13322 13324
subst 13314 13315 13267 13319 13325
spec 11388 1 11389
subst 13312 13313 13267 13326 13327
= 1586 64
refl 10170
law 13330
subst 13329 583 10931 10980 13331
subst 13310 13311 13267 13328 13332
refl 11165
law 13334
subst 13309 10170 13267 13333 13335
subst 13266 13268 13207 13308 13336
subst 13265 11165 13207 13337 11807
subst 13205 13208 12962 13264 13338
refl 13202
law 13340
subst 13204 11166 12962 13339 13341
* 1 11173
= 11174 13343
refl 11167
law 13345
subst 13344 849 10814 10922 13346
subst 12961 13202 12963 13342 13347
subst 12961 12963 12086 13201 13348
refl 11171
law 13350
subst 12960 11167 12086 13349 13351
subst 11179 12457 12095 12958 13352
subst 11179 12095 12090 12456 13353
subst 12091 11171 12090 13354 13351
* 5 12067
* 1 13356
+ 13357 12767
+ 13206 13358
+ 64 13359
* 13360 7399
* 17 12099
* 5 13362
+ 13363 12772
+ 13209 13364
+ 12770 13365
+ 132 384
* 13366 13367
= 13368 1
+ 12063 12074
+ 13370 12126
+ 12110 12096
+ 13372 12131
= 13373 1
+ 13372 1
= 13375 12191
spec 12515 12074 12516
spec 13376 12126 13377
subst 13374 12136 12090 12189 13378
* 64 7399
* 13359 7399
+ 13380 13381
* 12770 13367
* 13365 13367
+ 13383 13384
= 13385 1
+ 13370 13381
+ 13372 13384
= 13388 13375
= 13384 1
+ 12066 12077
+ 13391 12203
+ 12112 12098
+ 13393 12208
= 13394 1
+ 13393 1
= 13396 12257
* 117 12103
* 17 13398
+ 13399 5
+ 13400 1
+ 13399 8
= 13401 13402
all 13403
spec 23 12066 3049
spec 13404 12077 13405
spec 13397 12203 13406
subst 13395 12220 12126 12255 13407
* 13206 7399
* 13358 7399
+ 13409 13410
* 13209 13367
* 13364 13367
+ 13412 13413
= 13414 1
+ 13391 13410
+ 13393 13413
= 13417 13396
= 13413 1
+ 12070 12080
+ 13420 12277
+ 12115 12102
+ 13422 12282
= 13423 1
+ 13422 1
= 13425 12325
* 384 12309
* 117 13427
* 17 13428
+ 13429 5
+ 13430 1
+ 13429 8
= 13431 13432
all 13433
spec 23 12070 3049
spec 13434 12080 13435
spec 13426 12277 13436
subst 13424 12301 12203 12323 13437
* 13357 7399
* 12767 7399
+ 13439 13440
* 13363 13367
* 12772 13367
+ 13442 13443
= 13444 1
+ 13420 13440
+ 13422 13443
= 13447 13425
= 13443 1
* 12767 132
+ 12777 13450
* 12772 384
+ 12780 13452
= 13453 1
+ 12072 13450
+ 12118 13452
= 13456 12155
= 13452 1
* 1 13113
* 12771 384
* 5 13460
= 13461 59
= 13460 1
subst 13463 13107 12082 13112 13114
refl 13459
law 13465
subst 13462 13113 12082 13464 13466
spec 12812 132 12813
subst 13458 13459 12083 13467 13468
refl 13455
law 13470
subst 13457 13450 12083 13469 13471
+ 1 13452
= 13453 13473
refl 13451
law 13475
subst 13474 12777 12072 12815 13476
subst 13454 13455 12277 13472 13477
* 12772 133
+ 12780 12810
= 13479 13480
* 117 710
* 17 13482
* 13483 8
* 13483 5
* 13483 1
+ 13485 13486
= 13484 13487
all 13488
spec 74 12767 3049
spec 13489 117 13490
spec 13481 132 13491
subst 13449 13451 12277 13478 13492
refl 13446
law 13494
subst 13448 13440 12277 13493 13495
+ 1 13443
= 13444 13497
= 13442 1
* 13357 117
* 13357 132
+ 13500 13501
* 13363 132
* 13363 384
+ 13503 13504
= 13505 1
+ 12070 13501
+ 12115 13504
= 13508 12153
= 13504 1
* 13356 132
* 1 13511
* 13362 384
* 5 13513
= 13514 59
= 13513 1
* 12067 132
* 5 13517
* 12099 384
* 17 13519
= 13520 70
= 13519 1
* 384 12081
* 532 12103
= 13524 1
* 12075 532
* 12067 1
* 384 1310
= 13527 13528
spec 13022 384 13023
spec 13529 532 13530
* 13230 532
* 13009 539
= 13533 11241
refl 13532
law 13535
subst 13534 13230 12075 13234 13536
= 1 13533
* 13009 1
* 532 1153
= 13539 13540
spec 12582 132 12583
spec 13541 532 13542
subst 13538 13532 13523 13543 13536
subst 13525 13532 13526 13537 13544
subst 13525 13526 12078 13531 13545
* 384 12567
* 532 13027
= 13548 1310
refl 13547
law 13550
subst 13549 12567 12081 13030 13551
* 12099 1
* 532 11240
= 13553 13554
spec 12582 532 12583
spec 13555 132 13556
subst 13522 13547 13523 13552 13557
subst 13522 13523 12078 13546 13558
refl 13518
law 13560
subst 13521 13517 12078 13559 13561
* 13362 1
* 17 13553
= 13563 13564
spec 12600 12067 12601
spec 13565 132 13566
subst 13516 13518 12079 13562 13567
refl 13512
law 13569
subst 13515 13511 12079 13568 13570
* 13363 1
* 5 13563
= 13572 13573
spec 85 13356 12631
spec 13574 132 13575
subst 13510 13512 12080 13571 13576
refl 13507
law 13578
subst 13509 13501 12080 13577 13579
+ 1 13504
= 13505 13581
= 13503 1
* 13356 117
* 1 13584
* 13362 132
* 5 13586
= 13587 59
= 13586 1
* 12067 117
* 5 13590
* 12099 132
* 17 13592
= 13593 70
= 13592 1
* 384 11231
* 532 12794
= 13597 1310
refl 13596
law 13599
subst 13598 11231 11236 12797 13600
spec 13555 117 13556
subst 13595 13596 12548 13601 13602
subst 13595 12548 12068 12588 13603
refl 13591
law 13605
subst 13594 13590 12068 13604 13606
spec 13565 117 13566
subst 13589 13591 12069 13607 13608
refl 13585
law 13610
subst 13588 13584 12069 13609 13611
spec 13574 117 13575
subst 13583 13585 12070 13612 13613
refl 13502
law 13615
subst 13582 13500 12070 13614 13616
subst 13506 13507 13420 13580 13617
* 13363 133
+ 13503 13572
= 13619 13620
* 117 12309
* 17 13622
* 13623 8
* 13623 5
* 13623 1
+ 13625 13626
= 13624 13627
all 13628
spec 74 13357 3049
spec 13629 117 13630
spec 13621 132 13631
subst 13499 13502 13420 13618 13632
refl 13441
law 13634
subst 13498 13439 13420 13633 13635
subst 13445 13446 13421 13496 13636
* 13364 1
+ 13572 12810
= 13638 13639
+ 13623 5
* 13641 1
+ 13626 59
= 13642 13643
all 13644
spec 80 13357 3049
spec 13645 12767 13646
spec 13640 7399 13647
subst 13419 13441 13421 13637 13648
subst 13419 13421 12203 13438 13649
refl 13416
law 13651
subst 13418 13410 12203 13650 13652
+ 1 13413
= 13414 13654
= 13412 1
* 13206 117
+ 13657 13214
* 13209 132
+ 13659 13217
= 13660 1
+ 12066 13214
+ 12112 13217
= 13663 12146
refl 13662
law 13665
subst 13664 13214 12077 13248 13666
= 13660 13252
= 13659 1
* 1 12670
* 11196 132
* 5 13671
= 13672 59
= 13671 1
subst 13674 12664 12065 12669 12671
refl 13670
law 13676
subst 13673 12670 12065 13675 13677
spec 13245 117 13246
subst 13669 13670 12066 13678 13679
refl 13658
law 13681
subst 13668 13657 12066 13680 13682
subst 13661 13662 13391 13667 13683
* 13209 133
+ 13659 13243
= 13685 13686
* 17 11315
* 13688 8
* 13688 5
* 13688 1
+ 13690 13691
= 13689 13692
all 13693
spec 74 13206 3049
spec 13694 117 13695
spec 13687 132 13696
subst 13656 13658 13391 13684 13697
refl 13411
law 13699
subst 13655 13409 13391 13698 13700
subst 13415 13416 13392 13653 13701
* 13365 1
+ 13243 13638
= 13703 13704
+ 13688 5
* 13706 1
+ 13691 59
= 13707 13708
all 13709
spec 80 13206 3049
spec 13710 13358 13711
spec 13705 7399 13712
subst 13390 13411 13392 13702 13713
subst 13390 13392 12126 13408 13714
refl 13387
law 13716
subst 13389 13381 12126 13715 13717
+ 1 13384
= 13385 13719
= 13383 1
+ 12776 13213
+ 12779 13216
= 13723 1
+ 12063 13213
+ 12110 13216
= 13726 12139
refl 13725
law 13728
subst 13727 13213 12074 13254 13729
+ 1 13216
= 13723 13731
refl 13722
law 13733
subst 13732 12776 12063 12825 13734
subst 13724 13725 13370 13730 13735
* 12770 133
+ 12779 12821
= 13737 13738
* 12833 8
* 12833 5
+ 13741 12836
= 13740 13742
all 13743
spec 74 64 3049
spec 13744 117 13745
spec 13739 132 13746
subst 13721 13722 13370 13736 13747
refl 13382
law 13749
subst 13720 13380 13370 13748 13750
subst 13386 13387 13371 13718 13751
* 13366 1
+ 12821 13703
= 13753 13754
spec 12839 13359 12840
spec 13755 7399 13756
subst 13369 13382 13371 13752 13757
subst 13369 13371 12090 13379 13758
* 13360 2156
* 13366 2448
= 13761 13753
+ 1 384
= 7936 13763
spec 15 132 3049
spec 13764 117 13765
refl 13760
law 13767
subst 13762 2156 7399 13766 13768
* 1 2448
= 11163 13770
= 11162 1
* 12846 13267
* 12848 12846
= 13774 1
+ 13207 13358
+ 13210 1
+ 13209 1
+ 12770 13778
= 13777 13779
+ 12834 1
+ 12833 8
= 13781 13782
all 13783
spec 23 64 3049
spec 13784 13206 13785
spec 13780 13358 13786
* 12627 13267
+ 13268 13788
* 12771 12846
+ 13269 13790
= 13791 1
+ 13207 13788
+ 13210 13790
= 13794 13777
= 13790 1
+ 12767 13357
+ 12772 1
+ 1 12772
= 13798 13799
spec 15 12767 3049
spec 13800 13357 13801
* 12627 12625
+ 12628 13803
* 12771 12627
+ 12852 13805
= 13806 1
+ 12767 13803
+ 12772 13805
= 13809 13798
= 13805 1
* 5 13057
* 5 12099
* 17 13813
= 13814 1
* 64 12067
spec 12823 12067 12824
* 59 12067
* 69 12099
* 1 12099
= 13819 13820
refl 13818
law 13822
subst 13821 59 64 12871 13823
= 1 13819
spec 84 12067 12876
subst 13825 13818 13812 13826 13823
subst 13815 13818 13816 13824 13827
subst 13815 13816 13357 13817 13828
* 532 12625
* 5 13830
* 539 12627
* 17 13832
= 13833 70
= 13832 1
* 1 13009
* 5 13011
= 13837 59
refl 13836
law 13839
subst 13838 13009 12067 13014 13840
* 11250 384
spec 13078 384 13079
* 1310 384
* 12578 532
= 13845 11250
refl 13844
law 13847
subst 13846 1310 11250 12883 13848
= 1 13845
spec 12581 384 13089
subst 13850 13844 13830 13851 13848
subst 13835 13844 13842 13849 13852
subst 13835 13842 13836 13843 13853
subst 13835 13836 13057 13841 13854
refl 13831
law 13856
subst 13834 13830 13057 13855 13857
spec 12803 12625 12804
subst 13811 13831 13812 13858 13859
subst 13811 13812 13357 13829 13860
refl 13808
law 13862
subst 13810 13803 13357 13861 13863
+ 1 13805
= 13806 13865
refl 13804
law 13867
subst 13866 12628 12767 12889 13868
subst 13807 13808 13797 13864 13869
* 12771 8
+ 12852 12801
= 13871 13872
* 13482 8
* 13482 5
* 13482 1
+ 13875 13876
= 13874 13877
all 13878
spec 74 12627 3049
spec 13879 1 13880
spec 13873 12625 13881
subst 13796 13804 13797 13870 13882
subst 13796 13797 13358 13802 13883
refl 13793
law 13885
subst 13795 13788 13358 13884 13886
+ 1 13790
= 13791 13888
refl 13789
law 13890
subst 13889 13268 13207 13308 13891
subst 13792 13793 13776 13887 13892
spec 12901 13267 12907
subst 13775 13789 13776 13893 13894
subst 13775 13776 13360 13787 13895
* 12846 10170
* 12848 1586
= 13898 12899
refl 13897
law 13900
subst 13899 10170 13267 13333 13901
* 1 1586
= 11162 13903
refl 10171
law 13905
subst 13904 1586 12846 12939 13906
subst 13772 13897 13773 13902 13907
subst 13772 13773 13360 13896 13908
refl 10172
law 13910
subst 13771 10171 13360 13909 13911
subst 11164 13760 13361 13769 13912
subst 11164 13361 12090 13759 13913
subst 11164 12090 11171 13355 13914
subst 11164 11171 10173 12061 13915
mp 10174 11161 13916
mp 10169 3049 13917
intro 13918
gen 13919
mp 10078 10079 13920
intro 13921
dne 13922
mp 10137 3049 13923
intro 13924
gen 13925
mp 10078 10079 13926
intro 13927
dne 13928
mp 10104 3049 13929
intro 13930
gen 13931
mp 10078 10079 13932
intro 13933
dne 13934
intro 13935
intro 13936
intro 13937
gen 13938
gen 13939
gen 13940
gen 13941
gen 13942
mp 2486 10052 13943
intro 13944
intro 7659
mp 2155 3049 13946
spec 186 5 3049
= 685 5
imp 13949 89
all 13950
imp 13951 89
imp 113 13952
imp 1988 13953
imp 113 8695
imp 7743 13955
all 13956
spec 130 6 3049
spec 13957 1 13958
spec 13954 5 13959
mp 191 13960 3049
mp 209 13961 3049
mp 9737 13948 13962
intro 13963
dne 13964
intro 13965
mp 2232 13947 13966
intro 13967
intro 13968
gen 13969
gen 13970
mp 2238 13945 13971
intro 13972
= 132 117
imp 1612 89
all 13975
spec 893 17 3049
= 384 132
= 69 198
imp 13979 89
all 13980
spec 203 59 3049
= 0 59
imp 249 7651
spec 194 0 3049
spec 13984 59 13985
= 236 153
imp 13987 89
all 13988
imp 13989 89
imp 249 13990
imp 513 13991
spec 256 5 3049
spec 13992 1 13993
imp 11073 249
spec 1942 532 3049
spec 13995 5 13996
mp 2092 13997 3049
mp 245 13994 13998
= 685 1761
imp 14000 89
all 14001
imp 14002 89
+ 1766 117
= 17 14004
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 14003 14009
imp 14010 89
imp 14011 89
imp 1759 14012
imp 14013 89
imp 14014 89
imp 753 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 249
spec 1942 117 3049
spec 14024 1 14025
mp 1612 14026 3049
mp 249 13999 14027
mp 253 13986 14028
= 1 69
refl 59
law 14031
subst 14030 59 0 3049 14032
mp 13983 14029 14033
intro 14034
mp 90 13982 14035
= 532 384
* 532 198
* 384 198
= 14038 14039
* 539 198
= 14041 14038
= 539 532
imp 14042 14043
* 710 198
= 14045 226
= 710 5
imp 14046 14047
all 14048
spec 234 532 3049
spec 14049 384 14050
spec 14044 1 14051
= 11240 1310
* 539 368
= 14054 1
* 384 69
* 368 539
= 14057 1
= 132 1
* 69 384
* 368 532
= 14061 1
* 532 368
= 1 14063
= 14063 1
* 384 12770
* 532 12833
= 14067 1
* 5 11228
* 17 11231
= 14070 70
refl 14069
law 14072
subst 14071 11228 11195 11253 14073
* 12592 17
spec 12596 17 12602
* 1150 17
* 11229 117
= 14078 11305
refl 14077
law 14080
subst 14079 1150 12592 12608 14081
= 1 14078
spec 12615 17 12616
subst 14083 14077 14066 14084 14081
subst 14068 14077 14075 14082 14085
subst 14068 14075 14069 14076 14086
subst 14068 14069 12096 14074 14087
= 14063 1310
= 258 11305
spec 66 17 3049
spec 14090 5 14091
refl 14056
law 14093
subst 14089 69 12770 14092 14094
subst 14065 14066 12096 14088 14095
subst 14064 14056 12096 14096 14094
* 17 258
= 12836 14098
spec 12600 17 12601
spec 14099 384 14100
= 14061 11250
refl 14060
law 14103
subst 14102 69 12770 14092 14104
subst 14062 13216 12096 14101 14105
subst 14062 12096 14056 14097 14106
= 1 14061
= 8868 710
+ 710 384
= 14110 799
* 258 532
= 14112 132
imp 10076 14113
imp 11523 14114
imp 11588 14115
imp 14111 14116
imp 11562 14117
+ 799 532
= 14119 1543
= 5806 1640
imp 14121 89
all 14122
imp 14123 89
+ 1645 710
= 17 14125
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
imp 14124 14130
imp 14131 89
imp 14132 89
imp 1636 14133
imp 14134 89
imp 14135 89
imp 753 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
= 6625 384
imp 11129 14145
imp 1702 14146
imp 14144 14147
imp 14120 14148
imp 11627 14149
all 14150
+ 1543 539
= 14152 1506
imp 11073 1704
imp 5328 14154
imp 8432 14155
imp 14153 14156
imp 11668 14157
all 14158
all 14159
= 799 0
imp 11680 14161
* 59 1637
= 14163 17
imp 14164 89
imp 1612 14165
imp 14166 89
imp 14167 89
imp 11712 14168
imp 14169 89
imp 14170 89
imp 3108 14171
imp 14172 89
imp 14173 89
imp 11688 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 11686 14188
imp 14189 89
imp 14162 14190
imp 14191 89
imp 1612 11469
imp 2991 14193
imp 2956 14194
imp 2920 14195
imp 14192 14196
all 14197
all 14198
all 14199
= 4919 1637
imp 14201 89
all 14202
imp 14203 89
imp 14204 1276
+ 1637 1
= 14206 1666
imp 14207 89
all 14208
imp 14209 89
+ 2729 117
= 14211 2921
= 582 3083
imp 14213 89
all 14214
imp 14215 89
+ 3088 132
= 17 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 14216 14222
imp 14223 89
imp 14224 89
imp 3081 14225
imp 14226 89
imp 14227 89
imp 753 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
imp 14236 1708
imp 14237 89
imp 14238 89
imp 4963 14239
imp 14240 89
imp 14241 89
imp 14212 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14210 14256
imp 14257 89
imp 14205 14258
imp 14259 89
imp 3244 1973
imp 3220 14261
imp 3185 14262
imp 14260 14263
all 14264
all 14265
all 14266
all 14267
= 5010 532
imp 14269 89
all 14270
imp 14271 89
imp 14272 1276
= 1622 1629
imp 14274 89
all 14275
imp 14276 89
= 1627 3186
imp 5054 1711
imp 14279 89
imp 14280 89
imp 14278 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 14277 14295
imp 14296 89
imp 14273 14297
imp 14298 89
= 1504 1666
imp 3361 1974
imp 14300 14301
imp 14299 14302
all 14303
all 14304
all 14305
all 14306
all 14307
spec 1983 710 3049
spec 14308 539 14309
spec 14268 384 14310
spec 14200 132 14311
spec 14160 117 14312
spec 14151 17 14313
spec 14118 5 14314
mp 11497 14315 3049
mp 14109 14316 3049
mp 11523 14317 3049
mp 2068 14318 3049
mp 2205 14319 3049
subst 14108 14060 117 14320 14104
subst 14059 14060 14056 14107 14321
imp 2912 11531
imp 2991 11538
imp 14324 89
imp 14325 89
imp 2956 14326
imp 14327 89
imp 14328 89
imp 2920 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 2918 14343
imp 14344 89
imp 14323 14345
imp 14346 89
imp 3177 11596
imp 3244 11603
imp 14349 89
imp 14350 89
imp 3220 14351
imp 14352 89
imp 14353 89
imp 3185 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
imp 3183 14368
imp 14369 89
imp 14348 14370
imp 14371 89
* 258 539
= 14373 132
imp 10076 14374
imp 11523 14375
imp 11588 14376
imp 14111 14377
imp 14372 14378
imp 3318 11637
imp 3385 11644
imp 14381 89
imp 14382 89
imp 3361 14383
imp 14384 89
imp 14385 89
imp 3326 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 3324 14400
imp 14401 89
imp 14380 14402
imp 14403 89
= 1703 384
imp 11129 14405
imp 1702 14406
imp 14144 14407
imp 14120 14408
imp 14404 14409
all 14410
imp 3460 14161
imp 3528 14168
imp 14413 89
imp 14414 89
imp 3504 14415
imp 14416 89
imp 14417 89
imp 3468 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 3466 14432
imp 14433 89
imp 14412 14434
imp 14435 89
imp 11073 11469
imp 5328 14437
imp 8432 14438
imp 14153 14439
imp 14436 14440
all 14441
all 14442
= 1543 0
imp 11680 14444
* 59 1666
= 14446 17
imp 14447 89
imp 1612 14448
imp 14449 89
imp 14450 89
imp 11712 14451
imp 14452 89
imp 14453 89
imp 3108 14454
imp 14455 89
imp 14456 89
imp 11688 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 11686 14471
imp 14472 89
imp 14445 14473
imp 14474 89
imp 1612 11534
imp 2991 14476
imp 2956 14477
imp 2920 14478
imp 14475 14479
all 14480
all 14481
all 14482
spec 14268 532 14310
spec 14483 132 14484
spec 14443 117 14485
spec 14411 17 14486
spec 14379 5 14487
mp 14347 14488 3049
mp 14109 14489 3049
mp 11523 14490 3049
mp 2068 14491 3049
mp 2205 14492 3049
subst 14058 117 14056 14322 14493
= 1 14057
* 12770 532
spec 14099 532 14100
= 14057 11241
refl 13282
law 14499
subst 14498 69 12770 14092 14500
subst 14058 14496 13209 14497 14501
subst 14495 13282 13209 14502 14500
* 532 12770
* 539 12833
= 14505 1
* 5 11229
* 17 11232
= 14508 70
refl 14507
law 14510
subst 14509 11229 11196 11244 14511
* 12627 17
spec 12803 17 12804
* 1308 17
* 12916 117
= 14516 11305
refl 14515
law 14518
subst 14517 1308 12627 12922 14519
= 1 14516
spec 13065 17 13066
subst 14521 14515 14504 14522 14519
subst 14506 14515 14513 14520 14523
subst 14506 14513 14507 14514 14524
subst 14506 14507 13209 14512 14525
= 14054 11240
* 532 69
refl 14528
law 14529
subst 14527 69 12770 14092 14530
subst 14055 14504 13209 14526 14531
subst 14055 13209 13282 14503 14532
subst 14055 13282 14056 14494 14533
subst 14053 69 198 3049 14534
mp 14040 14052 14535
mp 14037 3049 14536
intro 14537
gen 14538
mp 13981 14036 14539
intro 14540
dne 14541
mp 13978 3049 14542
intro 14543
gen 14544
mp 13976 13977 14545
intro 14546
dne 14547
mp 13974 3049 14548
intro 14549
gen 14550
mp 10078 10079 14551
intro 14552
dne 14553
mp 8687 3049 14554
intro 14555
gen 14556
mp 10078 10079 14557
intro 14558
dne 14559
mp 37 3049 14560
intro 14561
gen 14562
mp 2030 8712 14563
intro 14564
dne 14565
mp 109 3049 14566
intro 14567
spec 9644 1 9645
mp 2026 14569 3049
mp 2147 14570 3049
subst 896 1 0 14571 5110
subst 1070 0 1 14572 9648
mp 109 3049 14573
intro 14574
mp 8686 14568 14575
intro 14576
dne 14577
intro 14578
intro 14579
gen 14580
gen 14581
gen 14582
gen 14583
mp 2153 13973 14584
intro 14585
mp 1989 3049 3049
intro 14587
intro 14588
mp 2016 3049 14589
intro 14590
dne 14591
mp 1988 14592 3049
intro 14593
intro 14594
gen 14595
gen 14596
gen 14597
mp 2022 14586 14598
intro 14599
mp 1729 3049 3049
intro 14601
intro 14602
mp 1731 3049 14603
intro 14604
dne 14605
spec 1624 117 3049
mp 1505 14607 3049
intro 14608
mp 1626 14606 14609
= 14060 117
= 14061 132
* 1054 539
= 14613 384
* 13230 710
= 14615 532
* 13009 799
= 14617 1
= 1 539
= 2908 1640
imp 14620 89
all 14621
imp 14622 89
+ 1645 799
= 17 14624
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 14623 14629
imp 14630 89
imp 14631 89
imp 1636 14632
imp 14633 89
imp 14634 89
imp 753 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
= 3173 2966
imp 14644 89
all 14645
imp 14646 89
+ 2971 1543
= 17 14648
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 14647 14653
imp 14654 89
imp 14655 89
imp 2963 14656
imp 14657 89
imp 14658 89
imp 753 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
= 685 2966
imp 14668 89
all 14669
imp 14670 89
+ 2971 117
= 17 14672
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 14671 14677
imp 14678 89
imp 14679 89
imp 2963 14680
imp 14681 89
imp 14682 89
imp 753 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
= 539 1
imp 14691 14692
imp 14667 14693
= 685 2931
imp 14695 89
all 14696
imp 14697 89
+ 2936 117
= 17 14699
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
imp 14698 14704
imp 14705 89
imp 14706 89
imp 2928 14707
imp 14708 89
imp 14709 89
imp 753 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14718 109
imp 3244 14719
all 14720
spec 1971 1543 3049
spec 14721 532 14722
spec 14694 17 14723
mp 14643 14724 3049
mp 1665 14725 3049
refl 532
law 14727
subst 14619 532 17 14726 14728
* 12625 799
= 14730 117
= 5806 1677
imp 14732 89
all 14733
imp 14734 89
+ 1682 710
= 17 14736
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
imp 14735 14741
imp 14742 89
imp 14743 89
imp 1673 14744
imp 14745 89
imp 14746 89
imp 753 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
all 14753
imp 14754 89
= 685 1640
imp 14756 89
all 14757
imp 14758 89
+ 1645 117
= 17 14760
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 14759 14765
imp 14766 89
imp 14767 89
imp 1636 14768
imp 14769 89
imp 14770 89
imp 753 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 5510
imp 14643 14780
imp 14691 109
imp 2991 14782
all 14783
spec 1971 799 3049
spec 14784 384 14785
spec 14781 5 14786
mp 14755 14787 3049
mp 1702 14788 3049
subst 5447 384 5 14789 7041
* 70 799
= 14791 117
= 1616 2043
imp 14793 89
all 14794
imp 14795 89
+ 2048 539
= 17 14797
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
imp 14796 14802
imp 14803 89
imp 14804 89
imp 2040 14805
imp 14806 89
imp 14807 89
imp 753 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
= 5806 2261
imp 14817 89
all 14818
imp 14819 89
+ 2266 710
= 17 14821
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
imp 14820 14826
imp 14827 89
imp 14828 89
imp 2258 14829
imp 14830 89
imp 14831 89
imp 753 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 11017 7082
imp 14840 14841
= 685 1677
imp 14843 89
all 14844
imp 14845 89
+ 1682 117
= 17 14847
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 14846 14852
imp 14853 89
imp 14854 89
imp 1673 14855
imp 14856 89
imp 14857 89
imp 753 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
imp 14866 109
imp 1702 14867
all 14868
spec 1971 539 3049
spec 14869 132 14870
spec 14842 1 14871
mp 14816 14872 3049
imp 531 777
all 14874
all 14875
* 303 5
s 14877
= 582 14878
imp 14879 89
all 14880
imp 14881 89
* 1 14878
+ 14883 132
= 17 14884
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
imp 14882 14889
imp 14890 89
imp 14891 89
imp 14876 14892
imp 14893 89
imp 14894 89
imp 753 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
+ 799 539
= 1627 14904
+ 1 710
= 7043 14906
= 132 710
imp 14907 14908
= 13763 13
= 384 5
imp 14910 14911
all 14912
spec 46 117 3049
spec 14913 539 14914
spec 14909 799 14915
+ 1543 132
= 14917 1
+ 1543 710
= 1 14919
refl 14904
law 14921
subst 14920 14904 1543 3049 14922
subst 14918 1543 14904 14923 3049
mp 14905 14916 14924
subst 14903 117 539 14925 3049
mp 11073 14873 14926
subst 7045 132 1 14927 7164
subst 14792 1 132 14928 3049
subst 14731 5 384 14790 14929
subst 14618 17 532 14729 14930
intro 14931
mp 1704 3049 3049
intro 14933
intro 14934
mp 1706 3049 14935
intro 14936
dne 14937
mp 1704 14932 14938
intro 14939
mp 1612 3049 3049
intro 14941
intro 14942
mp 1706 3049 14943
intro 14944
dne 14945
mp 1612 14940 14946
intro 14947
mp 1707 3049 3049
intro 14949
intro 14950
mp 1709 3049 14951
intro 14952
dne 14953
mp 1707 14948 14954
intro 14955
mp 1702 3049 3049
intro 14957
intro 14958
mp 1709 3049 14959
intro 14960
dne 14961
mp 1702 14956 14962
intro 14963
mp 1710 3049 3049
intro 14965
intro 14966
mp 1712 3049 14967
intro 14968
dne 14969
mp 1710 14964 14970
intro 14971
mp 1665 3049 3049
intro 14973
intro 14974
mp 1712 3049 14975
intro 14976
dne 14977
mp 1665 14972 14978
intro 14979
mp 1713 3049 3049
intro 14981
intro 14982
mp 1715 3049 14983
intro 14984
dne 14985
mp 1713 14980 14986
intro 14987
mp 1628 3049 3049
intro 14989
intro 14990
mp 1715 3049 14991
intro 14992
dne 14993
mp 1628 14988 14994
intro 14995
mp 1716 14996 3049
mp 14616 3049 14997
intro 14998
gen 14999
mp 1718 3049 15000
intro 15001
dne 15002
mp 14614 3049 15003
intro 15004
gen 15005
mp 1721 3049 15006
intro 15007
dne 15008
mp 14612 3049 15009
intro 15010
gen 15011
mp 1724 3049 15012
intro 15013
dne 15014
mp 14611 3049 15015
intro 15016
gen 15017
mp 1727 14610 15018
intro 15019
dne 15020
intro 15021
intro 15022
intro 15023
intro 15024
intro 15025
gen 15026
gen 15027
gen 15028
gen 15029
gen 15030
gen 15031
gen 15032
mp 1984 14600 15033
intro 15034
= 174 1615
imp 15036 89
all 15037
imp 15038 89
imp 15039 777
all 15040
all 15041
* 2405 5
s 15043
= 582 15044
imp 15045 89
all 15046
imp 15047 89
* 1 15044
+ 15049 132
= 17 15050
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
imp 15048 15055
imp 15056 89
imp 15057 89
imp 15042 15058
imp 15059 89
imp 15060 89
imp 753 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
= 685 15044
imp 15070 89
all 15071
imp 15072 89
+ 15049 117
= 17 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15073 15079
imp 15080 89
imp 15081 89
imp 15042 15082
imp 15083 89
imp 15084 89
imp 753 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15093 109
imp 15069 15094
all 15095
all 15096
imp 1971 15097
all 15098
imp 1869 109
imp 1810 15100
all 15101
all 15102
ind 1971
spec 1870 1 3049
mp 1869 15105 3049
subst 896 1 51 15106 5110
spec 1870 5 3049
mp 1810 15108 3049
subst 1070 51 1 15107 15109
intro 15110
intro 15111
gen 15112
gen 15113
mp 15103 15104 15114
= 17 308
imp 15116 89
imp 1612 15117
imp 15118 89
imp 15119 89
all 15120
= 174 1551
imp 15122 89
all 15123
imp 15124 89
imp 15125 777
all 15126
all 15127
* 5196 5
s 15129
= 685 15130
imp 15131 89
all 15132
imp 15133 89
* 1 15130
+ 15135 117
= 17 15136
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 15134 15141
imp 15142 89
imp 15143 89
imp 15128 15144
imp 15145 89
imp 15146 89
imp 753 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
= 5 591
imp 15156 89
imp 14023 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15155 15162
spec 1939 17 3049
spec 15163 5 15164
mp 15069 15165 3049
= 17 591
imp 15167 89
imp 14023 15168
imp 15169 89
imp 15170 89
all 15171
= 582 15130
imp 15173 89
all 15174
imp 15175 89
+ 15135 132
= 17 15177
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
imp 15176 15182
imp 15183 89
imp 15184 89
imp 15128 15185
imp 15186 89
imp 15187 89
imp 753 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
= 174 1515
imp 15197 89
all 15198
imp 15199 89
imp 15200 777
all 15201
all 15202
* 5452 5
s 15204
= 685 15205
imp 15206 89
all 15207
imp 15208 89
* 1 15205
+ 15210 117
= 17 15211
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 15209 15216
imp 15217 89
imp 15218 89
imp 15203 15219
imp 15220 89
imp 15221 89
imp 753 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
= 5 10170
imp 15231 89
imp 10076 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 15230 15237
spec 1939 117 3049
spec 15238 5 15239
mp 15196 15240 3049
= 11181 1
mp 15167 3049 3049
intro 15243
intro 15244
mp 15169 3049 15245
intro 15246
dne 15247
subst 1082 17 591 15248 4728
= 11181 10170
imp 10076 1070
imp 2181 15251
imp 11129 109
imp 2092 15253
all 15254
spec 15255 5 3049
spec 15252 1 15256
= 117 588
imp 15258 89
imp 2205 15259
mp 2205 3049 3049
intro 15261
intro 15262
mp 15260 3049 15263
intro 15264
dne 15265
mp 2205 15257 15266
mp 14023 3049 3049
intro 15268
intro 15269
mp 15169 3049 15270
intro 15271
dne 15272
mp 14023 15267 15273
refl 588
law 15275
subst 15250 5 1 15274 15276
subst 15242 591 17 15249 15277
mp 15258 3049 3049
intro 15279
intro 15280
mp 15260 3049 15281
intro 15282
dne 15283
subst 14059 588 17 15278 15284
mp 8687 3049 15285
intro 15286
gen 15287
mp 15172 15241 15288
intro 15289
dne 15290
mp 37 3049 15291
intro 15292
gen 15293
mp 15121 15166 15294
intro 15295
dne 15296
intro 15297
intro 15298
gen 15299
gen 15300
intro 15301
gen 15302
mp 15099 15115 15303
mp 1972 15035 15304
intro 15305
imp 1895 249
all 15307
imp 1942 15308
all 15309
imp 1869 249
all 15311
ind 1942
spec 240 0 3049
subst 249 51 1 15107 15314
intro 15315
gen 15316
mp 15312 15313 15317
= 5 308
imp 15319 89
imp 1612 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 15093 15325
spec 1939 5 3049
spec 15326 1 15327
mp 1895 15328 3049
subst 1109 5 1930 3049 4836
= 236 303
imp 15331 89
all 15332
imp 15333 89
= 236 581
imp 15335 89
all 15336
imp 15337 89
= 236 588
imp 15339 89
all 15340
imp 15341 89
imp 249 15342
imp 15338 15343
spec 256 173 3049
spec 15344 1 15345
spec 240 17 3049
mp 15334 15346 15347
imp 1612 249
spec 15349 1 3049
mp 1929 15350 3049
mp 249 15348 15351
subst 249 1930 5 15330 15352
intro 15353
mp 1931 3049 3049
intro 15355
intro 15356
mp 1933 3049 15357
intro 15358
dne 15359
mp 1931 15354 15360
intro 15361
mp 1929 3049 3049
intro 15363
intro 15364
mp 1933 3049 15365
intro 15366
dne 15367
mp 1929 15362 15368
intro 15369
mp 1934 15370 3049
mp 245 3049 15371
intro 15372
gen 15373
mp 1936 15329 15374
intro 15375
dne 15376
intro 15377
gen 15378
intro 15379
gen 15380
mp 15310 15318 15381
mp 1943 15306 15382
intro 15383
imp 15121 89
= 117 591
imp 15386 89
imp 14023 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
s 11181
= 7 15393
imp 15394 89
all 15395
imp 15396 89
* 1 15393
+ 15398 5
= 117 15399
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 15397 15404
imp 15405 89
imp 15406 89
all 15407
= 384 338
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
imp 327 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
all 15418
spec 355 5 3049
spec 15419 1 15420
spec 353 117 15421
= 132 10170
imp 15423 89
imp 10076 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
spec 15427 1 3049
= 132 746
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
imp 744 15435
imp 15436 89
= 532 338
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
imp 327 15442
imp 15443 89
= 532 769
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
imp 767 15449
imp 15450 89
imp 15444 15451
imp 1582 15452
all 15453
all 15454
= 174 1587
imp 15456 89
all 15457
imp 15458 89
+ 1592 17
= 132 15460
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 15459 15465
imp 15466 89
imp 15467 89
imp 15455 15468
imp 15469 89
imp 15470 89
imp 15437 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
spec 14021 17 3049
s 11208
= 738 15478
imp 15479 89
all 15480
imp 15481 89
* 1 15478
+ 15483 51
= 117 15484
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
imp 15482 15489
imp 15490 89
* 761 132
s 15492
= 760 15493
imp 15494 89
all 15495
imp 15496 89
* 1 15493
+ 15498 758
= 384 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 15497 15504
imp 15505 89
imp 823 15506
imp 1899 15507
all 15508
all 15509
imp 15510 15407
imp 15511 89
imp 15512 89
imp 15491 15513
imp 15514 89
spec 15474 5 3049
mp 15491 3049 3049
= 7 404
imp 15518 89
all 15519
imp 15520 89
* 1 404
+ 15522 5
= 532 15523
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
imp 15521 15528
imp 15529 89
+ 14878 1
* 7504 384
s 15532
= 15531 15533
imp 15534 89
all 15535
imp 15536 89
* 1 15533
+ 15538 14877
= 532 15539
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 15537 15544
imp 15545 89
imp 15530 15546
imp 8493 15547
* 761 532
s 15549
= 760 15550
imp 15551 89
all 15552
imp 15553 89
* 1 15550
+ 15555 758
= 539 15556
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
imp 15554 15561
imp 15562 89
imp 548 15563
imp 15200 15564
all 15565
spec 15566 5 3049
spec 15548 1 15567
imp 7287 13952
imp 8462 15569
spec 13957 532 13958
spec 15570 849 15571
mp 1899 15572 3049
mp 7279 15573 7304
mp 15039 15568 15574
mp 823 15575 3049
intro 15576
intro 15577
gen 15578
gen 15579
mp 15510 3049 15580
mp 15406 15581 3049
intro 15582
mp 15512 15517 15583
intro 15584
mp 15515 15516 15585
intro 15586
mp 15476 15477 15587
intro 15588
mp 14023 3049 15589
+ 1904 1
* 2405 17
s 15592
= 15591 15593
imp 15594 89
all 15595
imp 15596 89
* 1 15593
+ 15598 1903
= 117 15599
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
imp 15597 15604
imp 15605 89
= 582 15593
imp 15607 89
all 15608
imp 15609 89
+ 15598 132
= 117 15611
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 15610 15616
imp 15617 89
* 5196 117
s 15619
= 1514 15620
imp 15621 89
all 15622
imp 15623 89
* 1 15620
+ 15625 384
= 132 15626
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
imp 15624 15631
imp 15632 89
= 7 15620
imp 15634 89
all 15635
imp 15636 89
+ 15625 5
= 132 15638
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
imp 15637 15643
imp 15644 89
imp 15645 14059
imp 15633 15646
* 5452 132
s 15648
= 174 15649
imp 15650 89
all 15651
imp 15652 89
* 1 15649
+ 15654 17
= 384 15655
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
imp 15653 15660
imp 15661 89
= 7 15649
imp 15663 89
all 15664
imp 15665 89
+ 15654 5
= 384 15667
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
imp 15666 15672
imp 15673 89
imp 15674 109
imp 15662 15675
all 15676
= 174 404
imp 15678 89
all 15679
imp 15680 89
+ 15522 17
= 532 15682
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
imp 15681 15687
imp 15688 89
imp 15530 109
imp 15689 15690
all 15691
all 15692
= 539 482
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
imp 480 15698
imp 15699 89
= 539 637
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
imp 636 15705
imp 15706 89
imp 15707 109
imp 15700 15708
all 15709
all 15710
all 15711
spec 650 17 3049
spec 15712 5 15713
spec 15693 581 15714
spec 15677 117 15715
spec 15647 591 15716
mp 15618 15717 3049
= 1514 583
imp 15719 89
all 15720
imp 15721 89
= 5469 849
imp 15723 89
all 15724
imp 15725 89
s 11184
= 7 15727
imp 15728 89
all 15729
imp 15730 89
* 1 15727
+ 15732 5
= 132 15733
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
imp 15731 15738
imp 15739 89
+ 1587 1
= 15741 15620
imp 15742 89
all 15743
imp 15744 89
+ 15625 1586
= 132 15746
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
imp 15745 15751
imp 15752 89
imp 15740 15753
imp 15726 15754
imp 15039 15507
all 15756
spec 15757 132 3049
spec 15755 1 15758
spec 97 581 3049
mp 15722 15759 15760
mp 15406 15761 3049
mp 15606 15718 15762
mp 15386 15590 15763
intro 15764
mp 15389 15430 15765
intro 15766
mp 15429 3049 15767
intro 15768
gen 15769
mp 15408 15422 15770
intro 15771
dne 15772
intro 15773
mp 1883 3049 3049
intro 15775
intro 15776
mp 1885 3049 15777
intro 15778
dne 15779
mp 1883 15774 15780
intro 15781
mp 856 3049 3049
intro 15783
intro 15784
mp 1885 3049 15785
intro 15786
dne 15787
mp 856 15782 15788
intro 15789
mp 1886 3049 3049
intro 15791
intro 15792
mp 1888 3049 15793
intro 15794
dne 15795
mp 1886 15790 15796
intro 15797
mp 753 3049 3049
intro 15799
intro 15800
mp 1888 3049 15801
intro 15802
dne 15803
mp 753 15798 15804
intro 15805
mp 1889 15806 3049
mp 15392 3049 15807
intro 15808
gen 15809
mp 1891 3049 15810
intro 15811
dne 15812
mp 15385 3049 15813
intro 15814
gen 15815
mp 1894 3049 15816
intro 15817
dne 15818
intro 15819
gen 15820
gen 15821
mp 1940 15384 15822
intro 15823
= 5 51
= 17 51
= 582 15478
imp 15827 89
all 15828
imp 15829 89
+ 15483 132
= 117 15831
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 15830 15836
imp 15837 89
= 7 15478
imp 15839 89
all 15840
imp 15841 89
+ 15483 5
= 117 15843
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
imp 15842 15848
imp 15849 89
imp 15850 3793
imp 15838 15851
s 11211
= 174 15853
imp 15854 89
all 15855
imp 15856 89
* 1 15853
+ 15858 17
= 132 15859
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
imp 15857 15864
imp 15865 89
= 7 15853
imp 15867 89
all 15868
imp 15869 89
+ 15858 5
= 132 15871
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
imp 15870 15876
imp 15877 89
imp 15878 109
imp 15866 15879
all 15880
= 532 482
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 480 15886
imp 15887 89
= 532 637
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
imp 636 15893
imp 15894 89
imp 15895 109
imp 15888 15896
all 15897
all 15898
all 15899
spec 650 5 3049
spec 15900 1 15901
spec 648 0 15902
spec 15881 17 15903
spec 15852 51 15904
mp 1857 15905 3049
mp 753 15906 3049
intro 15907
mp 1857 3049 3049
intro 15909
intro 15910
mp 1859 3049 15911
intro 15912
dne 15913
mp 1857 15908 15914
intro 15915
mp 780 3049 3049
intro 15917
intro 15918
mp 1859 3049 15919
intro 15920
dne 15921
mp 780 15916 15922
intro 15923
mp 1860 3049 3049
intro 15925
intro 15926
mp 1862 3049 15927
intro 15928
dne 15929
mp 1860 15924 15930
intro 15931
mp 1862 3049 15801
intro 15933
dne 15934
mp 753 15932 15935
intro 15936
mp 1863 15937 3049
mp 15826 3049 15938
intro 15939
gen 15940
mp 1865 3049 15941
intro 15942
dne 15943
mp 15825 3049 15944
intro 15945
gen 15946
mp 1868 3049 15947
intro 15948
dne 15949
intro 15950
gen 15951
mp 1871 15824 15952
intro 15953
imp 209 89
spec 579 1 3049
spec 578 5 15956
mp 15955 15957 3049
mp 191 3049 15958
intro 15959
dne 15960
intro 15961
gen 15962
gen 15963
mp 1845 15954 15964
intro 15965
imp 757 1749
= 2 17
imp 15968 89
all 15969
imp 15970 89
= 1751 384
imp 2181 1819
imp 15973 89
imp 15974 89
imp 15972 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
imp 15971 15989
imp 15990 89
imp 15967 15991
imp 15992 89
* 55 51
= 15994 1
= 4112 5
+ 0 17
= 15997 17
= 15994 5
= 685 0
imp 16000 89
all 16001
imp 16002 89
imp 16003 1749
= 2 117
imp 16005 89
all 16006
imp 16007 89
= 1751 532
imp 1542 1819
imp 16010 89
imp 16011 89
imp 16009 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 16008 16026
imp 16027 89
imp 16004 16028
imp 16029 89
imp 15999 16030
imp 1929 16031
imp 792 16032
imp 1967 16033
imp 15998 16034
= 1751 117
= 582 0
imp 16037 89
all 16038
imp 16039 89
imp 16040 1749
= 2 132
imp 16042 89
all 16043
imp 16044 89
= 1751 539
imp 2068 1819
imp 16047 89
imp 16048 89
imp 16046 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
all 16061
imp 16062 89
imp 16045 16063
imp 16064 89
imp 16041 16065
imp 16066 89
imp 1812 16067
imp 1612 16068
imp 1810 16069
imp 9805 16070
imp 16036 16071
all 16072
+ 0 132
= 16074 132
= 1514 0
imp 16076 89
all 16077
imp 16078 89
imp 16079 1749
= 2 384
imp 16081 89
all 16082
imp 16083 89
= 1751 710
imp 2286 1819
imp 16086 89
imp 16087 89
imp 16085 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16084 16102
imp 16103 89
imp 16080 16104
imp 16105 89
imp 1812 16106
imp 14023 16107
imp 1810 16108
imp 1786 16109
imp 16075 16110
all 16111
all 16112
= 5469 0
imp 16114 89
all 16115
imp 16116 89
imp 16117 1749
= 2 532
imp 16119 89
all 16120
imp 16121 89
= 1751 799
imp 7904 1819
imp 16124 89
imp 16125 89
imp 16123 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16122 16140
imp 16141 89
imp 16118 16142
imp 16143 89
imp 1812 16144
imp 1612 16145
imp 1810 16146
imp 2181 16147
imp 15972 16148
all 16149
all 16150
all 16151
= 1616 0
imp 16153 89
all 16154
imp 16155 89
imp 16156 1276
= 2 539
imp 16158 89
all 16159
imp 16160 89
= 1751 1543
imp 1810 1708
imp 16163 89
imp 16164 89
imp 1665 16165
imp 16166 89
imp 16167 89
imp 16162 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 16161 16182
imp 16183 89
imp 16157 16184
imp 16185 89
imp 1614 16186
imp 1612 16187
imp 1810 16188
imp 1542 16189
imp 16009 16190
all 16191
all 16192
all 16193
all 16194
spec 10020 0 10021
spec 16195 51 16196
spec 16152 5 16197
spec 16113 1 16198
spec 16073 51 16199
spec 16035 1 16200
spec 3 5 3049
mp 15996 16201 16202
mp 848 16203 3049
mp 792 16204 3049
mp 848 16205 3049
* 739 51
= 16207 1
= 16207 52
refl 15994
law 16210
subst 16209 55 1 13322 16211
subst 16208 52 1 10037 16212
mp 15995 16206 16213
mp 15993 3049 16214
intro 16215
gen 16216
mp 892 9733 16217
intro 16218
dne 16219
gen 16220
mp 1841 15966 16221
intro 16222
spec 186 532 3049
= 5264 5
imp 16225 89
all 16226
imp 16227 89
imp 16228 6602
imp 9031 16229
= 2908 17
imp 16231 89
all 16232
imp 16233 89
= 2908 5
imp 16235 89
all 16236
imp 16237 89
imp 113 16238
imp 16234 16239
all 16240
spec 130 849 3049
spec 16241 384 16242
spec 16230 532 16243
mp 1620 16244 3049
mp 1626 16245 14609
mp 9940 16224 16246
intro 16247
dne 16248
intro 16249
mp 1621 3049 16250
+ 710 532
= 16252 799
imp 11129 6627
imp 16254 89
imp 16255 89
imp 8000 16256
imp 16257 89
imp 16258 89
imp 7904 16259
imp 16260 89
imp 16261 89
imp 16253 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
spec 1726 117 3049
+ 539 384
= 16275 710
= 1616 2261
imp 16277 89
all 16278
imp 16279 89
+ 2266 539
= 17 16281
imp 16282 89
all 16283
imp 16284 89
imp 16285 89
imp 16280 16286
imp 16287 89
imp 16288 89
imp 2258 16289
imp 16290 89
imp 16291 89
imp 753 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
imp 11589 89
imp 10076 16301
imp 16302 89
imp 16303 89
imp 2310 16304
imp 16305 89
imp 16306 89
imp 16300 16307
imp 16308 89
imp 16309 89
imp 16276 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
spec 16271 17 3049
= 8212 539
= 5469 2043
imp 16321 89
all 16322
imp 16323 89
+ 2048 532
= 17 16325
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
imp 16324 16330
imp 16331 89
imp 16332 89
imp 2040 16333
imp 16334 89
imp 16335 89
imp 753 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 11525 89
imp 14023 16345
imp 16346 89
imp 16347 89
imp 1542 16348
imp 16349 89
imp 16350 89
imp 16344 16351
imp 16352 89
imp 16353 89
imp 16320 16354
imp 16355 89
imp 16356 89
all 16357
imp 16358 89
spec 16316 5 3049
spec 16357 1 3049
mp 1505 3049 3049
mp 1542 3049 3049
mp 1578 3049 3049
mp 1614 14941 3049
intro 16365
mp 1992 16364 16366
intro 16367
mp 1995 16363 16368
intro 16369
mp 1998 16362 16370
intro 16371
mp 2001 16361 16372
intro 16373
mp 16359 16360 16374
intro 16375
mp 16318 16319 16376
intro 16377
mp 16273 16274 16378
intro 16379
intro 16380
mp 1729 16251 16381
intro 16382
intro 16383
intro 16384
intro 16385
intro 16386
intro 16387
gen 16388
gen 16389
gen 16390
gen 16391
gen 16392
gen 16393
gen 16394
mp 1744 16223 16395
intro 16396
imp 1440 89
imp 928 16398
imp 16398 928
imp 16400 89
imp 16399 16401
imp 16402 89
+ 1 51
= 1483 1
= 1 6
= 6 1
spec 15 1 3049
spec 14 51 16408
= 1 1483
+ 1 0
s 16411
s 9770
= 16413 198
add0 1
law 16415
refl 16412
law 16417
subst 16414 16411 1 16416 16418
addS 1 0
law 16420
subst 16405 16412 198 16419 16421
refl 16404
law 16423
subst 16410 16404 198 16422 16424
subst 16407 16404 236 16409 16425
refl 198
law 16427
subst 16406 198 236 16426 16428
subst 16405 236 198 16429 16409
spec 1492 1 3049
subst 16403 16404 198 16430 16431
gen 16432
mp 1503 16397 16433
intro 16434
imp 928 1425
imp 1425 928
imp 16437 89
imp 16436 16438
imp 16439 89
imp 1487 16440
imp 16440 1487
imp 16442 89
imp 16441 16443
spec 1481 1 3049
spec 1480 51 16445
mp 16441 3049 3049
intro 16447
intro 16448
mp 16444 16446 16449
intro 16450
dne 16451
mp 1487 16452 3049
mp 16436 3049 3049
intro 16454
intro 16455
mp 16439 16453 16456
intro 16457
dne 16458
mp 928 16459 3049
mp 1425 3049 16460
intro 16461
intro 16462
mp 1488 3049 16463
mp 16442 3049 3049
intro 16465
intro 16466
mp 16444 16446 16467
intro 16468
dne 16469
mp 928 3049 3049
intro 16471
dne 16472
intro 16473
mp 16436 3049 16474
mp 1425 3049 3049
intro 16476
dne 16477
intro 16478
mp 16437 16475 16479
intro 16480
mp 16440 16470 16481
intro 16482
mp 1489 16464 16483
intro 16484
gen 16485
mp 1493 16435 16486
intro 16487
+ 132 1427
= 16489 1429
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
= 117 924
imp 16497 89
all 16498
imp 16499 89
imp 16500 928
imp 928 16500
imp 16502 89
imp 16501 16503
imp 16504 89
imp 16496 16505
imp 16505 16496
imp 16507 89
imp 16506 16508
imp 16509 89
spec 1451 5 3049
spec 16510 1 16511
mp 1446 3049 3049
intro 16513
intro 16514
mp 1449 16512 16515
intro 16516
dne 16517
+ 1184 1427
+ 17 17
+ 16520 906
= 16519 16521
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
+ 138 1427
+ 1184 906
= 16529 16530
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
+ 117 906
= 16489 16538
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16537 16545
+ 384 17
+ 16547 1427
= 16548 16530
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
+ 384 1427
= 16556 16538
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
imp 16555 16563
all 16564
all 16546
all 16566
spec 1465 737 3049
spec 16567 5 16568
spec 16565 1 16569
spec 16546 1 16570
+ 0 1427
= 16572 16521
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
all 16577
imp 16578 89
+ 0 906
= 16519 16580
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
+ 2156 1427
= 16588 16580
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
= 16572 1429
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
= 16588 1429
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
imp 16602 16609
imp 16595 16610
+ 2448 1427
= 16612 16538
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
= 16612 1429
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
imp 1436 16626
imp 16619 16627
all 16628
imp 1436 16496
imp 16545 16630
all 16631
all 16632
spec 1247 737 3049
spec 16633 8 16634
spec 16629 0 16635
spec 16611 924 16636
= 906 18
imp 16638 89
all 16639
imp 16640 89
+ 17 1427
= 16642 16580
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
all 16647
imp 16648 89
imp 932 16649
spec 1182 737 3049
spec 16650 8 16651
imp 1475 16641
imp 16641 1475
imp 16654 89
imp 16653 16655
spec 937 8 3049
mp 16653 3049 3049
intro 16658
intro 16659
mp 16656 16657 16660
intro 16661
dne 16662
mp 1475 16663 3049
mp 16641 16652 16664
mp 16587 16637 16665
+ 16520 1427
= 16667 16580
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
+ 117 117
+ 16675 1427
= 16676 1429
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
+ 16675 906
= 16642 16684
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 16683 16691
= 16642 16538
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
imp 1436 16699
all 16700
spec 1000 737 3049
spec 16701 924 16702
spec 16692 0 16703
+ 5 5
= 906 16705
imp 16706 89
all 16707
imp 16708 89
spec 16650 924 16651
= 16705 924
imp 16711 89
all 16712
imp 16713 89
imp 16714 16709
imp 16709 16714
imp 16716 89
imp 16715 16717
spec 937 924 3049
mp 16715 3049 3049
intro 16720
intro 16721
mp 16718 16719 16722
intro 16723
dne 16724
= 924 924
spec 16712 1 3049
refl 924
law 16728
mp 16726 16727 16729
intro 16730
mp 16714 16725 16731
mp 16709 16710 16732
mp 16674 16704 16733
mp 16579 16666 16734
mp 16528 16571 16735
mp 1436 16518 16736
intro 16737
mp 1476 3049 16738
mp 16654 3049 3049
intro 16740
intro 16741
mp 16656 16657 16742
intro 16743
dne 16744
imp 16649 932
spec 976 737 3049
spec 16746 8 16747
= 16588 16684
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 16683 16609
imp 16755 16756
spec 16629 924 16635
spec 16757 0 16758
imp 16545 16537
imp 16563 16555
all 16761
all 16760
all 16763
spec 1470 737 3049
spec 16764 5 16765
spec 16762 1 16766
spec 16760 1 16767
mp 1447 3049 3049
intro 16769
intro 16770
mp 1449 16512 16771
intro 16772
dne 16773
mp 1445 16774 3049
mp 1436 16768 16775
mp 16528 16759 16776
mp 16674 16777 16733
mp 16587 16748 16778
mp 16641 16745 16779
intro 16780
mp 1477 16739 16781
intro 16782
gen 16783
gen 16784
mp 1482 16488 16785
intro 16786
+ 1504 1308
+ 2156 1310
= 16788 16789
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
+ 8212 12578
+ 2448 11240
= 16797 16798
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
+ 1504 11229
= 16806 16789
imp 16807 89
all 16808
imp 16809 89
spec 16803 5 3049
spec 16808 1 3049
= 16806 1
+ 1162 17
+ 384 11229
+ 16815 117
= 16816 1
+ 1163 17
+ 132 1308
+ 16819 117
= 16820 1
+ 12625 1152
+ 2156 1308
= 1 16823
= 16823 1
+ 1152 12625
+ 7399 12627
= 16827 1
+ 12625 117
+ 17 16829
+ 12627 1
+ 117 16831
+ 12627 118
= 16832 16833
spec 7349 12625 7350
spec 16834 117 16835
+ 117 12625
+ 17 16837
+ 132 12627
+ 117 16839
= 16840 118
= 133 7043
spec 15 117 3049
spec 16842 12625 16843
refl 16838
law 16845
subst 16841 16837 16829 16844 16846
+ 7399 1
+ 117 133
= 16848 16849
spec 11359 117 11360
spec 16850 12625 16851
subst 16828 16838 16830 16847 16852
subst 16828 16830 16822 16836 16853
+ 7399 1308
= 16855 16848
refl 1154
law 16857
subst 16856 1153 12625 12638 16858
= 16823 13320
spec 16842 17 16843
refl 1454
law 16862
subst 16860 1184 1152 16861 16863
subst 16825 1154 16826 16859 16864
subst 16825 16826 16822 16854 16865
subst 16824 1454 16822 16866 16863
+ 16829 17
+ 12627 132
+ 16869 117
= 16870 1
+ 12625 1184
+ 12627 2156
= 16873 16831
refl 16872
law 16875
subst 16874 1184 1152 16861 16876
+ 16869 1
+ 12627 133
= 16878 16879
+ 12771 5
+ 16881 1
+ 12771 8
= 16882 16883
all 16884
spec 23 12625 3049
spec 16885 117 16886
spec 16880 17 16887
subst 16871 16872 16822 16877 16888
= 16820 5445
= 16819 1
= 16819 133
refl 1163
law 16893
subst 16892 1153 12625 12638 16894
subst 16891 16837 16829 16844 16895
refl 16818
law 16897
subst 16890 1163 16829 16896 16898
subst 16821 16868 16822 16889 16899
subst 16821 16822 1454 16867 16900
= 16816 5445
refl 16814
law 16903
subst 16902 1162 1163 3049 16904
subst 16817 16818 1454 16901 16905
+ 12592 1149
= 1 16816
+ 12592 132
+ 16909 17
+ 11196 384
+ 16911 117
= 16912 1
+ 12592 138
+ 11196 1504
+ 11196 1
= 16915 16916
spec 13764 17 13765
refl 16914
law 16919
subst 16917 138 1149 16918 16920
+ 16911 1
+ 11196 7936
= 16922 16923
+ 11315 5
+ 16925 1
+ 11315 8
= 16926 16927
all 16928
spec 23 12592 3049
spec 16929 132 16930
spec 16924 17 16931
subst 16913 16914 16907 16921 16932
= 16815 1
+ 132 12592
spec 13764 12592 13765
= 16815 7936
refl 1162
law 16938
subst 16937 1150 12592 12608 16939
subst 16934 16935 16909 16936 16940
subst 16902 1162 16909 16941 16904
subst 16817 16910 16907 16933 16942
subst 16908 16814 16907 16943 16904
+ 1149 12592
+ 117 384
+ 16946 11196
= 16947 1
+ 17 16909
+ 117 16916
+ 11196 118
= 16950 16951
spec 7349 12592 7350
spec 16952 132 16953
+ 17 16935
+ 384 11196
+ 117 16956
= 16957 118
refl 16955
law 16959
subst 16958 16935 16909 16936 16960
+ 16946 1
+ 117 7936
= 16962 16963
spec 11359 132 11360
spec 16964 12592 16965
subst 16948 16955 16949 16961 16966
subst 16948 16949 16907 16954 16967
+ 16946 11229
= 16969 16962
refl 1151
law 16971
subst 16970 1150 12592 12608 16972
+ 1 11229
= 16806 16974
refl 1453
law 16976
subst 16975 138 1149 16918 16977
subst 16813 1151 16945 16973 16978
subst 16813 16945 16907 16968 16979
subst 16813 16907 16814 16944 16980
subst 16813 16814 1454 16906 16981
mp 1455 16812 16982
intro 16983
mp 16810 16811 16984
intro 16985
mp 16805 3049 16986
intro 16987
gen 16988
mp 1166 3049 16989
intro 16990
dne 16991
mp 16796 3049 16992
intro 16993
gen 16994
mp 1169 3049 16995
intro 16996
dne 16997
intro 16998
gen 16999
gen 17000
gen 17001
gen 17002
mp 1471 16787 17003
intro 17004
+ 532 12578
+ 384 11240
= 17006 17007
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
= 16815 1311
imp 17015 89
all 17016
imp 17017 89
spec 17012 5 3049
spec 17016 1 3049
+ 17 1162
+ 17 1163
= 17021 17022
+ 1 16815
+ 1 16819
= 17024 17025
= 16815 16819
imp 17026 17027
+ 532 11232
+ 1 17029
= 17030 13
= 17029 5
imp 17031 17032
all 17033
spec 46 1162 3049
spec 17034 1163 17035
spec 17028 17 17036
+ 117 16815
= 17038 1
+ 117 16819
= 1 17040
= 17040 1
= 17040 118
refl 17022
law 17044
subst 17043 1163 16829 16896 17045
subst 17042 16830 16822 16836 17046
subst 17041 17022 16822 17047 17045
subst 16825 16822 17022 17048 16866
subst 16813 1454 17022 17049 3049
= 1 16806
subst 17051 1453 16907 16980 16977
= 17038 118
refl 17021
law 17054
subst 17053 1162 16909 16941 17055
subst 17039 16949 16907 16954 17056
subst 17039 16907 1453 17052 17057
subst 17039 1453 17022 17050 17058
mp 17023 17037 17059
mp 1164 17020 17060
intro 17061
mp 17018 17019 17062
intro 17063
mp 17014 3049 17064
intro 17065
gen 17066
mp 1457 3049 17067
intro 17068
dne 17069
mp 1318 3049 17070
intro 17071
gen 17072
mp 1460 3049 17073
intro 17074
dne 17075
intro 17076
gen 17077
gen 17078
gen 17079
gen 17080
mp 1466 17005 17081
intro 17082
spec 937 1 3049
mp 934 3049 3049
intro 17085
intro 17086
mp 936 17084 17087
intro 17088
dne 17089
spec 16746 1 16747
= 1428 16580
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
+ 132 906
= 1428 17099
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
all 17104
imp 17105 89
imp 16496 1436
imp 17106 17107
spec 16633 1 16634
spec 16632 5 17109
spec 17108 0 17110
= 16642 17099
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 16496 17118
spec 16701 5 16702
spec 17119 1 17120
mp 1436 17121 3049
mp 16699 17111 17122
= 906 17
imp 17124 89
all 17125
imp 17126 89
spec 16650 5 16651
imp 1440 17127
imp 17127 1440
imp 17130 89
imp 17129 17131
spec 937 5 3049
mp 17129 3049 3049
intro 17134
intro 17135
mp 17132 17133 17136
intro 17137
dne 17138
mp 1440 17139 3049
mp 17127 17128 17140
mp 17098 17123 17141
mp 16649 17091 17142
mp 932 17090 17143
intro 17144
mp 1441 3049 17145
mp 17130 3049 3049
intro 17147
intro 17148
mp 17132 17133 17149
intro 17150
dne 17151
spec 16746 5 16747
= 16556 1429
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 1436 17160
imp 16563 17161
all 17162
spec 16633 5 16634
spec 17163 1 17164
spec 16631 0 17165
spec 16701 1 16702
spec 16700 5 17167
mp 16699 17168 17122
mp 1436 17166 17169
spec 16650 1 16651
mp 933 3049 3049
intro 17172
intro 17173
mp 936 17084 17174
intro 17175
dne 17176
mp 928 17177 3049
mp 932 17171 17178
mp 16649 17170 17179
mp 17098 17153 17180
mp 17127 17152 17181
intro 17182
mp 1442 17146 17183
intro 17184
intro 17185
mp 1446 3049 17186
+ 51 1427
= 17188 1429
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
+ 51 906
= 1428 17196
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
all 17201
imp 17202 89
= 16489 17196
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
imp 17195 16496
imp 17210 17211
spec 17163 51 17164
spec 17212 1 17213
imp 895 1109
= 907 117
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 905 17220
imp 17221 89
imp 901 17222
imp 17223 89
imp 17215 17224
imp 17225 89
imp 17226 89
all 17227
imp 1397 89
all 17229
imp 17230 89
spec 1143 5 3049
spec 17231 737 17232
imp 895 1082
= 907 132
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 905 17239
imp 17240 89
imp 901 17241
imp 17242 89
imp 17234 17243
imp 17244 89
imp 17245 919
imp 16500 89
all 17246
imp 17247 17248
imp 17248 17247
imp 17250 89
imp 17249 17251
spec 1420 17 3049
mp 17249 3049 3049
intro 17254
intro 17255
mp 17252 17253 17256
intro 17257
dne 17258
mp 17247 17259 3049
spec 17246 1 17260
mp 17226 17261 3049
spec 16700 17 17167
+ 384 906
= 16642 17264
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
all 17269
imp 17270 89
imp 17245 17271
imp 1017 8096
= 1111 384
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
imp 399 17278
imp 17279 89
imp 245 17280
imp 17281 89
imp 17273 17282
imp 17283 89
+ 532 258
= 962 17285
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 17284 17292
all 17293
spec 1133 17 3049
spec 17294 737 17295
spec 17272 1 17296
mp 17226 17297 3049
mp 17118 17263 17298
subst 17160 1 51 17262 17299
mp 17210 3049 17300
intro 17301
gen 17302
mp 17228 17233 17303
intro 17304
dne 17305
mp 17203 17214 17306
= 16642 17196
imp 17308 89
all 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
spec 16700 51 17167
imp 918 89
all 17316
spec 1143 1 3049
spec 1142 737 17318
imp 17226 919
all 17320
imp 16398 17321
imp 17321 16398
imp 17323 89
imp 17322 17324
spec 1420 5 3049
mp 17322 3049 3049
intro 17327
intro 17328
mp 17325 17326 17329
intro 17330
dne 17331
imp 16500 1440
imp 1440 16500
imp 17334 89
imp 17333 17335
mp 17334 3049 3049
intro 17337
intro 17338
mp 17336 3049 17339
intro 17340
dne 17341
mp 1440 17342 3049
mp 16500 3049 17343
intro 17344
mp 16398 17332 17345
spec 17320 1 17346
mp 918 17347 3049
imp 17226 17118
+ 384 258
= 962 17350
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
all 17355
imp 17356 89
imp 1397 17357
all 17358
spec 1133 5 3049
spec 17359 737 17360
spec 17349 1 17361
mp 918 17362 3049
mp 16699 17168 17363
subst 16496 1 51 17348 17364
mp 17203 3049 17365
intro 17366
gen 17367
mp 17317 17319 17368
intro 17369
dne 17370
mp 17314 17315 17371
mp 17195 17307 17372
mp 1436 3049 17373
intro 17374
= 16489 16580
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 16602 16496
imp 17382 17383
spec 17163 0 17164
spec 17384 1 17385
mp 17098 17386 17141
spec 16700 0 17167
mp 1441 3049 3049
intro 17389
intro 17390
mp 1444 3049 17391
intro 17392
dne 17393
mp 1440 17394 3049
mp 928 17177 17395
mp 932 17171 17396
mp 16649 17388 17397
mp 16602 17387 17398
mp 1436 3049 17399
intro 17400
mp 16398 17375 17401
intro 17402
dne 17403
intro 17404
mp 1447 17187 17405
intro 17406
gen 17407
gen 17408
mp 1452 17083 17409
intro 17410
imp 895 919
= 907 51
imp 17413 89
all 17414
imp 17415 89
imp 17416 89
imp 905 17417
imp 17418 89
imp 901 17419
imp 17420 89
imp 17412 17421
imp 17422 89
imp 17423 919
all 17424
imp 1426 17425
imp 17425 1426
imp 17427 89
imp 17426 17428
spec 1420 51 3049
mp 17427 3049 3049
intro 17431
intro 17432
mp 17429 17430 17433
intro 17434
dne 17435
= 738 737
imp 17437 89
all 17438
imp 17439 89
= 17188 17196
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
+ 51 69
+ 51 70
= 17448 17449
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
= 738 5
imp 17457 89
all 17458
imp 17459 89
imp 1017 919
= 1111 51
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
imp 399 17466
imp 17467 89
imp 245 17468
imp 17469 89
imp 17461 17470
imp 17471 89
imp 17472 919
all 17473
imp 17460 17474
imp 17456 17475
= 17448 1378
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
imp 17472 1109
all 17484
imp 191 17485
imp 17483 17486
all 17487
spec 1403 51 3049
spec 17488 51 17489
spec 17476 737 17490
= 16642 1429
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
spec 1257 737 3049
spec 17498 51 17499
mp 17447 17491 17500
+ 737 0
= 17502 737
spec 17438 0 3049
= 17502 1
+ 51 51
= 1 737
= 1 17506
= 17506 1
+ 51 0
s 17510
= 17511 198
refl 17511
law 17513
subst 17512 17510 51 9574 17514
addS 51 0
law 17516
subst 17509 17511 737 17515 17517
refl 17506
law 17519
subst 17508 17506 737 17518 17520
refl 737
law 17522
subst 17507 737 17506 17521 17523
+ 17506 0
add0 17506
law 17526
= 17502 16411
refl 17502
law 17529
subst 17528 737 17506 17521 17530
subst 17505 17525 17506 17527 17531
subst 17505 17506 737 17524 17532
mp 17503 17504 17533
intro 17534
mp 17440 17501 17535
mp 17425 17436 17536
mp 1426 17411 17537
intro 17538
imp 17226 920
spec 922 5 3049
spec 17540 1 17541
mp 918 17542 3049
imp 196 17127
imp 17127 196
imp 17545 89
imp 17544 17546
= 906 117
imp 17548 89
all 17549
imp 17550 89
imp 196 17551
imp 17551 196
imp 17553 89
imp 17552 17554
imp 17555 89
imp 17226 17556
= 70 132
imp 17558 89
all 17559
imp 17560 89
imp 196 17561
imp 17561 196
imp 17563 89
imp 17562 17564
imp 17565 89
imp 1397 17566
all 17567
spec 1375 5 3049
spec 17568 737 17569
spec 17557 1 17570
mp 918 17571 3049
mp 17544 3049 3049
intro 17573
intro 17574
mp 17547 17572 17575
intro 17576
dne 17577
mp 196 17578 3049
mp 17127 17152 17579
mp 1440 3049 17580
intro 17581
mp 197 17543 17582
intro 17583
gen 17584
intro 17585
mp 1416 3049 17586
= 0 51
imp 9554 89
all 17589
imp 17590 89
spec 13984 51 13985
mp 17591 17592 15314
spec 17320 1 3049
mp 918 17594 3049
imp 17226 196
all 17596
imp 1440 17597
imp 17597 1440
imp 17599 89
imp 17598 17600
spec 1411 5 3049
mp 17598 3049 3049
intro 17603
intro 17604
mp 17601 17602 17605
intro 17606
dne 17607
mp 1440 17608 3049
spec 17596 1 17609
mp 918 17610 3049
subst 896 1 0 17611 5110
subst 7650 1 51 17595 17612
mp 17588 17593 17613
mp 89 3049 17614
intro 17615
gen 17616
mp 17317 17319 17617
intro 17618
dne 17619
intro 17620
intro 17621
mp 1417 17587 17622
intro 17623
gen 17624
mp 1421 17539 17625
intro 17626
+ 117 69
+ 0 70
= 17628 17629
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 1122 196
all 17637
imp 249 17638
imp 17636 17639
spec 1403 1 3049
spec 1402 0 17641
spec 17640 737 17642
mp 16649 17643 17179
= 17506 737
spec 899 51 3049
mp 17645 17646 17524
intro 17647
mp 901 17644 17648
intro 17649
mp 1407 3049 17650
spec 17596 1 3049
mp 918 17652 3049
subst 16496 1 0 17653 17364
mp 17098 3049 17654
intro 17655
gen 17656
mp 17317 17319 17657
intro 17658
dne 17659
mp 16649 17091 17660
mp 932 17090 17661
intro 17662
mp 1408 17651 17663
intro 17664
gen 17665
mp 1412 17627 17666
intro 17667
= 174 132
imp 17669 89
all 17670
imp 17671 89
imp 1022 109
imp 17672 17673
imp 1235 17674
all 17675
spec 1225 5 3049
spec 17676 1 17677
spec 1223 17 17678
+ 384 153
= 17680 1123
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
all 17685
imp 17686 89
+ 532 980
= 979 17688
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
+ 532 978
= 17696 981
imp 17697 89
all 17698
imp 17699 89
imp 17700 89
all 17701
imp 17702 89
imp 17703 988
imp 17695 17704
+ 117 1310
= 16819 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
all 17711
imp 17712 89
+ 117 1308
+ 17 1310
= 17714 17715
imp 17716 89
all 17717
imp 17718 89
imp 17719 89
all 17720
imp 17721 89
= 16819 17715
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
all 17727
imp 17728 89
imp 17722 17729
imp 17713 17730
all 17731
all 17732
spec 1247 5 3049
spec 17733 1 17734
spec 1245 117 17735
spec 17705 17 17736
imp 1016 8096
= 1084 384
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
imp 443 17743
imp 17744 89
imp 513 17745
imp 17746 89
imp 17738 17747
imp 17748 89
= 989 17688
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17749 17756
imp 1017 7045
= 1111 532
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 399 17763
imp 17764 89
imp 245 17765
imp 17766 89
imp 17758 17767
imp 17768 89
+ 539 258
= 962 17770
imp 17771 89
all 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17769 17777
all 17778
spec 1133 117 3049
spec 17779 5 17780
spec 17757 1 17781
mp 1397 17782 3049
mp 17357 17737 17783
mp 17687 17784 3049
mp 1130 17679 17785
mp 1394 3049 3049
intro 17787
intro 17788
mp 1396 3049 17789
intro 17790
dne 17791
imp 8695 249
imp 15338 17793
imp 113 249
imp 245 17795
all 17796
spec 130 51 3049
spec 17797 173 17798
spec 17794 5 17799
imp 102 240
spec 180 0 3049
spec 17801 17 17802
spec 102 17 3049
mp 16008 17803 17804
mp 15334 17800 17805
mp 1988 17806 3049
mp 245 17792 17807
mp 399 3049 3049
intro 17809
intro 17810
mp 1392 17808 17811
intro 17812
dne 17813
mp 399 17786 17814
mp 1988 17815 3049
intro 17816
gen 17817
intro 17818
intro 17819
gen 17820
gen 17821
gen 17822
mp 1404 17668 17823
intro 17824
+ 132 153
= 17826 963
imp 17827 89
all 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
+ 0 980
= 989 17834
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17841 951
spec 976 5 3049
spec 17842 17 17843
+ 384 978
= 17845 981
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
+ 17 1150
= 17853 1163
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
all 17858
imp 17859 89
imp 1235 17860
all 17861
spec 1000 5 3049
spec 17862 1 17863
spec 998 17 17864
+ 384 980
= 989 17866
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 1095 17873
spec 17294 5 17295
spec 17874 1 17875
mp 1122 17876 3049
mp 1130 17865 17877
subst 17852 1 0 3049 17878
mp 17833 17844 17879
intro 17880
mp 1368 3049 17881
imp 1016 196
= 1084 0
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
imp 443 17888
imp 17889 89
imp 513 17890
imp 17891 89
imp 17883 17892
imp 17893 89
imp 17894 89
all 17895
imp 1360 89
all 17897
imp 17898 89
spec 1143 0 3049
spec 17899 5 17900
imp 6618 196
+ 980 5
= 17903 0
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
imp 1022 17908
imp 17909 89
imp 379 17910
imp 17911 89
imp 17902 17912
imp 17913 89
imp 17914 196
spec 1362 17 3049
spec 17915 1 17916
mp 17894 17917 3049
= 17845 17834
imp 17919 89
all 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 17925 109
imp 109 17925
imp 17927 89
imp 17926 17928
= 17 132
imp 6618 17930
+ 980 117
= 17932 384
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
imp 2522 17937
imp 17938 89
imp 379 17939
imp 17940 89
imp 17931 17941
imp 17942 89
+ 532 1150
+ 0 1153
= 17944 17945
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
imp 17952 1070
imp 1070 17952
imp 17954 89
imp 17953 17955
imp 17956 89
imp 17914 17957
imp 17943 17958
= 5 384
imp 1276 17960
= 1283 532
imp 17962 89
all 17963
imp 17964 89
imp 17965 89
imp 531 17966
imp 17967 89
imp 1282 17968
imp 17969 89
imp 17961 17970
imp 17971 89
imp 1276 196
= 1296 0
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
imp 1063 17978
imp 17979 89
imp 1282 17980
imp 17981 89
imp 17973 17982
imp 17983 89
+ 539 1308
+ 0 1310
= 17985 17986
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
all 17991
imp 17992 89
imp 17993 109
imp 109 17993
imp 17995 89
imp 17994 17996
imp 17997 89
imp 17984 17998
imp 17972 17999
all 18000
= 5 532
imp 11466 18002
= 236 532
imp 18004 89
all 18005
imp 18006 89
+ 1310 17
= 18008 539
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
imp 703 18013
imp 18014 89
imp 18007 18015
imp 18016 89
imp 18003 18017
imp 18018 89
imp 11466 1109
= 7 532
imp 18021 89
all 18022
imp 18023 89
+ 1310 5
= 18025 117
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
imp 18024 18030
imp 18031 89
imp 18007 18032
imp 18033 89
imp 18020 18034
imp 18035 89
+ 710 12578
+ 132 11240
= 18037 18038
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18045 109
imp 109 18045
imp 18047 89
imp 18046 18048
imp 18049 89
imp 18036 18050
imp 18019 18051
all 18052
all 18053
imp 11531 1277
= 236 539
imp 18056 89
all 18057
imp 18058 89
+ 11240 17
= 18060 132
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
imp 1899 18065
imp 18066 89
imp 18059 18067
imp 18068 89
imp 18055 18069
imp 18070 89
imp 11531 1109
= 7 539
imp 18073 89
all 18074
imp 18075 89
+ 11240 5
= 18077 117
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
imp 18076 18082
imp 18083 89
imp 18059 18084
imp 18085 89
imp 18072 18086
imp 18087 89
+ 384 13038
+ 132 13153
= 18089 18090
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
all 18095
imp 18096 89
imp 18097 109
imp 109 18097
imp 18099 89
imp 18098 18100
imp 18101 89
imp 18088 18102
imp 18071 18103
all 18104
all 18105
all 18106
spec 1329 17 3049
spec 18107 117 18108
spec 18054 0 18109
spec 18001 5 18110
spec 17959 1 18111
mp 1343 18112 3049
mp 17894 18113 3049
mp 17926 3049 3049
intro 18115
intro 18116
mp 17929 18114 18117
intro 18118
dne 18119
= 258 132
imp 18121 89
all 18122
imp 18123 89
= 980 5
imp 18125 89
all 18126
imp 18127 89
= 17853 17945
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
all 18133
imp 18134 89
imp 18128 18135
spec 1182 17 3049
spec 18136 117 18137
mp 18124 18138 3049
mp 17925 18120 18139
subst 1070 1 0 17918 18140
mp 1017 3049 18141
intro 18142
gen 18143
mp 17896 17901 18144
intro 18145
dne 18146
intro 18147
mp 1369 17882 18148
intro 18149
intro 18150
gen 18151
gen 18152
gen 18153
mp 1376 17825 18154
intro 18155
imp 1017 2154
+ 70 0
= 18158 0
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
imp 245 18163
imp 18164 89
imp 245 18165
imp 18166 89
imp 18157 18167
imp 18168 89
= 1332 0
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
imp 816 18174
imp 18175 89
imp 513 18176
imp 18177 89
imp 1018 18178
imp 18179 89
imp 17894 109
imp 18180 18181
imp 6618 1017
+ 980 17
= 18184 0
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
imp 17672 18189
imp 18190 89
imp 379 18191
imp 18192 89
imp 18183 18193
imp 18194 89
imp 17914 109
imp 18195 18196
all 18197
all 18182
all 18199
spec 1348 0 3049
spec 18200 5 18201
spec 18198 1 18202
spec 18182 0 18203
mp 1360 18204 3049
mp 18157 3049 13946
mp 245 3049 3049
* 5 0
+ 18208 0
= 18209 0
spec 18160 0 3049
* 17 0
+ 18212 0
= 18213 1
= 18213 16411
mul0 5
law 18216
refl 18209
law 18218
subst 18215 18208 0 18217 18219
subst 18214 4707 0 4712 18220
mp 18210 18211 18221
intro 18222
mp 18162 18207 18223
intro 18224
intro 18225
mp 18166 18206 18226
intro 18227
mp 18169 18205 18228
intro 18229
gen 18230
gen 18231
mp 1363 18156 18232
intro 18233
imp 1016 89
imp 2522 1334
imp 18236 89
= 18184 384
imp 18238 89
all 18239
imp 18240 89
imp 18241 89
imp 17672 18242
imp 18243 89
imp 1053 18239
imp 18245 89
imp 109 8688
+ 978 117
= 18248 384
imp 18249 89
imp 2343 18250
imp 18251 89
+ 11228 132
= 18253 532
imp 18254 89
imp 8834 18255
imp 18256 89
+ 1150 1
= 18258 532
imp 18259 89
imp 18024 18260
imp 18261 89
imp 14059 89
imp 37 18263
imp 18264 89
imp 18262 18265
imp 18257 18266
+ 11231 384
= 18268 539
imp 18269 89
imp 8937 18270
imp 18271 89
+ 1308 1
= 18273 539
imp 18274 89
imp 18076 18275
imp 18276 89
imp 7082 89
imp 1069 18278
imp 18279 89
imp 18277 18280
imp 18272 18281
all 18282
+ 12794 17
= 18284 710
imp 18285 89
imp 8462 18286
imp 18287 89
= 7 710
imp 18289 89
all 18290
imp 18291 89
+ 12578 1
= 18293 710
imp 18294 89
imp 18292 18295
imp 18296 89
= 132 5
imp 18298 1071
imp 18299 89
imp 18297 18300
imp 18288 18301
all 18302
all 18303
= 685 799
imp 18305 89
all 18306
imp 18307 89
* 710 117
+ 18309 17
= 18310 799
imp 18311 89
imp 18308 18312
imp 18313 89
+ 13038 1
= 18315 799
imp 18316 89
imp 3585 18317
imp 18318 89
imp 18319 1073
imp 18314 18320
all 18321
all 18322
all 18323
= 1055 1543
imp 18325 89
imp 1053 18326
imp 18327 89
= 1064 1543
imp 18329 89
imp 1063 18330
imp 18331 89
imp 18332 1073
imp 18328 18333
all 18334
all 18335
all 18336
all 18337
spec 1080 384 3049
spec 18338 132 18339
spec 18324 5 18340
spec 18304 117 18341
spec 18283 1 18342
spec 18267 17 18343
mp 18252 18344 3049
mp 18246 18345 3049
mp 8687 3049 3049
intro 18347
intro 18348
mp 18247 18346 18349
intro 18350
dne 18351
intro 18352
mp 1053 3049 3049
mp 18238 18354 3049
intro 18355
mp 18246 18353 18356
mp 8687 3049 18357
intro 18358
gen 18359
mp 18240 3049 18360
intro 18361
dne 18362
intro 18363
mp 18241 3049 3049
intro 18365
intro 18366
mp 18243 3049 18367
intro 18368
dne 18369
mp 18241 18364 18370
intro 18371
mp 17672 3049 3049
intro 18373
intro 18374
mp 18243 3049 18375
intro 18376
dne 18377
mp 17672 18372 18378
intro 18379
= 5 132
imp 6618 18381
imp 379 18244
imp 18383 89
imp 18382 18384
mp 18383 3049 3049
intro 18386
intro 18387
mp 18385 3049 18388
intro 18389
dne 18390
= 0 117
imp 18392 89
spec 7653 117 7654
spec 102 117 3049
mp 16045 18394 18395
subst 196 0 117 3049 7659
mp 6618 3049 18397
intro 18398
mp 18393 18396 18399
mp 379 18391 18400
mp 18244 18380 18401
intro 18402
mp 2522 3049 3049
mp 1333 18404 3049
intro 18405
mp 18237 18403 18406
mp 37 3049 18407
intro 18408
gen 18409
mp 1335 3049 18410
intro 18411
dne 18412
intro 18413
mp 1336 3049 3049
intro 18415
intro 18416
mp 1338 3049 18417
intro 18418
dne 18419
mp 1336 18414 18420
intro 18421
mp 816 3049 3049
intro 18423
intro 18424
mp 1338 3049 18425
intro 18426
dne 18427
mp 816 18422 18428
intro 18429
mp 1340 3049 3049
intro 18431
intro 18432
mp 1342 3049 18433
intro 18434
dne 18435
= 0 17
imp 18437 89
spec 7653 17 7654
mp 16008 18439 17804
subst 196 0 17 3049 7659
mp 1016 3049 18441
intro 18442
mp 18438 18440 18443
mp 513 18436 18444
mp 1339 18430 18445
mp 109 3049 18446
intro 18447
mp 1083 3049 3049
intro 18449
intro 18450
mp 1094 3049 18451
intro 18452
dne 18453
mp 1016 18454 3049
subst 896 1 117 18455 5110
mp 1331 3049 3049
intro 18457
intro 18458
mp 1342 3049 18459
intro 18460
dne 18461
mp 1016 18462 3049
subst 1070 117 1 18456 18463
mp 109 3049 18464
intro 18465
mp 18235 18448 18466
intro 18467
dne 18468
intro 18469
intro 18470
gen 18471
gen 18472
gen 18473
gen 18474
mp 1349 18234 18475
intro 18476
imp 1276 89
+ 132 12578
+ 17 11240
= 18479 18480
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
all 18485
imp 18486 89
= 685 532
imp 18488 89
all 18489
imp 18490 89
imp 18024 1070
imp 18491 18492
imp 18487 18493
+ 117 13038
+ 17 13153
= 18495 18496
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
all 18501
imp 18502 89
imp 18076 109
imp 1899 18504
imp 18503 18505
all 18506
spec 1225 132 3049
spec 18507 5 18508
spec 18494 1 18509
= 1309 17715
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
+ 384 1310
= 17714 18518
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
+ 532 11240
= 18479 18526
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
= 17006 18480
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 18540 18487
imp 18533 18541
+ 117 13153
= 18089 18543
imp 18544 89
all 18545
imp 18546 89
imp 18547 89
all 18548
imp 18549 89
= 18089 18496
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
imp 18503 18557
imp 18550 18558
all 18559
* 799 5
+ 132 18561
* 799 1
+ 117 18563
= 18562 18564
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
+ 117 18561
+ 17 18563
= 18572 18573
imp 18574 89
all 18575
imp 18576 89
imp 18577 89
all 18578
imp 18579 89
= 18562 18573
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
all 18585
imp 18586 89
imp 18580 18587
imp 18571 18588
all 18589
all 18590
spec 1247 132 3049
spec 18591 5 18592
spec 18560 117 18593
spec 18542 1 18594
imp 11466 8096
= 18025 384
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
imp 18024 18601
imp 18602 89
imp 18007 18603
imp 18604 89
imp 18596 18605
imp 18606 89
+ 17 12578
= 18608 18526
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
all 18613
imp 18614 89
imp 18607 18615
spec 17779 132 17780
spec 18616 5 18617
mp 1294 18618 3049
mp 18525 18595 18619
+ 384 12578
= 18621 18480
imp 18622 89
all 18623
imp 18624 89
imp 18625 89
all 18626
imp 18627 89
imp 18628 18540
imp 17014 18629
+ 539 13038
= 18631 18543
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
= 18631 18496
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 18503 18645
imp 18638 18646
all 18647
spec 18591 117 18592
spec 18648 17 18649
spec 18630 1 18650
mp 1318 18651 3049
+ 17 1308
= 18653 1311
imp 18654 89
all 18655
imp 18656 89
imp 18657 89
all 18658
imp 18659 89
+ 117 12578
= 18661 18480
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
all 18666
imp 18667 89
+ 117 11240
= 18608 18669
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 18668 18676
+ 17 13038
= 18678 18543
imp 18679 89
all 18680
imp 18681 89
imp 18682 89
all 18683
imp 18684 89
imp 18503 18685
all 18686
spec 1000 132 3049
spec 18687 1 18688
spec 18677 17 18689
imp 11466 1082
= 18025 132
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 18024 18696
imp 18697 89
imp 18007 18698
imp 18699 89
imp 18691 18700
imp 18701 89
= 18608 17007
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18702 18709
spec 17294 132 17295
spec 18710 1 18711
mp 1307 18712 3049
mp 18660 18690 18713
mp 17729 18652 18714
mp 18517 18620 18715
mp 17722 18510 18716
mp 1291 3049 3049
intro 18718
intro 18719
mp 1293 3049 18720
intro 18721
dne 18722
= 0 132
imp 18724 89
spec 7653 132 7654
spec 102 132 3049
mp 16084 18726 18727
subst 196 0 132 3049 7659
mp 1276 3049 18729
intro 18730
mp 18725 18728 18731
mp 1282 18723 18732
mp 531 3049 3049
intro 18734
intro 18735
mp 1289 18733 18736
intro 18737
dne 18738
mp 531 18717 18739
mp 1304 3049 3049
intro 18741
intro 18742
mp 1306 3049 18743
intro 18744
dne 18745
mp 1282 18746 18732
mp 1063 3049 3049
intro 18748
intro 18749
mp 1302 18747 18750
intro 18751
dne 18752
mp 1063 18740 18753
mp 109 3049 18754
intro 18755
mp 1295 3049 3049
intro 18757
intro 18758
mp 1306 3049 18759
intro 18760
dne 18761
mp 1276 18762 3049
subst 896 1 17 18763 5110
+ 384 1259
+ 132 48
= 18765 18766
imp 18767 89
all 18768
imp 18769 89
imp 18770 89
all 18771
imp 18772 89
imp 18773 8687
imp 8687 18773
imp 18775 89
imp 18774 18776
+ 532 1259
= 18778 1261
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18785 14059
imp 14059 18785
imp 18787 89
imp 18786 18788
imp 18789 89
spec 1274 117 3049
spec 18790 17 18791
mp 18774 3049 3049
intro 18793
intro 18794
mp 18777 18792 18795
intro 18796
dne 18797
+ 532 69
+ 384 70
= 18799 18800
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
subst 18807 132 0 3049 3049
mp 18773 18798 18808
subst 14059 17 1 18764 18809
mp 1278 3049 3049
intro 18811
intro 18812
mp 1293 3049 18813
intro 18814
dne 18815
mp 1276 18816 3049
subst 1070 117 1 18810 18817
mp 109 3049 18818
intro 18819
mp 18478 18756 18820
intro 18821
dne 18822
intro 18823
mp 1319 3049 18824
= 17714 1311
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
all 18830
imp 18831 89
= 1309 17706
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
= 17006 18038
imp 18840 89
all 18841
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
imp 18487 18540
imp 18846 18847
spec 18648 5 18649
spec 18848 17 18849
= 18608 18038
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
imp 18487 18857
spec 18687 5 18688
spec 18858 117 18859
mp 18525 18860 18619
mp 18839 18850 18861
subst 1109 5 1 3049 4836
subst 18709 1 5 18863 18713
mp 18832 18862 18864
intro 18865
mp 1320 18825 18866
intro 18867
intro 18868
intro 18869
gen 18870
gen 18871
gen 18872
gen 18873
gen 18874
mp 1330 18477 18875
intro 18876
* 0 17
+ 132 18878
= 18879 1
= 1260 1
add0 17
law 18882
= 1260 118
spec 49 1 3049
refl 1261
law 18886
subst 18884 48 0 18885 18887
subst 18881 9772 17 18883 18888
subst 18880 1261 17 18889 3049
= 1 18879
add0 117
law 18892
= 18879 133
spec 49 5 3049
refl 1260
law 18896
subst 18894 1259 0 18895 18897
subst 18880 9780 117 18893 18898
subst 18891 1260 117 18899 18897
subst 14059 1260 17 18890 18900
mp 8687 3049 18901
intro 18902
gen 18903
mp 1264 3049 18904
intro 18905
dne 18906
mp 37 3049 18907
intro 18908
gen 18909
mp 1267 3049 18910
intro 18911
dne 18912
intro 18913
mp 1269 3049 18914
+ 132 1259
= 18916 1261
imp 18917 89
all 18918
imp 18919 89
imp 18920 89
all 18921
imp 18922 89
+ 17 1259
= 18924 1261
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
spec 1257 0 3049
spec 18931 5 18932
subst 18923 5 1 3049 18933
intro 18934
mp 1270 18915 18935
intro 18936
gen 18937
gen 18938
mp 1275 18877 18939
intro 18940
+ 5 18212
+ 5 70
= 18942 18943
imp 18944 89
all 18945
imp 18946 89
spec 1254 0 3049
+ 1 18208
= 18949 18949
spec 18945 0 3049
refl 18949
law 18952
mp 18950 18951 18953
intro 18954
mp 18947 18948 18955
intro 18956
gen 18957
gen 18958
mp 1258 18941 18959
intro 18960
= 18621 18038
imp 18962 89
all 18963
imp 18964 89
imp 18965 89
all 18966
+ 384 13153
= 18631 18968
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
all 18973
imp 18974 89
+ 710 18561
+ 532 18563
= 18976 18977
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
all 18982
imp 18983 89
* 710 138
+ 539 18985
= 18986 18968
imp 18987 89
all 18988
imp 18989 89
spec 18982 140 3049
* 539 140
+ 532 18992
* 539 25
+ 132 18994
= 18993 18995
spec 18988 25 3049
= 18986 1
+ 17029 12578
* 710 132
+ 539 19000
* 710 17
+ 19001 19002
= 19003 1
+ 384 12916
+ 19005 12578
+ 532 18309
+ 19007 19002
= 19008 1
+ 18621 12916
+ 532 19002
+ 19011 18309
= 19012 1
+ 18038 12916
+ 18089 18309
= 19015 1
+ 12771 132
+ 11241 19017
* 710 140
+ 384 19019
= 1 19020
= 19020 1
+ 11241 12771
+ 132 19023
* 5 710
+ 19025 13482
+ 384 19026
= 19027 1
+ 132 12771
+ 11241 19029
+ 384 13482
+ 19025 19031
+ 19025 1
= 19032 19033
spec 13764 12771 13765
refl 19030
law 19036
subst 19034 19029 19017 19035 19037
+ 384 19033
+ 19025 7936
= 19039 19040
+ 532 8
+ 5 1622
= 19042 19043
all 19044
spec 34 132 3049
spec 19045 11241 19046
spec 19041 12771 19047
subst 19028 19030 19018 19038 19048
= 19020 7936
= 19019 1
* 539 42
* 710 1211
= 19053 1
+ 11240 12916
+ 13038 18309
= 19056 1
+ 11241 12916
+ 19025 18309
= 19059 19033
* 1 710
= 13153 19061
spec 66 539 3049
spec 19062 17 19063
refl 19058
law 19065
subst 19060 12916 12771 19064 19066
+ 1 18309
= 19056 19068
spec 19062 1 19063
refl 19055
law 19071
subst 19069 11240 11241 19070 19072
subst 19057 19058 19023 19067 19073
* 799 8
+ 18561 18563
= 19075 19076
all 19077
spec 74 539 3049
spec 19078 1 19079
spec 13155 17 19080
subst 19054 19055 19023 19074 19081
= 19019 13153
refl 18994
law 19084
subst 19083 25 42 7338 19085
subst 19051 19052 19023 19082 19086
refl 18995
law 19088
subst 19050 18994 19023 19087 19089
subst 19022 19024 19018 19049 19090
subst 19021 18995 19018 19091 19089
+ 11241 132
+ 19093 12771
+ 19025 384
+ 19095 13482
= 19096 1
+ 19095 1
= 19098 19040
* 17 799
+ 19100 5
+ 19101 1
+ 19100 8
= 19102 19103
all 19104
spec 23 11241 3049
spec 19105 132 19106
spec 19099 12771 19107
subst 19097 19030 19018 19038 19108
+ 19093 12916
+ 19095 18309
= 19111 19098
refl 19110
law 19113
subst 19112 12916 12771 19064 19114
= 19015 19068
= 18089 1
+ 132 11241
spec 13764 11241 13765
= 18089 7936
refl 18038
law 19121
subst 19120 11240 11241 19070 19122
subst 19117 19118 19093 19119 19123
refl 19014
law 19125
subst 19116 18038 19093 19124 19126
subst 19016 19110 19094 19115 19127
subst 19016 19094 19018 19109 19128
subst 19016 19018 18995 19092 19129
= 19012 19068
refl 19010
law 19132
subst 19131 18621 18038 3049 19133
subst 19013 19014 18995 19130 19134
+ 12771 384
+ 12861 19136
= 1 19012
+ 12861 384
+ 19139 12771
* 17 710
+ 19141 532
+ 19142 13482
= 19143 1
+ 384 12771
+ 12861 19145
+ 532 13482
+ 19141 19147
+ 19141 1
= 19148 19149
spec 10961 12771 10962
refl 19146
law 19152
subst 19150 19145 19136 19151 19153
+ 19142 1
+ 19141 1622
= 19155 19156
* 117 799
+ 19158 5
+ 19159 1
+ 19158 8
= 19160 19161
all 19162
spec 23 12861 3049
spec 19163 384 19164
spec 19157 12771 19165
subst 19144 19146 19137 19154 19166
+ 19139 12916
+ 19142 18309
= 19169 19155
refl 19168
law 19171
subst 19170 12916 12771 19064 19172
= 19011 1
+ 384 12861
spec 10961 12861 10962
= 19011 1622
spec 19062 5 19063
refl 18621
law 19179
subst 19177 12578 12861 19178 19180
subst 19174 19175 19139 19176 19181
subst 19131 18621 19139 19182 19133
subst 19013 19168 19140 19173 19183
subst 19013 19140 19137 19167 19184
subst 19138 19010 19137 19185 19133
+ 19136 12861
+ 13482 532
+ 19188 19141
= 19189 1
+ 12771 19139
+ 13482 19149
+ 13482 1
+ 19141 19193
= 19192 19194
* 132 799
+ 19196 8
+ 19196 1
+ 5 19198
= 19197 19199
all 19200
spec 34 12771 3049
spec 19201 12861 19202
spec 19195 384 19203
+ 12771 19175
+ 532 19141
+ 13482 19206
= 19207 19193
refl 19205
law 19209
subst 19208 19175 19139 19176 19210
+ 19188 1
+ 13482 1622
= 19212 19213
+ 19196 5
+ 19215 1
= 19216 19197
all 19217
spec 23 12771 3049
spec 19218 384 19219
spec 19214 12861 19220
subst 19190 19205 19191 19211 19221
subst 19190 19191 19137 19204 19222
+ 19136 12578
+ 19188 19002
= 19225 19212
refl 19224
law 19227
subst 19226 12578 12861 19178 19228
+ 1 19002
= 19008 19230
= 19007 1
= 19007 1622
refl 19005
law 19234
subst 19233 12916 12771 19064 19235
subst 19232 19145 19136 19151 19236
refl 19006
law 19238
subst 19231 19005 19136 19237 19239
subst 19009 19224 19187 19229 19240
subst 19009 19187 19137 19223 19241
subst 19009 19137 19010 19186 19242
subst 19009 19010 18995 19135 19243
= 19003 19230
refl 18999
law 19246
subst 19245 17029 19005 3049 19247
subst 19004 19006 18995 19244 19248
+ 11315 532
+ 12861 19250
= 1 19003
+ 19250 12861
+ 11342 539
+ 19254 19141
= 19255 1
+ 12861 532
+ 11315 19257
+ 11342 19149
+ 19141 11344
= 19259 19260
* 384 799
+ 19262 8
+ 19262 1
+ 5 19264
= 19263 19265
all 19266
spec 34 11315 3049
spec 19267 12861 19268
spec 19261 532 19269
+ 532 12861
+ 11315 19271
+ 539 19141
+ 11342 19273
= 19274 11344
spec 10832 12861 10833
refl 19272
law 19277
subst 19275 19271 19257 19276 19278
+ 19254 1
+ 11342 5264
= 19280 19281
+ 19262 5
+ 19283 1
= 19284 19263
all 19285
spec 23 11315 3049
spec 19286 532 19287
spec 19282 12861 19288
subst 19256 19272 19258 19279 19289
subst 19256 19258 19251 19270 19290
+ 19250 12578
+ 19254 19002
= 19293 19280
refl 19292
law 19295
subst 19294 12578 12861 19178 19296
= 19001 1
+ 532 11315
spec 10832 11315 10833
= 19001 5264
spec 19062 117 19063
refl 17029
law 19303
subst 19301 11232 11315 19302 19304
subst 19298 19299 19250 19300 19305
subst 19245 17029 19250 19306 19247
subst 19004 19292 19253 19297 19307
subst 19004 19253 19251 19291 19308
subst 19252 18999 19251 19309 19247
+ 12861 11315
+ 532 19311
+ 19141 11342
+ 539 19313
= 19314 1
+ 12861 19299
+ 539 11342
+ 19141 19317
= 19318 19149
refl 19316
law 19320
subst 19319 19299 19250 19300 19321
+ 539 19149
+ 19141 5264
= 19323 19324
spec 10946 12861 10947
spec 19325 11315 19326
subst 19315 19316 19251 19322 19327
= 18986 5264
= 18985 1
* 539 1211
* 710 1149
= 19332 1
+ 12578 11232
+ 19002 19000
= 19335 1
+ 12861 11232
+ 19141 19000
= 19338 19149
refl 19337
law 19340
subst 19339 11232 11315 19302 19341
+ 1 19000
= 19335 19343
refl 19334
law 19345
subst 19344 12578 12861 19178 19346
subst 19336 19337 19311 19342 19347
* 710 25
+ 19002 13153
= 19349 19350
spec 19078 5 19079
spec 19351 117 19352
subst 19333 19334 19311 19348 19353
= 18985 13153
spec 16842 5 16843
refl 18992
law 19357
subst 19355 140 1211 19356 19358
subst 19330 19331 19311 19354 19359
refl 18993
law 19361
subst 19329 18992 19311 19360 19362
subst 18998 19312 19251 19328 19363
subst 18998 19251 18999 19310 19364
subst 18998 18999 18995 19249 19365
mp 18996 18997 19366
intro 19367
mp 18990 18991 19368
intro 19369
mp 18984 3049 19370
intro 19371
gen 19372
mp 18964 3049 19373
intro 19374
dne 19375
mp 18975 3049 19376
intro 19377
gen 19378
mp 18967 3049 19379
intro 19380
dne 19381
mp 18846 3049 19382
intro 19383
gen 19384
mp 1166 3049 19385
intro 19386
dne 19387
mp 18839 3049 19388
intro 19389
gen 19390
mp 1169 3049 19391
intro 19392
dne 19393
intro 19394
intro 19395
gen 19396
gen 19397
gen 19398
gen 19399
mp 1248 18961 19400
intro 19401
imp 284 1070
imp 126 19403
spec 219 5 3049
spec 19404 1 19405
= 685 5448
imp 19407 89
all 19408
imp 19409 89
imp 19410 126
imp 1242 19411
+ 5 384
= 174 19413
imp 19414 89
all 19415
imp 19416 89
imp 19417 113
imp 17722 19418
all 19419
spec 1219 17 3049
spec 19420 5 19421
spec 19412 1 19422
mp 988 19423 3049
= 118 1211
imp 19425 89
all 19426
imp 19427 89
imp 655 13952
imp 2522 19429
spec 13957 17 13958
spec 19430 42 19431
mp 816 19432 3049
spec 19426 1 3049
mp 7434 19434 7338
intro 19435
mp 19428 19433 19436
mp 1215 19424 19437
mp 113 19406 19438
= 7 1152
imp 19440 89
all 19441
imp 19442 89
= 174 5448
imp 19444 89
all 19445
imp 19446 89
imp 19447 113
imp 1235 19448
spec 19420 1 19421
spec 19449 5 19450
+ 132 1153
= 17853 19452
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 1242 19459
= 18653 17706
imp 19461 89
all 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
imp 17722 19467
all 19468
spec 1000 17 3049
spec 19469 5 19470
spec 19460 1 19471
mp 988 19472 3049
mp 997 19451 19473
= 118 1152
imp 19475 89
all 19476
imp 19477 89
imp 655 191
imp 17672 19479
all 13954
spec 130 198 3049
spec 19481 17 19482
spec 19480 7428 19483
mp 443 19484 3049
= 18 7428
spec 19476 5 3049
spec 7336 5 7337
mp 19486 19487 19488
intro 19489
mp 19478 19485 19490
mp 19443 19474 19491
mp 209 19439 19492
intro 19493
intro 19494
intro 19495
gen 19496
gen 19497
gen 19498
mp 1226 19402 19499
intro 19500
= 7329 17
imp 19502 89
all 19503
imp 19504 89
= 685 1149
imp 19506 89
all 19507
imp 19508 89
+ 1149 1
= 19510 5
imp 19511 89
all 19512
imp 19513 89
imp 19514 13952
imp 19509 19515
spec 13957 42 13958
spec 19516 5 19517
mp 1215 19518 3049
imp 191 19514
imp 1235 19520
+ 17 384
+ 19522 1
= 19523 5
imp 19524 89
all 19525
imp 19526 89
imp 191 19527
imp 17722 19528
all 19529
spec 1209 17 3049
spec 19530 1 19531
spec 19521 5 19532
mp 997 19533 19473
imp 292 443
spec 579 5 3049
spec 19535 1 19536
mp 205 19537 3049
mp 399 19534 19538
mp 19505 19519 19539
mp 9737 13948 19540
intro 19541
dne 19542
intro 19543
intro 19544
gen 19545
gen 19546
gen 19547
mp 1220 19501 19548
intro 19549
= 25 173
imp 19551 89
all 19552
imp 19553 89
imp 13952 126
imp 9654 19555
= 133 17
imp 19557 89
all 19558
imp 19559 89
imp 113 655
imp 19560 19561
all 19562
spec 130 5 3049
spec 19563 6 19564
spec 19556 1 19565
spec 107 5 3049
mp 19554 19566 19567
mp 191 19568 3049
= 16848 17
imp 19570 89
all 19571
imp 19572 89
= 164 17
imp 19574 89
all 19575
imp 19576 89
= 16848 140
imp 19578 89
all 19579
imp 19580 89
+ 13367 1
= 19582 138
imp 19583 89
all 19584
imp 19585 89
= 139 5
imp 19587 89
all 19588
imp 19589 89
= 19582 5
imp 19591 89
all 19592
imp 19593 89
imp 19590 19594
imp 19586 19595
+ 10798 1
= 19597 17
imp 19598 89
all 19599
imp 19600 89
= 19597 5
imp 19602 89
all 19603
imp 19604 89
imp 113 19605
imp 19601 19606
all 19607
spec 130 1152 3049
spec 19608 25 19609
spec 19596 5 19610
= 7936 5
imp 19612 89
all 19613
imp 19614 89
= 19582 5911
imp 19616 89
all 19617
imp 19618 89
imp 19615 19619
imp 9362 19620
+ 16547 1
= 19622 495
imp 19623 89
all 19624
imp 19625 89
imp 113 19626
imp 9417 19627
all 19628
= 1622 117
imp 19630 89
all 19631
imp 19632 89
+ 532 17
+ 19634 1
= 19635 140
imp 19636 89
all 19637
imp 19638 89
imp 113 19639
imp 19633 19640
all 19641
all 19642
spec 149 17 3049
spec 19643 17 19644
spec 19629 117 19645
spec 19621 1 19646
spec 97 17 3049
mp 9306 19647 19648
= 1153 5
imp 19650 89
all 19651
imp 19652 89
imp 197 19615
imp 19653 19654
spec 1147 117 3049
spec 19655 1 19656
+ 138 1153
= 1162 19658
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
imp 19665 18128
imp 18128 19665
imp 19667 89
imp 19666 19668
+ 16547 1310
= 1309 19670
imp 19671 89
all 19672
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
imp 19677 19653
imp 19653 19677
imp 19679 89
imp 19678 19680
imp 19681 89
+ 1184 11240
= 18661 19683
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
= 1310 5
imp 19691 89
all 19692
imp 19693 89
imp 19690 19694
imp 19694 19690
imp 19696 89
imp 19695 19697
imp 19698 89
all 19699
spec 1199 117 3049
spec 19700 17 19701
spec 19682 1 19702
mp 19666 3049 3049
intro 19704
intro 19705
mp 19669 19703 19706
intro 19707
dne 19708
= 1 140
refl 25
law 19711
subst 19710 25 5 3049 19712
subst 18517 5 25 19713 3049
mp 19665 19709 19714
mp 18128 19657 19715
mp 197 19716 3049
mp 655 19649 19717
mp 19581 19611 19718
= 140 1
imp 19720 19590
spec 115 25 3049
spec 19721 5 19722
mp 110 19723 3049
mp 19577 19719 19724
intro 19725
imp 8695 8691
spec 194 17 3049
spec 19727 5 19728
mp 1988 19729 3049
= 9780 1
= 9780 118
refl 9772
law 19733
subst 19732 0 1 7692 19734
subst 19731 25 5 3049 19735
= 1 9780
subst 19737 9772 17 18883 19734
subst 3793 9772 5 19736 19738
mp 37 19730 19739
intro 19740
mp 197 19726 19741
mp 19573 3049 19742
intro 19743
gen 19744
mp 112 19569 19745
intro 19746
dne 19747
intro 19748
intro 19749
gen 19750
gen 19751
gen 19752
mp 1210 19550 19753
intro 19754
imp 18135 18128
spec 976 17 3049
spec 19756 1 19757
+ 1184 978
+ 9780 980
= 19759 19760
imp 19761 89
all 19762
imp 19763 89
imp 19764 89
all 19765
imp 19766 89
+ 1152 1150
+ 9772 1153
= 19768 19769
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
= 1227 17945
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
all 19781
imp 19782 89
imp 19776 19783
+ 1149 1308
+ 1152 1310
= 19785 19786
imp 19787 89
all 19788
imp 19789 89
imp 19790 89
all 19791
imp 19792 89
imp 19793 17713
all 19794
+ 1149 12578
+ 1152 11240
= 19796 19797
imp 19798 89
all 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
= 18479 18669
imp 19805 89
all 19806
imp 19807 89
imp 19808 89
all 19809
imp 19810 89
imp 19804 19811
all 19812
all 19813
spec 1174 17 3049
spec 19814 1 19815
spec 19795 0 19816
spec 19784 5 19817
+ 2156 1150
= 19819 1228
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
= 1 9772
refl 9770
law 19828
subst 19827 9770 5 10029 19829
spec 19460 8 19471
mp 1192 19831 3049
subst 19459 8 8 9578 19832
subst 19826 5 9770 19830 19833
mp 19767 19818 19834
mp 17841 19758 19835
intro 19836
mp 1193 3049 19837
= 19759 990
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
all 19843
imp 19844 89
+ 2156 1153
= 17853 19846
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
all 19851
imp 19852 89
imp 19826 19853
spec 19469 8 19470
spec 19854 5 19855
+ 9861 1153
= 17853 19857
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
all 19862
imp 19863 89
imp 19783 19776
imp 17713 19793
all 19866
imp 19811 19804
all 19868
all 19869
spec 1179 17 3049
spec 19870 1 19871
spec 19867 0 19872
spec 19865 5 19873
spec 18136 1 18137
mp 951 19875 3049
mp 17841 19874 19876
subst 19864 8 8 9578 19877
subst 19826 9770 5 10029 19878
mp 19845 19856 19879
intro 19880
mp 1194 19838 19881
intro 19882
gen 19883
gen 19884
gen 19885
mp 1200 19755 19886
intro 19887
= 979 17834
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
all 19893
imp 19894 89
* 117 0
+ 17 19896
= 19897 963
imp 19898 89
all 19899
imp 19900 89
spec 19893 0 3049
= 18942 17629
spec 19899 1 3049
= 19897 1
= 153 1
+ 0 153
= 1 19907
= 19907 1
+ 0 12868
spec 3 12868 3049
= 19907 2
spec 14090 1 14091
refl 17629
law 19914
subst 19912 70 12868 19913 19915
subst 19909 19910 12868 19911 19916
subst 19908 17629 12868 19917 19915
subst 19906 12868 17629 19918 19913
= 1 153
refl 70
law 19921
subst 19920 70 5 3049 19922
subst 1070 70 17629 19919 19923
= 19897 25
mul0 17
law 19926
refl 18942
law 19928
subst 19925 18212 0 19927 19929
subst 19905 9770 5 10029 19930
subst 19905 5 17629 19924 19931
mp 19903 19904 19932
intro 19933
mp 19901 19902 19934
intro 19935
mp 19895 3049 19936
intro 19937
gen 19938
mp 973 3049 19939
intro 19940
dne 19941
intro 19942
gen 19943
gen 19944
mp 1183 19888 19945
intro 19946
+ 16946 1308
+ 7399 1310
= 19948 19949
imp 19950 89
all 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
+ 132 532
+ 19957 12578
+ 13367 11240
= 19958 19959
imp 19960 89
all 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
= 16969 19949
imp 19967 89
all 19968
imp 19969 89
spec 19964 5 3049
spec 19968 1 3049
= 16969 1
= 1 16855
= 16855 1
subst 19975 16826 16822 16854 16859
subst 19974 1154 16822 19976 16858
subst 17042 16822 1154 19977 17047
subst 17053 1162 1163 3049 17055
subst 17039 17022 1154 19978 19979
= 1 17038
subst 19981 17021 16907 17057 17055
subst 19973 16945 16907 16968 16973
subst 19973 16907 17021 19982 19983
subst 19973 17021 1154 19980 19984
mp 1155 19972 19985
intro 19986
mp 19970 19971 19987
intro 19988
mp 19966 3049 19989
intro 19990
gen 19991
mp 1166 3049 19992
intro 19993
dne 19994
mp 19956 3049 19995
intro 19996
gen 19997
mp 1169 3049 19998
intro 19999
dne 20000
intro 20001
gen 20002
gen 20003
gen 20004
gen 20005
mp 1180 19947 20006
intro 20007
subst 19975 16822 17022 17048 19976
subst 19973 1154 17022 20009 3049
= 1 16969
subst 20011 1151 16907 19983 16972
subst 17039 16907 1151 20012 17057
subst 17039 1151 17022 20010 20013
mp 17023 17037 20014
mp 1164 17020 20015
intro 20016
mp 17018 17019 20017
intro 20018
mp 17014 3049 20019
intro 20020
gen 20021
mp 1157 3049 20022
intro 20023
dne 20024
mp 1318 3049 20025
intro 20026
gen 20027
mp 1160 3049 20028
intro 20029
dne 20030
intro 20031
gen 20032
gen 20033
gen 20034
gen 20035
mp 1175 20008 20036
intro 20037
+ 153 1
= 20039 17
imp 20040 89
all 20041
imp 20042 89
= 118 153
imp 20044 89
all 20045
imp 20046 89
= 133 151
imp 20048 89
all 20049
imp 20050 89
= 152 5
imp 20052 89
all 20053
imp 20054 89
imp 20055 655
imp 20051 20056
= 7936 17
imp 20058 89
all 20059
imp 20060 89
imp 113 19615
imp 20061 20062
all 20063
spec 130 17 3049
spec 20064 70 20065
spec 20057 5 20066
= 133 978
imp 20068 89
all 20069
imp 20070 89
imp 249 20071
spec 279 17 3049
spec 20072 1 20073
mp 249 20074 7663
mp 20047 20067 20075
imp 19906 20055
spec 115 70 3049
spec 20077 5 20078
mp 971 20079 3049
mp 20043 20076 20080
intro 20081
= 153 258
subst 20083 1 0 3049 19922
subst 19906 18212 0 19927 20084
subst 1070 70 0 20085 19923
mp 1017 3049 20086
intro 20087
mp 197 20082 20088
mp 122 3049 20089
intro 20090
gen 20091
mp 973 3049 20092
intro 20093
dne 20094
intro 20095
intro 20096
gen 20097
gen 20098
mp 1148 20038 20099
intro 20100
= 1002 132
imp 20102 89
imp 443 20103
imp 20104 89
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 249 20111
spec 1014 5 3049
spec 20112 1 20113
mp 249 20114 7663
imp 1095 89
all 20116
imp 20117 89
imp 6618 8096
= 17903 384
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
imp 1022 20124
imp 20125 89
imp 379 20126
imp 20127 89
imp 20119 20128
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
spec 20131 1 3049
imp 1027 20130
imp 1276 7045
= 1296 532
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
imp 1063 20141
imp 20142 89
imp 1282 20143
imp 20144 89
imp 20136 20145
imp 20146 89
imp 1068 20147
all 20148
= 1002 532
imp 20150 89
imp 443 20151
imp 20152 89
imp 1016 5447
= 1084 539
imp 20155 89
all 20156
imp 20157 89
imp 20158 89
imp 443 20159
imp 20160 89
imp 513 20161
imp 20162 89
imp 20154 20163
imp 20164 89
imp 20153 20165
all 20166
all 20167
spec 1138 117 3049
spec 20168 17 20169
spec 20149 5 20170
spec 20135 1 20171
mp 1006 20172 3049
mp 1095 20134 20173
intro 20174
mp 20133 3049 20175
intro 20176
gen 20177
mp 1008 3049 20178
intro 20179
dne 20180
mp 20118 3049 20181
intro 20182
gen 20183
mp 1011 20115 20184
intro 20185
dne 20186
mp 1142 3049 20187
intro 20188
= 5 5
imp 196 20190
+ 59 17
= 20192 17
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
imp 191 20197
imp 20198 89
imp 249 20199
imp 20200 89
imp 20191 20201
imp 20202 89
spec 1140 5 3049
intro 4836
mp 20191 3049 20205
spec 13984 1 13985
mp 249 20207 3049
mp 7650 20208 7692
intro 20209
dne 20210
intro 20211
mp 20200 20206 20212
intro 20213
mp 20203 20204 20214
intro 20215
mp 1142 3049 20216
intro 20217
mp 197 20189 20218
intro 20219
dne 20220
gen 20221
gen 20222
mp 1144 20101 20223
intro 20224
spec 13984 17 13985
= 236 173
imp 20227 89
all 20228
imp 20229 89
imp 191 249
imp 20230 20231
spec 17797 198 17798
spec 20232 17 20233
spec 17801 1 17802
mp 102 20235 7656
mp 240 20234 20236
mp 443 3049 3049
intro 20238
intro 20239
mp 1005 3049 20240
intro 20241
dne 20242
mp 443 20237 20243
mp 513 20226 20244
subst 1082 17 0 3049 4728
mp 18437 20245 20246
intro 20247
dne 20248
intro 20249
mp 1083 3049 20250
mp 443 3049 20243
spec 1086 5 3049
mp 1003 3049 3049
intro 20254
intro 20255
mp 1005 3049 20256
intro 20257
dne 20258
mp 1003 20253 20259
intro 20260
mp 1088 20252 20261
intro 20262
intro 20263
mp 1092 20251 20264
intro 20265
intro 20266
gen 20267
gen 20268
gen 20269
gen 20270
mp 1139 20225 20271
intro 20272
= 20039 132
imp 20274 89
imp 1022 20275
imp 20276 89
imp 20277 89
all 20278
imp 20279 89
imp 513 20280
imp 20281 89
imp 17883 20282
imp 20283 89
imp 20284 89
all 20285
= 1002 384
imp 20287 89
imp 443 20288
imp 20289 89
imp 20290 89
all 20291
imp 20292 89
imp 245 20293
imp 20294 89
imp 1040 20295
imp 20296 89
imp 20297 89
all 20298
imp 20299 89
spec 1048 17 3049
spec 20300 5 20301
= 979 17866
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
all 20307
imp 20308 89
spec 20307 1 3049
+ 117 18212
= 18943 20311
spec 1125 0 3049
= 962 1
+ 153 17
= 20315 1
+ 132 19896
= 1 20317
= 20317 1
= 20317 133
refl 20311
law 20321
subst 20320 18212 0 19927 20322
subst 20319 9780 117 18893 20323
subst 20318 20311 117 20324 20322
= 152 384
imp 20326 89
imp 1063 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
imp 379 20332
imp 20333 89
imp 18183 20334
imp 20335 89
imp 20130 20274
imp 20336 20337
imp 1276 1017
+ 11228 1
= 20340 532
imp 20341 89
imp 18024 20342
imp 20343 89
imp 20344 89
all 20345
imp 20346 89
imp 1282 20347
imp 20348 89
imp 20339 20349
imp 20350 89
imp 20147 1065
imp 20351 20352
all 20353
= 1023 539
imp 20355 89
imp 1022 20356
imp 20357 89
imp 20358 89
all 20359
imp 20360 89
imp 513 20361
imp 20362 89
imp 1018 20363
imp 20364 89
imp 20165 20150
imp 20365 20366
all 20367
all 20368
spec 1107 117 3049
spec 20369 17 20370
spec 20354 1 20371
spec 20338 5 20372
mp 20284 20373 3049
mp 1343 20374 3049
subst 20316 117 20311 20325 20375
+ 12868 5
= 1 20315
= 20315 42
refl 1111
law 20380
subst 20379 70 12868 19913 20381
subst 20378 1111 20377 20382 20381
+ 5 12868
spec 7434 12868 7435
= 962 25
refl 18943
law 20387
subst 20386 70 12868 19913 20388
subst 20314 20384 20377 20385 20389
subst 20314 20377 1111 20383 20390
subst 20314 1111 20311 20376 20391
mp 20312 20313 20392
intro 20393
mp 1127 20310 20394
intro 20395
mp 20309 3049 20396
intro 20397
gen 20398
mp 20286 20302 20399
intro 20400
dne 20401
intro 20402
gen 20403
gen 20404
gen 20405
mp 1134 20273 20406
intro 20407
imp 6618 1016
+ 1054 1
= 20410 384
imp 20411 89
imp 1063 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 379 20417
imp 20418 89
imp 20409 20419
imp 20420 89
imp 20130 1027
imp 20421 20422
imp 379 20423
imp 20147 1068
imp 20351 20425
imp 1282 20426
all 20427
imp 20165 20153
imp 20365 20429
imp 513 20430
all 20431
all 20432
spec 1101 117 3049
spec 20433 17 20434
spec 20428 5 20435
spec 20424 1 20436
mp 513 20437 18444
mp 1034 20438 3049
mp 1095 20439 3049
mp 1005 20440 20256
intro 20441
dne 20442
mp 1003 3049 20443
intro 20444
= 465 1
spec 3 1 3049
= 465 13
= 368 1
= 368 12868
refl 69
law 20451
subst 20450 17 0 3049 20452
subst 20449 1259 0 18895 20453
refl 1002
law 20455
subst 20448 69 0 20454 20456
subst 20446 2 1 20447 20457
subst 20446 1 117 18455 20458
mp 1003 3049 20459
intro 20460
mp 18235 20445 20461
intro 20462
dne 20463
intro 20464
intro 20465
gen 20466
gen 20467
gen 20468
gen 20469
mp 1108 20408 20470
intro 20471
mp 1031 3049 3049
intro 20473
intro 20474
mp 1033 3049 20475
intro 20476
dne 20477
mp 513 20478 3049
= 465 132
imp 20480 89
imp 17672 20481
imp 20482 89
+ 13230 1
= 20484 532
imp 20485 89
imp 18024 20486
imp 20487 89
= 5 17
imp 20489 89
imp 3793 20490
+ 1054 5
= 20492 384
imp 20493 89
imp 531 20494
imp 20495 89
+ 13230 17
= 20497 532
imp 20498 89
imp 18491 20499
imp 20500 89
imp 18262 18300
imp 20501 20502
= 582 539
imp 20504 89
all 20505
imp 20506 89
+ 13009 117
= 20508 539
imp 20509 89
imp 20507 20510
imp 20511 89
imp 14911 8691
imp 20513 89
imp 18277 20514
imp 20512 20515
all 20516
+ 13011 17
= 20518 710
imp 20519 89
imp 8462 20520
imp 20521 89
= 532 5
imp 20523 1071
imp 20524 89
imp 18297 20525
imp 20522 20526
all 20527
all 20528
spec 18324 117 18340
spec 20529 5 20530
spec 20517 1 20531
spec 20503 17 20532
mp 20496 20533 3049
mp 18246 20534 3049
mp 20489 3049 3049
intro 20536
intro 20537
mp 20491 20535 20538
intro 20539
dne 20540
subst 20488 5 17 20541 3049
intro 20542
mp 18246 20543 18356
mp 1059 3049 20544
intro 20545
gen 20546
mp 18240 3049 20547
intro 20548
dne 20549
intro 20550
mp 18241 20551 18370
intro 20552
mp 17672 20553 18378
intro 20554
mp 379 18391 3049
mp 18244 20555 20556
intro 20557
mp 1024 3049 3049
intro 20559
intro 20560
mp 1026 3049 20561
intro 20562
dne 20563
mp 1024 20558 20564
intro 20565
mp 1022 3049 3049
intro 20567
intro 20568
mp 1026 3049 20569
intro 20570
dne 20571
mp 1022 20566 20572
intro 20573
mp 1027 20574 3049
mp 20483 3049 20575
intro 20576
gen 20577
mp 1029 20479 20578
intro 20579
dne 20580
intro 20581
intro 20582
intro 20583
gen 20584
gen 20585
gen 20586
gen 20587
mp 1102 20472 20588
intro 20589
= 384 198
imp 20591 89
all 20592
spec 357 132 3049
spec 17794 132 17799
mp 15334 20595 17805
intro 18354
intro 20597
mp 1058 3049 20598
intro 20599
dne 20600
mp 1053 20596 20601
mp 1282 20594 20602
= 132 17
imp 1069 89
imp 20604 20605
imp 20606 89
= 582 6
imp 20608 89
all 20609
imp 20610 89
* 198 132
+ 20612 117
= 20613 532
imp 20614 89
imp 20611 20615
imp 20616 89
* 198 17
+ 20618 5
= 20619 532
imp 20620 89
imp 178 20621
imp 20622 89
= 7936 117
imp 20624 89
all 20625
imp 20626 89
= 1622 5
imp 20628 89
all 20629
imp 20630 89
= 8 532
imp 20632 89
all 20633
imp 20634 89
imp 20635 7082
imp 20631 20636
spec 219 132 3049
spec 20637 17 20638
= 685 173
imp 20640 89
all 20641
imp 20642 89
* 6 117
+ 20644 17
= 20645 539
+ 58 132
= 20647 539
imp 20648 383
imp 20646 20649
imp 20643 20650
+ 758 117
= 20652 710
+ 1930 384
= 20654 710
imp 20655 209
imp 20653 20656
imp 2517 20657
all 20658
+ 14877 132
= 20660 799
= 607 799
imp 20662 209
imp 20661 20663
imp 2338 20664
all 20665
all 20666
= 589 1543
= 592 1543
imp 20669 209
imp 20668 20670
imp 587 20671
all 20672
all 20673
all 20674
= 589 1506
= 592 1506
imp 20677 209
imp 20676 20678
imp 587 20679
all 20680
all 20681
all 20682
all 20683
spec 601 532 3049
spec 20684 1 20685
spec 20675 5 20686
spec 20667 117 20687
spec 20659 17 20688
spec 20651 132 20689
mp 178 20690 3049
mp 20620 20691 3049
mp 20614 20692 3049
mp 20627 20639 20693
= 1514 173
imp 20695 89
all 20696
imp 20697 89
* 6 384
+ 20699 132
= 20700 539
+ 58 17
= 20702 539
imp 20703 20635
imp 20701 20704
imp 20698 20705
= 5469 303
imp 20707 89
all 20708
imp 20709 89
+ 758 384
= 20711 710
+ 1930 117
= 20713 710
imp 20714 209
imp 20712 20715
imp 20710 20716
all 20717
= 1616 581
imp 20719 89
all 20720
imp 20721 89
+ 14877 532
= 20723 799
imp 20724 20663
imp 20722 20725
all 20726
all 20727
spec 20675 117 20686
spec 20728 5 20729
spec 20718 132 20730
spec 20706 17 20731
mp 20611 20732 3049
mp 20614 20733 3049
mp 20620 20734 3049
mp 8108 20694 20735
mp 20604 3049 20736
+ 20612 5
= 20613 20738
= 7043 42
imp 20740 20604
spec 14913 5 14914
spec 20741 20612 20742
= 20700 1
= 20645 20702
subst 7045 132 17 20736 7164
refl 20619
law 20747
subst 20745 17 132 20746 20748
= 1 20645
subst 20750 20619 532 3049 20748
subst 14692 20619 20738 20749 20751
subst 20744 532 20738 20752 3049
mp 20739 20743 20753
mp 1069 20737 20754
intro 20755
intro 20756
mp 20620 3049 3049
intro 20758
intro 20759
mp 20622 3049 20760
intro 20761
dne 20762
mp 20620 20757 20763
intro 20764
mp 178 3049 3049
intro 20766
intro 20767
mp 20622 3049 20768
intro 20769
dne 20770
mp 178 20765 20771
intro 20772
+ 11305 17
= 20774 539
imp 20775 89
imp 13952 20776
imp 20777 89
subst 20778 384 198 3049 3049
mp 20623 20773 20779
intro 20780
mp 20614 3049 3049
intro 20782
intro 20783
mp 20616 3049 20784
intro 20785
dne 20786
mp 20614 20781 20787
intro 20788
mp 20611 3049 3049
intro 20790
intro 20791
mp 20616 3049 20792
intro 20793
dne 20794
mp 20611 20789 20795
intro 20796
+ 12625 132
= 20798 539
imp 20799 89
imp 8703 20800
imp 20801 89
subst 20802 384 198 3049 3049
mp 20617 20797 20803
mp 20607 3049 20804
intro 20805
gen 20806
mp 20593 20603 20807
intro 20808
dne 20809
intro 20810
intro 20811
gen 20812
gen 20813
gen 20814
gen 20815
gen 20816
gen 20817
mp 1081 20590 20818
intro 20819
imp 20286 89
imp 1068 89
all 20822
imp 20823 89
imp 379 20824
imp 20825 89
imp 17902 20826
imp 20827 89
imp 20828 89
all 20829
imp 20830 89
spec 20829 5 3049
imp 1027 20421
imp 1068 20351
all 20834
imp 20153 20365
all 20836
all 20837
spec 1038 117 3049
spec 20838 17 20839
spec 20835 5 20840
spec 20833 1 20841
mp 1006 20842 3049
mp 1034 20832 20843
intro 20844
mp 20831 3049 20845
intro 20846
gen 20847
mp 1008 3049 20848
intro 20849
dne 20850
mp 20821 3049 20851
intro 20852
gen 20853
mp 1011 20115 20854
intro 20855
dne 20856
mp 1047 3049 20857
intro 20858
imp 196 2154
+ 18208 1
= 20861 17
imp 20862 89
imp 399 20863
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
imp 249 20868
imp 20869 89
imp 20860 20870
imp 20871 89
spec 1045 0 3049
mp 20860 3049 13946
mp 20869 20874 20212
intro 20875
mp 20872 20873 20876
intro 20877
mp 1047 3049 20878
intro 20879
mp 197 20859 20880
intro 20881
dne 20882
gen 20883
gen 20884
mp 1049 20820 20885
intro 20886
mp 1018 3049 20250
spec 1028 1 3049
mp 1006 20889 3049
intro 20890
intro 20891
mp 1031 20888 20892
intro 20893
intro 20894
gen 20895
gen 20896
gen 20897
gen 20898
mp 1039 20887 20899
intro 20900
spec 357 1 3049
mp 249 20902 3049
imp 20280 89
all 20904
imp 20905 89
imp 20293 89
all 20907
imp 20908 89
subst 1109 5 198 3049 4836
= 7 173
imp 20911 89
all 20912
imp 20913 89
+ 1930 5
= 20915 132
imp 20916 89
all 20917
imp 20918 89
imp 20919 89
imp 20914 20920
imp 20921 89
imp 20922 89
all 20923
spec 320 1 3049
spec 319 17 20925
+ 14877 1
= 20927 384
imp 20928 89
imp 9566 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
imp 20934 89
all 20935
imp 20936 89
= 7 583
imp 20938 89
all 20939
imp 20940 89
+ 588 1
= 20942 532
imp 20943 89
imp 20941 20944
imp 20945 89
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
spec 20950 1 3049
imp 606 20917
imp 20954 89
spec 20932 5 3049
mp 606 3049 3049
mp 20916 20957 3049
intro 20958
mp 20955 20956 20959
intro 20960
mp 20934 20953 20961
intro 20962
mp 20952 3049 20963
intro 20964
gen 20965
mp 20918 3049 20966
intro 20967
dne 20968
intro 20969
mp 20919 3049 3049
intro 20971
intro 20972
mp 20921 3049 20973
intro 20974
dne 20975
mp 20919 20970 20976
intro 20977
mp 20914 3049 3049
intro 20979
intro 20980
mp 20921 3049 20981
intro 20982
dne 20983
mp 20914 20978 20984
intro 20985
mp 20922 20986 3049
mp 20937 3049 20987
intro 20988
gen 20989
mp 20924 20926 20990
intro 20991
dne 20992
subst 20909 198 5 20910 20993
mp 20906 3049 20994
intro 20995
gen 20996
mp 201 20903 20997
intro 20998
dne 20999
intro 21000
gen 21001
gen 21002
mp 1015 20901 21003
intro 21004
= 1227 19452
imp 21006 89
all 21007
imp 21008 89
imp 21009 89
all 21010
imp 21011 89
= 16819 18518
imp 21013 89
all 21014
imp 21015 89
imp 21016 89
all 21017
imp 21018 89
spec 21017 1 3049
= 981 979
spec 21007 5 3049
+ 132 11228
= 1 21023
refl 979
law 21025
subst 21024 979 981 3049 21026
mp 21021 21022 21027
intro 21028
mp 21009 21020 21029
intro 21030
mp 21019 3049 21031
intro 21032
gen 21033
mp 984 3049 21034
intro 21035
dne 21036
mp 21012 3049 21037
intro 21038
gen 21039
mp 987 3049 21040
intro 21041
dne 21042
intro 21043
gen 21044
gen 21045
gen 21046
mp 1001 21005 21047
intro 21048
= 980 117
imp 21050 89
all 21051
imp 21052 89
+ 117 151
= 980 21054
imp 21055 89
all 21056
imp 21057 89
= 980 151
imp 21059 89
all 21060
imp 21061 89
= 1153 5911
imp 21063 89
all 21064
imp 21065 89
= 1153 132
imp 21067 89
all 21068
imp 21069 89
imp 21066 21070
imp 19653 21071
= 1310 18
imp 21073 89
all 21074
imp 21075 89
= 1310 17
imp 21077 89
all 21078
imp 21079 89
imp 21076 21080
imp 19694 21081
all 21082
spec 960 117 3049
spec 21083 17 21084
spec 21072 153 21085
= 153 153
spec 21060 5 3049
refl 153
law 21089
mp 21087 21088 21090
intro 21091
mp 21062 21086 21092
= 258 962
spec 21056 1 3049
= 978 1
= 1 21054
refl 962
law 21098
subst 21097 962 963 3049 21099
+ 0 978
= 1 21101
= 21101 1
+ 0 11305
spec 3 11305 3049
= 21101 2
= 980 12674
spec 66 117 3049
spec 21107 1 21108
refl 963
law 21110
subst 21106 258 11305 21109 21111
subst 21103 21104 11305 21105 21112
subst 21102 963 11305 21113 21111
subst 21096 11305 963 21114 21109
subst 21096 963 962 21100 21115
mp 21094 21095 21116
intro 21117
mp 21058 21093 21118
mp 21053 3049 21119
intro 21120
gen 21121
mp 966 3049 21122
intro 21123
dne 21124
mp 262 3049 21125
intro 21126
gen 21127
mp 969 3049 21128
intro 21129
dne 21130
intro 21131
gen 21132
gen 21133
mp 977 21049 21134
intro 21135
= 258 7428
imp 21137 89
all 21138
imp 21139 89
= 980 17
imp 21141 89
all 21142
imp 21143 89
= 980 18
imp 21145 89
all 21146
imp 21147 89
imp 21148 18128
imp 21144 21149
= 1153 17
imp 21151 89
all 21152
imp 21153 89
= 1153 18
imp 21155 89
all 21156
imp 21157 89
imp 21158 19653
imp 21154 21159
all 21160
spec 955 17 3049
spec 21161 1 21162
spec 21150 5 21163
mp 951 21164 3049
subst 18128 8 13 7436 3049
mp 21140 21165 21166
intro 21167
intro 21168
gen 21169
gen 21170
gen 21171
mp 961 21136 21172
intro 21173
= 980 1184
imp 21175 89
all 21176
= 1153 117
imp 21178 89
all 21179
imp 21180 89
+ 2156 1
= 21182 132
imp 21183 89
all 21184
imp 21185 89
spec 92 132 3049
subst 19694 0 17 20246 21187
intro 21188
imp 8861 89
all 21190
imp 21191 89
spec 942 17 3049
= 16848 16074
imp 21194 89
all 21195
imp 21196 89
= 11357 4112
imp 21198 89
all 21199
imp 21200 89
= 133 0
imp 21202 89
all 21203
imp 21204 89
imp 21201 21205
+ 495 1
= 21207 18
imp 21208 89
all 21209
imp 21210 89
imp 21211 20061
all 21212
spec 171 17 3049
spec 21213 0 21214
spec 21206 117 21215
= 21182 16074
imp 21217 89
all 21218
imp 21219 89
= 16848 2156
imp 21221 89
all 21222
imp 21223 89
= 19582 2448
imp 21225 89
all 21226
imp 21227 89
+ 2448 1
= 21229 5
imp 21230 89
all 21231
imp 21232 89
imp 21233 19594
imp 21228 21234
spec 19608 1184 19609
spec 21235 1751 21236
= 1152 1184
= 7399 1
imp 21239 19594
spec 115 1152 3049
spec 21240 1184 21241
= 1 2156
refl 1184
law 21244
subst 21243 1184 1152 16861 21245
mp 21238 21242 21246
mp 21224 21237 21247
= 133 16074
imp 21249 89
all 21250
imp 21251 89
= 21229 384
imp 21253 89
all 21254
imp 21255 89
imp 19615 21233
imp 21256 21257
+ 8065 1
= 21259 17
imp 21260 89
all 21261
imp 21262 89
= 21259 5
imp 21264 89
all 21265
imp 21266 89
imp 113 21267
imp 21263 21268
all 21269
spec 130 1184 3049
spec 21270 117 21271
spec 21258 1751 21272
mp 21186 21273 3049
= 117 1751
imp 14059 19615
spec 115 117 3049
spec 21276 1751 21277
= 1 16074
spec 3 117 3049
refl 1751
law 21281
subst 21279 1751 117 21280 21282
mp 21275 21278 21283
mp 21252 21274 21284
mp 21220 21248 21285
mp 21197 21216 21286
mp 21192 21193 21287
mp 1016 21189 21288
intro 21289
= 18258 132
imp 21291 89
all 21292
imp 21293 89
= 21182 1150
imp 21295 89
all 21296
imp 21297 89
= 21229 11229
imp 21299 89
all 21300
imp 21301 89
+ 11229 1
= 21303 5
imp 21304 89
all 21305
imp 21306 89
imp 21307 21233
imp 21302 21308
spec 21270 980 21271
spec 21309 117 21310
= 1184 980
= 2156 1
imp 21313 21233
spec 115 1184 3049
spec 21314 980 21315
= 1 1150
refl 980
law 21318
subst 21317 980 1184 3049 21319
mp 21312 21316 21320
mp 21298 21311 21321
= 20340 132
imp 21323 89
all 21324
imp 21325 89
= 18258 11228
imp 21327 89
all 21328
imp 21329 89
= 21303 11231
imp 21331 89
all 21332
imp 21333 89
+ 11231 1
= 21335 5
imp 21336 89
all 21337
imp 21338 89
imp 21339 21307
imp 21334 21340
+ 11232 1
= 21342 17
imp 21343 89
all 21344
imp 21345 89
= 21342 5
imp 21347 89
all 21348
imp 21349 89
imp 113 21350
imp 21346 21351
all 21352
spec 130 980 3049
spec 21353 978 21354
spec 21341 117 21355
= 21303 1308
imp 21357 89
all 21358
imp 21359 89
imp 113 21360
imp 9903 21361
+ 12916 1
= 21363 12578
imp 21364 89
all 21365
imp 21366 89
imp 113 21367
imp 9945 21368
all 21369
= 2914 117
imp 21371 89
all 21372
imp 21373 89
+ 19002 1
= 21375 153
imp 21376 89
all 21377
imp 21378 89
imp 113 21379
imp 21374 21380
all 21381
all 21382
spec 162 132 3049
spec 21383 132 21384
spec 21370 1 21385
spec 21362 5 21386
spec 97 132 3049
mp 9417 21387 21388
imp 292 284
spec 211 5 3049
spec 21390 1 21391
mp 205 21392 3049
mp 209 21389 21393
mp 21330 21356 21394
= 978 117
= 11228 1
imp 21397 21339
spec 115 978 3049
spec 21398 117 21399
mp 21396 21400 3049
mp 21326 21395 21401
mp 21294 21322 21402
mp 21186 21290 21403
mp 21181 3049 21404
intro 21405
= 1310 132
imp 21407 89
all 21408
imp 21409 89
spec 21408 1 3049
= 19452 2156
= 13320 7043
= 1308 132
imp 21413 21414
= 12926 13
= 12916 5
imp 21416 21417
all 21418
spec 46 1153 3049
spec 21419 117 21420
spec 21415 132 21421
= 1309 1
+ 11228 1153
+ 11231 1308
= 21425 1
* 384 25
* 532 140
= 21428 1
= 21428 1310
refl 21427
law 21431
subst 21430 25 5 3049 21432
subst 21429 1150 2156 3049 21433
= 1 21428
* 532 118
+ 11231 1310
= 21436 21437
spec 12713 17 12714
spec 21438 1 21439
subst 21435 21427 21424 21440 21432
subst 21426 21427 2156 21434 21441
= 1309 13320
= 1 11231
refl 11228
law 21445
subst 21444 11228 132 3049 21446
refl 19452
law 21448
subst 21443 132 11228 21447 21449
subst 21423 21424 2156 21442 21450
mp 21412 21422 21451
mp 21178 21411 21452
intro 21453
mp 21410 3049 21454
intro 21455
gen 21456
mp 112 3049 21457
intro 21458
dne 21459
mp 21181 3049 21460
intro 21461
mp 205 21406 21462
intro 21463
dne 21464
mp 21181 3049 21465
intro 21466
gen 21467
mp 21177 3049 21468
intro 21469
dne 21470
mp 21144 3049 21471
intro 21472
gen 21473
mp 261 3049 21474
intro 21475
dne 21476
intro 21477
intro 21478
gen 21479
gen 21480
gen 21481
mp 956 21174 21482
intro 21483
spec 219 1 3049
spec 218 0 21485
mp 941 21486 3049
mp 102 21487 7656
intro 21488
gen 21489
mp 943 21484 21490
intro 21491
spec 17125 1 3049
= 1427 1
subst 1109 5 924 3049 4836
* 17506 1
* 17506 5
= 21497 1
+ 55 55
+ 739 739
= 21500 1
+ 1 55
+ 5 739
= 21503 8
refl 21502
law 21505
subst 21504 55 1 13322 21506
+ 1 739
= 21500 21508
refl 21499
law 21510
subst 21509 55 1 13322 21511
subst 21501 21502 924 21507 21512
= 21496 21499
spec 11285 51 11286
spec 21514 1 21515
subst 21498 21499 924 21513 21516
= 1427 64
refl 906
law 21519
subst 21518 737 17506 17521 21520
subst 21494 21496 924 21517 21521
subst 21494 924 5 21495 21522
mp 929 21493 21523
intro 21524
mp 17127 3049 21525
intro 21526
gen 21527
mp 927 3049 21528
intro 21529
dne 21530
intro 21531
mp 933 3049 21532
spec 1438 1 3049
= 1 1427
subst 21535 906 5 3049 21520
subst 1070 906 924 21522 21536
mp 925 21534 21537
intro 21538
mp 1440 3049 21539
intro 21540
gen 21541
mp 931 3049 21542
intro 21543
dne 21544
intro 21545
mp 934 21533 21546
intro 21547
gen 21548
mp 938 21492 21549
intro 21550
= 8 51
imp 21552 89
all 21553
imp 21554 89
spec 218 51 21485
spec 272 1 3049
spec 271 51 21557
mp 915 3049 3049
intro 21559
intro 21560
mp 917 3049 21561
intro 21562
dne 21563
spec 240 51 3049
mp 901 21564 21565
mp 905 3049 3049
intro 21567
intro 21568
mp 913 21566 21569
intro 21570
dne 21571
mp 905 21558 21572
mp 21555 21556 21573
mp 249 21574 7663
intro 21575
intro 21576
gen 21577
gen 21578
mp 923 21551 21579
intro 21580
imp 1895 89
all 21582
imp 21583 89
imp 893 21584
all 21585
imp 1869 89
all 21587
imp 21588 89
ind 893
spec 21587 51 3049
mp 792 21591 3049
intro 21592
mp 21589 21590 21593
imp 15093 89
all 21595
imp 21596 89
spec 21595 58 3049
* 583 117
s 21599
+ 21600 1
= 21601 15044
imp 21602 89
all 21603
imp 21604 89
+ 15049 21599
= 17 21606
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
imp 21605 21611
imp 21612 89
imp 21613 89
imp 15042 21614
imp 21615 89
imp 21616 89
imp 753 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
imp 21622 89
all 21623
imp 21624 89
imp 1929 21625
spec 889 5 3049
spec 21626 1 21627
mp 848 21628 3049
mp 887 21598 21629
intro 21630
mp 21597 3049 21631
intro 21632
gen 21633
mp 892 3049 21634
intro 21635
dne 21636
intro 21637
gen 21638
mp 21586 21594 21639
mp 894 21581 21640
intro 21641
* 583 132
s 21643
+ 21644 1
= 21645 15044
imp 21646 89
all 21647
imp 21648 89
+ 15049 21643
= 17 21650
imp 21651 89
all 21652
imp 21653 89
imp 21654 89
imp 21649 21655
imp 21656 89
imp 21657 89
imp 15042 21658
imp 21659 89
imp 21660 89
imp 753 21661
imp 21662 89
imp 21663 89
all 21664
imp 21665 89
imp 21666 89
all 21667
imp 21668 89
* 849 384
s 21670
+ 21671 1
= 21672 15130
imp 21673 89
all 21674
imp 21675 89
+ 15135 21670
= 17 21677
imp 21678 89
all 21679
imp 21680 89
imp 21681 89
imp 21676 21682
imp 21683 89
imp 21684 89
imp 15128 21685
imp 21686 89
imp 21687 89
imp 753 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
= 7 401
imp 21697 89
all 21698
imp 21699 89
* 1 401
+ 21701 5
= 532 21702
imp 21703 89
all 21704
imp 21705 89
imp 21706 89
imp 21700 21707
imp 21708 89
imp 21709 345
imp 15125 21710
all 21711
all 21712
imp 21713 89
imp 21684 21714
imp 21715 89
imp 21716 89
all 21717
imp 21718 89
imp 21719 89
all 21720
imp 548 345
imp 15200 21722
all 21723
all 21724
imp 21725 89
imp 15218 21726
imp 21727 89
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
* 303 17
= 799 712
imp 21736 89
all 21737
imp 21738 89
imp 21739 89
imp 709 21740
imp 21741 89
imp 21742 345
imp 703 21743
all 21744
all 21745
imp 21746 89
imp 699 21747
imp 21748 89
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
all 21753
imp 21754 89
all 21755
all 21756
spec 735 5 3049
spec 21757 1 21758
spec 733 303 21759
spec 21734 21735 21760
* 1615 532
s 21762
+ 21763 1
= 21764 15205
imp 21765 89
all 21766
imp 21767 89
+ 15210 21762
= 17 21769
imp 21770 89
all 21771
imp 21772 89
imp 21773 89
imp 21768 21774
imp 21775 89
imp 21776 89
imp 15203 21777
imp 21778 89
imp 21779 89
imp 753 21780
imp 21781 89
imp 21782 89
all 21783
imp 21784 89
imp 21785 89
all 21786
imp 21787 89
* 1551 539
s 21789
+ 21790 1
= 21791 8592
imp 21792 89
all 21793
imp 21794 89
+ 8597 21789
= 17 21796
imp 21797 89
all 21798
imp 21799 89
imp 21800 89
imp 21795 21801
imp 21802 89
imp 21803 89
imp 8590 21804
imp 21805 89
imp 21806 89
imp 753 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
= 117 746
imp 21816 89
all 21817
imp 21818 89
imp 21819 89
imp 744 21820
imp 21821 89
= 384 769
imp 21823 89
all 21824
imp 21825 89
imp 21826 89
imp 767 21827
imp 21828 89
imp 15415 21829
imp 15200 21830
all 21831
all 21832
= 117 21769
imp 21834 89
all 21835
imp 21836 89
imp 21837 89
imp 21768 21838
imp 21839 89
imp 21840 89
imp 21833 21841
imp 21842 89
imp 21843 89
imp 21822 21844
imp 21845 89
imp 21846 89
all 21847
imp 21848 89
spec 21813 5 3049
spec 21847 1 3049
= 738 15853
imp 21852 89
all 21853
imp 21854 89
+ 15858 51
= 132 21856
imp 21857 89
all 21858
imp 21859 89
imp 21860 89
imp 21855 21861
imp 21862 89
= 236 849
imp 21864 89
all 21865
imp 21866 89
= 236 1615
imp 21868 89
all 21869
imp 21870 89
= 7 2670
imp 21872 89
all 21873
imp 21874 89
+ 2675 5
= 384 21876
imp 21877 89
all 21878
imp 21879 89
imp 21880 89
imp 21875 21881
imp 21882 89
imp 21883 15850
imp 21871 21884
spec 21712 0 3049
spec 21885 51 21886
spec 240 384 3049
mp 21867 21887 21888
mp 21863 21889 3049
mp 753 3049 21890
= 5 539
imp 21892 89
* 761 384
s 21894
= 760 21895
imp 21896 89
all 21897
imp 21898 89
* 1 21895
+ 21900 758
= 532 21901
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
imp 21899 21906
imp 21907 89
= 8573 1551
imp 21909 89
all 21910
imp 21911 89
= 7505 1515
imp 21913 89
all 21914
imp 21915 89
* 7504 532
s 21917
= 7 21918
imp 21919 89
all 21920
imp 21921 89
* 1 21918
+ 21923 5
= 539 21924
imp 21925 89
all 21926
imp 21927 89
imp 21928 89
imp 21922 21929
imp 21930 89
* 7504 132
s 21932
= 7 21933
imp 21934 89
all 21935
imp 21936 89
* 1 21933
+ 21938 5
= 384 21939
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
imp 21937 21944
imp 21945 89
imp 21931 21946
imp 21916 21947
imp 719 21709
imp 8587 21949
all 21950
spec 21951 6 3049
spec 21948 58 21952
= 7505 6
imp 21954 89
all 21955
imp 21956 89
imp 13952 21957
spec 180 6 3049
spec 21958 539 21959
mp 1582 21960 3049
mp 21912 21953 21961
* 303 532
s 21963
= 7 21964
imp 21965 89
all 21966
imp 21967 89
* 1 21964
+ 21969 5
= 539 21970
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
imp 21968 21975
imp 21976 89
= 15531 21918
imp 21978 89
all 21979
imp 21980 89
+ 21923 14877
= 539 21982
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
imp 21981 21987
imp 21988 89
imp 21977 21989
imp 18308 21990
* 761 539
s 21992
= 760 21993
imp 21994 89
all 21995
imp 21996 89
* 1 21993
+ 21998 758
= 710 21999
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
imp 21997 22004
imp 22005 89
imp 719 22006
imp 1547 22007
all 22008
spec 22009 5 3049
spec 21991 1 22010
mp 1582 22011 3049
all 21951
imp 2528 809
all 22014
all 22015
= 685 1515
imp 22017 89
all 22018
imp 22019 89
imp 644 21977
imp 22020 22021
imp 22016 22022
* 173 799
s 22024
= 7 22025
imp 22026 89
all 22027
imp 22028 89
* 1 22025
+ 22030 5
= 1543 22031
imp 22032 89
all 22033
imp 22034 89
imp 22035 89
imp 22029 22036
imp 22037 89
imp 22038 719
imp 2349 22039
all 22040
all 22041
imp 21709 719
imp 8587 22043
imp 22042 22044
all 22045
* 173 1543
s 22047
= 7 22048
imp 22049 89
all 22050
imp 22051 89
* 1 22048
+ 22053 5
= 1506 22054
imp 22055 89
all 22056
imp 22057 89
imp 22058 89
imp 22052 22059
imp 22060 89
imp 22061 808
imp 531 22062
all 22063
all 22064
imp 548 808
imp 816 22066
imp 22065 22067
all 22068
all 22069
= 1543 541
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
imp 538 22075
imp 22076 89
imp 5228 22077
imp 531 22078
all 22079
all 22080
= 710 663
imp 22082 89
all 22083
imp 22084 89
imp 22085 89
imp 661 22086
imp 22087 89
imp 22088 22038
imp 816 22089
imp 22081 22090
all 22091
all 22092
all 22093
imp 5166 548
imp 531 22095
all 22096
all 22097
imp 823 22061
imp 816 22099
imp 22098 22100
all 22101
all 22102
all 22103
all 22104
= 1666 801
imp 22106 89
all 22107
imp 22108 89
imp 22109 89
imp 798 22110
imp 22111 89
imp 22112 548
imp 531 22113
all 22114
all 22115
= 1674 541
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
imp 538 22121
imp 22122 89
imp 823 22123
imp 816 22124
imp 22116 22125
all 22126
all 22127
all 22128
all 22129
all 22130
spec 832 384 3049
spec 22131 132 22132
spec 22105 117 22133
spec 22094 17 22134
spec 22070 1615 22135
spec 22046 5 22136
spec 22023 1 22137
mp 22013 22138 3049
mp 15125 22139 3049
mp 345 22140 3049
mp 21709 22012 22141
mp 21908 21962 22142
intro 22143
= 25 710
imp 22145 89
all 22146
imp 22147 89
imp 1071 13952
imp 126 22149
spec 215 5 3049
spec 22150 539 22151
= 685 6
imp 22153 89
all 22154
imp 22155 89
imp 22156 126
spec 272 5 3049
spec 22157 539 22158
mp 15125 22159 3049
mp 22148 22152 22160
mp 21893 22161 3049
mp 1582 22144 22162
mp 776 3049 22163
intro 22164
* 6 17
s 22166
+ 22167 1
s 6
* 22169 132
s 22170
= 22168 22171
imp 22172 89
all 22173
imp 22174 89
* 1 22171
+ 22176 22166
= 384 22177
imp 22178 89
all 22179
imp 22180 89
imp 22181 89
imp 22175 22182
imp 22183 89
subst 1109 5 539 3049 4836
+ 1517 1
* 2532 132
s 22187
= 22186 22188
imp 22189 89
all 22190
imp 22191 89
* 1 22188
+ 22193 1516
= 384 22194
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
imp 22192 22199
imp 22200 89
= 7 10176
imp 22202 89
all 22203
imp 22204 89
* 1 10176
+ 22206 5
= 132 22207
imp 22208 89
all 22209
imp 22210 89
imp 22211 89
imp 22205 22212
imp 22213 89
= 1616 10176
imp 22215 89
all 22216
imp 22217 89
+ 22206 539
= 132 22219
imp 22220 89
all 22221
imp 22222 89
imp 22223 89
imp 22218 22224
imp 22225 89
= 5806 10203
imp 22227 89
all 22228
imp 22229 89
* 1 10203
+ 22231 710
= 384 22232
imp 22233 89
all 22234
imp 22235 89
imp 22236 89
imp 22230 22237
imp 22238 89
= 7 10203
imp 22240 89
all 22241
imp 22242 89
+ 22231 5
= 384 22244
imp 22245 89
all 22246
imp 22247 89
imp 22248 89
imp 22243 22249
imp 22250 89
imp 22251 14692
imp 22239 22252
= 174 10230
imp 22254 89
all 22255
imp 22256 89
* 1 10230
+ 22258 17
= 532 22259
imp 22260 89
all 22261
imp 22262 89
imp 22263 89
imp 22257 22264
imp 22265 89
= 7 10230
imp 22267 89
all 22268
imp 22269 89
+ 22258 5
= 532 22271
imp 22272 89
all 22273
imp 22274 89
imp 22275 89
imp 22270 22276
imp 22277 89
imp 22278 109
imp 22266 22279
all 22280
= 174 21964
imp 22282 89
all 22283
imp 22284 89
+ 21969 17
= 539 22286
imp 22287 89
all 22288
imp 22289 89
imp 22290 89
imp 22285 22291
imp 22292 89
imp 21977 109
imp 22293 22294
all 22295
all 22296
= 710 482
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
imp 480 22302
imp 22303 89
= 710 637
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
imp 636 22309
imp 22310 89
imp 22311 109
imp 22304 22312
all 22313
all 22314
all 22315
spec 650 117 3049
spec 22316 17 22317
spec 22297 539 22318
spec 22281 532 22319
spec 22253 1 22320
* 1551 384
s 22322
= 1616 22323
imp 22324 89
all 22325
imp 22326 89
* 1 22323
+ 22328 539
= 532 22329
imp 22330 89
all 22331
imp 22332 89
imp 22333 89
imp 22327 22334
imp 22335 89
= 5806 1551
imp 22337 89
all 22338
imp 22339 89
= 2908 1515
imp 22341 89
all 22342
imp 22343 89
* 1515 532
s 22345
= 7 22346
imp 22347 89
all 22348
imp 22349 89
* 1 22346
+ 22351 5
= 539 22352
imp 22353 89
all 22354
imp 22355 89
imp 22356 89
imp 22350 22357
imp 22358 89
imp 22359 22251
imp 22344 22360
spec 21951 539 3049
spec 22361 532 22362
spec 97 1615 3049
mp 22340 22363 22364
mp 22336 22365 3049
mp 22226 22321 22366
= 174 445
imp 22368 89
all 22369
imp 22370 89
* 1 445
+ 22372 17
= 384 22373
imp 22374 89
all 22375
imp 22376 89
imp 22377 89
imp 22371 22378
imp 22379 89
subst 22380 5 539 3049 3049
mp 22214 22367 22381
subst 22201 532 1 22382 3049
subst 22184 539 5 22185 22383
mp 776 3049 22384
intro 22385
mp 21893 22165 22386
intro 22387
dne 22388
intro 22389
intro 22390
gen 22391
gen 22392
mp 15128 3049 22393
mp 21684 22394 3049
intro 22395
mp 21687 21891 22396
intro 22397
mp 21690 21851 22398
intro 22399
mp 21849 21850 22400
intro 22401
intro 22402
mp 21713 3049 3049
intro 22404
intro 22405
mp 21715 3049 22406
intro 22407
dne 22408
mp 21713 22403 22409
intro 22410
mp 21684 3049 3049
intro 22412
intro 22413
mp 21715 3049 22414
intro 22415
dne 22416
mp 21684 22411 22417
intro 22418
mp 21716 22419 3049
mp 21815 3049 22420
intro 22421
gen 22422
mp 21718 3049 22423
intro 22424
dne 22425
mp 21788 3049 22426
intro 22427
gen 22428
mp 21721 21761 22429
intro 22430
dne 22431
intro 22432
mp 699 3049 3049
intro 22434
intro 22435
mp 838 3049 22436
intro 22437
dne 22438
mp 699 22433 22439
intro 22440
mp 836 3049 3049
intro 22442
intro 22443
mp 838 3049 22444
intro 22445
dne 22446
mp 836 22441 22447
intro 22448
mp 839 3049 3049
intro 22450
intro 22451
mp 841 3049 22452
intro 22453
dne 22454
mp 839 22449 22455
intro 22456
mp 841 3049 15801
intro 22458
dne 22459
mp 753 22457 22460
intro 22461
mp 842 22462 3049
mp 21696 3049 22463
intro 22464
gen 22465
mp 844 3049 22466
intro 22467
dne 22468
mp 21669 3049 22469
intro 22470
gen 22471
mp 847 3049 22472
intro 22473
dne 22474
intro 22475
gen 22476
gen 22477
mp 890 21642 22478
intro 22479
* 303 539
s 22481
= 7 22482
imp 22483 89
all 22484
imp 22485 89
* 1 22482
+ 22487 5
= 710 22488
imp 22489 89
all 22490
imp 22491 89
imp 22492 89
imp 22486 22493
imp 22494 89
imp 22495 89
all 22496
imp 808 89
all 22498
imp 22499 89
= 1543 338
imp 22501 89
all 22502
imp 22503 89
imp 22504 89
imp 327 22505
imp 22506 89
imp 22507 89
all 22508
imp 22509 89
all 22510
spec 355 532 3049
spec 22511 384 22512
spec 22500 5 22513
= 174 22482
imp 22515 89
all 22516
imp 22517 89
+ 22487 17
= 710 22519
imp 22520 89
all 22521
imp 22522 89
imp 22523 89
imp 22518 22524
imp 22525 89
= 7 2704
imp 22527 89
all 22528
imp 22529 89
+ 2709 5
= 799 22531
imp 22532 89
all 22533
imp 22534 89
imp 22535 89
imp 22530 22536
imp 22537 89
* 581 532
s 22539
= 174 22540
imp 22541 89
all 22542
imp 22543 89
* 1 22540
+ 22545 17
= 539 22546
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
imp 22544 22551
imp 22552 89
= 7 22540
imp 22554 89
all 22555
imp 22556 89
+ 22545 5
= 539 22558
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
imp 22557 22563
imp 22564 89
imp 22565 109
imp 22553 22566
* 583 539
s 22568
= 174 22569
imp 22570 89
all 22571
imp 22572 89
* 1 22569
+ 22574 17
= 710 22575
imp 22576 89
all 22577
imp 22578 89
imp 22579 89
imp 22573 22580
imp 22581 89
= 7 22569
imp 22583 89
all 22584
imp 22585 89
+ 22574 5
= 710 22587
imp 22588 89
all 22589
imp 22590 89
imp 22591 89
imp 22586 22592
imp 22593 89
imp 22594 109
imp 22582 22595
all 22596
* 303 710
s 22598
= 174 22599
imp 22600 89
all 22601
imp 22602 89
* 1 22599
+ 22604 17
= 799 22605
imp 22606 89
all 22607
imp 22608 89
imp 22609 89
imp 22603 22610
imp 22611 89
= 7 22599
imp 22613 89
all 22614
imp 22615 89
+ 22604 5
= 799 22617
imp 22618 89
all 22619
imp 22620 89
imp 22621 89
imp 22616 22622
imp 22623 89
imp 22624 109
imp 22612 22625
all 22626
all 22627
= 1543 482
imp 22629 89
all 22630
imp 22631 89
imp 22632 89
imp 480 22633
imp 22634 89
= 1543 637
imp 22636 89
all 22637
imp 22638 89
imp 22639 89
imp 636 22640
imp 22641 89
imp 22642 109
imp 22635 22643
all 22644
all 22645
all 22646
spec 650 384 3049
spec 22647 132 22648
spec 22628 17 22649
spec 22597 1 22650
spec 22567 5 22651
imp 22538 22565
imp 2343 22653
imp 703 22039
all 22655
spec 22656 17 3049
spec 22654 1 22657
mp 2522 22658 3049
mp 22495 22659 3049
mp 15530 22652 22660
mp 15689 22661 3049
subst 22538 1 5 22662 3049
mp 22526 3049 22663
intro 22664
gen 22665
mp 22497 22514 22666
intro 22667
dne 22668
intro 22669
intro 22670
intro 22671
gen 22672
gen 22673
gen 22674
gen 22675
gen 22676
gen 22677
gen 22678
mp 833 22480 22679
intro 22680
= 51 746
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
imp 744 22686
imp 22687 89
= 51 338
imp 22689 89
all 22690
imp 22691 89
imp 22692 89
imp 327 22693
imp 22694 89
= 51 769
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
imp 767 22700
imp 22701 89
imp 22695 22702
imp 757 22703
all 22704
all 22705
imp 22688 89
imp 22706 22707
imp 22708 89
imp 22709 89
imp 22688 22710
imp 22711 89
imp 22712 89
all 22713
imp 22714 89
spec 790 51 3049
* 51 51
s 22717
= 738 22718
imp 22719 89
all 22720
imp 22721 89
* 1 22718
+ 22723 51
= 51 22724
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
imp 22722 22729
imp 22730 89
* 173 51
s 22732
= 7 22733
imp 22734 89
all 22735
imp 22736 89
* 1 22733
+ 22738 5
= 51 22739
imp 22740 89
all 22741
imp 22742 89
imp 22743 89
imp 22737 22744
imp 22745 89
* 761 51
s 22747
= 760 22748
imp 22749 89
all 22750
imp 22751 89
* 1 22748
+ 22753 758
= 51 22754
imp 22755 89
all 22756
imp 22757 89
imp 22758 89
imp 22752 22759
imp 22760 89
imp 22746 22761
imp 757 22762
all 22763
all 22764
imp 22731 89
imp 22765 22766
imp 22767 89
imp 22768 89
imp 22731 22769
imp 22770 89
spec 22713 51 3049
= 17502 22718
spec 22720 0 3049
= 1 22718
= 22718 1
= 22718 198
spec 56 51 3049
refl 22718
law 22779
subst 22777 22717 51 22778 22780
subst 22776 737 17506 17521 22781
subst 22775 22718 17506 22782 22780
subst 17505 17506 22718 22783 17532
mp 22773 22774 22784
intro 22785
mp 22722 3049 22786
* 0 22718
+ 22788 51
= 51 22789
spec 22726 0 3049
= 1 22789
= 22789 1
= 22789 16404
= 22788 1
* 0 17506
spec 49 17506 3049
= 22788 48
refl 22788
law 22799
subst 22798 22718 17506 22782 22800
subst 22795 22796 0 22797 22801
refl 22789
law 22803
subst 22794 22788 0 22802 22804
subst 22793 3882 51 3883 22805
subst 22792 22789 51 22806 22804
mp 22790 22791 22807
intro 22808
mp 22728 22787 22809
intro 22810
mp 22731 3049 22811
imp 102 13952
imp 16003 22813
spec 13957 0 13958
spec 22814 5 22815
mp 757 22816 3049
spec 102 5 3049
mp 15971 22817 22818
mp 9737 13948 22819
intro 22820
dne 22821
intro 22822
intro 22823
gen 22824
gen 22825
mp 22765 3049 22826
mp 22731 22827 22811
intro 22828
mp 22768 22812 22829
intro 22830
mp 22771 22772 22831
intro 22832
mp 22715 22716 22833
intro 22834
mp 792 22681 22835
intro 22836
imp 383 288
imp 249 22838
all 22839
= 19622 5
imp 22841 89
all 22842
imp 22843 89
imp 22844 89
imp 22840 22845
imp 22846 89
imp 22847 89
imp 249 22848
imp 22849 89
imp 22850 89
all 22851
+ 2032 1
= 22853 5
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
imp 291 22858
imp 22859 89
imp 22860 89
imp 249 22861
imp 22862 89
imp 22863 89
all 22864
imp 22865 89
spec 301 118 3049
spec 22866 5 22867
imp 808 345
imp 1899 22869
all 22870
all 22871
imp 22872 89
imp 1955 22873
imp 22874 89
imp 22875 89
all 22876
imp 22877 89
imp 22878 89
all 22879
imp 22880 89
imp 719 670
imp 703 22882
all 22883
all 22884
imp 22885 89
all 22886
imp 8708 288
imp 249 22888
all 22889
imp 808 670
imp 1899 22891
all 22892
all 22893
imp 22894 89
all 22895
imp 22896 89
imp 20631 22897
imp 22890 22898
imp 249 22899
imp 22038 670
imp 531 22901
all 22902
all 22903
imp 22904 89
all 22905
imp 22906 89
imp 16228 22907
imp 291 22908
imp 249 22909
all 22910
= 1506 541
imp 22912 89
all 22913
imp 22914 89
imp 22915 89
imp 538 22916
imp 22917 89
imp 22918 670
imp 531 22919
all 22920
all 22921
imp 22922 89
all 22923
imp 22924 89
imp 7287 22925
imp 291 22926
imp 249 22927
all 22928
all 22929
spec 683 132 3049
spec 22930 117 22931
spec 22911 17 22932
spec 22900 1 22933
mp 249 22934 3049
mp 22840 22935 3049
= 7936 16547
imp 22937 89
all 22938
imp 22939 89
= 1622 2032
imp 22941 89
all 22942
imp 22943 89
imp 22857 20631
imp 22944 22945
= 5264 17
imp 22947 89
all 22948
imp 22949 89
imp 113 16228
imp 22950 22951
all 22952
spec 130 132 3049
spec 22953 5911 22954
spec 22946 1 22955
= 5911 5911
spec 22938 5 3049
refl 5911
law 22959
mp 22957 22958 22960
intro 22961
mp 22940 22956 22962
mp 22844 22963 3049
mp 19615 22936 22964
imp 22038 345
imp 1582 22966
all 22967
all 22968
imp 22969 89
imp 9793 22970
imp 22971 89
imp 22972 89
all 22973
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
= 582 21600
imp 22979 89
all 22980
imp 22981 89
* 1 21600
+ 22983 132
= 5 22984
imp 22985 89
all 22986
imp 22987 89
imp 22988 89
imp 22982 22989
imp 22990 89
= 132 21702
imp 22992 89
all 22993
imp 22994 89
imp 22995 89
imp 21700 22996
imp 22997 89
= 117 21702
imp 22999 89
all 23000
imp 23001 89
imp 23002 89
imp 21700 23003
imp 23004 89
imp 22998 23005
imp 1899 23006
all 23007
all 23008
imp 23009 89
imp 22991 23010
imp 23011 89
imp 23012 89
all 23013
imp 8708 436
imp 249 23015
all 23016
imp 20635 517
imp 249 23018
all 23019
* 849 132
s 23021
= 174 23022
imp 23023 89
all 23024
imp 23025 89
* 1 23022
+ 23027 17
= 5 23028
imp 23029 89
all 23030
imp 23031 89
imp 23032 89
imp 23026 23033
imp 23034 89
= 384 541
imp 23036 89
all 23037
imp 23038 89
imp 23039 89
imp 538 23040
imp 23041 89
imp 23042 555
imp 1582 23043
all 23044
all 23045
imp 23046 89
imp 23035 23047
imp 23048 89
imp 23049 89
all 23050
imp 23051 89
imp 284 23052
imp 23020 23053
imp 513 23054
imp 284 388
imp 249 23056
all 23057
= 5 15682
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
imp 15681 23063
imp 23064 89
= 532 712
imp 23066 89
all 23067
imp 23068 89
imp 23069 89
imp 709 23070
imp 23071 89
= 117 712
imp 23073 89
all 23074
imp 23075 89
imp 23076 89
imp 709 23077
imp 23078 89
imp 23072 23079
imp 531 23080
all 23081
all 23082
imp 23083 89
imp 23065 23084
imp 23085 89
imp 23086 89
all 23087
imp 23088 89
imp 383 23089
imp 23058 23090
imp 379 23091
all 23092
spec 571 1 3049
spec 570 5 23094
spec 23093 117 23095
spec 23055 17 23096
mp 245 23097 3049
mp 23017 23098 3049
= 22853 17
imp 23100 89
all 23101
imp 23102 89
= 118 2032
imp 23104 89
all 23105
imp 23106 89
= 133 8868
imp 23108 89
all 23109
imp 23110 89
+ 8868 1
= 23112 5
imp 23113 89
all 23114
imp 23115 89
imp 23116 655
imp 23111 23117
spec 20064 16547 20065
spec 23118 5 23119
= 19522 16547
spec 23105 384 3049
spec 7336 384 7337
mp 23121 23122 23123
intro 23124
mp 23107 23120 23125
mp 23103 23126 3049
mp 122 23099 23127
= 5469 1761
imp 23129 89
all 23130
imp 23131 89
+ 1766 532
= 17 23133
imp 23134 89
all 23135
imp 23136 89
imp 23137 89
imp 23132 23138
imp 23139 89
imp 22061 345
imp 1756 23141
all 23142
all 23143
imp 23144 89
imp 23140 23145
imp 23146 89
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
all 23151
imp 23152 89
spec 23151 1 3049
imp 808 23005
imp 1899 23155
all 23156
all 23157
imp 23158 89
imp 22991 23159
imp 23160 89
spec 22973 17 3049
mp 22991 3049 3049
= 384 21970
imp 23164 89
all 23165
imp 23166 89
imp 23167 89
imp 21968 23168
imp 23169 89
= 132 21970
imp 23171 89
all 23172
imp 23173 89
imp 23174 89
imp 21968 23175
imp 23176 89
imp 23170 23177
imp 8462 23178
= 384 712
imp 23180 89
all 23181
imp 23182 89
imp 23183 89
imp 709 23184
imp 23185 89
imp 23072 23186
imp 1756 23187
all 23188
spec 23189 5 3049
spec 23179 1 23190
mp 1899 23191 3049
* 303 799
s 23193
= 7 23194
imp 23195 89
all 23196
imp 23197 89
* 1 23194
+ 23199 5
= 1543 23200
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
imp 23198 23205
imp 23206 89
imp 23207 23170
imp 8462 23208
imp 22061 23072
imp 1756 23210
all 23211
spec 23212 5 3049
spec 23209 1 23213
mp 1899 23214 3049
mp 808 23215 3049
mp 22998 23192 23216
intro 23217
intro 23218
gen 23219
gen 23220
mp 23158 23163 23221
intro 23222
mp 23161 23162 23223
intro 23224
mp 22975 23154 23225
intro 23226
intro 23227
mp 23009 3049 3049
intro 23229
intro 23230
mp 23011 3049 23231
intro 23232
dne 23233
mp 23009 23228 23234
intro 23235
intro 23163
intro 23237
mp 23011 3049 23238
intro 23239
dne 23240
mp 22991 23236 23241
intro 23242
mp 23012 23243 3049
mp 23153 3049 23244
intro 23245
gen 23246
mp 23014 23128 23247
intro 23248
dne 23249
mp 22978 3049 23250
intro 23251
gen 23252
mp 22887 22965 23253
intro 23254
dne 23255
intro 23256
mp 22844 3049 3049
intro 23258
intro 23259
mp 22846 3049 23260
intro 23261
dne 23262
mp 22844 23257 23263
intro 23264
mp 22840 3049 3049
intro 23266
intro 23267
mp 22846 3049 23268
intro 23269
dne 23270
mp 22840 23265 23271
intro 23272
mp 22847 3049 3049
intro 23274
intro 23275
mp 22849 3049 23276
intro 23277
dne 23278
mp 22847 23273 23279
intro 23280
mp 249 3049 3049
intro 23282
intro 23283
mp 22849 3049 23284
intro 23285
dne 23286
mp 249 23281 23287
intro 23288
mp 22850 23289 3049
mp 22881 3049 23290
intro 23291
gen 23292
mp 22852 22868 23293
intro 23294
dne 23295
gen 23296
gen 23297
gen 23298
gen 23299
mp 736 22837 23300
intro 23301
imp 719 23005
imp 17672 23303
all 23304
all 23305
imp 23306 89
all 23307
imp 23308 89
imp 284 23309
all 23310
spec 23310 5 3049
spec 97 5 3049
mp 9742 23312 23313
intro 23314
= 174 581
imp 23316 89
all 23317
imp 23318 89
imp 23319 23303
all 23320
all 23321
imp 23322 89
all 23323
imp 23324 89
imp 443 23325
imp 23310 23326
all 23327
imp 757 671
all 23329
all 23330
imp 23331 89
all 23332
imp 23333 89
imp 15971 23334
ind 23310
= 0 338
imp 23337 89
all 23338
imp 23339 89
imp 23340 89
imp 327 23341
imp 23342 89
imp 21709 23343
imp 757 23344
all 23345
all 23346
spec 23332 0 3049
mp 23347 23348 22826
intro 23349
intro 23350
mp 23335 23336 23351
mp 284 3049 3049
= 174 583
imp 23354 89
all 23355
imp 23356 89
imp 808 555
imp 23357 23358
all 23359
all 23360
imp 23361 89
all 23362
imp 23363 89
imp 21977 89
all 23365
imp 719 89
all 23367
imp 23368 89
= 799 338
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
imp 327 23374
imp 23375 89
imp 23376 89
all 23377
imp 23378 89
all 23379
spec 355 384 3049
spec 23380 132 23381
spec 23369 5 23382
imp 22038 23079
imp 853 23384
all 23385
all 23386
imp 23387 89
all 23388
imp 23389 89
* 581 384
s 23391
= 174 23392
imp 23393 89
all 23394
imp 23395 89
* 1 23392
+ 23397 17
= 5 23398
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
imp 23396 23403
imp 23404 89
imp 23186 23079
imp 703 23406
all 23407
all 23408
imp 23409 89
imp 23405 23410
imp 23411 89
imp 23412 89
all 23413
= 59 532
imp 23415 89
all 23416
imp 23417 89
imp 8708 23418
imp 249 23419
all 23420
* 583 532
s 23422
= 174 23423
imp 23424 89
all 23425
imp 23426 89
* 1 23423
+ 23428 17
= 5 23429
imp 23430 89
all 23431
imp 23432 89
imp 23433 89
imp 23427 23434
imp 23435 89
= 532 801
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
imp 798 23441
imp 23442 89
= 117 801
imp 23444 89
all 23445
imp 23446 89
imp 23447 89
imp 798 23448
imp 23449 89
imp 23443 23450
imp 1899 23451
all 23452
all 23453
imp 23454 89
imp 23436 23455
imp 23456 89
imp 23457 89
all 23458
imp 23459 89
imp 8708 23460
imp 23421 23461
imp 1282 23462
= 59 539
imp 23464 89
all 23465
imp 23466 89
imp 284 23467
imp 249 23468
all 23469
= 5 22519
imp 23471 89
all 23472
imp 23473 89
imp 23474 89
imp 22518 23475
imp 23476 89
= 539 22031
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
imp 22029 23482
imp 23483 89
= 117 22031
imp 23485 89
all 23486
imp 23487 89
imp 23488 89
imp 22029 23489
imp 23490 89
imp 23484 23491
imp 531 23492
all 23493
all 23494
imp 23495 89
imp 23477 23496
imp 23497 89
imp 23498 89
all 23499
imp 23500 89
imp 20635 23501
imp 23470 23502
imp 18007 23503
all 23504
= 710 541
imp 23506 89
all 23507
imp 23508 89
imp 23509 89
imp 538 23510
imp 23511 89
imp 23512 555
imp 531 23513
all 23514
all 23515
imp 23516 89
imp 527 23517
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
imp 284 23522
imp 520 23523
imp 513 23524
all 23525
all 23526
spec 571 5 3049
spec 23527 117 23528
spec 23505 17 23529
spec 23463 1 23530
mp 379 23531 3049
= 8 539
imp 23533 89
all 23534
imp 23535 89
imp 23536 23418
imp 249 23537
spec 23538 1 3049
mp 249 23539 3049
imp 19615 113
imp 7781 23541
spec 130 1 3049
spec 129 117 23543
spec 23542 384 23544
mp 383 23545 3049
mp 8139 23546 3049
mp 20635 23540 23547
intro 23548
intro 23549
gen 23550
mp 391 23532 23551
= 5264 132
imp 23553 89
all 23554
imp 23555 89
imp 7287 113
imp 22148 23557
spec 129 532 23543
spec 23558 117 23559
* 581 539
s 23561
= 7 23562
imp 23563 89
all 23564
imp 23565 89
* 1 23562
+ 23567 5
= 710 23568
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
imp 23566 23573
imp 23574 89
= 8 710
imp 23576 89
all 23577
imp 23578 89
imp 23575 23579
imp 808 3063
all 23581
= 8 1543
imp 23583 89
all 23584
imp 23585 89
imp 22507 23586
all 23587
all 23588
spec 576 532 3049
spec 23589 384 23590
spec 23582 17 23591
spec 23580 1 23592
mp 21977 23593 3049
mp 23536 23560 23594
mp 23556 23595 3049
mp 383 23552 23596
imp 22061 23450
imp 15039 23598
all 23599
all 23600
imp 23601 89
all 23602
imp 23603 89
spec 23602 1 3049
imp 17960 89
= 685 539
imp 23607 89
all 23608
imp 23609 89
= 532 22617
imp 23611 89
all 23612
imp 23613 89
imp 23614 89
imp 22616 23615
imp 23616 89
= 132 22617
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
imp 22616 23622
imp 23623 89
imp 23617 23624
imp 23610 23625
= 384 22031
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
imp 22029 23631
imp 23632 89
imp 23484 23633
imp 1582 23634
all 23635
spec 23636 5 3049
spec 23626 1 23637
mp 703 23638 3049
imp 4798 23617
imp 23610 23640
imp 5228 23484
imp 1582 23642
all 23643
spec 23644 5 3049
spec 23641 1 23645
mp 703 23646 3049
mp 22038 23647 3049
mp 23186 23639 23648
intro 23649
spec 22150 384 22151
spec 22157 384 22158
mp 853 23652 3049
mp 7879 23651 23653
mp 23606 23654 3049
mp 703 23650 23655
mp 23079 3049 23656
intro 23657
* 6 710
s 23659
= 174 23660
imp 23661 89
all 23662
imp 23663 89
* 1 23660
+ 23665 17
= 132 23666
imp 23667 89
all 23668
imp 23669 89
imp 23670 89
imp 23664 23671
imp 23672 89
subst 1109 5 384 3049 4836
* 849 799
s 23675
= 7 23676
imp 23677 89
all 23678
imp 23679 89
* 1 23676
+ 23681 5
= 1543 23682
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
imp 23680 23687
imp 23688 89
* 1615 710
s 23690
= 7 23691
imp 23692 89
all 23693
imp 23694 89
* 1 23691
+ 23696 5
= 132 23697
imp 23698 89
all 23699
imp 23700 89
imp 23701 89
imp 23695 23702
imp 23703 89
= 582 23676
imp 23705 89
all 23706
imp 23707 89
+ 23681 132
= 1543 23709
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
imp 23708 23714
imp 23715 89
* 1615 1543
s 23717
= 1514 23718
imp 23719 89
all 23720
imp 23721 89
* 1 23718
+ 23723 384
= 1506 23724
imp 23725 89
all 23726
imp 23727 89
imp 23728 89
imp 23722 23729
imp 23730 89
= 7 23718
imp 23732 89
all 23733
imp 23734 89
+ 23723 5
= 1506 23736
imp 23737 89
all 23738
imp 23739 89
imp 23740 89
imp 23735 23741
imp 23742 89
imp 23743 14059
imp 23731 23744
* 1551 1506
s 23746
= 174 23747
imp 23748 89
all 23749
imp 23750 89
* 1 23747
+ 23752 17
= 1674 23753
imp 23754 89
all 23755
imp 23756 89
imp 23757 89
imp 23751 23758
imp 23759 89
= 7 23747
imp 23761 89
all 23762
imp 23763 89
+ 23752 5
= 1674 23765
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
imp 23764 23770
imp 23771 89
imp 23772 109
imp 23760 23773
all 23774
spec 3856 384 3877
spec 23775 117 23776
spec 23745 1 23777
mp 23716 23778 3049
mp 23689 23779 3049
subst 23704 117 1 23780 3049
intro 23781
* 6 1543
s 23783
= 174 23784
imp 23785 89
all 23786
imp 23787 89
* 1 23784
+ 23789 17
= 1506 23790
imp 23791 89
all 23792
imp 23793 89
imp 23794 89
imp 23788 23795
imp 23796 89
subst 5447 384 5 23674 7041
subst 23797 5 384 23798 3049
mp 23689 23782 23799
subst 23673 384 5 23674 23800
mp 23079 3049 23801
intro 23802
mp 23606 23658 23803
intro 23804
dne 23805
intro 23806
intro 23807
gen 23808
gen 23809
mp 23387 23605 23810
intro 23811
intro 23812
mp 23409 3049 3049
intro 23814
intro 23815
mp 23411 3049 23816
intro 23817
dne 23818
mp 23409 23813 23819
intro 23820
mp 23405 3049 3049
intro 23822
intro 23823
mp 23411 3049 23824
intro 23825
dne 23826
mp 23405 23821 23827
intro 23828
mp 23412 23829 3049
mp 23604 3049 23830
intro 23831
gen 23832
mp 23414 23597 23833
intro 23834
dne 23835
mp 23390 3049 23836
intro 23837
gen 23838
mp 23366 23383 23839
intro 23840
dne 23841
mp 23364 3049 23842
intro 23843
gen 23844
mp 23308 23353 23845
intro 23846
dne 23847
intro 23848
imp 191 113
imp 19554 23850
spec 129 198 23543
spec 23851 17 23852
spec 107 1 3049
mp 107 23853 23854
mp 443 23855 3049
mp 284 23849 23856
intro 23857
intro 23858
gen 23859
mp 23328 23352 23860
mp 23311 23315 23861
intro 23862
intro 23863
intro 23864
gen 23865
gen 23866
gen 23867
gen 23868
mp 684 23302 23869
intro 23870
+ 490 5
= 23872 384
imp 23873 89
all 23874
imp 23875 89
imp 23876 89
imp 636 23877
imp 23878 89
+ 490 17
= 23880 384
imp 23881 89
all 23882
imp 23883 89
imp 23884 89
imp 480 23885
imp 23886 89
= 685 23392
imp 23888 89
all 23889
imp 23890 89
* 23392 1
+ 23892 117
= 23893 532
imp 23894 89
all 23895
imp 23896 89
imp 23897 89
imp 23891 23898
imp 23899 89
= 7 23392
imp 23901 89
all 23902
imp 23903 89
+ 23892 5
= 23905 532
imp 23906 89
all 23907
imp 23908 89
imp 23909 89
imp 23904 23910
imp 23911 89
imp 23912 1070
imp 23900 23913
* 23423 1
+ 23915 17
= 23916 539
imp 23917 89
all 23918
imp 23919 89
imp 23920 89
imp 23427 23921
imp 23922 89
= 7 23423
imp 23924 89
all 23925
imp 23926 89
+ 23915 5
= 23928 539
imp 23929 89
all 23930
imp 23931 89
imp 23932 89
imp 23927 23933
imp 23934 89
imp 23935 109
imp 23923 23936
all 23937
= 607 710
imp 23939 89
all 23940
imp 23941 89
imp 23942 89
imp 606 23943
imp 23944 89
= 309 710
imp 23946 89
all 23947
imp 23948 89
imp 23949 89
imp 307 23950
imp 23951 89
imp 23952 109
imp 23945 23953
all 23954
all 23955
spec 626 132 3049
spec 23956 322 23957
spec 23938 5 23958
spec 23914 1 23959
+ 23397 5
= 532 23961
imp 23962 89
all 23963
imp 23964 89
imp 23965 89
imp 23904 23966
imp 23967 89
imp 23968 23912
* 534 1
+ 23970 5
= 23971 539
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
imp 538 23976
imp 23977 89
imp 548 23978
all 23979
= 710 338
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
imp 327 23985
imp 23986 89
= 329 710
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
imp 327 23992
imp 23993 89
imp 23987 23994
all 23995
all 23996
spec 631 132 3049
spec 23997 117 23998
spec 23980 17 23999
spec 23969 5 24000
mp 489 24001 3049
mp 23887 23960 24002
spec 23969 1 24000
mp 644 24004 3049
mp 23879 24003 24005
intro 24006
intro 24007
gen 24008
gen 24009
gen 24010
gen 24011
gen 24012
mp 651 23871 24013
intro 24014
mp 327 3049 3049
intro 24016
intro 24017
mp 344 3049 24018
intro 24019
dne 24020
mp 327 3049 24021
mp 342 3049 3049
intro 24023
intro 24024
mp 344 3049 24025
intro 24026
dne 24027
spec 23882 1 3049
* 448 5
+ 24030 17
= 24031 1
subst 7045 132 338 3049 7164
= 24031 42
= 490 481
spec 66 323 3049
spec 24035 1 24036
refl 329
law 24038
subst 24034 328 337 24037 24039
subst 24032 338 132 24033 24040
mp 330 24029 24041
intro 24042
mp 23884 3049 24043
intro 24044
gen 24045
mp 341 24028 24046
intro 24047
dne 24048
mp 333 24022 24049
intro 24050
intro 24051
gen 24052
gen 24053
gen 24054
gen 24055
mp 632 24015 24056
intro 24057
imp 593 89
all 24059
+ 588 17
= 589 24061
= 7043 5445
imp 24063 13974
spec 14913 17 14914
spec 24064 588 24065
+ 11181 132
= 24067 1
+ 10170 117
+ 11181 117
= 24069 24070
= 685 583
imp 24072 89
all 24073
imp 24074 89
+ 1903 117
= 24076 532
+ 10170 132
= 24078 532
imp 24079 209
imp 24077 24080
imp 8210 24081
+ 1586 132
= 24083 539
+ 11809 384
= 24085 539
imp 24086 209
imp 24084 24087
imp 8346 24088
all 24089
= 5469 1551
imp 24091 89
all 24092
imp 24093 89
+ 1760 384
= 24095 710
+ 11438 17
= 24097 710
imp 24098 209
imp 24096 24099
imp 24094 24100
all 24101
all 24102
+ 1552 117
= 24104 799
* 1551 1
+ 24106 17
= 24107 799
imp 24108 209
imp 24105 24109
imp 9206 24110
all 24111
all 24112
all 24113
all 20675
spec 601 384 3049
spec 24115 132 24116
spec 24114 17 24117
spec 24103 117 24118
spec 24090 1 24119
spec 24082 5 24120
mp 24075 24121 3049
mp 593 24122 3049
mp 590 24123 3049
mp 113 19406 24124
= 24067 532
= 24069 532
imp 24127 284
imp 24126 24128
imp 8866 24129
+ 1586 384
= 24131 539
+ 11809 132
= 24133 539
imp 24134 209
imp 24132 24135
imp 8996 24136
all 24137
+ 1760 532
= 24139 710
imp 24140 24099
imp 9104 24141
all 24142
all 24143
spec 24114 117 24117
spec 24144 17 24145
spec 24138 5 24146
spec 24130 1 24147
mp 587 24148 3049
mp 590 24149 3049
mp 593 24150 3049
mp 209 24125 24151
subst 1109 5 1 24152 4836
subst 896 1 5 24153 5110
refl 24061
law 24155
subst 24071 5 1 24154 24156
= 1 24076
refl 592
law 24159
subst 24158 592 384 3049 24160
subst 5510 592 24061 24157 24161
subst 24068 384 24061 24162 3049
mp 24062 24066 24163
mp 8687 3049 24164
intro 24165
gen 24166
mp 24060 3049 24167
intro 24168
dne 24169
mp 37 3049 24170
intro 24171
gen 24172
mp 610 3049 24173
intro 24174
dne 24175
intro 24176
mp 618 3049 3049
intro 24178
intro 24179
mp 620 3049 24180
intro 24181
dne 24182
mp 618 24177 24183
intro 24184
mp 307 3049 3049
intro 24186
intro 24187
mp 620 3049 24188
intro 24189
dne 24190
mp 307 24185 24191
intro 24192
mp 621 24193 3049
intro 24194
mp 611 3049 3049
intro 24196
intro 24197
mp 613 3049 24198
intro 24199
dne 24200
mp 611 24195 24201
intro 24202
intro 20957
intro 24204
mp 613 3049 24205
intro 24206
dne 24207
mp 606 24203 24208
intro 24209
mp 614 24210 3049
intro 24211
intro 24212
gen 24213
gen 24214
gen 24215
gen 24216
mp 627 24058 24217
intro 24218
s 24067
+ 24220 1
= 24221 24067
imp 24222 89
all 24223
imp 24224 89
spec 186 589 3049
+ 24076 1
= 24227 24067
imp 24228 89
all 24229
imp 24230 89
= 24221 24076
imp 24232 89
all 24233
imp 24234 89
+ 11184 384
s 24236
+ 24237 1
+ 11180 132
= 24238 24239
imp 24240 89
all 24241
imp 24242 89
+ 24239 1
= 24244 5
imp 24245 89
all 24246
imp 24247 89
= 24238 5
imp 24249 89
all 24250
imp 24251 89
imp 24248 24252
imp 24243 24253
* 1615 132
+ 24255 532
s 24256
+ 24257 1
= 24258 17
imp 24259 89
all 24260
imp 24261 89
= 24258 5
imp 24263 89
all 24264
imp 24265 89
imp 113 24266
imp 24262 24267
all 24268
s 589
spec 130 24270 3049
spec 24269 592 24271
spec 24254 589 24272
+ 11181 583
+ 24274 1
= 24275 24076
imp 24276 89
all 24277
imp 24278 89
= 24221 24274
imp 24280 89
all 24281
imp 24282 89
+ 11184 849
= 24238 24284
imp 24285 89
all 24286
imp 24287 89
+ 24284 1
= 24289 5
imp 24290 89
all 24291
imp 24292 89
imp 24293 24252
imp 24288 24294
+ 588 581
spec 24269 24296 24271
spec 24295 592 24297
+ 11181 581
+ 24299 1
= 24300 24274
imp 24301 89
all 24302
imp 24303 89
= 24221 24299
imp 24305 89
all 24306
imp 24307 89
+ 11184 583
= 24238 24309
imp 24310 89
all 24311
imp 24312 89
+ 24309 1
= 24314 5
imp 24315 89
all 24316
imp 24317 89
imp 24318 24252
imp 24313 24319
+ 588 303
spec 24269 24321 24271
spec 24320 24296 24322
= 24270 24321
= 24220 1
imp 24325 24252
spec 115 24270 3049
spec 24326 24321 24327
= 1 24299
addS 588 117
law 24330
refl 24321
law 24332
subst 24329 24321 24270 24331 24333
mp 24324 24328 24334
mp 24308 24323 24335
+ 11181 1
= 24337 11181
imp 24338 89
all 24339
imp 24340 89
+ 11184 1
= 24342 11184
imp 24343 89
all 24344
imp 24345 89
+ 11184 5
= 24314 24347
imp 24348 89
all 24349
imp 24350 89
imp 8703 24351
imp 24346 24352
+ 24255 1
= 24354 24255
imp 24355 89
all 24356
imp 24357 89
+ 24255 17
+ 24359 1
+ 24255 5
= 24360 24361
imp 24362 89
all 24363
imp 24364 89
imp 113 24365
imp 24358 24366
all 24367
+ 22322 1
= 24369 117
imp 24370 89
all 24371
imp 24372 89
+ 22322 17
+ 24374 1
= 24375 140
imp 24376 89
all 24377
imp 24378 89
imp 113 24379
imp 24373 24380
all 24381
all 24382
spec 149 588 3049
spec 24383 588 24384
spec 24368 303 24385
spec 24353 581 24386
spec 97 588 3049
mp 24341 24387 24388
mp 587 24389 3049
mp 24304 24336 24390
mp 24283 24298 24391
+ 1903 1
= 24393 24076
imp 24394 89
all 24395
imp 24396 89
= 24275 1903
imp 24398 89
all 24399
imp 24400 89
= 24289 11180
imp 24402 89
all 24403
imp 24404 89
+ 11180 1
= 24406 5
imp 24407 89
all 24408
imp 24409 89
imp 24410 24293
imp 24405 24411
+ 24255 1615
+ 24413 1
= 24414 17
imp 24415 89
all 24416
imp 24417 89
= 24414 5
imp 24419 89
all 24420
imp 24421 89
imp 113 24422
imp 24418 24423
all 24424
spec 130 24296 3049
spec 24425 591 24426
spec 24412 592 24427
* 583 173
+ 24429 1
= 24430 1903
imp 24431 89
all 24432
imp 24433 89
= 24275 24429
imp 24435 89
all 24436
imp 24437 89
* 849 303
= 24289 24439
imp 24440 89
all 24441
imp 24442 89
+ 24439 1
= 24444 5
imp 24445 89
all 24446
imp 24447 89
imp 24448 24293
imp 24443 24449
* 581 6
spec 24425 24451 24426
spec 24450 591 24452
= 24296 24451
= 24274 1
imp 24455 24293
spec 115 24296 3049
spec 24456 24451 24457
= 1 24429
mulS 581 5
law 24460
refl 24451
law 24462
subst 24459 24451 24296 24461 24463
mp 24454 24458 24464
mp 24438 24453 24465
= 24444 1586
imp 24467 89
all 24468
imp 24469 89
imp 13952 24470
imp 15726 24471
= 1616 1615
imp 24473 89
all 24474
imp 24475 89
+ 10173 1
= 24477 1760
imp 24478 89
all 24479
imp 24480 89
imp 113 24481
imp 24476 24482
all 24483
* 1551 17
+ 24485 1
= 24486 153
imp 24487 89
all 24488
imp 24489 89
imp 113 24490
imp 8402 24491
all 24492
all 24493
spec 162 581 3049
spec 24494 581 24495
spec 24484 6 24496
spec 24472 1 24497
mp 15722 24498 15760
mp 191 24499 3049
mp 24434 24466 24500
mp 24401 24428 24501
= 592 592
spec 24395 17 3049
mp 24503 24504 24160
intro 24505
mp 24397 24502 24506
mp 24279 24392 24507
mp 24235 24273 24508
= 592 589
= 24076 1
imp 24511 24248
spec 115 592 3049
spec 24512 589 24513
= 1 24067
refl 589
law 24516
subst 24515 589 384 3049 24517
subst 24511 384 589 24518 3049
mp 24510 24514 24519
mp 24231 24509 24520
mp 24225 24226 24521
intro 24522
mp 191 24523 15958
intro 24524
dne 24525
intro 24526
intro 24527
intro 24528
gen 24529
gen 24530
gen 24531
gen 24532
gen 24533
gen 24534
mp 602 24219 24535
intro 24536
imp 896 89
spec 215 1 3049
spec 214 5 24539
mp 209 24540 21393
imp 1070 126
spec 115 5 3049
spec 24542 1 24543
subst 896 1 5 3049 5110
mp 109 24544 24545
mp 113 3049 24546
intro 24547
mp 24538 24541 24548
intro 24549
gen 24550
gen 24551
mp 580 24537 24552
intro 24553
+ 5 337
= 24555 132
spec 7779 337 3049
* 5 448
+ 17 24558
= 24559 1
spec 7434 337 7435
subst 24560 338 132 24033 24561
mp 24556 24557 24562
intro 24563
mp 7781 3049 24564
intro 24565
gen 24566
mp 341 24028 24567
intro 24568
dne 24569
intro 24570
gen 24571
gen 24572
gen 24573
gen 24574
mp 577 24554 24575
intro 24576
s 20699
* 24578 1
* 23392 17
s 24580
= 24579 24581
imp 24582 89
all 24583
imp 24584 89
imp 1022 24585
all 24586
imp 24587 89
all 24588
imp 209 388
imp 249 24590
all 24591
* 6 532
s 24593
* 24594 1
* 21964 17
s 24596
= 24595 24597
imp 24598 89
all 24599
imp 24600 89
imp 443 24601
all 24602
imp 24603 89
all 24604
imp 24605 89
imp 24592 24606
imp 379 24607
spec 462 17 3049
spec 24608 5 24609
mp 513 24610 3049
mp 520 24611 3049
+ 23397 117
= 5 24613
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
imp 23891 24618
imp 24619 89
imp 719 23079
imp 703 24621
all 24622
all 24623
imp 24624 89
imp 24620 24625
imp 24626 89
imp 24627 89
all 24628
imp 24629 89
s 24030
* 447 384
+ 24632 17
* 24631 24633
+ 384 24634
= 24635 482
imp 24636 89
all 24637
imp 24638 89
imp 24639 89
imp 480 24640
imp 24641 89
* 23423 117
s 24643
* 23422 539
+ 24645 132
* 24644 24646
+ 539 24647
= 24648 541
imp 24649 89
all 24650
imp 24651 89
imp 24652 89
imp 538 24653
imp 24654 89
imp 548 24655
imp 531 24656
all 24657
all 24658
imp 24659 89
imp 24642 24660
imp 24661 89
s 328
* 322 132
+ 24664 5
* 24663 24665
+ 132 24666
spec 24628 24667 3049
= 25 447
imp 24669 89
all 24670
imp 24671 89
imp 126 22156
spec 180 5 3049
spec 24673 322 24674
= 133 447
imp 24676 89
all 24677
imp 24678 89
imp 19615 126
imp 8108 24680
spec 19563 117 19564
spec 24681 322 24682
mp 7748 24683 3049
+ 2669 1
= 24685 447
imp 24686 89
all 24687
imp 24688 89
= 133 2669
imp 24690 89
all 24691
imp 24692 89
* 51 384
= 7936 24694
imp 24695 89
all 24696
imp 24697 89
+ 24694 1
= 24699 5
imp 24700 89
all 24701
imp 24702 89
imp 24703 19615
imp 24698 24704
= 1622 17
imp 24706 89
all 24707
imp 24708 89
imp 113 20631
imp 24709 24710
all 24711
spec 130 117 3049
spec 24712 11211 24713
spec 24705 322 24714
= 117 11211
spec 21276 11211 21277
= 1 2669
spec 56 117 3049
refl 11211
law 24720
subst 24718 11211 117 24719 24721
mp 24716 24717 24722
mp 24693 24715 24723
= 24699 588
imp 24725 89
all 24726
imp 24727 89
imp 19615 24728
imp 15338 24729
= 236 583
imp 24731 89
all 24732
imp 24733 89
+ 11208 1
= 24735 1903
imp 24736 89
all 24737
imp 24738 89
imp 113 24739
imp 24734 24740
all 24741
= 24735 153
imp 24743 89
all 24744
imp 24745 89
imp 113 24746
imp 513 24747
all 24748
all 24749
spec 162 51 3049
spec 24750 173 24751
spec 24742 117 24752
spec 24730 117 24753
mp 15334 24754 15347
spec 97 117 3049
mp 9362 24755 24756
mp 24689 24724 24757
mp 24679 24684 24758
mp 24672 24675 24759
mp 480 3049 24760
* 1 24665
+ 24762 132
* 24763 323
+ 24764 5
= 24667 24765
spec 24637 24763 3049
s 490
* 24768 24633
+ 384 24769
* 1 24633
+ 24771 384
* 24772 448
+ 24773 17
= 24770 24774
s 23892
* 23391 532
+ 24777 5
* 24776 24778
+ 532 24779
* 1 24778
+ 24781 532
* 24782 23392
+ 24783 5
= 24780 24784
all 24785
s 23915
* 23422 17
+ 24788 5
* 24787 24789
+ 17 24790
* 1 24789
+ 24792 17
* 24793 23423
+ 24794 5
= 24791 24795
all 24796
all 24797
spec 475 322 3049
spec 24798 132 24799
spec 24786 5 24800
spec 24775 1 24801
mp 24766 24767 24802
intro 24803
mp 24639 24761 24804
intro 24805
mp 24642 3049 24806
= 23970 24647
imp 24808 89
all 24809
imp 24810 89
* 22482 1
= 24812 5
imp 24813 89
all 24814
imp 24815 89
+ 710 5
= 24817 22519
imp 24818 89
all 24819
imp 24820 89
imp 24821 89
imp 22518 24822
imp 24823 89
imp 24816 24824
imp 22526 24825
+ 24777 117
* 24581 24827
* 2704 1
= 24829 5
imp 24830 89
all 24831
imp 24832 89
+ 799 5
= 24834 2710
imp 24835 89
all 24836
imp 24837 89
imp 24838 89
imp 2708 24839
imp 24840 89
imp 24833 24841
imp 2717 24842
all 24843
= 174 23194
imp 24845 89
all 24846
imp 24847 89
+ 23199 17
= 1543 24849
imp 24850 89
all 24851
imp 24852 89
imp 24853 89
imp 24848 24854
imp 24855 89
* 23194 1
= 24857 5
imp 24858 89
all 24859
imp 24860 89
+ 1543 5
= 24862 24849
imp 24863 89
all 24864
imp 24865 89
imp 24866 89
imp 24848 24867
imp 24868 89
imp 24861 24869
imp 24856 24870
all 24871
all 24872
= 1506 482
imp 24874 89
all 24875
imp 24876 89
imp 24877 89
imp 480 24878
imp 24879 89
+ 1506 5
= 24881 482
imp 24882 89
all 24883
imp 24884 89
imp 24885 89
imp 480 24886
imp 24887 89
imp 494 24888
imp 24880 24889
all 24890
all 24891
all 24892
spec 508 532 3049
spec 24893 384 24894
spec 24873 5 24895
spec 24844 1 24896
spec 24826 24828 24897
mp 548 24898 3049
= 23970 24644
imp 24900 89
all 24901
imp 24902 89
* 849 539
s 24904
* 24905 132
s 24906
= 24812 24907
imp 24908 89
all 24909
imp 24910 89
* 24907 5
= 24812 24912
imp 24913 89
all 24914
imp 24915 89
imp 24911 24916
= 24829 17
imp 24918 89
all 24919
imp 24920 89
= 24829 69
imp 24922 89
all 24923
imp 24924 89
imp 24921 24925
all 24926
spec 269 24578 3049
spec 24927 24581 24928
spec 24917 24827 24929
* 6 539
s 24931
* 24932 1
= 24933 24907
imp 24934 89
all 24935
imp 24936 89
imp 18024 24937
spec 24938 5 3049
mp 531 24939 3049
mp 24903 24930 24940
mp 24811 24899 24941
intro 24942
intro 24943
gen 24944
gen 24945
mp 24659 24807 24946
intro 24947
mp 24662 24668 24948
intro 24949
mp 24630 3049 24950
intro 24951
gen 24952
mp 24589 24612 24953
intro 24954
dne 24955
intro 24956
intro 24957
intro 24958
gen 24959
gen 24960
gen 24961
gen 24962
mp 572 24577 24963
intro 24964
mp 480 3049 3049
intro 24966
intro 24967
mp 488 3049 24968
intro 24969
dne 24970
mp 480 3049 24971
mp 486 3049 3049
intro 24973
intro 24974
mp 488 3049 24975
intro 24976
dne 24977
= 19634 24613
imp 24979 89
all 24980
imp 24981 89
= 23892 17
imp 24983 89
all 24984
+ 23428 132
= 2250 24986
imp 24987 89
all 24988
imp 24989 89
* 8 23392
+ 24991 117
= 19634 24992
spec 24988 8 3049
* 18 23423
+ 24995 132
= 5445 24996
* 5 23392
+ 24998 117
subst 14619 532 24999 3049 14728
* 17 23423
+ 25001 132
+ 25002 1
= 25003 24996
* 23423 5
= 1 25005
refl 23892
law 25007
subst 25006 23892 17 3049 25008
subst 1082 17 23892 25009 4728
+ 25002 25005
= 25011 1
* 1 12075
+ 12592 117
+ 12076 25014
+ 5 25015
+ 12625 25016
+ 25013 25017
+ 1 25018
= 1 24996
= 24996 1
+ 12076 12592
+ 5 25022
+ 12625 25023
+ 25013 25024
+ 1 25025
+ 25026 117
+ 12097 11196
+ 17 25028
+ 12627 25029
+ 13356 25030
+ 5 25031
+ 25032 132
= 25033 1
+ 25025 117
+ 1 25035
+ 25031 132
+ 5 25037
= 25038 8
= 25037 1
+ 25024 117
+ 25013 25041
+ 25030 132
+ 13356 25043
+ 13356 1
= 25044 25045
= 25043 1
+ 25023 117
+ 12625 25048
+ 25029 132
+ 12627 25050
= 25051 16831
= 25050 1
+ 25022 117
+ 5 25054
+ 25028 132
+ 17 25056
= 25057 25
+ 25028 1
+ 12097 16916
= 25059 25060
+ 12234 5
+ 25062 1
+ 12234 8
= 25063 25064
all 25065
spec 23 12076 3049
spec 25066 12592 25067
spec 25061 117 25068
refl 25055
law 25070
subst 25058 25054 25015 25069 25071
+ 25029 1
+ 17 25059
= 25073 25074
= 164 7344
all 25076
spec 23 5 3049
spec 25077 25022 25078
spec 25075 117 25079
subst 25053 25055 25016 25072 25080
refl 25049
law 25082
subst 25052 25048 25016 25081 25083
+ 25030 1
+ 12627 25073
= 25085 25086
spec 16885 25023 16886
spec 25087 117 25088
subst 25047 25049 25017 25084 25089
refl 25042
law 25091
subst 25046 25041 25017 25090 25092
+ 25031 1
+ 13356 25085
= 25094 25095
+ 13362 5
+ 25097 1
+ 13362 8
= 25098 25099
all 25100
spec 23 25013 3049
spec 25101 25024 25102
spec 25096 117 25103
subst 25040 25042 25018 25093 25104
refl 25036
law 25106
subst 25039 25035 25018 25105 25107
+ 25032 1
+ 5 25094
= 25109 25110
spec 22 25025 7332
spec 25111 117 25112
subst 25034 25036 25019 25108 25113
= 24996 7043
= 24995 1
+ 12075 384
+ 51 25117
* 13 25118
+ 12067 532
+ 51 25120
* 7428 25121
= 25122 1
+ 25013 12625
+ 1 25124
+ 25125 25023
+ 13356 12627
+ 5 25127
+ 25128 25029
= 25129 1
+ 25124 25023
+ 1 25131
+ 25127 25029
+ 5 25133
= 25134 8
+ 25127 1
+ 13356 16831
= 25136 25137
spec 25101 12625 25102
spec 25138 25023 25139
refl 25132
law 25141
subst 25135 25131 25025 25140 25142
+ 25128 1
+ 5 25136
= 25144 25145
spec 22 25124 7332
spec 25146 25023 25147
subst 25130 25132 25026 25143 25148
* 1 25118
* 5 25118
+ 25150 25151
* 5 25121
* 17 25121
+ 25153 25154
= 25155 1
+ 25125 25151
+ 25128 25154
= 25158 25144
= 25154 1
* 5 25117
+ 10034 25161
* 17 51
* 17 25120
+ 25163 25164
= 25165 1
+ 5 25161
+ 17 25164
= 25168 25
+ 12067 1
* 17 25170
+ 12097 70
= 25171 25172
spec 13304 12075 13305
spec 25173 384 25174
refl 25167
law 25176
subst 25169 25161 25022 25175 25177
+ 1 25164
= 25165 25179
spec 53 5 3049
refl 25162
law 25182
subst 25180 10034 5 25181 25183
subst 25166 25167 25023 25178 25184
* 17 236
+ 25163 70
= 25186 25187
spec 13304 51 13305
spec 25188 25117 25189
subst 25160 25162 25023 25185 25190
refl 25157
law 25192
subst 25159 25151 25023 25191 25193
+ 1 25154
= 25155 25195
= 25153 1
* 1 25117
+ 52 25198
* 5 25120
+ 10034 25200
= 25201 1
+ 1 25198
+ 5 25200
= 25204 8
* 5 25170
+ 13356 59
= 25206 25207
spec 74 1 3049
spec 73 12075 25209
spec 25208 384 25210
refl 25203
law 25212
subst 25205 25198 25124 25211 25213
+ 1 25200
= 25201 25215
refl 25199
law 25217
subst 25216 52 1 10037 25218
subst 25202 25203 25125 25214 25219
* 5 236
+ 10034 59
= 25221 25222
spec 73 51 25209
spec 25223 25117 25224
subst 25197 25199 25125 25220 25225
refl 25152
law 25227
subst 25196 25150 25125 25226 25228
subst 25156 25157 25126 25194 25229
* 7428 1
+ 59 70
= 25231 25232
spec 80 1 3049
spec 79 5 25234
spec 25233 25118 25235
subst 25123 25152 25126 25230 25236
subst 25123 25126 25026 25149 25237
* 13 23392
* 7428 23423
= 25240 25231
= 23423 1
+ 25117 51
+ 25120 51
= 25244 1
+ 12075 10931
+ 12067 236
+ 51 25170
= 25247 25248
+ 12099 8
+ 12099 1
+ 5 25251
= 25250 25252
all 25253
spec 34 12075 3049
spec 25254 51 25255
spec 25249 384 25256
+ 12075 10960
+ 12067 10826
= 25259 25170
refl 25258
law 25261
subst 25260 10960 10931 10963 25262
+ 25120 1
+ 12067 1622
= 25264 25265
+ 12099 5
+ 25267 1
= 25268 25250
all 25269
spec 23 12075 3049
spec 25270 384 25271
spec 25266 51 25272
subst 25245 25258 25246 25263 25273
subst 25245 25246 25118 25257 25274
s 25117
= 1 25244
+ 25117 0
s 25278
+ 25120 0
s 25280
= 25281 198
add0 25117
law 25283
refl 25279
law 25285
subst 25282 25278 25117 25284 25286
addS 25117 0
law 25288
subst 25245 25279 25276 25287 25289
refl 25243
law 25291
subst 25277 25243 25276 25290 25292
= 23423 198
= 23422 1
+ 51 132
* 25296 384
* 10931 532
= 25298 1
+ 384 12075
spec 10961 12075 10962
+ 24694 12075
+ 2654 12067
+ 1 12067
= 25303 25304
spec 56 384 3049
refl 25302
law 25307
subst 25305 24694 384 25306 25308
= 13311 13313
spec 11285 132 11286
spec 25310 384 25311
subst 25299 25302 25300 25309 25312
subst 25299 25300 25117 25301 25313
= 23422 11250
= 583 1
+ 132 51
spec 13764 51 13765
= 1 10960
= 10960 1
s 9861
= 10967 198
add0 132
law 25323
refl 25321
law 25325
subst 25322 9861 132 25324 25326
addS 132 0
law 25328
subst 25320 25321 581 25327 25329
refl 25317
law 25331
subst 25319 25317 581 25330 25332
subst 25316 25317 25296 25318 25333
refl 23391
law 25335
subst 25315 581 25296 25334 25336
subst 25295 25297 25117 25314 25337
refl 23392
law 25339
subst 25294 23391 25117 25338 25340
subst 25242 25276 25243 25293 25341
subst 25242 25243 25118 25275 25342
refl 25239
law 25344
subst 25241 23392 25118 25343 25345
= 24995 23428
refl 24991
law 25348
subst 25347 8 13 7436 25349
subst 25116 25239 25119 25346 25350
subst 25116 25119 25026 25238 25351
refl 24992
law 25353
subst 25115 24991 25026 25352 25354
subst 25021 25027 25019 25114 25355
subst 25020 24992 25019 25356 25354
+ 25016 25125
+ 11196 132
+ 12097 25359
+ 17 25360
+ 25361 25128
= 25362 1
+ 12625 25015
+ 25013 25364
+ 1 25365
+ 5 25366
+ 12627 25360
+ 13356 25368
+ 5 25369
+ 17 25370
= 25371 1
+ 5 25365
+ 1 25373
+ 17 25369
+ 5 25375
= 25376 8
= 25375 1
+ 5 25364
+ 25013 25379
+ 17 25368
+ 13356 25381
= 25382 25045
+ 17 16831
+ 12627 25
= 25384 25385
spec 7442 12625 7443
spec 25386 25015 25387
refl 25380
law 25389
subst 25383 25379 25017 25388 25390
+ 17 25045
+ 13356 25
= 25392 25393
spec 7442 25013 7443
spec 25394 25364 25395
subst 25378 25380 25018 25391 25396
refl 25374
law 25398
subst 25377 25373 25018 25397 25399
spec 32 25365 7444
subst 25372 25374 25019 25400 25401
+ 25015 25125
+ 5 25403
+ 25360 25128
+ 17 25405
= 25406 25
= 25405 1
+ 12625 25014
+ 25013 25409
+ 1 25410
+ 12076 25411
+ 12627 25359
+ 13356 25413
+ 5 25414
+ 12097 25415
= 25416 1
+ 12076 25410
+ 1 25418
+ 12097 25414
+ 5 25420
= 25421 8
= 25420 1
+ 12076 25409
+ 25013 25424
+ 12097 25413
+ 13356 25426
= 25427 25045
+ 12097 16831
+ 12097 1
+ 12627 25430
= 25429 25431
+ 12234 1
+ 5 25433
= 25064 25434
all 25435
spec 34 12076 3049
spec 25436 12625 25437
spec 25432 25014 25438
refl 25425
law 25440
subst 25428 25424 25364 25439 25441
+ 12097 25045
+ 13356 25430
= 25443 25444
spec 25436 25013 25437
spec 25445 25409 25446
subst 25423 25425 25365 25442 25447
refl 25419
law 25449
subst 25422 25418 25365 25448 25450
+ 12097 8
+ 5 25430
= 25452 25453
spec 25436 1 25437
spec 25454 25410 25455
subst 25417 25419 25366 25451 25456
+ 25014 25125
+ 12076 25458
+ 25359 25128
+ 12097 25460
= 25461 25430
= 25460 1
+ 25013 16829
+ 1 25464
+ 12592 25465
+ 13356 16869
+ 5 25467
+ 11196 25468
= 25469 1
+ 12592 25464
+ 1 25471
+ 11196 25467
+ 5 25473
= 25474 8
= 25473 1
+ 12592 16829
+ 25013 25477
+ 11196 16869
+ 13356 25479
= 25480 25045
+ 11196 16831
+ 12627 16916
= 25482 25483
+ 5 11331
= 16927 25485
all 25486
spec 34 12592 3049
spec 25487 12625 25488
spec 25484 117 25489
refl 25478
law 25491
subst 25481 25477 25409 25490 25492
+ 11196 25045
+ 13356 16916
= 25494 25495
spec 25487 25013 25488
spec 25496 16829 25497
subst 25476 25478 25410 25493 25498
refl 25472
law 25500
subst 25475 25471 25410 25499 25501
+ 11196 8
+ 5 16916
= 25503 25504
spec 25487 1 25488
spec 25505 25464 25506
subst 25470 25472 25411 25502 25507
+ 117 25125
+ 12592 25509
+ 132 25128
+ 11196 25511
= 25512 16916
= 25511 1
+ 117 25124
+ 1 25515
+ 132 25127
+ 5 25517
= 25518 8
= 25517 1
+ 25013 16837
+ 13356 16839
= 25522 25045
refl 25521
law 25524
subst 25523 16837 16829 16844 25525
+ 132 25045
+ 13356 133
= 25527 25528
+ 384 8
+ 5 7936
= 25530 25531
all 25532
spec 34 117 3049
spec 25533 25013 25534
spec 25529 12625 25535
subst 25520 25521 25464 25526 25536
refl 25516
law 25538
subst 25519 25515 25464 25537 25539
spec 25533 1 25534
spec 7348 25124 25541
subst 25514 25516 25465 25540 25542
refl 25510
law 25544
subst 25513 25509 25465 25543 25545
+ 25359 1
+ 11196 133
= 25547 25548
spec 16929 117 16930
spec 25549 25125 25550
subst 25463 25510 25466 25546 25551
subst 25463 25466 25411 25508 25552
refl 25459
law 25554
subst 25462 25458 25411 25553 25555
+ 25360 1
+ 12097 25547
= 25557 25558
spec 25066 25014 25067
spec 25559 25125 25560
subst 25408 25459 25412 25556 25561
subst 25408 25412 25366 25457 25562
refl 25404
law 25564
subst 25407 25403 25366 25563 25565
+ 25361 1
+ 17 25557
= 25567 25568
spec 25077 25015 25078
spec 25569 25125 25570
subst 25363 25404 25367 25566 25571
subst 25363 25367 25019 25402 25572
+ 25016 23892
+ 25361 25005
= 25575 25567
= 25005 1
* 25118 1
* 25121 5
= 25579 1
* 25117 1
+ 55 25581
* 25120 5
+ 739 25583
= 25584 1
+ 1 25581
+ 5 25583
= 25587 8
= 25583 1
* 12075 1
+ 25590 1153
* 12067 5
+ 25592 1308
= 25593 1
+ 25013 1153
+ 13356 1308
= 25596 25045
refl 25595
law 25598
subst 25597 1153 12625 12638 25599
= 25593 13320
= 25592 1
* 132 12625
* 384 12627
= 25604 1
* 12674 384
* 12592 1
* 5 1153
= 25607 25608
spec 85 132 12631
spec 25609 384 25610
* 980 384
* 1150 532
= 25613 11250
= 1153 12625
spec 66 132 3049
spec 25615 1 25616
refl 25612
law 25618
subst 25614 980 12674 25617 25619
= 1 25613
spec 13022 1 13023
spec 12560 384 25622
subst 25621 25612 25603 25623 25619
subst 25605 25612 25606 25620 25624
subst 25605 25606 25013 25611 25625
* 132 1153
* 384 1308
= 25628 1153
refl 25627
law 25630
subst 25629 1153 12625 12638 25631
spec 13529 1 13530
subst 25602 25627 25603 25632 25633
subst 25602 25603 25013 25626 25634
refl 25591
law 25636
subst 25601 25590 25013 25635 25637
subst 25594 25595 25124 25600 25638
* 25120 1
+ 13527 1310
= 25640 25641
* 25267 1
+ 13553 59
= 25643 25644
all 25645
spec 80 12075 3049
spec 25646 384 25647
spec 25642 1 25648
subst 25589 25591 25124 25639 25649
refl 25586
law 25651
subst 25588 25581 25124 25650 25652
+ 1 25583
= 25584 25654
refl 25582
law 25656
subst 25655 55 1 13322 25657
subst 25585 25586 25125 25653 25658
* 25121 1
+ 55 25640
= 25660 25661
spec 11285 25117 11286
spec 25662 1 25663
subst 25580 25582 25125 25659 25664
= 25005 64
subst 25666 23392 25118 25343 25008
subst 25577 25578 25125 25665 25667
refl 25574
law 25669
subst 25576 23892 25125 25668 25670
+ 1 25005
= 25011 25672
= 25002 1
= 25002 7043
= 25001 1
= 25001 70
refl 24998
law 25678
subst 25677 23392 25118 25343 25679
subst 25676 25151 25023 25191 25680
refl 24999
law 25682
subst 25675 24998 25023 25681 25683
subst 25674 25048 25016 25081 25684
+ 24999 23892
refl 25686
law 25687
subst 25673 24999 25016 25685 25688
subst 25012 25574 25358 25671 25689
subst 25012 25358 25019 25573 25690
subst 25012 25019 24992 25357 25691
subst 25004 23892 17 25010 25692
subst 24997 24999 532 25000 25693
mp 24993 24994 25694
intro 25695
mp 24990 3049 25696
intro 25697
gen 25698
mp 24985 3049 25699
intro 25700
dne 25701
mp 24982 3049 25702
intro 25703
gen 25704
mp 485 24978 25705
intro 25706
dne 25707
mp 499 24972 25708
intro 25709
intro 25710
intro 25711
gen 25712
gen 25713
gen 25714
gen 25715
gen 25716
mp 509 24965 25717
intro 25718
* 686 1055
+ 117 25720
= 25721 1
* 1 12833
* 117 117
* 17 25724
* 1 25725
+ 17 12833
+ 5 25727
+ 25726 25728
+ 25723 25729
+ 12063 25730
+ 64 25731
* 5 1055
+ 25733 117
* 25734 581
+ 25735 17
= 1 25736
= 25736 1
+ 25726 25727
+ 25723 25739
+ 12063 25740
+ 64 25741
+ 25742 5
* 117 132
* 5 25744
* 132 132
* 117 25746
* 5 25747
+ 117 25744
+ 25748 25749
+ 25745 25750
+ 12110 25751
+ 12770 25752
+ 25753 17
= 25754 1
+ 25741 5
+ 64 25756
+ 25752 17
+ 12770 25758
= 25759 12857
= 25758 1
+ 25740 5
+ 12063 25762
+ 25751 17
+ 12110 25764
= 25765 12139
= 25764 1
+ 25739 5
+ 25723 25768
+ 25750 17
+ 25745 25770
+ 25745 1
= 25771 25772
= 25770 1
+ 25727 5
+ 25726 25775
+ 25749 17
+ 25748 25777
+ 25748 1
= 25778 25779
= 25777 1
+ 5 12833
+ 17 25782
+ 117 25
+ 17 118
= 25784 25785
spec 7349 5 7350
spec 25786 12833 25787
+ 17 12834
+ 25744 17
+ 117 25790
= 25791 118
+ 25744 1
+ 1 25744
= 25793 25794
spec 15 12833 3049
spec 25795 5 25796
refl 25789
law 25798
subst 25792 12834 25782 25797 25799
+ 25749 1
+ 117 25793
= 25801 25802
spec 11359 12833 11360
spec 25803 5 25804
subst 25781 25789 25783 25800 25805
subst 25781 25783 25728 25788 25806
refl 25776
law 25808
subst 25780 25775 25728 25807 25809
+ 25750 1
+ 25748 25801
= 25811 25812
* 384 384
* 132 25814
* 17 25815
+ 25816 5
+ 25817 1
+ 25816 8
= 25818 25819
all 25820
spec 23 25726 3049
spec 25821 25727 25822
spec 25813 5 25823
subst 25774 25776 25729 25810 25824
refl 25769
law 25826
subst 25773 25768 25729 25825 25827
+ 25751 1
+ 25745 25811
= 25829 25830
* 17 12075
+ 25832 5
+ 25833 1
+ 25832 8
= 25834 25835
all 25836
spec 23 25723 3049
spec 25837 25739 25838
spec 25831 5 25839
subst 25767 25769 25730 25828 25840
refl 25763
law 25842
subst 25766 25762 25730 25841 25843
+ 25752 1
+ 12110 25829
= 25845 25846
spec 12515 25740 12516
spec 25847 5 25848
subst 25761 25763 25731 25844 25849
refl 25757
law 25851
subst 25760 25756 25731 25850 25852
+ 25753 1
+ 12770 25845
= 25854 25855
spec 13784 25741 13785
spec 25856 5 25857
subst 25755 25757 25732 25853 25858
= 25736 42
= 25735 1
+ 25723 17
+ 64 25862
+ 51 117
* 25863 25864
+ 25745 117
+ 12770 25866
* 25867 25296
= 25868 1
+ 64 12063
+ 25870 25740
+ 12770 12110
+ 25872 1
+ 12770 12139
= 25873 25874
spec 13784 12063 13785
spec 25875 25740 25876
* 64 25864
* 25862 25864
+ 25878 25879
* 12770 25296
* 25866 25296
+ 25881 25882
= 25883 1
+ 25870 25879
+ 25872 25882
= 25886 25873
= 25882 1
+ 25723 25726
+ 25889 25727
+ 25745 25748
+ 25891 1
+ 25745 25779
= 25892 25893
spec 25837 25726 25838
spec 25894 25727 25895
* 25723 25864
* 17 25864
+ 25897 25898
* 25745 25296
* 117 25296
+ 25900 25901
= 25902 1
+ 25889 25898
+ 25891 25901
= 25905 25892
= 25901 1
+ 25163 12833
* 117 51
+ 25909 25744
= 25910 25794
spec 53 17 3049
refl 25908
law 25913
subst 25911 25163 17 25912 25914
* 117 236
+ 25909 258
= 25916 25917
* 132 8
+ 978 980
= 25919 25920
all 25921
spec 74 17 3049
spec 25922 51 25923
spec 25918 117 25924
subst 25907 25908 25727 25915 25925
refl 25904
law 25927
subst 25906 25898 25727 25926 25928
+ 1 25901
= 25902 25930
= 25900 1
* 25723 51
* 25723 117
+ 25933 25934
* 25745 51
* 25745 132
+ 25936 25937
= 25938 1
+ 25723 25934
+ 25745 25937
= 25941 25772
= 25937 1
* 12833 117
* 1 25944
* 25744 132
* 5 25946
= 25947 59
* 25744 1
* 117 980
= 25949 25950
* 978 1
* 132 59
= 25952 25953
all 25954
spec 86 17 3049
spec 25955 117 25956
spec 25951 117 25957
refl 25945
law 25959
subst 25948 25944 25725 25958 25960
* 25745 1
* 5 25949
= 25962 25963
spec 85 12833 12631
spec 25964 117 25965
subst 25943 25945 25726 25961 25966
refl 25940
law 25968
subst 25942 25934 25726 25967 25969
+ 1 25937
= 25938 25971
spec 53 25723 3049
refl 25935
law 25974
subst 25972 25933 25723 25973 25975
subst 25939 25940 25889 25970 25976
* 25745 236
+ 25936 25962
= 25978 25979
* 25832 8
* 25832 5
* 25832 1
+ 25982 25983
= 25981 25984
all 25985
spec 74 25723 3049
spec 25986 51 25987
spec 25980 117 25988
subst 25932 25935 25889 25977 25989
refl 25899
law 25991
subst 25931 25897 25889 25990 25992
subst 25903 25904 25890 25929 25993
* 25866 1
+ 25962 258
= 25995 25996
* 25833 1
+ 25983 59
= 25998 25999
all 26000
spec 80 25723 3049
spec 26001 17 26002
spec 25997 25864 26003
subst 25888 25899 25890 25994 26004
subst 25888 25890 25740 25896 26005
refl 25885
law 26007
subst 25887 25879 25740 26006 26008
+ 1 25882
= 25883 26010
= 25881 1
* 64 51
+ 26013 12776
* 12770 51
+ 26015 12779
= 26016 1
+ 64 12776
+ 12770 12779
= 26019 12857
refl 26018
law 26021
subst 26020 12776 12063 12825 26022
+ 1 12779
= 26016 26024
spec 53 64 3049
refl 26014
law 26027
subst 26025 26013 64 26026 26028
subst 26017 26018 25870 26023 26029
* 12770 236
+ 26015 12821
= 26031 26032
spec 13744 51 13745
spec 26033 117 26034
subst 26012 26014 25870 26030 26035
refl 25880
law 26037
subst 26011 25878 25870 26036 26038
subst 25884 25885 25871 26009 26039
* 25867 1
+ 12821 25995
= 26041 26042
spec 12839 25862 12840
spec 26043 25864 26044
subst 25869 25880 25871 26040 26045
subst 25869 25871 25742 25877 26046
* 25863 303
* 25867 581
= 26049 26041
= 581 1
+ 117 51
spec 16842 51 16843
= 1 25317
= 25317 1
s 9780
= 25321 198
refl 26056
law 26058
subst 26057 9780 117 18893 26059
addS 117 0
law 26061
subst 26055 26056 303 26060 26062
refl 26052
law 26064
subst 26054 26052 303 26063 26065
subst 26051 26052 25864 26053 26066
refl 26048
law 26068
subst 26050 303 25864 26067 26069
* 1 581
= 25735 26071
= 25734 1
+ 64 25723
+ 26074 17
+ 12770 25745
+ 26076 1
+ 12770 25772
= 26077 26078
spec 13784 25723 13785
spec 26079 17 26080
= 25734 5445
= 25733 1
* 1 25782
* 5 25
+ 12770 59
= 26085 26086
spec 73 5 25209
spec 26087 12833 26088
= 25733 59
= 1055 1
= 1055 42
spec 21107 17 21108
refl 465
law 26094
subst 26092 368 12833 26093 26095
subst 26091 12834 25782 25797 26096
refl 468
law 26098
subst 26090 465 25782 26097 26099
subst 26083 26084 26074 26089 26100
refl 469
law 26102
subst 26082 468 26074 26101 26103
subst 26073 26075 25863 26081 26104
refl 470
law 26106
subst 26072 469 25863 26105 26107
subst 25861 26048 25865 26070 26108
subst 25861 25865 25742 26047 26109
refl 471
law 26111
subst 25860 470 25742 26110 26112
subst 25738 25743 25732 25859 26113
subst 25737 471 25732 26114 26112
+ 25726 25782
+ 25723 26116
+ 12063 26117
+ 64 26118
+ 17 26119
+ 17 25744
+ 25748 26121
+ 25745 26122
+ 12110 26123
+ 12770 26124
+ 117 26125
= 26126 1
+ 17 26118
+ 64 26128
+ 117 26124
+ 12770 26130
= 26131 12857
= 26130 1
+ 17 26117
+ 12063 26134
+ 117 26123
+ 12110 26136
= 26137 12139
= 26136 1
+ 17 26116
+ 25723 26140
+ 117 26122
+ 25745 26142
= 26143 25772
= 26142 1
+ 25726 25783
+ 117 26121
+ 25748 26147
= 26148 25779
refl 26146
law 26150
subst 26149 25783 25728 25788 26151
+ 117 25779
+ 25748 118
= 26153 26154
spec 7349 25726 7350
spec 26155 25782 26156
subst 26145 26146 25729 26152 26157
refl 26141
law 26159
subst 26144 26140 25729 26158 26160
+ 117 25772
+ 25745 118
= 26162 26163
spec 7349 25723 7350
spec 26164 26116 26165
subst 26139 26141 25730 26161 26166
refl 26135
law 26168
subst 26138 26134 25730 26167 26169
+ 117 12139
+ 12110 118
= 26171 26172
spec 7349 12063 7350
spec 26173 26117 26174
subst 26133 26135 25731 26170 26175
refl 26129
law 26177
subst 26132 26128 25731 26176 26178
+ 117 12857
+ 12770 118
= 26180 26181
spec 7349 64 7350
spec 26182 26118 26183
subst 26127 26129 25732 26179 26184
= 25721 118
= 25720 1
+ 1 11305
+ 51 26188
* 26189 25782
+ 5 12073
+ 51 26191
* 26192 26121
= 26193 1
+ 12063 25889
+ 64 26195
+ 25782 26196
+ 12110 25891
+ 12770 26198
+ 26121 26199
= 26200 1
+ 25726 12833
+ 25723 26202
+ 12063 26203
+ 64 26204
+ 5 26205
+ 25748 25744
+ 25745 26207
+ 12110 26208
+ 12770 26209
+ 17 26210
= 26211 1
+ 5 26204
+ 64 26213
+ 17 26209
+ 12770 26215
= 26216 12857
= 26215 1
+ 5 26203
+ 12063 26219
+ 17 26208
+ 12110 26221
= 26222 12139
= 26221 1
+ 5 26202
+ 25723 26225
+ 17 26207
+ 25745 26227
= 26228 25772
+ 17 25779
+ 25748 25
= 26230 26231
spec 7442 25726 7443
spec 26232 12833 26233
refl 26226
law 26235
subst 26229 26225 26116 26234 26236
+ 17 25772
+ 25745 25
= 26238 26239
spec 7442 25723 7443
spec 26240 26202 26241
subst 26224 26226 26117 26237 26242
refl 26220
law 26244
subst 26223 26219 26117 26243 26245
+ 17 12139
+ 12110 25
= 26247 26248
spec 7442 12063 7443
spec 26249 26203 26250
subst 26218 26220 26118 26246 26251
refl 26214
law 26253
subst 26217 26213 26118 26252 26254
+ 17 12857
+ 12770 25
= 26256 26257
spec 7442 64 7443
spec 26258 26204 26259
subst 26212 26214 26119 26255 26260
+ 12833 26196
+ 5 26262
+ 25744 26199
+ 17 26264
= 26265 25
= 26264 1
+ 12833 26195
+ 64 26268
+ 25744 26198
+ 12770 26270
= 26271 12857
= 26270 1
+ 12833 25889
+ 12063 26274
+ 25744 25891
+ 12110 26276
= 26277 12139
= 26276 1
+ 12833 25726
+ 25723 26280
+ 25744 25748
+ 25745 26282
= 26283 25772
spec 25795 25726 25796
refl 26281
law 26286
subst 26284 26280 26202 26285 26287
+ 25744 25772
+ 25745 25793
= 26289 26290
+ 12075 8
+ 12075 1
+ 5 26293
= 26292 26294
all 26295
spec 34 12833 3049
spec 26296 25723 26297
spec 26291 25726 26298
subst 26279 26281 26203 26288 26299
refl 26275
law 26301
subst 26278 26274 26203 26300 26302
+ 25744 12139
+ 12110 25793
= 26304 26305
spec 26296 12063 26297
spec 26306 25889 26307
subst 26273 26275 26204 26303 26308
refl 26269
law 26310
subst 26272 26268 26204 26309 26311
+ 25744 12857
+ 12770 25793
= 26313 26314
spec 26296 64 26297
spec 26315 26195 26316
subst 26267 26269 26205 26312 26317
refl 26263
law 26319
subst 26266 26262 26205 26318 26320
+ 26121 1
+ 17 25793
= 26322 26323
spec 25077 12833 25078
spec 26324 26196 26325
subst 26201 26263 26206 26321 26326
subst 26201 26206 26119 26261 26327
* 51 25782
* 26188 25782
+ 26329 26330
* 51 26121
* 26191 26121
+ 26332 26333
= 26334 1
+ 25782 26330
+ 26121 26333
= 26337 26322
= 26333 1
+ 12063 25726
+ 26074 26340
+ 12110 25748
+ 26076 26342
= 26343 1
+ 25723 26340
+ 64 26345
+ 25745 26342
+ 12770 26347
= 26348 12857
+ 25745 12139
+ 12110 25772
= 26350 26351
+ 25832 1
+ 5 26353
= 25835 26354
all 26355
spec 34 25723 3049
spec 26356 12063 26357
spec 26352 25726 26358
refl 26346
law 26360
subst 26349 26345 26195 26359 26361
spec 26079 26340 26080
subst 26344 26346 26196 26362 26363
* 11305 25782
+ 26084 26365
* 5 26121
* 12073 26121
+ 26367 26368
= 26369 1
+ 26074 26365
+ 26076 26368
= 26372 26077
= 26368 1
* 11305 5
* 11305 12833
+ 26375 26376
* 12073 17
* 12073 25744
+ 26378 26379
= 26380 1
+ 12063 26376
+ 12110 26379
= 26383 12139
= 26379 1
* 117 12833
* 1 26386
* 132 25744
* 5 26388
= 26389 59
= 26388 1
* 368 117
* 1054 132
= 26393 12674
refl 26392
law 26395
subst 26394 368 12833 26093 26396
= 1 26393
* 1054 1
* 132 258
= 26399 26400
spec 12561 17 12562
spec 26401 117 26402
subst 26398 26392 26386 26403 26396
subst 26391 26392 25944 26397 26404
subst 26391 25944 25725 25958 26405
refl 26387
law 26407
subst 26390 26386 25725 26406 26408
* 12073 1
* 5 980
= 26410 26411
spec 85 117 12631
spec 26412 12833 26413
subst 26385 26387 25726 26409 26414
refl 26382
law 26416
subst 26384 26376 25726 26415 26417
+ 1 26379
= 26380 26419
= 26378 1
* 1 153
* 5 151
= 26423 59
spec 21107 5 21108
refl 26422
law 26426
subst 26424 153 12062 26425 26427
spec 26412 5 26413
subst 26421 26422 12063 26428 26429
refl 26377
law 26431
subst 26420 26375 12063 26430 26432
subst 26381 26382 26340 26418 26433
* 12073 25
+ 26378 26410
= 26435 26436
* 11195 8
* 11195 5
* 11195 1
+ 26439 26440
= 26438 26441
all 26442
spec 74 11305 3049
spec 26443 5 26444
spec 26437 12833 26445
subst 26374 26377 26340 26434 26446
refl 26371
law 26448
subst 26373 26365 26340 26447 26449
+ 1 26368
= 26369 26451
refl 26366
law 26453
subst 26452 26084 26074 26089 26454
subst 26370 26371 26341 26450 26455
* 26191 1
+ 59 26410
= 26457 26458
spec 79 11305 25234
spec 26459 25782 26460
subst 26339 26366 26341 26456 26461
subst 26339 26341 26196 26364 26462
refl 26336
law 26464
subst 26338 26330 26196 26463 26465
+ 1 26333
= 26334 26467
= 26332 1
* 51 12833
+ 739 26470
* 51 25744
+ 11208 26472
= 26473 1
+ 5 26470
+ 17 26472
= 26476 25
spec 56 12833 3049
refl 26475
law 26479
subst 26477 26470 12833 26478 26480
+ 1 26472
= 26473 26482
refl 26471
law 26484
subst 26483 739 5 12928 26485
subst 26474 26475 25782 26481 26486
* 51 25
+ 11208 55
= 26488 26489
spec 12751 5 12752
spec 26490 12833 26491
subst 26469 26471 25782 26487 26492
refl 26331
law 26494
subst 26468 26329 25782 26493 26495
subst 26335 26336 26197 26466 26496
* 26192 1
+ 55 26457
= 26498 26499
spec 11285 26188 11286
spec 26500 25782 26501
subst 26194 26331 26197 26497 26502
subst 26194 26197 26119 26328 26503
* 26189 465
* 26192 1055
= 26506 26498
refl 26505
law 26508
subst 26507 465 25782 26097 26509
* 1 1055
= 25720 26511
= 686 1
+ 26188 51
+ 26191 51
= 26515 1
+ 51 11305
+ 1 26517
+ 5 236
= 26519 10858
spec 34 1 3049
spec 33 51 26521
spec 26520 11305 26522
+ 11305 51
+ 1 26524
+ 12073 51
+ 5 26526
= 26527 8
+ 12073 1
+ 1 12073
= 26529 26530
spec 15 11305 3049
spec 26531 51 26532
refl 26525
law 26534
subst 26528 26524 26517 26533 26535
+ 26191 1
+ 5 26529
= 26537 26538
spec 22 11305 7332
spec 26539 51 26540
subst 26516 26525 26518 26536 26541
subst 26516 26518 26189 26523 26542
s 26188
= 1 26515
+ 26188 0
s 26546
+ 26191 0
s 26548
= 26549 198
add0 26188
law 26551
refl 26547
law 26553
subst 26550 26546 26188 26552 26554
addS 26188 0
law 26556
subst 26516 26547 26544 26555 26557
refl 26514
law 26559
subst 26545 26514 26544 26558 26560
= 686 198
= 588 1
* 25864 1
* 25296 5
= 26565 1
+ 55 258
+ 739 978
= 26568 1
+ 1 258
+ 5 978
= 26571 8
refl 26570
law 26573
subst 26572 258 11305 21109 26574
+ 1 978
= 26568 26576
refl 26567
law 26578
subst 26577 55 1 13322 26579
subst 26569 26570 26188 26575 26580
* 25296 1
+ 55 980
= 26582 26583
spec 11285 117 11286
spec 26584 1 26585
subst 26566 26567 26188 26581 26586
= 588 64
refl 308
law 26589
subst 26588 303 25864 26067 26590
subst 26563 26564 26188 26587 26591
refl 464
law 26593
subst 26562 308 26188 26592 26594
subst 26513 26544 26514 26561 26595
subst 26513 26514 26189 26543 26596
refl 466
law 26598
subst 26512 464 26189 26597 26599
subst 26187 26505 26190 26510 26600
subst 26187 26190 26119 26504 26601
refl 467
law 26603
subst 26186 466 26119 26602 26604
subst 25722 26120 25732 26185 26605
subst 25722 25732 471 26115 26606
gen 26607
gen 26608
gen 26609
gen 26610
mp 476 25719 26611
intro 26612
imp 443 24585
all 26614
imp 26615 89
all 26616
imp 26617 89
imp 209 26618
all 26619
spec 26619 1 3049
spec 97 1 3049
mp 97 26621 26622
intro 26623
imp 307 24585
all 26625
imp 26626 89
all 26627
imp 26628 89
imp 399 26629
imp 26619 26630
all 26631
imp 1748 454
all 26633
imp 26634 89
all 26635
imp 26636 89
imp 102 26637
ind 26619
s 20644
* 26640 1
* 323 0
s 26642
= 26641 26643
imp 26644 89
all 26645
imp 26646 89
imp 1748 26647
all 26648
spec 26635 0 3049
spec 186 1 3049
imp 102 191
imp 757 26652
spec 19481 0 19482
spec 26653 1 26654
mp 1748 26655 3049
mp 102 26656 7656
mp 185 26651 26657
intro 26658
dne 26659
intro 26660
gen 26661
mp 26649 26650 26662
intro 26663
intro 26664
mp 26638 26639 26665
spec 23851 5 23852
mp 107 26667 23854
mp 399 26668 3049
mp 209 3049 26669
* 23423 17
s 26671
= 24595 26672
imp 26673 89
all 26674
imp 26675 89
imp 9566 26676
all 26677
imp 26678 89
all 26679
imp 26680 89
* 404 5
= 26682 24776
imp 26683 89
all 26684
imp 26685 89
imp 26686 89
all 26687
* 534 5
= 26689 24787
imp 26690 89
all 26691
imp 26692 89
imp 26693 89
all 26694
imp 26695 89
imp 1022 26696
imp 9362 26697
imp 23421 26698
imp 1282 26699
imp 20635 23467
imp 249 26701
all 26702
* 705 5
s 24812
= 26704 26705
imp 26706 89
all 26707
imp 26708 89
imp 26709 89
all 26710
imp 26711 89
imp 399 26712
imp 7781 26713
imp 26703 26714
imp 18007 26715
all 26716
= 59 710
imp 26718 89
all 26719
imp 26720 89
imp 383 26721
imp 249 26722
all 26723
* 794 5
* 22599 1
s 26726
= 26725 26727
imp 26728 89
all 26729
imp 26730 89
imp 26731 89
all 26732
imp 26733 89
imp 399 26734
imp 395 26735
imp 26724 26736
imp 18059 26737
all 26738
all 26739
spec 420 117 3049
spec 26740 17 26741
spec 26717 17 26742
spec 26700 5 26743
mp 379 26744 3049
mp 391 26745 3049
mp 9306 26746 19648
mp 816 26747 3049
* 24905 17
s 26749
= 24933 26750
imp 26751 89
all 26752
imp 26753 89
imp 20941 26754
all 26755
imp 26756 89
all 26757
imp 26758 89
= 7 849
imp 26760 89
all 26761
imp 26762 89
* 23660 1
* 23691 17
s 26765
= 26764 26766
imp 26767 89
all 26768
imp 26769 89
imp 26763 26770
all 26771
imp 26772 89
all 26773
imp 26774 89
* 132 26750
+ 26776 17
* 24905 26777
s 26778
= 24933 26779
imp 26780 89
all 26781
imp 26782 89
imp 20941 26783
all 26784
* 17 24776
+ 26786 1
spec 26773 26787 3049
* 794 1
= 26789 5
imp 26790 89
all 26791
imp 26792 89
s 25005
* 24644 26794
* 117 26794
+ 26796 5
* 23423 26797
s 26798
= 1 26779
* 24905 1
s 26801
* 132 26802
+ 26803 1
* 24905 26804
s 26805
* 24907 26802
= 26806 26807
* 23691 1
s 26809
* 5 26810
+ 26811 1
* 23691 26812
s 26813
* 23691 5
s 26815
* 26816 26810
= 26814 26817
all 26818
spec 431 23423 3049
spec 26819 117 26820
spec 26808 5 26821
refl 26799
law 26823
subst 26800 26799 26795 26822 26824
imp 8096 89
* 24907 26750
= 24933 26827
imp 26828 89
all 26829
imp 26830 89
* 23691 384
s 26832
= 26789 26833
imp 26834 89
all 26835
imp 26836 89
* 26833 5
= 26789 26838
imp 26839 89
all 26840
imp 26841 89
imp 26837 26842
= 24857 17
imp 26844 89
all 26845
imp 26846 89
= 24857 69
imp 26848 89
all 26849
imp 26850 89
imp 26847 26851
all 26852
* 198 532
s 26854
spec 269 26855 3049
spec 26853 24644 26856
spec 26843 26794 26857
= 26764 26833
imp 26859 89
all 26860
imp 26861 89
imp 18024 26862
spec 26863 1 3049
spec 214 132 24539
spec 271 132 21557
mp 20941 26866 3049
mp 8708 26865 26867
mp 26826 26868 3049
mp 1063 26864 26869
mp 24937 26858 26870
mp 26831 3049 26871
intro 26872
* 23691 117
s 26874
* 26833 26875
= 26764 26876
imp 26877 89
all 26878
imp 26879 89
subst 896 1 132 3049 5110
* 849 710
s 26882
* 26883 1
= 26884 5
imp 26885 89
all 26886
imp 26887 89
* 26794 24644
= 1 26827
* 24907 1
* 1 24907
= 26891 26892
spec 66 24644 3049
spec 26893 26794 26894
refl 26795
law 26896
subst 26890 26795 26889 26895 26897
* 22569 1
= 26899 26750
imp 26900 89
all 26901
imp 26902 89
= 26884 26875
imp 26904 89
all 26905
imp 26906 89
* 26875 5
= 26884 26908
imp 26909 89
all 26910
imp 26911 89
imp 26907 26912
* 1615 799
s 26914
* 26915 1
= 26916 17
imp 26917 89
all 26918
imp 26919 89
= 26916 69
imp 26921 89
all 26922
imp 26923 89
imp 26920 26924
all 26925
spec 269 22540 3049
spec 26926 26794 26927
spec 26913 24644 26928
* 22540 17
= 26930 26794
spec 26901 17 3049
mp 26931 26932 3049
intro 26933
mp 26903 26929 26934
subst 26888 26889 26795 26898 26935
subst 26880 132 1 26881 26936
mp 26831 3049 26937
intro 26938
mp 26826 26873 26939
intro 26940
dne 26941
subst 26793 26795 26799 26825 26942
intro 26943
gen 26944
mp 26785 26788 26945
intro 26946
mp 26775 3049 26947
intro 26948
gen 26949
mp 26685 3049 26950
intro 26951
dne 26952
mp 26759 3049 26953
intro 26954
gen 26955
mp 26688 26748 26956
intro 26957
dne 26958
mp 26681 3049 26959
intro 26960
gen 26961
mp 26617 26670 26962
intro 26963
dne 26964
intro 26965
intro 26966
gen 26967
mp 26632 26666 26968
mp 26620 26624 26969
intro 26970
intro 26971
gen 26972
gen 26973
mp 463 26613 26974
intro 26975
s 153
* 17 26977
+ 26978 5
* 117 26979
s 26980
= 26981 1
* 17 17
* 5 26983
* 1 26984
+ 12868 12770
+ 26985 26986
+ 51 26987
s 368
* 26989 26977
= 1 26990
= 26990 1
+ 51 12770
+ 51 12868
* 26993 26994
+ 51 12833
+ 51 12062
* 26996 26997
= 26998 1
+ 26985 12770
+ 26994 27000
* 5 25725
+ 27002 12833
+ 26997 27003
= 27004 1
+ 12868 27000
+ 51 27006
+ 12062 27003
+ 51 27008
= 27009 236
+ 27002 1
+ 12062 27011
+ 12062 1
+ 27002 27013
= 27012 27014
+ 12109 8
+ 12109 1
+ 5 27017
= 27016 27018
all 27019
spec 34 12868 3049
spec 27020 26985 27021
spec 27015 12770 27022
refl 27007
law 27024
subst 27010 27006 26987 27023 27025
+ 26997 1
+ 51 27013
= 27027 27028
spec 10860 12868 10861
spec 27029 27000 27030
subst 27005 27007 26988 27026 27031
* 51 26994
* 12770 26994
+ 27033 27034
* 51 26997
* 12833 26997
+ 27036 27037
= 27038 1
+ 26994 27034
+ 26997 27037
= 27041 27027
= 27037 1
+ 12770 26985
+ 12833 1
+ 1 12833
= 27045 27046
spec 15 12770 3049
spec 27047 26985 27048
* 12770 12868
+ 26015 27050
* 12833 51
* 12833 12062
+ 27052 27053
= 27054 1
+ 12770 27050
+ 12833 27053
= 27057 27045
= 27053 1
* 1 26983
* 5 27060
* 5 25724
* 17 27062
= 27063 1
* 64 26983
spec 12823 26983 12824
* 59 26983
* 69 25724
* 1 25724
= 27068 27069
refl 27067
law 27071
subst 27070 59 64 12871 27072
= 1 27068
spec 84 26983 12876
subst 27074 27067 27061 27075 27072
subst 27064 27067 27065 27073 27076
subst 27064 27065 26985 27066 27077
* 17 12868
* 5 27079
* 117 12062
* 17 27081
= 27082 70
= 27081 1
* 12868 17
* 12062 1
* 5 258
= 27086 27087
spec 85 17 12631
spec 27088 17 27089
* 70 17
* 153 117
= 27092 11305
refl 27091
law 27094
subst 27093 70 12868 19913 27095
= 1 27092
spec 25955 1 25956
spec 12599 17 27098
subst 27097 27091 27079 27099 27095
subst 27084 27091 27085 27096 27100
subst 27084 27085 27060 27090 27101
refl 27080
law 27103
subst 27083 27079 27060 27102 27104
spec 14099 12868 14100
subst 27059 27080 27061 27105 27106
subst 27059 27061 26985 27078 27107
refl 27056
law 27109
subst 27058 27050 26985 27108 27110
+ 1 27053
= 27054 27112
spec 53 12770 3049
refl 27051
law 27115
subst 27113 26015 12770 27114 27116
subst 27055 27056 27044 27111 27117
* 12833 236
+ 27052 12836
= 27119 27120
* 25744 8
* 25744 5
+ 27123 25949
= 27122 27124
all 27125
spec 74 12770 3049
spec 27126 51 27127
spec 27121 12868 27128
subst 27043 27051 27044 27118 27129
subst 27043 27044 27000 27049 27130
refl 27040
law 27132
subst 27042 27034 27000 27131 27133
+ 1 27037
= 27038 27135
= 27036 1
* 51 12868
+ 22717 27138
* 51 12062
+ 22717 27140
= 27141 1
+ 51 27138
+ 51 27140
= 27144 236
spec 56 12868 3049
refl 27143
law 27147
subst 27145 27138 12868 27146 27148
+ 1 27140
= 27141 27150
refl 27139
law 27152
subst 27151 22717 51 22778 27153
subst 27142 27143 26994 27149 27154
* 51 236
+ 22717 55
= 27156 27157
spec 12751 51 12752
spec 27158 12868 27159
subst 27137 27139 26994 27155 27160
refl 27035
law 27162
subst 27136 27033 26994 27161 27163
subst 27039 27040 27001 27134 27164
* 26996 1
+ 55 12836
= 27166 27167
spec 11285 12770 11286
spec 27168 26994 27169
subst 26999 27035 27001 27165 27170
subst 26999 27001 26988 27032 27171
* 26993 422
* 26996 26977
= 27174 27166
= 26977 1
+ 12868 51
+ 1 12062
= 27013 27178
spec 15 12868 3049
spec 27179 51 27180
s 12868
+ 12062 51
= 1 27183
= 27183 1
+ 12868 0
s 27186
+ 12062 0
s 27188
= 27189 198
add0 12868
law 27191
refl 27187
law 27193
subst 27190 27186 12868 27192 27194
addS 12868 0
law 27196
subst 27185 27187 27182 27195 27197
refl 27177
law 27199
subst 27184 27177 27182 27198 27200
= 26977 198
refl 422
law 27203
subst 27202 70 12868 19913 27204
subst 27176 27182 27177 27201 27205
subst 27176 27177 26994 27181 27206
refl 27173
law 27208
subst 27175 422 26994 27207 27209
* 1 26977
= 26990 27211
= 26989 1
+ 12770 51
spec 27047 51 27048
s 12770
+ 12833 51
= 1 27217
= 27217 1
+ 12770 0
s 27220
+ 12833 0
s 27222
= 27223 198
add0 12770
law 27225
refl 27221
law 27227
subst 27224 27220 12770 27226 27228
addS 12770 0
law 27230
subst 27219 27221 27216 27229 27231
refl 27214
law 27233
subst 27218 27214 27216 27232 27234
= 26989 198
refl 427
law 27237
subst 27236 69 12770 14092 27238
subst 27213 27216 27214 27235 27239
subst 27213 27214 26993 27215 27240
refl 428
law 27242
subst 27212 427 26993 27241 27243
subst 26992 27173 26995 27210 27244
subst 26992 26995 26988 27172 27245
subst 26991 428 26988 27246 27243
+ 26987 51
+ 12062 12833
+ 27002 27249
+ 27250 51
= 27251 1
+ 51 26986
+ 26985 27253
+ 27002 236
+ 51 27011
= 27255 27256
* 17 25747
+ 27258 8
+ 27258 1
+ 5 27260
= 27259 27261
all 27262
spec 34 26985 3049
spec 27263 51 27264
spec 27257 26986 27265
+ 26986 51
+ 26985 27267
+ 27249 51
+ 27002 27269
= 27270 27011
= 27269 1
+ 12868 26993
+ 12062 236
= 27274 27028
spec 27020 51 27021
spec 27275 12770 27276
+ 12868 27214
+ 12062 27217
= 27279 27013
refl 27278
law 27281
subst 27280 27214 26993 27215 27282
+ 27249 1
+ 12062 27045
= 27284 27285
+ 12109 5
+ 27287 1
= 27288 27016
all 27289
spec 23 12868 3049
spec 27290 12770 27291
spec 27286 51 27292
subst 27272 27278 27273 27283 27293
subst 27272 27273 27253 27277 27294
refl 27268
law 27296
subst 27271 27267 27253 27295 27297
+ 27250 1
+ 27002 27284
= 27299 27300
+ 27258 5
+ 27302 1
= 27303 27259
all 27304
spec 23 26985 3049
spec 27305 26986 27306
spec 27301 51 27307
subst 27252 27268 27254 27298 27308
subst 27252 27254 26988 27266 27309
s 26987
= 1 27251
+ 26987 0
s 27313
+ 27250 0
s 27315
= 27316 198
add0 26987
law 27318
refl 27314
law 27320
subst 27317 27313 26987 27319 27321
addS 26987 0
law 27323
subst 27252 27314 27311 27322 27324
refl 27248
law 27326
subst 27312 27248 27311 27325 27327
= 26981 198
= 26980 1
* 1 12770
+ 27331 5
+ 1 27332
* 17 27333
* 5 12833
+ 27335 17
+ 5 27336
* 117 27337
= 27338 1
* 17 27332
+ 70 27340
* 117 27336
+ 153 27342
= 27343 1
+ 12868 27340
+ 12062 27342
= 27346 27013
= 27342 1
* 17 27331
+ 27349 69
* 117 27335
+ 27351 368
= 27352 1
+ 26985 69
+ 27002 368
= 27355 27011
refl 27354
law 27357
subst 27356 69 12770 14092 27358
+ 1 368
= 27352 27360
= 27351 1
* 17 12770
* 1 27363
* 5 26386
= 27365 59
= 26386 1
* 12770 17
spec 14099 17 14100
* 69 17
= 26392 11305
refl 27370
law 27372
subst 27371 69 12770 14092 27373
= 1 26392
* 368 1
* 117 70
= 27376 27377
spec 25955 5 25956
spec 27378 17 27379
subst 27375 27370 27363 27380 27373
subst 27367 27370 27368 27374 27381
subst 27367 27368 26984 27369 27382
refl 27364
law 27384
subst 27366 27363 26984 27383 27385
* 12868 12770
spec 27088 12770 27089
* 70 12770
* 153 12833
= 27390 25723
refl 27389
law 27392
subst 27391 70 12868 19913 27393
= 1 27390
spec 12599 12770 27098
subst 27395 27389 27349 27396 27393
subst 27362 27389 27387 27394 27397
subst 27362 27387 27364 27388 27398
subst 27362 27364 26985 27386 27399
refl 27350
law 27401
subst 27361 27349 26985 27400 27402
subst 27353 27354 27000 27359 27403
+ 27335 1
* 117 27405
+ 27351 258
= 27406 27407
spec 25922 27331 25923
spec 27408 5 27409
subst 27348 27350 27000 27404 27410
refl 27345
law 27412
subst 27347 27340 27000 27411 27413
+ 1 27342
= 27343 27415
refl 27341
law 27417
subst 27416 70 12868 19913 27418
subst 27344 27345 27006 27414 27419
spec 25922 1 25923
spec 13303 27332 27421
subst 27339 27341 27006 27420 27422
subst 27339 27006 26987 27023 27423
= 26980 258
= 26979 1
+ 27332 1
+ 27336 5
= 27428 1
+ 27331 13
+ 27335 8
+ 5 27405
= 27431 27432
* 17 25744
+ 27434 8
+ 27434 1
+ 5 27436
= 27435 27437
all 27438
spec 34 27331 3049
spec 27439 1 27440
spec 27433 5 27441
+ 27331 8
+ 27335 18
= 27444 27405
refl 27443
law 27446
subst 27445 8 13 7436 27447
+ 27336 1
+ 27335 25
= 27449 27450
+ 27434 5
+ 27452 1
= 27453 27435
all 27454
spec 23 27331 3049
spec 27455 5 27456
spec 27451 1 27457
subst 27429 27443 27430 27448 27458
subst 27429 27430 27333 27442 27459
= 26979 13
= 26978 1
* 5 26994
* 17 26997
= 27464 1
+ 5 27331
spec 7434 27331 7435
* 5 12868
+ 10034 27468
* 17 12062
+ 25163 27470
= 27471 1
+ 5 27468
+ 17 27470
= 27474 25
= 27470 1
* 64 17
spec 12823 17 12824
* 59 17
* 69 117
= 27480 11305
refl 27479
law 27482
subst 27481 59 64 12871 27483
= 1 27480
spec 84 17 12876
subst 27485 27479 27468 27486 27483
subst 27476 27479 27477 27484 27487
subst 27476 27477 27331 27478 27488
refl 27473
law 27490
subst 27475 27468 27331 27489 27491
+ 1 27470
= 27471 27493
refl 27469
law 27495
subst 27494 10034 5 25181 27496
subst 27472 27473 27466 27492 27497
spec 25188 12868 25189
subst 27465 27469 27466 27498 27499
subst 27465 27466 27332 27467 27500
= 26978 70
refl 423
law 27503
subst 27502 422 26994 27207 27504
subst 27462 27463 27332 27501 27505
refl 424
law 27507
subst 27461 423 27332 27506 27508
subst 27426 27427 27333 27460 27509
refl 425
law 27511
subst 27425 424 27333 27510 27512
subst 27330 27334 26987 27424 27513
refl 426
law 27515
subst 27329 425 26987 27514 27516
subst 26982 27311 27248 27328 27517
subst 26982 27248 26988 27310 27518
subst 26982 26988 428 27247 27519
gen 27520
gen 27521
gen 27522
mp 432 26976 27523
intro 27524
* 21964 5
* 22540 1
s 27527
= 27526 27528
imp 27529 89
all 27530
imp 27531 89
imp 27532 89
all 27533
imp 27534 89
= 58 384
imp 27536 89
all 27537
spec 23420 198 3049
spec 240 1 3049
mp 240 27539 27540
spec 19480 117 19483
+ 198 5
= 27543 17
spec 441 5 3049
+ 6 17
= 27546 1
+ 51 13
+ 173 5
= 1 27549
= 27549 1
+ 51 17
+ 27552 5
= 27553 1
+ 51 18
= 27555 236
refl 10858
law 27557
subst 27556 8 13 7436 27558
+ 27552 1
+ 51 25
= 27560 27561
spec 10860 5 10861
spec 27562 1 27563
subst 27554 10858 27548 27559 27564
= 27549 13
= 173 1
spec 7434 51 7435
+ 17 51
= 1 27569
= 27569 1
s 9772
= 27572 198
refl 16413
law 27574
subst 27573 9770 5 10029 27575
addS 5 0
law 27577
subst 27571 16413 6 27576 27578
refl 1483
law 27580
subst 27570 1483 6 27579 27581
subst 27567 1483 10856 27568 27582
refl 7
law 27584
subst 27566 6 10856 27583 27585
subst 27551 10857 27548 27565 27586
subst 27550 7 27548 27587 27585
+ 236 5
spec 10860 1 10861
spec 10859 5 27590
= 27546 42
refl 27543
law 27593
subst 27592 198 236 16426 27594
subst 27547 27589 27548 27591 27595
subst 27547 27548 7 27588 27596
subst 27547 7 17 3049 27597
mp 27544 27545 27598
intro 27599
mp 443 27542 27600
mp 2031 27601 3049
mp 1022 27541 27602
* 23562 5
s 26899
= 27604 27605
imp 27606 89
all 27607
imp 27608 89
imp 27609 89
all 27610
imp 27611 89
* 21964 1
* 21963 21963
* 21963 27614
s 27615
= 27613 27616
imp 27617 89
all 27618
= 236 21963
imp 27620 89
all 27621
imp 27622 89
spec 366 400 3049
spec 15344 384 15345
mp 15334 27625 15347
mp 18007 27626 3049
mp 27623 27624 27627
* 583 710
s 27629
* 27630 5
s 26884
= 27631 27632
imp 27633 89
all 27634
imp 27635 89
imp 27636 89
all 27637
imp 27638 89
* 581 17
* 581 23561
* 27640 27641
+ 27642 5
* 23562 27643
= 27644 27605
imp 27645 89
all 27646
imp 27647 89
* 303 21963
* 14877 27649
+ 27650 1
spec 27637 27651 3049
* 21964 27651
* 22540 27650
s 27654
= 27653 27655
spec 27646 27650 3049
= 27644 1
* 21964 27650
+ 27659 27613
* 23562 27642
+ 27661 27604
= 27662 1
+ 27659 27616
* 23561 23561
* 23561 27665
s 27666
+ 27661 27667
= 27668 1
* 533 27650
s 27670
+ 27659 27671
* 22481 27642
s 27673
+ 27661 27674
= 27675 1
+ 21964 533
* 27677 27650
s 27678
+ 23562 22481
* 27680 27642
s 27681
* 1 27642
s 27683
= 27682 27684
= 1 22569
= 22569 1
+ 303 173
* 27688 532
s 27689
+ 581 303
* 27691 539
s 27692
= 27693 1
+ 21963 533
s 27695
= 1 27680
+ 23562 1
+ 23561 1
s 27699
= 27698 27700
spec 11 21963 3049
spec 27701 533 27702
refl 27677
law 27704
subst 27697 27677 27696 27703 27705
= 27693 198
* 27691 1
+ 591 308
= 27708 27709
+ 583 5
* 27711 1
+ 10170 59
= 27712 27713
all 27714
spec 80 303 3049
spec 27715 173 27716
spec 27710 532 27717
refl 27690
law 27719
subst 27707 27689 27695 27718 27720
subst 27694 27696 27677 27706 27721
s 11241
= 22569 27723
s 2239
= 1 27691
addS 303 17
law 27727
refl 27688
law 27729
subst 27726 27688 27725 27728 27730
= 583 198
+ 581 117
= 1 27733
refl 2239
law 27735
subst 27734 2239 132 3049 27736
refl 581
law 27738
subst 27732 132 2239 27737 27739
subst 25316 27725 27688 27731 27740
refl 22540
law 27742
subst 27724 581 27688 27741 27743
subst 27687 27690 27677 27722 27744
subst 27686 22540 27677 27745 27743
refl 27679
law 27747
subst 27685 27677 22540 27746 27748
+ 27659 27670
s 27750
+ 27661 27673
s 27752
= 27753 198
= 1 27681
* 27680 1
* 23562 1
* 22481 1
+ 27757 27758
= 27756 27759
+ 27630 5
* 27761 1
* 27630 1
+ 27763 59
= 27762 27764
all 27765
spec 80 21964 3049
spec 27766 533 27767
spec 27760 27650 27768
refl 27678
law 27770
subst 27755 27678 27750 27769 27771
refl 27751
law 27773
subst 27754 27750 27678 27772 27774
addS 27659 27670
law 27776
subst 27676 27751 27679 27775 27777
subst 27676 27679 27655 27749 27778
+ 27661 198
= 27668 27780
= 1 27673
= 27673 1
* 173 14877
* 532 27649
* 27784 27785
* 539 27641
* 1 27787
= 27788 27666
* 303 27640
= 1 27790
= 27790 1
* 303 758
* 581 21735
= 27794 591
refl 27793
law 27796
subst 27795 758 532 3049 27797
+ 27335 12062
+ 12770 27799
+ 5 27800
= 1 27794
= 27794 1
+ 5 12770
* 25864 27804
* 25296 25727
= 27806 1
+ 27804 27799
+ 25727 1
+ 17 27045
= 27809 27810
spec 25077 12770 25078
spec 27811 27799 27812
* 51 27804
* 117 27804
+ 27814 27815
* 51 25727
* 132 25727
+ 27817 27818
= 27819 1
+ 27804 27815
+ 25727 27818
= 27822 27809
= 27818 1
+ 12062 27335
+ 1 12109
= 27017 27826
spec 15 12062 3049
spec 27827 27335 27828
* 117 12770
+ 153 27830
* 132 12833
+ 151 27832
= 27833 1
+ 12062 27830
+ 12109 27832
= 27836 27017
= 27832 1
* 5 368
* 17 1054
= 27840 70
refl 27839
law 27842
subst 27841 368 12833 26093 27843
* 12062 17
* 12109 1
* 17 980
= 27846 27847
spec 12600 117 12601
spec 27848 17 27849
* 153 17
* 151 117
= 27852 11305
refl 27851
law 27854
subst 27853 153 12062 26425 27855
= 1 27852
* 151 1
* 132 70
= 27858 27859
spec 12561 5 12562
spec 27860 17 27861
subst 27857 27851 27830 27862 27855
subst 27838 27851 27845 27856 27863
subst 27838 27845 27839 27850 27864
subst 27838 27839 27335 27844 27865
refl 27835
law 27867
subst 27837 27830 27335 27866 27868
+ 1 27832
= 27833 27870
refl 27831
law 27872
subst 27871 153 12062 26425 27873
subst 27834 27835 27825 27869 27874
* 132 25
+ 151 980
= 27876 27877
* 384 8
+ 1150 1153
= 27879 27880
all 27881
spec 74 117 3049
spec 27882 5 27883
spec 27878 12770 27884
subst 27824 27831 27825 27875 27885
subst 27824 27825 27799 27829 27886
refl 27821
law 27888
subst 27823 27815 27799 27887 27889
+ 1 27818
= 27819 27891
= 27817 1
* 51 12770
+ 739 27894
+ 11208 26470
= 27896 1
+ 5 27894
+ 17 26470
= 27899 25
spec 56 12770 3049
refl 27898
law 27902
subst 27900 27894 12770 27901 27903
+ 1 26470
= 27896 27905
refl 27895
law 27907
subst 27906 739 5 12928 27908
subst 27897 27898 27804 27904 27909
spec 26490 12770 26491
subst 27893 27895 27804 27910 27911
refl 27816
law 27913
subst 27892 27814 27804 27912 27914
subst 27820 27821 27808 27890 27915
spec 26584 27804 26585
subst 27807 27816 27808 27916 27917
subst 27807 27808 27801 27813 27918
* 25864 758
* 25296 21735
= 27921 26582
= 21735 1
* 27552 5
* 25864 17
= 27925 1
+ 739 69
+ 11208 368
= 27928 1
+ 5 69
+ 17 368
= 27931 25
refl 27930
law 27933
subst 27932 69 12770 14092 27934
= 27928 27360
refl 27927
law 27937
subst 27936 739 5 12928 27938
subst 27929 27930 27804 27935 27939
= 26564 26567
spec 11285 17 11286
spec 27941 5 27942
subst 27926 27927 27804 27940 27943
= 21735 12868
= 303 1
spec 7336 51 7337
= 1 26052
= 26052 1
= 26056 198
refl 27572
law 27951
subst 27950 9772 17 18883 27952
addS 17 0
law 27954
subst 27949 27572 173 27953 27955
refl 27569
law 27957
subst 27948 27569 173 27956 27958
subst 27946 27569 27552 27947 27959
refl 758
law 27961
subst 27945 173 27552 27960 27962
subst 27923 27924 27804 27944 27963
refl 27920
law 27965
subst 27922 758 27804 27964 27966
* 1 21735
= 27794 27968
subst 27969 303 25864 26067 27797
subst 27803 27920 27805 27967 27970
subst 27803 27805 27801 27919 27971
subst 27802 27793 27801 27972 27797
+ 5 12062
* 27552 27974
+ 17 12109
* 25864 27976
= 27977 1
+ 12770 27335
+ 27974 27979
+ 12833 27434
+ 27976 27981
= 27982 1
+ 12062 27979
+ 5 27984
+ 12109 27981
+ 17 27986
= 27987 25
= 27986 1
+ 12770 27825
+ 12109 27434
+ 12833 27991
= 27992 27045
refl 27990
law 27994
subst 27993 27825 27799 27829 27995
+ 12109 27045
+ 12833 27017
= 27997 27998
+ 12064 8
+ 12064 1
+ 5 28001
= 28000 28002
all 28003
spec 34 12062 3049
spec 28004 12770 28005
spec 27999 27335 28006
subst 27989 27990 27800 27996 28007
refl 27985
law 28009
subst 27988 27984 27800 28008 28010
+ 27976 1
+ 17 27017
= 28012 28013
spec 25077 12062 25078
spec 28014 27979 28015
subst 27983 27985 27801 28011 28016
* 51 27974
* 17 27974
+ 28018 28019
* 51 27976
* 117 27976
+ 28021 28022
= 28023 1
+ 27974 28019
+ 27976 28022
= 28026 28012
= 28022 1
+ 69 27470
* 117 12109
+ 368 28030
= 28031 1
+ 12770 27470
+ 12833 28030
= 28034 27045
= 28030 1
* 12770 117
spec 14099 117 14100
* 368 132
= 28039 12674
refl 27480
law 28041
subst 28040 69 12770 14092 28042
= 1 28039
spec 27378 117 27379
subst 28044 27480 27470 28045 28042
subst 28036 27480 28037 28043 28046
subst 28036 28037 27335 28038 28047
refl 28033
law 28049
subst 28035 27470 27335 28048 28050
+ 1 28030
= 28031 28052
refl 28029
law 28054
subst 28053 69 12770 14092 28055
subst 28032 28033 27979 28051 28056
* 117 25
+ 368 258
= 28058 28059
spec 25922 5 25923
spec 28060 12062 28061
subst 28028 28029 27979 28057 28062
refl 28025
law 28064
subst 28027 28019 27979 28063 28065
+ 1 28022
= 28023 28067
= 28021 1
+ 739 27140
* 51 12109
+ 11208 28071
= 28072 1
+ 5 27140
+ 17 28071
= 28075 25
spec 56 12062 3049
refl 28074
law 28078
subst 28076 27140 12062 28077 28079
+ 1 28071
= 28072 28081
refl 28070
law 28083
subst 28082 739 5 12928 28084
subst 28073 28074 27974 28080 28085
spec 26490 12062 26491
subst 28069 28070 27974 28086 28087
refl 28020
law 28089
subst 28068 28018 27974 28088 28090
subst 28024 28025 27980 28066 28091
spec 27941 27974 27942
subst 27978 28020 27980 28092 28093
subst 27978 27980 27801 28017 28094
* 27552 14877
* 25864 27640
= 28097 26564
= 27640 1
* 25864 5
* 25296 17
= 28101 1
+ 739 153
+ 11208 151
= 28104 1
+ 5 153
+ 17 151
= 28107 25
refl 28106
law 28109
subst 28108 153 12062 26425 28110
+ 1 151
= 28104 28112
refl 28103
law 28114
subst 28113 739 5 12928 28115
subst 28105 28106 27974 28111 28116
spec 26584 5 26585
subst 28102 28103 27974 28117 28118
= 27640 12868
refl 14877
law 28121
subst 28120 303 25864 26067 28122
subst 28099 28100 27974 28119 28123
refl 28096
law 28125
subst 28098 14877 27974 28124 28126
* 1 27640
= 27790 28128
refl 27784
law 28130
subst 28129 173 27552 27960 28131
subst 27792 28096 27975 28127 28132
subst 27792 27975 27801 28095 28133
subst 27792 27801 27793 27973 28134
subst 27792 27793 21963 27798 28135
subst 27791 27784 21963 28136 28131
* 23561 1
= 28138 27666
= 1 27787
= 27787 1
* 532 303
* 28142 21963
* 539 581
* 28144 23561
* 1 23561
= 28145 28146
spec 11242 303 11243
refl 28143
law 28149
subst 28147 28142 21963 28148 28150
= 1 28145
* 28144 1
* 539 591
= 28153 28154
spec 13042 303 13043
spec 28155 21963 28156
subst 28152 28143 27785 28157 28150
subst 28141 28143 27614 28151 28158
refl 27785
law 28160
subst 28140 27785 27614 28159 28161
refl 27615
law 28163
subst 28139 27614 27785 28162 28164
subst 27789 21963 27784 28137 28165
* 27640 1
* 22481 28167
* 27790 11240
= 28168 28169
* 2703 59
* 588 13153
= 28171 28172
all 28173
* 11181 59
* 1903 70
= 28175 28176
all 28177
all 28178
spec 374 173 3049
spec 28179 532 28180
spec 28174 14877 28181
spec 28170 27649 28182
subst 27783 27786 27615 28166 28183
refl 27670
law 28185
subst 27782 27670 27615 28184 28186
refl 27664
law 28188
subst 27781 27615 27670 28187 28189
subst 27669 27672 27655 27779 28190
+ 27661 1
= 27662 28192
refl 27660
law 28194
subst 28193 27613 27616 3049 28195
subst 27663 27664 27655 28191 28196
+ 27642 1
* 23562 28198
+ 27661 27757
= 28199 28200
* 27630 8
+ 27631 27763
= 28202 28203
all 28204
spec 74 21964 3049
spec 28205 27650 28206
spec 28201 1 28207
subst 27658 27660 27655 28197 28208
mp 27656 27657 28209
intro 28210
mp 27648 27652 28211
intro 28212
mp 27639 3049 28213
intro 28214
gen 28215
mp 27619 27628 28216
intro 28217
dne 28218
mp 27612 3049 28219
intro 28220
gen 28221
mp 27538 27603 28222
intro 28223
dne 28224
mp 27535 3049 28225
intro 28226
gen 28227
mp 398 3049 28228
intro 28229
dne 28230
intro 28231
intro 28232
intro 28233
intro 28234
gen 28235
gen 28236
gen 28237
gen 28238
mp 421 27525 28239
intro 28240
* 1054 69
= 28242 1
* 117 83
* 117 69
* 132 28245
= 28246 1
* 117 12822
* 151 153
= 1 28249
spec 27860 70 27861
refl 370
law 28252
subst 28250 370 28248 28251 28253
= 28246 980
= 28245 1
* 17 153
= 1 28257
= 28257 1
= 28257 70
refl 12822
law 28261
subst 28260 70 12868 19913 28262
subst 28259 27468 27331 27489 28263
subst 28258 12822 27331 28264 28262
* 17 64
= 27830 1
* 1 69
= 27839 59
refl 28268
law 28270
subst 28269 69 12770 14092 28271
* 12868 5
spec 27088 5 27089
* 70 5
= 27851 12868
refl 28275
law 28277
subst 28276 70 12868 19913 28278
= 1 27851
spec 12599 5 27098
subst 28280 28275 28266 28281 28278
subst 28267 28275 28273 28279 28282
subst 28267 28273 28268 28274 28283
subst 28267 28268 27331 28272 28284
= 28245 258
refl 83
law 28287
subst 28286 59 64 12871 28288
subst 28256 28266 27331 28285 28289
subst 28256 27331 12822 28265 28290
refl 28244
law 28292
subst 28255 83 12822 28291 28293
subst 28247 28248 370 28254 28294
spec 26401 59 26402
subst 28243 28244 370 28295 28296
gen 28297
gen 28298
gen 28299
gen 28300
mp 375 28241 28301
intro 28302
* 17 26983
s 28304
= 1930 28305
imp 28306 89
all 28307
imp 28308 89
s 59
* 6 28310
= 28311 361
spec 28307 28310 3049
s 64
* 198 28314
* 1 1
* 1 28316
s 28317
= 28315 28318
* 6 5
s 28320
* 22169 28321
= 28322 1
+ 28316 28317
+ 28316 28324
+ 28316 28325
+ 1 28326
+ 1 28327
+ 1 28328
+ 51 28329
+ 51 28330
* 198 198
* 198 28332
s 28333
* 6 6
* 6 28335
s 28336
= 1 28337
= 28337 1
+ 28330 51
+ 359 360
+ 359 28341
+ 359 28342
+ 5 28343
+ 5 28344
+ 5 28345
+ 51 28346
+ 28347 51
= 28348 1
+ 28329 51
+ 51 28350
+ 28346 51
+ 51 28352
= 28353 236
= 28352 1
+ 51 28328
+ 1 28356
spec 26520 28328 26522
+ 28328 51
+ 1 28359
+ 28345 51
+ 5 28361
= 28362 8
= 28361 1
+ 51 28327
+ 1 28365
spec 26520 28327 26522
+ 28327 51
+ 1 28368
+ 28344 51
+ 5 28370
= 28371 8
= 28370 1
+ 51 28326
+ 1 28374
spec 26520 28326 26522
+ 28326 51
+ 1 28377
+ 28343 51
+ 5 28379
= 28380 8
= 28379 1
+ 51 28325
+ 28316 28383
+ 359 236
+ 359 1
+ 51 28386
= 28385 28387
+ 26983 8
+ 26983 1
+ 5 28390
= 28389 28391
all 28392
spec 34 28316 3049
spec 28393 51 28394
spec 28388 28325 28395
+ 28325 51
+ 28316 28397
+ 28342 51
+ 359 28399
= 28400 28386
= 28399 1
+ 51 28324
+ 28316 28403
spec 28388 28324 28395
+ 28324 51
+ 28316 28406
+ 28341 51
+ 359 28408
= 28409 28386
= 28408 1
+ 51 28317
+ 28316 28412
spec 28388 28317 28395
+ 28317 51
+ 28316 28415
+ 360 51
+ 359 28417
= 28418 28386
+ 360 1
+ 1 360
= 28420 28421
spec 15 28317 3049
spec 28422 51 28423
refl 28416
law 28425
subst 28419 28415 28412 28424 28426
+ 28341 1
+ 359 28420
= 28428 28429
+ 26983 5
+ 28431 1
= 28432 28389
all 28433
spec 23 28316 3049
spec 28434 28317 28435
spec 28430 51 28436
subst 28411 28416 28413 28427 28437
subst 28411 28413 28403 28414 28438
refl 28407
law 28440
subst 28410 28406 28403 28439 28441
+ 28342 1
+ 359 28428
= 28443 28444
spec 28434 28324 28435
spec 28445 51 28446
subst 28402 28407 28404 28442 28447
subst 28402 28404 28383 28405 28448
refl 28398
law 28450
subst 28401 28397 28383 28449 28451
+ 28343 1
+ 359 28443
= 28453 28454
spec 28434 28325 28435
spec 28455 51 28456
subst 28382 28398 28384 28452 28457
subst 28382 28384 28374 28396 28458
refl 28378
law 28460
subst 28381 28377 28374 28459 28461
+ 28344 1
+ 5 28453
= 28463 28464
spec 22 28326 7332
spec 28465 51 28466
subst 28373 28378 28375 28462 28467
subst 28373 28375 28365 28376 28468
refl 28369
law 28470
subst 28372 28368 28365 28469 28471
+ 28345 1
+ 5 28463
= 28473 28474
spec 22 28327 7332
spec 28475 51 28476
subst 28364 28369 28366 28472 28477
subst 28364 28366 28356 28367 28478
refl 28360
law 28480
subst 28363 28359 28356 28479 28481
+ 28346 1
+ 5 28473
= 28483 28484
spec 22 28328 7332
spec 28485 51 28486
subst 28355 28360 28357 28482 28487
subst 28355 28357 28330 28358 28488
refl 28351
law 28490
subst 28354 28350 28330 28489 28491
+ 28347 1
+ 51 28483
= 28493 28494
spec 10860 28329 10861
spec 28495 51 28496
subst 28349 28351 28331 28492 28497
s 28330
= 1 28348
+ 28330 0
s 28501
+ 28347 0
s 28503
= 28504 198
add0 28330
law 28506
refl 28502
law 28508
subst 28505 28501 28330 28507 28509
addS 28330 0
law 28511
subst 28349 28502 28499 28510 28512
refl 28340
law 28514
subst 28500 28340 28499 28513 28515
= 28337 198
= 28336 1
+ 1 28316
+ 1 28519
+ 51 28520
* 236 28521
+ 5 359
+ 5 28523
+ 51 28524
* 10856 28525
= 28526 1
+ 1 28325
+ 28521 28528
+ 5 28342
+ 28525 28530
= 28531 1
+ 28520 28528
+ 51 28533
+ 28524 28530
+ 51 28535
= 28536 236
= 28535 1
+ 28519 28528
+ 1 28539
+ 28523 28530
+ 5 28541
= 28542 8
= 28541 1
+ 28316 28528
+ 1 28545
+ 359 28530
+ 5 28547
= 28548 8
+ 359 8
+ 5 28386
= 28550 28551
spec 28393 1 28394
spec 28552 28325 28553
refl 28546
law 28555
subst 28549 28545 28327 28554 28556
+ 28523 1
= 28558 28551
spec 22 28316 7332
spec 28559 28528 28560
subst 28544 28546 28328 28557 28561
refl 28540
law 28563
subst 28543 28539 28328 28562 28564
+ 28524 1
+ 5 28558
= 28566 28567
spec 22 28519 7332
spec 28568 28528 28569
subst 28538 28540 28329 28565 28570
refl 28534
law 28572
subst 28537 28533 28329 28571 28573
+ 28525 1
+ 51 28566
= 28575 28576
spec 10860 28520 10861
spec 28577 28528 28578
subst 28532 28534 28330 28574 28579
* 51 28521
* 1 28521
+ 28581 28582
* 51 28525
* 5 28525
+ 28584 28585
= 28586 1
+ 28521 28582
+ 28525 28585
= 28589 28575
= 28585 1
* 1 28520
+ 52 28592
* 5 28524
+ 10034 28594
= 28595 1
+ 1 28592
+ 5 28594
= 28598 8
= 28594 1
* 1 28519
+ 28316 28601
* 5 28523
+ 359 28603
= 28604 28386
* 5 8
+ 359 59
= 28606 28607
spec 73 1 25209
spec 28608 28316 28609
refl 28602
law 28611
subst 28605 28601 28324 28610 28612
spec 28608 28519 28609
subst 28600 28602 28325 28613 28614
refl 28597
law 28616
subst 28599 28592 28325 28615 28617
+ 1 28594
= 28595 28619
refl 28593
law 28621
subst 28620 52 1 10037 28622
subst 28596 28597 28528 28618 28623
spec 25223 28520 25224
subst 28591 28593 28528 28624 28625
refl 28588
law 28627
subst 28590 28582 28528 28626 28628
+ 1 28585
= 28586 28630
= 28584 1
* 51 28520
+ 22717 28633
* 51 28524
+ 22717 28635
= 28636 1
+ 51 28633
+ 51 28635
= 28639 236
= 28635 1
* 51 28519
+ 55 28642
* 51 28523
+ 739 28644
= 28645 1
+ 1 28642
+ 5 28644
= 28648 8
= 28644 1
* 51 28316
+ 55 28651
* 51 359
+ 739 28653
= 28654 1
+ 1 28651
+ 5 28653
= 28657 8
spec 56 28316 3049
refl 28656
law 28660
subst 28658 28651 28316 28659 28661
+ 1 28653
= 28654 28663
refl 28652
law 28665
subst 28664 55 1 13322 28666
subst 28655 28656 28519 28662 28667
spec 12751 1 12752
spec 12750 28316 28669
subst 28650 28652 28519 28668 28670
refl 28647
law 28672
subst 28649 28642 28519 28671 28673
+ 1 28644
= 28645 28675
refl 28643
law 28677
subst 28676 55 1 13322 28678
subst 28646 28647 28520 28674 28679
spec 12750 28519 28669
subst 28641 28643 28520 28680 28681
refl 28638
law 28683
subst 28640 28633 28520 28682 28684
+ 1 28635
= 28636 28686
refl 28634
law 28688
subst 28687 22717 51 22778 28689
subst 28637 28638 28521 28685 28690
spec 27158 28520 27159
subst 28632 28634 28521 28691 28692
refl 28583
law 28694
subst 28631 28581 28521 28693 28695
subst 28587 28588 28529 28629 28696
spec 11285 1 11286
spec 11284 28521 28698
subst 28527 28583 28529 28697 28699
subst 28527 28529 28330 28580 28700
* 236 28332
* 10856 28335
= 28703 11282
= 28335 1
* 236 236
* 10856 10856
= 28707 1
+ 236 28519
spec 10859 28519 27590
* 1 236
+ 27156 28711
* 51 10856
* 5 10856
+ 28713 28714
= 28715 1
+ 236 28711
+ 10856 28714
= 28718 10857
= 28714 1
+ 52 28316
+ 10034 359
+ 1 359
= 28722 28723
refl 28721
law 28725
subst 28724 52 1 10037 28726
spec 25223 1 25224
subst 28720 28721 28519 28727 28728
refl 28717
law 28730
subst 28719 28711 28519 28729 28731
+ 1 28714
= 28715 28733
= 28713 1
+ 22717 739
= 28736 1
+ 51 55
+ 51 739
= 28739 236
refl 28738
law 28741
subst 28740 55 1 13322 28742
= 28736 21508
refl 27157
law 28745
subst 28744 22717 51 22778 28746
subst 28737 28738 236 28743 28747
spec 27158 1 27159
subst 28735 27157 236 28748 28749
refl 28712
law 28751
subst 28734 27156 236 28750 28752
subst 28716 28717 28709 28732 28753
spec 11284 236 28698
subst 28708 28712 28709 28754 28755
subst 28708 28709 28521 28710 28756
* 236 198
* 10856 6
= 28759 11282
refl 28758
law 28761
subst 28760 198 236 16426 28762
* 1 6
= 28335 28764
refl 28332
law 28766
subst 28765 198 236 16426 28767
subst 28705 28758 28706 28763 28768
subst 28705 28706 28521 28757 28769
refl 28702
law 28771
subst 28704 28332 28521 28770 28772
* 1 28335
= 28336 28774
refl 28333
law 28776
subst 28775 198 236 16426 28777
subst 28518 28702 28522 28773 28778
subst 28518 28522 28330 28701 28779
refl 28334
law 28781
subst 28517 28333 28330 28780 28782
subst 28339 28499 28340 28516 28783
subst 28339 28340 28331 28498 28784
subst 28338 28334 28331 28785 28782
+ 51 236
+ 51 28519
* 28787 28788
+ 51 10856
+ 51 28523
* 28790 28791
= 28792 1
+ 1 28528
+ 51 28794
+ 28788 28795
+ 5 28530
+ 51 28797
+ 28791 28798
= 28799 1
+ 28519 28795
+ 51 28801
+ 28523 28798
+ 51 28803
= 28804 236
= 28803 1
+ 28316 28795
+ 1 28807
+ 359 28798
+ 5 28809
= 28810 8
= 28809 1
+ 28316 28794
+ 51 28813
+ 359 28797
+ 51 28815
= 28816 236
= 28815 1
spec 28552 28528 28553
subst 28818 28546 28328 28557 28819
refl 28814
law 28821
subst 28817 28813 28328 28820 28822
spec 28388 28794 28395
subst 28812 28814 28356 28823 28824
refl 28808
law 28826
subst 28811 28807 28356 28825 28827
spec 28559 28795 28560
subst 28806 28808 28357 28828 28829
subst 28806 28357 28330 28358 28830
refl 28802
law 28832
subst 28805 28801 28330 28831 28833
+ 28791 1
+ 51 28558
= 28835 28836
spec 10860 28519 10861
spec 28837 28795 28838
subst 28800 28802 28331 28834 28839
* 51 28788
* 236 28788
+ 28841 28842
* 51 28791
* 10856 28791
+ 28844 28845
= 28846 1
+ 28788 28842
+ 28791 28845
= 28849 28835
= 28845 1
+ 1 28324
+ 28788 28852
+ 5 28341
+ 28791 28854
= 28855 1
+ 28519 28852
+ 51 28857
+ 28523 28854
+ 51 28859
= 28860 236
= 28859 1
+ 28316 28852
+ 1 28863
+ 359 28854
+ 5 28865
= 28866 8
spec 28552 28324 28553
refl 28864
law 28869
subst 28867 28863 28528 28868 28870
spec 28559 28852 28560
subst 28862 28864 28794 28871 28872
refl 28858
law 28874
subst 28861 28857 28794 28873 28875
spec 28837 28852 28838
subst 28856 28858 28795 28876 28877
* 1 28788
+ 28841 28879
* 5 28791
+ 28844 28881
= 28882 1
+ 28788 28879
+ 28791 28881
= 28885 28835
= 28881 1
+ 52 28601
+ 10034 28603
= 28889 1
+ 1 28601
+ 5 28603
= 28892 8
refl 28891
law 28894
subst 28893 28601 28324 28610 28895
+ 1 28603
= 28889 28897
refl 28888
law 28899
subst 28898 52 1 10037 28900
subst 28890 28891 28852 28896 28901
spec 25223 28519 25224
subst 28887 28888 28852 28902 28903
refl 28884
law 28905
subst 28886 28879 28852 28904 28906
+ 1 28881
= 28882 28908
= 28844 1
+ 22717 28642
+ 22717 28644
= 28912 1
+ 51 28642
+ 51 28644
= 28915 236
refl 28914
law 28917
subst 28916 28642 28519 28671 28918
= 28912 28675
refl 28911
law 28921
subst 28920 22717 51 22778 28922
subst 28913 28914 28788 28919 28923
spec 27158 28519 27159
subst 28910 28911 28788 28924 28925
refl 28880
law 28927
subst 28909 28841 28788 28926 28928
subst 28883 28884 28853 28907 28929
spec 11284 28788 28698
subst 28851 28880 28853 28930 28931
subst 28851 28853 28795 28878 28932
refl 28848
law 28934
subst 28850 28842 28795 28933 28935
+ 1 28845
= 28846 28937
refl 28843
law 28939
subst 28938 28841 28788 28926 28940
subst 28847 28848 28796 28936 28941
* 28790 1
+ 55 11282
= 28943 28944
spec 11285 236 11286
spec 28945 28788 28946
subst 28793 28843 28796 28942 28947
subst 28793 28796 28331 28840 28948
* 198 1
s 28950
* 28787 28951
* 28790 28321
= 28953 28943
= 28321 1
+ 28519 51
+ 28523 51
= 28957 1
+ 51 28316
+ 1 28959
spec 26520 28316 26522
+ 28316 51
+ 1 28962
+ 359 51
+ 5 28964
= 28965 8
= 28386 28723
spec 15 28316 3049
spec 28967 51 28968
refl 28963
law 28970
subst 28966 28962 28959 28969 28971
spec 28559 51 28560
subst 28958 28963 28960 28972 28973
subst 28958 28960 28788 28961 28974
s 28519
= 1 28957
+ 28519 0
s 28978
+ 28523 0
s 28980
= 28981 198
add0 28519
law 28983
refl 28979
law 28985
subst 28982 28978 28519 28984 28986
addS 28519 0
law 28988
subst 28958 28979 28976 28987 28989
refl 28956
law 28991
subst 28977 28956 28976 28990 28992
= 28321 198
= 28320 1
* 236 1
* 10856 5
= 28997 1
+ 55 28316
+ 739 359
= 29000 28723
refl 28999
law 29002
subst 29001 55 1 13322 29003
spec 11284 1 28698
subst 28998 28999 28519 29004 29005
= 28320 64
refl 28950
law 29008
subst 29007 198 236 16426 29009
subst 28995 28996 28519 29006 29010
refl 28951
law 29012
subst 28994 28950 28519 29011 29013
subst 28955 28976 28956 28993 29014
subst 28955 28956 28788 28975 29015
refl 28952
law 29017
subst 28954 28951 28788 29016 29018
* 1 28321
= 28322 29020
s 198
= 22169 1
+ 236 51
+ 10856 51
= 29025 1
+ 51 16404
+ 51 1483
= 29028 236
refl 29027
law 29030
subst 29029 16404 236 16409 29031
spec 10859 51 27590
subst 29026 29027 28787 29032 29033
s 236
= 1 29025
+ 236 0
s 29037
+ 10856 0
s 29039
= 29040 198
add0 236
law 29042
refl 29038
law 29044
subst 29041 29037 236 29043 29045
addS 236 0
law 29047
subst 29026 29038 29035 29046 29048
refl 29024
law 29050
subst 29036 29024 29035 29049 29051
= 22169 198
refl 29022
law 29054
subst 29053 198 236 16426 29055
subst 29023 29035 29024 29052 29056
subst 29023 29024 28787 29034 29057
* 29022 28951
refl 29059
law 29060
subst 29021 29022 28787 29058 29061
subst 28323 28952 28789 29019 29062
subst 28323 28789 28331 28949 29063
subst 28323 28331 28334 28786 29064
subst 28319 198 5 20910 29065
mp 28312 28313 29066
intro 29067
mp 28309 3049 29068
intro 29069
gen 29070
mp 201 20903 29071
intro 29072
dne 29073
intro 29074
gen 29075
mp 367 28303 29076
intro 29077
mp 197 7704 20210
intro 29079
gen 29080
mp 358 29078 29081
intro 29082
imp 336 89
all 29084
= 23872 17
imp 29086 89
all 29087
imp 29088 89
imp 29089 89
imp 636 29090
imp 29091 89
imp 29092 89
all 29093
imp 29094 89
* 198 5
spec 320 29096 3049
spec 29095 17 29097
imp 644 89
all 29099
imp 29100 89
spec 29099 1 3049
imp 23879 644
* 401 1
+ 29104 5
= 29105 532
imp 29106 89
all 29107
imp 29108 89
imp 29109 89
imp 21700 29110
imp 29111 89
imp 29112 21709
all 29113
= 329 539
imp 29115 89
all 29116
imp 29117 89
imp 29118 89
imp 327 29119
imp 29120 89
= 539 338
imp 29122 89
all 29123
imp 29124 89
imp 29125 89
imp 327 29126
imp 29127 89
imp 29121 29128
all 29129
all 29130
spec 349 117 3049
spec 29131 17 29132
spec 29114 5 29133
spec 29103 1 29134
mp 336 29135 3049
mp 345 29102 29136
intro 29137
mp 29101 3049 29138
intro 29139
gen 29140
mp 29085 29098 29141
intro 29142
dne 29143
gen 29144
gen 29145
gen 29146
mp 356 29083 29147
intro 29148
mp 335 3049 24018
intro 29150
dne 29151
mp 327 3049 29152
mp 333 3049 3049
intro 29154
intro 29155
mp 335 3049 29156
intro 29157
dne 29158
spec 484 1 3049
= 1 24031
subst 29161 329 132 3049 24039
subst 7082 329 338 24040 29162
mp 339 29160 29163
intro 29164
mp 486 3049 29165
intro 29166
gen 29167
mp 332 29159 29168
intro 29169
dne 29170
mp 342 29153 29171
intro 29172
intro 29173
gen 29174
gen 29175
gen 29176
gen 29177
mp 350 29149 29178
intro 29179
= 309 173
imp 29181 89
all 29182
imp 29183 89
imp 29184 89
imp 307 29185
imp 29186 89
imp 29187 89
all 29188
imp 29189 89
imp 319 29190
all 29191
= 20915 0
imp 29193 89
all 29194
imp 29195 89
imp 29196 89
imp 20914 29197
imp 29198 89
imp 29199 89
all 29200
imp 29201 89
ind 319
+ 58 0
= 29204 0
imp 29205 89
all 29206
imp 29207 89
imp 29208 89
imp 240 29209
imp 29210 89
spec 29200 0 3049
mp 240 3049 27540
* 198 0
+ 29214 0
= 29215 0
spec 29206 0 3049
* 6 0
+ 29218 0
= 29219 1
mul0 198
law 29221
add0 29214
law 29223
subst 29220 29214 0 29222 29224
mp 29216 29217 29225
intro 29226
mp 29208 29213 29227
intro 29228
mp 29211 29212 29229
intro 29230
mp 29202 29203 29231
+ 591 5
= 29233 303
imp 29234 89
all 29235
imp 29236 89
imp 29237 89
imp 9566 29238
imp 29239 89
imp 29240 89
all 29241
imp 29242 89
mp 313 3049 3049
intro 29244
intro 29245
mp 315 3049 29246
intro 29247
dne 29248
+ 10170 5
= 29250 581
imp 29251 89
all 29252
imp 29253 89
imp 29254 89
imp 20941 29255
imp 29256 89
imp 29257 89
all 29258
imp 29259 89
= 6 303
imp 29261 89
= 8573 581
imp 29263 89
all 29264
imp 29265 89
+ 591 173
= 29267 303
imp 29268 89
all 29269
imp 29270 89
imp 29271 89
imp 29266 29272
imp 29273 89
spec 29258 6 3049
imp 27567 89
imp 29276 8643
imp 13952 29277
spec 215 6 3049
spec 29278 303 29279
mp 23319 29280 3049
mp 29262 29281 3049
mp 29266 3049 29282
+ 308 6
= 29284 173
spec 29269 1 3049
+ 588 173
= 29287 1
s 309
s 24061
= 29290 198
refl 29289
law 29292
subst 29291 309 17 3049 29293
addS 308 5
law 29295
subst 29288 29289 173 29294 29296
mp 29285 29286 29297
intro 29298
mp 29271 29283 29299
intro 29300
mp 29274 29275 29301
intro 29302
mp 29260 3049 29303
intro 29304
+ 591 0
= 29306 303
imp 29307 89
all 29308
imp 29309 89
imp 29310 89
imp 15338 29311
imp 29312 89
spec 29258 0 3049
spec 240 117 3049
mp 15338 3049 29315
* 303 198
+ 29317 0
= 29318 173
spec 29308 198 3049
+ 24451 0
= 29321 1
+ 308 303
= 24296 1
+ 64 1
+ 64 173
= 29325 29326
= 1 581
= 1 173
refl 6
law 29330
subst 29329 6 303 3049 29331
refl 303
law 29333
subst 29328 303 6 29332 29334
+ 58 6
refl 29336
law 29337
subst 29327 6 303 29335 29338
subst 29324 29284 173 29297 29339
mulS 303 1
law 29341
add0 29317
law 29343
subst 29322 29317 29323 29342 29344
subst 29322 29323 173 29340 29345
mp 29319 29320 29346
intro 29347
mp 29310 29316 29348
intro 29349
mp 29313 29314 29350
intro 29351
mp 29260 3049 29352
intro 29353
mp 29262 29305 29354
intro 29355
dne 29356
mp 29260 3049 29357
intro 29358
gen 29359
mp 312 29249 29360
intro 29361
dne 29362
intro 29363
mp 315 3049 24188
intro 29365
dne 29366
mp 307 29364 29367
mp 29243 3049 29368
intro 29369
gen 29370
mp 318 3049 29371
intro 29372
dne 29373
intro 29374
gen 29375
mp 29192 29232 29376
gen 29377
mp 321 29180 29378
intro 29379
imp 8648 288
imp 249 29381
all 29382
imp 29383 292
imp 29384 89
imp 29385 89
imp 249 29386
imp 29387 89
imp 29388 89
all 29389
imp 29390 89
imp 300 29391
all 29392
imp 941 288
imp 249 29394
all 29395
imp 29396 205
imp 29397 89
imp 29398 89
imp 249 29399
imp 29400 89
imp 29401 89
all 29402
imp 29403 89
ind 300
= 59 173
imp 29406 89
all 29407
imp 29408 89
imp 941 29409
imp 249 29410
all 29411
imp 107 89
imp 29412 29413
imp 29414 89
imp 29415 89
imp 240 29416
imp 29417 89
spec 29402 198 3049
= 236 0
imp 29420 89
all 29421
imp 29422 89
spec 186 0 3049
spec 17797 1 17798
spec 17796 0 29425
mp 249 29426 3049
mp 941 29427 3049
mp 29423 29424 29428
intro 29429
dne 29430
intro 29431
intro 29432
gen 29433
mp 29412 3049 29434
mp 107 29435 23854
intro 29436
mp 29415 29213 29437
intro 29438
mp 29418 29419 29439
intro 29440
mp 29404 29405 29441
= 8 581
imp 29443 89
all 29444
imp 29445 89
imp 29446 288
imp 249 29447
all 29448
imp 655 89
imp 29449 29450
imp 29451 89
imp 29452 89
imp 249 29453
imp 29454 89
imp 29455 89
all 29456
imp 29457 89
* 5 173
= 236 29459
imp 29460 89
all 29461
imp 29462 89
* 17 303
= 59 29464
imp 29465 89
all 29466
imp 29467 89
imp 8648 29468
imp 249 29469
all 29470
= 118 29459
imp 29472 89
all 29473
imp 29474 89
imp 29475 89
imp 29471 29476
imp 29477 89
imp 29478 89
imp 29463 29479
imp 29480 89
spec 29456 28764 3049
spec 256 1 3049
spec 255 6 29483
mp 249 29484 3049
spec 240 5 3049
mp 20230 29485 29486
mp 29463 3049 29487
imp 29329 89
= 70 153
imp 29490 89
all 29491
imp 29492 89
imp 1367 29493
spec 269 1 3049
spec 268 5 29495
spec 29494 173 29496
imp 383 436
imp 249 29498
spec 29499 1 3049
mp 249 29500 3049
spec 271 17 21557
spec 214 173 24539
mp 8648 29503 3049
mp 29489 29504 3049
mp 307 29502 29505
mp 284 29501 29506
mp 288 29497 29507
mp 29468 3049 29508
intro 29509
= 64 29459
spec 29466 5 3049
= 12868 29464
subst 896 1 173 3049 5110
* 1 303
= 308 29515
spec 66 173 3049
spec 29516 5 29517
subst 29513 173 1 29514 29518
mp 29511 29512 29519
intro 29520
mp 29468 3049 29521
intro 29522
mp 29489 29510 29523
intro 29524
dne 29525
intro 29526
intro 29527
gen 29528
mp 29471 3049 29529
= 8 29459
imp 29531 89
all 29532
imp 29533 89
spec 20064 1 20065
spec 19562 28764 29535
mp 126 29536 3049
spec 279 1 3049
spec 278 6 29538
mp 20230 29539 29486
mp 29534 29537 29540
mp 29475 29530 29541
intro 29542
mp 29478 29488 29543
intro 29544
mp 29481 29482 29545
intro 29546
intro 29547
mp 126 3049 3049
intro 29549
intro 29550
mp 293 3049 29551
intro 29552
dne 29553
mp 126 29548 29554
intro 29555
mp 291 3049 3049
intro 29557
intro 29558
mp 293 3049 29559
intro 29560
dne 29561
mp 291 29556 29562
intro 29563
mp 294 3049 3049
intro 29565
intro 29566
mp 296 3049 29567
intro 29568
dne 29569
mp 294 29564 29570
intro 29571
mp 296 3049 23284
intro 29573
dne 29574
mp 249 29572 29575
intro 29576
mp 297 29577 3049
mp 29458 3049 29578
intro 29579
gen 29580
mp 299 3049 29581
intro 29582
dne 29583
intro 29584
gen 29585
mp 29393 29442 29586
gen 29587
mp 302 29380 29588
intro 29589
+ 25163 1
= 29591 69
imp 29592 89
all 29593
imp 29594 89
= 25 25163
imp 29596 89
all 29597
imp 29598 89
= 118 25909
imp 29600 89
all 29601
imp 29602 89
+ 25909 1
= 29604 5
imp 29605 89
all 29606
imp 29607 89
imp 29608 126
imp 29603 29609
spec 19563 10034 19564
spec 29610 59 29611
= 5 10034
spec 24542 10034 24543
= 1 25163
refl 10034
law 29616
subst 29615 10034 5 25181 29617
mp 29613 29614 29618
mp 29599 29612 29619
= 29604 153
imp 29621 89
all 29622
imp 29623 89
imp 249 29624
imp 9306 29625
= 152 978
imp 29627 89
all 29628
imp 29629 89
imp 113 29630
imp 9362 29631
all 29632
= 20340 153
imp 29634 89
all 29635
imp 29636 89
imp 113 29637
imp 20627 29638
all 29639
all 29640
spec 162 5 3049
spec 29641 5 29642
spec 29633 51 29643
spec 29626 1 29644
mp 9742 29645 23313
mp 249 29646 3049
mp 29595 29620 29647
intro 29648
gen 29649
gen 29650
mp 280 29590 29651
intro 29652
+ 27569 1
= 29654 1483
imp 29655 89
all 29656
imp 29657 89
= 11357 18
imp 29659 89
all 29660
imp 29661 89
imp 29662 19560
all 29663
spec 171 5 3049
spec 29664 1 29665
spec 169 51 29666
= 174 1483
imp 29668 89
all 29669
imp 29670 89
= 29654 173
imp 29672 89
all 29673
imp 29674 89
+ 26052 1
= 29676 303
imp 29677 89
all 29678
imp 29679 89
= 29676 5
imp 29681 89
all 29682
imp 29683 89
imp 13952 29684
imp 29680 29685
+ 25317 1
= 29687 17
imp 29688 89
all 29689
imp 29690 89
= 29687 5
imp 29692 89
all 29693
imp 29694 89
imp 113 29695
imp 29691 29696
all 29697
spec 130 1483 3049
spec 29698 6 29699
spec 29686 16404 29700
= 1483 6
imp 27571 29684
spec 115 1483 3049
spec 29703 6 29704
subst 29329 6 10856 27583 29331
subst 27571 10856 6 29706 27568
mp 29702 29705 29707
mp 29675 29701 29708
= 7 1483
imp 29710 89
all 29711
imp 29712 89
imp 191 13952
imp 20643 29714
spec 13957 198 13958
spec 29715 16404 29716
mp 178 29717 3049
= 198 16404
imp 16407 191
spec 115 198 3049
spec 29720 16404 29721
subst 16410 16404 236 16409 16424
subst 16407 236 16404 29723 16426
mp 29719 29722 29724
mp 29713 29718 29725
mp 29671 29709 29726
mp 29658 29667 29727
intro 29728
gen 29729
gen 29730
mp 273 29653 29731
intro 29732
= 980 368
imp 29734 89
all 29735
imp 29736 89
* 117 64
= 29738 69
spec 29735 64 3049
* 132 12770
= 29741 1
* 258 5
* 978 17
= 29744 12868
refl 29743
law 29746
subst 29745 258 17 3049 29747
= 1 29744
spec 12561 1 12562
spec 25954 5 29750
subst 29749 29743 29738 29751 29747
subst 29742 29743 69 29748 29752
mp 29739 29740 29753
intro 29754
mp 29737 3049 29755
intro 29756
gen 29757
mp 261 3049 29758
intro 29759
dne 29760
intro 29761
gen 29762
gen 29763
gen 29764
mp 270 29733 29765
intro 29766
+ 22717 1
= 29768 69
imp 29769 89
all 29770
imp 29771 89
= 236 22717
imp 29773 89
all 29774
imp 29775 89
= 29768 5
imp 29777 89
all 29778
imp 29779 89
imp 29780 249
imp 29776 29781
spec 17797 22717 17798
spec 29782 59 29783
= 51 22717
= 51 1
imp 29786 249
spec 115 51 3049
spec 29787 22717 29788
= 1 22717
refl 22717
law 29791
subst 29790 22717 51 22778 29792
mp 29785 29789 29793
mp 29776 29784 29794
= 29768 153
imp 29796 89
all 29797
imp 29798 89
imp 249 29799
imp 513 29800
= 24735 978
imp 29802 89
all 29803
imp 29804 89
imp 113 29805
imp 379 29806
all 29807
spec 24750 5 24751
spec 29808 51 29809
spec 29801 1 29810
mp 245 29811 3049
mp 249 29812 3049
mp 29772 29795 29813
intro 29814
intro 29815
gen 29816
gen 29817
mp 257 29767 29818
intro 29819
gen 20236
mp 241 29820 29821
intro 29822
imp 122 89
= 226 225
* 117 198
= 225 29826
imp 29827 8689
imp 2031 29828
= 29826 226
imp 29830 1069
imp 19560 29831
all 29832
spec 231 5 3049
spec 29833 17 29834
spec 29829 1 29835
imp 29450 383
spec 211 17 3049
spec 29837 5 29838
mp 29824 29839 3049
mp 395 29836 29840
* 117 6
= 1 29842
refl 225
law 29844
subst 29843 225 226 3049 29845
mp 29825 29841 29846
subst 1109 5 17 29847 4836
mp 37 3049 29848
intro 29849
= 29826 225
imp 29851 8687
imp 137 29852
* 132 198
= 29854 226
imp 29855 18298
imp 20061 29856
all 29857
spec 231 17 3049
spec 29858 5 29859
spec 29853 1 29860
mp 122 29861 3049
mp 227 29862 3049
mp 37 3049 29863
intro 29864
mp 29824 29850 29865
intro 29866
dne 29867
intro 29868
gen 29869
gen 29870
gen 29871
mp 235 29823 29872
intro 29873
= 28764 0
= 132 133
= 1 9861
refl 9780
law 29878
subst 29877 9780 117 18893 29879
subst 29876 0 1 7692 29880
subst 14059 118 17 3049 29881
intro 29882
= 29325 0
= 12857 0
imp 29885 196
spec 223 64 3049
spec 29886 1 29887
+ 12770 5
= 29889 1
= 1 29459
mulS 1 5
law 29892
refl 28764
law 29894
subst 29891 28764 29325 29893 29895
subst 29890 28764 0 3049 29896
mp 29884 29888 29897
mp 196 29883 29898
intro 29899
+ 29842 28764
+ 29842 0
= 29901 29902
+ 1 29459
= 29904 16411
= 29459 0
imp 29905 29906
+ 1 29464
= 29908 13
= 29464 5
imp 29909 29910
all 29911
spec 46 28764 3049
spec 29912 0 29913
spec 29907 29842 29914
* 132 173
+ 29916 29459
= 29917 1
* 118 6
* 5911 173
= 29920 1
* 17 6
* 117 173
= 29923 1
+ 29916 0
= 1 29925
add0 29842
law 29927
refl 29902
law 29929
subst 29926 29902 29842 29928 29930
= 1 29916
refl 29842
law 29933
subst 29932 29842 29922 3049 29934
subst 29924 29842 29902 29931 29935
* 1 173
= 29920 29937
refl 29919
law 29939
subst 29938 118 17 3049 29940
subst 29921 29922 29902 29936 29941
+ 12062 117
+ 64 29943
+ 1 29944
= 1 29920
* 5445 10856
* 5448 27552
= 29948 1
+ 1 64
+ 29950 29943
+ 27804 1
+ 5 12857
= 29952 29953
spec 22 64 7332
spec 29954 29943 29955
* 1 10856
* 117 10856
+ 29957 29958
* 5 27552
* 132 27552
+ 29960 29961
= 29962 1
+ 29950 29958
+ 27804 29961
= 29965 29952
= 29961 1
+ 117 12062
spec 16842 12062 16843
+ 25909 153
* 132 51
+ 29971 151
= 29972 1
+ 117 153
+ 132 151
= 29975 133
refl 29974
law 29977
subst 29976 153 12062 26425 29978
= 29972 28112
spec 53 117 3049
refl 29970
law 29982
subst 29980 25909 117 29981 29983
subst 29973 29974 29968 29979 29984
* 132 236
+ 29971 980
= 29986 29987
spec 27882 51 27883
spec 29988 5 29989
subst 29967 29970 29968 29985 29990
subst 29967 29968 29943 29969 29991
refl 29964
law 29993
subst 29966 29958 29943 29992 29994
+ 1 29961
= 29962 29996
= 29960 1
+ 52 64
+ 10034 12770
+ 1 12770
= 30000 30001
refl 29999
law 30003
subst 30002 52 1 10037 30004
spec 25223 5 25224
subst 29998 29999 29950 30005 30006
refl 29959
law 30008
subst 29997 29957 29950 30007 30009
subst 29963 29964 29951 29995 30010
* 5448 1
+ 59 980
= 30012 30013
spec 79 117 25234
spec 30014 10856 30015
subst 29949 29959 29951 30011 30016
subst 29949 29951 29945 29956 30017
* 5445 6
* 5448 173
= 30020 30012
refl 30019
law 30022
subst 30021 6 10856 27583 30023
spec 16842 1 16843
subst 29938 118 5445 30025 29940
subst 29921 30019 29947 30024 30026
subst 29921 29947 29945 30018 30027
subst 29946 29919 29945 30028 29940
+ 29943 29950
+ 12109 132
+ 30031 27804
= 30032 1
+ 64 117
+ 1 30034
+ 12062 30035
+ 12770 132
+ 5 30037
+ 12109 30038
= 30039 1
+ 12062 30034
+ 1 30041
+ 12109 30037
+ 5 30043
= 30044 8
+ 12109 12857
+ 12770 27017
= 30046 30047
spec 28004 64 28005
spec 30048 117 30049
refl 30042
law 30051
subst 30045 30041 29944 30050 30052
spec 28004 1 28005
spec 27019 30034 30054
subst 30040 30042 29945 30053 30055
+ 117 29950
+ 12062 30057
+ 132 27804
+ 12109 30059
= 30060 27017
= 30059 1
+ 117 64
+ 1 30063
+ 132 12770
+ 5 30065
= 30066 8
spec 16842 64 16843
refl 30064
law 30069
subst 30067 30063 30034 30068 30070
spec 7348 64 25541
subst 30062 30064 30035 30071 30072
refl 30058
law 30074
subst 30061 30057 30035 30073 30075
+ 30031 1
+ 12109 133
= 30077 30078
+ 12064 5
+ 30080 1
= 30081 28000
all 30082
spec 23 12062 3049
spec 30083 117 30084
spec 30079 29950 30085
subst 30033 30058 30036 30076 30086
subst 30033 30036 29945 30056 30087
+ 29943 28764
+ 30031 29459
= 30090 30077
= 29459 1
= 29459 59
subst 30093 6 10856 27583 29895
subst 30092 29957 29950 30007 30094
refl 30089
law 30096
subst 30091 28764 29950 30095 30097
= 29917 29904
= 29916 1
= 29916 980
subst 30101 6 10856 27583 29934
subst 30100 29958 29943 29992 30102
refl 29901
law 30104
subst 30099 29842 29943 30103 30105
subst 29918 30089 30030 30098 30106
subst 29918 30030 29945 30088 30107
subst 29918 29945 29919 30029 30108
subst 29918 29919 29902 29942 30109
mp 29903 29915 30110
mp 29875 29900 30111
mp 8687 3049 30112
intro 30113
gen 30114
mp 121 3049 30115
intro 30116
dne 30117
intro 30118
intro 30119
gen 30120
gen 30121
gen 30122
mp 232 29874 30123
intro 30124
+ 5 198
= 30126 0
= 198 0
imp 30127 30128
imp 222 30129
all 30130
= 16411 0
imp 30132 2154
ind 222
mp 30133 30134 13946
= 9 0
nz 8
law 30137
= 2848 1
+ 17 6
= 1 30140
addS 5 1
law 30142
refl 30126
law 30144
subst 30141 30126 9 30143 30145
subst 30139 30126 0 3049 30146
mp 30136 30138 30147
intro 30148
dne 30149
intro 30150
intro 30151
gen 30152
mp 30131 30135 30153
gen 30154
mp 224 30125 30155
intro 30156
spec 22150 1 22151
mp 113 30158 3049
mp 192 30159 3049
mp 191 13960 30160
mp 209 30161 3049
mp 9737 13948 30162
intro 30163
dne 30164
intro 30165
intro 30166
gen 30167
gen 30168
mp 220 30157 30169
intro 30170
spec 2024 1 3049
= 8790 1
= 1 138
refl 140
law 30175
subst 30174 140 17 3049 30176
subst 1082 17 140 30177 4728
= 8790 133
+ 51 5445
+ 117 198
+ 132 6
= 1 30182
= 30182 1
+ 117 236
+ 132 10856
= 30186 1
+ 51 118
+ 51 5911
= 30189 236
refl 30188
law 30191
subst 30190 118 5445 30025 30192
+ 132 236
+ 51 133
= 30194 30195
spec 25533 51 25534
spec 30196 1 30197
subst 30187 30188 30180 30193 30198
= 30182 133
refl 30181
law 30201
subst 30200 198 236 16426 30202
subst 30184 30185 30180 30199 30203
subst 30183 30181 30180 30204 30202
+ 25864 1
+ 25296 5
= 30207 1
+ 25296 1
= 30209 30195
spec 10860 117 10861
spec 30210 1 30211
subst 30208 30188 30180 30193 30212
= 8790 13
refl 685
law 30215
subst 30214 303 25864 26067 30216
subst 30173 30206 30180 30213 30217
subst 30173 30180 30181 30205 30218
subst 30179 198 5 20910 30219
subst 30173 140 17 30178 30220
mp 1985 30172 30221
intro 30222
mp 2026 3049 30223
intro 30224
gen 30225
mp 201 7705 30226
intro 30227
dne 30228
mp 1988 3049 30229
intro 30230
= 117 118
subst 30232 0 1 7692 19738
subst 3793 25 5 3049 30233
mp 37 3049 30234
intro 30235
dne 30236
mp 1988 3049 30237
intro 30238
mp 197 30231 30239
intro 30240
dne 30241
mp 1988 3049 30242
intro 30243
gen 30244
mp 112 3049 30245
intro 30246
dne 30247
intro 30248
intro 30249
gen 30250
gen 30251
mp 216 30171 30252
intro 30253
imp 1842 8582
all 30255
imp 211 30256
all 30257
imp 102 89
imp 30259 941
all 30260
ind 211
mp 102 3049 7656
intro 30263
dne 30264
intro 30265
gen 30266
mp 30261 30262 30267
spec 180 1 3049
spec 179 17 30269
spec 29837 1 3049
imp 655 20611
spec 180 17 3049
spec 30272 1 30273
mp 126 30274 3049
subst 8695 198 5 20910 30275
mp 1988 3049 30276
intro 30277
mp 292 30271 30278
mp 284 30270 30279
subst 29446 198 5 20910 30280
mp 7514 3049 30281
intro 30282
gen 30283
mp 201 7705 30284
intro 30285
dne 30286
mp 8582 3049 30287
intro 30288
spec 102 6 3049
subst 8648 0 1 7692 30290
mp 8582 3049 30291
intro 30292
mp 197 30289 30293
intro 30294
dne 30295
intro 30296
gen 30297
intro 30298
gen 30299
mp 30258 30268 30300
mp 212 30254 30301
intro 30302
imp 30128 89
= 6 198
imp 30305 89
all 30306
imp 30307 89
imp 30304 30308
imp 203 30309
all 30310
imp 2154 89
= 0 198
imp 30313 89
all 30314
imp 30315 89
imp 30312 30316
ind 203
mp 2154 3049 7659
intro 30319
dne 30320
intro 30321
mp 30317 30318 30322
= 198 198
spec 30306 1 3049
mp 30324 30325 16428
intro 30326
intro 30327
intro 30328
gen 30329
mp 30311 30323 30330
mp 204 30303 30331
intro 30332
spec 115 1 3049
spec 114 5 30334
mp 896 30335 18863
mp 209 13961 30336
mp 9737 13948 30337
intro 30338
intro 30339
gen 30340
gen 30341
mp 195 30333 30342
intro 30343
nz 1
law 30345
= 30126 9770
+ 1 6
= 30348 16411
= 6 0
imp 30349 30350
+ 1 173
= 30352 13
= 173 5
imp 30353 30354
all 30355
spec 46 198 3049
spec 30356 0 30357
spec 30351 5 30358
= 30140 1
subst 27551 5 9770 19830 3049
+ 17 10856
= 30362 1
+ 17 236
= 30364 27561
spec 7442 51 7443
spec 30365 1 30366
subst 30363 10858 27548 27559 30367
= 30140 25
subst 30369 198 236 16426 30145
subst 30360 26519 27548 30368 30370
subst 30360 27548 7 27588 30371
subst 30360 7 9770 30361 30372
mp 30347 30359 30373
mp 30128 30346 30374
mp 89 3049 30375
intro 30376
gen 30377
mp 184 3049 30378
intro 30379
dne 30380
intro 30381
gen 30382
mp 187 30344 30383
intro 30384
spec 20641 1 3049
+ 303 5
= 30387 198
subst 1109 5 25 19713 4836
= 30387 1
+ 51 42
s 25
= 1 2799
= 2799 1
+ 42 51
+ 1211 51
= 30396 1
+ 1 27552
spec 26520 17 26522
+ 1 27569
+ 5 26052
= 30401 8
refl 30400
law 30403
subst 30402 27569 27552 27947 30404
spec 7331 51 7333
subst 30397 30400 30398 30405 30406
subst 30397 30398 30391 30399 30407
s 42
= 1 30396
+ 42 0
s 30411
+ 1211 0
s 30413
= 30414 198
add0 42
law 30416
refl 30412
law 30418
subst 30415 30411 42 30417 30419
addS 42 0
law 30421
subst 30397 30412 30409 30420 30422
refl 30395
law 30424
subst 30410 30395 30409 30423 30425
= 2799 198
refl 30392
law 30428
subst 30427 25 42 7338 30429
subst 30394 30409 30395 30426 30430
subst 30394 30395 30391 30408 30431
subst 30393 30392 30391 30432 30429
+ 25864 5
= 30434 1
+ 51 140
= 30436 236
refl 27561
law 30438
subst 30437 25 42 7338 30439
= 30206 30188
spec 10860 17 10861
spec 30441 1 30442
subst 30435 27561 30391 30440 30443
= 30387 13
refl 174
law 30446
subst 30445 173 27552 27960 30447
subst 30390 27560 30391 30444 30448
subst 30390 30391 30392 30433 30449
subst 30388 25 5 30389 30450
mp 175 30386 30451
intro 30452
mp 20643 3049 30453
intro 30454
gen 30455
mp 112 3049 30456
intro 30457
dne 30458
intro 30459
gen 30460
gen 30461
mp 181 30385 30462
intro 30463
spec 135 1 3049
+ 118 5
= 30466 18
= 11357 118
= 5911 117
imp 30468 30469
= 19622 8
= 16547 5
imp 30471 30472
all 30473
spec 40 118 3049
spec 30474 17 30475
spec 30470 5 30476
+ 5911 17
= 30478 1
+ 138 5
= 1 30480
= 30480 1
+ 1149 5
= 30483 1
+ 17 5911
= 30485 25
refl 7330
law 30487
subst 30486 118 5445 30025 30488
+ 17 133
= 19510 30490
spec 25077 117 25078
spec 30491 1 30492
subst 30484 7330 7401 30489 30493
subst 30484 7401 7422 7445 30494
= 30480 13
refl 164
law 30497
subst 30496 140 1211 19356 30498
subst 30482 7329 7422 30495 30499
subst 30481 164 7422 30500 30498
+ 5445 5
+ 5448 17
= 30503 1
+ 1 140
+ 5 138
= 30506 8
refl 30505
law 30508
subst 30507 140 1211 19356 30509
+ 5448 1
= 30511 7347
spec 22 117 7332
spec 30512 5 30513
subst 30504 30505 7422 30510 30514
= 30478 42
refl 30466
law 30517
subst 30516 118 5445 30025 30518
subst 30479 30502 7422 30515 30519
subst 30479 7422 164 30501 30520
subst 30479 164 18 3049 30521
mp 30467 30477 30522
mp 119 30465 30523
intro 30524
mp 137 3049 30525
intro 30526
gen 30527
mp 167 3049 30528
intro 30529
dne 30530
intro 30531
gen 30532
gen 30533
gen 30534
mp 172 30464 30535
intro 30536
+ 12565 1
= 30538 151
imp 30539 89
all 30540
imp 30541 89
+ 12567 1
= 30543 12565
imp 30544 89
all 30545
imp 30546 89
+ 12062 980
+ 12565 30548
= 30549 151
spec 30545 30548 3049
+ 12109 64
+ 12567 30552
= 30553 11305
= 1 19634
refl 495
law 30556
subst 30555 495 132 3049 30557
subst 7045 132 495 30558 7164
* 19634 5
+ 12109 30560
+ 12567 30561
* 19634 1
= 30562 30563
= 1 5911
refl 118
law 30566
subst 30565 118 17 3049 30567
subst 1082 17 118 30568 4728
= 30562 1
+ 12062 12064
+ 12625 30571
+ 64 30572
* 495 118
* 19634 5911
= 1 30575
= 30575 1
* 19413 5445
+ 17 532
* 30579 5448
= 30580 1
+ 64 12062
+ 12625 12064
+ 30582 30583
+ 12770 12109
+ 12627 12081
+ 30585 30586
= 30587 1
+ 12062 30583
+ 64 30589
+ 12109 30586
+ 12770 30591
= 30592 12857
+ 12109 16831
+ 12627 27017
= 30594 30595
spec 28004 12625 28005
spec 30596 12064 30597
refl 30590
law 30599
subst 30593 30589 30572 30598 30600
+ 30585 1
= 30602 30047
spec 13784 12062 13785
spec 30603 30583 30604
subst 30588 30590 30573 30601 30605
* 5 5445
* 384 5445
+ 30607 30608
* 17 5448
* 532 5448
+ 30610 30611
= 30612 1
+ 30582 30608
+ 30585 30611
= 30615 30602
= 30611 1
+ 1153 12565
+ 1308 12567
= 30619 1
+ 12625 12565
+ 12627 12567
= 30622 16831
refl 30621
law 30624
subst 30623 12565 12064 12570 30625
+ 1 12567
= 30619 30627
refl 30618
law 30629
subst 30628 1153 12625 12638 30630
subst 30620 30621 30583 30626 30631
* 532 8
+ 1308 1310
= 30633 30634
spec 12713 1 12714
spec 30635 117 30636
subst 30617 30618 30583 30632 30637
refl 30614
law 30639
subst 30616 30608 30583 30638 30640
+ 1 30611
= 30612 30642
= 30610 1
+ 59 12062
+ 69 12109
= 30646 27826
refl 30645
law 30648
subst 30647 59 64 12871 30649
spec 72 117 13306
subst 30644 30645 30582 30650 30651
refl 30609
law 30653
subst 30643 30607 30582 30652 30654
subst 30613 30614 30584 30641 30655
* 30579 1
+ 70 1310
= 30657 30658
spec 12905 384 12906
spec 30659 5445 30660
subst 30581 30609 30584 30656 30661
subst 30581 30584 30573 30606 30662
* 19413 118
* 30579 5911
= 30665 30657
refl 30664
law 30667
subst 30666 118 5445 30025 30668
* 1 5911
= 30575 30670
spec 10961 5 10962
refl 30574
law 30673
subst 30671 495 19413 30672 30674
subst 30577 30664 30578 30669 30675
subst 30577 30578 30573 30663 30676
subst 30576 30574 30573 30677 30674
+ 12625 12062
+ 64 30679
+ 12064 30680
+ 12627 12109
+ 12770 30682
+ 12081 30683
= 30684 1
+ 12064 30679
+ 64 30686
+ 12081 30682
+ 12770 30688
= 30689 12857
= 30688 1
+ 12064 12062
+ 12625 30692
+ 12081 12109
+ 12627 30694
= 30695 16831
+ 12081 1
+ 1 12081
= 30697 30698
spec 15 12064 3049
spec 30699 12062 30700
refl 30693
law 30702
subst 30696 30692 30571 30701 30703
+ 12081 16831
+ 12627 30697
= 30705 30706
+ 12103 8
+ 12103 1
+ 5 30709
= 30708 30710
all 30711
spec 34 12064 3049
spec 30712 12625 30713
spec 30707 12062 30714
subst 30691 30693 30572 30704 30715
refl 30687
law 30717
subst 30690 30686 30572 30716 30718
+ 12081 12857
+ 12770 30697
= 30720 30721
spec 30712 64 30713
spec 30722 30679 30723
subst 30685 30687 30573 30719 30724
* 495 1
+ 12062 30726
+ 12064 30727
+ 12081 30561
= 30729 30697
= 30561 1
+ 64 12625
+ 12062 30732
+ 12770 12627
+ 12109 30734
= 30735 1
+ 12062 12625
+ 64 30737
+ 12109 12627
+ 12770 30739
= 30740 12857
spec 27827 12625 27828
refl 30738
law 30743
subst 30741 30737 30679 30742 30744
spec 30048 12625 30049
subst 30736 30738 30680 30745 30746
= 30561 27017
= 30560 1
* 19413 1
* 30579 5
= 30751 1
+ 59 1153
+ 69 1308
= 30754 1
+ 64 1153
+ 12770 1308
= 30757 12857
refl 30756
law 30759
subst 30758 1153 12625 12638 30760
= 30754 13320
refl 30753
law 30763
subst 30762 59 64 12871 30764
subst 30755 30756 30732 30761 30765
spec 30659 1 30660
subst 30752 30753 30732 30766 30767
= 30560 64
refl 30726
law 30770
subst 30769 495 19413 30672 30771
subst 30749 30750 30732 30768 30772
refl 30727
law 30774
subst 30748 30726 30732 30773 30775
subst 30731 30733 30680 30747 30776
refl 30728
law 30778
subst 30730 30727 30680 30777 30779
+ 1 30561
= 30562 30781
+ 12565 30727
refl 30783
law 30784
subst 30782 12565 12064 12570 30785
subst 30570 30728 30681 30780 30786
subst 30570 30681 30573 30725 30787
subst 30570 30573 30574 30678 30788
subst 30564 118 17 30569 30789
subst 30554 495 132 30559 30790
mp 30550 30551 30791
intro 30792
mp 30547 3049 30793
intro 30794
gen 30795
mp 121 3049 30796
intro 30797
dne 30798
mp 30542 3049 30799
intro 30800
gen 30801
mp 136 3049 30802
intro 30803
dne 30804
intro 30805
intro 30806
gen 30807
gen 30808
gen 30809
gen 30810
mp 163 30537 30811
intro 30812
+ 1504 1
= 30814 138
imp 30815 89
all 30816
imp 30817 89
+ 8212 1
= 30819 1504
imp 30820 89
all 30821
imp 30822 89
+ 1504 8
= 30824 138
spec 30821 8 3049
+ 8212 18
= 30827 5445
= 30827 19635
= 30827 1
+ 5 16946
+ 1 30831
+ 495 118
+ 19634 5911
= 1 30834
= 30834 1
+ 19413 5445
+ 30579 5448
= 30838 1
+ 1 16946
+ 5 30840
spec 32 16946 7444
+ 384 5445
+ 5 30843
+ 532 5448
+ 17 30845
= 30846 25
= 30845 1
+ 1 1504
+ 5 8212
= 30850 8
spec 10961 117 10962
refl 30849
law 30853
subst 30851 1504 16946 30852 30854
spec 10822 1 10823
spec 19044 117 30856
subst 30848 30849 30840 30855 30857
refl 30844
law 30859
subst 30847 30843 30840 30858 30860
+ 30579 1
+ 17 1622
= 30862 30863
spec 25077 384 25078
spec 30864 5445 30865
subst 30839 30844 30841 30861 30866
subst 30839 30841 30832 30842 30867
+ 19413 118
+ 30579 5911
= 30870 30862
refl 30869
law 30872
subst 30871 118 5445 30025 30873
+ 1 5911
= 30834 30875
refl 30833
law 30877
subst 30876 495 19413 30672 30878
subst 30836 30869 30837 30874 30879
subst 30836 30837 30832 30868 30880
subst 30835 30833 30832 30881 30878
+ 16946 13
+ 19957 7428
= 30884 1
+ 1 19413
+ 117 30886
+ 5 30579
+ 132 30888
= 30889 1
+ 117 19413
+ 1 30891
+ 132 30579
+ 5 30893
= 30894 8
+ 132 25
= 30896 30490
spec 25533 5 25534
spec 30897 384 30898
refl 30892
law 30900
subst 30895 30891 30831 30899 30901
spec 7348 19413 25541
subst 30890 30892 30832 30902 30903
+ 384 13
+ 117 30905
+ 532 7428
+ 132 30907
= 30908 133
= 30907 1
+ 1 495
+ 5 19634
= 30912 8
refl 30911
law 30914
subst 30913 495 19413 30672 30915
spec 19044 5 30856
subst 30910 30911 30886 30916 30917
refl 30906
law 30919
subst 30909 30905 30886 30918 30920
+ 19957 1
+ 132 1622
= 30922 30923
= 21207 25530
all 30925
spec 23 117 3049
spec 30926 384 30927
spec 30924 13 30928
subst 30885 30906 30887 30921 30929
subst 30885 30887 30832 30904 30930
+ 16946 8
+ 19957 18
= 30933 30922
refl 30932
law 30935
subst 30934 8 13 7436 30936
+ 1 18
= 30827 30938
refl 30824
law 30940
subst 30939 1504 16946 30852 30941
subst 30830 30932 30883 30937 30942
subst 30830 30883 30832 30931 30943
subst 30830 30832 30833 30882 30944
subst 30829 118 17 30569 30945
subst 30828 495 132 30559 30946
mp 30825 30826 30947
intro 30948
mp 30823 3049 30949
intro 30950
gen 30951
mp 121 3049 30952
intro 30953
dne 30954
mp 30818 3049 30955
intro 30956
gen 30957
mp 136 3049 30958
intro 30959
dne 30960
intro 30961
intro 30962
gen 30963
gen 30964
gen 30965
gen 30966
mp 150 30813 30967
intro 30968
= 7346 17
spec 20625 8 3049
+ 384 18
= 30972 1
= 30972 13
= 1 16547
subst 30975 5911 117 3049 22960
subst 8096 117 5911 30976 8098
+ 1 5448
+ 16547 5
= 1 30979
= 30979 1
+ 19522 5
= 30982 1
+ 5 7043
spec 32 132 7444
+ 17 495
= 30986 25
spec 13764 1 13765
refl 7347
law 30989
subst 30987 133 7043 30988 30990
+ 17 7936
= 19523 30992
spec 25077 132 25078
spec 30993 1 30994
subst 30983 7347 30984 30991 30995
subst 30983 30984 30978 30985 30996
= 30979 13
spec 13764 5 13765
refl 11357
law 31000
subst 30998 5911 5448 30999 31001
subst 30981 30511 30978 30997 31002
subst 30980 11357 30978 31003 31001
+ 132 13
+ 384 7428
= 31006 1
+ 5 16547
= 31008 8
refl 30875
law 31010
subst 31009 5911 5448 30999 31011
spec 19045 1 19046
spec 25532 5 31013
subst 31007 30875 30978 31012 31014
= 30972 7936
refl 7346
law 31017
subst 31016 8 13 7436 31018
subst 30973 31005 30978 31015 31019
subst 30973 30978 11357 31004 31020
subst 30974 5911 117 30977 31021
subst 30973 118 17 30569 31022
mp 30970 30971 31023
intro 31024
mp 20627 3049 31025
intro 31026
gen 31027
mp 121 3049 31028
intro 31029
dne 31030
mp 19560 3049 31031
intro 31032
gen 31033
mp 121 3049 31034
intro 31035
dne 31036
intro 31037
intro 31038
gen 31039
gen 31040
gen 31041
mp 131 30969 31042
intro 31043
= 9770 1
spec 111 0 3049
= 9772 1
subst 31047 5 1 3049 10029
mp 31045 31046 31048
intro 31049
intro 31050
gen 31051
gen 31052
mp 116 31044 31053
intro 31054
= 16404 198
spec 105 51 3049
mp 31056 31057 16430
intro 31058
gen 31059
mp 108 31055 31060
intro 31061
spec 100 1 3049
mp 3 31063 20447
intro 31064
gen 31065
mp 103 31062 31066
intro 31067
= 16411 1
spec 95 0 3049
mp 31069 31070 16416
intro 31071
gen 31072
mp 98 31068 31073
intro 31074
* 1 0
= 31076 0
spec 90 0 3049
mul0 1
law 31079
mp 31077 31078 31080
intro 31081
gen 31082
mp 93 31075 31083
intro 31084
* 69 198
* 17 226
= 31086 31087
imp 84 31088
all 31089
* 5 31076
= 2206 31091
ind 84
* 69 0
= 31094 1
= 18212 70
= 1 18208
refl 31076
law 31098
subst 31097 31076 0 31080 31099
refl 18208
law 31101
subst 31096 0 31076 31100 31102
= 1 18212
subst 31104 18208 0 18217 31102
subst 7650 18208 31091 31103 31105
mul0 59
law 31107
subst 31095 0 31091 31106 31108
mp 31092 31093 31109
* 368 6
= 31111 1
+ 82 69
* 368 5
+ 31114 368
= 31115 1
+ 83 69
+ 28245 368
= 31118 1
+ 59 5
* 17 31120
+ 69 17
* 117 31122
= 31123 258
= 1 29922
mulS 5 1
law 31126
refl 226
law 31128
subst 31125 226 31120 31127 31129
refl 31121
law 31131
subst 31124 31120 226 31130 31132
= 1 31123
* 117 1002
+ 28245 258
= 31135 31136
spec 25922 59 25923
spec 31137 5 31138
subst 31134 31121 31117 31139 31132
subst 31119 31121 31087 31133 31140
= 31115 27360
refl 31113
law 31143
subst 31142 82 83 3049 31144
subst 31116 31117 31087 31141 31145
mulS 69 1
law 31147
subst 31112 31113 31087 31146 31148
intro 31149
gen 31150
mp 31090 31110 31151
gen 31152
gen 31153
mp 87 31085 31154
intro 31155
* 1184 5
= 31157 1
* 1 18
* 5 1184
= 31160 1
+ 12868 64
+ 12062 12770
= 31163 1
+ 70 64
+ 153 12770
= 31166 20039
spec 66 1 3049
spec 65 5 31168
refl 31165
law 31170
subst 31167 64 59 31169 31171
= 31163 30001
spec 65 17 31168
refl 31162
law 31175
subst 31173 12868 70 31174 31176
subst 31164 31165 77 31172 31177
* 5 118
+ 12062 59
= 31179 31180
spec 73 17 25209
spec 31181 5 31182
subst 31161 31162 77 31178 31183
* 1184 1
* 1 1184
= 31185 31186
spec 66 18 3049
spec 31187 1 31188
subst 31158 31159 77 31184 31189
gen 31190
gen 31191
gen 31192
mp 81 31156 31193
intro 31194
* 17 30126
+ 69 225
= 31196 31197
imp 72 31198
all 31199
* 5 16411
+ 59 18208
= 31201 31202
ind 72
* 17 9770
= 31205 1
= 69 1
+ 59 0
+ 69 0
= 31209 1002
refl 31208
law 31211
subst 31210 0 18208 31105 31212
= 1 31209
add0 59
law 31215
subst 31214 31208 59 31216 31212
subst 31207 31208 31202 31213 31217
= 31205 70
refl 31201
law 31220
subst 31219 16411 1 16416 31221
subst 31206 59 31202 31218 31222
mp 31203 31204 31223
* 117 30140
= 31225 1
* 17 9
* 117 2848
= 31228 1
+ 68 17
* 117 18
+ 31231 117
= 31232 1
+ 71 17
+ 368 153
+ 31235 117
= 31236 1
+ 70 17
+ 69 31238
+ 153 117
+ 368 31240
= 31241 1023
mulS 17 1
law 31243
subst 29843 225 31238 31244 29845
refl 31239
law 31246
subst 31242 31238 225 31245 31247
+ 31235 1
+ 368 20039
= 31249 31250
+ 20492 1
+ 1054 8
= 31252 31253
all 31254
spec 23 69 3049
spec 31255 70 31256
spec 31251 17 31257
subst 31237 31239 31197 31248 31258
= 31232 5445
refl 31230
law 31261
subst 31260 68 71 3049 31262
subst 31233 31234 31197 31259 31263
mulS 17 8
law 31265
subst 31229 31230 31197 31264 31266
= 31225 258
refl 31196
law 31269
subst 31268 30126 9 30143 31270
subst 31226 31227 31197 31267 31271
intro 31272
gen 31273
mp 31200 31224 31274
gen 31275
gen 31276
mp 75 31195 31277
intro 31278
= 226 29096
imp 65 31280
all 31281
= 31076 48
ind 65
= 18208 1
= 1 1259
refl 48
law 31287
subst 31286 48 0 18885 31288
subst 31285 0 48 31289 31080
mp 31283 31284 31290
= 29922 1
= 31122 1
+ 64 5
= 1 22166
spec 62 1 3049
spec 61 5 31296
refl 29096
law 31298
subst 31295 29096 31294 31297 31299
= 31122 42
refl 31120
law 31302
subst 31301 59 64 3049 31303
subst 31293 31294 29096 31300 31304
subst 31292 31120 29096 31305 31127
intro 31306
gen 31307
mp 31282 31291 31308
gen 31309
mp 67 31279 31310
intro 31311
* 6 198
+ 226 198
= 31313 31314
imp 61 31315
all 31316
+ 31076 0
= 29214 31318
ind 61
= 29218 1
= 1 18209
add0 31076
law 31323
refl 31318
law 31325
subst 31322 31318 31076 31324 31326
subst 7650 31076 31318 31327 31100
subst 31321 0 31318 31328 29222
mp 31319 31320 31329
* 173 6
= 31331 1
+ 758 173
= 31333 1
+ 60 6
+ 69 5
+ 31336 173
= 31337 1
+ 60 5
s 31339
+ 31336 17
s 31341
= 31342 1
+ 31120 1
s 31344
+ 31122 5
s 31346
= 31347 1
+ 31120 198
+ 31122 6
= 31350 30348
refl 31349
law 31352
subst 31351 31120 226 31130 31353
= 1 31350
addS 31120 1
law 31356
subst 31355 31349 31345 31357 31353
subst 31348 31349 31314 31354 31358
= 31342 198
+ 31336 1
+ 1002 5
= 31361 31362
+ 465 1
+ 1023 5
= 31364 31365
all 31366
spec 29 59 3049
spec 31367 1 31368
spec 31363 5 31369
refl 31340
law 31371
subst 31360 31339 31344 31370 31372
subst 31343 31345 31314 31359 31373
addS 60 5
law 31375
subst 31338 31340 31314 31374 31376
= 31333 30352
subst 31378 58 60 3049 29338
subst 31334 31335 31314 31377 31379
mulS 6 1
law 31381
subst 31332 29336 31314 31380 31382
intro 31383
gen 31384
mp 31317 31330 31385
gen 31386
mp 63 31312 31387
intro 31388
* 51 198
= 31390 198
imp 56 31391
all 31392
* 51 0
= 31394 0
ind 56
mul0 51
law 31397
mp 31395 31396 31398
* 51 6
= 31400 1
+ 55 51
+ 739 51
= 31403 1
+ 55 0
s 31405
+ 739 0
s 31407
= 31408 1
s 55
= 740 198
refl 31410
law 31412
subst 31411 55 1 3049 31413
= 31408 198
add0 55
law 31416
refl 31406
law 31418
subst 31415 31405 55 31417 31419
subst 31409 31410 198 31414 31420
addS 55 0
law 31422
subst 31404 31406 198 31421 31423
mulS 51 1
law 31425
subst 31401 31402 198 31424 31426
intro 31427
gen 31428
mp 31393 31399 31429
mp 57 31389 31430
intro 31431
= 10034 1
+ 31076 1
+ 18208 5
= 31435 1
= 31435 13
refl 31434
law 31438
subst 31437 31076 0 31080 31439
subst 31436 2 1 20447 31440
mulS 1 0
law 31442
subst 31433 31434 1 31441 31443
gen 31444
mp 54 31432 31445
intro 31446
* 0 198
= 31448 0
imp 49 31449
all 31450
* 0 0
= 31452 0
ind 49
mul0 0
law 31455
mp 31453 31454 31456
* 0 6
= 31458 1
+ 48 0
+ 1259 0
= 31461 1
add0 48
law 31463
subst 31462 48 0 3049 31464
mulS 0 1
law 31466
subst 31459 31460 0 31465 31467
intro 31468
gen 31469
mp 31451 31457 31470
mp 50 31447 31471
intro 31472
= 118 25
imp 31474 8687
= 133 8
imp 31476 18298
all 31477
spec 40 17 3049
spec 31478 5 31479
spec 31475 1 31480
= 1211 1
spec 14 5 16408
subst 31482 13 8 31483 3049
subst 19720 42 8 31484 7338
mp 36 31481 31485
intro 31486
gen 31487
gen 31488
gen 31489
mp 47 31473 31490
intro 31491
+ 17 198
= 31493 30126
imp 31494 37
imp 38 31495
all 31496
= 9770 16411
imp 31498 109
ind 38
subst 31047 16411 1 16416 3049
subst 1070 9770 1 31501 19830
intro 31502
mp 31499 31500 31503
= 30392 9
inj 25 8
law 31506
+ 117 6
= 31508 1
subst 31509 30126 9 30143 3049
= 1 31508
addS 17 1
law 31512
refl 31493
law 31514
subst 31511 31493 30392 31513 31515
subst 30394 31493 9 31510 31516
mp 31505 31507 31517
mp 36 3049 31518
intro 31519
intro 31520
gen 31521
mp 31497 31504 31522
gen 31523
gen 31524
mp 41 31492 31525
intro 31526
+ 117 18
= 31528 1
+ 1184 5
= 31530 1
= 1201 25785
spec 25077 17 25078
spec 31532 1 31533
= 31530 13
refl 19
law 31536
subst 31535 18 7428 19488 31537
subst 31531 7429 31 31534 31538
= 1 31530
+ 1184 1
= 31541 25784
spec 11359 5 11360
spec 31542 1 31543
subst 31540 19 20 31544 31537
subst 31529 19 31 31539 31545
gen 31546
gen 31547
gen 31548
mp 35 31527 31549
intro 31550
+ 17 13
+ 140 17
= 1 31553
spec 11359 1 11360
spec 25076 5 31555
refl 26
law 31557
subst 31554 26 31552 31556 31558
= 31528 118
refl 20
law 31561
subst 31560 8 13 7436 31562
subst 31529 31552 26 31559 31563
subst 31531 20 26 31564 31544
gen 31565
gen 31566
gen 31567
mp 30 31551 31568
intro 31569
+ 18 198
+ 17 30126
= 31571 31572
imp 21 31573
all 31574
+ 8 0
+ 5 16411
= 31576 31577
ind 21
+ 18 0
= 31580 1
= 18 25
= 1 9770
refl 16411
law 31584
subst 31583 16411 1 16416 31585
subst 31582 1 16411 31586 9578
add0 8
law 31588
subst 31581 8 31577 31587 31589
mp 31578 31579 31590
+ 1184 6
= 31592 1
s 19
s 31530
= 31595 1
s 20
s 31528
= 31598 1
+ 17 9
+ 117 2848
= 31601 118
refl 31600
law 31603
subst 31602 9 30126 30146 31604
= 1 31601
addS 17 8
law 31607
subst 31606 31600 31597 31608 31604
subst 31599 31600 31572 31605 31609
= 31595 198
refl 31594
law 31612
subst 31611 19 20 3049 31613
subst 31596 31597 31572 31610 31614
addS 18 1
law 31616
subst 31593 31594 31572 31615 31617
intro 31618
gen 31619
mp 31575 31591 31620
gen 31621
gen 31622
mp 24 31570 31623
intro 31624
= 30126 27543
imp 14 31626
all 31627
= 16411 2
ind 14
= 1 4112
refl 2
law 31632
subst 31631 2 1 20447 31633
subst 31045 1 2 31634 16416
mp 31629 31630 31635
s 13
= 1 27546
spec 11 1 3049
spec 10 5 31639
subst 31638 27543 31637 31640 27594
= 2848 198
refl 9
law 31643
subst 31642 8 13 3049 31644
subst 30139 31637 27543 31641 31645
subst 30360 9 27543 31646 30143
intro 31647
gen 31648
mp 31628 31636 31649
gen 31650
mp 16 31625 31651
intro 31652
+ 6 198
s 30126
= 31654 31655
imp 10 31656
all 31657
+ 198 0
= 31659 16412
ind 10
+ 6 0
= 31662 1
subst 30305 1 16411 31586 16428
add0 198
law 31665
subst 31663 198 16412 31664 31666
mp 31660 31661 31667
+ 173 6
= 31669 1
s 7
s 27549
= 31672 1
s 9
s 2848
= 31675 198
refl 31674
law 31677
subst 31676 9 30126 30146 31678
= 31672 198
refl 31671
law 31681
subst 31680 7 9 3049 31682
subst 31673 31674 31655 31679 31683
addS 6 1
law 31685
subst 31670 31671 31655 31684 31686
intro 31687
gen 31688
mp 31658 31668 31689
gen 31690
mp 12 31653 31691
intro 31692
+ 0 198
= 31694 198
imp 3 31695
all 31696
= 4707 0
ind 3
mp 31698 31699 4712
+ 0 6
= 31701 1
s 2
= 4113 198
refl 31703
law 31705
subst 31704 2 1 3049 31706
addS 0 1
law 31708
subst 31702 31703 198 31707 31709
intro 31710
gen 31711
mp 31697 31700 31712
mp 4 31693 31713"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 3
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 11 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 3 result16
    (link Peanis.Theory.pa target part16.rest 1 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, (((Nat.succ n0) = (n1 + n1)) → False)) → False) → (((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False)) → (((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False) → ((∀ n1 : Nat, (((Nat.succ n0) = (n1 + n1)) → False)) → False)) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ n0)) + n13) = n9) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n9 + n13) = (Nat.succ n0)) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n9 + n13) = (Nat.succ n0)) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n0)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n9) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, ((n9 = (n13 + n13)) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ (n10 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n10 + n12))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n13 : Nat, ((n9 = (n13 + n13)) → False)) → False) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n7)) → False)) → False) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n0) + n9) = n1) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = n0) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = n0) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n9 : Nat, ((n1 = (n9 + n9)) → False)) → False) → (n6 = (n7 + n8))) → (((((∀ n9 : Nat, ((n1 = (n9 + n9)) → False)) → False) → False) → (n7 = (n6 + n8))) → False)) → False)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, ((Nat.succ n0) = (n1 + n1))) → ((∃ n1 : Nat, (n0 = (n1 + n1))) → False)) ∧ (((∃ n1 : Nat, (n0 = (n1 + n1))) → False) → (∃ n1 : Nat, ((Nat.succ n0) = (n1 + n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ n1))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n9) * n5))) + n11)))) → ((((∃ n13 : Nat, (((Nat.succ (Nat.succ n0)) + n13) = n9)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n9 + n13) = (Nat.succ n0))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n9 + n13) = (Nat.succ n0)) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n0))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n9)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n9) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n9) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) → (((∃ n13 : Nat, (n9 = (n13 + n13))) → (((∃ n13 : Nat, (((Nat.succ (n10 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n10 + n12))))) ∧ ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + n11)))))) ∧ (((∃ n13 : Nat, (n9 = (n13 + n13))) → False) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n10)))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (n11 + n12)))))))))))))))) → (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + n6)))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n7)))) → ((((∃ n9 : Nat, (((Nat.succ n0) + n9) = n1)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = n0)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = n0) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) → (((∃ n9 : Nat, (n1 = (n9 + n9))) → (n6 = (n7 + n8))) ∧ (((∃ n9 : Nat, (n1 = (n9 + n9))) → False) → (n7 = (n6 + n8)))))))))))))))))))))) :=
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
