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
* 83 6
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 14 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
s 83
+ 100 2
* 100 6
s 102
= 101 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 83
= 14 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
s 1
+ 117 2
= 118 33
imp 119 10
all 120
imp 121 10
* 1 4
s 123
= 25 124
imp 125 10
all 126
imp 127 10
v n5
* 2 124
+ 130 14
= 129 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 128 136
imp 137 10
* 117 4
s 139
= 32 140
imp 141 10
all 142
imp 143 10
* 2 140
+ 145 6
= 129 146
imp 147 10
all 148
imp 149 10
imp 150 10
imp 144 151
imp 152 10
+ 14 6
s 154
+ 155 2
s 117
* 157 4
s 158
= 156 159
imp 160 10
all 161
imp 162 10
* 2 159
+ 164 154
= 129 165
imp 166 10
all 167
imp 168 10
imp 169 10
imp 163 170
imp 171 10
imp 153 172
imp 138 173
imp 122 174
all 175
all 176
all 177
imp 23 10
imp 178 179
imp 180 10
imp 181 10
imp 116 182
imp 183 10
imp 184 10
imp 99 185
imp 186 10
imp 187 10
all 188
imp 189 10
imp 190 10
all 191
imp 192 10
imp 193 10
all 194
imp 195 10
all 196
= 101 86
imp 198 10
all 199
imp 200 10
+ 91 83
= 14 202
imp 203 10
all 204
imp 205 10
imp 206 10
imp 201 207
imp 208 10
* 24 6
s 210
+ 211 2
s 24
* 213 0
s 214
= 212 215
imp 216 10
all 217
imp 218 10
* 2 215
+ 220 210
= 4 221
imp 222 10
all 223
imp 224 10
imp 225 10
imp 219 226
imp 227 10
imp 64 228
imp 30 229
all 230
all 231
imp 232 179
imp 233 10
imp 234 10
imp 209 235
imp 236 10
imp 237 10
all 238
imp 239 10
imp 240 10
all 241
imp 242 10
imp 243 10
all 244
imp 245 10
all 246
* 83 4
s 248
= 84 249
imp 250 10
all 251
imp 252 10
* 2 249
+ 254 82
= 129 255
imp 256 10
all 257
imp 258 10
imp 259 10
imp 253 260
imp 261 10
s 40
= 118 263
imp 264 10
all 265
imp 266 10
imp 267 174
all 268
all 269
all 270
s 129
s 272
* 273 6
s 274
= 3 275
imp 276 10
all 277
imp 278 10
* 2 275
+ 280 0
= 14 281
imp 282 10
all 283
imp 284 10
imp 285 10
imp 279 286
imp 287 10
imp 288 10
imp 271 289
imp 290 10
imp 291 10
imp 116 292
imp 293 10
imp 294 10
imp 99 295
imp 296 10
imp 297 10
all 298
imp 299 10
imp 300 10
all 301
imp 302 10
= 3 26
imp 304 10
all 305
imp 306 10
* 1 33
s 308
= 25 309
imp 310 10
all 311
imp 312 10
* 2 309
+ 314 14
= 40 315
imp 316 10
all 317
imp 318 10
imp 319 10
imp 313 320
imp 321 10
= 118 40
imp 323 10
all 324
imp 325 10
imp 326 174
all 327
all 328
all 329
* 272 6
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
imp 330 346
imp 347 10
imp 348 10
imp 116 349
imp 350 10
imp 351 10
imp 99 352
imp 353 10
imp 354 10
all 355
imp 356 10
imp 357 10
all 358
imp 359 10
* 117 33
s 361
= 156 362
imp 363 10
all 364
imp 365 10
* 2 362
+ 367 154
= 40 368
imp 369 10
all 370
imp 371 10
imp 372 10
imp 366 373
imp 374 10
imp 360 375
imp 322 376
imp 307 377
all 378
all 379
all 380
+ 6 83
= 382 2
imp 381 383
imp 303 384
imp 138 385
imp 262 386
all 387
all 388
all 389
all 390
all 391
= 32 124
imp 393 10
all 394
imp 395 10
+ 130 6
= 129 397
imp 398 10
all 399
imp 400 10
imp 401 10
imp 396 402
imp 403 10
+ 0 129
s 405
+ 406 2
= 407 129
imp 408 10
all 409
imp 410 10
= 2 82
imp 411 412
+ 129 2
= 414 405
imp 415 10
all 416
imp 417 10
+ 40 0
+ 26 40
= 419 420
v n11
v n13
+ 422 423
= 25 424
imp 425 10
all 426
imp 427 10
imp 428 229
all 429
all 430
+ 272 2
v n9
+ 433 422
s 434
* 435 6
s 436
= 432 437
imp 438 10
all 439
imp 440 10
* 2 437
+ 442 129
= 14 443
imp 444 10
all 445
imp 446 10
imp 447 10
imp 441 448
imp 449 10
imp 450 10
imp 431 451
imp 452 10
imp 453 10
imp 209 454
imp 455 10
imp 456 10
all 457
imp 458 10
imp 459 10
all 460
imp 461 10
= 25 423
imp 463 10
all 464
imp 465 10
imp 466 229
all 467
all 468
+ 5 2
s 422
* 471 6
s 472
= 470 473
imp 474 10
all 475
imp 476 10
* 2 473
+ 478 4
= 14 479
imp 480 10
all 481
imp 482 10
imp 483 10
imp 477 484
imp 485 10
imp 486 10
imp 469 487
imp 488 10
imp 489 10
imp 209 490
imp 491 10
imp 492 10
all 493
imp 494 10
imp 495 10
all 496
imp 497 10
= 25 40
imp 499 10
all 500
imp 501 10
imp 502 229
all 503
all 504
s 26
* 506 6
s 507
= 3 508
imp 509 10
all 510
imp 511 10
* 2 508
+ 513 0
= 14 514
imp 515 10
all 516
imp 517 10
imp 518 10
imp 512 519
imp 520 10
imp 521 10
imp 505 522
imp 523 10
imp 524 10
imp 209 525
imp 526 10
imp 527 10
all 528
imp 529 10
imp 530 10
all 531
imp 532 10
* 6 2
* 534 4
= 535 14
imp 536 10
imp 533 537
imp 538 10
imp 539 10
imp 498 540
imp 541 10
imp 542 10
imp 462 543
imp 544 10
imp 545 10
imp 421 546
imp 547 10
imp 548 10
all 549
imp 550 10
imp 551 10
all 552
imp 553 10
imp 554 10
all 555
imp 556 10
imp 557 10
all 558
imp 559 10
imp 418 560
imp 561 10
imp 413 562
imp 563 10
imp 564 375
imp 322 565
imp 307 566
all 567
all 568
all 569
+ 0 14
s 571
+ 572 2
= 573 24
imp 574 10
all 575
imp 576 10
imp 577 412
= 25 571
imp 579 10
all 580
imp 581 10
+ 272 0
+ 26 129
= 583 584
v n10
+ 422 586
= 25 587
imp 588 10
all 589
imp 590 10
imp 591 229
all 592
all 593
+ 433 40
s 595
* 596 6
s 597
= 432 598
imp 599 10
all 600
imp 601 10
* 2 598
+ 603 129
= 14 604
imp 605 10
all 606
imp 607 10
imp 608 10
imp 602 609
imp 610 10
imp 611 10
imp 594 612
imp 613 10
imp 614 10
imp 209 615
imp 616 10
imp 617 10
all 618
imp 619 10
imp 620 10
all 621
imp 622 10
s 586
= 25 624
imp 625 10
all 626
imp 627 10
imp 628 229
all 629
all 630
s 263
* 632 6
s 633
= 470 634
imp 635 10
all 636
imp 637 10
* 2 634
+ 639 4
= 14 640
imp 641 10
all 642
imp 643 10
imp 644 10
imp 638 645
imp 646 10
imp 647 10
imp 631 648
imp 649 10
imp 650 10
imp 209 651
imp 652 10
imp 653 10
all 654
imp 655 10
imp 656 10
all 657
imp 658 10
imp 659 540
imp 660 10
imp 661 10
imp 623 662
imp 663 10
imp 664 10
imp 585 665
imp 666 10
imp 667 10
all 668
imp 669 10
imp 670 10
all 671
imp 672 10
imp 673 10
all 674
imp 675 10
imp 676 10
all 677
imp 678 10
imp 582 679
imp 680 10
imp 578 681
imp 682 10
imp 570 683
imp 404 684
imp 262 685
all 686
all 687
all 688
all 689
all 690
imp 691 10
imp 392 692
imp 693 10
imp 694 10
imp 247 695
imp 696 10
imp 697 10
imp 197 698
imp 699 10
imp 700 10
imp 81 701
imp 702 10"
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
* 51 5
s 732
= 231 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 0
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
s 51
+ 747 1
* 747 5
s 749
= 748 750
imp 751 89
all 752
imp 753 89
* 1 750
+ 755 51
= 17 756
imp 757 89
all 758
imp 759 89
imp 760 89
imp 754 761
imp 762 89
s 298
+ 764 1
= 765 0
imp 766 89
all 767
imp 768 89
* 764 127
s 770
= 7 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 5
= 379 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
s 18
+ 785 1
s 764
* 787 127
s 788
= 786 789
imp 790 89
all 791
imp 792 89
* 1 789
+ 794 18
= 379 795
imp 796 89
all 797
imp 798 89
imp 799 89
imp 793 800
imp 801 89
imp 784 802
imp 484 803
imp 769 804
all 805
all 806
all 807
imp 746 89
imp 808 809
imp 810 89
imp 811 89
imp 763 812
imp 813 89
imp 814 89
imp 746 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 89
all 821
imp 822 89
= 765 51
imp 824 89
all 825
imp 826 89
imp 827 804
all 828
all 829
all 830
imp 763 89
imp 831 832
imp 833 89
imp 834 89
imp 763 835
imp 836 89
imp 837 89
imp 746 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
* 168 705
s 847
= 7 848
imp 849 89
all 850
imp 851 89
v n9
* 1 848
+ 854 5
= 853 855
imp 856 89
all 857
imp 858 89
imp 859 89
imp 852 860
imp 861 89
imp 862 543
imp 526 863
all 864
all 865
= 169 112
imp 867 89
all 868
imp 869 89
= 379 658
imp 871 89
all 872
imp 873 89
imp 874 89
imp 656 875
imp 876 89
imp 877 543
imp 870 878
imp 866 879
all 880
all 881
all 882
all 883
all 884
all 885
all 886
s 534
= 765 888
imp 889 89
all 890
imp 891 89
imp 892 804
all 893
all 894
all 895
s 576
* 897 5
s 898
= 680 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 112
= 17 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
imp 912 89
imp 896 913
imp 914 89
imp 915 89
imp 763 916
imp 917 89
imp 918 89
imp 746 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
= 765 705
imp 928 89
all 929
imp 930 89
imp 931 804
all 932
all 933
all 934
* 578 5
s 936
= 680 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 112
= 17 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
imp 950 89
imp 935 951
imp 952 89
imp 953 89
imp 763 954
imp 955 89
imp 956 89
imp 746 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
s 705
s 966
= 765 967
imp 968 89
all 969
imp 970 89
imp 971 804
all 972
all 973
all 974
+ 112 127
s 976
+ 977 1
s 578
s 979
* 980 5
s 981
= 978 982
imp 983 89
all 984
imp 985 89
* 1 982
+ 987 976
= 17 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 986 993
imp 994 89
imp 995 89
imp 975 996
imp 997 89
imp 998 89
imp 763 999
imp 1000 89
imp 1001 89
imp 746 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 965 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 927 1016
all 1017
all 1018
imp 927 89
all 1020
imp 1021 89
all 1022
= 765 534
imp 1024 89
all 1025
imp 1026 89
imp 1027 804
all 1028
all 1029
all 1030
imp 694 89
imp 1031 1032
imp 1033 89
imp 1034 89
imp 763 1035
imp 1036 89
imp 1037 89
imp 746 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
all 1049
= 748 733
imp 1051 89
all 1052
imp 1053 89
+ 738 51
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1054 1060
imp 1061 89
= 169 0
imp 1063 89
all 1064
imp 1065 89
* 168 5
s 1067
+ 1068 1
s 168
* 1070 112
s 1071
= 1069 1072
imp 1073 89
all 1074
imp 1075 89
* 1 1072
+ 1077 1067
= 127 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1076 1083
imp 1084 89
imp 340 1085
imp 1066 1086
all 1087
all 1088
imp 1062 89
imp 1089 1090
imp 1091 89
imp 1092 89
imp 1062 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 698 1086
all 1102
all 1103
imp 1104 1032
imp 1105 89
imp 1106 89
imp 1062 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
s 527
= 169 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 1086
all 1121
all 1122
* 576 112
s 1124
+ 1125 1
= 1126 899
imp 1127 89
all 1128
imp 1129 89
+ 904 1124
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1130 1136
imp 1137 89
imp 1138 89
imp 1123 1139
imp 1140 89
imp 1141 89
imp 1062 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1115 1150
all 1151
all 1152
imp 1115 89
all 1154
imp 1155 89
all 1156
= 680 750
imp 1158 89
all 1159
imp 1160 89
+ 755 112
= 17 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 1169 89
imp 831 1170
imp 1171 89
imp 1172 89
imp 763 1173
imp 1174 89
imp 1175 89
imp 746 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
= 1 51
imp 1184 1185
all 1186
= 680 733
imp 1188 89
all 1189
imp 1190 89
+ 738 112
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1191 1197
imp 1198 89
imp 1199 89
imp 808 1200
imp 1201 89
imp 1202 89
imp 763 1203
imp 1204 89
imp 1205 89
imp 746 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 191
all 1215
s 888
= 765 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 804
all 1222
all 1223
all 1224
s 897
* 1226 5
s 1227
= 680 1228
imp 1229 89
all 1230
imp 1231 89
* 1 1228
+ 1233 112
= 17 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1232 1239
imp 1240 89
imp 1241 89
imp 1225 1242
imp 1243 89
imp 1244 89
imp 763 1245
imp 1246 89
imp 1247 89
imp 746 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
= 765 853
imp 1257 89
all 1258
imp 1259 89
imp 1260 804
all 1261
all 1262
all 1263
* 1116 5
s 1265
= 577 1266
imp 1267 89
all 1268
imp 1269 89
* 1 1266
+ 1271 127
= 17 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1279 89
imp 1264 1280
imp 1281 89
imp 1282 89
imp 763 1283
imp 1284 89
imp 1285 89
imp 746 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
s 853
= 765 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 804
all 1300
all 1301
all 1302
s 1116
* 1304 5
s 1305
= 680 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 112
= 17 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
imp 1319 89
imp 1303 1320
imp 1321 89
imp 1322 89
imp 763 1323
imp 1324 89
imp 1325 89
imp 746 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
= 17 8
imp 1335 89
imp 1334 1336
imp 1337 89
imp 1338 89
imp 1294 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1256 1347
all 1348
all 1349
= 577 937
imp 1351 89
all 1352
imp 1353 89
+ 942 127
= 17 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1354 1360
imp 1361 89
imp 1362 89
imp 935 1363
imp 1364 89
imp 1365 89
imp 763 1366
imp 1367 89
imp 1368 89
imp 746 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 965 104
imp 1377 1378
all 1379
all 1380
= 765 966
imp 1382 89
all 1383
imp 1384 89
imp 1385 804
all 1386
all 1387
all 1388
* 979 5
s 1390
= 577 1391
imp 1392 89
all 1393
imp 1394 89
* 1 1391
+ 1396 127
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1395 1402
imp 1403 89
imp 1404 89
imp 1389 1405
imp 1406 89
imp 1407 89
imp 763 1408
imp 1409 89
imp 1410 89
imp 746 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
= 680 1391
imp 1420 89
all 1421
imp 1422 89
+ 1396 112
= 17 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1423 1429
imp 1430 89
imp 1431 89
imp 1389 1432
imp 1433 89
imp 1434 89
imp 763 1435
imp 1436 89
imp 1437 89
imp 746 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 104
imp 1419 1447
all 1448
all 1449
imp 1450 89
imp 1381 1451
imp 1452 89
all 1453
all 1381
+ 127 112
s 1456
+ 1457 1
= 1458 982
imp 1459 89
all 1460
imp 1461 89
+ 987 1456
= 17 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1462 1468
imp 1469 89
imp 1470 89
imp 975 1471
imp 1472 89
imp 1473 89
imp 763 1474
imp 1475 89
imp 1476 89
imp 746 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1446 1485
imp 1377 1486
all 1487
all 1488
all 1489
+ 578 1
= 1491 1266
imp 1492 89
all 1493
imp 1494 89
+ 1271 379
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
imp 1503 89
imp 1264 1504
imp 1505 89
imp 1506 89
imp 763 1507
imp 1508 89
imp 1509 89
imp 746 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
= 577 1306
imp 1519 89
all 1520
imp 1521 89
+ 1311 127
= 17 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1522 1528
imp 1529 89
imp 1530 89
imp 1303 1531
imp 1532 89
imp 1533 89
imp 763 1534
imp 1535 89
imp 1536 89
imp 746 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
s 1295
= 765 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 804
all 1551
all 1552
all 1553
s 1304
* 1555 5
s 1556
= 680 1557
imp 1558 89
all 1559
imp 1560 89
* 1 1557
+ 1562 112
= 17 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1561 1568
imp 1569 89
imp 1570 89
imp 1554 1571
imp 1572 89
imp 1573 89
imp 763 1574
imp 1575 89
imp 1576 89
imp 746 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
= 1 18
imp 1585 1586
imp 1545 1587
imp 1518 1588
all 1589
all 1590
all 1591
all 1592
* 51 127
s 1594
= 231 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 0
= 379 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
= 680 527
imp 1609 89
all 1610
imp 1611 89
* 298 534
s 1613
= 169 1614
imp 1615 89
all 1616
imp 1617 89
* 1 1614
+ 1619 17
= 705 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1618 1625
imp 1626 89
* 764 534
s 1628
= 786 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 18
= 705 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
imp 965 1642
imp 1627 1643
imp 1612 1644
all 1645
all 1646
all 1647
+ 5 51
= 1649 1
imp 1648 1650
imp 1446 1651
imp 484 1652
imp 1608 1653
all 1654
all 1655
all 1656
all 1657
all 1658
= 0 0
imp 186 1660
= 1456 379
v n10
= 169 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 1086
all 1668
all 1669
* 966 5
s 1671
= 1491 1672
imp 1673 89
all 1674
imp 1675 89
* 1 1672
+ 1677 379
= 17 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1676 1683
imp 1684 89
imp 1685 89
imp 1670 1686
imp 1687 89
imp 1688 89
imp 1062 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
= 169 853
imp 1698 89
all 1699
imp 1700 89
imp 1701 1086
all 1702
all 1703
* 888 5
s 1705
= 577 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 127
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
imp 1704 1720
imp 1721 89
imp 1722 89
imp 1062 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
= 169 705
imp 1732 89
all 1733
imp 1734 89
imp 1735 1086
all 1736
all 1737
= 680 1266
imp 1739 89
all 1740
imp 1741 89
+ 1271 112
= 17 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1742 1748
imp 1749 89
imp 1750 89
imp 1738 1751
imp 1752 89
imp 1753 89
imp 1062 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
* 59 0
= 1763 17
imp 1764 89
imp 1762 1765
imp 1766 89
imp 1767 89
imp 1731 1768
imp 1769 89
imp 1770 89
imp 1697 1771
imp 1772 89
imp 1773 89
imp 1662 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 204 1788
imp 1789 89
imp 1661 1790
imp 1791 89
imp 186 1792
all 1793
all 1794
+ 379 112
= 1796 527
v n11
= 169 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 1086
all 1803
all 1804
* 1295 5
s 1806
= 1491 1807
imp 1808 89
all 1809
imp 1810 89
* 1 1807
+ 1812 379
= 17 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1811 1818
imp 1819 89
imp 1820 89
imp 1805 1821
imp 1822 89
imp 1823 89
imp 1062 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
= 577 1672
imp 1833 89
all 1834
imp 1835 89
+ 1677 127
= 17 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1836 1842
imp 1843 89
imp 1844 89
imp 1670 1845
imp 1846 89
imp 1847 89
imp 1062 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
* 59 127
= 1857 17
+ 888 1
= 1859 527
imp 1860 89
all 1861
imp 1862 89
= 127 0
imp 1863 1864
+ 527 1
= 1866 534
imp 1867 89
all 1868
imp 1869 89
+ 853 112
= 1871 1663
v n15
= 169 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 1086
all 1878
all 1879
v n13
s 1881
* 1882 5
s 1883
= 1491 1884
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
imp 1880 1898
imp 1899 89
imp 1900 89
imp 1062 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
v n14
= 169 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 1086
all 1915
all 1916
v n12
s 1918
* 1919 5
s 1920
= 577 1921
imp 1922 89
all 1923
imp 1924 89
* 1 1921
+ 1926 127
= 17 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1925 1932
imp 1933 89
imp 1934 89
imp 1917 1935
imp 1936 89
imp 1937 89
imp 1062 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
* 59 705
= 1947 17
imp 1948 89
imp 1762 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1953 89
imp 1954 89
imp 1909 1955
imp 1956 89
imp 1957 89
imp 1872 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1870 1972
imp 1973 89
imp 1865 1974
imp 1975 89
imp 1858 1976
imp 1762 1977
imp 1856 1978
imp 1832 1979
imp 1797 1980
all 1981
all 1982
all 1983
all 1984
all 1985
all 1986
all 1987
= 7 0
imp 1989 89
all 1990
imp 1991 89
= 51 0
imp 1992 1993
+ 0 112
= 1995 127
= 1491 1706
imp 1997 89
all 1998
imp 1999 89
+ 1711 379
= 17 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 2000 2006
imp 2007 89
imp 2008 89
imp 1704 2009
imp 2010 89
imp 2011 89
imp 1062 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
= 577 733
imp 2021 89
all 2022
imp 2023 89
+ 738 127
= 17 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2024 2030
imp 2031 89
imp 2032 89
imp 1089 2033
imp 2034 89
imp 2035 89
imp 1062 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
* 59 51
= 2045 17
imp 2046 89
imp 1762 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
imp 2052 89
imp 2020 2053
imp 2054 89
imp 2055 89
imp 1996 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 97 2070
imp 2071 89
imp 1994 2072
imp 2073 89
all 2074
imp 186 89
imp 2076 204
all 2077
all 2078
imp 1089 1200
imp 2080 89
imp 2081 89
imp 1062 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 1185
all 2091
imp 1123 913
imp 2093 89
imp 2094 89
imp 1062 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
= 169 534
imp 2104 89
all 2105
imp 2106 89
imp 2107 1086
all 2108
all 2109
imp 2110 951
imp 2111 89
imp 2112 89
imp 1062 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
* 168 1
= 5 2122
imp 2123 89
imp 2121 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2103 2129
all 2130
all 2131
imp 2110 1363
imp 2133 89
imp 2134 89
imp 1062 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2121 104
imp 2143 2144
all 2145
all 2146
all 2147
imp 1762 1858
imp 1856 2149
imp 1832 2150
imp 1797 2151
imp 1976 2152
all 2153
all 2154
all 2155
all 2156
all 2157
all 2158
all 2159
+ 298 17
= 2161 127
= 1491 127
imp 2163 89
all 2164
imp 2165 89
= 5 0
imp 2166 2167
= 128 379
imp 2169 89
all 2170
imp 2171 89
+ 534 112
= 2173 705
= 169 1881
imp 2175 89
all 2176
imp 2177 89
imp 2178 1086
all 2179
all 2180
s 1798
* 2182 5
s 2183
= 1491 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 379
= 17 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
imp 2197 89
imp 2181 2198
imp 2199 89
imp 2200 89
imp 1062 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
= 169 1918
imp 2210 89
all 2211
imp 2212 89
imp 2213 1086
all 2214
all 2215
s 1663
* 2217 5
s 2218
= 577 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 127
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
imp 2232 89
imp 2216 2233
imp 2234 89
imp 2235 89
imp 1062 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
* 59 379
= 2245 17
imp 2246 89
imp 1762 2247
imp 2248 89
imp 2249 89
imp 2244 2250
imp 2251 89
imp 2252 89
imp 2209 2253
imp 2254 89
imp 2255 89
imp 2174 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2172 2270
imp 2271 89
imp 2168 2272
imp 2273 89
= 1491 576
imp 2275 89
all 2276
imp 2277 89
imp 2278 191
= 577 379
imp 2280 89
all 2281
imp 2282 89
+ 888 112
= 2284 705
= 169 1919
imp 2286 89
all 2287
imp 2288 89
imp 2289 1086
all 2290
all 2291
s 2217
* 2293 5
s 2294
= 577 2295
imp 2296 89
all 2297
imp 2298 89
* 1 2295
+ 2300 127
= 17 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2299 2306
imp 2307 89
imp 2308 89
imp 2292 2309
imp 2310 89
imp 2311 89
imp 1062 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 1858 89
imp 1762 2321
imp 2322 89
imp 2323 89
imp 2320 2324
imp 2325 89
imp 2326 89
imp 2209 2327
imp 2328 89
imp 2329 89
imp 2285 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2283 2344
imp 2345 89
imp 2279 2346
imp 2347 89
+ 979 1
= 2349 576
imp 2350 89
all 2351
imp 2352 89
imp 2353 216
= 2284 966
= 169 1882
imp 2356 89
all 2357
imp 2358 89
imp 2359 1086
all 2360
all 2361
s 2182
* 2363 5
s 2364
= 1491 2365
imp 2366 89
all 2367
imp 2368 89
* 1 2365
+ 2370 379
= 17 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2369 2376
imp 2377 89
imp 2378 89
imp 2362 2379
imp 2380 89
imp 2381 89
imp 1062 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
+ 379 127
* 59 2391
= 2392 17
imp 2393 89
imp 1762 2394
imp 2395 89
imp 2396 89
imp 2320 2397
imp 2398 89
imp 2399 89
imp 2390 2400
imp 2401 89
imp 2402 89
imp 2355 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 582 2417
imp 2418 89
imp 2354 2419
imp 2420 89
imp 2348 2421
imp 2274 2422
imp 2162 2423
all 2424
all 2425
all 2426
all 2427
all 2428
imp 1115 244
all 2430
all 2431
= 680 17
imp 2433 89
all 2434
imp 2435 89
imp 2436 191
imp 1856 2324
imp 2438 89
imp 2439 89
imp 1832 2440
imp 2441 89
imp 2442 89
imp 1797 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 390 2457
imp 2458 89
imp 2437 2459
imp 2460 89
imp 2461 191
imp 2436 2462
all 2463
all 2464
all 2465
= 577 112
imp 2467 89
all 2468
imp 2469 89
imp 2470 2167
= 113 127
imp 2472 89
all 2473
imp 2474 89
+ 527 112
= 2476 534
= 1491 2219
imp 2478 89
all 2479
imp 2480 89
+ 2224 379
= 17 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2481 2487
imp 2488 89
imp 2489 89
imp 2216 2490
imp 2491 89
imp 2492 89
imp 1062 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
= 577 1807
imp 2502 89
all 2503
imp 2504 89
+ 1812 127
= 17 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2505 2511
imp 2512 89
imp 2513 89
imp 1805 2514
imp 2515 89
imp 2516 89
imp 1062 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 2250
imp 2526 89
imp 2527 89
imp 2501 2528
imp 2529 89
imp 2530 89
imp 2477 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2475 2545
imp 2546 89
imp 2471 2547
imp 2548 89
imp 2470 191
imp 2525 2324
imp 2551 89
imp 2552 89
imp 2501 2553
imp 2554 89
imp 2555 89
imp 2477 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2475 2570
imp 2571 89
imp 2550 2572
imp 2573 89
imp 2574 104
imp 2549 2575
all 2576
all 2577
all 2578
all 2579
imp 180 1993
= 1456 127
imp 1731 2050
imp 2583 89
imp 2584 89
imp 2020 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 92 2602
imp 2603 89
imp 2581 2604
imp 2605 89
all 2606
= 577 298
imp 2608 89
all 2609
imp 2610 89
imp 2611 191
= 680 127
imp 2613 89
all 2614
imp 2615 89
+ 1116 112
= 2617 534
= 169 2182
imp 2619 89
all 2620
imp 2621 89
imp 2622 1086
all 2623
all 2624
* 1546 5
s 2626
= 577 2627
imp 2628 89
all 2629
imp 2630 89
* 1 2627
+ 2632 127
= 17 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2631 2638
imp 2639 89
imp 2640 89
imp 2625 2641
imp 2642 89
imp 2643 89
imp 1062 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 2324
imp 2653 89
imp 2654 89
imp 2501 2655
imp 2656 89
imp 2657 89
imp 2618 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2616 2672
imp 2673 89
imp 2612 2674
imp 2675 89
+ 897 1
= 2677 298
imp 2678 89
all 2679
imp 2680 89
imp 2681 216
= 680 576
imp 2683 89
all 2684
imp 2685 89
= 2617 888
= 1491 2295
imp 2688 89
all 2689
imp 2690 89
+ 2300 379
= 17 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2691 2697
imp 2698 89
imp 2699 89
imp 2292 2700
imp 2701 89
imp 2702 89
imp 1062 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2652 2397
imp 2712 89
imp 2713 89
imp 2711 2714
imp 2715 89
imp 2716 89
imp 2687 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2686 2731
imp 2732 89
imp 2682 2733
imp 2734 89
imp 2676 2735
imp 2549 2736
all 2737
all 2738
all 2739
all 2740
imp 2461 89
all 2742
imp 2743 89
all 2744
all 2745
+ 112 379
s 2747
+ 2748 1
= 2749 379
imp 2750 89
all 2751
imp 2752 89
imp 2753 191
+ 379 1
= 2755 2747
imp 2756 89
all 2757
imp 2758 89
+ 705 112
+ 527 705
= 2760 2761
+ 1798 1881
= 169 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 1086
all 2768
all 2769
+ 853 1798
s 2771
* 2772 5
s 2773
= 1491 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 379
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
imp 2787 89
imp 2770 2788
imp 2789 89
imp 2790 89
imp 1062 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
= 577 2184
imp 2800 89
all 2801
imp 2802 89
+ 2189 127
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2803 2809
imp 2810 89
imp 2811 89
imp 2181 2812
imp 2813 89
imp 2814 89
imp 1062 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 2324
imp 2824 89
imp 2825 89
imp 2799 2826
imp 2827 89
imp 2828 89
imp 2762 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2759 2843
imp 2844 89
imp 2754 2845
imp 2846 89
imp 2847 1642
imp 1627 2848
imp 1612 2849
all 2850
all 2851
all 2852
+ 112 17
s 2854
+ 2855 1
= 2856 168
imp 2857 89
all 2858
imp 2859 89
imp 2860 191
= 169 2854
imp 2862 89
all 2863
imp 2864 89
+ 578 112
+ 527 379
= 2866 2867
+ 1798 1663
= 169 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 1086
all 2874
all 2875
+ 853 705
s 2877
* 2878 5
s 2879
= 1491 2880
imp 2881 89
all 2882
imp 2883 89
* 1 2880
+ 2885 379
= 17 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2884 2891
imp 2892 89
imp 2893 89
imp 2876 2894
imp 2895 89
imp 2896 89
imp 1062 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
= 169 2217
imp 2906 89
all 2907
imp 2908 89
imp 2909 1086
all 2910
all 2911
* 967 5
s 2913
= 577 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 127
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 89
imp 2912 2928
imp 2929 89
imp 2930 89
imp 1062 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 2324
imp 2940 89
imp 2941 89
imp 2905 2942
imp 2943 89
imp 2944 89
imp 2868 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2865 2959
imp 2960 89
imp 2861 2961
imp 2962 89
imp 2853 2963
imp 639 2964
imp 1608 2965
all 2966
all 2967
all 2968
all 2969
all 2970
imp 2971 89
imp 1659 2972
imp 2973 89
imp 2974 89
imp 1157 2975
imp 2976 89
imp 2977 89
imp 1050 2978
imp 2979 89
hyp
mp 731 2981 2981
mp 1050 2981 2981
mp 1157 2981 2981
mp 1659 2981 2981
mp 2971 2985 2981
intro 2986
mp 2974 2984 2987
intro 2988
mp 2977 2983 2989
intro 2990
mp 2980 2982 2991
intro 2992
intro 2993
+ 17 127
s 2995
+ 2996 1
= 2997 576
imp 2998 89
all 2999
imp 3000 89
imp 3001 191
= 577 2995
imp 3003 89
all 3004
imp 3005 89
+ 379 534
= 2284 3007
+ 1663 1918
= 169 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 1086
all 3014
all 3015
+ 705 1663
s 3017
* 3018 5
s 3019
= 1491 3020
imp 3021 89
all 3022
imp 3023 89
* 1 3020
+ 3025 379
= 17 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3024 3031
imp 3032 89
imp 3033 89
imp 3016 3034
imp 3035 89
imp 3036 89
imp 1062 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 2327
imp 3046 89
imp 3047 89
imp 3008 3048
imp 3049 89
imp 3050 89
all 3051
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
imp 3006 3062
imp 3063 89
imp 3002 3064
imp 3065 89
imp 543 3066
all 3067
imp 378 3068
all 3069
* 576 379
s 3071
= 7 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 5
= 527 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
= 1458 298
imp 3086 89
all 3087
imp 3088 89
imp 3089 191
= 680 1456
imp 3091 89
all 3092
imp 3093 89
+ 534 527
= 2617 3095
+ 1918 1798
= 169 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 1086
all 3102
all 3103
+ 1663 853
s 3105
* 3106 5
s 3107
= 1491 3108
imp 3109 89
all 3110
imp 3111 89
* 1 3108
+ 3113 379
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3112 3119
imp 3120 89
imp 3121 89
imp 3104 3122
imp 3123 89
imp 3124 89
imp 1062 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 2655
imp 3134 89
imp 3135 89
imp 3096 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3094 3150
imp 3151 89
imp 3090 3152
imp 3153 89
imp 3085 3154
= 113 112
imp 3156 89
all 3157
imp 3158 89
spec 3069 17 2981
spec 92 17 2981
mp 3159 3160 3161
spec 3155 1 3162
mp 639 3163 2981
intro 3164
= 7 127
imp 3166 89
all 3167
imp 3168 89
* 1070 527
s 3170
= 7 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 5
= 534 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
+ 168 127
s 3185
+ 3186 1
= 3187 576
imp 3188 89
all 3189
imp 3190 89
imp 3191 191
= 577 3185
imp 3193 89
all 3194
imp 3195 89
+ 578 534
= 2284 3197
+ 2217 1918
= 169 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 1086
all 3204
all 3205
+ 966 1663
s 3207
* 3208 5
s 3209
= 1491 3210
imp 3211 89
all 3212
imp 3213 89
* 1 3210
+ 3215 379
= 17 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3214 3221
imp 3222 89
imp 3223 89
imp 3206 3224
imp 3225 89
imp 3226 89
imp 1062 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 2327
imp 3236 89
imp 3237 89
imp 3198 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3196 3252
imp 3253 89
imp 3192 3254
imp 3255 89
imp 3184 3256
all 3257
imp 3169 3258
imp 3069 3259
all 3260
= 2 112
imp 3262 89
all 3263
imp 3264 89
* 51 379
s 3266
= 7 3267
imp 3268 89
all 3269
imp 3270 89
* 1 3267
+ 3272 5
= 527 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3271 3278
imp 3279 89
s 1995
+ 3281 1
= 3282 298
imp 3283 89
all 3284
imp 3285 89
imp 3286 191
= 680 1995
imp 3288 89
all 3289
imp 3290 89
+ 0 527
= 2617 3292
+ 0 1798
= 169 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 1086
all 3299
all 3300
+ 0 853
s 3302
* 3303 5
s 3304
= 1491 3305
imp 3306 89
all 3307
imp 3308 89
* 1 3305
+ 3310 379
= 17 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3309 3316
imp 3317 89
imp 3318 89
imp 3301 3319
imp 3320 89
imp 3321 89
imp 1062 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 2655
imp 3331 89
imp 3332 89
imp 3293 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3291 3347
imp 3348 89
imp 3287 3349
imp 3350 89
imp 3280 3351
all 3352
imp 3265 3353
ind 3069
+ 0 127
s 3356
+ 3357 1
= 3358 576
imp 3359 89
all 3360
imp 3361 89
imp 3362 191
= 577 3356
imp 3364 89
all 3365
imp 3366 89
+ 0 534
= 2284 3368
+ 0 1918
= 169 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 1086
all 3375
all 3376
+ 0 1663
s 3378
* 3379 5
s 3380
= 1491 3381
imp 3382 89
all 3383
imp 3384 89
* 1 3381
+ 3386 379
= 17 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3385 3392
imp 3393 89
imp 3394 89
imp 3377 3395
imp 3396 89
imp 3397 89
imp 1062 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 2327
imp 3407 89
imp 3408 89
imp 3369 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3367 3423
imp 3424 89
imp 3363 3425
imp 3426 89
= 1 5
= 231 3267
imp 3429 89
all 3430
imp 3431 89
+ 3272 0
= 527 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3432 3438
imp 3439 89
* 51 527
s 3441
= 169 3442
imp 3443 89
all 3444
imp 3445 89
* 1 3442
+ 3447 17
= 534 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3446 3453
imp 3454 89
= 7 3442
imp 3456 89
all 3457
imp 3458 89
+ 3447 5
= 534 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3459 3465
imp 3466 89
imp 3467 104
imp 3455 3468
* 51 534
s 3470
= 169 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 17
= 705 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
= 7 3471
imp 3485 89
all 3486
imp 3487 89
+ 3476 5
= 705 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 3488 3494
imp 3495 89
imp 3496 104
imp 3484 3497
all 3498
* 298 705
s 3500
= 169 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 17
= 853 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
= 7 3501
imp 3515 89
all 3516
imp 3517 89
+ 3506 5
= 853 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 3526 104
imp 3514 3527
all 3528
all 3529
= 1663 477
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 475 3535
imp 3536 89
= 1663 632
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 631 3542
imp 3543 89
imp 3544 104
imp 3537 3545
all 3546
all 3547
all 3548
spec 645 379 2981
spec 3549 127 3550
spec 3530 0 3551
spec 3499 1 3552
spec 3469 0 3553
mp 3280 3554 2981
mp 3440 3555 2981
refl 1
law 3557
subst 3428 1 0 3556 3558
= 7 576
imp 3560 89
all 3561
imp 3562 89
imp 3563 1660
= 577 5
imp 3565 89
all 3566
imp 3567 89
= 2284 127
imp 2320 1768
imp 3570 89
imp 3571 89
imp 2020 3572
imp 3573 89
imp 3574 89
imp 3569 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3568 3589
imp 3590 89
imp 3564 3591
imp 3592 89
+ 0 17
= 1 1995
spec 3 17 2981
refl 3594
law 3597
subst 3595 3594 17 3596 3598
= 680 298
imp 3600 89
all 3601
imp 3602 89
imp 3568 1660
= 1456 534
imp 2501 1771
imp 3606 89
imp 3607 89
imp 3605 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 378 3622
imp 3623 89
imp 3604 3624
imp 3625 89
imp 3568 3626
spec 1794 17 2981
spec 3627 168 3628
spec 92 168 2981
mp 3603 3629 3630
subst 3593 17 3594 3599 3631
subst 3427 0 1 3559 3632
intro 3633
gen 3634
intro 3635
mp 3354 3355 3636
= 7 1614
imp 3638 89
all 3639
imp 3640 89
+ 1619 5
= 705 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 3641 3647
imp 3648 89
imp 3649 89
all 3650
imp 862 89
all 3652
imp 3653 89
= 1663 333
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 322 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
all 3664
spec 350 527 2981
spec 3665 379 3666
spec 3654 5 3667
+ 298 379
s 3669
+ 3670 1
= 3671 578
imp 3672 89
all 3673
imp 3674 89
imp 3675 2167
= 1491 3669
imp 3677 89
all 3678
imp 3679 89
+ 966 112
+ 1116 705
= 3681 3682
+ 2182 1881
= 169 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 1086
all 3689
all 3690
+ 1295 1798
s 3692
* 3693 5
s 3694
= 1491 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 379
= 17 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
imp 3708 89
imp 3691 3709
imp 3710 89
imp 3711 89
imp 1062 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
= 577 2365
imp 3721 89
all 3722
imp 3723 89
+ 2370 127
= 17 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
imp 3732 89
imp 2362 3733
imp 3734 89
imp 3735 89
imp 1062 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 2250
imp 3745 89
imp 3746 89
imp 3720 3747
imp 3748 89
imp 3749 89
imp 3683 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3680 3764
imp 3765 89
imp 3676 3766
imp 3767 89
+ 127 527
s 3769
+ 3770 1
= 3771 527
imp 3772 89
all 3773
imp 3774 89
imp 3775 191
= 1866 3769
imp 3777 89
all 3778
imp 3779 89
+ 534 853
= 1871 3781
+ 1918 1910
= 169 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 1086
all 3788
all 3789
s 3009
* 3791 5
s 3792
= 1491 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 379
= 17 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
imp 3806 89
imp 3790 3807
imp 3808 89
imp 3809 89
imp 1062 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 1946 2324
imp 3819 89
imp 3820 89
imp 3818 3821
imp 3822 89
imp 3823 89
imp 3782 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3780 3838
imp 3839 89
imp 3776 3840
imp 3841 89
imp 3842 89
all 3843
s 3007
+ 3845 1
= 3846 17
imp 3847 89
all 3848
imp 3849 89
imp 3850 191
= 25 3007
imp 3852 89
all 3853
imp 3854 89
= 1796 3017
+ 1881 1873
= 169 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 1086
all 3862
all 3863
s 2763
* 3865 5
s 3866
= 1491 3867
imp 3868 89
all 3869
imp 3870 89
* 1 3867
+ 3872 379
= 17 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3871 3878
imp 3879 89
imp 3880 89
imp 3864 3881
imp 3882 89
imp 3883 89
imp 1062 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 2440
imp 3893 89
imp 3894 89
imp 3856 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3855 3909
imp 3910 89
imp 3851 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
spec 2745 2995 2981
spec 3916 127 3917
+ 576 527
s 3919
+ 3920 1
= 3921 1116
imp 3922 89
all 3923
imp 3924 89
= 17 0
imp 3925 3926
+ 1116 1
= 3928 3919
imp 3929 89
all 3930
imp 3931 89
+ 1295 112
+ 888 853
= 3933 3934
+ 1919 1910
= 169 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 1086
all 3941
all 3942
s 3199
* 3944 5
s 3945
= 1491 3946
imp 3947 89
all 3948
imp 3949 89
* 1 3946
+ 3951 379
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3950 3957
imp 3958 89
imp 3959 89
imp 3943 3960
imp 3961 89
imp 3962 89
imp 1062 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
s 1910
= 169 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 1086
all 3977
all 3978
s 1919
* 3980 5
s 3981
= 577 3982
imp 3983 89
all 3984
imp 3985 89
* 1 3982
+ 3987 127
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3986 3993
imp 3994 89
imp 3995 89
imp 3979 3996
imp 3997 89
imp 3998 89
imp 1062 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
* 59 527
= 4008 17
imp 4009 89
imp 1762 4010
imp 4011 89
imp 4012 89
imp 4007 4013
imp 4014 89
imp 4015 89
imp 3971 4016
imp 4017 89
imp 4018 89
imp 3935 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 3932 4033
imp 4034 89
imp 3927 4035
imp 4036 89
s 3197
+ 4038 1
= 4039 888
imp 4040 89
all 4041
imp 4042 89
imp 4043 191
= 1859 3197
imp 4045 89
all 4046
imp 4047 89
+ 2217 112
= 4049 3207
+ 1882 1873
= 169 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 1086
all 4056
all 4057
s 3684
* 4059 5
s 4060
= 1491 4061
imp 4062 89
all 4063
imp 4064 89
* 1 4061
+ 4066 379
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4065 4072
imp 4073 89
imp 4074 89
imp 4058 4075
imp 4076 89
imp 4077 89
imp 1062 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
s 1873
= 169 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 1086
all 4092
all 4093
s 1882
* 4095 5
s 4096
= 577 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 127
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
imp 4110 89
imp 4094 4111
imp 4112 89
imp 4113 89
imp 1062 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 2324
imp 4123 89
imp 4124 89
imp 4086 4125
imp 4126 89
imp 4127 89
imp 4050 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4048 4142
imp 4143 89
imp 4044 4144
imp 4145 89
+ 5 17
= 4147 1
* 897 705
s 4149
= 680 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 112
= 853 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
= 786 4150
imp 4164 89
all 4165
imp 4166 89
+ 4155 18
= 853 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
* 979 853
s 4176
= 2856 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 2854
= 1663 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
= 7 4177
imp 4191 89
all 4192
imp 4193 89
+ 4182 5
= 1663 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4194 4200
imp 4201 89
= 18 1
imp 4202 4203
imp 4190 4204
* 1304 1663
s 4206
= 169 4207
imp 4208 89
all 4209
imp 4210 89
* 1 4207
+ 4212 17
= 1798 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4211 4218
imp 4219 89
= 7 4207
imp 4221 89
all 4222
imp 4223 89
+ 4212 5
= 1798 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4224 4230
imp 4231 89
imp 4232 104
imp 4220 4233
all 4234
* 298 1798
s 4236
= 169 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 17
= 1918 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
= 7 4237
imp 4251 89
all 4252
imp 4253 89
+ 4242 5
= 1918 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4254 4260
imp 4261 89
imp 4262 104
imp 4250 4263
all 4264
all 4265
= 1881 477
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 475 4271
imp 4272 89
= 1881 632
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 631 4278
imp 4279 89
imp 4280 104
imp 4273 4281
all 4282
all 4283
all 4284
spec 645 705 2981
spec 4285 534 4286
spec 4266 298 4287
spec 4235 8 4288
spec 4205 17 4289
* 576 705
s 4291
= 169 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 17
= 853 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
= 577 534
imp 4306 89
all 4307
imp 4308 89
= 1491 705
imp 4310 89
all 4311
imp 4312 89
* 578 853
s 4314
= 680 4315
imp 4316 89
all 4317
imp 4318 89
* 1 4315
+ 4320 112
= 1663 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4319 4326
imp 4327 89
= 3846 534
imp 4329 89
all 4330
imp 4331 89
imp 4332 191
+ 534 1
= 4334 3007
imp 4335 89
all 4336
imp 4337 89
+ 1663 112
= 4339 3017
= 577 1884
imp 4341 89
all 4342
imp 4343 89
+ 1889 127
= 17 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4344 4350
imp 4351 89
imp 4352 89
imp 1880 4353
imp 4354 89
imp 4355 89
imp 1062 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 2324
imp 4365 89
imp 4366 89
imp 3892 4367
imp 4368 89
imp 4369 89
imp 4340 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4338 4384
imp 4385 89
imp 4333 4386
imp 4387 89
s 135
+ 4389 1
= 4390 4177
imp 4391 89
all 4392
imp 4393 89
+ 4182 135
= 1663 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4388 4402
imp 4328 4403
imp 4313 4404
= 3928 853
imp 4406 89
all 4407
imp 4408 89
* 1116 1663
s 4410
= 169 4411
imp 4412 89
all 4413
imp 4414 89
* 1 4411
+ 4416 17
= 1798 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4415 4422
imp 4423 89
s 2761
+ 4425 1
= 4426 705
imp 4427 89
all 4428
imp 4429 89
imp 4430 191
+ 705 1
= 4432 2761
imp 4433 89
all 4434
imp 4435 89
+ 1798 112
= 4437 2771
v n16
+ 1910 4439
= 169 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 1086
all 4445
all 4446
s 3783
* 4448 5
s 4449
= 1491 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 379
= 17 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
imp 4463 89
imp 4447 4464
imp 4465 89
imp 4466 89
imp 1062 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
= 169 4439
imp 4476 89
all 4477
imp 4478 89
imp 4479 1086
all 4480
all 4481
* 3972 5
s 4483
= 577 4484
imp 4485 89
all 4486
imp 4487 89
* 1 4484
+ 4489 127
= 17 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4488 4495
imp 4496 89
imp 4497 89
imp 4482 4498
imp 4499 89
imp 4500 89
imp 1062 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 2324
imp 4510 89
imp 4511 89
imp 4475 4512
imp 4513 89
imp 4514 89
imp 4438 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4436 4529
imp 4530 89
imp 4431 4531
imp 4532 89
= 786 4207
imp 4534 89
all 4535
imp 4536 89
+ 4212 18
= 1798 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4537 4543
imp 4544 89
imp 4533 4545
imp 4424 4546
imp 4409 4547
all 4548
= 680 1663
imp 4550 89
all 4551
imp 4552 89
+ 112 853
s 4554
+ 4555 1
= 4556 853
imp 4557 89
all 4558
imp 4559 89
imp 4560 191
+ 853 1
= 4562 4554
imp 4563 89
all 4564
imp 4565 89
+ 1918 112
+ 527 1918
= 4567 4568
v n17
+ 1798 4570
= 169 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 1086
all 4576
all 4577
+ 853 1873
s 4579
* 4580 5
s 4581
= 1491 4582
imp 4583 89
all 4584
imp 4585 89
* 1 4582
+ 4587 379
= 17 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
imp 4595 89
imp 4578 4596
imp 4597 89
imp 4598 89
imp 1062 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
= 169 4570
imp 4608 89
all 4609
imp 4610 89
imp 4611 1086
all 4612
all 4613
* 4087 5
s 4615
= 577 4616
imp 4617 89
all 4618
imp 4619 89
* 1 4616
+ 4621 127
= 17 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4620 4627
imp 4628 89
imp 4629 89
imp 4614 4630
imp 4631 89
imp 4632 89
imp 1062 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 2324
imp 4642 89
imp 4643 89
imp 4607 4644
imp 4645 89
imp 4646 89
imp 4569 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4566 4661
imp 4662 89
imp 4561 4663
imp 4664 89
* 764 1798
s 4666
= 786 4667
imp 4668 89
all 4669
imp 4670 89
* 1 4667
+ 4672 18
= 1918 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4671 4678
imp 4679 89
imp 4665 4680
imp 4250 4681
imp 4553 4682
all 4683
all 4684
spec 4685 112 2981
spec 4549 5 4686
spec 4405 1 4687
mp 4309 4688 2981
mp 4305 4689 2981
mp 3842 4690 2981
mp 4175 4290 4691
mp 4163 4692 2981
= 25 42
spec 15 5 2981
spec 4694 1 4695
refl 8
law 4697
subst 1586 8 13 4696 4698
subst 4148 8 17 4693 4699
= 7 888
imp 4701 89
all 4702
imp 4703 89
= 4147 0
imp 4704 4705
= 1859 5
imp 4707 89
all 4708
imp 4709 89
= 4049 127
+ 379 527
* 59 4712
= 4713 17
imp 4714 89
imp 1762 4715
imp 4716 89
imp 4717 89
imp 4122 4718
imp 4719 89
imp 4720 89
imp 2020 4721
imp 4722 89
imp 4723 89
imp 4711 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4710 4738
imp 4739 89
imp 4706 4740
imp 4741 89
= 3770 1
+ 51 2747
= 1 3919
= 3919 1
+ 51 112
+ 4747 379
+ 51 127
+ 4749 1
+ 51 128
= 4750 4751
+ 51 5
+ 4753 1
+ 51 8
= 4754 4755
all 4756
spec 23 51 2981
spec 4757 112 4758
spec 4752 379 4759
+ 1 527
= 3919 4761
= 576 1
+ 112 51
+ 1 127
= 128 4765
spec 15 112 2981
spec 4766 51 4767
+ 127 51
= 1 4769
= 4769 1
+ 112 0
s 4772
+ 127 0
s 4774
= 4775 193
add0 112
law 4777
refl 4773
law 4779
subst 4776 4772 112 4778 4780
addS 112 0
law 4782
subst 4771 4773 298 4781 4783
refl 4764
law 4785
subst 4770 4764 298 4784 4786
subst 4763 4764 4747 4768 4787
refl 3669
law 4789
subst 4762 298 4747 4788 4790
subst 4746 4748 4744 4760 4791
subst 4745 3669 4744 4792 4790
+ 2747 51
+ 3769 51
= 4795 1
+ 51 379
+ 112 4797
+ 127 231
= 4799 4751
+ 379 8
+ 5 2755
= 4801 4802
all 4803
spec 34 112 2981
spec 4804 51 4805
spec 4800 379 4806
+ 379 51
+ 112 4808
+ 527 51
+ 127 4810
= 4811 128
= 1866 4761
spec 15 379 2981
spec 4813 51 4814
refl 4809
law 4816
subst 4812 4808 4797 4815 4817
+ 3769 1
+ 127 1866
= 4819 4820
+ 490 1
= 4822 4801
all 4823
spec 23 112 2981
spec 4824 379 4825
spec 4821 51 4826
subst 4796 4809 4798 4818 4827
subst 4796 4798 4744 4807 4828
= 1 4795
+ 2747 0
s 4831
+ 3769 0
s 4833
= 4834 193
add0 2747
law 4836
refl 4832
law 4838
subst 4835 4831 2747 4837 4839
addS 2747 0
law 4841
subst 4796 4832 2748 4840 4842
refl 4794
law 4844
subst 4830 4794 2748 4843 4845
subst 4743 4794 4744 4829 4846
subst 4743 4744 3669 4793 4847
= 3771 1116
imp 4849 89
all 4850
imp 4851 89
imp 4852 2167
= 3928 3769
imp 4854 89
all 4855
imp 4856 89
= 3933 3781
imp 4007 2250
imp 4859 89
imp 4860 89
imp 3818 4861
imp 4862 89
imp 4863 89
imp 4858 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4857 4878
imp 4879 89
imp 4853 4880
imp 4881 89
imp 4332 2167
imp 4364 2250
imp 4884 89
imp 4885 89
imp 3892 4886
imp 4887 89
imp 4888 89
imp 4340 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4338 4903
imp 4904 89
imp 4883 4905
imp 4906 89
= 3846 888
imp 4908 89
all 4909
imp 4910 89
imp 4911 191
= 1859 3007
imp 4913 89
all 4914
imp 4915 89
= 4049 3017
imp 3892 4125
imp 4918 89
imp 4919 89
imp 4917 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4916 4934
imp 4935 89
imp 4912 4936
imp 4937 89
s 3845
+ 4939 1
= 4940 888
imp 4941 89
all 4942
imp 4943 89
imp 4944 216
= 1859 3845
imp 4946 89
all 4947
imp 4948 89
= 4049 3018
s 3857
= 169 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 1086
all 4956
all 4957
s 3865
* 4959 5
s 4960
= 1491 4961
imp 4962 89
all 4963
imp 4964 89
* 1 4961
+ 4966 379
= 17 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4965 4972
imp 4973 89
imp 4974 89
imp 4958 4975
imp 4976 89
imp 4977 89
imp 1062 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4122 2397
imp 4987 89
imp 4988 89
imp 4986 4989
imp 4990 89
imp 4991 89
imp 4950 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 4949 5006
imp 5007 89
imp 4945 5008
imp 5009 89
imp 4938 5010
imp 4907 5011
imp 4430 2167
imp 4509 2250
imp 5014 89
imp 5015 89
imp 4475 5016
imp 5017 89
imp 5018 89
imp 4438 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 4436 5033
imp 5034 89
imp 5013 5035
imp 5036 89
= 4426 966
imp 5038 89
all 5039
imp 5040 89
imp 5041 191
+ 966 1
= 5043 2761
imp 5044 89
all 5045
imp 5046 89
+ 2182 112
= 5048 2771
s 4439
= 169 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 1086
all 5055
all 5056
s 3972
* 5058 5
s 5059
= 577 5060
imp 5061 89
all 5062
imp 5063 89
* 1 5060
+ 5065 127
= 17 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 5064 5071
imp 5072 89
imp 5073 89
imp 5057 5074
imp 5075 89
imp 5076 89
imp 1062 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 2324
imp 5086 89
imp 5087 89
imp 4475 5088
imp 5089 89
imp 5090 89
imp 5049 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5047 5105
imp 5106 89
imp 5042 5107
imp 5108 89
s 4425
+ 5110 1
= 5111 966
imp 5112 89
all 5113
imp 5114 89
imp 5115 216
= 5043 4425
imp 5117 89
all 5118
imp 5119 89
= 5048 2772
s 4440
= 169 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 1086
all 5127
all 5128
s 4448
* 5130 5
s 5131
= 1491 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 379
= 17 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
imp 5145 89
imp 5129 5146
imp 5147 89
imp 5148 89
imp 1062 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5085 2397
imp 5158 89
imp 5159 89
imp 5157 5160
imp 5161 89
imp 5162 89
imp 5121 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5120 5177
imp 5178 89
imp 5116 5179
imp 5180 89
imp 5109 5181
imp 5037 5182
all 5183
s 3781
+ 5185 1
= 5186 112
imp 5187 89
all 5188
imp 5189 89
imp 5190 2167
= 113 3781
imp 5192 89
all 5193
imp 5194 89
= 2476 3009
+ 1873 4570
= 169 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 1086
all 5202
all 5203
* 4951 5
s 5205
= 1491 5206
imp 5207 89
all 5208
imp 5209 89
* 1 5206
+ 5211 379
= 17 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5210 5217
imp 5218 89
imp 5219 89
imp 5204 5220
imp 5221 89
imp 5222 89
imp 1062 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 2528
imp 5232 89
imp 5233 89
imp 5196 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5195 5248
imp 5249 89
imp 5191 5250
imp 5251 89
= 5186 298
imp 5253 89
all 5254
imp 5255 89
imp 5256 191
= 680 3781
imp 5258 89
all 5259
imp 5260 89
= 2617 3009
imp 5231 2655
imp 5263 89
imp 5264 89
imp 5262 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5261 5279
imp 5280 89
imp 5257 5281
imp 5282 89
s 5185
+ 5284 1
= 5285 298
imp 5286 89
all 5287
imp 5288 89
imp 5289 216
= 680 5185
imp 5291 89
all 5292
imp 5293 89
= 2617 3791
s 5197
= 169 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 1086
all 5301
all 5302
s 4951
* 5304 5
s 5305
= 1491 5306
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
imp 1062 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 2714
imp 5332 89
imp 5333 89
imp 5295 5334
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
imp 5294 5348
imp 5349 89
imp 5290 5350
imp 5351 89
imp 5283 5352
imp 5252 5353
all 5354
all 5355
spec 2740 2747 2981
spec 5356 379 5357
spec 5184 1 5358
spec 5012 5 5359
mp 3842 5360 2981
= 7 4315
imp 5362 89
all 5363
imp 5364 89
+ 4320 5
= 1663 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5365 5371
imp 5372 89
imp 5373 4938
= 128 534
imp 5375 89
all 5376
imp 5377 89
= 128 576
imp 5379 89
all 5380
imp 5381 89
= 2755 578
imp 5383 89
all 5384
imp 5385 89
= 1491 5
imp 5387 89
all 5388
imp 5389 89
= 2755 5
imp 5391 89
all 5392
imp 5393 89
imp 5390 5394
imp 5386 5395
= 1866 17
imp 5397 89
all 5398
imp 5399 89
= 1866 5
imp 5401 89
all 5402
imp 5403 89
imp 108 5404
imp 5400 5405
all 5406
spec 125 112 2981
spec 5407 298 5408
spec 5396 527 5409
spec 102 112 2981
mp 5382 5410 5411
mp 4309 5412 2981
mp 5378 2981 5413
spec 5374 5 5414
mp 4305 5415 2981
mp 4882 5361 5416
subst 4742 2748 3669 4848 5417
subst 4146 13 17 4700 5418
mp 4037 2981 5419
intro 5420
gen 5421
mp 3844 3918 5422
intro 5423
dne 5424
mp 3768 2981 5425
intro 5426
gen 5427
mp 3651 3668 5428
intro 5429
dne 5430
intro 5431
gen 5432
intro 5433
intro 5434
gen 5435
mp 3261 3637 5436
mp 3070 3165 5437
intro 5438
intro 5439
intro 5440
gen 5441
gen 5442
gen 5443
gen 5444
gen 5445
mp 2971 2994 5446
intro 5447
= 765 17
imp 5449 89
all 5450
imp 5451 89
imp 5452 191
= 25 298
imp 5454 89
all 5455
imp 5456 89
= 1796 1116
= 1491 2627
imp 5459 89
all 5460
imp 5461 89
+ 2632 379
= 17 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5462 5468
imp 5469 89
imp 5470 89
imp 2625 5471
imp 5472 89
imp 5473 89
imp 1062 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 2440
imp 5483 89
imp 5484 89
imp 5458 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5457 5499
imp 5500 89
imp 5453 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
all 5506
imp 2745 5507
all 5508
imp 240 191
= 25 0
imp 5511 89
all 5512
imp 5513 89
= 1796 0
= 1491 733
imp 5516 89
all 5517
imp 5518 89
+ 738 379
= 17 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5519 5525
imp 5526 89
imp 5527 89
imp 1089 5528
imp 5529 89
imp 5530 89
imp 1062 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 2440
imp 5540 89
imp 5541 89
imp 5515 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5514 5556
imp 5557 89
imp 5510 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
all 5563
ind 2745
imp 244 1660
imp 216 89
all 5567
imp 5568 89
= 1456 0
imp 5539 1771
imp 5571 89
imp 5572 89
imp 5570 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5569 5587
imp 5588 89
imp 5566 5589
imp 5590 89
spec 5561 0 2981
imp 244 5591
spec 1794 0 2981
spec 5593 1 5594
= 0 1
imp 5596 89
imp 5597 244
imp 97 5598
spec 210 0 2981
spec 5599 1 5600
spec 97 1 2981
mp 97 5601 5602
refl 0
law 5604
subst 191 0 1 2981 5605
mp 191 2981 5606
intro 5607
mp 5597 5603 5608
mp 244 5595 5609
mp 5591 5592 5610
intro 5611
mp 5563 2981 5612
intro 5613
imp 244 1993
imp 5539 2585
imp 5616 89
imp 5617 89
imp 5570 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5569 5632
imp 5633 89
imp 5615 5634
imp 5635 89
spec 5561 51 2981
subst 3428 1 0 2981 3558
spec 2074 0 2981
subst 5636 0 1 5638 5639
mp 5636 5637 5640
intro 5641
mp 5563 2981 5642
intro 5643
mp 192 5614 5644
intro 5645
dne 5646
gen 5647
mp 5564 5565 5648
spec 198 1 2981
mp 192 5650 2981
= 2677 112
imp 5652 89
all 5653
imp 5654 89
imp 5655 191
= 113 576
imp 5657 89
all 5658
imp 5659 89
= 2476 888
imp 2711 2553
imp 5662 89
imp 5663 89
imp 5661 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5660 5678
imp 5679 89
imp 5656 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
= 577 17
imp 5686 89
all 5687
imp 5688 89
imp 5689 191
= 25 127
imp 5691 89
all 5692
imp 5693 89
= 1796 534
imp 2501 2440
imp 5696 89
imp 5697 89
imp 5695 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5694 5712
imp 5713 89
imp 5690 5714
imp 5715 89
imp 5716 89
all 5717
= 1491 17
imp 5719 89
all 5720
imp 5721 89
imp 5722 191
= 25 379
imp 5724 89
all 5725
imp 5726 89
= 1796 705
imp 2209 2440
imp 5729 89
imp 5730 89
imp 5728 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5727 5745
imp 5746 89
imp 5723 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
spec 5752 1 2981
= 2349 127
imp 5754 89
all 5755
imp 5756 89
imp 5757 191
= 128 578
imp 5759 89
all 5760
imp 5761 89
= 2173 966
imp 2244 2324
imp 5764 89
imp 5765 89
imp 2390 5766
imp 5767 89
imp 5768 89
imp 5763 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5762 5783
imp 5784 89
imp 5758 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
= 1491 298
imp 5791 89
all 5792
imp 5793 89
imp 5794 191
= 680 379
imp 5796 89
all 5797
imp 5798 89
= 2617 705
imp 2209 2655
imp 5801 89
imp 5802 89
imp 5800 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5799 5817
imp 5818 89
imp 5795 5819
imp 5820 89
imp 5821 89
all 5822
= 3928 17
imp 5824 89
all 5825
imp 5826 89
imp 5827 191
= 25 527
imp 5829 89
all 5830
imp 5831 89
= 1796 853
= 1491 1921
imp 5834 89
all 5835
imp 5836 89
+ 1926 379
= 17 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5837 5843
imp 5844 89
imp 5845 89
imp 1917 5846
imp 5847 89
imp 5848 89
imp 1062 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 2440
imp 5858 89
imp 5859 89
imp 5833 5860
imp 5861 89
imp 5862 89
all 5863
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
imp 5832 5874
imp 5875 89
imp 5828 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
spec 5881 6 2981
+ 1304 1
= 5883 379
imp 5884 89
all 5885
imp 5886 89
imp 5887 191
= 2755 1116
imp 5889 89
all 5890
imp 5891 89
= 2760 1295
= 1491 3982
imp 5894 89
all 5895
imp 5896 89
+ 3987 379
= 17 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5897 5903
imp 5904 89
imp 5905 89
imp 3979 5906
imp 5907 89
imp 5908 89
imp 1062 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 2826
imp 5918 89
imp 5919 89
imp 5893 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5892 5934
imp 5935 89
imp 5888 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5757 216
imp 2244 2397
imp 5943 89
imp 5944 89
imp 2390 5945
imp 5946 89
imp 5947 89
imp 5763 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5762 5962
imp 5963 89
imp 5942 5964
imp 5965 89
spec 5939 8 2981
= 5883 5
imp 5968 89
all 5969
imp 5970 89
= 18 0
imp 5971 5972
= 8 1116
imp 5974 89
all 5975
imp 5976 89
= 1456 1295
* 59 2867
= 5979 17
imp 5980 89
imp 1762 5981
imp 5982 89
imp 5983 89
imp 1731 5984
imp 5985 89
imp 5986 89
imp 5917 5987
imp 5988 89
imp 5989 89
imp 5978 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 5977 6004
imp 6005 89
imp 5973 6006
imp 6007 89
= 1 127
refl 112
law 6010
subst 6009 112 168 2981 6011
= 1491 112
imp 6013 89
all 6014
imp 6015 89
imp 6016 2167
= 113 379
imp 6018 89
all 6019
imp 6020 89
= 2476 705
imp 2209 2528
imp 6023 89
imp 6024 89
imp 6022 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6021 6039
imp 6040 89
imp 6017 6041
imp 6042 89
= 3928 127
imp 6044 89
all 6045
imp 6046 89
imp 6047 3926
= 128 527
imp 6049 89
all 6050
imp 6051 89
= 2173 853
imp 2244 4013
imp 6054 89
imp 6055 89
imp 5857 6056
imp 6057 89
imp 6058 89
imp 6053 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6052 6073
imp 6074 89
imp 6048 6075
imp 6076 89
= 3928 576
imp 6078 89
all 6079
imp 6080 89
imp 6081 191
= 577 527
imp 6083 89
all 6084
imp 6085 89
= 2284 853
imp 5857 2327
imp 6088 89
imp 6089 89
imp 6087 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6086 6104
imp 6105 89
imp 6082 6106
imp 6107 89
= 5883 576
imp 6109 89
all 6110
imp 6111 89
imp 6112 5511
= 577 1116
imp 6114 89
all 6115
imp 6116 89
= 2284 1295
+ 527 127
* 59 6119
= 6120 17
imp 6121 89
imp 1762 6122
imp 6123 89
imp 6124 89
imp 2320 6125
imp 6126 89
imp 6127 89
imp 5917 6128
imp 6129 89
imp 6130 89
imp 6118 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6117 6145
imp 6146 89
imp 6113 6147
imp 6148 89
imp 6108 6149
imp 6077 6150
= 1859 379
imp 6152 89
all 6153
imp 6154 89
imp 6155 2167
= 2755 534
imp 6157 89
all 6158
imp 6159 89
= 2760 1663
imp 2823 2250
imp 6162 89
imp 6163 89
imp 1909 6164
imp 6165 89
imp 6166 89
imp 6161 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6160 6181
imp 6182 89
imp 6156 6183
imp 6184 89
= 1859 578
imp 6186 89
all 6187
imp 6188 89
imp 6189 191
= 1491 534
imp 6191 89
all 6192
imp 6193 89
= 3681 1663
imp 3744 2324
imp 6196 89
imp 6197 89
imp 1909 6198
imp 6199 89
imp 6200 89
imp 6195 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6194 6215
imp 6216 89
imp 6190 6217
imp 6218 89
+ 1217 1
= 6220 578
imp 6221 89
all 6222
imp 6223 89
imp 6224 216
= 1491 888
imp 6226 89
all 6227
imp 6228 89
= 3681 2217
= 1491 4097
imp 6231 89
all 6232
imp 6233 89
+ 4102 379
= 17 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 6242 89
imp 4094 6243
imp 6244 89
imp 6245 89
imp 1062 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 3744 2397
imp 6255 89
imp 6256 89
imp 6254 6257
imp 6258 89
imp 6259 89
imp 6230 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6229 6274
imp 6275 89
imp 6225 6276
imp 6277 89
imp 6219 6278
imp 6185 6279
all 6280
= 5043 112
imp 6282 89
all 6283
imp 6284 89
imp 6285 2167
= 113 705
imp 6287 89
all 6288
imp 6289 89
= 2476 1798
= 1491 4484
imp 6292 89
all 6293
imp 6294 89
+ 4489 379
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6295 6301
imp 6302 89
imp 6303 89
imp 4482 6304
imp 6305 89
imp 6306 89
imp 1062 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 2528
imp 6316 89
imp 6317 89
imp 6291 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6290 6332
imp 6333 89
imp 6286 6334
imp 6335 89
= 5043 298
imp 6337 89
all 6338
imp 6339 89
imp 6340 191
= 680 705
imp 6342 89
all 6343
imp 6344 89
= 2617 1798
imp 6315 2655
imp 6347 89
imp 6348 89
imp 6346 6349
imp 6350 89
imp 6351 89
all 6352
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
imp 6345 6363
imp 6364 89
imp 6341 6365
imp 6366 89
+ 967 1
= 6368 298
imp 6369 89
all 6370
imp 6371 89
imp 6372 216
= 680 966
imp 6374 89
all 6375
imp 6376 89
= 2617 2182
= 1491 5060
imp 6379 89
all 6380
imp 6381 89
+ 5065 379
= 17 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6382 6388
imp 6389 89
imp 6390 89
imp 5057 6391
imp 6392 89
imp 6393 89
imp 1062 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 2714
imp 6403 89
imp 6404 89
imp 6378 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6377 6419
imp 6420 89
imp 6373 6421
imp 6422 89
imp 6367 6423
imp 6336 6424
all 6425
all 6426
spec 2740 127 2981
spec 6427 17 6428
spec 6281 5 6429
spec 6151 1 6430
mp 6043 6431 2981
mp 5821 6432 2981
subst 6008 168 112 6012 6433
mp 5966 5967 6434
intro 6435
mp 5941 2981 6436
intro 6437
gen 6438
mp 5823 5882 6439
intro 6440
dne 6441
mp 5790 2981 6442
intro 6443
gen 6444
mp 5718 5753 6445
intro 6446
dne 6447
mp 5685 2981 6448
intro 6449
gen 6450
mp 196 5651 6451
intro 6452
dne 6453
mp 5506 2981 6454
intro 6455
+ 1070 1
= 6457 5
imp 6458 89
all 6459
imp 6460 89
imp 6461 1993
= 8 168
imp 6463 89
all 6464
imp 6465 89
= 1456 578
= 1491 2914
imp 6468 89
all 6469
imp 6470 89
+ 2919 379
= 17 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6471 6477
imp 6478 89
imp 6479 89
imp 2912 6480
imp 6481 89
imp 6482 89
imp 1062 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 2585
imp 6492 89
imp 6493 89
imp 6467 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6466 6508
imp 6509 89
imp 6462 6510
imp 6511 89
spec 5504 51 2981
= 765 5
imp 6514 89
all 6515
imp 6516 89
imp 6517 1993
= 8 298
imp 6519 89
all 6520
imp 6521 89
= 1456 1116
imp 5482 2585
imp 6524 89
imp 6525 89
imp 6523 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6522 6540
imp 6541 89
imp 6518 6542
imp 6543 89
spec 2074 6 2981
subst 6544 0 1 5638 6545
mp 6512 6513 6546
intro 6547
mp 5506 2981 6548
intro 6549
mp 192 6456 6550
intro 6551
dne 6552
gen 6553
intro 6554
gen 6555
mp 5509 5649 6556
mp 2746 5448 6557
intro 6558
imp 2470 89
= 112 17
imp 6561 89
= 17 112
imp 6563 89
= 112 1
imp 6565 89
imp 6566 3568
imp 650 6567
spec 210 17 2981
spec 6568 112 6569
imp 5390 89
= 8 379
imp 6572 89
all 6573
imp 6574 89
imp 6571 6575
spec 2078 112 2981
spec 6576 17 6577
mp 6560 6578 2981
mp 2475 6570 6579
= 1 112
refl 17
law 6582
subst 6581 17 112 2981 6583
mp 6561 2981 6584
intro 6585
mp 6564 6580 6586
imp 2353 5972
imp 2320 5984
imp 6589 89
imp 6590 89
imp 2390 6591
imp 6592 89
imp 6593 89
imp 2355 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 582 6608
imp 6609 89
imp 6588 6610
imp 6611 89
imp 2278 2167
imp 2320 2250
imp 6614 89
imp 6615 89
imp 2209 6616
imp 6617 89
imp 6618 89
imp 2285 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 2283 6633
imp 6634 89
imp 6613 6635
imp 6636 89
imp 2166 3926
imp 2209 6056
imp 6639 89
imp 6640 89
imp 2174 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 2172 6655
imp 6656 89
imp 6638 6657
imp 6658 89
+ 576 5
= 6660 379
= 3928 379
imp 6662 89
all 6663
imp 6664 89
= 112 0
imp 6665 6666
= 2755 527
imp 6668 89
all 6669
imp 6670 89
= 2760 853
* 59 534
= 6673 17
imp 6674 89
imp 1762 6675
imp 6676 89
imp 6677 89
imp 2823 6678
imp 6679 89
imp 6680 89
imp 5857 6681
imp 6682 89
imp 6683 89
imp 6672 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6671 6698
imp 6699 89
imp 6667 6700
imp 6701 89
= 3928 578
imp 6703 89
all 6704
imp 6705 89
imp 6706 191
= 1491 527
imp 6708 89
all 6709
imp 6710 89
= 3681 853
imp 5857 6198
imp 6713 89
imp 6714 89
imp 6712 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6711 6729
imp 6730 89
imp 6707 6731
imp 6732 89
= 5883 578
imp 6734 89
all 6735
imp 6736 89
= 113 0
imp 6737 6738
= 1491 1116
imp 6740 89
all 6741
imp 6742 89
= 3681 1295
+ 534 127
* 59 6745
= 6746 17
imp 6747 89
imp 1762 6748
imp 6749 89
imp 6750 89
imp 3744 6751
imp 6752 89
imp 6753 89
imp 5917 6754
imp 6755 89
imp 6756 89
imp 6744 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6743 6771
imp 6772 89
imp 6739 6773
imp 6774 89
imp 6733 6775
imp 6702 6776
imp 6661 6777
+ 578 17
= 6779 527
imp 1863 2167
imp 1946 2250
imp 6782 89
imp 6783 89
imp 1909 6784
imp 6785 89
imp 6786 89
imp 1872 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 1870 6801
imp 6802 89
imp 6781 6803
imp 6804 89
= 1859 1116
imp 6806 89
all 6807
imp 6808 89
imp 6809 191
= 3928 534
imp 6811 89
all 6812
imp 6813 89
= 3933 1663
imp 4007 2324
imp 6816 89
imp 6817 89
imp 1909 6818
imp 6819 89
imp 6820 89
imp 6815 6821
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
imp 6814 6835
imp 6836 89
imp 6810 6837
imp 6838 89
= 6220 1116
imp 6840 89
all 6841
imp 6842 89
imp 6843 216
= 3928 888
imp 6845 89
all 6846
imp 6847 89
= 3933 2217
imp 4007 2397
imp 6850 89
imp 6851 89
imp 6254 6852
imp 6853 89
imp 6854 89
imp 6849 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6848 6869
imp 6870 89
imp 6844 6871
imp 6872 89
imp 6839 6873
imp 6805 6874
imp 6780 6875
all 6876
+ 1116 17
= 6878 534
= 5043 534
imp 6880 89
all 6881
imp 6882 89
imp 6883 2167
= 4334 705
imp 6885 89
all 6886
imp 6887 89
= 4339 1798
imp 6315 4886
imp 6890 89
imp 6891 89
imp 6889 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6888 6906
imp 6907 89
imp 6884 6908
imp 6909 89
= 5043 888
imp 6911 89
all 6912
imp 6913 89
imp 6914 191
= 1859 705
imp 6916 89
all 6917
imp 6918 89
= 4049 1798
imp 6315 4125
imp 6921 89
imp 6922 89
imp 6920 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6919 6937
imp 6938 89
imp 6915 6939
imp 6940 89
= 6368 888
imp 6942 89
all 6943
imp 6944 89
imp 6945 216
= 1859 966
imp 6947 89
all 6948
imp 6949 89
= 4049 2182
imp 6402 4989
imp 6952 89
imp 6953 89
imp 6951 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6950 6968
imp 6969 89
imp 6946 6970
imp 6971 89
imp 6941 6972
imp 6910 6973
imp 6879 6974
all 6975
all 6976
= 2161 705
+ 1295 1
= 6979 127
imp 6980 89
all 6981
imp 6982 89
imp 6983 2167
= 128 853
imp 6985 89
all 6986
imp 6987 89
= 2173 1918
= 1491 4616
imp 6990 89
all 6991
imp 6992 89
+ 4621 379
= 17 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6993 6999
imp 7000 89
imp 7001 89
imp 4614 7002
imp 7003 89
imp 7004 89
imp 1062 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 2253
imp 7014 89
imp 7015 89
imp 6989 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 6988 7030
imp 7031 89
imp 6984 7032
imp 7033 89
= 6979 576
imp 7035 89
all 7036
imp 7037 89
imp 7038 191
= 577 853
imp 7040 89
all 7041
imp 7042 89
= 2284 1918
imp 7013 2327
imp 7045 89
imp 7046 89
imp 7044 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7043 7061
imp 7062 89
imp 7039 7063
imp 7064 89
+ 1546 1
= 7066 576
imp 7067 89
all 7068
imp 7069 89
imp 7070 216
= 577 1295
imp 7072 89
all 7073
imp 7074 89
= 2284 1919
s 4570
= 169 7077
imp 7078 89
all 7079
imp 7080 89
imp 7081 1086
all 7082
all 7083
s 4087
* 7085 5
s 7086
= 1491 7087
imp 7088 89
all 7089
imp 7090 89
* 1 7087
+ 7092 379
= 17 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7091 7098
imp 7099 89
imp 7100 89
imp 7084 7101
imp 7102 89
imp 7103 89
imp 1062 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 2400
imp 7113 89
imp 7114 89
imp 7076 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7075 7129
imp 7130 89
imp 7071 7131
imp 7132 89
imp 7065 7133
imp 7034 7134
imp 6978 7135
all 7136
all 7137
all 7138
spec 2428 127 2981
spec 7139 112 7140
spec 6977 1 7141
spec 6877 17 7142
spec 6778 5 7143
mp 2613 7144 2981
mp 6659 7145 2981
mp 6637 7146 2981
mp 6612 2981 7147
intro 7148
gen 7149
mp 2615 6587 7150
intro 7151
dne 7152
mp 2735 2981 7153
intro 7154
imp 2353 191
imp 2390 2327
imp 7157 89
imp 7158 89
imp 2355 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 582 7173
imp 7174 89
imp 7156 7175
imp 7176 89
= 13 51
= 1 17
= 680 112
imp 7180 89
all 7181
imp 7182 89
imp 7183 1993
= 2476 527
imp 2525 2050
imp 7186 89
imp 7187 89
imp 1832 7188
imp 7189 89
imp 7190 89
imp 7185 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 3159 7205
imp 7206 89
imp 7184 7207
imp 7208 89
imp 7183 2167
imp 1832 2528
imp 7211 89
imp 7212 89
imp 7185 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 3159 7227
imp 7228 89
imp 7210 7229
imp 7230 89
= 577 127
imp 7232 89
all 7233
imp 7234 89
imp 7235 3926
= 128 127
imp 7237 89
all 7238
imp 7239 89
= 2173 534
imp 2501 6056
imp 7242 89
imp 7243 89
imp 7241 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7240 7258
imp 7259 89
imp 7236 7260
imp 7261 89
imp 7235 191
imp 2501 5766
imp 7264 89
imp 7265 89
imp 7241 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7240 7280
imp 7281 89
imp 7263 7282
imp 7283 89
= 17 1
imp 7284 7285
imp 7262 7286
= 1491 379
imp 7288 89
all 7289
imp 7290 89
imp 7291 2167
= 2755 379
imp 7293 89
all 7294
imp 7295 89
= 2760 705
imp 2209 6164
imp 7298 89
imp 7299 89
imp 7297 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7296 7314
imp 7315 89
imp 7292 7316
imp 7317 89
imp 7291 191
imp 2209 2826
imp 7320 89
imp 7321 89
imp 7297 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7296 7336
imp 7337 89
imp 7319 7338
imp 7339 89
imp 7340 104
imp 7318 7341
all 7342
= 3928 112
imp 7344 89
all 7345
imp 7346 89
imp 7347 2167
= 113 527
imp 7349 89
all 7350
imp 7351 89
= 2476 853
imp 5857 2528
imp 7354 89
imp 7355 89
imp 7353 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7352 7370
imp 7371 89
imp 7348 7372
imp 7373 89
imp 7347 191
imp 5857 2553
imp 7376 89
imp 7377 89
imp 7353 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7352 7392
imp 7393 89
imp 7375 7394
imp 7395 89
imp 7396 104
imp 7374 7397
all 7398
all 7399
spec 2579 17 2981
spec 7400 17 7401
spec 7343 5 7402
spec 7287 51 7403
imp 3169 3926
= 2173 127
imp 2020 6056
imp 7407 89
imp 7408 89
imp 7406 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 650 7423
imp 7424 89
imp 7405 7425
imp 7426 89
subst 7427 112 17 2981 2981
mp 7231 7404 7428
spec 2606 17 2981
mp 7209 7429 7430
refl 5
law 7432
subst 7179 5 51 7431 7433
= 231 51
imp 2348 191
imp 2278 7436
imp 5878 191
imp 5827 7438
all 7439
spec 2465 112 2981
spec 7440 168 7441
spec 7437 1 7442
subst 6009 112 17 2981 6011
subst 3563 17 112 7444 3630
mp 2611 7443 7445
mp 2676 7446 2981
subst 3428 1 0 7447 3558
add0 51
law 7449
subst 7435 0 1 7448 7450
subst 7178 51 5 7434 7451
subst 1586 8 51 7452 4698
imp 3563 1993
imp 2320 2050
imp 7455 89
imp 7456 89
imp 2020 7457
imp 7458 89
imp 7459 89
imp 3569 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 3568 7474
imp 7475 89
imp 7454 7476
imp 7477 89
= 298 193
refl 168
law 7480
subst 7479 17 112 7444 7481
spec 2606 168 2981
subst 7478 168 298 7482 7483
subst 7177 51 8 7453 7484
mp 2735 2981 7485
intro 7486
mp 6562 7155 7487
intro 7488
dne 7489
mp 2735 2981 7490
intro 7491
= 13 0
imp 2166 191
imp 2209 5766
imp 7495 89
imp 7496 89
imp 2174 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 2172 7511
imp 7512 89
imp 7494 7513
imp 7514 89
imp 7515 191
imp 2166 7516
spec 7440 17 7441
spec 7517 5 7518
mp 2470 7519 2981
mp 2549 7520 2981
subst 7179 5 0 7521 7433
= 2 0
= 113 298
imp 7524 89
all 7525
imp 7526 89
imp 650 5390
imp 2166 7528
= 3928 5
imp 7530 89
all 7531
imp 7532 89
imp 108 7533
imp 5827 7534
all 7535
spec 125 298 2981
spec 7536 17 7537
spec 7529 168 7538
mp 2470 7539 2981
spec 102 17 2981
mp 7527 7540 7541
mp 2611 7443 7542
mp 2676 7543 2981
subst 3428 1 0 7544 3558
add0 0
law 7546
subst 7523 0 1 7545 7547
subst 7493 0 5 7522 7548
subst 1586 8 0 7549 4698
= 2349 5
imp 7551 89
all 7552
imp 7553 89
imp 7554 1660
= 8 578
imp 7556 89
all 7557
imp 7558 89
= 1456 966
imp 2390 1771
imp 7561 89
imp 7562 89
imp 7560 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7559 7577
imp 7578 89
imp 7555 7579
imp 7580 89
imp 7554 7581
spec 1794 298 2981
spec 7582 168 7583
= 2349 6
imp 7585 89
all 7586
imp 7587 89
imp 5390 7588
spec 175 298 2981
spec 7589 17 7590
mp 2470 7591 2981
mp 2681 7584 7592
subst 7177 0 8 7550 7593
mp 2735 2981 7594
intro 7595
mp 6560 7492 7596
intro 7597
dne 7598
intro 7599
intro 7600
gen 7601
gen 7602
gen 7603
gen 7604
mp 2741 6559 7605
intro 7606
spec 1156 1 2981
= 169 17
imp 7609 89
all 7610
imp 7611 89
imp 7612 1993
= 25 17
imp 7614 89
all 7615
imp 7616 89
= 1796 379
imp 1856 2050
imp 7619 89
imp 7620 89
imp 1697 7621
imp 7622 89
imp 7623 89
imp 7618 7624
imp 7625 89
imp 7626 89
all 7627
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
imp 7617 7638
imp 7639 89
imp 7613 7640
imp 7641 89
* 52 51
= 7643 1
+ 5 0
= 7645 5
+ 17 0
= 7647 17
= 2045 5
imp 7649 7209
imp 2090 7650
imp 2143 7651
imp 2143 7652
imp 7648 7653
= 4772 112
imp 1738 1504
imp 7656 89
imp 7657 89
imp 1062 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 1738 1280
imp 7667 89
imp 7668 89
imp 1062 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7235 1993
imp 2244 2050
imp 7679 89
imp 7680 89
imp 2501 7681
imp 7682 89
imp 7683 89
imp 7241 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7240 7698
imp 7699 89
imp 7678 7700
imp 7701 89
imp 2046 7702
imp 2090 7703
imp 7677 7704
imp 7666 7705
imp 7655 7706
all 7707
= 4774 127
imp 7291 1993
imp 2823 2050
imp 7711 89
imp 7712 89
imp 2209 7713
imp 7714 89
imp 7715 89
imp 7297 7716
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
imp 7727 89
all 7728
imp 7729 89
imp 7296 7730
imp 7731 89
imp 7710 7732
imp 7733 89
imp 2046 7734
imp 2090 7735
imp 1731 7736
imp 2020 7737
imp 7709 7738
all 7739
all 7740
= 3928 527
imp 7742 89
all 7743
imp 7744 89
imp 7745 1993
= 1866 527
imp 7747 89
all 7748
imp 7749 89
= 1871 853
imp 1946 2050
imp 7752 89
imp 7753 89
imp 5857 7754
imp 7755 89
imp 7756 89
imp 7751 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7750 7771
imp 7772 89
imp 7746 7773
imp 7774 89
imp 2046 7775
imp 1762 7776
imp 1856 7777
imp 1697 7778
imp 7618 7779
all 7780
all 7781
all 7782
= 1859 534
imp 7784 89
all 7785
imp 7786 89
imp 7787 1864
= 4334 534
imp 7789 89
all 7790
imp 7791 89
= 4339 1663
imp 4364 1952
imp 7794 89
imp 7795 89
imp 1909 7796
imp 7797 89
imp 7798 89
imp 7793 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7792 7813
imp 7814 89
imp 7788 7815
imp 7816 89
imp 1858 7817
imp 1762 7818
imp 2525 7819
imp 1832 7820
imp 7185 7821
all 7822
all 7823
all 7824
all 7825
= 5043 527
imp 7827 89
all 7828
imp 7829 89
imp 7830 1864
= 1866 705
imp 7832 89
all 7833
imp 7834 89
= 1871 1798
imp 6315 1955
imp 7837 89
imp 7838 89
imp 7836 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7835 7853
imp 7854 89
imp 7831 7855
imp 7856 89
imp 1858 7857
imp 1762 7858
imp 1856 7859
imp 2501 7860
imp 5695 7861
all 7862
all 7863
all 7864
all 7865
all 7866
spec 1987 5 2981
spec 7867 5 7868
spec 7826 51 7869
spec 7783 0 7870
spec 7741 1 7871
spec 7708 1 7872
spec 7654 51 7873
add0 5
law 7875
mp 7646 7874 7876
mp 1115 7877 2981
mp 1115 7878 2981
mp 1101 7879 2981
* 5 51
* 7881 51
= 7882 1
spec 53 1 2981
= 7882 52
refl 7643
law 7886
subst 7885 52 1 7884 7887
subst 7883 52 1 7884 7888
mp 7644 7880 7889
mp 7642 2981 7890
intro 7891
gen 7892
mp 1155 7608 7893
intro 7894
dne 7895
gen 7896
mp 2607 7607 7897
intro 7898
= 680 1672
imp 7900 89
all 7901
imp 7902 89
+ 1677 112
= 17 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7903 7909
imp 7910 89
imp 7911 89
imp 1670 7912
imp 7913 89
imp 7914 89
imp 1062 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
spec 1156 127 2981
= 127 112
imp 1762 89
all 7928
spec 1156 17 2981
= 379 127
= 69 193
imp 7932 89
all 7933
= 59 0
imp 7935 89
spec 198 59 2981
= 0 59
imp 244 5597
spec 189 0 2981
spec 7939 59 7940
= 231 148
imp 7942 89
all 7943
imp 7944 89
imp 244 7945
imp 508 7946
spec 251 5 2981
spec 7947 1 7948
= 680 2219
imp 7950 89
all 7951
imp 7952 89
+ 2224 112
= 17 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7953 7959
imp 7960 89
imp 7961 89
imp 2216 7962
imp 7963 89
imp 7964 89
imp 1062 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 244
spec 2431 527 2981
spec 7974 5 7975
mp 2525 7976 2981
mp 240 7949 7977
= 680 1706
imp 7979 89
all 7980
imp 7981 89
+ 1711 112
= 17 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 7982 7988
imp 7989 89
imp 7990 89
imp 1704 7991
imp 7992 89
imp 7993 89
imp 1062 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 244
spec 2431 112 2981
spec 8003 1 8004
mp 1762 8005 2981
mp 244 7978 8006
mp 248 7941 8007
= 1 69
refl 59
law 8010
subst 8009 59 0 2981 8011
mp 7938 8008 8012
intro 8013
mp 7936 7937 8014
= 527 379
* 527 193
* 379 193
= 8017 8018
* 534 193
= 8020 8017
= 534 527
imp 8021 8022
* 705 193
= 8024 221
= 705 5
imp 8025 8026
all 8027
spec 229 527 2981
spec 8028 379 8029
spec 8023 1 8030
* 534 1
* 527 1
= 8032 8033
* 534 363
= 8035 1
* 69 527
* 379 69
* 363 534
= 8039 1
= 127 1
* 69 379
* 363 527
= 8043 1
* 17 379
* 5 8045
* 527 363
= 1 8047
= 8047 1
* 5 17
* 379 8050
* 17 112
* 527 8052
= 8053 1
* 379 17
* 5 8055
* 527 112
* 17 8057
= 8058 70
* 1 527
= 8033 8060
spec 66 379 2981
spec 8061 17 8062
refl 8056
law 8064
subst 8059 8055 8045 8063 8065
* 5 379
* 8067 17
* 17 527
* 8069 1
* 17 8033
= 8070 8071
* 148 1
* 112 59
= 8073 8074
all 8075
spec 86 5 2981
spec 8076 379 8077
spec 8072 17 8078
* 379 5
* 8080 17
* 527 17
* 8082 112
* 1 112
= 8083 8084
spec 8061 5 8062
refl 8081
law 8087
subst 8085 8080 8067 8086 8088
= 1 8083
* 8082 1
* 527 70
= 8091 8092
* 534 5
* 8094 1
* 534 59
= 8095 8096
all 8097
spec 86 379 2981
spec 8098 5 8099
spec 8093 17 8100
subst 8090 8081 8051 8101 8088
subst 8054 8081 8068 8089 8102
subst 8054 8068 8056 8079 8103
subst 8054 8056 8046 8066 8104
= 8047 8033
= 253 8084
spec 66 17 2981
spec 8107 5 8108
refl 8038
law 8110
subst 8106 69 8050 8109 8111
subst 8049 8051 8046 8105 8112
subst 8048 8038 8046 8113 8111
* 8050 379
* 8052 1
* 17 253
= 8116 8117
spec 8076 17 8077
spec 8118 379 8119
= 8043 8060
refl 8042
law 8122
subst 8121 69 8050 8109 8123
subst 8044 8115 8046 8120 8124
subst 8044 8046 8038 8114 8125
= 1 8043
= 3928 2184
imp 8128 89
all 8129
imp 8130 89
+ 2189 527
= 17 8132
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 8131 8137
imp 8138 89
imp 8139 89
imp 2181 8140
imp 8141 89
imp 8142 89
imp 1062 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
= 6745 705
= 6979 705
imp 8153 89
all 8154
imp 8155 89
= 379 0
imp 8156 8157
= 4432 853
imp 8159 89
all 8160
imp 8161 89
= 4437 1918
* 59 853
= 8164 17
imp 8165 89
imp 1762 8166
imp 8167 89
imp 8168 89
imp 4509 8169
imp 8170 89
imp 8171 89
imp 7013 8172
imp 8173 89
imp 8174 89
imp 8163 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8162 8189
imp 8190 89
imp 8158 8191
imp 8192 89
+ 2217 1
= 8194 853
imp 8195 89
all 8196
imp 8197 89
= 527 0
imp 8198 8199
= 4562 1663
imp 8201 89
all 8202
imp 8203 89
= 4567 1881
v n18
= 169 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 1086
all 8211
all 8212
* 5050 5
s 8214
= 1491 8215
imp 8216 89
all 8217
imp 8218 89
* 1 8215
+ 8220 379
= 17 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8219 8226
imp 8227 89
imp 8228 89
imp 8213 8229
imp 8230 89
imp 8231 89
imp 1062 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
* 59 1663
= 8241 17
imp 8242 89
imp 1762 8243
imp 8244 89
imp 8245 89
imp 4641 8246
imp 8247 89
imp 8248 89
imp 8240 8249
imp 8250 89
imp 8251 89
imp 8205 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8204 8266
imp 8267 89
imp 8200 8268
imp 8269 89
+ 705 379
= 8271 853
= 1859 1921
imp 8273 89
all 8274
imp 8275 89
+ 1926 534
= 17 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8276 8282
imp 8283 89
imp 8284 89
imp 1917 8285
imp 8286 89
imp 8287 89
imp 1062 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
* 253 527
= 8297 127
imp 7923 8298
imp 8151 8299
imp 8296 8300
imp 8272 8301
imp 8270 8302
+ 2182 1
= 8304 1663
imp 8305 89
all 8306
imp 8307 89
= 534 0
imp 8308 8309
+ 1663 1
= 8311 1798
imp 8312 89
all 8313
imp 8314 89
+ 1881 112
= 8316 1910
v n19
= 169 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 1086
all 8323
all 8324
* 7077 5
s 8326
= 1491 8327
imp 8328 89
all 8329
imp 8330 89
* 1 8327
+ 8332 379
= 17 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8331 8338
imp 8339 89
imp 8340 89
imp 8325 8341
imp 8342 89
imp 8343 89
imp 1062 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
= 577 8215
imp 8353 89
all 8354
imp 8355 89
+ 8220 127
= 17 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8356 8362
imp 8363 89
imp 8364 89
imp 8213 8365
imp 8366 89
imp 8367 89
imp 1062 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
* 59 1798
= 8377 17
imp 8378 89
imp 1762 8379
imp 8380 89
imp 8381 89
imp 8376 8382
imp 8383 89
imp 8384 89
imp 8352 8385
imp 8386 89
imp 8387 89
imp 8317 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8315 8402
imp 8403 89
imp 8310 8404
imp 8405 89
+ 853 527
= 8407 1663
= 5043 1884
imp 8409 89
all 8410
imp 8411 89
+ 1889 705
= 17 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8412 8418
imp 8419 89
imp 8420 89
imp 1880 8421
imp 8422 89
imp 8423 89
imp 1062 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
= 680 1807
imp 8433 89
all 8434
imp 8435 89
+ 1812 112
= 17 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8436 8442
imp 8443 89
imp 8444 89
imp 1805 8445
imp 8446 89
imp 8447 89
imp 1062 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
= 6673 379
imp 8456 8457
imp 1946 8458
imp 8432 8459
imp 8408 8460
imp 8406 8461
all 8462
+ 1919 1
= 8464 1798
imp 8465 89
all 8466
imp 8467 89
= 705 0
imp 8468 8469
+ 1798 1
= 8471 1918
imp 8472 89
all 8473
imp 8474 89
+ 1910 112
= 8476 1873
v n20
= 169 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 1086
all 8483
all 8484
s 8206
* 8486 5
s 8487
= 1491 8488
imp 8489 89
all 8490
imp 8491 89
* 1 8488
+ 8493 379
= 17 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
imp 8492 8499
imp 8500 89
imp 8501 89
imp 8485 8502
imp 8503 89
imp 8504 89
imp 1062 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
= 577 8327
imp 8514 89
all 8515
imp 8516 89
+ 8332 127
= 17 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8517 8523
imp 8524 89
imp 8525 89
imp 8325 8526
imp 8527 89
imp 8528 89
imp 1062 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
* 59 1918
= 8538 17
imp 8539 89
imp 1762 8540
imp 8541 89
imp 8542 89
imp 8537 8543
imp 8544 89
imp 8545 89
imp 8513 8546
imp 8547 89
imp 8548 89
imp 8477 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8475 8563
imp 8564 89
imp 8470 8565
imp 8566 89
+ 1663 534
= 8568 1798
imp 7973 1948
imp 4364 8570
imp 6315 8571
imp 8569 8572
imp 8567 8573
all 8574
all 8575
+ 1882 1
= 8577 1918
imp 8578 89
all 8579
imp 8580 89
= 853 0
imp 8581 8582
+ 1918 1
= 8584 1881
imp 8585 89
all 8586
imp 8587 89
+ 1873 112
= 8589 4439
v n21
= 169 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 1086
all 8596
all 8597
s 8318
* 8599 5
s 8600
= 1491 8601
imp 8602 89
all 8603
imp 8604 89
* 1 8601
+ 8606 379
= 17 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8605 8612
imp 8613 89
imp 8614 89
imp 8598 8615
imp 8616 89
imp 8617 89
imp 1062 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
= 577 8488
imp 8627 89
all 8628
imp 8629 89
+ 8493 127
= 17 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8630 8636
imp 8637 89
imp 8638 89
imp 8485 8639
imp 8640 89
imp 8641 89
imp 1062 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
* 59 1881
= 8651 17
imp 8652 89
imp 1762 8653
imp 8654 89
imp 8655 89
imp 8650 8656
imp 8657 89
imp 8658 89
imp 8626 8659
imp 8660 89
imp 8661 89
imp 8590 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8588 8676
imp 8677 89
imp 8583 8678
imp 8679 89
imp 1762 8165
imp 4509 8681
imp 7013 8682
imp 8163 8683
imp 8680 8684
all 8685
all 8686
all 8687
+ 3972 1
= 8689 1881
imp 8690 89
all 8691
imp 8692 89
imp 8693 1864
+ 1881 1
= 8695 1910
imp 8696 89
all 8697
imp 8698 89
+ 4439 112
= 8700 4570
v n22
= 169 8702
imp 8703 89
all 8704
imp 8705 89
imp 8706 1086
all 8707
all 8708
s 8478
* 8710 5
s 8711
= 1491 8712
imp 8713 89
all 8714
imp 8715 89
* 1 8712
+ 8717 379
= 17 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8716 8723
imp 8724 89
imp 8725 89
imp 8709 8726
imp 8727 89
imp 8728 89
imp 1062 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
= 577 8601
imp 8738 89
all 8739
imp 8740 89
+ 8606 127
= 17 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 8741 8747
imp 8748 89
imp 8749 89
imp 8598 8750
imp 8751 89
imp 8752 89
imp 1062 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 1952
imp 8762 89
imp 8763 89
imp 8737 8764
imp 8765 89
imp 8766 89
imp 8701 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8699 8781
imp 8782 89
imp 8694 8783
imp 8784 89
imp 4641 2149
imp 8240 8786
imp 8205 8787
imp 8785 8788
all 8789
all 8790
all 8791
all 8792
+ 4087 1
= 8794 527
imp 8795 89
all 8796
imp 8797 89
imp 8798 1864
= 1866 1873
imp 8800 89
all 8801
imp 8802 89
= 1871 8206
v n23
= 169 8805
imp 8806 89
all 8807
imp 8808 89
imp 8809 1086
all 8810
all 8811
s 8591
* 8813 5
s 8814
= 1491 8815
imp 8816 89
all 8817
imp 8818 89
* 1 8815
+ 8820 379
= 17 8821
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 8819 8826
imp 8827 89
imp 8828 89
imp 8812 8829
imp 8830 89
imp 8831 89
imp 1062 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 1955
imp 8841 89
imp 8842 89
imp 8804 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8803 8857
imp 8858 89
imp 8799 8859
imp 8860 89
= 1796 1910
imp 8352 2150
imp 8862 8863
imp 8861 8864
all 8865
all 8866
all 8867
all 8868
all 8869
spec 2159 705 2981
spec 8870 534 8871
spec 8793 379 8872
spec 8688 127 8873
spec 8576 112 8874
spec 8463 17 8875
spec 8303 5 8876
mp 8193 8877 2981
mp 8152 8878 2981
mp 8151 8879 2981
mp 2501 8880 2981
mp 1731 8881 2981
subst 8127 8042 112 8882 8123
subst 8041 8042 8038 8126 8883
imp 8156 8199
imp 4509 8246
imp 8886 89
imp 8887 89
imp 7013 8888
imp 8889 89
imp 8890 89
imp 8163 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8162 8905
imp 8906 89
imp 8885 8907
imp 8908 89
imp 8198 8309
imp 4641 8382
imp 8911 89
imp 8912 89
imp 8240 8913
imp 8914 89
imp 8915 89
imp 8205 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8204 8930
imp 8931 89
imp 8910 8932
imp 8933 89
* 253 534
= 8935 127
imp 7923 8936
imp 8151 8937
imp 8296 8938
imp 8272 8939
imp 8934 8940
imp 8308 8469
imp 8376 8543
imp 8943 89
imp 8944 89
imp 8352 8945
imp 8946 89
imp 8947 89
imp 8317 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8315 8962
imp 8963 89
imp 8942 8964
imp 8965 89
= 1947 379
imp 8456 8967
imp 1946 8968
imp 8432 8969
imp 8408 8970
imp 8966 8971
all 8972
imp 8468 8582
imp 8537 8656
imp 8975 89
imp 8976 89
imp 8513 8977
imp 8978 89
imp 8979 89
imp 8477 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8475 8994
imp 8995 89
imp 8974 8996
imp 8997 89
imp 7973 8165
imp 4364 8999
imp 6315 9000
imp 8569 9001
imp 8998 9002
all 9003
all 9004
= 1663 0
imp 8581 9006
* 59 1910
= 9008 17
imp 9009 89
imp 1762 9010
imp 9011 89
imp 9012 89
imp 8650 9013
imp 9014 89
imp 9015 89
imp 8626 9016
imp 9017 89
imp 9018 89
imp 8590 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 8588 9033
imp 9034 89
imp 9007 9035
imp 9036 89
imp 1762 8242
imp 4509 9038
imp 7013 9039
imp 8163 9040
imp 9037 9041
all 9042
all 9043
all 9044
spec 8793 527 8872
spec 9045 127 9046
spec 9005 112 9047
spec 8973 17 9048
spec 8941 5 9049
mp 8909 9050 2981
mp 8152 9051 2981
mp 8151 9052 2981
mp 2501 9053 2981
mp 1731 9054 2981
subst 8040 112 8038 8884 9055
* 5 8069
= 1 8039
* 8050 527
spec 8118 527 8119
* 1 534
= 8039 9061
refl 8037
law 9063
subst 9062 69 8050 8109 9064
subst 8040 9059 9057 9060 9065
subst 9058 8037 9057 9066 9064
* 527 8050
* 534 8052
= 9069 1
* 5 8082
* 534 112
* 17 9072
= 9073 70
= 8032 9061
spec 66 527 2981
spec 9075 17 9076
refl 9071
law 9078
subst 9074 8082 8069 9077 9079
* 5 527
* 9081 17
* 17 534
* 9083 1
* 17 8032
= 9084 9085
spec 8076 527 8077
spec 9086 17 9087
* 527 5
* 9089 17
* 534 17
* 9091 112
= 9092 8084
spec 9075 5 9076
refl 9090
law 9095
subst 9093 9089 9081 9094 9096
= 1 9092
* 9091 1
* 534 70
= 9099 9100
* 705 5
* 9102 1
* 705 59
= 9103 9104
all 9105
spec 86 527 2981
spec 9106 5 9107
spec 9101 17 9108
subst 9098 9090 9068 9109 9096
subst 9070 9090 9082 9097 9110
subst 9070 9082 9071 9088 9111
subst 9070 9071 9057 9080 9112
= 8035 8032
* 527 69
refl 9115
law 9116
subst 9114 69 8050 8109 9117
subst 8036 9068 9057 9113 9118
subst 8036 9057 8037 9067 9119
subst 8036 8037 8038 9056 9120
subst 8034 69 193 2981 9121
mp 8019 8031 9122
mp 8016 2981 9123
intro 9124
gen 9125
mp 7934 8015 9126
intro 9127
dne 9128
mp 7931 2981 9129
intro 9130
gen 9131
mp 7929 7930 9132
intro 9133
dne 9134
mp 7927 2981 9135
intro 9136
gen 9137
mp 7925 7926 9138
intro 9139
dne 9140
mp 6561 2981 9141
intro 9142
gen 9143
mp 7925 7926 9144
intro 9145
dne 9146
mp 37 2981 9147
intro 9148
gen 9149
mp 2474 6579 9150
intro 9151
dne 9152
mp 104 2981 9153
intro 9154
spec 7517 1 7518
mp 2470 9156 2981
mp 2574 9157 2981
subst 3428 1 0 9158 3558
subst 7285 0 1 9159 7521
mp 104 2981 9160
intro 9161
mp 6560 9155 9162
intro 9163
dne 9164
intro 9165
intro 9166
gen 9167
gen 9168
gen 9169
gen 9170
mp 2580 7899 9171
intro 9172
mp 2437 2981 2981
intro 9174
intro 9175
mp 2460 2981 9176
intro 9177
dne 9178
mp 2436 9179 2981
intro 9180
intro 9181
gen 9182
gen 9183
gen 9184
mp 2466 9173 9185
intro 9186
imp 2103 244
all 9188
imp 2431 9189
all 9190
imp 2090 244
all 9192
ind 2431
spec 2091 1 2981
mp 2090 9195 2981
subst 3428 1 51 9196 3558
spec 235 0 2981
subst 244 51 1 9197 9198
intro 9199
gen 9200
mp 9193 9194 9201
= 169 888
imp 9203 89
all 9204
imp 9205 89
imp 9206 1086
all 9207
all 9208
imp 9209 1432
imp 9210 89
imp 9211 89
imp 1062 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
= 5 303
imp 9221 89
imp 1762 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9220 9227
spec 2131 5 2981
spec 9228 1 9229
mp 2103 9230 2981
subst 7179 5 2122 2981 7433
= 231 298
imp 9233 89
all 9234
imp 9235 89
= 231 576
imp 9237 89
all 9238
imp 9239 89
= 231 583
imp 9241 89
all 9242
imp 9243 89
imp 244 9244
imp 9240 9245
spec 251 168 2981
spec 9246 1 9247
spec 235 17 2981
mp 9236 9248 9249
imp 1762 244
spec 9251 1 2981
mp 2121 9252 2981
mp 244 9250 9253
subst 244 2122 5 9232 9254
intro 9255
mp 2123 2981 2981
intro 9257
intro 9258
mp 2125 2981 9259
intro 9260
dne 9261
mp 2123 9256 9262
intro 9263
mp 2121 2981 2981
intro 9265
intro 9266
mp 2125 2981 9267
intro 9268
dne 9269
mp 2121 9264 9270
intro 9271
mp 2126 9272 2981
mp 240 2981 9273
intro 9274
gen 9275
mp 2128 9231 9276
intro 9277
dne 9278
intro 9279
gen 9280
intro 9281
gen 9282
mp 9191 9202 9283
mp 2432 9187 9284
intro 9285
imp 6737 5972
imp 3744 5984
imp 9288 89
imp 9289 89
imp 5917 9290
imp 9291 89
imp 9292 89
imp 6744 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 6743 9307
imp 9308 89
imp 9287 9309
imp 9310 89
= 2854 0
imp 6843 9312
* 59 3095
= 9314 17
imp 9315 89
imp 1762 9316
imp 9317 89
imp 9318 89
imp 4007 9319
imp 9320 89
imp 9321 89
imp 6254 9322
imp 9323 89
imp 9324 89
imp 6849 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 6848 9339
imp 9340 89
imp 9313 9341
imp 9342 89
imp 6945 5570
+ 705 534
* 59 9345
= 9346 17
imp 9347 89
imp 1762 9348
imp 9349 89
imp 9350 89
imp 4122 9351
imp 9352 89
imp 9353 89
imp 6402 9354
imp 9355 89
imp 9356 89
imp 6951 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 6950 9371
imp 9372 89
imp 9344 9373
imp 9374 89
* 578 1
* 1265 9376
* 9377 1456
* 888 17
= 9378 9379
* 966 112
s 9381
+ 9382 1
= 9383 2914
imp 9384 89
all 9385
imp 9386 89
+ 2919 9381
= 17 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9387 9393
imp 9394 89
imp 9395 89
imp 2912 9396
imp 9397 89
imp 9398 89
imp 1062 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
* 1295 127
s 9408
+ 9409 1
= 9410 2627
imp 9411 89
all 9412
imp 9413 89
+ 2632 9408
= 17 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9414 9420
imp 9421 89
imp 9422 89
imp 2625 9423
imp 9424 89
imp 9425 89
imp 1062 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
* 2217 379
s 9435
+ 9436 1
= 9437 2295
imp 9438 89
all 9439
imp 9440 89
+ 2300 9435
= 17 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 9441 9447
imp 9448 89
imp 9449 89
imp 2292 9450
imp 9451 89
imp 9452 89
imp 1062 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
+ 1116 578
= 9462 888
+ 888 1116
= 9464 966
* 2182 527
s 9466
+ 9467 1
= 9468 2365
imp 9469 89
all 9470
imp 9471 89
+ 2370 9466
= 17 9473
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
imp 9472 9478
imp 9479 89
imp 9480 89
imp 2362 9481
imp 9482 89
imp 9483 89
imp 1062 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
= 680 2627
imp 9493 89
all 9494
imp 9495 89
+ 2632 112
= 17 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9496 9502
imp 9503 89
imp 9504 89
imp 2625 9505
imp 9506 89
imp 9507 89
imp 1062 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
* 9379 1
* 9517 2391
= 9518 9381
= 7066 966
imp 9520 89
all 9521
imp 9522 89
= 2391 0
imp 9523 9524
= 5043 1295
imp 9526 89
all 9527
imp 9528 89
= 5048 1919
* 59 2877
= 9531 17
imp 9532 89
imp 1762 9533
imp 9534 89
imp 9535 89
imp 5085 9536
imp 9537 89
imp 9538 89
imp 7112 9539
imp 9540 89
imp 9541 89
imp 9530 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9529 9556
imp 9557 89
imp 9525 9558
imp 9559 89
imp 9519 9560
imp 9516 9561
imp 9461 9562
imp 9492 9563
imp 9465 9564
+ 966 888
= 9566 1295
* 1919 534
s 9568
+ 9569 1
= 9570 3982
imp 9571 89
all 9572
imp 9573 89
+ 3987 9568
= 17 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9574 9580
imp 9581 89
imp 9582 89
imp 3979 9583
imp 9584 89
imp 9585 89
imp 1062 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
= 680 2295
imp 9595 89
all 9596
imp 9597 89
+ 2300 112
= 17 9599
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
imp 9598 9604
imp 9605 89
imp 9606 89
imp 2292 9607
imp 9608 89
imp 9609 89
imp 1062 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
= 5979 9408
+ 2293 1
= 9620 1295
imp 9621 89
all 9622
imp 9623 89
= 2867 0
imp 9624 9625
= 6979 2217
imp 9627 89
all 9628
imp 9629 89
+ 1919 112
= 9631 1882
= 169 8486
imp 9633 89
all 9634
imp 9635 89
imp 9636 1086
all 9637
all 9638
s 5050
* 9640 5
s 9641
= 1491 9642
imp 9643 89
all 9644
imp 9645 89
* 1 9642
+ 9647 379
= 17 9648
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 9646 9653
imp 9654 89
imp 9655 89
imp 9639 9656
imp 9657 89
imp 9658 89
imp 1062 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
= 577 7087
imp 9668 89
all 9669
imp 9670 89
+ 7092 127
= 17 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 9671 9677
imp 9678 89
imp 9679 89
imp 7084 9680
imp 9681 89
imp 9682 89
imp 1062 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
* 59 3105
= 9692 17
imp 9693 89
imp 1762 9694
imp 9695 89
imp 9696 89
imp 9691 9697
imp 9698 89
imp 9699 89
imp 9667 9700
imp 9701 89
imp 9702 89
imp 9632 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9630 9717
imp 9718 89
imp 9626 9719
imp 9720 89
imp 9619 9721
imp 9618 9722
imp 3744 9723
imp 9594 9724
imp 9567 9725
all 9726
+ 1295 966
= 9728 2217
= 680 2365
imp 9730 89
all 9731
imp 9732 89
+ 2370 112
= 17 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9733 9739
imp 9740 89
imp 9741 89
imp 2362 9742
imp 9743 89
imp 9744 89
imp 1062 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
+ 2363 1
= 9754 2217
imp 9755 89
all 9756
imp 9757 89
= 3095 0
imp 9758 9759
= 8194 2182
imp 9761 89
all 9762
imp 9763 89
+ 1882 112
= 9765 3972
= 169 8599
imp 9767 89
all 9768
imp 9769 89
imp 9770 1086
all 9771
all 9772
s 7077
* 9774 5
s 9775
= 1491 9776
imp 9777 89
all 9778
imp 9779 89
* 1 9776
+ 9781 379
= 17 9782
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 9780 9787
imp 9788 89
imp 9789 89
imp 9773 9790
imp 9791 89
imp 9792 89
imp 1062 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
= 577 9642
imp 9802 89
all 9803
imp 9804 89
+ 9647 127
= 17 9806
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 9805 9811
imp 9812 89
imp 9813 89
imp 9639 9814
imp 9815 89
imp 9816 89
imp 1062 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
* 59 2869
= 9826 17
imp 9827 89
imp 1762 9828
imp 9829 89
imp 9830 89
imp 9825 9831
imp 9832 89
imp 9833 89
imp 9801 9834
imp 9835 89
imp 9836 89
imp 9766 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9764 9851
imp 9852 89
imp 9760 9853
imp 9854 89
imp 9315 9855
imp 9753 9856
imp 4007 9857
imp 6254 9858
imp 9729 9859
all 9860
all 9861
+ 3980 1
= 9863 2182
imp 9864 89
all 9865
imp 9866 89
= 9345 0
imp 9867 9868
= 8304 1919
imp 9870 89
all 9871
imp 9872 89
+ 3972 112
= 9874 4087
= 169 8710
imp 9876 89
all 9877
imp 9878 89
imp 9879 1086
all 9880
all 9881
s 8486
* 9883 5
s 9884
= 1491 9885
imp 9886 89
all 9887
imp 9888 89
* 1 9885
+ 9890 379
= 17 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
imp 9889 9896
imp 9897 89
imp 9898 89
imp 9882 9899
imp 9900 89
imp 9901 89
imp 1062 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
= 577 9776
imp 9911 89
all 9912
imp 9913 89
+ 9781 127
= 17 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 9914 9920
imp 9921 89
imp 9922 89
imp 9773 9923
imp 9924 89
imp 9925 89
imp 1062 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
* 59 3097
= 9935 17
imp 9936 89
imp 1762 9937
imp 9938 89
imp 9939 89
imp 9934 9940
imp 9941 89
imp 9942 89
imp 9910 9943
imp 9944 89
imp 9945 89
imp 9875 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9873 9960
imp 9961 89
imp 9869 9962
imp 9963 89
imp 9347 9964
imp 1762 9965
imp 4122 9966
imp 6402 9967
imp 6951 9968
all 9969
all 9970
all 9971
+ 4095 1
= 9973 1919
imp 9974 89
all 9975
imp 9976 89
imp 9977 1864
= 8464 1882
imp 9979 89
all 9980
imp 9981 89
+ 4087 112
= 9983 5050
= 169 8813
imp 9985 89
all 9986
imp 9987 89
imp 9988 1086
all 9989
all 9990
s 8599
* 9992 5
s 9993
= 1491 9994
imp 9995 89
all 9996
imp 9997 89
* 1 9994
+ 9999 379
= 17 10000
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9998 10005
imp 10006 89
imp 10007 89
imp 9991 10008
imp 10009 89
imp 10010 89
imp 1062 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
= 577 9885
imp 10020 89
all 10021
imp 10022 89
+ 9890 127
= 17 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10023 10029
imp 10030 89
imp 10031 89
imp 9882 10032
imp 10033 89
imp 10034 89
imp 1062 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10043 1952
imp 10044 89
imp 10045 89
imp 10019 10046
imp 10047 89
imp 10048 89
imp 9984 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 9982 10063
imp 10064 89
imp 9978 10065
imp 10066 89
imp 1858 10067
imp 1762 10068
imp 5085 10069
imp 7112 10070
imp 9530 10071
all 10072
all 10073
all 10074
all 10075
= 1796 1882
+ 5058 1
= 10078 527
imp 10079 89
all 10080
imp 10081 89
imp 10082 1864
= 1866 3972
imp 10084 89
all 10085
imp 10086 89
= 1871 7077
s 8702
= 169 10089
imp 10090 89
all 10091
imp 10092 89
imp 10093 1086
all 10094
all 10095
s 8710
* 10097 5
s 10098
= 1491 10099
imp 10100 89
all 10101
imp 10102 89
* 1 10099
+ 10104 379
= 17 10105
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 10103 10110
imp 10111 89
imp 10112 89
imp 10096 10113
imp 10114 89
imp 10115 89
imp 1062 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 1955
imp 10125 89
imp 10126 89
imp 10088 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10087 10141
imp 10142 89
imp 10083 10143
imp 10144 89
imp 1858 10145
imp 1762 10146
imp 1856 10147
imp 9667 10148
imp 10077 10149
all 10150
all 10151
all 10152
all 10153
all 10154
spec 1987 888 2981
spec 10155 1116 10156
spec 10076 1456 10157
spec 9972 578 10158
spec 9862 9379 10159
spec 9727 1265 10160
spec 9565 9376 10161
= 9464 1
+ 1116 379
s 10164
+ 888 527
s 10166
= 10167 193
refl 10165
law 10169
subst 10168 10164 534 2981 10170
+ 51 4712
+ 51 10172
= 1 10167
= 10167 1
+ 10172 51
+ 527 534
+ 51 10177
+ 10178 51
= 10179 1
+ 4712 51
+ 51 10181
+ 10177 51
+ 51 10183
= 10184 231
= 10183 1
+ 51 527
+ 379 10187
+ 527 231
+ 51 1866
= 10189 10190
+ 534 8
+ 5 4334
= 10192 10193
all 10194
spec 34 379 2981
spec 10195 51 10196
spec 10191 527 10197
+ 379 4810
+ 534 51
+ 527 10200
= 10201 1866
+ 1 534
= 4334 10203
spec 15 527 2981
spec 10204 51 10205
refl 10199
law 10207
subst 10202 4810 10187 10206 10208
+ 10177 1
+ 527 4334
= 10210 10211
+ 534 5
+ 10213 1
= 10214 10192
all 10215
spec 23 379 2981
spec 10216 527 10217
spec 10212 51 10218
subst 10186 10199 10188 10209 10219
subst 10186 10188 10172 10198 10220
refl 10182
law 10222
subst 10185 10181 10172 10221 10223
+ 10178 1
+ 51 10210
= 10225 10226
spec 4757 4712 4758
spec 10227 51 10228
subst 10180 10182 10173 10224 10229
s 10172
= 1 10179
+ 10172 0
s 10233
+ 10178 0
s 10235
= 10236 193
add0 10172
law 10238
refl 10234
law 10240
subst 10237 10233 10172 10239 10241
addS 10172 0
law 10243
subst 10180 10234 10231 10242 10244
refl 10176
law 10246
subst 10232 10176 10231 10245 10247
= 10166 1
+ 10187 379
+ 51 534
+ 10251 527
= 10252 1
+ 51 2867
+ 51 3095
= 10255 231
spec 10204 379 10205
refl 10254
law 10258
subst 10256 2867 4712 10257 10259
+ 10251 1
+ 51 4334
= 10261 10262
spec 4757 527 4758
spec 10263 379 10264
subst 10253 10254 10172 10260 10265
= 10166 4761
= 888 1
= 1 10200
= 10200 1
+ 527 0
s 10271
+ 534 0
s 10273
= 10274 193
add0 527
law 10276
refl 10272
law 10278
subst 10275 10271 527 10277 10279
addS 527 0
law 10281
subst 10270 10272 1116 10280 10282
refl 4810
law 10284
subst 10269 4810 1116 10283 10285
subst 10268 4810 10187 10206 10286
refl 10164
law 10288
subst 10267 1116 10187 10287 10289
subst 10249 10250 10172 10266 10290
subst 10168 10164 10172 10291 10170
subst 10175 10231 10176 10248 10292
subst 10175 10176 10173 10230 10293
subst 10174 10165 10173 10294 10170
+ 10187 4797
+ 10251 10187
= 10297 1
+ 527 4797
+ 51 10299
+ 534 10187
+ 51 10301
= 10302 231
= 10301 1
+ 534 231
= 10305 10262
+ 705 8
+ 5 4432
= 10307 10308
all 10309
spec 34 527 2981
spec 10310 51 10311
spec 10306 379 10312
subst 10304 10254 10172 10260 10313
refl 10300
law 10315
subst 10303 10299 10172 10314 10316
spec 10263 4797 10264
subst 10298 10300 10173 10317 10318
+ 10187 578
+ 10251 1116
= 10321 10261
= 1116 1
= 1 4810
= 4810 1
+ 379 0
s 10326
= 10272 193
add0 379
law 10329
refl 10327
law 10331
subst 10328 10326 379 10330 10332
addS 379 0
law 10334
subst 10325 10327 578 10333 10335
refl 4808
law 10337
subst 10324 4808 578 10336 10338
subst 10323 4808 4797 4815 10339
refl 10320
law 10341
subst 10322 578 4797 10340 10342
+ 1 1116
= 9464 10344
refl 9462
law 10346
subst 10345 1116 10187 10287 10347
subst 10163 10320 10296 10343 10348
subst 10163 10296 10173 10319 10349
subst 10163 10173 10165 10295 10350
subst 10163 10165 888 10171 10351
mp 9463 10162 10352
= 680 2184
imp 10354 89
all 10355
imp 10356 89
+ 2189 112
= 17 10358
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 10357 10363
imp 10364 89
imp 10365 89
imp 2181 10366
imp 10367 89
imp 10368 89
imp 1062 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
* 2182 112
s 10378
+ 10379 1
= 10380 2365
imp 10381 89
all 10382
imp 10383 89
+ 2370 10378
= 17 10385
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
imp 10384 10390
imp 10391 89
imp 10392 89
imp 2362 10393
imp 10394 89
imp 10395 89
imp 1062 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10377 10404
spec 1152 534 2981
spec 10405 17 10406
mp 2501 10407 2981
mp 9461 10353 10408
* 2217 112
s 10410
+ 10411 1
= 10412 2295
imp 10413 89
all 10414
imp 10415 89
+ 2300 10410
= 17 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10416 10422
imp 10423 89
imp 10424 89
imp 2292 10425
imp 10426 89
imp 10427 89
imp 1062 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 7973 10436
spec 1152 527 2981
spec 10437 5 10438
mp 2525 10439 2981
mp 9434 10409 10440
* 1295 112
s 10442
+ 10443 1
= 10444 2627
imp 10445 89
all 10446
imp 10447 89
+ 2632 10442
= 17 10449
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
imp 10448 10454
imp 10455 89
imp 10456 89
imp 2625 10457
imp 10458 89
imp 10459 89
imp 1062 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 8456 10468
spec 1152 379 2981
spec 10469 1 10470
mp 7923 10471 2981
mp 9407 10441 10472
* 9379 1265
* 10474 2391
= 10475 1
* 5 9376
* 10477 127
* 1116 10478
* 1265 1
* 10480 112
* 578 10481
+ 10479 10482
* 17 1265
* 10484 379
* 888 10485
* 9379 5
* 10487 127
* 1116 10488
+ 10486 10489
= 10490 1
* 1116 17
* 578 17
+ 10492 10493
* 888 112
* 1116 112
+ 10495 10496
* 193 112
= 10497 10498
= 1 705
= 1 10166
subst 10501 10164 534 2981 10289
refl 534
law 10503
subst 10500 534 10164 10502 10504
= 10497 1
+ 8045 8069
+ 17 10507
+ 17 10508
* 10165 17
* 10167 112
= 1 10511
= 10511 1
* 10173 17
+ 51 10178
* 10515 112
= 10516 1
* 51 17
* 10172 17
+ 10518 10519
* 51 112
* 10178 112
+ 10521 10522
= 10523 1
+ 17 10519
+ 112 10522
= 10526 113
= 10522 1
* 4712 17
+ 10518 10529
* 10177 112
+ 10521 10531
= 10532 1
+ 17 10529
+ 112 10531
= 10535 113
= 10531 1
+ 8055 8082
+ 8057 9072
= 10539 1
+ 8045 8082
* 112 527
+ 10542 9072
+ 10542 1
= 10543 10544
refl 10541
law 10546
subst 10545 8082 8069 9077 10547
+ 1 9072
= 10539 10549
refl 10538
law 10551
subst 10550 8055 8045 8063 10552
subst 10540 10541 10507 10548 10553
* 10177 1
+ 8033 8032
= 10555 10556
* 10213 1
+ 8032 59
= 10558 10559
all 10560
spec 80 379 2981
spec 10561 527 10562
spec 10557 17 10563
subst 10537 10538 10507 10554 10564
refl 10534
law 10566
subst 10536 10529 10507 10565 10567
+ 1 10531
= 10532 10569
spec 56 17 2981
refl 10530
law 10572
subst 10570 10518 17 10571 10573
subst 10533 10534 10508 10568 10574
* 10178 1
+ 55 10555
= 10576 10577
* 4753 1
+ 55 59
= 10579 10580
all 10581
spec 80 51 2981
spec 10582 4712 10583
spec 10578 17 10584
subst 10528 10530 10508 10575 10585
refl 10525
law 10587
subst 10527 10519 10508 10586 10588
+ 1 10522
= 10523 10590
refl 10520
law 10592
subst 10591 10518 17 10571 10593
subst 10524 10525 10509 10589 10594
* 10515 1
+ 55 10576
= 10596 10597
spec 10582 10172 10583
spec 10598 17 10599
subst 10517 10520 10509 10595 10600
= 10511 8084
refl 10510
law 10603
subst 10602 10165 10173 10294 10604
subst 10513 10514 10509 10601 10605
subst 10512 10510 10509 10606 10604
+ 17 8069
+ 17 8045
+ 10608 10609
* 112 534
+ 112 10611
+ 112 10542
+ 10612 10613
= 10614 1
+ 8069 10609
+ 17 10616
+ 10611 10613
+ 112 10618
= 10619 113
= 10618 1
+ 8069 8045
+ 17 10622
+ 10611 10542
+ 112 10624
= 10625 113
+ 10611 1
+ 1 10611
= 10627 10628
spec 15 8069 2981
spec 10629 8045 10630
refl 10623
law 10632
subst 10626 10622 10507 10631 10633
+ 10611 113
+ 112 10627
= 10635 10636
* 127 705
+ 10638 8
+ 10638 1
+ 5 10640
= 10639 10641
all 10642
spec 34 8069 2981
spec 10643 17 10644
spec 10637 8045 10645
subst 10621 10623 10508 10634 10646
refl 10617
law 10648
subst 10620 10616 10508 10647 10649
+ 10612 1
= 10651 10636
+ 127 5
+ 10653 1
+ 127 8
= 10654 10655
all 10656
spec 23 17 2981
spec 10657 8069 10658
spec 10652 10609 10659
subst 10615 10617 10509 10650 10660
+ 10608 10493
+ 10612 10496
= 10663 10651
= 10496 1
* 4797 17
* 10187 112
= 10667 1
+ 10518 8055
+ 10521 8057
= 10670 1
+ 17 8055
+ 112 8057
= 10673 113
refl 10672
law 10675
subst 10674 8055 8045 8063 10676
+ 1 8057
= 10670 10678
refl 10669
law 10680
subst 10679 10518 17 10571 10681
subst 10671 10672 10609 10677 10682
* 10187 1
+ 55 8033
= 10684 10685
spec 10582 379 10583
spec 10686 17 10687
subst 10668 10669 10609 10683 10688
= 10496 8084
refl 10493
law 10691
subst 10690 578 4797 10340 10692
subst 10665 10666 10609 10689 10693
refl 10662
law 10695
subst 10664 10493 10609 10694 10696
+ 1 10496
= 10497 10698
= 10495 1
* 10187 17
* 10251 112
= 10702 1
+ 10518 8082
+ 10521 9072
= 10705 1
+ 17 8082
+ 112 9072
= 10708 113
refl 10707
law 10710
subst 10709 8082 8069 9077 10711
= 10705 10549
refl 10704
law 10714
subst 10713 10518 17 10571 10715
subst 10706 10707 10608 10712 10716
* 10251 1
+ 55 8032
= 10718 10719
spec 10582 527 10583
spec 10720 17 10721
subst 10703 10704 10608 10717 10722
= 10495 8084
refl 10492
law 10725
subst 10724 1116 10187 10287 10726
subst 10700 10701 10608 10723 10727
refl 10494
law 10729
subst 10699 10492 10608 10728 10730
subst 10506 10662 10610 10697 10731
subst 10506 10610 10509 10661 10732
subst 10506 10509 10510 10607 10733
subst 10499 10164 534 10505 10734
* 888 1
+ 10736 10489
= 10737 10497
= 1 10485
+ 527 578
= 10740 534
imp 6883 1864
imp 6315 7796
imp 10743 89
imp 10744 89
imp 6889 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 6888 10759
imp 10760 89
imp 10742 10761
imp 10762 89
+ 534 1116
= 10764 705
* 70 379
= 10766 112
imp 9516 10767
imp 2501 10768
imp 8151 10769
imp 10765 10770
imp 8193 10771
+ 705 888
= 10773 853
= 4008 127
imp 9618 10775
imp 2823 10776
imp 8296 10777
imp 10774 10778
imp 8270 10779
all 10780
+ 853 966
= 10782 1663
imp 9753 6674
imp 1946 10784
imp 1909 10785
imp 10783 10786
imp 8406 10787
all 10788
all 10789
imp 1762 1948
imp 4364 10791
imp 6315 10792
imp 6889 10793
imp 8567 10794
all 10795
all 10796
all 10797
imp 8581 1864
imp 8650 1952
imp 10800 89
imp 10801 89
imp 8626 10802
imp 10803 89
imp 10804 89
imp 8590 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 8588 10819
imp 10820 89
imp 10799 10821
imp 10822 89
imp 4509 2149
imp 7013 10824
imp 8163 10825
imp 10823 10826
all 10827
all 10828
all 10829
all 10830
= 8689 527
imp 10832 89
all 10833
imp 10834 89
imp 10835 1864
= 1866 1910
imp 10837 89
all 10838
imp 10839 89
= 1871 4570
imp 8737 1955
imp 10842 89
imp 10843 89
imp 10841 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10840 10858
imp 10859 89
imp 10836 10860
imp 10861 89
= 1796 1881
imp 8240 2150
imp 10863 10864
imp 10862 10865
all 10866
all 10867
all 10868
all 10869
all 10870
spec 2159 534 2981
spec 10871 527 10872
spec 10831 127 10873
spec 10798 578 10874
spec 10790 17 10875
spec 10781 5 10876
spec 10772 9376 10877
mp 10763 10878 2981
= 10764 1
subst 10501 10164 10172 10291 10289
= 10764 4334
refl 10740
law 10883
subst 10882 578 4797 10340 10884
subst 10880 10299 10172 10314 10885
subst 10880 10172 10164 10881 10886
subst 10880 10164 534 2981 10887
mp 10741 10879 10888
mp 2501 10889 2981
mp 2525 10890 2981
mp 9407 10891 10472
refl 10478
law 10893
subst 10739 10478 17 10892 10894
* 1116 1
+ 10495 10896
= 10897 10497
= 1 10488
= 10164 534
imp 6914 6666
imp 4122 6678
imp 10902 89
imp 10903 89
imp 6315 10904
imp 10905 89
imp 10906 89
imp 6920 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 6919 10921
imp 10922 89
imp 10901 10923
imp 10924 89
= 6979 966
imp 10926 89
all 10927
imp 10928 89
imp 10929 1864
= 5043 853
imp 10931 89
all 10932
imp 10933 89
= 5048 1918
imp 5085 1952
imp 10936 89
imp 10937 89
imp 7013 10938
imp 10939 89
imp 10940 89
imp 10935 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10934 10955
imp 10956 89
imp 10930 10957
imp 10958 89
= 10166 705
* 9517 127
= 10961 112
imp 8456 10962
imp 9461 10963
imp 8151 10964
imp 10960 10965
imp 10959 10966
= 8194 1295
imp 10968 89
all 10969
imp 10970 89
imp 10971 8157
= 6979 1663
imp 10973 89
all 10974
imp 10975 89
= 9631 1881
imp 9691 8169
imp 10978 89
imp 10979 89
imp 8240 10980
imp 10981 89
imp 10982 89
imp 10977 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10976 10997
imp 10998 89
imp 10972 10999
imp 11000 89
+ 966 534
= 11002 853
= 2245 127
imp 7973 11004
imp 3744 11005
imp 8296 11006
imp 11003 11007
imp 11001 11008
all 11009
= 8304 2217
imp 11011 89
all 11012
imp 11013 89
imp 11014 8199
= 8194 1798
imp 11016 89
all 11017
imp 11018 89
= 9765 1910
imp 9825 8246
imp 11021 89
imp 11022 89
imp 8352 11023
imp 11024 89
imp 11025 89
imp 11020 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11019 11040
imp 11041 89
imp 11015 11042
imp 11043 89
+ 1295 705
= 11045 1663
imp 10377 4009
imp 4007 11047
imp 1909 11048
imp 11046 11049
imp 11044 11050
all 11051
all 11052
= 8464 2182
imp 11054 89
all 11055
imp 11056 89
imp 11057 8309
= 8304 1918
imp 11059 89
all 11060
imp 11061 89
= 9874 1873
imp 9934 8382
imp 11064 89
imp 11065 89
imp 8513 11066
imp 11067 89
imp 11068 89
imp 11063 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11062 11083
imp 11084 89
imp 11058 11085
imp 11086 89
imp 1762 6674
imp 4122 11088
imp 6315 11089
imp 6920 11090
imp 11087 11091
all 11092
all 11093
all 11094
= 8577 1919
imp 11096 89
all 11097
imp 11098 89
imp 11099 1864
= 8464 1881
imp 11101 89
all 11102
imp 11103 89
= 9983 4439
imp 8626 10046
imp 11106 89
imp 11107 89
imp 11105 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11104 11122
imp 11123 89
imp 11100 11124
imp 11125 89
imp 5085 2149
imp 7013 11127
imp 10935 11128
imp 11126 11129
all 11130
all 11131
all 11132
all 11133
spec 10871 1116 10872
spec 11134 112 11135
spec 11095 379 11136
spec 11053 17 11137
spec 11010 1265 11138
spec 10967 1 11139
mp 10925 11140 2981
mp 10900 11141 2981
mp 2501 11142 2981
mp 9434 11143 10440
mp 7923 11144 2981
refl 10481
law 11146
subst 10899 10481 17 11145 11147
subst 10898 17 10481 11148 10730
subst 10738 17 10478 10895 11149
subst 10491 10494 9379 10735 11150
* 5 112
* 1 11152
* 112 379
* 5 11154
* 1 11155
* 379 527
* 112 11157
* 5 11158
* 1 11159
* 5 10542
* 1 11161
* 5 127
* 1 11163
* 127 379
* 5 11165
* 1 11166
* 127 11157
* 5 11168
* 1 11169
* 127 527
* 5 11171
* 1 11172
+ 11170 11173
+ 11167 11174
+ 11164 11175
+ 11162 11176
+ 11160 11177
+ 11156 11178
+ 11153 11179
= 1 10490
+ 11160 11162
+ 11156 11182
+ 11153 11183
+ 11176 11184
* 17 11157
* 5 11186
* 527 534
* 379 11188
* 17 11189
* 5 11190
* 379 534
* 17 11192
* 5 11193
+ 11191 11194
+ 11187 11195
+ 8046 11196
* 17 127
* 5 11198
* 17 11171
* 5 11200
* 127 11188
* 17 11202
* 5 11203
* 127 534
* 17 11205
* 5 11206
+ 11204 11207
+ 11201 11208
+ 11199 11209
+ 11197 11210
= 11211 1
+ 11162 11175
+ 11160 11213
+ 11156 11214
+ 11153 11215
+ 11164 11216
+ 11207 11196
+ 11204 11218
+ 11201 11219
+ 11199 11220
+ 8046 11221
= 11222 1
+ 11164 11215
+ 11153 11224
+ 8046 11220
+ 11199 11226
+ 11199 1
= 11227 11228
= 11226 1
+ 11164 11214
+ 11156 11231
+ 8046 11219
+ 11201 11233
+ 11201 1
= 11234 11235
= 11233 1
+ 11164 11213
+ 11160 11238
+ 8046 11218
+ 11204 11240
+ 11204 1
= 11241 11242
+ 11207 1
+ 8046 11244
+ 8046 1
+ 11207 11246
= 11245 11247
* 17 10542
+ 11249 8
+ 11249 1
+ 5 11251
= 11250 11252
all 11253
spec 34 11164 2981
spec 11254 11162 11255
spec 11248 11175 11256
refl 11239
law 11258
subst 11243 11238 11177 11257 11259
+ 8046 11242
+ 11204 11246
= 11261 11262
spec 11254 11160 11255
spec 11263 11213 11264
subst 11237 11239 11178 11260 11265
refl 11232
law 11267
subst 11236 11231 11178 11266 11268
+ 8046 11235
+ 11201 11246
= 11270 11271
spec 11254 11156 11255
spec 11272 11214 11273
subst 11230 11232 11179 11269 11274
refl 11225
law 11276
subst 11229 11224 11179 11275 11277
+ 8046 11228
+ 11199 11246
= 11279 11280
spec 11254 11153 11255
spec 11281 11215 11282
subst 11223 11225 11180 11278 11283
+ 11175 11184
+ 11164 11285
+ 11196 11210
+ 8046 11287
= 11288 11246
= 11287 1
+ 11162 11174
+ 11160 11291
+ 11156 11292
+ 11153 11293
+ 11167 11294
+ 11207 11195
+ 11204 11296
+ 11201 11297
+ 11199 11298
+ 11187 11299
= 11300 1
+ 11167 11293
+ 11153 11302
+ 11187 11298
+ 11199 11304
= 11305 11228
= 11304 1
+ 11167 11292
+ 11156 11308
+ 11187 11297
+ 11201 11310
= 11311 11235
= 11310 1
+ 11167 11291
+ 11160 11314
+ 11187 11296
+ 11204 11316
= 11317 11242
+ 11187 11244
+ 11187 1
+ 11207 11320
= 11319 11321
* 112 11188
* 17 11323
+ 11324 8
+ 11324 1
+ 5 11326
= 11325 11327
all 11328
spec 34 11167 2981
spec 11329 11162 11330
spec 11322 11174 11331
refl 11315
law 11333
subst 11318 11314 11213 11332 11334
+ 11187 11242
+ 11204 11320
= 11336 11337
spec 11329 11160 11330
spec 11338 11291 11339
subst 11313 11315 11214 11335 11340
refl 11309
law 11342
subst 11312 11308 11214 11341 11343
+ 11187 11235
+ 11201 11320
= 11345 11346
spec 11329 11156 11330
spec 11347 11292 11348
subst 11307 11309 11215 11344 11349
refl 11303
law 11351
subst 11306 11302 11215 11350 11352
+ 11187 11228
+ 11199 11320
= 11354 11355
spec 11329 11153 11330
spec 11356 11293 11357
subst 11301 11303 11216 11353 11358
+ 11174 11184
+ 11167 11360
+ 11195 11210
+ 11187 11362
= 11363 11320
= 11362 1
+ 11162 11173
+ 11160 11366
+ 11156 11367
+ 11153 11368
+ 11170 11369
+ 11207 11194
+ 11204 11371
+ 11201 11372
+ 11199 11373
+ 11191 11374
= 11375 1
+ 11170 11368
+ 11153 11377
+ 11191 11373
+ 11199 11379
= 11380 11228
= 11379 1
+ 11170 11367
+ 11156 11383
+ 11191 11372
+ 11201 11385
= 11386 11235
= 11385 1
+ 11170 11366
+ 11160 11389
+ 11191 11371
+ 11204 11391
= 11392 11242
+ 11191 11244
+ 11191 1
+ 11207 11395
= 11394 11396
* 534 705
* 527 11398
* 112 11399
* 17 11400
+ 11401 8
+ 11401 1
+ 5 11403
= 11402 11404
all 11405
spec 34 11170 2981
spec 11406 11162 11407
spec 11397 11173 11408
refl 11390
law 11410
subst 11393 11389 11291 11409 11411
+ 11191 11242
+ 11204 11395
= 11413 11414
spec 11406 11160 11407
spec 11415 11366 11416
subst 11388 11390 11292 11412 11417
refl 11384
law 11419
subst 11387 11383 11292 11418 11420
+ 11191 11235
+ 11201 11395
= 11422 11423
spec 11406 11156 11407
spec 11424 11367 11425
subst 11382 11384 11293 11421 11426
refl 11378
law 11428
subst 11381 11377 11293 11427 11429
+ 11191 11228
+ 11199 11395
= 11431 11432
spec 11406 11153 11407
spec 11433 11368 11434
subst 11376 11378 11294 11430 11435
+ 11173 11184
+ 11170 11437
+ 11194 11210
+ 11191 11439
= 11440 11395
= 11439 1
+ 11173 11183
+ 11153 11443
+ 11194 11209
+ 11199 11445
= 11446 11228
= 11445 1
+ 11173 11182
+ 11156 11449
+ 11194 11208
+ 11201 11451
= 11452 11235
= 11451 1
+ 11173 11162
+ 11160 11455
+ 11194 11207
+ 11204 11457
= 11458 11242
+ 11194 1
+ 1 11194
= 11460 11461
spec 15 11173 2981
spec 11462 11162 11463
refl 11456
law 11465
subst 11459 11455 11366 11464 11466
+ 11194 11242
+ 11204 11460
= 11468 11469
* 527 705
* 112 11471
* 17 11472
+ 11473 8
+ 11473 1
+ 5 11475
= 11474 11476
all 11477
spec 34 11173 2981
spec 11478 11160 11479
spec 11470 11162 11480
subst 11454 11456 11367 11467 11481
refl 11450
law 11483
subst 11453 11449 11367 11482 11484
+ 11194 11235
+ 11201 11460
= 11486 11487
spec 11478 11156 11479
spec 11488 11182 11489
subst 11448 11450 11368 11485 11490
refl 11444
law 11492
subst 11447 11443 11368 11491 11493
+ 11194 11228
+ 11199 11460
= 11495 11496
spec 11478 11153 11479
spec 11497 11183 11498
subst 11442 11444 11369 11494 11499
refl 11438
law 11501
subst 11441 11437 11369 11500 11502
+ 11195 1
+ 11191 11460
= 11504 11505
+ 11401 5
+ 11507 1
= 11508 11402
all 11509
spec 23 11170 2981
spec 11510 11173 11511
spec 11506 11184 11512
subst 11365 11438 11370 11503 11513
subst 11365 11370 11294 11436 11514
refl 11361
law 11516
subst 11364 11360 11294 11515 11517
+ 11196 1
+ 11187 11504
= 11519 11520
+ 11324 5
+ 11522 1
= 11523 11325
all 11524
spec 23 11167 2981
spec 11525 11174 11526
spec 11521 11184 11527
subst 11290 11361 11295 11518 11528
subst 11290 11295 11216 11359 11529
refl 11286
law 11531
subst 11289 11285 11216 11530 11532
+ 11197 1
+ 8046 11519
= 11534 11535
+ 11249 5
+ 11537 1
= 11538 11250
all 11539
spec 23 11164 2981
spec 11540 11175 11541
spec 11536 11184 11542
subst 11212 11286 11217 11533 11543
subst 11212 11217 11180 11284 11544
+ 11176 10482
+ 11197 10489
= 11547 11534
= 10489 1
+ 11153 11162
* 4797 11550
+ 11199 11207
* 10187 11552
= 11553 1
+ 11156 11160
+ 11550 11555
+ 11201 11204
+ 11552 11557
= 11558 1
+ 11162 11555
+ 11153 11560
+ 11207 11557
+ 11199 11562
= 11563 11228
= 11562 1
+ 11162 11160
+ 11156 11566
+ 11207 11204
+ 11201 11568
= 11569 11235
+ 1 11207
= 11244 11571
spec 15 11162 2981
spec 11572 11160 11573
refl 11567
law 11575
subst 11570 11566 11182 11574 11576
+ 11207 11235
+ 11201 11244
= 11578 11579
* 379 705
* 112 11581
* 17 11582
+ 11583 8
+ 11583 1
+ 5 11585
= 11584 11586
all 11587
spec 34 11162 2981
spec 11588 11156 11589
spec 11580 11160 11590
subst 11565 11567 11183 11577 11591
refl 11561
law 11593
subst 11564 11560 11183 11592 11594
+ 11552 1
+ 11199 11244
= 11596 11597
* 17 11154
+ 11599 5
+ 11600 1
+ 11599 8
= 11601 11602
all 11603
spec 23 11153 2981
spec 11604 11162 11605
spec 11598 11555 11606
subst 11559 11561 11184 11595 11607
* 51 11550
* 379 11550
+ 11609 11610
* 51 11552
* 527 11552
+ 11612 11613
= 11614 1
+ 11550 11610
+ 11552 11613
= 11617 11596
= 11613 1
* 379 11153
* 379 11162
+ 11620 11621
* 527 11199
* 527 11207
+ 11623 11624
= 11625 1
+ 11156 11621
+ 11201 11624
= 11628 11235
= 11624 1
* 379 11161
* 1 11631
* 527 11206
* 5 11633
= 11634 59
= 11633 1
* 379 10542
* 5 11637
* 527 11205
* 17 11639
= 11640 70
= 11639 1
* 11154 527
* 11171 1
* 127 8033
= 11644 11645
* 8080 1
* 379 59
= 11647 11648
all 11649
spec 86 112 2981
spec 11650 379 11651
spec 11646 527 11652
* 379 112
* 11654 527
* 527 127
* 11656 534
= 11657 9061
spec 8061 112 8062
refl 11655
law 11660
subst 11658 11654 11154 11659 11661
= 1 11657
* 11656 1
* 127 1
* 527 11665
= 11664 11666
spec 8098 112 8099
spec 11667 527 11668
subst 11663 11655 11637 11669 11661
subst 11642 11655 11643 11662 11670
subst 11642 11643 11158 11653 11671
refl 11638
law 11673
subst 11641 11637 11158 11672 11674
* 8067 10542
spec 8072 10542 8078
* 8080 10542
* 8082 11205
* 1 11205
= 11679 11680
refl 11678
law 11682
subst 11681 8080 8067 8086 11683
= 1 11679
spec 8093 10542 8100
subst 11685 11678 11631 11686 11683
subst 11636 11678 11676 11684 11687
subst 11636 11676 11638 11677 11688
subst 11636 11638 11159 11675 11689
refl 11632
law 11691
subst 11635 11631 11159 11690 11692
* 1 379
* 11694 11161
* 9081 1
* 5 8033
= 11696 11697
spec 86 1 2981
spec 85 379 11699
spec 11698 11161 11700
* 379 1
* 11702 11161
* 9089 11206
* 1 11206
= 11704 11705
spec 8061 1 8062
refl 11703
law 11708
subst 11706 11702 11694 11707 11709
= 1 11704
* 9089 1
* 527 59
= 11712 11713
spec 8098 1 8099
spec 11714 11161 11715
subst 11711 11703 11621 11716 11709
subst 11630 11703 11695 11710 11717
subst 11630 11695 11632 11701 11718
subst 11630 11632 11160 11693 11719
refl 11627
law 11721
subst 11629 11621 11160 11720 11722
+ 1 11624
= 11625 11724
= 11623 1
* 379 11152
* 1 11727
* 527 11198
* 5 11729
= 11730 59
= 11729 1
* 5 11654
* 17 11656
= 11734 70
refl 11733
law 11736
subst 11735 11654 11154 11659 11737
* 8067 112
spec 8072 112 8078
* 8080 112
* 8082 127
* 1 127
= 11742 11743
refl 11741
law 11745
subst 11744 8080 8067 8086 11746
= 1 11742
spec 8093 112 8100
subst 11748 11741 11727 11749 11746
subst 11732 11741 11739 11747 11750
subst 11732 11739 11733 11740 11751
subst 11732 11733 11155 11738 11752
refl 11728
law 11754
subst 11731 11727 11155 11753 11755
* 11694 11152
spec 11698 11152 11700
* 11702 11152
* 9089 11198
* 1 11198
= 11760 11761
refl 11759
law 11763
subst 11762 11702 11694 11707 11764
= 1 11760
spec 11714 11152 11715
subst 11766 11759 11620 11767 11764
subst 11726 11759 11757 11765 11768
subst 11726 11757 11728 11758 11769
subst 11726 11728 11156 11756 11770
refl 11622
law 11772
subst 11725 11620 11156 11771 11773
subst 11626 11627 11555 11723 11774
* 527 11228
+ 11623 8033
= 11776 11777
* 534 8
+ 8094 8032
= 11779 11780
all 11781
spec 74 379 2981
spec 11782 11153 11783
spec 11778 11162 11784
subst 11619 11622 11555 11775 11785
refl 11616
law 11787
subst 11618 11610 11555 11786 11788
+ 1 11613
= 11614 11790
= 11612 1
* 51 11153
* 51 11162
+ 11793 11794
* 51 11199
* 51 11207
+ 11796 11797
= 11798 1
+ 11153 11794
+ 11199 11797
= 11801 11228
spec 56 11162 2981
refl 11800
law 11804
subst 11802 11794 11162 11803 11805
+ 1 11797
= 11798 11807
spec 56 11153 2981
refl 11795
law 11810
subst 11808 11793 11153 11809 11811
subst 11799 11800 11550 11806 11812
* 51 11228
+ 11796 55
= 11814 11815
* 51 8
+ 732 55
= 11817 11818
all 11819
spec 74 51 2981
spec 11820 11153 11821
spec 11816 11162 11822
subst 11792 11795 11550 11813 11823
refl 11611
law 11825
subst 11791 11609 11550 11824 11826
subst 11615 11616 11556 11789 11827
spec 10686 11550 10687
subst 11554 11611 11556 11828 11829
subst 11554 11556 11184 11608 11830
* 4797 10481
* 10187 10488
= 11833 10684
= 10488 1
* 1 9081
+ 64 11836
* 11837 112
* 5 9083
+ 8050 11839
* 11840 127
= 11841 1
* 64 112
* 11836 112
+ 11843 11844
* 8050 127
* 11839 127
+ 11846 11847
= 11848 1
+ 11153 11844
+ 11199 11847
= 11851 11228
= 11847 1
* 9081 112
* 1 11854
* 9083 127
* 5 11856
= 11857 59
= 11856 1
* 5 8057
* 534 127
* 17 11861
= 11862 70
spec 9075 112 9076
refl 11860
law 11865
subst 11863 8057 10542 11864 11866
spec 9086 112 9087
subst 11859 11860 11161 11867 11868
refl 11855
law 11870
subst 11858 11854 11161 11869 11871
* 11839 1
* 5 9084
= 11873 11874
spec 85 9081 11699
spec 11875 112 11876
subst 11853 11855 11162 11872 11877
refl 11850
law 11879
subst 11852 11844 11162 11878 11880
+ 1 11847
= 11848 11882
* 8050 1
* 5 70
= 11884 11885
spec 85 5 11699
spec 11886 112 11887
refl 11845
law 11889
subst 11883 11843 11153 11888 11890
subst 11849 11850 11550 11881 11891
* 11840 1
+ 11884 11873
= 11893 11894
+ 8052 5
* 11896 1
+ 8116 59
= 11897 11898
all 11899
spec 80 64 2981
spec 11900 11836 11901
spec 11895 112 11902
subst 11842 11845 11550 11892 11903
= 10488 11743
= 10487 1
+ 5 9081
* 11907 1
+ 17 9083
* 11909 5
= 11910 1
+ 59 11696
* 9083 5
+ 69 11913
= 11914 1
+ 64 11696
+ 8050 11913
+ 8050 1
= 11917 11918
= 11913 1
* 5 8060
* 5 534
* 17 11922
= 11923 1
* 64 527
spec 11886 527 11887
* 69 534
= 11927 9061
* 1 17
= 70 11929
spec 66 5 2981
spec 11930 1 11931
refl 4008
law 11933
subst 11928 59 64 11932 11934
= 1 11927
spec 8076 1 8077
spec 84 527 11937
subst 11936 4008 11921 11938 11934
subst 11924 4008 11925 11935 11939
subst 11924 11925 11836 11926 11940
* 17 8094
= 11942 70
spec 9075 1 9076
refl 11697
law 11945
subst 11943 8033 8060 11944 11946
spec 9086 1 9087
subst 11920 11697 11921 11947 11948
subst 11920 11921 11836 11941 11949
refl 11916
law 11951
subst 11919 11696 11836 11950 11952
+ 1 11913
= 11914 11954
refl 11912
law 11956
subst 11955 59 64 11932 11957
subst 11915 11916 11837 11953 11958
* 11909 1
+ 70 9084
= 11960 11961
* 135 1
+ 253 59
= 11963 11964
all 11965
spec 80 5 2981
spec 11966 9081 11967
spec 11962 1 11968
subst 11911 11912 11837 11959 11969
= 10487 64
= 9379 1
* 10187 5
* 10251 17
= 11974 1
+ 732 9089
+ 10518 9091
= 11977 1
+ 5 9089
+ 17 9091
= 11980 25
refl 11979
law 11982
subst 11981 9089 9081 9094 11983
+ 1 9091
= 11977 11985
spec 56 5 2981
refl 11976
law 11988
subst 11986 732 5 11987 11989
subst 11978 11979 11907 11984 11990
spec 10720 5 10721
subst 11975 11976 11907 11991 11992
= 9379 11929
refl 1265
law 11995
subst 11994 1116 10187 10287 11996
subst 11972 11973 11907 11993 11997
refl 10480
law 11999
subst 11971 1265 11907 11998 12000
subst 11906 11908 11837 11970 12001
subst 11905 10480 11837 12002 11147
subst 11835 11838 11550 11904 12003
refl 11832
law 12005
subst 11834 10481 11550 12004 12006
* 1 10488
= 10489 12008
refl 10482
law 12010
subst 12009 578 4797 10340 12011
subst 11549 11832 11551 12007 12012
subst 11549 11551 11184 11831 12013
refl 11546
law 12015
subst 11548 10482 11184 12014 12016
+ 1 10489
= 10490 12018
= 10486 1
+ 11164 11167
* 10187 12021
+ 8046 11187
* 10251 12023
= 12024 1
+ 12021 11174
+ 12023 1
+ 8046 11320
= 12027 12028
spec 11540 11167 11541
spec 12029 11174 12030
* 51 12021
* 527 12021
+ 12032 12033
* 51 12023
* 534 12023
+ 12035 12036
= 12037 1
+ 12021 12033
+ 12023 12036
= 12040 12027
= 12036 1
+ 11173 11170
spec 11462 11170 11463
* 527 11164
* 527 11167
+ 12045 12046
* 534 8046
* 534 11187
+ 12048 12049
= 12050 1
+ 11173 12046
+ 11194 12049
= 12053 11460
= 12049 1
* 527 11166
* 1 12056
* 534 11186
* 5 12058
= 12059 59
= 12058 1
* 527 11165
* 5 12062
* 534 11157
* 17 12064
= 12065 70
= 12064 1
* 527 379
* 127 12068
* 534 527
* 379 12070
= 12071 11702
spec 9075 379 9076
refl 12069
law 12074
subst 12072 12068 11157 12073 12075
* 11171 379
* 11192 1
* 379 8032
= 12078 12079
all 11714
spec 86 127 2981
spec 12081 527 12082
spec 12080 379 12083
* 11656 379
* 534 379
* 12086 527
= 12087 8060
spec 9075 127 9076
refl 12085
law 12090
subst 12088 11656 11171 12089 12091
= 1 12087
* 12086 1
* 534 11702
= 12094 12095
spec 9106 127 9107
spec 12096 379 12097
subst 12093 12085 12062 12098 12091
subst 12067 12085 12077 12092 12099
subst 12067 12077 12069 12084 12100
subst 12067 12069 11168 12076 12101
refl 12063
law 12103
subst 12066 12062 11168 12102 12104
* 9081 11165
spec 9086 11165 9087
* 9089 11165
* 9091 11157
* 1 11157
= 12109 12110
refl 12108
law 12112
subst 12111 9089 9081 9094 12113
= 1 12109
spec 9101 11165 9108
subst 12115 12108 12056 12116 12113
subst 12061 12108 12106 12114 12117
subst 12061 12106 12063 12107 12118
subst 12061 12063 11169 12105 12119
refl 12057
law 12121
subst 12060 12056 11169 12120 12122
* 8060 11166
* 11922 1
* 5 8032
= 12125 12126
spec 85 527 11699
spec 12127 11166 12128
* 8033 11166
* 8094 11186
* 1 11186
= 12131 12132
refl 12130
law 12134
subst 12133 8033 8060 11944 12135
= 1 12131
spec 9106 1 9107
spec 8097 11166 12138
subst 12137 12130 12046 12139 12135
subst 12055 12130 12124 12136 12140
subst 12055 12124 12057 12129 12141
subst 12055 12057 11170 12123 12142
refl 12052
law 12144
subst 12054 12046 11170 12143 12145
+ 1 12049
= 12050 12147
= 12048 1
* 527 11163
* 1 12150
* 534 8045
* 5 12152
= 12153 59
= 12152 1
* 5 11656
* 17 12086
= 12157 70
refl 12156
law 12159
subst 12158 11656 11171 12089 12160
* 9081 127
spec 9086 127 9087
* 9089 127
* 9091 379
= 12165 11694
refl 12164
law 12167
subst 12166 9089 9081 9094 12168
= 1 12165
spec 9101 127 9108
subst 12170 12164 12150 12171 12168
subst 12155 12164 12162 12169 12172
subst 12155 12162 12156 12163 12173
subst 12155 12156 11172 12161 12174
refl 12151
law 12176
subst 12154 12150 11172 12175 12177
* 8060 11163
spec 12127 11163 12128
* 8033 11163
* 8094 8045
* 1 8045
= 12182 12183
refl 12181
law 12185
subst 12184 8033 8060 11944 12186
= 1 12182
spec 8097 11163 12138
subst 12188 12181 12045 12189 12186
subst 12149 12181 12179 12187 12190
subst 12149 12179 12151 12180 12191
subst 12149 12151 11173 12178 12192
refl 12047
law 12194
subst 12148 12045 11173 12193 12195
subst 12051 12052 12043 12146 12196
* 534 11246
+ 12048 8032
= 12198 12199
* 705 8
* 705 1
+ 9102 12202
= 12201 12203
all 12204
spec 74 527 2981
spec 12205 11164 12206
spec 12200 11167 12207
subst 12042 12047 12043 12197 12208
subst 12042 12043 11174 12044 12209
refl 12039
law 12211
subst 12041 12033 11174 12210 12212
+ 1 12036
= 12037 12214
= 12035 1
* 51 11164
* 51 11167
+ 12217 12218
* 51 8046
* 51 11187
+ 12220 12221
= 12222 1
+ 11164 12218
+ 8046 12221
= 12225 11246
spec 56 11167 2981
refl 12224
law 12228
subst 12226 12218 11167 12227 12229
+ 1 12221
= 12222 12231
spec 56 11164 2981
refl 12219
law 12234
subst 12232 12217 11164 12233 12235
subst 12223 12224 12021 12230 12236
* 51 11246
+ 12220 55
= 12238 12239
spec 11820 11164 11821
spec 12240 11167 12241
subst 12216 12219 12021 12237 12242
refl 12034
law 12244
subst 12215 12032 12021 12243 12245
subst 12038 12039 12026 12213 12246
spec 10720 12021 10721
subst 12025 12034 12026 12247 12248
subst 12025 12026 11176 12031 12249
* 10187 10478
* 10251 10485
= 12252 10718
= 10485 1
* 1 8067
+ 64 12255
* 12256 127
+ 8050 9057
* 12258 379
= 12259 1
* 64 127
* 12255 127
+ 12261 12262
* 9057 379
+ 8115 12264
= 12265 1
+ 11164 12262
+ 8046 12264
= 12268 11246
= 12264 1
* 8067 127
* 1 12271
* 8069 379
* 5 12273
= 12274 59
= 12273 1
* 379 127
* 5 12277
* 17 12068
= 12279 70
spec 8061 127 8062
refl 12278
law 12282
subst 12280 12277 11165 12281 12283
spec 8072 127 8078
subst 12276 12278 11166 12284 12285
refl 12272
law 12287
subst 12275 12271 11166 12286 12288
* 9057 1
* 5 8070
= 12290 12291
spec 85 8067 11699
spec 12292 127 12293
subst 12270 12272 11167 12289 12294
refl 12267
law 12296
subst 12269 12262 11167 12295 12297
+ 1 12264
= 12265 12299
spec 11886 127 11887
refl 12263
law 12302
subst 12300 12261 11164 12301 12303
subst 12266 12267 12021 12298 12304
* 12258 1
+ 11884 12290
= 12306 12307
spec 11900 12255 11901
spec 12308 127 12309
subst 12260 12263 12021 12305 12310
= 10485 11694
= 10484 1
+ 1 11694
* 5 12314
* 17 11907
= 12316 1
* 5 11694
+ 59 12318
* 17 9081
+ 69 12320
= 12321 1
+ 64 12318
+ 8050 12320
= 12324 11918
= 12320 1
* 64 379
spec 11886 379 11887
= 8037 8060
refl 2245
law 12330
subst 12329 59 64 11932 12331
= 1 8037
spec 84 379 11937
subst 12333 2245 12318 12334 12331
subst 12326 2245 12327 12332 12335
subst 12326 12327 12255 12328 12336
refl 12323
law 12338
subst 12325 12318 12255 12337 12339
+ 1 12320
= 12321 12341
refl 12319
law 12343
subst 12342 59 64 11932 12344
subst 12322 12323 12256 12340 12345
* 112 8
+ 148 253
= 12347 12348
all 12349
spec 74 5 2981
spec 12350 1 12351
spec 72 11694 12352
subst 12317 12319 12256 12346 12353
= 10484 70
= 1265 1
* 4797 1
= 11973 1
+ 55 11702
= 11976 1
+ 1 11702
= 11979 8
refl 12361
law 12363
subst 12362 11702 11694 11707 12364
+ 1 9089
= 11976 12366
spec 56 1 2981
refl 12359
law 12369
subst 12367 55 1 12368 12370
subst 12360 12361 12314 12365 12371
spec 10686 1 10687
subst 12358 12359 12314 12372 12373
= 1265 64
refl 9376
law 12376
subst 12375 578 4797 10340 12377
subst 12356 12357 12314 12374 12378
refl 10477
law 12380
subst 12355 9376 12314 12379 12381
subst 12313 12315 12256 12354 12382
subst 12312 10477 12256 12383 10894
subst 12254 12257 12021 12311 12384
refl 12251
law 12386
subst 12253 10478 12021 12385 12387
* 1 10485
= 10486 12389
refl 10479
law 12391
subst 12390 1116 10187 10287 12392
subst 12020 12251 12022 12388 12393
subst 12020 12022 11176 12250 12394
refl 10483
law 12396
subst 12019 10479 11176 12395 12397
subst 10491 11546 11185 12017 12398
subst 10491 11185 11180 11545 12399
subst 11181 10483 11180 12400 12397
* 5 11157
* 1 12402
+ 12403 11836
+ 12255 12404
+ 64 12405
* 12406 976
* 17 11188
* 5 12408
+ 12409 11839
+ 9057 12410
+ 8050 12411
+ 127 379
* 12412 12413
= 12414 1
+ 11153 11164
+ 12416 11215
+ 11199 8046
+ 12418 11220
= 12419 1
+ 12418 1
= 12421 11280
spec 11604 11164 11605
spec 12422 11215 12423
subst 12420 11225 11180 11278 12424
* 64 976
* 12405 976
+ 12426 12427
* 8050 12413
* 12411 12413
+ 12429 12430
= 12431 1
+ 12416 12427
+ 12418 12430
= 12434 12421
= 12430 1
+ 11156 11167
+ 12437 11292
+ 11201 11187
+ 12439 11297
= 12440 1
+ 12439 1
= 12442 11346
* 112 11192
* 17 12444
+ 12445 5
+ 12446 1
+ 12445 8
= 12447 12448
all 12449
spec 23 11156 2981
spec 12450 11167 12451
spec 12443 11292 12452
subst 12441 11309 11215 11344 12453
* 12255 976
* 12404 976
+ 12455 12456
* 9057 12413
* 12410 12413
+ 12458 12459
= 12460 1
+ 12437 12456
+ 12439 12459
= 12463 12442
= 12459 1
+ 11160 11170
+ 12466 11366
+ 11204 11191
+ 12468 11371
= 12469 1
+ 12468 1
= 12471 11414
* 379 11398
* 112 12473
* 17 12474
+ 12475 5
+ 12476 1
+ 12475 8
= 12477 12478
all 12479
spec 23 11160 2981
spec 12480 11170 12481
spec 12472 11366 12482
subst 12470 11390 11292 11412 12483
* 12403 976
* 11836 976
+ 12485 12486
* 12409 12413
* 11839 12413
+ 12488 12489
= 12490 1
+ 12466 12486
+ 12468 12489
= 12493 12471
= 12489 1
* 11836 127
+ 11844 12496
* 11839 379
+ 11847 12498
= 12499 1
+ 11162 12496
+ 11207 12498
= 12502 11244
= 12498 1
* 1 12162
* 9083 379
* 5 12506
= 12507 59
= 12506 1
subst 12509 12156 11172 12161 12163
refl 12505
law 12511
subst 12508 12162 11172 12510 12512
spec 11875 127 11876
subst 12504 12505 11173 12513 12514
refl 12501
law 12516
subst 12503 12496 11173 12515 12517
+ 1 12498
= 12499 12519
refl 12497
law 12521
subst 12520 11844 11162 11878 12522
subst 12500 12501 11366 12518 12523
* 11839 128
+ 11847 11873
= 12525 12526
* 112 705
* 17 12528
* 12529 8
* 12529 5
* 12529 1
+ 12531 12532
= 12530 12533
all 12534
spec 74 11836 2981
spec 12535 112 12536
spec 12527 127 12537
subst 12495 12497 11366 12524 12538
refl 12492
law 12540
subst 12494 12486 11366 12539 12541
+ 1 12489
= 12490 12543
= 12488 1
* 12403 112
* 12403 127
+ 12546 12547
* 12409 127
* 12409 379
+ 12549 12550
= 12551 1
+ 11160 12547
+ 11204 12550
= 12554 11242
= 12550 1
* 12402 127
* 1 12557
* 12408 379
* 5 12559
= 12560 59
= 12559 1
* 11157 127
* 5 12563
* 11188 379
* 17 12565
= 12566 70
= 12565 1
* 379 11171
* 527 11192
= 12570 1
* 11165 527
* 11157 1
* 379 8033
= 12573 12574
spec 12081 379 12082
spec 12575 527 12576
* 12277 527
* 12068 534
= 12579 9061
refl 12578
law 12581
subst 12580 12277 11165 12281 12582
= 1 12579
* 12068 1
* 527 11702
= 12585 12586
spec 8098 127 8099
spec 12587 527 12588
subst 12584 12578 12569 12589 12582
subst 12571 12578 12572 12583 12590
subst 12571 12572 11168 12577 12591
* 379 11656
* 527 12086
= 12594 8033
refl 12593
law 12596
subst 12595 11656 11171 12089 12597
* 11188 1
* 527 8032
= 12599 12600
spec 8098 527 8099
spec 12601 127 12602
subst 12568 12593 12569 12598 12603
subst 12568 12569 11168 12592 12604
refl 12564
law 12606
subst 12567 12563 11168 12605 12607
* 12408 1
* 17 12599
= 12609 12610
spec 8076 11157 8077
spec 12611 127 12612
subst 12562 12564 11169 12608 12613
refl 12558
law 12615
subst 12561 12557 11169 12614 12616
* 12409 1
* 5 12609
= 12618 12619
spec 85 12402 11699
spec 12620 127 12621
subst 12556 12558 11170 12617 12622
refl 12553
law 12624
subst 12555 12547 11170 12623 12625
+ 1 12550
= 12551 12627
= 12549 1
* 12402 112
* 1 12630
* 12408 127
* 5 12632
= 12633 59
= 12632 1
* 11157 112
* 5 12636
* 11188 127
* 17 12638
= 12639 70
= 12638 1
* 379 8057
* 527 11861
= 12643 8033
refl 12642
law 12645
subst 12644 8057 10542 11864 12646
spec 12601 112 12602
subst 12641 12642 11637 12647 12648
subst 12641 11637 11158 11672 12649
refl 12637
law 12651
subst 12640 12636 11158 12650 12652
spec 12611 112 12612
subst 12635 12637 11159 12653 12654
refl 12631
law 12656
subst 12634 12630 11159 12655 12657
spec 12620 112 12621
subst 12629 12631 11160 12658 12659
refl 12548
law 12661
subst 12628 12546 11160 12660 12662
subst 12552 12553 12466 12626 12663
* 12409 128
+ 12549 12618
= 12665 12666
* 112 11398
* 17 12668
* 12669 8
* 12669 5
* 12669 1
+ 12671 12672
= 12670 12673
all 12674
spec 74 12403 2981
spec 12675 112 12676
spec 12667 127 12677
subst 12545 12548 12466 12664 12678
refl 12487
law 12680
subst 12544 12485 12466 12679 12681
subst 12491 12492 12467 12542 12682
* 12410 1
+ 12618 11873
= 12684 12685
+ 12669 5
* 12687 1
+ 12672 59
= 12688 12689
all 12690
spec 80 12403 2981
spec 12691 11836 12692
spec 12686 976 12693
subst 12465 12487 12467 12683 12694
subst 12465 12467 11292 12484 12695
refl 12462
law 12697
subst 12464 12456 11292 12696 12698
+ 1 12459
= 12460 12700
= 12458 1
* 12255 112
+ 12703 12262
* 9057 127
+ 12705 12264
= 12706 1
+ 11156 12262
+ 11201 12264
= 12709 11235
refl 12708
law 12711
subst 12710 12262 11167 12295 12712
= 12706 12299
= 12705 1
* 1 11739
* 8069 127
* 5 12717
= 12718 59
= 12717 1
subst 12720 11733 11155 11738 11740
refl 12716
law 12722
subst 12719 11739 11155 12721 12723
spec 12292 112 12293
subst 12715 12716 11156 12724 12725
refl 12704
law 12727
subst 12714 12703 11156 12726 12728
subst 12707 12708 12437 12713 12729
* 9057 128
+ 12705 12290
= 12731 12732
* 17 10611
* 12734 8
* 12734 5
* 12734 1
+ 12736 12737
= 12735 12738
all 12739
spec 74 12255 2981
spec 12740 112 12741
spec 12733 127 12742
subst 12702 12704 12437 12730 12743
refl 12457
law 12745
subst 12701 12455 12437 12744 12746
subst 12461 12462 12438 12699 12747
* 12411 1
+ 12290 12684
= 12749 12750
+ 12734 5
* 12752 1
+ 12737 59
= 12753 12754
all 12755
spec 80 12255 2981
spec 12756 12404 12757
spec 12751 976 12758
subst 12436 12457 12438 12748 12759
subst 12436 12438 11215 12454 12760
refl 12433
law 12762
subst 12435 12427 11215 12761 12763
+ 1 12430
= 12431 12765
= 12429 1
+ 11843 12261
+ 11846 8115
= 12769 1
+ 11153 12261
+ 11199 8115
= 12772 11228
refl 12771
law 12774
subst 12773 12261 11164 12301 12775
+ 1 8115
= 12769 12777
refl 12768
law 12779
subst 12778 11843 11153 11888 12780
subst 12770 12771 12416 12776 12781
* 8050 128
+ 11846 11884
= 12783 12784
* 8052 8
* 8052 5
+ 12787 8116
= 12786 12788
all 12789
spec 74 64 2981
spec 12790 112 12791
spec 12785 127 12792
subst 12767 12768 12416 12782 12793
refl 12428
law 12795
subst 12766 12426 12416 12794 12796
subst 12432 12433 12417 12764 12797
* 12412 1
+ 11884 12749
= 12799 12800
spec 11900 12405 11901
spec 12801 976 12802
subst 12415 12428 12417 12798 12803
subst 12415 12417 11180 12425 12804
* 12406 1456
* 12412 2391
= 12807 12799
+ 1 379
= 2755 12809
spec 15 127 2981
spec 12810 112 12811
refl 12806
law 12813
subst 12808 1456 976 12812 12814
* 1 2391
= 10475 12816
= 10474 1
* 11907 12314
* 11909 11907
= 12820 1
+ 12256 12404
+ 12258 1
+ 9057 1
+ 8050 12824
= 12823 12825
+ 11896 1
+ 8052 8
= 12827 12828
all 12829
spec 23 64 2981
spec 12830 12255 12831
spec 12826 12404 12832
* 9081 12314
+ 12315 12834
* 9083 11907
+ 12316 12836
= 12837 1
+ 12256 12834
+ 12258 12836
= 12840 12823
= 12836 1
+ 11836 12403
+ 11839 1
+ 1 11839
= 12844 12845
spec 15 11836 2981
spec 12846 12403 12847
* 9081 11694
+ 11696 12849
* 9083 9081
+ 11913 12851
= 12852 1
+ 11836 12849
+ 11839 12851
= 12855 12844
= 12851 1
* 5 12110
* 5 11188
* 17 12859
= 12860 1
* 64 11157
spec 11886 11157 11887
* 59 11157
* 69 11188
* 1 11188
= 12865 12866
refl 12864
law 12868
subst 12867 59 64 11932 12869
= 1 12865
spec 84 11157 11937
subst 12871 12864 12858 12872 12869
subst 12861 12864 12862 12870 12873
subst 12861 12862 12403 12863 12874
* 527 11694
* 5 12876
* 534 9081
* 17 12878
= 12879 70
= 12878 1
* 1 12068
* 5 12070
= 12883 59
refl 12882
law 12885
subst 12884 12068 11157 12073 12886
* 8060 379
spec 12127 379 12128
* 8033 379
* 8094 527
= 12891 8060
refl 12890
law 12893
subst 12892 8033 8060 11944 12894
= 1 12891
spec 8097 379 12138
subst 12896 12890 12876 12897 12894
subst 12881 12890 12888 12895 12898
subst 12881 12888 12882 12889 12899
subst 12881 12882 12110 12887 12900
refl 12877
law 12902
subst 12880 12876 12110 12901 12903
spec 9086 11694 9087
subst 12857 12877 12858 12904 12905
subst 12857 12858 12403 12875 12906
refl 12854
law 12908
subst 12856 12849 12403 12907 12909
+ 1 12851
= 12852 12911
refl 12850
law 12913
subst 12912 11696 11836 11950 12914
subst 12853 12854 12843 12910 12915
* 9083 8
+ 11913 9084
= 12917 12918
* 12528 8
* 12528 5
* 12528 1
+ 12921 12922
= 12920 12923
all 12924
spec 74 9081 2981
spec 12925 1 12926
spec 12919 11694 12927
subst 12842 12850 12843 12916 12928
subst 12842 12843 12404 12848 12929
refl 12839
law 12931
subst 12841 12834 12404 12930 12932
+ 1 12836
= 12837 12934
refl 12835
law 12936
subst 12935 12315 12256 12354 12937
subst 12838 12839 12822 12933 12938
spec 11962 12314 11968
subst 12821 12835 12822 12939 12940
subst 12821 12822 12406 12833 12941
* 11907 9376
* 11909 1265
= 12944 11960
refl 12943
law 12946
subst 12945 9376 12314 12379 12947
* 1 1265
= 10474 12949
refl 9377
law 12951
subst 12950 1265 11907 11998 12952
subst 12818 12943 12819 12948 12953
subst 12818 12819 12406 12942 12954
refl 9378
law 12956
subst 12817 9377 12406 12955 12957
subst 10476 12806 12407 12815 12958
subst 10476 12407 11180 12805 12959
subst 10476 11180 10483 12401 12960
subst 10476 10483 9379 11151 12961
mp 9380 10473 12962
mp 9375 2981 12963
intro 12964
gen 12965
mp 7925 7926 12966
intro 12967
dne 12968
mp 9343 2981 12969
intro 12970
gen 12971
mp 7925 7926 12972
intro 12973
dne 12974
mp 9311 2981 12975
intro 12976
gen 12977
mp 7925 7926 12978
intro 12979
dne 12980
intro 12981
intro 12982
intro 12983
gen 12984
gen 12985
gen 12986
gen 12987
gen 12988
mp 2429 9286 12989
intro 12990
mp 1973 2981 2981
intro 12992
intro 12993
mp 1975 2981 12994
intro 12995
dne 12996
spec 1868 112 2981
mp 1797 12998 2981
intro 12999
mp 1870 12997 13000
= 8042 112
= 8043 127
* 127 112
* 13004 534
= 13005 379
* 12277 705
= 13007 527
* 12068 853
= 13009 1
= 1 534
= 6979 1884
imp 13012 89
all 13013
imp 13014 89
+ 1889 853
= 17 13016
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
imp 13015 13021
imp 13022 89
imp 13023 89
imp 1880 13024
imp 13025 89
imp 13026 89
imp 1062 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
= 8194 4484
imp 13036 89
all 13037
imp 13038 89
+ 4489 1663
= 17 13040
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
imp 13039 13045
imp 13046 89
imp 13047 89
imp 4482 13048
imp 13049 89
imp 13050 89
imp 1062 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
= 680 4484
imp 13060 89
all 13061
imp 13062 89
+ 4489 112
= 17 13064
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 13063 13069
imp 13070 89
imp 13071 89
imp 4482 13072
imp 13073 89
imp 13074 89
imp 1062 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
= 534 1
imp 13083 13084
imp 13059 13085
= 680 4616
imp 13087 89
all 13088
imp 13089 89
+ 4621 112
= 17 13091
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 13090 13096
imp 13097 89
imp 13098 89
imp 4614 13099
imp 13100 89
imp 13101 89
imp 1062 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 13110 104
imp 4641 13111
all 13112
spec 2147 1663 2981
spec 13113 527 13114
spec 13086 17 13115
mp 13035 13116 2981
mp 1909 13117 2981
refl 527
law 13119
subst 13011 527 17 13118 13120
* 11694 853
= 13122 112
= 1 527
= 5043 1921
imp 13125 89
all 13126
imp 13127 89
+ 1926 705
= 17 13129
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
imp 13128 13134
imp 13135 89
imp 13136 89
imp 1917 13137
imp 13138 89
imp 13139 89
imp 1062 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
= 680 1884
imp 13149 89
all 13150
imp 13151 89
+ 1889 112
= 17 13153
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13152 13158
imp 13159 89
imp 13160 89
imp 1880 13161
imp 13162 89
imp 13163 89
imp 1062 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
= 527 1
imp 13172 13173
imp 13035 13174
imp 13083 104
imp 4509 13176
all 13177
spec 2147 853 2981
spec 13178 379 13179
spec 13175 5 13180
mp 13148 13181 2981
mp 1946 13182 2981
refl 379
law 13184
subst 13124 379 5 13183 13185
* 70 853
= 13187 112
= 1 379
= 1859 2219
imp 13190 89
all 13191
imp 13192 89
+ 2224 534
= 17 13194
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 13193 13199
imp 13200 89
imp 13201 89
imp 2216 13202
imp 13203 89
imp 13204 89
imp 1062 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
= 5043 2184
imp 13214 89
all 13215
imp 13216 89
+ 2189 705
= 17 13218
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 13217 13223
imp 13224 89
imp 13225 89
imp 2181 13226
imp 13227 89
imp 13228 89
imp 1062 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
= 379 1
imp 10377 13238
imp 13237 13239
= 680 1921
imp 13241 89
all 13242
imp 13243 89
+ 1926 112
= 17 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13244 13250
imp 13251 89
imp 13252 89
imp 1917 13253
imp 13254 89
imp 13255 89
imp 1062 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 104
imp 1946 13265
all 13266
spec 2147 534 2981
spec 13267 127 13268
spec 13240 1 13269
mp 13213 13270 2981
imp 526 1086
all 13272
all 13273
* 298 5
s 13275
= 577 13276
imp 13277 89
all 13278
imp 13279 89
* 1 13276
+ 13281 127
= 17 13282
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
imp 13280 13287
imp 13288 89
imp 13289 89
imp 13274 13290
imp 13291 89
imp 13292 89
imp 1062 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
+ 853 534
= 1871 13302
+ 1 705
= 4765 13304
= 127 705
imp 13305 13306
= 12809 13
= 379 5
imp 13308 13309
all 13310
spec 46 112 2981
spec 13311 534 13312
spec 13307 853 13313
+ 1663 127
= 13315 1
+ 1663 705
= 1 13317
refl 13302
law 13319
subst 13318 13302 1663 2981 13320
subst 13316 1663 13302 13321 2981
mp 13303 13314 13322
subst 13301 112 534 13323 2981
mp 7973 13271 13324
refl 127
law 13326
subst 13189 127 1 13325 13327
subst 13188 1 127 13328 2981
subst 13123 5 379 13186 13329
subst 13010 17 527 13121 13330
intro 13331
mp 1948 2981 2981
intro 13333
intro 13334
mp 1950 2981 13335
intro 13336
dne 13337
mp 1948 13332 13338
intro 13339
mp 1762 2981 2981
intro 13341
intro 13342
mp 1950 2981 13343
intro 13344
dne 13345
mp 1762 13340 13346
intro 13347
mp 1951 2981 2981
intro 13349
intro 13350
mp 1953 2981 13351
intro 13352
dne 13353
mp 1951 13348 13354
intro 13355
mp 1946 2981 2981
intro 13357
intro 13358
mp 1953 2981 13359
intro 13360
dne 13361
mp 1946 13356 13362
intro 13363
mp 1954 2981 2981
intro 13365
intro 13366
mp 1956 2981 13367
intro 13368
dne 13369
mp 1954 13364 13370
intro 13371
mp 1909 2981 2981
intro 13373
intro 13374
mp 1956 2981 13375
intro 13376
dne 13377
mp 1909 13372 13378
intro 13379
mp 1957 2981 2981
intro 13381
intro 13382
mp 1959 2981 13383
intro 13384
dne 13385
mp 1957 13380 13386
intro 13387
mp 1872 2981 2981
intro 13389
intro 13390
mp 1959 2981 13391
intro 13392
dne 13393
mp 1872 13388 13394
intro 13395
mp 1960 13396 2981
mp 13008 2981 13397
intro 13398
gen 13399
mp 1962 2981 13400
intro 13401
dne 13402
mp 13006 2981 13403
intro 13404
gen 13405
mp 1965 2981 13406
intro 13407
dne 13408
mp 13003 2981 13409
intro 13410
gen 13411
mp 1968 2981 13412
intro 13413
dne 13414
mp 13002 2981 13415
intro 13416
gen 13417
mp 1971 13001 13418
intro 13419
dne 13420
intro 13421
intro 13422
intro 13423
intro 13424
intro 13425
gen 13426
gen 13427
gen 13428
gen 13429
gen 13430
gen 13431
gen 13432
mp 2160 12991 13433
intro 13434
imp 9209 1405
imp 13436 89
imp 13437 89
imp 1062 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 9220 104
imp 13446 13447
all 13448
all 13449
imp 2147 13450
all 13451
imp 2090 104
imp 2044 13453
all 13454
all 13455
ind 2147
spec 2091 5 2981
mp 2044 13458 2981
subst 7285 51 1 9197 13459
intro 13460
intro 13461
gen 13462
gen 13463
mp 13456 13457 13464
= 17 303
imp 13466 89
imp 1762 13467
imp 13468 89
imp 13469 89
all 13470
= 169 966
imp 13472 89
all 13473
imp 13474 89
imp 13475 1086
all 13476
all 13477
imp 13478 1320
imp 13479 89
imp 13480 89
imp 1062 13481
imp 13482 89
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
= 5 586
imp 13490 89
imp 8002 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 13489 13496
spec 2131 17 2981
spec 13497 5 13498
mp 13446 13499 2981
= 17 586
imp 13501 89
imp 8002 13502
imp 13503 89
imp 13504 89
all 13505
imp 13478 1531
imp 13507 89
imp 13508 89
imp 1062 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
= 169 1295
imp 13518 89
all 13519
imp 13520 89
imp 13521 1086
all 13522
all 13523
* 1217 5
s 13525
= 680 13526
imp 13527 89
all 13528
imp 13529 89
* 1 13526
+ 13531 112
= 17 13532
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
imp 13530 13537
imp 13538 89
imp 13539 89
imp 13524 13540
imp 13541 89
imp 13542 89
imp 1062 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
= 5 9376
imp 13552 89
imp 7923 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13551 13558
spec 2131 112 2981
spec 13559 5 13560
mp 13517 13561 2981
= 10493 1
mp 13501 2981 2981
intro 13564
intro 13565
mp 13503 2981 13566
intro 13567
dne 13568
subst 6581 17 586 13569 6583
= 10493 9376
imp 7923 7285
imp 1697 13572
imp 8456 104
imp 2525 13574
all 13575
spec 13576 5 2981
spec 13573 1 13577
= 112 583
imp 13579 89
imp 1731 13580
mp 1731 2981 2981
intro 13582
intro 13583
mp 13581 2981 13584
intro 13585
dne 13586
mp 1731 13578 13587
mp 8002 2981 2981
intro 13589
intro 13590
mp 13503 2981 13591
intro 13592
dne 13593
mp 8002 13588 13594
refl 583
law 13596
subst 13571 5 1 13595 13597
subst 13563 586 17 13570 13598
mp 13579 2981 2981
intro 13600
intro 13601
mp 13581 2981 13602
intro 13603
dne 13604
subst 8041 583 17 13599 13605
mp 6561 2981 13606
intro 13607
gen 13608
mp 13506 13562 13609
intro 13610
dne 13611
mp 37 2981 13612
intro 13613
gen 13614
mp 13471 13500 13615
intro 13616
dne 13617
intro 13618
intro 13619
gen 13620
gen 13621
intro 13622
gen 13623
mp 13452 13465 13624
mp 2148 13435 13625
intro 13626
imp 13471 89
= 112 586
imp 13629 89
imp 8002 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
s 10493
= 7 13636
imp 13637 89
all 13638
imp 13639 89
* 1 13636
+ 13641 5
= 112 13642
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
imp 13640 13647
imp 13648 89
imp 13649 89
all 13650
= 379 333
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 322 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
all 13661
spec 350 5 2981
spec 13662 1 13663
spec 348 112 13664
= 127 9376
imp 13666 89
imp 7923 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
spec 13670 1 2981
= 127 1055
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 1054 13678
imp 13679 89
= 527 333
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
imp 322 13685
imp 13686 89
= 527 1078
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 1076 13692
imp 13693 89
imp 13687 13694
imp 1735 13695
all 13696
all 13697
= 169 1266
imp 13699 89
all 13700
imp 13701 89
+ 1271 17
= 127 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13702 13708
imp 13709 89
imp 13710 89
imp 13698 13711
imp 13712 89
imp 13713 89
imp 13680 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
spec 8000 17 2981
s 10518
= 748 13721
imp 13722 89
all 13723
imp 13724 89
* 1 13721
+ 13726 51
= 112 13727
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 13725 13732
imp 13733 89
* 1070 127
s 13735
= 1069 13736
imp 13737 89
all 13738
imp 13739 89
* 1 13736
+ 13741 1067
= 379 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 13740 13747
imp 13748 89
imp 877 13749
imp 2107 13750
all 13751
all 13752
imp 13753 13650
imp 13754 89
imp 13755 89
imp 13734 13756
imp 13757 89
spec 13717 5 2981
mp 13734 2981 2981
= 7 399
imp 13761 89
all 13762
imp 13763 89
* 1 399
+ 13765 5
= 527 13766
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 13764 13771
imp 13772 89
+ 13276 1
* 764 379
s 13775
= 13774 13776
imp 13777 89
all 13778
imp 13779 89
* 1 13776
+ 13781 13275
= 527 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13780 13787
imp 13788 89
imp 13773 13789
imp 6377 13790
= 1069 3171
imp 13792 89
all 13793
imp 13794 89
+ 3176 1067
= 534 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13795 13801
imp 13802 89
imp 543 13803
imp 13521 13804
all 13805
spec 13806 5 2981
spec 13791 1 13807
= 4334 888
imp 13809 89
all 13810
imp 13811 89
= 4432 5
imp 13813 89
all 13814
imp 13815 89
= 680 5
imp 13817 89
all 13818
imp 13819 89
imp 13816 13820
imp 6345 13821
imp 108 3568
imp 5689 13823
all 13824
spec 125 6 2981
spec 13825 527 13826
spec 13822 1116 13827
mp 2107 13828 2981
spec 102 527 2981
mp 13812 13829 13830
mp 9206 13808 13831
mp 877 13832 2981
intro 13833
intro 13834
gen 13835
gen 13836
mp 13753 2981 13837
mp 13649 13838 2981
intro 13839
mp 13755 13760 13840
intro 13841
mp 13758 13759 13842
intro 13843
mp 13719 13720 13844
intro 13845
mp 8002 2981 13846
+ 937 1
* 979 17
s 13849
= 13848 13850
imp 13851 89
all 13852
imp 13853 89
* 1 13850
+ 13855 936
= 112 13856
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 13854 13861
imp 13862 89
= 577 13850
imp 13864 89
all 13865
imp 13866 89
+ 13855 127
= 112 13868
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 13867 13873
imp 13874 89
* 1304 112
s 13876
= 1491 13877
imp 13878 89
all 13879
imp 13880 89
* 1 13877
+ 13882 379
= 127 13883
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 13881 13888
imp 13889 89
= 7 13877
imp 13891 89
all 13892
imp 13893 89
+ 13882 5
= 127 13895
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 13894 13900
imp 13901 89
imp 13902 8041
imp 13890 13903
* 1217 127
s 13905
= 169 13906
imp 13907 89
all 13908
imp 13909 89
* 1 13906
+ 13911 17
= 379 13912
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
imp 13910 13917
imp 13918 89
= 7 13906
imp 13920 89
all 13921
imp 13922 89
+ 13911 5
= 379 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13923 13929
imp 13930 89
imp 13931 104
imp 13919 13932
all 13933
= 169 399
imp 13935 89
all 13936
imp 13937 89
+ 13765 17
= 527 13939
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
imp 13938 13944
imp 13945 89
imp 13773 104
imp 13946 13947
all 13948
all 13949
= 534 477
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 475 13955
imp 13956 89
= 534 632
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
imp 631 13962
imp 13963 89
imp 13964 104
imp 13957 13965
all 13966
all 13967
all 13968
spec 645 17 2981
spec 13969 5 13970
spec 13950 576 13971
spec 13934 112 13972
spec 13904 586 13973
mp 13875 13974 2981
= 1491 578
imp 13976 89
all 13977
imp 13978 89
= 3928 1116
imp 13980 89
all 13981
imp 13982 89
s 10496
= 7 13984
imp 13985 89
all 13986
imp 13987 89
* 1 13984
+ 13989 5
= 127 13990
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
imp 13988 13995
imp 13996 89
+ 1266 1
= 13998 13877
imp 13999 89
all 14000
imp 14001 89
+ 13882 1265
= 127 14003
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 14002 14008
imp 14009 89
imp 13997 14010
imp 13983 14011
imp 9206 13750
all 14013
spec 14014 127 2981
spec 14012 1 14015
spec 92 576 2981
mp 13979 14016 14017
mp 13649 14018 2981
mp 13863 13975 14019
mp 13629 13847 14020
intro 14021
mp 13632 13673 14022
intro 14023
mp 13672 2981 14024
intro 14025
gen 14026
mp 13651 13665 14027
intro 14028
dne 14029
intro 14030
mp 912 2981 2981
intro 14032
intro 14033
mp 2093 2981 14034
intro 14035
dne 14036
mp 912 14031 14037
intro 14038
mp 1123 2981 2981
intro 14040
intro 14041
mp 2093 2981 14042
intro 14043
dne 14044
mp 1123 14039 14045
intro 14046
mp 2094 2981 2981
intro 14048
intro 14049
mp 2096 2981 14050
intro 14051
dne 14052
mp 2094 14047 14053
intro 14054
mp 1062 2981 2981
intro 14056
intro 14057
mp 2096 2981 14058
intro 14059
dne 14060
mp 1062 14055 14061
intro 14062
mp 2097 14063 2981
mp 13635 2981 14064
intro 14065
gen 14066
mp 2099 2981 14067
intro 14068
dne 14069
mp 13628 2981 14070
intro 14071
gen 14072
mp 2102 2981 14073
intro 14074
dne 14075
intro 14076
gen 14077
gen 14078
mp 2132 13627 14079
intro 14080
= 5 51
= 17 51
= 577 13721
imp 14084 89
all 14085
imp 14086 89
+ 13726 127
= 112 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 14087 14093
imp 14094 89
= 7 13721
imp 14096 89
all 14097
imp 14098 89
+ 13726 5
= 112 14100
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 14099 14105
imp 14106 89
imp 14107 6565
imp 14095 14108
s 10521
= 169 14110
imp 14111 89
all 14112
imp 14113 89
* 1 14110
+ 14115 17
= 127 14116
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
imp 14114 14121
imp 14122 89
= 7 14110
imp 14124 89
all 14125
imp 14126 89
+ 14115 5
= 127 14128
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 14127 14133
imp 14134 89
imp 14135 104
imp 14123 14136
all 14137
= 527 477
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
imp 475 14143
imp 14144 89
= 527 632
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 631 14150
imp 14151 89
imp 14152 104
imp 14145 14153
all 14154
all 14155
all 14156
spec 645 5 2981
spec 14157 1 14158
spec 643 0 14159
spec 14138 17 14160
spec 14109 51 14161
mp 1199 14162 2981
mp 1062 14163 2981
intro 14164
mp 1199 2981 2981
intro 14166
intro 14167
mp 2080 2981 14168
intro 14169
dne 14170
mp 1199 14165 14171
intro 14172
mp 1089 2981 2981
intro 14174
intro 14175
mp 2080 2981 14176
intro 14177
dne 14178
mp 1089 14173 14179
intro 14180
mp 2081 2981 2981
intro 14182
intro 14183
mp 2083 2981 14184
intro 14185
dne 14186
mp 2081 14181 14187
intro 14188
mp 2083 2981 14058
intro 14190
dne 14191
mp 1062 14189 14192
intro 14193
mp 2084 14194 2981
mp 14083 2981 14195
intro 14196
gen 14197
mp 2086 2981 14198
intro 14199
dne 14200
mp 14082 2981 14201
intro 14202
gen 14203
mp 2089 2981 14204
intro 14205
dne 14206
intro 14207
gen 14208
mp 2092 14081 14209
intro 14210
imp 204 89
spec 574 1 2981
spec 573 5 14213
mp 14212 14214 2981
mp 186 2981 14215
intro 14216
dne 14217
intro 14218
gen 14219
gen 14220
mp 2079 14211 14221
intro 14222
imp 1066 1993
= 2 17
imp 14225 89
all 14226
imp 14227 89
= 1995 379
imp 1697 2053
imp 14230 89
imp 14231 89
imp 14229 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
imp 14228 14246
imp 14247 89
imp 14224 14248
imp 14249 89
* 55 51
= 14251 1
+ 0 5
= 14253 5
= 3594 17
= 14251 5
= 680 0
imp 14257 89
all 14258
imp 14259 89
imp 14260 1993
= 1995 527
imp 1832 2053
imp 14263 89
imp 14264 89
imp 14262 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 3265 14279
imp 14280 89
imp 14261 14281
imp 14282 89
imp 14256 14283
imp 2121 14284
imp 1101 14285
imp 2143 14286
imp 14255 14287
= 1995 112
= 577 0
imp 14290 89
all 14291
imp 14292 89
imp 14293 1993
= 2 127
imp 14295 89
all 14296
imp 14297 89
= 1995 534
imp 2501 2053
imp 14300 89
imp 14301 89
imp 14299 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14298 14316
imp 14317 89
imp 14294 14318
imp 14319 89
imp 2046 14320
imp 1762 14321
imp 2044 14322
imp 7666 14323
imp 14289 14324
all 14325
= 3356 127
= 1491 0
imp 14328 89
all 14329
imp 14330 89
imp 14331 1993
= 2 379
imp 14333 89
all 14334
imp 14335 89
= 1995 705
imp 2209 2053
imp 14338 89
imp 14339 89
imp 14337 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 14336 14354
imp 14355 89
imp 14332 14356
imp 14357 89
imp 2046 14358
imp 8002 14359
imp 2044 14360
imp 2020 14361
imp 14327 14362
all 14363
all 14364
= 3928 0
imp 14366 89
all 14367
imp 14368 89
imp 14369 1993
= 2 527
imp 14371 89
all 14372
imp 14373 89
= 1995 853
imp 5857 2053
imp 14376 89
imp 14377 89
imp 14375 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 14374 14392
imp 14393 89
imp 14370 14394
imp 14395 89
imp 2046 14396
imp 1762 14397
imp 2044 14398
imp 1697 14399
imp 14229 14400
all 14401
all 14402
all 14403
= 1859 0
imp 14405 89
all 14406
imp 14407 89
imp 14408 1864
= 2 534
imp 14410 89
all 14411
imp 14412 89
= 1995 1663
imp 2044 1952
imp 14415 89
imp 14416 89
imp 1909 14417
imp 14418 89
imp 14419 89
imp 14414 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 14413 14434
imp 14435 89
imp 14409 14436
imp 14437 89
imp 1858 14438
imp 1762 14439
imp 2044 14440
imp 1832 14441
imp 14262 14442
all 14443
all 14444
all 14445
all 14446
spec 7867 0 7868
spec 14447 51 14448
spec 14404 5 14449
spec 14365 1 14450
spec 14326 51 14451
spec 14288 1 14452
spec 3 5 2981
mp 14254 14453 14454
mp 1115 14455 2981
mp 1101 14456 2981
mp 1115 14457 2981
* 732 51
= 14459 1
= 14459 52
refl 14251
law 14462
subst 14461 55 1 12368 14463
subst 14460 52 1 7884 14464
mp 14252 14458 14465
mp 14250 2981 14466
intro 14467
gen 14468
mp 1155 7608 14469
intro 14470
dne 14471
gen 14472
mp 2075 14223 14473
intro 14474
spec 181 527 2981
= 4334 5
imp 14477 89
all 14478
imp 14479 89
= 5043 5
imp 14481 89
all 14482
imp 14483 89
imp 14480 14484
imp 6883 14485
= 6979 17
imp 14487 89
all 14488
imp 14489 89
= 6979 5
imp 14491 89
all 14492
imp 14493 89
imp 108 14494
imp 14490 14495
all 14496
spec 125 1116 2981
spec 14497 379 14498
spec 14486 527 14499
mp 1863 14500 2981
mp 1870 14501 13000
mp 7787 14476 14502
intro 14503
dne 14504
intro 14505
mp 1865 2981 14506
+ 705 527
= 14508 853
imp 8456 6675
imp 14510 89
imp 14511 89
imp 2823 14512
imp 14513 89
imp 14514 89
imp 5857 14515
imp 14516 89
imp 14517 89
imp 14509 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
spec 1970 112 2981
+ 534 379
= 14531 705
= 1859 2184
imp 14533 89
all 14534
imp 14535 89
+ 2189 534
= 17 14537
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 14536 14542
imp 14543 89
imp 14544 89
imp 2181 14545
imp 14546 89
imp 14547 89
imp 1062 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
all 14554
imp 14555 89
imp 10775 89
imp 7923 14557
imp 14558 89
imp 14559 89
imp 2244 14560
imp 14561 89
imp 14562 89
imp 14556 14563
imp 14564 89
imp 14565 89
imp 14532 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
spec 14527 17 2981
= 6119 534
= 3928 2219
imp 14577 89
all 14578
imp 14579 89
+ 2224 527
= 17 14581
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 14580 14586
imp 14587 89
imp 14588 89
imp 2216 14589
imp 14590 89
imp 14591 89
imp 1062 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 10767 89
imp 8002 14601
imp 14602 89
imp 14603 89
imp 1832 14604
imp 14605 89
imp 14606 89
imp 14600 14607
imp 14608 89
imp 14609 89
imp 14576 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
spec 14572 5 2981
spec 14613 1 2981
mp 1797 2981 2981
mp 1832 2981 2981
mp 1856 2981 2981
mp 1858 13341 2981
intro 14621
mp 2323 14620 14622
intro 14623
mp 2439 14619 14624
intro 14625
mp 2442 14618 14626
intro 14627
mp 2445 14617 14628
intro 14629
mp 14615 14616 14630
intro 14631
mp 14574 14575 14632
intro 14633
mp 14529 14530 14634
intro 14635
intro 14636
mp 1973 14507 14637
intro 14638
intro 14639
intro 14640
intro 14641
intro 14642
intro 14643
gen 14644
gen 14645
gen 14646
gen 14647
gen 14648
gen 14649
gen 14650
mp 1988 14475 14651
intro 14652
intro 5605
mp 1661 2981 14654
spec 181 5 2981
imp 108 13820
imp 2436 14657
spec 13825 1 13826
spec 14658 5 14659
mp 186 14660 2981
mp 204 14661 2981
mp 7612 14656 14662
intro 14663
dne 14664
intro 14665
mp 1789 14655 14666
intro 14667
intro 14668
gen 14669
gen 14670
mp 1795 14653 14671
intro 14672
imp 1446 1650
imp 1627 14674
all 14675
all 14676
imp 378 14677
all 14678
= 680 3072
imp 14680 89
all 14681
imp 14682 89
+ 3077 112
= 527 14684
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
imp 14683 14689
imp 14690 89
+ 17 51
= 14692 1
imp 1334 14693
imp 14691 14694
* 578 527
s 14696
= 169 14697
imp 14698 89
all 14699
imp 14700 89
* 1 14697
+ 14702 17
= 534 14703
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 14701 14708
imp 14709 89
= 765 2217
imp 14711 89
all 14712
imp 14713 89
imp 14714 804
all 14715
all 14716
all 14717
imp 14718 13540
imp 14719 89
imp 14720 89
imp 763 14721
imp 14722 89
imp 14723 89
imp 746 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 14732 1650
imp 14710 14733
all 14734
spec 14678 17 2981
mp 3159 14736 3161
spec 14735 5 14737
spec 14695 1 14738
mp 484 14739 2981
mp 1446 14740 2981
intro 14741
= 169 1629
imp 14743 89
all 14744
imp 14745 89
+ 1634 17
= 705 14747
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 14746 14752
imp 14753 89
= 680 982
imp 14755 89
all 14756
imp 14757 89
+ 987 112
= 17 14759
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 14758 14764
imp 14765 89
imp 14766 89
imp 975 14767
imp 14768 89
imp 14769 89
imp 763 14770
imp 14771 89
imp 14772 89
imp 746 14773
imp 14774 89
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
imp 14781 1650
imp 14754 14782
all 14783
all 14784
imp 3169 14785
imp 14678 14786
all 14787
imp 1184 1650
imp 3455 14789
all 14790
all 14791
imp 3265 14792
ind 14678
spec 1186 1 2981
mp 1184 14795 2981
subst 3428 1 51 14796 3558
+ 1 51
= 14798 51
= 231 3442
imp 14800 89
all 14801
imp 14802 89
+ 3447 0
= 534 14804
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
imp 14803 14809
imp 14810 89
= 680 3471
imp 14812 89
all 14813
imp 14814 89
+ 3476 112
= 705 14816
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
imp 14815 14821
imp 14822 89
imp 3496 7285
imp 14823 14824
* 51 705
s 14826
= 169 14827
imp 14828 89
all 14829
imp 14830 89
* 1 14827
+ 14832 17
= 853 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 14831 14838
imp 14839 89
= 7 14827
imp 14841 89
all 14842
imp 14843 89
+ 14832 5
= 853 14845
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 14844 14850
imp 14851 89
imp 14852 104
imp 14840 14853
all 14854
* 298 853
s 14856
= 169 14857
imp 14858 89
all 14859
imp 14860 89
* 1 14857
+ 14862 17
= 1663 14863
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
imp 14861 14868
imp 14869 89
= 7 14857
imp 14871 89
all 14872
imp 14873 89
+ 14862 5
= 1663 14875
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 14874 14880
imp 14881 89
imp 14882 104
imp 14870 14883
all 14884
all 14885
= 1798 477
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
imp 475 14891
imp 14892 89
= 1798 632
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
imp 631 14898
imp 14899 89
imp 14900 104
imp 14893 14901
all 14902
all 14903
all 14904
spec 645 527 2981
spec 14905 379 14906
spec 14886 0 14907
spec 14855 5 14908
spec 14825 0 14909
mp 3455 14910 2981
mp 14811 14911 2981
subst 7179 5 0 14912 7433
spec 3 51 2981
subst 14799 0 5 14913 14914
subst 14693 51 1 14797 14915
intro 14916
intro 14917
gen 14918
gen 14919
intro 14920
mp 14793 14794 14921
= 7 4292
imp 14923 89
all 14924
imp 14925 89
+ 4297 5
= 853 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 14926 14932
imp 14933 89
imp 14934 89
all 14935
* 168 853
s 14937
= 7 14938
imp 14939 89
all 14940
imp 14941 89
* 1 14938
+ 14943 5
= 1663 14944
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 14942 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
= 1798 333
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 322 14959
imp 14960 89
imp 14961 89
all 14962
imp 14963 89
all 14964
spec 350 534 2981
spec 14965 527 14966
spec 14954 17 14967
= 14692 5
= 765 1663
imp 14970 89
all 14971
imp 14972 89
imp 14973 804
all 14974
all 14975
all 14976
imp 14977 7991
imp 14978 89
imp 14979 89
imp 763 14980
imp 14981 89
imp 14982 89
imp 746 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
spec 1049 112 2981
= 4764 17
= 765 2182
imp 14996 89
all 14997
imp 14998 89
imp 14999 804
all 15000
all 15001
all 15002
= 680 2914
imp 15004 89
all 15005
imp 15006 89
+ 2919 112
= 17 15008
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 15007 15013
imp 15014 89
imp 15015 89
imp 15003 15016
imp 15017 89
imp 15018 89
imp 763 15019
imp 15020 89
imp 15021 89
imp 746 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
all 15031
spec 1049 576 2981
= 4769 112
= 4808 1
+ 5 14692
+ 17 4764
= 15037 1
= 765 2363
imp 15039 89
all 15040
imp 15041 89
imp 15042 804
all 15043
all 15044
all 15045
s 967
* 15047 5
s 15048
= 3928 15049
imp 15050 89
all 15051
imp 15052 89
* 1 15049
+ 15054 527
= 17 15055
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 15053 15060
imp 15061 89
imp 15062 89
imp 15046 15063
imp 15064 89
imp 15065 89
imp 763 15066
imp 15067 89
imp 15068 89
imp 746 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
= 765 1798
imp 15078 89
all 15079
imp 15080 89
imp 15081 804
all 15082
all 15083
all 15084
imp 15085 1845
imp 15086 89
imp 15087 89
imp 763 15088
imp 15089 89
imp 15090 89
imp 746 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
= 765 1918
imp 15100 89
all 15101
imp 15102 89
imp 15103 804
all 15104
all 15105
all 15106
imp 15107 1821
imp 15108 89
imp 15109 89
imp 763 15110
imp 15111 89
imp 15112 89
imp 746 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
= 765 1919
imp 15122 89
all 15123
imp 15124 89
imp 15125 804
all 15126
all 15127
all 15128
imp 15129 2641
imp 15130 89
imp 15131 89
imp 763 15132
imp 15133 89
imp 15134 89
imp 746 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
= 765 3980
imp 15144 89
all 15145
imp 15146 89
imp 15147 804
all 15148
all 15149
all 15150
s 1546
* 15152 5
s 15153
= 680 15154
imp 15155 89
all 15156
imp 15157 89
* 1 15154
+ 15159 112
= 17 15160
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
imp 15158 15165
imp 15166 89
imp 15167 89
imp 15151 15168
imp 15169 89
imp 15170 89
imp 763 15171
imp 15172 89
imp 15173 89
imp 746 15174
imp 15175 89
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 15182 1586
imp 15143 15183
imp 15121 15184
= 765 1881
imp 15186 89
all 15187
imp 15188 89
imp 15189 804
all 15190
all 15191
all 15192
imp 15193 14589
imp 15194 89
imp 15195 89
imp 763 15196
imp 15197 89
imp 15198 89
imp 746 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
= 765 1882
imp 15208 89
all 15209
imp 15210 89
imp 15211 804
all 15212
all 15213
all 15214
imp 15215 2309
imp 15216 89
imp 15217 89
imp 763 15218
imp 15219 89
imp 15220 89
imp 746 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
= 765 4095
imp 15230 89
all 15231
imp 15232 89
imp 15233 804
all 15234
all 15235
all 15236
s 2293
* 15238 5
s 15239
= 680 15240
imp 15241 89
all 15242
imp 15243 89
* 1 15240
+ 15245 112
= 17 15246
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 15244 15251
imp 15252 89
imp 15253 89
imp 15237 15254
imp 15255 89
imp 15256 89
imp 763 15257
imp 15258 89
imp 15259 89
imp 746 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
= 1 135
imp 15268 15269
imp 15229 15270
imp 15207 15271
all 15272
= 765 1910
imp 15274 89
all 15275
imp 15276 89
imp 15277 804
all 15278
all 15279
all 15280
imp 15281 2198
imp 15282 89
imp 15283 89
imp 763 15284
imp 15285 89
imp 15286 89
imp 746 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
= 765 3972
imp 15296 89
all 15297
imp 15298 89
imp 15299 804
all 15300
all 15301
all 15302
imp 15303 3733
imp 15304 89
imp 15305 89
imp 763 15306
imp 15307 89
imp 15308 89
imp 746 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
= 765 5058
imp 15318 89
all 15319
imp 15320 89
imp 15321 804
all 15322
all 15323
all 15324
s 2363
* 15326 5
s 15327
= 680 15328
imp 15329 89
all 15330
imp 15331 89
* 1 15328
+ 15333 112
= 17 15334
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
imp 15332 15339
imp 15340 89
imp 15341 89
imp 15325 15342
imp 15343 89
imp 15344 89
imp 763 15345
imp 15346 89
imp 15347 89
imp 746 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
imp 15356 1586
imp 15317 15357
imp 15295 15358
all 15359
all 15360
spec 1592 379 2981
spec 15361 5 15362
spec 15273 1 15363
spec 15185 112 15364
mp 15099 15365 2981
mp 15030 15366 2981
mp 15077 15367 2981
subst 6009 112 8 15368 6011
= 25 18
= 1 4764
= 680 4411
imp 15372 89
all 15373
imp 15374 89
+ 4416 112
= 1798 15376
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
imp 15375 15381
imp 15382 89
* 888 1798
s 15384
= 577 15385
imp 15386 89
all 15387
imp 15388 89
* 1 15385
+ 15390 127
= 1918 15391
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 15389 15396
imp 15397 89
imp 15129 9505
imp 15399 89
imp 15400 89
imp 763 15401
imp 15402 89
imp 15403 89
imp 746 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
all 15410
imp 15411 89
= 4764 1
imp 15412 15413
imp 15398 15414
* 966 1918
s 15416
= 169 15417
imp 15418 89
all 15419
imp 15420 89
* 1 15417
+ 15422 17
= 1881 15423
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
imp 15421 15428
imp 15429 89
imp 15215 9607
imp 15431 89
imp 15432 89
imp 763 15433
imp 15434 89
imp 15435 89
imp 746 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
imp 15444 1650
imp 15430 15445
all 15446
= 1866 853
imp 15448 89
all 15449
imp 15450 89
= 1866 1116
imp 15452 89
all 15453
imp 15454 89
imp 4710 14480
imp 13812 15456
= 4432 17
imp 15458 89
all 15459
imp 15460 89
imp 108 13816
imp 15461 15462
all 15463
spec 125 379 2981
spec 15464 578 15465
spec 15457 705 15466
spec 102 379 2981
mp 15455 15467 15468
mp 4409 15469 2981
mp 15451 2981 15470
spec 15447 17 15471
spec 15415 1 15472
mp 15383 15473 2981
mp 15030 15474 2981
refl 14692
law 15476
subst 15371 14692 1 15475 15477
subst 15370 1 14692 15478 4698
subst 15038 8 112 15369 15479
= 14798 15037
= 2856 4207
imp 15482 89
all 15483
imp 15484 89
+ 4212 2854
= 1798 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
imp 15485 15491
imp 15492 89
= 1491 4207
imp 15494 89
all 15495
imp 15496 89
+ 4212 379
= 1798 15498
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 15497 15503
imp 15504 89
* 1217 1798
s 15506
= 3928 15507
imp 15508 89
all 15509
imp 15510 89
* 1 15507
+ 15512 527
= 1918 15513
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 15511 15518
imp 15519 89
= 7 15507
imp 15521 89
all 15522
imp 15523 89
+ 15512 5
= 1918 15525
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 15524 15530
imp 15531 89
imp 15532 13238
imp 15520 15533
* 967 1918
s 15535
= 169 15536
imp 15537 89
all 15538
imp 15539 89
* 1 15536
+ 15541 17
= 1881 15542
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
imp 15540 15547
imp 15548 89
= 7 15536
imp 15550 89
all 15551
imp 15552 89
+ 15541 5
= 1881 15554
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
imp 15553 15559
imp 15560 89
imp 15561 104
imp 15549 15562
all 15563
* 298 1881
s 15565
= 169 15566
imp 15567 89
all 15568
imp 15569 89
* 1 15566
+ 15571 17
= 1910 15572
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
imp 15570 15577
imp 15578 89
= 7 15566
imp 15580 89
all 15581
imp 15582 89
+ 15571 5
= 1910 15584
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
imp 15583 15589
imp 15590 89
imp 15591 104
imp 15579 15592
all 15593
all 15594
= 1873 477
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 475 15600
imp 15601 89
= 1873 632
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
imp 631 15607
imp 15608 89
imp 15609 104
imp 15602 15610
all 15611
all 15612
all 15613
spec 645 1663 2981
spec 15614 853 15615
spec 15595 578 15616
spec 15564 127 15617
spec 15534 18 15618
mp 15505 15619 2981
= 1859 1663
imp 15621 89
all 15622
imp 15623 89
imp 15107 8445
imp 15625 89
imp 15626 89
imp 763 15627
imp 15628 89
imp 15629 89
imp 746 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
s 10653
+ 15639 1
= 15640 15507
imp 15641 89
all 15642
imp 15643 89
+ 15512 10653
= 1918 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 15644 15650
imp 15651 89
imp 15638 15652
imp 15398 15653
imp 15624 15654
= 5043 1798
imp 15656 89
all 15657
imp 15658 89
imp 15193 7962
imp 15660 89
imp 15661 89
imp 763 15662
imp 15663 89
imp 15664 89
imp 746 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
= 786 15536
imp 15674 89
all 15675
imp 15676 89
+ 15541 18
= 1881 15678
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
imp 15677 15683
imp 15684 89
imp 15673 15685
imp 15430 15686
imp 15659 15687
all 15688
= 680 1918
imp 15690 89
all 15691
imp 15692 89
* 764 1881
s 15694
= 786 15695
imp 15696 89
all 15697
imp 15698 89
* 1 15695
+ 15700 18
= 1910 15701
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
imp 15699 15706
imp 15707 89
imp 965 15708
imp 15579 15709
imp 15693 15710
all 15711
all 15712
spec 15713 379 2981
spec 15689 17 15714
spec 15655 5 15715
mp 4409 15716 2981
mp 15383 15717 2981
mp 15099 15718 2981
mp 15493 15620 15719
subst 13189 127 18 15720 13327
+ 2854 51
= 15722 1
+ 51 4147
= 1 15037
+ 51 17
+ 5 15726
+ 17 231
+ 51 25
= 15728 15729
+ 112 8
+ 5 113
= 15731 15732
all 15733
spec 34 5 2981
spec 15734 51 15735
spec 15730 17 15736
= 15037 25
+ 1 112
= 113 15739
spec 15 17 2981
spec 15740 51 15741
refl 15036
law 15743
subst 15738 14692 15726 15742 15744
subst 15038 15727 15724 15737 15745
subst 15725 15036 15724 15746 15744
+ 4147 51
+ 17 112
+ 15749 51
= 15750 1
+ 15749 1
+ 17 113
= 15752 15753
= 159 15731
all 15755
spec 23 5 2981
spec 15756 17 15757
spec 15754 51 15758
subst 15751 15036 15727 15745 15759
subst 15751 15727 15724 15737 15760
= 15722 14798
spec 15740 5 15741
+ 18 51
refl 15764
law 15765
subst 15762 18 4147 15763 15766
subst 15723 15748 15724 15761 15767
subst 15723 15724 15036 15747 15768
subst 15481 18 127 15721 15769
subst 15035 15036 112 15480 15770
mp 15034 2981 15771
intro 15772
gen 15773
mp 15032 15033 15774
intro 15775
dne 15776
mp 14995 2981 15777
intro 15778
gen 15779
mp 14993 14994 15780
intro 15781
dne 15782
mp 14969 2981 15783
intro 15784
gen 15785
mp 14936 14968 15786
intro 15787
dne 15788
intro 15789
intro 15790
gen 15791
gen 15792
intro 15793
intro 15794
gen 15795
mp 14788 14922 15796
mp 14679 14742 15797
intro 15798
intro 15799
intro 15800
intro 15801
gen 15802
gen 15803
gen 15804
gen 15805
gen 15806
mp 1659 14673 15807
intro 15808
s 2391
+ 15810 1
= 15811 1557
imp 15812 89
all 15813
imp 15814 89
+ 1562 2391
= 17 15816
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 15815 15821
imp 15822 89
imp 15823 89
imp 1554 15824
imp 15825 89
imp 15826 89
imp 763 15827
imp 15828 89
imp 15829 89
imp 746 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
= 765 2293
imp 15839 89
all 15840
imp 15841 89
imp 15842 804
all 15843
all 15844
all 15845
s 1217
* 15847 5
s 15848
= 577 15849
imp 15850 89
all 15851
imp 15852 89
* 1 15849
+ 15854 127
= 17 15855
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
imp 15853 15860
imp 15861 89
imp 15862 89
imp 15846 15863
imp 15864 89
imp 15865 89
imp 763 15866
imp 15867 89
imp 15868 89
imp 746 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
= 680 15849
imp 15878 89
all 15879
imp 15880 89
+ 15854 112
= 17 15882
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
imp 15881 15887
imp 15888 89
imp 15889 89
imp 15846 15890
imp 15891 89
imp 15892 89
imp 763 15893
imp 15894 89
imp 15895 89
imp 746 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 15904 104
imp 15877 15905
= 577 15049
imp 15907 89
all 15908
imp 15909 89
+ 15054 127
= 17 15911
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
imp 15910 15916
imp 15917 89
imp 15918 89
imp 15046 15919
imp 15920 89
imp 15921 89
imp 763 15922
imp 15923 89
imp 15924 89
imp 746 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
= 680 15049
imp 15934 89
all 15935
imp 15936 89
+ 15054 112
= 17 15938
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
imp 15937 15943
imp 15944 89
imp 15945 89
imp 15046 15946
imp 15947 89
imp 15948 89
imp 763 15949
imp 15950 89
imp 15951 89
imp 746 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
all 15958
imp 15959 89
imp 15960 104
imp 15933 15961
all 15962
spec 1381 764 2981
spec 15963 1 15964
spec 15906 18 15965
mp 1585 15966 2981
= 3928 1706
imp 15968 89
all 15969
imp 15970 89
+ 1711 527
= 17 15972
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
imp 15971 15977
imp 15978 89
imp 15979 89
imp 14977 15980
imp 15981 89
imp 15982 89
imp 763 15983
imp 15984 89
imp 15985 89
imp 746 15986
imp 15987 89
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
all 15992
imp 15993 89
s 2476
+ 15995 1
= 15996 15849
imp 15997 89
all 15998
imp 15999 89
+ 15854 2476
= 17 16001
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
imp 16000 16006
imp 16007 89
imp 16008 89
imp 15846 16009
imp 16010 89
imp 16011 89
imp 763 16012
imp 16013 89
imp 16014 89
imp 746 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 14732 16023
imp 15994 16024
= 1458 15049
imp 16026 89
all 16027
imp 16028 89
+ 15054 1456
= 17 16030
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
imp 16029 16035
imp 16036 89
imp 16037 89
imp 15046 16038
imp 16039 89
imp 16040 89
imp 763 16041
imp 16042 89
imp 16043 89
imp 746 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
imp 15030 16052
imp 15099 16053
all 16054
spec 1489 112 2981
spec 16055 17 16056
spec 16025 5 16057
mp 1518 16058 2981
mp 1545 16059 2981
mp 15838 15967 16060
intro 16061
intro 16062
intro 16063
gen 16064
gen 16065
gen 16066
gen 16067
mp 1593 15809 16068
intro 16069
imp 1264 1751
imp 16071 89
imp 16072 89
imp 763 16073
imp 16074 89
imp 16075 89
imp 746 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
= 978 1557
imp 16085 89
all 16086
imp 16087 89
+ 1562 976
= 17 16089
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
imp 16088 16094
imp 16095 89
imp 16096 89
imp 1554 16097
imp 16098 89
imp 16099 89
imp 763 16100
imp 16101 89
imp 16102 89
imp 746 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
imp 16084 16112
imp 16113 89
imp 16114 89
all 16115
= 978 15849
imp 16117 89
all 16118
imp 16119 89
+ 15854 976
= 17 16121
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 16120 16126
imp 16127 89
imp 16128 89
imp 15846 16129
imp 16130 89
imp 16131 89
imp 763 16132
imp 16133 89
imp 16134 89
imp 746 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
imp 14991 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 1334 16149
spec 1018 17 2981
spec 16150 1 16151
mp 1446 16152 2981
= 2749 15849
imp 16154 89
all 16155
imp 16156 89
+ 15854 2747
= 17 16158
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
imp 16157 16163
imp 16164 89
imp 16165 89
imp 15846 16166
imp 16167 89
imp 16168 89
imp 763 16169
imp 16170 89
imp 16171 89
imp 746 16172
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
imp 16177 89
all 16178
imp 16179 89
imp 14977 1720
imp 16181 89
imp 16182 89
imp 763 16183
imp 16184 89
imp 16185 89
imp 746 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 14991 104
imp 16194 16195
imp 15085 7912
imp 16197 89
imp 16198 89
imp 763 16199
imp 16200 89
imp 16201 89
imp 746 16202
imp 16203 89
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
all 16208
imp 16209 89
imp 16210 104
imp 15099 16211
all 16212
spec 1381 112 2981
spec 16213 1 16214
spec 16196 17 16215
mp 16084 2981 2981
intro 16217
intro 16218
mp 16113 2981 16219
intro 16220
dne 16221
mp 16084 16216 16222
mp 1518 16223 2981
mp 16111 2981 2981
intro 16225
intro 16226
mp 16113 2981 16227
intro 16228
dne 16229
subst 16180 1 17 16224 16230
mp 15838 2981 16231
intro 16232
gen 16233
mp 16116 16153 16234
intro 16235
dne 16236
intro 16237
intro 16238
gen 16239
gen 16240
gen 16241
mp 1490 16070 16242
intro 16243
spec 1453 1 2981
mp 1381 2981 2981
intro 16246
intro 16247
mp 1452 16245 16248
intro 16249
dne 16250
gen 16251
mp 1455 16244 16252
intro 16253
= 577 982
imp 16255 89
all 16256
imp 16257 89
+ 987 127
= 17 16259
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 16258 16264
imp 16265 89
imp 16266 89
imp 975 16267
imp 16268 89
imp 16269 89
imp 763 16270
imp 16271 89
imp 16272 89
imp 746 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 14781 104
imp 16281 16282
all 16283
all 16284
imp 16285 89
imp 1450 16286
imp 16287 89
imp 1453 16288
all 16289
imp 808 2033
imp 16291 89
imp 16292 89
imp 763 16293
imp 16294 89
imp 16295 89
imp 746 16296
imp 16297 89
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
imp 1214 104
imp 16304 16305
all 16306
all 16307
= 577 750
imp 16309 89
all 16310
imp 16311 89
+ 755 127
= 17 16313
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 16312 16318
imp 16319 89
imp 16320 89
imp 831 16321
imp 16322 89
imp 16323 89
imp 763 16324
imp 16325 89
imp 16326 89
imp 746 16327
imp 16328 89
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 1184 104
imp 16335 16336
all 16337
all 16338
imp 16339 89
imp 16308 16340
imp 16341 89
ind 1453
spec 1215 1 2981
mp 1214 16344 2981
subst 3428 1 0 16345 3558
spec 1215 5 2981
mp 16304 16347 2981
subst 7285 0 1 16346 16348
intro 16349
intro 16350
gen 16351
gen 16352
mp 16308 2981 16353
spec 1186 5 2981
mp 16335 16355 2981
subst 7285 51 1 14797 16356
intro 16357
intro 16358
gen 16359
gen 16360
mp 16339 16354 16361
intro 16362
mp 16342 16343 16363
mp 1450 2981 2981
intro 16365
intro 16366
mp 1452 2981 16367
intro 16368
dne 16369
mp 1450 2981 16370
= 112 8
imp 16372 89
imp 14732 16373
imp 16374 89
imp 16375 89
imp 16194 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 15030 1336
imp 16384 89
imp 16385 89
imp 15099 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
imp 1585 16394
spec 1349 17 2981
spec 16395 5 16396
mp 16281 16397 2981
imp 15107 2514
imp 16399 89
imp 16400 89
imp 763 16401
imp 16402 89
imp 16403 89
imp 746 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
= 127 8
imp 16413 89
imp 15412 16414
imp 16415 89
imp 16416 89
imp 16412 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
all 16423
= 1491 15849
imp 16425 89
all 16426
imp 16427 89
+ 15854 379
= 17 16429
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 16428 16434
imp 16435 89
imp 16436 89
imp 15846 16437
imp 16438 89
imp 16439 89
imp 763 16440
imp 16441 89
imp 16442 89
imp 746 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 15193 2233
imp 16452 89
imp 16453 89
imp 763 16454
imp 16455 89
imp 16456 89
imp 746 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 15444 1336
imp 16466 89
imp 16467 89
imp 16465 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 15960 16476
spec 1349 127 2981
spec 16477 17 16478
mp 16451 16479 2981
= 1456 1
subst 13189 127 8 2981 13327
= 15739 18
= 3928 1807
imp 16484 89
all 16485
imp 16486 89
+ 1812 527
= 17 16488
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
imp 16487 16493
imp 16494 89
imp 16495 89
imp 15107 16496
imp 16497 89
imp 16498 89
imp 763 16499
imp 16500 89
imp 16501 89
imp 746 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
imp 15193 13202
imp 16511 89
imp 16512 89
imp 763 16513
imp 16514 89
imp 16515 89
imp 746 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
all 16522
imp 16523 89
imp 15673 8041
imp 16524 16525
imp 15281 2812
imp 16527 89
imp 16528 89
imp 763 16529
imp 16530 89
imp 16531 89
imp 746 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 15281 10366
imp 16541 89
imp 16542 89
imp 763 16543
imp 16544 89
imp 16545 89
imp 746 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 16554 104
imp 16540 16555
all 16556
all 16557
imp 15303 9742
imp 16559 89
imp 16560 89
imp 763 16561
imp 16562 89
imp 16563 89
imp 746 16564
imp 16565 89
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 104
imp 15317 16573
all 16574
all 16575
imp 16576 89
imp 16558 16577
mp 16558 2981 2981
intro 16579
intro 16580
mp 16578 2981 16581
intro 16582
dne 16583
spec 16557 112 16584
spec 16526 5 16585
mp 16510 16586 2981
mp 16412 16587 2981
subst 6009 112 5 16588 6011
imp 15129 5471
imp 16590 89
imp 16591 89
imp 763 16592
imp 16593 89
imp 16594 89
imp 746 16595
imp 16596 89
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
all 16601
imp 16602 89
= 3928 2295
imp 16604 89
all 16605
imp 16606 89
+ 2300 527
= 17 16608
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
imp 16607 16613
imp 16614 89
imp 16615 89
imp 15215 16616
imp 16617 89
imp 16618 89
imp 763 16619
imp 16620 89
imp 16621 89
imp 746 16622
imp 16623 89
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 15444 6565
imp 16630 16631
mp 16576 2981 2981
intro 16633
intro 16634
mp 16578 2981 16635
intro 16636
dne 16637
spec 16575 17 16638
spec 16632 1 16639
mp 16603 16640 2981
mp 15412 16641 2981
subst 6581 17 1 16642 6583
subst 15370 1 17 16643 4698
subst 16483 5 112 16589 16644
subst 16481 8 127 16482 16645
subst 13173 2854 127 16646 2981
intro 16647
mp 16413 2981 2981
intro 16649
intro 16650
mp 16415 2981 16651
intro 16652
dne 16653
mp 16413 16648 16654
intro 16655
mp 15412 2981 2981
intro 16657
intro 16658
mp 16415 2981 16659
intro 16660
dne 16661
mp 15412 16656 16662
intro 16663
mp 16416 2981 2981
intro 16665
intro 16666
mp 16418 2981 16667
intro 16668
dne 16669
mp 16416 16664 16670
intro 16671
mp 16412 2981 2981
intro 16673
intro 16674
mp 16418 2981 16675
intro 16676
dne 16677
mp 16412 16672 16678
intro 16679
mp 16419 16680 2981
mp 7931 2981 16681
intro 16682
gen 16683
mp 16421 2981 16684
intro 16685
dne 16686
mp 7927 2981 16687
intro 16688
gen 16689
mp 16424 16480 16690
intro 16691
dne 16692
intro 16693
mp 16372 2981 2981
intro 16695
intro 16696
mp 16374 2981 16697
intro 16698
dne 16699
mp 16372 16694 16700
intro 16701
mp 14732 2981 2981
intro 16703
intro 16704
mp 16374 2981 16705
intro 16706
dne 16707
mp 14732 16702 16708
intro 16709
mp 16375 2981 2981
intro 16711
intro 16712
mp 16377 2981 16713
intro 16714
dne 16715
mp 16375 16710 16716
intro 16717
mp 16194 2981 2981
intro 16719
intro 16720
mp 16377 2981 16721
intro 16722
dne 16723
mp 16194 16718 16724
intro 16725
mp 16378 16726 2981
mp 6561 2981 16727
intro 16728
gen 16729
mp 16380 2981 16730
intro 16731
dne 16732
mp 37 2981 16733
intro 16734
gen 16735
mp 16383 16398 16736
intro 16737
dne 16738
intro 16739
intro 16740
gen 16741
gen 16742
mp 16285 16371 16743
intro 16744
intro 16745
gen 16746
mp 16290 16364 16747
mp 1454 16254 16748
intro 16749
imp 16383 89
imp 15030 16414
imp 16752 89
imp 16753 89
imp 15099 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
= 379 8
imp 16763 89
imp 15412 16764
imp 16765 89
imp 16766 89
imp 16412 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 13902 89
all 16776
imp 877 89
all 16778
imp 16779 89
imp 13687 89
all 16781
imp 16782 89
all 16783
spec 350 17 2981
spec 16784 5 16785
spec 16780 576 16786
= 527 8
imp 16788 89
imp 15444 16789
imp 16790 89
imp 16791 89
imp 16465 16792
imp 16793 89
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
= 379 25
imp 16801 89
imp 15412 16802
imp 16803 89
imp 16804 89
imp 15121 16805
imp 16806 89
imp 16807 89
all 16808
imp 16809 89
spec 16798 5 2981
spec 16808 1 2981
= 379 739
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
imp 737 16817
imp 16818 89
= 379 756
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
imp 754 16824
imp 16825 89
= 705 477
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 475 16831
imp 16832 89
= 705 777
imp 16834 89
all 16835
imp 16836 89
imp 16837 89
imp 775 16838
imp 16839 89
= 705 795
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
imp 793 16845
imp 16846 89
imp 16840 16847
imp 16833 16848
imp 14973 16849
all 16850
all 16851
all 16852
= 379 7983
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
imp 7982 16858
imp 16859 89
imp 16860 89
imp 16853 16861
imp 16862 89
imp 16863 89
imp 16826 16864
imp 16865 89
imp 16866 89
imp 16819 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
spec 15097 112 2981
= 231 14110
imp 16874 89
all 16875
imp 16876 89
+ 14115 0
= 127 16878
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 16877 16883
imp 16884 89
* 747 112
s 16886
= 748 16887
imp 16888 89
all 16889
imp 16890 89
* 1 16887
+ 16892 51
= 127 16893
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
imp 16891 16898
imp 16899 89
* 298 527
s 16901
= 169 16902
imp 16903 89
all 16904
imp 16905 89
* 1 16902
+ 16907 17
= 534 16908
imp 16909 89
all 16910
imp 16911 89
imp 16912 89
imp 16906 16913
imp 16914 89
* 764 527
s 16916
= 7 16917
imp 16918 89
all 16919
imp 16920 89
* 1 16917
+ 16922 5
= 534 16923
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
imp 16921 16928
imp 16929 89
* 787 527
s 16931
= 786 16932
imp 16933 89
all 16934
imp 16935 89
* 1 16932
+ 16937 18
= 534 16938
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
imp 16936 16943
imp 16944 89
imp 16930 16945
imp 16915 16946
imp 1260 16947
all 16948
all 16949
all 16950
= 169 13984
imp 16952 89
all 16953
imp 16954 89
+ 13989 17
= 127 16956
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
imp 16955 16961
imp 16962 89
imp 16963 89
imp 16951 16964
imp 16965 89
imp 16966 89
imp 16900 16967
imp 16968 89
imp 16969 89
imp 16885 16970
imp 16971 89
spec 16870 17 2981
mp 16885 2981 2981
mp 16900 2981 2981
= 2677 2293
imp 16976 89
all 16977
imp 16978 89
* 576 534
s 16980
= 680 16981
imp 16982 89
all 16983
imp 16984 89
* 1 16981
+ 16986 112
= 705 16987
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 16985 16992
imp 16993 89
* 897 534
s 16995
= 7 16996
imp 16997 89
all 16998
imp 16999 89
* 1 16996
+ 17001 5
= 705 17002
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
imp 17000 17007
imp 17008 89
* 1226 534
s 17010
= 4390 17011
imp 17012 89
all 17013
imp 17014 89
* 1 17011
+ 17016 135
= 705 17017
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 17015 17022
imp 17023 89
imp 17009 17024
imp 16994 17025
imp 16979 17026
= 2349 2363
imp 17028 89
all 17029
imp 17030 89
* 578 705
s 17032
= 169 17033
imp 17034 89
all 17035
imp 17036 89
* 1 17033
+ 17038 17
= 853 17039
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
imp 17037 17044
imp 17045 89
* 979 705
s 17047
= 7 17048
imp 17049 89
all 17050
imp 17051 89
* 1 17048
+ 17053 5
= 853 17054
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
imp 17052 17059
imp 17060 89
* 980 705
s 17062
= 786 17063
imp 17064 89
all 17065
imp 17066 89
* 1 17063
+ 17068 18
= 853 17069
imp 17070 89
all 17071
imp 17072 89
imp 17073 89
imp 17067 17074
imp 17075 89
imp 17061 17076
imp 17046 17077
imp 17031 17078
all 17079
* 764 853
s 17081
= 7 17082
imp 17083 89
all 17084
imp 17085 89
* 1 17082
+ 17087 5
= 1663 17088
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
imp 17086 17093
imp 17094 89
* 787 853
s 17096
= 786 17097
imp 17098 89
all 17099
imp 17100 89
* 1 17097
+ 17102 18
= 1663 17103
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
imp 17101 17108
imp 17109 89
imp 17095 17110
imp 14870 17111
imp 15147 17112
all 17113
all 17114
spec 17115 17 2981
spec 17080 5 17116
spec 17027 1 17117
= 4562 1546
imp 17119 89
all 17120
imp 17121 89
= 2677 1663
imp 17123 89
all 17124
imp 17125 89
= 8311 5
imp 17127 89
all 17128
imp 17129 89
= 2677 5
imp 17131 89
all 17132
imp 17133 89
imp 17130 17134
imp 17126 17135
= 2349 17
imp 17137 89
all 17138
imp 17139 89
imp 108 7554
imp 17140 17141
all 17142
spec 125 1070 2981
spec 17143 705 17144
spec 17136 967 17145
mp 1260 17146 2981
= 6979 1546
imp 17148 89
all 17149
imp 17150 89
= 4562 1295
imp 17152 89
all 17153
imp 17154 89
= 8311 2217
imp 17156 89
all 17157
imp 17158 89
= 8194 5
imp 17160 89
all 17161
imp 17162 89
imp 17163 17130
imp 17159 17164
= 8471 17
imp 17166 89
all 17167
imp 17168 89
= 8471 5
imp 17170 89
all 17171
imp 17172 89
imp 108 17173
imp 17169 17174
all 17175
spec 125 705 2981
spec 17176 966 17177
spec 17165 967 17178
spec 102 705 2981
mp 17155 17179 17180
= 6979 1295
imp 17182 89
all 17183
imp 17184 89
= 8194 2217
imp 17186 89
all 17187
imp 17188 89
imp 17163 17163
imp 17189 17190
= 8304 17
imp 17192 89
all 17193
imp 17194 89
= 8304 5
imp 17196 89
all 17197
imp 17198 89
imp 108 17199
imp 17195 17200
all 17201
spec 125 966 2981
spec 17202 966 17203
spec 17191 967 17204
spec 92 966 2981
mp 17185 17205 17206
spec 102 966 2981
mp 17151 17207 17208
mp 17151 17181 17209
mp 17122 17147 17210
mp 1550 17118 17211
mp 16915 17212 2981
mp 16930 17213 2981
intro 17214
intro 17215
intro 17216
gen 17217
gen 17218
gen 17219
mp 16951 2981 17220
mp 16963 17221 2981
intro 17222
mp 16966 16975 17223
intro 17224
mp 16969 16974 17225
intro 17226
mp 16972 16973 17227
intro 17228
mp 16872 16873 17229
intro 17230
mp 15099 2981 17231
imp 14714 16849
all 17233
all 17234
all 17235
= 169 13526
imp 17237 89
all 17238
imp 17239 89
+ 13531 17
= 379 17241
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
imp 17240 17246
imp 17247 89
imp 17248 89
imp 17236 17249
imp 17250 89
imp 17251 89
imp 16826 17252
imp 17253 89
imp 17254 89
imp 16819 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
spec 15028 112 2981
imp 1299 16947
all 17262
all 17263
all 17264
imp 17265 16776
imp 17266 89
imp 17267 89
imp 16900 17268
imp 17269 89
imp 17270 89
imp 16885 17271
imp 17272 89
spec 17258 17 2981
= 2677 2217
imp 17275 89
all 17276
imp 17277 89
imp 17163 17134
imp 17278 17279
spec 17143 966 17144
spec 17280 967 17281
mp 1299 17282 2981
mp 17151 17283 17208
mp 1550 17118 17284
mp 16915 17285 2981
mp 16930 17286 2981
intro 17287
intro 17288
intro 17289
gen 17290
gen 17291
gen 17292
mp 17265 2981 17293
mp 13902 17294 2981
intro 17295
mp 17267 16975 17296
intro 17297
mp 17270 16974 17298
intro 17299
mp 17273 17274 17300
intro 17301
mp 17260 17261 17302
intro 17303
mp 15030 2981 17304
* 1555 112
s 17306
= 786 17307
imp 17308 89
all 17309
imp 17310 89
* 1 17307
+ 17312 18
= 127 17313
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
imp 17311 17318
imp 17319 89
= 1491 17307
imp 17321 89
all 17322
imp 17323 89
+ 17312 379
= 127 17325
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 17324 17330
imp 17331 89
* 15847 127
s 17333
= 3928 17334
imp 17335 89
all 17336
imp 17337 89
* 1 17334
+ 17339 527
= 379 17340
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
imp 17338 17345
imp 17346 89
= 7 17334
imp 17348 89
all 17349
imp 17350 89
+ 17339 5
= 379 17352
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
imp 17351 17357
imp 17358 89
imp 17359 13238
imp 17347 17360
* 15047 379
s 17362
= 169 17363
imp 17364 89
all 17365
imp 17366 89
* 1 17363
+ 17368 17
= 527 17369
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 17367 17374
imp 17375 89
= 7 17363
imp 17377 89
all 17378
imp 17379 89
+ 17368 5
= 527 17381
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17380 17386
imp 17387 89
imp 17388 104
imp 17376 17389
all 17390
= 7 16902
imp 17392 89
all 17393
imp 17394 89
+ 16907 5
= 534 17396
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 17395 17401
imp 17402 89
imp 17403 104
imp 16915 17404
all 17405
all 17406
= 705 632
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
imp 631 17412
imp 17413 89
imp 17414 104
imp 16833 17415
all 17416
all 17417
all 17418
spec 645 112 2981
spec 17419 17 17420
spec 17407 979 17421
spec 17391 127 17422
spec 17361 8 17423
mp 17332 17424 2981
= 5883 1304
imp 17426 89
all 17427
imp 17428 89
= 6220 1217
imp 17430 89
all 17431
imp 17432 89
* 888 127
s 17434
= 680 17435
imp 17436 89
all 17437
imp 17438 89
* 1 17435
+ 17440 112
= 379 17441
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
imp 17439 17446
imp 17447 89
= 4390 17334
imp 17449 89
all 17450
imp 17451 89
+ 17339 135
= 379 17453
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
imp 17452 17458
imp 17459 89
imp 13931 17460
imp 17448 17461
imp 17433 17462
= 6368 967
imp 17464 89
all 17465
imp 17466 89
* 966 379
s 17468
= 169 17469
imp 17470 89
all 17471
imp 17472 89
* 1 17469
+ 17474 17
= 527 17475
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 17473 17480
imp 17481 89
* 967 379
s 17483
= 7 17484
imp 17485 89
all 17486
imp 17487 89
* 1 17484
+ 17489 5
= 527 17490
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
imp 17488 17495
imp 17496 89
= 786 17363
imp 17498 89
all 17499
imp 17500 89
+ 17368 18
= 527 17502
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
imp 17501 17507
imp 17508 89
imp 17497 17509
imp 17482 17510
imp 17467 17511
all 17512
imp 1550 16947
all 17514
all 17515
spec 17516 379 2981
spec 17513 5 17517
spec 17463 1 17518
spec 92 979 2981
mp 17429 17519 17520
mp 16963 17521 2981
mp 13902 17522 2981
mp 17320 17425 17523
mp 16413 17305 17524
intro 17525
mp 16753 17232 17526
intro 17527
mp 16756 16812 17528
intro 17529
mp 16810 16811 17530
intro 17531
mp 16800 2981 17532
intro 17533
gen 17534
mp 16777 16787 17535
intro 17536
dne 17537
mp 16775 2981 17538
intro 17539
gen 17540
mp 13651 13665 17541
intro 17542
dne 17543
intro 17544
mp 1241 2981 2981
intro 17546
intro 17547
mp 1243 2981 17548
intro 17549
dne 17550
mp 1241 17545 17551
intro 17552
mp 1225 2981 2981
intro 17554
intro 17555
mp 1243 2981 17556
intro 17557
dne 17558
mp 1225 17553 17559
intro 17560
mp 1244 2981 2981
intro 17562
intro 17563
mp 1246 2981 17564
intro 17565
dne 17566
mp 1244 17561 17567
intro 17568
mp 763 2981 2981
intro 17570
intro 17571
mp 1246 2981 17572
intro 17573
dne 17574
mp 763 17569 17575
intro 17576
mp 1247 2981 2981
intro 17578
intro 17579
mp 1249 2981 17580
intro 17581
dne 17582
mp 1247 17577 17583
intro 17584
mp 746 2981 2981
intro 17586
intro 17587
mp 1249 2981 17588
intro 17589
dne 17590
mp 746 17585 17591
intro 17592
mp 1250 17593 2981
mp 16762 2981 17594
intro 17595
gen 17596
mp 1252 2981 17597
intro 17598
dne 17599
mp 16751 2981 17600
intro 17601
gen 17602
mp 1255 2981 17603
intro 17604
dne 17605
intro 17606
gen 17607
gen 17608
mp 1350 16750 17609
intro 17610
spec 14109 0 14161
mp 1199 17612 2981
mp 746 17613 2981
intro 17614
mp 1201 2981 14168
intro 17616
dne 17617
mp 1199 17615 17618
intro 17619
mp 808 2981 2981
intro 17621
intro 17622
mp 1201 2981 17623
intro 17624
dne 17625
mp 808 17620 17626
intro 17627
mp 1202 2981 2981
intro 17629
intro 17630
mp 1204 2981 17631
intro 17632
dne 17633
mp 1202 17628 17634
intro 17635
mp 1204 2981 17572
intro 17637
dne 17638
mp 763 17636 17639
intro 17640
mp 1205 2981 2981
intro 17642
intro 17643
mp 1207 2981 17644
intro 17645
dne 17646
mp 1205 17641 17647
intro 17648
mp 1207 2981 17588
intro 17650
dne 17651
mp 746 17649 17652
intro 17653
mp 1208 17654 2981
mp 3926 2981 17655
intro 17656
gen 17657
mp 1210 2981 17658
intro 17659
dne 17660
mp 2167 2981 17661
intro 17662
gen 17663
mp 1213 2981 17664
intro 17665
dne 17666
intro 17667
gen 17668
mp 1216 17611 17669
intro 17670
* 747 17
s 17672
= 577 17673
imp 17674 89
all 17675
imp 17676 89
* 1 17673
+ 17678 127
= 112 17679
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
imp 17677 17684
imp 17685 89
= 7 17673
imp 17687 89
all 17688
imp 17689 89
+ 17678 5
= 112 17691
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
imp 17690 17696
imp 17697 89
imp 17698 6565
imp 17686 17699
= 169 16887
imp 17701 89
all 17702
imp 17703 89
+ 16892 17
= 127 17705
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
imp 17704 17710
imp 17711 89
= 7 16887
imp 17713 89
all 17714
imp 17715 89
+ 16892 5
= 127 17717
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
imp 17716 17722
imp 17723 89
imp 17724 104
imp 17712 17725
all 17726
spec 643 51 14159
spec 17727 17 17728
spec 17700 51 17729
mp 1169 17730 2981
mp 763 17731 2981
intro 17732
mp 1169 2981 2981
intro 17734
intro 17735
mp 1171 2981 17736
intro 17737
dne 17738
mp 1169 17733 17739
intro 17740
mp 831 2981 2981
intro 17742
intro 17743
mp 1171 2981 17744
intro 17745
dne 17746
mp 831 17741 17747
intro 17748
mp 1172 2981 2981
intro 17750
intro 17751
mp 1174 2981 17752
intro 17753
dne 17754
mp 1172 17749 17755
intro 17756
mp 1174 2981 17572
intro 17758
dne 17759
mp 763 17757 17760
intro 17761
mp 1175 2981 2981
intro 17763
intro 17764
mp 1177 2981 17765
intro 17766
dne 17767
mp 1175 17762 17768
intro 17769
mp 1177 2981 17588
intro 17771
dne 17772
mp 746 17770 17773
intro 17774
mp 1178 17775 2981
mp 14083 2981 17776
intro 17777
gen 17778
mp 1180 2981 17779
intro 17780
dne 17781
mp 14082 2981 17782
intro 17783
gen 17784
mp 1183 2981 17785
intro 17786
dne 17787
intro 17788
gen 17789
mp 1187 17671 17790
intro 17791
imp 2103 89
all 17793
imp 17794 89
imp 1156 17795
all 17796
imp 2090 89
all 17798
imp 17799 89
ind 1156
spec 17798 51 2981
mp 1101 17802 2981
intro 17803
mp 17800 17801 17804
imp 9220 89
all 17806
imp 17807 89
spec 17806 58 2981
* 578 112
s 17810
+ 17811 1
= 17812 1391
imp 17813 89
all 17814
imp 17815 89
+ 1396 17810
= 17 17817
imp 17818 89
all 17819
imp 17820 89
imp 17821 89
imp 17816 17822
imp 17823 89
imp 17824 89
imp 9209 17825
imp 17826 89
imp 17827 89
imp 1062 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 2121 17836
spec 1152 5 2981
spec 17837 1 17838
mp 1115 17839 2981
mp 1150 17809 17840
intro 17841
mp 17808 2981 17842
intro 17843
gen 17844
mp 1155 2981 17845
intro 17846
dne 17847
intro 17848
gen 17849
mp 17797 17805 17850
mp 1157 17792 17851
intro 17852
* 578 127
s 17854
+ 17855 1
= 17856 1391
imp 17857 89
all 17858
imp 17859 89
+ 1396 17854
= 17 17861
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 17860 17866
imp 17867 89
imp 17868 89
imp 9209 17869
imp 17870 89
imp 17871 89
imp 1062 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
* 1116 379
s 17881
+ 17882 1
= 17883 1306
imp 17884 89
all 17885
imp 17886 89
+ 1311 17881
= 17 17888
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17887 17893
imp 17894 89
imp 17895 89
imp 13478 17896
imp 17897 89
imp 17898 89
imp 1062 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
= 7 396
imp 17908 89
all 17909
imp 17910 89
* 1 396
+ 17912 5
= 527 17913
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
imp 17911 17918
imp 17919 89
imp 17920 340
imp 13475 17921
all 17922
all 17923
imp 17924 89
imp 17895 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
all 17931
imp 543 340
imp 13521 17933
all 17934
all 17935
imp 17936 89
imp 13539 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
all 17943
imp 17944 89
* 298 17
= 853 707
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 704 17951
imp 17952 89
imp 17953 340
imp 698 17954
all 17955
all 17956
imp 17957 89
imp 694 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
all 17966
all 17967
spec 730 5 2981
spec 17968 1 17969
spec 728 298 17970
spec 17945 17946 17971
* 888 527
s 17973
+ 17974 1
= 17975 13526
imp 17976 89
all 17977
imp 17978 89
+ 13531 17973
= 17 17980
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
imp 17979 17985
imp 17986 89
imp 17987 89
imp 13524 17988
imp 17989 89
imp 17990 89
imp 1062 17991
imp 17992 89
imp 17993 89
all 17994
imp 17995 89
imp 17996 89
all 17997
imp 17998 89
* 966 534
s 18000
+ 18001 1
= 18002 2914
imp 18003 89
all 18004
imp 18005 89
+ 2919 18000
= 17 18007
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
imp 18006 18012
imp 18013 89
imp 18014 89
imp 2912 18015
imp 18016 89
imp 18017 89
imp 1062 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
= 112 1055
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
imp 1054 18031
imp 18032 89
= 379 1078
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
imp 1076 18038
imp 18039 89
imp 13658 18040
imp 13521 18041
all 18042
all 18043
= 112 17980
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 17979 18049
imp 18050 89
imp 18051 89
imp 18044 18052
imp 18053 89
imp 18054 89
imp 18033 18055
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
spec 18024 5 2981
spec 18058 1 2981
= 748 14110
imp 18063 89
all 18064
imp 18065 89
+ 14115 51
= 127 18067
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
imp 18066 18072
imp 18073 89
= 231 1116
imp 18075 89
all 18076
imp 18077 89
= 231 888
imp 18079 89
all 18080
imp 18081 89
= 7 1595
imp 18083 89
all 18084
imp 18085 89
+ 1600 5
= 379 18087
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
imp 18086 18092
imp 18093 89
imp 18094 14107
imp 18082 18095
spec 17923 0 2981
spec 18096 51 18097
spec 235 379 2981
mp 18078 18098 18099
mp 18074 18100 2981
mp 1062 2981 18101
= 5 534
imp 18103 89
* 1070 379
s 18105
= 1069 18106
imp 18107 89
all 18108
imp 18109 89
* 1 18106
+ 18111 1067
= 527 18112
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 18110 18117
imp 18118 89
= 6457 966
imp 18120 89
all 18121
imp 18122 89
imp 16930 784
imp 1299 18124
imp 714 17920
imp 2909 18126
all 18127
spec 18128 6 2981
spec 18125 58 18129
= 765 6
imp 18131 89
all 18132
imp 18133 89
imp 13820 18134
spec 175 6 2981
spec 18135 534 18136
mp 1735 18137 2981
mp 18123 18130 18138
= 680 853
imp 18140 89
all 18141
imp 18142 89
= 13774 16917
imp 18144 89
all 18145
imp 18146 89
+ 16922 13275
= 534 18148
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
imp 18147 18153
imp 18154 89
imp 17403 18155
imp 18143 18156
* 1070 534
s 18158
= 1069 18159
imp 18160 89
all 18161
imp 18162 89
* 1 18159
+ 18164 1067
= 705 18165
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
imp 18163 18170
imp 18171 89
imp 714 18172
imp 1667 18173
all 18174
spec 18175 5 2981
spec 18157 1 18176
mp 1735 18177 2981
all 18128
imp 2622 863
all 18180
all 18181
= 680 1295
imp 18183 89
all 18184
imp 18185 89
imp 639 17403
imp 18186 18187
imp 18182 18188
imp 14951 714
imp 2289 18190
all 18191
all 18192
imp 17920 714
imp 2909 18194
imp 18193 18195
all 18196
* 168 1663
s 18198
= 7 18199
imp 18200 89
all 18201
imp 18202 89
* 1 18199
+ 18204 5
= 1798 18205
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
imp 18203 18210
imp 18211 89
imp 18212 862
imp 526 18213
all 18214
all 18215
imp 543 862
imp 870 18217
imp 18216 18218
all 18219
all 18220
* 168 1798
s 18222
= 7 18223
imp 18224 89
all 18225
imp 18226 89
* 1 18223
+ 18228 5
= 1918 18229
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
imp 18227 18234
imp 18235 89
= 1663 536
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
imp 533 18241
imp 18242 89
imp 18236 18243
imp 526 18244
all 18245
all 18246
= 705 658
imp 18248 89
all 18249
imp 18250 89
imp 18251 89
imp 656 18252
imp 18253 89
imp 18254 14951
imp 870 18255
imp 18247 18256
all 18257
all 18258
all 18259
* 168 1918
s 18261
= 7 18262
imp 18263 89
all 18264
imp 18265 89
* 1 18262
+ 18267 5
= 1881 18268
imp 18269 89
all 18270
imp 18271 89
imp 18272 89
imp 18266 18273
imp 18274 89
imp 18275 543
imp 526 18276
all 18277
all 18278
imp 877 18212
imp 870 18280
imp 18279 18281
all 18282
all 18283
all 18284
all 18285
= 1910 855
imp 18287 89
all 18288
imp 18289 89
imp 18290 89
imp 852 18291
imp 18292 89
imp 18293 543
imp 526 18294
all 18295
all 18296
= 1918 536
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
imp 533 18302
imp 18303 89
imp 877 18304
imp 870 18305
imp 18297 18306
all 18307
all 18308
all 18309
all 18310
all 18311
spec 886 379 2981
spec 18312 127 18313
spec 18286 112 18314
spec 18260 17 18315
spec 18221 888 18316
spec 18197 5 18317
spec 18189 1 18318
mp 18179 18319 2981
mp 13475 18320 2981
mp 340 18321 2981
mp 17920 18178 18322
mp 18119 18139 18323
intro 18324
= 25 705
imp 18326 89
all 18327
imp 18328 89
imp 7285 89
imp 18330 13820
imp 121 18331
spec 210 5 2981
spec 18332 534 18333
= 680 6
imp 18335 89
all 18336
imp 18337 89
imp 18338 121
spec 267 5 2981
spec 18339 534 18340
mp 13475 18341 2981
mp 18329 18334 18342
mp 18104 18343 2981
mp 1735 18325 18344
mp 1085 2981 18345
intro 18346
* 6 17
s 18348
+ 18349 1
s 6
* 18351 127
s 18352
= 18350 18353
imp 18354 89
all 18355
imp 18356 89
* 1 18353
+ 18358 18348
= 379 18359
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
imp 18357 18364
imp 18365 89
subst 7179 5 534 2981 7433
+ 1807 1
* 1546 127
s 18369
= 18368 18370
imp 18371 89
all 18372
imp 18373 89
* 1 18370
+ 18375 1806
= 379 18376
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
imp 18374 18381
imp 18382 89
= 7 9382
imp 18384 89
all 18385
imp 18386 89
* 1 9382
+ 18388 5
= 127 18389
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
imp 18387 18394
imp 18395 89
= 1859 9382
imp 18397 89
all 18398
imp 18399 89
+ 18388 534
= 127 18401
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
imp 18400 18406
imp 18407 89
= 5043 9409
imp 18409 89
all 18410
imp 18411 89
* 1 9409
+ 18413 705
= 379 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 18412 18419
imp 18420 89
= 7 9409
imp 18422 89
all 18423
imp 18424 89
+ 18413 5
= 379 18426
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
imp 18425 18431
imp 18432 89
imp 18433 13084
imp 18421 18434
= 169 9436
imp 18436 89
all 18437
imp 18438 89
* 1 9436
+ 18440 17
= 527 18441
imp 18442 89
all 18443
imp 18444 89
imp 18445 89
imp 18439 18446
imp 18447 89
= 7 9436
imp 18449 89
all 18450
imp 18451 89
+ 18440 5
= 527 18453
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
imp 18452 18458
imp 18459 89
imp 18460 104
imp 18448 18461
all 18462
spec 17407 534 17421
spec 18463 527 18464
spec 18435 1 18465
= 1859 17469
imp 18467 89
all 18468
imp 18469 89
+ 17474 534
= 527 18471
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
imp 18470 18476
imp 18477 89
= 5043 966
imp 18479 89
all 18480
imp 18481 89
* 1295 527
s 18483
= 7 18484
imp 18485 89
all 18486
imp 18487 89
* 1 18484
+ 18489 5
= 534 18490
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
imp 18488 18495
imp 18496 89
imp 18497 18433
imp 17185 18498
spec 18128 534 2981
spec 18499 527 18500
spec 92 888 2981
mp 18482 18501 18502
mp 18478 18503 2981
mp 18408 18466 18504
= 169 440
imp 18506 89
all 18507
imp 18508 89
* 1 440
+ 18510 17
= 379 18511
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
imp 18509 18516
imp 18517 89
subst 18518 5 534 2981 2981
mp 18396 18505 18519
subst 18383 527 1 18520 2981
subst 18366 534 5 18367 18521
mp 1085 2981 18522
intro 18523
mp 18104 18347 18524
intro 18525
dne 18526
intro 18527
intro 18528
gen 18529
gen 18530
mp 13478 2981 18531
mp 17895 18532 2981
intro 18533
mp 17898 18102 18534
intro 18535
mp 17901 18062 18536
intro 18537
mp 18060 18061 18538
intro 18539
intro 18540
mp 17924 2981 2981
intro 18542
intro 18543
mp 17926 2981 18544
intro 18545
dne 18546
mp 17924 18541 18547
intro 18548
mp 17895 2981 2981
intro 18550
intro 18551
mp 17926 2981 18552
intro 18553
dne 18554
mp 17895 18549 18555
intro 18556
mp 17927 18557 2981
mp 18026 2981 18558
intro 18559
gen 18560
mp 17929 2981 18561
intro 18562
dne 18563
mp 17999 2981 18564
intro 18565
gen 18566
mp 17932 17972 18567
intro 18568
dne 18569
intro 18570
mp 694 2981 2981
intro 18572
intro 18573
mp 1105 2981 18574
intro 18575
dne 18576
mp 694 18571 18577
intro 18578
mp 1104 2981 2981
intro 18580
intro 18581
mp 1105 2981 18582
intro 18583
dne 18584
mp 1104 18579 18585
intro 18586
mp 1106 2981 2981
intro 18588
intro 18589
mp 1108 2981 18590
intro 18591
dne 18592
mp 1106 18587 18593
intro 18594
mp 1108 2981 14058
intro 18596
dne 18597
mp 1062 18595 18598
intro 18599
mp 1109 18600 2981
mp 17907 2981 18601
intro 18602
gen 18603
mp 1111 2981 18604
intro 18605
dne 18606
mp 17880 2981 18607
intro 18608
gen 18609
mp 1114 2981 18610
intro 18611
dne 18612
intro 18613
gen 18614
gen 18615
mp 1153 17853 18616
intro 18617
= 51 1055
imp 18619 89
all 18620
imp 18621 89
imp 18622 89
imp 1054 18623
imp 18624 89
= 51 333
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
imp 322 18630
imp 18631 89
= 51 1078
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
imp 1076 18637
imp 18638 89
imp 18632 18639
imp 1066 18640
all 18641
all 18642
imp 18625 89
imp 18643 18644
imp 18645 89
imp 18646 89
imp 18625 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
spec 1099 51 2981
* 51 51
s 18654
= 748 18655
imp 18656 89
all 18657
imp 18658 89
* 1 18655
+ 18660 51
= 51 18661
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
imp 18659 18666
imp 18667 89
* 168 51
s 18669
= 7 18670
imp 18671 89
all 18672
imp 18673 89
* 1 18670
+ 18675 5
= 51 18676
imp 18677 89
all 18678
imp 18679 89
imp 18680 89
imp 18674 18681
imp 18682 89
* 1070 51
s 18684
= 1069 18685
imp 18686 89
all 18687
imp 18688 89
* 1 18685
+ 18690 1067
= 51 18691
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 18689 18696
imp 18697 89
imp 18683 18698
imp 1066 18699
all 18700
all 18701
imp 18668 89
imp 18702 18703
imp 18704 89
imp 18705 89
imp 18668 18706
imp 18707 89
spec 18650 51 2981
+ 747 0
= 18710 18655
spec 18657 0 2981
= 18710 1
+ 51 51
= 1 18655
= 18655 1
= 1 18714
= 18714 1
+ 51 0
s 18719
= 18720 193
refl 18720
law 18722
subst 18721 18719 51 7450 18723
addS 51 0
law 18725
subst 18718 18720 747 18724 18726
refl 18714
law 18728
subst 18717 18714 747 18727 18729
= 18655 193
spec 56 51 2981
refl 18655
law 18733
subst 18731 18654 51 18732 18734
subst 18716 747 18714 18730 18735
subst 18715 18655 18714 18736 18734
+ 18714 0
add0 18714
law 18739
+ 1 0
= 18710 18741
refl 18710
law 18743
subst 18742 747 18714 18730 18744
subst 18713 18738 18714 18740 18745
subst 18713 18714 18655 18737 18746
mp 18711 18712 18747
intro 18748
mp 18659 2981 18749
* 0 18655
+ 18751 51
= 51 18752
spec 18663 0 2981
= 1 18752
= 18752 1
+ 0 51
= 18752 14798
= 18751 1
* 0 18714
spec 49 18714 2981
= 18751 48
refl 18751
law 18763
subst 18762 18655 18714 18736 18764
subst 18759 18760 0 18761 18765
refl 18752
law 18767
subst 18758 18751 0 18766 18768
subst 18756 18757 51 14914 18769
subst 18755 18752 51 18770 18768
mp 18753 18754 18771
intro 18772
mp 18665 18750 18773
intro 18774
mp 18668 2981 18775
imp 97 13820
imp 14260 18777
spec 13825 0 13826
spec 18778 5 18779
mp 1066 18780 2981
spec 97 5 2981
mp 14228 18781 18782
mp 7612 14656 18783
intro 18784
dne 18785
intro 18786
intro 18787
gen 18788
gen 18789
mp 18702 2981 18790
mp 18668 18791 18775
intro 18792
mp 18705 18776 18793
intro 18794
mp 18708 18709 18795
intro 18796
mp 18652 18653 18797
intro 18798
mp 1101 18618 18799
intro 18800
imp 1049 1022
all 18802
imp 1214 89
all 18804
imp 18805 89
ind 1049
spec 18804 0 2981
mp 823 18808 2981
intro 18809
mp 18806 18807 18810
spec 1022 1 2981
intro 18812
gen 18813
mp 18803 18811 18814
mp 1050 18801 18815
intro 18816
imp 1256 89
all 18818
imp 18819 89
imp 1022 18820
all 18821
imp 1184 89
all 18823
imp 18824 89
ind 1022
spec 18823 51 2981
mp 846 18827 2981
intro 18828
mp 18825 18826 18829
imp 14781 89
all 18831
imp 18832 89
imp 16116 89
imp 1446 18834
spec 1018 5 2981
spec 18835 1 18836
mp 927 18837 2981
imp 1585 89
all 18839
imp 18840 89
spec 18839 13 2981
mp 1010 2981 2981
intro 18843
intro 18844
mp 1012 2981 18845
intro 18846
dne 18847
mp 1010 18842 18848
intro 18849
mp 18841 2981 18850
intro 18851
gen 18852
mp 1015 18838 18853
intro 18854
dne 18855
mp 18833 2981 18856
intro 18857
gen 18858
mp 1021 2981 18859
intro 18860
dne 18861
intro 18862
gen 18863
mp 18822 18830 18864
mp 1023 18817 18865
intro 18866
= 2749 1557
imp 18868 89
all 18869
imp 18870 89
+ 1562 2747
= 17 18872
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
imp 18871 18877
imp 18878 89
imp 18879 89
imp 1554 18880
imp 18881 89
imp 18882 89
imp 763 18883
imp 18884 89
imp 18885 89
imp 746 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
imp 16084 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
+ 112 527
s 18901
+ 18902 1
= 18903 15849
imp 18904 89
all 18905
imp 18906 89
+ 15854 18901
= 17 18908
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
imp 18907 18913
imp 18914 89
imp 18915 89
imp 15846 18916
imp 18917 89
imp 18918 89
imp 763 18919
imp 18920 89
imp 18921 89
imp 746 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
imp 14991 18931
imp 18932 89
imp 18933 89
all 18934
imp 18935 89
+ 112 534
s 18937
+ 18938 1
= 18939 15049
imp 18940 89
all 18941
imp 18942 89
+ 15054 18937
= 17 18944
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
imp 18943 18949
imp 18950 89
imp 18951 89
imp 15046 18952
imp 18953 89
imp 18954 89
imp 763 18955
imp 18956 89
imp 18957 89
imp 746 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
imp 16210 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
spec 18970 1 2981
= 127 739
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
imp 737 18978
imp 18979 89
= 127 756
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
imp 754 18985
imp 18986 89
= 534 777
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
imp 775 18992
imp 18993 89
= 534 795
imp 18995 89
all 18996
imp 18997 89
imp 18998 89
imp 793 18999
imp 19000 89
imp 18994 19001
imp 13957 19002
imp 1260 19003
all 19004
all 19005
all 19006
imp 19007 13711
imp 19008 89
imp 19009 89
imp 18987 19010
imp 19011 89
imp 19012 89
imp 18980 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
spec 14989 17 2981
= 231 13721
imp 19020 89
all 19021
imp 19022 89
+ 13726 0
= 112 19024
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
imp 19023 19029
imp 19030 89
= 748 17673
imp 19032 89
all 19033
imp 19034 89
+ 17678 51
= 112 19036
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
imp 19035 19041
imp 19042 89
= 7 13776
imp 19044 89
all 19045
imp 19046 89
+ 13781 5
= 527 19048
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 19047 19053
imp 19054 89
* 787 379
s 19056
= 786 19057
imp 19058 89
all 19059
imp 19060 89
* 1 19057
+ 19062 18
= 527 19063
imp 19064 89
all 19065
imp 19066 89
imp 19067 89
imp 19061 19068
imp 19069 89
imp 19055 19070
imp 13946 19071
imp 931 19072
all 19073
all 19074
all 19075
imp 19076 13650
imp 19077 89
imp 19078 89
imp 19043 19079
imp 19080 89
imp 19081 89
imp 19031 19082
imp 19083 89
spec 19016 5 2981
mp 19031 2981 2981
mp 19043 2981 2981
= 2677 1295
imp 19088 89
all 19089
imp 19090 89
* 576 527
s 19092
= 680 19093
imp 19094 89
all 19095
imp 19096 89
* 1 19093
+ 19098 112
= 534 19099
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
imp 19097 19104
imp 19105 89
* 897 527
s 19107
= 7 19108
imp 19109 89
all 19110
imp 19111 89
* 1 19108
+ 19113 5
= 534 19114
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
imp 19112 19119
imp 19120 89
* 1226 527
s 19122
= 4390 19123
imp 19124 89
all 19125
imp 19126 89
* 1 19123
+ 19128 135
= 534 19129
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
imp 19127 19134
imp 19135 89
imp 19121 19136
imp 19106 19137
imp 19091 19138
= 2349 2217
imp 19140 89
all 19141
imp 19142 89
* 578 534
s 19144
= 169 19145
imp 19146 89
all 19147
imp 19148 89
* 1 19145
+ 19150 17
= 705 19151
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
imp 19149 19156
imp 19157 89
* 979 534
s 19159
= 7 19160
imp 19161 89
all 19162
imp 19163 89
* 1 19160
+ 19165 5
= 705 19166
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
imp 19164 19171
imp 19172 89
* 980 534
s 19174
= 786 19175
imp 19176 89
all 19177
imp 19178 89
* 1 19175
+ 19180 18
= 705 19181
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
imp 19179 19186
imp 19187 89
imp 19173 19188
imp 19158 19189
imp 19143 19190
all 19191
* 764 705
s 19193
= 7 19194
imp 19195 89
all 19196
imp 19197 89
* 1 19194
+ 19199 5
= 853 19200
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
imp 19198 19205
imp 19206 89
* 787 705
s 19208
= 786 19209
imp 19210 89
all 19211
imp 19212 89
* 1 19209
+ 19214 18
= 853 19215
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
imp 19213 19220
imp 19221 89
imp 19207 19222
imp 3514 19223
imp 14999 19224
all 19225
all 19226
spec 19227 17 2981
spec 19192 5 19228
spec 19139 1 19229
= 4432 966
imp 19231 89
all 19232
imp 19233 89
= 2677 853
imp 19235 89
all 19236
imp 19237 89
= 4562 5
imp 19239 89
all 19240
imp 19241 89
imp 19242 17134
imp 19238 19243
spec 17143 534 17144
spec 19244 888 19245
mp 931 19246 2981
spec 102 534 2981
mp 19234 19247 19248
mp 1385 19230 19249
mp 13946 19250 2981
mp 19055 19251 2981
intro 19252
intro 19253
intro 19254
gen 19255
gen 19256
gen 19257
mp 19076 2981 19258
mp 13649 19259 2981
intro 19260
mp 19078 19087 19261
intro 19262
mp 19081 19086 19263
intro 19264
mp 19084 19085 19265
intro 19266
mp 19018 19019 19267
intro 19268
mp 14991 2981 19269
= 169 1546
imp 19271 89
all 19272
imp 19273 89
imp 19274 17933
all 19275
all 19276
imp 19277 89
imp 18915 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
all 19284
= 169 2293
imp 19286 89
all 19287
imp 19288 89
imp 19289 715
all 19290
all 19291
imp 19292 89
imp 15945 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
all 19299
imp 19300 89
imp 862 340
imp 698 19302
all 19303
all 19304
imp 19305 89
imp 694 19306
imp 19307 89
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
all 19312
imp 19313 89
all 19314
= 1663 707
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
imp 704 19320
imp 19321 89
imp 19322 340
imp 698 19323
all 19324
all 19325
imp 19326 89
imp 694 19327
imp 19328 89
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
all 19335
all 19336
spec 730 17 2981
spec 19337 5 19338
spec 19315 897 19339
spec 19301 15739 19340
+ 127 534
s 19342
+ 19343 1
= 19344 15049
imp 19345 89
all 19346
imp 19347 89
+ 15054 19342
= 17 19349
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 19348 19354
imp 19355 89
imp 19356 89
imp 15046 19357
imp 19358 89
imp 19359 89
imp 763 19360
imp 19361 89
imp 19362 89
imp 746 19363
imp 19364 89
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
+ 379 705
s 19372
+ 19373 1
= 19374 15154
imp 19375 89
all 19376
imp 19377 89
+ 15159 19372
= 17 19379
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
imp 19378 19384
imp 19385 89
imp 19386 89
imp 15151 19387
imp 19388 89
imp 19389 89
imp 763 19390
imp 19391 89
imp 19392 89
imp 746 19393
imp 19394 89
imp 19395 89
all 19396
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
= 112 739
imp 19402 89
all 19403
imp 19404 89
imp 19405 89
imp 737 19406
imp 19407 89
= 112 756
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
imp 754 19413
imp 19414 89
= 527 777
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
imp 775 19420
imp 19421 89
= 527 795
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
imp 793 19427
imp 19428 89
imp 19422 19429
imp 14145 19430
imp 15042 19431
all 19432
all 19433
all 19434
= 112 19349
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
imp 19348 19440
imp 19441 89
imp 19442 89
imp 19435 19443
imp 19444 89
imp 19445 89
imp 19415 19446
imp 19447 89
imp 19448 89
imp 19408 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
spec 19399 5 2981
spec 19452 1 2981
= 231 1217
imp 19457 89
all 19458
imp 19459 89
= 231 967
imp 19461 89
all 19462
imp 19463 89
imp 3280 14107
imp 19464 19465
spec 19276 0 2981
spec 19466 0 19467
spec 235 1116 2981
mp 19460 19468 19469
mp 1608 19470 2981
mp 746 2981 19471
* 747 127
s 19473
= 748 19474
imp 19475 89
all 19476
imp 19477 89
* 1 19474
+ 19479 51
= 379 19480
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
imp 19478 19485
imp 19486 89
= 748 1217
imp 19488 89
all 19489
imp 19490 89
= 748 967
imp 19492 89
all 19493
imp 19494 89
* 747 379
s 19496
= 7 19497
imp 19498 89
all 19499
imp 19500 89
* 1 19497
+ 19502 5
= 527 19503
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
imp 19501 19508
imp 19509 89
imp 19510 17698
imp 19495 19511
spec 19276 51 2981
spec 19512 51 19513
= 748 6
imp 19515 89
all 19516
imp 19517 89
imp 244 19518
spec 175 51 2981
spec 19519 1116 19520
spec 235 527 2981
mp 18082 19521 19522
mp 19491 19514 19523
mp 19487 19524 2981
mp 763 2981 19525
= 17 853
imp 19527 89
* 787 534
s 19529
= 786 19530
imp 19531 89
all 19532
imp 19533 89
* 1 19530
+ 19535 18
= 705 19536
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
imp 19534 19541
imp 19542 89
+ 787 1
= 19544 2293
imp 19545 89
all 19546
imp 19547 89
+ 1226 1
= 19549 2363
imp 19550 89
all 19551
imp 19552 89
* 1226 705
s 19554
= 7 19555
imp 19556 89
all 19557
imp 19558 89
* 1 19555
+ 19560 5
= 853 19561
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
imp 19559 19566
imp 19567 89
* 1226 379
s 19569
= 7 19570
imp 19571 89
all 19572
imp 19573 89
* 1 19570
+ 19575 5
= 527 19576
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
imp 19574 19581
imp 19582 89
imp 19568 19583
imp 19553 19584
= 169 3980
imp 19586 89
all 19587
imp 19588 89
imp 14951 543
imp 19589 19590
all 19591
spec 19592 1070 2981
spec 19585 8 19593
= 19549 6
imp 19595 89
all 19596
imp 19597 89
imp 17134 19598
spec 175 1070 2981
spec 19599 1295 19600
mp 14714 19601 2981
mp 19548 19594 19602
= 7 1629
imp 19604 89
all 19605
imp 19606 89
+ 1634 5
= 705 19608
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
imp 19607 19613
imp 19614 89
= 2677 2182
imp 19616 89
all 19617
imp 19618 89
= 680 4292
imp 19620 89
all 19621
imp 19622 89
+ 4297 112
= 853 19624
imp 19625 89
all 19626
imp 19627 89
imp 19628 89
imp 19623 19629
imp 19630 89
= 7 4150
imp 19632 89
all 19633
imp 19634 89
+ 4155 5
= 853 19636
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
imp 19635 19641
imp 19642 89
= 4390 19555
imp 19644 89
all 19645
imp 19646 89
+ 19560 135
= 853 19648
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
imp 19647 19653
imp 19654 89
imp 19643 19655
imp 19631 19656
imp 19619 19657
= 2349 1919
imp 19659 89
all 19660
imp 19661 89
= 169 4315
imp 19663 89
all 19664
imp 19665 89
+ 4320 17
= 1663 19667
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 19666 19672
imp 19673 89
* 980 853
s 19675
= 786 19676
imp 19677 89
all 19678
imp 19679 89
* 1 19676
+ 19681 18
= 1663 19682
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
imp 19680 19687
imp 19688 89
imp 4202 19689
imp 19674 19690
imp 19662 19691
all 19692
* 298 1663
s 19694
= 169 19695
imp 19696 89
all 19697
imp 19698 89
* 1 19695
+ 19700 17
= 1798 19701
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 19699 19706
imp 19707 89
* 764 1663
s 19709
= 7 19710
imp 19711 89
all 19712
imp 19713 89
* 1 19710
+ 19715 5
= 1798 19716
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 19714 19721
imp 19722 89
* 787 1663
s 19724
= 786 19725
imp 19726 89
all 19727
imp 19728 89
* 1 19725
+ 19730 18
= 1798 19731
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
imp 19729 19736
imp 19737 89
imp 19723 19738
imp 19708 19739
imp 15211 19740
all 19741
all 19742
spec 19743 17 2981
spec 19693 5 19744
spec 19658 1 19745
mp 14714 19746 2981
= 680 2293
imp 19748 89
all 19749
imp 19750 89
all 19592
= 169 4095
imp 19753 89
all 19754
imp 19755 89
imp 18212 714
imp 19756 19757
all 19758
all 19759
= 577 2363
imp 19761 89
all 19762
imp 19763 89
imp 3085 14934
imp 19764 19765
imp 19760 19766
= 169 5058
imp 19768 89
all 19769
imp 19770 89
imp 18236 862
imp 19771 19772
all 19773
all 19774
imp 543 14951
imp 19589 19776
imp 19775 19777
all 19778
imp 18275 14951
imp 526 19780
all 19781
all 19782
imp 714 18212
imp 870 19784
imp 19783 19785
all 19786
all 19787
* 168 1881
s 19789
= 7 19790
imp 19791 89
all 19792
imp 19793 89
* 1 19790
+ 19795 5
= 1910 19796
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
imp 19794 19801
imp 19802 89
= 1798 536
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
imp 533 19808
imp 19809 89
imp 19803 19810
imp 526 19811
all 19812
all 19813
= 853 658
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
imp 656 19819
imp 19820 89
imp 19821 18236
imp 870 19822
imp 19814 19823
all 19824
all 19825
all 19826
* 168 1910
s 19828
= 7 19829
imp 19830 89
all 19831
imp 19832 89
* 1 19829
+ 19834 5
= 1873 19835
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
imp 19833 19840
imp 19841 89
imp 19842 543
imp 526 19843
all 19844
all 19845
imp 877 18275
imp 870 19847
imp 19846 19848
all 19849
all 19850
all 19851
all 19852
= 4439 855
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
imp 852 19858
imp 19859 89
imp 19860 543
imp 526 19861
all 19862
all 19863
= 1910 536
imp 19865 89
all 19866
imp 19867 89
imp 19868 89
imp 533 19869
imp 19870 89
imp 877 19871
imp 870 19872
imp 19864 19873
all 19874
all 19875
all 19876
all 19877
all 19878
spec 886 534 2981
spec 19879 527 19880
spec 19853 127 19881
spec 19827 112 19882
spec 19788 1546 19883
spec 19779 17 19884
spec 19767 5 19885
mp 19752 19886 2981
= 680 764
imp 19888 89
all 19889
imp 19890 89
= 577 897
imp 19892 89
all 19893
imp 19894 89
imp 17134 3568
imp 19895 19896
imp 108 5390
imp 5722 19898
all 19899
spec 125 168 2981
spec 19900 1070 19901
spec 19897 1546 19902
spec 102 168 2981
mp 19891 19903 19904
mp 15842 19905 2981
mp 19751 19887 19906
mp 484 19907 2981
mp 1627 19747 19908
= 2677 2363
imp 19910 89
all 19911
imp 19912 89
* 897 379
s 19914
= 7 19915
imp 19916 89
all 19917
imp 19918 89
* 1 19915
+ 19920 5
= 527 19921
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
imp 19919 19926
imp 19927 89
imp 19928 19643
imp 19913 19929
imp 19760 19930
spec 19779 168 19884
spec 19931 1 19932
mp 19752 19933 2981
mp 15842 19934 2981
mp 784 19935 2981
mp 19615 19909 19936
mp 19543 19603 19937
intro 19938
= 2677 6
imp 19940 89
all 19941
imp 19942 89
imp 3568 19943
spec 175 168 2981
spec 19944 853 19945
= 113 1663
imp 19947 89
all 19948
imp 19949 89
spec 6568 853 6569
= 680 2217
imp 19952 89
all 19953
imp 19954 89
= 577 6
imp 19956 89
all 19957
imp 19958 89
imp 19959 650
spec 267 17 2981
spec 19960 853 19961
imp 19943 3568
spec 267 168 2981
spec 19963 1295 19964
mp 15842 19965 2981
mp 19955 19962 19966
mp 19950 19951 19967
mp 19528 19968 2981
mp 4553 19946 19969
mp 14714 19939 19970
mp 802 2981 19971
intro 19972
s 18351
* 19974 379
s 19975
= 2856 19976
imp 19977 89
all 19978
imp 19979 89
* 1 19976
+ 19981 2854
= 527 19982
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
imp 19980 19987
imp 19988 89
subst 6581 17 853 2981 6583
s 4147
+ 19991 1
* 15326 379
s 19993
= 19992 19994
imp 19995 89
all 19996
imp 19997 89
* 1 19994
+ 19999 4147
= 527 20000
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
imp 19998 20005
imp 20006 89
* 2217 127
s 20008
= 169 20009
imp 20010 89
all 20011
imp 20012 89
* 1 20009
+ 20014 17
= 379 20015
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
imp 20013 20020
imp 20021 89
= 3928 20009
imp 20023 89
all 20024
imp 20025 89
+ 20014 527
= 379 20027
imp 20028 89
all 20029
imp 20030 89
imp 20031 89
imp 20026 20032
imp 20033 89
* 2182 379
s 20035
= 1859 20036
imp 20037 89
all 20038
imp 20039 89
* 1 20036
+ 20041 534
= 527 20042
imp 20043 89
all 20044
imp 20045 89
imp 20046 89
imp 20040 20047
imp 20048 89
= 7 20036
imp 20050 89
all 20051
imp 20052 89
+ 20041 5
= 527 20054
imp 20055 89
all 20056
imp 20057 89
imp 20058 89
imp 20053 20059
imp 20060 89
imp 20061 13173
imp 20049 20062
* 1919 527
s 20064
= 169 20065
imp 20066 89
all 20067
imp 20068 89
* 1 20065
+ 20070 17
= 534 20071
imp 20072 89
all 20073
imp 20074 89
imp 20075 89
imp 20069 20076
imp 20077 89
= 7 20065
imp 20079 89
all 20080
imp 20081 89
+ 20070 5
= 534 20083
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
imp 20082 20088
imp 20089 89
imp 20090 104
imp 20078 20091
all 20092
imp 3649 104
imp 1627 20094
all 20095
all 20096
= 853 477
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
imp 475 20102
imp 20103 89
= 853 632
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 631 20109
imp 20110 89
imp 20111 104
imp 20104 20112
all 20113
all 20114
all 20115
spec 645 127 2981
spec 20116 112 20117
spec 20097 853 20118
spec 20093 379 20119
spec 20063 5 20120
* 2217 534
s 20122
= 3928 20123
imp 20124 89
all 20125
imp 20126 89
* 1 20123
+ 20128 527
= 705 20129
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
imp 20127 20134
imp 20135 89
= 8194 2293
imp 20137 89
all 20138
imp 20139 89
= 8304 2363
imp 20141 89
all 20142
imp 20143 89
* 2182 705
s 20145
= 7 20146
imp 20147 89
all 20148
imp 20149 89
* 1 20146
+ 20151 5
= 853 20152
imp 20153 89
all 20154
imp 20155 89
imp 20156 89
imp 20150 20157
imp 20158 89
imp 20159 20061
imp 20144 20160
spec 19592 853 2981
spec 20161 379 20162
= 8304 2182
imp 20164 89
all 20165
imp 20166 89
imp 17199 17199
imp 20167 20168
= 8464 17
imp 20170 89
all 20171
imp 20172 89
= 8464 5
imp 20174 89
all 20175
imp 20176 89
imp 108 20177
imp 20173 20178
all 20179
spec 125 1295 2981
spec 20180 1295 20181
spec 20169 1546 20182
spec 92 1295 2981
mp 17189 20183 20184
spec 102 1295 2981
mp 20140 20185 20186
mp 20140 20163 20187
mp 20136 20188 2981
mp 20034 20121 20189
* 6 379
s 20191
= 680 20192
imp 20193 89
all 20194
imp 20195 89
* 1 20192
+ 20197 112
= 527 20198
imp 20199 89
all 20200
imp 20201 89
imp 20202 89
imp 20196 20203
imp 20204 89
subst 20205 17 853 2981 2981
mp 20022 20190 20206
s 10213
+ 20208 1
= 20209 19994
imp 20210 89
all 20211
imp 20212 89
+ 19999 10213
= 527 20214
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
imp 20213 20219
imp 20220 89
* 2293 127
s 20222
= 7 20223
imp 20224 89
all 20225
imp 20226 89
* 1 20223
+ 20228 5
= 379 20229
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
imp 20227 20234
imp 20235 89
= 6979 20223
imp 20237 89
all 20238
imp 20239 89
+ 20228 853
= 379 20241
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
imp 20240 20246
imp 20247 89
* 2363 379
s 20249
= 8194 20250
imp 20251 89
all 20252
imp 20253 89
* 1 20250
+ 20255 1663
= 527 20256
imp 20257 89
all 20258
imp 20259 89
imp 20260 89
imp 20254 20261
imp 20262 89
= 7 20250
imp 20264 89
all 20265
imp 20266 89
+ 20255 5
= 527 20268
imp 20269 89
all 20270
imp 20271 89
imp 20272 89
imp 20267 20273
imp 20274 89
= 853 1
imp 20275 20276
imp 20263 20277
* 3980 527
s 20279
= 169 20280
imp 20281 89
all 20282
imp 20283 89
* 1 20280
+ 20285 17
= 534 20286
imp 20287 89
all 20288
imp 20289 89
imp 20290 89
imp 20284 20291
imp 20292 89
= 7 20280
imp 20294 89
all 20295
imp 20296 89
+ 20285 5
= 534 20298
imp 20299 89
all 20300
imp 20301 89
imp 20302 89
imp 20297 20303
imp 20304 89
imp 20305 104
imp 20293 20306
all 20307
spec 20097 1295 20118
spec 20308 705 20309
spec 20278 1 20310
* 2293 534
s 20312
= 6979 20313
imp 20314 89
all 20315
imp 20316 89
* 1 20313
+ 20318 853
= 705 20319
imp 20320 89
all 20321
imp 20322 89
imp 20323 89
imp 20317 20324
imp 20325 89
= 9620 2293
imp 20327 89
all 20328
imp 20329 89
= 9754 2363
imp 20331 89
all 20332
imp 20333 89
* 2363 705
s 20335
= 7 20336
imp 20337 89
all 20338
imp 20339 89
* 1 20336
+ 20341 5
= 853 20342
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
imp 20340 20347
imp 20348 89
imp 20349 20275
imp 20334 20350
spec 19592 1295 2981
spec 20351 705 20352
spec 92 1546 2981
mp 20330 20353 20354
mp 20326 20355 2981
mp 20248 20311 20356
* 18351 379
s 20358
= 169 20359
imp 20360 89
all 20361
imp 20362 89
* 1 20359
+ 20364 17
= 527 20365
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
imp 20363 20370
imp 20371 89
subst 20372 17 853 2981 2981
mp 20236 20357 20373
subst 20221 705 1 20374 2981
subst 20007 379 5 20207 20375
subst 19989 853 17 19990 20376
mp 802 2981 20377
intro 20378
mp 19528 19973 20379
intro 20380
dne 20381
intro 20382
intro 20383
intro 20384
gen 20385
gen 20386
gen 20387
mp 15846 2981 20388
mp 18915 20389 2981
intro 20390
mp 18918 19526 20391
intro 20392
mp 18921 19472 20393
intro 20394
mp 18924 19456 20395
intro 20396
mp 19454 19455 20397
intro 20398
intro 20399
mp 19277 2981 2981
intro 20401
intro 20402
mp 19279 2981 20403
intro 20404
dne 20405
mp 19277 20400 20406
intro 20407
mp 18915 2981 2981
intro 20409
intro 20410
mp 19279 2981 20411
intro 20412
dne 20413
mp 18915 20408 20414
intro 20415
mp 19280 20416 2981
mp 19401 2981 20417
intro 20418
gen 20419
mp 19282 2981 20420
intro 20421
dne 20422
mp 19371 2981 20423
intro 20424
gen 20425
mp 19285 19341 20426
intro 20427
dne 20428
mp 18930 19270 20429
intro 20430
mp 18933 18973 20431
intro 20432
mp 18972 2981 20433
intro 20434
gen 20435
mp 13651 13665 20436
intro 20437
dne 20438
intro 20439
mp 914 2981 14034
intro 20441
dne 20442
mp 912 20440 20443
intro 20444
mp 896 2981 2981
intro 20446
intro 20447
mp 914 2981 20448
intro 20449
dne 20450
mp 896 20445 20451
intro 20452
mp 915 2981 2981
intro 20454
intro 20455
mp 917 2981 20456
intro 20457
dne 20458
mp 915 20453 20459
intro 20460
mp 917 2981 17572
intro 20462
dne 20463
mp 763 20461 20464
intro 20465
mp 918 2981 2981
intro 20467
intro 20468
mp 920 2981 20469
intro 20470
dne 20471
mp 918 20466 20472
intro 20473
mp 920 2981 17588
intro 20475
dne 20476
mp 746 20474 20477
intro 20478
mp 921 20479 2981
mp 18936 2981 20480
intro 20481
gen 20482
mp 923 2981 20483
intro 20484
dne 20485
mp 18900 2981 20486
intro 20487
gen 20488
mp 926 2981 20489
intro 20490
dne 20491
intro 20492
gen 20493
gen 20494
mp 1019 18867 20495
intro 20496
= 169 19093
imp 20498 89
all 20499
imp 20500 89
+ 19098 17
= 534 20502
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
imp 20501 20507
imp 20508 89
= 7 19093
imp 20510 89
all 20511
imp 20512 89
+ 19098 5
= 534 20514
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
imp 20513 20519
imp 20520 89
imp 20521 104
imp 20509 20522
= 7 19145
imp 20524 89
all 20525
imp 20526 89
+ 19150 5
= 705 20528
imp 20529 89
all 20530
imp 20531 89
imp 20532 89
imp 20527 20533
imp 20534 89
imp 20535 104
imp 19158 20536
all 20537
spec 3530 17 3551
spec 20538 1 20539
spec 20523 5 20540
imp 14934 20521
imp 2283 20542
imp 698 18190
all 20544
spec 20545 17 2981
spec 20543 1 20546
mp 2616 20547 2981
mp 3649 20548 2981
mp 13773 20541 20549
mp 13946 20550 2981
subst 14934 1 5 20551 2981
mp 1627 2981 20552
intro 20553
gen 20554
mp 3651 3668 20555
intro 20556
dne 20557
intro 20558
intro 20559
intro 20560
gen 20561
gen 20562
gen 20563
gen 20564
gen 20565
gen 20566
gen 20567
mp 887 20497 20568
intro 20569
s 747
s 20571
= 20572 739
imp 20573 89
all 20574
imp 20575 89
imp 20576 89
imp 737 20577
imp 20578 89
= 20572 756
imp 20580 89
all 20581
imp 20582 89
imp 20583 89
imp 754 20584
imp 20585 89
= 20572 477
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
imp 475 20591
imp 20592 89
= 20572 777
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
imp 775 20598
imp 20599 89
= 20572 795
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
imp 793 20605
imp 20606 89
imp 20600 20607
imp 20593 20608
imp 827 20609
all 20610
all 20611
all 20612
imp 20586 89
imp 20613 20614
imp 20615 89
imp 20616 89
imp 20586 20617
imp 20618 89
imp 20619 89
imp 20579 20620
imp 20621 89
imp 20622 89
all 20623
imp 20624 89
spec 844 20572 2981
= 231 18655
imp 20627 89
all 20628
imp 20629 89
+ 18660 0
= 20572 20631
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
imp 20630 20636
imp 20637 89
* 747 51
s 20639
= 748 20640
imp 20641 89
all 20642
imp 20643 89
* 1 20640
+ 20645 51
= 20572 20646
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
imp 20644 20651
imp 20652 89
* 298 51
s 20654
= 169 20655
imp 20656 89
all 20657
imp 20658 89
* 1 20655
+ 20660 17
= 20572 20661
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
imp 20659 20666
imp 20667 89
* 764 51
s 20669
= 7 20670
imp 20671 89
all 20672
imp 20673 89
* 1 20670
+ 20675 5
= 20572 20676
imp 20677 89
all 20678
imp 20679 89
imp 20680 89
imp 20674 20681
imp 20682 89
* 787 51
s 20684
= 786 20685
imp 20686 89
all 20687
imp 20688 89
* 1 20685
+ 20690 18
= 20572 20691
imp 20692 89
all 20693
imp 20694 89
imp 20695 89
imp 20689 20696
imp 20697 89
imp 20683 20698
imp 20668 20699
imp 827 20700
all 20701
all 20702
all 20703
imp 20653 89
imp 20704 20705
imp 20706 89
imp 20707 89
imp 20653 20708
imp 20709 89
imp 20710 89
imp 20638 20711
imp 20712 89
spec 20623 51 2981
= 18714 18655
spec 20628 51 2981
mp 20715 20716 18737
intro 20717
mp 20630 2981 20718
* 747 18655
+ 20720 0
= 20572 20721
spec 20633 747 2981
= 20572 1
+ 51 18714
+ 51 20725
= 1 20721
= 20721 1
+ 20726 0
add0 20726
law 20730
= 20721 18741
= 20720 1
* 18714 18714
= 20734 1
+ 18714 18714
+ 18714 1
+ 51 231
= 20737 20738
spec 4757 51 4758
spec 20739 18714 20740
* 51 18714
+ 20742 20742
= 20743 1
+ 18714 20742
= 20745 20737
= 20742 1
+ 18654 18654
= 20748 1
+ 51 18654
= 20750 231
refl 20750
law 20752
subst 20751 18654 51 18732 20753
+ 1 18654
= 20748 20755
refl 20748
law 20757
subst 20756 18654 51 18732 20758
subst 20749 20750 18714 20754 20759
* 51 231
+ 18654 55
= 20761 20762
spec 11820 51 11821
spec 20763 51 20764
subst 20747 20748 18714 20760 20765
refl 20745
law 20767
subst 20746 20742 18714 20766 20768
+ 1 20742
= 20743 20770
refl 20743
law 20772
subst 20771 20742 18714 20766 20773
subst 20744 20745 20736 20769 20774
* 18714 1
+ 55 55
= 20776 20777
spec 10582 51 10583
spec 20778 18714 20779
subst 20735 20743 20736 20775 20780
subst 20735 20736 20726 20741 20781
* 18714 18655
= 20783 20776
refl 20783
law 20785
subst 20784 18655 18714 18736 20786
= 20720 18660
refl 20720
law 20789
subst 20788 747 18714 18730 20790
subst 20733 20783 20734 20787 20791
subst 20733 20734 20726 20782 20792
refl 20721
law 20794
subst 20732 20720 20726 20793 20795
subst 20728 20729 20726 20731 20796
subst 20727 20721 20726 20797 20795
+ 20725 51
= 20799 1
+ 18714 51
+ 51 20801
= 20802 231
spec 20739 51 20740
refl 20802
law 20805
subst 20803 20801 20725 20804 20806
+ 20725 1
+ 51 20737
= 20808 20809
spec 4757 18714 4758
spec 20810 51 20811
subst 20800 20802 20726 20807 20812
s 20725
= 1 20799
+ 20725 0
s 20816
= 20817 193
add0 20725
law 20819
refl 20817
law 20821
subst 20818 20816 20725 20820 20822
addS 20725 0
law 20824
subst 20800 20817 20814 20823 20825
refl 20799
law 20827
subst 20815 20799 20814 20826 20828
= 20572 193
= 20571 1
s 18714
= 1 20801
= 20801 1
s 18738
= 20835 193
refl 20835
law 20837
subst 20836 18738 18714 18740 20838
addS 18714 0
law 20840
subst 20834 20835 20832 20839 20841
refl 20801
law 20843
subst 20833 20801 20832 20842 20844
= 20571 193
refl 20571
law 20847
subst 20846 747 18714 18730 20848
subst 20831 20832 20801 20845 20849
subst 20831 20801 20725 20804 20850
refl 20572
law 20852
subst 20830 20571 20725 20851 20853
subst 20724 20814 20799 20829 20854
subst 20724 20799 20726 20813 20855
subst 20724 20726 20721 20798 20856
mp 20722 20723 20857
intro 20858
mp 20635 20719 20859
intro 20860
mp 20638 2981 20861
+ 747 51
= 20863 20640
spec 20642 51 2981
= 20863 1
= 1 20640
= 20640 1
= 20640 193
= 20639 1
* 18714 51
= 20871 1
spec 20778 51 20779
subst 20872 20748 18714 20760 20873
= 20639 52
refl 20639
law 20876
subst 20875 747 18714 18730 20877
subst 20870 20871 18714 20874 20878
refl 20640
law 20880
subst 20869 20639 18714 20879 20881
subst 20868 20832 20801 20845 20882
subst 20868 20801 20725 20804 20883
subst 20867 20640 20725 20884 20881
= 20863 14798
refl 20863
law 20887
subst 20886 747 18714 18730 20888
subst 20866 20801 20725 20804 20889
subst 20866 20725 20640 20885 20890
mp 20864 20865 20891
intro 20892
mp 20644 2981 20893
* 51 20640
+ 20895 51
= 20572 20896
spec 20648 51 2981
= 1 20896
= 20896 1
= 20896 14798
= 20895 1
* 51 20725
= 20903 1
+ 18654 20742
= 20905 1
+ 51 20742
= 20907 231
refl 20907
law 20909
subst 20908 20742 18714 20766 20910
= 20905 20770
refl 20905
law 20913
subst 20912 18654 51 18732 20914
subst 20906 20907 20725 20911 20915
spec 20763 18714 20764
subst 20904 20905 20725 20916 20917
= 20895 55
refl 20895
law 20920
subst 20919 20640 20725 20884 20921
subst 20902 20903 20725 20918 20922
refl 20896
law 20924
subst 20901 20895 20725 20923 20925
subst 20900 20799 20726 20813 20926
subst 20899 20896 20726 20927 20925
subst 20724 20726 20896 20928 20856
mp 20897 20898 20929
intro 20930
mp 20650 20894 20931
intro 20932
mp 20653 2981 20933
= 765 298
imp 20935 89
all 20936
imp 20937 89
spec 181 168 2981
= 2677 51
imp 20940 89
all 20941
imp 20942 89
imp 244 17134
imp 20943 20944
spec 17143 51 17144
spec 20945 168 20946
mp 827 20947 2981
mp 9236 20948 9249
mp 20938 20939 20949
intro 20950
dne 20951
intro 20952
intro 20953
intro 20954
gen 20955
gen 20956
gen 20957
mp 20704 2981 20958
mp 20653 20959 20933
intro 20960
mp 20707 20934 20961
intro 20962
mp 20710 20862 20963
intro 20964
mp 20713 20714 20965
intro 20966
mp 20625 20626 20967
intro 20968
mp 846 20570 20969
intro 20970
imp 769 20609
all 20972
all 20973
all 20974
imp 20579 89
imp 20975 20976
imp 20977 89
imp 20978 89
imp 20586 20979
imp 20980 89
imp 20981 89
imp 20579 20982
imp 20983 89
imp 20984 89
all 20985
imp 20986 89
spec 821 20572 2981
imp 769 20700
all 20989
all 20990
all 20991
imp 20638 89
imp 20992 20993
imp 20994 89
imp 20995 89
imp 20653 20996
imp 20997 89
imp 20998 89
imp 20638 20999
imp 21000 89
spec 20985 51 2981
= 2 298
imp 21003 89
all 21004
imp 21005 89
= 2677 0
imp 21007 89
all 21008
imp 21009 89
imp 97 17134
imp 21010 21011
spec 17143 0 17144
spec 21012 168 21013
mp 769 21014 2981
spec 97 168 2981
mp 21006 21015 21016
mp 20938 20939 21017
intro 21018
dne 21019
intro 21020
intro 21021
intro 21022
gen 21023
gen 21024
gen 21025
mp 20992 2981 21026
mp 20638 21027 20861
intro 21028
mp 20995 20934 21029
intro 21030
mp 20998 20862 21031
intro 21032
mp 21001 21002 21033
intro 21034
mp 20987 20988 21035
intro 21036
mp 823 20971 21037
intro 21038
imp 378 283
imp 244 21040
all 21041
+ 379 17
+ 21043 1
= 21044 5
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
imp 21042 21049
imp 21050 89
imp 21051 89
imp 244 21052
imp 21053 89
imp 21054 89
all 21055
+ 2476 1
= 21057 5
imp 21058 89
all 21059
imp 21060 89
imp 21061 89
imp 286 21062
imp 21063 89
imp 21064 89
imp 244 21065
imp 21066 89
imp 21067 89
all 21068
imp 21069 89
spec 296 113 2981
spec 21070 5 21071
imp 2107 19302
all 21073
all 21074
imp 21075 89
imp 1362 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 714 665
imp 698 21085
all 21086
all 21087
imp 21088 89
all 21089
imp 6575 283
imp 244 21091
all 21092
imp 862 665
imp 2107 21094
all 21095
all 21096
imp 21097 89
all 21098
imp 21099 89
imp 5404 21100
imp 21093 21101
imp 244 21102
imp 14951 665
imp 526 21104
all 21105
all 21106
imp 21107 89
all 21108
imp 21109 89
imp 14480 21110
imp 286 21111
imp 244 21112
all 21113
imp 19810 665
imp 526 21115
all 21116
all 21117
imp 21118 89
all 21119
imp 21120 89
imp 13816 21121
imp 286 21122
imp 244 21123
all 21124
all 21125
spec 678 127 2981
spec 21126 112 21127
spec 21114 17 21128
spec 21103 1 21129
mp 244 21130 2981
mp 21042 21131 2981
= 2755 21043
imp 21133 89
all 21134
imp 21135 89
= 1866 2476
imp 21137 89
all 21138
imp 21139 89
imp 21061 5404
imp 21140 21141
= 4334 17
imp 21143 89
all 21144
imp 21145 89
imp 108 14480
imp 21146 21147
all 21148
spec 125 127 2981
spec 21149 10653 21150
spec 21142 1 21151
= 10653 10653
spec 21134 5 2981
refl 10653
law 21155
mp 21153 21154 21156
intro 21157
mp 21136 21152 21158
mp 21048 21159 2981
mp 5394 21132 21160
imp 14951 340
imp 1735 21162
all 21163
all 21164
imp 21165 89
imp 1503 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
all 21172
imp 21173 89
= 577 17811
imp 21175 89
all 21176
imp 21177 89
* 1 17811
+ 21179 127
= 5 21180
imp 21181 89
all 21182
imp 21183 89
imp 21184 89
imp 21178 21185
imp 21186 89
= 127 17913
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
imp 17911 21192
imp 21193 89
= 112 17913
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
imp 17911 21199
imp 21200 89
imp 21194 21201
imp 2107 21202
all 21203
all 21204
imp 21205 89
imp 21187 21206
imp 21207 89
imp 21208 89
all 21209
imp 6575 431
imp 244 21211
all 21212
= 8 527
imp 21214 89
all 21215
imp 21216 89
imp 21217 512
imp 244 21218
all 21219
* 1116 127
s 21221
= 169 21222
imp 21223 89
all 21224
imp 21225 89
* 1 21222
+ 21227 17
= 5 21228
imp 21229 89
all 21230
imp 21231 89
imp 21232 89
imp 21226 21233
imp 21234 89
= 379 536
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
imp 533 21240
imp 21241 89
imp 21242 550
imp 1735 21243
all 21244
all 21245
imp 21246 89
imp 21235 21247
imp 21248 89
imp 21249 89
all 21250
imp 21251 89
imp 279 21252
imp 21220 21253
imp 508 21254
imp 279 383
imp 244 21256
all 21257
= 5 13939
imp 21259 89
all 21260
imp 21261 89
imp 21262 89
imp 13938 21263
imp 21264 89
= 527 707
imp 21266 89
all 21267
imp 21268 89
imp 21269 89
imp 704 21270
imp 21271 89
= 112 707
imp 21273 89
all 21274
imp 21275 89
imp 21276 89
imp 704 21277
imp 21278 89
imp 21272 21279
imp 526 21280
all 21281
all 21282
imp 21283 89
imp 21265 21284
imp 21285 89
imp 21286 89
all 21287
imp 21288 89
imp 378 21289
imp 21258 21290
imp 374 21291
all 21292
spec 566 1 2981
spec 565 5 21294
spec 21293 112 21295
spec 21255 17 21296
mp 240 21297 2981
mp 21213 21298 2981
= 21057 17
imp 21300 89
all 21301
imp 21302 89
= 113 2476
imp 21304 89
all 21305
imp 21306 89
= 128 6745
imp 21308 89
all 21309
imp 21310 89
+ 6745 1
= 21312 5
imp 21313 89
all 21314
imp 21315 89
imp 21316 650
imp 21311 21317
= 2755 17
imp 21319 89
all 21320
imp 21321 89
imp 108 5394
imp 21322 21323
all 21324
spec 125 17 2981
spec 21325 21043 21326
spec 21318 5 21327
+ 17 379
= 21329 21043
spec 21305 379 2981
spec 15740 379 15741
mp 21330 21331 21332
intro 21333
mp 21307 21328 21334
mp 21303 21335 2981
mp 117 21299 21336
imp 18212 340
imp 1701 21338
all 21339
all 21340
imp 21341 89
imp 15979 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
spec 21348 1 2981
imp 862 21201
imp 2107 21352
all 21353
all 21354
imp 21355 89
imp 21187 21356
imp 21357 89
spec 21169 17 2981
mp 21187 2981 2981
= 379 17396
imp 21361 89
all 21362
imp 21363 89
imp 21364 89
imp 17395 21365
imp 21366 89
= 127 17396
imp 21368 89
all 21369
imp 21370 89
imp 21371 89
imp 17395 21372
imp 21373 89
imp 21367 21374
imp 6345 21375
= 379 707
imp 21377 89
all 21378
imp 21379 89
imp 21380 89
imp 704 21381
imp 21382 89
imp 21272 21383
imp 1701 21384
all 21385
spec 21386 5 2981
spec 21376 1 21387
mp 2107 21388 2981
imp 14882 21367
imp 6345 21390
imp 18212 21272
imp 1701 21392
all 21393
spec 21394 5 2981
spec 21391 1 21395
mp 2107 21396 2981
mp 862 21397 2981
mp 21194 21389 21398
intro 21399
intro 21400
gen 21401
gen 21402
mp 21355 21360 21403
intro 21404
mp 21358 21359 21405
intro 21406
mp 21171 21351 21407
intro 21408
intro 21409
mp 21205 2981 2981
intro 21411
intro 21412
mp 21207 2981 21413
intro 21414
dne 21415
mp 21205 21410 21416
intro 21417
intro 21360
intro 21419
mp 21207 2981 21420
intro 21421
dne 21422
mp 21187 21418 21423
intro 21424
mp 21208 21425 2981
mp 21350 2981 21426
intro 21427
gen 21428
mp 21210 21337 21429
intro 21430
dne 21431
mp 21174 2981 21432
intro 21433
gen 21434
mp 21090 21161 21435
intro 21436
dne 21437
intro 21438
mp 21048 2981 2981
intro 21440
intro 21441
mp 21050 2981 21442
intro 21443
dne 21444
mp 21048 21439 21445
intro 21446
mp 21042 2981 2981
intro 21448
intro 21449
mp 21050 2981 21450
intro 21451
dne 21452
mp 21042 21447 21453
intro 21454
mp 21051 2981 2981
intro 21456
intro 21457
mp 21053 2981 21458
intro 21459
dne 21460
mp 21051 21455 21461
intro 21462
mp 244 2981 2981
intro 21464
intro 21465
mp 21053 2981 21466
intro 21467
dne 21468
mp 244 21463 21469
intro 21470
mp 21054 21471 2981
mp 21084 2981 21472
intro 21473
gen 21474
mp 21056 21072 21475
intro 21476
dne 21477
gen 21478
gen 21479
gen 21480
gen 21481
mp 731 21039 21482
intro 21483
= 169 127
imp 21485 89
all 21486
imp 21487 89
imp 714 21201
imp 21488 21489
all 21490
all 21491
imp 21492 89
all 21493
imp 21494 89
imp 279 21495
all 21496
spec 21496 5 2981
spec 92 5 2981
mp 7617 21498 21499
intro 21500
= 169 576
imp 21502 89
all 21503
imp 21504 89
imp 21505 21489
all 21506
all 21507
imp 21508 89
all 21509
imp 21510 89
imp 438 21511
imp 21496 21512
all 21513
imp 1066 666
all 21515
all 21516
imp 21517 89
all 21518
imp 21519 89
imp 14228 21520
ind 21496
= 0 333
imp 21523 89
all 21524
imp 21525 89
imp 21526 89
imp 322 21527
imp 21528 89
imp 17920 21529
imp 1066 21530
all 21531
all 21532
spec 21518 0 2981
mp 21533 21534 18790
intro 21535
intro 21536
mp 21521 21522 21537
mp 279 2981 2981
= 169 578
imp 21540 89
all 21541
imp 21542 89
imp 862 550
imp 21543 21544
all 21545
all 21546
imp 21547 89
all 21548
imp 21549 89
imp 17403 89
all 21551
imp 714 89
all 21553
imp 21554 89
= 853 333
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
imp 322 21560
imp 21561 89
imp 21562 89
all 21563
imp 21564 89
all 21565
spec 350 379 2981
spec 21566 127 21567
spec 21555 5 21568
imp 14951 21279
imp 1120 21570
all 21571
all 21572
imp 21573 89
all 21574
imp 21575 89
= 169 3072
imp 21577 89
all 21578
imp 21579 89
+ 3077 17
= 5 21581
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
imp 21580 21586
imp 21587 89
imp 21383 21279
imp 698 21589
all 21590
all 21591
imp 21592 89
imp 21588 21593
imp 21594 89
imp 21595 89
all 21596
= 231 379
imp 21598 89
all 21599
imp 21600 89
= 59 527
imp 21602 89
all 21603
imp 21604 89
imp 6575 21605
imp 244 21606
all 21607
= 5 14703
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
imp 14701 21613
imp 21614 89
= 527 855
imp 21616 89
all 21617
imp 21618 89
imp 21619 89
imp 852 21620
imp 21621 89
= 112 855
imp 21623 89
all 21624
imp 21625 89
imp 21626 89
imp 852 21627
imp 21628 89
imp 21622 21629
imp 2107 21630
all 21631
all 21632
imp 21633 89
imp 21615 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 6575 21639
imp 21608 21640
imp 21601 21641
= 231 527
imp 21643 89
all 21644
imp 21645 89
= 59 534
imp 21647 89
all 21648
imp 21649 89
imp 279 21650
imp 244 21651
all 21652
= 5 1620
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
imp 1618 21658
imp 21659 89
= 534 14944
imp 21661 89
all 21662
imp 21663 89
imp 21664 89
imp 14942 21665
imp 21666 89
= 112 14944
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
imp 14942 21672
imp 21673 89
imp 21667 21674
imp 526 21675
all 21676
all 21677
imp 21678 89
imp 21660 21679
imp 21680 89
imp 21681 89
all 21682
imp 21683 89
imp 21217 21684
imp 21653 21685
imp 21646 21686
all 21687
= 705 536
imp 21689 89
all 21690
imp 21691 89
imp 21692 89
imp 533 21693
imp 21694 89
imp 21695 550
imp 526 21696
all 21697
all 21698
imp 21699 89
imp 522 21700
imp 21701 89
imp 21702 89
all 21703
imp 21704 89
imp 279 21705
imp 515 21706
imp 508 21707
all 21708
all 21709
spec 566 5 2981
spec 21710 112 21711
spec 21688 17 21712
spec 21642 1 21713
mp 374 21714 2981
= 8 534
imp 21716 89
all 21717
imp 21718 89
imp 21719 21605
imp 244 21720
spec 21721 1 2981
mp 244 21722 2981
imp 5394 108
imp 5727 21724
spec 125 1 2981
spec 124 112 21726
spec 21725 379 21727
mp 378 21728 2981
mp 6052 21729 2981
mp 21217 21723 21730
intro 21731
intro 21732
gen 21733
mp 386 21715 21734
= 4334 127
imp 21736 89
all 21737
imp 21738 89
imp 13816 108
imp 18329 21740
spec 124 527 21726
spec 21741 112 21742
= 7 16981
imp 21744 89
all 21745
imp 21746 89
+ 16986 5
= 705 21748
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
imp 21747 21753
imp 21754 89
= 8 705
imp 21756 89
all 21757
imp 21758 89
imp 21755 21759
= 8 853
imp 21761 89
all 21762
imp 21763 89
imp 862 21764
all 21765
= 8 1663
imp 21767 89
all 21768
imp 21769 89
imp 3661 21770
all 21771
all 21772
spec 571 527 2981
spec 21773 379 21774
spec 21766 17 21775
spec 21760 1 21776
mp 17403 21777 2981
mp 21719 21743 21778
mp 21739 21779 2981
mp 378 21735 21780
imp 18212 21629
imp 9206 21782
all 21783
all 21784
imp 21785 89
all 21786
imp 21787 89
spec 21786 1 2981
= 5 379
imp 21790 89
= 680 534
imp 21792 89
all 21793
imp 21794 89
= 527 3519
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
imp 3518 21800
imp 21801 89
= 127 3519
imp 21803 89
all 21804
imp 21805 89
imp 21806 89
imp 3518 21807
imp 21808 89
imp 21802 21809
imp 21795 21810
= 379 14944
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
imp 14942 21816
imp 21817 89
imp 21667 21818
imp 1735 21819
all 21820
spec 21821 5 2981
spec 21811 1 21822
mp 698 21823 2981
= 7 19695
imp 21825 89
all 21826
imp 21827 89
+ 19700 5
= 1798 21829
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
imp 21828 21834
imp 21835 89
imp 21836 21802
imp 21795 21837
imp 18236 21667
imp 1735 21839
all 21840
spec 21841 5 2981
spec 21838 1 21842
mp 698 21843 2981
mp 14951 21844 2981
mp 21383 21824 21845
intro 21846
spec 18332 379 18333
spec 18339 379 18340
mp 1120 21849 2981
mp 5832 21848 21850
mp 21791 21851 2981
mp 698 21847 21852
mp 21279 2981 21853
intro 21854
* 6 705
s 21856
= 169 21857
imp 21858 89
all 21859
imp 21860 89
* 1 21857
+ 21862 17
= 127 21863
imp 21864 89
all 21865
imp 21866 89
imp 21867 89
imp 21861 21868
imp 21869 89
subst 7179 5 379 2981 7433
* 1116 853
s 21872
= 7 21873
imp 21874 89
all 21875
imp 21876 89
* 1 21873
+ 21878 5
= 1663 21879
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
imp 21877 21884
imp 21885 89
* 888 705
s 21887
= 7 21888
imp 21889 89
all 21890
imp 21891 89
* 1 21888
+ 21893 5
= 127 21894
imp 21895 89
all 21896
imp 21897 89
imp 21898 89
imp 21892 21899
imp 21900 89
= 577 21873
imp 21902 89
all 21903
imp 21904 89
+ 21878 127
= 1663 21906
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
imp 21905 21911
imp 21912 89
* 888 1663
s 21914
= 1491 21915
imp 21916 89
all 21917
imp 21918 89
* 1 21915
+ 21920 379
= 1798 21921
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
imp 21919 21926
imp 21927 89
= 7 21915
imp 21929 89
all 21930
imp 21931 89
+ 21920 5
= 1798 21933
imp 21934 89
all 21935
imp 21936 89
imp 21937 89
imp 21932 21938
imp 21939 89
imp 21940 8041
imp 21928 21941
* 966 1798
s 21943
= 169 21944
imp 21945 89
all 21946
imp 21947 89
* 1 21944
+ 21949 17
= 1918 21950
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
imp 21948 21955
imp 21956 89
= 7 21944
imp 21958 89
all 21959
imp 21960 89
+ 21949 5
= 1918 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
imp 21961 21967
imp 21968 89
imp 21969 104
imp 21957 21970
all 21971
* 298 1918
s 21973
= 169 21974
imp 21975 89
all 21976
imp 21977 89
* 1 21974
+ 21979 17
= 1881 21980
imp 21981 89
all 21982
imp 21983 89
imp 21984 89
imp 21978 21985
imp 21986 89
= 7 21974
imp 21988 89
all 21989
imp 21990 89
+ 21979 5
= 1881 21992
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
imp 21991 21997
imp 21998 89
imp 21999 104
imp 21987 22000
all 22001
all 22002
= 1910 477
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
imp 475 22008
imp 22009 89
= 1910 632
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
imp 631 22015
imp 22016 89
imp 22017 104
imp 22010 22018
all 22019
all 22020
all 22021
spec 645 853 2981
spec 22022 705 22023
spec 22003 379 22024
spec 21972 112 22025
spec 21942 1 22026
mp 21913 22027 2981
mp 21886 22028 2981
subst 21901 112 1 22029 2981
intro 22030
* 6 1663
s 22032
= 169 22033
imp 22034 89
all 22035
imp 22036 89
* 1 22033
+ 22038 17
= 1798 22039
imp 22040 89
all 22041
imp 22042 89
imp 22043 89
imp 22037 22044
imp 22045 89
subst 13124 379 5 21871 13185
subst 22046 5 379 22047 2981
mp 21886 22031 22048
subst 21870 379 5 21871 22049
mp 21279 2981 22050
intro 22051
mp 21791 21855 22052
intro 22053
dne 22054
intro 22055
intro 22056
gen 22057
gen 22058
mp 21573 21789 22059
intro 22060
intro 22061
mp 21592 2981 2981
intro 22063
intro 22064
mp 21594 2981 22065
intro 22066
dne 22067
mp 21592 22062 22068
intro 22069
mp 21588 2981 2981
intro 22071
intro 22072
mp 21594 2981 22073
intro 22074
dne 22075
mp 21588 22070 22076
intro 22077
mp 21595 22078 2981
mp 21788 2981 22079
intro 22080
gen 22081
mp 21597 21781 22082
intro 22083
dne 22084
mp 21576 2981 22085
intro 22086
gen 22087
mp 21552 21569 22088
intro 22089
dne 22090
mp 21550 2981 22091
intro 22092
gen 22093
mp 21494 21539 22094
intro 22095
dne 22096
intro 22097
= 25 168
imp 22099 89
all 22100
imp 22101 89
imp 186 108
imp 22102 22103
spec 124 193 21726
spec 22104 17 22105
spec 102 1 2981
mp 102 22106 22107
mp 438 22108 2981
mp 279 22098 22109
intro 22110
intro 22111
gen 22112
mp 21514 21538 22113
mp 21497 21501 22114
intro 22115
intro 22116
intro 22117
gen 22118
gen 22119
gen 22120
gen 22121
mp 679 21484 22122
intro 22123
+ 485 5
= 22125 379
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
imp 631 22130
imp 22131 89
+ 485 17
= 22133 379
imp 22134 89
all 22135
imp 22136 89
imp 22137 89
imp 475 22138
imp 22139 89
* 3072 1
+ 22141 112
= 22142 527
imp 22143 89
all 22144
imp 22145 89
imp 22146 89
imp 14683 22147
imp 22148 89
+ 22141 5
= 22150 527
imp 22151 89
all 22152
imp 22153 89
imp 22154 89
imp 3076 22155
imp 22156 89
imp 22157 7285
imp 22149 22158
* 14697 1
+ 22160 17
= 22161 534
imp 22162 89
all 22163
imp 22164 89
imp 22165 89
imp 14701 22166
imp 22167 89
= 7 14697
imp 22169 89
all 22170
imp 22171 89
+ 22160 5
= 22173 534
imp 22174 89
all 22175
imp 22176 89
imp 22177 89
imp 22172 22178
imp 22179 89
imp 22180 104
imp 22168 22181
all 22182
= 602 705
imp 22184 89
all 22185
imp 22186 89
imp 22187 89
imp 601 22188
imp 22189 89
= 304 705
imp 22191 89
all 22192
imp 22193 89
imp 22194 89
imp 302 22195
imp 22196 89
imp 22197 104
imp 22190 22198
all 22199
all 22200
spec 621 127 2981
spec 22201 317 22202
spec 22183 5 22203
spec 22159 1 22204
imp 3085 22157
* 529 1
+ 22207 5
= 22208 534
imp 22209 89
all 22210
imp 22211 89
imp 22212 89
imp 533 22213
imp 22214 89
imp 543 22215
all 22216
= 705 333
imp 22218 89
all 22219
imp 22220 89
imp 22221 89
imp 322 22222
imp 22223 89
= 324 705
imp 22225 89
all 22226
imp 22227 89
imp 22228 89
imp 322 22229
imp 22230 89
imp 22224 22231
all 22232
all 22233
spec 626 127 2981
spec 22234 112 22235
spec 22217 17 22236
spec 22206 5 22237
mp 484 22238 2981
mp 22140 22205 22239
spec 22206 1 22237
mp 639 22241 2981
mp 22132 22240 22242
intro 22243
intro 22244
gen 22245
gen 22246
gen 22247
gen 22248
gen 22249
mp 646 22124 22250
intro 22251
mp 322 2981 2981
intro 22253
intro 22254
mp 339 2981 22255
intro 22256
dne 22257
mp 322 2981 22258
mp 337 2981 2981
intro 22260
intro 22261
mp 339 2981 22262
intro 22263
dne 22264
spec 22135 1 2981
* 443 5
+ 22267 17
= 22268 1
subst 13189 127 333 2981 13327
= 22268 42
= 485 476
spec 66 318 2981
spec 22272 1 22273
refl 324
law 22275
subst 22271 323 332 22274 22276
subst 22269 333 127 22270 22277
mp 325 22266 22278
intro 22279
mp 22137 2981 22280
intro 22281
gen 22282
mp 336 22265 22283
intro 22284
dne 22285
mp 328 22259 22286
intro 22287
intro 22288
gen 22289
gen 22290
gen 22291
gen 22292
mp 627 22252 22293
intro 22294
imp 588 89
all 22296
+ 583 17
= 584 22298
= 4765 15739
imp 22300 7927
spec 13311 17 13312
spec 22301 583 22302
+ 10493 127
= 22304 1
+ 9376 112
+ 10493 112
= 22306 22307
imp 279 7285
imp 121 22309
spec 214 5 2981
spec 22310 1 22311
= 680 578
imp 22313 89
all 22314
imp 22315 89
+ 936 112
= 22317 527
+ 9376 127
= 22319 527
imp 22320 204
imp 22318 22321
imp 6117 22322
+ 1265 127
= 22324 534
+ 10896 379
= 22326 534
imp 22327 204
imp 22325 22328
imp 6229 22329
all 22330
= 3928 966
imp 22332 89
all 22333
imp 22334 89
+ 1705 379
= 22336 705
+ 10736 17
= 22338 705
imp 22339 204
imp 22337 22340
imp 22335 22341
all 22342
all 22343
+ 1671 112
= 22345 853
* 966 1
+ 22347 17
= 22348 853
imp 22349 204
imp 22346 22350
imp 7075 22351
all 22352
all 22353
all 22354
= 584 1663
= 587 1663
imp 22357 204
imp 22356 22358
imp 582 22359
all 22360
all 22361
all 22362
all 22363
spec 596 379 2981
spec 22364 127 22365
spec 22355 17 22366
spec 22344 112 22367
spec 22331 1 22368
spec 22323 5 22369
mp 22316 22370 2981
mp 588 22371 2981
mp 585 22372 2981
mp 108 22312 22373
= 22304 527
= 22306 527
imp 22376 279
imp 22375 22377
imp 6743 22378
+ 1265 379
= 22380 534
+ 10896 127
= 22382 534
imp 22383 204
imp 22381 22384
imp 6848 22385
all 22386
+ 1705 527
= 22388 705
imp 22389 22340
imp 6950 22390
all 22391
all 22392
spec 22355 112 22366
spec 22393 17 22394
spec 22387 5 22395
spec 22379 1 22396
mp 582 22397 2981
mp 585 22398 2981
mp 588 22399 2981
mp 204 22374 22400
subst 7179 5 1 22401 7433
subst 3428 1 5 22402 3558
refl 22298
law 22404
subst 22308 5 1 22403 22405
= 1 22317
refl 587
law 22408
subst 22407 587 379 2981 22409
subst 13173 587 22298 22406 22410
subst 22305 379 22298 22411 2981
mp 22299 22303 22412
mp 6561 2981 22413
intro 22414
gen 22415
mp 22297 2981 22416
intro 22417
dne 22418
mp 37 2981 22419
intro 22420
gen 22421
mp 605 2981 22422
intro 22423
dne 22424
intro 22425
mp 613 2981 2981
intro 22427
intro 22428
mp 615 2981 22429
intro 22430
dne 22431
mp 613 22426 22432
intro 22433
mp 302 2981 2981
intro 22435
intro 22436
mp 615 2981 22437
intro 22438
dne 22439
mp 302 22434 22440
intro 22441
mp 616 22442 2981
intro 22443
mp 606 2981 2981
intro 22445
intro 22446
mp 608 2981 22447
intro 22448
dne 22449
mp 606 22444 22450
intro 22451
mp 601 2981 2981
intro 22453
intro 22454
mp 608 2981 22455
intro 22456
dne 22457
mp 601 22452 22458
intro 22459
mp 609 22460 2981
intro 22461
intro 22462
gen 22463
gen 22464
gen 22465
gen 22466
mp 622 22295 22467
intro 22468
s 22304
+ 22470 1
= 22471 22304
imp 22472 89
all 22473
imp 22474 89
spec 181 584 2981
+ 22317 1
= 22477 22304
imp 22478 89
all 22479
imp 22480 89
= 22471 22317
imp 22482 89
all 22483
imp 22484 89
+ 10496 379
s 22486
+ 22487 1
+ 10492 127
= 22488 22489
imp 22490 89
all 22491
imp 22492 89
+ 22489 1
= 22494 5
imp 22495 89
all 22496
imp 22497 89
= 22488 5
imp 22499 89
all 22500
imp 22501 89
imp 22498 22502
imp 22493 22503
+ 17434 527
s 22505
+ 22506 1
= 22507 17
imp 22508 89
all 22509
imp 22510 89
= 22507 5
imp 22512 89
all 22513
imp 22514 89
imp 108 22515
imp 22511 22516
all 22517
s 584
spec 125 22519 2981
spec 22518 587 22520
spec 22504 584 22521
+ 10493 578
+ 22523 1
= 22524 22317
imp 22525 89
all 22526
imp 22527 89
= 22471 22523
imp 22529 89
all 22530
imp 22531 89
+ 10496 1116
= 22488 22533
imp 22534 89
all 22535
imp 22536 89
+ 22533 1
= 22538 5
imp 22539 89
all 22540
imp 22541 89
imp 22542 22502
imp 22537 22543
+ 583 576
spec 22518 22545 22520
spec 22544 587 22546
+ 10493 576
+ 22548 1
= 22549 22523
imp 22550 89
all 22551
imp 22552 89
= 22471 22548
imp 22554 89
all 22555
imp 22556 89
+ 10496 578
= 22488 22558
imp 22559 89
all 22560
imp 22561 89
+ 22558 1
= 22563 5
imp 22564 89
all 22565
imp 22566 89
imp 22567 22502
imp 22562 22568
+ 583 298
spec 22518 22570 22520
spec 22569 22545 22571
= 22519 22570
= 22470 1
imp 22574 22502
spec 110 22519 2981
spec 22575 22570 22576
= 1 22548
addS 583 112
law 22579
refl 22570
law 22581
subst 22578 22570 22519 22580 22582
mp 22573 22577 22583
mp 22557 22572 22584
+ 10493 1
= 22586 10493
imp 22587 89
all 22588
imp 22589 89
+ 10496 1
= 22591 10496
imp 22592 89
all 22593
imp 22594 89
+ 10496 5
= 22563 22596
imp 22597 89
all 22598
imp 22599 89
imp 5390 22600
imp 22595 22601
+ 17434 1
= 22603 17434
imp 22604 89
all 22605
imp 22606 89
+ 17434 17
+ 22608 1
+ 17434 5
= 22609 22610
imp 22611 89
all 22612
imp 22613 89
imp 108 22614
imp 22607 22615
all 22616
+ 17468 1
= 22618 112
imp 22619 89
all 22620
imp 22621 89
+ 17468 17
+ 22623 1
= 22624 135
imp 22625 89
all 22626
imp 22627 89
imp 108 22628
imp 22622 22629
all 22630
all 22631
spec 144 583 2981
spec 22632 583 22633
spec 22617 298 22634
spec 22602 576 22635
spec 92 583 2981
mp 22590 22636 22637
mp 582 22638 2981
mp 22553 22585 22639
mp 22532 22547 22640
+ 936 1
= 22642 22317
imp 22643 89
all 22644
imp 22645 89
= 22524 936
imp 22647 89
all 22648
imp 22649 89
= 22538 10492
imp 22651 89
all 22652
imp 22653 89
+ 10492 1
= 22655 5
imp 22656 89
all 22657
imp 22658 89
imp 22659 22542
imp 22654 22660
+ 17434 888
+ 22662 1
= 22663 17
imp 22664 89
all 22665
imp 22666 89
= 22663 5
imp 22668 89
all 22669
imp 22670 89
imp 108 22671
imp 22667 22672
all 22673
spec 125 22545 2981
spec 22674 586 22675
spec 22661 587 22676
* 578 168
+ 22678 1
= 22679 936
imp 22680 89
all 22681
imp 22682 89
= 22524 22678
imp 22684 89
all 22685
imp 22686 89
* 1116 298
= 22538 22688
imp 22689 89
all 22690
imp 22691 89
+ 22688 1
= 22693 5
imp 22694 89
all 22695
imp 22696 89
imp 22697 22542
imp 22692 22698
* 576 6
spec 22674 22700 22675
spec 22699 586 22701
= 22545 22700
= 22523 1
imp 22704 22542
spec 110 22545 2981
spec 22705 22700 22706
= 1 22678
mulS 576 5
law 22709
refl 22700
law 22711
subst 22708 22700 22545 22710 22712
mp 22703 22707 22713
mp 22687 22702 22714
= 22693 1265
imp 22716 89
all 22717
imp 22718 89
imp 13820 22719
imp 13983 22720
= 1859 888
imp 22722 89
all 22723
imp 22724 89
+ 9379 1
= 22726 1705
imp 22727 89
all 22728
imp 22729 89
imp 108 22730
imp 22725 22731
all 22732
* 966 17
+ 22734 1
= 22735 148
imp 22736 89
all 22737
imp 22738 89
imp 108 22739
imp 6285 22740
all 22741
all 22742
spec 157 576 2981
spec 22743 576 22744
spec 22733 6 22745
spec 22721 1 22746
mp 13979 22747 14017
mp 186 22748 2981
mp 22683 22715 22749
mp 22650 22677 22750
= 587 587
spec 22644 17 2981
mp 22752 22753 22409
intro 22754
mp 22646 22751 22755
mp 22528 22641 22756
mp 22485 22522 22757
= 587 584
= 22317 1
imp 22760 22498
spec 110 587 2981
spec 22761 584 22762
= 1 22304
refl 584
law 22765
subst 22764 584 379 2981 22766
subst 22760 379 584 22767 2981
mp 22759 22763 22768
mp 22481 22758 22769
mp 22475 22476 22770
intro 22771
mp 186 22772 14215
intro 22773
dne 22774
intro 22775
intro 22776
intro 22777
gen 22778
gen 22779
gen 22780
gen 22781
gen 22782
gen 22783
mp 597 22469 22784
intro 22785
imp 3428 89
spec 210 1 2981
spec 209 5 22788
imp 287 279
spec 206 5 2981
spec 22790 1 22791
mp 200 22792 2981
mp 204 22789 22793
imp 7285 121
spec 110 5 2981
spec 22795 1 22796
subst 3428 1 5 2981 3558
mp 104 22797 22798
mp 108 2981 22799
intro 22800
mp 22787 22794 22801
intro 22802
gen 22803
gen 22804
mp 575 22786 22805
intro 22806
+ 5 332
= 22808 127
spec 5725 332 2981
* 5 443
+ 17 22811
= 22812 1
spec 4694 332 4695
subst 22813 333 127 22270 22814
mp 22809 22810 22815
intro 22816
mp 5727 2981 22817
intro 22818
gen 22819
mp 336 22265 22820
intro 22821
dne 22822
intro 22823
gen 22824
gen 22825
gen 22826
gen 22827
mp 572 22807 22828
intro 22829
* 20192 1
* 3072 17
s 22832
= 22831 22833
imp 22834 89
all 22835
imp 22836 89
imp 3169 22837
all 22838
imp 22839 89
all 22840
imp 204 383
imp 244 22842
all 22843
* 6 527
s 22845
* 22846 1
* 16902 17
s 22848
= 22847 22849
imp 22850 89
all 22851
imp 22852 89
imp 438 22853
all 22854
imp 22855 89
all 22856
imp 22857 89
imp 22844 22858
imp 374 22859
spec 457 17 2981
spec 22860 5 22861
mp 508 22862 2981
mp 515 22863 2981
= 5 14684
imp 22865 89
all 22866
imp 22867 89
imp 22868 89
imp 14683 22869
imp 22870 89
imp 714 21279
imp 698 22872
all 22873
all 22874
imp 22875 89
imp 22871 22876
imp 22877 89
imp 22878 89
all 22879
imp 22880 89
s 22267
* 442 379
+ 22883 17
* 22882 22884
+ 379 22885
= 22886 477
imp 22887 89
all 22888
imp 22889 89
imp 22890 89
imp 475 22891
imp 22892 89
* 14697 112
s 22894
* 14696 534
+ 22896 127
* 22895 22897
+ 534 22898
= 22899 536
imp 22900 89
all 22901
imp 22902 89
imp 22903 89
imp 533 22904
imp 22905 89
imp 543 22906
imp 526 22907
all 22908
all 22909
imp 22910 89
imp 22893 22911
imp 22912 89
s 323
* 317 127
+ 22915 5
* 22914 22916
+ 127 22917
spec 22879 22918 2981
= 25 442
imp 22920 89
all 22921
imp 22922 89
imp 121 18338
spec 175 5 2981
spec 22924 317 22925
= 128 442
imp 22927 89
all 22928
imp 22929 89
imp 5394 121
imp 6021 22931
= 128 17
imp 22933 89
all 22934
imp 22935 89
imp 108 650
imp 22936 22937
all 22938
spec 125 5 2981
spec 22939 112 22940
spec 22932 317 22941
mp 5694 22942 2981
+ 1594 1
= 22944 442
imp 22945 89
all 22946
imp 22947 89
= 128 1594
imp 22949 89
all 22950
imp 22951 89
= 2755 3266
imp 22953 89
all 22954
imp 22955 89
+ 3266 1
= 22957 5
imp 22958 89
all 22959
imp 22960 89
imp 22961 5394
imp 22956 22962
spec 5407 10521 5408
spec 22963 317 22964
= 112 10521
imp 8041 5394
spec 110 112 2981
spec 22967 10521 22968
= 1 1594
spec 56 112 2981
refl 10521
law 22972
subst 22970 10521 112 22971 22973
mp 22966 22969 22974
mp 22952 22965 22975
= 22957 583
imp 22977 89
all 22978
imp 22979 89
imp 5394 22980
imp 9240 22981
= 231 578
imp 22983 89
all 22984
imp 22985 89
+ 10518 1
= 22987 936
imp 22988 89
all 22989
imp 22990 89
imp 108 22991
imp 22986 22992
all 22993
= 22987 148
imp 22995 89
all 22996
imp 22997 89
imp 108 22998
imp 508 22999
all 23000
all 23001
spec 157 51 2981
spec 23002 168 23003
spec 22994 112 23004
spec 22982 112 23005
mp 9236 23006 9249
spec 92 112 2981
mp 7240 23007 23008
mp 22948 22976 23009
mp 22930 22943 23010
mp 22923 22926 23011
mp 475 2981 23012
* 1 22916
+ 23014 127
* 23015 318
+ 23016 5
= 22918 23017
spec 22888 23015 2981
s 485
* 23020 22884
+ 379 23021
* 1 22884
+ 23023 379
* 23024 443
+ 23025 17
= 23022 23026
s 22141
* 3071 527
+ 23029 5
* 23028 23030
+ 527 23031
* 1 23030
+ 23033 527
* 23034 3072
+ 23035 5
= 23032 23036
all 23037
s 22160
* 14696 17
+ 23040 5
* 23039 23041
+ 17 23042
* 1 23041
+ 23044 17
* 23045 14697
+ 23046 5
= 23043 23047
all 23048
all 23049
spec 470 317 2981
spec 23050 127 23051
spec 23038 5 23052
spec 23027 1 23053
mp 23018 23019 23054
intro 23055
mp 22890 23013 23056
intro 23057
mp 22893 2981 23058
= 22207 22898
imp 23060 89
all 23061
imp 23062 89
* 1614 1
= 23064 5
imp 23065 89
all 23066
imp 23067 89
+ 705 5
= 23069 1620
imp 23070 89
all 23071
imp 23072 89
imp 23073 89
imp 1618 23074
imp 23075 89
imp 23068 23076
imp 1627 23077
+ 23029 112
* 22833 23079
* 4292 1
= 23081 5
imp 23082 89
all 23083
imp 23084 89
+ 853 5
= 23086 4298
imp 23087 89
all 23088
imp 23089 89
imp 23090 89
imp 4296 23091
imp 23092 89
imp 23085 23093
imp 4305 23094
all 23095
* 14857 1
= 23097 5
imp 23098 89
all 23099
imp 23100 89
+ 1663 5
= 23102 14863
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
imp 14861 23107
imp 23108 89
imp 23101 23109
imp 14870 23110
all 23111
all 23112
+ 1798 5
= 23114 477
imp 23115 89
all 23116
imp 23117 89
imp 23118 89
imp 475 23119
imp 23120 89
imp 489 23121
imp 14893 23122
all 23123
all 23124
all 23125
spec 503 527 2981
spec 23126 379 23127
spec 23113 5 23128
spec 23096 1 23129
spec 23078 23080 23130
mp 543 23131 2981
= 22207 22895
imp 23133 89
all 23134
imp 23135 89
* 1116 534
s 23137
* 23138 127
s 23139
= 23064 23140
imp 23141 89
all 23142
imp 23143 89
* 23140 5
= 23064 23145
imp 23146 89
all 23147
imp 23148 89
imp 23144 23149
= 23081 17
imp 23151 89
all 23152
imp 23153 89
= 23081 69
imp 23155 89
all 23156
imp 23157 89
imp 23154 23158
all 23159
spec 264 20192 2981
spec 23160 22833 23161
spec 23150 23079 23162
= 7 527
imp 23164 89
all 23165
imp 23166 89
* 6 534
s 23168
* 23169 1
= 23170 23140
imp 23171 89
all 23172
imp 23173 89
imp 23167 23174
spec 23175 5 2981
mp 526 23176 2981
mp 23136 23163 23177
mp 23063 23132 23178
intro 23179
intro 23180
gen 23181
gen 23182
mp 22910 23059 23183
intro 23184
mp 22913 22919 23185
intro 23186
mp 22881 2981 23187
intro 23188
gen 23189
mp 22841 22864 23190
intro 23191
dne 23192
intro 23193
intro 23194
intro 23195
gen 23196
gen 23197
gen 23198
gen 23199
mp 567 22830 23200
intro 23201
mp 475 2981 2981
intro 23203
intro 23204
mp 483 2981 23205
intro 23206
dne 23207
mp 475 2981 23208
mp 481 2981 2981
intro 23210
intro 23211
mp 483 2981 23212
intro 23213
dne 23214
+ 527 17
= 23216 14684
imp 23217 89
all 23218
imp 23219 89
= 22141 17
imp 23221 89
all 23222
+ 14702 127
= 2173 23224
imp 23225 89
all 23226
imp 23227 89
* 8 3072
+ 23229 112
= 23216 23230
spec 23226 8 2981
* 18 14697
+ 23233 127
= 15739 23234
* 5 3072
+ 23236 112
subst 13011 527 23237 2981 13120
* 17 14697
+ 23239 127
+ 23240 1
= 23241 23234
* 14697 5
= 1 23243
refl 22141
law 23245
subst 23244 22141 17 2981 23246
subst 6581 17 22141 23247 6583
+ 23240 23243
= 23249 1
* 1 11165
+ 8067 112
+ 11166 23252
+ 5 23253
+ 11694 23254
+ 23251 23255
+ 1 23256
= 1 23234
= 23234 1
+ 11166 8067
+ 5 23260
+ 11694 23261
+ 23251 23262
+ 1 23263
+ 23264 112
+ 11186 8069
+ 17 23266
+ 9081 23267
+ 12402 23268
+ 5 23269
+ 23270 127
= 23271 1
+ 23263 112
+ 1 23273
+ 23269 127
+ 5 23275
= 23276 8
= 23275 1
+ 23262 112
+ 23251 23279
+ 23268 127
+ 12402 23281
+ 12402 1
= 23282 23283
= 23281 1
+ 23261 112
+ 11694 23286
+ 23267 127
+ 9081 23288
+ 9081 1
= 23289 23290
= 23288 1
+ 23260 112
+ 5 23293
+ 23266 127
+ 17 23295
= 23296 25
+ 23266 1
+ 8069 1
+ 11186 23299
= 23298 23300
+ 11323 5
+ 23302 1
+ 11323 8
= 23303 23304
all 23305
spec 23 11166 2981
spec 23306 8067 23307
spec 23301 112 23308
refl 23294
law 23310
subst 23297 23293 23253 23309 23311
+ 23267 1
+ 17 23298
= 23313 23314
spec 15756 23260 15757
spec 23315 112 23316
subst 23292 23294 23254 23312 23317
refl 23287
law 23319
subst 23291 23286 23254 23318 23320
+ 23268 1
+ 9081 23313
= 23322 23323
+ 9083 5
+ 23325 1
+ 9083 8
= 23326 23327
all 23328
spec 23 11694 2981
spec 23329 23261 23330
spec 23324 112 23331
subst 23285 23287 23255 23321 23332
refl 23280
law 23334
subst 23284 23279 23255 23333 23335
+ 23269 1
+ 12402 23322
= 23337 23338
+ 12408 5
+ 23340 1
+ 12408 8
= 23341 23342
all 23343
spec 23 23251 2981
spec 23344 23262 23345
spec 23339 112 23346
subst 23278 23280 23256 23336 23347
refl 23274
law 23349
subst 23277 23273 23256 23348 23350
+ 23270 1
+ 5 23337
= 23352 23353
spec 23 1 2981
spec 22 23263 23355
spec 23354 112 23356
subst 23272 23274 23257 23351 23357
= 23234 4765
= 23233 1
+ 11165 379
+ 51 23361
* 13 23362
+ 11157 527
+ 51 23364
* 4147 23365
= 23366 1
+ 23251 11694
+ 1 23368
+ 23369 23261
+ 12402 9081
+ 5 23371
+ 23372 23267
= 23373 1
+ 23368 23261
+ 1 23375
+ 23371 23267
+ 5 23377
= 23378 8
+ 23371 1
+ 12402 23290
= 23380 23381
spec 23344 11694 23345
spec 23382 23261 23383
refl 23376
law 23385
subst 23379 23375 23263 23384 23386
+ 23372 1
+ 5 23380
= 23388 23389
spec 22 23368 23355
spec 23390 23261 23391
subst 23374 23376 23264 23387 23392
* 1 23362
* 5 23362
+ 23394 23395
* 5 23365
* 17 23365
+ 23397 23398
= 23399 1
+ 23369 23395
+ 23372 23398
= 23402 23388
= 23398 1
* 5 23361
+ 7881 23405
* 17 51
* 17 23364
+ 23407 23408
= 23409 1
+ 5 23405
+ 17 23408
= 23412 25
+ 11157 1
* 17 23414
+ 11186 70
= 23415 23416
spec 12350 11165 12351
spec 23417 379 23418
refl 23411
law 23420
subst 23413 23405 23260 23419 23421
+ 1 23408
= 23409 23423
spec 53 5 2981
refl 23406
law 23426
subst 23424 7881 5 23425 23427
subst 23410 23411 23261 23422 23428
* 17 231
+ 23407 70
= 23430 23431
spec 12350 51 12351
spec 23432 23361 23433
subst 23404 23406 23261 23429 23434
refl 23401
law 23436
subst 23403 23395 23261 23435 23437
+ 1 23398
= 23399 23439
= 23397 1
* 1 23361
+ 52 23442
* 5 23364
+ 7881 23444
= 23445 1
+ 1 23442
+ 5 23444
= 23448 8
* 5 23414
+ 12402 59
= 23450 23451
spec 74 1 2981
spec 73 11165 23453
spec 23452 379 23454
refl 23447
law 23456
subst 23449 23442 23368 23455 23457
+ 1 23444
= 23445 23459
refl 23443
law 23461
subst 23460 52 1 7884 23462
subst 23446 23447 23369 23458 23463
* 5 231
+ 7881 59
= 23465 23466
spec 73 51 23453
spec 23467 23361 23468
subst 23441 23443 23369 23464 23469
refl 23396
law 23471
subst 23440 23394 23369 23470 23472
subst 23400 23401 23370 23438 23473
* 4147 1
+ 59 70
= 23475 23476
spec 80 1 2981
spec 79 5 23478
spec 23477 23362 23479
subst 23367 23396 23370 23474 23480
subst 23367 23370 23264 23393 23481
* 13 3072
* 4147 14697
= 23484 23475
= 14697 1
+ 23361 51
+ 23364 51
= 23488 1
+ 11165 4797
+ 11157 231
+ 51 23414
= 23491 23492
+ 11188 8
+ 11188 1
+ 5 23495
= 23494 23496
all 23497
spec 34 11165 2981
spec 23498 51 23499
spec 23493 379 23500
+ 11165 4808
+ 11157 4810
= 23503 23414
refl 23502
law 23505
subst 23504 4808 4797 4815 23506
+ 23364 1
+ 11157 1866
= 23508 23509
+ 11188 5
+ 23511 1
= 23512 23494
all 23513
spec 23 11165 2981
spec 23514 379 23515
spec 23510 51 23516
subst 23489 23502 23490 23507 23517
subst 23489 23490 23362 23501 23518
s 23361
= 1 23488
+ 23361 0
s 23522
+ 23364 0
s 23524
= 23525 193
add0 23361
law 23527
refl 23523
law 23529
subst 23526 23522 23361 23528 23530
addS 23361 0
law 23532
subst 23489 23523 23520 23531 23533
refl 23487
law 23535
subst 23521 23487 23520 23534 23536
= 14697 193
= 14696 1
* 4749 379
* 4797 527
= 23541 1
+ 379 11165
spec 4813 11165 4814
+ 3266 11165
+ 3441 11157
+ 1 11157
= 23546 23547
spec 56 379 2981
refl 23545
law 23550
subst 23548 3266 379 23549 23551
= 12357 12359
spec 10582 127 10583
spec 23553 379 23554
subst 23542 23545 23543 23552 23555
subst 23542 23543 23361 23544 23556
= 14696 8060
= 578 1
spec 12810 51 12811
= 1 4808
= 10327 193
add0 127
law 23563
refl 4775
law 23565
subst 23562 4774 127 23564 23566
addS 127 0
law 23568
subst 15035 4775 576 23567 23569
refl 4769
law 23571
subst 23561 4769 576 23570 23572
subst 23559 4769 4749 23560 23573
refl 3071
law 23575
subst 23558 576 4749 23574 23576
subst 23539 23540 23361 23557 23577
refl 3072
law 23579
subst 23538 3071 23361 23578 23580
subst 23486 23520 23487 23537 23581
subst 23486 23487 23362 23519 23582
refl 23483
law 23584
subst 23485 3072 23362 23583 23585
= 23233 14702
refl 23229
law 23588
subst 23587 8 13 4696 23589
subst 23360 23483 23363 23586 23590
subst 23360 23363 23264 23482 23591
refl 23230
law 23593
subst 23359 23229 23264 23592 23594
subst 23259 23265 23257 23358 23595
subst 23258 23230 23257 23596 23594
+ 23254 23369
+ 8069 127
+ 11186 23599
+ 17 23600
+ 23601 23372
= 23602 1
+ 11694 23253
+ 23251 23604
+ 1 23605
+ 5 23606
+ 9081 23600
+ 12402 23608
+ 5 23609
+ 17 23610
= 23611 1
+ 5 23605
+ 1 23613
+ 17 23609
+ 5 23615
= 23616 8
= 23615 1
+ 5 23604
+ 23251 23619
+ 17 23608
+ 12402 23621
= 23622 23283
+ 17 23290
+ 9081 25
= 23624 23625
spec 15734 11694 15735
spec 23626 23253 23627
refl 23620
law 23629
subst 23623 23619 23255 23628 23630
+ 17 23283
+ 12402 25
= 23632 23633
spec 15734 23251 15735
spec 23634 23604 23635
subst 23618 23620 23256 23631 23636
refl 23614
law 23638
subst 23617 23613 23256 23637 23639
spec 15734 1 15735
spec 32 23605 23641
subst 23612 23614 23257 23640 23642
+ 23253 23369
+ 5 23644
+ 23600 23372
+ 17 23646
= 23647 25
= 23646 1
+ 11694 23252
+ 23251 23650
+ 1 23651
+ 11166 23652
+ 9081 23599
+ 12402 23654
+ 5 23655
+ 11186 23656
= 23657 1
+ 11166 23651
+ 1 23659
+ 11186 23655
+ 5 23661
= 23662 8
= 23661 1
+ 11166 23650
+ 23251 23665
+ 11186 23654
+ 12402 23667
= 23668 23283
+ 11186 23290
+ 11186 1
+ 9081 23671
= 23670 23672
+ 11323 1
+ 5 23674
= 23304 23675
all 23676
spec 34 11166 2981
spec 23677 11694 23678
spec 23673 23252 23679
refl 23666
law 23681
subst 23669 23665 23604 23680 23682
+ 11186 23283
+ 12402 23671
= 23684 23685
spec 23677 23251 23678
spec 23686 23650 23687
subst 23664 23666 23605 23683 23688
refl 23660
law 23690
subst 23663 23659 23605 23689 23691
+ 11186 8
+ 5 23671
= 23693 23694
spec 23677 1 23678
spec 23695 23651 23696
subst 23658 23660 23606 23692 23697
+ 23252 23369
+ 11166 23699
+ 23599 23372
+ 11186 23701
= 23702 23671
= 23701 1
+ 11694 112
+ 23251 23705
+ 1 23706
+ 8067 23707
+ 9081 127
+ 12402 23709
+ 5 23710
+ 8069 23711
= 23712 1
+ 8067 23706
+ 1 23714
+ 8069 23710
+ 5 23716
= 23717 8
= 23716 1
+ 8067 23705
+ 23251 23720
+ 8069 23709
+ 12402 23722
= 23723 23283
+ 8069 23290
+ 9081 23299
= 23725 23726
+ 10611 8
+ 5 10627
= 23728 23729
all 23730
spec 34 8067 2981
spec 23731 11694 23732
spec 23727 112 23733
refl 23721
law 23735
subst 23724 23720 23650 23734 23736
+ 8069 23283
+ 12402 23299
= 23738 23739
spec 23731 23251 23732
spec 23740 23705 23741
subst 23719 23721 23651 23737 23742
refl 23715
law 23744
subst 23718 23714 23651 23743 23745
+ 8069 8
+ 5 23299
= 23747 23748
spec 23731 1 23732
spec 23749 23706 23750
subst 23713 23715 23652 23746 23751
+ 112 23369
+ 8067 23753
+ 127 23372
+ 8069 23755
= 23756 23299
= 23755 1
+ 112 23368
+ 1 23759
+ 127 23371
+ 5 23761
= 23762 8
= 23761 1
+ 112 11694
+ 23251 23765
+ 127 9081
+ 12402 23767
= 23768 23283
spec 4766 11694 4767
refl 23766
law 23771
subst 23769 23765 23705 23770 23772
+ 127 23283
+ 12402 128
= 23774 23775
spec 4804 23251 4805
spec 23776 11694 23777
subst 23764 23766 23706 23773 23778
refl 23760
law 23780
subst 23763 23759 23706 23779 23781
+ 5 128
= 10655 23783
spec 4804 1 4805
spec 23784 23368 23785
subst 23758 23760 23707 23782 23786
refl 23754
law 23788
subst 23757 23753 23707 23787 23789
+ 23599 1
+ 8069 128
= 23791 23792
+ 10611 5
+ 23794 1
= 23795 23728
all 23796
spec 23 8067 2981
spec 23797 112 23798
spec 23793 23369 23799
subst 23704 23754 23708 23790 23800
subst 23704 23708 23652 23752 23801
refl 23700
law 23803
subst 23703 23699 23652 23802 23804
+ 23600 1
+ 11186 23791
= 23806 23807
spec 23306 23252 23307
spec 23808 23369 23809
subst 23649 23700 23653 23805 23810
subst 23649 23653 23606 23698 23811
refl 23645
law 23813
subst 23648 23644 23606 23812 23814
+ 23601 1
+ 17 23806
= 23816 23817
spec 15756 23253 15757
spec 23818 23369 23819
subst 23603 23645 23607 23815 23820
subst 23603 23607 23257 23643 23821
+ 23254 22141
+ 23601 23243
= 23824 23816
= 23243 1
* 23362 1
* 23365 5
= 23828 1
* 23361 1
+ 55 23830
* 23364 5
+ 732 23832
= 23833 1
+ 1 23830
+ 5 23832
= 23836 8
= 23832 1
* 11165 1
+ 23839 11702
* 11157 5
+ 23841 9089
= 23842 1
+ 23251 11702
+ 12402 9089
= 23845 23283
refl 23844
law 23847
subst 23846 11702 11694 11707 23848
= 23842 12366
= 23841 1
* 127 11694
* 379 9081
= 23853 1
* 11743 379
* 8067 1
* 5 11702
= 23856 23857
spec 85 127 11699
spec 23858 379 23859
* 11665 379
* 8080 527
= 23862 8060
= 11702 11694
spec 66 127 2981
spec 23864 1 23865
refl 23861
law 23867
subst 23863 11665 11743 23866 23868
= 1 23862
spec 12081 1 12082
spec 11649 379 23871
subst 23870 23861 23852 23872 23868
subst 23854 23861 23855 23869 23873
subst 23854 23855 23251 23860 23874
* 127 11702
* 379 9089
= 23877 11702
refl 23876
law 23879
subst 23878 11702 11694 11707 23880
spec 12575 1 12576
subst 23851 23876 23852 23881 23882
subst 23851 23852 23251 23875 23883
refl 23840
law 23885
subst 23850 23839 23251 23884 23886
subst 23843 23844 23368 23849 23887
* 23364 1
+ 12573 8033
= 23889 23890
* 23511 1
+ 12599 59
= 23892 23893
all 23894
spec 80 11165 2981
spec 23895 379 23896
spec 23891 1 23897
subst 23838 23840 23368 23888 23898
refl 23835
law 23900
subst 23837 23830 23368 23899 23901
+ 1 23832
= 23833 23903
refl 23831
law 23905
subst 23904 55 1 12368 23906
subst 23834 23835 23369 23902 23907
* 23365 1
+ 55 23889
= 23909 23910
spec 10582 23361 10583
spec 23911 1 23912
subst 23829 23831 23369 23908 23913
= 23243 64
subst 23915 3072 23362 23583 23246
subst 23826 23827 23369 23914 23916
refl 23823
law 23918
subst 23825 22141 23369 23917 23919
+ 1 23243
= 23249 23921
= 23240 1
= 23240 4765
= 23239 1
= 23239 70
refl 23236
law 23927
subst 23926 3072 23362 23583 23928
subst 23925 23395 23261 23435 23929
refl 23237
law 23931
subst 23924 23236 23261 23930 23932
subst 23923 23286 23254 23318 23933
+ 23237 22141
refl 23935
law 23936
subst 23922 23237 23254 23934 23937
subst 23250 23823 23598 23920 23938
subst 23250 23598 23257 23822 23939
subst 23250 23257 23230 23597 23940
subst 23242 22141 17 23248 23941
subst 23235 23237 527 23238 23942
mp 23231 23232 23943
intro 23944
mp 23228 2981 23945
intro 23946
gen 23947
mp 23223 2981 23948
intro 23949
dne 23950
mp 23220 2981 23951
intro 23952
gen 23953
mp 480 23215 23954
intro 23955
dne 23956
mp 494 23209 23957
intro 23958
intro 23959
intro 23960
gen 23961
gen 23962
gen 23963
gen 23964
gen 23965
mp 504 23202 23966
intro 23967
+ 13004 17
* 681 23969
+ 112 23970
= 23971 1
* 1 8052
* 112 112
* 17 23974
* 1 23975
+ 17 8052
+ 5 23977
+ 23976 23978
+ 23973 23979
+ 11153 23980
+ 64 23981
* 5 23969
+ 23983 112
* 23984 576
+ 23985 17
= 1 23986
= 23986 1
+ 23976 23977
+ 23973 23989
+ 11153 23990
+ 64 23991
+ 23992 5
* 112 127
* 5 23994
* 127 127
* 112 23996
* 5 23997
+ 112 23994
+ 23998 23999
+ 23995 24000
+ 11199 24001
+ 8050 24002
+ 24003 17
= 24004 1
+ 23991 5
+ 64 24006
+ 24002 17
+ 8050 24008
= 24009 11918
= 24008 1
+ 23990 5
+ 11153 24012
+ 24001 17
+ 11199 24014
= 24015 11228
= 24014 1
+ 23989 5
+ 23973 24018
+ 24000 17
+ 23995 24020
+ 23995 1
= 24021 24022
= 24020 1
+ 23977 5
+ 23976 24025
+ 23999 17
+ 23998 24027
+ 23998 1
= 24028 24029
= 24027 1
+ 5 8052
+ 17 24032
+ 112 25
= 24034 15753
all 23784
spec 34 17 2981
spec 24036 5 24037
spec 24035 8052 24038
+ 17 11896
+ 23994 17
+ 112 24041
= 24042 113
+ 23994 1
+ 1 23994
= 24044 24045
spec 15 8052 2981
spec 24046 5 24047
refl 24040
law 24049
subst 24043 11896 24032 24048 24050
+ 23999 1
+ 112 24044
= 24052 24053
spec 10657 8052 10658
spec 24054 5 24055
subst 24031 24040 24033 24051 24056
subst 24031 24033 23978 24039 24057
refl 24026
law 24059
subst 24030 24025 23978 24058 24060
+ 24000 1
+ 23998 24052
= 24062 24063
* 379 379
* 127 24065
* 17 24066
+ 24067 5
+ 24068 1
+ 24067 8
= 24069 24070
all 24071
spec 23 23976 2981
spec 24072 23977 24073
spec 24064 5 24074
subst 24024 24026 23979 24061 24075
refl 24019
law 24077
subst 24023 24018 23979 24076 24078
+ 24001 1
+ 23995 24062
= 24080 24081
* 17 11165
+ 24083 5
+ 24084 1
+ 24083 8
= 24085 24086
all 24087
spec 23 23973 2981
spec 24088 23989 24089
spec 24082 5 24090
subst 24017 24019 23980 24079 24091
refl 24013
law 24093
subst 24016 24012 23980 24092 24094
+ 24002 1
+ 11199 24080
= 24096 24097
spec 11604 23990 11605
spec 24098 5 24099
subst 24011 24013 23981 24095 24100
refl 24007
law 24102
subst 24010 24006 23981 24101 24103
+ 24003 1
+ 8050 24096
= 24105 24106
spec 12830 23991 12831
spec 24107 5 24108
subst 24005 24007 23982 24104 24109
= 23986 42
= 23985 1
+ 23973 17
+ 64 24113
* 24114 4747
+ 23995 112
+ 8050 24116
* 24117 4749
= 24118 1
+ 64 11153
+ 24120 23990
+ 8050 11199
+ 24122 1
+ 8050 11228
= 24123 24124
spec 12830 11153 12831
spec 24125 23990 24126
* 64 4747
* 24113 4747
+ 24128 24129
* 8050 4749
* 24116 4749
+ 24131 24132
= 24133 1
+ 24120 24129
+ 24122 24132
= 24136 24123
= 24132 1
+ 23973 23976
+ 24139 23977
+ 23995 23998
+ 24141 1
+ 23995 24029
= 24142 24143
spec 24088 23976 24089
spec 24144 23977 24145
* 23973 4747
* 17 4747
+ 24147 24148
* 23995 4749
* 112 4749
+ 24150 24151
= 24152 1
+ 24139 24148
+ 24141 24151
= 24155 24142
= 24151 1
+ 23407 8052
* 112 51
+ 24159 23994
= 24160 24045
spec 53 17 2981
refl 24158
law 24163
subst 24161 23407 17 24162 24164
* 112 231
+ 24159 253
= 24166 24167
* 127 8
* 127 5
+ 24170 11665
= 24169 24171
all 24172
spec 74 17 2981
spec 24173 51 24174
spec 24168 112 24175
subst 24157 24158 23977 24165 24176
refl 24154
law 24178
subst 24156 24148 23977 24177 24179
+ 1 24151
= 24152 24181
= 24150 1
* 23973 51
* 23973 112
+ 24184 24185
* 23995 51
* 23995 127
+ 24187 24188
= 24189 1
+ 23973 24185
+ 23995 24188
= 24192 24022
= 24188 1
* 8052 112
* 1 24195
* 23994 127
* 5 24197
= 24198 59
* 23994 1
* 112 11665
= 24200 24201
* 24170 1
* 127 59
= 24203 24204
all 24205
spec 86 17 2981
spec 24206 112 24207
spec 24202 112 24208
refl 24196
law 24210
subst 24199 24195 23975 24209 24211
* 23995 1
* 5 24200
= 24213 24214
spec 85 8052 11699
spec 24215 112 24216
subst 24194 24196 23976 24212 24217
refl 24191
law 24219
subst 24193 24185 23976 24218 24220
+ 1 24188
= 24189 24222
spec 53 23973 2981
refl 24186
law 24225
subst 24223 24184 23973 24224 24226
subst 24190 24191 24139 24221 24227
* 23995 231
+ 24187 24213
= 24229 24230
* 24083 8
* 24083 5
* 24083 1
+ 24233 24234
= 24232 24235
all 24236
spec 74 23973 2981
spec 24237 51 24238
spec 24231 112 24239
subst 24183 24186 24139 24228 24240
refl 24149
law 24242
subst 24182 24147 24139 24241 24243
subst 24153 24154 24140 24180 24244
* 24116 1
+ 24213 253
= 24246 24247
* 24084 1
+ 24234 59
= 24249 24250
all 24251
spec 80 23973 2981
spec 24252 17 24253
spec 24248 4747 24254
subst 24138 24149 24140 24245 24255
subst 24138 24140 23990 24146 24256
refl 24135
law 24258
subst 24137 24129 23990 24257 24259
+ 1 24132
= 24133 24261
= 24131 1
* 64 51
+ 24264 11843
* 8050 51
+ 24266 11846
= 24267 1
+ 64 11843
+ 8050 11846
= 24270 11918
refl 24269
law 24272
subst 24271 11843 11153 11888 24273
+ 1 11846
= 24267 24275
spec 53 64 2981
refl 24265
law 24278
subst 24276 24264 64 24277 24279
subst 24268 24269 24120 24274 24280
* 8050 231
+ 24266 11884
= 24282 24283
spec 12790 51 12791
spec 24284 112 24285
subst 24263 24265 24120 24281 24286
refl 24130
law 24288
subst 24262 24128 24120 24287 24289
subst 24134 24135 24121 24260 24290
* 24117 1
+ 11884 24246
= 24292 24293
spec 11900 24113 11901
spec 24294 4747 24295
subst 24119 24130 24121 24291 24296
subst 24119 24121 23992 24127 24297
* 24114 298
* 24117 576
= 24300 24292
refl 24299
law 24302
subst 24301 298 4747 4788 24303
* 1 576
= 23985 24305
= 23984 1
+ 64 23973
+ 24308 17
+ 8050 23995
+ 24310 1
+ 8050 24022
= 24311 24312
spec 12830 23973 12831
spec 24313 17 24314
= 23984 15739
= 23983 1
* 1 24032
* 5 25
+ 8050 59
= 24319 24320
spec 73 5 23453
spec 24321 8052 24322
= 23983 59
= 23969 1
= 23969 42
= 11665 11743
spec 66 112 2981
spec 24327 17 24328
refl 460
law 24330
subst 24326 363 8052 24329 24331
subst 24325 11896 24032 24048 24332
refl 463
law 24334
subst 24324 460 24032 24333 24335
subst 24317 24318 24308 24323 24336
refl 464
law 24338
subst 24316 463 24308 24337 24339
subst 24307 24309 24114 24315 24340
refl 465
law 24342
subst 24306 464 24114 24341 24343
subst 24112 24299 24115 24304 24344
subst 24112 24115 23992 24298 24345
refl 466
law 24347
subst 24111 465 23992 24346 24348
subst 23988 23993 23982 24110 24349
subst 23987 466 23982 24350 24348
+ 23976 24032
+ 23973 24352
+ 11153 24353
+ 64 24354
+ 17 24355
+ 17 23994
+ 23998 24357
+ 23995 24358
+ 11199 24359
+ 8050 24360
+ 112 24361
= 24362 1
+ 17 24354
+ 64 24364
+ 112 24360
+ 8050 24366
= 24367 11918
= 24366 1
+ 17 24353
+ 11153 24370
+ 112 24359
+ 11199 24372
= 24373 11228
= 24372 1
+ 17 24352
+ 23973 24376
+ 112 24358
+ 23995 24378
= 24379 24022
= 24378 1
+ 23976 24033
+ 112 24357
+ 23998 24383
= 24384 24029
refl 24382
law 24386
subst 24385 24033 23978 24039 24387
+ 112 24029
+ 23998 113
= 24389 24390
spec 24036 23976 24037
spec 24391 24032 24392
subst 24381 24382 23979 24388 24393
refl 24377
law 24395
subst 24380 24376 23979 24394 24396
+ 112 24022
+ 23995 113
= 24398 24399
spec 24036 23973 24037
spec 24400 24352 24401
subst 24375 24377 23980 24397 24402
refl 24371
law 24404
subst 24374 24370 23980 24403 24405
+ 112 11228
+ 11199 113
= 24407 24408
spec 24036 11153 24037
spec 24409 24353 24410
subst 24369 24371 23981 24406 24411
refl 24365
law 24413
subst 24368 24364 23981 24412 24414
+ 112 11918
+ 8050 113
= 24416 24417
spec 24036 64 24037
spec 24418 24354 24419
subst 24363 24365 23982 24415 24420
= 23971 113
= 23970 1
+ 1 8084
+ 51 24424
* 24425 24032
+ 5 11163
+ 51 24427
* 24428 24357
= 24429 1
+ 11153 24139
+ 64 24431
+ 24032 24432
+ 11199 24141
+ 8050 24434
+ 24357 24435
= 24436 1
+ 23976 8052
+ 23973 24438
+ 11153 24439
+ 64 24440
+ 5 24441
+ 23998 23994
+ 23995 24443
+ 11199 24444
+ 8050 24445
+ 17 24446
= 24447 1
+ 5 24440
+ 64 24449
+ 17 24445
+ 8050 24451
= 24452 11918
= 24451 1
+ 5 24439
+ 11153 24455
+ 17 24444
+ 11199 24457
= 24458 11228
= 24457 1
+ 5 24438
+ 23973 24461
+ 17 24443
+ 23995 24463
= 24464 24022
+ 17 24029
+ 23998 25
= 24466 24467
spec 15734 23976 15735
spec 24468 8052 24469
refl 24462
law 24471
subst 24465 24461 24352 24470 24472
+ 17 24022
+ 23995 25
= 24474 24475
spec 15734 23973 15735
spec 24476 24438 24477
subst 24460 24462 24353 24473 24478
refl 24456
law 24480
subst 24459 24455 24353 24479 24481
+ 17 11228
+ 11199 25
= 24483 24484
spec 15734 11153 15735
spec 24485 24439 24486
subst 24454 24456 24354 24482 24487
refl 24450
law 24489
subst 24453 24449 24354 24488 24490
+ 17 11918
+ 8050 25
= 24492 24493
spec 15734 64 15735
spec 24494 24440 24495
subst 24448 24450 24355 24491 24496
+ 8052 24432
+ 5 24498
+ 23994 24435
+ 17 24500
= 24501 25
= 24500 1
+ 8052 24431
+ 64 24504
+ 23994 24434
+ 8050 24506
= 24507 11918
= 24506 1
+ 8052 24139
+ 11153 24510
+ 23994 24141
+ 11199 24512
= 24513 11228
= 24512 1
+ 8052 23976
+ 23973 24516
+ 23994 23998
+ 23995 24518
= 24519 24022
spec 24046 23976 24047
refl 24517
law 24522
subst 24520 24516 24438 24521 24523
+ 23994 24022
+ 23995 24044
= 24525 24526
+ 11165 8
+ 11165 1
+ 5 24529
= 24528 24530
all 24531
spec 34 8052 2981
spec 24532 23973 24533
spec 24527 23976 24534
subst 24515 24517 24439 24524 24535
refl 24511
law 24537
subst 24514 24510 24439 24536 24538
+ 23994 11228
+ 11199 24044
= 24540 24541
spec 24532 11153 24533
spec 24542 24139 24543
subst 24509 24511 24440 24539 24544
refl 24505
law 24546
subst 24508 24504 24440 24545 24547
+ 23994 11918
+ 8050 24044
= 24549 24550
spec 24532 64 24533
spec 24551 24431 24552
subst 24503 24505 24441 24548 24553
refl 24499
law 24555
subst 24502 24498 24441 24554 24556
+ 24357 1
+ 17 24044
= 24558 24559
spec 15756 8052 15757
spec 24560 24432 24561
subst 24437 24499 24442 24557 24562
subst 24437 24442 24355 24497 24563
* 51 24032
* 24424 24032
+ 24565 24566
* 51 24357
* 24427 24357
+ 24568 24569
= 24570 1
+ 24032 24566
+ 24357 24569
= 24573 24558
= 24569 1
+ 11153 23976
+ 24308 24576
+ 11199 23998
+ 24310 24578
= 24579 1
+ 23973 24576
+ 64 24581
+ 23995 24578
+ 8050 24583
= 24584 11918
+ 23995 11228
+ 11199 24022
= 24586 24587
+ 24083 1
+ 5 24589
= 24086 24590
all 24591
spec 34 23973 2981
spec 24592 11153 24593
spec 24588 23976 24594
refl 24582
law 24596
subst 24585 24581 24431 24595 24597
spec 24313 24576 24314
subst 24580 24582 24432 24598 24599
* 8084 24032
+ 24318 24601
* 5 24357
* 11163 24357
+ 24603 24604
= 24605 1
+ 24308 24601
+ 24310 24604
= 24608 24311
= 24604 1
* 8084 5
* 8084 8052
+ 24611 24612
* 11163 17
* 11163 23994
+ 24614 24615
= 24616 1
+ 11153 24612
+ 11199 24615
= 24619 11228
= 24615 1
* 112 8052
* 1 24622
* 127 23994
* 5 24624
= 24625 59
= 24624 1
* 363 112
* 13004 127
= 24629 11743
refl 24628
law 24631
subst 24630 363 8052 24329 24632
= 1 24629
* 13004 1
* 127 253
= 24635 24636
spec 11650 17 11651
spec 24637 112 24638
subst 24634 24628 24622 24639 24632
subst 24627 24628 24195 24633 24640
subst 24627 24195 23975 24209 24641
refl 24623
law 24643
subst 24626 24622 23975 24642 24644
* 11163 1
* 5 11665
= 24646 24647
spec 85 112 11699
spec 24648 8052 24649
subst 24621 24623 23976 24645 24650
refl 24618
law 24652
subst 24620 24612 23976 24651 24653
+ 1 24615
= 24616 24655
= 24614 1
* 1 148
* 5 146
= 24659 59
spec 24327 5 24328
refl 24658
law 24662
subst 24660 148 11152 24661 24663
spec 24648 5 24649
subst 24657 24658 11153 24664 24665
refl 24613
law 24667
subst 24656 24611 11153 24666 24668
subst 24617 24618 24576 24654 24669
* 11163 25
+ 24614 24646
= 24671 24672
* 8045 8
* 8045 5
* 8045 1
+ 24675 24676
= 24674 24677
all 24678
spec 74 8084 2981
spec 24679 5 24680
spec 24673 8052 24681
subst 24610 24613 24576 24670 24682
refl 24607
law 24684
subst 24609 24601 24576 24683 24685
+ 1 24604
= 24605 24687
refl 24602
law 24689
subst 24688 24318 24308 24323 24690
subst 24606 24607 24577 24686 24691
* 24427 1
+ 59 24646
= 24693 24694
spec 79 8084 23478
spec 24695 24032 24696
subst 24575 24602 24577 24692 24697
subst 24575 24577 24432 24600 24698
refl 24572
law 24700
subst 24574 24566 24432 24699 24701
+ 1 24569
= 24570 24703
= 24568 1
* 51 8052
+ 732 24706
* 51 23994
+ 10518 24708
= 24709 1
+ 5 24706
+ 17 24708
= 24712 25
spec 56 8052 2981
refl 24711
law 24715
subst 24713 24706 8052 24714 24716
+ 1 24708
= 24709 24718
refl 24707
law 24720
subst 24719 732 5 11987 24721
subst 24710 24711 24032 24717 24722
* 51 25
+ 10518 55
= 24724 24725
spec 11820 5 11821
spec 24726 8052 24727
subst 24705 24707 24032 24723 24728
refl 24567
law 24730
subst 24704 24565 24032 24729 24731
subst 24571 24572 24433 24702 24732
* 24428 1
+ 55 24693
= 24734 24735
spec 10582 24424 10583
spec 24736 24032 24737
subst 24430 24567 24433 24733 24738
subst 24430 24433 24355 24564 24739
* 24425 460
* 24428 23969
= 24742 24734
refl 24741
law 24744
subst 24743 460 24032 24333 24745
* 1 23969
= 23970 24747
= 681 1
+ 24424 51
+ 24427 51
= 24751 1
+ 51 8084
+ 1 24753
+ 5 231
= 24755 4755
spec 34 1 2981
spec 33 51 24757
spec 24756 8084 24758
+ 8084 51
+ 1 24760
+ 11163 51
+ 5 24762
= 24763 8
+ 11163 1
+ 1 11163
= 24765 24766
spec 15 8084 2981
spec 24767 51 24768
refl 24761
law 24770
subst 24764 24760 24753 24769 24771
+ 24427 1
+ 5 24765
= 24773 24774
spec 22 8084 23355
spec 24775 51 24776
subst 24752 24761 24754 24772 24777
subst 24752 24754 24425 24759 24778
s 24424
= 1 24751
+ 24424 0
s 24782
+ 24427 0
s 24784
= 24785 193
add0 24424
law 24787
refl 24783
law 24789
subst 24786 24782 24424 24788 24790
addS 24424 0
law 24792
subst 24752 24783 24780 24791 24793
refl 24750
law 24795
subst 24781 24750 24780 24794 24796
= 681 193
= 583 1
* 4747 1
* 4749 5
= 24801 1
+ 55 253
+ 732 24170
= 24804 1
+ 1 253
+ 5 24170
= 24807 8
spec 24327 1 24328
refl 24806
law 24810
subst 24808 253 8084 24809 24811
+ 1 24170
= 24804 24813
refl 24803
law 24815
subst 24814 55 1 12368 24816
subst 24805 24806 24424 24812 24817
* 4749 1
+ 55 11665
= 24819 24820
spec 10582 112 10583
spec 24821 1 24822
subst 24802 24803 24424 24818 24823
= 583 64
refl 303
law 24826
subst 24825 298 4747 4788 24827
subst 24799 24800 24424 24824 24828
refl 459
law 24830
subst 24798 303 24424 24829 24831
subst 24749 24780 24750 24797 24832
subst 24749 24750 24425 24779 24833
refl 461
law 24835
subst 24748 459 24425 24834 24836
subst 24423 24741 24426 24746 24837
subst 24423 24426 24355 24740 24838
refl 462
law 24840
subst 24422 461 24355 24839 24841
subst 23972 24356 23982 24421 24842
subst 23972 23982 466 24351 24843
gen 24844
gen 24845
gen 24846
gen 24847
mp 471 23968 24848
intro 24849
imp 438 22837
all 24851
imp 24852 89
all 24853
imp 24854 89
imp 204 24855
all 24856
spec 24856 1 2981
spec 92 1 2981
mp 92 24858 24859
intro 24860
imp 302 22837
all 24862
imp 24863 89
all 24864
imp 24865 89
imp 394 24866
imp 24856 24867
all 24868
imp 1992 449
all 24870
imp 24871 89
all 24872
imp 24873 89
imp 97 24874
ind 24856
* 6 112
s 24877
* 24878 1
* 318 0
s 24880
= 24879 24881
imp 24882 89
all 24883
imp 24884 89
imp 1992 24885
all 24886
spec 24872 0 2981
spec 181 1 2981
imp 97 186
imp 1066 24890
all 14658
spec 125 193 2981
spec 24892 0 24893
spec 24891 1 24894
mp 1992 24895 2981
mp 97 24896 5602
mp 180 24889 24897
intro 24898
dne 24899
intro 24900
gen 24901
mp 24887 24888 24902
intro 24903
intro 24904
mp 24875 24876 24905
spec 22104 5 22105
mp 102 24907 22107
mp 394 24908 2981
mp 204 2981 24909
* 14697 17
s 24911
= 22847 24912
imp 24913 89
all 24914
imp 24915 89
imp 3563 24916
all 24917
imp 24918 89
all 24919
imp 24920 89
* 399 5
= 24922 23028
imp 24923 89
all 24924
imp 24925 89
imp 24926 89
all 24927
* 529 5
= 24929 23039
imp 24930 89
all 24931
imp 24932 89
imp 24933 89
all 24934
imp 24935 89
imp 3169 24936
imp 7240 24937
imp 21608 24938
imp 21601 24939
imp 21217 21650
imp 244 24941
all 24942
* 700 5
s 23064
= 24944 24945
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
all 24950
imp 24951 89
imp 394 24952
imp 5727 24953
imp 24943 24954
imp 21646 24955
all 24956
= 231 534
imp 24958 89
all 24959
imp 24960 89
= 59 705
imp 24962 89
all 24963
imp 24964 89
imp 378 24965
imp 244 24966
all 24967
* 848 5
* 3501 1
s 24970
= 24969 24971
imp 24972 89
all 24973
imp 24974 89
imp 24975 89
all 24976
imp 24977 89
imp 394 24978
imp 390 24979
imp 24968 24980
imp 24961 24981
all 24982
all 24983
spec 415 112 2981
spec 24984 17 24985
spec 24957 17 24986
spec 24940 5 24987
mp 374 24988 2981
mp 386 24989 2981
mp 3159 24990 3161
mp 870 24991 2981
= 7 578
imp 24993 89
all 24994
imp 24995 89
* 23138 17
s 24997
= 23170 24998
imp 24999 89
all 25000
imp 25001 89
imp 24996 25002
all 25003
imp 25004 89
all 25005
imp 25006 89
= 7 1116
imp 25008 89
all 25009
imp 25010 89
* 21857 1
* 21888 17
s 25013
= 25012 25014
imp 25015 89
all 25016
imp 25017 89
imp 25011 25018
all 25019
imp 25020 89
all 25021
imp 25022 89
* 127 24998
+ 25024 17
* 23138 25025
s 25026
= 23170 25027
imp 25028 89
all 25029
imp 25030 89
imp 24996 25031
all 25032
* 17 23028
+ 25034 1
spec 25021 25035 2981
* 848 1
= 25037 5
imp 25038 89
all 25039
imp 25040 89
s 23243
* 22895 25042
* 112 25042
+ 25044 5
* 14697 25045
s 25046
= 1 25027
* 23138 1
s 25049
* 127 25050
+ 25051 1
* 23138 25052
s 25053
* 23140 25050
= 25054 25055
* 21888 1
s 25057
* 5 25058
+ 25059 1
* 21888 25060
s 25061
* 21888 5
s 25063
* 25064 25058
= 25062 25065
all 25066
spec 426 14697 2981
spec 25067 112 25068
spec 25056 5 25069
refl 25047
law 25071
subst 25048 25047 25043 25070 25072
imp 6009 89
* 23140 24998
= 23170 25075
imp 25076 89
all 25077
imp 25078 89
* 21888 379
s 25080
= 25037 25081
imp 25082 89
all 25083
imp 25084 89
* 25081 5
= 25037 25086
imp 25087 89
all 25088
imp 25089 89
imp 25085 25090
= 23097 17
imp 25092 89
all 25093
imp 25094 89
= 23097 69
imp 25096 89
all 25097
imp 25098 89
imp 25095 25099
all 25100
* 193 527
s 25102
spec 264 25103 2981
spec 25101 22895 25104
spec 25091 25042 25105
= 7 379
imp 25107 89
all 25108
imp 25109 89
= 25012 25081
imp 25111 89
all 25112
imp 25113 89
imp 23167 25114
spec 25115 1 2981
spec 209 127 22788
spec 267 1 2981
spec 266 127 25118
mp 24996 25119 2981
mp 6575 25117 25120
mp 25074 25121 2981
mp 25110 25116 25122
mp 23174 25106 25123
mp 25079 2981 25124
intro 25125
* 21888 112
s 25127
* 25081 25128
= 25012 25129
imp 25130 89
all 25131
imp 25132 89
subst 3428 1 127 2981 3558
* 1116 705
s 25135
* 25136 1
= 25137 5
imp 25138 89
all 25139
imp 25140 89
* 25042 22895
= 1 25075
* 23140 1
* 1 23140
= 25144 25145
spec 66 22895 2981
spec 25146 25042 25147
refl 25043
law 25149
subst 25143 25043 25142 25148 25150
* 19145 1
= 25152 24998
imp 25153 89
all 25154
imp 25155 89
= 25137 25128
imp 25157 89
all 25158
imp 25159 89
* 25128 5
= 25137 25161
imp 25162 89
all 25163
imp 25164 89
imp 25160 25165
* 888 853
s 25167
* 25168 1
= 25169 17
imp 25170 89
all 25171
imp 25172 89
= 25169 69
imp 25174 89
all 25175
imp 25176 89
imp 25173 25177
all 25178
spec 264 19093 2981
spec 25179 25042 25180
spec 25166 22895 25181
* 19093 17
= 25183 25042
spec 25154 17 2981
mp 25184 25185 2981
intro 25186
mp 25156 25182 25187
subst 25141 25142 25043 25151 25188
subst 25133 127 1 25134 25189
mp 25079 2981 25190
intro 25191
mp 25074 25126 25192
intro 25193
dne 25194
subst 25041 25043 25047 25073 25195
intro 25196
gen 25197
mp 25033 25036 25198
intro 25199
mp 25023 2981 25200
intro 25201
gen 25202
mp 24925 2981 25203
intro 25204
dne 25205
mp 25007 2981 25206
intro 25207
gen 25208
mp 24928 24992 25209
intro 25210
dne 25211
mp 24921 2981 25212
intro 25213
gen 25214
mp 24854 24910 25215
intro 25216
dne 25217
intro 25218
intro 25219
gen 25220
mp 24869 24906 25221
mp 24857 24861 25222
intro 25223
intro 25224
gen 25225
gen 25226
mp 458 24850 25227
intro 25228
s 148
* 17 25230
+ 25231 5
* 112 25232
s 25233
= 25234 1
* 17 17
* 5 25236
* 1 25237
+ 11929 8050
+ 25238 25239
+ 51 25240
s 363
* 25242 25230
= 1 25243
= 25243 1
+ 51 8050
+ 51 11929
* 25246 25247
+ 51 8052
+ 51 11152
* 25249 25250
= 25251 1
+ 25238 8050
+ 25247 25253
* 5 23975
+ 25255 8052
+ 25250 25256
= 25257 1
+ 11929 25253
+ 51 25259
+ 11152 25256
+ 51 25261
= 25262 231
+ 25255 1
+ 11152 25264
+ 11152 1
+ 25255 25266
= 25265 25267
+ 11198 8
+ 11198 1
+ 5 25270
= 25269 25271
all 25272
spec 34 11929 2981
spec 25273 25238 25274
spec 25268 8050 25275
refl 25260
law 25277
subst 25263 25259 25240 25276 25278
+ 25250 1
+ 51 25266
= 25280 25281
spec 4757 11929 4758
spec 25282 25253 25283
subst 25258 25260 25241 25279 25284
* 51 25247
* 8050 25247
+ 25286 25287
* 51 25250
* 8052 25250
+ 25289 25290
= 25291 1
+ 25247 25287
+ 25250 25290
= 25294 25280
= 25290 1
+ 8050 25238
+ 8052 1
+ 1 8052
= 25298 25299
spec 15 8050 2981
spec 25300 25238 25301
* 8050 11929
+ 24266 25303
* 8052 51
* 8052 11152
+ 25305 25306
= 25307 1
+ 8050 25303
+ 8052 25306
= 25310 25298
= 25306 1
* 1 25236
* 5 25313
* 5 23974
* 17 25315
= 25316 1
* 64 25236
spec 11886 25236 11887
* 59 25236
* 69 23974
* 1 23974
= 25321 25322
refl 25320
law 25324
subst 25323 59 64 11932 25325
= 1 25321
spec 84 25236 11937
subst 25327 25320 25314 25328 25325
subst 25317 25320 25318 25326 25329
subst 25317 25318 25238 25319 25330
* 17 11929
* 5 25332
* 112 11152
* 17 25334
= 25335 70
= 25334 1
* 11929 17
* 11152 1
* 5 253
= 25339 25340
spec 85 17 11699
spec 25341 17 25342
* 70 17
* 148 112
= 25345 8084
spec 8107 1 8108
refl 25344
law 25348
subst 25346 70 11929 25347 25349
= 1 25345
spec 24206 1 24207
spec 8075 17 25352
subst 25351 25344 25332 25353 25349
subst 25337 25344 25338 25350 25354
subst 25337 25338 25313 25343 25355
refl 25333
law 25357
subst 25336 25332 25313 25356 25358
spec 8118 11929 8119
subst 25312 25333 25314 25359 25360
subst 25312 25314 25238 25331 25361
refl 25309
law 25363
subst 25311 25303 25238 25362 25364
+ 1 25306
= 25307 25366
spec 53 8050 2981
refl 25304
law 25369
subst 25367 24266 8050 25368 25370
subst 25308 25309 25297 25365 25371
* 8052 231
+ 25305 8116
= 25373 25374
* 23994 8
* 23994 5
+ 25377 24200
= 25376 25378
all 25379
spec 74 8050 2981
spec 25380 51 25381
spec 25375 11929 25382
subst 25296 25304 25297 25372 25383
subst 25296 25297 25253 25302 25384
refl 25293
law 25386
subst 25295 25287 25253 25385 25387
+ 1 25290
= 25291 25389
= 25289 1
* 51 11929
+ 18654 25392
* 51 11152
+ 18654 25394
= 25395 1
+ 51 25392
+ 51 25394
= 25398 231
spec 56 11929 2981
refl 25397
law 25401
subst 25399 25392 11929 25400 25402
+ 1 25394
= 25395 25404
refl 25393
law 25406
subst 25405 18654 51 18732 25407
subst 25396 25397 25247 25403 25408
spec 20763 11929 20764
subst 25391 25393 25247 25409 25410
refl 25288
law 25412
subst 25390 25286 25247 25411 25413
subst 25292 25293 25254 25388 25414
* 25249 1
+ 55 8116
= 25416 25417
spec 10582 8050 10583
spec 25418 25247 25419
subst 25252 25288 25254 25415 25420
subst 25252 25254 25241 25285 25421
* 25246 417
* 25249 25230
= 25424 25416
= 25230 1
+ 11929 51
+ 1 11152
= 25266 25428
spec 15 11929 2981
spec 25429 51 25430
s 11929
+ 11152 51
= 1 25433
= 25433 1
+ 11929 0
s 25436
+ 11152 0
s 25438
= 25439 193
add0 11929
law 25441
refl 25437
law 25443
subst 25440 25436 11929 25442 25444
addS 11929 0
law 25446
subst 25435 25437 25432 25445 25447
refl 25427
law 25449
subst 25434 25427 25432 25448 25450
= 25230 193
refl 417
law 25453
subst 25452 70 11929 25347 25454
subst 25426 25432 25427 25451 25455
subst 25426 25427 25247 25431 25456
refl 25423
law 25458
subst 25425 417 25247 25457 25459
* 1 25230
= 25243 25461
= 25242 1
+ 8050 51
spec 25300 51 25301
s 8050
+ 8052 51
= 1 25467
= 25467 1
+ 8050 0
s 25470
+ 8052 0
s 25472
= 25473 193
add0 8050
law 25475
refl 25471
law 25477
subst 25474 25470 8050 25476 25478
addS 8050 0
law 25480
subst 25469 25471 25466 25479 25481
refl 25464
law 25483
subst 25468 25464 25466 25482 25484
= 25242 193
refl 422
law 25487
subst 25486 69 8050 8109 25488
subst 25463 25466 25464 25485 25489
subst 25463 25464 25246 25465 25490
refl 423
law 25492
subst 25462 422 25246 25491 25493
subst 25245 25423 25248 25460 25494
subst 25245 25248 25241 25422 25495
subst 25244 423 25241 25496 25493
+ 25240 51
+ 11152 8052
+ 25255 25499
+ 25500 51
= 25501 1
+ 51 25239
+ 25238 25503
+ 25255 231
+ 51 25264
= 25505 25506
* 17 23997
+ 25508 8
+ 25508 1
+ 5 25510
= 25509 25511
all 25512
spec 34 25238 2981
spec 25513 51 25514
spec 25507 25239 25515
+ 25239 51
+ 25238 25517
+ 25499 51
+ 25255 25519
= 25520 25264
= 25519 1
+ 11929 25246
+ 11152 231
= 25524 25281
spec 25273 51 25274
spec 25525 8050 25526
+ 11929 25464
+ 11152 25467
= 25529 25266
refl 25528
law 25531
subst 25530 25464 25246 25465 25532
+ 25499 1
+ 11152 25298
= 25534 25535
+ 11198 5
+ 25537 1
= 25538 25269
all 25539
spec 23 11929 2981
spec 25540 8050 25541
spec 25536 51 25542
subst 25522 25528 25523 25533 25543
subst 25522 25523 25503 25527 25544
refl 25518
law 25546
subst 25521 25517 25503 25545 25547
+ 25500 1
+ 25255 25534
= 25549 25550
+ 25508 5
+ 25552 1
= 25553 25509
all 25554
spec 23 25238 2981
spec 25555 25239 25556
spec 25551 51 25557
subst 25502 25518 25504 25548 25558
subst 25502 25504 25241 25516 25559
s 25240
= 1 25501
+ 25240 0
s 25563
+ 25500 0
s 25565
= 25566 193
add0 25240
law 25568
refl 25564
law 25570
subst 25567 25563 25240 25569 25571
addS 25240 0
law 25573
subst 25502 25564 25561 25572 25574
refl 25498
law 25576
subst 25562 25498 25561 25575 25577
= 25234 193
= 25233 1
* 1 8050
+ 25581 5
+ 1 25582
* 17 25583
* 5 8052
+ 25585 17
+ 5 25586
* 112 25587
= 25588 1
* 17 25582
+ 70 25590
* 112 25586
+ 148 25592
= 25593 1
+ 11929 25590
+ 11152 25592
= 25596 25266
= 25592 1
* 17 25581
+ 25599 69
* 112 25585
+ 25601 363
= 25602 1
+ 25238 69
+ 25255 363
= 25605 25264
refl 25604
law 25607
subst 25606 69 8050 8109 25608
+ 1 363
= 25602 25610
= 25601 1
* 17 8050
* 1 25613
* 5 24622
= 25615 59
= 24622 1
* 8050 17
spec 8118 17 8119
* 69 17
= 24628 8084
refl 25620
law 25622
subst 25621 69 8050 8109 25623
= 1 24628
* 363 1
* 112 70
= 25626 25627
spec 24206 5 24207
spec 25628 17 25629
subst 25625 25620 25613 25630 25623
subst 25617 25620 25618 25624 25631
subst 25617 25618 25237 25619 25632
refl 25614
law 25634
subst 25616 25613 25237 25633 25635
* 11929 8050
spec 25341 8050 25342
* 70 8050
* 148 8052
= 25640 23973
refl 25639
law 25642
subst 25641 70 11929 25347 25643
= 1 25640
spec 8075 8050 25352
subst 25645 25639 25599 25646 25643
subst 25612 25639 25637 25644 25647
subst 25612 25637 25614 25638 25648
subst 25612 25614 25238 25636 25649
refl 25600
law 25651
subst 25611 25599 25238 25650 25652
subst 25603 25604 25253 25609 25653
+ 25585 1
* 112 25655
+ 25601 253
= 25656 25657
spec 24173 25581 24174
spec 25658 5 25659
subst 25598 25600 25253 25654 25660
refl 25595
law 25662
subst 25597 25590 25253 25661 25663
+ 1 25592
= 25593 25665
refl 25591
law 25667
subst 25666 70 11929 25347 25668
subst 25594 25595 25259 25664 25669
spec 24173 1 24174
spec 12349 25582 25671
subst 25589 25591 25259 25670 25672
subst 25589 25259 25240 25276 25673
= 25233 253
= 25232 1
+ 25582 1
+ 25586 5
= 25678 1
+ 25581 13
+ 25585 8
+ 5 25655
= 25681 25682
* 17 23994
+ 25684 8
+ 25684 1
+ 5 25686
= 25685 25687
all 25688
spec 34 25581 2981
spec 25689 1 25690
spec 25683 5 25691
+ 25581 8
+ 25585 18
= 25694 25655
refl 25693
law 25696
subst 25695 8 13 4696 25697
+ 25586 1
+ 25585 25
= 25699 25700
+ 25684 5
+ 25702 1
= 25703 25685
all 25704
spec 23 25581 2981
spec 25705 5 25706
spec 25701 1 25707
subst 25679 25693 25680 25698 25708
subst 25679 25680 25583 25692 25709
= 25232 13
= 25231 1
* 5 25247
* 17 25250
= 25714 1
+ 5 25581
spec 4694 25581 4695
* 5 11929
+ 7881 25718
* 17 11152
+ 23407 25720
= 25721 1
+ 5 25718
+ 17 25720
= 25724 25
= 25720 1
* 64 17
spec 11886 17 11887
* 59 17
* 69 112
= 25730 8084
refl 25729
law 25732
subst 25731 59 64 11932 25733
= 1 25730
spec 84 17 11937
subst 25735 25729 25718 25736 25733
subst 25726 25729 25727 25734 25737
subst 25726 25727 25581 25728 25738
refl 25723
law 25740
subst 25725 25718 25581 25739 25741
+ 1 25720
= 25721 25743
refl 25719
law 25745
subst 25744 7881 5 23425 25746
subst 25722 25723 25716 25742 25747
spec 23432 11929 23433
subst 25715 25719 25716 25748 25749
subst 25715 25716 25582 25717 25750
= 25231 70
refl 418
law 25753
subst 25752 417 25247 25457 25754
subst 25712 25713 25582 25751 25755
refl 419
law 25757
subst 25711 418 25582 25756 25758
subst 25676 25677 25583 25710 25759
refl 420
law 25761
subst 25675 419 25583 25760 25762
subst 25580 25584 25240 25674 25763
refl 421
law 25765
subst 25579 420 25240 25764 25766
subst 25235 25561 25498 25578 25767
subst 25235 25498 25241 25560 25768
subst 25235 25241 423 25497 25769
gen 25770
gen 25771
gen 25772
mp 427 25229 25773
intro 25774
* 16902 5
* 19093 1
s 25777
= 25776 25778
imp 25779 89
all 25780
imp 25781 89
imp 25782 89
all 25783
imp 25784 89
= 58 379
imp 25786 89
all 25787
spec 21607 193 2981
spec 235 1 2981
mp 235 25789 25790
imp 650 186
imp 21488 25792
spec 24892 17 24893
spec 25793 112 25794
+ 193 5
= 25796 17
spec 436 5 2981
+ 6 17
= 25799 1
+ 51 13
+ 168 5
= 1 25802
= 25802 1
+ 15726 5
= 25805 1
+ 51 18
= 25807 231
refl 4755
law 25809
subst 25808 8 13 4696 25810
+ 15726 1
= 25812 15729
spec 4757 5 4758
spec 25813 1 25814
subst 25806 4755 25801 25811 25815
= 25802 13
= 168 1
spec 4694 51 4695
= 1 14692
s 7645
s 7647
= 25822 193
refl 25821
law 25824
subst 25823 7645 5 7876 25825
addS 5 0
law 25827
subst 14693 25821 6 25826 25828
refl 1649
law 25830
subst 25820 1649 6 25829 25831
subst 25818 1649 4753 25819 25832
refl 7
law 25834
subst 25817 6 4753 25833 25835
subst 25804 4754 25801 25816 25836
subst 25803 7 25801 25837 25835
+ 231 5
spec 4757 1 4758
spec 4756 5 25840
= 25799 42
= 6 1
spec 15 1 2981
spec 14 51 25844
= 1 1649
s 18741
= 25821 193
add0 1
law 25849
refl 25847
law 25851
subst 25848 18741 1 25850 25852
addS 1 0
law 25854
subst 1650 25847 193 25853 25855
refl 14798
law 25857
subst 25846 14798 193 25856 25858
subst 25843 14798 231 25845 25859
refl 25796
law 25861
subst 25842 193 231 25860 25862
subst 25800 25839 25801 25841 25863
subst 25800 25801 7 25838 25864
subst 25800 7 17 2981 25865
mp 25797 25798 25866
intro 25867
mp 438 25795 25868
mp 2475 25869 2981
mp 3169 25791 25870
* 16981 5
s 25152
= 25872 25873
imp 25874 89
all 25875
imp 25876 89
imp 25877 89
all 25878
imp 25879 89
* 16902 1
* 16901 16901
* 16901 25882
s 25883
= 25881 25884
imp 25885 89
all 25886
= 231 16901
imp 25888 89
all 25889
imp 25890 89
spec 361 395 2981
spec 9246 379 9247
mp 9236 25893 9249
mp 21646 25894 2981
mp 25891 25892 25895
* 17033 5
s 25137
= 25897 25898
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
all 25903
imp 25904 89
* 576 17
* 576 16980
* 25906 25907
+ 25908 5
* 16981 25909
= 25910 25873
imp 25911 89
all 25912
imp 25913 89
* 298 16901
* 13275 25915
+ 25916 1
spec 25903 25917 2981
* 16902 25917
* 19093 25916
s 25920
= 25919 25921
spec 25912 25916 2981
= 25910 1
* 16902 25916
+ 25925 25881
* 16981 25908
+ 25927 25872
= 25928 1
+ 25925 25884
* 16980 16980
* 16980 25931
s 25932
+ 25927 25933
= 25934 1
* 528 25916
s 25936
+ 25925 25937
* 1613 25908
s 25939
+ 25927 25940
= 25941 1
+ 16902 528
* 25943 25916
s 25944
+ 16981 1613
* 25946 25908
s 25947
* 1 25908
s 25949
= 25948 25950
= 1 19145
= 19145 1
+ 298 168
* 25954 527
s 25955
+ 576 298
* 25957 534
s 25958
= 25959 1
+ 16901 528
s 25961
= 1 25946
+ 16981 1
+ 16980 1
s 25965
= 25964 25966
spec 11 16901 2981
spec 25967 528 25968
refl 25943
law 25970
subst 25963 25943 25962 25969 25971
= 25959 193
* 25957 1
+ 586 303
= 25974 25975
+ 578 5
* 25977 1
+ 9376 59
= 25978 25979
all 25980
spec 80 298 2981
spec 25981 168 25982
spec 25976 527 25983
refl 25956
law 25985
subst 25973 25955 25961 25984 25986
subst 25960 25962 25943 25972 25987
s 9061
= 19145 25989
s 2161
= 1 25957
addS 298 17
law 25993
refl 25954
law 25995
subst 25992 25954 25991 25994 25996
= 578 193
+ 576 112
= 1 25999
refl 2161
law 26001
subst 26000 2161 127 2981 26002
refl 576
law 26004
subst 25998 127 2161 26003 26005
subst 23559 25991 25954 25997 26006
refl 19093
law 26008
subst 25990 576 25954 26007 26009
subst 25953 25956 25943 25988 26010
subst 25952 19093 25943 26011 26009
refl 25945
law 26013
subst 25951 25943 19093 26012 26014
+ 25925 25936
s 26016
+ 25927 25939
s 26018
= 26019 193
= 1 25947
* 25946 1
* 16981 1
* 1613 1
+ 26023 26024
= 26022 26025
+ 17033 5
* 26027 1
* 17033 1
+ 26029 59
= 26028 26030
all 26031
spec 80 16902 2981
spec 26032 528 26033
spec 26026 25916 26034
refl 25944
law 26036
subst 26021 25944 26016 26035 26037
refl 26017
law 26039
subst 26020 26016 25944 26038 26040
addS 25925 25936
law 26042
subst 25942 26017 25945 26041 26043
subst 25942 25945 25921 26015 26044
+ 25927 193
= 25934 26046
= 1 25939
= 25939 1
* 168 13275
* 527 25915
* 26050 26051
* 534 25907
* 1 26053
= 26054 25932
* 298 25906
= 1 26056
= 26056 1
* 298 1067
* 576 17946
= 26060 586
refl 26059
law 26062
subst 26061 1067 527 2981 26063
+ 25585 11152
+ 8050 26065
+ 5 26066
= 1 26060
= 26060 1
+ 5 8050
* 4747 26070
* 4749 23977
= 26072 1
+ 26070 26065
+ 23977 1
+ 17 25298
= 26075 26076
spec 15756 8050 15757
spec 26077 26065 26078
* 51 26070
* 112 26070
+ 26080 26081
* 51 23977
* 127 23977
+ 26083 26084
= 26085 1
+ 26070 26081
+ 23977 26084
= 26088 26075
= 26084 1
+ 11152 25585
+ 1 11198
= 25270 26092
spec 15 11152 2981
spec 26093 25585 26094
* 112 8050
+ 148 26096
* 127 8052
+ 146 26098
= 26099 1
+ 11152 26096
+ 11198 26098
= 26102 25270
= 26098 1
* 5 363
* 17 13004
= 26106 70
refl 26105
law 26108
subst 26107 363 8052 24329 26109
* 11152 17
* 11198 1
* 17 11665
= 26112 26113
spec 8076 112 8077
spec 26114 17 26115
* 148 17
* 146 112
= 26118 8084
refl 26117
law 26120
subst 26119 148 11152 24661 26121
= 1 26118
* 146 1
* 127 70
= 26124 26125
spec 11650 5 11651
spec 26126 17 26127
subst 26123 26117 26096 26128 26121
subst 26104 26117 26111 26122 26129
subst 26104 26111 26105 26116 26130
subst 26104 26105 25585 26110 26131
refl 26101
law 26133
subst 26103 26096 25585 26132 26134
+ 1 26098
= 26099 26136
refl 26097
law 26138
subst 26137 148 11152 24661 26139
subst 26100 26101 26091 26135 26140
* 127 25
+ 146 11665
= 26142 26143
* 379 8
+ 8080 11702
= 26145 26146
all 26147
spec 74 112 2981
spec 26148 5 26149
spec 26144 8050 26150
subst 26090 26097 26091 26141 26151
subst 26090 26091 26065 26095 26152
refl 26087
law 26154
subst 26089 26081 26065 26153 26155
+ 1 26084
= 26085 26157
= 26083 1
* 51 8050
+ 732 26160
+ 10518 24706
= 26162 1
+ 5 26160
+ 17 24706
= 26165 25
spec 56 8050 2981
refl 26164
law 26168
subst 26166 26160 8050 26167 26169
+ 1 24706
= 26162 26171
refl 26161
law 26173
subst 26172 732 5 11987 26174
subst 26163 26164 26070 26170 26175
spec 24726 8050 24727
subst 26159 26161 26070 26176 26177
refl 26082
law 26179
subst 26158 26080 26070 26178 26180
subst 26086 26087 26074 26156 26181
spec 24821 26070 24822
subst 26073 26082 26074 26182 26183
subst 26073 26074 26067 26079 26184
* 4747 1067
* 4749 17946
= 26187 24819
= 17946 1
* 15726 5
* 4747 17
= 26191 1
+ 732 69
+ 10518 363
= 26194 1
+ 5 69
+ 17 363
= 26197 25
refl 26196
law 26199
subst 26198 69 8050 8109 26200
= 26194 25610
refl 26193
law 26203
subst 26202 732 5 11987 26204
subst 26195 26196 26070 26201 26205
= 24800 24803
spec 10582 17 10583
spec 26207 5 26208
subst 26192 26193 26070 26206 26209
= 17946 11929
= 298 1
= 4773 193
add0 17
law 26214
refl 25822
law 26216
subst 26213 7647 17 26215 26217
addS 17 0
law 26219
subst 15413 25822 168 26218 26220
subst 15371 14692 168 26221 15477
subst 26212 14692 15726 15742 26222
refl 1067
law 26224
subst 26211 168 15726 26223 26225
subst 26189 26190 26070 26210 26226
refl 26186
law 26228
subst 26188 1067 26070 26227 26229
* 1 17946
= 26060 26231
subst 26232 298 4747 4788 26063
subst 26069 26186 26071 26230 26233
subst 26069 26071 26067 26185 26234
subst 26068 26059 26067 26235 26063
+ 5 11152
* 15726 26237
+ 17 11198
* 4747 26239
= 26240 1
+ 8050 25585
+ 26237 26242
+ 8052 25684
+ 26239 26244
= 26245 1
+ 11152 26242
+ 5 26247
+ 11198 26244
+ 17 26249
= 26250 25
= 26249 1
+ 8050 26091
+ 11198 25684
+ 8052 26254
= 26255 25298
refl 26253
law 26257
subst 26256 26091 26065 26095 26258
+ 11198 25298
+ 8052 25270
= 26260 26261
+ 11154 8
+ 11154 1
+ 5 26264
= 26263 26265
all 26266
spec 34 11152 2981
spec 26267 8050 26268
spec 26262 25585 26269
subst 26252 26253 26066 26259 26270
refl 26248
law 26272
subst 26251 26247 26066 26271 26273
+ 26239 1
+ 17 25270
= 26275 26276
spec 15756 11152 15757
spec 26277 26242 26278
subst 26246 26248 26067 26274 26279
* 51 26237
* 17 26237
+ 26281 26282
* 51 26239
* 112 26239
+ 26284 26285
= 26286 1
+ 26237 26282
+ 26239 26285
= 26289 26275
= 26285 1
+ 69 25720
* 112 11198
+ 363 26293
= 26294 1
+ 8050 25720
+ 8052 26293
= 26297 25298
= 26293 1
* 8050 112
spec 8118 112 8119
* 363 127
= 26302 11743
refl 25730
law 26304
subst 26303 69 8050 8109 26305
= 1 26302
spec 25628 112 25629
subst 26307 25730 25720 26308 26305
subst 26299 25730 26300 26306 26309
subst 26299 26300 25585 26301 26310
refl 26296
law 26312
subst 26298 25720 25585 26311 26313
+ 1 26293
= 26294 26315
refl 26292
law 26317
subst 26316 69 8050 8109 26318
subst 26295 26296 26242 26314 26319
* 112 25
+ 363 253
= 26321 26322
spec 24173 5 24174
spec 26323 11152 26324
subst 26291 26292 26242 26320 26325
refl 26288
law 26327
subst 26290 26282 26242 26326 26328
+ 1 26285
= 26286 26330
= 26284 1
+ 732 25394
* 51 11198
+ 10518 26334
= 26335 1
+ 5 25394
+ 17 26334
= 26338 25
spec 56 11152 2981
refl 26337
law 26341
subst 26339 25394 11152 26340 26342
+ 1 26334
= 26335 26344
refl 26333
law 26346
subst 26345 732 5 11987 26347
subst 26336 26337 26237 26343 26348
spec 24726 11152 24727
subst 26332 26333 26237 26349 26350
refl 26283
law 26352
subst 26331 26281 26237 26351 26353
subst 26287 26288 26243 26329 26354
spec 26207 26237 26208
subst 26241 26283 26243 26355 26356
subst 26241 26243 26067 26280 26357
* 15726 13275
* 4747 25906
= 26360 24800
= 25906 1
* 4747 5
* 4749 17
= 26364 1
+ 732 148
+ 10518 146
= 26367 1
+ 5 148
+ 17 146
= 26370 25
refl 26369
law 26372
subst 26371 148 11152 24661 26373
+ 1 146
= 26367 26375
refl 26366
law 26377
subst 26376 732 5 11987 26378
subst 26368 26369 26237 26374 26379
spec 24821 5 24822
subst 26365 26366 26237 26380 26381
= 25906 11929
refl 13275
law 26384
subst 26383 298 4747 4788 26385
subst 26362 26363 26237 26382 26386
refl 26359
law 26388
subst 26361 13275 26237 26387 26389
* 1 25906
= 26056 26391
refl 26050
law 26393
subst 26392 168 15726 26223 26394
subst 26058 26359 26238 26390 26395
subst 26058 26238 26067 26358 26396
subst 26058 26067 26059 26236 26397
subst 26058 26059 16901 26064 26398
subst 26057 26050 16901 26399 26394
* 16980 1
= 26401 25932
= 1 26053
= 26053 1
* 527 298
* 26405 16901
* 534 576
* 26407 16980
* 1 16980
= 26408 26409
spec 9075 298 9076
refl 26406
law 26412
subst 26410 26405 16901 26411 26413
= 1 26408
* 26407 1
* 534 586
= 26416 26417
spec 9106 298 9107
spec 26418 16901 26419
subst 26415 26406 26051 26420 26413
subst 26404 26406 25882 26414 26421
refl 26051
law 26423
subst 26403 26051 25882 26422 26424
refl 25883
law 26426
subst 26402 25882 26051 26425 26427
subst 26055 16901 26050 26400 26428
* 25906 1
* 1613 26430
* 26056 8032
= 26431 26432
* 4291 59
* 583 12202
= 26434 26435
all 26436
* 10493 59
* 936 70
= 26438 26439
all 26440
all 26441
spec 369 168 2981
spec 26442 527 26443
spec 26437 13275 26444
spec 26433 25915 26445
subst 26049 26052 25883 26429 26446
refl 25936
law 26448
subst 26048 25936 25883 26447 26449
refl 25930
law 26451
subst 26047 25883 25936 26450 26452
subst 25935 25938 25921 26045 26453
+ 25927 1
= 25928 26455
refl 25926
law 26457
subst 26456 25881 25884 2981 26458
subst 25929 25930 25921 26454 26459
+ 25908 1
* 16981 26461
+ 25927 26023
= 26462 26463
* 17033 8
+ 25897 26029
= 26465 26466
all 26467
spec 74 16902 2981
spec 26468 25916 26469
spec 26464 1 26470
subst 25924 25926 25921 26460 26471
mp 25922 25923 26472
intro 26473
mp 25914 25918 26474
intro 26475
mp 25905 2981 26476
intro 26477
gen 26478
mp 25887 25896 26479
intro 26480
dne 26481
mp 25880 2981 26482
intro 26483
gen 26484
mp 25788 25871 26485
intro 26486
dne 26487
mp 25785 2981 26488
intro 26489
gen 26490
mp 393 2981 26491
intro 26492
dne 26493
intro 26494
intro 26495
intro 26496
intro 26497
gen 26498
gen 26499
gen 26500
gen 26501
mp 416 25775 26502
intro 26503
* 13004 69
= 26505 1
* 112 83
* 112 69
* 127 26508
= 26509 1
* 112 11885
* 146 148
= 1 26512
spec 26126 70 26127
refl 365
law 26515
subst 26513 365 26511 26514 26516
= 26509 11665
= 26508 1
* 17 148
= 1 26520
= 26520 1
= 26520 70
refl 11885
law 26524
subst 26523 70 11929 25347 26525
subst 26522 25718 25581 25739 26526
subst 26521 11885 25581 26527 26525
* 17 64
= 26096 1
* 1 69
= 26105 59
refl 26531
law 26533
subst 26532 69 8050 8109 26534
* 11929 5
spec 25341 5 25342
* 70 5
= 26117 11929
refl 26538
law 26540
subst 26539 70 11929 25347 26541
= 1 26117
spec 8075 5 25352
subst 26543 26538 26529 26544 26541
subst 26530 26538 26536 26542 26545
subst 26530 26536 26531 26537 26546
subst 26530 26531 25581 26535 26547
= 26508 253
refl 83
law 26550
subst 26549 59 64 11932 26551
subst 26519 26529 25581 26548 26552
subst 26519 25581 11885 26528 26553
refl 26507
law 26555
subst 26518 83 11885 26554 26556
subst 26510 26511 365 26517 26557
spec 24637 59 24638
subst 26506 26507 365 26558 26559
gen 26560
gen 26561
gen 26562
gen 26563
mp 370 26504 26564
intro 26565
spec 352 1 2981
mp 244 26567 2981
* 17 25236
s 26569
= 2122 26570
imp 26571 89
all 26572
imp 26573 89
s 59
* 6 26575
= 26576 356
spec 26572 26575 2981
s 64
* 193 26579
* 1 1
* 1 26581
s 26582
= 26580 26583
subst 7179 5 193 2981 7433
* 6 5
s 26586
* 18351 26587
= 26588 1
+ 26581 26582
+ 26581 26590
+ 26581 26591
+ 1 26592
+ 1 26593
+ 1 26594
+ 51 26595
+ 51 26596
* 193 193
* 193 26598
s 26599
* 6 6
* 6 26601
s 26602
= 1 26603
= 26603 1
+ 26596 51
+ 354 355
+ 354 26607
+ 354 26608
+ 5 26609
+ 5 26610
+ 5 26611
+ 51 26612
+ 26613 51
= 26614 1
+ 26595 51
+ 51 26616
+ 26612 51
+ 51 26618
= 26619 231
= 26618 1
+ 51 26594
+ 1 26622
spec 24756 26594 24758
+ 26594 51
+ 1 26625
+ 26611 51
+ 5 26627
= 26628 8
= 26627 1
+ 51 26593
+ 1 26631
spec 24756 26593 24758
+ 26593 51
+ 1 26634
+ 26610 51
+ 5 26636
= 26637 8
= 26636 1
+ 51 26592
+ 1 26640
spec 24756 26592 24758
+ 26592 51
+ 1 26643
+ 26609 51
+ 5 26645
= 26646 8
= 26645 1
+ 51 26591
+ 26581 26649
+ 354 231
+ 354 1
+ 51 26652
= 26651 26653
+ 25236 8
+ 25236 1
+ 5 26656
= 26655 26657
all 26658
spec 34 26581 2981
spec 26659 51 26660
spec 26654 26591 26661
+ 26591 51
+ 26581 26663
+ 26608 51
+ 354 26665
= 26666 26652
= 26665 1
+ 51 26590
+ 26581 26669
spec 26654 26590 26661
+ 26590 51
+ 26581 26672
+ 26607 51
+ 354 26674
= 26675 26652
= 26674 1
+ 51 26582
+ 26581 26678
spec 26654 26582 26661
+ 26582 51
+ 26581 26681
+ 355 51
+ 354 26683
= 26684 26652
+ 355 1
+ 1 355
= 26686 26687
spec 15 26582 2981
spec 26688 51 26689
refl 26682
law 26691
subst 26685 26681 26678 26690 26692
+ 26607 1
+ 354 26686
= 26694 26695
+ 25236 5
+ 26697 1
= 26698 26655
all 26699
spec 23 26581 2981
spec 26700 26582 26701
spec 26696 51 26702
subst 26677 26682 26679 26693 26703
subst 26677 26679 26669 26680 26704
refl 26673
law 26706
subst 26676 26672 26669 26705 26707
+ 26608 1
+ 354 26694
= 26709 26710
spec 26700 26590 26701
spec 26711 51 26712
subst 26668 26673 26670 26708 26713
subst 26668 26670 26649 26671 26714
refl 26664
law 26716
subst 26667 26663 26649 26715 26717
+ 26609 1
+ 354 26709
= 26719 26720
spec 26700 26591 26701
spec 26721 51 26722
subst 26648 26664 26650 26718 26723
subst 26648 26650 26640 26662 26724
refl 26644
law 26726
subst 26647 26643 26640 26725 26727
+ 26610 1
+ 5 26719
= 26729 26730
spec 22 26592 23355
spec 26731 51 26732
subst 26639 26644 26641 26728 26733
subst 26639 26641 26631 26642 26734
refl 26635
law 26736
subst 26638 26634 26631 26735 26737
+ 26611 1
+ 5 26729
= 26739 26740
spec 22 26593 23355
spec 26741 51 26742
subst 26630 26635 26632 26738 26743
subst 26630 26632 26622 26633 26744
refl 26626
law 26746
subst 26629 26625 26622 26745 26747
+ 26612 1
+ 5 26739
= 26749 26750
spec 22 26594 23355
spec 26751 51 26752
subst 26621 26626 26623 26748 26753
subst 26621 26623 26596 26624 26754
refl 26617
law 26756
subst 26620 26616 26596 26755 26757
+ 26613 1
+ 51 26749
= 26759 26760
spec 4757 26595 4758
spec 26761 51 26762
subst 26615 26617 26597 26758 26763
s 26596
= 1 26614
+ 26596 0
s 26767
+ 26613 0
s 26769
= 26770 193
add0 26596
law 26772
refl 26768
law 26774
subst 26771 26767 26596 26773 26775
addS 26596 0
law 26777
subst 26615 26768 26765 26776 26778
refl 26606
law 26780
subst 26766 26606 26765 26779 26781
= 26603 193
= 26602 1
+ 1 26581
+ 1 26785
+ 51 26786
* 231 26787
+ 5 354
+ 5 26789
+ 51 26790
* 4753 26791
= 26792 1
+ 1 26591
+ 26787 26794
+ 5 26608
+ 26791 26796
= 26797 1
+ 26786 26794
+ 51 26799
+ 26790 26796
+ 51 26801
= 26802 231
= 26801 1
+ 26785 26794
+ 1 26805
+ 26789 26796
+ 5 26807
= 26808 8
= 26807 1
+ 26581 26794
+ 1 26811
+ 354 26796
+ 5 26813
= 26814 8
+ 354 8
+ 5 26652
= 26816 26817
spec 26659 1 26660
spec 26818 26591 26819
refl 26812
law 26821
subst 26815 26811 26593 26820 26822
+ 26789 1
= 26824 26817
spec 22 26581 23355
spec 26825 26794 26826
subst 26810 26812 26594 26823 26827
refl 26806
law 26829
subst 26809 26805 26594 26828 26830
+ 26790 1
+ 5 26824
= 26832 26833
spec 22 26785 23355
spec 26834 26794 26835
subst 26804 26806 26595 26831 26836
refl 26800
law 26838
subst 26803 26799 26595 26837 26839
+ 26791 1
+ 51 26832
= 26841 26842
spec 4757 26786 4758
spec 26843 26794 26844
subst 26798 26800 26596 26840 26845
* 51 26787
* 1 26787
+ 26847 26848
* 51 26791
* 5 26791
+ 26850 26851
= 26852 1
+ 26787 26848
+ 26791 26851
= 26855 26841
= 26851 1
* 1 26786
+ 52 26858
* 5 26790
+ 7881 26860
= 26861 1
+ 1 26858
+ 5 26860
= 26864 8
= 26860 1
* 1 26785
+ 26581 26867
* 5 26789
+ 354 26869
= 26870 26652
* 5 8
+ 354 59
= 26872 26873
spec 73 1 23453
spec 26874 26581 26875
refl 26868
law 26877
subst 26871 26867 26590 26876 26878
spec 26874 26785 26875
subst 26866 26868 26591 26879 26880
refl 26863
law 26882
subst 26865 26858 26591 26881 26883
+ 1 26860
= 26861 26885
refl 26859
law 26887
subst 26886 52 1 7884 26888
subst 26862 26863 26794 26884 26889
spec 23467 26786 23468
subst 26857 26859 26794 26890 26891
refl 26854
law 26893
subst 26856 26848 26794 26892 26894
+ 1 26851
= 26852 26896
= 26850 1
* 51 26786
+ 18654 26899
* 51 26790
+ 18654 26901
= 26902 1
+ 51 26899
+ 51 26901
= 26905 231
= 26901 1
* 51 26785
+ 55 26908
* 51 26789
+ 732 26910
= 26911 1
+ 1 26908
+ 5 26910
= 26914 8
= 26910 1
* 51 26581
+ 55 26917
* 51 354
+ 732 26919
= 26920 1
+ 1 26917
+ 5 26919
= 26923 8
spec 56 26581 2981
refl 26922
law 26926
subst 26924 26917 26581 26925 26927
+ 1 26919
= 26920 26929
refl 26918
law 26931
subst 26930 55 1 12368 26932
subst 26921 26922 26785 26928 26933
spec 11820 1 11821
spec 11819 26581 26935
subst 26916 26918 26785 26934 26936
refl 26913
law 26938
subst 26915 26908 26785 26937 26939
+ 1 26910
= 26911 26941
refl 26909
law 26943
subst 26942 55 1 12368 26944
subst 26912 26913 26786 26940 26945
spec 11819 26785 26935
subst 26907 26909 26786 26946 26947
refl 26904
law 26949
subst 26906 26899 26786 26948 26950
+ 1 26901
= 26902 26952
refl 26900
law 26954
subst 26953 18654 51 18732 26955
subst 26903 26904 26787 26951 26956
spec 20763 26786 20764
subst 26898 26900 26787 26957 26958
refl 26849
law 26960
subst 26897 26847 26787 26959 26961
subst 26853 26854 26795 26895 26962
spec 10582 1 10583
spec 10581 26787 26964
subst 26793 26849 26795 26963 26965
subst 26793 26795 26596 26846 26966
* 231 26598
* 4753 26601
= 26969 10579
= 26601 1
* 231 231
* 4753 4753
= 26973 1
+ 231 26785
spec 4756 26785 25840
* 1 231
+ 20761 26977
* 51 4753
* 5 4753
+ 26979 26980
= 26981 1
+ 231 26977
+ 4753 26980
= 26984 4754
= 26980 1
+ 52 26581
+ 7881 354
+ 1 354
= 26988 26989
refl 26987
law 26991
subst 26990 52 1 7884 26992
spec 23467 1 23468
subst 26986 26987 26785 26993 26994
refl 26983
law 26996
subst 26985 26977 26785 26995 26997
+ 1 26980
= 26981 26999
= 26979 1
+ 18654 732
= 27002 1
+ 51 55
+ 51 732
= 27005 231
refl 27004
law 27007
subst 27006 55 1 12368 27008
+ 1 732
= 27002 27010
refl 20762
law 27012
subst 27011 18654 51 18732 27013
subst 27003 27004 231 27009 27014
spec 20763 1 20764
subst 27001 20762 231 27015 27016
refl 26978
law 27018
subst 27000 20761 231 27017 27019
subst 26982 26983 26975 26998 27020
spec 10581 231 26964
subst 26974 26978 26975 27021 27022
subst 26974 26975 26787 26976 27023
* 231 193
* 4753 6
= 27026 10579
refl 27025
law 27028
subst 27027 193 231 25860 27029
* 1 6
= 26601 27031
refl 26598
law 27033
subst 27032 193 231 25860 27034
subst 26971 27025 26972 27030 27035
subst 26971 26972 26787 27024 27036
refl 26968
law 27038
subst 26970 26598 26787 27037 27039
* 1 26601
= 26602 27041
refl 26599
law 27043
subst 27042 193 231 25860 27044
subst 26784 26968 26788 27040 27045
subst 26784 26788 26596 26967 27046
refl 26600
law 27048
subst 26783 26599 26596 27047 27049
subst 26605 26765 26606 26782 27050
subst 26605 26606 26597 26764 27051
subst 26604 26600 26597 27052 27049
+ 51 26785
* 20738 27054
+ 51 4753
+ 51 26789
* 27056 27057
= 27058 1
+ 1 26794
+ 51 27060
+ 27054 27061
+ 5 26796
+ 51 27063
+ 27057 27064
= 27065 1
+ 26785 27061
+ 51 27067
+ 26789 27064
+ 51 27069
= 27070 231
= 27069 1
+ 26581 27061
+ 1 27073
+ 354 27064
+ 5 27075
= 27076 8
= 27075 1
+ 26581 27060
+ 51 27079
+ 354 27063
+ 51 27081
= 27082 231
= 27081 1
spec 26818 26794 26819
subst 27084 26812 26594 26823 27085
refl 27080
law 27087
subst 27083 27079 26594 27086 27088
spec 26654 27060 26661
subst 27078 27080 26622 27089 27090
refl 27074
law 27092
subst 27077 27073 26622 27091 27093
spec 26825 27061 26826
subst 27072 27074 26623 27094 27095
subst 27072 26623 26596 26624 27096
refl 27068
law 27098
subst 27071 27067 26596 27097 27099
+ 27057 1
+ 51 26824
= 27101 27102
spec 4757 26785 4758
spec 27103 27061 27104
subst 27066 27068 26597 27100 27105
* 51 27054
* 231 27054
+ 27107 27108
* 51 27057
* 4753 27057
+ 27110 27111
= 27112 1
+ 27054 27108
+ 27057 27111
= 27115 27101
= 27111 1
+ 1 26590
+ 27054 27118
+ 5 26607
+ 27057 27120
= 27121 1
+ 26785 27118
+ 51 27123
+ 26789 27120
+ 51 27125
= 27126 231
= 27125 1
+ 26581 27118
+ 1 27129
+ 354 27120
+ 5 27131
= 27132 8
spec 26818 26590 26819
refl 27130
law 27135
subst 27133 27129 26794 27134 27136
spec 26825 27118 26826
subst 27128 27130 27060 27137 27138
refl 27124
law 27140
subst 27127 27123 27060 27139 27141
spec 27103 27118 27104
subst 27122 27124 27061 27142 27143
* 1 27054
+ 27107 27145
* 5 27057
+ 27110 27147
= 27148 1
+ 27054 27145
+ 27057 27147
= 27151 27101
= 27147 1
+ 52 26867
+ 7881 26869
= 27155 1
+ 1 26867
+ 5 26869
= 27158 8
refl 27157
law 27160
subst 27159 26867 26590 26876 27161
+ 1 26869
= 27155 27163
refl 27154
law 27165
subst 27164 52 1 7884 27166
subst 27156 27157 27118 27162 27167
spec 23467 26785 23468
subst 27153 27154 27118 27168 27169
refl 27150
law 27171
subst 27152 27145 27118 27170 27172
+ 1 27147
= 27148 27174
= 27110 1
+ 18654 26908
+ 18654 26910
= 27178 1
+ 51 26908
+ 51 26910
= 27181 231
refl 27180
law 27183
subst 27182 26908 26785 26937 27184
= 27178 26941
refl 27177
law 27187
subst 27186 18654 51 18732 27188
subst 27179 27180 27054 27185 27189
spec 20763 26785 20764
subst 27176 27177 27054 27190 27191
refl 27146
law 27193
subst 27175 27107 27054 27192 27194
subst 27149 27150 27119 27173 27195
spec 10581 27054 26964
subst 27117 27146 27119 27196 27197
subst 27117 27119 27061 27144 27198
refl 27114
law 27200
subst 27116 27108 27061 27199 27201
+ 1 27111
= 27112 27203
refl 27109
law 27205
subst 27204 27107 27054 27192 27206
subst 27113 27114 27062 27202 27207
* 27056 1
+ 55 10579
= 27209 27210
spec 10582 231 10583
spec 27211 27054 27212
subst 27059 27109 27062 27208 27213
subst 27059 27062 26597 27106 27214
* 193 1
s 27216
* 20738 27217
* 27056 26587
= 27219 27209
= 26587 1
+ 26785 51
+ 26789 51
= 27223 1
+ 51 26581
+ 1 27225
spec 24756 26581 24758
+ 26581 51
+ 1 27228
+ 354 51
+ 5 27230
= 27231 8
= 26652 26989
spec 15 26581 2981
spec 27233 51 27234
refl 27229
law 27236
subst 27232 27228 27225 27235 27237
spec 26825 51 26826
subst 27224 27229 27226 27238 27239
subst 27224 27226 27054 27227 27240
s 26785
= 1 27223
+ 26785 0
s 27244
+ 26789 0
s 27246
= 27247 193
add0 26785
law 27249
refl 27245
law 27251
subst 27248 27244 26785 27250 27252
addS 26785 0
law 27254
subst 27224 27245 27242 27253 27255
refl 27222
law 27257
subst 27243 27222 27242 27256 27258
= 26587 193
= 26586 1
* 231 1
* 4753 5
= 27263 1
+ 55 26581
+ 732 354
= 27266 26989
refl 27265
law 27268
subst 27267 55 1 12368 27269
spec 10581 1 26964
subst 27264 27265 26785 27270 27271
= 26586 64
refl 27216
law 27274
subst 27273 193 231 25860 27275
subst 27261 27262 26785 27272 27276
refl 27217
law 27278
subst 27260 27216 26785 27277 27279
subst 27221 27242 27222 27259 27280
subst 27221 27222 27054 27241 27281
refl 27218
law 27283
subst 27220 27217 27054 27282 27284
* 1 26587
= 26588 27286
s 193
= 18351 1
+ 231 51
+ 4753 51
= 27291 1
+ 51 14798
+ 51 1649
= 27294 231
refl 27293
law 27296
subst 27295 14798 231 25845 27297
spec 4756 51 25840
subst 27292 27293 20738 27298 27299
s 231
= 1 27291
+ 231 0
s 27303
+ 4753 0
s 27305
= 27306 193
add0 231
law 27308
refl 27304
law 27310
subst 27307 27303 231 27309 27311
addS 231 0
law 27313
subst 27292 27304 27301 27312 27314
refl 27290
law 27316
subst 27302 27290 27301 27315 27317
= 18351 193
refl 27288
law 27320
subst 27319 193 231 25860 27321
subst 27289 27301 27290 27318 27322
subst 27289 27290 20738 27300 27323
* 27288 27217
refl 27325
law 27326
subst 27287 27288 20738 27324 27327
subst 26589 27218 27055 27285 27328
subst 26589 27055 26597 27215 27329
subst 26589 26597 26600 27053 27330
subst 26584 193 5 26585 27331
mp 26577 26578 27332
intro 27333
mp 26574 2981 27334
intro 27335
gen 27336
mp 196 26568 27337
intro 27338
dne 27339
intro 27340
gen 27341
mp 362 26566 27342
intro 27343
spec 7939 1 7940
mp 244 27345 2981
mp 5596 27346 5638
intro 27347
mp 192 5650 27348
intro 27349
gen 27350
mp 353 27344 27351
intro 27352
imp 331 89
all 27354
= 22125 17
imp 27356 89
all 27357
imp 27358 89
imp 27359 89
imp 631 27360
imp 27361 89
imp 27362 89
all 27363
imp 27364 89
* 193 5
spec 315 27366 2981
spec 27365 17 27367
imp 639 89
all 27369
imp 27370 89
spec 27369 1 2981
imp 22132 639
* 396 1
+ 27374 5
= 27375 527
imp 27376 89
all 27377
imp 27378 89
imp 27379 89
imp 17911 27380
imp 27381 89
imp 27382 17920
all 27383
= 324 534
imp 27385 89
all 27386
imp 27387 89
imp 27388 89
imp 322 27389
imp 27390 89
= 534 333
imp 27392 89
all 27393
imp 27394 89
imp 27395 89
imp 322 27396
imp 27397 89
imp 27391 27398
all 27399
all 27400
spec 344 112 2981
spec 27401 17 27402
spec 27384 5 27403
spec 27373 1 27404
mp 331 27405 2981
mp 340 27372 27406
intro 27407
mp 27371 2981 27408
intro 27409
gen 27410
mp 27355 27368 27411
intro 27412
dne 27413
gen 27414
gen 27415
gen 27416
mp 351 27353 27417
intro 27418
mp 330 2981 22255
intro 27420
dne 27421
mp 322 2981 27422
mp 328 2981 2981
intro 27424
intro 27425
mp 330 2981 27426
intro 27427
dne 27428
spec 479 1 2981
= 1 22268
subst 27431 324 127 2981 22276
subst 13238 324 333 22277 27432
mp 334 27430 27433
intro 27434
mp 481 2981 27435
intro 27436
gen 27437
mp 327 27429 27438
intro 27439
dne 27440
mp 337 27423 27441
intro 27442
intro 27443
gen 27444
gen 27445
gen 27446
gen 27447
mp 345 27419 27448
intro 27449
= 304 168
imp 27451 89
all 27452
imp 27453 89
imp 27454 89
imp 302 27455
imp 27456 89
imp 27457 89
all 27458
imp 27459 89
imp 314 27460
all 27461
= 7 168
imp 27463 89
all 27464
imp 27465 89
+ 2122 5
= 27467 0
imp 27468 89
all 27469
imp 27470 89
imp 27471 89
imp 27466 27472
imp 27473 89
imp 27474 89
all 27475
imp 27476 89
ind 314
+ 58 0
= 27479 0
imp 27480 89
all 27481
imp 27482 89
imp 27483 89
imp 235 27484
imp 27485 89
spec 27475 0 2981
mp 235 2981 25790
* 193 0
+ 27489 0
= 27490 0
spec 27481 0 2981
* 6 0
+ 27493 0
= 27494 1
mul0 193
law 27496
add0 27489
law 27498
subst 27495 27489 0 27497 27499
mp 27491 27492 27500
intro 27501
mp 27483 27488 27502
intro 27503
mp 27486 27487 27504
intro 27505
mp 27477 27478 27506
+ 586 5
= 27508 298
imp 27509 89
all 27510
imp 27511 89
imp 27512 89
imp 3563 27513
imp 27514 89
imp 27515 89
all 27516
imp 27517 89
mp 308 2981 2981
intro 27519
intro 27520
mp 310 2981 27521
intro 27522
dne 27523
+ 9376 5
= 27525 576
imp 27526 89
all 27527
imp 27528 89
imp 27529 89
imp 24996 27530
imp 27531 89
imp 27532 89
all 27533
imp 27534 89
= 6 298
imp 27536 89
= 6457 576
imp 27538 89
all 27539
imp 27540 89
+ 586 168
= 27542 298
imp 27543 89
all 27544
imp 27545 89
imp 27546 89
imp 27541 27547
imp 27548 89
spec 27533 6 2981
imp 25818 89
imp 27551 6517
imp 13820 27552
spec 210 6 2981
spec 27553 298 27554
mp 21505 27555 2981
mp 27537 27556 2981
mp 27541 2981 27557
+ 303 6
= 27559 168
spec 27544 1 2981
+ 583 168
= 27562 1
s 304
s 22298
= 27565 193
refl 27564
law 27567
subst 27566 304 17 2981 27568
addS 303 5
law 27570
subst 27563 27564 168 27569 27571
mp 27560 27561 27572
intro 27573
mp 27546 27558 27574
intro 27575
mp 27549 27550 27576
intro 27577
mp 27535 2981 27578
intro 27579
+ 586 0
= 27581 298
imp 27582 89
all 27583
imp 27584 89
imp 27585 89
imp 9240 27586
imp 27587 89
spec 27533 0 2981
spec 235 112 2981
mp 9240 2981 27590
* 298 193
+ 27592 0
= 27593 168
spec 27583 193 2981
+ 22700 0
= 27596 1
+ 303 298
= 22545 1
+ 64 1
+ 64 168
= 27600 27601
= 1 576
= 1 168
refl 6
law 27605
subst 27604 6 298 2981 27606
refl 298
law 27608
subst 27603 298 6 27607 27609
+ 58 6
refl 27611
law 27612
subst 27602 6 298 27610 27613
subst 27599 27559 168 27572 27614
mulS 298 1
law 27616
add0 27592
law 27618
subst 27597 27592 27598 27617 27619
subst 27597 27598 168 27615 27620
mp 27594 27595 27621
intro 27622
mp 27585 27591 27623
intro 27624
mp 27588 27589 27625
intro 27626
mp 27535 2981 27627
intro 27628
mp 27537 27580 27629
intro 27630
dne 27631
mp 27535 2981 27632
intro 27633
gen 27634
mp 307 27524 27635
intro 27636
dne 27637
intro 27638
mp 310 2981 22437
intro 27640
dne 27641
mp 302 27639 27642
mp 27518 2981 27643
intro 27644
gen 27645
mp 313 2981 27646
intro 27647
dne 27648
intro 27649
gen 27650
mp 27462 27507 27651
gen 27652
mp 316 27450 27653
intro 27654
imp 6522 283
imp 244 27656
all 27657
imp 27658 287
imp 27659 89
imp 27660 89
imp 244 27661
imp 27662 89
imp 27663 89
all 27664
imp 27665 89
imp 295 27666
all 27667
imp 5569 283
imp 244 27669
all 27670
imp 27671 200
imp 27672 89
imp 27673 89
imp 244 27674
imp 27675 89
imp 27676 89
all 27677
imp 27678 89
ind 295
= 59 168
imp 27681 89
all 27682
imp 27683 89
imp 5569 27684
imp 244 27685
all 27686
imp 102 89
imp 27687 27688
imp 27689 89
imp 27690 89
imp 235 27691
imp 27692 89
spec 27677 193 2981
= 231 0
imp 27695 89
all 27696
imp 27697 89
spec 181 0 2981
imp 108 244
imp 240 27700
all 27701
spec 125 51 2981
spec 27702 1 27703
spec 27701 0 27704
mp 244 27705 2981
mp 5569 27706 2981
mp 27698 27699 27707
intro 27708
dne 27709
intro 27710
intro 27711
gen 27712
mp 27687 2981 27713
mp 102 27714 22107
intro 27715
mp 27690 27488 27716
intro 27717
mp 27693 27694 27718
intro 27719
mp 27679 27680 27720
= 8 576
imp 27722 89
all 27723
imp 27724 89
imp 27725 283
imp 244 27726
all 27727
imp 650 89
imp 27728 27729
imp 27730 89
imp 27731 89
imp 244 27732
imp 27733 89
imp 27734 89
all 27735
imp 27736 89
* 5 168
= 231 27738
imp 27739 89
all 27740
imp 27741 89
* 17 298
= 59 27743
imp 27744 89
all 27745
imp 27746 89
imp 6522 27747
imp 244 27748
all 27749
= 113 27738
imp 27751 89
all 27752
imp 27753 89
imp 27754 89
imp 27750 27755
imp 27756 89
imp 27757 89
imp 27742 27758
imp 27759 89
spec 27735 27031 2981
= 231 168
imp 27762 89
all 27763
imp 27764 89
spec 251 1 2981
spec 250 6 27766
mp 244 27767 2981
spec 235 5 2981
mp 27765 27768 27769
mp 27742 2981 27770
imp 27604 89
= 70 112
imp 27773 89
all 27774
imp 27775 89
= 70 148
imp 27777 89
all 27778
imp 27779 89
imp 27776 27780
spec 264 1 2981
spec 263 5 27782
spec 27781 168 27783
imp 378 431
imp 244 27785
spec 27786 1 2981
mp 244 27787 2981
spec 266 17 25118
spec 209 168 22788
mp 6522 27790 2981
mp 27772 27791 2981
mp 302 27789 27792
mp 279 27788 27793
mp 283 27784 27794
mp 27747 2981 27795
intro 27796
= 64 27738
spec 27745 5 2981
= 11929 27743
subst 3428 1 168 2981 3558
* 1 298
= 303 27802
spec 66 168 2981
spec 27803 5 27804
subst 27800 168 1 27801 27805
mp 27798 27799 27806
intro 27807
mp 27747 2981 27808
intro 27809
mp 27772 27797 27810
intro 27811
dne 27812
intro 27813
intro 27814
gen 27815
mp 27750 2981 27816
= 8 27738
imp 27818 89
all 27819
imp 27820 89
spec 21325 1 21326
spec 22938 27031 27822
mp 121 27823 2981
spec 274 1 2981
spec 273 6 27825
mp 27765 27826 27769
mp 27821 27824 27827
mp 27754 27817 27828
intro 27829
mp 27757 27771 27830
intro 27831
mp 27760 27761 27832
intro 27833
intro 27834
mp 121 2981 2981
intro 27836
intro 27837
mp 288 2981 27838
intro 27839
dne 27840
mp 121 27835 27841
intro 27842
mp 286 2981 2981
intro 27844
intro 27845
mp 288 2981 27846
intro 27847
dne 27848
mp 286 27843 27849
intro 27850
mp 289 2981 2981
intro 27852
intro 27853
mp 291 2981 27854
intro 27855
dne 27856
mp 289 27851 27857
intro 27858
mp 291 2981 21466
intro 27860
dne 27861
mp 244 27859 27862
intro 27863
mp 292 27864 2981
mp 27737 2981 27865
intro 27866
gen 27867
mp 294 2981 27868
intro 27869
dne 27870
intro 27871
gen 27872
mp 27668 27721 27873
gen 27874
mp 297 27655 27875
intro 27876
+ 23407 1
= 27878 69
imp 27879 89
all 27880
imp 27881 89
= 25 23407
imp 27883 89
all 27884
imp 27885 89
= 113 24159
imp 27887 89
all 27888
imp 27889 89
+ 24159 1
= 27891 5
imp 27892 89
all 27893
imp 27894 89
imp 27895 121
imp 27890 27896
spec 22939 7881 22940
spec 27897 59 27898
= 5 7881
spec 22795 7881 22796
= 1 23407
refl 7881
law 27903
subst 27902 7881 5 23425 27904
mp 27900 27901 27905
mp 27886 27899 27906
= 27891 148
imp 27908 89
all 27909
imp 27910 89
imp 244 27911
imp 3159 27912
= 147 24170
imp 27914 89
all 27915
imp 27916 89
imp 108 27917
imp 7240 27918
all 27919
= 2755 112
imp 27921 89
all 27922
imp 27923 89
+ 8055 1
= 27925 148
imp 27926 89
all 27927
imp 27928 89
imp 108 27929
imp 27924 27930
all 27931
all 27932
spec 157 5 2981
spec 27933 5 27934
spec 27920 51 27935
spec 27913 1 27936
mp 7617 27937 21499
mp 244 27938 2981
mp 27882 27907 27939
intro 27940
gen 27941
gen 27942
mp 275 27877 27943
intro 27944
+ 14692 1
= 27946 1649
imp 27947 89
all 27948
imp 27949 89
= 10654 18
imp 27951 89
all 27952
imp 27953 89
imp 27954 22936
all 27955
spec 166 5 2981
spec 27956 1 27957
spec 164 51 27958
= 169 1649
imp 27960 89
all 27961
imp 27962 89
= 27946 168
imp 27964 89
all 27965
imp 27966 89
+ 4764 1
= 27968 298
imp 27969 89
all 27970
imp 27971 89
= 27968 5
imp 27973 89
all 27974
imp 27975 89
imp 13820 27976
imp 27972 27977
+ 4769 1
= 27979 17
imp 27980 89
all 27981
imp 27982 89
= 27979 5
imp 27984 89
all 27985
imp 27986 89
imp 108 27987
imp 27983 27988
all 27989
spec 125 1649 2981
spec 27990 6 27991
spec 27978 14798 27992
= 1649 6
imp 14693 27976
spec 110 1649 2981
spec 27995 6 27996
subst 27604 6 4753 25833 27606
subst 14693 4753 6 27998 25819
mp 27994 27997 27999
mp 27967 27993 28000
= 7 1649
imp 28002 89
all 28003
imp 28004 89
= 680 168
imp 28006 89
all 28007
imp 28008 89
imp 186 13820
imp 28009 28010
spec 13825 193 13826
spec 28011 14798 28012
mp 173 28013 2981
= 193 14798
imp 25843 186
spec 110 193 2981
spec 28016 14798 28017
subst 25846 14798 231 25845 25858
subst 25843 231 14798 28019 25860
mp 28015 28018 28020
mp 28005 28014 28021
mp 27963 28001 28022
mp 27950 27959 28023
intro 28024
gen 28025
gen 28026
mp 268 27945 28027
intro 28028
= 11665 363
imp 28030 89
all 28031
imp 28032 89
* 112 64
= 28034 69
spec 28031 64 2981
* 127 8050
= 28037 1
* 253 5
* 24170 17
= 28040 11929
refl 28039
law 28042
subst 28041 253 17 2981 28043
= 1 28040
spec 11650 1 11651
spec 24205 5 28046
subst 28045 28039 28034 28047 28043
subst 28038 28039 69 28044 28048
mp 28035 28036 28049
intro 28050
mp 28033 2981 28051
intro 28052
gen 28053
mp 256 2981 28054
intro 28055
dne 28056
intro 28057
gen 28058
gen 28059
gen 28060
mp 265 28029 28061
intro 28062
+ 18654 1
= 28064 69
imp 28065 89
all 28066
imp 28067 89
= 231 18654
imp 28069 89
all 28070
imp 28071 89
= 28064 5
imp 28073 89
all 28074
imp 28075 89
imp 28076 244
imp 28072 28077
spec 27702 18654 27703
spec 28078 59 28079
= 51 18654
= 51 1
imp 28082 244
spec 110 51 2981
spec 28083 18654 28084
= 1 18654
refl 18654
law 28087
subst 28086 18654 51 18732 28088
mp 28081 28085 28089
mp 28072 28080 28090
= 28064 148
imp 28092 89
all 28093
imp 28094 89
imp 244 28095
imp 508 28096
= 22987 24170
imp 28098 89
all 28099
imp 28100 89
imp 108 28101
imp 374 28102
all 28103
spec 23002 5 23003
spec 28104 51 28105
spec 28097 1 28106
mp 240 28107 2981
mp 244 28108 2981
mp 28068 28091 28109
intro 28110
intro 28111
gen 28112
gen 28113
mp 252 28063 28114
intro 28115
imp 97 235
spec 175 0 2981
spec 28117 1 28118
mp 97 28119 5602
gen 28120
mp 236 28116 28121
intro 28122
imp 117 89
= 221 220
* 112 193
= 220 28126
imp 28127 6563
imp 2475 28128
= 28126 221
= 112 5
imp 28130 28131
imp 22936 28132
all 28133
spec 226 5 2981
spec 28134 17 28135
spec 28129 1 28136
imp 27729 378
spec 206 17 2981
spec 28138 5 28139
mp 28124 28140 2981
mp 390 28137 28141
* 112 6
= 1 28143
refl 220
law 28145
subst 28144 220 221 2981 28146
mp 28125 28142 28147
subst 7179 5 17 28148 7433
mp 37 2981 28149
intro 28150
= 28126 220
imp 28152 6561
imp 132 28153
* 127 193
= 28155 221
= 127 5
imp 28156 28157
imp 21322 28158
all 28159
spec 226 17 2981
spec 28160 5 28161
spec 28154 1 28162
mp 117 28163 2981
mp 222 28164 2981
mp 37 2981 28165
intro 28166
mp 28124 28151 28167
intro 28168
dne 28169
intro 28170
gen 28171
gen 28172
gen 28173
mp 230 28123 28174
intro 28175
= 27031 0
= 127 128
= 1 4774
refl 4772
law 28180
subst 28179 4772 112 4778 28181
subst 28178 0 1 5638 28182
subst 8041 113 17 2981 28183
intro 28184
= 27600 0
= 11918 0
imp 28187 191
spec 218 64 2981
spec 28188 1 28189
+ 8050 5
= 28191 1
= 1 27738
mulS 1 5
law 28194
refl 27031
law 28196
subst 28193 27031 27600 28195 28197
subst 28192 27031 0 2981 28198
mp 28186 28190 28199
mp 191 28185 28200
intro 28201
+ 28143 27031
+ 28143 0
= 28203 28204
+ 1 27738
= 28206 18741
= 27738 0
imp 28207 28208
+ 1 27743
= 28210 13
= 27743 5
imp 28211 28212
all 28213
spec 46 27031 2981
spec 28214 0 28215
spec 28209 28143 28216
* 127 168
+ 28218 27738
= 28219 1
* 113 6
* 10653 168
= 28222 1
* 17 6
* 112 168
= 28225 1
+ 28218 0
= 1 28227
add0 28143
law 28229
refl 28204
law 28231
subst 28228 28204 28143 28230 28232
= 1 28218
refl 28143
law 28235
subst 28234 28143 28224 2981 28236
subst 28226 28143 28204 28233 28237
* 1 168
= 28222 28239
refl 28221
law 28241
subst 28240 113 17 2981 28242
subst 28223 28224 28204 28238 28243
+ 11152 112
+ 64 28245
+ 1 28246
= 1 28222
* 15739 4753
+ 5 127
* 28250 15726
= 28251 1
+ 1 64
+ 28253 28245
+ 26070 1
+ 5 11918
= 28255 28256
spec 22 64 23355
spec 28257 28245 28258
* 1 4753
* 112 4753
+ 28260 28261
* 5 15726
* 127 15726
+ 28263 28264
= 28265 1
+ 28253 28261
+ 26070 28264
= 28268 28255
= 28264 1
+ 112 11152
spec 4766 11152 4767
+ 24159 148
* 127 51
+ 28274 146
= 28275 1
+ 112 148
+ 127 146
= 28278 128
refl 28277
law 28280
subst 28279 148 11152 24661 28281
= 28275 26375
spec 53 112 2981
refl 28273
law 28285
subst 28283 24159 112 28284 28286
subst 28276 28277 28271 28282 28287
* 127 231
+ 28274 11665
= 28289 28290
spec 26148 51 26149
spec 28291 5 28292
subst 28270 28273 28271 28288 28293
subst 28270 28271 28245 28272 28294
refl 28267
law 28296
subst 28269 28261 28245 28295 28297
+ 1 28264
= 28265 28299
= 28263 1
+ 52 64
+ 7881 8050
+ 1 8050
= 28303 28304
refl 28302
law 28306
subst 28305 52 1 7884 28307
spec 23467 5 23468
subst 28301 28302 28253 28308 28309
refl 28262
law 28311
subst 28300 28260 28253 28310 28312
subst 28266 28267 28254 28298 28313
* 28250 1
+ 59 11665
= 28315 28316
spec 79 112 23478
spec 28317 4753 28318
subst 28252 28262 28254 28314 28319
subst 28252 28254 28247 28259 28320
* 15739 6
* 28250 168
= 28323 28315
refl 28322
law 28325
subst 28324 6 4753 25833 28326
spec 4766 1 4767
subst 28240 113 15739 28328 28242
subst 28223 28322 28249 28327 28329
subst 28223 28249 28247 28321 28330
subst 28248 28221 28247 28331 28242
+ 28245 28253
+ 11198 127
+ 28334 26070
= 28335 1
+ 64 112
+ 1 28337
+ 11152 28338
+ 8050 127
+ 5 28340
+ 11198 28341
= 28342 1
+ 11152 28337
+ 1 28344
+ 11198 28340
+ 5 28346
= 28347 8
+ 11198 11918
+ 8050 25270
= 28349 28350
spec 26267 64 26268
spec 28351 112 28352
refl 28345
law 28354
subst 28348 28344 28246 28353 28355
spec 26267 1 26268
spec 25272 28337 28357
subst 28343 28345 28247 28356 28358
+ 112 28253
+ 11152 28360
+ 127 26070
+ 11198 28362
= 28363 25270
= 28362 1
+ 112 64
+ 1 28366
+ 127 8050
+ 5 28368
= 28369 8
spec 4766 64 4767
refl 28367
law 28372
subst 28370 28366 28337 28371 28373
spec 23784 64 23785
subst 28365 28367 28338 28374 28375
refl 28361
law 28377
subst 28364 28360 28338 28376 28378
+ 28334 1
+ 11198 128
= 28380 28381
+ 11154 5
+ 28383 1
= 28384 26263
all 28385
spec 23 11152 2981
spec 28386 112 28387
spec 28382 28253 28388
subst 28336 28361 28339 28379 28389
subst 28336 28339 28247 28359 28390
+ 28245 27031
+ 28334 27738
= 28393 28380
= 27738 1
= 27738 59
subst 28396 6 4753 25833 28197
subst 28395 28260 28253 28310 28397
refl 28392
law 28399
subst 28394 27031 28253 28398 28400
= 28219 28206
= 28218 1
= 28218 11665
subst 28404 6 4753 25833 28236
subst 28403 28261 28245 28295 28405
refl 28203
law 28407
subst 28402 28143 28245 28406 28408
subst 28220 28392 28333 28401 28409
subst 28220 28333 28247 28391 28410
subst 28220 28247 28221 28332 28411
subst 28220 28221 28204 28244 28412
mp 28205 28217 28413
mp 28177 28202 28414
mp 6561 2981 28415
intro 28416
gen 28417
mp 116 2981 28418
intro 28419
dne 28420
intro 28421
intro 28422
gen 28423
gen 28424
gen 28425
mp 227 28176 28426
intro 28427
+ 5 193
= 28429 0
= 193 0
imp 28430 28431
imp 217 28432
all 28433
= 18741 0
imp 28435 1660
ind 217
mp 28436 28437 14654
= 9 0
nz 8
law 28440
= 785 1
+ 17 6
= 1 28443
addS 5 1
law 28445
refl 28429
law 28447
subst 28444 28429 9 28446 28448
subst 28442 28429 0 2981 28449
mp 28439 28441 28450
intro 28451
dne 28452
intro 28453
intro 28454
gen 28455
mp 28434 28438 28456
gen 28457
mp 219 28428 28458
intro 28459
spec 18332 1 18333
mp 108 28461 2981
mp 187 28462 2981
mp 186 14660 28463
mp 204 28464 2981
mp 7612 14656 28465
intro 28466
dne 28467
intro 28468
intro 28469
gen 28470
gen 28471
mp 215 28460 28472
intro 28473
spec 2468 1 2981
= 6660 1
= 1 133
refl 135
law 28478
subst 28477 135 17 2981 28479
subst 6581 17 135 28480 6583
= 6660 128
+ 51 15739
+ 112 193
+ 127 6
= 1 28485
= 28485 1
+ 112 231
+ 127 4753
= 28489 1
+ 51 113
+ 51 10653
= 28492 231
refl 28491
law 28494
subst 28493 113 15739 28328 28495
spec 4800 1 4806
subst 28490 28491 28483 28496 28497
= 28485 128
refl 28484
law 28500
subst 28499 193 231 25860 28501
subst 28487 28488 28483 28498 28502
subst 28486 28484 28483 28503 28501
+ 4747 1
+ 4749 5
= 28506 1
spec 4752 1 4759
subst 28507 28491 28483 28496 28508
= 6660 13
refl 680
law 28511
subst 28510 298 4747 4788 28512
subst 28476 28505 28483 28509 28513
subst 28476 28483 28484 28504 28514
subst 28482 193 5 26585 28515
subst 28476 135 17 28481 28516
mp 2433 28475 28517
intro 28518
mp 2470 2981 28519
intro 28520
gen 28521
mp 196 5651 28522
intro 28523
dne 28524
mp 2436 2981 28525
intro 28526
= 112 113
= 1 4772
refl 7647
law 28530
subst 28529 7647 17 26215 28531
subst 28528 0 1 5638 28532
subst 6565 25 5 2981 28533
mp 37 2981 28534
intro 28535
dne 28536
mp 2436 2981 28537
intro 28538
mp 192 28527 28539
intro 28540
dne 28541
mp 2436 2981 28542
intro 28543
gen 28544
mp 107 2981 28545
intro 28546
dne 28547
intro 28548
intro 28549
gen 28550
gen 28551
mp 211 28474 28552
intro 28553
imp 2076 6466
all 28555
imp 206 28556
all 28557
imp 97 89
imp 28559 5569
all 28560
ind 206
mp 97 2981 5602
intro 28563
dne 28564
intro 28565
gen 28566
mp 28561 28562 28567
spec 175 1 2981
spec 174 17 28569
spec 28138 1 2981
imp 650 19959
spec 175 17 2981
spec 28572 1 28573
mp 121 28574 2981
subst 3568 193 5 26585 28575
mp 2436 2981 28576
intro 28577
mp 287 28571 28578
mp 279 28570 28579
subst 27725 193 5 26585 28580
mp 5457 2981 28581
intro 28582
gen 28583
mp 196 5651 28584
intro 28585
dne 28586
mp 6466 2981 28587
intro 28588
spec 97 6 2981
subst 6522 0 1 5638 28590
mp 6466 2981 28591
intro 28592
mp 192 28589 28593
intro 28594
dne 28595
intro 28596
gen 28597
intro 28598
gen 28599
mp 28558 28568 28600
mp 207 28554 28601
intro 28602
imp 28431 89
= 6 193
imp 28605 89
all 28606
imp 28607 89
imp 28604 28608
imp 198 28609
all 28610
imp 1660 89
= 0 193
imp 28613 89
all 28614
imp 28615 89
imp 28612 28616
ind 198
mp 1660 2981 5605
intro 28619
dne 28620
intro 28621
mp 28617 28618 28622
= 193 193
spec 28606 1 2981
refl 193
law 28626
mp 28624 28625 28627
intro 28628
intro 28629
intro 28630
gen 28631
mp 28611 28623 28632
mp 199 28603 28633
intro 28634
spec 110 1 2981
spec 109 5 28636
subst 7179 5 1 2981 7433
mp 3428 28637 28638
mp 204 14661 28639
mp 7612 14656 28640
intro 28641
intro 28642
gen 28643
gen 28644
mp 190 28635 28645
intro 28646
nz 1
law 28648
= 28429 7645
+ 1 6
= 28651 18741
= 6 0
imp 28652 28653
+ 1 168
= 28655 13
= 168 5
imp 28656 28657
all 28658
spec 46 193 2981
spec 28659 0 28660
spec 28654 5 28661
= 28443 1
= 1 7647
refl 7645
law 28665
subst 28664 7645 5 7876 28666
subst 25804 5 7645 28667 2981
+ 17 4753
= 28669 1
spec 15730 1 15736
subst 28670 4755 25801 25811 28671
= 28443 25
subst 28673 193 231 25860 28448
subst 28663 24755 25801 28672 28674
subst 28663 25801 7 25838 28675
subst 28663 7 7645 28668 28676
mp 28650 28662 28677
mp 28431 28649 28678
mp 89 2981 28679
intro 28680
gen 28681
mp 179 2981 28682
intro 28683
dne 28684
intro 28685
gen 28686
mp 182 28647 28687
intro 28688
spec 28007 1 2981
+ 298 5
= 28691 193
refl 25
law 28693
subst 15269 25 5 2981 28694
subst 7179 5 25 28695 7433
= 28691 1
+ 51 42
s 25
= 1 4389
= 4389 1
+ 42 51
+ 5 112
+ 28703 51
= 28704 1
+ 1 15726
spec 24756 17 24758
+ 1 14692
+ 5 4764
= 28709 8
refl 28708
law 28711
subst 28710 14692 15726 15742 28712
+ 28703 1
= 28714 15732
spec 22 17 23355
spec 28715 51 28716
subst 28705 28708 28706 28713 28717
subst 28705 28706 28698 28707 28718
s 42
= 1 28704
+ 42 0
s 28722
+ 28703 0
s 28724
= 28725 193
add0 42
law 28727
refl 28723
law 28729
subst 28726 28722 42 28728 28730
addS 42 0
law 28732
subst 28705 28723 28720 28731 28733
refl 28702
law 28735
subst 28721 28702 28720 28734 28736
= 4389 193
spec 15740 1 15741
refl 28699
law 28740
subst 28738 25 42 28739 28741
subst 28701 28720 28702 28737 28742
subst 28701 28702 28698 28719 28743
subst 28700 28699 28698 28744 28741
+ 4747 5
= 28746 1
+ 51 135
= 28748 231
refl 15729
law 28750
subst 28749 25 42 28739 28751
= 28505 28491
spec 4757 17 4758
spec 28753 1 28754
subst 28747 15729 28698 28752 28755
= 28691 13
refl 169
law 28758
subst 28757 168 15726 26223 28759
subst 28697 25812 28698 28756 28760
subst 28697 28698 28699 28745 28761
subst 28692 25 5 28696 28762
mp 170 28690 28763
intro 28764
mp 28009 2981 28765
intro 28766
gen 28767
mp 107 2981 28768
intro 28769
dne 28770
intro 28771
gen 28772
gen 28773
mp 176 28689 28774
intro 28775
spec 130 1 2981
+ 113 5
= 28778 18
= 10654 113
= 10653 112
imp 28780 28781
= 21044 8
= 21043 5
imp 28783 28784
all 28785
spec 40 113 2981
spec 28786 17 28787
spec 28782 5 28788
+ 10653 17
= 28790 1
+ 1 28703
+ 133 5
= 1 28793
= 28793 1
+ 2995 5
= 28796 1
+ 5 15739
spec 32 112 23641
+ 17 10653
= 28800 25
refl 15732
law 28802
subst 28801 113 15739 28328 28803
+ 2995 1
+ 17 128
= 28805 28806
spec 15756 112 15757
spec 28807 1 28808
subst 28797 15732 28798 28804 28809
subst 28797 28798 28792 28799 28810
= 28793 13
spec 4766 5 4767
refl 159
law 28814
subst 28812 135 28703 28813 28815
subst 28795 28714 28792 28811 28816
subst 28794 159 28792 28817 28815
+ 15739 5
+ 28250 17
= 28820 1
+ 1 135
+ 5 133
= 28823 8
refl 28822
law 28825
subst 28824 135 28703 28813 28826
+ 28250 1
= 28828 23783
spec 22 112 23355
spec 28829 5 28830
subst 28821 28822 28792 28827 28831
= 28790 42
refl 28778
law 28834
subst 28833 113 15739 28328 28835
subst 28791 28819 28792 28832 28836
subst 28791 28792 159 28818 28837
subst 28791 159 18 2981 28838
mp 28779 28789 28839
mp 114 28777 28840
intro 28841
mp 132 2981 28842
intro 28843
gen 28844
mp 162 2981 28845
intro 28846
dne 28847
intro 28848
gen 28849
gen 28850
gen 28851
mp 167 28776 28852
intro 28853
+ 11654 1
= 28855 146
imp 28856 89
all 28857
imp 28858 89
+ 11656 1
= 28860 11654
imp 28861 89
all 28862
imp 28863 89
+ 11152 11665
+ 11654 28865
= 28866 146
spec 28862 28865 2981
+ 11198 64
+ 11656 28869
= 28870 8084
= 1 23216
refl 490
law 28873
subst 28872 490 127 2981 28874
subst 13189 127 490 28875 13327
* 23216 5
+ 11198 28877
+ 11656 28878
* 23216 1
= 28879 28880
= 1 10653
refl 113
law 28883
subst 28882 113 17 2981 28884
subst 6581 17 113 28885 6583
= 28879 1
+ 11152 11154
+ 11694 28888
+ 64 28889
* 490 113
* 23216 10653
= 1 28892
= 28892 1
+ 5 379
* 28895 15739
+ 17 527
* 28897 28250
= 28898 1
+ 64 11152
+ 11694 11154
+ 28900 28901
+ 8050 11198
+ 9081 11171
+ 28903 28904
= 28905 1
+ 11152 28901
+ 64 28907
+ 11198 28904
+ 8050 28909
= 28910 11918
+ 11198 23290
+ 9081 25270
= 28912 28913
spec 26267 11694 26268
spec 28914 11154 28915
refl 28908
law 28917
subst 28911 28907 28889 28916 28918
+ 28903 1
= 28920 28350
spec 12830 11152 12831
spec 28921 28901 28922
subst 28906 28908 28890 28919 28923
* 5 15739
* 379 15739
+ 28925 28926
* 17 28250
* 527 28250
+ 28928 28929
= 28930 1
+ 28900 28926
+ 28903 28929
= 28933 28920
= 28929 1
+ 11702 11654
+ 9089 11656
= 28937 1
+ 11694 11654
+ 9081 11656
= 28940 23290
refl 28939
law 28942
subst 28941 11654 11154 11659 28943
+ 1 11656
= 28937 28945
refl 28936
law 28947
subst 28946 11702 11694 11707 28948
subst 28938 28939 28901 28944 28949
* 527 8
+ 9089 8033
= 28951 28952
spec 11782 1 11783
spec 28953 112 28954
subst 28935 28936 28901 28950 28955
refl 28932
law 28957
subst 28934 28926 28901 28956 28958
+ 1 28929
= 28930 28960
= 28928 1
+ 59 11152
+ 69 11198
= 28964 26092
refl 28963
law 28966
subst 28965 59 64 11932 28967
spec 72 112 12352
subst 28962 28963 28900 28968 28969
refl 28927
law 28971
subst 28961 28925 28900 28970 28972
subst 28931 28932 28902 28959 28973
* 28897 1
+ 70 8033
= 28975 28976
spec 11966 379 11967
spec 28977 15739 28978
subst 28899 28927 28902 28974 28979
subst 28899 28902 28890 28924 28980
* 28895 113
* 28897 10653
= 28983 28975
refl 28982
law 28985
subst 28984 113 15739 28328 28986
* 1 10653
= 28892 28988
spec 4813 5 4814
refl 28891
law 28991
subst 28989 490 28895 28990 28992
subst 28894 28982 28896 28987 28993
subst 28894 28896 28890 28981 28994
subst 28893 28891 28890 28995 28992
+ 11694 11152
+ 64 28997
+ 11154 28998
+ 9081 11198
+ 8050 29000
+ 11171 29001
= 29002 1
+ 11154 28997
+ 64 29004
+ 11171 29000
+ 8050 29006
= 29007 11918
= 29006 1
+ 11154 11152
+ 11694 29010
+ 11171 11198
+ 9081 29012
= 29013 23290
+ 11171 1
+ 1 11171
= 29015 29016
spec 15 11154 2981
spec 29017 11152 29018
refl 29011
law 29020
subst 29014 29010 28888 29019 29021
+ 11171 23290
+ 9081 29015
= 29023 29024
+ 11192 8
+ 11192 1
+ 5 29027
= 29026 29028
all 29029
spec 34 11154 2981
spec 29030 11694 29031
spec 29025 11152 29032
subst 29009 29011 28889 29022 29033
refl 29005
law 29035
subst 29008 29004 28889 29034 29036
+ 11171 11918
+ 8050 29015
= 29038 29039
spec 29030 64 29031
spec 29040 28997 29041
subst 29003 29005 28890 29037 29042
* 490 1
+ 11152 29044
+ 11154 29045
+ 11171 28878
= 29047 29015
= 28878 1
+ 64 11694
+ 11152 29050
+ 8050 9081
+ 11198 29052
= 29053 1
+ 11152 11694
+ 64 29055
+ 11198 9081
+ 8050 29057
= 29058 11918
spec 26093 11694 26094
refl 29056
law 29061
subst 29059 29055 28997 29060 29062
spec 28351 11694 28352
subst 29054 29056 28998 29063 29064
= 28878 25270
= 28877 1
* 28895 1
* 28897 5
= 29069 1
+ 59 11702
+ 69 9089
= 29072 1
+ 64 11702
+ 8050 9089
= 29075 11918
refl 29074
law 29077
subst 29076 11702 11694 11707 29078
= 29072 12366
refl 29071
law 29081
subst 29080 59 64 11932 29082
subst 29073 29074 29050 29079 29083
spec 28977 1 28978
subst 29070 29071 29050 29084 29085
= 28877 64
refl 29044
law 29088
subst 29087 490 28895 28990 29089
subst 29067 29068 29050 29086 29090
refl 29045
law 29092
subst 29066 29044 29050 29091 29093
subst 29049 29051 28998 29065 29094
refl 29046
law 29096
subst 29048 29045 28998 29095 29097
+ 1 28878
= 28879 29099
+ 11654 29045
refl 29101
law 29102
subst 29100 11654 11154 11659 29103
subst 28887 29046 28999 29098 29104
subst 28887 28999 28890 29043 29105
subst 28887 28890 28891 28996 29106
subst 28881 113 17 28886 29107
subst 28871 490 127 28876 29108
mp 28867 28868 29109
intro 29110
mp 28864 2981 29111
intro 29112
gen 29113
mp 116 2981 29114
intro 29115
dne 29116
mp 28859 2981 29117
intro 29118
gen 29119
mp 131 2981 29120
intro 29121
dne 29122
intro 29123
intro 29124
gen 29125
gen 29126
gen 29127
gen 29128
mp 158 28854 29129
intro 29130
+ 1796 1
= 29132 133
imp 29133 89
all 29134
imp 29135 89
+ 6119 1
= 29137 1796
imp 29138 89
all 29139
imp 29140 89
+ 1796 8
= 29142 133
spec 29139 8 2981
+ 6119 18
= 29145 15739
+ 23216 1
= 29145 29147
= 29145 1
+ 5 2747
+ 1 29150
+ 490 113
+ 23216 10653
= 1 29153
= 29153 1
+ 28895 15739
+ 28897 28250
= 29157 1
+ 1 2747
+ 5 29159
spec 32 2747 23641
+ 379 15739
+ 5 29162
+ 527 28250
+ 17 29164
= 29165 25
= 29164 1
+ 1 1796
+ 5 6119
= 29169 8
spec 4813 112 4814
refl 29168
law 29172
subst 29170 1796 2747 29171 29173
+ 527 8
+ 5 1866
= 29175 29176
spec 10195 1 10196
spec 29177 112 29178
subst 29167 29168 29159 29174 29179
refl 29163
law 29181
subst 29166 29162 29159 29180 29182
+ 28897 1
+ 17 1866
= 29184 29185
spec 15756 379 15757
spec 29186 15739 29187
subst 29158 29163 29160 29183 29188
subst 29158 29160 29151 29161 29189
+ 28895 113
+ 28897 10653
= 29192 29184
refl 29191
law 29194
subst 29193 113 15739 28328 29195
+ 1 10653
= 29153 29197
refl 29152
law 29199
subst 29198 490 28895 28990 29200
subst 29155 29191 29156 29196 29201
subst 29155 29156 29151 29190 29202
subst 29154 29152 29151 29203 29200
+ 2747 13
+ 3769 4147
= 29206 1
+ 1 28895
+ 112 29208
+ 5 28897
+ 127 29210
= 29211 1
+ 112 28895
+ 1 29213
+ 127 28897
+ 5 29215
= 29216 8
+ 127 25
= 29218 28806
spec 4804 5 4805
spec 29219 379 29220
refl 29214
law 29222
subst 29217 29213 29150 29221 29223
spec 23784 28895 23785
subst 29212 29214 29151 29224 29225
+ 379 13
+ 112 29227
+ 527 4147
+ 127 29229
= 29230 128
= 29229 1
+ 1 490
+ 5 23216
= 29234 8
refl 29233
law 29236
subst 29235 490 28895 28990 29237
spec 29177 5 29178
subst 29232 29233 29208 29238 29239
refl 29228
law 29241
subst 29231 29227 29208 29240 29242
spec 4821 13 4826
subst 29207 29228 29209 29243 29244
subst 29207 29209 29151 29226 29245
+ 2747 8
+ 3769 18
= 29248 4819
refl 29247
law 29250
subst 29249 8 13 4696 29251
+ 1 18
= 29145 29253
refl 29142
law 29255
subst 29254 1796 2747 29171 29256
subst 29149 29247 29205 29252 29257
subst 29149 29205 29151 29246 29258
subst 29149 29151 29152 29204 29259
subst 29148 113 17 28886 29260
subst 29146 490 127 28876 29261
mp 29143 29144 29262
intro 29263
mp 29141 2981 29264
intro 29265
gen 29266
mp 116 2981 29267
intro 29268
dne 29269
mp 29136 2981 29270
intro 29271
gen 29272
mp 131 2981 29273
intro 29274
dne 29275
intro 29276
intro 29277
gen 29278
gen 29279
gen 29280
gen 29281
mp 145 29131 29282
intro 29283
= 10655 17
spec 27922 8 2981
+ 379 18
= 29287 1
= 29287 13
= 1 21043
subst 29290 10653 112 2981 21156
subst 6009 112 10653 29291 6011
+ 1 28250
+ 21043 5
= 1 29294
= 29294 1
+ 21329 5
= 29297 1
+ 5 4765
spec 32 127 23641
+ 17 490
= 29301 25
spec 12810 1 12811
refl 23783
law 29304
subst 29302 128 4765 29303 29305
+ 21329 1
+ 17 2755
= 29307 29308
spec 15756 127 15757
spec 29309 1 29310
subst 29298 23783 29299 29306 29311
subst 29298 29299 29293 29300 29312
= 29294 13
spec 12810 5 12811
refl 10654
law 29316
subst 29314 10653 28250 29315 29317
subst 29296 28828 29293 29313 29318
subst 29295 10654 29293 29319 29317
+ 127 13
+ 379 4147
= 29322 1
+ 5 21043
= 29324 8
refl 29197
law 29326
subst 29325 10653 28250 29315 29327
all 29177
spec 34 127 2981
spec 29329 1 29330
spec 4803 5 29331
subst 29323 29197 29293 29328 29332
= 29287 2755
refl 10655
law 29335
subst 29334 8 13 4696 29336
subst 29288 29321 29293 29333 29337
subst 29288 29293 10654 29320 29338
subst 29289 10653 112 29292 29339
subst 29288 113 17 28886 29340
mp 29285 29286 29341
intro 29342
mp 27924 2981 29343
intro 29344
gen 29345
mp 116 2981 29346
intro 29347
dne 29348
mp 22936 2981 29349
intro 29350
gen 29351
mp 116 2981 29352
intro 29353
dne 29354
intro 29355
intro 29356
gen 29357
gen 29358
gen 29359
mp 126 29284 29360
intro 29361
= 7645 1
spec 106 0 2981
= 7647 1
subst 29365 5 1 2981 7876
mp 29363 29364 29366
intro 29367
intro 29368
gen 29369
gen 29370
mp 111 29362 29371
intro 29372
= 14798 193
spec 100 51 2981
= 1 6
subst 29376 193 231 25860 28627
subst 1650 231 193 29377 25845
mp 29374 29375 29378
intro 29379
gen 29380
mp 103 29373 29381
intro 29382
spec 95 1 2981
spec 3 1 2981
mp 3 29384 29385
intro 29386
gen 29387
mp 98 29383 29388
intro 29389
= 18741 1
spec 90 0 2981
mp 29391 29392 25850
intro 29393
gen 29394
mp 93 29390 29395
intro 29396
* 69 193
* 17 221
= 29398 29399
imp 84 29400
all 29401
* 1 0
* 5 29403
= 1763 29404
ind 84
* 69 0
= 29407 1
* 5 0
* 17 0
= 29410 70
= 1 29409
mul0 1
law 29413
refl 29403
law 29415
subst 29412 29403 0 29414 29416
refl 29409
law 29418
subst 29411 0 29403 29417 29419
= 1 29410
mul0 5
law 29422
subst 29421 29409 0 29423 29419
subst 5596 29409 29404 29420 29424
mul0 59
law 29426
subst 29408 0 29404 29425 29427
mp 29405 29406 29428
* 363 6
= 29430 1
+ 82 69
* 363 5
+ 29433 363
= 29434 1
+ 83 69
+ 26508 363
= 29437 1
+ 59 5
* 17 29439
+ 69 17
* 112 29441
= 29442 253
= 1 28224
mulS 5 1
law 29445
refl 221
law 29447
subst 29444 221 29439 29446 29448
refl 29440
law 29450
subst 29443 29439 221 29449 29451
= 1 29442
+ 69 1
* 112 29454
+ 26508 253
= 29455 29456
spec 24173 59 24174
spec 29457 5 29458
subst 29453 29440 29436 29459 29451
subst 29438 29440 29399 29452 29460
= 29434 25610
refl 29432
law 29463
subst 29462 82 83 2981 29464
subst 29435 29436 29399 29461 29465
mulS 69 1
law 29467
subst 29431 29432 29399 29466 29468
intro 29469
gen 29470
mp 29402 29429 29471
gen 29472
gen 29473
mp 87 29397 29474
intro 29475
* 2854 5
= 29477 1
* 1 18
* 5 2854
= 29480 1
+ 11929 64
+ 11152 8050
= 29483 1
+ 70 64
+ 148 8050
+ 148 1
= 29486 29487
spec 66 1 2981
spec 65 5 29489
refl 29485
law 29491
subst 29488 64 59 29490 29492
= 29483 28304
spec 65 17 29489
refl 29482
law 29496
subst 29494 11929 70 29495 29497
subst 29484 29485 77 29493 29498
* 5 113
+ 11152 59
= 29500 29501
spec 73 17 23453
spec 29502 5 29503
subst 29481 29482 77 29499 29504
* 2854 1
* 1 2854
= 29506 29507
spec 66 18 2981
spec 29508 1 29509
subst 29478 29479 77 29505 29510
gen 29511
gen 29512
gen 29513
mp 81 29476 29514
intro 29515
* 17 28429
+ 69 220
= 29517 29518
imp 72 29519
all 29520
* 5 18741
+ 59 29409
= 29522 29523
ind 72
* 17 7645
= 29526 1
= 69 1
+ 59 0
+ 69 0
= 29530 29454
refl 29529
law 29532
subst 29531 0 29409 29424 29533
= 1 29530
add0 59
law 29536
subst 29535 29529 59 29537 29533
subst 29528 29529 29523 29534 29538
= 29526 70
refl 29522
law 29541
subst 29540 18741 1 25850 29542
subst 29527 59 29523 29539 29543
mp 29524 29525 29544
* 112 28443
= 29546 1
* 17 9
* 112 785
= 29549 1
+ 68 17
* 112 18
+ 29552 112
= 29553 1
+ 71 17
+ 363 148
+ 29556 112
= 29557 1
+ 70 17
+ 69 29559
+ 148 112
+ 363 29561
+ 363 1
= 29562 29563
mulS 17 1
law 29565
subst 28144 220 29559 29566 28146
refl 29560
law 29568
subst 29564 29559 220 29567 29569
+ 29556 1
+ 363 29487
= 29571 29572
+ 13004 5
+ 29574 1
+ 13004 8
= 29575 29576
all 29577
spec 23 69 2981
spec 29578 70 29579
spec 29573 17 29580
subst 29558 29560 29518 29570 29581
= 29553 15739
refl 29551
law 29584
subst 29583 68 71 2981 29585
subst 29554 29555 29518 29582 29586
mulS 17 8
law 29588
subst 29550 29551 29518 29587 29589
= 29546 253
refl 29517
law 29592
subst 29591 28429 9 28446 29593
subst 29547 29548 29518 29590 29594
intro 29595
gen 29596
mp 29521 29545 29597
gen 29598
gen 29599
mp 75 29516 29600
intro 29601
= 221 27366
imp 65 29603
all 29604
= 29403 48
ind 65
= 29409 1
* 0 5
= 1 29609
spec 49 1 2981
refl 48
law 29612
subst 29610 48 0 29611 29613
subst 29608 0 48 29614 29414
mp 29606 29607 29615
= 28224 1
= 29441 1
+ 64 5
= 1 18348
spec 62 1 2981
spec 61 5 29621
refl 27366
law 29623
subst 29620 27366 29619 29622 29624
= 29441 42
refl 29439
law 29627
subst 29626 59 64 2981 29628
subst 29618 29619 27366 29625 29629
subst 29617 29439 27366 29630 29446
intro 29631
gen 29632
mp 29605 29616 29633
gen 29634
mp 67 29602 29635
intro 29636
* 6 193
+ 221 193
= 29638 29639
imp 61 29640
all 29641
+ 29403 0
= 27489 29643
ind 61
= 27493 1
+ 29409 0
= 1 29647
add0 29403
law 29649
refl 29643
law 29651
subst 29648 29643 29403 29650 29652
subst 5596 29403 29643 29653 29417
subst 29646 0 29643 29654 27497
mp 29644 29645 29655
* 168 6
= 29657 1
+ 1067 168
= 29659 1
+ 60 6
+ 69 5
+ 29662 168
= 29663 1
+ 60 5
s 29665
+ 29662 17
s 29667
= 29668 1
+ 29439 1
s 29670
+ 29441 5
s 29672
= 29673 1
+ 29439 193
+ 29441 6
= 29676 28651
refl 29675
law 29678
subst 29677 29439 221 29449 29679
= 1 29676
addS 29439 1
law 29682
subst 29681 29675 29671 29683 29679
subst 29674 29675 29639 29680 29684
= 29668 193
+ 29662 1
+ 29454 5
= 29687 29688
+ 460 1
+ 29563 5
= 29690 29691
all 29692
spec 29 59 2981
spec 29693 1 29694
spec 29689 5 29695
refl 29666
law 29697
subst 29686 29665 29670 29696 29698
subst 29669 29671 29639 29685 29699
addS 60 5
law 29701
subst 29664 29666 29639 29700 29702
= 29659 28655
subst 29704 58 60 2981 27613
subst 29660 29661 29639 29703 29705
mulS 6 1
law 29707
subst 29658 27611 29639 29706 29708
intro 29709
gen 29710
mp 29642 29656 29711
gen 29712
mp 63 29637 29713
intro 29714
* 51 193
= 29716 193
imp 56 29717
all 29718
* 51 0
= 29720 0
ind 56
mul0 51
law 29723
mp 29721 29722 29724
* 51 6
= 29726 1
+ 55 51
+ 732 51
= 29729 1
+ 55 0
s 29731
+ 732 0
s 29733
= 29734 1
s 55
= 733 193
refl 29736
law 29738
subst 29737 55 1 2981 29739
= 29734 193
add0 55
law 29742
refl 29732
law 29744
subst 29741 29731 55 29743 29745
subst 29735 29736 193 29740 29746
addS 55 0
law 29748
subst 29730 29732 193 29747 29749
mulS 51 1
law 29751
subst 29727 29728 193 29750 29752
intro 29753
gen 29754
mp 29719 29725 29755
mp 57 29715 29756
intro 29757
= 7881 1
+ 29403 1
+ 29409 5
= 29761 1
= 29761 13
refl 29760
law 29764
subst 29763 29403 0 29414 29765
subst 29762 2 1 29385 29766
mulS 1 0
law 29768
subst 29759 29760 1 29767 29769
gen 29770
mp 54 29758 29771
intro 29772
* 0 193
= 29774 0
imp 49 29775
all 29776
* 0 0
= 29778 0
ind 49
mul0 0
law 29781
mp 29779 29780 29782
* 0 6
= 29784 1
+ 48 0
+ 29609 0
= 29787 1
add0 48
law 29789
subst 29788 48 0 2981 29790
mulS 0 1
law 29792
subst 29785 29786 0 29791 29793
intro 29794
gen 29795
mp 29777 29783 29796
mp 50 29773 29797
intro 29798
= 113 25
imp 29800 6561
= 128 8
imp 29802 28157
all 29803
spec 40 17 2981
spec 29804 5 29805
spec 29801 1 29806
= 135 1
= 28703 1
spec 14 5 25844
subst 29809 13 8 29810 2981
subst 29808 42 8 29811 28739
mp 36 29807 29812
intro 29813
gen 29814
gen 29815
gen 29816
mp 47 29799 29817
intro 29818
+ 17 193
= 29820 28429
imp 29821 37
imp 38 29822
all 29823
= 7645 18741
imp 29825 104
ind 38
subst 29365 18741 1 25850 2981
subst 7285 7645 1 29828 28667
intro 29829
mp 29826 29827 29830
= 28699 9
inj 25 8
law 29833
+ 112 6
= 29835 1
subst 29836 28429 9 28446 2981
= 1 29835
addS 17 1
law 29839
refl 29820
law 29841
subst 29838 29820 28699 29840 29842
subst 28701 29820 9 29837 29843
mp 29832 29834 29844
mp 36 2981 29845
intro 29846
intro 29847
gen 29848
mp 29824 29831 29849
gen 29850
gen 29851
mp 41 29819 29852
intro 29853
+ 112 18
= 29855 1
+ 2854 5
= 29857 1
+ 4147 1
spec 15754 1 15758
= 29857 13
refl 19
law 29862
subst 29861 18 4147 15763 29863
subst 29858 29859 31 29860 29864
= 1 29857
+ 2854 1
= 29867 24034
spec 10657 5 10658
spec 29868 1 29869
subst 29866 19 20 29870 29863
subst 29856 19 31 29865 29871
gen 29872
gen 29873
gen 29874
mp 35 29854 29875
intro 29876
+ 17 13
+ 135 17
= 1 29879
spec 10657 1 10658
spec 15755 5 29881
refl 26
law 29883
subst 29880 26 29878 29882 29884
= 29855 113
refl 20
law 29887
subst 29886 8 13 4696 29888
subst 29856 29878 26 29885 29889
subst 29858 20 26 29890 29870
gen 29891
gen 29892
gen 29893
mp 30 29877 29894
intro 29895
+ 18 193
+ 17 28429
= 29897 29898
imp 21 29899
all 29900
+ 8 0
+ 5 18741
= 29902 29903
ind 21
+ 18 0
= 29906 1
= 18 25
= 1 7645
refl 18741
law 29910
subst 29909 18741 1 25850 29911
subst 29908 1 18741 29912 4698
add0 8
law 29914
subst 29907 8 29903 29913 29915
mp 29904 29905 29916
+ 2854 6
= 29918 1
s 19
s 29857
= 29921 1
s 20
s 29855
= 29924 1
+ 17 9
+ 112 785
= 29927 113
refl 29926
law 29929
subst 29928 9 28429 28449 29930
= 1 29927
addS 17 8
law 29933
subst 29932 29926 29923 29934 29930
subst 29925 29926 29898 29931 29935
= 29921 193
refl 29920
law 29938
subst 29937 19 20 2981 29939
subst 29922 29923 29898 29936 29940
addS 18 1
law 29942
subst 29919 29920 29898 29941 29943
intro 29944
gen 29945
mp 29901 29917 29946
gen 29947
gen 29948
mp 24 29896 29949
intro 29950
= 28429 25796
imp 14 29952
all 29953
= 18741 2
ind 14
= 1 14253
refl 2
law 29958
subst 29957 2 1 29385 29959
subst 29363 1 2 29960 25850
mp 29955 29956 29961
s 13
= 1 25799
spec 11 1 2981
spec 10 5 29965
subst 29964 25796 29963 29966 25862
= 785 193
refl 9
law 29969
subst 29968 8 13 2981 29970
subst 28442 29963 25796 29967 29971
subst 28663 9 25796 29972 28446
intro 29973
gen 29974
mp 29954 29962 29975
gen 29976
mp 16 29951 29977
intro 29978
+ 6 193
s 28429
= 29980 29981
imp 10 29982
all 29983
+ 193 0
= 29985 25847
ind 10
+ 6 0
= 29988 1
subst 28605 1 18741 29912 28627
add0 193
law 29991
subst 29989 193 25847 29990 29992
mp 29986 29987 29993
+ 168 6
= 29995 1
s 7
s 25802
= 29998 1
s 9
s 785
= 30001 193
refl 30000
law 30003
subst 30002 9 28429 28449 30004
= 29998 193
refl 29997
law 30007
subst 30006 7 9 2981 30008
subst 29999 30000 29981 30005 30009
addS 6 1
law 30011
subst 29996 29997 29981 30010 30012
intro 30013
gen 30014
mp 29984 29994 30015
gen 30016
mp 12 29979 30017
intro 30018
+ 0 193
= 30020 193
imp 3 30021
all 30022
+ 0 0
= 30024 0
ind 3
mp 30025 30026 7547
+ 0 6
= 30028 1
s 2
s 14253
= 30031 193
refl 30030
law 30033
subst 30032 2 1 2981 30034
addS 0 1
law 30036
subst 30029 30030 193 30035 30037
intro 30038
gen 30039
mp 30023 30027 30040
mp 4 30019 30041"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 5 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 7 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = (Nat.succ n2)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ (Nat.succ n10)) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → ((n3 + (Nat.succ 0)) = n4)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ (n5 + n3)) + n8) = n3) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n3 + n8) = (n5 + n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n3 + n8) = (n5 + n3)) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (n5 + n3)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (n5 + n3)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (n5 + n3)) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ (n2 + n3)) + n5) = (Nat.succ n3)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (n2 + n3)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n3) + n5) = (n2 + n3)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n2 + n3)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n2 + n3)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n2 + n3)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n3)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = (Nat.succ n2))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n4))))))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ (Nat.succ n10)) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7))))))))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n7))))))))))) → ((n3 + (Nat.succ 0)) = n4)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → ((((∃ n8 : Nat, (((Nat.succ (n5 + n3)) + n8) = n3)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n3 + n8) = (n5 + n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n3 + n8) = (n5 + n3)) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (n5 + n3))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (n5 + n3)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (n5 + n3)) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n7))))))))))) → (((∃ n5 : Nat, (((Nat.succ (n2 + n3)) + n5) = (Nat.succ n3))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (n2 + n3))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n3) + n5) = (n2 + n3)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n2 + n3))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n2 + n3)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n2 + n3)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n3))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))))))))))))))) :=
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
