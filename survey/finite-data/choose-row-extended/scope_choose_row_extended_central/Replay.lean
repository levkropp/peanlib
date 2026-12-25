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
+ 83 2
= 140 87
imp 141 10
all 142
imp 143 10
+ 92 82
= 14 145
imp 146 10
all 147
imp 148 10
imp 149 10
imp 144 150
imp 151 10
s 33
= 3 153
imp 154 10
all 155
imp 156 10
* 1 4
s 158
= 25 159
imp 160 10
all 161
imp 162 10
v n5
* 2 159
+ 165 14
= 164 166
imp 167 10
all 168
imp 169 10
imp 170 10
imp 163 171
imp 172 10
+ 153 2
= 174 0
imp 175 10
all 176
imp 177 10
= 2 82
imp 178 179
+ 0 2
= 181 33
imp 182 10
all 183
imp 184 10
+ 26 0
v n10
= 186 187
v n15
= 25 189
imp 190 10
all 191
imp 192 10
imp 193 120
all 194
all 195
s 164
+ 197 2
v n13
s 199
* 200 6
s 201
= 198 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 164
= 14 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
imp 215 10
imp 196 216
imp 217 10
imp 218 10
imp 100 219
imp 220 10
imp 221 10
all 222
imp 223 10
imp 224 10
all 225
imp 226 10
v n11
= 25 228
imp 229 10
all 230
imp 231 10
imp 232 120
all 233
all 234
+ 5 2
v n9
s 237
* 238 6
s 239
= 236 240
imp 241 10
all 242
imp 243 10
* 2 240
+ 245 4
= 14 246
imp 247 10
all 248
imp 249 10
imp 250 10
imp 244 251
imp 252 10
imp 253 10
imp 235 254
imp 255 10
imp 256 10
imp 100 257
imp 258 10
imp 259 10
all 260
imp 261 10
imp 262 10
all 263
imp 264 10
= 25 40
imp 266 10
all 267
imp 268 10
imp 269 120
all 270
all 271
s 26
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
imp 272 289
imp 290 10
imp 291 10
imp 100 292
imp 293 10
imp 294 10
all 295
imp 296 10
imp 297 10
all 298
imp 299 10
* 6 2
* 301 4
= 302 14
imp 303 10
imp 300 304
imp 305 10
imp 306 10
imp 265 307
imp 308 10
imp 309 10
imp 227 310
imp 311 10
imp 312 10
imp 188 313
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
imp 185 327
imp 328 10
imp 180 329
imp 330 10
+ 14 6
s 332
+ 333 2
s 1
* 335 4
s 336
= 334 337
imp 338 10
all 339
imp 340 10
* 2 337
+ 342 332
= 164 343
imp 344 10
all 345
imp 346 10
imp 347 10
imp 341 348
imp 349 10
imp 331 350
imp 173 351
imp 157 352
all 353
all 354
all 355
s 5
* 357 6
s 358
= 3 359
imp 360 10
all 361
imp 362 10
* 2 359
+ 364 0
= 14 365
imp 366 10
all 367
imp 368 10
imp 369 10
imp 363 370
imp 371 10
imp 372 10
imp 356 373
imp 374 10
imp 375 10
imp 152 376
imp 377 10
imp 378 10
all 379
imp 380 10
imp 381 10
all 382
imp 383 10
* 6 84
s 385
+ 386 2
= 387 106
imp 388 10
all 389
imp 390 10
+ 111 385
= 4 392
imp 393 10
all 394
imp 395 10
imp 396 10
imp 391 397
imp 398 10
imp 64 399
imp 30 400
all 401
all 402
imp 403 124
imp 404 10
imp 405 10
imp 100 406
imp 407 10
imp 408 10
all 409
imp 410 10
imp 411 10
all 412
imp 413 10
imp 384 414
all 415
all 416
* 83 26
s 418
= 140 419
imp 420 10
all 421
imp 422 10
* 2 419
+ 424 82
= 33 425
imp 426 10
all 427
imp 428 10
imp 429 10
imp 423 430
imp 431 10
* 83 4
s 433
= 140 434
imp 435 10
all 436
imp 437 10
* 2 434
+ 439 82
= 164 440
imp 441 10
all 442
imp 443 10
imp 444 10
imp 438 445
imp 446 10
s 228
= 3 448
imp 449 10
all 450
imp 451 10
* 1 237
s 453
= 25 454
imp 455 10
all 456
imp 457 10
* 2 454
+ 459 14
= 187 460
imp 461 10
all 462
imp 463 10
imp 464 10
imp 458 465
imp 466 10
v n12
s 468
+ 469 2
= 470 0
imp 471 10
all 472
imp 473 10
imp 474 179
= 181 468
imp 476 10
all 477
imp 478 10
= 186 189
v n20
= 25 481
imp 482 10
all 483
imp 484 10
imp 485 120
all 486
all 487
v n18
s 489
* 490 6
s 491
= 198 492
imp 493 10
all 494
imp 495 10
* 2 492
+ 497 164
= 14 498
imp 499 10
all 500
imp 501 10
imp 502 10
imp 496 503
imp 504 10
imp 505 10
imp 488 506
imp 507 10
imp 508 10
imp 100 509
imp 510 10
imp 511 10
all 512
imp 513 10
imp 514 10
all 515
imp 516 10
imp 517 310
imp 518 10
imp 519 10
imp 480 520
imp 521 10
imp 522 10
all 523
imp 524 10
imp 525 10
all 526
imp 527 10
imp 528 10
all 529
imp 530 10
imp 531 10
all 532
imp 533 10
imp 479 534
imp 535 10
imp 475 536
imp 537 10
* 335 237
s 539
= 334 540
imp 541 10
all 542
imp 543 10
* 2 540
+ 545 332
= 187 546
imp 547 10
all 548
imp 549 10
imp 550 10
imp 544 551
imp 552 10
imp 538 553
imp 467 554
imp 452 555
all 556
all 557
all 558
* 1 33
s 560
= 25 561
imp 562 10
all 563
imp 564 10
* 2 561
+ 566 14
= 40 567
imp 568 10
all 569
imp 570 10
imp 571 10
imp 565 572
imp 573 10
s 469
+ 575 2
= 576 0
imp 577 10
all 578
imp 579 10
imp 580 179
= 181 469
imp 582 10
all 583
imp 584 10
s 189
= 186 586
s 481
= 25 588
imp 589 10
all 590
imp 591 10
imp 592 120
all 593
all 594
s 490
* 596 6
s 597
= 198 598
imp 599 10
all 600
imp 601 10
* 2 598
+ 603 164
= 14 604
imp 605 10
all 606
imp 607 10
imp 608 10
imp 602 609
imp 610 10
imp 611 10
imp 595 612
imp 613 10
imp 614 10
imp 100 615
imp 616 10
imp 617 10
all 618
imp 619 10
imp 620 10
all 621
imp 622 10
imp 623 310
imp 624 10
imp 625 10
imp 587 626
imp 627 10
imp 628 10
all 629
imp 630 10
imp 631 10
all 632
imp 633 10
imp 634 10
all 635
imp 636 10
imp 637 10
all 638
imp 639 10
imp 585 640
imp 641 10
imp 581 642
imp 643 10
* 335 33
s 645
= 334 646
imp 647 10
all 648
imp 649 10
* 2 646
+ 651 332
= 40 652
imp 653 10
all 654
imp 655 10
imp 656 10
imp 650 657
imp 658 10
imp 644 659
imp 574 660
imp 452 661
all 662
all 663
all 664
s 40
* 666 26
s 667
= 3 668
imp 669 10
all 670
imp 671 10
* 2 668
+ 673 0
= 33 674
imp 675 10
all 676
imp 677 10
imp 678 10
imp 672 679
imp 680 10
s 666
* 682 26
s 683
= 25 684
imp 685 10
all 686
imp 687 10
* 2 684
+ 689 14
= 33 690
imp 691 10
all 692
imp 693 10
imp 694 10
imp 688 695
imp 696 10
* 682 4
s 698
= 32 699
imp 700 10
all 701
imp 702 10
* 2 699
+ 704 6
= 164 705
imp 706 10
all 707
imp 708 10
imp 709 10
imp 703 710
imp 711 10
= 2 332
imp 712 713
imp 697 714
imp 681 715
imp 665 716
imp 559 717
imp 447 718
imp 432 719
all 720
all 721
all 722
all 723
all 724
all 725
all 726
all 727
all 728
= 3 33
imp 730 10
all 731
imp 732 10
+ 666 2
= 734 0
imp 735 10
all 736
imp 737 10
imp 738 179
= 181 40
imp 740 10
all 741
imp 742 10
= 186 228
v n16
= 25 745
imp 746 10
all 747
imp 748 10
imp 749 120
all 750
all 751
v n14
s 753
* 754 6
s 755
= 198 756
imp 757 10
all 758
imp 759 10
* 2 756
+ 761 164
= 14 762
imp 763 10
all 764
imp 765 10
imp 766 10
imp 760 767
imp 768 10
imp 769 10
imp 752 770
imp 771 10
imp 772 10
imp 100 773
imp 774 10
imp 775 10
all 776
imp 777 10
imp 778 10
all 779
imp 780 10
imp 781 310
imp 782 10
imp 783 10
imp 744 784
imp 785 10
imp 786 10
all 787
imp 788 10
imp 789 10
all 790
imp 791 10
imp 792 10
all 793
imp 794 10
imp 795 10
all 796
imp 797 10
imp 743 798
imp 799 10
imp 739 800
imp 801 10
imp 802 350
imp 173 803
imp 733 804
all 805
all 806
all 807
imp 808 124
imp 809 10
imp 810 10
imp 152 811
imp 812 10
imp 813 10
all 814
imp 815 10
imp 816 10
all 817
imp 818 10
imp 819 10
all 820
imp 821 10
all 822
all 823
= 236 0
imp 825 10
all 826
imp 827 10
= 6 82
imp 828 829
= 181 4
imp 831 10
all 832
imp 833 10
= 186 33
= 25 468
imp 836 10
all 837
imp 838 10
imp 839 120
all 840
all 841
s 187
* 843 6
s 844
= 198 845
imp 846 10
all 847
imp 848 10
* 2 845
+ 850 164
= 14 851
imp 852 10
all 853
imp 854 10
imp 855 10
imp 849 856
imp 857 10
imp 858 10
imp 842 859
imp 860 10
imp 861 10
imp 100 862
imp 863 10
imp 864 10
all 865
imp 866 10
imp 867 10
all 868
imp 869 10
* 301 164
= 871 14
imp 872 10
imp 300 873
imp 874 10
imp 875 10
imp 265 876
imp 877 10
imp 878 10
imp 870 879
imp 880 10
imp 881 10
imp 835 882
imp 883 10
imp 884 10
all 885
imp 886 10
imp 887 10
all 888
imp 889 10
imp 890 10
all 891
imp 892 10
imp 893 10
all 894
imp 895 10
imp 834 896
imp 897 10
imp 830 898
imp 899 10
+ 4 83
s 901
+ 902 2
+ 0 83
= 903 904
imp 905 10
all 906
imp 907 10
imp 908 179
+ 904 2
= 910 901
imp 911 10
all 912
imp 913 10
+ 26 83
+ 915 0
+ 33 83
= 916 917
+ 468 83
= 25 919
imp 920 10
all 921
imp 922 10
imp 923 120
all 924
all 925
+ 187 83
s 927
* 928 6
s 929
= 198 930
imp 931 10
all 932
imp 933 10
* 2 930
+ 935 164
= 14 936
imp 937 10
all 938
imp 939 10
imp 940 10
imp 934 941
imp 942 10
imp 943 10
imp 926 944
imp 945 10
imp 946 10
imp 100 947
imp 948 10
imp 949 10
all 950
imp 951 10
imp 952 10
all 953
imp 954 10
+ 228 83
= 25 956
imp 957 10
all 958
imp 959 10
imp 960 120
all 961
all 962
+ 237 83
s 964
* 965 6
s 966
= 236 967
imp 968 10
all 969
imp 970 10
* 2 967
+ 972 4
= 14 973
imp 974 10
all 975
imp 976 10
imp 977 10
imp 971 978
imp 979 10
imp 980 10
imp 963 981
imp 982 10
imp 983 10
imp 100 984
imp 985 10
imp 986 10
all 987
imp 988 10
imp 989 10
all 990
imp 991 10
imp 992 307
imp 993 10
imp 994 10
imp 955 995
imp 996 10
imp 997 10
imp 918 998
imp 999 10
imp 1000 10
all 1001
imp 1002 10
imp 1003 10
all 1004
imp 1005 10
imp 1006 10
all 1007
imp 1008 10
imp 1009 10
all 1010
imp 1011 10
imp 914 1012
imp 1013 10
imp 909 1014
imp 1015 10
* 904 6
+ 14 83
* 2 1018
= 1017 1019
imp 1016 1020
imp 900 1021
all 1022
all 1023
all 1024
all 1025
+ 4 0
s 1027
+ 1028 2
= 1029 4
imp 1030 10
all 1031
imp 1032 10
imp 1033 829
+ 4 2
= 1035 1027
imp 1036 10
all 1037
imp 1038 10
+ 33 0
+ 33 26
= 1040 1041
+ 468 228
= 25 1043
imp 1044 10
all 1045
imp 1046 10
imp 1047 120
all 1048
all 1049
+ 187 237
s 1051
* 1052 6
s 1053
= 198 1054
imp 1055 10
all 1056
imp 1057 10
* 2 1054
+ 1059 164
= 14 1060
imp 1061 10
all 1062
imp 1063 10
imp 1064 10
imp 1058 1065
imp 1066 10
imp 1067 10
imp 1050 1068
imp 1069 10
imp 1070 10
imp 100 1071
imp 1072 10
imp 1073 10
all 1074
imp 1075 10
imp 1076 10
all 1077
imp 1078 10
= 236 845
imp 1080 10
all 1081
imp 1082 10
+ 850 4
= 14 1084
imp 1085 10
all 1086
imp 1087 10
imp 1088 10
imp 1083 1089
imp 1090 10
imp 1091 10
imp 842 1092
imp 1093 10
imp 1094 10
imp 100 1095
imp 1096 10
imp 1097 10
all 1098
imp 1099 10
imp 1100 10
all 1101
imp 1102 10
imp 1103 876
imp 1104 10
imp 1105 10
imp 1079 1106
imp 1107 10
imp 1108 10
imp 1042 1109
imp 1110 10
imp 1111 10
all 1112
imp 1113 10
imp 1114 10
all 1115
imp 1116 10
imp 1117 10
all 1118
imp 1119 10
imp 1120 10
all 1121
imp 1122 10
imp 1039 1123
imp 1124 10
imp 1034 1125
imp 1126 10
= 1029 0
imp 1128 10
all 1129
imp 1130 10
imp 1131 179
= 181 1027
imp 1133 10
all 1134
imp 1135 10
= 186 1041
imp 1079 310
imp 1138 10
imp 1139 10
imp 1137 1140
imp 1141 10
imp 1142 10
all 1143
imp 1144 10
imp 1145 10
all 1146
imp 1147 10
imp 1148 10
all 1149
imp 1150 10
imp 1151 10
all 1152
imp 1153 10
imp 1136 1154
imp 1155 10
imp 1132 1156
imp 1157 10
= 6 2
imp 1158 1159
imp 1127 1160
all 1161
all 1162
all 1163
all 1164
* 6 33
s 1166
+ 1167 2
= 1168 106
imp 1169 10
all 1170
imp 1171 10
+ 111 1166
= 4 1173
imp 1174 10
all 1175
imp 1176 10
imp 1177 10
imp 1172 1178
imp 1179 10
imp 64 1180
imp 30 1181
all 1182
all 1183
imp 1184 124
imp 1185 10
imp 1186 10
imp 100 1187
imp 1188 10
imp 1189 10
all 1190
imp 1191 10
imp 1192 10
all 1193
imp 1194 10
* 40 26
= 25 1196
imp 1197 10
all 1198
imp 1199 10
* 6 237
s 1201
+ 1202 2
= 1203 106
imp 1204 10
all 1205
imp 1206 10
+ 111 1201
= 4 1208
imp 1209 10
all 1210
imp 1211 10
imp 1212 10
imp 1207 1213
imp 1214 10
imp 64 1215
imp 1200 1216
all 1217
all 1218
* 26 4
s 1220
* 1221 6
s 1222
= 3 1223
imp 1224 10
all 1225
imp 1226 10
* 2 1223
+ 1228 0
= 14 1229
imp 1230 10
all 1231
imp 1232 10
imp 1233 10
imp 1227 1234
imp 1235 10
imp 1236 10
imp 1219 1237
imp 1238 10
imp 1239 10
imp 100 1240
imp 1241 10
imp 1242 10
all 1243
imp 1244 10
imp 1245 10
all 1246
imp 1247 10
imp 1195 1248
all 1249
all 1250
imp 1195 1251
all 1252
all 1253
all 1254
* 84 4
s 1256
+ 1257 2
= 1258 0
imp 1259 10
all 1260
imp 1261 10
imp 1262 829
= 181 1256
imp 1264 10
all 1265
imp 1266 10
* 84 33
= 186 1268
* 84 468
= 25 1270
imp 1271 10
all 1272
imp 1273 10
imp 1274 120
all 1275
all 1276
* 84 187
s 1278
* 1279 6
s 1280
= 198 1281
imp 1282 10
all 1283
imp 1284 10
* 2 1281
+ 1286 164
= 14 1287
imp 1288 10
all 1289
imp 1290 10
imp 1291 10
imp 1285 1292
imp 1293 10
imp 1294 10
imp 1277 1295
imp 1296 10
imp 1297 10
imp 100 1298
imp 1299 10
imp 1300 10
all 1301
imp 1302 10
imp 1303 10
all 1304
imp 1305 10
imp 1306 879
imp 1307 10
imp 1308 10
imp 1269 1309
imp 1310 10
imp 1311 10
all 1312
imp 1313 10
imp 1314 10
all 1315
imp 1316 10
imp 1317 10
all 1318
imp 1319 10
imp 1320 10
all 1321
imp 1322 10
imp 1267 1323
imp 1324 10
imp 1263 1325
imp 1326 10
= 1258 4
imp 1328 10
all 1329
imp 1330 10
imp 1331 179
= 1035 1256
imp 1333 10
all 1334
imp 1335 10
= 1040 1268
imp 1103 307
imp 1338 10
imp 1339 10
imp 1306 1340
imp 1341 10
imp 1342 10
imp 1337 1343
imp 1344 10
imp 1345 10
all 1346
imp 1347 10
imp 1348 10
all 1349
imp 1350 10
imp 1351 10
all 1352
imp 1353 10
imp 1354 10
all 1355
imp 1356 10
imp 1336 1357
imp 1358 10
imp 1332 1359
imp 1360 10
+ 14 2
= 1362 6
imp 1363 10
all 1364
imp 1365 10
imp 1361 1366
imp 1327 1367
all 1368
all 1369
all 1370
all 1371
imp 1372 10
imp 1255 1373
imp 1374 10
imp 1375 10
imp 1165 1376
imp 1377 10
imp 1378 10
imp 1026 1379
imp 1380 10
imp 1381 10
imp 824 1382
imp 1383 10
imp 1384 10
imp 729 1385
imp 1386 10
imp 1387 10
imp 417 1388
imp 1389 10
imp 1390 10
imp 139 1391
imp 1392 10
imp 1393 10
imp 81 1394
imp 1395 10"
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
+ 379 112
= 890 527
v n11
= 169 892
imp 893 89
all 894
imp 895 89
imp 896 772
all 897
all 898
+ 578 1
s 794
* 901 5
s 902
= 900 903
imp 904 89
all 905
imp 906 89
* 1 903
+ 908 379
= 17 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 907 914
imp 915 89
imp 916 89
imp 899 917
imp 918 89
imp 919 89
imp 748 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
v n10
= 169 929
imp 930 89
all 931
imp 932 89
imp 933 772
all 934
all 935
s 705
* 937 5
s 938
= 577 939
imp 940 89
all 941
imp 942 89
* 1 939
+ 944 127
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 943 950
imp 951 89
imp 952 89
imp 936 953
imp 954 89
imp 955 89
imp 748 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 705
imp 965 89
all 966
imp 967 89
imp 968 772
all 969
all 970
* 844 5
s 972
= 680 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 112
= 17 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 986 89
imp 971 987
imp 988 89
imp 989 89
imp 748 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
* 59 127
= 999 17
s 534
+ 1001 1
= 1002 527
imp 1003 89
all 1004
imp 1005 89
= 127 0
imp 1006 1007
+ 527 1
= 1009 534
imp 1010 89
all 1011
imp 1012 89
+ 794 112
= 1014 929
v n15
= 169 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 772
all 1021
all 1022
v n13
s 1024
* 1025 5
s 1026
= 900 1027
imp 1028 89
all 1029
imp 1030 89
* 1 1027
+ 1032 379
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1031 1038
imp 1039 89
imp 1040 89
imp 1023 1041
imp 1042 89
imp 1043 89
imp 748 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
v n14
= 169 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 772
all 1058
all 1059
v n12
s 1061
* 1062 5
s 1063
= 577 1064
imp 1065 89
all 1066
imp 1067 89
* 1 1064
+ 1069 127
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1068 1075
imp 1076 89
imp 1077 89
imp 1060 1078
imp 1079 89
imp 1080 89
imp 748 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
* 59 705
= 1090 17
imp 1091 89
imp 998 1092
imp 1093 89
imp 1094 89
imp 1089 1095
imp 1096 89
imp 1097 89
imp 1052 1098
imp 1099 89
imp 1100 89
imp 1015 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1013 1115
imp 1116 89
imp 1008 1117
imp 1118 89
imp 1000 1119
imp 998 1120
imp 964 1121
imp 928 1122
imp 891 1123
all 1124
all 1125
all 1126
all 1127
all 1128
all 1129
all 1130
= 7 0
imp 1132 89
all 1133
imp 1134 89
= 51 0
imp 1135 1136
+ 0 112
= 1138 127
= 169 794
imp 1140 89
all 1141
imp 1142 89
imp 1143 772
all 1144
all 1145
* 1001 5
s 1147
= 900 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 379
= 17 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 89
imp 1146 1162
imp 1163 89
imp 1164 89
imp 748 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
= 577 735
imp 1174 89
all 1175
imp 1176 89
+ 740 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1177 1183
imp 1184 89
imp 1185 89
imp 775 1186
imp 1187 89
imp 1188 89
imp 748 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
* 59 51
= 1198 17
imp 1199 89
imp 998 1200
imp 1201 89
imp 1202 89
imp 1197 1203
imp 1204 89
imp 1205 89
imp 1173 1206
imp 1207 89
imp 1208 89
imp 1139 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 97 1223
imp 1224 89
imp 1137 1225
imp 1226 89
all 1227
* 5 379
s 1229
+ 1230 1
= 1231 758
imp 1232 89
all 1233
imp 1234 89
+ 763 1229
= 127 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1235 1241
imp 1242 89
imp 340 1243
imp 752 1244
all 1245
all 1246
imp 1247 776
imp 1248 89
imp 1249 89
imp 748 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
all 1258
= 0 0
imp 186 1260
+ 127 112
= 1262 379
= 900 939
imp 1264 89
all 1265
imp 1266 89
+ 944 379
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1275 89
imp 936 1276
imp 1277 89
imp 1278 89
imp 748 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
= 577 1148
imp 1288 89
all 1289
imp 1290 89
+ 1153 127
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1291 1297
imp 1298 89
imp 1299 89
imp 1146 1300
imp 1301 89
imp 1302 89
imp 748 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
* 59 0
= 1312 17
imp 1313 89
imp 998 1314
imp 1315 89
imp 1316 89
imp 1311 1317
imp 1318 89
imp 1319 89
imp 1287 1320
imp 1321 89
imp 1322 89
imp 1263 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 204 1337
imp 1338 89
imp 1261 1339
imp 1340 89
imp 186 1341
all 1342
all 1343
imp 186 89
imp 1345 204
all 1346
all 1347
= 680 735
imp 1349 89
all 1350
imp 1351 89
+ 740 112
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 775 1361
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
= 1 51
imp 1372 1373
all 1374
= 680 857
imp 1376 89
all 1377
imp 1378 89
+ 862 112
= 17 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1379 1385
imp 1386 89
imp 1387 89
imp 851 1388
imp 1389 89
imp 1390 89
imp 748 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
= 169 534
imp 1400 89
all 1401
imp 1402 89
imp 1403 772
all 1404
all 1405
* 578 5
s 1407
= 680 1408
imp 1409 89
all 1410
imp 1411 89
* 1 1408
+ 1413 112
= 17 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1412 1419
imp 1420 89
imp 1421 89
imp 1406 1422
imp 1423 89
imp 1424 89
imp 748 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
* 168 1
= 5 1434
imp 1435 89
imp 1433 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1399 1441
all 1442
all 1443
= 577 1408
imp 1445 89
all 1446
imp 1447 89
+ 1413 127
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 1406 1457
imp 1458 89
imp 1459 89
imp 748 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1433 104
imp 1468 1469
all 1470
all 1471
all 1472
imp 998 1000
imp 964 1474
imp 928 1475
imp 891 1476
imp 1119 1477
all 1478
all 1479
all 1480
all 1481
all 1482
all 1483
all 1484
+ 298 17
= 1486 127
= 900 127
imp 1488 89
all 1489
imp 1490 89
= 5 0
imp 1491 1492
= 128 379
imp 1494 89
all 1495
imp 1496 89
+ 534 112
= 1498 705
= 169 1024
imp 1500 89
all 1501
imp 1502 89
imp 1503 772
all 1504
all 1505
s 892
* 1507 5
s 1508
= 900 1509
imp 1510 89
all 1511
imp 1512 89
* 1 1509
+ 1514 379
= 17 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1513 1520
imp 1521 89
imp 1522 89
imp 1506 1523
imp 1524 89
imp 1525 89
imp 748 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
= 169 1061
imp 1535 89
all 1536
imp 1537 89
imp 1538 772
all 1539
all 1540
s 929
* 1542 5
s 1543
= 577 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 127
= 17 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
imp 1557 89
imp 1541 1558
imp 1559 89
imp 1560 89
imp 748 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
* 59 379
= 1570 17
imp 1571 89
imp 998 1572
imp 1573 89
imp 1574 89
imp 1569 1575
imp 1576 89
imp 1577 89
imp 1534 1578
imp 1579 89
imp 1580 89
imp 1499 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1497 1595
imp 1596 89
imp 1493 1597
imp 1598 89
= 900 576
imp 1600 89
all 1601
imp 1602 89
imp 1603 191
= 577 379
imp 1605 89
all 1606
imp 1607 89
+ 1001 112
= 1609 705
= 169 1062
imp 1611 89
all 1612
imp 1613 89
imp 1614 772
all 1615
all 1616
s 1542
* 1618 5
s 1619
= 577 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 127
= 17 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
imp 1633 89
imp 1617 1634
imp 1635 89
imp 1636 89
imp 748 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1000 89
imp 998 1646
imp 1647 89
imp 1648 89
imp 1645 1649
imp 1650 89
imp 1651 89
imp 1534 1652
imp 1653 89
imp 1654 89
imp 1610 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1608 1669
imp 1670 89
imp 1604 1671
imp 1672 89
s 578
+ 1674 1
= 1675 576
imp 1676 89
all 1677
imp 1678 89
imp 1679 216
= 1609 937
= 169 1025
imp 1682 89
all 1683
imp 1684 89
imp 1685 772
all 1686
all 1687
s 1507
* 1689 5
s 1690
= 900 1691
imp 1692 89
all 1693
imp 1694 89
* 1 1691
+ 1696 379
= 17 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1695 1702
imp 1703 89
imp 1704 89
imp 1688 1705
imp 1706 89
imp 1707 89
imp 748 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
+ 379 127
* 59 1717
= 1718 17
imp 1719 89
imp 998 1720
imp 1721 89
imp 1722 89
imp 1645 1723
imp 1724 89
imp 1725 89
imp 1716 1726
imp 1727 89
imp 1728 89
imp 1681 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 582 1743
imp 1744 89
imp 1680 1745
imp 1746 89
imp 1673 1747
imp 1599 1748
imp 1487 1749
all 1750
all 1751
all 1752
all 1753
all 1754
imp 843 244
all 1756
all 1757
= 680 17
imp 1759 89
all 1760
imp 1761 89
imp 1762 191
imp 964 1649
imp 1764 89
imp 1765 89
imp 928 1766
imp 1767 89
imp 1768 89
imp 891 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 390 1783
imp 1784 89
imp 1763 1785
imp 1786 89
imp 1787 191
imp 1762 1788
all 1789
all 1790
all 1791
= 577 112
imp 1793 89
all 1794
imp 1795 89
imp 1796 1492
= 113 127
imp 1798 89
all 1799
imp 1800 89
+ 527 112
= 1802 534
= 900 1544
imp 1804 89
all 1805
imp 1806 89
+ 1549 379
= 17 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 1815 89
imp 1541 1816
imp 1817 89
imp 1818 89
imp 748 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 577 903
imp 1828 89
all 1829
imp 1830 89
+ 908 127
= 17 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1831 1837
imp 1838 89
imp 1839 89
imp 899 1840
imp 1841 89
imp 1842 89
imp 748 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 1575
imp 1852 89
imp 1853 89
imp 1827 1854
imp 1855 89
imp 1856 89
imp 1803 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1801 1871
imp 1872 89
imp 1797 1873
imp 1874 89
imp 1796 191
imp 1851 1649
imp 1877 89
imp 1878 89
imp 1827 1879
imp 1880 89
imp 1881 89
imp 1803 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1801 1896
imp 1897 89
imp 1876 1898
imp 1899 89
imp 1900 104
imp 1875 1901
all 1902
all 1903
all 1904
all 1905
imp 180 1136
= 1262 127
imp 1311 1203
imp 1909 89
imp 1910 89
imp 1173 1911
imp 1912 89
imp 1913 89
imp 1908 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 92 1928
imp 1929 89
imp 1907 1930
imp 1931 89
all 1932
= 577 298
imp 1934 89
all 1935
imp 1936 89
imp 1937 191
= 680 127
imp 1939 89
all 1940
imp 1941 89
+ 844 112
= 1943 534
= 169 1507
imp 1945 89
all 1946
imp 1947 89
imp 1948 772
all 1949
all 1950
s 901
* 1952 5
s 1953
= 577 1954
imp 1955 89
all 1956
imp 1957 89
* 1 1954
+ 1959 127
= 17 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
imp 1967 89
imp 1951 1968
imp 1969 89
imp 1970 89
imp 748 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 1649
imp 1980 89
imp 1981 89
imp 1827 1982
imp 1983 89
imp 1984 89
imp 1944 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1942 1999
imp 2000 89
imp 1938 2001
imp 2002 89
+ 855 1
= 2004 298
imp 2005 89
all 2006
imp 2007 89
imp 2008 216
= 680 576
imp 2010 89
all 2011
imp 2012 89
= 1943 1001
= 900 1620
imp 2015 89
all 2016
imp 2017 89
+ 1625 379
= 17 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2018 2024
imp 2025 89
imp 2026 89
imp 1617 2027
imp 2028 89
imp 2029 89
imp 748 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 1979 1723
imp 2039 89
imp 2040 89
imp 2038 2041
imp 2042 89
imp 2043 89
imp 2014 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2013 2058
imp 2059 89
imp 2009 2060
imp 2061 89
imp 2003 2062
imp 1875 2063
all 2064
all 2065
all 2066
all 2067
imp 1787 89
all 2069
imp 2070 89
all 2071
all 2072
= 231 735
imp 2074 89
all 2075
imp 2076 89
+ 740 0
= 17 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2077 2083
imp 2084 89
= 680 534
imp 2086 89
all 2087
imp 2088 89
+ 937 1
= 2090 112
imp 2091 89
all 2092
imp 2093 89
imp 2094 191
= 113 705
imp 2096 89
all 2097
imp 2098 89
= 1802 892
v n16
= 169 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 772
all 2106
all 2107
s 1053
* 2109 5
s 2110
= 900 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 379
= 17 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
imp 2124 89
imp 2108 2125
imp 2126 89
imp 2127 89
imp 748 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 1879
imp 2137 89
imp 2138 89
imp 2100 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2099 2153
imp 2154 89
imp 2095 2155
imp 2156 89
s 18
+ 2158 1
s 298
* 2160 127
s 2161
= 2159 2162
imp 2163 89
all 2164
imp 2165 89
* 1 2162
+ 2167 18
= 379 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2166 2173
imp 2174 89
imp 2157 2175
imp 484 2176
imp 2089 2177
all 2178
all 2179
all 2180
imp 2181 832
imp 2182 89
imp 2183 89
imp 2085 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
all 2195
all 2196
* 51 527
s 2198
= 231 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 0
= 534 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
* 51 127
s 2213
= 231 2214
imp 2215 89
all 2216
imp 2217 89
* 1 2214
+ 2219 0
= 379 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2218 2225
imp 2226 89
= 680 1507
imp 2228 89
all 2229
imp 2230 89
* 298 794
s 2232
= 169 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 17
= 929 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
+ 1062 1
= 2247 112
imp 2248 89
all 2249
imp 2250 89
imp 2251 191
= 113 1061
imp 2253 89
all 2254
imp 2255 89
= 1802 1016
v n20
= 169 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 772
all 2263
all 2264
v n18
s 2266
* 2267 5
s 2268
= 900 2269
imp 2270 89
all 2271
imp 2272 89
* 1 2269
+ 2274 379
= 17 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
imp 2282 89
imp 2265 2283
imp 2284 89
imp 2285 89
imp 748 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 1879
imp 2295 89
imp 2296 89
imp 2257 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2256 2311
imp 2312 89
imp 2252 2313
imp 2314 89
* 2160 794
s 2316
= 2159 2317
imp 2318 89
all 2319
imp 2320 89
* 1 2317
+ 2322 18
= 929 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2321 2328
imp 2329 89
imp 2315 2330
imp 2246 2331
imp 2231 2332
all 2333
all 2334
all 2335
* 298 534
s 2337
= 169 2338
imp 2339 89
all 2340
imp 2341 89
* 1 2338
+ 2343 17
= 705 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2342 2349
imp 2350 89
s 1062
+ 2352 1
= 2353 112
imp 2354 89
all 2355
imp 2356 89
imp 2357 191
= 113 1062
imp 2359 89
all 2360
imp 2361 89
s 1016
= 1802 2363
s 2258
= 169 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 772
all 2370
all 2371
s 2267
* 2373 5
s 2374
= 900 2375
imp 2376 89
all 2377
imp 2378 89
* 1 2375
+ 2380 379
= 17 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2379 2386
imp 2387 89
imp 2388 89
imp 2372 2389
imp 2390 89
imp 2391 89
imp 748 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 1879
imp 2401 89
imp 2402 89
imp 2364 2403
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
imp 2362 2417
imp 2418 89
imp 2358 2419
imp 2420 89
* 2160 534
s 2422
= 2159 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 18
= 705 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
imp 2421 2436
imp 2351 2437
imp 2231 2438
all 2439
all 2440
all 2441
* 937 527
s 2443
= 680 2444
imp 2445 89
all 2446
imp 2447 89
* 1 2444
+ 2449 112
= 534 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
s 937
* 2458 527
s 2459
= 169 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 17
= 534 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
* 2458 127
s 2474
= 7 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 5
= 379 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
= 1 18
imp 2488 2489
imp 2473 2490
imp 2457 2491
imp 2442 2492
imp 2336 2493
imp 2227 2494
imp 2212 2495
all 2496
all 2497
all 2498
all 2499
all 2500
all 2501
all 2502
all 2503
all 2504
* 5 534
s 2506
+ 2507 1
= 2508 758
imp 2509 89
all 2510
imp 2511 89
+ 763 2506
= 127 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2512 2518
imp 2519 89
imp 340 2520
imp 698 2521
all 2522
all 2523
imp 2524 832
imp 2525 89
imp 2526 89
imp 748 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 848 2521
all 2536
all 2537
* 112 379
s 2539
+ 2540 1
= 2541 857
imp 2542 89
all 2543
imp 2544 89
+ 862 2539
= 17 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 2553 89
imp 2538 2554
imp 2555 89
imp 2556 89
imp 748 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2535 2565
all 2566
all 2567
all 2568
= 680 1001
imp 2570 89
all 2571
imp 2572 89
= 1002 112
imp 2574 89
all 2575
imp 2576 89
imp 2577 191
= 113 534
imp 2579 89
all 2580
imp 2581 89
= 1802 929
imp 1052 1879
imp 2584 89
imp 2585 89
imp 2583 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2582 2600
imp 2601 89
imp 2578 2602
imp 2603 89
imp 2604 2175
imp 484 2605
imp 2573 2606
all 2607
all 2608
all 2609
imp 2610 1388
imp 2611 89
imp 2612 89
imp 2085 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
* 5 732
s 2622
+ 2623 1
= 2624 758
imp 2625 89
all 2626
imp 2627 89
+ 763 2622
= 127 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2628 2634
imp 2635 89
imp 340 2636
imp 698 2637
all 2638
all 2639
imp 2640 832
imp 2641 89
imp 2642 89
imp 748 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2621 2651
all 2652
all 2653
imp 2008 191
imp 2038 1982
imp 2656 89
imp 2657 89
imp 2014 2658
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
imp 2013 2672
imp 2673 89
imp 2655 2674
imp 2675 89
* 298 5
* 1 168
= 2677 2678
imp 2676 2679
imp 1875 2680
all 2681
all 2682
all 2683
all 2684
+ 127 51
s 2686
+ 2687 1
+ 112 51
= 2688 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 191
+ 2689 1
= 2695 2686
imp 2696 89
all 2697
imp 2698 89
+ 527 51
+ 2700 112
+ 534 51
= 2701 2702
+ 1061 51
= 169 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 772
all 2709
all 2710
+ 929 51
s 2712
* 2713 5
s 2714
= 900 2715
imp 2716 89
all 2717
imp 2718 89
* 1 2715
+ 2720 379
= 17 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2719 2726
imp 2727 89
imp 2728 89
imp 2711 2729
imp 2730 89
imp 2731 89
imp 748 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
+ 892 51
= 169 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 772
all 2746
all 2747
+ 794 51
s 2749
* 2750 5
s 2751
= 577 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 127
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
imp 2765 89
imp 2748 2766
imp 2767 89
imp 2768 89
imp 748 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 1649
imp 2778 89
imp 2779 89
imp 2740 2780
imp 2781 89
imp 2782 89
imp 2703 2783
imp 2784 89
imp 2785 89
all 2786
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
imp 2699 2797
imp 2798 89
imp 2694 2799
imp 2800 89
* 2689 5
+ 17 51
* 1 2803
= 2802 2804
imp 2801 2805
imp 1875 2806
all 2807
all 2808
all 2809
all 2810
= 18 112
= 577 17
imp 2813 89
all 2814
imp 2815 89
imp 2816 191
= 25 127
imp 2818 89
all 2819
imp 2820 89
= 890 534
imp 1827 1766
imp 2823 89
imp 2824 89
imp 2822 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2821 2839
imp 2840 89
imp 2817 2841
imp 2842 89
imp 1900 2843
imp 2812 2844
all 2845
all 2846
all 2847
all 2848
s 1262
+ 2850 1
= 2851 127
imp 2852 89
all 2853
imp 2854 89
imp 2855 1492
= 128 1262
imp 2857 89
all 2858
imp 2859 89
+ 534 527
= 1498 2861
+ 1061 892
= 169 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 772
all 2868
all 2869
+ 929 794
s 2871
* 2872 5
s 2873
= 900 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 379
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 89
imp 2870 2888
imp 2889 89
imp 2890 89
imp 748 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 1578
imp 2900 89
imp 2901 89
imp 2862 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2860 2916
imp 2917 89
imp 2856 2918
imp 2919 89
= 2851 112
imp 2921 89
all 2922
imp 2923 89
imp 2924 191
= 113 1262
imp 2926 89
all 2927
imp 2928 89
= 1802 2861
imp 2899 1879
imp 2931 89
imp 2932 89
imp 2930 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2929 2947
imp 2948 89
imp 2925 2949
imp 2950 89
imp 2951 104
imp 2920 2952
all 2953
all 2954
all 2955
all 2956
* 5 527
s 2958
+ 2959 1
= 2960 758
imp 2961 89
all 2962
imp 2963 89
+ 763 2958
= 127 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2964 2970
imp 2971 89
imp 340 2972
imp 752 2973
all 2974
all 2975
imp 2976 1361
imp 2977 89
imp 2978 89
imp 748 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 1373
all 2988
all 2989
imp 2538 1388
imp 2991 89
imp 2992 89
imp 748 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
* 5 705
s 3002
+ 3003 1
= 3004 758
imp 3005 89
all 3006
imp 3007 89
+ 763 3002
= 127 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3008 3014
imp 3015 89
imp 340 3016
imp 1403 3017
all 3018
all 3019
imp 3020 1422
imp 3021 89
imp 3022 89
imp 748 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
* 1 112
= 5 3032
imp 3033 89
imp 3031 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3001 3039
all 3040
all 3041
all 3042
* 5 794
s 3044
+ 3045 1
= 3046 758
imp 3047 89
all 3048
imp 3049 89
+ 763 3044
= 127 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3050 3056
imp 3057 89
imp 340 3058
imp 698 3059
all 3060
all 3061
imp 3062 832
imp 3063 89
imp 3064 89
imp 748 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
+ 705 527
= 169 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 3059
all 3079
all 3080
* 379 112
s 3082
+ 3083 1
+ 527 127
s 3085
* 3086 5
s 3087
= 3084 3088
imp 3089 89
all 3090
imp 3091 89
* 1 3088
+ 3093 3082
= 17 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3092 3099
imp 3100 89
imp 3101 89
imp 3081 3102
imp 3103 89
imp 3104 89
imp 748 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3073 3113
all 3114
all 3115
imp 2535 3116
all 3117
all 3118
all 3119
* 705 527
= 169 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 3059
all 3126
all 3127
* 527 127
s 3129
* 3130 5
s 3131
= 680 3132
imp 3133 89
all 3134
imp 3135 89
* 1 3132
+ 3137 112
= 17 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3136 3143
imp 3144 89
imp 3145 89
imp 3128 3146
imp 3147 89
imp 3148 89
imp 748 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 2535 3157
all 3158
all 3159
imp 2535 3160
all 3161
all 3162
all 3163
imp 390 201
imp 117 191
imp 3166 89
imp 3165 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
all 3172
all 3173
s 146
+ 3175 1
= 3176 148
imp 3177 89
all 3178
imp 3179 89
imp 108 3180
imp 240 3181
imp 1796 3182
all 3183
all 3184
all 3185
all 3186
= 17 0
imp 1491 3188
* 59 527
= 3190 17
imp 3191 89
imp 998 3192
imp 3193 89
imp 3194 89
imp 1569 3195
imp 3196 89
imp 3197 89
imp 1534 3198
imp 3199 89
imp 3200 89
imp 1499 3201
imp 3202 89
imp 3203 89
all 3204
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
imp 1497 3215
imp 3216 89
imp 3189 3217
imp 3218 89
imp 1603 1492
imp 1645 1575
imp 3221 89
imp 3222 89
imp 1534 3223
imp 3224 89
imp 3225 89
imp 1610 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 1608 3240
imp 3241 89
imp 3220 3242
imp 3243 89
imp 1497 1798
+ 379 1
= 3246 127
imp 3247 89
all 3248
imp 3249 89
imp 3250 191
imp 3251 89
imp 3245 3252
imp 3253 89
* 5 298
= 3255 70
imp 3254 3256
imp 3244 3257
imp 3219 3258
all 3259
all 3260
all 3261
all 3262
all 3263
+ 69 1
= 3265 112
imp 3266 89
imp 438 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 244 3275
all 3276
all 3277
= 1 112
imp 3188 3279
+ 253 5
= 3281 127
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 438 3286
imp 3287 89
imp 508 3288
imp 3289 89
imp 3280 3290
imp 3291 89
imp 3269 3292
all 3293
all 3294
all 3295
all 3296
= 1 17
imp 1492 3298
+ 70 5
= 3300 112
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 394 3305
imp 3306 89
imp 240 3307
imp 3308 89
imp 3299 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
all 3314
all 3315
= 680 379
imp 3317 89
all 3318
imp 3319 89
* 127 112
+ 3321 17
= 3322 379
imp 3323 89
imp 3320 3324
imp 3325 89
= 7 379
imp 3327 89
all 3328
imp 3329 89
* 127 5
+ 3331 1
= 3332 379
imp 3333 89
imp 3330 3334
imp 3335 89
= 112 5
= 17 1
imp 3338 89
imp 3337 3339
imp 3340 89
imp 3336 3341
imp 3326 3342
all 3343
all 3344
all 3345
all 3346
all 3347
all 3348
imp 3188 1492
= 7 127
imp 3351 89
all 3352
imp 3353 89
+ 363 1
= 3355 127
imp 3356 89
imp 3354 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 508 3362
imp 3363 89
imp 3350 3364
imp 3365 89
imp 3292 3269
imp 3366 3367
imp 508 3368
all 3369
all 3370
all 3371
all 3372
imp 3292 3266
imp 3366 3374
all 3375
all 3376
all 3377
all 3378
imp 1492 191
imp 240 3272
imp 3381 89
imp 3380 3382
imp 3383 89
all 3267
imp 3385 89
imp 3384 3386
all 3387
all 3388
all 3389
= 732 0
imp 3391 3188
= 231 732
imp 3393 89
all 3394
imp 3395 89
= 7 732
imp 3397 89
all 3398
imp 3399 89
* 732 112
+ 3401 1
= 3402 379
imp 3403 89
imp 3400 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3396 3409
imp 3410 89
imp 3392 3411
imp 3412 89
imp 1673 108
imp 1599 3414
imp 1796 3415
imp 3413 3416
all 3417
all 3418
all 3419
all 3420
all 3421
imp 3391 1492
* 732 17
+ 3424 1
= 3425 127
imp 3426 89
imp 3400 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3396 3432
imp 3433 89
imp 3423 3434
imp 3435 89
+ 379 17
+ 3437 1
= 3438 127
imp 3439 89
all 3440
imp 3441 89
+ 844 1
= 3443 3437
imp 3444 89
all 3445
imp 3446 89
imp 3447 191
= 3438 527
imp 3449 89
all 3450
imp 3451 89
+ 705 379
+ 3453 112
= 3454 794
= 900 1064
imp 3456 89
all 3457
imp 3458 89
+ 1069 379
= 17 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3459 3465
imp 3466 89
imp 3467 89
imp 1060 3468
imp 3469 89
imp 3470 89
imp 748 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
+ 1024 929
= 169 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 772
all 3485
all 3486
+ 892 705
s 3488
* 3489 5
s 3490
= 577 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 127
= 17 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
imp 3487 3505
imp 3506 89
imp 3507 89
imp 748 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 1649
imp 3517 89
imp 3518 89
imp 3479 3519
imp 3520 89
imp 3521 89
imp 3455 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3452 3536
imp 3537 89
imp 3448 3538
imp 3539 89
imp 3540 121
imp 3442 3541
all 3542
all 3543
imp 1900 3544
imp 3436 3545
all 3546
all 3547
all 3548
all 3549
= 900 112
imp 3551 89
all 3552
imp 3553 89
imp 3554 191
= 113 379
imp 3556 89
all 3557
imp 3558 89
= 1802 705
imp 1534 1879
imp 3561 89
imp 3562 89
imp 3560 3563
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
imp 3559 3577
imp 3578 89
imp 3555 3579
imp 3580 89
imp 3581 108
imp 1599 3582
imp 132 3583
imp 3413 3584
all 3585
all 3586
all 3587
all 3588
all 3589
s 133
+ 3591 1
= 3592 135
imp 3593 89
all 3594
imp 3595 89
imp 108 3596
imp 1796 3597
all 3598
all 3599
all 3600
all 3601
* 17 6
= 680 3603
imp 3604 89
all 3605
imp 3606 89
imp 3384 3607
imp 240 3608
all 3609
all 3610
all 3611
imp 1608 3188
+ 705 112
= 3614 534
= 577 1509
imp 3616 89
all 3617
imp 3618 89
+ 1514 127
= 17 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3619 3625
imp 3626 89
imp 3627 89
imp 1506 3628
imp 3629 89
imp 3630 89
imp 748 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 3195
imp 3640 89
imp 3641 89
imp 1827 3642
imp 3643 89
imp 3644 89
imp 3615 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3250 3659
imp 3660 89
imp 3613 3661
imp 3662 89
imp 2843 121
imp 3436 3664
imp 3663 3665
all 3666
all 3667
all 3668
all 3669
all 3670
imp 3269 3366
all 3672
all 3673
all 3674
all 3675
* 732 127
s 3677
+ 3678 1
= 3679 112
imp 3680 89
all 3681
imp 3682 89
imp 3683 1492
= 113 3677
imp 3685 89
all 3686
imp 3687 89
* 732 534
= 1802 3689
* 732 1061
= 169 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 772
all 3696
all 3697
* 732 929
s 3699
* 3700 5
s 3701
= 900 3702
imp 3703 89
all 3704
imp 3705 89
* 1 3702
+ 3707 379
= 17 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3706 3713
imp 3714 89
imp 3715 89
imp 3698 3716
imp 3717 89
imp 3718 89
imp 748 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 1854
imp 3728 89
imp 3729 89
imp 3690 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3688 3744
imp 3745 89
imp 3684 3746
imp 3747 89
= 3679 127
imp 3749 89
all 3750
imp 3751 89
imp 3752 191
= 128 3677
imp 3754 89
all 3755
imp 3756 89
= 1498 3689
imp 1569 1649
imp 3759 89
imp 3760 89
imp 3727 3761
imp 3762 89
imp 3763 89
imp 3758 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3757 3778
imp 3779 89
imp 3753 3780
imp 3781 89
imp 3782 108
imp 3748 3783
all 3784
all 3785
all 3786
all 3787
imp 3788 89
imp 3164 3789
imp 3790 89
imp 3791 89
imp 2957 3792
imp 3793 89
imp 3794 89
imp 2811 3795
imp 3796 89
imp 3797 89
imp 2197 3798
imp 3799 89
imp 3800 89
imp 2505 3801
imp 3802 89
imp 3803 89
imp 2654 3804
imp 3805 89
imp 3806 89
imp 889 3807
imp 3808 89
hyp
mp 731 3810 3810
mp 889 3810 3810
mp 2654 3810 3810
mp 2505 3810 3810
mp 2197 3810 3810
mp 2811 3810 3810
mp 2957 3810 3810
mp 3164 3810 3810
mp 3788 3818 3810
intro 3819
mp 3791 3817 3820
intro 3821
mp 3794 3816 3822
intro 3823
mp 3797 3815 3824
intro 3825
mp 3800 3814 3826
intro 3827
mp 3803 3813 3828
intro 3829
mp 3806 3812 3830
intro 3831
mp 3809 3811 3832
intro 3833
intro 3834
= 112 0
imp 3391 3836
+ 3677 1
= 3838 3677
imp 3839 89
imp 3400 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3396 3845
imp 3846 89
imp 3837 3847
imp 3848 89
* 732 379
s 3850
+ 3851 1
= 3852 127
imp 3853 89
all 3854
imp 3855 89
imp 3856 3188
= 128 3850
imp 3858 89
all 3859
imp 3860 89
* 732 705
= 1498 3862
* 732 1024
= 169 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 772
all 3869
all 3870
* 732 892
s 3872
* 3873 5
s 3874
= 900 3875
imp 3876 89
all 3877
imp 3878 89
* 1 3875
+ 3880 379
= 17 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3879 3886
imp 3887 89
imp 3888 89
imp 3871 3889
imp 3890 89
imp 3891 89
imp 748 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 3198
imp 3901 89
imp 3902 89
imp 3863 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3861 3917
imp 3918 89
imp 3857 3919
imp 3920 89
imp 3391 1007
+ 3850 1
= 3923 3850
imp 3924 89
imp 3400 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3396 3930
imp 3931 89
imp 3922 3932
imp 3933 89
= 3852 379
imp 3935 89
all 3936
imp 3937 89
imp 3938 191
= 3246 3850
imp 3940 89
all 3941
imp 3942 89
= 3614 3862
imp 3639 1649
imp 3945 89
imp 3946 89
imp 3900 3947
imp 3948 89
imp 3949 89
imp 3944 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3943 3964
imp 3965 89
imp 3939 3966
imp 3967 89
imp 3968 121
imp 3934 3969
imp 3921 3970
* 732 527
s 3972
+ 3973 1
= 3974 379
imp 3975 89
all 3976
imp 3977 89
imp 3978 3836
= 3246 3972
imp 3980 89
all 3981
imp 3982 89
* 732 794
= 3614 3984
* 732 1053
= 169 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 772
all 3991
all 3992
s 3691
* 3994 5
s 3995
= 900 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 379
= 17 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
imp 4009 89
imp 3993 4010
imp 4011 89
imp 4012 89
imp 748 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
* 59 534
= 4022 17
imp 4023 89
imp 998 4024
imp 4025 89
imp 4026 89
imp 3639 4027
imp 4028 89
imp 4029 89
imp 4021 4030
imp 4031 89
imp 4032 89
imp 3985 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 3983 4047
imp 4048 89
imp 3979 4049
imp 4050 89
= 3425 3972
imp 4052 89
imp 3400 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 3396 4058
imp 4059 89
imp 3423 4060
imp 4061 89
= 3974 17
imp 4063 89
all 4064
imp 4065 89
imp 4066 191
= 25 3972
imp 4068 89
all 4069
imp 4070 89
= 890 3984
imp 4021 1766
imp 4073 89
imp 4074 89
imp 4072 4075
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
imp 4086 89
all 4087
imp 4088 89
imp 4071 4089
imp 4090 89
imp 4067 4091
imp 4092 89
imp 4093 650
imp 4062 4094
imp 4051 4095
all 4096
s 3689
+ 4098 1
= 4099 527
imp 4100 89
all 4101
imp 4102 89
imp 4103 3188
= 1009 3689
imp 4105 89
all 4106
imp 4107 89
= 1014 3699
* 732 1016
= 169 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 772
all 4115
all 4116
s 3864
* 4118 5
s 4119
= 900 4120
imp 4121 89
all 4122
imp 4123 89
* 1 4120
+ 4125 379
= 17 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4124 4131
imp 4132 89
imp 4133 89
imp 4117 4134
imp 4135 89
imp 4136 89
imp 748 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 1089 3195
imp 4146 89
imp 4147 89
imp 4145 4148
imp 4149 89
imp 4150 89
imp 4109 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4108 4165
imp 4166 89
imp 4104 4167
imp 4168 89
= 3425 3689
imp 4170 89
imp 3400 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 3396 4176
imp 4177 89
imp 3423 4178
imp 4179 89
= 4099 17
imp 4181 89
all 4182
imp 4183 89
imp 4184 191
= 25 3689
imp 4186 89
all 4187
imp 4188 89
= 890 3699
imp 4145 1766
imp 4191 89
imp 4192 89
imp 4190 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4189 4207
imp 4208 89
imp 4185 4209
imp 4210 89
imp 4211 121
imp 4180 4212
imp 4169 4213
all 4214
all 4215
= 577 534
imp 4217 89
all 4218
imp 4219 89
imp 4220 3188
+ 534 1
= 4222 127
imp 4223 89
all 4224
imp 4225 89
+ 929 112
= 4227 534
= 577 1027
imp 4229 89
all 4230
imp 4231 89
+ 1032 127
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 89
imp 1023 4241
imp 4242 89
imp 4243 89
imp 748 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 3195
imp 4253 89
imp 4254 89
imp 1827 4255
imp 4256 89
imp 4257 89
imp 4228 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4226 4272
imp 4273 89
imp 4221 4274
imp 4275 89
imp 4276 3665
all 4277
all 4278
all 4279
spec 3670 17 3810
spec 4280 3401 4281
spec 4216 5 4282
spec 4097 112 4283
spec 3971 1 4284
mp 3748 4285 3810
+ 3401 0
= 4287 3401
imp 4288 89
imp 3396 4289
imp 4290 89
imp 3842 3934
* 732 5
+ 4293 1
= 4294 3850
imp 4295 89
imp 3400 4296
imp 4297 89
imp 4298 4062
all 4299
= 3265 3972
imp 4301 89
imp 438 4302
imp 4303 89
= 3355 3689
imp 4305 89
imp 3354 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 508 4311
imp 4312 89
imp 3350 4313
imp 4314 89
imp 4304 4315
all 4316
all 4317
spec 3675 3401 3810
spec 4318 732 4319
spec 4300 112 4320
spec 4292 0 4321
+ 51 51
= 4323 732
spec 3394 51 3810
= 1 732
= 1 4323
= 4323 1
+ 51 0
s 4329
= 4330 193
add0 51
law 4332
refl 4330
law 4334
subst 4331 4329 51 4333 4335
addS 51 0
law 4337
subst 4328 4330 732 4336 4338
refl 4323
law 4340
subst 4327 4323 732 4339 4341
refl 732
law 4343
subst 4326 732 4323 4342 4344
mp 4324 4325 4345
intro 4346
mp 3396 3810 4347
+ 3677 0
= 4349 1
+ 112 112
= 1 3677
= 3677 1
* 4323 112
* 4323 127
= 4355 1
* 51 112
+ 4357 4357
+ 2213 2213
= 4359 1
+ 112 4357
+ 127 2213
= 4362 128
spec 56 112 3810
refl 4361
law 4365
subst 4363 4357 112 4364 4366
+ 1 2213
= 4359 4368
refl 4358
law 4370
subst 4369 4357 112 4364 4371
subst 4360 4361 4351 4367 4372
* 4323 1
+ 55 55
= 4374 4375
+ 51 5
* 4377 1
+ 55 59
= 4378 4379
all 4380
spec 80 51 3810
spec 4381 51 4382
spec 4376 112 4383
subst 4356 4358 4351 4373 4384
* 1 127
= 3677 4386
refl 3401
law 4388
subst 4387 732 4323 4342 4389
subst 4353 4354 4351 4385 4390
subst 4352 3401 4351 4391 4389
+ 4351 0
add0 4351
law 4394
+ 1 0
= 4349 4396
refl 4287
law 4398
subst 4397 3401 4351 4391 4399
subst 4350 4393 4351 4395 4400
subst 4350 4351 3401 4392 4401
mp 4288 4348 4402
intro 4403
mp 4291 4322 4404
mp 3849 4286 4405
mp 3782 4406 3810
intro 4407
intro 4408
gen 4409
gen 4410
gen 4411
gen 4412
mp 3788 3835 4413
intro 4414
= 0 17
= 0 1
imp 4417 89
imp 244 4418
spec 189 0 3810
spec 4419 17 4420
= 231 168
imp 4422 89
all 4423
imp 4424 89
imp 186 244
imp 4425 4426
imp 108 244
imp 240 4428
all 4429
spec 125 51 3810
spec 4430 193 4431
spec 4427 17 4432
imp 97 235
spec 175 0 3810
spec 4434 1 4435
spec 97 1 3810
mp 97 4436 4437
mp 235 4433 4438
mp 438 3810 3810
intro 4440
intro 4441
mp 3268 3810 4442
intro 4443
dne 4444
mp 438 4439 4445
mp 508 4421 4446
refl 17
law 4448
subst 3279 17 0 3810 4449
mp 4416 4447 4450
intro 4451
dne 4452
intro 4453
mp 3350 3810 4454
spec 3360 1 3810
mp 3269 4456 3810
intro 4457
intro 4458
mp 3363 4455 4459
intro 4460
intro 4461
gen 4462
gen 4463
gen 4464
gen 4465
mp 3676 4415 4466
intro 4467
= 3246 17
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 1608 89
= 900 5
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
= 8 379
imp 4480 89
all 4481
imp 4482 89
imp 4479 4483
spec 1347 112 3810
spec 4484 127 4485
mp 4474 4486 3810
= 128 17
imp 4488 89
all 4489
imp 4490 89
imp 3554 1492
imp 1534 1854
imp 4493 89
imp 4494 89
imp 3560 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 3559 4509
imp 4510 89
imp 4492 4511
imp 4512 89
imp 4478 3836
= 1262 705
imp 1311 4027
imp 4516 89
imp 4517 89
imp 1534 4518
imp 4519 89
imp 4520 89
imp 4515 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4483 4535
imp 4536 89
imp 4514 4537
imp 4538 89
= 3838 527
imp 4540 89
imp 3400 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 3396 4546
imp 4547 89
imp 3837 4548
imp 4549 89
= 3443 17
imp 4551 89
all 4552
imp 4553 89
imp 4554 1007
= 25 527
imp 4556 89
all 4557
imp 4558 89
= 890 794
imp 964 1095
imp 4561 89
imp 4562 89
imp 3479 4563
imp 4564 89
imp 4565 89
imp 4560 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4559 4580
imp 4581 89
imp 4555 4582
imp 4583 89
= 3443 127
imp 4585 89
all 4586
imp 4587 89
imp 4588 191
= 128 527
imp 4590 89
all 4591
imp 4592 89
= 1498 794
imp 3479 3761
imp 4595 89
imp 4596 89
imp 4594 4597
imp 4598 89
imp 4599 89
all 4600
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
imp 4593 4611
imp 4612 89
imp 4589 4613
imp 4614 89
= 3246 5
imp 4616 89
all 4617
imp 4618 89
imp 4615 4619
imp 4584 4620
imp 2821 4621
imp 4550 4622
= 3923 534
imp 4624 89
imp 3400 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 3396 4630
imp 4631 89
imp 3922 4632
imp 4633 89
imp 2577 1492
imp 1052 1854
imp 4636 89
imp 4637 89
imp 2583 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 2582 4652
imp 4653 89
imp 4635 4654
imp 4655 89
= 1002 379
imp 4657 89
all 4658
imp 4659 89
imp 4660 191
= 3246 534
imp 4662 89
all 4663
imp 4664 89
= 3614 929
imp 1052 3947
imp 4667 89
imp 4668 89
imp 4666 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4665 4683
imp 4684 89
imp 4661 4685
imp 4686 89
imp 4687 108
imp 4656 4688
imp 3559 4689
imp 4634 4690
all 4691
= 3402 705
imp 4693 89
imp 3400 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 3396 4699
imp 4700 89
imp 3392 4701
imp 4702 89
= 2090 127
imp 4704 89
all 4705
imp 4706 89
imp 4707 1492
= 128 705
imp 4709 89
all 4710
imp 4711 89
= 1498 892
imp 2136 1578
imp 4714 89
imp 4715 89
imp 4713 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4712 4730
imp 4731 89
imp 4708 4732
imp 4733 89
imp 2157 108
imp 4734 4735
imp 132 4736
imp 4703 4737
all 4738
all 4739
= 3402 794
imp 4741 89
imp 3400 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 3396 4747
imp 4748 89
imp 3392 4749
imp 4750 89
+ 901 1
= 4752 127
imp 4753 89
all 4754
imp 4755 89
imp 4756 1492
= 128 794
imp 4758 89
all 4759
imp 4760 89
= 1498 1061
v n17
= 169 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 772
all 4768
all 4769
* 2363 5
s 4771
= 900 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 379
= 17 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
imp 4785 89
imp 4770 4786
imp 4787 89
imp 4788 89
imp 748 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 1578
imp 4798 89
imp 4799 89
imp 4762 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4761 4814
imp 4815 89
imp 4757 4816
imp 4817 89
= 4752 112
imp 4819 89
all 4820
imp 4821 89
imp 4822 191
= 113 794
imp 4824 89
all 4825
imp 4826 89
= 1802 1061
imp 4797 1879
imp 4829 89
imp 4830 89
imp 4828 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4827 4845
imp 4846 89
imp 4823 4847
imp 4848 89
imp 4849 108
imp 4818 4850
imp 132 4851
imp 4751 4852
all 4853
all 4854
all 4855
spec 3589 127 3810
spec 4856 1 4857
spec 4740 17 4858
spec 4692 112 4859
spec 4623 5 4860
mp 3413 4861 3810
= 680 5
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
= 577 5
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4872 378
spec 1347 17 3810
spec 4873 1 4874
= 900 379
imp 4876 89
all 4877
imp 4878 89
spec 181 127 3810
* 732 298
+ 4881 1
= 4882 379
imp 4883 89
all 4884
imp 4885 89
= 900 4881
imp 4887 89
all 4888
imp 4889 89
* 732 576
= 3443 4891
imp 4892 89
all 4893
imp 4894 89
+ 4891 1
= 4896 5
imp 4897 89
all 4898
imp 4899 89
= 3443 5
imp 4901 89
all 4902
imp 4903 89
imp 4900 4904
imp 4895 4905
= 1002 17
imp 4907 89
all 4908
imp 4909 89
= 1002 5
imp 4911 89
all 4912
imp 4913 89
imp 108 4914
imp 4910 4915
all 4916
* 732 168
spec 125 576 3810
spec 4917 4918 4919
spec 4906 127 4920
imp 3391 191
= 4294 527
imp 4923 89
imp 3400 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 3396 4929
imp 4930 89
imp 4922 4931
imp 4932 89
* 732 6
= 3443 4934
imp 4935 89
all 4936
imp 4937 89
imp 4933 4938
imp 3396 4939
= 3265 534
imp 4941 89
imp 438 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 240 4947
imp 4948 89
imp 3380 4949
imp 4950 89
= 1002 3603
imp 4952 89
all 4953
imp 4954 89
imp 4951 4955
imp 240 4956
all 4957
spec 3611 127 3810
spec 4958 732 4959
spec 4940 17 4960
spec 235 51 3810
mp 3396 4961 4962
mp 3413 4963 3810
mp 4890 4921 4964
+ 298 298
+ 4966 1
= 4967 379
imp 4968 89
all 4969
imp 4970 89
= 4882 4966
imp 4972 89
all 4973
imp 4974 89
+ 576 576
= 4896 4976
imp 4977 89
all 4978
imp 4979 89
+ 4976 1
= 4981 5
imp 4982 89
all 4983
imp 4984 89
imp 4985 4900
imp 4980 4986
* 732 578
+ 4988 1
= 4989 17
imp 4990 89
all 4991
imp 4992 89
= 4989 5
imp 4994 89
all 4995
imp 4996 89
imp 108 4997
imp 4993 4998
all 4999
+ 168 168
spec 125 4918 3810
spec 5000 5001 5002
spec 4987 127 5003
= 4918 5001
= 4881 1
imp 5006 4900
spec 110 4918 3810
spec 5007 5001 5008
+ 17 17
+ 51 5010
+ 51 5011
= 1 4966
= 4966 1
+ 51 17
+ 5015 5015
+ 51 112
+ 5017 5017
= 5018 1
+ 17 5015
+ 51 5020
+ 112 5017
+ 51 5022
= 5023 231
+ 112 231
+ 51 113
= 5025 5026
+ 127 8
+ 5 128
= 5028 5029
all 5030
spec 34 17 3810
spec 5031 51 5032
spec 5027 17 5033
refl 5021
law 5035
subst 5024 5020 5011 5034 5036
+ 5017 1
= 5038 5026
+ 4377 1
+ 51 8
= 5040 5041
all 5042
spec 23 51 3810
spec 5043 17 5044
spec 5039 5015 5045
subst 5019 5021 5012 5037 5046
+ 5015 168
+ 5017 298
= 5049 5038
= 298 1
+ 1 112
= 113 5052
spec 15 17 3810
spec 5053 51 5054
= 1 2689
= 2689 1
+ 17 0
s 5058
+ 112 0
s 5060
= 5061 193
add0 17
law 5063
refl 5059
law 5065
subst 5062 5058 17 5064 5066
addS 17 0
law 5068
subst 5057 5059 168 5067 5069
refl 2803
law 5071
subst 5056 2803 168 5070 5072
subst 5051 2803 5015 5055 5073
refl 5048
law 5075
subst 5050 168 5015 5074 5076
+ 1 298
= 4966 5078
refl 5001
law 5080
subst 5079 168 5015 5074 5081
subst 5014 5048 5016 5077 5082
subst 5014 5016 5012 5047 5083
subst 5013 5001 5012 5084 5081
* 4323 5015
* 4323 5017
= 5087 1
* 51 5015
+ 5089 5089
* 51 5017
+ 5091 5091
= 5092 1
+ 5015 5089
+ 5017 5091
= 5095 5038
= 5091 1
* 51 51
* 51 17
+ 5098 5099
+ 5098 4357
= 5101 1
+ 51 5099
+ 51 4357
= 5104 231
spec 56 17 3810
refl 5103
law 5107
subst 5105 5099 17 5106 5108
+ 1 4357
= 5101 5110
spec 56 51 3810
refl 5100
law 5113
subst 5111 5098 51 5112 5114
subst 5102 5103 5015 5109 5115
* 51 231
+ 5098 55
= 5117 5118
* 51 8
+ 734 55
= 5120 5121
all 5122
spec 74 51 3810
spec 5123 51 5124
spec 5119 17 5125
subst 5097 5100 5015 5116 5126
refl 5094
law 5128
subst 5096 5089 5015 5127 5129
+ 1 5091
= 5092 5131
refl 5090
law 5133
subst 5132 5089 5015 5127 5134
subst 5093 5094 5016 5130 5135
spec 4376 5015 4383
subst 5088 5090 5016 5136 5137
subst 5088 5016 5012 5047 5138
* 4323 168
* 4323 298
= 5141 4374
refl 5140
law 5143
subst 5142 168 5015 5074 5144
* 1 298
= 4881 5146
refl 4918
law 5148
subst 5147 732 4323 4342 5149
subst 5006 5140 5086 5145 5150
subst 5006 5086 5012 5139 5151
subst 5006 5012 5001 5085 5152
mp 5005 5009 5153
mp 4975 5004 5154
+ 527 5
+ 5156 1
= 5157 379
imp 5158 89
all 5159
imp 5160 89
= 4967 5156
imp 5162 89
all 5163
imp 5164 89
+ 534 17
= 4981 5166
imp 5167 89
all 5168
imp 5169 89
+ 5166 1
= 5171 5
imp 5172 89
all 5173
imp 5174 89
imp 5175 4985
imp 5170 5176
+ 578 578
+ 5178 1
= 5179 17
imp 5180 89
all 5181
imp 5182 89
= 5179 5
imp 5184 89
all 5185
imp 5186 89
imp 108 5187
imp 5183 5188
all 5189
spec 125 5001 3810
spec 5190 3246 5191
spec 5177 127 5192
= 680 527
imp 5194 89
all 5195
imp 5196 89
+ 534 5
= 4981 5198
imp 5199 89
all 5200
imp 5201 89
imp 4871 5202
imp 4220 5203
= 900 705
imp 5205 89
all 5206
imp 5207 89
+ 578 17
+ 5209 1
+ 705 5
= 5210 5211
imp 5212 89
all 5213
imp 5214 89
imp 108 5215
imp 5208 5216
all 5217
= 3443 112
imp 5219 89
all 5220
imp 5221 89
+ 844 17
+ 5223 1
= 5224 135
imp 5225 89
all 5226
imp 5227 89
imp 108 5228
imp 5222 5229
all 5230
all 5231
spec 144 168 3810
spec 5232 379 5233
spec 5218 168 5234
spec 5204 1 5235
= 1009 112
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
= 4222 5
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
= 7 534
imp 5247 89
all 5248
imp 5249 89
imp 5246 5250
spec 574 379 3810
spec 5251 17 5252
mp 5241 5253 3810
mp 5197 5236 5254
mp 4866 5255 3810
mp 5165 5193 5256
= 5156 1
imp 5258 5175
spec 110 3246 3810
spec 5259 127 5260
mp 3247 5261 3810
mp 5161 5257 5262
mp 4971 5155 5263
mp 4886 4965 5264
mp 4879 4880 5265
intro 5266
mp 4867 4875 5267
mp 279 4862 5268
= 900 527
imp 5270 89
all 5271
imp 5272 89
imp 5273 3836
= 1009 379
imp 5275 89
all 5276
imp 5277 89
= 1014 705
imp 1089 4027
imp 5280 89
imp 5281 89
imp 1534 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5278 5299
imp 5300 89
imp 5274 5301
imp 5302 89
= 5156 379
= 3443 534
imp 5305 89
all 5306
imp 5307 89
imp 5308 191
= 4222 527
imp 5310 89
all 5311
imp 5312 89
= 4227 794
imp 4252 1649
imp 5315 89
imp 5316 89
imp 3479 5317
imp 5318 89
imp 5319 89
imp 5314 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5313 5334
imp 5335 89
imp 5309 5336
imp 5337 89
imp 4554 191
imp 3479 1766
imp 5340 89
imp 5341 89
imp 4560 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 4559 5356
imp 5357 89
imp 5339 5358
imp 5359 89
imp 5338 5360
imp 5304 5361
= 5198 527
= 1002 705
imp 5364 89
all 5365
imp 5366 89
imp 5367 191
+ 705 1
= 5369 534
imp 5370 89
all 5371
imp 5372 89
+ 892 112
= 5374 929
= 577 2111
imp 5376 89
all 5377
imp 5378 89
+ 2116 127
= 17 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5379 5385
imp 5386 89
imp 5387 89
imp 2108 5388
imp 5389 89
imp 5390 89
imp 748 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 1649
imp 5400 89
imp 5401 89
imp 1052 5402
imp 5403 89
imp 5404 89
imp 5375 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5373 5419
imp 5420 89
imp 5368 5421
imp 5422 89
imp 4910 191
= 25 534
imp 5425 89
all 5426
imp 5427 89
= 890 929
imp 1052 1766
imp 5430 89
imp 5431 89
imp 5429 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5428 5446
imp 5447 89
imp 5424 5448
imp 5449 89
imp 5423 5450
imp 5363 5451
all 5452
= 18 534
= 2090 17
imp 5455 89
all 5456
imp 5457 89
imp 5458 191
= 25 705
imp 5460 89
all 5461
imp 5462 89
= 890 892
imp 2136 1766
imp 5465 89
imp 5466 89
imp 5464 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5463 5481
imp 5482 89
imp 5459 5483
imp 5484 89
imp 2157 5485
imp 5454 5486
all 5487
all 5488
spec 2848 127 3810
spec 5489 379 5490
spec 5453 1 5491
spec 5362 112 5492
mp 3247 5493 3810
mp 5303 5494 3810
mp 4539 5269 5495
mp 4513 5496 3810
mp 4491 3810 5497
intro 5498
gen 5499
mp 3249 4487 5500
intro 5501
dne 5502
mp 121 3810 5503
intro 5504
imp 5273 191
imp 1089 1649
imp 5507 89
imp 5508 89
imp 1534 5509
imp 5510 89
imp 5511 89
imp 5279 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5278 5526
imp 5527 89
imp 5506 5528
imp 5529 89
imp 5530 191
imp 5273 5531
imp 5360 191
imp 4554 5533
all 5534
spec 1791 112 3810
spec 5535 127 5536
spec 5532 17 5537
mp 1608 5538 3810
mp 3663 5539 3810
subst 3279 17 0 5540 4449
subst 204 0 17 5541 4437
mp 121 3810 5542
intro 5543
mp 4474 5505 5544
intro 5545
dne 5546
mp 121 3810 5547
intro 5548
imp 3581 650
imp 5303 5550
imp 5240 5551
imp 3413 5552
imp 5308 1492
imp 4252 1575
imp 5555 89
imp 5556 89
imp 3479 5557
imp 5558 89
imp 5559 89
imp 5314 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5313 5574
imp 5575 89
imp 5554 5576
imp 5577 89
imp 4615 108
imp 5578 5579
imp 4226 5580
imp 4550 5581
all 5582
= 3402 534
imp 5584 89
imp 3400 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 3396 5590
imp 5591 89
imp 3392 5592
imp 5593 89
= 5369 112
imp 5595 89
all 5596
imp 5597 89
imp 5367 1492
imp 5399 1575
imp 5600 89
imp 5601 89
imp 1052 5602
imp 5603 89
imp 5604 89
imp 5375 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5373 5619
imp 5620 89
imp 5599 5621
imp 5622 89
imp 2604 108
imp 5623 5624
imp 5598 5625
imp 5594 5626
all 5627
all 5628
all 4740
spec 3589 112 3810
spec 5630 127 5631
spec 5629 5 5632
spec 5583 17 5633
spec 5553 1 5634
mp 3436 5635 3810
mp 4472 5636 3810
mp 3663 5637 3810
mp 2843 5638 3810
mp 121 3810 5639
intro 5640
mp 4473 5549 5641
intro 5642
dne 5643
intro 5644
intro 5645
intro 5646
gen 5647
gen 5648
gen 5649
gen 5650
gen 5651
mp 3671 4468 5652
intro 5653
mp 3381 3810 3810
intro 5655
intro 5656
mp 3383 3810 5657
intro 5658
dne 5659
mp 240 5660 3810
* 112 168
= 577 5662
imp 5663 89
all 5664
imp 5665 89
+ 5 363
s 5667
+ 5668 1
= 5669 5662
imp 5670 89
all 5671
imp 5672 89
= 577 5668
imp 5674 89
all 5675
imp 5676 89
+ 17 3321
s 5678
= 900 5679
imp 5680 89
all 5681
imp 5682 89
+ 5679 1
= 5684 5
imp 5685 89
all 5686
imp 5687 89
imp 5688 4478
imp 5683 5689
imp 108 4904
imp 4554 5691
all 5692
+ 1 69
s 5694
spec 125 298 3810
spec 5693 5695 5696
spec 5690 3603 5697
= 298 5695
= 576 1
imp 5700 4478
spec 110 298 3810
spec 5701 5695 5702
= 576 193
= 127 1
= 460 1
* 5 17
+ 1 5707
= 1 5667
= 5667 8
= 253 3032
spec 66 17 3810
spec 5711 5 5712
refl 5694
law 5714
subst 5710 69 5707 5713 5715
subst 5709 5694 5708 5716 5715
+ 5707 1
* 17 112
+ 5719 1
+ 1 5719
= 5720 5721
spec 15 5707 3810
spec 5722 1 5723
= 460 13
refl 3265
law 5726
subst 5725 69 5707 5713 5727
subst 5706 5718 5708 5724 5728
subst 5706 5708 5694 5717 5729
= 1 460
subst 5731 3265 112 3810 5727
subst 5705 3265 5694 5730 5732
refl 298
law 5734
subst 5704 112 5694 5733 5735
mp 5699 5703 5736
mp 5677 5698 5737
+ 112 363
+ 5739 1
= 5740 5662
imp 5741 89
all 5742
imp 5743 89
= 5669 5739
imp 5745 89
all 5746
imp 5747 89
+ 127 3321
= 5684 5749
imp 5750 89
all 5751
imp 5752 89
+ 5749 1
= 5754 5
imp 5755 89
all 5756
imp 5757 89
imp 5758 5688
imp 5753 5759
* 379 127
+ 112 5761
s 5762
+ 5763 1
= 5764 17
imp 5765 89
all 5766
imp 5767 89
= 5764 5
imp 5769 89
all 5770
imp 5771 89
imp 108 5772
imp 5768 5773
all 5774
+ 17 69
spec 125 5695 3810
spec 5775 5776 5777
spec 5760 3603 5778
= 3355 363
imp 5780 89
all 5781
imp 5782 89
= 169 127
imp 5784 89
all 5785
imp 5786 89
+ 3321 1
= 5788 5
imp 5789 89
all 5790
imp 5791 89
+ 127 5
= 5684 5793
imp 5794 89
all 5795
imp 5796 89
imp 5792 5797
imp 5787 5798
+ 112 17
s 5800
+ 5801 1
= 5802 490
imp 5803 89
all 5804
imp 5805 89
imp 108 5806
imp 3320 5807
all 5808
spec 3601 1 3810
spec 3600 17 5810
spec 5809 69 5811
spec 5799 69 5812
mp 438 5813 3810
spec 92 69 3810
mp 5783 5814 5815
mp 5748 5779 5816
= 5776 3603
= 5739 1
imp 5819 5758
spec 110 5776 3810
spec 5820 3603 5821
+ 5707 17
= 1 5662
= 5662 1
* 17 4377
* 112 5015
= 5827 1
+ 17 5707
spec 5053 5707 5054
* 17 51
+ 5831 69
* 112 51
+ 5833 363
= 5834 1
= 5739 113
refl 5776
law 5837
subst 5836 69 5707 5713 5838
+ 1 363
= 5834 5840
spec 53 17 3810
refl 5832
law 5843
subst 5841 5831 17 5842 5844
subst 5835 5776 5829 5839 5845
* 112 231
+ 5833 253
= 5847 5848
* 127 8
* 127 1
+ 3331 5851
= 5850 5852
all 5853
spec 74 17 3810
spec 5854 51 5855
spec 5849 5 5856
subst 5828 5832 5829 5846 5857
subst 5828 5829 5823 5830 5858
= 5662 253
= 168 1
+ 5 51
= 25 42
spec 15 5 3810
spec 5863 51 5864
= 1 2803
= 2803 1
+ 5 0
s 5868
= 5059 193
add0 5
law 5871
refl 5869
law 5873
subst 5870 5868 5 5872 5874
addS 5 0
law 5876
subst 5867 5869 6 5875 5877
refl 5862
law 5879
subst 5866 5862 6 5878 5880
subst 5861 5862 4377 5865 5881
refl 3603
law 5883
subst 5860 6 4377 5882 5884
subst 5825 5826 5823 5859 5885
subst 5824 3603 5823 5886 5884
subst 5819 5829 5823 5830 5839
subst 5819 5823 3603 5887 5888
mp 5818 5822 5889
mp 5744 5817 5890
mp 5673 5738 5891
intro 5892
mp 3266 3810 3810
intro 5894
intro 5895
mp 3268 3810 5896
intro 5897
dne 5898
mp 3266 5893 5899
intro 5900
mp 438 5901 4445
intro 5902
mp 3269 5903 3810
mp 5666 3810 5904
intro 5905
gen 5906
mp 3271 5661 5907
intro 5908
dne 5909
intro 5910
intro 5911
gen 5912
gen 5913
gen 5914
mp 3612 5654 5915
intro 5916
+ 576 17
+ 5918 1
= 5919 135
imp 5920 89
all 5921
imp 5922 89
= 3592 5918
imp 5924 89
all 5925
imp 5926 89
s 890
+ 5928 1
+ 578 112
= 5929 5930
imp 5931 89
all 5932
imp 5933 89
+ 5930 1
= 5935 5
imp 5936 89
all 5937
imp 5938 89
= 5929 5
imp 5940 89
all 5941
imp 5942 89
imp 5939 5943
imp 5934 5944
+ 3086 1
= 5946 17
imp 5947 89
all 5948
imp 5949 89
= 5946 5
imp 5951 89
all 5952
imp 5953 89
imp 108 5954
imp 5950 5955
all 5956
+ 298 5
s 135
spec 125 5959 3810
spec 5957 5958 5960
spec 5945 25 5961
= 5959 5958
= 3591 1
imp 5964 5943
spec 110 5959 3810
spec 5965 5958 5966
= 1 5918
s 128
= 577 5969
spec 11 112 3810
spec 5970 5 5971
refl 5958
law 5973
subst 5968 5958 5959 5972 5974
mp 5963 5967 5975
mp 5927 5962 5976
= 5935 5793
imp 5978 89
all 5979
imp 5980 89
imp 121 5981
imp 1491 5982
= 3443 379
imp 5984 89
all 5985
imp 5986 89
= 5224 490
imp 5988 89
all 5989
imp 5990 89
imp 108 5991
imp 5987 5992
all 5993
+ 1001 17
+ 5995 1
= 5996 135
imp 5997 89
all 5998
imp 5999 89
imp 108 6000
imp 2577 6001
all 6002
all 6003
spec 144 298 3810
spec 6004 17 6005
spec 5994 5 6006
spec 5983 1 6007
mp 1796 6008 3810
mp 108 6009 3810
mp 5923 5977 6010
intro 6011
intro 6012
gen 6013
gen 6014
gen 6015
gen 6016
mp 3602 5917 6017
intro 6018
= 3443 490
imp 6020 89
all 6021
imp 6022 89
imp 6023 1492
+ 490 1
= 6025 527
imp 6026 89
all 6027
imp 6028 89
+ 705 127
+ 6030 112
= 6031 794
+ 1024 794
= 169 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 772
all 6038
all 6039
+ 892 534
s 6041
* 6042 5
s 6043
= 577 6044
imp 6045 89
all 6046
imp 6047 89
* 1 6044
+ 6049 127
= 17 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6048 6055
imp 6056 89
imp 6057 89
imp 6040 6058
imp 6059 89
imp 6060 89
imp 748 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6069 1575
imp 6070 89
imp 6071 89
imp 3479 6072
imp 6073 89
imp 6074 89
imp 6032 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6029 6089
imp 6090 89
imp 6024 6091
imp 6092 89
= 6025 127
imp 6094 89
all 6095
imp 6096 89
+ 527 17
+ 6098 1
= 6099 379
imp 6100 89
all 6101
imp 6102 89
= 1002 6098
imp 6104 89
all 6105
imp 6106 89
imp 6107 191
= 6099 534
imp 6109 89
all 6110
imp 6111 89
+ 794 379
+ 6113 112
= 6114 929
+ 1053 929
= 169 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 772
all 6121
all 6122
+ 1061 705
s 6124
* 6125 5
s 6126
= 577 6127
imp 6128 89
all 6129
imp 6130 89
* 1 6127
+ 6132 127
= 17 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6131 6138
imp 6139 89
imp 6140 89
imp 6123 6141
imp 6142 89
imp 6143 89
imp 748 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 1649
imp 6153 89
imp 6154 89
imp 1052 6155
imp 6156 89
imp 6157 89
imp 6115 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6112 6172
imp 6173 89
imp 6108 6174
imp 6175 89
imp 6176 650
imp 6103 6177
= 5171 527
imp 6179 89
all 6180
imp 6181 89
= 2090 5166
imp 6183 89
all 6184
imp 6185 89
imp 6186 191
= 5171 705
imp 6188 89
all 6189
imp 6190 89
+ 929 379
+ 6192 112
= 6193 892
+ 1016 929
= 169 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 772
all 6200
all 6201
+ 1024 705
s 6203
* 6204 5
s 6205
= 577 6206
imp 6207 89
all 6208
imp 6209 89
* 1 6206
+ 6211 127
= 17 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6210 6217
imp 6218 89
imp 6219 89
imp 6202 6220
imp 6221 89
imp 6222 89
imp 748 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 1649
imp 6232 89
imp 6233 89
imp 2136 6234
imp 6235 89
imp 6236 89
imp 6194 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6191 6251
imp 6252 89
imp 6187 6253
imp 6254 89
imp 6255 4619
imp 6182 6256
all 6257
imp 5987 3188
= 3246 527
imp 6260 89
all 6261
imp 6262 89
= 3614 794
imp 3479 3642
imp 6265 89
imp 6266 89
imp 6264 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6263 6281
imp 6282 89
imp 6259 6283
imp 6284 89
imp 1006 191
imp 1052 5509
imp 6287 89
imp 6288 89
imp 1015 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 1013 6303
imp 6304 89
imp 6286 6305
imp 6306 89
+ 705 17
+ 6308 1
= 6309 534
imp 6310 89
all 6311
imp 6312 89
= 4752 6308
imp 6314 89
all 6315
imp 6316 89
imp 6317 191
= 6309 794
imp 6319 89
all 6320
imp 6321 89
+ 892 379
+ 6323 112
= 6324 1061
+ 2101 929
= 169 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 772
all 6331
all 6332
+ 1053 705
s 6334
* 6335 5
s 6336
= 577 6337
imp 6338 89
all 6339
imp 6340 89
* 1 6337
+ 6342 127
= 17 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6341 6348
imp 6349 89
imp 6350 89
imp 6333 6351
imp 6352 89
imp 6353 89
imp 748 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 1649
imp 6363 89
imp 6364 89
imp 4797 6365
imp 6366 89
imp 6367 89
imp 6325 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6322 6382
imp 6383 89
imp 6318 6384
imp 6385 89
imp 6386 121
imp 6313 6387
all 6388
all 6389
imp 6307 6390
imp 4634 6391
= 3425 705
imp 6393 89
imp 3400 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 3396 6399
imp 6400 89
imp 3423 6401
imp 6402 89
= 2090 534
imp 6404 89
all 6405
imp 6406 89
imp 6407 191
= 4222 705
imp 6409 89
all 6410
imp 6411 89
= 4227 892
imp 2136 5317
imp 6414 89
imp 6415 89
imp 6413 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6412 6430
imp 6431 89
imp 6408 6432
imp 6433 89
+ 794 17
+ 6435 1
= 6436 127
imp 6437 89
all 6438
imp 6439 89
+ 1542 1
= 6441 6435
imp 6442 89
all 6443
imp 6444 89
imp 6445 191
= 6436 929
imp 6447 89
all 6448
imp 6449 89
+ 1061 379
+ 6451 112
= 6452 1024
= 169 2266
imp 6454 89
all 6455
imp 6456 89
imp 6457 772
all 6458
all 6459
s 2101
* 6461 5
s 6462
= 900 6463
imp 6464 89
all 6465
imp 6466 89
* 1 6463
+ 6468 379
= 17 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6467 6474
imp 6475 89
imp 6476 89
imp 6460 6477
imp 6478 89
imp 6479 89
imp 748 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
+ 4763 929
= 169 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 772
all 6494
all 6495
+ 1016 705
s 6497
* 6498 5
s 6499
= 577 6500
imp 6501 89
all 6502
imp 6503 89
* 1 6500
+ 6505 127
= 17 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6504 6511
imp 6512 89
imp 6513 89
imp 6496 6514
imp 6515 89
imp 6516 89
imp 748 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 1649
imp 6526 89
imp 6527 89
imp 6488 6528
imp 6529 89
imp 6530 89
imp 6453 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6450 6545
imp 6546 89
imp 6446 6547
imp 6548 89
imp 6549 121
imp 6440 6550
all 6551
all 6552
imp 6434 6553
imp 6403 6554
all 6555
= 3425 794
imp 6557 89
imp 3400 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 3396 6563
imp 6564 89
imp 3423 6565
imp 6566 89
+ 1507 1
= 6568 3437
imp 6569 89
all 6570
imp 6571 89
imp 6572 191
= 3438 892
imp 6574 89
all 6575
imp 6576 89
= 3454 1053
v n19
= 169 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 772
all 6584
all 6585
s 4763
* 6587 5
s 6588
= 900 6589
imp 6590 89
all 6591
imp 6592 89
* 1 6589
+ 6594 379
= 17 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 6593 6600
imp 6601 89
imp 6602 89
imp 6586 6603
imp 6604 89
imp 6605 89
imp 748 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 3519
imp 6615 89
imp 6616 89
imp 6578 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6577 6631
imp 6632 89
imp 6573 6633
imp 6634 89
imp 6635 121
imp 3442 6636
all 6637
all 6638
imp 4849 6639
imp 6567 6640
all 6641
all 6642
spec 3549 379 3810
spec 6643 127 6644
spec 6556 112 6645
spec 6392 17 6646
mp 4550 6647 3810
mp 6285 6648 3810
spec 6258 1 6649
spec 6178 5 6650
= 490 1
= 6099 5
imp 6653 89
all 6654
imp 6655 89
imp 6652 6656
spec 110 128 3810
spec 6657 112 6658
mp 129 6659 3810
mp 6097 6651 6660
imp 4914 3188
= 8 534
imp 6663 89
all 6664
imp 6665 89
= 1262 929
imp 1311 3195
imp 6668 89
imp 6669 89
imp 1052 6670
imp 6671 89
imp 6672 89
imp 6667 6673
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
imp 6684 89
all 6685
imp 6686 89
imp 6666 6687
imp 6688 89
imp 6662 6689
imp 6690 89
= 1 490
refl 128
law 6693
subst 6692 128 112 3810 6694
subst 6691 112 128 6695 3810
mp 6093 6661 6696
mp 117 3810 6697
intro 6698
gen 6699
mp 131 3810 6700
intro 6701
dne 6702
intro 6703
intro 6704
intro 6705
intro 6706
gen 6707
gen 6708
gen 6709
gen 6710
gen 6711
mp 3590 6019 6712
intro 6713
+ 379 168
+ 6715 1
= 6716 127
imp 6717 89
all 6718
imp 6719 89
= 3443 6715
imp 6721 89
all 6722
imp 6723 89
imp 6724 191
= 6716 527
imp 6726 89
all 6727
imp 6728 89
+ 705 578
+ 6730 112
= 6731 794
+ 1024 1542
= 169 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 772
all 6738
all 6739
+ 892 937
s 6741
* 6742 5
s 6743
= 577 6744
imp 6745 89
all 6746
imp 6747 89
* 1 6744
+ 6749 127
= 17 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6748 6755
imp 6756 89
imp 6757 89
imp 6740 6758
imp 6759 89
imp 6760 89
imp 748 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 1649
imp 6770 89
imp 6771 89
imp 3479 6772
imp 6773 89
imp 6774 89
imp 6732 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6729 6789
imp 6790 89
imp 6725 6791
imp 6792 89
imp 6793 121
imp 6720 6794
all 6795
imp 3543 6796
all 6797
+ 127 0
+ 6799 1
= 6800 112
imp 6801 89
all 6802
imp 6803 89
= 900 6799
imp 6805 89
all 6806
imp 6807 89
imp 6808 191
= 6800 379
imp 6810 89
all 6811
imp 6812 89
+ 534 0
+ 6814 112
= 6815 705
+ 1061 0
= 169 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 772
all 6822
all 6823
+ 929 0
s 6825
* 6826 5
s 6827
= 577 6828
imp 6829 89
all 6830
imp 6831 89
* 1 6828
+ 6833 127
= 17 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6832 6839
imp 6840 89
imp 6841 89
imp 6824 6842
imp 6843 89
imp 6844 89
imp 748 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 1649
imp 6854 89
imp 6855 89
imp 1534 6856
imp 6857 89
imp 6858 89
imp 6816 6859
imp 6860 89
imp 6861 89
all 6862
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
imp 6813 6873
imp 6874 89
imp 6809 6875
imp 6876 89
imp 6877 108
imp 6804 6878
all 6879
ind 3543
imp 3338 121
spec 110 5 3810
spec 6882 1 6883
imp 1491 191
imp 1534 3761
imp 6886 89
imp 6887 89
imp 1499 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 1497 6902
imp 6903 89
imp 6885 6904
imp 6905 89
imp 5987 191
imp 3479 3947
imp 6908 89
imp 6909 89
imp 6264 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6263 6924
imp 6925 89
imp 6907 6926
imp 6927 89
imp 6928 3338
imp 6285 6929
imp 1006 1492
imp 1089 1575
imp 6932 89
imp 6933 89
imp 1052 6934
imp 6935 89
imp 6936 89
imp 1015 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 1013 6951
imp 6952 89
imp 6931 6953
imp 6954 89
imp 6307 104
imp 6955 6956
all 6957
imp 2094 1492
imp 2136 1854
imp 6960 89
imp 6961 89
imp 2100 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 2099 6976
imp 6977 89
imp 6959 6978
imp 6979 89
imp 2157 104
imp 6980 6981
all 6982
all 6983
spec 1905 127 3810
spec 6984 112 6985
spec 6958 5 6986
spec 6930 1 6987
mp 1599 6988 3810
imp 4904 1492
= 8 527
imp 6991 89
all 6992
imp 6993 89
= 1262 794
imp 1311 1575
imp 6996 89
imp 6997 89
imp 3479 6998
imp 6999 89
imp 7000 89
imp 6995 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 6994 7015
imp 7016 89
imp 6990 7017
imp 7018 89
add0 112
law 7020
subst 7019 5060 112 7021 3810
mp 6906 6989 7022
mp 104 6884 7023
intro 7024
intro 7025
gen 7026
mp 6880 6881 7027
= 1002 1802
imp 7029 89
all 7030
imp 7031 89
imp 7032 191
+ 1802 1
= 7034 534
imp 7035 89
all 7036
imp 7037 89
+ 794 527
+ 7039 112
= 7040 929
+ 1053 892
= 169 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 772
all 7047
all 7048
+ 1061 794
s 7050
* 7051 5
s 7052
= 577 7053
imp 7054 89
all 7055
imp 7056 89
* 1 7053
+ 7058 127
= 17 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7057 7064
imp 7065 89
imp 7066 89
imp 7049 7067
imp 7068 89
imp 7069 89
imp 748 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7078 1649
imp 7079 89
imp 7080 89
imp 1052 7081
imp 7082 89
imp 7083 89
imp 7041 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7038 7098
imp 7099 89
imp 7033 7100
imp 7101 89
imp 7102 89
all 7103
imp 5485 89
all 7105
imp 7106 89
spec 2072 379 3810
spec 7107 5793 7108
imp 108 4619
imp 4472 7110
= 1009 17
imp 7112 89
all 7113
imp 7114 89
= 1009 5
imp 7116 89
all 7117
imp 7118 89
imp 108 7119
imp 7115 7120
all 7121
spec 125 112 3810
spec 7122 1 7123
spec 7111 5 7124
= 7034 379
imp 7126 89
all 7127
imp 7128 89
+ 534 127
+ 7130 1
= 7131 527
imp 7132 89
all 7133
imp 7134 89
= 2090 7130
imp 7136 89
all 7137
imp 7138 89
imp 7139 191
= 7131 705
imp 7141 89
all 7142
imp 7143 89
+ 929 534
+ 7145 112
= 7146 892
+ 1016 1061
= 169 7148
imp 7149 89
all 7150
imp 7151 89
imp 7152 772
all 7153
all 7154
s 3480
* 7156 5
s 7157
= 577 7158
imp 7159 89
all 7160
imp 7161 89
* 1 7158
+ 7163 127
= 17 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7162 7169
imp 7170 89
imp 7171 89
imp 7155 7172
imp 7173 89
imp 7174 89
imp 748 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 1649
imp 7184 89
imp 7185 89
imp 2136 7186
imp 7187 89
imp 7188 89
imp 7147 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7144 7203
imp 7204 89
imp 7140 7205
imp 7206 89
imp 7207 4619
imp 7135 7208
spec 7209 1 3810
s 1802
+ 7211 1
= 7212 379
imp 7213 89
all 7214
imp 7215 89
= 7034 7211
imp 7217 89
all 7218
imp 7219 89
s 7130
= 7131 7221
imp 7222 89
all 7223
imp 7224 89
+ 7221 1
= 7226 5
imp 7227 89
all 7228
imp 7229 89
= 7131 5
imp 7231 89
all 7232
imp 7233 89
imp 7230 7234
imp 7225 7235
+ 3453 1
= 7237 17
imp 7238 89
all 7239
imp 7240 89
= 7237 5
imp 7242 89
all 7243
imp 7244 89
imp 108 7245
imp 7241 7246
all 7247
s 3437
spec 125 3437 3810
spec 7248 7249 7250
spec 7236 127 7251
spec 102 3437 3810
mp 7220 7252 7253
+ 527 298
= 7255 1
+ 17 379
+ 51 7257
= 1 7211
= 7211 1
+ 7257 51
+ 112 527
+ 7262 51
= 7263 1
+ 51 379
+ 17 7265
spec 5027 379 5033
+ 379 51
+ 17 7268
+ 112 2700
= 7270 113
+ 1 527
= 1009 7272
spec 15 379 3810
spec 7273 51 7274
refl 7269
law 7276
subst 7271 7268 7265 7275 7277
+ 7262 1
+ 112 1009
= 7279 7280
+ 5793 1
= 7282 5028
all 7283
spec 23 17 3810
spec 7284 379 7285
spec 7281 51 7286
subst 7264 7269 7266 7278 7287
subst 7264 7266 7258 7267 7288
s 7257
= 1 7263
+ 7257 0
s 7292
+ 7262 0
s 7294
= 7295 193
add0 7257
law 7297
refl 7293
law 7299
subst 7296 7292 7257 7298 7300
addS 7257 0
law 7302
subst 7264 7293 7290 7301 7303
refl 7261
law 7305
subst 7291 7261 7290 7304 7306
= 7211 193
spec 7273 17 7274
refl 7249
law 7310
subst 7308 3437 7257 7309 7311
subst 7260 7290 7261 7307 7312
subst 7260 7261 7258 7289 7313
subst 7259 7249 7258 7314 7311
+ 379 5015
+ 527 5017
= 7317 1
+ 51 3437
+ 51 1802
= 7320 231
refl 7319
law 7322
subst 7321 3437 7257 7309 7323
+ 527 231
+ 51 1009
= 7325 7326
+ 534 8
+ 5 4222
= 7328 7329
all 7330
spec 34 379 3810
spec 7331 51 7332
spec 7327 17 7333
subst 7318 7319 7258 7324 7334
= 7255 1009
refl 6715
law 7337
subst 7336 168 5015 5074 7338
subst 7256 7316 7258 7335 7339
subst 7256 7258 7249 7315 7340
subst 6994 6715 7249 7341 3810
mp 7216 7254 7342
mp 7129 7210 7343
mp 7102 7344 3810
mp 650 7125 7345
= 1002 7211
imp 7347 89
all 7348
imp 7349 89
imp 7350 1492
= 7212 534
imp 7352 89
all 7353
imp 7354 89
s 7039
+ 7356 112
= 7357 929
s 7042
= 169 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 772
all 7364
all 7365
s 7051
* 7367 5
s 7368
= 577 7369
imp 7370 89
all 7371
imp 7372 89
* 1 7369
+ 7374 127
= 17 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7373 7380
imp 7381 89
imp 7382 89
imp 7366 7383
imp 7384 89
imp 7385 89
imp 748 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 1575
imp 7395 89
imp 7396 89
imp 1052 7397
imp 7398 89
imp 7399 89
imp 7358 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7355 7414
imp 7415 89
imp 7351 7416
imp 7417 89
= 379 0
imp 3391 7419
+ 3972 1
= 7421 705
imp 7422 89
imp 3400 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 3396 7428
imp 7429 89
imp 7420 7430
imp 7431 89
= 7226 527
imp 7433 89
all 7434
imp 7435 89
imp 7139 1492
imp 7183 1575
imp 7438 89
imp 7439 89
imp 2136 7440
imp 7441 89
imp 7442 89
imp 7147 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7144 7457
imp 7458 89
imp 7437 7459
imp 7460 89
= 2090 7221
imp 7462 89
all 7463
imp 7464 89
imp 7465 191
= 7226 705
imp 7467 89
all 7468
imp 7469 89
s 7145
+ 7471 112
= 7472 892
s 7148
= 169 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 772
all 7479
all 7480
s 7156
* 7482 5
s 7483
= 577 7484
imp 7485 89
all 7486
imp 7487 89
* 1 7484
+ 7489 127
= 17 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7488 7495
imp 7496 89
imp 7497 89
imp 7481 7498
imp 7499 89
imp 7500 89
imp 748 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 1649
imp 7510 89
imp 7511 89
imp 2136 7512
imp 7513 89
imp 7514 89
imp 7473 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7470 7529
imp 7530 89
imp 7466 7531
imp 7532 89
imp 7533 108
imp 7461 7534
imp 7436 7535
imp 7432 7536
= 527 0
imp 3391 7538
+ 3689 1
= 7540 794
imp 7541 89
imp 3400 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 3396 7547
imp 7548 89
imp 7539 7549
imp 7550 89
s 3453
+ 7552 1
= 7553 534
imp 7554 89
all 7555
imp 7556 89
= 4752 3453
imp 7558 89
all 7559
imp 7560 89
imp 7561 1492
= 7237 794
imp 7563 89
all 7564
imp 7565 89
+ 3488 112
= 7567 1061
+ 2101 1024
= 169 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 772
all 7574
all 7575
* 7359 5
s 7577
= 577 7578
imp 7579 89
all 7580
imp 7581 89
* 1 7578
+ 7583 127
= 17 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7582 7589
imp 7590 89
imp 7591 89
imp 7576 7592
imp 7593 89
imp 7594 89
imp 748 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 1575
imp 7604 89
imp 7605 89
imp 4797 7606
imp 7607 89
imp 7608 89
imp 7568 7609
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
imp 7620 89
all 7621
imp 7622 89
imp 7566 7623
imp 7624 89
imp 7562 7625
imp 7626 89
= 4752 7552
imp 7628 89
all 7629
imp 7630 89
imp 7631 191
= 7553 794
imp 7633 89
all 7634
imp 7635 89
+ 3489 112
= 7637 1061
s 7569
= 169 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 772
all 7644
all 7645
s 7359
* 7647 5
s 7648
= 577 7649
imp 7650 89
all 7651
imp 7652 89
* 1 7649
+ 7654 127
= 17 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7653 7660
imp 7661 89
imp 7662 89
imp 7646 7663
imp 7664 89
imp 7665 89
imp 748 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 1649
imp 7675 89
imp 7676 89
imp 4797 7677
imp 7678 89
imp 7679 89
imp 7638 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7636 7694
imp 7695 89
imp 7632 7696
imp 7697 89
imp 7698 108
imp 7627 7699
imp 7557 7700
imp 7551 7701
all 7702
= 3402 929
imp 7704 89
imp 3400 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 3396 7710
imp 7711 89
imp 3392 7712
imp 7713 89
+ 7356 1
= 7715 112
imp 7716 89
all 7717
imp 7718 89
= 6441 7039
imp 7720 89
all 7721
imp 7722 89
imp 7723 1492
+ 7039 1
= 7725 929
imp 7726 89
all 7727
imp 7728 89
+ 7050 112
= 7730 1024
+ 4763 1053
= 169 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 772
all 7737
all 7738
* 7474 5
s 7740
= 577 7741
imp 7742 89
all 7743
imp 7744 89
* 1 7741
+ 7746 127
= 17 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 7745 7752
imp 7753 89
imp 7754 89
imp 7739 7755
imp 7756 89
imp 7757 89
imp 748 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 1575
imp 7767 89
imp 7768 89
imp 6488 7769
imp 7770 89
imp 7771 89
imp 7731 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7729 7786
imp 7787 89
imp 7724 7788
imp 7789 89
= 6441 7356
imp 7791 89
all 7792
imp 7793 89
imp 7794 191
= 7715 929
imp 7796 89
all 7797
imp 7798 89
+ 7051 112
= 7800 1024
s 7732
= 169 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 772
all 7807
all 7808
s 7474
* 7810 5
s 7811
= 577 7812
imp 7813 89
all 7814
imp 7815 89
* 1 7812
+ 7817 127
= 17 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7816 7823
imp 7824 89
imp 7825 89
imp 7809 7826
imp 7827 89
imp 7828 89
imp 748 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 1649
imp 7838 89
imp 7839 89
imp 6488 7840
imp 7841 89
imp 7842 89
imp 7801 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7799 7857
imp 7858 89
imp 7795 7859
imp 7860 89
imp 7861 108
imp 7790 7862
imp 7719 7863
imp 7714 7864
all 7865
all 7866
= 3402 892
imp 7868 89
imp 3400 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 3396 7874
imp 7875 89
imp 3392 7876
imp 7877 89
= 6568 127
imp 7879 89
all 7880
imp 7881 89
imp 7882 1492
= 128 892
imp 7884 89
all 7885
imp 7886 89
= 1498 1053
imp 6614 1578
imp 7889 89
imp 7890 89
imp 7888 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7887 7905
imp 7906 89
imp 7883 7907
imp 7908 89
= 6568 576
imp 7910 89
all 7911
imp 7912 89
imp 7913 191
= 577 892
imp 7915 89
all 7916
imp 7917 89
= 1609 1053
imp 6614 1652
imp 7920 89
imp 7921 89
imp 7919 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7918 7936
imp 7937 89
imp 7914 7938
imp 7939 89
imp 7940 108
imp 7909 7941
imp 1796 7942
imp 7878 7943
all 7944
all 7945
all 7946
spec 3421 527 3810
spec 7947 3437 7948
spec 7867 127 7949
spec 7703 1 7950
spec 7537 5 7951
mp 4634 7952 3810
mp 7216 7953 7342
mp 7102 7954 3810
= 2090 5
imp 7956 89
all 7957
imp 7958 89
imp 7959 3188
= 8 705
imp 7961 89
all 7962
imp 7963 89
= 1262 892
imp 2136 6670
imp 7966 89
imp 7967 89
imp 7965 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7964 7982
imp 7983 89
imp 7960 7984
imp 7985 89
subst 7986 6715 7249 7341 3810
mp 7418 7955 7987
mp 204 7346 7988
mp 4491 3810 7989
intro 7990
gen 7991
mp 7104 7109 7992
intro 7993
dne 7994
intro 7995
intro 7996
gen 7997
intro 7998
gen 7999
mp 6798 7028 8000
intro 8001
intro 8002
gen 8003
gen 8004
gen 8005
gen 8006
mp 3550 6714 8007
intro 8008
imp 6263 1494
imp 5278 191
imp 8011 89
imp 8010 8012
imp 8013 89
imp 8014 89
all 8015
imp 5428 6991
= 4222 17
imp 8018 89
all 8019
imp 8020 89
imp 8021 191
imp 8022 89
imp 8017 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
spec 3173 127 3810
spec 8028 112 8029
imp 811 89
imp 4867 279
spec 1347 5 3810
spec 8032 17 8033
* 17 578
s 8035
+ 8036 1
= 8037 8035
imp 8038 89
all 8039
imp 8040 89
* 5 576
spec 181 8042 3810
* 112 578
+ 8044 1
= 8045 8035
imp 8046 89
all 8047
imp 8048 89
= 8037 8044
imp 8050 89
all 8051
imp 8052 89
* 112 844
s 8054
+ 8055 1
* 127 844
= 8056 8057
imp 8058 89
all 8059
imp 8060 89
+ 8057 1
= 8062 5
imp 8063 89
all 8064
imp 8065 89
= 8056 5
imp 8067 89
all 8068
imp 8069 89
imp 8066 8070
imp 8061 8071
* 127 1001
s 8073
+ 8074 1
= 8075 17
imp 8076 89
all 8077
imp 8078 89
= 8075 5
imp 8080 89
all 8081
imp 8082 89
imp 108 8083
imp 8079 8084
all 8085
* 17 576
s 8042
spec 125 8088 3810
spec 8086 8087 8089
spec 8072 8042 8090
= 900 578
imp 8092 89
all 8093
imp 8094 89
= 231 578
imp 8096 89
all 8097
imp 8098 89
= 231 844
imp 8100 89
all 8101
imp 8102 89
= 8056 3331
imp 8104 89
all 8105
imp 8106 89
imp 4904 8107
imp 8103 8108
imp 1942 8109
* 379 5
= 3176 8111
imp 8112 89
all 8113
imp 8114 89
imp 108 8115
imp 240 8116
imp 1608 8117
all 8118
* 379 17
s 8120
+ 8121 1
= 8122 148
imp 8123 89
all 8124
imp 8125 89
imp 108 8126
imp 240 8127
imp 3554 8128
all 8129
all 8130
spec 3186 5 3810
spec 8131 17 8132
spec 8119 576 8133
spec 8110 576 8134
mp 811 8135 3810
spec 235 127 3810
mp 8099 8136 8137
spec 92 576 3810
mp 8095 8138 8139
mp 8053 8091 8140
= 1 8035
= 3443 578
imp 8143 89
all 8144
imp 8145 89
imp 8146 1492
+ 937 112
= 8148 794
= 577 1691
imp 8150 89
all 8151
imp 8152 89
+ 1696 127
= 17 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8153 8159
imp 8160 89
imp 8161 89
imp 1688 8162
imp 8163 89
imp 8164 89
imp 748 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 1575
imp 8174 89
imp 8175 89
imp 3479 8176
imp 8177 89
imp 8178 89
imp 8149 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 5273 8193
imp 8194 89
imp 8147 8195
imp 8196 89
imp 1006 3836
imp 1052 5282
imp 8199 89
imp 8200 89
imp 1015 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 1013 8215
imp 8216 89
imp 8198 8217
imp 8218 89
= 1002 844
imp 8220 89
all 8221
imp 8222 89
imp 8223 3188
+ 901 112
= 8225 929
= 169 2109
imp 8227 89
all 8228
imp 8229 89
imp 8230 772
all 8231
all 8232
* 2352 5
s 8234
= 577 8235
imp 8236 89
all 8237
imp 8238 89
* 1 8235
+ 8240 127
= 17 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
imp 8248 89
imp 8233 8249
imp 8250 89
imp 8251 89
imp 748 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 3195
imp 8261 89
imp 8262 89
imp 1052 8263
imp 8264 89
imp 8265 89
imp 8226 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 5308 8280
imp 8281 89
imp 8224 8282
imp 8283 89
imp 1013 6260
imp 5313 191
imp 8286 89
imp 8285 8287
imp 8288 89
= 8035 253
imp 8289 8290
imp 8284 8291
imp 8219 8292
imp 6407 1007
imp 4252 1095
imp 8295 89
imp 8296 89
imp 2136 8297
imp 8298 89
imp 8299 89
imp 6413 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 6412 8314
imp 8315 89
imp 8294 8316
imp 8317 89
= 2090 1001
imp 8319 89
all 8320
imp 8321 89
imp 8322 1492
+ 1542 112
= 8324 892
= 169 2363
imp 8326 89
all 8327
imp 8328 89
imp 8329 772
all 8330
all 8331
s 1025
* 8333 5
s 8334
= 577 8335
imp 8336 89
all 8337
imp 8338 89
* 1 8335
+ 8340 127
= 17 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8339 8346
imp 8347 89
imp 8348 89
imp 8332 8349
imp 8350 89
imp 8351 89
imp 748 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 1575
imp 8361 89
imp 8362 89
imp 2136 8363
imp 8364 89
imp 8365 89
imp 8325 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 5367 8380
imp 8381 89
imp 8323 8382
imp 8383 89
imp 6412 1010
imp 5373 191
imp 8386 89
imp 8385 8387
imp 8388 89
* 5 844
= 8390 5851
imp 8389 8391
imp 8384 8392
imp 8318 8393
all 8394
= 4752 705
imp 8396 89
all 8397
imp 8398 89
imp 8399 3188
= 5369 794
imp 8401 89
all 8402
imp 8403 89
= 5374 1061
imp 5399 3195
imp 8406 89
imp 8407 89
imp 4797 8408
imp 8409 89
imp 8410 89
imp 8405 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8404 8425
imp 8426 89
imp 8400 8427
imp 8428 89
= 4752 937
imp 8430 89
all 8431
imp 8432 89
imp 8433 1492
= 2090 794
imp 8435 89
all 8436
imp 8437 89
+ 1507 112
= 8439 1061
= 169 6461
imp 8441 89
all 8442
imp 8443 89
imp 8444 772
all 8445
all 8446
s 2109
* 8448 5
s 8449
= 577 8450
imp 8451 89
all 8452
imp 8453 89
* 1 8450
+ 8455 127
= 17 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 8454 8461
imp 8462 89
imp 8463 89
imp 8447 8464
imp 8465 89
imp 8466 89
imp 748 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 1575
imp 8476 89
imp 8477 89
imp 4797 8478
imp 8479 89
imp 8480 89
imp 8440 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8438 8495
imp 8496 89
imp 8434 8497
imp 8498 89
imp 8404 6409
+ 794 1
= 8501 705
imp 8502 89
all 8503
imp 8504 89
imp 8505 191
imp 8506 89
imp 8500 8507
imp 8508 89
* 5 1001
= 8510 70
imp 8509 8511
imp 8499 8512
imp 8429 8513
all 8514
all 8515
= 6441 127
imp 8517 89
all 8518
imp 8519 89
imp 8520 3188
= 128 929
imp 8522 89
all 8523
imp 8524 89
= 1498 1024
imp 6488 3198
imp 8527 89
imp 8528 89
imp 8526 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8525 8543
imp 8544 89
imp 8521 8545
imp 8546 89
= 6441 576
imp 8548 89
all 8549
imp 8550 89
imp 8551 1492
= 577 929
imp 8553 89
all 8554
imp 8555 89
= 1609 1024
imp 6488 3223
imp 8558 89
imp 8559 89
imp 8557 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8556 8574
imp 8575 89
imp 8552 8576
imp 8577 89
imp 8525 4824
+ 929 1
= 8580 127
imp 8581 89
all 8582
imp 8583 89
imp 8584 191
imp 8585 89
imp 8579 8586
imp 8587 89
imp 8588 3256
imp 8578 8589
imp 8547 8590
all 8591
all 8592
all 8593
spec 3263 379 3810
spec 8594 127 8595
spec 8516 17 8596
spec 8395 5 8597
spec 8293 1 8598
mp 6285 8599 3810
mp 8197 8600 3810
mp 8014 8601 3810
refl 8042
law 8603
subst 8142 8042 70 8602 8604
= 113 112
imp 8606 89
all 8607
imp 8608 89
= 128 127
imp 8610 89
all 8611
imp 8612 89
= 8062 3331
imp 8614 89
all 8615
imp 8616 89
imp 4904 8617
imp 8613 8618
= 3246 379
imp 8620 89
all 8621
imp 8622 89
+ 8120 1
= 8624 8111
imp 8625 89
all 8626
imp 8627 89
imp 108 8628
imp 8623 8629
all 8630
* 527 17
+ 8632 1
= 8633 148
imp 8634 89
all 8635
imp 8636 89
imp 108 8637
imp 5240 8638
all 8639
all 8640
spec 157 17 3810
spec 8641 17 8642
spec 8631 576 8643
spec 8619 1 8644
spec 92 17 3810
mp 8609 8645 8646
+ 578 379
+ 8648 1
+ 5 379
= 8649 8650
imp 8651 89
all 8652
imp 8653 89
+ 844 5
+ 8655 1
= 8656 18
imp 8657 89
all 8658
imp 8659 89
imp 8660 4554
+ 1001 5
+ 8662 1
= 8663 18
imp 8664 89
all 8665
imp 8666 89
imp 8667 4910
all 8668
spec 166 576 3810
spec 8669 1 8670
spec 8661 127 8671
+ 844 527
+ 8673 1
= 8674 5
imp 8675 89
all 8676
imp 8677 89
+ 1 127
= 527 1
+ 1 379
= 3246 8681
spec 15 127 3810
spec 8682 1 8683
mp 8010 3810 3810
intro 8685
intro 8686
mp 8013 3810 8687
intro 8688
dne 8689
= 8649 527
imp 8691 89
all 8692
imp 8693 89
= 3246 8648
imp 8695 89
all 8696
imp 8697 89
= 1009 8673
imp 8699 89
all 8700
imp 8701 89
imp 8678 7119
imp 8702 8703
imp 108 5245
imp 8021 8705
all 8706
+ 576 127
spec 125 127 3810
spec 8707 8708 8709
spec 8704 379 8710
+ 127 576
= 8712 8708
spec 8696 576 3810
+ 379 578
= 8715 1
+ 127 127
+ 51 8717
= 1 8648
= 8648 1
+ 51 127
+ 8721 127
+ 7265 1
+ 51 3246
= 8723 8724
spec 5043 127 5044
spec 8725 127 8726
= 8648 8681
= 578 1
spec 8682 51 8683
= 1 7268
= 7268 1
s 6799
+ 379 0
s 8734
= 8735 193
add0 127
law 8737
refl 8733
law 8739
subst 8736 6799 127 8738 8740
addS 127 0
law 8742
subst 8732 8733 576 8741 8743
refl 2686
law 8745
subst 8731 2686 576 8744 8746
subst 8729 2686 8721 8730 8747
refl 8708
law 8749
subst 8728 576 8721 8748 8750
subst 8720 8722 8718 8727 8751
subst 8719 8708 8718 8752 8750
+ 127 8721
+ 379 231
= 8755 8724
+ 527 8
+ 5 1009
= 8757 8758
all 8759
spec 34 127 3810
spec 8760 51 8761
spec 8756 127 8762
= 8715 3246
refl 8712
law 8765
subst 8764 576 8721 8748 8766
subst 8716 8754 8718 8763 8767
subst 8716 8718 8708 8753 8768
mp 8713 8714 8769
intro 8770
mp 8698 8711 8771
all 4541
imp 8773 89
= 8649 3677
imp 8775 89
all 8776
imp 8777 89
= 8674 3850
imp 8779 89
all 8780
imp 8781 89
= 3923 5
imp 8783 89
all 8784
imp 8785 89
imp 8786 8678
imp 8782 8787
+ 1001 534
+ 8789 1
= 8790 17
imp 8791 89
all 8792
imp 8793 89
= 8790 5
imp 8795 89
all 8796
imp 8797 89
imp 108 8798
imp 8794 8799
all 8800
spec 125 8708 3810
spec 8801 3401 8802
spec 8788 379 8803
= 8649 8648
imp 8805 89
all 8806
imp 8807 89
= 8674 8673
imp 8809 89
all 8810
imp 8811 89
imp 8678 8678
imp 8812 8813
spec 8801 8708 8802
spec 8814 3401 8815
= 8708 8708
imp 8720 8678
spec 110 8708 3810
spec 8818 8708 8819
mp 8817 8820 8750
mp 8808 8816 8821
+ 8717 1
= 8823 3677
imp 8824 89
all 8825
imp 8826 89
= 8649 8717
imp 8828 89
all 8829
imp 8830 89
+ 379 379
= 8674 8832
imp 8833 89
all 8834
imp 8835 89
+ 8832 1
= 8837 5
imp 8838 89
all 8839
imp 8840 89
imp 8841 8678
imp 8836 8842
spec 8801 4351 8802
spec 8843 3401 8844
= 8674 490
imp 8846 89
all 8847
imp 8848 89
imp 7119 8849
imp 5987 8850
= 5996 5156
imp 8852 89
all 8853
imp 8854 89
imp 108 8855
imp 1006 8856
all 8857
+ 937 17
+ 8859 1
= 8860 135
imp 8861 89
all 8862
imp 8863 89
imp 108 8864
imp 2094 8865
all 8866
all 8867
spec 144 576 3810
spec 8868 112 8869
spec 8858 127 8870
spec 8851 112 8871
mp 1491 8872 3810
= 3246 578
imp 8874 89
all 8875
imp 8876 89
= 1009 844
imp 8878 89
all 8879
imp 8880 89
imp 4904 7119
imp 8881 8882
spec 8707 576 8709
spec 8883 112 8884
spec 102 127 3810
mp 8877 8885 8886
mp 1491 8887 3810
mp 3250 8873 8888
mp 8831 8845 8889
= 4351 3401
= 8717 1
imp 8892 8841
spec 110 4351 3810
spec 8893 3401 8894
mp 8891 8895 4392
mp 8827 8890 8896
mp 8778 8822 8897
mp 8778 8804 8898
= 4294 534
imp 8900 89
imp 3400 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 3396 8906
imp 8907 89
imp 4922 8908
imp 8909 89
all 8901
imp 8911 89
imp 8910 8912
= 3265 705
imp 8914 89
imp 438 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 240 8920
imp 8921 89
imp 3380 8922
imp 8923 89
all 8915
imp 8925 89
imp 8924 8926
all 8927
spec 3389 379 3810
spec 8928 732 8929
spec 8913 112 8930
mp 4550 8931 3810
mp 8774 8899 8932
mp 8694 8772 8933
mp 6263 8690 8934
subst 6692 128 379 8935 6694
subst 8680 128 8679 8684 8936
subst 8678 379 8679 8937 8933
mp 8654 8672 8938
mp 4478 8647 8939
subst 8066 70 8042 8605 8940
mp 8049 8141 8941
mp 8041 8043 8942
intro 8943
mp 8031 8034 8944
mp 117 3810 8945
intro 8946
gen 8947
mp 8016 8030 8948
intro 8949
dne 8950
intro 8951
intro 8952
intro 8953
intro 8954
gen 8955
gen 8956
gen 8957
gen 8958
gen 8959
mp 3422 8009 8960
intro 8961
imp 3292 89
all 8963
= 1 127
imp 1492 8965
= 3300 379
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 394 8971
imp 8972 89
imp 240 8973
imp 8974 89
imp 8966 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
spec 3315 17 3810
spec 8980 5 8981
all 3357
imp 8983 89
spec 3357 1 3810
imp 3836 3188
= 5788 379
imp 8987 89
imp 3330 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 374 8993
imp 8994 89
imp 8986 8995
imp 8996 89
imp 3836 8965
+ 5851 5
= 8999 379
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 3354 9004
imp 9005 89
imp 374 9006
imp 9007 89
imp 8998 9008
imp 9009 89
imp 9010 3356
imp 8997 9011
imp 1007 1492
= 231 379
imp 9014 89
all 9015
imp 9016 89
= 7 527
imp 9018 89
all 9019
imp 9020 89
= 8624 527
imp 9022 89
imp 9021 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9017 9028
imp 9029 89
imp 9013 9030
imp 9031 89
= 1 379
imp 1007 9033
* 379 1
+ 9035 5
= 9036 527
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 3330 9041
imp 9042 89
imp 9017 9043
imp 9044 89
imp 9034 9045
imp 9046 89
imp 9047 3333
imp 9032 9048
all 9049
= 3355 534
imp 9051 89
imp 3354 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 508 9057
imp 9058 89
imp 3350 9059
imp 9060 89
= 1 527
imp 3188 9062
= 3281 534
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 438 9068
imp 9069 89
imp 508 9070
imp 9071 89
imp 9063 9072
imp 9073 89
= 3265 527
imp 9074 9075
imp 9061 9076
all 9077
all 9078
spec 3378 112 3810
spec 9079 17 9080
spec 9050 5 9081
spec 9012 1 9082
mp 3366 9083 3810
mp 3292 9084 3810
mp 3266 8985 9085
intro 9086
mp 8984 3810 9087
intro 9088
gen 9089
mp 8964 8982 9090
intro 9091
dne 9092
intro 9093
gen 9094
gen 9095
gen 9096
mp 3390 8962 9097
intro 9098
imp 3188 89
imp 9010 3359
imp 8997 9101
imp 374 9102
imp 9047 3336
imp 9032 9104
imp 9017 9105
all 9106
imp 9075 89
imp 438 9108
imp 9109 89
imp 9074 9110
imp 9061 9111
imp 508 9112
all 9113
all 9114
spec 3372 112 3810
spec 9115 17 9116
spec 9107 5 9117
spec 9103 1 9118
imp 4416 89
= 2 112
imp 9121 89
all 9122
imp 9123 89
imp 4418 244
imp 97 9125
spec 210 0 3810
spec 9126 17 9127
spec 97 17 3810
mp 9124 9128 9129
refl 0
law 9131
subst 191 0 17 3810 9132
mp 3188 3810 9133
intro 9134
mp 9120 9130 9135
mp 508 9119 9136
mp 3366 9137 3810
mp 3292 9138 3810
mp 3268 9139 5896
intro 9140
dne 9141
mp 3266 3810 9142
intro 9143
mp 3280 3810 3810
intro 9145
intro 9146
mp 3291 3810 9147
intro 9148
dne 9149
mp 3188 9150 3810
spec 3 1 3810
= 363 1
* 0 5
spec 49 5 3810
* 1 17
= 363 9156
refl 69
law 9158
subst 9157 17 0 3810 9159
subst 9153 9154 0 9155 9160
subst 5725 69 0 9161 5727
subst 5706 2 1 9152 9162
subst 5706 1 112 9151 9163
mp 3266 3810 9164
intro 9165
mp 9100 9144 9166
intro 9167
dne 9168
intro 9169
intro 9170
gen 9171
gen 9172
gen 9173
gen 9174
mp 3379 9099 9175
intro 9176
mp 3363 3810 3810
intro 9178
intro 9179
mp 3365 3810 9180
intro 9181
dne 9182
mp 508 9183 3810
= 460 127
imp 9185 89
imp 5787 9186
imp 9187 89
+ 5851 17
= 9189 379
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 5787 9194
imp 9195 89
imp 3320 9191
imp 9197 89
+ 5761 1
= 9199 527
imp 9200 89
imp 9021 9201
imp 9202 89
= 112 1
= 5 17
imp 9205 89
imp 9204 9206
+ 3321 5
= 9208 379
imp 9209 89
imp 526 9210
imp 9211 89
+ 5761 17
= 9213 527
imp 9214 89
imp 5197 9215
imp 9216 89
+ 8111 1
= 9218 527
imp 9219 89
imp 9021 9220
imp 9221 89
= 127 5
imp 9223 3339
imp 9224 89
imp 9222 9225
imp 9217 9226
* 527 379
+ 9228 112
= 9229 534
imp 9230 89
imp 4220 9231
imp 9232 89
* 527 5
+ 9234 1
= 9235 534
imp 9236 89
imp 5250 9237
imp 9238 89
= 379 5
imp 9204 89
imp 9240 9241
imp 9242 89
imp 9239 9243
imp 9233 9244
all 9245
= 680 705
imp 9247 89
all 9248
imp 9249 89
* 534 527
+ 9251 17
= 9252 705
imp 9253 89
imp 9250 9254
imp 9255 89
= 7 705
imp 9257 89
all 9258
imp 9259 89
* 534 5
+ 9261 1
= 9262 705
imp 9263 89
imp 9260 9264
imp 9265 89
= 527 5
imp 9267 3339
imp 9268 89
imp 9266 9269
imp 9256 9270
all 9271
all 9272
= 680 794
imp 9274 89
all 9275
imp 9276 89
* 705 112
+ 9278 17
= 9279 794
imp 9280 89
imp 9277 9281
imp 9282 89
= 7 794
imp 9284 89
all 9285
imp 9286 89
* 705 5
+ 9288 1
= 9289 794
imp 9290 89
imp 9287 9291
imp 9292 89
imp 9293 3341
imp 9283 9294
all 9295
all 9296
all 9297
= 3322 929
imp 9299 89
imp 3320 9300
imp 9301 89
= 3332 929
imp 9303 89
imp 3330 9304
imp 9305 89
imp 9306 3341
imp 9302 9307
all 9308
all 9309
all 9310
all 9311
spec 3348 379 3810
spec 9312 127 9313
spec 9298 112 9314
spec 9273 5 9315
spec 9246 1 9316
spec 9227 17 9317
mp 9212 9318 3810
mp 9198 9319 3810
mp 9205 3810 3810
intro 9321
intro 9322
mp 9207 9320 9323
intro 9324
dne 9325
subst 9203 5 17 9326 3810
intro 9327
mp 3320 3810 3810
mp 9190 9329 3810
intro 9330
mp 9198 9328 9331
mp 3326 3810 9332
intro 9333
gen 9334
mp 9192 3810 9335
intro 9336
dne 9337
intro 9338
mp 9193 3810 3810
intro 9340
intro 9341
mp 9195 3810 9342
intro 9343
dne 9344
mp 9193 9339 9345
intro 9346
mp 5787 3810 3810
intro 9348
intro 9349
mp 9195 3810 9350
intro 9351
dne 9352
mp 5787 9347 9353
intro 9354
= 5 127
imp 3836 9356
imp 374 9196
imp 9358 89
imp 9357 9359
mp 9358 3810 3810
intro 9361
intro 9362
mp 9360 3810 9363
intro 9364
dne 9365
mp 374 9366 3810
mp 9196 9355 9367
intro 9368
mp 3356 3810 3810
intro 9370
intro 9371
mp 3358 3810 9372
intro 9373
dne 9374
mp 3356 9369 9375
intro 9376
mp 3354 3810 3810
intro 9378
intro 9379
mp 3358 3810 9380
intro 9381
dne 9382
mp 3354 9377 9383
intro 9384
mp 3359 9385 3810
mp 9188 3810 9386
intro 9387
gen 9388
mp 3361 9184 9389
intro 9390
dne 9391
intro 9392
intro 9393
intro 9394
gen 9395
gen 9396
gen 9397
gen 9398
mp 3373 9177 9399
intro 9400
= 379 193
imp 9402 89
all 9403
spec 352 127 3810
= 231 298
imp 9406 89
all 9407
imp 9408 89
= 231 576
imp 9410 89
all 9411
imp 9412 89
imp 4871 244
imp 9413 9414
spec 4430 168 4431
spec 9415 127 9416
spec 4434 17 4435
mp 9124 9418 9129
mp 9409 9417 9419
intro 9329
intro 9421
mp 3325 3810 9422
intro 9423
dne 9424
mp 3320 9420 9425
mp 9017 9405 9426
= 127 17
imp 3337 89
imp 9428 9429
imp 9430 89
= 577 6
imp 9432 89
all 9433
imp 9434 89
* 193 127
+ 9436 112
= 9437 527
imp 9438 89
imp 9435 9439
imp 9440 89
* 193 17
+ 9442 5
= 9443 527
imp 9444 89
imp 173 9445
imp 9446 89
= 3246 112
imp 9448 89
all 9449
imp 9450 89
= 379 1
imp 6994 9452
imp 7119 9453
spec 214 127 3810
spec 9454 17 9455
= 680 168
imp 9457 89
all 9458
imp 9459 89
* 6 112
+ 9461 17
= 9462 534
+ 58 127
= 9464 534
imp 9465 378
imp 9463 9466
imp 9460 9467
+ 753 112
= 9469 705
+ 1434 379
= 9471 705
imp 9472 204
imp 9470 9473
imp 1937 9474
all 9475
+ 2677 127
= 9477 794
= 602 794
imp 9479 204
imp 9478 9480
imp 1603 9481
all 9482
all 9483
= 584 929
= 587 929
imp 9486 204
imp 9485 9487
imp 582 9488
all 9489
all 9490
all 9491
= 584 892
= 587 892
imp 9494 204
imp 9493 9495
imp 582 9496
all 9497
all 9498
all 9499
all 9500
spec 596 527 3810
spec 9501 1 9502
spec 9492 5 9503
spec 9484 112 9504
spec 9476 17 9505
spec 9468 127 9506
mp 173 9507 3810
mp 9444 9508 3810
mp 9438 9509 3810
mp 9451 9456 9510
= 900 168
imp 9512 89
all 9513
imp 9514 89
* 6 379
+ 9516 127
= 9517 534
+ 58 17
= 9519 534
imp 9520 6994
imp 9518 9521
imp 9515 9522
= 3443 298
imp 9524 89
all 9525
imp 9526 89
+ 753 379
= 9528 705
+ 1434 112
= 9530 705
imp 9531 204
imp 9529 9532
imp 9527 9533
all 9534
= 1002 576
imp 9536 89
all 9537
imp 9538 89
+ 2677 527
= 9540 794
imp 9541 9480
imp 9539 9542
all 9543
all 9544
spec 9492 112 9503
spec 9545 5 9546
spec 9535 127 9547
spec 9523 17 9548
mp 9435 9549 3810
mp 9438 9550 3810
mp 9444 9551 3810
mp 3559 9511 9552
mp 9428 3810 9553
+ 9436 5
= 9437 9555
= 8679 42
imp 9557 9428
= 8681 13
imp 9559 9240
all 9560
spec 46 112 3810
spec 9561 5 9562
spec 9558 9436 9563
= 9517 1
= 534 1
= 9462 9519
refl 127
law 9568
subst 9033 127 17 9553 9569
refl 9443
law 9571
subst 9567 17 127 9570 9572
= 1 9462
subst 9574 9443 527 3810 9572
subst 9566 9443 9555 9573 9575
subst 9565 527 9555 9576 3810
mp 9556 9564 9577
mp 3337 9554 9578
intro 9579
intro 9580
mp 9444 3810 3810
intro 9582
intro 9583
mp 9446 3810 9584
intro 9585
dne 9586
mp 9444 9581 9587
intro 9588
mp 173 3810 3810
intro 9590
intro 9591
mp 9446 3810 9592
intro 9593
dne 9594
mp 173 9589 9595
intro 9596
+ 3032 17
= 9598 534
imp 9599 89
imp 4866 9600
imp 9601 89
subst 9602 379 193 3810 3810
mp 9447 9597 9603
intro 9604
mp 9438 3810 3810
intro 9606
intro 9607
mp 9440 3810 9608
intro 9609
dne 9610
mp 9438 9605 9611
intro 9612
mp 9435 3810 3810
intro 9614
intro 9615
mp 9440 3810 9616
intro 9617
dne 9618
mp 9435 9613 9619
intro 9620
* 1 379
+ 9622 127
= 9623 534
imp 9624 89
imp 4478 9625
imp 9626 89
subst 9627 379 193 3810 3810
mp 9441 9621 9628
mp 9431 3810 9629
intro 9630
gen 9631
mp 9404 9427 9632
intro 9633
dne 9634
intro 9635
intro 9636
gen 9637
gen 9638
gen 9639
gen 9640
gen 9641
gen 9642
mp 3349 9401 9643
intro 9644
= 3265 127
imp 9646 89
imp 438 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 244 9655
spec 3277 5 3810
spec 9656 1 9657
spec 9126 1 9127
mp 97 9659 4437
subst 191 0 1 3810 9132
mp 191 3810 9661
intro 9662
mp 4418 9660 9663
mp 244 9658 9664
imp 8964 89
imp 9010 89
all 9667
imp 9668 89
spec 9667 1 3810
imp 3359 9010
imp 3336 9047
all 9672
imp 9110 9074
all 9674
all 9675
spec 3296 112 3810
spec 9676 17 9677
spec 9673 5 9678
spec 9671 1 9679
mp 3269 9680 3810
mp 3292 9670 9681
intro 9682
mp 9669 3810 9683
intro 9684
gen 9685
mp 3271 3810 9686
intro 9687
dne 9688
mp 9666 3810 9689
intro 9690
gen 9691
mp 3274 9665 9692
intro 9693
dne 9694
mp 3314 3810 9695
intro 9696
= 5 5
imp 191 9698
+ 59 17
= 9700 17
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 186 9705
imp 9706 89
imp 244 9707
imp 9708 89
imp 9699 9709
imp 9710 89
spec 3312 5 3810
refl 5
law 9713
intro 9714
mp 9699 3810 9715
spec 4419 1 4420
mp 244 9717 3810
= 1 5
refl 1
law 9720
subst 9719 1 0 3810 9721
mp 4417 9718 9722
intro 9723
dne 9724
intro 9725
mp 9708 9716 9726
intro 9727
mp 9711 9712 9728
intro 9729
mp 3314 3810 9730
intro 9731
mp 192 9697 9732
intro 9733
dne 9734
gen 9735
gen 9736
mp 3316 9645 9737
intro 9738
mp 3280 3810 4454
mp 438 3810 4445
spec 3283 5 3810
mp 3266 9742 5899
intro 9743
mp 3285 9741 9744
intro 9745
intro 9746
mp 3289 9740 9747
intro 9748
intro 9749
gen 9750
gen 9751
gen 9752
gen 9753
mp 3297 9739 9754
intro 9755
spec 352 1 3810
mp 244 9757 3810
+ 148 1
= 9759 127
imp 9760 89
imp 3354 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
= 3265 379
imp 9770 89
imp 438 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
subst 3298 5 193 3810 9714
= 7 168
imp 9781 89
all 9782
imp 9783 89
+ 1434 5
= 9785 127
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9784 9790
imp 9791 89
imp 9792 89
all 9793
spec 315 1 3810
spec 314 17 9795
= 7 576
imp 9797 89
all 9798
imp 9799 89
+ 2677 1
= 9801 379
imp 9802 89
imp 9800 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
= 7 578
imp 9812 89
all 9813
imp 9814 89
+ 583 1
= 9816 527
imp 9817 89
imp 9815 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
spec 9824 1 3810
imp 601 9787
imp 9828 89
spec 9806 5 3810
mp 601 3810 3810
mp 9786 9831 3810
intro 9832
mp 9829 9830 9833
intro 9834
mp 9808 9827 9835
intro 9836
mp 9826 3810 9837
intro 9838
gen 9839
mp 9788 3810 9840
intro 9841
dne 9842
intro 9843
mp 9789 3810 3810
intro 9845
intro 9846
mp 9791 3810 9847
intro 9848
dne 9849
mp 9789 9844 9850
intro 9851
mp 9784 3810 3810
intro 9853
intro 9854
mp 9791 3810 9855
intro 9856
dne 9857
mp 9784 9852 9858
intro 9859
mp 9792 9860 3810
mp 9811 3810 9861
intro 9862
gen 9863
mp 9794 9796 9864
intro 9865
dne 9866
subst 9779 193 5 9780 9867
mp 9769 3810 9868
intro 9869
gen 9870
mp 196 9758 9871
intro 9872
dne 9873
intro 9874
gen 9875
gen 9876
mp 3278 9756 9877
intro 9878
imp 1491 89
* 17 298
+ 3255 9881
+ 70 9881
= 9882 9883
+ 8087 1
= 9885 9759
= 8087 148
imp 9886 9887
= 8045 8
= 8044 5
imp 9889 9890
all 9891
spec 40 3255 3810
spec 9892 70 9893
spec 9888 9881 9894
* 112 576
+ 8087 9896
= 9897 1
* 18 298
* 5800 576
= 9900 1
* 576 17
* 193 112
+ 148 9896
= 9903 9904
= 1 5793
mp 3245 3810 3810
intro 9907
intro 9908
mp 3253 3810 9909
intro 9910
dne 9911
imp 4904 89
imp 9913 6994
spec 1347 127 3810
spec 9914 112 9915
mp 9880 9916 3810
mp 1497 9912 9917
refl 113
law 9919
subst 9906 113 127 9918 9920
subst 9033 127 113 9921 9569
s 5793
* 9923 112
= 9924 1
+ 17 5719
+ 9156 9926
= 1 9904
= 9904 1
+ 9156 9881
* 5 112
+ 9931 9896
+ 9931 1
= 9932 9933
= 9896 1
* 17 5017
* 112 8721
= 9937 1
+ 5831 5719
* 112 127
+ 5833 9940
+ 1 9940
= 9941 9942
refl 9939
law 9944
subst 9943 5831 17 5842 9945
spec 5849 112 5856
subst 9938 9939 9926 9946 9947
= 9896 253
= 128 8679
spec 15 112 3810
spec 9950 51 9951
= 1 2686
= 2686 1
= 8733 193
refl 5061
law 9956
subst 9955 5060 112 7021 9957
addS 112 0
law 9959
subst 9954 5061 298 9958 9960
refl 2689
law 9962
subst 9953 2689 298 9961 9963
subst 5700 2689 5017 9952 9964
refl 9881
law 9966
subst 9949 298 5017 9965 9967
subst 9935 9936 9926 9948 9968
refl 9930
law 9970
subst 9934 9881 9926 9969 9971
+ 1 9896
= 9904 9973
spec 5711 1 5712
refl 9883
law 9976
subst 9974 70 9156 9975 9977
subst 9929 9930 9927 9972 9978
subst 9928 9883 9927 9979 9977
+ 51 5052
* 9981 17
+ 5 127
+ 51 9983
* 9984 112
= 9985 1
+ 9156 5719
+ 17 9987
+ 112 9933
+ 9931 113
= 9989 9990
spec 5031 9156 5032
spec 9991 5719 9992
* 5052 17
+ 5099 9994
* 9983 112
+ 4357 9996
= 9997 1
+ 17 9994
+ 112 9996
= 10000 113
= 9996 1
+ 9156 363
+ 9931 3321
= 10004 9933
= 5851 4386
spec 66 112 3810
spec 10006 17 10007
refl 10003
law 10009
subst 10005 363 5719 10008 10010
* 9983 1
+ 59 5851
= 10012 10013
spec 80 1 3810
spec 79 112 10015
spec 10014 17 10016
subst 10002 10003 9987 10011 10017
refl 9999
law 10019
subst 10001 9994 9987 10018 10020
+ 1 9996
= 9997 10022
refl 9995
law 10024
subst 10023 5099 17 5106 10025
subst 9998 9999 9988 10021 10026
* 9984 1
+ 55 10012
= 10028 10029
spec 4381 5052 4382
spec 10030 17 10031
subst 9986 9995 9988 10027 10032
subst 9986 9988 9927 9993 10033
= 9924 3032
s 113
= 9923 1
+ 5052 51
+ 9983 51
= 10039 1
+ 1 5017
+ 5 231
= 10042 5041
spec 34 1 3810
spec 33 51 10044
spec 10043 112 10045
+ 1 2689
+ 5 2686
= 10048 8
refl 10047
law 10050
subst 10049 2689 5017 9952 10051
+ 9983 1
= 10053 5029
spec 23 1 3810
spec 22 112 10055
spec 10054 51 10056
subst 10040 10047 10041 10052 10057
subst 10040 10041 9981 10046 10058
s 5052
= 1 10039
+ 5052 0
s 10062
+ 9983 0
s 10064
= 10065 193
add0 5052
law 10067
refl 10063
law 10069
subst 10066 10062 5052 10068 10070
addS 5052 0
law 10072
subst 10040 10063 10060 10071 10073
refl 10038
law 10075
subst 10061 10038 10060 10074 10076
= 9923 193
spec 9950 1 9951
refl 10036
law 10080
subst 10078 113 5052 10079 10081
subst 10037 10060 10038 10077 10082
subst 10037 10038 9981 10059 10083
* 10036 17
refl 10085
law 10086
subst 10035 10036 9981 10084 10087
subst 9925 9982 9927 10034 10088
subst 9925 9927 9883 9980 10089
subst 9905 113 127 9922 10090
* 578 112
= 1 10092
= 18 0
imp 1679 10094
+ 527 379
* 59 10096
= 10097 17
imp 10098 89
imp 998 10099
imp 10100 89
imp 10101 89
imp 1645 10102
imp 10103 89
imp 10104 89
imp 1716 10105
imp 10106 89
imp 10107 89
imp 1681 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 582 10122
imp 10123 89
imp 10095 10124
imp 10125 89
imp 5987 3836
imp 3479 4030
imp 10128 89
imp 10129 89
imp 6264 10130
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
imp 10141 89
all 10142
imp 10143 89
imp 6263 10144
imp 10145 89
imp 10127 10146
imp 10147 89
s 844
+ 10149 1
= 10150 578
imp 10151 89
all 10152
imp 10153 89
imp 10154 191
= 900 844
imp 10156 89
all 10157
imp 10158 89
= 8148 901
= 900 8235
imp 10161 89
all 10162
imp 10163 89
+ 8240 379
= 17 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10164 10170
imp 10171 89
imp 10172 89
imp 8233 10173
imp 10174 89
imp 10175 89
imp 748 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 8173 1649
imp 10185 89
imp 10186 89
imp 10184 10187
imp 10188 89
imp 10189 89
imp 10160 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10159 10204
imp 10205 89
imp 10155 10206
imp 10207 89
* 1 576
= 10092 10209
imp 10208 10210
imp 10148 10211
s 1001
+ 10213 1
= 10214 844
imp 10215 89
all 10216
imp 10217 89
imp 10218 191
= 3443 1001
imp 10220 89
all 10221
imp 10222 89
= 8225 1542
= 900 8335
imp 10225 89
all 10226
imp 10227 89
+ 8340 379
= 17 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10228 10234
imp 10235 89
imp 10236 89
imp 8332 10237
imp 10238 89
imp 10239 89
imp 748 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 8260 1649
imp 10249 89
imp 10250 89
imp 10248 10251
imp 10252 89
imp 10253 89
imp 10224 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10223 10268
imp 10269 89
imp 10219 10270
imp 10271 89
* 1 578
= 972 10273
imp 10272 10274
imp 6955 10275
all 10276
+ 2458 1
= 10278 298
imp 10279 89
all 10280
imp 10281 89
imp 10282 191
= 680 937
imp 10284 89
all 10285
imp 10286 89
= 1943 1507
= 900 8450
imp 10289 89
all 10290
imp 10291 89
+ 8455 379
= 17 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10292 10298
imp 10299 89
imp 10300 89
imp 8447 10301
imp 10302 89
imp 10303 89
imp 748 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 10312 1982
imp 10313 89
imp 10314 89
imp 10288 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10287 10329
imp 10330 89
imp 10283 10331
imp 10332 89
= 1147 2678
imp 10333 10334
imp 6980 10335
all 10336
all 10337
spec 2684 127 3810
spec 10338 112 10339
spec 10277 17 10340
spec 10212 18 10341
mp 3219 10342 3810
imp 8146 191
imp 3479 10187
imp 10345 89
imp 10346 89
imp 8149 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 5273 10361
imp 10362 89
imp 10344 10363
imp 10364 89
= 113 0
imp 10154 10366
* 59 7130
= 10368 17
imp 10369 89
imp 998 10370
imp 10371 89
imp 10372 89
imp 8173 10373
imp 10374 89
imp 10375 89
imp 10184 10376
imp 10377 89
imp 10378 89
imp 10160 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10159 10393
imp 10394 89
imp 10367 10395
imp 10396 89
imp 10365 10397
imp 10148 10398
imp 8223 191
imp 1052 10251
imp 10401 89
imp 10402 89
imp 8226 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 5308 10417
imp 10418 89
imp 10400 10419
imp 10420 89
imp 10218 216
imp 8260 1723
imp 10423 89
imp 10424 89
imp 10248 10425
imp 10426 89
imp 10427 89
imp 10224 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10223 10442
imp 10443 89
imp 10422 10444
imp 10445 89
imp 10421 10446
imp 6955 10447
all 10448
= 2090 298
imp 10450 89
all 10451
imp 10452 89
imp 10453 191
= 1943 892
imp 2136 1982
imp 10456 89
imp 10457 89
imp 10455 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 9250 10472
imp 10473 89
imp 10454 10474
imp 10475 89
imp 10282 216
imp 10312 2041
imp 10478 89
imp 10479 89
imp 10288 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10287 10494
imp 10495 89
imp 10477 10496
imp 10497 89
imp 10476 10498
imp 6980 10499
all 10500
all 10501
spec 2067 127 3810
spec 10502 112 10503
spec 10449 17 10504
spec 10399 5 10505
mp 3219 10506 3810
mp 3244 10507 3810
mp 10126 10343 10508
refl 9902
law 10510
subst 10093 9902 9899 10509 10511
subst 9901 9902 9883 10091 10512
+ 9931 9926
+ 5 10514
= 1 9900
+ 5 17
* 10517 5017
+ 17 112
* 10519 8721
= 10520 1
+ 5 9931
+ 10522 9926
* 17 127
+ 17 10524
+ 10525 1
+ 10524 1
+ 17 10527
= 10526 10528
+ 112 8
= 159 10530
all 10531
spec 23 5 3810
spec 10532 9931 10533
spec 10529 9926 10534
* 5 5017
+ 10536 9936
* 17 8721
+ 10538 9937
= 10539 1
+ 10522 9936
+ 10525 9937
= 10542 10526
refl 10541
law 10544
subst 10543 9936 9926 9948 10545
+ 1 9937
= 10539 10547
= 10538 1
* 5 51
+ 10550 9931
+ 5831 10524
+ 1 10524
= 10552 10553
spec 53 5 3810
refl 10551
law 10556
subst 10554 10550 5 10555 10557
* 17 231
+ 5831 70
= 10559 10560
* 112 8
+ 148 253
= 10562 10563
all 10564
spec 74 5 3810
spec 10565 51 10566
spec 10561 112 10567
subst 10549 10551 10522 10558 10568
refl 10537
law 10570
subst 10548 10536 10522 10569 10571
subst 10540 10541 10523 10546 10572
* 10519 1
+ 70 253
= 10574 10575
* 135 1
+ 253 59
= 10577 10578
all 10579
spec 80 5 3810
spec 10580 17 10581
spec 10576 5017 10582
subst 10521 10537 10523 10573 10583
subst 10521 10523 10515 10535 10584
* 10517 298
* 10519 576
= 10587 10574
refl 10586
law 10589
subst 10588 298 5017 9965 10590
= 9900 10209
spec 5053 5 5054
refl 9899
law 10594
subst 10592 18 10517 10593 10595
subst 9901 10586 10518 10591 10596
subst 9901 10518 10515 10585 10597
subst 10516 9899 10515 10598 10595
+ 10522 9881
+ 10525 9896
= 10601 10526
refl 10600
law 10603
subst 10602 9881 9926 9969 10604
= 9897 9973
= 8087 1
= 8087 70
refl 3255
law 10609
subst 10608 298 5017 9965 10610
subst 10607 10536 10522 10569 10611
refl 9882
law 10613
subst 10606 3255 10522 10612 10614
subst 9898 10600 10523 10605 10615
subst 9898 10523 10515 10535 10616
subst 9898 10515 9899 10599 10617
subst 9898 9899 9883 10513 10618
mp 9884 9895 10619
mp 3256 3810 10620
intro 10621
= 8087 64
imp 6928 191
imp 5987 10624
imp 5450 191
imp 4910 10626
all 10627
spec 1791 127 3810
spec 10628 112 10629
spec 10625 17 10630
mp 1491 10631 3810
mp 3219 10632 3810
subst 3279 17 0 10633 4449
= 10209 9154
imp 10365 191
imp 8146 10636
spec 10628 298 10629
spec 10637 5 10638
= 128 576
imp 10640 89
all 10641
imp 10642 89
imp 4619 4904
imp 5987 10644
spec 4917 112 4919
spec 10645 298 10646
mp 1491 10647 3810
spec 102 112 3810
mp 10643 10648 10649
mp 1603 10639 10650
mp 3244 10651 3810
subst 3298 5 0 10652 9714
* 0 576
= 10654 1
= 1 9154
spec 49 1 3810
refl 48
law 10658
subst 10656 48 0 10657 10659
* 0 5017
spec 49 5017 3810
= 10654 48
* 0 298
refl 10664
law 10665
subst 10663 298 5017 9965 10666
subst 10655 10661 0 10662 10667
subst 10655 0 48 10660 10668
subst 10635 0 5 10653 10669
subst 10623 0 17 10634 10670
mp 3256 3810 10671
intro 10672
mp 9880 10622 10673
intro 10674
dne 10675
intro 10676
intro 10677
intro 10678
gen 10679
gen 10680
gen 10681
gen 10682
gen 10683
mp 3264 9879 10684
intro 10685
+ 9902 1
= 10687 148
imp 10688 89
all 10689
imp 10690 89
= 3176 9902
imp 10692 89
all 10693
imp 10694 89
= 3084 10092
imp 10696 89
all 10697
imp 10698 89
+ 10092 1
= 10700 5
imp 10701 89
all 10702
imp 10703 89
= 3084 5
imp 10705 89
all 10706
imp 10707 89
imp 10704 10708
imp 10699 10709
+ 3130 1
= 10711 17
imp 10712 89
all 10713
imp 10714 89
= 10711 5
imp 10716 89
all 10717
imp 10718 89
imp 108 10719
imp 10715 10720
all 10721
s 148
spec 125 10723 3810
spec 10722 2677 10724
spec 10710 70 10725
+ 146 51
+ 10727 1
= 10728 9902
imp 10729 89
all 10730
imp 10731 89
= 3176 10727
imp 10733 89
all 10734
imp 10735 89
+ 3082 51
= 3084 10737
imp 10738 89
all 10739
imp 10740 89
+ 10737 1
= 10742 5
imp 10743 89
all 10744
imp 10745 89
imp 10746 10708
imp 10741 10747
+ 148 51
spec 10722 10749 10724
spec 10748 2677 10750
= 10723 10749
= 3175 1
imp 10753 10708
spec 110 10723 3810
spec 10754 10749 10755
+ 51 9931
= 1 10727
= 10727 1
+ 9931 51
= 10527 10553
spec 15 9931 3810
spec 10761 51 10762
+ 1 51
= 10727 10764
spec 10006 5 10007
refl 10749
law 10767
subst 10765 148 9931 10766 10768
subst 10759 10760 10757 10763 10769
subst 10758 10749 10757 10770 10768
s 9931
+ 10524 51
= 1 10773
= 10773 1
+ 9931 0
s 10776
+ 10524 0
s 10778
= 10779 193
add0 9931
law 10781
refl 10777
law 10783
subst 10780 10776 9931 10782 10784
addS 9931 0
law 10786
subst 10775 10777 10772 10785 10787
refl 10760
law 10789
subst 10774 10760 10772 10788 10790
= 3175 193
refl 10723
law 10793
subst 10792 148 9931 10766 10794
subst 10753 10772 10760 10791 10795
subst 10753 10760 10757 10763 10796
subst 10753 10757 10749 10771 10797
mp 10752 10756 10798
mp 10736 10751 10799
+ 146 17
+ 10801 1
= 10802 9902
imp 10803 89
all 10804
imp 10805 89
= 10728 10801
imp 10807 89
all 10808
imp 10809 89
+ 3082 112
= 10742 10811
imp 10812 89
all 10813
imp 10814 89
+ 10811 1
= 10816 5
imp 10817 89
all 10818
imp 10819 89
imp 10820 10746
imp 10815 10821
+ 3129 51
+ 10823 1
= 10824 17
imp 10825 89
all 10826
imp 10827 89
= 10824 5
imp 10829 89
all 10830
imp 10831 89
imp 108 10832
imp 10828 10833
all 10834
+ 148 5
spec 125 10749 3810
spec 10835 10836 10837
spec 10822 2677 10838
= 147 146
imp 10840 89
all 10841
imp 10842 89
+ 3082 1
= 10844 3082
imp 10845 89
all 10846
imp 10847 89
+ 3082 5
= 10742 10849
imp 10850 89
all 10851
imp 10852 89
imp 244 10853
imp 10848 10854
+ 3129 1
= 10856 3129
imp 10857 89
all 10858
imp 10859 89
+ 3129 17
+ 10861 1
+ 3129 5
= 10862 10863
imp 10864 89
all 10865
imp 10866 89
imp 108 10867
imp 10860 10868
all 10869
* 534 379
+ 10871 1
= 10872 112
imp 10873 89
all 10874
imp 10875 89
+ 10871 17
+ 10877 1
= 10878 135
imp 10879 89
all 10880
imp 10881 89
imp 108 10882
imp 10876 10883
all 10884
all 10885
spec 144 148 3810
spec 10886 148 10887
spec 10870 51 10888
spec 10855 5 10889
spec 92 148 3810
mp 10843 10890 10891
mp 240 10892 3810
mp 10810 10839 10893
= 10836 2677
= 10801 1
imp 10896 10820
spec 110 10836 3810
spec 10897 2677 10898
= 1 9902
= 9902 1
* 5017 5
* 8721 17
= 10903 1
+ 734 148
+ 5099 146
= 10906 1
+ 5 148
+ 17 146
= 10909 25
refl 10908
law 10911
subst 10910 148 9931 10766 10912
+ 1 146
= 10906 10914
spec 56 5 3810
refl 10905
law 10917
subst 10915 734 5 10916 10918
subst 10907 10908 10522 10913 10919
* 8721 1
+ 55 5851
= 10921 10922
spec 4381 112 4382
spec 10923 5 10924
subst 10904 10905 10522 10920 10925
= 9902 9156
refl 2677
law 10928
subst 10927 298 5017 9965 10929
subst 10901 10902 10522 10926 10930
subst 10900 2677 10522 10931 10929
+ 9931 5
spec 10761 5 10762
= 10801 42
refl 10836
law 10936
subst 10935 148 9931 10766 10937
subst 10896 10933 10522 10934 10938
subst 10896 10522 2677 10932 10939
mp 10895 10899 10940
mp 10806 10894 10941
mp 10732 10800 10942
mp 10695 10726 10943
= 10700 3331
imp 10945 89
all 10946
imp 10947 89
imp 121 10948
imp 1491 10949
* 844 17
+ 10951 1
= 10952 8111
imp 10953 89
all 10954
imp 10955 89
imp 108 10956
imp 5987 10957
all 10958
* 1001 17
+ 10960 1
= 10961 148
imp 10962 89
all 10963
imp 10964 89
imp 108 10965
imp 2577 10966
all 10967
all 10968
spec 157 298 3810
spec 10969 17 10970
spec 10959 5 10971
spec 10950 1 10972
mp 1796 10973 3810
mp 108 10974 3810
mp 10691 10944 10975
intro 10976
intro 10977
intro 10978
gen 10979
gen 10980
gen 10981
gen 10982
mp 3187 10686 10983
intro 10984
imp 287 279
spec 206 5 3810
spec 10986 1 10987
mp 200 10988 3810
imp 1801 387
imp 132 191
imp 10991 89
imp 10990 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
spec 10995 1 3810
intro 3810
mp 3165 3810 10999
mp 117 3810 3810
intro 11001
dne 11002
intro 11003
mp 3166 11000 11004
intro 11005
mp 3169 10998 11006
intro 11007
mp 10997 3810 11008
intro 11009
gen 11010
mp 203 10989 11011
intro 11012
dne 11013
mp 3172 3810 11014
intro 11015
= 4396 5
imp 204 11017
imp 108 1260
imp 11019 89
imp 11018 11020
imp 11021 89
spec 3170 0 3810
= 5868 1
spec 214 1 3810
spec 213 5 11025
mp 204 11026 3810
mp 108 11027 3810
add0 1
law 11029
subst 11024 1 5 11028 11030
intro 11031
mp 11018 3810 11032
intro 9132
mp 11019 11033 11034
intro 11035
mp 11022 11023 11036
intro 11037
mp 3172 3810 11038
intro 11039
mp 200 11016 11040
intro 11041
dne 11042
gen 11043
gen 11044
mp 3174 10985 11045
intro 11046
* 705 844
= 169 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 3059
all 11053
all 11054
* 527 576
s 11056
* 11057 5
s 11058
= 680 11059
imp 11060 89
all 11061
imp 11062 89
* 1 11059
+ 11064 112
= 17 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
imp 11063 11070
imp 11071 89
imp 11072 89
imp 11055 11073
imp 11074 89
imp 11075 89
imp 748 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 3001 11084
all 11085
imp 3159 11086
all 11087
* 534 0
= 169 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 3017
all 11094
all 11095
* 379 0
s 11097
* 11098 5
s 11099
= 680 11100
imp 11101 89
all 11102
imp 11103 89
* 1 11100
+ 11105 112
= 17 11106
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 11104 11111
imp 11112 89
imp 11113 89
imp 11096 11114
imp 11115 89
imp 11116 89
imp 748 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 2987 11125
all 11126
ind 3159
* 705 0
= 169 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 3059
all 11134
all 11135
* 527 0
s 11137
* 11138 5
s 11139
= 680 11140
imp 11141 89
all 11142
imp 11143 89
* 1 11140
+ 11145 112
= 17 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 11144 11151
imp 11152 89
imp 11153 89
imp 11136 11154
imp 11155 89
imp 11156 89
imp 748 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 752 2521
all 11166
all 11167
imp 11168 1361
imp 11169 89
imp 11170 89
imp 748 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 1373
spec 2989 5 3810
spec 11180 1 11181
mp 2987 11182 3810
subst 9719 1 51 11183 9721
imp 526 3059
all 11185
all 11186
s 2677
= 733 11188
imp 11189 89
all 11190
imp 11191 89
* 1 11188
+ 11193 51
= 17 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 11192 11199
imp 11200 89
imp 11201 89
imp 11187 11202
imp 11203 89
imp 11204 89
imp 748 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
* 17 0
* 112 0
= 1 11215
mul0 17
law 11217
refl 11214
law 11219
subst 11216 11214 0 11218 11220
spec 1258 112 3810
subst 11213 0 11214 11221 11222
subst 11165 51 1 11184 11223
intro 11224
gen 11225
mp 11127 11128 11226
= 169 1001
imp 11228 89
all 11229
imp 11230 89
imp 11231 3017
all 11232
all 11233
* 1674 5
s 11235
= 680 11236
imp 11237 89
all 11238
imp 11239 89
* 1 11236
+ 11241 112
= 17 11242
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 11240 11247
imp 11248 89
imp 11249 89
imp 11234 11250
imp 11251 89
imp 11252 89
imp 748 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 968 3059
all 11262
all 11263
imp 11264 987
imp 11265 89
imp 11266 89
imp 748 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
= 5 4386
imp 11276 89
imp 11275 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11261 11282
imp 848 3059
all 11284
all 11285
imp 11286 1388
imp 11287 89
imp 11288 89
imp 748 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
* 5 929
s 11298
+ 11299 1
= 11300 758
imp 11301 89
all 11302
imp 11303 89
+ 763 11298
= 127 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11304 11310
imp 11311 89
imp 340 11312
imp 1403 11313
all 11314
all 11315
imp 11316 1422
imp 11317 89
imp 11318 89
imp 748 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
= 5 9622
imp 11328 89
imp 11327 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11297 11334
all 11335
spec 3042 17 3810
spec 11336 5 11337
spec 11283 1 11338
mp 3001 11339 3810
* 794 1001
= 169 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 11313
all 11346
all 11347
* 534 578
s 11349
* 11350 5
s 11351
= 577 11352
imp 11353 89
all 11354
imp 11355 89
* 1 11352
+ 11357 127
= 17 11358
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
imp 11356 11363
imp 11364 89
imp 11365 89
imp 11348 11366
imp 11367 89
imp 11368 89
imp 748 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
* 929 937
= 169 11378
imp 11379 89
all 11380
imp 11381 89
* 5 892
s 11383
+ 11384 1
= 11385 758
imp 11386 89
all 11387
imp 11388 89
+ 763 11383
= 127 11390
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 11389 11395
imp 11396 89
imp 340 11397
imp 11382 11398
all 11399
all 11400
s 11048
* 11402 5
s 11403
= 680 11404
imp 11405 89
all 11406
imp 11407 89
* 1 11404
+ 11409 112
= 17 11410
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 11408 11415
imp 11416 89
imp 11417 89
imp 11401 11418
imp 11419 89
imp 11420 89
imp 748 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
subst 3298 5 3032 3810 9714
imp 526 11398
all 11431
all 11432
* 127 534
s 11434
+ 11435 1
= 11436 11188
imp 11437 89
all 11438
imp 11439 89
+ 11193 11434
= 17 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11440 11446
imp 11447 89
imp 11448 89
imp 11433 11449
imp 11450 89
imp 11451 89
imp 748 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
+ 146 127
* 127 168
+ 3082 379
= 11463 1
+ 10524 127
* 379 298
= 1 11466
= 11466 1
* 127 5015
* 379 5017
= 11470 1
+ 127 10524
spec 8682 10524 8683
* 127 51
+ 11474 146
* 379 51
+ 11476 3082
= 11477 1
+ 127 146
+ 379 3082
= 11480 3246
= 9035 9622
spec 66 127 3810
spec 11482 17 11483
refl 11479
law 11485
subst 11481 146 10524 11484 11486
+ 1 3082
= 11477 11488
spec 53 127 3810
refl 11475
law 11491
subst 11489 11474 127 11490 11492
subst 11478 11479 11472 11487 11493
* 379 231
+ 11476 9035
= 11495 11496
* 527 8
* 527 1
+ 9234 11499
= 11498 11500
all 11501
spec 74 127 3810
spec 11502 51 11503
spec 11497 17 11504
subst 11471 11475 11472 11494 11505
subst 11471 11472 11465 11473 11506
= 11466 9035
refl 11462
law 11509
subst 11508 168 5015 5074 11510
subst 11468 11469 11465 11507 11511
subst 11467 11462 11465 11512 11510
= 11463 8681
refl 11461
law 11515
subst 11514 146 10524 11484 11516
subst 11464 11465 11462 11513 11517
imp 1143 11313
all 11519
all 11520
= 3443 1148
imp 11522 89
all 11523
imp 11524 89
+ 1153 527
= 17 11526
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
imp 11525 11531
imp 11532 89
imp 11533 89
imp 11521 11534
imp 11535 89
imp 11536 89
imp 748 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 933 11398
all 11546
all 11547
= 680 939
imp 11549 89
all 11550
imp 11551 89
+ 944 112
= 17 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 11552 11558
imp 11559 89
imp 11560 89
imp 11548 11561
imp 11562 89
imp 11563 89
imp 748 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
* 929 705
+ 11573 929
= 169 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 11398
all 11579
all 11580
s 3321
+ 11582 1
+ 3121 705
s 11584
* 11585 5
s 11586
= 11583 11587
imp 11588 89
all 11589
imp 11590 89
* 1 11587
+ 11592 3321
= 17 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
imp 11591 11598
imp 11599 89
imp 11600 89
imp 11581 11601
imp 11602 89
imp 11603 89
imp 748 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 11572 11612
* 5 1061
s 11614
+ 11615 1
= 11616 758
imp 11617 89
all 11618
imp 11619 89
+ 763 11614
= 127 11621
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
imp 11620 11626
imp 11627 89
imp 340 11628
imp 698 11629
all 11630
all 11631
imp 11632 832
imp 11633 89
imp 11634 89
imp 748 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
* 892 794
+ 11644 527
= 169 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 11629
all 11650
all 11651
* 794 534
+ 11653 127
s 11654
* 11655 5
s 11656
= 3084 11657
imp 11658 89
all 11659
imp 11660 89
* 1 11657
+ 11662 3082
= 17 11663
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 11661 11668
imp 11669 89
imp 11670 89
imp 11652 11671
imp 11672 89
imp 11673 89
imp 748 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11643 11682
all 11683
= 169 11653
imp 11685 89
all 11686
imp 11687 89
imp 11688 11313
all 11689
all 11690
s 10871
* 11692 5
s 11693
= 680 11694
imp 11695 89
all 11696
imp 11697 89
* 1 11694
+ 11699 112
= 17 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11698 11705
imp 11706 89
imp 11707 89
imp 11691 11708
imp 11709 89
imp 11710 89
imp 748 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
= 169 11573
imp 11720 89
all 11721
imp 11722 89
imp 11723 11398
all 11724
all 11725
s 3121
* 11727 5
s 11728
= 680 11729
imp 11730 89
all 11731
imp 11732 89
* 1 11729
+ 11734 112
= 17 11735
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
imp 11733 11740
imp 11741 89
imp 11742 89
imp 11726 11743
imp 11744 89
imp 11745 89
imp 748 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
* 5 1024
s 11755
+ 11756 1
= 11757 758
imp 11758 89
all 11759
imp 11760 89
+ 763 11755
= 127 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
imp 11761 11767
imp 11768 89
imp 340 11769
imp 698 11770
all 11771
all 11772
imp 11773 832
imp 11774 89
imp 11775 89
imp 748 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
* 1061 929
+ 11785 527
= 169 11786
imp 11787 89
all 11788
imp 11789 89
imp 11790 11770
all 11791
all 11792
+ 11573 127
s 11794
* 11795 5
s 11796
= 3084 11797
imp 11798 89
all 11799
imp 11800 89
* 1 11797
+ 11802 3082
= 17 11803
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
imp 11801 11808
imp 11809 89
imp 11810 89
imp 11793 11811
imp 11812 89
imp 11813 89
imp 748 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11784 11822
all 11823
all 11824
imp 11754 11825
* 5 1053
s 11827
+ 11828 1
= 11829 758
imp 11830 89
all 11831
imp 11832 89
+ 763 11827
= 127 11834
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
imp 11833 11839
imp 11840 89
imp 340 11841
imp 698 11842
all 11843
all 11844
imp 11845 832
imp 11846 89
imp 11847 89
imp 748 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 3078 11842
all 11857
all 11858
imp 11859 3102
imp 11860 89
imp 11861 89
imp 748 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11856 11870
all 11871
all 11872
imp 11643 11873
all 11874
spec 3119 379 3810
spec 11875 146 11876
spec 11826 1 11877
imp 11275 11754
spec 11879 1 3810
mp 3031 11880 3810
mp 11719 11878 11881
spec 11684 127 11882
spec 11613 112 11883
mp 11545 11884 3810
subst 11460 11461 11462 11518 11885
subst 11429 3032 5 11430 11886
intro 11887
mp 3033 3810 3810
intro 11889
intro 11890
mp 3035 3810 11891
intro 11892
dne 11893
mp 3033 11888 11894
intro 11895
mp 3031 3810 3810
intro 11897
intro 11898
mp 3035 3810 11899
intro 11900
dne 11901
mp 3031 11896 11902
intro 11903
mp 3036 11904 3810
mp 11377 3810 11905
intro 11906
gen 11907
mp 3038 11340 11908
intro 11909
dne 11910
intro 11911
gen 11912
intro 11913
gen 11914
mp 11088 11227 11915
intro 11916
gen 11917
gen 11918
gen 11919
mp 3164 11047 11920
intro 11921
+ 705 844
= 169 11923
imp 11924 89
all 11925
imp 11926 89
imp 11927 3059
all 11928
all 11929
+ 527 576
s 11931
* 11932 5
s 11933
= 3084 11934
imp 11935 89
all 11936
imp 11937 89
* 1 11934
+ 11939 3082
= 17 11940
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
imp 11938 11945
imp 11946 89
imp 11947 89
imp 11930 11948
imp 11949 89
imp 11950 89
imp 748 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11297 11959
all 11960
imp 3115 11961
all 11962
imp 752 3017
all 11964
all 11965
imp 11966 1361
imp 11967 89
imp 11968 89
imp 748 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
= 169 6814
imp 11978 89
all 11979
imp 11980 89
imp 11981 3017
all 11982
all 11983
* 8735 5
s 11985
= 11583 11986
imp 11987 89
all 11988
imp 11989 89
* 1 11986
+ 11991 3321
= 17 11992
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 11990 11997
imp 11998 89
imp 11999 89
imp 11984 12000
imp 12001 89
imp 12002 89
imp 748 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 11977 12011
all 12012
ind 3115
+ 705 0
= 169 12015
imp 12016 89
all 12017
imp 12018 89
imp 12019 3059
all 12020
all 12021
+ 527 0
s 12023
* 12024 5
s 12025
= 680 12026
imp 12027 89
all 12028
imp 12029 89
* 1 12026
+ 12031 112
= 17 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 12030 12037
imp 12038 89
imp 12039 89
imp 12022 12040
imp 12041 89
imp 12042 89
imp 748 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
= 1 69
= 70 17
imp 752 3059
all 12054
all 12055
imp 12056 1361
imp 12057 89
imp 12058 89
imp 748 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 12067 1373
spec 2989 112 3810
spec 12068 1 12069
mp 11977 12070 3810
subst 9719 1 51 12071 9721
subst 12053 51 1 12072 10555
refl 59
law 12074
subst 12052 59 5 12073 12075
= 900 11188
imp 12077 89
all 12078
imp 12079 89
+ 11193 379
= 17 12081
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
imp 12080 12086
imp 12087 89
imp 12088 89
imp 11187 12089
imp 12090 89
imp 12091 89
imp 748 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
= 1 5060
refl 5058
law 12102
subst 12101 5058 17 5064 12103
subst 12100 17 5058 12104 3810
subst 12051 5 59 12076 12105
intro 12106
gen 12107
mp 12013 12014 12108
imp 11231 11313
all 12110
all 12111
imp 12112 11250
imp 12113 89
imp 12114 89
imp 748 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 968 11398
all 12124
all 12125
imp 12126 987
imp 12127 89
imp 12128 89
imp 748 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
* 1 527
= 5 12138
imp 12139 89
imp 12137 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 12123 12145
imp 848 11398
all 12147
all 12148
imp 12149 1388
imp 12150 89
imp 12151 89
imp 748 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 1403 11629
all 12161
all 12162
imp 12163 1422
imp 12164 89
imp 12165 89
imp 748 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
* 1 534
= 5 12175
imp 12176 89
imp 12174 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12160 12182
all 12183
spec 3042 127 3810
spec 12184 5 12185
spec 12146 1 12186
mp 11297 12187 3810
+ 794 1001
= 169 12189
imp 12190 89
all 12191
imp 12192 89
imp 12193 11313
all 12194
all 12195
+ 534 578
s 12197
* 12198 5
s 12199
= 10711 12200
imp 12201 89
all 12202
imp 12203 89
* 1 12200
+ 12205 3129
= 17 12206
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
imp 12204 12211
imp 12212 89
imp 12213 89
imp 12196 12214
imp 12215 89
imp 12216 89
imp 748 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
+ 929 937
= 169 12226
imp 12227 89
all 12228
imp 12229 89
imp 12230 11398
all 12231
all 12232
s 11923
* 12234 5
s 12235
= 680 12236
imp 12237 89
all 12238
imp 12239 89
* 1 12236
+ 12241 112
= 17 12242
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
imp 12240 12247
imp 12248 89
imp 12249 89
imp 12233 12250
imp 12251 89
imp 12252 89
imp 748 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
* 253 379
* 3331 527
= 12263 1
* 112 9622
* 127 2958
= 12266 5851
subst 3298 5 9622 3810 9714
refl 12265
law 12269
subst 12267 9622 5 12268 12270
* 1 2539
= 1 12266
= 12266 1
* 3032 379
* 5 127
* 12276 1
* 5 5851
= 12277 12278
spec 86 1 3810
spec 85 112 12280
spec 12279 379 12281
= 12263 12138
spec 10006 1 10007
refl 12262
law 12285
subst 12283 253 3032 12284 12286
= 1 12263
* 3331 1
* 127 59
= 12289 12290
* 8111 1
* 379 59
= 12292 12293
all 12294
spec 86 112 3810
spec 12295 1 12296
spec 12291 379 12297
subst 12288 12262 12265 12298 12286
subst 12274 12262 12275 12287 12299
subst 12274 12275 12272 12282 12300
subst 12273 12265 12272 12301 12270
subst 12264 12275 12272 12282 12287
subst 12264 12272 12265 12302 12303
subst 12264 12265 148 12271 12304
* 534 127
* 12306 794
s 12307
+ 12308 1
= 12309 11188
imp 12310 89
all 12311
imp 12312 89
+ 11193 12307
= 17 12314
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
imp 12313 12319
imp 12320 89
imp 12321 89
imp 11433 12322
imp 12323 89
imp 12324 89
imp 748 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
+ 127 168
= 5928 1
+ 17 127
+ 51 12336
+ 379 298
= 1 12338
= 12338 1
+ 127 5015
+ 379 5017
= 12342 1
+ 51 133
+ 51 890
= 12345 231
spec 8682 17 8683
refl 12344
law 12348
subst 12346 133 12336 12347 12349
spec 8756 17 8762
subst 12343 12344 12337 12350 12351
= 12338 3246
refl 12334
law 12354
subst 12353 168 5015 5074 12355
subst 12340 12341 12337 12352 12356
subst 12339 12334 12337 12357 12355
+ 12336 51
+ 112 379
+ 12360 51
= 12361 1
+ 17 8721
spec 5027 127 5033
+ 17 2686
+ 112 7268
= 12366 113
refl 12365
law 12368
subst 12367 2686 8721 8730 12369
+ 12360 1
+ 112 3246
= 12371 12372
spec 7284 127 7285
spec 12373 51 12374
subst 12362 12365 12363 12370 12375
subst 12362 12363 12337 12364 12376
s 12336
= 1 12361
+ 12336 0
s 12380
+ 12360 0
s 12382
= 12383 193
add0 12336
law 12385
refl 12381
law 12387
subst 12384 12380 12336 12386 12388
addS 12336 0
law 12390
subst 12362 12381 12378 12389 12391
refl 12359
law 12393
subst 12379 12359 12378 12392 12394
= 5928 193
refl 3591
law 12397
subst 12396 133 12336 12347 12398
subst 12335 12378 12359 12395 12399
subst 12335 12359 12337 12377 12400
subst 12335 12337 12334 12358 12401
+ 794 534
= 169 12403
imp 12404 89
all 12405
imp 12406 89
imp 12407 11313
all 12408
all 12409
* 527 112
s 12411
+ 12412 1
+ 534 379
s 12414
* 12415 5
s 12416
= 12413 12417
imp 12418 89
all 12419
imp 12420 89
* 1 12417
+ 12422 12411
= 17 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12421 12428
imp 12429 89
imp 12430 89
imp 12410 12431
imp 12432 89
imp 12433 89
imp 748 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
+ 929 705
= 169 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 11398
all 12448
all 12449
s 3074
* 12451 5
s 12452
= 680 12453
imp 12454 89
all 12455
imp 12456 89
* 1 12453
+ 12458 112
= 17 12459
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 12457 12464
imp 12465 89
imp 12466 89
imp 12450 12467
imp 12468 89
imp 12469 89
imp 748 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
s 12443
= 169 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 11398
all 12484
all 12485
* 112 794
s 12487
+ 12488 1
s 12451
* 12490 5
s 12491
= 12489 12492
imp 12493 89
all 12494
imp 12495 89
* 1 12492
+ 12497 12487
= 17 12498
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
imp 12496 12503
imp 12504 89
imp 12505 89
imp 12486 12506
imp 12507 89
imp 12508 89
imp 748 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12478 12517
imp 848 11629
all 12519
all 12520
* 112 929
s 12522
+ 12523 1
= 12524 857
imp 12525 89
all 12526
imp 12527 89
+ 862 12522
= 17 12529
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
imp 12528 12534
imp 12535 89
imp 12536 89
imp 12521 12537
imp 12538 89
imp 12539 89
imp 748 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 11643 12548
all 12549
spec 2568 379 3810
spec 12550 133 12551
spec 12518 253 12552
* 534 112
s 12554
+ 12555 1
= 12556 12453
imp 12557 89
all 12558
imp 12559 89
+ 12458 12554
= 17 12561
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
imp 12560 12566
imp 12567 89
imp 12568 89
imp 12450 12569
imp 12570 89
imp 12571 89
imp 748 12572
imp 12573 89
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 12137 12580
spec 12581 1 3810
mp 11327 12582 3810
mp 12442 12553 12583
subst 12333 3591 12334 12402 12584
subst 12261 12262 148 12305 12585
intro 12586
mp 11328 3810 3810
intro 12588
intro 12589
mp 11330 3810 12590
intro 12591
dne 12592
mp 11328 12587 12593
intro 12594
mp 11327 3810 3810
intro 12596
intro 12597
mp 11330 3810 12598
intro 12599
dne 12600
mp 11327 12595 12601
intro 12602
mp 11331 12603 3810
mp 12225 3810 12604
intro 12605
gen 12606
mp 11333 12188 12607
intro 12608
dne 12609
intro 12610
gen 12611
intro 12612
gen 12613
mp 11963 12109 12614
intro 12615
gen 12616
gen 12617
gen 12618
mp 3120 11922 12619
intro 12620
= 17 4386
imp 12622 89
imp 11275 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
= 680 1148
imp 12629 89
all 12630
imp 12631 89
+ 1153 112
= 17 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 12632 12638
imp 12639 89
imp 12640 89
imp 11521 12641
imp 12642 89
imp 12643 89
imp 748 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
= 112 9622
imp 12653 89
imp 12652 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
* 578 17
s 12660
= 7 12661
imp 12662 89
all 12663
imp 12664 89
* 1 12661
+ 12666 5
= 112 12667
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 12665 12672
imp 12673 89
imp 12674 89
all 12675
= 379 333
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 322 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
all 12686
spec 350 5 3810
spec 12687 1 12688
spec 348 112 12689
= 127 12138
imp 12691 89
imp 11572 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
spec 12695 1 3810
= 127 741
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
imp 739 12703
imp 12704 89
= 527 333
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 322 12710
imp 12711 89
= 527 3051
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
imp 3050 12717
imp 12718 89
imp 12712 12719
imp 968 12720
all 12721
all 12722
= 169 973
imp 12724 89
all 12725
imp 12726 89
+ 978 17
= 127 12728
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 12727 12733
imp 12734 89
imp 12735 89
imp 12723 12736
imp 12737 89
imp 12738 89
imp 12705 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
spec 12650 17 3810
s 5099
= 733 12746
imp 12747 89
all 12748
imp 12749 89
* 1 12746
+ 12751 51
= 112 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 12750 12757
imp 12758 89
* 756 127
s 12760
= 3004 12761
imp 12762 89
all 12763
imp 12764 89
* 1 12761
+ 12766 3002
= 379 12767
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
imp 12765 12772
imp 12773 89
imp 818 12774
imp 1403 12775
all 12776
all 12777
imp 12778 12675
imp 12779 89
imp 12780 89
imp 12759 12781
imp 12782 89
spec 12742 5 3810
mp 12759 3810 3810
= 7 399
imp 12786 89
all 12787
imp 12788 89
* 1 399
+ 12790 5
= 527 12791
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
imp 12789 12796
imp 12797 89
* 2160 379
s 12799
= 3046 12800
imp 12801 89
all 12802
imp 12803 89
* 1 12800
+ 12805 3044
= 527 12806
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
imp 12804 12811
imp 12812 89
imp 12798 12813
imp 10287 12814
= 169 901
imp 12816 89
all 12817
imp 12818 89
* 756 527
s 12820
= 11300 12821
imp 12822 89
all 12823
imp 12824 89
* 1 12821
+ 12826 11298
= 534 12827
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 12825 12832
imp 12833 89
imp 543 12834
imp 12819 12835
all 12836
spec 12837 5 3810
spec 12815 1 12838
= 4222 1001
imp 12840 89
all 12841
imp 12842 89
= 5369 5
imp 12844 89
all 12845
imp 12846 89
imp 12847 4866
imp 9250 12848
imp 108 4871
imp 2816 12850
all 12851
spec 125 6 3810
spec 12852 527 12853
spec 12849 844 12854
mp 1403 12855 3810
spec 102 527 3810
mp 12843 12856 12857
mp 11231 12839 12858
mp 818 12859 3810
intro 12860
intro 12861
gen 12862
gen 12863
mp 12778 3810 12864
mp 12674 12865 3810
intro 12866
mp 12780 12785 12867
intro 12868
mp 12783 12784 12869
intro 12870
mp 12744 12745 12871
intro 12872
mp 12652 3810 12873
* 1674 17
s 12875
= 2960 12876
imp 12877 89
all 12878
imp 12879 89
* 1 12876
+ 12881 2958
= 112 12882
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
imp 12880 12887
imp 12888 89
= 577 12876
imp 12890 89
all 12891
imp 12892 89
+ 12881 127
= 112 12894
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 12893 12899
imp 12900 89
* 10149 112
s 12902
= 900 12903
imp 12904 89
all 12905
imp 12906 89
* 1 12903
+ 12908 379
= 127 12909
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
imp 12907 12914
imp 12915 89
= 7 12903
imp 12917 89
all 12918
imp 12919 89
+ 12908 5
= 127 12921
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
imp 12920 12926
imp 12927 89
imp 12928 5705
imp 12916 12929
* 10213 127
s 12931
= 169 12932
imp 12933 89
all 12934
imp 12935 89
* 1 12932
+ 12937 17
= 379 12938
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
imp 12936 12943
imp 12944 89
= 7 12932
imp 12946 89
all 12947
imp 12948 89
+ 12937 5
= 379 12950
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
imp 12949 12955
imp 12956 89
imp 12957 104
imp 12945 12958
all 12959
= 169 399
imp 12961 89
all 12962
imp 12963 89
+ 12790 17
= 527 12965
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
imp 12964 12970
imp 12971 89
imp 12798 104
imp 12972 12973
all 12974
all 12975
= 534 477
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
imp 475 12981
imp 12982 89
= 534 632
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
imp 631 12988
imp 12989 89
imp 12990 104
imp 12983 12991
all 12992
all 12993
all 12994
spec 645 17 3810
spec 12995 5 12996
spec 12976 576 12997
spec 12960 112 12998
spec 12930 9622 12999
mp 12901 13000 3810
= 3443 844
imp 13002 89
all 13003
imp 13004 89
* 844 112
s 13006
= 7 13007
imp 13008 89
all 13009
imp 13010 89
* 1 13007
+ 13012 5
= 127 13013
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
imp 13011 13018
imp 13019 89
= 2508 12903
imp 13021 89
all 13022
imp 13023 89
+ 12908 2506
= 127 13025
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 13024 13030
imp 13031 89
imp 13020 13032
imp 13005 13033
imp 11231 12775
all 13035
spec 13036 127 3810
spec 13034 1 13037
mp 8095 13038 8139
mp 12674 13039 3810
mp 12889 13001 13040
mp 12653 12874 13041
intro 13042
mp 12656 12698 13043
intro 13044
mp 12697 3810 13045
intro 13046
gen 13047
mp 12676 12690 13048
intro 13049
dne 13050
intro 13051
mp 1387 3810 3810
intro 13053
intro 13054
mp 2991 3810 13055
intro 13056
dne 13057
mp 1387 13052 13058
intro 13059
mp 2538 3810 3810
intro 13061
intro 13062
mp 2991 3810 13063
intro 13064
dne 13065
mp 2538 13060 13066
intro 13067
mp 2992 3810 3810
intro 13069
intro 13070
mp 2994 3810 13071
intro 13072
dne 13073
mp 2992 13068 13074
intro 13075
mp 748 3810 3810
intro 13077
intro 13078
mp 2994 3810 13079
intro 13080
dne 13081
mp 748 13076 13082
intro 13083
mp 2995 13084 3810
mp 12659 3810 13085
intro 13086
gen 13087
mp 2997 3810 13088
intro 13089
dne 13090
mp 12628 3810 13091
intro 13092
gen 13093
mp 3000 3810 13094
intro 13095
dne 13096
intro 13097
gen 13098
gen 13099
gen 13100
mp 3043 12621 13101
intro 13102
= 5 51
= 17 51
= 577 12746
imp 13106 89
all 13107
imp 13108 89
+ 12751 127
= 112 13110
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
imp 13109 13115
imp 13116 89
= 7 12746
imp 13118 89
all 13119
imp 13120 89
+ 12751 5
= 112 13122
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
imp 13121 13127
imp 13128 89
imp 13129 9204
imp 13117 13130
s 4357
= 169 13132
imp 13133 89
all 13134
imp 13135 89
* 1 13132
+ 13137 17
= 127 13138
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 13136 13143
imp 13144 89
= 7 13132
imp 13146 89
all 13147
imp 13148 89
+ 13137 5
= 127 13150
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 13149 13155
imp 13156 89
imp 13157 104
imp 13145 13158
all 13159
= 527 477
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
imp 475 13165
imp 13166 89
= 527 632
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
imp 631 13172
imp 13173 89
imp 13174 104
imp 13167 13175
all 13176
all 13177
all 13178
spec 645 5 3810
spec 13179 1 13180
spec 643 0 13181
spec 13160 17 13182
spec 13131 51 13183
mp 1360 13184 3810
mp 748 13185 3810
intro 13186
mp 1360 3810 3810
intro 13188
intro 13189
mp 2977 3810 13190
intro 13191
dne 13192
mp 1360 13187 13193
intro 13194
mp 2976 3810 3810
intro 13196
intro 13197
mp 2977 3810 13198
intro 13199
dne 13200
mp 2976 13195 13201
intro 13202
mp 2978 3810 3810
intro 13204
intro 13205
mp 2980 3810 13206
intro 13207
dne 13208
mp 2978 13203 13209
intro 13210
mp 2980 3810 13079
intro 13212
dne 13213
mp 748 13211 13214
intro 13215
mp 2981 13216 3810
mp 13105 3810 13217
intro 13218
gen 13219
mp 2983 3810 13220
intro 13221
dne 13222
mp 13104 3810 13223
intro 13224
gen 13225
mp 2986 3810 13226
intro 13227
dne 13228
intro 13229
gen 13230
gen 13231
mp 2990 13103 13232
intro 13233
imp 2924 1492
imp 2899 1854
imp 13236 89
imp 13237 89
imp 2930 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 2929 13252
imp 13253 89
imp 13235 13254
imp 13255 89
s 1717
+ 13257 1
= 13258 127
imp 13259 89
all 13260
imp 13261 89
imp 13262 3188
= 128 1717
imp 13264 89
all 13265
imp 13266 89
+ 705 534
= 1498 13268
+ 1024 1061
= 169 13270
imp 13271 89
all 13272
imp 13273 89
imp 13274 772
all 13275
all 13276
+ 892 929
s 13278
* 13279 5
s 13280
= 900 13281
imp 13282 89
all 13283
imp 13284 89
* 1 13281
+ 13286 379
= 17 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 13285 13292
imp 13293 89
imp 13294 89
imp 13277 13295
imp 13296 89
imp 13297 89
imp 748 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 13306 3198
imp 13307 89
imp 13308 89
imp 13269 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 13267 13323
imp 13324 89
imp 13263 13325
imp 13326 89
imp 13262 191
imp 13306 3761
imp 13329 89
imp 13330 89
imp 13269 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13267 13345
imp 13346 89
imp 13328 13347
imp 13348 89
imp 13349 3338
imp 13327 13350
s 10096
+ 13352 1
= 13353 379
imp 13354 89
all 13355
imp 13356 89
imp 13357 1492
= 3246 10096
imp 13359 89
all 13360
imp 13361 89
+ 794 705
= 3614 13363
+ 1053 1024
= 169 13365
imp 13366 89
all 13367
imp 13368 89
imp 13369 772
all 13370
all 13371
s 2863
* 13373 5
s 13374
= 900 13375
imp 13376 89
all 13377
imp 13378 89
* 1 13375
+ 13380 379
= 17 13381
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 13379 13386
imp 13387 89
imp 13388 89
imp 13372 13389
imp 13390 89
imp 13391 89
imp 748 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 3639 1575
imp 13401 89
imp 13402 89
imp 13400 13403
imp 13404 89
imp 13405 89
imp 13364 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13362 13420
imp 13421 89
imp 13358 13422
imp 13423 89
imp 13357 191
imp 13400 3947
imp 13426 89
imp 13427 89
imp 13364 13428
imp 13429 89
imp 13430 89
all 13431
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
imp 13362 13442
imp 13443 89
imp 13425 13444
imp 13445 89
imp 13446 104
imp 13424 13447
all 13448
s 2861
+ 13450 1
= 13451 112
imp 13452 89
all 13453
imp 13454 89
imp 13455 1492
= 113 2861
imp 13457 89
all 13458
imp 13459 89
= 1802 2871
+ 1016 1053
= 169 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 772
all 13467
all 13468
s 13270
* 13470 5
s 13471
= 900 13472
imp 13473 89
all 13474
imp 13475 89
* 1 13472
+ 13477 379
= 17 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13476 13483
imp 13484 89
imp 13485 89
imp 13469 13486
imp 13487 89
imp 13488 89
imp 748 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 13497 1854
imp 13498 89
imp 13499 89
imp 13461 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13460 13514
imp 13515 89
imp 13456 13516
imp 13517 89
imp 13455 191
imp 13497 1879
imp 13520 89
imp 13521 89
imp 13461 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13460 13536
imp 13537 89
imp 13519 13538
imp 13539 89
imp 13540 104
imp 13518 13541
all 13542
all 13543
spec 1905 5800 3810
spec 13544 17 13545
spec 13449 5 13546
spec 13351 1 13547
= 5800 5800
= 1262 1262
= 13258 379
imp 13551 89
all 13552
imp 13553 89
imp 13554 191
= 3246 1717
imp 13556 89
all 13557
imp 13558 89
= 3614 13268
imp 13306 3947
imp 13561 89
imp 13562 89
imp 13560 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13559 13577
imp 13578 89
imp 13555 13579
imp 13580 89
imp 13581 13349
imp 13550 13582
= 490 1717
= 13353 527
imp 13585 89
all 13586
imp 13587 89
imp 13588 191
= 1009 10096
imp 13590 89
all 13591
imp 13592 89
= 1014 13363
imp 13400 5509
imp 13595 89
imp 13596 89
imp 13594 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13593 13611
imp 13612 89
imp 13589 13613
imp 13614 89
= 13353 17
imp 13616 89
all 13617
imp 13618 89
imp 13619 191
= 25 10096
imp 13621 89
all 13622
imp 13623 89
= 890 13363
imp 13400 1766
imp 13626 89
imp 13627 89
imp 13625 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 13624 13642
imp 13643 89
imp 13620 13644
imp 13645 89
imp 13615 13646
imp 13584 13647
all 13648
= 18 10096
= 13451 17
imp 13651 89
all 13652
imp 13653 89
imp 13654 191
= 25 2861
imp 13656 89
all 13657
imp 13658 89
= 890 2871
imp 13497 1766
imp 13661 89
imp 13662 89
imp 13660 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 13659 13677
imp 13678 89
imp 13655 13679
imp 13680 89
imp 13540 13681
imp 13650 13682
all 13683
all 13684
spec 2848 5800 3810
spec 13685 112 13686
spec 13649 17 13687
spec 13583 5 13688
refl 5800
law 13690
mp 13549 13689 13691
mp 2920 13692 3810
mp 13256 13548 13693
mp 2951 13694 3810
intro 13695
intro 13696
gen 13697
gen 13698
gen 13699
gen 13700
mp 2957 13234 13701
intro 13702
imp 1146 12641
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
imp 13714 89
all 13715
spec 888 112 3810
imp 4588 3188
imp 3479 3198
imp 13719 89
imp 13720 89
imp 4594 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 4593 13735
imp 13736 89
imp 13718 13737
imp 13738 89
imp 4660 3836
imp 1052 4030
imp 13741 89
imp 13742 89
imp 4666 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 4665 13757
imp 13758 89
imp 13740 13759
imp 13760 89
* 64 112
= 13762 17
+ 127 379
= 13764 527
+ 379 527
= 13766 534
= 3443 1544
imp 13768 89
all 13769
imp 13770 89
+ 1549 527
= 17 13772
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 13771 13777
imp 13778 89
imp 13779 89
imp 1541 13780
imp 13781 89
imp 13782 89
imp 748 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
all 13789
imp 13790 89
= 680 903
imp 13792 89
all 13793
imp 13794 89
+ 908 112
= 17 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13795 13801
imp 13802 89
imp 13803 89
imp 899 13804
imp 13805 89
imp 13806 89
imp 748 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
= 999 112
= 2090 527
imp 13817 89
all 13818
imp 13819 89
imp 13820 1007
= 1009 705
imp 13822 89
all 13823
imp 13824 89
= 1014 892
imp 2136 1098
imp 13827 89
imp 13828 89
imp 13826 13829
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 13825 13843
imp 13844 89
imp 13821 13845
imp 13846 89
imp 13816 13847
imp 13815 13848
imp 964 13849
imp 13791 13850
imp 13767 13851
+ 527 534
= 13853 705
= 1002 1509
imp 13855 89
all 13856
imp 13857 89
+ 1514 534
= 17 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 13858 13864
imp 13865 89
imp 13866 89
imp 1506 13867
imp 13868 89
imp 13869 89
imp 748 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
= 680 1544
imp 13879 89
all 13880
imp 13881 89
+ 1549 112
= 17 13883
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 13882 13888
imp 13889 89
imp 13890 89
imp 1541 13891
imp 13892 89
imp 13893 89
imp 748 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
= 1570 127
= 4752 534
imp 13904 89
all 13905
imp 13906 89
imp 13907 7419
= 4222 794
imp 13909 89
all 13910
imp 13911 89
= 4227 1061
* 59 794
= 13914 17
imp 13915 89
imp 998 13916
imp 13917 89
imp 13918 89
imp 4252 13919
imp 13920 89
imp 13921 89
imp 4797 13922
imp 13923 89
imp 13924 89
imp 13913 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13912 13939
imp 13940 89
imp 13908 13941
imp 13942 89
imp 13903 13943
imp 13902 13944
imp 1851 13945
imp 13878 13946
imp 13854 13947
all 13948
+ 534 705
= 13950 794
= 680 1509
imp 13952 89
all 13953
imp 13954 89
+ 1514 112
= 17 13956
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
imp 13955 13961
imp 13962 89
imp 13963 89
imp 1506 13964
imp 13965 89
imp 13966 89
imp 748 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
= 6441 705
imp 13976 89
all 13977
imp 13978 89
imp 13979 7538
= 5369 929
imp 13981 89
all 13982
imp 13983 89
= 5374 1024
* 59 929
= 13986 17
imp 13987 89
imp 998 13988
imp 13989 89
imp 13990 89
imp 5399 13991
imp 13992 89
imp 13993 89
imp 6488 13994
imp 13995 89
imp 13996 89
imp 13985 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 13984 14011
imp 14012 89
imp 13980 14013
imp 14014 89
imp 3191 14015
imp 13975 14016
imp 1569 14017
imp 3479 14018
imp 13951 14019
all 14020
all 14021
= 6568 794
imp 14023 89
all 14024
imp 14025 89
= 534 0
imp 14026 14027
= 8501 892
imp 14029 89
all 14030
imp 14031 89
+ 1061 112
= 14033 1053
= 577 4772
imp 14035 89
all 14036
imp 14037 89
+ 4777 127
= 17 14039
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 14038 14044
imp 14045 89
imp 14046 89
imp 4770 14047
imp 14048 89
imp 14049 89
imp 748 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
* 59 892
= 14059 17
imp 14060 89
imp 998 14061
imp 14062 89
imp 14063 89
imp 14058 14064
imp 14065 89
imp 14066 89
imp 6614 14067
imp 14068 89
imp 14069 89
imp 14034 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 14032 14084
imp 14085 89
imp 14028 14086
imp 14087 89
imp 4023 14088
imp 998 14089
imp 3639 14090
imp 1052 14091
imp 4666 14092
all 14093
all 14094
all 14095
= 2247 929
imp 14097 89
all 14098
imp 14099 89
imp 14100 1007
= 8580 1061
imp 14102 89
all 14103
imp 14104 89
+ 1024 112
= 14106 1016
= 577 6463
imp 14108 89
all 14109
imp 14110 89
+ 6468 127
= 17 14112
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 14111 14117
imp 14118 89
imp 14119 89
imp 6460 14120
imp 14121 89
imp 14122 89
imp 748 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14131 1095
imp 14132 89
imp 14133 89
imp 2294 14134
imp 14135 89
imp 14136 89
imp 14107 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14105 14151
imp 14152 89
imp 14101 14153
imp 14154 89
imp 1000 14155
imp 998 14156
imp 1089 14157
imp 2136 14158
imp 13826 14159
all 14160
all 14161
all 14162
all 14163
= 890 1061
+ 1025 1
= 14166 527
imp 14167 89
all 14168
imp 14169 89
imp 14170 1007
= 1009 1024
imp 14172 89
all 14173
imp 14174 89
= 1014 2101
v n21
= 169 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 772
all 14182
all 14183
s 6579
* 14185 5
s 14186
= 900 14187
imp 14188 89
all 14189
imp 14190 89
* 1 14187
+ 14192 379
= 17 14193
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
imp 14191 14198
imp 14199 89
imp 14200 89
imp 14184 14201
imp 14202 89
imp 14203 89
imp 748 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 14212 1098
imp 14213 89
imp 14214 89
imp 14176 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 14175 14229
imp 14230 89
imp 14171 14231
imp 14232 89
imp 1000 14233
imp 998 14234
imp 964 14235
imp 4797 14236
imp 14165 14237
all 14238
all 14239
all 14240
all 14241
all 14242
spec 1130 527 3810
spec 14243 127 14244
spec 14164 112 14245
spec 14096 379 14246
spec 14022 17 14247
spec 13949 1 14248
spec 13852 5 14249
= 13766 1
= 1 10096
spec 7273 127 7274
refl 1717
law 14254
subst 14252 1717 13764 14253 14255
subst 14251 1717 527 3810 14256
mp 13765 14250 14257
mp 928 14258 3810
mp 13714 14259 3810
mp 964 14260 3810
* 5707 127
= 14262 1
* 59 112
= 1717 527
= 10096 534
imp 936 11561
imp 14267 89
imp 14268 89
imp 748 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
* 70 127
= 14278 112
imp 14277 14279
imp 928 14280
imp 13791 14281
imp 14266 14282
imp 8318 14283
imp 8399 7419
imp 5399 13919
imp 14286 89
imp 14287 89
imp 4797 14288
imp 14289 89
imp 14290 89
imp 8405 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 8404 14305
imp 14306 89
imp 14285 14307
imp 14308 89
= 2861 705
imp 13815 13903
imp 1569 14311
imp 13878 14312
imp 14310 14313
imp 14309 14314
all 14315
= 6441 794
imp 14317 89
all 14318
imp 14319 89
imp 14320 7538
= 8501 929
imp 14322 89
all 14323
imp 14324 89
= 14033 1024
imp 14058 13991
imp 14327 89
imp 14328 89
imp 6488 14329
imp 14330 89
imp 14331 89
imp 14326 14332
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
imp 14343 89
all 14344
imp 14345 89
imp 14325 14346
imp 14347 89
imp 14321 14348
imp 14349 89
= 13268 794
imp 13902 3191
imp 3639 14352
imp 3479 14353
imp 14351 14354
imp 14350 14355
all 14356
all 14357
= 6568 929
imp 14359 89
all 14360
imp 14361 89
imp 14362 14027
= 8580 892
imp 14364 89
all 14365
imp 14366 89
= 14106 1053
imp 14131 14064
imp 14369 89
imp 14370 89
imp 6614 14371
imp 14372 89
imp 14373 89
imp 14368 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14367 14388
imp 14389 89
imp 14363 14390
imp 14391 89
imp 998 4023
imp 1089 14393
imp 1052 14394
imp 1015 14395
imp 14392 14396
all 14397
all 14398
all 14399
= 2247 892
imp 14401 89
all 14402
imp 14403 89
imp 14404 1007
+ 892 1
= 14406 1061
imp 14407 89
all 14408
imp 14409 89
+ 1053 112
= 14411 1016
= 577 6589
imp 14413 89
all 14414
imp 14415 89
+ 6594 127
= 17 14417
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 14416 14422
imp 14423 89
imp 14424 89
imp 6586 14425
imp 14426 89
imp 14427 89
imp 748 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 1095
imp 14437 89
imp 14438 89
imp 2294 14439
imp 14440 89
imp 14441 89
imp 14412 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14410 14456
imp 14457 89
imp 14405 14458
imp 14459 89
imp 4252 1474
imp 2136 14461
imp 6413 14462
imp 14460 14463
all 14464
all 14465
all 14466
all 14467
imp 4797 1475
imp 14165 14469
imp 14233 14470
all 14471
all 14472
all 14473
all 14474
all 14475
spec 1484 527 3810
spec 14476 379 14477
spec 14468 112 14478
spec 14400 127 14479
spec 14358 17 14480
spec 14316 5 14481
spec 14284 1 14482
mp 8219 14483 3810
mp 14265 14484 3810
mp 928 14485 3810
mp 964 14486 3810
mp 13714 14487 3810
* 1 9931
* 69 127
= 1 14490
= 14490 1
* 5707 1
* 5 70
= 14493 14494
spec 85 5 12280
spec 14495 112 14496
= 14490 4386
= 70 9156
spec 66 5 3810
spec 14499 1 14500
refl 14264
law 14502
subst 14498 59 64 14501 14503
subst 14492 13762 14489 14497 14504
subst 14491 14264 14489 14505 14503
subst 14263 14489 14264 14506 14497
subst 14263 14264 17 14488 14507
mp 13763 14261 14508
mp 13761 3810 14509
intro 14510
gen 14511
mp 13716 13717 14512
intro 14513
dne 14514
mp 13739 3810 14515
intro 14516
gen 14517
mp 13716 13717 14518
intro 14519
dne 14520
mp 4513 3810 14521
intro 14522
gen 14523
mp 13716 13717 14524
intro 14525
dne 14526
intro 14527
intro 14528
gen 14529
gen 14530
gen 14531
gen 14532
mp 2849 13703 14533
intro 14534
* 2686 17
= 14536 1
= 3255 1
+ 1 9156
* 5 2689
= 1 14540
= 14540 1
* 1 5015
= 10536 1
+ 52 9156
+ 1 9931
= 10551 14546
spec 53 1 3810
refl 14545
law 14549
subst 14547 52 1 14548 14550
* 5 231
+ 10550 59
= 14552 14553
spec 74 1 3810
spec 73 51 14555
spec 14554 17 14556
subst 14544 14545 14539 14551 14557
= 14540 59
refl 2804
law 14560
subst 14559 2803 5015 5055 14561
subst 14542 14543 14539 14558 14562
subst 14541 2804 14539 14563 14561
= 3255 59
refl 2678
law 14566
subst 14565 168 5015 5074 14567
subst 14538 14543 14539 14558 14568
subst 14538 14539 2804 14564 14569
imp 1679 191
imp 1716 1652
imp 14572 89
imp 14573 89
imp 1681 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
imp 582 14588
imp 14589 89
imp 14571 14590
imp 14591 89
= 9902 5146
imp 14592 14593
imp 3219 14594
imp 5987 1492
imp 3479 13403
imp 14597 89
imp 14598 89
imp 6264 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
all 14611
imp 14612 89
imp 6263 14613
imp 14614 89
imp 14596 14615
imp 14616 89
= 1407 10209
imp 10208 14618
imp 14617 14619
all 14620
= 10214 298
imp 14622 89
all 14623
imp 14624 89
imp 14625 191
= 1943 1542
imp 10248 1982
imp 14628 89
imp 14629 89
imp 14627 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 2573 14644
imp 14645 89
imp 14626 14646
imp 14647 89
= 972 2678
imp 14648 14649
imp 4656 14650
all 14651
all 14652
spec 2684 112 3810
spec 14653 17 14654
spec 14621 5 14655
spec 14595 1 14656
mp 1875 14657 3810
= 1675 5
imp 14659 89
all 14660
imp 14661 89
imp 14662 1492
= 8 578
imp 14664 89
all 14665
imp 14666 89
= 1262 937
imp 1716 6998
imp 14669 89
imp 14670 89
imp 14668 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
imp 14667 14685
imp 14686 89
imp 14663 14687
imp 14688 89
= 1 298
refl 168
law 14691
subst 14690 168 5015 5074 14692
subst 5057 5015 168 14693 5055
= 7 2686
imp 14695 89
all 14696
imp 14697 89
imp 14698 1492
+ 2686 1
= 14700 5
imp 14701 89
all 14702
imp 14703 89
+ 2702 112
= 14705 127
= 577 2715
imp 14707 89
all 14708
imp 14709 89
+ 2720 127
= 17 14711
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 14710 14716
imp 14717 89
imp 14718 89
imp 2711 14719
imp 14720 89
imp 14721 89
imp 748 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 1575
imp 14731 89
imp 14732 89
imp 1173 14733
imp 14734 89
imp 14735 89
imp 14706 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
imp 14704 14750
imp 14751 89
imp 14699 14752
imp 14753 89
= 1 576
subst 14755 298 5017 9965 5735
subst 9954 5017 298 14756 9952
subst 14754 2689 298 14757 3810
subst 14689 2803 168 14694 14758
mp 2676 14658 14759
subst 10901 2678 2804 14570 14760
= 14536 9156
refl 2802
law 14763
subst 14762 2689 5017 9952 14764
subst 14537 10902 10522 10926 14765
subst 14537 10522 2677 10932 14766
subst 14537 2677 2804 14761 14767
intro 14768
intro 14769
gen 14770
gen 14771
gen 14772
gen 14773
mp 2811 14535 14774
intro 14775
imp 1796 89
spec 4484 17 4485
mp 14777 14778 3810
= 9902 3255
imp 14277 89
all 14781
spec 888 127 3810
= 10092 8087
* 844 127
= 14785 8044
imp 998 89
all 14787
spec 888 17 3810
* 1001 379
= 14790 8057
= 69 193
imp 14792 89
all 14793
= 59 0
imp 14795 89
spec 198 59 3810
= 0 59
spec 4419 59 4420
= 231 148
imp 14800 89
all 14801
imp 14802 89
imp 244 14803
imp 508 14804
spec 251 5 3810
spec 14805 1 14806
imp 13902 244
spec 1757 527 3810
spec 14808 5 14809
mp 1851 14810 3810
mp 240 14807 14811
imp 13714 244
spec 1757 112 3810
spec 14813 1 14814
mp 998 14815 3810
mp 244 14812 14816
mp 248 14799 14817
subst 12052 59 0 3810 12075
mp 14798 14818 14819
intro 14820
mp 14796 14797 14821
* 379 1001
= 2443 14823
* 2443 193
* 14823 193
= 14825 14826
* 901 534
* 14828 193
* 527 937
* 14830 193
= 14829 14831
= 14828 14830
imp 14832 14833
* 1542 705
* 14835 193
= 14836 221
= 14835 5
imp 14837 14838
all 14839
spec 229 2443 3810
spec 14840 14823 14841
spec 14834 1 14842
* 14828 1
* 14830 1
= 14844 14845
* 14828 363
= 14847 1
* 69 527
* 937 14849
* 14823 69
* 363 534
* 901 14852
= 14853 1
* 937 112
* 901 127
= 14856 1
* 10960 5
* 14858 379
* 14855 17
* 14860 527
= 14861 1
* 17 379
* 5 14863
* 379 534
* 17 14865
* 5 14866
+ 14864 14867
* 14830 363
= 1 14869
= 14869 1
+ 379 14865
* 14872 5707
* 527 705
+ 527 14874
* 14875 5719
= 14876 1
* 379 5707
* 14865 5707
+ 14878 14879
* 527 5719
* 14874 5719
+ 14881 14882
= 14883 1
+ 14864 14879
* 112 527
* 17 14886
+ 14887 14882
+ 14887 1
= 14888 14889
= 14882 1
* 17 534
* 5 14892
* 379 14893
* 112 705
* 17 14895
* 527 14896
= 14897 1
* 379 14892
* 5 14899
* 527 14895
* 17 14901
= 14902 70
= 14901 1
* 14863 534
* 14886 1
* 112 11499
= 14906 14907
all 12291
spec 86 17 3810
spec 14909 379 14910
spec 14908 534 14911
* 8120 534
* 12411 705
* 1 705
= 14914 14915
= 11499 12138
spec 66 379 3810
spec 14917 17 14918
refl 14913
law 14920
subst 14916 8120 14863 14919 14921
= 1 14914
* 12411 1
* 527 253
= 14924 14925
* 9261 1
* 534 59
= 14927 14928
all 14929
spec 86 379 3810
spec 14930 17 14931
spec 14926 534 14932
subst 14923 14913 14899 14933 14921
subst 14904 14913 14905 14922 14934
subst 14904 14905 14866 14912 14935
refl 14900
law 14937
subst 14903 14899 14866 14936 14938
* 1229 14892
* 17 527
* 14941 1
* 17 11499
= 14942 14943
* 148 1
* 112 59
= 14945 14946
all 14947
spec 86 5 3810
spec 14948 379 14949
spec 14944 14892 14950
* 8111 14892
* 8632 14895
* 1 14895
= 14953 14954
spec 14917 5 14918
refl 14952
law 14957
subst 14955 8111 1229 14956 14958
= 1 14953
* 8632 1
* 527 70
= 14961 14962
spec 14930 5 14931
spec 14963 14892 14964
subst 14960 14952 14894 14965 14958
subst 14898 14952 14940 14959 14966
subst 14898 14940 14900 14951 14967
subst 14898 14900 14867 14939 14968
* 534 5707
* 379 14970
* 705 5719
* 527 14972
= 14973 11499
= 14972 1
* 534 17
* 5 14976
* 17 9278
= 14978 70
* 705 1
= 14980 14915
spec 66 534 3810
spec 14981 17 14982
refl 14977
law 14984
subst 14979 14976 14892 14983 14985
* 2506 17
* 17 705
* 14988 1
* 17 14980
= 14989 14990
spec 14948 534 14949
spec 14991 17 14992
* 9261 17
* 705 17
* 14995 112
= 14996 3032
spec 14981 5 14982
refl 14994
law 14999
subst 14997 9261 2506 14998 15000
= 1 14996
* 14995 1
* 705 70
= 15003 15004
* 794 5
* 15006 1
* 794 59
= 15007 15008
all 15009
spec 86 534 3810
spec 15010 5 15011
spec 15005 17 15012
subst 15002 14994 14970 15013 15000
subst 14975 14994 14987 15001 15014
subst 14975 14987 14977 14993 15015
subst 14975 14977 14893 14986 15016
refl 14971
law 15018
subst 14974 14970 14893 15017 15019
* 14874 1
* 527 14980
= 15021 15022
spec 14930 534 14931
spec 15023 5707 15024
subst 14891 14971 14894 15020 15025
subst 14891 14894 14867 14969 15026
refl 14885
law 15028
subst 14890 14879 14867 15027 15029
+ 1 14882
= 14883 15031
= 14881 1
* 5 8120
* 17 12411
= 15035 70
refl 15034
law 15037
subst 15036 8120 14863 14919 15038
* 1229 17
spec 14944 17 14950
* 8111 17
* 8632 112
= 15043 3032
refl 15042
law 15045
subst 15044 8111 1229 14956 15046
= 1 15043
spec 14963 17 14964
subst 15048 15042 14878 15049 15046
subst 15033 15042 15040 15047 15050
subst 15033 15040 15034 15041 15051
subst 15033 15034 14864 15039 15052
refl 14880
law 15054
subst 15032 14878 14864 15053 15055
subst 14884 14885 14868 15030 15056
* 14875 1
+ 11499 15021
= 15058 15059
* 5198 1
* 534 1
+ 15062 59
= 15061 15063
all 15064
spec 80 379 3810
spec 15065 14865 15066
spec 15060 5707 15067
subst 14877 14880 14868 15057 15068
* 14872 69
* 14875 363
= 15071 15058
refl 15070
law 15073
subst 15072 69 5707 5713 15074
* 1 363
= 14869 15076
= 14830 1
+ 51 534
* 379 15079
+ 51 705
* 527 15081
= 15082 1
+ 11476 14865
* 527 51
+ 15085 14874
+ 1 14874
= 15086 15087
spec 53 379 3810
refl 15084
law 15090
subst 15088 11476 379 15089 15091
* 527 231
+ 15085 11499
= 15093 15094
* 534 8
+ 9261 15062
= 15096 15097
all 15098
spec 74 379 3810
spec 15099 51 15100
spec 15095 534 15101
subst 15083 15084 14872 15092 15102
= 14830 11499
= 937 1
+ 1 705
= 5369 15106
spec 15 534 3810
spec 15107 51 15108
+ 705 51
= 1 15110
= 15110 1
s 6814
s 12015
= 15114 193
add0 534
law 15116
refl 15113
law 15118
subst 15115 6814 534 15117 15119
addS 534 0
law 15121
subst 15112 15113 1001 15120 15122
refl 2702
law 15124
subst 15111 2702 1001 15123 15125
subst 15105 2702 15079 15109 15126
refl 14823
law 15128
subst 15104 1001 15079 15127 15129
subst 15078 15080 14872 15103 15130
refl 14851
law 15132
subst 15077 14823 14872 15131 15133
subst 14871 15070 14873 15075 15134
subst 14871 14873 14868 15069 15135
subst 14870 14851 14868 15136 15133
+ 5707 14893
* 15138 379
+ 5719 14896
* 15140 527
= 15141 1
* 5707 379
* 14893 379
+ 15143 15144
* 5719 527
* 14896 527
+ 15146 15147
= 15148 1
+ 14864 15144
+ 14887 15147
= 15151 14889
= 15147 1
* 14892 379
* 5 15154
* 14895 527
* 17 15156
= 15157 70
= 15156 1
* 17 10871
* 112 3121
= 15161 253
spec 14981 379 14982
refl 15160
law 15164
subst 15162 10871 14865 15163 15165
* 14895 1
* 112 14980
= 15167 15168
spec 14909 534 14910
spec 15169 379 15170
subst 15159 15160 14866 15166 15171
refl 15155
law 15173
subst 15158 15154 14866 15172 15174
* 14896 1
* 17 15167
= 15176 15177
spec 14948 14892 14949
spec 15178 379 15179
subst 15153 15155 14867 15175 15180
refl 15150
law 15182
subst 15152 15144 14867 15181 15183
+ 1 15147
= 15148 15185
* 5719 1
* 17 253
= 15187 15188
spec 14948 17 14949
spec 15189 379 15190
refl 15145
law 15192
subst 15186 15143 14864 15191 15193
subst 15149 15150 14868 15184 15194
* 15140 1
+ 15187 15176
= 15196 15197
+ 9940 5
* 15199 1
* 9940 1
+ 15201 59
= 15200 15202
all 15203
spec 80 5707 3810
spec 15204 14893 15205
spec 15198 379 15206
subst 15142 15145 14868 15195 15207
= 14861 12138
= 14860 1
+ 17 14892
* 15211 5
+ 112 14895
* 15213 17
= 15214 1
* 14892 5
+ 69 15216
* 14895 17
+ 363 15218
= 15219 1
+ 5707 15216
+ 5719 15218
= 15222 5720
= 15218 1
* 17 2506
* 112 14988
= 15226 1
* 5707 534
spec 15189 534 15190
* 69 534
* 363 705
= 15231 14915
refl 15230
law 15233
subst 15232 69 5707 5713 15234
= 1 15231
* 363 1
* 112 70
= 15237 15238
spec 14909 5 14910
spec 15239 534 15240
subst 15236 15230 15225 15241 15234
subst 15227 15230 15228 15235 15242
subst 15227 15228 14893 15229 15243
* 17 9261
* 112 14995
= 15246 253
refl 15245
law 15248
subst 15247 9261 2506 14998 15249
spec 15169 5 15170
subst 15224 15245 15225 15250 15251
subst 15224 15225 14893 15244 15252
refl 15221
law 15254
subst 15223 15216 14893 15253 15255
+ 1 15218
= 15219 15257
refl 15217
law 15259
subst 15258 69 5707 5713 15260
subst 15220 15221 15138 15256 15261
* 15213 1
+ 253 15167
= 15263 15264
* 5793 1
+ 5851 59
= 15266 15267
all 15268
spec 80 17 3810
spec 15269 14892 15270
spec 15265 5 15271
subst 15215 15217 15138 15262 15272
= 14860 9156
= 14855 1
* 15079 17
* 15081 112
= 15277 1
+ 5099 14976
+ 4357 9278
= 15280 1
+ 17 14976
+ 112 9278
= 15283 113
refl 15282
law 15285
subst 15284 14976 14892 14983 15286
+ 1 9278
= 15280 15288
refl 15279
law 15290
subst 15289 5099 17 5106 15291
subst 15281 15282 15211 15287 15292
* 15081 1
+ 55 14980
= 15294 15295
spec 4381 534 4382
spec 15296 17 15297
subst 15278 15279 15211 15293 15298
= 14855 3032
refl 10960
law 15301
subst 15300 1001 15079 15127 15302
subst 15275 15276 15211 15299 15303
refl 14858
law 15305
subst 15274 10960 15211 15304 15306
subst 15210 15212 15138 15273 15307
refl 14859
law 15309
subst 15209 14858 15138 15308 15310
subst 14862 15139 14868 15208 15311
subst 14862 14868 14851 15137 15312
= 1 14861
* 1542 379
s 15315
+ 15316 1
= 15317 1620
imp 15318 89
all 15319
imp 15320 89
+ 1625 15315
= 17 15322
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
imp 15321 15327
imp 15328 89
imp 15329 89
imp 1617 15330
imp 15331 89
imp 15332 89
imp 748 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
* 1507 527
s 15342
+ 15343 1
= 15344 1691
imp 15345 89
all 15346
imp 15347 89
+ 1696 15342
= 17 15349
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
imp 15348 15354
imp 15355 89
imp 15356 89
imp 1688 15357
imp 15358 89
imp 15359 89
imp 748 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
+ 1001 127
= 15369 937
+ 1952 1
= 15371 937
imp 15372 89
all 15373
imp 15374 89
imp 15375 7419
= 2090 901
imp 15377 89
all 15378
imp 15379 89
= 8439 1062
= 169 6587
imp 15382 89
all 15383
imp 15384 89
imp 15385 772
all 15386
all 15387
s 2363
* 15389 5
s 15390
= 900 15391
imp 15392 89
all 15393
imp 15394 89
* 1 15391
+ 15396 379
= 17 15397
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 15395 15402
imp 15403 89
imp 15404 89
imp 15388 15405
imp 15406 89
imp 15407 89
imp 748 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 8475 13919
imp 15417 89
imp 15418 89
imp 15416 15419
imp 15420 89
imp 15421 89
imp 15381 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
all 15434
imp 15435 89
imp 15380 15436
imp 15437 89
imp 15376 15438
imp 15439 89
+ 1618 1
= 15441 901
imp 15442 89
all 15443
imp 15444 89
imp 15445 7538
= 4752 1542
imp 15447 89
all 15448
imp 15449 89
+ 1062 112
= 15451 1025
= 169 2267
imp 15453 89
all 15454
imp 15455 89
imp 15456 772
all 15457
all 15458
s 6461
* 15460 5
s 15461
= 900 15462
imp 15463 89
all 15464
imp 15465 89
* 1 15462
+ 15467 379
= 17 15468
imp 15469 89
all 15470
imp 15471 89
imp 15472 89
imp 15466 15473
imp 15474 89
imp 15475 89
imp 15459 15476
imp 15477 89
imp 15478 89
imp 748 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
= 577 15391
imp 15488 89
all 15489
imp 15490 89
+ 15396 127
= 17 15492
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 15491 15497
imp 15498 89
imp 15499 89
imp 15388 15500
imp 15501 89
imp 15502 89
imp 748 15503
imp 15504 89
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
imp 15511 13991
imp 15512 89
imp 15513 89
imp 15487 15514
imp 15515 89
imp 15516 89
imp 15452 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15450 15531
imp 15532 89
imp 15446 15533
imp 15534 89
+ 937 379
= 15536 901
* 1062 534
s 15538
+ 15539 1
= 15540 8235
imp 15541 89
all 15542
imp 15543 89
+ 8240 15538
= 17 15545
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
imp 15544 15550
imp 15551 89
imp 15552 89
imp 8233 15553
imp 15554 89
imp 15555 89
imp 748 15556
imp 15557 89
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
* 14855 1
* 15565 527
= 15566 14856
imp 14277 15567
imp 15368 15568
imp 15564 15569
imp 15537 15570
imp 15535 15571
+ 1689 1
= 15573 1542
imp 15574 89
all 15575
imp 15576 89
imp 15577 14027
= 6441 1507
imp 15579 89
all 15580
imp 15581 89
+ 1025 112
= 15583 2109
= 169 14185
imp 15585 89
all 15586
imp 15587 89
imp 15588 772
all 15589
all 15590
s 6587
* 15592 5
s 15593
= 900 15594
imp 15595 89
all 15596
imp 15597 89
* 1 15594
+ 15599 379
= 17 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
imp 15598 15605
imp 15606 89
imp 15607 89
imp 15591 15608
imp 15609 89
imp 15610 89
imp 748 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
= 577 15462
imp 15620 89
all 15621
imp 15622 89
+ 15467 127
= 17 15624
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
imp 15623 15629
imp 15630 89
imp 15631 89
imp 15459 15632
imp 15633 89
imp 15634 89
imp 748 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
imp 15643 14064
imp 15644 89
imp 15645 89
imp 15619 15646
imp 15647 89
imp 15648 89
imp 15584 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 15582 15663
imp 15664 89
imp 15578 15665
imp 15666 89
+ 901 527
= 15668 1542
* 1025 705
s 15670
+ 15671 1
= 15672 8335
imp 15673 89
all 15674
imp 15675 89
+ 8340 15670
= 17 15677
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
imp 15676 15682
imp 15683 89
imp 15684 89
imp 8332 15685
imp 15686 89
imp 15687 89
imp 748 15688
imp 15689 89
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
= 4022 15315
imp 13815 15697
imp 8260 15698
imp 15696 15699
imp 15669 15700
imp 15667 15701
all 15702
= 2353 1507
imp 15704 89
all 15705
imp 15706 89
= 705 0
imp 15707 15708
= 6568 1062
imp 15710 89
all 15711
imp 15712 89
+ 2109 112
= 15714 2363
= 577 15594
imp 15716 89
all 15717
imp 15718 89
+ 15599 127
= 17 15720
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
imp 15719 15725
imp 15726 89
imp 15727 89
imp 15591 15728
imp 15729 89
imp 15730 89
imp 748 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
* 59 1061
= 15740 17
imp 15741 89
imp 998 15742
imp 15743 89
imp 15744 89
imp 15739 15745
imp 15746 89
imp 15747 89
imp 2400 15748
imp 15749 89
imp 15750 89
imp 15715 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
imp 15713 15765
imp 15766 89
imp 15709 15767
imp 15768 89
+ 1542 534
= 15770 1507
imp 13902 1091
imp 8360 15772
imp 10312 15773
imp 15771 15774
imp 15769 15775
all 15776
all 15777
+ 8333 1
= 15779 1062
imp 15780 89
all 15781
imp 15782 89
= 794 0
imp 15783 15784
= 2247 1025
imp 15786 89
all 15787
imp 15788 89
+ 2363 112
= 15790 6461
s 14177
= 169 15792
imp 15793 89
all 15794
imp 15795 89
imp 15796 772
all 15797
all 15798
s 14185
* 15800 5
s 15801
= 900 15802
imp 15803 89
all 15804
imp 15805 89
* 1 15802
+ 15807 379
= 17 15808
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
imp 15806 15813
imp 15814 89
imp 15815 89
imp 15799 15816
imp 15817 89
imp 15818 89
imp 748 15819
imp 15820 89
imp 15821 89
all 15822
imp 15823 89
imp 15824 89
all 15825
imp 15826 89
= 577 2375
imp 15828 89
all 15829
imp 15830 89
+ 2380 127
= 17 15832
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 15831 15837
imp 15838 89
imp 15839 89
imp 2372 15840
imp 15841 89
imp 15842 89
imp 748 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
* 59 1024
= 15852 17
imp 15853 89
imp 998 15854
imp 15855 89
imp 15856 89
imp 15851 15857
imp 15858 89
imp 15859 89
imp 15827 15860
imp 15861 89
imp 15862 89
imp 15791 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15789 15877
imp 15878 89
imp 15785 15879
imp 15880 89
imp 998 13915
imp 8475 15882
imp 15416 15883
imp 15381 15884
imp 15881 15885
all 15886
all 15887
all 15888
+ 8448 1
= 15890 1025
imp 15891 89
all 15892
imp 15893 89
imp 15894 1007
= 14166 2109
imp 15896 89
all 15897
imp 15898 89
+ 6461 112
= 15900 6587
v n22
s 15902
= 169 15903
imp 15904 89
all 15905
imp 15906 89
imp 15907 772
all 15908
all 15909
s 2365
* 15911 5
s 15912
= 900 15913
imp 15914 89
all 15915
imp 15916 89
* 1 15913
+ 15918 379
= 17 15919
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
imp 15917 15924
imp 15925 89
imp 15926 89
imp 15910 15927
imp 15928 89
imp 15929 89
imp 748 15930
imp 15931 89
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
all 15936
imp 15937 89
= 577 15802
imp 15939 89
all 15940
imp 15941 89
+ 15807 127
= 17 15943
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
imp 15942 15948
imp 15949 89
imp 15950 89
imp 15799 15951
imp 15952 89
imp 15953 89
imp 748 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 15962 1095
imp 15963 89
imp 15964 89
imp 15938 15965
imp 15966 89
imp 15967 89
imp 15901 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
all 15980
imp 15981 89
imp 15899 15982
imp 15983 89
imp 15895 15984
imp 15985 89
imp 15511 1474
imp 15487 15987
imp 15452 15988
imp 15986 15989
all 15990
all 15991
all 15992
all 15993
+ 15389 1
= 15995 527
imp 15996 89
all 15997
imp 15998 89
imp 15999 1007
= 1009 2363
imp 16001 89
all 16002
imp 16003 89
= 1014 2267
v n23
s 16006
= 169 16007
imp 16008 89
all 16009
imp 16010 89
imp 16011 772
all 16012
all 16013
s 15792
* 16015 5
s 16016
= 900 16017
imp 16018 89
all 16019
imp 16020 89
* 1 16017
+ 16022 379
= 17 16023
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
imp 16021 16028
imp 16029 89
imp 16030 89
imp 16014 16031
imp 16032 89
imp 16033 89
imp 748 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
imp 16042 1098
imp 16043 89
imp 16044 89
imp 16005 16045
imp 16046 89
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 16004 16059
imp 16060 89
imp 16000 16061
imp 16062 89
= 890 2109
imp 15619 1475
imp 16064 16065
imp 16063 16066
all 16067
all 16068
all 16069
all 16070
all 16071
spec 1484 937 3810
spec 16072 1001 16073
spec 15994 379 16074
spec 15889 127 16075
spec 15778 14855 16076
spec 15703 10960 16077
spec 15572 5 16078
mp 15440 16079 3810
= 15536 1
= 7552 193
refl 7221
law 16083
subst 16082 7130 705 3810 16084
+ 127 534
+ 51 16086
= 1 7552
= 7552 1
+ 16086 51
+ 379 705
+ 16091 51
= 16092 1
+ 127 15079
spec 8756 534 8762
+ 127 2702
+ 379 15110
= 16097 3246
refl 16096
law 16099
subst 16098 2702 15079 15109 16100
+ 16091 1
+ 379 5369
= 16102 16103
= 5157 8757
all 16105
spec 23 127 3810
spec 16106 534 16107
spec 16104 51 16108
subst 16093 16096 16094 16101 16109
subst 16093 16094 16087 16095 16110
s 16086
= 1 16092
+ 16086 0
s 16114
+ 16091 0
s 16116
= 16117 193
add0 16086
law 16119
refl 16115
law 16121
subst 16118 16114 16086 16120 16122
addS 16086 0
law 16124
subst 16093 16115 16112 16123 16125
refl 16090
law 16127
subst 16113 16090 16112 16126 16128
spec 15107 127 15108
subst 16082 7130 16086 16130 16084
subst 16089 16112 16090 16129 16131
subst 16089 16090 16087 16111 16132
subst 16088 7221 16087 16133 16084
+ 15079 127
+ 15081 379
= 16136 1
+ 51 7130
+ 51 3453
= 16139 231
refl 16138
law 16141
subst 16140 7130 16086 16130 16142
+ 15081 1
+ 51 5369
= 16144 16145
spec 5043 534 5044
spec 16146 127 16147
subst 16137 16138 16087 16143 16148
= 15536 8681
refl 15369
law 16151
subst 16150 1001 15079 15127 16152
subst 16081 16135 16087 16149 16153
subst 16081 16087 7221 16134 16154
subst 16081 7221 937 16085 16155
mp 15370 16080 16156
= 3443 1509
imp 16158 89
all 16159
imp 16160 89
+ 1514 527
= 17 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16161 16167
imp 16168 89
imp 16169 89
imp 1506 16170
imp 16171 89
imp 16172 89
imp 748 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
= 680 1064
imp 16182 89
all 16183
imp 16184 89
+ 1069 112
= 17 16186
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
imp 16185 16191
imp 16192 89
imp 16193 89
imp 1060 16194
imp 16195 89
imp 16196 89
imp 748 16197
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
* 1062 112
s 16206
+ 16207 1
= 16208 8235
imp 16209 89
all 16210
imp 16211 89
+ 8240 16206
= 17 16213
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
imp 16212 16218
imp 16219 89
imp 16220 89
imp 8233 16221
imp 16222 89
imp 16223 89
imp 748 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16205 16232
spec 884 705 3810
spec 16233 112 16234
mp 16181 16235 3810
mp 15368 16157 16236
* 1507 112
s 16238
+ 16239 1
= 16240 1691
imp 16241 89
all 16242
imp 16243 89
+ 1696 16238
= 17 16245
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
imp 16244 16250
imp 16251 89
imp 16252 89
imp 1688 16253
imp 16254 89
imp 16255 89
imp 748 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
imp 13975 16264
spec 884 534 3810
spec 16265 17 16266
mp 1827 16267 3810
mp 15341 16237 16268
mp 1311 16269 3810
subst 15314 14859 14855 16270 15310
subst 14857 14859 14851 15313 16271
* 901 1
= 14853 16273
= 7130 705
imp 8399 7538
imp 4797 13994
imp 16277 89
imp 16278 89
imp 8405 16279
imp 16280 89
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 8404 16293
imp 16294 89
imp 16276 16295
imp 16296 89
imp 14320 14027
imp 6488 14067
imp 16299 89
imp 16300 89
imp 14326 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 14325 16315
imp 16316 89
imp 16298 16317
imp 16318 89
= 3453 794
= 1002 1064
imp 16321 89
all 16322
imp 16323 89
+ 1069 534
= 17 16325
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
imp 16324 16330
imp 16331 89
imp 16332 89
imp 1060 16333
imp 16334 89
imp 16335 89
imp 748 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
* 253 534
= 16345 127
imp 14277 16346
imp 16181 16347
imp 16344 16348
imp 16320 16349
imp 16319 16350
imp 14362 15708
imp 14131 15745
imp 16353 89
imp 16354 89
imp 6614 16355
imp 16356 89
imp 16357 89
imp 14368 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 14367 16372
imp 16373 89
imp 16352 16374
imp 16375 89
= 7039 929
= 2090 1027
imp 16378 89
all 16379
imp 16380 89
+ 1032 705
= 17 16382
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
imp 16381 16387
imp 16388 89
imp 16389 89
imp 1023 16390
imp 16391 89
imp 16392 89
imp 748 16393
imp 16394 89
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
= 1090 379
imp 13815 16402
imp 1089 16403
imp 16401 16404
imp 16377 16405
imp 16376 16406
all 16407
imp 14404 15784
imp 14436 15857
imp 16410 89
imp 16411 89
imp 2294 16412
imp 16413 89
imp 16414 89
imp 14412 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 14410 16429
imp 16430 89
imp 16409 16431
imp 16432 89
= 7145 892
imp 13902 13915
imp 4252 16435
imp 2136 16436
imp 16434 16437
imp 16433 16438
all 16439
all 16440
= 14166 1061
imp 16442 89
all 16443
imp 16444 89
= 929 0
imp 16445 16446
+ 1061 1
= 16448 1024
imp 16449 89
all 16450
imp 16451 89
+ 1016 112
= 16453 2101
= 577 2269
imp 16455 89
all 16456
imp 16457 89
+ 2274 127
= 17 16459
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 16458 16464
imp 16465 89
imp 16466 89
imp 2265 16467
imp 16468 89
imp 16469 89
imp 748 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
* 59 1053
= 16479 17
imp 16480 89
imp 998 16481
imp 16482 89
imp 16483 89
imp 16478 16484
imp 16485 89
imp 16486 89
imp 14212 16487
imp 16488 89
imp 16489 89
imp 16454 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
imp 16452 16504
imp 16505 89
imp 16447 16506
imp 16507 89
imp 998 13987
imp 5399 16509
imp 4797 16510
imp 8405 16511
imp 16508 16512
all 16513
all 16514
all 16515
+ 2109 1
= 16517 1024
imp 16518 89
all 16519
imp 16520 89
imp 16521 1007
+ 1024 1
= 16523 1053
imp 16524 89
all 16525
imp 16526 89
+ 2101 112
= 16528 4763
= 169 15902
imp 16530 89
all 16531
imp 16532 89
imp 16533 772
all 16534
all 16535
* 2365 5
s 16537
= 900 16538
imp 16539 89
all 16540
imp 16541 89
* 1 16538
+ 16543 379
= 17 16544
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
imp 16542 16549
imp 16550 89
imp 16551 89
imp 16536 16552
imp 16553 89
imp 16554 89
imp 748 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
= 577 14187
imp 16564 89
all 16565
imp 16566 89
+ 14192 127
= 17 16568
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 16567 16573
imp 16574 89
imp 16575 89
imp 14184 16576
imp 16577 89
imp 16578 89
imp 748 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 1095
imp 16588 89
imp 16589 89
imp 16563 16590
imp 16591 89
imp 16592 89
imp 16529 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
imp 16527 16607
imp 16608 89
imp 16522 16609
imp 16610 89
imp 14058 1474
imp 6488 16612
imp 14326 16613
imp 16611 16614
all 16615
all 16616
all 16617
all 16618
+ 2363 1
= 16620 527
imp 16621 89
all 16622
imp 16623 89
imp 16624 1007
= 1009 1016
imp 16626 89
all 16627
imp 16628 89
= 1014 2266
= 169 16006
imp 16631 89
all 16632
imp 16633 89
imp 16634 772
all 16635
all 16636
* 15792 5
s 16638
= 900 16639
imp 16640 89
all 16641
imp 16642 89
* 1 16639
+ 16644 379
= 17 16645
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
imp 16643 16650
imp 16651 89
imp 16652 89
imp 16637 16653
imp 16654 89
imp 16655 89
imp 748 16656
imp 16657 89
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
all 16662
imp 16663 89
imp 16664 1098
imp 16665 89
imp 16666 89
imp 16630 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 16629 16681
imp 16682 89
imp 16625 16683
imp 16684 89
= 890 1053
imp 6614 1475
imp 16686 16687
imp 16685 16688
all 16689
all 16690
all 16691
all 16692
all 16693
spec 1484 705 3810
spec 16694 534 16695
spec 16619 527 16696
spec 16516 127 16697
spec 16441 112 16698
spec 16408 17 16699
spec 16351 5 16700
mp 16297 16701 3810
mp 16275 16702 3810
mp 16181 16703 3810
mp 1827 16704 3810
mp 1311 16705 3810
refl 14850
law 16707
subst 16274 14849 112 16706 16708
subst 14854 14855 14851 16272 16709
* 5 14941
* 17 14874
* 5 16712
+ 16711 16713
= 1 14853
* 15081 16711
+ 51 794
* 112 534
* 17 16718
* 16717 16719
= 16720 1
* 51 16711
* 705 16711
+ 16722 16723
* 51 16719
* 794 16719
+ 16725 16726
= 16727 1
+ 16711 16723
+ 16719 16726
+ 16719 1
= 16730 16731
= 16726 1
* 705 14941
* 5 16734
* 794 16718
* 17 16736
= 16737 70
= 16736 1
* 17 3121
* 112 11653
= 16741 253
* 794 1
* 1 794
= 16743 16744
spec 66 705 3810
spec 16745 527 16746
refl 16740
law 16748
subst 16742 3121 14874 16747 16749
* 14988 527
* 12487 1
* 112 16743
= 16752 16753
spec 14909 705 14910
spec 16754 527 16755
* 14995 527
* 794 112
* 16758 534
= 16759 12175
spec 16745 17 16746
refl 16757
law 16762
subst 16760 14995 14988 16761 16763
= 1 16759
* 16758 1
* 794 253
= 16766 16767
* 929 5
* 16769 1
* 929 59
= 16770 16771
all 16772
spec 86 705 3810
spec 16773 17 16774
spec 16768 527 16775
subst 16765 16757 16734 16776 16763
subst 16739 16757 16751 16764 16777
subst 16739 16751 16740 16756 16778
subst 16739 16740 16712 16750 16779
refl 16735
law 16781
subst 16738 16734 16712 16780 16782
* 3002 14941
* 17 794
* 16785 1
* 17 16743
= 16786 16787
spec 14948 705 14949
spec 16788 14941 16789
* 9288 14941
* 794 17
* 16792 16718
* 1 16718
= 16793 16794
spec 16745 5 16746
refl 16791
law 16797
subst 16795 9288 3002 16796 16798
= 1 16793
* 16792 1
* 794 70
= 16801 16802
spec 16773 5 16774
spec 16803 14941 16804
subst 16800 16791 16723 16805 16798
subst 16733 16791 16784 16799 16806
subst 16733 16784 16735 16790 16807
subst 16733 16735 16713 16783 16808
refl 16729
law 16810
subst 16732 16723 16713 16809 16811
+ 1 16726
= 16727 16813
spec 56 16711 3810
refl 16724
law 16816
subst 16814 16722 16711 16815 16817
subst 16728 16729 16714 16812 16818
* 16717 1
+ 55 16743
= 16820 16821
spec 4381 705 4382
spec 16822 16711 16823
subst 16721 16724 16714 16819 16824
* 15081 14849
* 16717 14852
= 16827 16820
= 14852 1
* 5707 527
spec 15189 527 15190
= 14852 12175
refl 14849
law 16833
subst 16832 69 5707 5713 16834
subst 16829 16830 16711 16831 16835
refl 16826
law 16837
subst 16828 14849 16711 16836 16838
* 1 14852
= 14853 16840
= 901 1
+ 1 794
= 8501 16843
spec 15 705 3810
spec 16844 51 16845
= 1 2749
= 2749 1
+ 794 0
s 16849
= 16850 193
add0 705
law 16852
refl 15114
law 16854
subst 16851 12015 705 16853 16855
addS 705 0
law 16857
subst 16848 15114 937 16856 16858
refl 15110
law 16860
subst 16847 15110 937 16859 16861
subst 16842 15110 15081 16846 16862
subst 16841 937 15081 16863 16708
subst 14854 16826 16716 16839 16864
subst 14854 16716 16714 16825 16865
subst 16715 14850 16714 16866 16708
* 14875 5707
* 534 794
+ 534 16869
* 16870 5719
= 16871 1
* 527 5707
* 14874 5707
+ 16873 16874
* 534 5719
* 16869 5719
+ 16876 16877
= 16878 1
+ 16711 16874
+ 16719 16877
= 16881 16731
= 16877 1
* 5 14988
* 527 16884
* 17 12487
* 534 16886
= 16887 1
* 527 14988
* 5 16889
* 534 12487
* 17 16891
= 16892 70
= 16891 1
* 14941 705
* 16718 1
* 112 15062
= 16896 16897
spec 14909 527 14910
spec 16898 705 16899
* 8632 705
* 12554 794
= 16902 16744
= 15062 12175
spec 66 527 3810
spec 16904 17 16905
refl 16901
law 16907
subst 16903 8632 14941 16906 16908
= 1 16902
* 12554 1
* 534 253
= 16911 16912
* 9288 1
* 705 59
= 16914 16915
all 16916
spec 86 527 3810
spec 16917 17 16918
spec 16913 705 16919
subst 16910 16901 16889 16920 16908
subst 16894 16901 16895 16909 16921
subst 16894 16895 16712 16900 16922
refl 16890
law 16924
subst 16893 16889 16712 16923 16925
* 2958 14988
* 14892 1
* 17 15062
= 16928 16929
spec 14948 527 14949
spec 16930 14988 16931
* 9234 14988
* 14976 12487
* 1 12487
= 16934 16935
spec 16904 5 16905
refl 16933
law 16938
subst 16936 9234 2958 16937 16939
= 1 16934
* 14976 1
* 534 70
= 16942 16943
spec 16917 5 16918
spec 16944 14988 16945
subst 16941 16933 16885 16946 16939
subst 16888 16933 16927 16940 16947
subst 16888 16927 16890 16932 16948
subst 16888 16890 16713 16926 16949
* 705 5707
* 527 16951
* 794 5719
* 534 16953
= 16954 15062
= 16953 1
* 5 14995
* 17 16758
= 16958 70
refl 16957
law 16960
subst 16959 14995 14988 16761 16961
* 3002 17
spec 16788 17 16789
* 9288 17
* 16792 112
= 16966 3032
refl 16965
law 16968
subst 16967 9288 3002 16796 16969
= 1 16966
spec 16803 17 16804
subst 16971 16965 16951 16972 16969
subst 16956 16965 16963 16970 16973
subst 16956 16963 16957 16964 16974
subst 16956 16957 16884 16962 16975
refl 16952
law 16977
subst 16955 16951 16884 16976 16978
* 16869 1
* 534 16743
= 16980 16981
spec 16917 705 16918
spec 16982 5707 16983
subst 16883 16952 16885 16979 16984
subst 16883 16885 16713 16950 16985
refl 16880
law 16987
subst 16882 16874 16713 16986 16988
+ 1 16877
= 16878 16990
= 16876 1
* 5 8632
* 17 12554
= 16994 70
refl 16993
law 16996
subst 16995 8632 14941 16906 16997
* 2958 17
spec 16930 17 16931
* 9234 17
* 14976 112
= 17002 3032
refl 17001
law 17004
subst 17003 9234 2958 16937 17005
= 1 17002
spec 16944 17 16945
subst 17007 17001 16873 17008 17005
subst 16992 17001 16999 17006 17009
subst 16992 16999 16993 17000 17010
subst 16992 16993 16711 16998 17011
refl 16875
law 17013
subst 16991 16873 16711 17012 17014
subst 16879 16880 16714 16989 17015
* 16870 1
+ 15062 16980
= 17017 17018
* 5211 1
+ 14980 59
= 17020 17021
all 17022
spec 80 527 3810
spec 17023 14874 17024
spec 17019 5707 17025
subst 16872 16875 16714 17016 17026
* 14875 69
* 16870 363
= 17029 17017
refl 17028
law 17031
subst 17030 69 5707 5713 17032
= 14847 15076
= 14828 1
* 15081 527
* 16717 534
= 17037 1
+ 2198 3121
* 51 534
+ 17040 11653
= 17041 1
+ 527 3121
+ 534 11653
= 17044 4222
refl 17043
law 17046
subst 17045 3121 14874 16747 17047
+ 1 11653
= 17041 17049
spec 56 527 3810
refl 17039
law 17052
subst 17050 2198 527 17051 17053
subst 17042 17043 14875 17048 17054
spec 16822 527 16823
subst 17038 17039 14875 17055 17056
= 14828 12175
refl 2443
law 17059
subst 17058 937 15081 16863 17060
subst 17035 17036 14875 17057 17061
* 2443 69
refl 17063
law 17064
subst 17034 2443 14875 17062 17065
subst 14848 17028 16868 17033 17066
subst 14848 16868 16714 17027 17067
subst 14848 16714 14850 16867 17068
subst 14848 14850 14851 16710 17069
subst 14846 69 193 3810 17070
mp 14827 14843 17071
mp 14824 3810 17072
intro 17073
gen 17074
mp 14794 14822 17075
intro 17076
dne 17077
mp 14791 3810 17078
intro 17079
gen 17080
mp 14788 14789 17081
intro 17082
dne 17083
mp 14786 3810 17084
intro 17085
gen 17086
mp 14782 14783 17087
intro 17088
dne 17089
mp 14784 3810 17090
intro 17091
gen 17092
mp 14782 14783 17093
intro 17094
dne 17095
mp 14780 3810 17096
intro 17097
gen 17098
mp 1800 14779 17099
intro 17100
dne 17101
mp 2679 3810 17102
intro 17103
= 586 3255
imp 6906 191
imp 1491 17106
spec 5535 17 5536
spec 17107 5 17108
mp 1796 17109 3810
mp 1875 17110 3810
subst 3298 5 0 17111 9714
* 576 0
= 17113 5146
imp 14592 191
imp 1679 17115
= 10150 17
imp 17117 89
all 17118
imp 17119 89
imp 17120 191
= 25 844
imp 17122 89
all 17123
imp 17124 89
= 890 901
imp 10184 1766
imp 17127 89
imp 17128 89
imp 17126 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 17125 17143
imp 17144 89
imp 17121 17145
imp 17146 89
imp 17147 191
imp 17120 17148
all 17149
spec 1791 298 3810
spec 17150 168 17151
spec 17116 1 17152
= 1675 6
imp 17154 89
all 17155
imp 17156 89
imp 4478 17157
spec 175 298 3810
spec 17158 17 17159
mp 1796 17160 3810
mp 2008 17153 17161
mp 2676 17162 3810
subst 9719 1 0 17163 9721
= 17113 1
* 0 168
= 1 10664
= 10664 1
* 0 5015
spec 49 5015 3810
= 10664 48
refl 17166
law 17172
subst 17171 168 5015 5074 17173
subst 17168 17169 0 17170 17174
subst 17167 17166 0 17175 17173
* 5017 0
mul0 5017
law 17178
* 1 0
= 17113 17180
* 298 0
refl 17182
law 17183
subst 17181 298 5017 9965 17184
subst 17165 17177 0 17179 17185
subst 17165 0 17166 17176 17186
subst 17114 0 1 17164 17187
subst 17105 0 5 17112 17188
mp 2679 3810 17189
intro 17190
mp 14777 17104 17191
intro 17192
dne 17193
intro 17194
intro 17195
gen 17196
gen 17197
gen 17198
gen 17199
mp 2685 14776 17200
intro 17201
= 680 10213
imp 17203 89
all 17204
imp 17205 89
= 10214 112
imp 17207 89
all 17208
imp 17209 89
imp 17210 191
= 113 1001
imp 17212 89
all 17213
imp 17214 89
= 1802 1542
imp 10248 1879
imp 17217 89
imp 17218 89
imp 17216 17219
imp 17220 89
imp 17221 89
all 17222
imp 17223 89
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 17215 17233
imp 17234 89
imp 17211 17235
imp 17236 89
imp 17237 2175
imp 484 17238
imp 17206 17239
all 17240
all 17241
all 17242
s 855
* 17244 5
s 17245
= 680 17246
imp 17247 89
all 17248
imp 17249 89
* 1 17246
+ 17251 112
= 17 17252
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
imp 17250 17257
imp 17258 89
imp 17259 89
imp 17243 17260
imp 17261 89
imp 17262 89
imp 2085 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
all 17269
imp 17270 89
imp 848 2637
all 17272
all 17273
imp 17274 1388
imp 17275 89
imp 17276 89
imp 748 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17271 17285
all 17286
imp 2653 17287
all 17288
= 680 51
imp 17290 89
all 17291
imp 17292 89
imp 508 191
imp 10366 89
all 17295
imp 17296 89
= 1802 0
= 900 735
imp 17299 89
all 17300
imp 17301 89
+ 740 379
= 17 17303
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
imp 17302 17308
imp 17309 89
imp 17310 89
imp 775 17311
imp 17312 89
imp 17313 89
imp 748 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 1879
imp 17323 89
imp 17324 89
imp 17298 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
imp 17297 17339
imp 17340 89
imp 17294 17341
imp 17342 89
imp 17343 2175
imp 484 17344
imp 17293 17345
all 17346
all 17347
all 17348
s 4293
= 680 17350
imp 17351 89
all 17352
imp 17353 89
* 1 17350
+ 17355 112
= 17 17356
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
imp 17354 17361
imp 17362 89
imp 17363 89
imp 17349 17364
imp 17365 89
imp 17366 89
imp 2085 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 752 2637
all 17376
all 17377
imp 17378 1361
imp 17379 89
imp 17380 89
imp 748 17381
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 17375 17389
all 17390
ind 2653
imp 17378 1186
imp 17393 89
imp 17394 89
imp 748 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 17378 17311
imp 17404 89
imp 17405 89
imp 748 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
= 733 17350
imp 17415 89
all 17416
imp 17417 89
+ 17355 51
= 17 17419
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
imp 17418 17424
imp 17425 89
s 3424
= 577 17427
imp 17428 89
all 17429
imp 17430 89
* 1 17427
+ 17432 127
= 112 17433
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
imp 17431 17438
imp 17439 89
= 7 17427
imp 17441 89
all 17442
imp 17443 89
+ 17432 5
= 112 17445
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
imp 17444 17450
imp 17451 89
imp 17452 9204
imp 17440 17453
s 3401
= 169 17455
imp 17456 89
all 17457
imp 17458 89
* 1 17455
+ 17460 17
= 127 17461
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
imp 17459 17466
imp 17467 89
= 7 17455
imp 17469 89
all 17470
imp 17471 89
+ 17460 5
= 127 17473
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
imp 17472 17478
imp 17479 89
imp 17480 104
imp 17468 17481
all 17482
spec 643 51 13181
spec 17483 17 17484
spec 17454 51 17485
mp 17363 17486 3810
+ 0 51
spec 3 51 3810
= 231 0
imp 17490 89
all 17491
imp 17492 89
imp 17493 1136
= 2 0
imp 17495 89
all 17496
imp 17497 89
= 1138 0
imp 17322 1206
imp 17500 89
imp 17501 89
imp 17499 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 17498 17516
imp 17517 89
imp 17494 17518
imp 17519 89
= 231 51
imp 17521 89
all 17522
imp 17523 89
= 231 12746
imp 17525 89
all 17526
imp 17527 89
+ 12751 0
= 112 17529
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
imp 17528 17534
imp 17535 89
imp 17493 191
imp 1197 1649
imp 17538 89
imp 17539 89
imp 17322 17540
imp 17541 89
imp 17542 89
imp 17499 17543
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
all 17555
imp 17556 89
imp 17498 17557
imp 17558 89
imp 17537 17559
imp 17560 89
+ 0 5
s 17562
+ 17563 1
= 17564 17427
imp 17565 89
all 17566
imp 17567 89
+ 17432 17562
= 112 17569
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
imp 17568 17574
imp 17575 89
imp 17561 17576
imp 17536 17577
imp 17524 17578
= 2159 17455
imp 17580 89
all 17581
imp 17582 89
+ 17460 18
= 127 17584
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
imp 17583 17589
imp 17590 89
imp 17561 17591
imp 13145 17592
imp 17524 17593
all 17594
spec 17348 0 3810
spec 17595 0 17596
spec 17579 51 17597
spec 92 51 3810
mp 17524 17598 17599
mp 2085 17600 3810
spec 1227 0 3810
mp 17520 17601 17602
subst 17452 17488 51 17489 17603
mp 17426 17487 17604
subst 3279 17 51 17605 4449
spec 1258 732 3810
subst 17389 51 17 17606 17607
intro 17608
mp 17363 3810 3810
intro 17610
intro 17611
mp 17365 3810 17612
intro 17613
dne 17614
mp 17363 17609 17615
intro 17616
mp 17349 3810 3810
intro 17618
intro 17619
mp 17365 3810 17620
intro 17621
dne 17622
mp 17349 17617 17623
intro 17624
mp 17366 3810 3810
intro 17626
intro 17627
mp 17368 3810 17628
intro 17629
dne 17630
mp 17366 17625 17631
intro 17632
mp 2085 3810 3810
intro 17634
intro 17635
mp 17368 3810 17636
intro 17637
dne 17638
mp 2085 17633 17639
intro 17640
mp 17369 17641 3810
mp 17414 3810 17642
intro 17643
gen 17644
mp 17371 3810 17645
intro 17646
dne 17647
mp 17403 3810 17648
intro 17649
gen 17650
mp 17374 3810 17651
intro 17652
dne 17653
intro 17654
gen 17655
mp 17391 17392 17656
imp 11231 2637
all 17658
all 17659
= 577 11236
imp 17661 89
all 17662
imp 17663 89
+ 11241 127
= 17 17665
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
imp 17664 17670
imp 17671 89
imp 17672 89
imp 17660 17673
imp 17674 89
imp 17675 89
imp 748 17676
imp 17677 89
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
= 169 937
imp 17685 89
all 17686
imp 17687 89
imp 17688 2637
all 17689
all 17690
* 10149 5
s 17692
= 900 17693
imp 17694 89
all 17695
imp 17696 89
* 1 17693
+ 17698 379
= 17 17699
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
imp 17697 17704
imp 17705 89
imp 17706 89
imp 17691 17707
imp 17708 89
imp 17709 89
imp 748 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
all 17716
imp 17717 89
= 680 1618
imp 17719 89
all 17720
imp 17721 89
= 6441 112
imp 17723 89
all 17724
imp 17725 89
imp 17726 191
= 113 929
imp 17728 89
all 17729
imp 17730 89
= 1802 1024
imp 6488 1879
imp 17733 89
imp 17734 89
imp 17732 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
all 17747
imp 17748 89
imp 17731 17749
imp 17750 89
imp 17727 17751
imp 17752 89
imp 17753 2175
imp 484 17754
imp 17722 17755
all 17756
all 17757
all 17758
s 10213
* 17760 5
s 17761
= 680 17762
imp 17763 89
all 17764
imp 17765 89
* 1 17762
+ 17767 112
= 17 17768
imp 17769 89
all 17770
imp 17771 89
imp 17772 89
imp 17766 17773
imp 17774 89
imp 17775 89
imp 17759 17776
imp 17777 89
imp 17778 89
imp 2085 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
all 17788
= 6568 112
imp 17790 89
all 17791
imp 17792 89
imp 17793 191
= 113 892
imp 17795 89
all 17796
imp 17797 89
= 1802 1053
imp 6614 1879
imp 17800 89
imp 17801 89
imp 17799 17802
imp 17803 89
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
imp 17798 17816
imp 17817 89
imp 17794 17818
imp 17819 89
imp 17820 2175
imp 484 17821
imp 2089 17822
all 17823
all 17824
all 17825
imp 17826 832
imp 17827 89
imp 17828 89
imp 2085 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
spec 2196 112 3810
spec 17840 2160 17841
imp 12819 2637
all 17843
all 17844
* 10213 5
s 17846
= 3443 17847
imp 17848 89
all 17849
imp 17850 89
* 1 17847
+ 17852 527
= 17 17853
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
imp 17851 17858
imp 17859 89
imp 17860 89
imp 17845 17861
imp 17862 89
imp 17863 89
imp 748 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
= 169 1542
imp 17873 89
all 17874
imp 17875 89
imp 17876 2637
all 17877
all 17878
* 2458 5
s 17880
= 1002 17881
imp 17882 89
all 17883
imp 17884 89
* 1 17881
+ 17886 534
= 17 17887
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
imp 17885 17892
imp 17893 89
imp 17894 89
imp 17879 17895
imp 17896 89
imp 17897 89
imp 748 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
all 17904
imp 17905 89
imp 1948 2637
all 17907
all 17908
= 2090 1954
imp 17910 89
all 17911
imp 17912 89
+ 1959 705
= 17 17914
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
imp 17913 17919
imp 17920 89
imp 17921 89
imp 17909 17922
imp 17923 89
imp 17924 89
imp 748 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
all 17931
imp 17932 89
* 2458 17
s 17934
= 7 17935
imp 17936 89
all 17937
imp 17938 89
* 1 17935
+ 17940 5
= 112 17941
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
imp 17939 17946
imp 17947 89
imp 17948 89
all 17949
spec 348 844 12689
imp 1614 2637
all 17952
all 17953
= 4752 1620
imp 17955 89
all 17956
imp 17957 89
+ 1625 794
= 17 17959
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
imp 17958 17964
imp 17965 89
imp 17966 89
imp 17954 17967
imp 17968 89
imp 17969 89
imp 748 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
imp 1685 2637
all 17979
all 17980
= 680 1691
imp 17982 89
all 17983
imp 17984 89
+ 1696 112
= 17 17986
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
imp 17985 17991
imp 17992 89
imp 17993 89
imp 17981 17994
imp 17995 89
imp 17996 89
imp 748 17997
imp 17998 89
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
* 1 732
= 1 534
= 9983 1
+ 1 4396
+ 5 5868
= 18010 1
+ 1 1
= 1 2622
= 2622 1
* 1 4323
* 5 4323
= 18016 1
+ 52 52
+ 10550 10550
= 18019 1
+ 1 52
+ 5 10550
= 18022 8
refl 18021
law 18024
subst 18023 52 1 14548 18025
+ 1 10550
= 18019 18027
refl 18018
law 18029
subst 18028 52 1 14548 18030
subst 18020 18021 18012 18026 18031
spec 14554 51 14556
subst 18017 18018 18012 18032 18033
= 2622 59
refl 18006
law 18036
subst 18035 732 4323 4342 18037
subst 18014 18015 18012 18034 18038
subst 18013 18006 18012 18039 18037
= 18010 8
refl 18009
law 18042
subst 18041 4396 1 11030 18043
subst 18011 18012 18006 18040 18044
= 8 18010
+ 5869 1
s 2458
* 18048 17
s 18049
= 18047 18050
imp 18051 89
all 18052
imp 18053 89
* 1 18050
+ 18055 5868
= 112 18056
imp 18057 89
all 18058
imp 18059 89
imp 18060 89
imp 18054 18061
imp 18062 89
= 577 18050
imp 18064 89
all 18065
imp 18066 89
+ 18055 127
= 112 18068
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
imp 18067 18073
imp 18074 89
s 1952
* 18076 112
s 18077
= 900 18078
imp 18079 89
all 18080
imp 18081 89
* 1 18078
+ 18083 379
= 127 18084
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
imp 18082 18089
imp 18090 89
= 7 18078
imp 18092 89
all 18093
imp 18094 89
+ 18083 5
= 127 18096
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
imp 18095 18101
imp 18102 89
imp 18103 5705
imp 18091 18104
s 1618
* 18106 127
s 18107
= 169 18108
imp 18109 89
all 18110
imp 18111 89
* 1 18108
+ 18113 17
= 379 18114
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
imp 18112 18119
imp 18120 89
= 7 18108
imp 18122 89
all 18123
imp 18124 89
+ 18113 5
= 379 18126
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
imp 18125 18131
imp 18132 89
imp 18133 104
imp 18121 18134
all 18135
spec 12976 10213 12997
spec 18136 112 18137
spec 18105 4396 18138
mp 18075 18139 3810
= 2090 937
imp 18141 89
all 18142
imp 18143 89
imp 18144 1260
= 2090 705
imp 18146 89
all 18147
imp 18148 89
= 8439 892
imp 8475 1317
imp 18151 89
imp 18152 89
imp 2136 18153
imp 18154 89
imp 18155 89
imp 18150 18156
imp 18157 89
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
imp 18149 18170
imp 18171 89
imp 18145 18172
imp 18173 89
= 10278 2458
imp 18175 89
all 18176
imp 18177 89
= 15371 1952
imp 18179 89
all 18180
imp 18181 89
* 1952 112
s 18183
= 169 18184
imp 18185 89
all 18186
imp 18187 89
* 1 18184
+ 18189 17
= 127 18190
imp 18191 89
all 18192
imp 18193 89
imp 18194 89
imp 18188 18195
imp 18196 89
= 4752 901
imp 18198 89
all 18199
imp 18200 89
imp 18201 191
= 4752 794
imp 18203 89
all 18204
imp 18205 89
= 15451 1061
imp 15511 1649
imp 18208 89
imp 18209 89
imp 4797 18210
imp 18211 89
imp 18212 89
imp 18207 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
imp 18206 18227
imp 18228 89
imp 18202 18229
imp 18230 89
= 2159 18078
imp 18232 89
all 18233
imp 18234 89
+ 18083 18
= 127 18236
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
imp 18235 18241
imp 18242 89
imp 18231 18243
imp 18197 18244
imp 18182 18245
= 15441 1618
imp 18247 89
all 18248
imp 18249 89
* 1618 127
s 18251
= 169 18252
imp 18253 89
all 18254
imp 18255 89
* 1 18252
+ 18257 17
= 379 18258
imp 18259 89
all 18260
imp 18261 89
imp 18262 89
imp 18256 18263
imp 18264 89
= 6441 1542
imp 18266 89
all 18267
imp 18268 89
imp 18269 191
= 6441 929
imp 18271 89
all 18272
imp 18273 89
= 15583 1024
imp 15643 1649
imp 18276 89
imp 18277 89
imp 6488 18278
imp 18279 89
imp 18280 89
imp 18275 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 18274 18295
imp 18296 89
imp 18270 18297
imp 18298 89
= 2159 18108
imp 18300 89
all 18301
imp 18302 89
+ 18113 18
= 379 18304
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 18303 18309
imp 18310 89
imp 18299 18311
imp 18265 18312
imp 18250 18313
all 18314
= 680 1689
imp 18316 89
all 18317
imp 18318 89
= 2159 12800
imp 18320 89
all 18321
imp 18322 89
+ 12805 18
= 527 18324
imp 18325 89
all 18326
imp 18327 89
imp 18328 89
imp 18323 18329
imp 18330 89
imp 17820 18331
imp 12972 18332
imp 18319 18333
all 18334
all 18335
spec 18336 1001 3810
spec 18315 1 18337
spec 18246 0 18338
spec 92 10213 3810
mp 18178 18339 18340
mp 17948 18341 3810
= 4752 5
imp 18343 89
all 18344
imp 18345 89
imp 18346 1260
= 8 794
imp 18348 89
all 18349
imp 18350 89
= 1262 1061
imp 4797 1320
imp 18353 89
imp 18354 89
imp 18352 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 18351 18369
imp 18370 89
imp 18347 18371
imp 18372 89
imp 18346 18373
spec 1343 534 3810
spec 18374 1001 18375
spec 92 1001 3810
mp 18144 18376 18377
mp 18174 18342 18378
mp 18063 18140 18379
refl 112
law 18381
subst 8965 112 4396 18380 18382
subst 18046 4396 112 18383 18043
subst 18008 18009 18006 18045 18384
* 18048 379
s 18386
= 1002 18387
imp 18388 89
all 18389
imp 18390 89
* 1 18387
+ 18392 534
= 527 18393
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
imp 18391 18398
imp 18399 89
* 298 705
s 18401
= 169 18402
imp 18403 89
all 18404
imp 18405 89
* 1 18402
+ 18407 17
= 794 18408
imp 18409 89
all 18410
imp 18411 89
imp 18412 89
imp 18406 18413
imp 18414 89
= 15573 112
imp 18416 89
all 18417
imp 18418 89
imp 18419 191
= 113 1507
imp 18421 89
all 18422
imp 18423 89
= 1802 2109
imp 15619 1879
imp 18426 89
imp 18427 89
imp 18425 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
imp 18424 18442
imp 18443 89
imp 18420 18444
imp 18445 89
* 2160 705
s 18447
= 2159 18448
imp 18449 89
all 18450
imp 18451 89
* 1 18448
+ 18453 18
= 794 18454
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
imp 18452 18459
imp 18460 89
imp 18446 18461
imp 18415 18462
imp 18319 18463
all 18464
all 18465
all 18466
all 18336
* 51 379
s 18469
= 231 18470
imp 18471 89
all 18472
imp 18473 89
* 1 18470
+ 18475 0
= 527 18476
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
imp 18474 18481
imp 18482 89
= 231 13132
imp 18484 89
all 18485
imp 18486 89
+ 13137 0
= 127 18488
imp 18489 89
all 18490
imp 18491 89
imp 18492 89
imp 18487 18493
imp 18494 89
= 680 2352
imp 18496 89
all 18497
imp 18498 89
* 298 527
s 18500
= 169 18501
imp 18502 89
all 18503
imp 18504 89
* 1 18501
+ 18506 17
= 534 18507
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
imp 18505 18512
imp 18513 89
* 2160 527
s 18515
= 2159 18516
imp 18517 89
all 18518
imp 18519 89
* 1 18516
+ 18521 18
= 534 18522
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
imp 18520 18527
imp 18528 89
imp 2315 18529
imp 18514 18530
imp 18499 18531
all 18532
all 18533
all 18534
imp 2421 2330
imp 2246 18536
imp 18499 18537
all 18538
all 18539
all 18540
* 18076 527
s 18542
= 7 18543
imp 18544 89
all 18545
imp 18546 89
* 1 18543
+ 18548 5
= 534 18549
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
imp 18547 18554
imp 18555 89
= 1 9983
imp 18556 18557
imp 18091 18558
imp 18197 18559
imp 18541 18560
imp 18535 18561
imp 2212 18562
imp 18495 18563
s 17040
= 231 18565
imp 18566 89
all 18567
imp 18568 89
* 1 18565
+ 18570 0
= 705 18571
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
imp 18569 18576
imp 18577 89
= 680 8333
imp 18579 89
all 18580
imp 18581 89
= 14166 112
imp 18583 89
all 18584
imp 18585 89
imp 18586 191
= 113 1024
imp 18588 89
all 18589
imp 18590 89
= 1802 2101
imp 14212 1879
imp 18593 89
imp 18594 89
imp 18592 18595
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
imp 18606 89
all 18607
imp 18608 89
imp 18591 18609
imp 18610 89
imp 18587 18611
imp 18612 89
imp 18613 2436
imp 2351 18614
imp 18582 18615
all 18616
all 18617
all 18618
* 298 929
s 18620
= 169 18621
imp 18622 89
all 18623
imp 18624 89
* 1 18621
+ 18626 17
= 892 18627
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
imp 18625 18632
imp 18633 89
= 15779 112
imp 18635 89
all 18636
imp 18637 89
imp 18638 191
= 113 1025
imp 18640 89
all 18641
imp 18642 89
= 1802 6461
imp 15827 1879
imp 18645 89
imp 18646 89
imp 18644 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
imp 18652 89
all 18653
imp 18654 89
imp 18655 89
all 18656
imp 18657 89
imp 18658 89
all 18659
imp 18660 89
imp 18643 18661
imp 18662 89
imp 18639 18663
imp 18664 89
* 2160 929
s 18666
= 2159 18667
imp 18668 89
all 18669
imp 18670 89
* 1 18667
+ 18672 18
= 892 18673
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
imp 18671 18678
imp 18679 89
imp 18665 18680
imp 18634 18681
imp 18582 18682
all 18683
all 18684
all 18685
= 680 18252
imp 18687 89
all 18688
imp 18689 89
+ 18257 112
= 379 18691
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 18690 18696
imp 18697 89
* 18106 534
s 18699
= 7 18700
imp 18701 89
all 18702
imp 18703 89
* 1 18700
+ 18705 5
= 705 18706
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
imp 18704 18711
imp 18712 89
imp 18713 2489
imp 18121 18714
imp 18698 18715
imp 18686 18716
imp 18619 18717
imp 18578 18718
imp 2227 18719
all 18720
* 51 705
s 18722
= 231 18723
imp 18724 89
all 18725
imp 18726 89
* 1 18723
+ 18728 0
= 794 18729
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
imp 18727 18734
imp 18735 89
= 680 8448
imp 18737 89
all 18738
imp 18739 89
= 16517 112
imp 18741 89
all 18742
imp 18743 89
imp 18744 191
= 113 1053
imp 18746 89
all 18747
imp 18748 89
= 1802 4763
imp 16563 1879
imp 18751 89
imp 18752 89
imp 18750 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
all 18765
imp 18766 89
imp 18749 18767
imp 18768 89
imp 18745 18769
imp 18770 89
imp 18771 18461
imp 18415 18772
imp 18740 18773
all 18774
all 18775
all 18776
* 298 892
s 18778
= 169 18779
imp 18780 89
all 18781
imp 18782 89
* 1 18779
+ 18784 17
= 1061 18785
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
imp 18783 18790
imp 18791 89
= 15890 112
imp 18793 89
all 18794
imp 18795 89
imp 18796 191
= 113 2109
imp 18798 89
all 18799
imp 18800 89
= 1802 6587
imp 15938 1879
imp 18803 89
imp 18804 89
imp 18802 18805
imp 18806 89
imp 18807 89
all 18808
imp 18809 89
imp 18810 89
all 18811
imp 18812 89
imp 18813 89
all 18814
imp 18815 89
imp 18816 89
all 18817
imp 18818 89
imp 18801 18819
imp 18820 89
imp 18797 18821
imp 18822 89
* 2160 892
s 18824
= 2159 18825
imp 18826 89
all 18827
imp 18828 89
* 1 18825
+ 18830 18
= 1061 18831
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
imp 18829 18836
imp 18837 89
imp 18823 18838
imp 18792 18839
imp 18740 18840
all 18841
all 18842
all 18843
* 1689 379
s 18845
= 680 18846
imp 18847 89
all 18848
imp 18849 89
* 1 18846
+ 18851 112
= 527 18852
imp 18853 89
all 18854
imp 18855 89
imp 18856 89
imp 18850 18857
imp 18858 89
s 1689
* 18860 379
s 18861
= 169 18862
imp 18863 89
all 18864
imp 18865 89
* 1 18862
+ 18867 17
= 527 18868
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
imp 18866 18873
imp 18874 89
* 18860 705
s 18876
= 7 18877
imp 18878 89
all 18879
imp 18880 89
* 1 18877
+ 18882 5
= 794 18883
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
imp 18881 18888
imp 18889 89
imp 18890 2489
imp 18875 18891
imp 18859 18892
imp 18844 18893
imp 18777 18894
imp 18736 18895
imp 18483 18896
all 18897
all 18898
= 929 2220
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
imp 2218 18904
imp 18905 89
= 680 15389
imp 18907 89
all 18908
imp 18909 89
= 16620 112
imp 18911 89
all 18912
imp 18913 89
imp 18914 191
= 113 1016
imp 18916 89
all 18917
imp 18918 89
= 1802 2266
imp 16664 1879
imp 18921 89
imp 18922 89
imp 18920 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
imp 18919 18937
imp 18938 89
imp 18915 18939
imp 18940 89
imp 18941 2330
imp 2246 18942
imp 18910 18943
all 18944
all 18945
all 18946
= 1024 2344
imp 18948 89
all 18949
imp 18950 89
imp 18951 89
imp 2342 18952
imp 18953 89
= 15995 112
imp 18955 89
all 18956
imp 18957 89
imp 18958 191
= 113 2363
imp 18960 89
all 18961
imp 18962 89
= 1802 2267
imp 16042 1879
imp 18965 89
imp 18966 89
imp 18964 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
all 18979
imp 18980 89
imp 18963 18981
imp 18982 89
imp 18959 18983
imp 18984 89
= 1024 2429
imp 18986 89
all 18987
imp 18988 89
imp 18989 89
imp 2427 18990
imp 18991 89
imp 18985 18992
imp 18954 18993
imp 18910 18994
all 18995
all 18996
all 18997
* 2352 527
s 18999
= 680 19000
imp 19001 89
all 19002
imp 19003 89
* 1 19000
+ 19005 112
= 534 19006
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
imp 19004 19011
imp 19012 89
s 2352
* 19014 527
s 19015
= 169 19016
imp 19017 89
all 19018
imp 19019 89
* 1 19016
+ 19021 17
= 534 19022
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 19020 19027
imp 19028 89
* 19014 127
s 19030
= 7 19031
imp 19032 89
all 19033
imp 19034 89
* 1 19031
+ 19036 5
= 929 19037
imp 19038 89
all 19039
imp 19040 89
imp 19041 89
imp 19035 19042
imp 19043 89
imp 19044 2489
imp 19029 19045
imp 19013 19046
imp 18998 19047
imp 18947 19048
imp 18906 19049
imp 2212 19050
all 19051
all 19052
all 19053
= 680 15460
imp 19055 89
all 19056
imp 19057 89
+ 6461 1
= 19059 112
imp 19060 89
all 19061
imp 19062 89
imp 19063 191
= 113 2101
imp 19065 89
all 19066
imp 19067 89
= 1802 6579
v n24
= 169 19070
imp 19071 89
all 19072
imp 19073 89
imp 19074 772
all 19075
all 19076
* 15903 5
s 19078
= 900 19079
imp 19080 89
all 19081
imp 19082 89
* 1 19079
+ 19084 379
= 17 19085
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
imp 19083 19090
imp 19091 89
imp 19092 89
imp 19077 19093
imp 19094 89
imp 19095 89
imp 748 19096
imp 19097 89
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 19104 1879
imp 19105 89
imp 19106 89
imp 19069 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
imp 19068 19121
imp 19122 89
imp 19064 19123
imp 19124 89
imp 19125 18680
imp 18634 19126
imp 19058 19127
all 19128
all 19129
all 19130
+ 15460 1
= 19132 112
imp 19133 89
all 19134
imp 19135 89
imp 19136 191
= 113 6461
imp 19138 89
all 19139
imp 19140 89
= 1802 14185
s 19070
= 169 19143
imp 19144 89
all 19145
imp 19146 89
imp 19147 772
all 19148
all 19149
s 15903
* 19151 5
s 19152
= 900 19153
imp 19154 89
all 19155
imp 19156 89
* 1 19153
+ 19158 379
= 17 19159
imp 19160 89
all 19161
imp 19162 89
imp 19163 89
imp 19157 19164
imp 19165 89
imp 19166 89
imp 19150 19167
imp 19168 89
imp 19169 89
imp 748 19170
imp 19171 89
imp 19172 89
all 19173
imp 19174 89
imp 19175 89
all 19176
imp 19177 89
imp 19178 1879
imp 19179 89
imp 19180 89
imp 19142 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
imp 19186 89
all 19187
imp 19188 89
imp 19189 89
all 19190
imp 19191 89
imp 19192 89
all 19193
imp 19194 89
imp 19141 19195
imp 19196 89
imp 19137 19197
imp 19198 89
imp 19199 2436
imp 2351 19200
imp 19058 19201
all 19202
all 19203
all 19204
* 8333 534
s 19206
= 680 19207
imp 19208 89
all 19209
imp 19210 89
* 1 19207
+ 19212 112
= 705 19213
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
imp 19211 19218
imp 19219 89
s 8333
* 19221 534
s 19222
= 169 19223
imp 19224 89
all 19225
imp 19226 89
* 1 19223
+ 19228 17
= 705 19229
imp 19230 89
all 19231
imp 19232 89
imp 19233 89
imp 19227 19234
imp 19235 89
* 19221 127
s 19237
= 7 19238
imp 19239 89
all 19240
imp 19241 89
* 1 19238
+ 19243 5
= 379 19244
imp 19245 89
all 19246
imp 19247 89
imp 19248 89
imp 19242 19249
imp 19250 89
imp 19251 2489
imp 19236 19252
imp 19220 19253
imp 19205 19254
imp 19131 19255
imp 2227 19256
imp 18578 19257
all 19258
all 19259
all 19260
all 19261
= 794 2205
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
imp 2203 19267
imp 19268 89
= 680 15592
imp 19270 89
all 19271
imp 19272 89
= 1061 2239
imp 19274 89
all 19275
imp 19276 89
imp 19277 89
imp 2237 19278
imp 19279 89
+ 6587 1
= 19281 112
imp 19282 89
all 19283
imp 19284 89
imp 19285 191
= 113 4763
imp 19287 89
all 19288
imp 19289 89
= 1802 2258
v n25
= 169 19292
imp 19293 89
all 19294
imp 19295 89
imp 19296 772
all 19297
all 19298
* 16007 5
s 19300
= 900 19301
imp 19302 89
all 19303
imp 19304 89
* 1 19301
+ 19306 379
= 17 19307
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
imp 19305 19312
imp 19313 89
imp 19314 89
imp 19299 19315
imp 19316 89
imp 19317 89
imp 748 19318
imp 19319 89
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
all 19324
imp 19325 89
imp 19326 1879
imp 19327 89
imp 19328 89
imp 19291 19329
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
imp 19340 89
all 19341
imp 19342 89
imp 19290 19343
imp 19344 89
imp 19286 19345
imp 19346 89
= 1061 2323
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
imp 2321 19352
imp 19353 89
imp 19347 19354
imp 19280 19355
imp 19273 19356
all 19357
all 19358
all 19359
+ 15592 1
= 19361 112
imp 19362 89
all 19363
imp 19364 89
imp 19365 191
= 113 6587
imp 19367 89
all 19368
imp 19369 89
= 1802 2365
s 19292
= 169 19372
imp 19373 89
all 19374
imp 19375 89
imp 19376 772
all 19377
all 19378
s 16007
* 19380 5
s 19381
= 900 19382
imp 19383 89
all 19384
imp 19385 89
* 1 19382
+ 19387 379
= 17 19388
imp 19389 89
all 19390
imp 19391 89
imp 19392 89
imp 19386 19393
imp 19394 89
imp 19395 89
imp 19379 19396
imp 19397 89
imp 19398 89
imp 748 19399
imp 19400 89
imp 19401 89
all 19402
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
imp 19407 1879
imp 19408 89
imp 19409 89
imp 19371 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
imp 19370 19424
imp 19425 89
imp 19366 19426
imp 19427 89
imp 19428 2436
imp 2351 19429
imp 19273 19430
all 19431
all 19432
all 19433
* 8448 527
s 19435
= 680 19436
imp 19437 89
all 19438
imp 19439 89
* 1 19436
+ 19441 112
= 794 19442
imp 19443 89
all 19444
imp 19445 89
imp 19446 89
imp 19440 19447
imp 19448 89
s 8448
* 19450 527
s 19451
= 169 19452
imp 19453 89
all 19454
imp 19455 89
* 1 19452
+ 19457 17
= 794 19458
imp 19459 89
all 19460
imp 19461 89
imp 19462 89
imp 19456 19463
imp 19464 89
* 19450 127
s 19466
= 7 19467
imp 19468 89
all 19469
imp 19470 89
* 1 19467
+ 19472 5
= 379 19473
imp 19474 89
all 19475
imp 19476 89
imp 19477 89
imp 19471 19478
imp 19479 89
imp 19480 2489
imp 19465 19481
imp 19449 19482
imp 19434 19483
imp 19360 19484
imp 2227 19485
imp 19269 19486
all 19487
all 19488
all 19489
all 19490
all 19491
= 680 2373
imp 19493 89
all 19494
imp 19495 89
+ 2267 1
= 19497 112
imp 19498 89
all 19499
imp 19500 89
imp 19501 191
= 113 2266
imp 19503 89
all 19504
imp 19505 89
= 1802 14177
v n26
= 169 19508
imp 19509 89
all 19510
imp 19511 89
imp 19512 772
all 19513
all 19514
* 19143 5
s 19516
= 900 19517
imp 19518 89
all 19519
imp 19520 89
* 1 19517
+ 19522 379
= 17 19523
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
imp 19521 19528
imp 19529 89
imp 19530 89
imp 19515 19531
imp 19532 89
imp 19533 89
imp 748 19534
imp 19535 89
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
all 19540
imp 19541 89
imp 19542 1879
imp 19543 89
imp 19544 89
imp 19507 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
imp 19556 89
all 19557
imp 19558 89
imp 19506 19559
imp 19560 89
imp 19502 19561
imp 19562 89
imp 19563 2330
imp 2246 19564
imp 19496 19565
all 19566
all 19567
all 19568
+ 2373 1
= 19570 112
imp 19571 89
all 19572
imp 19573 89
imp 19574 191
= 113 2267
imp 19576 89
all 19577
imp 19578 89
= 1802 15792
s 19508
= 169 19581
imp 19582 89
all 19583
imp 19584 89
imp 19585 772
all 19586
all 19587
s 19143
* 19589 5
s 19590
= 900 19591
imp 19592 89
all 19593
imp 19594 89
* 1 19591
+ 19596 379
= 17 19597
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
imp 19595 19602
imp 19603 89
imp 19604 89
imp 19588 19605
imp 19606 89
imp 19607 89
imp 748 19608
imp 19609 89
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
all 19614
imp 19615 89
imp 19616 1879
imp 19617 89
imp 19618 89
imp 19580 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19579 19633
imp 19634 89
imp 19575 19635
imp 19636 89
imp 19637 2436
imp 2351 19638
imp 19496 19639
all 19640
all 19641
all 19642
* 15389 527
s 19644
= 680 19645
imp 19646 89
all 19647
imp 19648 89
* 1 19645
+ 19650 112
= 534 19651
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
imp 19649 19656
imp 19657 89
s 15389
* 19659 527
s 19660
= 169 19661
imp 19662 89
all 19663
imp 19664 89
* 1 19661
+ 19666 17
= 534 19667
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 19665 19672
imp 19673 89
* 19659 127
s 19675
= 7 19676
imp 19677 89
all 19678
imp 19679 89
* 1 19676
+ 19681 5
= 379 19682
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
imp 19680 19687
imp 19688 89
imp 19689 2489
imp 19674 19690
imp 19658 19691
imp 19643 19692
imp 19569 19693
imp 2227 19694
imp 2212 19695
all 19696
all 19697
all 19698
all 19699
all 19700
all 19701
+ 14185 1
= 19703 112
imp 19704 89
all 19705
imp 19706 89
imp 19707 191
= 113 6579
imp 19709 89
all 19710
imp 19711 89
= 1802 15902
v n27
= 169 19714
imp 19715 89
all 19716
imp 19717 89
imp 19718 772
all 19719
all 19720
* 19372 5
s 19722
= 900 19723
imp 19724 89
all 19725
imp 19726 89
* 1 19723
+ 19728 379
= 17 19729
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
imp 19727 19734
imp 19735 89
imp 19736 89
imp 19721 19737
imp 19738 89
imp 19739 89
imp 748 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
all 19746
imp 19747 89
imp 19748 1879
imp 19749 89
imp 19750 89
imp 19713 19751
imp 19752 89
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
all 19757
imp 19758 89
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
imp 19712 19765
imp 19766 89
imp 19708 19767
imp 19768 89
imp 19769 2330
imp 2246 19770
imp 2231 19771
all 19772
all 19773
all 19774
+ 15800 1
= 19776 112
imp 19777 89
all 19778
imp 19779 89
imp 19780 191
= 113 14185
imp 19782 89
all 19783
imp 19784 89
= 1802 15903
s 19714
= 169 19787
imp 19788 89
all 19789
imp 19790 89
imp 19791 772
all 19792
all 19793
s 19372
* 19795 5
s 19796
= 900 19797
imp 19798 89
all 19799
imp 19800 89
* 1 19797
+ 19802 379
= 17 19803
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
imp 19801 19808
imp 19809 89
imp 19810 89
imp 19794 19811
imp 19812 89
imp 19813 89
imp 748 19814
imp 19815 89
imp 19816 89
all 19817
imp 19818 89
imp 19819 89
all 19820
imp 19821 89
imp 19822 1879
imp 19823 89
imp 19824 89
imp 19786 19825
imp 19826 89
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
imp 19785 19839
imp 19840 89
imp 19781 19841
imp 19842 89
imp 19843 2436
imp 2351 19844
imp 2231 19845
all 19846
all 19847
all 19848
imp 19849 2492
imp 19775 19850
imp 2227 19851
imp 2212 19852
all 19853
all 19854
all 19855
all 19856
all 19857
all 19858
all 19859
spec 2504 534 3810
spec 19860 1001 19861
spec 19702 17 19862
spec 19492 5 19863
spec 19262 379 19864
spec 19054 127 19865
spec 18899 1 19866
spec 18721 112 19867
spec 18564 527 19868
mp 17536 19869 3810
mp 18483 19870 3810
mp 18468 19871 3810
mp 18467 19872 3810
mp 17948 19873 3810
mp 18075 19874 3810
mp 18400 19875 3810
subst 9566 5052 18006 18385 19876
refl 527
law 19878
subst 18007 527 18006 19877 19879
imp 1538 2637
all 19881
all 19882
imp 19883 13891
imp 19884 89
imp 19885 89
imp 748 19886
imp 19887 89
imp 19888 89
all 19889
imp 19890 89
imp 19891 89
all 19892
imp 19893 89
imp 1503 2637
all 19895
all 19896
imp 19897 13964
imp 19898 89
imp 19899 89
imp 748 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
imp 19905 89
all 19906
imp 19907 89
* 112 732
s 19909
+ 19910 1
= 19911 1691
imp 19912 89
all 19913
imp 19914 89
+ 1696 19909
= 17 19916
imp 19917 89
all 19918
imp 19919 89
imp 19920 89
imp 19915 19921
imp 19922 89
imp 19923 89
imp 17981 19924
imp 19925 89
imp 19926 89
imp 748 19927
imp 19928 89
imp 19929 89
all 19930
imp 19931 89
imp 19932 89
all 19933
imp 19934 89
imp 19908 19935
= 19911 857
imp 19937 89
all 19938
imp 19939 89
+ 862 19909
= 17 19941
imp 19942 89
all 19943
imp 19944 89
imp 19945 89
imp 19940 19946
imp 19947 89
imp 19948 89
imp 17274 19949
imp 19950 89
imp 19951 89
imp 748 19952
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
imp 19957 89
all 19958
imp 19959 89
imp 2651 19960
all 19961
spec 2568 732 3810
spec 19962 534 19963
spec 19936 1 19964
= 680 1025
imp 19966 89
all 19967
imp 19968 89
imp 18613 2175
imp 484 19970
imp 19969 19971
all 19972
all 19973
all 19974
= 680 1620
imp 19976 89
all 19977
imp 19978 89
+ 1625 112
= 17 19980
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
imp 19979 19985
imp 19986 89
imp 19987 89
imp 19975 19988
imp 19989 89
imp 19990 89
imp 2085 19991
imp 19992 89
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
= 680 2109
imp 20000 89
all 20001
imp 20002 89
imp 18771 2175
imp 484 20004
imp 20003 20005
all 20006
all 20007
all 20008
imp 20009 17994
imp 20010 89
imp 20011 89
imp 2085 20012
imp 20013 89
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 20020 19908
spec 20021 1 3810
= 127 2078
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
imp 2077 20027
imp 20028 89
= 680 1062
imp 20030 89
all 20031
imp 20032 89
= 534 2168
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
imp 2166 20038
imp 20039 89
imp 2315 20040
imp 12983 20041
imp 20033 20042
all 20043
all 20044
all 20045
= 169 1954
imp 20047 89
all 20048
imp 20049 89
+ 1959 17
= 127 20051
imp 20052 89
all 20053
imp 20054 89
imp 20055 89
imp 20050 20056
imp 20057 89
imp 20058 89
imp 20046 20059
imp 20060 89
imp 20061 89
imp 20029 20062
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
spec 19997 17 3810
imp 2231 18333
all 20069
all 20070
all 20071
imp 20072 17949
imp 20073 89
imp 20074 89
imp 17536 20075
imp 20076 89
spec 20065 5 3810
mp 17536 3810 3810
= 577 2352
imp 20080 89
all 20081
imp 20082 89
* 576 527
s 20084
= 680 20085
imp 20086 89
all 20087
imp 20088 89
* 1 20085
+ 20090 112
= 534 20091
imp 20092 89
all 20093
imp 20094 89
imp 20095 89
imp 20089 20096
imp 20097 89
= 2247 127
imp 20099 89
all 20100
imp 20101 89
imp 20102 191
= 128 1061
imp 20104 89
all 20105
imp 20106 89
= 1498 1016
imp 2294 3761
imp 20109 89
imp 20110 89
imp 20108 20111
imp 20112 89
imp 20113 89
all 20114
imp 20115 89
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 20107 20125
imp 20126 89
imp 20103 20127
imp 20128 89
+ 5959 1
* 855 527
s 20131
= 20130 20132
imp 20133 89
all 20134
imp 20135 89
* 1 20132
+ 20137 135
= 534 20138
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
imp 20136 20143
imp 20144 89
imp 20129 20145
imp 20098 20146
imp 20083 20147
= 900 8333
imp 20149 89
all 20150
imp 20151 89
* 578 534
s 20153
= 169 20154
imp 20155 89
all 20156
imp 20157 89
* 1 20154
+ 20159 17
= 705 20160
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
imp 20158 20165
imp 20166 89
= 14166 379
imp 20168 89
all 20169
imp 20170 89
imp 20171 191
= 3246 1024
imp 20173 89
all 20174
imp 20175 89
= 3614 2101
imp 14212 3947
imp 20178 89
imp 20179 89
imp 20177 20180
imp 20181 89
imp 20182 89
all 20183
imp 20184 89
imp 20185 89
all 20186
imp 20187 89
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
all 20192
imp 20193 89
imp 20176 20194
imp 20195 89
imp 20172 20196
imp 20197 89
* 1674 534
s 20199
= 2159 20200
imp 20201 89
all 20202
imp 20203 89
* 1 20200
+ 20205 18
= 705 20206
imp 20207 89
all 20208
imp 20209 89
imp 20210 89
imp 20204 20211
imp 20212 89
imp 20198 20213
imp 20167 20214
imp 20152 20215
all 20216
spec 18776 17 3810
spec 20217 5 20218
spec 20148 1 20219
= 6568 1689
imp 20221 89
all 20222
imp 20223 89
= 577 1062
imp 20225 89
all 20226
imp 20227 89
= 2247 5
imp 20229 89
all 20230
imp 20231 89
imp 20232 4871
imp 20228 20233
= 900 17
imp 20235 89
all 20236
imp 20237 89
imp 108 4478
imp 20238 20239
all 20240
spec 125 168 3810
spec 20241 1542 20242
spec 20234 1618 20243
mp 2231 20244 3810
spec 102 1542 3810
mp 20224 20245 20246
mp 18319 20220 20247
mp 12972 20248 3810
mp 17820 20249 3810
intro 20250
intro 20251
intro 20252
gen 20253
gen 20254
gen 20255
mp 20072 3810 20256
mp 17948 20257 3810
intro 20258
mp 20074 20079 20259
intro 20260
mp 20077 20078 20261
intro 20262
mp 20067 20068 20263
intro 20264
mp 19999 20022 20265
mp 19894 19965 20266
subst 18005 18006 527 19880 20267
mp 17978 3810 20268
intro 20269
gen 20270
mp 17950 17951 20271
intro 20272
dne 20273
intro 20274
mp 17775 3810 3810
intro 20276
intro 20277
mp 17777 3810 20278
intro 20279
dne 20280
mp 17775 20275 20281
intro 20282
mp 17759 3810 3810
intro 20284
intro 20285
mp 17777 3810 20286
intro 20287
dne 20288
mp 17759 20283 20289
intro 20290
mp 17778 3810 3810
intro 20292
intro 20293
mp 17780 3810 20294
intro 20295
dne 20296
mp 17778 20291 20297
intro 20298
mp 17780 3810 17636
intro 20300
dne 20301
mp 2085 20299 20302
intro 20303
mp 17781 20304 3810
mp 17933 3810 20305
intro 20306
gen 20307
mp 17783 3810 20308
intro 20309
dne 20310
mp 17906 3810 20311
intro 20312
gen 20313
mp 17786 3810 20314
intro 20315
dne 20316
mp 17872 3810 20317
intro 20318
gen 20319
mp 17789 17842 20320
intro 20321
dne 20322
intro 20323
mp 17259 3810 3810
intro 20325
intro 20326
mp 17261 3810 20327
intro 20328
dne 20329
mp 17259 20324 20330
intro 20331
mp 17243 3810 3810
intro 20333
intro 20334
mp 17261 3810 20335
intro 20336
dne 20337
mp 17243 20332 20338
intro 20339
mp 17262 3810 3810
intro 20341
intro 20342
mp 17264 3810 20343
intro 20344
dne 20345
mp 17262 20340 20346
intro 20347
mp 17264 3810 17636
intro 20349
dne 20350
mp 2085 20348 20351
intro 20352
mp 17265 20353 3810
mp 17718 3810 20354
intro 20355
gen 20356
mp 17267 3810 20357
intro 20358
dne 20359
mp 17684 3810 20360
intro 20361
gen 20362
mp 17270 3810 20363
intro 20364
dne 20365
intro 20366
gen 20367
intro 20368
gen 20369
mp 17289 17657 20370
mp 2654 17202 20371
intro 20372
* 127 527
s 20374
+ 20375 1
= 20376 11236
imp 20377 89
all 20378
imp 20379 89
+ 11241 20374
= 17 20381
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
imp 20380 20386
imp 20387 89
imp 20388 89
imp 11234 20389
imp 20390 89
imp 20391 89
imp 748 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
imp 17688 3059
all 20401
all 20402
s 14865
+ 20404 1
= 20405 17693
imp 20406 89
all 20407
imp 20408 89
+ 17698 14865
= 17 20410
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
imp 20409 20415
imp 20416 89
imp 20417 89
imp 20403 20418
imp 20419 89
imp 20420 89
imp 748 20421
imp 20422 89
imp 20423 89
all 20424
imp 20425 89
imp 20426 89
all 20427
imp 20428 89
= 7 396
imp 20430 89
all 20431
imp 20432 89
* 1 396
+ 20434 5
= 527 20435
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
imp 20433 20440
imp 20441 89
imp 20442 340
imp 17688 20443
all 20444
all 20445
imp 20446 89
imp 20417 20447
imp 20448 89
imp 20449 89
all 20450
imp 20451 89
imp 20452 89
all 20453
= 680 17847
imp 20455 89
all 20456
imp 20457 89
+ 17852 112
= 17 20459
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
imp 20458 20464
imp 20465 89
imp 543 340
imp 12819 20467
all 20468
all 20469
imp 20470 89
imp 20466 20471
imp 20472 89
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
all 20477
imp 20478 89
= 794 707
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
imp 704 20484
imp 20485 89
imp 20486 340
imp 698 20487
all 20488
all 20489
imp 20490 89
imp 694 20491
imp 20492 89
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
all 20497
imp 20498 89
all 20499
all 20500
spec 730 5 3810
spec 20501 1 20502
spec 728 298 20503
spec 20479 10524 20504
imp 12819 11313
all 20506
all 20507
s 14874
+ 20509 1
= 20510 17847
imp 20511 89
all 20512
imp 20513 89
+ 17852 14874
= 17 20515
imp 20516 89
all 20517
imp 20518 89
imp 20519 89
imp 20514 20520
imp 20521 89
imp 20522 89
imp 20508 20523
imp 20524 89
imp 20525 89
imp 748 20526
imp 20527 89
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 17876 11398
all 20535
all 20536
s 16869
+ 20538 1
= 20539 17881
imp 20540 89
all 20541
imp 20542 89
+ 17886 16869
= 17 20544
imp 20545 89
all 20546
imp 20547 89
imp 20548 89
imp 20543 20549
imp 20550 89
imp 20551 89
imp 20537 20552
imp 20553 89
imp 20554 89
imp 748 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
all 20561
imp 20562 89
= 112 741
imp 20564 89
all 20565
imp 20566 89
imp 20567 89
imp 739 20568
imp 20569 89
= 379 11305
imp 20571 89
all 20572
imp 20573 89
imp 20574 89
imp 11304 20575
imp 20576 89
imp 12683 20577
imp 12819 20578
all 20579
all 20580
= 112 20515
imp 20582 89
all 20583
imp 20584 89
imp 20585 89
imp 20514 20586
imp 20587 89
imp 20588 89
imp 20581 20589
imp 20590 89
imp 20591 89
imp 20570 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
spec 20561 5 3810
spec 20595 1 3810
= 733 13132
imp 20600 89
all 20601
imp 20602 89
+ 13137 51
= 127 20604
imp 20605 89
all 20606
imp 20607 89
imp 20608 89
imp 20603 20609
imp 20610 89
= 231 1001
imp 20612 89
all 20613
imp 20614 89
= 7 2214
imp 20616 89
all 20617
imp 20618 89
+ 2219 5
= 379 20620
imp 20621 89
all 20622
imp 20623 89
imp 20624 89
imp 20619 20625
imp 20626 89
imp 20627 13129
imp 20615 20628
spec 20445 0 3810
spec 20629 51 20630
spec 235 379 3810
mp 8103 20631 20632
mp 20611 20633 3810
mp 748 3810 20634
= 5 534
imp 20636 89
* 756 379
s 20638
= 3046 20639
imp 20640 89
all 20641
imp 20642 89
* 1 20639
+ 20644 3044
= 527 20645
imp 20646 89
all 20647
imp 20648 89
imp 20649 89
imp 20643 20650
imp 20651 89
+ 756 1
= 20653 937
imp 20654 89
all 20655
imp 20656 89
+ 2160 1
= 20658 901
imp 20659 89
all 20660
imp 20661 89
= 7 18516
imp 20663 89
all 20664
imp 20665 89
+ 18521 5
= 534 20667
imp 20668 89
all 20669
imp 20670 89
imp 20671 89
imp 20666 20672
imp 20673 89
= 7 2162
imp 20675 89
all 20676
imp 20677 89
+ 2167 5
= 379 20679
imp 20680 89
all 20681
imp 20682 89
imp 20683 89
imp 20678 20684
imp 20685 89
imp 20674 20686
imp 20662 20687
imp 714 20442
imp 17876 20689
all 20690
spec 20691 6 3810
spec 20688 14915 20692
= 20658 6
imp 20694 89
all 20695
imp 20696 89
imp 4866 20697
spec 175 6 3810
spec 20698 534 20699
mp 968 20700 3810
mp 20657 20693 20701
= 7 18501
imp 20703 89
all 20704
imp 20705 89
+ 18506 5
= 534 20707
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
imp 20706 20712
imp 20713 89
= 11300 18516
imp 20715 89
all 20716
imp 20717 89
+ 18521 11298
= 534 20719
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
imp 20718 20724
imp 20725 89
imp 20714 20726
imp 9277 20727
* 756 534
s 20729
= 11385 20730
imp 20731 89
all 20732
imp 20733 89
* 1 20730
+ 20735 11383
= 705 20736
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
imp 20734 20741
imp 20742 89
imp 714 20743
imp 933 20744
all 20745
spec 20746 5 3810
spec 20728 1 20747
mp 968 20748 3810
all 20691
imp 1948 804
all 20751
all 20752
= 680 901
imp 20754 89
all 20755
imp 20756 89
imp 639 20714
imp 20757 20758
imp 20753 20759
* 168 794
s 20761
= 7 20762
imp 20763 89
all 20764
imp 20765 89
* 1 20762
+ 20767 5
= 929 20768
imp 20769 89
all 20770
imp 20771 89
imp 20772 89
imp 20766 20773
imp 20774 89
imp 20775 714
imp 1614 20776
all 20777
all 20778
imp 20442 714
imp 17876 20780
imp 20779 20781
all 20782
* 168 929
s 20784
= 7 20785
imp 20786 89
all 20787
imp 20788 89
* 1 20785
+ 20790 5
= 892 20791
imp 20792 89
all 20793
imp 20794 89
imp 20795 89
imp 20789 20796
imp 20797 89
imp 20798 803
imp 526 20799
all 20800
all 20801
imp 543 803
imp 811 20803
imp 20802 20804
all 20805
all 20806
* 168 892
s 20808
= 7 20809
imp 20810 89
all 20811
imp 20812 89
* 1 20809
+ 20814 5
= 1061 20815
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
imp 20813 20820
imp 20821 89
= 929 536
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
imp 533 20827
imp 20828 89
imp 20822 20829
imp 526 20830
all 20831
all 20832
= 705 658
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
imp 656 20838
imp 20839 89
imp 20840 20775
imp 811 20841
imp 20833 20842
all 20843
all 20844
all 20845
* 168 1061
s 20847
= 7 20848
imp 20849 89
all 20850
imp 20851 89
* 1 20848
+ 20853 5
= 1024 20854
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
imp 20852 20859
imp 20860 89
imp 20861 543
imp 526 20862
all 20863
all 20864
imp 818 20798
imp 811 20866
imp 20865 20867
all 20868
all 20869
all 20870
all 20871
= 1053 796
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
imp 793 20877
imp 20878 89
imp 20879 543
imp 526 20880
all 20881
all 20882
= 1061 536
imp 20884 89
all 20885
imp 20886 89
imp 20887 89
imp 533 20888
imp 20889 89
imp 818 20890
imp 811 20891
imp 20883 20892
all 20893
all 20894
all 20895
all 20896
all 20897
spec 827 379 3810
spec 20898 127 20899
spec 20872 112 20900
spec 20846 17 20901
spec 20807 1001 20902
spec 20783 5 20903
spec 20760 1 20904
mp 20750 20905 3810
mp 17688 20906 3810
mp 340 20907 3810
mp 20442 20749 20908
mp 20652 20702 20909
intro 20910
imp 3339 4866
imp 121 20912
spec 210 5 3810
spec 20913 534 20914
= 680 6
imp 20916 89
all 20917
imp 20918 89
imp 20919 121
spec 267 5 3810
spec 20920 534 20921
mp 17688 20922 3810
mp 5463 20915 20923
mp 20637 20924 3810
mp 968 20911 20925
mp 3058 3810 20926
intro 20927
* 17 929
s 20929
+ 20930 1
s 6
* 20932 127
s 20933
= 20931 20934
imp 20935 89
all 20936
imp 20937 89
* 1 20934
+ 20939 20929
= 379 20940
imp 20941 89
all 20942
imp 20943 89
imp 20944 89
imp 20938 20945
imp 20946 89
subst 3298 5 534 3810 9714
* 1952 127
s 20949
= 11300 20950
imp 20951 89
all 20952
imp 20953 89
* 1 20950
+ 20955 11298
= 379 20956
imp 20957 89
all 20958
imp 20959 89
imp 20960 89
imp 20954 20961
imp 20962 89
s 14855
= 7 20964
imp 20965 89
all 20966
imp 20967 89
* 1 20964
+ 20969 5
= 127 20970
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
imp 20968 20975
imp 20976 89
= 1002 20964
imp 20978 89
all 20979
imp 20980 89
+ 20969 534
= 127 20982
imp 20983 89
all 20984
imp 20985 89
imp 20986 89
imp 20981 20987
imp 20988 89
s 14856
= 2090 20990
imp 20991 89
all 20992
imp 20993 89
* 1 20990
+ 20995 705
= 379 20996
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
imp 20994 21001
imp 21002 89
= 7 20990
imp 21004 89
all 21005
imp 21006 89
+ 20995 5
= 379 21008
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
imp 21007 21013
imp 21014 89
imp 21015 9566
imp 21003 21016
= 169 15316
imp 21018 89
all 21019
imp 21020 89
* 1 15316
+ 21022 17
= 527 21023
imp 21024 89
all 21025
imp 21026 89
imp 21027 89
imp 21021 21028
imp 21029 89
= 7 15316
imp 21031 89
all 21032
imp 21033 89
+ 21022 5
= 527 21035
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
imp 21034 21040
imp 21041 89
imp 21042 104
imp 21030 21043
all 21044
imp 20714 104
imp 18514 21046
all 21047
all 21048
= 705 477
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
imp 475 21054
imp 21055 89
= 705 632
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
imp 631 21061
imp 21062 89
imp 21063 104
imp 21056 21064
all 21065
all 21066
all 21067
spec 645 112 3810
spec 21068 17 21069
spec 21049 534 21070
spec 21045 527 21071
spec 21017 1 21072
* 937 379
s 21074
= 1002 21075
imp 21076 89
all 21077
imp 21078 89
* 1 21075
+ 21080 534
= 527 21081
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
imp 21079 21086
imp 21087 89
* 901 527
s 21089
= 7 21090
imp 21091 89
all 21092
imp 21093 89
* 1 21090
+ 21095 5
= 534 21096
imp 21097 89
all 21098
imp 21099 89
imp 21100 89
imp 21094 21101
imp 21102 89
imp 21103 21015
imp 18201 21104
spec 20691 534 3810
spec 21105 527 21106
mp 18144 21107 18377
mp 21088 21108 3810
mp 20989 21073 21109
= 169 440
imp 21111 89
all 21112
imp 21113 89
* 1 440
+ 21115 17
= 379 21116
imp 21117 89
all 21118
imp 21119 89
imp 21120 89
imp 21114 21121
imp 21122 89
subst 21123 5 534 3810 3810
mp 20977 21110 21124
subst 20963 527 1 21125 3810
subst 20947 534 5 20948 21126
mp 3058 3810 21127
intro 21128
mp 20637 20928 21129
intro 21130
dne 21131
intro 21132
intro 21133
gen 21134
gen 21135
mp 20403 3810 21136
mp 20417 21137 3810
intro 21138
mp 20420 20635 21139
intro 21140
mp 20423 20599 21141
intro 21142
mp 20597 20598 21143
intro 21144
intro 21145
mp 20446 3810 3810
intro 21147
intro 21148
mp 20448 3810 21149
intro 21150
dne 21151
mp 20446 21146 21152
intro 21153
mp 20417 3810 3810
intro 21155
intro 21156
mp 20448 3810 21157
intro 21158
dne 21159
mp 20417 21154 21160
intro 21161
mp 20449 21162 3810
mp 20563 3810 21163
intro 21164
gen 21165
mp 20451 3810 21166
intro 21167
dne 21168
mp 20534 3810 21169
intro 21170
gen 21171
mp 20454 20505 21172
intro 21173
dne 21174
intro 21175
mp 694 3810 3810
intro 21177
intro 21178
mp 2525 3810 21179
intro 21180
dne 21181
mp 694 21176 21182
intro 21183
mp 2524 3810 3810
intro 21185
intro 21186
mp 2525 3810 21187
intro 21188
dne 21189
mp 2524 21184 21190
intro 21191
mp 2526 3810 3810
intro 21193
intro 21194
mp 2528 3810 21195
intro 21196
dne 21197
mp 2526 21192 21198
intro 21199
mp 2528 3810 13079
intro 21201
dne 21202
mp 748 21200 21203
intro 21204
mp 2529 21205 3810
mp 20429 3810 21206
intro 21207
gen 21208
mp 2531 3810 21209
intro 21210
dne 21211
mp 20400 3810 21212
intro 21213
gen 21214
mp 2534 3810 21215
intro 21216
dne 21217
intro 21218
gen 21219
gen 21220
gen 21221
mp 2569 20373 21222
intro 21223
* 576 929
s 21225
= 680 21226
imp 21227 89
all 21228
imp 21229 89
* 1 21226
+ 21231 112
= 892 21232
imp 21233 89
all 21234
imp 21235 89
imp 21236 89
imp 21230 21237
imp 21238 89
* 855 929
s 21240
= 169 21241
imp 21242 89
all 21243
imp 21244 89
* 1 21241
+ 21246 17
= 892 21247
imp 21248 89
all 21249
imp 21250 89
imp 21251 89
imp 21245 21252
imp 21253 89
* 855 705
s 21255
= 7 21256
imp 21257 89
all 21258
imp 21259 89
* 1 21256
+ 21261 5
= 794 21262
imp 21263 89
all 21264
imp 21265 89
imp 21266 89
imp 21260 21267
imp 21268 89
imp 21269 2489
imp 21254 21270
imp 21239 21271
all 21272
all 21273
all 21274
imp 18351 21275
all 21276
s 14828
= 577 21278
imp 21279 89
all 21280
imp 21281 89
* 1 21278
+ 21283 127
= 705 21284
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
imp 21282 21289
imp 21290 89
* 1952 534
s 21292
= 680 21293
imp 21294 89
all 21295
imp 21296 89
* 1 21293
+ 21298 112
= 705 21299
imp 21300 89
all 21301
imp 21302 89
imp 21303 89
imp 21297 21304
imp 21305 89
* 1952 379
s 21307
= 7 21308
imp 21309 89
all 21310
imp 21311 89
* 1 21308
+ 21313 5
= 527 21314
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
imp 21312 21319
imp 21320 89
= 1 5800
imp 21321 21322
imp 21306 21323
imp 21291 21324
s 14835
= 900 21326
imp 21327 89
all 21328
imp 21329 89
* 1 21326
+ 21331 379
= 794 21332
imp 21333 89
all 21334
imp 21335 89
imp 21336 89
imp 21330 21337
imp 21338 89
* 1618 705
s 21340
= 169 21341
imp 21342 89
all 21343
imp 21344 89
* 1 21341
+ 21346 17
= 794 21347
imp 21348 89
all 21349
imp 21350 89
imp 21351 89
imp 21345 21352
imp 21353 89
* 1618 527
s 21355
= 7 21356
imp 21357 89
all 21358
imp 21359 89
* 1 21356
+ 21361 5
= 534 21362
imp 21363 89
all 21364
imp 21365 89
imp 21366 89
imp 21360 21367
imp 21368 89
imp 21369 9906
imp 21354 21370
imp 21339 21371
all 21372
* 1507 794
s 21374
= 680 21375
imp 21376 89
all 21377
imp 21378 89
* 1 21375
+ 21380 112
= 929 21381
imp 21382 89
all 21383
imp 21384 89
imp 21385 89
imp 21379 21386
imp 21387 89
* 1689 794
s 21389
= 169 21390
imp 21391 89
all 21392
imp 21393 89
* 1 21390
+ 21395 17
= 929 21396
imp 21397 89
all 21398
imp 21399 89
imp 21400 89
imp 21394 21401
imp 21402 89
* 1689 534
s 21404
= 7 21405
imp 21406 89
all 21407
imp 21408 89
* 1 21405
+ 21410 5
= 705 21411
imp 21412 89
all 21413
imp 21414 89
imp 21415 89
imp 21409 21416
imp 21417 89
imp 21418 2489
imp 21403 21419
imp 21388 21420
all 21421
all 21422
= 5369 705
imp 21424 89
all 21425
imp 21426 89
spec 21276 534 3810
spec 92 534 3810
mp 21427 21428 21429
spec 21423 17 21430
spec 21373 5 21431
spec 21325 1 21432
mp 2457 21433 3810
mp 2473 21434 3810
mp 2488 21435 3810
intro 21436
= 680 21241
imp 21438 89
all 21439
imp 21440 89
+ 21246 112
= 892 21442
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
imp 21441 21447
imp 21448 89
* 17244 929
s 21450
= 169 21451
imp 21452 89
all 21453
imp 21454 89
* 1 21451
+ 21456 17
= 892 21457
imp 21458 89
all 21459
imp 21460 89
imp 21461 89
imp 21455 21462
imp 21463 89
* 17244 705
s 21465
= 7 21466
imp 21467 89
all 21468
imp 21469 89
* 1 21466
+ 21471 5
= 794 21472
imp 21473 89
all 21474
imp 21475 89
imp 21476 89
imp 21470 21477
imp 21478 89
imp 21479 2489
imp 21464 21480
imp 21449 21481
all 21482
all 21483
all 21484
imp 9287 21485
imp 21276 21486
all 21487
= 2 705
imp 21489 89
all 21490
imp 21491 89
* 51 794
s 21493
= 680 21494
imp 21495 89
all 21496
imp 21497 89
* 1 21494
+ 21499 112
= 929 21500
imp 21501 89
all 21502
imp 21503 89
imp 21504 89
imp 21498 21505
imp 21506 89
s 3984
= 169 21508
imp 21509 89
all 21510
imp 21511 89
* 1 21508
+ 21513 17
= 929 21514
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
imp 21512 21519
imp 21520 89
= 7 4098
imp 21522 89
all 21523
imp 21524 89
* 1 4098
+ 21526 5
= 705 21527
imp 21528 89
all 21529
imp 21530 89
imp 21531 89
imp 21525 21532
imp 21533 89
imp 21534 2489
imp 21521 21535
imp 21507 21536
all 21537
all 21538
all 21539
imp 21492 21540
ind 21276
= 5 42
= 231 21494
imp 21544 89
all 21545
imp 21546 89
+ 21499 0
= 929 21548
imp 21549 89
all 21550
imp 21551 89
imp 21552 89
imp 21547 21553
imp 21554 89
* 51 929
s 21556
= 577 21557
imp 21558 89
all 21559
imp 21560 89
* 1 21557
+ 21562 127
= 892 21563
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
imp 21561 21568
imp 21569 89
= 7 21557
imp 21571 89
all 21572
imp 21573 89
+ 21562 5
= 892 21575
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
imp 21574 21580
imp 21581 89
imp 21582 9204
imp 21570 21583
* 51 892
s 21585
= 169 21586
imp 21587 89
all 21588
imp 21589 89
* 1 21586
+ 21591 17
= 1061 21592
imp 21593 89
all 21594
imp 21595 89
imp 21596 89
imp 21590 21597
imp 21598 89
= 7 21586
imp 21600 89
all 21601
imp 21602 89
+ 21591 5
= 1061 21604
imp 21605 89
all 21606
imp 21607 89
imp 21608 89
imp 21603 21609
imp 21610 89
imp 21611 104
imp 21599 21612
all 21613
* 298 1061
s 21615
= 169 21616
imp 21617 89
all 21618
imp 21619 89
* 1 21616
+ 21621 17
= 1024 21622
imp 21623 89
all 21624
imp 21625 89
imp 21626 89
imp 21620 21627
imp 21628 89
= 7 21616
imp 21630 89
all 21631
imp 21632 89
+ 21621 5
= 1024 21634
imp 21635 89
all 21636
imp 21637 89
imp 21638 89
imp 21633 21639
imp 21640 89
imp 21641 104
imp 21629 21642
all 21643
all 21644
= 1053 477
imp 21646 89
all 21647
imp 21648 89
imp 21649 89
imp 475 21650
imp 21651 89
= 1053 632
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
imp 631 21657
imp 21658 89
imp 21659 104
imp 21652 21660
all 21661
all 21662
all 21663
spec 645 794 3810
spec 21664 705 21665
spec 21645 0 21666
spec 21614 17 21667
spec 21584 0 21668
mp 21507 21669 3810
mp 21555 21670 3810
subst 3279 17 0 21671 4449
= 5 2
= 733 21508
imp 21674 89
all 21675
imp 21676 89
+ 21513 51
= 929 21678
imp 21679 89
all 21680
imp 21681 89
imp 21682 89
imp 21677 21683
imp 21684 89
= 680 3700
imp 21686 89
all 21687
imp 21688 89
* 1 3700
+ 21690 112
= 892 21691
imp 21692 89
all 21693
imp 21694 89
imp 21695 89
imp 21689 21696
imp 21697 89
= 7 3700
imp 21699 89
all 21700
imp 21701 89
+ 21690 5
= 892 21703
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 21702 21708
imp 21709 89
imp 21710 3338
imp 21698 21711
= 169 3873
imp 21713 89
all 21714
imp 21715 89
* 1 3873
+ 21717 17
= 1061 21718
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
imp 21716 21723
imp 21724 89
= 7 3873
imp 21726 89
all 21727
imp 21728 89
+ 21717 5
= 1061 21730
imp 21731 89
all 21732
imp 21733 89
imp 21734 89
imp 21729 21735
imp 21736 89
imp 21737 104
imp 21725 21738
all 21739
spec 21645 51 21666
spec 21740 5 21741
spec 21712 51 21742
mp 21521 21743 3810
= 2247 0
imp 21745 89
all 21746
imp 21747 89
imp 21748 1136
= 2 1061
imp 21750 89
all 21751
imp 21752 89
= 1138 1016
imp 2294 1206
imp 21755 89
imp 21756 89
imp 21754 21757
imp 21758 89
imp 21759 89
all 21760
imp 21761 89
imp 21762 89
all 21763
imp 21764 89
imp 21765 89
all 21766
imp 21767 89
imp 21768 89
all 21769
imp 21770 89
imp 21753 21771
imp 21772 89
imp 21749 21773
imp 21774 89
= 231 1507
imp 21776 89
all 21777
imp 21778 89
= 231 1062
imp 21780 89
all 21781
imp 21782 89
= 231 21557
imp 21784 89
all 21785
imp 21786 89
+ 21562 0
= 892 21788
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
imp 21787 21793
imp 21794 89
= 14166 0
imp 21796 89
all 21797
imp 21798 89
imp 21799 191
= 2 1024
imp 21801 89
all 21802
imp 21803 89
= 1138 2101
imp 14212 17540
imp 21806 89
imp 21807 89
imp 21805 21808
imp 21809 89
imp 21810 89
all 21811
imp 21812 89
imp 21813 89
all 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
imp 21819 89
all 21820
imp 21821 89
imp 21804 21822
imp 21823 89
imp 21800 21824
imp 21825 89
= 17564 3700
imp 21827 89
all 21828
imp 21829 89
+ 21690 17562
= 892 21831
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
imp 21830 21836
imp 21837 89
imp 21826 21838
imp 21795 21839
imp 21783 21840
= 231 1025
imp 21842 89
all 21843
imp 21844 89
= 16517 0
imp 21846 89
all 21847
imp 21848 89
imp 21849 191
= 2 1053
imp 21851 89
all 21852
imp 21853 89
= 1138 4763
imp 16563 17540
imp 21856 89
imp 21857 89
imp 21855 21858
imp 21859 89
imp 21860 89
all 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
imp 21854 21872
imp 21873 89
imp 21850 21874
imp 21875 89
= 2159 3873
imp 21877 89
all 21878
imp 21879 89
+ 21717 18
= 1061 21881
imp 21882 89
all 21883
imp 21884 89
imp 21885 89
imp 21880 21886
imp 21887 89
imp 21876 21888
imp 21599 21889
imp 21845 21890
all 21891
* 2160 1061
s 21893
= 2159 21894
imp 21895 89
all 21896
imp 21897 89
* 1 21894
+ 21899 18
= 1024 21900
imp 21901 89
all 21902
imp 21903 89
imp 21904 89
imp 21898 21905
imp 21906 89
imp 18941 21907
imp 21629 21908
imp 20003 21909
all 21910
all 21911
spec 21912 0 3810
spec 21892 0 21913
spec 21841 51 21914
spec 235 929 3810
mp 21779 21915 21916
mp 21555 21917 3810
spec 1227 892 3810
mp 21775 21918 21919
subst 21710 17488 51 17489 21920
mp 21685 21744 21921
subst 3298 5 51 21922 9714
= 1 17488
= 733 4098
imp 21925 89
all 21926
imp 21927 89
+ 21526 51
= 705 21929
imp 21930 89
all 21931
imp 21932 89
imp 21933 89
imp 21928 21934
imp 21935 89
s 3862
= 169 21937
imp 21938 89
all 21939
imp 21940 89
* 1 21937
+ 21942 17
= 794 21943
imp 21944 89
all 21945
imp 21946 89
imp 21947 89
imp 21941 21948
imp 21949 89
= 7 21937
imp 21951 89
all 21952
imp 21953 89
+ 21942 5
= 794 21955
imp 21956 89
all 21957
imp 21958 89
imp 21959 89
imp 21954 21960
imp 21961 89
imp 21962 104
imp 21950 21963
= 7 21508
imp 21965 89
all 21966
imp 21967 89
+ 21513 5
= 929 21969
imp 21970 89
all 21971
imp 21972 89
imp 21973 89
imp 21968 21974
imp 21975 89
imp 21976 104
imp 21521 21977
all 21978
= 7 18621
imp 21980 89
all 21981
imp 21982 89
+ 18626 5
= 892 21984
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
imp 21983 21989
imp 21990 89
imp 21991 104
imp 18634 21992
all 21993
all 21994
= 1061 477
imp 21996 89
all 21997
imp 21998 89
imp 21999 89
imp 475 22000
imp 22001 89
= 1061 632
imp 22003 89
all 22004
imp 22005 89
imp 22006 89
imp 631 22007
imp 22008 89
imp 22009 104
imp 22002 22010
all 22011
all 22012
all 22013
spec 645 534 3810
spec 22014 527 22015
spec 21995 51 22016
spec 21979 1 22017
spec 21964 51 22018
mp 21534 22019 3810
= 2353 0
imp 22021 89
all 22022
imp 22023 89
imp 22024 1136
= 2 1062
imp 22026 89
all 22027
imp 22028 89
= 1138 2363
imp 2400 1206
imp 22031 89
imp 22032 89
imp 22030 22033
imp 22034 89
imp 22035 89
all 22036
imp 22037 89
imp 22038 89
all 22039
imp 22040 89
imp 22041 89
all 22042
imp 22043 89
imp 22044 89
all 22045
imp 22046 89
imp 22029 22047
imp 22048 89
imp 22025 22049
imp 22050 89
= 15779 0
imp 22052 89
all 22053
imp 22054 89
imp 22055 191
= 2 1025
imp 22057 89
all 22058
imp 22059 89
= 1138 6461
imp 15827 17540
imp 22062 89
imp 22063 89
imp 22061 22064
imp 22065 89
imp 22066 89
all 22067
imp 22068 89
imp 22069 89
all 22070
imp 22071 89
imp 22072 89
all 22073
imp 22074 89
imp 22075 89
all 22076
imp 22077 89
imp 22060 22078
imp 22079 89
imp 22056 22080
imp 22081 89
= 17564 21937
imp 22083 89
all 22084
imp 22085 89
+ 21942 17562
= 794 22087
imp 22088 89
all 22089
imp 22090 89
imp 22091 89
imp 22086 22092
imp 22093 89
imp 22082 22094
imp 18736 22095
imp 21783 22096
= 169 21494
imp 22098 89
all 22099
imp 22100 89
+ 21499 17
= 929 22102
imp 22103 89
all 22104
imp 22105 89
imp 22106 89
imp 22101 22107
imp 22108 89
= 15890 0
imp 22110 89
all 22111
imp 22112 89
imp 22113 191
= 2 2109
imp 22115 89
all 22116
imp 22117 89
= 1138 6587
imp 15938 17540
imp 22120 89
imp 22121 89
imp 22119 22122
imp 22123 89
imp 22124 89
all 22125
imp 22126 89
imp 22127 89
all 22128
imp 22129 89
imp 22130 89
all 22131
imp 22132 89
imp 22133 89
all 22134
imp 22135 89
imp 22118 22136
imp 22137 89
imp 22114 22138
imp 22139 89
= 2159 21508
imp 22141 89
all 22142
imp 22143 89
+ 21513 18
= 929 22145
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
imp 22144 22150
imp 22151 89
imp 22140 22152
imp 22109 22153
imp 21845 22154
all 22155
imp 18985 18680
imp 18634 22157
imp 20003 22158
all 22159
all 22160
spec 22161 0 3810
spec 22156 0 22162
spec 22097 51 22163
mp 21779 22164 21916
mp 18578 22165 3810
spec 1227 1507 3810
mp 22051 22166 22167
subst 21962 17488 51 17489 22168
mp 21936 22020 22169
subst 9719 1 51 22170 9721
refl 17488
law 22172
subst 21924 17488 51 17489 22173
subst 21924 51 1 22171 22174
subst 21673 51 5 21923 22175
subst 21543 0 17 21672 22176
intro 22177
intro 22178
intro 22179
gen 22180
gen 22181
gen 22182
intro 22183
mp 21541 21542 22184
* 578 892
s 22186
= 7 22187
imp 22188 89
all 22189
imp 22190 89
* 1 22187
+ 22192 5
= 1061 22193
imp 22194 89
all 22195
imp 22196 89
imp 22197 89
imp 22191 22198
imp 22199 89
imp 22200 89
all 22201
imp 20861 89
all 22203
imp 22204 89
= 1053 333
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
imp 322 22210
imp 22211 89
imp 22212 89
all 22213
imp 22214 89
all 22215
spec 350 929 3810
spec 22216 794 22217
spec 22205 112 22218
= 5 5800
* 10149 1061
s 22221
= 7 22222
imp 22223 89
all 22224
imp 22225 89
* 1 22222
+ 22227 5
= 1024 22228
imp 22229 89
all 22230
imp 22231 89
imp 22232 89
imp 22226 22233
imp 22234 89
imp 22235 89
all 22236
* 168 1024
s 22238
= 7 22239
imp 22240 89
all 22241
imp 22242 89
* 1 22239
+ 22244 5
= 1053 22245
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
imp 22243 22250
imp 22251 89
imp 22252 89
all 22253
imp 22254 89
= 1016 333
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
imp 322 22260
imp 22261 89
imp 22262 89
all 22263
imp 22264 89
all 22265
spec 350 892 3810
spec 22266 929 22267
spec 22255 576 22268
= 17 1262
* 10213 892
s 22271
= 7 22272
imp 22273 89
all 22274
imp 22275 89
* 1 22272
+ 22277 5
= 1061 22278
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
imp 22276 22283
imp 22284 89
imp 22285 89
all 22286
spec 22205 578 22218
= 112 1717
= 19281 705
imp 22290 89
all 22291
imp 22292 89
imp 22293 191
= 5369 4763
imp 22295 89
all 22296
imp 22297 89
= 5374 2258
imp 19326 5402
imp 22300 89
imp 22301 89
imp 22299 22302
imp 22303 89
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
imp 22310 89
all 22311
imp 22312 89
imp 22313 89
all 22314
imp 22315 89
imp 22298 22316
imp 22317 89
imp 22294 22318
imp 22319 89
imp 22320 89
all 22321
= 19497 17
imp 22323 89
all 22324
imp 22325 89
imp 22326 191
= 25 2266
imp 22328 89
all 22329
imp 22330 89
= 890 14177
imp 19542 1766
imp 22333 89
imp 22334 89
imp 22332 22335
imp 22336 89
imp 22337 89
all 22338
imp 22339 89
imp 22340 89
all 22341
imp 22342 89
imp 22343 89
all 22344
imp 22345 89
imp 22346 89
all 22347
imp 22348 89
imp 22331 22349
imp 22350 89
imp 22327 22351
imp 22352 89
imp 22353 89
all 22354
imp 22355 89
spec 2072 1016 3810
spec 22356 527 22357
= 127 10096
= 19497 901
imp 22360 89
all 22361
imp 22362 89
imp 22363 191
= 4752 2266
imp 22365 89
all 22366
imp 22367 89
= 15451 14177
imp 19542 18210
imp 22370 89
imp 22371 89
imp 22369 22372
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
imp 22368 22386
imp 22387 89
imp 22364 22388
imp 22389 89
imp 22390 89
all 22391
= 19703 17
imp 22393 89
all 22394
imp 22395 89
imp 22396 191
= 25 6579
imp 22398 89
all 22399
imp 22400 89
= 890 15902
imp 19748 1766
imp 22403 89
imp 22404 89
imp 22402 22405
imp 22406 89
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
imp 22401 22419
imp 22420 89
imp 22397 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
spec 2072 2101 3810
spec 22426 1001 22427
= 379 2861
+ 1 534
= 527 22430
= 1 705
+ 7249 1
* 1952 1016
s 22434
= 22433 22435
imp 22436 89
all 22437
imp 22438 89
* 1 22435
+ 22440 3437
= 2101 22441
imp 22442 89
all 22443
imp 22444 89
imp 22445 89
imp 22439 22446
imp 22447 89
= 2090 22435
imp 22449 89
all 22450
imp 22451 89
+ 22440 705
= 2101 22453
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
imp 22452 22458
imp 22459 89
* 1618 2101
s 22461
= 4752 22462
imp 22463 89
all 22464
imp 22465 89
* 1 22462
+ 22467 794
= 4763 22468
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
imp 22466 22473
imp 22474 89
= 7 22462
imp 22476 89
all 22477
imp 22478 89
+ 22467 5
= 4763 22480
imp 22481 89
all 22482
imp 22483 89
imp 22484 89
imp 22479 22485
imp 22486 89
= 705 1
imp 22487 22488
imp 22475 22489
* 1689 4763
s 22491
= 169 22492
imp 22493 89
all 22494
imp 22495 89
* 1 22492
+ 22497 17
= 2266 22498
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
imp 22496 22503
imp 22504 89
= 7 22492
imp 22506 89
all 22507
imp 22508 89
+ 22497 5
= 2266 22510
imp 22511 89
all 22512
imp 22513 89
imp 22514 89
imp 22509 22515
imp 22516 89
imp 22517 104
imp 22505 22518
all 22519
* 298 2266
s 22521
= 169 22522
imp 22523 89
all 22524
imp 22525 89
* 1 22522
+ 22527 17
= 6579 22528
imp 22529 89
all 22530
imp 22531 89
imp 22532 89
imp 22526 22533
imp 22534 89
= 7 22522
imp 22536 89
all 22537
imp 22538 89
+ 22527 5
= 6579 22540
imp 22541 89
all 22542
imp 22543 89
imp 22544 89
imp 22539 22545
imp 22546 89
imp 22547 104
imp 22535 22548
all 22549
all 22550
= 2258 477
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
imp 475 22556
imp 22557 89
= 2258 632
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
imp 631 22563
imp 22564 89
imp 22565 104
imp 22558 22566
all 22567
all 22568
all 22569
spec 645 1016 3810
spec 22570 1053 22571
spec 22551 937 22572
spec 22520 534 22573
spec 22490 5793 22574
mp 22460 22575 3810
= 19497 794
imp 22577 89
all 22578
imp 22579 89
imp 22580 1492
= 8501 2266
imp 22582 89
all 22583
imp 22584 89
= 14033 14177
imp 14058 1575
imp 22587 89
imp 22588 89
imp 19542 22589
imp 22590 89
imp 22591 89
imp 22586 22592
imp 22593 89
imp 22594 89
all 22595
imp 22596 89
imp 22597 89
all 22598
imp 22599 89
imp 22600 89
all 22601
imp 22602 89
imp 22603 89
all 22604
imp 22605 89
imp 22585 22606
imp 22607 89
imp 22581 22608
imp 22609 89
* 901 1016
s 22611
= 900 22612
imp 22613 89
all 22614
imp 22615 89
* 1 22612
+ 22617 379
= 2101 22618
imp 22619 89
all 22620
imp 22621 89
imp 22622 89
imp 22616 22623
imp 22624 89
= 4752 6587
imp 22626 89
all 22627
imp 22628 89
= 6441 2267
imp 22630 89
all 22631
imp 22632 89
* 1542 2101
s 22634
= 3443 22635
imp 22636 89
all 22637
imp 22638 89
* 1 22635
+ 22640 527
= 4763 22641
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
imp 22639 22646
imp 22647 89
= 19703 929
imp 22649 89
all 22650
imp 22651 89
imp 22652 191
= 8580 6579
imp 22654 89
all 22655
imp 22656 89
= 14106 15902
imp 14131 1649
imp 22659 89
imp 22660 89
imp 19748 22661
imp 22662 89
imp 22663 89
imp 22658 22664
imp 22665 89
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
imp 22657 22678
imp 22679 89
imp 22653 22680
imp 22681 89
s 5156
+ 22683 1
= 22684 22462
imp 22685 89
all 22686
imp 22687 89
+ 22467 5156
= 4763 22689
imp 22690 89
all 22691
imp 22692 89
imp 22693 89
imp 22688 22694
imp 22695 89
imp 22682 22696
imp 22648 22697
imp 22633 22698
= 6568 14185
imp 22700 89
all 22701
imp 22702 89
* 1507 4763
s 22704
= 169 22705
imp 22706 89
all 22707
imp 22708 89
* 1 22705
+ 22710 17
= 2266 22711
imp 22712 89
all 22713
imp 22714 89
imp 22715 89
imp 22709 22716
imp 22717 89
+ 2365 1
= 22719 892
imp 22720 89
all 22721
imp 22722 89
imp 22723 191
= 14406 2258
imp 22725 89
all 22726
imp 22727 89
= 14411 16006
v n28
= 169 22730
imp 22731 89
all 22732
imp 22733 89
imp 22734 772
all 22735
all 22736
* 19581 5
s 22738
= 900 22739
imp 22740 89
all 22741
imp 22742 89
* 1 22739
+ 22744 379
= 17 22745
imp 22746 89
all 22747
imp 22748 89
imp 22749 89
imp 22743 22750
imp 22751 89
imp 22752 89
imp 22737 22753
imp 22754 89
imp 22755 89
imp 748 22756
imp 22757 89
imp 22758 89
all 22759
imp 22760 89
imp 22761 89
all 22762
imp 22763 89
imp 14436 1649
imp 22765 89
imp 22766 89
imp 22764 22767
imp 22768 89
imp 22769 89
imp 22729 22770
imp 22771 89
imp 22772 89
all 22773
imp 22774 89
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
all 22779
imp 22780 89
imp 22781 89
all 22782
imp 22783 89
imp 22728 22784
imp 22785 89
imp 22724 22786
imp 22787 89
= 2159 22492
imp 22789 89
all 22790
imp 22791 89
+ 22497 18
= 2266 22793
imp 22794 89
all 22795
imp 22796 89
imp 22797 89
imp 22792 22798
imp 22799 89
imp 22788 22800
imp 22718 22801
imp 22703 22802
all 22803
= 680 2365
imp 22805 89
all 22806
imp 22807 89
+ 15792 1
= 22809 112
imp 22810 89
all 22811
imp 22812 89
imp 22813 191
= 113 14177
imp 22815 89
all 22816
imp 22817 89
= 1802 19070
v n29
= 169 22820
imp 22821 89
all 22822
imp 22823 89
imp 22824 772
all 22825
all 22826
* 19787 5
s 22828
= 900 22829
imp 22830 89
all 22831
imp 22832 89
* 1 22829
+ 22834 379
= 17 22835
imp 22836 89
all 22837
imp 22838 89
imp 22839 89
imp 22833 22840
imp 22841 89
imp 22842 89
imp 22827 22843
imp 22844 89
imp 22845 89
imp 748 22846
imp 22847 89
imp 22848 89
all 22849
imp 22850 89
imp 22851 89
all 22852
imp 22853 89
imp 22854 1879
imp 22855 89
imp 22856 89
imp 22819 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
imp 22865 89
all 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
imp 22818 22871
imp 22872 89
imp 22814 22873
imp 22874 89
* 2160 2266
s 22876
= 2159 22877
imp 22878 89
all 22879
imp 22880 89
* 1 22877
+ 22882 18
= 6579 22883
imp 22884 89
all 22885
imp 22886 89
imp 22887 89
imp 22881 22888
imp 22889 89
imp 22875 22890
imp 22535 22891
imp 22808 22892
all 22893
all 22894
spec 22895 705 3810
spec 22804 127 22896
spec 22699 5 22897
+ 4763 1
= 22899 6587
imp 22900 89
all 22901
imp 22902 89
= 4752 4763
imp 22904 89
all 22905
imp 22906 89
= 6441 2266
imp 22908 89
all 22909
imp 22910 89
+ 2266 1
= 22912 5
imp 22913 89
all 22914
imp 22915 89
= 6441 5
imp 22917 89
all 22918
imp 22919 89
imp 22916 22920
imp 22911 22921
= 6568 17
imp 22923 89
all 22924
imp 22925 89
= 6568 5
imp 22927 89
all 22928
imp 22929 89
imp 108 22930
imp 22926 22931
all 22932
spec 125 937 3810
spec 22933 2101 22934
spec 22922 6461 22935
mp 22907 22936 3810
spec 102 2101 3810
mp 22903 22937 22938
mp 22629 22898 22939
mp 22625 22940 3810
mp 22610 22941 3810
mp 22448 22576 22942
refl 534
law 22944
subst 22432 534 5793 22943 22945
= 527 3438
+ 9923 1
* 18076 1016
s 22949
= 22948 22950
imp 22951 89
all 22952
imp 22953 89
* 1 22950
+ 22955 5793
= 2101 22956
imp 22957 89
all 22958
imp 22959 89
imp 22960 89
imp 22954 22961
imp 22962 89
= 1002 22950
imp 22964 89
all 22965
imp 22966 89
+ 22955 534
= 2101 22968
imp 22969 89
all 22970
imp 22971 89
imp 22972 89
imp 22967 22973
imp 22974 89
* 18106 2101
s 22976
= 2090 22977
imp 22978 89
all 22979
imp 22980 89
* 1 22977
+ 22982 705
= 4763 22983
imp 22984 89
all 22985
imp 22986 89
imp 22987 89
imp 22981 22988
imp 22989 89
= 7 22977
imp 22991 89
all 22992
imp 22993 89
+ 22982 5
= 4763 22995
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
imp 22994 23000
imp 23001 89
imp 23002 9566
imp 22990 23003
* 18860 4763
s 23005
= 169 23006
imp 23007 89
all 23008
imp 23009 89
* 1 23006
+ 23011 17
= 2266 23012
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
imp 23010 23017
imp 23018 89
= 7 23006
imp 23020 89
all 23021
imp 23022 89
+ 23011 5
= 2266 23024
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
imp 23023 23029
imp 23030 89
imp 23031 104
imp 23019 23032
all 23033
spec 22551 2458 22572
spec 23034 527 23035
spec 23004 113 23036
mp 22975 23037 3810
= 577 22435
imp 23039 89
all 23040
imp 23041 89
+ 22440 127
= 2101 23043
imp 23044 89
all 23045
imp 23046 89
imp 23047 89
imp 23042 23048
imp 23049 89
= 15371 6587
imp 23051 89
all 23052
imp 23053 89
= 15441 2267
imp 23055 89
all 23056
imp 23057 89
= 900 22462
imp 23059 89
all 23060
imp 23061 89
+ 22467 379
= 4763 23063
imp 23064 89
all 23065
imp 23066 89
imp 23067 89
imp 23062 23068
imp 23069 89
= 19703 1542
imp 23071 89
all 23072
imp 23073 89
imp 23074 191
= 6441 6579
imp 23076 89
all 23077
imp 23078 89
= 15583 15902
imp 19748 18278
imp 23081 89
imp 23082 89
imp 23080 23083
imp 23084 89
imp 23085 89
all 23086
imp 23087 89
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
all 23095
imp 23096 89
imp 23079 23097
imp 23098 89
imp 23075 23099
imp 23100 89
s 490
+ 23102 1
= 23103 22977
imp 23104 89
all 23105
imp 23106 89
+ 22982 490
= 4763 23108
imp 23109 89
all 23110
imp 23111 89
imp 23112 89
imp 23107 23113
imp 23114 89
imp 23101 23115
imp 23070 23116
imp 23058 23117
= 15573 14185
imp 23119 89
all 23120
imp 23121 89
= 22719 1507
imp 23123 89
all 23124
imp 23125 89
imp 23126 191
= 6568 2258
imp 23128 89
all 23129
imp 23130 89
= 15714 16006
imp 15739 1649
imp 23133 89
imp 23134 89
imp 22764 23135
imp 23136 89
imp 23137 89
imp 23132 23138
imp 23139 89
imp 23140 89
all 23141
imp 23142 89
imp 23143 89
all 23144
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
imp 23149 89
all 23150
imp 23151 89
imp 23131 23152
imp 23153 89
imp 23127 23154
imp 23155 89
= 2159 23006
imp 23157 89
all 23158
imp 23159 89
+ 23011 18
= 2266 23161
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
imp 23160 23166
imp 23167 89
imp 23156 23168
imp 22505 23169
imp 23122 23170
all 23171
spec 22895 937 3810
spec 23172 112 23173
spec 23118 1 23174
= 15441 6
imp 23176 89
all 23177
imp 23178 89
imp 22920 23179
spec 175 937 3810
spec 23180 2101 23181
mp 22907 23182 3810
mp 23054 23175 23183
mp 23050 23184 3810
mp 22390 23185 3810
mp 22963 23038 23186
subst 18007 527 113 23187 19879
+ 3437 5793
= 1 23189
+ 112 18
s 23191
+ 23192 1
* 18076 1024
s 23194
= 23193 23195
imp 23196 89
all 23197
imp 23198 89
* 1 23195
+ 23200 23191
= 1053 23201
imp 23202 89
all 23203
imp 23204 89
imp 23205 89
imp 23199 23206
imp 23207 89
= 3443 23195
imp 23209 89
all 23210
imp 23211 89
+ 23200 527
= 1053 23213
imp 23214 89
all 23215
imp 23216 89
imp 23217 89
imp 23212 23218
imp 23219 89
* 18106 1053
s 23221
= 1002 23222
imp 23223 89
all 23224
imp 23225 89
* 1 23222
+ 23227 534
= 1016 23228
imp 23229 89
all 23230
imp 23231 89
imp 23232 89
imp 23226 23233
imp 23234 89
= 7 23222
imp 23236 89
all 23237
imp 23238 89
+ 23227 5
= 1016 23240
imp 23241 89
all 23242
imp 23243 89
imp 23244 89
imp 23239 23245
imp 23246 89
imp 23247 8680
imp 23235 23248
* 18860 1016
s 23250
= 169 23251
imp 23252 89
all 23253
imp 23254 89
* 1 23251
+ 23256 17
= 2101 23257
imp 23258 89
all 23259
imp 23260 89
imp 23261 89
imp 23255 23262
imp 23263 89
= 7 23251
imp 23265 89
all 23266
imp 23267 89
+ 23256 5
= 2101 23269
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
imp 23268 23274
imp 23275 89
imp 23276 104
imp 23264 23277
all 23278
* 298 2101
s 23280
= 169 23281
imp 23282 89
all 23283
imp 23284 89
* 1 23281
+ 23286 17
= 4763 23287
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
imp 23285 23292
imp 23293 89
= 7 23281
imp 23295 89
all 23296
imp 23297 89
+ 23286 5
= 4763 23299
imp 23300 89
all 23301
imp 23302 89
imp 23303 89
imp 23298 23304
imp 23305 89
imp 23306 104
imp 23294 23307
all 23308
all 23309
= 2266 477
imp 23311 89
all 23312
imp 23313 89
imp 23314 89
imp 475 23315
imp 23316 89
= 2266 632
imp 23318 89
all 23319
imp 23320 89
imp 23321 89
imp 631 23322
imp 23323 89
imp 23324 104
imp 23317 23325
all 23326
all 23327
all 23328
spec 645 1024 3810
spec 23329 1061 23330
spec 23310 2458 23331
spec 23279 379 23332
spec 23249 20 23333
mp 23220 23334 3810
= 19570 901
imp 23336 89
all 23337
imp 23338 89
imp 23339 216
= 4752 2267
imp 23341 89
all 23342
imp 23343 89
= 15451 15792
imp 15511 1723
imp 23346 89
imp 23347 89
imp 19616 23348
imp 23349 89
imp 23350 89
imp 23345 23351
imp 23352 89
imp 23353 89
all 23354
imp 23355 89
imp 23356 89
all 23357
imp 23358 89
imp 23359 89
all 23360
imp 23361 89
imp 23362 89
all 23363
imp 23364 89
imp 23344 23365
imp 23366 89
imp 23340 23367
imp 23368 89
* 1952 1024
s 23370
= 680 23371
imp 23372 89
all 23373
imp 23374 89
* 1 23371
+ 23376 112
= 1053 23377
imp 23378 89
all 23379
imp 23380 89
imp 23381 89
imp 23375 23382
imp 23383 89
* 1618 1053
s 23385
= 577 23386
imp 23387 89
all 23388
imp 23389 89
* 1 23386
+ 23391 127
= 1016 23392
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
imp 23390 23397
imp 23398 89
= 19776 1542
imp 23400 89
all 23401
imp 23402 89
imp 23403 191
= 6441 14185
imp 23405 89
all 23406
imp 23407 89
= 15583 15903
imp 19822 18278
imp 23410 89
imp 23411 89
imp 23409 23412
imp 23413 89
imp 23414 89
all 23415
imp 23416 89
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
all 23421
imp 23422 89
imp 23423 89
all 23424
imp 23425 89
imp 23408 23426
imp 23427 89
imp 23404 23428
imp 23429 89
= 22948 23222
imp 23431 89
all 23432
imp 23433 89
+ 23227 5793
= 1016 23435
imp 23436 89
all 23437
imp 23438 89
imp 23439 89
imp 23434 23440
imp 23441 89
imp 23430 23442
imp 23399 23443
imp 23058 23444
* 1689 1016
s 23446
= 169 23447
imp 23448 89
all 23449
imp 23450 89
* 1 23447
+ 23452 17
= 2101 23453
imp 23454 89
all 23455
imp 23456 89
imp 23457 89
imp 23451 23458
imp 23459 89
+ 15911 1
= 23461 1507
imp 23462 89
all 23463
imp 23464 89
imp 23465 191
= 6568 2365
imp 23467 89
all 23468
imp 23469 89
= 15714 16007
s 22730
= 169 23472
imp 23473 89
all 23474
imp 23475 89
imp 23476 772
all 23477
all 23478
s 19581
* 23480 5
s 23481
= 900 23482
imp 23483 89
all 23484
imp 23485 89
* 1 23482
+ 23487 379
= 17 23488
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
imp 23486 23493
imp 23494 89
imp 23495 89
imp 23479 23496
imp 23497 89
imp 23498 89
imp 748 23499
imp 23500 89
imp 23501 89
all 23502
imp 23503 89
imp 23504 89
all 23505
imp 23506 89
imp 23507 23135
imp 23508 89
imp 23509 89
imp 23471 23510
imp 23511 89
imp 23512 89
all 23513
imp 23514 89
imp 23515 89
all 23516
imp 23517 89
imp 23518 89
all 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
imp 23470 23524
imp 23525 89
imp 23466 23526
imp 23527 89
= 2159 23251
imp 23529 89
all 23530
imp 23531 89
+ 23256 18
= 2101 23533
imp 23534 89
all 23535
imp 23536 89
imp 23537 89
imp 23532 23538
imp 23539 89
imp 23528 23540
imp 23460 23541
imp 23122 23542
all 23543
+ 16015 1
= 23545 112
imp 23546 89
all 23547
imp 23548 89
imp 23549 191
= 113 15792
imp 23551 89
all 23552
imp 23553 89
= 1802 19143
s 22820
= 169 23556
imp 23557 89
all 23558
imp 23559 89
imp 23560 772
all 23561
all 23562
s 19787
* 23564 5
s 23565
= 900 23566
imp 23567 89
all 23568
imp 23569 89
* 1 23566
+ 23571 379
= 17 23572
imp 23573 89
all 23574
imp 23575 89
imp 23576 89
imp 23570 23577
imp 23578 89
imp 23579 89
imp 23563 23580
imp 23581 89
imp 23582 89
imp 748 23583
imp 23584 89
imp 23585 89
all 23586
imp 23587 89
imp 23588 89
all 23589
imp 23590 89
imp 23591 1879
imp 23592 89
imp 23593 89
imp 23555 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 23599 89
all 23600
imp 23601 89
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
all 23606
imp 23607 89
imp 23554 23608
imp 23609 89
imp 23550 23610
imp 23611 89
* 2160 2101
s 23613
= 2159 23614
imp 23615 89
all 23616
imp 23617 89
* 1 23614
+ 23619 18
= 4763 23620
imp 23621 89
all 23622
imp 23623 89
imp 23624 89
imp 23618 23625
imp 23626 89
imp 23612 23627
imp 23294 23628
imp 22808 23629
all 23630
all 23631
spec 23632 937 3810
spec 23544 17 23633
spec 23445 8 23634
mp 23054 23635 23183
mp 23384 23636 3810
imp 22652 3188
imp 14131 3195
imp 23639 89
imp 23640 89
imp 19748 23641
imp 23642 89
imp 23643 89
imp 22658 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
imp 22657 23658
imp 23659 89
imp 23638 23660
imp 23661 89
= 25 0
imp 23403 23663
* 59 3085
= 23665 17
imp 23666 89
imp 998 23667
imp 23668 89
imp 23669 89
imp 15643 23670
imp 23671 89
imp 23672 89
imp 19822 23673
imp 23674 89
imp 23675 89
imp 23409 23676
imp 23677 89
imp 23678 89
all 23679
imp 23680 89
imp 23681 89
all 23682
imp 23683 89
imp 23684 89
all 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
imp 23408 23690
imp 23691 89
imp 23664 23692
imp 23693 89
imp 23101 23694
imp 23662 23695
imp 22723 1492
imp 14436 1575
imp 23698 89
imp 23699 89
imp 22764 23700
imp 23701 89
imp 23702 89
imp 22729 23703
imp 23704 89
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
all 23709
imp 23710 89
imp 23711 89
all 23712
imp 23713 89
imp 23714 89
all 23715
imp 23716 89
imp 22728 23717
imp 23718 89
imp 23697 23719
imp 23720 89
imp 23465 216
imp 15739 1723
imp 23723 89
imp 23724 89
imp 23507 23725
imp 23726 89
imp 23727 89
imp 23471 23728
imp 23729 89
imp 23730 89
all 23731
imp 23732 89
imp 23733 89
all 23734
imp 23735 89
imp 23736 89
all 23737
imp 23738 89
imp 23739 89
all 23740
imp 23741 89
imp 23470 23742
imp 23743 89
imp 23722 23744
imp 23745 89
imp 23156 23746
imp 23721 23747
all 23748
imp 22813 1492
imp 22854 1854
imp 23751 89
imp 23752 89
imp 22819 23753
imp 23754 89
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
imp 23761 89
all 23762
imp 23763 89
imp 23764 89
all 23765
imp 23766 89
imp 22818 23767
imp 23768 89
imp 23750 23769
imp 23770 89
= 22809 298
imp 23772 89
all 23773
imp 23774 89
imp 23775 191
= 680 14177
imp 23777 89
all 23778
imp 23779 89
= 1943 19070
imp 22854 1982
imp 23782 89
imp 23783 89
imp 23781 23784
imp 23785 89
imp 23786 89
all 23787
imp 23788 89
imp 23789 89
all 23790
imp 23791 89
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
all 23796
imp 23797 89
imp 23780 23798
imp 23799 89
imp 23776 23800
imp 23801 89
= 23545 298
imp 23803 89
all 23804
imp 23805 89
imp 23806 216
= 680 15792
imp 23808 89
all 23809
imp 23810 89
= 1943 19143
imp 23591 2041
imp 23813 89
imp 23814 89
imp 23812 23815
imp 23816 89
imp 23817 89
all 23818
imp 23819 89
imp 23820 89
all 23821
imp 23822 89
imp 23823 89
all 23824
imp 23825 89
imp 23826 89
all 23827
imp 23828 89
imp 23811 23829
imp 23830 89
imp 23807 23831
imp 23832 89
imp 23802 23833
imp 23771 23834
all 23835
all 23836
spec 2067 4763 3810
spec 23837 705 23838
spec 23749 5 23839
spec 23696 1 23840
mp 22610 23841 3810
mp 22390 23842 3810
mp 23369 23637 23843
mp 23208 23335 23844
refl 379
law 23846
subst 9062 379 20 23845 23847
+ 1 18
= 23849 23189
= 7 23386
imp 23851 89
all 23852
imp 23853 89
+ 23391 5
= 1016 23855
imp 23856 89
all 23857
imp 23858 89
imp 23859 89
imp 23854 23860
imp 23861 89
= 1 1717
imp 23862 23863
imp 23070 23864
imp 22648 23865
= 1002 22705
imp 23867 89
all 23868
imp 23869 89
+ 22710 534
= 2266 23871
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
imp 23870 23876
imp 23877 89
= 7 23447
imp 23879 89
all 23880
imp 23881 89
+ 23452 5
= 2101 23883
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
imp 23882 23888
imp 23889 89
= 1 5156
imp 23890 23891
imp 22505 23892
imp 23878 23893
all 23894
* 1062 2266
s 23896
= 680 23897
imp 23898 89
all 23899
imp 23900 89
* 1 23897
+ 23902 112
= 6579 23903
imp 23904 89
all 23905
imp 23906 89
imp 23907 89
imp 23901 23908
imp 23909 89
* 2352 2266
s 23911
= 169 23912
imp 23913 89
all 23914
imp 23915 89
* 1 23912
+ 23917 17
= 6579 23918
imp 23919 89
all 23920
imp 23921 89
imp 23922 89
imp 23916 23923
imp 23924 89
* 2352 2101
s 23926
= 7 23927
imp 23928 89
all 23929
imp 23930 89
* 1 23927
+ 23932 5
= 4763 23933
imp 23934 89
all 23935
imp 23936 89
imp 23937 89
imp 23931 23938
imp 23939 89
imp 23940 2489
imp 23925 23941
imp 23910 23942
all 23943
all 23944
= 8501 4763
imp 23946 89
all 23947
imp 23948 89
= 8501 901
imp 23950 89
all 23951
imp 23952 89
= 8580 1542
imp 23954 89
all 23955
imp 23956 89
= 8580 5
imp 23958 89
all 23959
imp 23960 89
imp 22920 23961
imp 23957 23962
= 14406 17
imp 23964 89
all 23965
imp 23966 89
= 14406 5
imp 23968 89
all 23969
imp 23970 89
imp 108 23971
imp 23967 23972
all 23973
spec 125 705 3810
spec 23974 937 23975
spec 23963 2101 23976
spec 102 705 3810
mp 23953 23977 23978
mp 22907 23979 3810
mp 23949 3810 23980
spec 23945 127 23981
spec 23895 112 23982
spec 23866 17 23983
mp 22625 23984 3810
mp 23050 23985 3810
mp 23384 23986 3810
subst 3279 17 1262 23987 4449
+ 1717 18
= 23989 1
+ 112 127
+ 5 23991
+ 1 23992
+ 5793 113
= 23189 1
+ 9983 5052
+ 7257 9983
= 23997 1
+ 1 23991
+ 5 23999
+ 5 113
= 10530 24001
all 24002
spec 34 5 3810
spec 24003 1 24004
spec 32 23991 24005
+ 127 5052
+ 5 24007
+ 379 9983
+ 17 24009
= 24010 25
= 24009 1
+ 1 1262
+ 5 1717
= 24014 8
spec 8682 112 8683
refl 24013
law 24017
subst 24015 1262 23991 24016 24018
+ 379 8
+ 5 3246
= 24020 24021
spec 8760 1 8761
spec 24022 112 24023
subst 24012 24013 23999 24019 24024
refl 24008
law 24026
subst 24011 24007 23999 24025 24027
+ 7257 1
+ 17 3246
= 24029 24030
spec 10532 127 10533
spec 24031 5052 24032
subst 23998 24008 24000 24028 24033
subst 23998 24000 23993 24006 24034
+ 9983 113
+ 7257 5793
= 24037 24029
refl 24036
law 24039
subst 24038 113 5052 10079 24040
+ 1 5793
= 23189 24042
spec 8682 5 8683
refl 23994
law 24045
subst 24043 5793 9983 24044 24046
subst 23995 24036 23996 24041 24047
subst 23995 23996 23993 24035 24048
subst 23190 23994 23993 24049 24046
+ 23991 13
+ 13764 10517
= 24052 1
+ 1 9983
+ 112 24054
+ 5 7257
+ 127 24056
= 24057 1
+ 112 9983
+ 1 24059
+ 127 7257
+ 5 24061
= 24062 8
+ 127 25
+ 17 128
= 24064 24065
all 24022
spec 34 112 3810
spec 24067 5 24068
spec 24066 127 24069
refl 24060
law 24071
subst 24063 24059 23992 24070 24072
spec 24067 1 24068
spec 5030 9983 24074
subst 24058 24060 23993 24073 24075
+ 127 13
+ 112 24077
+ 379 10517
+ 127 24079
= 24080 128
= 24079 1
+ 5 3437
= 24083 8
refl 24042
law 24085
subst 24084 5793 9983 24044 24086
spec 24022 5 24023
subst 24082 24042 24054 24087 24088
refl 24078
law 24090
subst 24081 24077 24054 24089 24091
+ 13764 1
+ 127 3246
= 24093 24094
= 6025 24020
all 24096
spec 23 112 3810
spec 24097 127 24098
spec 24095 13 24099
subst 24053 24078 24055 24092 24100
subst 24053 24055 23993 24076 24101
+ 23991 8
+ 13764 18
= 24104 24093
spec 5863 1 5864
refl 24103
law 24107
subst 24105 8 13 24106 24108
= 23989 23849
+ 1262 8
refl 24111
law 24112
subst 24110 1262 23991 24016 24113
subst 23990 24103 24051 24109 24114
subst 23990 24051 23993 24102 24115
subst 23990 23993 23994 24050 24116
subst 23850 1262 17 23988 24117
subst 23190 20 379 23848 24118
subst 22947 113 527 23188 24119
subst 22431 5793 534 22946 24120
mp 22429 3810 24121
intro 24122
gen 24123
mp 22392 22428 24124
intro 24125
dne 24126
mp 22359 3810 24127
intro 24128
gen 24129
mp 22322 22358 24130
intro 24131
dne 24132
mp 22289 3810 24133
intro 24134
gen 24135
mp 22287 22288 24136
intro 24137
dne 24138
mp 22270 3810 24139
intro 24140
gen 24141
mp 22237 22269 24142
intro 24143
dne 24144
mp 22220 3810 24145
intro 24146
gen 24147
mp 22202 22219 24148
intro 24149
dne 24150
intro 24151
intro 24152
intro 24153
gen 24154
gen 24155
gen 24156
intro 24157
intro 24158
gen 24159
mp 21488 22185 24160
mp 21277 21437 24161
intro 24162
intro 24163
intro 24164
intro 24165
intro 24166
intro 24167
intro 24168
gen 24169
gen 24170
gen 24171
gen 24172
gen 24173
gen 24174
gen 24175
gen 24176
gen 24177
mp 2505 21224 24178
intro 24179
imp 2573 2177
all 24181
all 24182
all 24183
imp 24184 1388
imp 24185 89
imp 24186 89
imp 2085 24187
imp 24188 89
imp 24189 89
all 24190
imp 24191 89
imp 24192 89
all 24193
imp 24194 89
imp 24195 89
all 24196
imp 24197 89
imp 2195 24198
all 24199
= 680 0
imp 24201 89
all 24202
imp 24203 89
imp 24204 2606
all 24205
all 24206
all 24207
imp 24208 1361
imp 24209 89
imp 24210 89
imp 2085 24211
imp 24212 89
imp 24213 89
all 24214
imp 24215 89
imp 24216 89
all 24217
imp 24218 89
imp 24219 89
all 24220
imp 24221 89
ind 2195
imp 5222 191
= 113 527
imp 24225 89
all 24226
imp 24227 89
= 1802 794
imp 3479 1879
imp 24230 89
imp 24231 89
imp 24229 24232
imp 24233 89
imp 24234 89
all 24235
imp 24236 89
imp 24237 89
all 24238
imp 24239 89
imp 24240 89
all 24241
imp 24242 89
imp 24243 89
all 24244
imp 24245 89
imp 24228 24246
imp 24247 89
imp 24224 24248
imp 24249 89
imp 24250 2175
imp 484 24251
imp 24204 24252
all 24253
all 24254
all 24255
imp 2085 89
imp 24256 24257
imp 24258 89
imp 24259 89
imp 2085 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
imp 24265 89
all 24266
imp 24267 89
spec 24220 0 3810
= 0 2078
imp 24270 89
all 24271
imp 24272 89
imp 24273 89
imp 2077 24274
imp 24275 89
= 0 477
imp 24277 89
all 24278
imp 24279 89
imp 24280 89
imp 475 24281
imp 24282 89
= 0 2168
imp 24284 89
all 24285
imp 24286 89
imp 24287 89
imp 2166 24288
imp 24289 89
imp 3581 24290
imp 24283 24291
imp 24204 24292
all 24293
all 24294
all 24295
imp 24276 89
imp 24296 24297
imp 24298 89
imp 24299 89
imp 24276 24300
imp 24301 89
imp 24302 89
all 24303
imp 24304 89
spec 24266 0 3810
* 51 0
s 24307
= 231 24308
imp 24309 89
all 24310
imp 24311 89
* 1 24308
+ 24313 0
= 0 24314
imp 24315 89
all 24316
imp 24317 89
imp 24318 89
imp 24312 24319
imp 24320 89
s 17182
= 169 24322
imp 24323 89
all 24324
imp 24325 89
* 1 24322
+ 24327 17
= 0 24328
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
imp 24326 24333
imp 24334 89
* 2160 0
s 24336
= 2159 24337
imp 24338 89
all 24339
imp 24340 89
* 1 24337
+ 24342 18
= 0 24343
imp 24344 89
all 24345
imp 24346 89
imp 24347 89
imp 24341 24348
imp 24349 89
imp 1900 24350
imp 24335 24351
imp 24204 24352
all 24353
all 24354
all 24355
imp 24321 89
imp 24356 24357
imp 24358 89
imp 24359 89
imp 24321 24360
imp 24361 89
spec 24303 0 3810
= 4329 24308
spec 24310 0 3810
= 4329 1
= 1 24308
= 24308 193
mul0 51
law 24369
refl 24308
law 24371
subst 24368 24307 0 24370 24372
subst 24367 24308 51 24373 24372
subst 24366 51 24308 24374 4333
mp 24364 24365 24375
intro 24376
mp 24312 3810 24377
* 0 24308
+ 24379 0
= 0 24380
spec 24316 0 3810
= 1 24380
= 24380 1
+ 0 0
add0 0
law 24386
= 24380 4396
= 24379 1
* 0 51
spec 49 51 3810
= 24379 48
refl 24379
law 24393
subst 24392 24308 51 24373 24394
subst 24389 24390 0 24391 24395
refl 24380
law 24397
subst 24388 24379 0 24396 24398
subst 24384 24385 0 24387 24399
subst 24383 24380 0 24400 24398
mp 24381 24382 24401
intro 24402
mp 24318 24378 24403
intro 24404
mp 24321 3810 24405
= 680 112
imp 24407 89
all 24408
imp 24409 89
spec 181 17 3810
= 577 0
imp 24412 89
all 24413
imp 24414 89
imp 97 4871
imp 24415 24416
spec 20241 0 20242
spec 24417 17 24418
mp 24204 24419 3810
mp 9124 24420 9129
mp 24410 24411 24421
intro 24422
dne 24423
intro 24424
intro 24425
intro 24426
gen 24427
gen 24428
gen 24429
mp 24356 3810 24430
mp 24321 24431 24405
intro 24432
mp 24359 24406 24433
intro 24434
mp 24362 24363 24435
intro 24436
mp 24305 24306 24437
intro 24438
mp 24268 24269 24439
intro 24440
mp 24222 24223 24441
imp 4849 2175
imp 484 24443
imp 10287 24444
all 24445
all 24446
all 24447
imp 24448 11250
imp 24449 89
imp 24450 89
imp 2085 24451
imp 24452 89
imp 24453 89
all 24454
imp 24455 89
imp 24456 89
all 24457
imp 24458 89
imp 24459 89
all 24460
imp 24461 89
imp 20757 17755
all 24463
all 24464
all 24465
= 680 17693
imp 24467 89
all 24468
imp 24469 89
+ 17698 112
= 17 24471
imp 24472 89
all 24473
imp 24474 89
imp 24475 89
imp 24470 24476
imp 24477 89
imp 24478 89
imp 24466 24479
imp 24480 89
imp 24481 89
imp 2085 24482
imp 24483 89
imp 24484 89
all 24485
imp 24486 89
imp 24487 89
all 24488
imp 24489 89
imp 24490 89
all 24491
imp 24492 89
= 680 1542
imp 24494 89
all 24495
imp 24496 89
imp 24497 17822
all 24498
all 24499
all 24500
imp 20466 89
imp 24501 24502
imp 24503 89
imp 24504 89
imp 2085 24505
imp 24506 89
imp 24507 89
all 24508
imp 24509 89
imp 24510 89
all 24511
imp 24512 89
imp 24513 89
all 24514
imp 24515 89
imp 6928 89
all 24517
imp 5450 89
all 24519
imp 24520 89
spec 2072 127 3810
spec 24521 112 24522
imp 2315 2175
imp 484 24524
imp 2231 24525
all 24526
all 24527
all 24528
= 680 17881
imp 24530 89
all 24531
imp 24532 89
+ 17886 112
= 17 24534
imp 24535 89
all 24536
imp 24537 89
imp 24538 89
imp 24533 24539
imp 24540 89
imp 24541 89
imp 24529 24542
imp 24543 89
imp 24544 89
imp 2085 24545
imp 24546 89
imp 24547 89
all 24548
imp 24549 89
imp 24550 89
all 24551
imp 24552 89
imp 24553 89
all 24554
imp 24555 89
= 7212 17847
imp 24557 89
all 24558
imp 24559 89
+ 17852 1802
= 17 24561
imp 24562 89
all 24563
imp 24564 89
imp 24565 89
imp 24560 24566
imp 24567 89
imp 24568 20471
imp 24569 89
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
all 24574
imp 17876 715
all 24576
all 24577
imp 24578 89
imp 24541 24579
imp 24580 89
imp 24581 89
all 24582
imp 24583 89
imp 24584 89
all 24585
imp 24586 89
imp 803 340
imp 698 24588
all 24589
all 24590
imp 24591 89
imp 694 24592
imp 24593 89
imp 24594 89
all 24595
imp 24596 89
imp 24597 89
all 24598
imp 24599 89
all 24600
= 929 707
imp 24602 89
all 24603
imp 24604 89
imp 24605 89
imp 704 24606
imp 24607 89
imp 24608 340
imp 698 24609
all 24610
all 24611
imp 24612 89
imp 694 24613
imp 24614 89
imp 24615 89
all 24616
imp 24617 89
imp 24618 89
all 24619
imp 24620 89
all 24621
all 24622
spec 730 17 3810
spec 24623 5 24624
spec 24601 576 24625
spec 24587 113 24626
imp 20033 19971
all 24628
all 24629
all 24630
= 680 1954
imp 24632 89
all 24633
imp 24634 89
+ 1959 112
= 17 24636
imp 24637 89
all 24638
imp 24639 89
imp 24640 89
imp 24635 24641
imp 24642 89
imp 24643 89
imp 24631 24644
imp 24645 89
imp 24646 89
imp 2085 24647
imp 24648 89
imp 24649 89
all 24650
imp 24651 89
imp 24652 89
all 24653
imp 24654 89
imp 24655 89
all 24656
imp 24657 89
imp 19969 20005
all 24659
all 24660
all 24661
imp 24662 19988
imp 24663 89
imp 24664 89
imp 2085 24665
imp 24666 89
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
all 24671
imp 24672 89
imp 24673 89
all 24674
imp 24675 89
= 7553 1954
imp 24677 89
all 24678
imp 24679 89
+ 1959 3453
= 17 24681
imp 24682 89
all 24683
imp 24684 89
imp 24685 89
imp 24680 24686
imp 24687 89
imp 24688 89
imp 24631 24689
imp 24690 89
imp 24691 89
imp 2085 24692
imp 24693 89
imp 24694 89
all 24695
imp 24696 89
imp 24697 89
all 24698
imp 24699 89
spec 24674 3437 3810
= 112 2078
imp 24702 89
all 24703
imp 24704 89
imp 24705 89
imp 2077 24706
imp 24707 89
= 527 2168
imp 24709 89
all 24710
imp 24711 89
imp 24712 89
imp 2166 24713
imp 24714 89
imp 2315 24715
imp 13167 24716
imp 2231 24717
all 24718
all 24719
all 24720
= 7226 17881
imp 24722 89
all 24723
imp 24724 89
+ 17886 7130
= 112 24726
imp 24727 89
all 24728
imp 24729 89
imp 24730 89
imp 24725 24731
imp 24732 89
imp 24733 89
imp 24721 24734
imp 24735 89
imp 24736 89
imp 24708 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
spec 24698 5 3810
imp 24568 89
imp 24501 24744
imp 24745 89
imp 24746 89
imp 2085 24747
imp 24748 89
spec 24740 1 3810
= 231 937
imp 24751 89
all 24752
imp 24753 89
= 7 18470
imp 24755 89
all 24756
imp 24757 89
+ 18475 5
= 527 24759
imp 24760 89
all 24761
imp 24762 89
imp 24763 89
imp 24758 24764
imp 24765 89
imp 24766 13129
imp 24754 24767
spec 20469 0 3810
spec 24768 0 24769
spec 235 527 3810
mp 20615 24770 24771
mp 2227 24772 3810
mp 2085 3810 24773
= 17 794
imp 24775 89
= 680 929
imp 24777 89
all 24778
imp 24779 89
= 20658 1542
imp 24781 89
all 24782
imp 24783 89
= 2004 1507
imp 24785 89
all 24786
imp 24787 89
* 855 379
s 24789
= 7 24790
imp 24791 89
all 24792
imp 24793 89
* 1 24790
+ 24795 5
= 527 24796
imp 24797 89
all 24798
imp 24799 89
imp 24800 89
imp 24794 24801
imp 24802 89
imp 21269 24803
imp 24788 24804
imp 20775 543
imp 1614 24806
all 24807
spec 24808 168 3810
spec 24805 8 24809
= 2004 6
imp 24811 89
all 24812
imp 24813 89
imp 4871 24814
spec 175 168 3810
spec 24815 794 24816
mp 24780 24817 3810
mp 24784 24810 24818
* 576 705
s 24820
= 680 24821
imp 24822 89
all 24823
imp 24824 89
* 1 24821
+ 24826 112
= 794 24827
imp 24828 89
all 24829
imp 24830 89
imp 24831 89
imp 24825 24832
imp 24833 89
= 20130 21256
imp 24835 89
all 24836
imp 24837 89
+ 21261 135
= 794 24839
imp 24840 89
all 24841
imp 24842 89
imp 24843 89
imp 24838 24844
imp 24845 89
imp 20129 24846
imp 24834 24847
imp 7918 24848
= 900 1061
imp 24850 89
all 24851
imp 24852 89
* 578 794
s 24854
= 169 24855
imp 24856 89
all 24857
imp 24858 89
* 1 24855
+ 24860 17
= 929 24861
imp 24862 89
all 24863
imp 24864 89
imp 24865 89
imp 24859 24866
imp 24867 89
* 1674 794
s 24869
= 2159 24870
imp 24871 89
all 24872
imp 24873 89
* 1 24870
+ 24875 18
= 929 24876
imp 24877 89
all 24878
imp 24879 89
imp 24880 89
imp 24874 24881
imp 24882 89
imp 20198 24883
imp 24868 24884
imp 24853 24885
all 24886
= 680 1024
imp 24888 89
all 24889
imp 24890 89
imp 18771 18680
imp 18634 24892
imp 24891 24893
all 24894
all 24895
spec 24896 17 3810
spec 24887 5 24897
spec 24849 1 24898
mp 24780 24899 3810
all 24808
imp 20798 714
imp 1685 24902
all 24903
all 24904
= 577 1507
imp 24906 89
all 24907
imp 24908 89
* 576 379
s 24910
= 7 24911
imp 24912 89
all 24913
imp 24914 89
* 1 24911
+ 24916 5
= 527 24917
imp 24918 89
all 24919
imp 24920 89
imp 24921 89
imp 24915 24922
imp 24923 89
= 7 24821
imp 24925 89
all 24926
imp 24927 89
+ 24826 5
= 794 24929
imp 24930 89
all 24931
imp 24932 89
imp 24933 89
imp 24928 24934
imp 24935 89
imp 24924 24936
imp 24909 24937
imp 24905 24938
imp 20822 803
imp 8230 24940
all 24941
all 24942
imp 543 20775
imp 1614 24944
imp 24943 24945
all 24946
imp 20861 20775
imp 526 24948
all 24949
all 24950
imp 714 20798
imp 811 24952
imp 24951 24953
all 24954
all 24955
= 892 536
imp 24957 89
all 24958
imp 24959 89
imp 24960 89
imp 533 24961
imp 24962 89
imp 22252 24963
imp 526 24964
all 24965
all 24966
= 794 658
imp 24968 89
all 24969
imp 24970 89
imp 24971 89
imp 656 24972
imp 24973 89
imp 24974 20822
imp 811 24975
imp 24967 24976
all 24977
all 24978
all 24979
* 168 1053
s 24981
= 7 24982
imp 24983 89
all 24984
imp 24985 89
* 1 24982
+ 24987 5
= 1016 24988
imp 24989 89
all 24990
imp 24991 89
imp 24992 89
imp 24986 24993
imp 24994 89
imp 24995 543
imp 526 24996
all 24997
all 24998
imp 818 20861
imp 811 25000
imp 24999 25001
all 25002
all 25003
all 25004
all 25005
= 2101 796
imp 25007 89
all 25008
imp 25009 89
imp 25010 89
imp 793 25011
imp 25012 89
imp 25013 543
imp 526 25014
all 25015
all 25016
= 1053 536
imp 25018 89
all 25019
imp 25020 89
imp 25021 89
imp 533 25022
imp 25023 89
imp 818 25024
imp 811 25025
imp 25017 25026
all 25027
all 25028
all 25029
all 25030
all 25031
spec 827 534 3810
spec 25032 527 25033
spec 25006 127 25034
spec 24980 112 25035
spec 24956 901 25036
spec 24947 17 25037
spec 24939 5 25038
mp 24901 25039 3810
mp 24497 25040 3810
mp 484 25041 3810
mp 2351 24900 25042
mp 17820 25043 3810
mp 2436 24819 25044
intro 25045
imp 9241 4871
imp 650 25047
spec 210 17 3810
spec 25048 794 25049
imp 9435 650
spec 267 17 3810
spec 25051 794 25052
mp 24497 25053 3810
mp 17731 25050 25054
mp 24776 25055 3810
mp 24780 25046 25056
mp 2175 3810 25057
intro 25058
* 20932 379
s 25060
= 5802 25061
imp 25062 89
all 25063
imp 25064 89
* 1 25061
+ 25066 5800
= 527 25067
imp 25068 89
all 25069
imp 25070 89
imp 25071 89
imp 25065 25072
imp 25073 89
subst 3279 17 794 3810 4449
s 10517
+ 25076 1
= 25077 18846
imp 25078 89
all 25079
imp 25080 89
+ 18851 10517
= 527 25082
imp 25083 89
all 25084
imp 25085 89
imp 25086 89
imp 25081 25087
imp 25088 89
* 1542 127
s 25090
= 169 25091
imp 25092 89
all 25093
imp 25094 89
* 1 25091
+ 25096 17
= 379 25097
imp 25098 89
all 25099
imp 25100 89
imp 25101 89
imp 25095 25102
imp 25103 89
= 4752 25091
imp 25105 89
all 25106
imp 25107 89
+ 25096 794
= 379 25109
imp 25110 89
all 25111
imp 25112 89
imp 25113 89
imp 25108 25114
imp 25115 89
* 1507 379
s 25117
= 6441 25118
imp 25119 89
all 25120
imp 25121 89
* 1 25118
+ 25123 929
= 527 25124
imp 25125 89
all 25126
imp 25127 89
imp 25128 89
imp 25122 25129
imp 25130 89
= 7 25118
imp 25132 89
all 25133
imp 25134 89
+ 25123 5
= 527 25136
imp 25137 89
all 25138
imp 25139 89
imp 25140 89
imp 25135 25141
imp 25142 89
= 794 1
imp 25143 25144
imp 25131 25145
* 1062 527
s 25147
= 169 25148
imp 25149 89
all 25150
imp 25151 89
* 1 25148
+ 25153 17
= 534 25154
imp 25155 89
all 25156
imp 25157 89
imp 25158 89
imp 25152 25159
imp 25160 89
= 7 25148
imp 25162 89
all 25163
imp 25164 89
+ 25153 5
= 534 25166
imp 25167 89
all 25168
imp 25169 89
imp 25170 89
imp 25165 25171
imp 25172 89
imp 25173 104
imp 25161 25174
all 25175
= 7 2338
imp 25177 89
all 25178
imp 25179 89
+ 2343 5
= 705 25181
imp 25182 89
all 25183
imp 25184 89
imp 25185 89
imp 25180 25186
imp 25187 89
imp 25188 104
imp 2351 25189
all 25190
all 25191
= 794 477
imp 25193 89
all 25194
imp 25195 89
imp 25196 89
imp 475 25197
imp 25198 89
= 794 632
imp 25200 89
all 25201
imp 25202 89
imp 25203 89
imp 631 25204
imp 25205 89
imp 25206 104
imp 25199 25207
all 25208
all 25209
all 25210
spec 645 127 3810
spec 25211 112 25212
spec 25192 794 25213
spec 25176 705 25214
spec 25146 5 25215
* 1542 534
s 25217
= 4752 25218
imp 25219 89
all 25220
imp 25221 89
* 1 25218
+ 25223 794
= 705 25224
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
imp 25222 25229
imp 25230 89
= 6568 1507
imp 25232 89
all 25233
imp 25234 89
* 1507 705
s 25236
= 7 25237
imp 25238 89
all 25239
imp 25240 89
* 1 25237
+ 25242 5
= 794 25243
imp 25244 89
all 25245
imp 25246 89
imp 25247 89
imp 25241 25248
imp 25249 89
imp 25250 25143
imp 25235 25251
spec 24808 794 3810
spec 25252 705 25253
spec 92 901 3810
mp 18269 25254 25255
mp 25231 25256 3810
mp 25116 25216 25257
s 9516
= 680 25259
imp 25260 89
all 25261
imp 25262 89
* 1 25259
+ 25264 112
= 527 25265
imp 25266 89
all 25267
imp 25268 89
imp 25269 89
imp 25263 25270
imp 25271 89
subst 25272 17 794 3810 3810
mp 25104 25258 25273
+ 929 5
s 25275
+ 25276 1
= 25277 18846
imp 25278 89
all 25279
imp 25280 89
+ 18851 25275
= 527 25282
imp 25283 89
all 25284
imp 25285 89
imp 25286 89
imp 25281 25287
imp 25288 89
imp 14362 191
imp 6614 22661
imp 25291 89
imp 25292 89
imp 14368 25293
imp 25294 89
imp 25295 89
all 25296
imp 25297 89
imp 25298 89
all 25299
imp 25300 89
imp 25301 89
all 25302
imp 25303 89
imp 25304 89
all 25305
imp 25306 89
imp 14367 25307
imp 25308 89
imp 25290 25309
imp 25310 89
imp 14362 7419
imp 14131 13919
imp 25313 89
imp 25314 89
imp 6614 25315
imp 25316 89
imp 25317 89
imp 14368 25318
imp 25319 89
imp 25320 89
all 25321
imp 25322 89
imp 25323 89
all 25324
imp 25325 89
imp 25326 89
all 25327
imp 25328 89
imp 25329 89
all 25330
imp 25331 89
imp 14367 25332
imp 25333 89
imp 25312 25334
imp 25335 89
imp 14404 7538
imp 14436 13991
imp 25338 89
imp 25339 89
imp 2294 25340
imp 25341 89
imp 25342 89
imp 14412 25343
imp 25344 89
imp 25345 89
all 25346
imp 25347 89
imp 25348 89
all 25349
imp 25350 89
imp 25351 89
all 25352
imp 25353 89
imp 25354 89
all 25355
imp 25356 89
imp 14410 25357
imp 25358 89
imp 25337 25359
imp 25360 89
imp 14404 191
imp 2294 22767
imp 25363 89
imp 25364 89
imp 14412 25365
imp 25366 89
imp 25367 89
all 25368
imp 25369 89
imp 25370 89
all 25371
imp 25372 89
imp 25373 89
all 25374
imp 25375 89
imp 25376 89
all 25377
imp 25378 89
imp 14410 25379
imp 25380 89
imp 25362 25381
imp 25382 89
imp 25383 8680
imp 25361 25384
imp 16445 1492
imp 16478 1575
imp 25387 89
imp 25388 89
imp 14212 25389
imp 25390 89
imp 25391 89
imp 16454 25392
imp 25393 89
imp 25394 89
all 25395
imp 25396 89
imp 25397 89
all 25398
imp 25399 89
imp 25400 89
all 25401
imp 25402 89
imp 25403 89
all 25404
imp 25405 89
imp 16452 25406
imp 25407 89
imp 25386 25408
imp 25409 89
imp 16445 191
imp 16478 1649
imp 25412 89
imp 25413 89
imp 14212 25414
imp 25415 89
imp 25416 89
imp 16454 25417
imp 25418 89
imp 25419 89
all 25420
imp 25421 89
imp 25422 89
all 25423
imp 25424 89
imp 25425 89
all 25426
imp 25427 89
imp 25428 89
all 25429
imp 25430 89
imp 16452 25431
imp 25432 89
imp 25411 25433
imp 25434 89
imp 25435 104
imp 25410 25436
all 25437
imp 18744 1492
imp 16563 1854
imp 25440 89
imp 25441 89
imp 18750 25442
imp 25443 89
imp 25444 89
all 25445
imp 25446 89
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
all 25451
imp 25452 89
imp 25453 89
all 25454
imp 25455 89
imp 18749 25456
imp 25457 89
imp 25439 25458
imp 25459 89
imp 18771 104
imp 25460 25461
all 25462
all 25463
spec 1905 929 3810
spec 25464 794 25465
spec 25438 379 25466
spec 25385 1 25467
mp 25336 25468 3810
imp 20232 1492
= 8 1061
imp 25471 89
all 25472
imp 25473 89
= 1262 1016
imp 2294 6998
imp 25476 89
imp 25477 89
imp 25475 25478
imp 25479 89
imp 25480 89
all 25481
imp 25482 89
imp 25483 89
all 25484
imp 25485 89
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
all 25490
imp 25491 89
imp 25474 25492
imp 25493 89
imp 25470 25494
imp 25495 89
subst 25496 17 794 3810 3810
mp 25311 25469 25497
subst 25289 379 1 25498 3810
subst 25089 705 5 25274 25499
subst 25074 794 17 25075 25500
mp 2175 3810 25501
intro 25502
mp 24776 25059 25503
intro 25504
dne 25505
intro 25506
intro 25507
intro 25508
gen 25509
gen 25510
gen 25511
mp 24501 3810 25512
mp 24568 25513 3810
intro 25514
mp 24746 24774 25515
intro 25516
mp 24749 24750 25517
intro 25518
mp 24742 24743 25519
intro 25520
mp 24700 24701 25521
intro 25522
intro 25523
mp 20470 3810 3810
intro 25525
intro 25526
mp 24569 3810 25527
intro 25528
dne 25529
mp 20470 25524 25530
intro 25531
mp 24568 3810 3810
intro 25533
intro 25534
mp 24569 3810 25535
intro 25536
dne 25537
mp 24568 25532 25538
intro 25539
mp 24570 25540 3810
mp 24676 3810 25541
intro 25542
gen 25543
mp 24572 3810 25544
intro 25545
dne 25546
mp 24658 3810 25547
intro 25548
gen 25549
mp 24575 24627 25550
intro 25551
dne 25552
mp 24556 3810 25553
intro 25554
gen 25555
mp 24518 24523 25556
intro 25557
dne 25558
intro 25559
mp 2182 3810 21179
intro 25561
dne 25562
mp 694 25560 25563
intro 25564
mp 2181 3810 3810
intro 25566
intro 25567
mp 2182 3810 25568
intro 25569
dne 25570
mp 2181 25565 25571
intro 25572
mp 2183 3810 3810
intro 25574
intro 25575
mp 2185 3810 25576
intro 25577
dne 25578
mp 2183 25573 25579
intro 25580
mp 2185 3810 17636
intro 25582
dne 25583
mp 2085 25581 25584
intro 25585
mp 2186 25586 3810
mp 24516 3810 25587
intro 25588
gen 25589
mp 2188 3810 25590
intro 25591
dne 25592
mp 24493 3810 25593
intro 25594
gen 25595
mp 2191 3810 25596
intro 25597
dne 25598
mp 24462 3810 25599
intro 25600
gen 25601
mp 2194 3810 25602
intro 25603
dne 25604
intro 25605
gen 25606
mp 24200 24442 25607
gen 25608
mp 2197 24180 25609
intro 25610
= 20658 17
imp 25612 89
all 25613
imp 25614 89
imp 25615 191
= 25 298
imp 25617 89
all 25618
imp 25619 89
= 890 844
= 900 1954
imp 25622 89
all 25623
imp 25624 89
+ 1959 379
= 17 25626
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
imp 25625 25631
imp 25632 89
imp 25633 89
imp 1951 25634
imp 25635 89
imp 25636 89
imp 748 25637
imp 25638 89
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
all 25643
imp 25644 89
imp 25645 1766
imp 25646 89
imp 25647 89
imp 25621 25648
imp 25649 89
imp 25650 89
all 25651
imp 25652 89
imp 25653 89
all 25654
imp 25655 89
imp 25656 89
all 25657
imp 25658 89
imp 25659 89
all 25660
imp 25661 89
imp 25620 25662
imp 25663 89
imp 25616 25664
imp 25665 89
imp 25666 89
all 25667
imp 25668 89
all 25669
imp 2072 25670
all 25671
imp 240 191
imp 23663 89
all 25674
imp 25675 89
= 890 0
imp 17322 1766
imp 25678 89
imp 25679 89
imp 25677 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
imp 25685 89
all 25686
imp 25687 89
imp 25688 89
all 25689
imp 25690 89
imp 25691 89
all 25692
imp 25693 89
imp 25676 25694
imp 25695 89
imp 25673 25696
imp 25697 89
imp 25698 89
all 25699
imp 25700 89
all 25701
ind 2072
imp 244 1260
imp 216 89
all 25705
imp 25706 89
= 1262 0
imp 17322 1320
imp 25709 89
imp 25710 89
imp 25708 25711
imp 25712 89
imp 25713 89
all 25714
imp 25715 89
imp 25716 89
all 25717
imp 25718 89
imp 25719 89
all 25720
imp 25721 89
imp 25722 89
all 25723
imp 25724 89
imp 25707 25725
imp 25726 89
imp 25704 25727
imp 25728 89
spec 25699 0 3810
imp 244 25729
spec 1343 0 3810
spec 25731 1 25732
mp 244 25733 9664
mp 25729 25730 25734
intro 25735
mp 25701 3810 25736
intro 25737
imp 244 1136
imp 17322 1911
imp 25740 89
imp 25741 89
imp 25708 25742
imp 25743 89
imp 25744 89
all 25745
imp 25746 89
imp 25747 89
all 25748
imp 25749 89
imp 25750 89
all 25751
imp 25752 89
imp 25753 89
all 25754
imp 25755 89
imp 25707 25756
imp 25757 89
imp 25739 25758
imp 25759 89
spec 25699 51 3810
subst 25760 0 1 9722 17602
mp 25760 25761 25762
intro 25763
mp 25701 3810 25764
intro 25765
mp 192 25738 25766
intro 25767
dne 25768
gen 25769
mp 25702 25703 25770
spec 198 1 3810
mp 192 25772 3810
= 2004 112
imp 25774 89
all 25775
imp 25776 89
imp 25777 191
= 113 576
imp 25779 89
all 25780
imp 25781 89
= 1802 1001
imp 2038 1879
imp 25784 89
imp 25785 89
imp 25783 25786
imp 25787 89
imp 25788 89
all 25789
imp 25790 89
imp 25791 89
all 25792
imp 25793 89
imp 25794 89
all 25795
imp 25796 89
imp 25797 89
all 25798
imp 25799 89
imp 25782 25800
imp 25801 89
imp 25778 25802
imp 25803 89
imp 25804 89
all 25805
imp 25806 89
imp 2843 89
all 25808
imp 20238 191
= 25 379
imp 25811 89
all 25812
imp 25813 89
= 890 705
imp 1534 1766
imp 25816 89
imp 25817 89
imp 25815 25818
imp 25819 89
imp 25820 89
all 25821
imp 25822 89
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
all 25827
imp 25828 89
imp 25829 89
all 25830
imp 25831 89
imp 25814 25832
imp 25833 89
imp 25810 25834
imp 25835 89
imp 25836 89
all 25837
imp 25838 89
spec 25839 1 3810
= 1675 127
imp 25841 89
all 25842
imp 25843 89
imp 25844 191
= 128 578
imp 25846 89
all 25847
imp 25848 89
= 1498 937
imp 1716 3761
imp 25851 89
imp 25852 89
imp 25850 25853
imp 25854 89
imp 25855 89
all 25856
imp 25857 89
imp 25858 89
all 25859
imp 25860 89
imp 25861 89
all 25862
imp 25863 89
imp 25864 89
all 25865
imp 25866 89
imp 25849 25867
imp 25868 89
imp 25845 25869
imp 25870 89
imp 25871 89
all 25872
imp 25873 89
= 900 298
imp 25875 89
all 25876
imp 25877 89
imp 25878 191
= 1943 705
imp 1534 1982
imp 25881 89
imp 25882 89
imp 25880 25883
imp 25884 89
imp 25885 89
all 25886
imp 25887 89
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
all 25892
imp 25893 89
imp 25894 89
all 25895
imp 25896 89
imp 3320 25897
imp 25898 89
imp 25879 25899
imp 25900 89
imp 25901 89
all 25902
imp 5360 89
all 25904
imp 25905 89
spec 25906 6 3810
= 10150 379
imp 25908 89
all 25909
imp 25910 89
imp 25911 191
= 3246 844
imp 25913 89
all 25914
imp 25915 89
= 3614 901
imp 10184 3947
imp 25918 89
imp 25919 89
imp 25917 25920
imp 25921 89
imp 25922 89
all 25923
imp 25924 89
imp 25925 89
all 25926
imp 25927 89
imp 25928 89
all 25929
imp 25930 89
imp 25931 89
all 25932
imp 25933 89
imp 25916 25934
imp 25935 89
imp 25912 25936
imp 25937 89
imp 25938 89
all 25939
imp 25940 89
imp 25844 216
imp 1569 1723
imp 25943 89
imp 25944 89
imp 1716 25945
imp 25946 89
imp 25947 89
imp 25850 25948
imp 25949 89
imp 25950 89
all 25951
imp 25952 89
imp 25953 89
all 25954
imp 25955 89
imp 25956 89
all 25957
imp 25958 89
imp 25959 89
all 25960
imp 25961 89
imp 25849 25962
imp 25963 89
imp 25942 25964
imp 25965 89
spec 25939 8 3810
= 10150 5
imp 25968 89
all 25969
imp 25970 89
imp 25971 10094
= 8 844
imp 25973 89
all 25974
imp 25975 89
= 1262 901
imp 1311 10102
imp 25978 89
imp 25979 89
imp 10184 25980
imp 25981 89
imp 25982 89
imp 25977 25983
imp 25984 89
imp 25985 89
all 25986
imp 25987 89
imp 25988 89
all 25989
imp 25990 89
imp 25991 89
all 25992
imp 25993 89
imp 25994 89
all 25995
imp 25996 89
imp 25976 25997
imp 25998 89
imp 25972 25999
imp 26000 89
subst 8965 112 168 3810 18382
= 3443 576
imp 26003 89
all 26004
imp 26005 89
imp 26006 191
= 577 527
imp 26008 89
all 26009
imp 26010 89
= 1609 794
imp 3479 1652
imp 26013 89
imp 26014 89
imp 26012 26015
imp 26016 89
imp 26017 89
all 26018
imp 26019 89
imp 26020 89
all 26021
imp 26022 89
imp 26023 89
all 26024
imp 26025 89
imp 26026 89
all 26027
imp 26028 89
imp 26011 26029
imp 26030 89
imp 26007 26031
imp 26032 89
= 10150 576
imp 26034 89
all 26035
imp 26036 89
imp 26037 23663
= 577 844
imp 26039 89
all 26040
imp 26041 89
= 1609 901
imp 1645 23670
imp 26044 89
imp 26045 89
imp 10184 26046
imp 26047 89
imp 26048 89
imp 26043 26049
imp 26050 89
imp 26051 89
all 26052
imp 26053 89
imp 26054 89
all 26055
imp 26056 89
imp 26057 89
all 26058
imp 26059 89
imp 26060 89
all 26061
imp 26062 89
imp 26042 26063
imp 26064 89
imp 26038 26065
imp 26066 89
imp 26033 26067
imp 13739 26068
imp 4660 1492
imp 1052 13403
imp 26071 89
imp 26072 89
imp 4666 26073
imp 26074 89
imp 26075 89
all 26076
imp 26077 89
imp 26078 89
all 26079
imp 26080 89
imp 26081 89
all 26082
imp 26083 89
imp 26084 89
all 26085
imp 26086 89
imp 4665 26087
imp 26088 89
imp 26070 26089
imp 26090 89
= 1002 578
imp 26092 89
all 26093
imp 26094 89
imp 26095 191
= 900 534
imp 26097 89
all 26098
imp 26099 89
= 8148 929
imp 1052 10187
imp 26102 89
imp 26103 89
imp 26101 26104
imp 26105 89
imp 26106 89
all 26107
imp 26108 89
imp 26109 89
all 26110
imp 26111 89
imp 26112 89
all 26113
imp 26114 89
imp 26115 89
all 26116
imp 26117 89
imp 26100 26118
imp 26119 89
imp 26096 26120
imp 26121 89
= 10214 578
imp 26123 89
all 26124
imp 26125 89
imp 26126 216
= 900 1001
imp 26128 89
all 26129
imp 26130 89
= 8148 1542
imp 8173 1723
imp 26133 89
imp 26134 89
imp 10248 26135
imp 26136 89
imp 26137 89
imp 26132 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
imp 26143 89
all 26144
imp 26145 89
imp 26146 89
all 26147
imp 26148 89
imp 26149 89
all 26150
imp 26151 89
imp 26131 26152
imp 26153 89
imp 26127 26154
imp 26155 89
imp 26122 26156
imp 26091 26157
all 26158
spec 10502 17 10503
spec 26159 5 26160
spec 26069 1 26161
mp 4513 26162 3810
mp 25901 26163 3810
subst 26001 168 112 26002 26164
mp 25966 25967 26165
intro 26166
mp 25941 3810 26167
intro 26168
gen 26169
mp 25903 25907 26170
intro 26171
dne 26172
mp 25874 3810 26173
intro 26174
gen 26175
mp 25809 25840 26176
intro 26177
dne 26178
mp 25807 3810 26179
intro 26180
gen 26181
mp 196 25773 26182
intro 26183
dne 26184
mp 25669 3810 26185
intro 26186
= 20653 5
imp 26188 89
all 26189
imp 26190 89
imp 26191 1136
= 8 168
imp 26193 89
all 26194
imp 26195 89
= 1262 578
imp 17876 772
all 26198
all 26199
= 900 17881
imp 26201 89
all 26202
imp 26203 89
+ 17886 379
= 17 26205
imp 26206 89
all 26207
imp 26208 89
imp 26209 89
imp 26204 26210
imp 26211 89
imp 26212 89
imp 26200 26213
imp 26214 89
imp 26215 89
imp 748 26216
imp 26217 89
imp 26218 89
all 26219
imp 26220 89
imp 26221 89
all 26222
imp 26223 89
imp 26224 1911
imp 26225 89
imp 26226 89
imp 26197 26227
imp 26228 89
imp 26229 89
all 26230
imp 26231 89
imp 26232 89
all 26233
imp 26234 89
imp 26235 89
all 26236
imp 26237 89
imp 26238 89
all 26239
imp 26240 89
imp 26196 26241
imp 26242 89
imp 26192 26243
imp 26244 89
spec 25667 51 3810
= 20658 5
imp 26247 89
all 26248
imp 26249 89
imp 26250 1136
= 8 298
imp 26252 89
all 26253
imp 26254 89
= 1262 844
imp 25645 1911
imp 26257 89
imp 26258 89
imp 26256 26259
imp 26260 89
imp 26261 89
all 26262
imp 26263 89
imp 26264 89
all 26265
imp 26266 89
imp 26267 89
all 26268
imp 26269 89
imp 26270 89
all 26271
imp 26272 89
imp 26255 26273
imp 26274 89
imp 26251 26275
imp 26276 89
spec 1227 6 3810
subst 26277 0 1 9722 26278
mp 26245 26246 26279
intro 26280
mp 25669 3810 26281
intro 26282
mp 192 26187 26283
intro 26284
dne 26285
gen 26286
intro 26287
gen 26288
mp 25672 25771 26289
mp 2073 25611 26290
intro 26291
= 112 17
imp 26293 89
= 17 112
imp 26295 89
spec 25048 112 25049
mp 1801 26297 14779
subst 3279 17 112 3810 4449
mp 26293 3810 26299
intro 26300
mp 26296 26298 26301
+ 576 5
= 26303 379
imp 26304 10399
= 5209 527
imp 26306 10448
all 26307
= 5223 534
imp 6407 1492
imp 2136 5557
imp 26311 89
imp 26312 89
imp 6413 26313
imp 26314 89
imp 26315 89
all 26316
imp 26317 89
imp 26318 89
all 26319
imp 26320 89
imp 26321 89
all 26322
imp 26323 89
imp 26324 89
all 26325
imp 26326 89
imp 6412 26327
imp 26328 89
imp 26310 26329
imp 26330 89
imp 8322 191
imp 8360 1649
imp 26333 89
imp 26334 89
imp 2136 26335
imp 26336 89
imp 26337 89
imp 8325 26338
imp 26339 89
imp 26340 89
all 26341
imp 26342 89
imp 26343 89
all 26344
imp 26345 89
imp 26346 89
all 26347
imp 26348 89
imp 26349 89
all 26350
imp 26351 89
imp 5367 26352
imp 26353 89
imp 26332 26354
imp 26355 89
= 10278 1001
imp 26357 89
all 26358
imp 26359 89
imp 26360 216
= 1002 937
imp 26362 89
all 26363
imp 26364 89
= 8324 1507
imp 8360 1723
imp 26367 89
imp 26368 89
imp 10312 26369
imp 26370 89
imp 26371 89
imp 26366 26372
imp 26373 89
imp 26374 89
all 26375
imp 26376 89
imp 26377 89
all 26378
imp 26379 89
imp 26380 89
all 26381
imp 26382 89
imp 26383 89
all 26384
imp 26385 89
imp 26365 26386
imp 26387 89
imp 26361 26388
imp 26389 89
imp 26356 26390
imp 26331 26391
imp 26309 26392
all 26393
all 26394
= 1486 705
= 4752 576
imp 26397 89
all 26398
imp 26399 89
imp 26400 191
= 577 794
imp 26402 89
all 26403
imp 26404 89
= 1609 1061
imp 4797 1652
imp 26407 89
imp 26408 89
imp 26406 26409
imp 26410 89
imp 26411 89
all 26412
imp 26413 89
imp 26414 89
all 26415
imp 26416 89
imp 26417 89
all 26418
imp 26419 89
imp 26420 89
all 26421
imp 26422 89
imp 26405 26423
imp 26424 89
imp 26401 26425
imp 26426 89
= 15371 576
imp 26428 89
all 26429
imp 26430 89
imp 26431 216
= 577 901
imp 26433 89
all 26434
imp 26435 89
= 1609 1062
imp 15416 1726
imp 26438 89
imp 26439 89
imp 26437 26440
imp 26441 89
imp 26442 89
all 26443
imp 26444 89
imp 26445 89
all 26446
imp 26447 89
imp 26448 89
all 26449
imp 26450 89
imp 26451 89
all 26452
imp 26453 89
imp 26436 26454
imp 26455 89
imp 26432 26456
imp 26457 89
imp 26427 26458
imp 4818 26459
imp 26396 26460
all 26461
all 26462
all 26463
spec 1754 127 3810
spec 26464 112 26465
spec 26395 1 26466
spec 26308 17 26467
spec 26305 5 26468
mp 1939 26469 3810
mp 3219 26470 3810
mp 3244 26471 3810
mp 10126 3810 26472
intro 26473
gen 26474
mp 1941 26302 26475
intro 26476
dne 26477
mp 2062 3810 26478
intro 26479
= 13 51
imp 24410 1136
= 1802 527
imp 1851 1203
imp 26484 89
imp 26485 89
imp 928 26486
imp 26487 89
imp 26488 89
imp 26483 26489
imp 26490 89
imp 26491 89
all 26492
imp 26493 89
imp 26494 89
all 26495
imp 26496 89
imp 26497 89
all 26498
imp 26499 89
imp 26500 89
all 26501
imp 26502 89
imp 8609 26503
imp 26504 89
imp 26482 26505
imp 26506 89
imp 24410 1492
imp 928 1854
imp 26509 89
imp 26510 89
imp 26483 26511
imp 26512 89
imp 26513 89
all 26514
imp 26515 89
imp 26516 89
all 26517
imp 26518 89
imp 26519 89
all 26520
imp 26521 89
imp 26522 89
all 26523
imp 26524 89
imp 8609 26525
imp 26526 89
imp 26508 26527
imp 26528 89
= 577 127
imp 26530 89
all 26531
imp 26532 89
imp 26533 3188
= 1498 534
imp 1827 3198
imp 26536 89
imp 26537 89
imp 26535 26538
imp 26539 89
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
all 26544
imp 26545 89
imp 26546 89
all 26547
imp 26548 89
imp 26549 89
all 26550
imp 26551 89
imp 8613 26552
imp 26553 89
imp 26534 26554
imp 26555 89
imp 26533 191
imp 1827 3761
imp 26558 89
imp 26559 89
imp 26535 26560
imp 26561 89
imp 26562 89
all 26563
imp 26564 89
imp 26565 89
all 26566
imp 26567 89
imp 26568 89
all 26569
imp 26570 89
imp 26571 89
all 26572
imp 26573 89
imp 8613 26574
imp 26575 89
imp 26557 26576
imp 26577 89
imp 26578 3338
imp 26556 26579
imp 4879 1492
= 3614 705
imp 1534 13403
imp 26583 89
imp 26584 89
imp 26582 26585
imp 26586 89
imp 26587 89
all 26588
imp 26589 89
imp 26590 89
all 26591
imp 26592 89
imp 26593 89
all 26594
imp 26595 89
imp 26596 89
all 26597
imp 26598 89
imp 8623 26599
imp 26600 89
imp 26581 26601
imp 26602 89
imp 4879 191
imp 1534 3947
imp 26605 89
imp 26606 89
imp 26582 26607
imp 26608 89
imp 26609 89
all 26610
imp 26611 89
imp 26612 89
all 26613
imp 26614 89
imp 26615 89
all 26616
imp 26617 89
imp 26618 89
all 26619
imp 26620 89
imp 8623 26621
imp 26622 89
imp 26604 26623
imp 26624 89
imp 26625 104
imp 26603 26626
all 26627
imp 5222 1492
imp 3479 1854
imp 26630 89
imp 26631 89
imp 24229 26632
imp 26633 89
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 26640 89
all 26641
imp 26642 89
imp 26643 89
all 26644
imp 26645 89
imp 24228 26646
imp 26647 89
imp 26629 26648
imp 26649 89
imp 24250 104
imp 26650 26651
all 26652
all 26653
spec 1905 17 3810
spec 26654 17 26655
spec 26628 5 26656
spec 26580 51 26657
imp 3354 3188
= 1498 127
imp 1173 3198
imp 26661 89
imp 26662 89
imp 26660 26663
imp 26664 89
imp 26665 89
all 26666
imp 26667 89
imp 26668 89
all 26669
imp 26670 89
imp 26671 89
all 26672
imp 26673 89
imp 26674 89
all 26675
imp 26676 89
imp 650 26677
imp 26678 89
imp 26659 26679
imp 26680 89
subst 26681 112 17 3810 3810
mp 26529 26658 26682
spec 1932 17 3810
mp 26507 26683 26684
subst 3298 5 51 26685 9714
imp 1673 191
imp 1603 26687
spec 5535 168 5536
spec 26688 1 26689
subst 8965 112 17 3810 18382
spec 92 168 3810
subst 9800 17 112 26691 26692
mp 1937 26690 26693
mp 2003 26694 3810
subst 9719 1 0 26695 9721
subst 17521 0 1 26696 4333
subst 26481 51 5 26686 26697
refl 8
law 26699
subst 2489 8 51 26698 26700
imp 9800 1136
= 1609 127
imp 1645 1203
imp 26704 89
imp 26705 89
imp 1173 26706
imp 26707 89
imp 26708 89
imp 26703 26709
imp 26710 89
imp 26711 89
all 26712
imp 26713 89
imp 26714 89
all 26715
imp 26716 89
imp 26717 89
all 26718
imp 26719 89
imp 26720 89
all 26721
imp 26722 89
imp 4871 26723
imp 26724 89
imp 26702 26725
imp 26726 89
= 298 193
subst 26728 17 112 26691 14692
spec 1932 168 3810
subst 26727 168 298 26729 26730
subst 14592 51 8 26701 26731
mp 2062 3810 26732
intro 26733
mp 26294 26480 26734
intro 26735
dne 26736
mp 2062 3810 26737
intro 26738
= 13 0
= 113 298
imp 26741 89
all 26742
imp 26743 89
imp 650 4478
imp 1491 26745
spec 5693 17 5696
spec 26746 168 26747
mp 1796 26748 3810
spec 102 17 3810
mp 26744 26749 26750
mp 1937 26690 26751
mp 2003 26752 3810
subst 9719 1 0 26753 9721
subst 17495 0 1 26754 24387
subst 26740 0 5 17112 26755
subst 2489 8 0 26756 26700
imp 14662 1260
imp 1716 1320
imp 26759 89
imp 26760 89
imp 14668 26761
imp 26762 89
imp 26763 89
all 26764
imp 26765 89
imp 26766 89
all 26767
imp 26768 89
imp 26769 89
all 26770
imp 26771 89
imp 26772 89
all 26773
imp 26774 89
imp 14667 26775
imp 26776 89
imp 26758 26777
imp 26778 89
imp 14662 26779
spec 1343 298 3810
spec 26780 168 26781
mp 2008 26782 17161
subst 14592 0 8 26757 26783
mp 2062 3810 26784
intro 26785
mp 14777 26739 26786
intro 26787
dne 26788
intro 26789
intro 26790
gen 26791
gen 26792
gen 26793
gen 26794
mp 2068 26292 26795
intro 26796
spec 888 1 3810
= 169 17
imp 26799 89
all 26800
imp 26801 89
imp 26802 1136
= 25 17
imp 26804 89
all 26805
imp 26806 89
= 890 379
imp 964 1203
imp 26809 89
imp 26810 89
imp 1287 26811
imp 26812 89
imp 26813 89
imp 26808 26814
imp 26815 89
imp 26816 89
all 26817
imp 26818 89
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
all 26823
imp 26824 89
imp 26825 89
all 26826
imp 26827 89
imp 26807 26828
imp 26829 89
imp 26803 26830
imp 26831 89
* 52 51
= 26833 1
= 5868 5
= 5058 17
= 1198 5
imp 26837 26507
imp 1372 26838
imp 1468 26839
imp 1468 26840
imp 26836 26841
= 5060 112
= 900 973
imp 26844 89
all 26845
imp 26846 89
+ 978 379
= 17 26848
imp 26849 89
all 26850
imp 26851 89
imp 26852 89
imp 26847 26853
imp 26854 89
imp 26855 89
imp 971 26856
imp 26857 89
imp 26858 89
imp 748 26859
imp 26860 89
imp 26861 89
all 26862
imp 26863 89
imp 26864 89
all 26865
imp 26866 89
= 577 973
imp 26868 89
all 26869
imp 26870 89
+ 978 127
= 17 26872
imp 26873 89
all 26874
imp 26875 89
imp 26876 89
imp 26871 26877
imp 26878 89
imp 26879 89
imp 971 26880
imp 26881 89
imp 26882 89
imp 748 26883
imp 26884 89
imp 26885 89
all 26886
imp 26887 89
imp 26888 89
all 26889
imp 26890 89
imp 26533 1136
imp 1569 1203
imp 26893 89
imp 26894 89
imp 1827 26895
imp 26896 89
imp 26897 89
imp 26535 26898
imp 26899 89
imp 26900 89
all 26901
imp 26902 89
imp 26903 89
all 26904
imp 26905 89
imp 26906 89
all 26907
imp 26908 89
imp 26909 89
all 26910
imp 26911 89
imp 8613 26912
imp 26913 89
imp 26892 26914
imp 26915 89
imp 1199 26916
imp 1372 26917
imp 26891 26918
imp 26867 26919
imp 26843 26920
all 26921
= 6799 127
imp 4879 1136
imp 3639 1203
imp 26925 89
imp 26926 89
imp 1534 26927
imp 26928 89
imp 26929 89
imp 26582 26930
imp 26931 89
imp 26932 89
all 26933
imp 26934 89
imp 26935 89
all 26936
imp 26937 89
imp 26938 89
all 26939
imp 26940 89
imp 26941 89
all 26942
imp 26943 89
imp 8623 26944
imp 26945 89
imp 26924 26946
imp 26947 89
imp 1199 26948
imp 1372 26949
imp 1311 26950
imp 1173 26951
imp 26923 26952
all 26953
all 26954
= 3443 527
imp 26956 89
all 26957
imp 26958 89
imp 26959 1136
= 1009 527
imp 26961 89
all 26962
imp 26963 89
= 1014 794
imp 1089 1203
imp 26966 89
imp 26967 89
imp 3479 26968
imp 26969 89
imp 26970 89
imp 26965 26971
imp 26972 89
imp 26973 89
all 26974
imp 26975 89
imp 26976 89
all 26977
imp 26978 89
imp 26979 89
all 26980
imp 26981 89
imp 26982 89
all 26983
imp 26984 89
imp 26964 26985
imp 26986 89
imp 26960 26987
imp 26988 89
imp 1199 26989
imp 998 26990
imp 964 26991
imp 1287 26992
imp 26808 26993
all 26994
all 26995
all 26996
= 1002 534
imp 26998 89
all 26999
imp 27000 89
imp 27001 1007
= 4222 534
imp 27003 89
all 27004
imp 27005 89
= 4227 929
imp 1052 8297
imp 27008 89
imp 27009 89
imp 27007 27010
imp 27011 89
imp 27012 89
all 27013
imp 27014 89
imp 27015 89
all 27016
imp 27017 89
imp 27018 89
all 27019
imp 27020 89
imp 27021 89
all 27022
imp 27023 89
imp 27006 27024
imp 27025 89
imp 27002 27026
imp 27027 89
imp 1000 27028
imp 998 27029
imp 1851 27030
imp 928 27031
imp 26483 27032
all 27033
all 27034
all 27035
all 27036
imp 1000 13847
imp 998 27038
imp 964 27039
imp 1827 27040
imp 2822 27041
all 27042
all 27043
all 27044
all 27045
all 27046
spec 1130 5 3810
spec 27047 5 27048
spec 27037 51 27049
spec 26997 0 27050
spec 26955 1 27051
spec 26922 1 27052
spec 26842 51 27053
mp 26835 27054 5872
mp 843 27055 3810
mp 843 27056 3810
mp 787 27057 3810
* 10550 51
= 27059 1
= 27059 52
refl 26833
law 27062
subst 27061 52 1 14548 27063
subst 27060 52 1 14548 27064
mp 26834 27058 27065
mp 26832 3810 27066
intro 27067
gen 27068
mp 887 26798 27069
intro 27070
dne 27071
gen 27072
mp 1933 26797 27073
intro 27074
= 127 112
= 379 127
= 527 379
* 527 193
* 379 193
= 27079 27080
* 534 193
= 27082 27079
= 534 527
imp 27083 27084
* 705 193
= 27086 221
= 705 5
imp 27087 27088
all 27089
spec 229 527 3810
spec 27090 379 27091
spec 27085 1 27092
= 15062 11499
* 534 363
= 27095 1
* 379 69
* 69 379
* 363 527
= 27099 1
* 527 363
= 1 27101
= 27101 1
= 27101 11499
refl 27097
law 27105
subst 27104 69 5707 5713 27106
subst 27103 14878 14864 15053 27107
subst 27102 27097 14864 27108 27106
= 27099 12138
refl 27098
law 27111
subst 27110 69 5707 5713 27112
subst 27100 15143 14864 15191 27113
subst 27100 14864 27097 27109 27114
= 1 27099
* 253 527
= 27117 127
imp 14277 27118
imp 16181 27119
imp 16344 27120
imp 16320 27121
imp 14350 27122
= 4022 379
imp 13815 27124
imp 1089 27125
imp 16401 27126
imp 16377 27127
imp 14392 27128
all 27129
imp 14404 15708
imp 14436 15745
imp 27132 89
imp 27133 89
imp 2294 27134
imp 27135 89
imp 27136 89
imp 14412 27137
imp 27138 89
imp 27139 89
all 27140
imp 27141 89
imp 27142 89
all 27143
imp 27144 89
imp 27145 89
all 27146
imp 27147 89
imp 27148 89
all 27149
imp 27150 89
imp 14410 27151
imp 27152 89
imp 27131 27153
imp 27154 89
imp 4252 15772
imp 2136 27156
imp 16434 27157
imp 27155 27158
all 27159
all 27160
imp 16445 15784
imp 16478 15857
imp 27163 89
imp 27164 89
imp 14212 27165
imp 27166 89
imp 27167 89
imp 16454 27168
imp 27169 89
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
all 27174
imp 27175 89
imp 27176 89
all 27177
imp 27178 89
imp 27179 89
all 27180
imp 27181 89
imp 16452 27182
imp 27183 89
imp 27162 27184
imp 27185 89
imp 5399 15882
imp 4797 27187
imp 8405 27188
imp 27186 27189
all 27190
all 27191
all 27192
spec 16619 379 16696
spec 27193 127 27194
spec 27161 112 27195
spec 27130 17 27196
spec 27123 5 27197
mp 14309 27198 3810
mp 16275 27199 3810
mp 16181 27200 3810
mp 1827 27201 3810
mp 1311 27202 3810
subst 27116 27098 112 27203 27112
subst 5705 27098 27097 27115 27204
subst 16829 112 27097 27205 16706
= 1 14852
subst 27207 14849 16711 16836 16834
= 27095 15062
* 527 69
refl 27210
law 27211
subst 27209 69 5707 5713 27212
subst 27096 16873 16711 17012 27213
subst 27096 16711 14849 27208 27214
subst 27096 14849 27097 27206 27215
subst 27094 69 193 3810 27216
mp 27081 27093 27217
mp 27078 3810 27218
intro 27219
gen 27220
mp 14794 14822 27221
intro 27222
dne 27223
mp 27077 3810 27224
intro 27225
gen 27226
mp 14788 14789 27227
intro 27228
dne 27229
mp 27076 3810 27230
intro 27231
gen 27232
mp 14782 14783 27233
intro 27234
dne 27235
mp 26293 3810 27236
intro 27237
gen 27238
mp 14782 14783 27239
intro 27240
dne 27241
mp 37 3810 27242
intro 27243
gen 27244
mp 1800 14779 27245
intro 27246
dne 27247
mp 104 3810 27248
intro 27249
spec 17107 1 17108
mp 1796 27251 3810
mp 1900 27252 3810
subst 9719 1 0 27253 9721
subst 3338 0 1 27254 17111
mp 104 3810 27255
intro 27256
mp 14777 27250 27257
intro 27258
dne 27259
intro 27260
intro 27261
gen 27262
gen 27263
gen 27264
gen 27265
mp 1906 27075 27266
intro 27267
mp 1763 3810 3810
intro 27269
intro 27270
mp 1786 3810 27271
intro 27272
dne 27273
mp 1762 27274 3810
intro 27275
intro 27276
gen 27277
gen 27278
gen 27279
mp 1792 27268 27280
intro 27281
imp 1399 244
all 27283
imp 1757 27284
all 27285
imp 1372 244
all 27287
ind 1757
spec 1374 1 3810
mp 1372 27290 3810
subst 9719 1 51 27291 9721
spec 235 0 3810
subst 244 51 1 27292 27293
intro 27294
gen 27295
mp 27288 27289 27296
imp 11231 772
all 27298
all 27299
imp 27300 11250
imp 27301 89
imp 27302 89
imp 748 27303
imp 27304 89
imp 27305 89
all 27306
imp 27307 89
imp 27308 89
all 27309
imp 27310 89
= 5 303
imp 27312 89
imp 998 27313
imp 27314 89
imp 27315 89
all 27316
imp 27317 89
imp 27311 27318
spec 1443 5 3810
spec 27319 1 27320
mp 1399 27321 3810
subst 3298 5 1434 3810 9714
= 231 583
imp 27324 89
all 27325
imp 27326 89
imp 244 27327
imp 9413 27328
spec 251 168 3810
spec 27329 1 27330
spec 235 17 3810
mp 9409 27331 27332
imp 998 244
spec 27334 1 3810
mp 1433 27335 3810
mp 244 27333 27336
subst 244 1434 5 27323 27337
intro 27338
mp 1435 3810 3810
intro 27340
intro 27341
mp 1437 3810 27342
intro 27343
dne 27344
mp 1435 27339 27345
intro 27346
mp 1433 3810 3810
intro 27348
intro 27349
mp 1437 3810 27350
intro 27351
dne 27352
mp 1433 27347 27353
intro 27354
mp 1438 27355 3810
mp 240 3810 27356
intro 27357
gen 27358
mp 1440 27322 27359
intro 27360
dne 27361
intro 27362
gen 27363
intro 27364
gen 27365
mp 27286 27297 27366
mp 1758 27282 27367
intro 27368
imp 10154 10094
imp 8173 10102
imp 27371 89
imp 27372 89
imp 10184 27373
imp 27374 89
imp 27375 89
imp 10160 27376
imp 27377 89
imp 27378 89
all 27379
imp 27380 89
imp 27381 89
all 27382
imp 27383 89
imp 27384 89
all 27385
imp 27386 89
imp 27387 89
all 27388
imp 27389 89
imp 10159 27390
imp 27391 89
imp 27370 27392
imp 27393 89
= 5800 0
imp 10218 27395
* 59 2861
= 27397 17
imp 27398 89
imp 998 27399
imp 27400 89
imp 27401 89
imp 8260 27402
imp 27403 89
imp 27404 89
imp 10248 27405
imp 27406 89
imp 27407 89
imp 10224 27408
imp 27409 89
imp 27410 89
all 27411
imp 27412 89
imp 27413 89
all 27414
imp 27415 89
imp 27416 89
all 27417
imp 27418 89
imp 27419 89
all 27420
imp 27421 89
imp 10223 27422
imp 27423 89
imp 27396 27424
imp 27425 89
imp 26360 25708
* 59 13268
= 27428 17
imp 27429 89
imp 998 27430
imp 27431 89
imp 27432 89
imp 8360 27433
imp 27434 89
imp 27435 89
imp 10312 27436
imp 27437 89
imp 27438 89
imp 26366 27439
imp 27440 89
imp 27441 89
all 27442
imp 27443 89
imp 27444 89
all 27445
imp 27446 89
imp 27447 89
all 27448
imp 27449 89
imp 27450 89
all 27451
imp 27452 89
imp 26365 27453
imp 27454 89
imp 27427 27455
imp 27456 89
* 578 1
* 972 27458
* 27459 1262
= 27460 10960
+ 20964 1
= 27462 17881
imp 27463 89
all 27464
imp 27465 89
+ 17886 14855
= 17 27467
imp 27468 89
all 27469
imp 27470 89
imp 27471 89
imp 27466 27472
imp 27473 89
imp 27474 89
imp 26200 27475
imp 27476 89
imp 27477 89
imp 748 27478
imp 27479 89
imp 27480 89
all 27481
imp 27482 89
imp 27483 89
all 27484
imp 27485 89
+ 20990 1
= 27487 1954
imp 27488 89
all 27489
imp 27490 89
+ 1959 14856
= 17 27492
imp 27493 89
all 27494
imp 27495 89
imp 27496 89
imp 27491 27497
imp 27498 89
imp 27499 89
imp 1951 27500
imp 27501 89
imp 27502 89
imp 748 27503
imp 27504 89
imp 27505 89
all 27506
imp 27507 89
imp 27508 89
all 27509
imp 27510 89
+ 844 578
= 27512 1001
+ 1001 844
= 27514 937
imp 1951 24644
imp 27516 89
imp 27517 89
imp 748 27518
imp 27519 89
imp 27520 89
all 27521
imp 27522 89
imp 27523 89
all 27524
imp 27525 89
* 10960 1
* 27527 1717
= 27528 14855
= 1717 0
imp 15375 27530
* 59 13363
= 27532 17
imp 27533 89
imp 998 27534
imp 27535 89
imp 27536 89
imp 8475 27537
imp 27538 89
imp 27539 89
imp 15416 27540
imp 27541 89
imp 27542 89
imp 15381 27543
imp 27544 89
imp 27545 89
all 27546
imp 27547 89
imp 27548 89
all 27549
imp 27550 89
imp 27551 89
all 27552
imp 27553 89
imp 27554 89
all 27555
imp 27556 89
imp 15380 27557
imp 27558 89
imp 27531 27559
imp 27560 89
imp 27529 27561
imp 27526 27562
imp 15341 27563
imp 15368 27564
imp 27515 27565
+ 937 1001
= 27567 901
imp 1617 19988
imp 27569 89
imp 27570 89
imp 748 27571
imp 27572 89
imp 27573 89
all 27574
imp 27575 89
imp 27576 89
all 27577
imp 27578 89
= 10097 14856
= 10096 0
imp 15445 27581
* 59 2871
= 27583 17
imp 27584 89
imp 998 27585
imp 27586 89
imp 27587 89
imp 15511 27588
imp 27589 89
imp 27590 89
imp 15487 27591
imp 27592 89
imp 27593 89
imp 15452 27594
imp 27595 89
imp 27596 89
all 27597
imp 27598 89
imp 27599 89
all 27600
imp 27601 89
imp 27602 89
all 27603
imp 27604 89
imp 27605 89
all 27606
imp 27607 89
imp 15450 27608
imp 27609 89
imp 27582 27610
imp 27611 89
imp 27580 27612
imp 27579 27613
imp 8173 27614
imp 15564 27615
imp 27568 27616
all 27617
+ 901 937
= 27619 1542
imp 1688 17994
imp 27621 89
imp 27622 89
imp 748 27623
imp 27624 89
imp 27625 89
all 27626
imp 27627 89
imp 27628 89
all 27629
imp 27630 89
= 2861 0
imp 15577 27632
* 59 13278
= 27634 17
imp 27635 89
imp 998 27636
imp 27637 89
imp 27638 89
imp 15643 27639
imp 27640 89
imp 27641 89
imp 15619 27642
imp 27643 89
imp 27644 89
imp 15584 27645
imp 27646 89
imp 27647 89
all 27648
imp 27649 89
imp 27650 89
all 27651
imp 27652 89
imp 27653 89
all 27654
imp 27655 89
imp 27656 89
all 27657
imp 27658 89
imp 15582 27659
imp 27660 89
imp 27633 27661
imp 27662 89
imp 27398 27663
imp 27631 27664
imp 8260 27665
imp 10248 27666
imp 27620 27667
all 27668
all 27669
= 13268 0
imp 15707 27671
* 59 2863
= 27673 17
imp 27674 89
imp 998 27675
imp 27676 89
imp 27677 89
imp 15739 27678
imp 27679 89
imp 27680 89
imp 2400 27681
imp 27682 89
imp 27683 89
imp 15715 27684
imp 27685 89
imp 27686 89
all 27687
imp 27688 89
imp 27689 89
all 27690
imp 27691 89
imp 27692 89
all 27693
imp 27694 89
imp 27695 89
all 27696
imp 27697 89
imp 15713 27698
imp 27699 89
imp 27672 27700
imp 27701 89
imp 27429 27702
imp 998 27703
imp 8360 27704
imp 10312 27705
imp 26366 27706
all 27707
all 27708
all 27709
imp 15783 1007
imp 15851 1095
imp 27712 89
imp 27713 89
imp 15827 27714
imp 27715 89
imp 27716 89
imp 15791 27717
imp 27718 89
imp 27719 89
all 27720
imp 27721 89
imp 27722 89
all 27723
imp 27724 89
imp 27725 89
all 27726
imp 27727 89
imp 27728 89
all 27729
imp 27730 89
imp 15789 27731
imp 27732 89
imp 27711 27733
imp 27734 89
imp 1000 27735
imp 998 27736
imp 8475 27737
imp 15416 27738
imp 15381 27739
all 27740
all 27741
all 27742
all 27743
= 890 1025
= 15890 527
imp 27746 89
all 27747
imp 27748 89
imp 27749 1007
= 1009 2109
imp 27751 89
all 27752
imp 27753 89
= 1014 6587
imp 15938 1098
imp 27756 89
imp 27757 89
imp 27755 27758
imp 27759 89
imp 27760 89
all 27761
imp 27762 89
imp 27763 89
all 27764
imp 27765 89
imp 27766 89
all 27767
imp 27768 89
imp 27769 89
all 27770
imp 27771 89
imp 27754 27772
imp 27773 89
imp 27750 27774
imp 27775 89
imp 1000 27776
imp 998 27777
imp 964 27778
imp 15487 27779
imp 27745 27780
all 27781
all 27782
all 27783
all 27784
all 27785
spec 1130 1001 3810
spec 27786 844 27787
spec 27744 1262 27788
spec 27710 578 27789
spec 27670 10960 27790
spec 27618 972 27791
spec 27566 27458 27792
= 27514 1
+ 844 379
s 27795
+ 1001 527
s 27797
= 27798 193
refl 27796
law 27800
subst 27799 27795 534 3810 27801
+ 51 13766
+ 51 27803
= 1 27798
= 27798 1
+ 27803 51
+ 51 13853
+ 27808 51
= 27809 1
+ 13766 51
+ 51 27811
+ 13853 51
+ 51 27813
= 27814 231
= 27813 1
+ 51 527
+ 379 27817
spec 7327 527 7333
+ 379 2700
+ 527 2702
= 27821 1009
= 4222 22430
spec 15 527 3810
spec 27823 51 27824
refl 27820
law 27826
subst 27822 2700 27817 27825 27827
+ 13853 1
+ 527 4222
= 27829 27830
+ 5198 1
= 27832 7328
all 27833
spec 23 379 3810
spec 27834 527 27835
spec 27831 51 27836
subst 27816 27820 27818 27828 27837
subst 27816 27818 27803 27819 27838
refl 27812
law 27840
subst 27815 27811 27803 27839 27841
+ 27808 1
+ 51 27829
= 27843 27844
spec 5043 13766 5044
spec 27845 51 27846
subst 27810 27812 27804 27842 27847
s 27803
= 1 27809
+ 27803 0
s 27851
+ 27808 0
s 27853
= 27854 193
add0 27803
law 27856
refl 27852
law 27858
subst 27855 27851 27803 27857 27859
addS 27803 0
law 27861
subst 27810 27852 27849 27860 27862
refl 27807
law 27864
subst 27850 27807 27849 27863 27865
= 27797 1
+ 27817 379
+ 15079 527
= 27869 1
+ 51 10096
+ 51 2861
= 27872 231
spec 27823 379 27824
refl 27871
law 27875
subst 27873 10096 13766 27874 27876
+ 15079 1
+ 51 4222
= 27878 27879
spec 5043 527 5044
spec 27880 379 27881
subst 27870 27871 27803 27877 27882
= 27797 7272
= 1001 1
= 1 2702
= 2702 1
= 15113 193
add0 527
law 27889
refl 12024
law 27891
subst 27888 12023 527 27890 27892
addS 527 0
law 27894
subst 27887 12024 844 27893 27895
refl 2700
law 27897
subst 27886 2700 844 27896 27898
subst 27885 2700 27817 27825 27899
refl 27795
law 27901
subst 27884 844 27817 27900 27902
subst 27867 27868 27803 27883 27903
subst 27799 27795 27803 27904 27801
subst 27806 27849 27807 27866 27905
subst 27806 27807 27804 27848 27906
subst 27805 27796 27804 27907 27801
+ 27817 7265
+ 15079 27817
= 27910 1
+ 527 7265
+ 51 27912
+ 534 27817
+ 51 27914
= 27915 231
= 27914 1
+ 534 231
= 27918 27879
+ 705 8
+ 5 5369
= 27920 27921
all 27922
spec 34 527 3810
spec 27923 51 27924
spec 27919 379 27925
subst 27917 27871 27803 27877 27926
refl 27913
law 27928
subst 27916 27912 27803 27927 27929
spec 27880 7265 27881
subst 27911 27913 27804 27930 27931
+ 27817 578
+ 15079 844
= 27934 27878
= 844 1
= 1 2700
= 2700 1
= 12024 193
add0 379
law 27940
refl 8735
law 27942
subst 27939 8734 379 27941 27943
addS 379 0
law 27945
subst 27938 8735 578 27944 27946
refl 7268
law 27948
subst 27937 7268 578 27947 27949
subst 27936 7268 7265 7275 27950
refl 27933
law 27952
subst 27935 578 7265 27951 27953
+ 1 844
= 27514 27955
refl 27512
law 27957
subst 27956 844 27817 27900 27958
subst 27794 27933 27909 27954 27959
subst 27794 27909 27804 27932 27960
subst 27794 27804 27796 27908 27961
subst 27794 27796 1001 27802 27962
mp 27513 27793 27963
mp 15341 27964 16268
* 1542 112
s 27966
+ 27967 1
= 27968 1620
imp 27969 89
all 27970
imp 27971 89
+ 1625 27966
= 17 27973
imp 27974 89
all 27975
imp 27976 89
imp 27977 89
imp 27972 27978
imp 27979 89
imp 27980 89
imp 1617 27981
imp 27982 89
imp 27983 89
imp 748 27984
imp 27985 89
imp 27986 89
all 27987
imp 27988 89
imp 27989 89
all 27990
imp 27991 89
imp 13902 27992
spec 884 527 3810
spec 27993 5 27994
mp 1851 27995 3810
mp 27511 27965 27996
* 901 112
s 27998
+ 27999 1
= 28000 1954
imp 28001 89
all 28002
imp 28003 89
+ 1959 27998
= 17 28005
imp 28006 89
all 28007
imp 28008 89
imp 28009 89
imp 28004 28010
imp 28011 89
imp 28012 89
imp 1951 28013
imp 28014 89
imp 28015 89
imp 748 28016
imp 28017 89
imp 28018 89
all 28019
imp 28020 89
imp 28021 89
all 28022
imp 28023 89
imp 13815 28024
spec 884 379 3810
spec 28025 1 28026
mp 14277 28027 3810
mp 27486 27997 28028
* 10960 972
* 28030 1717
= 28031 1
* 5 27458
* 28033 127
* 844 28034
* 972 1
* 28036 112
* 578 28037
+ 28035 28038
* 17 972
* 28040 379
* 1001 28041
* 14858 127
* 844 28043
+ 28042 28044
= 28045 1
+ 10951 12660
* 1001 112
+ 28048 13006
= 28049 9903
= 1 27797
subst 28051 27795 534 3810 27902
subst 22432 534 27795 28052 22945
= 28049 1
+ 14863 14941
+ 17 28055
+ 17 28056
* 27796 17
* 27798 112
= 1 28059
= 28059 1
* 27804 17
+ 51 27808
* 28063 112
= 28064 1
* 27803 17
+ 5099 28066
* 27808 112
+ 4357 28068
= 28069 1
+ 17 28066
+ 112 28068
= 28072 113
= 28068 1
* 13766 17
+ 5099 28075
* 13853 112
+ 4357 28077
= 28078 1
+ 17 28075
+ 112 28077
= 28081 113
= 28077 1
+ 8120 8632
+ 12411 12554
= 28085 1
+ 14863 8632
+ 14886 12554
+ 14886 1
= 28088 28089
refl 28087
law 28091
subst 28090 8632 14941 16906 28092
+ 1 12554
= 28085 28094
refl 28084
law 28096
subst 28095 8120 14863 14919 28097
subst 28086 28087 28055 28093 28098
* 13853 1
+ 11499 15062
= 28100 28101
spec 15065 527 15066
spec 28102 17 28103
subst 28083 28084 28055 28099 28104
refl 28080
law 28106
subst 28082 28075 28055 28105 28107
+ 1 28077
= 28078 28109
refl 28076
law 28111
subst 28110 5099 17 5106 28112
subst 28079 28080 28056 28108 28113
* 27808 1
+ 55 28100
= 28115 28116
spec 4381 13766 4382
spec 28117 17 28118
subst 28074 28076 28056 28114 28119
refl 28071
law 28121
subst 28073 28066 28056 28120 28122
+ 1 28068
= 28069 28124
refl 28067
law 28126
subst 28125 5099 17 5106 28127
subst 28070 28071 28057 28123 28128
* 28063 1
+ 55 28115
= 28130 28131
spec 4381 27803 4382
spec 28132 17 28133
subst 28065 28067 28057 28129 28134
= 28059 3032
refl 28058
law 28137
subst 28136 27796 27804 27907 28138
subst 28061 28062 28057 28135 28139
subst 28060 28058 28057 28140 28138
+ 17 14941
+ 17 14863
+ 28142 28143
+ 112 16718
+ 112 14886
+ 28145 28146
= 28147 1
+ 14941 28143
+ 17 28149
+ 16718 28146
+ 112 28151
= 28152 113
= 28151 1
+ 14941 14863
+ 17 28155
+ 16718 14886
+ 112 28157
= 28158 113
+ 16718 1
+ 1 16718
= 28160 28161
spec 15 14941 3810
spec 28162 14863 28163
refl 28156
law 28165
subst 28159 28155 28055 28164 28166
+ 16718 113
+ 112 28160
= 28168 28169
* 127 705
+ 28171 8
+ 28171 1
+ 5 28173
= 28172 28174
all 28175
spec 34 14941 3810
spec 28176 17 28177
spec 28170 14863 28178
subst 28154 28156 28056 28167 28179
refl 28150
law 28181
subst 28153 28149 28056 28180 28182
+ 28145 1
= 28184 28169
spec 7284 14941 7285
spec 28185 28143 28186
subst 28148 28150 28057 28183 28187
+ 28142 12660
+ 28145 13006
= 28190 28184
= 13006 1
* 7265 17
* 27817 112
= 28194 1
+ 5099 8120
+ 4357 12411
= 28197 1
+ 17 8120
+ 112 12411
= 28200 113
refl 28199
law 28202
subst 28201 8120 14863 14919 28203
+ 1 12411
= 28197 28205
refl 28196
law 28207
subst 28206 5099 17 5106 28208
subst 28198 28199 28143 28204 28209
* 27817 1
+ 55 11499
= 28211 28212
spec 4381 379 4382
spec 28213 17 28214
subst 28195 28196 28143 28210 28215
= 13006 3032
refl 12660
law 28218
subst 28217 578 7265 27951 28219
subst 28192 28193 28143 28216 28220
refl 28189
law 28222
subst 28191 12660 28143 28221 28223
+ 1 13006
= 28049 28225
= 28048 1
* 27817 17
* 15079 112
= 28229 1
+ 5099 8632
+ 4357 12554
= 28232 1
+ 17 8632
+ 112 12554
= 28235 113
refl 28234
law 28237
subst 28236 8632 14941 16906 28238
= 28232 28094
refl 28231
law 28241
subst 28240 5099 17 5106 28242
subst 28233 28234 28142 28239 28243
* 15079 1
+ 55 15062
= 28245 28246
spec 4381 527 4382
spec 28247 17 28248
subst 28230 28231 28142 28244 28249
= 28048 3032
refl 10951
law 28252
subst 28251 844 27817 27900 28253
subst 28227 28228 28142 28250 28254
refl 28047
law 28256
subst 28226 10951 28142 28255 28257
subst 28054 28189 28144 28224 28258
subst 28054 28144 28057 28188 28259
subst 28054 28057 28058 28141 28260
subst 28050 27795 534 28053 28261
* 1001 1
+ 28263 28044
= 28264 28049
= 1 28041
+ 527 578
= 28267 534
+ 534 844
= 28269 705
* 70 379
= 28271 112
imp 27526 28272
imp 1827 28273
imp 16181 28274
imp 28270 28275
imp 14309 28276
+ 705 1001
= 28278 794
= 3190 127
imp 27579 28280
imp 3639 28281
imp 16344 28282
imp 28279 28283
imp 14350 28284
all 28285
+ 794 937
= 28287 929
imp 27631 4023
imp 1089 28289
imp 1052 28290
imp 28288 28291
imp 14392 28292
all 28293
all 28294
imp 998 1091
imp 4252 28296
imp 2136 28297
imp 6413 28298
imp 27155 28299
all 28300
all 28301
all 28302
imp 16445 1007
imp 16478 1095
imp 28305 89
imp 28306 89
imp 14212 28307
imp 28308 89
imp 28309 89
imp 16454 28310
imp 28311 89
imp 28312 89
all 28313
imp 28314 89
imp 28315 89
all 28316
imp 28317 89
imp 28318 89
all 28319
imp 28320 89
imp 28321 89
all 28322
imp 28323 89
imp 16452 28324
imp 28325 89
imp 28304 28326
imp 28327 89
imp 5399 1474
imp 4797 28329
imp 8405 28330
imp 28328 28331
all 28332
all 28333
all 28334
all 28335
= 16517 527
imp 28337 89
all 28338
imp 28339 89
imp 28340 1007
= 1009 1053
imp 28342 89
all 28343
imp 28344 89
= 1014 4763
imp 16563 1098
imp 28347 89
imp 28348 89
imp 28346 28349
imp 28350 89
imp 28351 89
all 28352
imp 28353 89
imp 28354 89
all 28355
imp 28356 89
imp 28357 89
all 28358
imp 28359 89
imp 28360 89
all 28361
imp 28362 89
imp 28345 28363
imp 28364 89
imp 28341 28365
imp 28366 89
= 890 1024
imp 6488 1475
imp 28368 28369
imp 28367 28370
all 28371
all 28372
all 28373
all 28374
all 28375
spec 1484 534 3810
spec 28376 527 28377
spec 28336 127 28378
spec 28303 578 28379
spec 28295 17 28380
spec 28286 5 28381
spec 28277 27458 28382
mp 8318 28383 3810
= 28269 1
subst 28051 27795 27803 27904 27902
= 28269 4222
refl 28267
law 28388
subst 28387 578 7265 27951 28389
subst 28385 27912 27803 27927 28390
subst 28385 27803 27795 28386 28391
subst 28385 27795 534 3810 28392
mp 28268 28384 28393
mp 1827 28394 3810
mp 1851 28395 3810
mp 27486 28396 28028
refl 28034
law 28398
subst 28266 28034 17 28397 28399
* 844 1
+ 28048 28401
= 28402 28049
= 1 28043
= 27795 534
imp 8322 3836
imp 8360 4027
imp 28407 89
imp 28408 89
imp 2136 28409
imp 28410 89
imp 28411 89
imp 8325 28412
imp 28413 89
imp 28414 89
all 28415
imp 28416 89
imp 28417 89
all 28418
imp 28419 89
imp 28420 89
all 28421
imp 28422 89
imp 28423 89
all 28424
imp 28425 89
imp 5367 28426
imp 28427 89
imp 28406 28428
imp 28429 89
imp 8433 1007
imp 8475 1095
imp 28432 89
imp 28433 89
imp 4797 28434
imp 28435 89
imp 28436 89
imp 8440 28437
imp 28438 89
imp 28439 89
all 28440
imp 28441 89
imp 28442 89
all 28443
imp 28444 89
imp 28445 89
all 28446
imp 28447 89
imp 28448 89
all 28449
imp 28450 89
imp 8438 28451
imp 28452 89
imp 28431 28453
imp 28454 89
= 27797 705
* 27527 127
= 28457 112
imp 13815 28458
imp 15341 28459
imp 16181 28460
imp 28456 28461
imp 28455 28462
= 6441 901
imp 28464 89
all 28465
imp 28466 89
imp 28467 7419
= 4752 929
imp 28469 89
all 28470
imp 28471 89
= 15451 1024
imp 15511 13919
imp 28474 89
imp 28475 89
imp 6488 28476
imp 28477 89
imp 28478 89
imp 28473 28479
imp 28480 89
imp 28481 89
all 28482
imp 28483 89
imp 28484 89
all 28485
imp 28486 89
imp 28487 89
all 28488
imp 28489 89
imp 28490 89
all 28491
imp 28492 89
imp 28472 28493
imp 28494 89
imp 28468 28495
imp 28496 89
+ 937 534
= 28498 794
imp 13902 13903
imp 8173 28500
imp 16344 28501
imp 28499 28502
imp 28497 28503
all 28504
= 6568 1542
imp 28506 89
all 28507
imp 28508 89
imp 28509 7538
= 6441 892
imp 28511 89
all 28512
imp 28513 89
= 15583 1053
imp 15643 13991
imp 28516 89
imp 28517 89
imp 6614 28518
imp 28519 89
imp 28520 89
imp 28515 28521
imp 28522 89
imp 28523 89
all 28524
imp 28525 89
imp 28526 89
all 28527
imp 28528 89
imp 28529 89
all 28530
imp 28531 89
imp 28532 89
all 28533
imp 28534 89
imp 28514 28535
imp 28536 89
imp 28510 28537
imp 28538 89
+ 901 705
= 28540 929
imp 13975 3191
imp 8260 28542
imp 1052 28543
imp 28541 28544
imp 28539 28545
all 28546
all 28547
= 2247 1507
imp 28549 89
all 28550
imp 28551 89
imp 28552 14027
= 6568 1061
imp 28554 89
all 28555
imp 28556 89
= 15714 1016
imp 15739 14064
imp 28559 89
imp 28560 89
imp 2294 28561
imp 28562 89
imp 28563 89
imp 28558 28564
imp 28565 89
imp 28566 89
all 28567
imp 28568 89
imp 28569 89
all 28570
imp 28571 89
imp 28572 89
all 28573
imp 28574 89
imp 28575 89
all 28576
imp 28577 89
imp 28557 28578
imp 28579 89
imp 28553 28580
imp 28581 89
imp 8360 14393
imp 2136 28583
imp 8325 28584
imp 28582 28585
all 28586
all 28587
all 28588
= 14166 1062
imp 28590 89
all 28591
imp 28592 89
imp 28593 1007
= 2247 1024
imp 28595 89
all 28596
imp 28597 89
= 15790 2101
imp 14212 27714
imp 28600 89
imp 28601 89
imp 28599 28602
imp 28603 89
imp 28604 89
all 28605
imp 28606 89
imp 28607 89
all 28608
imp 28609 89
imp 28610 89
all 28611
imp 28612 89
imp 28613 89
all 28614
imp 28615 89
imp 28598 28616
imp 28617 89
imp 28594 28618
imp 28619 89
imp 8475 1474
imp 4797 28621
imp 8440 28622
imp 28620 28623
all 28624
all 28625
all 28626
all 28627
spec 28376 844 28377
spec 28628 112 28629
spec 28589 379 28630
spec 28548 17 28631
spec 28505 972 28632
spec 28463 1 28633
mp 28430 28634 3810
mp 28405 28635 3810
mp 1827 28636 3810
mp 27511 28637 27996
mp 14277 28638 3810
refl 28037
law 28640
subst 28404 28037 17 28639 28641
subst 28403 17 28037 28642 28257
subst 28265 17 28034 28400 28643
subst 28046 28047 10960 28262 28644
* 5 2539
* 1 28646
* 379 527
* 112 28648
* 5 28649
* 1 28650
* 5 14886
* 1 28652
* 1 12276
* 127 379
* 5 28655
* 1 28656
* 127 28648
* 5 28658
* 1 28659
* 5 20374
* 1 28661
+ 28660 28662
+ 28657 28663
+ 28654 28664
+ 28653 28665
+ 28651 28666
+ 28647 28667
+ 14489 28668
= 1 28045
+ 28651 28653
+ 28647 28671
+ 14489 28672
+ 28665 28673
* 17 28648
* 5 28675
* 527 534
* 379 28677
* 17 28678
* 5 28679
+ 28680 14867
+ 28676 28681
+ 14864 28682
* 5 10524
* 17 20374
* 5 28685
* 127 28677
* 17 28687
* 5 28688
* 17 11434
* 5 28690
+ 28689 28691
+ 28686 28692
+ 28684 28693
+ 28683 28694
= 28695 1
+ 28653 28664
+ 28651 28697
+ 28647 28698
+ 14489 28699
+ 28654 28700
+ 28691 28682
+ 28689 28702
+ 28686 28703
+ 28684 28704
+ 14864 28705
= 28706 1
+ 28654 28699
+ 14489 28708
+ 14864 28704
+ 28684 28710
+ 28684 1
= 28711 28712
= 28710 1
+ 28654 28698
+ 28647 28715
+ 14864 28703
+ 28686 28717
+ 28686 1
= 28718 28719
= 28717 1
+ 28654 28697
+ 28651 28722
+ 14864 28702
+ 28689 28724
+ 28689 1
= 28725 28726
+ 28691 1
+ 14864 28728
+ 14864 1
+ 28691 28730
= 28729 28731
+ 14887 8
+ 5 14889
= 28733 28734
all 28735
spec 34 28654 3810
spec 28736 28653 28737
spec 28732 28664 28738
refl 28723
law 28740
subst 28727 28722 28666 28739 28741
+ 14864 28726
+ 28689 28730
= 28743 28744
spec 28736 28651 28737
spec 28745 28697 28746
subst 28721 28723 28667 28742 28747
refl 28716
law 28749
subst 28720 28715 28667 28748 28750
+ 14864 28719
+ 28686 28730
= 28752 28753
spec 28736 28647 28737
spec 28754 28698 28755
subst 28714 28716 28668 28751 28756
refl 28709
law 28758
subst 28713 28708 28668 28757 28759
+ 14864 28712
+ 28684 28730
= 28761 28762
spec 28736 14489 28737
spec 28763 28699 28764
subst 28707 28709 28669 28760 28765
+ 28664 28673
+ 28654 28767
+ 28682 28694
+ 14864 28769
= 28770 28730
= 28769 1
+ 28653 28663
+ 28651 28773
+ 28647 28774
+ 14489 28775
+ 28657 28776
+ 28691 28681
+ 28689 28778
+ 28686 28779
+ 28684 28780
+ 28676 28781
= 28782 1
+ 28657 28775
+ 14489 28784
+ 28676 28780
+ 28684 28786
= 28787 28712
= 28786 1
+ 28657 28774
+ 28647 28790
+ 28676 28779
+ 28686 28792
= 28793 28719
= 28792 1
+ 28657 28773
+ 28651 28796
+ 28676 28778
+ 28689 28798
= 28799 28726
+ 28676 28728
+ 28676 1
+ 28691 28802
= 28801 28803
* 112 28677
* 17 28805
+ 28806 8
+ 28806 1
+ 5 28808
= 28807 28809
all 28810
spec 34 28657 3810
spec 28811 28653 28812
spec 28804 28663 28813
refl 28797
law 28815
subst 28800 28796 28697 28814 28816
+ 28676 28726
+ 28689 28802
= 28818 28819
spec 28811 28651 28812
spec 28820 28773 28821
subst 28795 28797 28698 28817 28822
refl 28791
law 28824
subst 28794 28790 28698 28823 28825
+ 28676 28719
+ 28686 28802
= 28827 28828
spec 28811 28647 28812
spec 28829 28774 28830
subst 28789 28791 28699 28826 28831
refl 28785
law 28833
subst 28788 28784 28699 28832 28834
+ 28676 28712
+ 28684 28802
= 28836 28837
spec 28811 14489 28812
spec 28838 28775 28839
subst 28783 28785 28700 28835 28840
+ 28663 28673
+ 28657 28842
+ 28681 28694
+ 28676 28844
= 28845 28802
= 28844 1
+ 28653 28662
+ 28651 28848
+ 28647 28849
+ 14489 28850
+ 28660 28851
+ 28691 14867
+ 28689 28853
+ 28686 28854
+ 28684 28855
+ 28680 28856
= 28857 1
+ 28660 28850
+ 14489 28859
+ 28680 28855
+ 28684 28861
= 28862 28712
= 28861 1
+ 28660 28849
+ 28647 28865
+ 28680 28854
+ 28686 28867
= 28868 28719
= 28867 1
+ 28660 28848
+ 28651 28871
+ 28680 28853
+ 28689 28873
= 28874 28726
+ 28680 28728
+ 28680 1
+ 28691 28877
= 28876 28878
* 534 705
* 527 28880
* 112 28881
* 17 28882
+ 28883 8
+ 28883 1
+ 5 28885
= 28884 28886
all 28887
spec 34 28660 3810
spec 28888 28653 28889
spec 28879 28662 28890
refl 28872
law 28892
subst 28875 28871 28773 28891 28893
+ 28680 28726
+ 28689 28877
= 28895 28896
spec 28888 28651 28889
spec 28897 28848 28898
subst 28870 28872 28774 28894 28899
refl 28866
law 28901
subst 28869 28865 28774 28900 28902
+ 28680 28719
+ 28686 28877
= 28904 28905
spec 28888 28647 28889
spec 28906 28849 28907
subst 28864 28866 28775 28903 28908
refl 28860
law 28910
subst 28863 28859 28775 28909 28911
+ 28680 28712
+ 28684 28877
= 28913 28914
spec 28888 14489 28889
spec 28915 28850 28916
subst 28858 28860 28776 28912 28917
+ 28662 28673
+ 28660 28919
+ 14867 28694
+ 28680 28921
= 28922 28877
= 28921 1
+ 28662 28672
+ 14489 28925
+ 14867 28693
+ 28684 28927
= 28928 28712
= 28927 1
+ 28662 28671
+ 28647 28931
+ 14867 28692
+ 28686 28933
= 28934 28719
= 28933 1
+ 28662 28653
+ 28651 28937
+ 14867 28691
+ 28689 28939
= 28940 28726
+ 14867 1
+ 1 14867
= 28942 28943
spec 15 28662 3810
spec 28944 28653 28945
refl 28938
law 28947
subst 28941 28937 28848 28946 28948
+ 14867 28726
+ 28689 28942
= 28950 28951
* 112 14874
* 17 28953
+ 28954 8
+ 28954 1
+ 5 28956
= 28955 28957
all 28958
spec 34 28662 3810
spec 28959 28651 28960
spec 28952 28653 28961
subst 28936 28938 28849 28949 28962
refl 28932
law 28964
subst 28935 28931 28849 28963 28965
+ 14867 28719
+ 28686 28942
= 28967 28968
spec 28959 28647 28960
spec 28969 28671 28970
subst 28930 28932 28850 28966 28971
refl 28926
law 28973
subst 28929 28925 28850 28972 28974
+ 14867 28712
+ 28684 28942
= 28976 28977
spec 28959 14489 28960
spec 28978 28672 28979
subst 28924 28926 28851 28975 28980
refl 28920
law 28982
subst 28923 28919 28851 28981 28983
+ 28681 1
+ 28680 28942
= 28985 28986
+ 28883 5
+ 28988 1
= 28989 28884
all 28990
spec 23 28660 3810
spec 28991 28662 28992
spec 28987 28673 28993
subst 28847 28920 28852 28984 28994
subst 28847 28852 28776 28918 28995
refl 28843
law 28997
subst 28846 28842 28776 28996 28998
+ 28682 1
+ 28676 28985
= 29000 29001
+ 28806 5
+ 29003 1
= 29004 28807
all 29005
spec 23 28657 3810
spec 29006 28663 29007
spec 29002 28673 29008
subst 28772 28843 28777 28999 29009
subst 28772 28777 28700 28841 29010
refl 28768
law 29012
subst 28771 28767 28700 29011 29013
+ 28683 1
+ 14864 29000
= 29015 29016
+ 14887 5
+ 29018 1
= 29019 28733
all 29020
spec 23 28654 3810
spec 29021 28664 29022
spec 29017 28673 29023
subst 28696 28768 28701 29014 29024
subst 28696 28701 28669 28766 29025
+ 28665 28038
+ 28683 28044
= 29028 29015
= 28044 1
+ 14489 28653
* 7265 29031
+ 28684 28691
* 27817 29033
= 29034 1
+ 28647 28651
+ 29031 29036
+ 28686 28689
+ 29033 29038
= 29039 1
+ 28653 29036
+ 14489 29041
+ 28691 29038
+ 28684 29043
= 29044 28712
= 29043 1
+ 28653 28651
+ 28647 29047
+ 28691 28689
+ 28686 29049
= 29050 28719
+ 1 28691
= 28728 29052
spec 15 28653 3810
spec 29053 28651 29054
refl 29048
law 29056
subst 29051 29047 28671 29055 29057
+ 28691 28719
+ 28686 28728
= 29059 29060
* 379 705
* 112 29062
* 17 29063
+ 29064 8
+ 29064 1
+ 5 29066
= 29065 29067
all 29068
spec 34 28653 3810
spec 29069 28647 29070
spec 29061 28651 29071
subst 29046 29048 28672 29058 29072
refl 29042
law 29074
subst 29045 29041 28672 29073 29075
+ 29033 1
+ 28684 28728
= 29077 29078
* 17 2539
+ 29080 5
+ 29081 1
+ 29080 8
= 29082 29083
all 29084
spec 23 14489 3810
spec 29085 28653 29086
spec 29079 29036 29087
subst 29040 29042 28673 29076 29088
* 51 29031
* 379 29031
+ 29090 29091
* 51 29033
* 527 29033
+ 29093 29094
= 29095 1
+ 29031 29091
+ 29033 29094
= 29098 29077
= 29094 1
* 379 14489
* 379 28653
+ 29101 29102
* 527 28684
* 527 28691
+ 29104 29105
= 29106 1
+ 28647 29102
+ 28686 29105
= 29109 28719
= 29105 1
* 379 28652
* 1 29112
* 527 28690
* 5 29114
= 29115 59
= 29114 1
* 379 14886
* 5 29118
* 527 11434
* 17 29120
= 29121 70
= 29120 1
* 2539 527
* 20374 1
* 127 11499
= 29125 29126
spec 12295 379 12296
spec 29127 527 29128
* 3082 527
* 3129 534
= 29131 12175
spec 14917 112 14918
refl 29130
law 29134
subst 29132 3082 2539 29133 29135
= 1 29131
* 3129 1
* 527 5851
= 29138 29139
spec 14930 112 14931
spec 29140 527 29141
subst 29137 29130 29118 29142 29135
subst 29123 29130 29124 29136 29143
subst 29123 29124 28649 29129 29144
refl 29119
law 29146
subst 29122 29118 28649 29145 29147
* 1229 14886
spec 14944 14886 14950
* 8111 14886
* 8632 11434
* 1 11434
= 29152 29153
refl 29151
law 29155
subst 29154 8111 1229 14956 29156
= 1 29152
spec 14963 14886 14964
subst 29158 29151 29112 29159 29156
subst 29117 29151 29149 29157 29160
subst 29117 29149 29119 29150 29161
subst 29117 29119 28650 29148 29162
refl 29113
law 29164
subst 29116 29112 28650 29163 29165
* 9622 28652
* 2958 1
* 5 11499
= 29168 29169
spec 85 379 12280
spec 29170 28652 29171
* 9035 28652
* 9234 28690
* 1 28690
= 29174 29175
spec 14917 1 14918
refl 29173
law 29178
subst 29176 9035 9622 29177 29179
= 1 29174
* 9234 1
* 527 59
= 29182 29183
spec 14930 1 14931
spec 29184 28652 29185
subst 29181 29173 29102 29186 29179
subst 29111 29173 29167 29180 29187
subst 29111 29167 29113 29172 29188
subst 29111 29113 28651 29166 29189
refl 29108
law 29191
subst 29110 29102 28651 29190 29192
+ 1 29105
= 29106 29194
= 29104 1
* 379 9931
* 1 29197
* 527 10524
* 5 29199
= 29200 59
= 29199 1
* 5 3082
* 17 3129
= 29204 70
refl 29203
law 29206
subst 29205 3082 2539 29133 29207
* 1229 112
spec 14944 112 14950
* 8111 112
* 8632 127
= 29212 4386
refl 29211
law 29214
subst 29213 8111 1229 14956 29215
= 1 29212
spec 14963 112 14964
subst 29217 29211 29197 29218 29215
subst 29202 29211 29209 29216 29219
subst 29202 29209 29203 29210 29220
subst 29202 29203 28646 29208 29221
refl 29198
law 29223
subst 29201 29197 28646 29222 29224
* 9622 9931
spec 29170 9931 29171
* 9035 9931
* 9234 10524
* 1 10524
= 29229 29230
refl 29228
law 29232
subst 29231 9035 9622 29177 29233
= 1 29229
spec 29184 9931 29185
subst 29235 29228 29101 29236 29233
subst 29196 29228 29226 29234 29237
subst 29196 29226 29198 29227 29238
subst 29196 29198 28647 29225 29239
refl 29103
law 29241
subst 29195 29101 28647 29240 29242
subst 29107 29108 29036 29193 29243
* 527 28712
+ 29104 11499
= 29245 29246
spec 15099 14489 15100
spec 29247 28653 29248
subst 29100 29103 29036 29244 29249
refl 29097
law 29251
subst 29099 29091 29036 29250 29252
+ 1 29094
= 29095 29254
= 29093 1
* 51 14489
* 51 28653
+ 29257 29258
* 51 28684
* 51 28691
+ 29260 29261
= 29262 1
+ 14489 29258
+ 28684 29261
= 29265 28712
spec 56 28653 3810
refl 29264
law 29268
subst 29266 29258 28653 29267 29269
+ 1 29261
= 29262 29271
spec 56 14489 3810
refl 29259
law 29274
subst 29272 29257 14489 29273 29275
subst 29263 29264 29031 29270 29276
* 51 28712
+ 29260 55
= 29278 29279
spec 5123 14489 5124
spec 29280 28653 29281
subst 29256 29259 29031 29277 29282
refl 29092
law 29284
subst 29255 29090 29031 29283 29285
subst 29096 29097 29037 29253 29286
spec 28213 29031 28214
subst 29035 29092 29037 29287 29288
subst 29035 29037 28673 29089 29289
* 7265 28037
* 27817 28043
= 29292 28211
= 28043 1
* 1 2958
+ 64 29295
* 29296 112
* 15138 127
= 29298 1
* 29295 112
+ 13762 29300
* 14893 127
+ 14262 29302
= 29303 1
+ 14489 29300
+ 28684 29302
= 29306 28712
= 29302 1
* 2958 112
* 1 29309
* 14892 127
* 5 29311
= 29312 59
= 29311 1
* 5 12411
* 17 12306
= 29316 70
spec 16904 112 16905
refl 29315
law 29319
subst 29317 12411 14886 29318 29320
spec 16930 112 16931
subst 29314 29315 28652 29321 29322
refl 29310
law 29324
subst 29313 29309 28652 29323 29325
* 14893 1
* 5 16928
= 29327 29328
spec 85 2958 12280
spec 29329 112 29330
subst 29308 29310 28653 29326 29331
refl 29305
law 29333
subst 29307 29300 28653 29332 29334
+ 1 29302
= 29303 29336
refl 29301
law 29338
subst 29337 13762 14489 14497 29339
subst 29304 29305 29031 29335 29340
* 15138 1
+ 14493 29327
= 29342 29343
+ 5719 5
* 29345 1
+ 15187 59
= 29346 29347
all 29348
spec 80 64 3810
spec 29349 29295 29350
spec 29344 112 29351
subst 29299 29301 29031 29341 29352
= 28043 4386
= 14858 1
+ 5 2958
* 29356 1
= 15212 1
+ 59 29168
= 15217 1
+ 64 29168
= 15221 5718
= 15216 1
* 5 12138
= 15225 1
* 64 527
spec 14495 527 14496
= 15230 12175
refl 3190
law 29369
subst 29368 59 64 14501 29370
= 1 15230
spec 14948 1 14949
spec 84 527 29373
subst 29372 3190 29364 29374 29370
subst 29365 3190 29366 29371 29375
subst 29365 29366 29295 29367 29376
= 15245 70
spec 16904 1 16905
refl 29169
law 29380
subst 29378 11499 12138 29379 29381
spec 16930 1 16931
subst 29363 29169 29364 29382 29383
subst 29363 29364 29295 29377 29384
refl 29361
law 29386
subst 29362 29168 29295 29385 29387
+ 1 15216
= 15217 29389
refl 29359
law 29391
subst 29390 59 64 14501 29392
subst 29360 29361 29296 29388 29393
* 15211 1
+ 70 16928
= 29395 29396
spec 10580 2958 10581
spec 29397 1 29398
subst 29358 29359 29296 29394 29399
= 14858 64
= 10960 1
* 27817 5
= 15276 1
+ 734 9234
= 15279 1
+ 5 9234
= 15282 25
refl 29407
law 29409
subst 29408 9234 2958 16937 29410
+ 1 14976
= 15279 29412
refl 29405
law 29414
subst 29413 734 5 10916 29415
subst 29406 29407 29356 29411 29416
spec 28247 5 28248
subst 29404 29405 29356 29417 29418
= 10960 9156
refl 972
law 29421
subst 29420 844 27817 27900 29422
subst 29402 29403 29356 29419 29423
refl 28036
law 29425
subst 29401 972 29356 29424 29426
subst 29355 29357 29296 29400 29427
subst 29354 28036 29296 29428 28641
subst 29294 29297 29031 29353 29429
refl 29291
law 29431
subst 29293 28037 29031 29430 29432
* 1 28043
= 28044 29434
refl 28038
law 29436
subst 29435 578 7265 27951 29437
subst 29030 29291 29032 29433 29438
subst 29030 29032 28673 29290 29439
refl 29027
law 29441
subst 29029 28038 28673 29440 29442
+ 1 28044
= 28045 29444
= 28042 1
+ 28654 28657
* 27817 29447
+ 14864 28676
* 15079 29449
= 29450 1
+ 29447 28663
+ 29449 1
+ 14864 28802
= 29453 29454
spec 29021 28657 29022
spec 29455 28663 29456
* 51 29447
* 527 29447
+ 29458 29459
* 51 29449
* 534 29449
+ 29461 29462
= 29463 1
+ 29447 29459
+ 29449 29462
= 29466 29453
= 29462 1
+ 28662 28660
spec 28944 28660 28945
* 527 28654
* 527 28657
+ 29471 29472
* 534 14864
* 534 28676
+ 29474 29475
= 29476 1
+ 28662 29472
+ 14867 29475
= 29479 28942
= 29475 1
* 527 28656
* 1 29482
* 534 28675
* 5 29484
= 29485 59
= 29484 1
* 527 28655
* 5 29488
* 534 28648
* 17 29490
= 29491 70
= 29490 1
* 127 9228
* 379 9251
= 29495 9035
spec 16904 379 16905
refl 29494
law 29498
subst 29496 9228 28648 29497 29499
* 20374 379
* 14865 1
* 379 15062
= 29502 29503
all 29184
spec 86 127 3810
spec 29505 527 29506
spec 29504 379 29507
* 3129 379
* 10871 527
= 29510 12138
spec 16904 127 16905
refl 29509
law 29513
subst 29511 3129 20374 29512 29514
= 1 29510
* 10871 1
* 534 9035
= 29517 29518
spec 16917 127 16918
spec 29519 379 29520
subst 29516 29509 29488 29521 29514
subst 29493 29509 29501 29515 29522
subst 29493 29501 29494 29508 29523
subst 29493 29494 28658 29500 29524
refl 29489
law 29526
subst 29492 29488 28658 29525 29527
* 2958 28655
spec 16930 28655 16931
* 9234 28655
* 14976 28648
* 1 28648
= 29532 29533
refl 29531
law 29535
subst 29534 9234 2958 16937 29536
= 1 29532
spec 16944 28655 16945
subst 29538 29531 29482 29539 29536
subst 29487 29531 29529 29537 29540
subst 29487 29529 29489 29530 29541
subst 29487 29489 28659 29528 29542
refl 29483
law 29544
subst 29486 29482 28659 29543 29545
* 12138 28656
* 2506 1
* 5 15062
= 29548 29549
spec 85 527 12280
spec 29550 28656 29551
* 11499 28656
* 9261 28675
* 1 28675
= 29554 29555
refl 29553
law 29557
subst 29556 11499 12138 29379 29558
= 1 29554
spec 16917 1 16918
spec 14929 28656 29561
subst 29560 29553 29472 29562 29558
subst 29481 29553 29547 29559 29563
subst 29481 29547 29483 29552 29564
subst 29481 29483 28660 29546 29565
refl 29478
law 29567
subst 29480 29472 28660 29566 29568
+ 1 29475
= 29476 29570
= 29474 1
* 527 12276
* 1 29573
* 534 14863
* 5 29575
= 29576 59
= 29575 1
* 5 3129
= 15160 70
refl 29579
law 29581
subst 29580 3129 20374 29512 29582
* 2958 127
spec 16930 127 16931
* 9234 127
* 14976 379
= 29587 9622
refl 29586
law 29589
subst 29588 9234 2958 16937 29590
= 1 29587
spec 16944 127 16945
subst 29592 29586 29573 29593 29590
subst 29578 29586 29584 29591 29594
subst 29578 29584 29579 29585 29595
subst 29578 29579 28661 29583 29596
refl 29574
law 29598
subst 29577 29573 28661 29597 29599
* 12138 12276
spec 29550 12276 29551
* 11499 12276
* 9261 14863
* 1 14863
= 29604 29605
refl 29603
law 29607
subst 29606 11499 12138 29379 29608
= 1 29604
spec 14929 12276 29561
subst 29610 29603 29471 29611 29608
subst 29572 29603 29601 29609 29612
subst 29572 29601 29574 29602 29613
subst 29572 29574 28662 29600 29614
refl 29473
law 29616
subst 29571 29471 28662 29615 29617
subst 29477 29478 29469 29569 29618
* 534 28730
+ 29474 15062
= 29620 29621
* 705 8
+ 9288 14980
= 29623 29624
all 29625
spec 74 527 3810
spec 29626 28654 29627
spec 29622 28657 29628
subst 29468 29473 29469 29619 29629
subst 29468 29469 28663 29470 29630
refl 29465
law 29632
subst 29467 29459 28663 29631 29633
+ 1 29462
= 29463 29635
= 29461 1
* 51 28654
* 51 28657
+ 29638 29639
* 51 14864
* 51 28676
+ 29641 29642
= 29643 1
+ 28654 29639
+ 14864 29642
= 29646 28730
spec 56 28657 3810
refl 29645
law 29649
subst 29647 29639 28657 29648 29650
+ 1 29642
= 29643 29652
spec 56 28654 3810
refl 29640
law 29655
subst 29653 29638 28654 29654 29656
subst 29644 29645 29447 29651 29657
* 51 28730
+ 29641 55
= 29659 29660
spec 5123 28654 5124
spec 29661 28657 29662
subst 29637 29640 29447 29658 29663
refl 29460
law 29665
subst 29636 29458 29447 29664 29666
subst 29464 29465 29452 29634 29667
spec 28247 29447 28248
subst 29451 29460 29452 29668 29669
subst 29451 29452 28665 29457 29670
* 27817 28034
* 15079 28041
= 29673 28245
= 28041 1
* 1 1229
+ 64 29676
* 29677 127
+ 5707 16711
* 29679 379
= 29680 1
* 64 127
* 29676 127
+ 29682 29683
* 16711 379
+ 15143 29685
= 29686 1
+ 28654 29683
+ 14864 29685
= 29689 28730
= 29685 1
* 1229 127
* 1 29692
* 14941 379
* 5 29694
= 29695 59
= 29694 1
* 5 5761
* 17 9228
= 29699 70
spec 14917 127 14918
refl 29698
law 29702
subst 29700 5761 28655 29701 29703
spec 14944 127 14950
subst 29697 29698 28656 29704 29705
refl 29693
law 29707
subst 29696 29692 28656 29706 29708
* 16711 1
* 5 14942
= 29710 29711
spec 85 1229 12280
spec 29712 127 29713
subst 29691 29693 28657 29709 29714
refl 29688
law 29716
subst 29690 29683 28657 29715 29717
+ 1 29685
= 29686 29719
spec 14495 127 14496
refl 29684
law 29722
subst 29720 29682 28654 29721 29723
subst 29687 29688 29447 29718 29724
* 29679 1
+ 14493 29710
= 29726 29727
spec 29349 29676 29350
spec 29728 127 29729
subst 29681 29684 29447 29725 29730
= 28041 9622
= 28040 1
+ 1 9622
* 5 29734
* 17 29356
= 29736 1
* 5 9622
+ 59 29738
* 17 2958
+ 69 29740
= 29741 1
+ 64 29738
+ 5707 29740
= 29744 5718
= 29740 1
* 64 379
spec 14495 379 14496
= 14849 12138
refl 1570
law 29750
subst 29749 59 64 14501 29751
= 1 14849
spec 84 379 29373
subst 29753 1570 29738 29754 29751
subst 29746 1570 29747 29752 29755
subst 29746 29747 29676 29748 29756
refl 29743
law 29758
subst 29745 29738 29676 29757 29759
+ 1 29740
= 29741 29761
refl 29739
law 29763
subst 29762 59 64 14501 29764
subst 29742 29743 29677 29760 29765
spec 10565 1 10566
spec 72 9622 29767
subst 29737 29739 29677 29766 29768
= 28040 70
= 972 1
* 7265 1
= 29403 1
+ 55 9035
= 29405 1
+ 1 9035
= 29407 8
refl 29776
law 29778
subst 29777 9035 9622 29177 29779
+ 1 9234
= 29405 29781
spec 56 1 3810
refl 29774
law 29784
subst 29782 55 1 29783 29785
subst 29775 29776 29734 29780 29786
spec 28213 1 28214
subst 29773 29774 29734 29787 29788
= 972 64
refl 27458
law 29791
subst 29790 578 7265 27951 29792
subst 29771 29772 29734 29789 29793
refl 28033
law 29795
subst 29770 27458 29734 29794 29796
subst 29733 29735 29677 29769 29797
subst 29732 28033 29677 29798 28399
subst 29675 29678 29447 29731 29799
refl 29672
law 29801
subst 29674 28034 29447 29800 29802
* 1 28041
= 28042 29804
refl 28035
law 29806
subst 29805 844 27817 27900 29807
subst 29446 29672 29448 29803 29808
subst 29446 29448 28665 29671 29809
refl 28039
law 29811
subst 29445 28035 28665 29810 29812
subst 28046 29027 28674 29443 29813
subst 28046 28674 28669 29026 29814
subst 28670 28039 28669 29815 29812
* 5 28648
* 1 29817
+ 29818 29295
+ 29676 29819
+ 64 29820
* 29821 23991
* 17 28677
* 5 29823
+ 29824 14893
+ 16711 29825
+ 5707 29826
* 29827 13764
= 29828 1
+ 14489 28654
+ 29830 28699
+ 28684 14864
+ 29832 28704
= 29833 1
+ 29832 1
= 29835 28762
spec 29085 28654 29086
spec 29836 28699 29837
subst 29834 28709 28669 28760 29838
* 64 23991
* 29820 23991
+ 29840 29841
* 5707 13764
* 29826 13764
+ 29843 29844
= 29845 1
+ 29830 29841
+ 29832 29844
= 29848 29835
= 29844 1
+ 28647 28657
+ 29851 28774
+ 28686 28676
+ 29853 28779
= 29854 1
+ 29853 1
= 29856 28828
* 112 14865
* 17 29858
+ 29859 5
+ 29860 1
+ 29859 8
= 29861 29862
all 29863
spec 23 28647 3810
spec 29864 28657 29865
spec 29857 28774 29866
subst 29855 28791 28699 28826 29867
* 29676 23991
* 29819 23991
+ 29869 29870
* 16711 13764
* 29825 13764
+ 29872 29873
= 29874 1
+ 29851 29870
+ 29853 29873
= 29877 29856
= 29873 1
+ 28651 28660
+ 29880 28848
+ 28689 28680
+ 29882 28853
= 29883 1
+ 29882 1
= 29885 28896
* 379 28880
* 112 29887
* 17 29888
+ 29889 5
+ 29890 1
+ 29889 8
= 29891 29892
all 29893
spec 23 28651 3810
spec 29894 28660 29895
spec 29886 28848 29896
subst 29884 28872 28774 28894 29897
* 29818 23991
* 29295 23991
+ 29899 29900
* 29824 13764
* 14893 13764
+ 29902 29903
= 29904 1
+ 29880 29900
+ 29882 29903
= 29907 29885
= 29903 1
* 29295 127
+ 29300 29910
+ 29302 15144
= 29912 1
+ 28653 29910
+ 28691 15144
= 29915 28728
= 15144 1
* 1 29584
= 15155 59
= 15154 1
subst 29920 29579 28661 29583 29585
refl 29918
law 29922
subst 29919 29584 28661 29921 29923
spec 29329 127 29330
subst 29917 29918 28662 29924 29925
refl 29914
law 29927
subst 29916 29910 28662 29926 29928
+ 1 15144
= 29912 29930
refl 29911
law 29932
subst 29931 29300 28653 29332 29933
subst 29913 29914 28848 29929 29934
* 14893 128
+ 29302 29327
= 29936 29937
* 14896 8
* 14896 5
+ 29940 15176
= 29939 29941
all 29942
spec 74 29295 3810
spec 29943 112 29944
spec 29938 127 29945
subst 29909 29911 28848 29935 29946
refl 29906
law 29948
subst 29908 29900 28848 29947 29949
+ 1 29903
= 29904 29951
= 29902 1
* 29818 112
* 29818 127
+ 29954 29955
* 29824 127
* 29824 379
+ 29957 29958
= 29959 1
+ 28651 29955
+ 28689 29958
= 29962 28726
= 29958 1
* 29817 127
* 1 29965
* 29823 379
* 5 29967
= 29968 59
= 29967 1
* 28648 127
* 5 29971
* 28677 379
* 17 29973
= 29974 70
= 29973 1
* 379 20374
* 527 14865
= 29978 1
* 28655 527
* 28648 1
* 379 11499
= 29981 29982
spec 29505 379 29506
spec 29983 527 29984
* 5761 527
* 9228 534
= 29987 12175
refl 29986
law 29989
subst 29988 5761 28655 29701 29990
= 1 29987
* 9228 1
* 527 9035
= 29993 29994
spec 14930 127 14931
spec 29995 527 29996
subst 29992 29986 29977 29997 29990
subst 29979 29986 29980 29991 29998
subst 29979 29980 28658 29985 29999
* 379 3129
* 527 10871
= 30002 11499
refl 30001
law 30004
subst 30003 3129 20374 29512 30005
* 28677 1
* 527 15062
= 30007 30008
spec 14930 527 14931
spec 30009 127 30010
subst 29976 30001 29977 30006 30011
subst 29976 29977 28658 30000 30012
refl 29972
law 30014
subst 29975 29971 28658 30013 30015
* 29823 1
* 17 30007
= 30017 30018
spec 14948 28648 14949
spec 30019 127 30020
subst 29970 29972 28659 30016 30021
refl 29966
law 30023
subst 29969 29965 28659 30022 30024
* 29824 1
* 5 30017
= 30026 30027
spec 85 29817 12280
spec 30028 127 30029
subst 29964 29966 28660 30025 30030
refl 29961
law 30032
subst 29963 29955 28660 30031 30033
+ 1 29958
= 29959 30035
= 29957 1
* 29817 112
* 1 30038
* 29823 127
* 5 30040
= 30041 59
= 30040 1
* 28648 112
* 5 30044
* 28677 127
* 17 30046
= 30047 70
= 30046 1
* 379 12411
* 527 12306
= 30051 11499
refl 30050
law 30053
subst 30052 12411 14886 29318 30054
spec 30009 112 30010
subst 30049 30050 29118 30055 30056
subst 30049 29118 28649 29145 30057
refl 30045
law 30059
subst 30048 30044 28649 30058 30060
spec 30019 112 30020
subst 30043 30045 28650 30061 30062
refl 30039
law 30064
subst 30042 30038 28650 30063 30065
spec 30028 112 30029
subst 30037 30039 28651 30066 30067
refl 29956
law 30069
subst 30036 29954 28651 30068 30070
subst 29960 29961 29880 30034 30071
* 29824 128
+ 29957 30026
= 30073 30074
* 112 28880
* 17 30076
* 30077 8
* 30077 5
* 30077 1
+ 30079 30080
= 30078 30081
all 30082
spec 74 29818 3810
spec 30083 112 30084
spec 30075 127 30085
subst 29953 29956 29880 30072 30086
refl 29901
law 30088
subst 29952 29899 29880 30087 30089
subst 29905 29906 29881 29950 30090
* 29825 1
+ 30026 29327
= 30092 30093
+ 30077 5
* 30095 1
+ 30080 59
= 30096 30097
all 30098
spec 80 29818 3810
spec 30099 29295 30100
spec 30094 23991 30101
subst 29879 29901 29881 30091 30102
subst 29879 29881 28774 29898 30103
refl 29876
law 30105
subst 29878 29870 28774 30104 30106
+ 1 29873
= 29874 30108
= 29872 1
* 29676 112
+ 30111 29683
* 16711 127
+ 30113 29685
= 30114 1
+ 28647 29683
+ 28686 29685
= 30117 28719
refl 30116
law 30119
subst 30118 29683 28657 29715 30120
= 30114 29719
= 30113 1
* 1 29209
* 14941 127
* 5 30125
= 30126 59
= 30125 1
subst 30128 29203 28646 29208 29210
refl 30124
law 30130
subst 30127 29209 28646 30129 30131
spec 29712 112 29713
subst 30123 30124 28647 30132 30133
refl 30112
law 30135
subst 30122 30111 28647 30134 30136
subst 30115 30116 29851 30121 30137
* 16711 128
+ 30113 29710
= 30139 30140
* 16719 8
* 16719 5
* 16719 1
+ 30143 30144
= 30142 30145
all 30146
spec 74 29676 3810
spec 30147 112 30148
spec 30141 127 30149
subst 30110 30112 29851 30138 30150
refl 29871
law 30152
subst 30109 29869 29851 30151 30153
subst 29875 29876 29852 30107 30154
* 29826 1
+ 29710 30092
= 30156 30157
+ 16719 5
* 30159 1
+ 30144 59
= 30160 30161
all 30162
spec 80 29676 3810
spec 30163 29819 30164
spec 30158 23991 30165
subst 29850 29871 29852 30155 30166
subst 29850 29852 28699 29868 30167
refl 29847
law 30169
subst 29849 29841 28699 30168 30170
+ 1 29844
= 29845 30172
= 29843 1
+ 13762 29682
+ 14262 15143
= 30176 1
+ 14489 29682
+ 28684 15143
= 30179 28712
refl 30178
law 30181
subst 30180 29682 28654 29721 30182
+ 1 15143
= 30176 30184
refl 30175
law 30186
subst 30185 13762 14489 14497 30187
subst 30177 30178 29830 30183 30188
* 5707 128
+ 14262 14493
= 30190 30191
* 5719 8
* 5719 5
+ 30194 15187
= 30193 30195
all 30196
spec 74 64 3810
spec 30197 112 30198
spec 30192 127 30199
subst 30174 30175 29830 30189 30200
refl 29842
law 30202
subst 30173 29840 29830 30201 30203
subst 29846 29847 29831 30171 30204
* 29827 1
+ 14493 30156
= 30206 30207
spec 29349 29820 29350
spec 30208 23991 30209
subst 29829 29842 29831 30205 30210
subst 29829 29831 28669 29839 30211
* 29821 1262
* 29827 1717
= 30214 30206
refl 30213
law 30216
subst 30215 1262 23991 24016 30217
* 1 1717
= 28031 30219
= 28030 1
* 29356 29734
* 15211 29356
= 30223 1
+ 29677 29819
+ 29679 1
+ 16711 1
+ 5707 30227
= 30226 30228
+ 29345 1
+ 5719 8
= 30230 30231
all 30232
spec 23 64 3810
spec 30233 29676 30234
spec 30229 29819 30235
* 2958 29734
+ 29735 30237
* 14892 29356
+ 29736 30239
= 30240 1
+ 29677 30237
+ 29679 30239
= 30243 30226
= 30239 1
+ 29295 29818
+ 14893 1
+ 1 14893
= 30247 30248
spec 15 29295 3810
spec 30249 29818 30250
* 2958 9622
+ 29168 30252
* 14892 2958
+ 15216 30254
= 30255 1
+ 29295 30252
+ 14893 30254
= 30258 30247
= 30254 1
* 5 29533
* 5 28677
* 17 30262
= 30263 1
* 64 28648
spec 14495 28648 14496
* 59 28648
* 69 28677
* 1 28677
= 30268 30269
refl 30267
law 30271
subst 30270 59 64 14501 30272
= 1 30268
spec 84 28648 29373
subst 30274 30267 30261 30275 30272
subst 30264 30267 30265 30273 30276
subst 30264 30265 29818 30266 30277
* 527 9622
* 5 30279
* 534 2958
* 17 30281
= 30282 70
= 30281 1
* 1 9228
* 5 9251
= 30286 59
refl 30285
law 30288
subst 30287 9228 28648 29497 30289
* 12138 379
spec 29550 379 29551
* 11499 379
* 9261 527
= 30294 12138
refl 30293
law 30296
subst 30295 11499 12138 29379 30297
= 1 30294
spec 14929 379 29561
subst 30299 30293 30279 30300 30297
subst 30284 30293 30291 30298 30301
subst 30284 30291 30285 30292 30302
subst 30284 30285 29533 30290 30303
refl 30280
law 30305
subst 30283 30279 29533 30304 30306
spec 16930 9622 16931
subst 30260 30280 30261 30307 30308
subst 30260 30261 29818 30278 30309
refl 30257
law 30311
subst 30259 30252 29818 30310 30312
+ 1 30254
= 30255 30314
refl 30253
law 30316
subst 30315 29168 29295 29385 30317
subst 30256 30257 30246 30313 30318
* 14892 8
+ 15216 16928
= 30320 30321
* 14895 8
* 14895 5
+ 30324 15167
= 30323 30325
all 30326
spec 74 2958 3810
spec 30327 1 30328
spec 30322 9622 30329
subst 30245 30253 30246 30319 30330
subst 30245 30246 29819 30251 30331
refl 30242
law 30333
subst 30244 30237 29819 30332 30334
+ 1 30239
= 30240 30336
refl 30238
law 30338
subst 30337 29735 29677 29769 30339
subst 30241 30242 30225 30335 30340
spec 29397 29734 29398
subst 30224 30238 30225 30341 30342
subst 30224 30225 29821 30236 30343
* 29356 27458
* 15211 972
= 30346 29395
refl 30345
law 30348
subst 30347 27458 29734 29794 30349
* 1 972
= 28030 30351
refl 27459
law 30353
subst 30352 972 29356 29424 30354
subst 30221 30345 30222 30350 30355
subst 30221 30222 29821 30344 30356
refl 27460
law 30358
subst 30220 27459 29821 30357 30359
subst 28032 30213 29822 30218 30360
subst 28032 29822 28669 30212 30361
subst 28032 28669 28039 29816 30362
subst 28032 28039 10960 28645 30363
mp 27461 28029 30364
mp 27457 3810 30365
intro 30366
gen 30367
mp 14782 14783 30368
intro 30369
dne 30370
mp 27426 3810 30371
intro 30372
gen 30373
mp 14782 14783 30374
intro 30375
dne 30376
mp 27394 3810 30377
intro 30378
gen 30379
mp 14782 14783 30380
intro 30381
dne 30382
intro 30383
intro 30384
intro 30385
gen 30386
gen 30387
gen 30388
gen 30389
gen 30390
mp 1755 27369 30391
intro 30392
mp 1116 3810 3810
intro 30394
intro 30395
mp 1118 3810 30396
intro 30397
dne 30398
spec 1011 112 3810
mp 891 30400 3810
intro 30401
mp 1013 30399 30402
= 27098 112
= 27099 127
* 3321 534
= 30406 379
* 5761 705
= 30408 527
* 9228 794
= 30410 1
= 4752 1027
imp 30412 89
all 30413
imp 30414 89
+ 1032 794
= 17 30416
imp 30417 89
all 30418
imp 30419 89
imp 30420 89
imp 30415 30421
imp 30422 89
imp 30423 89
imp 1023 30424
imp 30425 89
imp 30426 89
imp 748 30427
imp 30428 89
imp 30429 89
all 30430
imp 30431 89
imp 30432 89
all 30433
imp 30434 89
= 6441 2111
imp 30436 89
all 30437
imp 30438 89
+ 2116 929
= 17 30440
imp 30441 89
all 30442
imp 30443 89
imp 30444 89
imp 30439 30445
imp 30446 89
imp 30447 89
imp 2108 30448
imp 30449 89
imp 30450 89
imp 748 30451
imp 30452 89
imp 30453 89
all 30454
imp 30455 89
imp 30456 89
all 30457
imp 30458 89
= 680 2111
imp 30460 89
all 30461
imp 30462 89
+ 2116 112
= 17 30464
imp 30465 89
all 30466
imp 30467 89
imp 30468 89
imp 30463 30469
imp 30470 89
imp 30471 89
imp 2108 30472
imp 30473 89
imp 30474 89
imp 748 30475
imp 30476 89
imp 30477 89
all 30478
imp 30479 89
imp 30480 89
all 30481
imp 30482 89
imp 30483 9566
imp 30459 30484
= 680 4772
imp 30486 89
all 30487
imp 30488 89
+ 4777 112
= 17 30490
imp 30491 89
all 30492
imp 30493 89
imp 30494 89
imp 30489 30495
imp 30496 89
imp 30497 89
imp 4770 30498
imp 30499 89
imp 30500 89
imp 748 30501
imp 30502 89
imp 30503 89
all 30504
imp 30505 89
imp 30506 89
all 30507
imp 30508 89
imp 30509 104
imp 14058 30510
all 30511
spec 1472 929 3810
spec 30512 527 30513
spec 30485 17 30514
mp 30435 30515 3810
mp 1052 30516 3810
subst 18007 527 17 30517 19879
* 9622 794
= 30519 112
= 2090 1064
imp 30521 89
all 30522
imp 30523 89
+ 1069 705
= 17 30525
imp 30526 89
all 30527
imp 30528 89
imp 30529 89
imp 30524 30530
imp 30531 89
imp 30532 89
imp 1060 30533
imp 30534 89
imp 30535 89
imp 748 30536
imp 30537 89
imp 30538 89
all 30539
imp 30540 89
imp 30541 89
all 30542
imp 30543 89
= 680 1027
imp 30545 89
all 30546
imp 30547 89
+ 1032 112
= 17 30549
imp 30550 89
all 30551
imp 30552 89
imp 30553 89
imp 30548 30554
imp 30555 89
imp 30556 89
imp 1023 30557
imp 30558 89
imp 30559 89
imp 748 30560
imp 30561 89
imp 30562 89
all 30563
imp 30564 89
imp 30565 89
all 30566
imp 30567 89
imp 30568 8680
imp 30435 30569
imp 30483 104
imp 5399 30571
all 30572
spec 1472 794 3810
spec 30573 379 30574
spec 30570 5 30575
mp 30544 30576 3810
mp 1089 30577 3810
subst 9062 379 5 30578 23847
* 70 794
= 30580 112
= 1002 1544
imp 30582 89
all 30583
imp 30584 89
+ 1549 534
= 17 30586
imp 30587 89
all 30588
imp 30589 89
imp 30590 89
imp 30585 30591
imp 30592 89
imp 30593 89
imp 1541 30594
imp 30595 89
imp 30596 89
imp 748 30597
imp 30598 89
imp 30599 89
all 30600
imp 30601 89
imp 30602 89
all 30603
imp 30604 89
= 2090 1509
imp 30606 89
all 30607
imp 30608 89
+ 1514 705
= 17 30610
imp 30611 89
all 30612
imp 30613 89
imp 30614 89
imp 30609 30615
imp 30616 89
imp 30617 89
imp 1506 30618
imp 30619 89
imp 30620 89
imp 748 30621
imp 30622 89
imp 30623 89
all 30624
imp 30625 89
imp 30626 89
all 30627
imp 30628 89
imp 13975 9452
imp 30629 30630
imp 16205 104
imp 1089 30632
all 30633
spec 1472 534 3810
spec 30634 127 30635
spec 30631 1 30636
mp 30605 30637 3810
imp 526 772
all 30639
all 30640
= 577 11188
imp 30642 89
all 30643
imp 30644 89
+ 11193 127
= 17 30646
imp 30647 89
all 30648
imp 30649 89
imp 30650 89
imp 30645 30651
imp 30652 89
imp 30653 89
imp 30641 30654
imp 30655 89
imp 30656 89
imp 748 30657
imp 30658 89
imp 30659 89
all 30660
imp 30661 89
imp 30662 89
all 30663
imp 30664 89
= 1014 12403
= 8679 15106
= 127 705
imp 30667 30668
spec 9561 534 9562
spec 30669 794 30670
+ 929 127
= 30672 1
= 1 12443
refl 12403
law 30675
subst 30674 12403 929 3810 30676
subst 30673 929 12403 30677 3810
mp 30666 30671 30678
subst 30665 112 534 30679 3810
mp 13902 30638 30680
subst 9033 127 1 30681 9569
subst 30581 1 127 30682 3810
subst 30520 5 379 30579 30683
subst 30411 17 527 30518 30684
intro 30685
mp 1091 3810 3810
intro 30687
intro 30688
mp 1093 3810 30689
intro 30690
dne 30691
mp 1091 30686 30692
intro 30693
mp 998 3810 3810
intro 30695
intro 30696
mp 1093 3810 30697
intro 30698
dne 30699
mp 998 30694 30700
intro 30701
mp 1094 3810 3810
intro 30703
intro 30704
mp 1096 3810 30705
intro 30706
dne 30707
mp 1094 30702 30708
intro 30709
mp 1089 3810 3810
intro 30711
intro 30712
mp 1096 3810 30713
intro 30714
dne 30715
mp 1089 30710 30716
intro 30717
mp 1097 3810 3810
intro 30719
intro 30720
mp 1099 3810 30721
intro 30722
dne 30723
mp 1097 30718 30724
intro 30725
mp 1052 3810 3810
intro 30727
intro 30728
mp 1099 3810 30729
intro 30730
dne 30731
mp 1052 30726 30732
intro 30733
mp 1100 3810 3810
intro 30735
intro 30736
mp 1102 3810 30737
intro 30738
dne 30739
mp 1100 30734 30740
intro 30741
mp 1015 3810 3810
intro 30743
intro 30744
mp 1102 3810 30745
intro 30746
dne 30747
mp 1015 30742 30748
intro 30749
mp 1103 30750 3810
mp 30409 3810 30751
intro 30752
gen 30753
mp 1105 3810 30754
intro 30755
dne 30756
mp 30407 3810 30757
intro 30758
gen 30759
mp 1108 3810 30760
intro 30761
dne 30762
mp 30405 3810 30763
intro 30764
gen 30765
mp 1111 3810 30766
intro 30767
dne 30768
mp 30404 3810 30769
intro 30770
gen 30771
mp 1114 30403 30772
intro 30773
dne 30774
intro 30775
intro 30776
intro 30777
intro 30778
intro 30779
gen 30780
gen 30781
gen 30782
gen 30783
gen 30784
gen 30785
gen 30786
mp 1485 30393 30787
intro 30788
imp 27300 17673
imp 30790 89
imp 30791 89
imp 748 30792
imp 30793 89
imp 30794 89
all 30795
imp 30796 89
imp 30797 89
all 30798
imp 30799 89
imp 27311 104
imp 30800 30801
all 30802
all 30803
imp 1472 30804
all 30805
imp 1372 104
imp 1197 30807
all 30808
all 30809
ind 1472
spec 1374 5 3810
mp 1197 30812 3810
subst 3338 51 1 27292 30813
intro 30814
intro 30815
gen 30816
gen 30817
mp 30810 30811 30818
= 17 303
imp 30820 89
imp 998 30821
imp 30822 89
imp 30823 89
all 30824
imp 17688 772
all 30826
all 30827
imp 30828 24479
imp 30829 89
imp 30830 89
imp 748 30831
imp 30832 89
imp 30833 89
all 30834
imp 30835 89
imp 30836 89
all 30837
imp 30838 89
= 5 586
imp 30840 89
imp 13714 30841
imp 30842 89
imp 30843 89
all 30844
imp 30845 89
imp 30839 30846
spec 1443 17 3810
spec 30847 5 30848
mp 30800 30849 3810
= 17 586
imp 30851 89
imp 13714 30852
imp 30853 89
imp 30854 89
all 30855
= 577 17693
imp 30857 89
all 30858
imp 30859 89
+ 17698 127
= 17 30861
imp 30862 89
all 30863
imp 30864 89
imp 30865 89
imp 30860 30866
imp 30867 89
imp 30868 89
imp 30828 30869
imp 30870 89
imp 30871 89
imp 748 30872
imp 30873 89
imp 30874 89
all 30875
imp 30876 89
imp 30877 89
all 30878
imp 30879 89
imp 12819 772
all 30881
all 30882
imp 30883 24502
imp 30884 89
imp 30885 89
imp 748 30886
imp 30887 89
imp 30888 89
all 30889
imp 30890 89
imp 30891 89
all 30892
imp 30893 89
= 5 27458
imp 30895 89
imp 14277 30896
imp 30897 89
imp 30898 89
all 30899
imp 30900 89
imp 30894 30901
spec 1443 112 3810
spec 30902 5 30903
mp 30880 30904 3810
= 12660 1
mp 30851 3810 3810
intro 30907
intro 30908
mp 30853 3810 30909
intro 30910
dne 30911
subst 3279 17 586 30912 4449
= 12660 27458
imp 14277 3338
imp 1287 30915
imp 13815 104
imp 1851 30917
all 30918
spec 30919 5 3810
spec 30916 1 30920
= 112 583
imp 30922 89
imp 1311 30923
mp 1311 3810 3810
intro 30925
intro 30926
mp 30924 3810 30927
intro 30928
dne 30929
mp 1311 30921 30930
mp 13714 3810 3810
intro 30932
intro 30933
mp 30853 3810 30934
intro 30935
dne 30936
mp 13714 30931 30937
refl 583
law 30939
subst 30914 5 1 30938 30940
subst 30906 586 17 30913 30941
mp 30922 3810 3810
intro 30943
intro 30944
mp 30924 3810 30945
intro 30946
dne 30947
subst 5705 583 17 30942 30948
mp 26293 3810 30949
intro 30950
gen 30951
mp 30856 30905 30952
intro 30953
dne 30954
mp 37 3810 30955
intro 30956
gen 30957
mp 30825 30850 30958
intro 30959
dne 30960
intro 30961
intro 30962
gen 30963
gen 30964
intro 30965
gen 30966
mp 30806 30819 30967
mp 1473 30789 30968
intro 30969
imp 30825 89
= 112 586
imp 30972 89
imp 13714 30973
imp 30974 89
imp 30975 89
all 30976
imp 30977 89
= 127 27458
imp 30979 89
imp 14277 30980
imp 30981 89
imp 30982 89
all 30983
imp 30984 89
spec 30983 1 3810
= 527 764
imp 30987 89
all 30988
imp 30989 89
imp 30990 89
imp 762 30991
imp 30992 89
imp 12712 30993
imp 968 30994
all 30995
all 30996
imp 30997 12736
imp 30998 89
imp 30999 89
imp 12705 31000
imp 31001 89
imp 31002 89
all 31003
imp 31004 89
spec 13712 17 3810
= 755 12761
imp 31007 89
all 31008
imp 31009 89
+ 12766 753
= 379 31011
imp 31012 89
all 31013
imp 31014 89
imp 31015 89
imp 31010 31016
imp 31017 89
imp 818 31018
imp 1403 31019
all 31020
all 31021
imp 31022 12675
imp 31023 89
imp 31024 89
imp 12759 31025
imp 31026 89
spec 31003 5 3810
+ 11188 1
= 31029 12800
imp 31030 89
all 31031
imp 31032 89
+ 12805 2677
= 527 31034
imp 31035 89
all 31036
imp 31037 89
imp 31038 89
imp 31033 31039
imp 31040 89
imp 12798 31041
imp 10287 31042
= 755 12821
imp 31044 89
all 31045
imp 31046 89
+ 12826 753
= 534 31048
imp 31049 89
all 31050
imp 31051 89
imp 31052 89
imp 31047 31053
imp 31054 89
imp 543 31055
imp 12819 31056
all 31057
spec 31058 5 3810
spec 31043 1 31059
mp 11231 31060 12858
mp 818 31061 3810
intro 31062
intro 31063
gen 31064
gen 31065
mp 31022 3810 31066
mp 12674 31067 3810
intro 31068
mp 31024 12785 31069
intro 31070
mp 31027 31028 31071
intro 31072
mp 31005 31006 31073
intro 31074
mp 13714 3810 31075
+ 1408 1
= 31077 12876
imp 31078 89
all 31079
imp 31080 89
+ 12881 1407
= 112 31082
imp 31083 89
all 31084
imp 31085 89
imp 31086 89
imp 31081 31087
imp 31088 89
spec 12930 586 12999
mp 12901 31090 3810
+ 973 1
= 31092 12903
imp 31093 89
all 31094
imp 31095 89
+ 12908 972
= 127 31097
imp 31098 89
all 31099
imp 31100 89
imp 31101 89
imp 31096 31102
imp 31103 89
imp 13020 31104
imp 13005 31105
imp 11231 31019
all 31107
spec 31108 127 3810
spec 31106 1 31109
mp 8095 31110 8139
mp 12674 31111 3810
mp 31089 31091 31112
mp 30972 31076 31113
intro 31114
mp 30975 30986 31115
intro 31116
mp 30985 3810 31117
intro 31118
gen 31119
mp 12676 12690 31120
intro 31121
dne 31122
intro 31123
mp 1389 3810 13055
intro 31125
dne 31126
mp 1387 31124 31127
intro 31128
mp 851 3810 3810
intro 31130
intro 31131
mp 1389 3810 31132
intro 31133
dne 31134
mp 851 31129 31135
intro 31136
mp 1390 3810 3810
intro 31138
intro 31139
mp 1392 3810 31140
intro 31141
dne 31142
mp 1390 31137 31143
intro 31144
mp 1392 3810 13079
intro 31146
dne 31147
mp 748 31145 31148
intro 31149
mp 1393 31150 3810
mp 30978 3810 31151
intro 31152
gen 31153
mp 1395 3810 31154
intro 31155
dne 31156
mp 30971 3810 31157
intro 31158
gen 31159
mp 1398 3810 31160
intro 31161
dne 31162
intro 31163
gen 31164
gen 31165
mp 1444 30970 31166
intro 31167
mp 1362 3810 13190
intro 31169
dne 31170
mp 1360 13187 31171
intro 31172
mp 775 3810 3810
intro 31174
intro 31175
mp 1362 3810 31176
intro 31177
dne 31178
mp 775 31173 31179
intro 31180
mp 1363 3810 3810
intro 31182
intro 31183
mp 1365 3810 31184
intro 31185
dne 31186
mp 1363 31181 31187
intro 31188
mp 1365 3810 13079
intro 31190
dne 31191
mp 748 31189 31192
intro 31193
mp 1366 31194 3810
mp 13105 3810 31195
intro 31196
gen 31197
mp 1368 3810 31198
intro 31199
dne 31200
mp 13104 3810 31201
intro 31202
gen 31203
mp 1371 3810 31204
intro 31205
dne 31206
intro 31207
gen 31208
mp 1375 31168 31209
intro 31210
imp 204 89
spec 574 1 3810
spec 573 5 31213
mp 31212 31214 3810
mp 186 3810 31215
intro 31216
dne 31217
intro 31218
gen 31219
gen 31220
mp 1348 31211 31221
intro 31222
mp 1261 3810 11034
spec 181 5 3810
imp 108 4866
imp 1762 31226
spec 12852 1 12853
spec 31227 5 31228
mp 186 31229 3810
mp 204 31230 3810
mp 26802 31225 31231
intro 31232
dne 31233
intro 31234
mp 1338 31224 31235
intro 31236
intro 31237
gen 31238
gen 31239
mp 1344 31223 31240
intro 31241
= 51 741
imp 31243 89
all 31244
imp 31245 89
imp 31246 89
imp 739 31247
imp 31248 89
= 51 333
imp 31250 89
all 31251
imp 31252 89
imp 31253 89
imp 322 31254
imp 31255 89
s 12276
+ 31257 1
= 31258 758
imp 31259 89
all 31260
imp 31261 89
+ 763 12276
= 51 31263
imp 31264 89
all 31265
imp 31266 89
imp 31267 89
imp 31262 31268
imp 31269 89
imp 31256 31270
imp 752 31271
all 31272
all 31273
imp 31249 89
imp 31274 31275
imp 31276 89
imp 31277 89
imp 31249 31278
imp 31279 89
imp 31280 89
all 31281
imp 31282 89
spec 1256 51 3810
s 5098
= 733 31285
imp 31286 89
all 31287
imp 31288 89
* 1 31285
+ 31290 51
= 51 31291
imp 31292 89
all 31293
imp 31294 89
imp 31295 89
imp 31289 31296
imp 31297 89
* 168 51
s 31299
= 7 31300
imp 31301 89
all 31302
imp 31303 89
* 1 31300
+ 31305 5
= 51 31306
imp 31307 89
all 31308
imp 31309 89
imp 31310 89
imp 31304 31311
imp 31312 89
+ 10772 1
* 756 51
s 31315
= 31314 31316
imp 31317 89
all 31318
imp 31319 89
* 1 31316
+ 31321 9931
= 51 31322
imp 31323 89
all 31324
imp 31325 89
imp 31326 89
imp 31320 31327
imp 31328 89
imp 31313 31329
imp 752 31330
all 31331
all 31332
imp 31298 89
imp 31333 31334
imp 31335 89
imp 31336 89
imp 31298 31337
imp 31338 89
spec 31281 51 3810
+ 732 0
= 31341 31285
spec 31287 0 3810
= 31341 1
= 1 31285
= 31285 1
= 31285 193
refl 31285
law 31348
subst 31347 5098 51 5112 31349
subst 31346 732 4323 4342 31350
subst 31345 31285 4323 31351 31349
+ 4323 0
add0 4323
law 31354
= 31341 4396
refl 31341
law 31357
subst 31356 732 4323 4342 31358
subst 31344 31353 4323 31355 31359
subst 31344 4323 31285 31352 31360
mp 31342 31343 31361
intro 31362
mp 31289 3810 31363
* 0 31285
+ 31365 51
= 51 31366
spec 31293 0 3810
= 1 31366
= 31366 1
= 31366 10764
= 31365 1
* 0 4323
spec 49 4323 3810
= 31365 48
refl 31365
law 31376
subst 31375 31285 4323 31351 31377
subst 31372 31373 0 31374 31378
refl 31366
law 31380
subst 31371 31365 0 31379 31381
subst 31370 17488 51 17489 31382
subst 31369 31366 51 31383 31381
mp 31367 31368 31384
intro 31385
mp 31295 31364 31386
intro 31387
mp 31298 3810 31388
= 2 17
imp 31390 89
all 31391
imp 31392 89
imp 97 4866
imp 24204 31394
spec 12852 0 12853
spec 31395 5 31396
mp 752 31397 3810
spec 97 5 3810
mp 31393 31398 31399
mp 26802 31225 31400
intro 31401
dne 31402
intro 31403
intro 31404
gen 31405
gen 31406
mp 31333 3810 31407
mp 31298 31408 31388
intro 31409
mp 31336 31389 31410
intro 31411
mp 31339 31340 31412
intro 31413
mp 31283 31284 31414
intro 31415
gen 31416
mp 1259 31242 31417
intro 31418
imp 752 1136
= 1138 379
imp 1287 1206
imp 31422 89
imp 31423 89
imp 31421 31424
imp 31425 89
imp 31426 89
all 31427
imp 31428 89
imp 31429 89
all 31430
imp 31431 89
imp 31432 89
all 31433
imp 31434 89
imp 31435 89
all 31436
imp 31437 89
imp 31393 31438
imp 31439 89
imp 31420 31440
imp 31441 89
* 55 51
= 31443 1
= 17562 5
+ 0 17
= 31446 17
= 31443 5
imp 24204 1136
= 1138 527
imp 928 1206
imp 31451 89
imp 31452 89
imp 31450 31453
imp 31454 89
imp 31455 89
all 31456
imp 31457 89
imp 31458 89
all 31459
imp 31460 89
imp 31461 89
all 31462
imp 31463 89
imp 31464 89
all 31465
imp 31466 89
imp 9124 31467
imp 31468 89
imp 31449 31469
imp 31470 89
imp 31448 31471
imp 1433 31472
imp 787 31473
imp 1468 31474
imp 31447 31475
= 1138 112
imp 24415 1136
= 2 127
imp 31479 89
all 31480
imp 31481 89
= 1138 534
imp 1827 1206
imp 31484 89
imp 31485 89
imp 31483 31486
imp 31487 89
imp 31488 89
all 31489
imp 31490 89
imp 31491 89
all 31492
imp 31493 89
imp 31494 89
all 31495
imp 31496 89
imp 31497 89
all 31498
imp 31499 89
imp 31482 31500
imp 31501 89
imp 31478 31502
imp 31503 89
imp 1199 31504
imp 998 31505
imp 1197 31506
imp 26867 31507
imp 31477 31508
all 31509
+ 0 127
= 31511 127
= 900 0
imp 31513 89
all 31514
imp 31515 89
imp 31516 1136
= 2 379
imp 31518 89
all 31519
imp 31520 89
= 1138 705
imp 1534 1206
imp 31523 89
imp 31524 89
imp 31522 31525
imp 31526 89
imp 31527 89
all 31528
imp 31529 89
imp 31530 89
all 31531
imp 31532 89
imp 31533 89
all 31534
imp 31535 89
imp 31536 89
all 31537
imp 31538 89
imp 31521 31539
imp 31540 89
imp 31517 31541
imp 31542 89
imp 1199 31543
imp 13714 31544
imp 1197 31545
imp 1173 31546
imp 31512 31547
all 31548
all 31549
= 3443 0
imp 31551 89
all 31552
imp 31553 89
imp 31554 1136
= 2 527
imp 31556 89
all 31557
imp 31558 89
= 1138 794
imp 3479 1206
imp 31561 89
imp 31562 89
imp 31560 31563
imp 31564 89
imp 31565 89
all 31566
imp 31567 89
imp 31568 89
all 31569
imp 31570 89
imp 31571 89
all 31572
imp 31573 89
imp 31574 89
all 31575
imp 31576 89
imp 31559 31577
imp 31578 89
imp 31555 31579
imp 31580 89
imp 1199 31581
imp 998 31582
imp 1197 31583
imp 1287 31584
imp 31421 31585
all 31586
all 31587
all 31588
= 1002 0
imp 31590 89
all 31591
imp 31592 89
imp 31593 1007
= 2 534
imp 31595 89
all 31596
imp 31597 89
= 1138 929
imp 1197 1095
imp 31600 89
imp 31601 89
imp 1052 31602
imp 31603 89
imp 31604 89
imp 31599 31605
imp 31606 89
imp 31607 89
all 31608
imp 31609 89
imp 31610 89
all 31611
imp 31612 89
imp 31613 89
all 31614
imp 31615 89
imp 31616 89
all 31617
imp 31618 89
imp 31598 31619
imp 31620 89
imp 31594 31621
imp 31622 89
imp 1000 31623
imp 998 31624
imp 1197 31625
imp 928 31626
imp 31450 31627
all 31628
all 31629
all 31630
all 31631
spec 27047 0 27048
spec 31632 51 31633
spec 31589 5 31634
spec 31550 1 31635
spec 31510 51 31636
spec 31476 1 31637
spec 3 5 3810
mp 31445 31638 31639
mp 843 31640 3810
mp 787 31641 3810
mp 843 31642 3810
* 734 51
= 31644 1
= 31644 52
refl 31443
law 31647
subst 31646 55 1 29783 31648
subst 31645 52 1 14548 31649
mp 31444 31643 31650
mp 31442 3810 31651
intro 31652
gen 31653
mp 887 26798 31654
intro 31655
dne 31656
gen 31657
mp 1228 31419 31658
intro 31659
spec 181 527 3810
imp 5245 7959
imp 6407 31662
= 4752 17
imp 31664 89
all 31665
imp 31666 89
imp 108 18346
imp 31667 31668
all 31669
spec 125 844 3810
spec 31670 379 31671
spec 31663 527 31672
mp 1006 31673 3810
mp 1013 31674 30402
mp 27001 31661 31675
intro 31676
dne 31677
intro 31678
mp 1008 3810 31679
= 3074 794
imp 13815 4024
imp 31682 89
imp 31683 89
imp 3639 31684
imp 31685 89
imp 31686 89
imp 3479 31687
imp 31688 89
imp 31689 89
imp 31681 31690
imp 31691 89
imp 31692 89
all 31693
imp 31694 89
imp 31695 89
all 31696
imp 31697 89
imp 31698 89
all 31699
imp 31700 89
spec 1113 112 3810
= 12414 705
imp 28280 89
imp 14277 31704
imp 31705 89
imp 31706 89
imp 1569 31707
imp 31708 89
imp 31709 89
imp 13878 31710
imp 31711 89
imp 31712 89
imp 31703 31713
imp 31714 89
imp 31715 89
all 31716
imp 31717 89
imp 31718 89
all 31719
imp 31720 89
spec 31699 17 3810
= 3085 534
imp 28272 89
imp 13714 31724
imp 31725 89
imp 31726 89
imp 928 31727
imp 31728 89
imp 31729 89
imp 13791 31730
imp 31731 89
imp 31732 89
imp 31723 31733
imp 31734 89
imp 31735 89
all 31736
imp 31737 89
spec 31719 5 3810
spec 31736 1 3810
mp 891 3810 3810
mp 928 3810 3810
mp 964 3810 3810
mp 1000 30695 3810
intro 31744
mp 1648 31743 31745
intro 31746
mp 1765 31742 31747
intro 31748
mp 1768 31741 31749
intro 31750
mp 1771 31740 31751
intro 31752
mp 31738 31739 31753
intro 31754
mp 31721 31722 31755
intro 31756
mp 31701 31702 31757
intro 31758
intro 31759
mp 1116 31680 31760
intro 31761
intro 31762
intro 31763
intro 31764
intro 31765
intro 31766
gen 31767
gen 31768
gen 31769
gen 31770
gen 31771
gen 31772
gen 31773
mp 1131 31660 31774
intro 31775
imp 1399 89
all 31777
imp 31778 89
imp 888 31779
all 31780
imp 1372 89
all 31782
imp 31783 89
ind 888
spec 31782 51 3810
mp 787 31786 3810
intro 31787
mp 31784 31785 31788
imp 27311 89
all 31790
imp 31791 89
spec 31790 58 3810
s 10092
+ 31794 1
= 31795 11236
imp 31796 89
all 31797
imp 31798 89
+ 11241 10092
= 17 31800
imp 31801 89
all 31802
imp 31803 89
imp 31804 89
imp 31799 31805
imp 31806 89
imp 31807 89
imp 27300 31808
imp 31809 89
imp 31810 89
imp 748 31811
imp 31812 89
imp 31813 89
all 31814
imp 31815 89
imp 31816 89
all 31817
imp 31818 89
imp 1433 31819
spec 884 5 3810
spec 31820 1 31821
mp 843 31822 3810
mp 882 31793 31823
intro 31824
mp 31792 3810 31825
intro 31826
gen 31827
mp 887 3810 31828
intro 31829
dne 31830
intro 31831
gen 31832
mp 31781 31789 31833
mp 889 31776 31834
intro 31835
* 578 127
s 31837
+ 31838 1
= 31839 11236
imp 31840 89
all 31841
imp 31842 89
+ 11241 31837
= 17 31844
imp 31845 89
all 31846
imp 31847 89
imp 31848 89
imp 31843 31849
imp 31850 89
imp 31851 89
imp 27300 31852
imp 31853 89
imp 31854 89
imp 748 31855
imp 31856 89
imp 31857 89
all 31858
imp 31859 89
imp 31860 89
all 31861
imp 31862 89
* 844 379
s 31864
+ 31865 1
= 31866 17693
imp 31867 89
all 31868
imp 31869 89
+ 17698 31864
= 17 31871
imp 31872 89
all 31873
imp 31874 89
imp 31875 89
imp 31870 31876
imp 31877 89
imp 31878 89
imp 30828 31879
imp 31880 89
imp 31881 89
imp 748 31882
imp 31883 89
imp 31884 89
all 31885
imp 31886 89
imp 31887 89
all 31888
imp 31889 89
imp 31878 20447
imp 31891 89
imp 31892 89
all 31893
imp 31894 89
imp 31895 89
all 31896
* 298 17
spec 20479 31898 20504
* 1001 527
s 31900
+ 31901 1
= 31902 17847
imp 31903 89
all 31904
imp 31905 89
+ 17852 31900
= 17 31907
imp 31908 89
all 31909
imp 31910 89
imp 31911 89
imp 31906 31912
imp 31913 89
imp 31914 89
imp 30883 31915
imp 31916 89
imp 31917 89
imp 748 31918
imp 31919 89
imp 31920 89
all 31921
imp 31922 89
imp 31923 89
all 31924
imp 31925 89
* 937 534
s 31927
+ 31928 1
= 31929 17881
imp 31930 89
all 31931
imp 31932 89
+ 17886 31927
= 17 31934
imp 31935 89
all 31936
imp 31937 89
imp 31938 89
imp 31933 31939
imp 31940 89
imp 31941 89
imp 26200 31942
imp 31943 89
imp 31944 89
imp 748 31945
imp 31946 89
imp 31947 89
all 31948
imp 31949 89
imp 31950 89
all 31951
imp 31952 89
= 379 764
imp 31954 89
all 31955
imp 31956 89
imp 31957 89
imp 762 31958
imp 31959 89
imp 12683 31960
imp 12819 31961
all 31962
all 31963
= 112 31907
imp 31965 89
all 31966
imp 31967 89
imp 31968 89
imp 31906 31969
imp 31970 89
imp 31971 89
imp 31964 31972
imp 31973 89
imp 31974 89
imp 20570 31975
imp 31976 89
imp 31977 89
all 31978
imp 31979 89
spec 31951 5 3810
spec 31978 1 3810
= 755 20639
imp 31983 89
all 31984
imp 31985 89
+ 20644 753
= 527 31987
imp 31988 89
all 31989
imp 31990 89
imp 31991 89
imp 31986 31992
imp 31993 89
spec 20688 58 20692
mp 20657 31995 20701
= 31029 18516
imp 31997 89
all 31998
imp 31999 89
+ 18521 2677
= 534 32001
imp 32002 89
all 32003
imp 32004 89
imp 32005 89
imp 32000 32006
imp 32007 89
imp 20714 32008
imp 9277 32009
= 755 20730
imp 32011 89
all 32012
imp 32013 89
+ 20735 753
= 705 32015
imp 32016 89
all 32017
imp 32018 89
imp 32019 89
imp 32014 32020
imp 32021 89
imp 714 32022
imp 933 32023
all 32024
spec 32025 5 3810
spec 32010 1 32026
mp 968 32027 3810
mp 20442 32028 20908
mp 31994 31996 32029
intro 32030
mp 968 32031 20925
mp 771 3810 32032
intro 32033
* 6 17
s 32035
+ 32036 1
= 32037 20934
imp 32038 89
all 32039
imp 32040 89
+ 20939 32035
= 379 32042
imp 32043 89
all 32044
imp 32045 89
imp 32046 89
imp 32041 32047
imp 32048 89
+ 903 1
= 32050 20950
imp 32051 89
all 32052
imp 32053 89
+ 20955 902
= 379 32055
imp 32056 89
all 32057
imp 32058 89
imp 32059 89
imp 32054 32060
imp 32061 89
subst 32062 527 1 21125 3810
subst 32049 534 5 20948 32063
mp 771 3810 32064
intro 32065
mp 20637 32034 32066
intro 32067
dne 32068
intro 32069
intro 32070
gen 32071
gen 32072
mp 30828 3810 32073
mp 31878 32074 3810
intro 32075
mp 31881 20635 32076
intro 32077
mp 31884 31982 32078
intro 32079
mp 31980 31981 32080
intro 32081
intro 32082
mp 31891 3810 21149
intro 32084
dne 32085
mp 20446 32083 32086
intro 32087
mp 31878 3810 3810
intro 32089
intro 32090
mp 31891 3810 32091
intro 32092
dne 32093
mp 31878 32088 32094
intro 32095
mp 31892 32096 3810
mp 31953 3810 32097
intro 32098
gen 32099
mp 31894 3810 32100
intro 32101
dne 32102
mp 31926 3810 32103
intro 32104
gen 32105
mp 31897 31899 32106
intro 32107
dne 32108
intro 32109
mp 833 3810 21179
intro 32111
dne 32112
mp 694 32110 32113
intro 32114
mp 831 3810 3810
intro 32116
intro 32117
mp 833 3810 32118
intro 32119
dne 32120
mp 831 32115 32121
intro 32122
mp 834 3810 3810
intro 32124
intro 32125
mp 836 3810 32126
intro 32127
dne 32128
mp 834 32123 32129
intro 32130
mp 836 3810 13079
intro 32132
dne 32133
mp 748 32131 32134
intro 32135
mp 837 32136 3810
mp 31890 3810 32137
intro 32138
gen 32139
mp 839 3810 32140
intro 32141
dne 32142
mp 31863 3810 32143
intro 32144
gen 32145
mp 842 3810 32146
intro 32147
dne 32148
intro 32149
gen 32150
gen 32151
mp 885 31836 32152
intro 32153
imp 25188 89
all 32155
imp 803 89
all 32157
imp 32158 89
= 929 333
imp 32160 89
all 32161
imp 32162 89
imp 32163 89
imp 322 32164
imp 32165 89
imp 32166 89
all 32167
imp 32168 89
all 32169
spec 350 527 3810
spec 32170 379 32171
spec 32159 5 32172
= 169 20085
imp 32174 89
all 32175
imp 32176 89
+ 20090 17
= 534 32178
imp 32179 89
all 32180
imp 32181 89
imp 32182 89
imp 32177 32183
imp 32184 89
= 7 20085
imp 32186 89
all 32187
imp 32188 89
+ 20090 5
= 534 32190
imp 32191 89
all 32192
imp 32193 89
imp 32194 89
imp 32189 32195
imp 32196 89
imp 32197 104
imp 32185 32198
= 7 20154
imp 32200 89
all 32201
imp 32202 89
+ 20159 5
= 705 32204
imp 32205 89
all 32206
imp 32207 89
imp 32208 89
imp 32203 32209
imp 32210 89
imp 32211 104
imp 20167 32212
all 32213
= 7 18402
imp 32215 89
all 32216
imp 32217 89
+ 18407 5
= 794 32219
imp 32220 89
all 32221
imp 32222 89
imp 32223 89
imp 32218 32224
imp 32225 89
imp 32226 104
imp 18415 32227
all 32228
all 32229
= 929 477
imp 32231 89
all 32232
imp 32233 89
imp 32234 89
imp 475 32235
imp 32236 89
= 929 632
imp 32238 89
all 32239
imp 32240 89
imp 32241 89
imp 631 32242
imp 32243 89
imp 32244 104
imp 32237 32245
all 32246
all 32247
all 32248
spec 645 379 3810
spec 32249 127 32250
spec 32230 17 32251
spec 32214 1 32252
spec 32199 5 32253
imp 24936 32197
imp 1608 32255
imp 698 20776
all 32257
spec 32258 17 3810
spec 32256 1 32259
mp 1942 32260 3810
mp 25188 32261 3810
mp 12798 32254 32262
mp 12972 32263 3810
subst 24936 1 5 32264 3810
mp 2351 3810 32265
intro 32266
gen 32267
mp 32156 32173 32268
intro 32269
dne 32270
intro 32271
intro 32272
intro 32273
gen 32274
gen 32275
gen 32276
gen 32277
gen 32278
gen 32279
gen 32280
mp 828 32154 32281
intro 32282
= 51 764
imp 32284 89
all 32285
imp 32286 89
imp 32287 89
imp 762 32288
imp 32289 89
imp 31256 32290
imp 752 32291
all 32292
all 32293
imp 32294 31275
imp 32295 89
imp 32296 89
imp 31249 32297
imp 32298 89
imp 32299 89
all 32300
imp 32301 89
spec 785 51 3810
= 755 31316
imp 32304 89
all 32305
imp 32306 89
+ 31321 753
= 51 32308
imp 32309 89
all 32310
imp 32311 89
imp 32312 89
imp 32307 32313
imp 32314 89
imp 31313 32315
imp 752 32316
all 32317
all 32318
imp 32319 31334
imp 32320 89
imp 32321 89
imp 31298 32322
imp 32323 89
spec 32300 51 3810
mp 32319 3810 31407
mp 31298 32326 31388
intro 32327
mp 32321 31389 32328
intro 32329
mp 32324 32325 32330
intro 32331
mp 32302 32303 32332
intro 32333
mp 787 32283 32334
intro 32335
imp 378 283
imp 244 32337
all 32338
= 3438 5
imp 32340 89
all 32341
imp 32342 89
imp 32343 89
imp 32339 32344
imp 32345 89
imp 32346 89
imp 244 32347
imp 32348 89
imp 32349 89
all 32350
= 7034 5
imp 32352 89
all 32353
imp 32354 89
imp 32355 89
imp 286 32356
imp 32357 89
imp 32358 89
imp 244 32359
imp 32360 89
imp 32361 89
all 32362
imp 32363 89
spec 296 113 3810
spec 32364 5 32365
imp 1403 24588
all 32367
all 32368
imp 32369 89
imp 1456 32370
imp 32371 89
imp 32372 89
all 32373
imp 32374 89
imp 32375 89
all 32376
imp 32377 89
imp 714 665
imp 698 32379
all 32380
all 32381
imp 32382 89
all 32383
imp 4483 283
imp 244 32385
all 32386
imp 803 665
imp 1403 32388
all 32389
all 32390
imp 32391 89
all 32392
imp 32393 89
imp 7119 32394
imp 32387 32395
imp 244 32396
imp 20775 665
imp 526 32398
all 32399
all 32400
imp 32401 89
all 32402
imp 32403 89
imp 5245 32404
imp 286 32405
imp 244 32406
all 32407
imp 24963 665
imp 526 32409
all 32410
all 32411
imp 32412 89
all 32413
imp 32414 89
imp 12847 32415
imp 286 32416
imp 244 32417
all 32418
all 32419
spec 678 127 3810
spec 32420 112 32421
spec 32408 17 32422
spec 32397 1 32423
mp 244 32424 3810
mp 32339 32425 3810
= 3246 3437
imp 32427 89
all 32428
imp 32429 89
= 1009 1802
imp 32431 89
all 32432
imp 32433 89
imp 32355 7119
imp 32434 32435
spec 8707 5793 8709
spec 32436 1 32437
= 5793 5793
spec 32428 5 3810
refl 5793
law 32441
mp 32439 32440 32442
intro 32443
mp 32430 32438 32444
mp 32343 32445 3810
mp 4619 32426 32446
imp 20775 340
imp 968 32448
all 32449
all 32450
imp 32451 89
imp 26855 32452
imp 32453 89
imp 32454 89
all 32455
imp 32456 89
imp 32457 89
all 32458
imp 32459 89
= 577 31794
imp 32461 89
all 32462
imp 32463 89
* 1 31794
+ 32465 127
= 5 32466
imp 32467 89
all 32468
imp 32469 89
imp 32470 89
imp 32464 32471
imp 32472 89
= 127 20435
imp 32474 89
all 32475
imp 32476 89
imp 32477 89
imp 20433 32478
imp 32479 89
= 112 20435
imp 32481 89
all 32482
imp 32483 89
imp 32484 89
imp 20433 32485
imp 32486 89
imp 32480 32487
imp 1403 32488
all 32489
all 32490
imp 32491 89
imp 32473 32492
imp 32493 89
imp 32494 89
all 32495
imp 4483 431
imp 244 32497
all 32498
imp 6994 512
imp 244 32500
all 32501
s 14785
= 169 32503
imp 32504 89
all 32505
imp 32506 89
* 1 32503
+ 32508 17
= 5 32509
imp 32510 89
all 32511
imp 32512 89
imp 32513 89
imp 32507 32514
imp 32515 89
= 379 536
imp 32517 89
all 32518
imp 32519 89
imp 32520 89
imp 533 32521
imp 32522 89
imp 32523 550
imp 968 32524
all 32525
all 32526
imp 32527 89
imp 32516 32528
imp 32529 89
imp 32530 89
all 32531
imp 32532 89
imp 279 32533
imp 32502 32534
imp 508 32535
imp 279 383
imp 244 32537
all 32538
= 5 12965
imp 32540 89
all 32541
imp 32542 89
imp 32543 89
imp 12964 32544
imp 32545 89
= 527 707
imp 32547 89
all 32548
imp 32549 89
imp 32550 89
imp 704 32551
imp 32552 89
= 112 707
imp 32554 89
all 32555
imp 32556 89
imp 32557 89
imp 704 32558
imp 32559 89
imp 32553 32560
imp 526 32561
all 32562
all 32563
imp 32564 89
imp 32546 32565
imp 32566 89
imp 32567 89
all 32568
imp 32569 89
imp 378 32570
imp 32539 32571
imp 374 32572
all 32573
spec 566 1 3810
spec 565 5 32575
spec 32574 112 32576
spec 32536 17 32577
mp 240 32578 3810
mp 32499 32579 3810
= 7034 17
imp 32581 89
all 32582
imp 32583 89
= 113 1802
imp 32585 89
all 32586
imp 32587 89
= 128 7130
imp 32589 89
all 32590
imp 32591 89
imp 7234 650
imp 32592 32593
all 7111
spec 125 17 3810
spec 32595 3437 32596
spec 32594 5 32597
= 7257 3437
spec 32586 379 3810
spec 5053 379 5054
mp 32599 32600 32601
intro 32602
mp 32588 32598 32603
mp 32584 32604 3810
mp 117 32580 32605
imp 20798 340
imp 1143 32607
all 32608
all 32609
imp 32610 89
imp 11533 32611
imp 32612 89
imp 32613 89
all 32614
imp 32615 89
imp 32616 89
all 32617
imp 32618 89
spec 32617 1 3810
imp 803 32487
imp 1403 32621
all 32622
all 32623
imp 32624 89
imp 32473 32625
imp 32626 89
spec 32455 17 3810
mp 32473 3810 3810
= 379 20707
imp 32630 89
all 32631
imp 32632 89
imp 32633 89
imp 20706 32634
imp 32635 89
= 127 20707
imp 32637 89
all 32638
imp 32639 89
imp 32640 89
imp 20706 32641
imp 32642 89
imp 32636 32643
imp 9250 32644
= 379 707
imp 32646 89
all 32647
imp 32648 89
imp 32649 89
imp 704 32650
imp 32651 89
imp 32553 32652
imp 1143 32653
all 32654
spec 32655 5 3810
spec 32645 1 32656
mp 1403 32657 3810
= 7 2233
imp 32659 89
all 32660
imp 32661 89
+ 2238 5
= 929 32663
imp 32664 89
all 32665
imp 32666 89
imp 32667 89
imp 32662 32668
imp 32669 89
imp 32670 32636
imp 9250 32671
imp 20798 32553
imp 1143 32673
all 32674
spec 32675 5 3810
spec 32672 1 32676
mp 1403 32677 3810
mp 803 32678 3810
mp 32480 32658 32679
intro 32680
intro 32681
gen 32682
gen 32683
mp 32624 32629 32684
intro 32685
mp 32627 32628 32686
intro 32687
mp 32457 32620 32688
intro 32689
intro 32690
mp 32491 3810 3810
intro 32692
intro 32693
mp 32493 3810 32694
intro 32695
dne 32696
mp 32491 32691 32697
intro 32698
intro 32629
intro 32700
mp 32493 3810 32701
intro 32702
dne 32703
mp 32473 32699 32704
intro 32705
mp 32494 32706 3810
mp 32619 3810 32707
intro 32708
gen 32709
mp 32496 32606 32710
intro 32711
dne 32712
mp 32460 3810 32713
intro 32714
gen 32715
mp 32384 32447 32716
intro 32717
dne 32718
intro 32719
mp 32343 3810 3810
intro 32721
intro 32722
mp 32345 3810 32723
intro 32724
dne 32725
mp 32343 32720 32726
intro 32727
mp 32339 3810 3810
intro 32729
intro 32730
mp 32345 3810 32731
intro 32732
dne 32733
mp 32339 32728 32734
intro 32735
mp 32346 3810 3810
intro 32737
intro 32738
mp 32348 3810 32739
intro 32740
dne 32741
mp 32346 32736 32742
intro 32743
mp 244 3810 3810
intro 32745
intro 32746
mp 32348 3810 32747
intro 32748
dne 32749
mp 244 32744 32750
intro 32751
mp 32349 32752 3810
mp 32378 3810 32753
intro 32754
gen 32755
mp 32351 32366 32756
intro 32757
dne 32758
gen 32759
gen 32760
gen 32761
gen 32762
mp 731 32336 32763
intro 32764
imp 714 32487
imp 5787 32766
all 32767
all 32768
imp 32769 89
all 32770
imp 32771 89
imp 279 32772
all 32773
spec 32773 5 3810
spec 92 5 3810
mp 26807 32775 32776
intro 32777
= 169 576
imp 32779 89
all 32780
imp 32781 89
imp 32782 32766
all 32783
all 32784
imp 32785 89
all 32786
imp 32787 89
imp 438 32788
imp 32773 32789
all 32790
imp 752 666
all 32792
all 32793
imp 32794 89
all 32795
imp 32796 89
imp 31393 32797
ind 32773
= 0 333
imp 32800 89
all 32801
imp 32802 89
imp 32803 89
imp 322 32804
imp 32805 89
imp 20442 32806
imp 752 32807
all 32808
all 32809
spec 32795 0 3810
mp 32810 32811 31407
intro 32812
intro 32813
mp 32798 32799 32814
mp 279 3810 3810
= 169 578
imp 32817 89
all 32818
imp 32819 89
imp 803 550
imp 32820 32821
all 32822
all 32823
imp 32824 89
all 32825
imp 32826 89
imp 20714 89
all 32828
imp 714 89
all 32830
imp 32831 89
= 794 333
imp 32833 89
all 32834
imp 32835 89
imp 32836 89
imp 322 32837
imp 32838 89
imp 32839 89
all 32840
imp 32841 89
all 32842
spec 350 379 3810
spec 32843 127 32844
spec 32832 5 32845
imp 20775 32560
imp 848 32847
all 32848
all 32849
imp 32850 89
all 32851
imp 32852 89
= 169 24911
imp 32854 89
all 32855
imp 32856 89
+ 24916 17
= 5 32858
imp 32859 89
all 32860
imp 32861 89
imp 32862 89
imp 32857 32863
imp 32864 89
imp 32652 32560
imp 698 32866
all 32867
all 32868
imp 32869 89
imp 32865 32870
imp 32871 89
imp 32872 89
all 32873
= 59 527
imp 32875 89
all 32876
imp 32877 89
imp 4483 32878
imp 244 32879
all 32880
* 578 527
s 32882
= 169 32883
imp 32884 89
all 32885
imp 32886 89
* 1 32883
+ 32888 17
= 5 32889
imp 32890 89
all 32891
imp 32892 89
imp 32893 89
imp 32887 32894
imp 32895 89
= 527 796
imp 32897 89
all 32898
imp 32899 89
imp 32900 89
imp 793 32901
imp 32902 89
= 112 796
imp 32904 89
all 32905
imp 32906 89
imp 32907 89
imp 793 32908
imp 32909 89
imp 32903 32910
imp 1403 32911
all 32912
all 32913
imp 32914 89
imp 32896 32915
imp 32916 89
imp 32917 89
all 32918
imp 32919 89
imp 4483 32920
imp 32881 32921
imp 9017 32922
= 231 527
imp 32924 89
all 32925
imp 32926 89
= 59 534
imp 32928 89
all 32929
imp 32930 89
imp 279 32931
imp 244 32932
all 32933
= 5 2344
imp 32935 89
all 32936
imp 32937 89
imp 32938 89
imp 2342 32939
imp 32940 89
= 534 20768
imp 32942 89
all 32943
imp 32944 89
imp 32945 89
imp 20766 32946
imp 32947 89
= 112 20768
imp 32949 89
all 32950
imp 32951 89
imp 32952 89
imp 20766 32953
imp 32954 89
imp 32948 32955
imp 526 32956
all 32957
all 32958
imp 32959 89
imp 32941 32960
imp 32961 89
imp 32962 89
all 32963
imp 32964 89
imp 6994 32965
imp 32934 32966
imp 32927 32967
all 32968
= 705 536
imp 32970 89
all 32971
imp 32972 89
imp 32973 89
imp 533 32974
imp 32975 89
imp 32976 550
imp 526 32977
all 32978
all 32979
imp 32980 89
imp 522 32981
imp 32982 89
imp 32983 89
all 32984
imp 32985 89
imp 279 32986
imp 515 32987
imp 508 32988
all 32989
all 32990
spec 566 5 3810
spec 32991 112 32992
spec 32969 17 32993
spec 32923 1 32994
mp 374 32995 3810
imp 6666 32878
imp 244 32997
spec 32998 1 3810
mp 244 32999 3810
imp 4619 108
imp 25814 33001
spec 125 1 3810
spec 124 112 33003
spec 33002 379 33004
mp 378 33005 3810
mp 4593 33006 3810
mp 6994 33000 33007
intro 33008
intro 33009
gen 33010
mp 386 32996 33011
imp 12847 108
imp 5463 33013
spec 124 527 33003
spec 33014 112 33015
* 576 534
s 33017
= 7 33018
imp 33019 89
all 33020
imp 33021 89
* 1 33018
+ 33023 5
= 705 33024
imp 33025 89
all 33026
imp 33027 89
imp 33028 89
imp 33022 33029
imp 33030 89
imp 33031 7964
imp 803 18351
all 33033
= 8 929
imp 33035 89
all 33036
imp 33037 89
imp 32166 33038
all 33039
all 33040
spec 571 527 3810
spec 33041 379 33042
spec 33034 17 33043
spec 33032 1 33044
mp 20714 33045 3810
mp 6666 33016 33046
mp 4226 33047 3810
mp 378 33012 33048
imp 20798 32910
imp 11231 33050
all 33051
all 33052
imp 33053 89
all 33054
imp 33055 89
spec 33054 1 3810
= 5 379
imp 33058 89
= 527 32219
imp 33060 89
all 33061
imp 33062 89
imp 33063 89
imp 32218 33064
imp 33065 89
= 127 32219
imp 33067 89
all 33068
imp 33069 89
imp 33070 89
imp 32218 33071
imp 33072 89
imp 33066 33073
imp 2089 33074
= 379 20768
imp 33076 89
all 33077
imp 33078 89
imp 33079 89
imp 20766 33080
imp 33081 89
imp 32948 33082
imp 968 33083
all 33084
spec 33085 5 3810
spec 33075 1 33086
mp 698 33087 3810
imp 21991 33066
imp 2089 33089
imp 20822 32948
imp 968 33091
all 33092
spec 33093 5 3810
spec 33090 1 33094
mp 698 33095 3810
mp 20775 33096 3810
mp 32652 33088 33097
intro 33098
spec 20913 379 20914
spec 20920 379 20921
mp 848 33101 3810
mp 4559 33100 33102
mp 33059 33103 3810
mp 698 33099 33104
mp 32560 3810 33105
intro 33106
* 6 705
s 33108
= 169 33109
imp 33110 89
all 33111
imp 33112 89
* 1 33109
+ 33114 17
= 127 33115
imp 33116 89
all 33117
imp 33118 89
imp 33119 89
imp 33113 33120
imp 33121 89
subst 3298 5 379 3810 9714
* 844 794
s 33124
= 7 33125
imp 33126 89
all 33127
imp 33128 89
* 1 33125
+ 33130 5
= 929 33131
imp 33132 89
all 33133
imp 33134 89
imp 33135 89
imp 33129 33136
imp 33137 89
* 1001 705
s 33139
= 7 33140
imp 33141 89
all 33142
imp 33143 89
* 1 33140
+ 33145 5
= 127 33146
imp 33147 89
all 33148
imp 33149 89
imp 33150 89
imp 33144 33151
imp 33152 89
= 577 33125
imp 33154 89
all 33155
imp 33156 89
+ 33130 127
= 929 33158
imp 33159 89
all 33160
imp 33161 89
imp 33162 89
imp 33157 33163
imp 33164 89
* 1001 929
s 33166
= 900 33167
imp 33168 89
all 33169
imp 33170 89
* 1 33167
+ 33172 379
= 892 33173
imp 33174 89
all 33175
imp 33176 89
imp 33177 89
imp 33171 33178
imp 33179 89
= 7 33167
imp 33181 89
all 33182
imp 33183 89
+ 33172 5
= 892 33185
imp 33186 89
all 33187
imp 33188 89
imp 33189 89
imp 33184 33190
imp 33191 89
imp 33192 5705
imp 33180 33193
* 937 892
s 33195
= 169 33196
imp 33197 89
all 33198
imp 33199 89
* 1 33196
+ 33201 17
= 1061 33202
imp 33203 89
all 33204
imp 33205 89
imp 33206 89
imp 33200 33207
imp 33208 89
= 7 33196
imp 33210 89
all 33211
imp 33212 89
+ 33201 5
= 1061 33214
imp 33215 89
all 33216
imp 33217 89
imp 33218 89
imp 33213 33219
imp 33220 89
imp 33221 104
imp 33209 33222
all 33223
spec 21645 379 21666
spec 33224 112 33225
spec 33194 1 33226
mp 33165 33227 3810
mp 33138 33228 3810
subst 33153 112 1 33229 3810
intro 33230
* 6 929
s 33232
= 169 33233
imp 33234 89
all 33235
imp 33236 89
* 1 33233
+ 33238 17
= 892 33239
imp 33240 89
all 33241
imp 33242 89
imp 33243 89
imp 33237 33244
imp 33245 89
subst 9062 379 5 33123 23847
subst 33246 5 379 33247 3810
mp 33138 33231 33248
subst 33122 379 5 33123 33249
mp 32560 3810 33250
intro 33251
mp 33059 33107 33252
intro 33253
dne 33254
intro 33255
intro 33256
gen 33257
gen 33258
mp 32850 33057 33259
intro 33260
intro 33261
mp 32869 3810 3810
intro 33263
intro 33264
mp 32871 3810 33265
intro 33266
dne 33267
mp 32869 33262 33268
intro 33269
mp 32865 3810 3810
intro 33271
intro 33272
mp 32871 3810 33273
intro 33274
dne 33275
mp 32865 33270 33276
intro 33277
mp 32872 33278 3810
mp 33056 3810 33279
intro 33280
gen 33281
mp 32874 33049 33282
intro 33283
dne 33284
mp 32853 3810 33285
intro 33286
gen 33287
mp 32829 32846 33288
intro 33289
dne 33290
mp 32827 3810 33291
intro 33292
gen 33293
mp 32771 32816 33294
intro 33295
dne 33296
intro 33297
= 25 168
imp 33299 89
all 33300
imp 33301 89
imp 186 108
imp 33302 33303
spec 124 193 33003
spec 33304 17 33305
spec 102 1 3810
mp 102 33306 33307
mp 438 33308 3810
mp 279 33298 33309
intro 33310
intro 33311
gen 33312
mp 32791 32815 33313
mp 32774 32778 33314
intro 33315
intro 33316
intro 33317
gen 33318
gen 33319
gen 33320
gen 33321
mp 679 32765 33322
intro 33323
+ 485 5
= 33325 379
imp 33326 89
all 33327
imp 33328 89
imp 33329 89
imp 631 33330
imp 33331 89
+ 485 17
= 33333 379
imp 33334 89
all 33335
imp 33336 89
imp 33337 89
imp 475 33338
imp 33339 89
= 680 24911
imp 33341 89
all 33342
imp 33343 89
* 24911 1
+ 33345 112
= 33346 527
imp 33347 89
all 33348
imp 33349 89
imp 33350 89
imp 33344 33351
imp 33352 89
+ 33345 5
= 33354 527
imp 33355 89
all 33356
imp 33357 89
imp 33358 89
imp 24915 33359
imp 33360 89
imp 33361 3338
imp 33353 33362
* 32883 1
+ 33364 17
= 33365 534
imp 33366 89
all 33367
imp 33368 89
imp 33369 89
imp 32887 33370
imp 33371 89
= 7 32883
imp 33373 89
all 33374
imp 33375 89
+ 33364 5
= 33377 534
imp 33378 89
all 33379
imp 33380 89
imp 33381 89
imp 33376 33382
imp 33383 89
imp 33384 104
imp 33372 33385
all 33386
= 602 705
imp 33388 89
all 33389
imp 33390 89
imp 33391 89
imp 601 33392
imp 33393 89
= 304 705
imp 33395 89
all 33396
imp 33397 89
imp 33398 89
imp 302 33399
imp 33400 89
imp 33401 104
imp 33394 33402
all 33403
all 33404
spec 621 127 3810
spec 33405 317 33406
spec 33387 5 33407
spec 33363 1 33408
imp 24924 33361
* 529 1
+ 33411 5
= 33412 534
imp 33413 89
all 33414
imp 33415 89
imp 33416 89
imp 533 33417
imp 33418 89
imp 543 33419
all 33420
= 705 333
imp 33422 89
all 33423
imp 33424 89
imp 33425 89
imp 322 33426
imp 33427 89
= 324 705
imp 33429 89
all 33430
imp 33431 89
imp 33432 89
imp 322 33433
imp 33434 89
imp 33428 33435
all 33436
all 33437
spec 626 127 3810
spec 33438 112 33439
spec 33421 17 33440
spec 33410 5 33441
mp 484 33442 3810
mp 33340 33409 33443
spec 33410 1 33441
mp 639 33445 3810
mp 33332 33444 33446
intro 33447
intro 33448
gen 33449
gen 33450
gen 33451
gen 33452
gen 33453
mp 646 33324 33454
intro 33455
mp 322 3810 3810
intro 33457
intro 33458
mp 339 3810 33459
intro 33460
dne 33461
mp 322 3810 33462
mp 337 3810 3810
intro 33464
intro 33465
mp 339 3810 33466
intro 33467
dne 33468
spec 33335 1 3810
* 443 5
+ 33471 17
= 33472 1
subst 9033 127 333 3810 9569
= 33472 42
= 485 476
spec 66 318 3810
spec 33476 1 33477
refl 324
law 33479
subst 33475 323 332 33478 33480
subst 33473 333 127 33474 33481
mp 325 33470 33482
intro 33483
mp 33337 3810 33484
intro 33485
gen 33486
mp 336 33469 33487
intro 33488
dne 33489
mp 328 33463 33490
intro 33491
intro 33492
gen 33493
gen 33494
gen 33495
gen 33496
mp 627 33456 33497
intro 33498
imp 588 89
all 33500
+ 583 17
= 584 33502
= 8679 5052
imp 33504 27076
spec 9561 17 9562
spec 33505 583 33506
+ 12660 127
= 33508 1
+ 27458 112
+ 12660 112
= 33510 33511
imp 279 3338
imp 121 33513
spec 214 5 3810
spec 33514 1 33515
= 680 578
imp 33517 89
all 33518
imp 33519 89
+ 1407 112
= 33521 527
+ 27458 127
= 33523 527
imp 33524 204
imp 33522 33525
imp 26042 33526
+ 972 127
= 33528 534
+ 28401 379
= 33530 534
imp 33531 204
imp 33529 33532
imp 26131 33533
all 33534
= 3443 937
imp 33536 89
all 33537
imp 33538 89
+ 1147 379
= 33540 705
+ 28263 17
= 33542 705
imp 33543 204
imp 33541 33544
imp 33539 33545
all 33546
all 33547
+ 938 112
= 33549 794
* 937 1
+ 33551 17
= 33552 794
imp 33553 204
imp 33550 33554
imp 26436 33555
all 33556
all 33557
all 33558
all 9492
spec 596 379 3810
spec 33560 127 33561
spec 33559 17 33562
spec 33548 112 33563
spec 33535 1 33564
spec 33527 5 33565
mp 33520 33566 3810
mp 588 33567 3810
mp 585 33568 3810
mp 108 33516 33569
= 33508 527
= 33510 527
imp 33572 279
imp 33571 33573
imp 10159 33574
+ 972 379
= 33576 534
+ 28401 127
= 33578 534
imp 33579 204
imp 33577 33580
imp 10223 33581
all 33582
+ 1147 527
= 33584 705
imp 33585 33544
imp 26365 33586
all 33587
all 33588
spec 33559 112 33562
spec 33589 17 33590
spec 33583 5 33591
spec 33575 1 33592
mp 582 33593 3810
mp 585 33594 3810
mp 588 33595 3810
mp 204 33570 33596
subst 3298 5 1 33597 9714
subst 9719 1 5 33598 9721
refl 33502
law 33600
subst 33512 5 1 33599 33601
= 1 33521
refl 587
law 33604
subst 33603 587 379 3810 33605
subst 8680 587 33502 33602 33606
subst 33509 379 33502 33607 3810
mp 33503 33507 33608
mp 26293 3810 33609
intro 33610
gen 33611
mp 33501 3810 33612
intro 33613
dne 33614
mp 37 3810 33615
intro 33616
gen 33617
mp 605 3810 33618
intro 33619
dne 33620
intro 33621
mp 613 3810 3810
intro 33623
intro 33624
mp 615 3810 33625
intro 33626
dne 33627
mp 613 33622 33628
intro 33629
mp 302 3810 3810
intro 33631
intro 33632
mp 615 3810 33633
intro 33634
dne 33635
mp 302 33630 33636
intro 33637
mp 616 33638 3810
intro 33639
mp 606 3810 3810
intro 33641
intro 33642
mp 608 3810 33643
intro 33644
dne 33645
mp 606 33640 33646
intro 33647
intro 9831
intro 33649
mp 608 3810 33650
intro 33651
dne 33652
mp 601 33648 33653
intro 33654
mp 609 33655 3810
intro 33656
intro 33657
gen 33658
gen 33659
gen 33660
gen 33661
mp 622 33499 33662
intro 33663
s 33508
+ 33665 1
= 33666 33508
imp 33667 89
all 33668
imp 33669 89
spec 181 584 3810
+ 33521 1
= 33672 33508
imp 33673 89
all 33674
imp 33675 89
= 33666 33521
imp 33677 89
all 33678
imp 33679 89
+ 13006 379
s 33681
+ 33682 1
+ 10951 127
= 33683 33684
imp 33685 89
all 33686
imp 33687 89
+ 33684 1
= 33689 5
imp 33690 89
all 33691
imp 33692 89
= 33683 5
imp 33694 89
all 33695
imp 33696 89
imp 33693 33697
imp 33688 33698
* 1001 127
+ 33700 527
s 33701
+ 33702 1
= 33703 17
imp 33704 89
all 33705
imp 33706 89
= 33703 5
imp 33708 89
all 33709
imp 33710 89
imp 108 33711
imp 33707 33712
all 33713
s 584
spec 125 33715 3810
spec 33714 587 33716
spec 33699 584 33717
+ 12660 578
+ 33719 1
= 33720 33521
imp 33721 89
all 33722
imp 33723 89
= 33666 33719
imp 33725 89
all 33726
imp 33727 89
+ 13006 844
= 33683 33729
imp 33730 89
all 33731
imp 33732 89
+ 33729 1
= 33734 5
imp 33735 89
all 33736
imp 33737 89
imp 33738 33697
imp 33733 33739
+ 583 576
spec 33714 33741 33716
spec 33740 587 33742
+ 12660 576
+ 33744 1
= 33745 33719
imp 33746 89
all 33747
imp 33748 89
= 33666 33744
imp 33750 89
all 33751
imp 33752 89
+ 13006 578
= 33683 33754
imp 33755 89
all 33756
imp 33757 89
+ 33754 1
= 33759 5
imp 33760 89
all 33761
imp 33762 89
imp 33763 33697
imp 33758 33764
+ 583 298
spec 33714 33766 33716
spec 33765 33741 33767
= 33715 33766
= 33665 1
imp 33770 33697
spec 110 33715 3810
spec 33771 33766 33772
= 1 33744
addS 583 112
law 33775
refl 33766
law 33777
subst 33774 33766 33715 33776 33778
mp 33769 33773 33779
mp 33753 33768 33780
+ 12660 1
= 33782 12660
imp 33783 89
all 33784
imp 33785 89
+ 13006 1
= 33787 13006
imp 33788 89
all 33789
imp 33790 89
+ 13006 5
= 33759 33792
imp 33793 89
all 33794
imp 33795 89
imp 4478 33796
imp 33791 33797
+ 33700 1
= 33799 33700
imp 33800 89
all 33801
imp 33802 89
+ 33700 17
+ 33804 1
+ 33700 5
= 33805 33806
imp 33807 89
all 33808
imp 33809 89
imp 108 33810
imp 33803 33811
all 33812
+ 21074 1
= 33814 112
imp 33815 89
all 33816
imp 33817 89
+ 21074 17
+ 33819 1
= 33820 135
imp 33821 89
all 33822
imp 33823 89
imp 108 33824
imp 33818 33825
all 33826
all 33827
spec 144 583 3810
spec 33828 583 33829
spec 33813 298 33830
spec 33798 576 33831
spec 92 583 3810
mp 33786 33832 33833
mp 582 33834 3810
mp 33749 33781 33835
mp 33728 33743 33836
+ 1407 1
= 33838 33521
imp 33839 89
all 33840
imp 33841 89
= 33720 1407
imp 33843 89
all 33844
imp 33845 89
= 33734 10951
imp 33847 89
all 33848
imp 33849 89
= 10952 5
imp 33851 89
all 33852
imp 33853 89
imp 33854 33738
imp 33850 33855
+ 33700 1001
+ 33857 1
= 33858 17
imp 33859 89
all 33860
imp 33861 89
= 33858 5
imp 33863 89
all 33864
imp 33865 89
imp 108 33866
imp 33862 33867
all 33868
spec 125 33741 3810
spec 33869 586 33870
spec 33856 587 33871
* 578 168
+ 33873 1
= 33874 1407
imp 33875 89
all 33876
imp 33877 89
= 33720 33873
imp 33879 89
all 33880
imp 33881 89
* 844 298
= 33734 33883
imp 33884 89
all 33885
imp 33886 89
+ 33883 1
= 33888 5
imp 33889 89
all 33890
imp 33891 89
imp 33892 33738
imp 33887 33893
* 576 6
spec 33869 33895 33870
spec 33894 586 33896
= 33741 33895
= 33719 1
imp 33899 33738
spec 110 33741 3810
spec 33900 33895 33901
= 1 33873
mulS 576 5
law 33904
refl 33895
law 33906
subst 33903 33895 33741 33905 33907
mp 33898 33902 33908
mp 33882 33897 33909
= 33888 972
imp 33911 89
all 33912
imp 33913 89
imp 4866 33914
imp 13005 33915
= 1002 1001
imp 33917 89
all 33918
imp 33919 89
= 10961 1147
imp 33921 89
all 33922
imp 33923 89
imp 108 33924
imp 33920 33925
all 33926
* 937 17
+ 33928 1
= 33929 148
imp 33930 89
all 33931
imp 33932 89
imp 108 33933
imp 2094 33934
all 33935
all 33936
spec 157 576 3810
spec 33937 576 33938
spec 33927 6 33939
spec 33916 1 33940
mp 8095 33941 8139
mp 186 33942 3810
mp 33878 33910 33943
mp 33846 33872 33944
= 587 587
spec 33840 17 3810
mp 33946 33947 33605
intro 33948
mp 33842 33945 33949
mp 33724 33837 33950
mp 33680 33718 33951
= 587 584
= 33521 1
imp 33954 33693
spec 110 587 3810
spec 33955 584 33956
= 1 33508
refl 584
law 33959
subst 33958 584 379 3810 33960
subst 33954 379 584 33961 3810
mp 33953 33957 33962
mp 33676 33952 33963
mp 33670 33671 33964
intro 33965
mp 186 33966 31215
intro 33967
dne 33968
intro 33969
intro 33970
intro 33971
gen 33972
gen 33973
gen 33974
gen 33975
gen 33976
gen 33977
mp 597 33664 33978
intro 33979
imp 9719 89
spec 210 1 3810
spec 209 5 33982
mp 204 33983 10989
subst 9719 1 5 3810 9721
mp 104 6884 33985
mp 108 3810 33986
intro 33987
mp 33981 33984 33988
intro 33989
gen 33990
gen 33991
mp 575 33980 33992
intro 33993
+ 5 332
= 33995 127
spec 25812 332 3810
* 5 443
+ 17 33998
= 33999 1
spec 5863 332 5864
subst 34000 333 127 33474 34001
mp 33996 33997 34002
intro 34003
mp 25814 3810 34004
intro 34005
gen 34006
mp 336 33469 34007
intro 34008
dne 34009
intro 34010
gen 34011
gen 34012
gen 34013
gen 34014
mp 572 33994 34015
intro 34016
* 25259 1
* 24911 17
s 34019
= 34018 34020
imp 34021 89
all 34022
imp 34023 89
imp 3354 34024
all 34025
imp 34026 89
all 34027
imp 204 383
imp 244 34029
all 34030
* 6 527
s 34032
* 34033 1
* 18501 17
s 34035
= 34034 34036
imp 34037 89
all 34038
imp 34039 89
imp 438 34040
all 34041
imp 34042 89
all 34043
imp 34044 89
imp 34031 34045
imp 374 34046
spec 457 17 3810
spec 34047 5 34048
mp 508 34049 3810
mp 515 34050 3810
+ 24916 112
= 5 34052
imp 34053 89
all 34054
imp 34055 89
imp 34056 89
imp 33344 34057
imp 34058 89
imp 714 32560
imp 698 34060
all 34061
all 34062
imp 34063 89
imp 34059 34064
imp 34065 89
imp 34066 89
all 34067
imp 34068 89
s 33471
* 442 379
+ 34071 17
* 34070 34072
+ 379 34073
= 34074 477
imp 34075 89
all 34076
imp 34077 89
imp 34078 89
imp 475 34079
imp 34080 89
* 32883 112
s 34082
* 32882 534
+ 34084 127
* 34083 34085
+ 534 34086
= 34087 536
imp 34088 89
all 34089
imp 34090 89
imp 34091 89
imp 533 34092
imp 34093 89
imp 543 34094
imp 526 34095
all 34096
all 34097
imp 34098 89
imp 34081 34099
imp 34100 89
s 323
* 317 127
+ 34103 5
* 34102 34104
+ 127 34105
spec 34067 34106 3810
= 25 442
imp 34108 89
all 34109
imp 34110 89
imp 121 20919
spec 175 5 3810
spec 34112 317 34113
= 128 442
imp 34115 89
all 34116
imp 34117 89
imp 4619 121
imp 3559 34119
imp 108 650
imp 4491 34121
all 34122
spec 125 5 3810
spec 34123 112 34124
spec 34120 317 34125
mp 2821 34126 3810
+ 2213 1
= 34128 442
imp 34129 89
all 34130
imp 34131 89
= 128 2213
imp 34133 89
all 34134
imp 34135 89
= 3246 18469
imp 34137 89
all 34138
imp 34139 89
+ 18469 1
= 34141 5
imp 34142 89
all 34143
imp 34144 89
imp 34145 4619
imp 34140 34146
spec 7122 4357 7123
spec 34147 317 34148
= 112 4357
imp 5705 4619
spec 110 112 3810
spec 34151 4357 34152
= 1 2213
refl 4357
law 34155
subst 34154 4357 112 4364 34156
mp 34150 34153 34157
mp 34136 34149 34158
= 34141 583
imp 34160 89
all 34161
imp 34162 89
imp 4619 34163
imp 9413 34164
+ 5099 1
= 34166 1407
imp 34167 89
all 34168
imp 34169 89
imp 108 34170
imp 8099 34171
all 34172
= 34166 148
imp 34174 89
all 34175
imp 34176 89
imp 108 34177
imp 508 34178
all 34179
all 34180
spec 157 51 3810
spec 34181 168 34182
spec 34173 112 34183
spec 34165 112 34184
mp 9409 34185 27332
spec 92 112 3810
mp 8613 34186 34187
mp 34132 34159 34188
mp 34118 34127 34189
mp 34111 34114 34190
mp 475 3810 34191
* 1 34104
+ 34193 127
* 34194 318
+ 34195 5
= 34106 34196
spec 34076 34194 3810
s 485
* 34199 34072
+ 379 34200
* 1 34072
+ 34202 379
* 34203 443
+ 34204 17
= 34201 34205
s 33345
* 24910 527
+ 34208 5
* 34207 34209
+ 527 34210
* 1 34209
+ 34212 527
* 34213 24911
+ 34214 5
= 34211 34215
all 34216
s 33364
* 32882 17
+ 34219 5
* 34218 34220
+ 17 34221
* 1 34220
+ 34223 17
* 34224 32883
+ 34225 5
= 34222 34226
all 34227
all 34228
spec 470 317 3810
spec 34229 127 34230
spec 34217 5 34231
spec 34206 1 34232
mp 34197 34198 34233
intro 34234
mp 34078 34192 34235
intro 34236
mp 34081 3810 34237
= 33411 34086
imp 34239 89
all 34240
imp 34241 89
* 2338 1
= 34243 5
imp 34244 89
all 34245
imp 34246 89
= 5211 2344
imp 34248 89
all 34249
imp 34250 89
imp 34251 89
imp 2342 34252
imp 34253 89
imp 34247 34254
imp 2351 34255
+ 34208 112
* 34020 34257
= 169 24821
imp 34259 89
all 34260
imp 34261 89
+ 24826 17
= 794 34263
imp 34264 89
all 34265
imp 34266 89
imp 34267 89
imp 34262 34268
imp 34269 89
* 24821 1
= 34271 5
imp 34272 89
all 34273
imp 34274 89
+ 794 5
= 34276 34263
imp 34277 89
all 34278
imp 34279 89
imp 34280 89
imp 34262 34281
imp 34282 89
imp 34275 34283
imp 34270 34284
all 34285
* 2233 1
= 34287 5
imp 34288 89
all 34289
imp 34290 89
= 25275 2239
imp 34292 89
all 34293
imp 34294 89
imp 34295 89
imp 2237 34296
imp 34297 89
imp 34291 34298
imp 2246 34299
all 34300
all 34301
= 892 477
imp 34303 89
all 34304
imp 34305 89
imp 34306 89
imp 475 34307
imp 34308 89
+ 892 5
= 34310 477
imp 34311 89
all 34312
imp 34313 89
imp 34314 89
imp 475 34315
imp 34316 89
imp 489 34317
imp 34309 34318
all 34319
all 34320
all 34321
spec 503 527 3810
spec 34322 379 34323
spec 34302 5 34324
spec 34286 1 34325
spec 34256 34258 34326
mp 543 34327 3810
= 33411 34083
imp 34329 89
all 34330
imp 34331 89
* 844 534
s 34333
* 34334 127
s 34335
= 34243 34336
imp 34337 89
all 34338
imp 34339 89
* 34336 5
= 34243 34341
imp 34342 89
all 34343
imp 34344 89
imp 34340 34345
= 34271 17
imp 34347 89
all 34348
imp 34349 89
= 34271 69
imp 34351 89
all 34352
imp 34353 89
imp 34350 34354
all 34355
spec 264 25259 3810
spec 34356 34020 34357
spec 34346 34257 34358
* 6 534
s 34360
* 34361 1
= 34362 34336
imp 34363 89
all 34364
imp 34365 89
imp 9021 34366
spec 34367 5 3810
mp 526 34368 3810
mp 34332 34359 34369
mp 34242 34328 34370
intro 34371
intro 34372
gen 34373
gen 34374
mp 34098 34238 34375
intro 34376
mp 34101 34107 34377
intro 34378
mp 34069 3810 34379
intro 34380
gen 34381
mp 34028 34051 34382
intro 34383
dne 34384
intro 34385
intro 34386
intro 34387
gen 34388
gen 34389
gen 34390
gen 34391
mp 567 34017 34392
intro 34393
mp 475 3810 3810
intro 34395
intro 34396
mp 483 3810 34397
intro 34398
dne 34399
mp 475 3810 34400
mp 481 3810 3810
intro 34402
intro 34403
mp 483 3810 34404
intro 34405
dne 34406
= 6098 34052
imp 34408 89
all 34409
imp 34410 89
= 33345 17
imp 34412 89
all 34413
+ 32888 127
= 1498 34415
imp 34416 89
all 34417
imp 34418 89
* 8 24911
+ 34420 112
= 6098 34421
spec 34417 8 3810
* 18 32883
+ 34424 127
= 5052 34425
* 5 24911
+ 34427 112
subst 18007 527 34428 3810 19879
* 17 32883
+ 34430 127
+ 34431 1
= 34432 34425
* 32883 5
= 1 34434
refl 33345
law 34436
subst 34435 33345 17 3810 34437
subst 3279 17 33345 34438 4449
+ 34431 34434
= 34440 1
* 1 28655
+ 1229 112
+ 28656 34443
+ 5 34444
+ 9622 34445
+ 34442 34446
+ 1 34447
= 1 34425
= 34425 1
+ 28656 1229
+ 5 34451
+ 9622 34452
+ 34442 34453
+ 1 34454
+ 34455 112
+ 28675 14941
+ 17 34457
+ 2958 34458
+ 29817 34459
+ 5 34460
+ 34461 127
= 34462 1
+ 34454 112
+ 1 34464
+ 34460 127
+ 5 34466
= 34467 8
= 34466 1
+ 34453 112
+ 34442 34470
+ 34459 127
+ 29817 34472
+ 29817 1
= 34473 34474
= 34472 1
+ 34452 112
+ 9622 34477
+ 34458 127
+ 2958 34479
+ 2958 1
= 34480 34481
= 34479 1
+ 34451 112
+ 5 34484
+ 34457 127
+ 17 34486
= 34487 25
+ 34457 1
+ 14941 1
+ 28675 34490
= 34489 34491
+ 28805 5
+ 34493 1
+ 28805 8
= 34494 34495
all 34496
spec 23 28656 3810
spec 34497 1229 34498
spec 34492 112 34499
refl 34485
law 34501
subst 34488 34484 34444 34500 34502
+ 34458 1
+ 17 34489
= 34504 34505
spec 10532 34451 10533
spec 34506 112 34507
subst 34483 34485 34445 34503 34508
refl 34478
law 34510
subst 34482 34477 34445 34509 34511
+ 34459 1
+ 2958 34504
= 34513 34514
+ 14892 5
+ 34516 1
+ 14892 8
= 34517 34518
all 34519
spec 23 9622 3810
spec 34520 34452 34521
spec 34515 112 34522
subst 34476 34478 34446 34512 34523
refl 34471
law 34525
subst 34475 34470 34446 34524 34526
+ 34460 1
+ 29817 34513
= 34528 34529
+ 29823 5
+ 34531 1
+ 29823 8
= 34532 34533
all 34534
spec 23 34442 3810
spec 34535 34453 34536
spec 34530 112 34537
subst 34469 34471 34447 34527 34538
refl 34465
law 34540
subst 34468 34464 34447 34539 34541
+ 34461 1
+ 5 34528
= 34543 34544
spec 22 34454 10055
spec 34545 112 34546
subst 34463 34465 34448 34542 34547
= 34425 8679
= 34424 1
+ 28655 379
+ 51 34551
* 13 34552
+ 28648 527
+ 51 34554
* 10517 34555
= 34556 1
+ 34442 9622
+ 1 34558
+ 34559 34452
+ 29817 2958
+ 5 34561
+ 34562 34458
= 34563 1
+ 34558 34452
+ 1 34565
+ 34561 34458
+ 5 34567
= 34568 8
+ 34561 1
+ 29817 34481
= 34570 34571
spec 34535 9622 34536
spec 34572 34452 34573
refl 34566
law 34575
subst 34569 34565 34454 34574 34576
+ 34562 1
+ 5 34570
= 34578 34579
spec 22 34558 10055
spec 34580 34452 34581
subst 34564 34566 34455 34577 34582
* 1 34552
* 5 34552
+ 34584 34585
* 5 34555
* 17 34555
+ 34587 34588
= 34589 1
+ 34559 34585
+ 34562 34588
= 34592 34578
= 34588 1
* 5 34551
+ 10550 34595
* 17 34554
+ 5831 34597
= 34598 1
+ 5 34595
+ 17 34597
= 34601 25
+ 28648 1
* 17 34603
+ 28675 70
= 34604 34605
spec 10565 28655 10566
spec 34606 379 34607
refl 34600
law 34609
subst 34602 34595 34451 34608 34610
+ 1 34597
= 34598 34612
refl 34596
law 34614
subst 34613 10550 5 10555 34615
subst 34599 34600 34452 34611 34616
spec 10561 34551 10567
subst 34594 34596 34452 34617 34618
refl 34591
law 34620
subst 34593 34585 34452 34619 34621
+ 1 34588
= 34589 34623
= 34587 1
* 1 34551
+ 52 34626
* 5 34554
+ 10550 34628
= 34629 1
+ 1 34626
+ 5 34628
= 34632 8
* 5 34603
+ 29817 59
= 34634 34635
spec 73 28655 14555
spec 34636 379 34637
refl 34631
law 34639
subst 34633 34626 34558 34638 34640
+ 1 34628
= 34629 34642
refl 34627
law 34644
subst 34643 52 1 14548 34645
subst 34630 34631 34559 34641 34646
spec 14554 34551 14556
subst 34625 34627 34559 34647 34648
refl 34586
law 34650
subst 34624 34584 34559 34649 34651
subst 34590 34591 34560 34622 34652
* 10517 1
+ 59 70
= 34654 34655
spec 79 5 10015
spec 34656 34552 34657
subst 34557 34586 34560 34653 34658
subst 34557 34560 34455 34583 34659
* 13 24911
* 10517 32883
= 34662 34654
= 32883 1
+ 34551 51
+ 34554 51
= 34666 1
+ 28655 7265
+ 28648 231
+ 51 34603
= 34669 34670
+ 28677 8
+ 28677 1
+ 5 34673
= 34672 34674
all 34675
spec 34 28655 3810
spec 34676 51 34677
spec 34671 379 34678
+ 28655 7268
+ 28648 2700
= 34681 34603
refl 34680
law 34683
subst 34682 7268 7265 7275 34684
+ 34554 1
+ 28648 1009
= 34686 34687
+ 28677 5
+ 34689 1
= 34690 34672
all 34691
spec 23 28655 3810
spec 34692 379 34693
spec 34688 51 34694
subst 34667 34680 34668 34685 34695
subst 34667 34668 34552 34679 34696
s 34551
= 1 34666
+ 34551 0
s 34700
+ 34554 0
s 34702
= 34703 193
add0 34551
law 34705
refl 34701
law 34707
subst 34704 34700 34551 34706 34708
addS 34551 0
law 34710
subst 34667 34701 34698 34709 34711
refl 34665
law 34713
subst 34699 34665 34698 34712 34714
= 32883 193
= 32882 1
* 8721 379
* 7265 527
= 34719 1
+ 379 28655
spec 7273 28655 7274
+ 18469 28655
+ 2198 28648
+ 1 28648
= 34724 34725
spec 56 379 3810
refl 34723
law 34728
subst 34726 18469 379 34727 34729
= 29772 29774
spec 4381 127 4382
spec 34731 379 34732
subst 34720 34723 34721 34730 34733
subst 34720 34721 34551 34722 34734
= 32882 12138
refl 24910
law 34737
subst 34736 576 8721 8748 34738
subst 34717 34718 34551 34735 34739
refl 24911
law 34741
subst 34716 24910 34551 34740 34742
subst 34664 34698 34665 34715 34743
subst 34664 34665 34552 34697 34744
refl 34661
law 34746
subst 34663 24911 34552 34745 34747
= 34424 32888
refl 34420
law 34750
subst 34749 8 13 24106 34751
subst 34550 34661 34553 34748 34752
subst 34550 34553 34455 34660 34753
refl 34421
law 34755
subst 34549 34420 34455 34754 34756
subst 34450 34456 34448 34548 34757
subst 34449 34421 34448 34758 34756
+ 34445 34559
+ 14941 127
+ 28675 34761
+ 17 34762
+ 34763 34562
= 34764 1
+ 9622 34444
+ 34442 34766
+ 1 34767
+ 5 34768
+ 2958 34762
+ 29817 34770
+ 5 34771
+ 17 34772
= 34773 1
+ 5 34767
+ 1 34775
+ 17 34771
+ 5 34777
= 34778 8
= 34777 1
+ 5 34766
+ 34442 34781
+ 17 34770
+ 29817 34783
= 34784 34474
+ 17 34481
+ 2958 25
= 34786 34787
spec 24003 9622 24004
spec 34788 34444 34789
refl 34782
law 34791
subst 34785 34781 34446 34790 34792
+ 17 34474
+ 29817 25
= 34794 34795
spec 24003 34442 24004
spec 34796 34766 34797
subst 34780 34782 34447 34793 34798
refl 34776
law 34800
subst 34779 34775 34447 34799 34801
spec 32 34767 24005
subst 34774 34776 34448 34802 34803
+ 34444 34559
+ 5 34805
+ 34762 34562
+ 17 34807
= 34808 25
= 34807 1
+ 9622 34443
+ 34442 34811
+ 1 34812
+ 28656 34813
+ 2958 34761
+ 29817 34815
+ 5 34816
+ 28675 34817
= 34818 1
+ 28656 34812
+ 1 34820
+ 28675 34816
+ 5 34822
= 34823 8
= 34822 1
+ 28656 34811
+ 34442 34826
+ 28675 34815
+ 29817 34828
= 34829 34474
+ 28675 34481
+ 28675 1
+ 2958 34832
= 34831 34833
+ 28805 1
+ 5 34835
= 34495 34836
all 34837
spec 34 28656 3810
spec 34838 9622 34839
spec 34834 34443 34840
refl 34827
law 34842
subst 34830 34826 34766 34841 34843
+ 28675 34474
+ 29817 34832
= 34845 34846
spec 34838 34442 34839
spec 34847 34811 34848
subst 34825 34827 34767 34844 34849
refl 34821
law 34851
subst 34824 34820 34767 34850 34852
+ 28675 8
+ 5 34832
= 34854 34855
spec 34838 1 34839
spec 34856 34812 34857
subst 34819 34821 34768 34853 34858
+ 34443 34559
+ 28656 34860
+ 34761 34562
+ 28675 34862
= 34863 34832
= 34862 1
+ 9622 112
+ 34442 34866
+ 1 34867
+ 1229 34868
+ 2958 127
+ 29817 34870
+ 5 34871
+ 14941 34872
= 34873 1
+ 1229 34867
+ 1 34875
+ 14941 34871
+ 5 34877
= 34878 8
= 34877 1
+ 1229 34866
+ 34442 34881
+ 14941 34870
+ 29817 34883
= 34884 34474
+ 14941 34481
+ 2958 34490
= 34886 34887
+ 16718 8
+ 5 28160
= 34889 34890
all 34891
spec 34 1229 3810
spec 34892 9622 34893
spec 34888 112 34894
refl 34882
law 34896
subst 34885 34881 34811 34895 34897
+ 14941 34474
+ 29817 34490
= 34899 34900
spec 34892 34442 34893
spec 34901 34866 34902
subst 34880 34882 34812 34898 34903
refl 34876
law 34905
subst 34879 34875 34812 34904 34906
+ 14941 8
+ 5 34490
= 34908 34909
spec 34892 1 34893
spec 34910 34867 34911
subst 34874 34876 34813 34907 34912
+ 112 34559
+ 1229 34914
+ 127 34562
+ 14941 34916
= 34917 34490
= 34916 1
+ 112 34558
+ 1 34920
+ 127 34561
+ 5 34922
= 34923 8
= 34922 1
+ 112 9622
+ 34442 34926
+ 127 2958
+ 29817 34928
= 34929 34474
spec 9950 9622 9951
refl 34927
law 34932
subst 34930 34926 34866 34931 34933
+ 127 34474
+ 29817 128
= 34935 34936
spec 24067 34442 24068
spec 34937 9622 34938
subst 34925 34927 34867 34934 34939
refl 34921
law 34941
subst 34924 34920 34867 34940 34942
spec 5030 34558 24074
subst 34919 34921 34868 34943 34944
refl 34915
law 34946
subst 34918 34914 34868 34945 34947
+ 34761 1
+ 14941 128
= 34949 34950
+ 16718 5
+ 34952 1
= 34953 34889
all 34954
spec 23 1229 3810
spec 34955 112 34956
spec 34951 34559 34957
subst 34865 34915 34869 34948 34958
subst 34865 34869 34813 34913 34959
refl 34861
law 34961
subst 34864 34860 34813 34960 34962
+ 34762 1
+ 28675 34949
= 34964 34965
spec 34497 34443 34498
spec 34966 34559 34967
subst 34810 34861 34814 34963 34968
subst 34810 34814 34768 34859 34969
refl 34806
law 34971
subst 34809 34805 34768 34970 34972
+ 34763 1
+ 17 34964
= 34974 34975
spec 10532 34444 10533
spec 34976 34559 34977
subst 34765 34806 34769 34973 34978
subst 34765 34769 34448 34804 34979
+ 34445 33345
+ 34763 34434
= 34982 34974
= 34434 1
* 34552 1
* 34555 5
= 34986 1
* 34551 1
+ 55 34988
* 34554 5
+ 734 34990
= 34991 1
+ 1 34988
+ 5 34990
= 34994 8
= 34990 1
* 28655 1
+ 34997 9035
* 28648 5
+ 34999 9234
= 35000 1
+ 34442 9035
+ 29817 9234
= 35003 34474
refl 35002
law 35005
subst 35004 9035 9622 29177 35006
= 35000 29781
= 34999 1
* 127 9622
* 379 2958
= 35011 1
* 4386 379
* 1229 1
* 5 9035
= 35014 35015
spec 85 127 12280
spec 35016 379 35017
* 5851 379
* 8111 527
= 35020 12138
spec 11482 1 11483
refl 35019
law 35023
subst 35021 5851 4386 35022 35024
= 1 35020
spec 29505 1 29506
spec 12294 379 35027
subst 35026 35019 35010 35028 35024
subst 35012 35019 35013 35025 35029
subst 35012 35013 34442 35018 35030
* 127 9035
* 379 9234
= 35033 9035
refl 35032
law 35035
subst 35034 9035 9622 29177 35036
spec 29983 1 29984
subst 35009 35032 35010 35037 35038
subst 35009 35010 34442 35031 35039
refl 34998
law 35041
subst 35008 34997 34442 35040 35042
subst 35001 35002 34558 35007 35043
* 34554 1
+ 29981 11499
= 35045 35046
* 34689 1
+ 30007 59
= 35048 35049
all 35050
spec 80 28655 3810
spec 35051 379 35052
spec 35047 1 35053
subst 34996 34998 34558 35044 35054
refl 34993
law 35056
subst 34995 34988 34558 35055 35057
+ 1 34990
= 34991 35059
refl 34989
law 35061
subst 35060 55 1 29783 35062
subst 34992 34993 34559 35058 35063
* 34555 1
+ 55 35045
= 35065 35066
spec 4381 34551 4382
spec 35067 1 35068
subst 34987 34989 34559 35064 35069
= 34434 64
subst 35071 24911 34552 34745 34437
subst 34984 34985 34559 35070 35072
refl 34981
law 35074
subst 34983 33345 34559 35073 35075
+ 1 34434
= 34440 35077
= 34431 1
= 34431 8679
= 34430 1
= 34430 70
refl 34427
law 35083
subst 35082 24911 34552 34745 35084
subst 35081 34585 34452 34619 35085
refl 34428
law 35087
subst 35080 34427 34452 35086 35088
subst 35079 34477 34445 34509 35089
+ 34428 33345
refl 35091
law 35092
subst 35078 34428 34445 35090 35093
subst 34441 34981 34760 35076 35094
subst 34441 34760 34448 34980 35095
subst 34441 34448 34421 34759 35096
subst 34433 33345 17 34439 35097
subst 34426 34428 527 34429 35098
mp 34422 34423 35099
intro 35100
mp 34419 3810 35101
intro 35102
gen 35103
mp 34414 3810 35104
intro 35105
dne 35106
mp 34411 3810 35107
intro 35108
gen 35109
mp 480 34407 35110
intro 35111
dne 35112
mp 494 34401 35113
intro 35114
intro 35115
intro 35116
gen 35117
gen 35118
gen 35119
gen 35120
gen 35121
mp 504 34394 35122
intro 35123
* 681 3322
+ 112 35125
= 35126 1
* 1 5719
* 112 112
* 17 35129
* 1 35130
+ 5 9926
+ 35131 35132
+ 35128 35133
+ 14489 35134
+ 64 35135
* 5 3322
+ 35137 112
* 35138 576
+ 35139 17
= 1 35140
= 35140 1
+ 35131 9926
+ 35128 35143
+ 14489 35144
+ 64 35145
+ 35146 5
* 5 9940
* 127 127
* 112 35149
* 5 35150
+ 112 9940
+ 35151 35152
+ 35148 35153
+ 28684 35154
+ 5707 35155
+ 35156 17
= 35157 1
+ 35145 5
+ 64 35159
+ 35155 17
+ 5707 35161
= 35162 5718
= 35161 1
+ 35144 5
+ 14489 35165
+ 35154 17
+ 28684 35167
= 35168 28712
= 35167 1
+ 35143 5
+ 35128 35171
+ 35153 17
+ 35148 35173
+ 35148 1
= 35174 35175
= 35173 1
+ 9926 5
+ 35131 35178
+ 35152 17
+ 35151 35180
+ 35151 1
= 35181 35182
= 35180 1
+ 5 5719
+ 17 35185
+ 112 25
+ 17 113
= 35187 35188
spec 5031 5 5032
spec 35189 5719 35190
+ 17 29345
+ 9940 17
+ 112 35193
= 35194 113
+ 9940 1
= 35196 9942
spec 15 5719 3810
spec 35197 5 35198
refl 35192
law 35200
subst 35195 29345 35185 35199 35201
+ 35152 1
+ 112 35196
= 35203 35204
spec 7284 5719 7285
spec 35205 5 35206
subst 35184 35192 35186 35202 35207
subst 35184 35186 35132 35191 35208
refl 35179
law 35210
subst 35183 35178 35132 35209 35211
+ 35153 1
+ 35151 35203
= 35213 35214
* 379 379
* 127 35216
* 17 35217
+ 35218 5
+ 35219 1
+ 35218 8
= 35220 35221
all 35222
spec 23 35131 3810
spec 35223 9926 35224
spec 35215 5 35225
subst 35177 35179 35133 35212 35226
refl 35172
law 35228
subst 35176 35171 35133 35227 35229
+ 35154 1
+ 35148 35213
= 35231 35232
* 17 28655
+ 35234 5
+ 35235 1
+ 35234 8
= 35236 35237
all 35238
spec 23 35128 3810
spec 35239 35143 35240
spec 35233 5 35241
subst 35170 35172 35134 35230 35242
refl 35166
law 35244
subst 35169 35165 35134 35243 35245
+ 35155 1
+ 28684 35231
= 35247 35248
spec 29085 35144 29086
spec 35249 5 35250
subst 35164 35166 35135 35246 35251
refl 35160
law 35253
subst 35163 35159 35135 35252 35254
+ 35156 1
+ 5707 35247
= 35256 35257
spec 30233 35145 30234
spec 35258 5 35259
subst 35158 35160 35136 35255 35260
= 35140 42
= 35139 1
+ 35128 17
+ 64 35264
* 35265 5017
+ 35148 112
+ 5707 35267
* 35268 8721
= 35269 1
+ 64 14489
+ 35271 35144
+ 5707 28684
+ 35273 1
+ 5707 28712
= 35274 35275
spec 30233 14489 30234
spec 35276 35144 35277
* 64 5017
* 35264 5017
+ 35279 35280
* 5707 8721
* 35267 8721
+ 35282 35283
= 35284 1
+ 35271 35280
+ 35273 35283
= 35287 35274
= 35283 1
+ 35128 35131
+ 35290 9926
+ 35148 35151
+ 35292 1
+ 35148 35182
= 35293 35294
spec 35239 35131 35240
spec 35295 9926 35296
* 35128 5017
+ 35298 9936
* 35148 8721
+ 35300 9937
= 35301 1
+ 35290 9936
+ 35292 9937
= 35304 35293
refl 35303
law 35306
subst 35305 9936 9926 9948 35307
= 35301 10547
= 35300 1
* 35128 51
* 35128 112
+ 35311 35312
* 35148 51
* 35148 127
+ 35314 35315
= 35316 1
+ 35128 35312
+ 35148 35315
= 35319 35175
= 35315 1
* 5719 112
* 1 35322
* 9940 127
* 5 35324
= 35325 59
* 112 5851
= 15201 35327
spec 14909 112 14910
spec 35328 112 35329
refl 35323
law 35331
subst 35326 35322 35130 35330 35332
* 35148 1
* 5 15201
= 35334 35335
spec 85 5719 12280
spec 35336 112 35337
subst 35321 35323 35131 35333 35338
refl 35318
law 35340
subst 35320 35312 35131 35339 35341
+ 1 35315
= 35316 35343
spec 53 35128 3810
refl 35313
law 35346
subst 35344 35311 35128 35345 35347
subst 35317 35318 35290 35342 35348
* 35148 231
+ 35314 35334
= 35350 35351
* 35234 8
* 35234 5
* 35234 1
+ 35354 35355
= 35353 35356
all 35357
spec 74 35128 3810
spec 35358 51 35359
spec 35352 112 35360
subst 35310 35313 35290 35349 35361
refl 35299
law 35363
subst 35309 35298 35290 35362 35364
subst 35302 35303 35291 35308 35365
* 35267 1
+ 35334 253
= 35367 35368
* 35235 1
+ 35355 59
= 35370 35371
all 35372
spec 80 35128 3810
spec 35373 17 35374
spec 35369 5017 35375
subst 35289 35299 35291 35366 35376
subst 35289 35291 35144 35297 35377
refl 35286
law 35379
subst 35288 35280 35144 35378 35380
+ 1 35283
= 35284 35382
= 35282 1
* 64 51
+ 35385 13762
* 5707 51
+ 35387 14262
= 35388 1
+ 64 13762
+ 5707 14262
= 35391 5718
refl 35390
law 35393
subst 35392 13762 14489 14497 35394
+ 1 14262
= 35388 35396
spec 53 64 3810
refl 35386
law 35399
subst 35397 35385 64 35398 35400
subst 35389 35390 35271 35395 35401
* 5707 231
+ 35387 14493
= 35403 35404
spec 30197 51 30198
spec 35405 112 35406
subst 35384 35386 35271 35402 35407
refl 35281
law 35409
subst 35383 35279 35271 35408 35410
subst 35285 35286 35272 35381 35411
* 35268 1
+ 14493 35367
= 35413 35414
spec 29349 35264 29350
spec 35415 5017 35416
subst 35270 35281 35272 35412 35417
subst 35270 35272 35146 35278 35418
* 35265 298
* 35268 576
= 35421 35413
refl 35420
law 35423
subst 35422 298 5017 9965 35424
= 35139 10209
= 35138 1
+ 64 35128
+ 35428 17
+ 5707 35148
+ 35430 1
+ 5707 35175
= 35431 35432
spec 30233 35128 30234
spec 35433 17 35434
= 35138 5052
= 35137 1
* 1 35185
* 5 25
+ 5707 59
= 35439 35440
spec 73 5 14555
spec 35441 5719 35442
= 35137 59
= 3322 1
= 3322 42
refl 460
law 35447
subst 35446 363 5719 10008 35448
subst 35445 29345 35185 35199 35449
refl 463
law 35451
subst 35444 460 35185 35450 35452
subst 35437 35438 35428 35443 35453
refl 464
law 35455
subst 35436 463 35428 35454 35456
subst 35427 35429 35265 35435 35457
refl 465
law 35459
subst 35426 464 35265 35458 35460
subst 35263 35420 35266 35425 35461
subst 35263 35266 35146 35419 35462
refl 466
law 35464
subst 35262 465 35146 35463 35465
subst 35142 35147 35136 35261 35466
subst 35141 466 35136 35467 35465
+ 35131 35185
+ 35128 35469
+ 14489 35470
+ 64 35471
+ 17 35472
+ 17 9940
+ 35151 35474
+ 35148 35475
+ 28684 35476
+ 5707 35477
+ 112 35478
= 35479 1
+ 17 35471
+ 64 35481
+ 112 35477
+ 5707 35483
= 35484 5718
= 35483 1
+ 17 35470
+ 14489 35487
+ 112 35476
+ 28684 35489
= 35490 28712
= 35489 1
+ 17 35469
+ 35128 35493
+ 112 35475
+ 35148 35495
= 35496 35175
= 35495 1
+ 35131 35186
+ 112 35474
+ 35151 35500
= 35501 35182
refl 35499
law 35503
subst 35502 35186 35132 35191 35504
+ 112 35182
+ 35151 113
= 35506 35507
spec 5031 35131 5032
spec 35508 35185 35509
subst 35498 35499 35133 35505 35510
refl 35494
law 35512
subst 35497 35493 35133 35511 35513
+ 112 35175
+ 35148 113
= 35515 35516
spec 5031 35128 5032
spec 35517 35469 35518
subst 35492 35494 35134 35514 35519
refl 35488
law 35521
subst 35491 35487 35134 35520 35522
+ 112 28712
+ 28684 113
= 35524 35525
spec 5031 14489 5032
spec 35526 35470 35527
subst 35486 35488 35135 35523 35528
refl 35482
law 35530
subst 35485 35481 35135 35529 35531
+ 112 5718
+ 5707 113
= 35533 35534
spec 5031 64 5032
spec 35535 35471 35536
subst 35480 35482 35136 35532 35537
= 35126 113
= 35125 1
+ 1 3032
+ 51 35541
* 35542 35185
+ 5 12276
+ 51 35544
* 35545 35474
= 35546 1
+ 14489 35290
+ 64 35548
+ 35185 35549
+ 28684 35292
+ 5707 35551
+ 35474 35552
= 35553 1
+ 35131 5719
+ 35128 35555
+ 14489 35556
+ 64 35557
+ 5 35558
+ 35151 9940
+ 35148 35560
+ 28684 35561
+ 5707 35562
+ 17 35563
= 35564 1
+ 5 35557
+ 64 35566
+ 17 35562
+ 5707 35568
= 35569 5718
= 35568 1
+ 5 35556
+ 14489 35572
+ 17 35561
+ 28684 35574
= 35575 28712
= 35574 1
+ 5 35555
+ 35128 35578
+ 17 35560
+ 35148 35580
= 35581 35175
+ 17 35182
+ 35151 25
= 35583 35584
spec 24003 35131 24004
spec 35585 5719 35586
refl 35579
law 35588
subst 35582 35578 35469 35587 35589
+ 17 35175
+ 35148 25
= 35591 35592
spec 24003 35128 24004
spec 35593 35555 35594
subst 35577 35579 35470 35590 35595
refl 35573
law 35597
subst 35576 35572 35470 35596 35598
+ 17 28712
+ 28684 25
= 35600 35601
spec 24003 14489 24004
spec 35602 35556 35603
subst 35571 35573 35471 35599 35604
refl 35567
law 35606
subst 35570 35566 35471 35605 35607
+ 17 5718
+ 5707 25
= 35609 35610
spec 24003 64 24004
spec 35611 35557 35612
subst 35565 35567 35472 35608 35613
+ 5719 35549
+ 5 35615
+ 9940 35552
+ 17 35617
= 35618 25
= 35617 1
+ 5719 35548
+ 64 35621
+ 9940 35551
+ 5707 35623
= 35624 5718
= 35623 1
+ 5719 35290
+ 14489 35627
+ 9940 35292
+ 28684 35629
= 35630 28712
= 35629 1
+ 5719 35131
+ 35128 35633
+ 9940 35151
+ 35148 35635
= 35636 35175
spec 35197 35131 35198
refl 35634
law 35639
subst 35637 35633 35555 35638 35640
+ 9940 35175
+ 35148 35196
= 35642 35643
+ 28655 8
+ 28655 1
+ 5 35646
= 35645 35647
all 35648
spec 34 5719 3810
spec 35649 35128 35650
spec 35644 35131 35651
subst 35632 35634 35556 35641 35652
refl 35628
law 35654
subst 35631 35627 35556 35653 35655
+ 9940 28712
+ 28684 35196
= 35657 35658
spec 35649 14489 35650
spec 35659 35290 35660
subst 35626 35628 35557 35656 35661
refl 35622
law 35663
subst 35625 35621 35557 35662 35664
+ 9940 5718
+ 5707 35196
= 35666 35667
spec 35649 64 35650
spec 35668 35548 35669
subst 35620 35622 35558 35665 35670
refl 35616
law 35672
subst 35619 35615 35558 35671 35673
+ 35474 1
+ 17 35196
= 35675 35676
spec 10532 5719 10533
spec 35677 35549 35678
subst 35554 35616 35559 35674 35679
subst 35554 35559 35472 35614 35680
* 51 35185
* 35541 35185
+ 35682 35683
* 51 35474
* 35544 35474
+ 35685 35686
= 35687 1
+ 35185 35683
+ 35474 35686
= 35690 35675
= 35686 1
+ 14489 35131
+ 35428 35693
+ 28684 35151
+ 35430 35695
= 35696 1
+ 35128 35693
+ 64 35698
+ 35148 35695
+ 5707 35700
= 35701 5718
+ 35148 28712
+ 28684 35175
= 35703 35704
+ 35234 1
+ 5 35706
= 35237 35707
all 35708
spec 34 35128 3810
spec 35709 14489 35710
spec 35705 35131 35711
refl 35699
law 35713
subst 35702 35698 35548 35712 35714
spec 35433 35693 35434
subst 35697 35699 35549 35715 35716
* 3032 35185
+ 35438 35718
* 5 35474
* 12276 35474
+ 35720 35721
= 35722 1
+ 35428 35718
+ 35430 35721
= 35725 35431
= 35721 1
* 3032 5
* 3032 5719
+ 35728 35729
* 12276 17
* 12276 9940
+ 35731 35732
= 35733 1
+ 14489 35729
+ 28684 35732
= 35736 28712
= 35732 1
* 112 5719
* 1 35739
* 127 9940
* 5 35741
= 35742 59
= 35741 1
* 363 112
* 3321 127
= 35746 4386
refl 35745
law 35748
subst 35747 363 5719 10008 35749
= 1 35746
* 3321 1
* 127 253
= 35752 35753
spec 12295 17 12296
spec 35754 112 35755
subst 35751 35745 35739 35756 35749
subst 35744 35745 35322 35750 35757
subst 35744 35322 35130 35330 35758
refl 35740
law 35760
subst 35743 35739 35130 35759 35761
spec 12279 5719 12281
subst 35738 35740 35131 35762 35763
refl 35735
law 35765
subst 35737 35729 35131 35764 35766
+ 1 35732
= 35733 35768
= 35731 1
* 1 148
* 5 146
= 35772 59
refl 35771
law 35774
subst 35773 148 9931 10766 35775
spec 12279 5 12281
subst 35770 35771 14489 35776 35777
refl 35730
law 35779
subst 35769 35728 14489 35778 35780
subst 35734 35735 35693 35767 35781
* 12276 25
+ 35731 12277
= 35783 35784
* 14863 8
* 14863 5
* 14863 1
+ 35787 35788
= 35786 35789
all 35790
spec 74 3032 3810
spec 35791 5 35792
spec 35785 5719 35793
subst 35727 35730 35693 35782 35794
refl 35724
law 35796
subst 35726 35718 35693 35795 35797
+ 1 35721
= 35722 35799
refl 35719
law 35801
subst 35800 35438 35428 35443 35802
subst 35723 35724 35694 35798 35803
* 35544 1
+ 59 12277
= 35805 35806
spec 79 3032 10015
spec 35807 35185 35808
subst 35692 35719 35694 35804 35809
subst 35692 35694 35549 35717 35810
refl 35689
law 35812
subst 35691 35683 35549 35811 35813
+ 1 35686
= 35687 35815
= 35685 1
* 51 5719
+ 734 35818
* 51 9940
+ 5099 35820
= 35821 1
+ 5 35818
+ 17 35820
= 35824 25
spec 56 5719 3810
refl 35823
law 35827
subst 35825 35818 5719 35826 35828
+ 1 35820
= 35821 35830
refl 35819
law 35832
subst 35831 734 5 10916 35833
subst 35822 35823 35185 35829 35834
* 51 25
+ 5099 55
= 35836 35837
spec 5123 5 5124
spec 35838 5719 35839
subst 35817 35819 35185 35835 35840
refl 35684
law 35842
subst 35816 35682 35185 35841 35843
subst 35688 35689 35550 35814 35844
* 35545 1
+ 55 35805
= 35846 35847
spec 4381 35541 4382
spec 35848 35185 35849
subst 35547 35684 35550 35845 35850
subst 35547 35550 35472 35681 35851
* 35542 460
* 35545 3322
= 35854 35846
refl 35853
law 35856
subst 35855 460 35185 35450 35857
* 1 3322
= 35125 35859
= 681 1
+ 35541 51
+ 35544 51
= 35863 1
+ 51 3032
+ 1 35865
spec 10043 3032 10045
+ 3032 51
+ 1 35868
+ 12276 51
+ 5 35870
= 35871 8
+ 12276 1
+ 1 12276
= 35873 35874
spec 15 3032 3810
spec 35875 51 35876
refl 35869
law 35878
subst 35872 35868 35865 35877 35879
+ 35544 1
+ 5 35873
= 35881 35882
spec 22 3032 10055
spec 35883 51 35884
subst 35864 35869 35866 35880 35885
subst 35864 35866 35542 35867 35886
s 35541
= 1 35863
+ 35541 0
s 35890
+ 35544 0
s 35892
= 35893 193
add0 35541
law 35895
refl 35891
law 35897
subst 35894 35890 35541 35896 35898
addS 35541 0
law 35900
subst 35864 35891 35888 35899 35901
refl 35862
law 35903
subst 35889 35862 35888 35902 35904
= 681 193
= 583 1
* 5017 1
* 8721 5
= 35909 1
+ 55 253
+ 734 3331
= 35912 1
+ 1 253
+ 5 3331
= 35915 8
refl 35914
law 35917
subst 35916 253 3032 12284 35918
+ 1 3331
= 35912 35920
refl 35911
law 35922
subst 35921 55 1 29783 35923
subst 35913 35914 35541 35919 35924
spec 10923 1 10924
subst 35910 35911 35541 35925 35926
= 583 64
refl 303
law 35929
subst 35928 298 5017 9965 35930
subst 35907 35908 35541 35927 35931
refl 459
law 35933
subst 35906 303 35541 35932 35934
subst 35861 35888 35862 35905 35935
subst 35861 35862 35542 35887 35936
refl 461
law 35938
subst 35860 459 35542 35937 35939
subst 35540 35853 35543 35858 35940
subst 35540 35543 35472 35852 35941
refl 462
law 35943
subst 35539 461 35472 35942 35944
subst 35127 35473 35136 35538 35945
subst 35127 35136 466 35468 35946
gen 35947
gen 35948
gen 35949
gen 35950
mp 471 35124 35951
intro 35952
imp 438 34024
all 35954
imp 35955 89
all 35956
imp 35957 89
imp 204 35958
all 35959
spec 35959 1 3810
spec 92 1 3810
mp 92 35961 35962
intro 35963
imp 302 34024
all 35965
imp 35966 89
all 35967
imp 35968 89
imp 394 35969
imp 35959 35970
all 35971
imp 1135 449
all 35973
imp 35974 89
all 35975
imp 35976 89
imp 97 35977
ind 35959
s 9461
* 35980 1
* 318 0
s 35982
= 35981 35983
imp 35984 89
all 35985
imp 35986 89
imp 1135 35987
all 35988
spec 35975 0 3810
spec 181 1 3810
imp 97 186
imp 752 35992
all 31227
spec 125 193 3810
spec 35994 0 35995
spec 35993 1 35996
mp 1135 35997 3810
mp 97 35998 4437
mp 180 35991 35999
intro 36000
dne 36001
intro 36002
gen 36003
mp 35989 35990 36004
intro 36005
intro 36006
mp 35978 35979 36007
spec 33304 5 33305
mp 102 36009 33307
mp 394 36010 3810
mp 204 3810 36011
* 32883 17
s 36013
= 34034 36014
imp 36015 89
all 36016
imp 36017 89
imp 9800 36018
all 36019
imp 36020 89
all 36021
imp 36022 89
* 399 5
= 36024 34207
imp 36025 89
all 36026
imp 36027 89
imp 36028 89
all 36029
* 529 5
= 36031 34218
imp 36032 89
all 36033
imp 36034 89
imp 36035 89
all 36036
imp 36037 89
imp 3354 36038
imp 8613 36039
imp 32881 36040
imp 9017 36041
imp 6994 32931
imp 244 36043
all 36044
* 700 5
s 34243
= 36046 36047
imp 36048 89
all 36049
imp 36050 89
imp 36051 89
all 36052
imp 36053 89
imp 394 36054
imp 25814 36055
imp 36045 36056
imp 32927 36057
all 36058
= 231 534
imp 36060 89
all 36061
imp 36062 89
= 59 705
imp 36064 89
all 36065
imp 36066 89
imp 378 36067
imp 244 36068
all 36069
* 789 5
* 18402 1
s 36072
= 36071 36073
imp 36074 89
all 36075
imp 36076 89
imp 36077 89
all 36078
imp 36079 89
imp 394 36080
imp 390 36081
imp 36070 36082
imp 36063 36083
all 36084
all 36085
spec 415 112 3810
spec 36086 17 36087
spec 36059 17 36088
spec 36042 5 36089
mp 374 36090 3810
mp 386 36091 3810
mp 8609 36092 8646
mp 811 36093 3810
* 34334 17
s 36095
= 34362 36096
imp 36097 89
all 36098
imp 36099 89
imp 9815 36100
all 36101
imp 36102 89
all 36103
imp 36104 89
= 7 844
imp 36106 89
all 36107
imp 36108 89
* 33109 1
* 33140 17
s 36111
= 36110 36112
imp 36113 89
all 36114
imp 36115 89
imp 36109 36116
all 36117
imp 36118 89
all 36119
imp 36120 89
* 127 36096
+ 36122 17
* 34334 36123
s 36124
= 34362 36125
imp 36126 89
all 36127
imp 36128 89
imp 9815 36129
all 36130
* 17 34207
+ 36132 1
spec 36119 36133 3810
* 789 1
= 36135 5
imp 36136 89
all 36137
imp 36138 89
s 34434
* 34083 36140
* 112 36140
+ 36142 5
* 32883 36143
s 36144
= 1 36125
* 34334 1
s 36147
* 127 36148
+ 36149 1
* 34334 36150
s 36151
* 34336 36148
= 36152 36153
* 33140 1
s 36155
* 5 36156
+ 36157 1
* 33140 36158
s 36159
* 33140 5
s 36161
* 36162 36156
= 36160 36163
all 36164
spec 426 32883 3810
spec 36165 112 36166
spec 36154 5 36167
refl 36145
law 36169
subst 36146 36145 36141 36168 36170
imp 8965 89
* 34336 36096
= 34362 36173
imp 36174 89
all 36175
imp 36176 89
* 33140 379
s 36178
= 36135 36179
imp 36180 89
all 36181
imp 36182 89
* 36179 5
= 36135 36184
imp 36185 89
all 36186
imp 36187 89
imp 36183 36188
= 34287 17
imp 36190 89
all 36191
imp 36192 89
= 34287 69
imp 36194 89
all 36195
imp 36196 89
imp 36193 36197
all 36198
* 193 527
s 36200
spec 264 36201 3810
spec 36199 34083 36202
spec 36189 36140 36203
= 36110 36179
imp 36205 89
all 36206
imp 36207 89
imp 9021 36208
spec 36209 1 3810
spec 209 127 33982
spec 267 1 3810
spec 266 127 36212
mp 9815 36213 3810
mp 4483 36211 36214
mp 36172 36215 3810
mp 3330 36210 36216
mp 34366 36204 36217
mp 36177 3810 36218
intro 36219
* 33140 112
s 36221
* 36179 36222
= 36110 36223
imp 36224 89
all 36225
imp 36226 89
subst 9719 1 127 3810 9721
* 844 705
s 36229
* 36230 1
= 36231 5
imp 36232 89
all 36233
imp 36234 89
* 36140 34083
= 1 36173
* 34336 1
* 1 34336
= 36238 36239
spec 66 34083 3810
spec 36240 36140 36241
refl 36141
law 36243
subst 36237 36141 36236 36242 36244
* 20154 1
= 36246 36096
imp 36247 89
all 36248
imp 36249 89
= 36231 36222
imp 36251 89
all 36252
imp 36253 89
* 36222 5
= 36231 36255
imp 36256 89
all 36257
imp 36258 89
imp 36254 36259
* 1001 794
s 36261
* 36262 1
= 36263 17
imp 36264 89
all 36265
imp 36266 89
= 36263 69
imp 36268 89
all 36269
imp 36270 89
imp 36267 36271
all 36272
spec 264 20085 3810
spec 36273 36140 36274
spec 36260 34083 36275
* 20085 17
= 36277 36140
spec 36248 17 3810
mp 36278 36279 3810
intro 36280
mp 36250 36276 36281
subst 36235 36236 36141 36245 36282
subst 36227 127 1 36228 36283
mp 36177 3810 36284
intro 36285
mp 36172 36220 36286
intro 36287
dne 36288
subst 36139 36141 36145 36171 36289
intro 36290
gen 36291
mp 36131 36134 36292
intro 36293
mp 36121 3810 36294
intro 36295
gen 36296
mp 36027 3810 36297
intro 36298
dne 36299
mp 36105 3810 36300
intro 36301
gen 36302
mp 36030 36094 36303
intro 36304
dne 36305
mp 36023 3810 36306
intro 36307
gen 36308
mp 35957 36012 36309
intro 36310
dne 36311
intro 36312
intro 36313
gen 36314
mp 35972 36008 36315
mp 35960 35964 36316
intro 36317
intro 36318
gen 36319
gen 36320
mp 458 35953 36321
intro 36322
* 17 10723
+ 36324 5
* 112 36325
s 36326
= 36327 1
* 17 17
* 5 36329
* 1 36330
+ 9156 5707
+ 36331 36332
+ 51 36333
s 363
* 36335 10723
= 1 36336
= 36336 1
+ 51 5707
+ 51 9156
* 36339 36340
+ 51 5719
* 36342 10757
= 36343 1
+ 36331 5707
+ 36340 36345
* 5 35130
+ 36347 5719
+ 10757 36348
= 36349 1
+ 9156 36345
+ 51 36351
+ 9931 36348
+ 51 36353
= 36354 231
+ 36347 1
+ 9931 36356
+ 36347 9933
= 36357 36358
+ 10524 8
+ 5 10527
= 36360 36361
all 36362
spec 34 9156 3810
spec 36363 36331 36364
spec 36359 5707 36365
refl 36352
law 36367
subst 36355 36351 36333 36366 36368
+ 10757 1
+ 51 9933
= 36370 36371
spec 5043 9156 5044
spec 36372 36345 36373
subst 36350 36352 36334 36369 36374
* 51 36340
* 5707 36340
+ 36376 36377
* 51 10757
* 5719 10757
+ 36379 36380
= 36381 1
+ 36340 36377
+ 10757 36380
= 36384 36370
= 36380 1
+ 5707 36331
spec 5722 36331 5723
* 5707 9156
+ 35387 36389
* 5719 51
* 5719 9931
+ 36391 36392
= 36393 1
+ 5707 36389
+ 5719 36392
= 36396 5720
= 36392 1
* 1 36329
* 5 36399
* 5 35129
* 17 36401
= 36402 1
* 64 36329
spec 14495 36329 14496
* 59 36329
* 69 35129
* 1 35129
= 36407 36408
refl 36406
law 36410
subst 36409 59 64 14501 36411
= 1 36407
spec 84 36329 29373
subst 36413 36406 36400 36414 36411
subst 36403 36406 36404 36412 36415
subst 36403 36404 36331 36405 36416
* 17 9156
* 5 36418
* 112 9931
* 17 36420
= 36421 70
= 36420 1
* 9156 17
* 9931 1
* 5 253
= 36425 36426
spec 85 17 12280
spec 36427 17 36428
* 70 17
* 148 112
= 36431 3032
refl 36430
law 36433
subst 36432 70 9156 9975 36434
= 1 36431
spec 14909 1 14910
spec 14947 17 36437
subst 36436 36430 36418 36438 36434
subst 36423 36430 36424 36435 36439
subst 36423 36424 36399 36429 36440
refl 36419
law 36442
subst 36422 36418 36399 36441 36443
spec 15189 9156 15190
subst 36398 36419 36400 36444 36445
subst 36398 36400 36331 36417 36446
refl 36395
law 36448
subst 36397 36389 36331 36447 36449
+ 1 36392
= 36393 36451
spec 53 5707 3810
refl 36390
law 36454
subst 36452 35387 5707 36453 36455
subst 36394 36395 36387 36450 36456
* 5719 231
+ 36391 15187
= 36458 36459
* 9940 8
* 9940 5
+ 36462 15201
= 36461 36463
all 36464
spec 74 5707 3810
spec 36465 51 36466
spec 36460 9156 36467
subst 36386 36390 36387 36457 36468
subst 36386 36387 36345 36388 36469
refl 36383
law 36471
subst 36385 36377 36345 36470 36472
+ 1 36380
= 36381 36474
= 36379 1
* 51 9156
+ 5098 36477
* 51 9931
+ 5098 36479
= 36480 1
+ 51 36477
+ 51 36479
= 36483 231
spec 56 9156 3810
refl 36482
law 36486
subst 36484 36477 9156 36485 36487
+ 1 36479
= 36480 36489
refl 36478
law 36491
subst 36490 5098 51 5112 36492
subst 36481 36482 36340 36488 36493
spec 5119 9156 5125
subst 36476 36478 36340 36494 36495
refl 36378
law 36497
subst 36475 36376 36340 36496 36498
subst 36382 36383 36346 36473 36499
* 36342 1
+ 55 15187
= 36501 36502
spec 4381 5707 4382
spec 36503 36340 36504
subst 36344 36378 36346 36500 36505
subst 36344 36346 36334 36375 36506
* 36339 417
* 36342 10723
= 36509 36501
= 10723 1
+ 9156 51
= 9933 14546
spec 15 9156 3810
spec 36513 51 36514
s 9156
= 1 10760
= 10760 1
+ 9156 0
s 36519
= 10777 193
add0 9156
law 36522
refl 36520
law 36524
subst 36521 36519 9156 36523 36525
addS 9156 0
law 36527
subst 36518 36520 36516 36526 36528
refl 36512
law 36530
subst 36517 36512 36516 36529 36531
= 10723 193
refl 417
law 36534
subst 36533 70 9156 9975 36535
subst 36511 36516 36512 36532 36536
subst 36511 36512 36340 36515 36537
refl 36508
law 36539
subst 36510 417 36340 36538 36540
* 1 10723
= 36336 36542
= 36335 1
+ 5707 51
spec 5722 51 5723
s 5707
+ 5719 51
= 1 36548
= 36548 1
+ 5707 0
s 36551
+ 5719 0
s 36553
= 36554 193
add0 5707
law 36556
refl 36552
law 36558
subst 36555 36551 5707 36557 36559
addS 5707 0
law 36561
subst 36550 36552 36547 36560 36562
refl 36545
law 36564
subst 36549 36545 36547 36563 36565
= 36335 193
refl 422
law 36568
subst 36567 69 5707 5713 36569
subst 36544 36547 36545 36566 36570
subst 36544 36545 36339 36546 36571
refl 423
law 36573
subst 36543 422 36339 36572 36574
subst 36338 36508 36341 36541 36575
subst 36338 36341 36334 36507 36576
subst 36337 423 36334 36577 36574
+ 36333 51
+ 9931 5719
+ 36347 36580
+ 36581 51
= 36582 1
+ 51 36332
+ 36331 36584
+ 36347 231
+ 51 36356
= 36586 36587
* 17 35150
+ 36589 8
+ 36589 1
+ 5 36591
= 36590 36592
all 36593
spec 34 36331 3810
spec 36594 51 36595
spec 36588 36332 36596
+ 36332 51
+ 36331 36598
+ 36580 51
+ 36347 36600
= 36601 36356
= 36600 1
+ 9156 36339
+ 9931 231
= 36605 36371
spec 36363 51 36364
spec 36606 5707 36607
+ 9156 36545
+ 9931 36548
= 36610 9933
refl 36609
law 36612
subst 36611 36545 36339 36546 36613
+ 36580 1
+ 9931 5720
= 36615 36616
+ 10524 5
+ 36618 1
= 36619 36360
all 36620
spec 23 9156 3810
spec 36621 5707 36622
spec 36617 51 36623
subst 36603 36609 36604 36614 36624
subst 36603 36604 36584 36608 36625
refl 36599
law 36627
subst 36602 36598 36584 36626 36628
+ 36581 1
+ 36347 36615
= 36630 36631
+ 36589 5
+ 36633 1
= 36634 36590
all 36635
spec 23 36331 3810
spec 36636 36332 36637
spec 36632 51 36638
subst 36583 36599 36585 36629 36639
subst 36583 36585 36334 36597 36640
s 36333
= 1 36582
+ 36333 0
s 36644
+ 36581 0
s 36646
= 36647 193
add0 36333
law 36649
refl 36645
law 36651
subst 36648 36644 36333 36650 36652
addS 36333 0
law 36654
subst 36583 36645 36642 36653 36655
refl 36579
law 36657
subst 36643 36579 36642 36656 36658
= 36327 193
= 36326 1
* 1 5707
+ 36662 5
+ 1 36663
* 17 36664
* 5 5719
+ 36666 17
+ 5 36667
* 112 36668
= 36669 1
* 17 36663
+ 70 36671
* 112 36667
+ 148 36673
= 36674 1
+ 9156 36671
+ 9931 36673
= 36677 9933
= 36673 1
* 17 36662
+ 36680 69
* 112 36666
+ 36682 363
= 36683 1
+ 36331 69
+ 36347 363
= 36686 36356
refl 36685
law 36688
subst 36687 69 5707 5713 36689
= 36683 5840
= 36682 1
* 17 5707
* 1 36693
* 5 35739
= 36695 59
= 35739 1
* 5707 17
spec 15189 17 15190
* 69 17
= 35745 3032
refl 36700
law 36702
subst 36701 69 5707 5713 36703
= 1 35745
spec 15239 17 15240
subst 36705 36700 36693 36706 36703
subst 36697 36700 36698 36704 36707
subst 36697 36698 36330 36699 36708
refl 36694
law 36710
subst 36696 36693 36330 36709 36711
* 9156 5707
spec 36427 5707 36428
* 70 5707
* 148 5719
= 36716 35128
refl 36715
law 36718
subst 36717 70 9156 9975 36719
= 1 36716
spec 14947 5707 36437
subst 36721 36715 36680 36722 36719
subst 36692 36715 36713 36720 36723
subst 36692 36713 36694 36714 36724
subst 36692 36694 36331 36712 36725
refl 36681
law 36727
subst 36691 36680 36331 36726 36728
subst 36684 36685 36345 36690 36729
+ 36666 1
* 112 36731
+ 36682 253
= 36732 36733
spec 5854 36662 5855
spec 36734 5 36735
subst 36679 36681 36345 36730 36736
refl 36676
law 36738
subst 36678 36671 36345 36737 36739
+ 1 36673
= 36674 36741
refl 36672
law 36743
subst 36742 70 9156 9975 36744
subst 36675 36676 36351 36740 36745
spec 5854 1 5855
spec 10564 36663 36747
subst 36670 36672 36351 36746 36748
subst 36670 36351 36333 36366 36749
= 36326 253
= 36325 1
+ 36663 1
+ 36667 5
= 36754 1
+ 36662 13
+ 36666 8
+ 5 36731
= 36757 36758
* 17 9940
+ 36760 8
+ 36760 1
+ 5 36762
= 36761 36763
all 36764
spec 34 36662 3810
spec 36765 1 36766
spec 36759 5 36767
+ 36662 8
+ 36666 18
= 36770 36731
refl 36769
law 36772
subst 36771 8 13 24106 36773
+ 36667 1
+ 36666 25
= 36775 36776
+ 36760 5
+ 36778 1
= 36779 36761
all 36780
spec 23 36662 3810
spec 36781 5 36782
spec 36777 1 36783
subst 36755 36769 36756 36774 36784
subst 36755 36756 36664 36768 36785
= 36325 13
= 36324 1
* 5 36340
* 17 10757
= 36790 1
+ 5 36662
spec 5863 36662 5864
* 5 9156
+ 10550 36794
* 17 9931
+ 5831 36796
= 36797 1
+ 5 36794
+ 17 36796
= 36800 25
= 36796 1
* 64 17
spec 14495 17 14496
* 59 17
* 69 112
= 36806 3032
refl 36805
law 36808
subst 36807 59 64 14501 36809
= 1 36806
spec 84 17 29373
subst 36811 36805 36794 36812 36809
subst 36802 36805 36803 36810 36813
subst 36802 36803 36662 36804 36814
refl 36799
law 36816
subst 36801 36794 36662 36815 36817
+ 1 36796
= 36797 36819
refl 36795
law 36821
subst 36820 10550 5 10555 36822
subst 36798 36799 36792 36818 36823
spec 10561 9156 10567
subst 36791 36795 36792 36824 36825
subst 36791 36792 36663 36793 36826
= 36324 70
refl 418
law 36829
subst 36828 417 36340 36538 36830
subst 36788 36789 36663 36827 36831
refl 419
law 36833
subst 36787 418 36663 36832 36834
subst 36752 36753 36664 36786 36835
refl 420
law 36837
subst 36751 419 36664 36836 36838
subst 36661 36665 36333 36750 36839
refl 421
law 36841
subst 36660 420 36333 36840 36842
subst 36328 36642 36579 36659 36843
subst 36328 36579 36334 36641 36844
subst 36328 36334 423 36578 36845
gen 36846
gen 36847
gen 36848
mp 427 36323 36849
intro 36850
* 18501 5
* 20085 1
s 36853
= 36852 36854
imp 36855 89
all 36856
imp 36857 89
imp 36858 89
all 36859
imp 36860 89
= 58 379
imp 36862 89
all 36863
spec 32880 193 3810
spec 235 1 3810
mp 235 36865 36866
imp 650 186
imp 5787 36868
spec 35994 17 35995
spec 36869 112 36870
+ 193 5
= 36872 17
spec 436 5 3810
+ 6 17
= 36875 1
+ 51 13
+ 168 5
= 1 36878
= 36878 1
+ 5015 5
= 36881 1
+ 51 18
= 36883 231
refl 5041
law 36885
subst 36884 8 13 24106 36886
+ 5015 1
+ 51 25
= 36888 36889
spec 5043 5 5044
spec 36890 1 36891
subst 36882 5041 36877 36887 36892
= 36878 13
refl 7
law 36895
subst 36894 6 4377 5882 36896
subst 36880 5040 36877 36893 36897
subst 36879 7 36877 36898 36896
+ 231 5
spec 5043 1 5044
spec 5042 5 36901
= 36875 42
= 6 1
spec 15 1 3810
spec 14 51 36905
= 1 5862
= 5862 1
s 4396
= 5869 193
refl 36909
law 36911
subst 36910 4396 1 11030 36912
addS 1 0
law 36914
subst 36908 36909 193 36913 36915
refl 10764
law 36917
subst 36907 10764 193 36916 36918
subst 36904 10764 231 36906 36919
refl 36872
law 36921
subst 36903 193 231 36920 36922
subst 36876 36900 36877 36902 36923
subst 36876 36877 7 36899 36924
subst 36876 7 17 3810 36925
mp 36873 36874 36926
intro 36927
mp 438 36871 36928
mp 1801 36929 3810
mp 3354 36867 36930
* 33018 5
s 36246
= 36932 36933
imp 36934 89
all 36935
imp 36936 89
imp 36937 89
all 36938
imp 36939 89
* 18501 1
* 18500 18500
* 18500 36942
s 36943
= 36941 36944
imp 36945 89
all 36946
= 231 18500
imp 36948 89
all 36949
imp 36950 89
spec 361 395 3810
spec 27329 379 27330
mp 9409 36953 27332
mp 32927 36954 3810
mp 36951 36952 36955
* 578 705
s 36957
* 36958 5
s 36231
= 36959 36960
imp 36961 89
all 36962
imp 36963 89
imp 36964 89
all 36965
imp 36966 89
* 576 33017
* 9902 36968
+ 36969 5
* 33018 36970
= 36971 36933
imp 36972 89
all 36973
imp 36974 89
* 298 18500
* 2677 36976
+ 36977 1
spec 36965 36978 3810
* 18501 36978
* 20085 36977
s 36981
= 36980 36982
spec 36973 36977 3810
= 36971 1
* 18501 36977
+ 36986 36941
* 33018 36969
+ 36988 36932
= 36989 1
+ 36986 36944
* 33017 33017
* 33017 36992
s 36993
+ 36988 36994
= 36995 1
* 528 36977
s 36997
+ 36986 36998
* 2337 36969
s 37000
+ 36988 37001
= 37002 1
+ 18501 528
* 37004 36977
s 37005
+ 33018 2337
* 37007 36969
s 37008
* 1 36969
s 37010
= 37009 37011
= 1 20154
= 20154 1
+ 298 168
* 37015 527
s 37016
+ 576 298
* 37018 534
s 37019
= 37020 1
+ 18500 528
s 37022
= 1 37007
+ 33018 1
+ 33017 1
s 37026
= 37025 37027
spec 11 18500 3810
spec 37028 528 37029
refl 37004
law 37031
subst 37024 37004 37023 37030 37032
= 37020 193
* 37018 1
+ 586 303
= 37035 37036
+ 578 5
* 37038 1
+ 27458 59
= 37039 37040
all 37041
spec 80 298 3810
spec 37042 168 37043
spec 37037 527 37044
refl 37017
law 37046
subst 37034 37016 37022 37045 37047
subst 37021 37023 37004 37033 37048
s 12175
= 20154 37050
s 1486
= 1 37018
addS 298 17
law 37054
refl 37015
law 37056
subst 37053 37015 37052 37055 37057
= 578 193
+ 576 112
= 1 37060
refl 1486
law 37062
subst 37061 1486 127 3810 37063
refl 576
law 37065
subst 37059 127 1486 37064 37066
subst 8729 37052 37015 37058 37067
refl 20085
law 37069
subst 37051 576 37015 37068 37070
subst 37014 37017 37004 37049 37071
subst 37013 20085 37004 37072 37070
refl 37006
law 37074
subst 37012 37004 20085 37073 37075
+ 36986 36997
s 37077
+ 36988 37000
s 37079
= 37080 193
= 1 37008
* 37007 1
* 33018 1
* 2337 1
+ 37084 37085
= 37083 37086
+ 36958 5
* 37088 1
* 36958 1
+ 37090 59
= 37089 37091
all 37092
spec 80 18501 3810
spec 37093 528 37094
spec 37087 36977 37095
refl 37005
law 37097
subst 37082 37005 37077 37096 37098
refl 37078
law 37100
subst 37081 37077 37005 37099 37101
addS 36986 36997
law 37103
subst 37003 37078 37006 37102 37104
subst 37003 37006 36982 37076 37105
+ 36988 193
= 36995 37107
= 1 37000
= 37000 1
* 168 2677
* 527 36976
* 37111 37112
* 534 36968
* 1 37114
= 37115 36993
* 298 9902
= 1 37117
= 37117 1
* 298 753
* 576 31898
= 37121 586
refl 37120
law 37123
subst 37122 753 527 3810 37124
+ 36666 9931
+ 5707 37126
+ 5 37127
= 1 37121
= 37121 1
+ 5 5707
* 5017 37131
* 8721 9926
= 37133 1
+ 37131 37126
+ 9926 1
+ 17 5720
= 37136 37137
spec 10532 5707 10533
spec 37138 37126 37139
* 51 37131
* 112 37131
+ 37141 37142
* 51 9926
* 127 9926
+ 37144 37145
= 37146 1
+ 37131 37142
+ 9926 37145
= 37149 37136
= 37145 1
+ 9931 36666
spec 10761 36666 10762
* 112 5707
+ 148 37154
* 127 5719
+ 146 37156
= 37157 1
+ 9931 37154
+ 10524 37156
= 37160 10527
= 37156 1
* 5 363
* 17 3321
= 37164 70
refl 37163
law 37166
subst 37165 363 5719 10008 37167
* 9931 17
* 10524 1
* 17 5851
= 37170 37171
spec 14948 112 14949
spec 37172 17 37173
* 148 17
* 146 112
= 37176 3032
refl 37175
law 37178
subst 37177 148 9931 10766 37179
= 1 37176
* 146 1
* 127 70
= 37182 37183
spec 12295 5 12296
spec 37184 17 37185
subst 37181 37175 37154 37186 37179
subst 37162 37175 37169 37180 37187
subst 37162 37169 37163 37174 37188
subst 37162 37163 36666 37168 37189
refl 37159
law 37191
subst 37161 37154 36666 37190 37192
+ 1 37156
= 37157 37194
refl 37155
law 37196
subst 37195 148 9931 10766 37197
subst 37158 37159 37152 37193 37198
* 127 25
+ 146 5851
= 37200 37201
* 379 8
+ 8111 9035
= 37203 37204
all 37205
spec 74 112 3810
spec 37206 5 37207
spec 37202 5707 37208
subst 37151 37155 37152 37199 37209
subst 37151 37152 37126 37153 37210
refl 37148
law 37212
subst 37150 37142 37126 37211 37213
+ 1 37145
= 37146 37215
= 37144 1
* 51 5707
+ 734 37218
+ 5099 35818
= 37220 1
+ 5 37218
+ 17 35818
= 37223 25
spec 56 5707 3810
refl 37222
law 37226
subst 37224 37218 5707 37225 37227
+ 1 35818
= 37220 37229
refl 37219
law 37231
subst 37230 734 5 10916 37232
subst 37221 37222 37131 37228 37233
spec 35838 5707 35839
subst 37217 37219 37131 37234 37235
refl 37143
law 37237
subst 37216 37141 37131 37236 37238
subst 37147 37148 37135 37214 37239
spec 10923 37131 10924
subst 37134 37143 37135 37240 37241
subst 37134 37135 37128 37140 37242
* 5017 753
* 8721 31898
= 37245 10921
= 31898 1
* 5015 5
* 5017 17
= 37249 1
+ 734 69
+ 5099 363
= 37252 1
+ 5 69
+ 17 363
= 37255 25
refl 37254
law 37257
subst 37256 69 5707 5713 37258
= 37252 5840
refl 37251
law 37261
subst 37260 734 5 10916 37262
subst 37253 37254 37131 37259 37263
= 35908 35911
spec 4381 17 4382
spec 37265 5 37266
subst 37250 37251 37131 37264 37267
= 31898 9156
refl 753
law 37270
subst 37269 168 5015 5074 37271
subst 37247 37248 37131 37268 37272
refl 37244
law 37274
subst 37246 753 37131 37273 37275
* 1 31898
= 37121 37277
subst 37278 298 5017 9965 37124
subst 37130 37244 37132 37276 37279
subst 37130 37132 37128 37243 37280
subst 37129 37120 37128 37281 37124
* 5015 10522
* 5017 10525
= 37284 1
+ 5707 36666
+ 10522 37286
+ 5719 36760
+ 10525 37288
= 37289 1
+ 9931 37286
+ 5 37291
+ 10524 37288
+ 17 37293
= 37294 25
= 37293 1
+ 5707 37152
+ 10524 36760
+ 5719 37298
= 37299 5720
refl 37297
law 37301
subst 37300 37152 37126 37153 37302
+ 10524 5720
+ 5719 10527
= 37304 37305
+ 2539 8
+ 2539 1
+ 5 37308
= 37307 37309
all 37310
spec 34 9931 3810
spec 37311 5707 37312
spec 37306 36666 37313
subst 37296 37297 37127 37303 37314
refl 37292
law 37316
subst 37295 37291 37127 37315 37317
spec 10529 37286 10534
subst 37290 37292 37128 37318 37319
* 51 10522
* 17 10522
+ 37321 37322
* 51 10525
* 112 10525
+ 37324 37325
= 37326 1
+ 10522 37322
+ 10525 37325
= 37329 10526
= 37325 1
+ 69 36796
* 112 10524
+ 363 37333
= 37334 1
+ 5707 36796
+ 5719 37333
= 37337 5720
= 37333 1
* 5707 112
spec 15189 112 15190
* 363 127
= 37342 4386
refl 36806
law 37344
subst 37343 69 5707 5713 37345
= 1 37342
spec 15239 112 15240
subst 37347 36806 36796 37348 37345
subst 37339 36806 37340 37346 37349
subst 37339 37340 36666 37341 37350
refl 37336
law 37352
subst 37338 36796 36666 37351 37353
+ 1 37333
= 37334 37355
refl 37332
law 37357
subst 37356 69 5707 5713 37358
subst 37335 37336 37286 37354 37359
* 112 25
+ 363 253
= 37361 37362
spec 5854 5 5855
spec 37363 9931 37364
subst 37331 37332 37286 37360 37365
refl 37328
law 37367
subst 37330 37322 37286 37366 37368
+ 1 37325
= 37326 37370
= 37324 1
+ 734 36479
* 51 10524
+ 5099 37374
= 37375 1
+ 5 36479
+ 17 37374
= 37378 25
spec 56 9931 3810
refl 37377
law 37381
subst 37379 36479 9931 37380 37382
+ 1 37374
= 37375 37384
refl 37373
law 37386
subst 37385 734 5 10916 37387
subst 37376 37377 10522 37383 37388
spec 35838 9931 35839
subst 37372 37373 10522 37389 37390
refl 37323
law 37392
subst 37371 37321 10522 37391 37393
subst 37327 37328 37287 37369 37394
spec 37265 10522 37266
subst 37285 37323 37287 37395 37396
subst 37285 37287 37128 37320 37397
* 5015 2677
* 5017 9902
= 37400 35908
refl 37399
law 37402
subst 37401 2677 10522 10931 37403
* 1 9902
= 37117 37405
refl 37111
law 37407
subst 37406 168 5015 5074 37408
subst 37119 37399 37283 37404 37409
subst 37119 37283 37128 37398 37410
subst 37119 37128 37120 37282 37411
subst 37119 37120 18500 37125 37412
subst 37118 37111 18500 37413 37408
* 33017 1
= 37415 36993
= 1 37114
= 37114 1
* 527 298
* 37419 18500
* 534 576
* 37421 33017
* 1 33017
= 37422 37423
spec 16904 298 16905
refl 37420
law 37426
subst 37424 37419 18500 37425 37427
= 1 37422
* 37421 1
* 534 586
= 37430 37431
spec 16917 298 16918
spec 37432 18500 37433
subst 37429 37420 37112 37434 37427
subst 37418 37420 36942 37428 37435
refl 37112
law 37437
subst 37417 37112 36942 37436 37438
refl 36943
law 37440
subst 37416 36942 37112 37439 37441
subst 37116 18500 37111 37414 37442
* 9902 1
* 2337 37444
* 37117 15062
= 37445 37446
* 24820 59
* 583 14980
= 37448 37449
all 37450
* 12660 59
* 1407 70
= 37452 37453
all 37454
all 37455
spec 369 168 3810
spec 37456 527 37457
spec 37451 2677 37458
spec 37447 36976 37459
subst 37110 37113 36943 37443 37460
refl 36997
law 37462
subst 37109 36997 36943 37461 37463
refl 36991
law 37465
subst 37108 36943 36997 37464 37466
subst 36996 36999 36982 37106 37467
+ 36988 1
= 36989 37469
refl 36987
law 37471
subst 37470 36941 36944 3810 37472
subst 36990 36991 36982 37468 37473
+ 36969 1
* 33018 37475
+ 36988 37084
= 37476 37477
* 36958 8
+ 36959 37090
= 37479 37480
all 37481
spec 74 18501 3810
spec 37482 36977 37483
spec 37478 1 37484
subst 36985 36987 36982 37474 37485
mp 36983 36984 37486
intro 37487
mp 36975 36979 37488
intro 37489
mp 36967 3810 37490
intro 37491
gen 37492
mp 36947 36956 37493
intro 37494
dne 37495
mp 36940 3810 37496
intro 37497
gen 37498
mp 36864 36931 37499
intro 37500
dne 37501
mp 36861 3810 37502
intro 37503
gen 37504
mp 393 3810 37505
intro 37506
dne 37507
intro 37508
intro 37509
intro 37510
intro 37511
gen 37512
gen 37513
gen 37514
gen 37515
mp 416 36851 37516
intro 37517
* 3321 69
= 37519 1
* 112 83
* 112 69
* 127 37522
= 37523 1
* 112 14494
* 146 148
= 1 37526
spec 37184 70 37185
refl 365
law 37529
subst 37527 365 37525 37528 37530
= 37523 5851
= 37522 1
* 17 148
= 1 37534
= 37534 1
= 37534 70
refl 14494
law 37538
subst 37537 70 9156 9975 37539
subst 37536 36794 36662 36815 37540
subst 37535 14494 36662 37541 37539
* 17 64
= 37154 1
* 1 69
= 37163 59
refl 37545
law 37547
subst 37546 69 5707 5713 37548
* 9156 5
spec 36427 5 36428
* 70 5
= 37175 9156
refl 37552
law 37554
subst 37553 70 9156 9975 37555
= 1 37175
spec 14947 5 36437
subst 37557 37552 37543 37558 37555
subst 37544 37552 37550 37556 37559
subst 37544 37550 37545 37551 37560
subst 37544 37545 36662 37549 37561
= 37522 253
refl 83
law 37564
subst 37563 59 64 14501 37565
subst 37533 37543 36662 37562 37566
subst 37533 36662 14494 37542 37567
refl 37521
law 37569
subst 37532 83 14494 37568 37570
subst 37524 37525 365 37531 37571
spec 35754 59 35755
subst 37520 37521 365 37572 37573
gen 37574
gen 37575
gen 37576
gen 37577
mp 370 37518 37578
intro 37579
* 17 36329
s 37581
= 1434 37582
imp 37583 89
all 37584
imp 37585 89
s 59
* 6 37587
= 37588 356
spec 37584 37587 3810
s 64
* 193 37591
* 1 1
* 1 37593
s 37594
= 37592 37595
* 6 5
s 37597
* 20932 37598
= 37599 1
+ 37593 37594
+ 37593 37601
+ 37593 37602
+ 1 37603
+ 1 37604
+ 1 37605
+ 51 37606
+ 51 37607
* 193 193
* 193 37609
s 37610
* 6 6
* 6 37612
s 37613
= 1 37614
= 37614 1
+ 37607 51
+ 354 355
+ 354 37618
+ 354 37619
+ 5 37620
+ 5 37621
+ 5 37622
+ 51 37623
+ 37624 51
= 37625 1
+ 37606 51
+ 51 37627
+ 37623 51
+ 51 37629
= 37630 231
= 37629 1
+ 51 37605
+ 1 37633
spec 10043 37605 10045
+ 37605 51
+ 1 37636
+ 37622 51
+ 5 37638
= 37639 8
= 37638 1
+ 51 37604
+ 1 37642
spec 10043 37604 10045
+ 37604 51
+ 1 37645
+ 37621 51
+ 5 37647
= 37648 8
= 37647 1
+ 51 37603
+ 1 37651
spec 10043 37603 10045
+ 37603 51
+ 1 37654
+ 37620 51
+ 5 37656
= 37657 8
= 37656 1
+ 51 37602
+ 37593 37660
+ 354 231
+ 354 1
+ 51 37663
= 37662 37664
+ 36329 8
+ 36329 1
+ 5 37667
= 37666 37668
all 37669
spec 34 37593 3810
spec 37670 51 37671
spec 37665 37602 37672
+ 37602 51
+ 37593 37674
+ 37619 51
+ 354 37676
= 37677 37663
= 37676 1
+ 51 37601
+ 37593 37680
spec 37665 37601 37672
+ 37601 51
+ 37593 37683
+ 37618 51
+ 354 37685
= 37686 37663
= 37685 1
+ 51 37594
+ 37593 37689
spec 37665 37594 37672
+ 37594 51
+ 37593 37692
+ 355 51
+ 354 37694
= 37695 37663
+ 355 1
+ 1 355
= 37697 37698
spec 15 37594 3810
spec 37699 51 37700
refl 37693
law 37702
subst 37696 37692 37689 37701 37703
+ 37618 1
+ 354 37697
= 37705 37706
+ 36329 5
+ 37708 1
= 37709 37666
all 37710
spec 23 37593 3810
spec 37711 37594 37712
spec 37707 51 37713
subst 37688 37693 37690 37704 37714
subst 37688 37690 37680 37691 37715
refl 37684
law 37717
subst 37687 37683 37680 37716 37718
+ 37619 1
+ 354 37705
= 37720 37721
spec 37711 37601 37712
spec 37722 51 37723
subst 37679 37684 37681 37719 37724
subst 37679 37681 37660 37682 37725
refl 37675
law 37727
subst 37678 37674 37660 37726 37728
+ 37620 1
+ 354 37720
= 37730 37731
spec 37711 37602 37712
spec 37732 51 37733
subst 37659 37675 37661 37729 37734
subst 37659 37661 37651 37673 37735
refl 37655
law 37737
subst 37658 37654 37651 37736 37738
+ 37621 1
+ 5 37730
= 37740 37741
spec 22 37603 10055
spec 37742 51 37743
subst 37650 37655 37652 37739 37744
subst 37650 37652 37642 37653 37745
refl 37646
law 37747
subst 37649 37645 37642 37746 37748
+ 37622 1
+ 5 37740
= 37750 37751
spec 22 37604 10055
spec 37752 51 37753
subst 37641 37646 37643 37749 37754
subst 37641 37643 37633 37644 37755
refl 37637
law 37757
subst 37640 37636 37633 37756 37758
+ 37623 1
+ 5 37750
= 37760 37761
spec 22 37605 10055
spec 37762 51 37763
subst 37632 37637 37634 37759 37764
subst 37632 37634 37607 37635 37765
refl 37628
law 37767
subst 37631 37627 37607 37766 37768
+ 37624 1
+ 51 37760
= 37770 37771
spec 5043 37606 5044
spec 37772 51 37773
subst 37626 37628 37608 37769 37774
s 37607
= 1 37625
+ 37607 0
s 37778
+ 37624 0
s 37780
= 37781 193
add0 37607
law 37783
refl 37779
law 37785
subst 37782 37778 37607 37784 37786
addS 37607 0
law 37788
subst 37626 37779 37776 37787 37789
refl 37617
law 37791
subst 37777 37617 37776 37790 37792
= 37614 193
= 37613 1
+ 1 37593
+ 1 37796
+ 51 37797
* 231 37798
+ 5 354
+ 5 37800
+ 51 37801
* 4377 37802
= 37803 1
+ 1 37602
+ 37798 37805
+ 5 37619
+ 37802 37807
= 37808 1
+ 37797 37805
+ 51 37810
+ 37801 37807
+ 51 37812
= 37813 231
= 37812 1
+ 37796 37805
+ 1 37816
+ 37800 37807
+ 5 37818
= 37819 8
= 37818 1
+ 37593 37805
+ 1 37822
+ 354 37807
+ 5 37824
= 37825 8
+ 354 8
+ 5 37663
= 37827 37828
spec 37670 1 37671
spec 37829 37602 37830
refl 37823
law 37832
subst 37826 37822 37604 37831 37833
+ 37800 1
= 37835 37828
spec 22 37593 10055
spec 37836 37805 37837
subst 37821 37823 37605 37834 37838
refl 37817
law 37840
subst 37820 37816 37605 37839 37841
+ 37801 1
+ 5 37835
= 37843 37844
spec 22 37796 10055
spec 37845 37805 37846
subst 37815 37817 37606 37842 37847
refl 37811
law 37849
subst 37814 37810 37606 37848 37850
+ 37802 1
+ 51 37843
= 37852 37853
spec 5043 37797 5044
spec 37854 37805 37855
subst 37809 37811 37607 37851 37856
* 51 37798
* 1 37798
+ 37858 37859
* 51 37802
* 5 37802
+ 37861 37862
= 37863 1
+ 37798 37859
+ 37802 37862
= 37866 37852
= 37862 1
* 1 37797
+ 52 37869
* 5 37801
+ 10550 37871
= 37872 1
+ 1 37869
+ 5 37871
= 37875 8
= 37871 1
* 1 37796
+ 37593 37878
* 5 37800
+ 354 37880
= 37881 37663
* 5 8
+ 354 59
= 37883 37884
spec 73 1 14555
spec 37885 37593 37886
refl 37879
law 37888
subst 37882 37878 37601 37887 37889
spec 37885 37796 37886
subst 37877 37879 37602 37890 37891
refl 37874
law 37893
subst 37876 37869 37602 37892 37894
+ 1 37871
= 37872 37896
refl 37870
law 37898
subst 37897 52 1 14548 37899
subst 37873 37874 37805 37895 37900
spec 14554 37797 14556
subst 37868 37870 37805 37901 37902
refl 37865
law 37904
subst 37867 37859 37805 37903 37905
+ 1 37862
= 37863 37907
= 37861 1
* 51 37797
+ 5098 37910
* 51 37801
+ 5098 37912
= 37913 1
+ 51 37910
+ 51 37912
= 37916 231
= 37912 1
* 51 37796
+ 55 37919
* 51 37800
+ 734 37921
= 37922 1
+ 1 37919
+ 5 37921
= 37925 8
= 37921 1
* 51 37593
+ 55 37928
* 51 354
+ 734 37930
= 37931 1
+ 1 37928
+ 5 37930
= 37934 8
spec 56 37593 3810
refl 37933
law 37937
subst 37935 37928 37593 37936 37938
+ 1 37930
= 37931 37940
refl 37929
law 37942
subst 37941 55 1 29783 37943
subst 37932 37933 37796 37939 37944
spec 5123 1 5124
spec 5122 37593 37946
subst 37927 37929 37796 37945 37947
refl 37924
law 37949
subst 37926 37919 37796 37948 37950
+ 1 37921
= 37922 37952
refl 37920
law 37954
subst 37953 55 1 29783 37955
subst 37923 37924 37797 37951 37956
spec 5122 37796 37946
subst 37918 37920 37797 37957 37958
refl 37915
law 37960
subst 37917 37910 37797 37959 37961
+ 1 37912
= 37913 37963
refl 37911
law 37965
subst 37964 5098 51 5112 37966
subst 37914 37915 37798 37962 37967
spec 5119 37797 5125
subst 37909 37911 37798 37968 37969
refl 37860
law 37971
subst 37908 37858 37798 37970 37972
subst 37864 37865 37806 37906 37973
spec 4381 1 4382
spec 4380 37798 37975
subst 37804 37860 37806 37974 37976
subst 37804 37806 37607 37857 37977
* 231 37609
* 4377 37612
= 37980 4378
= 37612 1
* 231 231
* 4377 4377
= 37984 1
+ 231 37796
spec 5042 37796 36901
* 1 231
+ 5117 37988
* 51 4377
* 5 4377
+ 37990 37991
= 37992 1
+ 231 37988
+ 4377 37991
= 37995 5040
= 37991 1
+ 52 37593
+ 10550 354
+ 1 354
= 37999 38000
refl 37998
law 38002
subst 38001 52 1 14548 38003
spec 14554 1 14556
subst 37997 37998 37796 38004 38005
refl 37994
law 38007
subst 37996 37988 37796 38006 38008
+ 1 37991
= 37992 38010
= 37990 1
+ 5098 734
= 38013 1
+ 51 55
+ 51 734
= 38016 231
refl 38015
law 38018
subst 38017 55 1 29783 38019
+ 1 734
= 38013 38021
refl 5118
law 38023
subst 38022 5098 51 5112 38024
subst 38014 38015 231 38020 38025
spec 5119 1 5125
subst 38012 5118 231 38026 38027
refl 37989
law 38029
subst 38011 5117 231 38028 38030
subst 37993 37994 37986 38009 38031
spec 4380 231 37975
subst 37985 37989 37986 38032 38033
subst 37985 37986 37798 37987 38034
* 231 193
* 4377 6
= 38037 4378
refl 38036
law 38039
subst 38038 193 231 36920 38040
* 1 6
= 37612 38042
refl 37609
law 38044
subst 38043 193 231 36920 38045
subst 37982 38036 37983 38041 38046
subst 37982 37983 37798 38035 38047
refl 37979
law 38049
subst 37981 37609 37798 38048 38050
* 1 37612
= 37613 38052
refl 37610
law 38054
subst 38053 193 231 36920 38055
subst 37795 37979 37799 38051 38056
subst 37795 37799 37607 37978 38057
refl 37611
law 38059
subst 37794 37610 37607 38058 38060
subst 37616 37776 37617 37793 38061
subst 37616 37617 37608 37775 38062
subst 37615 37611 37608 38063 38060
+ 51 231
+ 51 37796
* 38065 38066
+ 51 4377
+ 51 37800
* 38068 38069
= 38070 1
+ 1 37805
+ 51 38072
+ 38066 38073
+ 5 37807
+ 51 38075
+ 38069 38076
= 38077 1
+ 37796 38073
+ 51 38079
+ 37800 38076
+ 51 38081
= 38082 231
= 38081 1
+ 37593 38073
+ 1 38085
+ 354 38076
+ 5 38087
= 38088 8
= 38087 1
+ 37593 38072
+ 51 38091
+ 354 38075
+ 51 38093
= 38094 231
= 38093 1
spec 37829 37805 37830
subst 38096 37823 37605 37834 38097
refl 38092
law 38099
subst 38095 38091 37605 38098 38100
spec 37665 38072 37672
subst 38090 38092 37633 38101 38102
refl 38086
law 38104
subst 38089 38085 37633 38103 38105
spec 37836 38073 37837
subst 38084 38086 37634 38106 38107
subst 38084 37634 37607 37635 38108
refl 38080
law 38110
subst 38083 38079 37607 38109 38111
+ 38069 1
+ 51 37835
= 38113 38114
spec 5043 37796 5044
spec 38115 38073 38116
subst 38078 38080 37608 38112 38117
* 51 38066
* 231 38066
+ 38119 38120
* 51 38069
* 4377 38069
+ 38122 38123
= 38124 1
+ 38066 38120
+ 38069 38123
= 38127 38113
= 38123 1
+ 1 37601
+ 38066 38130
+ 5 37618
+ 38069 38132
= 38133 1
+ 37796 38130
+ 51 38135
+ 37800 38132
+ 51 38137
= 38138 231
= 38137 1
+ 37593 38130
+ 1 38141
+ 354 38132
+ 5 38143
= 38144 8
spec 37829 37601 37830
refl 38142
law 38147
subst 38145 38141 37805 38146 38148
spec 37836 38130 37837
subst 38140 38142 38072 38149 38150
refl 38136
law 38152
subst 38139 38135 38072 38151 38153
spec 38115 38130 38116
subst 38134 38136 38073 38154 38155
* 1 38066
+ 38119 38157
* 5 38069
+ 38122 38159
= 38160 1
+ 38066 38157
+ 38069 38159
= 38163 38113
= 38159 1
+ 52 37878
+ 10550 37880
= 38167 1
+ 1 37878
+ 5 37880
= 38170 8
refl 38169
law 38172
subst 38171 37878 37601 37887 38173
+ 1 37880
= 38167 38175
refl 38166
law 38177
subst 38176 52 1 14548 38178
subst 38168 38169 38130 38174 38179
spec 14554 37796 14556
subst 38165 38166 38130 38180 38181
refl 38162
law 38183
subst 38164 38157 38130 38182 38184
+ 1 38159
= 38160 38186
= 38122 1
+ 5098 37919
+ 5098 37921
= 38190 1
+ 51 37919
+ 51 37921
= 38193 231
refl 38192
law 38195
subst 38194 37919 37796 37948 38196
= 38190 37952
refl 38189
law 38199
subst 38198 5098 51 5112 38200
subst 38191 38192 38066 38197 38201
spec 5119 37796 5125
subst 38188 38189 38066 38202 38203
refl 38158
law 38205
subst 38187 38119 38066 38204 38206
subst 38161 38162 38131 38185 38207
spec 4380 38066 37975
subst 38129 38158 38131 38208 38209
subst 38129 38131 38073 38156 38210
refl 38126
law 38212
subst 38128 38120 38073 38211 38213
+ 1 38123
= 38124 38215
refl 38121
law 38217
subst 38216 38119 38066 38204 38218
subst 38125 38126 38074 38214 38219
* 38068 1
+ 55 4378
= 38221 38222
spec 4381 231 4382
spec 38223 38066 38224
subst 38071 38121 38074 38220 38225
subst 38071 38074 37608 38118 38226
* 193 1
s 38228
* 38065 38229
* 38068 37598
= 38231 38221
= 37598 1
+ 37796 51
+ 37800 51
= 38235 1
+ 51 37593
+ 1 38237
spec 10043 37593 10045
+ 37593 51
+ 1 38240
+ 354 51
+ 5 38242
= 38243 8
= 37663 38000
spec 15 37593 3810
spec 38245 51 38246
refl 38241
law 38248
subst 38244 38240 38237 38247 38249
spec 37836 51 37837
subst 38236 38241 38238 38250 38251
subst 38236 38238 38066 38239 38252
s 37796
= 1 38235
+ 37796 0
s 38256
+ 37800 0
s 38258
= 38259 193
add0 37796
law 38261
refl 38257
law 38263
subst 38260 38256 37796 38262 38264
addS 37796 0
law 38266
subst 38236 38257 38254 38265 38267
refl 38234
law 38269
subst 38255 38234 38254 38268 38270
= 37598 193
= 37597 1
* 231 1
* 4377 5
= 38275 1
+ 55 37593
+ 734 354
= 38278 38000
refl 38277
law 38280
subst 38279 55 1 29783 38281
spec 4380 1 37975
subst 38276 38277 37796 38282 38283
= 37597 64
refl 38228
law 38286
subst 38285 193 231 36920 38287
subst 38273 38274 37796 38284 38288
refl 38229
law 38290
subst 38272 38228 37796 38289 38291
subst 38233 38254 38234 38271 38292
subst 38233 38234 38066 38253 38293
refl 38230
law 38295
subst 38232 38229 38066 38294 38296
* 1 37598
= 37599 38298
s 193
= 20932 1
+ 231 51
+ 4377 51
= 38303 1
+ 51 10764
+ 51 5862
= 38306 231
refl 38305
law 38308
subst 38307 10764 231 36906 38309
spec 5042 51 36901
subst 38304 38305 38065 38310 38311
s 231
= 1 38303
+ 231 0
s 38315
+ 4377 0
s 38317
= 38318 193
add0 231
law 38320
refl 38316
law 38322
subst 38319 38315 231 38321 38323
addS 231 0
law 38325
subst 38304 38316 38313 38324 38326
refl 38302
law 38328
subst 38314 38302 38313 38327 38329
= 20932 193
refl 38300
law 38332
subst 38331 193 231 36920 38333
subst 38301 38313 38302 38330 38334
subst 38301 38302 38065 38312 38335
* 38300 38229
refl 38337
law 38338
subst 38299 38300 38065 38336 38339
subst 37600 38230 38067 38297 38340
subst 37600 38067 37608 38227 38341
subst 37600 37608 37611 38064 38342
subst 37596 193 5 9780 38343
mp 37589 37590 38344
intro 38345
mp 37586 3810 38346
intro 38347
gen 38348
mp 196 9758 38349
intro 38350
dne 38351
intro 38352
gen 38353
mp 362 37580 38354
intro 38355
mp 192 25772 9724
intro 38357
gen 38358
mp 353 38356 38359
intro 38360
imp 331 89
all 38362
= 33325 17
imp 38364 89
all 38365
imp 38366 89
imp 38367 89
imp 631 38368
imp 38369 89
imp 38370 89
all 38371
imp 38372 89
* 193 5
spec 315 38374 3810
spec 38373 17 38375
imp 639 89
all 38377
imp 38378 89
spec 38377 1 3810
imp 33332 639
* 396 1
+ 38382 5
= 38383 527
imp 38384 89
all 38385
imp 38386 89
imp 38387 89
imp 20433 38388
imp 38389 89
imp 38390 20442
all 38391
= 324 534
imp 38393 89
all 38394
imp 38395 89
imp 38396 89
imp 322 38397
imp 38398 89
= 534 333
imp 38400 89
all 38401
imp 38402 89
imp 38403 89
imp 322 38404
imp 38405 89
imp 38399 38406
all 38407
all 38408
spec 344 112 3810
spec 38409 17 38410
spec 38392 5 38411
spec 38381 1 38412
mp 331 38413 3810
mp 340 38380 38414
intro 38415
mp 38379 3810 38416
intro 38417
gen 38418
mp 38363 38376 38419
intro 38420
dne 38421
gen 38422
gen 38423
gen 38424
mp 351 38361 38425
intro 38426
mp 330 3810 33459
intro 38428
dne 38429
mp 322 3810 38430
mp 328 3810 3810
intro 38432
intro 38433
mp 330 3810 38434
intro 38435
dne 38436
spec 479 1 3810
= 1 33472
subst 38439 324 127 3810 33480
subst 9452 324 333 33481 38440
mp 334 38438 38441
intro 38442
mp 481 3810 38443
intro 38444
gen 38445
mp 327 38437 38446
intro 38447
dne 38448
mp 337 38431 38449
intro 38450
intro 38451
gen 38452
gen 38453
gen 38454
gen 38455
mp 345 38427 38456
intro 38457
= 304 168
imp 38459 89
all 38460
imp 38461 89
imp 38462 89
imp 302 38463
imp 38464 89
imp 38465 89
all 38466
imp 38467 89
imp 314 38468
all 38469
= 9785 0
imp 38471 89
all 38472
imp 38473 89
imp 38474 89
imp 9784 38475
imp 38476 89
imp 38477 89
all 38478
imp 38479 89
ind 314
+ 58 0
= 38482 0
imp 38483 89
all 38484
imp 38485 89
imp 38486 89
imp 235 38487
imp 38488 89
spec 38478 0 3810
mp 235 3810 36866
* 193 0
+ 38492 0
= 38493 0
spec 38484 0 3810
* 6 0
+ 38496 0
= 38497 1
mul0 193
law 38499
add0 38492
law 38501
subst 38498 38492 0 38500 38502
mp 38494 38495 38503
intro 38504
mp 38486 38491 38505
intro 38506
mp 38489 38490 38507
intro 38508
mp 38480 38481 38509
+ 586 5
= 38511 298
imp 38512 89
all 38513
imp 38514 89
imp 38515 89
imp 9800 38516
imp 38517 89
imp 38518 89
all 38519
imp 38520 89
mp 308 3810 3810
intro 38522
intro 38523
mp 310 3810 38524
intro 38525
dne 38526
+ 27458 5
= 38528 576
imp 38529 89
all 38530
imp 38531 89
imp 38532 89
imp 9815 38533
imp 38534 89
imp 38535 89
all 38536
imp 38537 89
= 6 298
imp 38539 89
= 20653 576
imp 38541 89
all 38542
imp 38543 89
+ 586 168
= 38545 298
imp 38546 89
all 38547
imp 38548 89
imp 38549 89
imp 38544 38550
imp 38551 89
spec 38536 6 3810
imp 5861 89
imp 38554 26250
imp 4866 38555
spec 210 6 3810
spec 38556 298 38557
mp 32782 38558 3810
mp 38540 38559 3810
mp 38544 3810 38560
+ 303 6
= 38562 168
spec 38547 1 3810
+ 583 168
= 38565 1
s 304
s 33502
= 38568 193
refl 38567
law 38570
subst 38569 304 17 3810 38571
addS 303 5
law 38573
subst 38566 38567 168 38572 38574
mp 38563 38564 38575
intro 38576
mp 38549 38561 38577
intro 38578
mp 38552 38553 38579
intro 38580
mp 38538 3810 38581
intro 38582
+ 586 0
= 38584 298
imp 38585 89
all 38586
imp 38587 89
imp 38588 89
imp 9413 38589
imp 38590 89
spec 38536 0 3810
spec 235 112 3810
mp 9413 3810 38593
* 298 193
+ 38595 0
= 38596 168
spec 38586 193 3810
+ 33895 0
= 38599 1
+ 303 298
= 33741 1
+ 64 1
+ 64 168
= 38603 38604
= 1 168
refl 6
law 38607
subst 38606 6 298 3810 38608
subst 14755 298 6 38609 5735
+ 58 6
refl 38611
law 38612
subst 38605 6 298 38610 38613
subst 38602 38562 168 38575 38614
mulS 298 1
law 38616
add0 38595
law 38618
subst 38600 38595 38601 38617 38619
subst 38600 38601 168 38615 38620
mp 38597 38598 38621
intro 38622
mp 38588 38594 38623
intro 38624
mp 38591 38592 38625
intro 38626
mp 38538 3810 38627
intro 38628
mp 38540 38583 38629
intro 38630
dne 38631
mp 38538 3810 38632
intro 38633
gen 38634
mp 307 38527 38635
intro 38636
dne 38637
intro 38638
mp 310 3810 33633
intro 38640
dne 38641
mp 302 38639 38642
mp 38521 3810 38643
intro 38644
gen 38645
mp 313 3810 38646
intro 38647
dne 38648
intro 38649
gen 38650
mp 38470 38510 38651
gen 38652
mp 316 38458 38653
intro 38654
imp 26255 283
imp 244 38656
all 38657
imp 38658 287
imp 38659 89
imp 38660 89
imp 244 38661
imp 38662 89
imp 38663 89
all 38664
imp 38665 89
imp 295 38666
all 38667
imp 25707 283
imp 244 38669
all 38670
imp 38671 200
imp 38672 89
imp 38673 89
imp 244 38674
imp 38675 89
imp 38676 89
all 38677
imp 38678 89
ind 295
= 59 168
imp 38681 89
all 38682
imp 38683 89
imp 25707 38684
imp 244 38685
all 38686
imp 102 89
imp 38687 38688
imp 38689 89
imp 38690 89
imp 235 38691
imp 38692 89
spec 38677 193 3810
spec 181 0 3810
spec 4430 1 4431
spec 4429 0 38696
mp 244 38697 3810
mp 25707 38698 3810
mp 17493 38695 38699
intro 38700
dne 38701
intro 38702
intro 38703
gen 38704
mp 38687 3810 38705
mp 102 38706 33307
intro 38707
mp 38690 38491 38708
intro 38709
mp 38693 38694 38710
intro 38711
mp 38679 38680 38712
= 8 576
imp 38714 89
all 38715
imp 38716 89
imp 38717 283
imp 244 38718
all 38719
imp 650 89
imp 38720 38721
imp 38722 89
imp 38723 89
imp 244 38724
imp 38725 89
imp 38726 89
all 38727
imp 38728 89
* 5 168
= 231 38730
imp 38731 89
all 38732
imp 38733 89
= 59 9881
imp 38735 89
all 38736
imp 38737 89
imp 26255 38738
imp 244 38739
all 38740
= 113 38730
imp 38742 89
all 38743
imp 38744 89
imp 38745 89
imp 38741 38746
imp 38747 89
imp 38748 89
imp 38734 38749
imp 38750 89
spec 38727 38042 3810
spec 251 1 3810
spec 250 6 38753
mp 244 38754 3810
spec 235 5 3810
mp 4425 38755 38756
mp 38734 3810 38757
imp 38606 89
= 70 112
imp 38760 89
all 38761
imp 38762 89
= 70 148
imp 38764 89
all 38765
imp 38766 89
imp 38763 38767
spec 264 1 3810
spec 263 5 38769
spec 38768 168 38770
imp 378 431
imp 244 38772
spec 38773 1 3810
mp 244 38774 3810
spec 266 17 36212
spec 209 168 33982
mp 26255 38777 3810
mp 38759 38778 3810
mp 302 38776 38779
mp 279 38775 38780
mp 283 38771 38781
mp 38738 3810 38782
intro 38783
= 64 38730
spec 38736 5 3810
= 9156 9881
subst 9719 1 168 3810 9721
= 303 5146
spec 66 168 3810
spec 38789 5 38790
subst 38787 168 1 38788 38791
mp 38785 38786 38792
intro 38793
mp 38738 3810 38794
intro 38795
mp 38759 38784 38796
intro 38797
dne 38798
intro 38799
intro 38800
gen 38801
mp 38741 3810 38802
= 8 38730
imp 38804 89
all 38805
imp 38806 89
spec 32595 1 32596
spec 34122 38042 38808
mp 121 38809 3810
spec 274 1 3810
spec 273 6 38811
mp 4425 38812 38756
mp 38807 38810 38813
mp 38745 38803 38814
intro 38815
mp 38748 38758 38816
intro 38817
mp 38751 38752 38818
intro 38819
intro 38820
mp 121 3810 3810
intro 38822
intro 38823
mp 288 3810 38824
intro 38825
dne 38826
mp 121 38821 38827
intro 38828
mp 286 3810 3810
intro 38830
intro 38831
mp 288 3810 38832
intro 38833
dne 38834
mp 286 38829 38835
intro 38836
mp 289 3810 3810
intro 38838
intro 38839
mp 291 3810 38840
intro 38841
dne 38842
mp 289 38837 38843
intro 38844
mp 291 3810 32747
intro 38846
dne 38847
mp 244 38845 38848
intro 38849
mp 292 38850 3810
mp 38729 3810 38851
intro 38852
gen 38853
mp 294 3810 38854
intro 38855
dne 38856
intro 38857
gen 38858
mp 38668 38713 38859
gen 38860
mp 297 38655 38861
intro 38862
+ 5831 1
= 38864 69
imp 38865 89
all 38866
imp 38867 89
= 25 5831
imp 38869 89
all 38870
imp 38871 89
= 113 5833
imp 38873 89
all 38874
imp 38875 89
+ 5833 1
= 38877 5
imp 38878 89
all 38879
imp 38880 89
imp 38881 121
imp 38876 38882
spec 34123 10550 34124
spec 38883 59 38884
= 5 10550
spec 6882 10550 6883
= 1 5831
refl 10550
law 38889
subst 38888 10550 5 10555 38890
mp 38886 38887 38891
mp 38872 38885 38892
= 38877 148
imp 38894 89
all 38895
imp 38896 89
imp 244 38897
imp 8609 38898
= 147 3331
imp 38900 89
all 38901
imp 38902 89
imp 108 38903
imp 8613 38904
all 38905
= 8624 148
imp 38907 89
all 38908
imp 38909 89
imp 108 38910
imp 9451 38911
all 38912
all 38913
spec 157 5 3810
spec 38914 5 38915
spec 38906 51 38916
spec 38899 1 38917
mp 26807 38918 32776
mp 244 38919 3810
mp 38868 38893 38920
intro 38921
gen 38922
gen 38923
mp 275 38863 38924
intro 38925
+ 2803 1
= 38927 5862
imp 38928 89
all 38929
imp 38930 89
= 7282 18
imp 38932 89
all 38933
imp 38934 89
imp 38935 4491
all 38936
spec 166 5 3810
spec 38937 1 38938
spec 164 51 38939
= 169 5862
imp 38941 89
all 38942
imp 38943 89
= 38927 168
imp 38945 89
all 38946
imp 38947 89
= 2695 298
imp 38949 89
all 38950
imp 38951 89
= 2695 5
imp 38953 89
all 38954
imp 38955 89
imp 4866 38956
imp 38952 38957
= 14700 17
imp 38959 89
all 38960
imp 38961 89
imp 108 14704
imp 38962 38963
all 38964
spec 125 5862 3810
spec 38965 6 38966
spec 38958 10764 38967
= 5862 6
imp 5867 38956
spec 110 5862 3810
spec 38970 6 38971
subst 38606 6 4377 5882 38608
subst 5867 4377 6 38973 5865
mp 38969 38972 38974
mp 38948 38968 38975
= 7 5862
imp 38977 89
all 38978
imp 38979 89
imp 186 4866
imp 9460 38981
spec 12852 193 12853
spec 38982 10764 38983
mp 173 38984 3810
= 193 10764
imp 36904 186
spec 110 193 3810
spec 38987 10764 38988
subst 36907 10764 231 36906 36918
subst 36904 231 10764 38990 36920
mp 38986 38989 38991
mp 38980 38985 38992
mp 38944 38976 38993
mp 38931 38940 38994
intro 38995
gen 38996
gen 38997
mp 268 38926 38998
intro 38999
= 5851 363
imp 39001 89
all 39002
imp 39003 89
* 112 64
= 39005 69
spec 39002 64 3810
* 127 5707
= 39008 1
* 253 5
* 3331 17
= 39011 9156
refl 39010
law 39013
subst 39012 253 17 3810 39014
= 1 39011
spec 12291 5 12297
subst 39016 39010 39005 39017 39014
subst 39009 39010 69 39015 39018
mp 39006 39007 39019
intro 39020
mp 39004 3810 39021
intro 39022
gen 39023
mp 256 3810 39024
intro 39025
dne 39026
intro 39027
gen 39028
gen 39029
gen 39030
mp 265 39000 39031
intro 39032
+ 5098 1
= 39034 69
imp 39035 89
all 39036
imp 39037 89
= 231 5098
imp 39039 89
all 39040
imp 39041 89
= 39034 5
imp 39043 89
all 39044
imp 39045 89
imp 39046 244
imp 39042 39047
spec 4430 5098 4431
spec 39048 59 39049
= 51 5098
= 51 1
imp 39052 244
spec 110 51 3810
spec 39053 5098 39054
= 1 5098
refl 5098
law 39057
subst 39056 5098 51 5112 39058
mp 39051 39055 39059
mp 39042 39050 39060
= 39034 148
imp 39062 89
all 39063
imp 39064 89
imp 244 39065
imp 508 39066
= 34166 3331
imp 39068 89
all 39069
imp 39070 89
imp 108 39071
imp 374 39072
all 39073
spec 34181 5 34182
spec 39074 51 39075
spec 39067 1 39076
mp 240 39077 3810
mp 244 39078 3810
mp 39038 39061 39079
intro 39080
intro 39081
gen 39082
gen 39083
mp 252 39033 39084
intro 39085
gen 4438
mp 236 39086 39087
intro 39088
imp 117 89
= 221 220
* 112 193
= 220 39092
imp 39093 26295
imp 1801 39094
= 39092 221
imp 39096 3337
imp 4491 39097
all 39098
spec 226 5 3810
spec 39099 17 39100
spec 39095 1 39101
imp 38721 378
spec 206 17 3810
spec 39103 5 39104
mp 39090 39105 3810
mp 390 39102 39106
* 112 6
= 1 39108
refl 220
law 39110
subst 39109 220 221 3810 39111
mp 39091 39107 39112
subst 3298 5 17 39113 9714
mp 37 3810 39114
intro 39115
= 39092 220
imp 39117 26293
imp 132 39118
* 127 193
= 39120 221
imp 39121 9223
imp 4472 39122
all 39123
spec 226 17 3810
spec 39124 5 39125
spec 39119 1 39126
mp 117 39127 3810
mp 222 39128 3810
mp 37 3810 39129
intro 39130
mp 39090 39116 39131
intro 39132
dne 39133
intro 39134
gen 39135
gen 39136
gen 39137
mp 230 39089 39138
intro 39139
= 38042 0
= 127 128
= 1 6799
refl 5060
law 39144
subst 39143 5060 112 7021 39145
subst 39142 0 1 9722 39146
subst 5705 113 17 3810 39147
intro 39148
= 38603 0
= 5718 0
imp 39151 191
spec 218 64 3810
spec 39152 1 39153
+ 5707 5
= 39155 1
= 1 38730
mulS 1 5
law 39158
refl 38042
law 39160
subst 39157 38042 38603 39159 39161
subst 39156 38042 0 3810 39162
mp 39150 39154 39163
mp 191 39149 39164
intro 39165
+ 39108 38042
+ 39108 0
= 39167 39168
+ 1 38730
= 39170 4396
= 38730 0
imp 39171 39172
+ 1 9881
= 39174 13
= 9881 5
imp 39175 39176
all 39177
spec 46 38042 3810
spec 39178 0 39179
spec 39173 39108 39180
+ 11462 38730
= 39182 1
* 113 6
* 5793 168
= 39185 1
+ 11462 0
= 1 39187
add0 39108
law 39189
refl 39168
law 39191
subst 39188 39168 39108 39190 39192
= 1 11462
refl 39108
law 39195
subst 39194 39108 3603 3810 39196
subst 5825 39108 39168 39193 39197
= 39185 2678
refl 39184
law 39200
subst 39199 113 17 3810 39201
subst 39186 3603 39168 39198 39202
+ 9931 112
+ 64 39204
+ 1 39205
= 1 39185
* 5052 4377
* 9983 5015
= 39209 1
+ 1 64
+ 39211 39204
+ 37131 1
+ 5 5718
= 39213 39214
spec 22 64 10055
spec 39215 39204 39216
* 1 4377
* 112 4377
+ 39218 39219
* 5 5015
+ 39221 11469
= 39222 1
+ 39211 39219
+ 37131 11469
= 39225 39213
= 11469 1
+ 112 9931
spec 9950 9931 9951
+ 5833 148
= 11475 1
+ 112 148
= 11479 128
refl 39232
law 39234
subst 39233 148 9931 10766 39235
= 11475 10914
spec 53 112 3810
refl 39230
law 39239
subst 39237 5833 112 39238 39240
subst 39231 39232 39228 39236 39241
* 127 231
+ 11474 5851
= 39243 39244
spec 37206 51 37207
spec 39245 5 39246
subst 39227 39230 39228 39242 39247
subst 39227 39228 39204 39229 39248
refl 39224
law 39250
subst 39226 39219 39204 39249 39251
+ 1 11469
= 39222 39253
= 39221 1
+ 52 64
+ 10550 5707
= 39257 5708
refl 39256
law 39259
subst 39258 52 1 14548 39260
spec 14554 5 14556
subst 39255 39256 39211 39261 39262
refl 39220
law 39264
subst 39254 39218 39211 39263 39265
subst 39223 39224 39212 39252 39266
spec 10014 4377 10016
subst 39210 39220 39212 39267 39268
subst 39210 39212 39206 39217 39269
* 5052 6
* 9983 168
= 39272 10012
refl 39271
law 39274
subst 39273 6 4377 5882 39275
subst 39199 113 5052 10079 39201
subst 39186 39271 39208 39276 39277
subst 39186 39208 39206 39270 39278
subst 39207 39184 39206 39279 39201
+ 39204 39211
+ 11465 37131
= 39282 1
+ 64 112
+ 1 39284
+ 9931 39285
+ 5707 127
+ 5 39287
+ 10524 39288
= 39289 1
+ 9931 39284
+ 1 39291
+ 10524 39287
+ 5 39293
= 39294 8
+ 10524 5718
+ 5707 10527
= 39296 39297
spec 37311 64 37312
spec 39298 112 39299
refl 39292
law 39301
subst 39295 39291 39205 39300 39302
spec 37311 1 37312
spec 36362 39284 39304
subst 39290 39292 39206 39303 39305
+ 112 39211
+ 9931 39307
+ 127 37131
+ 10524 39309
= 39310 10527
= 39309 1
+ 112 64
+ 1 39313
+ 127 5707
+ 5 39315
= 39316 8
spec 9950 64 9951
refl 39314
law 39319
subst 39317 39313 39284 39318 39320
spec 5030 64 24074
subst 39312 39314 39285 39321 39322
refl 39308
law 39324
subst 39311 39307 39285 39323 39325
+ 11465 1
+ 10524 128
= 39327 39328
+ 2539 5
+ 39330 1
= 39331 37307
all 39332
spec 23 9931 3810
spec 39333 112 39334
spec 39329 39211 39335
subst 39283 39308 39286 39326 39336
subst 39283 39286 39206 39306 39337
+ 39204 38042
+ 11465 38730
= 39340 39327
= 38730 1
= 38730 59
subst 39343 6 4377 5882 39161
subst 39342 39218 39211 39263 39344
refl 39339
law 39346
subst 39341 38042 39211 39345 39347
= 39182 39170
= 11462 1
= 11462 5851
subst 39351 6 4377 5882 39196
subst 39350 39219 39204 39249 39352
refl 39167
law 39354
subst 39349 39108 39204 39353 39355
subst 39183 39339 39281 39348 39356
subst 39183 39281 39206 39338 39357
subst 39183 39206 39184 39280 39358
subst 39183 39184 39168 39203 39359
mp 39169 39181 39360
mp 39141 39166 39361
mp 26293 3810 39362
intro 39363
gen 39364
mp 116 3810 39365
intro 39366
dne 39367
intro 39368
intro 39369
gen 39370
gen 39371
gen 39372
mp 227 39140 39373
intro 39374
+ 5 193
= 39376 0
= 193 0
imp 39377 39378
imp 217 39379
all 39380
= 4396 0
imp 39382 1260
ind 217
mp 39383 39384 11034
= 9 0
nz 8
law 39387
= 2158 1
+ 17 6
= 1 39390
addS 5 1
law 39392
refl 39376
law 39394
subst 39391 39376 9 39393 39395
subst 39389 39376 0 3810 39396
mp 39386 39388 39397
intro 39398
dne 39399
intro 39400
intro 39401
gen 39402
mp 39381 39385 39403
gen 39404
mp 219 39375 39405
intro 39406
spec 20913 1 20914
mp 108 39408 3810
mp 187 39409 3810
mp 186 31229 39410
mp 204 39411 3810
mp 26802 31225 39412
intro 39413
dne 39414
intro 39415
intro 39416
gen 39417
gen 39418
mp 215 39407 39419
intro 39420
spec 1794 1 3810
= 26303 1
= 1 133
refl 135
law 39425
subst 39424 135 17 3810 39426
subst 3279 17 135 39427 4449
= 26303 128
+ 112 193
+ 127 6
= 1 39431
= 39431 1
+ 127 4377
= 39434 1
+ 51 5793
= 39436 231
refl 5026
law 39438
subst 39437 113 5052 10079 39439
+ 127 231
+ 51 128
= 39441 39442
spec 24067 51 24068
spec 39443 1 39444
subst 39435 5026 9981 39440 39445
= 39431 128
refl 39430
law 39448
subst 39447 193 231 36920 39449
subst 39433 5025 9981 39446 39450
subst 39432 39430 9981 39451 39449
+ 8721 5
= 39453 1
+ 8721 1
= 39455 39442
spec 5043 112 5044
spec 39456 1 39457
subst 39454 5026 9981 39440 39458
= 26303 13
refl 680
law 39461
subst 39460 298 5017 9965 39462
subst 39423 5038 9981 39459 39463
subst 39423 9981 39430 39452 39464
subst 39429 193 5 9780 39465
subst 39423 135 17 39428 39466
mp 1759 39422 39467
intro 39468
mp 1796 3810 39469
intro 39470
gen 39471
mp 196 25773 39472
intro 39473
dne 39474
mp 1762 3810 39475
intro 39476
= 112 113
subst 39478 0 1 9722 12104
subst 9204 25 5 3810 39479
mp 37 3810 39480
intro 39481
dne 39482
mp 1762 3810 39483
intro 39484
mp 192 39477 39485
intro 39486
dne 39487
mp 1762 3810 39488
intro 39489
gen 39490
mp 107 3810 39491
intro 39492
dne 39493
intro 39494
intro 39495
gen 39496
gen 39497
mp 211 39421 39498
intro 39499
imp 1345 26196
all 39501
imp 206 39502
all 39503
imp 97 89
imp 39505 25707
all 39506
ind 206
mp 97 3810 4437
intro 39509
dne 39510
intro 39511
gen 39512
mp 39507 39508 39513
spec 175 1 3810
spec 174 17 39515
spec 39103 1 3810
imp 650 9435
spec 175 17 3810
spec 39518 1 39519
mp 121 39520 3810
subst 4871 193 5 9780 39521
mp 1762 3810 39522
intro 39523
mp 287 39517 39524
mp 279 39516 39525
subst 38717 193 5 9780 39526
mp 25620 3810 39527
intro 39528
gen 39529
mp 196 25773 39530
intro 39531
dne 39532
mp 26196 3810 39533
intro 39534
spec 97 6 3810
subst 26255 0 1 9722 39536
mp 26196 3810 39537
intro 39538
mp 192 39535 39539
intro 39540
dne 39541
intro 39542
gen 39543
intro 39544
gen 39545
mp 39504 39514 39546
mp 207 39500 39547
intro 39548
imp 39378 89
= 6 193
imp 39551 89
all 39552
imp 39553 89
imp 39550 39554
imp 198 39555
all 39556
imp 1260 89
= 0 193
imp 39559 89
all 39560
imp 39561 89
imp 39558 39562
ind 198
mp 1260 3810 9132
intro 39565
dne 39566
intro 39567
mp 39563 39564 39568
= 193 193
spec 39552 1 3810
refl 193
law 39572
mp 39570 39571 39573
intro 39574
intro 39575
intro 39576
gen 39577
mp 39557 39569 39578
mp 199 39549 39579
intro 39580
spec 110 1 3810
spec 109 5 39582
subst 3298 5 1 3810 9714
mp 9719 39583 39584
mp 204 31230 39585
mp 26802 31225 39586
intro 39587
intro 39588
gen 39589
gen 39590
mp 190 39581 39591
intro 39592
nz 1
law 39594
= 39376 5868
+ 1 6
= 39597 4396
= 6 0
imp 39598 39599
+ 1 168
= 39601 13
= 168 5
imp 39602 39603
all 39604
spec 46 193 3810
spec 39605 0 39606
spec 39600 5 39607
= 39390 1
= 1 5058
refl 5868
law 39611
subst 39610 5868 5 5872 39612
subst 36880 5 5868 39613 3810
+ 17 4377
= 39615 1
+ 17 231
= 39617 36889
spec 24003 51 24004
spec 39618 1 39619
subst 39616 5041 36877 36887 39620
= 39390 25
subst 39622 193 231 36920 39395
subst 39609 10042 36877 39621 39623
subst 39609 36877 7 36899 39624
subst 39609 7 5868 39614 39625
mp 39596 39608 39626
mp 39378 39595 39627
mp 89 3810 39628
intro 39629
gen 39630
mp 179 3810 39631
intro 39632
dne 39633
intro 39634
gen 39635
mp 182 39593 39636
intro 39637
spec 9458 1 3810
= 5958 193
= 1 135
refl 25
law 39642
subst 39641 25 5 3810 39643
subst 3298 5 25 39644 9714
= 5958 1
+ 51 42
s 25
= 1 5959
= 5959 1
+ 42 51
+ 5 112
+ 39652 51
= 39653 1
+ 1 5015
spec 10043 17 10045
+ 1 2803
+ 5 2689
= 39658 8
refl 39657
law 39660
subst 39659 2803 5015 5055 39661
+ 39652 1
= 39663 24001
spec 22 17 10055
spec 39664 51 39665
subst 39654 39657 39655 39662 39666
subst 39654 39655 39647 39656 39667
s 42
= 1 39653
+ 42 0
s 39671
+ 39652 0
s 39673
= 39674 193
add0 42
law 39676
refl 39672
law 39678
subst 39675 39671 42 39677 39679
addS 42 0
law 39681
subst 39654 39672 39669 39680 39682
refl 39651
law 39684
subst 39670 39651 39669 39683 39685
= 5959 193
spec 5053 1 5054
refl 39648
law 39689
subst 39687 25 42 39688 39690
subst 39650 39669 39651 39686 39691
subst 39650 39651 39647 39668 39692
subst 39649 39648 39647 39693 39690
+ 5017 5
= 39695 1
+ 51 135
= 39697 231
refl 36889
law 39699
subst 39698 25 42 39688 39700
spec 5039 1 5045
subst 39696 36889 39647 39701 39702
= 5958 13
refl 169
law 39705
subst 39704 168 5015 5074 39706
subst 39646 36888 39647 39703 39707
subst 39646 39647 39648 39694 39708
subst 39640 25 5 39645 39709
mp 170 39639 39710
intro 39711
mp 9460 3810 39712
intro 39713
gen 39714
mp 107 3810 39715
intro 39716
dne 39717
intro 39718
gen 39719
gen 39720
mp 176 39638 39721
intro 39722
spec 130 1 3810
+ 113 5
= 39725 18
= 7282 113
= 5793 112
imp 39727 39728
= 3438 8
= 3437 5
imp 39730 39731
all 39732
spec 40 113 3810
spec 39733 17 39734
spec 39729 5 39735
+ 5793 17
= 39737 1
+ 1 39652
+ 133 5
= 1 39740
= 39740 1
+ 12336 5
= 39743 1
+ 5 5052
spec 32 112 24005
+ 17 5793
= 39747 25
refl 24001
law 39749
subst 39748 113 5052 10079 39750
+ 12336 1
= 39752 24065
spec 10532 112 10533
spec 39753 1 39754
subst 39744 24001 39745 39751 39755
subst 39744 39745 39739 39746 39756
= 39740 13
spec 9950 5 9951
refl 159
law 39760
subst 39758 135 39652 39759 39761
subst 39742 39663 39739 39757 39762
subst 39741 159 39739 39763 39761
+ 5052 5
+ 9983 17
= 39766 1
+ 1 135
+ 5 133
= 39769 8
refl 39768
law 39771
subst 39770 135 39652 39759 39772
spec 10054 5 10056
subst 39767 39768 39739 39773 39774
= 39737 42
refl 39725
law 39777
subst 39776 113 5052 10079 39778
subst 39738 39765 39739 39775 39779
subst 39738 39739 159 39764 39780
subst 39738 159 18 3810 39781
mp 39726 39736 39782
mp 114 39724 39783
intro 39784
mp 132 3810 39785
intro 39786
gen 39787
mp 162 3810 39788
intro 39789
dne 39790
intro 39791
gen 39792
gen 39793
gen 39794
mp 167 39723 39795
intro 39796
= 10844 146
imp 39798 89
all 39799
imp 39800 89
= 10856 3082
imp 39802 89
all 39803
imp 39804 89
+ 9931 5851
+ 3082 39806
= 39807 146
spec 39803 39806 3810
+ 10524 64
+ 3129 39810
= 39811 3032
= 1 6098
refl 490
law 39814
subst 39813 490 127 3810 39815
subst 9033 127 490 39816 9569
* 6098 5
+ 10524 39818
+ 3129 39819
* 6098 1
= 39820 39821
subst 9906 113 17 3810 9920
subst 3279 17 113 39823 4449
= 39820 1
+ 9931 2539
+ 9622 39826
+ 64 39827
* 490 113
* 6098 5793
= 1 39830
= 39830 1
* 8650 5052
+ 17 527
* 39834 9983
= 39835 1
+ 64 9931
+ 9622 2539
+ 39837 39838
+ 5707 10524
+ 2958 20374
+ 39840 39841
= 39842 1
+ 9931 39838
+ 64 39844
+ 10524 39841
+ 5707 39846
= 39847 5718
+ 10524 34481
+ 2958 10527
= 39849 39850
spec 37311 9622 37312
spec 39851 2539 39852
refl 39845
law 39854
subst 39848 39844 39827 39853 39855
+ 39840 1
= 39857 39297
spec 30233 9931 30234
spec 39858 39838 39859
subst 39843 39845 39828 39856 39860
* 5 5052
* 379 5052
+ 39862 39863
* 17 9983
* 527 9983
+ 39865 39866
= 39867 1
+ 39837 39863
+ 39840 39866
= 39870 39857
= 39866 1
+ 9035 3082
+ 9234 3129
= 39874 1
+ 9622 3082
+ 2958 3129
= 39877 34481
refl 39876
law 39879
subst 39878 3082 2539 29133 39880
+ 1 3129
= 39874 39882
refl 39873
law 39884
subst 39883 9035 9622 29177 39885
subst 39875 39876 39838 39881 39886
spec 15099 1 15100
spec 11501 112 39888
subst 39872 39873 39838 39887 39889
refl 39869
law 39891
subst 39871 39863 39838 39890 39892
+ 1 39866
= 39867 39894
= 39865 1
+ 59 9931
+ 69 10524
= 39898 10553
refl 39897
law 39900
subst 39899 59 64 14501 39901
spec 72 112 29767
subst 39896 39897 39837 39902 39903
refl 39864
law 39905
subst 39895 39862 39837 39904 39906
subst 39868 39869 39839 39893 39907
* 39834 1
+ 70 11499
= 39909 39910
spec 10580 379 10581
spec 39911 5052 39912
subst 39836 39864 39839 39908 39913
subst 39836 39839 39828 39861 39914
* 8650 113
* 39834 5793
= 39917 39909
refl 39916
law 39919
subst 39918 113 5052 10079 39920
* 1 5793
= 39830 39922
spec 7273 5 7274
refl 39829
law 39925
subst 39923 490 8650 39924 39926
subst 39832 39916 39833 39921 39927
subst 39832 39833 39828 39915 39928
subst 39831 39829 39828 39929 39926
+ 9622 9931
+ 64 39931
+ 2539 39932
+ 2958 10524
+ 5707 39934
+ 20374 39935
= 39936 1
+ 2539 39931
+ 64 39938
+ 20374 39934
+ 5707 39940
= 39941 5718
= 39940 1
+ 2539 9931
+ 9622 39944
+ 20374 10524
+ 2958 39946
= 39947 34481
+ 20374 1
+ 1 20374
= 39949 39950
spec 15 2539 3810
spec 39951 9931 39952
refl 39945
law 39954
subst 39948 39944 39826 39953 39955
+ 20374 34481
+ 2958 39949
= 39957 39958
+ 14865 8
+ 14865 1
+ 5 39961
= 39960 39962
all 39963
spec 34 2539 3810
spec 39964 9622 39965
spec 39959 9931 39966
subst 39943 39945 39827 39956 39967
refl 39939
law 39969
subst 39942 39938 39827 39968 39970
+ 20374 5718
+ 5707 39949
= 39972 39973
spec 39964 64 39965
spec 39974 39931 39975
subst 39937 39939 39828 39971 39976
* 490 1
+ 9931 39978
+ 2539 39979
+ 20374 39819
= 39981 39949
= 39819 1
+ 64 9622
+ 9931 39984
+ 5707 2958
+ 10524 39986
= 39987 1
+ 9931 9622
+ 64 39989
+ 10524 2958
+ 5707 39991
= 39992 5718
spec 10761 9622 10762
refl 39990
law 39995
subst 39993 39989 39931 39994 39996
spec 39298 9622 39299
subst 39988 39990 39932 39997 39998
= 39819 10527
= 39818 1
* 8650 1
* 39834 5
= 40003 1
+ 59 9035
+ 69 9234
= 40006 1
+ 64 9035
+ 5707 9234
= 40009 5718
refl 40008
law 40011
subst 40010 9035 9622 29177 40012
= 40006 29781
refl 40005
law 40015
subst 40014 59 64 14501 40016
subst 40007 40008 39984 40013 40017
spec 39911 1 39912
subst 40004 40005 39984 40018 40019
= 39818 64
refl 39978
law 40022
subst 40021 490 8650 39924 40023
subst 40001 40002 39984 40020 40024
refl 39979
law 40026
subst 40000 39978 39984 40025 40027
subst 39983 39985 39932 39999 40028
refl 39980
law 40030
subst 39982 39979 39932 40029 40031
+ 1 39819
= 39820 40033
+ 3082 39979
refl 40035
law 40036
subst 40034 3082 2539 29133 40037
subst 39825 39980 39933 40032 40038
subst 39825 39933 39828 39977 40039
subst 39825 39828 39829 39930 40040
subst 39822 113 17 39824 40041
subst 39812 490 127 39817 40042
mp 39808 39809 40043
intro 40044
mp 39805 3810 40045
intro 40046
gen 40047
mp 116 3810 40048
intro 40049
dne 40050
mp 39801 3810 40051
intro 40052
gen 40053
mp 131 3810 40054
intro 40055
dne 40056
intro 40057
intro 40058
gen 40059
gen 40060
gen 40061
gen 40062
mp 158 39797 40063
intro 40064
+ 890 1
= 40066 133
imp 40067 89
all 40068
imp 40069 89
+ 3085 1
= 40071 890
imp 40072 89
all 40073
imp 40074 89
+ 890 8
= 40076 133
spec 40073 8 3810
+ 3085 18
= 40079 5052
= 40079 6099
= 40079 1
+ 5 12360
+ 1 40083
+ 490 113
+ 6098 5793
= 1 40086
= 40086 1
+ 8650 5052
+ 39834 9983
= 40090 1
+ 1 12360
+ 5 40092
spec 32 12360 24005
+ 379 5052
+ 5 40095
+ 527 9983
+ 17 40097
= 40098 25
= 40097 1
+ 1 890
+ 5 3085
= 40102 8
spec 7273 112 7274
refl 40101
law 40105
subst 40103 890 12360 40104 40106
spec 7331 1 7332
spec 8759 112 40108
subst 40100 40101 40092 40107 40109
refl 40096
law 40111
subst 40099 40095 40092 40110 40112
+ 39834 1
+ 17 1009
= 40114 40115
spec 10532 379 10533
spec 40116 5052 40117
subst 40091 40096 40093 40113 40118
subst 40091 40093 40084 40094 40119
+ 8650 113
+ 39834 5793
= 40122 40114
refl 40121
law 40124
subst 40123 113 5052 10079 40125
= 40086 24042
refl 40085
law 40128
subst 40127 490 8650 39924 40129
subst 40088 40121 40089 40126 40130
subst 40088 40089 40084 40120 40131
subst 40087 40085 40084 40132 40129
+ 12360 13
+ 127 527
+ 40135 10517
= 40136 1
+ 1 8650
+ 112 40138
+ 5 39834
+ 127 40140
= 40141 1
+ 112 8650
+ 1 40143
+ 127 39834
+ 5 40145
= 40146 8
spec 24066 379 24069
refl 40144
law 40149
subst 40147 40143 40083 40148 40150
spec 5030 8650 24074
subst 40142 40144 40084 40151 40152
+ 379 13
+ 112 40154
+ 527 10517
+ 127 40156
= 40157 128
= 40156 1
+ 1 490
+ 5 6098
= 40161 8
refl 40160
law 40163
subst 40162 490 8650 39924 40164
spec 8759 5 40108
subst 40159 40160 40138 40165 40166
refl 40155
law 40168
subst 40158 40154 40138 40167 40169
+ 40135 1
+ 127 1009
= 40171 40172
spec 24097 379 24098
spec 40173 13 40174
subst 40137 40155 40139 40170 40175
subst 40137 40139 40084 40153 40176
+ 12360 8
+ 40135 18
= 40179 40171
refl 40178
law 40181
subst 40180 8 13 24106 40182
= 40079 23849
refl 40076
law 40185
subst 40184 890 12360 40104 40186
subst 40082 40178 40134 40183 40187
subst 40082 40134 40084 40177 40188
subst 40082 40084 40085 40133 40189
subst 40081 113 17 39824 40190
subst 40080 490 127 39817 40191
mp 40077 40078 40192
intro 40193
mp 40075 3810 40194
intro 40195
gen 40196
mp 116 3810 40197
intro 40198
dne 40199
mp 40070 3810 40200
intro 40201
gen 40202
mp 131 3810 40203
intro 40204
dne 40205
intro 40206
intro 40207
gen 40208
gen 40209
gen 40210
gen 40211
mp 145 40065 40212
intro 40213
= 5028 17
spec 9449 8 3810
+ 379 18
= 40217 1
= 40217 13
= 1 3437
subst 40220 5793 112 3810 32442
subst 8965 112 5793 40221 18382
+ 3437 5
= 1 40223
= 40223 1
+ 7257 5
= 40226 1
+ 5 8679
spec 32 127 24005
+ 17 490
= 40230 25
refl 5029
law 40232
subst 40231 128 8679 8684 40233
spec 24031 1 24032
subst 40227 5029 40228 40234 40235
subst 40227 40228 24054 40229 40236
= 40223 13
refl 7282
law 40239
subst 40238 5793 9983 24044 40240
subst 40225 10053 24054 40237 40241
subst 40224 7282 24054 40242 40240
= 40217 3246
refl 5028
law 40245
subst 40244 8 13 24106 40246
subst 40218 24077 24054 24089 40247
subst 40218 24054 7282 40243 40248
subst 40219 5793 112 40222 40249
subst 40218 113 17 39824 40250
mp 40215 40216 40251
intro 40252
mp 9451 3810 40253
intro 40254
gen 40255
mp 116 3810 40256
intro 40257
dne 40258
mp 4491 3810 40259
intro 40260
gen 40261
mp 116 3810 40262
intro 40263
dne 40264
intro 40265
intro 40266
gen 40267
gen 40268
gen 40269
mp 126 40214 40270
intro 40271
spec 106 0 3810
= 5058 1
subst 40274 5 1 3810 5872
mp 11024 40273 40275
intro 40276
intro 40277
gen 40278
gen 40279
mp 111 40272 40280
intro 40281
= 10764 193
spec 100 51 3810
= 1 6
subst 40285 193 231 36920 39573
subst 36908 231 193 40286 36906
mp 40283 40284 40287
intro 40288
gen 40289
mp 103 40282 40290
intro 40291
spec 95 1 3810
mp 3 40293 9152
intro 40294
gen 40295
mp 98 40292 40296
intro 40297
= 4396 1
spec 90 0 3810
mp 40299 40300 11030
intro 40301
gen 40302
mp 93 40298 40303
intro 40304
* 69 193
* 17 221
= 40306 40307
imp 84 40308
all 40309
* 5 17180
= 1312 40311
ind 84
* 69 0
= 40314 1
* 5 0
= 11214 70
= 1 40316
mul0 1
law 40319
refl 17180
law 40321
subst 40318 17180 0 40320 40322
refl 40316
law 40324
subst 40317 0 17180 40323 40325
= 1 11214
mul0 5
law 40328
subst 40327 40316 0 40329 40325
subst 4417 40316 40311 40326 40330
mul0 59
law 40332
subst 40315 0 40311 40331 40333
mp 40312 40313 40334
* 363 6
= 40336 1
+ 82 69
* 363 5
+ 40339 363
= 40340 1
+ 83 69
+ 37522 363
= 40343 1
+ 59 5
* 17 40345
+ 69 17
* 112 40347
= 40348 253
= 1 3603
mulS 5 1
law 40351
refl 221
law 40353
subst 40350 221 40345 40352 40354
refl 40346
law 40356
subst 40349 40345 221 40355 40357
= 1 40348
* 112 3265
+ 37522 253
= 40360 40361
spec 5854 59 5855
spec 40362 5 40363
subst 40359 40346 40342 40364 40357
subst 40344 40346 40307 40358 40365
= 40340 5840
refl 40338
law 40368
subst 40367 82 83 3810 40369
subst 40341 40342 40307 40366 40370
mulS 69 1
law 40372
subst 40337 40338 40307 40371 40373
intro 40374
gen 40375
mp 40310 40335 40376
gen 40377
gen 40378
mp 87 40305 40379
intro 40380
* 5800 5
= 40382 1
* 1 18
* 5 5800
= 40385 1
+ 9156 64
+ 9931 5707
= 40388 1
+ 70 64
+ 148 5707
= 40391 9759
spec 66 1 3810
spec 65 5 40393
refl 40390
law 40395
subst 40392 64 59 40394 40396
= 40388 5708
spec 65 17 40393
refl 40387
law 40400
subst 40398 9156 70 40399 40401
subst 40389 40390 77 40397 40402
* 5 113
+ 9931 59
= 40404 40405
spec 73 17 14555
spec 40406 5 40407
subst 40386 40387 77 40403 40408
* 5800 1
* 1 5800
= 40410 40411
spec 66 18 3810
spec 40412 1 40413
subst 40383 40384 77 40409 40414
gen 40415
gen 40416
gen 40417
mp 81 40381 40418
intro 40419
* 17 39376
+ 69 220
= 40421 40422
imp 72 40423
all 40424
* 5 4396
+ 59 40316
= 40426 40427
ind 72
* 17 5868
= 40430 1
= 69 1
+ 59 0
+ 69 0
= 40434 3265
refl 40433
law 40436
subst 40435 0 40316 40330 40437
= 1 40434
add0 59
law 40440
subst 40439 40433 59 40441 40437
subst 40432 40433 40427 40438 40442
= 40430 70
refl 40426
law 40445
subst 40444 4396 1 11030 40446
subst 40431 59 40427 40443 40447
mp 40428 40429 40448
* 112 39390
= 40450 1
* 17 9
* 112 2158
= 40453 1
+ 68 17
* 112 18
+ 40456 112
= 40457 1
+ 71 17
+ 363 148
+ 40460 112
= 40461 1
+ 70 17
+ 69 40463
+ 148 112
+ 363 40465
= 40466 3355
mulS 17 1
law 40468
subst 39109 220 40463 40469 39111
refl 40464
law 40471
subst 40467 40463 220 40470 40472
+ 40460 1
+ 363 9759
= 40474 40475
+ 9208 1
+ 3321 8
= 40477 40478
all 40479
spec 23 69 3810
spec 40480 70 40481
spec 40476 17 40482
subst 40462 40464 40422 40473 40483
= 40457 5052
refl 40455
law 40486
subst 40485 68 71 3810 40487
subst 40458 40459 40422 40484 40488
mulS 17 8
law 40490
subst 40454 40455 40422 40489 40491
= 40450 253
refl 40421
law 40494
subst 40493 39376 9 39393 40495
subst 40451 40452 40422 40492 40496
intro 40497
gen 40498
mp 40425 40449 40499
gen 40500
gen 40501
mp 75 40420 40502
intro 40503
= 221 38374
imp 65 40505
all 40506
= 17180 48
ind 65
= 40316 1
subst 40510 0 48 10660 40320
mp 40508 40509 40511
= 3603 1
= 40347 1
+ 64 5
= 1 32035
spec 62 1 3810
spec 61 5 40517
refl 38374
law 40519
subst 40516 38374 40515 40518 40520
= 40347 42
refl 40345
law 40523
subst 40522 59 64 3810 40524
subst 40514 40515 38374 40521 40525
subst 40513 40345 38374 40526 40352
intro 40527
gen 40528
mp 40507 40512 40529
gen 40530
mp 67 40504 40531
intro 40532
* 6 193
+ 221 193
= 40534 40535
imp 61 40536
all 40537
+ 17180 0
= 38492 40539
ind 61
= 38496 1
+ 40316 0
= 1 40543
add0 17180
law 40545
refl 40539
law 40547
subst 40544 40539 17180 40546 40548
subst 4417 17180 40539 40549 40323
subst 40542 0 40539 40550 38500
mp 40540 40541 40551
* 168 6
= 40553 1
+ 753 168
= 40555 1
+ 60 6
+ 69 5
+ 40558 168
= 40559 1
+ 60 5
s 40561
+ 40558 17
s 40563
= 40564 1
+ 40345 1
s 40566
+ 40347 5
s 40568
= 40569 1
+ 40345 193
+ 40347 6
= 40572 39597
refl 40571
law 40574
subst 40573 40345 221 40355 40575
= 1 40572
addS 40345 1
law 40578
subst 40577 40571 40567 40579 40575
subst 40570 40571 40535 40576 40580
= 40564 193
+ 40558 1
+ 3265 5
= 40583 40584
+ 460 1
+ 3355 5
= 40586 40587
all 40588
spec 29 59 3810
spec 40589 1 40590
spec 40585 5 40591
refl 40562
law 40593
subst 40582 40561 40566 40592 40594
subst 40565 40567 40535 40581 40595
addS 60 5
law 40597
subst 40560 40562 40535 40596 40598
= 40555 39601
subst 40600 58 60 3810 38613
subst 40556 40557 40535 40599 40601
mulS 6 1
law 40603
subst 40554 38611 40535 40602 40604
intro 40605
gen 40606
mp 40538 40552 40607
gen 40608
mp 63 40533 40609
intro 40610
* 51 193
= 40612 193
imp 56 40613
all 40614
= 24307 0
ind 56
mp 40616 40617 24370
* 51 6
= 40619 1
+ 55 51
+ 734 51
= 40622 1
+ 55 0
s 40624
+ 734 0
s 40626
= 40627 1
s 55
= 735 193
refl 40629
law 40631
subst 40630 55 1 3810 40632
= 40627 193
add0 55
law 40635
refl 40625
law 40637
subst 40634 40624 55 40636 40638
subst 40628 40629 193 40633 40639
addS 55 0
law 40641
subst 40623 40625 193 40640 40642
mulS 51 1
law 40644
subst 40620 40621 193 40643 40645
intro 40646
gen 40647
mp 40615 40618 40648
mp 57 40611 40649
intro 40650
= 10550 1
+ 17180 1
+ 40316 5
= 40654 1
= 40654 13
refl 40653
law 40657
subst 40656 17180 0 40320 40658
subst 40655 2 1 9152 40659
mulS 1 0
law 40661
subst 40652 40653 1 40660 40662
gen 40663
mp 54 40651 40664
intro 40665
* 0 193
= 40667 0
imp 49 40668
all 40669
* 0 0
= 40671 0
ind 49
mul0 0
law 40674
mp 40672 40673 40675
* 0 6
= 40677 1
+ 48 0
+ 9154 0
= 40680 1
add0 48
law 40682
subst 40681 48 0 3810 40683
mulS 0 1
law 40685
subst 40678 40679 0 40684 40686
intro 40687
gen 40688
mp 40670 40676 40689
mp 50 40666 40690
intro 40691
= 113 25
imp 40693 26293
= 128 8
imp 40695 9223
all 40696
spec 40 17 3810
spec 40697 5 40698
spec 40694 1 40699
= 135 1
= 39652 1
spec 14 5 36905
subst 40702 13 8 40703 3810
subst 40701 42 8 40704 39688
mp 36 40700 40705
intro 40706
gen 40707
gen 40708
gen 40709
mp 47 40692 40710
intro 40711
+ 17 193
= 40713 39376
imp 40714 37
imp 38 40715
all 40716
= 5868 4396
imp 40718 104
ind 38
subst 40274 4396 1 11030 3810
subst 3338 5868 1 40721 39613
intro 40722
mp 40719 40720 40723
= 39648 9
inj 25 8
law 40726
+ 112 6
= 40728 1
subst 40729 39376 9 39393 3810
= 1 40728
addS 17 1
law 40732
refl 40713
law 40734
subst 40731 40713 39648 40733 40735
subst 39650 40713 9 40730 40736
mp 40725 40727 40737
mp 36 3810 40738
intro 40739
intro 40740
gen 40741
mp 40717 40724 40742
gen 40743
gen 40744
mp 41 40712 40745
intro 40746
= 23191 1
+ 5800 5
= 40749 1
+ 10517 1
+ 10519 1
= 40752 35188
spec 10532 17 10533
spec 40753 1 40754
= 40749 13
refl 19
law 40757
subst 40756 18 10517 10593 40758
subst 40750 40751 31 40755 40759
= 1 40749
+ 5800 1
= 40762 35187
spec 7284 5 7285
spec 40763 1 40764
subst 40761 19 20 40765 40758
subst 40748 19 31 40760 40766
gen 40767
gen 40768
gen 40769
mp 35 40747 40770
intro 40771
+ 17 13
+ 135 17
= 1 40774
spec 7284 1 7285
spec 10531 5 40776
refl 26
law 40778
subst 40775 26 40773 40777 40779
= 23191 113
refl 20
law 40782
subst 40781 8 13 24106 40783
subst 40748 40773 26 40780 40784
subst 40750 20 26 40785 40765
gen 40786
gen 40787
gen 40788
mp 30 40772 40789
intro 40790
+ 18 193
+ 17 39376
= 40792 40793
imp 21 40794
all 40795
+ 8 0
+ 5 4396
= 40797 40798
ind 21
+ 18 0
= 40801 1
= 18 25
= 1 5868
refl 4396
law 40805
subst 40804 4396 1 11030 40806
subst 40803 1 4396 40807 26700
add0 8
law 40809
subst 40802 8 40798 40808 40810
mp 40799 40800 40811
+ 5800 6
= 40813 1
s 19
s 40749
= 40816 1
s 20
= 23192 1
+ 17 9
+ 112 2158
= 40821 113
refl 40820
law 40823
subst 40822 9 39376 39396 40824
= 1 40821
addS 17 8
law 40827
subst 40826 40820 40818 40828 40824
subst 40819 40820 40793 40825 40829
= 40816 193
refl 40815
law 40832
subst 40831 19 20 3810 40833
subst 40817 40818 40793 40830 40834
addS 18 1
law 40836
subst 40814 40815 40793 40835 40837
intro 40838
gen 40839
mp 40796 40812 40840
gen 40841
gen 40842
mp 24 40791 40843
intro 40844
= 39376 36872
imp 14 40846
all 40847
= 4396 2
ind 14
= 1 17562
refl 2
law 40852
subst 40851 2 1 9152 40853
subst 11024 1 2 40854 11030
mp 40849 40850 40855
s 13
= 1 36875
spec 11 1 3810
spec 10 5 40859
subst 40858 36872 40857 40860 36922
= 2158 193
refl 9
law 40863
subst 40862 8 13 3810 40864
subst 39389 40857 36872 40861 40865
subst 39609 9 36872 40866 39393
intro 40867
gen 40868
mp 40848 40856 40869
gen 40870
mp 16 40845 40871
intro 40872
+ 6 193
s 39376
= 40874 40875
imp 10 40876
all 40877
+ 193 0
= 40879 36909
ind 10
+ 6 0
= 40882 1
subst 39551 1 4396 40807 39573
add0 193
law 40885
subst 40883 193 36909 40884 40886
mp 40880 40881 40887
+ 168 6
= 40889 1
s 7
s 36878
= 40892 1
s 9
s 2158
= 40895 193
refl 40894
law 40897
subst 40896 9 39376 39396 40898
= 40892 193
refl 40891
law 40901
subst 40900 7 9 3810 40902
subst 40893 40894 40875 40899 40903
addS 6 1
law 40905
subst 40890 40891 40875 40904 40906
intro 40907
gen 40908
mp 40878 40888 40909
gen 40910
mp 12 40873 40911
intro 40912
+ 0 193
= 40914 193
imp 3 40915
all 40916
= 24385 0
ind 3
mp 40918 40919 24387
+ 0 6
= 40921 1
s 2
= 17563 193
refl 40923
law 40925
subst 40924 2 1 3810 40926
addS 0 1
law 40928
subst 40922 40923 193 40927 40929
intro 40930
gen 40931
mp 40917 40920 40932
mp 4 40913 40933"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 6
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 5
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 2 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 6 result16
    (link Peanis.Theory.pa target part16.rest 5 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 1 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n4) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n4 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n4 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n4) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n0) + n12) = n9) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n9 + n12) = n0) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n9 + n12) = n0) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n0) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n9) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n9) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n9) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n0)) + n12) = n9) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n9 + n12) = (Nat.succ n0)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n9 + n12) = (Nat.succ n0)) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ n0)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n9) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n9) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n9) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n1) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n8)) → False)) → False) → False)) → False) → (n8 = (n6 + n7)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n5) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n5 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n5 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n5) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n5) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n5) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((n1 + (Nat.succ 0)) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((n1 + (Nat.succ 0)) + n4) = (n0 + (Nat.succ 0))) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((n0 + (Nat.succ 0)) * n2) = (n3 * (n1 + (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (n0 + n1)) + n4) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n0 + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n0 + n4) = (n0 + n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (n0 + n1)) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = (n0 + n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 * n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 * n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n3)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n0) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ n0))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n4)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n4 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n4 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n4)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n3))) + n1)))))))) → (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n10)))) → ((((∃ n12 : Nat, (((Nat.succ n0) + n12) = n9)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n9 + n12) = n0)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n9 + n12) = n0) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n0)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n9)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n9) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n9) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n10 + n11))))))))))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n9) * n5))) + n10)))) → ((((∃ n12 : Nat, (((Nat.succ (Nat.succ n0)) + n12) = n9)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n9 + n12) = (Nat.succ n0))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n9 + n12) = (Nat.succ n0)) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ n0))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n9)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n9) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n9) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (n10 + n11))))))))))) → (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n1) * n3))) + n6)))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n3))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n8)))) → (n8 = (n6 + n7)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n5)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n5 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n5 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n5)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n5) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n5) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n4) = (n1 + (Nat.succ 0)))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((n1 + (Nat.succ 0)) + n4) = (n0 + (Nat.succ 0)))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n1 + (Nat.succ 0)) + n4) = (n0 + (Nat.succ 0))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + (Nat.succ 0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n1 + (Nat.succ 0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((n0 + (Nat.succ 0)) * n2) = (n3 * (n1 + (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (n0 + n1)) + n4) = n0)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (n0 + n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n4) = (n0 + n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ (n0 + n1)) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (n0 + n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = (n0 + n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 * n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 * n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n3)) * n6))) + n4))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n0)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))))))))))) :=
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
