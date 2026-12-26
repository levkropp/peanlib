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
= 3 26
imp 82 10
all 83
imp 84 10
v n13
* 1 86
s 87
= 25 88
imp 89 10
all 90
imp 91 10
v n14
* 2 88
+ 94 14
= 93 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 92 100
imp 101 10
v n11
* 1 103
s 104
= 32 105
imp 106 10
all 107
imp 108 10
v n12
* 2 105
+ 111 6
= 110 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 109 117
imp 118 10
+ 6 14
s 120
+ 121 2
s 1
* 123 103
s 124
= 122 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 120
= 110 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
imp 119 138
imp 102 139
imp 85 140
all 141
all 142
all 143
v n9
* 1 145
s 146
= 25 147
imp 148 10
all 149
imp 150 10
v n10
* 2 147
+ 153 14
= 152 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 151 159
imp 160 10
* 1 33
s 162
= 32 163
imp 164 10
all 165
imp 166 10
* 2 163
+ 168 6
= 40 169
imp 170 10
all 171
imp 172 10
imp 173 10
imp 167 174
imp 175 10
* 123 33
s 177
= 122 178
imp 179 10
all 180
imp 181 10
* 2 178
+ 183 120
= 40 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 182 189
imp 190 10
imp 176 191
imp 161 192
imp 85 193
all 194
all 195
all 196
z
s 198
+ 199 2
* 199 40
s 201
= 200 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 198
= 145 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
* 199 4
s 216
= 200 217
imp 218 10
all 219
imp 220 10
v n5
* 2 217
+ 223 198
= 222 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 221 229
imp 230 10
= 32 147
imp 232 10
all 233
imp 234 10
+ 153 6
= 152 236
imp 237 10
all 238
imp 239 10
imp 240 10
imp 235 241
imp 242 10
= 14 4
+ 2 0
= 6 245
imp 244 246
imp 244 10
= 6 2
imp 248 249
imp 250 10
imp 247 251
imp 252 10
imp 243 253
imp 102 254
imp 85 255
all 256
all 257
all 258
+ 0 2
= 260 26
imp 261 10
all 262
imp 263 10
= 25 163
imp 265 10
all 266
imp 267 10
+ 168 14
= 40 269
imp 270 10
all 271
imp 272 10
imp 273 10
imp 268 274
imp 275 10
= 260 222
imp 277 10
all 278
imp 279 10
= 2 6
imp 280 281
s 222
+ 283 2
= 284 0
imp 285 10
all 286
imp 287 10
+ 6 0
= 2 289
imp 288 290
imp 291 10
imp 282 292
imp 293 10
imp 119 294
imp 276 295
imp 264 296
all 297
all 298
all 299
imp 259 300
imp 231 301
imp 215 302
imp 197 303
imp 144 304
all 305
all 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
all 314
all 315
= 3 4
imp 317 10
all 318
imp 319 10
* 1 222
s 321
= 32 322
imp 323 10
all 324
imp 325 10
* 2 322
+ 327 6
= 26 328
imp 329 10
all 330
imp 331 10
imp 332 10
imp 326 333
imp 334 10
* 123 222
s 336
= 122 337
imp 338 10
all 339
imp 340 10
* 2 337
+ 342 120
= 26 343
imp 344 10
all 345
imp 346 10
imp 347 10
imp 341 348
imp 349 10
imp 335 350
imp 276 351
imp 320 352
all 353
all 354
all 355
* 199 14
s 357
= 200 358
imp 359 10
all 360
imp 361 10
* 2 358
+ 363 198
= 0 364
imp 365 10
all 366
imp 367 10
imp 368 10
imp 362 369
imp 370 10
= 32 14
imp 372 10
all 373
imp 374 10
* 31 222
s 376
= 200 377
imp 378 10
all 379
imp 380 10
* 2 377
+ 382 198
= 26 383
imp 384 10
all 385
imp 386 10
imp 387 10
imp 381 388
imp 389 10
imp 375 390
all 391
+ 14 2
= 393 0
imp 394 10
all 395
imp 396 10
* 24 4
s 398
= 32 399
imp 400 10
all 401
imp 402 10
* 2 399
+ 404 6
= 222 405
imp 406 10
all 407
imp 408 10
imp 409 10
imp 403 410
imp 411 10
= 2 198
imp 412 413
imp 397 414
all 415
all 416
imp 392 417
imp 371 418
imp 356 419
all 420
all 421
all 422
all 423
all 424
imp 425 10
imp 316 426
imp 427 10
imp 428 10
imp 81 429
imp 430 10
= 393 31
imp 432 10
all 433
imp 434 10
s 2
= 6 436
imp 437 10
= 393 6
imp 439 10
all 440
imp 441 10
imp 438 442
imp 435 443
imp 443 435
imp 445 10
imp 444 446
imp 447 10
all 448
all 449
imp 450 10
imp 431 451
imp 452 10
= 6 198
= 2 14
imp 454 455
= 200 14
imp 457 10
all 458
imp 459 10
* 14 2
+ 461 6
= 462 0
imp 463 10
all 464
imp 465 10
imp 466 10
imp 375 467
imp 468 10
imp 460 469
imp 470 10
imp 456 471
imp 472 10
= 3 14
imp 474 10
all 475
imp 476 10
imp 477 455
imp 473 478
all 479
all 480
all 481
imp 454 281
= 462 14
imp 484 10
all 485
imp 486 10
imp 487 10
imp 375 488
imp 489 10
imp 460 490
imp 491 10
imp 483 492
imp 493 10
imp 460 413
imp 494 495
all 496
all 497
+ 14 6
= 2 499
imp 454 500
+ 0 14
= 462 502
imp 503 10
all 504
imp 505 10
imp 506 10
imp 375 507
imp 508 10
imp 460 509
imp 510 10
imp 501 511
imp 512 10
imp 513 478
all 514
all 515
all 516
imp 517 10
imp 498 518
imp 519 10
imp 520 10
imp 482 521
imp 522 10
imp 523 10
imp 453 524
imp 525 10"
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
= 25 6
imp 717 89
all 718
imp 719 89
imp 195 108
imp 720 721
imp 721 720
imp 723 89
imp 722 724
imp 725 89
all 726
all 727
= 665 364
imp 729 89
all 730
imp 731 89
* 127 112
+ 733 17
= 734 364
imp 735 89
imp 732 736
imp 737 89
= 7 364
imp 739 89
all 740
imp 741 89
* 127 5
+ 743 1
= 744 364
imp 745 89
imp 742 746
imp 747 89
= 112 5
= 17 1
imp 750 89
imp 749 751
imp 752 89
imp 748 753
imp 738 754
all 755
all 756
all 757
all 758
all 759
all 760
= 17 0
= 5 112
imp 762 763
= 169 112
imp 765 89
all 766
imp 767 89
+ 238 17
= 769 127
imp 770 89
all 771
imp 772 89
imp 773 89
imp 768 774
imp 775 89
imp 493 776
imp 777 89
imp 764 778
imp 779 89
= 1 112
imp 762 781
+ 238 5
= 783 127
imp 784 89
all 785
imp 786 89
imp 787 89
imp 423 788
imp 789 89
imp 493 790
imp 791 89
imp 782 792
imp 793 89
imp 794 104
imp 780 795
all 796
all 797
all 798
all 799
= 5 0
= 1 17
imp 801 802
+ 70 5
= 804 112
imp 805 89
all 806
imp 807 89
imp 808 89
imp 379 809
imp 810 89
imp 225 811
imp 812 89
imp 803 813
imp 814 89
= 665 17
imp 816 89
all 817
imp 818 89
imp 819 802
imp 815 820
all 821
all 822
all 823
= 1 5
imp 801 825
= 804 17
imp 827 89
all 828
imp 829 89
imp 830 89
imp 379 831
imp 832 89
imp 225 833
imp 834 89
imp 826 835
imp 836 89
imp 225 191
imp 837 838
all 839
all 840
= 1 18
imp 801 842
+ 112 17
= 804 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 379 849
imp 850 89
imp 225 851
imp 852 89
imp 843 853
imp 854 89
imp 855 820
all 856
all 857
all 858
imp 859 89
imp 841 860
imp 861 89
imp 862 89
imp 824 863
imp 864 89
= 665 512
imp 866 89
all 867
imp 868 89
v n13
* 283 870
s 871
= 169 872
imp 873 89
all 874
imp 875 89
v n14
* 1 872
+ 878 17
= 877 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 876 884
imp 885 89
v n11
* 283 887
s 888
= 7 889
imp 890 89
all 891
imp 892 89
v n12
* 1 889
+ 895 5
= 894 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 893 901
imp 902 89
+ 5 17
s 904
+ 905 1
s 283
* 907 887
s 908
= 906 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 904
= 894 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 903 922
imp 886 923
imp 869 924
all 925
all 926
all 927
v n9
* 283 929
s 930
= 169 931
imp 932 89
all 933
imp 934 89
v n10
* 1 931
+ 937 17
= 936 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 935 943
imp 944 89
* 283 519
s 946
= 7 947
imp 948 89
all 949
imp 950 89
* 1 947
+ 952 5
= 690 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 951 958
imp 959 89
* 907 519
s 961
= 906 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 904
= 690 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 960 975
imp 945 976
imp 869 977
all 978
all 979
all 980
* 51 690
s 982
= 216 983
imp 984 89
all 985
imp 986 89
* 1 983
+ 988 0
= 929 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 987 994
imp 995 89
* 51 127
s 997
= 216 998
imp 999 89
all 1000
imp 1001 89
* 1 998
+ 1003 0
= 364 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1002 1009
imp 1010 89
= 7 931
imp 1012 89
all 1013
imp 1014 89
+ 937 5
= 936 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1015 1021
imp 1022 89
= 17 127
+ 1 112
= 5 1025
imp 1024 1026
imp 1024 89
imp 1028 104
imp 1029 89
imp 1027 1030
imp 1031 89
imp 1023 1032
imp 886 1033
imp 869 1034
all 1035
all 1036
all 1037
= 113 512
imp 1039 89
all 1040
imp 1041 89
= 169 947
imp 1043 89
all 1044
imp 1045 89
+ 952 17
= 690 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1046 1052
imp 1053 89
= 113 364
imp 1055 89
all 1056
imp 1057 89
imp 1058 825
+ 563 1
= 1060 112
imp 1061 89
all 1062
imp 1063 89
+ 5 112
= 1 1065
imp 1064 1066
imp 1067 89
imp 1059 1068
imp 1069 89
imp 903 1070
imp 1054 1071
imp 1042 1072
all 1073
all 1074
all 1075
imp 1038 1076
imp 1011 1077
imp 996 1078
imp 981 1079
imp 928 1080
all 1081
all 1082
all 1083
all 1084
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
all 1091
= 665 127
imp 1093 89
all 1094
imp 1095 89
= 7 384
imp 1097 89
all 1098
imp 1099 89
* 1 384
+ 1101 5
= 512 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1100 1107
imp 1108 89
* 907 364
s 1110
= 906 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 904
= 512 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
imp 1109 1124
imp 1054 1125
imp 1096 1126
all 1127
all 1128
all 1129
* 51 17
s 1131
= 216 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 0
= 112 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
* 6 364
s 1146
= 216 1147
imp 1148 89
all 1149
imp 1150 89
* 1 1147
+ 1152 0
= 512 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1151 1158
imp 1159 89
imp 379 1160
all 1161
= 364 643
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 641 1167
imp 1168 89
imp 1169 191
imp 375 1170
all 1171
all 1172
imp 1162 1173
imp 1145 1174
imp 1130 1175
all 1176
all 1177
all 1178
all 1179
all 1180
imp 1181 89
imp 1092 1182
imp 1183 89
imp 1184 89
imp 716 1185
imp 1186 89
imp 728 89
imp 1187 1188
imp 1189 89
hyp
mp 716 1191 1191
= 169 962
imp 1193 89
all 1194
imp 1195 89
+ 967 17
= 690 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1196 1202
imp 1203 89
= 7 909
imp 1205 89
all 1206
imp 1207 89
+ 914 5
= 894 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1208 1214
imp 1215 89
imp 732 825
= 1060 283
imp 1218 89
all 1219
imp 1220 89
imp 1221 1066
imp 1222 89
imp 1217 1223
imp 1224 89
imp 1216 1225
imp 1204 1226
imp 869 1227
all 1228
all 1229
imp 1075 1230
all 1231
= 2 364
imp 1233 89
all 1234
imp 1235 89
* 51 512
s 1237
= 169 1238
imp 1239 89
all 1240
imp 1241 89
* 1 1238
+ 1243 17
= 519 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1242 1249
imp 1250 89
* 51 936
s 1252
= 7 1253
imp 1254 89
all 1255
imp 1256 89
* 1 1253
+ 1258 5
= 887 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1257 1264
imp 1265 89
= 2 127
imp 1267 89
all 1268
imp 1269 89
imp 1270 825
= 562 0
imp 1272 89
all 1273
imp 1274 89
= 1 904
imp 1275 1276
imp 1277 89
imp 1271 1278
imp 1279 89
imp 1266 1280
imp 1251 1281
imp 1236 1282
all 1283
all 1284
ind 1075
refl 5
law 1287
subst 802 5 0 1191 1288
subst 104 0 5 1289 1191
intro 1290
mp 1271 1191 1291
= 562 127
imp 1293 89
all 1294
imp 1295 89
spec 181 112 1191
= 1060 0
imp 1298 89
all 1299
imp 1300 89
= 1060 5
imp 1302 89
all 1303
imp 1304 89
imp 97 1305
imp 1301 1306
s 512
+ 1308 1
= 1309 17
imp 1310 89
all 1311
imp 1312 89
= 1309 5
imp 1314 89
all 1315
imp 1316 89
imp 108 1317
imp 1313 1318
all 1319
spec 125 283 1191
spec 1320 0 1321
spec 1307 112 1322
mp 1275 1323 1191
spec 97 112 1191
mp 1270 1324 1325
mp 1296 1297 1326
intro 1327
dne 1328
intro 1329
mp 1277 1292 1330
intro 1331
intro 1332
= 216 1253
imp 1334 89
all 1335
imp 1336 89
+ 1258 0
= 887 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
* 51 887
s 1346
= 169 1347
imp 1348 89
all 1349
imp 1350 89
* 1 1347
+ 1352 17
= 894 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1351 1358
imp 1359 89
= 7 1347
imp 1361 89
all 1362
imp 1363 89
+ 1352 5
= 894 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1364 1370
imp 1371 89
imp 1372 104
imp 1360 1373
* 51 894
s 1375
= 169 1376
imp 1377 89
all 1378
imp 1379 89
* 1 1376
+ 1381 17
= 870 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1380 1387
imp 1388 89
= 7 1376
imp 1390 89
all 1391
imp 1392 89
+ 1381 5
= 870 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1393 1399
imp 1400 89
imp 1401 104
imp 1389 1402
all 1403
= 7 872
imp 1405 89
all 1406
imp 1407 89
+ 878 5
= 877 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1408 1414
imp 1415 89
imp 1416 104
imp 886 1417
all 1418
all 1419
v n15
= 1421 462
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 460 1426
imp 1427 89
= 1421 617
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 616 1433
imp 1434 89
imp 1435 104
imp 1428 1436
all 1437
all 1438
all 1439
spec 630 936 1191
spec 1440 929 1441
spec 1420 0 1442
spec 1404 1 1443
spec 1374 0 1444
mp 1266 1445 1191
mp 1345 1446 1191
mp 191 1333 1447
intro 1448
= 216 1238
imp 1450 89
all 1451
imp 1452 89
+ 1243 0
= 519 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1453 1459
imp 1460 89
* 51 519
s 1462
= 665 1463
imp 1464 89
all 1465
imp 1466 89
* 1 1463
+ 1468 112
= 690 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1467 1474
imp 1475 89
= 7 1463
imp 1477 89
all 1478
imp 1479 89
+ 1468 5
= 690 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1480 1486
imp 1487 89
imp 1488 750
imp 1476 1489
= 169 983
imp 1491 89
all 1492
imp 1493 89
+ 988 17
= 929 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1494 1500
imp 1501 89
= 7 983
imp 1503 89
all 1504
imp 1505 89
+ 988 5
= 929 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1506 1512
imp 1513 89
imp 1514 104
imp 1502 1515
all 1516
imp 1023 104
imp 945 1518
all 1519
all 1520
= 887 462
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 460 1526
imp 1527 89
= 887 617
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 616 1533
imp 1534 89
imp 1535 104
imp 1528 1536
all 1537
all 1538
all 1539
spec 630 512 1191
spec 1540 364 1541
spec 1521 0 1542
spec 1517 5 1543
spec 1490 0 1544
mp 1251 1545 1191
mp 1461 1546 1191
mp 801 1449 1547
intro 1548
intro 1549
intro 1550
gen 1551
gen 1552
mp 1285 1286 1553
* 561 877
s 1555
= 7 1556
imp 1557 89
all 1558
imp 1559 89
* 1 1556
+ 1561 5
= 1421 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1560 1567
imp 1568 89
imp 1569 89
all 1570
* 168 1421
s 1572
= 7 1573
imp 1574 89
all 1575
imp 1576 89
v n16
* 1 1573
+ 1579 5
= 1578 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1577 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
v n17
= 1591 318
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 307 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
all 1601
spec 335 870 1191
spec 1602 894 1603
spec 1590 17 1604
= 562 512
imp 1606 89
all 1607
imp 1608 89
= 5 17
imp 1609 1610
= 1309 561
imp 1612 89
all 1613
imp 1614 89
+ 17 127
= 5 1616
imp 1615 1617
imp 1618 89
imp 1611 1619
imp 1620 89
* 563 887
s 1622
= 7 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 5
= 894 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
all 1637
* 168 894
s 1639
= 7 1640
imp 1641 89
all 1642
imp 1643 89
* 1 1640
+ 1645 5
= 870 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1644 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
= 877 318
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 307 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
all 1666
spec 335 936 1191
spec 1667 929 1668
spec 1656 112 1669
= 1060 519
imp 1671 89
all 1672
imp 1673 89
= 17 112
imp 1674 1675
s 519
+ 1677 1
= 1678 563
imp 1679 89
all 1680
imp 1681 89
+ 112 364
= 17 1683
imp 1682 1684
imp 1685 89
imp 1676 1686
imp 1687 89
* 1308 877
s 1689
= 7 1690
imp 1691 89
all 1692
imp 1693 89
* 1 1690
+ 1695 5
= 1421 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1694 1701
imp 1702 89
imp 1703 89
all 1704
spec 1590 127 1604
= 1309 690
imp 1707 89
all 1708
imp 1709 89
= 112 127
imp 1710 1711
s 690
+ 1713 1
= 1714 1308
imp 1715 89
all 1716
imp 1717 89
+ 127 512
= 112 1719
imp 1718 1720
imp 1721 89
imp 1712 1722
imp 1723 89
* 1677 887
s 1725
= 7 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 5
= 894 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
imp 1739 89
all 1740
spec 1656 364 1669
= 1678 929
imp 1743 89
all 1744
imp 1745 89
= 127 364
imp 1746 1747
s 929
+ 1749 1
= 1750 1677
imp 1751 89
all 1752
imp 1753 89
+ 364 519
= 127 1755
imp 1754 1756
imp 1757 89
imp 1748 1758
imp 1759 89
+ 519 1
= 1761 929
imp 1762 89
all 1763
imp 1764 89
imp 1765 104
= 1750 519
imp 1767 89
all 1768
imp 1769 89
+ 1 519
= 5 1771
imp 1770 1772
imp 1773 89
imp 1766 1774
imp 1775 89
= 512 690
+ 17 519
= 112 1778
imp 1777 1779
imp 1777 89
= 112 17
imp 1781 1782
imp 1783 89
imp 1780 1784
imp 1785 89
= 364 42
= 127 1065
= 1 512
= 1 364
refl 127
law 1791
subst 1790 127 1065 1191 1792
= 1616 1
refl 364
law 1795
subst 1789 364 42 1191 1796
+ 1 127
= 1798 1065
subst 802 5 1 1191 1288
= 8 1065
= 1 127
refl 112
law 1803
subst 1802 112 17 1191 1804
refl 42
law 1806
subst 1801 17 112 1805 1807
subst 1799 1 5 1800 1808
subst 1794 42 364 1797 1809
subst 1789 1065 127 1793 1810
intro 1811
= 1714 5
imp 1813 89
all 1814
imp 1815 89
= 519 1
imp 1817 89
imp 1816 1818
spec 189 512 1191
spec 1819 690 1820
mp 1746 1821 1191
mp 1781 1191 1822
mp 1782 1812 1823
intro 1824
= 1761 1677
imp 1826 89
all 1827
imp 1828 89
+ 690 1
= 1830 1713
imp 1831 89
all 1832
imp 1833 89
= 1830 5
imp 1835 89
all 1836
imp 1837 89
imp 1816 1838
imp 1834 1839
+ 929 1
= 1841 17
imp 1842 89
all 1843
imp 1844 89
= 1841 5
imp 1846 89
all 1847
imp 1848 89
imp 108 1849
imp 1845 1850
all 1851
spec 125 512 1191
spec 1852 1308 1853
spec 1840 690 1854
spec 102 512 1191
mp 1829 1855 1856
mp 1746 1857 1191
mp 1765 1191 1858
mp 104 1825 1859
intro 1860
mp 1748 1191 1861
+ 512 690
= 1 1863
+ 1 690
= 1616 1865
+ 1065 690
= 1798 1867
subst 802 5 1771 1191 1288
+ 5 690
+ 1870 1
= 1871 1867
+ 1870 112
= 1873 1
+ 1 1778
+ 42 519
= 1 1867
+ 1065 1
+ 5 113
= 1878 1879
spec 23 1 1191
spec 22 17 1881
spec 1880 519 1882
refl 1876
law 1884
subst 1877 1876 1875 1883 1885
+ 519 17
+ 1 1887
+ 690 112
+ 5 1889
= 1890 8
= 1830 1865
spec 15 519 1191
spec 1892 17 1893
refl 1888
law 1895
subst 1891 1887 1778 1894 1896
+ 5 1830
= 1871 1898
spec 22 519 1881
spec 1899 17 1900
subst 1874 1888 1875 1897 1901
subst 1874 1875 1876 1886 1902
subst 1872 17 112 1805 1903
subst 1868 1771 5 1869 1904
subst 1866 42 364 1797 1905
subst 1864 1065 127 1793 1906
intro 1907
mp 1781 1191 1191
mp 1782 1908 1909
intro 1910
= 690 512
imp 1912 89
= 1841 519
imp 1914 89
all 1915
imp 1916 89
+ 936 1
= 1918 5
imp 1919 89
all 1920
imp 1921 89
= 929 1
imp 1923 89
s 936
+ 1925 1
= 1926 5
imp 1927 89
all 1928
imp 1929 89
imp 1924 1930
imp 1922 1931
spec 210 690 1191
spec 1932 512 1933
= 1926 6
imp 1935 89
all 1936
imp 1937 89
imp 1938 1922
spec 252 690 1191
spec 1939 512 1940
mp 1754 1941 1191
mp 1917 1934 1942
= 1 929
refl 690
law 1945
subst 1944 690 512 1191 1946
mp 1777 1191 1947
intro 1948
mp 1913 1943 1949
mp 1770 1191 1950
mp 1772 1911 1951
mp 1756 1191 1952
intro 1953
= 8 1867
subst 1802 112 1778 1191 1804
subst 1955 1778 112 1956 1886
subst 1868 1 5 1800 1957
subst 1866 42 364 1797 1958
subst 1864 1065 127 1793 1959
intro 1960
mp 1777 1191 1191
mp 1779 1961 1962
intro 1963
imp 1817 1838
spec 110 512 1191
spec 1965 690 1966
mp 1777 1967 1191
mp 1765 1191 1968
mp 104 1964 1969
mp 1756 1191 1970
intro 1971
mp 1781 1954 1972
intro 1973
dne 1974
intro 1975
mp 1757 1862 1976
intro 1977
intro 1978
s 1616
+ 1980 1
s 1677
* 1982 1421
s 1983
= 1981 1984
imp 1985 89
all 1986
imp 1987 89
* 1 1984
+ 1989 1616
= 1578 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1988 1995
imp 1996 89
= 1060 1984
imp 1998 89
all 1999
imp 2000 89
+ 1989 364
= 1578 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
s 1713
* 2010 1578
s 2011
= 1309 2012
imp 2013 89
all 2014
imp 2015 89
* 1 2012
+ 2017 512
= 1591 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2016 2023
imp 2024 89
= 7 2012
imp 2026 89
all 2027
imp 2028 89
+ 2017 5
= 1591 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2029 2035
imp 2036 89
= 364 1
imp 2037 2038
imp 2025 2039
s 1749
* 2041 1591
s 2042
= 169 2043
imp 2044 89
all 2045
imp 2046 89
v n18
* 1 2043
+ 2049 17
= 2048 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2047 2055
imp 2056 89
= 7 2043
imp 2058 89
all 2059
imp 2060 89
+ 2049 5
= 2048 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 2069 104
imp 2057 2070
all 2071
* 283 2048
s 2073
= 169 2074
imp 2075 89
all 2076
imp 2077 89
v n19
* 1 2074
+ 2080 17
= 2079 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2078 2086
imp 2087 89
= 7 2074
imp 2089 89
all 2090
imp 2091 89
+ 2080 5
= 2079 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
imp 2100 104
imp 2088 2101
all 2102
all 2103
v n20
= 2105 462
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 460 2110
imp 2111 89
= 2105 617
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 616 2117
imp 2118 89
imp 2119 104
imp 2112 2120
all 2121
all 2122
all 2123
spec 630 1421 1191
spec 2124 877 2125
spec 2104 1308 2126
spec 2072 127 2127
spec 2040 1065 2128
mp 2009 2129 1191
* 1677 1421
s 2131
= 169 2132
imp 2133 89
all 2134
imp 2135 89
* 1 2132
+ 2137 17
= 1578 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 2136 2143
imp 2144 89
* 1677 1591
s 2146
= 562 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 127
= 2048 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
= 1678 936
imp 2161 89
all 2162
imp 2163 89
= 1714 887
imp 2165 89
all 2166
imp 2167 89
* 1713 2048
s 2169
= 1060 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 364
= 2079 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
* 1713 1578
s 2184
= 7 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 5
= 1591 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
+ 5 364
s 2199
+ 2200 1
= 2201 2012
imp 2202 89
all 2203
imp 2204 89
+ 2017 2199
= 1591 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
imp 2198 2213
imp 2183 2214
imp 2168 2215
= 1750 894
imp 2217 89
all 2218
imp 2219 89
* 1749 2079
s 2221
= 169 2222
imp 2223 89
all 2224
imp 2225 89
* 1 2222
+ 2227 17
= 2105 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2226 2233
imp 2234 89
* 1749 1591
s 2236
= 7 2237
imp 2238 89
all 2239
imp 2240 89
* 1 2237
+ 2242 5
= 2048 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
= 906 2043
imp 2251 89
all 2252
imp 2253 89
+ 2049 904
= 2048 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2254 2260
imp 2261 89
imp 2250 2262
imp 2235 2263
imp 2220 2264
all 2265
= 665 870
imp 2267 89
all 2268
imp 2269 89
* 283 2105
s 2271
= 169 2272
imp 2273 89
all 2274
imp 2275 89
v n21
* 1 2272
+ 2278 17
= 2277 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2276 2284
imp 2285 89
* 907 2048
s 2287
= 906 2288
imp 2289 89
all 2290
imp 2291 89
* 1 2288
+ 2293 904
= 2079 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2292 2299
imp 2300 89
imp 2100 2301
imp 2286 2302
imp 2270 2303
all 2304
all 2305
spec 2306 512 1191
spec 2266 112 2307
spec 2216 5 2308
mp 2164 2309 1191
mp 2160 2310 1191
mp 2145 2311 1191
mp 1997 2130 2312
mp 1788 1979 2313
intro 2314
s 1065
+ 2316 1
* 1982 887
s 2318
= 2317 2319
imp 2320 89
all 2321
imp 2322 89
* 1 2319
+ 2324 1065
= 894 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2323 2330
imp 2331 89
= 1309 2319
imp 2333 89
all 2334
imp 2335 89
+ 2324 512
= 894 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2336 2342
imp 2343 89
* 2010 894
s 2345
= 1678 2346
imp 2347 89
all 2348
imp 2349 89
* 1 2346
+ 2351 519
= 870 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2350 2357
imp 2358 89
= 7 2346
imp 2360 89
all 2361
imp 2362 89
+ 2351 5
= 870 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2363 2369
imp 2370 89
= 512 1
imp 2371 2372
imp 2359 2373
* 2041 870
s 2375
= 169 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 17
= 877 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
= 7 2376
imp 2390 89
all 2391
imp 2392 89
+ 2381 5
= 877 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 2401 104
imp 2389 2402
all 2403
* 283 877
s 2405
= 169 2406
imp 2407 89
all 2408
imp 2409 89
* 1 2406
+ 2411 17
= 1421 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2410 2417
imp 2418 89
= 7 2406
imp 2420 89
all 2421
imp 2422 89
+ 2411 5
= 1421 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 2431 104
imp 2419 2432
all 2433
all 2434
= 1578 462
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 460 2440
imp 2441 89
= 1578 617
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 616 2447
imp 2448 89
imp 2449 104
imp 2442 2450
all 2451
all 2452
all 2453
spec 630 887 1191
spec 2454 936 2455
spec 2435 1308 2456
spec 2404 364 2457
spec 2374 42 2458
mp 2344 2459 1191
* 1677 870
s 2461
= 665 2462
imp 2463 89
all 2464
imp 2465 89
* 1 2462
+ 2467 112
= 877 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2466 2473
imp 2474 89
* 1713 877
s 2476
= 562 2477
imp 2478 89
all 2479
imp 2480 89
* 1 2477
+ 2482 127
= 1421 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2481 2488
imp 2489 89
* 1713 894
s 2491
= 7 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 5
= 870 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
+ 5 127
s 2506
+ 2507 1
= 2508 2346
imp 2509 89
all 2510
imp 2511 89
+ 2351 2506
= 870 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2512 2518
imp 2519 89
imp 2505 2520
imp 2490 2521
imp 2168 2522
* 1749 1421
s 2524
= 169 2525
imp 2526 89
all 2527
imp 2528 89
* 1 2525
+ 2530 17
= 1578 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
* 1749 870
s 2539
= 7 2540
imp 2541 89
all 2542
imp 2543 89
* 1 2540
+ 2545 5
= 877 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2544 2551
imp 2552 89
= 906 2376
imp 2554 89
all 2555
imp 2556 89
+ 2381 904
= 877 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2557 2563
imp 2564 89
imp 2553 2565
imp 2538 2566
imp 2220 2567
all 2568
* 283 1578
s 2570
= 169 2571
imp 2572 89
all 2573
imp 2574 89
* 1 2571
+ 2576 17
= 1591 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2575 2582
imp 2583 89
* 907 877
s 2585
= 906 2586
imp 2587 89
all 2588
imp 2589 89
* 1 2586
+ 2591 904
= 1421 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2590 2597
imp 2598 89
imp 2431 2599
imp 2584 2600
imp 2270 2601
all 2602
all 2603
spec 2604 512 1191
spec 2569 17 2605
spec 2523 1 2606
mp 2164 2607 1191
mp 2475 2608 1191
mp 1739 2609 1191
mp 2332 2460 2610
mp 1787 2315 2611
intro 2612
mp 1783 1191 1191
intro 2614
intro 2615
mp 1785 1191 2616
intro 2617
dne 2618
mp 1783 2613 2619
intro 2620
mp 1780 1191 1191
intro 2622
intro 2623
mp 1785 1191 2624
intro 2625
dne 2626
mp 1780 2621 2627
intro 2628
= 7 2477
imp 2630 89
all 2631
imp 2632 89
+ 2482 5
= 1421 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
= 519 929
= 127 1865
imp 2642 2643
imp 2642 89
= 127 1
imp 2645 2646
imp 2647 89
imp 2644 2648
imp 2649 89
imp 2641 2650
imp 2183 2651
imp 2168 2652
= 7 2525
imp 2654 89
all 2655
imp 2656 89
+ 2530 5
= 1578 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2657 2663
imp 2664 89
= 690 936
+ 1 929
= 5 2667
imp 2666 2668
imp 2666 89
imp 2670 104
imp 2671 89
imp 2669 2672
imp 2673 89
imp 2665 2674
imp 2235 2675
imp 2220 2676
all 2677
= 7 2571
imp 2679 89
all 2680
imp 2681 89
+ 2576 5
= 1591 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2682 2688
imp 2689 89
= 17 887
+ 1 936
= 5 2692
imp 2691 2693
imp 2691 89
imp 2695 104
imp 2696 89
imp 2694 2697
imp 2698 89
imp 2690 2699
imp 2286 2700
imp 2270 2701
all 2702
all 2703
spec 2704 512 1191
spec 2678 112 2705
spec 2653 17 2706
mp 2164 2707 1191
mp 2160 2708 1191
mp 2475 2709 1191
mp 1786 2629 2710
intro 2711
mp 1773 1191 1191
intro 2713
intro 2714
mp 1775 1191 2715
intro 2716
dne 2717
mp 1773 2712 2718
intro 2719
mp 1766 1191 1191
intro 2721
intro 2722
mp 1775 1191 2723
intro 2724
dne 2725
mp 1766 2720 2726
intro 2727
= 1761 936
imp 2729 89
all 2730
imp 2731 89
= 1830 887
imp 2733 89
all 2734
imp 2735 89
= 169 2492
imp 2737 89
all 2738
imp 2739 89
+ 2497 17
= 870 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2740 2746
imp 2747 89
= 1830 936
imp 2749 89
all 2750
imp 2751 89
imp 2752 825
= 1926 690
imp 2754 89
all 2755
imp 2756 89
= 1 1870
imp 2757 2758
imp 2759 89
imp 2753 2760
imp 2761 89
imp 2198 2762
imp 2748 2763
imp 2736 2764
= 1841 894
imp 2766 89
all 2767
imp 2768 89
= 169 2540
imp 2770 89
all 2771
imp 2772 89
+ 2545 17
= 877 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
= 1841 887
imp 2782 89
all 2783
imp 2784 89
imp 2785 825
s 887
+ 2787 1
= 2788 929
imp 2789 89
all 2790
imp 2791 89
+ 5 929
= 1 2793
imp 2792 2794
imp 2795 89
imp 2786 2796
imp 2797 89
imp 2250 2798
imp 2781 2799
imp 2769 2800
all 2801
spec 2802 1 1191
spec 2765 5 2803
spec 1840 929 1854
mp 1829 2805 1856
mp 2164 2806 1191
mp 2732 2804 2807
mp 1739 2808 1191
mp 2145 2809 1191
mp 1776 2728 2810
mp 1760 1191 2811
intro 2812
gen 2813
mp 1741 1742 2814
intro 2815
dne 2816
mp 1724 1191 2817
intro 2818
gen 2819
mp 1705 1706 2820
intro 2821
dne 2822
mp 1688 1191 2823
intro 2824
gen 2825
mp 1638 1670 2826
intro 2827
dne 2828
mp 1621 1191 2829
intro 2830
gen 2831
mp 1571 1605 2832
intro 2833
dne 2834
intro 2835
intro 2836
intro 2837
gen 2838
gen 2839
intro 2840
gen 2841
mp 1232 1554 2842
intro 2843
intro 2844
intro 2845
intro 2846
intro 2847
gen 2848
gen 2849
gen 2850
gen 2851
gen 2852
gen 2853
gen 2854
gen 2855
gen 2856
gen 2857
gen 2858
mp 1092 1191 2859
s 168
* 2861 127
s 2862
= 7 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 5
= 364 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
imp 2876 191
imp 768 2877
all 2878
imp 1172 2879
all 2880
= 2 17
imp 2882 89
all 2883
imp 2884 89
* 51 112
s 2886
= 7 2887
imp 2888 89
all 2889
imp 2890 89
* 1 2887
+ 2892 5
= 127 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2891 2898
imp 2899 89
imp 2900 191
imp 2885 2901
all 2902
ind 1172
= 216 2887
imp 2905 89
all 2906
imp 2907 89
+ 2892 0
= 127 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2908 2914
imp 2915 89
= 169 998
imp 2917 89
all 2918
imp 2919 89
+ 1003 17
= 364 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2920 2926
imp 2927 89
= 7 998
imp 2929 89
all 2930
imp 2931 89
+ 1003 5
= 364 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2932 2938
imp 2939 89
imp 2940 104
imp 2928 2941
* 51 364
s 2943
= 169 2944
imp 2945 89
all 2946
imp 2947 89
* 1 2944
+ 2949 17
= 512 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2948 2955
imp 2956 89
= 7 2944
imp 2958 89
all 2959
imp 2960 89
+ 2949 5
= 512 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
imp 2969 104
imp 2957 2970
all 2971
* 283 512
s 2973
= 169 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 17
= 519 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
= 7 2974
imp 2988 89
all 2989
imp 2990 89
+ 2979 5
= 519 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
imp 2999 104
imp 2987 3000
all 3001
all 3002
= 690 462
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 460 3008
imp 3009 89
= 690 617
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 616 3015
imp 3016 89
imp 3017 104
imp 3010 3018
all 3019
all 3020
all 3021
spec 630 112 1191
spec 3022 17 3023
spec 3003 0 3024
spec 2972 1 3025
spec 2942 0 3026
mp 2900 3027 1191
mp 2916 3028 1191
intro 3029
intro 3030
gen 3031
mp 2903 2904 3032
imp 1109 89
all 3034
imp 528 89
all 3036
imp 3037 89
= 690 318
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 307 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
all 3048
spec 335 127 1191
spec 3049 112 3050
spec 3038 5 3051
+ 1 0
= 5 3053
subst 802 5 3053 1191 1288
= 3053 0
refl 1
law 3057
subst 825 1 0 1191 3058
add0 0
law 3060
subst 3056 0 1 3059 3061
subst 191 3053 5 3055 3062
intro 3063
+ 5 0
s 3065
+ 3066 1
= 3067 1111
imp 3068 89
all 3069
imp 3070 89
+ 1116 3065
= 512 3072
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 3071 3077
imp 3078 89
= 169 1111
imp 3080 89
all 3081
imp 3082 89
+ 1116 17
= 512 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
s 561
* 3092 512
s 3093
= 665 3094
imp 3095 89
all 3096
imp 3097 89
* 1 3094
+ 3099 112
= 519 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3098 3105
imp 3106 89
= 7 3094
imp 3108 89
all 3109
imp 3110 89
+ 3099 5
= 519 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3111 3117
imp 3118 89
imp 3119 750
imp 3107 3120
s 563
* 3122 519
s 3123
= 169 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 17
= 690 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
= 7 3124
imp 3138 89
all 3139
imp 3140 89
+ 3129 5
= 690 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3141 3147
imp 3148 89
imp 3149 104
imp 3137 3150
all 3151
* 283 690
s 3153
= 169 3154
imp 3155 89
all 3156
imp 3157 89
* 1 3154
+ 3159 17
= 929 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3158 3165
imp 3166 89
= 7 3154
imp 3168 89
all 3169
imp 3170 89
+ 3159 5
= 929 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 3179 104
imp 3167 3180
all 3181
all 3182
= 936 462
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 460 3188
imp 3189 89
= 936 617
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 616 3195
imp 3196 89
imp 3197 104
imp 3190 3198
all 3199
all 3200
all 3201
spec 630 364 1191
spec 3202 127 3203
spec 3183 168 3204
spec 3152 5 3205
spec 3121 3053 3206
mp 3091 3207 1191
= 216 947
imp 3209 89
all 3210
imp 3211 89
+ 952 0
= 690 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
= 562 364
imp 3221 89
all 3222
imp 3223 89
* 561 690
s 3225
= 216 3226
imp 3227 89
all 3228
imp 3229 89
* 1 3226
+ 3231 0
= 929 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3230 3237
imp 3238 89
* 561 512
s 3240
= 7 3241
imp 3242 89
all 3243
imp 3244 89
* 1 3241
+ 3246 5
= 519 3247
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 3245 3252
imp 3253 89
= 3067 3094
imp 3255 89
all 3256
imp 3257 89
+ 3099 3065
= 519 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3258 3264
imp 3265 89
imp 3254 3266
imp 3239 3267
imp 3224 3268
= 1060 512
imp 3270 89
all 3271
imp 3272 89
* 563 929
s 3274
= 169 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 17
= 936 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
* 563 519
s 3289
= 7 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 5
= 690 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
= 906 3124
imp 3304 89
all 3305
imp 3306 89
+ 3129 904
= 690 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3307 3313
imp 3314 89
imp 3303 3315
imp 3288 3316
imp 3273 3317
all 3318
= 665 519
imp 3320 89
all 3321
imp 3322 89
* 283 936
s 3324
= 169 3325
imp 3326 89
all 3327
imp 3328 89
* 1 3325
+ 3330 17
= 887 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3329 3336
imp 3337 89
* 907 690
s 3339
= 906 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 904
= 929 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
imp 3179 3353
imp 3338 3354
imp 3323 3355
all 3356
all 3357
spec 3358 17 1191
spec 3319 0 3359
spec 3269 1 3360
mp 1096 3361 1191
* 6 690
s 3363
= 216 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 0
= 929 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
imp 742 3377
spec 3378 17 1191
mp 1096 3379 1191
mp 3220 3362 3380
mp 1109 3381 1191
mp 3079 3208 3382
mp 3054 3064 3383
intro 3384
= 113 127
imp 3386 89
all 3387
imp 3388 89
= 128 364
imp 3390 89
all 3391
imp 3392 89
imp 3254 191
imp 3393 3394
spec 3395 1 1191
= 113 283
imp 3397 89
all 3398
imp 3399 89
= 128 561
imp 3401 89
all 3402
imp 3403 89
= 562 5
imp 3405 89
all 3406
imp 3407 89
imp 3408 635
imp 3404 3409
+ 364 1
= 3411 17
imp 3412 89
all 3413
imp 3414 89
= 3411 5
imp 3416 89
all 3417
imp 3418 89
imp 108 3419
imp 3415 3420
all 3421
spec 125 17 1191
spec 3422 168 3423
spec 3410 112 3424
spec 102 17 1191
mp 3400 3425 3426
mp 1096 3427 1191
mp 3389 3396 3428
mp 1109 3429 1191
mp 191 3385 3430
mp 801 1191 3431
intro 3432
gen 3433
mp 3035 3052 3434
intro 3435
dne 3436
intro 3437
intro 3438
gen 3439
intro 3440
gen 3441
mp 2881 3033 3442
intro 3443
intro 3444
intro 3445
gen 3446
gen 3447
gen 3448
gen 3449
gen 3450
mp 1181 2860 3451
intro 3452
mp 1184 1192 3453
intro 3454
mp 1187 1191 3455
mp 728 3456 1191
intro 3457
mp 1190 1191 3458
= 17 17
imp 801 3460
+ 70 112
= 3462 112
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 819 3467
imp 3468 89
imp 225 3469
imp 3470 89
imp 3461 3471
imp 3472 89
= 112 0
= 5 127
imp 3474 3475
= 169 127
imp 3477 89
all 3478
imp 3479 89
* 127 1
+ 3481 17
= 3482 364
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 3480 3487
imp 3488 89
imp 359 3489
imp 3490 89
imp 3476 3491
imp 3492 89
imp 3474 1802
= 7 127
imp 3495 89
all 3496
imp 3497 89
+ 3481 5
= 3499 364
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3498 3504
imp 3505 89
imp 359 3506
imp 3507 89
imp 3494 3508
imp 3509 89
imp 3510 104
imp 3493 3511
all 3512
= 5 364
imp 762 3514
= 769 512
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 768 3520
imp 3521 89
imp 493 3522
imp 3523 89
imp 3515 3524
imp 3525 89
imp 762 1790
= 783 512
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 423 3532
imp 3533 89
imp 493 3534
imp 3535 89
imp 3527 3536
imp 3537 89
imp 3538 104
imp 3526 3539
all 3540
all 3541
spec 799 17 1191
spec 3542 5 3543
spec 3513 1 3544
spec 796 17 3545
mp 815 3546 1191
refl 17
law 3548
intro 3549
mp 3461 1191 3550
mp 819 1191 1191
* 5 0
+ 3553 17
= 3554 17
spec 3464 0 1191
* 17 0
+ 3557 112
= 3558 1
+ 0 17
spec 3 17 1191
= 3558 1025
mul0 5
law 3563
refl 3554
law 3565
subst 3562 3553 0 3564 3566
subst 3559 3560 17 3561 3567
mp 3555 3556 3568
intro 3569
mp 3466 3552 3570
intro 3571
intro 3572
mp 3470 3551 3573
intro 3574
mp 3473 3547 3575
intro 3576
intro 3577
gen 3578
gen 3579
gen 3580
mp 824 1191 3581
= 0 5
imp 801 3583
+ 70 0
= 3585 17
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 225 3590
imp 3591 89
imp 225 3592
imp 3593 89
imp 3584 3594
imp 3595 89
imp 762 1610
= 769 112
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 768 3602
imp 3603 89
imp 493 3604
imp 3605 89
imp 3597 3606
imp 3607 89
imp 762 802
= 783 112
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 423 3614
imp 3615 89
imp 493 3616
imp 3617 89
imp 3609 3618
imp 3619 89
imp 3620 104
imp 3608 3621
imp 3474 763
= 3482 127
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3480 3628
imp 3629 89
imp 359 3630
imp 3631 89
imp 3623 3632
imp 3633 89
imp 3474 781
= 3499 127
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 3498 3640
imp 3641 89
imp 359 3642
imp 3643 89
imp 3635 3644
imp 3645 89
imp 3646 104
imp 3634 3647
all 3648
imp 762 3475
= 769 364
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 768 3655
imp 3656 89
imp 493 3657
imp 3658 89
imp 3650 3659
imp 3660 89
imp 762 1802
= 783 364
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 423 3667
imp 3668 89
imp 493 3669
imp 3670 89
imp 3662 3671
imp 3672 89
imp 3673 104
imp 3661 3674
all 3675
all 3676
spec 799 5 1191
spec 3677 5 3678
spec 3649 1 3679
spec 3622 0 3680
mp 837 3681 1191
intro 1289
mp 3584 1191 3683
mp 225 1191 1191
* 5 51
+ 3686 0
= 3687 5
spec 3587 51 1191
* 17 51
+ 3690 0
= 3691 1
add0 5
law 3693
= 3691 3053
spec 53 5 1191
refl 3687
law 3697
subst 3695 3686 5 3696 3698
subst 3692 3065 5 3694 3699
mp 3688 3689 3700
intro 3701
mp 3589 3685 3702
intro 3703
intro 3704
mp 3593 3684 3705
intro 3706
mp 3596 3682 3707
intro 3708
intro 3709
gen 3710
gen 3711
mp 841 1191 3712
= 17 18
imp 801 3714
= 3462 844
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 819 3720
imp 3721 89
imp 225 3722
imp 3723 89
imp 3715 3724
imp 3725 89
= 5 844
imp 762 3727
+ 127 112
= 769 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 768 3734
imp 3735 89
imp 493 3736
imp 3737 89
imp 3728 3738
imp 3739 89
= 1 844
imp 762 3741
= 783 3729
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 423 3747
imp 3748 89
imp 493 3749
imp 3750 89
imp 3742 3751
imp 3752 89
imp 3753 104
imp 3740 3754
= 5 3729
imp 3474 3756
+ 364 127
= 3482 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3480 3763
imp 3764 89
imp 359 3765
imp 3766 89
imp 3757 3767
imp 3768 89
= 1 3729
imp 3474 3770
= 3499 3758
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3498 3776
imp 3777 89
imp 359 3778
imp 3779 89
imp 3771 3780
imp 3781 89
imp 3782 104
imp 3769 3783
all 3784
= 5 3758
imp 762 3786
+ 512 364
= 769 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 768 3793
imp 3794 89
imp 493 3795
imp 3796 89
imp 3787 3797
imp 3798 89
= 1 3758
imp 762 3800
= 783 3788
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 423 3806
imp 3807 89
imp 493 3808
imp 3809 89
imp 3801 3810
imp 3811 89
imp 3812 104
imp 3799 3813
all 3814
all 3815
spec 799 18 1191
spec 3816 5 3817
spec 3785 1 3818
spec 3755 17 3819
mp 855 3820 1191
= 112 113
+ 112 0
= 1 3823
+ 17 0
add0 17
law 3826
refl 3825
law 3828
subst 3824 3825 17 3827 3829
subst 3822 0 5 1289 3830
intro 3831
mp 3715 1191 3832
+ 3686 17
= 3834 18
spec 3717 51 1191
+ 3690 112
= 3837 1
= 113 1025
spec 15 17 1191
spec 3839 5 3840
refl 18
law 3842
subst 3741 18 904 3841 3843
= 3837 1025
refl 3834
law 3846
subst 3845 3686 5 3696 3847
subst 3838 904 18 3844 3848
mp 3835 3836 3849
intro 3850
mp 3719 3552 3851
intro 3852
intro 3853
mp 3723 3833 3854
intro 3855
mp 3726 3821 3856
intro 3857
intro 3858
gen 3859
gen 3860
gen 3861
mp 859 3713 3862
intro 3863
mp 862 3582 3864
intro 3865
mp 865 3459 3866
intro 3867
intro 3868
imp 762 89
imp 1096 771
imp 3871 89
imp 732 3484
imp 3873 89
imp 1782 89
imp 104 3875
+ 743 112
= 3877 364
imp 3878 89
imp 3224 3879
imp 3880 89
* 364 17
+ 3882 127
= 3883 512
imp 3884 89
imp 3273 3885
imp 3886 89
= 7 512
imp 3888 89
all 3889
imp 3890 89
* 364 5
+ 3892 1
= 3893 512
imp 3894 89
imp 3891 3895
imp 3896 89
imp 2646 89
imp 37 3898
imp 3899 89
imp 3897 3900
imp 3887 3901
= 1309 519
imp 3903 89
all 3904
imp 3905 89
* 512 112
+ 3907 364
= 3908 519
imp 3909 89
imp 3906 3910
imp 3911 89
= 7 519
imp 3913 89
all 3914
imp 3915 89
* 512 5
+ 3917 1
= 3918 519
imp 3919 89
imp 3916 3920
imp 3921 89
imp 2038 89
imp 749 3923
imp 3924 89
imp 3922 3925
imp 3912 3926
all 3927
= 665 690
imp 3929 89
all 3930
imp 3931 89
* 519 127
+ 3933 17
= 3934 690
imp 3935 89
imp 3932 3936
imp 3937 89
= 7 690
imp 3939 89
all 3940
imp 3941 89
* 519 5
+ 3943 1
= 3944 690
imp 3945 89
imp 3942 3946
imp 3947 89
= 127 5
imp 3949 751
imp 3950 89
imp 3948 3951
imp 3938 3952
all 3953
all 3954
= 665 929
imp 3956 89
all 3957
imp 3958 89
* 690 112
+ 3960 17
= 3961 929
imp 3962 89
imp 3959 3963
imp 3964 89
= 7 929
imp 3966 89
all 3967
imp 3968 89
* 690 5
+ 3970 1
= 3971 929
imp 3972 89
imp 3969 3973
imp 3974 89
imp 3975 753
imp 3965 3976
all 3977
all 3978
all 3979
= 734 936
imp 3981 89
imp 732 3982
imp 3983 89
= 744 936
imp 3985 89
imp 742 3986
imp 3987 89
imp 3988 753
imp 3984 3989
all 3990
all 3991
all 3992
all 3993
spec 760 364 1191
spec 3994 127 3995
spec 3980 5 3996
spec 3955 112 3997
spec 3928 1 3998
spec 3902 17 3999
mp 3881 4000 1191
mp 3874 4001 1191
mp 1782 1191 1191
intro 4003
intro 4004
mp 3876 4002 4005
intro 4006
dne 4007
intro 4008
mp 732 1191 1191
mp 3483 4010 1191
intro 4011
mp 3874 4009 4012
mp 1782 1191 4013
intro 4014
gen 4015
mp 3485 1191 4016
intro 4017
dne 4018
intro 4019
mp 3486 1191 1191
intro 4021
intro 4022
mp 3488 1191 4023
intro 4024
dne 4025
mp 3486 4020 4026
intro 4027
mp 3480 1191 1191
intro 4029
intro 4030
mp 3488 1191 4031
intro 4032
dne 4033
mp 3480 4028 4034
intro 4035
mp 3490 1191 1191
intro 4037
intro 4038
mp 3492 1191 4039
intro 4040
dne 4041
= 0 112
imp 4043 89
= 0 1
imp 4045 89
imp 4046 229
imp 97 4047
spec 210 0 1191
spec 4048 112 4049
mp 1270 4050 1325
refl 0
law 4052
subst 191 0 112 1191 4053
mp 3474 1191 4054
intro 4055
mp 4044 4051 4056
mp 359 4042 4057
mp 3489 4036 4058
intro 4059
mp 1096 1191 1191
mp 770 4061 1191
intro 4062
mp 3872 4060 4063
mp 37 1191 4064
intro 4065
gen 4066
mp 772 1191 4067
intro 4068
dne 4069
intro 4070
mp 773 1191 1191
intro 4072
intro 4073
mp 775 1191 4074
intro 4075
dne 4076
mp 773 4071 4077
intro 4078
mp 768 1191 1191
intro 4080
intro 4081
mp 775 1191 4082
intro 4083
dne 4084
mp 768 4079 4085
intro 4086
mp 777 1191 1191
intro 4088
intro 4089
mp 779 1191 4090
intro 4091
dne 4092
= 0 17
imp 4094 89
= 2 112
imp 4096 89
all 4097
imp 4098 89
spec 4048 17 4049
spec 97 17 1191
mp 4099 4100 4101
subst 191 0 17 1191 4053
mp 762 1191 4103
intro 4104
mp 4095 4102 4105
mp 493 4093 4106
mp 776 4087 4107
mp 104 1191 4108
intro 4109
mp 782 1191 1191
intro 4111
intro 4112
mp 793 1191 4113
intro 4114
dne 4115
mp 762 4116 1191
subst 825 1 112 4117 3058
mp 764 1191 1191
intro 4119
intro 4120
mp 779 1191 4121
intro 4122
dne 4123
mp 762 4124 1191
subst 750 112 1 4118 4125
mp 104 1191 4126
intro 4127
mp 3870 4110 4128
intro 4129
dne 4130
intro 4131
intro 4132
gen 4133
gen 4134
gen 4135
gen 4136
mp 800 3869 4137
intro 4138
= 364 193
imp 4140 89
all 4141
= 216 364
imp 4143 89
all 4144
imp 4145 89
spec 337 127 1191
= 216 283
imp 4148 89
all 4149
imp 4150 89
= 216 561
imp 4152 89
all 4153
imp 4154 89
imp 3408 229
imp 4155 4156
imp 108 229
imp 225 4158
all 4159
spec 125 51 1191
spec 4160 168 4161
spec 4157 127 4162
imp 97 220
spec 175 0 1191
spec 4164 17 4165
mp 4099 4166 4101
mp 4151 4163 4167
intro 4010
intro 4169
mp 737 1191 4170
intro 4171
dne 4172
mp 732 4168 4173
mp 4146 4147 4174
= 127 17
imp 749 89
imp 4176 4177
imp 4178 89
= 562 6
imp 4180 89
all 4181
imp 4182 89
* 193 127
+ 4184 112
= 4185 512
imp 4186 89
imp 4183 4187
imp 4188 89
* 193 17
+ 4190 5
= 4191 512
imp 4192 89
imp 173 4193
imp 4194 89
= 3411 112
imp 4196 89
all 4197
imp 4198 89
+ 512 1
= 4200 5
imp 4201 89
all 4202
imp 4203 89
= 8 512
imp 4205 89
all 4206
imp 4207 89
imp 4208 2038
imp 4204 4209
spec 214 127 1191
spec 4210 17 4211
= 665 168
imp 4213 89
all 4214
imp 4215 89
* 6 112
+ 4217 17
= 4218 519
+ 58 127
= 4220 519
imp 4221 363
imp 4219 4222
imp 4216 4223
= 562 283
imp 4225 89
all 4226
imp 4227 89
* 168 5
+ 4229 112
= 4230 690
* 168 1
+ 4232 364
= 4233 690
imp 4234 204
imp 4231 4235
imp 4228 4236
all 4237
= 1060 561
imp 4239 89
all 4240
imp 4241 89
* 283 5
+ 4243 127
= 4244 929
= 587 929
imp 4246 204
imp 4245 4247
imp 4242 4248
all 4249
all 4250
= 569 936
= 572 936
imp 4253 204
imp 4252 4254
imp 567 4255
all 4256
all 4257
all 4258
= 569 887
= 572 887
imp 4261 204
imp 4260 4262
imp 567 4263
all 4264
all 4265
all 4266
all 4267
spec 581 512 1191
spec 4268 1 4269
spec 4259 5 4270
spec 4251 112 4271
spec 4238 17 4272
spec 4224 127 4273
mp 173 4274 1191
mp 4192 4275 1191
mp 4186 4276 1191
mp 4199 4212 4277
= 1060 168
imp 4279 89
all 4280
imp 4281 89
+ 1146 127
= 4283 519
+ 58 17
= 4285 519
imp 4286 4208
imp 4284 4287
imp 4282 4288
= 1309 283
imp 4290 89
all 4291
imp 4292 89
+ 4229 364
= 4294 690
+ 4232 112
= 4296 690
imp 4297 204
imp 4295 4298
imp 4293 4299
all 4300
= 1678 561
imp 4302 89
all 4303
imp 4304 89
+ 4243 512
= 4306 929
imp 4307 4247
imp 4305 4308
all 4309
all 4310
spec 4259 112 4270
spec 4311 5 4312
spec 4301 127 4313
spec 4289 17 4314
mp 4183 4315 1191
mp 4186 4316 1191
mp 4192 4317 1191
mp 1058 4278 4318
mp 4176 1191 4319
+ 4184 5
= 4185 4321
= 1798 42
imp 4323 4176
+ 1 364
= 4325 13
= 364 5
imp 4326 4327
all 4328
spec 46 112 1191
spec 4329 5 4330
spec 4324 4184 4331
= 4283 1
= 4218 4285
subst 1790 127 17 4319 1792
refl 4191
law 4336
subst 4334 17 127 4335 4337
= 1 4218
subst 4339 4191 512 1191 4337
subst 1817 4191 4321 4338 4340
subst 4333 512 4321 4341 1191
mp 4322 4332 4342
mp 749 4320 4343
intro 4344
intro 4345
mp 4192 1191 1191
intro 4347
intro 4348
mp 4194 1191 4349
intro 4350
dne 4351
mp 4192 4346 4352
intro 4353
mp 173 1191 1191
intro 4355
intro 4356
mp 4194 1191 4357
intro 4358
dne 4359
mp 173 4354 4360
intro 4361
= 665 5
imp 4363 89
all 4364
imp 4365 89
* 1 112
+ 4367 17
= 4368 519
imp 4369 89
imp 4366 4370
imp 4371 89
subst 4372 364 193 1191 1191
mp 4195 4362 4373
intro 4374
mp 4186 1191 1191
intro 4376
intro 4377
mp 4188 1191 4378
intro 4379
dne 4380
mp 4186 4375 4381
intro 4382
mp 4183 1191 1191
intro 4384
intro 4385
mp 4188 1191 4386
intro 4387
dne 4388
mp 4183 4383 4389
intro 4390
* 1 364
+ 4392 127
= 4393 519
imp 4394 89
imp 1305 4395
imp 4396 89
subst 4397 364 193 1191 1191
mp 4189 4391 4398
mp 4179 1191 4399
intro 4400
gen 4401
mp 4142 4175 4402
intro 4403
dne 4404
intro 4405
intro 4406
gen 4407
gen 4408
gen 4409
gen 4410
gen 4411
gen 4412
mp 761 4139 4413
intro 4414
= 665 6
imp 4416 89
all 4417
imp 4418 89
imp 4419 121
spec 252 5 1191
spec 4420 1 4421
imp 751 4366
imp 121 4423
spec 210 5 1191
spec 4424 193 4425
mp 720 4426 1191
mp 195 4427 1191
mp 173 4422 4428
intro 4429
intro 4430
mp 722 1191 4431
= 128 17
imp 4433 89
all 4434
imp 4435 89
imp 108 635
imp 4436 4437
all 4438
spec 125 5 1191
spec 4439 1 4440
spec 123 193 4441
mp 195 1191 1191
mp 108 4442 4443
spec 102 1 1191
mp 102 4444 4445
mp 720 1191 4446
intro 4447
imp 750 121
spec 110 5 1191
spec 4449 193 4450
mp 194 4451 1191
mp 720 1191 4452
intro 4453
mp 195 4448 4454
intro 4455
dne 4456
intro 4457
mp 723 4432 4458
intro 4459
gen 4460
gen 4461
mp 728 4415 4462
intro 4463
imp 363 268
imp 229 4465
all 4466
+ 364 17
+ 4468 1
= 4469 5
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4467 4474
imp 4475 89
imp 4476 89
imp 229 4477
imp 4478 89
imp 4479 89
all 4480
+ 512 112
+ 4482 1
= 4483 5
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 271 4488
imp 4489 89
imp 4490 89
imp 229 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
spec 281 113 1191
spec 4496 5 4497
* 563 5
s 4499
= 562 4500
imp 4501 89
all 4502
imp 4503 89
* 1 4500
+ 4505 127
= 17 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4504 4511
imp 4512 89
= 169 519
imp 4514 89
all 4515
imp 4516 89
* 168 690
s 4518
= 7 4519
imp 4520 89
all 4521
imp 4522 89
* 1 4519
+ 4524 5
= 929 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4523 4530
imp 4531 89
imp 4532 325
imp 4517 4533
all 4534
all 4535
imp 4536 89
imp 4513 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 699 650
imp 683 4546
all 4547
all 4548
imp 4549 89
all 4550
= 8 364
imp 4552 89
all 4553
imp 4554 89
imp 4555 268
imp 229 4556
all 4557
imp 4532 650
imp 4517 4559
all 4560
all 4561
imp 4562 89
all 4563
imp 4564 89
imp 4204 4565
imp 4558 4566
imp 229 4567
= 1761 5
imp 4569 89
all 4570
imp 4571 89
* 168 929
s 4573
= 7 4574
imp 4575 89
all 4576
imp 4577 89
* 1 4574
+ 4579 5
= 936 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4578 4585
imp 4586 89
imp 4587 650
imp 511 4588
all 4589
all 4590
imp 4591 89
all 4592
imp 4593 89
imp 4572 4594
imp 271 4595
imp 229 4596
all 4597
= 887 521
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 518 4603
imp 4604 89
imp 4605 650
imp 511 4606
all 4607
all 4608
imp 4609 89
all 4610
imp 4611 89
imp 1838 4612
imp 271 4613
imp 229 4614
all 4615
all 4616
spec 663 127 1191
spec 4617 112 4618
spec 4598 17 4619
spec 4568 1 4620
mp 229 4621 1191
mp 4467 4622 1191
= 3411 4468
imp 4624 89
all 4625
imp 4626 89
= 4200 4482
imp 4628 89
all 4629
imp 4630 89
imp 4487 4204
imp 4631 4632
= 1761 17
imp 4634 89
all 4635
imp 4636 89
imp 108 4572
imp 4637 4638
all 4639
+ 127 5
spec 125 127 1191
spec 4640 4641 4642
spec 4633 1 4643
= 4641 4641
spec 4625 5 1191
refl 4641
law 4647
mp 4645 4646 4648
intro 4649
mp 4627 4644 4650
mp 4473 4651 1191
mp 3419 4623 4652
* 1308 5
s 4654
= 1060 4655
imp 4656 89
all 4657
imp 4658 89
* 1 4655
+ 4660 364
= 17 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4659 4666
imp 4667 89
= 169 690
imp 4669 89
all 4670
imp 4671 89
imp 4587 325
imp 4672 4673
all 4674
all 4675
imp 4676 89
imp 4668 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
* 563 112
s 4686
= 562 4687
imp 4688 89
all 4689
imp 4690 89
* 1 4687
+ 4692 127
= 5 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4691 4698
imp 4699 89
= 7 381
imp 4701 89
all 4702
imp 4703 89
* 1 381
+ 4705 5
= 127 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4704 4711
imp 4712 89
= 112 4706
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4704 4718
imp 4719 89
imp 4713 4720
imp 4517 4721
all 4722
all 4723
imp 4724 89
imp 4700 4725
imp 4726 89
imp 4727 89
all 4728
imp 4555 416
imp 229 4730
all 4731
imp 4208 497
imp 229 4733
all 4734
* 1308 127
s 4736
= 169 4737
imp 4738 89
all 4739
imp 4740 89
* 1 4737
+ 4742 17
= 5 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4741 4748
imp 4749 89
= 364 521
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 518 4755
imp 4756 89
imp 4757 535
imp 4672 4758
all 4759
all 4760
imp 4761 89
imp 4750 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 264 4767
imp 4735 4768
imp 493 4769
imp 264 368
imp 229 4771
all 4772
= 169 384
imp 4774 89
all 4775
imp 4776 89
+ 1101 17
= 5 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4777 4783
imp 4784 89
= 512 692
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 689 4790
imp 4791 89
= 112 692
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 689 4797
imp 4798 89
imp 4792 4799
imp 511 4800
all 4801
all 4802
imp 4803 89
imp 4785 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 363 4809
imp 4773 4810
imp 359 4811
all 4812
spec 551 1 1191
spec 550 5 4814
spec 4813 112 4815
spec 4770 17 4816
mp 225 4817 1191
mp 4732 4818 1191
= 4483 17
imp 4820 89
all 4821
imp 4822 89
= 113 4482
imp 4824 89
all 4825
imp 4826 89
+ 519 127
= 128 4828
imp 4829 89
all 4830
imp 4831 89
+ 4828 1
= 4833 5
imp 4834 89
all 4835
imp 4836 89
imp 4837 635
imp 4832 4838
spec 3422 4468 3423
spec 4839 5 4840
+ 17 364
= 4842 4468
spec 4825 364 1191
spec 3839 364 3840
mp 4843 4844 4845
intro 4846
mp 4827 4841 4847
mp 4823 4848 1191
mp 117 4819 4849
* 1677 5
s 4851
= 1309 4852
imp 4853 89
all 4854
imp 4855 89
* 1 4852
+ 4857 512
= 17 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4856 4863
imp 4864 89
= 169 929
imp 4866 89
all 4867
imp 4868 89
* 168 936
s 4870
= 7 4871
imp 4872 89
all 4873
imp 4874 89
* 1 4871
+ 4876 5
= 887 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4875 4882
imp 4883 89
imp 4884 325
imp 4869 4885
all 4886
all 4887
imp 4888 89
imp 4865 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
spec 4895 1 1191
imp 4532 4720
imp 4517 4899
all 4900
all 4901
imp 4902 89
imp 4700 4903
imp 4904 89
spec 4680 17 1191
mp 4700 1191 1191
= 364 2992
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 2991 4912
imp 4913 89
= 127 2992
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 2991 4919
imp 4920 89
imp 4914 4921
imp 3932 4922
= 364 692
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 689 4928
imp 4929 89
imp 4792 4930
imp 4869 4931
all 4932
spec 4933 5 1191
spec 4923 1 4934
mp 4517 4935 1191
imp 1023 4914
imp 3932 4937
imp 4884 4792
imp 4869 4939
all 4940
spec 4941 5 1191
spec 4938 1 4942
mp 4517 4943 1191
mp 4532 4944 1191
mp 4713 4936 4945
intro 4946
intro 4947
gen 4948
gen 4949
mp 4902 4907 4950
intro 4951
mp 4905 4906 4952
intro 4953
mp 4682 4898 4954
intro 4955
intro 4956
mp 4724 1191 1191
intro 4958
intro 4959
mp 4726 1191 4960
intro 4961
dne 4962
mp 4724 4957 4963
intro 4964
intro 4907
intro 4966
mp 4726 1191 4967
intro 4968
dne 4969
mp 4700 4965 4970
intro 4971
mp 4727 4972 1191
mp 4897 1191 4973
intro 4974
gen 4975
mp 4729 4850 4976
intro 4977
dne 4978
mp 4685 1191 4979
intro 4980
gen 4981
mp 4551 4653 4982
intro 4983
dne 4984
intro 4985
mp 4473 1191 1191
intro 4987
intro 4988
mp 4475 1191 4989
intro 4990
dne 4991
mp 4473 4986 4992
intro 4993
mp 4467 1191 1191
intro 4995
intro 4996
mp 4475 1191 4997
intro 4998
dne 4999
mp 4467 4994 5000
intro 5001
mp 4476 1191 1191
intro 5003
intro 5004
mp 4478 1191 5005
intro 5006
dne 5007
mp 4476 5002 5008
intro 5009
mp 229 1191 1191
intro 5011
intro 5012
mp 4478 1191 5013
intro 5014
dne 5015
mp 229 5010 5016
intro 5017
mp 4479 5018 1191
mp 4545 1191 5019
intro 5020
gen 5021
mp 4481 4498 5022
intro 5023
dne 5024
gen 5025
gen 5026
gen 5027
gen 5028
mp 716 4464 5029
intro 5030
imp 699 4720
imp 3480 5032
all 5033
all 5034
imp 5035 89
all 5036
imp 5037 89
imp 264 5038
all 5039
= 25 17
imp 5041 89
all 5042
imp 5043 89
spec 5039 5 1191
spec 92 5 1191
mp 5044 5045 5046
intro 5047
= 169 561
imp 5049 89
all 5050
imp 5051 89
imp 5052 5032
all 5053
all 5054
imp 5055 89
all 5056
imp 5057 89
imp 423 5058
imp 5039 5059
all 5060
= 169 0
imp 5062 89
all 5063
imp 5064 89
imp 5065 651
all 5066
all 5067
imp 5068 89
all 5069
imp 5070 89
imp 2885 5071
ind 5039
= 512 4706
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 4704 5078
imp 5079 89
= 0 318
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 307 5085
imp 5086 89
imp 5080 5087
imp 5065 5088
all 5089
all 5090
spec 5069 0 1191
= 169 17
imp 5093 89
all 5094
imp 5095 89
spec 181 5 1191
= 665 0
imp 5098 89
all 5099
imp 5100 89
imp 97 4366
imp 5101 5102
= 562 17
imp 5104 89
all 5105
imp 5106 89
imp 108 3408
imp 5107 5108
all 5109
spec 125 6 1191
spec 5110 0 5111
spec 5103 5 5112
mp 5065 5113 1191
spec 97 5 1191
mp 2885 5114 5115
mp 5096 5097 5116
intro 5117
dne 5118
intro 5119
intro 5120
gen 5121
gen 5122
mp 5091 5092 5123
intro 5124
intro 5125
mp 5072 5073 5126
mp 264 1191 1191
= 169 563
imp 5129 89
all 5130
imp 5131 89
imp 4532 535
imp 5132 5133
all 5134
all 5135
imp 5136 89
all 5137
imp 5138 89
imp 2999 89
all 5140
imp 699 89
all 5142
imp 5143 89
= 929 318
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 307 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
all 5154
spec 335 364 1191
spec 5155 127 5156
spec 5144 5 5157
= 169 1308
imp 5159 89
all 5160
imp 5161 89
imp 4587 4799
imp 5162 5163
all 5164
all 5165
imp 5166 89
all 5167
imp 5168 89
* 561 364
s 5170
= 169 5171
imp 5172 89
all 5173
imp 5174 89
* 1 5171
+ 5176 17
= 5 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5175 5182
imp 5183 89
imp 4930 4799
imp 683 5185
all 5186
all 5187
imp 5188 89
imp 5184 5189
imp 5190 89
imp 5191 89
all 5192
= 59 512
imp 5194 89
all 5195
imp 5196 89
imp 4555 5197
imp 229 5198
all 5199
* 563 512
s 5201
= 169 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 17
= 5 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
= 512 4525
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 4523 5220
imp 5221 89
= 112 4525
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 4523 5227
imp 5228 89
imp 5222 5229
imp 4517 5230
all 5231
all 5232
imp 5233 89
imp 5215 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 4555 5239
imp 5200 5240
imp 4146 5241
= 216 512
imp 5243 89
all 5244
imp 5245 89
= 59 519
imp 5247 89
all 5248
imp 5249 89
imp 264 5250
imp 229 5251
all 5252
= 5 1047
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 1046 5258
imp 5259 89
= 519 4580
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 4578 5265
imp 5266 89
= 112 4580
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 4578 5272
imp 5273 89
imp 5267 5274
imp 511 5275
all 5276
all 5277
imp 5278 89
imp 5260 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 4208 5284
imp 5253 5285
imp 5246 5286
all 5287
= 690 521
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 518 5293
imp 5294 89
imp 5295 535
imp 511 5296
all 5297
all 5298
imp 5299 89
imp 507 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 264 5305
imp 500 5306
imp 493 5307
all 5308
all 5309
spec 551 5 1191
spec 5310 112 5311
spec 5288 17 5312
spec 5242 1 5313
mp 359 5314 1191
= 8 519
imp 5316 89
all 5317
imp 5318 89
imp 5319 5197
imp 229 5320
spec 5321 1 1191
mp 229 5322 1191
= 128 512
imp 5324 89
all 5325
imp 5326 89
= 25 364
imp 5328 89
all 5329
imp 5330 89
imp 3419 108
imp 5331 5332
spec 125 1 1191
spec 124 112 5334
spec 5333 364 5335
mp 363 5336 1191
mp 5327 5337 1191
mp 4208 5323 5338
intro 5339
intro 5340
gen 5341
mp 371 5315 5342
= 1761 127
imp 5344 89
all 5345
imp 5346 89
= 25 690
imp 5348 89
all 5349
imp 5350 89
imp 1838 108
imp 5351 5352
spec 124 512 5334
spec 5353 112 5354
* 561 519
s 5356
= 7 5357
imp 5358 89
all 5359
imp 5360 89
* 1 5357
+ 5362 5
= 690 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5361 5368
imp 5369 89
= 8 690
imp 5371 89
all 5372
imp 5373 89
imp 5370 5374
= 8 929
imp 5376 89
all 5377
imp 5378 89
imp 4532 5379
all 5380
= 936 318
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 307 5386
imp 5387 89
= 8 936
imp 5389 89
all 5390
imp 5391 89
imp 5388 5392
all 5393
all 5394
spec 556 512 1191
spec 5395 364 5396
spec 5381 17 5397
spec 5375 1 5398
mp 2999 5399 1191
mp 5319 5355 5400
mp 5347 5401 1191
mp 363 5343 5402
= 169 1677
imp 5404 89
all 5405
imp 5406 89
imp 4884 5229
imp 5407 5408
all 5409
all 5410
imp 5411 89
all 5412
imp 5413 89
spec 5412 1 1191
imp 3514 89
= 512 3172
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 3171 5421
imp 5422 89
= 127 3172
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 3171 5428
imp 5429 89
imp 5423 5430
imp 3323 5431
= 364 4580
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 4578 5437
imp 5438 89
imp 5267 5439
imp 4672 5440
all 5441
spec 5442 5 1191
spec 5432 1 5443
mp 683 5444 1191
= 7 3325
imp 5446 89
all 5447
imp 5448 89
+ 3330 5
= 887 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5449 5455
imp 5456 89
imp 5457 5423
imp 3323 5458
* 168 887
s 5460
= 7 5461
imp 5462 89
all 5463
imp 5464 89
* 1 5461
+ 5466 5
= 894 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5465 5472
imp 5473 89
imp 5474 5267
imp 4672 5475
all 5476
spec 5477 5 1191
spec 5459 1 5478
mp 683 5479 1191
mp 4587 5480 1191
mp 4930 5445 5481
intro 5482
= 25 512
imp 5484 89
all 5485
imp 5486 89
spec 4424 364 4425
spec 4420 364 4421
mp 5162 5489 1191
mp 5487 5488 5490
mp 5416 5491 1191
mp 683 5483 5492
mp 4799 1191 5493
intro 5494
= 169 3364
imp 5496 89
all 5497
imp 5498 89
+ 3369 17
= 127 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5499 5505
imp 5506 89
subst 802 5 364 1191 1288
* 1308 929
s 5509
= 7 5510
imp 5511 89
all 5512
imp 5513 89
* 1 5510
+ 5515 5
= 936 5516
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 5514 5521
imp 5522 89
* 1677 690
s 5524
= 7 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 5
= 127 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
= 562 5510
imp 5539 89
all 5540
imp 5541 89
+ 5515 127
= 936 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5542 5548
imp 5549 89
* 1677 936
s 5551
= 1060 5552
imp 5553 89
all 5554
imp 5555 89
* 1 5552
+ 5557 364
= 887 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
imp 5556 5563
imp 5564 89
= 7 5552
imp 5566 89
all 5567
imp 5568 89
+ 5557 5
= 887 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 5577 2646
imp 5565 5578
* 1713 887
s 5580
= 169 5581
imp 5582 89
all 5583
imp 5584 89
* 1 5581
+ 5586 17
= 894 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
imp 5585 5592
imp 5593 89
= 7 5581
imp 5595 89
all 5596
imp 5597 89
+ 5586 5
= 894 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 5606 104
imp 5594 5607
all 5608
* 283 894
s 5610
= 169 5611
imp 5612 89
all 5613
imp 5614 89
* 1 5611
+ 5616 17
= 870 5617
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 5615 5622
imp 5623 89
= 7 5611
imp 5625 89
all 5626
imp 5627 89
+ 5616 5
= 870 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5628 5634
imp 5635 89
imp 5636 104
imp 5624 5637
all 5638
all 5639
= 877 462
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 460 5645
imp 5646 89
= 877 617
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 616 5652
imp 5653 89
imp 5654 104
imp 5647 5655
all 5656
all 5657
all 5658
spec 630 929 1191
spec 5659 690 5660
spec 5640 364 5661
spec 5609 112 5662
spec 5579 1 5663
mp 5550 5664 1191
mp 5523 5665 1191
subst 5538 112 1 5666 1191
intro 5667
* 6 936
s 5669
= 169 5670
imp 5671 89
all 5672
imp 5673 89
* 1 5670
+ 5675 17
= 887 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5674 5681
imp 5682 89
subst 1789 364 5 5508 1796
subst 5683 5 364 5684 1191
mp 5523 5668 5685
subst 5507 364 5 5508 5686
mp 4799 1191 5687
intro 5688
mp 5416 5495 5689
intro 5690
dne 5691
intro 5692
intro 5693
gen 5694
gen 5695
mp 5166 5415 5696
intro 5697
intro 5698
mp 5188 1191 1191
intro 5700
intro 5701
mp 5190 1191 5702
intro 5703
dne 5704
mp 5188 5699 5705
intro 5706
mp 5184 1191 1191
intro 5708
intro 5709
mp 5190 1191 5710
intro 5711
dne 5712
mp 5184 5707 5713
intro 5714
mp 5191 5715 1191
mp 5414 1191 5716
intro 5717
gen 5718
mp 5193 5403 5719
intro 5720
dne 5721
mp 5169 1191 5722
intro 5723
gen 5724
mp 5141 5158 5725
intro 5726
dne 5727
mp 5139 1191 5728
intro 5729
gen 5730
mp 5037 5128 5731
intro 5732
dne 5733
intro 5734
= 25 168
imp 5736 89
all 5737
imp 5738 89
imp 186 108
imp 5739 5740
spec 124 193 5334
spec 5741 17 5742
mp 102 5743 4445
mp 423 5744 1191
mp 264 5735 5745
intro 5746
intro 5747
gen 5748
mp 5061 5127 5749
mp 5040 5048 5750
intro 5751
intro 5752
intro 5753
gen 5754
gen 5755
gen 5756
gen 5757
mp 664 5031 5758
intro 5759
+ 470 5
= 5761 364
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 616 5766
imp 5767 89
+ 470 17
= 5769 364
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 460 5774
imp 5775 89
= 665 5171
imp 5777 89
all 5778
imp 5779 89
* 5171 1
+ 5781 112
= 5782 512
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5780 5787
imp 5788 89
= 7 5171
imp 5790 89
all 5791
imp 5792 89
+ 5781 5
= 5794 512
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5793 5799
imp 5800 89
imp 5801 750
imp 5789 5802
* 5202 1
+ 5804 17
= 5805 519
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5206 5810
imp 5811 89
= 7 5202
imp 5813 89
all 5814
imp 5815 89
+ 5804 5
= 5817 519
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5816 5822
imp 5823 89
imp 5824 104
imp 5812 5825
all 5826
= 587 690
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 586 5832
imp 5833 89
= 289 690
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 287 5839
imp 5840 89
imp 5841 104
imp 5834 5842
all 5843
all 5844
spec 606 127 1191
spec 5845 302 5846
spec 5827 5 5847
spec 5803 1 5848
+ 5176 5
= 512 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5793 5855
imp 5856 89
imp 5857 5801
* 514 1
+ 5859 5
= 5860 519
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 518 5865
imp 5866 89
imp 528 5867
all 5868
= 309 690
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 307 5874
imp 5875 89
imp 3045 5876
all 5877
all 5878
spec 611 127 1191
spec 5879 112 5880
spec 5869 17 5881
spec 5858 5 5882
mp 469 5883 1191
mp 5776 5849 5884
spec 5858 1 5882
mp 624 5886 1191
mp 5768 5885 5887
intro 5888
intro 5889
gen 5890
gen 5891
gen 5892
gen 5893
gen 5894
mp 631 5760 5895
intro 5896
mp 307 1191 1191
intro 5898
intro 5899
mp 324 1191 5900
intro 5901
dne 5902
mp 307 1191 5903
mp 322 1191 1191
intro 5905
intro 5906
mp 324 1191 5907
intro 5908
dne 5909
spec 5771 1 1191
* 428 5
+ 5912 17
= 5913 1
subst 1790 127 318 1191 1792
= 5913 42
= 470 461
spec 66 303 1191
spec 5917 1 5918
refl 309
law 5920
subst 5916 308 317 5919 5921
subst 5914 318 127 5915 5922
mp 310 5911 5923
intro 5924
mp 5773 1191 5925
intro 5926
gen 5927
mp 321 5910 5928
intro 5929
dne 5930
mp 313 5904 5931
intro 5932
intro 5933
gen 5934
gen 5935
gen 5936
gen 5937
mp 612 5897 5938
intro 5939
imp 573 89
all 5941
+ 568 17
= 569 5943
= 1798 1025
= 127 112
imp 5945 5946
spec 4329 17 4330
spec 5947 568 5948
* 563 17
+ 5950 127
= 5951 1
* 563 1
+ 5953 112
+ 5950 112
= 5954 5955
imp 264 750
imp 121 5957
spec 214 5 1191
spec 5958 1 5959
= 665 563
imp 5961 89
all 5962
imp 5963 89
= 562 1308
imp 5965 89
all 5966
imp 5967 89
+ 4499 112
= 5969 512
+ 5953 127
= 5971 512
imp 5972 204
imp 5970 5973
imp 5968 5974
= 1060 1677
imp 5976 89
all 5977
imp 5978 89
+ 4654 127
= 5980 519
* 1308 1
+ 5982 364
= 5983 519
imp 5984 204
imp 5981 5985
imp 5979 5986
all 5987
= 1309 1713
imp 5989 89
all 5990
imp 5991 89
+ 4851 364
= 5993 690
* 1677 1
+ 5995 17
= 5996 690
imp 5997 204
imp 5994 5998
imp 5992 5999
all 6000
all 6001
= 562 1749
imp 6003 89
all 6004
imp 6005 89
* 1713 5
+ 6007 112
= 6008 929
* 1713 1
+ 6010 17
= 6011 929
imp 6012 204
imp 6009 6013
imp 6006 6014
all 6015
all 6016
all 6017
all 4259
spec 581 364 1191
spec 6019 127 6020
spec 6018 17 6021
spec 6002 112 6022
spec 5988 1 6023
spec 5975 5 6024
mp 5964 6025 1191
mp 573 6026 1191
mp 570 6027 1191
mp 108 5960 6028
= 1060 1308
imp 6030 89
all 6031
imp 6032 89
= 5951 512
= 5954 512
imp 6035 264
imp 6034 6036
imp 6033 6037
= 1309 1677
imp 6039 89
all 6040
imp 6041 89
+ 4654 364
= 6043 519
+ 5982 127
= 6045 519
imp 6046 204
imp 6044 6047
imp 6042 6048
all 6049
= 1678 1713
imp 6051 89
all 6052
imp 6053 89
+ 4851 512
= 6055 690
imp 6056 5998
imp 6054 6057
all 6058
all 6059
spec 6018 112 6021
spec 6060 17 6061
spec 6050 5 6062
spec 6038 1 6063
mp 567 6064 1191
mp 570 6065 1191
mp 573 6066 1191
mp 204 6029 6067
subst 802 5 1 6068 1288
subst 825 1 5 6069 3058
refl 5943
law 6071
subst 5956 5 1 6070 6072
= 1 5969
refl 572
law 6075
subst 6074 572 364 1191 6076
subst 2372 572 5943 6073 6077
subst 5952 364 5943 6078 1191
mp 5944 5949 6079
mp 1782 1191 6080
intro 6081
gen 6082
mp 5942 1191 6083
intro 6084
dne 6085
mp 37 1191 6086
intro 6087
gen 6088
mp 590 1191 6089
intro 6090
dne 6091
intro 6092
mp 598 1191 1191
intro 6094
intro 6095
mp 600 1191 6096
intro 6097
dne 6098
mp 598 6093 6099
intro 6100
mp 287 1191 1191
intro 6102
intro 6103
mp 600 1191 6104
intro 6105
dne 6106
mp 287 6101 6107
intro 6108
mp 601 6109 1191
intro 6110
mp 591 1191 1191
intro 6112
intro 6113
mp 593 1191 6114
intro 6115
dne 6116
mp 591 6111 6117
intro 6118
mp 586 1191 1191
intro 6120
intro 6121
mp 593 1191 6122
intro 6123
dne 6124
mp 586 6119 6125
intro 6126
mp 594 6127 1191
intro 6128
intro 6129
gen 6130
gen 6131
gen 6132
gen 6133
mp 607 5940 6134
intro 6135
s 5951
+ 6137 1
= 6138 5951
imp 6139 89
all 6140
imp 6141 89
spec 181 569 1191
+ 5969 1
= 6144 5951
imp 6145 89
all 6146
imp 6147 89
= 6138 5969
imp 6149 89
all 6150
imp 6151 89
* 1308 112
+ 6153 364
s 6154
+ 6155 1
* 1308 17
+ 6157 127
= 6156 6158
imp 6159 89
all 6160
imp 6161 89
+ 6158 1
= 6163 5
imp 6164 89
all 6165
imp 6166 89
= 6156 5
imp 6168 89
all 6169
imp 6170 89
imp 6167 6171
imp 6162 6172
* 1677 127
+ 6174 512
s 6175
+ 6176 1
= 6177 17
imp 6178 89
all 6179
imp 6180 89
= 6177 5
imp 6182 89
all 6183
imp 6184 89
imp 108 6185
imp 6181 6186
all 6187
s 569
spec 125 6189 1191
spec 6188 572 6190
spec 6173 569 6191
+ 5950 563
+ 6193 1
= 6194 5969
imp 6195 89
all 6196
imp 6197 89
= 6138 6193
imp 6199 89
all 6200
imp 6201 89
+ 6153 1308
= 6156 6203
imp 6204 89
all 6205
imp 6206 89
+ 6203 1
= 6208 5
imp 6209 89
all 6210
imp 6211 89
imp 6212 6171
imp 6207 6213
+ 568 561
spec 6188 6215 6190
spec 6214 572 6216
+ 5950 561
+ 6218 1
= 6219 6193
imp 6220 89
all 6221
imp 6222 89
= 6138 6218
imp 6224 89
all 6225
imp 6226 89
+ 6153 563
= 6156 6228
imp 6229 89
all 6230
imp 6231 89
+ 6228 1
= 6233 5
imp 6234 89
all 6235
imp 6236 89
imp 6237 6171
imp 6232 6238
+ 568 283
spec 6188 6240 6190
spec 6239 6215 6241
= 6189 6240
= 6137 1
imp 6244 6171
spec 110 6189 1191
spec 6245 6240 6246
= 1 6218
addS 568 112
law 6249
refl 6240
law 6251
subst 6248 6240 6189 6250 6252
mp 6243 6247 6253
mp 6227 6242 6254
+ 5950 1
= 6256 5950
imp 6257 89
all 6258
imp 6259 89
+ 6153 1
= 6261 6153
imp 6262 89
all 6263
imp 6264 89
+ 6153 5
= 6233 6266
imp 6267 89
all 6268
imp 6269 89
imp 1305 6270
imp 6265 6271
+ 6174 1
= 6273 6174
imp 6274 89
all 6275
imp 6276 89
+ 6174 17
+ 6278 1
+ 6174 5
= 6279 6280
imp 6281 89
all 6282
imp 6283 89
imp 108 6284
imp 6277 6285
all 6286
* 1713 364
+ 6288 1
= 6289 112
imp 6290 89
all 6291
imp 6292 89
+ 6288 17
+ 6294 1
= 6295 135
imp 6296 89
all 6297
imp 6298 89
imp 108 6299
imp 6293 6300
all 6301
all 6302
spec 144 568 1191
spec 6303 568 6304
spec 6287 283 6305
spec 6272 561 6306
spec 92 568 1191
mp 6260 6307 6308
mp 567 6309 1191
mp 6223 6255 6310
mp 6202 6217 6311
+ 4499 1
= 6313 5969
imp 6314 89
all 6315
imp 6316 89
= 6194 4499
imp 6318 89
all 6319
imp 6320 89
= 6208 6157
imp 6322 89
all 6323
imp 6324 89
+ 6157 1
= 6326 5
imp 6327 89
all 6328
imp 6329 89
imp 6330 6212
imp 6325 6331
+ 6174 1677
+ 6333 1
= 6334 17
imp 6335 89
all 6336
imp 6337 89
= 6334 5
imp 6339 89
all 6340
imp 6341 89
imp 108 6342
imp 6338 6343
all 6344
spec 125 6215 1191
spec 6345 571 6346
spec 6332 572 6347
* 563 168
+ 6349 1
= 6350 4499
imp 6351 89
all 6352
imp 6353 89
= 6194 6349
imp 6355 89
all 6356
imp 6357 89
* 1308 283
= 6208 6359
imp 6360 89
all 6361
imp 6362 89
+ 6359 1
= 6364 5
imp 6365 89
all 6366
imp 6367 89
imp 6368 6212
imp 6363 6369
* 561 6
spec 6345 6371 6346
spec 6370 571 6372
= 6215 6371
= 6193 1
imp 6375 6212
spec 110 6215 1191
spec 6376 6371 6377
= 1 6349
mulS 561 5
law 6380
refl 6371
law 6382
subst 6379 6371 6215 6381 6383
mp 6374 6378 6384
mp 6358 6373 6385
= 1060 563
imp 6387 89
all 6388
imp 6389 89
= 1309 1308
imp 6391 89
all 6392
imp 6393 89
= 6364 4654
imp 6395 89
all 6396
imp 6397 89
imp 4366 6398
imp 6394 6399
= 1678 1677
imp 6401 89
all 6402
imp 6403 89
* 1677 17
+ 6405 1
= 6406 4851
imp 6407 89
all 6408
imp 6409 89
imp 108 6410
imp 6404 6411
all 6412
= 1714 112
imp 6414 89
all 6415
imp 6416 89
* 1713 17
+ 6418 1
= 6419 148
imp 6420 89
all 6421
imp 6422 89
imp 108 6423
imp 6417 6424
all 6425
all 6426
spec 157 561 1191
spec 6427 561 6428
spec 6413 6 6429
spec 6400 1 6430
spec 92 561 1191
mp 6390 6431 6432
mp 186 6433 1191
mp 6354 6386 6434
mp 6321 6348 6435
= 572 572
spec 6315 17 1191
mp 6437 6438 6076
intro 6439
mp 6317 6436 6440
mp 6198 6312 6441
mp 6152 6192 6442
= 572 569
= 5969 1
imp 6445 6167
spec 110 572 1191
spec 6446 569 6447
= 1 5951
refl 569
law 6450
subst 6449 569 364 1191 6451
subst 6445 364 569 6452 1191
mp 6444 6448 6453
mp 6148 6443 6454
mp 6142 6143 6455
intro 6456
imp 204 89
spec 559 1 1191
spec 558 5 6459
mp 6458 6460 1191
mp 186 6457 6461
intro 6462
dne 6463
intro 6464
intro 6465
intro 6466
gen 6467
gen 6468
gen 6469
gen 6470
gen 6471
gen 6472
mp 582 6136 6473
intro 6474
imp 825 89
spec 210 1 1191
spec 209 5 6477
imp 272 264
spec 206 5 1191
spec 6479 1 6480
mp 200 6481 1191
mp 204 6478 6482
spec 4449 1 4450
subst 825 1 5 1191 3058
mp 104 6484 6485
mp 108 1191 6486
intro 6487
mp 6476 6483 6488
intro 6489
gen 6490
gen 6491
mp 560 6475 6492
intro 6493
+ 5 317
= 6495 127
spec 5329 317 1191
* 5 428
+ 17 6498
= 6499 1
= 25 42
spec 15 5 1191
spec 6501 317 6502
subst 6500 318 127 5915 6503
mp 6496 6497 6504
intro 6505
mp 5331 1191 6506
intro 6507
gen 6508
mp 321 5910 6509
intro 6510
dne 6511
intro 6512
gen 6513
gen 6514
gen 6515
gen 6516
mp 557 6494 6517
intro 6518
* 1147 1
* 5171 17
s 6521
= 6520 6522
imp 6523 89
all 6524
imp 6525 89
imp 3498 6526
all 6527
imp 6528 89
all 6529
imp 204 368
imp 229 6531
all 6532
* 6 512
s 6534
* 6535 1
* 2974 17
s 6537
= 6536 6538
imp 6539 89
all 6540
imp 6541 89
imp 423 6542
all 6543
imp 6544 89
all 6545
imp 6546 89
imp 6533 6547
imp 359 6548
spec 442 17 1191
spec 6549 5 6550
mp 493 6551 1191
mp 500 6552 1191
+ 5176 112
= 5 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 5780 6559
imp 6560 89
imp 699 4799
imp 683 6562
all 6563
all 6564
imp 6565 89
imp 6561 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
s 5912
* 427 364
+ 6573 17
* 6572 6574
+ 364 6575
= 6576 462
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 460 6581
imp 6582 89
* 5202 112
s 6584
* 5201 519
+ 6586 127
* 6585 6587
+ 519 6588
= 6589 521
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 518 6594
imp 6595 89
imp 528 6596
imp 511 6597
all 6598
all 6599
imp 6600 89
imp 6583 6601
imp 6602 89
s 308
* 302 127
+ 6605 5
* 6604 6606
+ 127 6607
spec 6569 6608 1191
= 25 427
imp 6610 89
all 6611
imp 6612 89
imp 121 4419
spec 175 5 1191
spec 6614 302 6615
= 128 427
imp 6617 89
all 6618
imp 6619 89
= 25 127
imp 6621 89
all 6622
imp 6623 89
imp 3419 121
imp 1058 6625
spec 4439 112 4440
spec 6626 302 6627
mp 6624 6628 1191
+ 997 1
= 6630 427
imp 6631 89
all 6632
imp 6633 89
= 128 997
imp 6635 89
all 6636
imp 6637 89
= 3411 2943
imp 6639 89
all 6640
imp 6641 89
+ 2943 1
= 6643 5
imp 6644 89
all 6645
imp 6646 89
imp 6647 3419
imp 6642 6648
= 4200 17
imp 6650 89
all 6651
imp 6652 89
imp 108 4204
imp 6653 6654
all 6655
spec 125 112 1191
spec 6656 2886 6657
spec 6649 302 6658
= 112 2886
imp 2646 3419
spec 110 112 1191
spec 6661 2886 6662
= 1 997
spec 56 112 1191
refl 2886
law 6666
subst 6664 2886 112 6665 6667
mp 6660 6663 6668
mp 6638 6659 6669
= 128 127
imp 6671 89
all 6672
imp 6673 89
= 6643 568
imp 6675 89
all 6676
imp 6677 89
imp 3419 6678
imp 4155 6679
= 216 563
imp 6681 89
all 6682
imp 6683 89
+ 1131 1
= 6685 4499
imp 6686 89
all 6687
imp 6688 89
imp 108 6689
imp 6684 6690
all 6691
= 6685 148
imp 6693 89
all 6694
imp 6695 89
imp 108 6696
imp 493 6697
all 6698
all 6699
spec 157 51 1191
spec 6700 168 6701
spec 6692 112 6702
spec 6680 112 6703
spec 220 17 1191
mp 4151 6704 6705
spec 92 112 1191
mp 6674 6706 6707
mp 6634 6670 6708
mp 6620 6629 6709
mp 6613 6616 6710
mp 460 1191 6711
* 1 6606
+ 6713 127
* 6714 303
+ 6715 5
= 6608 6716
spec 6578 6714 1191
s 470
* 6719 6574
+ 364 6720
* 1 6574
+ 6722 364
* 6723 428
+ 6724 17
= 6721 6725
s 5781
* 5170 512
+ 6728 5
* 6727 6729
+ 512 6730
* 1 6729
+ 6732 512
* 6733 5171
+ 6734 5
= 6731 6735
all 6736
s 5804
* 5201 17
+ 6739 5
* 6738 6740
+ 17 6741
* 1 6740
+ 6743 17
* 6744 5202
+ 6745 5
= 6742 6746
all 6747
all 6748
spec 455 302 1191
spec 6749 127 6750
spec 6737 5 6751
spec 6726 1 6752
mp 6717 6718 6753
intro 6754
mp 6580 6712 6755
intro 6756
mp 6583 1191 6757
= 5859 6588
imp 6759 89
all 6760
imp 6761 89
* 947 1
= 6763 5
imp 6764 89
all 6765
imp 6766 89
+ 690 5
= 6768 1047
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 1046 6773
imp 6774 89
imp 6767 6775
imp 1054 6776
+ 6728 112
* 6522 6778
= 169 3226
imp 6780 89
all 6781
imp 6782 89
+ 3231 17
= 929 6784
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 6783 6789
imp 6790 89
* 3226 1
= 6792 5
imp 6793 89
all 6794
imp 6795 89
+ 929 5
= 6797 6784
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6783 6802
imp 6803 89
imp 6796 6804
imp 6791 6805
all 6806
* 931 1
= 6808 5
imp 6809 89
all 6810
imp 6811 89
+ 936 5
= 6813 938
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 935 6818
imp 6819 89
imp 6812 6820
imp 945 6821
all 6822
all 6823
+ 887 5
= 6825 462
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 460 6830
imp 6831 89
imp 474 6832
imp 1528 6833
all 6834
all 6835
all 6836
spec 488 512 1191
spec 6837 364 6838
spec 6824 5 6839
spec 6807 1 6840
spec 6777 6779 6841
mp 528 6842 1191
= 5859 6585
imp 6844 89
all 6845
imp 6846 89
* 1308 519
s 6848
* 6849 127
s 6850
= 6763 6851
imp 6852 89
all 6853
imp 6854 89
* 6851 5
= 6763 6856
imp 6857 89
all 6858
imp 6859 89
imp 6855 6860
= 6792 17
imp 6862 89
all 6863
imp 6864 89
= 6792 69
imp 6866 89
all 6867
imp 6868 89
imp 6865 6869
all 6870
spec 249 1147 1191
spec 6871 6522 6872
spec 6861 6778 6873
* 6 519
s 6875
* 6876 1
= 6877 6851
imp 6878 89
all 6879
imp 6880 89
imp 3891 6881
spec 6882 5 1191
mp 511 6883 1191
mp 6847 6874 6884
mp 6762 6843 6885
intro 6886
intro 6887
gen 6888
gen 6889
mp 6600 6758 6890
intro 6891
mp 6603 6609 6892
intro 6893
mp 6571 1191 6894
intro 6895
gen 6896
mp 6530 6553 6897
intro 6898
dne 6899
intro 6900
intro 6901
intro 6902
gen 6903
gen 6904
gen 6905
gen 6906
mp 552 6519 6907
intro 6908
mp 460 1191 1191
intro 6910
intro 6911
mp 468 1191 6912
intro 6913
dne 6914
mp 460 1191 6915
mp 466 1191 1191
intro 6917
intro 6918
mp 468 1191 6919
intro 6920
dne 6921
+ 512 17
= 6923 6554
imp 6924 89
all 6925
imp 6926 89
= 5781 17
imp 6928 89
all 6929
+ 519 112
+ 5207 127
= 6931 6932
imp 6933 89
all 6934
imp 6935 89
* 8 5171
+ 6937 112
= 6923 6938
spec 6934 8 1191
* 18 5202
+ 6941 127
= 1025 6942
* 5 5171
+ 6944 112
= 1 519
refl 512
law 6947
subst 6946 512 6945 1191 6948
* 17 5202
+ 6950 127
+ 6951 1
= 6952 6942
* 5202 5
= 1 6954
refl 5781
law 6956
subst 6955 5781 17 1191 6957
subst 781 17 5781 6958 3549
+ 6951 6954
= 6960 1
* 127 364
* 1 6962
* 5 6962
* 5 364
+ 6965 112
+ 6964 6966
+ 5 6967
+ 4392 6968
+ 6963 6969
+ 1 6970
= 1 6942
= 6942 1
+ 6964 6965
+ 5 6974
+ 4392 6975
+ 6963 6976
+ 1 6977
+ 6978 112
* 364 512
* 5 6980
* 5 512
* 17 6980
* 17 512
+ 6983 6984
+ 17 6985
+ 6982 6986
+ 6981 6987
+ 5 6988
+ 6989 127
= 6990 1
+ 6977 112
+ 1 6992
+ 6988 127
+ 5 6994
= 6995 8
= 6994 1
+ 6976 112
+ 6963 6998
+ 6987 127
+ 6981 7000
+ 6981 1
= 7001 7002
= 7000 1
+ 6975 112
+ 4392 7005
+ 6986 127
+ 6982 7007
+ 6982 1
= 7008 7009
= 7007 1
+ 6974 112
+ 5 7012
+ 6985 127
+ 17 7014
= 7015 25
+ 6985 1
+ 6984 1
+ 6983 7018
= 7017 7019
* 512 519
* 112 7021
+ 7022 5
+ 7023 1
+ 7022 8
= 7024 7025
all 7026
spec 23 6964 1191
spec 7027 6965 7028
spec 7020 112 7029
refl 7013
law 7031
subst 7016 7012 6967 7030 7032
+ 6986 1
+ 17 7017
= 7034 7035
+ 112 8
= 159 7037
all 7038
spec 23 5 1191
spec 7039 6974 7040
spec 7036 112 7041
subst 7011 7013 6968 7033 7042
refl 7006
law 7044
subst 7010 7005 6968 7043 7045
+ 6987 1
+ 6982 7034
= 7047 7048
* 17 519
+ 7050 5
+ 7051 1
+ 7050 8
= 7052 7053
all 7054
spec 23 4392 1191
spec 7055 6975 7056
spec 7049 112 7057
subst 7004 7006 6969 7046 7058
refl 6999
law 7060
subst 7003 6998 6969 7059 7061
+ 6988 1
+ 6981 7047
= 7063 7064
* 17 7021
+ 7066 5
+ 7067 1
+ 7066 8
= 7068 7069
all 7070
spec 23 6963 1191
spec 7071 6976 7072
spec 7065 112 7073
subst 6997 6999 6970 7062 7074
refl 6993
law 7076
subst 6996 6992 6970 7075 7077
+ 6989 1
+ 5 7063
= 7079 7080
spec 22 6977 1881
spec 7081 112 7082
subst 6991 6993 6971 7078 7083
= 6942 1798
= 6941 1
+ 6962 364
+ 51 7087
* 13 7088
+ 6980 512
+ 51 7090
* 904 7091
= 7092 1
+ 6963 4392
+ 1 7094
+ 7095 6975
+ 6981 6982
+ 5 7097
+ 7098 6986
= 7099 1
+ 7094 6975
+ 1 7101
+ 7097 6986
+ 5 7103
= 7104 8
+ 7097 1
+ 6981 7009
= 7106 7107
spec 7071 4392 7072
spec 7108 6975 7109
refl 7102
law 7111
subst 7105 7101 6977 7110 7112
+ 7098 1
+ 5 7106
= 7114 7115
spec 22 7094 1881
spec 7116 6975 7117
subst 7100 7102 6978 7113 7118
* 1 7088
* 5 7088
+ 7120 7121
* 5 7091
* 17 7091
+ 7123 7124
= 7125 1
+ 7095 7121
+ 7098 7124
= 7128 7114
= 7124 1
* 5 7087
+ 3686 7131
* 17 7090
+ 3690 7133
= 7134 1
+ 5 7131
+ 17 7133
= 7137 25
+ 6980 1
* 17 7139
+ 6983 70
= 7140 7141
* 112 8
+ 148 238
= 7143 7144
all 7145
spec 74 5 1191
spec 7146 6962 7147
spec 7142 364 7148
refl 7136
law 7150
subst 7138 7131 6974 7149 7151
+ 1 7133
= 7134 7153
refl 7132
law 7155
subst 7154 3686 5 3696 7156
subst 7135 7136 6975 7152 7157
* 17 216
+ 3690 70
= 7159 7160
spec 7146 51 7147
spec 7161 7087 7162
subst 7130 7132 6975 7158 7163
refl 7127
law 7165
subst 7129 7121 6975 7164 7166
+ 1 7124
= 7125 7168
= 7123 1
* 1 7087
+ 52 7171
* 5 7090
+ 3686 7173
= 7174 1
+ 1 7171
+ 5 7173
= 7177 8
* 5 7139
+ 6981 59
= 7179 7180
spec 74 1 1191
spec 73 6962 7182
spec 7181 364 7183
refl 7176
law 7185
subst 7178 7171 7094 7184 7186
+ 1 7173
= 7174 7188
spec 53 1 1191
refl 7172
law 7191
subst 7189 52 1 7190 7192
subst 7175 7176 7095 7187 7193
* 5 216
+ 3686 59
= 7195 7196
spec 73 51 7182
spec 7197 7087 7198
subst 7170 7172 7095 7194 7199
refl 7122
law 7201
subst 7169 7120 7095 7200 7202
subst 7126 7127 7096 7167 7203
* 904 1
+ 59 70
= 7205 7206
spec 80 1 1191
spec 79 5 7208
spec 7207 7088 7209
subst 7093 7122 7096 7204 7210
subst 7093 7096 6978 7119 7211
* 13 5171
* 904 5202
= 7214 7205
= 5202 1
+ 7087 51
+ 7090 51
= 7218 1
+ 51 364
+ 6962 7220
+ 6980 216
+ 51 7139
= 7222 7223
+ 7021 8
+ 7021 1
+ 5 7226
= 7225 7227
all 7228
spec 34 6962 1191
spec 7229 51 7230
spec 7224 364 7231
+ 364 51
+ 6962 7233
+ 512 51
+ 6980 7235
= 7236 7139
+ 1 512
= 4200 7238
spec 15 364 1191
spec 7239 51 7240
refl 7234
law 7242
subst 7237 7233 7220 7241 7243
+ 7090 1
+ 6980 4200
= 7245 7246
+ 7021 5
+ 7248 1
= 7249 7225
all 7250
spec 23 6962 1191
spec 7251 364 7252
spec 7247 51 7253
subst 7219 7234 7221 7244 7254
subst 7219 7221 7088 7232 7255
s 7087
= 1 7218
+ 7087 0
s 7259
+ 7090 0
s 7261
= 7262 193
add0 7087
law 7264
refl 7260
law 7266
subst 7263 7259 7087 7265 7267
addS 7087 0
law 7269
subst 7219 7260 7257 7268 7270
refl 7217
law 7272
subst 7258 7217 7257 7271 7273
= 5202 193
= 5201 1
+ 51 127
* 7277 364
* 7220 512
= 7279 1
+ 364 6962
spec 7239 6962 7240
+ 2943 6962
+ 1237 6980
+ 1 6980
= 7284 7285
spec 56 364 1191
refl 7283
law 7288
subst 7286 2943 364 7287 7289
* 7220 1
* 364 1
+ 55 7292
= 7291 7293
+ 51 5
* 7295 1
+ 55 59
= 7296 7297
all 7298
spec 80 51 1191
spec 7299 127 7300
spec 7294 364 7301
subst 7280 7283 7281 7290 7302
subst 7280 7281 7087 7282 7303
* 1 512
= 5201 7305
= 563 1
+ 127 51
= 3411 4325
spec 15 127 1191
spec 7309 51 7310
= 1 7233
= 7233 1
+ 127 0
s 7314
+ 364 0
s 7316
= 7317 193
add0 127
law 7319
refl 7315
law 7321
subst 7318 7314 127 7320 7322
addS 127 0
law 7324
subst 7313 7315 561 7323 7325
refl 7308
law 7327
subst 7312 7308 561 7326 7328
subst 7307 7308 7277 7311 7329
refl 5170
law 7331
subst 7306 561 7277 7330 7332
subst 7276 7278 7087 7304 7333
refl 5171
law 7335
subst 7275 5170 7087 7334 7336
subst 7216 7257 7217 7274 7337
subst 7216 7217 7088 7256 7338
refl 7213
law 7340
subst 7215 5171 7088 7339 7341
= 6941 5207
spec 6501 1 6502
refl 6937
law 7345
subst 7343 8 13 7344 7346
subst 7086 7213 7089 7342 7347
subst 7086 7089 6978 7212 7348
refl 6938
law 7350
subst 7085 6937 6978 7349 7351
subst 6973 6979 6971 7084 7352
subst 6972 6938 6971 7353 7351
+ 6968 7095
+ 6984 127
+ 6983 7356
+ 17 7357
+ 7358 7098
= 7359 1
+ 4392 6967
+ 6963 7361
+ 1 7362
+ 5 7363
+ 6982 7357
+ 6981 7365
+ 5 7366
+ 17 7367
= 7368 1
+ 5 7362
+ 1 7370
+ 17 7366
+ 5 7372
= 7373 8
= 7372 1
+ 5 7361
+ 6963 7376
+ 17 7365
+ 6981 7378
= 7379 7002
+ 17 7009
+ 6982 25
= 7381 7382
= 7037 1879
all 7384
spec 34 5 1191
spec 7385 4392 7386
spec 7383 6967 7387
refl 7377
law 7389
subst 7380 7376 6969 7388 7390
+ 17 7002
+ 6981 25
= 7392 7393
spec 7385 6963 7386
spec 7394 7361 7395
subst 7375 7377 6970 7391 7396
refl 7371
law 7398
subst 7374 7370 6970 7397 7399
spec 7385 1 7386
spec 32 7362 7401
subst 7369 7371 6971 7400 7402
+ 6967 7095
+ 5 7404
+ 7357 7098
+ 17 7406
= 7407 25
= 7406 1
+ 4392 6966
+ 6963 7410
+ 1 7411
+ 6964 7412
+ 6982 7356
+ 6981 7414
+ 5 7415
+ 6983 7416
= 7417 1
+ 6964 7411
+ 1 7419
+ 6983 7415
+ 5 7421
= 7422 8
= 7421 1
+ 6964 7410
+ 6963 7425
+ 6983 7414
+ 6981 7427
= 7428 7002
+ 6983 7009
+ 6983 1
+ 6982 7431
= 7430 7432
+ 7022 1
+ 5 7434
= 7025 7435
all 7436
spec 34 6964 1191
spec 7437 4392 7438
spec 7433 6966 7439
refl 7426
law 7441
subst 7429 7425 7361 7440 7442
+ 6983 7002
+ 6981 7431
= 7444 7445
spec 7437 6963 7438
spec 7446 7410 7447
subst 7424 7426 7362 7443 7448
refl 7420
law 7450
subst 7423 7419 7362 7449 7451
+ 6983 8
+ 5 7431
= 7453 7454
spec 7437 1 7438
spec 7455 7411 7456
subst 7418 7420 7363 7452 7457
+ 6966 7095
+ 6964 7459
+ 7356 7098
+ 6983 7461
= 7462 7431
= 7461 1
+ 4392 112
+ 6963 7465
+ 1 7466
+ 6965 7467
+ 6982 127
+ 6981 7469
+ 5 7470
+ 6984 7471
= 7472 1
+ 6965 7466
+ 1 7474
+ 6984 7470
+ 5 7476
= 7477 8
= 7476 1
+ 6965 7465
+ 6963 7480
+ 6984 7469
+ 6981 7482
= 7483 7002
+ 6984 7009
+ 6982 7018
= 7485 7486
* 112 519
+ 7488 8
+ 7488 1
+ 5 7490
= 7489 7491
all 7492
spec 34 6965 1191
spec 7493 4392 7494
spec 7487 112 7495
refl 7481
law 7497
subst 7484 7480 7410 7496 7498
+ 6984 7002
+ 6981 7018
= 7500 7501
spec 7493 6963 7494
spec 7502 7465 7503
subst 7479 7481 7411 7499 7504
refl 7475
law 7506
subst 7478 7474 7411 7505 7507
+ 6984 8
+ 5 7018
= 7509 7510
spec 7493 1 7494
spec 7511 7466 7512
subst 7473 7475 7412 7508 7513
+ 112 7095
+ 6965 7515
+ 127 7098
+ 6984 7517
= 7518 7018
= 7517 1
+ 112 7094
+ 1 7521
+ 127 7097
+ 5 7523
= 7524 8
= 7523 1
+ 112 4392
+ 6963 7527
+ 127 6982
+ 6981 7529
= 7530 7002
= 128 1798
spec 15 112 1191
spec 7532 4392 7533
refl 7528
law 7535
subst 7531 7527 7465 7534 7536
+ 127 7002
+ 6981 128
= 7538 7539
+ 364 8
+ 5 3411
= 7541 7542
all 7543
spec 34 112 1191
spec 7544 6963 7545
spec 7540 4392 7546
subst 7526 7528 7466 7537 7547
refl 7522
law 7549
subst 7525 7521 7466 7548 7550
+ 127 8
+ 5 128
= 7552 7553
spec 7544 1 7545
spec 7554 7094 7555
subst 7520 7522 7467 7551 7556
refl 7516
law 7558
subst 7519 7515 7467 7557 7559
+ 7356 1
+ 6984 128
= 7561 7562
+ 7488 5
+ 7564 1
= 7565 7489
all 7566
spec 23 6965 1191
spec 7567 112 7568
spec 7563 7095 7569
subst 7464 7516 7468 7560 7570
subst 7464 7468 7412 7514 7571
refl 7460
law 7573
subst 7463 7459 7412 7572 7574
+ 7357 1
+ 6983 7561
= 7576 7577
spec 7027 6966 7028
spec 7578 7095 7579
subst 7409 7460 7413 7575 7580
subst 7409 7413 7363 7458 7581
refl 7405
law 7583
subst 7408 7404 7363 7582 7584
+ 7358 1
+ 17 7576
= 7586 7587
spec 7039 6967 7040
spec 7588 7095 7589
subst 7360 7405 7364 7585 7590
subst 7360 7364 6971 7403 7591
+ 6968 5781
+ 7358 6954
= 7594 7586
= 6954 1
* 7088 1
* 7091 5
= 7598 1
* 7087 1
+ 55 7600
* 51 5
* 7090 5
+ 7602 7603
= 7604 1
+ 1 7600
+ 5 7603
= 7607 8
= 7603 1
* 6962 1
+ 7610 7292
* 6980 5
+ 7612 3917
= 7613 1
+ 6963 7292
+ 6981 3917
= 7616 7002
* 512 1
= 7618 7305
spec 66 364 1191
spec 7619 1 7620
refl 7615
law 7622
subst 7617 7292 4392 7621 7623
+ 1 3917
= 7613 7625
= 7612 1
* 127 4392
* 364 6982
= 7629 1
* 1 127
* 7631 364
* 6965 1
* 5 7292
= 7633 7634
spec 86 1 1191
spec 85 127 7636
spec 7635 364 7637
* 3481 364
* 3892 512
= 7640 7305
= 7292 4392
spec 66 127 1191
spec 7642 1 7643
refl 7639
law 7645
subst 7641 3481 7631 7644 7646
= 1 7640
* 3892 1
* 364 59
= 7649 7650
* 3917 1
* 512 59
= 7652 7653
all 7654
spec 86 127 1191
spec 7655 1 7656
spec 7651 364 7657
subst 7648 7639 7628 7658 7646
subst 7630 7639 7632 7647 7659
subst 7630 7632 6963 7638 7660
* 127 7292
* 364 3917
= 7663 7292
refl 7662
law 7665
subst 7664 7292 4392 7621 7666
* 6980 1
* 364 7618
= 7668 7669
spec 7655 364 7656
spec 7670 1 7671
subst 7627 7662 7628 7667 7672
subst 7627 7628 6963 7661 7673
refl 7611
law 7675
subst 7626 7610 6963 7674 7676
subst 7614 7615 7094 7624 7677
* 7090 1
+ 7668 7618
= 7679 7680
* 7248 1
* 7021 1
+ 7683 59
= 7682 7684
all 7685
spec 80 6962 1191
spec 7686 364 7687
spec 7681 1 7688
subst 7609 7611 7094 7678 7689
refl 7606
law 7691
subst 7608 7600 7094 7690 7692
+ 1 7603
= 7604 7694
spec 56 1 1191
refl 7601
law 7697
subst 7695 55 1 7696 7698
subst 7605 7606 7095 7693 7699
* 7091 1
+ 55 7679
= 7701 7702
spec 7299 7087 7300
spec 7703 1 7704
subst 7599 7601 7095 7700 7705
= 6954 64
subst 7707 5171 7088 7339 6957
subst 7596 7597 7095 7706 7708
refl 7593
law 7710
subst 7595 5781 7095 7709 7711
+ 1 6954
= 6960 7713
= 6951 1
= 6951 1798
= 6950 1
= 6950 70
refl 6944
law 7719
subst 7718 5171 7088 7339 7720
subst 7717 7121 6975 7164 7721
refl 6945
law 7723
subst 7716 6944 6975 7722 7724
subst 7715 7005 6968 7043 7725
+ 6945 5781
refl 7727
law 7728
subst 7714 6945 6968 7726 7729
subst 6961 7593 7355 7712 7730
subst 6961 7355 6971 7592 7731
subst 6961 6971 6938 7354 7732
subst 6953 5781 17 6959 7733
subst 6943 6945 512 6949 7734
mp 6939 6940 7735
intro 7736
mp 6936 1191 7737
intro 7738
gen 7739
mp 6930 1191 7740
intro 7741
dne 7742
mp 6927 1191 7743
intro 7744
gen 7745
mp 465 6922 7746
intro 7747
dne 7748
mp 479 6916 7749
intro 7750
intro 7751
intro 7752
gen 7753
gen 7754
gen 7755
gen 7756
gen 7757
mp 489 6909 7758
intro 7759
* 666 734
+ 112 7761
= 7762 1
* 5 112
* 1 7764
* 17 112
* 1 7766
* 112 112
* 17 7768
* 1 7769
+ 17 7766
+ 5 7771
+ 7770 7772
+ 7767 7773
+ 7765 7774
+ 64 7775
* 5 734
+ 7777 112
* 7778 561
+ 7779 17
= 1 7780
= 7780 1
+ 7770 7771
+ 7767 7783
+ 7765 7784
+ 64 7785
+ 7786 5
* 5 17
* 17 127
* 5 7789
* 112 127
* 5 7791
* 127 127
* 112 7793
* 5 7794
+ 112 7791
+ 7795 7796
+ 7792 7797
+ 7790 7798
+ 7788 7799
+ 7800 17
= 7801 1
+ 7785 5
+ 64 7803
+ 7799 17
+ 7788 7805
+ 7788 1
= 7806 7807
= 7805 1
+ 7784 5
+ 7765 7810
+ 7798 17
+ 7790 7812
+ 7790 1
= 7813 7814
= 7812 1
+ 7783 5
+ 7767 7817
+ 7797 17
+ 7792 7819
+ 7792 1
= 7820 7821
= 7819 1
+ 7771 5
+ 7770 7824
+ 7796 17
+ 7795 7826
+ 7795 1
= 7827 7828
= 7826 1
+ 5 7766
+ 17 7831
+ 112 25
+ 17 113
= 7833 7834
all 7554
spec 34 17 1191
spec 7836 5 7837
spec 7835 7766 7838
+ 7766 5
+ 17 7840
+ 7791 17
+ 112 7842
= 7843 113
+ 7791 1
+ 1 7791
= 7845 7846
spec 15 7766 1191
spec 7847 5 7848
refl 7841
law 7850
subst 7844 7840 7831 7849 7851
+ 7796 1
+ 112 7845
= 7853 7854
+ 4641 1
= 7856 7552
all 7857
spec 23 17 1191
spec 7858 7766 7859
spec 7855 5 7860
subst 7830 7841 7832 7852 7861
subst 7830 7832 7772 7839 7862
refl 7825
law 7864
subst 7829 7824 7772 7863 7865
+ 7797 1
+ 7795 7853
= 7867 7868
* 364 364
* 127 7870
* 17 7871
+ 7872 5
+ 7873 1
+ 7872 8
= 7874 7875
all 7876
spec 23 7770 1191
spec 7877 7771 7878
spec 7869 5 7879
subst 7823 7825 7773 7866 7880
refl 7818
law 7882
subst 7822 7817 7773 7881 7883
+ 7798 1
+ 7792 7867
= 7885 7886
* 17 6962
+ 7888 5
+ 7889 1
+ 7888 8
= 7890 7891
all 7892
spec 23 7767 1191
spec 7893 7783 7894
spec 7887 5 7895
subst 7816 7818 7774 7884 7896
refl 7811
law 7898
subst 7815 7810 7774 7897 7899
+ 7799 1
+ 7790 7885
= 7901 7902
* 112 364
* 17 7904
+ 7905 5
+ 7906 1
+ 7905 8
= 7907 7908
all 7909
spec 23 7765 1191
spec 7910 7784 7911
spec 7903 5 7912
subst 7809 7811 7775 7900 7913
refl 7804
law 7915
subst 7808 7803 7775 7914 7916
+ 7800 1
+ 7788 7901
= 7918 7919
+ 7840 1
+ 7766 8
= 7921 7922
all 7923
spec 23 64 1191
spec 7924 7785 7925
spec 7920 5 7926
subst 7802 7804 7776 7917 7927
= 7780 42
= 7779 1
+ 7767 17
+ 64 7931
+ 51 112
* 7932 7933
+ 7792 112
+ 7788 7935
* 7936 7277
= 7937 1
+ 64 7765
+ 7939 7784
+ 7788 7790
+ 7941 1
+ 7788 7814
= 7942 7943
spec 7924 7765 7925
spec 7944 7784 7945
* 64 7933
* 7931 7933
+ 7947 7948
* 7788 7277
* 7935 7277
+ 7950 7951
= 7952 1
+ 7939 7948
+ 7941 7951
= 7955 7942
= 7951 1
+ 7767 7770
+ 7958 7771
+ 7792 7795
+ 7960 1
+ 7792 7828
= 7961 7962
spec 7893 7770 7894
spec 7963 7771 7964
* 7767 7933
* 17 7933
+ 7966 7967
* 7792 7277
* 112 7277
+ 7969 7970
= 7971 1
+ 7958 7967
+ 7960 7970
= 7974 7961
= 7970 1
+ 3690 7766
* 112 51
+ 7978 7791
= 7979 7846
spec 53 17 1191
refl 7977
law 7982
subst 7980 3690 17 7981 7983
* 112 216
+ 7978 238
= 7985 7986
* 127 8
+ 743 3481
= 7988 7989
all 7990
spec 74 17 1191
spec 7991 51 7992
spec 7987 112 7993
subst 7976 7977 7771 7984 7994
refl 7973
law 7996
subst 7975 7967 7771 7995 7997
+ 1 7970
= 7971 7999
= 7969 1
* 7767 51
* 7767 112
+ 8002 8003
* 7792 51
* 7792 127
+ 8005 8006
= 8007 1
+ 7767 8003
+ 7792 8006
= 8010 7821
= 8006 1
* 7766 112
* 1 8013
* 7791 127
* 5 8015
= 8016 59
* 7791 1
* 112 3481
= 8018 8019
* 743 1
* 127 59
= 8021 8022
all 8023
spec 86 17 1191
spec 8024 112 8025
spec 8020 112 8026
refl 8014
law 8028
subst 8017 8013 7769 8027 8029
* 7792 1
* 5 8018
= 8031 8032
spec 85 7766 7636
spec 8033 112 8034
subst 8012 8014 7770 8030 8035
refl 8009
law 8037
subst 8011 8003 7770 8036 8038
+ 1 8006
= 8007 8040
spec 53 7767 1191
refl 8004
law 8043
subst 8041 8002 7767 8042 8044
subst 8008 8009 7958 8039 8045
* 7792 216
+ 8005 8031
= 8047 8048
* 7888 8
* 7888 5
* 7888 1
+ 8051 8052
= 8050 8053
all 8054
spec 74 7767 1191
spec 8055 51 8056
spec 8049 112 8057
subst 8001 8004 7958 8046 8058
refl 7968
law 8060
subst 8000 7966 7958 8059 8061
subst 7972 7973 7959 7998 8062
* 7935 1
+ 8031 238
= 8064 8065
* 7889 1
+ 8052 59
= 8067 8068
all 8069
spec 80 7767 1191
spec 8070 17 8071
spec 8066 7933 8072
subst 7957 7968 7959 8063 8073
subst 7957 7959 7784 7965 8074
refl 7954
law 8076
subst 7956 7948 7784 8075 8077
+ 1 7951
= 7952 8079
= 7950 1
* 64 51
* 64 112
+ 8082 8083
* 7788 51
* 7788 127
+ 8085 8086
= 8087 1
+ 64 8083
+ 7788 8086
= 8090 7807
* 7788 1
* 5 70
= 8092 8093
spec 85 5 7636
spec 8094 112 8095
refl 8089
law 8097
subst 8091 8083 7765 8096 8098
+ 1 8086
= 8087 8100
spec 53 64 1191
refl 8084
law 8103
subst 8101 8082 64 8102 8104
subst 8088 8089 7939 8099 8105
* 7788 216
+ 8085 8092
= 8107 8108
* 7766 8
* 7766 5
* 7766 1
+ 8111 8112
= 8110 8113
all 8114
spec 74 64 1191
spec 8115 51 8116
spec 8109 112 8117
subst 8081 8084 7939 8106 8118
refl 7949
law 8120
subst 8080 7947 7939 8119 8121
subst 7953 7954 7940 8078 8122
* 7936 1
+ 8092 8064
= 8124 8125
* 7840 1
+ 8112 59
= 8127 8128
all 8129
spec 80 64 1191
spec 8130 7931 8131
spec 8126 7933 8132
subst 7938 7949 7940 8123 8133
subst 7938 7940 7786 7946 8134
* 7932 283
* 7936 561
= 8137 8124
= 561 1
+ 112 51
spec 7532 51 7533
= 1 7308
= 7308 1
s 3823
= 7315 193
add0 112
law 8146
refl 8144
law 8148
subst 8145 3823 112 8147 8149
addS 112 0
law 8151
subst 8143 8144 283 8150 8152
refl 8140
law 8154
subst 8142 8140 283 8153 8155
subst 8139 8140 7933 8141 8156
refl 8136
law 8158
subst 8138 283 7933 8157 8159
* 1 561
= 7779 8161
= 7778 1
+ 64 7767
+ 8164 17
+ 7788 7792
+ 8166 1
+ 7788 7821
= 8167 8168
spec 7924 7767 7925
spec 8169 17 8170
= 7778 1025
= 7777 1
* 1 7831
* 5 25
+ 7788 59
= 8175 8176
spec 73 5 7182
spec 8177 7766 8178
= 7777 59
= 734 1
= 734 42
= 3481 7631
spec 66 112 1191
spec 8183 17 8184
refl 445
law 8186
subst 8182 348 7766 8185 8187
subst 8181 7840 7831 7849 8188
refl 448
law 8190
subst 8180 445 7831 8189 8191
subst 8173 8174 8164 8179 8192
refl 449
law 8194
subst 8172 448 8164 8193 8195
subst 8163 8165 7932 8171 8196
refl 450
law 8198
subst 8162 449 7932 8197 8199
subst 7930 8136 7934 8160 8200
subst 7930 7934 7786 8135 8201
refl 451
law 8203
subst 7929 450 7786 8202 8204
subst 7782 7787 7776 7928 8205
subst 7781 451 7776 8206 8204
+ 7770 7831
+ 7767 8208
+ 7765 8209
+ 64 8210
+ 17 8211
+ 17 7791
+ 7795 8213
+ 7792 8214
+ 7790 8215
+ 7788 8216
+ 112 8217
= 8218 1
+ 17 8210
+ 64 8220
+ 112 8216
+ 7788 8222
= 8223 7807
= 8222 1
+ 17 8209
+ 7765 8226
+ 112 8215
+ 7790 8228
= 8229 7814
= 8228 1
+ 17 8208
+ 7767 8232
+ 112 8214
+ 7792 8234
= 8235 7821
= 8234 1
+ 7770 7832
+ 112 8213
+ 7795 8239
= 8240 7828
refl 8238
law 8242
subst 8241 7832 7772 7839 8243
+ 112 7828
+ 7795 113
= 8245 8246
spec 7836 7770 7837
spec 8247 7831 8248
subst 8237 8238 7773 8244 8249
refl 8233
law 8251
subst 8236 8232 7773 8250 8252
+ 112 7821
+ 7792 113
= 8254 8255
spec 7836 7767 7837
spec 8256 8208 8257
subst 8231 8233 7774 8253 8258
refl 8227
law 8260
subst 8230 8226 7774 8259 8261
+ 112 7814
+ 7790 113
= 8263 8264
spec 7836 7765 7837
spec 8265 8209 8266
subst 8225 8227 7775 8262 8267
refl 8221
law 8269
subst 8224 8220 7775 8268 8270
+ 112 7807
+ 7788 113
= 8272 8273
spec 7836 64 7837
spec 8274 8210 8275
subst 8219 8221 7776 8271 8276
= 7762 113
= 7761 1
+ 1 4367
+ 51 8280
* 8281 7831
* 5 127
+ 5 8283
+ 51 8284
* 8285 8213
= 8286 1
+ 7765 7958
+ 64 8288
+ 7831 8289
+ 7790 7960
+ 7788 8291
+ 8213 8292
= 8293 1
+ 7770 7766
+ 7767 8295
+ 7765 8296
+ 64 8297
+ 5 8298
+ 7795 7791
+ 7792 8300
+ 7790 8301
+ 7788 8302
+ 17 8303
= 8304 1
+ 5 8297
+ 64 8306
+ 17 8302
+ 7788 8308
= 8309 7807
= 8308 1
+ 5 8296
+ 7765 8312
+ 17 8301
+ 7790 8314
= 8315 7814
= 8314 1
+ 5 8295
+ 7767 8318
+ 17 8300
+ 7792 8320
= 8321 7821
+ 17 7828
+ 7795 25
= 8323 8324
spec 7385 7770 7386
spec 8325 7766 8326
refl 8319
law 8328
subst 8322 8318 8208 8327 8329
+ 17 7821
+ 7792 25
= 8331 8332
spec 7385 7767 7386
spec 8333 8295 8334
subst 8317 8319 8209 8330 8335
refl 8313
law 8337
subst 8316 8312 8209 8336 8338
+ 17 7814
+ 7790 25
= 8340 8341
spec 7385 7765 7386
spec 8342 8296 8343
subst 8311 8313 8210 8339 8344
refl 8307
law 8346
subst 8310 8306 8210 8345 8347
+ 17 7807
+ 7788 25
= 8349 8350
spec 7385 64 7386
spec 8351 8297 8352
subst 8305 8307 8211 8348 8353
+ 7766 8289
+ 5 8355
+ 7791 8292
+ 17 8357
= 8358 25
= 8357 1
+ 7766 8288
+ 64 8361
+ 7791 8291
+ 7788 8363
= 8364 7807
= 8363 1
+ 7766 7958
+ 7765 8367
+ 7791 7960
+ 7790 8369
= 8370 7814
= 8369 1
+ 7766 7770
+ 7767 8373
+ 7791 7795
+ 7792 8375
= 8376 7821
spec 7847 7770 7848
refl 8374
law 8379
subst 8377 8373 8295 8378 8380
+ 7791 7821
+ 7792 7845
= 8382 8383
+ 6962 8
+ 6962 1
+ 5 8386
= 8385 8387
all 8388
spec 34 7766 1191
spec 8389 7767 8390
spec 8384 7770 8391
subst 8372 8374 8296 8381 8392
refl 8368
law 8394
subst 8371 8367 8296 8393 8395
+ 7791 7814
+ 7790 7845
= 8397 8398
spec 8389 7765 8390
spec 8399 7958 8400
subst 8366 8368 8297 8396 8401
refl 8362
law 8403
subst 8365 8361 8297 8402 8404
+ 7791 7807
+ 7788 7845
= 8406 8407
spec 8389 64 8390
spec 8408 8288 8409
subst 8360 8362 8298 8405 8410
refl 8356
law 8412
subst 8359 8355 8298 8411 8413
+ 8213 1
+ 17 7845
= 8415 8416
spec 7039 7766 7040
spec 8417 8289 8418
subst 8294 8356 8299 8414 8419
subst 8294 8299 8211 8354 8420
* 51 7831
* 8280 7831
+ 8422 8423
* 51 8213
* 8284 8213
+ 8425 8426
= 8427 1
+ 7831 8423
+ 8213 8426
= 8430 8415
= 8426 1
+ 7765 7770
+ 8164 8433
+ 7790 7795
+ 8166 8435
= 8436 1
+ 7767 8433
+ 64 8438
+ 7792 8435
+ 7788 8440
= 8441 7807
+ 7792 7814
+ 7790 7821
= 8443 8444
+ 7888 1
+ 5 8446
= 7891 8447
all 8448
spec 34 7767 1191
spec 8449 7765 8450
spec 8445 7770 8451
refl 8439
law 8453
subst 8442 8438 8288 8452 8454
spec 8169 8433 8170
subst 8437 8439 8289 8455 8456
* 4367 7831
+ 8174 8458
* 5 8213
* 8283 8213
+ 8460 8461
= 8462 1
+ 8164 8458
+ 8166 8461
= 8465 8167
= 8461 1
* 4367 5
* 4367 7766
+ 8468 8469
* 8283 17
* 8283 7791
+ 8471 8472
= 8473 1
+ 7765 8469
+ 7790 8472
= 8476 7814
= 8472 1
* 112 7766
* 1 8479
* 127 7791
* 5 8481
= 8482 59
= 8481 1
* 348 112
* 733 127
= 8486 7631
refl 8485
law 8488
subst 8487 348 7766 8185 8489
= 1 8486
* 733 1
* 127 238
= 8492 8493
all 7651
spec 86 112 1191
spec 8495 17 8496
spec 8494 112 8497
subst 8491 8485 8479 8498 8489
subst 8484 8485 8013 8490 8499
subst 8484 8013 7769 8027 8500
refl 8480
law 8502
subst 8483 8479 7769 8501 8503
* 8283 1
* 5 3481
= 8505 8506
spec 85 112 7636
spec 8507 7766 8508
subst 8478 8480 7770 8504 8509
refl 8475
law 8511
subst 8477 8469 7770 8510 8512
+ 1 8472
= 8473 8514
= 8471 1
* 1 148
* 5 146
= 8518 59
spec 8183 5 8184
refl 8517
law 8521
subst 8519 148 7764 8520 8522
spec 8507 5 8508
subst 8516 8517 7765 8523 8524
refl 8470
law 8526
subst 8515 8468 7765 8525 8527
subst 8474 8475 8433 8513 8528
* 8283 25
+ 8471 8505
= 8530 8531
* 17 364
* 8533 8
* 8533 5
* 8533 1
+ 8535 8536
= 8534 8537
all 8538
spec 74 4367 1191
spec 8539 5 8540
spec 8532 7766 8541
subst 8467 8470 8433 8529 8542
refl 8464
law 8544
subst 8466 8458 8433 8543 8545
+ 1 8461
= 8462 8547
refl 8459
law 8549
subst 8548 8174 8164 8179 8550
subst 8463 8464 8434 8546 8551
* 8284 1
+ 59 8505
= 8553 8554
spec 79 4367 7208
spec 8555 7831 8556
subst 8432 8459 8434 8552 8557
subst 8432 8434 8289 8457 8558
refl 8429
law 8560
subst 8431 8423 8289 8559 8561
+ 1 8426
= 8427 8563
= 8425 1
* 51 7766
+ 7602 8566
* 51 7791
+ 1131 8568
= 8569 1
+ 5 8566
+ 17 8568
= 8572 25
spec 56 7766 1191
refl 8571
law 8575
subst 8573 8566 7766 8574 8576
+ 1 8568
= 8569 8578
spec 56 5 1191
refl 8567
law 8581
subst 8579 7602 5 8580 8582
subst 8570 8571 7831 8577 8583
* 51 25
+ 1131 55
= 8585 8586
* 51 8
+ 7602 55
= 8588 8589
all 8590
spec 74 51 1191
spec 8591 5 8592
spec 8587 7766 8593
subst 8565 8567 7831 8584 8594
refl 8424
law 8596
subst 8564 8422 7831 8595 8597
subst 8428 8429 8290 8562 8598
* 8285 1
+ 55 8553
= 8600 8601
spec 7299 8280 7300
spec 8602 7831 8603
subst 8287 8424 8290 8599 8604
subst 8287 8290 8211 8421 8605
* 8281 445
* 8285 734
= 8608 8600
refl 8607
law 8610
subst 8609 445 7831 8189 8611
* 1 734
= 7761 8613
= 666 1
+ 8280 51
+ 8284 51
= 8617 1
+ 51 4367
+ 1 8619
+ 5 216
+ 51 8
= 8621 8622
spec 34 1 1191
spec 33 51 8624
spec 8623 4367 8625
+ 4367 51
+ 1 8627
+ 8283 51
+ 5 8629
= 8630 8
+ 8283 1
+ 1 8283
= 8632 8633
spec 15 4367 1191
spec 8634 51 8635
refl 8628
law 8637
subst 8631 8627 8619 8636 8638
+ 8284 1
+ 5 8632
= 8640 8641
spec 22 4367 1881
spec 8642 51 8643
subst 8618 8628 8620 8639 8644
subst 8618 8620 8281 8626 8645
s 8280
= 1 8617
+ 8280 0
s 8649
+ 8284 0
s 8651
= 8652 193
add0 8280
law 8654
refl 8650
law 8656
subst 8653 8649 8280 8655 8657
addS 8280 0
law 8659
subst 8618 8650 8647 8658 8660
refl 8616
law 8662
subst 8648 8616 8647 8661 8663
= 666 193
= 568 1
* 7933 1
* 7277 5
= 8668 1
+ 55 238
+ 7602 743
= 8671 1
+ 1 238
+ 5 743
= 8674 8
spec 8183 1 8184
refl 8673
law 8677
subst 8675 238 4367 8676 8678
+ 1 743
= 8671 8680
refl 8670
law 8682
subst 8681 55 1 7696 8683
subst 8672 8673 8280 8679 8684
* 7277 1
+ 55 3481
= 8686 8687
spec 7299 112 7300
spec 8688 1 8689
subst 8669 8670 8280 8685 8690
= 568 64
refl 288
law 8693
subst 8692 283 7933 8157 8694
subst 8666 8667 8280 8691 8695
refl 444
law 8697
subst 8665 288 8280 8696 8698
subst 8615 8647 8616 8664 8699
subst 8615 8616 8281 8646 8700
refl 446
law 8702
subst 8614 444 8281 8701 8703
subst 8279 8607 8282 8612 8704
subst 8279 8282 8211 8606 8705
refl 447
law 8707
subst 8278 446 8211 8706 8708
subst 7763 8212 7776 8277 8709
subst 7763 7776 451 8207 8710
gen 8711
gen 8712
gen 8713
gen 8714
mp 456 7760 8715
intro 8716
imp 423 6526
all 8718
imp 8719 89
all 8720
imp 8721 89
imp 204 8722
all 8723
spec 8723 1 1191
spec 92 1 1191
mp 92 8725 8726
intro 8727
imp 287 6526
all 8729
imp 8730 89
all 8731
imp 8732 89
imp 379 8733
imp 8723 8734
all 8735
= 7 0
imp 8737 89
all 8738
imp 8739 89
imp 8740 434
all 8741
imp 8742 89
all 8743
imp 8744 89
imp 97 8745
ind 8723
s 4217
* 8748 1
* 303 0
s 8750
= 8749 8751
imp 8752 89
all 8753
imp 8754 89
imp 8740 8755
all 8756
spec 8743 0 1191
spec 181 1 1191
imp 97 186
imp 5065 8760
imp 108 4366
imp 819 8762
all 8763
spec 125 193 1191
spec 8764 0 8765
spec 8761 1 8766
mp 8740 8767 1191
spec 97 1 1191
mp 97 8768 8769
mp 180 8759 8770
intro 8771
dne 8772
intro 8773
gen 8774
mp 8757 8758 8775
intro 8776
intro 8777
mp 8746 8747 8778
spec 5741 5 5742
mp 102 8780 4445
mp 379 8781 1191
mp 204 1191 8782
= 7 561
imp 8784 89
all 8785
imp 8786 89
* 5202 17
s 8788
= 6536 8789
imp 8790 89
all 8791
imp 8792 89
imp 8787 8793
all 8794
imp 8795 89
all 8796
imp 8797 89
* 384 5
= 8799 6727
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
= 113 112
imp 8806 89
all 8807
imp 8808 89
* 514 5
= 8810 6738
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 3498 8817
imp 6674 8818
imp 5200 8819
imp 4146 8820
imp 4208 5250
imp 229 8822
all 8823
* 685 5
s 6763
= 8825 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 379 8833
imp 5331 8834
imp 8824 8835
imp 5246 8836
all 8837
= 216 519
imp 8839 89
all 8840
imp 8841 89
= 59 690
imp 8843 89
all 8844
imp 8845 89
imp 363 8846
imp 229 8847
all 8848
* 4519 5
* 3154 1
s 8851
= 8850 8852
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 379 8859
imp 375 8860
imp 8849 8861
imp 8842 8862
all 8863
all 8864
spec 400 112 1191
spec 8865 17 8866
spec 8838 17 8867
spec 8821 5 8868
mp 359 8869 1191
mp 371 8870 1191
spec 92 17 1191
mp 8809 8871 8872
mp 768 8873 1191
= 7 563
imp 8875 89
all 8876
imp 8877 89
* 6849 17
s 8879
= 6877 8880
imp 8881 89
all 8882
imp 8883 89
imp 8878 8884
all 8885
imp 8886 89
all 8887
imp 8888 89
= 7 1308
imp 8890 89
all 8891
imp 8892 89
* 3364 1
* 5525 17
s 8895
= 8894 8896
imp 8897 89
all 8898
imp 8899 89
imp 8893 8900
all 8901
imp 8902 89
all 8903
imp 8904 89
* 127 8880
+ 8906 17
* 6849 8907
s 8908
= 6877 8909
imp 8910 89
all 8911
imp 8912 89
imp 8878 8913
all 8914
* 17 6727
+ 8916 1
spec 8903 8917 1191
* 4519 1
= 8919 5
imp 8920 89
all 8921
imp 8922 89
s 6954
* 6585 8924
* 112 8924
+ 8926 5
* 5202 8927
s 8928
= 1 8909
* 6849 1
s 8931
* 127 8932
+ 8933 1
* 6849 8934
s 8935
* 6851 8932
= 8936 8937
* 5525 1
s 8939
* 5 8940
+ 8941 1
* 5525 8942
s 8943
* 5525 5
s 8945
* 8946 8940
= 8944 8947
all 8948
spec 411 5202 1191
spec 8949 112 8950
spec 8938 5 8951
refl 8929
law 8953
subst 8930 8929 8925 8952 8954
imp 1802 89
* 6851 8880
= 6877 8957
imp 8958 89
all 8959
imp 8960 89
* 5525 364
s 8962
= 8919 8963
imp 8964 89
all 8965
imp 8966 89
* 8963 5
= 8919 8968
imp 8969 89
all 8970
imp 8971 89
imp 8967 8972
= 6808 17
imp 8974 89
all 8975
imp 8976 89
= 6808 69
imp 8978 89
all 8979
imp 8980 89
imp 8977 8981
all 8982
* 193 512
s 8984
spec 249 8985 1191
spec 8983 6585 8986
spec 8973 8924 8987
= 8894 8963
imp 8989 89
all 8990
imp 8991 89
imp 3891 8992
spec 8993 1 1191
spec 209 127 6477
spec 252 1 1191
spec 251 127 8996
mp 8878 8997 1191
mp 4555 8995 8998
mp 8956 8999 1191
mp 742 8994 9000
mp 6881 8988 9001
mp 8961 1191 9002
intro 9003
* 5525 112
s 9005
* 8963 9006
= 8894 9007
imp 9008 89
all 9009
imp 9010 89
subst 825 1 127 1191 3058
* 1308 690
s 9013
* 9014 1
= 9015 5
imp 9016 89
all 9017
imp 9018 89
* 8924 6585
= 1 8957
* 6851 1
* 1 6851
= 9022 9023
spec 66 6585 1191
spec 9024 8924 9025
refl 8925
law 9027
subst 9021 8925 9020 9026 9028
* 3290 1
= 9030 8880
imp 9031 89
all 9032
imp 9033 89
= 9015 9006
imp 9035 89
all 9036
imp 9037 89
* 9006 5
= 9015 9039
imp 9040 89
all 9041
imp 9042 89
imp 9038 9043
* 1677 929
s 9045
* 9046 1
= 9047 17
imp 9048 89
all 9049
imp 9050 89
= 9047 69
imp 9052 89
all 9053
imp 9054 89
imp 9051 9055
all 9056
spec 249 3241 1191
spec 9057 8924 9058
spec 9044 6585 9059
* 3241 17
= 9061 8924
spec 9032 17 1191
mp 9062 9063 1191
intro 9064
mp 9034 9060 9065
subst 9019 9020 8925 9029 9066
subst 9011 127 1 9012 9067
mp 8961 1191 9068
intro 9069
mp 8956 9004 9070
intro 9071
dne 9072
subst 8923 8925 8929 8955 9073
intro 9074
gen 9075
mp 8915 8918 9076
intro 9077
mp 8905 1191 9078
intro 9079
gen 9080
mp 8802 1191 9081
intro 9082
dne 9083
mp 8889 1191 9084
intro 9085
gen 9086
mp 8805 8874 9087
intro 9088
dne 9089
mp 8798 1191 9090
intro 9091
gen 9092
mp 8721 8783 9093
intro 9094
dne 9095
intro 9096
intro 9097
gen 9098
mp 8736 8779 9099
mp 8724 8728 9100
intro 9101
intro 9102
gen 9103
gen 9104
mp 443 8717 9105
intro 9106
s 148
* 17 9108
+ 9109 5
* 112 9110
s 9111
= 9112 1
* 17 17
* 5 9114
* 1 9115
* 1 17
+ 9117 7788
+ 9116 9118
+ 51 9119
s 348
* 9121 9108
= 1 9122
= 9122 1
+ 51 7788
+ 51 9117
* 9125 9126
+ 51 7766
+ 51 7764
* 9128 9129
= 9130 1
+ 9116 7788
+ 9126 9132
* 5 7769
+ 9134 7766
+ 9129 9135
= 9136 1
+ 9117 9132
+ 51 9138
+ 7764 9135
+ 51 9140
= 9141 216
+ 9134 1
+ 7764 9143
+ 7764 1
+ 9134 9145
= 9144 9146
+ 7789 8
+ 7789 1
+ 5 9149
= 9148 9150
all 9151
spec 34 9117 1191
spec 9152 9116 9153
spec 9147 7788 9154
refl 9139
law 9156
subst 9142 9138 9119 9155 9157
+ 9129 1
+ 51 9145
= 9159 9160
+ 7295 1
= 9162 8622
all 9163
spec 23 51 1191
spec 9164 9117 9165
spec 9161 9132 9166
subst 9137 9139 9120 9158 9167
* 51 9126
* 7788 9126
+ 9169 9170
* 51 9129
* 7766 9129
+ 9172 9173
= 9174 1
+ 9126 9170
+ 9129 9173
= 9177 9159
= 9173 1
+ 7788 9116
+ 7766 1
+ 1 7766
= 9181 9182
spec 15 7788 1191
spec 9183 9116 9184
* 7788 9117
+ 8085 9186
* 7766 51
* 7766 7764
+ 9188 9189
= 9190 1
+ 7788 9186
+ 7766 9189
= 9193 9181
= 9189 1
* 1 9114
* 5 9196
* 5 7768
* 17 9198
= 9199 1
* 64 9114
spec 8094 9114 8095
* 59 9114
* 69 7768
* 1 7768
= 9204 9205
= 70 9117
spec 66 5 1191
spec 9207 1 9208
refl 9203
law 9210
subst 9206 59 64 9209 9211
= 1 9204
* 148 1
* 112 59
= 9214 9215
all 9216
spec 86 5 1191
spec 9217 1 9218
spec 84 9114 9219
subst 9213 9203 9197 9220 9211
subst 9200 9203 9201 9212 9221
subst 9200 9201 9116 9202 9222
* 17 9117
* 5 9224
* 112 7764
* 17 9226
= 9227 70
= 9226 1
* 9117 17
* 7764 1
* 5 238
= 9231 9232
spec 85 17 7636
spec 9233 17 9234
* 70 17
* 148 112
= 9237 4367
= 238 4367
spec 66 17 1191
spec 9239 1 9240
refl 9236
law 9242
subst 9238 70 9117 9241 9243
= 1 9237
spec 8024 1 8025
spec 9216 17 9246
subst 9245 9236 9224 9247 9243
subst 9229 9236 9230 9244 9248
subst 9229 9230 9196 9235 9249
refl 9225
law 9251
subst 9228 9224 9196 9250 9252
* 17 238
= 8112 9254
spec 9217 17 9218
spec 9255 9117 9256
subst 9195 9225 9197 9253 9257
subst 9195 9197 9116 9223 9258
refl 9192
law 9260
subst 9194 9186 9116 9259 9261
+ 1 9189
= 9190 9263
spec 53 7788 1191
refl 9187
law 9266
subst 9264 8085 7788 9265 9267
subst 9191 9192 9180 9262 9268
* 7766 216
+ 9188 8112
= 9270 9271
* 7791 8
* 7791 5
+ 9274 8018
= 9273 9275
all 9276
spec 74 7788 1191
spec 9277 51 9278
spec 9272 9117 9279
subst 9179 9187 9180 9269 9280
subst 9179 9180 9132 9185 9281
refl 9176
law 9283
subst 9178 9170 9132 9282 9284
+ 1 9173
= 9174 9286
= 9172 1
* 51 51
* 51 9117
+ 9289 9290
* 51 7764
+ 9289 9292
= 9293 1
+ 51 9290
+ 51 9292
= 9296 216
spec 56 9117 1191
refl 9295
law 9299
subst 9297 9290 9117 9298 9300
+ 1 9292
= 9293 9302
spec 56 51 1191
refl 9291
law 9305
subst 9303 9289 51 9304 9306
subst 9294 9295 9126 9301 9307
* 51 216
+ 9289 55
= 9309 9310
spec 8591 51 8592
spec 9311 9117 9312
subst 9288 9291 9126 9308 9313
refl 9171
law 9315
subst 9287 9169 9126 9314 9316
subst 9175 9176 9133 9285 9317
* 9128 1
+ 55 8112
= 9319 9320
spec 7299 7788 7300
spec 9321 9126 9322
subst 9131 9171 9133 9318 9323
subst 9131 9133 9120 9168 9324
* 9125 402
* 9128 9108
= 9327 9319
= 9108 1
+ 9117 51
+ 1 7764
= 9145 9331
spec 15 9117 1191
spec 9332 51 9333
s 9117
+ 7764 51
= 1 9336
= 9336 1
+ 9117 0
s 9339
+ 7764 0
s 9341
= 9342 193
add0 9117
law 9344
refl 9340
law 9346
subst 9343 9339 9117 9345 9347
addS 9117 0
law 9349
subst 9338 9340 9335 9348 9350
refl 9330
law 9352
subst 9337 9330 9335 9351 9353
= 9108 193
refl 402
law 9356
subst 9355 70 9117 9241 9357
subst 9329 9335 9330 9354 9358
subst 9329 9330 9126 9334 9359
refl 9326
law 9361
subst 9328 402 9126 9360 9362
* 1 9108
= 9122 9364
= 9121 1
+ 7788 51
spec 9183 51 9184
s 7788
+ 7766 51
= 1 9370
= 9370 1
+ 7788 0
s 9373
+ 7766 0
s 9375
= 9376 193
add0 7788
law 9378
refl 9374
law 9380
subst 9377 9373 7788 9379 9381
addS 7788 0
law 9383
subst 9372 9374 9369 9382 9384
refl 9367
law 9386
subst 9371 9367 9369 9385 9387
= 9121 193
spec 9239 5 9240
refl 407
law 9391
subst 9389 69 7788 9390 9392
subst 9366 9369 9367 9388 9393
subst 9366 9367 9125 9368 9394
refl 408
law 9396
subst 9365 407 9125 9395 9397
subst 9124 9326 9127 9363 9398
subst 9124 9127 9120 9325 9399
subst 9123 408 9120 9400 9397
+ 9119 51
+ 7764 7766
+ 9134 9403
+ 9404 51
= 9405 1
+ 51 9118
+ 9116 9407
+ 9134 216
+ 51 9143
= 9409 9410
* 17 7794
+ 9412 8
+ 9412 1
+ 5 9414
= 9413 9415
all 9416
spec 34 9116 1191
spec 9417 51 9418
spec 9411 9118 9419
+ 9118 51
+ 9116 9421
+ 9403 51
+ 9134 9423
= 9424 9143
= 9423 1
+ 9117 9125
+ 7764 216
= 9428 9160
spec 9152 51 9153
spec 9429 7788 9430
+ 9117 9367
+ 7764 9370
= 9433 9145
refl 9432
law 9435
subst 9434 9367 9125 9368 9436
+ 9403 1
+ 7764 9181
= 9438 9439
+ 7789 5
+ 9441 1
= 9442 9148
all 9443
spec 23 9117 1191
spec 9444 7788 9445
spec 9440 51 9446
subst 9426 9432 9427 9437 9447
subst 9426 9427 9407 9431 9448
refl 9422
law 9450
subst 9425 9421 9407 9449 9451
+ 9404 1
+ 9134 9438
= 9453 9454
+ 9412 5
+ 9456 1
= 9457 9413
all 9458
spec 23 9116 1191
spec 9459 9118 9460
spec 9455 51 9461
subst 9406 9422 9408 9452 9462
subst 9406 9408 9120 9420 9463
s 9119
= 1 9405
+ 9119 0
s 9467
+ 9404 0
s 9469
= 9470 193
add0 9119
law 9472
refl 9468
law 9474
subst 9471 9467 9119 9473 9475
addS 9119 0
law 9477
subst 9406 9468 9465 9476 9478
refl 9402
law 9480
subst 9466 9402 9465 9479 9481
= 9112 193
= 9111 1
* 1 7788
+ 9485 5
+ 1 9486
* 17 9487
* 5 7766
+ 9489 17
+ 5 9490
* 112 9491
= 9492 1
* 17 9486
+ 70 9494
* 112 9490
+ 148 9496
= 9497 1
+ 9117 9494
+ 7764 9496
= 9500 9145
= 9496 1
* 17 9485
+ 9503 69
* 112 9489
+ 9505 348
= 9506 1
+ 9116 69
+ 9134 348
= 9509 9143
refl 9508
law 9511
subst 9510 69 7788 9390 9512
+ 1 348
= 9506 9514
= 9505 1
* 17 7788
* 1 9517
* 5 8479
= 9519 59
= 8479 1
* 7788 17
spec 9255 17 9256
* 69 17
= 8485 4367
refl 9524
law 9526
subst 9525 69 7788 9390 9527
= 1 8485
* 348 1
* 112 70
= 9530 9531
spec 8024 5 8025
spec 9532 17 9533
subst 9529 9524 9517 9534 9527
subst 9521 9524 9522 9528 9535
subst 9521 9522 9115 9523 9536
refl 9518
law 9538
subst 9520 9517 9115 9537 9539
* 9117 7788
spec 9233 7788 9234
* 70 7788
* 148 7766
= 9544 7767
refl 9543
law 9546
subst 9545 70 9117 9241 9547
= 1 9544
spec 9216 7788 9246
subst 9549 9543 9503 9550 9547
subst 9516 9543 9541 9548 9551
subst 9516 9541 9518 9542 9552
subst 9516 9518 9116 9540 9553
refl 9504
law 9555
subst 9515 9503 9116 9554 9556
subst 9507 9508 9132 9513 9557
+ 9489 1
* 112 9559
+ 9505 238
= 9560 9561
spec 7991 9485 7992
spec 9562 5 9563
subst 9502 9504 9132 9558 9564
refl 9499
law 9566
subst 9501 9494 9132 9565 9567
+ 1 9496
= 9497 9569
refl 9495
law 9571
subst 9570 70 9117 9241 9572
subst 9498 9499 9138 9568 9573
spec 7991 1 7992
spec 7145 9486 9575
subst 9493 9495 9138 9574 9576
subst 9493 9138 9119 9155 9577
= 9111 238
= 9110 1
+ 9486 1
+ 9490 5
= 9582 1
+ 9485 13
+ 9489 8
+ 5 9559
= 9585 9586
* 17 7791
+ 9588 8
+ 9588 1
+ 5 9590
= 9589 9591
all 9592
spec 34 9485 1191
spec 9593 1 9594
spec 9587 5 9595
+ 9485 8
+ 9489 18
= 9598 9559
refl 9597
law 9600
subst 9599 8 13 7344 9601
+ 9490 1
+ 9489 25
= 9603 9604
+ 9588 5
+ 9606 1
= 9607 9589
all 9608
spec 23 9485 1191
spec 9609 5 9610
spec 9605 1 9611
subst 9583 9597 9584 9602 9612
subst 9583 9584 9487 9596 9613
= 9110 13
= 9109 1
* 5 9126
* 17 9129
= 9618 1
+ 5 9485
spec 6501 9485 6502
* 5 9117
+ 3686 9622
* 17 7764
+ 3690 9624
= 9625 1
+ 5 9622
+ 17 9624
= 9628 25
= 9624 1
* 64 17
spec 8094 17 8095
* 59 17
* 69 112
= 9634 4367
refl 9633
law 9636
subst 9635 59 64 9209 9637
= 1 9634
spec 84 17 9219
subst 9639 9633 9622 9640 9637
subst 9630 9633 9631 9638 9641
subst 9630 9631 9485 9632 9642
refl 9627
law 9644
subst 9629 9622 9485 9643 9645
+ 1 9624
= 9625 9647
refl 9623
law 9649
subst 9648 3686 5 3696 9650
subst 9626 9627 9620 9646 9651
spec 7161 9117 7162
subst 9619 9623 9620 9652 9653
subst 9619 9620 9486 9621 9654
= 9109 70
refl 403
law 9657
subst 9656 402 9126 9360 9658
subst 9616 9617 9486 9655 9659
refl 404
law 9661
subst 9615 403 9486 9660 9662
subst 9580 9581 9487 9614 9663
refl 405
law 9665
subst 9579 404 9487 9664 9666
subst 9484 9488 9119 9578 9667
refl 406
law 9669
subst 9483 405 9119 9668 9670
subst 9113 9465 9402 9482 9671
subst 9113 9402 9120 9464 9672
subst 9113 9120 408 9401 9673
gen 9674
gen 9675
gen 9676
mp 412 9107 9677
intro 9678
* 2974 5
* 3241 1
s 9681
= 9680 9682
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
= 58 364
imp 9690 89
all 9691
spec 5199 193 1191
spec 220 1 1191
mp 220 9693 9694
imp 635 186
imp 3480 9696
spec 8764 17 8765
spec 9697 112 9698
+ 193 5
= 9700 17
spec 421 5 1191
+ 6 17
= 9703 1
+ 51 13
+ 168 5
= 1 9706
= 9706 1
+ 51 17
+ 9709 5
= 9710 1
+ 51 18
= 9712 216
refl 8622
law 9714
subst 9713 8 13 7344 9715
+ 9709 1
+ 51 25
= 9717 9718
spec 9164 5 9165
spec 9719 1 9720
subst 9711 8622 9705 9716 9721
= 9706 13
= 168 1
+ 5 51
spec 6501 51 6502
+ 17 51
= 1 9727
= 9727 1
s 3825
= 9730 193
refl 3066
law 9732
subst 9731 3065 5 3694 9733
addS 5 0
law 9735
subst 9729 3066 6 9734 9736
refl 9725
law 9738
subst 9728 9725 6 9737 9739
subst 9724 9725 7295 9726 9740
refl 7
law 9742
subst 9723 6 7295 9741 9743
subst 9708 9162 9705 9722 9744
subst 9707 7 9705 9745 9743
+ 216 5
spec 9164 1 9165
spec 9163 5 9748
= 9703 42
= 6 1
+ 1 51
spec 15 1 1191
spec 14 51 9753
= 1 9725
= 9725 1
s 3053
= 3066 193
add0 1
law 9759
refl 9757
law 9761
subst 9758 3053 1 9760 9762
addS 1 0
law 9764
subst 9756 9757 193 9763 9765
refl 9752
law 9767
subst 9755 9752 193 9766 9768
subst 9751 9752 216 9754 9769
refl 9700
law 9771
subst 9750 193 216 9770 9772
subst 9704 9747 9705 9749 9773
subst 9704 9705 7 9746 9774
subst 9704 7 17 1191 9775
mp 9701 9702 9776
intro 9777
mp 423 9699 9778
mp 3389 9779 1191
mp 3498 9695 9780
* 5357 5
s 9030
= 9782 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
* 2974 1
* 2973 2973
* 2973 9792
s 9793
= 9791 9794
imp 9795 89
all 9796
= 216 2973
imp 9798 89
all 9799
imp 9800 89
spec 346 380 1191
= 216 568
imp 9803 89
all 9804
imp 9805 89
imp 229 9806
imp 4155 9807
spec 236 168 1191
spec 9808 364 9809
mp 4151 9810 6705
mp 5246 9811 1191
mp 9801 9802 9812
* 563 690
s 9814
* 9815 5
s 9015
= 9816 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
* 561 17
* 561 5356
* 9825 9826
+ 9827 5
* 5357 9828
= 9829 9783
imp 9830 89
all 9831
imp 9832 89
* 283 2973
* 4243 9834
+ 9835 1
spec 9822 9836 1191
* 2974 9836
* 3241 9835
s 9839
= 9838 9840
spec 9831 9835 1191
= 9829 1
* 2974 9835
+ 9844 9791
* 5357 9827
+ 9846 9782
= 9847 1
+ 9844 9794
* 5356 5356
* 5356 9850
s 9851
+ 9846 9852
= 9853 1
* 513 9835
s 9855
+ 9844 9856
* 946 9827
s 9858
+ 9846 9859
= 9860 1
+ 2974 513
* 9862 9835
s 9863
+ 5357 946
* 9865 9827
s 9866
* 1 9827
s 9868
= 9867 9869
= 1 3290
= 3290 1
+ 283 168
* 9873 512
s 9874
+ 561 283
* 9876 519
s 9877
= 9878 1
+ 2973 513
s 9880
= 1 9865
+ 5357 1
+ 5356 1
s 9884
= 9883 9885
spec 11 2973 1191
spec 9886 513 9887
refl 9862
law 9889
subst 9882 9862 9881 9888 9890
= 9878 193
* 9876 1
+ 571 288
= 9893 9894
+ 563 5
* 9896 1
+ 5953 59
= 9897 9898
all 9899
spec 80 283 1191
spec 9900 168 9901
spec 9895 512 9902
refl 9875
law 9904
subst 9892 9874 9880 9903 9905
subst 9879 9881 9862 9891 9906
* 1 519
s 9908
= 3290 9909
+ 283 17
s 9911
= 1 9876
addS 283 17
law 9914
refl 9873
law 9916
subst 9913 9873 9912 9915 9917
= 563 193
+ 561 112
= 1 9920
refl 9911
law 9922
subst 9921 9911 127 1191 9923
refl 561
law 9925
subst 9919 127 9911 9924 9926
subst 7307 9912 9873 9918 9927
refl 3241
law 9929
subst 9910 561 9873 9928 9930
subst 9872 9875 9862 9907 9931
subst 9871 3241 9862 9932 9930
refl 9864
law 9934
subst 9870 9862 3241 9933 9935
+ 9844 9855
s 9937
+ 9846 9858
s 9939
= 9940 193
= 1 9866
* 9865 1
* 5357 1
* 946 1
+ 9944 9945
= 9943 9946
+ 9815 5
* 9948 1
* 9815 1
+ 9950 59
= 9949 9951
all 9952
spec 80 2974 1191
spec 9953 513 9954
spec 9947 9835 9955
refl 9863
law 9957
subst 9942 9863 9937 9956 9958
refl 9938
law 9960
subst 9941 9937 9863 9959 9961
addS 9844 9855
law 9963
subst 9861 9938 9864 9962 9964
subst 9861 9864 9840 9936 9965
+ 9846 193
= 9853 9967
= 1 9858
= 9858 1
* 168 4243
* 512 9834
* 9971 9972
* 519 9826
* 1 9974
= 9975 9851
* 283 9825
= 1 9977
= 9977 1
* 283 4229
* 283 17
* 561 9981
= 9982 571
refl 9980
law 9984
subst 9983 4229 512 1191 9985
+ 9489 7764
+ 7788 9987
+ 5 9988
= 1 9982
= 9982 1
+ 5 7788
* 7933 9992
* 7277 7771
= 9994 1
+ 9992 9987
+ 7771 1
+ 17 9181
= 9997 9998
spec 7039 7788 7040
spec 9999 9987 10000
* 51 9992
* 112 9992
+ 10002 10003
* 51 7771
* 127 7771
+ 10005 10006
= 10007 1
+ 9992 10003
+ 7771 10006
= 10010 9997
= 10006 1
+ 7764 9489
+ 1 7789
= 9149 10014
spec 15 7764 1191
spec 10015 9489 10016
* 112 7788
+ 148 10018
* 127 7766
+ 146 10020
= 10021 1
+ 7764 10018
+ 7789 10020
= 10024 9149
= 10020 1
* 5 348
* 17 733
= 10028 70
refl 10027
law 10030
subst 10029 348 7766 8185 10031
* 7764 17
* 7789 1
* 17 3481
= 10034 10035
spec 9217 112 9218
spec 10036 17 10037
* 148 17
* 146 112
= 10040 4367
refl 10039
law 10042
subst 10041 148 7764 8520 10043
= 1 10040
* 146 1
* 127 70
= 10046 10047
spec 8495 5 8496
spec 10048 17 10049
subst 10045 10039 10018 10050 10043
subst 10026 10039 10033 10044 10051
subst 10026 10033 10027 10038 10052
subst 10026 10027 9489 10032 10053
refl 10023
law 10055
subst 10025 10018 9489 10054 10056
+ 1 10020
= 10021 10058
refl 10019
law 10060
subst 10059 148 7764 8520 10061
subst 10022 10023 10013 10057 10062
* 127 25
+ 146 3481
= 10064 10065
* 364 8
+ 3892 7292
= 10067 10068
all 10069
spec 74 112 1191
spec 10070 5 10071
spec 10066 7788 10072
subst 10012 10019 10013 10063 10073
subst 10012 10013 9987 10017 10074
refl 10009
law 10076
subst 10011 10003 9987 10075 10077
+ 1 10006
= 10007 10079
= 10005 1
* 51 7788
+ 7602 10082
+ 1131 8566
= 10084 1
+ 5 10082
+ 17 8566
= 10087 25
spec 56 7788 1191
refl 10086
law 10090
subst 10088 10082 7788 10089 10091
+ 1 8566
= 10084 10093
refl 10083
law 10095
subst 10094 7602 5 8580 10096
subst 10085 10086 9992 10092 10097
spec 8587 7788 8593
subst 10081 10083 9992 10098 10099
refl 10004
law 10101
subst 10080 10002 9992 10100 10102
subst 10008 10009 9996 10078 10103
spec 8688 9992 8689
subst 9995 10004 9996 10104 10105
subst 9995 9996 9989 10001 10106
* 7933 4229
* 7277 9981
= 10109 8686
= 9981 1
* 9709 5
* 7933 17
= 10113 1
+ 7602 69
+ 1131 348
= 10116 1
+ 5 69
+ 17 348
= 10119 25
refl 10118
law 10121
subst 10120 69 7788 9390 10122
= 10116 9514
refl 10115
law 10125
subst 10124 7602 5 8580 10126
subst 10117 10118 9992 10123 10127
= 8667 8670
spec 7299 17 7300
spec 10129 5 10130
subst 10114 10115 9992 10128 10131
= 9981 9117
= 283 1
spec 3839 51 3840
= 1 8140
= 8140 1
= 8144 193
refl 9730
law 10139
subst 10138 3825 17 3827 10140
addS 17 0
law 10142
subst 10137 9730 168 10141 10143
refl 9727
law 10145
subst 10136 9727 168 10144 10146
subst 10134 9727 9709 10135 10147
refl 4229
law 10149
subst 10133 168 9709 10148 10150
subst 10111 10112 9992 10132 10151
refl 10108
law 10153
subst 10110 4229 9992 10152 10154
* 1 9981
= 9982 10156
subst 10157 283 7933 8157 9985
subst 9991 10108 9993 10155 10158
subst 9991 9993 9989 10107 10159
subst 9990 9980 9989 10160 9985
+ 5 7764
* 9709 10162
+ 17 7789
* 7933 10164
= 10165 1
+ 7788 9489
+ 10162 10167
+ 7766 9588
+ 10164 10169
= 10170 1
+ 7764 10167
+ 5 10172
+ 7789 10169
+ 17 10174
= 10175 25
= 10174 1
+ 7788 10013
+ 7789 9588
+ 7766 10179
= 10180 9181
refl 10178
law 10182
subst 10181 10013 9987 10017 10183
+ 7789 9181
+ 7766 9149
= 10185 10186
+ 7904 8
+ 7904 1
+ 5 10189
= 10188 10190
all 10191
spec 34 7764 1191
spec 10192 7788 10193
spec 10187 9489 10194
subst 10177 10178 9988 10184 10195
refl 10173
law 10197
subst 10176 10172 9988 10196 10198
+ 10164 1
+ 17 9149
= 10200 10201
spec 7039 7764 7040
spec 10202 10167 10203
subst 10171 10173 9989 10199 10204
* 51 10162
* 17 10162
+ 10206 10207
* 51 10164
* 112 10164
+ 10209 10210
= 10211 1
+ 10162 10207
+ 10164 10210
= 10214 10200
= 10210 1
+ 69 9624
* 112 7789
+ 348 10218
= 10219 1
+ 7788 9624
+ 7766 10218
= 10222 9181
= 10218 1
* 7788 112
spec 9255 112 9256
* 348 127
= 10227 7631
refl 9634
law 10229
subst 10228 69 7788 9390 10230
= 1 10227
spec 9532 112 9533
subst 10232 9634 9624 10233 10230
subst 10224 9634 10225 10231 10234
subst 10224 10225 9489 10226 10235
refl 10221
law 10237
subst 10223 9624 9489 10236 10238
+ 1 10218
= 10219 10240
refl 10217
law 10242
subst 10241 69 7788 9390 10243
subst 10220 10221 10167 10239 10244
* 112 25
+ 348 238
= 10246 10247
spec 7991 5 7992
spec 10248 7764 10249
subst 10216 10217 10167 10245 10250
refl 10213
law 10252
subst 10215 10207 10167 10251 10253
+ 1 10210
= 10211 10255
= 10209 1
+ 7602 9292
* 51 7789
+ 1131 10259
= 10260 1
+ 5 9292
+ 17 10259
= 10263 25
spec 56 7764 1191
refl 10262
law 10266
subst 10264 9292 7764 10265 10267
+ 1 10259
= 10260 10269
refl 10258
law 10271
subst 10270 7602 5 8580 10272
subst 10261 10262 10162 10268 10273
spec 8587 7764 8593
subst 10257 10258 10162 10274 10275
refl 10208
law 10277
subst 10256 10206 10162 10276 10278
subst 10212 10213 10168 10254 10279
spec 10129 10162 10130
subst 10166 10208 10168 10280 10281
subst 10166 10168 9989 10205 10282
* 9709 4243
* 7933 9825
= 10285 8667
= 9825 1
* 7933 5
* 7277 17
= 10289 1
+ 7602 148
+ 1131 146
= 10292 1
+ 5 148
+ 17 146
= 10295 25
refl 10294
law 10297
subst 10296 148 7764 8520 10298
+ 1 146
= 10292 10300
refl 10291
law 10302
subst 10301 7602 5 8580 10303
subst 10293 10294 10162 10299 10304
spec 8688 5 8689
subst 10290 10291 10162 10305 10306
= 9825 9117
refl 4243
law 10309
subst 10308 283 7933 8157 10310
subst 10287 10288 10162 10307 10311
refl 10284
law 10313
subst 10286 4243 10162 10312 10314
* 1 9825
= 9977 10316
refl 9971
law 10318
subst 10317 168 9709 10148 10319
subst 9979 10284 10163 10315 10320
subst 9979 10163 9989 10283 10321
subst 9979 9989 9980 10161 10322
subst 9979 9980 2973 9986 10323
subst 9978 9971 2973 10324 10319
* 5356 1
= 10326 9851
= 1 9974
= 9974 1
* 512 283
* 10330 2973
* 519 561
* 10332 5356
* 1 5356
= 10333 10334
* 519 1
= 10336 9908
spec 66 512 1191
spec 10337 283 10338
refl 10331
law 10340
subst 10335 10330 2973 10339 10341
= 1 10333
* 10332 1
* 519 571
= 10344 10345
* 3970 1
* 690 59
= 10347 10348
all 10349
spec 86 512 1191
spec 10350 283 10351
spec 10346 2973 10352
subst 10343 10331 9972 10353 10341
subst 10329 10331 9792 10342 10354
refl 9972
law 10356
subst 10328 9972 9792 10355 10357
refl 9793
law 10359
subst 10327 9792 9972 10358 10360
subst 9976 2973 9971 10325 10361
* 9825 1
* 946 10363
* 9977 10336
= 10364 10365
* 3225 59
* 690 1
* 568 10368
= 10367 10369
all 10370
* 5950 59
* 4499 70
= 10372 10373
all 10374
all 10375
spec 354 168 1191
spec 10376 512 10377
spec 10371 4243 10378
spec 10366 9834 10379
subst 9970 9973 9793 10362 10380
refl 9855
law 10382
subst 9969 9855 9793 10381 10383
refl 9849
law 10385
subst 9968 9793 9855 10384 10386
subst 9854 9857 9840 9966 10387
+ 9846 1
= 9847 10389
refl 9845
law 10391
subst 10390 9791 9794 1191 10392
subst 9848 9849 9840 10388 10393
+ 9827 1
* 5357 10395
+ 9846 9944
= 10396 10397
* 9815 8
+ 9816 9950
= 10399 10400
all 10401
spec 74 2974 1191
spec 10402 9835 10403
spec 10398 1 10404
subst 9843 9845 9840 10394 10405
mp 9841 9842 10406
intro 10407
mp 9833 9837 10408
intro 10409
mp 9824 1191 10410
intro 10411
gen 10412
mp 9797 9813 10413
intro 10414
dne 10415
mp 9790 1191 10416
intro 10417
gen 10418
mp 9692 9781 10419
intro 10420
dne 10421
mp 9689 1191 10422
intro 10423
gen 10424
mp 378 1191 10425
intro 10426
dne 10427
intro 10428
intro 10429
intro 10430
intro 10431
gen 10432
gen 10433
gen 10434
gen 10435
mp 401 9679 10436
intro 10437
* 733 69
= 10439 1
* 112 83
* 112 69
* 127 10442
= 10443 1
* 112 8093
* 146 148
= 1 10446
spec 10048 70 10049
refl 350
law 10449
subst 10447 350 10445 10448 10450
= 10443 3481
= 10442 1
* 17 148
= 1 10454
= 10454 1
= 10454 70
refl 8093
law 10458
subst 10457 70 9117 9241 10459
subst 10456 9622 9485 9643 10460
subst 10455 8093 9485 10461 10459
* 17 64
= 10018 1
* 1 69
= 10027 59
refl 10465
law 10467
subst 10466 69 7788 9390 10468
* 9117 5
spec 9233 5 9234
* 70 5
= 10039 9117
refl 10472
law 10474
subst 10473 70 9117 9241 10475
= 1 10039
spec 9216 5 9246
subst 10477 10472 10463 10478 10475
subst 10464 10472 10470 10476 10479
subst 10464 10470 10465 10471 10480
subst 10464 10465 9485 10469 10481
= 10442 238
refl 83
law 10484
subst 10483 59 64 9209 10485
subst 10453 10463 9485 10482 10486
subst 10453 9485 8093 10462 10487
refl 10441
law 10489
subst 10452 83 8093 10488 10490
subst 10444 10445 350 10451 10491
spec 8494 59 8497
subst 10440 10441 350 10492 10493
gen 10494
gen 10495
gen 10496
gen 10497
mp 355 10438 10498
intro 10499
spec 337 1 1191
mp 229 10501 1191
* 17 9114
s 10503
= 4232 10504
imp 10505 89
all 10506
imp 10507 89
s 59
* 6 10509
= 10510 341
spec 10506 10509 1191
s 64
* 193 10513
* 1 1
* 1 10515
s 10516
= 10514 10517
subst 802 5 193 1191 1288
s 6
* 6 5
s 10521
* 10520 10522
= 10523 1
+ 10515 10516
+ 10515 10525
+ 10515 10526
+ 1 10527
+ 1 10528
+ 1 10529
+ 51 10530
+ 51 10531
* 193 193
* 193 10533
s 10534
* 6 6
* 6 10536
s 10537
= 1 10538
= 10538 1
+ 10531 51
+ 339 340
+ 339 10542
+ 339 10543
+ 5 10544
+ 5 10545
+ 5 10546
+ 51 10547
+ 10548 51
= 10549 1
+ 10530 51
+ 51 10551
+ 10547 51
+ 51 10553
= 10554 216
= 10553 1
+ 51 10529
+ 1 10557
spec 8623 10529 8625
+ 10529 51
+ 1 10560
+ 10546 51
+ 5 10562
= 10563 8
= 10562 1
+ 51 10528
+ 1 10566
spec 8623 10528 8625
+ 10528 51
+ 1 10569
+ 10545 51
+ 5 10571
= 10572 8
= 10571 1
+ 51 10527
+ 1 10575
spec 8623 10527 8625
+ 10527 51
+ 1 10578
+ 10544 51
+ 5 10580
= 10581 8
= 10580 1
+ 51 10526
+ 10515 10584
+ 339 216
+ 339 1
+ 51 10587
= 10586 10588
+ 9114 8
+ 9114 1
+ 5 10591
= 10590 10592
all 10593
spec 34 10515 1191
spec 10594 51 10595
spec 10589 10526 10596
+ 10526 51
+ 10515 10598
+ 10543 51
+ 339 10600
= 10601 10587
= 10600 1
+ 51 10525
+ 10515 10604
spec 10589 10525 10596
+ 10525 51
+ 10515 10607
+ 10542 51
+ 339 10609
= 10610 10587
= 10609 1
+ 51 10516
+ 10515 10613
spec 10589 10516 10596
+ 10516 51
+ 10515 10616
+ 340 51
+ 339 10618
= 10619 10587
+ 340 1
+ 1 340
= 10621 10622
spec 15 10516 1191
spec 10623 51 10624
refl 10617
law 10626
subst 10620 10616 10613 10625 10627
+ 10542 1
+ 339 10621
= 10629 10630
+ 9114 5
+ 10632 1
= 10633 10590
all 10634
spec 23 10515 1191
spec 10635 10516 10636
spec 10631 51 10637
subst 10612 10617 10614 10628 10638
subst 10612 10614 10604 10615 10639
refl 10608
law 10641
subst 10611 10607 10604 10640 10642
+ 10543 1
+ 339 10629
= 10644 10645
spec 10635 10525 10636
spec 10646 51 10647
subst 10603 10608 10605 10643 10648
subst 10603 10605 10584 10606 10649
refl 10599
law 10651
subst 10602 10598 10584 10650 10652
+ 10544 1
+ 339 10644
= 10654 10655
spec 10635 10526 10636
spec 10656 51 10657
subst 10583 10599 10585 10653 10658
subst 10583 10585 10575 10597 10659
refl 10579
law 10661
subst 10582 10578 10575 10660 10662
+ 10545 1
+ 5 10654
= 10664 10665
spec 22 10527 1881
spec 10666 51 10667
subst 10574 10579 10576 10663 10668
subst 10574 10576 10566 10577 10669
refl 10570
law 10671
subst 10573 10569 10566 10670 10672
+ 10546 1
+ 5 10664
= 10674 10675
spec 22 10528 1881
spec 10676 51 10677
subst 10565 10570 10567 10673 10678
subst 10565 10567 10557 10568 10679
refl 10561
law 10681
subst 10564 10560 10557 10680 10682
+ 10547 1
+ 5 10674
= 10684 10685
spec 22 10529 1881
spec 10686 51 10687
subst 10556 10561 10558 10683 10688
subst 10556 10558 10531 10559 10689
refl 10552
law 10691
subst 10555 10551 10531 10690 10692
+ 10548 1
+ 51 10684
= 10694 10695
spec 9164 10530 9165
spec 10696 51 10697
subst 10550 10552 10532 10693 10698
s 10531
= 1 10549
+ 10531 0
s 10702
+ 10548 0
s 10704
= 10705 193
add0 10531
law 10707
refl 10703
law 10709
subst 10706 10702 10531 10708 10710
addS 10531 0
law 10712
subst 10550 10703 10700 10711 10713
refl 10541
law 10715
subst 10701 10541 10700 10714 10716
= 10538 193
= 10537 1
+ 1 10515
+ 1 10720
+ 51 10721
* 216 10722
+ 5 339
+ 5 10724
+ 51 10725
* 7295 10726
= 10727 1
+ 1 10526
+ 10722 10729
+ 5 10543
+ 10726 10731
= 10732 1
+ 10721 10729
+ 51 10734
+ 10725 10731
+ 51 10736
= 10737 216
= 10736 1
+ 10720 10729
+ 1 10740
+ 10724 10731
+ 5 10742
= 10743 8
= 10742 1
+ 10515 10729
+ 1 10746
+ 339 10731
+ 5 10748
= 10749 8
+ 339 8
+ 5 10587
= 10751 10752
spec 10594 1 10595
spec 10753 10526 10754
refl 10747
law 10756
subst 10750 10746 10528 10755 10757
+ 10724 1
= 10759 10752
spec 22 10515 1881
spec 10760 10729 10761
subst 10745 10747 10529 10758 10762
refl 10741
law 10764
subst 10744 10740 10529 10763 10765
+ 10725 1
+ 5 10759
= 10767 10768
spec 22 10720 1881
spec 10769 10729 10770
subst 10739 10741 10530 10766 10771
refl 10735
law 10773
subst 10738 10734 10530 10772 10774
+ 10726 1
+ 51 10767
= 10776 10777
spec 9164 10721 9165
spec 10778 10729 10779
subst 10733 10735 10531 10775 10780
* 51 10722
* 1 10722
+ 10782 10783
* 51 10726
* 5 10726
+ 10785 10786
= 10787 1
+ 10722 10783
+ 10726 10786
= 10790 10776
= 10786 1
* 1 10721
+ 52 10793
* 5 10725
+ 3686 10795
= 10796 1
+ 1 10793
+ 5 10795
= 10799 8
= 10795 1
* 1 10720
+ 10515 10802
* 5 10724
+ 339 10804
= 10805 10587
* 5 8
+ 339 59
= 10807 10808
spec 73 1 7182
spec 10809 10515 10810
refl 10803
law 10812
subst 10806 10802 10525 10811 10813
spec 10809 10720 10810
subst 10801 10803 10526 10814 10815
refl 10798
law 10817
subst 10800 10793 10526 10816 10818
+ 1 10795
= 10796 10820
refl 10794
law 10822
subst 10821 52 1 7190 10823
subst 10797 10798 10729 10819 10824
spec 7197 10721 7198
subst 10792 10794 10729 10825 10826
refl 10789
law 10828
subst 10791 10783 10729 10827 10829
+ 1 10786
= 10787 10831
= 10785 1
* 51 10721
+ 9289 10834
* 51 10725
+ 9289 10836
= 10837 1
+ 51 10834
+ 51 10836
= 10840 216
= 10836 1
* 51 10720
+ 55 10843
* 51 10724
+ 7602 10845
= 10846 1
+ 1 10843
+ 5 10845
= 10849 8
= 10845 1
* 51 10515
+ 55 10852
* 51 339
+ 7602 10854
= 10855 1
+ 1 10852
+ 5 10854
= 10858 8
spec 56 10515 1191
refl 10857
law 10861
subst 10859 10852 10515 10860 10862
+ 1 10854
= 10855 10864
refl 10853
law 10866
subst 10865 55 1 7696 10867
subst 10856 10857 10720 10863 10868
spec 8591 1 8592
spec 8590 10515 10870
subst 10851 10853 10720 10869 10871
refl 10848
law 10873
subst 10850 10843 10720 10872 10874
+ 1 10845
= 10846 10876
refl 10844
law 10878
subst 10877 55 1 7696 10879
subst 10847 10848 10721 10875 10880
spec 8590 10720 10870
subst 10842 10844 10721 10881 10882
refl 10839
law 10884
subst 10841 10834 10721 10883 10885
+ 1 10836
= 10837 10887
refl 10835
law 10889
subst 10888 9289 51 9304 10890
subst 10838 10839 10722 10886 10891
spec 9311 10721 9312
subst 10833 10835 10722 10892 10893
refl 10784
law 10895
subst 10832 10782 10722 10894 10896
subst 10788 10789 10730 10830 10897
spec 7299 1 7300
spec 7298 10722 10899
subst 10728 10784 10730 10898 10900
subst 10728 10730 10531 10781 10901
* 216 10533
* 7295 10536
= 10904 7296
= 10536 1
* 216 216
* 7295 7295
= 10908 1
+ 216 10720
spec 9163 10720 9748
* 1 216
+ 9309 10912
* 51 7295
* 5 7295
+ 10914 10915
= 10916 1
+ 216 10912
+ 7295 10915
= 10919 9162
= 10915 1
+ 52 10515
+ 3686 339
+ 1 339
= 10923 10924
refl 10922
law 10926
subst 10925 52 1 7190 10927
spec 7197 1 7198
subst 10921 10922 10720 10928 10929
refl 10918
law 10931
subst 10920 10912 10720 10930 10932
+ 1 10915
= 10916 10934
= 10914 1
+ 9289 7602
= 10937 1
+ 51 55
+ 51 7602
= 10940 216
refl 10939
law 10942
subst 10941 55 1 7696 10943
+ 1 7602
= 10937 10945
refl 9310
law 10947
subst 10946 9289 51 9304 10948
subst 10938 10939 216 10944 10949
spec 9311 1 9312
subst 10936 9310 216 10950 10951
refl 10913
law 10953
subst 10935 9309 216 10952 10954
subst 10917 10918 10910 10933 10955
spec 7298 216 10899
subst 10909 10913 10910 10956 10957
subst 10909 10910 10722 10911 10958
* 216 193
* 7295 6
= 10961 7296
refl 10960
law 10963
subst 10962 193 216 9770 10964
* 1 6
= 10536 10966
refl 10533
law 10968
subst 10967 193 216 9770 10969
subst 10906 10960 10907 10965 10970
subst 10906 10907 10722 10959 10971
refl 10903
law 10973
subst 10905 10533 10722 10972 10974
* 1 10536
= 10537 10976
refl 10534
law 10978
subst 10977 193 216 9770 10979
subst 10719 10903 10723 10975 10980
subst 10719 10723 10531 10902 10981
refl 10535
law 10983
subst 10718 10534 10531 10982 10984
subst 10540 10700 10541 10717 10985
subst 10540 10541 10532 10699 10986
subst 10539 10535 10532 10987 10984
+ 51 216
+ 51 10720
* 10989 10990
+ 51 7295
+ 51 10724
* 10992 10993
= 10994 1
+ 1 10729
+ 51 10996
+ 10990 10997
+ 5 10731
+ 51 10999
+ 10993 11000
= 11001 1
+ 10720 10997
+ 51 11003
+ 10724 11000
+ 51 11005
= 11006 216
= 11005 1
+ 10515 10997
+ 1 11009
+ 339 11000
+ 5 11011
= 11012 8
= 11011 1
+ 10515 10996
+ 51 11015
+ 339 10999
+ 51 11017
= 11018 216
= 11017 1
spec 10753 10729 10754
subst 11020 10747 10529 10758 11021
refl 11016
law 11023
subst 11019 11015 10529 11022 11024
spec 10589 10996 10596
subst 11014 11016 10557 11025 11026
refl 11010
law 11028
subst 11013 11009 10557 11027 11029
spec 10760 10997 10761
subst 11008 11010 10558 11030 11031
subst 11008 10558 10531 10559 11032
refl 11004
law 11034
subst 11007 11003 10531 11033 11035
+ 10993 1
+ 51 10759
= 11037 11038
spec 9164 10720 9165
spec 11039 10997 11040
subst 11002 11004 10532 11036 11041
* 51 10990
* 216 10990
+ 11043 11044
* 51 10993
* 7295 10993
+ 11046 11047
= 11048 1
+ 10990 11044
+ 10993 11047
= 11051 11037
= 11047 1
+ 1 10525
+ 10990 11054
+ 5 10542
+ 10993 11056
= 11057 1
+ 10720 11054
+ 51 11059
+ 10724 11056
+ 51 11061
= 11062 216
= 11061 1
+ 10515 11054
+ 1 11065
+ 339 11056
+ 5 11067
= 11068 8
spec 10753 10525 10754
refl 11066
law 11071
subst 11069 11065 10729 11070 11072
spec 10760 11054 10761
subst 11064 11066 10996 11073 11074
refl 11060
law 11076
subst 11063 11059 10996 11075 11077
spec 11039 11054 11040
subst 11058 11060 10997 11078 11079
* 1 10990
+ 11043 11081
* 5 10993
+ 11046 11083
= 11084 1
+ 10990 11081
+ 10993 11083
= 11087 11037
= 11083 1
+ 52 10802
+ 3686 10804
= 11091 1
+ 1 10802
+ 5 10804
= 11094 8
refl 11093
law 11096
subst 11095 10802 10525 10811 11097
+ 1 10804
= 11091 11099
refl 11090
law 11101
subst 11100 52 1 7190 11102
subst 11092 11093 11054 11098 11103
spec 7197 10720 7198
subst 11089 11090 11054 11104 11105
refl 11086
law 11107
subst 11088 11081 11054 11106 11108
+ 1 11083
= 11084 11110
= 11046 1
+ 9289 10843
+ 9289 10845
= 11114 1
+ 51 10843
+ 51 10845
= 11117 216
refl 11116
law 11119
subst 11118 10843 10720 10872 11120
= 11114 10876
refl 11113
law 11123
subst 11122 9289 51 9304 11124
subst 11115 11116 10990 11121 11125
spec 9311 10720 9312
subst 11112 11113 10990 11126 11127
refl 11082
law 11129
subst 11111 11043 10990 11128 11130
subst 11085 11086 11055 11109 11131
spec 7298 10990 10899
subst 11053 11082 11055 11132 11133
subst 11053 11055 10997 11080 11134
refl 11050
law 11136
subst 11052 11044 10997 11135 11137
+ 1 11047
= 11048 11139
refl 11045
law 11141
subst 11140 11043 10990 11128 11142
subst 11049 11050 10998 11138 11143
* 10992 1
+ 55 7296
= 11145 11146
spec 7299 216 7300
spec 11147 10990 11148
subst 10995 11045 10998 11144 11149
subst 10995 10998 10532 11042 11150
* 193 1
s 11152
* 10989 11153
* 10992 10522
= 11155 11145
= 10522 1
+ 10720 51
+ 10724 51
= 11159 1
+ 51 10515
+ 1 11161
spec 8623 10515 8625
+ 10515 51
+ 1 11164
+ 339 51
+ 5 11166
= 11167 8
= 10587 10924
spec 15 10515 1191
spec 11169 51 11170
refl 11165
law 11172
subst 11168 11164 11161 11171 11173
spec 10760 51 10761
subst 11160 11165 11162 11174 11175
subst 11160 11162 10990 11163 11176
s 10720
= 1 11159
+ 10720 0
s 11180
+ 10724 0
s 11182
= 11183 193
add0 10720
law 11185
refl 11181
law 11187
subst 11184 11180 10720 11186 11188
addS 10720 0
law 11190
subst 11160 11181 11178 11189 11191
refl 11158
law 11193
subst 11179 11158 11178 11192 11194
= 10522 193
= 10521 1
* 216 1
* 7295 5
= 11199 1
+ 55 10515
+ 7602 339
= 11202 10924
refl 11201
law 11204
subst 11203 55 1 7696 11205
spec 7298 1 10899
subst 11200 11201 10720 11206 11207
= 10521 64
refl 11152
law 11210
subst 11209 193 216 9770 11211
subst 11197 11198 10720 11208 11212
refl 11153
law 11214
subst 11196 11152 10720 11213 11215
subst 11157 11178 11158 11195 11216
subst 11157 11158 10990 11177 11217
refl 11154
law 11219
subst 11156 11153 10990 11218 11220
* 1 10522
= 10523 11222
s 193
= 10520 1
+ 216 51
+ 7295 51
= 11227 1
+ 51 9752
+ 51 9725
= 11230 216
refl 11229
law 11232
subst 11231 9752 216 9754 11233
spec 9163 51 9748
subst 11228 11229 10989 11234 11235
s 216
= 1 11227
+ 216 0
s 11239
+ 7295 0
s 11241
= 11242 193
add0 216
law 11244
refl 11240
law 11246
subst 11243 11239 216 11245 11247
addS 216 0
law 11249
subst 11228 11240 11237 11248 11250
refl 11226
law 11252
subst 11238 11226 11237 11251 11253
= 10520 193
refl 11224
law 11256
subst 11255 193 216 9770 11257
subst 11225 11237 11226 11254 11258
subst 11225 11226 10989 11236 11259
* 11224 11153
refl 11261
law 11262
subst 11223 11224 10989 11260 11263
subst 10524 11154 10991 11221 11264
subst 10524 10991 10532 11151 11265
subst 10524 10532 10535 10988 11266
subst 10518 193 5 10519 11267
mp 10511 10512 11268
intro 11269
mp 10508 1191 11270
intro 11271
gen 11272
mp 196 10502 11273
intro 11274
dne 11275
intro 11276
gen 11277
mp 347 10500 11278
intro 11279
spec 198 1 1191
imp 229 4046
spec 189 0 1191
spec 11282 1 11283
mp 229 11284 1191
mp 4045 11285 3059
intro 11286
mp 192 11281 11287
intro 11288
gen 11289
mp 338 11280 11290
intro 11291
imp 316 89
all 11293
= 5761 17
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 616 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
* 193 5
spec 300 11305 1191
spec 11304 17 11306
imp 624 89
all 11308
imp 11309 89
spec 11308 1 1191
imp 5768 624
* 381 1
+ 11313 5
= 11314 512
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
imp 4704 11319
imp 11320 89
imp 11321 5080
all 11322
= 309 519
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 307 11328
imp 11329 89
= 519 318
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 307 11335
imp 11336 89
imp 11330 11337
all 11338
all 11339
spec 329 112 1191
spec 11340 17 11341
spec 11323 5 11342
spec 11312 1 11343
mp 316 11344 1191
mp 325 11311 11345
intro 11346
mp 11310 1191 11347
intro 11348
gen 11349
mp 11294 11307 11350
intro 11351
dne 11352
gen 11353
gen 11354
gen 11355
mp 336 11292 11356
intro 11357
mp 315 1191 5900
intro 11359
dne 11360
mp 307 1191 11361
mp 313 1191 1191
intro 11363
intro 11364
mp 315 1191 11365
intro 11366
dne 11367
spec 464 1 1191
= 1 5913
subst 11370 309 127 1191 5921
subst 2038 309 318 5922 11371
mp 319 11369 11372
intro 11373
mp 466 1191 11374
intro 11375
gen 11376
mp 312 11368 11377
intro 11378
dne 11379
mp 322 11362 11380
intro 11381
intro 11382
gen 11383
gen 11384
gen 11385
gen 11386
mp 330 11358 11387
intro 11388
= 289 168
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
imp 287 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 299 11399
all 11400
= 7 168
imp 11402 89
all 11403
imp 11404 89
+ 4232 5
= 11406 0
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 11405 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
ind 299
+ 58 0
= 11418 0
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 220 11423
imp 11424 89
spec 11414 0 1191
mp 220 1191 9694
* 193 0
+ 11428 0
= 11429 0
spec 11420 0 1191
* 6 0
+ 11432 0
= 11433 1
mul0 193
law 11435
add0 11428
law 11437
subst 11434 11428 0 11436 11438
mp 11430 11431 11439
intro 11440
mp 11422 11427 11441
intro 11442
mp 11425 11426 11443
intro 11444
mp 11416 11417 11445
+ 571 5
= 11447 283
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
imp 8787 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
mp 293 1191 1191
intro 11458
intro 11459
mp 295 1191 11460
intro 11461
dne 11462
+ 5953 5
= 11464 561
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
imp 8878 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
= 6 283
imp 11475 89
+ 2861 1
= 11477 561
imp 11478 89
all 11479
imp 11480 89
+ 571 168
= 11482 283
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 11481 11487
imp 11488 89
spec 11472 6 1191
imp 9724 89
+ 907 1
= 11492 5
imp 11493 89
all 11494
imp 11495 89
imp 11491 11496
imp 4366 11497
spec 210 6 1191
spec 11498 283 11499
mp 5052 11500 1191
mp 11476 11501 1191
mp 11481 1191 11502
+ 288 6
= 11504 168
spec 11484 1 1191
+ 568 168
= 11507 1
s 289
s 5943
= 11510 193
refl 11509
law 11512
subst 11511 289 17 1191 11513
addS 288 5
law 11515
subst 11508 11509 168 11514 11516
mp 11505 11506 11517
intro 11518
mp 11486 11503 11519
intro 11520
mp 11489 11490 11521
intro 11522
mp 11474 1191 11523
intro 11524
+ 571 0
= 11526 283
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
imp 4155 11531
imp 11532 89
spec 11472 0 1191
spec 220 112 1191
mp 4155 1191 11535
* 283 193
+ 11537 0
= 11538 168
spec 11528 193 1191
+ 6371 0
= 11541 1
+ 288 283
= 6215 1
+ 64 1
+ 64 168
= 11545 11546
= 1 561
= 1 168
refl 6
law 11550
subst 11549 6 283 1191 11551
refl 283
law 11553
subst 11548 283 6 11552 11554
+ 58 6
refl 11556
law 11557
subst 11547 6 283 11555 11558
subst 11544 11504 168 11517 11559
mulS 283 1
law 11561
add0 11537
law 11563
subst 11542 11537 11543 11562 11564
subst 11542 11543 168 11560 11565
mp 11539 11540 11566
intro 11567
mp 11530 11536 11568
intro 11569
mp 11533 11534 11570
intro 11571
mp 11474 1191 11572
intro 11573
mp 11476 11525 11574
intro 11575
dne 11576
mp 11474 1191 11577
intro 11578
gen 11579
mp 292 11463 11580
intro 11581
dne 11582
intro 11583
mp 295 1191 6104
intro 11585
dne 11586
mp 287 11584 11587
mp 11457 1191 11588
intro 11589
gen 11590
mp 298 1191 11591
intro 11592
dne 11593
intro 11594
gen 11595
mp 11401 11446 11596
gen 11597
mp 301 11389 11598
intro 11599
= 8 283
imp 11601 89
all 11602
imp 11603 89
imp 11604 268
imp 229 11605
all 11606
imp 11607 272
imp 11608 89
imp 11609 89
imp 229 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 280 11615
all 11616
= 8 0
imp 11618 89
all 11619
imp 11620 89
imp 11621 268
imp 229 11622
all 11623
imp 11624 200
imp 11625 89
imp 11626 89
imp 229 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
ind 280
= 59 168
imp 11634 89
all 11635
imp 11636 89
imp 11621 11637
imp 229 11638
all 11639
imp 102 89
imp 11640 11641
imp 11642 89
imp 11643 89
imp 220 11644
imp 11645 89
spec 11630 193 1191
= 216 0
imp 11648 89
all 11649
imp 11650 89
spec 181 0 1191
spec 4160 1 4161
spec 4159 0 11653
mp 229 11654 1191
mp 11621 11655 1191
mp 11651 11652 11656
intro 11657
dne 11658
intro 11659
intro 11660
gen 11661
mp 11640 1191 11662
mp 102 11663 4445
intro 11664
mp 11643 11427 11665
intro 11666
mp 11646 11647 11667
intro 11668
mp 11632 11633 11669
= 8 561
imp 11671 89
all 11672
imp 11673 89
imp 11674 268
imp 229 11675
all 11676
imp 635 89
imp 11677 11678
imp 11679 89
imp 11680 89
imp 229 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
* 5 168
= 216 11687
imp 11688 89
all 11689
imp 11690 89
* 17 283
= 59 11692
imp 11693 89
all 11694
imp 11695 89
imp 11604 11696
imp 229 11697
all 11698
= 113 11687
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
imp 11699 11704
imp 11705 89
imp 11706 89
imp 11691 11707
imp 11708 89
spec 11684 10966 1191
= 216 168
imp 11711 89
all 11712
imp 11713 89
spec 236 1 1191
spec 235 6 11715
mp 229 11716 1191
spec 220 5 1191
mp 11714 11717 11718
mp 11691 1191 11719
imp 11549 89
= 70 112
imp 11722 89
all 11723
imp 11724 89
= 70 148
imp 11726 89
all 11727
imp 11728 89
imp 11725 11729
spec 249 1 1191
spec 248 5 11731
spec 11730 168 11732
imp 363 416
imp 229 11734
spec 11735 1 1191
mp 229 11736 1191
spec 251 17 8996
spec 209 168 6477
mp 11604 11739 1191
mp 11721 11740 1191
mp 287 11738 11741
mp 264 11737 11742
mp 268 11733 11743
mp 11696 1191 11744
intro 11745
= 64 11687
spec 11694 5 1191
= 9117 11692
subst 825 1 168 1191 3058
* 1 283
= 288 11751
spec 66 168 1191
spec 11752 5 11753
subst 11749 168 1 11750 11754
mp 11747 11748 11755
intro 11756
mp 11696 1191 11757
intro 11758
mp 11721 11746 11759
intro 11760
dne 11761
intro 11762
intro 11763
gen 11764
mp 11699 1191 11765
= 8 11687
imp 11767 89
all 11768
imp 11769 89
spec 3422 1 3423
spec 4438 10966 11771
mp 121 11772 1191
spec 259 1 1191
spec 258 6 11774
mp 11714 11775 11718
mp 11770 11773 11776
mp 11703 11766 11777
intro 11778
mp 11706 11720 11779
intro 11780
mp 11709 11710 11781
intro 11782
intro 11783
mp 121 1191 1191
intro 11785
intro 11786
mp 273 1191 11787
intro 11788
dne 11789
mp 121 11784 11790
intro 11791
mp 271 1191 1191
intro 11793
intro 11794
mp 273 1191 11795
intro 11796
dne 11797
mp 271 11792 11798
intro 11799
mp 274 1191 1191
intro 11801
intro 11802
mp 276 1191 11803
intro 11804
dne 11805
mp 274 11800 11806
intro 11807
mp 276 1191 5013
intro 11809
dne 11810
mp 229 11808 11811
intro 11812
mp 277 11813 1191
mp 11686 1191 11814
intro 11815
gen 11816
mp 279 1191 11817
intro 11818
dne 11819
intro 11820
gen 11821
mp 11617 11670 11822
gen 11823
mp 282 11600 11824
intro 11825
+ 3690 1
= 11827 69
imp 11828 89
all 11829
imp 11830 89
= 25 3690
imp 11832 89
all 11833
imp 11834 89
= 113 7978
imp 11836 89
all 11837
imp 11838 89
+ 7978 1
= 11840 5
imp 11841 89
all 11842
imp 11843 89
imp 11844 121
imp 11839 11845
spec 4439 3686 4440
spec 11846 59 11847
= 5 3686
spec 4449 3686 4450
= 1 3690
refl 3686
law 11852
subst 11851 3686 5 3696 11853
mp 11849 11850 11854
mp 11835 11848 11855
= 11840 148
imp 11857 89
all 11858
imp 11859 89
imp 229 11860
imp 8809 11861
= 147 743
imp 11863 89
all 11864
imp 11865 89
imp 108 11866
imp 6674 11867
all 11868
+ 3882 1
= 11870 148
imp 11871 89
all 11872
imp 11873 89
imp 108 11874
imp 4199 11875
all 11876
all 11877
spec 157 5 1191
spec 11878 5 11879
spec 11869 51 11880
spec 11862 1 11881
mp 5044 11882 5046
mp 229 11883 1191
mp 11831 11856 11884
intro 11885
gen 11886
gen 11887
mp 260 11826 11888
intro 11889
+ 9727 1
= 11891 9725
imp 11892 89
all 11893
imp 11894 89
= 7856 18
imp 11896 89
all 11897
imp 11898 89
imp 11899 4436
all 11900
spec 166 5 1191
spec 11901 1 11902
spec 164 51 11903
= 169 9725
imp 11905 89
all 11906
imp 11907 89
= 11891 168
imp 11909 89
all 11910
imp 11911 89
+ 8140 1
= 11913 283
imp 11914 89
all 11915
imp 11916 89
= 11913 5
imp 11918 89
all 11919
imp 11920 89
imp 4366 11921
imp 11917 11922
+ 7308 1
= 11924 17
imp 11925 89
all 11926
imp 11927 89
= 11924 5
imp 11929 89
all 11930
imp 11931 89
imp 108 11932
imp 11928 11933
all 11934
spec 125 9725 1191
spec 11935 6 11936
spec 11923 9752 11937
= 9725 6
imp 9729 11921
spec 110 9725 1191
spec 11940 6 11941
subst 11549 6 7295 9741 11551
subst 9729 7295 6 11943 9726
mp 11939 11942 11944
mp 11912 11938 11945
= 7 9725
imp 11947 89
all 11948
imp 11949 89
imp 186 4366
imp 4216 11951
spec 5110 193 5111
spec 11952 9752 11953
mp 173 11954 1191
= 193 9752
imp 9751 186
spec 110 193 1191
spec 11957 9752 11958
subst 9755 9752 216 9754 9768
subst 9751 216 9752 11960 9770
mp 11956 11959 11961
mp 11950 11955 11962
mp 11908 11946 11963
mp 11895 11904 11964
intro 11965
gen 11966
gen 11967
mp 253 11890 11968
intro 11969
= 3481 348
imp 11971 89
all 11972
imp 11973 89
* 112 64
= 11975 69
spec 11972 64 1191
* 127 7788
= 11978 1
* 238 5
* 743 17
= 11981 9117
refl 11980
law 11983
subst 11982 238 17 1191 11984
= 1 11981
spec 8495 1 8496
spec 8023 5 11987
subst 11986 11980 11975 11988 11984
subst 11979 11980 69 11985 11989
mp 11976 11977 11990
intro 11991
mp 11974 1191 11992
intro 11993
gen 11994
mp 241 1191 11995
intro 11996
dne 11997
intro 11998
gen 11999
gen 12000
gen 12001
mp 250 11970 12002
intro 12003
+ 9289 1
= 12005 69
imp 12006 89
all 12007
imp 12008 89
= 216 9289
imp 12010 89
all 12011
imp 12012 89
= 12005 5
imp 12014 89
all 12015
imp 12016 89
imp 12017 229
imp 12013 12018
spec 4160 9289 4161
spec 12019 59 12020
= 51 9289
= 51 1
imp 12023 229
spec 110 51 1191
spec 12024 9289 12025
= 1 9289
refl 9289
law 12028
subst 12027 9289 51 9304 12029
mp 12022 12026 12030
mp 12013 12021 12031
= 12005 148
imp 12033 89
all 12034
imp 12035 89
imp 229 12036
imp 493 12037
= 6685 743
imp 12039 89
all 12040
imp 12041 89
imp 108 12042
imp 359 12043
all 12044
spec 6700 5 6701
spec 12045 51 12046
spec 12038 1 12047
mp 225 12048 1191
mp 229 12049 1191
mp 12009 12032 12050
intro 12051
intro 12052
gen 12053
gen 12054
mp 237 12004 12055
intro 12056
spec 4164 1 4165
mp 97 12058 8769
gen 12059
mp 221 12057 12060
intro 12061
spec 5110 1 5111
spec 8763 5 12063
spec 4424 1 4425
mp 108 12065 1191
mp 187 12066 1191
mp 186 12064 12067
mp 204 12068 1191
mp 5096 5097 12069
intro 12070
dne 12071
intro 12072
intro 12073
gen 12074
gen 12075
mp 215 12062 12076
intro 12077
mp 192 11281 1191
= 562 112
imp 12080 89
all 12081
imp 12082 89
spec 12081 1 1191
+ 561 5
= 12085 1
= 1 133
refl 135
law 12088
subst 12087 135 17 1191 12089
subst 781 17 135 12090 3549
= 12085 128
+ 51 1025
+ 112 193
+ 127 6
= 1 12095
= 12095 1
+ 112 216
+ 127 7295
= 12099 1
+ 51 113
+ 51 4641
= 12102 216
spec 7532 1 7533
refl 12101
law 12105
subst 12103 113 1025 12104 12106
+ 127 216
+ 51 128
= 12108 12109
spec 7544 51 7545
spec 12110 1 12111
subst 12100 12101 12093 12107 12112
= 12095 128
refl 12094
law 12115
subst 12114 193 216 9770 12116
subst 12097 12098 12093 12113 12117
subst 12096 12094 12093 12118 12116
+ 7933 1
+ 7277 5
= 12121 1
+ 7277 1
= 12123 12109
spec 9164 112 9165
spec 12124 1 12125
subst 12122 12101 12093 12107 12126
= 12085 13
refl 665
law 12129
subst 12128 283 7933 8157 12130
subst 12086 12120 12093 12127 12131
subst 12086 12093 12094 12119 12132
subst 12092 193 5 10519 12133
subst 12086 135 17 12091 12134
mp 816 12084 12135
intro 12136
mp 12083 1191 12137
intro 12138
gen 12139
mp 196 12079 12140
intro 12141
dne 12142
mp 819 1191 12143
intro 12144
= 112 1
subst 3822 0 1 3059 3830
subst 12146 25 5 1191 12147
mp 37 1191 12148
intro 12149
dne 12150
mp 819 1191 12151
intro 12152
mp 192 12145 12153
intro 12154
dne 12155
mp 819 1191 12156
intro 12157
gen 12158
mp 107 1191 12159
intro 12160
dne 12161
intro 12162
intro 12163
gen 12164
gen 12165
mp 211 12078 12166
intro 12167
imp 186 89
= 8 168
imp 12170 89
all 12171
imp 12172 89
imp 12169 12173
all 12174
imp 206 12175
all 12176
imp 97 89
imp 12178 11621
all 12179
ind 206
mp 97 1191 8769
intro 12182
dne 12183
intro 12184
gen 12185
mp 12180 12181 12186
= 25 283
imp 12188 89
all 12189
imp 12190 89
spec 175 1 1191
spec 174 17 12192
imp 11678 363
spec 12194 1 1191
imp 635 4183
spec 175 17 1191
spec 12196 1 12197
mp 121 12198 1191
subst 3408 193 5 10519 12199
mp 819 1191 12200
intro 12201
mp 272 12195 12202
mp 264 12193 12203
subst 11674 193 5 10519 12204
mp 12191 1191 12205
intro 12206
gen 12207
mp 196 12079 12208
intro 12209
dne 12210
mp 12173 1191 12211
intro 12212
spec 97 6 1191
subst 11604 0 1 3059 12214
mp 12173 1191 12215
intro 12216
mp 192 12213 12217
intro 12218
dne 12219
intro 12220
gen 12221
intro 12222
gen 12223
mp 12177 12187 12224
mp 207 12168 12225
intro 12226
= 193 0
imp 12228 89
= 6 193
imp 12230 89
all 12231
imp 12232 89
imp 12229 12233
imp 198 12234
all 12235
= 0 0
imp 12237 89
= 0 193
imp 12239 89
all 12240
imp 12241 89
imp 12238 12242
ind 198
mp 12237 1191 4053
intro 12245
dne 12246
intro 12247
mp 12243 12244 12248
= 193 193
spec 12231 1 1191
refl 193
law 12252
mp 12250 12251 12253
intro 12254
intro 12255
intro 12256
gen 12257
mp 12236 12249 12258
mp 199 12227 12259
intro 12260
mp 186 12064 1191
spec 110 1 1191
spec 109 5 12263
mp 825 12264 1800
mp 204 12262 12265
mp 5096 5097 12266
intro 12267
intro 12268
gen 12269
gen 12270
mp 190 12261 12271
intro 12272
nz 1
law 12274
+ 5 193
= 12276 3065
+ 1 6
= 12278 3053
= 6 0
imp 12279 12280
+ 1 168
= 12282 13
= 168 5
imp 12283 12284
all 12285
spec 46 193 1191
spec 12286 0 12287
spec 12281 5 12288
+ 17 6
= 12290 1
= 1 3825
refl 3065
law 12293
subst 12292 3065 5 3694 12294
subst 9708 5 3065 12295 1191
+ 17 7295
= 12297 1
+ 17 216
= 12299 9718
spec 7385 51 7386
spec 12300 1 12301
subst 12298 8622 9705 9716 12302
= 12290 25
refl 12276
law 12305
subst 12304 193 216 9770 12306
subst 12291 8621 9705 12303 12307
subst 12291 9705 7 9746 12308
subst 12291 7 3065 12296 12309
mp 12277 12289 12310
mp 12228 12275 12311
mp 89 1191 12312
intro 12313
gen 12314
mp 179 1191 12315
intro 12316
dne 12317
intro 12318
gen 12319
mp 182 12273 12320
intro 12321
spec 4214 1 1191
+ 283 5
= 12324 193
= 1 135
refl 25
law 12327
subst 12326 25 5 1191 12328
subst 802 5 25 12329 1288
= 12324 1
+ 51 42
s 25
s 135
= 1 12334
= 12334 1
+ 42 51
+ 1065 51
= 12338 1
+ 1 9709
spec 8623 17 8625
+ 1 9727
+ 5 8140
= 12343 8
refl 12342
law 12345
subst 12344 9727 9709 10135 12346
spec 1880 51 1882
subst 12339 12342 12340 12347 12348
subst 12339 12340 12332 12341 12349
s 42
= 1 12338
+ 42 0
s 12353
+ 1065 0
s 12355
= 12356 193
add0 42
law 12358
refl 12354
law 12360
subst 12357 12353 42 12359 12361
addS 42 0
law 12363
subst 12339 12354 12351 12362 12364
refl 12337
law 12366
subst 12352 12337 12351 12365 12367
= 12334 193
spec 3839 1 3840
refl 12333
law 12371
subst 12369 25 42 12370 12372
subst 12336 12351 12337 12368 12373
subst 12336 12337 12332 12350 12374
subst 12335 12333 12332 12375 12372
+ 7933 5
= 12377 1
+ 51 135
= 12379 216
refl 9718
law 12381
subst 12380 25 42 12370 12382
= 12120 12101
spec 9164 17 9165
spec 12384 1 12385
subst 12378 9718 12332 12383 12386
= 12324 13
refl 169
law 12389
subst 12388 168 9709 10148 12390
subst 12331 9717 12332 12387 12391
subst 12331 12332 12333 12376 12392
subst 12325 25 5 12330 12393
mp 170 12323 12394
intro 12395
mp 4216 1191 12396
intro 12397
gen 12398
mp 107 1191 12399
intro 12400
dne 12401
intro 12402
gen 12403
gen 12404
mp 176 12322 12405
intro 12406
spec 130 1 1191
+ 113 5
= 12409 18
= 7856 113
= 4641 112
imp 12411 12412
= 4469 8
= 4468 5
imp 12414 12415
all 12416
spec 40 113 1191
spec 12417 17 12418
spec 12413 5 12419
+ 4641 17
= 12421 1
+ 1 1065
+ 133 5
= 1 12424
= 12424 1
+ 1616 5
= 12427 1
+ 5 1025
spec 32 112 7401
+ 17 4641
= 12431 25
refl 1879
law 12433
subst 12432 113 1025 12104 12434
+ 1616 1
+ 17 128
= 12436 12437
spec 7039 112 7040
spec 12438 1 12439
subst 12428 1879 12429 12435 12440
subst 12428 12429 12423 12430 12441
= 12424 13
spec 7532 5 7533
refl 159
law 12445
subst 12443 135 1065 12444 12446
subst 12426 1878 12423 12442 12447
subst 12425 159 12423 12448 12446
+ 1025 5
+ 2506 17
= 12451 1
+ 1 135
+ 5 133
= 12454 8
refl 12453
law 12456
subst 12455 135 1065 12444 12457
+ 2506 1
= 12459 7553
spec 22 112 1881
spec 12460 5 12461
subst 12452 12453 12423 12458 12462
= 12421 42
refl 12409
law 12465
subst 12464 113 1025 12104 12466
subst 12422 12450 12423 12463 12467
subst 12422 12423 159 12449 12468
subst 12422 159 18 1191 12469
mp 12410 12420 12470
mp 114 12408 12471
intro 12472
mp 132 1191 12473
intro 12474
gen 12475
mp 162 1191 12476
intro 12477
dne 12478
intro 12479
gen 12480
gen 12481
gen 12482
mp 167 12407 12483
intro 12484
* 364 112
+ 12486 1
= 12487 146
imp 12488 89
all 12489
imp 12490 89
* 512 127
+ 12492 1
= 12493 12486
imp 12494 89
all 12495
imp 12496 89
+ 7764 3481
+ 12486 12498
= 12499 146
spec 12495 12498 1191
+ 7789 64
+ 12492 12502
= 12503 4367
= 1 6923
refl 475
law 12506
subst 12505 475 127 1191 12507
subst 1790 127 475 12508 1792
* 6923 5
+ 7789 12510
+ 12492 12511
* 6923 1
= 12512 12513
= 1 4641
refl 113
law 12516
subst 12515 113 17 1191 12517
subst 781 17 113 12518 3549
= 12512 1
+ 7764 7904
+ 4392 12521
+ 64 12522
* 475 113
* 6923 4641
= 1 12525
= 12525 1
* 2199 1025
+ 17 512
* 12529 2506
= 12530 1
+ 64 7764
+ 4392 7904
+ 12532 12533
+ 7788 7789
* 127 512
+ 6982 12536
+ 12535 12537
= 12538 1
+ 7764 12533
+ 64 12540
+ 7789 12537
+ 7788 12542
= 12543 7807
+ 7789 7009
+ 6982 9149
= 12545 12546
spec 10192 4392 10193
spec 12547 7904 12548
refl 12541
law 12550
subst 12544 12540 12522 12549 12551
+ 12535 1
+ 7788 9149
= 12553 12554
spec 7924 7764 7925
spec 12555 12533 12556
subst 12539 12541 12523 12552 12557
* 5 1025
* 364 1025
+ 12559 12560
* 17 2506
* 512 2506
+ 12562 12563
= 12564 1
+ 12532 12560
+ 12535 12563
= 12567 12553
= 12563 1
+ 7292 12486
+ 3917 12492
= 12571 1
+ 4392 12486
+ 6982 12492
= 12574 7009
spec 7619 112 7620
refl 12573
law 12577
subst 12575 12486 7904 12576 12578
+ 1 12492
= 12571 12580
refl 12570
law 12582
subst 12581 7292 4392 7621 12583
subst 12572 12573 12533 12579 12584
* 512 8
+ 3917 7618
= 12586 12587
* 519 8
+ 3943 10336
= 12589 12590
all 12591
spec 74 364 1191
spec 12592 1 12593
spec 12588 112 12594
subst 12569 12570 12533 12585 12595
refl 12566
law 12597
subst 12568 12560 12533 12596 12598
+ 1 12563
= 12564 12600
= 12562 1
+ 59 7764
+ 69 7789
= 12604 10014
refl 12603
law 12606
subst 12605 59 64 9209 12607
spec 7146 1 7147
spec 72 112 12609
subst 12602 12603 12532 12608 12610
refl 12561
law 12612
subst 12601 12559 12532 12611 12613
subst 12565 12566 12534 12599 12614
* 12529 1
+ 70 7618
= 12616 12617
* 135 1
+ 238 59
= 12619 12620
all 12621
spec 80 5 1191
spec 12622 364 12623
spec 12618 1025 12624
subst 12531 12561 12534 12615 12625
subst 12531 12534 12523 12558 12626
* 2199 113
* 12529 4641
= 12629 12616
refl 12628
law 12631
subst 12630 113 1025 12104 12632
* 1 4641
= 12525 12634
spec 7239 5 7240
refl 12524
law 12637
subst 12635 475 2199 12636 12638
subst 12527 12628 12528 12633 12639
subst 12527 12528 12523 12627 12640
subst 12526 12524 12523 12641 12638
+ 4392 7764
+ 64 12643
+ 7904 12644
+ 6982 7789
+ 7788 12646
+ 12536 12647
= 12648 1
+ 7904 12643
+ 64 12650
+ 12536 12646
+ 7788 12652
= 12653 7807
= 12652 1
+ 7904 7764
+ 4392 12656
+ 12536 7789
+ 6982 12658
= 12659 7009
+ 12536 1
+ 1 12536
= 12661 12662
spec 15 7904 1191
spec 12663 7764 12664
refl 12657
law 12666
subst 12660 12656 12521 12665 12667
+ 12536 7009
+ 6982 12661
= 12669 12670
* 364 519
+ 12672 8
+ 12672 1
+ 5 12674
= 12673 12675
all 12676
spec 34 7904 1191
spec 12677 4392 12678
spec 12671 7764 12679
subst 12655 12657 12522 12668 12680
refl 12651
law 12682
subst 12654 12650 12522 12681 12683
+ 12536 7807
+ 7788 12661
= 12685 12686
spec 12677 64 12678
spec 12687 12643 12688
subst 12649 12651 12523 12684 12689
* 475 1
+ 7764 12691
+ 7904 12692
+ 12536 12511
= 12694 12661
= 12511 1
+ 64 4392
+ 7764 12697
+ 7788 6982
+ 7789 12699
= 12700 1
+ 7764 4392
+ 64 12702
+ 7789 6982
+ 7788 12704
= 12705 7807
spec 10015 4392 10016
refl 12703
law 12708
subst 12706 12702 12643 12707 12709
+ 7789 7807
= 12711 12554
spec 10192 64 10193
spec 12712 4392 12713
subst 12701 12703 12644 12710 12714
= 12511 9149
= 12510 1
* 2199 1
* 12529 5
= 12719 1
+ 59 7292
+ 69 3917
= 12722 1
+ 64 7292
+ 7788 3917
= 12725 7807
refl 12724
law 12727
subst 12726 7292 4392 7621 12728
= 12722 7625
refl 12721
law 12731
subst 12730 59 64 9209 12732
subst 12723 12724 12697 12729 12733
spec 12618 1 12624
subst 12720 12721 12697 12734 12735
= 12510 64
refl 12691
law 12738
subst 12737 475 2199 12636 12739
subst 12717 12718 12697 12736 12740
refl 12692
law 12742
subst 12716 12691 12697 12741 12743
subst 12696 12698 12644 12715 12744
refl 12693
law 12746
subst 12695 12692 12644 12745 12747
+ 1 12511
= 12512 12749
+ 12486 12692
refl 12751
law 12752
subst 12750 12486 7904 12576 12753
subst 12520 12693 12645 12748 12754
subst 12520 12645 12523 12690 12755
subst 12520 12523 12524 12642 12756
subst 12514 113 17 12519 12757
subst 12504 475 127 12509 12758
mp 12500 12501 12759
intro 12760
mp 12497 1191 12761
intro 12762
gen 12763
mp 116 1191 12764
intro 12765
dne 12766
mp 12491 1191 12767
intro 12768
gen 12769
mp 131 1191 12770
intro 12771
dne 12772
intro 12773
intro 12774
gen 12775
gen 12776
gen 12777
gen 12778
mp 158 12485 12779
intro 12780
+ 364 112
+ 12782 1
= 12783 133
imp 12784 89
all 12785
imp 12786 89
+ 512 127
+ 12788 1
= 12789 12782
imp 12790 89
all 12791
imp 12792 89
+ 12782 8
= 12794 133
spec 12791 8 1191
+ 12788 18
= 12797 1025
+ 6923 1
= 12797 12799
= 12797 1
+ 5 1683
+ 1 12802
+ 475 113
+ 6923 4641
= 1 12805
= 12805 1
+ 2199 1025
+ 12529 2506
= 12809 1
+ 1 1683
+ 5 12811
spec 32 1683 7401
+ 364 1025
+ 5 12814
+ 512 2506
+ 17 12816
= 12817 25
= 12816 1
+ 1 12782
+ 5 12788
= 12821 8
spec 7239 112 7240
refl 12820
law 12824
subst 12822 12782 1683 12823 12825
+ 512 8
+ 5 4200
= 12827 12828
+ 519 8
+ 5 1761
= 12830 12831
all 12832
spec 34 364 1191
spec 12833 1 12834
spec 12829 112 12835
subst 12819 12820 12811 12826 12836
refl 12815
law 12838
subst 12818 12814 12811 12837 12839
+ 12529 1
+ 17 4200
= 12841 12842
spec 7039 364 7040
spec 12843 1025 12844
subst 12810 12815 12812 12840 12845
subst 12810 12812 12803 12813 12846
+ 2199 113
+ 12529 4641
= 12849 12841
refl 12848
law 12851
subst 12850 113 1025 12104 12852
+ 1 4641
= 12805 12854
refl 12804
law 12856
subst 12855 475 2199 12636 12857
subst 12807 12848 12808 12853 12858
subst 12807 12808 12803 12847 12859
subst 12806 12804 12803 12860 12857
+ 1683 13
+ 1719 904
= 12863 1
+ 1 2199
+ 112 12865
+ 5 12529
+ 127 12867
= 12868 1
+ 112 2199
+ 1 12870
+ 127 12529
+ 5 12872
= 12873 8
+ 127 25
= 12875 12437
spec 7544 5 7545
spec 12876 364 12877
refl 12871
law 12879
subst 12874 12870 12802 12878 12880
spec 7554 2199 7555
subst 12869 12871 12803 12881 12882
+ 364 13
+ 112 12884
+ 512 904
+ 127 12886
= 12887 128
= 12886 1
+ 1 475
+ 5 6923
= 12891 8
refl 12890
law 12893
subst 12892 475 2199 12636 12894
spec 12829 5 12835
subst 12889 12890 12865 12895 12896
refl 12885
law 12898
subst 12888 12884 12865 12897 12899
+ 1719 1
+ 127 4200
= 12901 12902
+ 475 1
= 12904 7541
all 12905
spec 23 112 1191
spec 12906 364 12907
spec 12903 13 12908
subst 12864 12885 12866 12900 12909
subst 12864 12866 12803 12883 12910
+ 1683 8
+ 1719 18
= 12913 12901
refl 12912
law 12915
subst 12914 8 13 7344 12916
+ 1 18
= 12797 12918
refl 12794
law 12920
subst 12919 12782 1683 12823 12921
subst 12801 12912 12862 12917 12922
subst 12801 12862 12803 12911 12923
subst 12801 12803 12804 12861 12924
subst 12800 113 17 12519 12925
subst 12798 475 127 12509 12926
mp 12795 12796 12927
intro 12928
mp 12793 1191 12929
intro 12930
gen 12931
mp 116 1191 12932
intro 12933
dne 12934
mp 12787 1191 12935
intro 12936
gen 12937
mp 131 1191 12938
intro 12939
dne 12940
intro 12941
intro 12942
gen 12943
gen 12944
gen 12945
gen 12946
mp 145 12781 12947
intro 12948
= 7552 17
spec 4197 8 1191
+ 364 18
= 12952 1
= 12952 13
= 1 4468
subst 12955 4641 112 1191 4648
subst 1802 112 4641 12956 1804
+ 1 2506
+ 4468 5
= 1 12959
= 12959 1
+ 4842 5
= 12962 1
+ 5 1798
spec 32 127 7401
+ 17 475
= 12966 25
spec 7309 1 7310
refl 7553
law 12969
subst 12967 128 1798 12968 12970
+ 4842 1
+ 17 3411
= 12972 12973
spec 7039 127 7040
spec 12974 1 12975
subst 12963 7553 12964 12971 12976
subst 12963 12964 12958 12965 12977
= 12959 13
spec 7309 5 7310
refl 7856
law 12981
subst 12979 4641 2506 12980 12982
subst 12961 12459 12958 12978 12983
subst 12960 7856 12958 12984 12982
+ 127 13
+ 364 904
= 12987 1
+ 5 4468
= 12989 8
refl 12854
law 12991
subst 12990 4641 2506 12980 12992
all 12829
spec 34 127 1191
spec 12994 1 12995
spec 7543 5 12996
subst 12988 12854 12958 12993 12997
= 12952 3411
refl 7552
law 13000
subst 12999 8 13 7344 13001
subst 12953 12986 12958 12998 13002
subst 12953 12958 7856 12985 13003
subst 12954 4641 112 12957 13004
subst 12953 113 17 12519 13005
mp 12950 12951 13006
intro 13007
mp 4199 1191 13008
intro 13009
gen 13010
mp 116 1191 13011
intro 13012
dne 13013
mp 4436 1191 13014
intro 13015
gen 13016
mp 116 1191 13017
intro 13018
dne 13019
intro 13020
intro 13021
gen 13022
gen 13023
gen 13024
mp 126 12949 13025
intro 13026
= 3065 1
spec 106 0 1191
= 3825 1
subst 13030 5 1 1191 3694
mp 13028 13029 13031
intro 13032
intro 13033
gen 13034
gen 13035
mp 111 13027 13036
intro 13037
= 9752 193
spec 100 51 1191
= 1 6
subst 13041 193 216 9770 12253
subst 9756 216 193 13042 9754
mp 13039 13040 13043
intro 13044
gen 13045
mp 103 13038 13046
intro 13047
spec 95 1 1191
spec 3 1 1191
mp 3 13049 13050
intro 13051
gen 13052
mp 98 13048 13053
intro 13054
= 3053 1
spec 90 0 1191
mp 13056 13057 9760
intro 13058
gen 13059
mp 93 13055 13060
intro 13061
* 69 193
* 5 193
* 17 13064
= 13063 13065
imp 84 13066
all 13067
* 59 0
* 1 0
* 5 13070
= 13069 13071
ind 84
* 69 0
= 13074 1
= 3557 70
= 1 3553
mul0 1
law 13078
refl 13070
law 13080
subst 13077 13070 0 13079 13081
refl 3553
law 13083
subst 13076 0 13070 13082 13084
= 1 3557
subst 13086 3553 0 3564 13084
subst 4045 3553 13071 13085 13087
mul0 59
law 13089
subst 13075 0 13071 13088 13090
mp 13072 13073 13091
* 348 6
= 13093 1
+ 82 69
* 348 5
+ 13096 348
= 13097 1
+ 83 69
+ 10442 348
= 13100 1
+ 59 5
* 17 13102
+ 69 17
* 112 13104
= 13105 238
* 17 6
= 1 13107
mulS 5 1
law 13109
refl 13064
law 13111
subst 13108 13064 13102 13110 13112
refl 13103
law 13114
subst 13106 13102 13064 13113 13115
= 1 13105
+ 69 1
* 112 13118
+ 10442 238
= 13119 13120
spec 7991 59 7992
spec 13121 5 13122
subst 13117 13103 13099 13123 13115
subst 13101 13103 13065 13116 13124
= 13097 9514
refl 13095
law 13127
subst 13126 82 83 1191 13128
subst 13098 13099 13065 13125 13129
mulS 69 1
law 13131
subst 13094 13095 13065 13130 13132
intro 13133
gen 13134
mp 13068 13092 13135
gen 13136
gen 13137
mp 87 13062 13138
intro 13139
* 844 5
= 13141 1
* 1 18
* 5 844
= 13144 1
+ 9117 64
+ 7764 7788
= 13147 1
+ 70 64
+ 148 7788
+ 148 1
= 13150 13151
spec 66 1 1191
spec 65 5 13153
refl 13149
law 13155
subst 13152 64 59 13154 13156
+ 1 7788
= 13147 13158
spec 65 17 13153
refl 13146
law 13161
subst 13159 9117 70 13160 13162
subst 13148 13149 77 13157 13163
* 5 113
+ 7764 59
= 13165 13166
spec 73 17 7182
spec 13167 5 13168
subst 13145 13146 77 13164 13169
* 844 1
* 1 844
= 13171 13172
spec 66 18 1191
spec 13173 1 13174
subst 13142 13143 77 13170 13175
gen 13176
gen 13177
gen 13178
mp 81 13140 13179
intro 13180
* 17 12276
* 17 193
+ 69 13183
= 13182 13184
imp 72 13185
all 13186
* 5 3053
+ 59 3553
= 13188 13189
ind 72
* 17 3065
= 13192 1
= 69 1
+ 59 0
+ 69 0
= 13196 13118
refl 13195
law 13198
subst 13197 0 3553 13087 13199
= 1 13196
add0 59
law 13202
subst 13201 13195 59 13203 13199
subst 13194 13195 13189 13200 13204
= 13192 70
refl 13188
law 13207
subst 13206 3053 1 9760 13208
subst 13193 59 13189 13205 13209
mp 13190 13191 13210
* 112 12290
= 13212 1
* 17 9
s 18
* 112 13215
= 13216 1
+ 68 17
* 112 18
+ 13219 112
= 13220 1
+ 71 17
+ 348 148
+ 13223 112
= 13224 1
+ 70 17
+ 69 13226
+ 148 112
+ 348 13228
+ 348 1
= 13229 13230
* 112 6
= 1 13232
mulS 17 1
law 13234
refl 13183
law 13236
subst 13233 13183 13226 13235 13237
refl 13227
law 13239
subst 13231 13226 13183 13238 13240
+ 13223 1
+ 348 13151
= 13242 13243
+ 733 5
+ 13245 1
+ 733 8
= 13246 13247
all 13248
spec 23 69 1191
spec 13249 70 13250
spec 13244 17 13251
subst 13225 13227 13184 13241 13252
= 13220 1025
refl 13218
law 13255
subst 13254 68 71 1191 13256
subst 13221 13222 13184 13253 13257
mulS 17 8
law 13259
subst 13217 13218 13184 13258 13260
= 13212 238
addS 5 1
law 13263
refl 13182
law 13265
subst 13262 12276 9 13264 13266
subst 13213 13214 13184 13261 13267
intro 13268
gen 13269
mp 13187 13211 13270
gen 13271
gen 13272
mp 75 13181 13273
intro 13274
= 13064 11305
imp 65 13276
all 13277
= 13070 48
ind 65
= 3553 1
* 0 5
= 1 13282
spec 49 1 1191
refl 48
law 13285
subst 13283 48 0 13284 13286
subst 13281 0 48 13287 13079
mp 13279 13280 13288
= 13107 1
= 13104 1
+ 64 5
* 6 17
= 1 13293
spec 62 1 1191
spec 61 5 13295
refl 11305
law 13297
subst 13294 11305 13292 13296 13298
= 13104 42
refl 13102
law 13301
subst 13300 59 64 1191 13302
subst 13291 13292 11305 13299 13303
subst 13290 13102 11305 13304 13110
intro 13305
gen 13306
mp 13278 13289 13307
gen 13308
mp 67 13275 13309
intro 13310
* 6 193
+ 13064 193
= 13312 13313
imp 61 13314
all 13315
+ 13070 0
= 11428 13317
ind 61
= 11432 1
+ 3553 0
= 1 13321
add0 13070
law 13323
refl 13317
law 13325
subst 13322 13317 13070 13324 13326
subst 4045 13070 13317 13327 13082
subst 13320 0 13317 13328 11436
mp 13318 13319 13329
* 168 6
= 13331 1
+ 4229 168
= 13333 1
+ 60 6
+ 69 5
+ 13336 168
= 13337 1
+ 60 5
s 13339
+ 13336 17
s 13341
= 13342 1
+ 13102 1
s 13344
+ 13104 5
s 13346
= 13347 1
+ 13102 193
+ 13104 6
= 13350 12278
refl 13349
law 13352
subst 13351 13102 13064 13113 13353
= 1 13350
addS 13102 1
law 13356
subst 13355 13349 13345 13357 13353
subst 13348 13349 13313 13354 13358
= 13342 193
+ 13336 1
+ 13118 5
= 13361 13362
+ 445 1
+ 13230 5
= 13364 13365
all 13366
spec 29 59 1191
spec 13367 1 13368
spec 13363 5 13369
refl 13340
law 13371
subst 13360 13339 13344 13370 13372
subst 13343 13345 13313 13359 13373
addS 60 5
law 13375
subst 13338 13340 13313 13374 13376
= 13333 12282
subst 13378 58 60 1191 11558
subst 13334 13335 13313 13377 13379
mulS 6 1
law 13381
subst 13332 11556 13313 13380 13382
intro 13383
gen 13384
mp 13316 13330 13385
gen 13386
mp 63 13311 13387
intro 13388
* 51 193
= 13390 193
imp 56 13391
all 13392
* 51 0
= 13394 0
ind 56
mul0 51
law 13397
mp 13395 13396 13398
* 51 6
= 13400 1
+ 55 51
+ 7602 51
= 13403 1
+ 55 0
s 13405
+ 7602 0
s 13407
= 13408 1
s 55
s 7602
= 13411 193
refl 13410
law 13413
subst 13412 55 1 1191 13414
= 13408 193
add0 55
law 13417
refl 13406
law 13419
subst 13416 13405 55 13418 13420
subst 13409 13410 193 13415 13421
addS 55 0
law 13423
subst 13404 13406 193 13422 13424
mulS 51 1
law 13426
subst 13401 13402 193 13425 13427
intro 13428
gen 13429
mp 13393 13399 13430
mp 57 13389 13431
intro 13432
= 3686 1
+ 13070 1
+ 3553 5
= 13436 1
= 13436 13
refl 13435
law 13439
subst 13438 13070 0 13079 13440
subst 13437 2 1 13050 13441
mulS 1 0
law 13443
subst 13434 13435 1 13442 13444
gen 13445
mp 54 13433 13446
intro 13447
* 0 193
= 13449 0
imp 49 13450
all 13451
* 0 0
= 13453 0
ind 49
mul0 0
law 13456
mp 13454 13455 13457
* 0 6
= 13459 1
+ 48 0
+ 13282 0
= 13462 1
add0 48
law 13464
subst 13463 48 0 1191 13465
mulS 0 1
law 13467
subst 13460 13461 0 13466 13468
intro 13469
gen 13470
mp 13452 13458 13471
mp 50 13448 13472
intro 13473
= 113 25
imp 13475 1782
= 128 8
imp 13477 3949
all 13478
spec 40 17 1191
spec 13479 5 13480
spec 13476 1 13481
= 135 1
= 1065 1
spec 14 5 9753
subst 13484 13 8 13485 1191
subst 13483 42 8 13486 12370
mp 36 13482 13487
intro 13488
gen 13489
gen 13490
gen 13491
mp 47 13474 13492
intro 13493
+ 17 193
= 13495 12276
imp 13496 37
imp 38 13497
all 13498
= 3065 3053
imp 13500 104
ind 38
subst 13030 3053 1 9760 1191
subst 750 3065 1 13503 12295
intro 13504
mp 13501 13502 13505
= 12333 9
inj 25 8
law 13508
+ 112 6
= 13510 1
subst 13511 12276 9 13264 1191
= 1 13510
addS 17 1
law 13514
refl 13495
law 13516
subst 13513 13495 12333 13515 13517
subst 12336 13495 9 13512 13518
mp 13507 13509 13519
mp 36 1191 13520
intro 13521
intro 13522
gen 13523
mp 13499 13506 13524
gen 13525
gen 13526
mp 41 13494 13527
intro 13528
+ 112 18
= 13530 1
+ 844 5
= 13532 1
+ 904 1
+ 17 112
+ 13535 1
= 13536 7834
spec 7039 17 7040
spec 13537 1 13538
= 13532 13
refl 19
law 13541
subst 13540 18 904 3841 13542
subst 13533 13534 31 13539 13543
= 1 13532
+ 844 1
= 13546 7833
spec 7858 5 7859
spec 13547 1 13548
subst 13545 19 20 13549 13542
subst 13531 19 31 13544 13550
gen 13551
gen 13552
gen 13553
mp 35 13529 13554
intro 13555
+ 17 13
+ 135 17
= 1 13558
spec 7858 1 7859
spec 7038 5 13560
refl 26
law 13562
subst 13559 26 13557 13561 13563
= 13530 113
refl 20
law 13566
subst 13565 8 13 7344 13567
subst 13531 13557 26 13564 13568
subst 13533 20 26 13569 13549
gen 13570
gen 13571
gen 13572
mp 30 13556 13573
intro 13574
+ 18 193
+ 17 12276
= 13576 13577
imp 21 13578
all 13579
+ 8 0
+ 5 3053
= 13581 13582
ind 21
+ 18 0
= 13585 1
= 18 25
= 1 3065
refl 3053
law 13589
subst 13588 3053 1 9760 13590
refl 8
law 13592
subst 13587 1 3053 13591 13593
add0 8
law 13595
subst 13586 8 13582 13594 13596
mp 13583 13584 13597
+ 844 6
= 13599 1
s 19
s 13532
= 13602 1
s 20
s 13530
= 13605 1
+ 17 9
+ 112 13215
= 13608 113
= 1 12290
subst 13610 12276 9 13264 12306
refl 13607
law 13612
subst 13609 9 12276 13611 13613
= 1 13608
addS 17 8
law 13616
subst 13615 13607 13604 13617 13613
subst 13606 13607 13577 13614 13618
= 13602 193
refl 13601
law 13621
subst 13620 19 20 1191 13622
subst 13603 13604 13577 13619 13623
addS 18 1
law 13625
subst 13600 13601 13577 13624 13626
intro 13627
gen 13628
mp 13580 13598 13629
gen 13630
gen 13631
mp 24 13575 13632
intro 13633
= 12276 9700
imp 14 13635
all 13636
= 3053 2
ind 14
+ 0 5
= 1 13640
refl 2
law 13642
subst 13641 2 1 13050 13643
subst 13028 1 2 13644 9760
mp 13638 13639 13645
= 13215 1
s 13
= 1 9703
spec 11 1 1191
spec 10 5 13650
subst 13649 9700 13648 13651 9772
= 13215 193
refl 9
law 13654
subst 13653 8 13 1191 13655
subst 13647 13648 9700 13652 13656
subst 12291 9 9700 13657 13264
intro 13658
gen 13659
mp 13637 13646 13660
gen 13661
mp 16 13634 13662
intro 13663
+ 6 193
s 12276
= 13665 13666
imp 10 13667
all 13668
+ 193 0
= 13670 9757
ind 10
+ 6 0
= 13673 1
subst 12230 1 3053 13591 12253
add0 193
law 13676
subst 13674 193 9757 13675 13677
mp 13671 13672 13678
+ 168 6
= 13680 1
s 7
s 9706
= 13683 1
s 9
s 13215
= 13686 193
refl 13685
law 13688
subst 13687 9 12276 13611 13689
= 13683 193
refl 13682
law 13692
subst 13691 7 9 1191 13693
subst 13684 13685 13666 13690 13694
addS 6 1
law 13696
subst 13681 13682 13666 13695 13697
intro 13698
gen 13699
mp 13669 13679 13700
gen 13701
mp 12 13664 13702
intro 13703
+ 0 193
= 13705 193
imp 3 13706
all 13707
+ 0 0
= 13709 0
ind 3
mp 13710 13711 3061
+ 0 6
= 13713 1
s 2
s 13640
= 13716 193
refl 13715
law 13718
subst 13717 2 1 1191 13719
addS 0 1
law 13721
subst 13714 13715 193 13720 13722
intro 13723
gen 13724
mp 13708 13712 13725
mp 4 13704 13726"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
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
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)) → False)) → False) → False)) → False) → ((((n11 = n9) → (n12 = (n13 + n10))) → ((((n11 = n9) → False) → (n12 = n13)) → False)) → False))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n11 + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((n11 + n14) = n9) → False)) → False) → (n13 = n12)) → ((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n11) → False)) → False) → (n13 = (n12 + n10))) → False)) → False))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)) → False)) → False) → False)) → False))) → (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n6 = 0))))))))))))) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False) → (((n0 = (Nat.succ n1)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → (((((n0 = (Nat.succ n1)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → ((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False)) → False)) → False))) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (n1 = 0))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = (n0 + n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n13 + n12))))))))))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n7))) + (n13 + n12))))))))))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n11) * n5))) + n13)))) → (((n11 = n9) → (n12 = (n13 + n10))) ∧ (((n11 = n9) → False) → (n12 = n13))))))))) → (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n11 + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n11) * n7))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n14 : Nat, ((n11 + n14) = n9)) → (n13 = n12)) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n11)) → (n13 = (n12 + n10)))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n7 + n6))))))))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + 0)))))) → (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n6 = 0))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1))) → (((n0 = (Nat.succ n1)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))) ∧ ((((n0 = (Nat.succ n1)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))) → (∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = n0))))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (n1 = 0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = (n0 + n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = (n0 + n1)))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0))))))))) :=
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
