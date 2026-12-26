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
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
* 2 5
s 24
= 23 25
imp 26 9
all 27
imp 28 9
* 3 25
+ 30 0
= 13 31
imp 32 9
all 33
imp 34 9
imp 35 9
imp 29 36
imp 37 9
v n3
s 39
s 40
+ 41 3
v n7
= 42 43
imp 44 9
all 45
imp 46 9
s 13
+ 48 3
v n4
* 40 50
s 51
= 49 52
imp 53 9
all 54
imp 55 9
v n5
* 3 52
+ 58 13
= 57 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 56 64
imp 65 9
s 5
+ 67 3
* 41 50
s 69
= 68 70
imp 71 9
all 72
imp 73 9
* 3 70
+ 75 5
= 57 76
imp 77 9
all 78
imp 79 9
imp 80 9
imp 74 81
imp 82 9
+ 13 5
* 40 84
s 85
+ 86 3
s 41
* 88 50
s 89
= 87 90
imp 91 9
all 92
imp 93 9
* 3 90
+ 95 85
= 57 96
imp 97 9
all 98
imp 99 9
imp 100 9
imp 94 101
imp 102 9
imp 83 103
imp 66 104
imp 47 105
all 106
all 107
all 108
+ 40 3
s 50
* 111 5
s 112
= 110 113
imp 114 9
all 115
imp 116 9
* 3 113
+ 118 39
= 13 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 117 124
imp 125 9
imp 126 9
imp 109 127
imp 128 9
imp 129 9
imp 38 130
imp 131 9
imp 132 9
imp 22 133
imp 134 9
imp 135 9
all 136
imp 137 9
imp 138 9
all 139
imp 140 9
imp 141 9
all 142
imp 143 9
all 144
v n8
* 2 146
= 42 147
imp 148 9
all 149
imp 150 9
imp 151 105
all 152
all 153
all 154
+ 111 3
* 2 57
s 157
* 158 5
s 159
= 156 160
imp 161 9
all 162
imp 163 9
* 3 160
+ 165 50
= 13 166
imp 167 9
all 168
imp 169 9
imp 170 9
imp 164 171
imp 172 9
imp 173 9
imp 155 174
imp 175 9
imp 176 9
imp 38 177
imp 178 9
imp 179 9
imp 22 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 185 9
all 186
imp 187 9
s 147
= 42 189
imp 190 9
all 191
imp 192 9
imp 193 105
all 194
all 195
all 196
s 158
* 198 5
s 199
= 110 200
imp 201 9
all 202
imp 203 9
* 3 200
+ 205 39
= 13 206
imp 207 9
all 208
imp 209 9
imp 210 9
imp 204 211
imp 212 9
imp 213 9
imp 197 214
imp 215 9
imp 216 9
imp 38 217
imp 218 9
imp 219 9
imp 22 220
imp 221 9
imp 222 9
all 223
imp 224 9
imp 225 9
all 226
imp 227 9
* 2 13
s 229
* 230 5
s 3
= 231 232
imp 228 233
imp 188 234
all 235
all 236
= 156 200
imp 238 9
all 239
imp 240 9
+ 205 50
= 13 242
imp 243 9
all 244
imp 245 9
imp 246 9
imp 241 247
imp 248 9
imp 249 9
imp 197 250
imp 251 9
imp 252 9
imp 38 253
imp 254 9
imp 255 9
imp 22 256
imp 257 9
imp 258 9
all 259
imp 260 9
imp 261 9
all 262
imp 263 9
s 189
= 42 265
imp 266 9
all 267
imp 268 9
imp 269 105
all 270
all 271
all 272
s 198
* 274 5
s 275
= 110 276
imp 277 9
all 278
imp 279 9
* 3 276
+ 281 39
= 13 282
imp 283 9
all 284
imp 285 9
imp 286 9
imp 280 287
imp 288 9
imp 289 9
imp 273 290
imp 291 9
imp 292 9
imp 38 293
imp 294 9
imp 295 9
imp 22 296
imp 297 9
imp 298 9
all 299
imp 300 9
imp 301 9
all 302
imp 303 9
s 230
* 305 5
s 306
= 3 307
imp 304 308
imp 264 309
all 310
all 311
imp 312 9
imp 237 313
imp 314 9
all 315
imp 316 9
imp 145 317
imp 318 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
+ 51 1
* 216 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 0
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
s 249
+ 250 1
= 251 0
imp 252 89
all 253
imp 254 89
* 249 127
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n5
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 250 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 262 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
* 249 18
s 287
+ 288 1
s 250
* 290 127
s 291
= 289 292
imp 293 89
all 294
imp 295 89
* 1 292
+ 297 287
= 262 298
imp 299 89
all 300
imp 301 89
imp 302 89
imp 296 303
imp 304 89
imp 286 305
imp 271 306
imp 255 307
all 308
all 309
all 310
imp 232 89
imp 311 312
imp 313 89
imp 314 89
imp 248 315
imp 316 89
imp 317 89
imp 232 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
= 233 6
imp 327 89
all 328
imp 329 89
all 330
= 251 51
imp 332 89
all 333
imp 334 89
imp 335 307
all 336
all 337
all 338
imp 248 89
imp 339 340
imp 341 89
imp 342 89
imp 248 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
= 7 249
imp 355 89
all 356
imp 357 89
* 249 1
+ 359 5
= 360 17
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
* 168 112
s 373
= 7 374
imp 375 89
all 376
imp 377 89
* 374 1
+ 379 5
= 380 127
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
* 1 374
+ 388 5
= 127 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 378 394
imp 395 89
imp 387 396
all 397
all 398
all 399
all 400
imp 396 89
all 402
imp 403 89
all 404
all 405
all 406
= 233 17
imp 408 89
all 409
imp 410 89
= 233 5
imp 412 89
all 413
imp 414 89
= 233 69
imp 416 89
all 417
imp 418 89
imp 415 419
imp 411 420
all 421
all 422
* 112 1
= 424 17
imp 425 89
all 426
imp 427 89
= 424 69
imp 429 89
all 430
imp 431 89
imp 428 432
all 433
all 434
all 435
imp 173 108
all 437
all 438
= 25 69
imp 440 89
all 441
imp 442 89
imp 415 443
all 444
all 445
= 8 112
imp 447 89
all 448
imp 449 89
= 59 17
imp 451 89
all 452
imp 453 89
imp 450 454
imp 415 455
all 456
imp 121 89
imp 457 458
imp 459 89
imp 460 89
imp 415 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
imp 415 197
all 469
* 5 5
* 5 471
s 472
= 58 473
imp 474 89
all 475
imp 476 89
imp 415 477
all 478
* 112 17
* 480 59
* 148 70
= 481 482
all 483
all 484
all 485
all 486
= 233 127
imp 488 89
all 489
imp 490 89
= 8 127
imp 492 89
all 493
imp 494 89
= 59 262
imp 496 89
all 497
imp 498 89
imp 495 499
imp 415 500
all 501
= 25 112
imp 503 89
all 504
imp 505 89
= 7 17
imp 507 89
all 508
imp 509 89
* 168 262
s 511
* 512 5
* 249 262
s 514
* 515 1
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 521 89
all 522
imp 523 89
imp 510 524
imp 506 525
imp 502 526
imp 491 527
all 528
all 529
all 530
all 531
s 70
* 5 533
+ 534 1
* 17 535
s 536
s 69
* 538 533
= 537 539
all 540
all 541
all 542
= 59 112
imp 544 89
all 545
imp 546 89
imp 204 547
imp 415 548
all 549
= 7 112
imp 551 89
all 552
imp 553 89
* 6 127
s 555
* 556 1
* 257 17
s 558
= 557 559
imp 560 89
all 561
imp 562 89
imp 554 563
all 564
imp 565 89
all 566
imp 567 89
imp 550 568
imp 411 569
all 570
all 571
s 359
+ 480 5
* 573 574
+ 17 575
* 1 574
+ 577 17
* 578 249
+ 579 5
= 576 580
all 581
all 582
all 583
all 584
* 257 1
= 586 5
imp 587 89
all 588
imp 589 89
+ 262 5
= 591 264
imp 592 89
all 593
imp 594 89
imp 595 89
imp 261 596
imp 597 89
imp 590 598
imp 271 599
all 600
all 601
all 602
all 603
all 604
= 233 112
imp 606 89
all 607
imp 608 89
= 59 127
imp 610 89
all 611
imp 612 89
imp 450 613
imp 415 614
all 615
= 5 264
imp 617 89
all 618
imp 619 89
imp 620 89
imp 261 621
imp 622 89
= 169 262
imp 624 89
all 625
imp 626 89
v n6
* 168 628
s 629
= 7 630
imp 631 89
all 632
imp 633 89
v n7
* 1 630
+ 636 5
= 635 637
imp 638 89
all 639
imp 640 89
imp 641 89
imp 634 642
imp 643 89
= 112 637
imp 645 89
all 646
imp 647 89
imp 648 89
imp 634 649
imp 650 89
imp 644 651
imp 627 652
all 653
all 654
imp 655 89
imp 623 656
imp 657 89
imp 658 89
all 659
imp 660 89
imp 450 661
imp 616 662
imp 609 663
all 664
all 665
all 666
all 667
imp 396 495
all 669
all 670
all 671
all 672
imp 200 510
all 674
all 675
s 127
+ 677 1
s 262
= 678 679
imp 680 89
all 681
imp 682 89
* 677 5
+ 684 112
= 685 262
* 677 1
+ 687 17
= 688 262
imp 689 204
imp 686 690
imp 683 691
all 692
all 693
all 694
all 695
all 696
all 697
= 169 249
imp 699 89
all 700
imp 701 89
+ 359 17
= 703 127
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
= 360 127
imp 711 89
all 712
imp 713 89
imp 714 89
imp 358 715
imp 716 89
imp 717 104
imp 710 718
all 719
all 720
all 721
all 722
imp 396 387
all 724
all 725
all 726
all 727
= 7 257
imp 729 89
all 730
imp 731 89
+ 263 5
= 262 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 732 738
imp 739 89
imp 740 104
imp 271 741
all 742
all 743
all 744
all 745
all 746
= 128 5
imp 748 89
all 749
imp 750 89
* 168 127
s 752
= 7 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 5
= 112 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
imp 644 766
imp 627 767
all 768
all 769
imp 770 89
all 771
imp 772 89
imp 751 773
imp 457 774
imp 415 775
all 776
all 777
all 778
all 779
+ 249 1
s 684
= 781 782
imp 783 89
all 784
imp 785 89
* 1 782
+ 787 112
= 17 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 786 793
imp 794 89
= 169 628
imp 796 89
all 797
imp 798 89
* 168 635
s 800
= 7 801
imp 802 89
all 803
imp 804 89
v n8
* 1 801
+ 807 5
= 806 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 805 813
imp 814 89
imp 815 396
imp 799 816
all 817
all 818
imp 819 89
imp 795 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
all 828
all 829
all 830
all 831
* 168 806
s 833
= 7 834
imp 835 89
all 836
imp 837 89
v n9
* 1 834
+ 840 5
= 839 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 838 846
imp 847 89
imp 848 644
imp 627 849
all 850
all 851
= 169 112
imp 853 89
all 854
imp 855 89
= 262 759
imp 857 89
all 858
imp 859 89
imp 860 89
imp 757 861
imp 862 89
imp 863 644
imp 856 864
imp 852 865
all 866
all 867
all 868
all 869
all 870
all 871
all 872
s 635
= 251 874
imp 875 89
all 876
imp 877 89
imp 878 307
all 879
all 880
all 881
s 677
* 883 5
s 884
= 781 885
imp 886 89
all 887
imp 888 89
* 1 885
+ 890 112
= 17 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
imp 898 89
imp 882 899
imp 900 89
imp 901 89
imp 248 902
imp 903 89
imp 904 89
imp 232 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 251 806
imp 914 89
all 915
imp 916 89
imp 917 307
all 918
all 919
all 920
* 679 5
s 922
= 781 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 112
= 17 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 936 89
imp 921 937
imp 938 89
imp 939 89
imp 248 940
imp 941 89
imp 942 89
imp 232 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
s 806
s 952
= 251 953
imp 954 89
all 955
imp 956 89
imp 957 307
all 958
all 959
all 960
+ 112 127
* 679 962
s 963
+ 964 1
s 679
s 966
* 967 5
s 968
= 965 969
imp 970 89
all 971
imp 972 89
* 1 969
+ 974 963
= 17 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 973 980
imp 981 89
imp 982 89
imp 961 983
imp 984 89
imp 985 89
imp 248 986
imp 987 89
imp 988 89
imp 232 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
imp 951 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 913 1003
all 1004
all 1005
imp 913 89
all 1007
imp 1008 89
all 1009
= 251 635
imp 1011 89
all 1012
imp 1013 89
imp 1014 307
all 1015
all 1016
all 1017
imp 795 89
imp 1018 1019
imp 1020 89
imp 1021 89
imp 248 1022
imp 1023 89
imp 1024 89
imp 232 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
all 1036
= 781 219
imp 1038 89
all 1039
imp 1040 89
+ 224 112
= 17 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1041 1047
imp 1048 89
imp 1049 89
imp 311 1050
imp 1051 89
imp 1052 89
imp 248 1053
imp 1054 89
imp 1055 89
imp 232 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
= 1 51
imp 1064 1065
all 1066
= 781 235
imp 1068 89
all 1069
imp 1070 89
+ 240 112
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 1079 89
imp 339 1080
imp 1081 89
imp 1082 89
imp 248 1083
imp 1084 89
imp 1085 89
imp 232 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 191
all 1095
s 874
= 251 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 307
all 1102
all 1103
all 1104
s 883
* 1106 5
s 1107
= 781 1108
imp 1109 89
all 1110
imp 1111 89
* 1 1108
+ 1113 112
= 17 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1112 1119
imp 1120 89
imp 1121 89
imp 1105 1122
imp 1123 89
imp 1124 89
imp 248 1125
imp 1126 89
imp 1127 89
imp 232 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
= 251 839
imp 1137 89
all 1138
imp 1139 89
imp 1140 307
all 1141
all 1142
all 1143
s 628
* 1145 5
s 1146
= 678 1147
imp 1148 89
all 1149
imp 1150 89
* 1 1147
+ 1152 127
= 17 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1151 1158
imp 1159 89
imp 1160 89
imp 1144 1161
imp 1162 89
imp 1163 89
imp 248 1164
imp 1165 89
imp 1166 89
imp 232 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
s 839
= 251 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 307
all 1181
all 1182
all 1183
s 1145
* 1185 5
s 1186
= 781 1187
imp 1188 89
all 1189
imp 1190 89
* 1 1187
+ 1192 112
= 17 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1191 1198
imp 1199 89
imp 1200 89
imp 1184 1201
imp 1202 89
imp 1203 89
imp 248 1204
imp 1205 89
imp 1206 89
imp 232 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
* 249 8
= 17 1216
imp 1217 89
imp 1215 1218
imp 1219 89
imp 1220 89
imp 1175 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1136 1229
all 1230
all 1231
= 678 923
imp 1233 89
all 1234
imp 1235 89
+ 928 127
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1236 1242
imp 1243 89
imp 1244 89
imp 921 1245
imp 1246 89
imp 1247 89
imp 248 1248
imp 1249 89
imp 1250 89
imp 232 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 951 104
imp 1259 1260
all 1261
all 1262
= 251 952
imp 1264 89
all 1265
imp 1266 89
imp 1267 307
all 1268
all 1269
all 1270
* 966 5
s 1272
= 678 1273
imp 1274 89
all 1275
imp 1276 89
* 1 1273
+ 1278 127
= 17 1279
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 1277 1284
imp 1285 89
imp 1286 89
imp 1271 1287
imp 1288 89
imp 1289 89
imp 248 1290
imp 1291 89
imp 1292 89
imp 232 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
= 781 1273
imp 1302 89
all 1303
imp 1304 89
+ 1278 112
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 89
imp 1271 1314
imp 1315 89
imp 1316 89
imp 248 1317
imp 1318 89
imp 1319 89
imp 232 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 104
imp 1301 1329
all 1330
all 1331
imp 1332 89
imp 1263 1333
imp 1334 89
all 1335
all 1263
+ 127 112
* 679 1338
s 1339
+ 1340 1
= 1341 969
imp 1342 89
all 1343
imp 1344 89
+ 974 1339
= 17 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1345 1351
imp 1352 89
imp 1353 89
imp 961 1354
imp 1355 89
imp 1356 89
imp 248 1357
imp 1358 89
imp 1359 89
imp 232 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1328 1368
imp 1259 1369
all 1370
all 1371
all 1372
+ 679 1
= 1374 1147
imp 1375 89
all 1376
imp 1377 89
+ 1152 262
= 17 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1378 1384
imp 1385 89
imp 1386 89
imp 1144 1387
imp 1388 89
imp 1389 89
imp 248 1390
imp 1391 89
imp 1392 89
imp 232 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
= 678 1187
imp 1402 89
all 1403
imp 1404 89
+ 1192 127
= 17 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 1413 89
imp 1184 1414
imp 1415 89
imp 1416 89
imp 248 1417
imp 1418 89
imp 1419 89
imp 232 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
s 1176
= 251 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 307
all 1434
all 1435
all 1436
s 1185
* 1438 5
s 1439
= 781 1440
imp 1441 89
all 1442
imp 1443 89
* 1 1440
+ 1445 112
= 17 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1444 1451
imp 1452 89
imp 1453 89
imp 1437 1454
imp 1455 89
imp 1456 89
imp 248 1457
imp 1458 89
imp 1459 89
imp 232 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 1 287
imp 1468 1469
imp 1428 1470
imp 1401 1471
all 1472
all 1473
all 1474
all 1475
v n10
= 251 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 307
all 1482
all 1483
all 1484
* 874 5
s 1486
= 678 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 127
= 17 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
imp 1500 89
imp 1485 1501
imp 1502 89
imp 1503 89
imp 248 1504
imp 1505 89
imp 1506 89
imp 232 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
s 1477
= 251 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 307
all 1521
all 1522
all 1523
* 1097 5
s 1525
= 781 1526
imp 1527 89
all 1528
imp 1529 89
* 1 1526
+ 1531 112
= 17 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1530 1537
imp 1538 89
imp 1539 89
imp 1524 1540
imp 1541 89
imp 1542 89
imp 248 1543
imp 1544 89
imp 1545 89
imp 232 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
= 684 193
imp 1554 1555
imp 1515 1556
all 1557
all 1558
= 781 969
imp 1560 89
all 1561
imp 1562 89
+ 974 112
= 17 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1563 1569
imp 1570 89
imp 1571 89
imp 961 1572
imp 1573 89
imp 1574 89
imp 248 1575
imp 1576 89
imp 1577 89
imp 232 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
s 168
* 1587 5
s 1588
= 1 1589
imp 1586 1590
imp 1301 1591
imp 1559 1592
all 1593
all 1594
all 1595
= 1 782
imp 1554 1597
imp 1515 1598
all 1599
all 1600
= 1588 193
imp 1586 1602
imp 1301 1603
imp 1601 1604
all 1605
all 1606
all 1607
* 216 806
= 251 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 307
all 1614
all 1615
all 1616
* 216 262
s 1618
* 1619 5
s 1620
= 678 1621
imp 1622 89
all 1623
imp 1624 89
* 1 1621
+ 1626 127
= 17 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 89
imp 1617 1635
imp 1636 89
imp 1637 89
imp 248 1638
imp 1639 89
imp 1640 89
imp 232 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
s 1609
= 251 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 307
all 1655
all 1656
all 1657
s 1619
* 1659 5
s 1660
= 781 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 112
= 17 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
imp 1674 89
imp 1658 1675
imp 1676 89
imp 1677 89
imp 248 1678
imp 1679 89
imp 1680 89
imp 232 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
* 216 17
s 1690
* 1691 5
= 1692 193
imp 1689 1693
imp 1649 1694
all 1695
all 1696
= 678 1661
imp 1698 89
all 1699
imp 1700 89
+ 1666 127
= 17 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
imp 1709 89
imp 1658 1710
imp 1711 89
imp 1712 89
imp 248 1713
imp 1714 89
imp 1715 89
imp 232 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
s 1650
= 251 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 307
all 1730
all 1731
all 1732
s 1659
* 1734 5
s 1735
= 781 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 112
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
imp 1733 1750
imp 1751 89
imp 1752 89
imp 248 1753
imp 1754 89
imp 1755 89
imp 232 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
s 1691
* 1765 5
s 1766
= 1 1767
imp 1764 1768
imp 1724 1769
all 1770
all 1771
imp 1772 89
imp 1697 1773
imp 1774 89
all 1775
hyp
mp 1037 1777 1777
mp 1776 1778 1777
intro 1779
intro 1780
* 216 952
= 251 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 307
all 1787
all 1788
all 1789
* 216 679
s 1791
* 1792 5
s 1793
= 678 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 127
= 17 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
imp 1807 89
imp 1790 1808
imp 1809 89
imp 1810 89
imp 248 1811
imp 1812 89
imp 1813 89
imp 232 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
s 1782
= 251 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 307
all 1828
all 1829
all 1830
s 1792
* 1832 5
s 1833
= 781 1834
imp 1835 89
all 1836
imp 1837 89
* 1 1834
+ 1839 112
= 17 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1838 1845
imp 1846 89
imp 1847 89
imp 1831 1848
imp 1849 89
imp 1850 89
imp 248 1851
imp 1852 89
imp 1853 89
imp 232 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
* 216 168
s 1863
* 1864 5
= 1865 193
imp 1862 1866
imp 1822 1867
all 1868
all 1869
= 678 1834
imp 1871 89
all 1872
imp 1873 89
+ 1839 127
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1874 1880
imp 1881 89
imp 1882 89
imp 1831 1883
imp 1884 89
imp 1885 89
imp 248 1886
imp 1887 89
imp 1888 89
imp 232 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
s 1823
= 251 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 307
all 1903
all 1904
all 1905
s 1832
* 1907 5
s 1908
= 781 1909
imp 1910 89
all 1911
imp 1912 89
* 1 1909
+ 1914 112
= 17 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1913 1920
imp 1921 89
imp 1922 89
imp 1906 1923
imp 1924 89
imp 1925 89
imp 248 1926
imp 1927 89
imp 1928 89
imp 232 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
s 1864
* 1938 5
s 1939
= 1 1940
imp 1937 1941
imp 1897 1942
all 1943
all 1944
imp 1945 89
imp 1870 1946
imp 1947 89
imp 1775 1948
all 1949
* 216 0
= 251 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 307
all 1956
all 1957
all 1958
s 1951
* 1960 5
s 1961
= 678 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 127
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
imp 1975 89
imp 1959 1976
imp 1977 89
imp 1978 89
imp 248 1979
imp 1980 89
imp 1981 89
imp 232 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
= 251 1960
imp 1991 89
all 1992
imp 1993 89
imp 1994 307
all 1995
all 1996
all 1997
s 1960
* 1999 5
s 2000
= 781 2001
imp 2002 89
all 2003
imp 2004 89
* 1 2001
+ 2006 112
= 17 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 2005 2012
imp 2013 89
imp 2014 89
imp 1998 2015
imp 2016 89
imp 2017 89
imp 248 2018
imp 2019 89
imp 2020 89
imp 232 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
= 1961 193
imp 2029 2030
imp 1990 2031
all 2032
all 2033
= 678 2001
imp 2035 89
all 2036
imp 2037 89
+ 2006 127
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2038 2044
imp 2045 89
imp 2046 89
imp 1998 2047
imp 2048 89
imp 2049 89
imp 248 2050
imp 2051 89
imp 2052 89
imp 232 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
= 251 1999
imp 2062 89
all 2063
imp 2064 89
imp 2065 307
all 2066
all 2067
all 2068
s 1999
* 2070 5
s 2071
= 781 2072
imp 2073 89
all 2074
imp 2075 89
* 1 2072
+ 2077 112
= 17 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 89
imp 2069 2086
imp 2087 89
imp 2088 89
imp 248 2089
imp 2090 89
imp 2091 89
imp 232 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
= 1 2001
imp 2100 2101
imp 2061 2102
all 2103
all 2104
imp 2105 89
imp 2034 2106
imp 2107 89
ind 1775
* 168 5
= 2110 193
imp 1328 2111
imp 1259 2112
all 2113
all 2114
= 1 1951
= 1951 1
+ 51 51
* 2118 0
mul0 2118
law 2120
* 1 0
= 1951 2122
= 1 2118
= 2118 1
+ 51 0
s 2126
= 2127 193
add0 51
law 2129
refl 2127
law 2131
subst 2128 2126 51 2130 2132
addS 51 0
law 2134
subst 2125 2127 216 2133 2135
refl 2118
law 2137
subst 2124 2118 216 2136 2138
refl 1951
law 2140
subst 2123 216 2118 2139 2141
subst 2117 2119 0 2121 2142
subst 2116 1951 0 2143 2141
= 55 6
= 1 17
= 678 219
imp 2147 89
all 2148
imp 2149 89
+ 224 127
= 17 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2150 2156
imp 2157 89
imp 2158 89
imp 311 2159
imp 2160 89
imp 2161 89
imp 248 2162
imp 2163 89
imp 2164 89
imp 232 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
spec 1066 5 1777
mp 2173 2174 1777
refl 5
law 2176
subst 2146 5 51 2175 2177
* 51 51
= 2179 193
= 1 5
spec 1095 1 1777
mp 1094 2182 1777
refl 1
law 2184
subst 2181 1 0 2183 2185
spec 56 51 1777
subst 2180 0 1 2186 2187
subst 2145 51 5 2178 2188
intro 2189
intro 2190
gen 2191
gen 2192
subst 2115 0 1951 2144 2193
mp 2034 1777 2194
= 1374 2001
imp 2196 89
all 2197
imp 2198 89
+ 2006 262
= 17 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2199 2205
imp 2206 89
imp 2207 89
imp 1998 2208
imp 2209 89
imp 2210 89
imp 248 2211
imp 2212 89
imp 2213 89
imp 232 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
* 1999 17
s 2223
= 1 2224
imp 2100 2225
imp 2222 2226
imp 2034 2227
imp 2034 2103
all 2229
spec 1595 1951 1777
spec 2230 5 2231
spec 2228 1 2232
mp 2034 2233 2194
mp 2061 2234 1777
mp 2100 2235 1777
intro 2236
intro 2237
gen 2238
gen 2239
mp 2105 2195 2240
intro 2241
mp 2108 2109 2242
* 216 1
s 2244
s 2245
* 216 193
s 235
= 2248 1
+ 1 1
+ 51 2250
+ 51 2251
* 216 6
= 1 2253
= 2253 1
* 2118 233
+ 51 5
* 2118 2257
= 2258 1
+ 233 233
+ 2257 2257
= 2261 1
+ 1 233
+ 51 2263
+ 5 2257
+ 51 2265
= 2266 233
+ 5 233
+ 51 8
= 2268 2269
spec 34 1 1777
spec 33 51 2271
spec 2270 1 2272
refl 2264
law 2274
subst 2267 2263 2251 2273 2275
+ 2257 1
= 2277 2269
all 2278
spec 23 51 1777
spec 2279 1 2280
spec 2278 233 2281
subst 2262 2264 2252 2276 2282
* 51 233
+ 2284 2284
* 51 2257
+ 2286 2286
= 2287 1
+ 233 2284
+ 2257 2286
= 2290 2277
= 2286 1
+ 2179 55
+ 2179 218
= 2294 1
+ 51 55
+ 51 218
= 2297 233
spec 56 1 1777
refl 2296
law 2300
subst 2298 55 1 2299 2301
+ 1 218
= 2294 2303
refl 2293
law 2305
subst 2304 2179 51 2187 2306
subst 2295 2296 233 2302 2307
= 2284 2293
* 51 8
+ 218 55
= 2310 2311
all 2312
spec 74 51 1777
spec 2313 51 2314
spec 2309 1 2315
subst 2292 2293 233 2308 2316
refl 2289
law 2318
subst 2291 2284 233 2317 2319
+ 1 2286
= 2287 2321
refl 2285
law 2323
subst 2322 2284 233 2317 2324
subst 2288 2289 2260 2320 2325
* 2118 1
+ 55 55
= 2327 2328
* 2257 1
+ 55 59
= 2330 2331
all 2332
spec 80 51 1777
spec 2333 51 2334
spec 2329 233 2335
subst 2259 2285 2260 2326 2336
subst 2259 2260 2252 2283 2337
* 2118 193
* 2118 6
= 2340 2327
= 6 1
+ 1 51
spec 15 1 1777
spec 14 51 2344
+ 5 51
= 1 2346
= 2346 1
+ 1 0
s 2349
+ 5 0
s 2351
= 2352 193
add0 1
law 2354
refl 2350
law 2356
subst 2353 2349 1 2355 2357
addS 1 0
law 2359
subst 2348 2350 193 2358 2360
refl 2343
law 2362
subst 2347 2343 193 2361 2363
subst 2342 2343 233 2345 2364
refl 2339
law 2366
subst 2341 193 233 2365 2367
* 1 6
= 2253 2369
refl 2247
law 2371
subst 2370 216 2118 2139 2372
subst 2255 2339 2256 2368 2373
subst 2255 2256 2252 2338 2374
subst 2254 2247 2252 2375 2372
+ 2251 51
+ 5 5
+ 51 2378
+ 2379 51
= 2380 1
+ 2250 51
+ 51 2382
+ 2378 51
+ 51 2384
= 2385 233
= 2384 1
+ 1 2343
+ 5 2346
= 2389 8
refl 2388
law 2391
subst 2390 2343 233 2345 2392
+ 2378 1
+ 5 8
= 2394 2395
spec 23 1 1777
spec 22 1 2397
spec 2396 51 2398
subst 2387 2388 2263 2393 2399
subst 2387 2263 2251 2273 2400
refl 2383
law 2402
subst 2386 2382 2251 2401 2403
+ 2379 1
+ 51 2394
= 2405 2406
spec 2279 2250 2280
spec 2407 51 2408
subst 2381 2383 2252 2404 2409
s 2251
= 1 2380
+ 2251 0
s 2413
+ 2379 0
s 2415
= 2416 193
add0 2251
law 2418
refl 2414
law 2420
subst 2417 2413 2251 2419 2421
addS 2251 0
law 2423
subst 2381 2414 2411 2422 2424
refl 2377
law 2426
subst 2412 2377 2411 2425 2427
= 2248 193
= 235 1
s 2250
= 1 2384
+ 2250 0
s 2433
+ 2378 0
s 2435
= 2436 193
add0 2250
law 2438
refl 2434
law 2440
subst 2437 2433 2250 2439 2441
addS 2250 0
law 2443
subst 2387 2434 2431 2442 2444
refl 2382
law 2446
subst 2432 2382 2431 2445 2447
= 235 193
= 234 1
* 2118 5
= 2451 1
+ 218 218
= 2453 1
+ 1 55
+ 5 218
= 2456 8
refl 2455
law 2458
subst 2457 55 1 2299 2459
= 2453 2303
refl 2328
law 2462
subst 2461 55 1 2299 2463
subst 2454 2455 2250 2460 2464
spec 2329 1 2335
subst 2452 2328 2250 2465 2466
= 234 64
refl 2244
law 2469
subst 2468 216 2118 2139 2470
subst 2450 2327 2250 2467 2471
refl 2245
law 2473
subst 2449 2244 2250 2472 2474
subst 2430 2431 2382 2448 2475
subst 2430 2382 2251 2401 2476
refl 2246
law 2478
subst 2429 2245 2251 2477 2479
subst 2249 2411 2377 2428 2480
subst 2249 2377 2252 2410 2481
subst 2249 2252 2247 2376 2482
s 1725
= 251 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 307
all 2489
all 2490
all 2491
s 1734
* 2493 5
s 2494
= 781 2495
imp 2496 89
all 2497
imp 2498 89
* 1 2495
+ 2500 112
= 17 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2499 2506
imp 2507 89
imp 2508 89
imp 2492 2509
imp 2510 89
imp 2511 89
imp 248 2512
imp 2513 89
imp 2514 89
imp 232 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
= 678 1736
imp 2524 89
all 2525
imp 2526 89
+ 1741 127
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
imp 2535 89
imp 1733 2536
imp 2537 89
imp 2538 89
imp 248 2539
imp 2540 89
imp 2541 89
imp 232 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
* 216 1477
s 2551
= 251 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 307
all 2557
all 2558
all 2559
* 216 635
s 2561
s 2562
* 2563 5
s 2564
= 678 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 127
= 17 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
imp 2578 89
imp 2560 2579
imp 2580 89
imp 2581 89
imp 248 2582
imp 2583 89
imp 2584 89
imp 232 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
s 2552
= 251 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 307
all 2599
all 2600
all 2601
s 2563
* 2603 5
s 2604
= 781 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 112
= 17 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
imp 2618 89
imp 2602 2619
imp 2620 89
imp 2621 89
imp 248 2622
imp 2623 89
imp 2624 89
imp 232 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
* 216 127
s 2634
s 2635
* 2636 5
s 2637
= 1 2638
imp 2633 2639
imp 2593 2640
all 2641
all 2642
v n11
* 216 2644
s 2645
= 251 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 307
all 2651
all 2652
all 2653
* 1725 5
s 2655
= 678 2656
imp 2657 89
all 2658
imp 2659 89
* 1 2656
+ 2661 127
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2660 2667
imp 2668 89
imp 2669 89
imp 2654 2670
imp 2671 89
imp 2672 89
imp 248 2673
imp 2674 89
imp 2675 89
imp 232 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
s 2646
= 251 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 307
all 2690
all 2691
all 2692
* 2484 5
s 2694
= 781 2695
imp 2696 89
all 2697
imp 2698 89
* 1 2695
+ 2700 112
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
imp 2708 89
imp 2693 2709
imp 2710 89
imp 2711 89
imp 248 2712
imp 2713 89
imp 2714 89
imp 232 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
= 1 1661
imp 2723 2724
imp 2684 2725
all 2726
all 2727
* 216 839
s 2729
s 2730
= 251 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 307
all 2736
all 2737
all 2738
* 216 628
s 2740
s 2741
s 2742
* 2743 5
s 2744
= 1374 2745
imp 2746 89
all 2747
imp 2748 89
* 1 2745
+ 2750 262
= 17 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2749 2756
imp 2757 89
imp 2758 89
imp 2739 2759
imp 2760 89
imp 2761 89
imp 248 2762
imp 2763 89
imp 2764 89
imp 232 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
s 2731
= 251 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 307
all 2779
all 2780
all 2781
s 2743
* 2783 5
s 2784
= 781 2785
imp 2786 89
all 2787
imp 2788 89
* 1 2785
+ 2790 112
= 17 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2789 2796
imp 2797 89
imp 2798 89
imp 2782 2799
imp 2800 89
imp 2801 89
imp 248 2802
imp 2803 89
imp 2804 89
imp 232 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
* 216 112
s 2814
s 2815
s 2816
* 2817 17
= 2818 193
imp 2813 2819
imp 2773 2820
imp 2728 2821
v n12
* 216 2823
s 2824
= 251 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 307
all 2830
all 2831
all 2832
* 2731 5
s 2834
= 678 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 127
= 17 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
imp 2848 89
imp 2833 2849
imp 2850 89
imp 2851 89
imp 248 2852
imp 2853 89
imp 2854 89
imp 232 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
s 2825
= 251 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 307
all 2869
all 2870
all 2871
* 2774 5
s 2873
= 781 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 112
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 89
imp 2872 2888
imp 2889 89
imp 2890 89
imp 248 2891
imp 2892 89
imp 2893 89
imp 232 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
* 2742 5
s 2903
= 1 2904
imp 2902 2905
imp 2863 2906
all 2907
all 2908
= 678 2605
imp 2910 89
all 2911
imp 2912 89
+ 2610 127
= 17 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
imp 2921 89
imp 2602 2922
imp 2923 89
imp 2924 89
imp 248 2925
imp 2926 89
imp 2927 89
imp 232 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
s 2594
= 251 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 307
all 2942
all 2943
all 2944
s 2603
* 2946 5
s 2947
= 781 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 112
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
imp 2961 89
imp 2945 2962
imp 2963 89
imp 2964 89
imp 248 2965
imp 2966 89
imp 2967 89
imp 232 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
s 2636
* 2977 5
= 2978 193
imp 2976 2979
imp 2936 2980
imp 2909 2981
all 2982
spec 1607 1691 1777
spec 2983 5 2984
spec 2822 1 2985
= 251 2551
imp 2987 89
all 2988
imp 2989 89
imp 2990 307
all 2991
all 2992
all 2993
* 2562 5
s 2995
= 678 2996
imp 2997 89
all 2998
imp 2999 89
* 1 2996
+ 3001 127
= 17 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3000 3007
imp 3008 89
imp 3009 89
imp 2994 3010
imp 3011 89
imp 3012 89
imp 248 3013
imp 3014 89
imp 3015 89
imp 232 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
= 781 2565
imp 3025 89
all 3026
imp 3027 89
+ 2570 112
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3028 3034
imp 3035 89
imp 3036 89
imp 2560 3037
imp 3038 89
imp 3039 89
imp 248 3040
imp 3041 89
imp 3042 89
imp 232 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
* 2635 5
= 3052 193
imp 3051 3053
imp 3024 3054
all 3055
all 3056
imp 2643 89
imp 3057 3058
mp 2643 1777 1777
intro 3060
intro 3061
mp 3059 1777 3062
intro 3063
dne 3064
mp 2643 2986 3065
mp 2550 3066 1777
mp 2523 3067 1777
intro 3068
intro 3069
gen 3070
gen 3071
subst 2115 2246 2247 2483 3072
mp 1870 1777 3073
* 216 1516
= 251 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 307
all 3080
all 3081
all 3082
* 216 874
s 3084
* 3085 5
s 3086
= 678 3087
imp 3088 89
all 3089
imp 3090 89
* 1 3087
+ 3092 127
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3091 3098
imp 3099 89
imp 3100 89
imp 3083 3101
imp 3102 89
imp 3103 89
imp 248 3104
imp 3105 89
imp 3106 89
imp 232 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
s 3075
= 251 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 307
all 3121
all 3122
all 3123
s 3085
* 3125 5
s 3126
= 781 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 112
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 3140 89
imp 3124 3141
imp 3142 89
imp 3143 89
imp 248 3144
imp 3145 89
imp 3146 89
imp 232 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
* 216 677
s 3156
* 3157 5
= 3158 193
imp 3155 3159
imp 3115 3160
all 3161
all 3162
s 2644
* 216 3164
= 251 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 307
all 3170
all 3171
all 3172
* 1823 5
s 3174
= 678 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 127
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
imp 3188 89
imp 3173 3189
imp 3190 89
imp 3191 89
imp 248 3192
imp 3193 89
imp 3194 89
imp 232 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
s 3165
= 251 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 307
all 3209
all 3210
all 3211
* 1898 5
s 3213
= 781 3214
imp 3215 89
all 3216
imp 3217 89
* 1 3214
+ 3219 112
= 17 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3218 3225
imp 3226 89
imp 3227 89
imp 3212 3228
imp 3229 89
imp 3230 89
imp 248 3231
imp 3232 89
imp 3233 89
imp 232 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
= 1793 193
imp 3242 3243
imp 3203 3244
all 3245
all 3246
* 216 1176
s 3248
= 251 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 307
all 3254
all 3255
all 3256
* 216 1145
s 3258
s 3259
* 3260 5
s 3261
= 1374 3262
imp 3263 89
all 3264
imp 3265 89
* 1 3262
+ 3267 262
= 17 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3266 3273
imp 3274 89
imp 3275 89
imp 3257 3276
imp 3277 89
imp 3278 89
imp 248 3279
imp 3280 89
imp 3281 89
imp 232 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
s 3249
= 251 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 307
all 3296
all 3297
all 3298
s 3260
* 3300 5
s 3301
= 781 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 112
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
imp 3315 89
imp 3299 3316
imp 3317 89
imp 3318 89
imp 248 3319
imp 3320 89
imp 3321 89
imp 232 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
* 216 249
s 3331
s 3332
* 3333 17
s 3334
= 1 3335
imp 3330 3336
imp 3290 3337
imp 3247 3338
s 2823
* 216 3340
= 251 3341
imp 3342 89
all 3343
imp 3344 89
imp 3345 307
all 3346
all 3347
all 3348
* 3249 5
s 3350
= 678 3351
imp 3352 89
all 3353
imp 3354 89
* 1 3351
+ 3356 127
= 17 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3355 3362
imp 3363 89
imp 3364 89
imp 3349 3365
imp 3366 89
imp 3367 89
imp 248 3368
imp 3369 89
imp 3370 89
imp 232 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
s 3341
= 251 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 307
all 3385
all 3386
all 3387
* 3291 5
s 3389
= 781 3390
imp 3391 89
all 3392
imp 3393 89
* 1 3390
+ 3395 112
= 17 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3394 3401
imp 3402 89
imp 3403 89
imp 3388 3404
imp 3405 89
imp 3406 89
imp 248 3407
imp 3408 89
imp 3409 89
imp 232 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
* 3259 5
= 3419 193
imp 3418 3420
imp 3379 3421
all 3422
all 3423
= 678 3127
imp 3425 89
all 3426
imp 3427 89
+ 3132 127
= 17 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 3436 89
imp 3124 3437
imp 3438 89
imp 3439 89
imp 248 3440
imp 3441 89
imp 3442 89
imp 232 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
s 3116
= 251 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 307
all 3457
all 3458
all 3459
s 3125
* 3461 5
s 3462
= 781 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 112
= 17 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
imp 3476 89
imp 3460 3477
imp 3478 89
imp 3479 89
imp 248 3480
imp 3481 89
imp 3482 89
imp 232 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
s 3157
* 3492 5
s 3493
= 1 3494
imp 3491 3495
imp 3451 3496
imp 3424 3497
all 3498
spec 1595 1863 1777
spec 3499 5 3500
spec 3339 1 3501
= 2816 1
+ 17 17
+ 51 3504
+ 51 3505
= 1 3331
= 3331 1
+ 51 17
* 2118 3509
+ 51 112
* 2118 3511
= 3512 1
+ 3509 3509
+ 3511 3511
= 3515 1
+ 17 3509
+ 51 3517
+ 112 3511
+ 51 3519
= 3520 233
+ 112 233
+ 51 113
= 3522 3523
+ 127 8
+ 5 128
= 3525 3526
all 3527
spec 34 17 1777
spec 3528 51 3529
spec 3524 17 3530
refl 3518
law 3532
subst 3521 3517 3505 3531 3533
+ 3511 1
= 3535 3523
spec 2279 17 2280
spec 3536 3509 3537
subst 3516 3518 3506 3534 3538
* 51 3509
+ 3540 3540
* 51 3511
+ 3542 3542
= 3543 1
+ 3509 3540
+ 3511 3542
= 3546 3535
= 3542 1
* 51 17
+ 2179 3549
* 51 112
+ 2179 3551
= 3552 1
+ 51 3549
+ 51 3551
= 3555 233
spec 56 17 1777
refl 3554
law 3558
subst 3556 3549 17 3557 3559
+ 1 3551
= 3552 3561
refl 3550
law 3563
subst 3562 2179 51 2187 3564
subst 3553 3554 3509 3560 3565
spec 2309 17 2315
subst 3548 3550 3509 3566 3567
refl 3545
law 3569
subst 3547 3540 3509 3568 3570
+ 1 3542
= 3543 3572
refl 3541
law 3574
subst 3573 3540 3509 3568 3575
subst 3544 3545 3514 3571 3576
spec 2329 3509 2335
subst 3513 3541 3514 3577 3578
subst 3513 3514 3506 3539 3579
* 2118 168
* 2118 249
= 3582 2327
= 249 1
+ 17 51
+ 1 112
= 113 3586
spec 15 17 1777
spec 3587 51 3588
+ 112 51
= 1 3590
= 3590 1
+ 17 0
s 3593
+ 112 0
s 3595
= 3596 193
add0 17
law 3598
refl 3594
law 3600
subst 3597 3593 17 3599 3601
addS 17 0
law 3603
subst 3592 3594 168 3602 3604
refl 3585
law 3606
subst 3591 3585 168 3605 3607
subst 3584 3585 3509 3589 3608
refl 3581
law 3610
subst 3583 168 3509 3609 3611
* 1 249
= 3331 3613
refl 1863
law 3615
subst 3614 216 2118 2139 3616
subst 3508 3581 3510 3612 3617
subst 3508 3510 3506 3580 3618
subst 3507 1863 3506 3619 3616
+ 3505 51
+ 112 112
+ 51 3622
+ 3623 51
= 3624 1
+ 3504 51
+ 51 3626
+ 3622 51
+ 51 3628
= 3629 233
= 3628 1
+ 17 3585
+ 112 3590
= 3633 113
refl 3632
law 3635
subst 3634 3585 3509 3589 3636
+ 3622 1
+ 112 113
= 3638 3639
+ 127 5
+ 3641 1
= 3642 3525
all 3643
spec 23 17 1777
spec 3644 17 3645
spec 3640 51 3646
subst 3631 3632 3517 3637 3647
subst 3631 3517 3505 3531 3648
refl 3627
law 3650
subst 3630 3626 3505 3649 3651
+ 3623 1
+ 51 3638
= 3653 3654
spec 2279 3504 2280
spec 3655 51 3656
subst 3625 3627 3506 3652 3657
s 3505
= 1 3624
+ 3505 0
s 3661
+ 3623 0
s 3663
= 3664 193
add0 3505
law 3666
refl 3662
law 3668
subst 3665 3661 3505 3667 3669
addS 3505 0
law 3671
subst 3625 3662 3659 3670 3672
refl 3621
law 3674
subst 3660 3621 3659 3673 3675
= 2816 193
= 2815 1
s 3504
= 1 3628
+ 3504 0
s 3681
+ 3622 0
s 3683
= 3684 193
add0 3504
law 3686
refl 3682
law 3688
subst 3685 3681 3504 3687 3689
addS 3504 0
law 3691
subst 3631 3682 3679 3690 3692
refl 3626
law 3694
subst 3680 3626 3679 3693 3695
= 2815 193
= 2814 1
* 2118 17
* 2118 112
= 3700 1
+ 3549 3549
+ 3551 3551
= 3703 1
+ 17 3549
+ 112 3551
= 3706 113
refl 3705
law 3708
subst 3707 3549 17 3557 3709
= 3703 3561
refl 3702
law 3712
subst 3711 3549 17 3557 3713
subst 3704 3705 3504 3710 3714
spec 2329 17 2335
subst 3701 3702 3504 3715 3716
* 1 112
= 2814 3718
refl 1690
law 3720
subst 3719 216 2118 2139 3721
subst 3698 3699 3504 3717 3722
refl 1691
law 3724
subst 3697 1690 3504 3723 3725
subst 3678 3679 3626 3696 3726
subst 3678 3626 3505 3649 3727
refl 1765
law 3729
subst 3677 1691 3505 3728 3730
subst 3503 3659 3621 3676 3731
subst 3503 3621 3506 3658 3732
subst 3503 3506 1863 3620 3733
v n13
* 216 3735
s 3736
= 251 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 307
all 3742
all 3743
all 3744
* 2594 5
s 3746
= 678 3747
imp 3748 89
all 3749
imp 3750 89
* 1 3747
+ 3752 127
= 17 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3751 3758
imp 3759 89
imp 3760 89
imp 3745 3761
imp 3762 89
imp 3763 89
imp 248 3764
imp 3765 89
imp 3766 89
imp 232 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
s 3737
= 251 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 307
all 3781
all 3782
all 3783
* 2937 5
s 3785
= 781 3786
imp 3787 89
all 3788
imp 3789 89
* 1 3786
+ 3791 112
= 17 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3790 3797
imp 3798 89
imp 3799 89
imp 3784 3800
imp 3801 89
imp 3802 89
imp 248 3803
imp 3804 89
imp 3805 89
imp 232 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
= 1 2565
imp 3814 3815
imp 3775 3816
all 3817
all 3818
= 1374 2695
imp 3820 89
all 3821
imp 3822 89
+ 2700 262
= 17 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 3823 3829
imp 3830 89
imp 3831 89
imp 2693 3832
imp 3833 89
imp 3834 89
imp 248 3835
imp 3836 89
imp 3837 89
imp 232 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
s 2685
= 251 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 307
all 3852
all 3853
all 3854
s 2484
* 3856 5
s 3857
= 781 3858
imp 3859 89
all 3860
imp 3861 89
* 1 3858
+ 3863 112
= 17 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3862 3869
imp 3870 89
imp 3871 89
imp 3855 3872
imp 3873 89
imp 3874 89
imp 248 3875
imp 3876 89
imp 3877 89
imp 232 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
* 1734 17
= 3887 193
imp 3886 3888
imp 3846 3889
imp 3819 3890
v n14
* 216 3892
s 3893
= 251 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 307
all 3899
all 3900
all 3901
* 2685 5
s 3903
= 678 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 127
= 17 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
imp 3917 89
imp 3902 3918
imp 3919 89
imp 3920 89
imp 248 3921
imp 3922 89
imp 3923 89
imp 232 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
s 3894
= 251 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 307
all 3938
all 3939
all 3940
* 3847 5
s 3942
= 781 3943
imp 3944 89
all 3945
imp 3946 89
* 1 3943
+ 3948 112
= 17 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3947 3954
imp 3955 89
imp 3956 89
imp 3941 3957
imp 3958 89
imp 3959 89
imp 248 3960
imp 3961 89
imp 3962 89
imp 232 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
= 1 2656
imp 3971 3972
imp 3932 3973
all 3974
all 3975
= 678 2874
imp 3977 89
all 3978
imp 3979 89
+ 2879 127
= 17 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3988 89
imp 2872 3989
imp 3990 89
imp 3991 89
imp 248 3992
imp 3993 89
imp 3994 89
imp 232 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
s 2864
= 251 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 307
all 4009
all 4010
all 4011
s 2774
* 4013 5
s 4014
= 781 4015
imp 4016 89
all 4017
imp 4018 89
* 1 4015
+ 4020 112
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4019 4026
imp 4027 89
imp 4028 89
imp 4012 4029
imp 4030 89
imp 4031 89
imp 248 4032
imp 4033 89
imp 4034 89
imp 232 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
= 2744 193
imp 4043 4044
imp 4003 4045
imp 3976 4046
all 4047
spec 1607 2635 1777
spec 4048 5 4049
spec 3891 1 4050
= 251 2824
imp 4052 89
all 4053
imp 4054 89
imp 4055 307
all 4056
all 4057
all 4058
* 2730 5
s 4060
= 678 4061
imp 4062 89
all 4063
imp 4064 89
* 1 4061
+ 4066 127
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4065 4072
imp 4073 89
imp 4074 89
imp 4059 4075
imp 4076 89
imp 4077 89
imp 248 4078
imp 4079 89
imp 4080 89
imp 232 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
= 781 2835
imp 4090 89
all 4091
imp 4092 89
+ 2840 112
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4093 4099
imp 4100 89
imp 4101 89
imp 2833 4102
imp 4103 89
imp 4104 89
imp 248 4105
imp 4106 89
imp 4107 89
imp 232 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
* 2741 5
= 4117 193
imp 4116 4118
imp 4089 4119
all 4120
all 4121
imp 2909 89
imp 4122 4123
mp 2909 1777 1777
intro 4125
intro 4126
mp 4124 1777 4127
intro 4128
dne 4129
mp 2909 4051 4130
mp 2936 4131 1777
mp 2976 4132 1777
intro 4133
intro 4134
gen 4135
gen 4136
subst 2115 1765 1863 3734 4137
mp 3163 3502 4138
mp 1897 4139 1777
mp 1937 4140 1777
intro 4141
intro 4142
gen 4143
gen 4144
mp 1945 3074 4145
intro 4146
intro 4147
gen 4148
mp 1950 2243 4149
mp 1776 1781 4150
intro 4151
= 781 1147
imp 4153 89
all 4154
imp 4155 89
+ 1152 112
= 17 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4156 4162
imp 4163 89
imp 4164 89
imp 1144 4165
imp 4166 89
imp 4167 89
imp 248 4168
imp 4169 89
imp 4170 89
imp 232 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
spec 1036 17 1777
* 250 17
= 4183 6
= 1 168
= 168 1
* 249 42
s 4187
+ 5 112
* 677 4189
s 4190
= 4191 1
* 249 17
+ 573 4193
* 677 112
+ 782 4195
= 4196 1
+ 17 4193
+ 112 4195
= 4199 1
* 17 112
+ 17 4201
+ 17 4202
* 883 112
= 1 4204
= 4204 1
+ 51 3511
* 4207 17
+ 51 127
+ 51 4209
* 4210 112
= 4211 1
* 3511 17
+ 3549 4213
* 4209 112
+ 3551 4215
= 4216 1
+ 17 4213
+ 112 4215
= 4219 113
= 4215 1
+ 3549 480
* 127 112
+ 3551 4223
= 4224 1
+ 17 480
+ 112 4223
= 4227 113
* 127 1
* 1 127
= 4229 4230
spec 66 112 1777
spec 4231 17 4232
refl 4226
law 4234
subst 4228 480 4201 4233 4235
+ 1 4223
= 4224 4237
refl 4222
law 4239
subst 4238 3549 17 3557 4240
subst 4225 4226 4202 4236 4241
* 4209 1
+ 55 4229
= 4243 4244
spec 2333 112 2334
spec 4245 17 4246
subst 4221 4222 4202 4242 4247
refl 4218
law 4249
subst 4220 4213 4202 4248 4250
+ 1 4215
= 4216 4252
refl 4214
law 4254
subst 4253 3549 17 3557 4255
subst 4217 4218 4203 4251 4256
* 4210 1
+ 55 4243
= 4258 4259
spec 2333 3511 2334
spec 4260 17 4261
subst 4212 4214 4203 4257 4262
= 4204 3718
= 883 1
+ 3511 51
+ 4209 51
= 4267 1
+ 51 3590
+ 127 51
+ 51 4270
= 4271 233
+ 1 127
= 128 4273
spec 15 112 1777
spec 4274 51 4275
refl 4269
law 4277
subst 4272 3590 3511 4276 4278
+ 4209 1
+ 51 128
= 4280 4281
spec 2279 112 2280
spec 4282 51 4283
subst 4268 4269 4207 4279 4284
s 3511
= 1 4267
+ 3511 0
s 4288
+ 4209 0
s 4290
= 4291 193
add0 3511
law 4293
refl 4289
law 4295
subst 4292 4288 3511 4294 4296
addS 3511 0
law 4298
subst 4268 4289 4286 4297 4299
refl 4266
law 4301
subst 4287 4266 4286 4300 4302
= 883 193
= 677 1
= 1 4270
= 4270 1
+ 127 0
s 4308
= 4309 193
add0 112
law 4311
refl 3596
law 4313
subst 4310 3595 112 4312 4314
addS 112 0
law 4316
subst 4307 3596 249 4315 4317
refl 3590
law 4319
subst 4306 3590 249 4318 4320
subst 4305 3590 3511 4276 4321
refl 250
law 4323
subst 4304 249 3511 4322 4324
subst 4265 4286 4266 4303 4325
subst 4265 4266 4207 4285 4326
refl 4183
law 4328
subst 4264 250 4207 4327 4329
subst 4206 4208 4203 4263 4330
subst 4205 4183 4203 4331 4329
= 4199 113
= 4195 1
= 4195 3718
refl 4193
law 4336
subst 4335 249 3511 4322 4337
subst 4334 4213 4202 4248 4338
refl 4198
law 4340
subst 4333 4193 4202 4339 4341
subst 4200 4203 4183 4332 4342
+ 1 4195
= 4344 4199
= 1 112
= 1374 1187
imp 4347 89
all 4348
imp 4349 89
+ 1192 262
= 17 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4350 4356
imp 4357 89
imp 4358 89
imp 1184 4359
imp 4360 89
imp 4361 89
imp 248 4362
imp 4363 89
imp 4364 89
imp 232 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
= 251 2644
imp 4374 89
all 4375
imp 4376 89
imp 4377 307
all 4378
all 4379
all 4380
* 952 5
s 4382
= 678 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 127
= 17 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
imp 4396 89
imp 4381 4397
imp 4398 89
imp 4399 89
imp 248 4400
imp 4401 89
imp 4402 89
imp 232 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
= 251 3164
imp 4412 89
all 4413
imp 4414 89
imp 4415 307
all 4416
all 4417
all 4418
* 953 5
s 4420
= 781 4421
imp 4422 89
all 4423
imp 4424 89
* 1 4421
+ 4426 112
= 17 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4425 4432
imp 4433 89
imp 4434 89
imp 4419 4435
imp 4436 89
imp 4437 89
imp 248 4438
imp 4439 89
imp 4440 89
imp 232 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
= 1 923
imp 4449 4450
imp 4411 4451
all 4452
spec 4453 1 1777
spec 1599 17 4454
mp 4179 4455 1777
mp 4373 4456 1777
refl 17
law 4458
subst 4346 17 573 4457 4459
refl 573
law 4461
subst 1597 573 17 4460 4462
subst 4345 17 573 4463 4341
subst 4197 4198 4183 4343 4464
+ 3718 4202
+ 1 4466
+ 51 4467
= 1 4196
+ 1 3718
+ 51 4470
+ 4471 4202
* 5 127
+ 5 4473
+ 51 4474
* 112 127
+ 112 4476
+ 4475 4477
= 4478 1
+ 4470 4202
+ 51 4480
+ 4474 4477
+ 51 4482
= 4483 233
+ 4474 1
+ 4473 1
+ 5 4486
= 4485 4487
spec 22 3718 2397
spec 4488 4202 4489
refl 4481
law 4491
subst 4484 4480 4467 4490 4492
+ 4475 1
+ 51 4485
= 4494 4495
spec 2279 4470 2280
spec 4496 4202 4497
subst 4479 4481 4468 4493 4498
+ 4471 4193
+ 4475 4195
= 4501 4494
refl 4500
law 4503
subst 4502 4193 4202 4339 4504
= 4196 4344
= 782 1
+ 4470 51
+ 4474 51
= 4509 1
+ 51 3718
+ 1 4511
spec 2270 3718 2272
+ 3718 51
+ 1 4514
+ 4473 51
+ 5 4516
= 4517 8
+ 1 4473
= 4486 4519
spec 15 3718 1777
spec 4520 51 4521
refl 4515
law 4523
subst 4518 4514 4511 4522 4524
spec 4488 51 4489
subst 4510 4515 4512 4525 4526
subst 4510 4512 4471 4513 4527
s 4470
= 1 4509
+ 4470 0
s 4531
+ 4474 0
s 4533
= 4534 193
add0 4470
law 4536
refl 4532
law 4538
subst 4535 4531 4470 4537 4539
addS 4470 0
law 4541
subst 4510 4532 4529 4540 4542
refl 4508
law 4544
subst 4530 4508 4529 4543 4545
= 782 193
= 684 1
* 3511 1
* 4209 5
= 4550 1
+ 55 424
* 127 5
+ 218 4553
= 4554 1
+ 1 424
+ 5 4553
= 4557 8
spec 4231 1 4232
refl 4556
law 4560
subst 4558 424 3718 4559 4561
+ 1 4553
= 4554 4563
refl 4552
law 4565
subst 4564 55 1 2299 4566
subst 4555 4556 4470 4562 4567
spec 4245 1 4246
subst 4551 4552 4470 4568 4569
= 684 64
refl 359
law 4572
subst 4571 249 3511 4322 4573
subst 4548 4549 4470 4570 4574
subst 4547 359 4470 4575 4462
subst 4507 4529 4508 4546 4576
subst 4507 4508 4471 4528 4577
refl 4194
law 4579
subst 4506 573 4471 4578 4580
subst 4197 4500 4472 4505 4581
subst 4197 4472 4468 4499 4582
subst 4469 4194 4468 4583 4580
+ 4467 51
+ 4473 4477
+ 5 4586
+ 4587 51
= 4588 1
+ 51 4466
+ 1 4590
spec 2270 4466 2272
+ 4466 51
+ 1 4593
+ 4586 51
+ 5 4595
= 4596 8
= 4595 1
+ 51 4202
+ 3718 4599
+ 4473 233
+ 51 4486
= 4601 4602
* 17 262
+ 4604 8
+ 4604 1
+ 5 4606
= 4605 4607
all 4608
spec 34 3718 1777
spec 4609 51 4610
spec 4603 4202 4611
+ 4202 51
+ 3718 4613
+ 4477 51
+ 4473 4615
= 4616 4486
= 4615 1
+ 51 4201
+ 17 4619
spec 3524 4201 3530
+ 4201 51
+ 17 4622
+ 4476 51
+ 112 4624
= 4625 113
+ 4476 1
+ 1 4476
= 4627 4628
spec 15 4201 1777
spec 4629 51 4630
refl 4623
law 4632
subst 4626 4622 4619 4631 4633
+ 4477 1
+ 112 4627
= 4635 4636
spec 3644 4201 3645
spec 4637 51 4638
subst 4618 4623 4620 4634 4639
subst 4618 4620 4599 4621 4640
refl 4614
law 4642
subst 4617 4613 4599 4641 4643
+ 4586 1
+ 4473 4635
= 4645 4646
+ 4604 5
+ 4648 1
= 4649 4605
all 4650
spec 23 3718 1777
spec 4651 4202 4652
spec 4647 51 4653
subst 4598 4614 4600 4644 4654
subst 4598 4600 4590 4612 4655
refl 4594
law 4657
subst 4597 4593 4590 4656 4658
+ 4587 1
+ 5 4645
= 4660 4661
spec 22 4466 2397
spec 4662 51 4663
subst 4589 4594 4591 4659 4664
subst 4589 4591 4468 4592 4665
s 4467
= 1 4588
+ 4467 0
s 4669
+ 4587 0
s 4671
= 4672 193
add0 4467
law 4674
refl 4670
law 4676
subst 4673 4669 4467 4675 4677
addS 4467 0
law 4679
subst 4589 4670 4667 4678 4680
refl 4585
law 4682
subst 4668 4585 4667 4681 4683
= 4191 193
= 4190 1
* 3511 42
* 4209 4189
= 4688 1
+ 3718 4201
+ 42 4690
+ 4473 4476
+ 4189 4692
= 4693 1
+ 17 4690
+ 1 4695
+ 112 4692
+ 5 4697
= 4698 8
+ 112 4486
+ 4473 113
= 4700 4701
spec 3528 3718 3529
spec 4702 4201 4703
refl 4696
law 4705
subst 4699 4695 4466 4704 4706
+ 4189 1
+ 5 113
= 4708 4709
spec 22 17 2397
spec 4710 4690 4711
subst 4694 4696 4467 4707 4712
* 51 42
* 112 42
+ 4714 4715
* 51 4189
* 127 4189
+ 4717 4718
= 4719 1
+ 42 4715
+ 4189 4718
= 4722 4708
= 4718 1
+ 424 480
+ 4553 4223
= 4726 1
+ 3718 480
+ 4473 4223
= 4729 4486
refl 4728
law 4731
subst 4730 480 4201 4233 4732
= 4726 4237
refl 4725
law 4735
subst 4734 424 3718 4559 4736
subst 4727 4728 4690 4733 4737
* 127 8
+ 4553 4229
= 4739 4740
* 262 8
* 262 5
* 262 1
+ 4743 4744
= 4742 4745
all 4746
spec 74 112 1777
spec 4747 1 4748
spec 4741 17 4749
subst 4724 4725 4690 4738 4750
refl 4721
law 4752
subst 4723 4715 4690 4751 4753
+ 1 4718
= 4719 4755
= 4717 1
+ 55 3549
+ 218 3551
= 4759 1
+ 1 3549
+ 5 3551
= 4762 8
refl 4761
law 4764
subst 4763 3549 17 3557 4765
= 4759 3561
refl 4758
law 4768
subst 4767 55 1 2299 4769
subst 4760 4761 42 4766 4770
spec 2313 1 2314
spec 2312 17 4772
subst 4757 4758 42 4771 4773
refl 4716
law 4775
subst 4756 4714 42 4774 4776
subst 4720 4721 4691 4754 4777
spec 4245 42 4246
subst 4689 4716 4691 4778 4779
subst 4689 4691 4467 4713 4780
* 1 4189
= 4190 4782
refl 4187
law 4784
subst 4783 249 3511 4322 4785
subst 4686 4687 4467 4781 4786
refl 4188
law 4788
subst 4685 4187 4467 4787 4789
subst 4192 4667 4585 4684 4790
subst 4192 4585 4468 4666 4791
subst 4192 4468 4194 4584 4792
subst 4192 4194 4183 4465 4793
= 193 4191
= 678 1440
imp 4796 89
all 4797
imp 4798 89
+ 1445 127
= 17 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4799 4805
imp 4806 89
imp 4807 89
imp 1437 4808
imp 4809 89
imp 4810 89
imp 248 4811
imp 4812 89
imp 4813 89
imp 232 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
+ 1145 1
= 4823 1526
imp 4824 89
all 4825
imp 4826 89
+ 1531 628
= 17 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
imp 4835 89
imp 1524 4836
imp 4837 89
imp 4838 89
imp 248 4839
imp 4840 89
imp 4841 89
imp 232 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
s 1516
= 251 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 307
all 4856
all 4857
all 4858
s 1097
* 4860 5
s 4861
= 781 4862
imp 4863 89
all 4864
imp 4865 89
* 1 4862
+ 4867 112
= 17 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4866 4873
imp 4874 89
imp 4875 89
imp 4859 4876
imp 4877 89
imp 4878 89
imp 248 4879
imp 4880 89
imp 4881 89
imp 232 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
= 1 4190
imp 4890 4891
imp 4850 4892
imp 1515 4893
= 1374 4383
imp 4895 89
all 4896
imp 4897 89
+ 4388 262
= 17 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4898 4904
imp 4905 89
imp 4906 89
imp 4381 4907
imp 4908 89
imp 4909 89
imp 248 4910
imp 4911 89
imp 4912 89
imp 232 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
= 678 4421
imp 4922 89
all 4923
imp 4924 89
+ 4426 127
= 17 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4925 4931
imp 4932 89
imp 4933 89
imp 4419 4934
imp 4935 89
imp 4936 89
imp 248 4937
imp 4938 89
imp 4939 89
imp 232 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
s 3164
= 251 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 307
all 4954
all 4955
all 4956
s 953
* 4958 5
s 4959
= 781 4960
imp 4961 89
all 4962
imp 4963 89
* 1 4960
+ 4965 112
= 17 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4964 4971
imp 4972 89
imp 4973 89
imp 4957 4974
imp 4975 89
imp 4976 89
imp 248 4977
imp 4978 89
imp 4979 89
imp 232 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
* 679 18
= 1 4989
imp 4988 4990
imp 4948 4991
imp 4921 4992
all 4993
= 251 2823
imp 4995 89
all 4996
imp 4997 89
imp 4998 307
all 4999
all 5000
all 5001
* 1176 5
s 5003
= 1374 5004
imp 5005 89
all 5006
imp 5007 89
* 1 5004
+ 5009 262
= 17 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5008 5015
imp 5016 89
imp 5017 89
imp 5002 5018
imp 5019 89
imp 5020 89
imp 248 5021
imp 5022 89
imp 5023 89
imp 232 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
= 251 3340
imp 5033 89
all 5034
imp 5035 89
imp 5036 307
all 5037
all 5038
all 5039
* 1429 5
s 5041
= 678 5042
imp 5043 89
all 5044
imp 5045 89
* 1 5042
+ 5047 127
= 17 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5046 5053
imp 5054 89
imp 5055 89
imp 5040 5056
imp 5057 89
imp 5058 89
imp 248 5059
imp 5060 89
imp 5061 89
imp 232 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
s 3340
= 251 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 307
all 5076
all 5077
all 5078
s 1429
* 5080 5
s 5081
= 781 5082
imp 5083 89
all 5084
imp 5085 89
* 1 5082
+ 5087 112
= 17 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5086 5093
imp 5094 89
imp 5095 89
imp 5079 5096
imp 5097 89
imp 5098 89
imp 248 5099
imp 5100 89
imp 5101 89
imp 232 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
* 1145 18
= 1 5111
imp 5110 5112
imp 5070 5113
imp 5032 5114
all 5115
all 5116
spec 1475 112 1777
spec 5117 1 5118
spec 4994 17 5119
spec 4894 5 5120
mp 4179 5121 1777
mp 4373 5122 1777
mp 4822 5123 1777
subst 2146 5 4187 5124 2177
subst 4795 4187 5 5125 4789
subst 4186 4188 4183 4794 5126
refl 6
law 5128
subst 4185 6 4183 5127 5129
mp 4184 1777 5130
intro 5131
gen 5132
mp 4181 4182 5133
intro 5134
dne 5135
intro 5136
intro 5137
intro 5138
gen 5139
gen 5140
gen 5141
mp 1608 4152 5142
intro 5143
s 4183
= 5 5145
= 17 1
+ 359 4193
+ 684 4195
= 5149 1
+ 168 4193
+ 249 4195
= 5152 1
+ 51 4203
s 4204
= 1 5155
= 5155 1
+ 4203 51
+ 112 4477
+ 5159 51
= 5160 1
+ 17 4599
spec 3524 4202 3530
+ 17 4613
+ 112 4615
= 5165 113
refl 5164
law 5167
subst 5166 4613 4599 4641 5168
+ 5159 1
+ 112 4635
= 5170 5171
spec 3644 4202 3645
spec 5172 51 5173
subst 5161 5164 5162 5169 5174
subst 5161 5162 5154 5163 5175
s 4203
= 1 5160
+ 4203 0
s 5179
+ 5159 0
s 5181
= 5182 193
add0 4203
law 5184
refl 5180
law 5186
subst 5183 5179 4203 5185 5187
addS 4203 0
law 5189
subst 5161 5180 5177 5188 5190
refl 5158
law 5192
subst 5178 5158 5177 5191 5193
= 5155 193
refl 5145
law 5196
subst 5195 4183 4203 4331 5197
subst 5157 5177 5158 5194 5198
subst 5157 5158 5154 5176 5199
subst 5156 5145 5154 5200 5197
+ 3509 4202
spec 3536 4202 3537
+ 3509 4193
+ 3511 4195
= 5205 3535
refl 5204
law 5207
subst 5206 4193 4202 4339 5208
= 5152 4344
refl 5151
law 5211
subst 5210 168 3509 3609 5212
subst 5153 5204 5202 5209 5213
subst 5153 5202 5154 5203 5214
subst 5153 5154 5145 5201 5215
= 4344 5152
= 1 684
= 922 193
imp 4449 5219
imp 4411 5220
all 5221
spec 5222 1 1777
spec 1557 17 5223
mp 4179 5224 1777
mp 4373 5225 1777
subst 5218 359 168 5226 4573
subst 5217 168 359 5227 5212
subst 5150 5151 5145 5216 5228
= 1 5149
+ 4470 4193
+ 4474 4195
= 5232 4485
refl 5231
law 5234
subst 5233 4193 4202 4339 5235
= 5149 4344
refl 5148
law 5238
subst 5237 359 4470 4575 5239
subst 5150 5231 4480 5236 5240
subst 5150 4480 4467 4490 5241
subst 5230 5148 4467 5242 5239
subst 4686 4467 5148 5243 4787
subst 4686 5148 5145 5229 5244
subst 5147 4187 5145 5245 5124
mp 5146 1777 5246
intro 5247
gen 5248
mp 4181 4182 5249
intro 5250
dne 5251
intro 5252
intro 5253
intro 5254
gen 5255
gen 5256
gen 5257
mp 1596 5144 5258
intro 5259
+ 262 127
* 1145 5261
s 5262
+ 5263 1
= 5264 1440
imp 5265 89
all 5266
imp 5267 89
+ 1445 5262
= 17 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5268 5274
imp 5275 89
imp 5276 89
imp 1437 5277
imp 5278 89
imp 5279 89
imp 248 5280
imp 5281 89
imp 5282 89
imp 232 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
= 678 4862
imp 5292 89
all 5293
imp 5294 89
+ 4867 127
= 17 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5295 5301
imp 5302 89
imp 5303 89
imp 4859 5304
imp 5305 89
imp 5306 89
imp 248 5307
imp 5308 89
imp 5309 89
imp 232 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 4890 104
imp 5318 5319
= 678 4960
imp 5321 89
all 5322
imp 5323 89
+ 4965 127
= 17 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 5324 5330
imp 5331 89
imp 5332 89
imp 4957 5333
imp 5334 89
imp 5335 89
imp 248 5336
imp 5337 89
imp 5338 89
imp 232 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 4988 104
imp 5347 5348
all 5349
spec 1263 250 1777
spec 5350 1 5351
spec 5320 287 5352
mp 1468 5353 1777
= 4823 1487
imp 5355 89
all 5356
imp 5357 89
+ 1492 628
= 17 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5358 5364
imp 5365 89
imp 5366 89
imp 1485 5367
imp 5368 89
imp 5369 89
imp 248 5370
imp 5371 89
imp 5372 89
imp 232 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
+ 628 112
* 874 5382
s 5383
+ 5384 1
= 5385 4862
imp 5386 89
all 5387
imp 5388 89
+ 4867 5383
= 17 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5389 5395
imp 5396 89
imp 5397 89
imp 4859 5398
imp 5399 89
imp 5400 89
imp 248 5401
imp 5402 89
imp 5403 89
imp 232 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 1554 5412
imp 5381 5413
* 952 1338
s 5415
+ 5416 1
= 5417 4960
imp 5418 89
all 5419
imp 5420 89
+ 4965 5415
= 17 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5421 5427
imp 5428 89
imp 5429 89
imp 4957 5430
imp 5431 89
imp 5432 89
imp 248 5433
imp 5434 89
imp 5435 89
imp 232 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 4449 5444
imp 4411 5445
all 5446
spec 1372 112 1777
spec 5447 17 5448
spec 5414 5 5449
mp 1401 5450 1777
mp 1428 5451 1777
mp 5291 5354 5452
intro 5453
intro 5454
intro 5455
gen 5456
gen 5457
gen 5458
gen 5459
mp 1476 5260 5460
intro 5461
* 1145 962
s 5463
+ 5464 1
= 5465 1440
imp 5466 89
all 5467
imp 5468 89
+ 1445 5463
= 17 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5469 5475
imp 5476 89
imp 5477 89
imp 1437 5478
imp 5479 89
imp 5480 89
imp 248 5481
imp 5482 89
imp 5483 89
imp 232 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 4179 5493
imp 5494 89
imp 5495 89
all 5496
= 781 1487
imp 5498 89
all 5499
imp 5500 89
+ 1492 112
= 17 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5501 5507
imp 5508 89
imp 5509 89
imp 1485 5510
imp 5511 89
imp 5512 89
imp 248 5513
imp 5514 89
imp 5515 89
imp 232 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
* 874 962
s 5525
+ 5526 1
= 5527 4862
imp 5528 89
all 5529
imp 5530 89
+ 4867 5525
= 17 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5531 5537
imp 5538 89
imp 5539 89
imp 4859 5540
imp 5541 89
imp 5542 89
imp 248 5543
imp 5544 89
imp 5545 89
imp 232 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 5524 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 1215 5560
spec 1005 17 1777
spec 5561 1 5562
mp 1328 5563 1777
+ 112 262
* 874 5565
s 5566
+ 5567 1
= 5568 4862
imp 5569 89
all 5570
imp 5571 89
+ 4867 5566
= 17 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5572 5578
imp 5579 89
imp 5580 89
imp 4859 5581
imp 5582 89
imp 5583 89
imp 248 5584
imp 5585 89
imp 5586 89
imp 232 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5524 104
imp 1515 5596
= 781 4383
imp 5598 89
all 5599
imp 5600 89
+ 4388 112
= 17 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5601 5607
imp 5608 89
imp 5609 89
imp 4381 5610
imp 5611 89
imp 5612 89
imp 248 5613
imp 5614 89
imp 5615 89
imp 232 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 104
imp 4411 5625
all 5626
spec 1263 112 1777
spec 5627 1 5628
spec 5597 17 5629
mp 4179 1777 1777
intro 5631
intro 5632
mp 5494 1777 5633
intro 5634
dne 5635
mp 4179 5630 5636
mp 1401 5637 1777
mp 5492 1777 1777
intro 5639
intro 5640
mp 5494 1777 5641
intro 5642
dne 5643
subst 5595 1 17 5638 5644
mp 5291 1777 5645
intro 5646
gen 5647
mp 5497 5564 5648
intro 5649
dne 5650
intro 5651
intro 5652
gen 5653
gen 5654
gen 5655
mp 1373 5462 5656
intro 5657
spec 1335 1 1777
mp 1263 1777 1777
intro 5660
intro 5661
mp 1334 5659 5662
intro 5663
dne 5664
gen 5665
mp 1337 5658 5666
intro 5667
= 678 969
imp 5669 89
all 5670
imp 5671 89
+ 974 127
= 17 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5672 5678
imp 5679 89
imp 5680 89
imp 961 5681
imp 5682 89
imp 5683 89
imp 248 5684
imp 5685 89
imp 5686 89
imp 232 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 1586 104
imp 5695 5696
all 5697
all 5698
imp 5699 89
imp 1332 5700
imp 5701 89
imp 1335 5702
all 5703
imp 1064 104
imp 2173 5705
all 5706
all 5707
= 678 235
imp 5709 89
all 5710
imp 5711 89
+ 240 127
= 17 5713
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 5712 5718
imp 5719 89
imp 5720 89
imp 339 5721
imp 5722 89
imp 5723 89
imp 248 5724
imp 5725 89
imp 5726 89
imp 232 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 1094 104
imp 5735 5736
all 5737
all 5738
imp 5739 89
imp 5708 5740
imp 5741 89
ind 1335
spec 1066 1 1777
mp 1064 5744 1777
subst 2181 1 51 5745 2185
subst 5147 51 1 5746 2175
intro 5747
intro 5748
gen 5749
gen 5750
mp 5708 1777 5751
spec 1095 5 1777
mp 5735 5753 1777
subst 5147 0 1 2186 5754
intro 5755
intro 5756
gen 5757
gen 5758
mp 5739 5752 5759
intro 5760
mp 5742 5743 5761
mp 1332 1777 1777
intro 5763
intro 5764
mp 1334 1777 5765
intro 5766
dne 5767
mp 1332 1777 5768
* 677 8
= 112 5770
imp 5771 89
imp 1554 5772
imp 5773 89
imp 5774 89
imp 1515 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
* 679 8
= 17 5783
imp 5784 89
imp 4449 5785
imp 5786 89
imp 5787 89
imp 4411 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 1468 5796
spec 1231 17 1777
spec 5797 5 5798
mp 5695 5799 1777
= 112 17
= 678 5004
imp 5802 89
all 5803
imp 5804 89
+ 5009 127
= 17 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5805 5811
imp 5812 89
imp 5813 89
imp 5002 5814
imp 5815 89
imp 5816 89
imp 248 5817
imp 5818 89
imp 5819 89
imp 232 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
= 781 5042
imp 5829 89
all 5830
imp 5831 89
+ 5047 112
= 17 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5832 5838
imp 5839 89
imp 5840 89
imp 5040 5841
imp 5842 89
imp 5843 89
imp 248 5844
imp 5845 89
imp 5846 89
imp 232 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
* 1145 8
= 127 5856
imp 5857 89
imp 5855 5858
imp 5859 89
imp 5860 89
imp 5828 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
= 1374 4862
imp 5869 89
all 5870
imp 5871 89
+ 4867 262
= 17 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5872 5878
imp 5879 89
imp 5880 89
imp 4859 5881
imp 5882 89
imp 5883 89
imp 248 5884
imp 5885 89
imp 5886 89
imp 232 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
= 251 3735
imp 5896 89
all 5897
imp 5898 89
imp 5899 307
all 5900
all 5901
all 5902
* 1516 5
s 5904
= 678 5905
imp 5906 89
all 5907
imp 5908 89
* 1 5905
+ 5910 127
= 17 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5909 5916
imp 5917 89
imp 5918 89
imp 5903 5919
imp 5920 89
imp 5921 89
imp 248 5922
imp 5923 89
imp 5924 89
imp 232 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
s 3735
= 251 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 307
all 5939
all 5940
all 5941
* 4851 5
s 5943
= 781 5944
imp 5945 89
all 5946
imp 5947 89
* 1 5944
+ 5949 112
= 17 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 5948 5955
imp 5956 89
imp 5957 89
imp 5942 5958
imp 5959 89
imp 5960 89
imp 248 5961
imp 5962 89
imp 5963 89
imp 232 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
* 874 8
= 17 5973
imp 5974 89
imp 5972 5975
imp 5976 89
imp 5977 89
imp 5933 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 4988 5986
spec 1231 127 1777
spec 5987 17 5988
mp 5895 5989 1777
= 127 112
= 262 127
= 628 1
+ 112 17
* 1145 5994
* 874 1338
= 5996 1
= 1 262
refl 127
law 5999
subst 5998 127 5856 1777 6000
* 874 3586
* 874 18
= 6002 6003
= 1 127
= 4823 5004
imp 6006 89
all 6007
imp 6008 89
+ 5009 628
= 17 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6009 6015
imp 6016 89
imp 6017 89
imp 5002 6018
imp 6019 89
imp 6020 89
imp 248 6021
imp 6022 89
imp 6023 89
imp 232 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
+ 874 1
= 6033 5905
imp 6034 89
all 6035
imp 6036 89
+ 5910 635
= 17 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6037 6043
imp 6044 89
imp 6045 89
imp 5903 6046
imp 6047 89
imp 6048 89
imp 248 6049
imp 6050 89
imp 6051 89
imp 232 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
= 781 5905
imp 6061 89
all 6062
imp 6063 89
+ 5910 112
= 17 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6064 6070
imp 6071 89
imp 6072 89
imp 5903 6073
imp 6074 89
imp 6075 89
imp 248 6076
imp 6077 89
imp 6078 89
imp 232 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
= 127 1
imp 6087 6088
imp 6060 6089
= 251 3892
imp 6091 89
all 6092
imp 6093 89
imp 6094 307
all 6095
all 6096
all 6097
* 3164 5
s 6099
= 678 6100
imp 6101 89
all 6102
imp 6103 89
* 1 6100
+ 6105 127
= 17 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6104 6111
imp 6112 89
imp 6113 89
imp 6098 6114
imp 6115 89
imp 6116 89
imp 248 6117
imp 6118 89
imp 6119 89
imp 232 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
= 781 6100
imp 6129 89
all 6130
imp 6131 89
+ 6105 112
= 17 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6132 6138
imp 6139 89
imp 6140 89
imp 6098 6141
imp 6142 89
imp 6143 89
imp 248 6144
imp 6145 89
imp 6146 89
imp 232 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 104
imp 6128 6156
all 6157
all 6158
s 3892
= 251 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 307
all 6165
all 6166
all 6167
* 4949 5
s 6169
= 678 6170
imp 6171 89
all 6172
imp 6173 89
* 1 6170
+ 6175 127
= 17 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6174 6181
imp 6182 89
imp 6183 89
imp 6168 6184
imp 6185 89
imp 6186 89
imp 248 6187
imp 6188 89
imp 6189 89
imp 232 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
= 781 6170
imp 6199 89
all 6200
imp 6201 89
+ 6175 112
= 17 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6202 6208
imp 6209 89
imp 6210 89
imp 6168 6211
imp 6212 89
imp 6213 89
imp 248 6214
imp 6215 89
imp 6216 89
imp 232 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 104
imp 6198 6226
all 6227
all 6228
imp 6229 89
imp 6159 6230
mp 6159 1777 1777
intro 6232
intro 6233
mp 6231 1777 6234
intro 6235
dne 6236
spec 6158 112 6237
spec 6090 5 6238
mp 6032 6239 1777
mp 5828 6240 1777
refl 112
law 6242
subst 6005 112 5 6241 6243
* 874 25
= 6245 6003
= 1374 5042
imp 6247 89
all 6248
imp 6249 89
+ 5047 262
= 17 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6250 6256
imp 6257 89
imp 6258 89
imp 5040 6259
imp 6260 89
imp 6261 89
imp 248 6262
imp 6263 89
imp 6264 89
imp 232 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
= 4823 5944
imp 6274 89
all 6275
imp 6276 89
+ 5949 628
= 17 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6277 6283
imp 6284 89
imp 6285 89
imp 5942 6286
imp 6287 89
imp 6288 89
imp 248 6289
imp 6290 89
imp 6291 89
imp 232 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
= 112 1
imp 5972 6301
imp 6300 6302
mp 6229 1777 1777
intro 6304
intro 6305
mp 6231 1777 6306
intro 6307
dne 6308
spec 6228 17 6309
spec 6303 1 6310
mp 6273 6311 1777
mp 5855 6312 1777
subst 4346 17 1 6313 4459
refl 5856
law 6315
subst 6246 1 17 6314 6316
subst 6004 5 112 6244 6317
subst 5997 5856 127 6001 6318
subst 5993 5995 127 6319 1777
intro 6320
mp 5857 1777 1777
intro 6322
intro 6323
mp 5859 1777 6324
intro 6325
dne 6326
mp 5857 6321 6327
intro 6328
mp 5855 1777 1777
intro 6330
intro 6331
mp 5859 1777 6332
intro 6333
dne 6334
mp 5855 6329 6335
intro 6336
mp 5860 1777 1777
intro 6338
intro 6339
mp 5862 1777 6340
intro 6341
dne 6342
mp 5860 6337 6343
intro 6344
mp 5828 1777 1777
intro 6346
intro 6347
mp 5862 1777 6348
intro 6349
dne 6350
mp 5828 6345 6351
intro 6352
mp 5863 6353 1777
mp 5992 1777 6354
intro 6355
gen 6356
mp 5865 1777 6357
intro 6358
dne 6359
mp 5991 1777 6360
intro 6361
gen 6362
mp 5868 5990 6363
intro 6364
dne 6365
intro 6366
mp 5771 1777 1777
intro 6368
intro 6369
mp 5773 1777 6370
intro 6371
dne 6372
mp 5771 6367 6373
intro 6374
mp 1554 1777 1777
intro 6376
intro 6377
mp 5773 1777 6378
intro 6379
dne 6380
mp 1554 6375 6381
intro 6382
mp 5774 1777 1777
intro 6384
intro 6385
mp 5776 1777 6386
intro 6387
dne 6388
mp 5774 6383 6389
intro 6390
mp 1515 1777 1777
intro 6392
intro 6393
mp 5776 1777 6394
intro 6395
dne 6396
mp 1515 6391 6397
intro 6398
mp 5777 6399 1777
mp 5801 1777 6400
intro 6401
gen 6402
mp 5779 1777 6403
intro 6404
dne 6405
mp 37 1777 6406
intro 6407
gen 6408
mp 5782 5800 6409
intro 6410
dne 6411
intro 6412
intro 6413
gen 6414
gen 6415
mp 5699 5769 6416
intro 6417
intro 6418
gen 6419
mp 5704 5762 6420
mp 1336 5668 6421
intro 6422
imp 5782 89
= 127 5783
imp 6425 89
imp 4449 6426
imp 6427 89
imp 6428 89
imp 4411 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
* 679 17
s 6438
= 7 6439
imp 6440 89
all 6441
imp 6442 89
* 1 6439
+ 6444 5
= 112 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6443 6450
imp 6451 89
imp 6452 89
all 6453
= 262 389
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 378 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
all 6464
spec 406 5 1777
spec 6465 1 6466
spec 404 112 6467
= 262 5856
imp 6469 89
imp 5855 6470
imp 6471 89
imp 6472 89
imp 5828 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
* 1185 112
s 6482
= 7 6483
imp 6484 89
all 6485
imp 6486 89
* 1 6483
+ 6488 5
= 127 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6487 6494
imp 6495 89
imp 6496 89
all 6497
imp 863 89
all 6499
imp 6500 89
= 628 389
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 378 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
all 6511
spec 406 17 1777
spec 6512 5 6513
spec 6501 677 6514
= 628 5973
imp 6516 89
imp 5972 6517
imp 6518 89
imp 6519 89
imp 5933 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
* 1145 25
= 262 6529
imp 6530 89
imp 5855 6531
imp 6532 89
imp 6533 89
imp 5032 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
spec 6526 5 1777
spec 6537 1 1777
= 262 225
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 223 6546
imp 6547 89
= 262 241
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 239 6553
imp 6554 89
= 806 264
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 261 6560
imp 6561 89
= 806 279
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 277 6567
imp 6568 89
= 806 298
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 296 6574
imp 6575 89
imp 6569 6576
imp 6562 6577
imp 1481 6578
all 6579
all 6580
all 6581
= 262 5502
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 5501 6587
imp 6588 89
imp 6589 89
imp 6582 6590
imp 6591 89
imp 6592 89
imp 6555 6593
imp 6594 89
imp 6595 89
imp 6548 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
spec 4409 112 1777
s 3551
= 217 6603
imp 6604 89
all 6605
imp 6606 89
* 1 6603
+ 6608 51
= 127 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6607 6614
imp 6615 89
= 233 2815
imp 6617 89
all 6618
imp 6619 89
* 1 2815
+ 6621 0
= 127 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
* 249 628
s 6630
= 169 6631
imp 6632 89
all 6633
imp 6634 89
* 1 6631
+ 6636 17
= 635 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6635 6642
imp 6643 89
* 250 628
s 6645
= 7 6646
imp 6647 89
all 6648
imp 6649 89
* 1 6646
+ 6651 5
= 635 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6650 6657
imp 6658 89
* 290 628
s 6660
= 289 6661
imp 6662 89
all 6663
imp 6664 89
* 1 6661
+ 6666 287
= 635 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 6665 6672
imp 6673 89
imp 6659 6674
imp 6644 6675
imp 1140 6676
all 6677
all 6678
all 6679
* 1145 112
s 6681
= 169 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 17
= 127 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
imp 6695 89
imp 6680 6696
imp 6697 89
imp 6698 89
imp 6629 6699
imp 6700 89
imp 6701 89
imp 6616 6702
imp 6703 89
spec 6599 17 1777
mp 6616 1777 1777
mp 6629 1777 1777
+ 883 1
= 6708 4851
imp 6709 89
all 6710
imp 6711 89
* 677 635
s 6713
= 781 6714
imp 6715 89
all 6716
imp 6717 89
* 1 6714
+ 6719 112
= 806 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6718 6725
imp 6726 89
* 883 635
s 6728
= 7 6729
imp 6730 89
all 6731
imp 6732 89
* 1 6729
+ 6734 5
= 806 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6733 6740
imp 6741 89
* 677 135
s 6743
+ 6744 1
* 1106 635
s 6746
= 6745 6747
imp 6748 89
all 6749
imp 6750 89
* 1 6747
+ 6752 6743
= 806 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6751 6758
imp 6759 89
imp 6742 6760
imp 6727 6761
imp 6712 6762
+ 966 1
= 6764 4949
imp 6765 89
all 6766
imp 6767 89
* 679 806
s 6769
= 169 6770
imp 6771 89
all 6772
imp 6773 89
* 1 6770
+ 6775 17
= 839 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6774 6781
imp 6782 89
* 966 806
s 6784
= 7 6785
imp 6786 89
all 6787
imp 6788 89
* 1 6785
+ 6790 5
= 839 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6789 6796
imp 6797 89
s 4989
+ 6799 1
* 967 806
s 6801
= 6800 6802
imp 6803 89
all 6804
imp 6805 89
* 1 6802
+ 6807 4989
= 839 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6806 6813
imp 6814 89
imp 6798 6815
imp 6783 6816
imp 6768 6817
all 6818
* 249 839
s 6820
= 169 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 17
= 1477 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
* 250 839
s 6835
= 7 6836
imp 6837 89
all 6838
imp 6839 89
* 1 6836
+ 6841 5
= 1477 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6840 6847
imp 6848 89
* 290 839
s 6850
= 289 6851
imp 6852 89
all 6853
imp 6854 89
* 1 6851
+ 6856 287
= 1477 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6855 6862
imp 6863 89
imp 6849 6864
imp 6834 6865
imp 5075 6866
all 6867
all 6868
spec 6869 17 1777
spec 6819 5 6870
spec 6763 1 6871
+ 839 1
= 6873 1429
imp 6874 89
all 6875
imp 6876 89
= 6708 1477
imp 6878 89
all 6879
imp 6880 89
+ 1477 1
= 6882 5
imp 6883 89
all 6884
imp 6885 89
= 6708 5
imp 6887 89
all 6888
imp 6889 89
imp 6886 6890
imp 6881 6891
= 6764 17
imp 6893 89
all 6894
imp 6895 89
= 6764 5
imp 6897 89
all 6898
imp 6899 89
imp 108 6900
imp 6896 6901
all 6902
spec 125 1587 1777
spec 6903 806 6904
spec 6892 953 6905
mp 1140 6906 1777
+ 1176 1
= 6908 1429
imp 6909 89
all 6910
imp 6911 89
= 6873 1176
imp 6913 89
all 6914
imp 6915 89
= 6882 1516
imp 6917 89
all 6918
imp 6919 89
+ 1516 1
= 6921 5
imp 6922 89
all 6923
imp 6924 89
imp 6925 6886
imp 6920 6926
+ 2644 1
= 6928 17
imp 6929 89
all 6930
imp 6931 89
= 6928 5
imp 6933 89
all 6934
imp 6935 89
imp 108 6936
imp 6932 6937
all 6938
spec 125 806 1777
spec 6939 952 6940
spec 6927 953 6941
spec 102 806 1777
mp 6916 6942 6943
= 6908 1176
imp 6945 89
all 6946
imp 6947 89
= 6921 1516
imp 6949 89
all 6950
imp 6951 89
imp 6925 6925
imp 6952 6953
+ 3164 1
= 6955 17
imp 6956 89
all 6957
imp 6958 89
= 6955 5
imp 6960 89
all 6961
imp 6962 89
imp 108 6963
imp 6959 6964
all 6965
spec 125 952 1777
spec 6966 952 6967
spec 6954 953 6968
spec 92 952 1777
mp 6948 6969 6970
spec 102 952 1777
mp 6912 6971 6972
mp 6912 6944 6973
mp 6877 6907 6974
mp 1433 6872 6975
mp 6644 6976 1777
mp 6659 6977 1777
intro 6978
intro 6979
intro 6980
gen 6981
gen 6982
gen 6983
mp 6680 1777 6984
mp 6695 6985 1777
intro 6986
mp 6698 6707 6987
intro 6988
mp 6701 6706 6989
intro 6990
mp 6704 6705 6991
intro 6992
mp 6601 6602 6993
intro 6994
mp 4411 1777 6995
imp 1520 6578
all 6997
all 6998
all 6999
= 169 1526
imp 7001 89
all 7002
imp 7003 89
+ 1531 17
= 262 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7004 7010
imp 7011 89
imp 7012 89
imp 7000 7013
imp 7014 89
imp 7015 89
imp 6555 7016
imp 7017 89
imp 7018 89
imp 6548 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
spec 4447 112 1777
imp 1180 6676
all 7026
all 7027
all 7028
imp 7029 6497
imp 7030 89
imp 7031 89
imp 6629 7032
imp 7033 89
imp 7034 89
imp 6616 7035
imp 7036 89
spec 7022 17 1777
= 6708 1516
imp 7039 89
all 7040
imp 7041 89
imp 6925 6890
imp 7042 7043
spec 6903 952 6904
spec 7044 953 7045
mp 1180 7046 1777
mp 6912 7047 6972
mp 1433 6872 7048
mp 6644 7049 1777
mp 6659 7050 1777
intro 7051
intro 7052
intro 7053
gen 7054
gen 7055
gen 7056
mp 7029 1777 7057
mp 6496 7058 1777
intro 7059
mp 7031 6707 7060
intro 7061
mp 7034 6706 7062
intro 7063
mp 7037 7038 7064
intro 7065
mp 7024 7025 7066
intro 7067
mp 4449 1777 7068
s 5111
+ 7070 1
* 1438 112
s 7072
= 7071 7073
imp 7074 89
all 7075
imp 7076 89
* 1 7073
+ 7078 5111
= 127 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7077 7084
imp 7085 89
= 1374 7073
imp 7087 89
all 7088
imp 7089 89
+ 7078 262
= 127 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
* 4860 127
s 7099
= 4823 7100
imp 7101 89
all 7102
imp 7103 89
* 1 7100
+ 7105 628
= 262 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7104 7111
imp 7112 89
= 7 7100
imp 7114 89
all 7115
imp 7116 89
+ 7105 5
= 262 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7117 7123
imp 7124 89
= 262 1
imp 7125 7126
imp 7113 7127
* 4958 262
s 7129
= 169 7130
imp 7131 89
all 7132
imp 7133 89
* 1 7130
+ 7135 17
= 628 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7134 7141
imp 7142 89
= 7 7130
imp 7144 89
all 7145
imp 7146 89
+ 7135 5
= 628 7148
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7147 7153
imp 7154 89
imp 7155 104
imp 7143 7156
all 7157
= 7 6631
imp 7159 89
all 7160
imp 7161 89
+ 6636 5
= 635 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7162 7168
imp 7169 89
imp 7170 104
imp 6644 7171
all 7172
all 7173
= 806 733
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 732 7179
imp 7180 89
imp 7181 104
imp 6562 7182
all 7183
all 7184
all 7185
spec 746 112 1777
spec 7186 17 7187
spec 7174 966 7188
spec 7158 127 7189
spec 7128 5783 7190
mp 7098 7191 1777
+ 1185 1
= 7193 1185
imp 7194 89
all 7195
imp 7196 89
+ 1097 1
= 7198 1097
imp 7199 89
all 7200
imp 7201 89
* 874 127
s 7203
= 781 7204
imp 7205 89
all 7206
imp 7207 89
* 1 7204
+ 7209 112
= 262 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7208 7215
imp 7216 89
* 1097 127
s 7218
= 7 7219
imp 7220 89
all 7221
imp 7222 89
* 1 7219
+ 7224 5
= 262 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 7223 7230
imp 7231 89
* 874 135
s 7233
+ 7234 1
= 7235 7100
imp 7236 89
all 7237
imp 7238 89
+ 7105 7233
= 262 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7239 7245
imp 7246 89
imp 7232 7247
imp 7217 7248
imp 7202 7249
+ 953 1
= 7251 953
imp 7252 89
all 7253
imp 7254 89
* 952 262
s 7256
= 169 7257
imp 7258 89
all 7259
imp 7260 89
* 1 7257
+ 7262 17
= 628 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7261 7268
imp 7269 89
* 953 262
s 7271
= 7 7272
imp 7273 89
all 7274
imp 7275 89
* 1 7272
+ 7277 5
= 628 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7276 7283
imp 7284 89
* 952 18
s 7286
+ 7287 1
= 7288 7130
imp 7289 89
all 7290
imp 7291 89
+ 7135 7286
= 628 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7292 7298
imp 7299 89
imp 7285 7300
imp 7270 7301
imp 7255 7302
all 7303
imp 1433 6676
all 7305
all 7306
spec 7307 262 1777
spec 7304 5 7308
spec 7250 1 7309
spec 92 966 1777
mp 7197 7310 7311
mp 6695 7312 1777
mp 6496 7313 1777
mp 7086 7192 7314
mp 6425 7069 7315
intro 7316
mp 6428 6996 7317
intro 7318
mp 6431 6541 7319
intro 7320
mp 6539 6540 7321
intro 7322
mp 6528 1777 7323
intro 7324
gen 7325
mp 6498 6515 7326
intro 7327
dne 7328
mp 6481 1777 7329
intro 7330
gen 7331
mp 6454 6468 7332
intro 7333
dne 7334
intro 7335
mp 1121 1777 1777
intro 7337
intro 7338
mp 1123 1777 7339
intro 7340
dne 7341
mp 1121 7336 7342
intro 7343
mp 1105 1777 1777
intro 7345
intro 7346
mp 1123 1777 7347
intro 7348
dne 7349
mp 1105 7344 7350
intro 7351
mp 1124 1777 1777
intro 7353
intro 7354
mp 1126 1777 7355
intro 7356
dne 7357
mp 1124 7352 7358
intro 7359
mp 248 1777 1777
intro 7361
intro 7362
mp 1126 1777 7363
intro 7364
dne 7365
mp 248 7360 7366
intro 7367
mp 1127 1777 1777
intro 7369
intro 7370
mp 1129 1777 7371
intro 7372
dne 7373
mp 1127 7368 7374
intro 7375
mp 232 1777 1777
intro 7377
intro 7378
mp 1129 1777 7379
intro 7380
dne 7381
mp 232 7376 7382
intro 7383
mp 1130 7384 1777
mp 6437 1777 7385
intro 7386
gen 7387
mp 1132 1777 7388
intro 7389
dne 7390
mp 6424 1777 7391
intro 7392
gen 7393
mp 1135 1777 7394
intro 7395
dne 7396
intro 7397
gen 7398
gen 7399
mp 1232 6423 7400
intro 7401
= 5 0
= 17 0
= 678 1691
imp 7405 89
all 7406
imp 7407 89
* 1 1691
+ 7409 127
= 112 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7408 7415
imp 7416 89
= 7 1691
imp 7418 89
all 7419
imp 7420 89
+ 7409 5
= 112 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7421 7427
imp 7428 89
imp 7429 6301
imp 7417 7430
= 169 2815
imp 7432 89
all 7433
imp 7434 89
+ 6621 17
= 127 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7435 7441
imp 7442 89
= 7 2815
imp 7444 89
all 7445
imp 7446 89
+ 6621 5
= 127 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7447 7453
imp 7454 89
imp 7455 104
imp 7443 7456
all 7457
= 628 264
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 261 7463
imp 7464 89
= 628 733
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 732 7470
imp 7471 89
imp 7472 104
imp 7465 7473
all 7474
all 7475
all 7476
spec 746 5 1777
spec 7477 1 7478
spec 744 51 7479
spec 7458 17 7480
spec 7431 0 7481
mp 1079 7482 1777
mp 248 7483 1777
intro 7484
mp 1079 1777 1777
intro 7486
intro 7487
mp 1081 1777 7488
intro 7489
dne 7490
mp 1079 7485 7491
intro 7492
mp 339 1777 1777
intro 7494
intro 7495
mp 1081 1777 7496
intro 7497
dne 7498
mp 339 7493 7499
intro 7500
mp 1082 1777 1777
intro 7502
intro 7503
mp 1084 1777 7504
intro 7505
dne 7506
mp 1082 7501 7507
intro 7508
mp 1084 1777 7363
intro 7510
dne 7511
mp 248 7509 7512
intro 7513
mp 1085 1777 1777
intro 7515
intro 7516
mp 1087 1777 7517
intro 7518
dne 7519
mp 1085 7514 7520
intro 7521
mp 1087 1777 7379
intro 7523
dne 7524
mp 232 7522 7525
intro 7526
mp 1088 7527 1777
mp 7404 1777 7528
intro 7529
gen 7530
mp 1090 1777 7531
intro 7532
dne 7533
mp 7403 1777 7534
intro 7535
gen 7536
mp 1093 1777 7537
intro 7538
dne 7539
intro 7540
gen 7541
mp 1096 7402 7542
intro 7543
= 5 51
= 17 51
s 3549
= 678 7547
imp 7548 89
all 7549
imp 7550 89
* 1 7547
+ 7552 127
= 112 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 7551 7558
imp 7559 89
= 7 7547
imp 7561 89
all 7562
imp 7563 89
+ 7552 5
= 112 7565
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 7564 7570
imp 7571 89
imp 7572 6301
imp 7560 7573
= 169 6603
imp 7575 89
all 7576
imp 7577 89
+ 6608 17
= 127 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 7578 7584
imp 7585 89
= 7 6603
imp 7587 89
all 7588
imp 7589 89
+ 6608 5
= 127 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7590 7596
imp 7597 89
imp 7598 104
imp 7586 7599
all 7600
spec 744 0 7479
spec 7601 17 7602
spec 7574 51 7603
mp 1049 7604 1777
mp 232 7605 1777
intro 7606
mp 1049 1777 1777
intro 7608
intro 7609
mp 1051 1777 7610
intro 7611
dne 7612
mp 1049 7607 7613
intro 7614
mp 311 1777 1777
intro 7616
intro 7617
mp 1051 1777 7618
intro 7619
dne 7620
mp 311 7615 7621
intro 7622
mp 1052 1777 1777
intro 7624
intro 7625
mp 1054 1777 7626
intro 7627
dne 7628
mp 1052 7623 7629
intro 7630
mp 1054 1777 7363
intro 7632
dne 7633
mp 248 7631 7634
intro 7635
mp 1055 1777 1777
intro 7637
intro 7638
mp 1057 1777 7639
intro 7640
dne 7641
mp 1055 7636 7642
intro 7643
mp 1057 1777 7379
intro 7645
dne 7646
mp 232 7644 7647
intro 7648
mp 1058 7649 1777
mp 7546 1777 7650
intro 7651
gen 7652
mp 1060 1777 7653
intro 7654
dne 7655
mp 7545 1777 7656
intro 7657
gen 7658
mp 1063 1777 7659
intro 7660
dne 7661
intro 7662
gen 7663
mp 1067 7544 7664
intro 7665
imp 1036 1009
all 7667
imp 1064 89
all 7669
imp 7670 89
ind 1036
spec 7669 51 1777
mp 326 7673 1777
intro 7674
mp 7671 7672 7675
spec 1009 1 1777
intro 7677
gen 7678
mp 7668 7676 7679
mp 1037 7666 7680
intro 7681
imp 1136 89
all 7683
imp 7684 89
imp 1009 7685
all 7686
imp 1094 89
all 7688
imp 7689 89
ind 1009
spec 7688 0 1777
mp 354 7692 1777
intro 7693
mp 7690 7691 7694
imp 1586 89
all 7696
imp 7697 89
imp 5497 89
imp 1328 7699
spec 1005 5 1777
spec 7700 1 7701
mp 913 7702 1777
imp 1468 89
all 7704
imp 7705 89
* 168 13
spec 7704 7707 1777
mp 997 1777 1777
intro 7709
intro 7710
mp 999 1777 7711
intro 7712
dne 7713
mp 997 7708 7714
intro 7715
mp 7706 1777 7716
intro 7717
gen 7718
mp 1002 7703 7719
intro 7720
dne 7721
mp 7698 1777 7722
intro 7723
gen 7724
mp 1008 1777 7725
intro 7726
dne 7727
intro 7728
gen 7729
mp 7687 7695 7730
mp 1010 7682 7731
intro 7732
* 1145 5565
s 7734
+ 7735 1
= 7736 1440
imp 7737 89
all 7738
imp 7739 89
+ 1445 7734
= 17 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 7740 7746
imp 7747 89
imp 7748 89
imp 1437 7749
imp 7750 89
imp 7751 89
imp 248 7752
imp 7753 89
imp 7754 89
imp 232 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 4179 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
+ 112 628
* 874 7770
s 7771
+ 7772 1
= 7773 4862
imp 7774 89
all 7775
imp 7776 89
+ 4867 7771
= 17 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7777 7783
imp 7784 89
imp 7785 89
imp 4859 7786
imp 7787 89
imp 7788 89
imp 248 7789
imp 7790 89
imp 7791 89
imp 232 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 5524 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
+ 112 635
* 952 7807
s 7808
+ 7809 1
= 7810 4960
imp 7811 89
all 7812
imp 7813 89
+ 4965 7808
= 17 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7814 7820
imp 7821 89
imp 7822 89
imp 4957 7823
imp 7824 89
imp 7825 89
imp 248 7826
imp 7827 89
imp 7828 89
imp 232 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 5624 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
spec 7841 1 1777
= 127 225
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 223 7849
imp 7850 89
= 127 241
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 239 7856
imp 7857 89
= 635 264
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 261 7863
imp 7864 89
= 635 279
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 277 7870
imp 7871 89
= 635 298
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 296 7877
imp 7878 89
imp 7872 7879
imp 7865 7880
imp 1140 7881
all 7882
all 7883
all 7884
= 169 1147
imp 7886 89
all 7887
imp 7888 89
+ 1152 17
= 127 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7889 7895
imp 7896 89
imp 7897 89
imp 7885 7898
imp 7899 89
imp 7900 89
imp 7858 7901
imp 7902 89
imp 7903 89
imp 7851 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
spec 5522 17 1777
= 217 7547
imp 7911 89
all 7912
imp 7913 89
+ 7552 51
= 112 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
= 233 1691
imp 7923 89
all 7924
imp 7925 89
+ 7409 0
= 112 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7926 7932
imp 7933 89
= 169 515
imp 7935 89
all 7936
imp 7937 89
* 1 515
+ 7939 17
= 628 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 7938 7945
imp 7946 89
* 250 262
s 7948
= 7 7949
imp 7950 89
all 7951
imp 7952 89
* 1 7949
+ 7954 5
= 628 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7953 7960
imp 7961 89
* 290 262
s 7963
= 289 7964
imp 7965 89
all 7966
imp 7967 89
* 1 7964
+ 7969 287
= 628 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7968 7975
imp 7976 89
imp 7962 7977
imp 7947 7978
imp 917 7979
all 7980
all 7981
all 7982
imp 7983 6453
imp 7984 89
imp 7985 89
imp 7934 7986
imp 7987 89
imp 7988 89
imp 7922 7989
imp 7990 89
spec 7907 5 1777
mp 7922 1777 1777
mp 7934 1777 1777
= 6708 1176
imp 7995 89
all 7996
imp 7997 89
* 677 628
s 7999
= 781 8000
imp 8001 89
all 8002
imp 8003 89
* 1 8000
+ 8005 112
= 635 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8004 8011
imp 8012 89
* 883 628
s 8014
= 7 8015
imp 8016 89
all 8017
imp 8018 89
* 1 8015
+ 8020 5
= 635 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8019 8026
imp 8027 89
* 1106 628
s 8029
= 6745 8030
imp 8031 89
all 8032
imp 8033 89
* 1 8030
+ 8035 6743
= 635 8036
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 8034 8041
imp 8042 89
imp 8028 8043
imp 8013 8044
imp 7998 8045
= 6764 1516
imp 8047 89
all 8048
imp 8049 89
* 679 635
s 8051
= 169 8052
imp 8053 89
all 8054
imp 8055 89
* 1 8052
+ 8057 17
= 806 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8056 8063
imp 8064 89
* 966 635
s 8066
= 7 8067
imp 8068 89
all 8069
imp 8070 89
* 1 8067
+ 8072 5
= 806 8073
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 8071 8078
imp 8079 89
* 967 635
s 8081
= 6800 8082
imp 8083 89
all 8084
imp 8085 89
* 1 8082
+ 8087 4989
= 806 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8086 8093
imp 8094 89
imp 8080 8095
imp 8065 8096
imp 8050 8097
all 8098
* 249 806
s 8100
= 169 8101
imp 8102 89
all 8103
imp 8104 89
* 1 8101
+ 8106 17
= 839 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8105 8112
imp 8113 89
* 250 806
s 8115
= 7 8116
imp 8117 89
all 8118
imp 8119 89
* 1 8116
+ 8121 5
= 839 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 8120 8127
imp 8128 89
* 290 806
s 8130
= 289 8131
imp 8132 89
all 8133
imp 8134 89
* 1 8131
+ 8136 287
= 839 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8135 8142
imp 8143 89
imp 8129 8144
imp 8114 8145
imp 4415 8146
all 8147
all 8148
spec 8149 17 1777
spec 8099 5 8150
spec 8046 1 8151
+ 806 1
= 8153 952
imp 8154 89
all 8155
imp 8156 89
= 6708 839
imp 8158 89
all 8159
imp 8160 89
= 6873 5
imp 8162 89
all 8163
imp 8164 89
imp 8165 6890
imp 8161 8166
spec 6903 635 6904
spec 8167 874 8168
mp 917 8169 1777
spec 102 635 1777
mp 8157 8170 8171
mp 1267 8152 8172
mp 7947 8173 1777
mp 7962 8174 1777
intro 8175
intro 8176
intro 8177
gen 8178
gen 8179
gen 8180
mp 7983 1777 8181
mp 6452 8182 1777
intro 8183
mp 7985 7994 8184
intro 8185
mp 7988 7993 8186
intro 8187
mp 7991 7992 8188
intro 8189
mp 7909 7910 8190
intro 8191
mp 5524 1777 8192
= 169 1429
imp 8194 89
all 8195
imp 8196 89
imp 644 396
imp 8197 8198
all 8199
all 8200
imp 8201 89
imp 7785 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
= 169 4851
imp 8210 89
all 8211
imp 8212 89
imp 8213 816
all 8214
all 8215
imp 8216 89
imp 4973 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
* 677 3586
imp 848 396
imp 799 8227
all 8228
all 8229
imp 8230 89
imp 795 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
all 8239
= 1477 808
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
imp 805 8245
imp 8246 89
imp 8247 396
imp 799 8248
all 8249
all 8250
imp 8251 89
imp 795 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
all 8260
all 8261
spec 831 17 1777
spec 8262 5 8263
spec 8240 883 8264
spec 8225 8226 8265
+ 127 635
* 952 8267
s 8268
+ 8269 1
= 8270 4960
imp 8271 89
all 8272
imp 8273 89
+ 4965 8268
= 17 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8282 89
imp 4957 8283
imp 8284 89
imp 8285 89
imp 248 8286
imp 8287 89
imp 8288 89
imp 232 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
+ 262 806
* 1176 8298
s 8299
+ 8300 1
= 8301 5082
imp 8302 89
all 8303
imp 8304 89
+ 5087 8299
= 17 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8305 8311
imp 8312 89
imp 8313 89
imp 5079 8314
imp 8315 89
imp 8316 89
imp 248 8317
imp 8318 89
imp 8319 89
imp 232 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
= 112 225
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 223 8333
imp 8334 89
= 112 241
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 239 8340
imp 8341 89
= 628 279
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 277 8347
imp 8348 89
= 628 298
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 296 8354
imp 8355 89
imp 8349 8356
imp 7465 8357
imp 4953 8358
all 8359
all 8360
all 8361
= 112 8275
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8274 8367
imp 8368 89
imp 8369 89
imp 8362 8370
imp 8371 89
imp 8372 89
imp 8342 8373
imp 8374 89
imp 8375 89
imp 8335 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
spec 8326 5 1777
spec 8379 1 1777
* 51 127
s 8384
= 217 8385
imp 8386 89
all 8387
imp 8388 89
* 1 8385
+ 8390 51
= 262 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8389 8396
imp 8397 89
= 233 1097
imp 8399 89
all 8400
imp 8401 89
= 233 953
imp 8403 89
all 8404
imp 8405 89
* 51 262
s 8407
= 7 8408
imp 8409 89
all 8410
imp 8411 89
* 1 8408
+ 8413 5
= 628 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 8412 8419
imp 8420 89
imp 8421 7572
imp 8406 8422
spec 8200 0 1777
spec 8423 51 8424
spec 330 1145 1777
mp 8402 8425 8426
mp 8398 8427 1777
mp 232 1777 8428
= 233 2635
imp 8430 89
all 8431
imp 8432 89
* 1 2635
+ 8434 0
= 262 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8433 8440
imp 8441 89
= 217 1097
imp 8443 89
all 8444
imp 8445 89
= 217 953
imp 8447 89
all 8448
imp 8449 89
= 7 1619
imp 8451 89
all 8452
imp 8453 89
* 1 1619
+ 8455 5
= 628 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 8454 8461
imp 8462 89
imp 8463 7429
imp 8450 8464
spec 8200 51 1777
spec 8465 0 8466
= 233 874
imp 8468 89
all 8469
imp 8470 89
= 217 6
imp 8472 89
all 8473
imp 8474 89
imp 415 8475
spec 175 51 1777
spec 8476 1145 8477
spec 330 628 1777
mp 8471 8478 8479
mp 8446 8467 8480
mp 8442 8481 1777
mp 248 1777 8482
= 17 839
imp 8484 89
* 290 635
s 8486
= 289 8487
imp 8488 89
all 8489
imp 8490 89
* 1 8487
+ 8492 287
= 806 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 8491 8498
imp 8499 89
+ 290 1
= 8501 4851
imp 8502 89
all 8503
imp 8504 89
+ 1106 1
= 8506 4949
imp 8507 89
all 8508
imp 8509 89
* 1106 806
s 8511
= 7 8512
imp 8513 89
all 8514
imp 8515 89
* 1 8512
+ 8517 5
= 839 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8516 8523
imp 8524 89
* 1106 262
s 8526
= 7 8527
imp 8528 89
all 8529
imp 8530 89
* 1 8527
+ 8532 5
= 628 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 8531 8538
imp 8539 89
imp 8525 8540
imp 8510 8541
* 168 8
= 169 5071
imp 8544 89
all 8545
imp 8546 89
* 168 839
s 8548
= 7 8549
imp 8550 89
all 8551
imp 8552 89
* 1 8549
+ 8554 5
= 1477 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8553 8560
imp 8561 89
imp 8562 644
imp 8547 8563
all 8564
spec 8565 1587 1777
spec 8542 8543 8566
= 8506 6
imp 8568 89
all 8569
imp 8570 89
imp 6890 8571
spec 175 1587 1777
spec 8572 1176 8573
mp 1520 8574 1777
mp 8505 8567 8575
* 250 635
s 8577
= 7 8578
imp 8579 89
all 8580
imp 8581 89
* 1 8578
+ 8583 5
= 806 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8582 8589
imp 8590 89
* 249 635
s 8592
= 169 8593
imp 8594 89
all 8595
imp 8596 89
* 1 8593
+ 8598 17
= 806 8599
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 8597 8604
imp 8605 89
= 6708 3164
imp 8607 89
all 8608
imp 8609 89
* 677 806
s 8611
= 781 8612
imp 8613 89
all 8614
imp 8615 89
* 1 8612
+ 8617 112
= 839 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8616 8623
imp 8624 89
* 883 806
s 8626
= 7 8627
imp 8628 89
all 8629
imp 8630 89
* 1 8627
+ 8632 5
= 839 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8631 8638
imp 8639 89
= 6745 8512
imp 8641 89
all 8642
imp 8643 89
+ 8517 6743
= 839 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 8644 8650
imp 8651 89
imp 8640 8652
imp 8625 8653
imp 8610 8654
= 6764 3340
imp 8656 89
all 8657
imp 8658 89
* 679 839
s 8660
= 169 8661
imp 8662 89
all 8663
imp 8664 89
* 1 8661
+ 8666 17
= 1477 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
imp 8665 8672
imp 8673 89
* 966 839
s 8675
= 7 8676
imp 8677 89
all 8678
imp 8679 89
* 1 8676
+ 8681 5
= 1477 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 8680 8687
imp 8688 89
* 967 839
s 8690
= 6800 8691
imp 8692 89
all 8693
imp 8694 89
* 1 8691
+ 8696 4989
= 1477 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8695 8702
imp 8703 89
imp 8689 8704
imp 8674 8705
imp 8659 8706
all 8707
* 249 1477
s 8709
= 169 8710
imp 8711 89
all 8712
imp 8713 89
* 1 8710
+ 8715 17
= 2644 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8714 8721
imp 8722 89
* 250 1477
s 8724
= 7 8725
imp 8726 89
all 8727
imp 8728 89
* 1 8725
+ 8730 5
= 2644 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 8729 8736
imp 8737 89
* 290 1477
s 8739
= 289 8740
imp 8741 89
all 8742
imp 8743 89
* 1 8740
+ 8745 287
= 2644 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8744 8751
imp 8752 89
imp 8738 8753
imp 8723 8754
imp 5938 8755
all 8756
all 8757
spec 8758 17 1777
spec 8708 5 8759
spec 8655 1 8760
mp 1520 8761 1777
= 781 4851
imp 8763 89
all 8764
imp 8765 89
all 8565
s 5934
= 169 8768
imp 8769 89
all 8770
imp 8771 89
* 168 1477
s 8773
= 7 8774
imp 8775 89
all 8776
imp 8777 89
* 1 8774
+ 8779 5
= 2644 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 8778 8785
imp 8786 89
imp 8787 815
imp 8772 8788
all 8789
all 8790
= 678 4949
imp 8792 89
all 8793
imp 8794 89
* 677 262
s 8796
= 7 8797
imp 8798 89
all 8799
imp 8800 89
* 1 8797
+ 8802 5
= 628 8803
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 8801 8808
imp 8809 89
= 7 8612
imp 8811 89
all 8812
imp 8813 89
+ 8617 5
= 839 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8814 8820
imp 8821 89
imp 8810 8822
imp 8795 8823
imp 8791 8824
s 6160
= 169 8826
imp 8827 89
all 8828
imp 8829 89
* 168 2644
s 8831
= 7 8832
imp 8833 89
all 8834
imp 8835 89
* 1 8832
+ 8837 5
= 2823 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8836 8843
imp 8844 89
imp 8845 848
imp 8830 8846
all 8847
all 8848
imp 644 8562
imp 8547 8850
imp 8849 8851
all 8852
* 168 2823
s 8854
= 7 8855
imp 8856 89
all 8857
imp 8858 89
* 1 8855
+ 8860 5
= 3735 8861
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 8859 8866
imp 8867 89
imp 8868 8562
imp 627 8869
all 8870
all 8871
imp 815 8787
imp 856 8873
imp 8872 8874
all 8875
all 8876
* 168 3735
s 8878
= 7 8879
imp 8880 89
all 8881
imp 8882 89
* 1 8879
+ 8884 5
= 3892 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8883 8890
imp 8891 89
= 2644 637
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 634 8897
imp 8898 89
imp 8892 8899
imp 627 8900
all 8901
all 8902
= 839 759
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 757 8908
imp 8909 89
imp 8910 8845
imp 856 8911
imp 8903 8912
all 8913
all 8914
all 8915
* 168 3892
s 8917
= 7 8918
imp 8919 89
all 8920
imp 8921 89
v n15
* 1 8918
+ 8924 5
= 8923 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 8922 8930
imp 8931 89
imp 8932 644
imp 627 8933
all 8934
all 8935
imp 863 8868
imp 856 8937
imp 8936 8938
all 8939
all 8940
all 8941
all 8942
v n16
= 8944 841
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 838 8949
imp 8950 89
imp 8951 644
imp 627 8952
all 8953
all 8954
= 3892 637
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
imp 634 8960
imp 8961 89
imp 863 8962
imp 856 8963
imp 8955 8964
all 8965
all 8966
all 8967
all 8968
all 8969
spec 872 635 1777
spec 8970 628 8971
spec 8943 127 8972
spec 8916 112 8973
spec 8877 1429 8974
spec 8853 17 8975
spec 8825 5 8976
mp 8767 8977 1777
= 781 250
imp 8979 89
all 8980
imp 8981 89
= 678 883
imp 8983 89
all 8984
imp 8985 89
= 678 5
imp 8987 89
all 8988
imp 8989 89
imp 6890 8990
imp 8986 8991
= 1374 17
imp 8993 89
all 8994
imp 8995 89
= 1374 5
imp 8997 89
all 8998
imp 8999 89
imp 108 9000
imp 8996 9001
all 9002
spec 125 168 1777
spec 9003 1587 9004
spec 8992 1429 9005
spec 102 168 1777
mp 8982 9006 9007
mp 4855 9008 1777
mp 8766 8978 9009
mp 271 9010 1777
mp 8606 8762 9011
= 6708 4949
imp 9013 89
all 9014
imp 9015 89
* 883 262
s 9017
= 7 9018
imp 9019 89
all 9020
imp 9021 89
* 1 9018
+ 9023 5
= 628 9024
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 9022 9029
imp 9030 89
imp 9031 8640
imp 9016 9032
imp 8791 9033
spec 8853 168 8975
spec 9034 1 9035
mp 8767 9036 1777
mp 4855 9037 1777
mp 286 9038 1777
mp 8591 9012 9039
mp 8500 8576 9040
intro 9041
= 781 1477
imp 9043 89
all 9044
imp 9045 89
= 6708 6
imp 9047 89
all 9048
imp 9049 89
imp 8990 9050
spec 175 168 1777
spec 9051 839 9052
= 113 1477
imp 9054 89
all 9055
imp 9056 89
imp 6301 89
imp 9058 8990
imp 751 9059
spec 210 17 1777
spec 9060 839 9061
= 781 1516
imp 9063 89
all 9064
imp 9065 89
= 678 6
imp 9067 89
all 9068
imp 9069 89
imp 9070 751
spec 438 17 1777
spec 9071 839 9072
imp 9050 8990
spec 438 168 1777
spec 9074 1176 9075
mp 4855 9076 1777
mp 9066 9073 9077
mp 9057 9062 9078
mp 8485 9079 1777
mp 9046 9053 9080
mp 1520 9042 9081
mp 305 1777 9082
intro 9083
* 6 5994
s 9085
+ 9086 1
s 6
s 9088
* 9089 262
s 9090
= 9087 9091
imp 9092 89
all 9093
imp 9094 89
* 1 9091
+ 9096 9085
= 628 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9095 9102
imp 9103 89
subst 4346 17 839 1777 4459
+ 5 17
* 3164 9106
s 9107
+ 9108 1
s 4949
* 9110 262
s 9111
= 9109 9112
imp 9113 89
all 9114
imp 9115 89
* 1 9112
+ 9117 9107
= 628 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9116 9123
imp 9124 89
* 1516 127
s 9126
= 169 9127
imp 9128 89
all 9129
imp 9130 89
* 1 9127
+ 9132 17
= 262 9133
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 9131 9138
imp 9139 89
= 4823 9127
imp 9141 89
all 9142
imp 9143 89
+ 9132 628
= 262 9145
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 9144 9150
imp 9151 89
* 3164 262
s 9153
= 6033 9154
imp 9155 89
all 9156
imp 9157 89
* 1 9154
+ 9159 635
= 628 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9158 9165
imp 9166 89
= 7 9154
imp 9168 89
all 9169
imp 9170 89
+ 9159 5
= 628 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 9171 9177
imp 9178 89
imp 9179 5993
imp 9167 9180
* 3340 628
s 9182
= 169 9183
imp 9184 89
all 9185
imp 9186 89
* 1 9183
+ 9188 17
= 635 9189
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
imp 9187 9194
imp 9195 89
= 7 9183
imp 9197 89
all 9198
imp 9199 89
+ 9188 5
= 635 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9200 9206
imp 9207 89
imp 9208 104
imp 9196 9209
all 9210
= 7 8593
imp 9212 89
all 9213
imp 9214 89
+ 8598 5
= 806 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9215 9221
imp 9222 89
imp 9223 104
imp 8606 9224
all 9225
all 9226
= 839 264
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 261 9232
imp 9233 89
= 839 733
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 732 9239
imp 9240 89
imp 9241 104
imp 9234 9242
all 9243
all 9244
all 9245
spec 746 127 1777
spec 9246 112 9247
spec 9227 839 9248
spec 9211 262 9249
spec 9181 5 9250
* 1516 635
s 9252
= 4823 9253
imp 9254 89
all 9255
imp 9256 89
* 1 9253
+ 9258 628
= 806 9259
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 9257 9264
imp 9265 89
= 6921 4851
imp 9267 89
all 9268
imp 9269 89
= 6955 4949
imp 9271 89
all 9272
imp 9273 89
* 3164 806
s 9275
= 7 9276
imp 9277 89
all 9278
imp 9279 89
* 1 9276
+ 9281 5
= 839 9282
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 9280 9287
imp 9288 89
imp 9289 9179
imp 9274 9290
spec 8565 839 1777
spec 9291 262 9292
= 6955 3164
imp 9294 89
all 9295
imp 9296 89
imp 6963 6963
imp 9297 9298
+ 3340 1
= 9300 17
imp 9301 89
all 9302
imp 9303 89
= 9300 5
imp 9305 89
all 9306
imp 9307 89
imp 108 9308
imp 9304 9309
all 9310
spec 125 1176 1777
spec 9311 1176 9312
spec 9299 1429 9313
spec 92 1176 1777
mp 6952 9314 9315
spec 102 1176 1777
mp 9270 9316 9317
mp 9270 9293 9318
mp 9266 9319 1777
mp 9152 9251 9320
* 6 262
s 9322
= 781 9323
imp 9324 89
all 9325
imp 9326 89
* 1 9323
+ 9328 112
= 628 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9327 9334
imp 9335 89
subst 9336 17 839 1777 1777
mp 9140 9321 9337
+ 635 5
* 3164 9339
s 9340
+ 9341 1
= 9342 9112
imp 9343 89
all 9344
imp 9345 89
+ 9117 9340
= 628 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 9346 9352
imp 9353 89
* 4851 127
s 9355
= 7 9356
imp 9357 89
all 9358
imp 9359 89
* 1 9356
+ 9361 5
= 262 9362
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
imp 9360 9367
imp 9368 89
= 6908 9356
imp 9370 89
all 9371
imp 9372 89
+ 9361 839
= 262 9374
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 9373 9379
imp 9380 89
* 4949 262
s 9382
= 6921 9383
imp 9384 89
all 9385
imp 9386 89
* 1 9383
+ 9388 1477
= 628 9389
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 9387 9394
imp 9395 89
= 7 9383
imp 9397 89
all 9398
imp 9399 89
+ 9388 5
= 628 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 9400 9406
imp 9407 89
= 839 1
imp 9408 9409
imp 9396 9410
* 5071 628
s 9412
= 169 9413
imp 9414 89
all 9415
imp 9416 89
* 1 9413
+ 9418 17
= 635 9419
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 9417 9424
imp 9425 89
= 7 9413
imp 9427 89
all 9428
imp 9429 89
+ 9418 5
= 635 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 9430 9436
imp 9437 89
imp 9438 104
imp 9426 9439
all 9440
spec 9227 1176 9248
spec 9441 806 9442
spec 9411 1 9443
* 4851 635
s 9445
= 6908 9446
imp 9447 89
all 9448
imp 9449 89
* 1 9446
+ 9451 839
= 806 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9450 9457
imp 9458 89
+ 4851 1
= 9460 4851
imp 9461 89
all 9462
imp 9463 89
+ 4949 1
= 9465 4949
imp 9466 89
all 9467
imp 9468 89
* 4949 806
s 9470
= 7 9471
imp 9472 89
all 9473
imp 9474 89
* 1 9471
+ 9476 5
= 839 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 9475 9482
imp 9483 89
imp 9484 9408
imp 9469 9485
spec 8565 1176 1777
spec 9486 806 9487
spec 92 1429 1777
mp 9464 9488 9489
mp 9459 9490 1777
mp 9381 9444 9491
* 9088 262
s 9493
= 169 9494
imp 9495 89
all 9496
imp 9497 89
* 1 9494
+ 9499 17
= 628 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9498 9505
imp 9506 89
subst 9507 17 839 1777 1777
mp 9369 9492 9508
subst 9354 806 1 9509 1777
subst 9125 262 5 9338 9510
subst 9104 839 17 9105 9511
mp 305 1777 9512
intro 9513
mp 8485 9084 9514
intro 9515
dne 9516
intro 9517
intro 9518
intro 9519
gen 9520
gen 9521
gen 9522
mp 4859 1777 9523
mp 7785 9524 1777
intro 9525
mp 7788 8483 9526
intro 9527
mp 7791 8429 9528
intro 9529
mp 7794 8383 9530
intro 9531
mp 8381 8382 9532
intro 9533
intro 9534
mp 8201 1777 1777
intro 9536
intro 9537
mp 8203 1777 9538
intro 9539
dne 9540
mp 8201 9535 9541
intro 9542
mp 7785 1777 1777
intro 9544
intro 9545
mp 8203 1777 9546
intro 9547
dne 9548
mp 7785 9543 9549
intro 9550
mp 8204 9551 1777
mp 8328 1777 9552
intro 9553
gen 9554
mp 8206 1777 9555
intro 9556
dne 9557
mp 8297 1777 9558
intro 9559
gen 9560
mp 8209 8266 9561
intro 9562
dne 9563
mp 7800 8193 9564
intro 9565
mp 7803 7844 9566
intro 9567
mp 7843 1777 9568
intro 9569
gen 9570
mp 6454 6468 9571
intro 9572
dne 9573
intro 9574
mp 898 1777 1777
intro 9576
intro 9577
mp 900 1777 9578
intro 9579
dne 9580
mp 898 9575 9581
intro 9582
mp 882 1777 1777
intro 9584
intro 9585
mp 900 1777 9586
intro 9587
dne 9588
mp 882 9583 9589
intro 9590
mp 901 1777 1777
intro 9592
intro 9593
mp 903 1777 9594
intro 9595
dne 9596
mp 901 9591 9597
intro 9598
mp 903 1777 7363
intro 9600
dne 9601
mp 248 9599 9602
intro 9603
mp 904 1777 1777
intro 9605
intro 9606
mp 906 1777 9607
intro 9608
dne 9609
mp 904 9604 9610
intro 9611
mp 906 1777 7379
intro 9613
dne 9614
mp 232 9612 9615
intro 9616
mp 907 9617 1777
mp 7806 1777 9618
intro 9619
gen 9620
mp 909 1777 9621
intro 9622
dne 9623
mp 7769 1777 9624
intro 9625
gen 9626
mp 912 1777 9627
intro 9628
dne 9629
intro 9630
gen 9631
gen 9632
mp 1006 7733 9633
intro 9634
imp 9223 89
all 9636
imp 848 89
all 9638
imp 9639 89
= 1477 389
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
imp 378 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
all 9650
spec 406 628 1777
spec 9651 262 9652
spec 9640 5 9653
= 7 515
imp 9655 89
all 9656
imp 9657 89
+ 7939 5
= 628 9659
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 9658 9664
imp 9665 89
= 169 8000
imp 9667 89
all 9668
imp 9669 89
+ 8005 17
= 635 9671
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 9670 9676
imp 9677 89
= 7 8000
imp 9679 89
all 9680
imp 9681 89
+ 8005 5
= 635 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 9682 9688
imp 9689 89
imp 9690 104
imp 9678 9691
= 7 8052
imp 9693 89
all 9694
imp 9695 89
+ 8057 5
= 806 9697
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 9696 9702
imp 9703 89
imp 9704 104
imp 8065 9705
all 9706
= 7 8101
imp 9708 89
all 9709
imp 9710 89
+ 8106 5
= 839 9712
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 9711 9717
imp 9718 89
imp 9719 104
imp 8114 9720
all 9721
all 9722
= 1477 264
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
imp 261 9728
imp 9729 89
= 1477 733
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 732 9735
imp 9736 89
imp 9737 104
imp 9730 9738
all 9739
all 9740
all 9741
spec 746 262 1777
spec 9742 127 9743
spec 9723 17 9744
spec 9707 1 9745
spec 9692 5 9746
= 781 127
imp 9748 89
all 9749
imp 9750 89
= 678 262
imp 9752 89
all 9753
imp 9754 89
imp 8822 9690
imp 9755 9756
imp 8562 815
imp 799 9758
all 9759
spec 9760 17 1777
spec 9757 1 9761
mp 9751 9762 1777
mp 9223 9763 1777
mp 9666 9747 9764
mp 7947 9765 1777
subst 8822 1 5 9766 1777
mp 8606 1777 9767
intro 9768
gen 9769
mp 9637 9654 9770
intro 9771
dne 9772
intro 9773
intro 9774
intro 9775
gen 9776
gen 9777
gen 9778
gen 9779
gen 9780
gen 9781
gen 9782
mp 873 9635 9783
intro 9784
imp 495 454
imp 415 9786
all 9787
+ 262 17
+ 9789 1
= 9790 5
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 9788 9795
imp 9796 89
imp 9797 89
imp 415 9798
imp 9799 89
imp 9800 89
all 9801
+ 5382 1
= 9803 5
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 457 9808
imp 9809 89
imp 9810 89
imp 415 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
spec 467 113 1777
spec 9816 5 9817
= 169 635
imp 9819 89
all 9820
imp 9821 89
imp 9822 8227
all 9823
all 9824
imp 9825 89
imp 1244 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 815 766
imp 799 9835
all 9836
all 9837
imp 9838 89
all 9839
+ 262 1
= 9841 5
imp 9842 89
all 9843
imp 9844 89
= 8 262
imp 9846 89
all 9847
imp 9848 89
imp 9849 454
imp 415 9850
all 9851
+ 628 1
= 9853 5
imp 9854 89
all 9855
imp 9856 89
imp 848 766
imp 9822 9858
all 9859
all 9860
imp 9861 89
all 9862
imp 9863 89
imp 9857 9864
imp 9852 9865
imp 415 9866
+ 635 1
= 9868 5
imp 9869 89
all 9870
imp 9871 89
imp 8562 766
imp 627 9873
all 9874
all 9875
imp 9876 89
all 9877
imp 9878 89
imp 9872 9879
imp 457 9880
imp 415 9881
all 9882
= 8153 5
imp 9884 89
all 9885
imp 9886 89
imp 8899 766
imp 627 9888
all 9889
all 9890
imp 9891 89
all 9892
imp 9893 89
imp 9887 9894
imp 457 9895
imp 415 9896
all 9897
all 9898
spec 779 127 1777
spec 9899 112 9900
spec 9883 17 9901
spec 9867 1 9902
mp 415 9903 1777
mp 9788 9904 1777
= 9841 9789
imp 9906 89
all 9907
imp 9908 89
= 9853 5382
imp 9910 89
all 9911
imp 9912 89
imp 9807 9857
imp 9913 9914
= 9868 17
imp 9916 89
all 9917
imp 9918 89
imp 108 9872
imp 9919 9920
all 9921
spec 125 127 1777
spec 9922 3641 9923
spec 9915 1 9924
= 3641 3641
spec 9907 5 1777
refl 3641
law 9928
mp 9926 9927 9929
intro 9930
mp 9909 9925 9931
mp 9794 9932 1777
mp 9845 9905 9933
= 169 806
imp 9935 89
all 9936
imp 9937 89
imp 8562 396
imp 9938 9939
all 9940
all 9941
imp 9942 89
imp 1386 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
* 679 112
s 9952
= 678 9953
imp 9954 89
all 9955
imp 9956 89
* 1 9953
+ 9958 127
= 5 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9957 9964
imp 9965 89
= 7 512
imp 9967 89
all 9968
imp 9969 89
* 1 512
+ 9971 5
= 127 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9970 9977
imp 9978 89
= 112 9972
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9970 9984
imp 9985 89
imp 9979 9986
imp 9822 9987
all 9988
all 9989
imp 9990 89
imp 9966 9991
imp 9992 89
imp 9993 89
all 9994
imp 9849 547
imp 415 9996
all 9997
= 8 628
imp 9999 89
all 10000
imp 10001 89
imp 10002 613
imp 415 10003
all 10004
* 1145 127
s 10006
= 169 10007
imp 10008 89
all 10009
imp 10010 89
* 1 10007
+ 10012 17
= 5 10013
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
imp 10011 10018
imp 10019 89
= 262 637
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 634 10025
imp 10026 89
imp 10027 651
imp 9938 10028
all 10029
all 10030
imp 10031 89
imp 10020 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 450 10037
imp 10005 10038
imp 609 10039
imp 450 499
imp 415 10041
all 10042
= 5 7940
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 7938 10048
imp 10049 89
= 628 808
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 805 10055
imp 10056 89
= 112 808
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 805 10062
imp 10063 89
imp 10057 10064
imp 627 10065
all 10066
all 10067
imp 10068 89
imp 10050 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 495 10074
imp 10043 10075
imp 491 10076
all 10077
spec 667 1 1777
spec 666 5 10079
spec 10078 112 10080
spec 10040 17 10081
mp 411 10082 1777
mp 9998 10083 1777
= 9803 17
imp 10085 89
all 10086
imp 10087 89
= 113 5382
imp 10089 89
all 10090
imp 10091 89
+ 635 127
= 128 10093
imp 10094 89
all 10095
imp 10096 89
+ 10093 1
= 10098 5
imp 10099 89
all 10100
imp 10101 89
imp 10102 751
imp 10097 10103
= 9841 17
imp 10105 89
all 10106
imp 10107 89
imp 108 9845
imp 10108 10109
all 10110
spec 125 17 1777
spec 10111 9789 10112
spec 10104 5 10113
+ 17 262
= 10115 9789
spec 10090 262 1777
spec 3587 262 3588
mp 10116 10117 10118
intro 10119
mp 10092 10114 10120
mp 10088 10121 1777
mp 117 10084 10122
= 169 839
imp 10124 89
all 10125
imp 10126 89
imp 8787 396
imp 10127 10128
all 10129
all 10130
imp 10131 89
imp 5366 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
spec 10138 1 1777
imp 848 9986
imp 9822 10142
all 10143
all 10144
imp 10145 89
imp 9966 10146
imp 10147 89
spec 9946 17 1777
mp 9966 1777 1777
= 781 806
imp 10151 89
all 10152
imp 10153 89
= 262 7163
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 7162 10159
imp 10160 89
= 127 7163
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 7162 10166
imp 10167 89
imp 10161 10168
imp 10154 10169
= 262 808
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 805 10175
imp 10176 89
imp 10057 10177
imp 10127 10178
all 10179
spec 10180 5 1777
spec 10170 1 10181
mp 9822 10182 1777
= 7 6821
imp 10184 89
all 10185
imp 10186 89
+ 6826 5
= 1477 10188
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 10187 10193
imp 10194 89
imp 10195 10161
imp 10154 10196
imp 8787 10057
imp 10127 10198
all 10199
spec 10200 5 1777
spec 10197 1 10201
mp 9822 10202 1777
mp 848 10203 1777
mp 9979 10183 10204
intro 10205
intro 10206
gen 10207
gen 10208
mp 10145 10150 10209
intro 10210
mp 10148 10149 10211
intro 10212
mp 9948 10141 10213
intro 10214
intro 10215
mp 9990 1777 1777
intro 10217
intro 10218
mp 9992 1777 10219
intro 10220
dne 10221
mp 9990 10216 10222
intro 10223
intro 10150
intro 10225
mp 9992 1777 10226
intro 10227
dne 10228
mp 9966 10224 10229
intro 10230
mp 9993 10231 1777
mp 10140 1777 10232
intro 10233
gen 10234
mp 9995 10123 10235
intro 10236
dne 10237
mp 9951 1777 10238
intro 10239
gen 10240
mp 9840 9934 10241
intro 10242
dne 10243
intro 10244
mp 9794 1777 1777
intro 10246
intro 10247
mp 9796 1777 10248
intro 10249
dne 10250
mp 9794 10245 10251
intro 10252
mp 9788 1777 1777
intro 10254
intro 10255
mp 9796 1777 10256
intro 10257
dne 10258
mp 9788 10253 10259
intro 10260
mp 9797 1777 1777
intro 10262
intro 10263
mp 9799 1777 10264
intro 10265
dne 10266
mp 9797 10261 10267
intro 10268
mp 415 1777 1777
intro 10270
intro 10271
mp 9799 1777 10272
intro 10273
dne 10274
mp 415 10269 10275
intro 10276
mp 9800 10277 1777
mp 9834 1777 10278
intro 10279
gen 10280
mp 9802 9818 10281
intro 10282
dne 10283
gen 10284
gen 10285
gen 10286
gen 10287
mp 832 9785 10288
intro 10289
= 169 127
imp 10291 89
all 10292
imp 10293 89
imp 815 9986
imp 10294 10295
all 10296
all 10297
imp 10298 89
all 10299
imp 10300 89
imp 450 10301
all 10302
= 25 17
imp 10304 89
all 10305
imp 10306 89
spec 10302 5 1777
spec 92 5 1777
mp 10307 10308 10309
intro 10310
= 169 677
imp 10312 89
all 10313
imp 10314 89
imp 10315 10295
all 10316
all 10317
imp 10318 89
all 10319
imp 10320 89
imp 554 10321
imp 10302 10322
all 10323
= 2 17
imp 10325 89
all 10326
imp 10327 89
= 169 0
imp 10329 89
all 10330
imp 10331 89
imp 10332 767
all 10333
all 10334
imp 10335 89
all 10336
imp 10337 89
imp 10328 10338
ind 10302
= 628 9972
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 9970 10345
imp 10346 89
= 0 389
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 378 10352
imp 10353 89
imp 10347 10354
imp 10332 10355
all 10356
all 10357
spec 10336 0 1777
= 169 17
imp 10360 89
all 10361
imp 10362 89
spec 181 5 1777
= 781 0
imp 10365 89
all 10366
imp 10367 89
= 781 5
imp 10369 89
all 10370
imp 10371 89
imp 97 10372
imp 10368 10373
= 678 17
imp 10375 89
all 10376
imp 10377 89
imp 108 8990
imp 10378 10379
all 10380
spec 125 6 1777
spec 10381 0 10382
spec 10374 5 10383
mp 10332 10384 1777
spec 97 5 1777
mp 10328 10385 10386
mp 10363 10364 10387
intro 10388
dne 10389
intro 10390
intro 10391
gen 10392
gen 10393
mp 10358 10359 10394
intro 10395
intro 10396
mp 10339 10340 10397
mp 450 1777 1777
= 169 679
imp 10400 89
all 10401
imp 10402 89
imp 848 651
imp 10403 10404
all 10405
all 10406
imp 10407 89
all 10408
imp 10409 89
imp 7170 89
all 10411
imp 815 89
all 10413
imp 10414 89
= 839 389
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 378 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
all 10425
spec 406 262 1777
spec 10426 127 10427
spec 10415 5 10428
= 169 1145
imp 10430 89
all 10431
imp 10432 89
imp 8562 10064
imp 10433 10434
all 10435
all 10436
imp 10437 89
all 10438
imp 10439 89
= 169 8797
imp 10441 89
all 10442
imp 10443 89
+ 8802 17
= 5 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10444 10450
imp 10451 89
imp 10177 10064
imp 799 10453
all 10454
all 10455
imp 10456 89
imp 10452 10457
imp 10458 89
imp 10459 89
all 10460
= 233 262
imp 10462 89
all 10463
imp 10464 89
= 59 628
imp 10466 89
all 10467
imp 10468 89
imp 9849 10469
imp 415 10470
all 10471
* 679 628
s 10473
= 169 10474
imp 10475 89
all 10476
imp 10477 89
* 1 10474
+ 10479 17
= 5 10480
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 10478 10485
imp 10486 89
= 628 841
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 838 10492
imp 10493 89
= 112 841
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
imp 838 10499
imp 10500 89
imp 10494 10501
imp 9822 10502
all 10503
all 10504
imp 10505 89
imp 10487 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 9849 10511
imp 10472 10512
imp 10465 10513
= 233 628
imp 10515 89
all 10516
imp 10517 89
= 59 635
imp 10519 89
all 10520
imp 10521 89
imp 450 10522
imp 415 10523
all 10524
= 5 8599
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 8597 10530
imp 10531 89
= 635 8555
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 8553 10537
imp 10538 89
= 112 8555
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 8553 10544
imp 10545 89
imp 10539 10546
imp 627 10547
all 10548
all 10549
imp 10550 89
imp 10532 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10002 10556
imp 10525 10557
imp 10518 10558
all 10559
= 806 637
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
imp 634 10565
imp 10566 89
imp 10567 651
imp 627 10568
all 10569
all 10570
imp 10571 89
imp 623 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 450 10577
imp 616 10578
imp 609 10579
all 10580
all 10581
spec 667 5 1777
spec 10582 112 10583
spec 10560 17 10584
spec 10514 1 10585
mp 491 10586 1777
= 8 635
imp 10588 89
all 10589
imp 10590 89
imp 10591 10469
imp 415 10592
spec 10593 1 1777
mp 415 10594 1777
= 128 628
imp 10596 89
all 10597
imp 10598 89
= 25 262
imp 10600 89
all 10601
imp 10602 89
imp 9845 108
imp 10603 10604
spec 125 1 1777
spec 124 112 10606
spec 10605 262 10607
mp 495 10608 1777
mp 10599 10609 1777
mp 10002 10595 10610
intro 10611
intro 10612
gen 10613
mp 502 10587 10614
= 9868 127
imp 10616 89
all 10617
imp 10618 89
= 25 806
imp 10620 89
all 10621
imp 10622 89
imp 9887 108
imp 10623 10624
spec 124 628 10606
spec 10625 112 10626
= 7 6714
imp 10628 89
all 10629
imp 10630 89
+ 6719 5
= 806 10632
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10631 10637
imp 10638 89
= 8 806
imp 10640 89
all 10641
imp 10642 89
imp 10639 10643
= 8 839
imp 10645 89
all 10646
imp 10647 89
imp 848 10648
all 10649
= 8 1477
imp 10651 89
all 10652
imp 10653 89
imp 9647 10654
all 10655
all 10656
spec 672 628 1777
spec 10657 262 10658
spec 10650 17 10659
spec 10644 1 10660
mp 7170 10661 1777
mp 10591 10627 10662
mp 10619 10663 1777
mp 495 10615 10664
= 169 874
imp 10666 89
all 10667
imp 10668 89
imp 8787 10501
imp 10669 10670
all 10671
all 10672
imp 10673 89
all 10674
imp 10675 89
spec 10674 1 1777
= 5 262
imp 10678 89
= 781 635
imp 10680 89
all 10681
imp 10682 89
= 628 9712
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
imp 9711 10688
imp 10689 89
= 127 9712
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 9711 10695
imp 10696 89
imp 10690 10697
imp 10683 10698
= 262 8555
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
imp 8553 10704
imp 10705 89
imp 10539 10706
imp 9938 10707
all 10708
spec 10709 5 1777
spec 10699 1 10710
mp 799 10711 1777
= 7 8710
imp 10713 89
all 10714
imp 10715 89
+ 8715 5
= 2644 10717
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 10716 10722
imp 10723 89
imp 10724 10690
imp 10683 10725
imp 8845 10539
imp 9938 10727
all 10728
spec 10729 5 1777
spec 10726 1 10730
mp 799 10731 1777
mp 8562 10732 1777
mp 10177 10712 10733
intro 10734
= 25 628
imp 10736 89
all 10737
imp 10738 89
imp 5147 89
imp 10740 10372
imp 121 10741
spec 210 5 1777
spec 10742 262 10743
= 781 6
imp 10745 89
all 10746
imp 10747 89
imp 10748 121
spec 438 5 1777
spec 10749 262 10750
mp 10433 10751 1777
mp 10739 10744 10752
mp 10679 10753 1777
mp 799 10735 10754
mp 10064 1777 10755
intro 10756
* 6 806
s 10758
= 169 10759
imp 10760 89
all 10761
imp 10762 89
* 1 10759
+ 10764 17
= 127 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 10763 10770
imp 10771 89
subst 2146 5 262 1777 2177
* 1145 839
s 10774
= 7 10775
imp 10776 89
all 10777
imp 10778 89
* 1 10775
+ 10780 5
= 1477 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 10779 10786
imp 10787 89
* 874 806
s 10789
= 7 10790
imp 10791 89
all 10792
imp 10793 89
* 1 10790
+ 10795 5
= 127 10796
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 10794 10801
imp 10802 89
= 678 10775
imp 10804 89
all 10805
imp 10806 89
+ 10780 127
= 1477 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
imp 10807 10813
imp 10814 89
* 874 1477
s 10816
= 1374 10817
imp 10818 89
all 10819
imp 10820 89
* 1 10817
+ 10822 262
= 2644 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 10821 10828
imp 10829 89
= 7 10817
imp 10831 89
all 10832
imp 10833 89
+ 10822 5
= 2644 10835
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 10834 10840
imp 10841 89
imp 10842 6088
imp 10830 10843
* 952 2644
s 10845
= 169 10846
imp 10847 89
all 10848
imp 10849 89
* 1 10846
+ 10851 17
= 2823 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10850 10857
imp 10858 89
= 7 10846
imp 10860 89
all 10861
imp 10862 89
+ 10851 5
= 2823 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10863 10869
imp 10870 89
imp 10871 104
imp 10859 10872
all 10873
* 249 2823
s 10875
= 169 10876
imp 10877 89
all 10878
imp 10879 89
* 1 10876
+ 10881 17
= 3735 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10880 10887
imp 10888 89
= 7 10876
imp 10890 89
all 10891
imp 10892 89
+ 10881 5
= 3735 10894
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
imp 10893 10899
imp 10900 89
imp 10901 104
imp 10889 10902
all 10903
all 10904
= 3892 264
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 261 10910
imp 10911 89
= 3892 733
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 732 10917
imp 10918 89
imp 10919 104
imp 10912 10920
all 10921
all 10922
all 10923
spec 746 839 1777
spec 10924 806 10925
spec 10905 262 10926
spec 10874 112 10927
spec 10844 1 10928
mp 10815 10929 1777
mp 10788 10930 1777
subst 10803 112 1 10931 1777
intro 10932
* 6 1477
s 10934
= 169 10935
imp 10936 89
all 10937
imp 10938 89
* 1 10935
+ 10940 17
= 2644 10941
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10939 10946
imp 10947 89
= 1 628
refl 262
law 10950
subst 10949 262 5 10773 10951
subst 10948 5 262 10952 1777
mp 10788 10933 10953
subst 10772 262 5 10773 10954
mp 10064 1777 10955
intro 10956
mp 10679 10757 10957
intro 10958
dne 10959
intro 10960
intro 10961
gen 10962
gen 10963
mp 10437 10677 10964
intro 10965
intro 10966
mp 10456 1777 1777
intro 10968
intro 10969
mp 10458 1777 10970
intro 10971
dne 10972
mp 10456 10967 10973
intro 10974
mp 10452 1777 1777
intro 10976
intro 10977
mp 10458 1777 10978
intro 10979
dne 10980
mp 10452 10975 10981
intro 10982
mp 10459 10983 1777
mp 10676 1777 10984
intro 10985
gen 10986
mp 10461 10665 10987
intro 10988
dne 10989
mp 10440 1777 10990
intro 10991
gen 10992
mp 10412 10429 10993
intro 10994
dne 10995
mp 10410 1777 10996
intro 10997
gen 10998
mp 10300 10399 10999
intro 11000
dne 11001
intro 11002
= 25 168
imp 11004 89
all 11005
imp 11006 89
imp 186 108
imp 11007 11008
spec 124 193 10606
spec 11009 17 11010
spec 102 1 1777
mp 102 11011 11012
mp 554 11013 1777
mp 450 11003 11014
intro 11015
intro 11016
gen 11017
mp 10324 10398 11018
mp 10303 10311 11019
intro 11020
intro 11021
intro 11022
gen 11023
gen 11024
gen 11025
gen 11026
mp 780 10290 11027
intro 11028
+ 586 5
= 11030 262
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
imp 732 11035
imp 11036 89
+ 586 17
= 11038 262
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 261 11043
imp 11044 89
= 781 8797
imp 11046 89
all 11047
imp 11048 89
* 8797 1
+ 11050 112
= 11051 628
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 11049 11056
imp 11057 89
+ 11050 5
= 11059 628
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 8801 11064
imp 11065 89
imp 11066 5147
imp 11058 11067
* 10474 1
+ 11069 17
= 11070 635
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 10478 11075
imp 11076 89
= 7 10474
imp 11078 89
all 11079
imp 11080 89
+ 11069 5
= 11082 635
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 11081 11087
imp 11088 89
imp 11089 104
imp 11077 11090
all 11091
= 703 806
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 702 11097
imp 11098 89
= 360 806
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 358 11104
imp 11105 89
imp 11106 104
imp 11099 11107
all 11108
all 11109
spec 722 127 1777
spec 11110 373 11111
spec 11092 5 11112
spec 11068 1 11113
imp 8810 11066
* 630 1
+ 11116 5
= 11117 635
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 634 11122
imp 11123 89
imp 644 11124
all 11125
= 806 389
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 378 11131
imp 11132 89
= 380 806
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
imp 378 11138
imp 11139 89
imp 11133 11140
all 11141
all 11142
spec 727 127 1777
spec 11143 112 11144
spec 11126 17 11145
spec 11115 5 11146
mp 271 11147 1777
mp 11045 11114 11148
spec 11115 1 11146
mp 740 11150 1777
mp 11037 11149 11151
intro 11152
intro 11153
gen 11154
gen 11155
gen 11156
gen 11157
gen 11158
mp 747 11029 11159
intro 11160
mp 378 1777 1777
intro 11162
intro 11163
mp 395 1777 11164
intro 11165
dne 11166
mp 378 1777 11167
mp 393 1777 1777
intro 11169
intro 11170
mp 395 1777 11171
intro 11172
dne 11173
spec 11040 1 1777
* 257 5
+ 11176 17
= 11177 1
subst 5998 127 389 1777 6000
= 11177 42
= 586 263
spec 66 374 1777
spec 11181 1 11182
refl 380
law 11184
subst 11180 379 388 11183 11185
subst 11178 389 127 11179 11186
mp 381 11175 11187
intro 11188
mp 11042 1777 11189
intro 11190
gen 11191
mp 392 11174 11192
intro 11193
dne 11194
mp 384 11168 11195
intro 11196
intro 11197
gen 11198
gen 11199
gen 11200
gen 11201
mp 728 11161 11202
intro 11203
imp 689 89
all 11205
+ 684 17
= 685 11207
= 4273 3586
imp 11209 5991
+ 1 262
= 11211 13
= 262 5
imp 11212 11213
all 11214
spec 46 112 1777
spec 11215 17 11216
spec 11210 684 11217
+ 6438 127
= 11219 1
* 679 1
+ 11221 112
+ 6438 112
= 11222 11223
imp 450 5147
imp 121 11225
spec 214 5 1777
spec 11226 1 11227
= 781 679
imp 11229 89
all 11230
imp 11231 89
= 678 1145
imp 11233 89
all 11234
imp 11235 89
+ 922 112
= 11237 628
+ 11221 127
= 11239 628
imp 11240 204
imp 11238 11241
imp 11236 11242
= 1374 874
imp 11244 89
all 11245
imp 11246 89
+ 1146 127
= 11248 635
* 1145 1
+ 11250 262
= 11251 635
imp 11252 204
imp 11249 11253
imp 11247 11254
all 11255
= 4823 952
imp 11257 89
all 11258
imp 11259 89
+ 1486 262
= 11261 806
* 874 1
+ 11263 17
= 11264 806
imp 11265 204
imp 11262 11266
imp 11260 11267
all 11268
all 11269
= 678 1176
imp 11271 89
all 11272
imp 11273 89
+ 4382 112
= 11275 839
* 952 1
+ 11277 17
= 11278 839
imp 11279 204
imp 11276 11280
imp 11274 11281
all 11282
all 11283
all 11284
= 685 1477
= 688 1477
imp 11287 204
imp 11286 11288
imp 683 11289
all 11290
all 11291
all 11292
all 11293
spec 697 262 1777
spec 11294 127 11295
spec 11285 17 11296
spec 11270 112 11297
spec 11256 1 11298
spec 11243 5 11299
mp 11232 11300 1777
mp 689 11301 1777
mp 686 11302 1777
mp 108 11228 11303
= 1374 1145
imp 11305 89
all 11306
imp 11307 89
= 11219 628
= 11222 628
imp 11310 450
imp 11309 11311
imp 11308 11312
= 4823 874
imp 11314 89
all 11315
imp 11316 89
+ 1146 262
= 11318 635
+ 11250 127
= 11320 635
imp 11321 204
imp 11319 11322
imp 11317 11323
all 11324
= 6033 952
imp 11326 89
all 11327
imp 11328 89
+ 1486 628
= 11330 806
imp 11331 11266
imp 11329 11332
all 11333
all 11334
spec 11285 112 11296
spec 11335 17 11336
spec 11325 5 11337
spec 11313 1 11338
mp 683 11339 1777
mp 686 11340 1777
mp 689 11341 1777
mp 204 11304 11342
subst 2146 5 1 11343 2177
subst 2181 1 5 11344 2185
refl 11207
law 11346
subst 11224 5 1 11345 11347
= 1 11237
refl 688
law 11350
subst 11349 688 262 1777 11351
subst 5993 688 11207 11348 11352
subst 11220 262 11207 11353 1777
mp 11208 11218 11354
mp 5801 1777 11355
intro 11356
gen 11357
mp 11206 1777 11358
intro 11359
dne 11360
mp 37 1777 11361
intro 11362
gen 11363
mp 706 1777 11364
intro 11365
dne 11366
intro 11367
mp 714 1777 1777
intro 11369
intro 11370
mp 716 1777 11371
intro 11372
dne 11373
mp 714 11368 11374
intro 11375
mp 358 1777 1777
intro 11377
intro 11378
mp 716 1777 11379
intro 11380
dne 11381
mp 358 11376 11382
intro 11383
mp 717 11384 1777
intro 11385
mp 707 1777 1777
intro 11387
intro 11388
mp 709 1777 11389
intro 11390
dne 11391
mp 707 11386 11392
intro 11393
mp 702 1777 1777
intro 11395
intro 11396
mp 709 1777 11397
intro 11398
dne 11399
mp 702 11394 11400
intro 11401
mp 710 11402 1777
intro 11403
intro 11404
gen 11405
gen 11406
gen 11407
gen 11408
mp 723 11204 11409
intro 11410
s 11219
+ 11412 1
= 11413 11219
imp 11414 89
all 11415
imp 11416 89
spec 181 685 1777
+ 11237 1
= 11419 11219
imp 11420 89
all 11421
imp 11422 89
= 11413 11237
imp 11424 89
all 11425
imp 11426 89
+ 6681 262
s 11428
+ 11429 1
* 1145 17
+ 11431 127
= 11430 11432
imp 11433 89
all 11434
imp 11435 89
+ 11432 1
= 11437 5
imp 11438 89
all 11439
imp 11440 89
= 11430 5
imp 11442 89
all 11443
imp 11444 89
imp 11441 11445
imp 11436 11446
+ 7203 628
s 11448
+ 11449 1
= 11450 17
imp 11451 89
all 11452
imp 11453 89
= 11450 5
imp 11455 89
all 11456
imp 11457 89
imp 108 11458
imp 11454 11459
all 11460
s 685
spec 125 11462 1777
spec 11461 688 11463
spec 11447 685 11464
+ 6438 679
+ 11466 1
= 11467 11237
imp 11468 89
all 11469
imp 11470 89
= 11413 11466
imp 11472 89
all 11473
imp 11474 89
+ 6681 1145
= 11430 11476
imp 11477 89
all 11478
imp 11479 89
+ 11476 1
= 11481 5
imp 11482 89
all 11483
imp 11484 89
imp 11485 11445
imp 11480 11486
+ 684 677
spec 11461 11488 11463
spec 11487 688 11489
+ 6438 677
+ 11491 1
= 11492 11466
imp 11493 89
all 11494
imp 11495 89
= 11413 11491
imp 11497 89
all 11498
imp 11499 89
+ 6681 679
= 11430 11501
imp 11502 89
all 11503
imp 11504 89
+ 11501 1
= 11506 5
imp 11507 89
all 11508
imp 11509 89
imp 11510 11445
imp 11505 11511
+ 684 249
spec 11461 11513 11463
spec 11512 11488 11514
= 11462 11513
= 11412 1
imp 11517 11445
spec 110 11462 1777
spec 11518 11513 11519
= 1 11491
addS 684 112
law 11522
refl 11513
law 11524
subst 11521 11513 11462 11523 11525
mp 11516 11520 11526
mp 11500 11515 11527
+ 6438 1
= 11529 6438
imp 11530 89
all 11531
imp 11532 89
+ 6681 1
= 11534 6681
imp 11535 89
all 11536
imp 11537 89
+ 6681 5
= 11506 11539
imp 11540 89
all 11541
imp 11542 89
imp 9000 11543
imp 11538 11544
+ 7203 1
= 11546 7203
imp 11547 89
all 11548
imp 11549 89
+ 7203 17
+ 11551 1
+ 7203 5
= 11552 11553
imp 11554 89
all 11555
imp 11556 89
imp 108 11557
imp 11550 11558
all 11559
+ 7256 1
= 11561 112
imp 11562 89
all 11563
imp 11564 89
+ 7256 17
+ 11566 1
= 11567 135
imp 11568 89
all 11569
imp 11570 89
imp 108 11571
imp 11565 11572
all 11573
all 11574
spec 144 684 1777
spec 11575 684 11576
spec 11560 249 11577
spec 11545 677 11578
spec 92 684 1777
mp 11533 11579 11580
mp 683 11581 1777
mp 11496 11528 11582
mp 11475 11490 11583
+ 922 1
= 11585 11237
imp 11586 89
all 11587
imp 11588 89
= 11467 922
imp 11590 89
all 11591
imp 11592 89
= 11481 11431
imp 11594 89
all 11595
imp 11596 89
+ 11431 1
= 11598 5
imp 11599 89
all 11600
imp 11601 89
imp 11602 11485
imp 11597 11603
+ 7203 874
+ 11605 1
= 11606 17
imp 11607 89
all 11608
imp 11609 89
= 11606 5
imp 11611 89
all 11612
imp 11613 89
imp 108 11614
imp 11610 11615
all 11616
spec 125 11488 1777
spec 11617 687 11618
spec 11604 688 11619
* 679 168
+ 11621 1
= 11622 922
imp 11623 89
all 11624
imp 11625 89
= 11467 11621
imp 11627 89
all 11628
imp 11629 89
* 1145 249
= 11481 11631
imp 11632 89
all 11633
imp 11634 89
+ 11631 1
= 11636 5
imp 11637 89
all 11638
imp 11639 89
imp 11640 11485
imp 11635 11641
* 677 6
spec 11617 11643 11618
spec 11642 687 11644
= 11488 11643
= 11466 1
imp 11647 11485
spec 110 11488 1777
spec 11648 11643 11649
= 1 11621
mulS 677 5
law 11652
refl 11643
law 11654
subst 11651 11643 11488 11653 11655
mp 11646 11650 11656
mp 11630 11645 11657
= 1374 679
imp 11659 89
all 11660
imp 11661 89
= 4823 1145
imp 11663 89
all 11664
imp 11665 89
= 11636 1146
imp 11667 89
all 11668
imp 11669 89
imp 10372 11670
imp 11666 11671
= 6033 874
imp 11673 89
all 11674
imp 11675 89
* 874 17
+ 11677 1
= 11678 1486
imp 11679 89
all 11680
imp 11681 89
imp 108 11682
imp 11676 11683
all 11684
+ 952 1
= 11686 112
imp 11687 89
all 11688
imp 11689 89
* 952 17
+ 11691 1
= 11692 148
imp 11693 89
all 11694
imp 11695 89
imp 108 11696
imp 11690 11697
all 11698
all 11699
spec 157 677 1777
spec 11700 677 11701
spec 11685 6 11702
spec 11672 1 11703
spec 92 677 1777
mp 11662 11704 11705
mp 186 11706 1777
mp 11626 11658 11707
mp 11593 11620 11708
= 688 688
spec 11587 17 1777
mp 11710 11711 11351
intro 11712
mp 11589 11709 11713
mp 11471 11584 11714
mp 11427 11465 11715
= 688 685
= 11237 1
imp 11718 11441
spec 110 688 1777
spec 11719 685 11720
= 1 11219
refl 685
law 11723
subst 11722 685 262 1777 11724
subst 11718 262 685 11725 1777
mp 11717 11721 11726
mp 11423 11716 11727
mp 11417 11418 11728
intro 11729
imp 204 89
spec 675 1 1777
spec 674 5 11732
mp 11731 11733 1777
mp 186 11730 11734
intro 11735
dne 11736
intro 11737
intro 11738
intro 11739
gen 11740
gen 11741
gen 11742
gen 11743
gen 11744
gen 11745
mp 698 11411 11746
intro 11747
imp 2181 89
spec 210 1 1777
spec 209 5 11750
imp 458 450
spec 206 5 1777
spec 11752 1 11753
mp 200 11754 1777
mp 204 11751 11755
imp 5147 121
spec 110 5 1777
spec 11757 1 11758
subst 2181 1 5 1777 2185
mp 104 11759 11760
mp 108 1777 11761
intro 11762
mp 11749 11756 11763
intro 11764
gen 11765
gen 11766
mp 676 11748 11767
intro 11768
+ 5 388
= 11770 127
spec 10601 388 1777
* 5 257
+ 17 11773
= 11774 1
= 25 42
spec 15 5 1777
spec 11776 388 11777
subst 11775 389 127 11179 11778
mp 11771 11772 11779
intro 11780
mp 10603 1777 11781
intro 11782
gen 11783
mp 392 11174 11784
intro 11785
dne 11786
intro 11787
gen 11788
gen 11789
gen 11790
gen 11791
mp 673 11769 11792
intro 11793
= 7 127
imp 11795 89
all 11796
imp 11797 89
* 9323 1
* 8797 17
s 11800
= 11799 11801
imp 11802 89
all 11803
imp 11804 89
imp 11798 11805
all 11806
imp 11807 89
all 11808
imp 204 499
imp 415 11810
all 11811
* 6 628
s 11813
* 11814 1
* 6631 17
s 11816
= 11815 11817
imp 11818 89
all 11819
imp 11820 89
imp 554 11821
all 11822
imp 11823 89
all 11824
imp 11825 89
imp 11812 11826
imp 491 11827
spec 571 17 1777
spec 11828 5 11829
mp 609 11830 1777
mp 616 11831 1777
+ 8802 112
= 5 11833
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 11049 11838
imp 11839 89
imp 815 10064
imp 799 11841
all 11842
all 11843
imp 11844 89
imp 11840 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
s 11176
* 256 262
+ 11852 17
* 11851 11853
+ 262 11854
= 11855 264
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 261 11860
imp 11861 89
* 10474 112
s 11863
* 10473 635
+ 11865 127
* 11864 11866
+ 635 11867
= 11868 637
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 634 11873
imp 11874 89
imp 644 11875
imp 627 11876
all 11877
all 11878
imp 11879 89
imp 11862 11880
imp 11881 89
s 379
* 373 127
+ 11884 5
* 11883 11885
+ 127 11886
spec 11848 11887 1777
= 25 256
imp 11889 89
all 11890
imp 11891 89
imp 121 10748
spec 175 5 1777
spec 11893 373 11894
= 128 256
imp 11896 89
all 11897
imp 11898 89
= 25 127
imp 11900 89
all 11901
imp 11902 89
= 113 262
imp 11904 89
all 11905
imp 11906 89
imp 9845 121
imp 11907 11908
= 128 17
imp 11910 89
all 11911
imp 11912 89
imp 108 751
imp 11913 11914
all 11915
spec 125 5 1777
spec 11916 112 11917
spec 11909 373 11918
mp 11903 11919 1777
+ 8384 1
= 11921 256
imp 11922 89
all 11923
imp 11924 89
= 128 8384
imp 11926 89
all 11927
imp 11928 89
= 9841 8407
imp 11930 89
all 11931
imp 11932 89
+ 8407 1
= 11934 5
imp 11935 89
all 11936
imp 11937 89
imp 11938 9845
imp 11933 11939
= 9853 17
imp 11941 89
all 11942
imp 11943 89
imp 108 9857
imp 11944 11945
all 11946
spec 125 112 1777
spec 11947 3551 11948
spec 11940 373 11949
= 112 3551
imp 6088 9845
spec 110 112 1777
spec 11952 3551 11953
= 1 8384
spec 56 112 1777
refl 3551
law 11957
subst 11955 3551 112 11956 11958
mp 11951 11954 11959
mp 11929 11950 11960
= 128 127
imp 11962 89
all 11963
imp 11964 89
= 233 249
imp 11966 89
all 11967
imp 11968 89
= 233 677
imp 11970 89
all 11971
imp 11972 89
= 11934 684
imp 11974 89
all 11975
imp 11976 89
imp 9845 11977
imp 11973 11978
= 233 679
imp 11980 89
all 11981
imp 11982 89
+ 3549 1
= 11984 922
imp 11985 89
all 11986
imp 11987 89
imp 108 11988
imp 11983 11989
all 11990
= 11984 148
imp 11992 89
all 11993
imp 11994 89
imp 108 11995
imp 609 11996
all 11997
all 11998
spec 157 51 1777
spec 11999 168 12000
spec 11991 112 12001
spec 11979 112 12002
spec 330 17 1777
mp 11969 12003 12004
spec 92 112 1777
mp 11965 12005 12006
mp 11925 11961 12007
mp 11899 11920 12008
mp 11892 11895 12009
mp 261 1777 12010
* 1 11885
+ 12012 127
* 12013 374
+ 12014 5
= 11887 12015
spec 11857 12013 1777
s 586
* 12018 11853
+ 262 12019
* 1 11853
+ 12021 262
* 12022 257
+ 12023 17
= 12020 12024
s 11050
* 8796 628
+ 12027 5
* 12026 12028
+ 628 12029
* 1 12028
+ 12031 628
* 12032 8797
+ 12033 5
= 12030 12034
all 12035
s 11069
* 10473 17
+ 12038 5
* 12037 12039
+ 17 12040
* 1 12039
+ 12042 17
* 12043 10474
+ 12044 5
= 12041 12045
all 12046
all 12047
spec 584 373 1777
spec 12048 127 12049
spec 12036 5 12050
spec 12025 1 12051
mp 12016 12017 12052
intro 12053
mp 11859 12011 12054
intro 12055
mp 11862 1777 12056
= 11116 11867
imp 12058 89
all 12059
imp 12060 89
* 8593 1
= 12062 5
imp 12063 89
all 12064
imp 12065 89
+ 806 5
= 12067 8599
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 8597 12072
imp 12073 89
imp 12066 12074
imp 8606 12075
+ 12027 112
* 11801 12077
= 169 8612
imp 12079 89
all 12080
imp 12081 89
+ 8617 17
= 839 12083
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
imp 12082 12088
imp 12089 89
* 8612 1
= 12091 5
imp 12092 89
all 12093
imp 12094 89
+ 839 5
= 12096 12083
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 12082 12101
imp 12102 89
imp 12095 12103
imp 12090 12104
all 12105
* 6821 1
= 12107 5
imp 12108 89
all 12109
imp 12110 89
+ 1477 5
= 12112 6827
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 6825 12117
imp 12118 89
imp 12111 12119
imp 6834 12120
all 12121
all 12122
= 2644 264
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 261 12128
imp 12129 89
+ 2644 5
= 12131 264
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 261 12136
imp 12137 89
imp 590 12138
imp 12130 12139
all 12140
all 12141
all 12142
spec 604 628 1777
spec 12143 262 12144
spec 12123 5 12145
spec 12106 1 12146
spec 12076 12078 12147
mp 644 12148 1777
= 11116 11864
imp 12150 89
all 12151
imp 12152 89
* 1145 635
s 12154
* 12155 127
s 12156
= 12062 12157
imp 12158 89
all 12159
imp 12160 89
* 12157 5
= 12062 12162
imp 12163 89
all 12164
imp 12165 89
imp 12161 12166
= 12091 17
imp 12168 89
all 12169
imp 12170 89
= 12091 69
imp 12172 89
all 12173
imp 12174 89
imp 12171 12175
all 12176
spec 435 9323 1777
spec 12177 11801 12178
spec 12167 12077 12179
= 7 628
imp 12181 89
all 12182
imp 12183 89
* 6 635
s 12185
* 12186 1
= 12187 12157
imp 12188 89
all 12189
imp 12190 89
imp 12184 12191
spec 12192 5 1777
mp 627 12193 1777
mp 12153 12180 12194
mp 12061 12149 12195
intro 12196
intro 12197
gen 12198
gen 12199
mp 11879 12057 12200
intro 12201
mp 11882 11888 12202
intro 12203
mp 11850 1777 12204
intro 12205
gen 12206
mp 11809 11832 12207
intro 12208
dne 12209
intro 12210
intro 12211
intro 12212
gen 12213
gen 12214
gen 12215
gen 12216
mp 668 11794 12217
intro 12218
mp 261 1777 1777
intro 12220
intro 12221
mp 270 1777 12222
intro 12223
dne 12224
mp 261 1777 12225
mp 268 1777 1777
intro 12227
intro 12228
mp 270 1777 12229
intro 12230
dne 12231
+ 628 17
= 12233 11833
imp 12234 89
all 12235
imp 12236 89
= 11050 17
imp 12238 89
all 12239
+ 635 112
+ 10479 127
= 12241 12242
imp 12243 89
all 12244
imp 12245 89
* 8 8797
+ 12247 112
= 12233 12248
spec 12244 8 1777
* 18 10474
+ 12251 127
= 3586 12252
* 5 8797
+ 12254 112
= 1 635
refl 628
law 12257
subst 12256 628 12255 1777 12258
* 17 10474
+ 12260 127
+ 12261 1
= 12262 12252
* 10474 5
= 1 12264
refl 11050
law 12266
subst 12265 11050 17 1777 12267
subst 4346 17 11050 12268 4459
+ 12261 12264
= 12270 1
* 127 262
* 1 12272
* 1 262
* 5 12272
* 5 262
+ 12276 112
+ 12275 12277
+ 5 12278
+ 12274 12279
+ 12273 12280
+ 1 12281
= 1 12252
= 12252 1
+ 12275 12276
+ 5 12285
+ 12274 12286
+ 12273 12287
+ 1 12288
+ 12289 112
* 262 628
* 5 12291
* 5 628
* 17 12291
* 17 628
+ 12294 12295
+ 17 12296
+ 12293 12297
+ 12292 12298
+ 5 12299
+ 12300 127
= 12301 1
+ 12288 112
+ 1 12303
+ 12299 127
+ 5 12305
= 12306 8
= 12305 1
+ 12287 112
+ 12273 12309
+ 12298 127
+ 12292 12311
+ 12292 1
= 12312 12313
= 12311 1
+ 12286 112
+ 12274 12316
+ 12297 127
+ 12293 12318
+ 12293 1
= 12319 12320
= 12318 1
+ 12285 112
+ 5 12323
+ 12296 127
+ 17 12325
= 12326 25
+ 12296 1
+ 12295 1
+ 12294 12329
= 12328 12330
* 628 635
* 112 12332
+ 12333 5
+ 12334 1
+ 12333 8
= 12335 12336
all 12337
spec 23 12275 1777
spec 12338 12276 12339
spec 12331 112 12340
refl 12324
law 12342
subst 12327 12323 12278 12341 12343
+ 12297 1
+ 17 12328
= 12345 12346
+ 112 8
= 159 12348
all 12349
spec 23 5 1777
spec 12350 12285 12351
spec 12347 112 12352
subst 12322 12324 12279 12344 12353
refl 12317
law 12355
subst 12321 12316 12279 12354 12356
+ 12298 1
+ 12293 12345
= 12358 12359
* 17 635
+ 12361 5
+ 12362 1
+ 12361 8
= 12363 12364
all 12365
spec 23 12274 1777
spec 12366 12286 12367
spec 12360 112 12368
subst 12315 12317 12280 12357 12369
refl 12310
law 12371
subst 12314 12309 12280 12370 12372
+ 12299 1
+ 12292 12358
= 12374 12375
* 17 12332
+ 12377 5
+ 12378 1
+ 12377 8
= 12379 12380
all 12381
spec 23 12273 1777
spec 12382 12287 12383
spec 12376 112 12384
subst 12308 12310 12281 12373 12385
refl 12304
law 12387
subst 12307 12303 12281 12386 12388
+ 12300 1
+ 5 12374
= 12390 12391
spec 22 12288 2397
spec 12392 112 12393
subst 12302 12304 12282 12389 12394
= 12252 4273
= 12251 1
+ 12272 262
+ 51 12398
* 13 12399
+ 12291 628
+ 51 12401
* 9106 12402
= 12403 1
+ 12273 12274
+ 1 12405
+ 12406 12286
+ 12292 12293
+ 5 12408
+ 12409 12297
= 12410 1
+ 12405 12286
+ 1 12412
+ 12408 12297
+ 5 12414
= 12415 8
+ 12408 1
+ 12292 12320
= 12417 12418
spec 12382 12274 12383
spec 12419 12286 12420
refl 12413
law 12422
subst 12416 12412 12288 12421 12423
+ 12409 1
+ 5 12417
= 12425 12426
spec 22 12405 2397
spec 12427 12286 12428
subst 12411 12413 12289 12424 12429
* 1 12399
* 5 12399
+ 12431 12432
* 5 12402
* 17 12402
+ 12434 12435
= 12436 1
+ 12406 12432
+ 12409 12435
= 12439 12425
= 12435 1
* 5 51
* 5 12398
+ 12442 12443
* 17 51
* 17 12401
+ 12445 12446
= 12447 1
+ 5 12443
+ 17 12446
= 12450 25
+ 12291 1
* 17 12452
+ 12294 70
= 12453 12454
* 112 8
+ 148 424
= 12456 12457
all 12458
spec 74 5 1777
spec 12459 12272 12460
spec 12455 262 12461
refl 12449
law 12463
subst 12451 12443 12285 12462 12464
+ 1 12446
= 12447 12466
spec 53 5 1777
refl 12444
law 12469
subst 12467 12442 5 12468 12470
subst 12448 12449 12286 12465 12471
* 17 233
+ 12445 70
= 12473 12474
spec 12459 51 12460
spec 12475 12398 12476
subst 12441 12444 12286 12472 12477
refl 12438
law 12479
subst 12440 12432 12286 12478 12480
+ 1 12435
= 12436 12482
= 12434 1
* 1 12398
+ 52 12485
* 5 12401
+ 12442 12487
= 12488 1
+ 1 12485
+ 5 12487
= 12491 8
* 5 12452
+ 12292 59
= 12493 12494
spec 74 1 1777
spec 73 12272 12496
spec 12495 262 12497
refl 12490
law 12499
subst 12492 12485 12405 12498 12500
+ 1 12487
= 12488 12502
spec 53 1 1777
refl 12486
law 12505
subst 12503 52 1 12504 12506
subst 12489 12490 12406 12501 12507
* 5 233
+ 12442 59
= 12509 12510
spec 73 51 12496
spec 12511 12398 12512
subst 12484 12486 12406 12508 12513
refl 12433
law 12515
subst 12483 12431 12406 12514 12516
subst 12437 12438 12407 12481 12517
* 9106 1
+ 59 70
= 12519 12520
spec 80 1 1777
spec 79 5 12522
spec 12521 12399 12523
subst 12404 12433 12407 12518 12524
subst 12404 12407 12289 12430 12525
* 13 8797
* 9106 10474
= 12528 12519
= 10474 1
+ 12398 51
+ 12401 51
= 12532 1
+ 51 262
+ 12272 12534
+ 12291 233
+ 51 12452
= 12536 12537
+ 12332 8
+ 12332 1
+ 5 12540
= 12539 12541
all 12542
spec 34 12272 1777
spec 12543 51 12544
spec 12538 262 12545
+ 262 51
+ 12272 12547
+ 628 51
+ 12291 12549
= 12550 12452
+ 1 628
= 9853 12552
spec 15 262 1777
spec 12553 51 12554
refl 12548
law 12556
subst 12551 12547 12534 12555 12557
+ 12401 1
+ 12291 9853
= 12559 12560
+ 12332 5
+ 12562 1
= 12563 12539
all 12564
spec 23 12272 1777
spec 12565 262 12566
spec 12561 51 12567
subst 12533 12548 12535 12558 12568
subst 12533 12535 12399 12546 12569
s 12398
= 1 12532
+ 12398 0
s 12573
+ 12401 0
s 12575
= 12576 193
add0 12398
law 12578
refl 12574
law 12580
subst 12577 12573 12398 12579 12581
addS 12398 0
law 12583
subst 12533 12574 12571 12582 12584
refl 12531
law 12586
subst 12572 12531 12571 12585 12587
= 10474 193
= 10473 1
* 4209 262
* 12534 628
= 12592 1
+ 262 12272
spec 12553 12272 12554
+ 8407 12272
* 51 628
+ 12597 12291
+ 1 12291
= 12598 12599
spec 56 262 1777
refl 12596
law 12602
subst 12600 8407 262 12601 12603
* 12534 1
+ 55 4744
= 12605 12606
spec 2333 127 2334
spec 12607 262 12608
subst 12593 12596 12594 12604 12609
subst 12593 12594 12398 12595 12610
* 1 628
= 10473 12612
= 679 1
= 9841 11211
spec 15 127 1777
spec 12615 51 12616
= 1 12547
= 12547 1
+ 262 0
s 12620
= 12621 193
add0 127
law 12623
refl 4309
law 12625
subst 12622 4308 127 12624 12626
addS 127 0
law 12628
subst 12619 4309 677 12627 12629
refl 4270
law 12631
subst 12618 4270 677 12630 12632
subst 12614 4270 4209 12617 12633
refl 8796
law 12635
subst 12613 677 4209 12634 12636
subst 12590 12591 12398 12611 12637
refl 8797
law 12639
subst 12589 8796 12398 12638 12640
subst 12530 12571 12531 12588 12641
subst 12530 12531 12399 12570 12642
refl 12527
law 12644
subst 12529 8797 12399 12643 12645
= 12251 10479
spec 11776 1 11777
refl 12247
law 12649
subst 12647 8 13 12648 12650
subst 12397 12527 12400 12646 12651
subst 12397 12400 12289 12526 12652
refl 12248
law 12654
subst 12396 12247 12289 12653 12655
subst 12284 12290 12282 12395 12656
subst 12283 12248 12282 12657 12655
+ 12279 12406
+ 12295 127
+ 12294 12660
+ 17 12661
+ 12662 12409
= 12663 1
+ 12274 12278
+ 12273 12665
+ 1 12666
+ 5 12667
+ 12293 12661
+ 12292 12669
+ 5 12670
+ 17 12671
= 12672 1
+ 5 12666
+ 1 12674
+ 17 12670
+ 5 12676
= 12677 8
= 12676 1
+ 5 12665
+ 12273 12680
+ 17 12669
+ 12292 12682
= 12683 12313
+ 17 12320
+ 12293 25
= 12685 12686
= 12348 4709
all 12688
spec 34 5 1777
spec 12689 12274 12690
spec 12687 12278 12691
refl 12681
law 12693
subst 12684 12680 12280 12692 12694
+ 17 12313
+ 12292 25
= 12696 12697
spec 12689 12273 12690
spec 12698 12665 12699
subst 12679 12681 12281 12695 12700
refl 12675
law 12702
subst 12678 12674 12281 12701 12703
spec 12689 1 12690
spec 32 12666 12705
subst 12673 12675 12282 12704 12706
+ 12278 12406
+ 5 12708
+ 12661 12409
+ 17 12710
= 12711 25
= 12710 1
+ 12274 12277
+ 12273 12714
+ 1 12715
+ 12275 12716
+ 12293 12660
+ 12292 12718
+ 5 12719
+ 12294 12720
= 12721 1
+ 12275 12715
+ 1 12723
+ 12294 12719
+ 5 12725
= 12726 8
= 12725 1
+ 12275 12714
+ 12273 12729
+ 12294 12718
+ 12292 12731
= 12732 12313
+ 12294 12320
+ 12294 1
+ 12293 12735
= 12734 12736
+ 12333 1
+ 5 12738
= 12336 12739
all 12740
spec 34 12275 1777
spec 12741 12274 12742
spec 12737 12277 12743
refl 12730
law 12745
subst 12733 12729 12665 12744 12746
+ 12294 12313
+ 12292 12735
= 12748 12749
spec 12741 12273 12742
spec 12750 12714 12751
subst 12728 12730 12666 12747 12752
refl 12724
law 12754
subst 12727 12723 12666 12753 12755
+ 12294 8
+ 5 12735
= 12757 12758
spec 12741 1 12742
spec 12759 12715 12760
subst 12722 12724 12667 12756 12761
+ 12277 12406
+ 12275 12763
+ 12660 12409
+ 12294 12765
= 12766 12735
= 12765 1
+ 12274 112
+ 12273 12769
+ 1 12770
+ 12276 12771
+ 12293 127
+ 12292 12773
+ 5 12774
+ 12295 12775
= 12776 1
+ 12276 12770
+ 1 12778
+ 12295 12774
+ 5 12780
= 12781 8
= 12780 1
+ 12276 12769
+ 12273 12784
+ 12295 12773
+ 12292 12786
= 12787 12313
+ 12295 12320
+ 12293 12329
= 12789 12790
* 112 635
+ 12792 8
+ 12792 1
+ 5 12794
= 12793 12795
all 12796
spec 34 12276 1777
spec 12797 12274 12798
spec 12791 112 12799
refl 12785
law 12801
subst 12788 12784 12714 12800 12802
+ 12295 12313
+ 12292 12329
= 12804 12805
spec 12797 12273 12798
spec 12806 12769 12807
subst 12783 12785 12715 12803 12808
refl 12779
law 12810
subst 12782 12778 12715 12809 12811
+ 12295 8
+ 5 12329
= 12813 12814
spec 12797 1 12798
spec 12815 12770 12816
subst 12777 12779 12716 12812 12817
+ 112 12406
+ 12276 12819
+ 127 12409
+ 12295 12821
= 12822 12329
= 12821 1
+ 112 12405
+ 1 12825
+ 127 12408
+ 5 12827
= 12828 8
= 12827 1
+ 112 12274
+ 12273 12831
+ 127 12293
+ 12292 12833
= 12834 12313
spec 4274 12274 4275
refl 12832
law 12837
subst 12835 12831 12769 12836 12838
+ 127 12313
+ 12292 128
= 12840 12841
+ 262 8
+ 5 9841
= 12843 12844
all 12845
spec 34 112 1777
spec 12846 12273 12847
spec 12842 12274 12848
subst 12830 12832 12770 12839 12849
refl 12826
law 12851
subst 12829 12825 12770 12850 12852
spec 12846 1 12847
spec 3527 12405 12854
subst 12824 12826 12771 12853 12855
refl 12820
law 12857
subst 12823 12819 12771 12856 12858
+ 12660 1
+ 12295 128
= 12860 12861
+ 12792 5
+ 12863 1
= 12864 12793
all 12865
spec 23 12276 1777
spec 12866 112 12867
spec 12862 12406 12868
subst 12768 12820 12772 12859 12869
subst 12768 12772 12716 12818 12870
refl 12764
law 12872
subst 12767 12763 12716 12871 12873
+ 12661 1
+ 12294 12860
= 12875 12876
spec 12338 12277 12339
spec 12877 12406 12878
subst 12713 12764 12717 12874 12879
subst 12713 12717 12667 12762 12880
refl 12709
law 12882
subst 12712 12708 12667 12881 12883
+ 12662 1
+ 17 12875
= 12885 12886
spec 12350 12278 12351
spec 12887 12406 12888
subst 12664 12709 12668 12884 12889
subst 12664 12668 12282 12707 12890
+ 12279 11050
+ 12662 12264
= 12893 12885
= 12264 1
* 12399 1
* 12402 5
= 12897 1
* 12398 1
+ 55 12899
* 12401 5
+ 218 12901
= 12902 1
+ 1 12899
+ 5 12901
= 12905 8
= 12901 1
* 12272 1
+ 12908 4744
* 12291 5
* 628 5
+ 12910 12911
= 12912 1
+ 12273 4744
+ 12292 12911
= 12915 12313
* 628 1
= 12917 12612
spec 66 262 1777
spec 12918 1 12919
refl 12914
law 12921
subst 12916 4744 12274 12920 12922
+ 1 12911
= 12912 12924
= 12910 1
* 127 12274
* 262 12293
= 12928 1
* 4230 262
* 12276 1
* 5 4744
= 12931 12932
spec 86 1 1777
spec 85 127 12934
spec 12933 262 12935
* 4229 262
* 4743 628
= 12938 12612
= 4744 12274
spec 66 127 1777
spec 12940 1 12941
refl 12937
law 12943
subst 12939 4229 4230 12942 12944
= 1 12938
* 4743 1
* 262 59
= 12947 12948
* 12911 1
* 628 59
= 12950 12951
all 12952
spec 86 127 1777
spec 12953 1 12954
spec 12949 262 12955
subst 12946 12937 12927 12956 12944
subst 12929 12937 12930 12945 12957
subst 12929 12930 12273 12936 12958
* 127 4744
* 262 12911
= 12961 4744
refl 12960
law 12963
subst 12962 4744 12274 12920 12964
* 12291 1
* 262 12917
= 12966 12967
spec 12953 262 12954
spec 12968 1 12969
subst 12926 12960 12927 12965 12970
subst 12926 12927 12273 12959 12971
refl 12909
law 12973
subst 12925 12908 12273 12972 12974
subst 12913 12914 12405 12923 12975
* 12401 1
+ 12966 12917
= 12977 12978
* 12562 1
* 12332 1
+ 12981 59
= 12980 12982
all 12983
spec 80 12272 1777
spec 12984 262 12985
spec 12979 1 12986
subst 12907 12909 12405 12976 12987
refl 12904
law 12989
subst 12906 12899 12405 12988 12990
+ 1 12901
= 12902 12992
refl 12900
law 12994
subst 12993 55 1 2299 12995
subst 12903 12904 12406 12991 12996
* 12402 1
+ 55 12977
= 12998 12999
spec 2333 12398 2334
spec 13000 1 13001
subst 12898 12900 12406 12997 13002
= 12264 64
subst 13004 8797 12399 12643 12267
subst 12895 12896 12406 13003 13005
refl 12892
law 13007
subst 12894 11050 12406 13006 13008
+ 1 12264
= 12270 13010
= 12261 1
= 12261 4273
= 12260 1
= 12260 70
refl 12254
law 13016
subst 13015 8797 12399 12643 13017
subst 13014 12432 12286 12478 13018
refl 12255
law 13020
subst 13013 12254 12286 13019 13021
subst 13012 12316 12279 12354 13022
+ 12255 11050
refl 13024
law 13025
subst 13011 12255 12279 13023 13026
subst 12271 12892 12659 13009 13027
subst 12271 12659 12282 12891 13028
subst 12271 12282 12248 12658 13029
subst 12263 11050 17 12269 13030
subst 12253 12255 628 12259 13031
mp 12249 12250 13032
intro 13033
mp 12246 1777 13034
intro 13035
gen 13036
mp 12240 1777 13037
intro 13038
dne 13039
mp 12237 1777 13040
intro 13041
gen 13042
mp 267 12232 13043
intro 13044
dne 13045
mp 595 12226 13046
intro 13047
intro 13048
intro 13049
gen 13050
gen 13051
gen 13052
gen 13053
gen 13054
mp 605 12219 13055
intro 13056
+ 4223 17
* 782 13058
+ 112 13059
= 13060 1
* 5 112
* 1 13062
* 1 4201
* 112 112
* 17 13065
* 1 13066
+ 5 4202
+ 13067 13068
+ 13064 13069
+ 13063 13070
+ 64 13071
* 5 13058
+ 13073 112
* 13074 677
+ 13075 17
= 1 13076
= 13076 1
+ 13067 4202
+ 13064 13079
+ 13063 13080
+ 64 13081
+ 13082 5
* 5 17
* 17 127
* 5 13085
* 5 4476
* 127 127
* 112 13088
* 5 13089
+ 13090 4477
+ 13087 13091
+ 13086 13092
+ 13084 13093
+ 13094 17
= 13095 1
+ 13081 5
+ 64 13097
+ 13093 17
+ 13084 13099
+ 13084 1
= 13100 13101
= 13099 1
+ 13080 5
+ 13063 13104
+ 13092 17
+ 13086 13106
+ 13086 1
= 13107 13108
= 13106 1
+ 13079 5
+ 13064 13111
+ 13091 17
+ 13087 13113
+ 13087 1
= 13114 13115
= 13113 1
+ 4202 5
+ 13067 13118
+ 4477 17
+ 13090 13120
+ 13090 1
= 13121 13122
= 13120 1
+ 5 4201
+ 17 13125
+ 112 25
+ 17 113
= 13127 13128
spec 3528 5 3529
spec 13129 4201 13130
+ 4201 5
+ 17 13132
+ 4476 17
+ 112 13134
= 13135 113
spec 4629 5 4630
refl 13133
law 13138
subst 13136 13132 13125 13137 13139
spec 4637 5 4638
subst 13124 13133 13126 13140 13141
subst 13124 13126 13068 13131 13142
refl 13119
law 13144
subst 13123 13118 13068 13143 13145
+ 13091 1
+ 13090 4635
= 13147 13148
* 262 262
* 127 13150
* 17 13151
+ 13152 5
+ 13153 1
+ 13152 8
= 13154 13155
all 13156
spec 23 13067 1777
spec 13157 4202 13158
spec 13149 5 13159
subst 13117 13119 13069 13146 13160
refl 13112
law 13162
subst 13116 13111 13069 13161 13163
+ 13092 1
+ 13087 13147
= 13165 13166
* 17 12272
+ 13168 5
+ 13169 1
+ 13168 8
= 13170 13171
all 13172
spec 23 13064 1777
spec 13173 13079 13174
spec 13167 5 13175
subst 13110 13112 13070 13164 13176
refl 13105
law 13178
subst 13109 13104 13070 13177 13179
+ 13093 1
+ 13086 13165
= 13181 13182
* 112 262
* 17 13184
+ 13185 5
+ 13186 1
+ 13185 8
= 13187 13188
all 13189
spec 23 13063 1777
spec 13190 13080 13191
spec 13183 5 13192
subst 13103 13105 13071 13180 13193
refl 13098
law 13195
subst 13102 13097 13071 13194 13196
+ 13094 1
+ 13084 13181
= 13198 13199
+ 13132 1
+ 4201 8
= 13201 13202
all 13203
spec 23 64 1777
spec 13204 13081 13205
spec 13200 5 13206
subst 13096 13098 13072 13197 13207
= 13076 42
= 13075 1
+ 13064 17
+ 64 13211
* 13212 3511
+ 13087 112
+ 13084 13214
* 13215 4209
= 13216 1
+ 64 13063
+ 13218 13080
+ 13084 13086
+ 13220 1
+ 13084 13108
= 13221 13222
spec 13204 13063 13205
spec 13223 13080 13224
* 64 3511
* 13211 3511
+ 13226 13227
* 13084 4209
* 13214 4209
+ 13229 13230
= 13231 1
+ 13218 13227
+ 13220 13230
= 13234 13221
= 13230 1
+ 13064 13067
+ 13237 4202
+ 13087 13090
+ 13239 1
+ 13087 13122
= 13240 13241
spec 13173 13067 13174
spec 13242 4202 13243
* 13064 3511
* 17 3511
+ 13245 13246
* 13087 4209
* 112 4209
+ 13248 13249
= 13250 1
+ 13237 13246
+ 13239 13249
= 13253 13240
= 13249 1
+ 12445 4201
* 112 51
+ 13257 4476
= 13258 4628
spec 53 17 1777
refl 13256
law 13261
subst 13259 12445 17 13260 13262
* 112 233
+ 13257 424
= 13264 13265
all 4741
spec 74 17 1777
spec 13267 51 13268
spec 13266 112 13269
subst 13255 13256 4202 13263 13270
refl 13252
law 13272
subst 13254 13246 4202 13271 13273
+ 1 13249
= 13250 13275
= 13248 1
* 13064 51
* 13064 112
+ 13278 13279
* 13087 51
* 13087 127
+ 13281 13282
= 13283 1
+ 13064 13279
+ 13087 13282
= 13286 13115
= 13282 1
* 4201 112
* 1 13289
* 4476 127
* 5 13291
= 13292 59
* 4476 1
* 112 4229
= 13294 13295
* 4553 1
* 127 59
= 13297 13298
all 13299
spec 86 17 1777
spec 13300 112 13301
spec 13296 112 13302
refl 13290
law 13304
subst 13293 13289 13066 13303 13305
* 13087 1
* 5 13294
= 13307 13308
spec 85 4201 12934
spec 13309 112 13310
subst 13288 13290 13067 13306 13311
refl 13285
law 13313
subst 13287 13279 13067 13312 13314
+ 1 13282
= 13283 13316
spec 53 13064 1777
refl 13280
law 13319
subst 13317 13278 13064 13318 13320
subst 13284 13285 13237 13315 13321
* 13087 233
+ 13281 13307
= 13323 13324
* 13168 8
* 13168 5
* 13168 1
+ 13327 13328
= 13326 13329
all 13330
spec 74 13064 1777
spec 13331 51 13332
spec 13325 112 13333
subst 13277 13280 13237 13322 13334
refl 13247
law 13336
subst 13276 13245 13237 13335 13337
subst 13251 13252 13238 13274 13338
* 13214 1
+ 13307 424
= 13340 13341
* 13169 1
+ 13328 59
= 13343 13344
all 13345
spec 80 13064 1777
spec 13346 17 13347
spec 13342 3511 13348
subst 13236 13247 13238 13339 13349
subst 13236 13238 13080 13244 13350
refl 13233
law 13352
subst 13235 13227 13080 13351 13353
+ 1 13230
= 13231 13355
= 13229 1
* 64 51
* 64 112
+ 13358 13359
* 13084 51
* 13084 127
+ 13361 13362
= 13363 1
+ 64 13359
+ 13084 13362
= 13366 13101
* 13084 1
* 5 70
= 13368 13369
spec 85 5 12934
spec 13370 112 13371
refl 13365
law 13373
subst 13367 13359 13063 13372 13374
+ 1 13362
= 13363 13376
spec 53 64 1777
refl 13360
law 13379
subst 13377 13358 64 13378 13380
subst 13364 13365 13218 13375 13381
* 13084 233
+ 13361 13368
= 13383 13384
* 4201 8
* 4201 5
* 4201 1
+ 13387 13388
= 13386 13389
all 13390
spec 74 64 1777
spec 13391 51 13392
spec 13385 112 13393
subst 13357 13360 13218 13382 13394
refl 13228
law 13396
subst 13356 13226 13218 13395 13397
subst 13232 13233 13219 13354 13398
* 13215 1
+ 13368 13340
= 13400 13401
* 13132 1
+ 13388 59
= 13403 13404
all 13405
spec 80 64 1777
spec 13406 13211 13407
spec 13402 3511 13408
subst 13217 13228 13219 13399 13409
subst 13217 13219 13082 13225 13410
* 13212 249
* 13215 677
= 13413 13400
refl 13412
law 13415
subst 13414 249 3511 4322 13416
* 1 677
= 13075 13418
= 13074 1
+ 64 13064
+ 13421 17
+ 13084 13087
+ 13423 1
+ 13084 13115
= 13424 13425
spec 13204 13064 13205
spec 13426 17 13427
= 13074 3586
= 13073 1
* 1 13125
* 5 25
+ 13084 59
= 13432 13433
spec 73 5 12496
spec 13434 4201 13435
= 13073 59
= 13058 1
= 13058 42
refl 574
law 13440
subst 13439 480 4201 4233 13441
subst 13438 13132 13125 13137 13442
refl 577
law 13444
subst 13437 574 13125 13443 13445
subst 13430 13431 13421 13436 13446
refl 578
law 13448
subst 13429 577 13421 13447 13449
subst 13420 13422 13212 13428 13450
refl 579
law 13452
subst 13419 578 13212 13451 13453
subst 13210 13412 13213 13417 13454
subst 13210 13213 13082 13411 13455
refl 580
law 13457
subst 13209 579 13082 13456 13458
subst 13078 13083 13072 13208 13459
subst 13077 580 13072 13460 13458
+ 13067 13125
+ 13064 13462
+ 13063 13463
+ 64 13464
+ 17 13465
+ 17 4476
+ 13090 13467
+ 13087 13468
+ 13086 13469
+ 13084 13470
+ 112 13471
= 13472 1
+ 17 13464
+ 64 13474
+ 112 13470
+ 13084 13476
= 13477 13101
= 13476 1
+ 17 13463
+ 13063 13480
+ 112 13469
+ 13086 13482
= 13483 13108
= 13482 1
+ 17 13462
+ 13064 13486
+ 112 13468
+ 13087 13488
= 13489 13115
= 13488 1
+ 13067 13126
+ 112 13467
+ 13090 13493
= 13494 13122
refl 13492
law 13496
subst 13495 13126 13068 13131 13497
+ 112 13122
+ 13090 113
= 13499 13500
spec 3528 13067 3529
spec 13501 13125 13502
subst 13491 13492 13069 13498 13503
refl 13487
law 13505
subst 13490 13486 13069 13504 13506
+ 112 13115
+ 13087 113
= 13508 13509
spec 3528 13064 3529
spec 13510 13462 13511
subst 13485 13487 13070 13507 13512
refl 13481
law 13514
subst 13484 13480 13070 13513 13515
+ 112 13108
+ 13086 113
= 13517 13518
spec 3528 13063 3529
spec 13519 13463 13520
subst 13479 13481 13071 13516 13521
refl 13475
law 13523
subst 13478 13474 13071 13522 13524
+ 112 13101
+ 13084 113
= 13526 13527
spec 3528 64 3529
spec 13528 13464 13529
subst 13473 13475 13072 13525 13530
= 13060 113
= 13059 1
* 4471 13125
* 4475 13467
= 13535 1
+ 13063 13237
+ 64 13537
+ 13125 13538
+ 13086 13239
+ 13084 13540
+ 13467 13541
= 13542 1
+ 13067 4201
+ 13064 13544
+ 13063 13545
+ 64 13546
+ 5 13547
+ 13090 4476
+ 13087 13549
+ 13086 13550
+ 13084 13551
+ 17 13552
= 13553 1
+ 5 13546
+ 64 13555
+ 17 13551
+ 13084 13557
= 13558 13101
= 13557 1
+ 5 13545
+ 13063 13561
+ 17 13550
+ 13086 13563
= 13564 13108
= 13563 1
+ 5 13544
+ 13064 13567
+ 17 13549
+ 13087 13569
= 13570 13115
+ 17 13122
+ 13090 25
= 13572 13573
spec 12689 13067 12690
spec 13574 4201 13575
refl 13568
law 13577
subst 13571 13567 13462 13576 13578
+ 17 13115
+ 13087 25
= 13580 13581
spec 12689 13064 12690
spec 13582 13544 13583
subst 13566 13568 13463 13579 13584
refl 13562
law 13586
subst 13565 13561 13463 13585 13587
+ 17 13108
+ 13086 25
= 13589 13590
spec 12689 13063 12690
spec 13591 13545 13592
subst 13560 13562 13464 13588 13593
refl 13556
law 13595
subst 13559 13555 13464 13594 13596
+ 17 13101
+ 13084 25
= 13598 13599
spec 12689 64 12690
spec 13600 13546 13601
subst 13554 13556 13465 13597 13602
+ 4201 13538
+ 5 13604
+ 4476 13541
+ 17 13606
= 13607 25
= 13606 1
+ 4201 13537
+ 64 13610
+ 4476 13540
+ 13084 13612
= 13613 13101
= 13612 1
+ 4201 13237
+ 13063 13616
+ 4476 13239
+ 13086 13618
= 13619 13108
= 13618 1
+ 4201 13067
+ 13064 13622
+ 4476 13090
+ 13087 13624
= 13625 13115
spec 4629 13067 4630
refl 13623
law 13628
subst 13626 13622 13544 13627 13629
+ 4476 13115
+ 13087 4627
= 13631 13632
+ 12272 8
+ 12272 1
+ 5 13635
= 13634 13636
all 13637
spec 34 4201 1777
spec 13638 13064 13639
spec 13633 13067 13640
subst 13621 13623 13545 13630 13641
refl 13617
law 13643
subst 13620 13616 13545 13642 13644
+ 4476 13108
+ 13086 4627
= 13646 13647
spec 13638 13063 13639
spec 13648 13237 13649
subst 13615 13617 13546 13645 13650
refl 13611
law 13652
subst 13614 13610 13546 13651 13653
+ 4476 13101
+ 13084 4627
= 13655 13656
spec 13638 64 13639
spec 13657 13537 13658
subst 13609 13611 13547 13654 13659
refl 13605
law 13661
subst 13608 13604 13547 13660 13662
+ 13467 1
+ 17 4627
= 13664 13665
spec 12350 4201 12351
spec 13666 13538 13667
subst 13543 13605 13548 13663 13668
subst 13543 13548 13465 13603 13669
* 51 13125
* 4470 13125
+ 13671 13672
* 51 13467
* 4474 13467
+ 13674 13675
= 13676 1
+ 13125 13672
+ 13467 13675
= 13679 13664
= 13675 1
+ 13063 13067
+ 13421 13682
+ 13086 13090
+ 13423 13684
= 13685 1
+ 13064 13682
+ 64 13687
+ 13087 13684
+ 13084 13689
= 13690 13101
+ 13087 13108
+ 13086 13115
= 13692 13693
+ 13168 1
+ 5 13695
= 13171 13696
all 13697
spec 34 13064 1777
spec 13698 13063 13699
spec 13694 13067 13700
refl 13688
law 13702
subst 13691 13687 13537 13701 13703
spec 13426 13682 13427
subst 13686 13688 13538 13704 13705
* 3718 13125
+ 13431 13707
* 5 13467
* 4473 13467
+ 13709 13710
= 13711 1
+ 13421 13707
+ 13423 13710
= 13714 13424
= 13710 1
* 3718 5
* 3718 4201
+ 13717 13718
* 4473 17
* 4473 4476
+ 13720 13721
= 13722 1
+ 13063 13718
+ 13086 13721
= 13725 13108
= 13721 1
* 112 4201
* 1 13728
* 127 4476
* 5 13730
= 13731 59
= 13730 1
* 480 112
* 4223 127
= 13735 4230
refl 13734
law 13737
subst 13736 480 4201 4233 13738
= 1 13735
* 4223 1
* 127 424
= 13741 13742
all 12949
spec 86 112 1777
spec 13744 17 13745
spec 13743 112 13746
subst 13740 13734 13728 13747 13738
subst 13733 13734 13289 13739 13748
subst 13733 13289 13066 13303 13749
refl 13729
law 13751
subst 13732 13728 13066 13750 13752
* 4473 1
* 5 4229
= 13754 13755
spec 85 112 12934
spec 13756 4201 13757
subst 13727 13729 13067 13753 13758
refl 13724
law 13760
subst 13726 13718 13067 13759 13761
+ 1 13721
= 13722 13763
= 13720 1
* 1 148
* 5 146
= 13767 59
spec 4231 5 4232
refl 13766
law 13770
subst 13768 148 13062 13769 13771
spec 13756 5 13757
subst 13765 13766 13063 13772 13773
refl 13719
law 13775
subst 13764 13717 13063 13774 13776
subst 13723 13724 13682 13762 13777
* 4473 25
+ 13720 13754
= 13779 13780
* 4604 8
* 4604 5
* 4604 1
+ 13783 13784
= 13782 13785
all 13786
spec 74 3718 1777
spec 13787 5 13788
spec 13781 4201 13789
subst 13716 13719 13682 13778 13790
refl 13713
law 13792
subst 13715 13707 13682 13791 13793
+ 1 13710
= 13711 13795
refl 13708
law 13797
subst 13796 13431 13421 13436 13798
subst 13712 13713 13683 13794 13799
* 4474 1
+ 59 13754
= 13801 13802
spec 79 3718 12522
spec 13803 13125 13804
subst 13681 13708 13683 13800 13805
subst 13681 13683 13538 13706 13806
refl 13678
law 13808
subst 13680 13672 13538 13807 13809
+ 1 13675
= 13676 13811
= 13674 1
* 51 4201
+ 218 13814
* 51 4476
+ 3549 13816
= 13817 1
+ 5 13814
+ 17 13816
= 13820 25
spec 56 4201 1777
refl 13819
law 13823
subst 13821 13814 4201 13822 13824
+ 1 13816
= 13817 13826
spec 56 5 1777
refl 13815
law 13829
subst 13827 218 5 13828 13830
subst 13818 13819 13125 13825 13831
* 51 25
+ 3549 55
= 13833 13834
spec 2313 5 2314
spec 13835 4201 13836
subst 13813 13815 13125 13832 13837
refl 13673
law 13839
subst 13812 13671 13125 13838 13840
subst 13677 13678 13539 13810 13841
* 4475 1
+ 55 13801
= 13843 13844
spec 2333 4470 2334
spec 13845 13125 13846
subst 13536 13673 13539 13842 13847
subst 13536 13539 13465 13670 13848
* 4471 574
* 4475 13058
= 13851 13843
refl 13850
law 13853
subst 13852 574 13125 13443 13854
* 1 13058
= 13059 13856
refl 575
law 13858
subst 13857 573 4471 4578 13859
subst 13533 13850 13534 13855 13860
subst 13533 13534 13465 13849 13861
refl 576
law 13863
subst 13532 575 13465 13862 13864
subst 13061 13466 13072 13531 13865
subst 13061 13072 580 13461 13866
gen 13867
gen 13868
gen 13869
gen 13870
mp 585 13057 13871
intro 13872
imp 554 11805
all 13874
imp 13875 89
all 13876
imp 13877 89
imp 204 13878
all 13879
spec 13879 1 1777
spec 92 1 1777
mp 92 13881 13882
intro 13883
imp 358 11805
all 13885
imp 13886 89
all 13887
imp 13888 89
imp 510 13889
imp 13879 13890
all 13891
= 7 0
imp 13893 89
all 13894
imp 13895 89
imp 13896 563
all 13897
imp 13898 89
all 13899
imp 13900 89
imp 97 13901
ind 13879
* 6 112
s 13904
* 13905 1
* 374 0
s 13907
= 13906 13908
imp 13909 89
all 13910
imp 13911 89
imp 13896 13912
all 13913
spec 13899 0 1777
spec 181 1 1777
imp 97 186
imp 10332 13917
= 781 17
imp 13919 89
all 13920
imp 13921 89
imp 108 10372
imp 13922 13923
all 13924
spec 125 193 1777
spec 13925 0 13926
spec 13918 1 13927
mp 13896 13928 1777
spec 97 1 1777
mp 97 13929 13930
mp 180 13916 13931
intro 13932
dne 13933
intro 13934
gen 13935
mp 13914 13915 13936
intro 13937
intro 13938
mp 13902 13903 13939
spec 11009 5 11010
mp 102 13941 11012
mp 510 13942 1777
mp 204 1777 13943
= 7 677
imp 13945 89
all 13946
imp 13947 89
* 10474 17
s 13949
= 11815 13950
imp 13951 89
all 13952
imp 13953 89
imp 13948 13954
all 13955
imp 13956 89
all 13957
imp 13958 89
* 515 5
= 13960 12026
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
= 113 112
imp 13967 89
all 13968
imp 13969 89
* 630 5
= 13971 12037
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
imp 11798 13978
imp 11965 13979
imp 10472 13980
imp 10465 13981
imp 10002 10522
imp 415 13983
all 13984
* 801 5
s 12062
= 13986 13987
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 510 13994
imp 10603 13995
imp 13985 13996
imp 10518 13997
all 13998
= 233 635
imp 14000 89
all 14001
imp 14002 89
= 59 806
imp 14004 89
all 14005
imp 14006 89
imp 495 14007
imp 415 14008
all 14009
* 834 5
* 8101 1
s 14012
= 14011 14013
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 510 14020
imp 506 14021
imp 14010 14022
imp 14003 14023
all 14024
all 14025
spec 531 112 1777
spec 14026 17 14027
spec 13999 17 14028
spec 13982 5 14029
mp 491 14030 1777
mp 502 14031 1777
spec 92 17 1777
mp 13970 14032 14033
mp 856 14034 1777
= 7 679
imp 14036 89
all 14037
imp 14038 89
* 12155 17
s 14040
= 12187 14041
imp 14042 89
all 14043
imp 14044 89
imp 14039 14045
all 14046
imp 14047 89
all 14048
imp 14049 89
= 7 1145
imp 14051 89
all 14052
imp 14053 89
* 10759 1
* 10790 17
s 14056
= 14055 14057
imp 14058 89
all 14059
imp 14060 89
imp 14054 14061
all 14062
imp 14063 89
all 14064
imp 14065 89
* 127 14041
+ 14067 17
* 12155 14068
s 14069
= 12187 14070
imp 14071 89
all 14072
imp 14073 89
imp 14039 14074
all 14075
* 17 12026
+ 14077 1
spec 14064 14078 1777
* 834 1
= 14080 5
imp 14081 89
all 14082
imp 14083 89
s 12264
* 11864 14085
* 112 14085
+ 14087 5
* 10474 14088
s 14089
= 1 14070
* 12155 1
s 14092
* 127 14093
+ 14094 1
* 12155 14095
s 14096
* 12157 14093
= 14097 14098
* 10790 1
s 14100
* 5 14101
+ 14102 1
* 10790 14103
s 14104
* 10790 5
s 14106
* 14107 14101
= 14105 14108
all 14109
spec 542 10474 1777
spec 14110 112 14111
spec 14099 5 14112
refl 14090
law 14114
subst 14091 14090 14086 14113 14115
imp 6005 89
* 12157 14041
= 12187 14118
imp 14119 89
all 14120
imp 14121 89
* 10790 262
s 14123
= 14080 14124
imp 14125 89
all 14126
imp 14127 89
* 14124 5
= 14080 14129
imp 14130 89
all 14131
imp 14132 89
imp 14128 14133
= 12107 17
imp 14135 89
all 14136
imp 14137 89
= 12107 69
imp 14139 89
all 14140
imp 14141 89
imp 14138 14142
all 14143
* 193 628
s 14145
spec 435 14146 1777
spec 14144 11864 14147
spec 14134 14085 14148
= 7 262
imp 14150 89
all 14151
imp 14152 89
= 14055 14124
imp 14154 89
all 14155
imp 14156 89
imp 12184 14157
spec 14158 1 1777
spec 209 127 11750
spec 438 1 1777
spec 437 127 14161
mp 14039 14162 1777
mp 9849 14160 14163
mp 14117 14164 1777
mp 14153 14159 14165
mp 12191 14149 14166
mp 14122 1777 14167
intro 14168
* 10790 112
s 14170
* 14124 14171
= 14055 14172
imp 14173 89
all 14174
imp 14175 89
subst 2181 1 127 1777 2185
* 1145 806
s 14178
* 14179 1
= 14180 5
imp 14181 89
all 14182
imp 14183 89
* 14085 11864
= 1 14118
* 12157 1
* 1 12157
= 14187 14188
spec 66 11864 1777
spec 14189 14085 14190
refl 14086
law 14192
subst 14186 14086 14185 14191 14193
* 8052 1
= 14195 14041
imp 14196 89
all 14197
imp 14198 89
= 14180 14171
imp 14200 89
all 14201
imp 14202 89
* 14171 5
= 14180 14204
imp 14205 89
all 14206
imp 14207 89
imp 14203 14208
* 874 839
s 14210
* 14211 1
= 14212 17
imp 14213 89
all 14214
imp 14215 89
= 14212 69
imp 14217 89
all 14218
imp 14219 89
imp 14216 14220
all 14221
spec 435 8000 1777
spec 14222 14085 14223
spec 14209 11864 14224
* 8000 17
= 14226 14085
spec 14197 17 1777
mp 14227 14228 1777
intro 14229
mp 14199 14225 14230
subst 14184 14185 14086 14194 14231
subst 14176 127 1 14177 14232
mp 14122 1777 14233
intro 14234
mp 14117 14169 14235
intro 14236
dne 14237
subst 14084 14086 14090 14116 14238
intro 14239
gen 14240
mp 14076 14079 14241
intro 14242
mp 14066 1777 14243
intro 14244
gen 14245
mp 13963 1777 14246
intro 14247
dne 14248
mp 14050 1777 14249
intro 14250
gen 14251
mp 13966 14035 14252
intro 14253
dne 14254
mp 13959 1777 14255
intro 14256
gen 14257
mp 13877 13944 14258
intro 14259
dne 14260
intro 14261
intro 14262
gen 14263
mp 13892 13940 14264
mp 13880 13884 14265
intro 14266
intro 14267
gen 14268
gen 14269
mp 572 13873 14270
intro 14271
s 148
* 17 14273
+ 14274 5
* 112 14275
s 14276
= 14277 1
* 17 17
* 5 14279
* 1 14280
* 1 17
+ 14282 13084
+ 14281 14283
+ 51 14284
s 480
* 14286 14273
= 1 14287
= 14287 1
+ 51 13084
+ 51 14282
* 14290 14291
+ 51 13062
* 4619 14293
= 14294 1
+ 14281 13084
+ 14291 14296
* 5 13066
+ 14298 4201
+ 14293 14299
= 14300 1
+ 14282 14296
+ 51 14302
+ 13062 14299
+ 51 14304
= 14305 233
+ 14298 1
+ 13062 14307
+ 13062 1
+ 14298 14309
= 14308 14310
+ 13085 8
+ 13085 1
+ 5 14313
= 14312 14314
all 14315
spec 34 14282 1777
spec 14316 14281 14317
spec 14311 13084 14318
refl 14303
law 14320
subst 14306 14302 14284 14319 14321
+ 14293 1
+ 51 14309
= 14323 14324
spec 2279 14282 2280
spec 14325 14296 14326
subst 14301 14303 14285 14322 14327
* 51 14291
* 13084 14291
+ 14329 14330
* 51 14293
* 4201 14293
+ 14332 14333
= 14334 1
+ 14291 14330
+ 14293 14333
= 14337 14323
= 14333 1
+ 13084 14281
+ 4201 1
+ 1 4201
= 14341 14342
spec 15 13084 1777
spec 14343 14281 14344
* 13084 14282
+ 13361 14346
* 4201 51
* 4201 13062
+ 14348 14349
= 14350 1
+ 13084 14346
+ 4201 14349
= 14353 14341
= 14349 1
* 1 14279
* 5 14356
* 5 13065
* 17 14358
= 14359 1
* 64 14279
spec 13370 14279 13371
* 59 14279
* 69 13065
* 1 13065
= 14364 14365
= 70 14282
spec 66 5 1777
spec 14367 1 14368
refl 14363
law 14370
subst 14366 59 64 14369 14371
= 1 14364
* 148 1
* 112 59
= 14374 14375
all 14376
spec 86 5 1777
spec 14377 1 14378
spec 84 14279 14379
subst 14373 14363 14357 14380 14371
subst 14360 14363 14361 14372 14381
subst 14360 14361 14281 14362 14382
* 17 14282
* 5 14384
* 112 13062
* 17 14386
= 14387 70
= 14386 1
* 14282 17
* 13062 1
* 5 424
= 14391 14392
spec 85 17 12934
spec 14393 17 14394
* 70 17
* 148 112
= 14397 3718
= 424 3718
spec 66 17 1777
spec 14399 1 14400
refl 14396
law 14402
subst 14398 70 14282 14401 14403
= 1 14397
spec 13300 1 13301
spec 14376 17 14406
subst 14405 14396 14384 14407 14403
subst 14389 14396 14390 14404 14408
subst 14389 14390 14356 14395 14409
refl 14385
law 14411
subst 14388 14384 14356 14410 14412
* 17 424
= 13388 14414
spec 14377 17 14378
spec 14415 14282 14416
subst 14355 14385 14357 14413 14417
subst 14355 14357 14281 14383 14418
refl 14352
law 14420
subst 14354 14346 14281 14419 14421
+ 1 14349
= 14350 14423
spec 53 13084 1777
refl 14347
law 14426
subst 14424 13361 13084 14425 14427
subst 14351 14352 14340 14422 14428
* 4201 233
+ 14348 13388
= 14430 14431
* 4476 8
* 4476 5
+ 14434 13294
= 14433 14435
all 14436
spec 74 13084 1777
spec 14437 51 14438
spec 14432 14282 14439
subst 14339 14347 14340 14429 14440
subst 14339 14340 14296 14345 14441
refl 14336
law 14443
subst 14338 14330 14296 14442 14444
+ 1 14333
= 14334 14446
= 14332 1
* 51 14282
+ 2179 14449
* 51 13062
+ 2179 14451
= 14452 1
+ 51 14449
+ 51 14451
= 14455 233
spec 56 14282 1777
refl 14454
law 14458
subst 14456 14449 14282 14457 14459
+ 1 14451
= 14452 14461
refl 14450
law 14463
subst 14462 2179 51 2187 14464
subst 14453 14454 14291 14460 14465
spec 2309 14282 2315
subst 14448 14450 14291 14466 14467
refl 14331
law 14469
subst 14447 14329 14291 14468 14470
subst 14335 14336 14297 14445 14471
* 4619 1
+ 55 13388
= 14473 14474
spec 2333 13084 2334
spec 14475 14291 14476
subst 14295 14331 14297 14472 14477
subst 14295 14297 14285 14328 14478
* 14290 533
* 4619 14273
= 14481 14473
= 14273 1
+ 14282 51
+ 1 13062
= 14309 14485
spec 15 14282 1777
spec 14486 51 14487
s 14282
+ 13062 51
= 1 14490
= 14490 1
+ 14282 0
s 14493
+ 13062 0
s 14495
= 14496 193
add0 14282
law 14498
refl 14494
law 14500
subst 14497 14493 14282 14499 14501
addS 14282 0
law 14503
subst 14492 14494 14489 14502 14504
refl 14484
law 14506
subst 14491 14484 14489 14505 14507
= 14273 193
refl 533
law 14510
subst 14509 70 14282 14401 14511
subst 14483 14489 14484 14508 14512
subst 14483 14484 14291 14488 14513
refl 14480
law 14515
subst 14482 533 14291 14514 14516
* 1 14273
= 14287 14518
= 14286 1
+ 13084 51
spec 14343 51 14344
s 13084
= 1 4622
= 4622 1
+ 13084 0
s 14526
+ 4201 0
s 14528
= 14529 193
add0 13084
law 14531
refl 14527
law 14533
subst 14530 14526 13084 14532 14534
addS 13084 0
law 14536
subst 14525 14527 14523 14535 14537
refl 14521
law 14539
subst 14524 14521 14523 14538 14540
= 14286 193
spec 14399 5 14400
refl 538
law 14544
subst 14542 69 13084 14543 14545
subst 14520 14523 14521 14541 14546
subst 14520 14521 14290 14522 14547
refl 539
law 14549
subst 14519 538 14290 14548 14550
subst 14289 14480 14292 14517 14551
subst 14289 14292 14285 14479 14552
subst 14288 539 14285 14553 14550
+ 14284 51
+ 13062 4201
+ 14298 14556
+ 14557 51
= 14558 1
+ 51 14283
+ 14281 14560
+ 14298 233
+ 51 14307
= 14562 14563
* 17 13089
+ 14565 8
+ 14565 1
+ 5 14567
= 14566 14568
all 14569
spec 34 14281 1777
spec 14570 51 14571
spec 14564 14283 14572
+ 14283 51
+ 14281 14574
+ 14556 51
+ 14298 14576
= 14577 14307
= 14576 1
+ 14282 14290
+ 13062 233
= 14581 14324
spec 14316 51 14317
spec 14582 13084 14583
+ 14282 14521
+ 13062 4622
= 14586 14309
refl 14585
law 14588
subst 14587 14521 14290 14522 14589
+ 14556 1
+ 13062 14341
= 14591 14592
+ 13085 5
+ 14594 1
= 14595 14312
all 14596
spec 23 14282 1777
spec 14597 13084 14598
spec 14593 51 14599
subst 14579 14585 14580 14590 14600
subst 14579 14580 14560 14584 14601
refl 14575
law 14603
subst 14578 14574 14560 14602 14604
+ 14557 1
+ 14298 14591
= 14606 14607
+ 14565 5
+ 14609 1
= 14610 14566
all 14611
spec 23 14281 1777
spec 14612 14283 14613
spec 14608 51 14614
subst 14559 14575 14561 14605 14615
subst 14559 14561 14285 14573 14616
s 14284
= 1 14558
+ 14284 0
s 14620
+ 14557 0
s 14622
= 14623 193
add0 14284
law 14625
refl 14621
law 14627
subst 14624 14620 14284 14626 14628
addS 14284 0
law 14630
subst 14559 14621 14618 14629 14631
refl 14555
law 14633
subst 14619 14555 14618 14632 14634
= 14277 193
= 14276 1
* 1 13084
+ 14638 5
+ 1 14639
* 17 14640
* 5 4201
+ 14642 17
+ 5 14643
* 112 14644
= 14645 1
* 17 14639
+ 70 14647
* 112 14643
+ 148 14649
= 14650 1
+ 14282 14647
+ 13062 14649
= 14653 14309
= 14649 1
* 17 14638
+ 14656 69
* 112 14642
+ 14658 480
= 14659 1
+ 14281 69
+ 14298 480
= 14662 14307
refl 14661
law 14664
subst 14663 69 13084 14543 14665
+ 1 480
= 14659 14667
= 14658 1
* 17 13084
* 1 14670
* 5 13728
= 14672 59
= 13728 1
* 13084 17
spec 14415 17 14416
* 69 17
= 13734 3718
refl 14677
law 14679
subst 14678 69 13084 14543 14680
= 1 13734
* 480 1
* 112 70
= 14683 14684
spec 13300 5 13301
spec 14685 17 14686
subst 14682 14677 14670 14687 14680
subst 14674 14677 14675 14681 14688
subst 14674 14675 14280 14676 14689
refl 14671
law 14691
subst 14673 14670 14280 14690 14692
* 14282 13084
spec 14393 13084 14394
* 70 13084
* 148 4201
= 14697 13064
refl 14696
law 14699
subst 14698 70 14282 14401 14700
= 1 14697
spec 14376 13084 14406
subst 14702 14696 14656 14703 14700
subst 14669 14696 14694 14701 14704
subst 14669 14694 14671 14695 14705
subst 14669 14671 14281 14693 14706
refl 14657
law 14708
subst 14668 14656 14281 14707 14709
subst 14660 14661 14296 14666 14710
+ 14642 1
* 112 14712
+ 14658 424
= 14713 14714
spec 13267 14638 13268
spec 14715 5 14716
subst 14655 14657 14296 14711 14717
refl 14652
law 14719
subst 14654 14647 14296 14718 14720
+ 1 14649
= 14650 14722
refl 14648
law 14724
subst 14723 70 14282 14401 14725
subst 14651 14652 14302 14721 14726
spec 13267 1 13268
spec 12458 14639 14728
subst 14646 14648 14302 14727 14729
subst 14646 14302 14284 14319 14730
= 14276 424
= 14275 1
+ 14639 1
+ 14643 5
= 14735 1
+ 14638 13
+ 14642 8
+ 5 14712
= 14738 14739
* 17 4476
+ 14741 8
+ 14741 1
+ 5 14743
= 14742 14744
all 14745
spec 34 14638 1777
spec 14746 1 14747
spec 14740 5 14748
+ 14638 8
+ 14642 18
= 14751 14712
refl 14750
law 14753
subst 14752 8 13 12648 14754
+ 14643 1
+ 14642 25
= 14756 14757
+ 14741 5
+ 14759 1
= 14760 14742
all 14761
spec 23 14638 1777
spec 14762 5 14763
spec 14758 1 14764
subst 14736 14750 14737 14755 14765
subst 14736 14737 14640 14749 14766
= 14275 13
= 14274 1
* 5 14291
* 17 14293
= 14771 1
+ 5 14638
spec 11776 14638 11777
* 5 14282
+ 12442 14775
* 17 13062
+ 12445 14777
= 14778 1
+ 5 14775
+ 17 14777
= 14781 25
= 14777 1
* 64 17
spec 13370 17 13371
* 59 17
* 69 112
= 14787 3718
refl 14786
law 14789
subst 14788 59 64 14369 14790
= 1 14787
spec 84 17 14379
subst 14792 14786 14775 14793 14790
subst 14783 14786 14784 14791 14794
subst 14783 14784 14638 14785 14795
refl 14780
law 14797
subst 14782 14775 14638 14796 14798
+ 1 14777
= 14778 14800
refl 14776
law 14802
subst 14801 12442 5 12468 14803
subst 14779 14780 14773 14799 14804
spec 12475 14282 12476
subst 14772 14776 14773 14805 14806
subst 14772 14773 14639 14774 14807
= 14274 70
refl 534
law 14810
subst 14809 533 14291 14514 14811
subst 14769 14770 14639 14808 14812
refl 535
law 14814
subst 14768 534 14639 14813 14815
subst 14733 14734 14640 14767 14816
refl 536
law 14818
subst 14732 535 14640 14817 14819
subst 14637 14641 14284 14731 14820
refl 537
law 14822
subst 14636 536 14284 14821 14823
subst 14278 14618 14555 14635 14824
subst 14278 14555 14285 14617 14825
subst 14278 14285 539 14554 14826
gen 14827
gen 14828
gen 14829
mp 543 14272 14830
intro 14831
* 6631 5
* 8000 1
s 14834
= 14833 14835
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
= 58 262
imp 14843 89
all 14844
spec 10471 193 1777
spec 330 1 1777
mp 330 14846 14847
= 113 127
imp 14849 89
all 14850
imp 14851 89
imp 751 186
imp 10294 14853
spec 13925 17 13926
spec 14854 112 14855
+ 193 5
= 14857 17
spec 552 5 1777
+ 6 17
= 14860 1
+ 51 13
+ 168 5
= 1 14863
= 14863 1
+ 3509 5
= 14866 1
+ 51 18
= 14868 233
refl 2269
law 14870
subst 14869 8 13 12648 14871
+ 3509 1
+ 51 25
= 14873 14874
spec 2279 5 2280
spec 14875 1 14876
subst 14867 2269 14862 14872 14877
= 14863 13
spec 11776 51 11777
= 1 3585
= 3585 1
= 3594 193
add0 5
law 14884
refl 2352
law 14886
subst 14883 2351 5 14885 14887
addS 5 0
law 14889
subst 14882 2352 6 14888 14890
refl 2346
law 14892
subst 14881 2346 6 14891 14893
subst 4186 2346 2257 14880 14894
refl 7
law 14896
subst 14879 6 2257 14895 14897
subst 14865 2277 14862 14878 14898
subst 14864 7 14862 14899 14897
+ 233 5
spec 2278 5 2281
= 14860 42
refl 14857
law 14904
subst 14903 193 233 2365 14905
subst 14861 14901 14862 14902 14906
subst 14861 14862 7 14900 14907
subst 14861 7 17 1777 14908
mp 14858 14859 14909
intro 14910
mp 554 14856 14911
mp 14852 14912 1777
mp 11798 14848 14913
* 6714 5
s 14195
= 14915 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
* 6631 1
* 6630 6630
* 6630 14925
s 14926
= 14924 14927
imp 14928 89
all 14929
= 233 6630
imp 14931 89
all 14932
imp 14933 89
spec 478 511 1777
= 233 684
imp 14936 89
all 14937
imp 14938 89
imp 415 14939
imp 11973 14940
spec 422 168 1777
spec 14941 262 14942
mp 11969 14943 12004
mp 10518 14944 1777
mp 14934 14935 14945
* 6770 5
s 14180
= 14947 14948
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
* 677 17
* 677 6713
* 14956 14957
+ 14958 5
* 6714 14959
= 14960 14916
imp 14961 89
all 14962
imp 14963 89
* 249 5
* 249 6630
* 14965 14966
+ 14967 1
spec 14953 14968 1777
* 6631 14968
* 8000 14967
s 14971
= 14970 14972
spec 14962 14967 1777
= 14960 1
* 6631 14967
+ 14976 14924
* 6714 14958
+ 14978 14915
= 14979 1
+ 14976 14927
* 6713 6713
* 6713 14982
s 14983
+ 14978 14984
= 14985 1
* 629 14967
s 14987
+ 14976 14988
* 8592 14958
s 14990
+ 14978 14991
= 14992 1
+ 6631 629
* 14994 14967
s 14995
+ 6714 8592
* 14997 14958
s 14998
* 1 14958
s 15000
= 14999 15001
= 1 8052
= 8052 1
+ 249 168
* 15005 628
s 15006
+ 677 249
* 15008 635
s 15009
= 15010 1
+ 6630 629
s 15012
= 1 14997
+ 6714 1
+ 6713 1
s 15016
= 15015 15017
spec 11 6630 1777
spec 15018 629 15019
refl 14994
law 15021
subst 15014 14994 15013 15020 15022
= 15010 193
* 15008 1
+ 687 359
= 15025 15026
+ 679 5
* 15028 1
+ 11221 59
= 15029 15030
all 15031
spec 80 249 1777
spec 15032 168 15033
spec 15027 628 15034
refl 15007
law 15036
subst 15024 15006 15012 15035 15037
subst 15011 15013 14994 15023 15038
* 1 635
s 15040
= 8052 15041
+ 249 17
s 15043
= 1 15008
addS 249 17
law 15046
refl 15005
law 15048
subst 15045 15005 15044 15047 15049
= 679 193
+ 677 112
= 1 15052
refl 15043
law 15054
subst 15053 15043 127 1777 15055
refl 677
law 15057
subst 15051 127 15043 15056 15058
subst 12614 15044 15005 15050 15059
refl 8000
law 15061
subst 15042 677 15005 15060 15062
subst 15004 15007 14994 15039 15063
subst 15003 8000 14994 15064 15062
refl 14996
law 15066
subst 15002 14994 8000 15065 15067
+ 14976 14987
s 15069
+ 14978 14990
s 15071
= 15072 193
= 1 14998
* 14997 1
* 6714 1
* 8592 1
+ 15076 15077
= 15075 15078
+ 6770 5
* 15080 1
* 6770 1
+ 15082 59
= 15081 15083
all 15084
spec 80 6631 1777
spec 15085 629 15086
spec 15079 14967 15087
refl 14995
law 15089
subst 15074 14995 15069 15088 15090
refl 15070
law 15092
subst 15073 15069 14995 15091 15093
addS 14976 14987
law 15095
subst 14993 15070 14996 15094 15096
subst 14993 14996 14972 15068 15097
+ 14978 193
= 14985 15099
= 1 14990
= 14990 1
* 168 14965
* 628 14966
* 15103 15104
* 635 14957
* 1 15106
= 15107 14983
* 249 14956
= 1 15109
= 15109 1
* 249 2110
* 677 4193
= 15113 687
refl 15112
law 15115
subst 15114 2110 628 1777 15116
+ 14642 13062
+ 13084 15118
+ 5 15119
= 1 15113
= 15113 1
+ 5 13084
* 3511 15123
* 4209 4202
= 15125 1
+ 15123 15118
+ 4202 1
+ 17 14341
= 15128 15129
spec 12350 13084 12351
spec 15130 15118 15131
* 51 15123
* 112 15123
+ 15133 15134
* 51 4202
* 127 4202
+ 15136 15137
= 15138 1
+ 15123 15134
+ 4202 15137
= 15141 15128
= 15137 1
+ 13062 14642
+ 1 13085
= 14313 15145
spec 15 13062 1777
spec 15146 14642 15147
* 112 13084
+ 148 15149
* 127 4201
+ 146 15151
= 15152 1
+ 13062 15149
+ 13085 15151
= 15155 14313
= 15151 1
* 5 480
* 17 4223
= 15159 70
refl 15158
law 15161
subst 15160 480 4201 4233 15162
* 13062 17
* 13085 1
* 17 4229
= 15165 15166
spec 14377 112 14378
spec 15167 17 15168
* 148 17
* 146 112
= 15171 3718
refl 15170
law 15173
subst 15172 148 13062 13769 15174
= 1 15171
* 146 1
* 127 70
= 15177 15178
spec 13744 5 13745
spec 15179 17 15180
subst 15176 15170 15149 15181 15174
subst 15157 15170 15164 15175 15182
subst 15157 15164 15158 15169 15183
subst 15157 15158 14642 15163 15184
refl 15154
law 15186
subst 15156 15149 14642 15185 15187
+ 1 15151
= 15152 15189
refl 15150
law 15191
subst 15190 148 13062 13769 15192
subst 15153 15154 15144 15188 15193
* 127 25
+ 146 4229
= 15195 15196
spec 4747 5 4748
spec 15197 13084 15198
subst 15143 15150 15144 15194 15199
subst 15143 15144 15118 15148 15200
refl 15140
law 15202
subst 15142 15134 15118 15201 15203
+ 1 15137
= 15138 15205
= 15136 1
* 51 13084
+ 218 15208
+ 3549 13814
= 15210 1
+ 5 15208
+ 17 13814
= 15213 25
spec 56 13084 1777
refl 15212
law 15216
subst 15214 15208 13084 15215 15217
+ 1 13814
= 15210 15219
refl 15209
law 15221
subst 15220 218 5 13828 15222
subst 15211 15212 15123 15218 15223
spec 13835 13084 13836
subst 15207 15209 15123 15224 15225
refl 15135
law 15227
subst 15206 15133 15123 15226 15228
subst 15139 15140 15127 15204 15229
spec 4245 15123 4246
subst 15126 15135 15127 15230 15231
subst 15126 15127 15120 15132 15232
* 3511 2110
* 4209 4193
= 15235 4243
= 4193 1
* 3509 5
= 4213 1
+ 218 69
= 4222 1
+ 5 69
= 4226 25
refl 15242
law 15244
subst 15243 69 13084 14543 15245
= 4222 14667
refl 15240
law 15248
subst 15247 218 5 13828 15249
subst 15241 15242 15123 15246 15250
= 4549 4552
spec 2333 17 2334
spec 15252 5 15253
subst 15239 15240 15123 15251 15254
= 4193 14282
refl 2110
law 15257
subst 15256 168 3509 3609 15258
subst 15237 15238 15123 15255 15259
refl 15234
law 15261
subst 15236 2110 15123 15260 15262
* 1 4193
= 15113 15264
subst 15265 249 3511 4322 15116
subst 15122 15234 15124 15263 15266
subst 15122 15124 15120 15233 15267
subst 15121 15112 15120 15268 15116
+ 5 13062
* 3509 15270
+ 17 13085
* 3511 15272
= 15273 1
+ 13084 14642
+ 15270 15275
+ 4201 14741
+ 15272 15277
= 15278 1
+ 13062 15275
+ 5 15280
+ 13085 15277
+ 17 15282
= 15283 25
= 15282 1
+ 13084 15144
+ 13085 14741
+ 4201 15287
= 15288 14341
refl 15286
law 15290
subst 15289 15144 15118 15148 15291
+ 13085 14341
+ 4201 14313
= 15293 15294
+ 13184 8
+ 13184 1
+ 5 15297
= 15296 15298
all 15299
spec 34 13062 1777
spec 15300 13084 15301
spec 15295 14642 15302
subst 15285 15286 15119 15292 15303
refl 15281
law 15305
subst 15284 15280 15119 15304 15306
+ 15272 1
+ 17 14313
= 15308 15309
spec 12350 13062 12351
spec 15310 15275 15311
subst 15279 15281 15120 15307 15312
* 51 15270
* 17 15270
+ 15314 15315
* 51 15272
* 112 15272
+ 15317 15318
= 15319 1
+ 15270 15315
+ 15272 15318
= 15322 15308
= 15318 1
+ 69 14777
* 112 13085
+ 480 15326
= 15327 1
+ 13084 14777
+ 4201 15326
= 15330 14341
= 15326 1
* 13084 112
spec 14415 112 14416
* 480 127
= 15335 4230
refl 14787
law 15337
subst 15336 69 13084 14543 15338
= 1 15335
spec 14685 112 14686
subst 15340 14787 14777 15341 15338
subst 15332 14787 15333 15339 15342
subst 15332 15333 14642 15334 15343
refl 15329
law 15345
subst 15331 14777 14642 15344 15346
+ 1 15326
= 15327 15348
refl 15325
law 15350
subst 15349 69 13084 14543 15351
subst 15328 15329 15275 15347 15352
* 112 25
+ 480 424
= 15354 15355
spec 13267 5 13268
spec 15356 13062 15357
subst 15324 15325 15275 15353 15358
refl 15321
law 15360
subst 15323 15315 15275 15359 15361
+ 1 15318
= 15319 15363
= 15317 1
+ 218 14451
* 51 13085
+ 3549 15367
= 15368 1
+ 5 14451
+ 17 15367
= 15371 25
spec 56 13062 1777
refl 15370
law 15374
subst 15372 14451 13062 15373 15375
+ 1 15367
= 15368 15377
refl 15366
law 15379
subst 15378 218 5 13828 15380
subst 15369 15370 15270 15376 15381
spec 13835 13062 13836
subst 15365 15366 15270 15382 15383
refl 15316
law 15385
subst 15364 15314 15270 15384 15386
subst 15320 15321 15276 15362 15387
spec 15252 15270 15253
subst 15274 15316 15276 15388 15389
subst 15274 15276 15120 15313 15390
* 3509 14965
* 3511 14956
= 15393 4549
= 14956 1
* 3511 5
* 4209 17
= 15397 1
+ 218 148
+ 3549 146
= 15400 1
+ 5 148
+ 17 146
= 15403 25
refl 15402
law 15405
subst 15404 148 13062 13769 15406
+ 1 146
= 15400 15408
refl 15399
law 15410
subst 15409 218 5 13828 15411
subst 15401 15402 15270 15407 15412
spec 4245 5 4246
subst 15398 15399 15270 15413 15414
= 14956 14282
refl 14965
law 15417
subst 15416 249 3511 4322 15418
subst 15395 15396 15270 15415 15419
refl 15392
law 15421
subst 15394 14965 15270 15420 15422
* 1 14956
= 15109 15424
refl 15103
law 15426
subst 15425 168 3509 3609 15427
subst 15111 15392 15271 15423 15428
subst 15111 15271 15120 15391 15429
subst 15111 15120 15112 15269 15430
subst 15111 15112 6630 15117 15431
subst 15110 15103 6630 15432 15427
* 6713 1
= 15434 14983
= 1 15106
= 15106 1
* 628 249
* 15438 6630
* 635 677
* 15440 6713
* 1 6713
= 15441 15442
* 635 1
= 15444 15040
spec 66 628 1777
spec 15445 249 15446
refl 15439
law 15448
subst 15443 15438 6630 15447 15449
= 1 15441
* 15440 1
* 635 687
= 15452 15453
* 806 5
* 15455 1
* 806 59
= 15456 15457
all 15458
spec 86 628 1777
spec 15459 249 15460
spec 15454 6630 15461
subst 15451 15439 15104 15462 15449
subst 15437 15439 14925 15450 15463
refl 15104
law 15465
subst 15436 15104 14925 15464 15466
refl 14926
law 15468
subst 15435 14925 15104 15467 15469
subst 15108 6630 15103 15433 15470
* 14956 1
* 8592 15472
* 15109 15444
= 15473 15474
* 8611 59
* 806 1
* 684 15477
= 15476 15478
all 15479
* 6438 59
* 922 70
= 15481 15482
all 15483
all 15484
spec 486 168 1777
spec 15485 628 15486
spec 15480 14965 15487
spec 15475 14966 15488
subst 15102 15105 14926 15471 15489
refl 14987
law 15491
subst 15101 14987 14926 15490 15492
refl 14981
law 15494
subst 15100 14926 14987 15493 15495
subst 14986 14989 14972 15098 15496
+ 14978 1
= 14979 15498
refl 14977
law 15500
subst 15499 14924 14927 1777 15501
subst 14980 14981 14972 15497 15502
+ 14958 1
* 6714 15504
+ 14978 15076
= 15505 15506
* 6770 8
+ 14947 15082
= 15508 15509
all 15510
spec 74 6631 1777
spec 15511 14967 15512
spec 15507 1 15513
subst 14975 14977 14972 15503 15514
mp 14973 14974 15515
intro 15516
mp 14964 14969 15517
intro 15518
mp 14955 1777 15519
intro 15520
gen 15521
mp 14930 14946 15522
intro 15523
dne 15524
mp 14923 1777 15525
intro 15526
gen 15527
mp 14845 14914 15528
intro 15529
dne 15530
mp 14842 1777 15531
intro 15532
gen 15533
mp 509 1777 15534
intro 15535
dne 15536
intro 15537
intro 15538
intro 15539
intro 15540
gen 15541
gen 15542
gen 15543
gen 15544
mp 532 14832 15545
intro 15546
* 4223 69
= 15548 1
* 112 83
* 112 69
* 127 15551
= 15552 1
* 112 13369
* 146 148
= 1 15555
spec 15179 70 15180
refl 482
law 15558
subst 15556 482 15554 15557 15559
= 15552 4229
= 15551 1
* 17 148
= 1 15563
= 15563 1
= 15563 70
refl 13369
law 15567
subst 15566 70 14282 14401 15568
subst 15565 14775 14638 14796 15569
subst 15564 13369 14638 15570 15568
* 17 64
= 15149 1
* 1 69
= 15158 59
refl 15574
law 15576
subst 15575 69 13084 14543 15577
* 14282 5
spec 14393 5 14394
* 70 5
= 15170 14282
refl 15581
law 15583
subst 15582 70 14282 14401 15584
= 1 15170
spec 14376 5 14406
subst 15586 15581 15572 15587 15584
subst 15573 15581 15579 15585 15588
subst 15573 15579 15574 15580 15589
subst 15573 15574 14638 15578 15590
= 15551 424
refl 83
law 15593
subst 15592 59 64 14369 15594
subst 15562 15572 14638 15591 15595
subst 15562 14638 13369 15571 15596
refl 15550
law 15598
subst 15561 83 13369 15597 15599
subst 15553 15554 482 15560 15600
spec 13743 59 13746
subst 15549 15550 482 15601 15602
gen 15603
gen 15604
gen 15605
gen 15606
mp 487 15547 15607
intro 15608
spec 469 1 1777
mp 415 15610 1777
* 168 1
* 17 14279
s 15613
= 15612 15614
imp 15615 89
all 15616
imp 15617 89
s 59
* 6 15619
= 15620 473
spec 15616 15619 1777
s 64
* 193 15623
* 1 1
* 1 15625
s 15626
= 15624 15627
subst 2146 5 193 1777 2177
* 6 5
s 15630
* 9088 15631
= 15632 1
+ 15625 15626
+ 15625 15634
+ 15625 15635
+ 1 15636
+ 1 15637
+ 1 15638
+ 51 15639
+ 51 15640
* 193 193
* 193 15642
s 15643
* 6 6
* 6 15645
s 15646
= 1 15647
= 15647 1
+ 15640 51
+ 471 472
+ 471 15651
+ 471 15652
+ 5 15653
+ 5 15654
+ 5 15655
+ 51 15656
+ 15657 51
= 15658 1
+ 15639 51
+ 51 15660
+ 15656 51
+ 51 15662
= 15663 233
= 15662 1
+ 51 15638
+ 1 15666
spec 2270 15638 2272
+ 15638 51
+ 1 15669
+ 15655 51
+ 5 15671
= 15672 8
= 15671 1
+ 51 15637
+ 1 15675
spec 2270 15637 2272
+ 15637 51
+ 1 15678
+ 15654 51
+ 5 15680
= 15681 8
= 15680 1
+ 51 15636
+ 1 15684
spec 2270 15636 2272
+ 15636 51
+ 1 15687
+ 15653 51
+ 5 15689
= 15690 8
= 15689 1
+ 51 15635
+ 15625 15693
+ 471 233
+ 471 1
+ 51 15696
= 15695 15697
+ 14279 8
+ 14279 1
+ 5 15700
= 15699 15701
all 15702
spec 34 15625 1777
spec 15703 51 15704
spec 15698 15635 15705
+ 15635 51
+ 15625 15707
+ 15652 51
+ 471 15709
= 15710 15696
= 15709 1
+ 51 15634
+ 15625 15713
spec 15698 15634 15705
+ 15634 51
+ 15625 15716
+ 15651 51
+ 471 15718
= 15719 15696
= 15718 1
+ 51 15626
+ 15625 15722
spec 15698 15626 15705
+ 15626 51
+ 15625 15725
+ 472 51
+ 471 15727
= 15728 15696
+ 472 1
+ 1 472
= 15730 15731
spec 15 15626 1777
spec 15732 51 15733
refl 15726
law 15735
subst 15729 15725 15722 15734 15736
+ 15651 1
+ 471 15730
= 15738 15739
+ 14279 5
+ 15741 1
= 15742 15699
all 15743
spec 23 15625 1777
spec 15744 15626 15745
spec 15740 51 15746
subst 15721 15726 15723 15737 15747
subst 15721 15723 15713 15724 15748
refl 15717
law 15750
subst 15720 15716 15713 15749 15751
+ 15652 1
+ 471 15738
= 15753 15754
spec 15744 15634 15745
spec 15755 51 15756
subst 15712 15717 15714 15752 15757
subst 15712 15714 15693 15715 15758
refl 15708
law 15760
subst 15711 15707 15693 15759 15761
+ 15653 1
+ 471 15753
= 15763 15764
spec 15744 15635 15745
spec 15765 51 15766
subst 15692 15708 15694 15762 15767
subst 15692 15694 15684 15706 15768
refl 15688
law 15770
subst 15691 15687 15684 15769 15771
+ 15654 1
+ 5 15763
= 15773 15774
spec 22 15636 2397
spec 15775 51 15776
subst 15683 15688 15685 15772 15777
subst 15683 15685 15675 15686 15778
refl 15679
law 15780
subst 15682 15678 15675 15779 15781
+ 15655 1
+ 5 15773
= 15783 15784
spec 22 15637 2397
spec 15785 51 15786
subst 15674 15679 15676 15782 15787
subst 15674 15676 15666 15677 15788
refl 15670
law 15790
subst 15673 15669 15666 15789 15791
+ 15656 1
+ 5 15783
= 15793 15794
spec 22 15638 2397
spec 15795 51 15796
subst 15665 15670 15667 15792 15797
subst 15665 15667 15640 15668 15798
refl 15661
law 15800
subst 15664 15660 15640 15799 15801
+ 15657 1
+ 51 15793
= 15803 15804
spec 2279 15639 2280
spec 15805 51 15806
subst 15659 15661 15641 15802 15807
s 15640
= 1 15658
+ 15640 0
s 15811
+ 15657 0
s 15813
= 15814 193
add0 15640
law 15816
refl 15812
law 15818
subst 15815 15811 15640 15817 15819
addS 15640 0
law 15821
subst 15659 15812 15809 15820 15822
refl 15650
law 15824
subst 15810 15650 15809 15823 15825
= 15647 193
= 15646 1
+ 1 15625
+ 1 15829
+ 51 15830
* 233 15831
+ 5 471
+ 5 15833
+ 51 15834
* 2257 15835
= 15836 1
+ 1 15635
+ 15831 15838
+ 5 15652
+ 15835 15840
= 15841 1
+ 15830 15838
+ 51 15843
+ 15834 15840
+ 51 15845
= 15846 233
= 15845 1
+ 15829 15838
+ 1 15849
+ 15833 15840
+ 5 15851
= 15852 8
= 15851 1
+ 15625 15838
+ 1 15855
+ 471 15840
+ 5 15857
= 15858 8
+ 471 8
+ 5 15696
= 15860 15861
spec 15703 1 15704
spec 15862 15635 15863
refl 15856
law 15865
subst 15859 15855 15637 15864 15866
+ 15833 1
= 15868 15861
spec 22 15625 2397
spec 15869 15838 15870
subst 15854 15856 15638 15867 15871
refl 15850
law 15873
subst 15853 15849 15638 15872 15874
+ 15834 1
+ 5 15868
= 15876 15877
spec 22 15829 2397
spec 15878 15838 15879
subst 15848 15850 15639 15875 15880
refl 15844
law 15882
subst 15847 15843 15639 15881 15883
+ 15835 1
+ 51 15876
= 15885 15886
spec 2279 15830 2280
spec 15887 15838 15888
subst 15842 15844 15640 15884 15889
* 51 15831
* 1 15831
+ 15891 15892
* 51 15835
* 5 15835
+ 15894 15895
= 15896 1
+ 15831 15892
+ 15835 15895
= 15899 15885
= 15895 1
* 1 15830
+ 52 15902
* 5 15834
+ 12442 15904
= 15905 1
+ 1 15902
+ 5 15904
= 15908 8
= 15904 1
* 1 15829
+ 15625 15911
* 5 15833
+ 471 15913
= 15914 15696
* 5 8
+ 471 59
= 15916 15917
spec 73 1 12496
spec 15918 15625 15919
refl 15912
law 15921
subst 15915 15911 15634 15920 15922
spec 15918 15829 15919
subst 15910 15912 15635 15923 15924
refl 15907
law 15926
subst 15909 15902 15635 15925 15927
+ 1 15904
= 15905 15929
refl 15903
law 15931
subst 15930 52 1 12504 15932
subst 15906 15907 15838 15928 15933
spec 12511 15830 12512
subst 15901 15903 15838 15934 15935
refl 15898
law 15937
subst 15900 15892 15838 15936 15938
+ 1 15895
= 15896 15940
= 15894 1
* 51 15830
+ 2179 15943
* 51 15834
+ 2179 15945
= 15946 1
+ 51 15943
+ 51 15945
= 15949 233
= 15945 1
* 51 15829
+ 55 15952
* 51 15833
+ 218 15954
= 15955 1
+ 1 15952
+ 5 15954
= 15958 8
= 15954 1
* 51 15625
+ 55 15961
* 51 471
+ 218 15963
= 15964 1
+ 1 15961
+ 5 15963
= 15967 8
spec 56 15625 1777
refl 15966
law 15970
subst 15968 15961 15625 15969 15971
+ 1 15963
= 15964 15973
refl 15962
law 15975
subst 15974 55 1 2299 15976
subst 15965 15966 15829 15972 15977
spec 2312 15625 4772
subst 15960 15962 15829 15978 15979
refl 15957
law 15981
subst 15959 15952 15829 15980 15982
+ 1 15954
= 15955 15984
refl 15953
law 15986
subst 15985 55 1 2299 15987
subst 15956 15957 15830 15983 15988
spec 2312 15829 4772
subst 15951 15953 15830 15989 15990
refl 15948
law 15992
subst 15950 15943 15830 15991 15993
+ 1 15945
= 15946 15995
refl 15944
law 15997
subst 15996 2179 51 2187 15998
subst 15947 15948 15831 15994 15999
spec 2309 15830 2315
subst 15942 15944 15831 16000 16001
refl 15893
law 16003
subst 15941 15891 15831 16002 16004
subst 15897 15898 15839 15939 16005
spec 2333 1 2334
spec 2332 15831 16007
subst 15837 15893 15839 16006 16008
subst 15837 15839 15640 15890 16009
* 233 15642
* 2257 15645
= 16012 2330
= 15645 1
* 233 233
* 2257 2257
= 16016 1
+ 233 15829
spec 2278 15829 2281
* 1 233
+ 2284 16020
* 5 2257
+ 2286 16022
= 16023 1
+ 233 16020
+ 2257 16022
= 16026 2277
= 16022 1
+ 52 15625
+ 12442 471
+ 1 471
= 16030 16031
refl 16029
law 16033
subst 16032 52 1 12504 16034
spec 12511 1 12512
subst 16028 16029 15829 16035 16036
refl 16025
law 16038
subst 16027 16020 15829 16037 16039
+ 1 16022
= 16023 16041
refl 16021
law 16043
subst 16042 2284 233 2317 16044
subst 16024 16025 16018 16040 16045
spec 2332 233 16007
subst 16017 16021 16018 16046 16047
subst 16017 16018 15831 16019 16048
* 233 193
* 2257 6
= 16051 2330
refl 16050
law 16053
subst 16052 193 233 2365 16054
= 15645 2369
refl 15642
law 16057
subst 16056 193 233 2365 16058
subst 16014 16050 16015 16055 16059
subst 16014 16015 15831 16049 16060
refl 16011
law 16062
subst 16013 15642 15831 16061 16063
* 1 15645
= 15646 16065
refl 15643
law 16067
subst 16066 193 233 2365 16068
subst 15828 16011 15832 16064 16069
subst 15828 15832 15640 16010 16070
refl 15644
law 16072
subst 15827 15643 15640 16071 16073
subst 15649 15809 15650 15826 16074
subst 15649 15650 15641 15808 16075
subst 15648 15644 15641 16076 16073
+ 51 233
+ 51 15829
* 16078 16079
+ 51 2257
+ 51 15833
* 16081 16082
= 16083 1
+ 1 15838
+ 51 16085
+ 16079 16086
+ 5 15840
+ 51 16088
+ 16082 16089
= 16090 1
+ 15829 16086
+ 51 16092
+ 15833 16089
+ 51 16094
= 16095 233
= 16094 1
+ 15625 16086
+ 1 16098
+ 471 16089
+ 5 16100
= 16101 8
= 16100 1
+ 15625 16085
+ 51 16104
+ 471 16088
+ 51 16106
= 16107 233
= 16106 1
spec 15862 15838 15863
subst 16109 15856 15638 15867 16110
refl 16105
law 16112
subst 16108 16104 15638 16111 16113
spec 15698 16085 15705
subst 16103 16105 15666 16114 16115
refl 16099
law 16117
subst 16102 16098 15666 16116 16118
spec 15869 16086 15870
subst 16097 16099 15667 16119 16120
subst 16097 15667 15640 15668 16121
refl 16093
law 16123
subst 16096 16092 15640 16122 16124
+ 16082 1
+ 51 15868
= 16126 16127
spec 2279 15829 2280
spec 16128 16086 16129
subst 16091 16093 15641 16125 16130
* 51 16079
* 233 16079
+ 16132 16133
* 51 16082
* 2257 16082
+ 16135 16136
= 16137 1
+ 16079 16133
+ 16082 16136
= 16140 16126
= 16136 1
+ 1 15634
+ 16079 16143
+ 5 15651
+ 16082 16145
= 16146 1
+ 15829 16143
+ 51 16148
+ 15833 16145
+ 51 16150
= 16151 233
= 16150 1
+ 15625 16143
+ 1 16154
+ 471 16145
+ 5 16156
= 16157 8
spec 15862 15634 15863
refl 16155
law 16160
subst 16158 16154 15838 16159 16161
spec 15869 16143 15870
subst 16153 16155 16085 16162 16163
refl 16149
law 16165
subst 16152 16148 16085 16164 16166
spec 16128 16143 16129
subst 16147 16149 16086 16167 16168
* 1 16079
+ 16132 16170
* 5 16082
+ 16135 16172
= 16173 1
+ 16079 16170
+ 16082 16172
= 16176 16126
= 16172 1
+ 52 15911
+ 12442 15913
= 16180 1
+ 1 15911
+ 5 15913
= 16183 8
refl 16182
law 16185
subst 16184 15911 15634 15920 16186
+ 1 15913
= 16180 16188
refl 16179
law 16190
subst 16189 52 1 12504 16191
subst 16181 16182 16143 16187 16192
spec 12511 15829 12512
subst 16178 16179 16143 16193 16194
refl 16175
law 16196
subst 16177 16170 16143 16195 16197
+ 1 16172
= 16173 16199
= 16135 1
+ 2179 15952
+ 2179 15954
= 16203 1
+ 51 15952
+ 51 15954
= 16206 233
refl 16205
law 16208
subst 16207 15952 15829 15980 16209
= 16203 15984
refl 16202
law 16212
subst 16211 2179 51 2187 16213
subst 16204 16205 16079 16210 16214
spec 2309 15829 2315
subst 16201 16202 16079 16215 16216
refl 16171
law 16218
subst 16200 16132 16079 16217 16219
subst 16174 16175 16144 16198 16220
spec 2332 16079 16007
subst 16142 16171 16144 16221 16222
subst 16142 16144 16086 16169 16223
refl 16139
law 16225
subst 16141 16133 16086 16224 16226
+ 1 16136
= 16137 16228
refl 16134
law 16230
subst 16229 16132 16079 16217 16231
subst 16138 16139 16087 16227 16232
* 16081 1
+ 55 2330
= 16234 16235
spec 2333 233 2334
spec 16236 16079 16237
subst 16084 16134 16087 16233 16238
subst 16084 16087 15641 16131 16239
* 193 1
s 16241
* 16078 16242
* 16081 15631
= 16244 16234
= 15631 1
+ 15829 51
+ 15833 51
= 16248 1
+ 51 15625
+ 1 16250
spec 2270 15625 2272
+ 15625 51
+ 1 16253
+ 471 51
+ 5 16255
= 16256 8
= 15696 16031
spec 15 15625 1777
spec 16258 51 16259
refl 16254
law 16261
subst 16257 16253 16250 16260 16262
spec 15869 51 15870
subst 16249 16254 16251 16263 16264
subst 16249 16251 16079 16252 16265
s 15829
= 1 16248
+ 15829 0
s 16269
+ 15833 0
s 16271
= 16272 193
add0 15829
law 16274
refl 16270
law 16276
subst 16273 16269 15829 16275 16277
addS 15829 0
law 16279
subst 16249 16270 16267 16278 16280
refl 16247
law 16282
subst 16268 16247 16267 16281 16283
= 15631 193
= 15630 1
* 233 1
* 2257 5
= 16288 1
+ 55 15625
+ 218 471
= 16291 16031
refl 16290
law 16293
subst 16292 55 1 2299 16294
spec 2332 1 16007
subst 16289 16290 15829 16295 16296
= 15630 64
refl 16241
law 16299
subst 16298 193 233 2365 16300
subst 16286 16287 15829 16297 16301
refl 16242
law 16303
subst 16285 16241 15829 16302 16304
subst 16246 16267 16247 16284 16305
subst 16246 16247 16079 16266 16306
refl 16243
law 16308
subst 16245 16242 16079 16307 16309
* 1 15631
= 15632 16311
s 193
= 9088 1
+ 233 51
+ 2257 51
= 16316 1
+ 51 2343
+ 51 2346
= 16319 233
refl 16318
law 16321
subst 16320 2343 233 2345 16322
spec 2278 51 2281
subst 16317 16318 16078 16323 16324
s 233
= 1 16316
+ 233 0
s 16328
+ 2257 0
s 16330
= 16331 193
add0 233
law 16333
refl 16329
law 16335
subst 16332 16328 233 16334 16336
addS 233 0
law 16338
subst 16317 16329 16326 16337 16339
refl 16315
law 16341
subst 16327 16315 16326 16340 16342
= 9088 193
refl 16313
law 16345
subst 16344 193 233 2365 16346
subst 16314 16326 16315 16343 16347
subst 16314 16315 16078 16325 16348
* 16313 16242
refl 16350
law 16351
subst 16312 16313 16078 16349 16352
subst 15633 16243 16080 16310 16353
subst 15633 16080 15641 16240 16354
subst 15633 15641 15644 16077 16355
subst 15628 193 5 15629 16356
mp 15621 15622 16357
intro 16358
mp 15618 1777 16359
intro 16360
gen 16361
mp 196 15611 16362
intro 16363
dne 16364
intro 16365
gen 16366
mp 479 15609 16367
intro 16368
spec 198 1 1777
= 0 1
imp 16371 89
imp 415 16372
spec 189 0 1777
spec 16373 1 16374
mp 415 16375 1777
subst 2181 1 0 1777 2185
mp 16371 16376 16377
intro 16378
mp 192 16370 16379
intro 16380
gen 16381
mp 470 16369 16382
intro 16383
= 8 249
imp 16385 89
all 16386
imp 16387 89
imp 16388 454
imp 415 16389
all 16390
imp 16391 458
imp 16392 89
imp 16393 89
imp 415 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 466 16399
all 16400
= 8 0
imp 16402 89
all 16403
imp 16404 89
imp 16405 454
imp 415 16406
all 16407
imp 16408 200
imp 16409 89
imp 16410 89
imp 415 16411
imp 16412 89
imp 16413 89
all 16414
imp 16415 89
ind 466
= 59 168
imp 16418 89
all 16419
imp 16420 89
imp 16405 16421
imp 415 16422
all 16423
imp 102 89
imp 16424 16425
imp 16426 89
imp 16427 89
imp 330 16428
imp 16429 89
spec 16414 193 1777
mp 330 1777 14847
= 233 0
imp 16433 89
all 16434
imp 16435 89
spec 181 0 1777
imp 108 415
imp 411 16438
all 16439
spec 125 51 1777
spec 16440 1 16441
spec 16439 0 16442
mp 415 16443 1777
mp 16405 16444 1777
mp 16436 16437 16445
intro 16446
dne 16447
intro 16448
intro 16449
gen 16450
mp 16424 1777 16451
mp 102 16452 11012
intro 16453
mp 16427 16432 16454
intro 16455
mp 16430 16431 16456
intro 16457
mp 16416 16417 16458
= 8 677
imp 16460 89
all 16461
imp 16462 89
imp 16463 454
imp 415 16464
all 16465
imp 751 89
imp 16466 16467
imp 16468 89
imp 16469 89
imp 415 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
* 5 168
= 233 16476
imp 16477 89
all 16478
imp 16479 89
* 17 249
= 59 16481
imp 16482 89
all 16483
imp 16484 89
imp 16388 16485
imp 415 16486
all 16487
= 113 16476
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
imp 16488 16493
imp 16494 89
imp 16495 89
imp 16480 16496
imp 16497 89
spec 16473 2369 1777
= 233 168
imp 16500 89
all 16501
imp 16502 89
spec 422 1 1777
spec 421 6 16504
mp 415 16505 1777
spec 330 5 1777
mp 16503 16506 16507
mp 16480 1777 16508
imp 4185 89
= 70 112
imp 16511 89
all 16512
imp 16513 89
= 70 148
imp 16515 89
all 16516
imp 16517 89
imp 16514 16518
spec 435 1 1777
spec 434 5 16520
spec 16519 168 16521
imp 495 547
imp 415 16523
spec 16524 1 1777
mp 415 16525 1777
spec 437 17 14161
spec 209 168 11750
mp 16388 16528 1777
mp 16510 16529 1777
mp 358 16527 16530
mp 450 16526 16531
mp 454 16522 16532
mp 16485 1777 16533
intro 16534
= 64 16476
spec 16483 5 1777
= 14282 16481
subst 2181 1 168 1777 2185
= 359 3613
spec 66 168 1777
spec 16540 5 16541
subst 16538 168 1 16539 16542
mp 16536 16537 16543
intro 16544
mp 16485 1777 16545
intro 16546
mp 16510 16535 16547
intro 16548
dne 16549
intro 16550
intro 16551
gen 16552
mp 16488 1777 16553
= 8 16476
imp 16555 89
all 16556
imp 16557 89
spec 10111 1 10112
spec 11915 2369 16559
mp 121 16560 1777
spec 445 1 1777
spec 444 6 16562
mp 16503 16563 16507
mp 16558 16561 16564
mp 16492 16554 16565
intro 16566
mp 16495 16509 16567
intro 16568
mp 16498 16499 16569
intro 16570
intro 16571
mp 121 1777 1777
intro 16573
intro 16574
mp 459 1777 16575
intro 16576
dne 16577
mp 121 16572 16578
intro 16579
mp 457 1777 1777
intro 16581
intro 16582
mp 459 1777 16583
intro 16584
dne 16585
mp 457 16580 16586
intro 16587
mp 460 1777 1777
intro 16589
intro 16590
mp 462 1777 16591
intro 16592
dne 16593
mp 460 16588 16594
intro 16595
mp 462 1777 10272
intro 16597
dne 16598
mp 415 16596 16599
intro 16600
mp 463 16601 1777
mp 16475 1777 16602
intro 16603
gen 16604
mp 465 1777 16605
intro 16606
dne 16607
intro 16608
gen 16609
mp 16401 16459 16610
gen 16611
mp 468 16384 16612
intro 16613
+ 12445 1
= 16615 69
imp 16616 89
all 16617
imp 16618 89
= 25 12445
imp 16620 89
all 16621
imp 16622 89
= 113 13257
imp 16624 89
all 16625
imp 16626 89
+ 13257 1
= 16628 5
imp 16629 89
all 16630
imp 16631 89
imp 16632 121
imp 16627 16633
spec 11916 12442 11917
spec 16634 59 16635
= 5 12442
spec 11757 12442 11758
= 1 12445
refl 12442
law 16640
subst 16639 12442 5 12468 16641
mp 16637 16638 16642
mp 16623 16636 16643
= 16628 148
imp 16645 89
all 16646
imp 16647 89
imp 415 16648
imp 13970 16649
= 147 4553
imp 16651 89
all 16652
imp 16653 89
imp 108 16654
imp 11965 16655
all 16656
= 9841 112
imp 16658 89
all 16659
imp 16660 89
* 262 17
+ 16662 1
= 16663 148
imp 16664 89
all 16665
imp 16666 89
imp 108 16667
imp 16661 16668
all 16669
all 16670
spec 157 5 1777
spec 16671 5 16672
spec 16657 51 16673
spec 16650 1 16674
mp 10307 16675 10309
mp 415 16676 1777
mp 16619 16644 16677
intro 16678
gen 16679
gen 16680
mp 446 16614 16681
intro 16682
+ 3585 1
= 16684 2346
imp 16685 89
all 16686
imp 16687 89
= 3642 18
imp 16689 89
all 16690
imp 16691 89
imp 16692 11913
all 16693
spec 166 5 1777
spec 16694 1 16695
spec 164 51 16696
= 169 2346
imp 16698 89
all 16699
imp 16700 89
= 16684 168
imp 16702 89
all 16703
imp 16704 89
+ 3590 1
= 16706 249
imp 16707 89
all 16708
imp 16709 89
= 16706 5
imp 16711 89
all 16712
imp 16713 89
imp 10372 16714
imp 16710 16715
+ 4270 1
= 16717 17
imp 16718 89
all 16719
imp 16720 89
= 16717 5
imp 16722 89
all 16723
imp 16724 89
imp 108 16725
imp 16721 16726
all 16727
spec 125 2346 1777
spec 16728 6 16729
spec 16716 2343 16730
= 2346 6
imp 14882 16714
spec 110 2346 1777
spec 16733 6 16734
subst 4185 6 2257 14895 5129
subst 14882 2257 6 16736 14880
mp 16732 16735 16737
mp 16705 16731 16738
= 7 2346
imp 16740 89
all 16741
imp 16742 89
= 781 168
imp 16744 89
all 16745
imp 16746 89
imp 186 10372
imp 16747 16748
spec 10381 193 10382
spec 16749 2343 16750
mp 173 16751 1777
= 193 2343
imp 2342 186
spec 110 193 1777
spec 16754 2343 16755
subst 2347 2343 233 2345 2363
subst 2342 233 2343 16757 2365
mp 16753 16756 16758
mp 16743 16752 16759
mp 16701 16739 16760
mp 16688 16697 16761
intro 16762
gen 16763
gen 16764
mp 439 16683 16765
intro 16766
= 4229 480
imp 16768 89
all 16769
imp 16770 89
* 112 64
= 16772 69
spec 16769 64 1777
* 127 13084
= 16775 1
* 424 5
* 4553 17
= 16778 14282
refl 16777
law 16780
subst 16779 424 17 1777 16781
= 1 16778
spec 13744 1 13745
spec 13299 5 16784
subst 16783 16777 16772 16785 16781
subst 16776 16777 69 16782 16786
mp 16773 16774 16787
intro 16788
mp 16771 1777 16789
intro 16790
gen 16791
mp 427 1777 16792
intro 16793
dne 16794
intro 16795
gen 16796
gen 16797
gen 16798
mp 436 16767 16799
intro 16800
+ 2179 1
= 16802 69
imp 16803 89
all 16804
imp 16805 89
= 233 2179
imp 16807 89
all 16808
imp 16809 89
= 16802 5
imp 16811 89
all 16812
imp 16813 89
imp 16814 415
imp 16810 16815
spec 16440 2179 16441
spec 16816 59 16817
= 51 2179
= 51 1
imp 16820 415
spec 110 51 1777
spec 16821 2179 16822
= 1 2179
refl 2179
law 16825
subst 16824 2179 51 2187 16826
mp 16819 16823 16827
mp 16810 16818 16828
= 16802 148
imp 16830 89
all 16831
imp 16832 89
imp 415 16833
imp 609 16834
= 11984 4553
imp 16836 89
all 16837
imp 16838 89
imp 108 16839
imp 491 16840
all 16841
spec 11999 5 12000
spec 16842 51 16843
spec 16835 1 16844
mp 411 16845 1777
mp 415 16846 1777
mp 16806 16829 16847
intro 16848
intro 16849
gen 16850
gen 16851
mp 423 16801 16852
intro 16853
imp 387 89
all 16855
= 11030 17
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
imp 732 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
* 193 5
spec 371 16867 1777
spec 16866 17 16868
imp 740 89
all 16870
imp 16871 89
spec 16870 1 1777
imp 11037 740
* 512 1
+ 16875 5
= 16876 628
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
imp 9970 16881
imp 16882 89
imp 16883 10347
all 16884
= 380 635
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
imp 378 16890
imp 16891 89
= 635 389
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
imp 378 16897
imp 16898 89
imp 16892 16899
all 16900
all 16901
spec 400 112 1777
spec 16902 17 16903
spec 16885 5 16904
spec 16874 1 16905
mp 387 16906 1777
mp 396 16873 16907
intro 16908
mp 16872 1777 16909
intro 16910
gen 16911
mp 16856 16869 16912
intro 16913
dne 16914
gen 16915
gen 16916
gen 16917
mp 407 16854 16918
intro 16919
mp 386 1777 11164
intro 16921
dne 16922
mp 378 1777 16923
mp 384 1777 1777
intro 16925
intro 16926
mp 386 1777 16927
intro 16928
dne 16929
spec 266 1 1777
= 1 11177
subst 16932 380 127 1777 11185
subst 7126 380 389 11186 16933
mp 390 16931 16934
intro 16935
mp 268 1777 16936
intro 16937
gen 16938
mp 383 16930 16939
intro 16940
dne 16941
mp 393 16924 16942
intro 16943
intro 16944
gen 16945
gen 16946
gen 16947
gen 16948
mp 401 16920 16949
intro 16950
= 360 168
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
imp 358 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
imp 370 16961
all 16962
= 7 168
imp 16964 89
all 16965
imp 16966 89
+ 15612 5
= 16968 0
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 16967 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
ind 370
+ 58 0
= 16980 0
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
imp 330 16985
imp 16986 89
spec 16976 0 1777
* 193 0
+ 16989 0
= 16990 0
spec 16982 0 1777
* 6 0
+ 16993 0
= 16994 1
mul0 193
law 16996
add0 16989
law 16998
subst 16995 16989 0 16997 16999
mp 16991 16992 17000
intro 17001
mp 16984 16432 17002
intro 17003
mp 16987 16988 17004
intro 17005
mp 16978 16979 17006
+ 687 5
= 17008 249
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
imp 13948 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
mp 364 1777 1777
intro 17019
intro 17020
mp 366 1777 17021
intro 17022
dne 17023
+ 11221 5
= 17025 677
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
imp 14039 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
= 6 249
imp 17036 89
+ 1587 1
= 17038 677
imp 17039 89
all 17040
imp 17041 89
+ 687 168
= 17043 249
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 17042 17048
imp 17049 89
spec 17033 6 1777
imp 4186 89
= 251 5
imp 17053 89
all 17054
imp 17055 89
imp 17052 17056
imp 10372 17057
spec 210 6 1777
spec 17058 249 17059
mp 10315 17060 1777
mp 17037 17061 1777
mp 17042 1777 17062
+ 359 6
= 17064 168
spec 17045 1 1777
+ 684 168
= 17067 1
s 360
s 11207
= 17070 193
refl 17069
law 17072
subst 17071 360 17 1777 17073
addS 359 5
law 17075
subst 17068 17069 168 17074 17076
mp 17065 17066 17077
intro 17078
mp 17047 17063 17079
intro 17080
mp 17050 17051 17081
intro 17082
mp 17035 1777 17083
intro 17084
+ 687 0
= 17086 249
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 11973 17091
imp 17092 89
spec 17033 0 1777
spec 330 112 1777
mp 11973 1777 17095
* 249 193
+ 17097 0
= 17098 168
spec 17088 193 1777
+ 11643 0
= 17101 1
+ 359 249
= 11488 1
+ 64 1
+ 64 168
= 17105 17106
= 1 677
subst 4185 6 249 1777 5129
refl 249
law 17110
subst 17108 249 6 17109 17111
+ 58 6
refl 17113
law 17114
subst 17107 6 249 17112 17115
subst 17104 17064 168 17077 17116
mulS 249 1
law 17118
add0 17097
law 17120
subst 17102 17097 17103 17119 17121
subst 17102 17103 168 17117 17122
mp 17099 17100 17123
intro 17124
mp 17090 17096 17125
intro 17126
mp 17093 17094 17127
intro 17128
mp 17035 1777 17129
intro 17130
mp 17037 17085 17131
intro 17132
dne 17133
mp 17035 1777 17134
intro 17135
gen 17136
mp 363 17024 17137
intro 17138
dne 17139
intro 17140
mp 366 1777 11379
intro 17142
dne 17143
mp 358 17141 17144
mp 17018 1777 17145
intro 17146
gen 17147
mp 369 1777 17148
intro 17149
dne 17150
intro 17151
gen 17152
mp 16963 17007 17153
gen 17154
mp 372 16951 17155
intro 17156
s 216
= 17158 225
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
imp 223 17163
imp 17164 89
= 17158 241
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
imp 239 17170
imp 17171 89
= 17158 264
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
imp 261 17177
imp 17178 89
= 17158 279
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
imp 277 17184
imp 17185 89
= 17158 298
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
imp 296 17191
imp 17192 89
imp 17186 17193
imp 17179 17194
imp 335 17195
all 17196
all 17197
all 17198
imp 17172 89
imp 17199 17200
imp 17201 89
imp 17202 89
imp 17172 17203
imp 17204 89
imp 17205 89
imp 17165 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
spec 352 17158 1777
s 2179
= 217 17213
imp 17214 89
all 17215
imp 17216 89
* 1 17213
+ 17218 51
= 17158 17219
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
imp 17217 17224
imp 17225 89
* 216 51
s 17227
= 233 17228
imp 17229 89
all 17230
imp 17231 89
* 1 17228
+ 17233 0
= 17158 17234
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 17232 17239
imp 17240 89
* 249 51
s 17242
= 169 17243
imp 17244 89
all 17245
imp 17246 89
* 1 17243
+ 17248 17
= 17158 17249
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
imp 17247 17254
imp 17255 89
* 250 51
s 17257
= 7 17258
imp 17259 89
all 17260
imp 17261 89
* 1 17258
+ 17263 5
= 17158 17264
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
imp 17262 17269
imp 17270 89
* 290 51
s 17272
= 289 17273
imp 17274 89
all 17275
imp 17276 89
* 1 17273
+ 17278 287
= 17158 17279
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
imp 17277 17284
imp 17285 89
imp 17271 17286
imp 17256 17287
imp 335 17288
all 17289
all 17290
all 17291
imp 17241 89
imp 17292 17293
imp 17294 89
imp 17295 89
imp 17241 17296
imp 17297 89
imp 17298 89
imp 17226 17299
imp 17300 89
spec 17209 51 1777
+ 216 0
= 17303 17213
spec 17215 0 1777
= 17303 1
= 1 17213
= 17213 1
= 17213 193
refl 17213
law 17310
subst 17309 2179 51 2187 17311
subst 17308 216 2118 2139 17312
subst 17307 17213 2118 17313 17311
+ 2118 0
add0 2118
law 17316
= 17303 2349
refl 17303
law 17319
subst 17318 216 2118 2139 17320
subst 17306 17315 2118 17317 17321
subst 17306 2118 17213 17314 17322
mp 17304 17305 17323
intro 17324
mp 17217 1777 17325
* 51 17213
+ 17327 51
= 17158 17328
spec 17221 51 1777
= 17158 1
+ 51 2118
= 1 17328
= 17328 1
+ 2118 51
+ 2118 1
= 17336 16078
spec 2279 51 2280
spec 17337 51 17338
= 17328 2343
= 17327 1
* 51 2118
= 17342 1
+ 2179 2179
= 17344 1
+ 51 2179
= 17346 233
refl 17346
law 17348
subst 17347 2179 51 2187 17349
+ 1 2179
= 17344 17351
refl 17344
law 17353
subst 17352 2179 51 2187 17354
subst 17345 17346 2118 17350 17355
spec 2309 51 2315
subst 17343 17344 2118 17356 17357
= 17327 55
refl 17327
law 17360
subst 17359 17213 2118 17313 17361
subst 17341 17342 2118 17358 17362
refl 17328
law 17364
subst 17340 17327 2118 17363 17365
subst 17334 17335 17332 17339 17366
subst 17333 17328 17332 17367 17365
s 2118
= 1 17335
= 17335 1
s 17315
= 17372 193
refl 17372
law 17374
subst 17373 17315 2118 17317 17375
addS 2118 0
law 17377
subst 17371 17372 17369 17376 17378
refl 17335
law 17380
subst 17370 17335 17369 17379 17381
= 17158 193
refl 17158
law 17384
subst 17383 216 2118 2139 17385
subst 17331 17369 17335 17382 17386
subst 17331 17335 17332 17339 17387
subst 17331 17332 17328 17368 17388
mp 17329 17330 17389
intro 17390
mp 17223 17326 17391
intro 17392
mp 17226 1777 17393
+ 51 216
= 17395 17228
spec 17230 216 1777
= 17395 1
= 1 17228
= 17228 1
= 17228 193
= 17227 1
* 2118 51
= 17403 1
spec 2329 51 2335
subst 17404 17344 2118 17356 17405
= 17227 52
refl 17227
law 17408
subst 17407 216 2118 2139 17409
subst 17402 17403 2118 17406 17410
refl 17228
law 17412
subst 17401 17227 2118 17411 17413
subst 17400 17369 17335 17382 17414
subst 17400 17335 17332 17339 17415
subst 17399 17228 17332 17416 17413
= 17395 233
refl 17395
law 17419
subst 17418 216 2118 2139 17420
subst 17398 17332 17228 17417 17421
mp 17396 17397 17422
intro 17423
mp 17232 1777 17424
* 51 17228
+ 17426 0
= 17158 17427
spec 17236 51 1777
= 1 17427
= 17427 1
+ 17332 0
add0 17332
law 17433
= 17427 2349
= 17426 1
* 51 17332
= 17437 1
+ 2179 17342
= 17439 1
+ 51 17342
= 17441 233
refl 17441
law 17443
subst 17442 17342 2118 17358 17444
+ 1 17342
= 17439 17446
refl 17439
law 17448
subst 17447 2179 51 2187 17449
subst 17440 17441 17332 17445 17450
spec 2309 2118 2315
subst 17438 17439 17332 17451 17452
= 17426 55
refl 17426
law 17455
subst 17454 17228 17332 17416 17456
subst 17436 17437 17332 17453 17457
refl 17427
law 17459
subst 17435 17426 17332 17458 17460
subst 17431 17432 17332 17434 17461
subst 17430 17427 17332 17462 17460
subst 17331 17332 17427 17463 17388
mp 17428 17429 17464
intro 17465
mp 17238 17425 17466
intro 17467
mp 17241 1777 17468
= 251 249
imp 17470 89
all 17471
imp 17472 89
spec 181 168 1777
= 6708 51
imp 17475 89
all 17476
imp 17477 89
imp 415 6890
imp 17478 17479
spec 6903 51 6904
spec 17480 168 17481
mp 335 17482 1777
mp 11969 17483 12004
mp 17473 17474 17484
intro 17485
dne 17486
intro 17487
intro 17488
intro 17489
gen 17490
gen 17491
gen 17492
mp 17292 1777 17493
mp 17241 17494 17468
intro 17495
mp 17295 17469 17496
intro 17497
mp 17298 17394 17498
intro 17499
mp 17301 17302 17500
intro 17501
mp 17211 17212 17502
intro 17503
mp 354 17157 17504
intro 17505
imp 97 330
spec 175 0 1777
spec 17507 1 17508
mp 97 17509 13930
gen 17510
mp 331 17506 17511
intro 17512
imp 255 17195
all 17514
all 17515
all 17516
imp 17165 89
imp 17517 17518
imp 17519 89
imp 17520 89
imp 17172 17521
imp 17522 89
imp 17523 89
imp 17165 17524
imp 17525 89
imp 17526 89
all 17527
imp 17528 89
spec 324 17158 1777
imp 255 17288
all 17531
all 17532
all 17533
imp 17226 89
imp 17534 17535
imp 17536 89
imp 17537 89
imp 17241 17538
imp 17539 89
imp 17540 89
imp 17226 17541
imp 17542 89
spec 17527 51 1777
= 2 249
imp 17545 89
all 17546
imp 17547 89
= 6708 0
imp 17549 89
all 17550
imp 17551 89
imp 97 6890
imp 17552 17553
spec 6903 0 6904
spec 17554 168 17555
mp 255 17556 1777
spec 97 168 1777
mp 17548 17557 17558
mp 17473 17474 17559
intro 17560
dne 17561
intro 17562
intro 17563
intro 17564
gen 17565
gen 17566
gen 17567
mp 17534 1777 17568
mp 17226 17569 17393
intro 17570
mp 17537 17469 17571
intro 17572
mp 17540 17394 17573
intro 17574
mp 17543 17544 17575
intro 17576
mp 17529 17530 17577
intro 17578
mp 326 17513 17579
intro 17580
spec 10381 1 10382
spec 13924 5 17582
spec 10742 1 10743
mp 108 17584 1777
mp 187 17585 1777
mp 186 17583 17586
mp 204 17587 1777
mp 10363 10364 17588
intro 17589
dne 17590
intro 17591
intro 17592
gen 17593
gen 17594
mp 215 17581 17595
intro 17596
mp 192 16370 1777
= 678 112
imp 17599 89
all 17600
imp 17601 89
spec 17600 1 1777
+ 677 5
= 17604 1
= 1 133
refl 135
law 17607
subst 17606 135 17 1777 17608
subst 4346 17 135 17609 4459
= 17604 128
+ 51 3586
+ 112 193
+ 127 6
= 1 17614
= 17614 1
+ 127 2257
= 17617 1
+ 51 3641
= 17619 233
spec 4274 1 4275
refl 3523
law 17622
subst 17620 113 3586 17621 17623
+ 127 233
= 17625 4281
spec 12846 51 12847
spec 17626 1 17627
subst 17618 3523 17612 17624 17628
= 17614 128
refl 17613
law 17631
subst 17630 193 233 2365 17632
subst 17616 3522 17612 17629 17633
subst 17615 17613 17612 17634 17632
+ 4209 5
= 17636 1
spec 4282 1 4283
subst 17637 3523 17612 17624 17638
= 17604 13
refl 781
law 17641
subst 17640 249 3511 4322 17642
subst 17605 3535 17612 17639 17643
subst 17605 17612 17613 17635 17644
subst 17611 193 5 15629 17645
subst 17605 135 17 17610 17646
mp 13919 17603 17647
intro 17648
mp 17602 1777 17649
intro 17650
gen 17651
mp 196 17598 17652
intro 17653
dne 17654
mp 13922 1777 17655
intro 17656
= 112 113
= 1 3595
refl 3593
law 17660
subst 17659 3593 17 3599 17661
subst 17658 0 1 16377 17662
subst 6301 25 5 1777 17663
mp 37 1777 17664
intro 17665
dne 17666
mp 13922 1777 17667
intro 17668
mp 192 17657 17669
intro 17670
dne 17671
mp 13922 1777 17672
intro 17673
gen 17674
mp 107 1777 17675
intro 17676
dne 17677
intro 17678
intro 17679
gen 17680
gen 17681
mp 211 17597 17682
intro 17683
imp 186 89
= 8 168
imp 17686 89
all 17687
imp 17688 89
imp 17685 17689
all 17690
imp 206 17691
all 17692
imp 97 89
imp 17694 16405
all 17695
ind 206
mp 97 1777 13930
intro 17698
dne 17699
intro 17700
gen 17701
mp 17696 17697 17702
= 25 249
imp 17704 89
all 17705
imp 17706 89
spec 175 1 1777
spec 174 17 17708
imp 16467 495
spec 17710 1 1777
imp 751 9070
spec 175 17 1777
spec 17712 1 17713
mp 121 17714 1777
subst 8990 193 5 15629 17715
mp 13922 1777 17716
intro 17717
mp 458 17711 17718
mp 450 17709 17719
subst 16463 193 5 15629 17720
mp 17707 1777 17721
intro 17722
gen 17723
mp 196 17598 17724
intro 17725
dne 17726
mp 17689 1777 17727
intro 17728
spec 97 6 1777
subst 16388 0 1 16377 17730
mp 17689 1777 17731
intro 17732
mp 192 17729 17733
intro 17734
dne 17735
intro 17736
gen 17737
intro 17738
gen 17739
mp 17693 17703 17740
mp 207 17684 17741
intro 17742
= 193 0
imp 17744 89
= 6 193
imp 17746 89
all 17747
imp 17748 89
imp 17745 17749
imp 198 17750
all 17751
= 0 0
imp 17753 89
= 0 193
imp 17755 89
all 17756
imp 17757 89
imp 17754 17758
ind 198
refl 0
law 17761
mp 17753 1777 17762
intro 17763
dne 17764
intro 17765
mp 17759 17760 17766
= 193 193
spec 17747 1 1777
refl 193
law 17770
mp 17768 17769 17771
intro 17772
intro 17773
intro 17774
gen 17775
mp 17752 17767 17776
mp 199 17743 17777
intro 17778
mp 186 17583 1777
spec 110 1 1777
spec 109 5 17781
subst 2146 5 1 1777 2177
mp 2181 17782 17783
mp 204 17780 17784
mp 10363 10364 17785
intro 17786
intro 17787
gen 17788
gen 17789
mp 190 17779 17790
intro 17791
nz 1
law 17793
+ 5 193
= 17795 2351
+ 1 6
= 17797 2349
= 6 0
imp 17798 17799
+ 1 168
= 17801 13
= 168 5
imp 17802 17803
all 17804
spec 46 193 1777
spec 17805 0 17806
spec 17800 5 17807
+ 17 6
= 17809 1
= 1 3593
refl 2351
law 17812
subst 17811 2351 5 14885 17813
subst 14865 5 2351 17814 1777
+ 17 2257
= 17816 1
+ 17 233
= 17818 14874
spec 12689 51 12690
spec 17819 1 17820
subst 17817 2269 14862 14872 17821
= 17809 25
refl 17795
law 17824
subst 17823 193 233 2365 17825
subst 17810 2268 14862 17822 17826
subst 17810 14862 7 14900 17827
subst 17810 7 2351 17815 17828
mp 17796 17808 17829
mp 17744 17794 17830
mp 89 1777 17831
intro 17832
gen 17833
mp 179 1777 17834
intro 17835
dne 17836
intro 17837
gen 17838
mp 182 17792 17839
intro 17840
spec 16745 1 1777
+ 249 5
= 17843 193
= 1 135
refl 25
law 17846
subst 17845 25 5 1777 17847
subst 2146 5 25 17848 2177
= 17843 1
+ 51 42
s 25
s 135
= 1 17853
= 17853 1
+ 42 51
+ 4189 51
= 17857 1
+ 1 3509
spec 2270 17 2272
+ 1 3585
+ 5 3590
= 17862 8
refl 17861
law 17864
subst 17863 3585 3509 3589 17865
spec 4710 51 4711
subst 17858 17861 17859 17866 17867
subst 17858 17859 17851 17860 17868
s 42
= 1 17857
+ 42 0
s 17872
+ 4189 0
s 17874
= 17875 193
add0 42
law 17877
refl 17873
law 17879
subst 17876 17872 42 17878 17880
addS 42 0
law 17882
subst 17858 17873 17870 17881 17883
refl 17856
law 17885
subst 17871 17856 17870 17884 17886
= 17853 193
spec 3587 1 3588
refl 17852
law 17890
subst 17888 25 42 17889 17891
subst 17855 17870 17856 17887 17892
subst 17855 17856 17851 17869 17893
subst 17854 17852 17851 17894 17891
+ 3511 5
= 17896 1
+ 51 135
= 17898 233
refl 14874
law 17900
subst 17899 25 42 17889 17901
spec 3536 1 3537
subst 17897 14874 17851 17902 17903
= 17843 13
refl 169
law 17906
subst 17905 168 3509 3609 17907
subst 17850 14873 17851 17904 17908
subst 17850 17851 17852 17895 17909
subst 17844 25 5 17849 17910
mp 170 17842 17911
intro 17912
mp 16747 1777 17913
intro 17914
gen 17915
mp 107 1777 17916
intro 17917
dne 17918
intro 17919
gen 17920
gen 17921
mp 176 17841 17922
intro 17923
spec 130 1 1777
+ 113 5
= 17926 18
= 3642 113
= 3641 112
imp 17928 17929
= 9790 8
= 9789 5
imp 17931 17932
all 17933
spec 40 113 1777
spec 17934 17 17935
spec 17930 5 17936
+ 3641 17
= 17938 1
+ 1 4189
+ 133 5
= 1 17941
= 17941 1
+ 17 127
+ 17944 5
= 17945 1
+ 5 3586
spec 32 112 12705
+ 17 3641
= 17949 25
refl 4709
law 17951
subst 17950 113 3586 17621 17952
+ 17944 1
+ 17 128
= 17954 17955
spec 12350 112 12351
spec 17956 1 17957
subst 17946 4709 17947 17953 17958
subst 17946 17947 17940 17948 17959
= 17941 13
spec 4274 5 4275
refl 159
law 17963
subst 17961 135 4189 17962 17964
subst 17943 4708 17940 17960 17965
subst 17942 159 17940 17966 17964
+ 3586 5
+ 5 127
+ 17969 17
= 17970 1
+ 1 135
+ 5 133
= 17973 8
refl 17972
law 17975
subst 17974 135 4189 17962 17976
+ 17969 1
= 17978 3526
spec 22 112 2397
spec 17979 5 17980
subst 17971 17972 17940 17977 17981
= 17938 42
refl 17926
law 17984
subst 17983 113 3586 17621 17985
subst 17939 17968 17940 17982 17986
subst 17939 17940 159 17967 17987
subst 17939 159 18 1777 17988
mp 17927 17937 17989
mp 114 17925 17990
intro 17991
mp 132 1777 17992
intro 17993
gen 17994
mp 162 1777 17995
intro 17996
dne 17997
intro 17998
gen 17999
gen 18000
gen 18001
mp 167 17924 18002
intro 18003
* 262 112
+ 18005 1
= 18006 146
imp 18007 89
all 18008
imp 18009 89
* 628 127
+ 18011 1
= 18012 18005
imp 18013 89
all 18014
imp 18015 89
+ 13062 4229
+ 18005 18017
= 18018 146
spec 18014 18017 1777
+ 13085 64
+ 18011 18021
= 18022 3718
= 1 12233
refl 591
law 18025
subst 18024 591 127 1777 18026
subst 5998 127 591 18027 6000
* 12233 5
+ 13085 18029
+ 18011 18030
* 12233 1
= 18031 18032
= 1 3641
refl 113
law 18035
subst 18034 113 17 1777 18036
subst 4346 17 113 18037 4459
= 18031 1
+ 13062 13184
+ 12274 18040
+ 64 18041
* 591 113
* 12233 3641
= 1 18044
= 18044 1
+ 5 262
* 18047 3586
+ 17 628
* 18049 17969
= 18050 1
+ 64 13062
+ 12274 13184
+ 18052 18053
+ 13084 13085
* 127 628
+ 12293 18056
+ 18055 18057
= 18058 1
+ 13062 18053
+ 64 18060
+ 13085 18057
+ 13084 18062
= 18063 13101
+ 13085 12320
+ 12293 14313
= 18065 18066
spec 15300 12274 15301
spec 18067 13184 18068
refl 18061
law 18070
subst 18064 18060 18041 18069 18071
+ 18055 1
+ 13084 14313
= 18073 18074
spec 13204 13062 13205
spec 18075 18053 18076
subst 18059 18061 18042 18072 18077
* 5 3586
* 262 3586
+ 18079 18080
* 17 17969
* 628 17969
+ 18082 18083
= 18084 1
+ 18052 18080
+ 18055 18083
= 18087 18073
= 18083 1
+ 4744 18005
+ 12911 18011
= 18091 1
+ 12274 18005
+ 12293 18011
= 18094 12320
spec 12918 112 12919
refl 18093
law 18097
subst 18095 18005 13184 18096 18098
+ 1 18011
= 18091 18100
refl 18090
law 18102
subst 18101 4744 12274 12920 18103
subst 18092 18093 18053 18099 18104
* 628 8
+ 12911 12917
= 18106 18107
* 635 8
* 635 5
+ 18110 15444
= 18109 18111
all 18112
spec 74 262 1777
spec 18113 1 18114
spec 18108 112 18115
subst 18089 18090 18053 18105 18116
refl 18086
law 18118
subst 18088 18080 18053 18117 18119
+ 1 18083
= 18084 18121
= 18082 1
+ 59 13062
+ 69 13085
= 18125 15145
refl 18124
law 18127
subst 18126 59 64 14369 18128
spec 12459 1 12460
spec 72 112 18130
subst 18123 18124 18052 18129 18131
refl 18081
law 18133
subst 18122 18079 18052 18132 18134
subst 18085 18086 18054 18120 18135
* 18049 1
+ 70 12917
= 18137 18138
* 135 1
+ 424 59
= 18140 18141
all 18142
spec 80 5 1777
spec 18143 262 18144
spec 18139 3586 18145
subst 18051 18081 18054 18136 18146
subst 18051 18054 18042 18078 18147
* 18047 113
* 18049 3641
= 18150 18137
refl 18149
law 18152
subst 18151 113 3586 17621 18153
* 1 3641
= 18044 18155
spec 12553 5 12554
refl 18043
law 18158
subst 18156 591 18047 18157 18159
subst 18046 18149 18048 18154 18160
subst 18046 18048 18042 18148 18161
subst 18045 18043 18042 18162 18159
+ 12274 13062
+ 64 18164
+ 13184 18165
+ 12293 13085
+ 13084 18167
+ 18056 18168
= 18169 1
+ 13184 18164
+ 64 18171
+ 18056 18167
+ 13084 18173
= 18174 13101
= 18173 1
+ 13184 13062
+ 12274 18177
+ 18056 13085
+ 12293 18179
= 18180 12320
+ 18056 1
+ 1 18056
= 18182 18183
spec 15 13184 1777
spec 18184 13062 18185
refl 18178
law 18187
subst 18181 18177 18040 18186 18188
+ 18056 12320
+ 12293 18182
= 18190 18191
* 262 635
+ 18193 8
+ 18193 1
+ 5 18195
= 18194 18196
all 18197
spec 34 13184 1777
spec 18198 12274 18199
spec 18192 13062 18200
subst 18176 18178 18041 18189 18201
refl 18172
law 18203
subst 18175 18171 18041 18202 18204
+ 18056 13101
+ 13084 18182
= 18206 18207
spec 18198 64 18199
spec 18208 18164 18209
subst 18170 18172 18042 18205 18210
* 591 1
+ 13062 18212
+ 13184 18213
+ 18056 18030
= 18215 18182
= 18030 1
+ 64 12274
+ 13062 18218
+ 13084 12293
+ 13085 18220
= 18221 1
+ 13062 12274
+ 64 18223
+ 13085 12293
+ 13084 18225
= 18226 13101
spec 15146 12274 15147
refl 18224
law 18229
subst 18227 18223 18164 18228 18230
+ 13085 13101
= 18232 18074
spec 15300 64 15301
spec 18233 12274 18234
subst 18222 18224 18165 18231 18235
= 18030 14313
= 18029 1
* 18047 1
* 18049 5
= 18240 1
+ 59 4744
+ 69 12911
= 18243 1
+ 64 4744
+ 13084 12911
= 18246 13101
refl 18245
law 18248
subst 18247 4744 12274 12920 18249
= 18243 12924
refl 18242
law 18252
subst 18251 59 64 14369 18253
subst 18244 18245 18218 18250 18254
spec 18139 1 18145
subst 18241 18242 18218 18255 18256
= 18029 64
refl 18212
law 18259
subst 18258 591 18047 18157 18260
subst 18238 18239 18218 18257 18261
refl 18213
law 18263
subst 18237 18212 18218 18262 18264
subst 18217 18219 18165 18236 18265
refl 18214
law 18267
subst 18216 18213 18165 18266 18268
+ 1 18030
= 18031 18270
+ 18005 18213
refl 18272
law 18273
subst 18271 18005 13184 18096 18274
subst 18039 18214 18166 18269 18275
subst 18039 18166 18042 18211 18276
subst 18039 18042 18043 18163 18277
subst 18033 113 17 18038 18278
subst 18023 591 127 18028 18279
mp 18019 18020 18280
intro 18281
mp 18016 1777 18282
intro 18283
gen 18284
mp 116 1777 18285
intro 18286
dne 18287
mp 18010 1777 18288
intro 18289
gen 18290
mp 131 1777 18291
intro 18292
dne 18293
intro 18294
intro 18295
gen 18296
gen 18297
gen 18298
gen 18299
mp 158 18004 18300
intro 18301
+ 262 112
+ 18303 1
= 18304 133
imp 18305 89
all 18306
imp 18307 89
+ 628 127
+ 18309 1
= 18310 18303
imp 18311 89
all 18312
imp 18313 89
+ 18303 8
= 18315 133
spec 18312 8 1777
+ 18309 18
= 18318 3586
+ 12233 1
= 18318 18320
= 18318 1
+ 5 5565
+ 1 18323
+ 591 113
+ 12233 3641
= 1 18326
= 18326 1
+ 18047 3586
+ 18049 17969
= 18330 1
+ 1 5565
+ 5 18332
spec 32 5565 12705
+ 262 3586
+ 5 18335
+ 628 17969
+ 17 18337
= 18338 25
= 18337 1
+ 1 18303
+ 5 18309
= 18342 8
spec 12553 112 12554
refl 18341
law 18345
subst 18343 18303 5565 18344 18346
+ 628 8
+ 5 9853
= 18348 18349
+ 635 8
+ 5 9868
= 18351 18352
all 18353
spec 34 262 1777
spec 18354 1 18355
spec 18350 112 18356
subst 18340 18341 18332 18347 18357
refl 18336
law 18359
subst 18339 18335 18332 18358 18360
+ 18049 1
+ 17 9853
= 18362 18363
spec 12350 262 12351
spec 18364 3586 18365
subst 18331 18336 18333 18361 18366
subst 18331 18333 18324 18334 18367
+ 18047 113
+ 18049 3641
= 18370 18362
refl 18369
law 18372
subst 18371 113 3586 17621 18373
+ 1 3641
= 18326 18375
refl 18325
law 18377
subst 18376 591 18047 18157 18378
subst 18328 18369 18329 18374 18379
subst 18328 18329 18324 18368 18380
subst 18327 18325 18324 18381 18378
+ 5565 13
+ 127 628
+ 18384 9106
= 18385 1
+ 1 18047
+ 112 18387
+ 5 18049
+ 127 18389
= 18390 1
+ 112 18047
+ 1 18392
+ 127 18049
+ 5 18394
= 18395 8
+ 127 25
= 18397 17955
spec 12846 5 12847
spec 18398 262 18399
refl 18393
law 18401
subst 18396 18392 18323 18400 18402
spec 3527 18047 12854
subst 18391 18393 18324 18403 18404
+ 262 13
+ 112 18406
+ 628 9106
+ 127 18408
= 18409 128
= 18408 1
+ 1 591
+ 5 12233
= 18413 8
refl 18412
law 18415
subst 18414 591 18047 18157 18416
spec 18350 5 18356
subst 18411 18412 18387 18417 18418
refl 18407
law 18420
subst 18410 18406 18387 18419 18421
+ 18384 1
+ 127 9853
= 18423 18424
+ 591 1
= 18426 12843
all 18427
spec 23 112 1777
spec 18428 262 18429
spec 18425 13 18430
subst 18386 18407 18388 18422 18431
subst 18386 18388 18324 18405 18432
+ 5565 8
+ 18384 18
= 18435 18423
refl 18434
law 18437
subst 18436 8 13 12648 18438
+ 1 18
= 18318 18440
refl 18315
law 18442
subst 18441 18303 5565 18344 18443
subst 18322 18434 18383 18439 18444
subst 18322 18383 18324 18433 18445
subst 18322 18324 18325 18382 18446
subst 18321 113 17 18038 18447
subst 18319 591 127 18028 18448
mp 18316 18317 18449
intro 18450
mp 18314 1777 18451
intro 18452
gen 18453
mp 116 1777 18454
intro 18455
dne 18456
mp 18308 1777 18457
intro 18458
gen 18459
mp 131 1777 18460
intro 18461
dne 18462
intro 18463
intro 18464
gen 18465
gen 18466
gen 18467
gen 18468
mp 145 18302 18469
intro 18470
= 3525 17
spec 16659 8 1777
+ 262 18
= 18474 1
= 18474 13
= 1 9789
subst 18477 3641 112 1777 9929
subst 6005 112 3641 18478 6243
+ 1 17969
+ 9789 5
= 1 18481
= 18481 1
+ 10115 5
= 18484 1
+ 5 4273
spec 32 127 12705
+ 17 591
= 18488 25
spec 12615 1 12616
refl 3526
law 18491
subst 18489 128 4273 18490 18492
+ 10115 1
+ 17 9841
= 18494 18495
spec 12350 127 12351
spec 18496 1 18497
subst 18485 3526 18486 18493 18498
subst 18485 18486 18480 18487 18499
= 18481 13
spec 12615 5 12616
refl 3642
law 18503
subst 18501 3641 17969 18502 18504
subst 18483 17978 18480 18500 18505
subst 18482 3642 18480 18506 18504
+ 127 13
+ 262 9106
= 18509 1
+ 5 9789
= 18511 8
refl 18375
law 18513
subst 18512 3641 17969 18502 18514
all 18350
spec 34 127 1777
spec 18516 1 18517
spec 12845 5 18518
subst 18510 18375 18480 18515 18519
= 18474 9841
refl 3525
law 18522
subst 18521 8 13 12648 18523
subst 18475 18508 18480 18520 18524
subst 18475 18480 3642 18507 18525
subst 18476 3641 112 18479 18526
subst 18475 113 17 18038 18527
mp 18472 18473 18528
intro 18529
mp 16661 1777 18530
intro 18531
gen 18532
mp 116 1777 18533
intro 18534
dne 18535
mp 11913 1777 18536
intro 18537
gen 18538
mp 116 1777 18539
intro 18540
dne 18541
intro 18542
intro 18543
gen 18544
gen 18545
gen 18546
mp 126 18471 18547
intro 18548
= 2351 1
spec 106 0 1777
= 3593 1
subst 18552 5 1 1777 14885
mp 18550 18551 18553
intro 18554
intro 18555
gen 18556
gen 18557
mp 111 18549 18558
intro 18559
= 2343 193
spec 100 51 1777
= 1 6
subst 18563 193 233 2365 17771
subst 2348 233 193 18564 2345
mp 18561 18562 18565
intro 18566
gen 18567
mp 103 18560 18568
intro 18569
spec 95 1 1777
spec 3 1 1777
mp 3 18571 18572
intro 18573
gen 18574
mp 98 18570 18575
intro 18576
= 2349 1
spec 90 0 1777
mp 18578 18579 2355
intro 18580
gen 18581
mp 93 18577 18582
intro 18583
* 69 193
* 5 193
* 17 18586
= 18585 18587
imp 84 18588
all 18589
* 59 0
* 5 2122
= 18591 18592
ind 84
* 69 0
= 18595 1
* 5 0
* 17 0
= 18598 70
= 1 18597
mul0 1
law 18601
refl 2122
law 18603
subst 18600 2122 0 18602 18604
refl 18597
law 18606
subst 18599 0 2122 18605 18607
= 1 18598
mul0 5
law 18610
subst 18609 18597 0 18611 18607
subst 16371 18597 18592 18608 18612
mul0 59
law 18614
subst 18596 0 18592 18613 18615
mp 18593 18594 18616
* 480 6
= 18618 1
+ 82 69
* 480 5
+ 18621 480
= 18622 1
+ 83 69
+ 15551 480
= 18625 1
+ 59 5
* 17 18627
+ 69 17
* 112 18629
= 18630 424
* 17 6
= 1 18632
mulS 5 1
law 18634
refl 18586
law 18636
subst 18633 18586 18627 18635 18637
refl 18628
law 18639
subst 18631 18627 18586 18638 18640
= 1 18630
+ 69 1
* 112 18643
+ 15551 424
= 18644 18645
spec 13267 59 13268
spec 18646 5 18647
subst 18642 18628 18624 18648 18640
subst 18626 18628 18587 18641 18649
= 18622 14667
refl 18620
law 18652
subst 18651 82 83 1777 18653
subst 18623 18624 18587 18650 18654
mulS 69 1
law 18656
subst 18619 18620 18587 18655 18657
intro 18658
gen 18659
mp 18590 18617 18660
gen 18661
gen 18662
mp 87 18584 18663
intro 18664
* 5994 5
= 18666 1
* 1 18
* 5 5994
= 18669 1
+ 14282 64
+ 13062 13084
= 18672 1
+ 70 64
+ 148 13084
+ 148 1
= 18675 18676
spec 66 1 1777
spec 65 5 18678
refl 18674
law 18680
subst 18677 64 59 18679 18681
+ 1 13084
= 18672 18683
spec 65 17 18678
refl 18671
law 18686
subst 18684 14282 70 18685 18687
subst 18673 18674 77 18682 18688
* 5 113
+ 13062 59
= 18690 18691
spec 73 17 12496
spec 18692 5 18693
subst 18670 18671 77 18689 18694
* 5994 1
* 1 5994
= 18696 18697
spec 66 18 1777
spec 18698 1 18699
subst 18667 18668 77 18695 18700
gen 18701
gen 18702
gen 18703
mp 81 18665 18704
intro 18705
* 17 17795
* 17 193
+ 69 18708
= 18707 18709
imp 72 18710
all 18711
* 5 2349
+ 59 18597
= 18713 18714
ind 72
* 17 2351
= 18717 1
= 69 1
+ 59 0
+ 69 0
= 18721 18643
refl 18720
law 18723
subst 18722 0 18597 18612 18724
= 1 18721
add0 59
law 18727
subst 18726 18720 59 18728 18724
subst 18719 18720 18714 18725 18729
= 18717 70
refl 18713
law 18732
subst 18731 2349 1 2355 18733
subst 18718 59 18714 18730 18734
mp 18715 18716 18735
* 112 17809
= 18737 1
* 17 9
s 18
* 112 18740
= 18741 1
+ 68 17
* 112 18
+ 18744 112
= 18745 1
+ 71 17
+ 480 148
+ 18748 112
= 18749 1
+ 70 17
+ 69 18751
+ 148 112
+ 480 18753
+ 480 1
= 18754 18755
* 112 6
= 1 18757
mulS 17 1
law 18759
refl 18708
law 18761
subst 18758 18708 18751 18760 18762
refl 18752
law 18764
subst 18756 18751 18708 18763 18765
+ 18748 1
+ 480 18676
= 18767 18768
+ 4223 5
+ 18770 1
+ 4223 8
= 18771 18772
all 18773
spec 23 69 1777
spec 18774 70 18775
spec 18769 17 18776
subst 18750 18752 18709 18766 18777
= 18745 3586
refl 18743
law 18780
subst 18779 68 71 1777 18781
subst 18746 18747 18709 18778 18782
mulS 17 8
law 18784
subst 18742 18743 18709 18783 18785
= 18737 424
addS 5 1
law 18788
refl 18707
law 18790
subst 18787 17795 9 18789 18791
subst 18738 18739 18709 18786 18792
intro 18793
gen 18794
mp 18712 18736 18795
gen 18796
gen 18797
mp 75 18706 18798
intro 18799
= 18586 16867
imp 65 18801
all 18802
= 2122 48
ind 65
= 18597 1
* 0 5
= 1 18807
spec 49 1 1777
refl 48
law 18810
subst 18808 48 0 18809 18811
subst 18806 0 48 18812 18602
mp 18804 18805 18813
= 18632 1
= 18629 1
+ 64 5
* 6 17
= 1 18818
spec 62 1 1777
spec 61 5 18820
refl 16867
law 18822
subst 18819 16867 18817 18821 18823
= 18629 42
refl 18627
law 18826
subst 18825 59 64 1777 18827
subst 18816 18817 16867 18824 18828
subst 18815 18627 16867 18829 18635
intro 18830
gen 18831
mp 18803 18814 18832
gen 18833
mp 67 18800 18834
intro 18835
* 6 193
+ 18586 193
= 18837 18838
imp 61 18839
all 18840
+ 2122 0
= 16989 18842
ind 61
= 16993 1
+ 18597 0
= 1 18846
add0 2122
law 18848
refl 18842
law 18850
subst 18847 18842 2122 18849 18851
subst 16371 2122 18842 18852 18605
subst 18845 0 18842 18853 16997
mp 18843 18844 18854
* 168 6
= 18856 1
+ 2110 168
= 18858 1
+ 60 6
+ 69 5
+ 18861 168
= 18862 1
+ 60 5
s 18864
+ 18861 17
s 18866
= 18867 1
+ 18627 1
s 18869
+ 18629 5
s 18871
= 18872 1
+ 18627 193
+ 18629 6
= 18875 17797
refl 18874
law 18877
subst 18876 18627 18586 18638 18878
= 1 18875
addS 18627 1
law 18881
subst 18880 18874 18870 18882 18878
subst 18873 18874 18838 18879 18883
= 18867 193
+ 18861 1
+ 18643 5
= 18886 18887
+ 574 1
+ 18755 5
= 18889 18890
all 18891
spec 29 59 1777
spec 18892 1 18893
spec 18888 5 18894
refl 18865
law 18896
subst 18885 18864 18869 18895 18897
subst 18868 18870 18838 18884 18898
addS 60 5
law 18900
subst 18863 18865 18838 18899 18901
= 18858 17801
subst 18903 58 60 1777 17115
subst 18859 18860 18838 18902 18904
mulS 6 1
law 18906
subst 18857 17113 18838 18905 18907
intro 18908
gen 18909
mp 18841 18855 18910
gen 18911
mp 63 18836 18912
intro 18913
* 51 193
= 18915 193
imp 56 18916
all 18917
* 51 0
= 18919 0
ind 56
mul0 51
law 18922
mp 18920 18921 18923
* 51 6
= 18925 1
+ 55 51
+ 218 51
= 18928 1
+ 55 0
s 18930
+ 218 0
s 18932
= 18933 1
s 55
= 219 193
refl 18935
law 18937
subst 18936 55 1 1777 18938
= 18933 193
add0 55
law 18941
refl 18931
law 18943
subst 18940 18930 55 18942 18944
subst 18934 18935 193 18939 18945
addS 55 0
law 18947
subst 18929 18931 193 18946 18948
mulS 51 1
law 18950
subst 18926 18927 193 18949 18951
intro 18952
gen 18953
mp 18918 18924 18954
mp 57 18914 18955
intro 18956
= 12442 1
+ 2122 1
+ 18597 5
= 18960 1
= 18960 13
refl 18959
law 18963
subst 18962 2122 0 18602 18964
subst 18961 2 1 18572 18965
mulS 1 0
law 18967
subst 18958 18959 1 18966 18968
gen 18969
mp 54 18957 18970
intro 18971
* 0 193
= 18973 0
imp 49 18974
all 18975
* 0 0
= 18977 0
ind 49
mul0 0
law 18980
mp 18978 18979 18981
* 0 6
= 18983 1
+ 48 0
+ 18807 0
= 18986 1
add0 48
law 18988
subst 18987 48 0 1777 18989
mulS 0 1
law 18991
subst 18984 18985 0 18990 18992
intro 18993
gen 18994
mp 18976 18982 18995
mp 50 18972 18996
intro 18997
= 113 25
imp 18999 5801
= 128 8
= 127 5
imp 19001 19002
all 19003
spec 40 17 1777
spec 19004 5 19005
spec 19000 1 19006
= 135 1
= 4189 1
spec 14 5 2344
subst 19009 13 8 19010 1777
subst 19008 42 8 19011 17889
mp 36 19007 19012
intro 19013
gen 19014
gen 19015
gen 19016
mp 47 18998 19017
intro 19018
+ 17 193
= 19020 17795
imp 19021 37
imp 38 19022
all 19023
= 2351 2349
imp 19025 104
ind 38
subst 18552 2349 1 2355 1777
subst 5147 2351 1 19028 17814
intro 19029
mp 19026 19027 19030
= 17852 9
inj 25 8
law 19033
+ 112 6
= 19035 1
subst 19036 17795 9 18789 1777
= 1 19035
addS 17 1
law 19039
refl 19020
law 19041
subst 19038 19020 17852 19040 19042
subst 17855 19020 9 19037 19043
mp 19032 19034 19044
mp 36 1777 19045
intro 19046
intro 19047
gen 19048
mp 19024 19031 19049
gen 19050
gen 19051
mp 41 19019 19052
intro 19053
+ 112 18
= 19055 1
+ 5994 5
= 19057 1
+ 9106 1
+ 17 112
+ 19060 1
= 19061 13128
spec 12350 17 12351
spec 19062 1 19063
= 19057 13
spec 3587 5 3588
refl 19
law 19067
subst 19065 18 9106 19066 19068
subst 19058 19059 31 19064 19069
= 1 19057
+ 5994 1
= 19072 13127
spec 3644 5 3645
spec 19073 1 19074
subst 19071 19 20 19075 19068
subst 19056 19 31 19070 19076
gen 19077
gen 19078
gen 19079
mp 35 19054 19080
intro 19081
+ 17 13
+ 135 17
= 1 19084
spec 3644 1 3645
spec 12349 5 19086
refl 26
law 19088
subst 19085 26 19083 19087 19089
= 19055 113
refl 20
law 19092
subst 19091 8 13 12648 19093
subst 19056 19083 26 19090 19094
subst 19058 20 26 19095 19075
gen 19096
gen 19097
gen 19098
mp 30 19082 19099
intro 19100
+ 18 193
+ 17 17795
= 19102 19103
imp 21 19104
all 19105
+ 8 0
+ 5 2349
= 19107 19108
ind 21
+ 18 0
= 19111 1
= 18 25
= 1 2351
refl 2349
law 19115
subst 19114 2349 1 2355 19116
refl 8
law 19118
subst 19113 1 2349 19117 19119
add0 8
law 19121
subst 19112 8 19108 19120 19122
mp 19109 19110 19123
+ 5994 6
= 19125 1
s 19
s 19057
= 19128 1
s 20
s 19055
= 19131 1
+ 17 9
+ 112 18740
= 19134 113
= 1 17809
subst 19136 17795 9 18789 17825
refl 19133
law 19138
subst 19135 9 17795 19137 19139
= 1 19134
addS 17 8
law 19142
subst 19141 19133 19130 19143 19139
subst 19132 19133 19103 19140 19144
= 19128 193
refl 19127
law 19147
subst 19146 19 20 1777 19148
subst 19129 19130 19103 19145 19149
addS 18 1
law 19151
subst 19126 19127 19103 19150 19152
intro 19153
gen 19154
mp 19106 19124 19155
gen 19156
gen 19157
mp 24 19101 19158
intro 19159
= 17795 14857
imp 14 19161
all 19162
= 2349 2
ind 14
+ 0 5
= 1 19166
refl 2
law 19168
subst 19167 2 1 18572 19169
subst 18550 1 2 19170 2355
mp 19164 19165 19171
= 18740 1
s 13
= 1 14860
spec 11 1 1777
spec 10 5 19176
subst 19175 14857 19174 19177 14905
= 18740 193
refl 9
law 19180
subst 19179 8 13 1777 19181
subst 19173 19174 14857 19178 19182
subst 17810 9 14857 19183 18789
intro 19184
gen 19185
mp 19163 19172 19186
gen 19187
mp 16 19160 19188
intro 19189
+ 6 193
s 17795
= 19191 19192
imp 10 19193
all 19194
+ 193 0
= 19196 2350
ind 10
+ 6 0
= 19199 1
subst 17746 1 2349 19117 17771
add0 193
law 19202
subst 19200 193 2350 19201 19203
mp 19197 19198 19204
+ 168 6
= 19206 1
s 7
s 14863
= 19209 1
s 9
s 18740
= 19212 193
refl 19211
law 19214
subst 19213 9 17795 19137 19215
= 19209 193
refl 19208
law 19218
subst 19217 7 9 1777 19219
subst 19210 19211 19192 19216 19220
addS 6 1
law 19222
subst 19207 19208 19192 19221 19223
intro 19224
gen 19225
mp 19195 19205 19226
gen 19227
mp 12 19190 19228
intro 19229
+ 0 193
= 19231 193
imp 3 19232
all 19233
+ 0 0
= 19235 0
ind 3
add0 0
law 19238
mp 19236 19237 19239
+ 0 6
= 19241 1
s 2
s 19166
= 19244 193
refl 19243
law 19246
subst 19245 2 1 1777 19247
addS 0 1
law 19249
subst 19242 19243 193 19248 19250
intro 19251
gen 19252
mp 19234 19240 19253
mp 4 19230 19254"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 2 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n4) * (n5 + n6))) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + ((Nat.succ n4) * (n5 + n6)))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, (((∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n1) = (Nat.succ n2)))))) → ((∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n1))))))) → False)) → False)) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n4) * (n5 + n6))) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + ((Nat.succ n4) * (n5 + n6)))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))))) ∧ (∀ n0 : Nat, ((∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4))) + n2))))))))) → (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n1) = (Nat.succ n2)))))) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0)))) * n4))) + n2))))))))) → (n2 = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n0))) * n1)))))))))) :=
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
