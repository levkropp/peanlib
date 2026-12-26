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
= 42 0
imp 43 9
all 44
imp 45 9
s 13
+ 47 3
v n4
* 40 49
s 50
= 48 51
imp 52 9
all 53
imp 54 9
v n5
* 3 51
+ 57 13
= 56 58
imp 59 9
all 60
imp 61 9
imp 62 9
imp 55 63
imp 64 9
s 5
+ 66 3
* 41 49
s 68
= 67 69
imp 70 9
all 71
imp 72 9
* 3 69
+ 74 5
= 56 75
imp 76 9
all 77
imp 78 9
imp 79 9
imp 73 80
imp 81 9
+ 13 5
* 40 83
s 84
+ 85 3
s 41
* 87 49
s 88
= 86 89
imp 90 9
all 91
imp 92 9
* 3 89
+ 94 84
= 56 95
imp 96 9
all 97
imp 98 9
imp 99 9
imp 93 100
imp 101 9
imp 82 102
imp 65 103
imp 46 104
all 105
all 106
all 107
imp 22 9
imp 108 109
imp 110 9
imp 111 9
imp 38 112
imp 113 9
imp 114 9
imp 22 115
imp 116 9
imp 117 9
all 118
imp 119 9
imp 120 9
all 121
imp 122 9
= 42 1
imp 124 9
all 125
imp 126 9
imp 127 104
all 128
all 129
all 130
imp 38 9
imp 131 132
imp 133 9
imp 134 9
imp 38 135
imp 136 9
imp 137 9
imp 22 138
imp 139 9
imp 140 9
all 141
imp 142 9
imp 143 9
all 144
imp 145 9
v n7
= 42 147
imp 148 9
all 149
imp 150 9
imp 151 104
all 152
all 153
all 154
+ 40 3
s 49
* 157 5
s 158
= 156 159
imp 160 9
all 161
imp 162 9
* 3 159
+ 164 39
= 13 165
imp 166 9
all 167
imp 168 9
imp 169 9
imp 163 170
imp 171 9
imp 172 9
imp 155 173
imp 174 9
imp 175 9
imp 38 176
imp 177 9
imp 178 9
imp 22 179
imp 180 9
imp 181 9
all 182
imp 183 9
imp 184 9
all 185
imp 186 9
imp 187 9
all 188
imp 189 9
all 190
= 156 7
imp 192 9
all 193
imp 194 9
+ 14 39
= 13 196
imp 197 9
all 198
imp 199 9
imp 200 9
imp 195 201
imp 202 9
imp 203 9
imp 108 204
imp 205 9
imp 206 9
imp 38 207
imp 208 9
imp 209 9
imp 22 210
imp 211 9
imp 212 9
all 213
imp 214 9
imp 215 9
all 216
imp 217 9
= 3 1
imp 218 219
all 220
= 156 25
imp 222 9
all 223
imp 224 9
+ 30 39
= 13 226
imp 227 9
all 228
imp 229 9
imp 230 9
imp 225 231
imp 232 9
imp 233 9
imp 131 234
imp 235 9
imp 236 9
imp 38 237
imp 238 9
imp 239 9
imp 22 240
imp 241 9
imp 242 9
all 243
imp 244 9
imp 245 9
all 246
imp 247 9
= 3 0
imp 248 249
all 250
v n8
= 42 252
imp 253 9
all 254
imp 255 9
imp 256 104
all 257
all 258
all 259
+ 157 3
s 56
* 262 5
s 263
= 261 264
imp 265 9
all 266
imp 267 9
* 3 264
+ 269 49
= 13 270
imp 271 9
all 272
imp 273 9
imp 274 9
imp 268 275
imp 276 9
imp 277 9
imp 260 278
imp 279 9
imp 280 9
imp 38 281
imp 282 9
imp 283 9
imp 22 284
imp 285 9
imp 286 9
all 287
imp 288 9
imp 289 9
all 290
imp 291 9
= 156 264
imp 293 9
all 294
imp 295 9
+ 269 39
= 13 297
imp 298 9
all 299
imp 300 9
imp 301 9
imp 296 302
imp 303 9
imp 304 9
imp 260 305
imp 306 9
imp 307 9
imp 38 308
imp 309 9
imp 310 9
imp 22 311
imp 312 9
imp 313 9
all 314
imp 315 9
imp 316 9
all 317
imp 318 9
= 5 3
imp 319 320
imp 292 321
all 322
all 323
all 324
s 252
= 42 326
imp 327 9
all 328
imp 329 9
imp 330 104
all 331
all 332
all 333
s 262
* 335 5
s 336
= 156 337
imp 338 9
all 339
imp 340 9
* 3 337
+ 342 39
= 13 343
imp 344 9
all 345
imp 346 9
imp 347 9
imp 341 348
imp 349 9
imp 350 9
imp 334 351
imp 352 9
imp 353 9
imp 38 354
imp 355 9
imp 356 9
imp 22 357
imp 358 9
imp 359 9
all 360
imp 361 9
imp 362 9
all 363
imp 364 9
s 326
= 42 366
imp 367 9
all 368
imp 369 9
imp 370 104
all 371
all 372
all 373
+ 49 39
* 262 375
s 376
+ 377 3
s 335
* 379 5
s 380
= 378 381
imp 382 9
all 383
imp 384 9
* 3 381
+ 386 376
= 13 387
imp 388 9
all 389
imp 390 9
imp 391 9
imp 385 392
imp 393 9
imp 394 9
imp 374 395
imp 396 9
imp 397 9
imp 38 398
imp 399 9
imp 400 9
imp 22 401
imp 402 9
imp 403 9
all 404
imp 405 9
imp 406 9
all 407
imp 408 9
imp 365 409
imp 292 410
all 411
all 412
all 413
v n9
= 42 415
imp 416 9
all 417
imp 418 9
imp 419 104
all 420
all 421
all 422
+ 262 3
v n6
s 425
* 426 5
s 427
= 424 428
imp 429 9
all 430
imp 431 9
* 3 428
+ 433 56
= 13 434
imp 435 9
all 436
imp 437 9
imp 438 9
imp 432 439
imp 440 9
imp 441 9
imp 423 442
imp 443 9
imp 444 9
imp 38 445
imp 446 9
imp 447 9
imp 22 448
imp 449 9
imp 450 9
all 451
imp 452 9
imp 453 9
all 454
imp 455 9
s 415
= 42 457
imp 458 9
all 459
imp 460 9
imp 461 104
all 462
all 463
all 464
s 426
* 466 5
s 467
= 261 468
imp 469 9
all 470
imp 471 9
* 3 468
+ 473 49
= 13 474
imp 475 9
all 476
imp 477 9
imp 478 9
imp 472 479
imp 480 9
imp 481 9
imp 465 482
imp 483 9
imp 484 9
imp 38 485
imp 486 9
imp 487 9
imp 22 488
imp 489 9
imp 490 9
all 491
imp 492 9
imp 493 9
all 494
imp 495 9
s 457
= 42 497
imp 498 9
all 499
imp 500 9
imp 501 104
all 502
all 503
all 504
s 466
* 506 5
s 507
= 156 508
imp 509 9
all 510
imp 511 9
* 3 508
+ 513 39
= 13 514
imp 515 9
all 516
imp 517 9
imp 518 9
imp 512 519
imp 520 9
imp 521 9
imp 505 522
imp 523 9
imp 524 9
imp 38 525
imp 526 9
imp 527 9
imp 22 528
imp 529 9
imp 530 9
all 531
imp 532 9
imp 533 9
all 534
imp 535 9
= 3 84
imp 536 537
imp 496 538
imp 456 539
all 540
all 541
all 542
all 543
imp 544 9
imp 414 545
imp 546 9
imp 547 9
imp 325 548
imp 549 9
imp 550 9
imp 251 551
imp 552 9
imp 553 9
imp 221 554
imp 555 9
imp 556 9
imp 191 557
imp 558 9
imp 559 9
imp 146 560
imp 561 9
imp 562 9
imp 123 563
imp 564 9"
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
imp 1476 89
imp 1373 1477
imp 1478 89
imp 1479 89
imp 1337 1480
imp 1481 89
imp 1482 89
imp 1096 1483
imp 1484 89
imp 1485 89
imp 1067 1486
imp 1487 89
imp 1488 89
imp 1037 1489
imp 1490 89
imp 1491 89
imp 354 1492
imp 1493 89
hyp
mp 326 1495 1495
mp 354 1495 1495
mp 1037 1495 1495
mp 1067 1495 1495
mp 1096 1495 1495
mp 1337 1495 1495
mp 1373 1495 1495
mp 1476 1502 1495
intro 1503
mp 1479 1501 1504
intro 1505
mp 1482 1500 1506
intro 1507
mp 1485 1499 1508
intro 1509
mp 1488 1498 1510
intro 1511
mp 1491 1497 1512
intro 1513
mp 1494 1496 1514
intro 1515
intro 1516
+ 262 127
* 1145 1518
s 1519
+ 1520 1
= 1521 1440
imp 1522 89
all 1523
imp 1524 89
+ 1445 1519
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1525 1531
imp 1532 89
imp 1533 89
imp 1437 1534
imp 1535 89
imp 1536 89
imp 248 1537
imp 1538 89
imp 1539 89
imp 232 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
v n10
s 1549
s 1550
= 251 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 307
all 1556
all 1557
all 1558
s 1097
* 1560 5
s 1561
= 678 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 127
= 17 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 89
imp 1559 1576
imp 1577 89
imp 1578 89
imp 248 1579
imp 1580 89
imp 1581 89
imp 232 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
= 781 1562
imp 1591 89
all 1592
imp 1593 89
+ 1567 112
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1594 1600
imp 1601 89
imp 1602 89
imp 1559 1603
imp 1604 89
imp 1605 89
imp 248 1606
imp 1607 89
imp 1608 89
imp 232 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 104
imp 1590 1618
v n11
s 1620
s 1621
= 251 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 307
all 1627
all 1628
all 1629
s 953
* 1631 5
s 1632
= 678 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 127
= 17 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
imp 1646 89
imp 1630 1647
imp 1648 89
imp 1649 89
imp 248 1650
imp 1651 89
imp 1652 89
imp 232 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
= 781 1633
imp 1662 89
all 1663
imp 1664 89
+ 1638 112
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
imp 1673 89
imp 1630 1674
imp 1675 89
imp 1676 89
imp 248 1677
imp 1678 89
imp 1679 89
imp 232 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 104
imp 1661 1689
all 1690
spec 1263 250 1495
spec 1691 1 1692
spec 1619 287 1693
mp 1468 1694 1495
= 251 1549
imp 1696 89
all 1697
imp 1698 89
imp 1699 307
all 1700
all 1701
all 1702
+ 1145 1
* 874 5
s 1705
= 1704 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 628
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
imp 1703 1720
imp 1721 89
imp 1722 89
imp 248 1723
imp 1724 89
imp 1725 89
imp 232 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
= 251 1550
imp 1735 89
all 1736
imp 1737 89
imp 1738 307
all 1739
all 1740
all 1741
* 1097 5
s 1743
= 781 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 112
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
imp 1757 89
imp 1742 1758
imp 1759 89
imp 1760 89
imp 248 1761
imp 1762 89
imp 1763 89
imp 232 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
+ 628 112
* 874 1773
s 1774
+ 1775 1
= 1776 1562
imp 1777 89
all 1778
imp 1779 89
+ 1567 1774
= 17 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1780 1786
imp 1787 89
imp 1788 89
imp 1559 1789
imp 1790 89
imp 1791 89
imp 248 1792
imp 1793 89
imp 1794 89
imp 232 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1772 1803
imp 1734 1804
= 251 1620
imp 1806 89
all 1807
imp 1808 89
imp 1809 307
all 1810
all 1811
all 1812
* 952 5
s 1814
= 678 1815
imp 1816 89
all 1817
imp 1818 89
* 1 1815
+ 1820 127
= 17 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1819 1826
imp 1827 89
imp 1828 89
imp 1813 1829
imp 1830 89
imp 1831 89
imp 248 1832
imp 1833 89
imp 1834 89
imp 232 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
= 251 1621
imp 1844 89
all 1845
imp 1846 89
imp 1847 307
all 1848
all 1849
all 1850
* 953 5
s 1852
= 781 1853
imp 1854 89
all 1855
imp 1856 89
* 1 1853
+ 1858 112
= 17 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
imp 1866 89
imp 1851 1867
imp 1868 89
imp 1869 89
imp 248 1870
imp 1871 89
imp 1872 89
imp 232 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
* 952 1338
s 1882
+ 1883 1
= 1884 1633
imp 1885 89
all 1886
imp 1887 89
+ 1638 1882
= 17 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1888 1894
imp 1895 89
imp 1896 89
imp 1630 1897
imp 1898 89
imp 1899 89
imp 248 1900
imp 1901 89
imp 1902 89
imp 232 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1881 1911
imp 1843 1912
all 1913
spec 1372 112 1495
spec 1914 17 1915
spec 1805 5 1916
mp 1401 1917 1495
mp 1428 1918 1495
mp 1548 1695 1919
intro 1920
intro 1921
intro 1922
gen 1923
gen 1924
gen 1925
gen 1926
mp 1476 1517 1927
intro 1928
= 781 1147
imp 1930 89
all 1931
imp 1932 89
+ 1152 112
= 17 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1933 1939
imp 1940 89
imp 1941 89
imp 1144 1942
imp 1943 89
imp 1944 89
imp 248 1945
imp 1946 89
imp 1947 89
imp 232 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
* 1145 962
s 1957
+ 1958 1
= 1959 1440
imp 1960 89
all 1961
imp 1962 89
+ 1445 1957
= 17 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1963 1969
imp 1970 89
imp 1971 89
imp 1437 1972
imp 1973 89
imp 1974 89
imp 248 1975
imp 1976 89
imp 1977 89
imp 232 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1956 1987
imp 1988 89
imp 1989 89
all 1990
= 781 1706
imp 1992 89
all 1993
imp 1994 89
+ 1711 112
= 17 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1995 2001
imp 2002 89
imp 2003 89
imp 1703 2004
imp 2005 89
imp 2006 89
imp 248 2007
imp 2008 89
imp 2009 89
imp 232 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
* 874 962
s 2019
+ 2020 1
= 2021 1562
imp 2022 89
all 2023
imp 2024 89
+ 1567 2019
= 17 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
imp 2033 89
imp 1559 2034
imp 2035 89
imp 2036 89
imp 248 2037
imp 2038 89
imp 2039 89
imp 232 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2018 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 1215 2054
spec 1005 17 1495
spec 2055 1 2056
mp 1328 2057 1495
+ 112 262
* 874 2059
s 2060
+ 2061 1
= 2062 1562
imp 2063 89
all 2064
imp 2065 89
+ 1567 2060
= 17 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2066 2072
imp 2073 89
imp 2074 89
imp 1559 2075
imp 2076 89
imp 2077 89
imp 248 2078
imp 2079 89
imp 2080 89
imp 232 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
= 678 1706
imp 2090 89
all 2091
imp 2092 89
+ 1711 127
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
imp 2101 89
imp 1703 2102
imp 2103 89
imp 2104 89
imp 248 2105
imp 2106 89
imp 2107 89
imp 232 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2018 104
imp 2116 2117
= 781 1815
imp 2119 89
all 2120
imp 2121 89
+ 1820 112
= 17 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
imp 2130 89
imp 1813 2131
imp 2132 89
imp 2133 89
imp 248 2134
imp 2135 89
imp 2136 89
imp 232 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 104
imp 1843 2146
all 2147
spec 1263 112 1495
spec 2148 1 2149
spec 2118 17 2150
mp 1956 1495 1495
intro 2152
intro 2153
mp 1988 1495 2154
intro 2155
dne 2156
mp 1956 2151 2157
mp 1401 2158 1495
mp 1986 1495 1495
intro 2160
intro 2161
mp 1988 1495 2162
intro 2163
dne 2164
subst 2089 1 17 2159 2165
mp 1548 1495 2166
intro 2167
gen 2168
mp 1991 2058 2169
intro 2170
dne 2171
intro 2172
intro 2173
gen 2174
gen 2175
gen 2176
mp 1373 1929 2177
intro 2178
spec 1335 1 1495
mp 1263 1495 1495
intro 2181
intro 2182
mp 1334 2180 2183
intro 2184
dne 2185
gen 2186
mp 1337 2179 2187
intro 2188
= 678 969
imp 2190 89
all 2191
imp 2192 89
+ 974 127
= 17 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2193 2199
imp 2200 89
imp 2201 89
imp 961 2202
imp 2203 89
imp 2204 89
imp 248 2205
imp 2206 89
imp 2207 89
imp 232 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
= 781 969
imp 2217 89
all 2218
imp 2219 89
+ 974 112
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 2228 89
imp 961 2229
imp 2230 89
imp 2231 89
imp 248 2232
imp 2233 89
imp 2234 89
imp 232 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 104
imp 2216 2244
all 2245
all 2246
imp 2247 89
imp 1332 2248
imp 2249 89
imp 1335 2250
all 2251
= 678 219
imp 2253 89
all 2254
imp 2255 89
+ 224 127
= 17 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 2264 89
imp 311 2265
imp 2266 89
imp 2267 89
imp 248 2268
imp 2269 89
imp 2270 89
imp 232 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 1064 104
imp 2279 2280
all 2281
all 2282
= 678 235
imp 2284 89
all 2285
imp 2286 89
+ 240 127
= 17 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2287 2293
imp 2294 89
imp 2295 89
imp 339 2296
imp 2297 89
imp 2298 89
imp 248 2299
imp 2300 89
imp 2301 89
imp 232 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 1094 104
imp 2310 2311
all 2312
all 2313
imp 2314 89
imp 2283 2315
imp 2316 89
ind 1335
= 17 1
= 1 5
spec 1066 1 1495
mp 1064 2321 1495
refl 1
law 2323
subst 2320 1 51 2322 2324
spec 1066 5 1495
mp 2279 2326 1495
subst 2319 51 1 2325 2327
intro 2328
intro 2329
gen 2330
gen 2331
mp 2283 1495 2332
spec 1095 1 1495
mp 1094 2334 1495
subst 2320 1 0 2335 2324
spec 1095 5 1495
mp 2310 2337 1495
subst 2319 0 1 2336 2338
intro 2339
intro 2340
gen 2341
gen 2342
mp 2314 2333 2343
intro 2344
mp 2317 2318 2345
mp 1332 1495 1495
intro 2347
intro 2348
mp 1334 1495 2349
intro 2350
dne 2351
mp 1332 1495 2352
* 677 8
= 112 2354
imp 2355 89
imp 1772 2356
imp 2357 89
imp 2358 89
imp 2116 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
* 679 8
= 17 2367
imp 2368 89
imp 1881 2369
imp 2370 89
imp 2371 89
imp 1843 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 1468 2380
spec 1231 17 1495
spec 2381 5 2382
mp 2216 2383 1495
= 112 17
v n12
= 251 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 307
all 2391
all 2392
all 2393
* 1176 5
s 2395
= 678 2396
imp 2397 89
all 2398
imp 2399 89
* 1 2396
+ 2401 127
= 17 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2400 2407
imp 2408 89
imp 2409 89
imp 2394 2410
imp 2411 89
imp 2412 89
imp 248 2413
imp 2414 89
imp 2415 89
imp 232 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
s 2386
= 251 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 307
all 2430
all 2431
all 2432
* 1429 5
s 2434
= 781 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 112
= 17 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
imp 2448 89
imp 2433 2449
imp 2450 89
imp 2451 89
imp 248 2452
imp 2453 89
imp 2454 89
imp 232 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
* 1145 8
= 127 2464
imp 2465 89
imp 2463 2466
imp 2467 89
imp 2468 89
imp 2424 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
= 1374 1562
imp 2477 89
all 2478
imp 2479 89
+ 1567 262
= 17 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
imp 2488 89
imp 1559 2489
imp 2490 89
imp 2491 89
imp 248 2492
imp 2493 89
imp 2494 89
imp 232 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
v n13
= 251 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 307
all 2509
all 2510
all 2511
* 1550 5
s 2513
= 678 2514
imp 2515 89
all 2516
imp 2517 89
* 1 2514
+ 2519 127
= 17 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2518 2525
imp 2526 89
imp 2527 89
imp 2512 2528
imp 2529 89
imp 2530 89
imp 248 2531
imp 2532 89
imp 2533 89
imp 232 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
s 2504
= 251 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 307
all 2548
all 2549
all 2550
* 1551 5
s 2552
= 781 2553
imp 2554 89
all 2555
imp 2556 89
* 1 2553
+ 2558 112
= 17 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2557 2564
imp 2565 89
imp 2566 89
imp 2551 2567
imp 2568 89
imp 2569 89
imp 248 2570
imp 2571 89
imp 2572 89
imp 232 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
* 874 8
= 17 2582
imp 2583 89
imp 2581 2584
imp 2585 89
imp 2586 89
imp 2542 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 1688 2595
spec 1231 127 1495
spec 2596 17 2597
mp 2503 2598 1495
= 127 112
= 262 127
= 628 1
+ 112 17
* 1145 2603
* 874 1338
= 2605 1
= 1 262
refl 127
law 2608
subst 2607 127 2464 1495 2609
+ 1 112
* 874 2611
* 874 18
= 2612 2613
= 1 127
= 1704 2396
imp 2616 89
all 2617
imp 2618 89
+ 2401 628
= 17 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2619 2625
imp 2626 89
imp 2627 89
imp 2394 2628
imp 2629 89
imp 2630 89
imp 248 2631
imp 2632 89
imp 2633 89
imp 232 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
+ 874 1
= 2643 2514
imp 2644 89
all 2645
imp 2646 89
+ 2519 635
= 17 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
imp 2655 89
imp 2512 2656
imp 2657 89
imp 2658 89
imp 248 2659
imp 2660 89
imp 2661 89
imp 232 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
= 781 2514
imp 2671 89
all 2672
imp 2673 89
+ 2519 112
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2682 89
imp 2512 2683
imp 2684 89
imp 2685 89
imp 248 2686
imp 2687 89
imp 2688 89
imp 232 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
= 127 1
imp 2697 2698
imp 2670 2699
v n14
= 251 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 307
all 2706
all 2707
all 2708
* 1621 5
s 2710
= 678 2711
imp 2712 89
all 2713
imp 2714 89
* 1 2711
+ 2716 127
= 17 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2715 2722
imp 2723 89
imp 2724 89
imp 2709 2725
imp 2726 89
imp 2727 89
imp 248 2728
imp 2729 89
imp 2730 89
imp 232 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
= 781 2711
imp 2740 89
all 2741
imp 2742 89
+ 2716 112
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2743 2749
imp 2750 89
imp 2751 89
imp 2709 2752
imp 2753 89
imp 2754 89
imp 248 2755
imp 2756 89
imp 2757 89
imp 232 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 104
imp 2739 2767
all 2768
all 2769
s 2701
= 251 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 307
all 2776
all 2777
all 2778
* 1622 5
s 2780
= 678 2781
imp 2782 89
all 2783
imp 2784 89
* 1 2781
+ 2786 127
= 17 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2785 2792
imp 2793 89
imp 2794 89
imp 2779 2795
imp 2796 89
imp 2797 89
imp 248 2798
imp 2799 89
imp 2800 89
imp 232 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
= 781 2781
imp 2810 89
all 2811
imp 2812 89
+ 2786 112
= 17 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2813 2819
imp 2820 89
imp 2821 89
imp 2779 2822
imp 2823 89
imp 2824 89
imp 248 2825
imp 2826 89
imp 2827 89
imp 232 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 104
imp 2809 2837
all 2838
all 2839
imp 2840 89
imp 2770 2841
mp 2770 1495 1495
intro 2843
intro 2844
mp 2842 1495 2845
intro 2846
dne 2847
spec 2769 112 2848
spec 2700 5 2849
mp 2642 2850 1495
mp 2424 2851 1495
refl 112
law 2853
subst 2615 112 5 2852 2854
* 874 25
= 2856 2613
= 1 112
= 1374 2435
imp 2859 89
all 2860
imp 2861 89
+ 2440 262
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2862 2868
imp 2869 89
imp 2870 89
imp 2433 2871
imp 2872 89
imp 2873 89
imp 248 2874
imp 2875 89
imp 2876 89
imp 232 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
= 1704 2553
imp 2886 89
all 2887
imp 2888 89
+ 2558 628
= 17 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2889 2895
imp 2896 89
imp 2897 89
imp 2551 2898
imp 2899 89
imp 2900 89
imp 248 2901
imp 2902 89
imp 2903 89
imp 232 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
= 112 1
imp 2581 2913
imp 2912 2914
mp 2840 1495 1495
intro 2916
intro 2917
mp 2842 1495 2918
intro 2919
dne 2920
spec 2839 17 2921
spec 2915 1 2922
mp 2885 2923 1495
mp 2463 2924 1495
refl 17
law 2926
subst 2858 17 1 2925 2927
refl 2464
law 2929
subst 2857 1 17 2928 2930
subst 2614 5 112 2855 2931
subst 2606 2464 127 2610 2932
subst 2602 2604 127 2933 1495
intro 2934
mp 2465 1495 1495
intro 2936
intro 2937
mp 2467 1495 2938
intro 2939
dne 2940
mp 2465 2935 2941
intro 2942
mp 2463 1495 1495
intro 2944
intro 2945
mp 2467 1495 2946
intro 2947
dne 2948
mp 2463 2943 2949
intro 2950
mp 2468 1495 1495
intro 2952
intro 2953
mp 2470 1495 2954
intro 2955
dne 2956
mp 2468 2951 2957
intro 2958
mp 2424 1495 1495
intro 2960
intro 2961
mp 2470 1495 2962
intro 2963
dne 2964
mp 2424 2959 2965
intro 2966
mp 2471 2967 1495
mp 2601 1495 2968
intro 2969
gen 2970
mp 2473 1495 2971
intro 2972
dne 2973
mp 2600 1495 2974
intro 2975
gen 2976
mp 2476 2599 2977
intro 2978
dne 2979
intro 2980
mp 2355 1495 1495
intro 2982
intro 2983
mp 2357 1495 2984
intro 2985
dne 2986
mp 2355 2981 2987
intro 2988
mp 1772 1495 1495
intro 2990
intro 2991
mp 2357 1495 2992
intro 2993
dne 2994
mp 1772 2989 2995
intro 2996
mp 2358 1495 1495
intro 2998
intro 2999
mp 2360 1495 3000
intro 3001
dne 3002
mp 2358 2997 3003
intro 3004
mp 2116 1495 1495
intro 3006
intro 3007
mp 2360 1495 3008
intro 3009
dne 3010
mp 2116 3005 3011
intro 3012
mp 2361 3013 1495
mp 2385 1495 3014
intro 3015
gen 3016
mp 2363 1495 3017
intro 3018
dne 3019
mp 37 1495 3020
intro 3021
gen 3022
mp 2366 2384 3023
intro 3024
dne 3025
intro 3026
intro 3027
gen 3028
gen 3029
mp 2247 2353 3030
intro 3031
intro 3032
gen 3033
mp 2252 2346 3034
mp 1336 2189 3035
intro 3036
imp 2366 89
= 127 2367
imp 3039 89
imp 1881 3040
imp 3041 89
imp 3042 89
imp 1843 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
* 679 17
s 3052
= 7 3053
imp 3054 89
all 3055
imp 3056 89
* 1 3053
+ 3058 5
= 112 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
imp 3066 89
all 3067
= 262 389
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 378 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
all 3078
spec 406 5 1495
spec 3079 1 3080
spec 404 112 3081
= 262 2464
imp 3083 89
imp 2463 3084
imp 3085 89
imp 3086 89
imp 2424 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
* 1185 112
s 3096
= 7 3097
imp 3098 89
all 3099
imp 3100 89
* 1 3097
+ 3102 5
= 127 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3101 3108
imp 3109 89
imp 3110 89
all 3111
imp 863 89
all 3113
imp 3114 89
= 628 389
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 378 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
all 3125
spec 406 17 1495
spec 3126 5 3127
spec 3115 677 3128
= 628 2582
imp 3130 89
imp 2581 3131
imp 3132 89
imp 3133 89
imp 2542 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
= 1374 2396
imp 3143 89
all 3144
imp 3145 89
+ 2401 262
= 17 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3146 3152
imp 3153 89
imp 3154 89
imp 2394 3155
imp 3156 89
imp 3157 89
imp 248 3158
imp 3159 89
imp 3160 89
imp 232 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
* 1145 25
= 262 3170
imp 3171 89
imp 2463 3172
imp 3173 89
imp 3174 89
imp 3169 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
spec 3140 5 1495
spec 3178 1 1495
= 262 225
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 223 3187
imp 3188 89
= 262 241
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 239 3194
imp 3195 89
= 806 264
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 261 3201
imp 3202 89
= 806 279
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 277 3208
imp 3209 89
= 806 298
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 296 3215
imp 3216 89
imp 3210 3217
imp 3203 3218
imp 1699 3219
all 3220
all 3221
all 3222
= 262 1996
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 1995 3228
imp 3229 89
imp 3230 89
imp 3223 3231
imp 3232 89
imp 3233 89
imp 3196 3234
imp 3235 89
imp 3236 89
imp 3189 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
spec 1841 112 1495
* 51 112
s 3244
= 217 3245
imp 3246 89
all 3247
imp 3248 89
* 1 3245
+ 3250 51
= 127 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
* 216 112
s 3259
= 233 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 0
= 127 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
* 249 628
s 3274
= 169 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 17
= 635 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
* 250 628
s 3289
= 7 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 5
= 635 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
* 290 628
s 3304
= 289 3305
imp 3306 89
all 3307
imp 3308 89
* 1 3305
+ 3310 287
= 635 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3309 3316
imp 3317 89
imp 3303 3318
imp 3288 3319
imp 1140 3320
all 3321
all 3322
all 3323
* 1145 112
s 3325
= 169 3326
imp 3327 89
all 3328
imp 3329 89
* 1 3326
+ 3331 17
= 127 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3330 3337
imp 3338 89
imp 3339 89
imp 3324 3340
imp 3341 89
imp 3342 89
imp 3273 3343
imp 3344 89
imp 3345 89
imp 3258 3346
imp 3347 89
spec 3240 17 1495
mp 3258 1495 1495
mp 3273 1495 1495
+ 883 1
= 3352 1551
imp 3353 89
all 3354
imp 3355 89
* 677 635
s 3357
= 781 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 112
= 806 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
* 883 635
s 3372
= 7 3373
imp 3374 89
all 3375
imp 3376 89
* 1 3373
+ 3378 5
= 806 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3377 3384
imp 3385 89
* 677 135
s 3387
+ 3388 1
* 1106 635
s 3390
= 3389 3391
imp 3392 89
all 3393
imp 3394 89
* 1 3391
+ 3396 3387
= 806 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3395 3402
imp 3403 89
imp 3386 3404
imp 3371 3405
imp 3356 3406
+ 966 1
= 3408 1622
imp 3409 89
all 3410
imp 3411 89
* 679 806
s 3413
= 169 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 17
= 839 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
* 966 806
s 3428
= 7 3429
imp 3430 89
all 3431
imp 3432 89
* 1 3429
+ 3434 5
= 839 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3433 3440
imp 3441 89
* 679 18
s 3443
+ 3444 1
* 967 806
s 3446
= 3445 3447
imp 3448 89
all 3449
imp 3450 89
* 1 3447
+ 3452 3443
= 839 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3451 3458
imp 3459 89
imp 3442 3460
imp 3427 3461
imp 3412 3462
all 3463
s 2425
= 251 3465
imp 3466 89
all 3467
imp 3468 89
* 249 839
s 3470
= 169 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 17
= 1549 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
* 250 839
s 3485
= 7 3486
imp 3487 89
all 3488
imp 3489 89
* 1 3486
+ 3491 5
= 1549 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3490 3497
imp 3498 89
* 290 839
s 3500
= 289 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 287
= 1549 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
imp 3499 3514
imp 3484 3515
imp 3469 3516
all 3517
all 3518
spec 3519 17 1495
spec 3464 5 3520
spec 3407 1 3521
+ 839 1
= 3523 1429
imp 3524 89
all 3525
imp 3526 89
= 3352 1549
imp 3528 89
all 3529
imp 3530 89
+ 1549 1
= 3532 5
imp 3533 89
all 3534
imp 3535 89
= 3352 5
imp 3537 89
all 3538
imp 3539 89
imp 3536 3540
imp 3531 3541
= 3408 17
imp 3543 89
all 3544
imp 3545 89
= 3408 5
imp 3547 89
all 3548
imp 3549 89
imp 108 3550
imp 3546 3551
all 3552
s 168
spec 125 3554 1495
spec 3553 806 3555
spec 3542 953 3556
mp 1140 3557 1495
+ 1176 1
= 3559 1429
imp 3560 89
all 3561
imp 3562 89
= 3523 1176
imp 3564 89
all 3565
imp 3566 89
= 3532 1550
imp 3568 89
all 3569
imp 3570 89
+ 1550 1
= 3572 5
imp 3573 89
all 3574
imp 3575 89
imp 3576 3536
imp 3571 3577
+ 1620 1
= 3579 17
imp 3580 89
all 3581
imp 3582 89
= 3579 5
imp 3584 89
all 3585
imp 3586 89
imp 108 3587
imp 3583 3588
all 3589
spec 125 806 1495
spec 3590 952 3591
spec 3578 953 3592
spec 102 806 1495
mp 3567 3593 3594
= 3559 1176
imp 3596 89
all 3597
imp 3598 89
= 3572 1550
imp 3600 89
all 3601
imp 3602 89
imp 3576 3576
imp 3603 3604
+ 1621 1
= 3606 17
imp 3607 89
all 3608
imp 3609 89
= 3606 5
imp 3611 89
all 3612
imp 3613 89
imp 108 3614
imp 3610 3615
all 3616
spec 125 952 1495
spec 3617 952 3618
spec 3605 953 3619
spec 92 952 1495
mp 3599 3620 3621
spec 102 952 1495
mp 3563 3622 3623
mp 3563 3595 3624
mp 3527 3558 3625
mp 1433 3522 3626
mp 3288 3627 1495
mp 3303 3628 1495
intro 3629
intro 3630
intro 3631
gen 3632
gen 3633
gen 3634
mp 3324 1495 3635
mp 3339 3636 1495
intro 3637
mp 3342 3351 3638
intro 3639
mp 3345 3350 3640
intro 3641
mp 3348 3349 3642
intro 3643
mp 3242 3243 3644
intro 3645
mp 1843 1495 3646
imp 1738 3219
all 3648
all 3649
all 3650
= 169 1744
imp 3652 89
all 3653
imp 3654 89
+ 1749 17
= 262 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
imp 3663 89
imp 3651 3664
imp 3665 89
imp 3666 89
imp 3196 3667
imp 3668 89
imp 3669 89
imp 3189 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
spec 1879 112 1495
imp 1180 3320
all 3677
all 3678
all 3679
imp 3680 3111
imp 3681 89
imp 3682 89
imp 3273 3683
imp 3684 89
imp 3685 89
imp 3258 3686
imp 3687 89
spec 3673 17 1495
= 3352 1550
imp 3690 89
all 3691
imp 3692 89
imp 3576 3540
imp 3693 3694
spec 3553 952 3555
spec 3695 953 3696
mp 1180 3697 1495
mp 3563 3698 3623
mp 1433 3522 3699
mp 3288 3700 1495
mp 3303 3701 1495
intro 3702
intro 3703
intro 3704
gen 3705
gen 3706
gen 3707
mp 3680 1495 3708
mp 3110 3709 1495
intro 3710
mp 3682 3351 3711
intro 3712
mp 3685 3350 3713
intro 3714
mp 3688 3689 3715
intro 3716
mp 3675 3676 3717
intro 3718
mp 1881 1495 3719
* 1145 18
s 3721
+ 3722 1
* 1438 112
s 3724
= 3723 3725
imp 3726 89
all 3727
imp 3728 89
* 1 3725
+ 3730 3721
= 127 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3729 3736
imp 3737 89
= 1374 3725
imp 3739 89
all 3740
imp 3741 89
+ 3730 262
= 127 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3742 3748
imp 3749 89
* 1560 127
s 3751
= 1704 3752
imp 3753 89
all 3754
imp 3755 89
* 1 3752
+ 3757 628
= 262 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3756 3763
imp 3764 89
= 7 3752
imp 3766 89
all 3767
imp 3768 89
+ 3757 5
= 262 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3769 3775
imp 3776 89
= 262 1
imp 3777 3778
imp 3765 3779
* 1631 262
s 3781
= 169 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 17
= 628 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
= 7 3782
imp 3796 89
all 3797
imp 3798 89
+ 3787 5
= 628 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3799 3805
imp 3806 89
imp 3807 104
imp 3795 3808
all 3809
= 7 3275
imp 3811 89
all 3812
imp 3813 89
+ 3280 5
= 635 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
imp 3822 104
imp 3288 3823
all 3824
all 3825
= 806 733
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 732 3831
imp 3832 89
imp 3833 104
imp 3203 3834
all 3835
all 3836
all 3837
spec 746 112 1495
spec 3838 17 3839
spec 3826 966 3840
spec 3810 127 3841
spec 3780 2367 3842
mp 3750 3843 1495
+ 1185 1
= 3845 1185
imp 3846 89
all 3847
imp 3848 89
+ 1097 1
= 3850 1097
imp 3851 89
all 3852
imp 3853 89
* 874 127
s 3855
= 781 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 112
= 262 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
* 1097 127
s 3870
= 7 3871
imp 3872 89
all 3873
imp 3874 89
* 1 3871
+ 3876 5
= 262 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3875 3882
imp 3883 89
* 874 135
s 3885
+ 3886 1
= 3887 3752
imp 3888 89
all 3889
imp 3890 89
+ 3757 3885
= 262 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3891 3897
imp 3898 89
imp 3884 3899
imp 3869 3900
imp 3854 3901
+ 953 1
= 3903 953
imp 3904 89
all 3905
imp 3906 89
* 952 262
s 3908
= 169 3909
imp 3910 89
all 3911
imp 3912 89
* 1 3909
+ 3914 17
= 628 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3913 3920
imp 3921 89
* 953 262
s 3923
= 7 3924
imp 3925 89
all 3926
imp 3927 89
* 1 3924
+ 3929 5
= 628 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3928 3935
imp 3936 89
* 952 18
s 3938
+ 3939 1
= 3940 3782
imp 3941 89
all 3942
imp 3943 89
+ 3787 3938
= 628 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3944 3950
imp 3951 89
imp 3937 3952
imp 3922 3953
imp 3907 3954
all 3955
imp 1433 3320
all 3957
all 3958
spec 3959 262 1495
spec 3956 5 3960
spec 3902 1 3961
spec 92 966 1495
mp 3849 3962 3963
mp 3339 3964 1495
mp 3110 3965 1495
mp 3738 3844 3966
mp 3039 3720 3967
intro 3968
mp 3042 3647 3969
intro 3970
mp 3045 3182 3971
intro 3972
mp 3180 3181 3973
intro 3974
mp 3142 1495 3975
intro 3976
gen 3977
mp 3112 3129 3978
intro 3979
dne 3980
mp 3095 1495 3981
intro 3982
gen 3983
mp 3068 3082 3984
intro 3985
dne 3986
intro 3987
mp 1121 1495 1495
intro 3989
intro 3990
mp 1123 1495 3991
intro 3992
dne 3993
mp 1121 3988 3994
intro 3995
mp 1105 1495 1495
intro 3997
intro 3998
mp 1123 1495 3999
intro 4000
dne 4001
mp 1105 3996 4002
intro 4003
mp 1124 1495 1495
intro 4005
intro 4006
mp 1126 1495 4007
intro 4008
dne 4009
mp 1124 4004 4010
intro 4011
mp 248 1495 1495
intro 4013
intro 4014
mp 1126 1495 4015
intro 4016
dne 4017
mp 248 4012 4018
intro 4019
mp 1127 1495 1495
intro 4021
intro 4022
mp 1129 1495 4023
intro 4024
dne 4025
mp 1127 4020 4026
intro 4027
mp 232 1495 1495
intro 4029
intro 4030
mp 1129 1495 4031
intro 4032
dne 4033
mp 232 4028 4034
intro 4035
mp 1130 4036 1495
mp 3051 1495 4037
intro 4038
gen 4039
mp 1132 1495 4040
intro 4041
dne 4042
mp 3038 1495 4043
intro 4044
gen 4045
mp 1135 1495 4046
intro 4047
dne 4048
intro 4049
gen 4050
gen 4051
mp 1232 3037 4052
intro 4053
= 5 0
= 17 0
* 216 17
s 4057
= 678 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 127
= 112 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
= 7 4058
imp 4072 89
all 4073
imp 4074 89
+ 4063 5
= 112 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 4083 2913
imp 4071 4084
= 169 3260
imp 4086 89
all 4087
imp 4088 89
+ 3265 17
= 127 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 4089 4095
imp 4096 89
= 7 3260
imp 4098 89
all 4099
imp 4100 89
+ 3265 5
= 127 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4101 4107
imp 4108 89
imp 4109 104
imp 4097 4110
all 4111
= 628 264
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 261 4117
imp 4118 89
= 628 733
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 732 4124
imp 4125 89
imp 4126 104
imp 4119 4127
all 4128
all 4129
all 4130
spec 746 5 1495
spec 4131 1 4132
spec 744 51 4133
spec 4112 17 4134
spec 4085 0 4135
mp 1079 4136 1495
mp 248 4137 1495
intro 4138
mp 1079 1495 1495
intro 4140
intro 4141
mp 1081 1495 4142
intro 4143
dne 4144
mp 1079 4139 4145
intro 4146
mp 339 1495 1495
intro 4148
intro 4149
mp 1081 1495 4150
intro 4151
dne 4152
mp 339 4147 4153
intro 4154
mp 1082 1495 1495
intro 4156
intro 4157
mp 1084 1495 4158
intro 4159
dne 4160
mp 1082 4155 4161
intro 4162
mp 1084 1495 4015
intro 4164
dne 4165
mp 248 4163 4166
intro 4167
mp 1085 1495 1495
intro 4169
intro 4170
mp 1087 1495 4171
intro 4172
dne 4173
mp 1085 4168 4174
intro 4175
mp 1087 1495 4031
intro 4177
dne 4178
mp 232 4176 4179
intro 4180
mp 1088 4181 1495
mp 4056 1495 4182
intro 4183
gen 4184
mp 1090 1495 4185
intro 4186
dne 4187
mp 4055 1495 4188
intro 4189
gen 4190
mp 1093 1495 4191
intro 4192
dne 4193
intro 4194
gen 4195
mp 1096 4054 4196
intro 4197
= 5 51
= 17 51
* 51 17
s 4201
= 678 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 127
= 112 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
= 7 4202
imp 4216 89
all 4217
imp 4218 89
+ 4207 5
= 112 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
imp 4227 2913
imp 4215 4228
= 169 3245
imp 4230 89
all 4231
imp 4232 89
+ 3250 17
= 127 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4233 4239
imp 4240 89
= 7 3245
imp 4242 89
all 4243
imp 4244 89
+ 3250 5
= 127 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
imp 4253 104
imp 4241 4254
all 4255
spec 744 0 4133
spec 4256 17 4257
spec 4229 51 4258
mp 1049 4259 1495
mp 232 4260 1495
intro 4261
mp 1049 1495 1495
intro 4263
intro 4264
mp 1051 1495 4265
intro 4266
dne 4267
mp 1049 4262 4268
intro 4269
mp 311 1495 1495
intro 4271
intro 4272
mp 1051 1495 4273
intro 4274
dne 4275
mp 311 4270 4276
intro 4277
mp 1052 1495 1495
intro 4279
intro 4280
mp 1054 1495 4281
intro 4282
dne 4283
mp 1052 4278 4284
intro 4285
mp 1054 1495 4015
intro 4287
dne 4288
mp 248 4286 4289
intro 4290
mp 1055 1495 1495
intro 4292
intro 4293
mp 1057 1495 4294
intro 4295
dne 4296
mp 1055 4291 4297
intro 4298
mp 1057 1495 4031
intro 4300
dne 4301
mp 232 4299 4302
intro 4303
mp 1058 4304 1495
mp 4200 1495 4305
intro 4306
gen 4307
mp 1060 1495 4308
intro 4309
dne 4310
mp 4199 1495 4311
intro 4312
gen 4313
mp 1063 1495 4314
intro 4315
dne 4316
intro 4317
gen 4318
mp 1067 4198 4319
intro 4320
imp 1036 1009
all 4322
imp 1064 89
all 4324
imp 4325 89
ind 1036
spec 4324 51 1495
mp 326 4328 1495
intro 4329
mp 4326 4327 4330
spec 1009 1 1495
intro 4332
gen 4333
mp 4323 4331 4334
mp 1037 4321 4335
intro 4336
imp 1136 89
all 4338
imp 4339 89
imp 1009 4340
all 4341
imp 1094 89
all 4343
imp 4344 89
ind 1009
spec 4343 0 1495
mp 354 4347 1495
intro 4348
mp 4345 4346 4349
imp 2243 89
all 4351
imp 4352 89
imp 1991 89
imp 1328 4354
spec 1005 5 1495
spec 4355 1 4356
mp 913 4357 1495
imp 1468 89
all 4359
imp 4360 89
* 168 13
spec 4359 4362 1495
mp 997 1495 1495
intro 4364
intro 4365
mp 999 1495 4366
intro 4367
dne 4368
mp 997 4363 4369
intro 4370
mp 4361 1495 4371
intro 4372
gen 4373
mp 1002 4358 4374
intro 4375
dne 4376
mp 4353 1495 4377
intro 4378
gen 4379
mp 1008 1495 4380
intro 4381
dne 4382
intro 4383
gen 4384
mp 4342 4350 4385
mp 1010 4337 4386
intro 4387
* 1145 2059
s 4389
+ 4390 1
= 4391 1440
imp 4392 89
all 4393
imp 4394 89
+ 1445 4389
= 17 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4395 4401
imp 4402 89
imp 4403 89
imp 1437 4404
imp 4405 89
imp 4406 89
imp 248 4407
imp 4408 89
imp 4409 89
imp 232 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 1956 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
+ 112 628
* 874 4425
s 4426
+ 4427 1
= 4428 1562
imp 4429 89
all 4430
imp 4431 89
+ 1567 4426
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4432 4438
imp 4439 89
imp 4440 89
imp 1559 4441
imp 4442 89
imp 4443 89
imp 248 4444
imp 4445 89
imp 4446 89
imp 232 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 2018 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
+ 112 635
* 952 4462
s 4463
+ 4464 1
= 4465 1633
imp 4466 89
all 4467
imp 4468 89
+ 1638 4463
= 17 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4469 4475
imp 4476 89
imp 4477 89
imp 1630 4478
imp 4479 89
imp 4480 89
imp 248 4481
imp 4482 89
imp 4483 89
imp 232 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
imp 2145 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
spec 4496 1 1495
= 127 225
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 223 4504
imp 4505 89
= 127 241
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 239 4511
imp 4512 89
= 635 264
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 261 4518
imp 4519 89
= 635 279
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 277 4525
imp 4526 89
= 635 298
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 296 4532
imp 4533 89
imp 4527 4534
imp 4520 4535
imp 1140 4536
all 4537
all 4538
all 4539
= 169 1147
imp 4541 89
all 4542
imp 4543 89
+ 1152 17
= 127 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 4544 4550
imp 4551 89
imp 4552 89
imp 4540 4553
imp 4554 89
imp 4555 89
imp 4513 4556
imp 4557 89
imp 4558 89
imp 4506 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
spec 2016 17 1495
= 217 4202
imp 4566 89
all 4567
imp 4568 89
+ 4207 51
= 112 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
= 233 4058
imp 4578 89
all 4579
imp 4580 89
+ 4063 0
= 112 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4581 4587
imp 4588 89
= 169 515
imp 4590 89
all 4591
imp 4592 89
* 1 515
+ 4594 17
= 628 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4593 4600
imp 4601 89
* 250 262
s 4603
= 7 4604
imp 4605 89
all 4606
imp 4607 89
* 1 4604
+ 4609 5
= 628 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4608 4615
imp 4616 89
* 290 262
s 4618
= 289 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 287
= 628 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
imp 4617 4632
imp 4602 4633
imp 917 4634
all 4635
all 4636
all 4637
imp 4638 3067
imp 4639 89
imp 4640 89
imp 4589 4641
imp 4642 89
imp 4643 89
imp 4577 4644
imp 4645 89
spec 4562 5 1495
mp 4577 1495 1495
mp 4589 1495 1495
= 3352 1176
imp 4650 89
all 4651
imp 4652 89
* 677 628
s 4654
= 781 4655
imp 4656 89
all 4657
imp 4658 89
* 1 4655
+ 4660 112
= 635 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4659 4666
imp 4667 89
* 883 628
s 4669
= 7 4670
imp 4671 89
all 4672
imp 4673 89
* 1 4670
+ 4675 5
= 635 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4674 4681
imp 4682 89
* 1106 628
s 4684
= 3389 4685
imp 4686 89
all 4687
imp 4688 89
* 1 4685
+ 4690 3387
= 635 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 4689 4696
imp 4697 89
imp 4683 4698
imp 4668 4699
imp 4653 4700
= 3408 1550
imp 4702 89
all 4703
imp 4704 89
* 679 635
s 4706
= 169 4707
imp 4708 89
all 4709
imp 4710 89
* 1 4707
+ 4712 17
= 806 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4711 4718
imp 4719 89
* 966 635
s 4721
= 7 4722
imp 4723 89
all 4724
imp 4725 89
* 1 4722
+ 4727 5
= 806 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4726 4733
imp 4734 89
* 967 635
s 4736
= 3445 4737
imp 4738 89
all 4739
imp 4740 89
* 1 4737
+ 4742 3443
= 806 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4741 4748
imp 4749 89
imp 4735 4750
imp 4720 4751
imp 4705 4752
all 4753
* 249 806
s 4755
= 169 4756
imp 4757 89
all 4758
imp 4759 89
* 1 4756
+ 4761 17
= 839 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4760 4767
imp 4768 89
* 250 806
s 4770
= 7 4771
imp 4772 89
all 4773
imp 4774 89
* 1 4771
+ 4776 5
= 839 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4775 4782
imp 4783 89
* 290 806
s 4785
= 289 4786
imp 4787 89
all 4788
imp 4789 89
* 1 4786
+ 4791 287
= 839 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4790 4797
imp 4798 89
imp 4784 4799
imp 4769 4800
imp 1847 4801
all 4802
all 4803
spec 4804 17 1495
spec 4754 5 4805
spec 4701 1 4806
+ 806 1
= 4808 952
imp 4809 89
all 4810
imp 4811 89
= 3352 839
imp 4813 89
all 4814
imp 4815 89
= 3523 5
imp 4817 89
all 4818
imp 4819 89
imp 4820 3540
imp 4816 4821
spec 3553 635 3555
spec 4822 874 4823
mp 917 4824 1495
spec 102 635 1495
mp 4812 4825 4826
mp 1267 4807 4827
mp 4602 4828 1495
mp 4617 4829 1495
intro 4830
intro 4831
intro 4832
gen 4833
gen 4834
gen 4835
mp 4638 1495 4836
mp 3066 4837 1495
intro 4838
mp 4640 4649 4839
intro 4840
mp 4643 4648 4841
intro 4842
mp 4646 4647 4843
intro 4844
mp 4564 4565 4845
intro 4846
mp 2018 1495 4847
= 169 1429
imp 4849 89
all 4850
imp 4851 89
imp 644 396
imp 4852 4853
all 4854
all 4855
imp 4856 89
imp 4440 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
= 169 1551
imp 4865 89
all 4866
imp 4867 89
imp 4868 816
all 4869
all 4870
imp 4871 89
imp 1673 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
* 677 2611
imp 848 396
imp 799 4882
all 4883
all 4884
imp 4885 89
imp 795 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
all 4894
= 1549 808
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 805 4900
imp 4901 89
imp 4902 396
imp 799 4903
all 4904
all 4905
imp 4906 89
imp 795 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
all 4915
all 4916
spec 831 17 1495
spec 4917 5 4918
spec 4895 883 4919
spec 4880 4881 4920
+ 127 635
* 952 4922
s 4923
+ 4924 1
= 4925 1633
imp 4926 89
all 4927
imp 4928 89
+ 1638 4923
= 17 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4929 4935
imp 4936 89
imp 4937 89
imp 1630 4938
imp 4939 89
imp 4940 89
imp 248 4941
imp 4942 89
imp 4943 89
imp 232 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 3469 307
all 4953
all 4954
all 4955
+ 262 806
* 1176 4957
s 4958
+ 4959 1
s 1429
* 4961 5
s 4962
= 4960 4963
imp 4964 89
all 4965
imp 4966 89
* 1 4963
+ 4968 4958
= 17 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 4967 4974
imp 4975 89
imp 4976 89
imp 4956 4977
imp 4978 89
imp 4979 89
imp 248 4980
imp 4981 89
imp 4982 89
imp 232 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
= 112 225
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 223 4996
imp 4997 89
= 112 241
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 239 5003
imp 5004 89
= 628 279
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 277 5010
imp 5011 89
= 628 298
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 296 5017
imp 5018 89
imp 5012 5019
imp 4119 5020
imp 1626 5021
all 5022
all 5023
all 5024
= 112 4930
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 4929 5030
imp 5031 89
imp 5032 89
imp 5025 5033
imp 5034 89
imp 5035 89
imp 5005 5036
imp 5037 89
imp 5038 89
imp 4998 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
spec 4989 5 1495
spec 5042 1 1495
* 51 127
s 5047
= 217 5048
imp 5049 89
all 5050
imp 5051 89
* 1 5048
+ 5053 51
= 262 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5052 5059
imp 5060 89
= 233 1097
imp 5062 89
all 5063
imp 5064 89
= 233 953
imp 5066 89
all 5067
imp 5068 89
* 51 262
s 5070
= 7 5071
imp 5072 89
all 5073
imp 5074 89
* 1 5071
+ 5076 5
= 628 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 5075 5082
imp 5083 89
imp 5084 4227
imp 5069 5085
spec 4855 0 1495
spec 5086 51 5087
spec 330 1145 1495
mp 5065 5088 5089
mp 5061 5090 1495
mp 232 1495 5091
* 216 127
s 5093
= 233 5094
imp 5095 89
all 5096
imp 5097 89
* 1 5094
+ 5099 0
= 262 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5098 5105
imp 5106 89
= 217 1097
imp 5108 89
all 5109
imp 5110 89
= 217 953
imp 5112 89
all 5113
imp 5114 89
* 216 262
s 5116
= 7 5117
imp 5118 89
all 5119
imp 5120 89
* 1 5117
+ 5122 5
= 628 5123
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 5121 5128
imp 5129 89
imp 5130 4083
imp 5115 5131
spec 4855 51 1495
spec 5132 0 5133
= 233 874
imp 5135 89
all 5136
imp 5137 89
= 217 6
imp 5139 89
all 5140
imp 5141 89
imp 415 5142
spec 175 51 1495
spec 5143 1145 5144
spec 330 628 1495
mp 5138 5145 5146
mp 5111 5134 5147
mp 5107 5148 1495
mp 248 1495 5149
= 17 839
imp 5151 89
* 290 635
s 5153
= 289 5154
imp 5155 89
all 5156
imp 5157 89
* 1 5154
+ 5159 287
= 806 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5158 5165
imp 5166 89
+ 290 1
= 5168 1551
imp 5169 89
all 5170
imp 5171 89
+ 1106 1
= 5173 1622
imp 5174 89
all 5175
imp 5176 89
* 1106 806
s 5178
= 7 5179
imp 5180 89
all 5181
imp 5182 89
* 1 5179
+ 5184 5
= 839 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5183 5190
imp 5191 89
* 1106 262
s 5193
= 7 5194
imp 5195 89
all 5196
imp 5197 89
* 1 5194
+ 5199 5
= 628 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5198 5205
imp 5206 89
imp 5192 5207
imp 5177 5208
* 168 8
= 169 3465
imp 5211 89
all 5212
imp 5213 89
* 168 839
s 5215
= 7 5216
imp 5217 89
all 5218
imp 5219 89
* 1 5216
+ 5221 5
= 1549 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 5220 5227
imp 5228 89
imp 5229 644
imp 5214 5230
all 5231
spec 5232 3554 1495
spec 5209 5210 5233
= 5173 6
imp 5235 89
all 5236
imp 5237 89
imp 3540 5238
spec 175 3554 1495
spec 5239 1176 5240
mp 1738 5241 1495
mp 5172 5234 5242
* 250 635
s 5244
= 7 5245
imp 5246 89
all 5247
imp 5248 89
* 1 5245
+ 5250 5
= 806 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5249 5256
imp 5257 89
* 249 635
s 5259
= 169 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 17
= 806 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
= 3352 1621
imp 5274 89
all 5275
imp 5276 89
* 677 806
s 5278
= 781 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 112
= 839 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
* 883 806
s 5293
= 7 5294
imp 5295 89
all 5296
imp 5297 89
* 1 5294
+ 5299 5
= 839 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5298 5305
imp 5306 89
= 3389 5179
imp 5308 89
all 5309
imp 5310 89
+ 5184 3387
= 839 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5311 5317
imp 5318 89
imp 5307 5319
imp 5292 5320
imp 5277 5321
= 3408 2425
imp 5323 89
all 5324
imp 5325 89
* 679 839
s 5327
= 169 5328
imp 5329 89
all 5330
imp 5331 89
* 1 5328
+ 5333 17
= 1549 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5332 5339
imp 5340 89
* 966 839
s 5342
= 7 5343
imp 5344 89
all 5345
imp 5346 89
* 1 5343
+ 5348 5
= 1549 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5347 5354
imp 5355 89
* 967 839
s 5357
= 3445 5358
imp 5359 89
all 5360
imp 5361 89
* 1 5358
+ 5363 3443
= 1549 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5362 5369
imp 5370 89
imp 5356 5371
imp 5341 5372
imp 5326 5373
all 5374
* 249 1549
s 5376
= 169 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 17
= 1620 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
* 250 1549
s 5391
= 7 5392
imp 5393 89
all 5394
imp 5395 89
* 1 5392
+ 5397 5
= 1620 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5396 5403
imp 5404 89
* 290 1549
s 5406
= 289 5407
imp 5408 89
all 5409
imp 5410 89
* 1 5407
+ 5412 287
= 1620 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5411 5418
imp 5419 89
imp 5405 5420
imp 5390 5421
imp 2547 5422
all 5423
all 5424
spec 5425 17 1495
spec 5375 5 5426
spec 5322 1 5427
mp 1738 5428 1495
= 781 1551
imp 5430 89
all 5431
imp 5432 89
all 5232
s 2543
= 169 5435
imp 5436 89
all 5437
imp 5438 89
* 168 1549
s 5440
= 7 5441
imp 5442 89
all 5443
imp 5444 89
* 1 5441
+ 5446 5
= 1620 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5445 5452
imp 5453 89
imp 5454 815
imp 5439 5455
all 5456
all 5457
= 678 1622
imp 5459 89
all 5460
imp 5461 89
* 677 262
s 5463
= 7 5464
imp 5465 89
all 5466
imp 5467 89
* 1 5464
+ 5469 5
= 628 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5468 5475
imp 5476 89
= 7 5279
imp 5478 89
all 5479
imp 5480 89
+ 5284 5
= 839 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 5481 5487
imp 5488 89
imp 5477 5489
imp 5462 5490
imp 5458 5491
s 2771
= 169 5493
imp 5494 89
all 5495
imp 5496 89
* 168 1620
s 5498
= 7 5499
imp 5500 89
all 5501
imp 5502 89
* 1 5499
+ 5504 5
= 2386 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5503 5510
imp 5511 89
imp 5512 848
imp 5497 5513
all 5514
all 5515
imp 644 5229
imp 5214 5517
imp 5516 5518
all 5519
* 168 2386
s 5521
= 7 5522
imp 5523 89
all 5524
imp 5525 89
* 1 5522
+ 5527 5
= 2504 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5526 5533
imp 5534 89
imp 5535 5229
imp 627 5536
all 5537
all 5538
imp 815 5454
imp 856 5540
imp 5539 5541
all 5542
all 5543
* 168 2504
s 5545
= 7 5546
imp 5547 89
all 5548
imp 5549 89
* 1 5546
+ 5551 5
= 2701 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5550 5557
imp 5558 89
= 1620 637
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 634 5564
imp 5565 89
imp 5559 5566
imp 627 5567
all 5568
all 5569
= 839 759
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 757 5575
imp 5576 89
imp 5577 5512
imp 856 5578
imp 5570 5579
all 5580
all 5581
all 5582
* 168 2701
s 5584
= 7 5585
imp 5586 89
all 5587
imp 5588 89
v n15
* 1 5585
+ 5591 5
= 5590 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 5589 5597
imp 5598 89
imp 5599 644
imp 627 5600
all 5601
all 5602
imp 863 5535
imp 856 5604
imp 5603 5605
all 5606
all 5607
all 5608
all 5609
v n16
= 5611 841
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 838 5616
imp 5617 89
imp 5618 644
imp 627 5619
all 5620
all 5621
= 2701 637
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 634 5627
imp 5628 89
imp 863 5629
imp 856 5630
imp 5622 5631
all 5632
all 5633
all 5634
all 5635
all 5636
spec 872 635 1495
spec 5637 628 5638
spec 5610 127 5639
spec 5583 112 5640
spec 5544 1429 5641
spec 5520 17 5642
spec 5492 5 5643
mp 5434 5644 1495
= 781 250
imp 5646 89
all 5647
imp 5648 89
= 678 883
imp 5650 89
all 5651
imp 5652 89
= 678 5
imp 5654 89
all 5655
imp 5656 89
imp 3540 5657
imp 5653 5658
= 1374 17
imp 5660 89
all 5661
imp 5662 89
= 1374 5
imp 5664 89
all 5665
imp 5666 89
imp 108 5667
imp 5663 5668
all 5669
spec 125 168 1495
spec 5670 3554 5671
spec 5659 1429 5672
spec 102 168 1495
mp 5649 5673 5674
mp 1555 5675 1495
mp 5433 5645 5676
mp 271 5677 1495
mp 5273 5429 5678
= 3352 1622
imp 5680 89
all 5681
imp 5682 89
* 883 262
s 5684
= 7 5685
imp 5686 89
all 5687
imp 5688 89
* 1 5685
+ 5690 5
= 628 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5689 5696
imp 5697 89
imp 5698 5307
imp 5683 5699
imp 5458 5700
spec 5520 168 5642
spec 5701 1 5702
mp 5434 5703 1495
mp 1555 5704 1495
mp 286 5705 1495
mp 5258 5679 5706
mp 5167 5243 5707
intro 5708
= 781 1549
imp 5710 89
all 5711
imp 5712 89
= 3352 6
imp 5714 89
all 5715
imp 5716 89
imp 5657 5717
spec 175 168 1495
spec 5718 839 5719
= 113 1549
imp 5721 89
all 5722
imp 5723 89
imp 2913 89
imp 5725 5657
imp 751 5726
spec 210 17 1495
spec 5727 839 5728
= 781 1550
imp 5730 89
all 5731
imp 5732 89
= 678 6
imp 5734 89
all 5735
imp 5736 89
imp 5737 751
spec 438 17 1495
spec 5738 839 5739
imp 5717 5657
spec 438 168 1495
spec 5741 1176 5742
mp 1555 5743 1495
mp 5733 5740 5744
mp 5724 5729 5745
mp 5152 5746 1495
mp 5713 5720 5747
mp 1738 5709 5748
mp 305 1495 5749
intro 5750
* 6 2603
s 5752
+ 5753 1
s 6
s 5755
* 5756 262
s 5757
= 5754 5758
imp 5759 89
all 5760
imp 5761 89
* 1 5758
+ 5763 5752
= 628 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5762 5769
imp 5770 89
subst 2858 17 839 1495 2927
+ 5 17
* 1621 5773
s 5774
+ 5775 1
s 1622
* 5777 262
s 5778
= 5776 5779
imp 5780 89
all 5781
imp 5782 89
* 1 5779
+ 5784 5774
= 628 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5783 5790
imp 5791 89
* 1550 127
s 5793
= 169 5794
imp 5795 89
all 5796
imp 5797 89
* 1 5794
+ 5799 17
= 262 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5798 5805
imp 5806 89
= 1704 5794
imp 5808 89
all 5809
imp 5810 89
+ 5799 628
= 262 5812
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 5811 5817
imp 5818 89
* 1621 262
s 5820
= 2643 5821
imp 5822 89
all 5823
imp 5824 89
* 1 5821
+ 5826 635
= 628 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5825 5832
imp 5833 89
= 7 5821
imp 5835 89
all 5836
imp 5837 89
+ 5826 5
= 628 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
imp 5846 2602
imp 5834 5847
* 2425 628
s 5849
= 169 5850
imp 5851 89
all 5852
imp 5853 89
* 1 5850
+ 5855 17
= 635 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5854 5861
imp 5862 89
= 7 5850
imp 5864 89
all 5865
imp 5866 89
+ 5855 5
= 635 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
imp 5875 104
imp 5863 5876
all 5877
= 7 5260
imp 5879 89
all 5880
imp 5881 89
+ 5265 5
= 806 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5882 5888
imp 5889 89
imp 5890 104
imp 5273 5891
all 5892
all 5893
= 839 264
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 261 5899
imp 5900 89
= 839 733
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 732 5906
imp 5907 89
imp 5908 104
imp 5901 5909
all 5910
all 5911
all 5912
spec 746 127 1495
spec 5913 112 5914
spec 5894 839 5915
spec 5878 262 5916
spec 5848 5 5917
* 1550 635
s 5919
= 1704 5920
imp 5921 89
all 5922
imp 5923 89
* 1 5920
+ 5925 628
= 806 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5924 5931
imp 5932 89
= 3572 1551
imp 5934 89
all 5935
imp 5936 89
= 3606 1622
imp 5938 89
all 5939
imp 5940 89
* 1621 806
s 5942
= 7 5943
imp 5944 89
all 5945
imp 5946 89
* 1 5943
+ 5948 5
= 839 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5947 5954
imp 5955 89
imp 5956 5846
imp 5941 5957
spec 5232 839 1495
spec 5958 262 5959
= 3606 1621
imp 5961 89
all 5962
imp 5963 89
imp 3614 3614
imp 5964 5965
+ 2425 1
= 5967 17
imp 5968 89
all 5969
imp 5970 89
= 5967 5
imp 5972 89
all 5973
imp 5974 89
imp 108 5975
imp 5971 5976
all 5977
spec 125 1176 1495
spec 5978 1176 5979
spec 5966 1429 5980
spec 92 1176 1495
mp 3603 5981 5982
spec 102 1176 1495
mp 5937 5983 5984
mp 5937 5960 5985
mp 5933 5986 1495
mp 5819 5918 5987
* 6 262
s 5989
= 781 5990
imp 5991 89
all 5992
imp 5993 89
* 1 5990
+ 5995 112
= 628 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 5994 6001
imp 6002 89
subst 6003 17 839 1495 1495
mp 5807 5988 6004
+ 635 5
* 1621 6006
s 6007
+ 6008 1
= 6009 5779
imp 6010 89
all 6011
imp 6012 89
+ 5784 6007
= 628 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
* 1551 127
s 6022
= 7 6023
imp 6024 89
all 6025
imp 6026 89
* 1 6023
+ 6028 5
= 262 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6027 6034
imp 6035 89
= 3559 6023
imp 6037 89
all 6038
imp 6039 89
+ 6028 839
= 262 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6040 6046
imp 6047 89
* 1622 262
s 6049
= 3572 6050
imp 6051 89
all 6052
imp 6053 89
* 1 6050
+ 6055 1549
= 628 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6054 6061
imp 6062 89
= 7 6050
imp 6064 89
all 6065
imp 6066 89
+ 6055 5
= 628 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6067 6073
imp 6074 89
= 839 1
imp 6075 6076
imp 6063 6077
* 3465 628
s 6079
= 169 6080
imp 6081 89
all 6082
imp 6083 89
* 1 6080
+ 6085 17
= 635 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6084 6091
imp 6092 89
= 7 6080
imp 6094 89
all 6095
imp 6096 89
+ 6085 5
= 635 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6097 6103
imp 6104 89
imp 6105 104
imp 6093 6106
all 6107
spec 5894 1176 5915
spec 6108 806 6109
spec 6078 1 6110
* 1551 635
s 6112
= 3559 6113
imp 6114 89
all 6115
imp 6116 89
* 1 6113
+ 6118 839
= 806 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6117 6124
imp 6125 89
+ 1551 1
= 6127 1551
imp 6128 89
all 6129
imp 6130 89
+ 1622 1
= 6132 1622
imp 6133 89
all 6134
imp 6135 89
* 1622 806
s 6137
= 7 6138
imp 6139 89
all 6140
imp 6141 89
* 1 6138
+ 6143 5
= 839 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6142 6149
imp 6150 89
imp 6151 6075
imp 6136 6152
spec 5232 1176 1495
spec 6153 806 6154
spec 92 1429 1495
mp 6131 6155 6156
mp 6126 6157 1495
mp 6048 6111 6158
* 5755 262
s 6160
= 169 6161
imp 6162 89
all 6163
imp 6164 89
* 1 6161
+ 6166 17
= 628 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
subst 6174 17 839 1495 1495
mp 6036 6159 6175
subst 6021 806 1 6176 1495
subst 5792 262 5 6005 6177
subst 5771 839 17 5772 6178
mp 305 1495 6179
intro 6180
mp 5152 5751 6181
intro 6182
dne 6183
intro 6184
intro 6185
intro 6186
gen 6187
gen 6188
gen 6189
mp 1559 1495 6190
mp 4440 6191 1495
intro 6192
mp 4443 5150 6193
intro 6194
mp 4446 5092 6195
intro 6196
mp 4449 5046 6197
intro 6198
mp 5044 5045 6199
intro 6200
intro 6201
mp 4856 1495 1495
intro 6203
intro 6204
mp 4858 1495 6205
intro 6206
dne 6207
mp 4856 6202 6208
intro 6209
mp 4440 1495 1495
intro 6211
intro 6212
mp 4858 1495 6213
intro 6214
dne 6215
mp 4440 6210 6216
intro 6217
mp 4859 6218 1495
mp 4991 1495 6219
intro 6220
gen 6221
mp 4861 1495 6222
intro 6223
dne 6224
mp 4952 1495 6225
intro 6226
gen 6227
mp 4864 4921 6228
intro 6229
dne 6230
mp 4455 4848 6231
intro 6232
mp 4458 4499 6233
intro 6234
mp 4498 1495 6235
intro 6236
gen 6237
mp 3068 3082 6238
intro 6239
dne 6240
intro 6241
mp 898 1495 1495
intro 6243
intro 6244
mp 900 1495 6245
intro 6246
dne 6247
mp 898 6242 6248
intro 6249
mp 882 1495 1495
intro 6251
intro 6252
mp 900 1495 6253
intro 6254
dne 6255
mp 882 6250 6256
intro 6257
mp 901 1495 1495
intro 6259
intro 6260
mp 903 1495 6261
intro 6262
dne 6263
mp 901 6258 6264
intro 6265
mp 903 1495 4015
intro 6267
dne 6268
mp 248 6266 6269
intro 6270
mp 904 1495 1495
intro 6272
intro 6273
mp 906 1495 6274
intro 6275
dne 6276
mp 904 6271 6277
intro 6278
mp 906 1495 4031
intro 6280
dne 6281
mp 232 6279 6282
intro 6283
mp 907 6284 1495
mp 4461 1495 6285
intro 6286
gen 6287
mp 909 1495 6288
intro 6289
dne 6290
mp 4424 1495 6291
intro 6292
gen 6293
mp 912 1495 6294
intro 6295
dne 6296
intro 6297
gen 6298
gen 6299
mp 1006 4388 6300
intro 6301
imp 5890 89
all 6303
imp 848 89
all 6305
imp 6306 89
= 1549 389
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 378 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
all 6317
spec 406 628 1495
spec 6318 262 6319
spec 6307 5 6320
= 7 515
imp 6322 89
all 6323
imp 6324 89
+ 4594 5
= 628 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 6325 6331
imp 6332 89
= 169 4655
imp 6334 89
all 6335
imp 6336 89
+ 4660 17
= 635 6338
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
imp 6337 6343
imp 6344 89
= 7 4655
imp 6346 89
all 6347
imp 6348 89
+ 4660 5
= 635 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6349 6355
imp 6356 89
imp 6357 104
imp 6345 6358
= 7 4707
imp 6360 89
all 6361
imp 6362 89
+ 4712 5
= 806 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 6363 6369
imp 6370 89
imp 6371 104
imp 4720 6372
all 6373
= 7 4756
imp 6375 89
all 6376
imp 6377 89
+ 4761 5
= 839 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6378 6384
imp 6385 89
imp 6386 104
imp 4769 6387
all 6388
all 6389
= 1549 264
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 261 6395
imp 6396 89
= 1549 733
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 732 6402
imp 6403 89
imp 6404 104
imp 6397 6405
all 6406
all 6407
all 6408
spec 746 262 1495
spec 6409 127 6410
spec 6390 17 6411
spec 6374 1 6412
spec 6359 5 6413
= 781 127
imp 6415 89
all 6416
imp 6417 89
= 678 262
imp 6419 89
all 6420
imp 6421 89
imp 5489 6357
imp 6422 6423
imp 5229 815
imp 799 6425
all 6426
spec 6427 17 1495
spec 6424 1 6428
mp 6418 6429 1495
mp 5890 6430 1495
mp 6333 6414 6431
mp 4602 6432 1495
subst 5489 1 5 6433 1495
mp 5273 1495 6434
intro 6435
gen 6436
mp 6304 6321 6437
intro 6438
dne 6439
intro 6440
intro 6441
intro 6442
gen 6443
gen 6444
gen 6445
gen 6446
gen 6447
gen 6448
gen 6449
mp 873 6302 6450
intro 6451
imp 495 454
imp 415 6453
all 6454
+ 262 17
+ 6456 1
= 6457 5
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6455 6462
imp 6463 89
imp 6464 89
imp 415 6465
imp 6466 89
imp 6467 89
all 6468
+ 1773 1
= 6470 5
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 457 6475
imp 6476 89
imp 6477 89
imp 415 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
spec 467 113 1495
spec 6483 5 6484
= 169 635
imp 6486 89
all 6487
imp 6488 89
imp 6489 4882
all 6490
all 6491
imp 6492 89
imp 1244 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 815 766
imp 799 6502
all 6503
all 6504
imp 6505 89
all 6506
+ 262 1
= 6508 5
imp 6509 89
all 6510
imp 6511 89
= 8 262
imp 6513 89
all 6514
imp 6515 89
imp 6516 454
imp 415 6517
all 6518
+ 628 1
= 6520 5
imp 6521 89
all 6522
imp 6523 89
imp 848 766
imp 6489 6525
all 6526
all 6527
imp 6528 89
all 6529
imp 6530 89
imp 6524 6531
imp 6519 6532
imp 415 6533
+ 635 1
= 6535 5
imp 6536 89
all 6537
imp 6538 89
imp 5229 766
imp 627 6540
all 6541
all 6542
imp 6543 89
all 6544
imp 6545 89
imp 6539 6546
imp 457 6547
imp 415 6548
all 6549
= 4808 5
imp 6551 89
all 6552
imp 6553 89
imp 5566 766
imp 627 6555
all 6556
all 6557
imp 6558 89
all 6559
imp 6560 89
imp 6554 6561
imp 457 6562
imp 415 6563
all 6564
all 6565
spec 779 127 1495
spec 6566 112 6567
spec 6550 17 6568
spec 6534 1 6569
mp 415 6570 1495
mp 6455 6571 1495
= 6508 6456
imp 6573 89
all 6574
imp 6575 89
= 6520 1773
imp 6577 89
all 6578
imp 6579 89
imp 6474 6524
imp 6580 6581
= 6535 17
imp 6583 89
all 6584
imp 6585 89
imp 108 6539
imp 6586 6587
all 6588
+ 127 5
spec 125 127 1495
spec 6589 6590 6591
spec 6582 1 6592
= 6590 6590
spec 6574 5 1495
refl 6590
law 6596
mp 6594 6595 6597
intro 6598
mp 6576 6593 6599
mp 6461 6600 1495
mp 6512 6572 6601
= 169 806
imp 6603 89
all 6604
imp 6605 89
imp 5229 396
imp 6606 6607
all 6608
all 6609
imp 6610 89
imp 1386 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
* 679 112
s 6620
= 678 6621
imp 6622 89
all 6623
imp 6624 89
* 1 6621
+ 6626 127
= 5 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6625 6632
imp 6633 89
= 7 512
imp 6635 89
all 6636
imp 6637 89
* 1 512
+ 6639 5
= 127 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6638 6645
imp 6646 89
= 112 6640
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6638 6652
imp 6653 89
imp 6647 6654
imp 6489 6655
all 6656
all 6657
imp 6658 89
imp 6634 6659
imp 6660 89
imp 6661 89
all 6662
imp 6516 547
imp 415 6664
all 6665
= 8 628
imp 6667 89
all 6668
imp 6669 89
imp 6670 613
imp 415 6671
all 6672
* 1145 127
s 6674
= 169 6675
imp 6676 89
all 6677
imp 6678 89
* 1 6675
+ 6680 17
= 5 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6679 6686
imp 6687 89
= 262 637
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 634 6693
imp 6694 89
imp 6695 651
imp 6606 6696
all 6697
all 6698
imp 6699 89
imp 6688 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 450 6705
imp 6673 6706
imp 609 6707
imp 450 499
imp 415 6709
all 6710
= 5 4595
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 4593 6716
imp 6717 89
= 628 808
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 805 6723
imp 6724 89
= 112 808
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 805 6730
imp 6731 89
imp 6725 6732
imp 627 6733
all 6734
all 6735
imp 6736 89
imp 6718 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 495 6742
imp 6711 6743
imp 491 6744
all 6745
spec 667 1 1495
spec 666 5 6747
spec 6746 112 6748
spec 6708 17 6749
mp 411 6750 1495
mp 6666 6751 1495
= 6470 17
imp 6753 89
all 6754
imp 6755 89
= 113 1773
imp 6757 89
all 6758
imp 6759 89
+ 635 127
= 128 6761
imp 6762 89
all 6763
imp 6764 89
+ 6761 1
= 6766 5
imp 6767 89
all 6768
imp 6769 89
imp 6770 751
imp 6765 6771
= 6508 17
imp 6773 89
all 6774
imp 6775 89
imp 108 6512
imp 6776 6777
all 6778
spec 125 17 1495
spec 6779 6456 6780
spec 6772 5 6781
+ 17 262
= 6783 6456
spec 6758 262 1495
= 113 2611
spec 15 17 1495
spec 6786 262 6787
mp 6784 6785 6788
intro 6789
mp 6760 6782 6790
mp 6756 6791 1495
mp 117 6752 6792
= 169 839
imp 6794 89
all 6795
imp 6796 89
imp 5454 396
imp 6797 6798
all 6799
all 6800
imp 6801 89
imp 1719 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
spec 6808 1 1495
imp 848 6654
imp 6489 6812
all 6813
all 6814
imp 6815 89
imp 6634 6816
imp 6817 89
spec 6614 17 1495
mp 6634 1495 1495
= 781 806
imp 6821 89
all 6822
imp 6823 89
= 262 3815
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 3814 6829
imp 6830 89
= 127 3815
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 3814 6836
imp 6837 89
imp 6831 6838
imp 6824 6839
= 262 808
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 805 6845
imp 6846 89
imp 6725 6847
imp 6797 6848
all 6849
spec 6850 5 1495
spec 6840 1 6851
mp 6489 6852 1495
= 7 3471
imp 6854 89
all 6855
imp 6856 89
+ 3476 5
= 1549 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6857 6863
imp 6864 89
imp 6865 6831
imp 6824 6866
imp 5454 6725
imp 6797 6868
all 6869
spec 6870 5 1495
spec 6867 1 6871
mp 6489 6872 1495
mp 848 6873 1495
mp 6647 6853 6874
intro 6875
intro 6876
gen 6877
gen 6878
mp 6815 6820 6879
intro 6880
mp 6818 6819 6881
intro 6882
mp 6616 6811 6883
intro 6884
intro 6885
mp 6658 1495 1495
intro 6887
intro 6888
mp 6660 1495 6889
intro 6890
dne 6891
mp 6658 6886 6892
intro 6893
intro 6820
intro 6895
mp 6660 1495 6896
intro 6897
dne 6898
mp 6634 6894 6899
intro 6900
mp 6661 6901 1495
mp 6810 1495 6902
intro 6903
gen 6904
mp 6663 6793 6905
intro 6906
dne 6907
mp 6619 1495 6908
intro 6909
gen 6910
mp 6507 6602 6911
intro 6912
dne 6913
intro 6914
mp 6461 1495 1495
intro 6916
intro 6917
mp 6463 1495 6918
intro 6919
dne 6920
mp 6461 6915 6921
intro 6922
mp 6455 1495 1495
intro 6924
intro 6925
mp 6463 1495 6926
intro 6927
dne 6928
mp 6455 6923 6929
intro 6930
mp 6464 1495 1495
intro 6932
intro 6933
mp 6466 1495 6934
intro 6935
dne 6936
mp 6464 6931 6937
intro 6938
mp 415 1495 1495
intro 6940
intro 6941
mp 6466 1495 6942
intro 6943
dne 6944
mp 415 6939 6945
intro 6946
mp 6467 6947 1495
mp 6501 1495 6948
intro 6949
gen 6950
mp 6469 6485 6951
intro 6952
dne 6953
gen 6954
gen 6955
gen 6956
gen 6957
mp 832 6452 6958
intro 6959
= 169 127
imp 6961 89
all 6962
imp 6963 89
imp 815 6654
imp 6964 6965
all 6966
all 6967
imp 6968 89
all 6969
imp 6970 89
imp 450 6971
all 6972
= 25 17
imp 6974 89
all 6975
imp 6976 89
spec 6972 5 1495
spec 92 5 1495
mp 6977 6978 6979
intro 6980
= 169 677
imp 6982 89
all 6983
imp 6984 89
imp 6985 6965
all 6986
all 6987
imp 6988 89
all 6989
imp 6990 89
imp 554 6991
imp 6972 6992
all 6993
= 2 17
imp 6995 89
all 6996
imp 6997 89
= 169 0
imp 6999 89
all 7000
imp 7001 89
imp 7002 767
all 7003
all 7004
imp 7005 89
all 7006
imp 7007 89
imp 6998 7008
ind 6972
= 628 6640
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
imp 6638 7015
imp 7016 89
= 0 389
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 378 7022
imp 7023 89
imp 7017 7024
imp 7002 7025
all 7026
all 7027
spec 7006 0 1495
= 169 17
imp 7030 89
all 7031
imp 7032 89
spec 181 5 1495
= 781 0
imp 7035 89
all 7036
imp 7037 89
= 781 5
imp 7039 89
all 7040
imp 7041 89
imp 97 7042
imp 7038 7043
= 678 17
imp 7045 89
all 7046
imp 7047 89
imp 108 5657
imp 7048 7049
all 7050
spec 125 6 1495
spec 7051 0 7052
spec 7044 5 7053
mp 7002 7054 1495
spec 97 5 1495
mp 6998 7055 7056
mp 7033 7034 7057
intro 7058
dne 7059
intro 7060
intro 7061
gen 7062
gen 7063
mp 7028 7029 7064
intro 7065
intro 7066
mp 7009 7010 7067
mp 450 1495 1495
= 169 679
imp 7070 89
all 7071
imp 7072 89
imp 848 651
imp 7073 7074
all 7075
all 7076
imp 7077 89
all 7078
imp 7079 89
imp 3822 89
all 7081
imp 815 89
all 7083
imp 7084 89
= 839 389
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 378 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
all 7095
spec 406 262 1495
spec 7096 127 7097
spec 7085 5 7098
= 169 1145
imp 7100 89
all 7101
imp 7102 89
imp 5229 6732
imp 7103 7104
all 7105
all 7106
imp 7107 89
all 7108
imp 7109 89
= 169 5464
imp 7111 89
all 7112
imp 7113 89
+ 5469 17
= 5 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7114 7120
imp 7121 89
imp 6847 6732
imp 799 7123
all 7124
all 7125
imp 7126 89
imp 7122 7127
imp 7128 89
imp 7129 89
all 7130
= 233 262
imp 7132 89
all 7133
imp 7134 89
= 59 628
imp 7136 89
all 7137
imp 7138 89
imp 6516 7139
imp 415 7140
all 7141
* 679 628
s 7143
= 169 7144
imp 7145 89
all 7146
imp 7147 89
* 1 7144
+ 7149 17
= 5 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7148 7155
imp 7156 89
= 628 841
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 838 7162
imp 7163 89
= 112 841
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 838 7169
imp 7170 89
imp 7164 7171
imp 6489 7172
all 7173
all 7174
imp 7175 89
imp 7157 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 6516 7181
imp 7142 7182
imp 7135 7183
= 233 628
imp 7185 89
all 7186
imp 7187 89
= 59 635
imp 7189 89
all 7190
imp 7191 89
imp 450 7192
imp 415 7193
all 7194
= 5 5266
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 5264 7200
imp 7201 89
= 635 5222
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 5220 7207
imp 7208 89
= 112 5222
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 5220 7214
imp 7215 89
imp 7209 7216
imp 627 7217
all 7218
all 7219
imp 7220 89
imp 7202 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 6670 7226
imp 7195 7227
imp 7188 7228
all 7229
= 806 637
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 634 7235
imp 7236 89
imp 7237 651
imp 627 7238
all 7239
all 7240
imp 7241 89
imp 623 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 450 7247
imp 616 7248
imp 609 7249
all 7250
all 7251
spec 667 5 1495
spec 7252 112 7253
spec 7230 17 7254
spec 7184 1 7255
mp 491 7256 1495
= 8 635
imp 7258 89
all 7259
imp 7260 89
imp 7261 7139
imp 415 7262
spec 7263 1 1495
mp 415 7264 1495
= 128 628
imp 7266 89
all 7267
imp 7268 89
= 25 262
imp 7270 89
all 7271
imp 7272 89
imp 6512 108
imp 7273 7274
spec 125 1 1495
spec 124 112 7276
spec 7275 262 7277
mp 495 7278 1495
mp 7269 7279 1495
mp 6670 7265 7280
intro 7281
intro 7282
gen 7283
mp 502 7257 7284
= 6535 127
imp 7286 89
all 7287
imp 7288 89
= 25 806
imp 7290 89
all 7291
imp 7292 89
imp 6554 108
imp 7293 7294
spec 124 628 7276
spec 7295 112 7296
= 7 3358
imp 7298 89
all 7299
imp 7300 89
+ 3363 5
= 806 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7301 7307
imp 7308 89
= 8 806
imp 7310 89
all 7311
imp 7312 89
imp 7309 7313
= 8 839
imp 7315 89
all 7316
imp 7317 89
imp 848 7318
all 7319
= 8 1549
imp 7321 89
all 7322
imp 7323 89
imp 6314 7324
all 7325
all 7326
spec 672 628 1495
spec 7327 262 7328
spec 7320 17 7329
spec 7314 1 7330
mp 3822 7331 1495
mp 7261 7297 7332
mp 7289 7333 1495
mp 495 7285 7334
= 169 874
imp 7336 89
all 7337
imp 7338 89
imp 5454 7171
imp 7339 7340
all 7341
all 7342
imp 7343 89
all 7344
imp 7345 89
spec 7344 1 1495
= 5 262
imp 7348 89
= 781 635
imp 7350 89
all 7351
imp 7352 89
= 628 6379
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 6378 7358
imp 7359 89
= 127 6379
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 6378 7365
imp 7366 89
imp 7360 7367
imp 7353 7368
= 262 5222
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 5220 7374
imp 7375 89
imp 7209 7376
imp 6606 7377
all 7378
spec 7379 5 1495
spec 7369 1 7380
mp 799 7381 1495
= 7 5377
imp 7383 89
all 7384
imp 7385 89
+ 5382 5
= 1620 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7386 7392
imp 7393 89
imp 7394 7360
imp 7353 7395
imp 5512 7209
imp 6606 7397
all 7398
spec 7399 5 1495
spec 7396 1 7400
mp 799 7401 1495
mp 5229 7402 1495
mp 6847 7382 7403
intro 7404
= 25 628
imp 7406 89
all 7407
imp 7408 89
imp 2319 89
imp 7410 7042
imp 121 7411
spec 210 5 1495
spec 7412 262 7413
= 781 6
imp 7415 89
all 7416
imp 7417 89
imp 7418 121
spec 438 5 1495
spec 7419 262 7420
mp 7103 7421 1495
mp 7409 7414 7422
mp 7349 7423 1495
mp 799 7405 7424
mp 6732 1495 7425
intro 7426
* 6 806
s 7428
= 169 7429
imp 7430 89
all 7431
imp 7432 89
* 1 7429
+ 7434 17
= 127 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7433 7440
imp 7441 89
= 1 17
refl 5
law 7444
subst 7443 5 262 1495 7445
* 1145 839
s 7447
= 7 7448
imp 7449 89
all 7450
imp 7451 89
* 1 7448
+ 7453 5
= 1549 7454
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 7452 7459
imp 7460 89
* 874 806
s 7462
= 7 7463
imp 7464 89
all 7465
imp 7466 89
* 1 7463
+ 7468 5
= 127 7469
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 7467 7474
imp 7475 89
= 678 7448
imp 7477 89
all 7478
imp 7479 89
+ 7453 127
= 1549 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7480 7486
imp 7487 89
* 874 1549
s 7489
= 1374 7490
imp 7491 89
all 7492
imp 7493 89
* 1 7490
+ 7495 262
= 1620 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7494 7501
imp 7502 89
= 7 7490
imp 7504 89
all 7505
imp 7506 89
+ 7495 5
= 1620 7508
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 7507 7513
imp 7514 89
imp 7515 2698
imp 7503 7516
* 952 1620
s 7518
= 169 7519
imp 7520 89
all 7521
imp 7522 89
* 1 7519
+ 7524 17
= 2386 7525
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
imp 7523 7530
imp 7531 89
= 7 7519
imp 7533 89
all 7534
imp 7535 89
+ 7524 5
= 2386 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
imp 7544 104
imp 7532 7545
all 7546
* 249 2386
s 7548
= 169 7549
imp 7550 89
all 7551
imp 7552 89
* 1 7549
+ 7554 17
= 2504 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7553 7560
imp 7561 89
= 7 7549
imp 7563 89
all 7564
imp 7565 89
+ 7554 5
= 2504 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7566 7572
imp 7573 89
imp 7574 104
imp 7562 7575
all 7576
all 7577
= 2701 264
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 261 7583
imp 7584 89
= 2701 733
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 732 7590
imp 7591 89
imp 7592 104
imp 7585 7593
all 7594
all 7595
all 7596
spec 746 839 1495
spec 7597 806 7598
spec 7578 262 7599
spec 7547 112 7600
spec 7517 1 7601
mp 7488 7602 1495
mp 7461 7603 1495
subst 7476 112 1 7604 1495
intro 7605
* 6 1549
s 7607
= 169 7608
imp 7609 89
all 7610
imp 7611 89
* 1 7608
+ 7613 17
= 1620 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7612 7619
imp 7620 89
= 1 628
refl 262
law 7623
subst 7622 262 5 7446 7624
subst 7621 5 262 7625 1495
mp 7461 7606 7626
subst 7442 262 5 7446 7627
mp 6732 1495 7628
intro 7629
mp 7349 7427 7630
intro 7631
dne 7632
intro 7633
intro 7634
gen 7635
gen 7636
mp 7107 7347 7637
intro 7638
intro 7639
mp 7126 1495 1495
intro 7641
intro 7642
mp 7128 1495 7643
intro 7644
dne 7645
mp 7126 7640 7646
intro 7647
mp 7122 1495 1495
intro 7649
intro 7650
mp 7128 1495 7651
intro 7652
dne 7653
mp 7122 7648 7654
intro 7655
mp 7129 7656 1495
mp 7346 1495 7657
intro 7658
gen 7659
mp 7131 7335 7660
intro 7661
dne 7662
mp 7110 1495 7663
intro 7664
gen 7665
mp 7082 7099 7666
intro 7667
dne 7668
mp 7080 1495 7669
intro 7670
gen 7671
mp 6970 7069 7672
intro 7673
dne 7674
intro 7675
= 25 168
imp 7677 89
all 7678
imp 7679 89
imp 186 108
imp 7680 7681
spec 124 193 7276
spec 7682 17 7683
spec 102 1 1495
mp 102 7684 7685
mp 554 7686 1495
mp 450 7676 7687
intro 7688
intro 7689
gen 7690
mp 6994 7068 7691
mp 6973 6981 7692
intro 7693
intro 7694
intro 7695
gen 7696
gen 7697
gen 7698
gen 7699
mp 780 6960 7700
intro 7701
+ 586 5
= 7703 262
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 732 7708
imp 7709 89
+ 586 17
= 7711 262
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 261 7716
imp 7717 89
= 781 5464
imp 7719 89
all 7720
imp 7721 89
* 5464 1
+ 7723 112
= 7724 628
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7722 7729
imp 7730 89
+ 7723 5
= 7732 628
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 5468 7737
imp 7738 89
imp 7739 2319
imp 7731 7740
* 7144 1
+ 7742 17
= 7743 635
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7148 7748
imp 7749 89
= 7 7144
imp 7751 89
all 7752
imp 7753 89
+ 7742 5
= 7755 635
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7754 7760
imp 7761 89
imp 7762 104
imp 7750 7763
all 7764
= 703 806
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 702 7770
imp 7771 89
= 360 806
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 358 7777
imp 7778 89
imp 7779 104
imp 7772 7780
all 7781
all 7782
spec 722 127 1495
spec 7783 373 7784
spec 7765 5 7785
spec 7741 1 7786
imp 5477 7739
* 630 1
+ 7789 5
= 7790 635
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 634 7795
imp 7796 89
imp 644 7797
all 7798
= 806 389
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 378 7804
imp 7805 89
= 380 806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 378 7811
imp 7812 89
imp 7806 7813
all 7814
all 7815
spec 727 127 1495
spec 7816 112 7817
spec 7799 17 7818
spec 7788 5 7819
mp 271 7820 1495
mp 7718 7787 7821
spec 7788 1 7819
mp 740 7823 1495
mp 7710 7822 7824
intro 7825
intro 7826
gen 7827
gen 7828
gen 7829
gen 7830
gen 7831
mp 747 7702 7832
intro 7833
mp 378 1495 1495
intro 7835
intro 7836
mp 395 1495 7837
intro 7838
dne 7839
mp 378 1495 7840
mp 393 1495 1495
intro 7842
intro 7843
mp 395 1495 7844
intro 7845
dne 7846
spec 7713 1 1495
* 257 5
+ 7849 17
= 7850 1
subst 2607 127 389 1495 2609
= 7850 42
= 586 263
spec 66 374 1495
spec 7854 1 7855
refl 380
law 7857
subst 7853 379 388 7856 7858
subst 7851 389 127 7852 7859
mp 381 7848 7860
intro 7861
mp 7715 1495 7862
intro 7863
gen 7864
mp 392 7847 7865
intro 7866
dne 7867
mp 384 7841 7868
intro 7869
intro 7870
gen 7871
gen 7872
gen 7873
gen 7874
mp 728 7834 7875
intro 7876
imp 689 89
all 7878
+ 684 17
= 685 7880
+ 1 127
= 7882 2611
imp 7883 2600
+ 1 262
= 7885 13
= 262 5
imp 7886 7887
all 7888
spec 46 112 1495
spec 7889 17 7890
spec 7884 684 7891
+ 3052 127
= 7893 1
* 679 1
+ 7895 112
+ 3052 112
= 7896 7897
imp 450 2319
imp 121 7899
spec 214 5 1495
spec 7900 1 7901
= 781 679
imp 7903 89
all 7904
imp 7905 89
= 678 1145
imp 7907 89
all 7908
imp 7909 89
+ 922 112
= 7911 628
+ 7895 127
= 7913 628
imp 7914 204
imp 7912 7915
imp 7910 7916
= 1374 874
imp 7918 89
all 7919
imp 7920 89
+ 1146 127
= 7922 635
* 1145 1
+ 7924 262
= 7925 635
imp 7926 204
imp 7923 7927
imp 7921 7928
all 7929
= 1704 952
imp 7931 89
all 7932
imp 7933 89
+ 1705 262
= 7935 806
* 874 1
+ 7937 17
= 7938 806
imp 7939 204
imp 7936 7940
imp 7934 7941
all 7942
all 7943
= 678 1176
imp 7945 89
all 7946
imp 7947 89
+ 1814 112
= 7949 839
* 952 1
+ 7951 17
= 7952 839
imp 7953 204
imp 7950 7954
imp 7948 7955
all 7956
all 7957
all 7958
= 685 1549
= 688 1549
imp 7961 204
imp 7960 7962
imp 683 7963
all 7964
all 7965
all 7966
all 7967
spec 697 262 1495
spec 7968 127 7969
spec 7959 17 7970
spec 7944 112 7971
spec 7930 1 7972
spec 7917 5 7973
mp 7906 7974 1495
mp 689 7975 1495
mp 686 7976 1495
mp 108 7902 7977
= 1374 1145
imp 7979 89
all 7980
imp 7981 89
= 7893 628
= 7896 628
imp 7984 450
imp 7983 7985
imp 7982 7986
= 1704 874
imp 7988 89
all 7989
imp 7990 89
+ 1146 262
= 7992 635
+ 7924 127
= 7994 635
imp 7995 204
imp 7993 7996
imp 7991 7997
all 7998
= 2643 952
imp 8000 89
all 8001
imp 8002 89
+ 1705 628
= 8004 806
imp 8005 7940
imp 8003 8006
all 8007
all 8008
spec 7959 112 7970
spec 8009 17 8010
spec 7999 5 8011
spec 7987 1 8012
mp 683 8013 1495
mp 686 8014 1495
mp 689 8015 1495
mp 204 7978 8016
subst 7443 5 1 8017 7445
subst 2320 1 5 8018 2324
refl 7880
law 8020
subst 7898 5 1 8019 8021
= 1 7911
refl 688
law 8024
subst 8023 688 262 1495 8025
subst 2602 688 7880 8022 8026
subst 7894 262 7880 8027 1495
mp 7881 7892 8028
mp 2385 1495 8029
intro 8030
gen 8031
mp 7879 1495 8032
intro 8033
dne 8034
mp 37 1495 8035
intro 8036
gen 8037
mp 706 1495 8038
intro 8039
dne 8040
intro 8041
mp 714 1495 1495
intro 8043
intro 8044
mp 716 1495 8045
intro 8046
dne 8047
mp 714 8042 8048
intro 8049
mp 358 1495 1495
intro 8051
intro 8052
mp 716 1495 8053
intro 8054
dne 8055
mp 358 8050 8056
intro 8057
mp 717 8058 1495
intro 8059
mp 707 1495 1495
intro 8061
intro 8062
mp 709 1495 8063
intro 8064
dne 8065
mp 707 8060 8066
intro 8067
mp 702 1495 1495
intro 8069
intro 8070
mp 709 1495 8071
intro 8072
dne 8073
mp 702 8068 8074
intro 8075
mp 710 8076 1495
intro 8077
intro 8078
gen 8079
gen 8080
gen 8081
gen 8082
mp 723 7877 8083
intro 8084
s 7893
+ 8086 1
= 8087 7893
imp 8088 89
all 8089
imp 8090 89
spec 181 685 1495
+ 7911 1
= 8093 7893
imp 8094 89
all 8095
imp 8096 89
= 8087 7911
imp 8098 89
all 8099
imp 8100 89
+ 3325 262
s 8102
+ 8103 1
* 1145 17
+ 8105 127
= 8104 8106
imp 8107 89
all 8108
imp 8109 89
+ 8106 1
= 8111 5
imp 8112 89
all 8113
imp 8114 89
= 8104 5
imp 8116 89
all 8117
imp 8118 89
imp 8115 8119
imp 8110 8120
+ 3855 628
s 8122
+ 8123 1
= 8124 17
imp 8125 89
all 8126
imp 8127 89
= 8124 5
imp 8129 89
all 8130
imp 8131 89
imp 108 8132
imp 8128 8133
all 8134
s 685
spec 125 8136 1495
spec 8135 688 8137
spec 8121 685 8138
+ 3052 679
+ 8140 1
= 8141 7911
imp 8142 89
all 8143
imp 8144 89
= 8087 8140
imp 8146 89
all 8147
imp 8148 89
+ 3325 1145
= 8104 8150
imp 8151 89
all 8152
imp 8153 89
+ 8150 1
= 8155 5
imp 8156 89
all 8157
imp 8158 89
imp 8159 8119
imp 8154 8160
+ 684 677
spec 8135 8162 8137
spec 8161 688 8163
+ 3052 677
+ 8165 1
= 8166 8140
imp 8167 89
all 8168
imp 8169 89
= 8087 8165
imp 8171 89
all 8172
imp 8173 89
+ 3325 679
= 8104 8175
imp 8176 89
all 8177
imp 8178 89
+ 8175 1
= 8180 5
imp 8181 89
all 8182
imp 8183 89
imp 8184 8119
imp 8179 8185
+ 684 249
spec 8135 8187 8137
spec 8186 8162 8188
= 8136 8187
= 8086 1
imp 8191 8119
spec 110 8136 1495
spec 8192 8187 8193
= 1 8165
addS 684 112
law 8196
refl 8187
law 8198
subst 8195 8187 8136 8197 8199
mp 8190 8194 8200
mp 8174 8189 8201
+ 3052 1
= 8203 3052
imp 8204 89
all 8205
imp 8206 89
+ 3325 1
= 8208 3325
imp 8209 89
all 8210
imp 8211 89
+ 3325 5
= 8180 8213
imp 8214 89
all 8215
imp 8216 89
imp 5667 8217
imp 8212 8218
+ 3855 1
= 8220 3855
imp 8221 89
all 8222
imp 8223 89
+ 3855 17
+ 8225 1
+ 3855 5
= 8226 8227
imp 8228 89
all 8229
imp 8230 89
imp 108 8231
imp 8224 8232
all 8233
+ 3908 1
= 8235 112
imp 8236 89
all 8237
imp 8238 89
+ 3908 17
+ 8240 1
= 8241 135
imp 8242 89
all 8243
imp 8244 89
imp 108 8245
imp 8239 8246
all 8247
all 8248
spec 144 684 1495
spec 8249 684 8250
spec 8234 249 8251
spec 8219 677 8252
spec 92 684 1495
mp 8207 8253 8254
mp 683 8255 1495
mp 8170 8202 8256
mp 8149 8164 8257
+ 922 1
= 8259 7911
imp 8260 89
all 8261
imp 8262 89
= 8141 922
imp 8264 89
all 8265
imp 8266 89
= 8155 8105
imp 8268 89
all 8269
imp 8270 89
+ 8105 1
= 8272 5
imp 8273 89
all 8274
imp 8275 89
imp 8276 8159
imp 8271 8277
+ 3855 874
+ 8279 1
= 8280 17
imp 8281 89
all 8282
imp 8283 89
= 8280 5
imp 8285 89
all 8286
imp 8287 89
imp 108 8288
imp 8284 8289
all 8290
spec 125 8162 1495
spec 8291 687 8292
spec 8278 688 8293
* 679 168
+ 8295 1
= 8296 922
imp 8297 89
all 8298
imp 8299 89
= 8141 8295
imp 8301 89
all 8302
imp 8303 89
* 1145 249
= 8155 8305
imp 8306 89
all 8307
imp 8308 89
+ 8305 1
= 8310 5
imp 8311 89
all 8312
imp 8313 89
imp 8314 8159
imp 8309 8315
* 677 6
spec 8291 8317 8292
spec 8316 687 8318
= 8162 8317
= 8140 1
imp 8321 8159
spec 110 8162 1495
spec 8322 8317 8323
= 1 8295
mulS 677 5
law 8326
refl 8317
law 8328
subst 8325 8317 8162 8327 8329
mp 8320 8324 8330
mp 8304 8319 8331
= 1374 679
imp 8333 89
all 8334
imp 8335 89
= 1704 1145
imp 8337 89
all 8338
imp 8339 89
= 8310 1146
imp 8341 89
all 8342
imp 8343 89
imp 7042 8344
imp 8340 8345
= 2643 874
imp 8347 89
all 8348
imp 8349 89
* 874 17
+ 8351 1
= 8352 1705
imp 8353 89
all 8354
imp 8355 89
imp 108 8356
imp 8350 8357
all 8358
+ 952 1
= 8360 112
imp 8361 89
all 8362
imp 8363 89
* 952 17
+ 8365 1
= 8366 148
imp 8367 89
all 8368
imp 8369 89
imp 108 8370
imp 8364 8371
all 8372
all 8373
spec 157 677 1495
spec 8374 677 8375
spec 8359 6 8376
spec 8346 1 8377
spec 92 677 1495
mp 8336 8378 8379
mp 186 8380 1495
mp 8300 8332 8381
mp 8267 8294 8382
= 688 688
spec 8261 17 1495
mp 8384 8385 8025
intro 8386
mp 8263 8383 8387
mp 8145 8258 8388
mp 8101 8139 8389
= 688 685
= 7911 1
imp 8392 8115
spec 110 688 1495
spec 8393 685 8394
= 1 7893
refl 685
law 8397
subst 8396 685 262 1495 8398
subst 8392 262 685 8399 1495
mp 8391 8395 8400
mp 8097 8390 8401
mp 8091 8092 8402
intro 8403
imp 204 89
spec 675 1 1495
spec 674 5 8406
mp 8405 8407 1495
mp 186 8404 8408
intro 8409
dne 8410
intro 8411
intro 8412
intro 8413
gen 8414
gen 8415
gen 8416
gen 8417
gen 8418
gen 8419
mp 698 8085 8420
intro 8421
imp 2320 89
spec 210 1 1495
spec 209 5 8424
imp 458 450
spec 206 5 1495
spec 8426 1 8427
mp 200 8428 1495
mp 204 8425 8429
imp 2319 121
spec 110 5 1495
spec 8431 1 8432
subst 2320 1 5 1495 2324
mp 104 8433 8434
mp 108 1495 8435
intro 8436
mp 8423 8430 8437
intro 8438
gen 8439
gen 8440
mp 676 8422 8441
intro 8442
+ 5 388
= 8444 127
spec 7271 388 1495
* 5 257
+ 17 8447
= 8448 1
= 25 42
spec 15 5 1495
spec 8450 388 8451
subst 8449 389 127 7852 8452
mp 8445 8446 8453
intro 8454
mp 7273 1495 8455
intro 8456
gen 8457
mp 392 7847 8458
intro 8459
dne 8460
intro 8461
gen 8462
gen 8463
gen 8464
gen 8465
mp 673 8443 8466
intro 8467
= 7 127
imp 8469 89
all 8470
imp 8471 89
* 5990 1
* 5464 17
s 8474
= 8473 8475
imp 8476 89
all 8477
imp 8478 89
imp 8472 8479
all 8480
imp 8481 89
all 8482
imp 204 499
imp 415 8484
all 8485
* 6 628
s 8487
* 8488 1
* 3275 17
s 8490
= 8489 8491
imp 8492 89
all 8493
imp 8494 89
imp 554 8495
all 8496
imp 8497 89
all 8498
imp 8499 89
imp 8486 8500
imp 491 8501
spec 571 17 1495
spec 8502 5 8503
mp 609 8504 1495
mp 616 8505 1495
+ 5469 112
= 5 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 7722 8512
imp 8513 89
imp 815 6732
imp 799 8515
all 8516
all 8517
imp 8518 89
imp 8514 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
s 7849
* 256 262
+ 8526 17
* 8525 8527
+ 262 8528
= 8529 264
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 261 8534
imp 8535 89
* 7144 112
s 8537
* 7143 635
+ 8539 127
* 8538 8540
+ 635 8541
= 8542 637
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 634 8547
imp 8548 89
imp 644 8549
imp 627 8550
all 8551
all 8552
imp 8553 89
imp 8536 8554
imp 8555 89
s 379
* 373 127
+ 8558 5
* 8557 8559
+ 127 8560
spec 8522 8561 1495
= 25 256
imp 8563 89
all 8564
imp 8565 89
imp 121 7418
spec 175 5 1495
spec 8567 373 8568
= 128 256
imp 8570 89
all 8571
imp 8572 89
= 25 127
imp 8574 89
all 8575
imp 8576 89
= 113 262
imp 8578 89
all 8579
imp 8580 89
imp 6512 121
imp 8581 8582
= 128 17
imp 8584 89
all 8585
imp 8586 89
imp 108 751
imp 8587 8588
all 8589
spec 125 5 1495
spec 8590 112 8591
spec 8583 373 8592
mp 8577 8593 1495
+ 5047 1
= 8595 256
imp 8596 89
all 8597
imp 8598 89
= 128 5047
imp 8600 89
all 8601
imp 8602 89
= 6508 5070
imp 8604 89
all 8605
imp 8606 89
+ 5070 1
= 8608 5
imp 8609 89
all 8610
imp 8611 89
imp 8612 6512
imp 8607 8613
= 6520 17
imp 8615 89
all 8616
imp 8617 89
imp 108 6524
imp 8618 8619
all 8620
spec 125 112 1495
spec 8621 3244 8622
spec 8614 373 8623
= 112 3244
imp 2698 6512
spec 110 112 1495
spec 8626 3244 8627
= 1 5047
spec 56 112 1495
refl 3244
law 8631
subst 8629 3244 112 8630 8632
mp 8625 8628 8633
mp 8603 8624 8634
= 128 127
imp 8636 89
all 8637
imp 8638 89
= 233 249
imp 8640 89
all 8641
imp 8642 89
= 233 677
imp 8644 89
all 8645
imp 8646 89
= 8608 684
imp 8648 89
all 8649
imp 8650 89
imp 6512 8651
imp 8647 8652
= 233 679
imp 8654 89
all 8655
imp 8656 89
+ 4201 1
= 8658 922
imp 8659 89
all 8660
imp 8661 89
imp 108 8662
imp 8657 8663
all 8664
= 8658 148
imp 8666 89
all 8667
imp 8668 89
imp 108 8669
imp 609 8670
all 8671
all 8672
spec 157 51 1495
spec 8673 168 8674
spec 8665 112 8675
spec 8653 112 8676
spec 330 17 1495
mp 8643 8677 8678
spec 92 112 1495
mp 8639 8679 8680
mp 8599 8635 8681
mp 8573 8594 8682
mp 8566 8569 8683
mp 261 1495 8684
* 1 8559
+ 8686 127
* 8687 374
+ 8688 5
= 8561 8689
spec 8531 8687 1495
s 586
* 8692 8527
+ 262 8693
* 1 8527
+ 8695 262
* 8696 257
+ 8697 17
= 8694 8698
s 7723
* 5463 628
+ 8701 5
* 8700 8702
+ 628 8703
* 1 8702
+ 8705 628
* 8706 5464
+ 8707 5
= 8704 8708
all 8709
s 7742
* 7143 17
+ 8712 5
* 8711 8713
+ 17 8714
* 1 8713
+ 8716 17
* 8717 7144
+ 8718 5
= 8715 8719
all 8720
all 8721
spec 584 373 1495
spec 8722 127 8723
spec 8710 5 8724
spec 8699 1 8725
mp 8690 8691 8726
intro 8727
mp 8533 8685 8728
intro 8729
mp 8536 1495 8730
= 7789 8541
imp 8732 89
all 8733
imp 8734 89
* 5260 1
= 8736 5
imp 8737 89
all 8738
imp 8739 89
+ 806 5
= 8741 5266
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
imp 5264 8746
imp 8747 89
imp 8740 8748
imp 5273 8749
+ 8701 112
* 8475 8751
= 169 5279
imp 8753 89
all 8754
imp 8755 89
+ 5284 17
= 839 8757
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 8756 8762
imp 8763 89
* 5279 1
= 8765 5
imp 8766 89
all 8767
imp 8768 89
+ 839 5
= 8770 8757
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8756 8775
imp 8776 89
imp 8769 8777
imp 8764 8778
all 8779
* 3471 1
= 8781 5
imp 8782 89
all 8783
imp 8784 89
+ 1549 5
= 8786 3477
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 3475 8791
imp 8792 89
imp 8785 8793
imp 3484 8794
all 8795
all 8796
= 1620 264
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 261 8802
imp 8803 89
+ 1620 5
= 8805 264
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
imp 261 8810
imp 8811 89
imp 590 8812
imp 8804 8813
all 8814
all 8815
all 8816
spec 604 628 1495
spec 8817 262 8818
spec 8797 5 8819
spec 8780 1 8820
spec 8750 8752 8821
mp 644 8822 1495
= 7789 8538
imp 8824 89
all 8825
imp 8826 89
* 1145 635
s 8828
* 8829 127
s 8830
= 8736 8831
imp 8832 89
all 8833
imp 8834 89
* 8831 5
= 8736 8836
imp 8837 89
all 8838
imp 8839 89
imp 8835 8840
= 8765 17
imp 8842 89
all 8843
imp 8844 89
= 8765 69
imp 8846 89
all 8847
imp 8848 89
imp 8845 8849
all 8850
spec 435 5990 1495
spec 8851 8475 8852
spec 8841 8751 8853
= 7 628
imp 8855 89
all 8856
imp 8857 89
* 6 635
s 8859
* 8860 1
= 8861 8831
imp 8862 89
all 8863
imp 8864 89
imp 8858 8865
spec 8866 5 1495
mp 627 8867 1495
mp 8827 8854 8868
mp 8735 8823 8869
intro 8870
intro 8871
gen 8872
gen 8873
mp 8553 8731 8874
intro 8875
mp 8556 8562 8876
intro 8877
mp 8524 1495 8878
intro 8879
gen 8880
mp 8483 8506 8881
intro 8882
dne 8883
intro 8884
intro 8885
intro 8886
gen 8887
gen 8888
gen 8889
gen 8890
mp 668 8468 8891
intro 8892
mp 261 1495 1495
intro 8894
intro 8895
mp 270 1495 8896
intro 8897
dne 8898
mp 261 1495 8899
mp 268 1495 1495
intro 8901
intro 8902
mp 270 1495 8903
intro 8904
dne 8905
+ 628 17
= 8907 8507
imp 8908 89
all 8909
imp 8910 89
= 7723 17
imp 8912 89
all 8913
+ 635 112
+ 7149 127
= 8915 8916
imp 8917 89
all 8918
imp 8919 89
* 8 5464
+ 8921 112
= 8907 8922
spec 8918 8 1495
* 18 7144
+ 8925 127
= 2611 8926
* 5 5464
+ 8928 112
= 1 635
refl 628
law 8931
subst 8930 628 8929 1495 8932
* 17 7144
+ 8934 127
+ 8935 1
= 8936 8926
* 7144 5
= 1 8938
refl 7723
law 8940
subst 8939 7723 17 1495 8941
subst 2858 17 7723 8942 2927
+ 8935 8938
= 8944 1
* 127 262
* 1 8946
* 1 262
* 5 8946
* 5 262
+ 8950 112
+ 8949 8951
+ 5 8952
+ 8948 8953
+ 8947 8954
+ 1 8955
= 1 8926
= 8926 1
+ 8949 8950
+ 5 8959
+ 8948 8960
+ 8947 8961
+ 1 8962
+ 8963 112
* 262 628
* 5 8965
* 5 628
* 17 8965
* 17 628
+ 8968 8969
+ 17 8970
+ 8967 8971
+ 8966 8972
+ 5 8973
+ 8974 127
= 8975 1
+ 8962 112
+ 1 8977
+ 8973 127
+ 5 8979
= 8980 8
= 8979 1
+ 8961 112
+ 8947 8983
+ 8972 127
+ 8966 8985
+ 8966 1
= 8986 8987
= 8985 1
+ 8960 112
+ 8948 8990
+ 8971 127
+ 8967 8992
+ 8967 1
= 8993 8994
= 8992 1
+ 8959 112
+ 5 8997
+ 8970 127
+ 17 8999
= 9000 25
+ 8970 1
+ 8969 1
+ 8968 9003
= 9002 9004
* 628 635
* 112 9006
+ 9007 5
+ 9008 1
+ 9007 8
= 9009 9010
all 9011
spec 23 8949 1495
spec 9012 8950 9013
spec 9005 112 9014
refl 8998
law 9016
subst 9001 8997 8952 9015 9017
+ 8971 1
+ 17 9002
= 9019 9020
+ 112 8
= 159 9022
all 9023
spec 23 5 1495
spec 9024 8959 9025
spec 9021 112 9026
subst 8996 8998 8953 9018 9027
refl 8991
law 9029
subst 8995 8990 8953 9028 9030
+ 8972 1
+ 8967 9019
= 9032 9033
* 17 635
+ 9035 5
+ 9036 1
+ 9035 8
= 9037 9038
all 9039
spec 23 8948 1495
spec 9040 8960 9041
spec 9034 112 9042
subst 8989 8991 8954 9031 9043
refl 8984
law 9045
subst 8988 8983 8954 9044 9046
+ 8973 1
+ 8966 9032
= 9048 9049
* 17 9006
+ 9051 5
+ 9052 1
+ 9051 8
= 9053 9054
all 9055
spec 23 8947 1495
spec 9056 8961 9057
spec 9050 112 9058
subst 8982 8984 8955 9047 9059
refl 8978
law 9061
subst 8981 8977 8955 9060 9062
+ 8974 1
+ 5 9048
= 9064 9065
spec 23 1 1495
spec 22 8962 9067
spec 9066 112 9068
subst 8976 8978 8956 9063 9069
= 8926 7882
= 8925 1
+ 8946 262
+ 51 9073
* 13 9074
+ 8965 628
+ 51 9076
* 5773 9077
= 9078 1
+ 8947 8948
+ 1 9080
+ 9081 8960
+ 8966 8967
+ 5 9083
+ 9084 8971
= 9085 1
+ 9080 8960
+ 1 9087
+ 9083 8971
+ 5 9089
= 9090 8
+ 9083 1
+ 8966 8994
= 9092 9093
spec 9056 8948 9057
spec 9094 8960 9095
refl 9088
law 9097
subst 9091 9087 8962 9096 9098
+ 9084 1
+ 5 9092
= 9100 9101
spec 22 9080 9067
spec 9102 8960 9103
subst 9086 9088 8963 9099 9104
* 1 9074
* 5 9074
+ 9106 9107
* 5 9077
* 17 9077
+ 9109 9110
= 9111 1
+ 9081 9107
+ 9084 9110
= 9114 9100
= 9110 1
* 5 51
* 5 9073
+ 9117 9118
* 17 51
* 17 9076
+ 9120 9121
= 9122 1
+ 5 9118
+ 17 9121
= 9125 25
+ 8965 1
* 17 9127
+ 8968 70
= 9128 9129
* 112 8
+ 148 424
= 9131 9132
all 9133
spec 74 5 1495
spec 9134 8946 9135
spec 9130 262 9136
refl 9124
law 9138
subst 9126 9118 8959 9137 9139
+ 1 9121
= 9122 9141
spec 53 5 1495
refl 9119
law 9144
subst 9142 9117 5 9143 9145
subst 9123 9124 8960 9140 9146
* 17 233
+ 9120 70
= 9148 9149
spec 9134 51 9135
spec 9150 9073 9151
subst 9116 9119 8960 9147 9152
refl 9113
law 9154
subst 9115 9107 8960 9153 9155
+ 1 9110
= 9111 9157
= 9109 1
* 1 9073
+ 52 9160
* 5 9076
+ 9117 9162
= 9163 1
+ 1 9160
+ 5 9162
= 9166 8
* 5 9127
+ 8966 59
= 9168 9169
spec 74 1 1495
spec 73 8946 9171
spec 9170 262 9172
refl 9165
law 9174
subst 9167 9160 9080 9173 9175
+ 1 9162
= 9163 9177
spec 53 1 1495
refl 9161
law 9180
subst 9178 52 1 9179 9181
subst 9164 9165 9081 9176 9182
* 5 233
+ 9117 59
= 9184 9185
spec 73 51 9171
spec 9186 9073 9187
subst 9159 9161 9081 9183 9188
refl 9108
law 9190
subst 9158 9106 9081 9189 9191
subst 9112 9113 9082 9156 9192
* 5773 1
+ 59 70
= 9194 9195
spec 80 1 1495
spec 79 5 9197
spec 9196 9074 9198
subst 9079 9108 9082 9193 9199
subst 9079 9082 8963 9105 9200
* 13 5464
* 5773 7144
= 9203 9194
= 7144 1
+ 9073 51
+ 9076 51
= 9207 1
+ 51 262
+ 8946 9209
+ 8965 233
+ 51 9127
= 9211 9212
+ 9006 8
+ 9006 1
+ 5 9215
= 9214 9216
all 9217
spec 34 8946 1495
spec 9218 51 9219
spec 9213 262 9220
+ 262 51
+ 8946 9222
+ 628 51
+ 8965 9224
= 9225 9127
+ 1 628
= 6520 9227
spec 15 262 1495
spec 9228 51 9229
refl 9223
law 9231
subst 9226 9222 9209 9230 9232
+ 9076 1
+ 8965 6520
= 9234 9235
+ 9006 5
+ 9237 1
= 9238 9214
all 9239
spec 23 8946 1495
spec 9240 262 9241
spec 9236 51 9242
subst 9208 9223 9210 9233 9243
subst 9208 9210 9074 9221 9244
s 9073
= 1 9207
+ 9073 0
s 9248
+ 9076 0
s 9250
= 9251 193
add0 9073
law 9253
refl 9249
law 9255
subst 9252 9248 9073 9254 9256
addS 9073 0
law 9258
subst 9208 9249 9246 9257 9259
refl 9206
law 9261
subst 9247 9206 9246 9260 9262
= 7144 193
= 7143 1
+ 51 127
* 9266 262
* 9209 628
= 9268 1
+ 262 8946
spec 9228 8946 9229
+ 5070 8946
* 51 628
+ 9273 8965
+ 1 8965
= 9274 9275
spec 56 262 1495
refl 9272
law 9278
subst 9276 5070 262 9277 9279
* 9209 1
* 262 1
+ 55 9282
= 9281 9283
+ 51 5
* 9285 1
+ 55 59
= 9286 9287
all 9288
spec 80 51 1495
spec 9289 127 9290
spec 9284 262 9291
subst 9269 9272 9270 9280 9292
subst 9269 9270 9073 9271 9293
* 1 628
= 7143 9295
= 679 1
+ 127 51
= 6508 7885
spec 15 127 1495
spec 9299 51 9300
= 1 9222
= 9222 1
+ 127 0
s 9304
+ 262 0
s 9306
= 9307 193
add0 127
law 9309
refl 9305
law 9311
subst 9308 9304 127 9310 9312
addS 127 0
law 9314
subst 9303 9305 677 9313 9315
refl 9298
law 9317
subst 9302 9298 677 9316 9318
subst 9297 9298 9266 9301 9319
refl 5463
law 9321
subst 9296 677 9266 9320 9322
subst 9265 9267 9073 9294 9323
refl 5464
law 9325
subst 9264 5463 9073 9324 9326
subst 9205 9246 9206 9263 9327
subst 9205 9206 9074 9245 9328
refl 9202
law 9330
subst 9204 5464 9074 9329 9331
= 8925 7149
spec 8450 1 8451
refl 8921
law 9335
subst 9333 8 13 9334 9336
subst 9072 9202 9075 9332 9337
subst 9072 9075 8963 9201 9338
refl 8922
law 9340
subst 9071 8921 8963 9339 9341
subst 8958 8964 8956 9070 9342
subst 8957 8922 8956 9343 9341
+ 8953 9081
+ 8969 127
+ 8968 9346
+ 17 9347
+ 9348 9084
= 9349 1
+ 8948 8952
+ 8947 9351
+ 1 9352
+ 5 9353
+ 8967 9347
+ 8966 9355
+ 5 9356
+ 17 9357
= 9358 1
+ 5 9352
+ 1 9360
+ 17 9356
+ 5 9362
= 9363 8
= 9362 1
+ 5 9351
+ 8947 9366
+ 17 9355
+ 8966 9368
= 9369 8987
+ 17 8994
+ 8967 25
= 9371 9372
+ 5 113
= 9022 9374
all 9375
spec 34 5 1495
spec 9376 8948 9377
spec 9373 8952 9378
refl 9367
law 9380
subst 9370 9366 8954 9379 9381
+ 17 8987
+ 8966 25
= 9383 9384
spec 9376 8947 9377
spec 9385 9351 9386
subst 9365 9367 8955 9382 9387
refl 9361
law 9389
subst 9364 9360 8955 9388 9390
spec 9376 1 9377
spec 32 9352 9392
subst 9359 9361 8956 9391 9393
+ 8952 9081
+ 5 9395
+ 9347 9084
+ 17 9397
= 9398 25
= 9397 1
+ 8948 8951
+ 8947 9401
+ 1 9402
+ 8949 9403
+ 8967 9346
+ 8966 9405
+ 5 9406
+ 8968 9407
= 9408 1
+ 8949 9402
+ 1 9410
+ 8968 9406
+ 5 9412
= 9413 8
= 9412 1
+ 8949 9401
+ 8947 9416
+ 8968 9405
+ 8966 9418
= 9419 8987
+ 8968 8994
+ 8968 1
+ 8967 9422
= 9421 9423
+ 9007 1
+ 5 9425
= 9010 9426
all 9427
spec 34 8949 1495
spec 9428 8948 9429
spec 9424 8951 9430
refl 9417
law 9432
subst 9420 9416 9351 9431 9433
+ 8968 8987
+ 8966 9422
= 9435 9436
spec 9428 8947 9429
spec 9437 9401 9438
subst 9415 9417 9352 9434 9439
refl 9411
law 9441
subst 9414 9410 9352 9440 9442
+ 8968 8
+ 5 9422
= 9444 9445
spec 9428 1 9429
spec 9446 9402 9447
subst 9409 9411 9353 9443 9448
+ 8951 9081
+ 8949 9450
+ 9346 9084
+ 8968 9452
= 9453 9422
= 9452 1
+ 8948 112
+ 8947 9456
+ 1 9457
+ 8950 9458
+ 8967 127
+ 8966 9460
+ 5 9461
+ 8969 9462
= 9463 1
+ 8950 9457
+ 1 9465
+ 8969 9461
+ 5 9467
= 9468 8
= 9467 1
+ 8950 9456
+ 8947 9471
+ 8969 9460
+ 8966 9473
= 9474 8987
+ 8969 8994
+ 8967 9003
= 9476 9477
* 112 635
+ 9479 8
+ 9479 1
+ 5 9481
= 9480 9482
all 9483
spec 34 8950 1495
spec 9484 8948 9485
spec 9478 112 9486
refl 9472
law 9488
subst 9475 9471 9401 9487 9489
+ 8969 8987
+ 8966 9003
= 9491 9492
spec 9484 8947 9485
spec 9493 9456 9494
subst 9470 9472 9402 9490 9495
refl 9466
law 9497
subst 9469 9465 9402 9496 9498
+ 8969 8
+ 5 9003
= 9500 9501
spec 9484 1 9485
spec 9502 9457 9503
subst 9464 9466 9403 9499 9504
+ 112 9081
+ 8950 9506
+ 127 9084
+ 8969 9508
= 9509 9003
= 9508 1
+ 112 9080
+ 1 9512
+ 127 9083
+ 5 9514
= 9515 8
= 9514 1
+ 112 8948
+ 8947 9518
+ 127 8967
+ 8966 9520
= 9521 8987
= 128 7882
spec 15 112 1495
spec 9523 8948 9524
refl 9519
law 9526
subst 9522 9518 9456 9525 9527
+ 127 8987
+ 8966 128
= 9529 9530
+ 262 8
+ 5 6508
= 9532 9533
all 9534
spec 34 112 1495
spec 9535 8947 9536
spec 9531 8948 9537
subst 9517 9519 9457 9528 9538
refl 9513
law 9540
subst 9516 9512 9457 9539 9541
+ 127 8
+ 5 128
= 9543 9544
spec 9535 1 9536
spec 9545 9080 9546
subst 9511 9513 9458 9542 9547
refl 9507
law 9549
subst 9510 9506 9458 9548 9550
+ 9346 1
+ 8969 128
= 9552 9553
+ 9479 5
+ 9555 1
= 9556 9480
all 9557
spec 23 8950 1495
spec 9558 112 9559
spec 9554 9081 9560
subst 9455 9507 9459 9551 9561
subst 9455 9459 9403 9505 9562
refl 9451
law 9564
subst 9454 9450 9403 9563 9565
+ 9347 1
+ 8968 9552
= 9567 9568
spec 9012 8951 9013
spec 9569 9081 9570
subst 9400 9451 9404 9566 9571
subst 9400 9404 9353 9449 9572
refl 9396
law 9574
subst 9399 9395 9353 9573 9575
+ 9348 1
+ 17 9567
= 9577 9578
spec 9024 8952 9025
spec 9579 9081 9580
subst 9350 9396 9354 9576 9581
subst 9350 9354 8956 9394 9582
+ 8953 7723
+ 9348 8938
= 9585 9577
= 8938 1
* 9074 1
* 9077 5
= 9589 1
* 9073 1
+ 55 9591
* 9076 5
+ 218 9593
= 9594 1
+ 1 9591
+ 5 9593
= 9597 8
= 9593 1
* 8946 1
+ 9600 9282
* 8965 5
* 628 5
+ 9602 9603
= 9604 1
+ 8947 9282
+ 8966 9603
= 9607 8987
* 628 1
= 9609 9295
spec 66 262 1495
spec 9610 1 9611
refl 9606
law 9613
subst 9608 9282 8948 9612 9614
+ 1 9603
= 9604 9616
= 9602 1
* 127 8948
* 262 8967
= 9620 1
* 1 127
* 9622 262
* 8950 1
* 5 9282
= 9624 9625
spec 86 1 1495
spec 85 127 9627
spec 9626 262 9628
* 127 1
* 9630 262
* 262 5
* 9632 628
= 9633 9295
= 9282 8948
spec 66 127 1495
spec 9635 1 9636
refl 9631
law 9638
subst 9634 9630 9622 9637 9639
= 1 9633
* 9632 1
* 262 59
= 9642 9643
* 9603 1
* 628 59
= 9645 9646
all 9647
spec 86 127 1495
spec 9648 1 9649
spec 9644 262 9650
subst 9641 9631 9619 9651 9639
subst 9621 9631 9623 9640 9652
subst 9621 9623 8947 9629 9653
* 127 9282
* 262 9603
= 9656 9282
refl 9655
law 9658
subst 9657 9282 8948 9612 9659
* 8965 1
* 262 9609
= 9661 9662
spec 9648 262 9649
spec 9663 1 9664
subst 9618 9655 9619 9660 9665
subst 9618 9619 8947 9654 9666
refl 9601
law 9668
subst 9617 9600 8947 9667 9669
subst 9605 9606 9080 9615 9670
* 9076 1
+ 9661 9609
= 9672 9673
* 9237 1
* 9006 1
+ 9676 59
= 9675 9677
all 9678
spec 80 8946 1495
spec 9679 262 9680
spec 9674 1 9681
subst 9599 9601 9080 9671 9682
refl 9596
law 9684
subst 9598 9591 9080 9683 9685
+ 1 9593
= 9594 9687
spec 56 1 1495
refl 9592
law 9690
subst 9688 55 1 9689 9691
subst 9595 9596 9081 9686 9692
* 9077 1
+ 55 9672
= 9694 9695
spec 9289 9073 9290
spec 9696 1 9697
subst 9590 9592 9081 9693 9698
= 8938 64
subst 9700 5464 9074 9329 8941
subst 9587 9588 9081 9699 9701
refl 9584
law 9703
subst 9586 7723 9081 9702 9704
+ 1 8938
= 8944 9706
= 8935 1
= 8935 7882
= 8934 1
= 8934 70
refl 8928
law 9712
subst 9711 5464 9074 9329 9713
subst 9710 9107 8960 9153 9714
refl 8929
law 9716
subst 9709 8928 8960 9715 9717
subst 9708 8990 8953 9028 9718
+ 8929 7723
refl 9720
law 9721
subst 9707 8929 8953 9719 9722
subst 8945 9584 9345 9705 9723
subst 8945 9345 8956 9583 9724
subst 8945 8956 8922 9344 9725
subst 8937 7723 17 8943 9726
subst 8927 8929 628 8933 9727
mp 8923 8924 9728
intro 9729
mp 8920 1495 9730
intro 9731
gen 9732
mp 8914 1495 9733
intro 9734
dne 9735
mp 8911 1495 9736
intro 9737
gen 9738
mp 267 8906 9739
intro 9740
dne 9741
mp 595 8900 9742
intro 9743
intro 9744
intro 9745
gen 9746
gen 9747
gen 9748
gen 9749
gen 9750
mp 605 8893 9751
intro 9752
* 127 112
+ 9754 17
* 782 9755
+ 112 9756
= 9757 1
* 5 112
* 1 9759
* 17 112
* 1 9761
* 112 112
* 17 9763
* 1 9764
+ 17 9761
+ 5 9766
+ 9765 9767
+ 9762 9768
+ 9760 9769
+ 64 9770
* 5 9755
+ 9772 112
* 9773 677
+ 9774 17
= 1 9775
= 9775 1
+ 9765 9766
+ 9762 9778
+ 9760 9779
+ 64 9780
+ 9781 5
* 5 17
* 17 127
* 5 9784
* 112 127
* 5 9786
* 127 127
* 112 9788
* 5 9789
+ 112 9786
+ 9790 9791
+ 9787 9792
+ 9785 9793
+ 9783 9794
+ 9795 17
= 9796 1
+ 9780 5
+ 64 9798
+ 9794 17
+ 9783 9800
+ 9783 1
= 9801 9802
= 9800 1
+ 9779 5
+ 9760 9805
+ 9793 17
+ 9785 9807
+ 9785 1
= 9808 9809
= 9807 1
+ 9778 5
+ 9762 9812
+ 9792 17
+ 9787 9814
+ 9787 1
= 9815 9816
= 9814 1
+ 9766 5
+ 9765 9819
+ 9791 17
+ 9790 9821
+ 9790 1
= 9822 9823
= 9821 1
+ 5 9761
+ 17 9826
+ 112 25
+ 17 113
= 9828 9829
all 9545
spec 34 17 1495
spec 9831 5 9832
spec 9830 9761 9833
+ 9761 5
+ 17 9835
+ 9786 17
+ 112 9837
= 9838 113
+ 9786 1
+ 1 9786
= 9840 9841
spec 15 9761 1495
spec 9842 5 9843
refl 9836
law 9845
subst 9839 9835 9826 9844 9846
+ 9791 1
+ 112 9840
= 9848 9849
+ 6590 1
= 9851 9543
all 9852
spec 23 17 1495
spec 9853 9761 9854
spec 9850 5 9855
subst 9825 9836 9827 9847 9856
subst 9825 9827 9767 9834 9857
refl 9820
law 9859
subst 9824 9819 9767 9858 9860
+ 9792 1
+ 9790 9848
= 9862 9863
* 262 262
* 127 9865
* 17 9866
+ 9867 5
+ 9868 1
+ 9867 8
= 9869 9870
all 9871
spec 23 9765 1495
spec 9872 9766 9873
spec 9864 5 9874
subst 9818 9820 9768 9861 9875
refl 9813
law 9877
subst 9817 9812 9768 9876 9878
+ 9793 1
+ 9787 9862
= 9880 9881
* 17 8946
+ 9883 5
+ 9884 1
+ 9883 8
= 9885 9886
all 9887
spec 23 9762 1495
spec 9888 9778 9889
spec 9882 5 9890
subst 9811 9813 9769 9879 9891
refl 9806
law 9893
subst 9810 9805 9769 9892 9894
+ 9794 1
+ 9785 9880
= 9896 9897
* 112 262
* 17 9899
+ 9900 5
+ 9901 1
+ 9900 8
= 9902 9903
all 9904
spec 23 9760 1495
spec 9905 9779 9906
spec 9898 5 9907
subst 9804 9806 9770 9895 9908
refl 9799
law 9910
subst 9803 9798 9770 9909 9911
+ 9795 1
+ 9783 9896
= 9913 9914
+ 9835 1
+ 9761 8
= 9916 9917
all 9918
spec 23 64 1495
spec 9919 9780 9920
spec 9915 5 9921
subst 9797 9799 9771 9912 9922
= 9775 42
= 9774 1
+ 9762 17
+ 64 9926
+ 51 112
* 9927 9928
+ 9787 112
+ 9783 9930
* 9931 9266
= 9932 1
+ 64 9760
+ 9934 9779
+ 9783 9785
+ 9936 1
+ 9783 9809
= 9937 9938
spec 9919 9760 9920
spec 9939 9779 9940
* 64 9928
* 9926 9928
+ 9942 9943
* 9783 9266
* 9930 9266
+ 9945 9946
= 9947 1
+ 9934 9943
+ 9936 9946
= 9950 9937
= 9946 1
+ 9762 9765
+ 9953 9766
+ 9787 9790
+ 9955 1
+ 9787 9823
= 9956 9957
spec 9888 9765 9889
spec 9958 9766 9959
* 9762 9928
* 17 9928
+ 9961 9962
* 9787 9266
* 112 9266
+ 9964 9965
= 9966 1
+ 9953 9962
+ 9955 9965
= 9969 9956
= 9965 1
+ 9120 9761
* 112 51
+ 9973 9786
= 9974 9841
spec 53 17 1495
refl 9972
law 9977
subst 9975 9120 17 9976 9978
* 112 233
+ 9973 424
= 9980 9981
* 127 8
* 127 5
+ 9984 9630
= 9983 9985
all 9986
spec 74 17 1495
spec 9987 51 9988
spec 9982 112 9989
subst 9971 9972 9766 9979 9990
refl 9968
law 9992
subst 9970 9962 9766 9991 9993
+ 1 9965
= 9966 9995
= 9964 1
* 9762 51
* 9762 112
+ 9998 9999
* 9787 51
* 9787 127
+ 10001 10002
= 10003 1
+ 9762 9999
+ 9787 10002
= 10006 9816
= 10002 1
* 9761 112
* 1 10009
* 9786 127
* 5 10011
= 10012 59
* 9786 1
* 112 9630
= 10014 10015
* 9984 1
* 127 59
= 10017 10018
all 10019
spec 86 17 1495
spec 10020 112 10021
spec 10016 112 10022
refl 10010
law 10024
subst 10013 10009 9764 10023 10025
* 9787 1
* 5 10014
= 10027 10028
spec 85 9761 9627
spec 10029 112 10030
subst 10008 10010 9765 10026 10031
refl 10005
law 10033
subst 10007 9999 9765 10032 10034
+ 1 10002
= 10003 10036
spec 53 9762 1495
refl 10000
law 10039
subst 10037 9998 9762 10038 10040
subst 10004 10005 9953 10035 10041
* 9787 233
+ 10001 10027
= 10043 10044
* 9883 8
* 9883 5
* 9883 1
+ 10047 10048
= 10046 10049
all 10050
spec 74 9762 1495
spec 10051 51 10052
spec 10045 112 10053
subst 9997 10000 9953 10042 10054
refl 9963
law 10056
subst 9996 9961 9953 10055 10057
subst 9967 9968 9954 9994 10058
* 9930 1
+ 10027 424
= 10060 10061
* 9884 1
+ 10048 59
= 10063 10064
all 10065
spec 80 9762 1495
spec 10066 17 10067
spec 10062 9928 10068
subst 9952 9963 9954 10059 10069
subst 9952 9954 9779 9960 10070
refl 9949
law 10072
subst 9951 9943 9779 10071 10073
+ 1 9946
= 9947 10075
= 9945 1
* 64 51
* 64 112
+ 10078 10079
* 9783 51
* 9783 127
+ 10081 10082
= 10083 1
+ 64 10079
+ 9783 10082
= 10086 9802
* 9783 1
* 5 70
= 10088 10089
spec 85 5 9627
spec 10090 112 10091
refl 10085
law 10093
subst 10087 10079 9760 10092 10094
+ 1 10082
= 10083 10096
spec 53 64 1495
refl 10080
law 10099
subst 10097 10078 64 10098 10100
subst 10084 10085 9934 10095 10101
* 9783 233
+ 10081 10088
= 10103 10104
* 9761 8
* 9761 5
* 9761 1
+ 10107 10108
= 10106 10109
all 10110
spec 74 64 1495
spec 10111 51 10112
spec 10105 112 10113
subst 10077 10080 9934 10102 10114
refl 9944
law 10116
subst 10076 9942 9934 10115 10117
subst 9948 9949 9935 10074 10118
* 9931 1
+ 10088 10060
= 10120 10121
* 9835 1
+ 10108 59
= 10123 10124
all 10125
spec 80 64 1495
spec 10126 9926 10127
spec 10122 9928 10128
subst 9933 9944 9935 10119 10129
subst 9933 9935 9781 9941 10130
* 9927 249
* 9931 677
= 10133 10120
= 677 1
+ 112 51
spec 9523 51 9524
= 1 9298
= 9298 1
+ 112 0
s 10140
= 9305 193
add0 112
law 10143
refl 10141
law 10145
subst 10142 10140 112 10144 10146
addS 112 0
law 10148
subst 10139 10141 249 10147 10149
refl 10136
law 10151
subst 10138 10136 249 10150 10152
subst 10135 10136 9928 10137 10153
refl 10132
law 10155
subst 10134 249 9928 10154 10156
* 1 677
= 9774 10158
= 9773 1
+ 64 9762
+ 10161 17
+ 9783 9787
+ 10163 1
+ 9783 9816
= 10164 10165
spec 9919 9762 9920
spec 10166 17 10167
= 9773 2611
= 9772 1
* 1 9826
* 5 25
+ 9783 59
= 10172 10173
spec 73 5 9171
spec 10174 9761 10175
= 9772 59
= 9755 1
= 9755 42
= 9630 9622
spec 66 112 1495
spec 10180 17 10181
refl 574
law 10183
subst 10179 480 9761 10182 10184
subst 10178 9835 9826 9844 10185
refl 577
law 10187
subst 10177 574 9826 10186 10188
subst 10170 10171 10161 10176 10189
refl 578
law 10191
subst 10169 577 10161 10190 10192
subst 10160 10162 9927 10168 10193
refl 579
law 10195
subst 10159 578 9927 10194 10196
subst 9925 10132 9929 10157 10197
subst 9925 9929 9781 10131 10198
refl 580
law 10200
subst 9924 579 9781 10199 10201
subst 9777 9782 9771 9923 10202
subst 9776 580 9771 10203 10201
+ 9765 9826
+ 9762 10205
+ 9760 10206
+ 64 10207
+ 17 10208
+ 17 9786
+ 9790 10210
+ 9787 10211
+ 9785 10212
+ 9783 10213
+ 112 10214
= 10215 1
+ 17 10207
+ 64 10217
+ 112 10213
+ 9783 10219
= 10220 9802
= 10219 1
+ 17 10206
+ 9760 10223
+ 112 10212
+ 9785 10225
= 10226 9809
= 10225 1
+ 17 10205
+ 9762 10229
+ 112 10211
+ 9787 10231
= 10232 9816
= 10231 1
+ 9765 9827
+ 112 10210
+ 9790 10236
= 10237 9823
refl 10235
law 10239
subst 10238 9827 9767 9834 10240
+ 112 9823
+ 9790 113
= 10242 10243
spec 9831 9765 9832
spec 10244 9826 10245
subst 10234 10235 9768 10241 10246
refl 10230
law 10248
subst 10233 10229 9768 10247 10249
+ 112 9816
+ 9787 113
= 10251 10252
spec 9831 9762 9832
spec 10253 10205 10254
subst 10228 10230 9769 10250 10255
refl 10224
law 10257
subst 10227 10223 9769 10256 10258
+ 112 9809
+ 9785 113
= 10260 10261
spec 9831 9760 9832
spec 10262 10206 10263
subst 10222 10224 9770 10259 10264
refl 10218
law 10266
subst 10221 10217 9770 10265 10267
+ 112 9802
+ 9783 113
= 10269 10270
spec 9831 64 9832
spec 10271 10207 10272
subst 10216 10218 9771 10268 10273
= 9757 113
= 9756 1
* 1 112
+ 1 10277
+ 51 10278
* 10279 9826
* 5 127
+ 5 10281
+ 51 10282
* 10283 10210
= 10284 1
+ 9760 9953
+ 64 10286
+ 9826 10287
+ 9785 9955
+ 9783 10289
+ 10210 10290
= 10291 1
+ 9765 9761
+ 9762 10293
+ 9760 10294
+ 64 10295
+ 5 10296
+ 9790 9786
+ 9787 10298
+ 9785 10299
+ 9783 10300
+ 17 10301
= 10302 1
+ 5 10295
+ 64 10304
+ 17 10300
+ 9783 10306
= 10307 9802
= 10306 1
+ 5 10294
+ 9760 10310
+ 17 10299
+ 9785 10312
= 10313 9809
= 10312 1
+ 5 10293
+ 9762 10316
+ 17 10298
+ 9787 10318
= 10319 9816
+ 17 9823
+ 9790 25
= 10321 10322
spec 9376 9765 9377
spec 10323 9761 10324
refl 10317
law 10326
subst 10320 10316 10205 10325 10327
+ 17 9816
+ 9787 25
= 10329 10330
spec 9376 9762 9377
spec 10331 10293 10332
subst 10315 10317 10206 10328 10333
refl 10311
law 10335
subst 10314 10310 10206 10334 10336
+ 17 9809
+ 9785 25
= 10338 10339
spec 9376 9760 9377
spec 10340 10294 10341
subst 10309 10311 10207 10337 10342
refl 10305
law 10344
subst 10308 10304 10207 10343 10345
+ 17 9802
+ 9783 25
= 10347 10348
spec 9376 64 9377
spec 10349 10295 10350
subst 10303 10305 10208 10346 10351
+ 9761 10287
+ 5 10353
+ 9786 10290
+ 17 10355
= 10356 25
= 10355 1
+ 9761 10286
+ 64 10359
+ 9786 10289
+ 9783 10361
= 10362 9802
= 10361 1
+ 9761 9953
+ 9760 10365
+ 9786 9955
+ 9785 10367
= 10368 9809
= 10367 1
+ 9761 9765
+ 9762 10371
+ 9786 9790
+ 9787 10373
= 10374 9816
spec 9842 9765 9843
refl 10372
law 10377
subst 10375 10371 10293 10376 10378
+ 9786 9816
+ 9787 9840
= 10380 10381
+ 8946 8
+ 8946 1
+ 5 10384
= 10383 10385
all 10386
spec 34 9761 1495
spec 10387 9762 10388
spec 10382 9765 10389
subst 10370 10372 10294 10379 10390
refl 10366
law 10392
subst 10369 10365 10294 10391 10393
+ 9786 9809
+ 9785 9840
= 10395 10396
spec 10387 9760 10388
spec 10397 9953 10398
subst 10364 10366 10295 10394 10399
refl 10360
law 10401
subst 10363 10359 10295 10400 10402
+ 9786 9802
+ 9783 9840
= 10404 10405
spec 10387 64 10388
spec 10406 10286 10407
subst 10358 10360 10296 10403 10408
refl 10354
law 10410
subst 10357 10353 10296 10409 10411
+ 10210 1
+ 17 9840
= 10413 10414
spec 9024 9761 9025
spec 10415 10287 10416
subst 10292 10354 10297 10412 10417
subst 10292 10297 10208 10352 10418
* 51 9826
* 10278 9826
+ 10420 10421
* 51 10210
* 10282 10210
+ 10423 10424
= 10425 1
+ 9826 10421
+ 10210 10424
= 10428 10413
= 10424 1
+ 9760 9765
+ 10161 10431
+ 9785 9790
+ 10163 10433
= 10434 1
+ 9762 10431
+ 64 10436
+ 9787 10433
+ 9783 10438
= 10439 9802
+ 9787 9809
+ 9785 9816
= 10441 10442
+ 9883 1
+ 5 10444
= 9886 10445
all 10446
spec 34 9762 1495
spec 10447 9760 10448
spec 10443 9765 10449
refl 10437
law 10451
subst 10440 10436 10286 10450 10452
spec 10166 10431 10167
subst 10435 10437 10287 10453 10454
* 10277 9826
+ 10171 10456
* 5 10210
* 10281 10210
+ 10458 10459
= 10460 1
+ 10161 10456
+ 10163 10459
= 10463 10164
= 10459 1
* 10277 5
* 10277 9761
+ 10466 10467
* 10281 17
* 10281 9786
+ 10469 10470
= 10471 1
+ 9760 10467
+ 9785 10470
= 10474 9809
= 10470 1
* 112 9761
* 1 10477
* 127 9786
* 5 10479
= 10480 59
= 10479 1
* 480 112
* 9754 127
= 10484 9622
refl 10483
law 10486
subst 10485 480 9761 10182 10487
= 1 10484
* 9754 1
* 127 424
= 10490 10491
all 9644
spec 86 112 1495
spec 10493 17 10494
spec 10492 112 10495
subst 10489 10483 10477 10496 10487
subst 10482 10483 10009 10488 10497
subst 10482 10009 9764 10023 10498
refl 10478
law 10500
subst 10481 10477 9764 10499 10501
* 10281 1
* 5 9630
= 10503 10504
spec 85 112 9627
spec 10505 9761 10506
subst 10476 10478 9765 10502 10507
refl 10473
law 10509
subst 10475 10467 9765 10508 10510
+ 1 10470
= 10471 10512
= 10469 1
* 1 148
* 5 146
= 10516 59
spec 10180 5 10181
refl 10515
law 10519
subst 10517 148 9759 10518 10520
spec 10505 5 10506
subst 10514 10515 9760 10521 10522
refl 10468
law 10524
subst 10513 10466 9760 10523 10525
subst 10472 10473 10431 10511 10526
* 10281 25
+ 10469 10503
= 10528 10529
* 17 262
* 10531 8
* 10531 5
* 10531 1
+ 10533 10534
= 10532 10535
all 10536
spec 74 10277 1495
spec 10537 5 10538
spec 10530 9761 10539
subst 10465 10468 10431 10527 10540
refl 10462
law 10542
subst 10464 10456 10431 10541 10543
+ 1 10459
= 10460 10545
refl 10457
law 10547
subst 10546 10171 10161 10176 10548
subst 10461 10462 10432 10544 10549
* 10282 1
+ 59 10503
= 10551 10552
spec 79 10277 9197
spec 10553 9826 10554
subst 10430 10457 10432 10550 10555
subst 10430 10432 10287 10455 10556
refl 10427
law 10558
subst 10429 10421 10287 10557 10559
+ 1 10424
= 10425 10561
= 10423 1
* 51 9761
+ 218 10564
* 51 9786
+ 4201 10566
= 10567 1
+ 5 10564
+ 17 10566
= 10570 25
spec 56 9761 1495
refl 10569
law 10573
subst 10571 10564 9761 10572 10574
+ 1 10566
= 10567 10576
spec 56 5 1495
refl 10565
law 10579
subst 10577 218 5 10578 10580
subst 10568 10569 9826 10575 10581
* 51 25
+ 4201 55
= 10583 10584
* 51 8
+ 218 55
= 10586 10587
all 10588
spec 74 51 1495
spec 10589 5 10590
spec 10585 9761 10591
subst 10563 10565 9826 10582 10592
refl 10422
law 10594
subst 10562 10420 9826 10593 10595
subst 10426 10427 10288 10560 10596
* 10283 1
+ 55 10551
= 10598 10599
spec 9289 10278 9290
spec 10600 9826 10601
subst 10285 10422 10288 10597 10602
subst 10285 10288 10208 10419 10603
* 10279 574
* 10283 9755
= 10606 10598
refl 10605
law 10608
subst 10607 574 9826 10186 10609
* 1 9755
= 9756 10611
= 782 1
+ 10278 51
+ 10282 51
= 10615 1
+ 51 10277
+ 1 10617
+ 5 233
+ 51 8
= 10619 10620
spec 34 1 1495
spec 33 51 10622
spec 10621 10277 10623
+ 10277 51
+ 1 10625
+ 10281 51
+ 5 10627
= 10628 8
+ 10281 1
+ 1 10281
= 10630 10631
spec 15 10277 1495
spec 10632 51 10633
refl 10626
law 10635
subst 10629 10625 10617 10634 10636
+ 10282 1
+ 5 10630
= 10638 10639
spec 22 10277 9067
spec 10640 51 10641
subst 10616 10626 10618 10637 10642
subst 10616 10618 10279 10624 10643
s 10278
= 1 10615
+ 10278 0
s 10647
+ 10282 0
s 10649
= 10650 193
add0 10278
law 10652
refl 10648
law 10654
subst 10651 10647 10278 10653 10655
addS 10278 0
law 10657
subst 10616 10648 10645 10656 10658
refl 10614
law 10660
subst 10646 10614 10645 10659 10661
= 782 193
= 684 1
* 9928 1
* 9266 5
= 10666 1
+ 55 424
+ 218 9984
= 10669 1
+ 1 424
+ 5 9984
= 10672 8
spec 10180 1 10181
refl 10671
law 10675
subst 10673 424 10277 10674 10676
+ 1 9984
= 10669 10678
refl 10668
law 10680
subst 10679 55 1 9689 10681
subst 10670 10671 10278 10677 10682
* 9266 1
+ 55 9630
= 10684 10685
spec 9289 112 9290
spec 10686 1 10687
subst 10667 10668 10278 10683 10688
= 684 64
refl 359
law 10691
subst 10690 249 9928 10154 10692
subst 10664 10665 10278 10689 10693
refl 573
law 10695
subst 10663 359 10278 10694 10696
subst 10613 10645 10614 10662 10697
subst 10613 10614 10279 10644 10698
refl 575
law 10700
subst 10612 573 10279 10699 10701
subst 10276 10605 10280 10610 10702
subst 10276 10280 10208 10604 10703
refl 576
law 10705
subst 10275 575 10208 10704 10706
subst 9758 10209 9771 10274 10707
subst 9758 9771 580 10204 10708
gen 10709
gen 10710
gen 10711
gen 10712
mp 585 9753 10713
intro 10714
imp 554 8479
all 10716
imp 10717 89
all 10718
imp 10719 89
imp 204 10720
all 10721
spec 10721 1 1495
spec 92 1 1495
mp 92 10723 10724
intro 10725
imp 358 8479
all 10727
imp 10728 89
all 10729
imp 10730 89
imp 510 10731
imp 10721 10732
all 10733
= 7 0
imp 10735 89
all 10736
imp 10737 89
imp 10738 563
all 10739
imp 10740 89
all 10741
imp 10742 89
imp 97 10743
ind 10721
* 6 112
s 10746
* 10747 1
* 374 0
s 10749
= 10748 10750
imp 10751 89
all 10752
imp 10753 89
imp 10738 10754
all 10755
spec 10741 0 1495
spec 181 1 1495
imp 97 186
imp 7002 10759
= 781 17
imp 10761 89
all 10762
imp 10763 89
imp 108 7042
imp 10764 10765
all 10766
spec 125 193 1495
spec 10767 0 10768
spec 10760 1 10769
mp 10738 10770 1495
spec 97 1 1495
mp 97 10771 10772
mp 180 10758 10773
intro 10774
dne 10775
intro 10776
gen 10777
mp 10756 10757 10778
intro 10779
intro 10780
mp 10744 10745 10781
spec 7682 5 7683
mp 102 10783 7685
mp 510 10784 1495
mp 204 1495 10785
= 7 677
imp 10787 89
all 10788
imp 10789 89
* 7144 17
s 10791
= 8489 10792
imp 10793 89
all 10794
imp 10795 89
imp 10790 10796
all 10797
imp 10798 89
all 10799
imp 10800 89
* 515 5
= 10802 8700
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
all 10807
= 113 112
imp 10809 89
all 10810
imp 10811 89
* 630 5
= 10813 8711
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 8472 10820
imp 8639 10821
imp 7142 10822
imp 7135 10823
imp 6670 7192
imp 415 10825
all 10826
* 801 5
s 8736
= 10828 10829
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 510 10836
imp 7273 10837
imp 10827 10838
imp 7188 10839
all 10840
= 233 635
imp 10842 89
all 10843
imp 10844 89
= 59 806
imp 10846 89
all 10847
imp 10848 89
imp 495 10849
imp 415 10850
all 10851
* 834 5
* 4756 1
s 10854
= 10853 10855
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 510 10862
imp 506 10863
imp 10852 10864
imp 10845 10865
all 10866
all 10867
spec 531 112 1495
spec 10868 17 10869
spec 10841 17 10870
spec 10824 5 10871
mp 491 10872 1495
mp 502 10873 1495
spec 92 17 1495
mp 10812 10874 10875
mp 856 10876 1495
= 7 679
imp 10878 89
all 10879
imp 10880 89
* 8829 17
s 10882
= 8861 10883
imp 10884 89
all 10885
imp 10886 89
imp 10881 10887
all 10888
imp 10889 89
all 10890
imp 10891 89
= 7 1145
imp 10893 89
all 10894
imp 10895 89
* 7429 1
* 7463 17
s 10898
= 10897 10899
imp 10900 89
all 10901
imp 10902 89
imp 10896 10903
all 10904
imp 10905 89
all 10906
imp 10907 89
* 127 10883
+ 10909 17
* 8829 10910
s 10911
= 8861 10912
imp 10913 89
all 10914
imp 10915 89
imp 10881 10916
all 10917
* 17 8700
+ 10919 1
spec 10906 10920 1495
* 834 1
= 10922 5
imp 10923 89
all 10924
imp 10925 89
s 8938
* 8538 10927
* 112 10927
+ 10929 5
* 7144 10930
s 10931
= 1 10912
* 8829 1
s 10934
* 127 10935
+ 10936 1
* 8829 10937
s 10938
* 8831 10935
= 10939 10940
* 7463 1
s 10942
* 5 10943
+ 10944 1
* 7463 10945
s 10946
* 7463 5
s 10948
* 10949 10943
= 10947 10950
all 10951
spec 542 7144 1495
spec 10952 112 10953
spec 10941 5 10954
refl 10932
law 10956
subst 10933 10932 10928 10955 10957
imp 2615 89
* 8831 10883
= 8861 10960
imp 10961 89
all 10962
imp 10963 89
* 7463 262
s 10965
= 10922 10966
imp 10967 89
all 10968
imp 10969 89
* 10966 5
= 10922 10971
imp 10972 89
all 10973
imp 10974 89
imp 10970 10975
= 8781 17
imp 10977 89
all 10978
imp 10979 89
= 8781 69
imp 10981 89
all 10982
imp 10983 89
imp 10980 10984
all 10985
* 193 628
s 10987
spec 435 10988 1495
spec 10986 8538 10989
spec 10976 10927 10990
= 7 262
imp 10992 89
all 10993
imp 10994 89
= 10897 10966
imp 10996 89
all 10997
imp 10998 89
imp 8858 10999
spec 11000 1 1495
spec 209 127 8424
spec 438 1 1495
spec 437 127 11003
mp 10881 11004 1495
mp 6516 11002 11005
mp 10959 11006 1495
mp 10995 11001 11007
mp 8865 10991 11008
mp 10964 1495 11009
intro 11010
* 7463 112
s 11012
* 10966 11013
= 10897 11014
imp 11015 89
all 11016
imp 11017 89
subst 2320 1 127 1495 2324
* 1145 806
s 11020
* 11021 1
= 11022 5
imp 11023 89
all 11024
imp 11025 89
* 10927 8538
= 1 10960
* 8831 1
* 1 8831
= 11029 11030
spec 66 8538 1495
spec 11031 10927 11032
refl 10928
law 11034
subst 11028 10928 11027 11033 11035
* 4707 1
= 11037 10883
imp 11038 89
all 11039
imp 11040 89
= 11022 11013
imp 11042 89
all 11043
imp 11044 89
* 11013 5
= 11022 11046
imp 11047 89
all 11048
imp 11049 89
imp 11045 11050
* 874 839
s 11052
* 11053 1
= 11054 17
imp 11055 89
all 11056
imp 11057 89
= 11054 69
imp 11059 89
all 11060
imp 11061 89
imp 11058 11062
all 11063
spec 435 4655 1495
spec 11064 10927 11065
spec 11051 8538 11066
* 4655 17
= 11068 10927
spec 11039 17 1495
mp 11069 11070 1495
intro 11071
mp 11041 11067 11072
subst 11026 11027 10928 11036 11073
subst 11018 127 1 11019 11074
mp 10964 1495 11075
intro 11076
mp 10959 11011 11077
intro 11078
dne 11079
subst 10926 10928 10932 10958 11080
intro 11081
gen 11082
mp 10918 10921 11083
intro 11084
mp 10908 1495 11085
intro 11086
gen 11087
mp 10805 1495 11088
intro 11089
dne 11090
mp 10892 1495 11091
intro 11092
gen 11093
mp 10808 10877 11094
intro 11095
dne 11096
mp 10801 1495 11097
intro 11098
gen 11099
mp 10719 10786 11100
intro 11101
dne 11102
intro 11103
intro 11104
gen 11105
mp 10734 10782 11106
mp 10722 10726 11107
intro 11108
intro 11109
gen 11110
gen 11111
mp 572 10715 11112
intro 11113
s 148
* 17 11115
+ 11116 5
* 112 11117
s 11118
= 11119 1
* 17 17
* 5 11121
* 1 11122
* 1 17
+ 11124 9783
+ 11123 11125
+ 51 11126
s 480
* 11128 11115
= 1 11129
= 11129 1
+ 51 9783
+ 51 11124
* 11132 11133
+ 51 9761
+ 51 9759
* 11135 11136
= 11137 1
+ 11123 9783
+ 11133 11139
* 5 9764
+ 11141 9761
+ 11136 11142
= 11143 1
+ 11124 11139
+ 51 11145
+ 9759 11142
+ 51 11147
= 11148 233
+ 11141 1
+ 9759 11150
+ 9759 1
+ 11141 11152
= 11151 11153
+ 9784 8
+ 9784 1
+ 5 11156
= 11155 11157
all 11158
spec 34 11124 1495
spec 11159 11123 11160
spec 11154 9783 11161
refl 11146
law 11163
subst 11149 11145 11126 11162 11164
+ 11136 1
+ 51 11152
= 11166 11167
+ 9285 1
= 11169 10620
all 11170
spec 23 51 1495
spec 11171 11124 11172
spec 11168 11139 11173
subst 11144 11146 11127 11165 11174
* 51 11133
* 9783 11133
+ 11176 11177
* 51 11136
* 9761 11136
+ 11179 11180
= 11181 1
+ 11133 11177
+ 11136 11180
= 11184 11166
= 11180 1
+ 9783 11123
+ 9761 1
+ 1 9761
= 11188 11189
spec 15 9783 1495
spec 11190 11123 11191
* 9783 11124
+ 10081 11193
* 9761 51
* 9761 9759
+ 11195 11196
= 11197 1
+ 9783 11193
+ 9761 11196
= 11200 11188
= 11196 1
* 1 11121
* 5 11203
* 5 9763
* 17 11205
= 11206 1
* 64 11121
spec 10090 11121 10091
* 59 11121
* 69 9763
* 1 9763
= 11211 11212
= 70 11124
spec 66 5 1495
spec 11214 1 11215
refl 11210
law 11217
subst 11213 59 64 11216 11218
= 1 11211
* 148 1
* 112 59
= 11221 11222
all 11223
spec 86 5 1495
spec 11224 1 11225
spec 84 11121 11226
subst 11220 11210 11204 11227 11218
subst 11207 11210 11208 11219 11228
subst 11207 11208 11123 11209 11229
* 17 11124
* 5 11231
* 112 9759
* 17 11233
= 11234 70
= 11233 1
* 11124 17
* 9759 1
* 5 424
= 11238 11239
spec 85 17 9627
spec 11240 17 11241
* 70 17
* 148 112
= 11244 10277
= 424 10277
spec 66 17 1495
spec 11246 1 11247
refl 11243
law 11249
subst 11245 70 11124 11248 11250
= 1 11244
spec 10020 1 10021
spec 11223 17 11253
subst 11252 11243 11231 11254 11250
subst 11236 11243 11237 11251 11255
subst 11236 11237 11203 11242 11256
refl 11232
law 11258
subst 11235 11231 11203 11257 11259
* 17 424
= 10108 11261
spec 11224 17 11225
spec 11262 11124 11263
subst 11202 11232 11204 11260 11264
subst 11202 11204 11123 11230 11265
refl 11199
law 11267
subst 11201 11193 11123 11266 11268
+ 1 11196
= 11197 11270
spec 53 9783 1495
refl 11194
law 11273
subst 11271 10081 9783 11272 11274
subst 11198 11199 11187 11269 11275
* 9761 233
+ 11195 10108
= 11277 11278
* 9786 8
* 9786 5
+ 11281 10014
= 11280 11282
all 11283
spec 74 9783 1495
spec 11284 51 11285
spec 11279 11124 11286
subst 11186 11194 11187 11276 11287
subst 11186 11187 11139 11192 11288
refl 11183
law 11290
subst 11185 11177 11139 11289 11291
+ 1 11180
= 11181 11293
= 11179 1
* 51 51
* 51 11124
+ 11296 11297
* 51 9759
+ 11296 11299
= 11300 1
+ 51 11297
+ 51 11299
= 11303 233
spec 56 11124 1495
refl 11302
law 11306
subst 11304 11297 11124 11305 11307
+ 1 11299
= 11300 11309
spec 56 51 1495
refl 11298
law 11312
subst 11310 11296 51 11311 11313
subst 11301 11302 11133 11308 11314
* 51 233
+ 11296 55
= 11316 11317
spec 10589 51 10590
spec 11318 11124 11319
subst 11295 11298 11133 11315 11320
refl 11178
law 11322
subst 11294 11176 11133 11321 11323
subst 11182 11183 11140 11292 11324
* 11135 1
+ 55 10108
= 11326 11327
spec 9289 9783 9290
spec 11328 11133 11329
subst 11138 11178 11140 11325 11330
subst 11138 11140 11127 11175 11331
* 11132 533
* 11135 11115
= 11334 11326
= 11115 1
+ 11124 51
+ 1 9759
= 11152 11338
spec 15 11124 1495
spec 11339 51 11340
s 11124
+ 9759 51
= 1 11343
= 11343 1
+ 11124 0
s 11346
+ 9759 0
s 11348
= 11349 193
add0 11124
law 11351
refl 11347
law 11353
subst 11350 11346 11124 11352 11354
addS 11124 0
law 11356
subst 11345 11347 11342 11355 11357
refl 11337
law 11359
subst 11344 11337 11342 11358 11360
= 11115 193
refl 533
law 11363
subst 11362 70 11124 11248 11364
subst 11336 11342 11337 11361 11365
subst 11336 11337 11133 11341 11366
refl 11333
law 11368
subst 11335 533 11133 11367 11369
* 1 11115
= 11129 11371
= 11128 1
+ 9783 51
spec 11190 51 11191
s 9783
+ 9761 51
= 1 11377
= 11377 1
+ 9783 0
s 11380
+ 9761 0
s 11382
= 11383 193
add0 9783
law 11385
refl 11381
law 11387
subst 11384 11380 9783 11386 11388
addS 9783 0
law 11390
subst 11379 11381 11376 11389 11391
refl 11374
law 11393
subst 11378 11374 11376 11392 11394
= 11128 193
spec 11246 5 11247
refl 538
law 11398
subst 11396 69 9783 11397 11399
subst 11373 11376 11374 11395 11400
subst 11373 11374 11132 11375 11401
refl 539
law 11403
subst 11372 538 11132 11402 11404
subst 11131 11333 11134 11370 11405
subst 11131 11134 11127 11332 11406
subst 11130 539 11127 11407 11404
+ 11126 51
+ 9759 9761
+ 11141 11410
+ 11411 51
= 11412 1
+ 51 11125
+ 11123 11414
+ 11141 233
+ 51 11150
= 11416 11417
* 17 9789
+ 11419 8
+ 11419 1
+ 5 11421
= 11420 11422
all 11423
spec 34 11123 1495
spec 11424 51 11425
spec 11418 11125 11426
+ 11125 51
+ 11123 11428
+ 11410 51
+ 11141 11430
= 11431 11150
= 11430 1
+ 11124 11132
+ 9759 233
= 11435 11167
spec 11159 51 11160
spec 11436 9783 11437
+ 11124 11374
+ 9759 11377
= 11440 11152
refl 11439
law 11442
subst 11441 11374 11132 11375 11443
+ 11410 1
+ 9759 11188
= 11445 11446
+ 9784 5
+ 11448 1
= 11449 11155
all 11450
spec 23 11124 1495
spec 11451 9783 11452
spec 11447 51 11453
subst 11433 11439 11434 11444 11454
subst 11433 11434 11414 11438 11455
refl 11429
law 11457
subst 11432 11428 11414 11456 11458
+ 11411 1
+ 11141 11445
= 11460 11461
+ 11419 5
+ 11463 1
= 11464 11420
all 11465
spec 23 11123 1495
spec 11466 11125 11467
spec 11462 51 11468
subst 11413 11429 11415 11459 11469
subst 11413 11415 11127 11427 11470
s 11126
= 1 11412
+ 11126 0
s 11474
+ 11411 0
s 11476
= 11477 193
add0 11126
law 11479
refl 11475
law 11481
subst 11478 11474 11126 11480 11482
addS 11126 0
law 11484
subst 11413 11475 11472 11483 11485
refl 11409
law 11487
subst 11473 11409 11472 11486 11488
= 11119 193
= 11118 1
* 1 9783
+ 11492 5
+ 1 11493
* 17 11494
* 5 9761
+ 11496 17
+ 5 11497
* 112 11498
= 11499 1
* 17 11493
+ 70 11501
* 112 11497
+ 148 11503
= 11504 1
+ 11124 11501
+ 9759 11503
= 11507 11152
= 11503 1
* 17 11492
+ 11510 69
* 112 11496
+ 11512 480
= 11513 1
+ 11123 69
+ 11141 480
= 11516 11150
refl 11515
law 11518
subst 11517 69 9783 11397 11519
+ 1 480
= 11513 11521
= 11512 1
* 17 9783
* 1 11524
* 5 10477
= 11526 59
= 10477 1
* 9783 17
spec 11262 17 11263
* 69 17
= 10483 10277
refl 11531
law 11533
subst 11532 69 9783 11397 11534
= 1 10483
* 480 1
* 112 70
= 11537 11538
spec 10020 5 10021
spec 11539 17 11540
subst 11536 11531 11524 11541 11534
subst 11528 11531 11529 11535 11542
subst 11528 11529 11122 11530 11543
refl 11525
law 11545
subst 11527 11524 11122 11544 11546
* 11124 9783
spec 11240 9783 11241
* 70 9783
* 148 9761
= 11551 9762
refl 11550
law 11553
subst 11552 70 11124 11248 11554
= 1 11551
spec 11223 9783 11253
subst 11556 11550 11510 11557 11554
subst 11523 11550 11548 11555 11558
subst 11523 11548 11525 11549 11559
subst 11523 11525 11123 11547 11560
refl 11511
law 11562
subst 11522 11510 11123 11561 11563
subst 11514 11515 11139 11520 11564
+ 11496 1
* 112 11566
+ 11512 424
= 11567 11568
spec 9987 11492 9988
spec 11569 5 11570
subst 11509 11511 11139 11565 11571
refl 11506
law 11573
subst 11508 11501 11139 11572 11574
+ 1 11503
= 11504 11576
refl 11502
law 11578
subst 11577 70 11124 11248 11579
subst 11505 11506 11145 11575 11580
spec 9987 1 9988
spec 9133 11493 11582
subst 11500 11502 11145 11581 11583
subst 11500 11145 11126 11162 11584
= 11118 424
= 11117 1
+ 11493 1
+ 11497 5
= 11589 1
+ 11492 13
+ 11496 8
+ 5 11566
= 11592 11593
* 17 9786
+ 11595 8
+ 11595 1
+ 5 11597
= 11596 11598
all 11599
spec 34 11492 1495
spec 11600 1 11601
spec 11594 5 11602
+ 11492 8
+ 11496 18
= 11605 11566
refl 11604
law 11607
subst 11606 8 13 9334 11608
+ 11497 1
+ 11496 25
= 11610 11611
+ 11595 5
+ 11613 1
= 11614 11596
all 11615
spec 23 11492 1495
spec 11616 5 11617
spec 11612 1 11618
subst 11590 11604 11591 11609 11619
subst 11590 11591 11494 11603 11620
= 11117 13
= 11116 1
* 5 11133
* 17 11136
= 11625 1
+ 5 11492
spec 8450 11492 8451
* 5 11124
+ 9117 11629
* 17 9759
+ 9120 11631
= 11632 1
+ 5 11629
+ 17 11631
= 11635 25
= 11631 1
* 64 17
spec 10090 17 10091
* 59 17
* 69 112
= 11641 10277
refl 11640
law 11643
subst 11642 59 64 11216 11644
= 1 11641
spec 84 17 11226
subst 11646 11640 11629 11647 11644
subst 11637 11640 11638 11645 11648
subst 11637 11638 11492 11639 11649
refl 11634
law 11651
subst 11636 11629 11492 11650 11652
+ 1 11631
= 11632 11654
refl 11630
law 11656
subst 11655 9117 5 9143 11657
subst 11633 11634 11627 11653 11658
spec 9150 11124 9151
subst 11626 11630 11627 11659 11660
subst 11626 11627 11493 11628 11661
= 11116 70
refl 534
law 11664
subst 11663 533 11133 11367 11665
subst 11623 11624 11493 11662 11666
refl 535
law 11668
subst 11622 534 11493 11667 11669
subst 11587 11588 11494 11621 11670
refl 536
law 11672
subst 11586 535 11494 11671 11673
subst 11491 11495 11126 11585 11674
refl 537
law 11676
subst 11490 536 11126 11675 11677
subst 11120 11472 11409 11489 11678
subst 11120 11409 11127 11471 11679
subst 11120 11127 539 11408 11680
gen 11681
gen 11682
gen 11683
mp 543 11114 11684
intro 11685
* 3275 5
* 4655 1
s 11688
= 11687 11689
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
= 58 262
imp 11697 89
all 11698
spec 7141 193 1495
spec 330 1 1495
mp 330 11700 11701
= 113 127
imp 11703 89
all 11704
imp 11705 89
imp 751 186
imp 6964 11707
spec 10767 17 10768
spec 11708 112 11709
+ 193 5
= 11711 17
spec 552 5 1495
+ 6 17
= 11714 1
+ 51 13
+ 168 5
= 1 11717
= 11717 1
+ 51 17
+ 11720 5
= 11721 1
+ 51 18
= 11723 233
refl 10620
law 11725
subst 11724 8 13 9334 11726
+ 11720 1
+ 51 25
= 11728 11729
spec 11171 5 11172
spec 11730 1 11731
subst 11722 10620 11716 11727 11732
= 11717 13
= 168 1
+ 5 51
spec 8450 51 8451
+ 17 51
= 1 11738
= 11738 1
+ 5 0
s 11741
+ 17 0
s 11743
= 11744 193
add0 5
law 11746
refl 11742
law 11748
subst 11745 11741 5 11747 11749
addS 5 0
law 11751
subst 11740 11742 6 11750 11752
refl 11736
law 11754
subst 11739 11736 6 11753 11755
subst 11735 11736 9285 11737 11756
refl 7
law 11758
subst 11734 6 9285 11757 11759
subst 11719 11169 11716 11733 11760
subst 11718 7 11716 11761 11759
+ 233 5
spec 11171 1 11172
spec 11170 5 11764
= 11714 42
= 6 1
+ 1 51
spec 15 1 1495
spec 14 51 11769
= 1 11736
= 11736 1
+ 1 0
s 11773
= 11742 193
add0 1
law 11776
refl 11774
law 11778
subst 11775 11773 1 11777 11779
addS 1 0
law 11781
subst 11772 11774 193 11780 11782
refl 11768
law 11784
subst 11771 11768 193 11783 11785
subst 11767 11768 233 11770 11786
refl 11711
law 11788
subst 11766 193 233 11787 11789
subst 11715 11763 11716 11765 11790
subst 11715 11716 7 11762 11791
subst 11715 7 17 1495 11792
mp 11712 11713 11793
intro 11794
mp 554 11710 11795
mp 11706 11796 1495
mp 8472 11702 11797
* 3358 5
s 11037
= 11799 11800
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
* 3275 1
* 3274 3274
* 3274 11809
s 11810
= 11808 11811
imp 11812 89
all 11813
= 233 3274
imp 11815 89
all 11816
imp 11817 89
spec 478 511 1495
= 233 684
imp 11820 89
all 11821
imp 11822 89
imp 415 11823
imp 8647 11824
spec 422 168 1495
spec 11825 262 11826
mp 8643 11827 8678
mp 7188 11828 1495
mp 11818 11819 11829
* 3414 5
s 11022
= 11831 11832
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
* 677 17
* 677 3357
* 11840 11841
+ 11842 5
* 3358 11843
= 11844 11800
imp 11845 89
all 11846
imp 11847 89
* 249 5
* 249 3274
* 11849 11850
+ 11851 1
spec 11837 11852 1495
* 3275 11852
* 4655 11851
s 11855
= 11854 11856
spec 11846 11851 1495
= 11844 1
* 3275 11851
+ 11860 11808
* 3358 11842
+ 11862 11799
= 11863 1
+ 11860 11811
* 3357 3357
* 3357 11866
s 11867
+ 11862 11868
= 11869 1
* 629 11851
s 11871
+ 11860 11872
* 5259 11842
s 11874
+ 11862 11875
= 11876 1
+ 3275 629
* 11878 11851
s 11879
+ 3358 5259
* 11881 11842
s 11882
* 1 11842
s 11884
= 11883 11885
= 1 4707
= 4707 1
+ 249 168
* 11889 628
s 11890
+ 677 249
* 11892 635
s 11893
= 11894 1
+ 3274 629
s 11896
= 1 11881
+ 3358 1
+ 3357 1
s 11900
= 11899 11901
spec 11 3274 1495
spec 11902 629 11903
refl 11878
law 11905
subst 11898 11878 11897 11904 11906
= 11894 193
* 11892 1
+ 687 359
= 11909 11910
+ 679 5
* 11912 1
+ 7895 59
= 11913 11914
all 11915
spec 80 249 1495
spec 11916 168 11917
spec 11911 628 11918
refl 11891
law 11920
subst 11908 11890 11896 11919 11921
subst 11895 11897 11878 11907 11922
* 1 635
s 11924
= 4707 11925
+ 249 17
s 11927
= 1 11892
addS 249 17
law 11930
refl 11889
law 11932
subst 11929 11889 11928 11931 11933
= 679 193
+ 677 112
= 1 11936
refl 11927
law 11938
subst 11937 11927 127 1495 11939
refl 677
law 11941
subst 11935 127 11927 11940 11942
subst 9297 11928 11889 11934 11943
refl 4655
law 11945
subst 11926 677 11889 11944 11946
subst 11888 11891 11878 11923 11947
subst 11887 4655 11878 11948 11946
refl 11880
law 11950
subst 11886 11878 4655 11949 11951
+ 11860 11871
s 11953
+ 11862 11874
s 11955
= 11956 193
= 1 11882
* 11881 1
* 3358 1
* 5259 1
+ 11960 11961
= 11959 11962
+ 3414 5
* 11964 1
* 3414 1
+ 11966 59
= 11965 11967
all 11968
spec 80 3275 1495
spec 11969 629 11970
spec 11963 11851 11971
refl 11879
law 11973
subst 11958 11879 11953 11972 11974
refl 11954
law 11976
subst 11957 11953 11879 11975 11977
addS 11860 11871
law 11979
subst 11877 11954 11880 11978 11980
subst 11877 11880 11856 11952 11981
+ 11862 193
= 11869 11983
= 1 11874
= 11874 1
* 168 11849
* 628 11850
* 11987 11988
* 635 11841
* 1 11990
= 11991 11867
* 249 11840
= 1 11993
= 11993 1
* 168 5
* 249 11996
* 249 17
* 677 11998
= 11999 687
refl 11997
law 12001
subst 12000 11996 628 1495 12002
+ 11496 9759
+ 9783 12004
+ 5 12005
= 1 11999
= 11999 1
+ 5 9783
* 9928 12009
* 9266 9766
= 12011 1
+ 12009 12004
+ 9766 1
+ 17 11188
= 12014 12015
spec 9024 9783 9025
spec 12016 12004 12017
* 51 12009
* 112 12009
+ 12019 12020
* 51 9766
* 127 9766
+ 12022 12023
= 12024 1
+ 12009 12020
+ 9766 12023
= 12027 12014
= 12023 1
+ 9759 11496
+ 1 9784
= 11156 12031
spec 15 9759 1495
spec 12032 11496 12033
* 112 9783
+ 148 12035
* 127 9761
+ 146 12037
= 12038 1
+ 9759 12035
+ 9784 12037
= 12041 11156
= 12037 1
* 5 480
* 17 9754
= 12045 70
refl 12044
law 12047
subst 12046 480 9761 10182 12048
* 9759 17
* 9784 1
* 17 9630
= 12051 12052
spec 11224 112 11225
spec 12053 17 12054
* 148 17
* 146 112
= 12057 10277
refl 12056
law 12059
subst 12058 148 9759 10518 12060
= 1 12057
* 146 1
* 127 70
= 12063 12064
spec 10493 5 10494
spec 12065 17 12066
subst 12062 12056 12035 12067 12060
subst 12043 12056 12050 12061 12068
subst 12043 12050 12044 12055 12069
subst 12043 12044 11496 12049 12070
refl 12040
law 12072
subst 12042 12035 11496 12071 12073
+ 1 12037
= 12038 12075
refl 12036
law 12077
subst 12076 148 9759 10518 12078
subst 12039 12040 12030 12074 12079
* 127 25
+ 146 9630
= 12081 12082
* 262 8
+ 9632 9282
= 12084 12085
all 12086
spec 74 112 1495
spec 12087 5 12088
spec 12083 9783 12089
subst 12029 12036 12030 12080 12090
subst 12029 12030 12004 12034 12091
refl 12026
law 12093
subst 12028 12020 12004 12092 12094
+ 1 12023
= 12024 12096
= 12022 1
* 51 9783
+ 218 12099
+ 4201 10564
= 12101 1
+ 5 12099
+ 17 10564
= 12104 25
spec 56 9783 1495
refl 12103
law 12107
subst 12105 12099 9783 12106 12108
+ 1 10564
= 12101 12110
refl 12100
law 12112
subst 12111 218 5 10578 12113
subst 12102 12103 12009 12109 12114
spec 10585 9783 10591
subst 12098 12100 12009 12115 12116
refl 12021
law 12118
subst 12097 12019 12009 12117 12119
subst 12025 12026 12013 12095 12120
spec 10686 12009 10687
subst 12012 12021 12013 12121 12122
subst 12012 12013 12006 12018 12123
* 9928 11996
* 9266 11998
= 12126 10684
= 11998 1
* 11720 5
* 9928 17
= 12130 1
+ 218 69
+ 4201 480
= 12133 1
+ 5 69
+ 17 480
= 12136 25
refl 12135
law 12138
subst 12137 69 9783 11397 12139
= 12133 11521
refl 12132
law 12142
subst 12141 218 5 10578 12143
subst 12134 12135 12009 12140 12144
= 10665 10668
spec 9289 17 9290
spec 12146 5 12147
subst 12131 12132 12009 12145 12148
= 11998 11124
= 249 1
spec 6786 51 6787
= 1 10136
= 10136 1
= 10141 193
add0 17
law 12156
refl 11744
law 12158
subst 12155 11743 17 12157 12159
addS 17 0
law 12161
subst 12154 11744 168 12160 12162
refl 11738
law 12164
subst 12153 11738 168 12163 12165
subst 12151 11738 11720 12152 12166
refl 11996
law 12168
subst 12150 168 11720 12167 12169
subst 12128 12129 12009 12149 12170
refl 12125
law 12172
subst 12127 11996 12009 12171 12173
* 1 11998
= 11999 12175
subst 12176 249 9928 10154 12002
subst 12008 12125 12010 12174 12177
subst 12008 12010 12006 12124 12178
subst 12007 11997 12006 12179 12002
+ 5 9759
* 11720 12181
+ 17 9784
* 9928 12183
= 12184 1
+ 9783 11496
+ 12181 12186
+ 9761 11595
+ 12183 12188
= 12189 1
+ 9759 12186
+ 5 12191
+ 9784 12188
+ 17 12193
= 12194 25
= 12193 1
+ 9783 12030
+ 9784 11595
+ 9761 12198
= 12199 11188
refl 12197
law 12201
subst 12200 12030 12004 12034 12202
+ 9784 11188
+ 9761 11156
= 12204 12205
+ 9899 8
+ 9899 1
+ 5 12208
= 12207 12209
all 12210
spec 34 9759 1495
spec 12211 9783 12212
spec 12206 11496 12213
subst 12196 12197 12005 12203 12214
refl 12192
law 12216
subst 12195 12191 12005 12215 12217
+ 12183 1
+ 17 11156
= 12219 12220
spec 9024 9759 9025
spec 12221 12186 12222
subst 12190 12192 12006 12218 12223
* 51 12181
* 17 12181
+ 12225 12226
* 51 12183
* 112 12183
+ 12228 12229
= 12230 1
+ 12181 12226
+ 12183 12229
= 12233 12219
= 12229 1
+ 69 11631
* 112 9784
+ 480 12237
= 12238 1
+ 9783 11631
+ 9761 12237
= 12241 11188
= 12237 1
* 9783 112
spec 11262 112 11263
* 480 127
= 12246 9622
refl 11641
law 12248
subst 12247 69 9783 11397 12249
= 1 12246
spec 11539 112 11540
subst 12251 11641 11631 12252 12249
subst 12243 11641 12244 12250 12253
subst 12243 12244 11496 12245 12254
refl 12240
law 12256
subst 12242 11631 11496 12255 12257
+ 1 12237
= 12238 12259
refl 12236
law 12261
subst 12260 69 9783 11397 12262
subst 12239 12240 12186 12258 12263
* 112 25
+ 480 424
= 12265 12266
spec 9987 5 9988
spec 12267 9759 12268
subst 12235 12236 12186 12264 12269
refl 12232
law 12271
subst 12234 12226 12186 12270 12272
+ 1 12229
= 12230 12274
= 12228 1
+ 218 11299
* 51 9784
+ 4201 12278
= 12279 1
+ 5 11299
+ 17 12278
= 12282 25
spec 56 9759 1495
refl 12281
law 12285
subst 12283 11299 9759 12284 12286
+ 1 12278
= 12279 12288
refl 12277
law 12290
subst 12289 218 5 10578 12291
subst 12280 12281 12181 12287 12292
spec 10585 9759 10591
subst 12276 12277 12181 12293 12294
refl 12227
law 12296
subst 12275 12225 12181 12295 12297
subst 12231 12232 12187 12273 12298
spec 12146 12181 12147
subst 12185 12227 12187 12299 12300
subst 12185 12187 12006 12224 12301
* 11720 11849
* 9928 11840
= 12304 10665
= 11840 1
* 9928 5
* 9266 17
= 12308 1
+ 218 148
+ 4201 146
= 12311 1
+ 5 148
+ 17 146
= 12314 25
refl 12313
law 12316
subst 12315 148 9759 10518 12317
+ 1 146
= 12311 12319
refl 12310
law 12321
subst 12320 218 5 10578 12322
subst 12312 12313 12181 12318 12323
spec 10686 5 10687
subst 12309 12310 12181 12324 12325
= 11840 11124
refl 11849
law 12328
subst 12327 249 9928 10154 12329
subst 12306 12307 12181 12326 12330
refl 12303
law 12332
subst 12305 11849 12181 12331 12333
* 1 11840
= 11993 12335
refl 11987
law 12337
subst 12336 168 11720 12167 12338
subst 11995 12303 12182 12334 12339
subst 11995 12182 12006 12302 12340
subst 11995 12006 11997 12180 12341
subst 11995 11997 3274 12003 12342
subst 11994 11987 3274 12343 12338
* 3357 1
= 12345 11867
= 1 11990
= 11990 1
* 628 249
* 12349 3274
* 635 677
* 12351 3357
* 1 3357
= 12352 12353
* 635 1
= 12355 11924
spec 66 628 1495
spec 12356 249 12357
refl 12350
law 12359
subst 12354 12349 3274 12358 12360
= 1 12352
* 12351 1
* 635 687
= 12363 12364
* 806 5
* 12366 1
* 806 59
= 12367 12368
all 12369
spec 86 628 1495
spec 12370 249 12371
spec 12365 3274 12372
subst 12362 12350 11988 12373 12360
subst 12348 12350 11809 12361 12374
refl 11988
law 12376
subst 12347 11988 11809 12375 12377
refl 11810
law 12379
subst 12346 11809 11988 12378 12380
subst 11992 3274 11987 12344 12381
* 11840 1
* 5259 12383
* 11993 12355
= 12384 12385
* 5278 59
* 806 1
* 684 12388
= 12387 12389
all 12390
* 3052 59
* 922 70
= 12392 12393
all 12394
all 12395
spec 486 168 1495
spec 12396 628 12397
spec 12391 11849 12398
spec 12386 11850 12399
subst 11986 11989 11810 12382 12400
refl 11871
law 12402
subst 11985 11871 11810 12401 12403
refl 11865
law 12405
subst 11984 11810 11871 12404 12406
subst 11870 11873 11856 11982 12407
+ 11862 1
= 11863 12409
refl 11861
law 12411
subst 12410 11808 11811 1495 12412
subst 11864 11865 11856 12408 12413
+ 11842 1
* 3358 12415
+ 11862 11960
= 12416 12417
* 3414 8
+ 11831 11966
= 12419 12420
all 12421
spec 74 3275 1495
spec 12422 11851 12423
spec 12418 1 12424
subst 11859 11861 11856 12414 12425
mp 11857 11858 12426
intro 12427
mp 11848 11853 12428
intro 12429
mp 11839 1495 12430
intro 12431
gen 12432
mp 11814 11830 12433
intro 12434
dne 12435
mp 11807 1495 12436
intro 12437
gen 12438
mp 11699 11798 12439
intro 12440
dne 12441
mp 11696 1495 12442
intro 12443
gen 12444
mp 509 1495 12445
intro 12446
dne 12447
intro 12448
intro 12449
intro 12450
intro 12451
gen 12452
gen 12453
gen 12454
gen 12455
mp 532 11686 12456
intro 12457
* 9754 69
= 12459 1
* 112 83
* 112 69
* 127 12462
= 12463 1
* 112 10089
* 146 148
= 1 12466
spec 12065 70 12066
refl 482
law 12469
subst 12467 482 12465 12468 12470
= 12463 9630
= 12462 1
* 17 148
= 1 12474
= 12474 1
= 12474 70
refl 10089
law 12478
subst 12477 70 11124 11248 12479
subst 12476 11629 11492 11650 12480
subst 12475 10089 11492 12481 12479
* 17 64
= 12035 1
* 1 69
= 12044 59
refl 12485
law 12487
subst 12486 69 9783 11397 12488
* 11124 5
spec 11240 5 11241
* 70 5
= 12056 11124
refl 12492
law 12494
subst 12493 70 11124 11248 12495
= 1 12056
spec 11223 5 11253
subst 12497 12492 12483 12498 12495
subst 12484 12492 12490 12496 12499
subst 12484 12490 12485 12491 12500
subst 12484 12485 11492 12489 12501
= 12462 424
refl 83
law 12504
subst 12503 59 64 11216 12505
subst 12473 12483 11492 12502 12506
subst 12473 11492 10089 12482 12507
refl 12461
law 12509
subst 12472 83 10089 12508 12510
subst 12464 12465 482 12471 12511
spec 10492 59 10495
subst 12460 12461 482 12512 12513
gen 12514
gen 12515
gen 12516
gen 12517
mp 487 12458 12518
intro 12519
spec 469 1 1495
mp 415 12521 1495
* 168 1
* 17 11121
s 12524
= 12523 12525
imp 12526 89
all 12527
imp 12528 89
s 59
* 6 12530
= 12531 473
spec 12527 12530 1495
s 64
* 193 12534
* 1 1
* 1 12536
s 12537
= 12535 12538
subst 7443 5 193 1495 7445
* 6 5
s 12541
* 5755 12542
= 12543 1
+ 12536 12537
+ 12536 12545
+ 12536 12546
+ 1 12547
+ 1 12548
+ 1 12549
+ 51 12550
+ 51 12551
* 193 193
* 193 12553
s 12554
* 6 6
* 6 12556
s 12557
= 1 12558
= 12558 1
+ 12551 51
+ 471 472
+ 471 12562
+ 471 12563
+ 5 12564
+ 5 12565
+ 5 12566
+ 51 12567
+ 12568 51
= 12569 1
+ 12550 51
+ 51 12571
+ 12567 51
+ 51 12573
= 12574 233
= 12573 1
+ 51 12549
+ 1 12577
spec 10621 12549 10623
+ 12549 51
+ 1 12580
+ 12566 51
+ 5 12582
= 12583 8
= 12582 1
+ 51 12548
+ 1 12586
spec 10621 12548 10623
+ 12548 51
+ 1 12589
+ 12565 51
+ 5 12591
= 12592 8
= 12591 1
+ 51 12547
+ 1 12595
spec 10621 12547 10623
+ 12547 51
+ 1 12598
+ 12564 51
+ 5 12600
= 12601 8
= 12600 1
+ 51 12546
+ 12536 12604
+ 471 233
+ 471 1
+ 51 12607
= 12606 12608
+ 11121 8
+ 11121 1
+ 5 12611
= 12610 12612
all 12613
spec 34 12536 1495
spec 12614 51 12615
spec 12609 12546 12616
+ 12546 51
+ 12536 12618
+ 12563 51
+ 471 12620
= 12621 12607
= 12620 1
+ 51 12545
+ 12536 12624
spec 12609 12545 12616
+ 12545 51
+ 12536 12627
+ 12562 51
+ 471 12629
= 12630 12607
= 12629 1
+ 51 12537
+ 12536 12633
spec 12609 12537 12616
+ 12537 51
+ 12536 12636
+ 472 51
+ 471 12638
= 12639 12607
+ 472 1
+ 1 472
= 12641 12642
spec 15 12537 1495
spec 12643 51 12644
refl 12637
law 12646
subst 12640 12636 12633 12645 12647
+ 12562 1
+ 471 12641
= 12649 12650
+ 11121 5
+ 12652 1
= 12653 12610
all 12654
spec 23 12536 1495
spec 12655 12537 12656
spec 12651 51 12657
subst 12632 12637 12634 12648 12658
subst 12632 12634 12624 12635 12659
refl 12628
law 12661
subst 12631 12627 12624 12660 12662
+ 12563 1
+ 471 12649
= 12664 12665
spec 12655 12545 12656
spec 12666 51 12667
subst 12623 12628 12625 12663 12668
subst 12623 12625 12604 12626 12669
refl 12619
law 12671
subst 12622 12618 12604 12670 12672
+ 12564 1
+ 471 12664
= 12674 12675
spec 12655 12546 12656
spec 12676 51 12677
subst 12603 12619 12605 12673 12678
subst 12603 12605 12595 12617 12679
refl 12599
law 12681
subst 12602 12598 12595 12680 12682
+ 12565 1
+ 5 12674
= 12684 12685
spec 22 12547 9067
spec 12686 51 12687
subst 12594 12599 12596 12683 12688
subst 12594 12596 12586 12597 12689
refl 12590
law 12691
subst 12593 12589 12586 12690 12692
+ 12566 1
+ 5 12684
= 12694 12695
spec 22 12548 9067
spec 12696 51 12697
subst 12585 12590 12587 12693 12698
subst 12585 12587 12577 12588 12699
refl 12581
law 12701
subst 12584 12580 12577 12700 12702
+ 12567 1
+ 5 12694
= 12704 12705
spec 22 12549 9067
spec 12706 51 12707
subst 12576 12581 12578 12703 12708
subst 12576 12578 12551 12579 12709
refl 12572
law 12711
subst 12575 12571 12551 12710 12712
+ 12568 1
+ 51 12704
= 12714 12715
spec 11171 12550 11172
spec 12716 51 12717
subst 12570 12572 12552 12713 12718
s 12551
= 1 12569
+ 12551 0
s 12722
+ 12568 0
s 12724
= 12725 193
add0 12551
law 12727
refl 12723
law 12729
subst 12726 12722 12551 12728 12730
addS 12551 0
law 12732
subst 12570 12723 12720 12731 12733
refl 12561
law 12735
subst 12721 12561 12720 12734 12736
= 12558 193
= 12557 1
+ 1 12536
+ 1 12740
+ 51 12741
* 233 12742
+ 5 471
+ 5 12744
+ 51 12745
* 9285 12746
= 12747 1
+ 1 12546
+ 12742 12749
+ 5 12563
+ 12746 12751
= 12752 1
+ 12741 12749
+ 51 12754
+ 12745 12751
+ 51 12756
= 12757 233
= 12756 1
+ 12740 12749
+ 1 12760
+ 12744 12751
+ 5 12762
= 12763 8
= 12762 1
+ 12536 12749
+ 1 12766
+ 471 12751
+ 5 12768
= 12769 8
+ 471 8
+ 5 12607
= 12771 12772
spec 12614 1 12615
spec 12773 12546 12774
refl 12767
law 12776
subst 12770 12766 12548 12775 12777
+ 12744 1
= 12779 12772
spec 22 12536 9067
spec 12780 12749 12781
subst 12765 12767 12549 12778 12782
refl 12761
law 12784
subst 12764 12760 12549 12783 12785
+ 12745 1
+ 5 12779
= 12787 12788
spec 22 12740 9067
spec 12789 12749 12790
subst 12759 12761 12550 12786 12791
refl 12755
law 12793
subst 12758 12754 12550 12792 12794
+ 12746 1
+ 51 12787
= 12796 12797
spec 11171 12741 11172
spec 12798 12749 12799
subst 12753 12755 12551 12795 12800
* 51 12742
* 1 12742
+ 12802 12803
* 51 12746
* 5 12746
+ 12805 12806
= 12807 1
+ 12742 12803
+ 12746 12806
= 12810 12796
= 12806 1
* 1 12741
+ 52 12813
* 5 12745
+ 9117 12815
= 12816 1
+ 1 12813
+ 5 12815
= 12819 8
= 12815 1
* 1 12740
+ 12536 12822
* 5 12744
+ 471 12824
= 12825 12607
* 5 8
+ 471 59
= 12827 12828
spec 73 1 9171
spec 12829 12536 12830
refl 12823
law 12832
subst 12826 12822 12545 12831 12833
spec 12829 12740 12830
subst 12821 12823 12546 12834 12835
refl 12818
law 12837
subst 12820 12813 12546 12836 12838
+ 1 12815
= 12816 12840
refl 12814
law 12842
subst 12841 52 1 9179 12843
subst 12817 12818 12749 12839 12844
spec 9186 12741 9187
subst 12812 12814 12749 12845 12846
refl 12809
law 12848
subst 12811 12803 12749 12847 12849
+ 1 12806
= 12807 12851
= 12805 1
* 51 12741
+ 11296 12854
* 51 12745
+ 11296 12856
= 12857 1
+ 51 12854
+ 51 12856
= 12860 233
= 12856 1
* 51 12740
+ 55 12863
* 51 12744
+ 218 12865
= 12866 1
+ 1 12863
+ 5 12865
= 12869 8
= 12865 1
* 51 12536
+ 55 12872
* 51 471
+ 218 12874
= 12875 1
+ 1 12872
+ 5 12874
= 12878 8
spec 56 12536 1495
refl 12877
law 12881
subst 12879 12872 12536 12880 12882
+ 1 12874
= 12875 12884
refl 12873
law 12886
subst 12885 55 1 9689 12887
subst 12876 12877 12740 12883 12888
spec 10589 1 10590
spec 10588 12536 12890
subst 12871 12873 12740 12889 12891
refl 12868
law 12893
subst 12870 12863 12740 12892 12894
+ 1 12865
= 12866 12896
refl 12864
law 12898
subst 12897 55 1 9689 12899
subst 12867 12868 12741 12895 12900
spec 10588 12740 12890
subst 12862 12864 12741 12901 12902
refl 12859
law 12904
subst 12861 12854 12741 12903 12905
+ 1 12856
= 12857 12907
refl 12855
law 12909
subst 12908 11296 51 11311 12910
subst 12858 12859 12742 12906 12911
spec 11318 12741 11319
subst 12853 12855 12742 12912 12913
refl 12804
law 12915
subst 12852 12802 12742 12914 12916
subst 12808 12809 12750 12850 12917
spec 9289 1 9290
spec 9288 12742 12919
subst 12748 12804 12750 12918 12920
subst 12748 12750 12551 12801 12921
* 233 12553
* 9285 12556
= 12924 9286
= 12556 1
* 233 233
* 9285 9285
= 12928 1
+ 233 12740
spec 11170 12740 11764
* 1 233
+ 11316 12932
* 51 9285
* 5 9285
+ 12934 12935
= 12936 1
+ 233 12932
+ 9285 12935
= 12939 11169
= 12935 1
+ 52 12536
+ 9117 471
+ 1 471
= 12943 12944
refl 12942
law 12946
subst 12945 52 1 9179 12947
spec 9186 1 9187
subst 12941 12942 12740 12948 12949
refl 12938
law 12951
subst 12940 12932 12740 12950 12952
+ 1 12935
= 12936 12954
= 12934 1
+ 11296 218
= 12957 1
+ 51 55
+ 51 218
= 12960 233
refl 12959
law 12962
subst 12961 55 1 9689 12963
+ 1 218
= 12957 12965
refl 11317
law 12967
subst 12966 11296 51 11311 12968
subst 12958 12959 233 12964 12969
spec 11318 1 11319
subst 12956 11317 233 12970 12971
refl 12933
law 12973
subst 12955 11316 233 12972 12974
subst 12937 12938 12930 12953 12975
spec 9288 233 12919
subst 12929 12933 12930 12976 12977
subst 12929 12930 12742 12931 12978
* 233 193
* 9285 6
= 12981 9286
refl 12980
law 12983
subst 12982 193 233 11787 12984
* 1 6
= 12556 12986
refl 12553
law 12988
subst 12987 193 233 11787 12989
subst 12926 12980 12927 12985 12990
subst 12926 12927 12742 12979 12991
refl 12923
law 12993
subst 12925 12553 12742 12992 12994
* 1 12556
= 12557 12996
refl 12554
law 12998
subst 12997 193 233 11787 12999
subst 12739 12923 12743 12995 13000
subst 12739 12743 12551 12922 13001
refl 12555
law 13003
subst 12738 12554 12551 13002 13004
subst 12560 12720 12561 12737 13005
subst 12560 12561 12552 12719 13006
subst 12559 12555 12552 13007 13004
+ 51 233
+ 51 12740
* 13009 13010
+ 51 9285
+ 51 12744
* 13012 13013
= 13014 1
+ 1 12749
+ 51 13016
+ 13010 13017
+ 5 12751
+ 51 13019
+ 13013 13020
= 13021 1
+ 12740 13017
+ 51 13023
+ 12744 13020
+ 51 13025
= 13026 233
= 13025 1
+ 12536 13017
+ 1 13029
+ 471 13020
+ 5 13031
= 13032 8
= 13031 1
+ 12536 13016
+ 51 13035
+ 471 13019
+ 51 13037
= 13038 233
= 13037 1
spec 12773 12749 12774
subst 13040 12767 12549 12778 13041
refl 13036
law 13043
subst 13039 13035 12549 13042 13044
spec 12609 13016 12616
subst 13034 13036 12577 13045 13046
refl 13030
law 13048
subst 13033 13029 12577 13047 13049
spec 12780 13017 12781
subst 13028 13030 12578 13050 13051
subst 13028 12578 12551 12579 13052
refl 13024
law 13054
subst 13027 13023 12551 13053 13055
+ 13013 1
+ 51 12779
= 13057 13058
spec 11171 12740 11172
spec 13059 13017 13060
subst 13022 13024 12552 13056 13061
* 51 13010
* 233 13010
+ 13063 13064
* 51 13013
* 9285 13013
+ 13066 13067
= 13068 1
+ 13010 13064
+ 13013 13067
= 13071 13057
= 13067 1
+ 1 12545
+ 13010 13074
+ 5 12562
+ 13013 13076
= 13077 1
+ 12740 13074
+ 51 13079
+ 12744 13076
+ 51 13081
= 13082 233
= 13081 1
+ 12536 13074
+ 1 13085
+ 471 13076
+ 5 13087
= 13088 8
spec 12773 12545 12774
refl 13086
law 13091
subst 13089 13085 12749 13090 13092
spec 12780 13074 12781
subst 13084 13086 13016 13093 13094
refl 13080
law 13096
subst 13083 13079 13016 13095 13097
spec 13059 13074 13060
subst 13078 13080 13017 13098 13099
* 1 13010
+ 13063 13101
* 5 13013
+ 13066 13103
= 13104 1
+ 13010 13101
+ 13013 13103
= 13107 13057
= 13103 1
+ 52 12822
+ 9117 12824
= 13111 1
+ 1 12822
+ 5 12824
= 13114 8
refl 13113
law 13116
subst 13115 12822 12545 12831 13117
+ 1 12824
= 13111 13119
refl 13110
law 13121
subst 13120 52 1 9179 13122
subst 13112 13113 13074 13118 13123
spec 9186 12740 9187
subst 13109 13110 13074 13124 13125
refl 13106
law 13127
subst 13108 13101 13074 13126 13128
+ 1 13103
= 13104 13130
= 13066 1
+ 11296 12863
+ 11296 12865
= 13134 1
+ 51 12863
+ 51 12865
= 13137 233
refl 13136
law 13139
subst 13138 12863 12740 12892 13140
= 13134 12896
refl 13133
law 13143
subst 13142 11296 51 11311 13144
subst 13135 13136 13010 13141 13145
spec 11318 12740 11319
subst 13132 13133 13010 13146 13147
refl 13102
law 13149
subst 13131 13063 13010 13148 13150
subst 13105 13106 13075 13129 13151
spec 9288 13010 12919
subst 13073 13102 13075 13152 13153
subst 13073 13075 13017 13100 13154
refl 13070
law 13156
subst 13072 13064 13017 13155 13157
+ 1 13067
= 13068 13159
refl 13065
law 13161
subst 13160 13063 13010 13148 13162
subst 13069 13070 13018 13158 13163
* 13012 1
+ 55 9286
= 13165 13166
spec 9289 233 9290
spec 13167 13010 13168
subst 13015 13065 13018 13164 13169
subst 13015 13018 12552 13062 13170
* 193 1
s 13172
* 13009 13173
* 13012 12542
= 13175 13165
= 12542 1
+ 12740 51
+ 12744 51
= 13179 1
+ 51 12536
+ 1 13181
spec 10621 12536 10623
+ 12536 51
+ 1 13184
+ 471 51
+ 5 13186
= 13187 8
= 12607 12944
spec 15 12536 1495
spec 13189 51 13190
refl 13185
law 13192
subst 13188 13184 13181 13191 13193
spec 12780 51 12781
subst 13180 13185 13182 13194 13195
subst 13180 13182 13010 13183 13196
s 12740
= 1 13179
+ 12740 0
s 13200
+ 12744 0
s 13202
= 13203 193
add0 12740
law 13205
refl 13201
law 13207
subst 13204 13200 12740 13206 13208
addS 12740 0
law 13210
subst 13180 13201 13198 13209 13211
refl 13178
law 13213
subst 13199 13178 13198 13212 13214
= 12542 193
= 12541 1
* 233 1
* 9285 5
= 13219 1
+ 55 12536
+ 218 471
= 13222 12944
refl 13221
law 13224
subst 13223 55 1 9689 13225
spec 9288 1 12919
subst 13220 13221 12740 13226 13227
= 12541 64
refl 13172
law 13230
subst 13229 193 233 11787 13231
subst 13217 13218 12740 13228 13232
refl 13173
law 13234
subst 13216 13172 12740 13233 13235
subst 13177 13198 13178 13215 13236
subst 13177 13178 13010 13197 13237
refl 13174
law 13239
subst 13176 13173 13010 13238 13240
* 1 12542
= 12543 13242
s 193
= 5755 1
+ 233 51
+ 9285 51
= 13247 1
+ 51 11768
+ 51 11736
= 13250 233
refl 13249
law 13252
subst 13251 11768 233 11770 13253
spec 11170 51 11764
subst 13248 13249 13009 13254 13255
s 233
= 1 13247
+ 233 0
s 13259
+ 9285 0
s 13261
= 13262 193
add0 233
law 13264
refl 13260
law 13266
subst 13263 13259 233 13265 13267
addS 233 0
law 13269
subst 13248 13260 13257 13268 13270
refl 13246
law 13272
subst 13258 13246 13257 13271 13273
= 5755 193
refl 13244
law 13276
subst 13275 193 233 11787 13277
subst 13245 13257 13246 13274 13278
subst 13245 13246 13009 13256 13279
* 13244 13173
refl 13281
law 13282
subst 13243 13244 13009 13280 13283
subst 12544 13174 13011 13241 13284
subst 12544 13011 12552 13171 13285
subst 12544 12552 12555 13008 13286
subst 12539 193 5 12540 13287
mp 12532 12533 13288
intro 13289
mp 12529 1495 13290
intro 13291
gen 13292
mp 196 12522 13293
intro 13294
dne 13295
intro 13296
gen 13297
mp 479 12520 13298
intro 13299
spec 198 1 1495
= 0 1
imp 13302 89
imp 415 13303
spec 189 0 1495
spec 13304 1 13305
mp 415 13306 1495
subst 2320 1 0 1495 2324
mp 13302 13307 13308
intro 13309
mp 192 13301 13310
intro 13311
gen 13312
mp 470 13300 13313
intro 13314
= 8 249
imp 13316 89
all 13317
imp 13318 89
imp 13319 454
imp 415 13320
all 13321
imp 13322 458
imp 13323 89
imp 13324 89
imp 415 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 466 13330
all 13331
= 8 0
imp 13333 89
all 13334
imp 13335 89
imp 13336 454
imp 415 13337
all 13338
imp 13339 200
imp 13340 89
imp 13341 89
imp 415 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
ind 466
= 59 168
imp 13349 89
all 13350
imp 13351 89
imp 13336 13352
imp 415 13353
all 13354
imp 102 89
imp 13355 13356
imp 13357 89
imp 13358 89
imp 330 13359
imp 13360 89
spec 13345 193 1495
mp 330 1495 11701
= 233 0
imp 13364 89
all 13365
imp 13366 89
spec 181 0 1495
imp 108 415
imp 411 13369
all 13370
spec 125 51 1495
spec 13371 1 13372
spec 13370 0 13373
mp 415 13374 1495
mp 13336 13375 1495
mp 13367 13368 13376
intro 13377
dne 13378
intro 13379
intro 13380
gen 13381
mp 13355 1495 13382
mp 102 13383 7685
intro 13384
mp 13358 13363 13385
intro 13386
mp 13361 13362 13387
intro 13388
mp 13347 13348 13389
= 8 677
imp 13391 89
all 13392
imp 13393 89
imp 13394 454
imp 415 13395
all 13396
imp 751 89
imp 13397 13398
imp 13399 89
imp 13400 89
imp 415 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
* 5 168
= 233 13407
imp 13408 89
all 13409
imp 13410 89
* 17 249
= 59 13412
imp 13413 89
all 13414
imp 13415 89
imp 13319 13416
imp 415 13417
all 13418
= 113 13407
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13419 13424
imp 13425 89
imp 13426 89
imp 13411 13427
imp 13428 89
spec 13404 12986 1495
= 233 168
imp 13431 89
all 13432
imp 13433 89
spec 422 1 1495
spec 421 6 13435
mp 415 13436 1495
spec 330 5 1495
mp 13434 13437 13438
mp 13411 1495 13439
= 1 168
imp 13441 89
= 70 112
imp 13443 89
all 13444
imp 13445 89
= 70 148
imp 13447 89
all 13448
imp 13449 89
imp 13446 13450
spec 435 1 1495
spec 434 5 13452
spec 13451 168 13453
imp 495 547
imp 415 13455
spec 13456 1 1495
mp 415 13457 1495
spec 437 17 11003
spec 209 168 8424
mp 13319 13460 1495
mp 13442 13461 1495
mp 358 13459 13462
mp 450 13458 13463
mp 454 13454 13464
mp 13416 1495 13465
intro 13466
= 64 13407
spec 13414 5 1495
= 11124 13412
subst 2320 1 168 1495 2324
* 1 249
= 359 13472
spec 66 168 1495
spec 13473 5 13474
subst 13470 168 1 13471 13475
mp 13468 13469 13476
intro 13477
mp 13416 1495 13478
intro 13479
mp 13442 13467 13480
intro 13481
dne 13482
intro 13483
intro 13484
gen 13485
mp 13419 1495 13486
= 8 13407
imp 13488 89
all 13489
imp 13490 89
spec 6779 1 6780
spec 8589 12986 13492
mp 121 13493 1495
spec 445 1 1495
spec 444 6 13495
mp 13434 13496 13438
mp 13491 13494 13497
mp 13423 13487 13498
intro 13499
mp 13426 13440 13500
intro 13501
mp 13429 13430 13502
intro 13503
intro 13504
mp 121 1495 1495
intro 13506
intro 13507
mp 459 1495 13508
intro 13509
dne 13510
mp 121 13505 13511
intro 13512
mp 457 1495 1495
intro 13514
intro 13515
mp 459 1495 13516
intro 13517
dne 13518
mp 457 13513 13519
intro 13520
mp 460 1495 1495
intro 13522
intro 13523
mp 462 1495 13524
intro 13525
dne 13526
mp 460 13521 13527
intro 13528
mp 462 1495 6942
intro 13530
dne 13531
mp 415 13529 13532
intro 13533
mp 463 13534 1495
mp 13406 1495 13535
intro 13536
gen 13537
mp 465 1495 13538
intro 13539
dne 13540
intro 13541
gen 13542
mp 13332 13390 13543
gen 13544
mp 468 13315 13545
intro 13546
+ 9120 1
= 13548 69
imp 13549 89
all 13550
imp 13551 89
= 25 9120
imp 13553 89
all 13554
imp 13555 89
= 113 9973
imp 13557 89
all 13558
imp 13559 89
+ 9973 1
= 13561 5
imp 13562 89
all 13563
imp 13564 89
imp 13565 121
imp 13560 13566
spec 8590 9117 8591
spec 13567 59 13568
= 5 9117
spec 8431 9117 8432
= 1 9120
refl 9117
law 13573
subst 13572 9117 5 9143 13574
mp 13570 13571 13575
mp 13556 13569 13576
= 13561 148
imp 13578 89
all 13579
imp 13580 89
imp 415 13581
imp 10812 13582
= 147 9984
imp 13584 89
all 13585
imp 13586 89
imp 108 13587
imp 8639 13588
all 13589
= 6508 112
imp 13591 89
all 13592
imp 13593 89
* 262 17
+ 13595 1
= 13596 148
imp 13597 89
all 13598
imp 13599 89
imp 108 13600
imp 13594 13601
all 13602
all 13603
spec 157 5 1495
spec 13604 5 13605
spec 13590 51 13606
spec 13583 1 13607
mp 6977 13608 6979
mp 415 13609 1495
mp 13552 13577 13610
intro 13611
gen 13612
gen 13613
mp 446 13547 13614
intro 13615
+ 11738 1
= 13617 11736
imp 13618 89
all 13619
imp 13620 89
= 9851 18
imp 13622 89
all 13623
imp 13624 89
imp 13625 8587
all 13626
spec 166 5 1495
spec 13627 1 13628
spec 164 51 13629
= 169 11736
imp 13631 89
all 13632
imp 13633 89
= 13617 168
imp 13635 89
all 13636
imp 13637 89
+ 10136 1
= 13639 249
imp 13640 89
all 13641
imp 13642 89
= 13639 5
imp 13644 89
all 13645
imp 13646 89
imp 7042 13647
imp 13643 13648
+ 9298 1
= 13650 17
imp 13651 89
all 13652
imp 13653 89
= 13650 5
imp 13655 89
all 13656
imp 13657 89
imp 108 13658
imp 13654 13659
all 13660
spec 125 11736 1495
spec 13661 6 13662
spec 13649 11768 13663
= 11736 6
imp 11740 13647
spec 110 11736 1495
spec 13666 6 13667
refl 6
law 13669
subst 13441 6 9285 11757 13670
subst 11740 9285 6 13671 11737
mp 13665 13668 13672
mp 13638 13664 13673
= 7 11736
imp 13675 89
all 13676
imp 13677 89
= 781 168
imp 13679 89
all 13680
imp 13681 89
imp 186 7042
imp 13682 13683
spec 7051 193 7052
spec 13684 11768 13685
mp 173 13686 1495
= 193 11768
imp 11767 186
spec 110 193 1495
spec 13689 11768 13690
subst 11771 11768 233 11770 11785
subst 11767 233 11768 13692 11787
mp 13688 13691 13693
mp 13678 13687 13694
mp 13634 13674 13695
mp 13621 13630 13696
intro 13697
gen 13698
gen 13699
mp 439 13616 13700
intro 13701
= 9630 480
imp 13703 89
all 13704
imp 13705 89
* 112 64
= 13707 69
spec 13704 64 1495
* 127 9783
= 13710 1
* 424 5
* 9984 17
= 13713 11124
refl 13712
law 13715
subst 13714 424 17 1495 13716
= 1 13713
spec 10493 1 10494
spec 10019 5 13719
subst 13718 13712 13707 13720 13716
subst 13711 13712 69 13717 13721
mp 13708 13709 13722
intro 13723
mp 13706 1495 13724
intro 13725
gen 13726
mp 427 1495 13727
intro 13728
dne 13729
intro 13730
gen 13731
gen 13732
gen 13733
mp 436 13702 13734
intro 13735
+ 11296 1
= 13737 69
imp 13738 89
all 13739
imp 13740 89
= 233 11296
imp 13742 89
all 13743
imp 13744 89
= 13737 5
imp 13746 89
all 13747
imp 13748 89
imp 13749 415
imp 13745 13750
spec 13371 11296 13372
spec 13751 59 13752
= 51 11296
= 51 1
imp 13755 415
spec 110 51 1495
spec 13756 11296 13757
= 1 11296
refl 11296
law 13760
subst 13759 11296 51 11311 13761
mp 13754 13758 13762
mp 13745 13753 13763
= 13737 148
imp 13765 89
all 13766
imp 13767 89
imp 415 13768
imp 609 13769
= 8658 9984
imp 13771 89
all 13772
imp 13773 89
imp 108 13774
imp 491 13775
all 13776
spec 8673 5 8674
spec 13777 51 13778
spec 13770 1 13779
mp 411 13780 1495
mp 415 13781 1495
mp 13741 13764 13782
intro 13783
intro 13784
gen 13785
gen 13786
mp 423 13736 13787
intro 13788
imp 387 89
all 13790
= 7703 17
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 732 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
* 193 5
spec 371 13802 1495
spec 13801 17 13803
imp 740 89
all 13805
imp 13806 89
spec 13805 1 1495
imp 7710 740
* 512 1
+ 13810 5
= 13811 628
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 6638 13816
imp 13817 89
imp 13818 7017
all 13819
= 380 635
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 378 13825
imp 13826 89
= 635 389
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
imp 378 13832
imp 13833 89
imp 13827 13834
all 13835
all 13836
spec 400 112 1495
spec 13837 17 13838
spec 13820 5 13839
spec 13809 1 13840
mp 387 13841 1495
mp 396 13808 13842
intro 13843
mp 13807 1495 13844
intro 13845
gen 13846
mp 13791 13804 13847
intro 13848
dne 13849
gen 13850
gen 13851
gen 13852
mp 407 13789 13853
intro 13854
mp 386 1495 7837
intro 13856
dne 13857
mp 378 1495 13858
mp 384 1495 1495
intro 13860
intro 13861
mp 386 1495 13862
intro 13863
dne 13864
spec 266 1 1495
= 1 7850
subst 13867 380 127 1495 7858
subst 3778 380 389 7859 13868
mp 390 13866 13869
intro 13870
mp 268 1495 13871
intro 13872
gen 13873
mp 383 13865 13874
intro 13875
dne 13876
mp 393 13859 13877
intro 13878
intro 13879
gen 13880
gen 13881
gen 13882
gen 13883
mp 401 13855 13884
intro 13885
= 360 168
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 358 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 370 13896
all 13897
= 7 168
imp 13899 89
all 13900
imp 13901 89
+ 12523 5
= 13903 0
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
imp 13902 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
ind 370
+ 58 0
= 13915 0
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 330 13920
imp 13921 89
spec 13911 0 1495
* 193 0
+ 13924 0
= 13925 0
spec 13917 0 1495
* 6 0
+ 13928 0
= 13929 1
mul0 193
law 13931
add0 13924
law 13933
subst 13930 13924 0 13932 13934
mp 13926 13927 13935
intro 13936
mp 13919 13363 13937
intro 13938
mp 13922 13923 13939
intro 13940
mp 13913 13914 13941
+ 687 5
= 13943 249
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 10790 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
mp 364 1495 1495
intro 13954
intro 13955
mp 366 1495 13956
intro 13957
dne 13958
+ 7895 5
= 13960 677
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 10881 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
= 6 249
imp 13971 89
+ 3554 1
= 13973 677
imp 13974 89
all 13975
imp 13976 89
+ 687 168
= 13978 249
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
imp 13977 13983
imp 13984 89
spec 13968 6 1495
imp 11735 89
= 251 5
imp 13988 89
all 13989
imp 13990 89
imp 13987 13991
imp 7042 13992
spec 210 6 1495
spec 13993 249 13994
mp 6985 13995 1495
mp 13972 13996 1495
mp 13977 1495 13997
+ 359 6
= 13999 168
spec 13980 1 1495
+ 684 168
= 14002 1
s 360
s 7880
= 14005 193
refl 14004
law 14007
subst 14006 360 17 1495 14008
addS 359 5
law 14010
subst 14003 14004 168 14009 14011
mp 14000 14001 14012
intro 14013
mp 13982 13998 14014
intro 14015
mp 13985 13986 14016
intro 14017
mp 13970 1495 14018
intro 14019
+ 687 0
= 14021 249
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 8647 14026
imp 14027 89
spec 13968 0 1495
spec 330 112 1495
mp 8647 1495 14030
* 249 193
+ 14032 0
= 14033 168
spec 14023 193 1495
+ 8317 0
= 14036 1
+ 359 249
= 8162 1
+ 64 1
+ 64 168
= 14040 14041
= 1 677
subst 13441 6 249 1495 13670
refl 249
law 14045
subst 14043 249 6 14044 14046
+ 58 6
refl 14048
law 14049
subst 14042 6 249 14047 14050
subst 14039 13999 168 14012 14051
mulS 249 1
law 14053
add0 14032
law 14055
subst 14037 14032 14038 14054 14056
subst 14037 14038 168 14052 14057
mp 14034 14035 14058
intro 14059
mp 14025 14031 14060
intro 14061
mp 14028 14029 14062
intro 14063
mp 13970 1495 14064
intro 14065
mp 13972 14020 14066
intro 14067
dne 14068
mp 13970 1495 14069
intro 14070
gen 14071
mp 363 13959 14072
intro 14073
dne 14074
intro 14075
mp 366 1495 8053
intro 14077
dne 14078
mp 358 14076 14079
mp 13953 1495 14080
intro 14081
gen 14082
mp 369 1495 14083
intro 14084
dne 14085
intro 14086
gen 14087
mp 13898 13942 14088
gen 14089
mp 372 13886 14090
intro 14091
s 216
= 14093 225
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 223 14098
imp 14099 89
= 14093 241
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 239 14105
imp 14106 89
= 14093 264
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 261 14112
imp 14113 89
= 14093 279
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 277 14119
imp 14120 89
= 14093 298
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
imp 296 14126
imp 14127 89
imp 14121 14128
imp 14114 14129
imp 335 14130
all 14131
all 14132
all 14133
imp 14107 89
imp 14134 14135
imp 14136 89
imp 14137 89
imp 14107 14138
imp 14139 89
imp 14140 89
imp 14100 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
spec 352 14093 1495
s 11296
= 217 14148
imp 14149 89
all 14150
imp 14151 89
* 1 14148
+ 14153 51
= 14093 14154
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 14152 14159
imp 14160 89
* 216 51
s 14162
= 233 14163
imp 14164 89
all 14165
imp 14166 89
* 1 14163
+ 14168 0
= 14093 14169
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 14167 14174
imp 14175 89
* 249 51
s 14177
= 169 14178
imp 14179 89
all 14180
imp 14181 89
* 1 14178
+ 14183 17
= 14093 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14182 14189
imp 14190 89
* 250 51
s 14192
= 7 14193
imp 14194 89
all 14195
imp 14196 89
* 1 14193
+ 14198 5
= 14093 14199
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 14197 14204
imp 14205 89
* 290 51
s 14207
= 289 14208
imp 14209 89
all 14210
imp 14211 89
* 1 14208
+ 14213 287
= 14093 14214
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 14212 14219
imp 14220 89
imp 14206 14221
imp 14191 14222
imp 335 14223
all 14224
all 14225
all 14226
imp 14176 89
imp 14227 14228
imp 14229 89
imp 14230 89
imp 14176 14231
imp 14232 89
imp 14233 89
imp 14161 14234
imp 14235 89
spec 14144 51 1495
+ 216 0
= 14238 14148
spec 14150 0 1495
= 14238 1
+ 51 51
= 1 14148
= 14148 1
= 1 14242
= 14242 1
+ 51 0
s 14247
= 14248 193
add0 51
law 14250
refl 14248
law 14252
subst 14249 14247 51 14251 14253
addS 51 0
law 14255
subst 14246 14248 216 14254 14256
refl 14242
law 14258
subst 14245 14242 216 14257 14259
= 14148 193
refl 14148
law 14262
subst 14261 11296 51 11311 14263
subst 14244 216 14242 14260 14264
subst 14243 14148 14242 14265 14263
+ 14242 0
add0 14242
law 14268
= 14238 11773
refl 14238
law 14271
subst 14270 216 14242 14260 14272
subst 14241 14267 14242 14269 14273
subst 14241 14242 14148 14266 14274
mp 14239 14240 14275
intro 14276
mp 14152 1495 14277
* 51 14148
+ 14279 51
= 14093 14280
spec 14156 51 1495
= 14093 1
+ 51 14242
= 1 14280
= 14280 1
+ 14242 51
+ 14242 1
= 14288 13009
spec 11171 51 11172
spec 14289 51 14290
= 14280 11768
= 14279 1
* 51 14242
= 14294 1
+ 11296 11296
= 14296 1
+ 51 11296
= 14298 233
refl 14298
law 14300
subst 14299 11296 51 11311 14301
+ 1 11296
= 14296 14303
refl 14296
law 14305
subst 14304 11296 51 11311 14306
subst 14297 14298 14242 14302 14307
spec 11318 51 11319
subst 14295 14296 14242 14308 14309
= 14279 55
refl 14279
law 14312
subst 14311 14148 14242 14265 14313
subst 14293 14294 14242 14310 14314
refl 14280
law 14316
subst 14292 14279 14242 14315 14317
subst 14286 14287 14284 14291 14318
subst 14285 14280 14284 14319 14317
s 14242
= 1 14287
= 14287 1
s 14267
= 14324 193
refl 14324
law 14326
subst 14325 14267 14242 14269 14327
addS 14242 0
law 14329
subst 14323 14324 14321 14328 14330
refl 14287
law 14332
subst 14322 14287 14321 14331 14333
= 14093 193
refl 14093
law 14336
subst 14335 216 14242 14260 14337
subst 14283 14321 14287 14334 14338
subst 14283 14287 14284 14291 14339
subst 14283 14284 14280 14320 14340
mp 14281 14282 14341
intro 14342
mp 14158 14278 14343
intro 14344
mp 14161 1495 14345
+ 51 216
= 14347 14163
spec 14165 216 1495
= 14347 1
= 1 14163
= 14163 1
= 14163 193
= 14162 1
* 14242 51
= 14355 1
* 14242 1
+ 55 55
= 14357 14358
spec 9289 51 9290
spec 14359 51 14360
subst 14356 14296 14242 14308 14361
= 14162 52
refl 14162
law 14364
subst 14363 216 14242 14260 14365
subst 14354 14355 14242 14362 14366
refl 14163
law 14368
subst 14353 14162 14242 14367 14369
subst 14352 14321 14287 14334 14370
subst 14352 14287 14284 14291 14371
subst 14351 14163 14284 14372 14369
= 14347 233
refl 14347
law 14375
subst 14374 216 14242 14260 14376
subst 14350 14284 14163 14373 14377
mp 14348 14349 14378
intro 14379
mp 14167 1495 14380
* 51 14163
+ 14382 0
= 14093 14383
spec 14171 51 1495
= 1 14383
= 14383 1
+ 14284 0
add0 14284
law 14389
= 14383 11773
= 14382 1
* 51 14284
= 14393 1
+ 11296 14294
= 14395 1
+ 51 14294
= 14397 233
refl 14397
law 14399
subst 14398 14294 14242 14310 14400
+ 1 14294
= 14395 14402
refl 14395
law 14404
subst 14403 11296 51 11311 14405
subst 14396 14397 14284 14401 14406
spec 11318 14242 11319
subst 14394 14395 14284 14407 14408
= 14382 55
refl 14382
law 14411
subst 14410 14163 14284 14372 14412
subst 14392 14393 14284 14409 14413
refl 14383
law 14415
subst 14391 14382 14284 14414 14416
subst 14387 14388 14284 14390 14417
subst 14386 14383 14284 14418 14416
subst 14283 14284 14383 14419 14340
mp 14384 14385 14420
intro 14421
mp 14173 14381 14422
intro 14423
mp 14176 1495 14424
= 251 249
imp 14426 89
all 14427
imp 14428 89
spec 181 168 1495
= 3352 51
imp 14431 89
all 14432
imp 14433 89
imp 415 3540
imp 14434 14435
spec 3553 51 3555
spec 14436 168 14437
mp 335 14438 1495
mp 8643 14439 8678
mp 14429 14430 14440
intro 14441
dne 14442
intro 14443
intro 14444
intro 14445
gen 14446
gen 14447
gen 14448
mp 14227 1495 14449
mp 14176 14450 14424
intro 14451
mp 14230 14425 14452
intro 14453
mp 14233 14346 14454
intro 14455
mp 14236 14237 14456
intro 14457
mp 14146 14147 14458
intro 14459
mp 354 14092 14460
intro 14461
imp 97 330
spec 175 0 1495
spec 14463 1 14464
mp 97 14465 10772
gen 14466
mp 331 14462 14467
intro 14468
imp 255 14130
all 14470
all 14471
all 14472
imp 14100 89
imp 14473 14474
imp 14475 89
imp 14476 89
imp 14107 14477
imp 14478 89
imp 14479 89
imp 14100 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
spec 324 14093 1495
imp 255 14223
all 14487
all 14488
all 14489
imp 14161 89
imp 14490 14491
imp 14492 89
imp 14493 89
imp 14176 14494
imp 14495 89
imp 14496 89
imp 14161 14497
imp 14498 89
spec 14483 51 1495
= 2 249
imp 14501 89
all 14502
imp 14503 89
= 3352 0
imp 14505 89
all 14506
imp 14507 89
imp 97 3540
imp 14508 14509
spec 3553 0 3555
spec 14510 168 14511
mp 255 14512 1495
spec 97 168 1495
mp 14504 14513 14514
mp 14429 14430 14515
intro 14516
dne 14517
intro 14518
intro 14519
intro 14520
gen 14521
gen 14522
gen 14523
mp 14490 1495 14524
mp 14161 14525 14345
intro 14526
mp 14493 14425 14527
intro 14528
mp 14496 14346 14529
intro 14530
mp 14499 14500 14531
intro 14532
mp 14485 14486 14533
intro 14534
mp 326 14469 14535
intro 14536
spec 7051 1 7052
spec 10766 5 14538
spec 7412 1 7413
mp 108 14540 1495
mp 187 14541 1495
mp 186 14539 14542
mp 204 14543 1495
mp 7033 7034 14544
intro 14545
dne 14546
intro 14547
intro 14548
gen 14549
gen 14550
mp 215 14537 14551
intro 14552
mp 192 13301 1495
= 678 112
imp 14555 89
all 14556
imp 14557 89
spec 14556 1 1495
+ 677 5
= 14560 1
= 1 133
refl 135
law 14563
subst 14562 135 17 1495 14564
subst 2858 17 135 14565 2927
= 14560 128
+ 51 2611
+ 112 193
+ 127 6
= 1 14570
= 14570 1
+ 112 233
+ 127 9285
= 14574 1
+ 51 113
+ 51 6590
= 14577 233
spec 9523 1 9524
refl 14576
law 14580
subst 14578 113 2611 14579 14581
+ 127 233
+ 51 128
= 14583 14584
spec 9535 51 9536
spec 14585 1 14586
subst 14575 14576 14568 14582 14587
= 14570 128
refl 14569
law 14590
subst 14589 193 233 11787 14591
subst 14572 14573 14568 14588 14592
subst 14571 14569 14568 14593 14591
+ 9928 1
+ 9266 5
= 14596 1
+ 9266 1
= 14598 14584
spec 11171 112 11172
spec 14599 1 14600
subst 14597 14576 14568 14582 14601
= 14560 13
refl 781
law 14604
subst 14603 249 9928 10154 14605
subst 14561 14595 14568 14602 14606
subst 14561 14568 14569 14594 14607
subst 14567 193 5 12540 14608
subst 14561 135 17 14566 14609
mp 10761 14559 14610
intro 14611
mp 14558 1495 14612
intro 14613
gen 14614
mp 196 14554 14615
intro 14616
dne 14617
mp 10764 1495 14618
intro 14619
= 112 113
= 1 10140
refl 11743
law 14623
subst 14622 11743 17 12157 14624
subst 14621 0 1 13308 14625
subst 2913 25 5 1495 14626
mp 37 1495 14627
intro 14628
dne 14629
mp 10764 1495 14630
intro 14631
mp 192 14620 14632
intro 14633
dne 14634
mp 10764 1495 14635
intro 14636
gen 14637
mp 107 1495 14638
intro 14639
dne 14640
intro 14641
intro 14642
gen 14643
gen 14644
mp 211 14553 14645
intro 14646
imp 186 89
= 8 168
imp 14649 89
all 14650
imp 14651 89
imp 14648 14652
all 14653
imp 206 14654
all 14655
imp 97 89
imp 14657 13336
all 14658
ind 206
mp 97 1495 10772
intro 14661
dne 14662
intro 14663
gen 14664
mp 14659 14660 14665
= 25 249
imp 14667 89
all 14668
imp 14669 89
spec 175 1 1495
spec 174 17 14671
imp 13398 495
spec 14673 1 1495
imp 751 5737
spec 175 17 1495
spec 14675 1 14676
mp 121 14677 1495
subst 5657 193 5 12540 14678
mp 10764 1495 14679
intro 14680
mp 458 14674 14681
mp 450 14672 14682
subst 13394 193 5 12540 14683
mp 14670 1495 14684
intro 14685
gen 14686
mp 196 14554 14687
intro 14688
dne 14689
mp 14652 1495 14690
intro 14691
spec 97 6 1495
subst 13319 0 1 13308 14693
mp 14652 1495 14694
intro 14695
mp 192 14692 14696
intro 14697
dne 14698
intro 14699
gen 14700
intro 14701
gen 14702
mp 14656 14666 14703
mp 207 14647 14704
intro 14705
= 193 0
imp 14707 89
= 6 193
imp 14709 89
all 14710
imp 14711 89
imp 14708 14712
imp 198 14713
all 14714
= 0 0
imp 14716 89
= 0 193
imp 14718 89
all 14719
imp 14720 89
imp 14717 14721
ind 198
refl 0
law 14724
mp 14716 1495 14725
intro 14726
dne 14727
intro 14728
mp 14722 14723 14729
= 193 193
spec 14710 1 1495
refl 193
law 14733
mp 14731 14732 14734
intro 14735
intro 14736
intro 14737
gen 14738
mp 14715 14730 14739
mp 199 14706 14740
intro 14741
mp 186 14539 1495
spec 110 1 1495
spec 109 5 14744
subst 7443 5 1 1495 7445
mp 2320 14745 14746
mp 204 14743 14747
mp 7033 7034 14748
intro 14749
intro 14750
gen 14751
gen 14752
mp 190 14742 14753
intro 14754
nz 1
law 14756
+ 5 193
= 14758 11741
+ 1 6
= 14760 11773
= 6 0
imp 14761 14762
+ 1 168
= 14764 13
= 168 5
imp 14765 14766
all 14767
spec 46 193 1495
spec 14768 0 14769
spec 14763 5 14770
+ 17 6
= 14772 1
= 1 11743
refl 11741
law 14775
subst 14774 11741 5 11747 14776
subst 11719 5 11741 14777 1495
+ 17 9285
= 14779 1
+ 17 233
= 14781 11729
spec 9376 51 9377
spec 14782 1 14783
subst 14780 10620 11716 11727 14784
= 14772 25
refl 14758
law 14787
subst 14786 193 233 11787 14788
subst 14773 10619 11716 14785 14789
subst 14773 11716 7 11762 14790
subst 14773 7 11741 14778 14791
mp 14759 14771 14792
mp 14707 14757 14793
mp 89 1495 14794
intro 14795
gen 14796
mp 179 1495 14797
intro 14798
dne 14799
intro 14800
gen 14801
mp 182 14755 14802
intro 14803
spec 13680 1 1495
+ 249 5
= 14806 193
= 1 135
refl 25
law 14809
subst 14808 25 5 1495 14810
subst 7443 5 25 14811 7445
= 14806 1
+ 51 42
s 25
s 135
= 1 14816
= 14816 1
+ 42 51
+ 5 112
+ 14820 51
= 14821 1
+ 1 11720
spec 10621 17 10623
+ 1 11738
+ 5 10136
= 14826 8
refl 14825
law 14828
subst 14827 11738 11720 12152 14829
+ 14820 1
= 14831 9374
spec 22 17 9067
spec 14832 51 14833
subst 14822 14825 14823 14830 14834
subst 14822 14823 14814 14824 14835
s 42
= 1 14821
+ 42 0
s 14839
+ 14820 0
s 14841
= 14842 193
add0 42
law 14844
refl 14840
law 14846
subst 14843 14839 42 14845 14847
addS 42 0
law 14849
subst 14822 14840 14837 14848 14850
refl 14819
law 14852
subst 14838 14819 14837 14851 14853
= 14816 193
spec 6786 1 6787
refl 14815
law 14857
subst 14855 25 42 14856 14858
subst 14818 14837 14819 14854 14859
subst 14818 14819 14814 14836 14860
subst 14817 14815 14814 14861 14858
+ 9928 5
= 14863 1
+ 51 135
= 14865 233
refl 11729
law 14867
subst 14866 25 42 14856 14868
= 14595 14576
spec 11171 17 11172
spec 14870 1 14871
subst 14864 11729 14814 14869 14872
= 14806 13
refl 169
law 14875
subst 14874 168 11720 12167 14876
subst 14813 11728 14814 14873 14877
subst 14813 14814 14815 14862 14878
subst 14807 25 5 14812 14879
mp 170 14805 14880
intro 14881
mp 13682 1495 14882
intro 14883
gen 14884
mp 107 1495 14885
intro 14886
dne 14887
intro 14888
gen 14889
gen 14890
mp 176 14804 14891
intro 14892
spec 130 1 1495
+ 113 5
= 14895 18
= 9851 113
= 6590 112
imp 14897 14898
= 6457 8
= 6456 5
imp 14900 14901
all 14902
spec 40 113 1495
spec 14903 17 14904
spec 14899 5 14905
+ 6590 17
= 14907 1
+ 1 14820
+ 133 5
= 1 14910
= 14910 1
+ 17 127
+ 14913 5
= 14914 1
+ 5 2611
spec 32 112 9392
+ 17 6590
= 14918 25
refl 9374
law 14920
subst 14919 113 2611 14579 14921
+ 14913 1
+ 17 128
= 14923 14924
spec 9024 112 9025
spec 14925 1 14926
subst 14915 9374 14916 14922 14927
subst 14915 14916 14909 14917 14928
= 14910 13
spec 9523 5 9524
refl 159
law 14932
subst 14930 135 14820 14931 14933
subst 14912 14831 14909 14929 14934
subst 14911 159 14909 14935 14933
+ 2611 5
+ 5 127
+ 14938 17
= 14939 1
+ 1 135
+ 5 133
= 14942 8
refl 14941
law 14944
subst 14943 135 14820 14931 14945
+ 14938 1
= 14947 9544
spec 22 112 9067
spec 14948 5 14949
subst 14940 14941 14909 14946 14950
= 14907 42
refl 14895
law 14953
subst 14952 113 2611 14579 14954
subst 14908 14937 14909 14951 14955
subst 14908 14909 159 14936 14956
subst 14908 159 18 1495 14957
mp 14896 14906 14958
mp 114 14894 14959
intro 14960
mp 132 1495 14961
intro 14962
gen 14963
mp 162 1495 14964
intro 14965
dne 14966
intro 14967
gen 14968
gen 14969
gen 14970
mp 167 14893 14971
intro 14972
* 262 112
+ 14974 1
= 14975 146
imp 14976 89
all 14977
imp 14978 89
* 628 127
+ 14980 1
= 14981 14974
imp 14982 89
all 14983
imp 14984 89
+ 9759 9630
+ 14974 14986
= 14987 146
spec 14983 14986 1495
+ 9784 64
+ 14980 14990
= 14991 10277
= 1 8907
refl 591
law 14994
subst 14993 591 127 1495 14995
subst 2607 127 591 14996 2609
* 8907 5
+ 9784 14998
+ 14980 14999
* 8907 1
= 15000 15001
= 1 6590
refl 113
law 15004
subst 15003 113 17 1495 15005
subst 2858 17 113 15006 2927
= 15000 1
+ 9759 9899
+ 8948 15009
+ 64 15010
* 591 113
* 8907 6590
= 1 15013
= 15013 1
+ 5 262
* 15016 2611
+ 17 628
* 15018 14938
= 15019 1
+ 64 9759
+ 8948 9899
+ 15021 15022
+ 9783 9784
* 127 628
+ 8967 15025
+ 15024 15026
= 15027 1
+ 9759 15022
+ 64 15029
+ 9784 15026
+ 9783 15031
= 15032 9802
+ 9784 8994
+ 8967 11156
= 15034 15035
spec 12211 8948 12212
spec 15036 9899 15037
refl 15030
law 15039
subst 15033 15029 15010 15038 15040
+ 15024 1
+ 9783 11156
= 15042 15043
spec 9919 9759 9920
spec 15044 15022 15045
subst 15028 15030 15011 15041 15046
* 5 2611
* 262 2611
+ 15048 15049
* 17 14938
* 628 14938
+ 15051 15052
= 15053 1
+ 15021 15049
+ 15024 15052
= 15056 15042
= 15052 1
+ 9282 14974
+ 9603 14980
= 15060 1
+ 8948 14974
+ 8967 14980
= 15063 8994
spec 9610 112 9611
refl 15062
law 15066
subst 15064 14974 9899 15065 15067
+ 1 14980
= 15060 15069
refl 15059
law 15071
subst 15070 9282 8948 9612 15072
subst 15061 15062 15022 15068 15073
* 628 8
+ 9603 9609
= 15075 15076
* 635 8
* 635 5
+ 15079 12355
= 15078 15080
all 15081
spec 74 262 1495
spec 15082 1 15083
spec 15077 112 15084
subst 15058 15059 15022 15074 15085
refl 15055
law 15087
subst 15057 15049 15022 15086 15088
+ 1 15052
= 15053 15090
= 15051 1
+ 59 9759
+ 69 9784
= 15094 12031
refl 15093
law 15096
subst 15095 59 64 11216 15097
spec 9134 1 9135
spec 72 112 15099
subst 15092 15093 15021 15098 15100
refl 15050
law 15102
subst 15091 15048 15021 15101 15103
subst 15054 15055 15023 15089 15104
* 15018 1
+ 70 9609
= 15106 15107
* 135 1
+ 424 59
= 15109 15110
all 15111
spec 80 5 1495
spec 15112 262 15113
spec 15108 2611 15114
subst 15020 15050 15023 15105 15115
subst 15020 15023 15011 15047 15116
* 15016 113
* 15018 6590
= 15119 15106
refl 15118
law 15121
subst 15120 113 2611 14579 15122
* 1 6590
= 15013 15124
spec 9228 5 9229
refl 15012
law 15127
subst 15125 591 15016 15126 15128
subst 15015 15118 15017 15123 15129
subst 15015 15017 15011 15117 15130
subst 15014 15012 15011 15131 15128
+ 8948 9759
+ 64 15133
+ 9899 15134
+ 8967 9784
+ 9783 15136
+ 15025 15137
= 15138 1
+ 9899 15133
+ 64 15140
+ 15025 15136
+ 9783 15142
= 15143 9802
= 15142 1
+ 9899 9759
+ 8948 15146
+ 15025 9784
+ 8967 15148
= 15149 8994
+ 15025 1
+ 1 15025
= 15151 15152
spec 15 9899 1495
spec 15153 9759 15154
refl 15147
law 15156
subst 15150 15146 15009 15155 15157
+ 15025 8994
+ 8967 15151
= 15159 15160
* 262 635
+ 15162 8
+ 15162 1
+ 5 15164
= 15163 15165
all 15166
spec 34 9899 1495
spec 15167 8948 15168
spec 15161 9759 15169
subst 15145 15147 15010 15158 15170
refl 15141
law 15172
subst 15144 15140 15010 15171 15173
+ 15025 9802
+ 9783 15151
= 15175 15176
spec 15167 64 15168
spec 15177 15133 15178
subst 15139 15141 15011 15174 15179
* 591 1
+ 9759 15181
+ 9899 15182
+ 15025 14999
= 15184 15151
= 14999 1
+ 64 8948
+ 9759 15187
+ 9783 8967
+ 9784 15189
= 15190 1
+ 9759 8948
+ 64 15192
+ 9784 8967
+ 9783 15194
= 15195 9802
spec 12032 8948 12033
refl 15193
law 15198
subst 15196 15192 15133 15197 15199
+ 9784 9802
= 15201 15043
spec 12211 64 12212
spec 15202 8948 15203
subst 15191 15193 15134 15200 15204
= 14999 11156
= 14998 1
* 15016 1
* 15018 5
= 15209 1
+ 59 9282
+ 69 9603
= 15212 1
+ 64 9282
+ 9783 9603
= 15215 9802
refl 15214
law 15217
subst 15216 9282 8948 9612 15218
= 15212 9616
refl 15211
law 15221
subst 15220 59 64 11216 15222
subst 15213 15214 15187 15219 15223
spec 15108 1 15114
subst 15210 15211 15187 15224 15225
= 14998 64
refl 15181
law 15228
subst 15227 591 15016 15126 15229
subst 15207 15208 15187 15226 15230
refl 15182
law 15232
subst 15206 15181 15187 15231 15233
subst 15186 15188 15134 15205 15234
refl 15183
law 15236
subst 15185 15182 15134 15235 15237
+ 1 14999
= 15000 15239
+ 14974 15182
refl 15241
law 15242
subst 15240 14974 9899 15065 15243
subst 15008 15183 15135 15238 15244
subst 15008 15135 15011 15180 15245
subst 15008 15011 15012 15132 15246
subst 15002 113 17 15007 15247
subst 14992 591 127 14997 15248
mp 14988 14989 15249
intro 15250
mp 14985 1495 15251
intro 15252
gen 15253
mp 116 1495 15254
intro 15255
dne 15256
mp 14979 1495 15257
intro 15258
gen 15259
mp 131 1495 15260
intro 15261
dne 15262
intro 15263
intro 15264
gen 15265
gen 15266
gen 15267
gen 15268
mp 158 14973 15269
intro 15270
+ 262 112
+ 15272 1
= 15273 133
imp 15274 89
all 15275
imp 15276 89
+ 628 127
+ 15278 1
= 15279 15272
imp 15280 89
all 15281
imp 15282 89
+ 15272 8
= 15284 133
spec 15281 8 1495
+ 15278 18
= 15287 2611
+ 8907 1
= 15287 15289
= 15287 1
+ 5 2059
+ 1 15292
+ 591 113
+ 8907 6590
= 1 15295
= 15295 1
+ 15016 2611
+ 15018 14938
= 15299 1
+ 1 2059
+ 5 15301
spec 32 2059 9392
+ 262 2611
+ 5 15304
+ 628 14938
+ 17 15306
= 15307 25
= 15306 1
+ 1 15272
+ 5 15278
= 15311 8
spec 9228 112 9229
refl 15310
law 15314
subst 15312 15272 2059 15313 15315
+ 628 8
+ 5 6520
= 15317 15318
+ 635 8
+ 5 6535
= 15320 15321
all 15322
spec 34 262 1495
spec 15323 1 15324
spec 15319 112 15325
subst 15309 15310 15301 15316 15326
refl 15305
law 15328
subst 15308 15304 15301 15327 15329
+ 15018 1
+ 17 6520
= 15331 15332
spec 9024 262 9025
spec 15333 2611 15334
subst 15300 15305 15302 15330 15335
subst 15300 15302 15293 15303 15336
+ 15016 113
+ 15018 6590
= 15339 15331
refl 15338
law 15341
subst 15340 113 2611 14579 15342
+ 1 6590
= 15295 15344
refl 15294
law 15346
subst 15345 591 15016 15126 15347
subst 15297 15338 15298 15343 15348
subst 15297 15298 15293 15337 15349
subst 15296 15294 15293 15350 15347
+ 2059 13
+ 127 628
+ 15353 5773
= 15354 1
+ 1 15016
+ 112 15356
+ 5 15018
+ 127 15358
= 15359 1
+ 112 15016
+ 1 15361
+ 127 15018
+ 5 15363
= 15364 8
+ 127 25
= 15366 14924
spec 9535 5 9536
spec 15367 262 15368
refl 15362
law 15370
subst 15365 15361 15292 15369 15371
spec 9545 15016 9546
subst 15360 15362 15293 15372 15373
+ 262 13
+ 112 15375
+ 628 5773
+ 127 15377
= 15378 128
= 15377 1
+ 1 591
+ 5 8907
= 15382 8
refl 15381
law 15384
subst 15383 591 15016 15126 15385
spec 15319 5 15325
subst 15380 15381 15356 15386 15387
refl 15376
law 15389
subst 15379 15375 15356 15388 15390
+ 15353 1
+ 127 6520
= 15392 15393
+ 591 1
= 15395 9532
all 15396
spec 23 112 1495
spec 15397 262 15398
spec 15394 13 15399
subst 15355 15376 15357 15391 15400
subst 15355 15357 15293 15374 15401
+ 2059 8
+ 15353 18
= 15404 15392
refl 15403
law 15406
subst 15405 8 13 9334 15407
+ 1 18
= 15287 15409
refl 15284
law 15411
subst 15410 15272 2059 15313 15412
subst 15291 15403 15352 15408 15413
subst 15291 15352 15293 15402 15414
subst 15291 15293 15294 15351 15415
subst 15290 113 17 15007 15416
subst 15288 591 127 14997 15417
mp 15285 15286 15418
intro 15419
mp 15283 1495 15420
intro 15421
gen 15422
mp 116 1495 15423
intro 15424
dne 15425
mp 15277 1495 15426
intro 15427
gen 15428
mp 131 1495 15429
intro 15430
dne 15431
intro 15432
intro 15433
gen 15434
gen 15435
gen 15436
gen 15437
mp 145 15271 15438
intro 15439
= 9543 17
spec 13592 8 1495
+ 262 18
= 15443 1
= 15443 13
= 1 6456
subst 15446 6590 112 1495 6597
subst 2615 112 6590 15447 2854
+ 1 14938
+ 6456 5
= 1 15450
= 15450 1
+ 6783 5
= 15453 1
+ 5 7882
spec 32 127 9392
+ 17 591
= 15457 25
spec 9299 1 9300
refl 9544
law 15460
subst 15458 128 7882 15459 15461
+ 6783 1
+ 17 6508
= 15463 15464
spec 9024 127 9025
spec 15465 1 15466
subst 15454 9544 15455 15462 15467
subst 15454 15455 15449 15456 15468
= 15450 13
spec 9299 5 9300
refl 9851
law 15472
subst 15470 6590 14938 15471 15473
subst 15452 14947 15449 15469 15474
subst 15451 9851 15449 15475 15473
+ 127 13
+ 262 5773
= 15478 1
+ 5 6456
= 15480 8
refl 15344
law 15482
subst 15481 6590 14938 15471 15483
all 15319
spec 34 127 1495
spec 15485 1 15486
spec 9534 5 15487
subst 15479 15344 15449 15484 15488
= 15443 6508
refl 9543
law 15491
subst 15490 8 13 9334 15492
subst 15444 15477 15449 15489 15493
subst 15444 15449 9851 15476 15494
subst 15445 6590 112 15448 15495
subst 15444 113 17 15007 15496
mp 15441 15442 15497
intro 15498
mp 13594 1495 15499
intro 15500
gen 15501
mp 116 1495 15502
intro 15503
dne 15504
mp 8587 1495 15505
intro 15506
gen 15507
mp 116 1495 15508
intro 15509
dne 15510
intro 15511
intro 15512
gen 15513
gen 15514
gen 15515
mp 126 15440 15516
intro 15517
= 11741 1
spec 106 0 1495
= 11743 1
subst 15521 5 1 1495 11747
mp 15519 15520 15522
intro 15523
intro 15524
gen 15525
gen 15526
mp 111 15518 15527
intro 15528
= 11768 193
spec 100 51 1495
= 1 6
subst 15532 193 233 11787 14734
subst 11772 233 193 15533 11770
mp 15530 15531 15534
intro 15535
gen 15536
mp 103 15529 15537
intro 15538
spec 95 1 1495
spec 3 1 1495
mp 3 15540 15541
intro 15542
gen 15543
mp 98 15539 15544
intro 15545
= 11773 1
spec 90 0 1495
mp 15547 15548 11777
intro 15549
gen 15550
mp 93 15546 15551
intro 15552
* 69 193
* 5 193
* 17 15555
= 15554 15556
imp 84 15557
all 15558
* 59 0
* 1 0
* 5 15561
= 15560 15562
ind 84
* 69 0
= 15565 1
* 5 0
* 17 0
= 15568 70
= 1 15567
mul0 1
law 15571
refl 15561
law 15573
subst 15570 15561 0 15572 15574
refl 15567
law 15576
subst 15569 0 15561 15575 15577
= 1 15568
mul0 5
law 15580
subst 15579 15567 0 15581 15577
subst 13302 15567 15562 15578 15582
mul0 59
law 15584
subst 15566 0 15562 15583 15585
mp 15563 15564 15586
* 480 6
= 15588 1
+ 82 69
* 480 5
+ 15591 480
= 15592 1
+ 83 69
+ 12462 480
= 15595 1
+ 59 5
* 17 15597
+ 69 17
* 112 15599
= 15600 424
* 17 6
= 1 15602
mulS 5 1
law 15604
refl 15555
law 15606
subst 15603 15555 15597 15605 15607
refl 15598
law 15609
subst 15601 15597 15555 15608 15610
= 1 15600
+ 69 1
* 112 15613
+ 12462 424
= 15614 15615
spec 9987 59 9988
spec 15616 5 15617
subst 15612 15598 15594 15618 15610
subst 15596 15598 15556 15611 15619
= 15592 11521
refl 15590
law 15622
subst 15621 82 83 1495 15623
subst 15593 15594 15556 15620 15624
mulS 69 1
law 15626
subst 15589 15590 15556 15625 15627
intro 15628
gen 15629
mp 15559 15587 15630
gen 15631
gen 15632
mp 87 15553 15633
intro 15634
* 2603 5
= 15636 1
* 1 18
* 5 2603
= 15639 1
+ 11124 64
+ 9759 9783
= 15642 1
+ 70 64
+ 148 9783
+ 148 1
= 15645 15646
spec 66 1 1495
spec 65 5 15648
refl 15644
law 15650
subst 15647 64 59 15649 15651
+ 1 9783
= 15642 15653
spec 65 17 15648
refl 15641
law 15656
subst 15654 11124 70 15655 15657
subst 15643 15644 77 15652 15658
* 5 113
+ 9759 59
= 15660 15661
spec 73 17 9171
spec 15662 5 15663
subst 15640 15641 77 15659 15664
* 2603 1
* 1 2603
= 15666 15667
spec 66 18 1495
spec 15668 1 15669
subst 15637 15638 77 15665 15670
gen 15671
gen 15672
gen 15673
mp 81 15635 15674
intro 15675
* 17 14758
* 17 193
+ 69 15678
= 15677 15679
imp 72 15680
all 15681
* 5 11773
+ 59 15567
= 15683 15684
ind 72
* 17 11741
= 15687 1
= 69 1
+ 59 0
+ 69 0
= 15691 15613
refl 15690
law 15693
subst 15692 0 15567 15582 15694
= 1 15691
add0 59
law 15697
subst 15696 15690 59 15698 15694
subst 15689 15690 15684 15695 15699
= 15687 70
refl 15683
law 15702
subst 15701 11773 1 11777 15703
subst 15688 59 15684 15700 15704
mp 15685 15686 15705
* 112 14772
= 15707 1
* 17 9
s 18
* 112 15710
= 15711 1
+ 68 17
* 112 18
+ 15714 112
= 15715 1
+ 71 17
+ 480 148
+ 15718 112
= 15719 1
+ 70 17
+ 69 15721
+ 148 112
+ 480 15723
+ 480 1
= 15724 15725
* 112 6
= 1 15727
mulS 17 1
law 15729
refl 15678
law 15731
subst 15728 15678 15721 15730 15732
refl 15722
law 15734
subst 15726 15721 15678 15733 15735
+ 15718 1
+ 480 15646
= 15737 15738
+ 9754 5
+ 15740 1
+ 9754 8
= 15741 15742
all 15743
spec 23 69 1495
spec 15744 70 15745
spec 15739 17 15746
subst 15720 15722 15679 15736 15747
= 15715 2611
refl 15713
law 15750
subst 15749 68 71 1495 15751
subst 15716 15717 15679 15748 15752
mulS 17 8
law 15754
subst 15712 15713 15679 15753 15755
= 15707 424
addS 5 1
law 15758
refl 15677
law 15760
subst 15757 14758 9 15759 15761
subst 15708 15709 15679 15756 15762
intro 15763
gen 15764
mp 15682 15706 15765
gen 15766
gen 15767
mp 75 15676 15768
intro 15769
= 15555 13802
imp 65 15771
all 15772
= 15561 48
ind 65
= 15567 1
* 0 5
= 1 15777
spec 49 1 1495
refl 48
law 15780
subst 15778 48 0 15779 15781
subst 15776 0 48 15782 15572
mp 15774 15775 15783
= 15602 1
= 15599 1
+ 64 5
* 6 17
= 1 15788
spec 62 1 1495
spec 61 5 15790
refl 13802
law 15792
subst 15789 13802 15787 15791 15793
= 15599 42
refl 15597
law 15796
subst 15795 59 64 1495 15797
subst 15786 15787 13802 15794 15798
subst 15785 15597 13802 15799 15605
intro 15800
gen 15801
mp 15773 15784 15802
gen 15803
mp 67 15770 15804
intro 15805
* 6 193
+ 15555 193
= 15807 15808
imp 61 15809
all 15810
+ 15561 0
= 13924 15812
ind 61
= 13928 1
+ 15567 0
= 1 15816
add0 15561
law 15818
refl 15812
law 15820
subst 15817 15812 15561 15819 15821
subst 13302 15561 15812 15822 15575
subst 15815 0 15812 15823 13932
mp 15813 15814 15824
* 168 6
= 15826 1
+ 11996 168
= 15828 1
+ 60 6
+ 69 5
+ 15831 168
= 15832 1
+ 60 5
s 15834
+ 15831 17
s 15836
= 15837 1
+ 15597 1
s 15839
+ 15599 5
s 15841
= 15842 1
+ 15597 193
+ 15599 6
= 15845 14760
refl 15844
law 15847
subst 15846 15597 15555 15608 15848
= 1 15845
addS 15597 1
law 15851
subst 15850 15844 15840 15852 15848
subst 15843 15844 15808 15849 15853
= 15837 193
+ 15831 1
+ 15613 5
= 15856 15857
+ 574 1
+ 15725 5
= 15859 15860
all 15861
spec 29 59 1495
spec 15862 1 15863
spec 15858 5 15864
refl 15835
law 15866
subst 15855 15834 15839 15865 15867
subst 15838 15840 15808 15854 15868
addS 60 5
law 15870
subst 15833 15835 15808 15869 15871
= 15828 14764
subst 15873 58 60 1495 14050
subst 15829 15830 15808 15872 15874
mulS 6 1
law 15876
subst 15827 14048 15808 15875 15877
intro 15878
gen 15879
mp 15811 15825 15880
gen 15881
mp 63 15806 15882
intro 15883
* 51 193
= 15885 193
imp 56 15886
all 15887
* 51 0
= 15889 0
ind 56
mul0 51
law 15892
mp 15890 15891 15893
* 51 6
= 15895 1
+ 55 51
+ 218 51
= 15898 1
+ 55 0
s 15900
+ 218 0
s 15902
= 15903 1
s 55
= 219 193
refl 15905
law 15907
subst 15906 55 1 1495 15908
= 15903 193
add0 55
law 15911
refl 15901
law 15913
subst 15910 15900 55 15912 15914
subst 15904 15905 193 15909 15915
addS 55 0
law 15917
subst 15899 15901 193 15916 15918
mulS 51 1
law 15920
subst 15896 15897 193 15919 15921
intro 15922
gen 15923
mp 15888 15894 15924
mp 57 15884 15925
intro 15926
= 9117 1
+ 15561 1
+ 15567 5
= 15930 1
= 15930 13
refl 15929
law 15933
subst 15932 15561 0 15572 15934
subst 15931 2 1 15541 15935
mulS 1 0
law 15937
subst 15928 15929 1 15936 15938
gen 15939
mp 54 15927 15940
intro 15941
* 0 193
= 15943 0
imp 49 15944
all 15945
* 0 0
= 15947 0
ind 49
mul0 0
law 15950
mp 15948 15949 15951
* 0 6
= 15953 1
+ 48 0
+ 15777 0
= 15956 1
add0 48
law 15958
subst 15957 48 0 1495 15959
mulS 0 1
law 15961
subst 15954 15955 0 15960 15962
intro 15963
gen 15964
mp 15946 15952 15965
mp 50 15942 15966
intro 15967
= 113 25
imp 15969 2385
= 128 8
= 127 5
imp 15971 15972
all 15973
spec 40 17 1495
spec 15974 5 15975
spec 15970 1 15976
= 135 1
= 14820 1
spec 14 5 11769
subst 15979 13 8 15980 1495
subst 15978 42 8 15981 14856
mp 36 15977 15982
intro 15983
gen 15984
gen 15985
gen 15986
mp 47 15968 15987
intro 15988
+ 17 193
= 15990 14758
imp 15991 37
imp 38 15992
all 15993
= 11741 11773
imp 15995 104
ind 38
subst 15521 11773 1 11777 1495
subst 2319 11741 1 15998 14777
intro 15999
mp 15996 15997 16000
= 14815 9
inj 25 8
law 16003
+ 112 6
= 16005 1
subst 16006 14758 9 15759 1495
= 1 16005
addS 17 1
law 16009
refl 15990
law 16011
subst 16008 15990 14815 16010 16012
subst 14818 15990 9 16007 16013
mp 16002 16004 16014
mp 36 1495 16015
intro 16016
intro 16017
gen 16018
mp 15994 16001 16019
gen 16020
gen 16021
mp 41 15989 16022
intro 16023
+ 112 18
= 16025 1
+ 2603 5
= 16027 1
+ 5773 1
+ 17 112
+ 16030 1
= 16031 9829
spec 9024 17 9025
spec 16032 1 16033
= 16027 13
spec 6786 5 6787
refl 19
law 16037
subst 16035 18 5773 16036 16038
subst 16028 16029 31 16034 16039
= 1 16027
+ 2603 1
= 16042 9828
spec 9853 5 9854
spec 16043 1 16044
subst 16041 19 20 16045 16038
subst 16026 19 31 16040 16046
gen 16047
gen 16048
gen 16049
mp 35 16024 16050
intro 16051
+ 17 13
+ 135 17
= 1 16054
spec 9853 1 9854
spec 9023 5 16056
refl 26
law 16058
subst 16055 26 16053 16057 16059
= 16025 113
refl 20
law 16062
subst 16061 8 13 9334 16063
subst 16026 16053 26 16060 16064
subst 16028 20 26 16065 16045
gen 16066
gen 16067
gen 16068
mp 30 16052 16069
intro 16070
+ 18 193
+ 17 14758
= 16072 16073
imp 21 16074
all 16075
+ 8 0
+ 5 11773
= 16077 16078
ind 21
+ 18 0
= 16081 1
= 18 25
= 1 11741
refl 11773
law 16085
subst 16084 11773 1 11777 16086
refl 8
law 16088
subst 16083 1 11773 16087 16089
add0 8
law 16091
subst 16082 8 16078 16090 16092
mp 16079 16080 16093
+ 2603 6
= 16095 1
s 19
s 16027
= 16098 1
s 20
s 16025
= 16101 1
+ 17 9
+ 112 15710
= 16104 113
= 1 14772
subst 16106 14758 9 15759 14788
refl 16103
law 16108
subst 16105 9 14758 16107 16109
= 1 16104
addS 17 8
law 16112
subst 16111 16103 16100 16113 16109
subst 16102 16103 16073 16110 16114
= 16098 193
refl 16097
law 16117
subst 16116 19 20 1495 16118
subst 16099 16100 16073 16115 16119
addS 18 1
law 16121
subst 16096 16097 16073 16120 16122
intro 16123
gen 16124
mp 16076 16094 16125
gen 16126
gen 16127
mp 24 16071 16128
intro 16129
= 14758 11711
imp 14 16131
all 16132
= 11773 2
ind 14
+ 0 5
= 1 16136
refl 2
law 16138
subst 16137 2 1 15541 16139
subst 15519 1 2 16140 11777
mp 16134 16135 16141
= 15710 1
s 13
= 1 11714
spec 11 1 1495
spec 10 5 16146
subst 16145 11711 16144 16147 11789
= 15710 193
refl 9
law 16150
subst 16149 8 13 1495 16151
subst 16143 16144 11711 16148 16152
subst 14773 9 11711 16153 15759
intro 16154
gen 16155
mp 16133 16142 16156
gen 16157
mp 16 16130 16158
intro 16159
+ 6 193
s 14758
= 16161 16162
imp 10 16163
all 16164
+ 193 0
= 16166 11774
ind 10
+ 6 0
= 16169 1
subst 14709 1 11773 16087 14734
add0 193
law 16172
subst 16170 193 11774 16171 16173
mp 16167 16168 16174
+ 168 6
= 16176 1
s 7
s 11717
= 16179 1
s 9
s 15710
= 16182 193
refl 16181
law 16184
subst 16183 9 14758 16107 16185
= 16179 193
refl 16178
law 16188
subst 16187 7 9 1495 16189
subst 16180 16181 16162 16186 16190
addS 6 1
law 16192
subst 16177 16178 16162 16191 16193
intro 16194
gen 16195
mp 16165 16175 16196
gen 16197
mp 12 16160 16198
intro 16199
+ 0 193
= 16201 193
imp 3 16202
all 16203
+ 0 0
= 16205 0
ind 3
add0 0
law 16208
mp 16206 16207 16209
+ 0 6
= 16211 1
s 2
s 16136
= 16214 193
refl 16213
law 16216
subst 16215 2 1 1495 16217
addS 0 1
law 16219
subst 16212 16213 193 16218 16220
intro 16221
gen 16222
mp 16204 16210 16223
mp 4 16200 16224"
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
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 5 result10 bodyOk)))))))))))
theorem exportedNegative :
    ((((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + 0)) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ n2)) + n5) = 0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ ((Nat.succ n2) * (n3 + n4))) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + ((Nat.succ n2) * (n3 + n4)))) → False)) → False) → False)) → False))))))) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + 0)) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ ((Nat.succ n2) * (n3 + n4))) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + ((Nat.succ n2) * (n3 + n4)))) → False)) → False) → False)) → False))))))) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n4) * (n5 + n6))) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + ((Nat.succ n4) * (n5 + n6)))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ n3)) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n3) * (n4 + n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) + ((Nat.succ n3) * (n4 + n5)))) → False)) → False) → False)) → False))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ 0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n3) * (n4 + n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) + ((Nat.succ n3) * (n4 + n5)))) → False)) → False) → False)) → False))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ ((Nat.succ n0) * (n1 + n2))) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + ((Nat.succ n0) * (n1 + n2)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n6) * (n7 + n8))) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + ((Nat.succ n6) * (n7 + n8)))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n6) * (n7 + n8))) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + ((Nat.succ n6) * (n7 + n8)))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ (Nat.succ n0))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n6) * (n7 + n8))) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + ((Nat.succ n6) * (n7 + n8)))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = ((Nat.succ n0) * (n1 + n2)))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) ∧ (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + 0)))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ n2)) + n5) = 0)) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ ((Nat.succ n2) * (n3 + n4))) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + ((Nat.succ n2) * (n3 + n4)))))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0)))))))))) ∧ ((∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) ∧ (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + 0)))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ n2)) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ ((Nat.succ n2) * (n3 + n4))) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n2))) * n1))) + ((Nat.succ n2) * (n3 + n4)))))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + 0))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n4) * (n5 + n6))) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + ((Nat.succ n4) * (n5 + n6)))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ n3)) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n3) * (n4 + n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) + ((Nat.succ n3) * (n4 + n5)))))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0))))))))) → (n0 = (Nat.succ 0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ 0))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n3) * (n4 + n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) + ((Nat.succ n3) * (n4 + n5)))))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0))))))))) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2))))))))) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2))))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ (Nat.succ n0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n5) * (n6 + n7))) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + ((Nat.succ n5) * (n6 + n7)))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ ((Nat.succ n0) * (n1 + n2))) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n4))) + ((Nat.succ n0) * (n1 + n2)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n6) * (n7 + n8))) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + ((Nat.succ n6) * (n7 + n8)))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ n0))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n6) * (n7 + n8))) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + ((Nat.succ n6) * (n7 + n8)))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ (Nat.succ n0)))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n6) * (n7 + n8))) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + ((Nat.succ n6) * (n7 + n8)))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n0))) * n5))) + n3))))))))) → (n3 = ((Nat.succ n0) * (n1 + n2))))))))))))))))) :=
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
