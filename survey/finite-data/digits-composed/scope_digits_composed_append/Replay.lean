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
* 83 33
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 40 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
v n5
* 83 100
s 101
= 84 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 82
= 26 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
* 5 33
s 116
= 25 117
imp 118 10
all 119
imp 120 10
* 2 117
+ 122 14
= 40 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 121 128
imp 129 10
* 5 100
s 131
= 32 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 6
= 26 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
= 3 33
imp 146 10
all 147
imp 148 10
v n10
* 1 150
s 151
= 25 152
imp 153 10
all 154
imp 155 10
v n11
* 2 152
+ 158 14
= 157 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 156 164
imp 165 10
* 1 40
s 167
= 32 168
imp 169 10
all 170
imp 171 10
v n9
* 2 168
+ 174 6
= 173 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 172 180
imp 181 10
= 33 82
= 14 82
imp 183 184
= 84 40
imp 186 10
all 187
imp 188 10
= 32 173
imp 190 10
all 191
imp 192 10
* 40 0
+ 194 2
= 195 6
imp 196 10
imp 193 197
imp 198 10
imp 199 10
all 200
imp 201 10
imp 189 202
imp 203 10
imp 185 204
imp 205 10
= 6 2
imp 183 207
= 25 40
imp 209 10
all 210
imp 211 10
* 40 2
+ 213 14
= 214 6
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
imp 189 221
imp 222 10
imp 208 223
imp 224 10
* 40 4
+ 14 226
s 227
+ 228 2
s 100
s 230
v n12
* 231 232
s 233
= 229 234
imp 235 10
all 236
imp 237 10
v n13
* 2 234
+ 240 227
= 239 241
imp 242 10
all 243
imp 244 10
imp 245 10
imp 238 246
imp 247 10
* 231 150
s 249
= 32 250
imp 251 10
all 252
imp 253 10
* 2 250
+ 255 6
= 157 256
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
imp 263 10
imp 248 264
imp 265 10
imp 266 10
imp 225 267
imp 268 10
imp 269 10
imp 206 270
imp 271 10
imp 272 10
all 273
imp 274 10
imp 275 10
all 276
imp 277 10
imp 182 278
imp 166 279
imp 149 280
all 281
all 282
all 283
imp 284 207
imp 145 285
imp 130 286
imp 115 287
imp 99 288
all 289
all 290
all 291
all 292
all 293
all 294
all 295
all 296
* 83 0
s 298
= 84 299
imp 300 10
all 301
imp 302 10
* 2 299
+ 304 82
= 4 305
imp 306 10
all 307
imp 308 10
imp 309 10
imp 303 310
imp 311 10
= 25 4
imp 313 10
all 314
imp 315 10
* 24 100
s 317
= 32 318
imp 319 10
all 320
imp 321 10
* 2 318
+ 323 6
= 26 324
imp 325 10
all 326
imp 327 10
imp 328 10
imp 322 329
imp 330 10
* 83 6
+ 83 332
s 333
+ 334 2
s 24
* 336 100
s 337
= 335 338
imp 339 10
all 340
imp 341 10
* 2 338
+ 343 333
= 26 344
imp 345 10
all 346
imp 347 10
imp 348 10
imp 342 349
imp 350 10
imp 331 351
imp 316 352
all 353
all 354
= 2 6
imp 355 356
imp 64 357
imp 312 358
all 359
all 360
all 361
all 362
* 82 82
+ 2 364
= 365 2
all 366
+ 5 2
* 83 157
s 369
= 368 370
imp 371 10
all 372
imp 373 10
* 2 370
+ 375 4
= 232 376
imp 377 10
all 378
imp 379 10
imp 380 10
imp 374 381
imp 382 10
* 83 173
s 384
= 84 385
imp 386 10
all 387
imp 388 10
* 2 385
+ 390 82
= 150 391
imp 392 10
all 393
imp 394 10
imp 395 10
imp 389 396
imp 397 10
s 83
+ 399 2
= 400 86
imp 401 10
all 402
imp 403 10
+ 91 83
= 40 405
imp 406 10
all 407
imp 408 10
imp 409 10
imp 404 410
imp 411 10
s 26
* 413 157
s 414
= 3 415
imp 416 10
all 417
imp 418 10
* 2 415
+ 420 0
= 232 421
imp 422 10
all 423
imp 424 10
imp 425 10
imp 419 426
imp 427 10
* 413 173
s 429
= 25 430
imp 431 10
all 432
imp 433 10
* 2 430
+ 435 14
= 150 436
imp 437 10
all 438
imp 439 10
imp 440 10
imp 434 441
imp 442 10
* 413 33
s 444
= 32 445
imp 446 10
all 447
imp 448 10
* 2 445
+ 450 6
= 40 451
imp 452 10
all 453
imp 454 10
imp 455 10
imp 449 456
imp 457 10
= 368 150
imp 459 10
all 460
imp 461 10
v n15
* 5 463
s 464
= 3 465
imp 466 10
all 467
imp 468 10
v n16
* 2 465
+ 471 0
= 470 472
imp 473 10
all 474
imp 475 10
imp 476 10
imp 469 477
imp 478 10
* 5 239
s 480
= 25 481
imp 482 10
all 483
imp 484 10
v n14
* 2 481
+ 487 14
= 486 488
imp 489 10
all 490
imp 491 10
imp 492 10
imp 485 493
imp 494 10
* 5 157
s 496
= 32 497
imp 498 10
all 499
imp 500 10
* 2 497
+ 502 6
= 232 503
imp 504 10
all 505
imp 506 10
imp 507 10
imp 501 508
imp 509 10
* 150 4
+ 6 511
s 512
+ 513 2
* 231 470
s 515
= 514 516
imp 517 10
all 518
imp 519 10
v n17
* 2 516
+ 522 512
= 521 523
imp 524 10
all 525
imp 526 10
imp 527 10
imp 520 528
imp 529 10
* 150 0
+ 6 531
s 532
+ 533 2
* 231 486
s 535
= 534 536
imp 537 10
all 538
imp 539 10
* 2 536
+ 541 532
= 463 542
imp 543 10
all 544
imp 545 10
imp 546 10
imp 540 547
imp 548 10
* 14 150
s 550
+ 551 2
= 552 234
imp 553 10
all 554
imp 555 10
+ 240 550
= 239 557
imp 558 10
all 559
imp 560 10
imp 561 10
imp 556 562
imp 563 10
imp 564 10
imp 549 565
imp 566 10
imp 567 10
imp 530 568
imp 569 10
imp 570 10
all 571
imp 572 10
imp 510 573
imp 495 574
imp 479 575
imp 462 576
all 577
all 578
all 579
all 580
* 2 0
+ 6 582
= 14 583
imp 581 584
imp 458 585
imp 443 586
imp 428 587
imp 412 588
imp 398 589
imp 383 590
all 591
all 592
all 593
all 594
all 595
all 596
all 597
all 598
all 599
all 600
all 601
all 602
imp 603 10
imp 367 604
imp 605 10
imp 606 10
imp 363 607
imp 608 10
imp 609 10
imp 297 610
imp 611 10
imp 612 10
imp 81 613
imp 614 10"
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
= 665 364
imp 717 89
all 718
imp 719 89
* 127 112
+ 721 17
= 722 364
imp 723 89
imp 720 724
imp 725 89
= 7 364
imp 727 89
all 728
imp 729 89
* 127 5
+ 731 1
= 732 364
imp 733 89
imp 730 734
imp 735 89
= 112 5
= 17 1
imp 738 89
imp 737 739
imp 740 89
imp 736 741
imp 726 742
all 743
all 744
all 745
all 746
all 747
all 748
= 17 0
= 5 0
imp 750 751
= 7 127
imp 753 89
all 754
imp 755 89
+ 348 1
= 757 127
imp 758 89
imp 756 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 493 764
imp 765 89
imp 752 766
imp 767 89
= 1 112
imp 750 769
+ 238 5
= 771 127
imp 772 89
all 773
imp 774 89
imp 775 89
imp 423 776
imp 777 89
imp 493 778
imp 779 89
imp 770 780
imp 781 89
+ 69 1
= 783 112
imp 784 89
imp 423 785
imp 786 89
imp 782 787
imp 768 788
imp 493 789
all 790
all 791
all 792
all 793
imp 782 784
imp 768 795
all 796
all 797
all 798
all 799
* 51 519
s 801
= 216 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 0
= 690 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
* 51 364
s 816
= 216 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 0
= 512 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
* 561 519
s 831
= 169 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 17
= 690 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
* 561 364
s 846
= 7 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 5
= 512 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 665 519
imp 861 89
all 862
imp 863 89
v n10
* 283 865
s 866
= 169 867
imp 868 89
all 869
imp 870 89
v n11
* 1 867
+ 873 17
= 872 874
imp 875 89
all 876
imp 877 89
imp 878 89
imp 871 879
imp 880 89
* 283 690
s 882
= 7 883
imp 884 89
all 885
imp 886 89
v n9
* 1 883
+ 889 5
= 888 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 887 895
imp 896 89
= 519 0
imp 898 750
= 216 690
imp 900 89
all 901
imp 902 89
= 7 888
imp 904 89
all 905
imp 906 89
* 690 112
+ 908 1
= 909 5
imp 910 89
imp 907 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 903 916
imp 917 89
imp 899 918
imp 919 89
imp 898 104
= 169 690
imp 922 89
all 923
imp 924 89
* 690 1
+ 926 17
= 927 5
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 903 934
imp 935 89
imp 921 936
imp 937 89
* 690 127
+ 17 939
s 940
+ 941 1
s 563
v n12
* 943 944
s 945
= 942 946
imp 947 89
all 948
imp 949 89
v n13
* 1 946
+ 952 940
= 951 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 950 958
imp 959 89
* 943 865
s 961
= 7 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 5
= 872 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 960 976
imp 977 89
imp 978 89
imp 938 979
imp 980 89
imp 981 89
imp 920 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 897 990
imp 881 991
imp 864 992
all 993
all 994
all 995
imp 996 104
imp 860 997
imp 845 998
imp 830 999
imp 815 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
* 51 112
s 1010
= 216 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 0
= 127 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
= 169 127
imp 1025 89
all 1026
imp 1027 89
= 7 381
imp 1029 89
all 1030
imp 1031 89
* 1 381
+ 1033 5
= 512 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 51 5
+ 51 1042
s 1043
+ 1044 1
s 168
* 1046 364
s 1047
= 1045 1048
imp 1049 89
all 1050
imp 1051 89
* 1 1048
+ 1053 1043
= 512 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1052 1059
imp 1060 89
imp 1041 1061
imp 1028 1062
all 1063
all 1064
= 1 5
imp 1065 1066
imp 325 1067
imp 1024 1068
all 1069
all 1070
all 1071
all 1072
* 0 0
+ 1 1074
= 1075 1
all 1076
* 51 872
s 1078
= 562 1079
imp 1080 89
all 1081
imp 1082 89
* 1 1079
+ 1084 127
= 944 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1083 1090
imp 1091 89
* 51 888
s 1093
= 216 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 0
= 865 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
s 51
+ 1108 1
= 1109 802
imp 1110 89
all 1111
imp 1112 89
+ 807 51
= 690 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1113 1119
imp 1120 89
s 512
* 1122 872
s 1123
= 665 1124
imp 1125 89
all 1126
imp 1127 89
* 1 1124
+ 1129 112
= 944 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1128 1135
imp 1136 89
* 1122 888
s 1138
= 169 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 17
= 865 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
* 1122 519
s 1153
= 7 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 5
= 690 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
= 562 865
imp 1168 89
all 1169
imp 1170 89
v n15
* 561 1172
s 1173
= 665 1174
imp 1175 89
all 1176
imp 1177 89
v n16
* 1 1174
+ 1180 112
= 1179 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1178 1186
imp 1187 89
* 561 951
s 1189
= 169 1190
imp 1191 89
all 1192
imp 1193 89
v n14
* 1 1190
+ 1196 17
= 1195 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1194 1202
imp 1203 89
* 561 872
s 1205
= 7 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 5
= 944 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
* 865 127
+ 5 1220
s 1221
+ 1222 1
* 943 1179
s 1224
= 1223 1225
imp 1226 89
all 1227
imp 1228 89
v n17
* 1 1225
+ 1231 1221
= 1230 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1229 1237
imp 1238 89
* 865 112
+ 5 1240
s 1241
+ 1242 1
* 943 1195
s 1244
= 1243 1245
imp 1246 89
all 1247
imp 1248 89
* 1 1245
+ 1250 1241
= 1172 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1249 1256
imp 1257 89
* 17 865
s 1259
+ 1260 1
= 1261 946
imp 1262 89
all 1263
imp 1264 89
+ 952 1259
= 951 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1265 1271
imp 1272 89
imp 1273 89
imp 1258 1274
imp 1275 89
imp 1276 89
imp 1239 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1219 1282
imp 1204 1283
imp 1188 1284
imp 1171 1285
all 1286
all 1287
all 1288
all 1289
* 1 112
+ 5 1291
= 17 1292
imp 1290 1293
imp 1167 1294
imp 1152 1295
imp 1137 1296
imp 1121 1297
imp 1107 1298
imp 1092 1299
all 1300
all 1301
all 1302
all 1303
all 1304
all 1305
all 1306
all 1307
all 1308
all 1309
all 1310
all 1311
imp 1312 89
imp 1077 1313
imp 1314 89
imp 1315 89
imp 1073 1316
imp 1317 89
imp 1318 89
imp 1009 1319
imp 1320 89
hyp
mp 716 1322 1322
mp 1009 1322 1322
mp 1073 1322 1322
mp 1077 1322 1322
mp 1312 1326 1322
intro 1327
mp 1315 1325 1328
intro 1329
mp 1318 1324 1330
intro 1331
mp 1321 1323 1332
intro 1333
intro 1334
= 8 519
imp 1336 89
all 1337
imp 1338 89
* 1 519
+ 5 1340
= 17 1341
imp 1219 1342
imp 1204 1343
imp 1188 1344
all 1345
all 1346
all 1347
imp 1339 1348
all 1349
s 519
* 1351 944
s 1352
= 562 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 127
= 951 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
* 1351 865
s 1367
= 665 1368
imp 1369 89
all 1370
imp 1371 89
* 1 1368
+ 1373 112
= 872 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1372 1379
imp 1380 89
* 1351 690
s 1382
= 7 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 5
= 888 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
* 1 127
+ 17 1397
= 112 1398
imp 1396 1399
imp 1381 1400
imp 1366 1401
+ 563 1
s 690
* 1404 951
s 1405
= 1403 1406
imp 1407 89
all 1408
imp 1409 89
* 1 1406
+ 1411 364
= 1195 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1410 1417
imp 1418 89
* 1404 872
s 1420
= 169 1421
imp 1422 89
all 1423
imp 1424 89
* 1 1421
+ 1426 17
= 944 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1425 1432
imp 1433 89
* 1404 888
s 1435
= 7 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 5
= 865 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
* 1 364
+ 5 1450
= 127 1451
imp 1449 1452
imp 1434 1453
imp 1419 1454
all 1455
s 888
* 1457 1195
s 1458
= 665 1459
imp 1460 89
all 1461
imp 1462 89
* 1 1459
+ 1464 112
= 1172 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1463 1470
imp 1471 89
* 1457 944
s 1473
= 169 1474
imp 1475 89
all 1476
imp 1477 89
* 1 1474
+ 1479 17
= 951 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1478 1485
imp 1486 89
* 1457 865
s 1488
= 7 1489
imp 1490 89
all 1491
imp 1492 89
* 1 1489
+ 1494 5
= 872 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1493 1500
imp 1501 89
* 1 512
+ 5 1503
= 17 1504
imp 1502 1505
imp 1487 1506
imp 1472 1507
all 1508
all 1509
+ 512 1
= 1511 512
imp 1512 89
all 1513
imp 1514 89
spec 1349 364 1322
spec 92 364 1322
mp 1515 1516 1517
spec 1510 17 1518
spec 1456 5 1519
spec 1402 1 1520
mp 1137 1521 1322
mp 1152 1522 1322
mp 1167 1523 1322
intro 1524
= 7 519
imp 1526 89
all 1527
imp 1528 89
s 561
* 1530 1172
s 1531
= 665 1532
imp 1533 89
all 1534
imp 1535 89
* 1 1532
+ 1537 112
= 1179 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
* 1530 951
s 1546
= 169 1547
imp 1548 89
all 1549
imp 1550 89
* 1 1547
+ 1552 17
= 1195 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
* 1530 872
s 1561
= 7 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 5
= 944 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 1342
imp 1560 1576
imp 1545 1577
all 1578
all 1579
all 1580
imp 1529 1581
imp 1349 1582
all 1583
= 2 512
imp 1585 89
all 1586
imp 1587 89
* 51 1195
s 1589
= 665 1590
imp 1591 89
all 1592
imp 1593 89
* 1 1590
+ 1595 112
= 1172 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1594 1601
imp 1602 89
* 51 944
s 1604
= 169 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 17
= 951 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
* 51 865
s 1619
= 7 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 5
= 872 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
imp 1633 1505
imp 1618 1634
imp 1603 1635
all 1636
all 1637
all 1638
imp 1588 1639
ind 1349
+ 17 1340
= 112 1642
= 1109 1620
imp 1644 89
all 1645
imp 1646 89
+ 1625 51
= 872 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1654 89
= 1109 1079
imp 1656 89
all 1657
imp 1658 89
+ 1084 51
= 944 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1659 1665
imp 1666 89
= 7 1079
imp 1668 89
all 1669
imp 1670 89
+ 1084 5
= 944 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
= 51 1
imp 1679 1680
imp 1667 1681
= 7 1605
imp 1683 89
all 1684
imp 1685 89
+ 1610 5
= 951 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 1694 104
imp 1618 1695
all 1696
* 283 951
s 1698
= 169 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 17
= 1195 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
= 7 1699
imp 1713 89
all 1714
imp 1715 89
+ 1704 5
= 1195 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 104
imp 1712 1725
all 1726
all 1727
= 1172 462
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 460 1733
imp 1734 89
= 1172 617
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 616 1740
imp 1741 89
imp 1742 104
imp 1735 1743
all 1744
all 1745
all 1746
spec 630 865 1322
spec 1747 888 1748
spec 1728 0 1749
spec 1697 51 1750
spec 1682 1 1751
mp 1655 1752 1322
mp 1633 1753 1322
+ 1 801
= 112 1755
= 216 1605
imp 1757 89
all 1758
imp 1759 89
+ 1610 0
= 951 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1760 1766
imp 1767 89
* 51 951
s 1769
= 216 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 0
= 1195 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
= 7 1770
imp 1784 89
all 1785
imp 1786 89
+ 1775 5
= 1195 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1787 1793
imp 1794 89
= 0 1
imp 1795 1796
imp 1783 1797
= 169 1590
imp 1799 89
all 1800
imp 1801 89
+ 1595 17
= 1172 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1802 1808
imp 1809 89
= 7 1590
imp 1811 89
all 1812
imp 1813 89
+ 1595 5
= 1172 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
imp 1822 104
imp 1810 1823
all 1824
* 283 1172
s 1826
= 169 1827
imp 1828 89
all 1829
imp 1830 89
* 1 1827
+ 1832 17
= 1179 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 1831 1838
imp 1839 89
= 7 1827
imp 1841 89
all 1842
imp 1843 89
+ 1832 5
= 1179 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1844 1850
imp 1851 89
imp 1852 104
imp 1840 1853
all 1854
all 1855
= 1230 462
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 460 1861
imp 1862 89
= 1230 617
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 616 1868
imp 1869 89
imp 1870 104
imp 1863 1871
all 1872
all 1873
all 1874
spec 630 944 1322
spec 1875 872 1876
spec 1856 0 1877
spec 1825 0 1878
spec 1798 5 1879
mp 1768 1880 1322
mp 1618 1881 1322
+ 0 801
= 1 1883
+ 1351 1
= 1885 1590
imp 1886 89
all 1887
imp 1888 89
+ 1595 519
= 1172 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1889 1895
imp 1896 89
+ 1404 1
* 51 1172
s 1899
= 1898 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 690
= 1179 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
= 7 1900
imp 1914 89
all 1915
imp 1916 89
+ 1905 5
= 1179 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1917 1923
imp 1924 89
= 519 1
imp 1925 1926
imp 1913 1927
* 51 1179
s 1929
= 169 1930
imp 1931 89
all 1932
imp 1933 89
* 1 1930
+ 1935 17
= 1230 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1934 1941
imp 1942 89
= 7 1930
imp 1944 89
all 1945
imp 1946 89
+ 1935 5
= 1230 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1947 1953
imp 1954 89
imp 1955 104
imp 1943 1956
all 1957
* 283 1230
s 1959
= 169 1960
imp 1961 89
all 1962
imp 1963 89
v n18
* 1 1960
+ 1966 17
= 1965 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1964 1972
imp 1973 89
= 7 1960
imp 1975 89
all 1976
imp 1977 89
+ 1966 5
= 1965 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1978 1984
imp 1985 89
imp 1986 104
imp 1974 1987
all 1988
all 1989
v n19
= 1991 462
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 460 1996
imp 1997 89
= 1991 617
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 616 2003
imp 2004 89
imp 2005 104
imp 1998 2006
all 2007
all 2008
all 2009
spec 630 1195 1322
spec 2010 951 2011
spec 1990 0 2012
spec 1958 512 2013
spec 1928 17 2014
mp 1897 2015 1322
mp 1603 2016 1322
* 51 512
+ 0 2018
= 1883 1
+ 0 512
spec 3 512 1322
= 1883 2
spec 56 512 1322
refl 2019
law 2025
subst 2023 2018 512 2024 2026
subst 2020 2021 512 2022 2027
subst 1884 2019 512 2028 2026
subst 1884 512 17 2017 2029
subst 1756 0 5 1882 2030
subst 1643 51 1 1754 2031
intro 2032
intro 2033
intro 2034
gen 2035
gen 2036
gen 2037
intro 2038
mp 1640 1641 2039
* 563 1179
s 2041
= 7 2042
imp 2043 89
all 2044
imp 2045 89
* 1 2042
+ 2047 5
= 1230 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2046 2053
imp 2054 89
imp 2055 89
all 2056
* 168 1230
s 2058
= 7 2059
imp 2060 89
all 2061
imp 2062 89
* 1 2059
+ 2064 5
= 1965 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2063 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 1991 318
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 307 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
all 2085
spec 335 1172 1322
spec 2086 1195 2087
spec 2075 112 2088
* 5 690
+ 17 2090
= 112 2091
* 1122 1172
s 2093
= 7 2094
imp 2095 89
all 2096
imp 2097 89
* 1 2094
+ 2099 5
= 1179 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2098 2105
imp 2106 89
imp 2107 89
all 2108
* 168 1179
s 2110
= 7 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 5
= 1230 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
= 1965 318
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 307 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
all 2137
spec 335 1195 1322
spec 2138 951 2139
spec 2127 127 2140
* 17 888
+ 112 2142
= 127 2143
* 1351 1195
s 2145
= 7 2146
imp 2147 89
all 2148
imp 2149 89
* 1 2146
+ 2151 5
= 1172 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2150 2157
imp 2158 89
imp 2159 89
all 2160
* 168 1172
s 2162
= 7 2163
imp 2164 89
all 2165
imp 2166 89
* 1 2163
+ 2168 5
= 1179 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
= 1230 318
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 307 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
all 2189
spec 335 951 1322
spec 2190 944 2191
spec 2179 364 2192
* 112 865
+ 127 2194
= 364 2195
* 951 127
+ 5 2197
s 2198
+ 2199 1
s 1404
* 2201 1991
s 2202
= 2200 2203
imp 2204 89
all 2205
imp 2206 89
v n20
* 1 2203
+ 2209 2198
= 2208 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2207 2215
imp 2216 89
* 951 112
+ 5 2218
s 2219
+ 2220 1
* 2201 1230
s 2222
= 2221 2223
imp 2224 89
all 2225
imp 2226 89
* 1 2223
+ 2228 2219
= 1965 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2227 2234
imp 2235 89
* 17 951
s 2237
+ 2238 1
* 2201 1172
s 2240
= 2239 2241
imp 2242 89
all 2243
imp 2244 89
* 1 2241
+ 2246 2237
= 1179 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2245 2252
imp 2253 89
imp 2254 89
imp 2236 2255
imp 2256 89
imp 2257 89
imp 2217 2258
imp 2259 89
imp 2260 89
all 2261
* 1351 1179
s 2263
= 169 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 17
= 1230 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
* 1351 1965
s 2278
= 665 2279
imp 2280 89
all 2281
imp 2282 89
* 1 2279
+ 2284 112
= 1991 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2283 2290
imp 2291 89
= 1885 951
imp 2293 89
all 2294
imp 2295 89
= 1898 1195
imp 2297 89
all 2298
imp 2299 89
* 1404 1991
s 2301
= 562 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 127
= 2208 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
* 1404 1230
s 2316
= 665 2317
imp 2318 89
all 2319
imp 2320 89
* 1 2317
+ 2322 112
= 1965 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2321 2328
imp 2329 89
* 1404 1172
s 2331
= 7 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 5
= 1179 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
* 1195 364
+ 5 2346
s 2347
+ 2348 1
s 1457
* 2350 2208
s 2351
= 2349 2352
imp 2353 89
all 2354
imp 2355 89
v n21
* 1 2352
+ 2358 2347
= 2357 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2356 2364
imp 2365 89
* 1195 127
+ 5 2367
s 2368
+ 2369 1
* 2350 1965
s 2371
= 2370 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 2368
= 1991 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
* 17 1195
s 2386
+ 2387 1
* 2350 1179
s 2389
= 2388 2390
imp 2391 89
all 2392
imp 2393 89
* 1 2390
+ 2395 2386
= 1230 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2394 2401
imp 2402 89
imp 2403 89
imp 2385 2404
imp 2405 89
imp 2406 89
imp 2366 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2345 2412
imp 2330 2413
imp 2315 2414
imp 2300 2415
+ 1457 1
= 2417 1172
imp 2418 89
all 2419
imp 2420 89
* 1457 2208
s 2422
= 1403 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 364
= 2357 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
* 1457 1965
s 2437
= 169 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 17
= 1991 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
* 1457 1179
s 2452
= 7 2453
imp 2454 89
all 2455
imp 2456 89
* 1 2453
+ 2458 5
= 1230 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2457 2464
imp 2465 89
* 1172 512
+ 5 2467
s 2468
+ 2469 1
s 865
s 2471
* 2472 2357
s 2473
= 2470 2474
imp 2475 89
all 2476
imp 2477 89
v n22
* 1 2474
+ 2480 2468
= 2479 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2478 2486
imp 2487 89
* 1172 112
+ 5 2489
s 2490
+ 2491 1
* 2472 1991
s 2493
= 2492 2494
imp 2495 89
all 2496
imp 2497 89
* 1 2494
+ 2499 2490
= 2208 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
* 17 1172
s 2508
+ 2509 1
* 2472 1230
s 2511
= 2510 2512
imp 2513 89
all 2514
imp 2515 89
* 1 2512
+ 2517 2508
= 1965 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2516 2523
imp 2524 89
imp 2525 89
imp 2507 2526
imp 2527 89
imp 2528 89
imp 2488 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2466 2534
imp 2451 2535
imp 2436 2536
imp 2421 2537
all 2538
+ 2471 1
= 2540 1179
imp 2541 89
all 2542
imp 2543 89
* 2471 2357
s 2545
= 665 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 112
= 2479 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
* 2471 1991
s 2560
= 169 2561
imp 2562 89
all 2563
imp 2564 89
* 1 2561
+ 2566 17
= 2208 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2565 2572
imp 2573 89
* 2471 1230
s 2575
= 7 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 5
= 1965 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
* 1179 127
+ 5 2590
s 2591
+ 2592 1
s 872
s 2594
* 2595 2479
s 2596
= 2593 2597
imp 2598 89
all 2599
imp 2600 89
v n23
* 1 2597
+ 2603 2591
= 2602 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2601 2609
imp 2610 89
* 1179 112
+ 5 2612
s 2613
+ 2614 1
* 2595 2208
s 2616
= 2615 2617
imp 2618 89
all 2619
imp 2620 89
* 1 2617
+ 2622 2613
= 2357 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2621 2628
imp 2629 89
* 17 1179
s 2631
+ 2632 1
* 2595 1965
s 2634
= 2633 2635
imp 2636 89
all 2637
imp 2638 89
* 1 2635
+ 2640 2631
= 1991 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2639 2646
imp 2647 89
imp 2648 89
imp 2630 2649
imp 2650 89
imp 2651 89
imp 2611 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2589 2657
imp 2574 2658
imp 2559 2659
imp 2544 2660
all 2661
all 2662
= 562 1230
imp 2664 89
all 2665
imp 2666 89
* 561 2479
s 2668
= 665 2669
imp 2670 89
all 2671
imp 2672 89
* 1 2669
+ 2674 112
= 2602 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2673 2680
imp 2681 89
* 561 2208
s 2683
= 169 2684
imp 2685 89
all 2686
imp 2687 89
* 1 2684
+ 2689 17
= 2357 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2688 2695
imp 2696 89
* 561 1965
s 2698
= 7 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 5
= 1991 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
* 1230 127
+ 5 2713
s 2714
+ 2715 1
* 943 2602
s 2717
= 2716 2718
imp 2719 89
all 2720
imp 2721 89
v n24
* 1 2718
+ 2724 2714
= 2723 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2722 2730
imp 2731 89
* 1230 112
+ 5 2733
s 2734
+ 2735 1
* 943 2357
s 2737
= 2736 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 2734
= 2479 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
* 17 1230
s 2752
+ 2753 1
* 943 1991
s 2755
= 2754 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 2752
= 2208 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
imp 2769 89
imp 2751 2770
imp 2771 89
imp 2772 89
imp 2732 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2712 2778
imp 2697 2779
imp 2682 2780
imp 2667 2781
all 2782
all 2783
all 2784
spec 2785 512 1322
spec 2663 17 2786
spec 2539 5 2787
spec 2416 1 2788
mp 2296 2789 1322
mp 2292 2790 1322
mp 2277 2791 1322
mp 2159 2792 1322
* 127 872
+ 364 2794
= 512 2795
* 1 944
+ 512 2797
= 519 2798
* 5 944
= 1403 2241
imp 2801 89
all 2802
imp 2803 89
+ 2246 364
= 1179 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2804 2810
imp 2811 89
* 112 1195
s 2813
+ 2814 1
= 2815 2390
imp 2816 89
all 2817
imp 2818 89
+ 2395 2813
= 1230 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2819 2825
imp 2826 89
= 7 2390
imp 2828 89
all 2829
imp 2830 89
+ 2395 5
= 1230 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 2831 2837
imp 2838 89
= 2237 1
imp 2839 2840
imp 2827 2841
= 169 2512
imp 2843 89
all 2844
imp 2845 89
+ 2517 17
= 1965 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2846 2852
imp 2853 89
= 7 2512
imp 2855 89
all 2856
imp 2857 89
+ 2517 5
= 1965 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 104
imp 2854 2867
all 2868
* 283 1965
s 2870
= 169 2871
imp 2872 89
all 2873
imp 2874 89
* 1 2871
+ 2876 17
= 1991 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
= 7 2871
imp 2885 89
all 2886
imp 2887 89
+ 2876 5
= 1991 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2888 2894
imp 2895 89
imp 2896 104
imp 2884 2897
all 2898
all 2899
= 2208 462
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 460 2905
imp 2906 89
= 2208 617
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 616 2912
imp 2913 89
imp 2914 104
imp 2907 2915
all 2916
all 2917
all 2918
spec 630 1172 1322
spec 2919 1195 2920
spec 2900 1351 2921
spec 2869 2800 2922
spec 2842 127 2923
mp 2254 2924 1322
mp 2812 2925 1322
* 2237 944
+ 1 2927
= 519 2928
* 944 17
+ 1 2930
+ 1122 1
= 2932 2223
imp 2933 89
all 2934
imp 2935 89
+ 2228 512
= 1965 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
+ 17 2367
s 2945
+ 2946 1
= 2947 2372
imp 2948 89
all 2949
imp 2950 89
+ 2377 2945
= 1991 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2951 2957
imp 2958 89
= 7 2372
imp 2960 89
all 2961
imp 2962 89
+ 2377 5
= 1991 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
= 2219 1
imp 2971 2972
imp 2959 2973
= 169 2494
imp 2975 89
all 2976
imp 2977 89
+ 2499 17
= 2208 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2978 2984
imp 2985 89
= 7 2494
imp 2987 89
all 2988
imp 2989 89
+ 2499 5
= 2208 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2990 2996
imp 2997 89
imp 2998 104
imp 2986 2999
all 3000
* 283 2208
s 3002
= 169 3003
imp 3004 89
all 3005
imp 3006 89
* 1 3003
+ 3008 17
= 2357 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3007 3014
imp 3015 89
= 7 3003
imp 3017 89
all 3018
imp 3019 89
+ 3008 5
= 2357 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 3028 104
imp 3016 3029
all 3030
all 3031
= 2479 462
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 460 3037
imp 3038 89
= 2479 617
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 616 3044
imp 3045 89
imp 3046 104
imp 3039 3047
all 3048
all 3049
all 3050
spec 630 1230 1322
spec 3051 1179 3052
spec 3032 1351 3053
spec 3001 2931 3054
spec 2974 364 3055
mp 2236 3056 1322
mp 2944 3057 1322
+ 2219 2927
= 1 3059
* 944 112
+ 1 3061
= 1885 2203
imp 3063 89
all 3064
imp 3065 89
+ 2209 519
= 2208 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3066 3072
imp 3073 89
+ 17 2346
s 3075
+ 3076 1
= 3077 2352
imp 3078 89
all 3079
imp 3080 89
+ 2358 3075
= 2357 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
= 7 2352
imp 3090 89
all 3091
imp 3092 89
+ 2358 5
= 2357 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3093 3099
imp 3100 89
= 2198 1
imp 3101 3102
imp 3089 3103
= 169 2474
imp 3105 89
all 3106
imp 3107 89
+ 2480 17
= 2479 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3108 3114
imp 3115 89
= 7 2474
imp 3117 89
all 3118
imp 3119 89
+ 2480 5
= 2479 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3120 3126
imp 3127 89
imp 3128 104
imp 3116 3129
all 3130
* 283 2479
s 3132
= 169 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 17
= 2602 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
= 7 3133
imp 3147 89
all 3148
imp 3149 89
+ 3138 5
= 2602 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 3158 104
imp 3146 3159
all 3160
all 3161
= 2723 462
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 460 3167
imp 3168 89
= 2723 617
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 616 3174
imp 3175 89
imp 3176 104
imp 3169 3177
all 3178
all 3179
all 3180
spec 630 1991 1322
spec 3181 1965 3182
spec 3162 1351 3183
spec 3131 3062 3184
spec 3104 512 3185
mp 2217 3186 1322
mp 3074 3187 1322
* 951 1
+ 5 3189
= 3190 3059
* 5 872
+ 17 3192
= 1 127
= 169 2332
imp 3195 89
all 3196
imp 3197 89
+ 2337 17
= 1179 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
= 562 2438
imp 3207 89
all 3208
imp 3209 89
+ 2443 127
= 1991 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3210 3216
imp 3217 89
+ 112 2797
= 127 3219
imp 2466 3220
imp 3218 3221
imp 2436 3222
= 2932 2546
imp 3224 89
all 3225
imp 3226 89
+ 2551 512
= 2479 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3227 3233
imp 3234 89
* 1 951
+ 5 3236
= 364 3237
imp 2589 3238
imp 2574 3239
imp 3235 3240
all 3241
* 2594 2479
s 3243
= 665 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 112
= 2602 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
* 2594 2208
s 3258
= 169 3259
imp 3260 89
all 3261
imp 3262 89
* 1 3259
+ 3264 17
= 2357 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3263 3270
imp 3271 89
* 2594 1965
s 3273
= 7 3274
imp 3275 89
all 3276
imp 3277 89
* 1 3274
+ 3279 5
= 1991 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3278 3285
imp 3286 89
* 1 1195
+ 5 3288
= 17 3289
imp 3287 3290
imp 3272 3291
imp 3257 3292
all 3293
all 3294
+ 690 1
= 3296 1195
imp 3297 89
all 3298
imp 3299 89
= 3296 1404
imp 3301 89
all 3302
imp 3303 89
+ 888 1
= 3305 1457
imp 3306 89
all 3307
imp 3308 89
= 2417 5
imp 3310 89
all 3311
imp 3312 89
= 3305 5
imp 3314 89
all 3315
imp 3316 89
imp 3313 3317
imp 3309 3318
+ 865 1
= 3320 17
imp 3321 89
all 3322
imp 3323 89
= 3320 5
imp 3325 89
all 3326
imp 3327 89
imp 108 3328
imp 3324 3329
all 3330
spec 125 519 1322
spec 3331 1351 3332
spec 3319 951 3333
spec 102 519 1322
mp 3304 3334 3335
mp 2300 3336 1322
mp 3300 1322 3337
spec 3295 112 3338
spec 3242 17 3339
spec 3223 5 3340
mp 2315 3341 1322
mp 2330 3342 1322
mp 3206 3343 1322
refl 112
law 3345
subst 3194 112 3193 3344 3346
* 17 944
+ 112 3348
* 951 3349
+ 5 3350
= 3351 1
* 872 944
* 5 3353
+ 3354 3348
+ 1 3355
* 2800 872
+ 2931 3357
= 3059 1
+ 1 3348
+ 3360 3354
* 112 951
+ 5 3362
* 944 951
* 17 3364
+ 3363 3365
= 3366 1
+ 3348 3354
+ 1 3368
+ 3362 3365
+ 5 3370
= 3371 8
+ 3362 1
+ 1 3362
= 3373 3374
spec 15 3348 1322
spec 3375 3354 3376
refl 3369
law 3378
subst 3372 3368 3355 3377 3379
+ 3363 1
+ 5 3373
= 3381 3382
spec 23 1 1322
spec 22 3348 3384
spec 3383 3354 3385
subst 3367 3369 3356 3380 3386
+ 3360 3357
+ 3363 2927
= 3389 3381
= 2927 1
* 944 872
* 5 3392
* 951 944
* 17 3394
= 3395 70
= 3189 3236
spec 66 944 1322
spec 3397 872 3398
refl 3393
law 3400
subst 3396 3392 3353 3399 3401
* 2237 1
* 17 3189
= 3403 3404
* 148 1
* 112 59
= 3406 3407
all 3408
spec 86 5 1322
spec 3409 944 3410
spec 3405 872 3411
subst 3391 3393 3354 3402 3412
refl 3388
law 3414
subst 3390 3357 3354 3413 3415
= 3059 2928
= 2219 8
spec 3397 17 3398
refl 2931
law 3420
subst 3418 2930 3348 3419 3421
refl 3358
law 3423
subst 3417 2931 3360 3422 3424
subst 3359 3388 3361 3416 3425
subst 3359 3361 3356 3387 3426
subst 3060 3358 3356 3427 3424
= 3351 8
* 944 3193
= 3350 1
+ 3192 17
* 944 3432
+ 3348 112
* 951 3434
= 3435 1
* 944 3192
+ 3437 2930
* 951 3348
+ 3439 2218
= 3440 1
+ 3354 2930
+ 3365 2218
+ 3365 1
= 3443 3444
refl 3442
law 3446
subst 3445 2930 3348 3419 3447
+ 1 2218
= 3440 3449
= 3439 1
* 944 5
* 3452 872
* 951 17
* 3454 944
= 3455 2797
spec 3397 5 3398
refl 3453
law 3458
subst 3456 3452 2800 3457 3459
= 1 3455
* 3454 1
* 951 70
= 3462 3463
* 1195 5
* 3465 1
* 1195 59
= 3466 3467
all 3468
spec 86 944 1322
spec 3469 5 3470
spec 3464 872 3471
subst 3461 3453 3437 3472 3459
subst 3451 3453 3357 3460 3473
subst 3451 3357 3393 3412 3474
subst 3451 3393 3354 3402 3475
refl 3438
law 3477
subst 3450 3437 3354 3476 3478
subst 3441 3442 3355 3448 3479
+ 3348 1
* 951 3481
+ 3439 3189
= 3482 3483
* 1195 8
* 1195 1
+ 3465 3486
= 3485 3487
all 3488
spec 74 944 1322
spec 3489 3192 3490
spec 3484 17 3491
subst 3436 3438 3355 3480 3492
= 3350 3189
+ 1 112
= 113 3495
spec 15 17 1322
spec 3496 3192 3497
refl 3430
law 3499
subst 3494 3193 3432 3498 3500
subst 3431 3433 3355 3493 3501
+ 1 3430
refl 3503
law 3504
subst 3429 3430 3355 3502 3505
subst 3352 3356 3358 3428 3506
subst 3191 3193 112 3347 3507
subst 3060 3062 512 3188 3508
subst 2929 2931 364 3058 3509
subst 2799 2800 127 2926 3510
intro 3511
mp 2254 1322 1322
intro 3513
intro 3514
mp 2256 1322 3515
intro 3516
dne 3517
mp 2254 3512 3518
intro 3519
mp 2236 1322 1322
intro 3521
intro 3522
mp 2256 1322 3523
intro 3524
dne 3525
mp 2236 3520 3526
intro 3527
mp 2257 1322 1322
intro 3529
intro 3530
mp 2259 1322 3531
intro 3532
dne 3533
mp 2257 3528 3534
intro 3535
mp 2217 1322 1322
intro 3537
intro 3538
mp 2259 1322 3539
intro 3540
dne 3541
mp 2217 3536 3542
intro 3543
mp 2260 3544 1322
mp 2796 1322 3545
intro 3546
gen 3547
mp 2262 2793 3548
intro 3549
dne 3550
mp 2196 1322 3551
intro 3552
gen 3553
mp 2161 2193 3554
intro 3555
dne 3556
mp 2144 1322 3557
intro 3558
gen 3559
mp 2109 2141 3560
intro 3561
dne 3562
mp 2092 1322 3563
intro 3564
gen 3565
mp 2057 2089 3566
intro 3567
dne 3568
intro 3569
intro 3570
intro 3571
gen 3572
gen 3573
gen 3574
intro 3575
intro 3576
gen 3577
mp 1584 2040 3578
mp 1350 1525 3579
intro 3580
intro 3581
intro 3582
intro 3583
intro 3584
intro 3585
intro 3586
gen 3587
gen 3588
gen 3589
gen 3590
gen 3591
gen 3592
gen 3593
gen 3594
gen 3595
gen 3596
gen 3597
gen 3598
mp 1312 1335 3599
intro 3600
+ 5 1074
= 3602 1
+ 1 0
add0 1
law 3605
= 3602 8
mul0 0
law 3608
refl 1075
law 3610
subst 3607 1074 0 3609 3611
subst 3603 3604 1 3606 3612
gen 3613
mp 1077 3601 3614
intro 3615
= 7 425
imp 3617 89
all 3618
imp 3619 89
* 1 425
+ 3621 5
= 364 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
imp 264 3629
all 3630
= 169 303
imp 3632 89
all 3633
imp 3634 89
+ 317 17
= 127 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3635 3641
imp 3642 89
= 169 847
imp 3644 89
all 3645
imp 3646 89
+ 852 17
= 512 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3647 3653
imp 3654 89
imp 860 104
imp 3655 3656
all 3657
* 283 512
s 3659
= 169 3660
imp 3661 89
all 3662
imp 3663 89
* 1 3660
+ 3665 17
= 519 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3664 3671
imp 3672 89
= 7 3660
imp 3674 89
all 3675
imp 3676 89
+ 3665 5
= 519 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
imp 3685 104
imp 3673 3686
all 3687
all 3688
= 690 462
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 460 3694
imp 3695 89
= 690 617
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 616 3701
imp 3702 89
imp 3703 104
imp 3696 3704
all 3705
all 3706
all 3707
spec 630 112 1322
spec 3708 17 3709
spec 3689 5 3710
spec 3658 1 3711
spec 626 5 3712
mp 325 3713 1322
= 25 17
imp 3715 89
all 3716
imp 3717 89
spec 3630 5 1322
spec 92 5 1322
mp 3718 3719 3720
mp 3643 3714 3721
intro 3722
s 6
+ 3724 1
* 3724 127
s 3726
= 3725 3727
imp 3728 89
all 3729
imp 3730 89
* 1 3727
+ 3732 6
= 364 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3731 3738
imp 3739 89
imp 423 3740
imp 3630 3741
all 3742
= 2 17
imp 3744 89
all 3745
imp 3746 89
imp 3747 1024
ind 3630
intro 1322
mp 3748 3749 3750
= 7 1048
imp 3752 89
all 3753
imp 3754 89
+ 1053 5
= 512 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3755 3761
imp 3762 89
+ 51 55
= 1043 1
= 1 6
= 6 1
+ 1 51
spec 15 1 1322
spec 14 51 3769
+ 5 51
= 1 3771
= 3771 1
s 3604
+ 5 0
s 3775
= 3776 193
refl 3774
law 3778
subst 3777 3604 1 3606 3779
addS 1 0
law 3781
subst 3773 3774 193 3780 3782
refl 3768
law 3784
subst 3772 3768 193 3783 3785
subst 3767 3768 216 3770 3786
refl 193
law 3788
subst 3766 193 216 3787 3789
= 1043 216
spec 56 1 1322
refl 3764
law 3793
subst 3791 55 1 3792 3794
subst 3765 216 193 3790 3795
* 1046 512
s 3797
= 1045 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 1043
= 519 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 528 3811
imp 511 3812
all 3813
spec 3814 1 1322
spec 1063 1 3815
mp 423 3816 1322
= 25 168
imp 3818 89
all 3819
imp 3820 89
imp 186 108
imp 3821 3822
spec 125 1 1322
spec 124 193 3824
spec 3823 17 3825
spec 102 1 1322
mp 102 3826 3827
mp 423 3828 1322
mp 264 1322 3829
mp 3629 3817 3830
subst 3763 3764 193 3796 3831
intro 3832
intro 3833
gen 3834
mp 3743 3751 3835
mp 3631 3723 3836
intro 3837
intro 3838
intro 3839
gen 3840
gen 3841
gen 3842
gen 3843
mp 1073 3616 3844
intro 3845
= 8 364
imp 3847 89
all 3848
imp 3849 89
imp 897 104
imp 881 3851
all 3852
all 3853
imp 3850 3854
all 3855
* 563 690
s 3857
= 665 3858
imp 3859 89
all 3860
imp 3861 89
* 1 3858
+ 3863 112
= 888 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3862 3869
imp 3870 89
* 563 512
s 3872
= 7 3873
imp 3874 89
all 3875
imp 3876 89
* 1 3873
+ 3878 5
= 519 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3877 3884
imp 3885 89
imp 3886 738
imp 3871 3887
imp 1167 104
imp 1152 3889
all 3890
= 128 127
imp 3892 89
all 3893
imp 3894 89
spec 3855 112 1322
spec 92 112 1322
mp 3895 3896 3897
spec 3891 5 3898
spec 3888 1 3899
mp 845 3900 1322
mp 860 3901 1322
intro 3902
s 283
* 3904 865
s 3905
= 169 3906
imp 3907 89
all 3908
imp 3909 89
* 1 3906
+ 3911 17
= 872 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3910 3917
imp 3918 89
* 3904 690
s 3920
= 7 3921
imp 3922 89
all 3923
imp 3924 89
* 1 3921
+ 3926 5
= 888 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 3925 3932
imp 3933 89
imp 3934 104
imp 3919 3935
all 3936
all 3937
imp 730 3938
imp 3855 3939
all 3940
= 2 127
imp 3942 89
all 3943
imp 3944 89
= 169 1094
imp 3946 89
all 3947
imp 3948 89
+ 1099 17
= 865 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3949 3955
imp 3956 89
= 7 802
imp 3958 89
all 3959
imp 3960 89
+ 807 5
= 690 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3961 3967
imp 3968 89
imp 3969 104
imp 3957 3970
all 3971
all 3972
imp 3945 3973
ind 3855
* 51 690
s 3976
= 169 3977
imp 3978 89
all 3979
imp 3980 89
* 1 3977
+ 3982 17
= 888 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3981 3988
imp 3989 89
= 7 3977
imp 3991 89
all 3992
imp 3993 89
+ 3982 5
= 888 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3994 4000
imp 4001 89
imp 4002 104
imp 3990 4003
= 7 1094
imp 4005 89
all 4006
imp 4007 89
+ 1099 5
= 865 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4008 4014
imp 4015 89
imp 4016 104
imp 3957 4017
all 4018
= 7 867
imp 4020 89
all 4021
imp 4022 89
+ 873 5
= 872 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4031 104
imp 881 4032
all 4033
all 4034
= 944 462
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 460 4040
imp 4041 89
= 944 617
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 616 4047
imp 4048 89
imp 4049 104
imp 4042 4050
all 4051
all 4052
all 4053
spec 630 519 1322
spec 4054 512 4055
spec 4035 0 4056
spec 4019 1 4057
spec 4004 0 4058
mp 3969 4059 1322
mp 815 4060 1322
refl 1
law 4062
subst 1066 1 0 4061 4063
= 665 1620
imp 4065 89
all 4066
imp 4067 89
+ 1625 112
= 872 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4068 4074
imp 4075 89
imp 1633 738
imp 4076 4077
= 169 1079
imp 4079 89
all 4080
imp 4081 89
+ 1084 17
= 944 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
imp 1679 104
imp 4090 4091
all 4092
* 283 944
s 4094
= 169 4095
imp 4096 89
all 4097
imp 4098 89
* 1 4095
+ 4100 17
= 951 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4099 4106
imp 4107 89
= 7 4095
imp 4109 89
all 4110
imp 4111 89
+ 4100 5
= 951 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4112 4118
imp 4119 89
imp 4120 104
imp 4108 4121
all 4122
all 4123
= 1195 462
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 460 4129
imp 4130 89
= 1195 617
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 616 4136
imp 4137 89
imp 4138 104
imp 4131 4139
all 4140
all 4141
all 4142
spec 630 888 1322
spec 4143 690 4144
spec 4124 0 4145
spec 4093 5 4146
spec 4078 0 4147
mp 3957 4148 1322
mp 1107 4149 1322
subst 738 0 1 4064 4150
intro 4151
intro 4152
gen 4153
gen 4154
intro 4155
mp 3974 3975 4156
imp 1219 89
all 4158
* 168 944
s 4160
= 7 4161
imp 4162 89
all 4163
imp 4164 89
* 1 4161
+ 4166 5
= 951 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4165 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
= 1195 318
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 307 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
all 4187
spec 335 865 1322
spec 4188 888 4189
spec 4177 17 4190
* 563 865
s 4192
= 7 4193
imp 4194 89
all 4195
imp 4196 89
* 1 4193
+ 4198 5
= 872 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4197 4204
imp 4205 89
imp 4206 89
all 4207
* 168 872
s 4209
= 7 4210
imp 4211 89
all 4212
imp 4213 89
* 1 4210
+ 4215 5
= 944 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4214 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
= 951 318
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 307 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
all 4236
spec 335 888 1322
spec 4237 690 4238
spec 4226 112 4239
= 112 17
= 888 0
imp 4242 750
= 216 865
imp 4244 89
all 4245
imp 4246 89
= 7 872
imp 4248 89
all 4249
imp 4250 89
+ 1240 1
= 4252 5
imp 4253 89
imp 4251 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4247 4259
imp 4260 89
imp 4243 4261
imp 4262 89
imp 4242 104
= 169 865
imp 4265 89
all 4266
imp 4267 89
* 865 1
+ 4269 17
= 4270 5
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4268 4275
imp 4276 89
imp 4247 4277
imp 4278 89
imp 4264 4279
imp 4280 89
+ 17 1220
s 4282
+ 4283 1
s 1351
* 4285 1195
s 4286
= 4284 4287
imp 4288 89
all 4289
imp 4290 89
* 1 4287
+ 4292 4282
= 1172 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4291 4298
imp 4299 89
* 4285 944
s 4301
= 7 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 5
= 951 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
imp 4315 89
imp 4300 4316
imp 4317 89
imp 4318 89
imp 4281 4319
imp 4320 89
imp 4321 89
imp 4263 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
* 563 944
s 4330
= 169 4331
imp 4332 89
all 4333
imp 4334 89
* 1 4331
+ 4336 17
= 951 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4335 4342
imp 4343 89
= 1403 888
imp 4345 89
all 4346
imp 4347 89
= 2932 865
imp 4349 89
all 4350
imp 4351 89
* 1122 951
s 4353
= 665 4354
imp 4355 89
all 4356
imp 4357 89
* 1 4354
+ 4359 112
= 1195 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4358 4365
imp 4366 89
= 7 1124
imp 4368 89
all 4369
imp 4370 89
+ 1129 5
= 944 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4371 4377
imp 4378 89
= 865 0
imp 4380 750
= 216 872
imp 4382 89
all 4383
imp 4384 89
= 7 944
imp 4386 89
all 4387
imp 4388 89
* 872 112
+ 4390 1
= 4391 5
imp 4392 89
imp 4389 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4385 4398
imp 4399 89
imp 4381 4400
imp 4401 89
imp 4380 104
= 169 872
imp 4404 89
all 4405
imp 4406 89
* 872 1
+ 4408 17
= 4409 5
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 4407 4414
imp 4415 89
imp 4385 4416
imp 4417 89
imp 4403 4418
imp 4419 89
* 872 364
+ 17 4421
s 4422
+ 4423 1
= 4424 2241
imp 4425 89
all 4426
imp 4427 89
+ 2246 4422
= 1179 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4428 4434
imp 4435 89
* 2201 951
s 4437
= 7 4438
imp 4439 89
all 4440
imp 4441 89
* 1 4438
+ 4443 5
= 1195 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4442 4449
imp 4450 89
imp 4451 89
imp 4436 4452
imp 4453 89
imp 4454 89
imp 4420 4455
imp 4456 89
imp 4457 89
imp 4402 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4379 4466
imp 4367 4467
imp 4352 4468
= 1885 872
imp 4470 89
all 4471
imp 4472 89
= 169 2146
imp 4474 89
all 4475
imp 4476 89
+ 2151 17
= 1172 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4477 4483
imp 4484 89
= 7 1353
imp 4486 89
all 4487
imp 4488 89
+ 1358 5
= 951 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4489 4495
imp 4496 89
= 872 0
imp 4498 750
= 216 944
imp 4500 89
all 4501
imp 4502 89
= 7 951
imp 4504 89
all 4505
imp 4506 89
+ 3061 1
= 4508 5
imp 4509 89
imp 4507 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4503 4515
imp 4516 89
imp 4499 4517
imp 4518 89
imp 4498 104
= 169 944
imp 4521 89
all 4522
imp 4523 89
* 944 1
+ 4525 17
= 4526 5
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4524 4531
imp 4532 89
imp 4503 4533
imp 4534 89
imp 4520 4535
imp 4536 89
* 944 127
+ 17 4538
s 4539
+ 4540 1
= 4541 2390
imp 4542 89
all 4543
imp 4544 89
+ 2395 4539
= 1230 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
* 2350 1195
s 4554
= 7 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 5
= 1172 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
imp 4568 89
imp 4553 4569
imp 4570 89
imp 4571 89
imp 4537 4572
imp 4573 89
imp 4574 89
imp 4519 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4497 4583
imp 4485 4584
imp 4473 4585
all 4586
= 665 944
imp 4588 89
all 4589
imp 4590 89
= 944 0
imp 4592 750
= 216 951
imp 4594 89
all 4595
imp 4596 89
= 7 1195
imp 4598 89
all 4599
imp 4600 89
+ 2218 1
= 4602 5
imp 4603 89
imp 4601 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4597 4609
imp 4610 89
imp 4593 4611
imp 4612 89
imp 4592 104
= 169 951
imp 4615 89
all 4616
imp 4617 89
+ 3189 17
= 4619 5
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4618 4624
imp 4625 89
imp 4597 4626
imp 4627 89
imp 4614 4628
imp 4629 89
+ 17 2197
s 4631
+ 4632 1
* 943 1230
s 4634
= 4633 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 4631
= 1965 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
* 943 1172
s 4649
= 7 4650
imp 4651 89
all 4652
imp 4653 89
* 1 4650
+ 4655 5
= 1179 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4654 4661
imp 4662 89
imp 4663 89
imp 4648 4664
imp 4665 89
imp 4666 89
imp 4630 4667
imp 4668 89
imp 4669 89
imp 4613 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 1724 4678
imp 1840 4679
imp 4591 4680
all 4681
all 4682
spec 4683 127 1322
spec 4587 5 4684
spec 4469 1 4685
mp 4348 4686 1322
mp 4344 4687 1322
mp 4206 4688 1322
= 127 112
= 364 127
= 512 1
* 888 112
+ 5 4693
= 4282 1
* 888 17
+ 5 4696
+ 17 1240
= 4698 1
+ 4696 5
+ 1240 17
= 4701 1
= 1403 4302
imp 4703 89
all 4704
imp 4705 89
+ 4307 364
= 951 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4706 4712
imp 4713 89
= 169 4438
imp 4715 89
all 4716
imp 4717 89
+ 4443 17
= 1195 4719
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 4718 4724
imp 4725 89
imp 4451 104
imp 4726 4727
= 169 4555
imp 4729 89
all 4730
imp 4731 89
+ 4560 17
= 1172 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
imp 4568 104
imp 4740 4741
all 4742
spec 1856 1122 1877
spec 4743 1 4744
spec 4728 127 4745
mp 4315 4746 1322
mp 4714 4747 1322
= 112 0
imp 4380 4749
* 872 127
+ 4751 1
= 4752 17
imp 4753 89
imp 4389 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4385 4759
imp 4760 89
imp 4750 4761
imp 4762 89
imp 4380 1066
+ 4408 5
= 4765 17
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4251 4770
imp 4771 89
imp 4385 4772
imp 4773 89
imp 4764 4774
imp 4775 89
imp 4776 4253
imp 4763 4777
imp 4498 751
+ 2930 1
= 4780 112
imp 4781 89
imp 4507 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4503 4787
imp 4788 89
imp 4779 4789
imp 4790 89
= 1 17
imp 4498 4792
+ 4525 5
= 4794 112
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4389 4799
imp 4800 89
imp 4503 4801
imp 4802 89
imp 4793 4803
imp 4804 89
* 872 5
+ 4806 1
= 4807 17
imp 4805 4808
imp 4791 4809
all 4810
spec 799 1 1322
spec 798 888 4812
spec 4811 17 4813
spec 4778 5 4814
mp 4263 4815 1322
mp 4281 4816 1322
subst 4702 1 127 4748 4817
+ 5 2142
= 1 4701
+ 2142 5
+ 2194 1
+ 1 2194
= 4822 4823
spec 15 2142 1322
spec 4824 5 4825
= 4701 42
* 1 865
= 4269 4828
spec 66 888 1322
spec 4829 17 4830
refl 4700
law 4832
subst 4827 4696 2142 4831 4833
subst 4702 4821 4819 4826 4834
subst 4820 4700 4819 4835 4833
= 4698 25
refl 4697
law 4838
subst 4837 4696 2142 4831 4839
subst 4699 4819 4700 4836 4840
subst 4699 4700 127 4818 4841
+ 17 4269
= 4843 4698
= 665 1353
imp 4845 89
all 4846
imp 4847 89
+ 1358 112
= 951 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4848 4854
imp 4855 89
= 562 2146
imp 4857 89
all 4858
imp 4859 89
+ 2151 127
= 1172 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4860 4866
imp 4867 89
= 1403 2332
imp 4869 89
all 4870
imp 4871 89
+ 2337 364
= 1179 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
= 7 1406
imp 4881 89
all 4882
imp 4883 89
+ 1411 5
= 1195 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
= 127 1
imp 4892 4893
imp 4880 4894
= 169 2453
imp 4896 89
all 4897
imp 4898 89
+ 2458 17
= 1230 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 4899 4905
imp 4906 89
= 7 1459
imp 4908 89
all 4909
imp 4910 89
+ 1464 5
= 1172 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4911 4917
imp 4918 89
imp 4919 104
imp 4907 4920
all 4921
+ 519 1
= 4923 872
imp 4924 89
all 4925
imp 4926 89
= 4923 1351
imp 4928 89
all 4929
imp 4930 89
= 1898 5
imp 4932 89
all 4933
imp 4934 89
= 3296 5
imp 4936 89
all 4937
imp 4938 89
imp 4935 4939
imp 3304 4940
= 3305 17
imp 4942 89
all 4943
imp 4944 89
imp 108 3317
imp 4945 4946
all 4947
spec 125 512 1322
spec 4948 1122 4949
spec 4941 865 4950
spec 102 512 1322
mp 4931 4951 4952
mp 4473 4953 1322
mp 4927 1322 4954
spec 4922 112 4955
spec 4895 17 4956
mp 4868 4957 1322
mp 4856 4958 1322
subst 3194 112 17 4959 3346
subst 4844 17 112 4960 4839
subst 4695 4697 127 4842 4961
= 2932 4287
imp 4963 89
all 4964
imp 4965 89
+ 4292 512
= 1172 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4966 4972
imp 4973 89
= 1885 2241
imp 4975 89
all 4976
imp 4977 89
+ 2246 519
= 1179 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4978 4984
imp 4985 89
= 7 2241
imp 4987 89
all 4988
imp 4989 89
+ 2246 5
= 1179 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4990 4996
imp 4997 89
imp 4998 4692
imp 4986 4999
= 169 2390
imp 5001 89
all 5002
imp 5003 89
+ 2395 17
= 1230 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5004 5010
imp 5011 89
imp 2839 104
imp 5012 5013
all 5014
spec 1990 1122 2012
spec 5015 364 5016
spec 5000 4694 5017
mp 4974 5018 1322
mp 4300 5019 1322
subst 4692 4694 127 4962 5020
intro 5021
mp 4315 1322 1322
intro 5023
intro 5024
mp 4317 1322 5025
intro 5026
dne 5027
mp 4315 5022 5028
intro 5029
mp 4300 1322 1322
intro 5031
intro 5032
mp 4317 1322 5033
intro 5034
dne 5035
mp 4300 5030 5036
intro 5037
mp 4318 1322 1322
intro 5039
intro 5040
mp 4320 1322 5041
intro 5042
dne 5043
mp 4318 5038 5044
intro 5045
mp 4281 1322 1322
intro 5047
intro 5048
mp 4320 1322 5049
intro 5050
dne 5051
mp 4281 5046 5052
intro 5053
mp 4321 1322 1322
intro 5055
intro 5056
mp 4323 1322 5057
intro 5058
dne 5059
mp 4321 5054 5060
intro 5061
mp 4263 1322 1322
intro 5063
intro 5064
mp 4323 1322 5065
intro 5066
dne 5067
mp 4263 5062 5068
intro 5069
mp 4324 5070 1322
mp 4691 1322 5071
intro 5072
gen 5073
mp 4326 1322 5074
intro 5075
dne 5076
mp 4690 1322 5077
intro 5078
gen 5079
mp 4329 4689 5080
intro 5081
dne 5082
mp 4241 1322 5083
intro 5084
gen 5085
mp 4208 4240 5086
intro 5087
dne 5088
mp 37 1322 5089
intro 5090
gen 5091
mp 4159 4191 5092
intro 5093
dne 5094
intro 5095
intro 5096
gen 5097
gen 5098
intro 5099
intro 5100
gen 5101
mp 3941 4157 5102
mp 3856 3903 5103
intro 5104
intro 5105
intro 5106
intro 5107
intro 5108
gen 5109
gen 5110
gen 5111
gen 5112
gen 5113
gen 5114
gen 5115
gen 5116
mp 1009 3846 5117
intro 5118
imp 750 89
imp 4749 750
+ 721 1
= 5122 364
imp 5123 89
imp 730 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 359 5129
imp 5130 89
imp 5121 5131
imp 5132 89
imp 4749 3194
* 127 1
+ 5135 5
= 5136 364
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 756 5141
imp 5142 89
imp 359 5143
imp 5144 89
imp 5134 5145
imp 5146 89
imp 5147 761
imp 5133 5148
imp 359 5149
= 216 364
imp 5151 89
all 5152
imp 5153 89
= 127 0
imp 5155 751
= 7 512
imp 5157 89
all 5158
imp 5159 89
* 364 17
+ 5161 1
= 5162 512
imp 5163 89
imp 5160 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5154 5169
imp 5170 89
imp 5156 5171
imp 5172 89
= 1 364
imp 5155 5174
* 364 1
+ 5176 5
= 5177 512
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 730 5182
imp 5183 89
imp 5154 5184
imp 5185 89
imp 5175 5186
imp 5187 89
imp 5188 736
imp 5173 5189
imp 5154 5190
all 5191
= 757 519
imp 5193 89
imp 756 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 493 5199
imp 5200 89
imp 752 5201
imp 5202 89
= 1 512
imp 750 5204
= 771 519
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 423 5210
imp 5211 89
imp 493 5212
imp 5213 89
imp 5205 5214
imp 5215 89
= 783 512
imp 5217 89
imp 423 5218
imp 5219 89
imp 5216 5220
imp 5203 5221
imp 493 5222
all 5223
all 5224
spec 793 112 1322
spec 5225 17 5226
spec 5192 5 5227
spec 5150 1 5228
= 0 17
imp 5230 89
= 2 112
imp 5232 89
all 5233
imp 5234 89
imp 1796 89
imp 5236 229
imp 97 5237
spec 210 0 1322
spec 5238 17 5239
spec 97 17 1322
mp 5235 5240 5241
refl 0
law 5243
subst 191 0 17 1322 5244
mp 750 1322 5245
intro 5246
mp 5231 5242 5247
mp 493 5229 5248
mp 768 5249 1322
mp 782 5250 1322
mp 784 1322 1322
intro 5252
intro 5253
mp 786 5251 5254
intro 5255
dne 5256
mp 784 1322 5257
intro 5258
= 445 1
mp 770 1322 1322
intro 5261
intro 5262
mp 781 1322 5263
intro 5264
dne 5265
mp 750 5266 1322
spec 3 1 1322
= 445 13
= 348 1
* 0 5
spec 49 5 1322
* 1 17
= 348 5273
refl 69
law 5275
subst 5274 17 0 1322 5276
subst 5270 5271 0 5272 5277
refl 783
law 5279
subst 5269 69 0 5278 5280
subst 5260 2 1 5268 5281
subst 5260 1 112 5267 5282
mp 784 1322 5283
intro 5284
mp 5120 5259 5285
intro 5286
dne 5287
intro 5288
intro 5289
gen 5290
gen 5291
gen 5292
gen 5293
mp 800 5119 5294
intro 5295
mp 765 1322 1322
intro 5297
intro 5298
mp 767 1322 5299
intro 5300
dne 5301
mp 493 5302 1322
= 445 127
imp 5304 89
imp 1028 5305
imp 5306 89
+ 5135 17
= 5308 364
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 1028 5313
imp 5314 89
imp 720 5310
imp 5316 89
* 364 127
+ 5318 1
= 5319 512
imp 5320 89
imp 5160 5321
imp 5322 89
= 112 1
= 5 17
imp 5325 89
imp 5324 5326
+ 721 5
= 5328 364
imp 5329 89
imp 511 5330
imp 5331 89
= 665 512
imp 5333 89
all 5334
imp 5335 89
+ 5318 17
= 5337 512
imp 5338 89
imp 5336 5339
imp 5340 89
* 364 5
+ 5342 1
= 5343 512
imp 5344 89
imp 5160 5345
imp 5346 89
= 127 5
imp 5348 739
imp 5349 89
imp 5347 5350
imp 5341 5351
= 562 519
imp 5353 89
all 5354
imp 5355 89
* 512 364
+ 5357 112
= 5358 519
imp 5359 89
imp 5356 5360
imp 5361 89
* 512 5
+ 5363 1
= 5364 519
imp 5365 89
imp 1529 5366
imp 5367 89
= 364 5
imp 5324 89
imp 5369 5370
imp 5371 89
imp 5368 5372
imp 5362 5373
all 5374
= 665 690
imp 5376 89
all 5377
imp 5378 89
* 519 512
+ 5380 17
= 5381 690
imp 5382 89
imp 5379 5383
imp 5384 89
= 7 690
imp 5386 89
all 5387
imp 5388 89
* 519 5
+ 5390 1
= 5391 690
imp 5392 89
imp 5389 5393
imp 5394 89
= 512 5
imp 5396 739
imp 5397 89
imp 5395 5398
imp 5385 5399
all 5400
all 5401
= 665 888
imp 5403 89
all 5404
imp 5405 89
+ 908 17
= 5407 888
imp 5408 89
imp 5406 5409
imp 5410 89
* 690 5
+ 5412 1
= 5413 888
imp 5414 89
imp 907 5415
imp 5416 89
imp 5417 741
imp 5411 5418
all 5419
all 5420
all 5421
= 722 865
imp 5423 89
imp 720 5424
imp 5425 89
= 732 865
imp 5427 89
imp 730 5428
imp 5429 89
imp 5430 741
imp 5426 5431
all 5432
all 5433
all 5434
all 5435
spec 748 364 1322
spec 5436 127 5437
spec 5422 112 5438
spec 5402 5 5439
spec 5375 1 5440
spec 5352 17 5441
mp 5332 5442 1322
mp 5317 5443 1322
mp 5325 1322 1322
intro 5445
intro 5446
mp 5327 5444 5447
intro 5448
dne 5449
subst 5323 5 17 5450 1322
intro 5451
mp 720 1322 1322
mp 5309 5453 1322
intro 5454
mp 5317 5452 5455
mp 726 1322 5456
intro 5457
gen 5458
mp 5311 1322 5459
intro 5460
dne 5461
intro 5462
mp 5312 1322 1322
intro 5464
intro 5465
mp 5314 1322 5466
intro 5467
dne 5468
mp 5312 5463 5469
intro 5470
mp 1028 1322 1322
intro 5472
intro 5473
mp 5314 1322 5474
intro 5475
dne 5476
mp 1028 5471 5477
intro 5478
= 5 127
imp 4749 5480
imp 359 5315
imp 5482 89
imp 5481 5483
mp 5482 1322 1322
intro 5485
intro 5486
mp 5484 1322 5487
intro 5488
dne 5489
mp 359 5490 1322
mp 5315 5479 5491
intro 5492
mp 758 1322 1322
intro 5494
intro 5495
mp 760 1322 5496
intro 5497
dne 5498
mp 758 5493 5499
intro 5500
mp 756 1322 1322
intro 5502
intro 5503
mp 760 1322 5504
intro 5505
dne 5506
mp 756 5501 5507
intro 5508
mp 761 5509 1322
mp 5307 1322 5510
intro 5511
gen 5512
mp 763 5303 5513
intro 5514
dne 5515
intro 5516
intro 5517
intro 5518
gen 5519
gen 5520
gen 5521
gen 5522
mp 794 5296 5523
intro 5524
= 364 193
imp 5526 89
all 5527
spec 337 127 1322
= 216 283
imp 5530 89
all 5531
imp 5532 89
= 216 561
imp 5534 89
all 5535
imp 5536 89
= 562 5
imp 5538 89
all 5539
imp 5540 89
imp 5541 229
imp 5537 5542
imp 108 229
imp 225 5544
all 5545
spec 125 51 1322
spec 5546 168 5547
spec 5543 127 5548
imp 97 220
spec 175 0 1322
spec 5550 17 5551
mp 5235 5552 5241
mp 5533 5549 5553
intro 5453
intro 5555
mp 725 1322 5556
intro 5557
dne 5558
mp 720 5554 5559
mp 5154 5529 5560
= 127 17
imp 737 89
imp 5562 5563
imp 5564 89
= 562 6
imp 5566 89
all 5567
imp 5568 89
* 193 127
+ 5570 112
= 5571 512
imp 5572 89
imp 5569 5573
imp 5574 89
* 193 17
+ 5576 5
= 5577 512
imp 5578 89
imp 173 5579
imp 5580 89
= 113 364
imp 5582 89
all 5583
imp 5584 89
+ 364 1
= 5586 112
imp 5587 89
all 5588
imp 5589 89
= 1511 5
imp 5591 89
all 5592
imp 5593 89
= 8 512
imp 5595 89
all 5596
imp 5597 89
= 364 1
imp 5598 5599
imp 5594 5600
spec 214 127 1322
spec 5601 17 5602
= 665 168
imp 5604 89
all 5605
imp 5606 89
* 6 112
+ 5608 17
= 5609 519
+ 58 127
= 5611 519
imp 5612 363
imp 5610 5613
imp 5607 5614
= 562 283
imp 5616 89
all 5617
imp 5618 89
* 168 5
+ 5620 112
= 5621 690
* 168 1
+ 5623 364
= 5624 690
imp 5625 204
imp 5622 5626
imp 5619 5627
all 5628
= 1403 561
imp 5630 89
all 5631
imp 5632 89
* 283 5
+ 5634 127
= 5635 888
= 587 888
imp 5637 204
imp 5636 5638
imp 5633 5639
all 5640
all 5641
= 569 865
= 572 865
imp 5644 204
imp 5643 5645
imp 567 5646
all 5647
all 5648
all 5649
= 569 872
= 572 872
imp 5652 204
imp 5651 5653
imp 567 5654
all 5655
all 5656
all 5657
all 5658
spec 581 512 1322
spec 5659 1 5660
spec 5650 5 5661
spec 5642 112 5662
spec 5629 17 5663
spec 5615 127 5664
mp 173 5665 1322
mp 5578 5666 1322
mp 5572 5667 1322
mp 5590 5603 5668
= 1403 168
imp 5670 89
all 5671
imp 5672 89
* 6 364
+ 5674 127
= 5675 519
+ 58 17
= 5677 519
imp 5678 5598
imp 5676 5679
imp 5673 5680
= 2932 283
imp 5682 89
all 5683
imp 5684 89
+ 5620 364
= 5686 690
+ 5623 112
= 5688 690
imp 5689 204
imp 5687 5690
imp 5685 5691
all 5692
= 1885 561
imp 5694 89
all 5695
imp 5696 89
+ 5634 512
= 5698 888
imp 5699 5638
imp 5697 5700
all 5701
all 5702
spec 5650 112 5661
spec 5703 5 5704
spec 5693 127 5705
spec 5681 17 5706
mp 5569 5707 1322
mp 5572 5708 1322
mp 5578 5709 1322
mp 5585 5669 5710
mp 5562 1322 5711
+ 5570 5
= 5571 5713
+ 1 127
= 5715 42
imp 5716 5562
+ 1 364
= 5718 13
imp 5719 5369
all 5720
spec 46 112 1322
spec 5721 5 5722
spec 5717 5570 5723
= 5675 1
= 5609 5677
refl 127
law 5727
subst 5174 127 17 5711 5728
refl 5577
law 5730
subst 5726 17 127 5729 5731
= 1 5609
subst 5733 5577 512 1322 5731
subst 1926 5577 5713 5732 5734
subst 5725 512 5713 5735 1322
mp 5714 5724 5736
mp 737 5712 5737
intro 5738
intro 5739
mp 5578 1322 1322
intro 5741
intro 5742
mp 5580 1322 5743
intro 5744
dne 5745
mp 5578 5740 5746
intro 5747
mp 173 1322 1322
intro 5749
intro 5750
mp 5580 1322 5751
intro 5752
dne 5753
mp 173 5748 5754
intro 5755
= 665 5
imp 5757 89
all 5758
imp 5759 89
+ 1291 17
= 5761 519
imp 5762 89
imp 5760 5763
imp 5764 89
subst 5765 364 193 1322 1322
mp 5581 5756 5766
intro 5767
mp 5572 1322 1322
intro 5769
intro 5770
mp 5574 1322 5771
intro 5772
dne 5773
mp 5572 5768 5774
intro 5775
mp 5569 1322 1322
intro 5777
intro 5778
mp 5574 1322 5779
intro 5780
dne 5781
mp 5569 5776 5782
intro 5783
= 1403 5
imp 5785 89
all 5786
imp 5787 89
+ 1450 127
= 5789 519
imp 5790 89
imp 5788 5791
imp 5792 89
subst 5793 364 193 1322 1322
mp 5575 5784 5794
mp 5565 1322 5795
intro 5796
gen 5797
mp 5528 5561 5798
intro 5799
dne 5800
intro 5801
intro 5802
gen 5803
gen 5804
gen 5805
gen 5806
gen 5807
gen 5808
mp 749 5525 5809
intro 5810
imp 363 268
imp 229 5812
all 5813
+ 364 17
+ 5815 1
= 5816 5
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5814 5821
imp 5822 89
imp 5823 89
imp 229 5824
imp 5825 89
imp 5826 89
all 5827
+ 512 112
+ 5829 1
= 5830 5
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 271 5835
imp 5836 89
imp 5837 89
imp 229 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
spec 281 113 1322
spec 5843 5 5844
* 563 5
s 5846
= 562 5847
imp 5848 89
all 5849
imp 5850 89
* 1 5847
+ 5852 127
= 17 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5851 5858
imp 5859 89
= 169 519
imp 5861 89
all 5862
imp 5863 89
* 168 690
s 5865
= 7 5866
imp 5867 89
all 5868
imp 5869 89
* 1 5866
+ 5871 5
= 888 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 5870 5877
imp 5878 89
imp 5879 325
imp 5864 5880
all 5881
all 5882
imp 5883 89
imp 5860 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 699 650
imp 683 5893
all 5894
all 5895
imp 5896 89
all 5897
= 5586 5
imp 5899 89
all 5900
imp 5901 89
imp 3850 268
imp 229 5903
all 5904
imp 5879 650
imp 5864 5906
all 5907
all 5908
imp 5909 89
all 5910
imp 5911 89
imp 5594 5912
imp 5905 5913
imp 229 5914
= 4923 5
imp 5916 89
all 5917
imp 5918 89
* 168 888
s 5920
= 7 5921
imp 5922 89
all 5923
imp 5924 89
* 1 5921
+ 5926 5
= 865 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5925 5932
imp 5933 89
imp 5934 650
imp 511 5935
all 5936
all 5937
imp 5938 89
all 5939
imp 5940 89
imp 5919 5941
imp 271 5942
imp 229 5943
all 5944
= 872 521
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 518 5950
imp 5951 89
imp 5952 650
imp 511 5953
all 5954
all 5955
imp 5956 89
all 5957
imp 5958 89
imp 4939 5959
imp 271 5960
imp 229 5961
all 5962
all 5963
spec 663 127 1322
spec 5964 112 5965
spec 5945 17 5966
spec 5915 1 5967
mp 229 5968 1322
mp 5814 5969 1322
= 5586 5815
imp 5971 89
all 5972
imp 5973 89
= 1511 5829
imp 5975 89
all 5976
imp 5977 89
imp 5834 5594
imp 5978 5979
= 4923 17
imp 5981 89
all 5982
imp 5983 89
imp 108 5919
imp 5984 5985
all 5986
+ 127 5
spec 125 127 1322
spec 5987 5988 5989
spec 5980 1 5990
= 5988 5988
spec 5972 5 1322
refl 5988
law 5994
mp 5992 5993 5995
intro 5996
mp 5974 5991 5997
mp 5820 5998 1322
mp 5902 5970 5999
* 1122 5
s 6001
= 1403 6002
imp 6003 89
all 6004
imp 6005 89
* 1 6002
+ 6007 364
= 17 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6006 6013
imp 6014 89
imp 5934 325
imp 925 6016
all 6017
all 6018
imp 6019 89
imp 6015 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
* 563 112
s 6029
= 562 6030
imp 6031 89
all 6032
imp 6033 89
* 1 6030
+ 6035 127
= 5 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6034 6041
imp 6042 89
= 127 1034
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 1032 6048
imp 6049 89
= 112 1034
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 1032 6055
imp 6056 89
imp 6050 6057
imp 5864 6058
all 6059
all 6060
imp 6061 89
imp 6043 6062
imp 6063 89
imp 6064 89
all 6065
imp 3850 416
imp 229 6067
all 6068
imp 5598 497
imp 229 6070
all 6071
* 1122 127
s 6073
= 169 6074
imp 6075 89
all 6076
imp 6077 89
* 1 6074
+ 6079 17
= 5 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6078 6085
imp 6086 89
= 364 521
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 518 6092
imp 6093 89
imp 6094 535
imp 925 6095
all 6096
all 6097
imp 6098 89
imp 6087 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 264 6104
imp 6072 6105
imp 493 6106
imp 264 368
imp 229 6108
all 6109
= 169 384
imp 6111 89
all 6112
imp 6113 89
* 1 384
+ 6115 17
= 5 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6114 6121
imp 6122 89
= 512 692
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 689 6128
imp 6129 89
= 112 692
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 689 6135
imp 6136 89
imp 6130 6137
imp 511 6138
all 6139
all 6140
imp 6141 89
imp 6123 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 363 6147
imp 6110 6148
imp 359 6149
all 6150
spec 551 1 1322
spec 550 5 6152
spec 6151 112 6153
spec 6107 17 6154
mp 225 6155 1322
mp 6069 6156 1322
= 5830 17
imp 6158 89
all 6159
imp 6160 89
= 113 5829
imp 6162 89
all 6163
imp 6164 89
+ 519 127
= 128 6166
imp 6167 89
all 6168
imp 6169 89
+ 6166 1
= 6171 5
imp 6172 89
all 6173
imp 6174 89
imp 6175 635
imp 6170 6176
= 5586 17
imp 6178 89
all 6179
imp 6180 89
imp 108 5902
imp 6181 6182
all 6183
spec 125 17 1322
spec 6184 5815 6185
spec 6177 5 6186
+ 17 364
= 6188 5815
spec 6163 364 1322
spec 3496 364 3497
mp 6189 6190 6191
intro 6192
mp 6165 6187 6193
mp 6161 6194 1322
mp 117 6157 6195
* 1351 5
s 6197
= 2932 6198
imp 6199 89
all 6200
imp 6201 89
* 1 6198
+ 6203 512
= 17 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6202 6209
imp 6210 89
= 169 888
imp 6212 89
all 6213
imp 6214 89
* 168 865
s 6216
= 7 6217
imp 6218 89
all 6219
imp 6220 89
* 1 6217
+ 6222 5
= 872 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6221 6228
imp 6229 89
imp 6230 325
imp 6215 6231
all 6232
all 6233
imp 6234 89
imp 6211 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
spec 6241 1 1322
imp 5879 6057
imp 5864 6245
all 6246
all 6247
imp 6248 89
imp 6043 6249
imp 6250 89
spec 6023 17 1322
mp 6043 1322 1322
= 364 3678
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 3677 6258
imp 6259 89
= 127 3678
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 3677 6265
imp 6266 89
imp 6260 6267
imp 5379 6268
= 364 692
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 689 6274
imp 6275 89
imp 6130 6276
imp 6215 6277
all 6278
spec 6279 5 1322
spec 6269 1 6280
mp 5864 6281 1322
* 283 888
s 6283
= 7 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 5
= 865 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
imp 6297 6260
imp 5379 6298
imp 6230 6130
imp 6215 6300
all 6301
spec 6302 5 1322
spec 6299 1 6303
mp 5864 6304 1322
mp 5879 6305 1322
mp 6050 6282 6306
intro 6307
intro 6308
gen 6309
gen 6310
mp 6248 6253 6311
intro 6312
mp 6251 6252 6313
intro 6314
mp 6025 6244 6315
intro 6316
intro 6317
mp 6061 1322 1322
intro 6319
intro 6320
mp 6063 1322 6321
intro 6322
dne 6323
mp 6061 6318 6324
intro 6325
intro 6253
intro 6327
mp 6063 1322 6328
intro 6329
dne 6330
mp 6043 6326 6331
intro 6332
mp 6064 6333 1322
mp 6243 1322 6334
intro 6335
gen 6336
mp 6066 6196 6337
intro 6338
dne 6339
mp 6028 1322 6340
intro 6341
gen 6342
mp 5898 6000 6343
intro 6344
dne 6345
intro 6346
mp 5820 1322 1322
intro 6348
intro 6349
mp 5822 1322 6350
intro 6351
dne 6352
mp 5820 6347 6353
intro 6354
mp 5814 1322 1322
intro 6356
intro 6357
mp 5822 1322 6358
intro 6359
dne 6360
mp 5814 6355 6361
intro 6362
mp 5823 1322 1322
intro 6364
intro 6365
mp 5825 1322 6366
intro 6367
dne 6368
mp 5823 6363 6369
intro 6370
mp 229 1322 1322
intro 6372
intro 6373
mp 5825 1322 6374
intro 6375
dne 6376
mp 229 6371 6377
intro 6378
mp 5826 6379 1322
mp 5892 1322 6380
intro 6381
gen 6382
mp 5828 5845 6383
intro 6384
dne 6385
gen 6386
gen 6387
gen 6388
gen 6389
mp 716 5811 6390
intro 6391
imp 699 6057
imp 1028 6393
all 6394
all 6395
imp 6396 89
all 6397
imp 6398 89
imp 264 6399
all 6400
spec 6400 5 1322
mp 3718 6402 3720
intro 6403
= 169 561
imp 6405 89
all 6406
imp 6407 89
imp 6408 6393
all 6409
all 6410
imp 6411 89
all 6412
imp 6413 89
imp 423 6414
imp 6400 6415
all 6416
= 169 0
imp 6418 89
all 6419
imp 6420 89
imp 6421 651
all 6422
all 6423
imp 6424 89
all 6425
imp 6426 89
imp 3747 6427
ind 6400
= 0 318
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 307 6434
imp 6435 89
imp 1041 6436
imp 6421 6437
all 6438
all 6439
spec 6425 0 1322
= 169 17
imp 6442 89
all 6443
imp 6444 89
spec 181 5 1322
= 665 0
imp 6447 89
all 6448
imp 6449 89
imp 97 5760
imp 6450 6451
= 562 17
imp 6453 89
all 6454
imp 6455 89
imp 108 5541
imp 6456 6457
all 6458
spec 125 6 1322
spec 6459 0 6460
spec 6452 5 6461
mp 6421 6462 1322
spec 97 5 1322
mp 3747 6463 6464
mp 6445 6446 6465
intro 6466
dne 6467
intro 6468
intro 6469
gen 6470
gen 6471
mp 6440 6441 6472
intro 6473
intro 6474
mp 6428 6429 6475
mp 264 1322 1322
= 169 563
imp 6478 89
all 6479
imp 6480 89
imp 5879 535
imp 6481 6482
all 6483
all 6484
imp 6485 89
all 6486
imp 6487 89
imp 3685 89
all 6489
imp 699 89
all 6491
imp 6492 89
= 888 318
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 307 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
all 6503
spec 335 364 1322
spec 6504 127 6505
spec 6493 5 6506
= 169 1122
imp 6508 89
all 6509
imp 6510 89
imp 5934 6137
imp 6511 6512
all 6513
all 6514
imp 6515 89
all 6516
imp 6517 89
= 5 3648
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 3647 6523
imp 6524 89
imp 6276 6137
imp 683 6526
all 6527
all 6528
imp 6529 89
imp 6525 6530
imp 6531 89
imp 6532 89
all 6533
= 59 512
imp 6535 89
all 6536
imp 6537 89
imp 3850 6538
imp 229 6539
all 6540
= 169 3873
imp 6542 89
all 6543
imp 6544 89
+ 3878 17
= 5 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6545 6551
imp 6552 89
= 512 5872
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 5870 6558
imp 6559 89
= 112 5872
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 5870 6565
imp 6566 89
imp 6560 6567
imp 5864 6568
all 6569
all 6570
imp 6571 89
imp 6553 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 3850 6577
imp 6541 6578
imp 5154 6579
= 216 512
imp 6581 89
all 6582
imp 6583 89
= 59 519
imp 6585 89
all 6586
imp 6587 89
imp 264 6588
imp 229 6589
all 6590
* 283 519
s 6592
= 169 6593
imp 6594 89
all 6595
imp 6596 89
* 1 6593
+ 6598 17
= 5 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6597 6604
imp 6605 89
= 519 5927
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 5925 6611
imp 6612 89
= 112 5927
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 5925 6618
imp 6619 89
imp 6613 6620
imp 511 6621
all 6622
all 6623
imp 6624 89
imp 6606 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 5598 6630
imp 6591 6631
imp 6584 6632
all 6633
= 690 521
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 518 6639
imp 6640 89
imp 6641 535
imp 511 6642
all 6643
all 6644
imp 6645 89
imp 507 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 264 6651
imp 500 6652
imp 493 6653
all 6654
all 6655
spec 551 5 1322
spec 6656 112 6657
spec 6634 17 6658
spec 6580 1 6659
mp 359 6660 1322
imp 1339 6538
imp 229 6662
spec 6663 1 1322
mp 229 6664 1322
= 128 512
imp 6666 89
all 6667
imp 6668 89
= 25 364
imp 6670 89
all 6671
imp 6672 89
imp 5902 108
imp 6673 6674
spec 124 112 3824
spec 6675 364 6676
mp 363 6677 1322
mp 6669 6678 1322
mp 5598 6665 6679
intro 6680
intro 6681
gen 6682
mp 371 6661 6683
= 4923 127
imp 6685 89
all 6686
imp 6687 89
= 25 690
imp 6689 89
all 6690
imp 6691 89
imp 4939 108
imp 6692 6693
spec 124 512 3824
spec 6694 112 6695
= 7 832
imp 6697 89
all 6698
imp 6699 89
+ 837 5
= 690 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6700 6706
imp 6707 89
= 8 690
imp 6709 89
all 6710
imp 6711 89
imp 6708 6712
= 8 888
imp 6714 89
all 6715
imp 6716 89
imp 5879 6717
all 6718
= 865 318
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 307 6724
imp 6725 89
= 8 865
imp 6727 89
all 6728
imp 6729 89
imp 6726 6730
all 6731
all 6732
spec 556 512 1322
spec 6733 364 6734
spec 6719 17 6735
spec 6713 1 6736
mp 3685 6737 1322
mp 1339 6696 6738
mp 6688 6739 1322
mp 363 6684 6740
= 169 1351
imp 6742 89
all 6743
imp 6744 89
imp 6230 6567
imp 6745 6746
all 6747
all 6748
imp 6749 89
all 6750
imp 6751 89
spec 6750 1 1322
= 5 364
imp 6754 89
= 512 890
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 887 6760
imp 6761 89
= 127 890
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 887 6767
imp 6768 89
imp 6762 6769
imp 864 6770
= 364 5927
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 5925 6776
imp 6777 89
imp 6613 6778
imp 925 6779
all 6780
spec 6781 5 1322
spec 6771 1 6782
mp 683 6783 1322
imp 4031 6762
imp 864 6785
imp 4223 6613
imp 925 6787
all 6788
spec 6789 5 1322
spec 6786 1 6790
mp 683 6791 1322
mp 5934 6792 1322
mp 6276 6784 6793
intro 6794
= 25 512
imp 6796 89
all 6797
imp 6798 89
imp 739 5760
imp 121 6800
spec 210 5 1322
spec 6801 364 6802
= 665 6
imp 6804 89
all 6805
imp 6806 89
imp 6807 121
spec 252 5 1322
spec 6808 364 6809
mp 6511 6810 1322
mp 6799 6803 6811
mp 6755 6812 1322
mp 683 6795 6813
mp 6137 1322 6814
intro 6815
* 6 690
s 6817
= 169 6818
imp 6819 89
all 6820
imp 6821 89
* 1 6818
+ 6823 17
= 127 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 6822 6829
imp 6830 89
refl 5
law 6832
subst 4792 5 364 1322 6833
= 7 1139
imp 6835 89
all 6836
imp 6837 89
+ 1144 5
= 865 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6838 6844
imp 6845 89
= 127 1389
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 1387 6851
imp 6852 89
= 562 1139
imp 6854 89
all 6855
imp 6856 89
+ 1144 127
= 865 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6857 6863
imp 6864 89
= 1403 1368
imp 6866 89
all 6867
imp 6868 89
+ 1373 364
= 872 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6869 6875
imp 6876 89
= 7 1368
imp 6878 89
all 6879
imp 6880 89
+ 1373 5
= 872 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6881 6887
imp 6888 89
imp 6889 4893
imp 6877 6890
= 7 1421
imp 6892 89
all 6893
imp 6894 89
+ 1426 5
= 944 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6895 6901
imp 6902 89
imp 6903 104
imp 1434 6904
all 6905
spec 4124 364 4145
spec 6906 112 6907
spec 6891 1 6908
mp 6865 6909 1322
mp 6846 6910 1322
subst 6853 112 1 6911 1322
intro 6912
* 6 865
s 6914
= 169 6915
imp 6916 89
all 6917
imp 6918 89
* 1 6915
+ 6920 17
= 872 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6919 6926
imp 6927 89
refl 364
law 6929
subst 5204 364 5 6834 6930
subst 6928 5 364 6931 1322
mp 6846 6913 6932
subst 6831 364 5 6834 6933
mp 6137 1322 6934
intro 6935
mp 6755 6816 6936
intro 6937
dne 6938
intro 6939
intro 6940
gen 6941
gen 6942
mp 6515 6753 6943
intro 6944
intro 6945
mp 6529 1322 1322
intro 6947
intro 6948
mp 6531 1322 6949
intro 6950
dne 6951
mp 6529 6946 6952
intro 6953
mp 6525 1322 1322
intro 6955
intro 6956
mp 6531 1322 6957
intro 6958
dne 6959
mp 6525 6954 6960
intro 6961
mp 6532 6962 1322
mp 6752 1322 6963
intro 6964
gen 6965
mp 6534 6741 6966
intro 6967
dne 6968
mp 6518 1322 6969
intro 6970
gen 6971
mp 6490 6507 6972
intro 6973
dne 6974
mp 6488 1322 6975
intro 6976
gen 6977
mp 6398 6477 6978
intro 6979
dne 6980
intro 6981
mp 264 6982 3829
intro 6983
intro 6984
gen 6985
mp 6417 6476 6986
mp 6401 6404 6987
intro 6988
intro 6989
intro 6990
gen 6991
gen 6992
gen 6993
gen 6994
mp 664 6392 6995
intro 6996
+ 470 5
= 6998 364
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 616 7003
imp 7004 89
+ 470 17
= 7006 364
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 460 7011
imp 7012 89
= 665 847
imp 7014 89
all 7015
imp 7016 89
* 847 1
+ 7018 112
= 7019 512
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7017 7024
imp 7025 89
+ 7018 5
= 7027 512
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 851 7032
imp 7033 89
imp 7034 738
imp 7026 7035
* 3873 1
+ 7037 17
= 7038 519
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 6545 7043
imp 7044 89
+ 7037 5
= 7046 519
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 3877 7051
imp 7052 89
imp 7053 104
imp 7045 7054
all 7055
= 587 690
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 586 7061
imp 7062 89
= 289 690
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 287 7068
imp 7069 89
imp 7070 104
imp 7063 7071
all 7072
all 7073
spec 606 127 1322
spec 7074 302 7075
spec 7056 5 7076
spec 7036 1 7077
imp 860 7034
* 514 1
+ 7080 5
= 7081 519
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 518 7086
imp 7087 89
imp 528 7088
all 7089
= 690 318
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 307 7095
imp 7096 89
= 309 690
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 307 7102
imp 7103 89
imp 7097 7104
all 7105
all 7106
spec 611 127 1322
spec 7107 112 7108
spec 7090 17 7109
spec 7079 5 7110
mp 469 7111 1322
mp 7013 7078 7112
spec 7079 1 7110
mp 624 7114 1322
mp 7005 7113 7115
intro 7116
intro 7117
gen 7118
gen 7119
gen 7120
gen 7121
gen 7122
mp 631 6997 7123
intro 7124
mp 307 1322 1322
intro 7126
intro 7127
mp 324 1322 7128
intro 7129
dne 7130
mp 307 1322 7131
mp 322 1322 1322
intro 7133
intro 7134
mp 324 1322 7135
intro 7136
dne 7137
spec 7008 1 1322
* 428 5
+ 7140 17
= 7141 1
subst 5174 127 318 1322 5728
= 7141 42
= 470 461
spec 66 303 1322
spec 7145 1 7146
refl 309
law 7148
subst 7144 308 317 7147 7149
subst 7142 318 127 7143 7150
mp 310 7139 7151
intro 7152
mp 7010 1322 7153
intro 7154
gen 7155
mp 321 7138 7156
intro 7157
dne 7158
mp 313 7132 7159
intro 7160
intro 7161
gen 7162
gen 7163
gen 7164
gen 7165
mp 612 7125 7166
intro 7167
imp 573 89
all 7169
+ 568 17
= 569 7171
= 5715 3495
imp 7173 4690
spec 5721 17 5722
spec 7174 568 7175
* 563 17
+ 7177 127
= 7178 1
* 563 1
+ 7180 112
+ 7177 112
= 7181 7182
imp 264 738
imp 121 7184
spec 214 5 1322
spec 7185 1 7186
= 665 563
imp 7188 89
all 7189
imp 7190 89
= 562 1122
imp 7192 89
all 7193
imp 7194 89
+ 5846 112
= 7196 512
+ 7180 127
= 7198 512
imp 7199 204
imp 7197 7200
imp 7195 7201
= 1403 1351
imp 7203 89
all 7204
imp 7205 89
+ 6001 127
= 7207 519
* 1122 1
+ 7209 364
= 7210 519
imp 7211 204
imp 7208 7212
imp 7206 7213
all 7214
= 2932 1404
imp 7216 89
all 7217
imp 7218 89
+ 6197 364
= 7220 690
* 1351 1
+ 7222 17
= 7223 690
imp 7224 204
imp 7221 7225
imp 7219 7226
all 7227
all 7228
= 562 1457
imp 7230 89
all 7231
imp 7232 89
* 1404 5
+ 7234 112
= 7235 888
* 1404 1
+ 7237 17
= 7238 888
imp 7239 204
imp 7236 7240
imp 7233 7241
all 7242
all 7243
all 7244
all 5650
spec 581 364 1322
spec 7246 127 7247
spec 7245 17 7248
spec 7229 112 7249
spec 7215 1 7250
spec 7202 5 7251
mp 7191 7252 1322
mp 573 7253 1322
mp 570 7254 1322
mp 108 7187 7255
= 1403 1122
imp 7257 89
all 7258
imp 7259 89
= 7178 512
= 7181 512
imp 7262 264
imp 7261 7263
imp 7260 7264
= 2932 1351
imp 7266 89
all 7267
imp 7268 89
+ 6001 364
= 7270 519
+ 7209 127
= 7272 519
imp 7273 204
imp 7271 7274
imp 7269 7275
all 7276
= 1885 1404
imp 7278 89
all 7279
imp 7280 89
+ 6197 512
= 7282 690
imp 7283 7225
imp 7281 7284
all 7285
all 7286
spec 7245 112 7248
spec 7287 17 7288
spec 7277 5 7289
spec 7265 1 7290
mp 567 7291 1322
mp 570 7292 1322
mp 573 7293 1322
mp 204 7256 7294
subst 4792 5 1 7295 6833
subst 1066 1 5 7296 4063
refl 7171
law 7298
subst 7183 5 1 7297 7299
= 1 7196
refl 572
law 7302
subst 7301 572 364 1322 7303
subst 4692 572 7171 7300 7304
subst 7179 364 7171 7305 1322
mp 7172 7176 7306
mp 4241 1322 7307
intro 7308
gen 7309
mp 7170 1322 7310
intro 7311
dne 7312
mp 37 1322 7313
intro 7314
gen 7315
mp 590 1322 7316
intro 7317
dne 7318
intro 7319
mp 598 1322 1322
intro 7321
intro 7322
mp 600 1322 7323
intro 7324
dne 7325
mp 598 7320 7326
intro 7327
mp 287 1322 1322
intro 7329
intro 7330
mp 600 1322 7331
intro 7332
dne 7333
mp 287 7328 7334
intro 7335
mp 601 7336 1322
intro 7337
mp 591 1322 1322
intro 7339
intro 7340
mp 593 1322 7341
intro 7342
dne 7343
mp 591 7338 7344
intro 7345
mp 586 1322 1322
intro 7347
intro 7348
mp 593 1322 7349
intro 7350
dne 7351
mp 586 7346 7352
intro 7353
mp 594 7354 1322
intro 7355
intro 7356
gen 7357
gen 7358
gen 7359
gen 7360
mp 607 7168 7361
intro 7362
s 7178
+ 7364 1
= 7365 7178
imp 7366 89
all 7367
imp 7368 89
spec 181 569 1322
+ 7196 1
= 7371 7178
imp 7372 89
all 7373
imp 7374 89
= 7365 7196
imp 7376 89
all 7377
imp 7378 89
* 1122 112
+ 7380 364
s 7381
+ 7382 1
* 1122 17
+ 7384 127
= 7383 7385
imp 7386 89
all 7387
imp 7388 89
+ 7385 1
= 7390 5
imp 7391 89
all 7392
imp 7393 89
= 7383 5
imp 7395 89
all 7396
imp 7397 89
imp 7394 7398
imp 7389 7399
* 1351 127
+ 7401 512
s 7402
+ 7403 1
= 7404 17
imp 7405 89
all 7406
imp 7407 89
= 7404 5
imp 7409 89
all 7410
imp 7411 89
imp 108 7412
imp 7408 7413
all 7414
s 569
spec 125 7416 1322
spec 7415 572 7417
spec 7400 569 7418
+ 7177 563
+ 7420 1
= 7421 7196
imp 7422 89
all 7423
imp 7424 89
= 7365 7420
imp 7426 89
all 7427
imp 7428 89
+ 7380 1122
= 7383 7430
imp 7431 89
all 7432
imp 7433 89
+ 7430 1
= 7435 5
imp 7436 89
all 7437
imp 7438 89
imp 7439 7398
imp 7434 7440
+ 568 561
spec 7415 7442 7417
spec 7441 572 7443
+ 7177 561
+ 7445 1
= 7446 7420
imp 7447 89
all 7448
imp 7449 89
= 7365 7445
imp 7451 89
all 7452
imp 7453 89
+ 7380 563
= 7383 7455
imp 7456 89
all 7457
imp 7458 89
+ 7455 1
= 7460 5
imp 7461 89
all 7462
imp 7463 89
imp 7464 7398
imp 7459 7465
+ 568 283
spec 7415 7467 7417
spec 7466 7442 7468
= 7416 7467
= 7364 1
imp 7471 7398
spec 110 7416 1322
spec 7472 7467 7473
= 1 7445
addS 568 112
law 7476
refl 7467
law 7478
subst 7475 7467 7416 7477 7479
mp 7470 7474 7480
mp 7454 7469 7481
+ 7177 1
= 7483 7177
imp 7484 89
all 7485
imp 7486 89
+ 7380 1
= 7488 7380
imp 7489 89
all 7490
imp 7491 89
+ 7380 5
= 7460 7493
imp 7494 89
all 7495
imp 7496 89
imp 5788 7497
imp 7492 7498
+ 7401 1
= 7500 7401
imp 7501 89
all 7502
imp 7503 89
+ 7401 17
+ 7505 1
+ 7401 5
= 7506 7507
imp 7508 89
all 7509
imp 7510 89
imp 108 7511
imp 7504 7512
all 7513
* 1404 364
+ 7515 1
= 7516 112
imp 7517 89
all 7518
imp 7519 89
+ 7515 17
+ 7521 1
= 7522 135
imp 7523 89
all 7524
imp 7525 89
imp 108 7526
imp 7520 7527
all 7528
all 7529
spec 144 568 1322
spec 7530 568 7531
spec 7514 283 7532
spec 7499 561 7533
spec 92 568 1322
mp 7487 7534 7535
mp 567 7536 1322
mp 7450 7482 7537
mp 7429 7444 7538
+ 5846 1
= 7540 7196
imp 7541 89
all 7542
imp 7543 89
= 7421 5846
imp 7545 89
all 7546
imp 7547 89
= 7435 7384
imp 7549 89
all 7550
imp 7551 89
+ 7384 1
= 7553 5
imp 7554 89
all 7555
imp 7556 89
imp 7557 7439
imp 7552 7558
+ 7401 1351
+ 7560 1
= 7561 17
imp 7562 89
all 7563
imp 7564 89
= 7561 5
imp 7566 89
all 7567
imp 7568 89
imp 108 7569
imp 7565 7570
all 7571
spec 125 7442 1322
spec 7572 571 7573
spec 7559 572 7574
* 563 168
+ 7576 1
= 7577 5846
imp 7578 89
all 7579
imp 7580 89
= 7421 7576
imp 7582 89
all 7583
imp 7584 89
* 1122 283
= 7435 7586
imp 7587 89
all 7588
imp 7589 89
+ 7586 1
= 7591 5
imp 7592 89
all 7593
imp 7594 89
imp 7595 7439
imp 7590 7596
* 561 6
spec 7572 7598 7573
spec 7597 571 7599
= 7442 7598
= 7420 1
imp 7602 7439
spec 110 7442 1322
spec 7603 7598 7604
= 1 7576
mulS 561 5
law 7607
refl 7598
law 7609
subst 7606 7598 7442 7608 7610
mp 7601 7605 7611
mp 7585 7600 7612
= 1403 563
imp 7614 89
all 7615
imp 7616 89
= 2932 1122
imp 7618 89
all 7619
imp 7620 89
= 7591 6001
imp 7622 89
all 7623
imp 7624 89
imp 5760 7625
imp 7621 7626
= 1885 1351
imp 7628 89
all 7629
imp 7630 89
* 1351 17
+ 7632 1
= 7633 6197
imp 7634 89
all 7635
imp 7636 89
imp 108 7637
imp 7631 7638
all 7639
= 1898 112
imp 7641 89
all 7642
imp 7643 89
* 1404 17
+ 7645 1
= 7646 148
imp 7647 89
all 7648
imp 7649 89
imp 108 7650
imp 7644 7651
all 7652
all 7653
spec 157 561 1322
spec 7654 561 7655
spec 7640 6 7656
spec 7627 1 7657
spec 92 561 1322
mp 7617 7658 7659
mp 186 7660 1322
mp 7581 7613 7661
mp 7548 7575 7662
= 572 572
spec 7542 17 1322
mp 7664 7665 7303
intro 7666
mp 7544 7663 7667
mp 7425 7539 7668
mp 7379 7419 7669
= 572 569
= 7196 1
imp 7672 7394
spec 110 572 1322
spec 7673 569 7674
= 1 7178
refl 569
law 7677
subst 7676 569 364 1322 7678
subst 7672 364 569 7679 1322
mp 7671 7675 7680
mp 7375 7670 7681
mp 7369 7370 7682
intro 7683
imp 204 89
spec 559 1 1322
spec 558 5 7686
mp 7685 7687 1322
mp 186 7684 7688
intro 7689
dne 7690
intro 7691
intro 7692
intro 7693
gen 7694
gen 7695
gen 7696
gen 7697
gen 7698
gen 7699
mp 582 7363 7700
intro 7701
imp 1066 89
spec 210 1 1322
spec 209 5 7704
imp 272 264
spec 206 5 1322
spec 7706 1 7707
mp 200 7708 1322
mp 204 7705 7709
imp 738 121
spec 110 5 1322
spec 7711 1 7712
subst 1066 1 5 1322 4063
mp 104 7713 7714
mp 108 1322 7715
intro 7716
mp 7703 7710 7717
intro 7718
gen 7719
gen 7720
mp 560 7702 7721
intro 7722
+ 5 317
= 7724 127
spec 6671 317 1322
* 5 428
+ 17 7727
= 7728 1
= 25 42
spec 15 5 1322
spec 7730 317 7731
subst 7729 318 127 7143 7732
mp 7725 7726 7733
intro 7734
mp 6673 1322 7735
intro 7736
gen 7737
mp 321 7138 7738
intro 7739
dne 7740
intro 7741
gen 7742
gen 7743
gen 7744
gen 7745
mp 557 7723 7746
intro 7747
s 5674
* 7749 1
* 847 17
s 7751
= 7750 7752
imp 7753 89
all 7754
imp 7755 89
imp 756 7756
all 7757
imp 7758 89
all 7759
imp 204 368
imp 229 7761
all 7762
* 6 512
s 7764
* 7765 1
* 3660 17
s 7767
= 7766 7768
imp 7769 89
all 7770
imp 7771 89
imp 423 7772
all 7773
imp 7774 89
all 7775
imp 7776 89
imp 7763 7777
imp 359 7778
spec 442 17 1322
spec 7779 5 7780
mp 493 7781 1322
mp 500 7782 1322
+ 852 112
= 5 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7017 7789
imp 7790 89
imp 699 6137
imp 683 7792
all 7793
all 7794
imp 7795 89
imp 7791 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
s 7140
* 427 364
+ 7803 17
* 7802 7804
+ 364 7805
= 7806 462
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 460 7811
imp 7812 89
* 3873 112
s 7814
* 3872 519
+ 7816 127
* 7815 7817
+ 519 7818
= 7819 521
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 518 7824
imp 7825 89
imp 528 7826
imp 511 7827
all 7828
all 7829
imp 7830 89
imp 7813 7831
imp 7832 89
s 308
* 302 127
+ 7835 5
* 7834 7836
+ 127 7837
spec 7799 7838 1322
= 25 427
imp 7840 89
all 7841
imp 7842 89
imp 121 6807
spec 175 5 1322
spec 7844 302 7845
= 128 427
imp 7847 89
all 7848
imp 7849 89
= 25 127
imp 7851 89
all 7852
imp 7853 89
imp 5902 121
imp 5585 7855
= 128 17
imp 7857 89
all 7858
imp 7859 89
imp 108 635
imp 7860 7861
all 7862
spec 125 5 1322
spec 7863 112 7864
spec 7856 302 7865
mp 7854 7866 1322
* 51 127
+ 7868 1
= 7869 427
imp 7870 89
all 7871
imp 7872 89
= 128 7868
imp 7874 89
all 7875
imp 7876 89
= 5586 816
imp 7878 89
all 7879
imp 7880 89
+ 816 1
= 7882 5
imp 7883 89
all 7884
imp 7885 89
imp 7886 5902
imp 7881 7887
= 1511 17
imp 7889 89
all 7890
imp 7891 89
imp 108 5594
imp 7892 7893
all 7894
spec 125 112 1322
spec 7895 1010 7896
spec 7888 302 7897
= 112 1010
imp 4893 5902
spec 110 112 1322
spec 7900 1010 7901
= 1 7868
spec 56 112 1322
refl 1010
law 7905
subst 7903 1010 112 7904 7906
mp 7899 7902 7907
mp 7877 7898 7908
= 7882 568
imp 7910 89
all 7911
imp 7912 89
imp 5902 7913
imp 5537 7914
= 216 563
imp 7916 89
all 7917
imp 7918 89
* 51 17
+ 7920 1
= 7921 5846
imp 7922 89
all 7923
imp 7924 89
imp 108 7925
imp 7919 7926
all 7927
= 7921 148
imp 7929 89
all 7930
imp 7931 89
imp 108 7932
imp 493 7933
all 7934
all 7935
spec 157 51 1322
spec 7936 168 7937
spec 7928 112 7938
spec 7915 112 7939
spec 220 17 1322
mp 5533 7940 7941
mp 3895 7942 3897
mp 7873 7909 7943
mp 7850 7867 7944
mp 7843 7846 7945
mp 460 1322 7946
* 1 7836
+ 7948 127
* 7949 303
+ 7950 5
= 7838 7951
spec 7808 7949 1322
s 470
* 7954 7804
+ 364 7955
* 1 7804
+ 7957 364
* 7958 428
+ 7959 17
= 7956 7960
s 7018
* 846 512
+ 7963 5
* 7962 7964
+ 512 7965
* 1 7964
+ 7967 512
* 7968 847
+ 7969 5
= 7966 7970
all 7971
s 7037
* 3872 17
+ 7974 5
* 7973 7975
+ 17 7976
* 1 7975
+ 7978 17
* 7979 3873
+ 7980 5
= 7977 7981
all 7982
all 7983
spec 455 302 1322
spec 7984 127 7985
spec 7972 5 7986
spec 7961 1 7987
mp 7952 7953 7988
intro 7989
mp 7810 7947 7990
intro 7991
mp 7813 1322 7992
= 7080 7818
imp 7994 89
all 7995
imp 7996 89
= 690 6599
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 6597 8002
imp 8003 89
* 6593 1
= 8005 5
imp 8006 89
all 8007
imp 8008 89
+ 690 5
= 8010 6599
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 6597 8015
imp 8016 89
imp 8009 8017
imp 8004 8018
+ 7963 112
* 7752 8020
* 561 690
s 8022
= 169 8023
imp 8024 89
all 8025
imp 8026 89
* 1 8023
+ 8028 17
= 888 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 8027 8034
imp 8035 89
* 8023 1
= 8037 5
imp 8038 89
all 8039
imp 8040 89
+ 888 5
= 8042 8029
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8027 8047
imp 8048 89
imp 8041 8049
imp 8036 8050
all 8051
= 169 6284
imp 8053 89
all 8054
imp 8055 89
+ 6289 17
= 865 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8056 8062
imp 8063 89
* 6284 1
= 8065 5
imp 8066 89
all 8067
imp 8068 89
+ 865 5
= 8070 8057
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8056 8075
imp 8076 89
imp 8069 8077
imp 8064 8078
all 8079
all 8080
= 872 462
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 460 8086
imp 8087 89
+ 872 5
= 8089 462
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 460 8094
imp 8095 89
imp 474 8096
imp 8088 8097
all 8098
all 8099
all 8100
spec 488 512 1322
spec 8101 364 8102
spec 8081 5 8103
spec 8052 1 8104
spec 8019 8021 8105
mp 528 8106 1322
= 7080 7815
imp 8108 89
all 8109
imp 8110 89
* 1154 127
s 8112
= 8005 8113
imp 8114 89
all 8115
imp 8116 89
* 8113 5
= 8005 8118
imp 8119 89
all 8120
imp 8121 89
imp 8117 8122
= 8037 17
imp 8124 89
all 8125
imp 8126 89
= 8037 69
imp 8128 89
all 8129
imp 8130 89
imp 8127 8131
all 8132
spec 249 7749 1322
spec 8133 7752 8134
spec 8123 8020 8135
* 6 519
s 8137
* 8138 1
= 8139 8113
imp 8140 89
all 8141
imp 8142 89
imp 5160 8143
spec 8144 5 1322
mp 511 8145 1322
mp 8111 8136 8146
mp 7997 8107 8147
intro 8148
intro 8149
gen 8150
gen 8151
mp 7830 7993 8152
intro 8153
mp 7833 7839 8154
intro 8155
mp 7801 1322 8156
intro 8157
gen 8158
mp 7760 7783 8159
intro 8160
dne 8161
intro 8162
intro 8163
intro 8164
gen 8165
gen 8166
gen 8167
gen 8168
mp 552 7748 8169
intro 8170
mp 460 1322 1322
intro 8172
intro 8173
mp 468 1322 8174
intro 8175
dne 8176
mp 460 1322 8177
mp 466 1322 1322
intro 8179
intro 8180
mp 468 1322 8181
intro 8182
dne 8183
+ 512 17
= 8185 7784
imp 8186 89
all 8187
imp 8188 89
= 7018 17
imp 8190 89
all 8191
+ 519 112
+ 3878 127
= 8193 8194
imp 8195 89
all 8196
imp 8197 89
* 8 847
+ 8199 112
= 8185 8200
spec 8196 8 1322
* 18 3873
+ 8203 127
= 3495 8204
* 5 847
+ 8206 112
= 1 519
refl 512
law 8209
subst 8208 512 8207 1322 8210
* 17 3873
+ 8212 127
+ 8213 1
= 8214 8204
* 3873 5
= 1 8216
refl 7018
law 8218
subst 8217 7018 17 1322 8219
refl 17
law 8221
subst 769 17 7018 8220 8222
+ 8213 8216
= 8224 1
* 127 364
* 1 8226
* 5 8226
* 5 364
+ 8229 112
+ 8228 8230
+ 5 8231
+ 1450 8232
+ 8227 8233
+ 1 8234
= 1 8204
= 8204 1
+ 8228 8229
+ 5 8238
+ 1450 8239
+ 8227 8240
+ 1 8241
+ 8242 112
* 364 512
* 5 8244
* 5 512
* 17 8244
* 17 512
+ 8247 8248
+ 17 8249
+ 8246 8250
+ 8245 8251
+ 5 8252
+ 8253 127
= 8254 1
+ 8241 112
+ 1 8256
+ 8252 127
+ 5 8258
= 8259 8
= 8258 1
+ 8240 112
+ 8227 8262
+ 8251 127
+ 8245 8264
+ 8245 1
= 8265 8266
= 8264 1
+ 8239 112
+ 1450 8269
+ 8250 127
+ 8246 8271
+ 8246 1
= 8272 8273
= 8271 1
+ 8238 112
+ 5 8276
+ 8249 127
+ 17 8278
= 8279 25
+ 8249 1
+ 8248 1
+ 8247 8282
= 8281 8283
* 512 519
* 112 8285
+ 8286 5
+ 8287 1
+ 8286 8
= 8288 8289
all 8290
spec 23 8228 1322
spec 8291 8229 8292
spec 8284 112 8293
refl 8277
law 8295
subst 8280 8276 8231 8294 8296
+ 8250 1
+ 17 8281
= 8298 8299
+ 112 8
= 159 8301
all 8302
spec 23 5 1322
spec 8303 8238 8304
spec 8300 112 8305
subst 8275 8277 8232 8297 8306
refl 8270
law 8308
subst 8274 8269 8232 8307 8309
+ 8251 1
+ 8246 8298
= 8311 8312
* 17 519
+ 8314 5
+ 8315 1
+ 8314 8
= 8316 8317
all 8318
spec 23 1450 1322
spec 8319 8239 8320
spec 8313 112 8321
subst 8268 8270 8233 8310 8322
refl 8263
law 8324
subst 8267 8262 8233 8323 8325
+ 8252 1
+ 8245 8311
= 8327 8328
* 17 8285
+ 8330 5
+ 8331 1
+ 8330 8
= 8332 8333
all 8334
spec 23 8227 1322
spec 8335 8240 8336
spec 8329 112 8337
subst 8261 8263 8234 8326 8338
refl 8257
law 8340
subst 8260 8256 8234 8339 8341
+ 8253 1
+ 5 8327
= 8343 8344
spec 22 8241 3384
spec 8345 112 8346
subst 8255 8257 8235 8342 8347
= 8204 5715
= 8203 1
+ 8226 364
+ 51 8351
* 13 8352
+ 5 17
+ 8244 512
+ 51 8355
* 8354 8356
= 8357 1
+ 8227 1450
+ 1 8359
+ 8360 8239
+ 8245 8246
+ 5 8362
+ 8363 8250
= 8364 1
+ 8359 8239
+ 1 8366
+ 8362 8250
+ 5 8368
= 8369 8
+ 8362 1
+ 8245 8273
= 8371 8372
spec 8335 1450 8336
spec 8373 8239 8374
refl 8367
law 8376
subst 8370 8366 8241 8375 8377
+ 8363 1
+ 5 8371
= 8379 8380
spec 22 8359 3384
spec 8381 8239 8382
subst 8365 8367 8242 8378 8383
* 1 8352
* 5 8352
+ 8385 8386
* 5 8356
* 17 8356
+ 8388 8389
= 8390 1
+ 8360 8386
+ 8363 8389
= 8393 8379
= 8389 1
* 5 51
* 5 8351
+ 8396 8397
* 17 51
* 17 8355
+ 8399 8400
= 8401 1
+ 5 8397
+ 17 8400
= 8404 25
+ 8244 1
* 17 8406
+ 8247 70
= 8407 8408
* 112 8
+ 148 238
= 8410 8411
all 8412
spec 74 5 1322
spec 8413 8226 8414
spec 8409 364 8415
refl 8403
law 8417
subst 8405 8397 8238 8416 8418
+ 1 8400
= 8401 8420
spec 53 5 1322
refl 8398
law 8423
subst 8421 8396 5 8422 8424
subst 8402 8403 8239 8419 8425
* 17 216
+ 8399 70
= 8427 8428
spec 8413 51 8414
spec 8429 8351 8430
subst 8395 8398 8239 8426 8431
refl 8392
law 8433
subst 8394 8386 8239 8432 8434
+ 1 8389
= 8390 8436
= 8388 1
* 1 8351
+ 52 8439
* 5 8355
+ 8396 8441
= 8442 1
+ 1 8439
+ 5 8441
= 8445 8
* 5 8406
+ 8245 59
= 8447 8448
spec 74 1 1322
spec 73 8226 8450
spec 8449 364 8451
refl 8444
law 8453
subst 8446 8439 8359 8452 8454
+ 1 8441
= 8442 8456
spec 53 1 1322
refl 8440
law 8459
subst 8457 52 1 8458 8460
subst 8443 8444 8360 8455 8461
* 5 216
+ 8396 59
= 8463 8464
spec 73 51 8450
spec 8465 8351 8466
subst 8438 8440 8360 8462 8467
refl 8387
law 8469
subst 8437 8385 8360 8468 8470
subst 8391 8392 8361 8435 8471
* 8354 1
+ 59 70
= 8473 8474
spec 80 1 1322
spec 79 5 8476
spec 8475 8352 8477
subst 8358 8387 8361 8472 8478
subst 8358 8361 8242 8384 8479
* 13 847
* 8354 3873
= 8482 8473
= 3873 1
+ 8351 51
+ 8355 51
= 8486 1
+ 51 364
+ 8226 8488
+ 8244 216
+ 51 8406
= 8490 8491
+ 8285 8
+ 8285 1
+ 5 8494
= 8493 8495
all 8496
spec 34 8226 1322
spec 8497 51 8498
spec 8492 364 8499
+ 364 51
+ 8226 8501
+ 512 51
+ 8244 8503
= 8504 8406
+ 1 512
= 1511 8506
spec 15 364 1322
spec 8507 51 8508
refl 8502
law 8510
subst 8505 8501 8488 8509 8511
+ 8355 1
+ 8244 1511
= 8513 8514
+ 8285 5
+ 8516 1
= 8517 8493
all 8518
spec 23 8226 1322
spec 8519 364 8520
spec 8515 51 8521
subst 8487 8502 8489 8512 8522
subst 8487 8489 8352 8500 8523
s 8351
= 1 8486
+ 8351 0
s 8527
+ 8355 0
s 8529
= 8530 193
add0 8351
law 8532
refl 8528
law 8534
subst 8531 8527 8351 8533 8535
addS 8351 0
law 8537
subst 8487 8528 8525 8536 8538
refl 8485
law 8540
subst 8526 8485 8525 8539 8541
= 3873 193
= 3872 1
+ 51 127
* 8545 364
* 8488 512
= 8547 1
+ 364 8226
spec 8507 8226 8508
+ 816 8226
+ 2018 8244
+ 1 8244
= 8552 8553
spec 56 364 1322
refl 8551
law 8556
subst 8554 816 364 8555 8557
* 8488 1
+ 55 5176
= 8559 8560
+ 51 5
* 8562 1
+ 55 59
= 8563 8564
all 8565
spec 80 51 1322
spec 8566 127 8567
spec 8561 364 8568
subst 8548 8551 8549 8558 8569
subst 8548 8549 8351 8550 8570
= 3872 1503
= 563 1
+ 127 51
= 5586 5718
spec 15 127 1322
spec 8575 51 8576
= 1 8501
= 8501 1
+ 127 0
s 8580
+ 364 0
s 8582
= 8583 193
add0 127
law 8585
refl 8581
law 8587
subst 8584 8580 127 8586 8588
addS 127 0
law 8590
subst 8579 8581 561 8589 8591
refl 8574
law 8593
subst 8578 8574 561 8592 8594
subst 8573 8574 8545 8577 8595
refl 846
law 8597
subst 8572 561 8545 8596 8598
subst 8544 8546 8351 8571 8599
refl 847
law 8601
subst 8543 846 8351 8600 8602
subst 8484 8525 8485 8542 8603
subst 8484 8485 8352 8524 8604
refl 8481
law 8606
subst 8483 847 8352 8605 8607
= 8203 3878
spec 7730 1 7731
refl 8199
law 8611
subst 8609 8 13 8610 8612
subst 8350 8481 8353 8608 8613
subst 8350 8353 8242 8480 8614
refl 8200
law 8616
subst 8349 8199 8242 8615 8617
subst 8237 8243 8235 8348 8618
subst 8236 8200 8235 8619 8617
+ 8232 8360
+ 8248 127
+ 8247 8622
+ 17 8623
+ 8624 8363
= 8625 1
+ 1450 8231
+ 8227 8627
+ 1 8628
+ 5 8629
+ 8246 8623
+ 8245 8631
+ 5 8632
+ 17 8633
= 8634 1
+ 5 8628
+ 1 8636
+ 17 8632
+ 5 8638
= 8639 8
= 8638 1
+ 5 8627
+ 8227 8642
+ 17 8631
+ 8245 8644
= 8645 8266
+ 17 8273
+ 8246 25
= 8647 8648
+ 5 113
= 8301 8650
all 8651
spec 34 5 1322
spec 8652 1450 8653
spec 8649 8231 8654
refl 8643
law 8656
subst 8646 8642 8233 8655 8657
+ 17 8266
+ 8245 25
= 8659 8660
spec 8652 8227 8653
spec 8661 8627 8662
subst 8641 8643 8234 8658 8663
refl 8637
law 8665
subst 8640 8636 8234 8664 8666
spec 8652 1 8653
spec 32 8628 8668
subst 8635 8637 8235 8667 8669
+ 8231 8360
+ 5 8671
+ 8623 8363
+ 17 8673
= 8674 25
= 8673 1
+ 1450 8230
+ 8227 8677
+ 1 8678
+ 8228 8679
+ 8246 8622
+ 8245 8681
+ 5 8682
+ 8247 8683
= 8684 1
+ 8228 8678
+ 1 8686
+ 8247 8682
+ 5 8688
= 8689 8
= 8688 1
+ 8228 8677
+ 8227 8692
+ 8247 8681
+ 8245 8694
= 8695 8266
+ 8247 8273
+ 8247 1
+ 8246 8698
= 8697 8699
+ 8286 1
+ 5 8701
= 8289 8702
all 8703
spec 34 8228 1322
spec 8704 1450 8705
spec 8700 8230 8706
refl 8693
law 8708
subst 8696 8692 8627 8707 8709
+ 8247 8266
+ 8245 8698
= 8711 8712
spec 8704 8227 8705
spec 8713 8677 8714
subst 8691 8693 8628 8710 8715
refl 8687
law 8717
subst 8690 8686 8628 8716 8718
+ 8247 8
+ 5 8698
= 8720 8721
spec 8704 1 8705
spec 8722 8678 8723
subst 8685 8687 8629 8719 8724
+ 8230 8360
+ 8228 8726
+ 8622 8363
+ 8247 8728
= 8729 8698
= 8728 1
+ 1450 112
+ 8227 8732
+ 1 8733
+ 8229 8734
+ 8246 127
+ 8245 8736
+ 5 8737
+ 8248 8738
= 8739 1
+ 8229 8733
+ 1 8741
+ 8248 8737
+ 5 8743
= 8744 8
= 8743 1
+ 8229 8732
+ 8227 8747
+ 8248 8736
+ 8245 8749
= 8750 8266
+ 8248 8273
+ 8246 8282
= 8752 8753
* 112 519
+ 8755 8
+ 8755 1
+ 5 8757
= 8756 8758
all 8759
spec 34 8229 1322
spec 8760 1450 8761
spec 8754 112 8762
refl 8748
law 8764
subst 8751 8747 8677 8763 8765
+ 8248 8266
+ 8245 8282
= 8767 8768
spec 8760 8227 8761
spec 8769 8732 8770
subst 8746 8748 8678 8766 8771
refl 8742
law 8773
subst 8745 8741 8678 8772 8774
+ 8248 8
+ 5 8282
= 8776 8777
spec 8760 1 8761
spec 8778 8733 8779
subst 8740 8742 8679 8775 8780
+ 112 8360
+ 8229 8782
+ 127 8363
+ 8248 8784
= 8785 8282
= 8784 1
+ 112 8359
+ 1 8788
+ 127 8362
+ 5 8790
= 8791 8
= 8790 1
+ 112 1450
+ 8227 8794
+ 127 8246
+ 8245 8796
= 8797 8266
= 128 5715
spec 15 112 1322
spec 8799 1450 8800
refl 8795
law 8802
subst 8798 8794 8732 8801 8803
+ 127 8266
+ 8245 128
= 8805 8806
+ 364 8
+ 5 5586
= 8808 8809
all 8810
spec 34 112 1322
spec 8811 8227 8812
spec 8807 1450 8813
subst 8793 8795 8733 8804 8814
refl 8789
law 8816
subst 8792 8788 8733 8815 8817
+ 127 8
+ 5 128
= 8819 8820
spec 8811 1 8812
spec 8821 8359 8822
subst 8787 8789 8734 8818 8823
refl 8783
law 8825
subst 8786 8782 8734 8824 8826
+ 8622 1
+ 8248 128
= 8828 8829
+ 8755 5
+ 8831 1
= 8832 8756
all 8833
spec 23 8229 1322
spec 8834 112 8835
spec 8830 8360 8836
subst 8731 8783 8735 8827 8837
subst 8731 8735 8679 8781 8838
refl 8727
law 8840
subst 8730 8726 8679 8839 8841
+ 8623 1
+ 8247 8828
= 8843 8844
spec 8291 8230 8292
spec 8845 8360 8846
subst 8676 8727 8680 8842 8847
subst 8676 8680 8629 8725 8848
refl 8672
law 8850
subst 8675 8671 8629 8849 8851
+ 8624 1
+ 17 8843
= 8853 8854
spec 8303 8231 8304
spec 8855 8360 8856
subst 8626 8672 8630 8852 8857
subst 8626 8630 8235 8670 8858
+ 8232 7018
+ 8624 8216
= 8861 8853
= 8216 1
* 8352 1
* 8356 5
= 8865 1
* 8351 1
+ 55 8867
* 8355 5
+ 1042 8869
= 8870 1
+ 1 8867
+ 5 8869
= 8873 8
= 8869 1
* 8226 1
+ 8876 5176
* 8244 5
+ 8878 5363
= 8879 1
+ 8227 5176
+ 8245 5363
= 8882 8266
* 512 1
= 8884 1503
spec 66 364 1322
spec 8885 1 8886
refl 8881
law 8888
subst 8883 5176 1450 8887 8889
+ 1 5363
= 8879 8891
= 8878 1
* 127 1450
* 364 8246
= 8895 1
* 1397 364
* 8229 1
* 5 5176
= 8898 8899
spec 86 1 1322
spec 85 127 8901
spec 8900 364 8902
* 5135 364
* 5342 512
= 8905 1503
= 5176 1450
spec 66 127 1322
spec 8907 1 8908
refl 8904
law 8910
subst 8906 5135 1397 8909 8911
= 1 8905
* 5342 1
* 364 59
= 8914 8915
* 5363 1
* 512 59
= 8917 8918
all 8919
spec 86 127 1322
spec 8920 1 8921
spec 8916 364 8922
subst 8913 8904 8894 8923 8911
subst 8896 8904 8897 8912 8924
subst 8896 8897 8227 8903 8925
* 127 5176
* 364 5363
= 8928 5176
refl 8927
law 8930
subst 8929 5176 1450 8887 8931
* 8244 1
* 364 8884
= 8933 8934
spec 8920 364 8921
spec 8935 1 8936
subst 8893 8927 8894 8932 8937
subst 8893 8894 8227 8926 8938
refl 8877
law 8940
subst 8892 8876 8227 8939 8941
subst 8880 8881 8359 8890 8942
* 8355 1
+ 8933 8884
= 8944 8945
* 8516 1
* 8285 1
+ 8948 59
= 8947 8949
all 8950
spec 80 8226 1322
spec 8951 364 8952
spec 8946 1 8953
subst 8875 8877 8359 8943 8954
refl 8872
law 8956
subst 8874 8867 8359 8955 8957
+ 1 8869
= 8870 8959
refl 8868
law 8961
subst 8960 55 1 3792 8962
subst 8871 8872 8360 8958 8963
* 8356 1
+ 55 8944
= 8965 8966
spec 8566 8351 8567
spec 8967 1 8968
subst 8866 8868 8360 8964 8969
= 8216 64
subst 8971 847 8352 8605 8219
subst 8863 8864 8360 8970 8972
refl 8860
law 8974
subst 8862 7018 8360 8973 8975
+ 1 8216
= 8224 8977
= 8213 1
= 8213 5715
= 8212 1
= 8212 70
refl 8206
law 8983
subst 8982 847 8352 8605 8984
subst 8981 8386 8239 8432 8985
refl 8207
law 8987
subst 8980 8206 8239 8986 8988
subst 8979 8269 8232 8307 8989
+ 8207 7018
refl 8991
law 8992
subst 8978 8207 8232 8990 8993
subst 8225 8860 8621 8976 8994
subst 8225 8621 8235 8859 8995
subst 8225 8235 8200 8620 8996
subst 8215 7018 17 8223 8997
subst 8205 8207 512 8211 8998
mp 8201 8202 8999
intro 9000
mp 8198 1322 9001
intro 9002
gen 9003
mp 8192 1322 9004
intro 9005
dne 9006
mp 8189 1322 9007
intro 9008
gen 9009
mp 465 8184 9010
intro 9011
dne 9012
mp 479 8178 9013
intro 9014
intro 9015
intro 9016
gen 9017
gen 9018
gen 9019
gen 9020
gen 9021
mp 489 8171 9022
intro 9023
* 666 722
+ 112 9025
= 9026 1
* 5 112
* 1 9028
* 17 112
* 1 9030
* 112 112
* 17 9032
* 1 9033
+ 17 9030
+ 5 9035
+ 9034 9036
+ 9031 9037
+ 9029 9038
+ 64 9039
* 5 722
+ 9041 112
* 9042 561
+ 9043 17
= 1 9044
= 9044 1
+ 9034 9035
+ 9031 9047
+ 9029 9048
+ 64 9049
+ 9050 5
* 5 17
* 17 127
* 5 9053
* 112 127
* 5 9055
* 127 127
* 112 9057
* 5 9058
+ 112 9055
+ 9059 9060
+ 9056 9061
+ 9054 9062
+ 9052 9063
+ 9064 17
= 9065 1
+ 9049 5
+ 64 9067
+ 9063 17
+ 9052 9069
+ 9052 1
= 9070 9071
= 9069 1
+ 9048 5
+ 9029 9074
+ 9062 17
+ 9054 9076
+ 9054 1
= 9077 9078
= 9076 1
+ 9047 5
+ 9031 9081
+ 9061 17
+ 9056 9083
+ 9056 1
= 9084 9085
= 9083 1
+ 9035 5
+ 9034 9088
+ 9060 17
+ 9059 9090
+ 9059 1
= 9091 9092
= 9090 1
+ 5 9030
+ 17 9095
+ 112 25
+ 17 113
= 9097 9098
all 8821
spec 34 17 1322
spec 9100 5 9101
spec 9099 9030 9102
+ 9030 5
+ 17 9104
+ 9055 17
+ 112 9106
= 9107 113
+ 9055 1
+ 1 9055
= 9109 9110
spec 15 9030 1322
spec 9111 5 9112
refl 9105
law 9114
subst 9108 9104 9095 9113 9115
+ 9060 1
+ 112 9109
= 9117 9118
+ 5988 1
= 9120 8819
all 9121
spec 23 17 1322
spec 9122 9030 9123
spec 9119 5 9124
subst 9094 9105 9096 9116 9125
subst 9094 9096 9036 9103 9126
refl 9089
law 9128
subst 9093 9088 9036 9127 9129
+ 9061 1
+ 9059 9117
= 9131 9132
* 364 364
* 127 9134
* 17 9135
+ 9136 5
+ 9137 1
+ 9136 8
= 9138 9139
all 9140
spec 23 9034 1322
spec 9141 9035 9142
spec 9133 5 9143
subst 9087 9089 9037 9130 9144
refl 9082
law 9146
subst 9086 9081 9037 9145 9147
+ 9062 1
+ 9056 9131
= 9149 9150
* 17 8226
+ 9152 5
+ 9153 1
+ 9152 8
= 9154 9155
all 9156
spec 23 9031 1322
spec 9157 9047 9158
spec 9151 5 9159
subst 9080 9082 9038 9148 9160
refl 9075
law 9162
subst 9079 9074 9038 9161 9163
+ 9063 1
+ 9054 9149
= 9165 9166
* 112 364
* 17 9168
+ 9169 5
+ 9170 1
+ 9169 8
= 9171 9172
all 9173
spec 23 9029 1322
spec 9174 9048 9175
spec 9167 5 9176
subst 9073 9075 9039 9164 9177
refl 9068
law 9179
subst 9072 9067 9039 9178 9180
+ 9064 1
+ 9052 9165
= 9182 9183
+ 9104 1
+ 9030 8
= 9185 9186
all 9187
spec 23 64 1322
spec 9188 9049 9189
spec 9184 5 9190
subst 9066 9068 9040 9181 9191
= 9044 42
= 9043 1
+ 9031 17
+ 64 9195
+ 51 112
* 9196 9197
+ 9056 112
+ 9052 9199
* 9200 8545
= 9201 1
+ 64 9029
+ 9203 9048
+ 9052 9054
+ 9205 1
+ 9052 9078
= 9206 9207
spec 9188 9029 9189
spec 9208 9048 9209
* 64 9197
* 9195 9197
+ 9211 9212
* 9052 8545
* 9199 8545
+ 9214 9215
= 9216 1
+ 9203 9212
+ 9205 9215
= 9219 9206
= 9215 1
+ 9031 9034
+ 9222 9035
+ 9056 9059
+ 9224 1
+ 9056 9092
= 9225 9226
spec 9157 9034 9158
spec 9227 9035 9228
* 9031 9197
* 17 9197
+ 9230 9231
* 9056 8545
* 112 8545
+ 9233 9234
= 9235 1
+ 9222 9231
+ 9224 9234
= 9238 9225
= 9234 1
+ 8399 9030
* 112 51
+ 9242 9055
= 9243 9110
spec 53 17 1322
refl 9241
law 9246
subst 9244 8399 17 9245 9247
* 112 216
+ 9242 238
= 9249 9250
* 127 8
+ 731 5135
= 9252 9253
all 9254
spec 74 17 1322
spec 9255 51 9256
spec 9251 112 9257
subst 9240 9241 9035 9248 9258
refl 9237
law 9260
subst 9239 9231 9035 9259 9261
+ 1 9234
= 9235 9263
= 9233 1
* 9031 51
* 9031 112
+ 9266 9267
* 9056 51
* 9056 127
+ 9269 9270
= 9271 1
+ 9031 9267
+ 9056 9270
= 9274 9085
= 9270 1
* 9030 112
* 1 9277
* 9055 127
* 5 9279
= 9280 59
* 9055 1
* 112 5135
= 9282 9283
* 731 1
* 127 59
= 9285 9286
all 9287
spec 86 17 1322
spec 9288 112 9289
spec 9284 112 9290
refl 9278
law 9292
subst 9281 9277 9033 9291 9293
* 9056 1
* 5 9282
= 9295 9296
spec 85 9030 8901
spec 9297 112 9298
subst 9276 9278 9034 9294 9299
refl 9273
law 9301
subst 9275 9267 9034 9300 9302
+ 1 9270
= 9271 9304
spec 53 9031 1322
refl 9268
law 9307
subst 9305 9266 9031 9306 9308
subst 9272 9273 9222 9303 9309
* 9056 216
+ 9269 9295
= 9311 9312
* 9152 8
* 9152 5
* 9152 1
+ 9315 9316
= 9314 9317
all 9318
spec 74 9031 1322
spec 9319 51 9320
spec 9313 112 9321
subst 9265 9268 9222 9310 9322
refl 9232
law 9324
subst 9264 9230 9222 9323 9325
subst 9236 9237 9223 9262 9326
* 9199 1
+ 9295 238
= 9328 9329
* 9153 1
+ 9316 59
= 9331 9332
all 9333
spec 80 9031 1322
spec 9334 17 9335
spec 9330 9197 9336
subst 9221 9232 9223 9327 9337
subst 9221 9223 9048 9229 9338
refl 9218
law 9340
subst 9220 9212 9048 9339 9341
+ 1 9215
= 9216 9343
= 9214 1
* 64 51
* 64 112
+ 9346 9347
* 9052 51
* 9052 127
+ 9349 9350
= 9351 1
+ 64 9347
+ 9052 9350
= 9354 9071
* 9052 1
* 5 70
= 9356 9357
spec 85 5 8901
spec 9358 112 9359
refl 9353
law 9361
subst 9355 9347 9029 9360 9362
+ 1 9350
= 9351 9364
spec 53 64 1322
refl 9348
law 9367
subst 9365 9346 64 9366 9368
subst 9352 9353 9203 9363 9369
* 9052 216
+ 9349 9356
= 9371 9372
* 9030 8
* 9030 5
* 9030 1
+ 9375 9376
= 9374 9377
all 9378
spec 74 64 1322
spec 9379 51 9380
spec 9373 112 9381
subst 9345 9348 9203 9370 9382
refl 9213
law 9384
subst 9344 9211 9203 9383 9385
subst 9217 9218 9204 9342 9386
* 9200 1
+ 9356 9328
= 9388 9389
* 9104 1
+ 9376 59
= 9391 9392
all 9393
spec 80 64 1322
spec 9394 9195 9395
spec 9390 9197 9396
subst 9202 9213 9204 9387 9397
subst 9202 9204 9050 9210 9398
* 9196 283
* 9200 561
= 9401 9388
= 561 1
+ 112 51
spec 8799 51 8800
= 1 8574
= 8574 1
+ 112 0
s 9408
= 8581 193
add0 112
law 9411
refl 9409
law 9413
subst 9410 9408 112 9412 9414
addS 112 0
law 9416
subst 9407 9409 283 9415 9417
refl 9404
law 9419
subst 9406 9404 283 9418 9420
subst 9403 9404 9197 9405 9421
refl 9400
law 9423
subst 9402 283 9197 9422 9424
* 1 561
= 9043 9426
= 9042 1
+ 64 9031
+ 9429 17
+ 9052 9056
+ 9431 1
+ 9052 9085
= 9432 9433
spec 9188 9031 9189
spec 9434 17 9435
= 9042 3495
= 9041 1
* 1 9095
* 5 25
+ 9052 59
= 9440 9441
spec 73 5 8450
spec 9442 9030 9443
= 9041 59
= 722 1
= 722 42
= 5135 1397
spec 66 112 1322
spec 9448 17 9449
refl 445
law 9451
subst 9447 348 9030 9450 9452
subst 9446 9104 9095 9113 9453
refl 448
law 9455
subst 9445 445 9095 9454 9456
subst 9438 9439 9429 9444 9457
refl 449
law 9459
subst 9437 448 9429 9458 9460
subst 9428 9430 9196 9436 9461
refl 450
law 9463
subst 9427 449 9196 9462 9464
subst 9194 9400 9198 9425 9465
subst 9194 9198 9050 9399 9466
refl 451
law 9468
subst 9193 450 9050 9467 9469
subst 9046 9051 9040 9192 9470
subst 9045 451 9040 9471 9469
+ 9034 9095
+ 9031 9473
+ 9029 9474
+ 64 9475
+ 17 9476
+ 17 9055
+ 9059 9478
+ 9056 9479
+ 9054 9480
+ 9052 9481
+ 112 9482
= 9483 1
+ 17 9475
+ 64 9485
+ 112 9481
+ 9052 9487
= 9488 9071
= 9487 1
+ 17 9474
+ 9029 9491
+ 112 9480
+ 9054 9493
= 9494 9078
= 9493 1
+ 17 9473
+ 9031 9497
+ 112 9479
+ 9056 9499
= 9500 9085
= 9499 1
+ 9034 9096
+ 112 9478
+ 9059 9504
= 9505 9092
refl 9503
law 9507
subst 9506 9096 9036 9103 9508
+ 112 9092
+ 9059 113
= 9510 9511
spec 9100 9034 9101
spec 9512 9095 9513
subst 9502 9503 9037 9509 9514
refl 9498
law 9516
subst 9501 9497 9037 9515 9517
+ 112 9085
+ 9056 113
= 9519 9520
spec 9100 9031 9101
spec 9521 9473 9522
subst 9496 9498 9038 9518 9523
refl 9492
law 9525
subst 9495 9491 9038 9524 9526
+ 112 9078
+ 9054 113
= 9528 9529
spec 9100 9029 9101
spec 9530 9474 9531
subst 9490 9492 9039 9527 9532
refl 9486
law 9534
subst 9489 9485 9039 9533 9535
+ 112 9071
+ 9052 113
= 9537 9538
spec 9100 64 9101
spec 9539 9475 9540
subst 9484 9486 9040 9536 9541
= 9026 113
= 9025 1
+ 1 1291
+ 51 9545
* 9546 9095
* 5 127
+ 5 9548
+ 51 9549
* 9550 9478
= 9551 1
+ 9029 9222
+ 64 9553
+ 9095 9554
+ 9054 9224
+ 9052 9556
+ 9478 9557
= 9558 1
+ 9034 9030
+ 9031 9560
+ 9029 9561
+ 64 9562
+ 5 9563
+ 9059 9055
+ 9056 9565
+ 9054 9566
+ 9052 9567
+ 17 9568
= 9569 1
+ 5 9562
+ 64 9571
+ 17 9567
+ 9052 9573
= 9574 9071
= 9573 1
+ 5 9561
+ 9029 9577
+ 17 9566
+ 9054 9579
= 9580 9078
= 9579 1
+ 5 9560
+ 9031 9583
+ 17 9565
+ 9056 9585
= 9586 9085
+ 17 9092
+ 9059 25
= 9588 9589
spec 8652 9034 8653
spec 9590 9030 9591
refl 9584
law 9593
subst 9587 9583 9473 9592 9594
+ 17 9085
+ 9056 25
= 9596 9597
spec 8652 9031 8653
spec 9598 9560 9599
subst 9582 9584 9474 9595 9600
refl 9578
law 9602
subst 9581 9577 9474 9601 9603
+ 17 9078
+ 9054 25
= 9605 9606
spec 8652 9029 8653
spec 9607 9561 9608
subst 9576 9578 9475 9604 9609
refl 9572
law 9611
subst 9575 9571 9475 9610 9612
+ 17 9071
+ 9052 25
= 9614 9615
spec 8652 64 8653
spec 9616 9562 9617
subst 9570 9572 9476 9613 9618
+ 9030 9554
+ 5 9620
+ 9055 9557
+ 17 9622
= 9623 25
= 9622 1
+ 9030 9553
+ 64 9626
+ 9055 9556
+ 9052 9628
= 9629 9071
= 9628 1
+ 9030 9222
+ 9029 9632
+ 9055 9224
+ 9054 9634
= 9635 9078
= 9634 1
+ 9030 9034
+ 9031 9638
+ 9055 9059
+ 9056 9640
= 9641 9085
spec 9111 9034 9112
refl 9639
law 9644
subst 9642 9638 9560 9643 9645
+ 9055 9085
+ 9056 9109
= 9647 9648
+ 8226 8
+ 8226 1
+ 5 9651
= 9650 9652
all 9653
spec 34 9030 1322
spec 9654 9031 9655
spec 9649 9034 9656
subst 9637 9639 9561 9646 9657
refl 9633
law 9659
subst 9636 9632 9561 9658 9660
+ 9055 9078
+ 9054 9109
= 9662 9663
spec 9654 9029 9655
spec 9664 9222 9665
subst 9631 9633 9562 9661 9666
refl 9627
law 9668
subst 9630 9626 9562 9667 9669
+ 9055 9071
+ 9052 9109
= 9671 9672
spec 9654 64 9655
spec 9673 9553 9674
subst 9625 9627 9563 9670 9675
refl 9621
law 9677
subst 9624 9620 9563 9676 9678
+ 9478 1
+ 17 9109
= 9680 9681
spec 8303 9030 8304
spec 9682 9554 9683
subst 9559 9621 9564 9679 9684
subst 9559 9564 9476 9619 9685
* 51 9095
* 9545 9095
+ 9687 9688
* 51 9478
* 9549 9478
+ 9690 9691
= 9692 1
+ 9095 9688
+ 9478 9691
= 9695 9680
= 9691 1
+ 9029 9034
+ 9429 9698
+ 9054 9059
+ 9431 9700
= 9701 1
+ 9031 9698
+ 64 9703
+ 9056 9700
+ 9052 9705
= 9706 9071
+ 9056 9078
+ 9054 9085
= 9708 9709
+ 9152 1
+ 5 9711
= 9155 9712
all 9713
spec 34 9031 1322
spec 9714 9029 9715
spec 9710 9034 9716
refl 9704
law 9718
subst 9707 9703 9553 9717 9719
spec 9434 9698 9435
subst 9702 9704 9554 9720 9721
* 1291 9095
+ 9439 9723
* 5 9478
* 9548 9478
+ 9725 9726
= 9727 1
+ 9429 9723
+ 9431 9726
= 9730 9432
= 9726 1
* 1291 5
* 1291 9030
+ 9733 9734
* 9548 17
* 9548 9055
+ 9736 9737
= 9738 1
+ 9029 9734
+ 9054 9737
= 9741 9078
= 9737 1
* 112 9030
* 1 9744
* 127 9055
* 5 9746
= 9747 59
= 9746 1
* 348 112
* 721 127
= 9751 1397
refl 9750
law 9753
subst 9752 348 9030 9450 9754
= 1 9751
* 721 1
* 127 238
= 9757 9758
all 8916
spec 86 112 1322
spec 9760 17 9761
spec 9759 112 9762
subst 9756 9750 9744 9763 9754
subst 9749 9750 9277 9755 9764
subst 9749 9277 9033 9291 9765
refl 9745
law 9767
subst 9748 9744 9033 9766 9768
* 9548 1
* 5 5135
= 9770 9771
spec 85 112 8901
spec 9772 9030 9773
subst 9743 9745 9034 9769 9774
refl 9740
law 9776
subst 9742 9734 9034 9775 9777
+ 1 9737
= 9738 9779
= 9736 1
* 1 148
* 5 146
= 9783 59
spec 9448 5 9449
refl 9782
law 9786
subst 9784 148 9028 9785 9787
spec 9772 5 9773
subst 9781 9782 9029 9788 9789
refl 9735
law 9791
subst 9780 9733 9029 9790 9792
subst 9739 9740 9698 9778 9793
* 9548 25
+ 9736 9770
= 9795 9796
* 17 364
* 9798 8
* 9798 5
* 9798 1
+ 9800 9801
= 9799 9802
all 9803
spec 74 1291 1322
spec 9804 5 9805
spec 9797 9030 9806
subst 9732 9735 9698 9794 9807
refl 9729
law 9809
subst 9731 9723 9698 9808 9810
+ 1 9726
= 9727 9812
refl 9724
law 9814
subst 9813 9439 9429 9444 9815
subst 9728 9729 9699 9811 9816
* 9549 1
+ 59 9770
= 9818 9819
spec 79 1291 8476
spec 9820 9095 9821
subst 9697 9724 9699 9817 9822
subst 9697 9699 9554 9722 9823
refl 9694
law 9825
subst 9696 9688 9554 9824 9826
+ 1 9691
= 9692 9828
= 9690 1
* 51 9030
+ 1042 9831
* 51 9055
+ 7920 9833
= 9834 1
+ 5 9831
+ 17 9833
= 9837 25
spec 56 9030 1322
refl 9836
law 9840
subst 9838 9831 9030 9839 9841
+ 1 9833
= 9834 9843
spec 56 5 1322
refl 9832
law 9846
subst 9844 1042 5 9845 9847
subst 9835 9836 9095 9842 9848
* 51 25
+ 7920 55
= 9850 9851
* 51 8
+ 1042 55
= 9853 9854
all 9855
spec 74 51 1322
spec 9856 5 9857
spec 9852 9030 9858
subst 9830 9832 9095 9849 9859
refl 9689
law 9861
subst 9829 9687 9095 9860 9862
subst 9693 9694 9555 9827 9863
* 9550 1
+ 55 9818
= 9865 9866
spec 8566 9545 8567
spec 9867 9095 9868
subst 9552 9689 9555 9864 9869
subst 9552 9555 9476 9686 9870
* 9546 445
* 9550 722
= 9873 9865
refl 9872
law 9875
subst 9874 445 9095 9454 9876
* 1 722
= 9025 9878
= 666 1
+ 9545 51
+ 9549 51
= 9882 1
+ 51 1291
+ 1 9884
+ 5 216
+ 51 8
= 9886 9887
spec 34 1 1322
spec 33 51 9889
spec 9888 1291 9890
+ 1291 51
+ 1 9892
+ 9548 51
+ 5 9894
= 9895 8
+ 9548 1
+ 1 9548
= 9897 9898
spec 15 1291 1322
spec 9899 51 9900
refl 9893
law 9902
subst 9896 9892 9884 9901 9903
+ 9549 1
+ 5 9897
= 9905 9906
spec 22 1291 3384
spec 9907 51 9908
subst 9883 9893 9885 9904 9909
subst 9883 9885 9546 9891 9910
s 9545
= 1 9882
+ 9545 0
s 9914
+ 9549 0
s 9916
= 9917 193
add0 9545
law 9919
refl 9915
law 9921
subst 9918 9914 9545 9920 9922
addS 9545 0
law 9924
subst 9883 9915 9912 9923 9925
refl 9881
law 9927
subst 9913 9881 9912 9926 9928
= 666 193
= 568 1
* 9197 1
* 8545 5
= 9933 1
+ 55 238
+ 1042 731
= 9936 1
+ 1 238
+ 5 731
= 9939 8
spec 9448 1 9449
refl 9938
law 9942
subst 9940 238 1291 9941 9943
+ 1 731
= 9936 9945
refl 9935
law 9947
subst 9946 55 1 3792 9948
subst 9937 9938 9545 9944 9949
* 8545 1
+ 55 5135
= 9951 9952
spec 8566 112 8567
spec 9953 1 9954
subst 9934 9935 9545 9950 9955
= 568 64
refl 288
law 9958
subst 9957 283 9197 9422 9959
subst 9931 9932 9545 9956 9960
refl 444
law 9962
subst 9930 288 9545 9961 9963
subst 9880 9912 9881 9929 9964
subst 9880 9881 9546 9911 9965
refl 446
law 9967
subst 9879 444 9546 9966 9968
subst 9544 9872 9547 9877 9969
subst 9544 9547 9476 9871 9970
refl 447
law 9972
subst 9543 446 9476 9971 9973
subst 9027 9477 9040 9542 9974
subst 9027 9040 451 9472 9975
gen 9976
gen 9977
gen 9978
gen 9979
mp 456 9024 9980
intro 9981
imp 423 7756
all 9983
imp 9984 89
all 9985
imp 9986 89
imp 204 9987
all 9988
spec 9988 1 1322
spec 92 1 1322
mp 92 9990 9991
intro 9992
imp 287 7756
all 9994
imp 9995 89
all 9996
imp 9997 89
imp 379 9998
imp 9988 9999
all 10000
= 7 0
imp 10002 89
all 10003
imp 10004 89
imp 10005 434
all 10006
imp 10007 89
all 10008
imp 10009 89
imp 97 10010
ind 9988
s 5608
* 10013 1
* 303 0
s 10015
= 10014 10016
imp 10017 89
all 10018
imp 10019 89
imp 10005 10020
all 10021
spec 10008 0 1322
spec 181 1 1322
imp 97 186
imp 6421 10025
= 665 17
imp 10027 89
all 10028
imp 10029 89
imp 108 5760
imp 10030 10031
all 10032
spec 125 193 1322
spec 10033 0 10034
spec 10026 1 10035
mp 10005 10036 1322
spec 97 1 1322
mp 97 10037 10038
mp 180 10024 10039
intro 10040
dne 10041
intro 10042
gen 10043
mp 10022 10023 10044
intro 10045
intro 10046
mp 10011 10012 10047
spec 3823 5 3825
mp 102 10049 3827
mp 379 10050 1322
mp 204 1322 10051
= 7 561
imp 10053 89
all 10054
imp 10055 89
* 3873 17
s 10057
= 7766 10058
imp 10059 89
all 10060
imp 10061 89
imp 10056 10062
all 10063
imp 10064 89
all 10065
imp 10066 89
* 384 5
= 10068 7962
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
= 169 112
imp 10075 89
all 10076
imp 10077 89
= 113 112
imp 10079 89
all 10080
imp 10081 89
* 514 5
= 10083 7973
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 756 10090
imp 3895 10091
imp 6541 10092
imp 5154 10093
imp 5598 6588
imp 229 10095
all 10096
* 685 5
s 8005
= 10098 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 379 10106
imp 6673 10107
imp 10097 10108
imp 6584 10109
all 10110
= 216 519
imp 10112 89
all 10113
imp 10114 89
= 59 690
imp 10116 89
all 10117
imp 10118 89
imp 363 10119
imp 229 10120
all 10121
* 5866 5
* 883 1
s 10124
= 10123 10125
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 379 10132
imp 375 10133
imp 10122 10134
imp 10115 10135
all 10136
all 10137
spec 400 112 1322
spec 10138 17 10139
spec 10111 17 10140
spec 10094 5 10141
mp 359 10142 1322
mp 371 10143 1322
spec 92 17 1322
mp 10082 10144 10145
mp 10078 10146 1322
= 7 563
imp 10148 89
all 10149
imp 10150 89
* 1154 17
s 10152
= 8139 10153
imp 10154 89
all 10155
imp 10156 89
imp 10151 10157
all 10158
imp 10159 89
all 10160
imp 10161 89
= 7 1122
imp 10163 89
all 10164
imp 10165 89
* 6818 1
* 1383 17
s 10168
= 10167 10169
imp 10170 89
all 10171
imp 10172 89
imp 10166 10173
all 10174
imp 10175 89
all 10176
imp 10177 89
* 127 10153
+ 10179 17
* 1154 10180
s 10181
= 8139 10182
imp 10183 89
all 10184
imp 10185 89
imp 10151 10186
all 10187
* 17 7962
+ 10189 1
spec 10176 10190 1322
* 5866 1
= 10192 5
imp 10193 89
all 10194
imp 10195 89
s 8216
* 7815 10197
* 112 10197
+ 10199 5
* 3873 10200
s 10201
= 1 10182
* 1154 1
s 10204
* 127 10205
+ 10206 1
* 1154 10207
s 10208
* 8113 10205
= 10209 10210
* 1383 1
s 10212
* 5 10213
+ 10214 1
* 1383 10215
s 10216
* 1383 5
s 10218
* 10219 10213
= 10217 10220
all 10221
spec 411 3873 1322
spec 10222 112 10223
spec 10211 5 10224
refl 10202
law 10226
subst 10203 10202 10198 10225 10227
imp 3194 89
* 8113 10153
= 8139 10230
imp 10231 89
all 10232
imp 10233 89
* 1383 364
s 10235
= 10192 10236
imp 10237 89
all 10238
imp 10239 89
* 10236 5
= 10192 10241
imp 10242 89
all 10243
imp 10244 89
imp 10240 10245
= 8065 17
imp 10247 89
all 10248
imp 10249 89
= 8065 69
imp 10251 89
all 10252
imp 10253 89
imp 10250 10254
all 10255
* 193 512
s 10257
spec 249 10258 1322
spec 10256 7815 10259
spec 10246 10197 10260
= 10167 10236
imp 10262 89
all 10263
imp 10264 89
imp 5160 10265
spec 10266 1 1322
spec 209 127 7704
spec 252 1 1322
spec 251 127 10269
mp 10151 10270 1322
mp 3850 10268 10271
mp 10229 10272 1322
mp 730 10267 10273
mp 8143 10261 10274
mp 10234 1322 10275
intro 10276
* 1383 112
s 10278
* 10236 10279
= 10167 10280
imp 10281 89
all 10282
imp 10283 89
subst 1066 1 127 1322 4063
* 1122 690
s 10286
* 10287 1
= 10288 5
imp 10289 89
all 10290
imp 10291 89
* 10197 7815
= 1 10230
* 8113 1
* 1 8113
= 10295 10296
spec 66 7815 1322
spec 10297 10197 10298
refl 10198
law 10300
subst 10294 10198 10293 10299 10301
* 563 519
s 10303
* 10304 1
= 10305 10153
imp 10306 89
all 10307
imp 10308 89
= 10288 10279
imp 10310 89
all 10311
imp 10312 89
* 10279 5
= 10288 10314
imp 10315 89
all 10316
imp 10317 89
imp 10313 10318
* 1351 888
s 10320
* 10321 1
= 10322 17
imp 10323 89
all 10324
imp 10325 89
= 10322 69
imp 10327 89
all 10328
imp 10329 89
imp 10326 10330
all 10331
* 561 512
s 10333
spec 249 10334 1322
spec 10332 10197 10335
spec 10319 7815 10336
* 10334 17
= 10338 10197
spec 10307 17 1322
mp 10339 10340 1322
intro 10341
mp 10309 10337 10342
subst 10292 10293 10198 10302 10343
subst 10284 127 1 10285 10344
mp 10234 1322 10345
intro 10346
mp 10229 10277 10347
intro 10348
dne 10349
subst 10196 10198 10202 10228 10350
intro 10351
gen 10352
mp 10188 10191 10353
intro 10354
mp 10178 1322 10355
intro 10356
gen 10357
mp 10071 1322 10358
intro 10359
dne 10360
mp 10162 1322 10361
intro 10362
gen 10363
mp 10074 10147 10364
intro 10365
dne 10366
mp 10067 1322 10367
intro 10368
gen 10369
mp 9986 10052 10370
intro 10371
dne 10372
intro 10373
intro 10374
gen 10375
mp 10001 10048 10376
mp 9989 9993 10377
intro 10378
intro 10379
gen 10380
gen 10381
mp 443 9982 10382
intro 10383
s 148
* 17 10385
+ 10386 5
* 112 10387
s 10388
= 10389 1
* 17 17
* 5 10391
* 1 10392
+ 5273 9052
+ 10393 10394
+ 51 10395
s 348
* 10397 10385
= 1 10398
= 10398 1
+ 51 9052
+ 51 5273
* 10401 10402
+ 51 9030
+ 51 9028
* 10404 10405
= 10406 1
+ 10393 9052
+ 10402 10408
* 5 9033
+ 10410 9030
+ 10405 10411
= 10412 1
+ 5273 10408
+ 51 10414
+ 9028 10411
+ 51 10416
= 10417 216
+ 10410 1
+ 9028 10419
+ 9028 1
+ 10410 10421
= 10420 10422
+ 9053 8
+ 9053 1
+ 5 10425
= 10424 10426
all 10427
spec 34 5273 1322
spec 10428 10393 10429
spec 10423 9052 10430
refl 10415
law 10432
subst 10418 10414 10395 10431 10433
+ 10405 1
+ 51 10421
= 10435 10436
+ 8562 1
= 10438 9887
all 10439
spec 23 51 1322
spec 10440 5273 10441
spec 10437 10408 10442
subst 10413 10415 10396 10434 10443
* 51 10402
* 9052 10402
+ 10445 10446
* 51 10405
* 9030 10405
+ 10448 10449
= 10450 1
+ 10402 10446
+ 10405 10449
= 10453 10435
= 10449 1
+ 9052 10393
+ 9030 1
+ 1 9030
= 10457 10458
spec 15 9052 1322
spec 10459 10393 10460
* 9052 5273
+ 9349 10462
* 9030 51
* 9030 9028
+ 10464 10465
= 10466 1
+ 9052 10462
+ 9030 10465
= 10469 10457
= 10465 1
* 1 10391
* 5 10472
* 5 9032
* 17 10474
= 10475 1
* 64 10391
spec 9358 10391 9359
* 59 10391
* 69 9032
* 1 9032
= 10480 10481
= 70 5273
spec 66 5 1322
spec 10483 1 10484
refl 10479
law 10486
subst 10482 59 64 10485 10487
= 1 10480
spec 3409 1 3410
spec 84 10391 10490
subst 10489 10479 10473 10491 10487
subst 10476 10479 10477 10488 10492
subst 10476 10477 10393 10478 10493
* 17 5273
* 5 10495
* 112 9028
* 17 10497
= 10498 70
= 10497 1
* 5273 17
* 9028 1
* 5 238
= 10502 10503
spec 85 17 8901
spec 10504 17 10505
* 70 17
* 148 112
= 10508 1291
= 238 1291
spec 66 17 1322
spec 10510 1 10511
refl 10507
law 10513
subst 10509 70 5273 10512 10514
= 1 10508
spec 9288 1 9289
spec 3408 17 10517
subst 10516 10507 10495 10518 10514
subst 10500 10507 10501 10515 10519
subst 10500 10501 10472 10506 10520
refl 10496
law 10522
subst 10499 10495 10472 10521 10523
* 17 238
= 9376 10525
spec 3409 17 3410
spec 10526 5273 10527
subst 10471 10496 10473 10524 10528
subst 10471 10473 10393 10494 10529
refl 10468
law 10531
subst 10470 10462 10393 10530 10532
+ 1 10465
= 10466 10534
spec 53 9052 1322
refl 10463
law 10537
subst 10535 9349 9052 10536 10538
subst 10467 10468 10456 10533 10539
* 9030 216
+ 10464 9376
= 10541 10542
* 9055 8
* 9055 5
+ 10545 9282
= 10544 10546
all 10547
spec 74 9052 1322
spec 10548 51 10549
spec 10543 5273 10550
subst 10455 10463 10456 10540 10551
subst 10455 10456 10408 10461 10552
refl 10452
law 10554
subst 10454 10446 10408 10553 10555
+ 1 10449
= 10450 10557
= 10448 1
* 51 51
* 51 5273
+ 10560 10561
* 51 9028
+ 10560 10563
= 10564 1
+ 51 10561
+ 51 10563
= 10567 216
spec 56 5273 1322
refl 10566
law 10570
subst 10568 10561 5273 10569 10571
+ 1 10563
= 10564 10573
spec 56 51 1322
refl 10562
law 10576
subst 10574 10560 51 10575 10577
subst 10565 10566 10402 10572 10578
* 51 216
+ 10560 55
= 10580 10581
spec 9856 51 9857
spec 10582 5273 10583
subst 10559 10562 10402 10579 10584
refl 10447
law 10586
subst 10558 10445 10402 10585 10587
subst 10451 10452 10409 10556 10588
* 10404 1
+ 55 9376
= 10590 10591
spec 8566 9052 8567
spec 10592 10402 10593
subst 10407 10447 10409 10589 10594
subst 10407 10409 10396 10444 10595
* 10401 402
* 10404 10385
= 10598 10590
= 10385 1
+ 5273 51
+ 1 9028
= 10421 10602
spec 15 5273 1322
spec 10603 51 10604
s 5273
+ 9028 51
= 1 10607
= 10607 1
+ 5273 0
s 10610
+ 9028 0
s 10612
= 10613 193
add0 5273
law 10615
refl 10611
law 10617
subst 10614 10610 5273 10616 10618
addS 5273 0
law 10620
subst 10609 10611 10606 10619 10621
refl 10601
law 10623
subst 10608 10601 10606 10622 10624
= 10385 193
refl 402
law 10627
subst 10626 70 5273 10512 10628
subst 10600 10606 10601 10625 10629
subst 10600 10601 10402 10605 10630
refl 10597
law 10632
subst 10599 402 10402 10631 10633
* 1 10385
= 10398 10635
= 10397 1
+ 9052 51
spec 10459 51 10460
s 9052
+ 9030 51
= 1 10641
= 10641 1
+ 9052 0
s 10644
+ 9030 0
s 10646
= 10647 193
add0 9052
law 10649
refl 10645
law 10651
subst 10648 10644 9052 10650 10652
addS 9052 0
law 10654
subst 10643 10645 10640 10653 10655
refl 10638
law 10657
subst 10642 10638 10640 10656 10658
= 10397 193
spec 10510 5 10511
refl 407
law 10662
subst 10660 69 9052 10661 10663
subst 10637 10640 10638 10659 10664
subst 10637 10638 10401 10639 10665
refl 408
law 10667
subst 10636 407 10401 10666 10668
subst 10400 10597 10403 10634 10669
subst 10400 10403 10396 10596 10670
subst 10399 408 10396 10671 10668
+ 10395 51
+ 9028 9030
+ 10410 10674
+ 10675 51
= 10676 1
+ 51 10394
+ 10393 10678
+ 10410 216
+ 51 10419
= 10680 10681
* 17 9058
+ 10683 8
+ 10683 1
+ 5 10685
= 10684 10686
all 10687
spec 34 10393 1322
spec 10688 51 10689
spec 10682 10394 10690
+ 10394 51
+ 10393 10692
+ 10674 51
+ 10410 10694
= 10695 10419
= 10694 1
+ 5273 10401
+ 9028 216
= 10699 10436
spec 10428 51 10429
spec 10700 9052 10701
+ 5273 10638
+ 9028 10641
= 10704 10421
refl 10703
law 10706
subst 10705 10638 10401 10639 10707
+ 10674 1
+ 9028 10457
= 10709 10710
+ 9053 5
+ 10712 1
= 10713 10424
all 10714
spec 23 5273 1322
spec 10715 9052 10716
spec 10711 51 10717
subst 10697 10703 10698 10708 10718
subst 10697 10698 10678 10702 10719
refl 10693
law 10721
subst 10696 10692 10678 10720 10722
+ 10675 1
+ 10410 10709
= 10724 10725
+ 10683 5
+ 10727 1
= 10728 10684
all 10729
spec 23 10393 1322
spec 10730 10394 10731
spec 10726 51 10732
subst 10677 10693 10679 10723 10733
subst 10677 10679 10396 10691 10734
s 10395
= 1 10676
+ 10395 0
s 10738
+ 10675 0
s 10740
= 10741 193
add0 10395
law 10743
refl 10739
law 10745
subst 10742 10738 10395 10744 10746
addS 10395 0
law 10748
subst 10677 10739 10736 10747 10749
refl 10673
law 10751
subst 10737 10673 10736 10750 10752
= 10389 193
= 10388 1
* 1 9052
+ 10756 5
+ 1 10757
* 17 10758
* 5 9030
+ 10760 17
+ 5 10761
* 112 10762
= 10763 1
* 17 10757
+ 70 10765
* 112 10761
+ 148 10767
= 10768 1
+ 5273 10765
+ 9028 10767
= 10771 10421
= 10767 1
* 17 10756
+ 10774 69
* 112 10760
+ 10776 348
= 10777 1
+ 10393 69
+ 10410 348
= 10780 10419
refl 10779
law 10782
subst 10781 69 9052 10661 10783
+ 1 348
= 10777 10785
= 10776 1
* 17 9052
* 1 10788
* 5 9744
= 10790 59
= 9744 1
* 9052 17
spec 10526 17 10527
* 69 17
= 9750 1291
refl 10795
law 10797
subst 10796 69 9052 10661 10798
= 1 9750
* 348 1
* 112 70
= 10801 10802
spec 9288 5 9289
spec 10803 17 10804
subst 10800 10795 10788 10805 10798
subst 10792 10795 10793 10799 10806
subst 10792 10793 10392 10794 10807
refl 10789
law 10809
subst 10791 10788 10392 10808 10810
* 5273 9052
spec 10504 9052 10505
* 70 9052
* 148 9030
= 10815 9031
refl 10814
law 10817
subst 10816 70 5273 10512 10818
= 1 10815
spec 3408 9052 10517
subst 10820 10814 10774 10821 10818
subst 10787 10814 10812 10819 10822
subst 10787 10812 10789 10813 10823
subst 10787 10789 10393 10811 10824
refl 10775
law 10826
subst 10786 10774 10393 10825 10827
subst 10778 10779 10408 10784 10828
+ 10760 1
* 112 10830
+ 10776 238
= 10831 10832
spec 9255 10756 9256
spec 10833 5 10834
subst 10773 10775 10408 10829 10835
refl 10770
law 10837
subst 10772 10765 10408 10836 10838
+ 1 10767
= 10768 10840
refl 10766
law 10842
subst 10841 70 5273 10512 10843
subst 10769 10770 10414 10839 10844
spec 9255 1 9256
spec 8412 10757 10846
subst 10764 10766 10414 10845 10847
subst 10764 10414 10395 10431 10848
= 10388 238
= 10387 1
+ 10757 1
+ 10761 5
= 10853 1
+ 10756 13
+ 10760 8
+ 5 10830
= 10856 10857
* 17 9055
+ 10859 8
+ 10859 1
+ 5 10861
= 10860 10862
all 10863
spec 34 10756 1322
spec 10864 1 10865
spec 10858 5 10866
+ 10756 8
+ 10760 18
= 10869 10830
refl 10868
law 10871
subst 10870 8 13 8610 10872
+ 10761 1
+ 10760 25
= 10874 10875
+ 10859 5
+ 10877 1
= 10878 10860
all 10879
spec 23 10756 1322
spec 10880 5 10881
spec 10876 1 10882
subst 10854 10868 10855 10873 10883
subst 10854 10855 10758 10867 10884
= 10387 13
= 10386 1
* 5 10402
* 17 10405
= 10889 1
+ 5 10756
spec 7730 10756 7731
* 5 5273
+ 8396 10893
* 17 9028
+ 8399 10895
= 10896 1
+ 5 10893
+ 17 10895
= 10899 25
= 10895 1
* 64 17
spec 9358 17 9359
* 59 17
* 69 112
= 10905 1291
refl 10904
law 10907
subst 10906 59 64 10485 10908
= 1 10905
spec 84 17 10490
subst 10910 10904 10893 10911 10908
subst 10901 10904 10902 10909 10912
subst 10901 10902 10756 10903 10913
refl 10898
law 10915
subst 10900 10893 10756 10914 10916
+ 1 10895
= 10896 10918
refl 10894
law 10920
subst 10919 8396 5 8422 10921
subst 10897 10898 10891 10917 10922
spec 8429 5273 8430
subst 10890 10894 10891 10923 10924
subst 10890 10891 10757 10892 10925
= 10386 70
refl 403
law 10928
subst 10927 402 10402 10631 10929
subst 10887 10888 10757 10926 10930
refl 404
law 10932
subst 10886 403 10757 10931 10933
subst 10851 10852 10758 10885 10934
refl 405
law 10936
subst 10850 404 10758 10935 10937
subst 10755 10759 10395 10849 10938
refl 406
law 10940
subst 10754 405 10395 10939 10941
subst 10390 10736 10673 10753 10942
subst 10390 10673 10396 10735 10943
subst 10390 10396 408 10672 10944
gen 10945
gen 10946
gen 10947
mp 412 10384 10948
intro 10949
* 3660 5
* 10334 1
s 10952
= 10951 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
= 58 364
imp 10961 89
all 10962
spec 6540 193 1322
spec 220 1 1322
mp 220 10964 10965
= 113 127
imp 10967 89
all 10968
imp 10969 89
imp 635 186
imp 1028 10971
spec 10033 17 10034
spec 10972 112 10973
+ 193 5
= 10975 17
spec 421 5 1322
+ 6 17
= 10978 1
+ 51 13
+ 168 5
= 1 10981
= 10981 1
+ 51 17
+ 10984 5
= 10985 1
+ 51 18
= 10987 216
refl 9887
law 10989
subst 10988 8 13 8610 10990
+ 10984 1
+ 51 25
= 10992 10993
spec 10440 5 10441
spec 10994 1 10995
subst 10986 9887 10980 10991 10996
= 10981 13
= 168 1
spec 7730 51 7731
+ 17 51
= 1 11001
= 11001 1
+ 17 0
s 11004
= 11005 193
add0 5
law 11007
refl 3776
law 11009
subst 11006 3775 5 11008 11010
addS 5 0
law 11012
subst 11003 3776 6 11011 11013
refl 3771
law 11015
subst 11002 3771 6 11014 11016
subst 10999 3771 8562 11000 11017
refl 7
law 11019
subst 10998 6 8562 11018 11020
subst 10983 10438 10980 10997 11021
subst 10982 7 10980 11022 11020
+ 216 5
spec 10440 1 10441
spec 10439 5 11025
= 10978 42
refl 10975
law 11028
subst 11027 193 216 3787 11029
subst 10979 11024 10980 11026 11030
subst 10979 10980 7 11023 11031
subst 10979 7 17 1322 11032
mp 10976 10977 11033
intro 11034
mp 423 10974 11035
mp 10970 11036 1322
mp 756 10966 11037
* 832 5
s 10305
= 11039 11040
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
* 3660 1
* 3659 3659
* 3659 11049
s 11050
= 11048 11051
imp 11052 89
all 11053
= 216 3659
imp 11055 89
all 11056
imp 11057 89
spec 346 380 1322
= 216 568
imp 11060 89
all 11061
imp 11062 89
imp 229 11063
imp 5537 11064
spec 236 168 1322
spec 11065 364 11066
mp 5533 11067 7941
mp 6584 11068 1322
mp 11058 11059 11069
* 3858 5
s 10288
= 11071 11072
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
* 561 17
* 561 831
* 11080 11081
+ 11082 5
* 832 11083
= 11084 11040
imp 11085 89
all 11086
imp 11087 89
* 283 3659
* 5634 11089
+ 11090 1
spec 11077 11091 1322
* 3660 11091
* 10334 11090
s 11094
= 11093 11095
spec 11086 11090 1322
= 11084 1
* 3660 11090
+ 11099 11048
* 832 11082
+ 11101 11039
= 11102 1
+ 11099 11051
* 831 831
* 831 11105
s 11106
+ 11101 11107
= 11108 1
* 513 11090
s 11110
+ 11099 11111
* 6592 11082
s 11113
+ 11101 11114
= 11115 1
+ 3660 513
* 11117 11090
s 11118
+ 832 6592
* 11120 11082
s 11121
* 1 11082
s 11123
= 11122 11124
= 1 10304
= 10304 1
+ 283 168
* 11128 512
s 11129
+ 561 283
* 11131 519
s 11132
= 11133 1
+ 3659 513
s 11135
= 1 11120
+ 832 1
+ 831 1
s 11139
= 11138 11140
spec 11 3659 1322
spec 11141 513 11142
refl 11117
law 11144
subst 11137 11117 11136 11143 11145
= 11133 193
* 11131 1
+ 571 288
= 11148 11149
+ 563 5
* 11151 1
+ 7180 59
= 11152 11153
all 11154
spec 80 283 1322
spec 11155 168 11156
spec 11150 512 11157
refl 11130
law 11159
subst 11147 11129 11135 11158 11160
subst 11134 11136 11117 11146 11161
s 1340
= 10304 11163
+ 283 17
s 11165
= 1 11131
addS 283 17
law 11168
refl 11128
law 11170
subst 11167 11128 11166 11169 11171
= 563 193
+ 561 112
= 1 11174
refl 11165
law 11176
subst 11175 11165 127 1322 11177
refl 561
law 11179
subst 11173 127 11165 11178 11180
subst 8573 11166 11128 11172 11181
refl 10334
law 11183
subst 11164 561 11128 11182 11184
subst 11127 11130 11117 11162 11185
subst 11126 10334 11117 11186 11184
refl 11119
law 11188
subst 11125 11117 10334 11187 11189
+ 11099 11110
s 11191
+ 11101 11113
s 11193
= 11194 193
= 1 11121
* 11120 1
* 832 1
* 6592 1
+ 11198 11199
= 11197 11200
+ 3858 5
* 11202 1
* 3858 1
+ 11204 59
= 11203 11205
all 11206
spec 80 3660 1322
spec 11207 513 11208
spec 11201 11090 11209
refl 11118
law 11211
subst 11196 11118 11191 11210 11212
refl 11192
law 11214
subst 11195 11191 11118 11213 11215
addS 11099 11110
law 11217
subst 11116 11192 11119 11216 11218
subst 11116 11119 11095 11190 11219
+ 11101 193
= 11108 11221
= 1 11113
= 11113 1
* 168 5634
* 512 11089
* 11225 11226
* 519 11081
* 1 11228
= 11229 11106
* 283 11080
= 1 11231
= 11231 1
* 283 5620
* 283 17
* 561 11235
= 11236 571
refl 11234
law 11238
subst 11237 5620 512 1322 11239
+ 10760 9028
+ 9052 11241
+ 5 11242
= 1 11236
= 11236 1
+ 5 9052
* 9197 11246
* 8545 9035
= 11248 1
+ 11246 11241
+ 9035 1
+ 17 10457
= 11251 11252
spec 8303 9052 8304
spec 11253 11241 11254
* 51 11246
* 112 11246
+ 11256 11257
* 51 9035
* 127 9035
+ 11259 11260
= 11261 1
+ 11246 11257
+ 9035 11260
= 11264 11251
= 11260 1
+ 9028 10760
+ 1 9053
= 10425 11268
spec 15 9028 1322
spec 11269 10760 11270
* 112 9052
+ 148 11272
* 127 9030
+ 146 11274
= 11275 1
+ 9028 11272
+ 9053 11274
= 11278 10425
= 11274 1
* 5 348
* 17 721
= 11282 70
refl 11281
law 11284
subst 11283 348 9030 9450 11285
* 9028 17
* 9053 1
* 17 5135
= 11288 11289
spec 3409 112 3410
spec 11290 17 11291
* 148 17
* 146 112
= 11294 1291
refl 11293
law 11296
subst 11295 148 9028 9785 11297
= 1 11294
* 146 1
* 127 70
= 11300 11301
spec 9760 5 9761
spec 11302 17 11303
subst 11299 11293 11272 11304 11297
subst 11280 11293 11287 11298 11305
subst 11280 11287 11281 11292 11306
subst 11280 11281 10760 11286 11307
refl 11277
law 11309
subst 11279 11272 10760 11308 11310
+ 1 11274
= 11275 11312
refl 11273
law 11314
subst 11313 148 9028 9785 11315
subst 11276 11277 11267 11311 11316
* 127 25
+ 146 5135
= 11318 11319
* 364 8
+ 5342 5176
= 11321 11322
all 11323
spec 74 112 1322
spec 11324 5 11325
spec 11320 9052 11326
subst 11266 11273 11267 11317 11327
subst 11266 11267 11241 11271 11328
refl 11263
law 11330
subst 11265 11257 11241 11329 11331
+ 1 11260
= 11261 11333
= 11259 1
* 51 9052
+ 1042 11336
+ 7920 9831
= 11338 1
+ 5 11336
+ 17 9831
= 11341 25
spec 56 9052 1322
refl 11340
law 11344
subst 11342 11336 9052 11343 11345
+ 1 9831
= 11338 11347
refl 11337
law 11349
subst 11348 1042 5 9845 11350
subst 11339 11340 11246 11346 11351
spec 9852 9052 9858
subst 11335 11337 11246 11352 11353
refl 11258
law 11355
subst 11334 11256 11246 11354 11356
subst 11262 11263 11250 11332 11357
spec 9953 11246 9954
subst 11249 11258 11250 11358 11359
subst 11249 11250 11243 11255 11360
* 9197 5620
* 8545 11235
= 11363 9951
= 11235 1
* 10984 5
* 9197 17
= 11367 1
+ 1042 69
+ 7920 348
= 11370 1
+ 5 69
+ 17 348
= 11373 25
refl 11372
law 11375
subst 11374 69 9052 10661 11376
= 11370 10785
refl 11369
law 11379
subst 11378 1042 5 9845 11380
subst 11371 11372 11246 11377 11381
= 9932 9935
spec 8566 17 8567
spec 11383 5 11384
subst 11368 11369 11246 11382 11385
= 11235 5273
= 283 1
spec 3496 51 3497
= 1 9404
= 9404 1
= 9409 193
add0 17
law 11393
refl 11005
law 11395
subst 11392 11004 17 11394 11396
addS 17 0
law 11398
subst 11391 11005 168 11397 11399
refl 11001
law 11401
subst 11390 11001 168 11400 11402
subst 11388 11001 10984 11389 11403
refl 5620
law 11405
subst 11387 168 10984 11404 11406
subst 11365 11366 11246 11386 11407
refl 11362
law 11409
subst 11364 5620 11246 11408 11410
* 1 11235
= 11236 11412
subst 11413 283 9197 9422 11239
subst 11245 11362 11247 11411 11414
subst 11245 11247 11243 11361 11415
subst 11244 11234 11243 11416 11239
+ 5 9028
* 10984 11418
+ 17 9053
* 9197 11420
= 11421 1
+ 9052 10760
+ 11418 11423
+ 9030 10859
+ 11420 11425
= 11426 1
+ 9028 11423
+ 5 11428
+ 9053 11425
+ 17 11430
= 11431 25
= 11430 1
+ 9052 11267
+ 9053 10859
+ 9030 11435
= 11436 10457
refl 11434
law 11438
subst 11437 11267 11241 11271 11439
+ 9053 10457
+ 9030 10425
= 11441 11442
+ 9168 8
+ 9168 1
+ 5 11445
= 11444 11446
all 11447
spec 34 9028 1322
spec 11448 9052 11449
spec 11443 10760 11450
subst 11433 11434 11242 11440 11451
refl 11429
law 11453
subst 11432 11428 11242 11452 11454
+ 11420 1
+ 17 10425
= 11456 11457
spec 8303 9028 8304
spec 11458 11423 11459
subst 11427 11429 11243 11455 11460
* 51 11418
* 17 11418
+ 11462 11463
* 51 11420
* 112 11420
+ 11465 11466
= 11467 1
+ 11418 11463
+ 11420 11466
= 11470 11456
= 11466 1
+ 69 10895
* 112 9053
+ 348 11474
= 11475 1
+ 9052 10895
+ 9030 11474
= 11478 10457
= 11474 1
* 9052 112
spec 10526 112 10527
* 348 127
= 11483 1397
refl 10905
law 11485
subst 11484 69 9052 10661 11486
= 1 11483
spec 10803 112 10804
subst 11488 10905 10895 11489 11486
subst 11480 10905 11481 11487 11490
subst 11480 11481 10760 11482 11491
refl 11477
law 11493
subst 11479 10895 10760 11492 11494
+ 1 11474
= 11475 11496
refl 11473
law 11498
subst 11497 69 9052 10661 11499
subst 11476 11477 11423 11495 11500
* 112 25
+ 348 238
= 11502 11503
spec 9255 5 9256
spec 11504 9028 11505
subst 11472 11473 11423 11501 11506
refl 11469
law 11508
subst 11471 11463 11423 11507 11509
+ 1 11466
= 11467 11511
= 11465 1
+ 1042 10563
* 51 9053
+ 7920 11515
= 11516 1
+ 5 10563
+ 17 11515
= 11519 25
spec 56 9028 1322
refl 11518
law 11522
subst 11520 10563 9028 11521 11523
+ 1 11515
= 11516 11525
refl 11514
law 11527
subst 11526 1042 5 9845 11528
subst 11517 11518 11418 11524 11529
spec 9852 9028 9858
subst 11513 11514 11418 11530 11531
refl 11464
law 11533
subst 11512 11462 11418 11532 11534
subst 11468 11469 11424 11510 11535
spec 11383 11418 11384
subst 11422 11464 11424 11536 11537
subst 11422 11424 11243 11461 11538
* 10984 5634
* 9197 11080
= 11541 9932
= 11080 1
* 9197 5
* 8545 17
= 11545 1
+ 1042 148
+ 7920 146
= 11548 1
+ 5 148
+ 17 146
= 11551 25
refl 11550
law 11553
subst 11552 148 9028 9785 11554
+ 1 146
= 11548 11556
refl 11547
law 11558
subst 11557 1042 5 9845 11559
subst 11549 11550 11418 11555 11560
spec 9953 5 9954
subst 11546 11547 11418 11561 11562
= 11080 5273
refl 5634
law 11565
subst 11564 283 9197 9422 11566
subst 11543 11544 11418 11563 11567
refl 11540
law 11569
subst 11542 5634 11418 11568 11570
* 1 11080
= 11231 11572
refl 11225
law 11574
subst 11573 168 10984 11404 11575
subst 11233 11540 11419 11571 11576
subst 11233 11419 11243 11539 11577
subst 11233 11243 11234 11417 11578
subst 11233 11234 3659 11240 11579
subst 11232 11225 3659 11580 11575
* 831 1
= 11582 11106
= 1 11228
= 11228 1
* 512 283
* 11586 3659
* 519 561
* 11588 831
* 1 831
= 11589 11590
* 519 1
= 11592 1340
spec 66 512 1322
spec 11593 283 11594
refl 11587
law 11596
subst 11591 11586 3659 11595 11597
= 1 11589
* 11588 1
* 519 571
= 11600 11601
* 5412 1
* 690 59
= 11603 11604
all 11605
spec 86 512 1322
spec 11606 283 11607
spec 11602 3659 11608
subst 11599 11587 11226 11609 11597
subst 11585 11587 11049 11598 11610
refl 11226
law 11612
subst 11584 11226 11049 11611 11613
refl 11050
law 11615
subst 11583 11049 11226 11614 11616
subst 11230 3659 11225 11581 11617
* 11080 1
* 6592 11619
* 11231 11592
= 11620 11621
* 8022 59
* 568 926
= 11623 11624
all 11625
* 7177 59
* 5846 70
= 11627 11628
all 11629
all 11630
spec 354 168 1322
spec 11631 512 11632
spec 11626 5634 11633
spec 11622 11089 11634
subst 11224 11227 11050 11618 11635
refl 11110
law 11637
subst 11223 11110 11050 11636 11638
refl 11104
law 11640
subst 11222 11050 11110 11639 11641
subst 11109 11112 11095 11220 11642
+ 11101 1
= 11102 11644
refl 11100
law 11646
subst 11645 11048 11051 1322 11647
subst 11103 11104 11095 11643 11648
+ 11082 1
* 832 11650
+ 11101 11198
= 11651 11652
* 3858 8
+ 11071 11204
= 11654 11655
all 11656
spec 74 3660 1322
spec 11657 11090 11658
spec 11653 1 11659
subst 11098 11100 11095 11649 11660
mp 11096 11097 11661
intro 11662
mp 11088 11092 11663
intro 11664
mp 11079 1322 11665
intro 11666
gen 11667
mp 11054 11070 11668
intro 11669
dne 11670
mp 11047 1322 11671
intro 11672
gen 11673
mp 10963 11038 11674
intro 11675
dne 11676
mp 10960 1322 11677
intro 11678
gen 11679
mp 378 1322 11680
intro 11681
dne 11682
intro 11683
intro 11684
intro 11685
intro 11686
gen 11687
gen 11688
gen 11689
gen 11690
mp 401 10950 11691
intro 11692
* 721 69
= 11694 1
* 112 83
* 112 69
* 127 11697
= 11698 1
* 112 9357
* 146 148
= 1 11701
spec 11302 70 11303
refl 350
law 11704
subst 11702 350 11700 11703 11705
= 11698 5135
= 11697 1
* 17 148
= 1 11709
= 11709 1
= 11709 70
refl 9357
law 11713
subst 11712 70 5273 10512 11714
subst 11711 10893 10756 10914 11715
subst 11710 9357 10756 11716 11714
* 17 64
= 11272 1
* 1 69
= 11281 59
refl 11720
law 11722
subst 11721 69 9052 10661 11723
* 5273 5
spec 10504 5 10505
* 70 5
= 11293 5273
refl 11727
law 11729
subst 11728 70 5273 10512 11730
= 1 11293
spec 3408 5 10517
subst 11732 11727 11718 11733 11730
subst 11719 11727 11725 11731 11734
subst 11719 11725 11720 11726 11735
subst 11719 11720 10756 11724 11736
= 11697 238
refl 83
law 11739
subst 11738 59 64 10485 11740
subst 11708 11718 10756 11737 11741
subst 11708 10756 9357 11717 11742
refl 11696
law 11744
subst 11707 83 9357 11743 11745
subst 11699 11700 350 11706 11746
spec 9759 59 9762
subst 11695 11696 350 11747 11748
gen 11749
gen 11750
gen 11751
gen 11752
mp 355 11693 11753
intro 11754
spec 337 1 1322
mp 229 11756 1322
* 17 10391
s 11758
= 5623 11759
imp 11760 89
all 11761
imp 11762 89
s 59
* 6 11764
= 11765 341
spec 11761 11764 1322
s 64
* 193 11768
* 1 1
* 1 11770
s 11771
= 11769 11772
subst 4792 5 193 1322 6833
* 6 5
s 11775
* 3724 11776
= 11777 1
+ 11770 11771
+ 11770 11779
+ 11770 11780
+ 1 11781
+ 1 11782
+ 1 11783
+ 51 11784
+ 51 11785
* 193 193
* 193 11787
s 11788
* 6 6
* 6 11790
s 11791
= 1 11792
= 11792 1
+ 11785 51
+ 339 340
+ 339 11796
+ 339 11797
+ 5 11798
+ 5 11799
+ 5 11800
+ 51 11801
+ 11802 51
= 11803 1
+ 11784 51
+ 51 11805
+ 11801 51
+ 51 11807
= 11808 216
= 11807 1
+ 51 11783
+ 1 11811
spec 9888 11783 9890
+ 11783 51
+ 1 11814
+ 11800 51
+ 5 11816
= 11817 8
= 11816 1
+ 51 11782
+ 1 11820
spec 9888 11782 9890
+ 11782 51
+ 1 11823
+ 11799 51
+ 5 11825
= 11826 8
= 11825 1
+ 51 11781
+ 1 11829
spec 9888 11781 9890
+ 11781 51
+ 1 11832
+ 11798 51
+ 5 11834
= 11835 8
= 11834 1
+ 51 11780
+ 11770 11838
+ 339 216
+ 339 1
+ 51 11841
= 11840 11842
+ 10391 8
+ 10391 1
+ 5 11845
= 11844 11846
all 11847
spec 34 11770 1322
spec 11848 51 11849
spec 11843 11780 11850
+ 11780 51
+ 11770 11852
+ 11797 51
+ 339 11854
= 11855 11841
= 11854 1
+ 51 11779
+ 11770 11858
spec 11843 11779 11850
+ 11779 51
+ 11770 11861
+ 11796 51
+ 339 11863
= 11864 11841
= 11863 1
+ 51 11771
+ 11770 11867
spec 11843 11771 11850
+ 11771 51
+ 11770 11870
+ 340 51
+ 339 11872
= 11873 11841
+ 340 1
+ 1 340
= 11875 11876
spec 15 11771 1322
spec 11877 51 11878
refl 11871
law 11880
subst 11874 11870 11867 11879 11881
+ 11796 1
+ 339 11875
= 11883 11884
+ 10391 5
+ 11886 1
= 11887 11844
all 11888
spec 23 11770 1322
spec 11889 11771 11890
spec 11885 51 11891
subst 11866 11871 11868 11882 11892
subst 11866 11868 11858 11869 11893
refl 11862
law 11895
subst 11865 11861 11858 11894 11896
+ 11797 1
+ 339 11883
= 11898 11899
spec 11889 11779 11890
spec 11900 51 11901
subst 11857 11862 11859 11897 11902
subst 11857 11859 11838 11860 11903
refl 11853
law 11905
subst 11856 11852 11838 11904 11906
+ 11798 1
+ 339 11898
= 11908 11909
spec 11889 11780 11890
spec 11910 51 11911
subst 11837 11853 11839 11907 11912
subst 11837 11839 11829 11851 11913
refl 11833
law 11915
subst 11836 11832 11829 11914 11916
+ 11799 1
+ 5 11908
= 11918 11919
spec 22 11781 3384
spec 11920 51 11921
subst 11828 11833 11830 11917 11922
subst 11828 11830 11820 11831 11923
refl 11824
law 11925
subst 11827 11823 11820 11924 11926
+ 11800 1
+ 5 11918
= 11928 11929
spec 22 11782 3384
spec 11930 51 11931
subst 11819 11824 11821 11927 11932
subst 11819 11821 11811 11822 11933
refl 11815
law 11935
subst 11818 11814 11811 11934 11936
+ 11801 1
+ 5 11928
= 11938 11939
spec 22 11783 3384
spec 11940 51 11941
subst 11810 11815 11812 11937 11942
subst 11810 11812 11785 11813 11943
refl 11806
law 11945
subst 11809 11805 11785 11944 11946
+ 11802 1
+ 51 11938
= 11948 11949
spec 10440 11784 10441
spec 11950 51 11951
subst 11804 11806 11786 11947 11952
s 11785
= 1 11803
+ 11785 0
s 11956
+ 11802 0
s 11958
= 11959 193
add0 11785
law 11961
refl 11957
law 11963
subst 11960 11956 11785 11962 11964
addS 11785 0
law 11966
subst 11804 11957 11954 11965 11967
refl 11795
law 11969
subst 11955 11795 11954 11968 11970
= 11792 193
= 11791 1
+ 1 11770
+ 1 11974
+ 51 11975
* 216 11976
+ 5 339
+ 5 11978
+ 51 11979
* 8562 11980
= 11981 1
+ 1 11780
+ 11976 11983
+ 5 11797
+ 11980 11985
= 11986 1
+ 11975 11983
+ 51 11988
+ 11979 11985
+ 51 11990
= 11991 216
= 11990 1
+ 11974 11983
+ 1 11994
+ 11978 11985
+ 5 11996
= 11997 8
= 11996 1
+ 11770 11983
+ 1 12000
+ 339 11985
+ 5 12002
= 12003 8
+ 339 8
+ 5 11841
= 12005 12006
spec 11848 1 11849
spec 12007 11780 12008
refl 12001
law 12010
subst 12004 12000 11782 12009 12011
+ 11978 1
= 12013 12006
spec 22 11770 3384
spec 12014 11983 12015
subst 11999 12001 11783 12012 12016
refl 11995
law 12018
subst 11998 11994 11783 12017 12019
+ 11979 1
+ 5 12013
= 12021 12022
spec 22 11974 3384
spec 12023 11983 12024
subst 11993 11995 11784 12020 12025
refl 11989
law 12027
subst 11992 11988 11784 12026 12028
+ 11980 1
+ 51 12021
= 12030 12031
spec 10440 11975 10441
spec 12032 11983 12033
subst 11987 11989 11785 12029 12034
* 51 11976
* 1 11976
+ 12036 12037
* 51 11980
* 5 11980
+ 12039 12040
= 12041 1
+ 11976 12037
+ 11980 12040
= 12044 12030
= 12040 1
* 1 11975
+ 52 12047
* 5 11979
+ 8396 12049
= 12050 1
+ 1 12047
+ 5 12049
= 12053 8
= 12049 1
* 1 11974
+ 11770 12056
* 5 11978
+ 339 12058
= 12059 11841
* 5 8
+ 339 59
= 12061 12062
spec 73 1 8450
spec 12063 11770 12064
refl 12057
law 12066
subst 12060 12056 11779 12065 12067
spec 12063 11974 12064
subst 12055 12057 11780 12068 12069
refl 12052
law 12071
subst 12054 12047 11780 12070 12072
+ 1 12049
= 12050 12074
refl 12048
law 12076
subst 12075 52 1 8458 12077
subst 12051 12052 11983 12073 12078
spec 8465 11975 8466
subst 12046 12048 11983 12079 12080
refl 12043
law 12082
subst 12045 12037 11983 12081 12083
+ 1 12040
= 12041 12085
= 12039 1
* 51 11975
+ 10560 12088
* 51 11979
+ 10560 12090
= 12091 1
+ 51 12088
+ 51 12090
= 12094 216
= 12090 1
* 51 11974
+ 55 12097
* 51 11978
+ 1042 12099
= 12100 1
+ 1 12097
+ 5 12099
= 12103 8
= 12099 1
* 51 11770
+ 55 12106
* 51 339
+ 1042 12108
= 12109 1
+ 1 12106
+ 5 12108
= 12112 8
spec 56 11770 1322
refl 12111
law 12115
subst 12113 12106 11770 12114 12116
+ 1 12108
= 12109 12118
refl 12107
law 12120
subst 12119 55 1 3792 12121
subst 12110 12111 11974 12117 12122
spec 9856 1 9857
spec 9855 11770 12124
subst 12105 12107 11974 12123 12125
refl 12102
law 12127
subst 12104 12097 11974 12126 12128
+ 1 12099
= 12100 12130
refl 12098
law 12132
subst 12131 55 1 3792 12133
subst 12101 12102 11975 12129 12134
spec 9855 11974 12124
subst 12096 12098 11975 12135 12136
refl 12093
law 12138
subst 12095 12088 11975 12137 12139
+ 1 12090
= 12091 12141
refl 12089
law 12143
subst 12142 10560 51 10575 12144
subst 12092 12093 11976 12140 12145
spec 10582 11975 10583
subst 12087 12089 11976 12146 12147
refl 12038
law 12149
subst 12086 12036 11976 12148 12150
subst 12042 12043 11984 12084 12151
spec 8566 1 8567
spec 8565 11976 12153
subst 11982 12038 11984 12152 12154
subst 11982 11984 11785 12035 12155
* 216 11787
* 8562 11790
= 12158 8563
= 11790 1
* 216 216
* 8562 8562
= 12162 1
+ 216 11974
spec 10439 11974 11025
* 1 216
+ 10580 12166
* 51 8562
* 5 8562
+ 12168 12169
= 12170 1
+ 216 12166
+ 8562 12169
= 12173 10438
= 12169 1
+ 52 11770
+ 8396 339
+ 1 339
= 12177 12178
refl 12176
law 12180
subst 12179 52 1 8458 12181
spec 8465 1 8466
subst 12175 12176 11974 12182 12183
refl 12172
law 12185
subst 12174 12166 11974 12184 12186
+ 1 12169
= 12170 12188
= 12168 1
+ 10560 1042
= 12191 1
+ 1 1042
= 12191 12193
refl 10581
law 12195
subst 12194 10560 51 10575 12196
subst 12192 3764 216 3795 12197
spec 10582 1 10583
subst 12190 10581 216 12198 12199
refl 12167
law 12201
subst 12189 10580 216 12200 12202
subst 12171 12172 12164 12187 12203
spec 8565 216 12153
subst 12163 12167 12164 12204 12205
subst 12163 12164 11976 12165 12206
* 216 193
* 8562 6
= 12209 8563
refl 12208
law 12211
subst 12210 193 216 3787 12212
* 1 6
= 11790 12214
refl 11787
law 12216
subst 12215 193 216 3787 12217
subst 12160 12208 12161 12213 12218
subst 12160 12161 11976 12207 12219
refl 12157
law 12221
subst 12159 11787 11976 12220 12222
* 1 11790
= 11791 12224
refl 11788
law 12226
subst 12225 193 216 3787 12227
subst 11973 12157 11977 12223 12228
subst 11973 11977 11785 12156 12229
refl 11789
law 12231
subst 11972 11788 11785 12230 12232
subst 11794 11954 11795 11971 12233
subst 11794 11795 11786 11953 12234
subst 11793 11789 11786 12235 12232
+ 51 216
+ 51 11974
* 12237 12238
+ 51 8562
+ 51 11978
* 12240 12241
= 12242 1
+ 1 11983
+ 51 12244
+ 12238 12245
+ 5 11985
+ 51 12247
+ 12241 12248
= 12249 1
+ 11974 12245
+ 51 12251
+ 11978 12248
+ 51 12253
= 12254 216
= 12253 1
+ 11770 12245
+ 1 12257
+ 339 12248
+ 5 12259
= 12260 8
= 12259 1
+ 11770 12244
+ 51 12263
+ 339 12247
+ 51 12265
= 12266 216
= 12265 1
spec 12007 11983 12008
subst 12268 12001 11783 12012 12269
refl 12264
law 12271
subst 12267 12263 11783 12270 12272
spec 11843 12244 11850
subst 12262 12264 11811 12273 12274
refl 12258
law 12276
subst 12261 12257 11811 12275 12277
spec 12014 12245 12015
subst 12256 12258 11812 12278 12279
subst 12256 11812 11785 11813 12280
refl 12252
law 12282
subst 12255 12251 11785 12281 12283
+ 12241 1
+ 51 12013
= 12285 12286
spec 10440 11974 10441
spec 12287 12245 12288
subst 12250 12252 11786 12284 12289
* 51 12238
* 216 12238
+ 12291 12292
* 51 12241
* 8562 12241
+ 12294 12295
= 12296 1
+ 12238 12292
+ 12241 12295
= 12299 12285
= 12295 1
+ 1 11779
+ 12238 12302
+ 5 11796
+ 12241 12304
= 12305 1
+ 11974 12302
+ 51 12307
+ 11978 12304
+ 51 12309
= 12310 216
= 12309 1
+ 11770 12302
+ 1 12313
+ 339 12304
+ 5 12315
= 12316 8
spec 12007 11779 12008
refl 12314
law 12319
subst 12317 12313 11983 12318 12320
spec 12014 12302 12015
subst 12312 12314 12244 12321 12322
refl 12308
law 12324
subst 12311 12307 12244 12323 12325
spec 12287 12302 12288
subst 12306 12308 12245 12326 12327
* 1 12238
+ 12291 12329
* 5 12241
+ 12294 12331
= 12332 1
+ 12238 12329
+ 12241 12331
= 12335 12285
= 12331 1
+ 52 12056
+ 8396 12058
= 12339 1
+ 1 12056
+ 5 12058
= 12342 8
refl 12341
law 12344
subst 12343 12056 11779 12065 12345
+ 1 12058
= 12339 12347
refl 12338
law 12349
subst 12348 52 1 8458 12350
subst 12340 12341 12302 12346 12351
spec 8465 11974 8466
subst 12337 12338 12302 12352 12353
refl 12334
law 12355
subst 12336 12329 12302 12354 12356
+ 1 12331
= 12332 12358
= 12294 1
+ 10560 12097
+ 10560 12099
= 12362 1
+ 51 12097
+ 51 12099
= 12365 216
refl 12364
law 12367
subst 12366 12097 11974 12126 12368
= 12362 12130
refl 12361
law 12371
subst 12370 10560 51 10575 12372
subst 12363 12364 12238 12369 12373
spec 10582 11974 10583
subst 12360 12361 12238 12374 12375
refl 12330
law 12377
subst 12359 12291 12238 12376 12378
subst 12333 12334 12303 12357 12379
spec 8565 12238 12153
subst 12301 12330 12303 12380 12381
subst 12301 12303 12245 12328 12382
refl 12298
law 12384
subst 12300 12292 12245 12383 12385
+ 1 12295
= 12296 12387
refl 12293
law 12389
subst 12388 12291 12238 12376 12390
subst 12297 12298 12246 12386 12391
* 12240 1
+ 55 8563
= 12393 12394
spec 8566 216 8567
spec 12395 12238 12396
subst 12243 12293 12246 12392 12397
subst 12243 12246 11786 12290 12398
* 193 1
s 12400
* 12237 12401
* 12240 11776
= 12403 12393
= 11776 1
+ 11974 51
+ 11978 51
= 12407 1
+ 51 11770
+ 1 12409
spec 9888 11770 9890
+ 11770 51
+ 1 12412
+ 339 51
+ 5 12414
= 12415 8
= 11841 12178
spec 15 11770 1322
spec 12417 51 12418
refl 12413
law 12420
subst 12416 12412 12409 12419 12421
spec 12014 51 12015
subst 12408 12413 12410 12422 12423
subst 12408 12410 12238 12411 12424
s 11974
= 1 12407
+ 11974 0
s 12428
+ 11978 0
s 12430
= 12431 193
add0 11974
law 12433
refl 12429
law 12435
subst 12432 12428 11974 12434 12436
addS 11974 0
law 12438
subst 12408 12429 12426 12437 12439
refl 12406
law 12441
subst 12427 12406 12426 12440 12442
= 11776 193
= 11775 1
* 216 1
* 8562 5
= 12447 1
+ 55 11770
+ 1042 339
= 12450 12178
refl 12449
law 12452
subst 12451 55 1 3792 12453
spec 8565 1 12153
subst 12448 12449 11974 12454 12455
= 11775 64
refl 12400
law 12458
subst 12457 193 216 3787 12459
subst 12445 12446 11974 12456 12460
refl 12401
law 12462
subst 12444 12400 11974 12461 12463
subst 12405 12426 12406 12443 12464
subst 12405 12406 12238 12425 12465
refl 12402
law 12467
subst 12404 12401 12238 12466 12468
* 1 11776
= 11777 12470
s 193
= 3724 1
+ 216 51
+ 8562 51
= 12475 1
+ 51 3768
+ 51 3771
= 12478 216
refl 12477
law 12480
subst 12479 3768 216 3770 12481
spec 10439 51 11025
subst 12476 12477 12237 12482 12483
s 216
= 1 12475
+ 216 0
s 12487
+ 8562 0
s 12489
= 12490 193
add0 216
law 12492
refl 12488
law 12494
subst 12491 12487 216 12493 12495
addS 216 0
law 12497
subst 12476 12488 12485 12496 12498
refl 12474
law 12500
subst 12486 12474 12485 12499 12501
= 3724 193
refl 12472
law 12504
subst 12503 193 216 3787 12505
subst 12473 12485 12474 12502 12506
subst 12473 12474 12237 12484 12507
* 12472 12401
refl 12509
law 12510
subst 12471 12472 12237 12508 12511
subst 11778 12402 12239 12469 12512
subst 11778 12239 11786 12399 12513
subst 11778 11786 11789 12236 12514
subst 11773 193 5 11774 12515
mp 11766 11767 12516
intro 12517
mp 11763 1322 12518
intro 12519
gen 12520
mp 196 11757 12521
intro 12522
dne 12523
intro 12524
gen 12525
mp 347 11755 12526
intro 12527
spec 198 1 1322
imp 229 5236
spec 189 0 1322
spec 12530 1 12531
mp 229 12532 1322
subst 1066 1 0 1322 4063
mp 1796 12533 12534
intro 12535
mp 192 12529 12536
intro 12537
gen 12538
mp 338 12528 12539
intro 12540
imp 316 89
all 12542
= 6998 17
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
imp 616 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
* 193 5
spec 300 12554 1322
spec 12553 17 12555
imp 624 89
all 12557
imp 12558 89
spec 12557 1 1322
imp 7005 624
* 381 1
+ 12562 5
= 12563 512
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 1032 12568
imp 12569 89
imp 12570 1041
all 12571
= 309 519
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 307 12577
imp 12578 89
= 519 318
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
imp 307 12584
imp 12585 89
imp 12579 12586
all 12587
all 12588
spec 329 112 1322
spec 12589 17 12590
spec 12572 5 12591
spec 12561 1 12592
mp 316 12593 1322
mp 325 12560 12594
intro 12595
mp 12559 1322 12596
intro 12597
gen 12598
mp 12543 12556 12599
intro 12600
dne 12601
gen 12602
gen 12603
gen 12604
mp 336 12541 12605
intro 12606
mp 315 1322 7128
intro 12608
dne 12609
mp 307 1322 12610
mp 313 1322 1322
intro 12612
intro 12613
mp 315 1322 12614
intro 12615
dne 12616
spec 464 1 1322
= 1 7141
subst 12619 309 127 1322 7149
subst 5599 309 318 7150 12620
mp 319 12618 12621
intro 12622
mp 466 1322 12623
intro 12624
gen 12625
mp 312 12617 12626
intro 12627
dne 12628
mp 322 12611 12629
intro 12630
intro 12631
gen 12632
gen 12633
gen 12634
gen 12635
mp 330 12607 12636
intro 12637
= 289 168
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
imp 287 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 299 12648
all 12649
= 7 168
imp 12651 89
all 12652
imp 12653 89
+ 5623 5
= 12655 0
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 12654 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
ind 299
+ 58 0
= 12667 0
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 220 12672
imp 12673 89
spec 12663 0 1322
mp 220 1322 10965
* 193 0
+ 12677 0
= 12678 0
spec 12669 0 1322
* 6 0
+ 12681 0
= 12682 1
mul0 193
law 12684
add0 12677
law 12686
subst 12683 12677 0 12685 12687
mp 12679 12680 12688
intro 12689
mp 12671 12676 12690
intro 12691
mp 12674 12675 12692
intro 12693
mp 12665 12666 12694
+ 571 5
= 12696 283
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
imp 10056 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
mp 293 1322 1322
intro 12707
intro 12708
mp 295 1322 12709
intro 12710
dne 12711
+ 7180 5
= 12713 561
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 10151 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
= 6 283
imp 12724 89
+ 1046 1
= 12726 561
imp 12727 89
all 12728
imp 12729 89
+ 571 168
= 12731 283
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
imp 12730 12736
imp 12737 89
spec 12721 6 1322
imp 10999 89
+ 3904 1
= 12741 5
imp 12742 89
all 12743
imp 12744 89
imp 12740 12745
imp 5760 12746
spec 210 6 1322
spec 12747 283 12748
mp 6408 12749 1322
mp 12725 12750 1322
mp 12730 1322 12751
+ 288 6
= 12753 168
spec 12733 1 1322
+ 568 168
= 12756 1
s 289
s 7171
= 12759 193
refl 12758
law 12761
subst 12760 289 17 1322 12762
addS 288 5
law 12764
subst 12757 12758 168 12763 12765
mp 12754 12755 12766
intro 12767
mp 12735 12752 12768
intro 12769
mp 12738 12739 12770
intro 12771
mp 12723 1322 12772
intro 12773
+ 571 0
= 12775 283
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 5537 12780
imp 12781 89
spec 12721 0 1322
spec 220 112 1322
mp 5537 1322 12784
* 283 193
+ 12786 0
= 12787 168
spec 12777 193 1322
+ 7598 0
= 12790 1
+ 288 283
= 7442 1
+ 64 1
+ 64 168
= 12794 12795
= 1 561
= 1 168
refl 6
law 12799
subst 12798 6 283 1322 12800
refl 283
law 12802
subst 12797 283 6 12801 12803
+ 58 6
refl 12805
law 12806
subst 12796 6 283 12804 12807
subst 12793 12753 168 12766 12808
mulS 283 1
law 12810
add0 12786
law 12812
subst 12791 12786 12792 12811 12813
subst 12791 12792 168 12809 12814
mp 12788 12789 12815
intro 12816
mp 12779 12785 12817
intro 12818
mp 12782 12783 12819
intro 12820
mp 12723 1322 12821
intro 12822
mp 12725 12774 12823
intro 12824
dne 12825
mp 12723 1322 12826
intro 12827
gen 12828
mp 292 12712 12829
intro 12830
dne 12831
intro 12832
mp 295 1322 7331
intro 12834
dne 12835
mp 287 12833 12836
mp 12706 1322 12837
intro 12838
gen 12839
mp 298 1322 12840
intro 12841
dne 12842
intro 12843
gen 12844
mp 12650 12695 12845
gen 12846
mp 301 12638 12847
intro 12848
= 8 283
imp 12850 89
all 12851
imp 12852 89
imp 12853 268
imp 229 12854
all 12855
imp 12856 272
imp 12857 89
imp 12858 89
imp 229 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 280 12864
all 12865
= 8 0
imp 12867 89
all 12868
imp 12869 89
imp 12870 268
imp 229 12871
all 12872
imp 12873 200
imp 12874 89
imp 12875 89
imp 229 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
ind 280
= 59 168
imp 12883 89
all 12884
imp 12885 89
imp 12870 12886
imp 229 12887
all 12888
imp 102 89
imp 12889 12890
imp 12891 89
imp 12892 89
imp 220 12893
imp 12894 89
spec 12879 193 1322
= 216 0
imp 12897 89
all 12898
imp 12899 89
spec 181 0 1322
spec 5546 1 5547
spec 5545 0 12902
mp 229 12903 1322
mp 12870 12904 1322
mp 12900 12901 12905
intro 12906
dne 12907
intro 12908
intro 12909
gen 12910
mp 12889 1322 12911
mp 102 12912 3827
intro 12913
mp 12892 12676 12914
intro 12915
mp 12895 12896 12916
intro 12917
mp 12881 12882 12918
= 8 561
imp 12920 89
all 12921
imp 12922 89
imp 12923 268
imp 229 12924
all 12925
imp 635 89
imp 12926 12927
imp 12928 89
imp 12929 89
imp 229 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
* 5 168
= 216 12936
imp 12937 89
all 12938
imp 12939 89
* 17 283
= 59 12941
imp 12942 89
all 12943
imp 12944 89
imp 12853 12945
imp 229 12946
all 12947
= 113 12936
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12948 12953
imp 12954 89
imp 12955 89
imp 12940 12956
imp 12957 89
spec 12933 12214 1322
= 216 168
imp 12960 89
all 12961
imp 12962 89
spec 236 1 1322
spec 235 6 12964
mp 229 12965 1322
spec 220 5 1322
mp 12963 12966 12967
mp 12940 1322 12968
imp 12798 89
= 70 112
imp 12971 89
all 12972
imp 12973 89
= 70 148
imp 12975 89
all 12976
imp 12977 89
imp 12974 12978
spec 249 1 1322
spec 248 5 12980
spec 12979 168 12981
imp 363 416
imp 229 12983
spec 12984 1 1322
mp 229 12985 1322
spec 251 17 10269
spec 209 168 7704
mp 12853 12988 1322
mp 12970 12989 1322
mp 287 12987 12990
mp 264 12986 12991
mp 268 12982 12992
mp 12945 1322 12993
intro 12994
= 64 12936
spec 12943 5 1322
= 5273 12941
subst 1066 1 168 1322 4063
* 1 283
= 288 13000
spec 66 168 1322
spec 13001 5 13002
subst 12998 168 1 12999 13003
mp 12996 12997 13004
intro 13005
mp 12945 1322 13006
intro 13007
mp 12970 12995 13008
intro 13009
dne 13010
intro 13011
intro 13012
gen 13013
mp 12948 1322 13014
= 8 12936
imp 13016 89
all 13017
imp 13018 89
spec 6184 1 6185
spec 7862 12214 13020
mp 121 13021 1322
spec 259 1 1322
spec 258 6 13023
mp 12963 13024 12967
mp 13019 13022 13025
mp 12952 13015 13026
intro 13027
mp 12955 12969 13028
intro 13029
mp 12958 12959 13030
intro 13031
intro 13032
mp 121 1322 1322
intro 13034
intro 13035
mp 273 1322 13036
intro 13037
dne 13038
mp 121 13033 13039
intro 13040
mp 271 1322 1322
intro 13042
intro 13043
mp 273 1322 13044
intro 13045
dne 13046
mp 271 13041 13047
intro 13048
mp 274 1322 1322
intro 13050
intro 13051
mp 276 1322 13052
intro 13053
dne 13054
mp 274 13049 13055
intro 13056
mp 276 1322 6374
intro 13058
dne 13059
mp 229 13057 13060
intro 13061
mp 277 13062 1322
mp 12935 1322 13063
intro 13064
gen 13065
mp 279 1322 13066
intro 13067
dne 13068
intro 13069
gen 13070
mp 12866 12919 13071
gen 13072
mp 282 12849 13073
intro 13074
+ 8399 1
= 13076 69
imp 13077 89
all 13078
imp 13079 89
= 25 8399
imp 13081 89
all 13082
imp 13083 89
= 113 9242
imp 13085 89
all 13086
imp 13087 89
+ 9242 1
= 13089 5
imp 13090 89
all 13091
imp 13092 89
imp 13093 121
imp 13088 13094
spec 7863 8396 7864
spec 13095 59 13096
= 5 8396
spec 7711 8396 7712
= 1 8399
refl 8396
law 13101
subst 13100 8396 5 8422 13102
mp 13098 13099 13103
mp 13084 13097 13104
= 13089 148
imp 13106 89
all 13107
imp 13108 89
imp 229 13109
imp 10082 13110
= 147 731
imp 13112 89
all 13113
imp 13114 89
imp 108 13115
imp 3895 13116
all 13117
= 5162 148
imp 13119 89
all 13120
imp 13121 89
imp 108 13122
imp 5590 13123
all 13124
all 13125
spec 157 5 1322
spec 13126 5 13127
spec 13118 51 13128
spec 13111 1 13129
mp 3718 13130 3720
mp 229 13131 1322
mp 13080 13105 13132
intro 13133
gen 13134
gen 13135
mp 260 13075 13136
intro 13137
+ 11001 1
= 13139 3771
imp 13140 89
all 13141
imp 13142 89
= 9120 18
imp 13144 89
all 13145
imp 13146 89
imp 13147 7860
all 13148
spec 166 5 1322
spec 13149 1 13150
spec 164 51 13151
= 169 3771
imp 13153 89
all 13154
imp 13155 89
= 13139 168
imp 13157 89
all 13158
imp 13159 89
+ 9404 1
= 13161 283
imp 13162 89
all 13163
imp 13164 89
= 13161 5
imp 13166 89
all 13167
imp 13168 89
imp 5760 13169
imp 13165 13170
+ 8574 1
= 13172 17
imp 13173 89
all 13174
imp 13175 89
= 13172 5
imp 13177 89
all 13178
imp 13179 89
imp 108 13180
imp 13176 13181
all 13182
spec 125 3771 1322
spec 13183 6 13184
spec 13171 3768 13185
= 3771 6
imp 11003 13169
spec 110 3771 1322
spec 13188 6 13189
subst 12798 6 8562 11018 12800
subst 11003 8562 6 13191 11000
mp 13187 13190 13192
mp 13160 13186 13193
= 7 3771
imp 13195 89
all 13196
imp 13197 89
imp 186 5760
imp 5607 13199
spec 6459 193 6460
spec 13200 3768 13201
mp 173 13202 1322
= 193 3768
imp 3767 186
spec 110 193 1322
spec 13205 3768 13206
subst 3772 3768 216 3770 3785
subst 3767 216 3768 13208 3787
mp 13204 13207 13209
mp 13198 13203 13210
mp 13156 13194 13211
mp 13143 13152 13212
intro 13213
gen 13214
gen 13215
mp 253 13138 13216
intro 13217
= 5135 348
imp 13219 89
all 13220
imp 13221 89
* 112 64
= 13223 69
spec 13220 64 1322
* 127 9052
= 13226 1
* 238 5
* 731 17
= 13229 5273
refl 13228
law 13231
subst 13230 238 17 1322 13232
= 1 13229
spec 9760 1 9761
spec 9287 5 13235
subst 13234 13228 13223 13236 13232
subst 13227 13228 69 13233 13237
mp 13224 13225 13238
intro 13239
mp 13222 1322 13240
intro 13241
gen 13242
mp 241 1322 13243
intro 13244
dne 13245
intro 13246
gen 13247
gen 13248
gen 13249
mp 250 13218 13250
intro 13251
+ 10560 1
= 13253 69
imp 13254 89
all 13255
imp 13256 89
= 216 10560
imp 13258 89
all 13259
imp 13260 89
= 13253 5
imp 13262 89
all 13263
imp 13264 89
imp 13265 229
imp 13261 13266
spec 5546 10560 5547
spec 13267 59 13268
= 51 10560
imp 1680 229
spec 110 51 1322
spec 13271 10560 13272
= 1 10560
refl 10560
law 13275
subst 13274 10560 51 10575 13276
mp 13270 13273 13277
mp 13261 13269 13278
= 13253 148
imp 13280 89
all 13281
imp 13282 89
imp 229 13283
imp 493 13284
= 7921 731
imp 13286 89
all 13287
imp 13288 89
imp 108 13289
imp 359 13290
all 13291
spec 7936 5 7937
spec 13292 51 13293
spec 13285 1 13294
mp 225 13295 1322
mp 229 13296 1322
mp 13257 13279 13297
intro 13298
intro 13299
gen 13300
gen 13301
mp 237 13252 13302
intro 13303
spec 5550 1 5551
mp 97 13305 10038
gen 13306
mp 221 13304 13307
intro 13308
spec 6459 1 6460
spec 10032 5 13310
spec 6801 1 6802
mp 108 13312 1322
mp 187 13313 1322
mp 186 13311 13314
mp 204 13315 1322
mp 6445 6446 13316
intro 13317
dne 13318
intro 13319
intro 13320
gen 13321
gen 13322
mp 215 13309 13323
intro 13324
mp 192 12529 1322
= 562 112
imp 13327 89
all 13328
imp 13329 89
spec 13328 1 1322
+ 561 5
= 13332 1
= 1 133
refl 135
law 13335
subst 13334 135 17 1322 13336
subst 769 17 135 13337 8222
= 13332 128
+ 51 3495
+ 112 193
+ 127 6
= 1 13342
= 13342 1
+ 112 216
+ 127 8562
= 13346 1
+ 51 113
+ 51 5988
= 13349 216
spec 8799 1 8800
refl 13348
law 13352
subst 13350 113 3495 13351 13353
+ 127 216
+ 51 128
= 13355 13356
spec 8811 51 8812
spec 13357 1 13358
subst 13347 13348 13340 13354 13359
= 13342 128
refl 13341
law 13362
subst 13361 193 216 3787 13363
subst 13344 13345 13340 13360 13364
subst 13343 13341 13340 13365 13363
+ 9197 1
+ 8545 5
= 13368 1
+ 8545 1
= 13370 13356
spec 10440 112 10441
spec 13371 1 13372
subst 13369 13348 13340 13354 13373
= 13332 13
refl 665
law 13376
subst 13375 283 9197 9422 13377
subst 13333 13367 13340 13374 13378
subst 13333 13340 13341 13366 13379
subst 13339 193 5 11774 13380
subst 13333 135 17 13338 13381
mp 10027 13331 13382
intro 13383
mp 13330 1322 13384
intro 13385
gen 13386
mp 196 13326 13387
intro 13388
dne 13389
mp 10030 1322 13390
intro 13391
= 112 113
= 1 9408
refl 11004
law 13395
subst 13394 11004 17 11394 13396
subst 13393 0 1 12534 13397
subst 5324 25 5 1322 13398
mp 37 1322 13399
intro 13400
dne 13401
mp 10030 1322 13402
intro 13403
mp 192 13392 13404
intro 13405
dne 13406
mp 10030 1322 13407
intro 13408
gen 13409
mp 107 1322 13410
intro 13411
dne 13412
intro 13413
intro 13414
gen 13415
gen 13416
mp 211 13325 13417
intro 13418
imp 186 89
= 8 168
imp 13421 89
all 13422
imp 13423 89
imp 13420 13424
all 13425
imp 206 13426
all 13427
imp 97 89
imp 13429 12870
all 13430
ind 206
mp 97 1322 10038
intro 13433
dne 13434
intro 13435
gen 13436
mp 13431 13432 13437
= 25 283
imp 13439 89
all 13440
imp 13441 89
spec 175 1 1322
spec 174 17 13443
imp 12927 363
spec 13445 1 1322
imp 635 5569
spec 175 17 1322
spec 13447 1 13448
mp 121 13449 1322
subst 5541 193 5 11774 13450
mp 10030 1322 13451
intro 13452
mp 272 13446 13453
mp 264 13444 13454
subst 12923 193 5 11774 13455
mp 13442 1322 13456
intro 13457
gen 13458
mp 196 13326 13459
intro 13460
dne 13461
mp 13424 1322 13462
intro 13463
spec 97 6 1322
subst 12853 0 1 12534 13465
mp 13424 1322 13466
intro 13467
mp 192 13464 13468
intro 13469
dne 13470
intro 13471
gen 13472
intro 13473
gen 13474
mp 13428 13438 13475
mp 207 13419 13476
intro 13477
= 193 0
imp 13479 89
= 6 193
imp 13481 89
all 13482
imp 13483 89
imp 13480 13484
imp 198 13485
all 13486
= 0 0
imp 13488 89
= 0 193
imp 13490 89
all 13491
imp 13492 89
imp 13489 13493
ind 198
mp 13488 1322 5244
intro 13496
dne 13497
intro 13498
mp 13494 13495 13499
= 193 193
spec 13482 1 1322
mp 13501 13502 3789
intro 13503
intro 13504
intro 13505
gen 13506
mp 13487 13500 13507
mp 199 13478 13508
intro 13509
mp 186 13311 1322
spec 110 1 1322
spec 109 5 13512
subst 4792 5 1 1322 6833
mp 1066 13513 13514
mp 204 13511 13515
mp 6445 6446 13516
intro 13517
intro 13518
gen 13519
gen 13520
mp 190 13510 13521
intro 13522
nz 1
law 13524
+ 5 193
= 13526 3775
+ 1 6
= 13528 3604
= 6 0
imp 13529 13530
+ 1 168
= 13532 13
= 168 5
imp 13533 13534
all 13535
spec 46 193 1322
spec 13536 0 13537
spec 13531 5 13538
+ 17 6
= 13540 1
= 1 11004
refl 3775
law 13543
subst 13542 3775 5 11008 13544
subst 10983 5 3775 13545 1322
+ 17 8562
= 13547 1
+ 17 216
= 13549 10993
spec 8652 51 8653
spec 13550 1 13551
subst 13548 9887 10980 10991 13552
= 13540 25
refl 13526
law 13555
subst 13554 193 216 3787 13556
subst 13541 9886 10980 13553 13557
subst 13541 10980 7 11023 13558
subst 13541 7 3775 13546 13559
mp 13527 13539 13560
mp 13479 13525 13561
mp 89 1322 13562
intro 13563
gen 13564
mp 179 1322 13565
intro 13566
dne 13567
intro 13568
gen 13569
mp 182 13523 13570
intro 13571
spec 5605 1 1322
+ 283 5
= 13574 193
= 1 135
refl 25
law 13577
subst 13576 25 5 1322 13578
subst 4792 5 25 13579 6833
= 13574 1
+ 51 42
s 25
s 135
= 1 13584
= 13584 1
+ 42 51
+ 5 112
+ 13588 51
= 13589 1
+ 1 10984
spec 9888 17 9890
+ 1 11001
+ 5 9404
= 13594 8
refl 13593
law 13596
subst 13595 11001 10984 11389 13597
+ 13588 1
= 13599 8650
spec 22 17 3384
spec 13600 51 13601
subst 13590 13593 13591 13598 13602
subst 13590 13591 13582 13592 13603
s 42
= 1 13589
+ 42 0
s 13607
+ 13588 0
s 13609
= 13610 193
add0 42
law 13612
refl 13608
law 13614
subst 13611 13607 42 13613 13615
addS 42 0
law 13617
subst 13590 13608 13605 13616 13618
refl 13587
law 13620
subst 13606 13587 13605 13619 13621
= 13584 193
spec 3496 1 3497
refl 13583
law 13625
subst 13623 25 42 13624 13626
subst 13586 13605 13587 13622 13627
subst 13586 13587 13582 13604 13628
subst 13585 13583 13582 13629 13626
+ 9197 5
= 13631 1
+ 51 135
= 13633 216
refl 10993
law 13635
subst 13634 25 42 13624 13636
= 13367 13348
spec 10440 17 10441
spec 13638 1 13639
subst 13632 10993 13582 13637 13640
= 13574 13
refl 169
law 13643
subst 13642 168 10984 11404 13644
subst 13581 10992 13582 13641 13645
subst 13581 13582 13583 13630 13646
subst 13575 25 5 13580 13647
mp 170 13573 13648
intro 13649
mp 5607 1322 13650
intro 13651
gen 13652
mp 107 1322 13653
intro 13654
dne 13655
intro 13656
gen 13657
gen 13658
mp 176 13572 13659
intro 13660
spec 130 1 1322
+ 113 5
= 13663 18
= 9120 113
= 5988 112
imp 13665 13666
= 5816 8
= 5815 5
imp 13668 13669
all 13670
spec 40 113 1322
spec 13671 17 13672
spec 13667 5 13673
+ 5988 17
= 13675 1
+ 1 13588
+ 133 5
= 1 13678
= 13678 1
+ 17 127
+ 13681 5
= 13682 1
+ 5 3495
spec 32 112 8668
+ 17 5988
= 13686 25
refl 8650
law 13688
subst 13687 113 3495 13351 13689
+ 13681 1
+ 17 128
= 13691 13692
spec 8303 112 8304
spec 13693 1 13694
subst 13683 8650 13684 13690 13695
subst 13683 13684 13677 13685 13696
= 13678 13
spec 8799 5 8800
refl 159
law 13700
subst 13698 135 13588 13699 13701
subst 13680 13599 13677 13697 13702
subst 13679 159 13677 13703 13701
+ 3495 5
+ 5 127
+ 13706 17
= 13707 1
+ 1 135
+ 5 133
= 13710 8
refl 13709
law 13712
subst 13711 135 13588 13699 13713
+ 13706 1
= 13715 8820
spec 22 112 3384
spec 13716 5 13717
subst 13708 13709 13677 13714 13718
= 13675 42
refl 13663
law 13721
subst 13720 113 3495 13351 13722
subst 13676 13705 13677 13719 13723
subst 13676 13677 159 13704 13724
subst 13676 159 18 1322 13725
mp 13664 13674 13726
mp 114 13662 13727
intro 13728
mp 132 1322 13729
intro 13730
gen 13731
mp 162 1322 13732
intro 13733
dne 13734
intro 13735
gen 13736
gen 13737
gen 13738
mp 167 13661 13739
intro 13740
* 364 112
+ 13742 1
= 13743 146
imp 13744 89
all 13745
imp 13746 89
* 512 127
+ 13748 1
= 13749 13742
imp 13750 89
all 13751
imp 13752 89
+ 9028 5135
+ 13742 13754
= 13755 146
spec 13751 13754 1322
+ 9053 64
+ 13748 13758
= 13759 1291
= 1 8185
refl 475
law 13762
subst 13761 475 127 1322 13763
subst 5174 127 475 13764 5728
* 8185 5
+ 9053 13766
+ 13748 13767
* 8185 1
= 13768 13769
= 1 5988
refl 113
law 13772
subst 13771 113 17 1322 13773
subst 769 17 113 13774 8222
= 13768 1
+ 9028 9168
+ 1450 13777
+ 64 13778
* 475 113
* 8185 5988
= 1 13781
= 13781 1
+ 5 364
* 13784 3495
+ 17 512
* 13786 13706
= 13787 1
+ 64 9028
+ 1450 9168
+ 13789 13790
+ 9052 9053
* 127 512
+ 8246 13793
+ 13792 13794
= 13795 1
+ 9028 13790
+ 64 13797
+ 9053 13794
+ 9052 13799
= 13800 9071
+ 9053 8273
+ 8246 10425
= 13802 13803
spec 11448 1450 11449
spec 13804 9168 13805
refl 13798
law 13807
subst 13801 13797 13778 13806 13808
+ 13792 1
+ 9052 10425
= 13810 13811
spec 9188 9028 9189
spec 13812 13790 13813
subst 13796 13798 13779 13809 13814
* 5 3495
* 364 3495
+ 13816 13817
* 17 13706
* 512 13706
+ 13819 13820
= 13821 1
+ 13789 13817
+ 13792 13820
= 13824 13810
= 13820 1
+ 5176 13742
+ 5363 13748
= 13828 1
+ 1450 13742
+ 8246 13748
= 13831 8273
spec 8885 112 8886
refl 13830
law 13834
subst 13832 13742 9168 13833 13835
+ 1 13748
= 13828 13837
refl 13827
law 13839
subst 13838 5176 1450 8887 13840
subst 13829 13830 13790 13836 13841
* 512 8
+ 5363 8884
= 13843 13844
* 519 8
+ 5390 11592
= 13846 13847
all 13848
spec 74 364 1322
spec 13849 1 13850
spec 13845 112 13851
subst 13826 13827 13790 13842 13852
refl 13823
law 13854
subst 13825 13817 13790 13853 13855
+ 1 13820
= 13821 13857
= 13819 1
+ 59 9028
+ 69 9053
= 13861 11268
refl 13860
law 13863
subst 13862 59 64 10485 13864
spec 8413 1 8414
spec 72 112 13866
subst 13859 13860 13789 13865 13867
refl 13818
law 13869
subst 13858 13816 13789 13868 13870
subst 13822 13823 13791 13856 13871
* 13786 1
+ 70 8884
= 13873 13874
* 135 1
+ 238 59
= 13876 13877
all 13878
spec 80 5 1322
spec 13879 364 13880
spec 13875 3495 13881
subst 13788 13818 13791 13872 13882
subst 13788 13791 13779 13815 13883
* 13784 113
* 13786 5988
= 13886 13873
refl 13885
law 13888
subst 13887 113 3495 13351 13889
* 1 5988
= 13781 13891
spec 8507 5 8508
refl 13780
law 13894
subst 13892 475 13784 13893 13895
subst 13783 13885 13785 13890 13896
subst 13783 13785 13779 13884 13897
subst 13782 13780 13779 13898 13895
+ 1450 9028
+ 64 13900
+ 9168 13901
+ 8246 9053
+ 9052 13903
+ 13793 13904
= 13905 1
+ 9168 13900
+ 64 13907
+ 13793 13903
+ 9052 13909
= 13910 9071
= 13909 1
+ 9168 9028
+ 1450 13913
+ 13793 9053
+ 8246 13915
= 13916 8273
+ 13793 1
+ 1 13793
= 13918 13919
spec 15 9168 1322
spec 13920 9028 13921
refl 13914
law 13923
subst 13917 13913 13777 13922 13924
+ 13793 8273
+ 8246 13918
= 13926 13927
* 364 519
+ 13929 8
+ 13929 1
+ 5 13931
= 13930 13932
all 13933
spec 34 9168 1322
spec 13934 1450 13935
spec 13928 9028 13936
subst 13912 13914 13778 13925 13937
refl 13908
law 13939
subst 13911 13907 13778 13938 13940
+ 13793 9071
+ 9052 13918
= 13942 13943
spec 13934 64 13935
spec 13944 13900 13945
subst 13906 13908 13779 13941 13946
* 475 1
+ 9028 13948
+ 9168 13949
+ 13793 13767
= 13951 13918
= 13767 1
+ 64 1450
+ 9028 13954
+ 9052 8246
+ 9053 13956
= 13957 1
+ 9028 1450
+ 64 13959
+ 9053 8246
+ 9052 13961
= 13962 9071
spec 11269 1450 11270
refl 13960
law 13965
subst 13963 13959 13900 13964 13966
+ 9053 9071
= 13968 13811
spec 11448 64 11449
spec 13969 1450 13970
subst 13958 13960 13901 13967 13971
= 13767 10425
= 13766 1
* 13784 1
* 13786 5
= 13976 1
+ 59 5176
+ 69 5363
= 13979 1
+ 64 5176
+ 9052 5363
= 13982 9071
refl 13981
law 13984
subst 13983 5176 1450 8887 13985
= 13979 8891
refl 13978
law 13988
subst 13987 59 64 10485 13989
subst 13980 13981 13954 13986 13990
spec 13875 1 13881
subst 13977 13978 13954 13991 13992
= 13766 64
refl 13948
law 13995
subst 13994 475 13784 13893 13996
subst 13974 13975 13954 13993 13997
refl 13949
law 13999
subst 13973 13948 13954 13998 14000
subst 13953 13955 13901 13972 14001
refl 13950
law 14003
subst 13952 13949 13901 14002 14004
+ 1 13767
= 13768 14006
+ 13742 13949
refl 14008
law 14009
subst 14007 13742 9168 13833 14010
subst 13776 13950 13902 14005 14011
subst 13776 13902 13779 13947 14012
subst 13776 13779 13780 13899 14013
subst 13770 113 17 13775 14014
subst 13760 475 127 13765 14015
mp 13756 13757 14016
intro 14017
mp 13753 1322 14018
intro 14019
gen 14020
mp 116 1322 14021
intro 14022
dne 14023
mp 13747 1322 14024
intro 14025
gen 14026
mp 131 1322 14027
intro 14028
dne 14029
intro 14030
intro 14031
gen 14032
gen 14033
gen 14034
gen 14035
mp 158 13741 14036
intro 14037
+ 364 112
+ 14039 1
= 14040 133
imp 14041 89
all 14042
imp 14043 89
+ 512 127
+ 14045 1
= 14046 14039
imp 14047 89
all 14048
imp 14049 89
+ 14039 8
= 14051 133
spec 14048 8 1322
+ 14045 18
= 14054 3495
+ 8185 1
= 14054 14056
= 14054 1
+ 112 364
+ 5 14059
+ 1 14060
+ 475 113
+ 8185 5988
= 1 14063
= 14063 1
+ 13784 3495
+ 13786 13706
= 14067 1
+ 1 14059
+ 5 14069
spec 32 14059 8668
+ 364 3495
+ 5 14072
+ 512 13706
+ 17 14074
= 14075 25
= 14074 1
+ 1 14039
+ 5 14045
= 14079 8
spec 8507 112 8508
refl 14078
law 14082
subst 14080 14039 14059 14081 14083
+ 512 8
+ 5 1511
= 14085 14086
+ 519 8
+ 5 4923
= 14088 14089
all 14090
spec 34 364 1322
spec 14091 1 14092
spec 14087 112 14093
subst 14077 14078 14069 14084 14094
refl 14073
law 14096
subst 14076 14072 14069 14095 14097
+ 13786 1
+ 17 1511
= 14099 14100
spec 8303 364 8304
spec 14101 3495 14102
subst 14068 14073 14070 14098 14103
subst 14068 14070 14061 14071 14104
+ 13784 113
+ 13786 5988
= 14107 14099
refl 14106
law 14109
subst 14108 113 3495 13351 14110
+ 1 5988
= 14063 14112
refl 14062
law 14114
subst 14113 475 13784 13893 14115
subst 14065 14106 14066 14111 14116
subst 14065 14066 14061 14105 14117
subst 14064 14062 14061 14118 14115
+ 14059 13
+ 127 512
+ 14121 8354
= 14122 1
+ 1 13784
+ 112 14124
+ 5 13786
+ 127 14126
= 14127 1
+ 112 13784
+ 1 14129
+ 127 13786
+ 5 14131
= 14132 8
+ 127 25
= 14134 13692
spec 8811 5 8812
spec 14135 364 14136
refl 14130
law 14138
subst 14133 14129 14060 14137 14139
spec 8821 13784 8822
subst 14128 14130 14061 14140 14141
+ 364 13
+ 112 14143
+ 512 8354
+ 127 14145
= 14146 128
= 14145 1
+ 1 475
+ 5 8185
= 14150 8
refl 14149
law 14152
subst 14151 475 13784 13893 14153
spec 14087 5 14093
subst 14148 14149 14124 14154 14155
refl 14144
law 14157
subst 14147 14143 14124 14156 14158
+ 14121 1
+ 127 1511
= 14160 14161
+ 475 1
= 14163 8808
all 14164
spec 23 112 1322
spec 14165 364 14166
spec 14162 13 14167
subst 14123 14144 14125 14159 14168
subst 14123 14125 14061 14142 14169
+ 14059 8
+ 14121 18
= 14172 14160
refl 14171
law 14174
subst 14173 8 13 8610 14175
+ 1 18
= 14054 14177
refl 14051
law 14179
subst 14178 14039 14059 14081 14180
subst 14058 14171 14120 14176 14181
subst 14058 14120 14061 14170 14182
subst 14058 14061 14062 14119 14183
subst 14057 113 17 13775 14184
subst 14055 475 127 13765 14185
mp 14052 14053 14186
intro 14187
mp 14050 1322 14188
intro 14189
gen 14190
mp 116 1322 14191
intro 14192
dne 14193
mp 14044 1322 14194
intro 14195
gen 14196
mp 131 1322 14197
intro 14198
dne 14199
intro 14200
intro 14201
gen 14202
gen 14203
gen 14204
gen 14205
mp 145 14038 14206
intro 14207
= 8819 17
spec 5588 8 1322
+ 364 18
= 14211 1
= 14211 13
= 1 5815
subst 14214 5988 112 1322 5995
subst 3194 112 5988 14215 3346
+ 1 13706
+ 5815 5
= 1 14218
= 14218 1
+ 6188 5
= 14221 1
+ 5 5715
spec 32 127 8668
+ 17 475
= 14225 25
spec 8575 1 8576
refl 8820
law 14228
subst 14226 128 5715 14227 14229
+ 6188 1
+ 17 5586
= 14231 14232
spec 8303 127 8304
spec 14233 1 14234
subst 14222 8820 14223 14230 14235
subst 14222 14223 14217 14224 14236
= 14218 13
spec 8575 5 8576
refl 9120
law 14240
subst 14238 5988 13706 14239 14241
subst 14220 13715 14217 14237 14242
subst 14219 9120 14217 14243 14241
+ 127 13
+ 364 8354
= 14246 1
+ 5 5815
= 14248 8
refl 14112
law 14250
subst 14249 5988 13706 14239 14251
all 14087
spec 34 127 1322
spec 14253 1 14254
spec 8810 5 14255
subst 14247 14112 14217 14252 14256
= 14211 5586
refl 8819
law 14259
subst 14258 8 13 8610 14260
subst 14212 14245 14217 14257 14261
subst 14212 14217 9120 14244 14262
subst 14213 5988 112 14216 14263
subst 14212 113 17 13775 14264
mp 14209 14210 14265
intro 14266
mp 5590 1322 14267
intro 14268
gen 14269
mp 116 1322 14270
intro 14271
dne 14272
mp 7860 1322 14273
intro 14274
gen 14275
mp 116 1322 14276
intro 14277
dne 14278
intro 14279
intro 14280
gen 14281
gen 14282
gen 14283
mp 126 14208 14284
intro 14285
= 3775 1
spec 106 0 1322
= 11004 1
subst 14289 5 1 1322 11008
mp 14287 14288 14290
intro 14291
intro 14292
gen 14293
gen 14294
mp 111 14286 14295
intro 14296
= 3768 193
spec 100 51 1322
subst 3773 216 193 3790 3770
mp 14298 14299 14300
intro 14301
gen 14302
mp 103 14297 14303
intro 14304
spec 95 1 1322
mp 3 14306 5268
intro 14307
gen 14308
mp 98 14305 14309
intro 14310
= 3604 1
spec 90 0 1322
mp 14312 14313 3606
intro 14314
gen 14315
mp 93 14311 14316
intro 14317
* 69 193
* 5 193
* 17 14320
= 14319 14321
imp 84 14322
all 14323
* 59 0
* 1 0
* 5 14326
= 14325 14327
ind 84
* 69 0
= 14330 1
* 5 0
* 17 0
= 14333 70
= 1 14332
mul0 1
law 14336
refl 14326
law 14338
subst 14335 14326 0 14337 14339
refl 14332
law 14341
subst 14334 0 14326 14340 14342
= 1 14333
mul0 5
law 14345
subst 14344 14332 0 14346 14342
subst 1796 14332 14327 14343 14347
mul0 59
law 14349
subst 14331 0 14327 14348 14350
mp 14328 14329 14351
* 348 6
= 14353 1
+ 82 69
* 348 5
+ 14356 348
= 14357 1
+ 83 69
+ 11697 348
= 14360 1
+ 59 5
* 17 14362
+ 69 17
* 112 14364
= 14365 238
* 17 6
= 1 14367
mulS 5 1
law 14369
refl 14320
law 14371
subst 14368 14320 14362 14370 14372
refl 14363
law 14374
subst 14366 14362 14320 14373 14375
= 1 14365
* 112 783
+ 11697 238
= 14378 14379
spec 9255 59 9256
spec 14380 5 14381
subst 14377 14363 14359 14382 14375
subst 14361 14363 14321 14376 14383
= 14357 10785
refl 14355
law 14386
subst 14385 82 83 1322 14387
subst 14358 14359 14321 14384 14388
mulS 69 1
law 14390
subst 14354 14355 14321 14389 14391
intro 14392
gen 14393
mp 14324 14352 14394
gen 14395
gen 14396
mp 87 14318 14397
intro 14398
+ 112 17
* 14400 5
= 14401 1
* 1 18
* 5 14400
= 14404 1
+ 5273 64
+ 9028 9052
= 14407 1
+ 70 64
+ 148 9052
+ 148 1
= 14410 14411
spec 66 1 1322
spec 65 5 14413
refl 14409
law 14415
subst 14412 64 59 14414 14416
+ 1 9052
= 14407 14418
spec 65 17 14413
refl 14406
law 14421
subst 14419 5273 70 14420 14422
subst 14408 14409 77 14417 14423
* 5 113
+ 9028 59
= 14425 14426
spec 73 17 8450
spec 14427 5 14428
subst 14405 14406 77 14424 14429
* 14400 1
* 1 14400
= 14431 14432
spec 66 18 1322
spec 14433 1 14434
subst 14402 14403 77 14430 14435
gen 14436
gen 14437
gen 14438
mp 81 14399 14439
intro 14440
* 17 13526
* 17 193
+ 69 14443
= 14442 14444
imp 72 14445
all 14446
* 5 3604
+ 59 14332
= 14448 14449
ind 72
* 17 3775
= 14452 1
= 69 1
+ 59 0
+ 69 0
= 14456 783
refl 14455
law 14458
subst 14457 0 14332 14347 14459
= 1 14456
add0 59
law 14462
subst 14461 14455 59 14463 14459
subst 14454 14455 14449 14460 14464
= 14452 70
refl 14448
law 14467
subst 14466 3604 1 3606 14468
subst 14453 59 14449 14465 14469
mp 14450 14451 14470
* 112 13540
= 14472 1
* 17 9
s 18
* 112 14475
= 14476 1
+ 68 17
* 112 18
+ 14479 112
= 14480 1
+ 71 17
+ 348 148
+ 14483 112
= 14484 1
+ 70 17
+ 69 14486
+ 148 112
+ 348 14488
= 14489 757
* 112 6
= 1 14491
mulS 17 1
law 14493
refl 14443
law 14495
subst 14492 14443 14486 14494 14496
refl 14487
law 14498
subst 14490 14486 14443 14497 14499
+ 14483 1
+ 348 14411
= 14501 14502
+ 5328 1
+ 721 8
= 14504 14505
all 14506
spec 23 69 1322
spec 14507 70 14508
spec 14503 17 14509
subst 14485 14487 14444 14500 14510
= 14480 3495
refl 14478
law 14513
subst 14512 68 71 1322 14514
subst 14481 14482 14444 14511 14515
mulS 17 8
law 14517
subst 14477 14478 14444 14516 14518
= 14472 238
addS 5 1
law 14521
refl 14442
law 14523
subst 14520 13526 9 14522 14524
subst 14473 14474 14444 14519 14525
intro 14526
gen 14527
mp 14447 14471 14528
gen 14529
gen 14530
mp 75 14441 14531
intro 14532
= 14320 12554
imp 65 14534
all 14535
= 14326 48
ind 65
= 14332 1
= 1 5271
spec 49 1 1322
refl 48
law 14542
subst 14540 48 0 14541 14543
subst 14539 0 48 14544 14337
mp 14537 14538 14545
= 14367 1
= 14364 1
+ 64 5
* 6 17
= 1 14550
spec 62 1 1322
spec 61 5 14552
refl 12554
law 14554
subst 14551 12554 14549 14553 14555
= 14364 42
refl 14362
law 14558
subst 14557 59 64 1322 14559
subst 14548 14549 12554 14556 14560
subst 14547 14362 12554 14561 14370
intro 14562
gen 14563
mp 14536 14546 14564
gen 14565
mp 67 14533 14566
intro 14567
* 6 193
+ 14320 193
= 14569 14570
imp 61 14571
all 14572
+ 14326 0
= 12677 14574
ind 61
= 12681 1
+ 14332 0
= 1 14578
add0 14326
law 14580
refl 14574
law 14582
subst 14579 14574 14326 14581 14583
subst 1796 14326 14574 14584 14340
subst 14577 0 14574 14585 12685
mp 14575 14576 14586
* 168 6
= 14588 1
+ 5620 168
= 14590 1
+ 60 6
+ 69 5
+ 14593 168
= 14594 1
+ 60 5
s 14596
+ 14593 17
s 14598
= 14599 1
+ 14362 1
s 14601
+ 14364 5
s 14603
= 14604 1
+ 14362 193
+ 14364 6
= 14607 13528
refl 14606
law 14609
subst 14608 14362 14320 14373 14610
= 1 14607
addS 14362 1
law 14613
subst 14612 14606 14602 14614 14610
subst 14605 14606 14570 14611 14615
= 14599 193
+ 14593 1
+ 783 5
= 14618 14619
+ 445 1
+ 757 5
= 14621 14622
all 14623
spec 29 59 1322
spec 14624 1 14625
spec 14620 5 14626
refl 14597
law 14628
subst 14617 14596 14601 14627 14629
subst 14600 14602 14570 14616 14630
addS 60 5
law 14632
subst 14595 14597 14570 14631 14633
= 14590 13532
subst 14635 58 60 1322 12807
subst 14591 14592 14570 14634 14636
mulS 6 1
law 14638
subst 14589 12805 14570 14637 14639
intro 14640
gen 14641
mp 14573 14587 14642
gen 14643
mp 63 14568 14644
intro 14645
* 51 193
= 14647 193
imp 56 14648
all 14649
* 51 0
= 14651 0
ind 56
mul0 51
law 14654
mp 14652 14653 14655
* 51 6
= 14657 1
+ 55 51
+ 1042 51
= 14660 1
+ 55 0
s 14662
+ 1042 0
s 14664
= 14665 1
s 55
s 1042
= 14668 193
refl 14667
law 14670
subst 14669 55 1 1322 14671
= 14665 193
add0 55
law 14674
refl 14663
law 14676
subst 14673 14662 55 14675 14677
subst 14666 14667 193 14672 14678
addS 55 0
law 14680
subst 14661 14663 193 14679 14681
mulS 51 1
law 14683
subst 14658 14659 193 14682 14684
intro 14685
gen 14686
mp 14650 14656 14687
mp 57 14646 14688
intro 14689
= 8396 1
+ 14326 1
+ 14332 5
= 14693 1
= 14693 13
refl 14692
law 14696
subst 14695 14326 0 14337 14697
subst 14694 2 1 5268 14698
mulS 1 0
law 14700
subst 14691 14692 1 14699 14701
gen 14702
mp 54 14690 14703
intro 14704
* 0 193
= 14706 0
imp 49 14707
all 14708
= 1074 0
ind 49
mp 14710 14711 3609
* 0 6
= 14713 1
+ 48 0
+ 5271 0
= 14716 1
add0 48
law 14718
subst 14717 48 0 1322 14719
mulS 0 1
law 14721
subst 14714 14715 0 14720 14722
intro 14723
gen 14724
mp 14709 14712 14725
mp 50 14705 14726
intro 14727
= 113 25
imp 14729 4241
= 128 8
imp 14731 5348
all 14732
spec 40 17 1322
spec 14733 5 14734
spec 14730 1 14735
= 135 1
= 13588 1
spec 14 5 3769
subst 14738 13 8 14739 1322
subst 14737 42 8 14740 13624
mp 36 14736 14741
intro 14742
gen 14743
gen 14744
gen 14745
mp 47 14728 14746
intro 14747
+ 17 193
= 14749 13526
imp 14750 37
imp 38 14751
all 14752
= 3775 3604
imp 14754 104
ind 38
subst 14289 3604 1 3606 1322
subst 738 3775 1 14757 13545
intro 14758
mp 14755 14756 14759
= 13583 9
inj 25 8
law 14762
+ 112 6
= 14764 1
subst 14765 13526 9 14522 1322
= 1 14764
addS 17 1
law 14768
refl 14749
law 14770
subst 14767 14749 13583 14769 14771
subst 13586 14749 9 14766 14772
mp 14761 14763 14773
mp 36 1322 14774
intro 14775
intro 14776
gen 14777
mp 14753 14760 14778
gen 14779
gen 14780
mp 41 14748 14781
intro 14782
+ 112 18
= 14784 1
+ 14400 5
= 14786 1
+ 8354 1
+ 17 112
+ 14789 1
= 14790 9098
spec 8303 17 8304
spec 14791 1 14792
= 14786 13
spec 3496 5 3497
refl 19
law 14796
subst 14794 18 8354 14795 14797
subst 14787 14788 31 14793 14798
= 1 14786
+ 14400 1
= 14801 9097
spec 9122 5 9123
spec 14802 1 14803
subst 14800 19 20 14804 14797
subst 14785 19 31 14799 14805
gen 14806
gen 14807
gen 14808
mp 35 14783 14809
intro 14810
+ 17 13
+ 135 17
= 1 14813
spec 9122 1 9123
spec 8302 5 14815
refl 26
law 14817
subst 14814 26 14812 14816 14818
= 14784 113
refl 20
law 14821
subst 14820 8 13 8610 14822
subst 14785 14812 26 14819 14823
subst 14787 20 26 14824 14804
gen 14825
gen 14826
gen 14827
mp 30 14811 14828
intro 14829
+ 18 193
+ 17 13526
= 14831 14832
imp 21 14833
all 14834
+ 8 0
+ 5 3604
= 14836 14837
ind 21
+ 18 0
= 14840 1
= 18 25
= 1 3775
refl 3604
law 14844
subst 14843 3604 1 3606 14845
refl 8
law 14847
subst 14842 1 3604 14846 14848
add0 8
law 14850
subst 14841 8 14837 14849 14851
mp 14838 14839 14852
+ 14400 6
= 14854 1
s 19
s 14786
= 14857 1
s 20
s 14784
= 14860 1
+ 17 9
+ 112 14475
= 14863 113
= 1 13540
subst 14865 13526 9 14522 13556
refl 14862
law 14867
subst 14864 9 13526 14866 14868
= 1 14863
addS 17 8
law 14871
subst 14870 14862 14859 14872 14868
subst 14861 14862 14832 14869 14873
= 14857 193
refl 14856
law 14876
subst 14875 19 20 1322 14877
subst 14858 14859 14832 14874 14878
addS 18 1
law 14880
subst 14855 14856 14832 14879 14881
intro 14882
gen 14883
mp 14835 14853 14884
gen 14885
gen 14886
mp 24 14830 14887
intro 14888
= 13526 10975
imp 14 14890
all 14891
= 3604 2
ind 14
+ 0 5
= 1 14895
refl 2
law 14897
subst 14896 2 1 5268 14898
subst 14287 1 2 14899 3606
mp 14893 14894 14900
= 14475 1
s 13
= 1 10978
spec 11 1 1322
spec 10 5 14905
subst 14904 10975 14903 14906 11029
= 14475 193
refl 9
law 14909
subst 14908 8 13 1322 14910
subst 14902 14903 10975 14907 14911
subst 13541 9 10975 14912 14522
intro 14913
gen 14914
mp 14892 14901 14915
gen 14916
mp 16 14889 14917
intro 14918
+ 6 193
s 13526
= 14920 14921
imp 10 14922
all 14923
+ 193 0
= 14925 3774
ind 10
+ 6 0
= 14928 1
subst 13481 1 3604 14846 3789
add0 193
law 14931
subst 14929 193 3774 14930 14932
mp 14926 14927 14933
+ 168 6
= 14935 1
s 7
s 10981
= 14938 1
s 9
s 14475
= 14941 193
refl 14940
law 14943
subst 14942 9 13526 14866 14944
= 14938 193
refl 14937
law 14947
subst 14946 7 9 1322 14948
subst 14939 14940 14921 14945 14949
addS 6 1
law 14951
subst 14936 14937 14921 14950 14952
intro 14953
gen 14954
mp 14924 14934 14955
gen 14956
mp 12 14919 14957
intro 14958
+ 0 193
= 14960 193
imp 3 14961
all 14962
+ 0 0
= 14964 0
ind 3
add0 0
law 14967
mp 14965 14966 14968
+ 0 6
= 14970 1
s 2
s 14895
= 14973 193
refl 14972
law 14975
subst 14974 2 1 1322 14976
addS 0 1
law 14978
subst 14971 14972 193 14977 14979
intro 14980
gen 14981
mp 14963 14969 14982
mp 4 14959 14983"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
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
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((n5 = 0) → (n10 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((((n5 * n10) + n13) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((n5 = 0) → (n11 = n12)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n11) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = n7)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))) → False)) → False) → False)) → False))))) → (n3 = n2)))))))) → ((((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n6) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n6) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + (n7 * n13)))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n16 + (n7 * n14)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 * n7)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n15 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → (n9 = (n10 + (n11 * n8)))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (∃ n12 : Nat, ((((n5 = 0) → (n10 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) ∧ (((n5 * n10) + n13) = n12))))) ∧ ((((n5 = 0) → (n11 = n12)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n11) = n12))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12))))))))))))))) → (n6 = n7)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))))))))) → (n3 = n2)))))))) ∧ ((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n6) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n6) * n5))) + n11)))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)))) → (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + (n7 * n13)))))) ∧ (((∃ n17 : Nat, (((Nat.succ (n16 + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n16 + (n7 * n14)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 * n7)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n15 * n7)))))))))))))))) → (n9 = (n10 + (n11 * n8)))))))))))))))))))))))))) :=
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
