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
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
= 10 0
v n1
= 12 0
imp 11 13
s 12
+ 15 2
v n5
= 16 17
imp 18 6
all 19
imp 20 6
v n2
* 4 22
+ 23 2
* 4 10
= 24 25
imp 26 6
imp 21 27
imp 28 6
imp 29 6
all 30
imp 31 6
imp 9 32
imp 33 6
imp 14 34
imp 35 6
* 10 22
= 2 37
imp 11 38
= 16 4
imp 40 6
all 41
imp 42 6
* 4 2
+ 44 12
= 45 25
imp 46 6
all 47
imp 48 6
imp 49 6
imp 43 50
imp 51 6
imp 9 52
imp 53 6
imp 39 54
imp 55 6
= 12 22
= 2 0
imp 58 6
imp 57 59
imp 60 6
imp 56 61
imp 36 62
imp 9 63
all 64
all 65
all 66
all 67"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 0
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 7 109
imp 269 76
all 270
imp 271 76
* 94 17
+ 273 1
= 274 109
imp 275 76
imp 272 276
imp 277 76
imp 278 76
all 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
imp 262 164
+ 130 1
= 287 109
imp 288 76
imp 272 289
imp 290 76
imp 291 76
all 292
imp 293 76
imp 268 294
imp 295 76
imp 286 296
imp 297 76
imp 298 86
imp 285 299
all 300
all 301
all 302
all 303
= 7 94
imp 305 76
all 306
imp 307 76
+ 62 1
= 309 94
imp 310 76
imp 308 311
imp 312 76
imp 313 285
all 314
all 315
all 316
all 317
= 5 94
imp 262 319
= 142 94
imp 321 76
all 322
imp 323 76
* 94 1
+ 325 17
= 326 109
imp 327 76
all 328
imp 329 76
imp 330 76
imp 324 331
imp 332 76
imp 268 333
imp 334 76
imp 320 335
imp 336 76
= 1 94
imp 262 338
+ 325 5
= 340 109
imp 341 76
all 342
imp 343 76
imp 344 76
imp 308 345
imp 346 76
imp 268 347
imp 348 76
imp 339 349
imp 350 76
imp 351 86
imp 337 352
all 353
all 354
all 355
all 356
imp 313 351
all 358
all 359
all 360
all 361
= 5 17
hyp
= 94 0
imp 365 262
= 190 109
imp 367 76
all 368
imp 369 76
+ 233 1
= 371 233
imp 372 76
imp 242 373
imp 374 76
imp 375 76
all 376
imp 377 76
imp 370 378
imp 379 76
imp 366 380
imp 381 76
imp 365 263
= 129 233
imp 384 76
imp 242 385
imp 386 76
imp 387 76
all 388
imp 389 76
imp 370 390
imp 391 76
imp 383 392
imp 393 76
= 109 0
imp 395 262
= 190 206
imp 397 76
all 398
imp 399 76
v n6
= 7 401
imp 402 76
all 403
imp 404 76
* 206 94
+ 406 1
* 206 109
= 407 408
imp 409 76
imp 405 410
imp 411 76
imp 412 76
all 413
imp 414 76
imp 400 415
imp 416 76
imp 396 417
imp 418 76
imp 395 164
* 206 5
+ 421 1
= 422 408
imp 423 76
imp 405 424
imp 425 76
imp 426 76
all 427
imp 428 76
imp 400 429
imp 430 76
imp 420 431
imp 432 76
imp 433 250
imp 419 434
= 206 0
imp 436 263
= 190 401
imp 438 76
all 439
imp 440 76
v n7
= 7 442
imp 443 76
all 444
imp 445 76
* 401 17
+ 447 1
* 401 206
= 448 449
imp 450 76
imp 446 451
imp 452 76
imp 453 76
all 454
imp 455 76
imp 441 456
imp 457 76
imp 437 458
imp 459 76
imp 436 164
* 401 5
+ 462 1
= 463 449
imp 464 76
imp 446 465
imp 466 76
imp 467 76
all 468
imp 469 76
imp 441 470
imp 471 76
imp 461 472
imp 473 76
imp 474 86
imp 460 475
all 476
* 442 401
= 274 478
imp 479 76
imp 272 480
imp 481 76
imp 482 76
all 483
imp 484 76
imp 268 485
imp 486 76
imp 264 487
imp 488 76
= 287 478
imp 490 76
imp 272 491
imp 492 76
imp 493 76
all 494
imp 495 76
imp 268 496
imp 497 76
imp 286 498
imp 499 76
imp 500 86
imp 489 501
all 502
all 503
spec 303 273 364
spec 504 94 505
spec 477 5 506
spec 435 17 507
mp 394 508 364
+ 273 0
= 510 273
imp 511 76
imp 370 512
imp 513 76
imp 395 365
+ 408 1
= 516 408
imp 517 76
imp 405 518
imp 519 76
imp 520 76
all 521
imp 522 76
imp 400 523
imp 524 76
imp 515 525
imp 526 76
imp 375 527
imp 426 460
all 529
= 309 449
imp 531 76
imp 308 532
imp 533 76
imp 534 489
all 535
all 536
spec 317 273 364
spec 537 94 538
spec 530 17 539
spec 528 0 540
mp 370 364 364
+ 233 0
= 543 1
* 17 94
= 1 233
* 109 1
* 1 109
= 547 548
spec 59 94 364
spec 549 17 550
refl 273
law 552
subst 546 273 545 551 553
+ 545 0
add0 545
law 556
+ 1 0
= 543 558
refl 510
law 560
subst 559 273 545 551 561
subst 544 555 545 557 562
subst 544 545 273 554 563
mp 511 542 564
intro 565
mp 514 541 566
mp 382 509 567
mp 363 364 568
= 0 273
imp 365 570
+ 547 0
= 572 233
imp 573 76
all 574
imp 575 76
imp 576 76
imp 370 577
imp 578 76
imp 370 579
imp 580 76
imp 571 581
imp 582 76
= 1 273
imp 365 584
+ 547 5
= 586 233
imp 587 76
all 588
imp 589 76
imp 590 76
imp 272 591
imp 592 76
imp 370 593
imp 594 76
imp 585 595
imp 596 76
= 5 233
imp 395 598
= 142 206
imp 600 76
all 601
imp 602 76
* 206 1
+ 604 17
= 605 408
imp 606 76
all 607
imp 608 76
imp 609 76
imp 603 610
imp 611 76
imp 400 612
imp 613 76
imp 599 614
imp 615 76
imp 395 546
+ 604 5
= 618 408
imp 619 76
all 620
imp 621 76
imp 622 76
imp 242 623
imp 624 76
imp 400 625
imp 626 76
imp 617 627
imp 628 76
imp 629 86
imp 616 630
= 5 408
imp 436 632
= 142 401
imp 634 76
all 635
imp 636 76
* 401 1
+ 638 17
= 639 449
imp 640 76
all 641
imp 642 76
imp 643 76
imp 637 644
imp 645 76
imp 441 646
imp 647 76
imp 633 648
imp 649 76
= 1 408
imp 436 651
+ 638 5
= 653 449
imp 654 76
all 655
imp 656 76
imp 657 76
imp 405 658
imp 659 76
imp 441 660
imp 661 76
imp 652 662
imp 663 76
imp 664 86
imp 650 665
all 666
= 5 449
imp 262 668
= 326 478
imp 670 76
all 671
imp 672 76
imp 673 76
imp 324 674
imp 675 76
imp 268 676
imp 677 76
imp 669 678
imp 679 76
= 1 449
imp 262 681
= 340 478
imp 683 76
all 684
imp 685 76
imp 686 76
imp 308 687
imp 688 76
imp 268 689
imp 690 76
imp 682 691
imp 692 76
imp 693 86
imp 680 694
all 695
all 696
spec 356 273 364
spec 697 94 698
spec 667 1 699
spec 631 0 700
mp 597 701 364
imp 375 629
imp 426 664
all 704
imp 534 693
all 706
all 707
spec 361 273 364
spec 708 94 709
spec 705 17 710
spec 703 0 711
mp 514 712 566
mp 583 702 713
mp 164 569 714
intro 715
intro 716
intro 717
intro 718
gen 719
gen 720
gen 721
gen 722
intro 723
= 0 17
= 0 1
imp 726 76
imp 194 727
spec 162 0 364
spec 728 17 729
= 190 6
imp 731 76
all 732
imp 733 76
= 190 141
imp 735 76
all 736
imp 737 76
imp 159 194
imp 738 739
= 190 17
imp 741 76
all 742
imp 743 76
imp 90 194
imp 744 745
all 746
spec 107 189 364
spec 747 166 748
spec 740 17 749
imp 84 734
spec 148 0 364
spec 751 1 752
spec 84 1 364
mp 84 753 754
mp 734 750 755
mp 308 364 364
intro 757
intro 758
mp 312 364 759
intro 760
dne 761
mp 308 756 762
mp 268 730 763
refl 17
law 765
subst 338 17 0 364 766
mp 725 764 767
intro 768
dne 769
intro 770
mp 339 364 771
mp 308 364 762
spec 342 5 364
mp 310 364 364
intro 775
intro 776
mp 312 364 777
intro 778
dne 779
mp 310 774 780
intro 781
mp 344 773 782
intro 783
intro 784
mp 348 772 785
intro 786
intro 787
gen 788
gen 789
gen 790
gen 791
mp 362 724 792
intro 793
imp 262 76
= 228 109
imp 796 76
all 797
imp 798 76
imp 799 328
imp 800 76
= 142 109
imp 802 76
all 803
imp 804 76
+ 547 17
= 806 206
imp 807 76
all 808
imp 809 76
imp 810 76
imp 805 811
imp 812 76
= 94 17
imp 232 808
imp 815 76
imp 814 76
imp 86 817
= 205 206
imp 819 76
all 820
imp 821 76
+ 243 94
= 823 206
imp 824 76
imp 822 825
imp 826 76
+ 207 1
= 828 401
imp 829 76
all 830
imp 831 76
* 206 17
+ 833 109
= 834 401
imp 835 76
imp 832 836
imp 837 76
= 422 401
imp 839 76
imp 405 840
imp 841 76
= 109 1
imp 843 76
imp 37 844
imp 845 76
imp 842 846
imp 838 847
s 401
+ 849 1
= 850 442
imp 851 76
all 852
imp 853 76
* 401 94
+ 855 206
= 856 442
imp 857 76
imp 854 858
imp 859 76
= 463 442
imp 861 76
imp 446 862
imp 863 76
= 206 1
imp 865 76
imp 249 866
imp 867 76
imp 864 868
imp 860 869
all 870
v n8
= 228 872
imp 873 76
all 874
imp 875 76
* 442 109
+ 877 17
= 878 872
imp 879 76
imp 876 880
imp 881 76
= 7 872
imp 883 76
all 884
imp 885 76
* 442 5
+ 887 1
= 888 872
imp 889 76
imp 886 890
imp 891 76
= 109 5
imp 893 251
imp 894 76
imp 892 895
imp 882 896
all 897
all 898
v n9
= 228 900
imp 901 76
all 902
imp 903 76
* 872 94
+ 905 17
= 906 900
imp 907 76
imp 904 908
imp 909 76
= 7 900
imp 911 76
all 912
imp 913 76
* 872 5
+ 915 1
= 916 900
imp 917 76
imp 914 918
imp 919 76
imp 920 253
imp 910 921
all 922
all 923
all 924
v n10
= 234 926
imp 927 76
imp 232 928
imp 929 76
= 244 926
imp 931 76
imp 242 932
imp 933 76
imp 934 253
imp 930 935
all 936
all 937
all 938
all 939
spec 260 206 364
spec 940 109 941
spec 925 5 942
spec 899 94 943
spec 871 1 944
spec 848 17 945
mp 827 946 364
mp 816 947 364
mp 814 364 364
intro 949
intro 950
mp 818 948 951
intro 952
dne 953
intro 954
mp 232 364 364
mp 807 956 364
intro 957
mp 816 955 958
mp 814 364 959
intro 960
gen 961
mp 809 364 962
intro 963
dne 964
intro 965
mp 810 364 364
intro 967
intro 968
mp 812 364 969
intro 970
dne 971
mp 810 966 972
intro 973
mp 805 364 364
intro 975
intro 976
mp 812 364 977
intro 978
dne 979
mp 805 974 980
intro 981
= 5 109
imp 365 983
imp 370 813
imp 985 76
imp 984 986
mp 985 364 364
intro 988
intro 989
mp 987 364 990
intro 991
dne 992
= 0 94
imp 994 76
= 2 109
imp 996 76
all 997
imp 998 76
imp 727 194
imp 84 1000
spec 183 0 364
spec 1001 94 1002
spec 84 94 364
mp 999 1003 1004
refl 0
law 1006
subst 164 0 94 364 1007
mp 365 364 1008
intro 1009
mp 995 1005 1010
mp 370 993 1011
mp 813 982 1012
intro 1013
mp 799 364 364
mp 327 1015 364
intro 1016
mp 801 1014 1017
mp 37 364 1018
intro 1019
gen 1020
mp 329 364 1021
intro 1022
dne 1023
intro 1024
mp 330 364 364
intro 1026
intro 1027
mp 332 364 1028
intro 1029
dne 1030
mp 330 1025 1031
intro 1032
mp 324 364 364
intro 1034
intro 1035
mp 332 364 1036
intro 1037
dne 1038
mp 324 1033 1039
intro 1040
mp 334 364 364
intro 1042
intro 1043
mp 336 364 1044
intro 1045
dne 1046
imp 725 76
= 2 94
imp 1049 76
all 1050
imp 1051 76
spec 1001 17 1002
spec 84 17 364
mp 1052 1053 1054
subst 164 0 17 364 1007
mp 262 364 1056
intro 1057
mp 1048 1055 1058
mp 268 1047 1059
mp 333 1041 1060
mp 86 364 1061
intro 1062
= 1 5
mp 339 364 364
intro 1065
intro 1066
mp 350 364 1067
intro 1068
dne 1069
mp 262 1070 364
refl 1
law 1072
subst 1064 1 94 1071 1073
mp 320 364 364
intro 1075
intro 1076
mp 336 364 1077
intro 1078
dne 1079
mp 262 1080 364
subst 250 94 1 1074 1081
mp 86 364 1082
intro 1083
mp 795 1063 1084
intro 1085
dne 1086
intro 1087
intro 1088
gen 1089
gen 1090
gen 1091
gen 1092
mp 357 794 1093
intro 1094
mp 264 364 771
spec 279 1 364
mp 313 1097 364
intro 1098
intro 1099
mp 282 1096 1100
intro 1101
intro 1102
gen 1103
gen 1104
gen 1105
gen 1106
mp 318 1095 1107
intro 1108
mp 282 364 364
intro 1110
intro 1111
mp 284 364 1112
intro 1113
dne 1114
mp 268 1115 1059
= 129 206
imp 1117 76
imp 242 1118
imp 1119 76
imp 1120 76
all 1121
imp 1122 76
imp 370 1123
imp 1124 76
imp 383 1125
mp 1124 364 364
intro 1127
intro 1128
mp 1126 364 1129
intro 1130
dne 1131
mp 370 1132 1011
imp 814 160
+ 233 5
= 1135 206
imp 1136 76
imp 603 1137
imp 1138 76
= 228 401
imp 1140 76
all 1141
imp 1142 76
+ 408 17
= 1144 401
imp 1145 76
imp 1143 1146
imp 1147 76
= 407 401
imp 1149 76
imp 405 1150
imp 1151 76
= 109 94
imp 1153 251
imp 1154 76
imp 1152 1155
imp 1148 1156
= 205 442
imp 1158 76
all 1159
imp 1160 76
+ 449 94
= 1162 442
imp 1163 76
imp 1161 1164
imp 1165 76
= 206 5
= 94 1
imp 1168 76
imp 1167 1169
imp 1170 76
imp 864 1171
imp 1166 1172
all 1173
+ 478 17
= 1175 872
imp 1176 76
imp 876 1177
imp 1178 76
= 401 5
imp 1180 251
imp 1181 76
imp 892 1182
imp 1179 1183
all 1184
all 1185
spec 925 94 942
spec 1186 5 1187
spec 1174 17 1188
spec 1157 1 1189
mp 1139 1190 364
mp 1120 1191 364
mp 1134 1192 951
intro 1193
dne 1194
intro 1195
mp 1117 364 364
intro 1197
intro 1198
mp 1119 364 1199
intro 1200
dne 1201
mp 1117 1196 1202
intro 1203
mp 242 364 364
intro 1205
intro 1206
mp 1119 364 1207
intro 1208
dne 1209
mp 242 1204 1210
intro 1211
mp 1120 1212 364
mp 814 364 1213
intro 1214
gen 1215
mp 1122 1133 1216
intro 1217
dne 1218
intro 1219
mp 275 364 364
intro 1221
intro 1222
mp 277 364 1223
intro 1224
dne 1225
mp 275 1220 1226
intro 1227
mp 272 364 364
intro 1229
intro 1230
mp 277 364 1231
intro 1232
dne 1233
mp 272 1228 1234
intro 1235
mp 278 1236 364
mp 37 364 1237
intro 1238
gen 1239
mp 280 1116 1240
intro 1241
dne 1242
mp 86 364 1243
intro 1244
mp 286 364 364
intro 1246
intro 1247
mp 297 364 1248
intro 1249
dne 1250
mp 262 1251 364
subst 1064 1 0 1252 1073
mp 264 364 364
intro 1254
intro 1255
mp 284 364 1256
intro 1257
dne 1258
mp 262 1259 364
subst 250 0 1 1253 1260
mp 86 364 1261
intro 1262
mp 795 1245 1263
intro 1264
dne 1265
intro 1266
intro 1267
gen 1268
gen 1269
gen 1270
gen 1271
mp 304 1109 1272
intro 1273
= 206 166
imp 1275 76
all 1276
spec 195 109 364
= 190 227
imp 1279 76
all 1280
imp 1281 76
= 190 204
imp 1283 76
all 1284
imp 1285 76
= 205 5
imp 1287 76
all 1288
imp 1289 76
imp 1290 194
imp 1286 1291
spec 747 141 748
spec 1292 109 1293
spec 751 17 752
mp 1052 1295 1054
mp 1282 1294 1296
intro 956
intro 1298
mp 237 364 1299
intro 1300
dne 1301
mp 232 1297 1302
mp 400 1278 1303
= 109 17
imp 249 76
imp 1305 1306
imp 1307 76
= 205 6
imp 1309 76
all 1310
imp 1311 76
* 166 109
+ 1313 94
= 1314 401
imp 1315 76
imp 1312 1316
imp 1317 76
* 166 17
+ 1319 5
= 1320 401
imp 1321 76
imp 146 1322
imp 1323 76
= 95 206
imp 1325 76
all 1326
imp 1327 76
+ 206 1
= 1329 94
imp 1330 76
all 1331
imp 1332 76
+ 401 1
= 1334 5
imp 1335 76
all 1336
imp 1337 76
= 8 401
imp 1339 76
all 1340
imp 1341 76
imp 1342 865
imp 1338 1343
spec 187 109 364
spec 1344 17 1345
= 228 141
imp 1347 76
all 1348
imp 1349 76
* 6 94
+ 1351 17
= 1352 442
+ 51 109
= 1354 442
= 8 109
imp 1356 76
all 1357
imp 1358 76
imp 1355 1359
imp 1353 1360
imp 1350 1361
= 205 227
imp 1363 76
all 1364
imp 1365 76
* 141 5
+ 1367 94
= 1368 872
* 141 1
+ 1370 206
= 1371 872
imp 1372 177
imp 1369 1373
imp 1366 1374
all 1375
= 828 204
imp 1377 76
all 1378
imp 1379 76
* 227 5
+ 1381 109
= 1382 900
* 227 1
+ 1384 17
= 1385 900
imp 1386 177
imp 1383 1387
imp 1380 1388
all 1389
all 1390
= 213 926
= 216 926
imp 1393 177
imp 1392 1394
imp 211 1395
all 1396
all 1397
all 1398
v n11
= 213 1400
= 216 1400
imp 1402 177
imp 1401 1403
imp 211 1404
all 1405
all 1406
all 1407
all 1408
spec 225 401 364
spec 1409 1 1410
spec 1399 5 1411
spec 1391 94 1412
spec 1376 17 1413
spec 1362 109 1414
mp 146 1415 364
mp 1321 1416 364
mp 1315 1417 364
mp 1333 1346 1418
= 828 141
imp 1420 76
all 1421
imp 1422 76
* 6 206
+ 1424 109
= 1425 442
+ 51 17
= 1427 442
imp 1428 1342
imp 1426 1429
imp 1423 1430
= 850 227
imp 1432 76
all 1433
imp 1434 76
+ 1367 206
= 1436 872
+ 1370 94
= 1438 872
imp 1439 177
imp 1437 1440
imp 1435 1441
all 1442
s 442
+ 1444 1
= 1445 204
imp 1446 76
all 1447
imp 1448 76
+ 1381 401
= 1450 900
imp 1451 1387
imp 1449 1452
all 1453
all 1454
spec 1399 94 1411
spec 1455 5 1456
spec 1443 109 1457
spec 1431 17 1458
mp 1312 1459 364
mp 1315 1460 364
mp 1321 1461 364
mp 1328 1419 1462
mp 1305 364 1463
+ 1313 5
= 1314 1465
+ 1 109
= 1467 42
imp 1468 1305
+ 1 206
= 1470 13
imp 1471 1167
all 1472
spec 46 94 364
spec 1473 5 1474
spec 1469 1313 1475
= 1425 1
= 442 1
= 1352 1427
= 1 206
refl 109
law 1481
subst 1480 109 17 1463 1482
refl 1320
law 1484
subst 1479 17 109 1483 1485
= 1 1352
subst 1487 1320 401 364 1485
subst 1478 1320 1465 1486 1488
subst 1477 401 1465 1489 364
mp 1466 1476 1490
mp 249 1464 1491
intro 1492
intro 1493
mp 1321 364 364
intro 1495
intro 1496
mp 1323 364 1497
intro 1498
dne 1499
mp 1321 1494 1500
intro 1501
mp 146 364 364
intro 1503
intro 1504
mp 1323 364 1505
intro 1506
dne 1507
mp 146 1502 1508
intro 1509
= 228 5
imp 1511 76
all 1512
imp 1513 76
* 1 94
+ 1515 17
= 1516 442
imp 1517 76
imp 1514 1518
imp 1519 76
subst 1520 206 166 364 364
mp 1324 1510 1521
intro 1522
mp 1315 364 364
intro 1524
intro 1525
mp 1317 364 1526
intro 1527
dne 1528
mp 1315 1523 1529
intro 1530
mp 1312 364 364
intro 1532
intro 1533
mp 1317 364 1534
intro 1535
dne 1536
mp 1312 1531 1537
intro 1538
= 828 5
imp 1540 76
all 1541
imp 1542 76
* 1 206
+ 1544 109
= 1545 442
imp 1546 76
imp 1543 1547
imp 1548 76
subst 1549 206 166 364 364
mp 1318 1539 1550
mp 1308 364 1551
intro 1552
gen 1553
mp 1277 1304 1554
intro 1555
dne 1556
intro 1557
intro 1558
gen 1559
gen 1560
gen 1561
gen 1562
gen 1563
gen 1564
mp 261 1274 1565
intro 1566
* 207 17
+ 1568 109
s 1569
+ 1570 1
= 1571 1569
imp 1572 76
all 1573
imp 1574 76
spec 154 213 364
* 207 5
+ 1577 94
+ 1578 1
= 1579 1569
imp 1580 76
all 1581
imp 1582 76
= 1571 1578
imp 1584 76
all 1585
imp 1586 76
* 849 94
+ 1588 206
s 1589
+ 1590 1
* 849 17
+ 1592 109
= 1591 1593
imp 1594 76
all 1595
imp 1596 76
+ 1593 1
= 1598 5
imp 1599 76
all 1600
imp 1601 76
= 1591 5
imp 1603 76
all 1604
imp 1605 76
imp 1602 1606
imp 1597 1607
* 1444 109
+ 1609 401
s 1610
+ 1611 1
= 1612 17
imp 1613 76
all 1614
imp 1615 76
= 1612 5
imp 1617 76
all 1618
imp 1619 76
imp 90 1620
imp 1616 1621
all 1622
s 213
spec 107 1624 364
spec 1623 216 1625
spec 1608 213 1626
+ 1568 207
+ 1628 1
= 1629 1578
imp 1630 76
all 1631
imp 1632 76
= 1571 1628
imp 1634 76
all 1635
imp 1636 76
+ 1588 849
= 1591 1638
imp 1639 76
all 1640
imp 1641 76
+ 1638 1
= 1643 5
imp 1644 76
all 1645
imp 1646 76
imp 1647 1606
imp 1642 1648
+ 212 204
spec 1623 1650 1625
spec 1649 216 1651
+ 1568 204
+ 1653 1
= 1654 1628
imp 1655 76
all 1656
imp 1657 76
= 1571 1653
imp 1659 76
all 1660
imp 1661 76
+ 1588 207
= 1591 1663
imp 1664 76
all 1665
imp 1666 76
+ 1663 1
= 1668 5
imp 1669 76
all 1670
imp 1671 76
imp 1672 1606
imp 1667 1673
+ 212 227
spec 1623 1675 1625
spec 1674 1650 1676
= 1624 1675
= 1570 1
imp 1679 1606
spec 92 1624 364
spec 1680 1675 1681
= 1 1653
addS 212 94
law 1684
refl 1675
law 1686
subst 1683 1675 1624 1685 1687
mp 1678 1682 1688
mp 1662 1677 1689
+ 1568 1
= 1691 1568
imp 1692 76
all 1693
imp 1694 76
+ 1588 1
= 1696 1588
imp 1697 76
all 1698
imp 1699 76
+ 1588 5
= 1668 1701
imp 1702 76
all 1703
imp 1704 76
imp 1543 1705
imp 1700 1706
+ 1609 1
= 1708 1609
imp 1709 76
all 1710
imp 1711 76
+ 1609 17
+ 1713 1
+ 1609 5
= 1714 1715
imp 1716 76
all 1717
imp 1718 76
imp 90 1719
imp 1712 1720
all 1721
s 872
* 1723 206
+ 1724 1
= 1725 94
imp 1726 76
all 1727
imp 1728 76
+ 1724 17
+ 1730 1
= 1731 117
imp 1732 76
all 1733
imp 1734 76
imp 90 1735
imp 1729 1736
all 1737
all 1738
spec 126 212 364
spec 1739 212 1740
spec 1722 227 1741
spec 1707 204 1742
spec 79 212 364
mp 1695 1743 1744
mp 211 1745 364
mp 1658 1690 1746
mp 1637 1652 1747
+ 1577 1
= 1749 1578
imp 1750 76
all 1751
imp 1752 76
= 1629 1577
imp 1754 76
all 1755
imp 1756 76
= 1643 1592
imp 1758 76
all 1759
imp 1760 76
+ 1592 1
= 1762 5
imp 1763 76
all 1764
imp 1765 76
imp 1766 1647
imp 1761 1767
+ 1609 1444
+ 1769 1
= 1770 17
imp 1771 76
all 1772
imp 1773 76
= 1770 5
imp 1775 76
all 1776
imp 1777 76
imp 90 1778
imp 1774 1779
all 1780
spec 107 1650 364
spec 1781 215 1782
spec 1768 216 1783
* 207 141
+ 1785 1
= 1786 1577
imp 1787 76
all 1788
imp 1789 76
= 1629 1785
imp 1791 76
all 1792
imp 1793 76
* 849 227
= 1643 1795
imp 1796 76
all 1797
imp 1798 76
+ 1795 1
= 1800 5
imp 1801 76
all 1802
imp 1803 76
imp 1804 1647
imp 1799 1805
* 204 6
spec 1781 1807 1782
spec 1806 215 1808
= 1650 1807
= 1628 1
imp 1811 1647
spec 92 1650 364
spec 1812 1807 1813
= 1 1785
mulS 204 5
law 1816
refl 1807
law 1818
subst 1815 1807 1650 1817 1819
mp 1810 1814 1820
mp 1794 1809 1821
= 828 207
imp 1823 76
all 1824
imp 1825 76
= 850 849
imp 1827 76
all 1828
imp 1829 76
* 849 5
= 1800 1831
imp 1832 76
all 1833
imp 1834 76
imp 1514 1835
imp 1830 1836
= 1445 1444
imp 1838 76
all 1839
imp 1840 76
* 1444 17
+ 1842 1
* 1444 5
= 1843 1844
imp 1845 76
all 1846
imp 1847 76
imp 90 1848
imp 1841 1849
all 1850
+ 1723 1
= 1852 94
imp 1853 76
all 1854
imp 1855 76
* 1723 17
+ 1857 1
= 1858 130
imp 1859 76
all 1860
imp 1861 76
imp 90 1862
imp 1856 1863
all 1864
all 1865
spec 139 204 364
spec 1866 204 1867
spec 1851 6 1868
spec 1837 1 1869
spec 79 204 364
mp 1826 1870 1871
mp 159 1872 364
mp 1790 1822 1873
mp 1757 1784 1874
= 216 216
spec 1751 17 364
refl 216
law 1878
mp 1876 1877 1879
intro 1880
mp 1753 1875 1881
mp 1633 1748 1882
mp 1587 1627 1883
= 216 213
= 1578 1
imp 1886 1602
spec 92 216 364
spec 1887 213 1888
= 1 1569
refl 213
law 1891
subst 1890 213 206 364 1892
subst 1886 206 213 1893 364
mp 1885 1889 1894
mp 1583 1884 1895
mp 1575 1576 1896
intro 1897
imp 177 76
spec 202 1 364
spec 201 5 1900
mp 1899 1901 364
mp 159 1898 1902
intro 1903
dne 1904
intro 1905
intro 1906
intro 1907
gen 1908
gen 1909
gen 1910
gen 1911
gen 1912
gen 1913
mp 226 1567 1914
intro 1915
imp 1064 76
spec 183 1 364
spec 182 5 1918
imp 103 76
= 8 94
imp 1921 76
all 1922
imp 1923 76
imp 1920 1924
spec 179 5 364
spec 1925 1 1926
mp 173 1927 364
mp 177 1919 1928
imp 250 103
spec 92 5 364
spec 1930 1 1931
subst 1064 1 5 364 1073
mp 86 1932 1933
mp 90 364 1934
intro 1935
mp 1917 1929 1936
intro 1937
gen 1938
gen 1939
mp 203 1916 1940
intro 1941
spec 171 1 364
spec 728 1 729
mp 194 1944 364
subst 1064 1 0 364 1073
mp 726 1945 1946
intro 1947
mp 165 1943 1948
intro 1949
gen 1950
mp 196 1942 1951
intro 1952
= 142 17
imp 1954 76
all 1955
imp 1956 76
spec 154 5 364
= 228 17
imp 1959 76
all 1960
imp 1961 76
imp 90 1514
imp 1962 1963
= 205 17
imp 1965 76
all 1966
imp 1967 76
imp 90 1290
imp 1968 1969
all 1970
spec 107 6 364
spec 1971 1 1972
spec 1964 5 1973
imp 251 1514
imp 103 1975
spec 183 5 364
spec 1976 1 1977
mp 90 1978 364
mp 160 1979 364
mp 159 1974 1980
mp 177 1981 364
mp 1957 1958 1982
intro 1983
dne 1984
intro 1985
intro 1986
gen 1987
gen 1988
mp 188 1953 1989
intro 1990
mp 165 1943 364
= 205 94
imp 1993 76
all 1994
imp 1995 76
spec 1994 1 364
+ 204 5
= 1998 1
= 1 115
refl 117
law 2001
subst 2000 117 17 364 2002
subst 338 17 117 2003 766
= 1998 110
= 1 17
refl 5
law 2007
subst 2006 5 166 364 2008
+ 1 94
+ 189 2010
+ 94 166
+ 109 6
= 1 2013
= 2013 1
+ 94 190
+ 189 5
+ 109 2017
= 2018 1
+ 189 95
+ 109 5
+ 189 2021
= 2022 190
= 110 1467
spec 15 94 364
spec 2024 1 2025
refl 2020
law 2027
subst 2023 95 2010 2026 2028
+ 109 190
+ 189 110
= 2030 2031
+ 206 8
+ 5 1329
= 2033 2034
all 2035
spec 34 94 364
spec 2036 189 2037
spec 2032 1 2038
subst 2019 2020 2011 2029 2039
= 2013 110
= 6 1
+ 1 189
spec 15 1 364
spec 14 189 2044
+ 5 189
= 1 2046
= 2046 1
s 558
+ 5 0
s 2050
= 2051 166
add0 1
law 2053
refl 2049
law 2055
subst 2052 558 1 2054 2056
addS 1 0
law 2058
subst 2048 2049 166 2057 2059
refl 2043
law 2061
subst 2047 2043 166 2060 2062
subst 2042 2043 190 2045 2063
refl 2012
law 2065
subst 2041 166 190 2064 2066
subst 2015 2016 2011 2040 2067
subst 2014 2012 2011 2068 2066
+ 189 94
+ 2070 1
+ 189 109
+ 2072 5
= 2073 1
+ 2072 1
= 2075 2031
+ 2017 1
+ 189 8
= 2077 2078
all 2079
spec 23 189 364
spec 2080 94 2081
spec 2076 1 2082
subst 2074 2020 2011 2029 2083
= 1998 13
= 204 1
+ 94 189
spec 2024 189 2025
+ 109 189
= 1 2089
= 2089 1
+ 94 0
s 2092
+ 109 0
s 2094
= 2095 166
add0 94
law 2097
refl 2093
law 2099
subst 2096 2092 94 2098 2100
addS 94 0
law 2102
subst 2091 2093 227 2101 2103
refl 2087
law 2105
subst 2090 2087 227 2104 2106
subst 2086 2087 2070 2088 2107
refl 228
law 2109
subst 2085 227 2070 2108 2110
subst 1999 2071 2011 2084 2111
subst 1999 2011 2012 2069 2112
subst 2005 166 5 2009 2113
subst 1999 117 17 2004 2114
mp 1959 1997 2115
intro 2116
mp 1996 364 2117
intro 2118
gen 2119
mp 169 1992 2120
intro 2121
dne 2122
mp 1962 364 2123
intro 2124
= 94 95
= 1 2092
+ 17 0
add0 17
law 2129
refl 2128
law 2131
subst 2127 2128 17 2130 2132
subst 2126 0 1 1946 2133
subst 1168 25 5 364 2134
mp 37 364 2135
intro 2136
dne 2137
mp 1962 364 2138
intro 2139
mp 165 2125 2140
intro 2141
dne 2142
mp 1962 364 2143
intro 2144
gen 2145
mp 89 364 2146
intro 2147
dne 2148
intro 2149
intro 2150
gen 2151
gen 2152
mp 184 1991 2153
intro 2154
imp 159 76
= 8 141
imp 2157 76
all 2158
imp 2159 76
imp 2156 2160
all 2161
imp 179 2162
all 2163
imp 84 76
= 8 0
imp 2166 76
all 2167
imp 2168 76
imp 2165 2169
all 2170
ind 179
mp 84 364 754
intro 2173
dne 2174
intro 2175
gen 2176
mp 2171 2172 2177
= 25 227
imp 2179 76
all 2180
imp 2181 76
= 8 204
imp 2183 76
all 2184
imp 2185 76
spec 148 1 364
spec 147 17 2187
= 110 5
imp 2189 76
all 2190
imp 2191 76
imp 2192 76
imp 2193 1359
spec 2194 1 364
imp 2192 1312
spec 148 17 364
spec 2196 1 2197
mp 103 2198 364
subst 1290 166 5 2009 2199
mp 1962 364 2200
intro 2201
mp 1920 2195 2202
mp 1924 2188 2203
subst 2186 166 5 2009 2204
mp 2182 364 2205
intro 2206
gen 2207
mp 169 1992 2208
intro 2209
dne 2210
mp 2160 364 2211
intro 2212
= 8 227
imp 2214 76
all 2215
imp 2216 76
spec 84 6 364
subst 2217 0 1 1946 2218
mp 2160 364 2219
intro 2220
mp 165 2213 2221
intro 2222
dne 2223
intro 2224
gen 2225
intro 2226
gen 2227
mp 2164 2178 2228
mp 180 2155 2229
intro 2230
= 166 0
imp 2232 76
= 6 166
imp 2234 76
all 2235
imp 2236 76
imp 2233 2237
imp 171 2238
all 2239
= 0 0
imp 2241 76
= 0 166
imp 2243 76
all 2244
imp 2245 76
imp 2242 2246
ind 171
mp 2241 364 1007
intro 2249
dne 2250
intro 2251
mp 2247 2248 2252
= 166 166
spec 2235 1 364
refl 166
law 2256
mp 2254 2255 2257
intro 2258
intro 2259
intro 2260
gen 2261
mp 2240 2253 2262
mp 172 2231 2263
intro 2264
mp 159 1974 364
spec 92 1 364
spec 91 5 2267
subst 2006 5 1 364 2008
mp 1064 2268 2269
mp 177 2266 2270
mp 1957 1958 2271
intro 2272
intro 2273
gen 2274
gen 2275
mp 163 2265 2276
intro 2277
nz 1
law 2279
+ 5 166
= 2281 2050
+ 1 6
= 2283 558
= 6 0
imp 2284 2285
+ 1 141
= 2287 13
= 141 5
imp 2288 2289
all 2290
spec 46 166 364
spec 2291 0 2292
spec 2286 5 2293
+ 17 6
= 2295 1
+ 141 5
= 2297 1
= 1 2128
add0 5
law 2300
refl 2050
law 2302
subst 2299 2050 5 2301 2303
subst 2298 5 2050 2304 364
+ 189 13
= 1 2297
+ 189 17
+ 2308 5
= 2309 1
+ 189 18
= 2311 190
= 25 42
spec 15 5 364
spec 2313 1 2314
refl 2078
law 2316
subst 2312 8 13 2315 2317
+ 2308 1
+ 189 25
= 2319 2320
spec 2080 5 2081
spec 2321 1 2322
subst 2310 2078 2306 2318 2323
= 2297 13
= 141 1
spec 2313 189 2314
+ 17 189
= 1 2328
= 2328 1
s 2128
= 2331 166
refl 2051
law 2333
subst 2332 2050 5 2301 2334
addS 5 0
law 2336
subst 2330 2051 6 2335 2337
refl 2046
law 2339
subst 2329 2046 6 2338 2340
subst 2326 2046 2017 2327 2341
refl 7
law 2343
subst 2325 6 2017 2342 2344
subst 2298 2077 2306 2324 2345
subst 2307 7 2306 2346 2344
+ 5 190
+ 17 2017
= 2349 1
+ 17 190
= 2351 2320
+ 94 8
+ 5 95
= 2353 2354
all 2355
spec 34 5 364
spec 2356 189 2357
spec 2352 1 2358
subst 2350 2078 2306 2318 2359
= 2295 25
refl 2281
law 2362
subst 2361 166 190 2064 2363
subst 2296 2348 2306 2360 2364
subst 2296 2306 7 2347 2365
subst 2296 7 2050 2305 2366
mp 2282 2294 2367
mp 2232 2280 2368
mp 76 364 2369
intro 2370
gen 2371
mp 152 364 2372
intro 2373
dne 2374
intro 2375
gen 2376
mp 155 2278 2377
intro 2378
spec 1348 1 364
+ 227 5
= 2381 166
= 1 117
refl 25
law 2384
subst 2383 25 5 364 2385
subst 2006 5 25 2386 2008
= 2381 1
+ 189 42
s 25
s 117
= 1 2391
= 2391 1
+ 42 189
+ 5 94
+ 2395 189
= 2396 1
+ 1 2308
= 2348 2078
spec 34 1 364
spec 33 189 2400
spec 2399 17 2401
+ 1 2328
+ 5 2087
= 2404 8
= 95 2010
spec 15 17 364
spec 2406 189 2407
refl 2403
law 2409
subst 2405 2328 2308 2408 2410
+ 2395 1
= 2412 2354
spec 23 1 364
spec 22 17 2414
spec 2413 189 2415
subst 2397 2403 2398 2411 2416
subst 2397 2398 2389 2402 2417
s 42
= 1 2396
+ 42 0
s 2421
+ 2395 0
s 2423
= 2424 166
add0 42
law 2426
refl 2422
law 2428
subst 2425 2421 42 2427 2429
addS 42 0
law 2431
subst 2397 2422 2419 2430 2432
refl 2394
law 2434
subst 2420 2394 2419 2433 2435
= 2391 166
spec 2406 1 2407
refl 2390
law 2439
subst 2437 25 42 2438 2440
subst 2393 2419 2394 2436 2441
subst 2393 2394 2389 2418 2442
subst 2392 2390 2389 2443 2440
+ 2070 5
= 2445 1
+ 189 117
= 2447 190
refl 2320
law 2449
subst 2448 25 42 2438 2450
= 2071 2020
spec 2080 17 2081
spec 2452 1 2453
subst 2446 2320 2389 2451 2454
= 2381 13
= 227 1
= 1 2087
= 2087 1
= 2093 166
refl 2331
law 2461
subst 2460 2128 17 2130 2462
addS 17 0
law 2464
subst 2459 2331 141 2463 2465
refl 2328
law 2467
subst 2458 2328 141 2466 2468
subst 2457 2328 2308 2408 2469
refl 142
law 2471
subst 2456 141 2308 2470 2472
subst 2388 2319 2389 2455 2473
subst 2388 2389 2390 2444 2474
subst 2382 25 5 2387 2475
mp 143 2380 2476
intro 2477
mp 1350 364 2478
intro 2479
gen 2480
mp 89 364 2481
intro 2482
dne 2483
intro 2484
gen 2485
gen 2486
mp 149 2379 2487
intro 2488
= 407 128
imp 2490 76
all 2491
imp 2492 76
* 401 109
+ 2494 1
= 2495 406
imp 2496 76
all 2497
imp 2498 76
* 5 94
+ 2500 547
+ 406 2501
= 2502 128
spec 2497 2501 364
* 17 109
+ 2505 57
+ 2494 2506
= 2507 1515
+ 206 5
+ 401 17
= 1 2510
refl 2509
law 2512
subst 2511 2509 109 364 2513
subst 1480 109 2509 2514 1482
* 2510 5
+ 2505 2516
+ 2494 2517
* 2510 1
= 2518 2519
= 1 2021
refl 95
law 2522
subst 2521 95 17 364 2523
subst 338 17 95 2524 766
= 2518 1
* 94 206
+ 2500 2527
+ 1544 2528
+ 57 2529
* 2509 95
* 2510 2021
= 1 2532
= 2532 1
+ 5 206
* 2535 2010
+ 17 401
+ 5 109
* 2537 2538
= 2539 1
+ 57 2500
+ 1544 2527
+ 2541 2542
* 5 17
+ 2544 2505
* 5 401
* 109 401
+ 2546 2547
+ 2545 2548
= 2549 1
+ 2500 2542
+ 57 2551
+ 2505 2548
+ 2544 2553
+ 2544 1
= 2554 2555
+ 2546 1
+ 2505 2557
+ 2505 1
+ 2546 2559
= 2558 2560
+ 2527 8
+ 2527 1
+ 5 2563
= 2562 2564
all 2565
spec 34 2500 364
spec 2566 1544 2567
spec 2561 2527 2568
refl 2552
law 2570
subst 2556 2551 2529 2569 2571
+ 2545 1
+ 2544 2559
= 2573 2574
+ 545 5
+ 2576 1
+ 545 8
= 2577 2578
all 2579
spec 23 57 364
spec 2580 2500 2581
spec 2575 2542 2582
subst 2550 2552 2530 2572 2583
* 5 2010
* 206 2010
+ 2585 2586
* 17 2538
* 401 2538
+ 2588 2589
= 2590 1
+ 2541 2586
+ 2545 2589
= 2593 2573
= 2589 1
+ 604 406
+ 462 2494
= 2597 1
+ 1544 406
+ 2546 2494
= 2600 2557
* 1 401
= 638 2602
spec 59 206 364
spec 2603 94 2604
refl 2599
law 2606
subst 2601 406 2527 2605 2607
+ 1 2494
= 2597 2609
spec 2603 1 2604
refl 2596
law 2612
subst 2610 604 1544 2611 2613
subst 2598 2599 2542 2608 2614
* 401 8
+ 462 638
= 2616 2617
* 442 8
* 442 1
+ 887 2620
= 2619 2621
all 2622
spec 67 206 364
spec 2623 1 2624
spec 2618 94 2625
subst 2595 2596 2542 2615 2626
refl 2592
law 2628
subst 2594 2586 2542 2627 2629
+ 1 2589
= 2590 2631
= 2588 1
+ 52 2500
+ 62 2505
+ 1 2505
= 2635 2636
* 1 17
= 63 2638
spec 59 5 364
spec 2639 1 2640
refl 2634
law 2642
subst 2637 52 57 2641 2643
* 94 8
+ 130 325
= 2645 2646
all 2647
spec 67 5 364
spec 2648 1 2649
spec 65 94 2650
subst 2633 2634 2541 2644 2651
refl 2587
law 2653
subst 2632 2585 2541 2652 2654
subst 2591 2592 2543 2630 2655
* 2537 1
+ 63 638
= 2657 2658
* 117 1
+ 325 52
= 2660 2661
all 2662
spec 73 5 364
spec 2663 206 2664
spec 2659 2010 2665
subst 2540 2587 2543 2656 2666
subst 2540 2543 2530 2584 2667
* 2535 95
* 2537 2021
= 2670 2657
refl 2669
law 2672
subst 2671 95 2010 2026 2673
* 1 2021
= 2532 2675
+ 1 401
= 1334 2677
spec 15 206 364
spec 2678 5 2679
refl 2531
law 2681
subst 2676 2509 2535 2680 2682
subst 2534 2669 2536 2674 2683
subst 2534 2536 2530 2668 2684
subst 2533 2531 2530 2685 2682
+ 1544 2500
+ 57 2687
+ 2527 2688
+ 2546 2505
+ 2544 2690
+ 2547 2691
= 2692 1
+ 2527 2687
+ 57 2694
+ 2547 2690
+ 2544 2696
= 2697 2555
= 2696 1
+ 2527 2500
+ 1544 2700
+ 2547 2505
+ 2546 2702
= 2703 2557
+ 2547 1
+ 1 2547
= 2705 2706
spec 15 2527 364
spec 2707 2500 2708
refl 2701
law 2710
subst 2704 2700 2528 2709 2711
+ 2547 2557
+ 2546 2705
= 2713 2714
* 206 442
+ 2716 8
+ 2716 1
+ 5 2718
= 2717 2719
all 2720
spec 34 2527 364
spec 2721 1544 2722
spec 2715 2500 2723
subst 2699 2701 2529 2712 2724
refl 2695
law 2726
subst 2698 2694 2529 2725 2727
+ 2547 2555
+ 2544 2705
= 2729 2730
spec 2721 57 2722
spec 2731 2687 2732
subst 2693 2695 2530 2728 2733
* 2509 1
+ 2500 2735
+ 2527 2736
+ 2547 2517
= 2738 2705
= 2517 1
+ 57 1544
+ 2500 2741
+ 2544 2546
+ 2505 2743
= 2744 1
+ 2500 1544
+ 57 2746
+ 2505 2546
+ 2544 2748
= 2749 2555
= 2559 2636
spec 15 2500 364
spec 2751 1544 2752
refl 2747
law 2754
subst 2750 2746 2687 2753 2755
+ 2505 2555
= 2757 2574
spec 2566 57 2567
spec 2758 1544 2759
subst 2745 2747 2688 2756 2760
= 2517 2559
= 2516 1
* 2535 1
* 2537 5
= 2765 1
+ 52 604
+ 62 462
= 2768 1
+ 57 604
+ 2544 462
= 2771 2555
refl 2770
law 2773
subst 2772 604 1544 2611 2774
+ 1 462
= 2768 2776
refl 2767
law 2778
subst 2777 52 57 2641 2779
subst 2769 2770 2741 2775 2780
spec 2659 1 2665
subst 2766 2767 2741 2781 2782
= 2516 57
refl 2735
law 2785
subst 2784 2509 2535 2680 2786
subst 2763 2764 2741 2783 2787
refl 2736
law 2789
subst 2762 2735 2741 2788 2790
subst 2740 2742 2688 2761 2791
refl 2737
law 2793
subst 2739 2736 2688 2792 2794
+ 1 2517
= 2518 2796
+ 406 2736
refl 2798
law 2799
subst 2797 406 2527 2605 2800
subst 2526 2737 2689 2795 2801
subst 2526 2689 2530 2734 2802
subst 2526 2530 2531 2686 2803
subst 2520 95 17 2525 2804
subst 2508 2509 109 2515 2805
mp 2503 2504 2806
intro 2807
mp 2499 364 2808
intro 2809
gen 2810
mp 98 364 2811
intro 2812
dne 2813
mp 2493 364 2814
intro 2815
gen 2816
mp 113 364 2817
intro 2818
dne 2819
intro 2820
intro 2821
gen 2822
gen 2823
gen 2824
gen 2825
mp 140 2489 2826
intro 2827
+ 206 94
+ 2829 1
= 2830 115
imp 2831 76
all 2832
imp 2833 76
+ 401 109
+ 2835 1
= 2836 2829
imp 2837 76
all 2838
imp 2839 76
+ 2829 8
= 2841 115
spec 2838 8 364
+ 2835 18
= 2844 2010
+ 2510 1
= 2844 2846
= 2844 1
+ 94 206
+ 5 2849
+ 1 2850
+ 2509 95
+ 2510 2021
= 1 2853
= 2853 1
+ 2535 2010
+ 2537 2538
= 2857 1
+ 1 2849
+ 5 2859
spec 2356 1 2357
spec 32 2849 2861
+ 206 2010
+ 5 2863
+ 401 2538
+ 17 2865
= 2866 25
= 2865 1
+ 1 2829
+ 5 2835
= 2870 8
spec 2678 94 2679
refl 2869
law 2873
subst 2871 2829 2849 2872 2874
+ 401 8
+ 5 1334
= 2876 2877
+ 442 8
+ 442 1
+ 5 2880
= 2879 2881
all 2882
spec 34 206 364
spec 2883 1 2884
spec 2878 94 2885
subst 2868 2869 2859 2875 2886
refl 2864
law 2888
subst 2867 2863 2859 2887 2889
+ 2537 1
+ 17 1334
= 2891 2892
+ 117 1
= 2894 2353
all 2895
spec 23 5 364
spec 2896 206 2897
spec 2893 2010 2898
subst 2858 2864 2860 2890 2899
subst 2858 2860 2851 2862 2900
+ 2535 95
+ 2537 2021
= 2903 2891
refl 2902
law 2905
subst 2904 95 2010 2026 2906
+ 1 2021
= 2853 2908
refl 2852
law 2910
subst 2909 2509 2535 2680 2911
subst 2855 2902 2856 2907 2912
subst 2855 2856 2851 2901 2913
subst 2854 2852 2851 2914 2911
+ 2849 13
+ 109 401
+ 5 17
+ 2917 2918
= 2919 1
+ 1 2535
+ 94 2921
+ 5 2537
+ 109 2923
= 2924 1
+ 94 2535
+ 1 2926
+ 109 2537
+ 5 2928
= 2929 8
+ 109 25
+ 17 110
= 2931 2932
spec 2036 5 2037
spec 2933 206 2934
refl 2927
law 2936
subst 2930 2926 2850 2935 2937
+ 109 8
+ 5 110
= 2939 2940
spec 2036 1 2037
spec 2941 2535 2942
subst 2925 2927 2851 2938 2943
+ 206 13
+ 94 2945
+ 401 2918
+ 109 2947
= 2948 110
= 2947 1
+ 1 2509
+ 5 2510
= 2952 8
refl 2951
law 2954
subst 2953 2509 2535 2680 2955
spec 2878 5 2885
subst 2950 2951 2921 2956 2957
refl 2946
law 2959
subst 2949 2945 2921 2958 2960
+ 2917 1
+ 109 1334
= 2962 2963
+ 2509 1
= 2965 2033
all 2966
spec 23 94 364
spec 2967 206 2968
spec 2964 13 2969
subst 2920 2946 2922 2961 2970
subst 2920 2922 2851 2944 2971
+ 2849 8
+ 2917 18
= 2974 2962
refl 2973
law 2976
subst 2975 8 13 2315 2977
+ 1 18
= 2844 2979
refl 2841
law 2981
subst 2980 2829 2849 2872 2982
subst 2848 2973 2916 2978 2983
subst 2848 2916 2851 2972 2984
subst 2848 2851 2852 2915 2985
subst 2847 95 17 2525 2986
subst 2845 2509 109 2515 2987
mp 2842 2843 2988
intro 2989
mp 2840 364 2990
intro 2991
gen 2992
mp 98 364 2993
intro 2994
dne 2995
mp 2834 364 2996
intro 2997
gen 2998
mp 113 364 2999
intro 3000
dne 3001
intro 3002
intro 3003
gen 3004
gen 3005
gen 3006
gen 3007
mp 127 2828 3008
intro 3009
= 110 17
imp 3011 76
all 3012
imp 3013 76
= 2939 17
spec 1331 8 364
+ 206 18
= 3017 1
= 3017 13
= 1 109
+ 206 17
= 1 3021
refl 2021
law 3023
subst 3022 2021 94 364 3024
refl 94
law 3026
subst 3020 94 2021 3025 3027
+ 1 2538
+ 2021 1
+ 3021 5
= 1 3031
= 3031 1
+ 2538 1
+ 17 206
+ 3035 5
= 3036 1
+ 5 1467
spec 32 109 2861
+ 17 2509
= 3040 25
= 1329 1470
spec 15 109 364
spec 3042 1 3043
refl 2940
law 3045
subst 3041 110 1467 3044 3046
+ 3035 1
+ 17 1329
= 3048 3049
spec 2896 109 2897
spec 3050 1 3051
subst 3037 2940 3038 3047 3052
subst 3037 3038 3029 3039 3053
= 3031 13
spec 3042 5 3043
refl 3030
law 3057
subst 3055 2021 2538 3056 3058
subst 3033 3034 3029 3054 3059
subst 3032 3030 3029 3060 3058
+ 109 13
+ 206 2918
= 3063 1
+ 5 3021
= 3065 8
refl 2908
law 3067
subst 3066 2021 2538 3056 3068
all 2878
spec 34 109 364
spec 3070 1 3071
spec 2035 5 3072
subst 3064 2908 3029 3069 3073
= 3017 1329
refl 2939
law 3076
subst 3075 8 13 2315 3077
subst 3018 3062 3029 3074 3078
subst 3018 3029 3030 3061 3079
subst 3019 2021 94 3028 3080
subst 3018 95 17 2525 3081
mp 3015 3016 3082
intro 3083
mp 1333 364 3084
intro 3085
gen 3086
mp 98 364 3087
intro 3088
dne 3089
mp 3014 364 3090
intro 3091
gen 3092
mp 98 364 3093
intro 3094
dne 3095
intro 3096
intro 3097
gen 3098
gen 3099
gen 3100
mp 108 3010 3101
intro 3102
= 2050 1
spec 88 0 364
= 2128 1
subst 3106 5 1 364 2301
mp 3104 3105 3107
intro 3108
intro 3109
gen 3110
gen 3111
mp 93 3103 3112
intro 3113
spec 82 1 364
spec 3 1 364
mp 3 3115 3116
intro 3117
gen 3118
mp 85 3114 3119
intro 3120
= 558 1
spec 77 0 364
mp 3122 3123 2054
intro 3124
gen 3125
mp 80 3121 3126
intro 3127
+ 94 17
* 3129 5
= 3130 1
* 1 18
* 5 3129
= 3133 1
+ 2638 57
+ 2500 2544
= 3136 1
+ 63 57
+ 130 2544
= 3139 287
spec 59 1 364
spec 58 5 3141
refl 3138
law 3143
subst 3140 57 52 3142 3144
+ 1 2544
= 3136 3146
spec 58 17 3141
refl 3135
law 3149
subst 3147 2638 63 3148 3150
subst 3137 3138 70 3145 3151
* 5 95
+ 2500 52
= 3153 3154
spec 67 1 364
spec 66 17 3156
spec 3155 5 3157
subst 3134 3135 70 3152 3158
* 3129 1
* 1 3129
= 3160 3161
spec 59 18 364
spec 3162 1 3163
subst 3131 3132 70 3159 3164
gen 3165
gen 3166
gen 3167
mp 74 3128 3168
intro 3169
* 17 2281
* 17 166
+ 62 3172
= 3171 3173
imp 65 3174
all 3175
* 5 558
* 5 0
+ 52 3178
= 3177 3179
ind 65
* 17 2050
= 3182 1
= 62 1
+ 52 0
+ 62 0
= 3186 309
* 17 0
= 1 3188
mul0 5
law 3190
refl 3178
law 3192
subst 3189 3178 0 3191 3193
refl 3185
law 3195
subst 3187 0 3178 3194 3196
= 1 3186
add0 52
law 3199
subst 3198 3185 52 3200 3196
subst 3184 3185 3179 3197 3201
= 3182 63
refl 3177
law 3204
subst 3203 558 1 2054 3205
subst 3183 52 3179 3202 3206
mp 3180 3181 3207
* 94 2295
= 3209 1
* 17 9
s 18
* 94 3212
= 3213 1
+ 61 17
* 94 18
+ 3216 94
= 3217 1
+ 64 17
+ 273 130
+ 3220 94
= 3221 1
+ 63 17
+ 62 3223
+ 130 94
+ 273 3225
= 3226 274
* 94 6
= 1 3228
mulS 17 1
law 3230
refl 3172
law 3232
subst 3229 3172 3223 3231 3233
refl 3224
law 3235
subst 3227 3223 3172 3234 3236
+ 3220 1
+ 273 287
= 3238 3239
+ 1135 1
+ 233 8
= 3241 3242
all 3243
spec 23 62 364
spec 3244 63 3245
spec 3240 17 3246
subst 3222 3224 3173 3237 3247
= 3217 2010
refl 3215
law 3250
subst 3249 61 64 364 3251
subst 3218 3219 3173 3248 3252
mulS 17 8
law 3254
subst 3214 3215 3173 3253 3255
= 3209 325
addS 5 1
law 3258
refl 3171
law 3260
subst 3257 2281 9 3259 3261
subst 3210 3211 3173 3256 3262
intro 3263
gen 3264
mp 3176 3208 3265
gen 3266
gen 3267
mp 68 3170 3268
intro 3269
* 5 166
* 166 5
= 3271 3272
imp 58 3273
all 3274
* 1 0
= 3276 48
ind 58
= 3178 1
* 0 5
= 1 3280
spec 49 1 364
refl 48
law 3283
subst 3281 48 0 3282 3284
mul0 1
law 3286
subst 3279 0 48 3285 3287
mp 3277 3278 3288
* 17 6
= 3290 1
+ 52 5
+ 62 17
= 3293 1
+ 57 5
* 6 17
= 1 3296
spec 55 1 364
spec 54 5 3298
refl 3272
law 3300
subst 3297 3272 3295 3299 3301
= 3293 42
refl 3292
law 3304
subst 3303 52 57 364 3305
subst 3294 3295 3272 3302 3306
mulS 5 1
law 3308
subst 3291 3292 3272 3307 3309
intro 3310
gen 3311
mp 3275 3289 3312
gen 3313
mp 60 3270 3314
intro 3315
* 6 166
+ 3271 166
= 3317 3318
imp 54 3319
all 3320
* 166 0
+ 3276 0
= 3322 3323
ind 54
* 6 0
= 3326 1
+ 3178 0
= 1 3328
add0 3276
law 3330
refl 3323
law 3332
subst 3329 3323 3276 3331 3333
= 1 3178
refl 3276
law 3336
subst 3335 3276 0 3287 3337
subst 726 3276 3323 3334 3338
mul0 166
law 3340
subst 3327 0 3323 3339 3341
mp 3324 3325 3342
* 141 6
= 3344 1
+ 51 6
+ 1367 141
= 3347 1
+ 53 6
+ 62 5
+ 3350 141
= 3351 1
+ 53 5
s 3353
+ 3350 17
s 3355
= 3356 1
+ 3292 1
s 3358
+ 3293 5
s 3360
= 3361 1
+ 3292 166
+ 3293 6
= 3364 2283
= 1 3290
refl 3271
law 3367
subst 3366 3271 3292 3309 3368
refl 3363
law 3370
subst 3365 3292 3271 3369 3371
= 1 3364
addS 3292 1
law 3374
subst 3373 3363 3359 3375 3371
subst 3362 3363 3318 3372 3376
= 3356 166
+ 3350 1
+ 309 5
= 3379 3380
+ 273 5
+ 3382 1
+ 274 5
= 3383 3384
all 3385
spec 29 52 364
spec 3386 1 3387
spec 3381 5 3388
refl 3354
law 3390
subst 3378 3353 3358 3389 3391
subst 3357 3359 3318 3377 3392
addS 53 5
law 3394
subst 3352 3354 3318 3393 3395
= 3347 2287
refl 3346
law 3398
subst 3397 51 53 364 3399
subst 3348 3349 3318 3396 3400
mulS 6 1
law 3402
subst 3345 3346 3318 3401 3403
intro 3404
gen 3405
mp 3321 3343 3406
gen 3407
mp 56 3316 3408
intro 3409
* 0 166
= 3411 0
imp 49 3412
all 3413
* 0 0
= 3415 0
ind 49
mul0 0
law 3418
mp 3416 3417 3419
* 0 6
= 3421 1
+ 48 0
+ 3280 0
= 3424 1
add0 48
law 3426
subst 3425 48 0 364 3427
mulS 0 1
law 3429
subst 3422 3423 0 3428 3430
intro 3431
gen 3432
mp 3414 3420 3433
mp 50 3410 3434
intro 3435
= 95 25
imp 3437 814
= 110 8
imp 3439 893
all 3440
spec 40 17 364
spec 3441 5 3442
spec 3438 1 3443
= 117 1
= 2395 1
spec 14 5 2044
subst 3446 13 8 3447 364
subst 3445 42 8 3448 2438
mp 36 3444 3449
intro 3450
gen 3451
gen 3452
gen 3453
mp 47 3436 3454
intro 3455
+ 17 166
= 3457 2281
imp 3458 37
imp 38 3459
all 3460
= 2050 558
imp 3462 86
ind 38
subst 3106 558 1 2054 364
subst 250 2050 1 3465 2304
intro 3466
mp 3463 3464 3467
= 2390 9
inj 25 8
law 3470
+ 94 6
= 3472 1
subst 3473 2281 9 3259 364
= 1 3472
addS 17 1
law 3476
refl 3457
law 3478
subst 3475 3457 2390 3477 3479
subst 2393 3457 9 3474 3480
mp 3469 3471 3481
mp 36 364 3482
intro 3483
intro 3484
gen 3485
mp 3461 3468 3486
gen 3487
gen 3488
mp 41 3456 3489
intro 3490
+ 94 18
= 3492 1
+ 3129 5
= 3494 1
+ 2918 1
+ 17 94
+ 3497 1
+ 17 95
= 3498 3499
spec 2896 17 2897
spec 3500 1 3501
= 3494 13
spec 2406 5 2407
refl 19
law 3505
subst 3503 18 2918 3504 3506
subst 3495 3496 31 3502 3507
= 1 3494
+ 3129 1
+ 94 25
= 3510 3511
= 3030 2939
all 3513
spec 23 17 364
spec 3514 5 3515
spec 3512 1 3516
subst 3509 19 20 3517 3506
subst 3493 19 31 3508 3518
gen 3519
gen 3520
gen 3521
mp 35 3491 3522
intro 3523
+ 17 13
+ 117 17
= 1 3526
spec 3514 1 3515
spec 2895 5 3528
refl 26
law 3530
subst 3527 26 3525 3529 3531
= 3492 95
refl 20
law 3534
subst 3533 8 13 2315 3535
subst 3493 3525 26 3532 3536
subst 3495 20 26 3537 3517
gen 3538
gen 3539
gen 3540
mp 30 3524 3541
intro 3542
+ 18 166
+ 17 2281
= 3544 3545
imp 21 3546
all 3547
+ 8 0
+ 5 558
= 3549 3550
ind 21
+ 18 0
= 3553 1
= 18 25
= 1 2050
refl 558
law 3557
subst 3556 558 1 2054 3558
refl 8
law 3560
subst 3555 1 558 3559 3561
add0 8
law 3563
subst 3554 8 3550 3562 3564
mp 3551 3552 3565
+ 3129 6
= 3567 1
s 19
s 3494
= 3570 1
s 20
s 3492
= 3573 1
+ 17 9
+ 94 3212
= 3576 95
= 1 2295
subst 3578 2281 9 3259 2363
refl 3575
law 3580
subst 3577 9 2281 3579 3581
= 1 3576
addS 17 8
law 3584
subst 3583 3575 3572 3585 3581
subst 3574 3575 3545 3582 3586
= 3570 166
refl 3569
law 3589
subst 3588 19 20 364 3590
subst 3571 3572 3545 3587 3591
addS 18 1
law 3593
subst 3568 3569 3545 3592 3594
intro 3595
gen 3596
mp 3548 3566 3597
gen 3598
gen 3599
mp 24 3543 3600
intro 3601
+ 166 5
= 2281 3603
imp 14 3604
all 3605
= 558 2
ind 14
+ 0 5
= 1 3609
refl 2
law 3611
subst 3610 2 1 3116 3612
subst 3104 1 2 3613 2054
mp 3607 3608 3614
= 3212 1
s 13
+ 6 17
= 1 3618
spec 11 1 364
spec 10 5 3620
refl 3603
law 3622
subst 3619 3603 3617 3621 3623
= 3212 166
refl 9
law 3626
subst 3625 8 13 364 3627
subst 3616 3617 3603 3624 3628
subst 2296 9 3603 3629 3259
intro 3630
gen 3631
mp 3606 3615 3632
gen 3633
mp 16 3602 3634
intro 3635
+ 6 166
s 2281
= 3637 3638
imp 10 3639
all 3640
+ 166 0
= 3642 2049
ind 10
+ 6 0
= 3645 1
subst 2234 1 558 3559 2257
add0 166
law 3648
subst 3646 166 2049 3647 3649
mp 3643 3644 3650
+ 141 6
= 3652 1
s 7
s 2297
= 3655 1
s 9
s 3212
= 3658 166
refl 3657
law 3660
subst 3659 9 2281 3579 3661
= 3655 166
refl 3654
law 3664
subst 3663 7 9 364 3665
subst 3656 3657 3638 3662 3666
addS 6 1
law 3668
subst 3653 3654 3638 3667 3669
intro 3670
gen 3671
mp 3641 3651 3672
gen 3673
mp 12 3636 3674
intro 3675
+ 0 166
= 3677 166
imp 3 3678
all 3679
+ 0 0
= 3681 0
ind 3
add0 0
law 3684
mp 3682 3683 3685
+ 0 6
= 3687 1
s 2
s 3609
= 3690 166
refl 3689
law 3692
subst 3691 2 1 364 3693
addS 0 1
law 3695
subst 3688 3689 166 3694 3696
intro 3697
gen 3698
mp 3680 3686 3699
mp 4 3676 3700"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((n0 * n2) + n4) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (n0 * n1))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (((n2 = n1) → ((n3 = 0) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (((n0 * n2) + n4) = (n0 * n1)))))) → ((((n0 = 0) → (n3 = (n0 * n1))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (n0 * n1)))))) → ((n2 = n1) ∧ (n3 = 0))))))))) :=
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
