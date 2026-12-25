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
+ 5 2
z
s 83
v n11
* 84 85
s 86
= 82 87
imp 88 10
all 89
imp 90 10
v n12
* 2 87
+ 93 4
= 92 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 91 99
imp 100 10
+ 84 2
v n9
* 84 103
s 104
= 102 105
imp 106 10
all 107
imp 108 10
v n10
* 2 105
+ 111 83
= 110 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 109 117
imp 118 10
s 84
+ 120 2
* 84 33
s 122
= 121 123
imp 124 10
all 125
imp 126 10
* 2 123
+ 128 84
= 40 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 127 134
imp 135 10
s 26
* 137 85
s 138
= 3 139
imp 140 10
all 141
imp 142 10
* 2 139
+ 144 0
= 92 145
imp 146 10
all 147
imp 148 10
imp 149 10
imp 143 150
imp 151 10
* 137 103
s 153
= 25 154
imp 155 10
all 156
imp 157 10
* 2 154
+ 159 14
= 110 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 158 165
imp 166 10
* 137 33
s 168
= 32 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 6
= 40 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
= 82 110
imp 183 10
all 184
imp 185 10
v n15
* 5 187
s 188
= 3 189
imp 190 10
all 191
imp 192 10
v n16
* 2 189
+ 195 0
= 194 196
imp 197 10
all 198
imp 199 10
imp 200 10
imp 193 201
imp 202 10
v n13
* 5 204
s 205
= 25 206
imp 207 10
all 208
imp 209 10
v n14
* 2 206
+ 212 14
= 211 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 210 218
imp 219 10
* 5 85
s 221
= 32 222
imp 223 10
all 224
imp 225 10
* 2 222
+ 227 6
= 92 228
imp 229 10
all 230
imp 231 10
imp 232 10
imp 226 233
imp 234 10
* 110 4
+ 6 236
s 237
+ 238 2
v n5
s 240
s 241
* 242 194
s 243
= 239 244
imp 245 10
all 246
imp 247 10
v n17
* 2 244
+ 250 237
= 249 251
imp 252 10
all 253
imp 254 10
imp 255 10
imp 248 256
imp 257 10
* 110 0
+ 6 259
s 260
+ 261 2
* 242 211
s 263
= 262 264
imp 265 10
all 266
imp 267 10
* 2 264
+ 269 260
= 187 270
imp 271 10
all 272
imp 273 10
imp 274 10
imp 268 275
imp 276 10
* 14 110
s 278
+ 279 2
* 242 92
s 281
= 280 282
imp 283 10
all 284
imp 285 10
* 2 282
+ 287 278
= 204 288
imp 289 10
all 290
imp 291 10
imp 292 10
imp 286 293
imp 294 10
imp 295 10
imp 277 296
imp 297 10
imp 298 10
imp 258 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 235 304
imp 220 305
imp 203 306
imp 186 307
all 308
all 309
all 310
all 311
* 2 0
+ 6 313
= 14 314
imp 312 315
imp 182 316
imp 167 317
imp 152 318
imp 136 319
imp 119 320
imp 101 321
all 322
all 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
all 332
all 333
= 102 123
imp 335 10
all 336
imp 337 10
+ 128 83
= 40 339
imp 340 10
all 341
imp 342 10
imp 343 10
imp 338 344
imp 345 10
* 84 240
s 347
= 121 348
imp 349 10
all 350
imp 351 10
* 2 348
+ 353 84
= 26 354
imp 355 10
all 356
imp 357 10
imp 358 10
imp 352 359
imp 360 10
* 5 33
s 362
= 25 363
imp 364 10
all 365
imp 366 10
* 2 363
+ 368 14
= 40 369
imp 370 10
all 371
imp 372 10
imp 373 10
imp 367 374
imp 375 10
* 5 240
s 377
= 32 378
imp 379 10
all 380
imp 381 10
* 2 378
+ 383 6
= 26 384
imp 385 10
all 386
imp 387 10
imp 388 10
imp 382 389
imp 390 10
= 3 33
imp 392 10
all 393
imp 394 10
* 1 110
s 396
= 25 397
imp 398 10
all 399
imp 400 10
* 2 397
+ 402 14
= 85 403
imp 404 10
all 405
imp 406 10
imp 407 10
imp 401 408
imp 409 10
* 1 40
s 411
= 32 412
imp 413 10
all 414
imp 415 10
* 2 412
+ 417 6
= 103 418
imp 419 10
all 420
imp 421 10
imp 422 10
imp 416 423
imp 424 10
= 32 33
imp 426 10
all 427
imp 428 10
* 33 0
+ 6 430
s 431
+ 432 2
s 5
* 434 85
s 435
= 433 436
imp 437 10
all 438
imp 439 10
* 2 436
+ 441 431
= 92 442
imp 443 10
all 444
imp 445 10
imp 446 10
imp 440 447
imp 448 10
* 14 33
s 450
+ 451 2
* 434 103
s 453
= 452 454
imp 455 10
all 456
imp 457 10
* 2 454
+ 459 450
= 110 460
imp 461 10
all 462
imp 463 10
imp 464 10
imp 458 465
imp 466 10
imp 467 10
imp 449 468
imp 469 10
imp 470 10
imp 429 471
imp 472 10
imp 473 10
all 474
imp 475 10
imp 425 476
imp 410 477
imp 395 478
all 479
all 480
all 481
= 25 6
imp 483 10
all 484
imp 485 10
imp 482 486
imp 391 487
imp 376 488
imp 361 489
imp 346 490
all 491
all 492
all 493
all 494
all 495
all 496
all 497
all 498
= 102 240
imp 500 10
all 501
imp 502 10
+ 4 2
= 504 0
imp 505 10
all 506
imp 507 10
* 84 6
s 509
= 121 510
imp 511 10
all 512
imp 513 10
* 2 510
+ 515 84
= 14 516
imp 517 10
all 518
imp 519 10
imp 520 10
imp 514 521
imp 522 10
= 25 40
imp 524 10
all 525
imp 526 10
* 6 103
s 528
+ 529 2
s 24
* 531 0
s 532
= 530 533
imp 534 10
all 535
imp 536 10
* 2 533
+ 538 528
= 4 539
imp 540 10
all 541
imp 542 10
imp 543 10
imp 537 544
imp 545 10
imp 64 546
imp 527 547
all 548
all 549
* 137 6
s 551
= 82 552
imp 553 10
all 554
imp 555 10
* 2 552
+ 557 4
= 14 558
imp 559 10
all 560
imp 561 10
imp 562 10
imp 556 563
imp 564 10
imp 565 10
imp 550 566
imp 567 10
imp 568 10
imp 523 569
imp 570 10
imp 571 10
all 572
imp 573 10
imp 574 10
all 575
imp 576 10
= 25 33
imp 578 10
all 579
imp 580 10
imp 581 547
all 582
all 583
* 241 6
s 585
= 3 586
imp 587 10
all 588
imp 589 10
* 2 586
+ 591 0
= 14 592
imp 593 10
all 594
imp 595 10
imp 596 10
imp 590 597
imp 598 10
imp 599 10
imp 584 600
imp 601 10
imp 602 10
imp 523 603
imp 604 10
imp 605 10
all 606
imp 607 10
imp 608 10
all 609
imp 610 10
+ 14 2
= 612 6
imp 613 10
all 614
imp 615 10
imp 611 616
imp 577 617
imp 508 618
imp 503 619
all 620
all 621
all 622
all 623
all 624
+ 241 2
= 626 26
imp 627 10
all 628
imp 629 10
* 240 0
+ 4 631
= 632 14
= 240 83
= 6 83
imp 634 635
= 102 26
imp 637 10
all 638
imp 639 10
* 26 14
+ 641 2
= 642 0
imp 643 10
imp 429 644
imp 645 10
imp 646 10
all 647
imp 648 10
imp 640 649
imp 650 10
imp 636 651
imp 652 10
= 2 14
imp 634 654
= 32 26
imp 656 10
all 657
imp 658 10
* 26 2
+ 660 6
= 661 0
imp 662 10
all 663
imp 664 10
imp 665 10
imp 659 666
imp 667 10
imp 640 668
imp 669 10
imp 655 670
imp 671 10
= 6 0
= 2 4
imp 674 10
imp 673 675
imp 676 10
imp 672 677
imp 653 678
imp 633 679
imp 630 680
all 681
all 682
all 683
all 684
all 685
all 686
imp 687 10
imp 625 688
imp 689 10
imp 690 10
imp 499 691
imp 692 10
imp 693 10
imp 334 694
imp 695 10
imp 696 10
imp 81 697
imp 698 10"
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
v n11
* 51 717
s 718
= 562 719
imp 720 89
all 721
imp 722 89
v n12
* 1 719
+ 725 127
= 724 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 723 731
imp 732 89
v n9
* 51 734
s 735
= 216 736
imp 737 89
all 738
imp 739 89
v n10
* 1 736
+ 742 0
= 741 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 740 748
imp 749 89
s 51
+ 751 1
* 51 519
s 753
= 752 754
imp 755 89
all 756
imp 757 89
* 1 754
+ 759 51
= 690 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 758 765
imp 766 89
s 512
* 768 717
s 769
= 665 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 112
= 724 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
* 768 734
s 784
= 169 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 17
= 741 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
* 768 519
s 799
= 7 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 5
= 690 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
= 562 741
imp 814 89
all 815
imp 816 89
v n15
* 561 818
s 819
= 665 820
imp 821 89
all 822
imp 823 89
v n16
* 1 820
+ 826 112
= 825 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 824 832
imp 833 89
v n13
* 561 835
s 836
= 169 837
imp 838 89
all 839
imp 840 89
v n14
* 1 837
+ 843 17
= 842 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 841 849
imp 850 89
* 561 717
s 852
= 7 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 5
= 724 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
* 741 127
+ 5 867
s 868
+ 869 1
s 563
* 871 825
s 872
= 870 873
imp 874 89
all 875
imp 876 89
v n17
* 1 873
+ 879 868
= 878 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 877 885
imp 886 89
* 741 112
+ 5 888
s 889
+ 890 1
* 871 842
s 892
= 891 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 889
= 818 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
* 17 741
s 907
+ 908 1
* 871 724
s 910
= 909 911
imp 912 89
all 913
imp 914 89
* 1 911
+ 916 907
= 835 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 915 922
imp 923 89
imp 924 89
imp 906 925
imp 926 89
imp 927 89
imp 887 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 866 933
imp 851 934
imp 834 935
imp 817 936
all 937
all 938
all 939
all 940
* 1 112
+ 5 942
= 17 943
imp 941 944
imp 813 945
imp 798 946
imp 783 947
imp 767 948
imp 750 949
imp 733 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
all 962
= 562 112
imp 964 89
all 965
imp 966 89
s 133
+ 968 1
= 969 135
imp 970 89
all 971
imp 972 89
imp 108 973
imp 967 974
all 975
all 976
all 977
all 978
= 216 754
imp 980 89
all 981
imp 982 89
+ 759 0
= 690 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 983 989
imp 990 89
* 51 364
s 992
= 752 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 51
= 512 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
* 561 519
s 1007
= 169 1008
imp 1009 89
all 1010
imp 1011 89
* 1 1008
+ 1013 17
= 690 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1012 1019
imp 1020 89
* 561 364
s 1022
= 7 1023
imp 1024 89
all 1025
imp 1026 89
* 1 1023
+ 1028 5
= 512 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1027 1034
imp 1035 89
= 665 519
imp 1037 89
all 1038
imp 1039 89
* 283 741
s 1041
= 169 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 17
= 717 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
* 283 690
s 1056
= 7 1057
imp 1058 89
all 1059
imp 1060 89
* 1 1057
+ 1062 5
= 734 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
= 7 519
imp 1071 89
all 1072
imp 1073 89
* 519 112
+ 5 1075
s 1076
+ 1077 1
s 561
* 1079 717
s 1080
= 1078 1081
imp 1082 89
all 1083
imp 1084 89
* 1 1081
+ 1086 1076
= 724 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1085 1092
imp 1093 89
* 17 519
s 1095
+ 1096 1
* 1079 734
s 1098
= 1097 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 1095
= 741 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 89
imp 1094 1113
imp 1114 89
imp 1115 89
imp 1074 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1070 1121
imp 1055 1122
imp 1040 1123
all 1124
all 1125
all 1126
imp 1127 186
imp 1036 1128
imp 1021 1129
imp 1006 1130
imp 991 1131
all 1132
all 1133
all 1134
all 1135
all 1136
all 1137
all 1138
all 1139
= 70 5
imp 1141 89
all 1142
imp 1143 89
imp 192 108
imp 1144 1145
all 1146
all 1147
* 51 5
s 1149
= 752 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 51
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
= 169 0
imp 1164 89
all 1165
imp 1166 89
* 5 364
s 1168
+ 1169 1
s 168
* 1171 112
s 1172
= 1170 1173
imp 1174 89
all 1175
imp 1176 89
* 1 1173
+ 1178 1168
= 127 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
imp 1177 1184
imp 1185 89
imp 325 1186
imp 1167 1187
all 1188
all 1189
imp 1163 89
imp 1190 1191
imp 1192 89
imp 1193 89
imp 1163 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
all 1202
* 168 690
s 1204
= 7 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 5
= 734 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
imp 1218 528
imp 511 1219
all 1220
all 1221
= 169 112
imp 1223 89
all 1224
imp 1225 89
= 364 643
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 641 1231
imp 1232 89
imp 1233 528
imp 1226 1234
imp 1222 1235
all 1236
all 1237
all 1238
all 1239
all 1240
all 1241
all 1242
* 5 519
s 1244
+ 1245 1
= 1246 1173
imp 1247 89
all 1248
imp 1249 89
+ 1178 1244
= 127 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1250 1256
imp 1257 89
imp 325 1258
imp 683 1259
all 1260
all 1261
imp 679 89
imp 1262 1263
imp 1264 89
imp 1265 89
imp 1163 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
= 169 768
imp 1275 89
all 1276
imp 1277 89
imp 1278 1259
all 1279
all 1280
* 112 364
s 1282
+ 1283 1
* 1079 5
s 1285
= 1284 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 1282
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 89
imp 1281 1300
imp 1301 89
imp 1302 89
imp 1163 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1274 1311
all 1312
all 1313
all 1314
imp 1274 89
all 1316
imp 1317 89
all 1318
all 1319
* 5 512
s 1321
+ 1322 1
= 1323 1173
imp 1324 89
all 1325
imp 1326 89
+ 1178 1321
= 127 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 325 1335
imp 1167 1336
all 1337
all 1338
= 665 1150
imp 1340 89
all 1341
imp 1342 89
+ 1155 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 1163 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
= 1 51
imp 1363 1364
all 1365
all 1366
= 665 1286
imp 1368 89
all 1369
imp 1370 89
+ 1291 112
= 17 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1371 1377
imp 1378 89
imp 1379 89
imp 1281 1380
imp 1381 89
imp 1382 89
imp 1163 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
= 169 519
imp 1392 89
all 1393
imp 1394 89
* 5 690
s 1396
+ 1397 1
= 1398 1173
imp 1399 89
all 1400
imp 1401 89
+ 1178 1396
= 127 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1402 1408
imp 1409 89
imp 325 1410
imp 1395 1411
all 1412
all 1413
* 563 5
s 1415
= 665 1416
imp 1417 89
all 1418
imp 1419 89
* 1 1416
+ 1421 112
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
imp 1429 89
imp 1414 1430
imp 1431 89
imp 1432 89
imp 1163 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 5 942
imp 1442 89
imp 1441 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1391 1448
all 1449
all 1450
all 1451
= 562 1416
imp 1453 89
all 1454
imp 1455 89
+ 1421 127
= 17 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1456 1462
imp 1463 89
imp 1464 89
imp 1414 1465
imp 1466 89
imp 1467 89
imp 1163 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1441 104
imp 1476 1477
all 1478
all 1479
all 1480
all 1481
* 5 734
s 1483
+ 1484 1
= 1485 1173
imp 1486 89
all 1487
imp 1488 89
+ 1178 1483
= 127 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1489 1495
imp 1496 89
imp 325 1497
imp 683 1498
all 1499
all 1500
imp 1501 1263
imp 1502 89
imp 1503 89
imp 1163 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
+ 690 512
= 169 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 1498
all 1518
all 1519
* 364 112
s 1521
+ 1522 1
+ 512 127
s 1524
* 1525 5
s 1526
= 1523 1527
imp 1528 89
all 1529
imp 1530 89
* 1 1527
+ 1532 1521
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1531 1538
imp 1539 89
imp 1540 89
imp 1520 1541
imp 1542 89
imp 1543 89
imp 1163 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1512 1552
all 1553
all 1554
imp 1274 1555
all 1556
all 1557
all 1558
= 169 690
imp 1560 89
all 1561
imp 1562 89
imp 1563 1498
all 1564
all 1565
* 768 5
s 1567
= 562 1568
imp 1569 89
all 1570
imp 1571 89
* 1 1568
+ 1573 127
= 17 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1572 1579
imp 1580 89
imp 1581 89
imp 1566 1582
imp 1583 89
imp 1584 89
imp 1163 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1395 1498
all 1594
all 1595
imp 1596 1430
imp 1597 89
imp 1598 89
imp 1163 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 1144
imp 1593 1608
imp 132 1609
all 1610
all 1611
all 1612
all 1613
all 1614
imp 1274 229
all 1616
all 1617
imp 229 1618
all 1619
= 216 364
imp 1621 89
all 1622
imp 1623 89
imp 1607 108
imp 1593 1625
imp 132 1626
imp 1624 1627
all 1628
all 1629
all 1630
all 1631
all 1632
= 665 364
imp 1634 89
all 1635
imp 1636 89
* 127 112
+ 1638 17
= 1639 364
imp 1640 89
imp 1637 1641
imp 1642 89
= 7 364
imp 1644 89
all 1645
imp 1646 89
* 127 5
+ 1648 1
= 1649 364
imp 1650 89
imp 1647 1651
imp 1652 89
= 112 5
= 17 1
imp 1655 89
imp 1654 1656
imp 1657 89
imp 1653 1658
imp 1643 1659
all 1660
all 1661
all 1662
all 1663
all 1664
all 1665
= 17 0
= 5 0
imp 1667 1668
= 7 127
imp 1670 89
all 1671
imp 1672 89
+ 348 1
= 1674 127
imp 1675 89
imp 1673 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 493 1681
imp 1682 89
imp 1669 1683
imp 1684 89
imp 1667 191
+ 148 1
= 1687 127
imp 1688 89
imp 1673 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 493 1694
imp 1695 89
imp 1686 1696
imp 1697 89
imp 1698 104
imp 1685 1699
all 1700
all 1701
all 1702
all 1703
+ 69 1
= 1705 112
imp 1706 89
imp 423 1707
imp 1708 89
imp 1709 1685
all 1710
all 1711
all 1712
all 1713
= 5 112
imp 1667 1715
+ 238 17
= 1717 127
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1226 1722
imp 1723 89
imp 493 1724
imp 1725 89
imp 1716 1726
imp 1727 89
= 1 112
imp 1667 1729
+ 238 5
= 1731 127
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 423 1736
imp 1737 89
imp 493 1738
imp 1739 89
imp 1730 1740
imp 1741 89
imp 1742 104
imp 1728 1743
all 1744
all 1745
all 1746
all 1747
imp 1709 1742
all 1749
all 1750
all 1751
all 1752
+ 563 1
= 1754 512
imp 1755 89
all 1756
imp 1757 89
+ 127 1521
= 1759 17
= 364 0
imp 1761 1668
= 216 512
imp 1763 89
all 1764
imp 1765 89
* 512 17
+ 1767 1
= 1768 112
imp 1769 89
imp 1074 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1766 1775
imp 1776 89
imp 1762 1777
imp 1778 89
= 1 17
imp 1761 1780
= 7 512
imp 1782 89
all 1783
imp 1784 89
* 512 1
+ 1786 5
= 1787 112
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
imp 1766 1794
imp 1795 89
imp 1781 1796
imp 1797 89
= 1 127
imp 1799 89
imp 1715 1800
imp 1801 89
imp 1798 1802
imp 1779 1803
imp 1760 1804
imp 1758 1805
all 1806
all 1807
all 1808
all 1809
all 1810
all 1811
imp 1812 89
imp 1633 1813
imp 1814 89
imp 1815 89
imp 1140 1816
imp 1817 89
imp 1818 89
imp 963 1819
imp 1820 89
hyp
mp 716 1822 1822
mp 963 1822 1822
mp 1140 1822 1822
mp 1633 1822 1822
mp 1812 1826 1822
intro 1827
mp 1815 1825 1828
intro 1829
mp 1818 1824 1830
intro 1831
mp 1821 1823 1832
intro 1833
intro 1834
= 112 0
imp 1761 1836
* 512 127
+ 1838 1
= 1839 112
imp 1840 89
imp 1074 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1766 1846
imp 1847 89
imp 1837 1848
imp 1849 89
= 512 0
imp 1851 1667
= 216 519
imp 1853 89
all 1854
imp 1855 89
= 7 690
imp 1857 89
all 1858
imp 1859 89
+ 1075 1
= 1861 127
imp 1862 89
imp 1860 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1856 1868
imp 1869 89
imp 1852 1870
imp 1871 89
imp 1851 191
* 519 5
+ 1874 1
= 1875 127
imp 1876 89
imp 1860 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1856 1882
imp 1883 89
imp 1873 1884
imp 1885 89
imp 1886 1655
imp 1872 1887
= 519 0
imp 1889 1668
= 216 690
imp 1891 89
all 1892
imp 1893 89
= 7 734
imp 1895 89
all 1896
imp 1897 89
* 690 17
+ 1899 1
= 1900 364
imp 1901 89
imp 1898 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1894 1907
imp 1908 89
imp 1890 1909
imp 1910 89
imp 1889 191
* 690 5
+ 1913 1
= 1914 364
imp 1915 89
imp 1898 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1894 1921
imp 1922 89
imp 1912 1923
imp 1924 89
imp 1925 104
imp 1911 1926
all 1927
= 1674 512
imp 1929 89
imp 1673 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 493 1935
imp 1936 89
imp 1669 1937
imp 1938 89
= 1687 512
imp 1940 89
imp 1673 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 493 1946
imp 1947 89
imp 1686 1948
imp 1949 89
imp 1950 104
imp 1939 1951
all 1952
all 1953
spec 1703 17 1822
spec 1954 364 1955
spec 1928 5 1956
spec 1888 112 1957
mp 1779 1958 1822
+ 1521 127
= 1960 17
imp 1961 89
imp 1758 1962
imp 1963 89
= 127 0
imp 1851 1965
* 519 364
+ 1967 1
= 1968 127
imp 1969 89
imp 1860 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1856 1975
imp 1976 89
imp 1966 1977
imp 1978 89
imp 1843 1979
imp 1879 1911
all 1981
= 1705 364
imp 1983 89
imp 423 1984
imp 1985 89
imp 1986 1939
all 1987
all 1988
spec 1713 17 1822
spec 1989 364 1990
spec 1982 112 1991
spec 1980 127 1992
mp 1758 1822 1822
+ 1838 364
= 1995 1
+ 1282 127
+ 364 1838
= 1 1998
= 1998 1
+ 127 1282
+ 364 1
+ 1 364
= 2002 2003
spec 15 127 1822
spec 2004 1282 2005
= 1998 2002
* 1 512
= 1786 2008
spec 66 364 1822
spec 2009 112 2010
refl 1759
law 2012
subst 2007 1521 1282 2011 2013
subst 2000 2001 1997 2006 2014
subst 1999 1759 1997 2015 2013
= 1995 2003
refl 1960
law 2018
subst 2017 1521 1282 2011 2019
subst 1996 1997 1759 2016 2020
subst 1996 1759 17 1822 2021
mp 1961 1994 2022
intro 2023
mp 1964 1993 2024
mp 1850 1959 2025
mp 1715 1822 2026
= 127 17
imp 1761 2028
+ 1786 364
= 2030 112
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 1758 2035
imp 2036 89
imp 1766 2037
imp 2038 89
imp 2029 2039
imp 2040 89
imp 1851 1715
* 519 1
+ 2043 17
= 2044 127
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 1395 2049
imp 2050 89
imp 1856 2051
imp 2052 89
imp 2042 2053
imp 2054 89
imp 1851 1729
+ 2043 5
= 2057 127
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 1074 2062
imp 2063 89
imp 1856 2064
imp 2065 89
imp 2056 2066
imp 2067 89
imp 2068 104
imp 2055 2069
= 5 127
imp 1889 2071
* 690 1
+ 2073 17
= 2074 364
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 1563 2079
imp 2080 89
imp 1894 2081
imp 2082 89
imp 2072 2083
imp 2084 89
imp 1889 1799
+ 2073 5
= 2087 364
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 1860 2092
imp 2093 89
imp 1894 2094
imp 2095 89
imp 2086 2096
imp 2097 89
imp 2098 104
imp 2085 2099
all 2100
= 5 364
imp 1667 2102
= 1717 512
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 1226 2108
imp 2109 89
imp 493 2110
imp 2111 89
imp 2103 2112
imp 2113 89
= 1 364
imp 1667 2115
= 1731 512
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 423 2121
imp 2122 89
imp 493 2123
imp 2124 89
imp 2116 2125
imp 2126 89
imp 2127 104
imp 2114 2128
all 2129
all 2130
spec 1747 17 1822
spec 2131 364 2132
spec 2101 1 2133
spec 2070 127 2134
mp 1798 2135 1822
imp 1843 2068
imp 1879 2098
all 2138
imp 1986 2127
all 2140
all 2141
spec 1752 17 1822
spec 2142 364 2143
spec 2139 112 2144
spec 2137 127 2145
mp 1964 2146 2024
mp 2041 2136 2147
mp 1799 2027 2148
intro 2149
intro 2150
intro 2151
intro 2152
intro 2153
gen 2154
gen 2155
gen 2156
gen 2157
gen 2158
gen 2159
mp 1812 1835 2160
intro 2161
= 0 17
= 0 1
imp 2164 89
imp 229 2165
spec 189 0 1822
spec 2166 17 2167
= 216 168
imp 2169 89
all 2170
imp 2171 89
imp 186 229
imp 2172 2173
imp 108 229
imp 225 2175
all 2176
spec 125 51 1822
spec 2177 193 2178
spec 2174 17 2179
imp 97 220
spec 175 0 1822
spec 2181 1 2182
spec 97 1 1822
mp 97 2183 2184
mp 220 2180 2185
mp 423 1822 1822
intro 2187
intro 2188
mp 1708 1822 2189
intro 2190
dne 2191
mp 423 2186 2192
mp 493 2168 2193
refl 17
law 2195
subst 1729 17 0 1822 2196
mp 2163 2194 2197
intro 2198
dne 2199
intro 2200
mp 1730 1822 2201
mp 423 1822 2192
spec 1733 5 1822
mp 1706 1822 1822
intro 2205
intro 2206
mp 1708 1822 2207
intro 2208
dne 2209
mp 1706 2204 2210
intro 2211
mp 1735 2203 2212
intro 2213
intro 2214
mp 1739 2202 2215
intro 2216
intro 2217
gen 2218
gen 2219
gen 2220
gen 2221
mp 1753 2162 2222
intro 2223
imp 1667 89
= 665 127
imp 2226 89
all 2227
imp 2228 89
imp 2229 1719
imp 2230 89
= 169 127
imp 2232 89
all 2233
imp 2234 89
* 127 1
+ 2236 17
= 2237 364
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
= 112 17
imp 1637 2239
imp 2246 89
imp 2245 89
imp 104 2248
= 562 364
imp 2250 89
all 2251
imp 2252 89
+ 1648 112
= 2254 364
imp 2255 89
imp 2253 2256
imp 2257 89
* 364 17
+ 2259 127
= 2260 512
imp 2261 89
imp 1758 2262
imp 2263 89
* 364 5
+ 2265 1
= 2266 512
imp 2267 89
imp 1785 2268
imp 2269 89
= 127 1
imp 2271 89
imp 37 2272
imp 2273 89
imp 2270 2274
imp 2264 2275
+ 768 1
= 2277 519
imp 2278 89
all 2279
imp 2280 89
* 512 112
+ 2282 364
= 2283 519
imp 2284 89
imp 2281 2285
imp 2286 89
* 512 5
+ 2288 1
= 2289 519
imp 2290 89
imp 1074 2291
imp 2292 89
= 364 1
imp 2294 89
imp 1654 2295
imp 2296 89
imp 2293 2297
imp 2287 2298
all 2299
= 665 690
imp 2301 89
all 2302
imp 2303 89
* 519 127
+ 2305 17
= 2306 690
imp 2307 89
imp 2304 2308
imp 2309 89
= 1875 690
imp 2311 89
imp 1860 2312
imp 2313 89
= 127 5
imp 2315 1656
imp 2316 89
imp 2314 2317
imp 2310 2318
all 2319
all 2320
= 665 734
imp 2322 89
all 2323
imp 2324 89
* 690 112
+ 2326 17
= 2327 734
imp 2328 89
imp 2325 2329
imp 2330 89
= 1914 734
imp 2332 89
imp 1898 2333
imp 2334 89
imp 2335 1658
imp 2331 2336
all 2337
all 2338
all 2339
= 1639 741
imp 2341 89
imp 1637 2342
imp 2343 89
= 1649 741
imp 2345 89
imp 1647 2346
imp 2347 89
imp 2348 1658
imp 2344 2349
all 2350
all 2351
all 2352
all 2353
spec 1665 364 1822
spec 2354 127 2355
spec 2340 5 2356
spec 2321 112 2357
spec 2300 1 2358
spec 2276 17 2359
mp 2258 2360 1822
mp 2247 2361 1822
mp 2245 1822 1822
intro 2363
intro 2364
mp 2249 2362 2365
intro 2366
dne 2367
intro 2368
mp 1637 1822 1822
mp 2238 2370 1822
intro 2371
mp 2247 2369 2372
mp 2245 1822 2373
intro 2374
gen 2375
mp 2240 1822 2376
intro 2377
dne 2378
intro 2379
mp 2241 1822 1822
intro 2381
intro 2382
mp 2243 1822 2383
intro 2384
dne 2385
mp 2241 2380 2386
intro 2387
mp 2235 1822 1822
intro 2389
intro 2390
mp 2243 1822 2391
intro 2392
dne 2393
mp 2235 2388 2394
intro 2395
imp 1836 2071
imp 359 2244
imp 2398 89
imp 2397 2399
mp 2398 1822 1822
intro 2401
intro 2402
mp 2400 1822 2403
intro 2404
dne 2405
= 0 112
imp 2407 89
= 2 127
imp 2409 89
all 2410
imp 2411 89
imp 2165 229
imp 97 2413
spec 210 0 1822
spec 2414 112 2415
spec 97 112 1822
mp 2412 2416 2417
refl 0
law 2419
subst 191 0 112 1822 2420
mp 1836 1822 2421
intro 2422
mp 2408 2418 2423
mp 359 2406 2424
mp 2244 2396 2425
intro 2426
mp 2229 1822 1822
mp 1718 2428 1822
intro 2429
mp 2231 2427 2430
mp 37 1822 2431
intro 2432
gen 2433
mp 1720 1822 2434
intro 2435
dne 2436
intro 2437
mp 1721 1822 1822
intro 2439
intro 2440
mp 1723 1822 2441
intro 2442
dne 2443
mp 1721 2438 2444
intro 2445
mp 1226 1822 1822
intro 2447
intro 2448
mp 1723 1822 2449
intro 2450
dne 2451
mp 1226 2446 2452
intro 2453
mp 1725 1822 1822
intro 2455
intro 2456
mp 1727 1822 2457
intro 2458
dne 2459
imp 2163 89
= 2 112
imp 2462 89
all 2463
imp 2464 89
spec 2414 17 2415
spec 97 17 1822
mp 2465 2466 2467
subst 191 0 17 1822 2420
mp 1667 1822 2469
intro 2470
mp 2461 2468 2471
mp 493 2460 2472
mp 1724 2454 2473
mp 104 1822 2474
intro 2475
= 1 5
mp 1730 1822 1822
intro 2478
intro 2479
mp 1741 1822 2480
intro 2481
dne 2482
mp 1667 2483 1822
refl 1
law 2485
subst 2477 1 112 2484 2486
mp 1716 1822 1822
intro 2488
intro 2489
mp 1727 1822 2490
intro 2491
dne 2492
mp 1667 2493 1822
subst 1655 112 1 2487 2494
mp 104 1822 2495
intro 2496
mp 2225 2476 2497
intro 2498
dne 2499
intro 2500
intro 2501
gen 2502
gen 2503
gen 2504
gen 2505
mp 1748 2224 2506
intro 2507
mp 1669 1822 2201
spec 1679 1 1822
mp 1709 2510 1822
intro 2511
intro 2512
mp 1682 2509 2513
intro 2514
intro 2515
gen 2516
gen 2517
gen 2518
gen 2519
mp 1714 2508 2520
intro 2521
mp 1682 1822 1822
intro 2523
intro 2524
mp 1684 1822 2525
intro 2526
dne 2527
mp 493 2528 2472
= 147 364
imp 2530 89
imp 1647 2531
imp 2532 89
imp 2533 89
all 2534
imp 1836 1668
imp 2535 89
imp 359 2537
imp 2538 89
imp 2536 2539
mp 2538 1822 1822
intro 2541
intro 2542
mp 2540 1822 2543
intro 2544
dne 2545
mp 359 2546 2424
imp 2245 187
+ 1638 5
= 2549 364
imp 2550 89
imp 511 2551
imp 2552 89
= 665 512
imp 2554 89
all 2555
imp 2556 89
* 364 127
+ 2558 17
= 2559 512
imp 2560 89
imp 2557 2561
imp 2562 89
+ 1521 1
= 2564 512
imp 2565 89
imp 1785 2566
imp 2567 89
= 127 112
imp 2569 1656
imp 2570 89
imp 2568 2571
imp 2563 2572
= 562 519
imp 2574 89
all 2575
imp 2576 89
* 512 364
+ 2578 112
= 2579 519
imp 2580 89
imp 2577 2581
imp 2582 89
= 364 5
= 112 1
imp 2585 89
imp 2584 2586
imp 2587 89
imp 2293 2588
imp 2583 2589
all 2590
* 519 512
+ 2592 17
= 2593 690
imp 2594 89
imp 2304 2595
imp 2596 89
= 512 5
imp 2598 1656
imp 2599 89
imp 2314 2600
imp 2597 2601
all 2602
all 2603
spec 2340 112 2356
spec 2604 5 2605
spec 2591 17 2606
spec 2573 1 2607
mp 2553 2608 1822
mp 2533 2609 1822
mp 2548 2610 2365
intro 2611
dne 2612
intro 2613
mp 2530 1822 1822
intro 2615
intro 2616
mp 2532 1822 2617
intro 2618
dne 2619
mp 2530 2614 2620
intro 2621
mp 1647 1822 1822
intro 2623
intro 2624
mp 2532 1822 2625
intro 2626
dne 2627
mp 1647 2622 2628
intro 2629
mp 2533 2630 1822
mp 2245 1822 2631
intro 2632
gen 2633
mp 2535 2547 2634
intro 2635
dne 2636
intro 2637
mp 1675 1822 1822
intro 2639
intro 2640
mp 1677 1822 2641
intro 2642
dne 2643
mp 1675 2638 2644
intro 2645
mp 1673 1822 1822
intro 2647
intro 2648
mp 1677 1822 2649
intro 2650
dne 2651
mp 1673 2646 2652
intro 2653
mp 1678 2654 1822
mp 37 1822 2655
intro 2656
gen 2657
mp 1680 2529 2658
intro 2659
dne 2660
mp 104 1822 2661
intro 2662
mp 1686 1822 1822
intro 2664
intro 2665
mp 1697 1822 2666
intro 2667
dne 2668
mp 1667 2669 1822
subst 2477 1 0 2670 2486
mp 1669 1822 1822
intro 2672
intro 2673
mp 1684 1822 2674
intro 2675
dne 2676
mp 1667 2677 1822
subst 1655 0 1 2671 2678
mp 104 1822 2679
intro 2680
mp 2225 2663 2681
intro 2682
dne 2683
intro 2684
intro 2685
gen 2686
gen 2687
gen 2688
gen 2689
mp 1704 2522 2690
intro 2691
= 364 193
imp 2693 89
all 2694
spec 337 127 1822
= 216 283
imp 2697 89
all 2698
imp 2699 89
= 216 561
imp 2701 89
all 2702
imp 2703 89
= 562 5
imp 2705 89
all 2706
imp 2707 89
imp 2708 229
imp 2704 2709
spec 2177 168 2178
spec 2710 127 2711
spec 2181 17 2182
mp 2465 2713 2467
mp 2700 2712 2714
intro 2370
intro 2716
mp 1642 1822 2717
intro 2718
dne 2719
mp 1637 2715 2720
mp 1624 2696 2721
imp 1654 89
imp 2028 2723
imp 2724 89
= 562 6
imp 2726 89
all 2727
imp 2728 89
* 193 127
+ 2730 112
= 2731 512
imp 2732 89
imp 2729 2733
imp 2734 89
* 193 17
+ 2736 5
= 2737 512
imp 2738 89
imp 173 2739
imp 2740 89
= 113 364
imp 2742 89
all 2743
imp 2744 89
= 2002 112
imp 2746 89
all 2747
imp 2748 89
+ 512 1
= 2750 5
imp 2751 89
all 2752
imp 2753 89
= 8 512
imp 2755 89
all 2756
imp 2757 89
imp 2758 2294
imp 2754 2759
spec 214 127 1822
spec 2760 17 2761
= 665 168
imp 2763 89
all 2764
imp 2765 89
* 6 112
+ 2767 17
= 2768 519
+ 58 127
= 2770 519
imp 2771 363
imp 2769 2772
imp 2766 2773
= 562 283
imp 2775 89
all 2776
imp 2777 89
* 168 5
+ 2779 112
= 2780 690
* 168 1
+ 2782 364
= 2783 690
imp 2784 204
imp 2781 2785
imp 2778 2786
all 2787
= 1754 561
imp 2789 89
all 2790
imp 2791 89
* 283 5
+ 2793 127
= 2794 734
= 587 734
imp 2796 204
imp 2795 2797
imp 2792 2798
all 2799
all 2800
= 569 741
= 572 741
imp 2803 204
imp 2802 2804
imp 567 2805
all 2806
all 2807
all 2808
= 569 717
= 572 717
imp 2811 204
imp 2810 2812
imp 567 2813
all 2814
all 2815
all 2816
all 2817
spec 581 512 1822
spec 2818 1 2819
spec 2809 5 2820
spec 2801 112 2821
spec 2788 17 2822
spec 2774 127 2823
mp 173 2824 1822
mp 2738 2825 1822
mp 2732 2826 1822
mp 2749 2762 2827
= 1754 168
imp 2829 89
all 2830
imp 2831 89
* 6 364
+ 2833 127
= 2834 519
+ 58 17
= 2836 519
imp 2837 2758
imp 2835 2838
imp 2832 2839
= 2277 283
imp 2841 89
all 2842
imp 2843 89
+ 2779 364
= 2845 690
+ 2782 112
= 2847 690
imp 2848 204
imp 2846 2849
imp 2844 2850
all 2851
s 519
+ 2853 1
= 2854 561
imp 2855 89
all 2856
imp 2857 89
+ 2793 512
= 2859 734
imp 2860 2797
imp 2858 2861
all 2862
all 2863
spec 2809 112 2820
spec 2864 5 2865
spec 2852 127 2866
spec 2840 17 2867
mp 2729 2868 1822
mp 2732 2869 1822
mp 2738 2870 1822
mp 2745 2828 2871
mp 2028 1822 2872
+ 2730 5
= 2731 2874
+ 1 127
= 2876 42
imp 2877 2028
= 2003 13
imp 2879 2584
all 2880
spec 46 112 1822
spec 2881 5 2882
spec 2878 2730 2883
= 2834 1
= 519 1
= 2768 2836
refl 127
law 2888
subst 2115 127 17 2872 2889
refl 2737
law 2891
subst 2887 17 127 2890 2892
= 1 2768
subst 2894 2737 512 1822 2892
subst 2886 2737 2874 2893 2895
subst 2885 512 2874 2896 1822
mp 2875 2884 2897
mp 1654 2873 2898
intro 2899
intro 2900
mp 2738 1822 1822
intro 2902
intro 2903
mp 2740 1822 2904
intro 2905
dne 2906
mp 2738 2901 2907
intro 2908
mp 173 1822 1822
intro 2910
intro 2911
mp 2740 1822 2912
intro 2913
dne 2914
mp 173 2909 2915
intro 2916
= 665 5
imp 2918 89
all 2919
imp 2920 89
+ 942 17
= 2922 519
imp 2923 89
imp 2921 2924
imp 2925 89
subst 2926 364 193 1822 1822
mp 2741 2917 2927
intro 2928
mp 2732 1822 1822
intro 2930
intro 2931
mp 2734 1822 2932
intro 2933
dne 2934
mp 2732 2929 2935
intro 2936
mp 2729 1822 1822
intro 2938
intro 2939
mp 2734 1822 2940
intro 2941
dne 2942
mp 2729 2937 2943
intro 2944
= 1754 5
imp 2946 89
all 2947
imp 2948 89
* 1 364
+ 2950 127
= 2951 519
imp 2952 89
imp 2949 2953
imp 2954 89
subst 2955 364 193 1822 1822
mp 2735 2945 2956
mp 2725 1822 2957
intro 2958
gen 2959
mp 2695 2722 2960
intro 2961
dne 2962
intro 2963
intro 2964
gen 2965
gen 2966
gen 2967
gen 2968
gen 2969
gen 2970
mp 1666 2692 2971
intro 2972
= 238 5
imp 2974 89
all 2975
imp 2976 89
imp 192 121
imp 2977 2978
spec 1147 5 1822
spec 2979 1 2980
= 2002 127
imp 2982 89
all 2983
imp 2984 89
= 169 734
imp 2986 89
all 2987
imp 2988 89
* 5 741
s 2990
+ 2991 1
= 2992 1173
imp 2993 89
all 2994
imp 2995 89
+ 1178 2990
= 127 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2996 3002
imp 3003 89
imp 325 3004
imp 2989 3005
all 3006
all 3007
* 2853 5
s 3009
= 1754 3010
imp 3011 89
all 3012
imp 3013 89
* 1 3010
+ 3015 364
= 17 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3014 3021
imp 3022 89
imp 3023 89
imp 3008 3024
imp 3025 89
imp 3026 89
imp 1163 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 1563 3005
all 3036
all 3037
= 665 1568
imp 3039 89
all 3040
imp 3041 89
+ 1573 112
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 3050 89
imp 3038 3051
imp 3052 89
imp 3053 89
imp 1163 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 2977
imp 3035 3063
imp 2985 3064
= 2750 364
imp 3066 89
all 3067
imp 3068 89
= 169 741
imp 3070 89
all 3071
imp 3072 89
* 5 717
s 3074
+ 3075 1
= 3076 1173
imp 3077 89
all 3078
imp 3079 89
+ 1178 3074
= 127 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3080 3086
imp 3087 89
imp 325 3088
imp 3073 3089
all 3090
all 3091
s 690
* 3093 5
s 3094
= 562 3095
imp 3096 89
all 3097
imp 3098 89
* 1 3095
+ 3100 127
= 17 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3099 3106
imp 3107 89
imp 3108 89
imp 3092 3109
imp 3110 89
imp 3111 89
imp 1163 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 2989 3089
all 3121
all 3122
= 665 3010
imp 3124 89
all 3125
imp 3126 89
+ 3015 112
= 17 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3127 3133
imp 3134 89
imp 3135 89
imp 3123 3136
imp 3137 89
imp 3138 89
imp 1163 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 1144
imp 3120 3148
imp 3069 3149
all 3150
+ 519 1
= 3152 112
imp 3153 89
all 3154
imp 3155 89
= 169 717
imp 3157 89
all 3158
imp 3159 89
* 5 724
s 3161
+ 3162 1
= 3163 1173
imp 3164 89
all 3165
imp 3166 89
+ 1178 3161
= 127 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
imp 325 3175
imp 3160 3176
all 3177
all 3178
s 734
* 3180 5
s 3181
= 562 3182
imp 3183 89
all 3184
imp 3185 89
* 1 3182
+ 3187 127
= 17 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3186 3193
imp 3194 89
imp 3195 89
imp 3179 3196
imp 3197 89
imp 3198 89
imp 1163 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 1395 3176
all 3208
all 3209
imp 3210 1430
imp 3211 89
imp 3212 89
imp 1163 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 1144
imp 3207 3222
imp 3156 3223
all 3224
all 3225
* 5 835
s 3227
+ 3228 1
= 3229 1173
imp 3230 89
all 3231
imp 3232 89
+ 1178 3227
= 127 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
imp 325 3241
imp 1563 3242
all 3243
all 3244
imp 3245 1582
imp 3246 89
imp 3247 89
imp 1163 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 1395 3242
all 3257
all 3258
imp 3259 1430
imp 3260 89
imp 3261 89
imp 1163 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 1144
imp 3256 3271
imp 132 3272
all 3273
all 3274
all 3275
spec 1614 127 1822
spec 3276 112 3277
spec 3226 17 3278
spec 3151 5 3279
spec 3065 1 3280
mp 132 3281 1822
mp 1593 3282 1822
mp 1607 3283 1822
mp 1144 2981 3284
spec 2166 1 2167
imp 3062 229
imp 683 3089
all 3288
all 3289
imp 3290 1263
imp 3291 89
imp 3292 89
imp 1163 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 229
all 3302
spec 1619 127 1822
mp 1624 3304 1822
spec 3303 17 3305
spec 3287 1 3306
mp 1607 3307 1822
mp 229 3286 3308
subst 2477 1 0 1822 2486
mp 2164 3309 3310
intro 3311
mp 192 3285 3312
intro 3313
intro 3314
intro 3315
intro 3316
gen 3317
gen 3318
gen 3319
gen 3320
gen 3321
mp 1633 2973 3322
intro 3323
imp 1391 229
all 3325
imp 1617 3326
all 3327
imp 1363 229
all 3329
ind 1617
imp 1167 1259
all 3332
all 3333
imp 3334 1352
imp 3335 89
imp 3336 89
imp 1163 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 1364
spec 1366 5 1822
spec 3346 1 3347
mp 1363 3348 1822
subst 2477 1 51 3349 2486
spec 92 51 1822
subst 229 51 1 3350 3351
intro 3352
gen 3353
mp 3330 3331 3354
= 169 2853
imp 3356 89
all 3357
imp 3358 89
imp 3359 1411
all 3360
all 3361
* 871 5
s 3363
= 665 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 112
= 17 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
imp 3377 89
imp 3362 3378
imp 3379 89
imp 3380 89
imp 1163 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 1566 3051
imp 3390 89
imp 3391 89
imp 1163 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
* 1 127
= 5 3401
imp 3402 89
imp 3400 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3389 3408
imp 1278 1498
all 3410
all 3411
imp 3412 1380
imp 3413 89
imp 3414 89
imp 1163 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 1395 3005
all 3424
all 3425
imp 3426 1430
imp 3427 89
imp 3428 89
imp 1163 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
= 5 2950
imp 3438 89
imp 3437 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3423 3444
all 3445
spec 1451 17 1822
spec 3446 5 3447
spec 3409 1 3448
mp 1391 3449 1822
mp 1442 1822 1822
intro 3451
intro 3452
mp 1444 1822 3453
intro 3454
dne 3455
refl 5
law 3457
subst 1780 5 942 3456 3458
spec 236 1 1822
spec 235 112 3460
imp 3400 229
spec 3462 1 1822
mp 1441 1822 1822
intro 3464
intro 3465
mp 1444 1822 3466
intro 3467
dne 3468
mp 1441 3463 3469
mp 229 3461 3470
mp 359 3471 1822
subst 229 942 5 3459 3472
mp 225 1822 3473
intro 3474
gen 3475
mp 1447 3450 3476
intro 3477
dne 3478
intro 3479
gen 3480
intro 3481
gen 3482
mp 3328 3355 3483
intro 3484
gen 3485
mp 1620 3324 3486
intro 3487
imp 3301 89
all 3489
imp 683 3176
all 3491
all 3492
imp 3493 1263
imp 3494 89
imp 3495 89
imp 1163 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
spec 1319 364 1822
spec 3507 1 3508
= 2236 112
imp 3510 89
all 3511
imp 3512 89
* 364 1
= 3514 5
imp 3515 89
all 3516
imp 3517 89
imp 3123 3024
imp 3519 89
imp 3520 89
imp 1163 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
s 2282
+ 3530 1
= 3531 3010
imp 3532 89
all 3533
imp 3534 89
+ 3015 2282
= 17 3536
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
imp 3535 3541
imp 3542 89
imp 3543 89
imp 3123 3544
imp 3545 89
imp 3546 89
imp 1163 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3073 3176
all 3556
all 3557
s 2305
+ 3559 1
= 3560 3095
imp 3561 89
all 3562
imp 3563 89
+ 3100 2305
= 17 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3564 3570
imp 3571 89
imp 3572 89
imp 3558 3573
imp 3574 89
imp 3575 89
imp 1163 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
= 665 3095
imp 3585 89
all 3586
imp 3587 89
+ 3100 112
= 17 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3588 3594
imp 3595 89
imp 3596 89
imp 3558 3597
imp 3598 89
imp 3599 89
imp 1163 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
= 1648 1
imp 3608 3609
imp 3584 3610
imp 3160 3242
all 3612
all 3613
imp 3614 3196
imp 3615 89
imp 3616 89
imp 1163 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
= 665 3182
imp 3626 89
all 3627
imp 3628 89
+ 3187 112
= 17 3630
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3629 3635
imp 3636 89
imp 3637 89
imp 3614 3638
imp 3639 89
imp 3640 89
imp 1163 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 104
imp 3625 3650
all 3651
* 5 842
s 3653
+ 3654 1
= 3655 1173
imp 3656 89
all 3657
imp 3658 89
+ 1178 3653
= 127 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3659 3665
imp 3666 89
imp 325 3667
imp 1395 3668
all 3669
all 3670
imp 3671 1465
imp 3672 89
imp 3673 89
imp 1163 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3671 1430
imp 3683 89
imp 3684 89
imp 1163 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 104
imp 3682 3694
all 3695
all 3696
spec 1481 512 1822
spec 3697 127 3698
spec 3652 238 3699
spec 3611 17 3700
imp 511 3176
all 3702
all 3703
s 2793
= 3560 3705
imp 3706 89
all 3707
imp 3708 89
* 1 3705
+ 3710 2305
= 17 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3709 3716
imp 3717 89
imp 3718 89
imp 3704 3719
imp 3720 89
imp 3721 89
imp 1163 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
+ 717 519
= 169 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 3176
all 3736
all 3737
s 1075
+ 3739 1
+ 734 364
s 3741
* 3742 5
s 3743
= 3740 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 1075
= 17 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
imp 3757 89
imp 3738 3758
imp 3759 89
imp 3760 89
imp 1163 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3221 3769
imp 683 3242
all 3771
all 3772
imp 3773 1263
imp 3774 89
imp 3775 89
imp 1163 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
+ 724 512
= 169 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 3242
all 3790
all 3791
s 2326
+ 3793 1
+ 741 127
s 3795
* 3796 5
s 3797
= 3794 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 2326
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 3811 89
imp 3792 3812
imp 3813 89
imp 3814 89
imp 1163 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3784 3823
all 3824
= 2277 3095
imp 3826 89
all 3827
imp 3828 89
+ 3100 512
= 17 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3829 3835
imp 3836 89
imp 3837 89
imp 3092 3838
imp 3839 89
imp 3840 89
imp 1163 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3179 3638
imp 3850 89
imp 3851 89
imp 1163 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 683 3668
all 3861
all 3862
imp 3863 1263
imp 3864 89
imp 3865 89
imp 1163 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
+ 835 512
= 169 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 3668
all 3880
all 3881
+ 717 127
s 3883
* 3884 5
s 3885
= 1523 3886
imp 3887 89
all 3888
imp 3889 89
* 1 3886
+ 3891 1521
= 17 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3890 3897
imp 3898 89
imp 3899 89
imp 3882 3900
imp 3901 89
imp 3902 89
imp 1163 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3874 3911
all 3912
all 3913
imp 3860 3914
* 5 818
s 3916
+ 3917 1
= 3918 1173
imp 3919 89
all 3920
imp 3921 89
+ 1178 3916
= 127 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3922 3928
imp 3929 89
imp 325 3930
imp 683 3931
all 3932
all 3933
imp 3934 1263
imp 3935 89
imp 3936 89
imp 1163 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 1517 3931
all 3946
all 3947
imp 3948 1541
imp 3949 89
imp 3950 89
imp 1163 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3945 3959
all 3960
all 3961
imp 3784 3962
all 3963
spec 1558 512 1822
spec 3964 364 3965
spec 3915 112 3966
mp 3849 3967 1822
spec 3825 5 3968
spec 3770 1 3969
mp 3301 3970 1822
subst 3730 475 127 1822 3971
mp 3555 3701 3972
mp 3529 3973 1822
= 238 238
= 2236 1648
imp 3976 89
spec 3977 1 1822
refl 238
law 3979
mp 3975 3978 3980
intro 3981
subst 3518 238 17 3974 3982
mp 3513 1822 3983
intro 3984
gen 3985
mp 3490 3509 3986
intro 3987
dne 3988
mp 242 1822 3989
intro 3990
gen 3991
mp 131 1822 3992
intro 3993
dne 3994
intro 3995
intro 3996
intro 3997
gen 3998
gen 3999
gen 4000
gen 4001
gen 4002
mp 1615 3488 4003
intro 4004
+ 690 768
= 169 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 1498
all 4011
all 4012
+ 512 561
s 4014
* 4015 5
s 4016
= 1523 4017
imp 4018 89
all 4019
imp 4020 89
* 1 4017
+ 4022 1521
= 17 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 4021 4028
imp 4029 89
imp 4030 89
imp 4013 4031
imp 4032 89
imp 4033 89
imp 1163 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 3423 4042
all 4043
imp 1554 4044
all 4045
imp 1167 1411
all 4047
all 4048
imp 4049 1352
imp 4050 89
imp 4051 89
imp 1163 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
+ 519 0
= 169 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 1411
all 4066
all 4067
s 1638
+ 4069 1
+ 364 0
s 4071
* 4072 5
s 4073
= 4070 4074
imp 4075 89
all 4076
imp 4077 89
* 1 4074
+ 4079 1638
= 17 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4078 4085
imp 4086 89
imp 4087 89
imp 4068 4088
imp 4089 89
imp 4090 89
imp 1163 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4060 4099
all 4100
ind 1554
+ 690 0
= 169 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 1498
all 4108
all 4109
+ 512 0
s 4111
* 4112 5
s 4113
= 665 4114
imp 4115 89
all 4116
imp 4117 89
* 1 4114
+ 4119 112
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4118 4125
imp 4126 89
imp 4127 89
imp 4110 4128
imp 4129 89
imp 4130 89
imp 1163 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
= 1 69
= 70 17
imp 1167 1498
all 4142
all 4143
imp 4144 1352
imp 4145 89
imp 4146 89
imp 1163 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 1364
spec 1366 112 1822
spec 4156 1 4157
mp 4060 4158 1822
subst 2477 1 51 4159 2486
spec 53 5 1822
subst 4141 51 1 4160 4161
refl 59
law 4163
subst 4140 59 5 4162 4164
imp 511 1498
all 4166
all 4167
= 1754 3705
imp 4169 89
all 4170
imp 4171 89
+ 3710 364
= 17 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
imp 4180 89
imp 4168 4181
imp 4182 89
imp 4183 89
imp 1163 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
+ 17 0
+ 112 0
= 1 4194
add0 17
law 4196
refl 4193
law 4198
subst 4195 4193 17 4197 4199
subst 4192 17 4193 4200 1822
subst 4139 5 59 4165 4201
intro 4202
gen 4203
mp 4101 4102 4204
imp 3359 3005
all 4206
all 4207
imp 4208 3378
imp 4209 89
imp 4210 89
imp 1163 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 1563 3089
all 4220
all 4221
imp 4222 3051
imp 4223 89
imp 4224 89
imp 1163 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
= 5 2008
imp 4234 89
imp 4233 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4219 4240
imp 1278 3089
all 4242
all 4243
imp 4244 1380
imp 4245 89
imp 4246 89
imp 1163 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
* 1 519
= 5 4256
imp 4257 89
imp 3221 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4255 4263
all 4264
spec 1451 127 1822
spec 4265 5 4266
spec 4241 1 4267
mp 3423 4268 1822
+ 734 2853
= 169 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 3005
all 4275
all 4276
s 1838
+ 4278 1
+ 519 563
s 4280
* 4281 5
s 4282
= 4279 4283
imp 4284 89
all 4285
imp 4286 89
* 1 4283
+ 4288 1838
= 17 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4287 4294
imp 4295 89
imp 4296 89
imp 4277 4297
imp 4298 89
imp 4299 89
imp 1163 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
+ 741 3093
= 169 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 3089
all 4314
all 4315
s 4006
* 4317 5
s 4318
= 665 4319
imp 4320 89
all 4321
imp 4322 89
* 1 4319
+ 4324 112
= 17 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4323 4330
imp 4331 89
imp 4332 89
imp 4316 4333
imp 4334 89
imp 4335 89
imp 1163 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
* 238 364
* 1648 512
= 4346 1
* 112 2950
* 127 1321
= 4349 2236
subst 1780 5 2950 1822 3458
refl 4348
law 4352
subst 4350 2950 5 4351 4353
* 1 1282
= 1 4349
= 4349 1
* 942 364
* 5 127
* 4359 1
* 5 2236
= 4360 4361
spec 86 1 1822
spec 85 112 4363
spec 4362 364 4364
= 4346 2008
= 2236 3401
spec 66 112 1822
spec 4367 1 4368
refl 4345
law 4370
subst 4366 238 942 4369 4371
= 1 4346
* 1648 1
* 127 59
= 4374 4375
* 2265 1
* 364 59
= 4377 4378
all 4379
spec 86 112 1822
spec 4380 1 4381
spec 4376 364 4382
subst 4373 4345 4348 4383 4371
subst 4357 4345 4358 4372 4384
subst 4357 4358 4355 4365 4385
subst 4356 4348 4355 4386 4353
subst 4347 4358 4355 4365 4372
subst 4347 4355 4348 4387 4388
subst 4347 4348 148 4354 4389
imp 511 3089
all 4391
all 4392
* 2305 734
s 4394
+ 4395 1
= 4396 3705
imp 4397 89
all 4398
imp 4399 89
+ 3710 4394
= 17 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4400 4406
imp 4407 89
imp 4408 89
imp 4393 4409
imp 4410 89
imp 4411 89
imp 1163 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
+ 127 168
+ 364 112
s 4422
= 4423 1
+ 17 127
+ 51 4425
+ 364 283
= 1 4427
= 4427 1
+ 51 17
+ 127 4430
+ 51 112
+ 364 4432
= 4433 1
+ 51 133
+ 51 4422
= 4436 216
spec 2004 17 2005
refl 4435
law 4439
subst 4437 133 4425 4438 4440
+ 364 216
+ 51 2002
= 4442 4443
+ 512 8
+ 5 2750
= 4445 4446
all 4447
spec 34 127 1822
spec 4448 51 4449
spec 4444 17 4450
subst 4434 4435 4426 4441 4451
= 4427 2002
= 283 1
+ 17 51
+ 1 112
= 113 4456
spec 15 17 1822
spec 4457 51 4458
+ 112 51
= 1 4460
= 4460 1
s 4193
s 4194
= 4464 193
refl 4463
law 4466
subst 4465 4193 17 4197 4467
addS 17 0
law 4469
subst 4462 4463 168 4468 4470
refl 4455
law 4472
subst 4461 4455 168 4471 4473
subst 4454 4455 4430 4459 4474
refl 4421
law 4476
subst 4453 168 4430 4475 4477
subst 4429 4431 4426 4452 4478
subst 4428 4421 4426 4479 4477
+ 4425 51
+ 112 364
+ 4482 51
= 4483 1
+ 51 127
+ 17 4485
+ 112 216
+ 51 113
= 4487 4488
+ 127 8
+ 5 128
= 4490 4491
all 4492
spec 34 17 1822
spec 4493 51 4494
spec 4489 127 4495
+ 127 51
+ 17 4497
+ 364 51
+ 112 4499
= 4500 113
spec 2004 51 2005
refl 4498
law 4503
subst 4501 4497 4485 4502 4504
+ 4482 1
+ 112 2002
= 4506 4507
+ 127 5
+ 4509 1
= 4510 4490
all 4511
spec 23 17 1822
spec 4512 127 4513
spec 4508 51 4514
subst 4484 4498 4486 4505 4515
subst 4484 4486 4426 4496 4516
s 4425
= 1 4483
+ 4425 0
s 4520
+ 4482 0
s 4522
= 4523 193
add0 4425
law 4525
refl 4521
law 4527
subst 4524 4520 4425 4526 4528
addS 4425 0
law 4530
subst 4484 4521 4518 4529 4531
refl 4481
law 4533
subst 4519 4481 4518 4532 4534
= 4423 193
refl 968
law 4537
subst 4536 133 4425 4438 4538
subst 4424 4518 4481 4535 4539
subst 4424 4481 4426 4517 4540
subst 4424 4426 4421 4480 4541
+ 734 519
= 169 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 3005
all 4548
all 4549
+ 519 364
s 4551
* 4552 5
s 4553
= 3531 4554
imp 4555 89
all 4556
imp 4557 89
* 1 4554
+ 4559 2282
= 17 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4558 4565
imp 4566 89
imp 4567 89
imp 4550 4568
imp 4569 89
imp 4570 89
imp 1163 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
+ 741 690
= 169 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 3089
all 4585
all 4586
s 1513
* 4588 5
s 4589
= 665 4590
imp 4591 89
all 4592
imp 4593 89
* 1 4590
+ 4595 112
= 17 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4594 4601
imp 4602 89
imp 4603 89
imp 4587 4604
imp 4605 89
imp 4606 89
imp 1163 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
s 4580
= 169 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 3089
all 4621
all 4622
* 112 734
s 4624
+ 4625 1
s 4588
* 4627 5
s 4628
= 4626 4629
imp 4630 89
all 4631
imp 4632 89
* 1 4629
+ 4634 4624
= 17 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4633 4640
imp 4641 89
imp 4642 89
imp 4623 4643
imp 4644 89
imp 4645 89
imp 1163 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4615 4654
imp 1278 3176
all 4656
all 4657
* 112 741
s 4659
+ 4660 1
= 4661 1286
imp 4662 89
all 4663
imp 4664 89
+ 1291 4659
= 17 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4665 4671
imp 4672 89
imp 4673 89
imp 4658 4674
imp 4675 89
imp 4676 89
imp 1163 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 3504 4685
all 4686
spec 1314 364 1822
spec 4687 133 4688
spec 4655 238 4689
= 3740 4590
imp 4691 89
all 4692
imp 4693 89
+ 4595 1075
= 17 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4694 4700
imp 4701 89
imp 4702 89
imp 4587 4703
imp 4704 89
imp 4705 89
imp 1163 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4233 4714
spec 4715 1 1822
mp 3437 4716 1822
mp 4579 4690 4717
subst 4420 968 4421 4542 4718
subst 4344 4345 148 4390 4719
intro 4720
mp 3438 1822 1822
intro 4722
intro 4723
mp 3440 1822 4724
intro 4725
dne 4726
mp 3438 4721 4727
intro 4728
mp 3437 1822 1822
intro 4730
intro 4731
mp 3440 1822 4732
intro 4733
dne 4734
mp 3437 4729 4735
intro 4736
mp 3441 4737 1822
mp 4308 1822 4738
intro 4739
gen 4740
mp 3443 4269 4741
intro 4742
dne 4743
intro 4744
gen 4745
intro 4746
gen 4747
mp 4046 4205 4748
intro 4749
gen 4750
gen 4751
gen 4752
mp 1559 4005 4753
intro 4754
= 562 3364
imp 4756 89
all 4757
imp 4758 89
+ 3369 127
= 17 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4759 4765
imp 4766 89
imp 4767 89
imp 3362 4768
imp 4769 89
imp 4770 89
imp 1163 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 3389 104
imp 4779 4780
all 4781
all 4782
imp 1480 4783
all 4784
= 562 1150
imp 4786 89
all 4787
imp 4788 89
+ 1155 127
= 17 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4789 4795
imp 4796 89
imp 4797 89
imp 3334 4798
imp 4799 89
imp 4800 89
imp 1163 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 3345 104
imp 4809 4810
all 4811
all 4812
ind 1480
imp 4060 1364
spec 1366 17 1822
spec 4815 1 4816
mp 3345 4817 1822
subst 2477 1 51 4818 2486
spec 4815 5 4816
mp 4809 4820 1822
subst 1655 51 1 4819 4821
intro 4822
intro 4823
gen 4824
gen 4825
mp 4813 4814 4826
= 17 3401
imp 4828 89
imp 3400 4829
imp 4830 89
imp 4831 89
all 4832
= 169 3093
imp 4834 89
all 4835
imp 4836 89
imp 4837 1498
all 4838
all 4839
s 768
* 4841 5
s 4842
= 665 4843
imp 4844 89
all 4845
imp 4846 89
* 1 4843
+ 4848 112
= 17 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4847 4854
imp 4855 89
imp 4856 89
imp 4840 4857
imp 4858 89
imp 4859 89
imp 1163 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 3008 3136
imp 4869 89
imp 4870 89
imp 1163 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 3439
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4868 4884
imp 1278 3005
all 4886
all 4887
imp 4888 1380
imp 4889 89
imp 4890 89
imp 1163 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 1395 3089
all 4900
all 4901
imp 4902 1430
imp 4903 89
imp 4904 89
imp 1163 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 4235
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4899 4918
all 4919
spec 1451 112 1822
spec 4920 17 4921
spec 4885 5 4922
mp 4779 4923 1822
= 17 2950
imp 4925 89
imp 4879 4926
imp 4927 89
imp 4928 89
all 4929
= 562 4843
imp 4931 89
all 4932
imp 4933 89
+ 4848 127
= 17 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 4934 4940
imp 4941 89
imp 4942 89
imp 4840 4943
imp 4944 89
imp 4945 89
imp 1163 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
= 169 3180
imp 4955 89
all 4956
imp 4957 89
imp 4958 3005
all 4959
all 4960
s 2853
* 4962 5
s 4963
= 665 4964
imp 4965 89
all 4966
imp 4967 89
* 1 4964
+ 4969 112
= 17 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4968 4975
imp 4976 89
imp 4977 89
imp 4961 4978
imp 4979 89
imp 4980 89
imp 1163 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 3092 3597
imp 4990 89
imp 4991 89
imp 1163 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 4235
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 4989 5005
spec 4265 112 4266
spec 5006 5 5007
mp 4954 5008 1822
* 17 512
= 5010 1
mp 4925 1822 1822
intro 5012
intro 5013
mp 4927 1822 5014
intro 5015
dne 5016
subst 1729 17 2950 5017 2196
= 5010 2008
= 562 3010
imp 5020 89
all 5021
imp 5022 89
+ 3015 127
= 17 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5023 5029
imp 5030 89
imp 5031 89
imp 3008 5032
imp 5033 89
imp 5034 89
imp 1163 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
= 1754 3095
imp 5044 89
all 5045
imp 5046 89
+ 3100 364
= 17 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5047 5053
imp 5054 89
imp 5055 89
imp 3092 5056
imp 5057 89
imp 5058 89
imp 1163 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5000 1655
imp 5067 5068
imp 3860 104
imp 3207 5070
all 5071
spec 5072 5 1822
spec 5069 1 5073
= 112 1168
imp 5075 89
imp 5043 5076
mp 5043 1822 1822
intro 5078
intro 5079
mp 5077 1822 5080
intro 5081
dne 5082
mp 5043 5074 5083
mp 4879 1822 1822
intro 5085
intro 5086
mp 4927 1822 5087
intro 5088
dne 5089
mp 4879 5084 5090
refl 1168
law 5092
subst 5019 5 1 5091 5093
subst 5011 2950 17 5018 5094
mp 5075 1822 1822
intro 5096
intro 5097
mp 5077 1822 5098
intro 5099
dne 5100
subst 2271 1168 17 5095 5101
mp 2245 1822 5102
intro 5103
gen 5104
mp 4930 5009 5105
intro 5106
dne 5107
mp 37 1822 5108
intro 5109
gen 5110
mp 4833 4924 5111
intro 5112
dne 5113
intro 5114
intro 5115
gen 5116
gen 5117
intro 5118
gen 5119
mp 4785 4827 5120
gen 5121
mp 1482 4755 5122
intro 5123
imp 4833 89
= 112 2950
imp 5126 89
imp 4879 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
* 563 17
s 5133
= 7 5134
imp 5135 89
all 5136
imp 5137 89
* 1 5134
+ 5139 5
= 112 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5138 5145
imp 5146 89
imp 5147 89
all 5148
= 364 318
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 307 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
all 5159
spec 335 5 1822
spec 5160 1 5161
spec 333 112 5162
= 127 2008
imp 5164 89
imp 5000 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
spec 5168 1 1822
= 127 1156
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 1154 5176
imp 5177 89
= 512 318
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 307 5183
imp 5184 89
= 512 1490
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 1489 5190
imp 5191 89
imp 5185 5192
imp 1563 5193
all 5194
all 5195
= 169 1568
imp 5197 89
all 5198
imp 5199 89
+ 1573 17
= 127 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5200 5206
imp 5207 89
imp 5208 89
imp 5196 5209
imp 5210 89
imp 5211 89
imp 5178 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
spec 4877 17 1822
* 51 17
s 5219
= 752 5220
imp 5221 89
all 5222
imp 5223 89
* 1 5220
+ 5225 51
= 112 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5224 5231
imp 5232 89
* 1171 127
s 5234
= 1398 5235
imp 5236 89
all 5237
imp 5238 89
* 1 5235
+ 5240 1396
= 364 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5239 5246
imp 5247 89
imp 1233 5248
imp 1395 5249
all 5250
all 5251
imp 5252 5148
imp 5253 89
imp 5254 89
imp 5233 5255
imp 5256 89
spec 5215 5 1822
mp 5233 1822 1822
= 665 3093
imp 5260 89
all 5261
imp 5262 89
= 7 384
imp 5264 89
all 5265
imp 5266 89
* 1 384
+ 5268 5
= 512 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5267 5274
imp 5275 89
s 283
* 5277 364
s 5278
= 1485 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 1483
= 512 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
imp 5276 5292
imp 5263 5293
* 1171 512
s 5295
= 2992 5296
imp 5297 89
all 5298
imp 5299 89
* 1 5296
+ 5301 2990
= 519 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5300 5307
imp 5308 89
imp 528 5309
imp 4958 5310
all 5311
spec 5312 5 1822
spec 5294 1 5313
= 3152 2853
imp 5315 89
all 5316
imp 5317 89
+ 690 1
= 5319 5
imp 5320 89
all 5321
imp 5322 89
imp 5323 2921
imp 2304 5324
= 562 17
imp 5326 89
all 5327
imp 5328 89
imp 108 2708
imp 5329 5330
all 5331
spec 125 6 1822
spec 5332 512 5333
spec 5325 768 5334
mp 1395 5335 1822
spec 102 512 1822
mp 5318 5336 5337
mp 3359 5314 5338
mp 1233 5339 1822
intro 5340
intro 5341
gen 5342
gen 5343
mp 5252 1822 5344
mp 5147 5345 1822
intro 5346
mp 5254 5259 5347
intro 5348
mp 5257 5258 5349
intro 5350
mp 5217 5218 5351
intro 5352
mp 4879 1822 5353
* 871 17
s 5355
= 1323 5356
imp 5357 89
all 5358
imp 5359 89
* 1 5356
+ 5361 1321
= 112 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5360 5367
imp 5368 89
= 562 5356
imp 5370 89
all 5371
imp 5372 89
+ 5361 127
= 112 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5373 5379
imp 5380 89
* 4841 112
s 5382
= 1754 5383
imp 5384 89
all 5385
imp 5386 89
* 1 5383
+ 5388 364
= 127 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5387 5394
imp 5395 89
= 7 5383
imp 5397 89
all 5398
imp 5399 89
+ 5388 5
= 127 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5400 5406
imp 5407 89
imp 5408 2271
imp 5396 5409
* 4962 127
s 5411
= 169 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 17
= 364 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
= 7 5412
imp 5426 89
all 5427
imp 5428 89
+ 5417 5
= 364 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 5437 104
imp 5425 5438
all 5439
= 169 384
imp 5441 89
all 5442
imp 5443 89
+ 5268 17
= 512 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 5276 104
imp 5452 5453
all 5454
all 5455
= 519 462
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 460 5461
imp 5462 89
= 519 617
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 616 5468
imp 5469 89
imp 5470 104
imp 5463 5471
all 5472
all 5473
all 5474
spec 630 17 1822
spec 5475 5 5476
spec 5456 561 5477
spec 5440 112 5478
spec 5410 2950 5479
mp 5381 5480 1822
= 1754 563
imp 5482 89
all 5483
imp 5484 89
= 2277 768
imp 5486 89
all 5487
imp 5488 89
* 768 112
s 5490
= 7 5491
imp 5492 89
all 5493
imp 5494 89
* 1 5491
+ 5496 5
= 127 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
= 1246 5383
imp 5505 89
all 5506
imp 5507 89
+ 5388 1244
= 127 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5508 5514
imp 5515 89
imp 5504 5516
imp 5489 5517
imp 3359 5249
all 5519
spec 5520 127 1822
spec 5518 1 5521
spec 92 561 1822
mp 5485 5522 5523
mp 5147 5524 1822
mp 5369 5481 5525
mp 5126 5354 5526
intro 5527
mp 5129 5171 5528
intro 5529
mp 5170 1822 5530
intro 5531
gen 5532
mp 5149 5163 5533
intro 5534
dne 5535
intro 5536
mp 1379 1822 1822
intro 5538
intro 5539
mp 1381 1822 5540
intro 5541
dne 5542
mp 1379 5537 5543
intro 5544
mp 1281 1822 1822
intro 5546
intro 5547
mp 1381 1822 5548
intro 5549
dne 5550
mp 1281 5545 5551
intro 5552
mp 1382 1822 1822
intro 5554
intro 5555
mp 1384 1822 5556
intro 5557
dne 5558
mp 1382 5553 5559
intro 5560
mp 1163 1822 1822
intro 5562
intro 5563
mp 1384 1822 5564
intro 5565
dne 5566
mp 1163 5561 5567
intro 5568
mp 1385 5569 1822
mp 5132 1822 5570
intro 5571
gen 5572
mp 1387 1822 5573
intro 5574
dne 5575
mp 5125 1822 5576
intro 5577
gen 5578
mp 1390 1822 5579
intro 5580
dne 5581
intro 5582
gen 5583
gen 5584
gen 5585
mp 1452 5124 5586
intro 5587
= 5 51
= 17 51
= 562 5220
imp 5591 89
all 5592
imp 5593 89
+ 5225 127
= 112 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5594 5600
imp 5601 89
= 7 5220
imp 5603 89
all 5604
imp 5605 89
+ 5225 5
= 112 5607
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 5606 5612
imp 5613 89
imp 5614 2585
imp 5602 5615
* 51 112
s 5617
= 169 5618
imp 5619 89
all 5620
imp 5621 89
* 1 5618
+ 5623 17
= 127 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5622 5629
imp 5630 89
= 7 5618
imp 5632 89
all 5633
imp 5634 89
+ 5623 5
= 127 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5635 5641
imp 5642 89
imp 5643 104
imp 5631 5644
all 5645
= 512 462
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 460 5651
imp 5652 89
= 512 617
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 616 5658
imp 5659 89
imp 5660 104
imp 5653 5661
all 5662
all 5663
all 5664
spec 630 5 1822
spec 5665 1 5666
spec 628 0 5667
spec 5646 17 5668
spec 5616 51 5669
mp 1351 5670 1822
mp 1163 5671 1822
intro 5672
mp 1351 1822 1822
intro 5674
intro 5675
mp 1353 1822 5676
intro 5677
dne 5678
mp 1351 5673 5679
intro 5680
mp 1339 1822 1822
intro 5682
intro 5683
mp 1353 1822 5684
intro 5685
dne 5686
mp 1339 5681 5687
intro 5688
mp 1354 1822 1822
intro 5690
intro 5691
mp 1356 1822 5692
intro 5693
dne 5694
mp 1354 5689 5695
intro 5696
mp 1356 1822 5564
intro 5698
dne 5699
mp 1163 5697 5700
intro 5701
mp 1357 5702 1822
mp 5590 1822 5703
intro 5704
gen 5705
mp 1359 1822 5706
intro 5707
dne 5708
mp 5589 1822 5709
intro 5710
gen 5711
mp 1362 1822 5712
intro 5713
dne 5714
intro 5715
gen 5716
gen 5717
mp 1367 5588 5718
intro 5719
imp 1391 89
all 5721
imp 5722 89
imp 1318 5723
all 5724
imp 1363 89
all 5726
imp 5727 89
ind 1318
spec 5726 51 1822
spec 1202 1 1822
mp 1202 5730 5731
intro 5732
mp 5728 5729 5733
imp 3389 89
all 5735
imp 5736 89
* 1 17
spec 5735 5738 1822
* 112 512
s 5740
+ 5741 1
= 5742 3364
imp 5743 89
all 5744
imp 5745 89
+ 3369 5740
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 5754 89
imp 3362 5755
imp 5756 89
imp 5757 89
imp 1163 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 1441 5766
* 112 519
s 5768
+ 5769 1
= 5770 1286
imp 5771 89
all 5772
imp 5773 89
+ 1291 5768
= 17 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5774 5780
imp 5781 89
imp 5782 89
imp 3412 5783
imp 5784 89
imp 5785 89
imp 1163 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 1512 5794
all 5795
spec 1314 17 1822
spec 5796 5 5797
spec 5767 1 5798
mp 1274 5799 1822
mp 1311 5739 5800
intro 5801
mp 5737 1822 5802
intro 5803
gen 5804
mp 1317 1822 5805
intro 5806
dne 5807
intro 5808
gen 5809
mp 5725 5734 5810
gen 5811
mp 1320 5720 5812
intro 5813
* 127 512
s 5815
+ 5816 1
= 5817 3364
imp 5818 89
all 5819
imp 5820 89
+ 3369 5815
= 17 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 5821 5827
imp 5828 89
imp 5829 89
imp 3362 5830
imp 5831 89
imp 5832 89
imp 1163 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
* 364 519
s 5842
+ 5843 1
= 5844 4843
imp 5845 89
all 5846
imp 5847 89
+ 4848 5842
= 17 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5856 89
imp 4840 5857
imp 5858 89
imp 5859 89
imp 1163 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
= 7 381
imp 5869 89
all 5870
imp 5871 89
* 1 381
+ 5873 5
= 512 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5872 5879
imp 5880 89
imp 5881 325
imp 4837 5882
all 5883
all 5884
imp 5885 89
imp 5856 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 528 325
imp 4958 5894
all 5895
all 5896
imp 5897 89
imp 4977 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
* 17 127
= 734 692
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 689 5912
imp 5913 89
imp 5914 325
imp 683 5915
all 5916
all 5917
imp 5918 89
imp 679 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
all 5927
all 5928
spec 715 5 1822
spec 5929 1 5930
spec 713 283 5931
spec 5906 5907 5932
* 512 690
s 5934
+ 5935 1
= 5936 4964
imp 5937 89
all 5938
imp 5939 89
+ 4969 5934
= 17 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5940 5946
imp 5947 89
imp 5948 89
imp 4961 5949
imp 5950 89
imp 5951 89
imp 1163 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
s 741
= 169 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 3089
all 5966
all 5967
* 519 734
s 5969
+ 5970 1
s 3093
* 5972 5
s 5973
= 5971 5974
imp 5975 89
all 5976
imp 5977 89
* 1 5974
+ 5979 5969
= 17 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5978 5985
imp 5986 89
imp 5987 89
imp 5968 5988
imp 5989 89
imp 5990 89
imp 1163 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
= 112 1156
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 1154 6004
imp 6005 89
= 364 2997
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 2996 6011
imp 6012 89
imp 5156 6013
imp 4958 6014
all 6015
all 6016
= 112 5941
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 5940 6022
imp 6023 89
imp 6024 89
imp 6017 6025
imp 6026 89
imp 6027 89
imp 6006 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
spec 5997 5 1822
spec 6031 1 1822
= 752 5618
imp 6036 89
all 6037
imp 6038 89
+ 5623 51
= 127 6040
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6039 6045
imp 6046 89
= 216 768
imp 6048 89
all 6049
imp 6050 89
= 216 2853
imp 6052 89
all 6053
imp 6054 89
* 51 127
s 6056
= 7 6057
imp 6058 89
all 6059
imp 6060 89
* 1 6057
+ 6062 5
= 364 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6061 6068
imp 6069 89
imp 6070 5614
imp 6055 6071
spec 5884 0 1822
spec 6072 51 6073
spec 220 364 1822
mp 6051 6074 6075
mp 6047 6076 1822
mp 1163 1822 6077
= 5 519
imp 6079 89
* 1171 364
s 6081
= 1485 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 1483
= 512 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
+ 1171 1
= 6096 3093
imp 6097 89
all 6098
imp 6099 89
+ 5277 1
= 6101 3180
imp 6102 89
all 6103
imp 6104 89
* 5277 512
s 6106
= 7 6107
imp 6108 89
all 6109
imp 6110 89
* 1 6107
+ 6112 5
= 519 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
* 5277 127
s 6121
= 7 6122
imp 6123 89
all 6124
imp 6125 89
* 1 6122
+ 6127 5
= 364 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
imp 6120 6135
imp 6105 6136
* 1 690
imp 699 5881
imp 5965 6139
all 6140
spec 6141 6 1822
spec 6137 6138 6142
= 6101 6
imp 6144 89
all 6145
imp 6146 89
imp 2921 6147
spec 175 6 1822
spec 6148 519 6149
mp 1563 6150 1822
mp 6100 6143 6151
* 283 512
s 6153
= 7 6154
imp 6155 89
all 6156
imp 6157 89
* 1 6154
+ 6159 5
= 519 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6158 6165
imp 6166 89
= 2992 6107
imp 6168 89
all 6169
imp 6170 89
+ 6112 2990
= 519 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6171 6177
imp 6178 89
imp 6167 6179
imp 2325 6180
* 1171 519
s 6182
= 3076 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 3074
= 690 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
imp 699 6196
imp 3073 6197
all 6198
spec 6199 5 1822
spec 6181 1 6200
mp 1563 6201 1822
all 6141
s 717
= 169 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 1219
all 6209
all 6210
= 665 3180
imp 6212 89
all 6213
imp 6214 89
imp 624 6167
imp 6215 6216
imp 6211 6217
s 724
= 169 6219
imp 6220 89
all 6221
imp 6222 89
* 168 734
s 6224
= 7 6225
imp 6226 89
all 6227
imp 6228 89
* 1 6225
+ 6230 5
= 741 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6229 6236
imp 6237 89
imp 6238 699
imp 6223 6239
all 6240
all 6241
imp 5881 699
imp 5965 6243
imp 6242 6244
all 6245
* 168 741
s 6247
= 7 6248
imp 6249 89
all 6250
imp 6251 89
* 1 6248
+ 6253 5
= 717 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6252 6259
imp 6260 89
imp 6261 1218
imp 511 6262
all 6263
all 6264
imp 528 1218
imp 1226 6266
imp 6265 6267
all 6268
all 6269
* 168 717
s 6271
= 7 6272
imp 6273 89
all 6274
imp 6275 89
* 1 6272
+ 6277 5
= 724 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6276 6283
imp 6284 89
= 741 521
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 518 6290
imp 6291 89
imp 6285 6292
imp 511 6293
all 6294
all 6295
= 690 643
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 641 6301
imp 6302 89
imp 6303 6238
imp 1226 6304
imp 6296 6305
all 6306
all 6307
all 6308
* 168 724
s 6310
= 7 6311
imp 6312 89
all 6313
imp 6314 89
* 1 6311
+ 6316 5
= 835 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6315 6322
imp 6323 89
imp 6324 528
imp 511 6325
all 6326
all 6327
imp 1233 6261
imp 1226 6329
imp 6328 6330
all 6331
all 6332
all 6333
all 6334
= 842 1211
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 1209 6340
imp 6341 89
imp 6342 528
imp 511 6343
all 6344
all 6345
= 724 521
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
imp 518 6351
imp 6352 89
imp 1233 6353
imp 1226 6354
imp 6346 6355
all 6356
all 6357
all 6358
all 6359
all 6360
spec 1242 364 1822
spec 6361 127 6362
spec 6335 112 6363
spec 6309 17 6364
spec 6270 2853 6365
spec 6246 5 6366
spec 6218 1 6367
mp 6203 6368 1822
mp 4837 6369 1822
mp 325 6370 1822
mp 5881 6202 6371
mp 6095 6152 6372
intro 6373
= 25 690
imp 6375 89
all 6376
imp 6377 89
imp 1656 2921
imp 121 6379
spec 210 5 1822
spec 6380 519 6381
= 665 6
imp 6383 89
all 6384
imp 6385 89
imp 6386 121
spec 252 5 1822
spec 6387 519 6388
mp 4837 6389 1822
mp 6378 6382 6390
mp 6080 6391 1822
mp 1563 6374 6392
mp 1497 1822 6393
intro 6394
s 6
* 6396 127
s 6397
= 909 6398
imp 6399 89
all 6400
imp 6401 89
* 1 6398
+ 6403 907
= 364 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6402 6409
imp 6410 89
subst 1780 5 519 1822 3458
s 3180
* 6413 127
s 6414
= 2992 6415
imp 6416 89
all 6417
imp 6418 89
* 1 6415
+ 6420 2990
= 364 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 6419 6426
imp 6427 89
* 3093 112
s 6429
= 7 6430
imp 6431 89
all 6432
imp 6433 89
* 1 6430
+ 6435 5
= 127 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6434 6441
imp 6442 89
= 2854 6430
imp 6444 89
all 6445
imp 6446 89
+ 6435 519
= 127 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
+ 3093 1
* 3180 127
s 6457
= 6456 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 690
= 364 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
= 7 6458
imp 6472 89
all 6473
imp 6474 89
+ 6463 5
= 364 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6475 6481
imp 6482 89
imp 6483 2886
imp 6471 6484
* 5961 364
s 6486
= 169 6487
imp 6488 89
all 6489
imp 6490 89
* 1 6487
+ 6492 17
= 512 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6491 6498
imp 6499 89
= 7 6487
imp 6501 89
all 6502
imp 6503 89
+ 6492 5
= 512 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6504 6510
imp 6511 89
imp 6512 104
imp 6500 6513
all 6514
= 169 6154
imp 6516 89
all 6517
imp 6518 89
+ 6159 17
= 519 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6519 6525
imp 6526 89
imp 6167 104
imp 6527 6528
all 6529
all 6530
= 690 462
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 460 6536
imp 6537 89
= 690 617
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 616 6543
imp 6544 89
imp 6545 104
imp 6538 6546
all 6547
all 6548
all 6549
spec 630 112 1822
spec 6550 17 6551
spec 6531 519 6552
spec 6515 512 6553
spec 6485 1 6554
* 3093 364
s 6556
= 2854 6557
imp 6558 89
all 6559
imp 6560 89
* 1 6557
+ 6562 519
= 512 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6561 6568
imp 6569 89
= 6456 3093
imp 6571 89
all 6572
imp 6573 89
+ 3180 1
= 6575 3180
imp 6576 89
all 6577
imp 6578 89
* 3180 512
s 6580
= 7 6581
imp 6582 89
all 6583
imp 6584 89
* 1 6581
+ 6586 5
= 519 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6585 6592
imp 6593 89
imp 6594 6483
imp 6579 6595
spec 6141 519 1822
spec 6596 512 6597
spec 92 2853 1822
mp 6574 6598 6599
mp 6570 6600 1822
mp 6455 6555 6601
= 169 425
imp 6603 89
all 6604
imp 6605 89
* 1 425
+ 6607 17
= 364 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6606 6613
imp 6614 89
subst 6615 5 519 1822 1822
mp 6443 6602 6616
subst 6428 512 1 6617 1822
subst 6411 519 5 6412 6618
mp 1497 1822 6619
intro 6620
mp 6080 6395 6621
intro 6622
dne 6623
intro 6624
intro 6625
gen 6626
gen 6627
mp 4840 1822 6628
mp 5856 6629 1822
intro 6630
mp 5859 6078 6631
intro 6632
mp 5862 6035 6633
intro 6634
mp 6033 6034 6635
intro 6636
intro 6637
mp 5885 1822 1822
intro 6639
intro 6640
mp 5887 1822 6641
intro 6642
dne 6643
mp 5885 6638 6644
intro 6645
mp 5856 1822 1822
intro 6647
intro 6648
mp 5887 1822 6649
intro 6650
dne 6651
mp 5856 6646 6652
intro 6653
mp 5888 6654 1822
mp 5999 1822 6655
intro 6656
gen 6657
mp 5890 1822 6658
intro 6659
dne 6660
mp 5960 1822 6661
intro 6662
gen 6663
mp 5893 5933 6664
intro 6665
dne 6666
intro 6667
mp 679 1822 1822
intro 6669
intro 6670
mp 1264 1822 6671
intro 6672
dne 6673
mp 679 6668 6674
intro 6675
mp 1262 1822 1822
intro 6677
intro 6678
mp 1264 1822 6679
intro 6680
dne 6681
mp 1262 6676 6682
intro 6683
mp 1265 1822 1822
intro 6685
intro 6686
mp 1267 1822 6687
intro 6688
dne 6689
mp 1265 6684 6690
intro 6691
mp 1267 1822 5564
intro 6693
dne 6694
mp 1163 6692 6695
intro 6696
mp 1268 6697 1822
mp 5868 1822 6698
intro 6699
gen 6700
mp 1270 1822 6701
intro 6702
dne 6703
mp 5841 1822 6704
intro 6705
gen 6706
mp 1273 1822 6707
intro 6708
dne 6709
intro 6710
gen 6711
gen 6712
gen 6713
mp 1315 5814 6714
intro 6715
* 283 519
s 6717
= 7 6718
imp 6719 89
all 6720
imp 6721 89
* 1 6718
+ 6723 5
= 690 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6722 6729
imp 6730 89
imp 6731 89
all 6732
imp 1218 89
all 6734
imp 6735 89
= 741 318
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 307 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
all 6746
spec 335 512 1822
spec 6747 364 6748
spec 6736 5 6749
= 169 6718
imp 6751 89
all 6752
imp 6753 89
+ 6723 17
= 690 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
* 561 690
s 6763
= 7 6764
imp 6765 89
all 6766
imp 6767 89
* 1 6764
+ 6769 5
= 734 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 6768 6775
imp 6776 89
* 561 512
s 6778
= 169 6779
imp 6780 89
all 6781
imp 6782 89
* 1 6779
+ 6784 17
= 519 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6783 6790
imp 6791 89
= 7 6779
imp 6793 89
all 6794
imp 6795 89
+ 6784 5
= 519 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6796 6802
imp 6803 89
imp 6804 104
imp 6792 6805
* 563 519
s 6807
= 169 6808
imp 6809 89
all 6810
imp 6811 89
* 1 6808
+ 6813 17
= 690 6814
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 6812 6819
imp 6820 89
= 7 6808
imp 6822 89
all 6823
imp 6824 89
+ 6813 5
= 690 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6825 6831
imp 6832 89
imp 6833 104
imp 6821 6834
all 6835
= 169 1057
imp 6837 89
all 6838
imp 6839 89
+ 1062 17
= 734 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6840 6846
imp 6847 89
imp 1070 104
imp 6848 6849
all 6850
all 6851
= 741 462
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 460 6857
imp 6858 89
= 741 617
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 616 6864
imp 6865 89
imp 6866 104
imp 6859 6867
all 6868
all 6869
all 6870
spec 630 364 1822
spec 6871 127 6872
spec 6852 17 6873
spec 6836 1 6874
spec 6806 5 6875
imp 6777 6804
imp 2253 6877
imp 683 6239
all 6879
spec 6880 17 1822
spec 6878 1 6881
mp 2229 6882 1822
mp 6731 6883 1822
mp 5276 6876 6884
mp 5452 6885 1822
subst 6777 1 5 6886 1822
mp 6762 1822 6887
intro 6888
gen 6889
mp 6733 6750 6890
intro 6891
dne 6892
intro 6893
intro 6894
intro 6895
gen 6896
gen 6897
gen 6898
gen 6899
gen 6900
gen 6901
gen 6902
mp 1243 6716 6903
intro 6904
= 51 1156
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 1154 6910
imp 6911 89
= 51 318
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 307 6917
imp 6918 89
s 4359
+ 6920 1
= 6921 1173
imp 6922 89
all 6923
imp 6924 89
+ 1178 4359
= 51 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6925 6931
imp 6932 89
imp 6919 6933
imp 1167 6934
all 6935
all 6936
imp 6912 89
imp 6937 6938
imp 6939 89
imp 6940 89
imp 6912 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
spec 1200 51 1822
* 51 51
s 6948
= 752 6949
imp 6950 89
all 6951
imp 6952 89
* 1 6949
+ 6954 51
= 51 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6953 6960
imp 6961 89
* 168 51
s 6963
= 7 6964
imp 6965 89
all 6966
imp 6967 89
* 1 6964
+ 6969 5
= 51 6970
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 6968 6975
imp 6976 89
* 5 112
s 6978
+ 6979 1
* 1171 51
s 6981
= 6980 6982
imp 6983 89
all 6984
imp 6985 89
* 1 6982
+ 6987 6978
= 51 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6986 6993
imp 6994 89
imp 6977 6995
imp 1167 6996
all 6997
all 6998
imp 6962 89
imp 6999 7000
imp 7001 89
imp 7002 89
imp 6962 7003
imp 7004 89
spec 6944 51 1822
+ 751 0
= 7007 6949
spec 6951 0 1822
= 7007 1
+ 51 51
= 1 6949
= 6949 1
= 1 7011
= 7011 1
+ 51 0
s 7016
= 7017 193
add0 51
law 7019
refl 7017
law 7021
subst 7018 7016 51 7020 7022
addS 51 0
law 7024
subst 7015 7017 751 7023 7025
refl 7011
law 7027
subst 7014 7011 751 7026 7028
= 6949 193
spec 56 51 1822
refl 6949
law 7032
subst 7030 6948 51 7031 7033
subst 7013 751 7011 7029 7034
subst 7012 6949 7011 7035 7033
+ 7011 0
add0 7011
law 7038
+ 1 0
= 7007 7040
refl 7007
law 7042
subst 7041 751 7011 7029 7043
subst 7010 7037 7011 7039 7044
subst 7010 7011 6949 7036 7045
mp 7008 7009 7046
intro 7047
mp 6953 1822 7048
* 0 6949
+ 7050 51
= 51 7051
spec 6957 0 1822
= 1 7051
= 7051 1
+ 0 51
spec 3 51 1822
+ 1 51
= 7051 7058
= 7050 1
* 0 7011
spec 49 7011 1822
= 7050 48
refl 7050
law 7064
subst 7063 6949 7011 7035 7065
subst 7060 7061 0 7062 7066
refl 7051
law 7068
subst 7059 7050 0 7067 7069
subst 7055 7056 51 7057 7070
subst 7054 7051 51 7071 7069
mp 7052 7053 7072
intro 7073
mp 6959 7049 7074
intro 7075
mp 6962 1822 7076
= 169 17
imp 7078 89
all 7079
imp 7080 89
spec 181 5 1822
= 2 17
imp 7083 89
all 7084
imp 7085 89
= 665 0
imp 7087 89
all 7088
imp 7089 89
imp 97 2921
imp 7090 7091
spec 5332 0 5333
spec 7092 5 7093
mp 1167 7094 1822
spec 97 5 1822
mp 7086 7095 7096
mp 7081 7082 7097
intro 7098
dne 7099
intro 7100
intro 7101
gen 7102
gen 7103
mp 6999 1822 7104
mp 6962 7105 7076
intro 7106
mp 7002 7077 7107
intro 7108
mp 7005 7006 7109
intro 7110
mp 6946 6947 7111
intro 7112
gen 7113
mp 1203 6905 7114
intro 7115
= 1687 17
imp 7117 89
all 7118
imp 7119 89
= 113 148
imp 7121 89
all 7122
imp 7123 89
= 128 146
imp 7125 89
all 7126
imp 7127 89
= 147 5
imp 7129 89
all 7130
imp 7131 89
imp 7132 635
imp 7128 7133
= 2002 17
imp 7135 89
all 7136
imp 7137 89
= 2002 5
imp 7139 89
all 7140
imp 7141 89
imp 108 7142
imp 7138 7143
all 7144
spec 125 17 1822
spec 7145 70 7146
spec 7134 5 7147
= 128 1648
imp 7149 89
all 7150
imp 7151 89
imp 229 7152
spec 259 17 1822
spec 7153 1 7154
spec 2414 1 2415
mp 97 7156 2184
subst 191 0 1 1822 2420
mp 191 1822 7158
intro 7159
mp 2165 7157 7160
mp 229 7155 7161
mp 7124 7148 7162
= 148 1
imp 7164 7132
spec 110 70 1822
spec 7165 5 7166
mp 1141 7167 1822
mp 7120 7163 7168
intro 7169
* 17 0
mul0 17
law 7172
= 148 238
refl 70
law 7175
subst 7174 1 0 1822 7176
subst 7164 7171 0 7173 7177
= 1 148
subst 7179 70 5 1822 7176
subst 1655 70 0 7178 7180
mp 1668 1822 7181
intro 7182
mp 192 7170 7183
mp 117 1822 7184
intro 7185
gen 7186
mp 1143 1822 7187
intro 7188
dne 7189
intro 7190
intro 7191
gen 7192
gen 7193
mp 1148 7116 7194
intro 7195
= 8 364
imp 7197 89
all 7198
imp 7199 89
imp 1070 186
imp 1055 7201
all 7202
all 7203
imp 7200 7204
all 7205
* 563 690
s 7207
= 665 7208
imp 7209 89
all 7210
imp 7211 89
* 1 7208
+ 7213 112
= 734 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7212 7219
imp 7220 89
* 563 512
s 7222
= 7 7223
imp 7224 89
all 7225
imp 7226 89
* 1 7223
+ 7228 5
= 519 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7227 7234
imp 7235 89
imp 7236 2921
imp 7221 7237
imp 813 186
imp 798 7239
all 7240
= 128 127
imp 7242 89
all 7243
imp 7244 89
spec 7205 112 1822
spec 92 112 1822
mp 7245 7246 7247
spec 7241 5 7248
spec 7238 1 7249
mp 1021 7250 1822
mp 1036 7251 1822
intro 7252
* 5277 741
s 7254
= 169 7255
imp 7256 89
all 7257
imp 7258 89
* 1 7255
+ 7260 17
= 717 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
* 5277 690
s 7269
= 7 7270
imp 7271 89
all 7272
imp 7273 89
* 1 7270
+ 7275 5
= 734 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7274 7281
imp 7282 89
imp 7283 186
imp 7268 7284
all 7285
all 7286
imp 1647 7287
imp 7205 7288
all 7289
= 169 736
imp 7291 89
all 7292
imp 7293 89
+ 742 17
= 741 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7294 7300
imp 7301 89
= 7 754
imp 7303 89
all 7304
imp 7305 89
+ 759 5
= 690 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 7306 7312
imp 7313 89
imp 7314 186
imp 7302 7315
all 7316
all 7317
imp 2412 7318
ind 7205
* 51 690
s 7321
= 752 7322
imp 7323 89
all 7324
imp 7325 89
* 1 7322
+ 7327 51
= 734 7328
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 7326 7333
imp 7334 89
= 7 7322
imp 7336 89
all 7337
imp 7338 89
+ 7327 5
= 734 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7339 7345
imp 7346 89
= 51 1
imp 7347 7348
imp 7335 7349
= 7 736
imp 7351 89
all 7352
imp 7353 89
+ 742 5
= 741 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7354 7360
imp 7361 89
imp 7362 104
imp 7302 7363
all 7364
= 7 1042
imp 7366 89
all 7367
imp 7368 89
+ 1047 5
= 717 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7369 7375
imp 7376 89
imp 7377 104
imp 1055 7378
all 7379
all 7380
= 724 462
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 460 7386
imp 7387 89
= 724 617
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 616 7393
imp 7394 89
imp 7395 104
imp 7388 7396
all 7397
all 7398
all 7399
spec 630 519 1822
spec 7400 512 7401
spec 7381 0 7402
spec 7365 51 7403
spec 7350 1 7404
mp 767 7405 1822
mp 7314 7406 1822
= 7 51
imp 7408 89
all 7409
imp 7410 89
* 51 741
s 7412
= 216 7413
imp 7414 89
all 7415
imp 7416 89
* 1 7413
+ 7418 0
= 717 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 7417 7424
imp 7425 89
= 7 7413
imp 7427 89
all 7428
imp 7429 89
+ 7418 5
= 717 7431
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
imp 7430 7436
imp 7437 89
imp 7438 2164
imp 7426 7439
= 169 719
imp 7441 89
all 7442
imp 7443 89
+ 725 17
= 724 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7444 7450
imp 7451 89
= 7 719
imp 7453 89
all 7454
imp 7455 89
+ 725 5
= 724 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7456 7462
imp 7463 89
imp 7464 104
imp 7452 7465
all 7466
* 283 724
s 7468
= 169 7469
imp 7470 89
all 7471
imp 7472 89
* 1 7469
+ 7474 17
= 835 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7473 7480
imp 7481 89
= 7 7469
imp 7483 89
all 7484
imp 7485 89
+ 7474 5
= 835 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 7486 7492
imp 7493 89
imp 7494 104
imp 7482 7495
all 7496
all 7497
= 842 462
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 460 7503
imp 7504 89
= 842 617
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 616 7510
imp 7511 89
imp 7512 104
imp 7505 7513
all 7514
all 7515
all 7516
spec 630 734 1822
spec 7517 690 7518
spec 7498 0 7519
spec 7467 0 7520
spec 7440 5 7521
mp 750 7522 1822
mp 7302 7523 1822
spec 220 0 1822
subst 7411 0 5 7524 7525
subst 2921 51 1 7407 7526
intro 7527
intro 7528
gen 7529
gen 7530
intro 7531
mp 7319 7320 7532
imp 866 89
all 7534
imp 6324 89
all 7536
imp 7537 89
= 842 318
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 307 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
all 7548
spec 335 741 1822
spec 7549 734 7550
spec 7538 17 7551
= 665 17
imp 7553 89
all 7554
imp 7555 89
* 563 741
s 7557
= 7 7558
imp 7559 89
all 7560
imp 7561 89
* 1 7558
+ 7563 5
= 717 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7562 7569
imp 7570 89
imp 7571 89
all 7572
imp 6285 89
all 7574
imp 7575 89
= 835 318
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 307 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
all 7586
spec 335 734 1822
spec 7587 690 7588
spec 7576 112 7589
* 734 112
+ 5 7591
s 7592
+ 7593 1
* 4841 835
s 7595
= 7594 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 7592
= 842 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
* 17 734
s 7610
+ 7611 1
* 4841 717
s 7613
= 7612 7614
imp 7615 89
all 7616
imp 7617 89
* 1 7614
+ 7619 7610
= 724 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 7618 7625
imp 7626 89
imp 7627 89
imp 7609 7628
imp 7629 89
imp 7630 89
imp 1898 7631
imp 7632 89
imp 7633 89
all 7634
* 563 724
s 7636
= 169 7637
imp 7638 89
all 7639
imp 7640 89
* 1 7637
+ 7642 17
= 835 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7641 7648
imp 7649 89
= 1754 734
imp 7651 89
all 7652
imp 7653 89
= 2277 741
imp 7655 89
all 7656
imp 7657 89
* 768 835
s 7659
= 665 7660
imp 7661 89
all 7662
imp 7663 89
* 1 7660
+ 7665 112
= 842 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7664 7671
imp 7672 89
= 7 770
imp 7674 89
all 7675
imp 7676 89
+ 775 5
= 724 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7677 7683
imp 7684 89
= 7 741
imp 7686 89
all 7687
imp 7688 89
* 4962 842
s 7690
= 870 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 868
= 818 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
* 4962 724
s 7705
= 909 7706
imp 7707 89
all 7708
imp 7709 89
* 1 7706
+ 7711 907
= 835 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7710 7717
imp 7718 89
imp 7719 89
imp 7704 7720
imp 7721 89
imp 7722 89
imp 7689 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7685 7728
imp 7673 7729
imp 7658 7730
= 2854 717
imp 7732 89
all 7733
imp 7734 89
* 2853 842
s 7736
= 169 7737
imp 7738 89
all 7739
imp 7740 89
* 1 7737
+ 7742 17
= 818 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7741 7748
imp 7749 89
* 2853 724
s 7751
= 7 7752
imp 7753 89
all 7754
imp 7755 89
* 1 7752
+ 7757 5
= 835 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7756 7763
imp 7764 89
= 7 717
imp 7766 89
all 7767
imp 7768 89
* 717 112
+ 5 7770
s 7771
+ 7772 1
* 5972 818
s 7774
= 7773 7775
imp 7776 89
all 7777
imp 7778 89
* 1 7775
+ 7780 7771
= 825 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7779 7786
imp 7787 89
* 17 717
s 7789
+ 7790 1
* 5972 835
s 7792
= 7791 7793
imp 7794 89
all 7795
imp 7796 89
* 1 7793
+ 7798 7789
= 842 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7797 7804
imp 7805 89
imp 7806 89
imp 7788 7807
imp 7808 89
imp 7809 89
imp 7769 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7765 7815
imp 7750 7816
imp 7735 7817
all 7818
= 665 724
imp 7820 89
all 7821
imp 7822 89
* 283 818
s 7824
= 169 7825
imp 7826 89
all 7827
imp 7828 89
* 1 7825
+ 7830 17
= 825 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
* 283 835
s 7839
= 7 7840
imp 7841 89
all 7842
imp 7843 89
* 1 7840
+ 7845 5
= 842 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7844 7851
imp 7852 89
= 7 724
imp 7854 89
all 7855
imp 7856 89
* 724 112
+ 5 7858
s 7859
+ 7860 1
* 1079 825
s 7862
= 7861 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 7859
= 878 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
* 17 724
s 7877
+ 7878 1
* 1079 842
s 7880
= 7879 7881
imp 7882 89
all 7883
imp 7884 89
* 1 7881
+ 7886 7877
= 818 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7885 7892
imp 7893 89
imp 7894 89
imp 7876 7895
imp 7896 89
imp 7897 89
imp 7857 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7853 7903
imp 7838 7904
imp 7823 7905
all 7906
all 7907
spec 7908 127 1822
spec 7819 5 7909
spec 7731 1 7910
mp 7654 7911 1822
mp 7650 7912 1822
mp 7571 7913 1822
= 1754 127
imp 7915 89
all 7916
imp 7917 89
= 2277 5
imp 7919 89
all 7920
imp 7921 89
= 562 7614
imp 7923 89
all 7924
imp 7925 89
+ 7619 127
= 724 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7926 7932
imp 7933 89
= 4661 7706
imp 7935 89
all 7936
imp 7937 89
+ 7711 4659
= 835 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7938 7944
imp 7945 89
= 7 7706
imp 7947 89
all 7948
imp 7949 89
+ 7711 5
= 835 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7950 7956
imp 7957 89
= 7610 1
imp 7958 7959
imp 7946 7960
= 169 7793
imp 7962 89
all 7963
imp 7964 89
+ 7798 17
= 842 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7965 7971
imp 7972 89
= 7 7793
imp 7974 89
all 7975
imp 7976 89
+ 7798 5
= 842 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7977 7983
imp 7984 89
imp 7985 104
imp 7973 7986
all 7987
* 283 842
s 7989
= 169 7990
imp 7991 89
all 7992
imp 7993 89
* 1 7990
+ 7995 17
= 818 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7994 8001
imp 8002 89
= 7 7990
imp 8004 89
all 8005
imp 8006 89
+ 7995 5
= 818 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8007 8013
imp 8014 89
imp 8015 104
imp 8003 8016
all 8017
all 8018
= 825 462
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 460 8024
imp 8025 89
= 825 617
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 616 8031
imp 8032 89
imp 8033 104
imp 8026 8034
all 8035
all 8036
all 8037
spec 630 717 1822
spec 8038 741 8039
spec 8019 563 8040
spec 7988 1396 8041
spec 7961 112 8042
mp 7627 8043 1822
mp 7934 8044 1822
= 7 4659
imp 8046 89
all 8047
imp 8048 89
+ 1 1899
= 1754 7596
imp 8051 89
all 8052
imp 8053 89
+ 7601 364
= 842 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8054 8060
imp 8061 89
+ 17 867
s 8063
+ 8064 1
= 8065 7691
imp 8066 89
all 8067
imp 8068 89
+ 7696 8063
= 818 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8069 8075
imp 8076 89
= 7 7691
imp 8078 89
all 8079
imp 8080 89
+ 7696 5
= 818 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 8081 8087
imp 8088 89
= 7592 1
imp 8089 8090
imp 8077 8091
= 169 7775
imp 8093 89
all 8094
imp 8095 89
+ 7780 17
= 825 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 8096 8102
imp 8103 89
= 7 7775
imp 8105 89
all 8106
imp 8107 89
+ 7780 5
= 825 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8108 8114
imp 8115 89
imp 8116 104
imp 8104 8117
all 8118
* 283 825
s 8120
= 169 8121
imp 8122 89
all 8123
imp 8124 89
* 1 8121
+ 8126 17
= 878 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 8125 8132
imp 8133 89
= 7 8121
imp 8135 89
all 8136
imp 8137 89
+ 8126 5
= 878 8139
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 8138 8144
imp 8145 89
imp 8146 104
imp 8134 8147
all 8148
all 8149
v n18
= 8151 462
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 460 8156
imp 8157 89
= 8151 617
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 616 8163
imp 8164 89
imp 8165 104
imp 8158 8166
all 8167
all 8168
all 8169
spec 630 835 1822
spec 8170 724 8171
spec 8150 563 8172
spec 8119 8050 8173
spec 8092 127 8174
mp 7609 8175 1822
mp 8062 8176 1822
* 283 734
+ 8178 1
= 8179 7610
imp 8180 89
all 8181
imp 8182 89
= 7594 8178
imp 8184 89
all 8185
imp 8186 89
* 561 741
= 8065 8188
imp 8189 89
all 8190
imp 8191 89
+ 8188 1
= 8193 5
imp 8194 89
all 8195
imp 8196 89
= 8065 5
imp 8198 89
all 8199
imp 8200 89
imp 8197 8201
imp 8192 8202
* 717 364
+ 112 8204
s 8205
+ 8206 1
= 8207 17
imp 8208 89
all 8209
imp 8210 89
= 8207 5
imp 8212 89
all 8213
imp 8214 89
imp 108 8215
imp 8211 8216
all 8217
s 8050
spec 125 8219 1822
spec 8218 1204 8220
spec 8203 1396 8221
= 7594 7593
imp 8223 89
all 8224
imp 8225 89
= 8065 8064
imp 8227 89
all 8228
imp 8229 89
imp 8201 8201
imp 8230 8231
spec 8218 8219 8220
spec 8232 1204 8233
= 8219 8219
= 7593 1
imp 8236 8201
spec 110 8219 1822
spec 8237 8219 8238
refl 8219
law 8240
mp 8235 8239 8241
mp 8226 8234 8242
+ 734 7591
+ 8244 1
= 8245 8178
imp 8246 89
all 8247
imp 8248 89
= 7594 8244
imp 8250 89
all 8251
imp 8252 89
+ 741 867
= 8065 8254
imp 8255 89
all 8256
imp 8257 89
+ 8254 1
= 8259 5
imp 8260 89
all 8261
imp 8262 89
imp 8263 8201
imp 8258 8264
+ 690 1899
spec 8218 8266 8220
spec 8265 1204 8267
+ 7591 1
= 8269 7591
imp 8270 89
all 8271
imp 8272 89
+ 867 1
= 8274 5
imp 8275 89
all 8276
imp 8277 89
+ 741 5
= 8065 8279
imp 8280 89
all 8281
imp 8282 89
imp 8278 8283
imp 3073 8284
= 665 717
imp 8286 89
all 8287
imp 8288 89
+ 112 17
s 8290
+ 8291 1
+ 717 5
= 8292 8293
imp 8294 89
all 8295
imp 8296 89
imp 108 8297
imp 8289 8298
all 8299
spec 978 1 1822
spec 977 690 8301
spec 8300 1899 8302
spec 8285 1899 8303
mp 1898 8304 1822
spec 92 1899 1822
mp 8273 8305 8306
mp 8253 8268 8307
= 8266 1204
= 8244 1
imp 8310 8263
spec 110 8266 1822
spec 8311 1204 8312
* 17 690
+ 8314 690
= 1 8178
= 8178 1
* 4430 690
* 4432 734
= 8319 1
+ 690 8314
+ 734 1
+ 1 734
= 8322 8323
spec 15 690 1822
spec 8324 8314 8325
+ 7321 8314
+ 735 4624
+ 1 4624
= 8328 8329
spec 56 690 1822
refl 8327
law 8332
subst 8330 7321 690 8331 8333
* 4432 1
+ 55 238
= 8335 8336
+ 51 5
* 8338 1
+ 55 59
= 8339 8340
all 8341
spec 80 51 1822
spec 8342 17 8343
spec 8337 690 8344
subst 8320 8327 8321 8334 8345
subst 8320 8321 8315 8326 8346
* 1 734
= 8178 8348
refl 1204
law 8350
subst 8349 168 4430 4475 8351
subst 8317 8318 8315 8347 8352
subst 8316 1204 8315 8353 8351
= 8244 8322
* 734 1
= 8356 8348
spec 66 690 1822
spec 8357 17 8358
refl 8266
law 8360
subst 8355 1899 8314 8359 8361
subst 8310 8321 8315 8326 8362
subst 8310 8315 1204 8354 8363
mp 8309 8313 8364
mp 8249 8308 8365
mp 8187 8243 8366
mp 8187 8222 8367
= 8322 734
imp 8369 89
all 8370
imp 8371 89
+ 741 1
= 8373 5
imp 8374 89
all 8375
imp 8376 89
= 8193 148
imp 8378 89
all 8379
imp 8380 89
imp 8377 8381
imp 967 8382
+ 5133 1
= 8384 1648
imp 8385 89
all 8386
imp 8387 89
imp 108 8388
imp 7918 8389
all 8390
= 2277 112
imp 8392 89
all 8393
imp 8394 89
* 768 17
+ 8396 1
= 8397 148
imp 8398 89
all 8399
imp 8400 89
imp 108 8401
imp 8395 8402
all 8403
all 8404
spec 157 168 1822
spec 8405 5 8406
spec 8391 690 8407
spec 8383 690 8408
= 169 770
imp 8410 89
all 8411
imp 8412 89
+ 775 17
= 724 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 8413 8419
imp 8420 89
= 562 7737
imp 8422 89
all 8423
imp 8424 89
+ 7742 127
= 818 8426
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
imp 8425 8431
imp 8432 89
imp 7765 2708
imp 8433 8434
* 3093 818
s 8436
= 169 8437
imp 8438 89
all 8439
imp 8440 89
* 1 8437
+ 8442 17
= 825 8443
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 8441 8448
imp 8449 89
* 3093 835
s 8451
= 7 8452
imp 8453 89
all 8454
imp 8455 89
* 1 8452
+ 8457 5
= 842 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8456 8463
imp 8464 89
imp 8465 186
imp 8450 8466
all 8467
= 2750 741
imp 8469 89
all 8470
imp 8471 89
= 2750 768
imp 8473 89
all 8474
imp 8475 89
= 2854 5
imp 8477 89
all 8478
imp 8479 89
= 3152 5
imp 8481 89
all 8482
imp 8483 89
imp 8480 8484
imp 5318 8485
= 5319 17
imp 8487 89
all 8488
imp 8489 89
imp 108 5323
imp 8490 8491
all 8492
spec 125 364 1822
spec 8493 563 8494
spec 8486 734 8495
spec 102 364 1822
mp 8476 8496 8497
mp 7658 8498 1822
mp 8472 1822 8499
spec 8468 17 8500
spec 8435 5 8501
mp 7673 8502 1822
mp 8421 8503 1822
mp 7556 8409 8504
spec 92 690 1822
mp 8372 8505 8506
mp 8183 8368 8507
subst 8049 8050 127 8177 8508
subst 7922 1396 112 8045 8509
intro 8510
mp 7627 1822 1822
intro 8512
intro 8513
mp 7629 1822 8514
intro 8515
dne 8516
mp 7627 8511 8517
intro 8518
mp 7609 1822 1822
intro 8520
intro 8521
mp 7629 1822 8522
intro 8523
dne 8524
mp 7609 8519 8525
intro 8526
mp 7630 1822 1822
intro 8528
intro 8529
mp 7632 1822 8530
intro 8531
dne 8532
mp 7630 8527 8533
intro 8534
mp 1898 1822 1822
intro 8536
intro 8537
mp 7632 1822 8538
intro 8539
dne 8540
mp 1898 8535 8541
intro 8542
mp 7633 8543 1822
mp 7918 1822 8544
intro 8545
gen 8546
mp 7635 7914 8547
intro 8548
dne 8549
mp 967 1822 8550
intro 8551
gen 8552
mp 7573 7590 8553
intro 8554
dne 8555
mp 7556 1822 8556
intro 8557
gen 8558
mp 7535 7552 8559
intro 8560
dne 8561
intro 8562
intro 8563
gen 8564
gen 8565
intro 8566
intro 8567
gen 8568
mp 7290 7533 8569
mp 7206 7253 8570
intro 8571
intro 8572
intro 8573
intro 8574
intro 8575
gen 8576
gen 8577
gen 8578
gen 8579
gen 8580
gen 8581
gen 8582
gen 8583
mp 1140 7196 8584
intro 8585
+ 561 17
+ 8587 1
= 8588 135
imp 8589 89
all 8590
imp 8591 89
= 969 8587
imp 8593 89
all 8594
imp 8595 89
+ 4423 1
+ 563 112
= 8597 8598
imp 8599 89
all 8600
imp 8601 89
+ 8598 1
= 8603 5
imp 8604 89
all 8605
imp 8606 89
= 8597 5
imp 8608 89
all 8609
imp 8610 89
imp 8607 8611
imp 8602 8612
+ 1525 1
= 8614 17
imp 8615 89
all 8616
imp 8617 89
= 8614 5
imp 8619 89
all 8620
imp 8621 89
imp 108 8622
imp 8618 8623
all 8624
+ 283 5
s 135
spec 125 8627 1822
spec 8625 8626 8628
spec 8613 25 8629
= 8627 8626
= 968 1
imp 8632 8611
spec 110 8627 1822
spec 8633 8626 8634
= 1 8587
s 128
= 562 8637
spec 11 112 1822
spec 8638 5 8639
refl 8626
law 8641
subst 8636 8626 8627 8640 8642
mp 8631 8635 8643
mp 8596 8630 8644
= 8603 4509
imp 8646 89
all 8647
imp 8648 89
imp 121 8649
imp 7918 8650
= 2277 364
imp 8652 89
all 8653
imp 8654 89
+ 768 17
+ 8656 1
= 8657 475
imp 8658 89
all 8659
imp 8660 89
imp 108 8661
imp 8655 8662
all 8663
= 2854 112
imp 8665 89
all 8666
imp 8667 89
+ 2853 17
+ 8669 1
= 8670 135
imp 8671 89
all 8672
imp 8673 89
imp 108 8674
imp 8668 8675
all 8676
all 8677
spec 144 283 1822
spec 8678 17 8679
spec 8664 5 8680
spec 8651 1 8681
mp 967 8682 1822
mp 108 8683 1822
mp 8592 8645 8684
intro 8685
intro 8686
gen 8687
gen 8688
gen 8689
gen 8690
mp 979 8586 8691
intro 8692
= 8 519
imp 8694 89
all 8695
imp 8696 89
+ 5 4256
= 17 8698
imp 866 8699
imp 851 8700
imp 834 8701
all 8702
all 8703
all 8704
imp 8697 8705
all 8706
= 562 7752
imp 8708 89
all 8709
imp 8710 89
+ 7757 127
= 835 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
* 2853 741
s 8720
= 665 8721
imp 8722 89
all 8723
imp 8724 89
* 1 8721
+ 8726 112
= 717 8727
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
imp 8725 8732
imp 8733 89
* 2853 690
s 8735
= 7 8736
imp 8737 89
all 8738
imp 8739 89
* 1 8736
+ 8741 5
= 734 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 8740 8747
imp 8748 89
+ 17 3401
= 112 8750
imp 8749 8751
imp 8734 8752
imp 8719 8753
= 1754 8452
imp 8755 89
all 8756
imp 8757 89
+ 8457 364
= 842 8759
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 8758 8764
imp 8765 89
* 3093 717
s 8767
= 169 8768
imp 8769 89
all 8770
imp 8771 89
* 1 8768
+ 8773 17
= 724 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8772 8779
imp 8780 89
* 3093 734
s 8782
= 7 8783
imp 8784 89
all 8785
imp 8786 89
* 1 8783
+ 8788 5
= 741 8789
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 8787 8794
imp 8795 89
+ 5 2950
= 127 8797
imp 8796 8798
imp 8781 8799
imp 8766 8800
all 8801
* 3180 842
s 8803
= 665 8804
imp 8805 89
all 8806
imp 8807 89
* 1 8804
+ 8809 112
= 818 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8808 8815
imp 8816 89
* 3180 724
s 8818
= 169 8819
imp 8820 89
all 8821
imp 8822 89
* 1 8819
+ 8824 17
= 835 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8823 8830
imp 8831 89
* 3180 741
s 8833
= 7 8834
imp 8835 89
all 8836
imp 8837 89
* 1 8834
+ 8839 5
= 717 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8838 8845
imp 8846 89
+ 5 2008
= 17 8848
imp 8847 8849
imp 8832 8850
imp 8817 8851
all 8852
all 8853
= 2750 512
imp 8855 89
all 8856
imp 8857 89
spec 8706 364 1822
spec 92 364 1822
mp 8858 8859 8860
spec 8854 17 8861
spec 8802 5 8862
spec 8754 1 8863
mp 783 8864 1822
mp 798 8865 1822
mp 813 8866 1822
intro 8867
* 1079 818
s 8869
= 665 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 112
= 825 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
* 1079 835
s 8884
= 169 8885
imp 8886 89
all 8887
imp 8888 89
* 1 8885
+ 8890 17
= 842 8891
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 8889 8896
imp 8897 89
= 7 1081
imp 8899 89
all 8900
imp 8901 89
+ 1086 5
= 724 8903
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 8902 8908
imp 8909 89
imp 8910 8699
imp 8898 8911
imp 8883 8912
all 8913
all 8914
all 8915
imp 1074 8916
imp 8706 8917
all 8918
= 2 512
imp 8920 89
all 8921
imp 8922 89
* 51 842
s 8924
= 665 8925
imp 8926 89
all 8927
imp 8928 89
* 1 8925
+ 8930 112
= 818 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8929 8936
imp 8937 89
* 51 724
s 8939
= 169 8940
imp 8941 89
all 8942
imp 8943 89
* 1 8940
+ 8945 17
= 835 8946
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 8944 8951
imp 8952 89
imp 7438 8849
imp 8953 8954
imp 8938 8955
all 8956
all 8957
all 8958
imp 8923 8959
ind 8706
+ 17 4256
= 112 8962
= 752 7413
imp 8964 89
all 8965
imp 8966 89
+ 7418 51
= 717 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
imp 8967 8973
imp 8974 89
= 752 719
imp 8976 89
all 8977
imp 8978 89
+ 725 51
= 724 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8979 8985
imp 8986 89
imp 7464 7348
imp 8987 8988
= 7 8940
imp 8990 89
all 8991
imp 8992 89
+ 8945 5
= 835 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 8993 8999
imp 9000 89
imp 9001 104
imp 8953 9002
all 9003
= 169 7840
imp 9005 89
all 9006
imp 9007 89
+ 7845 17
= 842 9009
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 9008 9014
imp 9015 89
imp 7853 104
imp 9016 9017
all 9018
all 9019
= 818 462
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
imp 460 9025
imp 9026 89
= 818 617
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 616 9032
imp 9033 89
imp 9034 104
imp 9027 9035
all 9036
all 9037
all 9038
spec 630 741 1822
spec 9039 734 9040
spec 9020 0 9041
spec 9004 51 9042
spec 8989 1 9043
mp 8975 9044 1822
mp 7438 9045 1822
+ 1 753
= 112 9047
= 216 8940
imp 9049 89
all 9050
imp 9051 89
+ 8945 0
= 835 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9052 9058
imp 9059 89
* 51 835
s 9061
= 216 9062
imp 9063 89
all 9064
imp 9065 89
* 1 9062
+ 9067 0
= 842 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 9066 9073
imp 9074 89
= 7 9062
imp 9076 89
all 9077
imp 9078 89
+ 9067 5
= 842 9080
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
imp 9079 9085
imp 9086 89
imp 9087 2164
imp 9075 9088
= 169 8925
imp 9090 89
all 9091
imp 9092 89
+ 8930 17
= 818 9094
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
imp 9093 9099
imp 9100 89
= 7 8925
imp 9102 89
all 9103
imp 9104 89
+ 8930 5
= 818 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9105 9111
imp 9112 89
imp 9113 104
imp 9101 9114
all 9115
= 7 7825
imp 9117 89
all 9118
imp 9119 89
+ 7830 5
= 825 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 9120 9126
imp 9127 89
imp 9128 104
imp 7838 9129
all 9130
all 9131
= 878 462
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 460 9137
imp 9138 89
= 878 617
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 616 9144
imp 9145 89
imp 9146 104
imp 9139 9147
all 9148
all 9149
all 9150
spec 630 724 1822
spec 9151 717 9152
spec 9132 0 9153
spec 9116 0 9154
spec 9089 5 9155
mp 9060 9156 1822
mp 8953 9157 1822
+ 0 753
= 1 9159
= 2854 8925
imp 9161 89
all 9162
imp 9163 89
+ 8930 519
= 818 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9164 9170
imp 9171 89
* 51 818
s 9173
= 6456 9174
imp 9175 89
all 9176
imp 9177 89
* 1 9174
+ 9179 690
= 825 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9178 9185
imp 9186 89
= 7 9174
imp 9188 89
all 9189
imp 9190 89
+ 9179 5
= 825 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
imp 9191 9197
imp 9198 89
imp 9199 2886
imp 9187 9200
* 51 825
s 9202
= 169 9203
imp 9204 89
all 9205
imp 9206 89
* 1 9203
+ 9208 17
= 878 9209
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 9207 9214
imp 9215 89
= 7 9203
imp 9217 89
all 9218
imp 9219 89
+ 9208 5
= 878 9221
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 9220 9226
imp 9227 89
imp 9228 104
imp 9216 9229
all 9230
* 283 878
s 9232
= 169 9233
imp 9234 89
all 9235
imp 9236 89
* 1 9233
+ 9238 17
= 8151 9239
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 9237 9244
imp 9245 89
= 7 9233
imp 9247 89
all 9248
imp 9249 89
+ 9238 5
= 8151 9251
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 9250 9256
imp 9257 89
imp 9258 104
imp 9246 9259
all 9260
all 9261
v n19
= 9263 462
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 460 9268
imp 9269 89
= 9263 617
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 616 9275
imp 9276 89
imp 9277 104
imp 9270 9278
all 9279
all 9280
all 9281
spec 630 842 1822
spec 9282 835 9283
spec 9262 0 9284
spec 9231 512 9285
spec 9201 17 9286
mp 9172 9287 1822
mp 8938 9288 1822
* 51 512
+ 0 9290
= 9159 1
+ 0 512
spec 3 512 1822
= 9159 2
spec 56 512 1822
refl 9291
law 9297
subst 9295 9290 512 9296 9298
subst 9292 9293 512 9294 9299
subst 9160 9291 512 9300 9298
subst 9160 512 17 9289 9301
subst 9048 0 5 9158 9302
subst 8963 51 1 9046 9303
intro 9304
intro 9305
intro 9306
gen 9307
gen 9308
gen 9309
intro 9310
mp 8960 8961 9311
* 563 825
s 9313
= 7 9314
imp 9315 89
all 9316
imp 9317 89
* 1 9314
+ 9319 5
= 878 9320
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 9318 9325
imp 9326 89
imp 9327 89
all 9328
* 168 878
s 9330
= 7 9331
imp 9332 89
all 9333
imp 9334 89
* 1 9331
+ 9336 5
= 8151 9337
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 9335 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
= 9263 318
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 307 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
all 9357
spec 335 818 1822
spec 9358 842 9359
spec 9347 112 9360
+ 17 1396
= 112 9362
* 768 818
s 9364
= 7 9365
imp 9366 89
all 9367
imp 9368 89
* 1 9365
+ 9370 5
= 825 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 9369 9376
imp 9377 89
imp 9378 89
all 9379
* 168 825
s 9381
= 7 9382
imp 9383 89
all 9384
imp 9385 89
* 1 9382
+ 9387 5
= 878 9388
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 9386 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
= 8151 318
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 307 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
all 9408
spec 335 842 1822
spec 9409 835 9410
spec 9398 127 9411
+ 112 7610
= 127 9413
= 7 7737
imp 9415 89
all 9416
imp 9417 89
+ 7742 5
= 818 9419
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 9418 9424
imp 9425 89
imp 9426 89
all 9427
* 168 818
s 9429
= 7 9430
imp 9431 89
all 9432
imp 9433 89
* 1 9430
+ 9435 5
= 825 9436
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9434 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
= 878 318
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 307 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
all 9456
spec 335 835 1822
spec 9457 724 9458
spec 9446 364 9459
+ 127 4659
= 364 9461
* 835 127
+ 5 9463
s 9464
+ 9465 1
* 5972 9263
s 9467
= 9466 9468
imp 9469 89
all 9470
imp 9471 89
v n20
* 1 9468
+ 9474 9464
= 9473 9475
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 9472 9480
imp 9481 89
* 835 112
+ 5 9483
s 9484
+ 9485 1
* 5972 878
s 9487
= 9486 9488
imp 9489 89
all 9490
imp 9491 89
* 1 9488
+ 9493 9484
= 8151 9494
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
imp 9492 9499
imp 9500 89
* 17 835
s 9502
+ 9503 1
= 9504 7775
imp 9505 89
all 9506
imp 9507 89
+ 7780 9502
= 825 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9508 9514
imp 9515 89
imp 9516 89
imp 9501 9517
imp 9518 89
imp 9519 89
imp 9482 9520
imp 9521 89
imp 9522 89
all 9523
* 2853 825
s 9525
= 169 9526
imp 9527 89
all 9528
imp 9529 89
* 1 9526
+ 9531 17
= 878 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9530 9537
imp 9538 89
* 2853 8151
s 9540
= 665 9541
imp 9542 89
all 9543
imp 9544 89
* 1 9541
+ 9546 112
= 9263 9547
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
imp 9545 9552
imp 9553 89
= 2854 835
imp 9555 89
all 9556
imp 9557 89
= 6456 842
imp 9559 89
all 9560
imp 9561 89
* 3093 9263
s 9563
= 562 9564
imp 9565 89
all 9566
imp 9567 89
* 1 9564
+ 9569 127
= 9473 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 9568 9575
imp 9576 89
* 3093 878
s 9578
= 665 9579
imp 9580 89
all 9581
imp 9582 89
* 1 9579
+ 9584 112
= 8151 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9583 9590
imp 9591 89
= 7 8437
imp 9593 89
all 9594
imp 9595 89
+ 8442 5
= 825 9597
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9596 9602
imp 9603 89
* 842 364
+ 5 9605
s 9606
+ 9607 1
* 6413 9473
s 9609
= 9608 9610
imp 9611 89
all 9612
imp 9613 89
v n21
* 1 9610
+ 9616 9606
= 9615 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9614 9622
imp 9623 89
* 842 127
+ 5 9625
s 9626
+ 9627 1
* 6413 8151
s 9629
= 9628 9630
imp 9631 89
all 9632
imp 9633 89
* 1 9630
+ 9635 9626
= 9263 9636
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 9634 9641
imp 9642 89
* 17 842
s 9644
+ 9645 1
* 6413 825
s 9647
= 9646 9648
imp 9649 89
all 9650
imp 9651 89
* 1 9648
+ 9653 9644
= 878 9654
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
imp 9652 9659
imp 9660 89
imp 9661 89
imp 9643 9662
imp 9663 89
imp 9664 89
imp 9624 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9604 9670
imp 9592 9671
imp 9577 9672
imp 9562 9673
= 6575 818
imp 9675 89
all 9676
imp 9677 89
* 3180 9473
s 9679
= 1754 9680
imp 9681 89
all 9682
imp 9683 89
* 1 9680
+ 9685 364
= 9615 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9684 9691
imp 9692 89
* 3180 8151
s 9694
= 169 9695
imp 9696 89
all 9697
imp 9698 89
* 1 9695
+ 9700 17
= 9263 9701
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
imp 9699 9706
imp 9707 89
* 3180 825
s 9709
= 7 9710
imp 9711 89
all 9712
imp 9713 89
* 1 9710
+ 9715 5
= 878 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9714 9721
imp 9722 89
* 818 512
+ 5 9724
s 9725
+ 9726 1
s 5961
* 9728 9615
s 9729
= 9727 9730
imp 9731 89
all 9732
imp 9733 89
v n22
* 1 9730
+ 9736 9725
= 9735 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 9734 9742
imp 9743 89
* 818 112
+ 5 9745
s 9746
+ 9747 1
* 9728 9263
s 9749
= 9748 9750
imp 9751 89
all 9752
imp 9753 89
* 1 9750
+ 9755 9746
= 9473 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9754 9761
imp 9762 89
* 17 818
s 9764
+ 9765 1
* 9728 878
s 9767
= 9766 9768
imp 9769 89
all 9770
imp 9771 89
* 1 9768
+ 9773 9764
= 8151 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9772 9779
imp 9780 89
imp 9781 89
imp 9763 9782
imp 9783 89
imp 9784 89
imp 9744 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9723 9790
imp 9708 9791
imp 9693 9792
imp 9678 9793
all 9794
+ 5961 1
= 9796 825
imp 9797 89
all 9798
imp 9799 89
* 5961 9615
s 9801
= 665 9802
imp 9803 89
all 9804
imp 9805 89
* 1 9802
+ 9807 112
= 9735 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9806 9813
imp 9814 89
* 5961 9263
s 9816
= 169 9817
imp 9818 89
all 9819
imp 9820 89
* 1 9817
+ 9822 17
= 9473 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9821 9828
imp 9829 89
* 5961 878
s 9831
= 7 9832
imp 9833 89
all 9834
imp 9835 89
* 1 9832
+ 9837 5
= 8151 9838
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
imp 9836 9843
imp 9844 89
* 825 127
+ 5 9846
s 9847
+ 9848 1
s 6204
* 9850 9735
s 9851
= 9849 9852
imp 9853 89
all 9854
imp 9855 89
v n23
* 1 9852
+ 9858 9847
= 9857 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9856 9864
imp 9865 89
* 825 112
+ 5 9867
s 9868
+ 9869 1
* 9850 9473
s 9871
= 9870 9872
imp 9873 89
all 9874
imp 9875 89
* 1 9872
+ 9877 9868
= 9615 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9876 9883
imp 9884 89
* 17 825
s 9886
+ 9887 1
* 9850 8151
s 9889
= 9888 9890
imp 9891 89
all 9892
imp 9893 89
* 1 9890
+ 9895 9886
= 9263 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9894 9901
imp 9902 89
imp 9903 89
imp 9885 9904
imp 9905 89
imp 9906 89
imp 9866 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9845 9912
imp 9830 9913
imp 9815 9914
imp 9800 9915
all 9916
all 9917
= 562 878
imp 9919 89
all 9920
imp 9921 89
* 561 9735
s 9923
= 665 9924
imp 9925 89
all 9926
imp 9927 89
* 1 9924
+ 9929 112
= 9857 9930
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 9928 9935
imp 9936 89
* 561 9473
s 9938
= 169 9939
imp 9940 89
all 9941
imp 9942 89
* 1 9939
+ 9944 17
= 9615 9945
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 9943 9950
imp 9951 89
* 561 8151
s 9953
= 7 9954
imp 9955 89
all 9956
imp 9957 89
* 1 9954
+ 9959 5
= 9263 9960
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
imp 9958 9965
imp 9966 89
* 878 127
+ 5 9968
s 9969
+ 9970 1
* 871 9857
s 9972
= 9971 9973
imp 9974 89
all 9975
imp 9976 89
v n24
* 1 9973
+ 9979 9969
= 9978 9980
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
imp 9977 9985
imp 9986 89
* 878 112
+ 5 9988
s 9989
+ 9990 1
* 871 9615
s 9992
= 9991 9993
imp 9994 89
all 9995
imp 9996 89
* 1 9993
+ 9998 9989
= 9735 9999
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 9997 10004
imp 10005 89
* 17 878
s 10007
+ 10008 1
* 871 9263
s 10010
= 10009 10011
imp 10012 89
all 10013
imp 10014 89
* 1 10011
+ 10016 10007
= 9473 10017
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 10015 10022
imp 10023 89
imp 10024 89
imp 10006 10025
imp 10026 89
imp 10027 89
imp 9987 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 9967 10033
imp 9952 10034
imp 9937 10035
imp 9922 10036
all 10037
all 10038
all 10039
spec 10040 512 1822
spec 9918 17 10041
spec 9795 5 10042
spec 9674 1 10043
mp 9558 10044 1822
mp 9554 10045 1822
mp 9539 10046 1822
mp 9426 10047 1822
* 127 717
+ 364 10049
= 512 10050
* 1 724
+ 512 10052
= 519 10053
= 1754 7775
imp 10055 89
all 10056
imp 10057 89
+ 7780 364
= 825 10059
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
imp 10058 10064
imp 10065 89
* 112 842
s 10067
+ 10068 1
= 10069 9648
imp 10070 89
all 10071
imp 10072 89
+ 9653 10067
= 878 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10073 10079
imp 10080 89
= 7 9648
imp 10082 89
all 10083
imp 10084 89
+ 9653 5
= 878 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 10085 10091
imp 10092 89
= 9502 1
imp 10093 10094
imp 10081 10095
= 169 9768
imp 10097 89
all 10098
imp 10099 89
+ 9773 17
= 8151 10101
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 10100 10106
imp 10107 89
= 7 9768
imp 10109 89
all 10110
imp 10111 89
+ 9773 5
= 8151 10113
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10112 10118
imp 10119 89
imp 10120 104
imp 10108 10121
all 10122
* 283 8151
s 10124
= 169 10125
imp 10126 89
all 10127
imp 10128 89
* 1 10125
+ 10130 17
= 9263 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10129 10136
imp 10137 89
= 7 10125
imp 10139 89
all 10140
imp 10141 89
+ 10130 5
= 9263 10143
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
imp 10142 10148
imp 10149 89
imp 10150 104
imp 10138 10151
all 10152
all 10153
= 9473 462
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 460 10159
imp 10160 89
= 9473 617
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 616 10166
imp 10167 89
imp 10168 104
imp 10161 10169
all 10170
all 10171
all 10172
spec 630 818 1822
spec 10173 842 10174
spec 10154 2853 10175
spec 10123 3161 10176
spec 10096 127 10177
mp 9516 10178 1822
mp 10066 10179 1822
* 9502 724
+ 1 10181
= 519 10182
* 724 17
+ 1 10184
= 2277 9488
imp 10186 89
all 10187
imp 10188 89
+ 9493 512
= 8151 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 10189 10195
imp 10196 89
+ 17 9625
s 10198
+ 10199 1
= 10200 9630
imp 10201 89
all 10202
imp 10203 89
+ 9635 10198
= 9263 10205
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 10204 10210
imp 10211 89
= 7 9630
imp 10213 89
all 10214
imp 10215 89
+ 9635 5
= 9263 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10216 10222
imp 10223 89
= 9484 1
imp 10224 10225
imp 10212 10226
= 169 9750
imp 10228 89
all 10229
imp 10230 89
+ 9755 17
= 9473 10232
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 10231 10237
imp 10238 89
= 7 9750
imp 10240 89
all 10241
imp 10242 89
+ 9755 5
= 9473 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10243 10249
imp 10250 89
imp 10251 104
imp 10239 10252
all 10253
* 283 9473
s 10255
= 169 10256
imp 10257 89
all 10258
imp 10259 89
* 1 10256
+ 10261 17
= 9615 10262
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
imp 10260 10267
imp 10268 89
= 7 10256
imp 10270 89
all 10271
imp 10272 89
+ 10261 5
= 9615 10274
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
imp 10273 10279
imp 10280 89
imp 10281 104
imp 10269 10282
all 10283
all 10284
= 9735 462
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
imp 460 10290
imp 10291 89
= 9735 617
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 616 10297
imp 10298 89
imp 10299 104
imp 10292 10300
all 10301
all 10302
all 10303
spec 630 878 1822
spec 10304 825 10305
spec 10285 2853 10306
spec 10254 10185 10307
spec 10227 364 10308
mp 9501 10309 1822
mp 10197 10310 1822
+ 9484 10181
= 1 10312
+ 1 7858
= 2854 9468
imp 10315 89
all 10316
imp 10317 89
+ 9474 519
= 9473 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 10318 10324
imp 10325 89
+ 17 9605
s 10327
+ 10328 1
= 10329 9610
imp 10330 89
all 10331
imp 10332 89
+ 9616 10327
= 9615 10334
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
imp 10333 10339
imp 10340 89
= 7 9610
imp 10342 89
all 10343
imp 10344 89
+ 9616 5
= 9615 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 10345 10351
imp 10352 89
= 9464 1
imp 10353 10354
imp 10341 10355
= 169 9730
imp 10357 89
all 10358
imp 10359 89
+ 9736 17
= 9735 10361
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 10360 10366
imp 10367 89
= 7 9730
imp 10369 89
all 10370
imp 10371 89
+ 9736 5
= 9735 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10372 10378
imp 10379 89
imp 10380 104
imp 10368 10381
all 10382
* 283 9735
s 10384
= 169 10385
imp 10386 89
all 10387
imp 10388 89
* 1 10385
+ 10390 17
= 9857 10391
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 10389 10396
imp 10397 89
= 7 10385
imp 10399 89
all 10400
imp 10401 89
+ 10390 5
= 9857 10403
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 10402 10408
imp 10409 89
imp 10410 104
imp 10398 10411
all 10412
all 10413
= 9978 462
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 460 10419
imp 10420 89
= 9978 617
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 616 10426
imp 10427 89
imp 10428 104
imp 10421 10429
all 10430
all 10431
all 10432
spec 630 9263 1822
spec 10433 8151 10434
spec 10414 2853 10435
spec 10383 10314 10436
spec 10356 512 10437
mp 9482 10438 1822
mp 10326 10439 1822
* 835 1
+ 5 10441
= 10442 10312
+ 17 3074
= 562 9695
imp 10445 89
all 10446
imp 10447 89
+ 9700 127
= 9263 10449
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
imp 10448 10454
imp 10455 89
+ 112 10052
= 127 10457
imp 9723 10458
imp 10456 10459
imp 9693 10460
= 2277 9802
imp 10462 89
all 10463
imp 10464 89
+ 9807 512
= 9735 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10465 10471
imp 10472 89
* 1 835
+ 5 10474
= 364 10475
imp 9845 10476
imp 9830 10477
imp 10473 10478
all 10479
* 6204 9735
s 10481
= 665 10482
imp 10483 89
all 10484
imp 10485 89
* 1 10482
+ 10487 112
= 9857 10488
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
imp 10486 10493
imp 10494 89
* 6204 9473
s 10496
= 169 10497
imp 10498 89
all 10499
imp 10500 89
* 1 10497
+ 10502 17
= 9615 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 10501 10508
imp 10509 89
* 6204 8151
s 10511
= 7 10512
imp 10513 89
all 10514
imp 10515 89
* 1 10512
+ 10517 5
= 9263 10518
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
imp 10516 10523
imp 10524 89
* 1 842
+ 5 10526
= 17 10527
imp 10525 10528
imp 10510 10529
imp 10495 10530
all 10531
all 10532
= 5319 842
imp 10534 89
all 10535
imp 10536 89
= 5319 3093
imp 10538 89
all 10539
imp 10540 89
= 8322 3180
imp 10542 89
all 10543
imp 10544 89
= 6575 5
imp 10546 89
all 10547
imp 10548 89
= 8322 5
imp 10550 89
all 10551
imp 10552 89
imp 10549 10553
imp 10545 10554
= 8373 17
imp 10556 89
all 10557
imp 10558 89
imp 108 8377
imp 10559 10560
all 10561
spec 125 519 1822
spec 10562 2853 10563
spec 10555 835 10564
spec 102 519 1822
mp 10541 10565 10566
mp 9562 10567 1822
mp 10537 1822 10568
spec 10533 112 10569
spec 10480 17 10570
spec 10461 5 10571
mp 9577 10572 1822
mp 9592 10573 1822
mp 8450 10574 1822
refl 112
law 10576
subst 1799 112 10444 10575 10577
+ 112 7877
* 835 10579
+ 5 10580
= 10581 1
* 717 724
* 5 10583
+ 10584 7877
+ 1 10585
* 3161 717
+ 10185 10587
= 10312 1
+ 1 7877
+ 10590 10584
* 112 835
+ 5 10592
* 724 835
* 17 10594
+ 10593 10595
= 10596 1
+ 7877 10584
+ 1 10598
+ 10592 10595
+ 5 10600
= 10601 8
+ 10592 1
+ 1 10592
= 10603 10604
spec 15 7877 1822
spec 10605 10584 10606
refl 10599
law 10608
subst 10602 10598 10585 10607 10609
+ 10593 1
+ 5 10603
= 10611 10612
spec 23 1 1822
spec 22 7877 10614
spec 10613 10584 10615
subst 10597 10599 10586 10610 10616
+ 10590 10587
+ 10593 10181
= 10619 10611
= 10181 1
* 724 717
* 5 10622
* 835 724
* 17 10624
= 10625 70
= 10441 10474
spec 66 724 1822
spec 10627 717 10628
refl 10623
law 10630
subst 10626 10622 10583 10629 10631
* 9502 1
* 17 10441
= 10633 10634
* 148 1
* 112 59
= 10636 10637
all 10638
spec 86 5 1822
spec 10639 724 10640
spec 10635 717 10641
subst 10621 10623 10584 10632 10642
refl 10618
law 10644
subst 10620 10587 10584 10643 10645
= 10312 10182
= 9484 8
spec 10627 17 10628
refl 10185
law 10650
subst 10648 10184 7877 10649 10651
refl 10588
law 10653
subst 10647 10185 10590 10652 10654
subst 10589 10618 10591 10646 10655
subst 10589 10591 10586 10617 10656
subst 10313 10588 10586 10657 10654
= 10581 8
* 724 10444
= 10580 1
+ 3074 17
* 724 10662
+ 7877 112
* 835 10664
= 10665 1
* 724 3074
+ 10667 10184
* 835 7877
+ 10669 9483
= 10670 1
+ 10584 10184
+ 10595 9483
+ 10595 1
= 10673 10674
refl 10672
law 10676
subst 10675 10184 7877 10649 10677
+ 1 9483
= 10670 10679
= 10669 1
* 724 5
* 10682 717
* 835 17
* 10684 724
= 10685 10052
spec 10627 5 10628
refl 10683
law 10688
subst 10686 10682 3161 10687 10689
= 1 10685
* 10684 1
* 835 70
= 10692 10693
* 842 5
* 10695 1
* 842 59
= 10696 10697
all 10698
spec 86 724 1822
spec 10699 5 10700
spec 10694 717 10701
subst 10691 10683 10667 10702 10689
subst 10681 10683 10587 10690 10703
subst 10681 10587 10623 10642 10704
subst 10681 10623 10584 10632 10705
refl 10668
law 10707
subst 10680 10667 10584 10706 10708
subst 10671 10672 10585 10678 10709
+ 7877 1
* 835 10711
+ 10669 10441
= 10712 10713
* 842 8
* 842 1
+ 10695 10716
= 10715 10717
all 10718
spec 74 724 1822
spec 10719 3074 10720
spec 10714 17 10721
subst 10666 10668 10585 10710 10722
= 10580 10441
spec 4457 3074 4458
refl 10660
law 10726
subst 10724 10444 10662 10725 10727
subst 10661 10663 10585 10723 10728
+ 1 10660
refl 10730
law 10731
subst 10659 10660 10585 10729 10732
subst 10582 10586 10588 10658 10733
subst 10443 10444 112 10578 10734
subst 10313 10314 512 10440 10735
subst 10183 10185 364 10311 10736
subst 10054 3161 127 10180 10737
intro 10738
mp 9516 1822 1822
intro 10740
intro 10741
mp 9518 1822 10742
intro 10743
dne 10744
mp 9516 10739 10745
intro 10746
mp 9501 1822 1822
intro 10748
intro 10749
mp 9518 1822 10750
intro 10751
dne 10752
mp 9501 10747 10753
intro 10754
mp 9519 1822 1822
intro 10756
intro 10757
mp 9521 1822 10758
intro 10759
dne 10760
mp 9519 10755 10761
intro 10762
mp 9482 1822 1822
intro 10764
intro 10765
mp 9521 1822 10766
intro 10767
dne 10768
mp 9482 10763 10769
intro 10770
mp 9522 10771 1822
mp 10051 1822 10772
intro 10773
gen 10774
mp 9524 10048 10775
intro 10776
dne 10777
mp 9462 1822 10778
intro 10779
gen 10780
mp 9428 9460 10781
intro 10782
dne 10783
mp 9414 1822 10784
intro 10785
gen 10786
mp 9380 9412 10787
intro 10788
dne 10789
mp 9363 1822 10790
intro 10791
gen 10792
mp 9329 9361 10793
intro 10794
dne 10795
intro 10796
intro 10797
intro 10798
gen 10799
gen 10800
gen 10801
intro 10802
intro 10803
gen 10804
mp 8919 9312 10805
mp 8707 8868 10806
intro 10807
intro 10808
intro 10809
intro 10810
intro 10811
intro 10812
intro 10813
gen 10814
gen 10815
gen 10816
gen 10817
gen 10818
gen 10819
gen 10820
gen 10821
gen 10822
gen 10823
gen 10824
gen 10825
mp 963 8693 10826
intro 10827
imp 363 268
imp 229 10829
all 10830
+ 364 17
+ 10832 1
= 10833 5
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10831 10838
imp 10839 89
imp 10840 89
imp 229 10841
imp 10842 89
imp 10843 89
all 10844
+ 512 112
+ 10846 1
= 10847 5
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 271 10852
imp 10853 89
imp 10854 89
imp 229 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
spec 281 113 1822
spec 10860 5 10861
imp 1218 325
imp 1395 10863
all 10864
all 10865
imp 10866 89
imp 1464 10867
imp 10868 89
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 699 650
imp 683 10876
all 10877
all 10878
imp 10879 89
all 10880
imp 7200 268
imp 229 10882
all 10883
imp 1218 650
imp 1395 10885
all 10886
all 10887
imp 10888 89
all 10889
imp 10890 89
imp 2754 10891
imp 10884 10892
imp 229 10893
imp 6238 650
imp 511 10895
all 10896
all 10897
imp 10898 89
all 10899
imp 10900 89
imp 8484 10901
imp 271 10902
imp 229 10903
all 10904
= 717 521
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 518 10910
imp 10911 89
imp 10912 650
imp 511 10913
all 10914
all 10915
imp 10916 89
all 10917
imp 10918 89
imp 5323 10919
imp 271 10920
imp 229 10921
all 10922
all 10923
spec 663 127 1822
spec 10924 112 10925
spec 10905 17 10926
spec 10894 1 10927
mp 229 10928 1822
mp 10831 10929 1822
= 2002 10832
imp 10931 89
all 10932
imp 10933 89
= 2750 10846
imp 10935 89
all 10936
imp 10937 89
imp 10851 2754
imp 10938 10939
= 3152 17
imp 10941 89
all 10942
imp 10943 89
imp 108 8484
imp 10944 10945
all 10946
spec 125 127 1822
spec 10947 4509 10948
spec 10940 1 10949
= 4509 4509
spec 10932 5 1822
refl 4509
law 10953
mp 10951 10952 10954
intro 10955
mp 10934 10950 10956
mp 10837 10957 1822
mp 7142 10930 10958
= 1754 1568
imp 10960 89
all 10961
imp 10962 89
+ 1573 364
= 17 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10963 10969
imp 10970 89
imp 6238 325
imp 1563 10972
all 10973
all 10974
imp 10975 89
imp 10971 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
* 563 112
s 10985
= 562 10986
imp 10987 89
all 10988
imp 10989 89
* 1 10986
+ 10991 127
= 5 10992
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
imp 10990 10997
imp 10998 89
= 127 5874
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 5872 11004
imp 11005 89
= 112 5874
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 5872 11011
imp 11012 89
imp 11006 11013
imp 1395 11014
all 11015
all 11016
imp 11017 89
imp 10999 11018
imp 11019 89
imp 11020 89
all 11021
imp 7200 416
imp 229 11023
all 11024
imp 2758 497
imp 229 11026
all 11027
* 768 127
s 11029
= 169 11030
imp 11031 89
all 11032
imp 11033 89
* 1 11030
+ 11035 17
= 5 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11034 11041
imp 11042 89
= 364 521
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 518 11048
imp 11049 89
imp 11050 535
imp 1563 11051
all 11052
all 11053
imp 11054 89
imp 11043 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 264 11060
imp 11028 11061
imp 493 11062
imp 264 368
imp 229 11064
all 11065
= 5 5445
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 5444 11071
imp 11072 89
= 512 692
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 689 11078
imp 11079 89
= 112 692
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 689 11085
imp 11086 89
imp 11080 11087
imp 511 11088
all 11089
all 11090
imp 11091 89
imp 11073 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 363 11097
imp 11066 11098
imp 359 11099
all 11100
spec 551 1 1822
spec 550 5 11102
spec 11101 112 11103
spec 11063 17 11104
mp 225 11105 1822
mp 11025 11106 1822
= 10847 17
imp 11108 89
all 11109
imp 11110 89
= 113 10846
imp 11112 89
all 11113
imp 11114 89
+ 519 127
= 128 11116
imp 11117 89
all 11118
imp 11119 89
+ 11116 1
= 11121 5
imp 11122 89
all 11123
imp 11124 89
imp 11125 635
imp 11120 11126
spec 7145 10832 7146
spec 11127 5 11128
+ 17 364
= 11130 10832
spec 11113 364 1822
spec 4457 364 4458
mp 11131 11132 11133
intro 11134
mp 11115 11129 11135
mp 11111 11136 1822
mp 117 11107 11137
= 2277 3010
imp 11139 89
all 11140
imp 11141 89
+ 3015 512
= 17 11143
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 11142 11148
imp 11149 89
imp 6261 325
imp 2989 11151
all 11152
all 11153
imp 11154 89
imp 11150 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
spec 11161 1 1822
imp 1218 11013
imp 1395 11165
all 11166
all 11167
imp 11168 89
imp 10999 11169
imp 11170 89
spec 10979 17 1822
mp 10999 1822 1822
= 364 6160
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 6158 11178
imp 11179 89
= 127 6160
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 6158 11185
imp 11186 89
imp 11180 11187
imp 2304 11188
= 364 692
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 689 11194
imp 11195 89
imp 11080 11196
imp 2989 11197
all 11198
spec 11199 5 1822
spec 11189 1 11200
mp 1395 11201 1822
s 8178
= 7 11203
imp 11204 89
all 11205
imp 11206 89
* 1 11203
+ 11208 5
= 741 11209
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 11207 11214
imp 11215 89
imp 11216 11180
imp 2304 11217
imp 6261 11080
imp 2989 11219
all 11220
spec 11221 5 1822
spec 11218 1 11222
mp 1395 11223 1822
mp 1218 11224 1822
mp 11006 11202 11225
intro 11226
intro 11227
gen 11228
gen 11229
mp 11168 11173 11230
intro 11231
mp 11171 11172 11232
intro 11233
mp 10981 11164 11234
intro 11235
intro 11236
mp 11017 1822 1822
intro 11238
intro 11239
mp 11019 1822 11240
intro 11241
dne 11242
mp 11017 11237 11243
intro 11244
intro 11173
intro 11246
mp 11019 1822 11247
intro 11248
dne 11249
mp 10999 11245 11250
intro 11251
mp 11020 11252 1822
mp 11163 1822 11253
intro 11254
gen 11255
mp 11022 11138 11256
intro 11257
dne 11258
mp 10984 1822 11259
intro 11260
gen 11261
mp 10881 10959 11262
intro 11263
dne 11264
intro 11265
mp 10837 1822 1822
intro 11267
intro 11268
mp 10839 1822 11269
intro 11270
dne 11271
mp 10837 11266 11272
intro 11273
mp 10831 1822 1822
intro 11275
intro 11276
mp 10839 1822 11277
intro 11278
dne 11279
mp 10831 11274 11280
intro 11281
mp 10840 1822 1822
intro 11283
intro 11284
mp 10842 1822 11285
intro 11286
dne 11287
mp 10840 11282 11288
intro 11289
mp 229 1822 1822
intro 11291
intro 11292
mp 10842 1822 11293
intro 11294
dne 11295
mp 229 11290 11296
intro 11297
mp 10843 11298 1822
mp 10875 1822 11299
intro 11300
gen 11301
mp 10845 10862 11302
intro 11303
dne 11304
gen 11305
gen 11306
gen 11307
gen 11308
mp 716 10828 11309
intro 11310
imp 699 11013
imp 2235 11312
all 11313
all 11314
imp 11315 89
all 11316
imp 11317 89
imp 264 11318
all 11319
= 25 17
imp 11321 89
all 11322
imp 11323 89
spec 11319 5 1822
spec 92 5 1822
mp 11324 11325 11326
intro 11327
= 169 561
imp 11329 89
all 11330
imp 11331 89
imp 11332 11312
all 11333
all 11334
imp 11335 89
all 11336
imp 11337 89
imp 423 11338
imp 11319 11339
all 11340
imp 1167 651
all 11342
all 11343
imp 11344 89
all 11345
imp 11346 89
imp 7086 11347
ind 11319
= 0 318
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 307 11354
imp 11355 89
imp 5881 11356
imp 1167 11357
all 11358
all 11359
spec 11345 0 1822
mp 11360 11361 7104
intro 11362
intro 11363
mp 11348 11349 11364
mp 264 1822 1822
= 169 563
imp 11367 89
all 11368
imp 11369 89
imp 1218 535
imp 11370 11371
all 11372
all 11373
imp 11374 89
all 11375
imp 11376 89
imp 6167 89
all 11378
imp 699 89
all 11380
imp 11381 89
= 734 318
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 307 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
all 11392
spec 335 364 1822
spec 11393 127 11394
spec 11382 5 11395
imp 6238 11087
imp 1278 11397
all 11398
all 11399
imp 11400 89
all 11401
imp 11402 89
= 169 1023
imp 11404 89
all 11405
imp 11406 89
+ 1028 17
= 5 11408
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
imp 11407 11413
imp 11414 89
imp 11196 11087
imp 683 11416
all 11417
all 11418
imp 11419 89
imp 11415 11420
imp 11421 89
imp 11422 89
all 11423
= 59 512
imp 11425 89
all 11426
imp 11427 89
imp 7200 11428
imp 229 11429
all 11430
= 169 7223
imp 11432 89
all 11433
imp 11434 89
+ 7228 17
= 5 11436
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 11435 11441
imp 11442 89
= 512 1211
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 1209 11448
imp 11449 89
= 112 1211
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 1209 11455
imp 11456 89
imp 11450 11457
imp 1395 11458
all 11459
all 11460
imp 11461 89
imp 11443 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 7200 11467
imp 11431 11468
imp 1624 11469
= 59 519
imp 11471 89
all 11472
imp 11473 89
imp 264 11474
imp 229 11475
all 11476
= 5 6755
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 6754 11482
imp 11483 89
= 519 6231
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 6229 11489
imp 11490 89
= 112 6231
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
imp 6229 11496
imp 11497 89
imp 11491 11498
imp 511 11499
all 11500
all 11501
imp 11502 89
imp 11484 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 2758 11508
imp 11477 11509
imp 1766 11510
all 11511
= 690 521
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 518 11517
imp 11518 89
imp 11519 535
imp 511 11520
all 11521
all 11522
imp 11523 89
imp 507 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 264 11529
imp 500 11530
imp 493 11531
all 11532
all 11533
spec 551 5 1822
spec 11534 112 11535
spec 11512 17 11536
spec 11470 1 11537
mp 359 11538 1822
imp 8697 11428
imp 229 11540
spec 11541 1 1822
mp 229 11542 1822
= 128 512
imp 11544 89
all 11545
imp 11546 89
= 25 364
imp 11548 89
all 11549
imp 11550 89
imp 7142 108
imp 11551 11552
spec 125 1 1822
spec 124 112 11554
spec 11553 364 11555
mp 363 11556 1822
mp 11547 11557 1822
mp 2758 11543 11558
intro 11559
intro 11560
gen 11561
mp 371 11539 11562
= 3152 127
imp 11564 89
all 11565
imp 11566 89
imp 5323 108
imp 6378 11568
spec 124 512 11554
spec 11569 112 11570
= 7 1008
imp 11572 89
all 11573
imp 11574 89
+ 1013 5
= 690 11576
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 11575 11581
imp 11582 89
= 8 690
imp 11584 89
all 11585
imp 11586 89
imp 11583 11587
= 8 734
imp 11589 89
all 11590
imp 11591 89
imp 1218 11592
all 11593
= 8 741
imp 11595 89
all 11596
imp 11597 89
imp 6743 11598
all 11599
all 11600
spec 556 512 1822
spec 11601 364 11602
spec 11594 17 11603
spec 11588 1 11604
mp 6167 11605 1822
mp 8697 11571 11606
mp 11567 11607 1822
mp 363 11563 11608
imp 6261 11457
imp 3359 11610
all 11611
all 11612
imp 11613 89
all 11614
imp 11615 89
spec 11614 1 1822
imp 2102 89
= 512 1063
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 1061 11623
imp 11624 89
= 127 1063
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
imp 1061 11630
imp 11631 89
imp 11625 11632
imp 1040 11633
= 364 6231
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
imp 6229 11639
imp 11640 89
imp 11491 11641
imp 1563 11642
all 11643
spec 11644 5 1822
spec 11634 1 11645
mp 683 11646 1822
imp 7377 11625
imp 1040 11648
imp 6285 11491
imp 1563 11650
all 11651
spec 11652 5 1822
spec 11649 1 11653
mp 683 11654 1822
mp 6238 11655 1822
mp 11196 11647 11656
intro 11657
= 25 512
imp 11659 89
all 11660
imp 11661 89
spec 6380 364 6381
spec 6387 364 6388
mp 1278 11664 1822
mp 11662 11663 11665
mp 11618 11666 1822
mp 683 11658 11667
mp 11087 1822 11668
intro 11669
* 6 690
s 11671
= 169 11672
imp 11673 89
all 11674
imp 11675 89
* 1 11672
+ 11677 17
= 127 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11676 11683
imp 11684 89
subst 1780 5 364 1822 3458
= 7 785
imp 11687 89
all 11688
imp 11689 89
+ 790 5
= 741 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11690 11696
imp 11697 89
= 127 8742
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 8740 11703
imp 11704 89
= 562 785
imp 11706 89
all 11707
imp 11708 89
+ 790 127
= 741 11710
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 11709 11715
imp 11716 89
= 1754 8721
imp 11718 89
all 11719
imp 11720 89
+ 8726 364
= 717 11722
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 11721 11727
imp 11728 89
= 7 8721
imp 11730 89
all 11731
imp 11732 89
+ 8726 5
= 717 11734
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 11733 11739
imp 11740 89
imp 11741 2271
imp 11729 11742
= 7 8768
imp 11744 89
all 11745
imp 11746 89
+ 8773 5
= 724 11748
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
imp 11747 11753
imp 11754 89
imp 11755 104
imp 8781 11756
all 11757
spec 7498 364 7519
spec 11758 112 11759
spec 11743 1 11760
mp 11717 11761 1822
mp 11698 11762 1822
subst 11705 112 1 11763 1822
intro 11764
* 6 741
s 11766
= 169 11767
imp 11768 89
all 11769
imp 11770 89
* 1 11767
+ 11772 17
= 717 11773
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 11771 11778
imp 11779 89
= 1 512
refl 364
law 11782
subst 11781 364 5 11686 11783
subst 11780 5 364 11784 1822
mp 11698 11765 11785
subst 11685 364 5 11686 11786
mp 11087 1822 11787
intro 11788
mp 11618 11670 11789
intro 11790
dne 11791
intro 11792
intro 11793
gen 11794
gen 11795
mp 11400 11617 11796
intro 11797
intro 11798
mp 11419 1822 1822
intro 11800
intro 11801
mp 11421 1822 11802
intro 11803
dne 11804
mp 11419 11799 11805
intro 11806
mp 11415 1822 1822
intro 11808
intro 11809
mp 11421 1822 11810
intro 11811
dne 11812
mp 11415 11807 11813
intro 11814
mp 11422 11815 1822
mp 11616 1822 11816
intro 11817
gen 11818
mp 11424 11609 11819
intro 11820
dne 11821
mp 11403 1822 11822
intro 11823
gen 11824
mp 11379 11396 11825
intro 11826
dne 11827
mp 11377 1822 11828
intro 11829
gen 11830
mp 11317 11366 11831
intro 11832
dne 11833
intro 11834
= 25 168
imp 11836 89
all 11837
imp 11838 89
imp 186 108
imp 11839 11840
spec 124 193 11554
spec 11841 17 11842
spec 102 1 1822
mp 102 11843 11844
mp 423 11845 1822
mp 264 11835 11846
intro 11847
intro 11848
gen 11849
mp 11341 11365 11850
mp 11320 11328 11851
intro 11852
intro 11853
intro 11854
gen 11855
gen 11856
gen 11857
gen 11858
mp 664 11311 11859
intro 11860
+ 470 5
= 11862 364
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 616 11867
imp 11868 89
+ 470 17
= 11870 364
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 460 11875
imp 11876 89
= 665 1023
imp 11878 89
all 11879
imp 11880 89
* 1023 1
+ 11882 112
= 11883 512
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
imp 11881 11888
imp 11889 89
+ 11882 5
= 11891 512
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
imp 1027 11896
imp 11897 89
imp 11898 1655
imp 11890 11899
* 7223 1
+ 11901 17
= 11902 519
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
imp 11435 11907
imp 11908 89
+ 11901 5
= 11910 519
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 7227 11915
imp 11916 89
imp 11917 104
imp 11909 11918
all 11919
= 587 690
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 586 11925
imp 11926 89
= 289 690
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
imp 287 11932
imp 11933 89
imp 11934 104
imp 11927 11935
all 11936
all 11937
spec 606 127 1822
spec 11938 302 11939
spec 11920 5 11940
spec 11900 1 11941
imp 1036 11898
* 514 1
+ 11944 5
= 11945 519
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 518 11950
imp 11951 89
imp 528 11952
all 11953
= 690 318
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 307 11959
imp 11960 89
= 309 690
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 307 11966
imp 11967 89
imp 11961 11968
all 11969
all 11970
spec 611 127 1822
spec 11971 112 11972
spec 11954 17 11973
spec 11943 5 11974
mp 469 11975 1822
mp 11877 11942 11976
spec 11943 1 11974
mp 624 11978 1822
mp 11869 11977 11979
intro 11980
intro 11981
gen 11982
gen 11983
gen 11984
gen 11985
gen 11986
mp 631 11861 11987
intro 11988
mp 307 1822 1822
intro 11990
intro 11991
mp 324 1822 11992
intro 11993
dne 11994
mp 307 1822 11995
mp 322 1822 1822
intro 11997
intro 11998
mp 324 1822 11999
intro 12000
dne 12001
spec 11872 1 1822
* 428 5
+ 12004 17
= 12005 1
subst 2115 127 318 1822 2889
= 12005 42
= 470 461
spec 66 303 1822
spec 12009 1 12010
refl 309
law 12012
subst 12008 308 317 12011 12013
subst 12006 318 127 12007 12014
mp 310 12003 12015
intro 12016
mp 11874 1822 12017
intro 12018
gen 12019
mp 321 12002 12020
intro 12021
dne 12022
mp 313 11996 12023
intro 12024
intro 12025
gen 12026
gen 12027
gen 12028
gen 12029
mp 612 11989 12030
intro 12031
imp 573 89
all 12033
+ 568 17
= 569 12035
= 2876 4456
imp 12037 2569
spec 2881 17 2882
spec 12038 568 12039
+ 5133 127
= 12041 1
= 512 1
* 563 1
+ 12044 112
+ 5133 112
= 12045 12046
imp 264 1655
imp 121 12048
spec 214 5 1822
spec 12049 1 12050
= 665 563
imp 12052 89
all 12053
imp 12054 89
= 562 768
imp 12056 89
all 12057
imp 12058 89
+ 1415 112
= 12060 512
+ 12044 127
= 12062 512
imp 12063 204
imp 12061 12064
imp 12059 12065
= 1754 2853
imp 12067 89
all 12068
imp 12069 89
+ 1567 127
= 12071 519
* 768 1
+ 12073 364
= 12074 519
imp 12075 204
imp 12072 12076
imp 12070 12077
all 12078
= 2277 3093
imp 12080 89
all 12081
imp 12082 89
+ 3009 364
= 12084 690
* 2853 1
+ 12086 17
= 12087 690
imp 12088 204
imp 12085 12089
imp 12083 12090
all 12091
all 12092
= 562 3180
imp 12094 89
all 12095
imp 12096 89
+ 3094 112
= 12098 734
* 3093 1
+ 12100 17
= 12101 734
imp 12102 204
imp 12099 12103
imp 12097 12104
all 12105
all 12106
all 12107
all 2809
spec 581 364 1822
spec 12109 127 12110
spec 12108 17 12111
spec 12093 112 12112
spec 12079 1 12113
spec 12066 5 12114
mp 12055 12115 1822
mp 573 12116 1822
mp 570 12117 1822
mp 108 12051 12118
= 1754 768
imp 12120 89
all 12121
imp 12122 89
= 12041 512
= 12045 512
imp 12125 264
imp 12124 12126
imp 12123 12127
= 2277 2853
imp 12129 89
all 12130
imp 12131 89
+ 1567 364
= 12133 519
+ 12073 127
= 12135 519
imp 12136 204
imp 12134 12137
imp 12132 12138
all 12139
= 2854 3093
imp 12141 89
all 12142
imp 12143 89
+ 3009 512
= 12145 690
imp 12146 12089
imp 12144 12147
all 12148
all 12149
spec 12108 112 12111
spec 12150 17 12151
spec 12140 5 12152
spec 12128 1 12153
mp 567 12154 1822
mp 570 12155 1822
mp 573 12156 1822
mp 204 12119 12157
subst 1780 5 1 12158 3458
subst 2477 1 5 12159 2486
refl 12035
law 12161
subst 12047 5 1 12160 12162
= 1 12060
refl 572
law 12165
subst 12164 572 364 1822 12166
subst 12043 572 12035 12163 12167
subst 12042 364 12035 12168 1822
mp 12036 12040 12169
mp 2245 1822 12170
intro 12171
gen 12172
mp 12034 1822 12173
intro 12174
dne 12175
mp 37 1822 12176
intro 12177
gen 12178
mp 590 1822 12179
intro 12180
dne 12181
intro 12182
mp 598 1822 1822
intro 12184
intro 12185
mp 600 1822 12186
intro 12187
dne 12188
mp 598 12183 12189
intro 12190
mp 287 1822 1822
intro 12192
intro 12193
mp 600 1822 12194
intro 12195
dne 12196
mp 287 12191 12197
intro 12198
mp 601 12199 1822
intro 12200
mp 591 1822 1822
intro 12202
intro 12203
mp 593 1822 12204
intro 12205
dne 12206
mp 591 12201 12207
intro 12208
mp 586 1822 1822
intro 12210
intro 12211
mp 593 1822 12212
intro 12213
dne 12214
mp 586 12209 12215
intro 12216
mp 594 12217 1822
intro 12218
intro 12219
gen 12220
gen 12221
gen 12222
gen 12223
mp 607 12032 12224
intro 12225
s 12041
+ 12227 1
= 12228 12041
imp 12229 89
all 12230
imp 12231 89
spec 181 569 1822
+ 12060 1
= 12234 12041
imp 12235 89
all 12236
imp 12237 89
= 12228 12060
imp 12239 89
all 12240
imp 12241 89
+ 5490 364
s 12243
+ 12244 1
+ 8396 127
= 12245 12246
imp 12247 89
all 12248
imp 12249 89
+ 12246 1
= 12251 5
imp 12252 89
all 12253
imp 12254 89
= 12245 5
imp 12256 89
all 12257
imp 12258 89
imp 12255 12259
imp 12250 12260
* 2853 127
+ 12262 512
s 12263
+ 12264 1
= 12265 17
imp 12266 89
all 12267
imp 12268 89
= 12265 5
imp 12270 89
all 12271
imp 12272 89
imp 108 12273
imp 12269 12274
all 12275
s 569
spec 125 12277 1822
spec 12276 572 12278
spec 12261 569 12279
+ 5133 563
+ 12281 1
= 12282 12060
imp 12283 89
all 12284
imp 12285 89
= 12228 12281
imp 12287 89
all 12288
imp 12289 89
+ 5490 768
= 12245 12291
imp 12292 89
all 12293
imp 12294 89
+ 12291 1
= 12296 5
imp 12297 89
all 12298
imp 12299 89
imp 12300 12259
imp 12295 12301
+ 568 561
spec 12276 12303 12278
spec 12302 572 12304
+ 5133 561
+ 12306 1
= 12307 12281
imp 12308 89
all 12309
imp 12310 89
= 12228 12306
imp 12312 89
all 12313
imp 12314 89
+ 5490 563
= 12245 12316
imp 12317 89
all 12318
imp 12319 89
+ 12316 1
= 12321 5
imp 12322 89
all 12323
imp 12324 89
imp 12325 12259
imp 12320 12326
+ 568 283
spec 12276 12328 12278
spec 12327 12303 12329
= 12277 12328
= 12227 1
imp 12332 12259
spec 110 12277 1822
spec 12333 12328 12334
= 1 12306
addS 568 112
law 12337
refl 12328
law 12339
subst 12336 12328 12277 12338 12340
mp 12331 12335 12341
mp 12315 12330 12342
= 8384 5133
imp 12344 89
all 12345
imp 12346 89
+ 5490 1
= 12348 5490
imp 12349 89
all 12350
imp 12351 89
+ 5490 5
= 12321 12353
imp 12354 89
all 12355
imp 12356 89
imp 2949 12357
imp 12352 12358
+ 12262 1
= 12360 12262
imp 12361 89
all 12362
imp 12363 89
+ 12262 17
+ 12365 1
+ 12262 5
= 12366 12367
imp 12368 89
all 12369
imp 12370 89
imp 108 12371
imp 12364 12372
all 12373
+ 6556 1
= 12375 112
imp 12376 89
all 12377
imp 12378 89
+ 6556 17
+ 12380 1
= 12381 135
imp 12382 89
all 12383
imp 12384 89
imp 108 12385
imp 12379 12386
all 12387
all 12388
spec 144 568 1822
spec 12389 568 12390
spec 12374 283 12391
spec 12359 561 12392
spec 92 568 1822
mp 12347 12393 12394
mp 567 12395 1822
mp 12311 12343 12396
mp 12290 12305 12397
+ 1415 1
= 12399 12060
imp 12400 89
all 12401
imp 12402 89
= 12282 1415
imp 12404 89
all 12405
imp 12406 89
= 12296 8396
imp 12408 89
all 12409
imp 12410 89
= 8397 5
imp 12412 89
all 12413
imp 12414 89
imp 12415 12300
imp 12411 12416
+ 12262 2853
+ 12418 1
= 12419 17
imp 12420 89
all 12421
imp 12422 89
= 12419 5
imp 12424 89
all 12425
imp 12426 89
imp 108 12427
imp 12423 12428
all 12429
spec 125 12303 1822
spec 12430 571 12431
spec 12417 572 12432
* 563 168
+ 12434 1
= 12435 1415
imp 12436 89
all 12437
imp 12438 89
= 12282 12434
imp 12440 89
all 12441
imp 12442 89
* 768 283
= 12296 12444
imp 12445 89
all 12446
imp 12447 89
+ 12444 1
= 12449 5
imp 12450 89
all 12451
imp 12452 89
imp 12453 12300
imp 12448 12454
* 561 6
spec 12430 12456 12431
spec 12455 571 12457
= 12303 12456
= 12281 1
imp 12460 12300
spec 110 12303 1822
spec 12461 12456 12462
= 1 12434
mulS 561 5
law 12465
refl 12456
law 12467
subst 12464 12456 12303 12466 12468
mp 12459 12463 12469
mp 12443 12458 12470
= 12449 1567
imp 12472 89
all 12473
imp 12474 89
imp 2921 12475
imp 5489 12476
= 2854 2853
imp 12478 89
all 12479
imp 12480 89
* 2853 17
+ 12482 1
= 12483 3009
imp 12484 89
all 12485
imp 12486 89
imp 108 12487
imp 12481 12488
all 12489
= 6456 112
imp 12491 89
all 12492
imp 12493 89
* 3093 17
+ 12495 1
= 12496 148
imp 12497 89
all 12498
imp 12499 89
imp 108 12500
imp 12494 12501
all 12502
all 12503
spec 157 561 1822
spec 12504 561 12505
spec 12490 6 12506
spec 12477 1 12507
mp 5485 12508 5523
mp 186 12509 1822
mp 12439 12471 12510
mp 12407 12433 12511
= 572 572
spec 12401 17 1822
mp 12513 12514 12166
intro 12515
mp 12403 12512 12516
mp 12286 12398 12517
mp 12242 12280 12518
= 572 569
= 12060 1
imp 12521 12255
spec 110 572 1822
spec 12522 569 12523
= 1 12041
refl 569
law 12526
subst 12525 569 364 1822 12527
subst 12521 364 569 12528 1822
mp 12520 12524 12529
mp 12238 12519 12530
mp 12232 12233 12531
intro 12532
imp 204 89
spec 559 1 1822
spec 558 5 12535
mp 12534 12536 1822
mp 186 12533 12537
intro 12538
dne 12539
intro 12540
intro 12541
intro 12542
gen 12543
gen 12544
gen 12545
gen 12546
gen 12547
gen 12548
mp 582 12226 12549
intro 12550
imp 2477 89
spec 210 1 1822
spec 209 5 12553
imp 272 264
spec 206 5 1822
spec 12555 1 12556
mp 200 12557 1822
mp 204 12554 12558
imp 1655 121
spec 110 5 1822
spec 12560 1 12561
subst 2477 1 5 1822 2486
mp 104 12562 12563
mp 108 1822 12564
intro 12565
mp 12552 12559 12566
intro 12567
gen 12568
gen 12569
mp 560 12551 12570
intro 12571
+ 5 317
= 12573 127
spec 11549 317 1822
* 5 428
+ 17 12576
= 12577 1
= 25 42
spec 15 5 1822
spec 12579 317 12580
subst 12578 318 127 12007 12581
mp 12574 12575 12582
intro 12583
mp 11551 1822 12584
intro 12585
gen 12586
mp 321 12002 12587
intro 12588
dne 12589
intro 12590
gen 12591
gen 12592
gen 12593
gen 12594
mp 557 12572 12595
intro 12596
s 2833
* 12598 1
* 1023 17
s 12600
= 12599 12601
imp 12602 89
all 12603
imp 12604 89
imp 1673 12605
all 12606
imp 12607 89
all 12608
imp 204 368
imp 229 12610
all 12611
* 6 512
s 12613
* 12614 1
* 6154 17
s 12616
= 12615 12617
imp 12618 89
all 12619
imp 12620 89
imp 423 12621
all 12622
imp 12623 89
all 12624
imp 12625 89
imp 12612 12626
imp 359 12627
spec 442 17 1822
spec 12628 5 12629
mp 493 12630 1822
mp 500 12631 1822
+ 1028 112
= 5 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 11881 12638
imp 12639 89
imp 699 11087
imp 683 12641
all 12642
all 12643
imp 12644 89
imp 12640 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
s 12004
* 427 364
+ 12652 17
* 12651 12653
+ 364 12654
= 12655 462
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 460 12660
imp 12661 89
* 7223 112
s 12663
* 7222 519
+ 12665 127
* 12664 12666
+ 519 12667
= 12668 521
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
imp 518 12673
imp 12674 89
imp 528 12675
imp 511 12676
all 12677
all 12678
imp 12679 89
imp 12662 12680
imp 12681 89
s 308
* 302 127
+ 12684 5
* 12683 12685
+ 127 12686
spec 12648 12687 1822
= 25 427
imp 12689 89
all 12690
imp 12691 89
imp 121 6386
spec 175 5 1822
spec 12693 302 12694
= 128 427
imp 12696 89
all 12697
imp 12698 89
= 25 127
imp 12700 89
all 12701
imp 12702 89
imp 7142 121
imp 2745 12704
= 128 17
imp 12706 89
all 12707
imp 12708 89
imp 108 635
imp 12709 12710
all 12711
spec 125 5 1822
spec 12712 112 12713
spec 12705 302 12714
mp 12703 12715 1822
+ 6056 1
= 12717 427
imp 12718 89
all 12719
imp 12720 89
= 128 6056
imp 12722 89
all 12723
imp 12724 89
= 2002 992
imp 12726 89
all 12727
imp 12728 89
+ 992 1
= 12730 5
imp 12731 89
all 12732
imp 12733 89
imp 12734 7142
imp 12729 12735
= 2750 17
imp 12737 89
all 12738
imp 12739 89
imp 108 2754
imp 12740 12741
all 12742
spec 125 112 1822
spec 12743 5617 12744
spec 12736 302 12745
= 112 5617
imp 2271 7142
spec 110 112 1822
spec 12748 5617 12749
= 1 6056
spec 56 112 1822
refl 5617
law 12753
subst 12751 5617 112 12752 12754
mp 12747 12750 12755
mp 12725 12746 12756
= 12730 568
imp 12758 89
all 12759
imp 12760 89
imp 7142 12761
imp 2704 12762
= 216 563
imp 12764 89
all 12765
imp 12766 89
+ 5219 1
= 12768 1415
imp 12769 89
all 12770
imp 12771 89
imp 108 12772
imp 12767 12773
all 12774
= 12768 148
imp 12776 89
all 12777
imp 12778 89
imp 108 12779
imp 493 12780
all 12781
all 12782
spec 157 51 1822
spec 12783 168 12784
spec 12775 112 12785
spec 12763 112 12786
spec 220 17 1822
mp 2700 12787 12788
mp 7245 12789 7247
mp 12721 12757 12790
mp 12699 12716 12791
mp 12692 12695 12792
mp 460 1822 12793
* 1 12685
+ 12795 127
* 12796 303
+ 12797 5
= 12687 12798
spec 12657 12796 1822
s 470
* 12801 12653
+ 364 12802
* 1 12653
+ 12804 364
* 12805 428
+ 12806 17
= 12803 12807
s 11882
* 1022 512
+ 12810 5
* 12809 12811
+ 512 12812
* 1 12811
+ 12814 512
* 12815 1023
+ 12816 5
= 12813 12817
all 12818
s 11901
* 7222 17
+ 12821 5
* 12820 12822
+ 17 12823
* 1 12822
+ 12825 17
* 12826 7223
+ 12827 5
= 12824 12828
all 12829
all 12830
spec 455 302 1822
spec 12831 127 12832
spec 12819 5 12833
spec 12808 1 12834
mp 12799 12800 12835
intro 12836
mp 12659 12794 12837
intro 12838
mp 12662 1822 12839
= 11944 12667
imp 12841 89
all 12842
imp 12843 89
* 6718 1
= 12845 5
imp 12846 89
all 12847
imp 12848 89
+ 690 5
= 12850 6755
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
imp 6754 12855
imp 12856 89
imp 12849 12857
imp 6762 12858
+ 12810 112
* 12601 12860
= 169 6764
imp 12862 89
all 12863
imp 12864 89
+ 6769 17
= 734 12866
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
imp 12865 12871
imp 12872 89
* 6764 1
= 12874 5
imp 12875 89
all 12876
imp 12877 89
+ 734 5
= 12879 12866
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
imp 12865 12884
imp 12885 89
imp 12878 12886
imp 12873 12887
all 12888
= 169 11203
imp 12890 89
all 12891
imp 12892 89
+ 11208 17
= 741 12894
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 12893 12899
imp 12900 89
* 11203 1
= 12902 5
imp 12903 89
all 12904
imp 12905 89
= 8279 12894
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 12893 12911
imp 12912 89
imp 12906 12913
imp 12901 12914
all 12915
all 12916
= 717 462
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 460 12922
imp 12923 89
= 8293 462
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 460 12929
imp 12930 89
imp 474 12931
imp 12924 12932
all 12933
all 12934
all 12935
spec 488 512 1822
spec 12936 364 12937
spec 12917 5 12938
spec 12889 1 12939
spec 12859 12861 12940
mp 528 12941 1822
= 11944 12664
imp 12943 89
all 12944
imp 12945 89
* 800 127
s 12947
= 12845 12948
imp 12949 89
all 12950
imp 12951 89
* 12948 5
= 12845 12953
imp 12954 89
all 12955
imp 12956 89
imp 12952 12957
= 12874 17
imp 12959 89
all 12960
imp 12961 89
= 12874 69
imp 12963 89
all 12964
imp 12965 89
imp 12962 12966
all 12967
spec 249 12598 1822
spec 12968 12601 12969
spec 12958 12860 12970
* 6 519
s 12972
* 12973 1
= 12974 12948
imp 12975 89
all 12976
imp 12977 89
imp 1785 12978
spec 12979 5 1822
mp 511 12980 1822
mp 12946 12971 12981
mp 12844 12942 12982
intro 12983
intro 12984
gen 12985
gen 12986
mp 12679 12840 12987
intro 12988
mp 12682 12688 12989
intro 12990
mp 12650 1822 12991
intro 12992
gen 12993
mp 12609 12632 12994
intro 12995
dne 12996
intro 12997
intro 12998
intro 12999
gen 13000
gen 13001
gen 13002
gen 13003
mp 552 12597 13004
intro 13005
mp 460 1822 1822
intro 13007
intro 13008
mp 468 1822 13009
intro 13010
dne 13011
mp 460 1822 13012
mp 466 1822 1822
intro 13014
intro 13015
mp 468 1822 13016
intro 13017
dne 13018
+ 512 17
= 13020 12633
imp 13021 89
all 13022
imp 13023 89
= 11882 17
imp 13025 89
all 13026
+ 519 112
+ 7228 127
= 13028 13029
imp 13030 89
all 13031
imp 13032 89
* 8 1023
+ 13034 112
= 13020 13035
spec 13031 8 1822
* 18 7223
+ 13038 127
= 4456 13039
* 5 1023
+ 13041 112
= 1 519
refl 512
law 13044
subst 13043 512 13042 1822 13045
* 17 7223
+ 13047 127
+ 13048 1
= 13049 13039
* 7223 5
= 1 13051
refl 11882
law 13053
subst 13052 11882 17 1822 13054
subst 1729 17 11882 13055 2196
+ 13048 13051
= 13057 1
* 127 364
* 1 13059
* 5 13059
+ 1168 112
+ 13061 13062
+ 5 13063
+ 2950 13064
+ 13060 13065
+ 1 13066
= 1 13039
= 13039 1
+ 13061 1168
+ 5 13070
+ 2950 13071
+ 13060 13072
+ 1 13073
+ 13074 112
* 364 512
* 5 13076
* 17 13076
+ 13078 5010
+ 17 13079
+ 1321 13080
+ 13077 13081
+ 5 13082
+ 13083 127
= 13084 1
+ 13073 112
+ 1 13086
+ 13082 127
+ 5 13088
= 13089 8
= 13088 1
+ 13072 112
+ 13060 13092
+ 13081 127
+ 13077 13094
+ 13077 1
= 13095 13096
= 13094 1
+ 13071 112
+ 2950 13099
+ 13080 127
+ 1321 13101
+ 1321 1
= 13102 13103
= 13101 1
+ 13070 112
+ 5 13106
+ 13079 127
+ 17 13108
= 13109 25
+ 13079 1
+ 5010 1
+ 13078 13112
= 13111 13113
* 512 519
* 112 13115
+ 13116 5
+ 13117 1
+ 13116 8
= 13118 13119
all 13120
spec 23 13061 1822
spec 13121 1168 13122
spec 13114 112 13123
refl 13107
law 13125
subst 13110 13106 13063 13124 13126
+ 13080 1
+ 17 13111
= 13128 13129
+ 112 8
= 159 13131
all 13132
spec 23 5 1822
spec 13133 13070 13134
spec 13130 112 13135
subst 13105 13107 13064 13127 13136
refl 13100
law 13138
subst 13104 13099 13064 13137 13139
+ 13081 1
+ 1321 13128
= 13141 13142
+ 1095 5
+ 13144 1
+ 1095 8
= 13145 13146
all 13147
spec 23 2950 1822
spec 13148 13071 13149
spec 13143 112 13150
subst 13098 13100 13065 13140 13151
refl 13093
law 13153
subst 13097 13092 13065 13152 13154
+ 13082 1
+ 13077 13141
= 13156 13157
* 17 13115
+ 13159 5
+ 13160 1
+ 13159 8
= 13161 13162
all 13163
spec 23 13060 1822
spec 13164 13072 13165
spec 13158 112 13166
subst 13091 13093 13066 13155 13167
refl 13087
law 13169
subst 13090 13086 13066 13168 13170
+ 13083 1
+ 5 13156
= 13172 13173
spec 22 13073 10614
spec 13174 112 13175
subst 13085 13087 13067 13171 13176
= 13039 2876
= 13038 1
+ 13059 364
+ 51 13180
* 13 13181
+ 5 17
+ 13076 512
+ 51 13184
* 13183 13185
= 13186 1
+ 13060 2950
+ 1 13188
+ 13189 13071
+ 13077 1321
+ 5 13191
+ 13192 13080
= 13193 1
+ 13188 13071
+ 1 13195
+ 13191 13080
+ 5 13197
= 13198 8
+ 13191 1
+ 13077 13103
= 13200 13201
spec 13164 2950 13165
spec 13202 13071 13203
refl 13196
law 13205
subst 13199 13195 13073 13204 13206
+ 13192 1
+ 5 13200
= 13208 13209
spec 22 13188 10614
spec 13210 13071 13211
subst 13194 13196 13074 13207 13212
* 1 13181
* 5 13181
+ 13214 13215
* 5 13185
* 17 13185
+ 13217 13218
= 13219 1
+ 13189 13215
+ 13192 13218
= 13222 13208
= 13218 1
* 5 51
* 5 13180
+ 13225 13226
* 17 51
* 17 13184
+ 13228 13229
= 13230 1
+ 5 13226
+ 17 13229
= 13233 25
+ 13076 1
* 17 13235
+ 13078 70
= 13236 13237
* 112 8
+ 148 238
= 13239 13240
all 13241
spec 74 5 1822
spec 13242 13059 13243
spec 13238 364 13244
refl 13232
law 13246
subst 13234 13226 13070 13245 13247
+ 1 13229
= 13230 13249
refl 13227
law 13251
subst 13250 13225 5 4161 13252
subst 13231 13232 13071 13248 13253
* 17 216
+ 13228 70
= 13255 13256
spec 13242 51 13243
spec 13257 13180 13258
subst 13224 13227 13071 13254 13259
refl 13221
law 13261
subst 13223 13215 13071 13260 13262
+ 1 13218
= 13219 13264
= 13217 1
* 1 13180
+ 52 13267
* 5 13184
+ 13225 13269
= 13270 1
+ 1 13267
+ 5 13269
= 13273 8
* 5 13235
+ 13077 59
= 13275 13276
spec 74 1 1822
spec 73 13059 13278
spec 13277 364 13279
refl 13272
law 13281
subst 13274 13267 13188 13280 13282
+ 1 13269
= 13270 13284
spec 53 1 1822
refl 13268
law 13287
subst 13285 52 1 13286 13288
subst 13271 13272 13189 13283 13289
* 5 216
+ 13225 59
= 13291 13292
spec 73 51 13278
spec 13293 13180 13294
subst 13266 13268 13189 13290 13295
refl 13216
law 13297
subst 13265 13214 13189 13296 13298
subst 13220 13221 13190 13263 13299
* 13183 1
+ 59 70
= 13301 13302
spec 80 1 1822
spec 79 5 13304
spec 13303 13181 13305
subst 13187 13216 13190 13300 13306
subst 13187 13190 13074 13213 13307
* 13 1023
* 13183 7223
= 13310 13301
= 7223 1
+ 13180 51
+ 13184 51
= 13314 1
+ 51 364
+ 13059 13316
+ 13076 216
+ 51 13235
= 13318 13319
+ 13115 8
+ 13115 1
+ 5 13322
= 13321 13323
all 13324
spec 34 13059 1822
spec 13325 51 13326
spec 13320 364 13327
+ 13059 4499
+ 512 51
+ 13076 13330
= 13331 13235
+ 1 512
= 2750 13333
spec 15 364 1822
spec 13334 51 13335
refl 13329
law 13337
subst 13332 4499 13316 13336 13338
+ 13184 1
+ 13076 2750
= 13340 13341
+ 13115 5
+ 13343 1
= 13344 13321
all 13345
spec 23 13059 1822
spec 13346 364 13347
spec 13342 51 13348
subst 13315 13329 13317 13339 13349
subst 13315 13317 13181 13328 13350
s 13180
= 1 13314
+ 13180 0
s 13354
+ 13184 0
s 13356
= 13357 193
add0 13180
law 13359
refl 13355
law 13361
subst 13358 13354 13180 13360 13362
addS 13180 0
law 13364
subst 13315 13355 13352 13363 13365
refl 13313
law 13367
subst 13353 13313 13352 13366 13368
= 7223 193
= 7222 1
* 4485 364
* 13316 512
= 13373 1
+ 364 13059
spec 13334 13059 13335
+ 992 13059
+ 9290 13076
+ 1 13076
= 13378 13379
spec 56 364 1822
refl 13377
law 13382
subst 13380 992 364 13381 13383
* 13316 1
+ 55 3514
= 13385 13386
spec 8342 127 8343
spec 13387 364 13388
subst 13374 13377 13375 13384 13389
subst 13374 13375 13180 13376 13390
= 7222 2008
= 563 1
= 1 4499
= 4499 1
+ 127 0
s 13396
= 4072 193
add0 127
law 13399
refl 13397
law 13401
subst 13398 13396 127 13400 13402
addS 127 0
law 13404
subst 13395 13397 561 13403 13405
refl 4497
law 13407
subst 13394 4497 561 13406 13408
subst 13393 4497 4485 4502 13409
refl 1022
law 13411
subst 13392 561 4485 13410 13412
subst 13371 13372 13180 13391 13413
refl 1023
law 13415
subst 13370 1022 13180 13414 13416
subst 13312 13352 13313 13369 13417
subst 13312 13313 13181 13351 13418
refl 13309
law 13420
subst 13311 1023 13181 13419 13421
= 13038 7228
spec 12579 1 12580
refl 13034
law 13425
subst 13423 8 13 13424 13426
subst 13179 13309 13182 13422 13427
subst 13179 13182 13074 13308 13428
refl 13035
law 13430
subst 13178 13034 13074 13429 13431
subst 13069 13075 13067 13177 13432
subst 13068 13035 13067 13433 13431
+ 13064 13189
+ 5010 127
+ 13078 13436
+ 17 13437
+ 13438 13192
= 13439 1
+ 2950 13063
+ 13060 13441
+ 1 13442
+ 5 13443
+ 1321 13437
+ 13077 13445
+ 5 13446
+ 17 13447
= 13448 1
+ 5 13442
+ 1 13450
+ 17 13446
+ 5 13452
= 13453 8
= 13452 1
+ 5 13441
+ 13060 13456
+ 17 13445
+ 13077 13458
= 13459 13096
+ 17 13103
+ 1321 25
= 13461 13462
+ 5 113
= 13131 13464
all 13465
spec 34 5 1822
spec 13466 2950 13467
spec 13463 13063 13468
refl 13457
law 13470
subst 13460 13456 13065 13469 13471
+ 17 13096
+ 13077 25
= 13473 13474
spec 13466 13060 13467
spec 13475 13441 13476
subst 13455 13457 13066 13472 13477
refl 13451
law 13479
subst 13454 13450 13066 13478 13480
spec 13466 1 13467
spec 32 13442 13482
subst 13449 13451 13067 13481 13483
+ 13063 13189
+ 5 13485
+ 13437 13192
+ 17 13487
= 13488 25
= 13487 1
+ 2950 13062
+ 13060 13491
+ 1 13492
+ 13061 13493
+ 1321 13436
+ 13077 13495
+ 5 13496
+ 13078 13497
= 13498 1
+ 13061 13492
+ 1 13500
+ 13078 13496
+ 5 13502
= 13503 8
= 13502 1
+ 13061 13491
+ 13060 13506
+ 13078 13495
+ 13077 13508
= 13509 13096
+ 13078 13103
+ 13078 1
+ 1321 13512
= 13511 13513
+ 13116 1
+ 5 13515
= 13119 13516
all 13517
spec 34 13061 1822
spec 13518 2950 13519
spec 13514 13062 13520
refl 13507
law 13522
subst 13510 13506 13441 13521 13523
+ 13078 13096
+ 13077 13512
= 13525 13526
spec 13518 13060 13519
spec 13527 13491 13528
subst 13505 13507 13442 13524 13529
refl 13501
law 13531
subst 13504 13500 13442 13530 13532
+ 13078 8
+ 5 13512
= 13534 13535
spec 13518 1 13519
spec 13536 13492 13537
subst 13499 13501 13443 13533 13538
+ 13062 13189
+ 13061 13540
+ 13436 13192
+ 13078 13542
= 13543 13512
= 13542 1
+ 2950 112
+ 13060 13546
+ 1 13547
+ 1168 13548
+ 1321 127
+ 13077 13550
+ 5 13551
+ 5010 13552
= 13553 1
+ 1168 13547
+ 1 13555
+ 5010 13551
+ 5 13557
= 13558 8
= 13557 1
+ 1168 13546
+ 13060 13561
+ 5010 13550
+ 13077 13563
= 13564 13096
+ 5010 13103
+ 1321 13112
= 13566 13567
+ 5768 8
+ 5768 1
+ 5 13570
= 13569 13571
all 13572
spec 34 1168 1822
spec 13573 2950 13574
spec 13568 112 13575
refl 13562
law 13577
subst 13565 13561 13491 13576 13578
+ 5010 13096
+ 13077 13112
= 13580 13581
spec 13573 13060 13574
spec 13582 13546 13583
subst 13560 13562 13492 13579 13584
refl 13556
law 13586
subst 13559 13555 13492 13585 13587
+ 5010 8
+ 5 13112
= 13589 13590
spec 13573 1 13574
spec 13591 13547 13592
subst 13554 13556 13493 13588 13593
+ 112 13189
+ 1168 13595
+ 127 13192
+ 5010 13597
= 13598 13112
= 13597 1
+ 112 13188
+ 1 13601
+ 127 13191
+ 5 13603
= 13604 8
= 13603 1
+ 112 2950
+ 13060 13607
+ 127 1321
+ 13077 13609
= 13610 13096
= 128 2876
spec 15 112 1822
spec 13612 2950 13613
refl 13608
law 13615
subst 13611 13607 13546 13614 13616
+ 127 13096
+ 13077 128
= 13618 13619
+ 364 8
+ 5 2002
= 13621 13622
all 13623
spec 34 112 1822
spec 13624 13060 13625
spec 13620 2950 13626
subst 13606 13608 13547 13617 13627
refl 13602
law 13629
subst 13605 13601 13547 13628 13630
spec 13624 1 13625
spec 4492 13188 13632
subst 13600 13602 13548 13631 13633
refl 13596
law 13635
subst 13599 13595 13548 13634 13636
+ 13436 1
+ 5010 128
= 13638 13639
+ 5768 5
+ 13641 1
= 13642 13569
all 13643
spec 23 1168 1822
spec 13644 112 13645
spec 13640 13189 13646
subst 13545 13596 13549 13637 13647
subst 13545 13549 13493 13594 13648
refl 13541
law 13650
subst 13544 13540 13493 13649 13651
+ 13437 1
+ 13078 13638
= 13653 13654
spec 13121 13062 13122
spec 13655 13189 13656
subst 13490 13541 13494 13652 13657
subst 13490 13494 13443 13539 13658
refl 13486
law 13660
subst 13489 13485 13443 13659 13661
+ 13438 1
+ 17 13653
= 13663 13664
spec 13133 13063 13134
spec 13665 13189 13666
subst 13440 13486 13444 13662 13667
subst 13440 13444 13067 13484 13668
+ 13064 11882
+ 13438 13051
= 13671 13663
= 13051 1
* 13181 1
* 13185 5
= 13675 1
* 13180 1
+ 55 13677
* 13184 5
+ 1149 13679
= 13680 1
+ 1 13677
+ 5 13679
= 13683 8
= 13679 1
* 13059 1
+ 13686 3514
* 13076 5
+ 13688 2288
= 13689 1
+ 13060 3514
+ 13077 2288
= 13692 13096
spec 2009 1 2010
refl 13691
law 13695
subst 13693 3514 2950 13694 13696
+ 1 2288
= 13689 13698
= 13688 1
* 127 2950
* 364 1321
= 13702 1
* 3401 364
* 1168 1
* 5 3514
= 13705 13706
spec 85 127 4363
spec 13707 364 13708
* 2236 364
* 2265 512
= 13711 2008
= 3514 2950
spec 66 127 1822
spec 13713 1 13714
refl 13710
law 13716
subst 13712 2236 3401 13715 13717
= 1 13711
* 2288 1
* 512 59
= 13720 13721
all 13722
spec 86 127 1822
spec 13723 1 13724
spec 4379 364 13725
subst 13719 13710 13701 13726 13717
subst 13703 13710 13704 13718 13727
subst 13703 13704 13060 13709 13728
* 127 3514
* 364 2288
= 13731 3514
refl 13730
law 13733
subst 13732 3514 2950 13694 13734
* 13076 1
* 364 1786
= 13736 13737
spec 13723 364 13724
spec 13738 1 13739
subst 13700 13730 13701 13735 13740
subst 13700 13701 13060 13729 13741
refl 13687
law 13743
subst 13699 13686 13060 13742 13744
subst 13690 13691 13188 13697 13745
* 13184 1
+ 13736 1786
= 13747 13748
* 13343 1
* 13115 1
+ 13751 59
= 13750 13752
all 13753
spec 80 13059 1822
spec 13754 364 13755
spec 13749 1 13756
subst 13685 13687 13188 13746 13757
refl 13682
law 13759
subst 13684 13677 13188 13758 13760
+ 1 13679
= 13680 13762
spec 56 1 1822
refl 13678
law 13765
subst 13763 55 1 13764 13766
subst 13681 13682 13189 13761 13767
* 13185 1
+ 55 13747
= 13769 13770
spec 8342 13180 8343
spec 13771 1 13772
subst 13676 13678 13189 13768 13773
= 13051 64
subst 13775 1023 13181 13419 13054
subst 13673 13674 13189 13774 13776
refl 13670
law 13778
subst 13672 11882 13189 13777 13779
+ 1 13051
= 13057 13781
= 13048 1
= 13048 2876
= 13047 1
= 13047 70
refl 13041
law 13787
subst 13786 1023 13181 13419 13788
subst 13785 13215 13071 13260 13789
refl 13042
law 13791
subst 13784 13041 13071 13790 13792
subst 13783 13099 13064 13137 13793
+ 13042 11882
refl 13795
law 13796
subst 13782 13042 13064 13794 13797
subst 13058 13670 13435 13780 13798
subst 13058 13435 13067 13669 13799
subst 13058 13067 13035 13434 13800
subst 13050 11882 17 13056 13801
subst 13040 13042 512 13046 13802
mp 13036 13037 13803
intro 13804
mp 13033 1822 13805
intro 13806
gen 13807
mp 13027 1822 13808
intro 13809
dne 13810
mp 13024 1822 13811
intro 13812
gen 13813
mp 465 13019 13814
intro 13815
dne 13816
mp 479 13013 13817
intro 13818
intro 13819
intro 13820
gen 13821
gen 13822
gen 13823
gen 13824
gen 13825
mp 489 13006 13826
intro 13827
* 666 1639
+ 112 13829
= 13830 1
* 1 6978
* 17 112
* 1 13833
* 112 112
* 17 13835
* 1 13836
+ 17 13833
+ 5 13838
+ 13837 13839
+ 13834 13840
+ 13832 13841
+ 64 13842
* 5 1639
+ 13844 112
* 13845 561
+ 13846 17
= 1 13847
= 13847 1
+ 13837 13838
+ 13834 13850
+ 13832 13851
+ 64 13852
+ 13853 5
* 5 17
* 5 5907
* 112 127
* 5 13857
* 127 127
* 112 13859
* 5 13860
+ 112 13857
+ 13861 13862
+ 13858 13863
+ 13856 13864
+ 13855 13865
+ 13866 17
= 13867 1
+ 13852 5
+ 64 13869
+ 13865 17
+ 13855 13871
+ 13855 1
= 13872 13873
= 13871 1
+ 13851 5
+ 13832 13876
+ 13864 17
+ 13856 13878
+ 13856 1
= 13879 13880
= 13878 1
+ 13850 5
+ 13834 13883
+ 13863 17
+ 13858 13885
+ 13858 1
= 13886 13887
= 13885 1
+ 13838 5
+ 13837 13890
+ 13862 17
+ 13861 13892
+ 13861 1
= 13893 13894
= 13892 1
+ 5 13833
+ 17 13897
+ 112 25
+ 17 113
= 13899 13900
spec 4493 5 4494
spec 13901 13833 13902
+ 13833 5
+ 17 13904
+ 13857 17
+ 112 13906
= 13907 113
+ 13857 1
+ 1 13857
= 13909 13910
spec 15 13833 1822
spec 13911 5 13912
refl 13905
law 13914
subst 13908 13904 13897 13913 13915
+ 13862 1
+ 112 13909
= 13917 13918
spec 4512 13833 4513
spec 13919 5 13920
subst 13896 13905 13898 13916 13921
subst 13896 13898 13839 13903 13922
refl 13891
law 13924
subst 13895 13890 13839 13923 13925
+ 13863 1
+ 13861 13917
= 13927 13928
* 364 364
* 127 13930
* 17 13931
+ 13932 5
+ 13933 1
+ 13932 8
= 13934 13935
all 13936
spec 23 13837 1822
spec 13937 13838 13938
spec 13929 5 13939
subst 13889 13891 13840 13926 13940
refl 13884
law 13942
subst 13888 13883 13840 13941 13943
+ 13864 1
+ 13858 13927
= 13945 13946
* 17 13059
+ 13948 5
+ 13949 1
+ 13948 8
= 13950 13951
all 13952
spec 23 13834 1822
spec 13953 13850 13954
spec 13947 5 13955
subst 13882 13884 13841 13944 13956
refl 13877
law 13958
subst 13881 13876 13841 13957 13959
+ 13865 1
+ 13856 13945
= 13961 13962
* 17 1282
+ 13964 5
+ 13965 1
+ 13964 8
= 13966 13967
all 13968
spec 23 13832 1822
spec 13969 13851 13970
spec 13963 5 13971
subst 13875 13877 13842 13960 13972
refl 13870
law 13974
subst 13874 13869 13842 13973 13975
+ 13866 1
+ 13855 13961
= 13977 13978
+ 13904 1
+ 13833 8
= 13980 13981
all 13982
spec 23 64 1822
spec 13983 13852 13984
spec 13979 5 13985
subst 13868 13870 13843 13976 13986
= 13847 42
= 13846 1
+ 13834 17
+ 64 13990
* 13991 4432
+ 13858 112
+ 13855 13993
* 13994 4485
= 13995 1
+ 64 13832
+ 13997 13851
+ 13855 13856
+ 13999 1
+ 13855 13880
= 14000 14001
spec 13983 13832 13984
spec 14002 13851 14003
* 64 4432
* 13990 4432
+ 14005 14006
* 13855 4485
* 13993 4485
+ 14008 14009
= 14010 1
+ 13997 14006
+ 13999 14009
= 14013 14000
= 14009 1
+ 13834 13837
+ 14016 13838
+ 13858 13861
+ 14018 1
+ 13858 13894
= 14019 14020
spec 13953 13837 13954
spec 14021 13838 14022
* 13834 4432
* 17 4432
+ 14024 14025
* 13858 4485
* 112 4485
+ 14027 14028
= 14029 1
+ 14016 14025
+ 14018 14028
= 14032 14019
= 14028 1
+ 13228 13833
* 112 51
+ 14036 13857
= 14037 13910
spec 53 17 1822
refl 14035
law 14040
subst 14038 13228 17 14039 14041
* 112 216
+ 14036 238
= 14043 14044
* 127 8
+ 1648 2236
= 14046 14047
all 14048
spec 74 17 1822
spec 14049 51 14050
spec 14045 112 14051
subst 14034 14035 13838 14042 14052
refl 14031
law 14054
subst 14033 14025 13838 14053 14055
+ 1 14028
= 14029 14057
= 14027 1
* 13834 51
* 13834 112
+ 14060 14061
* 13858 51
* 13858 127
+ 14063 14064
= 14065 1
+ 13834 14061
+ 13858 14064
= 14068 13887
= 14064 1
* 13833 112
* 1 14071
* 13857 127
* 5 14073
= 14074 59
* 13857 1
* 112 2236
= 14076 14077
all 4376
spec 86 17 1822
spec 14079 112 14080
spec 14078 112 14081
refl 14072
law 14083
subst 14075 14071 13836 14082 14084
* 13858 1
* 5 14076
= 14086 14087
spec 85 13833 4363
spec 14088 112 14089
subst 14070 14072 13837 14085 14090
refl 14067
law 14092
subst 14069 14061 13837 14091 14093
+ 1 14064
= 14065 14095
spec 53 13834 1822
refl 14062
law 14098
subst 14096 14060 13834 14097 14099
subst 14066 14067 14016 14094 14100
* 13858 216
+ 14063 14086
= 14102 14103
* 13948 8
* 13948 5
* 13948 1
+ 14106 14107
= 14105 14108
all 14109
spec 74 13834 1822
spec 14110 51 14111
spec 14104 112 14112
subst 14059 14062 14016 14101 14113
refl 14026
law 14115
subst 14058 14024 14016 14114 14116
subst 14030 14031 14017 14056 14117
* 13993 1
+ 14086 238
= 14119 14120
* 13949 1
+ 14107 59
= 14122 14123
all 14124
spec 80 13834 1822
spec 14125 17 14126
spec 14121 4432 14127
subst 14015 14026 14017 14118 14128
subst 14015 14017 13851 14023 14129
refl 14012
law 14131
subst 14014 14006 13851 14130 14132
+ 1 14009
= 14010 14134
= 14008 1
* 64 51
* 64 112
+ 14137 14138
* 13855 51
* 13855 127
+ 14140 14141
= 14142 1
+ 64 14138
+ 13855 14141
= 14145 13873
* 13855 1
* 5 70
= 14147 14148
spec 85 5 4363
spec 14149 112 14150
refl 14144
law 14152
subst 14146 14138 13832 14151 14153
+ 1 14141
= 14142 14155
spec 53 64 1822
refl 14139
law 14158
subst 14156 14137 64 14157 14159
subst 14143 14144 13997 14154 14160
* 13855 216
+ 14140 14147
= 14162 14163
* 13833 8
* 13833 5
* 13833 1
+ 14166 14167
= 14165 14168
all 14169
spec 74 64 1822
spec 14170 51 14171
spec 14164 112 14172
subst 14136 14139 13997 14161 14173
refl 14007
law 14175
subst 14135 14005 13997 14174 14176
subst 14011 14012 13998 14133 14177
* 13994 1
+ 14147 14119
= 14179 14180
* 13904 1
+ 14167 59
= 14182 14183
all 14184
spec 80 64 1822
spec 14185 13990 14186
spec 14181 4432 14187
subst 13996 14007 13998 14178 14188
subst 13996 13998 13853 14004 14189
* 13991 283
* 13994 561
= 14192 14179
= 561 1
spec 13612 51 13613
= 1 4497
= 4497 1
= 13397 193
add0 112
law 14199
refl 4464
law 14201
subst 14198 4194 112 14200 14202
addS 112 0
law 14204
subst 14197 4464 283 14203 14205
refl 4460
law 14207
subst 14196 4460 283 14206 14208
subst 14194 4460 4432 14195 14209
refl 14191
law 14211
subst 14193 283 4432 14210 14212
* 1 561
= 13846 14214
= 13845 1
+ 64 13834
+ 14217 17
+ 13855 13858
+ 14219 1
+ 13855 13887
= 14220 14221
spec 13983 13834 13984
spec 14222 17 14223
= 13845 4456
= 13844 1
* 1 13897
* 5 25
+ 13855 59
= 14228 14229
spec 73 5 13278
spec 14230 13833 14231
= 13844 59
= 1639 1
= 1639 42
spec 4367 17 4368
refl 445
law 14237
subst 14235 348 13833 14236 14238
subst 14234 13904 13897 13913 14239
refl 448
law 14241
subst 14233 445 13897 14240 14242
subst 14226 14227 14217 14232 14243
refl 449
law 14245
subst 14225 448 14217 14244 14246
subst 14216 14218 13991 14224 14247
refl 450
law 14249
subst 14215 449 13991 14248 14250
subst 13989 14191 13992 14213 14251
subst 13989 13992 13853 14190 14252
refl 451
law 14254
subst 13988 450 13853 14253 14255
subst 13849 13854 13843 13987 14256
subst 13848 451 13843 14257 14255
+ 13837 13897
+ 13834 14259
+ 13832 14260
+ 64 14261
+ 17 14262
+ 17 13857
+ 13861 14264
+ 13858 14265
+ 13856 14266
+ 13855 14267
+ 112 14268
= 14269 1
+ 17 14261
+ 64 14271
+ 112 14267
+ 13855 14273
= 14274 13873
= 14273 1
+ 17 14260
+ 13832 14277
+ 112 14266
+ 13856 14279
= 14280 13880
= 14279 1
+ 17 14259
+ 13834 14283
+ 112 14265
+ 13858 14285
= 14286 13887
= 14285 1
+ 13837 13898
+ 112 14264
+ 13861 14290
= 14291 13894
refl 14289
law 14293
subst 14292 13898 13839 13903 14294
+ 112 13894
+ 13861 113
= 14296 14297
spec 4493 13837 4494
spec 14298 13897 14299
subst 14288 14289 13840 14295 14300
refl 14284
law 14302
subst 14287 14283 13840 14301 14303
+ 112 13887
+ 13858 113
= 14305 14306
spec 4493 13834 4494
spec 14307 14259 14308
subst 14282 14284 13841 14304 14309
refl 14278
law 14311
subst 14281 14277 13841 14310 14312
+ 112 13880
+ 13856 113
= 14314 14315
spec 4493 13832 4494
spec 14316 14260 14317
subst 14276 14278 13842 14313 14318
refl 14272
law 14320
subst 14275 14271 13842 14319 14321
+ 112 13873
+ 13855 113
= 14323 14324
spec 4493 64 4494
spec 14325 14261 14326
subst 14270 14272 13843 14322 14327
= 13830 113
= 13829 1
+ 1 942
+ 51 14331
* 14332 13897
+ 5 4359
+ 51 14334
* 14335 14264
= 14336 1
+ 13832 14016
+ 64 14338
+ 13897 14339
+ 13856 14018
+ 13855 14341
+ 14264 14342
= 14343 1
+ 13837 13833
+ 13834 14345
+ 13832 14346
+ 64 14347
+ 5 14348
+ 13861 13857
+ 13858 14350
+ 13856 14351
+ 13855 14352
+ 17 14353
= 14354 1
+ 5 14347
+ 64 14356
+ 17 14352
+ 13855 14358
= 14359 13873
= 14358 1
+ 5 14346
+ 13832 14362
+ 17 14351
+ 13856 14364
= 14365 13880
= 14364 1
+ 5 14345
+ 13834 14368
+ 17 14350
+ 13858 14370
= 14371 13887
+ 17 13894
+ 13861 25
= 14373 14374
spec 13466 13837 13467
spec 14375 13833 14376
refl 14369
law 14378
subst 14372 14368 14259 14377 14379
+ 17 13887
+ 13858 25
= 14381 14382
spec 13466 13834 13467
spec 14383 14345 14384
subst 14367 14369 14260 14380 14385
refl 14363
law 14387
subst 14366 14362 14260 14386 14388
+ 17 13880
+ 13856 25
= 14390 14391
spec 13466 13832 13467
spec 14392 14346 14393
subst 14361 14363 14261 14389 14394
refl 14357
law 14396
subst 14360 14356 14261 14395 14397
+ 17 13873
+ 13855 25
= 14399 14400
spec 13466 64 13467
spec 14401 14347 14402
subst 14355 14357 14262 14398 14403
+ 13833 14339
+ 5 14405
+ 13857 14342
+ 17 14407
= 14408 25
= 14407 1
+ 13833 14338
+ 64 14411
+ 13857 14341
+ 13855 14413
= 14414 13873
= 14413 1
+ 13833 14016
+ 13832 14417
+ 13857 14018
+ 13856 14419
= 14420 13880
= 14419 1
+ 13833 13837
+ 13834 14423
+ 13857 13861
+ 13858 14425
= 14426 13887
spec 13911 13837 13912
refl 14424
law 14429
subst 14427 14423 14345 14428 14430
+ 13857 13887
+ 13858 13909
= 14432 14433
+ 13059 8
+ 13059 1
+ 5 14436
= 14435 14437
all 14438
spec 34 13833 1822
spec 14439 13834 14440
spec 14434 13837 14441
subst 14422 14424 14346 14431 14442
refl 14418
law 14444
subst 14421 14417 14346 14443 14445
+ 13857 13880
+ 13856 13909
= 14447 14448
spec 14439 13832 14440
spec 14449 14016 14450
subst 14416 14418 14347 14446 14451
refl 14412
law 14453
subst 14415 14411 14347 14452 14454
+ 13857 13873
+ 13855 13909
= 14456 14457
spec 14439 64 14440
spec 14458 14338 14459
subst 14410 14412 14348 14455 14460
refl 14406
law 14462
subst 14409 14405 14348 14461 14463
+ 14264 1
+ 17 13909
= 14465 14466
spec 13133 13833 13134
spec 14467 14339 14468
subst 14344 14406 14349 14464 14469
subst 14344 14349 14262 14404 14470
* 51 13897
* 14331 13897
+ 14472 14473
* 51 14264
* 14334 14264
+ 14475 14476
= 14477 1
+ 13897 14473
+ 14264 14476
= 14480 14465
= 14476 1
+ 13832 13837
+ 14217 14483
+ 13856 13861
+ 14219 14485
= 14486 1
+ 13834 14483
+ 64 14488
+ 13858 14485
+ 13855 14490
= 14491 13873
+ 13858 13880
+ 13856 13887
= 14493 14494
+ 13948 1
+ 5 14496
= 13951 14497
all 14498
spec 34 13834 1822
spec 14499 13832 14500
spec 14495 13837 14501
refl 14489
law 14503
subst 14492 14488 14338 14502 14504
spec 14222 14483 14223
subst 14487 14489 14339 14505 14506
* 942 13897
+ 14227 14508
* 5 14264
* 4359 14264
+ 14510 14511
= 14512 1
+ 14217 14508
+ 14219 14511
= 14515 14220
= 14511 1
* 942 5
* 942 13833
+ 14518 14519
* 4359 17
* 4359 13857
+ 14521 14522
= 14523 1
+ 13832 14519
+ 13856 14522
= 14526 13880
= 14522 1
* 112 13833
* 1 14529
* 127 13857
* 5 14531
= 14532 59
= 14531 1
* 348 112
* 1638 127
= 14536 3401
refl 14535
law 14538
subst 14537 348 13833 14236 14539
= 1 14536
* 1638 1
* 127 238
= 14542 14543
spec 4380 17 4381
spec 14544 112 14545
subst 14541 14535 14529 14546 14539
subst 14534 14535 14071 14540 14547
subst 14534 14071 13836 14082 14548
refl 14530
law 14550
subst 14533 14529 13836 14549 14551
spec 4362 13833 4364
subst 14528 14530 13837 14552 14553
refl 14525
law 14555
subst 14527 14519 13837 14554 14556
+ 1 14522
= 14523 14558
= 14521 1
* 1 148
* 5 146
= 14562 59
spec 4367 5 4368
refl 14561
law 14565
subst 14563 148 6978 14564 14566
spec 4362 5 4364
subst 14560 14561 13832 14567 14568
refl 14520
law 14570
subst 14559 14518 13832 14569 14571
subst 14524 14525 14483 14557 14572
* 4359 25
+ 14521 4360
= 14574 14575
* 17 364
* 14577 8
* 14577 5
* 14577 1
+ 14579 14580
= 14578 14581
all 14582
spec 74 942 1822
spec 14583 5 14584
spec 14576 13833 14585
subst 14517 14520 14483 14573 14586
refl 14514
law 14588
subst 14516 14508 14483 14587 14589
+ 1 14511
= 14512 14591
refl 14509
law 14593
subst 14592 14227 14217 14232 14594
subst 14513 14514 14484 14590 14595
* 14334 1
+ 59 4360
= 14597 14598
spec 79 942 13304
spec 14599 13897 14600
subst 14482 14509 14484 14596 14601
subst 14482 14484 14339 14507 14602
refl 14479
law 14604
subst 14481 14473 14339 14603 14605
+ 1 14476
= 14477 14607
= 14475 1
* 51 13833
+ 1149 14610
* 51 13857
+ 5219 14612
= 14613 1
+ 5 14610
+ 17 14612
= 14616 25
spec 56 13833 1822
refl 14615
law 14619
subst 14617 14610 13833 14618 14620
+ 1 14612
= 14613 14622
spec 56 5 1822
refl 14611
law 14625
subst 14623 1149 5 14624 14626
subst 14614 14615 13897 14621 14627
* 51 25
+ 5219 55
= 14629 14630
* 51 8
+ 1149 55
= 14632 14633
all 14634
spec 74 51 1822
spec 14635 5 14636
spec 14631 13833 14637
subst 14609 14611 13897 14628 14638
refl 14474
law 14640
subst 14608 14472 13897 14639 14641
subst 14478 14479 14340 14606 14642
* 14335 1
+ 55 14597
= 14644 14645
spec 8342 14331 8343
spec 14646 13897 14647
subst 14337 14474 14340 14643 14648
subst 14337 14340 14262 14471 14649
* 14332 445
* 14335 1639
= 14652 14644
refl 14651
law 14654
subst 14653 445 13897 14240 14655
* 1 1639
= 13829 14657
= 666 1
+ 14331 51
+ 14334 51
= 14661 1
+ 51 942
+ 1 14663
+ 5 216
+ 51 8
= 14665 14666
spec 34 1 1822
spec 33 51 14668
spec 14667 942 14669
+ 942 51
+ 1 14671
+ 4359 51
+ 5 14673
= 14674 8
+ 4359 1
+ 1 4359
= 14676 14677
spec 15 942 1822
spec 14678 51 14679
refl 14672
law 14681
subst 14675 14671 14663 14680 14682
+ 14334 1
+ 5 14676
= 14684 14685
spec 22 942 10614
spec 14686 51 14687
subst 14662 14672 14664 14683 14688
subst 14662 14664 14332 14670 14689
s 14331
= 1 14661
+ 14331 0
s 14693
+ 14334 0
s 14695
= 14696 193
add0 14331
law 14698
refl 14694
law 14700
subst 14697 14693 14331 14699 14701
addS 14331 0
law 14703
subst 14662 14694 14691 14702 14704
refl 14660
law 14706
subst 14692 14660 14691 14705 14707
= 666 193
= 568 1
* 4485 5
= 14711 1
+ 1149 1648
= 14713 1
+ 1 238
+ 5 1648
= 14716 8
refl 14715
law 14718
subst 14717 238 942 4369 14719
+ 1 1648
= 14713 14721
refl 8336
law 14723
subst 14722 55 1 13764 14724
subst 14714 14715 14331 14720 14725
* 4485 1
+ 55 2236
= 14727 14728
spec 8342 112 8343
spec 14729 1 14730
subst 14712 8336 14331 14726 14731
= 568 64
refl 288
law 14734
subst 14733 283 4432 14210 14735
subst 14710 8335 14331 14732 14736
refl 444
law 14738
subst 14709 288 14331 14737 14739
subst 14659 14691 14660 14708 14740
subst 14659 14660 14332 14690 14741
refl 446
law 14743
subst 14658 444 14332 14742 14744
subst 14330 14651 14333 14656 14745
subst 14330 14333 14262 14650 14746
refl 447
law 14748
subst 14329 446 14262 14747 14749
subst 13831 14263 13843 14328 14750
subst 13831 13843 451 14258 14751
gen 14752
gen 14753
gen 14754
gen 14755
mp 456 13828 14756
intro 14757
imp 423 12605
all 14759
imp 14760 89
all 14761
imp 14762 89
imp 204 14763
all 14764
spec 14764 1 1822
spec 92 1 1822
mp 92 14766 14767
intro 14768
imp 287 12605
all 14770
imp 14771 89
all 14772
imp 14773 89
imp 379 14774
imp 14764 14775
all 14776
= 7 0
imp 14778 89
all 14779
imp 14780 89
imp 14781 434
all 14782
imp 14783 89
all 14784
imp 14785 89
imp 97 14786
ind 14764
s 2767
* 14789 1
* 303 0
s 14791
= 14790 14792
imp 14793 89
all 14794
imp 14795 89
imp 14781 14796
all 14797
spec 14784 0 1822
spec 181 1 1822
imp 97 186
imp 1167 14801
imp 108 2921
imp 7556 14803
all 14804
spec 125 193 1822
spec 14805 0 14806
spec 14802 1 14807
mp 14781 14808 1822
mp 97 14809 2184
mp 180 14800 14810
intro 14811
dne 14812
intro 14813
gen 14814
mp 14798 14799 14815
intro 14816
intro 14817
mp 14787 14788 14818
spec 11841 5 11842
mp 102 14820 11844
mp 379 14821 1822
mp 204 1822 14822
= 7 561
imp 14824 89
all 14825
imp 14826 89
* 7223 17
s 14828
= 12615 14829
imp 14830 89
all 14831
imp 14832 89
imp 14827 14833
all 14834
imp 14835 89
all 14836
imp 14837 89
* 384 5
= 14839 12809
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
= 113 112
imp 14846 89
all 14847
imp 14848 89
* 514 5
= 14850 12820
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 1673 14857
imp 7245 14858
imp 11431 14859
imp 1624 14860
imp 2758 11474
imp 229 14862
all 14863
* 685 5
s 12845
= 14865 14866
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 379 14873
imp 11551 14874
imp 14864 14875
imp 1766 14876
all 14877
= 59 690
imp 14879 89
all 14880
imp 14881 89
imp 363 14882
imp 229 14883
all 14884
* 1205 5
* 1057 1
s 14887
= 14886 14888
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
all 14893
imp 14894 89
imp 379 14895
imp 375 14896
imp 14885 14897
imp 1856 14898
all 14899
all 14900
spec 400 112 1822
spec 14901 17 14902
spec 14878 17 14903
spec 14861 5 14904
mp 359 14905 1822
mp 371 14906 1822
spec 92 17 1822
mp 14849 14907 14908
mp 1226 14909 1822
= 7 563
imp 14911 89
all 14912
imp 14913 89
* 800 17
s 14915
= 12974 14916
imp 14917 89
all 14918
imp 14919 89
imp 14914 14920
all 14921
imp 14922 89
all 14923
imp 14924 89
= 7 768
imp 14926 89
all 14927
imp 14928 89
* 11672 1
* 8736 17
s 14931
= 14930 14932
imp 14933 89
all 14934
imp 14935 89
imp 14929 14936
all 14937
imp 14938 89
all 14939
imp 14940 89
* 127 14916
+ 14942 17
* 800 14943
s 14944
= 12974 14945
imp 14946 89
all 14947
imp 14948 89
imp 14914 14949
all 14950
* 17 12809
+ 14952 1
spec 14939 14953 1822
* 1205 1
= 14955 5
imp 14956 89
all 14957
imp 14958 89
s 13051
* 12664 14960
* 112 14960
+ 14962 5
* 7223 14963
s 14964
= 1 14945
* 800 1
s 14967
* 127 14968
+ 14969 1
* 800 14970
s 14971
* 12948 14968
= 14972 14973
* 8736 1
s 14975
* 5 14976
+ 14977 1
* 8736 14978
s 14979
* 8736 5
s 14981
* 14982 14976
= 14980 14983
all 14984
spec 411 7223 1822
spec 14985 112 14986
spec 14974 5 14987
refl 14965
law 14989
subst 14966 14965 14961 14988 14990
* 12948 14916
= 12974 14992
imp 14993 89
all 14994
imp 14995 89
* 8736 364
s 14997
= 14955 14998
imp 14999 89
all 15000
imp 15001 89
* 14998 5
= 14955 15003
imp 15004 89
all 15005
imp 15006 89
imp 15002 15007
= 12902 17
imp 15009 89
all 15010
imp 15011 89
= 12902 69
imp 15013 89
all 15014
imp 15015 89
imp 15012 15016
all 15017
* 193 512
s 15019
spec 249 15020 1822
spec 15018 12664 15021
spec 15008 14960 15022
= 14930 14998
imp 15024 89
all 15025
imp 15026 89
imp 1785 15027
spec 15028 1 1822
spec 209 127 12553
spec 252 1 1822
spec 251 127 15031
mp 14914 15032 1822
mp 7200 15030 15033
mp 1800 15034 1822
mp 1647 15029 15035
mp 12978 15023 15036
mp 14996 1822 15037
intro 15038
* 8736 112
s 15040
* 14998 15041
= 14930 15042
imp 15043 89
all 15044
imp 15045 89
subst 2477 1 127 1822 2486
* 768 690
s 15048
* 15049 1
= 15050 5
imp 15051 89
all 15052
imp 15053 89
* 14960 12664
= 1 14992
* 12948 1
* 1 12948
= 15057 15058
spec 66 12664 1822
spec 15059 14960 15060
refl 14961
law 15062
subst 15056 14961 15055 15061 15063
* 6808 1
= 15065 14916
imp 15066 89
all 15067
imp 15068 89
= 15050 15041
imp 15070 89
all 15071
imp 15072 89
* 15041 5
= 15050 15074
imp 15075 89
all 15076
imp 15077 89
imp 15073 15078
* 2853 734
s 15080
* 15081 1
= 15082 17
imp 15083 89
all 15084
imp 15085 89
= 15082 69
imp 15087 89
all 15088
imp 15089 89
imp 15086 15090
all 15091
spec 249 6779 1822
spec 15092 14960 15093
spec 15079 12664 15094
* 6779 17
= 15096 14960
spec 15067 17 1822
mp 15097 15098 1822
intro 15099
mp 15069 15095 15100
subst 15054 15055 14961 15064 15101
subst 15046 127 1 15047 15102
mp 14996 1822 15103
intro 15104
mp 1800 15039 15105
intro 15106
dne 15107
subst 14959 14961 14965 14991 15108
intro 15109
gen 15110
mp 14951 14954 15111
intro 15112
mp 14941 1822 15113
intro 15114
gen 15115
mp 14842 1822 15116
intro 15117
dne 15118
mp 14925 1822 15119
intro 15120
gen 15121
mp 14845 14910 15122
intro 15123
dne 15124
mp 14838 1822 15125
intro 15126
gen 15127
mp 14762 14823 15128
intro 15129
dne 15130
intro 15131
intro 15132
gen 15133
mp 14777 14819 15134
mp 14765 14769 15135
intro 15136
intro 15137
gen 15138
gen 15139
mp 443 14758 15140
intro 15141
s 148
* 17 15143
+ 15144 5
* 112 15145
s 15146
= 15147 1
* 17 17
* 5 15149
* 1 15150
+ 5738 13855
+ 15151 15152
+ 51 15153
s 348
* 15155 15143
= 1 15156
= 15156 1
+ 51 13855
+ 51 5738
* 15159 15160
+ 51 13833
+ 51 6978
* 15162 15163
= 15164 1
+ 15151 13855
+ 15160 15166
* 5 13836
+ 15168 13833
+ 15163 15169
= 15170 1
+ 5738 15166
+ 51 15172
+ 6978 15169
+ 51 15174
= 15175 216
+ 15168 1
+ 6978 15177
+ 6978 1
+ 15168 15179
= 15178 15180
+ 5907 8
+ 5907 1
+ 5 15183
= 15182 15184
all 15185
spec 34 5738 1822
spec 15186 15151 15187
spec 15181 13855 15188
refl 15173
law 15190
subst 15176 15172 15153 15189 15191
+ 15163 1
+ 51 15179
= 15193 15194
+ 8338 1
= 15196 14666
all 15197
spec 23 51 1822
spec 15198 5738 15199
spec 15195 15166 15200
subst 15171 15173 15154 15192 15201
* 51 15160
* 13855 15160
+ 15203 15204
* 51 15163
* 13833 15163
+ 15206 15207
= 15208 1
+ 15160 15204
+ 15163 15207
= 15211 15193
= 15207 1
+ 13855 15151
+ 13833 1
+ 1 13833
= 15215 15216
spec 15 13855 1822
spec 15217 15151 15218
* 13855 5738
+ 14140 15220
* 13833 51
* 13833 6978
+ 15222 15223
= 15224 1
+ 13855 15220
+ 13833 15223
= 15227 15215
= 15223 1
* 1 15149
* 5 15230
* 5 13835
* 17 15232
= 15233 1
* 64 15149
spec 14149 15149 14150
* 59 15149
* 69 13835
* 1 13835
= 15238 15239
= 70 5738
spec 66 5 1822
spec 15241 1 15242
refl 15237
law 15244
subst 15240 59 64 15243 15245
= 1 15238
spec 10639 1 10640
spec 84 15149 15248
subst 15247 15237 15231 15249 15245
subst 15234 15237 15235 15246 15250
subst 15234 15235 15151 15236 15251
* 17 5738
* 5 15253
* 112 6978
* 17 15255
= 15256 70
= 15255 1
* 5738 17
* 6978 1
* 5 238
= 15260 15261
spec 85 17 4363
spec 15262 17 15263
* 70 17
* 148 112
= 15266 942
= 238 942
spec 66 17 1822
spec 15268 1 15269
refl 15265
law 15271
subst 15267 70 5738 15270 15272
= 1 15266
spec 14079 1 14080
spec 10638 17 15275
subst 15274 15265 15253 15276 15272
subst 15258 15265 15259 15273 15277
subst 15258 15259 15230 15264 15278
refl 15254
law 15280
subst 15257 15253 15230 15279 15281
* 17 238
= 14167 15283
spec 10639 17 10640
spec 15284 5738 15285
subst 15229 15254 15231 15282 15286
subst 15229 15231 15151 15252 15287
refl 15226
law 15289
subst 15228 15220 15151 15288 15290
+ 1 15223
= 15224 15292
spec 53 13855 1822
refl 15221
law 15295
subst 15293 14140 13855 15294 15296
subst 15225 15226 15214 15291 15297
* 13833 216
+ 15222 14167
= 15299 15300
* 13857 8
* 13857 5
+ 15303 14076
= 15302 15304
all 15305
spec 74 13855 1822
spec 15306 51 15307
spec 15301 5738 15308
subst 15213 15221 15214 15298 15309
subst 15213 15214 15166 15219 15310
refl 15210
law 15312
subst 15212 15204 15166 15311 15313
+ 1 15207
= 15208 15315
= 15206 1
* 51 5738
+ 6948 15318
* 51 6978
+ 6948 15320
= 15321 1
+ 51 15318
+ 51 15320
= 15324 216
spec 56 5738 1822
refl 15323
law 15327
subst 15325 15318 5738 15326 15328
+ 1 15320
= 15321 15330
refl 15319
law 15332
subst 15331 6948 51 7031 15333
subst 15322 15323 15160 15329 15334
* 51 216
+ 6948 55
= 15336 15337
spec 14635 51 14636
spec 15338 5738 15339
subst 15317 15319 15160 15335 15340
refl 15205
law 15342
subst 15316 15203 15160 15341 15343
subst 15209 15210 15167 15314 15344
* 15162 1
+ 55 14167
= 15346 15347
spec 8342 13855 8343
spec 15348 15160 15349
subst 15165 15205 15167 15345 15350
subst 15165 15167 15154 15202 15351
* 15159 402
* 15162 15143
= 15354 15346
= 15143 1
+ 5738 51
+ 1 6978
= 15179 15358
spec 15 5738 1822
spec 15359 51 15360
s 5738
+ 6978 51
= 1 15363
= 15363 1
+ 5738 0
s 15366
+ 6978 0
s 15368
= 15369 193
add0 5738
law 15371
refl 15367
law 15373
subst 15370 15366 5738 15372 15374
addS 5738 0
law 15376
subst 15365 15367 15362 15375 15377
refl 15357
law 15379
subst 15364 15357 15362 15378 15380
= 15143 193
refl 402
law 15383
subst 15382 70 5738 15270 15384
subst 15356 15362 15357 15381 15385
subst 15356 15357 15160 15361 15386
refl 15353
law 15388
subst 15355 402 15160 15387 15389
* 1 15143
= 15156 15391
= 15155 1
+ 13855 51
spec 15217 51 15218
s 13855
+ 13833 51
= 1 15397
= 15397 1
+ 13855 0
s 15400
+ 13833 0
s 15402
= 15403 193
add0 13855
law 15405
refl 15401
law 15407
subst 15404 15400 13855 15406 15408
addS 13855 0
law 15410
subst 15399 15401 15396 15409 15411
refl 15394
law 15413
subst 15398 15394 15396 15412 15414
= 15155 193
spec 15268 5 15269
refl 407
law 15418
subst 15416 69 13855 15417 15419
subst 15393 15396 15394 15415 15420
subst 15393 15394 15159 15395 15421
refl 408
law 15423
subst 15392 407 15159 15422 15424
subst 15158 15353 15161 15390 15425
subst 15158 15161 15154 15352 15426
subst 15157 408 15154 15427 15424
+ 15153 51
+ 6978 13833
+ 15168 15430
+ 15431 51
= 15432 1
+ 51 15152
+ 15151 15434
+ 15168 216
+ 51 15177
= 15436 15437
* 17 13860
+ 15439 8
+ 15439 1
+ 5 15441
= 15440 15442
all 15443
spec 34 15151 1822
spec 15444 51 15445
spec 15438 15152 15446
+ 15152 51
+ 15151 15448
+ 15430 51
+ 15168 15450
= 15451 15177
= 15450 1
+ 5738 15159
+ 6978 216
= 15455 15194
spec 15186 51 15187
spec 15456 13855 15457
+ 5738 15394
+ 6978 15397
= 15460 15179
refl 15459
law 15462
subst 15461 15394 15159 15395 15463
+ 15430 1
+ 6978 15215
= 15465 15466
+ 5907 5
+ 15468 1
= 15469 15182
all 15470
spec 23 5738 1822
spec 15471 13855 15472
spec 15467 51 15473
subst 15453 15459 15454 15464 15474
subst 15453 15454 15434 15458 15475
refl 15449
law 15477
subst 15452 15448 15434 15476 15478
+ 15431 1
+ 15168 15465
= 15480 15481
+ 15439 5
+ 15483 1
= 15484 15440
all 15485
spec 23 15151 1822
spec 15486 15152 15487
spec 15482 51 15488
subst 15433 15449 15435 15479 15489
subst 15433 15435 15154 15447 15490
s 15153
= 1 15432
+ 15153 0
s 15494
+ 15431 0
s 15496
= 15497 193
add0 15153
law 15499
refl 15495
law 15501
subst 15498 15494 15153 15500 15502
addS 15153 0
law 15504
subst 15433 15495 15492 15503 15505
refl 15429
law 15507
subst 15493 15429 15492 15506 15508
= 15147 193
= 15146 1
* 1 13855
+ 15512 5
+ 1 15513
* 17 15514
* 5 13833
+ 15516 17
+ 5 15517
* 112 15518
= 15519 1
* 17 15513
+ 70 15521
* 112 15517
+ 148 15523
= 15524 1
+ 5738 15521
+ 6978 15523
= 15527 15179
= 15523 1
* 17 15512
+ 15530 69
* 112 15516
+ 15532 348
= 15533 1
+ 15151 69
+ 15168 348
= 15536 15177
refl 15535
law 15538
subst 15537 69 13855 15417 15539
+ 1 348
= 15533 15541
= 15532 1
* 17 13855
* 1 15544
* 5 14529
= 15546 59
= 14529 1
* 13855 17
spec 15284 17 15285
* 69 17
= 14535 942
refl 15551
law 15553
subst 15552 69 13855 15417 15554
= 1 14535
* 348 1
* 112 70
= 15557 15558
spec 14079 5 14080
spec 15559 17 15560
subst 15556 15551 15544 15561 15554
subst 15548 15551 15549 15555 15562
subst 15548 15549 15150 15550 15563
refl 15545
law 15565
subst 15547 15544 15150 15564 15566
* 5738 13855
spec 15262 13855 15263
* 70 13855
* 148 13833
= 15571 13834
refl 15570
law 15573
subst 15572 70 5738 15270 15574
= 1 15571
spec 10638 13855 15275
subst 15576 15570 15530 15577 15574
subst 15543 15570 15568 15575 15578
subst 15543 15568 15545 15569 15579
subst 15543 15545 15151 15567 15580
refl 15531
law 15582
subst 15542 15530 15151 15581 15583
subst 15534 15535 15166 15540 15584
+ 15516 1
* 112 15586
+ 15532 238
= 15587 15588
spec 14049 15512 14050
spec 15589 5 15590
subst 15529 15531 15166 15585 15591
refl 15526
law 15593
subst 15528 15521 15166 15592 15594
+ 1 15523
= 15524 15596
refl 15522
law 15598
subst 15597 70 5738 15270 15599
subst 15525 15526 15172 15595 15600
spec 14049 1 14050
spec 13241 15513 15602
subst 15520 15522 15172 15601 15603
subst 15520 15172 15153 15189 15604
= 15146 238
= 15145 1
+ 15513 1
+ 15517 5
= 15609 1
+ 15512 13
+ 15516 8
+ 5 15586
= 15612 15613
* 17 13857
+ 15615 8
+ 15615 1
+ 5 15617
= 15616 15618
all 15619
spec 34 15512 1822
spec 15620 1 15621
spec 15614 5 15622
+ 15512 8
+ 15516 18
= 15625 15586
refl 15624
law 15627
subst 15626 8 13 13424 15628
+ 15517 1
+ 15516 25
= 15630 15631
+ 15615 5
+ 15633 1
= 15634 15616
all 15635
spec 23 15512 1822
spec 15636 5 15637
spec 15632 1 15638
subst 15610 15624 15611 15629 15639
subst 15610 15611 15514 15623 15640
= 15145 13
= 15144 1
* 5 15160
* 17 15163
= 15645 1
+ 5 15512
spec 12579 15512 12580
* 5 5738
+ 13225 15649
* 17 6978
+ 13228 15651
= 15652 1
+ 5 15649
+ 17 15651
= 15655 25
= 15651 1
* 64 17
spec 14149 17 14150
* 59 17
* 69 112
= 15661 942
refl 15660
law 15663
subst 15662 59 64 15243 15664
= 1 15661
spec 84 17 15248
subst 15666 15660 15649 15667 15664
subst 15657 15660 15658 15665 15668
subst 15657 15658 15512 15659 15669
refl 15654
law 15671
subst 15656 15649 15512 15670 15672
+ 1 15651
= 15652 15674
refl 15650
law 15676
subst 15675 13225 5 4161 15677
subst 15653 15654 15647 15673 15678
spec 13257 5738 13258
subst 15646 15650 15647 15679 15680
subst 15646 15647 15513 15648 15681
= 15144 70
refl 403
law 15684
subst 15683 402 15160 15387 15685
subst 15643 15644 15513 15682 15686
refl 404
law 15688
subst 15642 403 15513 15687 15689
subst 15607 15608 15514 15641 15690
refl 405
law 15692
subst 15606 404 15514 15691 15693
subst 15511 15515 15153 15605 15694
refl 406
law 15696
subst 15510 405 15153 15695 15697
subst 15148 15492 15429 15509 15698
subst 15148 15429 15154 15491 15699
subst 15148 15154 408 15428 15700
gen 15701
gen 15702
gen 15703
mp 412 15142 15704
intro 15705
* 6154 5
* 6779 1
s 15708
= 15707 15709
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
= 58 364
imp 15717 89
all 15718
spec 11430 193 1822
spec 220 1 1822
mp 220 15720 15721
= 113 127
imp 15723 89
all 15724
imp 15725 89
imp 635 186
imp 2235 15727
spec 14805 17 14806
spec 15728 112 15729
+ 193 5
= 15731 17
spec 421 5 1822
+ 6 17
= 15734 1
+ 51 13
+ 168 5
= 1 15737
= 15737 1
+ 4430 5
= 15740 1
+ 51 18
= 15742 216
refl 14666
law 15744
subst 15743 8 13 13424 15745
+ 4430 1
+ 51 25
= 15747 15748
spec 15198 5 15199
spec 15749 1 15750
subst 15741 14666 15736 15746 15751
= 15737 13
= 168 1
+ 5 51
spec 12579 51 12580
= 1 4455
= 4455 1
+ 5 0
s 15759
= 4463 193
add0 5
law 15762
refl 15760
law 15764
subst 15761 15759 5 15763 15765
addS 5 0
law 15767
subst 15758 15760 6 15766 15768
refl 15755
law 15770
subst 15757 15755 6 15769 15771
subst 15754 15755 8338 15756 15772
refl 7
law 15774
subst 15753 6 8338 15773 15775
subst 15739 15196 15736 15752 15776
subst 15738 7 15736 15777 15775
+ 216 5
spec 15198 1 15199
spec 15197 5 15780
= 15734 42
= 6 1
spec 15 1 1822
spec 14 51 15784
= 1 15755
= 15755 1
s 7040
= 15760 193
add0 1
law 15790
refl 15788
law 15792
subst 15789 7040 1 15791 15793
addS 1 0
law 15795
subst 15787 15788 193 15794 15796
refl 7058
law 15798
subst 15786 7058 193 15797 15799
subst 15783 7058 216 15785 15800
refl 15731
law 15802
subst 15782 193 216 15801 15803
subst 15735 15779 15736 15781 15804
subst 15735 15736 7 15778 15805
subst 15735 7 17 1822 15806
mp 15732 15733 15807
intro 15808
mp 423 15730 15809
mp 15726 15810 1822
mp 1673 15722 15811
* 1008 5
s 15065
= 15813 15814
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
* 6154 1
* 6153 6153
* 6153 15823
s 15824
= 15822 15825
imp 15826 89
all 15827
= 216 6153
imp 15829 89
all 15830
imp 15831 89
spec 346 380 1822
= 216 568
imp 15834 89
all 15835
imp 15836 89
imp 229 15837
imp 2704 15838
spec 236 168 1822
spec 15839 364 15840
mp 2700 15841 12788
mp 1766 15842 1822
mp 15832 15833 15843
* 7208 5
s 15050
= 15845 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
* 561 17
* 561 1007
* 15854 15855
+ 15856 5
* 1008 15857
= 15858 15814
imp 15859 89
all 15860
imp 15861 89
* 283 6153
* 2793 15863
+ 15864 1
spec 15851 15865 1822
* 6154 15865
* 6779 15864
s 15868
= 15867 15869
spec 15860 15864 1822
= 15858 1
* 6154 15864
+ 15873 15822
* 1008 15856
+ 15875 15813
= 15876 1
+ 15873 15825
* 1007 1007
* 1007 15879
s 15880
+ 15875 15881
= 15882 1
* 513 15864
s 15884
+ 15873 15885
* 6717 15856
s 15887
+ 15875 15888
= 15889 1
+ 6154 513
* 15891 15864
s 15892
+ 1008 6717
* 15894 15856
s 15895
* 1 15856
s 15897
= 15896 15898
= 1 6808
= 6808 1
+ 283 168
* 15902 512
s 15903
+ 561 283
* 15905 519
s 15906
= 15907 1
+ 6153 513
s 15909
= 1 15894
+ 1008 1
+ 1007 1
s 15913
= 15912 15914
spec 11 6153 1822
spec 15915 513 15916
refl 15891
law 15918
subst 15911 15891 15910 15917 15919
= 15907 193
* 15905 1
+ 571 288
= 15922 15923
+ 563 5
* 15925 1
+ 12044 59
= 15926 15927
all 15928
spec 80 283 1822
spec 15929 168 15930
spec 15924 512 15931
refl 15904
law 15933
subst 15921 15903 15909 15932 15934
subst 15908 15910 15891 15920 15935
s 4256
= 6808 15937
+ 283 17
s 15939
= 1 15905
addS 283 17
law 15942
refl 15902
law 15944
subst 15941 15902 15940 15943 15945
= 563 193
+ 561 112
= 1 15948
refl 15939
law 15950
subst 15949 15939 127 1822 15951
refl 561
law 15953
subst 15947 127 15939 15952 15954
subst 13393 15940 15902 15946 15955
refl 6779
law 15957
subst 15938 561 15902 15956 15958
subst 15901 15904 15891 15936 15959
subst 15900 6779 15891 15960 15958
refl 15893
law 15962
subst 15899 15891 6779 15961 15963
+ 15873 15884
s 15965
+ 15875 15887
s 15967
= 15968 193
= 1 15895
* 15894 1
* 1008 1
* 6717 1
+ 15972 15973
= 15971 15974
+ 7208 5
* 15976 1
* 7208 1
+ 15978 59
= 15977 15979
all 15980
spec 80 6154 1822
spec 15981 513 15982
spec 15975 15864 15983
refl 15892
law 15985
subst 15970 15892 15965 15984 15986
refl 15966
law 15988
subst 15969 15965 15892 15987 15989
addS 15873 15884
law 15991
subst 15890 15966 15893 15990 15992
subst 15890 15893 15869 15964 15993
+ 15875 193
= 15882 15995
= 1 15887
= 15887 1
* 168 2793
* 512 15863
* 15999 16000
* 519 15855
* 1 16002
= 16003 15880
* 283 15854
= 1 16005
= 16005 1
* 283 2779
* 283 17
* 561 16009
= 16010 571
refl 16008
law 16012
subst 16011 2779 512 1822 16013
+ 15516 6978
+ 13855 16015
+ 5 16016
= 1 16010
= 16010 1
+ 5 13855
* 4432 16020
* 4485 13838
= 16022 1
+ 16020 16015
+ 13838 1
+ 17 15215
= 16025 16026
spec 13133 13855 13134
spec 16027 16015 16028
* 51 16020
* 112 16020
+ 16030 16031
* 51 13838
* 127 13838
+ 16033 16034
= 16035 1
+ 16020 16031
+ 13838 16034
= 16038 16025
= 16034 1
+ 6978 15516
+ 1 5907
= 15183 16042
spec 15 6978 1822
spec 16043 15516 16044
* 112 13855
+ 148 16046
* 127 13833
+ 146 16048
= 16049 1
+ 6978 16046
+ 5907 16048
= 16052 15183
= 16048 1
* 5 348
* 17 1638
= 16056 70
refl 16055
law 16058
subst 16057 348 13833 14236 16059
* 6978 17
* 5907 1
* 17 2236
= 16062 16063
spec 10639 112 10640
spec 16064 17 16065
* 148 17
* 146 112
= 16068 942
refl 16067
law 16070
subst 16069 148 6978 14564 16071
= 1 16068
* 146 1
* 127 70
= 16074 16075
spec 4380 5 4381
spec 16076 17 16077
subst 16073 16067 16046 16078 16071
subst 16054 16067 16061 16072 16079
subst 16054 16061 16055 16066 16080
subst 16054 16055 15516 16060 16081
refl 16051
law 16083
subst 16053 16046 15516 16082 16084
+ 1 16048
= 16049 16086
refl 16047
law 16088
subst 16087 148 6978 14564 16089
subst 16050 16051 16041 16085 16090
* 127 25
+ 146 2236
= 16092 16093
* 364 8
+ 2265 3514
= 16095 16096
all 16097
spec 74 112 1822
spec 16098 5 16099
spec 16094 13855 16100
subst 16040 16047 16041 16091 16101
subst 16040 16041 16015 16045 16102
refl 16037
law 16104
subst 16039 16031 16015 16103 16105
+ 1 16034
= 16035 16107
= 16033 1
* 51 13855
+ 1149 16110
+ 5219 14610
= 16112 1
+ 5 16110
+ 17 14610
= 16115 25
spec 56 13855 1822
refl 16114
law 16118
subst 16116 16110 13855 16117 16119
+ 1 14610
= 16112 16121
refl 16111
law 16123
subst 16122 1149 5 14624 16124
subst 16113 16114 16020 16120 16125
spec 14631 13855 14637
subst 16109 16111 16020 16126 16127
refl 16032
law 16129
subst 16108 16030 16020 16128 16130
subst 16036 16037 16024 16106 16131
spec 14729 16020 14730
subst 16023 16032 16024 16132 16133
subst 16023 16024 16017 16029 16134
* 4432 2779
* 4485 16009
= 16137 14727
= 16009 1
* 4430 5
* 4432 17
= 16141 1
+ 1149 69
+ 5219 348
= 16144 1
+ 5 69
+ 17 348
= 16147 25
refl 16146
law 16149
subst 16148 69 13855 15417 16150
= 16144 15541
refl 16143
law 16153
subst 16152 1149 5 14624 16154
subst 16145 16146 16020 16151 16155
spec 8337 5 8344
subst 16142 16143 16020 16156 16157
= 16009 5738
refl 2779
law 16160
subst 16159 168 4430 4475 16161
subst 16139 16140 16020 16158 16162
refl 16136
law 16164
subst 16138 2779 16020 16163 16165
* 1 16009
= 16010 16167
subst 16168 283 4432 14210 16013
subst 16019 16136 16021 16166 16169
subst 16019 16021 16017 16135 16170
subst 16018 16008 16017 16171 16013
+ 5 6978
* 4430 16173
+ 17 5907
* 4432 16175
= 16176 1
+ 13855 15516
+ 16173 16178
+ 13833 15615
+ 16175 16180
= 16181 1
+ 6978 16178
+ 5 16183
+ 5907 16180
+ 17 16185
= 16186 25
= 16185 1
+ 13855 16041
+ 5907 15615
+ 13833 16190
= 16191 15215
refl 16189
law 16193
subst 16192 16041 16015 16045 16194
+ 5907 15215
+ 13833 15183
= 16196 16197
+ 1282 8
+ 1282 1
+ 5 16200
= 16199 16201
all 16202
spec 34 6978 1822
spec 16203 13855 16204
spec 16198 15516 16205
subst 16188 16189 16016 16195 16206
refl 16184
law 16208
subst 16187 16183 16016 16207 16209
+ 16175 1
+ 17 15183
= 16211 16212
spec 13133 6978 13134
spec 16213 16178 16214
subst 16182 16184 16017 16210 16215
* 51 16173
* 17 16173
+ 16217 16218
* 51 16175
* 112 16175
+ 16220 16221
= 16222 1
+ 16173 16218
+ 16175 16221
= 16225 16211
= 16221 1
+ 69 15651
* 112 5907
+ 348 16229
= 16230 1
+ 13855 15651
+ 13833 16229
= 16233 15215
= 16229 1
* 13855 112
spec 15284 112 15285
* 348 127
= 16238 3401
refl 15661
law 16240
subst 16239 69 13855 15417 16241
= 1 16238
spec 15559 112 15560
subst 16243 15661 15651 16244 16241
subst 16235 15661 16236 16242 16245
subst 16235 16236 15516 16237 16246
refl 16232
law 16248
subst 16234 15651 15516 16247 16249
+ 1 16229
= 16230 16251
refl 16228
law 16253
subst 16252 69 13855 15417 16254
subst 16231 16232 16178 16250 16255
* 112 25
+ 348 238
= 16257 16258
spec 14049 5 14050
spec 16259 6978 16260
subst 16227 16228 16178 16256 16261
refl 16224
law 16263
subst 16226 16218 16178 16262 16264
+ 1 16221
= 16222 16266
= 16220 1
+ 1149 15320
* 51 5907
+ 5219 16270
= 16271 1
+ 5 15320
+ 17 16270
= 16274 25
spec 56 6978 1822
refl 16273
law 16277
subst 16275 15320 6978 16276 16278
+ 1 16270
= 16271 16280
refl 16269
law 16282
subst 16281 1149 5 14624 16283
subst 16272 16273 16173 16279 16284
spec 14631 6978 14637
subst 16268 16269 16173 16285 16286
refl 16219
law 16288
subst 16267 16217 16173 16287 16289
subst 16223 16224 16179 16265 16290
spec 8337 16173 8344
subst 16177 16219 16179 16291 16292
subst 16177 16179 16017 16216 16293
* 4430 2793
* 4432 15854
= 16296 8335
= 15854 1
* 4432 5
* 4485 17
= 16300 1
+ 1149 148
+ 5219 146
= 16303 1
+ 5 148
+ 17 146
= 16306 25
refl 16305
law 16308
subst 16307 148 6978 14564 16309
+ 1 146
= 16303 16311
refl 16302
law 16313
subst 16312 1149 5 14624 16314
subst 16304 16305 16173 16310 16315
spec 14729 5 14730
subst 16301 16302 16173 16316 16317
= 15854 5738
refl 2793
law 16320
subst 16319 283 4432 14210 16321
subst 16298 16299 16173 16318 16322
refl 16295
law 16324
subst 16297 2793 16173 16323 16325
* 1 15854
= 16005 16327
refl 15999
law 16329
subst 16328 168 4430 4475 16330
subst 16007 16295 16174 16326 16331
subst 16007 16174 16017 16294 16332
subst 16007 16017 16008 16172 16333
subst 16007 16008 6153 16014 16334
subst 16006 15999 6153 16335 16330
* 1007 1
= 16337 15880
= 1 16002
= 16002 1
* 512 283
* 16341 6153
* 519 561
* 16343 1007
* 1 1007
= 16344 16345
= 2043 4256
spec 66 512 1822
spec 16347 283 16348
refl 16342
law 16350
subst 16346 16341 6153 16349 16351
= 1 16344
* 16343 1
* 519 571
= 16354 16355
* 1913 1
* 690 59
= 16357 16358
all 16359
spec 86 512 1822
spec 16360 283 16361
spec 16356 6153 16362
subst 16353 16342 16000 16363 16351
subst 16340 16342 15823 16352 16364
refl 16000
law 16366
subst 16339 16000 15823 16365 16367
refl 15824
law 16369
subst 16338 15823 16000 16368 16370
subst 16004 6153 15999 16336 16371
* 15854 1
* 6717 16373
* 16005 2043
= 16374 16375
* 6763 59
* 568 2073
= 16377 16378
all 16379
* 5133 59
* 1415 70
= 16381 16382
all 16383
all 16384
spec 354 168 1822
spec 16385 512 16386
spec 16380 2793 16387
spec 16376 15863 16388
subst 15998 16001 15824 16372 16389
refl 15884
law 16391
subst 15997 15884 15824 16390 16392
refl 15878
law 16394
subst 15996 15824 15884 16393 16395
subst 15883 15886 15869 15994 16396
+ 15875 1
= 15876 16398
refl 15874
law 16400
subst 16399 15822 15825 1822 16401
subst 15877 15878 15869 16397 16402
+ 15856 1
* 1008 16404
+ 15875 15972
= 16405 16406
* 7208 8
+ 15845 15978
= 16408 16409
all 16410
spec 74 6154 1822
spec 16411 15864 16412
spec 16407 1 16413
subst 15872 15874 15869 16403 16414
mp 15870 15871 16415
intro 16416
mp 15862 15866 16417
intro 16418
mp 15853 1822 16419
intro 16420
gen 16421
mp 15828 15844 16422
intro 16423
dne 16424
mp 15821 1822 16425
intro 16426
gen 16427
mp 15719 15812 16428
intro 16429
dne 16430
mp 15716 1822 16431
intro 16432
gen 16433
mp 378 1822 16434
intro 16435
dne 16436
intro 16437
intro 16438
intro 16439
intro 16440
gen 16441
gen 16442
gen 16443
gen 16444
mp 401 15706 16445
intro 16446
* 1638 69
= 16448 1
* 112 83
* 112 69
* 127 16451
= 16452 1
* 112 14148
* 146 148
= 1 16455
spec 16076 70 16077
refl 350
law 16458
subst 16456 350 16454 16457 16459
= 16452 2236
= 16451 1
* 17 148
= 1 16463
= 16463 1
= 16463 70
refl 14148
law 16467
subst 16466 70 5738 15270 16468
subst 16465 15649 15512 15670 16469
subst 16464 14148 15512 16470 16468
* 17 64
= 16046 1
* 1 69
= 16055 59
refl 16474
law 16476
subst 16475 69 13855 15417 16477
* 5738 5
spec 15262 5 15263
* 70 5
= 16067 5738
refl 16481
law 16483
subst 16482 70 5738 15270 16484
= 1 16067
spec 10638 5 15275
subst 16486 16481 16472 16487 16484
subst 16473 16481 16479 16485 16488
subst 16473 16479 16474 16480 16489
subst 16473 16474 15512 16478 16490
= 16451 238
refl 83
law 16493
subst 16492 59 64 15243 16494
subst 16462 16472 15512 16491 16495
subst 16462 15512 14148 16471 16496
refl 16450
law 16498
subst 16461 83 14148 16497 16499
subst 16453 16454 350 16460 16500
spec 14544 59 14545
subst 16449 16450 350 16501 16502
gen 16503
gen 16504
gen 16505
gen 16506
mp 355 16447 16507
intro 16508
spec 337 1 1822
mp 229 16510 1822
* 17 15149
s 16512
= 2782 16513
imp 16514 89
all 16515
imp 16516 89
s 59
* 6 16518
= 16519 341
spec 16515 16518 1822
s 64
* 193 16522
* 1 1
* 1 16524
s 16525
= 16523 16526
subst 1780 5 193 1822 3458
* 6 5
s 16529
* 6396 16530
= 16531 1
+ 16524 16525
+ 16524 16533
+ 16524 16534
+ 1 16535
+ 1 16536
+ 1 16537
+ 51 16538
+ 51 16539
* 193 193
* 193 16541
s 16542
* 6 6
* 6 16544
s 16545
= 1 16546
= 16546 1
+ 16539 51
+ 339 340
+ 339 16550
+ 339 16551
+ 5 16552
+ 5 16553
+ 5 16554
+ 51 16555
+ 16556 51
= 16557 1
+ 16538 51
+ 51 16559
+ 16555 51
+ 51 16561
= 16562 216
= 16561 1
+ 51 16537
+ 1 16565
spec 14667 16537 14669
+ 16537 51
+ 1 16568
+ 16554 51
+ 5 16570
= 16571 8
= 16570 1
+ 51 16536
+ 1 16574
spec 14667 16536 14669
+ 16536 51
+ 1 16577
+ 16553 51
+ 5 16579
= 16580 8
= 16579 1
+ 51 16535
+ 1 16583
spec 14667 16535 14669
+ 16535 51
+ 1 16586
+ 16552 51
+ 5 16588
= 16589 8
= 16588 1
+ 51 16534
+ 16524 16592
+ 339 216
+ 339 1
+ 51 16595
= 16594 16596
+ 15149 8
+ 15149 1
+ 5 16599
= 16598 16600
all 16601
spec 34 16524 1822
spec 16602 51 16603
spec 16597 16534 16604
+ 16534 51
+ 16524 16606
+ 16551 51
+ 339 16608
= 16609 16595
= 16608 1
+ 51 16533
+ 16524 16612
spec 16597 16533 16604
+ 16533 51
+ 16524 16615
+ 16550 51
+ 339 16617
= 16618 16595
= 16617 1
+ 51 16525
+ 16524 16621
spec 16597 16525 16604
+ 16525 51
+ 16524 16624
+ 340 51
+ 339 16626
= 16627 16595
+ 340 1
+ 1 340
= 16629 16630
spec 15 16525 1822
spec 16631 51 16632
refl 16625
law 16634
subst 16628 16624 16621 16633 16635
+ 16550 1
+ 339 16629
= 16637 16638
+ 15149 5
+ 16640 1
= 16641 16598
all 16642
spec 23 16524 1822
spec 16643 16525 16644
spec 16639 51 16645
subst 16620 16625 16622 16636 16646
subst 16620 16622 16612 16623 16647
refl 16616
law 16649
subst 16619 16615 16612 16648 16650
+ 16551 1
+ 339 16637
= 16652 16653
spec 16643 16533 16644
spec 16654 51 16655
subst 16611 16616 16613 16651 16656
subst 16611 16613 16592 16614 16657
refl 16607
law 16659
subst 16610 16606 16592 16658 16660
+ 16552 1
+ 339 16652
= 16662 16663
spec 16643 16534 16644
spec 16664 51 16665
subst 16591 16607 16593 16661 16666
subst 16591 16593 16583 16605 16667
refl 16587
law 16669
subst 16590 16586 16583 16668 16670
+ 16553 1
+ 5 16662
= 16672 16673
spec 22 16535 10614
spec 16674 51 16675
subst 16582 16587 16584 16671 16676
subst 16582 16584 16574 16585 16677
refl 16578
law 16679
subst 16581 16577 16574 16678 16680
+ 16554 1
+ 5 16672
= 16682 16683
spec 22 16536 10614
spec 16684 51 16685
subst 16573 16578 16575 16681 16686
subst 16573 16575 16565 16576 16687
refl 16569
law 16689
subst 16572 16568 16565 16688 16690
+ 16555 1
+ 5 16682
= 16692 16693
spec 22 16537 10614
spec 16694 51 16695
subst 16564 16569 16566 16691 16696
subst 16564 16566 16539 16567 16697
refl 16560
law 16699
subst 16563 16559 16539 16698 16700
+ 16556 1
+ 51 16692
= 16702 16703
spec 15198 16538 15199
spec 16704 51 16705
subst 16558 16560 16540 16701 16706
s 16539
= 1 16557
+ 16539 0
s 16710
+ 16556 0
s 16712
= 16713 193
add0 16539
law 16715
refl 16711
law 16717
subst 16714 16710 16539 16716 16718
addS 16539 0
law 16720
subst 16558 16711 16708 16719 16721
refl 16549
law 16723
subst 16709 16549 16708 16722 16724
= 16546 193
= 16545 1
+ 1 16524
+ 1 16728
+ 51 16729
* 216 16730
+ 5 339
+ 5 16732
+ 51 16733
* 8338 16734
= 16735 1
+ 1 16534
+ 16730 16737
+ 5 16551
+ 16734 16739
= 16740 1
+ 16729 16737
+ 51 16742
+ 16733 16739
+ 51 16744
= 16745 216
= 16744 1
+ 16728 16737
+ 1 16748
+ 16732 16739
+ 5 16750
= 16751 8
= 16750 1
+ 16524 16737
+ 1 16754
+ 339 16739
+ 5 16756
= 16757 8
+ 339 8
+ 5 16595
= 16759 16760
spec 16602 1 16603
spec 16761 16534 16762
refl 16755
law 16764
subst 16758 16754 16536 16763 16765
+ 16732 1
= 16767 16760
spec 22 16524 10614
spec 16768 16737 16769
subst 16753 16755 16537 16766 16770
refl 16749
law 16772
subst 16752 16748 16537 16771 16773
+ 16733 1
+ 5 16767
= 16775 16776
spec 22 16728 10614
spec 16777 16737 16778
subst 16747 16749 16538 16774 16779
refl 16743
law 16781
subst 16746 16742 16538 16780 16782
+ 16734 1
+ 51 16775
= 16784 16785
spec 15198 16729 15199
spec 16786 16737 16787
subst 16741 16743 16539 16783 16788
* 51 16730
* 1 16730
+ 16790 16791
* 51 16734
* 5 16734
+ 16793 16794
= 16795 1
+ 16730 16791
+ 16734 16794
= 16798 16784
= 16794 1
* 1 16729
+ 52 16801
* 5 16733
+ 13225 16803
= 16804 1
+ 1 16801
+ 5 16803
= 16807 8
= 16803 1
* 1 16728
+ 16524 16810
* 5 16732
+ 339 16812
= 16813 16595
* 5 8
+ 339 59
= 16815 16816
spec 73 1 13278
spec 16817 16524 16818
refl 16811
law 16820
subst 16814 16810 16533 16819 16821
spec 16817 16728 16818
subst 16809 16811 16534 16822 16823
refl 16806
law 16825
subst 16808 16801 16534 16824 16826
+ 1 16803
= 16804 16828
refl 16802
law 16830
subst 16829 52 1 13286 16831
subst 16805 16806 16737 16827 16832
spec 13293 16729 13294
subst 16800 16802 16737 16833 16834
refl 16797
law 16836
subst 16799 16791 16737 16835 16837
+ 1 16794
= 16795 16839
= 16793 1
* 51 16729
+ 6948 16842
* 51 16733
+ 6948 16844
= 16845 1
+ 51 16842
+ 51 16844
= 16848 216
= 16844 1
* 51 16728
+ 55 16851
* 51 16732
+ 1149 16853
= 16854 1
+ 1 16851
+ 5 16853
= 16857 8
= 16853 1
* 51 16524
+ 55 16860
* 51 339
+ 1149 16862
= 16863 1
+ 1 16860
+ 5 16862
= 16866 8
spec 56 16524 1822
refl 16865
law 16869
subst 16867 16860 16524 16868 16870
+ 1 16862
= 16863 16872
refl 16861
law 16874
subst 16873 55 1 13764 16875
subst 16864 16865 16728 16871 16876
spec 14635 1 14636
spec 14634 16524 16878
subst 16859 16861 16728 16877 16879
refl 16856
law 16881
subst 16858 16851 16728 16880 16882
+ 1 16853
= 16854 16884
refl 16852
law 16886
subst 16885 55 1 13764 16887
subst 16855 16856 16729 16883 16888
spec 14634 16728 16878
subst 16850 16852 16729 16889 16890
refl 16847
law 16892
subst 16849 16842 16729 16891 16893
+ 1 16844
= 16845 16895
refl 16843
law 16897
subst 16896 6948 51 7031 16898
subst 16846 16847 16730 16894 16899
spec 15338 16729 15339
subst 16841 16843 16730 16900 16901
refl 16792
law 16903
subst 16840 16790 16730 16902 16904
subst 16796 16797 16738 16838 16905
spec 8342 1 8343
spec 8341 16730 16907
subst 16736 16792 16738 16906 16908
subst 16736 16738 16539 16789 16909
* 216 16541
* 8338 16544
= 16912 8339
= 16544 1
* 216 216
* 8338 8338
= 16916 1
+ 216 16728
spec 15197 16728 15780
* 1 216
+ 15336 16920
* 51 8338
* 5 8338
+ 16922 16923
= 16924 1
+ 216 16920
+ 8338 16923
= 16927 15196
= 16923 1
+ 52 16524
+ 13225 339
+ 1 339
= 16931 16932
refl 16930
law 16934
subst 16933 52 1 13286 16935
spec 13293 1 13294
subst 16929 16930 16728 16936 16937
refl 16926
law 16939
subst 16928 16920 16728 16938 16940
+ 1 16923
= 16924 16942
= 16922 1
+ 6948 1149
= 16945 1
+ 51 55
+ 51 1149
= 16948 216
refl 16947
law 16950
subst 16949 55 1 13764 16951
+ 1 1149
= 16945 16953
refl 15337
law 16955
subst 16954 6948 51 7031 16956
subst 16946 16947 216 16952 16957
spec 15338 1 15339
subst 16944 15337 216 16958 16959
refl 16921
law 16961
subst 16943 15336 216 16960 16962
subst 16925 16926 16918 16941 16963
spec 8341 216 16907
subst 16917 16921 16918 16964 16965
subst 16917 16918 16730 16919 16966
* 216 193
* 8338 6
= 16969 8339
refl 16968
law 16971
subst 16970 193 216 15801 16972
* 1 6
= 16544 16974
refl 16541
law 16976
subst 16975 193 216 15801 16977
subst 16914 16968 16915 16973 16978
subst 16914 16915 16730 16967 16979
refl 16911
law 16981
subst 16913 16541 16730 16980 16982
* 1 16544
= 16545 16984
refl 16542
law 16986
subst 16985 193 216 15801 16987
subst 16727 16911 16731 16983 16988
subst 16727 16731 16539 16910 16989
refl 16543
law 16991
subst 16726 16542 16539 16990 16992
subst 16548 16708 16549 16725 16993
subst 16548 16549 16540 16707 16994
subst 16547 16543 16540 16995 16992
+ 51 216
+ 51 16728
* 16997 16998
+ 51 8338
+ 51 16732
* 17000 17001
= 17002 1
+ 1 16737
+ 51 17004
+ 16998 17005
+ 5 16739
+ 51 17007
+ 17001 17008
= 17009 1
+ 16728 17005
+ 51 17011
+ 16732 17008
+ 51 17013
= 17014 216
= 17013 1
+ 16524 17005
+ 1 17017
+ 339 17008
+ 5 17019
= 17020 8
= 17019 1
+ 16524 17004
+ 51 17023
+ 339 17007
+ 51 17025
= 17026 216
= 17025 1
spec 16761 16737 16762
subst 17028 16755 16537 16766 17029
refl 17024
law 17031
subst 17027 17023 16537 17030 17032
spec 16597 17004 16604
subst 17022 17024 16565 17033 17034
refl 17018
law 17036
subst 17021 17017 16565 17035 17037
spec 16768 17005 16769
subst 17016 17018 16566 17038 17039
subst 17016 16566 16539 16567 17040
refl 17012
law 17042
subst 17015 17011 16539 17041 17043
+ 17001 1
+ 51 16767
= 17045 17046
spec 15198 16728 15199
spec 17047 17005 17048
subst 17010 17012 16540 17044 17049
* 51 16998
* 216 16998
+ 17051 17052
* 51 17001
* 8338 17001
+ 17054 17055
= 17056 1
+ 16998 17052
+ 17001 17055
= 17059 17045
= 17055 1
+ 1 16533
+ 16998 17062
+ 5 16550
+ 17001 17064
= 17065 1
+ 16728 17062
+ 51 17067
+ 16732 17064
+ 51 17069
= 17070 216
= 17069 1
+ 16524 17062
+ 1 17073
+ 339 17064
+ 5 17075
= 17076 8
spec 16761 16533 16762
refl 17074
law 17079
subst 17077 17073 16737 17078 17080
spec 16768 17062 16769
subst 17072 17074 17004 17081 17082
refl 17068
law 17084
subst 17071 17067 17004 17083 17085
spec 17047 17062 17048
subst 17066 17068 17005 17086 17087
* 1 16998
+ 17051 17089
* 5 17001
+ 17054 17091
= 17092 1
+ 16998 17089
+ 17001 17091
= 17095 17045
= 17091 1
+ 52 16810
+ 13225 16812
= 17099 1
+ 1 16810
+ 5 16812
= 17102 8
refl 17101
law 17104
subst 17103 16810 16533 16819 17105
+ 1 16812
= 17099 17107
refl 17098
law 17109
subst 17108 52 1 13286 17110
subst 17100 17101 17062 17106 17111
spec 13293 16728 13294
subst 17097 17098 17062 17112 17113
refl 17094
law 17115
subst 17096 17089 17062 17114 17116
+ 1 17091
= 17092 17118
= 17054 1
+ 6948 16851
+ 6948 16853
= 17122 1
+ 51 16851
+ 51 16853
= 17125 216
refl 17124
law 17127
subst 17126 16851 16728 16880 17128
= 17122 16884
refl 17121
law 17131
subst 17130 6948 51 7031 17132
subst 17123 17124 16998 17129 17133
spec 15338 16728 15339
subst 17120 17121 16998 17134 17135
refl 17090
law 17137
subst 17119 17051 16998 17136 17138
subst 17093 17094 17063 17117 17139
spec 8341 16998 16907
subst 17061 17090 17063 17140 17141
subst 17061 17063 17005 17088 17142
refl 17058
law 17144
subst 17060 17052 17005 17143 17145
+ 1 17055
= 17056 17147
refl 17053
law 17149
subst 17148 17051 16998 17136 17150
subst 17057 17058 17006 17146 17151
* 17000 1
+ 55 8339
= 17153 17154
spec 8342 216 8343
spec 17155 16998 17156
subst 17003 17053 17006 17152 17157
subst 17003 17006 16540 17050 17158
* 193 1
s 17160
* 16997 17161
* 17000 16530
= 17163 17153
= 16530 1
+ 16728 51
+ 16732 51
= 17167 1
+ 51 16524
+ 1 17169
spec 14667 16524 14669
+ 16524 51
+ 1 17172
+ 339 51
+ 5 17174
= 17175 8
= 16595 16932
spec 15 16524 1822
spec 17177 51 17178
refl 17173
law 17180
subst 17176 17172 17169 17179 17181
spec 16768 51 16769
subst 17168 17173 17170 17182 17183
subst 17168 17170 16998 17171 17184
s 16728
= 1 17167
+ 16728 0
s 17188
+ 16732 0
s 17190
= 17191 193
add0 16728
law 17193
refl 17189
law 17195
subst 17192 17188 16728 17194 17196
addS 16728 0
law 17198
subst 17168 17189 17186 17197 17199
refl 17166
law 17201
subst 17187 17166 17186 17200 17202
= 16530 193
= 16529 1
* 216 1
* 8338 5
= 17207 1
+ 55 16524
+ 1149 339
= 17210 16932
refl 17209
law 17212
subst 17211 55 1 13764 17213
spec 8341 1 16907
subst 17208 17209 16728 17214 17215
= 16529 64
refl 17160
law 17218
subst 17217 193 216 15801 17219
subst 17205 17206 16728 17216 17220
refl 17161
law 17222
subst 17204 17160 16728 17221 17223
subst 17165 17186 17166 17203 17224
subst 17165 17166 16998 17185 17225
refl 17162
law 17227
subst 17164 17161 16998 17226 17228
* 1 16530
= 16531 17230
s 193
= 6396 1
+ 216 51
+ 8338 51
= 17235 1
+ 51 7058
+ 51 15755
= 17238 216
refl 17237
law 17240
subst 17239 7058 216 15785 17241
spec 15197 51 15780
subst 17236 17237 16997 17242 17243
s 216
= 1 17235
+ 216 0
s 17247
+ 8338 0
s 17249
= 17250 193
add0 216
law 17252
refl 17248
law 17254
subst 17251 17247 216 17253 17255
addS 216 0
law 17257
subst 17236 17248 17245 17256 17258
refl 17234
law 17260
subst 17246 17234 17245 17259 17261
= 6396 193
refl 17232
law 17264
subst 17263 193 216 15801 17265
subst 17233 17245 17234 17262 17266
subst 17233 17234 16997 17244 17267
* 17232 17161
refl 17269
law 17270
subst 17231 17232 16997 17268 17271
subst 16532 17162 16999 17229 17272
subst 16532 16999 16540 17159 17273
subst 16532 16540 16543 16996 17274
subst 16527 193 5 16528 17275
mp 16520 16521 17276
intro 17277
mp 16517 1822 17278
intro 17279
gen 17280
mp 196 16511 17281
intro 17282
dne 17283
intro 17284
gen 17285
mp 347 16509 17286
intro 17287
spec 198 1 1822
mp 229 3286 1822
mp 2164 17290 3310
intro 17291
mp 192 17289 17292
intro 17293
gen 17294
mp 338 17288 17295
intro 17296
imp 316 89
all 17298
= 11862 17
imp 17300 89
all 17301
imp 17302 89
imp 17303 89
imp 616 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
* 193 5
spec 300 17310 1822
spec 17309 17 17311
imp 624 89
all 17313
imp 17314 89
spec 17313 1 1822
imp 11869 624
* 381 1
+ 17318 5
= 17319 512
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
imp 5872 17324
imp 17325 89
imp 17326 5881
all 17327
= 309 519
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 307 17333
imp 17334 89
= 519 318
imp 17336 89
all 17337
imp 17338 89
imp 17339 89
imp 307 17340
imp 17341 89
imp 17335 17342
all 17343
all 17344
spec 329 112 1822
spec 17345 17 17346
spec 17328 5 17347
spec 17317 1 17348
mp 316 17349 1822
mp 325 17316 17350
intro 17351
mp 17315 1822 17352
intro 17353
gen 17354
mp 17299 17312 17355
intro 17356
dne 17357
gen 17358
gen 17359
gen 17360
mp 336 17297 17361
intro 17362
mp 315 1822 11992
intro 17364
dne 17365
mp 307 1822 17366
mp 313 1822 1822
intro 17368
intro 17369
mp 315 1822 17370
intro 17371
dne 17372
spec 464 1 1822
= 1 12005
subst 17375 309 127 1822 12013
subst 2294 309 318 12014 17376
mp 319 17374 17377
intro 17378
mp 466 1822 17379
intro 17380
gen 17381
mp 312 17373 17382
intro 17383
dne 17384
mp 322 17367 17385
intro 17386
intro 17387
gen 17388
gen 17389
gen 17390
gen 17391
mp 330 17363 17392
intro 17393
= 289 168
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
imp 287 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 299 17404
all 17405
= 7 168
imp 17407 89
all 17408
imp 17409 89
+ 2782 5
= 17411 0
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
imp 17410 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
ind 299
+ 58 0
= 17423 0
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 220 17428
imp 17429 89
spec 17419 0 1822
mp 220 1822 15721
* 193 0
+ 17433 0
= 17434 0
spec 17425 0 1822
* 6 0
+ 17437 0
= 17438 1
mul0 193
law 17440
add0 17433
law 17442
subst 17439 17433 0 17441 17443
mp 17435 17436 17444
intro 17445
mp 17427 17432 17446
intro 17447
mp 17430 17431 17448
intro 17449
mp 17421 17422 17450
+ 571 5
= 17452 283
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
imp 14827 17457
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
mp 293 1822 1822
intro 17463
intro 17464
mp 295 1822 17465
intro 17466
dne 17467
+ 12044 5
= 17469 561
imp 17470 89
all 17471
imp 17472 89
imp 17473 89
imp 14914 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
= 6 283
imp 17480 89
= 6096 561
imp 17482 89
all 17483
imp 17484 89
+ 571 168
= 17486 283
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
imp 17485 17491
imp 17492 89
spec 17477 6 1822
imp 15754 89
= 6101 5
imp 17496 89
all 17497
imp 17498 89
imp 17495 17499
imp 2921 17500
spec 210 6 1822
spec 17501 283 17502
mp 11332 17503 1822
mp 17481 17504 1822
mp 17485 1822 17505
+ 288 6
= 17507 168
spec 17488 1 1822
+ 568 168
= 17510 1
s 289
s 12035
= 17513 193
refl 17512
law 17515
subst 17514 289 17 1822 17516
addS 288 5
law 17518
subst 17511 17512 168 17517 17519
mp 17508 17509 17520
intro 17521
mp 17490 17506 17522
intro 17523
mp 17493 17494 17524
intro 17525
mp 17479 1822 17526
intro 17527
+ 571 0
= 17529 283
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
imp 2704 17534
imp 17535 89
spec 17477 0 1822
spec 220 112 1822
mp 2704 1822 17538
* 283 193
+ 17540 0
= 17541 168
spec 17531 193 1822
+ 12456 0
= 17544 1
+ 288 283
= 12303 1
+ 64 1
+ 64 168
= 17548 17549
= 1 561
= 1 168
refl 6
law 17553
subst 17552 6 283 1822 17554
refl 283
law 17556
subst 17551 283 6 17555 17557
+ 58 6
refl 17559
law 17560
subst 17550 6 283 17558 17561
subst 17547 17507 168 17520 17562
mulS 283 1
law 17564
add0 17540
law 17566
subst 17545 17540 17546 17565 17567
subst 17545 17546 168 17563 17568
mp 17542 17543 17569
intro 17570
mp 17533 17539 17571
intro 17572
mp 17536 17537 17573
intro 17574
mp 17479 1822 17575
intro 17576
mp 17481 17528 17577
intro 17578
dne 17579
mp 17479 1822 17580
intro 17581
gen 17582
mp 292 17468 17583
intro 17584
dne 17585
intro 17586
mp 295 1822 12194
intro 17588
dne 17589
mp 287 17587 17590
mp 17462 1822 17591
intro 17592
gen 17593
mp 298 1822 17594
intro 17595
dne 17596
intro 17597
gen 17598
mp 17406 17451 17599
gen 17600
mp 301 17394 17601
intro 17602
= 8 283
imp 17604 89
all 17605
imp 17606 89
imp 17607 268
imp 229 17608
all 17609
imp 17610 272
imp 17611 89
imp 17612 89
imp 229 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 280 17618
all 17619
= 8 0
imp 17621 89
all 17622
imp 17623 89
imp 17624 268
imp 229 17625
all 17626
imp 17627 200
imp 17628 89
imp 17629 89
imp 229 17630
imp 17631 89
imp 17632 89
all 17633
imp 17634 89
ind 280
= 59 168
imp 17637 89
all 17638
imp 17639 89
imp 17624 17640
imp 229 17641
all 17642
imp 102 89
imp 17643 17644
imp 17645 89
imp 17646 89
imp 220 17647
imp 17648 89
spec 17633 193 1822
= 216 0
imp 17651 89
all 17652
imp 17653 89
spec 181 0 1822
spec 2177 1 2178
spec 2176 0 17656
mp 229 17657 1822
mp 17624 17658 1822
mp 17654 17655 17659
intro 17660
dne 17661
intro 17662
intro 17663
gen 17664
mp 17643 1822 17665
mp 102 17666 11844
intro 17667
mp 17646 17432 17668
intro 17669
mp 17649 17650 17670
intro 17671
mp 17635 17636 17672
= 8 561
imp 17674 89
all 17675
imp 17676 89
imp 17677 268
imp 229 17678
all 17679
imp 635 89
imp 17680 17681
imp 17682 89
imp 17683 89
imp 229 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
* 5 168
= 216 17690
imp 17691 89
all 17692
imp 17693 89
* 17 283
= 59 17695
imp 17696 89
all 17697
imp 17698 89
imp 17607 17699
imp 229 17700
all 17701
= 113 17690
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
imp 17702 17707
imp 17708 89
imp 17709 89
imp 17694 17710
imp 17711 89
spec 17687 16974 1822
spec 235 6 3460
mp 229 17714 1822
spec 220 5 1822
mp 2172 17715 17716
mp 17694 1822 17717
imp 17552 89
= 70 112
imp 17720 89
all 17721
imp 17722 89
= 70 148
imp 17724 89
all 17725
imp 17726 89
imp 17723 17727
spec 249 1 1822
spec 248 5 17729
spec 17728 168 17730
imp 363 416
imp 229 17732
spec 17733 1 1822
mp 229 17734 1822
spec 251 17 15031
spec 209 168 12553
mp 17607 17737 1822
mp 17719 17738 1822
mp 287 17736 17739
mp 264 17735 17740
mp 268 17731 17741
mp 17699 1822 17742
intro 17743
= 64 17690
spec 17697 5 1822
= 5738 17695
subst 2477 1 168 1822 2486
* 1 283
= 288 17749
spec 66 168 1822
spec 17750 5 17751
subst 17747 168 1 17748 17752
mp 17745 17746 17753
intro 17754
mp 17699 1822 17755
intro 17756
mp 17719 17744 17757
intro 17758
dne 17759
intro 17760
intro 17761
gen 17762
mp 17702 1822 17763
= 8 17690
imp 17765 89
all 17766
imp 17767 89
spec 7145 1 7146
spec 12711 16974 17769
mp 121 17770 1822
spec 259 1 1822
spec 258 6 17772
mp 2172 17773 17716
mp 17768 17771 17774
mp 17706 17764 17775
intro 17776
mp 17709 17718 17777
intro 17778
mp 17712 17713 17779
intro 17780
intro 17781
mp 121 1822 1822
intro 17783
intro 17784
mp 273 1822 17785
intro 17786
dne 17787
mp 121 17782 17788
intro 17789
mp 271 1822 1822
intro 17791
intro 17792
mp 273 1822 17793
intro 17794
dne 17795
mp 271 17790 17796
intro 17797
mp 274 1822 1822
intro 17799
intro 17800
mp 276 1822 17801
intro 17802
dne 17803
mp 274 17798 17804
intro 17805
mp 276 1822 11293
intro 17807
dne 17808
mp 229 17806 17809
intro 17810
mp 277 17811 1822
mp 17689 1822 17812
intro 17813
gen 17814
mp 279 1822 17815
intro 17816
dne 17817
intro 17818
gen 17819
mp 17620 17673 17820
gen 17821
mp 282 17603 17822
intro 17823
+ 13228 1
= 17825 69
imp 17826 89
all 17827
imp 17828 89
= 25 13228
imp 17830 89
all 17831
imp 17832 89
= 113 14036
imp 17834 89
all 17835
imp 17836 89
+ 14036 1
= 17838 5
imp 17839 89
all 17840
imp 17841 89
imp 17842 121
imp 17837 17843
spec 12712 13225 12713
spec 17844 59 17845
= 5 13225
spec 12560 13225 12561
= 1 13228
refl 13225
law 17850
subst 17849 13225 5 4161 17851
mp 17847 17848 17852
mp 17833 17846 17853
= 17838 148
imp 17855 89
all 17856
imp 17857 89
imp 229 17858
imp 14849 17859
= 147 1648
imp 17861 89
all 17862
imp 17863 89
imp 108 17864
imp 7245 17865
all 17866
+ 2259 1
= 17868 148
imp 17869 89
all 17870
imp 17871 89
imp 108 17872
imp 2749 17873
all 17874
all 17875
spec 157 5 1822
spec 17876 5 17877
spec 17867 51 17878
spec 17860 1 17879
mp 11324 17880 11326
mp 229 17881 1822
mp 17829 17854 17882
intro 17883
gen 17884
gen 17885
mp 260 17824 17886
intro 17887
+ 4455 1
= 17889 15755
imp 17890 89
all 17891
imp 17892 89
= 4510 18
imp 17894 89
all 17895
imp 17896 89
imp 17897 12709
all 17898
spec 166 5 1822
spec 17899 1 17900
spec 164 51 17901
= 169 15755
imp 17903 89
all 17904
imp 17905 89
= 17889 168
imp 17907 89
all 17908
imp 17909 89
+ 4460 1
= 17911 283
imp 17912 89
all 17913
imp 17914 89
= 17911 5
imp 17916 89
all 17917
imp 17918 89
imp 2921 17919
imp 17915 17920
+ 4497 1
= 17922 17
imp 17923 89
all 17924
imp 17925 89
= 17922 5
imp 17927 89
all 17928
imp 17929 89
imp 108 17930
imp 17926 17931
all 17932
spec 125 15755 1822
spec 17933 6 17934
spec 17921 7058 17935
= 15755 6
imp 15758 17919
spec 110 15755 1822
spec 17938 6 17939
subst 17552 6 8338 15773 17554
subst 15758 8338 6 17941 15756
mp 17937 17940 17942
mp 17910 17936 17943
= 7 15755
imp 17945 89
all 17946
imp 17947 89
imp 186 2921
imp 2766 17949
spec 5332 193 5333
spec 17950 7058 17951
mp 173 17952 1822
= 193 7058
imp 15783 186
spec 110 193 1822
spec 17955 7058 17956
subst 15786 7058 216 15785 15799
subst 15783 216 7058 17958 15801
mp 17954 17957 17959
mp 17948 17953 17960
mp 17906 17944 17961
mp 17893 17902 17962
intro 17963
gen 17964
gen 17965
mp 253 17888 17966
intro 17967
= 2236 348
imp 17969 89
all 17970
imp 17971 89
* 112 64
= 17973 69
spec 17970 64 1822
* 127 13855
= 17976 1
* 238 5
* 1648 17
= 17979 5738
refl 17978
law 17981
subst 17980 238 17 1822 17982
= 1 17979
spec 4376 5 4382
subst 17984 17978 17973 17985 17982
subst 17977 17978 69 17983 17986
mp 17974 17975 17987
intro 17988
mp 17972 1822 17989
intro 17990
gen 17991
mp 241 1822 17992
intro 17993
dne 17994
intro 17995
gen 17996
gen 17997
gen 17998
mp 250 17968 17999
intro 18000
+ 6948 1
= 18002 69
imp 18003 89
all 18004
imp 18005 89
= 216 6948
imp 18007 89
all 18008
imp 18009 89
= 18002 5
imp 18011 89
all 18012
imp 18013 89
imp 18014 229
imp 18010 18015
spec 2177 6948 2178
spec 18016 59 18017
= 51 6948
imp 7348 229
spec 110 51 1822
spec 18020 6948 18021
= 1 6948
refl 6948
law 18024
subst 18023 6948 51 7031 18025
mp 18019 18022 18026
mp 18010 18018 18027
= 18002 148
imp 18029 89
all 18030
imp 18031 89
imp 229 18032
imp 493 18033
= 12768 1648
imp 18035 89
all 18036
imp 18037 89
imp 108 18038
imp 359 18039
all 18040
spec 12783 5 12784
spec 18041 51 18042
spec 18034 1 18043
mp 225 18044 1822
mp 229 18045 1822
mp 18006 18028 18046
intro 18047
intro 18048
gen 18049
gen 18050
mp 237 18001 18051
intro 18052
gen 2185
mp 221 18053 18054
intro 18055
spec 5332 1 5333
spec 14804 5 18057
spec 6380 1 6381
mp 108 18059 1822
mp 187 18060 1822
mp 186 18058 18061
mp 204 18062 1822
mp 7081 7082 18063
intro 18064
dne 18065
intro 18066
intro 18067
gen 18068
gen 18069
mp 215 18056 18070
intro 18071
mp 192 17289 1822
spec 965 1 1822
+ 561 5
= 18075 1
= 1 133
refl 135
law 18078
subst 18077 135 17 1822 18079
subst 1729 17 135 18080 2196
= 18075 128
+ 51 4456
+ 112 193
+ 127 6
= 1 18085
= 18085 1
+ 127 8338
= 18088 1
+ 51 4509
= 18090 216
spec 13612 1 13613
refl 4488
law 18093
subst 18091 113 4456 18092 18094
+ 127 216
+ 51 128
= 18096 18097
spec 13624 51 13625
spec 18098 1 18099
subst 18089 4488 18083 18095 18100
= 18085 128
refl 18084
law 18103
subst 18102 193 216 15801 18104
subst 18087 4487 18083 18101 18105
subst 18086 18084 18083 18106 18104
+ 4432 1
+ 4485 5
= 18109 1
+ 4485 1
= 18111 18097
spec 15198 112 15199
spec 18112 1 18113
subst 18110 4488 18083 18095 18114
= 18075 13
refl 665
law 18117
subst 18116 283 4432 14210 18118
subst 18076 18108 18083 18115 18119
subst 18076 18083 18084 18107 18120
subst 18082 193 5 16528 18121
subst 18076 135 17 18081 18122
mp 7553 18074 18123
intro 18124
mp 967 1822 18125
intro 18126
gen 18127
mp 196 18073 18128
intro 18129
dne 18130
mp 7556 1822 18131
intro 18132
= 112 113
subst 18134 0 1 3310 4200
subst 2585 25 5 1822 18135
mp 37 1822 18136
intro 18137
dne 18138
mp 7556 1822 18139
intro 18140
mp 192 18133 18141
intro 18142
dne 18143
mp 7556 1822 18144
intro 18145
gen 18146
mp 107 1822 18147
intro 18148
dne 18149
intro 18150
intro 18151
gen 18152
gen 18153
mp 211 18072 18154
intro 18155
imp 186 89
= 8 168
imp 18158 89
all 18159
imp 18160 89
imp 18157 18161
all 18162
imp 206 18163
all 18164
imp 97 89
imp 18166 17624
all 18167
ind 206
mp 97 1822 2184
intro 18170
dne 18171
intro 18172
gen 18173
mp 18168 18169 18174
= 25 283
imp 18176 89
all 18177
imp 18178 89
spec 175 1 1822
spec 174 17 18180
imp 17681 363
spec 18182 1 1822
imp 635 2729
spec 175 17 1822
spec 18184 1 18185
mp 121 18186 1822
subst 2708 193 5 16528 18187
mp 7556 1822 18188
intro 18189
mp 272 18183 18190
mp 264 18181 18191
subst 17677 193 5 16528 18192
mp 18179 1822 18193
intro 18194
gen 18195
mp 196 18073 18196
intro 18197
dne 18198
mp 18161 1822 18199
intro 18200
spec 97 6 1822
subst 17607 0 1 3310 18202
mp 18161 1822 18203
intro 18204
mp 192 18201 18205
intro 18206
dne 18207
intro 18208
gen 18209
intro 18210
gen 18211
mp 18165 18175 18212
mp 207 18156 18213
intro 18214
= 193 0
imp 18216 89
= 6 193
imp 18218 89
all 18219
imp 18220 89
imp 18217 18221
imp 198 18222
all 18223
= 0 0
imp 18225 89
= 0 193
imp 18227 89
all 18228
imp 18229 89
imp 18226 18230
ind 198
mp 18225 1822 2420
intro 18233
dne 18234
intro 18235
mp 18231 18232 18236
= 193 193
spec 18219 1 1822
refl 193
law 18240
mp 18238 18239 18241
intro 18242
intro 18243
intro 18244
gen 18245
mp 18224 18237 18246
mp 199 18215 18247
intro 18248
mp 186 18058 1822
spec 110 1 1822
spec 109 5 18251
subst 1780 5 1 1822 3458
mp 2477 18252 18253
mp 204 18250 18254
mp 7081 7082 18255
intro 18256
intro 18257
gen 18258
gen 18259
mp 190 18249 18260
intro 18261
nz 1
law 18263
+ 5 193
= 18265 15759
+ 1 6
= 18267 7040
= 6 0
imp 18268 18269
+ 1 168
= 18271 13
= 168 5
imp 18272 18273
all 18274
spec 46 193 1822
spec 18275 0 18276
spec 18270 5 18277
+ 17 6
= 18279 1
= 1 4193
refl 15759
law 18282
subst 18281 15759 5 15763 18283
subst 15739 5 15759 18284 1822
+ 17 8338
= 18286 1
+ 17 216
= 18288 15748
spec 13466 51 13467
spec 18289 1 18290
subst 18287 14666 15736 15746 18291
= 18279 25
refl 18265
law 18294
subst 18293 193 216 15801 18295
subst 18280 14665 15736 18292 18296
subst 18280 15736 7 15778 18297
subst 18280 7 15759 18285 18298
mp 18266 18278 18299
mp 18216 18264 18300
mp 89 1822 18301
intro 18302
gen 18303
mp 179 1822 18304
intro 18305
dne 18306
intro 18307
gen 18308
mp 182 18262 18309
intro 18310
spec 2764 1 1822
= 8626 193
= 1 135
refl 25
law 18315
subst 18314 25 5 1822 18316
subst 1780 5 25 18317 3458
= 8626 1
+ 51 42
s 25
= 1 8627
= 8627 1
+ 42 51
+ 5 112
+ 18325 51
= 18326 1
+ 1 4430
spec 14667 17 14669
+ 1 4455
+ 5 4460
= 18331 8
refl 18330
law 18333
subst 18332 4455 4430 4459 18334
+ 18325 1
= 18336 13464
spec 22 17 10614
spec 18337 51 18338
subst 18327 18330 18328 18335 18339
subst 18327 18328 18320 18329 18340
s 42
= 1 18326
+ 42 0
s 18344
+ 18325 0
s 18346
= 18347 193
add0 42
law 18349
refl 18345
law 18351
subst 18348 18344 42 18350 18352
addS 42 0
law 18354
subst 18327 18345 18342 18353 18355
refl 18324
law 18357
subst 18343 18324 18342 18356 18358
= 8627 193
spec 4457 1 4458
refl 18321
law 18362
subst 18360 25 42 18361 18363
subst 18323 18342 18324 18359 18364
subst 18323 18324 18320 18341 18365
subst 18322 18321 18320 18366 18363
+ 4432 5
= 18368 1
+ 51 135
= 18370 216
refl 15748
law 18372
subst 18371 25 42 18361 18373
= 18108 4488
spec 15198 17 15199
spec 18375 1 18376
subst 18369 15748 18320 18374 18377
= 8626 13
refl 169
law 18380
subst 18379 168 4430 4475 18381
subst 18319 15747 18320 18378 18382
subst 18319 18320 18321 18367 18383
subst 18313 25 5 18318 18384
mp 170 18312 18385
intro 18386
mp 2766 1822 18387
intro 18388
gen 18389
mp 107 1822 18390
intro 18391
dne 18392
intro 18393
gen 18394
gen 18395
mp 176 18311 18396
intro 18397
spec 130 1 1822
+ 113 5
= 18400 18
= 4510 113
= 4509 112
imp 18402 18403
= 10833 8
= 10832 5
imp 18405 18406
all 18407
spec 40 113 1822
spec 18408 17 18409
spec 18404 5 18410
+ 4509 17
= 18412 1
+ 1 18325
+ 133 5
= 1 18415
= 18415 1
+ 4425 5
= 18418 1
+ 5 4456
spec 32 112 13482
+ 17 4509
= 18422 25
refl 13464
law 18424
subst 18423 113 4456 18092 18425
+ 4425 1
+ 17 128
= 18427 18428
spec 13133 112 13134
spec 18429 1 18430
subst 18419 13464 18420 18426 18431
subst 18419 18420 18414 18421 18432
= 18415 13
spec 13612 5 13613
refl 159
law 18436
subst 18434 135 18325 18435 18437
subst 18417 18336 18414 18433 18438
subst 18416 159 18414 18439 18437
+ 4456 5
+ 5 127
+ 18442 17
= 18443 1
+ 1 135
+ 5 133
= 18446 8
refl 18445
law 18448
subst 18447 135 18325 18435 18449
+ 18442 1
= 18451 4491
spec 22 112 10614
spec 18452 5 18453
subst 18444 18445 18414 18450 18454
= 18412 42
refl 18400
law 18457
subst 18456 113 4456 18092 18458
subst 18413 18441 18414 18455 18459
subst 18413 18414 159 18440 18460
subst 18413 159 18 1822 18461
mp 18401 18411 18462
mp 114 18399 18463
intro 18464
mp 132 1822 18465
intro 18466
gen 18467
mp 162 1822 18468
intro 18469
dne 18470
intro 18471
gen 18472
gen 18473
gen 18474
mp 167 18398 18475
intro 18476
= 2564 146
imp 18478 89
all 18479
imp 18480 89
= 1839 1521
imp 18482 89
all 18483
imp 18484 89
+ 6978 2236
+ 1521 18486
= 18487 146
spec 18483 18486 1822
+ 5907 64
+ 1838 18490
= 18491 942
= 1 13020
refl 475
law 18494
subst 18493 475 127 1822 18495
subst 2115 127 475 18496 2889
* 13020 5
+ 5907 18498
+ 1838 18499
* 13020 1
= 18500 18501
= 1 4509
refl 113
law 18504
subst 18503 113 17 1822 18505
subst 1729 17 113 18506 2196
= 18500 1
+ 6978 1282
+ 2950 18509
+ 64 18510
* 475 113
* 13020 4509
= 1 18513
= 18513 1
+ 5 364
* 18516 4456
+ 17 512
* 18518 18442
= 18519 1
+ 64 6978
+ 2950 1282
+ 18521 18522
+ 13855 5907
+ 1321 5815
+ 18524 18525
= 18526 1
+ 6978 18522
+ 64 18528
+ 5907 18525
+ 13855 18530
= 18531 13873
+ 5907 13103
+ 1321 15183
= 18533 18534
spec 16203 2950 16204
spec 18535 1282 18536
refl 18529
law 18538
subst 18532 18528 18510 18537 18539
+ 18524 1
+ 13855 15183
= 18541 18542
spec 13983 6978 13984
spec 18543 18522 18544
subst 18527 18529 18511 18540 18545
* 5 4456
* 364 4456
+ 18547 18548
* 17 18442
* 512 18442
+ 18550 18551
= 18552 1
+ 18521 18548
+ 18524 18551
= 18555 18541
= 18551 1
+ 3514 1521
+ 2288 1838
= 18559 1
+ 2950 1521
+ 1321 1838
= 18562 13103
refl 18561
law 18564
subst 18563 1521 1282 2011 18565
+ 1 1838
= 18559 18567
refl 18558
law 18569
subst 18568 3514 2950 13694 18570
subst 18560 18561 18522 18566 18571
* 512 8
+ 2288 1786
= 18573 18574
* 519 8
+ 1874 2043
= 18576 18577
all 18578
spec 74 364 1822
spec 18579 1 18580
spec 18575 112 18581
subst 18557 18558 18522 18572 18582
refl 18554
law 18584
subst 18556 18548 18522 18583 18585
+ 1 18551
= 18552 18587
= 18550 1
+ 59 6978
+ 69 5907
= 18591 16042
refl 18590
law 18593
subst 18592 59 64 15243 18594
spec 13242 1 13243
spec 72 112 18596
subst 18589 18590 18521 18595 18597
refl 18549
law 18599
subst 18588 18547 18521 18598 18600
subst 18553 18554 18523 18586 18601
* 18518 1
+ 70 1786
= 18603 18604
* 135 1
+ 238 59
= 18606 18607
all 18608
spec 80 5 1822
spec 18609 364 18610
spec 18605 4456 18611
subst 18520 18549 18523 18602 18612
subst 18520 18523 18511 18546 18613
* 18516 113
* 18518 4509
= 18616 18603
refl 18615
law 18618
subst 18617 113 4456 18092 18619
* 1 4509
= 18513 18621
spec 13334 5 13335
refl 18512
law 18624
subst 18622 475 18516 18623 18625
subst 18515 18615 18517 18620 18626
subst 18515 18517 18511 18614 18627
subst 18514 18512 18511 18628 18625
+ 2950 6978
+ 64 18630
+ 1282 18631
+ 1321 5907
+ 13855 18633
+ 5815 18634
= 18635 1
+ 1282 18630
+ 64 18637
+ 5815 18633
+ 13855 18639
= 18640 13873
= 18639 1
+ 1282 6978
+ 2950 18643
+ 5815 5907
+ 1321 18645
= 18646 13103
+ 5815 1
+ 1 5815
= 18648 18649
spec 15 1282 1822
spec 18650 6978 18651
refl 18644
law 18653
subst 18647 18643 18509 18652 18654
+ 5815 13103
+ 1321 18648
= 18656 18657
+ 5842 8
+ 5842 1
+ 5 18660
= 18659 18661
all 18662
spec 34 1282 1822
spec 18663 2950 18664
spec 18658 6978 18665
subst 18642 18644 18510 18655 18666
refl 18638
law 18668
subst 18641 18637 18510 18667 18669
+ 5815 13873
+ 13855 18648
= 18671 18672
spec 18663 64 18664
spec 18673 18630 18674
subst 18636 18638 18511 18670 18675
* 475 1
+ 6978 18677
+ 1282 18678
+ 5815 18499
= 18680 18648
= 18499 1
+ 64 2950
+ 6978 18683
+ 13855 1321
+ 5907 18685
= 18686 1
+ 6978 2950
+ 64 18688
+ 5907 1321
+ 13855 18690
= 18691 13873
spec 16043 2950 16044
refl 18689
law 18694
subst 18692 18688 18630 18693 18695
+ 5907 13873
= 18697 18542
spec 16203 64 16204
spec 18698 2950 18699
subst 18687 18689 18631 18696 18700
= 18499 15183
= 18498 1
* 18516 1
* 18518 5
= 18705 1
+ 59 3514
+ 69 2288
= 18708 1
+ 64 3514
+ 13855 2288
= 18711 13873
refl 18710
law 18713
subst 18712 3514 2950 13694 18714
= 18708 13698
refl 18707
law 18717
subst 18716 59 64 15243 18718
subst 18709 18710 18683 18715 18719
spec 18605 1 18611
subst 18706 18707 18683 18720 18721
= 18498 64
refl 18677
law 18724
subst 18723 475 18516 18623 18725
subst 18703 18704 18683 18722 18726
refl 18678
law 18728
subst 18702 18677 18683 18727 18729
subst 18682 18684 18631 18701 18730
refl 18679
law 18732
subst 18681 18678 18631 18731 18733
+ 1 18499
= 18500 18735
+ 1521 18678
refl 18737
law 18738
subst 18736 1521 1282 2011 18739
subst 18508 18679 18632 18734 18740
subst 18508 18632 18511 18676 18741
subst 18508 18511 18512 18629 18742
subst 18502 113 17 18507 18743
subst 18492 475 127 18497 18744
mp 18488 18489 18745
intro 18746
mp 18485 1822 18747
intro 18748
gen 18749
mp 116 1822 18750
intro 18751
dne 18752
mp 18481 1822 18753
intro 18754
gen 18755
mp 131 1822 18756
intro 18757
dne 18758
intro 18759
intro 18760
gen 18761
gen 18762
gen 18763
gen 18764
mp 158 18477 18765
intro 18766
+ 4422 1
= 18768 133
imp 18769 89
all 18770
imp 18771 89
+ 1524 1
= 18773 4422
imp 18774 89
all 18775
imp 18776 89
+ 4422 8
= 18778 133
spec 18775 8 1822
+ 1524 18
= 18781 4456
+ 13020 1
= 18781 18783
= 18781 1
+ 5 4482
+ 1 18786
+ 475 113
+ 13020 4509
= 1 18789
= 18789 1
+ 18516 4456
+ 18518 18442
= 18793 1
+ 1 4482
+ 5 18795
spec 32 4482 13482
+ 364 4456
+ 5 18798
+ 512 18442
+ 17 18800
= 18801 25
= 18800 1
+ 1 4422
+ 5 1524
= 18805 8
spec 13334 112 13335
refl 18804
law 18808
subst 18806 4422 4482 18807 18809
+ 519 8
+ 5 3152
= 18811 18812
all 18813
spec 34 364 1822
spec 18814 1 18815
spec 4447 112 18816
subst 18803 18804 18795 18810 18817
refl 18799
law 18819
subst 18802 18798 18795 18818 18820
+ 18518 1
+ 17 2750
= 18822 18823
spec 13133 364 13134
spec 18824 4456 18825
subst 18794 18799 18796 18821 18826
subst 18794 18796 18787 18797 18827
+ 18516 113
+ 18518 4509
= 18830 18822
refl 18829
law 18832
subst 18831 113 4456 18092 18833
+ 1 4509
= 18789 18835
refl 18788
law 18837
subst 18836 475 18516 18623 18838
subst 18791 18829 18792 18834 18839
subst 18791 18792 18787 18828 18840
subst 18790 18788 18787 18841 18838
+ 4482 13
+ 127 512
+ 18844 13183
= 18845 1
+ 1 18516
+ 112 18847
+ 5 18518
+ 127 18849
= 18850 1
+ 112 18516
+ 1 18852
+ 127 18518
+ 5 18854
= 18855 8
+ 127 25
= 18857 18428
spec 13624 5 13625
spec 18858 364 18859
refl 18853
law 18861
subst 18856 18852 18786 18860 18862
spec 4492 18516 13632
subst 18851 18853 18787 18863 18864
+ 364 13
+ 112 18866
+ 512 13183
+ 127 18868
= 18869 128
= 18868 1
+ 1 475
+ 5 13020
= 18873 8
refl 18872
law 18875
subst 18874 475 18516 18623 18876
spec 4447 5 18816
subst 18871 18872 18847 18877 18878
refl 18867
law 18880
subst 18870 18866 18847 18879 18881
+ 18844 1
+ 127 2750
= 18883 18884
+ 475 1
= 18886 13621
all 18887
spec 23 112 1822
spec 18888 364 18889
spec 18885 13 18890
subst 18846 18867 18848 18882 18891
subst 18846 18848 18787 18865 18892
+ 4482 8
+ 18844 18
= 18895 18883
refl 18894
law 18897
subst 18896 8 13 13424 18898
+ 1 18
= 18781 18900
refl 18778
law 18902
subst 18901 4422 4482 18807 18903
subst 18785 18894 18843 18899 18904
subst 18785 18843 18787 18893 18905
subst 18785 18787 18788 18842 18906
subst 18784 113 17 18507 18907
subst 18782 475 127 18497 18908
mp 18779 18780 18909
intro 18910
mp 18777 1822 18911
intro 18912
gen 18913
mp 116 1822 18914
intro 18915
dne 18916
mp 18772 1822 18917
intro 18918
gen 18919
mp 131 1822 18920
intro 18921
dne 18922
intro 18923
intro 18924
gen 18925
gen 18926
gen 18927
gen 18928
mp 145 18767 18929
intro 18930
= 4490 17
spec 2747 8 1822
+ 364 18
= 18934 1
= 18934 13
= 1 10832
subst 18937 4509 112 1822 10954
subst 1799 112 4509 18938 10577
+ 1 18442
+ 10832 5
= 1 18941
= 18941 1
+ 11130 5
= 18944 1
+ 5 2876
spec 32 127 13482
+ 17 475
= 18948 25
spec 2004 1 2005
refl 4491
law 18951
subst 18949 128 2876 18950 18952
+ 11130 1
+ 17 2002
= 18954 18955
spec 13133 127 13134
spec 18956 1 18957
subst 18945 4491 18946 18953 18958
subst 18945 18946 18940 18947 18959
= 18941 13
spec 2004 5 2005
refl 4510
law 18963
subst 18961 4509 18442 18962 18964
subst 18943 18451 18940 18960 18965
subst 18942 4510 18940 18966 18964
+ 127 13
+ 364 13183
= 18969 1
+ 5 10832
= 18971 8
refl 18835
law 18973
subst 18972 4509 18442 18962 18974
spec 4448 1 4449
spec 13623 5 18976
subst 18970 18835 18940 18975 18977
= 18934 2002
refl 4490
law 18980
subst 18979 8 13 13424 18981
subst 18935 18968 18940 18978 18982
subst 18935 18940 4510 18967 18983
subst 18936 4509 112 18939 18984
subst 18935 113 17 18507 18985
mp 18932 18933 18986
intro 18987
mp 2749 1822 18988
intro 18989
gen 18990
mp 116 1822 18991
intro 18992
dne 18993
mp 12709 1822 18994
intro 18995
gen 18996
mp 116 1822 18997
intro 18998
dne 18999
intro 19000
intro 19001
gen 19002
gen 19003
gen 19004
mp 126 18931 19005
intro 19006
= 15759 1
spec 106 0 1822
= 4193 1
subst 19010 5 1 1822 15763
mp 19008 19009 19011
intro 19012
intro 19013
gen 19014
gen 19015
mp 111 19007 19016
intro 19017
= 7058 193
spec 100 51 1822
= 1 6
subst 19021 193 216 15801 18241
subst 15787 216 193 19022 15785
mp 19019 19020 19023
intro 19024
gen 19025
mp 103 19018 19026
intro 19027
spec 95 1 1822
spec 3 1 1822
mp 3 19029 19030
intro 19031
gen 19032
mp 98 19028 19033
intro 19034
= 7040 1
spec 90 0 1822
mp 19036 19037 15791
intro 19038
gen 19039
mp 93 19035 19040
intro 19041
* 69 193
* 5 193
* 17 19044
= 19043 19045
imp 84 19046
all 19047
* 59 0
* 1 0
* 5 19050
= 19049 19051
ind 84
* 69 0
= 19054 1
* 5 0
= 7171 70
= 1 19056
mul0 1
law 19059
refl 19050
law 19061
subst 19058 19050 0 19060 19062
refl 19056
law 19064
subst 19057 0 19050 19063 19065
= 1 7171
mul0 5
law 19068
subst 19067 19056 0 19069 19065
subst 2164 19056 19051 19066 19070
mul0 59
law 19072
subst 19055 0 19051 19071 19073
mp 19052 19053 19074
* 348 6
= 19076 1
+ 82 69
* 348 5
+ 19079 348
= 19080 1
+ 83 69
+ 16451 348
= 19083 1
+ 59 5
* 17 19085
+ 69 17
* 112 19087
= 19088 238
* 17 6
= 1 19090
mulS 5 1
law 19092
refl 19044
law 19094
subst 19091 19044 19085 19093 19095
refl 19086
law 19097
subst 19089 19085 19044 19096 19098
= 1 19088
* 112 1705
+ 16451 238
= 19101 19102
spec 14049 59 14050
spec 19103 5 19104
subst 19100 19086 19082 19105 19098
subst 19084 19086 19045 19099 19106
= 19080 15541
refl 19078
law 19109
subst 19108 82 83 1822 19110
subst 19081 19082 19045 19107 19111
mulS 69 1
law 19113
subst 19077 19078 19045 19112 19114
intro 19115
gen 19116
mp 19048 19075 19117
gen 19118
gen 19119
mp 87 19042 19120
intro 19121
* 8290 5
= 19123 1
* 1 18
* 5 8290
= 19126 1
+ 5738 64
+ 6978 13855
= 19129 1
+ 70 64
+ 148 13855
= 19132 1687
spec 66 1 1822
spec 65 5 19134
refl 19131
law 19136
subst 19133 64 59 19135 19137
+ 1 13855
= 19129 19139
spec 65 17 19134
refl 19128
law 19142
subst 19140 5738 70 19141 19143
subst 19130 19131 77 19138 19144
* 5 113
+ 6978 59
= 19146 19147
spec 73 17 13278
spec 19148 5 19149
subst 19127 19128 77 19145 19150
* 8290 1
* 1 8290
= 19152 19153
spec 66 18 1822
spec 19154 1 19155
subst 19124 19125 77 19151 19156
gen 19157
gen 19158
gen 19159
mp 81 19122 19160
intro 19161
* 17 18265
* 17 193
+ 69 19164
= 19163 19165
imp 72 19166
all 19167
* 5 7040
+ 59 19056
= 19169 19170
ind 72
* 17 15759
= 19173 1
= 69 1
+ 59 0
+ 69 0
= 19177 1705
refl 19176
law 19179
subst 19178 0 19056 19070 19180
= 1 19177
add0 59
law 19183
subst 19182 19176 59 19184 19180
subst 19175 19176 19170 19181 19185
= 19173 70
refl 19169
law 19188
subst 19187 7040 1 15791 19189
subst 19174 59 19170 19186 19190
mp 19171 19172 19191
* 112 18279
= 19193 1
* 17 9
s 18
* 112 19196
= 19197 1
+ 68 17
* 112 18
+ 19200 112
= 19201 1
+ 71 17
+ 348 148
+ 19204 112
= 19205 1
+ 70 17
+ 69 19207
+ 148 112
+ 348 19209
= 19210 1674
* 112 6
= 1 19212
mulS 17 1
law 19214
refl 19164
law 19216
subst 19213 19164 19207 19215 19217
refl 19208
law 19219
subst 19211 19207 19164 19218 19220
+ 19204 1
+ 348 1687
= 19222 19223
+ 2549 1
+ 1638 8
= 19225 19226
all 19227
spec 23 69 1822
spec 19228 70 19229
spec 19224 17 19230
subst 19206 19208 19165 19221 19231
= 19201 4456
refl 19199
law 19234
subst 19233 68 71 1822 19235
subst 19202 19203 19165 19232 19236
mulS 17 8
law 19238
subst 19198 19199 19165 19237 19239
= 19193 238
addS 5 1
law 19242
refl 19163
law 19244
subst 19241 18265 9 19243 19245
subst 19194 19195 19165 19240 19246
intro 19247
gen 19248
mp 19168 19192 19249
gen 19250
gen 19251
mp 75 19162 19252
intro 19253
= 19044 17310
imp 65 19255
all 19256
= 19050 48
ind 65
= 19056 1
* 0 5
= 1 19261
spec 49 1 1822
refl 48
law 19264
subst 19262 48 0 19263 19265
subst 19260 0 48 19266 19060
mp 19258 19259 19267
= 19090 1
= 19087 1
+ 64 5
* 6 17
= 1 19272
spec 62 1 1822
spec 61 5 19274
refl 17310
law 19276
subst 19273 17310 19271 19275 19277
= 19087 42
refl 19085
law 19280
subst 19279 59 64 1822 19281
subst 19270 19271 17310 19278 19282
subst 19269 19085 17310 19283 19093
intro 19284
gen 19285
mp 19257 19268 19286
gen 19287
mp 67 19254 19288
intro 19289
* 6 193
+ 19044 193
= 19291 19292
imp 61 19293
all 19294
+ 19050 0
= 17433 19296
ind 61
= 17437 1
+ 19056 0
= 1 19300
add0 19050
law 19302
refl 19296
law 19304
subst 19301 19296 19050 19303 19305
subst 2164 19050 19296 19306 19063
subst 19299 0 19296 19307 17441
mp 19297 19298 19308
* 168 6
= 19310 1
+ 2779 168
= 19312 1
+ 60 6
+ 69 5
+ 19315 168
= 19316 1
+ 60 5
s 19318
+ 19315 17
s 19320
= 19321 1
+ 19085 1
s 19323
+ 19087 5
s 19325
= 19326 1
+ 19085 193
+ 19087 6
= 19329 18267
refl 19328
law 19331
subst 19330 19085 19044 19096 19332
= 1 19329
addS 19085 1
law 19335
subst 19334 19328 19324 19336 19332
subst 19327 19328 19292 19333 19337
= 19321 193
+ 19315 1
+ 1705 5
= 19340 19341
+ 445 1
+ 1674 5
= 19343 19344
all 19345
spec 29 59 1822
spec 19346 1 19347
spec 19342 5 19348
refl 19319
law 19350
subst 19339 19318 19323 19349 19351
subst 19322 19324 19292 19338 19352
addS 60 5
law 19354
subst 19317 19319 19292 19353 19355
= 19312 18271
subst 19357 58 60 1822 17561
subst 19313 19314 19292 19356 19358
mulS 6 1
law 19360
subst 19311 17559 19292 19359 19361
intro 19362
gen 19363
mp 19295 19309 19364
gen 19365
mp 63 19290 19366
intro 19367
* 51 193
= 19369 193
imp 56 19370
all 19371
* 51 0
= 19373 0
ind 56
mul0 51
law 19376
mp 19374 19375 19377
* 51 6
= 19379 1
+ 55 51
+ 1149 51
= 19382 1
+ 55 0
s 19384
+ 1149 0
s 19386
= 19387 1
s 55
= 1150 193
refl 19389
law 19391
subst 19390 55 1 1822 19392
= 19387 193
add0 55
law 19395
refl 19385
law 19397
subst 19394 19384 55 19396 19398
subst 19388 19389 193 19393 19399
addS 55 0
law 19401
subst 19383 19385 193 19400 19402
mulS 51 1
law 19404
subst 19380 19381 193 19403 19405
intro 19406
gen 19407
mp 19372 19378 19408
mp 57 19368 19409
intro 19410
= 13225 1
+ 19050 1
+ 19056 5
= 19414 1
= 19414 13
refl 19413
law 19417
subst 19416 19050 0 19060 19418
subst 19415 2 1 19030 19419
mulS 1 0
law 19421
subst 19412 19413 1 19420 19422
gen 19423
mp 54 19411 19424
intro 19425
* 0 193
= 19427 0
imp 49 19428
all 19429
* 0 0
= 19431 0
ind 49
mul0 0
law 19434
mp 19432 19433 19435
* 0 6
= 19437 1
+ 48 0
+ 19261 0
= 19440 1
add0 48
law 19442
subst 19441 48 0 1822 19443
mulS 0 1
law 19445
subst 19438 19439 0 19444 19446
intro 19447
gen 19448
mp 19430 19436 19449
mp 50 19426 19450
intro 19451
= 113 25
imp 19453 2245
= 128 8
imp 19455 2315
all 19456
spec 40 17 1822
spec 19457 5 19458
spec 19454 1 19459
= 135 1
= 18325 1
spec 14 5 15784
subst 19462 13 8 19463 1822
subst 19461 42 8 19464 18361
mp 36 19460 19465
intro 19466
gen 19467
gen 19468
gen 19469
mp 47 19452 19470
intro 19471
+ 17 193
= 19473 18265
imp 19474 37
imp 38 19475
all 19476
= 15759 7040
imp 19478 104
ind 38
subst 19010 7040 1 15791 1822
subst 1655 15759 1 19481 18284
intro 19482
mp 19479 19480 19483
= 18321 9
inj 25 8
law 19486
+ 112 6
= 19488 1
subst 19489 18265 9 19243 1822
= 1 19488
addS 17 1
law 19492
refl 19473
law 19494
subst 19491 19473 18321 19493 19495
subst 18323 19473 9 19490 19496
mp 19485 19487 19497
mp 36 1822 19498
intro 19499
intro 19500
gen 19501
mp 19477 19484 19502
gen 19503
gen 19504
mp 41 19472 19505
intro 19506
+ 112 18
= 19508 1
+ 8290 5
= 19510 1
+ 13183 1
+ 17 112
+ 19513 1
= 19514 13900
spec 13133 17 13134
spec 19515 1 19516
= 19510 13
spec 4457 5 4458
refl 19
law 19520
subst 19518 18 13183 19519 19521
subst 19511 19512 31 19517 19522
= 1 19510
+ 8290 1
= 19525 13899
spec 4512 5 4513
spec 19526 1 19527
subst 19524 19 20 19528 19521
subst 19509 19 31 19523 19529
gen 19530
gen 19531
gen 19532
mp 35 19507 19533
intro 19534
+ 17 13
+ 135 17
= 1 19537
spec 4512 1 4513
spec 13132 5 19539
refl 26
law 19541
subst 19538 26 19536 19540 19542
= 19508 113
refl 20
law 19545
subst 19544 8 13 13424 19546
subst 19509 19536 26 19543 19547
subst 19511 20 26 19548 19528
gen 19549
gen 19550
gen 19551
mp 30 19535 19552
intro 19553
+ 18 193
+ 17 18265
= 19555 19556
imp 21 19557
all 19558
+ 8 0
+ 5 7040
= 19560 19561
ind 21
+ 18 0
= 19564 1
= 18 25
= 1 15759
refl 7040
law 19568
subst 19567 7040 1 15791 19569
refl 8
law 19571
subst 19566 1 7040 19570 19572
add0 8
law 19574
subst 19565 8 19561 19573 19575
mp 19562 19563 19576
+ 8290 6
= 19578 1
s 19
s 19510
= 19581 1
s 20
s 19508
= 19584 1
+ 17 9
+ 112 19196
= 19587 113
= 1 18279
subst 19589 18265 9 19243 18295
refl 19586
law 19591
subst 19588 9 18265 19590 19592
= 1 19587
addS 17 8
law 19595
subst 19594 19586 19583 19596 19592
subst 19585 19586 19556 19593 19597
= 19581 193
refl 19580
law 19600
subst 19599 19 20 1822 19601
subst 19582 19583 19556 19598 19602
addS 18 1
law 19604
subst 19579 19580 19556 19603 19605
intro 19606
gen 19607
mp 19559 19577 19608
gen 19609
gen 19610
mp 24 19554 19611
intro 19612
= 18265 15731
imp 14 19614
all 19615
= 7040 2
ind 14
+ 0 5
= 1 19619
refl 2
law 19621
subst 19620 2 1 19030 19622
subst 19008 1 2 19623 15791
mp 19617 19618 19624
= 19196 1
s 13
= 1 15734
spec 11 1 1822
spec 10 5 19629
subst 19628 15731 19627 19630 15803
= 19196 193
refl 9
law 19633
subst 19632 8 13 1822 19634
subst 19626 19627 15731 19631 19635
subst 18280 9 15731 19636 19243
intro 19637
gen 19638
mp 19616 19625 19639
gen 19640
mp 16 19613 19641
intro 19642
+ 6 193
s 18265
= 19644 19645
imp 10 19646
all 19647
+ 193 0
= 19649 15788
ind 10
+ 6 0
= 19652 1
subst 18218 1 7040 19570 18241
add0 193
law 19655
subst 19653 193 15788 19654 19656
mp 19650 19651 19657
+ 168 6
= 19659 1
s 7
s 15737
= 19662 1
s 9
s 19196
= 19665 193
refl 19664
law 19667
subst 19666 9 18265 19590 19668
= 19662 193
refl 19661
law 19671
subst 19670 7 9 1822 19672
subst 19663 19664 19645 19669 19673
addS 6 1
law 19675
subst 19660 19661 19645 19674 19676
intro 19677
gen 19678
mp 19648 19658 19679
gen 19680
mp 12 19643 19681
intro 19682
+ 0 193
= 19684 193
imp 3 19685
all 19686
+ 0 0
= 19688 0
ind 3
add0 0
law 19691
mp 19689 19690 19692
+ 0 6
= 19694 1
s 2
s 19619
= 19697 193
refl 19696
law 19699
subst 19698 2 1 1822 19700
addS 0 1
law 19702
subst 19695 19696 193 19701 19703
intro 19704
gen 19705
mp 19687 19693 19706
mp 4 19683 19707"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 3 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n6) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n6) * n5))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n12) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + (n7 * n13)))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n16 + (n7 * n14)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 * n7)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n15 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → (n9 = (n10 + (n11 * n8)))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n5) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n7) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((n1 + (n0 * n2)) = n3) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((((n0 * n4) + n6) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = n3)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((n4 = n2) → ((n5 = n1) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ 0) * n1))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n6) * n3))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n6) * n5))) + n11)))) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n12) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ n12) * n5))) + n15)))) → (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n1))) + (n16 + (n7 * n13)))))) ∧ (((∃ n17 : Nat, (((Nat.succ (n16 + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n3))) + (n16 + (n7 * n14)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 * n7)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n5))) + (n15 * n7)))))))))))))))) → (n9 = (n10 + (n11 * n8)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n5)) ∧ (((∃ n12 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 * n5)))))))))))))) → (∃ n8 : Nat, (((Nat.succ n6) + n8) = n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (((n1 + (n0 * n2)) = n3) → ((((n0 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (((n0 * n4) + n6) = n3))))) → ((((n0 = 0) → (n5 = n3)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = n3))))) → ((n4 = n2) ∧ (n5 = n1)))))))))))))))) :=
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
