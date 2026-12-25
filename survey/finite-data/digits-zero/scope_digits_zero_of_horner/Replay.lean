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
= 84 14
imp 85 10
all 86
imp 87 10
* 83 26
s 89
= 84 90
imp 91 10
all 92
imp 93 10
* 2 90
+ 95 82
= 33 96
imp 97 10
all 98
imp 99 10
imp 100 10
imp 94 101
imp 102 10
* 1 26
s 104
= 32 105
imp 106 10
all 107
imp 108 10
* 2 105
+ 110 6
= 33 111
imp 112 10
all 113
imp 114 10
imp 115 10
imp 109 116
imp 117 10
= 3 26
imp 119 10
all 120
imp 121 10
v n9
* 1 123
s 124
= 25 125
imp 126 10
all 127
imp 128 10
v n10
* 2 125
+ 131 14
= 130 132
imp 133 10
all 134
imp 135 10
imp 136 10
imp 129 137
imp 138 10
* 1 33
s 140
= 32 141
imp 142 10
all 143
imp 144 10
* 2 141
+ 146 6
= 40 147
imp 148 10
all 149
imp 150 10
imp 151 10
imp 145 152
imp 153 10
v n5
* 155 14
+ 6 156
s 157
+ 158 2
s 1
* 160 123
s 161
= 159 162
imp 163 10
all 164
imp 165 10
* 2 162
+ 167 157
= 130 168
imp 169 10
all 170
imp 171 10
imp 172 10
imp 166 173
imp 174 10
imp 154 175
imp 139 176
imp 122 177
all 178
all 179
all 180
= 25 155
imp 182 10
all 183
imp 184 10
* 24 26
s 186
= 32 187
imp 188 10
all 189
imp 190 10
* 2 187
+ 192 6
= 33 193
imp 194 10
all 195
imp 196 10
imp 197 10
imp 191 198
imp 199 10
+ 6 2
= 201 0
imp 202 10
all 203
imp 204 10
imp 200 205
imp 185 206
all 207
all 208
imp 181 209
imp 118 210
imp 103 211
imp 88 212
all 213
all 214
all 215
all 216
all 217
all 218
all 219
+ 5 2
= 221 155
imp 222 10
all 223
imp 224 10
= 4 82
= 6 82
imp 226 227
= 84 155
imp 229 10
all 230
imp 231 10
= 32 26
imp 233 10
all 234
imp 235 10
+ 156 2
* 155 0
+ 4 238
= 237 239
imp 240 10
imp 236 241
imp 242 10
imp 243 10
all 244
imp 245 10
imp 232 246
imp 247 10
imp 228 248
imp 249 10
* 4 14
+ 0 251
= 2 252
imp 226 253
= 32 155
imp 255 10
all 256
imp 257 10
* 155 2
+ 259 6
= 260 239
imp 261 10
all 262
imp 263 10
imp 264 10
imp 258 265
imp 266 10
imp 232 267
imp 268 10
imp 254 269
imp 270 10
= 6 14
= 2 0
imp 273 10
imp 272 274
imp 275 10
imp 271 276
imp 250 277
imp 225 278
all 279
all 280
all 281
all 282
all 283
imp 284 10
imp 220 285
imp 286 10
imp 287 10
imp 81 288
imp 289 10"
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
* 51 512
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 519 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 283 512
s 732
= 7 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 5
= 519 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
= 665 512
imp 747 89
all 748
imp 749 89
v n9
* 283 751
s 752
= 169 753
imp 754 89
all 755
imp 756 89
v n10
* 1 753
+ 759 17
= 758 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 757 765
imp 766 89
* 283 519
s 768
= 7 769
imp 770 89
all 771
imp 772 89
* 1 769
+ 774 5
= 690 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 773 780
imp 781 89
* 364 17
+ 5 783
s 784
+ 785 1
s 283
* 787 751
s 788
= 786 789
imp 790 89
all 791
imp 792 89
* 1 789
+ 794 784
= 758 795
imp 796 89
all 797
imp 798 89
imp 799 89
imp 793 800
imp 801 89
imp 782 802
imp 767 803
imp 750 804
all 805
all 806
all 807
imp 528 264
imp 511 809
all 810
all 811
imp 808 812
imp 746 813
imp 731 814
imp 225 815
all 816
all 817
all 818
all 819
all 820
all 821
all 822
= 665 364
imp 824 89
all 825
imp 826 89
* 127 112
+ 828 17
= 829 364
imp 830 89
imp 827 831
imp 832 89
= 7 364
imp 834 89
all 835
imp 836 89
* 127 5
+ 838 1
= 839 364
imp 840 89
imp 837 841
imp 842 89
= 112 5
= 17 1
imp 845 89
imp 844 846
imp 847 89
imp 843 848
imp 833 849
all 850
all 851
all 852
all 853
all 854
all 855
= 17 0
= 5 0
imp 857 858
= 7 127
imp 860 89
all 861
imp 862 89
+ 348 1
= 864 127
imp 865 89
imp 863 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 493 871
imp 872 89
imp 859 873
imp 874 89
imp 857 191
+ 148 1
= 877 127
imp 878 89
imp 863 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 493 884
imp 885 89
imp 876 886
imp 887 89
imp 888 104
imp 875 889
all 890
all 891
all 892
all 893
+ 69 1
= 895 112
imp 896 89
imp 423 897
imp 898 89
imp 899 875
all 900
all 901
all 902
all 903
= 5 112
imp 857 905
= 169 112
imp 907 89
all 908
imp 909 89
+ 238 17
= 911 127
imp 912 89
all 913
imp 914 89
imp 915 89
imp 910 916
imp 917 89
imp 493 918
imp 919 89
imp 906 920
imp 921 89
= 1 112
imp 857 923
+ 238 5
= 925 127
imp 926 89
all 927
imp 928 89
imp 929 89
imp 423 930
imp 931 89
imp 493 932
imp 933 89
imp 924 934
imp 935 89
imp 936 104
imp 922 937
all 938
all 939
all 940
all 941
imp 899 936
all 943
all 944
all 945
all 946
= 562 364
imp 948 89
all 949
imp 950 89
= 127 0
imp 952 858
= 216 364
imp 954 89
all 955
imp 956 89
= 7 512
imp 958 89
all 959
imp 960 89
+ 783 1
* 364 112
+ 127 963
= 962 964
imp 965 89
imp 961 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 957 971
imp 972 89
imp 953 973
imp 974 89
+ 112 146
= 1 976
imp 952 977
* 364 1
+ 979 5
= 980 964
imp 981 89
all 982
imp 983 89
imp 984 89
imp 837 985
imp 986 89
imp 957 987
imp 988 89
imp 978 989
imp 990 89
= 5 17
imp 923 89
imp 992 993
imp 994 89
imp 991 995
imp 975 996
imp 951 997
all 998
all 999
all 1000
all 1001
all 1002
imp 1003 89
imp 823 1004
imp 1005 89
hyp
mp 716 1007 1007
mp 823 1007 1007
mp 1003 1009 1007
intro 1010
mp 1006 1008 1011
intro 1012
intro 1013
imp 952 857
+ 963 1
= 1016 964
imp 1017 89
imp 961 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 957 1023
imp 1024 89
imp 1015 1025
imp 1026 89
= 364 0
imp 1028 857
= 216 512
imp 1030 89
all 1031
imp 1032 89
= 7 519
imp 1034 89
all 1035
imp 1036 89
* 512 112
+ 1038 1
* 512 127
+ 364 1040
= 1039 1041
imp 1042 89
imp 1037 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1033 1048
imp 1049 89
imp 1029 1050
imp 1051 89
imp 1028 191
* 512 5
+ 1054 1
= 1055 1041
imp 1056 89
imp 1037 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1033 1062
imp 1063 89
imp 1053 1064
imp 1065 89
imp 1066 845
imp 1052 1067
= 512 0
imp 1069 858
= 216 519
imp 1071 89
all 1072
imp 1073 89
= 7 690
imp 1075 89
all 1076
imp 1077 89
* 519 17
+ 1079 1
* 519 364
+ 512 1081
= 1080 1082
imp 1083 89
imp 1078 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1074 1089
imp 1090 89
imp 1070 1091
imp 1092 89
imp 1069 191
* 519 5
+ 1095 1
= 1096 1082
imp 1097 89
imp 1078 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1074 1103
imp 1104 89
imp 1094 1105
imp 1106 89
imp 1107 104
imp 1093 1108
all 1109
* 690 512
+ 519 1111
= 864 1112
imp 1113 89
imp 863 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 493 1119
imp 1120 89
imp 859 1121
imp 1122 89
= 877 1112
imp 1124 89
imp 863 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 493 1130
imp 1131 89
imp 876 1132
imp 1133 89
imp 1134 104
imp 1123 1135
all 1136
all 1137
spec 893 976 1007
spec 1138 127 1139
spec 1110 5 1140
spec 1068 17 1141
mp 975 1142 1007
+ 146 112
= 1144 976
imp 1145 89
imp 951 1146
imp 1147 89
= 112 0
imp 1028 1149
+ 1040 1
= 1151 1041
imp 1152 89
imp 1037 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1033 1158
imp 1159 89
imp 1150 1160
imp 1161 89
imp 1020 1162
imp 1059 1093
all 1164
= 895 1082
imp 1166 89
imp 423 1167
imp 1168 89
imp 1169 1123
all 1170
all 1171
spec 903 976 1007
spec 1172 127 1173
spec 1165 17 1174
spec 1163 112 1175
mp 951 1007 1007
+ 963 127
= 1178 1
* 17 127
+ 1180 112
= 1 964
= 964 1
+ 112 1180
+ 1 127
= 128 1185
spec 15 112 1007
spec 1186 1180 1187
= 964 128
* 1 364
= 979 1190
spec 66 127 1007
spec 1191 17 1192
refl 976
law 1194
subst 1189 146 1180 1193 1195
subst 1183 1184 1181 1188 1196
subst 1182 976 1181 1197 1195
= 1178 1185
refl 1144
law 1200
subst 1199 146 1180 1193 1201
subst 1179 1181 976 1198 1202
mp 1145 1177 1203
intro 1204
mp 1148 1176 1205
mp 1027 1143 1206
mp 992 1007 1207
= 112 976
imp 952 1209
+ 979 127
= 1211 964
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 951 1216
imp 1217 89
imp 957 1218
imp 1219 89
imp 1210 1220
imp 1221 89
= 5 964
imp 1028 1223
* 512 1
+ 1225 17
= 1226 1041
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 683 1231
imp 1232 89
imp 1033 1233
imp 1234 89
imp 1224 1235
imp 1236 89
imp 1028 1182
+ 1225 5
= 1239 1041
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 961 1244
imp 1245 89
imp 1033 1246
imp 1247 89
imp 1238 1248
imp 1249 89
imp 1250 104
imp 1237 1251
= 5 1041
imp 1069 1253
= 169 519
imp 1255 89
all 1256
imp 1257 89
* 519 1
+ 1259 17
= 1260 1082
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1258 1265
imp 1266 89
imp 1074 1267
imp 1268 89
imp 1254 1269
imp 1270 89
= 1 1041
imp 1069 1272
+ 1259 5
= 1274 1082
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1037 1279
imp 1280 89
imp 1074 1281
imp 1282 89
imp 1273 1283
imp 1284 89
imp 1285 104
imp 1271 1286
all 1287
= 5 1082
imp 857 1289
= 911 1112
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 910 1295
imp 1296 89
imp 493 1297
imp 1298 89
imp 1290 1299
imp 1300 89
= 1 1082
imp 857 1302
= 925 1112
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 423 1308
imp 1309 89
imp 493 1310
imp 1311 89
imp 1303 1312
imp 1313 89
imp 1314 104
imp 1301 1315
all 1316
all 1317
spec 941 976 1007
spec 1318 127 1319
spec 1288 1 1320
spec 1252 112 1321
mp 991 1322 1007
imp 1020 1250
imp 1059 1285
all 1325
imp 1169 1314
all 1327
all 1328
spec 946 976 1007
spec 1329 127 1330
spec 1326 17 1331
spec 1324 112 1332
mp 1148 1333 1205
mp 1222 1323 1334
mp 923 1208 1335
intro 1336
intro 1337
intro 1338
intro 1339
gen 1340
gen 1341
gen 1342
gen 1343
gen 1344
mp 1003 1014 1345
intro 1346
= 0 17
= 0 1
imp 1349 89
imp 229 1350
spec 189 0 1007
spec 1351 17 1352
= 216 168
imp 1354 89
all 1355
imp 1356 89
imp 186 229
imp 1357 1358
imp 108 229
imp 225 1360
all 1361
spec 125 51 1007
spec 1362 193 1363
spec 1359 17 1364
imp 97 220
spec 175 0 1007
spec 1366 1 1367
spec 97 1 1007
mp 97 1368 1369
mp 220 1365 1370
mp 423 1007 1007
intro 1372
intro 1373
mp 898 1007 1374
intro 1375
dne 1376
mp 423 1371 1377
mp 493 1353 1378
refl 17
law 1380
subst 923 17 0 1007 1381
mp 1348 1379 1382
intro 1383
dne 1384
intro 1385
mp 924 1007 1386
mp 423 1007 1377
spec 927 5 1007
mp 896 1007 1007
intro 1390
intro 1391
mp 898 1007 1392
intro 1393
dne 1394
mp 896 1389 1395
intro 1396
mp 929 1388 1397
intro 1398
intro 1399
mp 933 1387 1400
intro 1401
intro 1402
gen 1403
gen 1404
gen 1405
gen 1406
mp 947 1347 1407
intro 1408
imp 857 89
= 665 127
imp 1411 89
all 1412
imp 1413 89
imp 1414 913
imp 1415 89
= 169 127
imp 1417 89
all 1418
imp 1419 89
* 127 1
+ 1421 17
= 1422 364
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
= 112 17
imp 827 1424
imp 1431 89
imp 1430 89
imp 104 1433
+ 838 112
= 1435 364
imp 1436 89
imp 951 1437
imp 1438 89
+ 563 1
= 1440 512
imp 1441 89
all 1442
imp 1443 89
+ 783 127
= 1445 512
imp 1446 89
imp 1444 1447
imp 1448 89
* 364 5
+ 1450 1
= 1451 512
imp 1452 89
imp 961 1453
imp 1454 89
= 127 1
imp 1456 89
imp 37 1457
imp 1458 89
imp 1455 1459
imp 1449 1460
s 512
+ 1462 1
= 1463 519
imp 1464 89
all 1465
imp 1466 89
+ 1038 364
= 1468 519
imp 1469 89
imp 1467 1470
imp 1471 89
= 1055 519
imp 1473 89
imp 1037 1474
imp 1475 89
= 364 1
imp 1477 89
imp 844 1478
imp 1479 89
imp 1476 1480
imp 1472 1481
all 1482
= 665 690
imp 1484 89
all 1485
imp 1486 89
* 519 127
+ 1488 17
= 1489 690
imp 1490 89
imp 1487 1491
imp 1492 89
= 1096 690
imp 1494 89
imp 1078 1495
imp 1496 89
= 127 5
imp 1498 846
imp 1499 89
imp 1497 1500
imp 1493 1501
all 1502
all 1503
= 665 751
imp 1505 89
all 1506
imp 1507 89
* 690 112
+ 1509 17
= 1510 751
imp 1511 89
imp 1508 1512
imp 1513 89
= 7 751
imp 1515 89
all 1516
imp 1517 89
* 690 5
+ 1519 1
= 1520 751
imp 1521 89
imp 1518 1522
imp 1523 89
imp 1524 848
imp 1514 1525
all 1526
all 1527
all 1528
= 829 758
imp 1530 89
imp 827 1531
imp 1532 89
= 839 758
imp 1534 89
imp 837 1535
imp 1536 89
imp 1537 848
imp 1533 1538
all 1539
all 1540
all 1541
all 1542
spec 855 364 1007
spec 1543 127 1544
spec 1529 5 1545
spec 1504 112 1546
spec 1483 1 1547
spec 1461 17 1548
mp 1439 1549 1007
mp 1432 1550 1007
mp 1430 1007 1007
intro 1552
intro 1553
mp 1434 1551 1554
intro 1555
dne 1556
intro 1557
mp 827 1007 1007
mp 1423 1559 1007
intro 1560
mp 1432 1558 1561
mp 1430 1007 1562
intro 1563
gen 1564
mp 1425 1007 1565
intro 1566
dne 1567
intro 1568
mp 1426 1007 1007
intro 1570
intro 1571
mp 1428 1007 1572
intro 1573
dne 1574
mp 1426 1569 1575
intro 1576
mp 1420 1007 1007
intro 1578
intro 1579
mp 1428 1007 1580
intro 1581
dne 1582
mp 1420 1577 1583
intro 1584
= 5 127
imp 1149 1586
imp 359 1429
imp 1588 89
imp 1587 1589
mp 1588 1007 1007
intro 1591
intro 1592
mp 1590 1007 1593
intro 1594
dne 1595
= 0 112
imp 1597 89
= 2 127
imp 1599 89
all 1600
imp 1601 89
imp 1350 229
imp 97 1603
spec 210 0 1007
spec 1604 112 1605
spec 97 112 1007
mp 1602 1606 1607
refl 0
law 1609
subst 191 0 112 1007 1610
mp 1149 1007 1611
intro 1612
mp 1598 1608 1613
mp 359 1596 1614
mp 1429 1585 1615
intro 1616
mp 1414 1007 1007
mp 912 1618 1007
intro 1619
mp 1416 1617 1620
mp 37 1007 1621
intro 1622
gen 1623
mp 914 1007 1624
intro 1625
dne 1626
intro 1627
mp 915 1007 1007
intro 1629
intro 1630
mp 917 1007 1631
intro 1632
dne 1633
mp 915 1628 1634
intro 1635
mp 910 1007 1007
intro 1637
intro 1638
mp 917 1007 1639
intro 1640
dne 1641
mp 910 1636 1642
intro 1643
mp 919 1007 1007
intro 1645
intro 1646
mp 921 1007 1647
intro 1648
dne 1649
imp 1348 89
= 2 112
imp 1652 89
all 1653
imp 1654 89
spec 1604 17 1605
spec 97 17 1007
mp 1655 1656 1657
subst 191 0 17 1007 1610
mp 857 1007 1659
intro 1660
mp 1651 1658 1661
mp 493 1650 1662
mp 918 1644 1663
mp 104 1007 1664
intro 1665
= 1 5
mp 924 1007 1007
intro 1668
intro 1669
mp 935 1007 1670
intro 1671
dne 1672
mp 857 1673 1007
refl 1
law 1675
subst 1667 1 112 1674 1676
mp 906 1007 1007
intro 1678
intro 1679
mp 921 1007 1680
intro 1681
dne 1682
mp 857 1683 1007
subst 845 112 1 1677 1684
mp 104 1007 1685
intro 1686
mp 1410 1666 1687
intro 1688
dne 1689
intro 1690
intro 1691
gen 1692
gen 1693
gen 1694
gen 1695
mp 942 1409 1696
intro 1697
mp 859 1007 1386
spec 869 1 1007
mp 899 1700 1007
intro 1701
intro 1702
mp 872 1699 1703
intro 1704
intro 1705
gen 1706
gen 1707
gen 1708
gen 1709
mp 904 1698 1710
intro 1711
mp 872 1007 1007
intro 1713
intro 1714
mp 874 1007 1715
intro 1716
dne 1717
mp 493 1718 1662
= 147 364
imp 1720 89
imp 837 1721
imp 1722 89
imp 1723 89
all 1724
imp 1149 858
imp 1725 89
imp 359 1727
imp 1728 89
imp 1726 1729
mp 1728 1007 1007
intro 1731
intro 1732
mp 1730 1007 1733
intro 1734
dne 1735
mp 359 1736 1614
imp 1430 187
+ 828 5
= 1739 364
imp 1740 89
imp 511 1741
imp 1742 89
* 364 127
+ 1744 17
= 1745 512
imp 1746 89
imp 750 1747
imp 1748 89
= 1016 512
imp 1750 89
imp 961 1751
imp 1752 89
= 127 112
imp 1754 846
imp 1755 89
imp 1753 1756
imp 1749 1757
= 562 519
imp 1759 89
all 1760
imp 1761 89
* 512 364
+ 1763 112
= 1764 519
imp 1765 89
imp 1762 1766
imp 1767 89
= 364 5
= 112 1
imp 1770 89
imp 1769 1771
imp 1772 89
imp 1476 1773
imp 1768 1774
all 1775
* 519 512
+ 1777 17
= 1778 690
imp 1779 89
imp 1487 1780
imp 1781 89
= 512 5
imp 1783 846
imp 1784 89
imp 1497 1785
imp 1782 1786
all 1787
all 1788
spec 1529 112 1545
spec 1789 5 1790
spec 1776 17 1791
spec 1758 1 1792
mp 1743 1793 1007
mp 1723 1794 1007
mp 1738 1795 1554
intro 1796
dne 1797
intro 1798
mp 1720 1007 1007
intro 1800
intro 1801
mp 1722 1007 1802
intro 1803
dne 1804
mp 1720 1799 1805
intro 1806
mp 837 1007 1007
intro 1808
intro 1809
mp 1722 1007 1810
intro 1811
dne 1812
mp 837 1807 1813
intro 1814
mp 1723 1815 1007
mp 1430 1007 1816
intro 1817
gen 1818
mp 1725 1737 1819
intro 1820
dne 1821
intro 1822
mp 865 1007 1007
intro 1824
intro 1825
mp 867 1007 1826
intro 1827
dne 1828
mp 865 1823 1829
intro 1830
mp 863 1007 1007
intro 1832
intro 1833
mp 867 1007 1834
intro 1835
dne 1836
mp 863 1831 1837
intro 1838
mp 868 1839 1007
mp 37 1007 1840
intro 1841
gen 1842
mp 870 1719 1843
intro 1844
dne 1845
mp 104 1007 1846
intro 1847
mp 876 1007 1007
intro 1849
intro 1850
mp 887 1007 1851
intro 1852
dne 1853
mp 857 1854 1007
subst 1667 1 0 1855 1676
mp 859 1007 1007
intro 1857
intro 1858
mp 874 1007 1859
intro 1860
dne 1861
mp 857 1862 1007
subst 845 0 1 1856 1863
mp 104 1007 1864
intro 1865
mp 1410 1848 1866
intro 1867
dne 1868
intro 1869
intro 1870
gen 1871
gen 1872
gen 1873
gen 1874
mp 894 1712 1875
intro 1876
= 364 193
imp 1878 89
all 1879
spec 337 127 1007
= 216 283
imp 1882 89
all 1883
imp 1884 89
= 216 561
imp 1886 89
all 1887
imp 1888 89
= 562 5
imp 1890 89
all 1891
imp 1892 89
imp 1893 229
imp 1889 1894
spec 1362 168 1363
spec 1895 127 1896
spec 1366 17 1367
mp 1655 1898 1657
mp 1885 1897 1899
intro 1559
intro 1901
mp 832 1007 1902
intro 1903
dne 1904
mp 827 1900 1905
mp 957 1881 1906
= 127 17
imp 844 89
imp 1908 1909
imp 1910 89
= 562 6
imp 1912 89
all 1913
imp 1914 89
* 193 127
+ 1916 112
= 1917 512
imp 1918 89
imp 1915 1919
imp 1920 89
* 193 17
+ 1922 5
= 1923 512
imp 1924 89
imp 173 1925
imp 1926 89
= 113 364
imp 1928 89
all 1929
imp 1930 89
+ 364 1
= 1932 112
imp 1933 89
all 1934
imp 1935 89
+ 512 1
= 1937 5
imp 1938 89
all 1939
imp 1940 89
= 8 512
imp 1942 89
all 1943
imp 1944 89
imp 1945 1477
imp 1941 1946
spec 214 127 1007
spec 1947 17 1948
= 665 168
imp 1950 89
all 1951
imp 1952 89
* 6 112
+ 1954 17
= 1955 519
+ 58 127
= 1957 519
imp 1958 363
imp 1956 1959
imp 1953 1960
= 562 283
imp 1962 89
all 1963
imp 1964 89
* 168 5
+ 1966 112
= 1967 690
* 168 1
+ 1969 364
= 1970 690
imp 1971 204
imp 1968 1972
imp 1965 1973
all 1974
= 1440 561
imp 1976 89
all 1977
imp 1978 89
* 283 5
+ 1980 127
= 1981 751
= 587 751
imp 1983 204
imp 1982 1984
imp 1979 1985
all 1986
all 1987
= 569 758
= 572 758
imp 1990 204
imp 1989 1991
imp 567 1992
all 1993
all 1994
all 1995
v n11
= 569 1997
= 572 1997
imp 1999 204
imp 1998 2000
imp 567 2001
all 2002
all 2003
all 2004
all 2005
spec 581 512 1007
spec 2006 1 2007
spec 1996 5 2008
spec 1988 112 2009
spec 1975 17 2010
spec 1961 127 2011
mp 173 2012 1007
mp 1924 2013 1007
mp 1918 2014 1007
mp 1936 1949 2015
= 1440 168
imp 2017 89
all 2018
imp 2019 89
* 6 364
+ 2021 127
= 2022 519
+ 58 17
= 2024 519
imp 2025 1945
imp 2023 2026
imp 2020 2027
= 1463 283
imp 2029 89
all 2030
imp 2031 89
+ 1966 364
= 2033 690
+ 1969 112
= 2035 690
imp 2036 204
imp 2034 2037
imp 2032 2038
all 2039
s 519
+ 2041 1
= 2042 561
imp 2043 89
all 2044
imp 2045 89
+ 1980 512
= 2047 751
imp 2048 1984
imp 2046 2049
all 2050
all 2051
spec 1996 112 2008
spec 2052 5 2053
spec 2040 127 2054
spec 2028 17 2055
mp 1915 2056 1007
mp 1918 2057 1007
mp 1924 2058 1007
mp 1931 2016 2059
mp 1908 1007 2060
+ 1916 5
= 1917 2062
= 1185 42
imp 2064 1908
+ 1 364
= 2066 13
imp 2067 1769
all 2068
spec 46 112 1007
spec 2069 5 2070
spec 2065 1916 2071
= 2022 1
= 519 1
= 1955 2024
= 1 364
refl 127
law 2077
subst 2076 127 17 2060 2078
refl 1923
law 2080
subst 2075 17 127 2079 2081
= 1 1955
subst 2083 1923 512 1007 2081
subst 2074 1923 2062 2082 2084
subst 2073 512 2062 2085 1007
mp 2063 2072 2086
mp 844 2061 2087
intro 2088
intro 2089
mp 1924 1007 1007
intro 2091
intro 2092
mp 1926 1007 2093
intro 2094
dne 2095
mp 1924 2090 2096
intro 2097
mp 173 1007 1007
intro 2099
intro 2100
mp 1926 1007 2101
intro 2102
dne 2103
mp 173 2098 2104
intro 2105
= 665 5
imp 2107 89
all 2108
imp 2109 89
* 1 112
+ 2111 17
= 2112 519
imp 2113 89
imp 2110 2114
imp 2115 89
subst 2116 364 193 1007 1007
mp 1927 2106 2117
intro 2118
mp 1918 1007 1007
intro 2120
intro 2121
mp 1920 1007 2122
intro 2123
dne 2124
mp 1918 2119 2125
intro 2126
mp 1915 1007 1007
intro 2128
intro 2129
mp 1920 1007 2130
intro 2131
dne 2132
mp 1915 2127 2133
intro 2134
= 1440 5
imp 2136 89
all 2137
imp 2138 89
+ 1190 127
= 2140 519
imp 2141 89
imp 2139 2142
imp 2143 89
subst 2144 364 193 1007 1007
mp 1921 2135 2145
mp 1911 1007 2146
intro 2147
gen 2148
mp 1880 1907 2149
intro 2150
dne 2151
intro 2152
intro 2153
gen 2154
gen 2155
gen 2156
gen 2157
gen 2158
gen 2159
mp 856 1877 2160
intro 2161
* 168 690
s 2163
= 7 2164
imp 2165 89
all 2166
imp 2167 89
* 1 2164
+ 2169 5
= 751 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2168 2175
imp 2176 89
imp 2177 264
imp 1420 2178
all 2179
all 2180
imp 2177 2181
all 2182
imp 363 2183
all 2184
* 561 519
s 2186
= 7 2187
imp 2188 89
all 2189
imp 2190 89
* 1 2187
+ 2192 5
= 690 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2191 2198
imp 2199 89
imp 699 264
imp 683 2201
all 2202
all 2203
imp 2200 2204
= 113 112
imp 2206 89
all 2207
imp 2208 89
spec 2184 17 1007
spec 92 17 1007
mp 2209 2210 2211
spec 2205 1 2212
mp 746 2213 1007
intro 2214
s 168
* 2216 690
s 2217
= 7 2218
imp 2219 89
all 2220
imp 2221 89
* 1 2218
+ 2223 5
= 751 2224
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 2222 2229
imp 2230 89
= 169 561
imp 2232 89
all 2233
imp 2234 89
imp 2235 2178
all 2236
all 2237
imp 2231 2238
all 2239
imp 863 2240
imp 2184 2241
all 2242
* 51 519
s 2244
= 7 2245
imp 2246 89
all 2247
imp 2248 89
* 1 2245
+ 2250 5
= 690 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
= 169 0
imp 2259 89
all 2260
imp 2261 89
imp 2262 2201
all 2263
all 2264
imp 2258 2265
all 2266
imp 1655 2267
ind 2184
= 169 17
imp 2270 89
all 2271
imp 2272 89
spec 181 5 1007
= 2 17
imp 2275 89
all 2276
imp 2277 89
= 665 0
imp 2279 89
all 2280
imp 2281 89
imp 97 2110
imp 2282 2283
= 562 17
imp 2285 89
all 2286
imp 2287 89
imp 108 1893
imp 2288 2289
all 2290
spec 125 6 1007
spec 2291 0 2292
spec 2284 5 2293
mp 2262 2294 1007
spec 97 5 1007
mp 2278 2295 2296
mp 2273 2274 2297
intro 2298
dne 2299
intro 2300
intro 2301
gen 2302
gen 2303
intro 2304
gen 2305
intro 2306
mp 2268 2269 2307
* 563 1997
s 2309
= 7 2310
imp 2311 89
all 2312
imp 2313 89
v n12
* 1 2310
+ 2316 5
= 2315 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2314 2322
imp 2323 89
imp 2324 89
all 2325
* 168 2315
s 2327
= 7 2328
imp 2329 89
all 2330
imp 2331 89
v n13
* 1 2328
+ 2334 5
= 2333 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2332 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
v n14
= 2346 318
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 307 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
all 2356
spec 335 758 1007
spec 2357 751 2358
spec 2345 112 2359
= 25 127
imp 2361 89
all 2362
imp 2363 89
* 1462 758
s 2365
= 7 2366
imp 2367 89
all 2368
imp 2369 89
* 1 2366
+ 2371 5
= 1997 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2370 2377
imp 2378 89
imp 2379 89
all 2380
* 168 1997
s 2382
= 7 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 5
= 2315 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
= 2333 318
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 307 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
all 2409
spec 335 751 1007
spec 2410 690 2411
spec 2399 127 2412
= 112 364
imp 2414 89
+ 1 1095
s 1462
* 2417 2315
s 2418
= 1440 2419
imp 2420 89
all 2421
imp 2422 89
* 1 2419
+ 2424 364
= 2333 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2423 2430
imp 2431 89
* 690 17
+ 5 2433
s 2434
+ 2435 1
= 2436 2419
imp 2437 89
all 2438
imp 2439 89
+ 2424 2434
= 2333 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2440 2446
imp 2447 89
* 751 112
+ 17 2449
s 2450
+ 2451 1
s 2041
* 2453 2333
s 2454
= 2452 2455
imp 2456 89
all 2457
imp 2458 89
* 1 2455
+ 2460 2450
= 2346 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2459 2466
imp 2467 89
= 7 2455
imp 2469 89
all 2470
imp 2471 89
+ 2460 5
= 2346 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2472 2478
imp 2479 89
= 2434 1
imp 2480 2481
imp 2468 2482
s 690
s 2484
* 2485 2346
s 2486
= 169 2487
imp 2488 89
all 2489
imp 2490 89
v n15
* 1 2487
+ 2493 17
= 2492 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2491 2499
imp 2500 89
= 7 2487
imp 2502 89
all 2503
imp 2504 89
+ 2493 5
= 2492 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2505 2511
imp 2512 89
imp 2513 104
imp 2501 2514
all 2515
* 283 2492
s 2517
= 169 2518
imp 2519 89
all 2520
imp 2521 89
v n16
* 1 2518
+ 2524 17
= 2523 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2522 2530
imp 2531 89
= 7 2518
imp 2533 89
all 2534
imp 2535 89
+ 2524 5
= 2523 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2536 2542
imp 2543 89
imp 2544 104
imp 2532 2545
all 2546
all 2547
v n17
= 2549 462
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 460 2554
imp 2555 89
= 2549 617
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 616 2561
imp 2562 89
imp 2563 104
imp 2556 2564
all 2565
all 2566
all 2567
spec 630 2315 1007
spec 2568 1997 2569
spec 2548 563 2570
spec 2516 2416 2571
spec 2483 127 2572
* 1462 2315
s 2574
= 169 2575
imp 2576 89
all 2577
imp 2578 89
* 1 2575
+ 2580 17
= 2333 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2579 2586
imp 2587 89
= 1463 751
imp 2589 89
all 2590
imp 2591 89
= 2042 758
imp 2593 89
all 2594
imp 2595 89
* 2041 2333
s 2597
= 665 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 112
= 2346 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
* 2041 1997
s 2612
= 7 2613
imp 2614 89
all 2615
imp 2616 89
* 1 2613
+ 2618 5
= 2315 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2617 2624
imp 2625 89
+ 5 2449
s 2627
+ 2628 1
= 2629 2455
imp 2630 89
all 2631
imp 2632 89
+ 2460 2627
= 2346 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
imp 2626 2641
imp 2611 2642
imp 2596 2643
+ 2484 1
= 2645 1997
imp 2646 89
all 2647
imp 2648 89
* 2484 2346
s 2650
= 169 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 17
= 2492 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
* 2484 2315
s 2665
= 7 2666
imp 2667 89
all 2668
imp 2669 89
* 1 2666
+ 2671 5
= 2333 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2670 2677
imp 2678 89
* 758 17
+ 5 2680
s 2681
+ 2682 1
= 2683 2487
imp 2684 89
all 2685
imp 2686 89
+ 2493 2681
= 2492 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2687 2693
imp 2694 89
imp 2679 2695
imp 2664 2696
imp 2649 2697
all 2698
= 665 2315
imp 2700 89
all 2701
imp 2702 89
* 283 2333
s 2704
= 7 2705
imp 2706 89
all 2707
imp 2708 89
* 1 2705
+ 2710 5
= 2346 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2709 2716
imp 2717 89
* 1997 17
+ 5 2719
s 2720
+ 2721 1
* 787 2492
s 2723
= 2722 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 2720
= 2523 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
imp 2718 2737
imp 2532 2738
imp 2703 2739
all 2740
all 2741
spec 2742 364 1007
spec 2699 5 2743
spec 2644 1 2744
mp 2592 2745 1007
mp 2588 2746 1007
mp 2379 2747 1007
mp 2448 2573 2748
mp 2432 2749 1007
= 25 2434
imp 2751 89
all 2752
imp 2753 89
imp 121 635
imp 132 2755
= 1932 17
imp 2757 89
all 2758
imp 2759 89
= 1932 5
imp 2761 89
all 2762
imp 2763 89
imp 108 2764
imp 2760 2765
all 2766
spec 125 17 1007
spec 2767 5 2768
spec 2756 2416 2769
* 561 758
s 2771
= 665 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 112
= 1997 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
= 562 512
imp 2786 89
all 2787
imp 2788 89
= 1440 519
imp 2790 89
all 2791
imp 2792 89
imp 2324 264
imp 2793 2794
= 169 690
imp 2796 89
all 2797
imp 2798 89
imp 2342 363
imp 2799 2800
all 2801
= 7 2598
imp 2803 89
all 2804
imp 2805 89
+ 2603 5
= 2346 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2806 2812
imp 2813 89
= 169 751
imp 2815 89
all 2816
imp 2817 89
* 168 2333
s 2819
= 7 2820
imp 2821 89
all 2822
imp 2823 89
* 1 2820
+ 2825 5
= 2346 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2824 2831
imp 2832 89
imp 2833 264
imp 2818 2834
all 2835
all 2836
imp 2814 2837
= 1937 751
imp 2839 89
all 2840
imp 2841 89
= 1937 1462
imp 2843 89
all 2844
imp 2845 89
+ 519 1
= 2847 2041
imp 2848 89
all 2849
imp 2850 89
= 2042 5
imp 2852 89
all 2853
imp 2854 89
= 2847 5
imp 2856 89
all 2857
imp 2858 89
imp 2855 2859
imp 2851 2860
+ 690 1
= 2862 17
imp 2863 89
all 2864
imp 2865 89
= 2862 5
imp 2867 89
all 2868
imp 2869 89
imp 108 2870
imp 2866 2871
all 2872
spec 125 364 1007
spec 2873 563 2874
spec 2861 690 2875
spec 102 364 1007
mp 2846 2876 2877
mp 2592 2878 1007
mp 2842 1007 2879
spec 2838 5 2880
mp 2588 2881 1007
spec 2802 112 2882
spec 2795 17 2883
= 128 512
imp 2885 89
all 2886
imp 2887 89
imp 1457 2139
imp 2764 2889
spec 210 112 1007
spec 2890 364 2891
= 562 1462
imp 2893 89
all 2894
imp 2895 89
= 1440 6
imp 2897 89
all 2898
imp 2899 89
imp 2900 2764
spec 252 112 1007
spec 2901 364 2902
mp 2896 2903 1007
mp 2888 2892 2904
mp 2415 2905 1007
mp 2789 2884 2906
mp 2785 2907 1007
mp 117 2770 2908
* 51 17
+ 2910 1
= 2911 2434
imp 2912 89
all 2913
imp 2914 89
= 25 2910
imp 2916 89
all 2917
imp 2918 89
* 51 112
= 113 2920
imp 2921 89
all 2922
imp 2923 89
+ 2920 1
= 2925 5
imp 2926 89
all 2927
imp 2928 89
imp 2929 121
imp 2924 2930
= 128 17
imp 2932 89
all 2933
imp 2934 89
imp 108 635
imp 2935 2936
all 2937
* 51 5
spec 125 5 1007
spec 2938 2939 2940
spec 2931 2416 2941
= 5 2939
imp 845 121
spec 110 5 1007
spec 2944 2939 2945
= 1 2910
spec 56 5 1007
refl 2939
law 2949
subst 2947 2939 5 2948 2950
mp 2943 2946 2951
mp 2919 2942 2952
+ 2434 1
= 2954 2434
imp 2955 89
all 2956
imp 2957 89
= 2925 2450
imp 2959 89
all 2960
imp 2961 89
+ 2450 1
= 2963 5
imp 2964 89
all 2965
imp 2966 89
imp 2967 2929
imp 2962 2968
* 51 127
+ 2970 1
= 2971 17
imp 2972 89
all 2973
imp 2974 89
= 2971 5
imp 2976 89
all 2977
imp 2978 89
imp 108 2979
imp 2975 2980
all 2981
spec 125 2939 1007
spec 2982 2416 2983
spec 2969 2416 2984
+ 2433 1
= 2986 2434
imp 2987 89
all 2988
imp 2989 89
= 2911 2433
imp 2991 89
all 2992
imp 2993 89
= 2925 2449
imp 2995 89
all 2996
imp 2997 89
+ 2449 1
= 2999 5
imp 3000 89
all 3001
imp 3002 89
imp 3003 2929
imp 2998 3004
spec 2982 1095 2983
spec 3005 2416 3006
= 25 17
imp 3008 89
all 3009
imp 3010 89
= 216 690
imp 3012 89
all 3013
imp 3014 89
= 216 751
imp 3016 89
all 3017
imp 3018 89
* 751 5
= 2925 3020
imp 3021 89
all 3022
imp 3023 89
imp 121 3024
imp 3019 3025
= 216 758
imp 3027 89
all 3028
imp 3029 89
* 758 5
= 2911 3031
imp 3032 89
all 3033
imp 3034 89
imp 108 3035
imp 3030 3036
all 3037
= 2911 148
imp 3039 89
all 3040
imp 3041 89
imp 108 3042
imp 493 3043
all 3044
all 3045
spec 157 51 1007
spec 3046 519 3047
spec 3038 5 3048
spec 3026 5 3049
mp 3015 3050 1007
spec 92 5 1007
mp 3011 3051 3052
mp 2994 3007 3053
= 1096 2416
spec 2988 1 1007
+ 2433 5
= 3057 1
* 5 519
+ 1 3059
= 1 2434
= 2434 8
* 690 1
* 1 690
= 3063 3064
spec 66 519 1007
spec 3065 5 3066
refl 2416
law 3068
subst 3062 1095 3059 3067 3069
subst 3061 2416 3060 3070 3069
+ 3059 1
* 17 690
+ 3073 1
+ 1 3073
= 3074 3075
spec 15 3059 1007
spec 3076 1 3077
= 3057 13
refl 1096
law 3080
subst 3079 1095 3059 3067 3081
subst 3058 3072 3060 3078 3082
subst 3058 3060 2416 3071 3083
mp 3055 3056 3084
intro 3085
mp 2990 3054 3086
mp 2915 2985 3087
= 2416 2416
imp 2481 2967
spec 110 2416 1007
spec 3090 2416 3091
mp 3089 3092 3069
mp 2958 3088 3093
mp 2915 2953 3094
mp 2754 2909 3095
subst 635 2416 127 2750 3096
mp 1931 1007 3097
intro 3098
= 665 2366
imp 3100 89
all 3101
imp 3102 89
+ 2371 112
= 1997 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3103 3109
imp 3110 89
= 562 2613
imp 3112 89
all 3113
imp 3114 89
+ 2618 127
= 2315 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3115 3121
imp 3122 89
imp 2626 1770
imp 3123 3124
= 169 2666
imp 3126 89
all 3127
imp 3128 89
+ 2671 17
= 2333 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3129 3135
imp 3136 89
imp 2679 104
imp 3137 3138
all 3139
= 169 2705
imp 3141 89
all 3142
imp 3143 89
+ 2710 17
= 2346 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 2718 104
imp 3152 3153
all 3154
all 3155
= 2492 462
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 460 3161
imp 3162 89
= 2492 617
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 616 3168
imp 3169 89
imp 3170 104
imp 3163 3171
all 3172
all 3173
all 3174
spec 630 758 1007
spec 3175 751 3176
spec 3156 364 3177
spec 3140 17 3178
spec 3125 1 3179
* 6 1997
s 3181
= 562 3182
imp 3183 89
all 3184
imp 3185 89
* 1 3182
+ 3187 127
= 2315 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3186 3193
imp 3194 89
subst 3195 112 364 1007 1007
mp 3111 3180 3196
mp 2379 3197 1007
subst 923 17 1 3198 1381
= 8 2434
imp 3200 89
spec 3201 1095 1007
mp 3089 3202 3069
intro 3203
subst 108 2416 127 2750 3204
subst 1945 1 17 3199 3205
mp 1931 1007 3206
intro 3207
mp 2415 3099 3208
intro 3209
dne 3210
mp 1931 1007 3211
intro 3212
gen 3213
mp 2381 2413 3214
intro 3215
dne 3216
mp 2364 1007 3217
intro 3218
gen 3219
mp 2326 2360 3220
intro 3221
dne 3222
intro 3223
intro 3224
gen 3225
gen 3226
intro 3227
gen 3228
intro 3229
intro 3230
gen 3231
mp 2243 2308 3232
mp 2185 2215 3233
intro 3234
intro 3235
intro 3236
intro 3237
gen 3238
gen 3239
gen 3240
gen 3241
gen 3242
gen 3243
gen 3244
mp 823 2162 3245
intro 3246
imp 363 268
imp 229 3248
all 3249
+ 364 17
+ 3251 1
= 3252 5
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3250 3257
imp 3258 89
imp 3259 89
imp 229 3260
imp 3261 89
imp 3262 89
all 3263
+ 512 112
+ 3265 1
= 3266 5
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 271 3271
imp 3272 89
imp 3273 89
imp 229 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
spec 281 113 1007
spec 3279 5 3280
* 563 5
s 3282
= 562 3283
imp 3284 89
all 3285
imp 3286 89
* 1 3283
+ 3288 127
= 17 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3287 3294
imp 3295 89
imp 2177 325
imp 1258 3297
all 3298
all 3299
imp 3300 89
imp 3296 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 699 650
imp 683 3310
all 3311
all 3312
imp 3313 89
all 3314
= 8 364
imp 3316 89
all 3317
imp 3318 89
imp 3319 268
imp 229 3320
all 3321
imp 2177 650
imp 1258 3323
all 3324
all 3325
imp 3326 89
all 3327
imp 3328 89
imp 1941 3329
imp 3322 3330
imp 229 3331
* 168 751
s 3333
= 7 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 5
= 758 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
imp 3347 650
imp 511 3348
all 3349
all 3350
imp 3351 89
all 3352
imp 3353 89
imp 2859 3354
imp 271 3355
imp 229 3356
all 3357
= 1997 521
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 518 3363
imp 3364 89
imp 3365 650
imp 511 3366
all 3367
all 3368
imp 3369 89
all 3370
imp 3371 89
imp 2870 3372
imp 271 3373
imp 229 3374
all 3375
all 3376
spec 663 127 1007
spec 3377 112 3378
spec 3358 17 3379
spec 3332 1 3380
mp 229 3381 1007
mp 3250 3382 1007
= 1932 3251
imp 3384 89
all 3385
imp 3386 89
= 1937 3265
imp 3388 89
all 3389
imp 3390 89
imp 3270 1941
imp 3391 3392
= 2847 17
imp 3394 89
all 3395
imp 3396 89
imp 108 2859
imp 3397 3398
all 3399
+ 127 5
spec 125 127 1007
spec 3400 3401 3402
spec 3393 1 3403
= 3401 3401
spec 3385 5 1007
refl 3401
law 3407
mp 3405 3406 3408
intro 3409
mp 3387 3404 3410
mp 3256 3411 1007
mp 2764 3383 3412
* 1462 5
s 3414
= 1440 3415
imp 3416 89
all 3417
imp 3418 89
* 1 3415
+ 3420 364
= 17 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3419 3426
imp 3427 89
imp 3347 325
imp 2799 3429
all 3430
all 3431
imp 3432 89
imp 3428 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
* 563 112
s 3442
= 562 3443
imp 3444 89
all 3445
imp 3446 89
* 1 3443
+ 3448 127
= 5 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3447 3454
imp 3455 89
= 7 381
imp 3457 89
all 3458
imp 3459 89
* 1 381
+ 3461 5
= 127 3462
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 3460 3467
imp 3468 89
= 112 3462
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3460 3474
imp 3475 89
imp 3469 3476
imp 1258 3477
all 3478
all 3479
imp 3480 89
imp 3456 3481
imp 3482 89
imp 3483 89
all 3484
imp 3319 416
imp 229 3486
all 3487
imp 1945 497
imp 229 3489
all 3490
* 1462 127
s 3492
= 169 3493
imp 3494 89
all 3495
imp 3496 89
* 1 3493
+ 3498 17
= 5 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3497 3504
imp 3505 89
= 364 521
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 518 3511
imp 3512 89
imp 3513 535
imp 2799 3514
all 3515
all 3516
imp 3517 89
imp 3506 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 264 3523
imp 3491 3524
imp 493 3525
imp 264 368
imp 229 3527
all 3528
= 169 384
imp 3530 89
all 3531
imp 3532 89
* 1 384
+ 3534 17
= 5 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
= 512 692
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 689 3547
imp 3548 89
= 112 692
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 689 3554
imp 3555 89
imp 3549 3556
imp 511 3557
all 3558
all 3559
imp 3560 89
imp 3542 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 363 3566
imp 3529 3567
imp 359 3568
all 3569
spec 551 1 1007
spec 550 5 3571
spec 3570 112 3572
spec 3526 17 3573
mp 225 3574 1007
mp 3488 3575 1007
= 3266 17
imp 3577 89
all 3578
imp 3579 89
= 113 3265
imp 3581 89
all 3582
imp 3583 89
+ 519 127
= 128 3585
imp 3586 89
all 3587
imp 3588 89
+ 3585 1
= 3590 5
imp 3591 89
all 3592
imp 3593 89
imp 3594 635
imp 3589 3595
spec 2767 3251 2768
spec 3596 5 3597
+ 17 364
= 3599 3251
spec 3582 364 1007
+ 1 112
= 113 3602
spec 15 17 1007
spec 3603 364 3604
mp 3600 3601 3605
intro 3606
mp 3584 3598 3607
mp 3580 3608 1007
mp 117 3576 3609
* 2041 5
s 3611
= 1463 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 512
= 17 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
* 168 758
s 3626
= 7 3627
imp 3628 89
all 3629
imp 3630 89
* 1 3627
+ 3632 5
= 1997 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3631 3638
imp 3639 89
imp 3640 325
imp 2818 3641
all 3642
all 3643
imp 3644 89
imp 3625 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
spec 3651 1 1007
imp 2177 3476
imp 1258 3655
all 3656
all 3657
imp 3658 89
imp 3456 3659
imp 3660 89
spec 3436 17 1007
mp 3456 1007 1007
= 364 739
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 737 3668
imp 3669 89
= 127 739
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
imp 737 3675
imp 3676 89
imp 3670 3677
imp 1487 3678
= 364 692
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 689 3684
imp 3685 89
imp 3549 3686
imp 2818 3687
all 3688
spec 3689 5 1007
spec 3679 1 3690
mp 1258 3691 1007
= 7 753
imp 3693 89
all 3694
imp 3695 89
+ 759 5
= 758 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3696 3702
imp 3703 89
imp 3704 3670
imp 1487 3705
imp 3640 3549
imp 2818 3707
all 3708
spec 3709 5 1007
spec 3706 1 3710
mp 1258 3711 1007
mp 2177 3712 1007
mp 3469 3692 3713
intro 3714
intro 3715
gen 3716
gen 3717
mp 3658 3663 3718
intro 3719
mp 3661 3662 3720
intro 3721
mp 3438 3654 3722
intro 3723
intro 3724
mp 3480 1007 1007
intro 3726
intro 3727
mp 3482 1007 3728
intro 3729
dne 3730
mp 3480 3725 3731
intro 3732
intro 3663
intro 3734
mp 3482 1007 3735
intro 3736
dne 3737
mp 3456 3733 3738
intro 3739
mp 3483 3740 1007
mp 3653 1007 3741
intro 3742
gen 3743
mp 3485 3610 3744
intro 3745
dne 3746
mp 3441 1007 3747
intro 3748
gen 3749
mp 3315 3413 3750
intro 3751
dne 3752
intro 3753
mp 3256 1007 1007
intro 3755
intro 3756
mp 3258 1007 3757
intro 3758
dne 3759
mp 3256 3754 3760
intro 3761
mp 3250 1007 1007
intro 3763
intro 3764
mp 3258 1007 3765
intro 3766
dne 3767
mp 3250 3762 3768
intro 3769
mp 3259 1007 1007
intro 3771
intro 3772
mp 3261 1007 3773
intro 3774
dne 3775
mp 3259 3770 3776
intro 3777
mp 229 1007 1007
intro 3779
intro 3780
mp 3261 1007 3781
intro 3782
dne 3783
mp 229 3778 3784
intro 3785
mp 3262 3786 1007
mp 3309 1007 3787
intro 3788
gen 3789
mp 3264 3281 3790
intro 3791
dne 3792
gen 3793
gen 3794
gen 3795
gen 3796
mp 716 3247 3797
intro 3798
imp 699 3476
imp 1420 3800
all 3801
all 3802
imp 3803 89
all 3804
imp 3805 89
imp 264 3806
all 3807
spec 3807 5 1007
mp 3011 3809 3052
intro 3810
imp 2235 3800
all 3812
all 3813
imp 3814 89
all 3815
imp 3816 89
imp 423 3817
imp 3807 3818
all 3819
imp 2262 651
all 3821
all 3822
imp 3823 89
all 3824
imp 3825 89
imp 2278 3826
ind 3807
= 512 3462
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 3460 3833
imp 3834 89
= 0 318
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 307 3840
imp 3841 89
imp 3835 3842
imp 2262 3843
all 3844
all 3845
spec 3824 0 1007
mp 3846 3847 2304
intro 3848
intro 3849
mp 3827 3828 3850
mp 264 1007 1007
= 169 563
imp 3853 89
all 3854
imp 3855 89
imp 2177 535
imp 3856 3857
all 3858
all 3859
imp 3860 89
all 3861
imp 3862 89
imp 746 89
all 3864
imp 699 89
all 3866
imp 3867 89
= 751 318
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 307 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
all 3878
spec 335 364 1007
spec 3879 127 3880
spec 3868 5 3881
= 169 1462
imp 3883 89
all 3884
imp 3885 89
imp 3347 3556
imp 3886 3887
all 3888
all 3889
imp 3890 89
all 3891
imp 3892 89
* 561 364
s 3894
= 169 3895
imp 3896 89
all 3897
imp 3898 89
* 1 3895
+ 3900 17
= 5 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3899 3906
imp 3907 89
imp 3686 3556
imp 683 3909
all 3910
all 3911
imp 3912 89
imp 3908 3913
imp 3914 89
imp 3915 89
all 3916
= 59 512
imp 3918 89
all 3919
imp 3920 89
imp 3319 3921
imp 229 3922
all 3923
* 563 512
s 3925
= 169 3926
imp 3927 89
all 3928
imp 3929 89
* 1 3926
+ 3931 17
= 5 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3930 3937
imp 3938 89
= 512 2170
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 2168 3944
imp 3945 89
= 112 2170
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 2168 3951
imp 3952 89
imp 3946 3953
imp 1258 3954
all 3955
all 3956
imp 3957 89
imp 3939 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3319 3963
imp 3924 3964
imp 957 3965
= 59 519
imp 3967 89
all 3968
imp 3969 89
imp 264 3970
imp 229 3971
all 3972
= 169 769
imp 3974 89
all 3975
imp 3976 89
+ 774 17
= 5 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3977 3983
imp 3984 89
= 519 3340
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3338 3990
imp 3991 89
= 112 3340
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3338 3997
imp 3998 89
imp 3992 3999
imp 511 4000
all 4001
all 4002
imp 4003 89
imp 3985 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 1945 4009
imp 3973 4010
imp 1033 4011
all 4012
= 690 521
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 518 4018
imp 4019 89
imp 4020 535
imp 511 4021
all 4022
all 4023
imp 4024 89
imp 507 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 264 4030
imp 500 4031
imp 493 4032
all 4033
all 4034
spec 551 5 1007
spec 4035 112 4036
spec 4013 17 4037
spec 3966 1 4038
mp 359 4039 1007
= 8 519
imp 4041 89
all 4042
imp 4043 89
imp 4044 3921
imp 229 4045
spec 4046 1 1007
mp 229 4047 1007
= 25 364
imp 4049 89
all 4050
imp 4051 89
imp 2764 108
imp 4052 4053
spec 125 1 1007
spec 124 112 4055
spec 4054 364 4056
mp 363 4057 1007
mp 2888 4058 1007
mp 1945 4048 4059
intro 4060
intro 4061
gen 4062
mp 371 4040 4063
= 2847 127
imp 4065 89
all 4066
imp 4067 89
= 25 690
imp 4069 89
all 4070
imp 4071 89
imp 2870 108
imp 4072 4073
spec 124 512 4055
spec 4074 112 4075
= 8 690
imp 4077 89
all 4078
imp 4079 89
imp 2200 4080
= 8 751
imp 4082 89
all 4083
imp 4084 89
imp 2177 4085
all 4086
= 758 318
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 307 4092
imp 4093 89
= 8 758
imp 4095 89
all 4096
imp 4097 89
imp 4094 4098
all 4099
all 4100
spec 556 512 1007
spec 4101 364 4102
spec 4087 17 4103
spec 4081 1 4104
mp 746 4105 1007
mp 4044 4076 4106
mp 4068 4107 1007
mp 363 4064 4108
= 169 2041
imp 4110 89
all 4111
imp 4112 89
imp 3640 3953
imp 4113 4114
all 4115
all 4116
imp 4117 89
all 4118
imp 4119 89
spec 4118 1 1007
= 5 364
imp 4122 89
= 665 519
imp 4124 89
all 4125
imp 4126 89
* 283 690
s 4128
= 7 4129
imp 4130 89
all 4131
imp 4132 89
* 1 4129
+ 4134 5
= 512 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4133 4140
imp 4141 89
= 127 4135
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4133 4147
imp 4148 89
imp 4142 4149
imp 4127 4150
= 364 3340
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 3338 4156
imp 4157 89
imp 3992 4158
imp 2799 4159
all 4160
spec 4161 5 1007
spec 4151 1 4162
mp 683 4163 1007
* 283 758
s 4165
= 7 4166
imp 4167 89
all 4168
imp 4169 89
* 1 4166
+ 4171 5
= 1997 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4170 4177
imp 4178 89
imp 4179 4142
imp 4127 4180
imp 2396 3992
imp 2799 4182
all 4183
spec 4184 5 1007
spec 4181 1 4185
mp 683 4186 1007
mp 3347 4187 1007
mp 3686 4164 4188
intro 4189
= 25 512
imp 4191 89
all 4192
imp 4193 89
imp 846 2110
imp 121 4195
spec 210 5 1007
spec 4196 364 4197
= 665 6
imp 4199 89
all 4200
imp 4201 89
imp 4202 121
spec 252 5 1007
spec 4203 364 4204
mp 3886 4205 1007
mp 4194 4198 4206
mp 4123 4207 1007
mp 683 4190 4208
mp 3556 1007 4209
intro 4210
* 6 690
s 4212
= 169 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 17
= 127 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
= 1 17
refl 5
law 4228
subst 4227 5 364 1007 4229
* 1462 751
s 4231
= 7 4232
imp 4233 89
all 4234
imp 4235 89
* 1 4232
+ 4237 5
= 758 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4236 4243
imp 4244 89
* 2041 690
s 4246
= 7 4247
imp 4248 89
all 4249
imp 4250 89
* 1 4247
+ 4252 5
= 127 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4251 4258
imp 4259 89
= 562 4232
imp 4261 89
all 4262
imp 4263 89
+ 4237 127
= 758 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
* 2041 758
s 4273
= 1440 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 364
= 1997 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
= 7 4274
imp 4288 89
all 4289
imp 4290 89
+ 4279 5
= 1997 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4291 4297
imp 4298 89
imp 4299 1456
imp 4287 4300
* 2484 1997
s 4302
= 169 4303
imp 4304 89
all 4305
imp 4306 89
* 1 4303
+ 4308 17
= 2315 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4307 4314
imp 4315 89
= 7 4303
imp 4317 89
all 4318
imp 4319 89
+ 4308 5
= 2315 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4320 4326
imp 4327 89
imp 4328 104
imp 4316 4329
all 4330
* 283 2315
s 4332
= 169 4333
imp 4334 89
all 4335
imp 4336 89
* 1 4333
+ 4338 17
= 2333 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4337 4344
imp 4345 89
= 7 4333
imp 4347 89
all 4348
imp 4349 89
+ 4338 5
= 2333 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4350 4356
imp 4357 89
imp 4358 104
imp 4346 4359
all 4360
all 4361
= 2346 462
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 460 4367
imp 4368 89
= 2346 617
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 616 4374
imp 4375 89
imp 4376 104
imp 4369 4377
all 4378
all 4379
all 4380
spec 630 751 1007
spec 4381 690 4382
spec 4362 364 4383
spec 4331 112 4384
spec 4301 1 4385
mp 4272 4386 1007
mp 4245 4387 1007
subst 4260 112 1 4388 1007
intro 4389
* 6 758
s 4391
= 169 4392
imp 4393 89
all 4394
imp 4395 89
* 1 4392
+ 4397 17
= 1997 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4396 4403
imp 4404 89
= 1 512
refl 364
law 4407
subst 4406 364 5 4230 4408
subst 4405 5 364 4409 1007
mp 4245 4390 4410
subst 4226 364 5 4230 4411
mp 3556 1007 4412
intro 4413
mp 4123 4211 4414
intro 4415
dne 4416
intro 4417
intro 4418
gen 4419
gen 4420
mp 3890 4121 4421
intro 4422
intro 4423
mp 3912 1007 1007
intro 4425
intro 4426
mp 3914 1007 4427
intro 4428
dne 4429
mp 3912 4424 4430
intro 4431
mp 3908 1007 1007
intro 4433
intro 4434
mp 3914 1007 4435
intro 4436
dne 4437
mp 3908 4432 4438
intro 4439
mp 3915 4440 1007
mp 4120 1007 4441
intro 4442
gen 4443
mp 3917 4109 4444
intro 4445
dne 4446
mp 3893 1007 4447
intro 4448
gen 4449
mp 3865 3882 4450
intro 4451
dne 4452
mp 3863 1007 4453
intro 4454
gen 4455
mp 3805 3852 4456
intro 4457
dne 4458
intro 4459
= 25 168
imp 4461 89
all 4462
imp 4463 89
imp 186 108
imp 4464 4465
spec 124 193 4055
spec 4466 17 4467
spec 102 1 1007
mp 102 4468 4469
mp 423 4470 1007
mp 264 4460 4471
intro 4472
intro 4473
gen 4474
mp 3820 3851 4475
mp 3808 3811 4476
intro 4477
intro 4478
intro 4479
gen 4480
gen 4481
gen 4482
gen 4483
mp 664 3799 4484
intro 4485
+ 470 5
= 4487 364
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 616 4492
imp 4493 89
+ 470 17
= 4495 364
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 460 4500
imp 4501 89
= 665 3895
imp 4503 89
all 4504
imp 4505 89
* 3895 1
+ 4507 112
= 4508 512
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
= 7 3895
imp 4516 89
all 4517
imp 4518 89
+ 4507 5
= 4520 512
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4519 4525
imp 4526 89
imp 4527 845
imp 4515 4528
* 3926 1
+ 4530 17
= 4531 519
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 3930 4536
imp 4537 89
= 7 3926
imp 4539 89
all 4540
imp 4541 89
+ 4530 5
= 4543 519
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4542 4548
imp 4549 89
imp 4550 104
imp 4538 4551
all 4552
= 587 690
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 586 4558
imp 4559 89
= 289 690
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 287 4565
imp 4566 89
imp 4567 104
imp 4560 4568
all 4569
all 4570
spec 606 127 1007
spec 4571 302 4572
spec 4553 5 4573
spec 4529 1 4574
+ 3900 5
= 512 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4519 4581
imp 4582 89
imp 4583 4527
* 514 1
+ 4585 5
= 4586 519
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 518 4591
imp 4592 89
imp 528 4593
all 4594
= 690 318
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 307 4600
imp 4601 89
= 309 690
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 307 4607
imp 4608 89
imp 4602 4609
all 4610
all 4611
spec 611 127 1007
spec 4612 112 4613
spec 4595 17 4614
spec 4584 5 4615
mp 469 4616 1007
mp 4502 4575 4617
spec 4584 1 4615
mp 624 4619 1007
mp 4494 4618 4620
intro 4621
intro 4622
gen 4623
gen 4624
gen 4625
gen 4626
gen 4627
mp 631 4486 4628
intro 4629
mp 307 1007 1007
intro 4631
intro 4632
mp 324 1007 4633
intro 4634
dne 4635
mp 307 1007 4636
mp 322 1007 1007
intro 4638
intro 4639
mp 324 1007 4640
intro 4641
dne 4642
spec 4497 1 1007
* 428 5
+ 4645 17
= 4646 1
subst 2076 127 318 1007 2078
= 4646 42
= 470 461
spec 66 303 1007
spec 4650 1 4651
refl 309
law 4653
subst 4649 308 317 4652 4654
subst 4647 318 127 4648 4655
mp 310 4644 4656
intro 4657
mp 4499 1007 4658
intro 4659
gen 4660
mp 321 4643 4661
intro 4662
dne 4663
mp 313 4637 4664
intro 4665
intro 4666
gen 4667
gen 4668
gen 4669
gen 4670
mp 612 4630 4671
intro 4672
imp 573 89
all 4674
+ 568 17
= 569 4676
= 1185 3602
imp 4678 1754
spec 2069 17 2070
spec 4679 568 4680
* 563 17
+ 4682 127
= 4683 1
= 512 1
* 563 1
+ 4686 112
+ 4682 112
= 4687 4688
imp 264 845
imp 121 4690
spec 214 5 1007
spec 4691 1 4692
= 665 563
imp 4694 89
all 4695
imp 4696 89
+ 3282 112
= 4698 512
+ 4686 127
= 4700 512
imp 4701 204
imp 4699 4702
imp 2896 4703
= 1440 2041
imp 4705 89
all 4706
imp 4707 89
+ 3414 127
= 4709 519
* 1462 1
+ 4711 364
= 4712 519
imp 4713 204
imp 4710 4714
imp 4708 4715
all 4716
= 1463 2484
imp 4718 89
all 4719
imp 4720 89
+ 3611 364
= 4722 690
* 2041 1
+ 4724 17
= 4725 690
imp 4726 204
imp 4723 4727
imp 4721 4728
all 4729
all 4730
s 751
= 562 4732
imp 4733 89
all 4734
imp 4735 89
* 2484 5
+ 4737 112
= 4738 751
* 2484 1
+ 4740 17
= 4741 751
imp 4742 204
imp 4739 4743
imp 4736 4744
all 4745
all 4746
all 4747
all 1996
spec 581 364 1007
spec 4749 127 4750
spec 4748 17 4751
spec 4731 112 4752
spec 4717 1 4753
spec 4704 5 4754
mp 4697 4755 1007
mp 573 4756 1007
mp 570 4757 1007
mp 108 4693 4758
= 1440 1462
imp 4760 89
all 4761
imp 4762 89
= 4683 512
= 4687 512
imp 4765 264
imp 4764 4766
imp 4763 4767
= 1463 2041
imp 4769 89
all 4770
imp 4771 89
+ 3414 364
= 4773 519
+ 4711 127
= 4775 519
imp 4776 204
imp 4774 4777
imp 4772 4778
all 4779
= 2042 2484
imp 4781 89
all 4782
imp 4783 89
+ 3611 512
= 4785 690
imp 4786 4727
imp 4784 4787
all 4788
all 4789
spec 4748 112 4751
spec 4790 17 4791
spec 4780 5 4792
spec 4768 1 4793
mp 567 4794 1007
mp 570 4795 1007
mp 573 4796 1007
mp 204 4759 4797
subst 4227 5 1 4798 4229
subst 1667 1 5 4799 1676
refl 4676
law 4801
subst 4689 5 1 4800 4802
= 1 4698
refl 572
law 4805
subst 4804 572 364 1007 4806
subst 4685 572 4676 4803 4807
subst 4684 364 4676 4808 1007
mp 4677 4681 4809
mp 1430 1007 4810
intro 4811
gen 4812
mp 4675 1007 4813
intro 4814
dne 4815
mp 37 1007 4816
intro 4817
gen 4818
mp 590 1007 4819
intro 4820
dne 4821
intro 4822
mp 598 1007 1007
intro 4824
intro 4825
mp 600 1007 4826
intro 4827
dne 4828
mp 598 4823 4829
intro 4830
mp 287 1007 1007
intro 4832
intro 4833
mp 600 1007 4834
intro 4835
dne 4836
mp 287 4831 4837
intro 4838
mp 601 4839 1007
intro 4840
mp 591 1007 1007
intro 4842
intro 4843
mp 593 1007 4844
intro 4845
dne 4846
mp 591 4841 4847
intro 4848
mp 586 1007 1007
intro 4850
intro 4851
mp 593 1007 4852
intro 4853
dne 4854
mp 586 4849 4855
intro 4856
mp 594 4857 1007
intro 4858
intro 4859
gen 4860
gen 4861
gen 4862
gen 4863
mp 607 4673 4864
intro 4865
s 4683
+ 4867 1
= 4868 4683
imp 4869 89
all 4870
imp 4871 89
spec 181 569 1007
+ 4698 1
= 4874 4683
imp 4875 89
all 4876
imp 4877 89
= 4868 4698
imp 4879 89
all 4880
imp 4881 89
* 1462 112
+ 4883 364
s 4884
+ 4885 1
* 1462 17
+ 4887 127
= 4886 4888
imp 4889 89
all 4890
imp 4891 89
+ 4888 1
= 4893 5
imp 4894 89
all 4895
imp 4896 89
= 4886 5
imp 4898 89
all 4899
imp 4900 89
imp 4897 4901
imp 4892 4902
* 2041 127
+ 4904 512
s 4905
+ 4906 1
= 4907 17
imp 4908 89
all 4909
imp 4910 89
= 4907 5
imp 4912 89
all 4913
imp 4914 89
imp 108 4915
imp 4911 4916
all 4917
s 569
spec 125 4919 1007
spec 4918 572 4920
spec 4903 569 4921
+ 4682 563
+ 4923 1
= 4924 4698
imp 4925 89
all 4926
imp 4927 89
= 4868 4923
imp 4929 89
all 4930
imp 4931 89
+ 4883 1462
= 4886 4933
imp 4934 89
all 4935
imp 4936 89
+ 4933 1
= 4938 5
imp 4939 89
all 4940
imp 4941 89
imp 4942 4901
imp 4937 4943
+ 568 561
spec 4918 4945 4920
spec 4944 572 4946
+ 4682 561
+ 4948 1
= 4949 4923
imp 4950 89
all 4951
imp 4952 89
= 4868 4948
imp 4954 89
all 4955
imp 4956 89
+ 4883 563
= 4886 4958
imp 4959 89
all 4960
imp 4961 89
+ 4958 1
= 4963 5
imp 4964 89
all 4965
imp 4966 89
imp 4967 4901
imp 4962 4968
+ 568 283
spec 4918 4970 4920
spec 4969 4945 4971
= 4919 4970
= 4867 1
imp 4974 4901
spec 110 4919 1007
spec 4975 4970 4976
= 1 4948
addS 568 112
law 4979
refl 4970
law 4981
subst 4978 4970 4919 4980 4982
mp 4973 4977 4983
mp 4957 4972 4984
+ 4682 1
= 4986 4682
imp 4987 89
all 4988
imp 4989 89
+ 4883 1
= 4991 4883
imp 4992 89
all 4993
imp 4994 89
+ 4883 5
= 4963 4996
imp 4997 89
all 4998
imp 4999 89
imp 2139 5000
imp 4995 5001
+ 4904 1
= 5003 4904
imp 5004 89
all 5005
imp 5006 89
+ 4904 17
+ 5008 1
+ 4904 5
= 5009 5010
imp 5011 89
all 5012
imp 5013 89
imp 108 5014
imp 5007 5015
all 5016
* 2484 364
+ 5018 1
= 5019 112
imp 5020 89
all 5021
imp 5022 89
+ 5018 17
+ 5024 1
= 5025 135
imp 5026 89
all 5027
imp 5028 89
imp 108 5029
imp 5023 5030
all 5031
all 5032
spec 144 568 1007
spec 5033 568 5034
spec 5017 283 5035
spec 5002 561 5036
spec 92 568 1007
mp 4990 5037 5038
mp 567 5039 1007
mp 4953 4985 5040
mp 4932 4947 5041
+ 3282 1
= 5043 4698
imp 5044 89
all 5045
imp 5046 89
= 4924 3282
imp 5048 89
all 5049
imp 5050 89
= 4938 4887
imp 5052 89
all 5053
imp 5054 89
+ 4887 1
= 5056 5
imp 5057 89
all 5058
imp 5059 89
imp 5060 4942
imp 5055 5061
+ 4904 2041
+ 5063 1
= 5064 17
imp 5065 89
all 5066
imp 5067 89
= 5064 5
imp 5069 89
all 5070
imp 5071 89
imp 108 5072
imp 5068 5073
all 5074
spec 125 4945 1007
spec 5075 571 5076
spec 5062 572 5077
* 563 168
+ 5079 1
= 5080 3282
imp 5081 89
all 5082
imp 5083 89
= 4924 5079
imp 5085 89
all 5086
imp 5087 89
* 1462 283
= 4938 5089
imp 5090 89
all 5091
imp 5092 89
+ 5089 1
= 5094 5
imp 5095 89
all 5096
imp 5097 89
imp 5098 4942
imp 5093 5099
* 561 6
spec 5075 5101 5076
spec 5100 571 5102
= 4945 5101
= 4923 1
imp 5105 4942
spec 110 4945 1007
spec 5106 5101 5107
= 1 5079
mulS 561 5
law 5110
refl 5101
law 5112
subst 5109 5101 4945 5111 5113
mp 5104 5108 5114
mp 5088 5103 5115
= 1440 563
imp 5117 89
all 5118
imp 5119 89
= 1463 1462
imp 5121 89
all 5122
imp 5123 89
= 5094 3414
imp 5125 89
all 5126
imp 5127 89
imp 2110 5128
imp 5124 5129
= 2042 2041
imp 5131 89
all 5132
imp 5133 89
* 2041 17
+ 5135 1
= 5136 3611
imp 5137 89
all 5138
imp 5139 89
imp 108 5140
imp 5134 5141
all 5142
= 2645 112
imp 5144 89
all 5145
imp 5146 89
* 2484 17
+ 5148 1
= 5149 148
imp 5150 89
all 5151
imp 5152 89
imp 108 5153
imp 5147 5154
all 5155
all 5156
spec 157 561 1007
spec 5157 561 5158
spec 5143 6 5159
spec 5130 1 5160
spec 92 561 1007
mp 5120 5161 5162
mp 186 5163 1007
mp 5084 5116 5164
mp 5051 5078 5165
= 572 572
spec 5045 17 1007
mp 5167 5168 4806
intro 5169
mp 5047 5166 5170
mp 4928 5042 5171
mp 4882 4922 5172
= 572 569
= 4698 1
imp 5175 4897
spec 110 572 1007
spec 5176 569 5177
= 1 4683
refl 569
law 5180
subst 5179 569 364 1007 5181
subst 5175 364 569 5182 1007
mp 5174 5178 5183
mp 4878 5173 5184
mp 4872 4873 5185
intro 5186
imp 204 89
spec 559 1 1007
spec 558 5 5189
mp 5188 5190 1007
mp 186 5187 5191
intro 5192
dne 5193
intro 5194
intro 5195
intro 5196
gen 5197
gen 5198
gen 5199
gen 5200
gen 5201
gen 5202
mp 582 4866 5203
intro 5204
imp 1667 89
spec 210 1 1007
spec 209 5 5207
imp 272 264
spec 206 5 1007
spec 5209 1 5210
mp 200 5211 1007
mp 204 5208 5212
spec 2944 1 2945
subst 1667 1 5 1007 1676
mp 104 5214 5215
mp 108 1007 5216
intro 5217
mp 5206 5213 5218
intro 5219
gen 5220
gen 5221
mp 560 5205 5222
intro 5223
+ 5 317
= 5225 127
spec 4050 317 1007
* 5 428
+ 17 5228
= 5229 1
= 25 42
spec 15 5 1007
spec 5231 317 5232
subst 5230 318 127 4648 5233
mp 5226 5227 5234
intro 5235
mp 4052 1007 5236
intro 5237
gen 5238
mp 321 4643 5239
intro 5240
dne 5241
intro 5242
gen 5243
gen 5244
gen 5245
gen 5246
mp 557 5224 5247
intro 5248
s 2021
* 5250 1
* 3895 17
s 5252
= 5251 5253
imp 5254 89
all 5255
imp 5256 89
imp 863 5257
all 5258
imp 5259 89
all 5260
imp 204 368
imp 229 5262
all 5263
* 6 512
s 5265
* 5266 1
* 733 17
s 5268
= 5267 5269
imp 5270 89
all 5271
imp 5272 89
imp 423 5273
all 5274
imp 5275 89
all 5276
imp 5277 89
imp 5264 5278
imp 359 5279
spec 442 17 1007
spec 5280 5 5281
mp 493 5282 1007
mp 500 5283 1007
+ 3900 112
= 5 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 4506 5290
imp 5291 89
imp 699 3556
imp 683 5293
all 5294
all 5295
imp 5296 89
imp 5292 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
s 4645
* 427 364
+ 5304 17
* 5303 5305
+ 364 5306
= 5307 462
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 460 5312
imp 5313 89
* 3926 112
s 5315
* 3925 519
+ 5317 127
* 5316 5318
+ 519 5319
= 5320 521
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 518 5325
imp 5326 89
imp 528 5327
imp 511 5328
all 5329
all 5330
imp 5331 89
imp 5314 5332
imp 5333 89
s 308
* 302 127
+ 5336 5
* 5335 5337
+ 127 5338
spec 5300 5339 1007
= 25 427
imp 5341 89
all 5342
imp 5343 89
imp 121 4202
spec 175 5 1007
spec 5345 302 5346
= 128 427
imp 5348 89
all 5349
imp 5350 89
imp 2764 121
imp 1931 5352
spec 2938 112 2940
spec 5353 302 5354
mp 2364 5355 1007
= 2971 427
imp 5357 89
all 5358
imp 5359 89
= 128 2970
imp 5361 89
all 5362
imp 5363 89
* 51 364
= 1932 5365
imp 5366 89
all 5367
imp 5368 89
+ 5365 1
= 5370 5
imp 5371 89
all 5372
imp 5373 89
imp 5374 2764
imp 5369 5375
= 1937 17
imp 5377 89
all 5378
imp 5379 89
imp 108 1941
imp 5380 5381
all 5382
spec 125 112 1007
spec 5383 2920 5384
spec 5376 302 5385
= 112 2920
imp 1456 2764
spec 110 112 1007
spec 5388 2920 5389
= 1 2970
spec 56 112 1007
refl 2920
law 5393
subst 5391 2920 112 5392 5394
mp 5387 5390 5395
mp 5364 5386 5396
= 128 127
imp 5398 89
all 5399
imp 5400 89
= 5370 568
imp 5402 89
all 5403
imp 5404 89
imp 2764 5405
imp 1889 5406
= 216 563
imp 5408 89
all 5409
imp 5410 89
= 2911 3282
imp 5412 89
all 5413
imp 5414 89
imp 108 5415
imp 5411 5416
all 5417
spec 3046 168 3047
spec 5418 112 5419
spec 5407 112 5420
spec 220 17 1007
mp 1885 5421 5422
spec 92 112 1007
mp 5401 5423 5424
mp 5360 5397 5425
mp 5351 5356 5426
mp 5344 5347 5427
mp 460 1007 5428
* 1 5337
+ 5430 127
* 5431 303
+ 5432 5
= 5339 5433
spec 5309 5431 1007
s 470
* 5436 5305
+ 364 5437
* 1 5305
+ 5439 364
* 5440 428
+ 5441 17
= 5438 5442
s 4507
* 3894 512
+ 5445 5
* 5444 5446
+ 512 5447
* 1 5446
+ 5449 512
* 5450 3895
+ 5451 5
= 5448 5452
all 5453
s 4530
* 3925 17
+ 5456 5
* 5455 5457
+ 17 5458
* 1 5457
+ 5460 17
* 5461 3926
+ 5462 5
= 5459 5463
all 5464
all 5465
spec 455 302 1007
spec 5466 127 5467
spec 5454 5 5468
spec 5443 1 5469
mp 5434 5435 5470
intro 5471
mp 5311 5429 5472
intro 5473
mp 5314 1007 5474
= 4585 5319
imp 5476 89
all 5477
imp 5478 89
= 690 3978
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 3977 5484
imp 5485 89
* 769 1
= 5487 5
imp 5488 89
all 5489
imp 5490 89
+ 690 5
= 5492 3978
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 3977 5497
imp 5498 89
imp 5491 5499
imp 5486 5500
+ 5445 112
* 5253 5502
* 561 690
s 5504
= 169 5505
imp 5506 89
all 5507
imp 5508 89
* 1 5505
+ 5510 17
= 751 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 5509 5516
imp 5517 89
* 5505 1
= 5519 5
imp 5520 89
all 5521
imp 5522 89
+ 751 5
= 5524 5511
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5509 5529
imp 5530 89
imp 5523 5531
imp 5518 5532
all 5533
* 753 1
= 5535 5
imp 5536 89
all 5537
imp 5538 89
+ 758 5
= 5540 760
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 757 5545
imp 5546 89
imp 5539 5547
imp 767 5548
all 5549
all 5550
= 1997 462
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 460 5556
imp 5557 89
+ 1997 5
= 5559 462
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 460 5564
imp 5565 89
imp 474 5566
imp 5558 5567
all 5568
all 5569
all 5570
spec 488 512 1007
spec 5571 364 5572
spec 5551 5 5573
spec 5534 1 5574
spec 5501 5503 5575
mp 528 5576 1007
= 4585 5316
imp 5578 89
all 5579
imp 5580 89
* 1462 519
s 5582
* 5583 127
s 5584
= 5487 5585
imp 5586 89
all 5587
imp 5588 89
* 5585 5
= 5487 5590
imp 5591 89
all 5592
imp 5593 89
imp 5589 5594
= 5519 17
imp 5596 89
all 5597
imp 5598 89
= 5519 69
imp 5600 89
all 5601
imp 5602 89
imp 5599 5603
all 5604
spec 249 5250 1007
spec 5605 5253 5606
spec 5595 5502 5607
* 6 519
s 5609
* 5610 1
= 5611 5585
imp 5612 89
all 5613
imp 5614 89
imp 961 5615
spec 5616 5 1007
mp 511 5617 1007
mp 5581 5608 5618
mp 5479 5577 5619
intro 5620
intro 5621
gen 5622
gen 5623
mp 5331 5475 5624
intro 5625
mp 5334 5340 5626
intro 5627
mp 5302 1007 5628
intro 5629
gen 5630
mp 5261 5284 5631
intro 5632
dne 5633
intro 5634
intro 5635
intro 5636
gen 5637
gen 5638
gen 5639
gen 5640
mp 552 5249 5641
intro 5642
mp 460 1007 1007
intro 5644
intro 5645
mp 468 1007 5646
intro 5647
dne 5648
mp 460 1007 5649
mp 466 1007 1007
intro 5651
intro 5652
mp 468 1007 5653
intro 5654
dne 5655
+ 512 17
= 5657 5285
imp 5658 89
all 5659
imp 5660 89
= 4507 17
imp 5662 89
all 5663
+ 519 112
+ 3931 127
= 5665 5666
imp 5667 89
all 5668
imp 5669 89
* 8 3895
+ 5671 112
= 5657 5672
spec 5668 8 1007
* 18 3926
+ 5675 127
= 3602 5676
* 5 3895
+ 5678 112
= 1 519
refl 512
law 5681
subst 5680 512 5679 1007 5682
* 17 3926
+ 5684 127
+ 5685 1
= 5686 5676
* 3926 5
= 1 5688
refl 4507
law 5690
subst 5689 4507 17 1007 5691
subst 923 17 4507 5692 1381
+ 5685 5688
= 5694 1
* 127 364
* 1 5696
* 5 5696
* 5 364
+ 5699 112
+ 5698 5700
+ 5 5701
+ 1190 5702
+ 5697 5703
+ 1 5704
= 1 5676
= 5676 1
+ 5698 5699
+ 5 5708
+ 1190 5709
+ 5697 5710
+ 1 5711
+ 5712 112
* 364 512
* 5 5714
* 5 512
* 17 5714
* 17 512
+ 5717 5718
+ 17 5719
+ 5716 5720
+ 5715 5721
+ 5 5722
+ 5723 127
= 5724 1
+ 5711 112
+ 1 5726
+ 5722 127
+ 5 5728
= 5729 8
= 5728 1
+ 5710 112
+ 5697 5732
+ 5721 127
+ 5715 5734
+ 5715 1
= 5735 5736
= 5734 1
+ 5709 112
+ 1190 5739
+ 5720 127
+ 5716 5741
+ 5716 1
= 5742 5743
= 5741 1
+ 5708 112
+ 5 5746
+ 5719 127
+ 17 5748
= 5749 25
+ 5719 1
+ 5718 1
+ 5717 5752
= 5751 5753
* 512 519
* 112 5755
+ 5756 5
+ 5757 1
+ 5756 8
= 5758 5759
all 5760
spec 23 5698 1007
spec 5761 5699 5762
spec 5754 112 5763
refl 5747
law 5765
subst 5750 5746 5701 5764 5766
+ 5720 1
+ 17 5751
= 5768 5769
+ 112 8
= 159 5771
all 5772
spec 23 5 1007
spec 5773 5708 5774
spec 5770 112 5775
subst 5745 5747 5702 5767 5776
refl 5740
law 5778
subst 5744 5739 5702 5777 5779
+ 5721 1
+ 5716 5768
= 5781 5782
* 17 519
+ 5784 5
+ 5785 1
+ 5784 8
= 5786 5787
all 5788
spec 23 1190 1007
spec 5789 5709 5790
spec 5783 112 5791
subst 5738 5740 5703 5780 5792
refl 5733
law 5794
subst 5737 5732 5703 5793 5795
+ 5722 1
+ 5715 5781
= 5797 5798
* 17 5755
+ 5800 5
+ 5801 1
+ 5800 8
= 5802 5803
all 5804
spec 23 5697 1007
spec 5805 5710 5806
spec 5799 112 5807
subst 5731 5733 5704 5796 5808
refl 5727
law 5810
subst 5730 5726 5704 5809 5811
+ 5723 1
+ 5 5797
= 5813 5814
spec 23 1 1007
spec 22 5711 5816
spec 5815 112 5817
subst 5725 5727 5705 5812 5818
= 5676 1185
= 5675 1
+ 5696 364
+ 51 5822
* 13 5823
+ 5 17
+ 5714 512
+ 51 5826
* 5825 5827
= 5828 1
+ 5697 1190
+ 1 5830
+ 5831 5709
+ 5715 5716
+ 5 5833
+ 5834 5720
= 5835 1
+ 5830 5709
+ 1 5837
+ 5833 5720
+ 5 5839
= 5840 8
+ 5833 1
+ 5715 5743
= 5842 5843
spec 5805 1190 5806
spec 5844 5709 5845
refl 5838
law 5847
subst 5841 5837 5711 5846 5848
+ 5834 1
+ 5 5842
= 5850 5851
spec 22 5830 5816
spec 5852 5709 5853
subst 5836 5838 5712 5849 5854
* 1 5823
* 5 5823
+ 5856 5857
* 5 5827
* 17 5827
+ 5859 5860
= 5861 1
+ 5831 5857
+ 5834 5860
= 5864 5850
= 5860 1
* 5 51
* 5 5822
+ 5867 5868
* 17 51
* 17 5826
+ 5870 5871
= 5872 1
+ 5 5868
+ 17 5871
= 5875 25
+ 5714 1
* 17 5877
+ 5717 70
= 5878 5879
* 112 8
+ 148 238
= 5881 5882
all 5883
spec 74 5 1007
spec 5884 5696 5885
spec 5880 364 5886
refl 5874
law 5888
subst 5876 5868 5708 5887 5889
+ 1 5871
= 5872 5891
spec 53 5 1007
refl 5869
law 5894
subst 5892 5867 5 5893 5895
subst 5873 5874 5709 5890 5896
* 17 216
+ 5870 70
= 5898 5899
spec 5884 51 5885
spec 5900 5822 5901
subst 5866 5869 5709 5897 5902
refl 5863
law 5904
subst 5865 5857 5709 5903 5905
+ 1 5860
= 5861 5907
= 5859 1
* 1 5822
+ 52 5910
* 5 5826
+ 5867 5912
= 5913 1
+ 1 5910
+ 5 5912
= 5916 8
* 5 5877
+ 5715 59
= 5918 5919
spec 74 1 1007
spec 73 5696 5921
spec 5920 364 5922
refl 5915
law 5924
subst 5917 5910 5830 5923 5925
+ 1 5912
= 5913 5927
spec 53 1 1007
refl 5911
law 5930
subst 5928 52 1 5929 5931
subst 5914 5915 5831 5926 5932
* 5 216
+ 5867 59
= 5934 5935
spec 73 51 5921
spec 5936 5822 5937
subst 5909 5911 5831 5933 5938
refl 5858
law 5940
subst 5908 5856 5831 5939 5941
subst 5862 5863 5832 5906 5942
* 5825 1
+ 59 70
= 5944 5945
spec 80 1 1007
spec 79 5 5947
spec 5946 5823 5948
subst 5829 5858 5832 5943 5949
subst 5829 5832 5712 5855 5950
* 13 3895
* 5825 3926
= 5953 5944
= 3926 1
+ 5822 51
+ 5826 51
= 5957 1
+ 51 364
+ 5696 5959
+ 5714 216
+ 51 5877
= 5961 5962
+ 5755 8
+ 5755 1
+ 5 5965
= 5964 5966
all 5967
spec 34 5696 1007
spec 5968 51 5969
spec 5963 364 5970
+ 364 51
+ 5696 5972
+ 512 51
+ 5714 5974
= 5975 5877
+ 1 512
= 1937 5977
spec 15 364 1007
spec 5978 51 5979
refl 5973
law 5981
subst 5976 5972 5959 5980 5982
+ 5826 1
+ 5714 1937
= 5984 5985
+ 5755 5
+ 5987 1
= 5988 5964
all 5989
spec 23 5696 1007
spec 5990 364 5991
spec 5986 51 5992
subst 5958 5973 5960 5983 5993
subst 5958 5960 5823 5971 5994
s 5822
= 1 5957
+ 5822 0
s 5998
+ 5826 0
s 6000
= 6001 193
add0 5822
law 6003
refl 5999
law 6005
subst 6002 5998 5822 6004 6006
addS 5822 0
law 6008
subst 5958 5999 5996 6007 6009
refl 5956
law 6011
subst 5997 5956 5996 6010 6012
= 3926 193
= 3925 1
+ 51 127
* 6016 364
* 5959 512
= 6018 1
+ 364 5696
spec 5978 5696 5979
+ 5365 5696
+ 717 5714
+ 1 5714
= 6023 6024
spec 56 364 1007
refl 6022
law 6027
subst 6025 5365 364 6026 6028
* 5959 1
+ 55 979
= 6030 6031
+ 51 5
* 6033 1
+ 55 59
= 6034 6035
all 6036
spec 80 51 1007
spec 6037 127 6038
spec 6032 364 6039
subst 6019 6022 6020 6029 6040
subst 6019 6020 5822 6021 6041
* 1 512
= 3925 6043
= 563 1
+ 127 51
= 1932 2066
spec 15 127 1007
spec 6047 51 6048
= 1 5972
= 5972 1
+ 127 0
s 6052
+ 364 0
s 6054
= 6055 193
add0 127
law 6057
refl 6053
law 6059
subst 6056 6052 127 6058 6060
addS 127 0
law 6062
subst 6051 6053 561 6061 6063
refl 6046
law 6065
subst 6050 6046 561 6064 6066
subst 6045 6046 6016 6049 6067
refl 3894
law 6069
subst 6044 561 6016 6068 6070
subst 6015 6017 5822 6042 6071
refl 3895
law 6073
subst 6014 3894 5822 6072 6074
subst 5955 5996 5956 6013 6075
subst 5955 5956 5823 5995 6076
refl 5952
law 6078
subst 5954 3895 5823 6077 6079
= 5675 3931
spec 5231 1 5232
refl 5671
law 6083
subst 6081 8 13 6082 6084
subst 5821 5952 5824 6080 6085
subst 5821 5824 5712 5951 6086
refl 5672
law 6088
subst 5820 5671 5712 6087 6089
subst 5707 5713 5705 5819 6090
subst 5706 5672 5705 6091 6089
+ 5702 5831
+ 5718 127
+ 5717 6094
+ 17 6095
+ 6096 5834
= 6097 1
+ 1190 5701
+ 5697 6099
+ 1 6100
+ 5 6101
+ 5716 6095
+ 5715 6103
+ 5 6104
+ 17 6105
= 6106 1
+ 5 6100
+ 1 6108
+ 17 6104
+ 5 6110
= 6111 8
= 6110 1
+ 5 6099
+ 5697 6114
+ 17 6103
+ 5715 6116
= 6117 5736
+ 17 5743
+ 5716 25
= 6119 6120
+ 5 113
= 5771 6122
all 6123
spec 34 5 1007
spec 6124 1190 6125
spec 6121 5701 6126
refl 6115
law 6128
subst 6118 6114 5703 6127 6129
+ 17 5736
+ 5715 25
= 6131 6132
spec 6124 5697 6125
spec 6133 6099 6134
subst 6113 6115 5704 6130 6135
refl 6109
law 6137
subst 6112 6108 5704 6136 6138
spec 6124 1 6125
spec 32 6100 6140
subst 6107 6109 5705 6139 6141
+ 5701 5831
+ 5 6143
+ 6095 5834
+ 17 6145
= 6146 25
= 6145 1
+ 1190 5700
+ 5697 6149
+ 1 6150
+ 5698 6151
+ 5716 6094
+ 5715 6153
+ 5 6154
+ 5717 6155
= 6156 1
+ 5698 6150
+ 1 6158
+ 5717 6154
+ 5 6160
= 6161 8
= 6160 1
+ 5698 6149
+ 5697 6164
+ 5717 6153
+ 5715 6166
= 6167 5736
+ 5717 5743
+ 5717 1
+ 5716 6170
= 6169 6171
+ 5756 1
+ 5 6173
= 5759 6174
all 6175
spec 34 5698 1007
spec 6176 1190 6177
spec 6172 5700 6178
refl 6165
law 6180
subst 6168 6164 6099 6179 6181
+ 5717 5736
+ 5715 6170
= 6183 6184
spec 6176 5697 6177
spec 6185 6149 6186
subst 6163 6165 6100 6182 6187
refl 6159
law 6189
subst 6162 6158 6100 6188 6190
+ 5717 8
+ 5 6170
= 6192 6193
spec 6176 1 6177
spec 6194 6150 6195
subst 6157 6159 6101 6191 6196
+ 5700 5831
+ 5698 6198
+ 6094 5834
+ 5717 6200
= 6201 6170
= 6200 1
+ 1190 112
+ 5697 6204
+ 1 6205
+ 5699 6206
+ 5716 127
+ 5715 6208
+ 5 6209
+ 5718 6210
= 6211 1
+ 5699 6205
+ 1 6213
+ 5718 6209
+ 5 6215
= 6216 8
= 6215 1
+ 5699 6204
+ 5697 6219
+ 5718 6208
+ 5715 6221
= 6222 5736
+ 5718 5743
+ 5716 5752
= 6224 6225
* 112 519
+ 6227 8
+ 6227 1
+ 5 6229
= 6228 6230
all 6231
spec 34 5699 1007
spec 6232 1190 6233
spec 6226 112 6234
refl 6220
law 6236
subst 6223 6219 6149 6235 6237
+ 5718 5736
+ 5715 5752
= 6239 6240
spec 6232 5697 6233
spec 6241 6204 6242
subst 6218 6220 6150 6238 6243
refl 6214
law 6245
subst 6217 6213 6150 6244 6246
+ 5718 8
+ 5 5752
= 6248 6249
spec 6232 1 6233
spec 6250 6205 6251
subst 6212 6214 6151 6247 6252
+ 112 5831
+ 5699 6254
+ 127 5834
+ 5718 6256
= 6257 5752
= 6256 1
+ 112 5830
+ 1 6260
+ 127 5833
+ 5 6262
= 6263 8
= 6262 1
+ 112 1190
+ 5697 6266
+ 127 5716
+ 5715 6268
= 6269 5736
spec 1186 1190 1187
refl 6267
law 6272
subst 6270 6266 6204 6271 6273
+ 127 5736
+ 5715 128
= 6275 6276
+ 364 8
+ 5 1932
= 6278 6279
all 6280
spec 34 112 1007
spec 6281 5697 6282
spec 6277 1190 6283
subst 6265 6267 6205 6274 6284
refl 6261
law 6286
subst 6264 6260 6205 6285 6287
+ 127 8
+ 5 128
= 6289 6290
spec 6281 1 6282
spec 6291 5830 6292
subst 6259 6261 6206 6288 6293
refl 6255
law 6295
subst 6258 6254 6206 6294 6296
+ 6094 1
+ 5718 128
= 6298 6299
+ 6227 5
+ 6301 1
= 6302 6228
all 6303
spec 23 5699 1007
spec 6304 112 6305
spec 6300 5831 6306
subst 6203 6255 6207 6297 6307
subst 6203 6207 6151 6253 6308
refl 6199
law 6310
subst 6202 6198 6151 6309 6311
+ 6095 1
+ 5717 6298
= 6313 6314
spec 5761 5700 5762
spec 6315 5831 6316
subst 6148 6199 6152 6312 6317
subst 6148 6152 6101 6197 6318
refl 6144
law 6320
subst 6147 6143 6101 6319 6321
+ 6096 1
+ 17 6313
= 6323 6324
spec 5773 5701 5774
spec 6325 5831 6326
subst 6098 6144 6102 6322 6327
subst 6098 6102 5705 6142 6328
+ 5702 4507
+ 6096 5688
= 6331 6323
= 5688 1
* 5823 1
* 5827 5
= 6335 1
* 5822 1
+ 55 6337
* 5826 5
+ 2939 6339
= 6340 1
+ 1 6337
+ 5 6339
= 6343 8
= 6339 1
* 5696 1
+ 6346 979
* 5714 5
+ 6348 1054
= 6349 1
+ 5697 979
+ 5715 1054
= 6352 5736
= 1225 6043
spec 66 364 1007
spec 6354 1 6355
refl 6351
law 6357
subst 6353 979 1190 6356 6358
+ 1 1054
= 6349 6360
= 6348 1
* 127 1190
* 364 5716
= 6364 1
* 1 127
* 6366 364
* 5699 1
* 5 979
= 6368 6369
spec 86 1 1007
spec 85 127 6371
spec 6370 364 6372
* 1421 364
* 1450 512
= 6375 6043
spec 1191 1 1192
refl 6374
law 6378
subst 6376 1421 6366 6377 6379
= 1 6375
* 1450 1
* 364 59
= 6382 6383
* 1054 1
* 512 59
= 6385 6386
all 6387
spec 86 127 1007
spec 6388 1 6389
spec 6384 364 6390
subst 6381 6374 6363 6391 6379
subst 6365 6374 6367 6380 6392
subst 6365 6367 5697 6373 6393
* 127 979
* 364 1054
= 6396 979
refl 6395
law 6398
subst 6397 979 1190 6356 6399
* 5714 1
* 364 1225
= 6401 6402
spec 6388 364 6389
spec 6403 1 6404
subst 6362 6395 6363 6400 6405
subst 6362 6363 5697 6394 6406
refl 6347
law 6408
subst 6361 6346 5697 6407 6409
subst 6350 6351 5830 6359 6410
* 5826 1
+ 6401 1225
= 6412 6413
* 5987 1
* 5755 1
+ 6416 59
= 6415 6417
all 6418
spec 80 5696 1007
spec 6419 364 6420
spec 6414 1 6421
subst 6345 6347 5830 6411 6422
refl 6342
law 6424
subst 6344 6337 5830 6423 6425
+ 1 6339
= 6340 6427
spec 56 1 1007
refl 6338
law 6430
subst 6428 55 1 6429 6431
subst 6341 6342 5831 6426 6432
* 5827 1
+ 55 6412
= 6434 6435
spec 6037 5822 6038
spec 6436 1 6437
subst 6336 6338 5831 6433 6438
= 5688 64
subst 6440 3895 5823 6077 5691
subst 6333 6334 5831 6439 6441
refl 6330
law 6443
subst 6332 4507 5831 6442 6444
+ 1 5688
= 5694 6446
= 5685 1
= 5685 1185
= 5684 1
= 5684 70
refl 5678
law 6452
subst 6451 3895 5823 6077 6453
subst 6450 5857 5709 5903 6454
refl 5679
law 6456
subst 6449 5678 5709 6455 6457
subst 6448 5739 5702 5777 6458
+ 5679 4507
refl 6460
law 6461
subst 6447 5679 5702 6459 6462
subst 5695 6330 6093 6445 6463
subst 5695 6093 5705 6329 6464
subst 5695 5705 5672 6092 6465
subst 5687 4507 17 5693 6466
subst 5677 5679 512 5683 6467
mp 5673 5674 6468
intro 6469
mp 5670 1007 6470
intro 6471
gen 6472
mp 5664 1007 6473
intro 6474
dne 6475
mp 5661 1007 6476
intro 6477
gen 6478
mp 465 5656 6479
intro 6480
dne 6481
mp 479 5650 6482
intro 6483
intro 6484
intro 6485
gen 6486
gen 6487
gen 6488
gen 6489
gen 6490
mp 489 5643 6491
intro 6492
* 666 829
+ 112 6494
= 6495 1
* 5 112
* 1 6497
* 17 112
* 1 6499
* 112 112
* 17 6501
* 1 6502
+ 17 6499
+ 5 6504
+ 6503 6505
+ 6500 6506
+ 6498 6507
+ 64 6508
* 5 829
+ 6510 112
* 6511 561
+ 6512 17
= 1 6513
= 6513 1
+ 6503 6504
+ 6500 6516
+ 6498 6517
+ 64 6518
+ 6519 5
* 5 17
* 5 1180
* 112 127
* 5 6523
* 127 127
* 112 6525
* 5 6526
+ 112 6523
+ 6527 6528
+ 6524 6529
+ 6522 6530
+ 6521 6531
+ 6532 17
= 6533 1
+ 6518 5
+ 64 6535
+ 6531 17
+ 6521 6537
+ 6521 1
= 6538 6539
= 6537 1
+ 6517 5
+ 6498 6542
+ 6530 17
+ 6522 6544
+ 6522 1
= 6545 6546
= 6544 1
+ 6516 5
+ 6500 6549
+ 6529 17
+ 6524 6551
+ 6524 1
= 6552 6553
= 6551 1
+ 6504 5
+ 6503 6556
+ 6528 17
+ 6527 6558
+ 6527 1
= 6559 6560
= 6558 1
+ 5 6499
+ 17 6563
+ 112 25
+ 17 113
= 6565 6566
all 6291
spec 34 17 1007
spec 6568 5 6569
spec 6567 6499 6570
+ 6499 5
+ 17 6572
+ 6523 17
+ 112 6574
= 6575 113
+ 6523 1
+ 1 6523
= 6577 6578
spec 15 6499 1007
spec 6579 5 6580
refl 6573
law 6582
subst 6576 6572 6563 6581 6583
+ 6528 1
+ 112 6577
= 6585 6586
+ 3401 1
= 6588 6289
all 6589
spec 23 17 1007
spec 6590 6499 6591
spec 6587 5 6592
subst 6562 6573 6564 6584 6593
subst 6562 6564 6505 6571 6594
refl 6557
law 6596
subst 6561 6556 6505 6595 6597
+ 6529 1
+ 6527 6585
= 6599 6600
* 364 364
* 127 6602
* 17 6603
+ 6604 5
+ 6605 1
+ 6604 8
= 6606 6607
all 6608
spec 23 6503 1007
spec 6609 6504 6610
spec 6601 5 6611
subst 6555 6557 6506 6598 6612
refl 6550
law 6614
subst 6554 6549 6506 6613 6615
+ 6530 1
+ 6524 6599
= 6617 6618
* 17 5696
+ 6620 5
+ 6621 1
+ 6620 8
= 6622 6623
all 6624
spec 23 6500 1007
spec 6625 6516 6626
spec 6619 5 6627
subst 6548 6550 6507 6616 6628
refl 6543
law 6630
subst 6547 6542 6507 6629 6631
+ 6531 1
+ 6522 6617
= 6633 6634
* 112 364
* 17 6636
+ 6637 5
+ 6638 1
+ 6637 8
= 6639 6640
all 6641
spec 23 6498 1007
spec 6642 6517 6643
spec 6635 5 6644
subst 6541 6543 6508 6632 6645
refl 6536
law 6647
subst 6540 6535 6508 6646 6648
+ 6532 1
+ 6521 6633
= 6650 6651
+ 6572 1
+ 6499 8
= 6653 6654
all 6655
spec 23 64 1007
spec 6656 6518 6657
spec 6652 5 6658
subst 6534 6536 6509 6649 6659
= 6513 42
= 6512 1
+ 6500 17
+ 64 6663
+ 51 112
* 6664 6665
+ 6524 112
+ 6521 6667
* 6668 6016
= 6669 1
+ 64 6498
+ 6671 6517
+ 6521 6522
+ 6673 1
+ 6521 6546
= 6674 6675
spec 6656 6498 6657
spec 6676 6517 6677
* 64 6665
* 6663 6665
+ 6679 6680
* 6521 6016
* 6667 6016
+ 6682 6683
= 6684 1
+ 6671 6680
+ 6673 6683
= 6687 6674
= 6683 1
+ 6500 6503
+ 6690 6504
+ 6524 6527
+ 6692 1
+ 6524 6560
= 6693 6694
spec 6625 6503 6626
spec 6695 6504 6696
* 6500 6665
* 17 6665
+ 6698 6699
* 6524 6016
* 112 6016
+ 6701 6702
= 6703 1
+ 6690 6699
+ 6692 6702
= 6706 6693
= 6702 1
+ 5870 6499
* 112 51
+ 6710 6523
= 6711 6578
spec 53 17 1007
refl 6709
law 6714
subst 6712 5870 17 6713 6715
* 112 216
+ 6710 238
= 6717 6718
* 127 8
+ 838 1421
= 6720 6721
all 6722
spec 74 17 1007
spec 6723 51 6724
spec 6719 112 6725
subst 6708 6709 6504 6716 6726
refl 6705
law 6728
subst 6707 6699 6504 6727 6729
+ 1 6702
= 6703 6731
= 6701 1
* 6500 51
* 6500 112
+ 6734 6735
* 6524 51
* 6524 127
+ 6737 6738
= 6739 1
+ 6500 6735
+ 6524 6738
= 6742 6553
= 6738 1
* 6499 112
* 1 6745
* 6523 127
* 5 6747
= 6748 59
* 6523 1
* 112 1421
= 6750 6751
* 838 1
* 127 59
= 6753 6754
all 6755
spec 86 17 1007
spec 6756 112 6757
spec 6752 112 6758
refl 6746
law 6760
subst 6749 6745 6502 6759 6761
* 6524 1
* 5 6750
= 6763 6764
spec 85 6499 6371
spec 6765 112 6766
subst 6744 6746 6503 6762 6767
refl 6741
law 6769
subst 6743 6735 6503 6768 6770
+ 1 6738
= 6739 6772
spec 53 6500 1007
refl 6736
law 6775
subst 6773 6734 6500 6774 6776
subst 6740 6741 6690 6771 6777
* 6524 216
+ 6737 6763
= 6779 6780
* 6620 8
* 6620 5
* 6620 1
+ 6783 6784
= 6782 6785
all 6786
spec 74 6500 1007
spec 6787 51 6788
spec 6781 112 6789
subst 6733 6736 6690 6778 6790
refl 6700
law 6792
subst 6732 6698 6690 6791 6793
subst 6704 6705 6691 6730 6794
* 6667 1
+ 6763 238
= 6796 6797
* 6621 1
+ 6784 59
= 6799 6800
all 6801
spec 80 6500 1007
spec 6802 17 6803
spec 6798 6665 6804
subst 6689 6700 6691 6795 6805
subst 6689 6691 6517 6697 6806
refl 6686
law 6808
subst 6688 6680 6517 6807 6809
+ 1 6683
= 6684 6811
= 6682 1
* 64 51
* 64 112
+ 6814 6815
* 6521 51
* 6521 127
+ 6817 6818
= 6819 1
+ 64 6815
+ 6521 6818
= 6822 6539
* 6521 1
* 5 70
= 6824 6825
spec 85 5 6371
spec 6826 112 6827
refl 6821
law 6829
subst 6823 6815 6498 6828 6830
+ 1 6818
= 6819 6832
spec 53 64 1007
refl 6816
law 6835
subst 6833 6814 64 6834 6836
subst 6820 6821 6671 6831 6837
* 6521 216
+ 6817 6824
= 6839 6840
* 6499 8
* 6499 5
* 6499 1
+ 6843 6844
= 6842 6845
all 6846
spec 74 64 1007
spec 6847 51 6848
spec 6841 112 6849
subst 6813 6816 6671 6838 6850
refl 6681
law 6852
subst 6812 6679 6671 6851 6853
subst 6685 6686 6672 6810 6854
* 6668 1
+ 6824 6796
= 6856 6857
* 6572 1
+ 6844 59
= 6859 6860
all 6861
spec 80 64 1007
spec 6862 6663 6863
spec 6858 6665 6864
subst 6670 6681 6672 6855 6865
subst 6670 6672 6519 6678 6866
* 6664 283
* 6668 561
= 6869 6856
= 561 1
+ 112 51
spec 1186 51 1187
= 1 6046
= 6046 1
+ 112 0
s 6876
= 6053 193
add0 112
law 6879
refl 6877
law 6881
subst 6878 6876 112 6880 6882
addS 112 0
law 6884
subst 6875 6877 283 6883 6885
refl 6872
law 6887
subst 6874 6872 283 6886 6888
subst 6871 6872 6665 6873 6889
refl 6868
law 6891
subst 6870 283 6665 6890 6892
* 1 561
= 6512 6894
= 6511 1
+ 64 6500
+ 6897 17
+ 6521 6524
+ 6899 1
+ 6521 6553
= 6900 6901
spec 6656 6500 6657
spec 6902 17 6903
= 6511 3602
= 6510 1
* 1 6563
* 5 25
+ 6521 59
= 6908 6909
spec 73 5 5921
spec 6910 6499 6911
= 6510 59
= 829 1
= 829 42
= 1421 6366
spec 66 112 1007
spec 6916 17 6917
refl 445
law 6919
subst 6915 348 6499 6918 6920
subst 6914 6572 6563 6581 6921
refl 448
law 6923
subst 6913 445 6563 6922 6924
subst 6906 6907 6897 6912 6925
refl 449
law 6927
subst 6905 448 6897 6926 6928
subst 6896 6898 6664 6904 6929
refl 450
law 6931
subst 6895 449 6664 6930 6932
subst 6662 6868 6666 6893 6933
subst 6662 6666 6519 6867 6934
refl 451
law 6936
subst 6661 450 6519 6935 6937
subst 6515 6520 6509 6660 6938
subst 6514 451 6509 6939 6937
+ 6503 6563
+ 6500 6941
+ 6498 6942
+ 64 6943
+ 17 6944
+ 17 6523
+ 6527 6946
+ 6524 6947
+ 6522 6948
+ 6521 6949
+ 112 6950
= 6951 1
+ 17 6943
+ 64 6953
+ 112 6949
+ 6521 6955
= 6956 6539
= 6955 1
+ 17 6942
+ 6498 6959
+ 112 6948
+ 6522 6961
= 6962 6546
= 6961 1
+ 17 6941
+ 6500 6965
+ 112 6947
+ 6524 6967
= 6968 6553
= 6967 1
+ 6503 6564
+ 112 6946
+ 6527 6972
= 6973 6560
refl 6971
law 6975
subst 6974 6564 6505 6571 6976
+ 112 6560
+ 6527 113
= 6978 6979
spec 6568 6503 6569
spec 6980 6563 6981
subst 6970 6971 6506 6977 6982
refl 6966
law 6984
subst 6969 6965 6506 6983 6985
+ 112 6553
+ 6524 113
= 6987 6988
spec 6568 6500 6569
spec 6989 6941 6990
subst 6964 6966 6507 6986 6991
refl 6960
law 6993
subst 6963 6959 6507 6992 6994
+ 112 6546
+ 6522 113
= 6996 6997
spec 6568 6498 6569
spec 6998 6942 6999
subst 6958 6960 6508 6995 7000
refl 6954
law 7002
subst 6957 6953 6508 7001 7003
+ 112 6539
+ 6521 113
= 7005 7006
spec 6568 64 6569
spec 7007 6943 7008
subst 6952 6954 6509 7004 7009
= 6495 113
= 6494 1
+ 1 2111
+ 51 7013
* 7014 6563
* 5 127
+ 5 7016
+ 51 7017
* 7018 6946
= 7019 1
+ 6498 6690
+ 64 7021
+ 6563 7022
+ 6522 6692
+ 6521 7024
+ 6946 7025
= 7026 1
+ 6503 6499
+ 6500 7028
+ 6498 7029
+ 64 7030
+ 5 7031
+ 6527 6523
+ 6524 7033
+ 6522 7034
+ 6521 7035
+ 17 7036
= 7037 1
+ 5 7030
+ 64 7039
+ 17 7035
+ 6521 7041
= 7042 6539
= 7041 1
+ 5 7029
+ 6498 7045
+ 17 7034
+ 6522 7047
= 7048 6546
= 7047 1
+ 5 7028
+ 6500 7051
+ 17 7033
+ 6524 7053
= 7054 6553
+ 17 6560
+ 6527 25
= 7056 7057
spec 6124 6503 6125
spec 7058 6499 7059
refl 7052
law 7061
subst 7055 7051 6941 7060 7062
+ 17 6553
+ 6524 25
= 7064 7065
spec 6124 6500 6125
spec 7066 7028 7067
subst 7050 7052 6942 7063 7068
refl 7046
law 7070
subst 7049 7045 6942 7069 7071
+ 17 6546
+ 6522 25
= 7073 7074
spec 6124 6498 6125
spec 7075 7029 7076
subst 7044 7046 6943 7072 7077
refl 7040
law 7079
subst 7043 7039 6943 7078 7080
+ 17 6539
+ 6521 25
= 7082 7083
spec 6124 64 6125
spec 7084 7030 7085
subst 7038 7040 6944 7081 7086
+ 6499 7022
+ 5 7088
+ 6523 7025
+ 17 7090
= 7091 25
= 7090 1
+ 6499 7021
+ 64 7094
+ 6523 7024
+ 6521 7096
= 7097 6539
= 7096 1
+ 6499 6690
+ 6498 7100
+ 6523 6692
+ 6522 7102
= 7103 6546
= 7102 1
+ 6499 6503
+ 6500 7106
+ 6523 6527
+ 6524 7108
= 7109 6553
spec 6579 6503 6580
refl 7107
law 7112
subst 7110 7106 7028 7111 7113
+ 6523 6553
+ 6524 6577
= 7115 7116
+ 5696 8
+ 5696 1
+ 5 7119
= 7118 7120
all 7121
spec 34 6499 1007
spec 7122 6500 7123
spec 7117 6503 7124
subst 7105 7107 7029 7114 7125
refl 7101
law 7127
subst 7104 7100 7029 7126 7128
+ 6523 6546
+ 6522 6577
= 7130 7131
spec 7122 6498 7123
spec 7132 6690 7133
subst 7099 7101 7030 7129 7134
refl 7095
law 7136
subst 7098 7094 7030 7135 7137
+ 6523 6539
+ 6521 6577
= 7139 7140
spec 7122 64 7123
spec 7141 7021 7142
subst 7093 7095 7031 7138 7143
refl 7089
law 7145
subst 7092 7088 7031 7144 7146
+ 6946 1
+ 17 6577
= 7148 7149
spec 5773 6499 5774
spec 7150 7022 7151
subst 7027 7089 7032 7147 7152
subst 7027 7032 6944 7087 7153
* 51 6563
* 7013 6563
+ 7155 7156
* 51 6946
* 7017 6946
+ 7158 7159
= 7160 1
+ 6563 7156
+ 6946 7159
= 7163 7148
= 7159 1
+ 6498 6503
+ 6897 7166
+ 6522 6527
+ 6899 7168
= 7169 1
+ 6500 7166
+ 64 7171
+ 6524 7168
+ 6521 7173
= 7174 6539
+ 6524 6546
+ 6522 6553
= 7176 7177
+ 6620 1
+ 5 7179
= 6623 7180
all 7181
spec 34 6500 1007
spec 7182 6498 7183
spec 7178 6503 7184
refl 7172
law 7186
subst 7175 7171 7021 7185 7187
spec 6902 7166 6903
subst 7170 7172 7022 7188 7189
* 2111 6563
+ 6907 7191
* 5 6946
* 7016 6946
+ 7193 7194
= 7195 1
+ 6897 7191
+ 6899 7194
= 7198 6900
= 7194 1
* 2111 5
* 2111 6499
+ 7201 7202
* 7016 17
* 7016 6523
+ 7204 7205
= 7206 1
+ 6498 7202
+ 6522 7205
= 7209 6546
= 7205 1
* 112 6499
* 1 7212
* 127 6523
* 5 7214
= 7215 59
= 7214 1
* 348 112
* 828 127
= 7219 6366
refl 7218
law 7221
subst 7220 348 6499 6918 7222
= 1 7219
* 828 1
* 127 238
= 7225 7226
all 6384
spec 86 112 1007
spec 7228 17 7229
spec 7227 112 7230
subst 7224 7218 7212 7231 7222
subst 7217 7218 6745 7223 7232
subst 7217 6745 6502 6759 7233
refl 7213
law 7235
subst 7216 7212 6502 7234 7236
* 7016 1
* 5 1421
= 7238 7239
spec 85 112 6371
spec 7240 6499 7241
subst 7211 7213 6503 7237 7242
refl 7208
law 7244
subst 7210 7202 6503 7243 7245
+ 1 7205
= 7206 7247
= 7204 1
* 1 148
* 5 146
= 7251 59
spec 6916 5 6917
refl 7250
law 7254
subst 7252 148 6497 7253 7255
spec 7240 5 7241
subst 7249 7250 6498 7256 7257
refl 7203
law 7259
subst 7248 7201 6498 7258 7260
subst 7207 7208 7166 7246 7261
* 7016 25
+ 7204 7238
= 7263 7264
* 17 364
* 7266 8
* 7266 5
* 7266 1
+ 7268 7269
= 7267 7270
all 7271
spec 74 2111 1007
spec 7272 5 7273
spec 7265 6499 7274
subst 7200 7203 7166 7262 7275
refl 7197
law 7277
subst 7199 7191 7166 7276 7278
+ 1 7194
= 7195 7280
refl 7192
law 7282
subst 7281 6907 6897 6912 7283
subst 7196 7197 7167 7279 7284
* 7017 1
+ 59 7238
= 7286 7287
spec 79 2111 5947
spec 7288 6563 7289
subst 7165 7192 7167 7285 7290
subst 7165 7167 7022 7190 7291
refl 7162
law 7293
subst 7164 7156 7022 7292 7294
+ 1 7159
= 7160 7296
= 7158 1
* 51 6499
+ 2939 7299
* 51 6523
+ 2910 7301
= 7302 1
+ 5 7299
+ 17 7301
= 7305 25
spec 56 6499 1007
refl 7304
law 7308
subst 7306 7299 6499 7307 7309
+ 1 7301
= 7302 7311
refl 7300
law 7313
subst 7312 2939 5 2948 7314
subst 7303 7304 6563 7310 7315
* 51 25
+ 2910 55
= 7317 7318
* 51 8
+ 2939 55
= 7320 7321
all 7322
spec 74 51 1007
spec 7323 5 7324
spec 7319 6499 7325
subst 7298 7300 6563 7316 7326
refl 7157
law 7328
subst 7297 7155 6563 7327 7329
subst 7161 7162 7023 7295 7330
* 7018 1
+ 55 7286
= 7332 7333
spec 6037 7013 6038
spec 7334 6563 7335
subst 7020 7157 7023 7331 7336
subst 7020 7023 6944 7154 7337
* 7014 445
* 7018 829
= 7340 7332
refl 7339
law 7342
subst 7341 445 6563 6922 7343
* 1 829
= 6494 7345
= 666 1
+ 7013 51
+ 7017 51
= 7349 1
+ 51 2111
+ 1 7351
+ 5 216
+ 51 8
= 7353 7354
spec 34 1 1007
spec 33 51 7356
spec 7355 2111 7357
+ 2111 51
+ 1 7359
+ 7016 51
+ 5 7361
= 7362 8
+ 7016 1
+ 1 7016
= 7364 7365
spec 15 2111 1007
spec 7366 51 7367
refl 7360
law 7369
subst 7363 7359 7351 7368 7370
+ 7017 1
+ 5 7364
= 7372 7373
spec 22 2111 5816
spec 7374 51 7375
subst 7350 7360 7352 7371 7376
subst 7350 7352 7014 7358 7377
s 7013
= 1 7349
+ 7013 0
s 7381
+ 7017 0
s 7383
= 7384 193
add0 7013
law 7386
refl 7382
law 7388
subst 7385 7381 7013 7387 7389
addS 7013 0
law 7391
subst 7350 7382 7379 7390 7392
refl 7348
law 7394
subst 7380 7348 7379 7393 7395
= 666 193
= 568 1
* 6665 1
* 6016 5
= 7400 1
+ 55 238
+ 2939 838
= 7403 1
+ 1 238
+ 5 838
= 7406 8
spec 6916 1 6917
refl 7405
law 7409
subst 7407 238 2111 7408 7410
+ 1 838
= 7403 7412
refl 7402
law 7414
subst 7413 55 1 6429 7415
subst 7404 7405 7013 7411 7416
* 6016 1
+ 55 1421
= 7418 7419
spec 6037 112 6038
spec 7420 1 7421
subst 7401 7402 7013 7417 7422
= 568 64
refl 288
law 7425
subst 7424 283 6665 6890 7426
subst 7398 7399 7013 7423 7427
refl 444
law 7429
subst 7397 288 7013 7428 7430
subst 7347 7379 7348 7396 7431
subst 7347 7348 7014 7378 7432
refl 446
law 7434
subst 7346 444 7014 7433 7435
subst 7012 7339 7015 7344 7436
subst 7012 7015 6944 7338 7437
refl 447
law 7439
subst 7011 446 6944 7438 7440
subst 6496 6945 6509 7010 7441
subst 6496 6509 451 6940 7442
gen 7443
gen 7444
gen 7445
gen 7446
mp 456 6493 7447
intro 7448
imp 423 5257
all 7450
imp 7451 89
all 7452
imp 7453 89
imp 204 7454
all 7455
spec 7455 1 1007
spec 92 1 1007
mp 92 7457 7458
intro 7459
imp 287 5257
all 7461
imp 7462 89
all 7463
imp 7464 89
imp 379 7465
imp 7455 7466
all 7467
= 7 0
imp 7469 89
all 7470
imp 7471 89
imp 7472 434
all 7473
imp 7474 89
all 7475
imp 7476 89
imp 97 7477
ind 7455
s 1954
* 7480 1
* 303 0
s 7482
= 7481 7483
imp 7484 89
all 7485
imp 7486 89
imp 7472 7487
all 7488
spec 7475 0 1007
spec 181 1 1007
imp 97 186
imp 2262 7492
= 665 17
imp 7494 89
all 7495
imp 7496 89
imp 108 2110
imp 7497 7498
all 7499
spec 125 193 1007
spec 7500 0 7501
spec 7493 1 7502
mp 7472 7503 1007
mp 97 7504 1369
mp 180 7491 7505
intro 7506
dne 7507
intro 7508
gen 7509
mp 7489 7490 7510
intro 7511
intro 7512
mp 7478 7479 7513
spec 4466 5 4467
mp 102 7515 4469
mp 379 7516 1007
mp 204 1007 7517
= 7 561
imp 7519 89
all 7520
imp 7521 89
* 3926 17
s 7523
= 5267 7524
imp 7525 89
all 7526
imp 7527 89
imp 7522 7528
all 7529
imp 7530 89
all 7531
imp 7532 89
* 384 5
= 7534 5444
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
* 514 5
= 7541 5455
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 863 7548
imp 5401 7549
imp 3924 7550
imp 957 7551
imp 1945 3970
imp 229 7553
all 7554
* 685 5
s 5487
= 7556 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 379 7564
imp 4052 7565
imp 7555 7566
imp 1033 7567
all 7568
= 59 690
imp 7570 89
all 7571
imp 7572 89
imp 363 7573
imp 229 7574
all 7575
* 2164 5
* 4129 1
s 7578
= 7577 7579
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 379 7586
imp 375 7587
imp 7576 7588
imp 1074 7589
all 7590
all 7591
spec 400 112 1007
spec 7592 17 7593
spec 7569 17 7594
spec 7552 5 7595
mp 359 7596 1007
mp 371 7597 1007
mp 2209 7598 2211
mp 910 7599 1007
= 7 563
imp 7601 89
all 7602
imp 7603 89
* 5583 17
s 7605
= 5611 7606
imp 7607 89
all 7608
imp 7609 89
imp 7604 7610
all 7611
imp 7612 89
all 7613
imp 7614 89
= 7 1462
imp 7616 89
all 7617
imp 7618 89
* 4213 1
* 4247 17
s 7621
= 7620 7622
imp 7623 89
all 7624
imp 7625 89
imp 7619 7626
all 7627
imp 7628 89
all 7629
imp 7630 89
* 127 7606
+ 7632 17
* 5583 7633
s 7634
= 5611 7635
imp 7636 89
all 7637
imp 7638 89
imp 7604 7639
all 7640
* 17 5444
+ 7642 1
spec 7629 7643 1007
* 2164 1
= 7645 5
imp 7646 89
all 7647
imp 7648 89
s 5688
* 5316 7650
* 112 7650
+ 7652 5
* 3926 7653
s 7654
= 1 7635
* 5583 1
s 7657
* 127 7658
+ 7659 1
* 5583 7660
s 7661
* 5585 7658
= 7662 7663
* 4247 1
s 7665
* 5 7666
+ 7667 1
* 4247 7668
s 7669
* 4247 5
s 7671
* 7672 7666
= 7670 7673
all 7674
spec 411 3926 1007
spec 7675 112 7676
spec 7664 5 7677
refl 7655
law 7679
subst 7656 7655 7651 7678 7680
= 1 127
imp 7682 89
* 5585 7606
= 5611 7684
imp 7685 89
all 7686
imp 7687 89
* 4247 364
s 7689
= 7645 7690
imp 7691 89
all 7692
imp 7693 89
* 7690 5
= 7645 7695
imp 7696 89
all 7697
imp 7698 89
imp 7694 7699
= 5535 17
imp 7701 89
all 7702
imp 7703 89
= 5535 69
imp 7705 89
all 7706
imp 7707 89
imp 7704 7708
all 7709
* 193 512
s 7711
spec 249 7712 1007
spec 7710 5316 7713
spec 7700 7650 7714
= 7620 7690
imp 7716 89
all 7717
imp 7718 89
imp 961 7719
spec 7720 1 1007
spec 209 127 5207
spec 252 1 1007
spec 251 127 7723
mp 7604 7724 1007
mp 3319 7722 7725
mp 7683 7726 1007
mp 837 7721 7727
mp 5615 7715 7728
mp 7688 1007 7729
intro 7730
* 4247 112
s 7732
* 7690 7733
= 7620 7734
imp 7735 89
all 7736
imp 7737 89
subst 1667 1 127 1007 1676
* 1462 690
s 7740
* 7741 1
= 7742 5
imp 7743 89
all 7744
imp 7745 89
* 7650 5316
= 1 7684
* 5585 1
* 1 5585
= 7749 7750
spec 66 5316 1007
spec 7751 7650 7752
refl 7651
law 7754
subst 7748 7651 7747 7753 7755
* 563 519
s 7757
* 7758 1
= 7759 7606
imp 7760 89
all 7761
imp 7762 89
= 7742 7733
imp 7764 89
all 7765
imp 7766 89
* 7733 5
= 7742 7768
imp 7769 89
all 7770
imp 7771 89
imp 7767 7772
* 2041 751
s 7774
* 7775 1
= 7776 17
imp 7777 89
all 7778
imp 7779 89
= 7776 69
imp 7781 89
all 7782
imp 7783 89
imp 7780 7784
all 7785
* 561 512
s 7787
spec 249 7788 1007
spec 7786 7650 7789
spec 7773 5316 7790
* 7788 17
= 7792 7650
spec 7761 17 1007
mp 7793 7794 1007
intro 7795
mp 7763 7791 7796
subst 7746 7747 7651 7756 7797
subst 7738 127 1 7739 7798
mp 7688 1007 7799
intro 7800
mp 7683 7731 7801
intro 7802
dne 7803
subst 7649 7651 7655 7681 7804
intro 7805
gen 7806
mp 7641 7644 7807
intro 7808
mp 7631 1007 7809
intro 7810
gen 7811
mp 7537 1007 7812
intro 7813
dne 7814
mp 7615 1007 7815
intro 7816
gen 7817
mp 7540 7600 7818
intro 7819
dne 7820
mp 7533 1007 7821
intro 7822
gen 7823
mp 7453 7518 7824
intro 7825
dne 7826
intro 7827
intro 7828
gen 7829
mp 7468 7514 7830
mp 7456 7460 7831
intro 7832
intro 7833
gen 7834
gen 7835
mp 443 7449 7836
intro 7837
s 148
* 17 7839
+ 7840 5
* 112 7841
s 7842
= 7843 1
* 17 17
* 5 7845
* 1 7846
* 1 17
+ 7848 6521
+ 7847 7849
+ 51 7850
s 348
* 7852 7839
= 1 7853
= 7853 1
+ 51 6521
+ 51 7848
* 7856 7857
+ 51 6499
+ 51 6497
* 7859 7860
= 7861 1
+ 7847 6521
+ 7857 7863
* 5 6502
+ 7865 6499
+ 7860 7866
= 7867 1
+ 7848 7863
+ 51 7869
+ 6497 7866
+ 51 7871
= 7872 216
+ 7865 1
+ 6497 7874
+ 6497 1
+ 7865 7876
= 7875 7877
+ 1180 8
+ 1180 1
+ 5 7880
= 7879 7881
all 7882
spec 34 7848 1007
spec 7883 7847 7884
spec 7878 6521 7885
refl 7870
law 7887
subst 7873 7869 7850 7886 7888
+ 7860 1
+ 51 7876
= 7890 7891
+ 6033 1
= 7893 7354
all 7894
spec 23 51 1007
spec 7895 7848 7896
spec 7892 7863 7897
subst 7868 7870 7851 7889 7898
* 51 7857
* 6521 7857
+ 7900 7901
* 51 7860
* 6499 7860
+ 7903 7904
= 7905 1
+ 7857 7901
+ 7860 7904
= 7908 7890
= 7904 1
+ 6521 7847
+ 6499 1
+ 1 6499
= 7912 7913
spec 15 6521 1007
spec 7914 7847 7915
* 6521 7848
+ 6817 7917
* 6499 51
* 6499 6497
+ 7919 7920
= 7921 1
+ 6521 7917
+ 6499 7920
= 7924 7912
= 7920 1
* 1 7845
* 5 7927
* 5 6501
* 17 7929
= 7930 1
* 64 7845
spec 6826 7845 6827
* 59 7845
* 69 6501
* 1 6501
= 7935 7936
= 70 7848
spec 66 5 1007
spec 7938 1 7939
refl 7934
law 7941
subst 7937 59 64 7940 7942
= 1 7935
* 148 1
* 112 59
= 7945 7946
all 7947
spec 86 5 1007
spec 7948 1 7949
spec 84 7845 7950
subst 7944 7934 7928 7951 7942
subst 7931 7934 7932 7943 7952
subst 7931 7932 7847 7933 7953
* 17 7848
* 5 7955
* 112 6497
* 17 7957
= 7958 70
= 7957 1
* 7848 17
* 6497 1
* 5 238
= 7962 7963
spec 85 17 6371
spec 7964 17 7965
* 70 17
* 148 112
= 7968 2111
= 238 2111
spec 66 17 1007
spec 7970 1 7971
refl 7967
law 7973
subst 7969 70 7848 7972 7974
= 1 7968
spec 6756 1 6757
spec 7947 17 7977
subst 7976 7967 7955 7978 7974
subst 7960 7967 7961 7975 7979
subst 7960 7961 7927 7966 7980
refl 7956
law 7982
subst 7959 7955 7927 7981 7983
* 17 238
= 6844 7985
spec 7948 17 7949
spec 7986 7848 7987
subst 7926 7956 7928 7984 7988
subst 7926 7928 7847 7954 7989
refl 7923
law 7991
subst 7925 7917 7847 7990 7992
+ 1 7920
= 7921 7994
spec 53 6521 1007
refl 7918
law 7997
subst 7995 6817 6521 7996 7998
subst 7922 7923 7911 7993 7999
* 6499 216
+ 7919 6844
= 8001 8002
* 6523 8
* 6523 5
+ 8005 6750
= 8004 8006
all 8007
spec 74 6521 1007
spec 8008 51 8009
spec 8003 7848 8010
subst 7910 7918 7911 8000 8011
subst 7910 7911 7863 7916 8012
refl 7907
law 8014
subst 7909 7901 7863 8013 8015
+ 1 7904
= 7905 8017
= 7903 1
* 51 51
* 51 7848
+ 8020 8021
* 51 6497
+ 8020 8023
= 8024 1
+ 51 8021
+ 51 8023
= 8027 216
spec 56 7848 1007
refl 8026
law 8030
subst 8028 8021 7848 8029 8031
+ 1 8023
= 8024 8033
spec 56 51 1007
refl 8022
law 8036
subst 8034 8020 51 8035 8037
subst 8025 8026 7857 8032 8038
* 51 216
+ 8020 55
= 8040 8041
spec 7323 51 7324
spec 8042 7848 8043
subst 8019 8022 7857 8039 8044
refl 7902
law 8046
subst 8018 7900 7857 8045 8047
subst 7906 7907 7864 8016 8048
* 7859 1
+ 55 6844
= 8050 8051
spec 6037 6521 6038
spec 8052 7857 8053
subst 7862 7902 7864 8049 8054
subst 7862 7864 7851 7899 8055
* 7856 402
* 7859 7839
= 8058 8050
= 7839 1
+ 7848 51
+ 1 6497
= 7876 8062
spec 15 7848 1007
spec 8063 51 8064
s 7848
+ 6497 51
= 1 8067
= 8067 1
+ 7848 0
s 8070
+ 6497 0
s 8072
= 8073 193
add0 7848
law 8075
refl 8071
law 8077
subst 8074 8070 7848 8076 8078
addS 7848 0
law 8080
subst 8069 8071 8066 8079 8081
refl 8061
law 8083
subst 8068 8061 8066 8082 8084
= 7839 193
refl 402
law 8087
subst 8086 70 7848 7972 8088
subst 8060 8066 8061 8085 8089
subst 8060 8061 7857 8065 8090
refl 8057
law 8092
subst 8059 402 7857 8091 8093
* 1 7839
= 7853 8095
= 7852 1
+ 6521 51
spec 7914 51 7915
s 6521
+ 6499 51
= 1 8101
= 8101 1
+ 6521 0
s 8104
+ 6499 0
s 8106
= 8107 193
add0 6521
law 8109
refl 8105
law 8111
subst 8108 8104 6521 8110 8112
addS 6521 0
law 8114
subst 8103 8105 8100 8113 8115
refl 8098
law 8117
subst 8102 8098 8100 8116 8118
= 7852 193
spec 7970 5 7971
refl 407
law 8122
subst 8120 69 6521 8121 8123
subst 8097 8100 8098 8119 8124
subst 8097 8098 7856 8099 8125
refl 408
law 8127
subst 8096 407 7856 8126 8128
subst 7855 8057 7858 8094 8129
subst 7855 7858 7851 8056 8130
subst 7854 408 7851 8131 8128
+ 7850 51
+ 6497 6499
+ 7865 8134
+ 8135 51
= 8136 1
+ 51 7849
+ 7847 8138
+ 7865 216
+ 51 7874
= 8140 8141
* 17 6526
+ 8143 8
+ 8143 1
+ 5 8145
= 8144 8146
all 8147
spec 34 7847 1007
spec 8148 51 8149
spec 8142 7849 8150
+ 7849 51
+ 7847 8152
+ 8134 51
+ 7865 8154
= 8155 7874
= 8154 1
+ 7848 7856
+ 6497 216
= 8159 7891
spec 7883 51 7884
spec 8160 6521 8161
+ 7848 8098
+ 6497 8101
= 8164 7876
refl 8163
law 8166
subst 8165 8098 7856 8099 8167
+ 8134 1
+ 6497 7912
= 8169 8170
+ 1180 5
+ 8172 1
= 8173 7879
all 8174
spec 23 7848 1007
spec 8175 6521 8176
spec 8171 51 8177
subst 8157 8163 8158 8168 8178
subst 8157 8158 8138 8162 8179
refl 8153
law 8181
subst 8156 8152 8138 8180 8182
+ 8135 1
+ 7865 8169
= 8184 8185
+ 8143 5
+ 8187 1
= 8188 8144
all 8189
spec 23 7847 1007
spec 8190 7849 8191
spec 8186 51 8192
subst 8137 8153 8139 8183 8193
subst 8137 8139 7851 8151 8194
s 7850
= 1 8136
+ 7850 0
s 8198
+ 8135 0
s 8200
= 8201 193
add0 7850
law 8203
refl 8199
law 8205
subst 8202 8198 7850 8204 8206
addS 7850 0
law 8208
subst 8137 8199 8196 8207 8209
refl 8133
law 8211
subst 8197 8133 8196 8210 8212
= 7843 193
= 7842 1
* 1 6521
+ 8216 5
+ 1 8217
* 17 8218
* 5 6499
+ 8220 17
+ 5 8221
* 112 8222
= 8223 1
* 17 8217
+ 70 8225
* 112 8221
+ 148 8227
= 8228 1
+ 7848 8225
+ 6497 8227
= 8231 7876
= 8227 1
* 17 8216
+ 8234 69
* 112 8220
+ 8236 348
= 8237 1
+ 7847 69
+ 7865 348
= 8240 7874
refl 8239
law 8242
subst 8241 69 6521 8121 8243
+ 1 348
= 8237 8245
= 8236 1
* 17 6521
* 1 8248
* 5 7212
= 8250 59
= 7212 1
* 6521 17
spec 7986 17 7987
* 69 17
= 7218 2111
refl 8255
law 8257
subst 8256 69 6521 8121 8258
= 1 7218
* 348 1
* 112 70
= 8261 8262
spec 6756 5 6757
spec 8263 17 8264
subst 8260 8255 8248 8265 8258
subst 8252 8255 8253 8259 8266
subst 8252 8253 7846 8254 8267
refl 8249
law 8269
subst 8251 8248 7846 8268 8270
* 7848 6521
spec 7964 6521 7965
* 70 6521
* 148 6499
= 8275 6500
refl 8274
law 8277
subst 8276 70 7848 7972 8278
= 1 8275
spec 7947 6521 7977
subst 8280 8274 8234 8281 8278
subst 8247 8274 8272 8279 8282
subst 8247 8272 8249 8273 8283
subst 8247 8249 7847 8271 8284
refl 8235
law 8286
subst 8246 8234 7847 8285 8287
subst 8238 8239 7863 8244 8288
+ 8220 1
* 112 8290
+ 8236 238
= 8291 8292
spec 6723 8216 6724
spec 8293 5 8294
subst 8233 8235 7863 8289 8295
refl 8230
law 8297
subst 8232 8225 7863 8296 8298
+ 1 8227
= 8228 8300
refl 8226
law 8302
subst 8301 70 7848 7972 8303
subst 8229 8230 7869 8299 8304
spec 6723 1 6724
spec 5883 8217 8306
subst 8224 8226 7869 8305 8307
subst 8224 7869 7850 7886 8308
= 7842 238
= 7841 1
+ 8217 1
+ 8221 5
= 8313 1
+ 8216 13
+ 8220 8
+ 5 8290
= 8316 8317
* 17 6523
+ 8319 8
+ 8319 1
+ 5 8321
= 8320 8322
all 8323
spec 34 8216 1007
spec 8324 1 8325
spec 8318 5 8326
+ 8216 8
+ 8220 18
= 8329 8290
refl 8328
law 8331
subst 8330 8 13 6082 8332
+ 8221 1
+ 8220 25
= 8334 8335
+ 8319 5
+ 8337 1
= 8338 8320
all 8339
spec 23 8216 1007
spec 8340 5 8341
spec 8336 1 8342
subst 8314 8328 8315 8333 8343
subst 8314 8315 8218 8327 8344
= 7841 13
= 7840 1
* 5 7857
* 17 7860
= 8349 1
+ 5 8216
spec 5231 8216 5232
* 5 7848
+ 5867 8353
* 17 6497
+ 5870 8355
= 8356 1
+ 5 8353
+ 17 8355
= 8359 25
= 8355 1
* 64 17
spec 6826 17 6827
* 59 17
* 69 112
= 8365 2111
refl 8364
law 8367
subst 8366 59 64 7940 8368
= 1 8365
spec 84 17 7950
subst 8370 8364 8353 8371 8368
subst 8361 8364 8362 8369 8372
subst 8361 8362 8216 8363 8373
refl 8358
law 8375
subst 8360 8353 8216 8374 8376
+ 1 8355
= 8356 8378
refl 8354
law 8380
subst 8379 5867 5 5893 8381
subst 8357 8358 8351 8377 8382
spec 5900 7848 5901
subst 8350 8354 8351 8383 8384
subst 8350 8351 8217 8352 8385
= 7840 70
refl 403
law 8388
subst 8387 402 7857 8091 8389
subst 8347 8348 8217 8386 8390
refl 404
law 8392
subst 8346 403 8217 8391 8393
subst 8311 8312 8218 8345 8394
refl 405
law 8396
subst 8310 404 8218 8395 8397
subst 8215 8219 7850 8309 8398
refl 406
law 8400
subst 8214 405 7850 8399 8401
subst 7844 8196 8133 8213 8402
subst 7844 8133 7851 8195 8403
subst 7844 7851 408 8132 8404
gen 8405
gen 8406
gen 8407
mp 412 7838 8408
intro 8409
* 733 5
* 7788 1
s 8412
= 8411 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
= 58 364
imp 8421 89
all 8422
spec 3923 193 1007
spec 220 1 1007
mp 220 8424 8425
= 113 127
imp 8427 89
all 8428
imp 8429 89
imp 635 186
imp 1420 8431
spec 7500 17 7501
spec 8432 112 8433
+ 193 5
= 8435 17
spec 421 5 1007
+ 6 17
= 8438 1
+ 51 13
+ 168 5
= 1 8441
= 8441 1
+ 51 17
+ 8444 5
= 8445 1
+ 51 18
= 8447 216
refl 7354
law 8449
subst 8448 8 13 6082 8450
+ 8444 1
+ 51 25
= 8452 8453
spec 7895 5 7896
spec 8454 1 8455
subst 8446 7354 8440 8451 8456
= 8441 13
= 168 1
+ 5 51
spec 5231 51 5232
+ 17 51
= 1 8462
= 8462 1
+ 5 0
s 8465
+ 17 0
s 8467
= 8468 193
add0 5
law 8470
refl 8466
law 8472
subst 8469 8465 5 8471 8473
addS 5 0
law 8475
subst 8464 8466 6 8474 8476
refl 8460
law 8478
subst 8463 8460 6 8477 8479
subst 8459 8460 6033 8461 8480
refl 7
law 8482
subst 8458 6 6033 8481 8483
subst 8443 7893 8440 8457 8484
subst 8442 7 8440 8485 8483
+ 216 5
spec 7895 1 7896
spec 7894 5 8488
= 8438 42
= 6 1
+ 1 51
spec 15 1 1007
spec 14 51 8493
= 1 8460
= 8460 1
+ 1 0
s 8497
= 8466 193
add0 1
law 8500
refl 8498
law 8502
subst 8499 8497 1 8501 8503
addS 1 0
law 8505
subst 8496 8498 193 8504 8506
refl 8492
law 8508
subst 8495 8492 193 8507 8509
subst 8491 8492 216 8494 8510
refl 8435
law 8512
subst 8490 193 216 8511 8513
subst 8439 8487 8440 8489 8514
subst 8439 8440 7 8486 8515
subst 8439 7 17 1007 8516
mp 8436 8437 8517
intro 8518
mp 423 8434 8519
mp 8430 8520 1007
mp 863 8426 8521
* 2187 5
s 7759
= 8523 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
* 733 1
* 732 732
* 732 8533
s 8534
= 8532 8535
imp 8536 89
all 8537
= 216 732
imp 8539 89
all 8540
imp 8541 89
spec 346 380 1007
= 216 568
imp 8544 89
all 8545
imp 8546 89
imp 229 8547
imp 1889 8548
spec 236 168 1007
spec 8549 364 8550
mp 1885 8551 5422
mp 1033 8552 1007
mp 8542 8543 8553
* 563 690
s 8555
* 8556 5
s 7742
= 8557 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
* 561 17
* 561 2186
* 8566 8567
+ 8568 5
* 2187 8569
= 8570 8524
imp 8571 89
all 8572
imp 8573 89
* 283 732
* 1980 8575
+ 8576 1
spec 8563 8577 1007
* 733 8577
* 7788 8576
s 8580
= 8579 8581
spec 8572 8576 1007
= 8570 1
* 733 8576
+ 8585 8532
* 2187 8568
+ 8587 8523
= 8588 1
+ 8585 8535
* 2186 2186
* 2186 8591
s 8592
+ 8587 8593
= 8594 1
* 513 8576
s 8596
+ 8585 8597
* 768 8568
s 8599
+ 8587 8600
= 8601 1
+ 733 513
* 8603 8576
s 8604
+ 2187 768
* 8606 8568
s 8607
* 1 8568
s 8609
= 8608 8610
= 1 7758
= 7758 1
+ 283 168
* 8614 512
s 8615
+ 561 283
* 8617 519
s 8618
= 8619 1
+ 732 513
s 8621
= 1 8606
+ 2187 1
+ 2186 1
s 8625
= 8624 8626
spec 11 732 1007
spec 8627 513 8628
refl 8603
law 8630
subst 8623 8603 8622 8629 8631
= 8619 193
* 8617 1
+ 571 288
= 8634 8635
+ 563 5
* 8637 1
+ 4686 59
= 8638 8639
all 8640
spec 80 283 1007
spec 8641 168 8642
spec 8636 512 8643
refl 8616
law 8645
subst 8633 8615 8621 8644 8646
subst 8620 8622 8603 8632 8647
* 1 519
s 8649
= 7758 8650
+ 283 17
s 8652
= 1 8617
addS 283 17
law 8655
refl 8614
law 8657
subst 8654 8614 8653 8656 8658
= 563 193
+ 561 112
= 1 8661
refl 8652
law 8663
subst 8662 8652 127 1007 8664
refl 561
law 8666
subst 8660 127 8652 8665 8667
subst 6045 8653 8614 8659 8668
refl 7788
law 8670
subst 8651 561 8614 8669 8671
subst 8613 8616 8603 8648 8672
subst 8612 7788 8603 8673 8671
refl 8605
law 8675
subst 8611 8603 7788 8674 8676
+ 8585 8596
s 8678
+ 8587 8599
s 8680
= 8681 193
= 1 8607
* 8606 1
* 2187 1
* 768 1
+ 8685 8686
= 8684 8687
+ 8556 5
* 8689 1
* 8556 1
+ 8691 59
= 8690 8692
all 8693
spec 80 733 1007
spec 8694 513 8695
spec 8688 8576 8696
refl 8604
law 8698
subst 8683 8604 8678 8697 8699
refl 8679
law 8701
subst 8682 8678 8604 8700 8702
addS 8585 8596
law 8704
subst 8602 8679 8605 8703 8705
subst 8602 8605 8581 8677 8706
+ 8587 193
= 8594 8708
= 1 8599
= 8599 1
* 168 1980
* 512 8575
* 8712 8713
* 519 8567
* 1 8715
= 8716 8592
* 283 8566
= 1 8718
= 8718 1
* 283 1966
* 283 17
* 561 8722
= 8723 571
refl 8721
law 8725
subst 8724 1966 512 1007 8726
+ 8220 6497
+ 6521 8728
+ 5 8729
= 1 8723
= 8723 1
+ 5 6521
* 6665 8733
* 6016 6504
= 8735 1
+ 8733 8728
+ 6504 1
+ 17 7912
= 8738 8739
spec 5773 6521 5774
spec 8740 8728 8741
* 51 8733
* 112 8733
+ 8743 8744
* 51 6504
* 127 6504
+ 8746 8747
= 8748 1
+ 8733 8744
+ 6504 8747
= 8751 8738
= 8747 1
+ 6497 8220
+ 1 1180
= 7880 8755
spec 15 6497 1007
spec 8756 8220 8757
* 112 6521
+ 148 8759
* 127 6499
+ 146 8761
= 8762 1
+ 6497 8759
+ 1180 8761
= 8765 7880
= 8761 1
* 5 348
* 17 828
= 8769 70
refl 8768
law 8771
subst 8770 348 6499 6918 8772
* 6497 17
* 1180 1
* 17 1421
= 8775 8776
spec 7948 112 7949
spec 8777 17 8778
* 148 17
* 146 112
= 8781 2111
refl 8780
law 8783
subst 8782 148 6497 7253 8784
= 1 8781
* 146 1
* 127 70
= 8787 8788
spec 7228 5 7229
spec 8789 17 8790
subst 8786 8780 8759 8791 8784
subst 8767 8780 8774 8785 8792
subst 8767 8774 8768 8779 8793
subst 8767 8768 8220 8773 8794
refl 8764
law 8796
subst 8766 8759 8220 8795 8797
+ 1 8761
= 8762 8799
refl 8760
law 8801
subst 8800 148 6497 7253 8802
subst 8763 8764 8754 8798 8803
* 127 25
+ 146 1421
= 8805 8806
* 364 8
+ 1450 979
= 8808 8809
all 8810
spec 74 112 1007
spec 8811 5 8812
spec 8807 6521 8813
subst 8753 8760 8754 8804 8814
subst 8753 8754 8728 8758 8815
refl 8750
law 8817
subst 8752 8744 8728 8816 8818
+ 1 8747
= 8748 8820
= 8746 1
* 51 6521
+ 2939 8823
+ 2910 7299
= 8825 1
+ 5 8823
+ 17 7299
= 8828 25
spec 56 6521 1007
refl 8827
law 8831
subst 8829 8823 6521 8830 8832
+ 1 7299
= 8825 8834
refl 8824
law 8836
subst 8835 2939 5 2948 8837
subst 8826 8827 8733 8833 8838
spec 7319 6521 7325
subst 8822 8824 8733 8839 8840
refl 8745
law 8842
subst 8821 8743 8733 8841 8843
subst 8749 8750 8737 8819 8844
spec 7420 8733 7421
subst 8736 8745 8737 8845 8846
subst 8736 8737 8730 8742 8847
* 6665 1966
* 6016 8722
= 8850 7418
= 8722 1
* 8444 5
* 6665 17
= 8854 1
+ 2939 69
+ 2910 348
= 8857 1
+ 5 69
+ 17 348
= 8860 25
refl 8859
law 8862
subst 8861 69 6521 8121 8863
= 8857 8245
refl 8856
law 8866
subst 8865 2939 5 2948 8867
subst 8858 8859 8733 8864 8868
= 7399 7402
spec 6037 17 6038
spec 8870 5 8871
subst 8855 8856 8733 8869 8872
= 8722 7848
= 283 1
spec 3603 51 3604
= 1 6872
= 6872 1
= 6877 193
add0 17
law 8880
refl 8468
law 8882
subst 8879 8467 17 8881 8883
addS 17 0
law 8885
subst 8878 8468 168 8884 8886
refl 8462
law 8888
subst 8877 8462 168 8887 8889
subst 8875 8462 8444 8876 8890
refl 1966
law 8892
subst 8874 168 8444 8891 8893
subst 8852 8853 8733 8873 8894
refl 8849
law 8896
subst 8851 1966 8733 8895 8897
* 1 8722
= 8723 8899
subst 8900 283 6665 6890 8726
subst 8732 8849 8734 8898 8901
subst 8732 8734 8730 8848 8902
subst 8731 8721 8730 8903 8726
+ 5 6497
* 8444 8905
+ 17 1180
* 6665 8907
= 8908 1
+ 6521 8220
+ 8905 8910
+ 6499 8319
+ 8907 8912
= 8913 1
+ 6497 8910
+ 5 8915
+ 1180 8912
+ 17 8917
= 8918 25
= 8917 1
+ 6521 8754
+ 1180 8319
+ 6499 8922
= 8923 7912
refl 8921
law 8925
subst 8924 8754 8728 8758 8926
+ 1180 7912
+ 6499 7880
= 8928 8929
+ 6636 8
+ 6636 1
+ 5 8932
= 8931 8933
all 8934
spec 34 6497 1007
spec 8935 6521 8936
spec 8930 8220 8937
subst 8920 8921 8729 8927 8938
refl 8916
law 8940
subst 8919 8915 8729 8939 8941
+ 8907 1
+ 17 7880
= 8943 8944
spec 5773 6497 5774
spec 8945 8910 8946
subst 8914 8916 8730 8942 8947
* 51 8905
* 17 8905
+ 8949 8950
* 51 8907
* 112 8907
+ 8952 8953
= 8954 1
+ 8905 8950
+ 8907 8953
= 8957 8943
= 8953 1
+ 69 8355
* 112 1180
+ 348 8961
= 8962 1
+ 6521 8355
+ 6499 8961
= 8965 7912
= 8961 1
* 6521 112
spec 7986 112 7987
* 348 127
= 8970 6366
refl 8365
law 8972
subst 8971 69 6521 8121 8973
= 1 8970
spec 8263 112 8264
subst 8975 8365 8355 8976 8973
subst 8967 8365 8968 8974 8977
subst 8967 8968 8220 8969 8978
refl 8964
law 8980
subst 8966 8355 8220 8979 8981
+ 1 8961
= 8962 8983
refl 8960
law 8985
subst 8984 69 6521 8121 8986
subst 8963 8964 8910 8982 8987
* 112 25
+ 348 238
= 8989 8990
spec 6723 5 6724
spec 8991 6497 8992
subst 8959 8960 8910 8988 8993
refl 8956
law 8995
subst 8958 8950 8910 8994 8996
+ 1 8953
= 8954 8998
= 8952 1
+ 2939 8023
* 51 1180
+ 2910 9002
= 9003 1
+ 5 8023
+ 17 9002
= 9006 25
spec 56 6497 1007
refl 9005
law 9009
subst 9007 8023 6497 9008 9010
+ 1 9002
= 9003 9012
refl 9001
law 9014
subst 9013 2939 5 2948 9015
subst 9004 9005 8905 9011 9016
spec 7319 6497 7325
subst 9000 9001 8905 9017 9018
refl 8951
law 9020
subst 8999 8949 8905 9019 9021
subst 8955 8956 8911 8997 9022
spec 8870 8905 8871
subst 8909 8951 8911 9023 9024
subst 8909 8911 8730 8948 9025
* 8444 1980
* 6665 8566
= 9028 7399
= 8566 1
* 6665 5
* 6016 17
= 9032 1
+ 2939 148
+ 2910 146
= 9035 1
+ 5 148
+ 17 146
= 9038 25
refl 9037
law 9040
subst 9039 148 6497 7253 9041
+ 1 146
= 9035 9043
refl 9034
law 9045
subst 9044 2939 5 2948 9046
subst 9036 9037 8905 9042 9047
spec 7420 5 7421
subst 9033 9034 8905 9048 9049
= 8566 7848
refl 1980
law 9052
subst 9051 283 6665 6890 9053
subst 9030 9031 8905 9050 9054
refl 9027
law 9056
subst 9029 1980 8905 9055 9057
* 1 8566
= 8718 9059
refl 8712
law 9061
subst 9060 168 8444 8891 9062
subst 8720 9027 8906 9058 9063
subst 8720 8906 8730 9026 9064
subst 8720 8730 8721 8904 9065
subst 8720 8721 732 8727 9066
subst 8719 8712 732 9067 9062
* 2186 1
= 9069 8592
= 1 8715
= 8715 1
* 512 283
* 9073 732
* 519 561
* 9075 2186
* 1 2186
= 9076 9077
= 1259 8649
spec 66 512 1007
spec 9079 283 9080
refl 9074
law 9082
subst 9078 9073 732 9081 9083
= 1 9076
* 9075 1
* 519 571
= 9086 9087
* 1519 1
* 690 59
= 9089 9090
all 9091
spec 86 512 1007
spec 9092 283 9093
spec 9088 732 9094
subst 9085 9074 8713 9095 9083
subst 9072 9074 8533 9084 9096
refl 8713
law 9098
subst 9071 8713 8533 9097 9099
refl 8534
law 9101
subst 9070 8533 8713 9100 9102
subst 8717 732 8712 9068 9103
* 8566 1
* 768 9105
* 8718 1259
= 9106 9107
* 5504 59
* 568 3063
= 9109 9110
all 9111
* 4682 59
* 3282 70
= 9113 9114
all 9115
all 9116
spec 354 168 1007
spec 9117 512 9118
spec 9112 1980 9119
spec 9108 8575 9120
subst 8711 8714 8534 9104 9121
refl 8596
law 9123
subst 8710 8596 8534 9122 9124
refl 8590
law 9126
subst 8709 8534 8596 9125 9127
subst 8595 8598 8581 8707 9128
+ 8587 1
= 8588 9130
refl 8586
law 9132
subst 9131 8532 8535 1007 9133
subst 8589 8590 8581 9129 9134
+ 8568 1
* 2187 9136
+ 8587 8685
= 9137 9138
* 8556 8
+ 8557 8691
= 9140 9141
all 9142
spec 74 733 1007
spec 9143 8576 9144
spec 9139 1 9145
subst 8584 8586 8581 9135 9146
mp 8582 8583 9147
intro 9148
mp 8574 8578 9149
intro 9150
mp 8565 1007 9151
intro 9152
gen 9153
mp 8538 8554 9154
intro 9155
dne 9156
mp 8531 1007 9157
intro 9158
gen 9159
mp 8423 8522 9160
intro 9161
dne 9162
mp 8420 1007 9163
intro 9164
gen 9165
mp 378 1007 9166
intro 9167
dne 9168
intro 9169
intro 9170
intro 9171
intro 9172
gen 9173
gen 9174
gen 9175
gen 9176
mp 401 8410 9177
intro 9178
* 828 69
= 9180 1
* 112 83
* 112 69
* 127 9183
= 9184 1
* 112 6825
* 146 148
= 1 9187
spec 8789 70 8790
refl 350
law 9190
subst 9188 350 9186 9189 9191
= 9184 1421
= 9183 1
* 17 148
= 1 9195
= 9195 1
= 9195 70
refl 6825
law 9199
subst 9198 70 7848 7972 9200
subst 9197 8353 8216 8374 9201
subst 9196 6825 8216 9202 9200
* 17 64
= 8759 1
* 1 69
= 8768 59
refl 9206
law 9208
subst 9207 69 6521 8121 9209
* 7848 5
spec 7964 5 7965
* 70 5
= 8780 7848
refl 9213
law 9215
subst 9214 70 7848 7972 9216
= 1 8780
spec 7947 5 7977
subst 9218 9213 9204 9219 9216
subst 9205 9213 9211 9217 9220
subst 9205 9211 9206 9212 9221
subst 9205 9206 8216 9210 9222
= 9183 238
refl 83
law 9225
subst 9224 59 64 7940 9226
subst 9194 9204 8216 9223 9227
subst 9194 8216 6825 9203 9228
refl 9182
law 9230
subst 9193 83 6825 9229 9231
subst 9185 9186 350 9192 9232
spec 7227 59 7230
subst 9181 9182 350 9233 9234
gen 9235
gen 9236
gen 9237
gen 9238
mp 355 9179 9239
intro 9240
spec 337 1 1007
mp 229 9242 1007
* 17 7845
s 9244
= 1969 9245
imp 9246 89
all 9247
imp 9248 89
s 59
* 6 9250
= 9251 341
spec 9247 9250 1007
s 64
* 193 9254
* 1 1
* 1 9256
s 9257
= 9255 9258
subst 4227 5 193 1007 4229
s 6
* 6 5
s 9262
* 9261 9263
= 9264 1
+ 9256 9257
+ 9256 9266
+ 9256 9267
+ 1 9268
+ 1 9269
+ 1 9270
+ 51 9271
+ 51 9272
* 193 193
* 193 9274
s 9275
* 6 6
* 6 9277
s 9278
= 1 9279
= 9279 1
+ 9272 51
+ 339 340
+ 339 9283
+ 339 9284
+ 5 9285
+ 5 9286
+ 5 9287
+ 51 9288
+ 9289 51
= 9290 1
+ 9271 51
+ 51 9292
+ 9288 51
+ 51 9294
= 9295 216
= 9294 1
+ 51 9270
+ 1 9298
spec 7355 9270 7357
+ 9270 51
+ 1 9301
+ 9287 51
+ 5 9303
= 9304 8
= 9303 1
+ 51 9269
+ 1 9307
spec 7355 9269 7357
+ 9269 51
+ 1 9310
+ 9286 51
+ 5 9312
= 9313 8
= 9312 1
+ 51 9268
+ 1 9316
spec 7355 9268 7357
+ 9268 51
+ 1 9319
+ 9285 51
+ 5 9321
= 9322 8
= 9321 1
+ 51 9267
+ 9256 9325
+ 339 216
+ 339 1
+ 51 9328
= 9327 9329
+ 7845 8
+ 7845 1
+ 5 9332
= 9331 9333
all 9334
spec 34 9256 1007
spec 9335 51 9336
spec 9330 9267 9337
+ 9267 51
+ 9256 9339
+ 9284 51
+ 339 9341
= 9342 9328
= 9341 1
+ 51 9266
+ 9256 9345
spec 9330 9266 9337
+ 9266 51
+ 9256 9348
+ 9283 51
+ 339 9350
= 9351 9328
= 9350 1
+ 51 9257
+ 9256 9354
spec 9330 9257 9337
+ 9257 51
+ 9256 9357
+ 340 51
+ 339 9359
= 9360 9328
+ 340 1
+ 1 340
= 9362 9363
spec 15 9257 1007
spec 9364 51 9365
refl 9358
law 9367
subst 9361 9357 9354 9366 9368
+ 9283 1
+ 339 9362
= 9370 9371
+ 7845 5
+ 9373 1
= 9374 9331
all 9375
spec 23 9256 1007
spec 9376 9257 9377
spec 9372 51 9378
subst 9353 9358 9355 9369 9379
subst 9353 9355 9345 9356 9380
refl 9349
law 9382
subst 9352 9348 9345 9381 9383
+ 9284 1
+ 339 9370
= 9385 9386
spec 9376 9266 9377
spec 9387 51 9388
subst 9344 9349 9346 9384 9389
subst 9344 9346 9325 9347 9390
refl 9340
law 9392
subst 9343 9339 9325 9391 9393
+ 9285 1
+ 339 9385
= 9395 9396
spec 9376 9267 9377
spec 9397 51 9398
subst 9324 9340 9326 9394 9399
subst 9324 9326 9316 9338 9400
refl 9320
law 9402
subst 9323 9319 9316 9401 9403
+ 9286 1
+ 5 9395
= 9405 9406
spec 22 9268 5816
spec 9407 51 9408
subst 9315 9320 9317 9404 9409
subst 9315 9317 9307 9318 9410
refl 9311
law 9412
subst 9314 9310 9307 9411 9413
+ 9287 1
+ 5 9405
= 9415 9416
spec 22 9269 5816
spec 9417 51 9418
subst 9306 9311 9308 9414 9419
subst 9306 9308 9298 9309 9420
refl 9302
law 9422
subst 9305 9301 9298 9421 9423
+ 9288 1
+ 5 9415
= 9425 9426
spec 22 9270 5816
spec 9427 51 9428
subst 9297 9302 9299 9424 9429
subst 9297 9299 9272 9300 9430
refl 9293
law 9432
subst 9296 9292 9272 9431 9433
+ 9289 1
+ 51 9425
= 9435 9436
spec 7895 9271 7896
spec 9437 51 9438
subst 9291 9293 9273 9434 9439
s 9272
= 1 9290
+ 9272 0
s 9443
+ 9289 0
s 9445
= 9446 193
add0 9272
law 9448
refl 9444
law 9450
subst 9447 9443 9272 9449 9451
addS 9272 0
law 9453
subst 9291 9444 9441 9452 9454
refl 9282
law 9456
subst 9442 9282 9441 9455 9457
= 9279 193
= 9278 1
+ 1 9256
+ 1 9461
+ 51 9462
* 216 9463
+ 5 339
+ 5 9465
+ 51 9466
* 6033 9467
= 9468 1
+ 1 9267
+ 9463 9470
+ 5 9284
+ 9467 9472
= 9473 1
+ 9462 9470
+ 51 9475
+ 9466 9472
+ 51 9477
= 9478 216
= 9477 1
+ 9461 9470
+ 1 9481
+ 9465 9472
+ 5 9483
= 9484 8
= 9483 1
+ 9256 9470
+ 1 9487
+ 339 9472
+ 5 9489
= 9490 8
+ 339 8
+ 5 9328
= 9492 9493
spec 9335 1 9336
spec 9494 9267 9495
refl 9488
law 9497
subst 9491 9487 9269 9496 9498
+ 9465 1
= 9500 9493
spec 22 9256 5816
spec 9501 9470 9502
subst 9486 9488 9270 9499 9503
refl 9482
law 9505
subst 9485 9481 9270 9504 9506
+ 9466 1
+ 5 9500
= 9508 9509
spec 22 9461 5816
spec 9510 9470 9511
subst 9480 9482 9271 9507 9512
refl 9476
law 9514
subst 9479 9475 9271 9513 9515
+ 9467 1
+ 51 9508
= 9517 9518
spec 7895 9462 7896
spec 9519 9470 9520
subst 9474 9476 9272 9516 9521
* 51 9463
* 1 9463
+ 9523 9524
* 51 9467
* 5 9467
+ 9526 9527
= 9528 1
+ 9463 9524
+ 9467 9527
= 9531 9517
= 9527 1
* 1 9462
+ 52 9534
* 5 9466
+ 5867 9536
= 9537 1
+ 1 9534
+ 5 9536
= 9540 8
= 9536 1
* 1 9461
+ 9256 9543
* 5 9465
+ 339 9545
= 9546 9328
* 5 8
+ 339 59
= 9548 9549
spec 73 1 5921
spec 9550 9256 9551
refl 9544
law 9553
subst 9547 9543 9266 9552 9554
spec 9550 9461 9551
subst 9542 9544 9267 9555 9556
refl 9539
law 9558
subst 9541 9534 9267 9557 9559
+ 1 9536
= 9537 9561
refl 9535
law 9563
subst 9562 52 1 5929 9564
subst 9538 9539 9470 9560 9565
spec 5936 9462 5937
subst 9533 9535 9470 9566 9567
refl 9530
law 9569
subst 9532 9524 9470 9568 9570
+ 1 9527
= 9528 9572
= 9526 1
* 51 9462
+ 8020 9575
* 51 9466
+ 8020 9577
= 9578 1
+ 51 9575
+ 51 9577
= 9581 216
= 9577 1
* 51 9461
+ 55 9584
* 51 9465
+ 2939 9586
= 9587 1
+ 1 9584
+ 5 9586
= 9590 8
= 9586 1
* 51 9256
+ 55 9593
* 51 339
+ 2939 9595
= 9596 1
+ 1 9593
+ 5 9595
= 9599 8
spec 56 9256 1007
refl 9598
law 9602
subst 9600 9593 9256 9601 9603
+ 1 9595
= 9596 9605
refl 9594
law 9607
subst 9606 55 1 6429 9608
subst 9597 9598 9461 9604 9609
spec 7323 1 7324
spec 7322 9256 9611
subst 9592 9594 9461 9610 9612
refl 9589
law 9614
subst 9591 9584 9461 9613 9615
+ 1 9586
= 9587 9617
refl 9585
law 9619
subst 9618 55 1 6429 9620
subst 9588 9589 9462 9616 9621
spec 7322 9461 9611
subst 9583 9585 9462 9622 9623
refl 9580
law 9625
subst 9582 9575 9462 9624 9626
+ 1 9577
= 9578 9628
refl 9576
law 9630
subst 9629 8020 51 8035 9631
subst 9579 9580 9463 9627 9632
spec 8042 9462 8043
subst 9574 9576 9463 9633 9634
refl 9525
law 9636
subst 9573 9523 9463 9635 9637
subst 9529 9530 9471 9571 9638
spec 6037 1 6038
spec 6036 9463 9640
subst 9469 9525 9471 9639 9641
subst 9469 9471 9272 9522 9642
* 216 9274
* 6033 9277
= 9645 6034
= 9277 1
* 216 216
* 6033 6033
= 9649 1
+ 216 9461
spec 7894 9461 8488
* 1 216
+ 8040 9653
* 51 6033
* 5 6033
+ 9655 9656
= 9657 1
+ 216 9653
+ 6033 9656
= 9660 7893
= 9656 1
+ 52 9256
+ 5867 339
+ 1 339
= 9664 9665
refl 9663
law 9667
subst 9666 52 1 5929 9668
spec 5936 1 5937
subst 9662 9663 9461 9669 9670
refl 9659
law 9672
subst 9661 9653 9461 9671 9673
+ 1 9656
= 9657 9675
= 9655 1
+ 8020 2939
= 9678 1
+ 51 55
+ 51 2939
= 9681 216
refl 9680
law 9683
subst 9682 55 1 6429 9684
+ 1 2939
= 9678 9686
refl 8041
law 9688
subst 9687 8020 51 8035 9689
subst 9679 9680 216 9685 9690
spec 8042 1 8043
subst 9677 8041 216 9691 9692
refl 9654
law 9694
subst 9676 8040 216 9693 9695
subst 9658 9659 9651 9674 9696
spec 6036 216 9640
subst 9650 9654 9651 9697 9698
subst 9650 9651 9463 9652 9699
* 216 193
* 6033 6
= 9702 6034
refl 9701
law 9704
subst 9703 193 216 8511 9705
* 1 6
= 9277 9707
refl 9274
law 9709
subst 9708 193 216 8511 9710
subst 9647 9701 9648 9706 9711
subst 9647 9648 9463 9700 9712
refl 9644
law 9714
subst 9646 9274 9463 9713 9715
* 1 9277
= 9278 9717
refl 9275
law 9719
subst 9718 193 216 8511 9720
subst 9460 9644 9464 9716 9721
subst 9460 9464 9272 9643 9722
refl 9276
law 9724
subst 9459 9275 9272 9723 9725
subst 9281 9441 9282 9458 9726
subst 9281 9282 9273 9440 9727
subst 9280 9276 9273 9728 9725
+ 51 216
+ 51 9461
* 9730 9731
+ 51 6033
+ 51 9465
* 9733 9734
= 9735 1
+ 1 9470
+ 51 9737
+ 9731 9738
+ 5 9472
+ 51 9740
+ 9734 9741
= 9742 1
+ 9461 9738
+ 51 9744
+ 9465 9741
+ 51 9746
= 9747 216
= 9746 1
+ 9256 9738
+ 1 9750
+ 339 9741
+ 5 9752
= 9753 8
= 9752 1
+ 9256 9737
+ 51 9756
+ 339 9740
+ 51 9758
= 9759 216
= 9758 1
spec 9494 9470 9495
subst 9761 9488 9270 9499 9762
refl 9757
law 9764
subst 9760 9756 9270 9763 9765
spec 9330 9737 9337
subst 9755 9757 9298 9766 9767
refl 9751
law 9769
subst 9754 9750 9298 9768 9770
spec 9501 9738 9502
subst 9749 9751 9299 9771 9772
subst 9749 9299 9272 9300 9773
refl 9745
law 9775
subst 9748 9744 9272 9774 9776
+ 9734 1
+ 51 9500
= 9778 9779
spec 7895 9461 7896
spec 9780 9738 9781
subst 9743 9745 9273 9777 9782
* 51 9731
* 216 9731
+ 9784 9785
* 51 9734
* 6033 9734
+ 9787 9788
= 9789 1
+ 9731 9785
+ 9734 9788
= 9792 9778
= 9788 1
+ 1 9266
+ 9731 9795
+ 5 9283
+ 9734 9797
= 9798 1
+ 9461 9795
+ 51 9800
+ 9465 9797
+ 51 9802
= 9803 216
= 9802 1
+ 9256 9795
+ 1 9806
+ 339 9797
+ 5 9808
= 9809 8
spec 9494 9266 9495
refl 9807
law 9812
subst 9810 9806 9470 9811 9813
spec 9501 9795 9502
subst 9805 9807 9737 9814 9815
refl 9801
law 9817
subst 9804 9800 9737 9816 9818
spec 9780 9795 9781
subst 9799 9801 9738 9819 9820
* 1 9731
+ 9784 9822
* 5 9734
+ 9787 9824
= 9825 1
+ 9731 9822
+ 9734 9824
= 9828 9778
= 9824 1
+ 52 9543
+ 5867 9545
= 9832 1
+ 1 9543
+ 5 9545
= 9835 8
refl 9834
law 9837
subst 9836 9543 9266 9552 9838
+ 1 9545
= 9832 9840
refl 9831
law 9842
subst 9841 52 1 5929 9843
subst 9833 9834 9795 9839 9844
spec 5936 9461 5937
subst 9830 9831 9795 9845 9846
refl 9827
law 9848
subst 9829 9822 9795 9847 9849
+ 1 9824
= 9825 9851
= 9787 1
+ 8020 9584
+ 8020 9586
= 9855 1
+ 51 9584
+ 51 9586
= 9858 216
refl 9857
law 9860
subst 9859 9584 9461 9613 9861
= 9855 9617
refl 9854
law 9864
subst 9863 8020 51 8035 9865
subst 9856 9857 9731 9862 9866
spec 8042 9461 8043
subst 9853 9854 9731 9867 9868
refl 9823
law 9870
subst 9852 9784 9731 9869 9871
subst 9826 9827 9796 9850 9872
spec 6036 9731 9640
subst 9794 9823 9796 9873 9874
subst 9794 9796 9738 9821 9875
refl 9791
law 9877
subst 9793 9785 9738 9876 9878
+ 1 9788
= 9789 9880
refl 9786
law 9882
subst 9881 9784 9731 9869 9883
subst 9790 9791 9739 9879 9884
* 9733 1
+ 55 6034
= 9886 9887
spec 6037 216 6038
spec 9888 9731 9889
subst 9736 9786 9739 9885 9890
subst 9736 9739 9273 9783 9891
* 193 1
s 9893
* 9730 9894
* 9733 9263
= 9896 9886
= 9263 1
+ 9461 51
+ 9465 51
= 9900 1
+ 51 9256
+ 1 9902
spec 7355 9256 7357
+ 9256 51
+ 1 9905
+ 339 51
+ 5 9907
= 9908 8
= 9328 9665
spec 15 9256 1007
spec 9910 51 9911
refl 9906
law 9913
subst 9909 9905 9902 9912 9914
spec 9501 51 9502
subst 9901 9906 9903 9915 9916
subst 9901 9903 9731 9904 9917
s 9461
= 1 9900
+ 9461 0
s 9921
+ 9465 0
s 9923
= 9924 193
add0 9461
law 9926
refl 9922
law 9928
subst 9925 9921 9461 9927 9929
addS 9461 0
law 9931
subst 9901 9922 9919 9930 9932
refl 9899
law 9934
subst 9920 9899 9919 9933 9935
= 9263 193
= 9262 1
* 216 1
* 6033 5
= 9940 1
+ 55 9256
+ 2939 339
= 9943 9665
refl 9942
law 9945
subst 9944 55 1 6429 9946
spec 6036 1 9640
subst 9941 9942 9461 9947 9948
= 9262 64
refl 9893
law 9951
subst 9950 193 216 8511 9952
subst 9938 9939 9461 9949 9953
refl 9894
law 9955
subst 9937 9893 9461 9954 9956
subst 9898 9919 9899 9936 9957
subst 9898 9899 9731 9918 9958
refl 9895
law 9960
subst 9897 9894 9731 9959 9961
* 1 9263
= 9264 9963
s 193
= 9261 1
+ 216 51
+ 6033 51
= 9968 1
+ 51 8492
+ 51 8460
= 9971 216
refl 9970
law 9973
subst 9972 8492 216 8494 9974
spec 7894 51 8488
subst 9969 9970 9730 9975 9976
s 216
= 1 9968
+ 216 0
s 9980
+ 6033 0
s 9982
= 9983 193
add0 216
law 9985
refl 9981
law 9987
subst 9984 9980 216 9986 9988
addS 216 0
law 9990
subst 9969 9981 9978 9989 9991
refl 9967
law 9993
subst 9979 9967 9978 9992 9994
= 9261 193
refl 9965
law 9997
subst 9996 193 216 8511 9998
subst 9966 9978 9967 9995 9999
subst 9966 9967 9730 9977 10000
* 9965 9894
refl 10002
law 10003
subst 9964 9965 9730 10001 10004
subst 9265 9895 9732 9962 10005
subst 9265 9732 9273 9892 10006
subst 9265 9273 9276 9729 10007
subst 9259 193 5 9260 10008
mp 9252 9253 10009
intro 10010
mp 9249 1007 10011
intro 10012
gen 10013
mp 196 9243 10014
intro 10015
dne 10016
intro 10017
gen 10018
mp 347 9241 10019
intro 10020
spec 198 1 1007
spec 1351 1 1352
mp 229 10023 1007
subst 1667 1 0 1007 1676
mp 1349 10024 10025
intro 10026
mp 192 10022 10027
intro 10028
gen 10029
mp 338 10021 10030
intro 10031
imp 316 89
all 10033
= 4487 17
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 616 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
* 193 5
spec 300 10045 1007
spec 10044 17 10046
imp 624 89
all 10048
imp 10049 89
spec 10048 1 1007
imp 4494 624
* 381 1
+ 10053 5
= 10054 512
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
imp 3460 10059
imp 10060 89
imp 10061 3835
all 10062
= 309 519
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
imp 307 10068
imp 10069 89
= 519 318
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
imp 307 10075
imp 10076 89
imp 10070 10077
all 10078
all 10079
spec 329 112 1007
spec 10080 17 10081
spec 10063 5 10082
spec 10052 1 10083
mp 316 10084 1007
mp 325 10051 10085
intro 10086
mp 10050 1007 10087
intro 10088
gen 10089
mp 10034 10047 10090
intro 10091
dne 10092
gen 10093
gen 10094
gen 10095
mp 336 10032 10096
intro 10097
mp 315 1007 4633
intro 10099
dne 10100
mp 307 1007 10101
mp 313 1007 1007
intro 10103
intro 10104
mp 315 1007 10105
intro 10106
dne 10107
spec 464 1 1007
= 1 4646
subst 10110 309 127 1007 4654
subst 1477 309 318 4655 10111
mp 319 10109 10112
intro 10113
mp 466 1007 10114
intro 10115
gen 10116
mp 312 10108 10117
intro 10118
dne 10119
mp 322 10102 10120
intro 10121
intro 10122
gen 10123
gen 10124
gen 10125
gen 10126
mp 330 10098 10127
intro 10128
= 289 168
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
imp 287 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 299 10139
all 10140
= 7 168
imp 10142 89
all 10143
imp 10144 89
+ 1969 5
= 10146 0
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10145 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
ind 299
+ 58 0
= 10158 0
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 220 10163
imp 10164 89
spec 10154 0 1007
mp 220 1007 8425
* 193 0
+ 10168 0
= 10169 0
spec 10160 0 1007
* 6 0
+ 10172 0
= 10173 1
mul0 193
law 10175
add0 10168
law 10177
subst 10174 10168 0 10176 10178
mp 10170 10171 10179
intro 10180
mp 10162 10167 10181
intro 10182
mp 10165 10166 10183
intro 10184
mp 10156 10157 10185
+ 571 5
= 10187 283
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 7522 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
mp 293 1007 1007
intro 10198
intro 10199
mp 295 1007 10200
intro 10201
dne 10202
+ 4686 5
= 10204 561
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 7604 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
= 6 283
imp 10215 89
+ 2216 1
= 10217 561
imp 10218 89
all 10219
imp 10220 89
+ 571 168
= 10222 283
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 10221 10227
imp 10228 89
spec 10212 6 1007
imp 8459 89
+ 787 1
= 10232 5
imp 10233 89
all 10234
imp 10235 89
imp 10231 10236
imp 2110 10237
spec 210 6 1007
spec 10238 283 10239
mp 2235 10240 1007
mp 10216 10241 1007
mp 10221 1007 10242
+ 288 6
= 10244 168
spec 10224 1 1007
+ 568 168
= 10247 1
s 289
s 4676
= 10250 193
refl 10249
law 10252
subst 10251 289 17 1007 10253
addS 288 5
law 10255
subst 10248 10249 168 10254 10256
mp 10245 10246 10257
intro 10258
mp 10226 10243 10259
intro 10260
mp 10229 10230 10261
intro 10262
mp 10214 1007 10263
intro 10264
+ 571 0
= 10266 283
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 1889 10271
imp 10272 89
spec 10212 0 1007
spec 220 112 1007
mp 1889 1007 10275
* 283 193
+ 10277 0
= 10278 168
spec 10268 193 1007
+ 5101 0
= 10281 1
+ 288 283
= 4945 1
+ 64 1
+ 64 168
= 10285 10286
= 1 561
= 1 168
refl 6
law 10290
subst 10289 6 283 1007 10291
refl 283
law 10293
subst 10288 283 6 10292 10294
+ 58 6
refl 10296
law 10297
subst 10287 6 283 10295 10298
subst 10284 10244 168 10257 10299
mulS 283 1
law 10301
add0 10277
law 10303
subst 10282 10277 10283 10302 10304
subst 10282 10283 168 10300 10305
mp 10279 10280 10306
intro 10307
mp 10270 10276 10308
intro 10309
mp 10273 10274 10310
intro 10311
mp 10214 1007 10312
intro 10313
mp 10216 10265 10314
intro 10315
dne 10316
mp 10214 1007 10317
intro 10318
gen 10319
mp 292 10203 10320
intro 10321
dne 10322
intro 10323
mp 295 1007 4834
intro 10325
dne 10326
mp 287 10324 10327
mp 10197 1007 10328
intro 10329
gen 10330
mp 298 1007 10331
intro 10332
dne 10333
intro 10334
gen 10335
mp 10141 10186 10336
gen 10337
mp 301 10129 10338
intro 10339
= 8 283
imp 10341 89
all 10342
imp 10343 89
imp 10344 268
imp 229 10345
all 10346
imp 10347 272
imp 10348 89
imp 10349 89
imp 229 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 280 10355
all 10356
= 8 0
imp 10358 89
all 10359
imp 10360 89
imp 10361 268
imp 229 10362
all 10363
imp 10364 200
imp 10365 89
imp 10366 89
imp 229 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
ind 280
= 59 168
imp 10374 89
all 10375
imp 10376 89
imp 10361 10377
imp 229 10378
all 10379
imp 102 89
imp 10380 10381
imp 10382 89
imp 10383 89
imp 220 10384
imp 10385 89
spec 10370 193 1007
= 216 0
imp 10388 89
all 10389
imp 10390 89
spec 181 0 1007
spec 1362 1 1363
spec 1361 0 10393
mp 229 10394 1007
mp 10361 10395 1007
mp 10391 10392 10396
intro 10397
dne 10398
intro 10399
intro 10400
gen 10401
mp 10380 1007 10402
mp 102 10403 4469
intro 10404
mp 10383 10167 10405
intro 10406
mp 10386 10387 10407
intro 10408
mp 10372 10373 10409
= 8 561
imp 10411 89
all 10412
imp 10413 89
imp 10414 268
imp 229 10415
all 10416
imp 635 89
imp 10417 10418
imp 10419 89
imp 10420 89
imp 229 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
* 5 168
= 216 10427
imp 10428 89
all 10429
imp 10430 89
* 17 283
= 59 10432
imp 10433 89
all 10434
imp 10435 89
imp 10344 10436
imp 229 10437
all 10438
= 113 10427
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
imp 10439 10444
imp 10445 89
imp 10446 89
imp 10431 10447
imp 10448 89
spec 10424 9707 1007
spec 236 1 1007
spec 235 6 10451
mp 229 10452 1007
spec 220 5 1007
mp 1357 10453 10454
mp 10431 1007 10455
imp 10289 89
= 70 112
imp 10458 89
all 10459
imp 10460 89
= 70 148
imp 10462 89
all 10463
imp 10464 89
imp 10461 10465
spec 249 1 1007
spec 248 5 10467
spec 10466 168 10468
imp 363 416
imp 229 10470
spec 10471 1 1007
mp 229 10472 1007
spec 251 17 7723
spec 209 168 5207
mp 10344 10475 1007
mp 10457 10476 1007
mp 287 10474 10477
mp 264 10473 10478
mp 268 10469 10479
mp 10436 1007 10480
intro 10481
= 64 10427
spec 10434 5 1007
= 7848 10432
subst 1667 1 168 1007 1676
* 1 283
= 288 10487
spec 66 168 1007
spec 10488 5 10489
subst 10485 168 1 10486 10490
mp 10483 10484 10491
intro 10492
mp 10436 1007 10493
intro 10494
mp 10457 10482 10495
intro 10496
dne 10497
intro 10498
intro 10499
gen 10500
mp 10439 1007 10501
= 8 10427
imp 10503 89
all 10504
imp 10505 89
spec 2767 1 2768
spec 2937 9707 10507
mp 121 10508 1007
spec 259 1 1007
spec 258 6 10510
mp 1357 10511 10454
mp 10506 10509 10512
mp 10443 10502 10513
intro 10514
mp 10446 10456 10515
intro 10516
mp 10449 10450 10517
intro 10518
intro 10519
mp 121 1007 1007
intro 10521
intro 10522
mp 273 1007 10523
intro 10524
dne 10525
mp 121 10520 10526
intro 10527
mp 271 1007 1007
intro 10529
intro 10530
mp 273 1007 10531
intro 10532
dne 10533
mp 271 10528 10534
intro 10535
mp 274 1007 1007
intro 10537
intro 10538
mp 276 1007 10539
intro 10540
dne 10541
mp 274 10536 10542
intro 10543
mp 276 1007 3781
intro 10545
dne 10546
mp 229 10544 10547
intro 10548
mp 277 10549 1007
mp 10426 1007 10550
intro 10551
gen 10552
mp 279 1007 10553
intro 10554
dne 10555
intro 10556
gen 10557
mp 10357 10410 10558
gen 10559
mp 282 10340 10560
intro 10561
+ 5870 1
= 10563 69
imp 10564 89
all 10565
imp 10566 89
= 25 5870
imp 10568 89
all 10569
imp 10570 89
= 113 6710
imp 10572 89
all 10573
imp 10574 89
+ 6710 1
= 10576 5
imp 10577 89
all 10578
imp 10579 89
imp 10580 121
imp 10575 10581
spec 2938 5867 2940
spec 10582 59 10583
= 5 5867
spec 2944 5867 2945
= 1 5870
refl 5867
law 10588
subst 10587 5867 5 5893 10589
mp 10585 10586 10590
mp 10571 10584 10591
= 10576 148
imp 10593 89
all 10594
imp 10595 89
imp 229 10596
imp 2209 10597
= 147 838
imp 10599 89
all 10600
imp 10601 89
imp 108 10602
imp 5401 10603
all 10604
= 962 148
imp 10606 89
all 10607
imp 10608 89
imp 108 10609
imp 1936 10610
all 10611
all 10612
spec 157 5 1007
spec 10613 5 10614
spec 10605 51 10615
spec 10598 1 10616
mp 3011 10617 3052
mp 229 10618 1007
mp 10567 10592 10619
intro 10620
gen 10621
gen 10622
mp 260 10562 10623
intro 10624
+ 8462 1
= 10626 8460
imp 10627 89
all 10628
imp 10629 89
= 6588 18
imp 10631 89
all 10632
imp 10633 89
imp 10634 2935
all 10635
spec 166 5 1007
spec 10636 1 10637
spec 164 51 10638
= 169 8460
imp 10640 89
all 10641
imp 10642 89
= 10626 168
imp 10644 89
all 10645
imp 10646 89
+ 6872 1
= 10648 283
imp 10649 89
all 10650
imp 10651 89
= 10648 5
imp 10653 89
all 10654
imp 10655 89
imp 2110 10656
imp 10652 10657
+ 6046 1
= 10659 17
imp 10660 89
all 10661
imp 10662 89
= 10659 5
imp 10664 89
all 10665
imp 10666 89
imp 108 10667
imp 10663 10668
all 10669
spec 125 8460 1007
spec 10670 6 10671
spec 10658 8492 10672
= 8460 6
imp 8464 10656
spec 110 8460 1007
spec 10675 6 10676
subst 10289 6 6033 8481 10291
subst 8464 6033 6 10678 8461
mp 10674 10677 10679
mp 10647 10673 10680
= 7 8460
imp 10682 89
all 10683
imp 10684 89
imp 186 2110
imp 1953 10686
spec 2291 193 2292
spec 10687 8492 10688
mp 173 10689 1007
= 193 8492
imp 8491 186
spec 110 193 1007
spec 10692 8492 10693
subst 8495 8492 216 8494 8509
subst 8491 216 8492 10695 8511
mp 10691 10694 10696
mp 10685 10690 10697
mp 10643 10681 10698
mp 10630 10639 10699
intro 10700
gen 10701
gen 10702
mp 253 10625 10703
intro 10704
= 1421 348
imp 10706 89
all 10707
imp 10708 89
* 112 64
= 10710 69
spec 10707 64 1007
* 127 6521
= 10713 1
* 238 5
* 838 17
= 10716 7848
refl 10715
law 10718
subst 10717 238 17 1007 10719
= 1 10716
spec 7228 1 7229
spec 6755 5 10722
subst 10721 10715 10710 10723 10719
subst 10714 10715 69 10720 10724
mp 10711 10712 10725
intro 10726
mp 10709 1007 10727
intro 10728
gen 10729
mp 241 1007 10730
intro 10731
dne 10732
intro 10733
gen 10734
gen 10735
gen 10736
mp 250 10705 10737
intro 10738
+ 8020 1
= 10740 69
imp 10741 89
all 10742
imp 10743 89
= 216 8020
imp 10745 89
all 10746
imp 10747 89
= 10740 5
imp 10749 89
all 10750
imp 10751 89
imp 10752 229
imp 10748 10753
spec 1362 8020 1363
spec 10754 59 10755
= 51 8020
= 51 1
imp 10758 229
spec 110 51 1007
spec 10759 8020 10760
= 1 8020
refl 8020
law 10763
subst 10762 8020 51 8035 10764
mp 10757 10761 10765
mp 10748 10756 10766
= 10740 148
imp 10768 89
all 10769
imp 10770 89
imp 229 10771
imp 493 10772
= 2911 838
imp 10774 89
all 10775
imp 10776 89
imp 108 10777
imp 359 10778
all 10779
spec 3046 5 3047
spec 10780 51 10781
spec 10773 1 10782
mp 225 10783 1007
mp 229 10784 1007
mp 10744 10767 10785
intro 10786
intro 10787
gen 10788
gen 10789
mp 237 10739 10790
intro 10791
gen 1370
mp 221 10792 10793
intro 10794
spec 2291 1 2292
spec 7499 5 10796
spec 4196 1 4197
mp 108 10798 1007
mp 187 10799 1007
mp 186 10797 10800
mp 204 10801 1007
mp 2273 2274 10802
intro 10803
dne 10804
intro 10805
intro 10806
gen 10807
gen 10808
mp 215 10795 10809
intro 10810
mp 192 10022 1007
= 562 112
imp 10813 89
all 10814
imp 10815 89
spec 10814 1 1007
+ 561 5
= 10818 1
= 1 133
refl 135
law 10821
subst 10820 135 17 1007 10822
subst 923 17 135 10823 1381
= 10818 128
+ 51 3602
+ 112 193
+ 127 6
= 1 10828
= 10828 1
+ 112 216
+ 127 6033
= 10832 1
+ 51 113
+ 51 3401
= 10835 216
spec 1186 1 1187
refl 10834
law 10838
subst 10836 113 3602 10837 10839
+ 127 216
+ 51 128
= 10841 10842
spec 6281 51 6282
spec 10843 1 10844
subst 10833 10834 10826 10840 10845
= 10828 128
refl 10827
law 10848
subst 10847 193 216 8511 10849
subst 10830 10831 10826 10846 10850
subst 10829 10827 10826 10851 10849
+ 6665 1
+ 6016 5
= 10854 1
+ 6016 1
= 10856 10842
spec 7895 112 7896
spec 10857 1 10858
subst 10855 10834 10826 10840 10859
= 10818 13
refl 665
law 10862
subst 10861 283 6665 6890 10863
subst 10819 10853 10826 10860 10864
subst 10819 10826 10827 10852 10865
subst 10825 193 5 9260 10866
subst 10819 135 17 10824 10867
mp 7494 10817 10868
intro 10869
mp 10816 1007 10870
intro 10871
gen 10872
mp 196 10812 10873
intro 10874
dne 10875
mp 7497 1007 10876
intro 10877
= 112 113
= 1 6876
refl 8467
law 10881
subst 10880 8467 17 8881 10882
subst 10879 0 1 10025 10883
subst 1770 25 5 1007 10884
mp 37 1007 10885
intro 10886
dne 10887
mp 7497 1007 10888
intro 10889
mp 192 10878 10890
intro 10891
dne 10892
mp 7497 1007 10893
intro 10894
gen 10895
mp 107 1007 10896
intro 10897
dne 10898
intro 10899
intro 10900
gen 10901
gen 10902
mp 211 10811 10903
intro 10904
imp 186 89
= 8 168
imp 10907 89
all 10908
imp 10909 89
imp 10906 10910
all 10911
imp 206 10912
all 10913
imp 97 89
imp 10915 10361
all 10916
ind 206
mp 97 1007 1369
intro 10919
dne 10920
intro 10921
gen 10922
mp 10917 10918 10923
= 25 283
imp 10925 89
all 10926
imp 10927 89
spec 175 1 1007
spec 174 17 10929
imp 10418 363
spec 10931 1 1007
imp 635 1915
spec 175 17 1007
spec 10933 1 10934
mp 121 10935 1007
subst 1893 193 5 9260 10936
mp 7497 1007 10937
intro 10938
mp 272 10932 10939
mp 264 10930 10940
subst 10414 193 5 9260 10941
mp 10928 1007 10942
intro 10943
gen 10944
mp 196 10812 10945
intro 10946
dne 10947
mp 10910 1007 10948
intro 10949
spec 97 6 1007
subst 10344 0 1 10025 10951
mp 10910 1007 10952
intro 10953
mp 192 10950 10954
intro 10955
dne 10956
intro 10957
gen 10958
intro 10959
gen 10960
mp 10914 10924 10961
mp 207 10905 10962
intro 10963
= 193 0
imp 10965 89
= 6 193
imp 10967 89
all 10968
imp 10969 89
imp 10966 10970
imp 198 10971
all 10972
= 0 0
imp 10974 89
= 0 193
imp 10976 89
all 10977
imp 10978 89
imp 10975 10979
ind 198
mp 10974 1007 1610
intro 10982
dne 10983
intro 10984
mp 10980 10981 10985
= 193 193
spec 10968 1 1007
refl 193
law 10989
mp 10987 10988 10990
intro 10991
intro 10992
intro 10993
gen 10994
mp 10973 10986 10995
mp 199 10964 10996
intro 10997
mp 186 10797 1007
spec 110 1 1007
spec 109 5 11000
subst 4227 5 1 1007 4229
mp 1667 11001 11002
mp 204 10999 11003
mp 2273 2274 11004
intro 11005
intro 11006
gen 11007
gen 11008
mp 190 10998 11009
intro 11010
nz 1
law 11012
+ 5 193
= 11014 8465
+ 1 6
= 11016 8497
= 6 0
imp 11017 11018
+ 1 168
= 11020 13
= 168 5
imp 11021 11022
all 11023
spec 46 193 1007
spec 11024 0 11025
spec 11019 5 11026
+ 17 6
= 11028 1
= 1 8467
refl 8465
law 11031
subst 11030 8465 5 8471 11032
subst 8443 5 8465 11033 1007
+ 17 6033
= 11035 1
+ 17 216
= 11037 8453
spec 6124 51 6125
spec 11038 1 11039
subst 11036 7354 8440 8451 11040
= 11028 25
refl 11014
law 11043
subst 11042 193 216 8511 11044
subst 11029 7353 8440 11041 11045
subst 11029 8440 7 8486 11046
subst 11029 7 8465 11034 11047
mp 11015 11027 11048
mp 10965 11013 11049
mp 89 1007 11050
intro 11051
gen 11052
mp 179 1007 11053
intro 11054
dne 11055
intro 11056
gen 11057
mp 182 11011 11058
intro 11059
spec 1951 1 1007
+ 283 5
= 11062 193
= 1 135
refl 25
law 11065
subst 11064 25 5 1007 11066
subst 4227 5 25 11067 4229
= 11062 1
+ 51 42
s 25
s 135
= 1 11072
= 11072 1
+ 42 51
+ 5 112
+ 11076 51
= 11077 1
+ 1 8444
spec 7355 17 7357
+ 1 8462
+ 5 6872
= 11082 8
refl 11081
law 11084
subst 11083 8462 8444 8876 11085
+ 11076 1
= 11087 6122
spec 22 17 5816
spec 11088 51 11089
subst 11078 11081 11079 11086 11090
subst 11078 11079 11070 11080 11091
s 42
= 1 11077
+ 42 0
s 11095
+ 11076 0
s 11097
= 11098 193
add0 42
law 11100
refl 11096
law 11102
subst 11099 11095 42 11101 11103
addS 42 0
law 11105
subst 11078 11096 11093 11104 11106
refl 11075
law 11108
subst 11094 11075 11093 11107 11109
= 11072 193
spec 3603 1 3604
refl 11071
law 11113
subst 11111 25 42 11112 11114
subst 11074 11093 11075 11110 11115
subst 11074 11075 11070 11092 11116
subst 11073 11071 11070 11117 11114
+ 6665 5
= 11119 1
+ 51 135
= 11121 216
refl 8453
law 11123
subst 11122 25 42 11112 11124
= 10853 10834
spec 7895 17 7896
spec 11126 1 11127
subst 11120 8453 11070 11125 11128
= 11062 13
refl 169
law 11131
subst 11130 168 8444 8891 11132
subst 11069 8452 11070 11129 11133
subst 11069 11070 11071 11118 11134
subst 11063 25 5 11068 11135
mp 170 11061 11136
intro 11137
mp 1953 1007 11138
intro 11139
gen 11140
mp 107 1007 11141
intro 11142
dne 11143
intro 11144
gen 11145
gen 11146
mp 176 11060 11147
intro 11148
spec 130 1 1007
+ 113 5
= 11151 18
= 6588 113
= 3401 112
imp 11153 11154
= 3252 8
= 3251 5
imp 11156 11157
all 11158
spec 40 113 1007
spec 11159 17 11160
spec 11155 5 11161
+ 3401 17
= 11163 1
+ 1 11076
+ 133 5
= 1 11166
= 11166 1
+ 17 127
+ 11169 5
= 11170 1
+ 5 3602
spec 32 112 6140
+ 17 3401
= 11174 25
refl 6122
law 11176
subst 11175 113 3602 10837 11177
+ 11169 1
+ 17 128
= 11179 11180
spec 5773 112 5774
spec 11181 1 11182
subst 11171 6122 11172 11178 11183
subst 11171 11172 11165 11173 11184
= 11166 13
spec 1186 5 1187
refl 159
law 11188
subst 11186 135 11076 11187 11189
subst 11168 11087 11165 11185 11190
subst 11167 159 11165 11191 11189
+ 3602 5
+ 5 127
+ 11194 17
= 11195 1
+ 1 135
+ 5 133
= 11198 8
refl 11197
law 11200
subst 11199 135 11076 11187 11201
+ 11194 1
= 11203 6290
spec 22 112 5816
spec 11204 5 11205
subst 11196 11197 11165 11202 11206
= 11163 42
refl 11151
law 11209
subst 11208 113 3602 10837 11210
subst 11164 11193 11165 11207 11211
subst 11164 11165 159 11192 11212
subst 11164 159 18 1007 11213
mp 11152 11162 11214
mp 114 11150 11215
intro 11216
mp 132 1007 11217
intro 11218
gen 11219
mp 162 1007 11220
intro 11221
dne 11222
intro 11223
gen 11224
gen 11225
gen 11226
mp 167 11149 11227
intro 11228
= 1016 146
imp 11230 89
all 11231
imp 11232 89
= 1151 963
imp 11234 89
all 11235
imp 11236 89
+ 6497 1421
+ 963 11238
= 11239 146
spec 11235 11238 1007
+ 1180 64
+ 1040 11242
= 11243 2111
= 1 5657
refl 475
law 11246
subst 11245 475 127 1007 11247
subst 2076 127 475 11248 2078
* 5657 5
+ 1180 11250
+ 1040 11251
* 5657 1
= 11252 11253
= 1 3401
refl 113
law 11256
subst 11255 113 17 1007 11257
subst 923 17 113 11258 1381
= 11252 1
+ 6497 6636
+ 1190 11261
+ 64 11262
* 475 113
* 5657 3401
= 1 11265
= 11265 1
+ 5 364
* 11268 3602
+ 17 512
* 11270 11194
= 11271 1
+ 64 6497
+ 1190 6636
+ 11273 11274
+ 6521 1180
* 127 512
+ 5716 11277
+ 11276 11278
= 11279 1
+ 6497 11274
+ 64 11281
+ 1180 11278
+ 6521 11283
= 11284 6539
+ 1180 5743
+ 5716 7880
= 11286 11287
spec 8935 1190 8936
spec 11288 6636 11289
refl 11282
law 11291
subst 11285 11281 11262 11290 11292
+ 11276 1
+ 6521 7880
= 11294 11295
spec 6656 6497 6657
spec 11296 11274 11297
subst 11280 11282 11263 11293 11298
* 5 3602
* 364 3602
+ 11300 11301
* 17 11194
* 512 11194
+ 11303 11304
= 11305 1
+ 11273 11301
+ 11276 11304
= 11308 11294
= 11304 1
+ 979 963
+ 1054 1040
= 11312 1
+ 1190 963
+ 5716 1040
= 11315 5743
spec 6354 112 6355
refl 11314
law 11318
subst 11316 963 6636 11317 11319
+ 1 1040
= 11312 11321
refl 11311
law 11323
subst 11322 979 1190 6356 11324
subst 11313 11314 11274 11320 11325
* 512 8
+ 1054 1225
= 11327 11328
* 519 8
+ 1095 1259
= 11330 11331
all 11332
spec 74 364 1007
spec 11333 1 11334
spec 11329 112 11335
subst 11310 11311 11274 11326 11336
refl 11307
law 11338
subst 11309 11301 11274 11337 11339
+ 1 11304
= 11305 11341
= 11303 1
+ 59 6497
+ 69 1180
= 11345 8755
refl 11344
law 11347
subst 11346 59 64 7940 11348
spec 5884 1 5885
spec 72 112 11350
subst 11343 11344 11273 11349 11351
refl 11302
law 11353
subst 11342 11300 11273 11352 11354
subst 11306 11307 11275 11340 11355
* 11270 1
+ 70 1225
= 11357 11358
* 135 1
+ 238 59
= 11360 11361
all 11362
spec 80 5 1007
spec 11363 364 11364
spec 11359 3602 11365
subst 11272 11302 11275 11356 11366
subst 11272 11275 11263 11299 11367
* 11268 113
* 11270 3401
= 11370 11357
refl 11369
law 11372
subst 11371 113 3602 10837 11373
* 1 3401
= 11265 11375
spec 5978 5 5979
refl 11264
law 11378
subst 11376 475 11268 11377 11379
subst 11267 11369 11269 11374 11380
subst 11267 11269 11263 11368 11381
subst 11266 11264 11263 11382 11379
+ 1190 6497
+ 64 11384
+ 6636 11385
+ 5716 1180
+ 6521 11387
+ 11277 11388
= 11389 1
+ 6636 11384
+ 64 11391
+ 11277 11387
+ 6521 11393
= 11394 6539
= 11393 1
+ 6636 6497
+ 1190 11397
+ 11277 1180
+ 5716 11399
= 11400 5743
+ 11277 1
+ 1 11277
= 11402 11403
spec 15 6636 1007
spec 11404 6497 11405
refl 11398
law 11407
subst 11401 11397 11261 11406 11408
+ 11277 5743
+ 5716 11402
= 11410 11411
* 364 519
+ 11413 8
+ 11413 1
+ 5 11415
= 11414 11416
all 11417
spec 34 6636 1007
spec 11418 1190 11419
spec 11412 6497 11420
subst 11396 11398 11262 11409 11421
refl 11392
law 11423
subst 11395 11391 11262 11422 11424
+ 11277 6539
+ 6521 11402
= 11426 11427
spec 11418 64 11419
spec 11428 11384 11429
subst 11390 11392 11263 11425 11430
* 475 1
+ 6497 11432
+ 6636 11433
+ 11277 11251
= 11435 11402
= 11251 1
+ 64 1190
+ 6497 11438
+ 6521 5716
+ 1180 11440
= 11441 1
+ 6497 1190
+ 64 11443
+ 1180 5716
+ 6521 11445
= 11446 6539
spec 8756 1190 8757
refl 11444
law 11449
subst 11447 11443 11384 11448 11450
+ 1180 6539
= 11452 11295
spec 8935 64 8936
spec 11453 1190 11454
subst 11442 11444 11385 11451 11455
= 11251 7880
= 11250 1
* 11268 1
* 11270 5
= 11460 1
+ 59 979
+ 69 1054
= 11463 1
+ 64 979
+ 6521 1054
= 11466 6539
refl 11465
law 11468
subst 11467 979 1190 6356 11469
= 11463 6360
refl 11462
law 11472
subst 11471 59 64 7940 11473
subst 11464 11465 11438 11470 11474
spec 11359 1 11365
subst 11461 11462 11438 11475 11476
= 11250 64
refl 11432
law 11479
subst 11478 475 11268 11377 11480
subst 11458 11459 11438 11477 11481
refl 11433
law 11483
subst 11457 11432 11438 11482 11484
subst 11437 11439 11385 11456 11485
refl 11434
law 11487
subst 11436 11433 11385 11486 11488
+ 1 11251
= 11252 11490
+ 963 11433
refl 11492
law 11493
subst 11491 963 6636 11317 11494
subst 11260 11434 11386 11489 11495
subst 11260 11386 11263 11431 11496
subst 11260 11263 11264 11383 11497
subst 11254 113 17 11259 11498
subst 11244 475 127 11249 11499
mp 11240 11241 11500
intro 11501
mp 11237 1007 11502
intro 11503
gen 11504
mp 116 1007 11505
intro 11506
dne 11507
mp 11233 1007 11508
intro 11509
gen 11510
mp 131 1007 11511
intro 11512
dne 11513
intro 11514
intro 11515
gen 11516
gen 11517
gen 11518
gen 11519
mp 158 11229 11520
intro 11521
+ 364 112
+ 11523 1
= 11524 133
imp 11525 89
all 11526
imp 11527 89
+ 512 127
+ 11529 1
= 11530 11523
imp 11531 89
all 11532
imp 11533 89
+ 11523 8
= 11535 133
spec 11532 8 1007
+ 11529 18
= 11538 3602
+ 5657 1
= 11538 11540
= 11538 1
+ 112 364
+ 5 11543
+ 1 11544
+ 475 113
+ 5657 3401
= 1 11547
= 11547 1
+ 11268 3602
+ 11270 11194
= 11551 1
+ 1 11543
+ 5 11553
spec 32 11543 6140
+ 364 3602
+ 5 11556
+ 512 11194
+ 17 11558
= 11559 25
= 11558 1
+ 1 11523
+ 5 11529
= 11563 8
spec 5978 112 5979
refl 11562
law 11566
subst 11564 11523 11543 11565 11567
+ 512 8
+ 5 1937
= 11569 11570
+ 519 8
+ 5 2847
= 11572 11573
all 11574
spec 34 364 1007
spec 11575 1 11576
spec 11571 112 11577
subst 11561 11562 11553 11568 11578
refl 11557
law 11580
subst 11560 11556 11553 11579 11581
+ 11270 1
+ 17 1937
= 11583 11584
spec 5773 364 5774
spec 11585 3602 11586
subst 11552 11557 11554 11582 11587
subst 11552 11554 11545 11555 11588
+ 11268 113
+ 11270 3401
= 11591 11583
refl 11590
law 11593
subst 11592 113 3602 10837 11594
+ 1 3401
= 11547 11596
refl 11546
law 11598
subst 11597 475 11268 11377 11599
subst 11549 11590 11550 11595 11600
subst 11549 11550 11545 11589 11601
subst 11548 11546 11545 11602 11599
+ 11543 13
+ 127 512
+ 11605 5825
= 11606 1
+ 1 11268
+ 112 11608
+ 5 11270
+ 127 11610
= 11611 1
+ 112 11268
+ 1 11613
+ 127 11270
+ 5 11615
= 11616 8
+ 127 25
= 11618 11180
spec 6281 5 6282
spec 11619 364 11620
refl 11614
law 11622
subst 11617 11613 11544 11621 11623
spec 6291 11268 6292
subst 11612 11614 11545 11624 11625
+ 364 13
+ 112 11627
+ 512 5825
+ 127 11629
= 11630 128
= 11629 1
+ 1 475
+ 5 5657
= 11634 8
refl 11633
law 11636
subst 11635 475 11268 11377 11637
spec 11571 5 11577
subst 11632 11633 11608 11638 11639
refl 11628
law 11641
subst 11631 11627 11608 11640 11642
+ 11605 1
+ 127 1937
= 11644 11645
+ 475 1
= 11647 6278
all 11648
spec 23 112 1007
spec 11649 364 11650
spec 11646 13 11651
subst 11607 11628 11609 11643 11652
subst 11607 11609 11545 11626 11653
+ 11543 8
+ 11605 18
= 11656 11644
refl 11655
law 11658
subst 11657 8 13 6082 11659
+ 1 18
= 11538 11661
refl 11535
law 11663
subst 11662 11523 11543 11565 11664
subst 11542 11655 11604 11660 11665
subst 11542 11604 11545 11654 11666
subst 11542 11545 11546 11603 11667
subst 11541 113 17 11259 11668
subst 11539 475 127 11249 11669
mp 11536 11537 11670
intro 11671
mp 11534 1007 11672
intro 11673
gen 11674
mp 116 1007 11675
intro 11676
dne 11677
mp 11528 1007 11678
intro 11679
gen 11680
mp 131 1007 11681
intro 11682
dne 11683
intro 11684
intro 11685
gen 11686
gen 11687
gen 11688
gen 11689
mp 145 11522 11690
intro 11691
= 6289 17
spec 1934 8 1007
+ 364 18
= 11695 1
= 11695 13
= 1 3251
subst 11698 3401 112 1007 3408
refl 112
law 11700
subst 7682 112 3401 11699 11701
+ 1 11194
+ 3251 5
= 1 11704
= 11704 1
+ 3599 5
= 11707 1
+ 5 1185
spec 32 127 6140
+ 17 475
= 11711 25
spec 6047 1 6048
refl 6290
law 11714
subst 11712 128 1185 11713 11715
+ 3599 1
+ 17 1932
= 11717 11718
spec 5773 127 5774
spec 11719 1 11720
subst 11708 6290 11709 11716 11721
subst 11708 11709 11703 11710 11722
= 11704 13
spec 6047 5 6048
refl 6588
law 11726
subst 11724 3401 11194 11725 11727
subst 11706 11203 11703 11723 11728
subst 11705 6588 11703 11729 11727
+ 127 13
+ 364 5825
= 11732 1
+ 5 3251
= 11734 8
refl 11596
law 11736
subst 11735 3401 11194 11725 11737
all 11571
spec 34 127 1007
spec 11739 1 11740
spec 6280 5 11741
subst 11733 11596 11703 11738 11742
= 11695 1932
refl 6289
law 11745
subst 11744 8 13 6082 11746
subst 11696 11731 11703 11743 11747
subst 11696 11703 6588 11730 11748
subst 11697 3401 112 11702 11749
subst 11696 113 17 11259 11750
mp 11693 11694 11751
intro 11752
mp 1936 1007 11753
intro 11754
gen 11755
mp 116 1007 11756
intro 11757
dne 11758
mp 2935 1007 11759
intro 11760
gen 11761
mp 116 1007 11762
intro 11763
dne 11764
intro 11765
intro 11766
gen 11767
gen 11768
gen 11769
mp 126 11692 11770
intro 11771
= 8465 1
spec 106 0 1007
= 8467 1
subst 11775 5 1 1007 8471
mp 11773 11774 11776
intro 11777
intro 11778
gen 11779
gen 11780
mp 111 11772 11781
intro 11782
= 8492 193
spec 100 51 1007
= 1 6
subst 11786 193 216 8511 10990
subst 8496 216 193 11787 8494
mp 11784 11785 11788
intro 11789
gen 11790
mp 103 11783 11791
intro 11792
spec 95 1 1007
spec 3 1 1007
mp 3 11794 11795
intro 11796
gen 11797
mp 98 11793 11798
intro 11799
= 8497 1
spec 90 0 1007
mp 11801 11802 8501
intro 11803
gen 11804
mp 93 11800 11805
intro 11806
* 69 193
* 5 193
* 17 11809
= 11808 11810
imp 84 11811
all 11812
* 59 0
* 1 0
* 5 11815
= 11814 11816
ind 84
* 69 0
= 11819 1
* 5 0
* 17 0
= 11822 70
= 1 11821
mul0 1
law 11825
refl 11815
law 11827
subst 11824 11815 0 11826 11828
refl 11821
law 11830
subst 11823 0 11815 11829 11831
= 1 11822
mul0 5
law 11834
subst 11833 11821 0 11835 11831
subst 1349 11821 11816 11832 11836
mul0 59
law 11838
subst 11820 0 11816 11837 11839
mp 11817 11818 11840
* 348 6
= 11842 1
+ 82 69
* 348 5
+ 11845 348
= 11846 1
+ 83 69
+ 9183 348
= 11849 1
+ 59 5
* 17 11851
+ 69 17
* 112 11853
= 11854 238
* 17 6
= 1 11856
mulS 5 1
law 11858
refl 11809
law 11860
subst 11857 11809 11851 11859 11861
refl 11852
law 11863
subst 11855 11851 11809 11862 11864
= 1 11854
* 112 895
+ 9183 238
= 11867 11868
spec 6723 59 6724
spec 11869 5 11870
subst 11866 11852 11848 11871 11864
subst 11850 11852 11810 11865 11872
= 11846 8245
refl 11844
law 11875
subst 11874 82 83 1007 11876
subst 11847 11848 11810 11873 11877
mulS 69 1
law 11879
subst 11843 11844 11810 11878 11880
intro 11881
gen 11882
mp 11813 11841 11883
gen 11884
gen 11885
mp 87 11807 11886
intro 11887
+ 112 17
* 11889 5
= 11890 1
* 1 18
* 5 11889
= 11893 1
+ 7848 64
+ 6497 6521
= 11896 1
+ 70 64
+ 148 6521
= 11899 877
spec 66 1 1007
spec 65 5 11901
refl 11898
law 11903
subst 11900 64 59 11902 11904
+ 1 6521
= 11896 11906
spec 65 17 11901
refl 11895
law 11909
subst 11907 7848 70 11908 11910
subst 11897 11898 77 11905 11911
* 5 113
+ 6497 59
= 11913 11914
spec 73 17 5921
spec 11915 5 11916
subst 11894 11895 77 11912 11917
* 11889 1
* 1 11889
= 11919 11920
spec 66 18 1007
spec 11921 1 11922
subst 11891 11892 77 11918 11923
gen 11924
gen 11925
gen 11926
mp 81 11888 11927
intro 11928
* 17 11014
* 17 193
+ 69 11931
= 11930 11932
imp 72 11933
all 11934
* 5 8497
+ 59 11821
= 11936 11937
ind 72
* 17 8465
= 11940 1
= 69 1
+ 59 0
+ 69 0
= 11944 895
refl 11943
law 11946
subst 11945 0 11821 11836 11947
= 1 11944
add0 59
law 11950
subst 11949 11943 59 11951 11947
subst 11942 11943 11937 11948 11952
= 11940 70
refl 11936
law 11955
subst 11954 8497 1 8501 11956
subst 11941 59 11937 11953 11957
mp 11938 11939 11958
* 112 11028
= 11960 1
* 17 9
s 18
* 112 11963
= 11964 1
+ 68 17
* 112 18
+ 11967 112
= 11968 1
+ 71 17
+ 348 148
+ 11971 112
= 11972 1
+ 70 17
+ 69 11974
+ 148 112
+ 348 11976
= 11977 864
* 112 6
= 1 11979
mulS 17 1
law 11981
refl 11931
law 11983
subst 11980 11931 11974 11982 11984
refl 11975
law 11986
subst 11978 11974 11931 11985 11987
+ 11971 1
+ 348 877
= 11989 11990
+ 1739 1
+ 828 8
= 11992 11993
all 11994
spec 23 69 1007
spec 11995 70 11996
spec 11991 17 11997
subst 11973 11975 11932 11988 11998
= 11968 3602
refl 11966
law 12001
subst 12000 68 71 1007 12002
subst 11969 11970 11932 11999 12003
mulS 17 8
law 12005
subst 11965 11966 11932 12004 12006
= 11960 238
addS 5 1
law 12009
refl 11930
law 12011
subst 12008 11014 9 12010 12012
subst 11961 11962 11932 12007 12013
intro 12014
gen 12015
mp 11935 11959 12016
gen 12017
gen 12018
mp 75 11929 12019
intro 12020
= 11809 10045
imp 65 12022
all 12023
= 11815 48
ind 65
= 11821 1
* 0 5
= 1 12028
spec 49 1 1007
refl 48
law 12031
subst 12029 48 0 12030 12032
subst 12027 0 48 12033 11826
mp 12025 12026 12034
= 11856 1
= 11853 1
+ 64 5
* 6 17
= 1 12039
spec 62 1 1007
spec 61 5 12041
refl 10045
law 12043
subst 12040 10045 12038 12042 12044
= 11853 42
refl 11851
law 12047
subst 12046 59 64 1007 12048
subst 12037 12038 10045 12045 12049
subst 12036 11851 10045 12050 11859
intro 12051
gen 12052
mp 12024 12035 12053
gen 12054
mp 67 12021 12055
intro 12056
* 6 193
+ 11809 193
= 12058 12059
imp 61 12060
all 12061
+ 11815 0
= 10168 12063
ind 61
= 10172 1
+ 11821 0
= 1 12067
add0 11815
law 12069
refl 12063
law 12071
subst 12068 12063 11815 12070 12072
subst 1349 11815 12063 12073 11829
subst 12066 0 12063 12074 10176
mp 12064 12065 12075
* 168 6
= 12077 1
+ 1966 168
= 12079 1
+ 60 6
+ 69 5
+ 12082 168
= 12083 1
+ 60 5
s 12085
+ 12082 17
s 12087
= 12088 1
+ 11851 1
s 12090
+ 11853 5
s 12092
= 12093 1
+ 11851 193
+ 11853 6
= 12096 11016
refl 12095
law 12098
subst 12097 11851 11809 11862 12099
= 1 12096
addS 11851 1
law 12102
subst 12101 12095 12091 12103 12099
subst 12094 12095 12059 12100 12104
= 12088 193
+ 12082 1
+ 895 5
= 12107 12108
+ 445 1
+ 864 5
= 12110 12111
all 12112
spec 29 59 1007
spec 12113 1 12114
spec 12109 5 12115
refl 12086
law 12117
subst 12106 12085 12090 12116 12118
subst 12089 12091 12059 12105 12119
addS 60 5
law 12121
subst 12084 12086 12059 12120 12122
= 12079 11020
subst 12124 58 60 1007 10298
subst 12080 12081 12059 12123 12125
mulS 6 1
law 12127
subst 12078 10296 12059 12126 12128
intro 12129
gen 12130
mp 12062 12076 12131
gen 12132
mp 63 12057 12133
intro 12134
* 51 193
= 12136 193
imp 56 12137
all 12138
* 51 0
= 12140 0
ind 56
mul0 51
law 12143
mp 12141 12142 12144
* 51 6
= 12146 1
+ 55 51
+ 2939 51
= 12149 1
+ 55 0
s 12151
+ 2939 0
s 12153
= 12154 1
s 55
s 2939
= 12157 193
refl 12156
law 12159
subst 12158 55 1 1007 12160
= 12154 193
add0 55
law 12163
refl 12152
law 12165
subst 12162 12151 55 12164 12166
subst 12155 12156 193 12161 12167
addS 55 0
law 12169
subst 12150 12152 193 12168 12170
mulS 51 1
law 12172
subst 12147 12148 193 12171 12173
intro 12174
gen 12175
mp 12139 12145 12176
mp 57 12135 12177
intro 12178
= 5867 1
+ 11815 1
+ 11821 5
= 12182 1
= 12182 13
refl 12181
law 12185
subst 12184 11815 0 11826 12186
subst 12183 2 1 11795 12187
mulS 1 0
law 12189
subst 12180 12181 1 12188 12190
gen 12191
mp 54 12179 12192
intro 12193
* 0 193
= 12195 0
imp 49 12196
all 12197
* 0 0
= 12199 0
ind 49
mul0 0
law 12202
mp 12200 12201 12203
* 0 6
= 12205 1
+ 48 0
+ 12028 0
= 12208 1
add0 48
law 12210
subst 12209 48 0 1007 12211
mulS 0 1
law 12213
subst 12206 12207 0 12212 12214
intro 12215
gen 12216
mp 12198 12204 12217
mp 50 12194 12218
intro 12219
= 113 25
imp 12221 1430
= 128 8
imp 12223 1498
all 12224
spec 40 17 1007
spec 12225 5 12226
spec 12222 1 12227
= 135 1
= 11076 1
spec 14 5 8493
subst 12230 13 8 12231 1007
subst 12229 42 8 12232 11112
mp 36 12228 12233
intro 12234
gen 12235
gen 12236
gen 12237
mp 47 12220 12238
intro 12239
+ 17 193
= 12241 11014
imp 12242 37
imp 38 12243
all 12244
= 8465 8497
imp 12246 104
ind 38
subst 11775 8497 1 8501 1007
subst 845 8465 1 12249 11033
intro 12250
mp 12247 12248 12251
= 11071 9
inj 25 8
law 12254
+ 112 6
= 12256 1
subst 12257 11014 9 12010 1007
= 1 12256
addS 17 1
law 12260
refl 12241
law 12262
subst 12259 12241 11071 12261 12263
subst 11074 12241 9 12258 12264
mp 12253 12255 12265
mp 36 1007 12266
intro 12267
intro 12268
gen 12269
mp 12245 12252 12270
gen 12271
gen 12272
mp 41 12240 12273
intro 12274
+ 112 18
= 12276 1
+ 11889 5
= 12278 1
+ 5825 1
+ 17 112
+ 12281 1
= 12282 6566
spec 5773 17 5774
spec 12283 1 12284
= 12278 13
spec 3603 5 3604
refl 19
law 12288
subst 12286 18 5825 12287 12289
subst 12279 12280 31 12285 12290
= 1 12278
+ 11889 1
= 12293 6565
spec 6590 5 6591
spec 12294 1 12295
subst 12292 19 20 12296 12289
subst 12277 19 31 12291 12297
gen 12298
gen 12299
gen 12300
mp 35 12275 12301
intro 12302
+ 17 13
+ 135 17
= 1 12305
spec 6590 1 6591
spec 5772 5 12307
refl 26
law 12309
subst 12306 26 12304 12308 12310
= 12276 113
refl 20
law 12313
subst 12312 8 13 6082 12314
subst 12277 12304 26 12311 12315
subst 12279 20 26 12316 12296
gen 12317
gen 12318
gen 12319
mp 30 12303 12320
intro 12321
+ 18 193
+ 17 11014
= 12323 12324
imp 21 12325
all 12326
+ 8 0
+ 5 8497
= 12328 12329
ind 21
+ 18 0
= 12332 1
= 18 25
= 1 8465
refl 8497
law 12336
subst 12335 8497 1 8501 12337
refl 8
law 12339
subst 12334 1 8497 12338 12340
add0 8
law 12342
subst 12333 8 12329 12341 12343
mp 12330 12331 12344
+ 11889 6
= 12346 1
s 19
s 12278
= 12349 1
s 20
s 12276
= 12352 1
+ 17 9
+ 112 11963
= 12355 113
= 1 11028
subst 12357 11014 9 12010 11044
refl 12354
law 12359
subst 12356 9 11014 12358 12360
= 1 12355
addS 17 8
law 12363
subst 12362 12354 12351 12364 12360
subst 12353 12354 12324 12361 12365
= 12349 193
refl 12348
law 12368
subst 12367 19 20 1007 12369
subst 12350 12351 12324 12366 12370
addS 18 1
law 12372
subst 12347 12348 12324 12371 12373
intro 12374
gen 12375
mp 12327 12345 12376
gen 12377
gen 12378
mp 24 12322 12379
intro 12380
= 11014 8435
imp 14 12382
all 12383
= 8497 2
ind 14
+ 0 5
= 1 12387
refl 2
law 12389
subst 12388 2 1 11795 12390
subst 11773 1 2 12391 8501
mp 12385 12386 12392
= 11963 1
s 13
= 1 8438
spec 11 1 1007
spec 10 5 12397
subst 12396 8435 12395 12398 8513
= 11963 193
refl 9
law 12401
subst 12400 8 13 1007 12402
subst 12394 12395 8435 12399 12403
subst 11029 9 8435 12404 12010
intro 12405
gen 12406
mp 12384 12393 12407
gen 12408
mp 16 12381 12409
intro 12410
+ 6 193
s 11014
= 12412 12413
imp 10 12414
all 12415
+ 193 0
= 12417 8498
ind 10
+ 6 0
= 12420 1
subst 10967 1 8497 12338 10990
add0 193
law 12423
subst 12421 193 8498 12422 12424
mp 12418 12419 12425
+ 168 6
= 12427 1
s 7
s 8441
= 12430 1
s 9
s 11963
= 12433 193
refl 12432
law 12435
subst 12434 9 11014 12358 12436
= 12430 193
refl 12429
law 12439
subst 12438 7 9 1007 12440
subst 12431 12432 12413 12437 12441
addS 6 1
law 12443
subst 12428 12429 12413 12442 12444
intro 12445
gen 12446
mp 12416 12426 12447
gen 12448
mp 12 12411 12449
intro 12450
+ 0 193
= 12452 193
imp 3 12453
all 12454
+ 0 0
= 12456 0
ind 3
add0 0
law 12459
mp 12457 12458 12460
+ 0 6
= 12462 1
s 2
s 12387
= 12465 193
refl 12464
law 12467
subst 12466 2 1 1007 12468
addS 0 1
law 12470
subst 12463 12464 193 12469 12471
intro 12472
gen 12473
mp 12455 12461 12474
mp 4 12451 12475"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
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
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 + (n5 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 + (n5 * n8)))) → False)) → False) → False)) → False))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((n8 + n9) = n6) → False)) → False)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((((n0 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n3) + n5) = (n1 + (n0 * n2))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = (n1 + (n0 * n2)))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n4) = (n1 + (n0 * n2))) → False)) → False) → False)) → False)) → False)) → False) → (((n3 = n2) → ((n4 = n1) → False)) → False))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 + (n5 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 + (n5 * n8)))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (∃ n9 : Nat, ((n8 + n9) = n6))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((((n0 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n3) + n5) = (n1 + (n0 * n2))))))) → ((((n0 = 0) → (n4 = (n1 + (n0 * n2)))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n4) = (n1 + (n0 * n2))))))) → ((n3 = n2) ∧ (n4 = n1)))))))))))) :=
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
