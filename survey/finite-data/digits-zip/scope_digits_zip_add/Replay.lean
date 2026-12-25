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
v n10
* 83 85
s 86
= 84 87
imp 88 10
all 89
imp 90 10
v n11
* 2 87
+ 93 82
= 92 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 91 99
imp 100 10
* 83 40
s 102
= 84 103
imp 104 10
all 105
imp 106 10
v n9
* 2 103
+ 109 82
= 108 110
imp 111 10
all 112
imp 113 10
imp 114 10
imp 107 115
imp 116 10
* 83 26
s 118
= 84 119
imp 120 10
all 121
imp 122 10
* 2 119
+ 124 82
= 33 125
imp 126 10
all 127
imp 128 10
imp 129 10
imp 123 130
imp 131 10
v n5
s 133
* 134 85
s 135
= 3 136
imp 137 10
all 138
imp 139 10
* 2 136
+ 141 0
= 92 142
imp 143 10
all 144
imp 145 10
imp 146 10
imp 140 147
imp 148 10
* 134 40
s 150
= 25 151
imp 152 10
all 153
imp 154 10
* 2 151
+ 156 14
= 108 157
imp 158 10
all 159
imp 160 10
imp 161 10
imp 155 162
imp 163 10
* 134 26
s 165
= 32 166
imp 167 10
all 168
imp 169 10
* 2 166
+ 171 6
= 33 172
imp 173 10
all 174
imp 175 10
imp 176 10
imp 170 177
imp 178 10
+ 5 2
= 180 108
imp 181 10
all 182
imp 183 10
v n14
* 5 185
s 186
= 3 187
imp 188 10
all 189
imp 190 10
v n15
* 2 187
+ 193 0
= 192 194
imp 195 10
all 196
imp 197 10
imp 198 10
imp 191 199
imp 200 10
v n12
* 5 202
s 203
= 25 204
imp 205 10
all 206
imp 207 10
v n13
* 2 204
+ 210 14
= 209 211
imp 212 10
all 213
imp 214 10
imp 215 10
imp 208 216
imp 217 10
* 5 85
s 219
= 32 220
imp 221 10
all 222
imp 223 10
* 2 220
+ 225 6
= 92 226
imp 227 10
all 228
imp 229 10
imp 230 10
imp 224 231
imp 232 10
* 85 133
+ 14 234
s 235
+ 236 2
s 26
s 238
v n16
* 239 240
s 241
= 237 242
imp 243 10
all 244
imp 245 10
v n17
* 2 242
+ 248 235
= 247 249
imp 250 10
all 251
imp 252 10
imp 253 10
imp 246 254
imp 255 10
* 85 4
+ 6 257
s 258
+ 259 2
* 239 185
s 261
= 260 262
imp 263 10
all 264
imp 265 10
* 2 262
+ 267 258
= 192 268
imp 269 10
all 270
imp 271 10
imp 272 10
imp 266 273
imp 274 10
+ 14 6
* 85 0
+ 276 277
s 278
+ 279 2
* 239 202
s 281
= 280 282
imp 283 10
all 284
imp 285 10
* 2 282
+ 287 278
= 209 288
imp 289 10
all 290
imp 291 10
imp 292 10
imp 286 293
imp 294 10
imp 295 10
imp 275 296
imp 297 10
imp 298 10
imp 256 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 304 10
all 305
imp 306 10
imp 233 307
imp 218 308
imp 201 309
imp 184 310
all 311
all 312
all 313
all 314
= 276 2
imp 315 316
imp 179 317
imp 164 318
imp 149 319
imp 132 320
imp 117 321
imp 101 322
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
imp 334 10
imp 81 335
imp 336 10"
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
v n10
* 51 717
s 718
= 216 719
imp 720 89
all 721
imp 722 89
v n11
* 1 719
+ 725 0
= 724 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 723 731
imp 732 89
* 51 690
s 734
= 216 735
imp 736 89
all 737
imp 738 89
v n9
* 1 735
+ 741 0
= 740 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 739 747
imp 748 89
* 51 512
s 750
= 216 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 0
= 519 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
* 563 717
s 765
= 665 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 112
= 724 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
* 563 690
s 780
= 169 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 17
= 740 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
* 563 512
s 795
= 7 796
imp 797 89
all 798
imp 799 89
* 1 796
+ 801 5
= 519 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 800 807
imp 808 89
= 562 740
imp 810 89
all 811
imp 812 89
v n14
* 561 814
s 815
= 665 816
imp 817 89
all 818
imp 819 89
v n15
* 1 816
+ 822 112
= 821 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 820 828
imp 829 89
v n12
* 561 831
s 832
= 169 833
imp 834 89
all 835
imp 836 89
v n13
* 1 833
+ 839 17
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
* 561 717
s 848
= 7 849
imp 850 89
all 851
imp 852 89
* 1 849
+ 854 5
= 724 855
imp 856 89
all 857
imp 858 89
imp 859 89
imp 853 860
imp 861 89
* 717 364
+ 17 863
s 864
+ 865 1
s 512
s 867
v n16
* 868 869
s 870
= 866 871
imp 872 89
all 873
imp 874 89
v n17
* 1 871
+ 877 864
= 876 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 875 883
imp 884 89
* 717 127
+ 5 886
s 887
+ 888 1
* 868 814
s 890
= 889 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 887
= 821 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
* 717 112
+ 18 905
s 906
+ 907 1
* 868 831
s 909
= 908 910
imp 911 89
all 912
imp 913 89
* 1 910
+ 915 906
= 838 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 914 921
imp 922 89
imp 923 89
imp 904 924
imp 925 89
imp 926 89
imp 885 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 862 935
imp 847 936
imp 830 937
imp 813 938
all 939
all 940
all 941
all 942
= 18 1
imp 943 944
imp 809 945
imp 794 946
imp 779 947
imp 764 948
imp 749 949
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
hyp
mp 716 963 963
mp 962 964 963
intro 965
intro 966
= 8 512
imp 968 89
all 969
imp 970 89
imp 862 944
imp 847 972
imp 830 973
all 974
all 975
all 976
imp 971 977
all 978
* 867 724
s 980
= 562 981
imp 982 89
all 983
imp 984 89
* 1 981
+ 986 127
= 831 987
imp 988 89
all 989
imp 990 89
imp 991 89
imp 985 992
imp 993 89
* 867 740
s 995
= 665 996
imp 997 89
all 998
imp 999 89
* 1 996
+ 1001 112
= 717 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1000 1007
imp 1008 89
* 867 519
s 1010
= 7 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 5
= 690 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
+ 112 17
= 1025 1
imp 1024 1026
imp 1009 1027
imp 994 1028
+ 563 1
s 519
* 1031 831
s 1032
= 1030 1033
imp 1034 89
all 1035
imp 1036 89
* 1 1033
+ 1038 364
= 838 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1037 1044
imp 1045 89
* 1031 717
s 1047
= 169 1048
imp 1049 89
all 1050
imp 1051 89
* 1 1048
+ 1053 17
= 724 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1052 1059
imp 1060 89
* 1031 690
s 1062
= 7 1063
imp 1064 89
all 1065
imp 1066 89
* 1 1063
+ 1068 5
= 740 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1067 1074
imp 1075 89
+ 127 5
= 1077 1
imp 1076 1078
imp 1061 1079
imp 1046 1080
all 1081
s 690
* 1083 838
s 1084
= 665 1085
imp 1086 89
all 1087
imp 1088 89
* 1 1085
+ 1090 112
= 814 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1089 1096
imp 1097 89
* 1083 724
s 1099
= 169 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 17
= 831 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
* 1083 740
s 1114
= 7 1115
imp 1116 89
all 1117
imp 1118 89
* 1 1115
+ 1120 5
= 717 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1119 1126
imp 1127 89
imp 1128 944
imp 1113 1129
imp 1098 1130
all 1131
all 1132
+ 364 1
= 1134 364
imp 1135 89
all 1136
imp 1137 89
spec 978 127 963
spec 92 127 963
mp 1138 1139 1140
spec 1133 17 1141
spec 1082 5 1142
spec 1029 1 1143
mp 779 1144 963
mp 794 1145 963
mp 809 1146 963
intro 1147
= 7 512
imp 1149 89
all 1150
imp 1151 89
s 561
* 1153 814
s 1154
= 665 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 112
= 821 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
* 1153 831
s 1169
= 169 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 17
= 838 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
* 1153 717
s 1184
= 7 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 5
= 724 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 944
imp 1183 1199
imp 1168 1200
all 1201
all 1202
all 1203
imp 1152 1204
imp 978 1205
all 1206
= 2 364
imp 1208 89
all 1209
imp 1210 89
* 51 838
s 1212
= 665 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 112
= 814 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
* 51 724
s 1227
= 169 1228
imp 1229 89
all 1230
imp 1231 89
* 1 1228
+ 1233 17
= 831 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1232 1239
imp 1240 89
* 51 740
s 1242
= 7 1243
imp 1244 89
all 1245
imp 1246 89
* 1 1243
+ 1248 5
= 717 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1247 1254
imp 1255 89
imp 1256 944
imp 1241 1257
imp 1226 1258
all 1259
all 1260
all 1261
imp 1211 1262
ind 978
= 216 1243
imp 1265 89
all 1266
imp 1267 89
+ 1248 0
= 717 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1268 1274
imp 1275 89
= 7 719
imp 1277 89
all 1278
imp 1279 89
+ 725 5
= 724 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
= 0 1
imp 1288 1289
imp 733 1290
= 7 1228
imp 1292 89
all 1293
imp 1294 89
+ 1233 5
= 831 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1295 1301
imp 1302 89
imp 1303 104
imp 1241 1304
all 1305
* 283 831
s 1307
= 169 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 17
= 838 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
= 7 1308
imp 1322 89
all 1323
imp 1324 89
+ 1313 5
= 838 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
imp 1333 104
imp 1321 1334
all 1335
all 1336
= 814 462
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 460 1342
imp 1343 89
= 814 617
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 616 1349
imp 1350 89
imp 1351 104
imp 1344 1352
all 1353
all 1354
all 1355
spec 630 740 963
spec 1356 690 1357
spec 1337 0 1358
spec 1306 0 1359
spec 1291 1 1360
mp 1276 1361 963
mp 1256 1362 963
= 113 0
= 216 1228
imp 1365 89
all 1366
imp 1367 89
+ 1233 0
= 831 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1368 1374
imp 1375 89
* 51 831
s 1377
= 216 1378
imp 1379 89
all 1380
imp 1381 89
* 1 1378
+ 1383 0
= 838 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
= 7 1378
imp 1392 89
all 1393
imp 1394 89
+ 1383 5
= 838 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
imp 1403 1289
imp 1391 1404
= 169 1213
imp 1406 89
all 1407
imp 1408 89
+ 1218 17
= 814 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1409 1415
imp 1416 89
= 7 1213
imp 1418 89
all 1419
imp 1420 89
+ 1218 5
= 814 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 104
imp 1417 1430
all 1431
* 283 814
s 1433
= 169 1434
imp 1435 89
all 1436
imp 1437 89
* 1 1434
+ 1439 17
= 821 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1438 1445
imp 1446 89
= 7 1434
imp 1448 89
all 1449
imp 1450 89
+ 1439 5
= 821 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1451 1457
imp 1458 89
imp 1459 104
imp 1447 1460
all 1461
all 1462
= 869 462
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 460 1468
imp 1469 89
= 869 617
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 616 1475
imp 1476 89
imp 1477 104
imp 1470 1478
all 1479
all 1480
all 1481
spec 630 724 963
spec 1482 717 1483
spec 1463 0 1484
spec 1432 0 1485
spec 1405 5 1486
mp 1376 1487 963
mp 1241 1488 963
+ 1 0
= 1490 0
= 216 1213
imp 1492 89
all 1493
imp 1494 89
+ 1218 0
= 814 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
* 51 814
s 1504
= 216 1505
imp 1506 89
all 1507
imp 1508 89
* 1 1505
+ 1510 0
= 821 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1509 1516
imp 1517 89
= 7 1505
imp 1519 89
all 1520
imp 1521 89
+ 1510 5
= 821 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1522 1528
imp 1529 89
imp 1530 1289
imp 1518 1531
* 51 821
s 1533
= 169 1534
imp 1535 89
all 1536
imp 1537 89
* 1 1534
+ 1539 17
= 869 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1538 1545
imp 1546 89
= 7 1534
imp 1548 89
all 1549
imp 1550 89
+ 1539 5
= 869 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1551 1557
imp 1558 89
imp 1559 104
imp 1547 1560
all 1561
* 283 869
s 1563
= 169 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 17
= 876 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
= 7 1564
imp 1578 89
all 1579
imp 1580 89
+ 1569 5
= 876 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 1589 104
imp 1577 1590
all 1591
all 1592
v n18
= 1594 462
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 460 1599
imp 1600 89
= 1594 617
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 616 1606
imp 1607 89
imp 1608 104
imp 1601 1609
all 1610
all 1611
all 1612
spec 630 838 963
spec 1613 831 1614
spec 1593 0 1615
spec 1562 0 1616
spec 1532 17 1617
mp 1503 1618 963
mp 1226 1619 963
add0 0
law 1621
subst 1491 0 17 1620 1622
subst 1364 0 5 1489 1623
subst 1026 0 1 1363 1624
intro 1625
intro 1626
intro 1627
gen 1628
gen 1629
gen 1630
intro 1631
mp 1263 1264 1632
* 563 821
s 1634
= 7 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 5
= 869 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
imp 1648 89
all 1649
* 168 869
s 1651
= 7 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 5
= 876 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
= 1594 318
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 307 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
all 1678
spec 335 814 963
spec 1679 838 1680
spec 1668 112 1681
= 1025 5
* 867 814
s 1684
= 7 1685
imp 1686 89
all 1687
imp 1688 89
* 1 1685
+ 1690 5
= 821 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1689 1696
imp 1697 89
imp 1698 89
all 1699
* 168 821
s 1701
= 7 1702
imp 1703 89
all 1704
imp 1705 89
* 1 1702
+ 1707 5
= 869 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1706 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
= 876 318
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 307 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
all 1728
spec 335 838 963
spec 1729 831 1730
spec 1718 127 1731
+ 127 112
= 1733 17
* 1031 838
s 1735
= 7 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 5
= 814 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
all 1750
* 168 814
s 1752
= 7 1753
imp 1754 89
all 1755
imp 1756 89
* 1 1753
+ 1758 5
= 821 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1757 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
= 869 318
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 307 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
all 1779
spec 335 831 963
spec 1780 724 1781
spec 1769 364 1782
+ 364 127
= 1784 112
* 838 364
+ 17 1786
s 1787
+ 1788 1
s 740
s 1790
v n19
* 1791 1792
s 1793
= 1789 1794
imp 1795 89
all 1796
imp 1797 89
v n20
* 1 1794
+ 1800 1787
= 1799 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1798 1806
imp 1807 89
* 838 127
+ 5 1809
s 1810
+ 1811 1
* 1791 876
s 1813
= 1812 1814
imp 1815 89
all 1816
imp 1817 89
* 1 1814
+ 1819 1810
= 1594 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1818 1825
imp 1826 89
* 838 112
+ 18 1828
s 1829
+ 1830 1
* 1791 821
s 1832
= 1831 1833
imp 1834 89
all 1835
imp 1836 89
* 1 1833
+ 1838 1829
= 869 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1837 1844
imp 1845 89
imp 1846 89
imp 1827 1847
imp 1848 89
imp 1849 89
imp 1808 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
* 1031 821
s 1858
= 169 1859
imp 1860 89
all 1861
imp 1862 89
* 1 1859
+ 1864 17
= 869 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1863 1870
imp 1871 89
* 1031 876
s 1873
= 665 1874
imp 1875 89
all 1876
imp 1877 89
* 1 1874
+ 1879 112
= 1594 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1878 1885
imp 1886 89
+ 1031 1
= 1888 831
imp 1889 89
all 1890
imp 1891 89
+ 1083 1
= 1893 838
imp 1894 89
all 1895
imp 1896 89
* 1083 1594
s 1898
= 562 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 127
= 1792 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
* 1083 869
s 1913
= 665 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 112
= 876 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
* 1083 814
s 1928
= 7 1929
imp 1930 89
all 1931
imp 1932 89
* 1 1929
+ 1934 5
= 821 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1933 1940
imp 1941 89
* 814 512
+ 17 1943
s 1944
+ 1945 1
s 717
s 1947
* 1948 1799
s 1949
= 1946 1950
imp 1951 89
all 1952
imp 1953 89
v n21
* 1 1950
+ 1956 1944
= 1955 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1954 1962
imp 1963 89
* 814 364
+ 5 1965
s 1966
+ 1967 1
* 1948 1594
s 1969
= 1968 1970
imp 1971 89
all 1972
imp 1973 89
* 1 1970
+ 1975 1966
= 1792 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1974 1981
imp 1982 89
* 814 112
+ 18 1984
s 1985
+ 1986 1
* 1948 869
s 1988
= 1987 1989
imp 1990 89
all 1991
imp 1992 89
* 1 1989
+ 1994 1985
= 876 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1993 2000
imp 2001 89
imp 2002 89
imp 1983 2003
imp 2004 89
imp 2005 89
imp 1964 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 1942 2014
imp 1927 2015
imp 1912 2016
imp 1897 2017
+ 1790 1
= 2019 814
imp 2020 89
all 2021
imp 2022 89
* 1790 1792
s 2024
= 1030 2025
imp 2026 89
all 2027
imp 2028 89
* 1 2025
+ 2030 364
= 1799 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2029 2036
imp 2037 89
* 1790 876
s 2039
= 169 2040
imp 2041 89
all 2042
imp 2043 89
* 1 2040
+ 2045 17
= 1594 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2044 2051
imp 2052 89
* 1790 821
s 2054
= 7 2055
imp 2056 89
all 2057
imp 2058 89
* 1 2055
+ 2060 5
= 869 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2059 2066
imp 2067 89
* 821 519
+ 17 2069
s 2070
+ 2071 1
s 724
s 2073
* 2074 1955
s 2075
= 2072 2076
imp 2077 89
all 2078
imp 2079 89
v n22
* 1 2076
+ 2082 2070
= 2081 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2080 2088
imp 2089 89
* 821 127
+ 5 2091
s 2092
+ 2093 1
* 2074 1792
s 2095
= 2094 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 2092
= 1799 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
* 821 112
+ 18 2110
s 2111
+ 2112 1
* 2074 876
s 2114
= 2113 2115
imp 2116 89
all 2117
imp 2118 89
* 1 2115
+ 2120 2111
= 1594 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2119 2126
imp 2127 89
imp 2128 89
imp 2109 2129
imp 2130 89
imp 2131 89
imp 2090 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2068 2140
imp 2053 2141
imp 2038 2142
imp 2023 2143
all 2144
+ 1947 1
= 2146 821
imp 2147 89
all 2148
imp 2149 89
* 1947 1799
s 2151
= 665 2152
imp 2153 89
all 2154
imp 2155 89
* 1 2152
+ 2157 112
= 1955 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2156 2163
imp 2164 89
* 1947 1594
s 2166
= 169 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 17
= 1792 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
* 1947 869
s 2181
= 7 2182
imp 2183 89
all 2184
imp 2185 89
* 1 2182
+ 2187 5
= 876 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2186 2193
imp 2194 89
* 869 364
+ 17 2196
s 2197
+ 2198 1
s 831
s 2200
* 2201 2081
s 2202
= 2199 2203
imp 2204 89
all 2205
imp 2206 89
v n23
* 1 2203
+ 2209 2197
= 2208 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2207 2215
imp 2216 89
* 869 127
+ 5 2218
s 2219
+ 2220 1
* 2201 1799
s 2222
= 2221 2223
imp 2224 89
all 2225
imp 2226 89
* 1 2223
+ 2228 2219
= 1955 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2227 2234
imp 2235 89
* 869 112
+ 18 2237
s 2238
+ 2239 1
* 2201 1594
s 2241
= 2240 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 2238
= 1792 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2255 89
imp 2236 2256
imp 2257 89
imp 2258 89
imp 2217 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2195 2267
imp 2180 2268
imp 2165 2269
imp 2150 2270
all 2271
all 2272
= 562 869
imp 2274 89
all 2275
imp 2276 89
* 561 1955
s 2278
= 665 2279
imp 2280 89
all 2281
imp 2282 89
* 1 2279
+ 2284 112
= 2081 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2283 2290
imp 2291 89
* 561 1792
s 2293
= 169 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 17
= 1799 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
* 561 876
s 2308
= 7 2309
imp 2310 89
all 2311
imp 2312 89
* 1 2309
+ 2314 5
= 1594 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2313 2320
imp 2321 89
* 876 364
+ 17 2323
s 2324
+ 2325 1
* 868 2208
s 2327
= 2326 2328
imp 2329 89
all 2330
imp 2331 89
v n24
* 1 2328
+ 2334 2324
= 2333 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2332 2340
imp 2341 89
* 876 127
+ 5 2343
s 2344
+ 2345 1
* 868 1955
s 2347
= 2346 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 2344
= 2081 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
* 876 112
+ 18 2362
s 2363
+ 2364 1
* 868 1792
s 2366
= 2365 2367
imp 2368 89
all 2369
imp 2370 89
* 1 2367
+ 2372 2363
= 1799 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2371 2378
imp 2379 89
imp 2380 89
imp 2361 2381
imp 2382 89
imp 2383 89
imp 2342 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2322 2392
imp 2307 2393
imp 2292 2394
imp 2277 2395
all 2396
all 2397
all 2398
spec 2399 512 963
spec 2273 17 2400
spec 2145 5 2401
spec 2018 1 2402
mp 1892 2403 963
mp 1887 2404 963
mp 1872 2405 963
mp 1749 2406 963
+ 512 364
= 2408 127
+ 519 512
= 2410 364
+ 690 519
= 2412 1
* 831 17
+ 8 2414
+ 867 1
= 2416 1833
imp 2417 89
all 2418
imp 2419 89
+ 1838 512
= 869 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2420 2426
imp 2427 89
* 814 127
+ 1025 2429
s 2430
+ 2431 1
= 2432 1989
imp 2433 89
all 2434
imp 2435 89
+ 1994 2430
= 876 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2436 2442
imp 2443 89
= 7 1989
imp 2445 89
all 2446
imp 2447 89
+ 1994 5
= 876 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2448 2454
imp 2455 89
= 1829 1
imp 2456 2457
imp 2444 2458
= 169 2115
imp 2460 89
all 2461
imp 2462 89
+ 2120 17
= 1594 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2463 2469
imp 2470 89
= 7 2115
imp 2472 89
all 2473
imp 2474 89
+ 2120 5
= 1594 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 2483 104
imp 2471 2484
all 2485
* 283 1594
s 2487
= 169 2488
imp 2489 89
all 2490
imp 2491 89
* 1 2488
+ 2493 17
= 1792 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2492 2499
imp 2500 89
= 7 2488
imp 2502 89
all 2503
imp 2504 89
+ 2493 5
= 1792 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2505 2511
imp 2512 89
imp 2513 104
imp 2501 2514
all 2515
all 2516
= 1799 462
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 460 2522
imp 2523 89
= 1799 617
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 616 2529
imp 2530 89
imp 2531 104
imp 2524 2532
all 2533
all 2534
all 2535
spec 630 821 963
spec 2536 814 2537
spec 2517 1083 2538
spec 2486 2415 2539
spec 2459 364 2540
mp 1846 2541 963
mp 2428 2542 963
+ 690 1
= 2544 1829
* 831 112
+ 1 2546
= 1888 1814
imp 2548 89
all 2549
imp 2550 89
+ 1819 519
= 1594 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2551 2557
imp 2558 89
+ 17 1965
s 2560
+ 2561 1
= 2562 1970
imp 2563 89
all 2564
imp 2565 89
+ 1975 2560
= 1792 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2566 2572
imp 2573 89
= 7 1970
imp 2575 89
all 2576
imp 2577 89
+ 1975 5
= 1792 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2578 2584
imp 2585 89
= 1810 1
imp 2586 2587
imp 2574 2588
= 169 2096
imp 2590 89
all 2591
imp 2592 89
+ 2101 17
= 1799 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2593 2599
imp 2600 89
= 7 2096
imp 2602 89
all 2603
imp 2604 89
+ 2101 5
= 1799 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2605 2611
imp 2612 89
imp 2613 104
imp 2601 2614
all 2615
* 283 1799
s 2617
= 169 2618
imp 2619 89
all 2620
imp 2621 89
* 1 2618
+ 2623 17
= 1955 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2622 2629
imp 2630 89
= 7 2618
imp 2632 89
all 2633
imp 2634 89
+ 2623 5
= 1955 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2635 2641
imp 2642 89
imp 2643 104
imp 2631 2644
all 2645
all 2646
= 2081 462
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 460 2652
imp 2653 89
= 2081 617
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 616 2659
imp 2660 89
imp 2661 104
imp 2654 2662
all 2663
all 2664
all 2665
spec 630 876 963
spec 2666 869 2667
spec 2647 1083 2668
spec 2616 2547 2669
spec 2589 512 2670
mp 1827 2671 963
mp 2559 2672 963
+ 1 1810
= 2674 1829
* 831 127
+ 5 2676
= 1893 1794
imp 2678 89
all 2679
imp 2680 89
+ 1800 690
= 1799 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2681 2687
imp 2688 89
+ 112 1943
s 2690
+ 2691 1
= 2692 1950
imp 2693 89
all 2694
imp 2695 89
+ 1956 2690
= 1955 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
= 7 1950
imp 2705 89
all 2706
imp 2707 89
+ 1956 5
= 1955 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2708 2714
imp 2715 89
= 1787 1
imp 2716 2717
imp 2704 2718
= 169 2076
imp 2720 89
all 2721
imp 2722 89
+ 2082 17
= 2081 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2723 2729
imp 2730 89
= 7 2076
imp 2732 89
all 2733
imp 2734 89
+ 2082 5
= 2081 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2735 2741
imp 2742 89
imp 2743 104
imp 2731 2744
all 2745
* 283 2081
s 2747
= 169 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 17
= 2208 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
= 7 2748
imp 2762 89
all 2763
imp 2764 89
+ 2753 5
= 2208 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 104
imp 2761 2774
all 2775
all 2776
= 2333 462
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 460 2782
imp 2783 89
= 2333 617
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 616 2789
imp 2790 89
imp 2791 104
imp 2784 2792
all 2793
all 2794
all 2795
spec 630 1792 963
spec 2796 1594 2797
spec 2777 1083 2798
spec 2746 2677 2799
spec 2719 519 2800
mp 1808 2801 963
mp 2689 2802 963
+ 1787 1810
* 838 1
+ 18 2805
= 2804 2806
= 1 112
= 1 1784
= 665 2055
imp 2810 89
all 2811
imp 2812 89
+ 2060 112
= 869 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2813 2819
imp 2820 89
= 562 2040
imp 2822 89
all 2823
imp 2824 89
+ 2045 127
= 1594 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2825 2831
imp 2832 89
= 2416 2152
imp 2834 89
all 2835
imp 2836 89
+ 2157 512
= 1955 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
= 1030 2167
imp 2846 89
all 2847
imp 2848 89
+ 2172 364
= 1792 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
= 1784 1
imp 2195 2858
imp 2857 2859
imp 2845 2860
* 2073 1955
s 2862
= 1888 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 519
= 2081 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
* 2073 1792
s 2877
= 169 2878
imp 2879 89
all 2880
imp 2881 89
* 1 2878
+ 2883 17
= 1799 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2882 2889
imp 2890 89
* 2073 876
s 2892
= 7 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 5
= 1594 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
+ 512 5
= 2907 1
imp 2906 2908
imp 2891 2909
imp 2876 2910
all 2911
* 2200 2081
s 2913
= 665 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 112
= 2208 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
* 2200 1799
s 2928
= 169 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 17
= 1955 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
* 2200 1594
s 2943
= 7 2944
imp 2945 89
all 2946
imp 2947 89
* 1 2944
+ 2949 5
= 1792 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2948 2955
imp 2956 89
imp 2957 944
imp 2942 2958
imp 2927 2959
all 2960
all 2961
+ 740 1
= 2963 814
imp 2964 89
all 2965
imp 2966 89
= 2963 1790
imp 2968 89
all 2969
imp 2970 89
+ 717 1
= 2972 1947
imp 2973 89
all 2974
imp 2975 89
= 2146 5
imp 2977 89
all 2978
imp 2979 89
= 2972 5
imp 2981 89
all 2982
imp 2983 89
imp 2980 2984
imp 2976 2985
+ 724 1
= 2987 17
imp 2988 89
all 2989
imp 2990 89
= 2987 5
imp 2992 89
all 2993
imp 2994 89
imp 108 2995
imp 2991 2996
all 2997
spec 125 690 963
spec 2998 1083 2999
spec 2986 838 3000
spec 102 690 963
mp 2971 3001 3002
mp 2023 3003 963
mp 2967 963 3004
spec 2962 127 3005
spec 2912 112 3006
spec 2861 17 3007
mp 2038 3008 963
mp 2833 3009 963
mp 2821 3010 963
refl 1733
law 3012
subst 2809 1733 17 3011 3013
refl 17
law 3015
subst 2808 17 1733 3014 3016
= 2804 1
* 112 831
* 127 831
+ 3019 3020
+ 5 3021
+ 1 3022
* 831 1733
+ 8 3024
* 838 1784
+ 18 3026
= 1 3027
= 3027 1
+ 13 3021
+ 5 17
+ 3031 1
= 3032 31
spec 23 1 963
spec 22 5 3034
spec 3033 3021 3035
+ 13 3024
+ 3031 3026
= 3038 3032
= 3026 1
+ 112 127
* 831 3041
+ 127 364
* 838 3043
= 3044 1
+ 2546 2676
+ 1809 1786
= 3047 1
+ 3019 2676
* 127 838
+ 3050 1786
+ 3050 1
= 3051 3052
* 1 838
= 2805 3054
spec 66 831 963
spec 3055 127 3056
refl 3049
law 3058
subst 3053 2676 3020 3057 3059
+ 1 1786
= 3047 3061
spec 3055 112 3056
refl 3046
law 3064
subst 3062 2546 3019 3063 3065
subst 3048 3049 3021 3060 3066
* 838 128
+ 1809 2805
= 3068 3069
* 814 8
* 814 5
* 814 1
+ 3072 3073
= 3071 3074
all 3075
spec 74 831 963
spec 3076 112 3077
spec 3070 127 3078
subst 3045 3046 3021 3067 3079
= 3026 2805
+ 1 364
= 1134 3082
spec 15 127 963
spec 3083 112 3084
refl 3024
law 3086
subst 3081 1733 3041 3085 3087
subst 3040 3042 3021 3080 3088
refl 3037
law 3090
subst 3039 3024 3021 3089 3091
+ 1 3026
= 3027 3093
= 25 42
spec 15 5 963
spec 3095 1 3096
refl 3025
law 3098
subst 3094 8 13 3097 3099
subst 3029 3037 3030 3092 3100
subst 3029 3030 3023 3036 3101
subst 3028 3025 3023 3102 3099
+ 5 3020
+ 1 3019
+ 3104 3105
* 364 838
+ 17 3107
+ 5 3050
+ 3108 3109
= 3110 1
+ 1 3021
+ 5 3112
+ 112 8
+ 5 113
= 3114 3115
all 3116
spec 34 5 963
spec 3117 1 3118
spec 32 3021 3119
+ 3020 3105
+ 5 3121
+ 3107 3109
+ 17 3123
= 3124 25
= 3123 1
+ 3020 3019
+ 1 3127
+ 3107 3050
+ 5 3129
= 3130 8
+ 3107 1
+ 1 3107
= 3132 3133
spec 15 3020 963
spec 3134 3019 3135
refl 3128
law 3137
subst 3131 3127 3021 3136 3138
+ 3107 8
+ 5 3132
= 3140 3141
* 512 814
+ 3143 8
+ 3143 1
+ 5 3145
= 3144 3146
all 3147
spec 34 3020 963
spec 3148 1 3149
spec 3142 3019 3150
subst 3126 3128 3112 3139 3151
refl 3122
law 3153
subst 3125 3121 3112 3152 3154
+ 3108 1
+ 17 3132
= 3156 3157
= 159 3114
all 3159
spec 23 5 963
spec 3160 3020 3161
spec 3158 3105 3162
subst 3111 3122 3113 3155 3163
subst 3111 3113 3023 3120 3164
+ 3104 2547
+ 3108 1810
= 3167 3156
= 1810 8
refl 2547
law 3170
subst 3169 2546 3019 3063 3171
refl 3166
law 3173
subst 3168 2547 3105 3172 3174
= 2804 2674
= 1787 25
refl 2677
law 3178
subst 3177 2676 3020 3057 3179
+ 2677 2547
refl 3181
law 3182
subst 3176 2677 3104 3180 3183
subst 3018 3166 3106 3175 3184
subst 3018 3106 3023 3165 3185
subst 3018 3023 3025 3103 3186
subst 2807 1733 17 3017 3187
subst 2675 2677 519 2803 3188
subst 2545 2547 512 2673 3189
subst 2413 2415 364 2543 3190
intro 3191
mp 1846 963 963
intro 3193
intro 3194
mp 1848 963 3195
intro 3196
dne 3197
mp 1846 3192 3198
intro 3199
mp 1827 963 963
intro 3201
intro 3202
mp 1848 963 3203
intro 3204
dne 3205
mp 1827 3200 3206
intro 3207
mp 1849 963 963
intro 3209
intro 3210
mp 1851 963 3211
intro 3212
dne 3213
mp 1849 3208 3214
intro 3215
mp 1808 963 963
intro 3217
intro 3218
mp 1851 963 3219
intro 3220
dne 3221
mp 1808 3216 3222
intro 3223
mp 1852 3224 963
mp 2411 963 3225
intro 3226
gen 3227
mp 1854 963 3228
intro 3229
dne 3230
mp 2409 963 3231
intro 3232
gen 3233
mp 1857 2407 3234
intro 3235
dne 3236
mp 1785 963 3237
intro 3238
gen 3239
mp 1751 1783 3240
intro 3241
dne 3242
mp 1734 963 3243
intro 3244
gen 3245
mp 1700 1732 3246
intro 3247
dne 3248
mp 1683 963 3249
intro 3250
gen 3251
mp 1650 1682 3252
intro 3253
dne 3254
intro 3255
intro 3256
intro 3257
gen 3258
gen 3259
gen 3260
intro 3261
intro 3262
gen 3263
mp 1207 1633 3264
mp 979 1148 3265
intro 3266
intro 3267
intro 3268
intro 3269
intro 3270
intro 3271
intro 3272
gen 3273
gen 3274
gen 3275
gen 3276
gen 3277
gen 3278
gen 3279
gen 3280
gen 3281
gen 3282
gen 3283
mp 962 967 3284
intro 3285
imp 363 268
imp 229 3287
all 3288
+ 364 17
+ 3290 1
= 3291 5
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
imp 3298 89
imp 229 3299
imp 3300 89
imp 3301 89
all 3302
+ 512 112
+ 3304 1
= 3305 5
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 271 3310
imp 3311 89
imp 3312 89
imp 229 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
spec 281 113 963
spec 3318 5 3319
* 563 5
s 3321
= 562 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 127
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
= 169 519
imp 3336 89
all 3337
imp 3338 89
* 168 690
s 3340
= 7 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 5
= 740 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
imp 3354 325
imp 3339 3355
all 3356
all 3357
imp 3358 89
imp 3335 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 699 650
imp 683 3368
all 3369
all 3370
imp 3371 89
all 3372
= 1134 5
imp 3374 89
all 3375
imp 3376 89
= 8 364
imp 3378 89
all 3379
imp 3380 89
imp 3381 268
imp 229 3382
all 3383
+ 512 1
= 3385 5
imp 3386 89
all 3387
imp 3388 89
imp 3354 650
imp 3339 3390
all 3391
all 3392
imp 3393 89
all 3394
imp 3395 89
imp 3389 3396
imp 3384 3397
imp 229 3398
+ 519 1
= 3400 5
imp 3401 89
all 3402
imp 3403 89
* 168 740
s 3405
= 7 3406
imp 3407 89
all 3408
imp 3409 89
* 1 3406
+ 3411 5
= 717 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3410 3417
imp 3418 89
imp 3419 650
imp 511 3420
all 3421
all 3422
imp 3423 89
all 3424
imp 3425 89
imp 3404 3426
imp 271 3427
imp 229 3428
all 3429
= 2544 5
imp 3431 89
all 3432
imp 3433 89
= 724 521
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 518 3439
imp 3440 89
imp 3441 650
imp 511 3442
all 3443
all 3444
imp 3445 89
all 3446
imp 3447 89
imp 3434 3448
imp 271 3449
imp 229 3450
all 3451
all 3452
spec 663 127 963
spec 3453 112 3454
spec 3430 17 3455
spec 3399 1 3456
mp 229 3457 963
mp 3289 3458 963
= 1134 3290
imp 3460 89
all 3461
imp 3462 89
= 3385 3304
imp 3464 89
all 3465
imp 3466 89
imp 3309 3389
imp 3467 3468
= 3400 17
imp 3470 89
all 3471
imp 3472 89
imp 108 3404
imp 3473 3474
all 3475
spec 125 127 963
spec 3476 1077 3477
spec 3469 1 3478
= 1077 1077
spec 3461 5 963
refl 1077
law 3482
mp 3480 3481 3483
intro 3484
mp 3463 3479 3485
mp 3295 3486 963
mp 3377 3459 3487
* 867 5
s 3489
= 1030 3490
imp 3491 89
all 3492
imp 3493 89
* 1 3490
+ 3495 364
= 17 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
= 169 690
imp 3504 89
all 3505
imp 3506 89
imp 3419 325
imp 3507 3508
all 3509
all 3510
imp 3511 89
imp 3503 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
* 563 112
s 3521
= 562 3522
imp 3523 89
all 3524
imp 3525 89
* 1 3522
+ 3527 127
= 5 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 3526 3533
imp 3534 89
= 7 381
imp 3536 89
all 3537
imp 3538 89
* 1 381
+ 3540 5
= 127 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
= 112 3541
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3539 3553
imp 3554 89
imp 3548 3555
imp 3339 3556
all 3557
all 3558
imp 3559 89
imp 3535 3560
imp 3561 89
imp 3562 89
all 3563
imp 3381 416
imp 229 3565
all 3566
imp 971 497
imp 229 3568
all 3569
* 867 127
s 3571
= 169 3572
imp 3573 89
all 3574
imp 3575 89
* 1 3572
+ 3577 17
= 5 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 3576 3583
imp 3584 89
= 364 521
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 518 3590
imp 3591 89
imp 3592 535
imp 3507 3593
all 3594
all 3595
imp 3596 89
imp 3585 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 264 3602
imp 3570 3603
imp 493 3604
imp 264 368
imp 229 3606
all 3607
= 169 384
imp 3609 89
all 3610
imp 3611 89
* 1 384
+ 3613 17
= 5 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3612 3619
imp 3620 89
= 512 692
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 689 3626
imp 3627 89
= 112 692
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 689 3633
imp 3634 89
imp 3628 3635
imp 511 3636
all 3637
all 3638
imp 3639 89
imp 3621 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 363 3645
imp 3608 3646
imp 359 3647
all 3648
spec 551 1 963
spec 550 5 3650
spec 3649 112 3651
spec 3605 17 3652
mp 225 3653 963
mp 3567 3654 963
= 3305 17
imp 3656 89
all 3657
imp 3658 89
= 113 3304
imp 3660 89
all 3661
imp 3662 89
+ 519 127
= 128 3664
imp 3665 89
all 3666
imp 3667 89
+ 3664 1
= 3669 5
imp 3670 89
all 3671
imp 3672 89
imp 3673 635
imp 3668 3674
= 1134 17
imp 3676 89
all 3677
imp 3678 89
imp 108 3377
imp 3679 3680
all 3681
spec 125 17 963
spec 3682 3290 3683
spec 3675 5 3684
+ 17 364
= 3686 3290
spec 3661 364 963
+ 1 112
= 113 3689
spec 15 17 963
spec 3690 364 3691
mp 3687 3688 3692
intro 3693
mp 3663 3685 3694
mp 3659 3695 963
mp 117 3655 3696
* 1031 5
s 3698
= 2416 3699
imp 3700 89
all 3701
imp 3702 89
* 1 3699
+ 3704 512
= 17 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 3703 3710
imp 3711 89
= 169 740
imp 3713 89
all 3714
imp 3715 89
* 168 717
s 3717
= 7 3718
imp 3719 89
all 3720
imp 3721 89
* 1 3718
+ 3723 5
= 724 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3722 3729
imp 3730 89
imp 3731 325
imp 3716 3732
all 3733
all 3734
imp 3735 89
imp 3712 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
spec 3742 1 963
imp 3354 3555
imp 3339 3746
all 3747
all 3748
imp 3749 89
imp 3535 3750
imp 3751 89
spec 3515 17 963
mp 3535 963 963
= 665 690
imp 3755 89
all 3756
imp 3757 89
* 283 512
s 3759
= 7 3760
imp 3761 89
all 3762
imp 3763 89
* 1 3760
+ 3765 5
= 364 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3764 3771
imp 3772 89
= 127 3766
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3764 3778
imp 3779 89
imp 3773 3780
imp 3758 3781
= 364 692
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 689 3787
imp 3788 89
imp 3628 3789
imp 3716 3790
all 3791
spec 3792 5 963
spec 3782 1 3793
mp 3339 3794 963
* 283 740
s 3796
= 7 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 5
= 717 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
imp 3810 3773
imp 3758 3811
imp 3731 3628
imp 3716 3813
all 3814
spec 3815 5 963
spec 3812 1 3816
mp 3339 3817 963
mp 3354 3818 963
mp 3548 3795 3819
intro 3820
intro 3821
gen 3822
gen 3823
mp 3749 3754 3824
intro 3825
mp 3752 3753 3826
intro 3827
mp 3517 3745 3828
intro 3829
intro 3830
mp 3559 963 963
intro 3832
intro 3833
mp 3561 963 3834
intro 3835
dne 3836
mp 3559 3831 3837
intro 3838
intro 3754
intro 3840
mp 3561 963 3841
intro 3842
dne 3843
mp 3535 3839 3844
intro 3845
mp 3562 3846 963
mp 3744 963 3847
intro 3848
gen 3849
mp 3564 3697 3850
intro 3851
dne 3852
mp 3520 963 3853
intro 3854
gen 3855
mp 3373 3488 3856
intro 3857
dne 3858
intro 3859
mp 3295 963 963
intro 3861
intro 3862
mp 3297 963 3863
intro 3864
dne 3865
mp 3295 3860 3866
intro 3867
mp 3289 963 963
intro 3869
intro 3870
mp 3297 963 3871
intro 3872
dne 3873
mp 3289 3868 3874
intro 3875
mp 3298 963 963
intro 3877
intro 3878
mp 3300 963 3879
intro 3880
dne 3881
mp 3298 3876 3882
intro 3883
mp 229 963 963
intro 3885
intro 3886
mp 3300 963 3887
intro 3888
dne 3889
mp 229 3884 3890
intro 3891
mp 3301 3892 963
mp 3367 963 3893
intro 3894
gen 3895
mp 3303 3320 3896
intro 3897
dne 3898
gen 3899
gen 3900
gen 3901
gen 3902
mp 716 3286 3903
intro 3904
= 169 127
imp 3906 89
all 3907
imp 3908 89
imp 699 3555
imp 3909 3910
all 3911
all 3912
imp 3913 89
all 3914
imp 3915 89
imp 264 3916
all 3917
= 25 17
imp 3919 89
all 3920
imp 3921 89
spec 3917 5 963
spec 92 5 963
mp 3922 3923 3924
intro 3925
= 169 561
imp 3927 89
all 3928
imp 3929 89
imp 3930 3910
all 3931
all 3932
imp 3933 89
all 3934
imp 3935 89
imp 423 3936
imp 3917 3937
all 3938
= 2 17
imp 3940 89
all 3941
imp 3942 89
= 169 0
imp 3944 89
all 3945
imp 3946 89
imp 3947 651
all 3948
all 3949
imp 3950 89
all 3951
imp 3952 89
imp 3943 3953
ind 3917
= 512 3541
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3539 3960
imp 3961 89
= 0 318
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 307 3967
imp 3968 89
imp 3962 3969
imp 3947 3970
all 3971
all 3972
spec 3951 0 963
= 169 17
imp 3975 89
all 3976
imp 3977 89
spec 181 5 963
= 665 0
imp 3980 89
all 3981
imp 3982 89
= 665 5
imp 3984 89
all 3985
imp 3986 89
imp 97 3987
imp 3983 3988
= 562 17
imp 3990 89
all 3991
imp 3992 89
= 562 5
imp 3994 89
all 3995
imp 3996 89
imp 108 3997
imp 3993 3998
all 3999
spec 125 6 963
spec 4000 0 4001
spec 3989 5 4002
mp 3947 4003 963
spec 97 5 963
mp 3943 4004 4005
mp 3978 3979 4006
intro 4007
dne 4008
intro 4009
intro 4010
gen 4011
gen 4012
mp 3973 3974 4013
intro 4014
intro 4015
mp 3954 3955 4016
mp 264 963 963
= 169 563
imp 4019 89
all 4020
imp 4021 89
imp 3354 535
imp 4022 4023
all 4024
all 4025
imp 4026 89
all 4027
imp 4028 89
= 519 3766
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 3764 4034
imp 4035 89
imp 4036 89
all 4037
imp 699 89
all 4039
imp 4040 89
= 740 318
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 307 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
all 4051
spec 335 364 963
spec 4052 127 4053
spec 4041 5 4054
= 169 867
imp 4056 89
all 4057
imp 4058 89
imp 3419 3635
imp 4059 4060
all 4061
all 4062
imp 4063 89
all 4064
imp 4065 89
* 561 364
s 4067
= 169 4068
imp 4069 89
all 4070
imp 4071 89
* 1 4068
+ 4073 17
= 5 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4072 4079
imp 4080 89
imp 3789 3635
imp 683 4082
all 4083
all 4084
imp 4085 89
imp 4081 4086
imp 4087 89
imp 4088 89
all 4089
= 216 364
imp 4091 89
all 4092
imp 4093 89
= 59 512
imp 4095 89
all 4096
imp 4097 89
imp 3381 4098
imp 229 4099
all 4100
= 169 796
imp 4102 89
all 4103
imp 4104 89
+ 801 17
= 5 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4105 4111
imp 4112 89
= 512 3347
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 3345 4118
imp 4119 89
= 112 3347
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 3345 4125
imp 4126 89
imp 4120 4127
imp 3339 4128
all 4129
all 4130
imp 4131 89
imp 4113 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 3381 4137
imp 4101 4138
imp 4094 4139
= 216 512
imp 4141 89
all 4142
imp 4143 89
= 59 519
imp 4145 89
all 4146
imp 4147 89
imp 264 4148
imp 229 4149
all 4150
* 283 519
s 4152
= 169 4153
imp 4154 89
all 4155
imp 4156 89
* 1 4153
+ 4158 17
= 5 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4157 4164
imp 4165 89
= 519 3412
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 3410 4171
imp 4172 89
= 112 3412
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 3410 4178
imp 4179 89
imp 4173 4180
imp 511 4181
all 4182
all 4183
imp 4184 89
imp 4166 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 971 4190
imp 4151 4191
imp 4144 4192
all 4193
= 690 521
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 518 4199
imp 4200 89
imp 4201 535
imp 511 4202
all 4203
all 4204
imp 4205 89
imp 507 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 264 4211
imp 500 4212
imp 493 4213
all 4214
all 4215
spec 551 5 963
spec 4216 112 4217
spec 4194 17 4218
spec 4140 1 4219
mp 359 4220 963
= 8 519
imp 4222 89
all 4223
imp 4224 89
imp 4225 4098
imp 229 4226
spec 4227 1 963
mp 229 4228 963
= 128 512
imp 4230 89
all 4231
imp 4232 89
= 25 364
imp 4234 89
all 4235
imp 4236 89
imp 3377 108
imp 4237 4238
spec 125 1 963
spec 124 112 4240
spec 4239 364 4241
mp 363 4242 963
mp 4233 4243 963
mp 971 4229 4244
intro 4245
intro 4246
gen 4247
mp 371 4221 4248
= 3400 127
imp 4250 89
all 4251
imp 4252 89
= 25 690
imp 4254 89
all 4255
imp 4256 89
imp 3434 108
imp 4257 4258
spec 124 512 4240
spec 4259 112 4260
* 561 519
s 4262
= 7 4263
imp 4264 89
all 4265
imp 4266 89
* 1 4263
+ 4268 5
= 690 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4267 4274
imp 4275 89
= 8 690
imp 4277 89
all 4278
imp 4279 89
imp 4276 4280
= 8 740
imp 4282 89
all 4283
imp 4284 89
imp 3354 4285
all 4286
= 717 318
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 307 4292
imp 4293 89
= 8 717
imp 4295 89
all 4296
imp 4297 89
imp 4294 4298
all 4299
all 4300
spec 556 512 963
spec 4301 364 4302
spec 4287 17 4303
spec 4281 1 4304
mp 4036 4305 963
mp 4225 4261 4306
mp 4253 4307 963
mp 363 4249 4308
= 169 1031
imp 4310 89
all 4311
imp 4312 89
imp 3731 4127
imp 4313 4314
all 4315
all 4316
imp 4317 89
all 4318
imp 4319 89
spec 4318 1 963
= 5 364
imp 4322 89
= 665 519
imp 4324 89
all 4325
imp 4326 89
* 283 690
s 4328
= 7 4329
imp 4330 89
all 4331
imp 4332 89
* 1 4329
+ 4334 5
= 512 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 4333 4340
imp 4341 89
= 127 4335
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4333 4347
imp 4348 89
imp 4342 4349
imp 4327 4350
= 364 3412
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 3410 4356
imp 4357 89
imp 4173 4358
imp 3507 4359
all 4360
spec 4361 5 963
spec 4351 1 4362
mp 683 4363 963
* 283 717
s 4365
= 7 4366
imp 4367 89
all 4368
imp 4369 89
* 1 4366
+ 4371 5
= 724 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4370 4377
imp 4378 89
imp 4379 4342
imp 4327 4380
* 168 724
s 4382
= 7 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 5
= 831 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
imp 4396 4173
imp 3507 4397
all 4398
spec 4399 5 963
spec 4381 1 4400
mp 683 4401 963
mp 3419 4402 963
mp 3789 4364 4403
intro 4404
= 25 512
imp 4406 89
all 4407
imp 4408 89
= 17 1
imp 4410 89
imp 4411 3987
imp 121 4412
spec 210 5 963
spec 4413 364 4414
= 665 6
imp 4416 89
all 4417
imp 4418 89
imp 4419 121
spec 252 5 963
spec 4420 364 4421
mp 4059 4422 963
mp 4409 4415 4423
mp 4323 4424 963
mp 683 4405 4425
mp 3635 963 4426
intro 4427
* 6 690
s 4429
= 169 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 17
= 127 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
= 1 17
refl 5
law 4445
subst 4444 5 364 963 4446
= 7 996
imp 4448 89
all 4449
imp 4450 89
+ 1001 5
= 717 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
= 127 1069
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 1067 4464
imp 4465 89
= 562 996
imp 4467 89
all 4468
imp 4469 89
+ 1001 127
= 717 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4470 4476
imp 4477 89
= 1030 1048
imp 4479 89
all 4480
imp 4481 89
+ 1053 364
= 724 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4482 4488
imp 4489 89
= 7 1048
imp 4491 89
all 4492
imp 4493 89
+ 1053 5
= 724 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
= 127 1
imp 4502 4503
imp 4490 4504
= 7 1100
imp 4506 89
all 4507
imp 4508 89
+ 1105 5
= 831 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4509 4515
imp 4516 89
imp 4517 104
imp 1113 4518
all 4519
spec 1337 364 1358
spec 4520 112 4521
spec 4505 1 4522
mp 4478 4523 963
mp 4459 4524 963
subst 4466 112 1 4525 963
intro 4526
* 6 717
s 4528
= 169 4529
imp 4530 89
all 4531
imp 4532 89
* 1 4529
+ 4534 17
= 724 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4533 4540
imp 4541 89
= 1 512
refl 364
law 4544
subst 4543 364 5 4447 4545
subst 4542 5 364 4546 963
mp 4459 4527 4547
subst 4443 364 5 4447 4548
mp 3635 963 4549
intro 4550
mp 4323 4428 4551
intro 4552
dne 4553
intro 4554
intro 4555
gen 4556
gen 4557
mp 4063 4321 4558
intro 4559
intro 4560
mp 4085 963 963
intro 4562
intro 4563
mp 4087 963 4564
intro 4565
dne 4566
mp 4085 4561 4567
intro 4568
mp 4081 963 963
intro 4570
intro 4571
mp 4087 963 4572
intro 4573
dne 4574
mp 4081 4569 4575
intro 4576
mp 4088 4577 963
mp 4320 963 4578
intro 4579
gen 4580
mp 4090 4309 4581
intro 4582
dne 4583
mp 4066 963 4584
intro 4585
gen 4586
mp 4038 4055 4587
intro 4588
dne 4589
mp 4029 963 4590
intro 4591
gen 4592
mp 3915 4018 4593
intro 4594
dne 4595
intro 4596
= 25 168
imp 4598 89
all 4599
imp 4600 89
imp 186 108
imp 4601 4602
spec 124 193 4240
spec 4603 17 4604
spec 102 1 963
mp 102 4605 4606
mp 423 4607 963
mp 264 4597 4608
intro 4609
intro 4610
gen 4611
mp 3939 4017 4612
mp 3918 3926 4613
intro 4614
intro 4615
intro 4616
gen 4617
gen 4618
gen 4619
gen 4620
mp 664 3905 4621
intro 4622
+ 470 5
= 4624 364
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 616 4629
imp 4630 89
+ 470 17
= 4632 364
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 460 4637
imp 4638 89
= 665 4068
imp 4640 89
all 4641
imp 4642 89
* 4068 1
+ 4644 112
= 4645 512
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4643 4650
imp 4651 89
= 7 4068
imp 4653 89
all 4654
imp 4655 89
+ 4644 5
= 4657 512
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
imp 4664 4410
imp 4652 4665
* 796 1
+ 4667 17
= 4668 519
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 4105 4673
imp 4674 89
+ 4667 5
= 4676 519
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 800 4681
imp 4682 89
imp 4683 104
imp 4675 4684
all 4685
= 587 690
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 586 4691
imp 4692 89
= 289 690
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 287 4698
imp 4699 89
imp 4700 104
imp 4693 4701
all 4702
all 4703
spec 606 127 963
spec 4704 302 4705
spec 4686 5 4706
spec 4666 1 4707
+ 4073 5
= 512 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4656 4714
imp 4715 89
imp 4716 4664
* 514 1
+ 4718 5
= 4719 519
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 518 4724
imp 4725 89
imp 528 4726
all 4727
= 690 318
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 307 4733
imp 4734 89
= 309 690
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 307 4740
imp 4741 89
imp 4735 4742
all 4743
all 4744
spec 611 127 963
spec 4745 112 4746
spec 4728 17 4747
spec 4717 5 4748
mp 469 4749 963
mp 4639 4708 4750
spec 4717 1 4748
mp 624 4752 963
mp 4631 4751 4753
intro 4754
intro 4755
gen 4756
gen 4757
gen 4758
gen 4759
gen 4760
mp 631 4623 4761
intro 4762
mp 307 963 963
intro 4764
intro 4765
mp 324 963 4766
intro 4767
dne 4768
mp 307 963 4769
mp 322 963 963
intro 4771
intro 4772
mp 324 963 4773
intro 4774
dne 4775
spec 4634 1 963
* 428 5
+ 4778 17
= 4779 1
= 1 364
refl 127
law 4782
subst 4781 127 318 963 4783
= 4779 42
= 470 461
spec 66 303 963
spec 4786 1 4787
refl 309
law 4789
subst 4785 308 317 4788 4790
subst 4780 318 127 4784 4791
mp 310 4777 4792
intro 4793
mp 4636 963 4794
intro 4795
gen 4796
mp 321 4776 4797
intro 4798
dne 4799
mp 313 4770 4800
intro 4801
intro 4802
gen 4803
gen 4804
gen 4805
gen 4806
mp 612 4763 4807
intro 4808
imp 573 89
all 4810
= 112 17
+ 568 17
= 569 4813
+ 1 127
= 4815 3689
= 127 112
imp 4816 4817
= 3082 13
= 364 5
imp 4819 4820
all 4821
spec 46 112 963
spec 4822 17 4823
spec 4818 568 4824
* 563 17
+ 4826 127
= 4827 1
= 512 1
* 563 1
+ 4830 112
+ 4826 112
= 4831 4832
= 1 5
imp 264 4410
imp 121 4835
spec 214 5 963
spec 4836 1 4837
= 665 563
imp 4839 89
all 4840
imp 4841 89
= 562 867
imp 4843 89
all 4844
imp 4845 89
+ 3321 112
= 4847 512
+ 4830 127
= 4849 512
imp 4850 204
imp 4848 4851
imp 4846 4852
= 1030 1031
imp 4854 89
all 4855
imp 4856 89
+ 3489 127
= 4858 519
* 867 1
+ 4860 364
= 4861 519
imp 4862 204
imp 4859 4863
imp 4857 4864
all 4865
= 2416 1083
imp 4867 89
all 4868
imp 4869 89
+ 3698 364
= 4871 690
* 1031 1
+ 4873 17
= 4874 690
imp 4875 204
imp 4872 4876
imp 4870 4877
all 4878
all 4879
= 562 1790
imp 4881 89
all 4882
imp 4883 89
* 1083 5
+ 4885 112
= 4886 740
* 1083 1
+ 4888 17
= 4889 740
imp 4890 204
imp 4887 4891
imp 4884 4892
all 4893
all 4894
all 4895
= 569 717
= 572 717
imp 4898 204
imp 4897 4899
imp 567 4900
all 4901
all 4902
all 4903
all 4904
spec 581 364 963
spec 4905 127 4906
spec 4896 17 4907
spec 4880 112 4908
spec 4866 1 4909
spec 4853 5 4910
mp 4842 4911 963
mp 573 4912 963
mp 570 4913 963
mp 108 4838 4914
= 1030 867
imp 4916 89
all 4917
imp 4918 89
= 4827 512
= 4831 512
imp 4921 264
imp 4920 4922
imp 4919 4923
= 2416 1031
imp 4925 89
all 4926
imp 4927 89
+ 3489 364
= 4929 519
+ 4860 127
= 4931 519
imp 4932 204
imp 4930 4933
imp 4928 4934
all 4935
= 1888 1083
imp 4937 89
all 4938
imp 4939 89
+ 3698 512
= 4941 690
imp 4942 4876
imp 4940 4943
all 4944
all 4945
spec 4896 112 4907
spec 4946 17 4947
spec 4936 5 4948
spec 4924 1 4949
mp 567 4950 963
mp 570 4951 963
mp 573 4952 963
mp 204 4915 4953
subst 4444 5 1 4954 4446
refl 1
law 4956
subst 4834 1 5 4955 4957
refl 4813
law 4959
subst 4833 5 1 4958 4960
= 1 4847
refl 572
law 4963
subst 4962 572 364 963 4964
subst 4829 572 4813 4961 4965
subst 4828 364 4813 4966 963
mp 4814 4825 4967
mp 4812 963 4968
intro 4969
gen 4970
mp 4811 963 4971
intro 4972
dne 4973
mp 37 963 4974
intro 4975
gen 4976
mp 590 963 4977
intro 4978
dne 4979
intro 4980
mp 598 963 963
intro 4982
intro 4983
mp 600 963 4984
intro 4985
dne 4986
mp 598 4981 4987
intro 4988
mp 287 963 963
intro 4990
intro 4991
mp 600 963 4992
intro 4993
dne 4994
mp 287 4989 4995
intro 4996
mp 601 4997 963
intro 4998
mp 591 963 963
intro 5000
intro 5001
mp 593 963 5002
intro 5003
dne 5004
mp 591 4999 5005
intro 5006
mp 586 963 963
intro 5008
intro 5009
mp 593 963 5010
intro 5011
dne 5012
mp 586 5007 5013
intro 5014
mp 594 5015 963
intro 5016
intro 5017
gen 5018
gen 5019
gen 5020
gen 5021
mp 607 4809 5022
intro 5023
s 4827
+ 5025 1
= 5026 4827
imp 5027 89
all 5028
imp 5029 89
spec 181 569 963
+ 4847 1
= 5032 4827
imp 5033 89
all 5034
imp 5035 89
= 5026 4847
imp 5037 89
all 5038
imp 5039 89
* 867 112
+ 5041 364
s 5042
+ 5043 1
* 867 17
+ 5045 127
= 5044 5046
imp 5047 89
all 5048
imp 5049 89
+ 5046 1
= 5051 5
imp 5052 89
all 5053
imp 5054 89
= 5044 5
imp 5056 89
all 5057
imp 5058 89
imp 5055 5059
imp 5050 5060
* 1031 127
+ 5062 512
s 5063
+ 5064 1
= 5065 17
imp 5066 89
all 5067
imp 5068 89
= 5065 5
imp 5070 89
all 5071
imp 5072 89
imp 108 5073
imp 5069 5074
all 5075
s 569
spec 125 5077 963
spec 5076 572 5078
spec 5061 569 5079
+ 4826 563
+ 5081 1
= 5082 4847
imp 5083 89
all 5084
imp 5085 89
= 5026 5081
imp 5087 89
all 5088
imp 5089 89
+ 5041 867
= 5044 5091
imp 5092 89
all 5093
imp 5094 89
+ 5091 1
= 5096 5
imp 5097 89
all 5098
imp 5099 89
imp 5100 5059
imp 5095 5101
+ 568 561
spec 5076 5103 5078
spec 5102 572 5104
+ 4826 561
+ 5106 1
= 5107 5081
imp 5108 89
all 5109
imp 5110 89
= 5026 5106
imp 5112 89
all 5113
imp 5114 89
+ 5041 563
= 5044 5116
imp 5117 89
all 5118
imp 5119 89
+ 5116 1
= 5121 5
imp 5122 89
all 5123
imp 5124 89
imp 5125 5059
imp 5120 5126
+ 568 283
spec 5076 5128 5078
spec 5127 5103 5129
= 5077 5128
= 5025 1
imp 5132 5059
spec 110 5077 963
spec 5133 5128 5134
= 1 5106
addS 568 112
law 5137
refl 5128
law 5139
subst 5136 5128 5077 5138 5140
mp 5131 5135 5141
mp 5115 5130 5142
+ 4826 1
= 5144 4826
imp 5145 89
all 5146
imp 5147 89
+ 5041 1
= 5149 5041
imp 5150 89
all 5151
imp 5152 89
= 1030 5
imp 5154 89
all 5155
imp 5156 89
+ 5041 5
= 5121 5158
imp 5159 89
all 5160
imp 5161 89
imp 5157 5162
imp 5153 5163
+ 5062 1
= 5165 5062
imp 5166 89
all 5167
imp 5168 89
+ 5062 17
+ 5170 1
+ 5062 5
= 5171 5172
imp 5173 89
all 5174
imp 5175 89
imp 108 5176
imp 5169 5177
all 5178
* 1083 364
+ 5180 1
= 5181 112
imp 5182 89
all 5183
imp 5184 89
+ 5180 17
+ 5186 1
= 5187 135
imp 5188 89
all 5189
imp 5190 89
imp 108 5191
imp 5185 5192
all 5193
all 5194
spec 144 568 963
spec 5195 568 5196
spec 5179 283 5197
spec 5164 561 5198
spec 92 568 963
mp 5148 5199 5200
mp 567 5201 963
mp 5111 5143 5202
mp 5090 5105 5203
+ 3321 1
= 5205 4847
imp 5206 89
all 5207
imp 5208 89
= 5082 3321
imp 5210 89
all 5211
imp 5212 89
= 5096 5045
imp 5214 89
all 5215
imp 5216 89
+ 5045 1
= 5218 5
imp 5219 89
all 5220
imp 5221 89
imp 5222 5100
imp 5217 5223
+ 5062 1031
+ 5225 1
= 5226 17
imp 5227 89
all 5228
imp 5229 89
= 5226 5
imp 5231 89
all 5232
imp 5233 89
imp 108 5234
imp 5230 5235
all 5236
spec 125 5103 963
spec 5237 571 5238
spec 5224 572 5239
* 563 168
+ 5241 1
= 5242 3321
imp 5243 89
all 5244
imp 5245 89
= 5082 5241
imp 5247 89
all 5248
imp 5249 89
* 867 283
= 5096 5251
imp 5252 89
all 5253
imp 5254 89
+ 5251 1
= 5256 5
imp 5257 89
all 5258
imp 5259 89
imp 5260 5100
imp 5255 5261
* 561 6
spec 5237 5263 5238
spec 5262 571 5264
= 5103 5263
= 5081 1
imp 5267 5100
spec 110 5103 963
spec 5268 5263 5269
= 1 5241
mulS 561 5
law 5272
refl 5263
law 5274
subst 5271 5263 5103 5273 5275
mp 5266 5270 5276
mp 5250 5265 5277
= 1030 563
imp 5279 89
all 5280
imp 5281 89
= 2416 867
imp 5283 89
all 5284
imp 5285 89
= 5256 3489
imp 5287 89
all 5288
imp 5289 89
imp 3987 5290
imp 5286 5291
= 1888 1031
imp 5293 89
all 5294
imp 5295 89
* 1031 17
+ 5297 1
= 5298 3698
imp 5299 89
all 5300
imp 5301 89
imp 108 5302
imp 5296 5303
all 5304
= 1893 112
imp 5306 89
all 5307
imp 5308 89
* 1083 17
+ 5310 1
= 5311 148
imp 5312 89
all 5313
imp 5314 89
imp 108 5315
imp 5309 5316
all 5317
all 5318
spec 157 561 963
spec 5319 561 5320
spec 5305 6 5321
spec 5292 1 5322
spec 92 561 963
mp 5282 5323 5324
mp 186 5325 963
mp 5246 5278 5326
mp 5213 5240 5327
= 572 572
spec 5207 17 963
mp 5329 5330 4964
intro 5331
mp 5209 5328 5332
mp 5086 5204 5333
mp 5040 5080 5334
= 572 569
= 4847 1
imp 5337 5055
spec 110 572 963
spec 5338 569 5339
= 1 4827
refl 569
law 5342
subst 5341 569 364 963 5343
subst 5337 364 569 5344 963
mp 5336 5340 5345
mp 5036 5335 5346
mp 5030 5031 5347
intro 5348
imp 204 89
spec 559 1 963
spec 558 5 5351
mp 5350 5352 963
mp 186 5349 5353
intro 5354
dne 5355
intro 5356
intro 5357
intro 5358
gen 5359
gen 5360
gen 5361
gen 5362
gen 5363
gen 5364
mp 582 5024 5365
intro 5366
imp 4834 89
spec 210 1 963
spec 209 5 5369
imp 272 264
spec 206 5 963
spec 5371 1 5372
mp 200 5373 963
mp 204 5370 5374
imp 4410 121
spec 110 5 963
spec 5376 1 5377
subst 4834 1 5 963 4957
mp 104 5378 5379
mp 108 963 5380
intro 5381
mp 5368 5375 5382
intro 5383
gen 5384
gen 5385
mp 560 5367 5386
intro 5387
+ 5 317
= 5389 127
spec 4235 317 963
* 5 428
+ 17 5392
= 5393 1
spec 3095 317 3096
subst 5394 318 127 4784 5395
mp 5390 5391 5396
intro 5397
mp 4237 963 5398
intro 5399
gen 5400
mp 321 4776 5401
intro 5402
dne 5403
intro 5404
gen 5405
gen 5406
gen 5407
gen 5408
mp 557 5388 5409
intro 5410
= 7 127
imp 5412 89
all 5413
imp 5414 89
* 6 364
s 5416
* 5417 1
* 4068 17
s 5419
= 5418 5420
imp 5421 89
all 5422
imp 5423 89
imp 5415 5424
all 5425
imp 5426 89
all 5427
imp 204 368
imp 229 5429
all 5430
* 6 512
s 5432
* 5433 1
* 3760 17
s 5435
= 5434 5436
imp 5437 89
all 5438
imp 5439 89
imp 423 5440
all 5441
imp 5442 89
all 5443
imp 5444 89
imp 5431 5445
imp 359 5446
spec 442 17 963
spec 5447 5 5448
mp 493 5449 963
mp 500 5450 963
+ 4073 112
= 5 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 4643 5457
imp 5458 89
imp 699 3635
imp 683 5460
all 5461
all 5462
imp 5463 89
imp 5459 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
s 4778
* 427 364
+ 5471 17
* 5470 5472
+ 364 5473
= 5474 462
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 460 5479
imp 5480 89
* 796 112
s 5482
* 795 519
+ 5484 127
* 5483 5485
+ 519 5486
= 5487 521
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 518 5492
imp 5493 89
imp 528 5494
imp 511 5495
all 5496
all 5497
imp 5498 89
imp 5481 5499
imp 5500 89
s 308
* 302 127
+ 5503 5
* 5502 5504
+ 127 5505
spec 5467 5506 963
= 25 427
imp 5508 89
all 5509
imp 5510 89
imp 121 4419
spec 175 5 963
spec 5512 302 5513
= 128 427
imp 5515 89
all 5516
imp 5517 89
= 25 127
imp 5519 89
all 5520
imp 5521 89
= 113 364
imp 5523 89
all 5524
imp 5525 89
imp 3377 121
imp 5526 5527
= 128 17
imp 5529 89
all 5530
imp 5531 89
imp 108 635
imp 5532 5533
all 5534
spec 125 5 963
spec 5535 112 5536
spec 5528 302 5537
mp 5522 5538 963
* 51 127
+ 5540 1
= 5541 427
imp 5542 89
all 5543
imp 5544 89
= 128 5540
imp 5546 89
all 5547
imp 5548 89
* 51 364
= 1134 5550
imp 5551 89
all 5552
imp 5553 89
+ 5550 1
= 5555 5
imp 5556 89
all 5557
imp 5558 89
imp 5559 3377
imp 5554 5560
= 3385 17
imp 5562 89
all 5563
imp 5564 89
imp 108 3389
imp 5565 5566
all 5567
* 51 112
spec 125 112 963
spec 5568 5569 5570
spec 5561 302 5571
= 112 5569
imp 4503 3377
spec 110 112 963
spec 5574 5569 5575
= 1 5540
spec 56 112 963
refl 5569
law 5579
subst 5577 5569 112 5578 5580
mp 5573 5576 5581
mp 5549 5572 5582
= 128 127
imp 5584 89
all 5585
imp 5586 89
= 216 283
imp 5588 89
all 5589
imp 5590 89
= 216 561
imp 5592 89
all 5593
imp 5594 89
= 5555 568
imp 5596 89
all 5597
imp 5598 89
imp 3377 5599
imp 5595 5600
= 216 563
imp 5602 89
all 5603
imp 5604 89
* 51 17
+ 5606 1
= 5607 3321
imp 5608 89
all 5609
imp 5610 89
imp 108 5611
imp 5605 5612
all 5613
= 5607 148
imp 5615 89
all 5616
imp 5617 89
imp 108 5618
imp 493 5619
all 5620
all 5621
spec 157 51 963
spec 5622 168 5623
spec 5614 112 5624
spec 5601 112 5625
spec 220 17 963
mp 5591 5626 5627
spec 92 112 963
mp 5587 5628 5629
mp 5545 5583 5630
mp 5518 5539 5631
mp 5511 5514 5632
mp 460 963 5633
* 1 5504
+ 5635 127
* 5636 303
+ 5637 5
= 5506 5638
spec 5476 5636 963
s 470
* 5641 5472
+ 364 5642
* 1 5472
+ 5644 364
* 5645 428
+ 5646 17
= 5643 5647
s 4644
* 4067 512
+ 5650 5
* 5649 5651
+ 512 5652
* 1 5651
+ 5654 512
* 5655 4068
+ 5656 5
= 5653 5657
all 5658
s 4667
* 795 17
+ 5661 5
* 5660 5662
+ 17 5663
* 1 5662
+ 5665 17
* 5666 796
+ 5667 5
= 5664 5668
all 5669
all 5670
spec 455 302 963
spec 5671 127 5672
spec 5659 5 5673
spec 5648 1 5674
mp 5639 5640 5675
intro 5676
mp 5478 5634 5677
intro 5678
mp 5481 963 5679
= 4718 5486
imp 5681 89
all 5682
imp 5683 89
= 690 4159
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 4157 5689
imp 5690 89
* 4153 1
= 5692 5
imp 5693 89
all 5694
imp 5695 89
+ 690 5
= 5697 4159
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 4157 5702
imp 5703 89
imp 5696 5704
imp 5691 5705
+ 5650 112
* 5420 5707
* 561 690
s 5709
= 169 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 17
= 740 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
* 5710 1
= 5724 5
imp 5725 89
all 5726
imp 5727 89
+ 740 5
= 5729 5716
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 5714 5734
imp 5735 89
imp 5728 5736
imp 5723 5737
all 5738
= 169 3797
imp 5740 89
all 5741
imp 5742 89
+ 3802 17
= 717 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
* 3797 1
= 5752 5
imp 5753 89
all 5754
imp 5755 89
+ 717 5
= 5757 5744
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5743 5762
imp 5763 89
imp 5756 5764
imp 5751 5765
all 5766
all 5767
= 724 462
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 460 5773
imp 5774 89
+ 724 5
= 5776 462
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 460 5781
imp 5782 89
imp 474 5783
imp 5775 5784
all 5785
all 5786
all 5787
spec 488 512 963
spec 5788 364 5789
spec 5768 5 5790
spec 5739 1 5791
spec 5706 5708 5792
mp 528 5793 963
= 4718 5483
imp 5795 89
all 5796
imp 5797 89
* 1011 127
s 5799
= 5692 5800
imp 5801 89
all 5802
imp 5803 89
* 5800 5
= 5692 5805
imp 5806 89
all 5807
imp 5808 89
imp 5804 5809
= 5724 17
imp 5811 89
all 5812
imp 5813 89
= 5724 69
imp 5815 89
all 5816
imp 5817 89
imp 5814 5818
all 5819
spec 249 5417 963
spec 5820 5420 5821
spec 5810 5707 5822
* 6 519
s 5824
* 5825 1
= 5826 5800
imp 5827 89
all 5828
imp 5829 89
imp 1152 5830
spec 5831 5 963
mp 511 5832 963
mp 5798 5823 5833
mp 5684 5794 5834
intro 5835
intro 5836
gen 5837
gen 5838
mp 5498 5680 5839
intro 5840
mp 5501 5507 5841
intro 5842
mp 5469 963 5843
intro 5844
gen 5845
mp 5428 5451 5846
intro 5847
dne 5848
intro 5849
intro 5850
intro 5851
gen 5852
gen 5853
gen 5854
gen 5855
mp 552 5411 5856
intro 5857
mp 460 963 963
intro 5859
intro 5860
mp 468 963 5861
intro 5862
dne 5863
mp 460 963 5864
mp 466 963 963
intro 5866
intro 5867
mp 468 963 5868
intro 5869
dne 5870
+ 512 17
= 5872 5452
imp 5873 89
all 5874
imp 5875 89
= 4644 17
imp 5877 89
all 5878
+ 519 112
+ 801 127
= 5880 5881
imp 5882 89
all 5883
imp 5884 89
* 8 4068
+ 5886 112
= 5872 5887
spec 5883 8 963
* 18 796
+ 5890 127
= 3689 5891
* 5 4068
+ 5893 112
= 1 519
refl 512
law 5896
subst 5895 512 5894 963 5897
* 17 796
+ 5899 127
+ 5900 1
= 5901 5891
* 796 5
= 1 5903
refl 4644
law 5905
subst 5904 4644 17 963 5906
subst 2808 17 4644 5907 3016
+ 5900 5903
= 5909 1
* 127 364
* 1 5911
* 1 364
* 5 5911
* 5 364
+ 5915 112
+ 5914 5916
+ 5 5917
+ 5913 5918
+ 5912 5919
+ 1 5920
= 1 5891
= 5891 1
+ 5914 5915
+ 5 5924
+ 5913 5925
+ 5912 5926
+ 1 5927
+ 5928 112
* 364 512
* 5 5930
* 5 512
* 17 5930
* 17 512
+ 5933 5934
+ 17 5935
+ 5932 5936
+ 5931 5937
+ 5 5938
+ 5939 127
= 5940 1
+ 5927 112
+ 1 5942
+ 5938 127
+ 5 5944
= 5945 8
= 5944 1
+ 5926 112
+ 5912 5948
+ 5937 127
+ 5931 5950
+ 5931 1
= 5951 5952
= 5950 1
+ 5925 112
+ 5913 5955
+ 5936 127
+ 5932 5957
+ 5932 1
= 5958 5959
= 5957 1
+ 5924 112
+ 5 5962
+ 5935 127
+ 17 5964
= 5965 25
+ 5935 1
+ 5934 1
+ 5933 5968
= 5967 5969
* 512 519
* 112 5971
+ 5972 5
+ 5973 1
+ 5972 8
= 5974 5975
all 5976
spec 23 5914 963
spec 5977 5915 5978
spec 5970 112 5979
refl 5963
law 5981
subst 5966 5962 5917 5980 5982
+ 5936 1
+ 17 5967
= 5984 5985
spec 3160 5924 3161
spec 5986 112 5987
subst 5961 5963 5918 5983 5988
refl 5956
law 5990
subst 5960 5955 5918 5989 5991
+ 5937 1
+ 5932 5984
= 5993 5994
* 17 519
+ 5996 5
+ 5997 1
+ 5996 8
= 5998 5999
all 6000
spec 23 5913 963
spec 6001 5925 6002
spec 5995 112 6003
subst 5954 5956 5919 5992 6004
refl 5949
law 6006
subst 5953 5948 5919 6005 6007
+ 5938 1
+ 5931 5993
= 6009 6010
* 17 5971
+ 6012 5
+ 6013 1
+ 6012 8
= 6014 6015
all 6016
spec 23 5912 963
spec 6017 5926 6018
spec 6011 112 6019
subst 5947 5949 5920 6008 6020
refl 5943
law 6022
subst 5946 5942 5920 6021 6023
+ 5939 1
+ 5 6009
= 6025 6026
spec 22 5927 3034
spec 6027 112 6028
subst 5941 5943 5921 6024 6029
= 5891 4815
= 5890 1
+ 5911 364
+ 51 6033
* 13 6034
+ 5930 512
+ 51 6036
* 3031 6037
= 6038 1
+ 5912 5913
+ 1 6040
+ 6041 5925
+ 5931 5932
+ 5 6043
+ 6044 5936
= 6045 1
+ 6040 5925
+ 1 6047
+ 6043 5936
+ 5 6049
= 6050 8
+ 6043 1
+ 5931 5959
= 6052 6053
spec 6017 5913 6018
spec 6054 5925 6055
refl 6048
law 6057
subst 6051 6047 5927 6056 6058
+ 6044 1
+ 5 6052
= 6060 6061
spec 22 6040 3034
spec 6062 5925 6063
subst 6046 6048 5928 6059 6064
* 1 6034
* 5 6034
+ 6066 6067
* 5 6037
* 17 6037
+ 6069 6070
= 6071 1
+ 6041 6067
+ 6044 6070
= 6074 6060
= 6070 1
* 5 51
* 5 6033
+ 6077 6078
* 17 51
* 17 6036
+ 6080 6081
= 6082 1
+ 5 6078
+ 17 6081
= 6085 25
+ 5930 1
* 17 6087
+ 5933 70
= 6088 6089
* 112 8
+ 148 238
= 6091 6092
all 6093
spec 74 5 963
spec 6094 5911 6095
spec 6090 364 6096
refl 6084
law 6098
subst 6086 6078 5924 6097 6099
+ 1 6081
= 6082 6101
spec 53 5 963
refl 6079
law 6104
subst 6102 6077 5 6103 6105
subst 6083 6084 5925 6100 6106
* 17 216
+ 6080 70
= 6108 6109
spec 6094 51 6095
spec 6110 6033 6111
subst 6076 6079 5925 6107 6112
refl 6073
law 6114
subst 6075 6067 5925 6113 6115
+ 1 6070
= 6071 6117
= 6069 1
* 1 6033
+ 52 6120
* 5 6036
+ 6077 6122
= 6123 1
+ 1 6120
+ 5 6122
= 6126 8
* 5 6087
+ 5931 59
= 6128 6129
spec 74 1 963
spec 73 5911 6131
spec 6130 364 6132
refl 6125
law 6134
subst 6127 6120 6040 6133 6135
+ 1 6122
= 6123 6137
spec 53 1 963
refl 6121
law 6140
subst 6138 52 1 6139 6141
subst 6124 6125 6041 6136 6142
* 5 216
+ 6077 59
= 6144 6145
spec 73 51 6131
spec 6146 6033 6147
subst 6119 6121 6041 6143 6148
refl 6068
law 6150
subst 6118 6066 6041 6149 6151
subst 6072 6073 6042 6116 6152
* 3031 1
+ 59 70
= 6154 6155
spec 80 1 963
spec 79 5 6157
spec 6156 6034 6158
subst 6039 6068 6042 6153 6159
subst 6039 6042 5928 6065 6160
* 13 4068
* 3031 796
= 6163 6154
= 796 1
+ 6033 51
+ 6036 51
= 6167 1
+ 51 364
+ 5911 6169
+ 5930 216
+ 51 6087
= 6171 6172
+ 5971 8
+ 5971 1
+ 5 6175
= 6174 6176
all 6177
spec 34 5911 963
spec 6178 51 6179
spec 6173 364 6180
+ 364 51
+ 5911 6182
+ 512 51
+ 5930 6184
= 6185 6087
+ 1 512
= 3385 6187
spec 15 364 963
spec 6188 51 6189
refl 6183
law 6191
subst 6186 6182 6169 6190 6192
+ 6036 1
+ 5930 3385
= 6194 6195
+ 5971 5
+ 6197 1
= 6198 6174
all 6199
spec 23 5911 963
spec 6200 364 6201
spec 6196 51 6202
subst 6168 6183 6170 6193 6203
subst 6168 6170 6034 6181 6204
s 6033
= 1 6167
+ 6033 0
s 6208
+ 6036 0
s 6210
= 6211 193
add0 6033
law 6213
refl 6209
law 6215
subst 6212 6208 6033 6214 6216
addS 6033 0
law 6218
subst 6168 6209 6206 6217 6219
refl 6166
law 6221
subst 6207 6166 6206 6220 6222
= 796 193
= 795 1
+ 51 127
* 6226 364
* 6169 512
= 6228 1
+ 364 5911
spec 6188 5911 6189
+ 5550 5911
+ 750 5930
+ 1 5930
= 6233 6234
spec 56 364 963
refl 6232
law 6237
subst 6235 5550 364 6236 6238
* 6169 1
* 364 1
+ 55 6241
= 6240 6242
+ 51 5
* 6244 1
+ 55 59
= 6245 6246
all 6247
spec 80 51 963
spec 6248 127 6249
spec 6243 364 6250
subst 6229 6232 6230 6239 6251
subst 6229 6230 6033 6231 6252
* 1 512
= 795 6254
= 563 1
+ 127 51
spec 3083 51 3084
= 1 6182
= 6182 1
+ 127 0
s 6261
+ 364 0
s 6263
= 6264 193
add0 127
law 6266
refl 6262
law 6268
subst 6265 6261 127 6267 6269
addS 127 0
law 6271
subst 6260 6262 561 6270 6272
refl 6257
law 6274
subst 6259 6257 561 6273 6275
subst 6256 6257 6226 6258 6276
refl 4067
law 6278
subst 6255 561 6226 6277 6279
subst 6225 6227 6033 6253 6280
refl 4068
law 6282
subst 6224 4067 6033 6281 6283
subst 6165 6206 6166 6223 6284
subst 6165 6166 6034 6205 6285
refl 6162
law 6287
subst 6164 4068 6034 6286 6288
= 5890 801
refl 5886
law 6291
subst 6290 8 13 3097 6292
subst 6032 6162 6035 6289 6293
subst 6032 6035 5928 6161 6294
refl 5887
law 6296
subst 6031 5886 5928 6295 6297
subst 5923 5929 5921 6030 6298
subst 5922 5887 5921 6299 6297
+ 5918 6041
+ 5934 127
+ 5933 6302
+ 17 6303
+ 6304 6044
= 6305 1
+ 5913 5917
+ 5912 6307
+ 1 6308
+ 5 6309
+ 5932 6303
+ 5931 6311
+ 5 6312
+ 17 6313
= 6314 1
+ 5 6308
+ 1 6316
+ 17 6312
+ 5 6318
= 6319 8
= 6318 1
+ 5 6307
+ 5912 6322
+ 17 6311
+ 5931 6324
= 6325 5952
+ 17 5959
+ 5932 25
= 6327 6328
spec 3117 5913 3118
spec 6329 5917 6330
refl 6323
law 6332
subst 6326 6322 5919 6331 6333
+ 17 5952
+ 5931 25
= 6335 6336
spec 3117 5912 3118
spec 6337 6307 6338
subst 6321 6323 5920 6334 6339
refl 6317
law 6341
subst 6320 6316 5920 6340 6342
spec 32 6308 3119
subst 6315 6317 5921 6343 6344
+ 5917 6041
+ 5 6346
+ 6303 6044
+ 17 6348
= 6349 25
= 6348 1
+ 5913 5916
+ 5912 6352
+ 1 6353
+ 5914 6354
+ 5932 6302
+ 5931 6356
+ 5 6357
+ 5933 6358
= 6359 1
+ 5914 6353
+ 1 6361
+ 5933 6357
+ 5 6363
= 6364 8
= 6363 1
+ 5914 6352
+ 5912 6367
+ 5933 6356
+ 5931 6369
= 6370 5952
+ 5933 5959
+ 5933 1
+ 5932 6373
= 6372 6374
+ 5972 1
+ 5 6376
= 5975 6377
all 6378
spec 34 5914 963
spec 6379 5913 6380
spec 6375 5916 6381
refl 6368
law 6383
subst 6371 6367 6307 6382 6384
+ 5933 5952
+ 5931 6373
= 6386 6387
spec 6379 5912 6380
spec 6388 6352 6389
subst 6366 6368 6308 6385 6390
refl 6362
law 6392
subst 6365 6361 6308 6391 6393
+ 5933 8
+ 5 6373
= 6395 6396
spec 6379 1 6380
spec 6397 6353 6398
subst 6360 6362 6309 6394 6399
+ 5916 6041
+ 5914 6401
+ 6302 6044
+ 5933 6403
= 6404 6373
= 6403 1
+ 5913 112
+ 5912 6407
+ 1 6408
+ 5915 6409
+ 5932 127
+ 5931 6411
+ 5 6412
+ 5934 6413
= 6414 1
+ 5915 6408
+ 1 6416
+ 5934 6412
+ 5 6418
= 6419 8
= 6418 1
+ 5915 6407
+ 5912 6422
+ 5934 6411
+ 5931 6424
= 6425 5952
+ 5934 5959
+ 5932 5968
= 6427 6428
* 112 519
+ 6430 8
+ 6430 1
+ 5 6432
= 6431 6433
all 6434
spec 34 5915 963
spec 6435 5913 6436
spec 6429 112 6437
refl 6423
law 6439
subst 6426 6422 6352 6438 6440
+ 5934 5952
+ 5931 5968
= 6442 6443
spec 6435 5912 6436
spec 6444 6407 6445
subst 6421 6423 6353 6441 6446
refl 6417
law 6448
subst 6420 6416 6353 6447 6449
+ 5934 8
+ 5 5968
= 6451 6452
spec 6435 1 6436
spec 6453 6408 6454
subst 6415 6417 6354 6450 6455
+ 112 6041
+ 5915 6457
+ 127 6044
+ 5934 6459
= 6460 5968
= 6459 1
+ 112 6040
+ 1 6463
+ 127 6043
+ 5 6465
= 6466 8
= 6465 1
+ 112 5913
+ 5912 6469
+ 127 5932
+ 5931 6471
= 6472 5952
= 128 4815
spec 15 112 963
spec 6474 5913 6475
refl 6470
law 6477
subst 6473 6469 6407 6476 6478
+ 127 5952
+ 5931 128
= 6480 6481
+ 364 8
+ 5 1134
= 6483 6484
all 6485
spec 34 112 963
spec 6486 5912 6487
spec 6482 5913 6488
subst 6468 6470 6408 6479 6489
refl 6464
law 6491
subst 6467 6463 6408 6490 6492
+ 127 8
+ 5 128
= 6494 6495
spec 6486 1 6487
spec 6496 6040 6497
subst 6462 6464 6409 6493 6498
refl 6458
law 6500
subst 6461 6457 6409 6499 6501
+ 6302 1
+ 5934 128
= 6503 6504
+ 6430 5
+ 6506 1
= 6507 6431
all 6508
spec 23 5915 963
spec 6509 112 6510
spec 6505 6041 6511
subst 6406 6458 6410 6502 6512
subst 6406 6410 6354 6456 6513
refl 6402
law 6515
subst 6405 6401 6354 6514 6516
+ 6303 1
+ 5933 6503
= 6518 6519
spec 5977 5916 5978
spec 6520 6041 6521
subst 6351 6402 6355 6517 6522
subst 6351 6355 6309 6400 6523
refl 6347
law 6525
subst 6350 6346 6309 6524 6526
+ 6304 1
+ 17 6518
= 6528 6529
spec 3160 5917 3161
spec 6530 6041 6531
subst 6306 6347 6310 6527 6532
subst 6306 6310 5921 6345 6533
+ 5918 4644
+ 6304 5903
= 6536 6528
= 5903 1
* 6034 1
* 6037 5
= 6540 1
* 6033 1
+ 55 6542
* 51 5
* 6036 5
+ 6544 6545
= 6546 1
+ 1 6542
+ 5 6545
= 6549 8
= 6545 1
* 5911 1
+ 6552 6241
* 5930 5
* 512 5
+ 6554 6555
= 6556 1
+ 5912 6241
+ 5931 6555
= 6559 5952
* 512 1
= 6561 6254
spec 66 364 963
spec 6562 1 6563
refl 6558
law 6565
subst 6560 6241 5913 6564 6566
+ 1 6555
= 6556 6568
= 6554 1
* 127 5913
* 364 5932
= 6572 1
* 1 127
* 6574 364
* 5915 1
* 5 6241
= 6576 6577
spec 86 1 963
spec 85 127 6579
spec 6578 364 6580
* 127 1
* 6582 364
* 364 5
* 6584 512
= 6585 6254
= 6241 5913
spec 66 127 963
spec 6587 1 6588
refl 6583
law 6590
subst 6586 6582 6574 6589 6591
= 1 6585
* 6584 1
* 364 59
= 6594 6595
* 6555 1
* 512 59
= 6597 6598
all 6599
spec 86 127 963
spec 6600 1 6601
spec 6596 364 6602
subst 6593 6583 6571 6603 6591
subst 6573 6583 6575 6592 6604
subst 6573 6575 5912 6581 6605
* 127 6241
* 364 6555
= 6608 6241
refl 6607
law 6610
subst 6609 6241 5913 6564 6611
* 5930 1
* 364 6561
= 6613 6614
spec 6600 364 6601
spec 6615 1 6616
subst 6570 6607 6571 6612 6617
subst 6570 6571 5912 6606 6618
refl 6553
law 6620
subst 6569 6552 5912 6619 6621
subst 6557 6558 6040 6567 6622
* 6036 1
+ 6613 6561
= 6624 6625
* 6197 1
* 5971 1
+ 6628 59
= 6627 6629
all 6630
spec 80 5911 963
spec 6631 364 6632
spec 6626 1 6633
subst 6551 6553 6040 6623 6634
refl 6548
law 6636
subst 6550 6542 6040 6635 6637
+ 1 6545
= 6546 6639
spec 56 1 963
refl 6543
law 6642
subst 6640 55 1 6641 6643
subst 6547 6548 6041 6638 6644
* 6037 1
+ 55 6624
= 6646 6647
spec 6248 6033 6249
spec 6648 1 6649
subst 6541 6543 6041 6645 6650
= 5903 64
subst 6652 4068 6034 6286 5906
subst 6538 6539 6041 6651 6653
refl 6535
law 6655
subst 6537 4644 6041 6654 6656
+ 1 5903
= 5909 6658
= 5900 1
= 5900 4815
= 5899 1
= 5899 70
refl 5893
law 6664
subst 6663 4068 6034 6286 6665
subst 6662 6067 5925 6113 6666
refl 5894
law 6668
subst 6661 5893 5925 6667 6669
subst 6660 5955 5918 5989 6670
+ 5894 4644
refl 6672
law 6673
subst 6659 5894 5918 6671 6674
subst 5910 6535 6301 6657 6675
subst 5910 6301 5921 6534 6676
subst 5910 5921 5887 6300 6677
subst 5902 4644 17 5908 6678
subst 5892 5894 512 5898 6679
mp 5888 5889 6680
intro 6681
mp 5885 963 6682
intro 6683
gen 6684
mp 5879 963 6685
intro 6686
dne 6687
mp 5876 963 6688
intro 6689
gen 6690
mp 465 5871 6691
intro 6692
dne 6693
mp 479 5865 6694
intro 6695
intro 6696
intro 6697
gen 6698
gen 6699
gen 6700
gen 6701
gen 6702
mp 489 5858 6703
intro 6704
* 127 112
+ 6706 17
* 666 6707
+ 112 6708
= 6709 1
* 5 112
* 1 6711
* 17 112
* 1 6713
* 112 112
* 17 6715
* 1 6716
+ 17 6713
+ 5 6718
+ 6717 6719
+ 6714 6720
+ 6712 6721
+ 64 6722
* 5 6707
+ 6724 112
* 6725 561
+ 6726 17
= 1 6727
= 6727 1
+ 6717 6718
+ 6714 6730
+ 6712 6731
+ 64 6732
+ 6733 5
* 5 17
* 17 127
* 5 6736
* 112 127
* 5 6738
* 127 127
* 112 6740
* 5 6741
+ 112 6738
+ 6742 6743
+ 6739 6744
+ 6737 6745
+ 6735 6746
+ 6747 17
= 6748 1
+ 6732 5
+ 64 6750
+ 6746 17
+ 6735 6752
+ 6735 1
= 6753 6754
= 6752 1
+ 6731 5
+ 6712 6757
+ 6745 17
+ 6737 6759
+ 6737 1
= 6760 6761
= 6759 1
+ 6730 5
+ 6714 6764
+ 6744 17
+ 6739 6766
+ 6739 1
= 6767 6768
= 6766 1
+ 6718 5
+ 6717 6771
+ 6743 17
+ 6742 6773
+ 6742 1
= 6774 6775
= 6773 1
+ 5 6713
+ 17 6778
+ 112 25
+ 17 113
= 6780 6781
all 6496
spec 34 17 963
spec 6783 5 6784
spec 6782 6713 6785
+ 6713 5
+ 17 6787
+ 6738 17
+ 112 6789
= 6790 113
+ 6738 1
+ 1 6738
= 6792 6793
spec 15 6713 963
spec 6794 5 6795
refl 6788
law 6797
subst 6791 6787 6778 6796 6798
+ 6743 1
+ 112 6792
= 6800 6801
+ 1077 1
= 6803 6494
all 6804
spec 23 17 963
spec 6805 6713 6806
spec 6802 5 6807
subst 6777 6788 6779 6799 6808
subst 6777 6779 6719 6786 6809
refl 6772
law 6811
subst 6776 6771 6719 6810 6812
+ 6744 1
+ 6742 6800
= 6814 6815
* 364 364
* 127 6817
* 17 6818
+ 6819 5
+ 6820 1
+ 6819 8
= 6821 6822
all 6823
spec 23 6717 963
spec 6824 6718 6825
spec 6816 5 6826
subst 6770 6772 6720 6813 6827
refl 6765
law 6829
subst 6769 6764 6720 6828 6830
+ 6745 1
+ 6739 6814
= 6832 6833
* 17 5911
+ 6835 5
+ 6836 1
+ 6835 8
= 6837 6838
all 6839
spec 23 6714 963
spec 6840 6730 6841
spec 6834 5 6842
subst 6763 6765 6721 6831 6843
refl 6758
law 6845
subst 6762 6757 6721 6844 6846
+ 6746 1
+ 6737 6832
= 6848 6849
* 112 364
* 17 6851
+ 6852 5
+ 6853 1
+ 6852 8
= 6854 6855
all 6856
spec 23 6712 963
spec 6857 6731 6858
spec 6850 5 6859
subst 6756 6758 6722 6847 6860
refl 6751
law 6862
subst 6755 6750 6722 6861 6863
+ 6747 1
+ 6735 6848
= 6865 6866
+ 6787 1
+ 6713 8
= 6868 6869
all 6870
spec 23 64 963
spec 6871 6732 6872
spec 6867 5 6873
subst 6749 6751 6723 6864 6874
= 6727 42
= 6726 1
+ 6714 17
+ 64 6878
+ 51 112
* 6879 6880
+ 6739 112
+ 6735 6882
* 6883 6226
= 6884 1
+ 64 6712
+ 6886 6731
+ 6735 6737
+ 6888 1
+ 6735 6761
= 6889 6890
spec 6871 6712 6872
spec 6891 6731 6892
* 64 6880
* 6878 6880
+ 6894 6895
* 6735 6226
* 6882 6226
+ 6897 6898
= 6899 1
+ 6886 6895
+ 6888 6898
= 6902 6889
= 6898 1
+ 6714 6717
+ 6905 6718
+ 6739 6742
+ 6907 1
+ 6739 6775
= 6908 6909
spec 6840 6717 6841
spec 6910 6718 6911
* 6714 6880
* 17 6880
+ 6913 6914
* 6739 6226
* 112 6226
+ 6916 6917
= 6918 1
+ 6905 6914
+ 6907 6917
= 6921 6908
= 6917 1
+ 6080 6713
* 112 51
+ 6925 6738
= 6926 6793
spec 53 17 963
refl 6924
law 6929
subst 6927 6080 17 6928 6930
* 112 216
+ 6925 238
= 6932 6933
* 127 8
* 127 5
+ 6936 6582
= 6935 6937
all 6938
spec 74 17 963
spec 6939 51 6940
spec 6934 112 6941
subst 6923 6924 6718 6931 6942
refl 6920
law 6944
subst 6922 6914 6718 6943 6945
+ 1 6917
= 6918 6947
= 6916 1
* 6714 51
* 6714 112
+ 6950 6951
* 6739 51
* 6739 127
+ 6953 6954
= 6955 1
+ 6714 6951
+ 6739 6954
= 6958 6768
= 6954 1
* 6713 112
* 1 6961
* 6738 127
* 5 6963
= 6964 59
* 6738 1
* 112 6582
= 6966 6967
* 6936 1
* 127 59
= 6969 6970
all 6971
spec 86 17 963
spec 6972 112 6973
spec 6968 112 6974
refl 6962
law 6976
subst 6965 6961 6716 6975 6977
* 6739 1
* 5 6966
= 6979 6980
spec 85 6713 6579
spec 6981 112 6982
subst 6960 6962 6717 6978 6983
refl 6957
law 6985
subst 6959 6951 6717 6984 6986
+ 1 6954
= 6955 6988
spec 53 6714 963
refl 6952
law 6991
subst 6989 6950 6714 6990 6992
subst 6956 6957 6905 6987 6993
* 6739 216
+ 6953 6979
= 6995 6996
* 6835 8
* 6835 5
* 6835 1
+ 6999 7000
= 6998 7001
all 7002
spec 74 6714 963
spec 7003 51 7004
spec 6997 112 7005
subst 6949 6952 6905 6994 7006
refl 6915
law 7008
subst 6948 6913 6905 7007 7009
subst 6919 6920 6906 6946 7010
* 6882 1
+ 6979 238
= 7012 7013
* 6836 1
+ 7000 59
= 7015 7016
all 7017
spec 80 6714 963
spec 7018 17 7019
spec 7014 6880 7020
subst 6904 6915 6906 7011 7021
subst 6904 6906 6731 6912 7022
refl 6901
law 7024
subst 6903 6895 6731 7023 7025
+ 1 6898
= 6899 7027
= 6897 1
* 64 51
* 64 112
+ 7030 7031
* 6735 51
* 6735 127
+ 7033 7034
= 7035 1
+ 64 7031
+ 6735 7034
= 7038 6754
* 6735 1
* 5 70
= 7040 7041
spec 85 5 6579
spec 7042 112 7043
refl 7037
law 7045
subst 7039 7031 6712 7044 7046
+ 1 7034
= 7035 7048
spec 53 64 963
refl 7032
law 7051
subst 7049 7030 64 7050 7052
subst 7036 7037 6886 7047 7053
* 6735 216
+ 7033 7040
= 7055 7056
* 6713 8
* 6713 5
* 6713 1
+ 7059 7060
= 7058 7061
all 7062
spec 74 64 963
spec 7063 51 7064
spec 7057 112 7065
subst 7029 7032 6886 7054 7066
refl 6896
law 7068
subst 7028 6894 6886 7067 7069
subst 6900 6901 6887 7026 7070
* 6883 1
+ 7040 7012
= 7072 7073
* 6787 1
+ 7060 59
= 7075 7076
all 7077
spec 80 64 963
spec 7078 6878 7079
spec 7074 6880 7080
subst 6885 6896 6887 7071 7081
subst 6885 6887 6733 6893 7082
* 6879 283
* 6883 561
= 7085 7072
= 561 1
+ 112 51
spec 6474 51 6475
= 1 6257
= 6257 1
+ 112 0
s 7092
= 6262 193
add0 112
law 7095
refl 7093
law 7097
subst 7094 7092 112 7096 7098
addS 112 0
law 7100
subst 7091 7093 283 7099 7101
refl 7088
law 7103
subst 7090 7088 283 7102 7104
subst 7087 7088 6880 7089 7105
refl 7084
law 7107
subst 7086 283 6880 7106 7108
* 1 561
= 6726 7110
= 6725 1
+ 64 6714
+ 7113 17
+ 6735 6739
+ 7115 1
+ 6735 6768
= 7116 7117
spec 6871 6714 6872
spec 7118 17 7119
= 6725 3689
= 6724 1
* 1 6778
* 5 25
+ 6735 59
= 7124 7125
spec 73 5 6131
spec 7126 6713 7127
= 6724 59
= 6707 1
= 6707 42
= 6582 6574
spec 66 112 963
spec 7132 17 7133
refl 445
law 7135
subst 7131 348 6713 7134 7136
subst 7130 6787 6778 6796 7137
refl 448
law 7139
subst 7129 445 6778 7138 7140
subst 7122 7123 7113 7128 7141
refl 449
law 7143
subst 7121 448 7113 7142 7144
subst 7112 7114 6879 7120 7145
refl 450
law 7147
subst 7111 449 6879 7146 7148
subst 6877 7084 6881 7109 7149
subst 6877 6881 6733 7083 7150
refl 451
law 7152
subst 6876 450 6733 7151 7153
subst 6729 6734 6723 6875 7154
subst 6728 451 6723 7155 7153
+ 6717 6778
+ 6714 7157
+ 6712 7158
+ 64 7159
+ 17 7160
+ 17 6738
+ 6742 7162
+ 6739 7163
+ 6737 7164
+ 6735 7165
+ 112 7166
= 7167 1
+ 17 7159
+ 64 7169
+ 112 7165
+ 6735 7171
= 7172 6754
= 7171 1
+ 17 7158
+ 6712 7175
+ 112 7164
+ 6737 7177
= 7178 6761
= 7177 1
+ 17 7157
+ 6714 7181
+ 112 7163
+ 6739 7183
= 7184 6768
= 7183 1
+ 6717 6779
+ 112 7162
+ 6742 7188
= 7189 6775
refl 7187
law 7191
subst 7190 6779 6719 6786 7192
+ 112 6775
+ 6742 113
= 7194 7195
spec 6783 6717 6784
spec 7196 6778 7197
subst 7186 7187 6720 7193 7198
refl 7182
law 7200
subst 7185 7181 6720 7199 7201
+ 112 6768
+ 6739 113
= 7203 7204
spec 6783 6714 6784
spec 7205 7157 7206
subst 7180 7182 6721 7202 7207
refl 7176
law 7209
subst 7179 7175 6721 7208 7210
+ 112 6761
+ 6737 113
= 7212 7213
spec 6783 6712 6784
spec 7214 7158 7215
subst 7174 7176 6722 7211 7216
refl 7170
law 7218
subst 7173 7169 6722 7217 7219
+ 112 6754
+ 6735 113
= 7221 7222
spec 6783 64 6784
spec 7223 7159 7224
subst 7168 7170 6723 7220 7225
= 6709 113
= 6708 1
* 1 112
+ 1 7229
+ 51 7230
* 7231 6778
* 5 127
+ 5 7233
+ 51 7234
* 7235 7162
= 7236 1
+ 6712 6905
+ 64 7238
+ 6778 7239
+ 6737 6907
+ 6735 7241
+ 7162 7242
= 7243 1
+ 6717 6713
+ 6714 7245
+ 6712 7246
+ 64 7247
+ 5 7248
+ 6742 6738
+ 6739 7250
+ 6737 7251
+ 6735 7252
+ 17 7253
= 7254 1
+ 5 7247
+ 64 7256
+ 17 7252
+ 6735 7258
= 7259 6754
= 7258 1
+ 5 7246
+ 6712 7262
+ 17 7251
+ 6737 7264
= 7265 6761
= 7264 1
+ 5 7245
+ 6714 7268
+ 17 7250
+ 6739 7270
= 7271 6768
+ 17 6775
+ 6742 25
= 7273 7274
spec 3117 6717 3118
spec 7275 6713 7276
refl 7269
law 7278
subst 7272 7268 7157 7277 7279
+ 17 6768
+ 6739 25
= 7281 7282
spec 3117 6714 3118
spec 7283 7245 7284
subst 7267 7269 7158 7280 7285
refl 7263
law 7287
subst 7266 7262 7158 7286 7288
+ 17 6761
+ 6737 25
= 7290 7291
spec 3117 6712 3118
spec 7292 7246 7293
subst 7261 7263 7159 7289 7294
refl 7257
law 7296
subst 7260 7256 7159 7295 7297
+ 17 6754
+ 6735 25
= 7299 7300
spec 3117 64 3118
spec 7301 7247 7302
subst 7255 7257 7160 7298 7303
+ 6713 7239
+ 5 7305
+ 6738 7242
+ 17 7307
= 7308 25
= 7307 1
+ 6713 7238
+ 64 7311
+ 6738 7241
+ 6735 7313
= 7314 6754
= 7313 1
+ 6713 6905
+ 6712 7317
+ 6738 6907
+ 6737 7319
= 7320 6761
= 7319 1
+ 6713 6717
+ 6714 7323
+ 6738 6742
+ 6739 7325
= 7326 6768
spec 6794 6717 6795
refl 7324
law 7329
subst 7327 7323 7245 7328 7330
+ 6738 6768
+ 6739 6792
= 7332 7333
+ 5911 8
+ 5911 1
+ 5 7336
= 7335 7337
all 7338
spec 34 6713 963
spec 7339 6714 7340
spec 7334 6717 7341
subst 7322 7324 7246 7331 7342
refl 7318
law 7344
subst 7321 7317 7246 7343 7345
+ 6738 6761
+ 6737 6792
= 7347 7348
spec 7339 6712 7340
spec 7349 6905 7350
subst 7316 7318 7247 7346 7351
refl 7312
law 7353
subst 7315 7311 7247 7352 7354
+ 6738 6754
+ 6735 6792
= 7356 7357
spec 7339 64 7340
spec 7358 7238 7359
subst 7310 7312 7248 7355 7360
refl 7306
law 7362
subst 7309 7305 7248 7361 7363
+ 7162 1
+ 17 6792
= 7365 7366
spec 3160 6713 3161
spec 7367 7239 7368
subst 7244 7306 7249 7364 7369
subst 7244 7249 7160 7304 7370
* 51 6778
* 7230 6778
+ 7372 7373
* 51 7162
* 7234 7162
+ 7375 7376
= 7377 1
+ 6778 7373
+ 7162 7376
= 7380 7365
= 7376 1
+ 6712 6717
+ 7113 7383
+ 6737 6742
+ 7115 7385
= 7386 1
+ 6714 7383
+ 64 7388
+ 6739 7385
+ 6735 7390
= 7391 6754
+ 6739 6761
+ 6737 6768
= 7393 7394
+ 6835 1
+ 5 7396
= 6838 7397
all 7398
spec 34 6714 963
spec 7399 6712 7400
spec 7395 6717 7401
refl 7389
law 7403
subst 7392 7388 7238 7402 7404
spec 7118 7383 7119
subst 7387 7389 7239 7405 7406
* 7229 6778
+ 7123 7408
* 5 7162
* 7233 7162
+ 7410 7411
= 7412 1
+ 7113 7408
+ 7115 7411
= 7415 7116
= 7411 1
* 7229 5
* 7229 6713
+ 7418 7419
* 7233 17
* 7233 6738
+ 7421 7422
= 7423 1
+ 6712 7419
+ 6737 7422
= 7426 6761
= 7422 1
* 112 6713
* 1 7429
* 127 6738
* 5 7431
= 7432 59
= 7431 1
* 348 112
* 6706 127
= 7436 6574
refl 7435
law 7438
subst 7437 348 6713 7134 7439
= 1 7436
* 6706 1
* 127 238
= 7442 7443
all 6596
spec 86 112 963
spec 7445 17 7446
spec 7444 112 7447
subst 7441 7435 7429 7448 7439
subst 7434 7435 6961 7440 7449
subst 7434 6961 6716 6975 7450
refl 7430
law 7452
subst 7433 7429 6716 7451 7453
* 7233 1
* 5 6582
= 7455 7456
spec 85 112 6579
spec 7457 6713 7458
subst 7428 7430 6717 7454 7459
refl 7425
law 7461
subst 7427 7419 6717 7460 7462
+ 1 7422
= 7423 7464
= 7421 1
* 1 148
* 5 146
= 7468 59
spec 7132 5 7133
refl 7467
law 7471
subst 7469 148 6711 7470 7472
spec 7457 5 7458
subst 7466 7467 6712 7473 7474
refl 7420
law 7476
subst 7465 7418 6712 7475 7477
subst 7424 7425 7383 7463 7478
* 7233 25
+ 7421 7455
= 7480 7481
* 17 364
* 7483 8
* 7483 5
* 7483 1
+ 7485 7486
= 7484 7487
all 7488
spec 74 7229 963
spec 7489 5 7490
spec 7482 6713 7491
subst 7417 7420 7383 7479 7492
refl 7414
law 7494
subst 7416 7408 7383 7493 7495
+ 1 7411
= 7412 7497
refl 7409
law 7499
subst 7498 7123 7113 7128 7500
subst 7413 7414 7384 7496 7501
* 7234 1
+ 59 7455
= 7503 7504
spec 79 7229 6157
spec 7505 6778 7506
subst 7382 7409 7384 7502 7507
subst 7382 7384 7239 7407 7508
refl 7379
law 7510
subst 7381 7373 7239 7509 7511
+ 1 7376
= 7377 7513
= 7375 1
* 51 6713
+ 6544 7516
* 51 6738
+ 5606 7518
= 7519 1
+ 5 7516
+ 17 7518
= 7522 25
spec 56 6713 963
refl 7521
law 7525
subst 7523 7516 6713 7524 7526
+ 1 7518
= 7519 7528
spec 56 5 963
refl 7517
law 7531
subst 7529 6544 5 7530 7532
subst 7520 7521 6778 7527 7533
* 51 25
+ 5606 55
= 7535 7536
* 51 8
+ 6544 55
= 7538 7539
all 7540
spec 74 51 963
spec 7541 5 7542
spec 7537 6713 7543
subst 7515 7517 6778 7534 7544
refl 7374
law 7546
subst 7514 7372 6778 7545 7547
subst 7378 7379 7240 7512 7548
* 7235 1
+ 55 7503
= 7550 7551
spec 6248 7230 6249
spec 7552 6778 7553
subst 7237 7374 7240 7549 7554
subst 7237 7240 7160 7371 7555
* 7231 445
* 7235 6707
= 7558 7550
refl 7557
law 7560
subst 7559 445 6778 7138 7561
* 1 6707
= 6708 7563
= 666 1
+ 7230 51
+ 7234 51
= 7567 1
+ 51 7229
+ 1 7569
+ 5 216
+ 51 8
= 7571 7572
spec 34 1 963
spec 33 51 7574
spec 7573 7229 7575
+ 7229 51
+ 1 7577
+ 7233 51
+ 5 7579
= 7580 8
+ 7233 1
+ 1 7233
= 7582 7583
spec 15 7229 963
spec 7584 51 7585
refl 7578
law 7587
subst 7581 7577 7569 7586 7588
+ 7234 1
+ 5 7582
= 7590 7591
spec 22 7229 3034
spec 7592 51 7593
subst 7568 7578 7570 7589 7594
subst 7568 7570 7231 7576 7595
s 7230
= 1 7567
+ 7230 0
s 7599
+ 7234 0
s 7601
= 7602 193
add0 7230
law 7604
refl 7600
law 7606
subst 7603 7599 7230 7605 7607
addS 7230 0
law 7609
subst 7568 7600 7597 7608 7610
refl 7566
law 7612
subst 7598 7566 7597 7611 7613
= 666 193
= 568 1
* 6880 1
* 6226 5
= 7618 1
+ 55 238
+ 6544 6936
= 7621 1
+ 1 238
+ 5 6936
= 7624 8
spec 7132 1 7133
refl 7623
law 7627
subst 7625 238 7229 7626 7628
+ 1 6936
= 7621 7630
refl 7620
law 7632
subst 7631 55 1 6641 7633
subst 7622 7623 7230 7629 7634
* 6226 1
+ 55 6582
= 7636 7637
spec 6248 112 6249
spec 7638 1 7639
subst 7619 7620 7230 7635 7640
= 568 64
refl 288
law 7643
subst 7642 283 6880 7106 7644
subst 7616 7617 7230 7641 7645
refl 444
law 7647
subst 7615 288 7230 7646 7648
subst 7565 7597 7566 7614 7649
subst 7565 7566 7231 7596 7650
refl 446
law 7652
subst 7564 444 7231 7651 7653
subst 7228 7557 7232 7562 7654
subst 7228 7232 7160 7556 7655
refl 447
law 7657
subst 7227 446 7160 7656 7658
subst 6710 7161 6723 7226 7659
subst 6710 6723 451 7156 7660
gen 7661
gen 7662
gen 7663
gen 7664
mp 456 6705 7665
intro 7666
imp 423 5424
all 7668
imp 7669 89
all 7670
imp 7671 89
imp 204 7672
all 7673
spec 7673 1 963
spec 92 1 963
mp 92 7675 7676
intro 7677
imp 287 5424
all 7679
imp 7680 89
all 7681
imp 7682 89
imp 379 7683
imp 7673 7684
all 7685
= 7 0
imp 7687 89
all 7688
imp 7689 89
imp 7690 434
all 7691
imp 7692 89
all 7693
imp 7694 89
imp 97 7695
ind 7673
* 6 112
s 7698
* 7699 1
* 303 0
s 7701
= 7700 7702
imp 7703 89
all 7704
imp 7705 89
imp 7690 7706
all 7707
spec 7693 0 963
spec 181 1 963
imp 97 186
imp 3947 7711
= 665 17
imp 7713 89
all 7714
imp 7715 89
imp 108 3987
imp 7716 7717
all 7718
spec 125 193 963
spec 7719 0 7720
spec 7712 1 7721
mp 7690 7722 963
spec 97 1 963
mp 97 7723 7724
mp 180 7710 7725
intro 7726
dne 7727
intro 7728
gen 7729
mp 7708 7709 7730
intro 7731
intro 7732
mp 7696 7697 7733
spec 4603 5 4604
mp 102 7735 4606
mp 379 7736 963
mp 204 963 7737
= 7 561
imp 7739 89
all 7740
imp 7741 89
* 796 17
s 7743
= 5434 7744
imp 7745 89
all 7746
imp 7747 89
imp 7742 7748
all 7749
imp 7750 89
all 7751
imp 7752 89
* 384 5
= 7754 5649
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
= 169 112
imp 7761 89
all 7762
imp 7763 89
= 113 112
imp 7765 89
all 7766
imp 7767 89
* 514 5
= 7769 5660
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 5415 7776
imp 5587 7777
imp 4101 7778
imp 4094 7779
imp 971 4148
imp 229 7781
all 7782
* 685 5
s 5692
= 7784 7785
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 379 7792
imp 4237 7793
imp 7783 7794
imp 4144 7795
all 7796
= 216 519
imp 7798 89
all 7799
imp 7800 89
= 59 690
imp 7802 89
all 7803
imp 7804 89
imp 363 7805
imp 229 7806
all 7807
* 3341 5
* 4329 1
s 7810
= 7809 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 379 7818
imp 375 7819
imp 7808 7820
imp 7801 7821
all 7822
all 7823
spec 400 112 963
spec 7824 17 7825
spec 7797 17 7826
spec 7780 5 7827
mp 359 7828 963
mp 371 7829 963
spec 92 17 963
mp 7768 7830 7831
mp 7764 7832 963
= 7 563
imp 7834 89
all 7835
imp 7836 89
* 1011 17
s 7838
= 5826 7839
imp 7840 89
all 7841
imp 7842 89
imp 7837 7843
all 7844
imp 7845 89
all 7846
imp 7847 89
= 7 867
imp 7849 89
all 7850
imp 7851 89
* 4430 1
* 1063 17
s 7854
= 7853 7855
imp 7856 89
all 7857
imp 7858 89
imp 7852 7859
all 7860
imp 7861 89
all 7862
imp 7863 89
* 127 7839
+ 7865 17
* 1011 7866
s 7867
= 5826 7868
imp 7869 89
all 7870
imp 7871 89
imp 7837 7872
all 7873
* 17 5649
+ 7875 1
spec 7862 7876 963
* 3341 1
= 7878 5
imp 7879 89
all 7880
imp 7881 89
s 5903
* 5483 7883
* 112 7883
+ 7885 5
* 796 7886
s 7887
= 1 7868
* 1011 1
s 7890
* 127 7891
+ 7892 1
* 1011 7893
s 7894
* 5800 7891
= 7895 7896
* 1063 1
s 7898
* 5 7899
+ 7900 1
* 1063 7901
s 7902
* 1063 5
s 7904
* 7905 7899
= 7903 7906
all 7907
spec 411 796 963
spec 7908 112 7909
spec 7897 5 7910
refl 7888
law 7912
subst 7889 7888 7884 7911 7913
= 1 127
imp 7915 89
* 5800 7839
= 5826 7917
imp 7918 89
all 7919
imp 7920 89
* 1063 364
s 7922
= 7878 7923
imp 7924 89
all 7925
imp 7926 89
* 7923 5
= 7878 7928
imp 7929 89
all 7930
imp 7931 89
imp 7927 7932
= 5752 17
imp 7934 89
all 7935
imp 7936 89
= 5752 69
imp 7938 89
all 7939
imp 7940 89
imp 7937 7941
all 7942
* 193 512
s 7944
spec 249 7945 963
spec 7943 5483 7946
spec 7933 7883 7947
= 7 364
imp 7949 89
all 7950
imp 7951 89
= 7853 7923
imp 7953 89
all 7954
imp 7955 89
imp 1152 7956
spec 7957 1 963
spec 209 127 5369
spec 252 1 963
spec 251 127 7960
mp 7837 7961 963
mp 3381 7959 7962
mp 7916 7963 963
mp 7952 7958 7964
mp 5830 7948 7965
mp 7921 963 7966
intro 7967
* 1063 112
s 7969
* 7923 7970
= 7853 7971
imp 7972 89
all 7973
imp 7974 89
subst 4834 1 127 963 4957
* 867 690
s 7977
* 7978 1
= 7979 5
imp 7980 89
all 7981
imp 7982 89
* 7883 5483
= 1 7917
* 5800 1
* 1 5800
= 7986 7987
spec 66 5483 963
spec 7988 7883 7989
refl 7884
law 7991
subst 7985 7884 7984 7990 7992
* 563 519
s 7994
* 7995 1
= 7996 7839
imp 7997 89
all 7998
imp 7999 89
= 7979 7970
imp 8001 89
all 8002
imp 8003 89
* 7970 5
= 7979 8005
imp 8006 89
all 8007
imp 8008 89
imp 8004 8009
* 1031 740
s 8011
* 8012 1
= 8013 17
imp 8014 89
all 8015
imp 8016 89
= 8013 69
imp 8018 89
all 8019
imp 8020 89
imp 8017 8021
all 8022
* 561 512
s 8024
spec 249 8025 963
spec 8023 7883 8026
spec 8010 5483 8027
* 8025 17
= 8029 7883
spec 7998 17 963
mp 8030 8031 963
intro 8032
mp 8000 8028 8033
subst 7983 7984 7884 7993 8034
subst 7975 127 1 7976 8035
mp 7921 963 8036
intro 8037
mp 7916 7968 8038
intro 8039
dne 8040
subst 7882 7884 7888 7914 8041
intro 8042
gen 8043
mp 7874 7877 8044
intro 8045
mp 7864 963 8046
intro 8047
gen 8048
mp 7757 963 8049
intro 8050
dne 8051
mp 7848 963 8052
intro 8053
gen 8054
mp 7760 7833 8055
intro 8056
dne 8057
mp 7753 963 8058
intro 8059
gen 8060
mp 7671 7738 8061
intro 8062
dne 8063
intro 8064
intro 8065
gen 8066
mp 7686 7734 8067
mp 7674 7678 8068
intro 8069
intro 8070
gen 8071
gen 8072
mp 443 7667 8073
intro 8074
s 148
* 17 8076
+ 8077 5
* 112 8078
s 8079
= 8080 1
* 17 17
* 5 8082
* 1 8083
* 1 17
+ 8085 6735
+ 8084 8086
+ 51 8087
s 348
* 8089 8076
= 1 8090
= 8090 1
+ 51 6735
+ 51 8085
* 8093 8094
+ 51 6713
+ 51 6711
* 8096 8097
= 8098 1
+ 8084 6735
+ 8094 8100
* 5 6716
+ 8102 6713
+ 8097 8103
= 8104 1
+ 8085 8100
+ 51 8106
+ 6711 8103
+ 51 8108
= 8109 216
+ 8102 1
+ 6711 8111
+ 6711 1
+ 8102 8113
= 8112 8114
+ 6736 8
+ 6736 1
+ 5 8117
= 8116 8118
all 8119
spec 34 8085 963
spec 8120 8084 8121
spec 8115 6735 8122
refl 8107
law 8124
subst 8110 8106 8087 8123 8125
+ 8097 1
+ 51 8113
= 8127 8128
+ 6244 1
= 8130 7572
all 8131
spec 23 51 963
spec 8132 8085 8133
spec 8129 8100 8134
subst 8105 8107 8088 8126 8135
* 51 8094
* 6735 8094
+ 8137 8138
* 51 8097
* 6713 8097
+ 8140 8141
= 8142 1
+ 8094 8138
+ 8097 8141
= 8145 8127
= 8141 1
+ 6735 8084
+ 6713 1
+ 1 6713
= 8149 8150
spec 15 6735 963
spec 8151 8084 8152
* 6735 8085
+ 7033 8154
* 6713 51
* 6713 6711
+ 8156 8157
= 8158 1
+ 6735 8154
+ 6713 8157
= 8161 8149
= 8157 1
* 1 8082
* 5 8164
* 5 6715
* 17 8166
= 8167 1
* 64 8082
spec 7042 8082 7043
* 59 8082
* 69 6715
* 1 6715
= 8172 8173
= 70 8085
spec 66 5 963
spec 8175 1 8176
refl 8171
law 8178
subst 8174 59 64 8177 8179
= 1 8172
* 148 1
* 112 59
= 8182 8183
all 8184
spec 86 5 963
spec 8185 1 8186
spec 84 8082 8187
subst 8181 8171 8165 8188 8179
subst 8168 8171 8169 8180 8189
subst 8168 8169 8084 8170 8190
* 17 8085
* 5 8192
* 112 6711
* 17 8194
= 8195 70
= 8194 1
* 8085 17
* 6711 1
* 5 238
= 8199 8200
spec 85 17 6579
spec 8201 17 8202
* 70 17
* 148 112
= 8205 7229
= 238 7229
spec 66 17 963
spec 8207 1 8208
refl 8204
law 8210
subst 8206 70 8085 8209 8211
= 1 8205
spec 6972 1 6973
spec 8184 17 8214
subst 8213 8204 8192 8215 8211
subst 8197 8204 8198 8212 8216
subst 8197 8198 8164 8203 8217
refl 8193
law 8219
subst 8196 8192 8164 8218 8220
* 17 238
= 7060 8222
spec 8185 17 8186
spec 8223 8085 8224
subst 8163 8193 8165 8221 8225
subst 8163 8165 8084 8191 8226
refl 8160
law 8228
subst 8162 8154 8084 8227 8229
+ 1 8157
= 8158 8231
spec 53 6735 963
refl 8155
law 8234
subst 8232 7033 6735 8233 8235
subst 8159 8160 8148 8230 8236
* 6713 216
+ 8156 7060
= 8238 8239
* 6738 8
* 6738 5
+ 8242 6966
= 8241 8243
all 8244
spec 74 6735 963
spec 8245 51 8246
spec 8240 8085 8247
subst 8147 8155 8148 8237 8248
subst 8147 8148 8100 8153 8249
refl 8144
law 8251
subst 8146 8138 8100 8250 8252
+ 1 8141
= 8142 8254
= 8140 1
* 51 51
* 51 8085
+ 8257 8258
* 51 6711
+ 8257 8260
= 8261 1
+ 51 8258
+ 51 8260
= 8264 216
spec 56 8085 963
refl 8263
law 8267
subst 8265 8258 8085 8266 8268
+ 1 8260
= 8261 8270
spec 56 51 963
refl 8259
law 8273
subst 8271 8257 51 8272 8274
subst 8262 8263 8094 8269 8275
* 51 216
+ 8257 55
= 8277 8278
spec 7541 51 7542
spec 8279 8085 8280
subst 8256 8259 8094 8276 8281
refl 8139
law 8283
subst 8255 8137 8094 8282 8284
subst 8143 8144 8101 8253 8285
* 8096 1
+ 55 7060
= 8287 8288
spec 6248 6735 6249
spec 8289 8094 8290
subst 8099 8139 8101 8286 8291
subst 8099 8101 8088 8136 8292
* 8093 402
* 8096 8076
= 8295 8287
= 8076 1
+ 8085 51
+ 1 6711
= 8113 8299
spec 15 8085 963
spec 8300 51 8301
s 8085
+ 6711 51
= 1 8304
= 8304 1
+ 8085 0
s 8307
+ 6711 0
s 8309
= 8310 193
add0 8085
law 8312
refl 8308
law 8314
subst 8311 8307 8085 8313 8315
addS 8085 0
law 8317
subst 8306 8308 8303 8316 8318
refl 8298
law 8320
subst 8305 8298 8303 8319 8321
= 8076 193
refl 402
law 8324
subst 8323 70 8085 8209 8325
subst 8297 8303 8298 8322 8326
subst 8297 8298 8094 8302 8327
refl 8294
law 8329
subst 8296 402 8094 8328 8330
* 1 8076
= 8090 8332
= 8089 1
+ 6735 51
spec 8151 51 8152
s 6735
+ 6713 51
= 1 8338
= 8338 1
+ 6735 0
s 8341
+ 6713 0
s 8343
= 8344 193
add0 6735
law 8346
refl 8342
law 8348
subst 8345 8341 6735 8347 8349
addS 6735 0
law 8351
subst 8340 8342 8337 8350 8352
refl 8335
law 8354
subst 8339 8335 8337 8353 8355
= 8089 193
spec 8207 5 8208
refl 407
law 8359
subst 8357 69 6735 8358 8360
subst 8334 8337 8335 8356 8361
subst 8334 8335 8093 8336 8362
refl 408
law 8364
subst 8333 407 8093 8363 8365
subst 8092 8294 8095 8331 8366
subst 8092 8095 8088 8293 8367
subst 8091 408 8088 8368 8365
+ 8087 51
+ 6711 6713
+ 8102 8371
+ 8372 51
= 8373 1
+ 51 8086
+ 8084 8375
+ 8102 216
+ 51 8111
= 8377 8378
* 17 6741
+ 8380 8
+ 8380 1
+ 5 8382
= 8381 8383
all 8384
spec 34 8084 963
spec 8385 51 8386
spec 8379 8086 8387
+ 8086 51
+ 8084 8389
+ 8371 51
+ 8102 8391
= 8392 8111
= 8391 1
+ 8085 8093
+ 6711 216
= 8396 8128
spec 8120 51 8121
spec 8397 6735 8398
+ 8085 8335
+ 6711 8338
= 8401 8113
refl 8400
law 8403
subst 8402 8335 8093 8336 8404
+ 8371 1
+ 6711 8149
= 8406 8407
+ 6736 5
+ 8409 1
= 8410 8116
all 8411
spec 23 8085 963
spec 8412 6735 8413
spec 8408 51 8414
subst 8394 8400 8395 8405 8415
subst 8394 8395 8375 8399 8416
refl 8390
law 8418
subst 8393 8389 8375 8417 8419
+ 8372 1
+ 8102 8406
= 8421 8422
+ 8380 5
+ 8424 1
= 8425 8381
all 8426
spec 23 8084 963
spec 8427 8086 8428
spec 8423 51 8429
subst 8374 8390 8376 8420 8430
subst 8374 8376 8088 8388 8431
s 8087
= 1 8373
+ 8087 0
s 8435
+ 8372 0
s 8437
= 8438 193
add0 8087
law 8440
refl 8436
law 8442
subst 8439 8435 8087 8441 8443
addS 8087 0
law 8445
subst 8374 8436 8433 8444 8446
refl 8370
law 8448
subst 8434 8370 8433 8447 8449
= 8080 193
= 8079 1
* 1 6735
+ 8453 5
+ 1 8454
* 17 8455
* 5 6713
+ 8457 17
+ 5 8458
* 112 8459
= 8460 1
* 17 8454
+ 70 8462
* 112 8458
+ 148 8464
= 8465 1
+ 8085 8462
+ 6711 8464
= 8468 8113
= 8464 1
* 17 8453
+ 8471 69
* 112 8457
+ 8473 348
= 8474 1
+ 8084 69
+ 8102 348
= 8477 8111
refl 8476
law 8479
subst 8478 69 6735 8358 8480
+ 1 348
= 8474 8482
= 8473 1
* 17 6735
* 1 8485
* 5 7429
= 8487 59
= 7429 1
* 6735 17
spec 8223 17 8224
* 69 17
= 7435 7229
refl 8492
law 8494
subst 8493 69 6735 8358 8495
= 1 7435
* 348 1
* 112 70
= 8498 8499
spec 6972 5 6973
spec 8500 17 8501
subst 8497 8492 8485 8502 8495
subst 8489 8492 8490 8496 8503
subst 8489 8490 8083 8491 8504
refl 8486
law 8506
subst 8488 8485 8083 8505 8507
* 8085 6735
spec 8201 6735 8202
* 70 6735
* 148 6713
= 8512 6714
refl 8511
law 8514
subst 8513 70 8085 8209 8515
= 1 8512
spec 8184 6735 8214
subst 8517 8511 8471 8518 8515
subst 8484 8511 8509 8516 8519
subst 8484 8509 8486 8510 8520
subst 8484 8486 8084 8508 8521
refl 8472
law 8523
subst 8483 8471 8084 8522 8524
subst 8475 8476 8100 8481 8525
+ 8457 1
* 112 8527
+ 8473 238
= 8528 8529
spec 6939 8453 6940
spec 8530 5 8531
subst 8470 8472 8100 8526 8532
refl 8467
law 8534
subst 8469 8462 8100 8533 8535
+ 1 8464
= 8465 8537
refl 8463
law 8539
subst 8538 70 8085 8209 8540
subst 8466 8467 8106 8536 8541
spec 6939 1 6940
spec 6093 8454 8543
subst 8461 8463 8106 8542 8544
subst 8461 8106 8087 8123 8545
= 8079 238
= 8078 1
+ 8454 1
+ 8458 5
= 8550 1
+ 8453 13
+ 8457 8
+ 5 8527
= 8553 8554
* 17 6738
+ 8556 8
+ 8556 1
+ 5 8558
= 8557 8559
all 8560
spec 34 8453 963
spec 8561 1 8562
spec 8555 5 8563
+ 8453 8
+ 8457 18
= 8566 8527
refl 8565
law 8568
subst 8567 8 13 3097 8569
+ 8458 1
+ 8457 25
= 8571 8572
+ 8556 5
+ 8574 1
= 8575 8557
all 8576
spec 23 8453 963
spec 8577 5 8578
spec 8573 1 8579
subst 8551 8565 8552 8570 8580
subst 8551 8552 8455 8564 8581
= 8078 13
= 8077 1
* 5 8094
* 17 8097
= 8586 1
+ 5 8453
spec 3095 8453 3096
* 5 8085
+ 6077 8590
* 17 6711
+ 6080 8592
= 8593 1
+ 5 8590
+ 17 8592
= 8596 25
= 8592 1
* 64 17
spec 7042 17 7043
* 59 17
* 69 112
= 8602 7229
refl 8601
law 8604
subst 8603 59 64 8177 8605
= 1 8602
spec 84 17 8187
subst 8607 8601 8590 8608 8605
subst 8598 8601 8599 8606 8609
subst 8598 8599 8453 8600 8610
refl 8595
law 8612
subst 8597 8590 8453 8611 8613
+ 1 8592
= 8593 8615
refl 8591
law 8617
subst 8616 6077 5 6103 8618
subst 8594 8595 8588 8614 8619
spec 6110 8085 6111
subst 8587 8591 8588 8620 8621
subst 8587 8588 8454 8589 8622
= 8077 70
refl 403
law 8625
subst 8624 402 8094 8328 8626
subst 8584 8585 8454 8623 8627
refl 404
law 8629
subst 8583 403 8454 8628 8630
subst 8548 8549 8455 8582 8631
refl 405
law 8633
subst 8547 404 8455 8632 8634
subst 8452 8456 8087 8546 8635
refl 406
law 8637
subst 8451 405 8087 8636 8638
subst 8081 8433 8370 8450 8639
subst 8081 8370 8088 8432 8640
subst 8081 8088 408 8369 8641
gen 8642
gen 8643
gen 8644
mp 412 8075 8645
intro 8646
* 3760 5
* 8025 1
s 8649
= 8648 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
= 58 364
imp 8658 89
all 8659
spec 4100 193 963
spec 220 1 963
mp 220 8661 8662
= 113 127
imp 8664 89
all 8665
imp 8666 89
imp 635 186
imp 3909 8668
spec 7719 17 7720
spec 8669 112 8670
+ 193 5
= 8672 17
spec 421 5 963
+ 6 17
= 8675 1
+ 51 13
+ 168 5
= 1 8678
= 8678 1
+ 51 17
+ 8681 5
= 8682 1
+ 51 18
= 8684 216
refl 7572
law 8686
subst 8685 8 13 3097 8687
+ 8681 1
+ 51 25
= 8689 8690
spec 8132 5 8133
spec 8691 1 8692
subst 8683 7572 8677 8688 8693
= 8678 13
= 168 1
+ 5 51
spec 3095 51 3096
+ 17 51
= 1 8699
= 8699 1
+ 5 0
s 8702
+ 17 0
s 8704
= 8705 193
add0 5
law 8707
refl 8703
law 8709
subst 8706 8702 5 8708 8710
addS 5 0
law 8712
subst 8701 8703 6 8711 8713
refl 8697
law 8715
subst 8700 8697 6 8714 8716
subst 8696 8697 6244 8698 8717
refl 7
law 8719
subst 8695 6 6244 8718 8720
subst 8680 8130 8677 8694 8721
subst 8679 7 8677 8722 8720
+ 216 5
spec 8132 1 8133
spec 8131 5 8725
= 8675 42
= 6 1
+ 1 51
spec 15 1 963
spec 14 51 8730
= 1 8697
= 8697 1
s 1490
= 8703 193
add0 1
law 8736
refl 8734
law 8738
subst 8735 1490 1 8737 8739
addS 1 0
law 8741
subst 8733 8734 193 8740 8742
refl 8729
law 8744
subst 8732 8729 193 8743 8745
subst 8728 8729 216 8731 8746
refl 8672
law 8748
subst 8727 193 216 8747 8749
subst 8676 8724 8677 8726 8750
subst 8676 8677 7 8723 8751
subst 8676 7 17 963 8752
mp 8673 8674 8753
intro 8754
mp 423 8671 8755
mp 8667 8756 963
mp 5415 8663 8757
* 4263 5
s 7996
= 8759 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
* 3760 1
* 3759 3759
* 3759 8769
s 8770
= 8768 8771
imp 8772 89
all 8773
= 216 3759
imp 8775 89
all 8776
imp 8777 89
spec 346 380 963
= 216 568
imp 8780 89
all 8781
imp 8782 89
imp 229 8783
imp 5595 8784
spec 236 168 963
spec 8785 364 8786
mp 5591 8787 5627
mp 4144 8788 963
mp 8778 8779 8789
* 781 5
s 7979
= 8791 8792
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
* 561 17
* 561 4262
* 8800 8801
+ 8802 5
* 4263 8803
= 8804 8760
imp 8805 89
all 8806
imp 8807 89
* 283 5
* 283 3759
* 8809 8810
+ 8811 1
spec 8797 8812 963
* 3760 8812
* 8025 8811
s 8815
= 8814 8816
spec 8806 8811 963
= 8804 1
* 3760 8811
+ 8820 8768
* 4263 8802
+ 8822 8759
= 8823 1
+ 8820 8771
* 4262 4262
* 4262 8826
s 8827
+ 8822 8828
= 8829 1
* 513 8811
s 8831
+ 8820 8832
* 4152 8802
s 8834
+ 8822 8835
= 8836 1
+ 3760 513
* 8838 8811
s 8839
+ 4263 4152
* 8841 8802
s 8842
* 1 8802
s 8844
= 8843 8845
= 1 7995
= 7995 1
+ 283 168
* 8849 512
s 8850
+ 561 283
* 8852 519
s 8853
= 8854 1
+ 3759 513
s 8856
= 1 8841
+ 4263 1
+ 4262 1
s 8860
= 8859 8861
spec 11 3759 963
spec 8862 513 8863
refl 8838
law 8865
subst 8858 8838 8857 8864 8866
= 8854 193
* 8852 1
+ 571 288
= 8869 8870
+ 563 5
* 8872 1
+ 4830 59
= 8873 8874
all 8875
spec 80 283 963
spec 8876 168 8877
spec 8871 512 8878
refl 8851
law 8880
subst 8868 8850 8856 8879 8881
subst 8855 8857 8838 8867 8882
* 1 519
s 8884
= 7995 8885
+ 283 17
s 8887
= 1 8852
addS 283 17
law 8890
refl 8849
law 8892
subst 8889 8849 8888 8891 8893
= 563 193
+ 561 112
= 1 8896
refl 8887
law 8898
subst 8897 8887 127 963 8899
refl 561
law 8901
subst 8895 127 8887 8900 8902
subst 6256 8888 8849 8894 8903
refl 8025
law 8905
subst 8886 561 8849 8904 8906
subst 8848 8851 8838 8883 8907
subst 8847 8025 8838 8908 8906
refl 8840
law 8910
subst 8846 8838 8025 8909 8911
+ 8820 8831
s 8913
+ 8822 8834
s 8915
= 8916 193
= 1 8842
* 8841 1
* 4263 1
* 4152 1
+ 8920 8921
= 8919 8922
+ 781 5
* 8924 1
* 781 1
+ 8926 59
= 8925 8927
all 8928
spec 80 3760 963
spec 8929 513 8930
spec 8923 8811 8931
refl 8839
law 8933
subst 8918 8839 8913 8932 8934
refl 8914
law 8936
subst 8917 8913 8839 8935 8937
addS 8820 8831
law 8939
subst 8837 8914 8840 8938 8940
subst 8837 8840 8816 8912 8941
+ 8822 193
= 8829 8943
= 1 8834
= 8834 1
* 168 8809
* 512 8810
* 8947 8948
* 519 8801
* 1 8950
= 8951 8827
* 283 8800
= 1 8953
= 8953 1
* 168 5
* 283 8956
* 283 17
* 561 8958
= 8959 571
refl 8957
law 8961
subst 8960 8956 512 963 8962
+ 8457 6711
+ 6735 8964
+ 5 8965
= 1 8959
= 8959 1
+ 5 6735
* 6880 8969
* 6226 6718
= 8971 1
+ 8969 8964
+ 6718 1
+ 17 8149
= 8974 8975
spec 3160 6735 3161
spec 8976 8964 8977
* 51 8969
* 112 8969
+ 8979 8980
* 51 6718
* 127 6718
+ 8982 8983
= 8984 1
+ 8969 8980
+ 6718 8983
= 8987 8974
= 8983 1
+ 6711 8457
+ 1 6736
= 8117 8991
spec 15 6711 963
spec 8992 8457 8993
* 112 6735
+ 148 8995
* 127 6713
+ 146 8997
= 8998 1
+ 6711 8995
+ 6736 8997
= 9001 8117
= 8997 1
* 5 348
* 17 6706
= 9005 70
refl 9004
law 9007
subst 9006 348 6713 7134 9008
* 6711 17
* 6736 1
* 17 6582
= 9011 9012
spec 8185 112 8186
spec 9013 17 9014
* 148 17
* 146 112
= 9017 7229
refl 9016
law 9019
subst 9018 148 6711 7470 9020
= 1 9017
* 146 1
* 127 70
= 9023 9024
spec 7445 5 7446
spec 9025 17 9026
subst 9022 9016 8995 9027 9020
subst 9003 9016 9010 9021 9028
subst 9003 9010 9004 9015 9029
subst 9003 9004 8457 9009 9030
refl 9000
law 9032
subst 9002 8995 8457 9031 9033
+ 1 8997
= 8998 9035
refl 8996
law 9037
subst 9036 148 6711 7470 9038
subst 8999 9000 8990 9034 9039
* 127 25
+ 146 6582
= 9041 9042
* 364 8
+ 6584 6241
= 9044 9045
all 9046
spec 74 112 963
spec 9047 5 9048
spec 9043 6735 9049
subst 8989 8996 8990 9040 9050
subst 8989 8990 8964 8994 9051
refl 8986
law 9053
subst 8988 8980 8964 9052 9054
+ 1 8983
= 8984 9056
= 8982 1
* 51 6735
+ 6544 9059
+ 5606 7516
= 9061 1
+ 5 9059
+ 17 7516
= 9064 25
spec 56 6735 963
refl 9063
law 9067
subst 9065 9059 6735 9066 9068
+ 1 7516
= 9061 9070
refl 9060
law 9072
subst 9071 6544 5 7530 9073
subst 9062 9063 8969 9069 9074
spec 7537 6735 7543
subst 9058 9060 8969 9075 9076
refl 8981
law 9078
subst 9057 8979 8969 9077 9079
subst 8985 8986 8973 9055 9080
spec 7638 8969 7639
subst 8972 8981 8973 9081 9082
subst 8972 8973 8966 8978 9083
* 6880 8956
* 6226 8958
= 9086 7636
= 8958 1
* 8681 5
* 6880 17
= 9090 1
+ 6544 69
+ 5606 348
= 9093 1
+ 5 69
+ 17 348
= 9096 25
refl 9095
law 9098
subst 9097 69 6735 8358 9099
= 9093 8482
refl 9092
law 9102
subst 9101 6544 5 7530 9103
subst 9094 9095 8969 9100 9104
= 7617 7620
spec 6248 17 6249
spec 9106 5 9107
subst 9091 9092 8969 9105 9108
= 8958 8085
= 283 1
spec 3690 51 3691
= 1 7088
= 7088 1
= 7093 193
add0 17
law 9116
refl 8705
law 9118
subst 9115 8704 17 9117 9119
addS 17 0
law 9121
subst 9114 8705 168 9120 9122
refl 8699
law 9124
subst 9113 8699 168 9123 9125
subst 9111 8699 8681 9112 9126
refl 8956
law 9128
subst 9110 168 8681 9127 9129
subst 9088 9089 8969 9109 9130
refl 9085
law 9132
subst 9087 8956 8969 9131 9133
* 1 8958
= 8959 9135
subst 9136 283 6880 7106 8962
subst 8968 9085 8970 9134 9137
subst 8968 8970 8966 9084 9138
subst 8967 8957 8966 9139 8962
+ 5 6711
* 8681 9141
+ 17 6736
* 6880 9143
= 9144 1
+ 6735 8457
+ 9141 9146
+ 6713 8556
+ 9143 9148
= 9149 1
+ 6711 9146
+ 5 9151
+ 6736 9148
+ 17 9153
= 9154 25
= 9153 1
+ 6735 8990
+ 6736 8556
+ 6713 9158
= 9159 8149
refl 9157
law 9161
subst 9160 8990 8964 8994 9162
+ 6736 8149
+ 6713 8117
= 9164 9165
+ 6851 8
+ 6851 1
+ 5 9168
= 9167 9169
all 9170
spec 34 6711 963
spec 9171 6735 9172
spec 9166 8457 9173
subst 9156 9157 8965 9163 9174
refl 9152
law 9176
subst 9155 9151 8965 9175 9177
+ 9143 1
+ 17 8117
= 9179 9180
spec 3160 6711 3161
spec 9181 9146 9182
subst 9150 9152 8966 9178 9183
* 51 9141
* 17 9141
+ 9185 9186
* 51 9143
* 112 9143
+ 9188 9189
= 9190 1
+ 9141 9186
+ 9143 9189
= 9193 9179
= 9189 1
+ 69 8592
* 112 6736
+ 348 9197
= 9198 1
+ 6735 8592
+ 6713 9197
= 9201 8149
= 9197 1
* 6735 112
spec 8223 112 8224
* 348 127
= 9206 6574
refl 8602
law 9208
subst 9207 69 6735 8358 9209
= 1 9206
spec 8500 112 8501
subst 9211 8602 8592 9212 9209
subst 9203 8602 9204 9210 9213
subst 9203 9204 8457 9205 9214
refl 9200
law 9216
subst 9202 8592 8457 9215 9217
+ 1 9197
= 9198 9219
refl 9196
law 9221
subst 9220 69 6735 8358 9222
subst 9199 9200 9146 9218 9223
* 112 25
+ 348 238
= 9225 9226
spec 6939 5 6940
spec 9227 6711 9228
subst 9195 9196 9146 9224 9229
refl 9192
law 9231
subst 9194 9186 9146 9230 9232
+ 1 9189
= 9190 9234
= 9188 1
+ 6544 8260
* 51 6736
+ 5606 9238
= 9239 1
+ 5 8260
+ 17 9238
= 9242 25
spec 56 6711 963
refl 9241
law 9245
subst 9243 8260 6711 9244 9246
+ 1 9238
= 9239 9248
refl 9237
law 9250
subst 9249 6544 5 7530 9251
subst 9240 9241 9141 9247 9252
spec 7537 6711 7543
subst 9236 9237 9141 9253 9254
refl 9187
law 9256
subst 9235 9185 9141 9255 9257
subst 9191 9192 9147 9233 9258
spec 9106 9141 9107
subst 9145 9187 9147 9259 9260
subst 9145 9147 8966 9184 9261
* 8681 8809
* 6880 8800
= 9264 7617
= 8800 1
* 6880 5
* 6226 17
= 9268 1
+ 6544 148
+ 5606 146
= 9271 1
+ 5 148
+ 17 146
= 9274 25
refl 9273
law 9276
subst 9275 148 6711 7470 9277
+ 1 146
= 9271 9279
refl 9270
law 9281
subst 9280 6544 5 7530 9282
subst 9272 9273 9141 9278 9283
spec 7638 5 7639
subst 9269 9270 9141 9284 9285
= 8800 8085
refl 8809
law 9288
subst 9287 283 6880 7106 9289
subst 9266 9267 9141 9286 9290
refl 9263
law 9292
subst 9265 8809 9141 9291 9293
* 1 8800
= 8953 9295
refl 8947
law 9297
subst 9296 168 8681 9127 9298
subst 8955 9263 9142 9294 9299
subst 8955 9142 8966 9262 9300
subst 8955 8966 8957 9140 9301
subst 8955 8957 3759 8963 9302
subst 8954 8947 3759 9303 9298
* 4262 1
= 9305 8827
= 1 8950
= 8950 1
* 512 283
* 9309 3759
* 519 561
* 9311 4262
* 1 4262
= 9312 9313
* 519 1
= 9315 8884
spec 66 512 963
spec 9316 283 9317
refl 9310
law 9319
subst 9314 9309 3759 9318 9320
= 1 9312
* 9311 1
* 519 571
= 9323 9324
* 690 5
* 9326 1
* 690 59
= 9327 9328
all 9329
spec 86 512 963
spec 9330 283 9331
spec 9325 3759 9332
subst 9322 9310 8948 9333 9320
subst 9308 9310 8769 9321 9334
refl 8948
law 9336
subst 9307 8948 8769 9335 9337
refl 8770
law 9339
subst 9306 8769 8948 9338 9340
subst 8952 3759 8947 9304 9341
* 8800 1
* 4152 9343
* 8953 9315
= 9344 9345
* 5709 59
* 690 1
* 568 9348
= 9347 9349
all 9350
* 4826 59
* 3321 70
= 9352 9353
all 9354
all 9355
spec 354 168 963
spec 9356 512 9357
spec 9351 8809 9358
spec 9346 8810 9359
subst 8946 8949 8770 9342 9360
refl 8831
law 9362
subst 8945 8831 8770 9361 9363
refl 8825
law 9365
subst 8944 8770 8831 9364 9366
subst 8830 8833 8816 8942 9367
+ 8822 1
= 8823 9369
refl 8821
law 9371
subst 9370 8768 8771 963 9372
subst 8824 8825 8816 9368 9373
+ 8802 1
* 4263 9375
+ 8822 8920
= 9376 9377
* 781 8
+ 8791 8926
= 9379 9380
all 9381
spec 74 3760 963
spec 9382 8811 9383
spec 9378 1 9384
subst 8819 8821 8816 9374 9385
mp 8817 8818 9386
intro 9387
mp 8808 8813 9388
intro 9389
mp 8799 963 9390
intro 9391
gen 9392
mp 8774 8790 9393
intro 9394
dne 9395
mp 8767 963 9396
intro 9397
gen 9398
mp 8660 8758 9399
intro 9400
dne 9401
mp 8657 963 9402
intro 9403
gen 9404
mp 378 963 9405
intro 9406
dne 9407
intro 9408
intro 9409
intro 9410
intro 9411
gen 9412
gen 9413
gen 9414
gen 9415
mp 401 8647 9416
intro 9417
* 6706 69
= 9419 1
* 112 83
* 112 69
* 127 9422
= 9423 1
* 112 7041
* 146 148
= 1 9426
spec 9025 70 9026
refl 350
law 9429
subst 9427 350 9425 9428 9430
= 9423 6582
= 9422 1
* 17 148
= 1 9434
= 9434 1
= 9434 70
refl 7041
law 9438
subst 9437 70 8085 8209 9439
subst 9436 8590 8453 8611 9440
subst 9435 7041 8453 9441 9439
* 17 64
= 8995 1
* 1 69
= 9004 59
refl 9445
law 9447
subst 9446 69 6735 8358 9448
* 8085 5
spec 8201 5 8202
* 70 5
= 9016 8085
refl 9452
law 9454
subst 9453 70 8085 8209 9455
= 1 9016
spec 8184 5 8214
subst 9457 9452 9443 9458 9455
subst 9444 9452 9450 9456 9459
subst 9444 9450 9445 9451 9460
subst 9444 9445 8453 9449 9461
= 9422 238
refl 83
law 9464
subst 9463 59 64 8177 9465
subst 9433 9443 8453 9462 9466
subst 9433 8453 7041 9442 9467
refl 9421
law 9469
subst 9432 83 7041 9468 9470
subst 9424 9425 350 9431 9471
spec 7444 59 7447
subst 9420 9421 350 9472 9473
gen 9474
gen 9475
gen 9476
gen 9477
mp 355 9418 9478
intro 9479
spec 337 1 963
mp 229 9481 963
* 168 1
* 17 8082
s 9484
= 9483 9485
imp 9486 89
all 9487
imp 9488 89
s 59
* 6 9490
= 9491 341
spec 9487 9490 963
s 64
* 193 9494
* 1 1
* 1 9496
s 9497
= 9495 9498
subst 4444 5 193 963 4446
s 6
* 6 5
s 9502
* 9501 9503
= 9504 1
+ 9496 9497
+ 9496 9506
+ 9496 9507
+ 1 9508
+ 1 9509
+ 1 9510
+ 51 9511
+ 51 9512
* 193 193
* 193 9514
s 9515
* 6 6
* 6 9517
s 9518
= 1 9519
= 9519 1
+ 9512 51
+ 339 340
+ 339 9523
+ 339 9524
+ 5 9525
+ 5 9526
+ 5 9527
+ 51 9528
+ 9529 51
= 9530 1
+ 9511 51
+ 51 9532
+ 9528 51
+ 51 9534
= 9535 216
= 9534 1
+ 51 9510
+ 1 9538
spec 7573 9510 7575
+ 9510 51
+ 1 9541
+ 9527 51
+ 5 9543
= 9544 8
= 9543 1
+ 51 9509
+ 1 9547
spec 7573 9509 7575
+ 9509 51
+ 1 9550
+ 9526 51
+ 5 9552
= 9553 8
= 9552 1
+ 51 9508
+ 1 9556
spec 7573 9508 7575
+ 9508 51
+ 1 9559
+ 9525 51
+ 5 9561
= 9562 8
= 9561 1
+ 51 9507
+ 9496 9565
+ 339 216
+ 339 1
+ 51 9568
= 9567 9569
+ 8082 8
+ 8082 1
+ 5 9572
= 9571 9573
all 9574
spec 34 9496 963
spec 9575 51 9576
spec 9570 9507 9577
+ 9507 51
+ 9496 9579
+ 9524 51
+ 339 9581
= 9582 9568
= 9581 1
+ 51 9506
+ 9496 9585
spec 9570 9506 9577
+ 9506 51
+ 9496 9588
+ 9523 51
+ 339 9590
= 9591 9568
= 9590 1
+ 51 9497
+ 9496 9594
spec 9570 9497 9577
+ 9497 51
+ 9496 9597
+ 340 51
+ 339 9599
= 9600 9568
+ 340 1
+ 1 340
= 9602 9603
spec 15 9497 963
spec 9604 51 9605
refl 9598
law 9607
subst 9601 9597 9594 9606 9608
+ 9523 1
+ 339 9602
= 9610 9611
+ 8082 5
+ 9613 1
= 9614 9571
all 9615
spec 23 9496 963
spec 9616 9497 9617
spec 9612 51 9618
subst 9593 9598 9595 9609 9619
subst 9593 9595 9585 9596 9620
refl 9589
law 9622
subst 9592 9588 9585 9621 9623
+ 9524 1
+ 339 9610
= 9625 9626
spec 9616 9506 9617
spec 9627 51 9628
subst 9584 9589 9586 9624 9629
subst 9584 9586 9565 9587 9630
refl 9580
law 9632
subst 9583 9579 9565 9631 9633
+ 9525 1
+ 339 9625
= 9635 9636
spec 9616 9507 9617
spec 9637 51 9638
subst 9564 9580 9566 9634 9639
subst 9564 9566 9556 9578 9640
refl 9560
law 9642
subst 9563 9559 9556 9641 9643
+ 9526 1
+ 5 9635
= 9645 9646
spec 22 9508 3034
spec 9647 51 9648
subst 9555 9560 9557 9644 9649
subst 9555 9557 9547 9558 9650
refl 9551
law 9652
subst 9554 9550 9547 9651 9653
+ 9527 1
+ 5 9645
= 9655 9656
spec 22 9509 3034
spec 9657 51 9658
subst 9546 9551 9548 9654 9659
subst 9546 9548 9538 9549 9660
refl 9542
law 9662
subst 9545 9541 9538 9661 9663
+ 9528 1
+ 5 9655
= 9665 9666
spec 22 9510 3034
spec 9667 51 9668
subst 9537 9542 9539 9664 9669
subst 9537 9539 9512 9540 9670
refl 9533
law 9672
subst 9536 9532 9512 9671 9673
+ 9529 1
+ 51 9665
= 9675 9676
spec 8132 9511 8133
spec 9677 51 9678
subst 9531 9533 9513 9674 9679
s 9512
= 1 9530
+ 9512 0
s 9683
+ 9529 0
s 9685
= 9686 193
add0 9512
law 9688
refl 9684
law 9690
subst 9687 9683 9512 9689 9691
addS 9512 0
law 9693
subst 9531 9684 9681 9692 9694
refl 9522
law 9696
subst 9682 9522 9681 9695 9697
= 9519 193
= 9518 1
+ 1 9496
+ 1 9701
+ 51 9702
* 216 9703
+ 5 339
+ 5 9705
+ 51 9706
* 6244 9707
= 9708 1
+ 1 9507
+ 9703 9710
+ 5 9524
+ 9707 9712
= 9713 1
+ 9702 9710
+ 51 9715
+ 9706 9712
+ 51 9717
= 9718 216
= 9717 1
+ 9701 9710
+ 1 9721
+ 9705 9712
+ 5 9723
= 9724 8
= 9723 1
+ 9496 9710
+ 1 9727
+ 339 9712
+ 5 9729
= 9730 8
+ 339 8
+ 5 9568
= 9732 9733
spec 9575 1 9576
spec 9734 9507 9735
refl 9728
law 9737
subst 9731 9727 9509 9736 9738
+ 9705 1
= 9740 9733
spec 22 9496 3034
spec 9741 9710 9742
subst 9726 9728 9510 9739 9743
refl 9722
law 9745
subst 9725 9721 9510 9744 9746
+ 9706 1
+ 5 9740
= 9748 9749
spec 22 9701 3034
spec 9750 9710 9751
subst 9720 9722 9511 9747 9752
refl 9716
law 9754
subst 9719 9715 9511 9753 9755
+ 9707 1
+ 51 9748
= 9757 9758
spec 8132 9702 8133
spec 9759 9710 9760
subst 9714 9716 9512 9756 9761
* 51 9703
* 1 9703
+ 9763 9764
* 51 9707
* 5 9707
+ 9766 9767
= 9768 1
+ 9703 9764
+ 9707 9767
= 9771 9757
= 9767 1
* 1 9702
+ 52 9774
* 5 9706
+ 6077 9776
= 9777 1
+ 1 9774
+ 5 9776
= 9780 8
= 9776 1
* 1 9701
+ 9496 9783
* 5 9705
+ 339 9785
= 9786 9568
* 5 8
+ 339 59
= 9788 9789
spec 73 1 6131
spec 9790 9496 9791
refl 9784
law 9793
subst 9787 9783 9506 9792 9794
spec 9790 9701 9791
subst 9782 9784 9507 9795 9796
refl 9779
law 9798
subst 9781 9774 9507 9797 9799
+ 1 9776
= 9777 9801
refl 9775
law 9803
subst 9802 52 1 6139 9804
subst 9778 9779 9710 9800 9805
spec 6146 9702 6147
subst 9773 9775 9710 9806 9807
refl 9770
law 9809
subst 9772 9764 9710 9808 9810
+ 1 9767
= 9768 9812
= 9766 1
* 51 9702
+ 8257 9815
* 51 9706
+ 8257 9817
= 9818 1
+ 51 9815
+ 51 9817
= 9821 216
= 9817 1
* 51 9701
+ 55 9824
* 51 9705
+ 6544 9826
= 9827 1
+ 1 9824
+ 5 9826
= 9830 8
= 9826 1
* 51 9496
+ 55 9833
* 51 339
+ 6544 9835
= 9836 1
+ 1 9833
+ 5 9835
= 9839 8
spec 56 9496 963
refl 9838
law 9842
subst 9840 9833 9496 9841 9843
+ 1 9835
= 9836 9845
refl 9834
law 9847
subst 9846 55 1 6641 9848
subst 9837 9838 9701 9844 9849
spec 7541 1 7542
spec 7540 9496 9851
subst 9832 9834 9701 9850 9852
refl 9829
law 9854
subst 9831 9824 9701 9853 9855
+ 1 9826
= 9827 9857
refl 9825
law 9859
subst 9858 55 1 6641 9860
subst 9828 9829 9702 9856 9861
spec 7540 9701 9851
subst 9823 9825 9702 9862 9863
refl 9820
law 9865
subst 9822 9815 9702 9864 9866
+ 1 9817
= 9818 9868
refl 9816
law 9870
subst 9869 8257 51 8272 9871
subst 9819 9820 9703 9867 9872
spec 8279 9702 8280
subst 9814 9816 9703 9873 9874
refl 9765
law 9876
subst 9813 9763 9703 9875 9877
subst 9769 9770 9711 9811 9878
spec 6248 1 6249
spec 6247 9703 9880
subst 9709 9765 9711 9879 9881
subst 9709 9711 9512 9762 9882
* 216 9514
* 6244 9517
= 9885 6245
= 9517 1
* 216 216
* 6244 6244
= 9889 1
+ 216 9701
spec 8131 9701 8725
* 1 216
+ 8277 9893
* 51 6244
* 5 6244
+ 9895 9896
= 9897 1
+ 216 9893
+ 6244 9896
= 9900 8130
= 9896 1
+ 52 9496
+ 6077 339
+ 1 339
= 9904 9905
refl 9903
law 9907
subst 9906 52 1 6139 9908
spec 6146 1 6147
subst 9902 9903 9701 9909 9910
refl 9899
law 9912
subst 9901 9893 9701 9911 9913
+ 1 9896
= 9897 9915
= 9895 1
+ 8257 6544
= 9918 1
+ 51 55
+ 51 6544
= 9921 216
refl 9920
law 9923
subst 9922 55 1 6641 9924
+ 1 6544
= 9918 9926
refl 8278
law 9928
subst 9927 8257 51 8272 9929
subst 9919 9920 216 9925 9930
spec 8279 1 8280
subst 9917 8278 216 9931 9932
refl 9894
law 9934
subst 9916 8277 216 9933 9935
subst 9898 9899 9891 9914 9936
spec 6247 216 9880
subst 9890 9894 9891 9937 9938
subst 9890 9891 9703 9892 9939
* 216 193
* 6244 6
= 9942 6245
refl 9941
law 9944
subst 9943 193 216 8747 9945
* 1 6
= 9517 9947
refl 9514
law 9949
subst 9948 193 216 8747 9950
subst 9887 9941 9888 9946 9951
subst 9887 9888 9703 9940 9952
refl 9884
law 9954
subst 9886 9514 9703 9953 9955
* 1 9517
= 9518 9957
refl 9515
law 9959
subst 9958 193 216 8747 9960
subst 9700 9884 9704 9956 9961
subst 9700 9704 9512 9883 9962
refl 9516
law 9964
subst 9699 9515 9512 9963 9965
subst 9521 9681 9522 9698 9966
subst 9521 9522 9513 9680 9967
subst 9520 9516 9513 9968 9965
+ 51 216
+ 51 9701
* 9970 9971
+ 51 6244
+ 51 9705
* 9973 9974
= 9975 1
+ 1 9710
+ 51 9977
+ 9971 9978
+ 5 9712
+ 51 9980
+ 9974 9981
= 9982 1
+ 9701 9978
+ 51 9984
+ 9705 9981
+ 51 9986
= 9987 216
= 9986 1
+ 9496 9978
+ 1 9990
+ 339 9981
+ 5 9992
= 9993 8
= 9992 1
+ 9496 9977
+ 51 9996
+ 339 9980
+ 51 9998
= 9999 216
= 9998 1
spec 9734 9710 9735
subst 10001 9728 9510 9739 10002
refl 9997
law 10004
subst 10000 9996 9510 10003 10005
spec 9570 9977 9577
subst 9995 9997 9538 10006 10007
refl 9991
law 10009
subst 9994 9990 9538 10008 10010
spec 9741 9978 9742
subst 9989 9991 9539 10011 10012
subst 9989 9539 9512 9540 10013
refl 9985
law 10015
subst 9988 9984 9512 10014 10016
+ 9974 1
+ 51 9740
= 10018 10019
spec 8132 9701 8133
spec 10020 9978 10021
subst 9983 9985 9513 10017 10022
* 51 9971
* 216 9971
+ 10024 10025
* 51 9974
* 6244 9974
+ 10027 10028
= 10029 1
+ 9971 10025
+ 9974 10028
= 10032 10018
= 10028 1
+ 1 9506
+ 9971 10035
+ 5 9523
+ 9974 10037
= 10038 1
+ 9701 10035
+ 51 10040
+ 9705 10037
+ 51 10042
= 10043 216
= 10042 1
+ 9496 10035
+ 1 10046
+ 339 10037
+ 5 10048
= 10049 8
spec 9734 9506 9735
refl 10047
law 10052
subst 10050 10046 9710 10051 10053
spec 9741 10035 9742
subst 10045 10047 9977 10054 10055
refl 10041
law 10057
subst 10044 10040 9977 10056 10058
spec 10020 10035 10021
subst 10039 10041 9978 10059 10060
* 1 9971
+ 10024 10062
* 5 9974
+ 10027 10064
= 10065 1
+ 9971 10062
+ 9974 10064
= 10068 10018
= 10064 1
+ 52 9783
+ 6077 9785
= 10072 1
+ 1 9783
+ 5 9785
= 10075 8
refl 10074
law 10077
subst 10076 9783 9506 9792 10078
+ 1 9785
= 10072 10080
refl 10071
law 10082
subst 10081 52 1 6139 10083
subst 10073 10074 10035 10079 10084
spec 6146 9701 6147
subst 10070 10071 10035 10085 10086
refl 10067
law 10088
subst 10069 10062 10035 10087 10089
+ 1 10064
= 10065 10091
= 10027 1
+ 8257 9824
+ 8257 9826
= 10095 1
+ 51 9824
+ 51 9826
= 10098 216
refl 10097
law 10100
subst 10099 9824 9701 9853 10101
= 10095 9857
refl 10094
law 10104
subst 10103 8257 51 8272 10105
subst 10096 10097 9971 10102 10106
spec 8279 9701 8280
subst 10093 10094 9971 10107 10108
refl 10063
law 10110
subst 10092 10024 9971 10109 10111
subst 10066 10067 10036 10090 10112
spec 6247 9971 9880
subst 10034 10063 10036 10113 10114
subst 10034 10036 9978 10061 10115
refl 10031
law 10117
subst 10033 10025 9978 10116 10118
+ 1 10028
= 10029 10120
refl 10026
law 10122
subst 10121 10024 9971 10109 10123
subst 10030 10031 9979 10119 10124
* 9973 1
+ 55 6245
= 10126 10127
spec 6248 216 6249
spec 10128 9971 10129
subst 9976 10026 9979 10125 10130
subst 9976 9979 9513 10023 10131
* 193 1
s 10133
* 9970 10134
* 9973 9503
= 10136 10126
= 9503 1
+ 9701 51
+ 9705 51
= 10140 1
+ 51 9496
+ 1 10142
spec 7573 9496 7575
+ 9496 51
+ 1 10145
+ 339 51
+ 5 10147
= 10148 8
= 9568 9905
spec 15 9496 963
spec 10150 51 10151
refl 10146
law 10153
subst 10149 10145 10142 10152 10154
spec 9741 51 9742
subst 10141 10146 10143 10155 10156
subst 10141 10143 9971 10144 10157
s 9701
= 1 10140
+ 9701 0
s 10161
+ 9705 0
s 10163
= 10164 193
add0 9701
law 10166
refl 10162
law 10168
subst 10165 10161 9701 10167 10169
addS 9701 0
law 10171
subst 10141 10162 10159 10170 10172
refl 10139
law 10174
subst 10160 10139 10159 10173 10175
= 9503 193
= 9502 1
* 216 1
* 6244 5
= 10180 1
+ 55 9496
+ 6544 339
= 10183 9905
refl 10182
law 10185
subst 10184 55 1 6641 10186
spec 6247 1 9880
subst 10181 10182 9701 10187 10188
= 9502 64
refl 10133
law 10191
subst 10190 193 216 8747 10192
subst 10178 10179 9701 10189 10193
refl 10134
law 10195
subst 10177 10133 9701 10194 10196
subst 10138 10159 10139 10176 10197
subst 10138 10139 9971 10158 10198
refl 10135
law 10200
subst 10137 10134 9971 10199 10201
* 1 9503
= 9504 10203
s 193
= 9501 1
+ 216 51
+ 6244 51
= 10208 1
+ 51 8729
+ 51 8697
= 10211 216
refl 10210
law 10213
subst 10212 8729 216 8731 10214
spec 8131 51 8725
subst 10209 10210 9970 10215 10216
s 216
= 1 10208
+ 216 0
s 10220
+ 6244 0
s 10222
= 10223 193
add0 216
law 10225
refl 10221
law 10227
subst 10224 10220 216 10226 10228
addS 216 0
law 10230
subst 10209 10221 10218 10229 10231
refl 10207
law 10233
subst 10219 10207 10218 10232 10234
= 9501 193
refl 10205
law 10237
subst 10236 193 216 8747 10238
subst 10206 10218 10207 10235 10239
subst 10206 10207 9970 10217 10240
* 10205 10134
refl 10242
law 10243
subst 10204 10205 9970 10241 10244
subst 9505 10135 9972 10202 10245
subst 9505 9972 9513 10132 10246
subst 9505 9513 9516 9969 10247
subst 9499 193 5 9500 10248
mp 9492 9493 10249
intro 10250
mp 9489 963 10251
intro 10252
gen 10253
mp 196 9482 10254
intro 10255
dne 10256
intro 10257
gen 10258
mp 347 9480 10259
intro 10260
spec 198 1 963
imp 1289 89
imp 229 10263
spec 189 0 963
spec 10264 1 10265
mp 229 10266 963
subst 4834 1 0 963 4957
mp 1289 10267 10268
intro 10269
mp 192 10262 10270
intro 10271
gen 10272
mp 338 10261 10273
intro 10274
imp 316 89
all 10276
= 4624 17
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 616 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
* 193 5
spec 300 10288 963
spec 10287 17 10289
imp 624 89
all 10291
imp 10292 89
spec 10291 1 963
imp 4631 624
* 381 1
+ 10296 5
= 10297 512
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 3539 10302
imp 10303 89
imp 10304 3962
all 10305
= 309 519
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 307 10311
imp 10312 89
= 519 318
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
imp 307 10318
imp 10319 89
imp 10313 10320
all 10321
all 10322
spec 329 112 963
spec 10323 17 10324
spec 10306 5 10325
spec 10295 1 10326
mp 316 10327 963
mp 325 10294 10328
intro 10329
mp 10293 963 10330
intro 10331
gen 10332
mp 10277 10290 10333
intro 10334
dne 10335
gen 10336
gen 10337
gen 10338
mp 336 10275 10339
intro 10340
mp 315 963 4766
intro 10342
dne 10343
mp 307 963 10344
mp 313 963 963
intro 10346
intro 10347
mp 315 963 10348
intro 10349
dne 10350
spec 464 1 963
= 364 1
= 1 4779
subst 10354 309 127 963 4790
subst 10353 309 318 4791 10355
mp 319 10352 10356
intro 10357
mp 466 963 10358
intro 10359
gen 10360
mp 312 10351 10361
intro 10362
dne 10363
mp 322 10345 10364
intro 10365
intro 10366
gen 10367
gen 10368
gen 10369
gen 10370
mp 330 10341 10371
intro 10372
= 289 168
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 287 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 299 10383
all 10384
= 7 168
imp 10386 89
all 10387
imp 10388 89
+ 9483 5
= 10390 0
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 10389 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
ind 299
+ 58 0
= 10402 0
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 220 10407
imp 10408 89
spec 10398 0 963
mp 220 963 8662
* 193 0
+ 10412 0
= 10413 0
spec 10404 0 963
* 6 0
+ 10416 0
= 10417 1
mul0 193
law 10419
add0 10412
law 10421
subst 10418 10412 0 10420 10422
mp 10414 10415 10423
intro 10424
mp 10406 10411 10425
intro 10426
mp 10409 10410 10427
intro 10428
mp 10400 10401 10429
+ 571 5
= 10431 283
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 7742 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
mp 293 963 963
intro 10442
intro 10443
mp 295 963 10444
intro 10445
dne 10446
+ 4830 5
= 10448 561
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 7837 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
= 6 283
imp 10459 89
s 168
+ 10461 1
= 10462 561
imp 10463 89
all 10464
imp 10465 89
+ 571 168
= 10467 283
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
imp 10466 10472
imp 10473 89
spec 10456 6 963
imp 8696 89
s 283
+ 10477 1
= 10478 5
imp 10479 89
all 10480
imp 10481 89
imp 10476 10482
imp 3987 10483
spec 210 6 963
spec 10484 283 10485
mp 3930 10486 963
mp 10460 10487 963
mp 10466 963 10488
+ 288 6
= 10490 168
spec 10469 1 963
+ 568 168
= 10493 1
s 289
s 4813
= 10496 193
refl 10495
law 10498
subst 10497 289 17 963 10499
addS 288 5
law 10501
subst 10494 10495 168 10500 10502
mp 10491 10492 10503
intro 10504
mp 10471 10489 10505
intro 10506
mp 10474 10475 10507
intro 10508
mp 10458 963 10509
intro 10510
+ 571 0
= 10512 283
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 5595 10517
imp 10518 89
spec 10456 0 963
spec 220 112 963
mp 5595 963 10521
* 283 193
+ 10523 0
= 10524 168
spec 10514 193 963
+ 5263 0
= 10527 1
+ 288 283
= 5103 1
+ 64 1
+ 64 168
= 10531 10532
= 1 561
= 1 168
refl 6
law 10536
subst 10535 6 283 963 10537
refl 283
law 10539
subst 10534 283 6 10538 10540
+ 58 6
refl 10542
law 10543
subst 10533 6 283 10541 10544
subst 10530 10490 168 10503 10545
mulS 283 1
law 10547
add0 10523
law 10549
subst 10528 10523 10529 10548 10550
subst 10528 10529 168 10546 10551
mp 10525 10526 10552
intro 10553
mp 10516 10522 10554
intro 10555
mp 10519 10520 10556
intro 10557
mp 10458 963 10558
intro 10559
mp 10460 10511 10560
intro 10561
dne 10562
mp 10458 963 10563
intro 10564
gen 10565
mp 292 10447 10566
intro 10567
dne 10568
intro 10569
mp 295 963 4992
intro 10571
dne 10572
mp 287 10570 10573
mp 10441 963 10574
intro 10575
gen 10576
mp 298 963 10577
intro 10578
dne 10579
intro 10580
gen 10581
mp 10385 10430 10582
gen 10583
mp 301 10373 10584
intro 10585
= 8 283
imp 10587 89
all 10588
imp 10589 89
imp 10590 268
imp 229 10591
all 10592
imp 10593 272
imp 10594 89
imp 10595 89
imp 229 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 280 10601
all 10602
= 8 0
imp 10604 89
all 10605
imp 10606 89
imp 10607 268
imp 229 10608
all 10609
imp 10610 200
imp 10611 89
imp 10612 89
imp 229 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
ind 280
= 59 168
imp 10620 89
all 10621
imp 10622 89
imp 10607 10623
imp 229 10624
all 10625
imp 102 89
imp 10626 10627
imp 10628 89
imp 10629 89
imp 220 10630
imp 10631 89
spec 10616 193 963
= 216 0
imp 10634 89
all 10635
imp 10636 89
spec 181 0 963
imp 108 229
imp 225 10639
all 10640
spec 125 51 963
spec 10641 1 10642
spec 10640 0 10643
mp 229 10644 963
mp 10607 10645 963
mp 10637 10638 10646
intro 10647
dne 10648
intro 10649
intro 10650
gen 10651
mp 10626 963 10652
mp 102 10653 4606
intro 10654
mp 10629 10411 10655
intro 10656
mp 10632 10633 10657
intro 10658
mp 10618 10619 10659
= 8 561
imp 10661 89
all 10662
imp 10663 89
imp 10664 268
imp 229 10665
all 10666
imp 635 89
imp 10667 10668
imp 10669 89
imp 10670 89
imp 229 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
* 5 168
= 216 10677
imp 10678 89
all 10679
imp 10680 89
* 17 283
= 59 10682
imp 10683 89
all 10684
imp 10685 89
imp 10590 10686
imp 229 10687
all 10688
= 113 10677
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 10689 10694
imp 10695 89
imp 10696 89
imp 10681 10697
imp 10698 89
spec 10674 9947 963
= 216 168
imp 10701 89
all 10702
imp 10703 89
spec 236 1 963
spec 235 6 10705
mp 229 10706 963
spec 220 5 963
mp 10704 10707 10708
mp 10681 963 10709
imp 10535 89
= 70 112
imp 10712 89
all 10713
imp 10714 89
= 70 148
imp 10716 89
all 10717
imp 10718 89
imp 10715 10719
spec 249 1 963
spec 248 5 10721
spec 10720 168 10722
imp 363 416
imp 229 10724
spec 10725 1 963
mp 229 10726 963
spec 251 17 7960
spec 209 168 5369
mp 10590 10729 963
mp 10711 10730 963
mp 287 10728 10731
mp 264 10727 10732
mp 268 10723 10733
mp 10686 963 10734
intro 10735
= 64 10677
spec 10684 5 963
= 8085 10682
subst 4834 1 168 963 4957
* 1 283
= 288 10741
spec 66 168 963
spec 10742 5 10743
subst 10739 168 1 10740 10744
mp 10737 10738 10745
intro 10746
mp 10686 963 10747
intro 10748
mp 10711 10736 10749
intro 10750
dne 10751
intro 10752
intro 10753
gen 10754
mp 10689 963 10755
= 8 10677
imp 10757 89
all 10758
imp 10759 89
spec 3682 1 3683
spec 5534 9947 10761
mp 121 10762 963
spec 259 1 963
spec 258 6 10764
mp 10704 10765 10708
mp 10760 10763 10766
mp 10693 10756 10767
intro 10768
mp 10696 10710 10769
intro 10770
mp 10699 10700 10771
intro 10772
intro 10773
mp 121 963 963
intro 10775
intro 10776
mp 273 963 10777
intro 10778
dne 10779
mp 121 10774 10780
intro 10781
mp 271 963 963
intro 10783
intro 10784
mp 273 963 10785
intro 10786
dne 10787
mp 271 10782 10788
intro 10789
mp 274 963 963
intro 10791
intro 10792
mp 276 963 10793
intro 10794
dne 10795
mp 274 10790 10796
intro 10797
mp 276 963 3887
intro 10799
dne 10800
mp 229 10798 10801
intro 10802
mp 277 10803 963
mp 10676 963 10804
intro 10805
gen 10806
mp 279 963 10807
intro 10808
dne 10809
intro 10810
gen 10811
mp 10603 10660 10812
gen 10813
mp 282 10586 10814
intro 10815
+ 6080 1
= 10817 69
imp 10818 89
all 10819
imp 10820 89
= 25 6080
imp 10822 89
all 10823
imp 10824 89
= 113 6925
imp 10826 89
all 10827
imp 10828 89
+ 6925 1
= 10830 5
imp 10831 89
all 10832
imp 10833 89
imp 10834 121
imp 10829 10835
spec 5535 6077 5536
spec 10836 59 10837
= 5 6077
spec 5376 6077 5377
= 1 6080
refl 6077
law 10842
subst 10841 6077 5 6103 10843
mp 10839 10840 10844
mp 10825 10838 10845
= 10830 148
imp 10847 89
all 10848
imp 10849 89
imp 229 10850
imp 7768 10851
= 147 6936
imp 10853 89
all 10854
imp 10855 89
imp 108 10856
imp 5587 10857
all 10858
= 1134 112
imp 10860 89
all 10861
imp 10862 89
* 364 17
+ 10864 1
= 10865 148
imp 10866 89
all 10867
imp 10868 89
imp 108 10869
imp 10863 10870
all 10871
all 10872
spec 157 5 963
spec 10873 5 10874
spec 10859 51 10875
spec 10852 1 10876
mp 3922 10877 3924
mp 229 10878 963
mp 10821 10846 10879
intro 10880
gen 10881
gen 10882
mp 260 10816 10883
intro 10884
+ 8699 1
= 10886 8697
imp 10887 89
all 10888
imp 10889 89
= 6803 18
imp 10891 89
all 10892
imp 10893 89
imp 10894 5532
all 10895
spec 166 5 963
spec 10896 1 10897
spec 164 51 10898
= 169 8697
imp 10900 89
all 10901
imp 10902 89
= 10886 168
imp 10904 89
all 10905
imp 10906 89
+ 7088 1
= 10908 283
imp 10909 89
all 10910
imp 10911 89
= 10908 5
imp 10913 89
all 10914
imp 10915 89
imp 3987 10916
imp 10912 10917
+ 6257 1
= 10919 17
imp 10920 89
all 10921
imp 10922 89
= 10919 5
imp 10924 89
all 10925
imp 10926 89
imp 108 10927
imp 10923 10928
all 10929
spec 125 8697 963
spec 10930 6 10931
spec 10918 8729 10932
= 8697 6
imp 8701 10916
spec 110 8697 963
spec 10935 6 10936
subst 10535 6 6244 8718 10537
subst 8701 6244 6 10938 8698
mp 10934 10937 10939
mp 10907 10933 10940
= 7 8697
imp 10942 89
all 10943
imp 10944 89
= 665 168
imp 10946 89
all 10947
imp 10948 89
imp 186 3987
imp 10949 10950
spec 4000 193 4001
spec 10951 8729 10952
mp 173 10953 963
= 193 8729
imp 8728 186
spec 110 193 963
spec 10956 8729 10957
subst 8732 8729 216 8731 8745
subst 8728 216 8729 10959 8747
mp 10955 10958 10960
mp 10945 10954 10961
mp 10903 10941 10962
mp 10890 10899 10963
intro 10964
gen 10965
gen 10966
mp 253 10885 10967
intro 10968
= 6582 348
imp 10970 89
all 10971
imp 10972 89
* 112 64
= 10974 69
spec 10971 64 963
* 127 6735
= 10977 1
* 238 5
* 6936 17
= 10980 8085
refl 10979
law 10982
subst 10981 238 17 963 10983
= 1 10980
spec 7445 1 7446
spec 6971 5 10986
subst 10985 10979 10974 10987 10983
subst 10978 10979 69 10984 10988
mp 10975 10976 10989
intro 10990
mp 10973 963 10991
intro 10992
gen 10993
mp 241 963 10994
intro 10995
dne 10996
intro 10997
gen 10998
gen 10999
gen 11000
mp 250 10969 11001
intro 11002
+ 8257 1
= 11004 69
imp 11005 89
all 11006
imp 11007 89
= 216 8257
imp 11009 89
all 11010
imp 11011 89
= 11004 5
imp 11013 89
all 11014
imp 11015 89
imp 11016 229
imp 11012 11017
spec 10641 8257 10642
spec 11018 59 11019
= 51 8257
= 51 1
imp 11022 229
spec 110 51 963
spec 11023 8257 11024
= 1 8257
refl 8257
law 11027
subst 11026 8257 51 8272 11028
mp 11021 11025 11029
mp 11012 11020 11030
= 11004 148
imp 11032 89
all 11033
imp 11034 89
imp 229 11035
imp 493 11036
= 5607 6936
imp 11038 89
all 11039
imp 11040 89
imp 108 11041
imp 359 11042
all 11043
spec 5622 5 5623
spec 11044 51 11045
spec 11037 1 11046
mp 225 11047 963
mp 229 11048 963
mp 11008 11031 11049
intro 11050
intro 11051
gen 11052
gen 11053
mp 237 11003 11054
intro 11055
imp 97 220
spec 175 0 963
spec 11057 1 11058
mp 97 11059 7724
gen 11060
mp 221 11056 11061
intro 11062
spec 4000 1 4001
spec 7718 5 11064
spec 4413 1 4414
mp 108 11066 963
mp 187 11067 963
mp 186 11065 11068
mp 204 11069 963
mp 3978 3979 11070
intro 11071
dne 11072
intro 11073
intro 11074
gen 11075
gen 11076
mp 215 11063 11077
intro 11078
mp 192 10262 963
= 562 112
imp 11081 89
all 11082
imp 11083 89
spec 11082 1 963
+ 561 5
= 11086 1
= 1 133
refl 135
law 11089
subst 11088 135 17 963 11090
subst 2808 17 135 11091 3016
= 11086 128
+ 51 3689
+ 112 193
+ 127 6
= 1 11096
= 11096 1
+ 112 216
+ 127 6244
= 11100 1
+ 51 113
+ 51 1077
= 11103 216
spec 6474 1 6475
refl 11102
law 11106
subst 11104 113 3689 11105 11107
+ 127 216
+ 51 128
= 11109 11110
spec 6486 51 6487
spec 11111 1 11112
subst 11101 11102 11094 11108 11113
= 11096 128
refl 11095
law 11116
subst 11115 193 216 8747 11117
subst 11098 11099 11094 11114 11118
subst 11097 11095 11094 11119 11117
+ 6880 1
+ 6226 5
= 11122 1
+ 6226 1
= 11124 11110
spec 8132 112 8133
spec 11125 1 11126
subst 11123 11102 11094 11108 11127
= 11086 13
refl 665
law 11130
subst 11129 283 6880 7106 11131
subst 11087 11121 11094 11128 11132
subst 11087 11094 11095 11120 11133
subst 11093 193 5 9500 11134
subst 11087 135 17 11092 11135
mp 7713 11085 11136
intro 11137
mp 11084 963 11138
intro 11139
gen 11140
mp 196 11080 11141
intro 11142
dne 11143
mp 7716 963 11144
intro 11145
= 112 1
= 112 113
= 1 7092
refl 8704
law 11150
subst 11149 8704 17 9117 11151
subst 11148 0 1 10268 11152
subst 11147 25 5 963 11153
mp 37 963 11154
intro 11155
dne 11156
mp 7716 963 11157
intro 11158
mp 192 11146 11159
intro 11160
dne 11161
mp 7716 963 11162
intro 11163
gen 11164
mp 107 963 11165
intro 11166
dne 11167
intro 11168
intro 11169
gen 11170
gen 11171
mp 211 11079 11172
intro 11173
imp 186 89
= 8 168
imp 11176 89
all 11177
imp 11178 89
imp 11175 11179
all 11180
imp 206 11181
all 11182
imp 97 89
imp 11184 10607
all 11185
ind 206
mp 97 963 7724
intro 11188
dne 11189
intro 11190
gen 11191
mp 11186 11187 11192
= 25 283
imp 11194 89
all 11195
imp 11196 89
spec 175 1 963
spec 174 17 11198
imp 10668 363
spec 11200 1 963
= 562 6
imp 11202 89
all 11203
imp 11204 89
imp 635 11205
spec 175 17 963
spec 11206 1 11207
mp 121 11208 963
subst 3997 193 5 9500 11209
mp 7716 963 11210
intro 11211
mp 272 11201 11212
mp 264 11199 11213
subst 10664 193 5 9500 11214
mp 11197 963 11215
intro 11216
gen 11217
mp 196 11080 11218
intro 11219
dne 11220
mp 11179 963 11221
intro 11222
spec 97 6 963
subst 10590 0 1 10268 11224
mp 11179 963 11225
intro 11226
mp 192 11223 11227
intro 11228
dne 11229
intro 11230
gen 11231
intro 11232
gen 11233
mp 11183 11193 11234
mp 207 11174 11235
intro 11236
= 193 0
imp 11238 89
= 6 193
imp 11240 89
all 11241
imp 11242 89
imp 11239 11243
imp 198 11244
all 11245
= 0 0
imp 11247 89
= 0 193
imp 11249 89
all 11250
imp 11251 89
imp 11248 11252
ind 198
refl 0
law 11255
mp 11247 963 11256
intro 11257
dne 11258
intro 11259
mp 11253 11254 11260
= 193 193
spec 11241 1 963
refl 193
law 11264
mp 11262 11263 11265
intro 11266
intro 11267
intro 11268
gen 11269
mp 11246 11261 11270
mp 199 11237 11271
intro 11272
mp 186 11065 963
spec 110 1 963
spec 109 5 11275
subst 4444 5 1 963 4446
mp 4834 11276 11277
mp 204 11274 11278
mp 3978 3979 11279
intro 11280
intro 11281
gen 11282
gen 11283
mp 190 11273 11284
intro 11285
nz 1
law 11287
+ 5 193
= 11289 8702
+ 1 6
= 11291 1490
= 6 0
imp 11292 11293
+ 1 168
= 11295 13
= 168 5
imp 11296 11297
all 11298
spec 46 193 963
spec 11299 0 11300
spec 11294 5 11301
+ 17 6
= 11303 1
= 1 8704
refl 8702
law 11306
subst 11305 8702 5 8708 11307
subst 8680 5 8702 11308 963
+ 17 6244
= 11310 1
+ 17 216
= 11312 8690
spec 3117 51 3118
spec 11313 1 11314
subst 11311 7572 8677 8688 11315
= 11303 25
refl 11289
law 11318
subst 11317 193 216 8747 11319
subst 11304 7571 8677 11316 11320
subst 11304 8677 7 8723 11321
subst 11304 7 8702 11309 11322
mp 11290 11302 11323
mp 11238 11288 11324
mp 89 963 11325
intro 11326
gen 11327
mp 179 963 11328
intro 11329
dne 11330
intro 11331
gen 11332
mp 182 11286 11333
intro 11334
spec 10947 1 963
+ 283 5
= 11337 193
= 1 135
refl 25
law 11340
subst 11339 25 5 963 11341
subst 4444 5 25 11342 4446
= 11337 1
+ 51 42
s 25
s 135
= 1 11347
= 11347 1
+ 42 51
+ 5 112
+ 11351 51
= 11352 1
+ 1 8681
spec 7573 17 7575
+ 1 8699
+ 5 7088
= 11357 8
refl 11356
law 11359
subst 11358 8699 8681 9112 11360
+ 11351 1
= 11362 3115
spec 22 17 3034
spec 11363 51 11364
subst 11353 11356 11354 11361 11365
subst 11353 11354 11345 11355 11366
s 42
= 1 11352
+ 42 0
s 11370
+ 11351 0
s 11372
= 11373 193
add0 42
law 11375
refl 11371
law 11377
subst 11374 11370 42 11376 11378
addS 42 0
law 11380
subst 11353 11371 11368 11379 11381
refl 11350
law 11383
subst 11369 11350 11368 11382 11384
= 11347 193
spec 3690 1 3691
refl 11346
law 11388
subst 11386 25 42 11387 11389
subst 11349 11368 11350 11385 11390
subst 11349 11350 11345 11367 11391
subst 11348 11346 11345 11392 11389
+ 6880 5
= 11394 1
+ 51 135
= 11396 216
refl 8690
law 11398
subst 11397 25 42 11387 11399
= 11121 11102
spec 8132 17 8133
spec 11401 1 11402
subst 11395 8690 11345 11400 11403
= 11337 13
refl 169
law 11406
subst 11405 168 8681 9127 11407
subst 11344 8689 11345 11404 11408
subst 11344 11345 11346 11393 11409
subst 11338 25 5 11343 11410
mp 170 11336 11411
intro 11412
mp 10949 963 11413
intro 11414
gen 11415
mp 107 963 11416
intro 11417
dne 11418
intro 11419
gen 11420
gen 11421
mp 176 11335 11422
intro 11423
spec 130 1 963
+ 113 5
= 11426 18
= 6803 113
= 1077 112
imp 11428 11429
= 3291 8
= 3290 5
imp 11431 11432
all 11433
spec 40 113 963
spec 11434 17 11435
spec 11430 5 11436
+ 1077 17
= 11438 1
+ 1 11351
+ 133 5
= 1 11441
= 11441 1
+ 17 127
+ 11444 5
= 11445 1
+ 5 3689
spec 32 112 3119
+ 17 1077
= 11449 25
refl 3115
law 11451
subst 11450 113 3689 11105 11452
+ 11444 1
+ 17 128
= 11454 11455
spec 3160 112 3161
spec 11456 1 11457
subst 11446 3115 11447 11453 11458
subst 11446 11447 11440 11448 11459
= 11441 13
spec 6474 5 6475
refl 159
law 11463
subst 11461 135 11351 11462 11464
subst 11443 11362 11440 11460 11465
subst 11442 159 11440 11466 11464
+ 3689 5
+ 5 127
+ 11469 17
= 11470 1
+ 1 135
+ 5 133
= 11473 8
refl 11472
law 11475
subst 11474 135 11351 11462 11476
+ 11469 1
= 11478 6495
spec 22 112 3034
spec 11479 5 11480
subst 11471 11472 11440 11477 11481
= 11438 42
refl 11426
law 11484
subst 11483 113 3689 11105 11485
subst 11439 11468 11440 11482 11486
subst 11439 11440 159 11467 11487
subst 11439 159 18 963 11488
mp 11427 11437 11489
mp 114 11425 11490
intro 11491
mp 132 963 11492
intro 11493
gen 11494
mp 162 963 11495
intro 11496
dne 11497
intro 11498
gen 11499
gen 11500
gen 11501
mp 167 11424 11502
intro 11503
* 364 112
+ 11505 1
= 11506 146
imp 11507 89
all 11508
imp 11509 89
* 512 127
+ 11511 1
= 11512 11505
imp 11513 89
all 11514
imp 11515 89
+ 6711 6582
+ 11505 11517
= 11518 146
spec 11514 11517 963
+ 6736 64
+ 11511 11521
= 11522 7229
= 1 5872
refl 475
law 11525
subst 11524 475 127 963 11526
subst 4781 127 475 11527 4783
* 5872 5
+ 6736 11529
+ 11511 11530
* 5872 1
= 11531 11532
= 1 1077
refl 113
law 11535
subst 11534 113 17 963 11536
subst 2808 17 113 11537 3016
= 11531 1
+ 6711 6851
+ 5913 11540
+ 64 11541
* 475 113
* 5872 1077
= 1 11544
= 11544 1
+ 5 364
* 11547 3689
+ 17 512
* 11549 11469
= 11550 1
+ 64 6711
+ 5913 6851
+ 11552 11553
+ 6735 6736
* 127 512
+ 5932 11556
+ 11555 11557
= 11558 1
+ 6711 11553
+ 64 11560
+ 6736 11557
+ 6735 11562
= 11563 6754
+ 6736 5959
+ 5932 8117
= 11565 11566
spec 9171 5913 9172
spec 11567 6851 11568
refl 11561
law 11570
subst 11564 11560 11541 11569 11571
+ 11555 1
+ 6735 8117
= 11573 11574
spec 6871 6711 6872
spec 11575 11553 11576
subst 11559 11561 11542 11572 11577
* 5 3689
* 364 3689
+ 11579 11580
* 17 11469
* 512 11469
+ 11582 11583
= 11584 1
+ 11552 11580
+ 11555 11583
= 11587 11573
= 11583 1
+ 6241 11505
+ 6555 11511
= 11591 1
+ 5913 11505
+ 5932 11511
= 11594 5959
spec 6562 112 6563
refl 11593
law 11597
subst 11595 11505 6851 11596 11598
+ 1 11511
= 11591 11600
refl 11590
law 11602
subst 11601 6241 5913 6564 11603
subst 11592 11593 11553 11599 11604
* 512 8
+ 6555 6561
= 11606 11607
* 519 8
* 519 5
+ 11610 9315
= 11609 11611
all 11612
spec 74 364 963
spec 11613 1 11614
spec 11608 112 11615
subst 11589 11590 11553 11605 11616
refl 11586
law 11618
subst 11588 11580 11553 11617 11619
+ 1 11583
= 11584 11621
= 11582 1
+ 59 6711
+ 69 6736
= 11625 8991
refl 11624
law 11627
subst 11626 59 64 8177 11628
spec 6094 1 6095
spec 72 112 11630
subst 11623 11624 11552 11629 11631
refl 11581
law 11633
subst 11622 11579 11552 11632 11634
subst 11585 11586 11554 11620 11635
* 11549 1
+ 70 6561
= 11637 11638
* 135 1
+ 238 59
= 11640 11641
all 11642
spec 80 5 963
spec 11643 364 11644
spec 11639 3689 11645
subst 11551 11581 11554 11636 11646
subst 11551 11554 11542 11578 11647
* 11547 113
* 11549 1077
= 11650 11637
refl 11649
law 11652
subst 11651 113 3689 11105 11653
* 1 1077
= 11544 11655
spec 6188 5 6189
refl 11543
law 11658
subst 11656 475 11547 11657 11659
subst 11546 11649 11548 11654 11660
subst 11546 11548 11542 11648 11661
subst 11545 11543 11542 11662 11659
+ 5913 6711
+ 64 11664
+ 6851 11665
+ 5932 6736
+ 6735 11667
+ 11556 11668
= 11669 1
+ 6851 11664
+ 64 11671
+ 11556 11667
+ 6735 11673
= 11674 6754
= 11673 1
+ 6851 6711
+ 5913 11677
+ 11556 6736
+ 5932 11679
= 11680 5959
+ 11556 1
+ 1 11556
= 11682 11683
spec 15 6851 963
spec 11684 6711 11685
refl 11678
law 11687
subst 11681 11677 11540 11686 11688
+ 11556 5959
+ 5932 11682
= 11690 11691
* 364 519
+ 11693 8
+ 11693 1
+ 5 11695
= 11694 11696
all 11697
spec 34 6851 963
spec 11698 5913 11699
spec 11692 6711 11700
subst 11676 11678 11541 11689 11701
refl 11672
law 11703
subst 11675 11671 11541 11702 11704
+ 11556 6754
+ 6735 11682
= 11706 11707
spec 11698 64 11699
spec 11708 11664 11709
subst 11670 11672 11542 11705 11710
* 475 1
+ 6711 11712
+ 6851 11713
+ 11556 11530
= 11715 11682
= 11530 1
+ 64 5913
+ 6711 11718
+ 6735 5932
+ 6736 11720
= 11721 1
+ 6711 5913
+ 64 11723
+ 6736 5932
+ 6735 11725
= 11726 6754
spec 8992 5913 8993
refl 11724
law 11729
subst 11727 11723 11664 11728 11730
+ 6736 6754
= 11732 11574
spec 9171 64 9172
spec 11733 5913 11734
subst 11722 11724 11665 11731 11735
= 11530 8117
= 11529 1
* 11547 1
* 11549 5
= 11740 1
+ 59 6241
+ 69 6555
= 11743 1
+ 64 6241
+ 6735 6555
= 11746 6754
refl 11745
law 11748
subst 11747 6241 5913 6564 11749
= 11743 6568
refl 11742
law 11752
subst 11751 59 64 8177 11753
subst 11744 11745 11718 11750 11754
spec 11639 1 11645
subst 11741 11742 11718 11755 11756
= 11529 64
refl 11712
law 11759
subst 11758 475 11547 11657 11760
subst 11738 11739 11718 11757 11761
refl 11713
law 11763
subst 11737 11712 11718 11762 11764
subst 11717 11719 11665 11736 11765
refl 11714
law 11767
subst 11716 11713 11665 11766 11768
+ 1 11530
= 11531 11770
+ 11505 11713
refl 11772
law 11773
subst 11771 11505 6851 11596 11774
subst 11539 11714 11666 11769 11775
subst 11539 11666 11542 11711 11776
subst 11539 11542 11543 11663 11777
subst 11533 113 17 11538 11778
subst 11523 475 127 11528 11779
mp 11519 11520 11780
intro 11781
mp 11516 963 11782
intro 11783
gen 11784
mp 116 963 11785
intro 11786
dne 11787
mp 11510 963 11788
intro 11789
gen 11790
mp 131 963 11791
intro 11792
dne 11793
intro 11794
intro 11795
gen 11796
gen 11797
gen 11798
gen 11799
mp 158 11504 11800
intro 11801
+ 364 112
+ 11803 1
= 11804 133
imp 11805 89
all 11806
imp 11807 89
+ 512 127
+ 11809 1
= 11810 11803
imp 11811 89
all 11812
imp 11813 89
+ 11803 8
= 11815 133
spec 11812 8 963
+ 11809 18
= 11818 3689
+ 5872 1
= 11818 11820
= 11818 1
+ 112 364
+ 5 11823
+ 1 11824
+ 475 113
+ 5872 1077
= 1 11827
= 11827 1
+ 11547 3689
+ 11549 11469
= 11831 1
+ 1 11823
+ 5 11833
spec 32 11823 3119
+ 364 3689
+ 5 11836
+ 512 11469
+ 17 11838
= 11839 25
= 11838 1
+ 1 11803
+ 5 11809
= 11843 8
spec 6188 112 6189
refl 11842
law 11846
subst 11844 11803 11823 11845 11847
+ 512 8
+ 5 3385
= 11849 11850
+ 519 8
+ 5 3400
= 11852 11853
all 11854
spec 34 364 963
spec 11855 1 11856
spec 11851 112 11857
subst 11841 11842 11833 11848 11858
refl 11837
law 11860
subst 11840 11836 11833 11859 11861
+ 11549 1
+ 17 3385
= 11863 11864
spec 3160 364 3161
spec 11865 3689 11866
subst 11832 11837 11834 11862 11867
subst 11832 11834 11825 11835 11868
+ 11547 113
+ 11549 1077
= 11871 11863
refl 11870
law 11873
subst 11872 113 3689 11105 11874
+ 1 1077
= 11827 11876
refl 11826
law 11878
subst 11877 475 11547 11657 11879
subst 11829 11870 11830 11875 11880
subst 11829 11830 11825 11869 11881
subst 11828 11826 11825 11882 11879
+ 11823 13
+ 127 512
+ 11885 3031
= 11886 1
+ 1 11547
+ 112 11888
+ 5 11549
+ 127 11890
= 11891 1
+ 112 11547
+ 1 11893
+ 127 11549
+ 5 11895
= 11896 8
+ 127 25
= 11898 11455
spec 6486 5 6487
spec 11899 364 11900
refl 11894
law 11902
subst 11897 11893 11824 11901 11903
spec 6496 11547 6497
subst 11892 11894 11825 11904 11905
+ 364 13
+ 112 11907
+ 512 3031
+ 127 11909
= 11910 128
= 11909 1
+ 1 475
+ 5 5872
= 11914 8
refl 11913
law 11916
subst 11915 475 11547 11657 11917
spec 11851 5 11857
subst 11912 11913 11888 11918 11919
refl 11908
law 11921
subst 11911 11907 11888 11920 11922
+ 11885 1
+ 127 3385
= 11924 11925
+ 475 1
= 11927 6483
all 11928
spec 23 112 963
spec 11929 364 11930
spec 11926 13 11931
subst 11887 11908 11889 11923 11932
subst 11887 11889 11825 11906 11933
+ 11823 8
+ 11885 18
= 11936 11924
refl 11935
law 11938
subst 11937 8 13 3097 11939
+ 1 18
= 11818 11941
refl 11815
law 11943
subst 11942 11803 11823 11845 11944
subst 11822 11935 11884 11940 11945
subst 11822 11884 11825 11934 11946
subst 11822 11825 11826 11883 11947
subst 11821 113 17 11538 11948
subst 11819 475 127 11528 11949
mp 11816 11817 11950
intro 11951
mp 11814 963 11952
intro 11953
gen 11954
mp 116 963 11955
intro 11956
dne 11957
mp 11808 963 11958
intro 11959
gen 11960
mp 131 963 11961
intro 11962
dne 11963
intro 11964
intro 11965
gen 11966
gen 11967
gen 11968
gen 11969
mp 145 11802 11970
intro 11971
= 6494 17
spec 10861 8 963
+ 364 18
= 11975 1
= 11975 13
= 1 3290
subst 11978 1077 112 963 3483
refl 112
law 11980
subst 7915 112 1077 11979 11981
+ 1 11469
+ 3290 5
= 1 11984
= 11984 1
+ 3686 5
= 11987 1
+ 5 4815
spec 32 127 3119
+ 17 475
= 11991 25
spec 3083 1 3084
refl 6495
law 11994
subst 11992 128 4815 11993 11995
+ 3686 1
+ 17 1134
= 11997 11998
spec 3160 127 3161
spec 11999 1 12000
subst 11988 6495 11989 11996 12001
subst 11988 11989 11983 11990 12002
= 11984 13
spec 3083 5 3084
refl 6803
law 12006
subst 12004 1077 11469 12005 12007
subst 11986 11478 11983 12003 12008
subst 11985 6803 11983 12009 12007
+ 127 13
+ 364 3031
= 12012 1
+ 5 3290
= 12014 8
refl 11876
law 12016
subst 12015 1077 11469 12005 12017
all 11851
spec 34 127 963
spec 12019 1 12020
spec 6485 5 12021
subst 12013 11876 11983 12018 12022
= 11975 1134
refl 6494
law 12025
subst 12024 8 13 3097 12026
subst 11976 12011 11983 12023 12027
subst 11976 11983 6803 12010 12028
subst 11977 1077 112 11982 12029
subst 11976 113 17 11538 12030
mp 11973 11974 12031
intro 12032
mp 10863 963 12033
intro 12034
gen 12035
mp 116 963 12036
intro 12037
dne 12038
mp 5532 963 12039
intro 12040
gen 12041
mp 116 963 12042
intro 12043
dne 12044
intro 12045
intro 12046
gen 12047
gen 12048
gen 12049
mp 126 11972 12050
intro 12051
= 8702 1
spec 106 0 963
= 8704 1
subst 12055 5 1 963 8708
mp 12053 12054 12056
intro 12057
intro 12058
gen 12059
gen 12060
mp 111 12052 12061
intro 12062
= 8729 193
spec 100 51 963
= 1 6
subst 12066 193 216 8747 11265
subst 8733 216 193 12067 8731
mp 12064 12065 12068
intro 12069
gen 12070
mp 103 12063 12071
intro 12072
spec 95 1 963
spec 3 1 963
mp 3 12074 12075
intro 12076
gen 12077
mp 98 12073 12078
intro 12079
= 1490 1
spec 90 0 963
mp 12081 12082 8737
intro 12083
gen 12084
mp 93 12080 12085
intro 12086
* 69 193
* 5 193
* 17 12089
= 12088 12090
imp 84 12091
all 12092
* 59 0
* 1 0
* 5 12095
= 12094 12096
ind 84
* 69 0
= 12099 1
* 5 0
* 17 0
= 12102 70
= 1 12101
mul0 1
law 12105
refl 12095
law 12107
subst 12104 12095 0 12106 12108
refl 12101
law 12110
subst 12103 0 12095 12109 12111
= 1 12102
mul0 5
law 12114
subst 12113 12101 0 12115 12111
subst 1289 12101 12096 12112 12116
mul0 59
law 12118
subst 12100 0 12096 12117 12119
mp 12097 12098 12120
* 348 6
= 12122 1
+ 82 69
* 348 5
+ 12125 348
= 12126 1
+ 83 69
+ 9422 348
= 12129 1
+ 59 5
* 17 12131
+ 69 17
* 112 12133
= 12134 238
* 17 6
= 1 12136
mulS 5 1
law 12138
refl 12089
law 12140
subst 12137 12089 12131 12139 12141
refl 12132
law 12143
subst 12135 12131 12089 12142 12144
= 1 12134
+ 69 1
* 112 12147
+ 9422 238
= 12148 12149
spec 6939 59 6940
spec 12150 5 12151
subst 12146 12132 12128 12152 12144
subst 12130 12132 12090 12145 12153
= 12126 8482
refl 12124
law 12156
subst 12155 82 83 963 12157
subst 12127 12128 12090 12154 12158
mulS 69 1
law 12160
subst 12123 12124 12090 12159 12161
intro 12162
gen 12163
mp 12093 12121 12164
gen 12165
gen 12166
mp 87 12087 12167
intro 12168
* 1025 5
= 12170 1
* 1 18
* 5 1025
= 12173 1
+ 8085 64
+ 6711 6735
= 12176 1
+ 70 64
+ 148 6735
+ 148 1
= 12179 12180
spec 66 1 963
spec 65 5 12182
refl 12178
law 12184
subst 12181 64 59 12183 12185
+ 1 6735
= 12176 12187
spec 65 17 12182
refl 12175
law 12190
subst 12188 8085 70 12189 12191
subst 12177 12178 77 12186 12192
* 5 113
+ 6711 59
= 12194 12195
spec 73 17 6131
spec 12196 5 12197
subst 12174 12175 77 12193 12198
* 1025 1
* 1 1025
= 12200 12201
spec 66 18 963
spec 12202 1 12203
subst 12171 12172 77 12199 12204
gen 12205
gen 12206
gen 12207
mp 81 12169 12208
intro 12209
* 17 11289
* 17 193
+ 69 12212
= 12211 12213
imp 72 12214
all 12215
* 5 1490
+ 59 12101
= 12217 12218
ind 72
* 17 8702
= 12221 1
= 69 1
+ 59 0
+ 69 0
= 12225 12147
refl 12224
law 12227
subst 12226 0 12101 12116 12228
= 1 12225
add0 59
law 12231
subst 12230 12224 59 12232 12228
subst 12223 12224 12218 12229 12233
= 12221 70
refl 12217
law 12236
subst 12235 1490 1 8737 12237
subst 12222 59 12218 12234 12238
mp 12219 12220 12239
* 112 11303
= 12241 1
* 17 9
s 18
* 112 12244
= 12245 1
+ 68 17
* 112 18
+ 12248 112
= 12249 1
+ 71 17
+ 348 148
+ 12252 112
= 12253 1
+ 70 17
+ 69 12255
+ 148 112
+ 348 12257
+ 348 1
= 12258 12259
* 112 6
= 1 12261
mulS 17 1
law 12263
refl 12212
law 12265
subst 12262 12212 12255 12264 12266
refl 12256
law 12268
subst 12260 12255 12212 12267 12269
+ 12252 1
+ 348 12180
= 12271 12272
+ 6706 5
+ 12274 1
+ 6706 8
= 12275 12276
all 12277
spec 23 69 963
spec 12278 70 12279
spec 12273 17 12280
subst 12254 12256 12213 12270 12281
= 12249 3689
refl 12247
law 12284
subst 12283 68 71 963 12285
subst 12250 12251 12213 12282 12286
mulS 17 8
law 12288
subst 12246 12247 12213 12287 12289
= 12241 238
addS 5 1
law 12292
refl 12211
law 12294
subst 12291 11289 9 12293 12295
subst 12242 12243 12213 12290 12296
intro 12297
gen 12298
mp 12216 12240 12299
gen 12300
gen 12301
mp 75 12210 12302
intro 12303
= 12089 10288
imp 65 12305
all 12306
= 12095 48
ind 65
= 12101 1
* 0 5
= 1 12311
spec 49 1 963
refl 48
law 12314
subst 12312 48 0 12313 12315
subst 12310 0 48 12316 12106
mp 12308 12309 12317
= 12136 1
= 12133 1
+ 64 5
* 6 17
= 1 12322
spec 62 1 963
spec 61 5 12324
refl 10288
law 12326
subst 12323 10288 12321 12325 12327
= 12133 42
refl 12131
law 12330
subst 12329 59 64 963 12331
subst 12320 12321 10288 12328 12332
subst 12319 12131 10288 12333 12139
intro 12334
gen 12335
mp 12307 12318 12336
gen 12337
mp 67 12304 12338
intro 12339
* 6 193
+ 12089 193
= 12341 12342
imp 61 12343
all 12344
+ 12095 0
= 10412 12346
ind 61
= 10416 1
+ 12101 0
= 1 12350
add0 12095
law 12352
refl 12346
law 12354
subst 12351 12346 12095 12353 12355
subst 1289 12095 12346 12356 12109
subst 12349 0 12346 12357 10420
mp 12347 12348 12358
* 168 6
= 12360 1
+ 8956 168
= 12362 1
+ 60 6
+ 69 5
+ 12365 168
= 12366 1
+ 60 5
s 12368
+ 12365 17
s 12370
= 12371 1
+ 12131 1
s 12373
+ 12133 5
s 12375
= 12376 1
+ 12131 193
+ 12133 6
= 12379 11291
refl 12378
law 12381
subst 12380 12131 12089 12142 12382
= 1 12379
addS 12131 1
law 12385
subst 12384 12378 12374 12386 12382
subst 12377 12378 12342 12383 12387
= 12371 193
+ 12365 1
+ 12147 5
= 12390 12391
+ 445 1
+ 12259 5
= 12393 12394
all 12395
spec 29 59 963
spec 12396 1 12397
spec 12392 5 12398
refl 12369
law 12400
subst 12389 12368 12373 12399 12401
subst 12372 12374 12342 12388 12402
addS 60 5
law 12404
subst 12367 12369 12342 12403 12405
= 12362 11295
subst 12407 58 60 963 10544
subst 12363 12364 12342 12406 12408
mulS 6 1
law 12410
subst 12361 10542 12342 12409 12411
intro 12412
gen 12413
mp 12345 12359 12414
gen 12415
mp 63 12340 12416
intro 12417
* 51 193
= 12419 193
imp 56 12420
all 12421
* 51 0
= 12423 0
ind 56
mul0 51
law 12426
mp 12424 12425 12427
* 51 6
= 12429 1
+ 55 51
+ 6544 51
= 12432 1
+ 55 0
s 12434
+ 6544 0
s 12436
= 12437 1
s 55
s 6544
= 12440 193
refl 12439
law 12442
subst 12441 55 1 963 12443
= 12437 193
add0 55
law 12446
refl 12435
law 12448
subst 12445 12434 55 12447 12449
subst 12438 12439 193 12444 12450
addS 55 0
law 12452
subst 12433 12435 193 12451 12453
mulS 51 1
law 12455
subst 12430 12431 193 12454 12456
intro 12457
gen 12458
mp 12422 12428 12459
mp 57 12418 12460
intro 12461
= 6077 1
+ 12095 1
+ 12101 5
= 12465 1
= 12465 13
refl 12464
law 12468
subst 12467 12095 0 12106 12469
subst 12466 2 1 12075 12470
mulS 1 0
law 12472
subst 12463 12464 1 12471 12473
gen 12474
mp 54 12462 12475
intro 12476
* 0 193
= 12478 0
imp 49 12479
all 12480
* 0 0
= 12482 0
ind 49
mul0 0
law 12485
mp 12483 12484 12486
* 0 6
= 12488 1
+ 48 0
+ 12311 0
= 12491 1
add0 48
law 12493
subst 12492 48 0 963 12494
mulS 0 1
law 12496
subst 12489 12490 0 12495 12497
intro 12498
gen 12499
mp 12481 12487 12500
mp 50 12477 12501
intro 12502
= 113 25
imp 12504 4812
= 128 8
= 127 5
imp 12506 12507
all 12508
spec 40 17 963
spec 12509 5 12510
spec 12505 1 12511
= 135 1
= 11351 1
spec 14 5 8730
subst 12514 13 8 12515 963
subst 12513 42 8 12516 11387
mp 36 12512 12517
intro 12518
gen 12519
gen 12520
gen 12521
mp 47 12503 12522
intro 12523
+ 17 193
= 12525 11289
imp 12526 37
imp 38 12527
all 12528
= 8702 1490
imp 12530 104
ind 38
subst 12055 1490 1 8737 963
subst 4410 8702 1 12533 11308
intro 12534
mp 12531 12532 12535
= 11346 9
inj 25 8
law 12538
+ 112 6
= 12540 1
subst 12541 11289 9 12293 963
= 1 12540
addS 17 1
law 12544
refl 12525
law 12546
subst 12543 12525 11346 12545 12547
subst 11349 12525 9 12542 12548
mp 12537 12539 12549
mp 36 963 12550
intro 12551
intro 12552
gen 12553
mp 12529 12536 12554
gen 12555
gen 12556
mp 41 12524 12557
intro 12558
+ 112 18
= 12560 1
+ 1025 5
= 12562 1
+ 17 112
+ 12564 1
= 12565 6781
spec 3160 17 3161
spec 12566 1 12567
= 12562 13
spec 3690 5 3691
refl 19
law 12571
subst 12569 18 3031 12570 12572
subst 12563 3032 31 12568 12573
= 1 12562
+ 1025 1
= 12576 6780
spec 6805 5 6806
spec 12577 1 12578
subst 12575 19 20 12579 12572
subst 12561 19 31 12574 12580
gen 12581
gen 12582
gen 12583
mp 35 12559 12584
intro 12585
+ 17 13
+ 135 17
= 1 12588
spec 6805 1 6806
spec 3159 5 12590
refl 26
law 12592
subst 12589 26 12587 12591 12593
= 12560 113
refl 20
law 12596
subst 12595 8 13 3097 12597
subst 12561 12587 26 12594 12598
subst 12563 20 26 12599 12579
gen 12600
gen 12601
gen 12602
mp 30 12586 12603
intro 12604
+ 18 193
+ 17 11289
= 12606 12607
imp 21 12608
all 12609
+ 8 0
+ 5 1490
= 12611 12612
ind 21
+ 18 0
= 12615 1
= 18 25
= 1 8702
refl 1490
law 12619
subst 12618 1490 1 8737 12620
refl 8
law 12622
subst 12617 1 1490 12621 12623
add0 8
law 12625
subst 12616 8 12612 12624 12626
mp 12613 12614 12627
+ 1025 6
= 12629 1
s 19
s 12562
= 12632 1
s 20
s 12560
= 12635 1
+ 17 9
+ 112 12244
= 12638 113
= 1 11303
subst 12640 11289 9 12293 11319
refl 12637
law 12642
subst 12639 9 11289 12641 12643
= 1 12638
addS 17 8
law 12646
subst 12645 12637 12634 12647 12643
subst 12636 12637 12607 12644 12648
= 12632 193
refl 12631
law 12651
subst 12650 19 20 963 12652
subst 12633 12634 12607 12649 12653
addS 18 1
law 12655
subst 12630 12631 12607 12654 12656
intro 12657
gen 12658
mp 12610 12628 12659
gen 12660
gen 12661
mp 24 12605 12662
intro 12663
= 11289 8672
imp 14 12665
all 12666
= 1490 2
ind 14
+ 0 5
= 1 12670
refl 2
law 12672
subst 12671 2 1 12075 12673
subst 12053 1 2 12674 8737
mp 12668 12669 12675
= 12244 1
s 13
= 1 8675
spec 11 1 963
spec 10 5 12680
subst 12679 8672 12678 12681 8749
= 12244 193
refl 9
law 12684
subst 12683 8 13 963 12685
subst 12677 12678 8672 12682 12686
subst 11304 9 8672 12687 12293
intro 12688
gen 12689
mp 12667 12676 12690
gen 12691
mp 16 12664 12692
intro 12693
+ 6 193
s 11289
= 12695 12696
imp 10 12697
all 12698
+ 193 0
= 12700 8734
ind 10
+ 6 0
= 12703 1
subst 11240 1 1490 12621 11265
add0 193
law 12706
subst 12704 193 8734 12705 12707
mp 12701 12702 12708
+ 168 6
= 12710 1
s 7
s 8678
= 12713 1
s 9
s 12244
= 12716 193
refl 12715
law 12718
subst 12717 9 11289 12641 12719
= 12713 193
refl 12712
law 12722
subst 12721 7 9 963 12723
subst 12714 12715 12696 12720 12724
addS 6 1
law 12726
subst 12711 12712 12696 12725 12727
intro 12728
gen 12729
mp 12699 12709 12730
gen 12731
mp 12 12694 12732
intro 12733
+ 0 193
= 12735 193
imp 3 12736
all 12737
+ 0 0
= 12739 0
ind 3
mp 12740 12741 1622
+ 0 6
= 12743 1
s 2
s 12670
= 12746 193
refl 12745
law 12748
subst 12747 2 1 963 12749
addS 0 1
law 12751
subst 12744 12745 193 12750 12752
intro 12753
gen 12754
mp 12738 12742 12755
mp 4 12734 12756"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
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
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n11) * n5))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (n15 + (n7 * n12))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) + (n15 + (n7 * n12)))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n16 + (n7 * n13)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ ((n15 + n16) + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + ((n15 + n16) + (n7 * n14)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → ((n8 + n9) = n10))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n11) * n5))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (n15 + (n7 * n12))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) + (n15 + (n7 * n12)))))) ∧ (((∃ n17 : Nat, (((Nat.succ (n16 + (n7 * n13))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n16 + (n7 * n13)))))) ∧ ((∃ n17 : Nat, (((Nat.succ ((n15 + n16) + (n7 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + ((n15 + n16) + (n7 * n14)))))))))))))))))) → ((n8 + n9) = n10)))))))))))))))))))) :=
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
