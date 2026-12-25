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
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
= 0 10
v n1
= 12 10
imp 11 13
s 10
+ 15 2
= 16 4
imp 17 6
all 18
imp 19 6
s 12
+ 21 2
v n5
= 22 23
imp 24 6
all 25
imp 26 6
v n2
* 4 28
+ 29 2
= 30 0
imp 31 6
imp 27 32
imp 33 6
imp 34 6
all 35
imp 36 6
imp 20 37
imp 38 6
imp 14 39
imp 40 6
= 2 28
imp 11 42
= 22 4
imp 44 6
all 45
imp 46 6
* 4 2
+ 48 12
= 49 0
imp 50 6
all 51
imp 52 6
imp 53 6
imp 47 54
imp 55 6
imp 20 56
imp 57 6
imp 43 58
imp 59 6
imp 42 6
imp 13 61
imp 62 6
imp 60 63
imp 41 64
imp 9 65
all 66
all 67
all 68
all 69"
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
= 1 17
hyp
= 94 0
= 0 0
imp 365 366
= 190 109
imp 368 76
all 369
imp 370 76
* 109 0
+ 372 1
= 373 94
imp 374 76
imp 242 375
imp 376 76
imp 377 76
all 378
imp 379 76
imp 371 380
imp 381 76
imp 367 382
imp 383 76
imp 365 263
= 129 94
imp 386 76
imp 242 387
imp 388 76
imp 389 76
all 390
imp 391 76
imp 371 392
imp 393 76
imp 385 394
imp 395 76
= 109 0
imp 397 262
= 190 206
imp 399 76
all 400
imp 401 76
v n6
= 7 403
imp 404 76
all 405
imp 406 76
* 206 94
+ 408 1
= 409 109
imp 410 76
imp 407 411
imp 412 76
imp 413 76
all 414
imp 415 76
imp 402 416
imp 417 76
imp 398 418
imp 419 76
imp 397 164
* 206 5
+ 422 1
= 423 109
imp 424 76
imp 407 425
imp 426 76
imp 427 76
all 428
imp 429 76
imp 402 430
imp 431 76
imp 421 432
imp 433 76
imp 434 250
imp 420 435
= 206 0
imp 437 263
= 190 403
imp 439 76
all 440
imp 441 76
v n7
= 7 443
imp 444 76
all 445
imp 446 76
* 403 17
+ 448 1
= 449 206
imp 450 76
imp 447 451
imp 452 76
imp 453 76
all 454
imp 455 76
imp 442 456
imp 457 76
imp 438 458
imp 459 76
imp 437 164
* 403 5
+ 462 1
= 463 206
imp 464 76
imp 447 465
imp 466 76
imp 467 76
all 468
imp 469 76
imp 442 470
imp 471 76
imp 461 472
imp 473 76
imp 474 86
imp 460 475
all 476
= 274 403
imp 478 76
imp 272 479
imp 480 76
imp 481 76
all 482
imp 483 76
imp 268 484
imp 485 76
imp 264 486
imp 487 76
= 287 403
imp 489 76
imp 272 490
imp 491 76
imp 492 76
all 493
imp 494 76
imp 268 495
imp 496 76
imp 286 497
imp 498 76
imp 499 86
imp 488 500
all 501
all 502
spec 303 17 364
spec 503 94 504
spec 477 5 505
spec 436 0 506
mp 396 507 364
= 228 109
imp 509 76
all 510
imp 511 76
* 94 0
+ 513 17
= 514 17
imp 515 76
imp 512 516
imp 517 76
imp 397 366
* 206 0
+ 520 1
= 521 109
imp 522 76
imp 407 523
imp 524 76
imp 525 76
all 526
imp 527 76
imp 402 528
imp 529 76
imp 519 530
imp 531 76
imp 377 532
imp 427 460
all 534
= 309 206
imp 536 76
imp 308 537
imp 538 76
imp 539 488
all 540
all 541
spec 317 17 364
spec 542 94 543
spec 535 0 544
spec 533 17 545
mp 512 364 364
+ 372 94
= 548 1
+ 0 17
spec 3 17 364
+ 1 94
= 548 552
mul0 94
law 554
refl 514
law 556
subst 553 513 0 555 557
subst 549 550 17 551 558
mp 515 547 559
intro 560
mp 518 546 561
mp 384 508 562
mp 263 364 563
= 17 17
imp 365 565
* 109 1
+ 567 94
= 568 94
imp 569 76
all 570
imp 571 76
imp 572 76
imp 512 573
imp 574 76
imp 371 575
imp 576 76
imp 566 577
imp 578 76
imp 365 363
+ 567 5
= 581 94
imp 582 76
all 583
imp 584 76
imp 585 76
imp 272 586
imp 587 76
imp 371 588
imp 589 76
imp 580 590
imp 591 76
imp 397 319
= 142 206
imp 594 76
all 595
imp 596 76
* 206 1
+ 598 17
= 599 109
imp 600 76
all 601
imp 602 76
imp 603 76
imp 597 604
imp 605 76
imp 402 606
imp 607 76
imp 593 608
imp 609 76
imp 397 338
+ 598 5
= 612 109
imp 613 76
all 614
imp 615 76
imp 616 76
imp 242 617
imp 618 76
imp 402 619
imp 620 76
imp 611 621
imp 622 76
imp 623 86
imp 610 624
= 5 109
imp 437 626
= 142 403
imp 628 76
all 629
imp 630 76
* 403 1
+ 632 17
= 633 206
imp 634 76
all 635
imp 636 76
imp 637 76
imp 631 638
imp 639 76
imp 442 640
imp 641 76
imp 627 642
imp 643 76
= 1 109
imp 437 645
+ 632 5
= 647 206
imp 648 76
all 649
imp 650 76
imp 651 76
imp 407 652
imp 653 76
imp 442 654
imp 655 76
imp 646 656
imp 657 76
imp 658 86
imp 644 659
all 660
= 5 206
imp 262 662
= 326 403
imp 664 76
all 665
imp 666 76
imp 667 76
imp 324 668
imp 669 76
imp 268 670
imp 671 76
imp 663 672
imp 673 76
= 1 206
imp 262 675
= 340 403
imp 677 76
all 678
imp 679 76
imp 680 76
imp 308 681
imp 682 76
imp 268 683
imp 684 76
imp 676 685
imp 686 76
imp 687 86
imp 674 688
all 689
all 690
spec 356 17 364
spec 691 94 692
spec 661 1 693
spec 625 17 694
mp 592 695 364
imp 377 623
imp 427 658
all 698
imp 539 687
all 700
all 701
spec 361 17 364
spec 702 94 703
spec 699 0 704
spec 697 17 705
mp 518 706 561
mp 579 696 707
mp 363 564 708
intro 709
intro 710
intro 711
intro 712
gen 713
gen 714
gen 715
gen 716
intro 717
= 0 17
= 0 1
imp 720 76
imp 194 721
spec 162 0 364
spec 722 17 723
= 190 6
imp 725 76
all 726
imp 727 76
= 190 141
imp 729 76
all 730
imp 731 76
imp 159 194
imp 732 733
= 190 17
imp 735 76
all 736
imp 737 76
imp 90 194
imp 738 739
all 740
spec 107 189 364
spec 741 166 742
spec 734 17 743
imp 84 728
spec 148 0 364
spec 745 1 746
spec 84 1 364
mp 84 747 748
mp 728 744 749
mp 308 364 364
intro 751
intro 752
mp 312 364 753
intro 754
dne 755
mp 308 750 756
mp 268 724 757
refl 17
law 759
subst 338 17 0 364 760
mp 719 758 761
intro 762
dne 763
intro 764
mp 339 364 765
mp 308 364 756
spec 342 5 364
mp 310 364 364
intro 769
intro 770
mp 312 364 771
intro 772
dne 773
mp 310 768 774
intro 775
mp 344 767 776
intro 777
intro 778
mp 348 766 779
intro 780
intro 781
gen 782
gen 783
gen 784
gen 785
mp 362 718 786
intro 787
imp 262 76
imp 512 328
imp 790 76
= 142 109
imp 792 76
all 793
imp 794 76
+ 567 17
= 796 206
imp 797 76
all 798
imp 799 76
imp 800 76
imp 795 801
imp 802 76
= 94 17
imp 232 798
imp 805 76
imp 804 76
imp 86 807
= 205 206
imp 809 76
all 810
imp 811 76
+ 243 94
= 813 206
imp 814 76
imp 812 815
imp 816 76
+ 207 1
= 818 403
imp 819 76
all 820
imp 821 76
* 206 17
+ 823 109
= 824 403
imp 825 76
imp 822 826
imp 827 76
= 423 403
imp 829 76
imp 407 830
imp 831 76
= 109 1
imp 833 76
imp 37 834
imp 835 76
imp 832 836
imp 828 837
s 403
+ 839 1
= 840 443
imp 841 76
all 842
imp 843 76
* 403 94
+ 845 206
= 846 443
imp 847 76
imp 844 848
imp 849 76
= 463 443
imp 851 76
imp 447 852
imp 853 76
= 206 1
imp 855 76
imp 249 856
imp 857 76
imp 854 858
imp 850 859
all 860
v n8
= 228 862
imp 863 76
all 864
imp 865 76
* 443 109
+ 867 17
= 868 862
imp 869 76
imp 866 870
imp 871 76
= 7 862
imp 873 76
all 874
imp 875 76
* 443 5
+ 877 1
= 878 862
imp 879 76
imp 876 880
imp 881 76
= 109 5
imp 883 251
imp 884 76
imp 882 885
imp 872 886
all 887
all 888
v n9
= 228 890
imp 891 76
all 892
imp 893 76
* 862 94
+ 895 17
= 896 890
imp 897 76
imp 894 898
imp 899 76
= 7 890
imp 901 76
all 902
imp 903 76
* 862 5
+ 905 1
= 906 890
imp 907 76
imp 904 908
imp 909 76
imp 910 253
imp 900 911
all 912
all 913
all 914
v n10
= 234 916
imp 917 76
imp 232 918
imp 919 76
= 244 916
imp 921 76
imp 242 922
imp 923 76
imp 924 253
imp 920 925
all 926
all 927
all 928
all 929
spec 260 206 364
spec 930 109 931
spec 915 5 932
spec 889 94 933
spec 861 1 934
spec 838 17 935
mp 817 936 364
mp 806 937 364
mp 804 364 364
intro 939
intro 940
mp 808 938 941
intro 942
dne 943
intro 944
mp 232 364 364
mp 797 946 364
intro 947
mp 806 945 948
mp 804 364 949
intro 950
gen 951
mp 799 364 952
intro 953
dne 954
intro 955
mp 800 364 364
intro 957
intro 958
mp 802 364 959
intro 960
dne 961
mp 800 956 962
intro 963
mp 795 364 364
intro 965
intro 966
mp 802 364 967
intro 968
dne 969
mp 795 964 970
intro 971
imp 365 626
imp 371 803
imp 974 76
imp 973 975
mp 974 364 364
intro 977
intro 978
mp 976 364 979
intro 980
dne 981
= 0 94
imp 983 76
= 2 109
imp 985 76
all 986
imp 987 76
imp 721 194
imp 84 989
spec 183 0 364
spec 990 94 991
spec 84 94 364
mp 988 992 993
refl 0
law 995
subst 164 0 94 364 996
mp 365 364 997
intro 998
mp 984 994 999
mp 371 982 1000
mp 803 972 1001
intro 1002
mp 327 547 364
intro 1004
mp 791 1003 1005
mp 37 364 1006
intro 1007
gen 1008
mp 329 364 1009
intro 1010
dne 1011
intro 1012
mp 330 364 364
intro 1014
intro 1015
mp 332 364 1016
intro 1017
dne 1018
mp 330 1013 1019
intro 1020
mp 324 364 364
intro 1022
intro 1023
mp 332 364 1024
intro 1025
dne 1026
mp 324 1021 1027
intro 1028
mp 334 364 364
intro 1030
intro 1031
mp 336 364 1032
intro 1033
dne 1034
imp 719 76
= 2 94
imp 1037 76
all 1038
imp 1039 76
spec 990 17 991
spec 84 17 364
mp 1040 1041 1042
subst 164 0 17 364 996
mp 262 364 1044
intro 1045
mp 1036 1043 1046
mp 268 1035 1047
mp 333 1029 1048
mp 86 364 1049
intro 1050
= 1 5
mp 339 364 364
intro 1053
intro 1054
mp 350 364 1055
intro 1056
dne 1057
mp 262 1058 364
refl 1
law 1060
subst 1052 1 94 1059 1061
mp 320 364 364
intro 1063
intro 1064
mp 336 364 1065
intro 1066
dne 1067
mp 262 1068 364
subst 250 94 1 1062 1069
mp 86 364 1070
intro 1071
mp 789 1051 1072
intro 1073
dne 1074
intro 1075
intro 1076
gen 1077
gen 1078
gen 1079
gen 1080
mp 357 788 1081
intro 1082
mp 264 364 765
spec 279 1 364
mp 313 1085 364
intro 1086
intro 1087
mp 282 1084 1088
intro 1089
intro 1090
gen 1091
gen 1092
gen 1093
gen 1094
mp 318 1083 1095
intro 1096
mp 282 364 364
intro 1098
intro 1099
mp 284 364 1100
intro 1101
dne 1102
mp 268 1103 1047
= 129 206
imp 1105 76
imp 242 1106
imp 1107 76
imp 1108 76
all 1109
imp 1110 76
imp 371 1111
imp 1112 76
imp 385 1113
mp 1112 364 364
intro 1115
intro 1116
mp 1114 364 1117
intro 1118
dne 1119
mp 371 1120 1000
imp 804 160
+ 233 5
= 1123 206
imp 1124 76
imp 597 1125
imp 1126 76
= 228 403
imp 1128 76
all 1129
imp 1130 76
* 206 109
+ 1132 17
= 1133 403
imp 1134 76
imp 1131 1135
imp 1136 76
= 409 403
imp 1138 76
imp 407 1139
imp 1140 76
= 109 94
imp 1142 251
imp 1143 76
imp 1141 1144
imp 1137 1145
= 205 443
imp 1147 76
all 1148
imp 1149 76
* 403 206
+ 1151 94
= 1152 443
imp 1153 76
imp 1150 1154
imp 1155 76
= 206 5
= 94 1
imp 1158 76
imp 1157 1159
imp 1160 76
imp 854 1161
imp 1156 1162
all 1163
* 443 403
+ 1165 17
= 1166 862
imp 1167 76
imp 866 1168
imp 1169 76
= 403 5
imp 1171 251
imp 1172 76
imp 882 1173
imp 1170 1174
all 1175
all 1176
spec 915 94 932
spec 1177 5 1178
spec 1164 17 1179
spec 1146 1 1180
mp 1127 1181 364
mp 1108 1182 364
mp 1122 1183 941
intro 1184
dne 1185
intro 1186
mp 1105 364 364
intro 1188
intro 1189
mp 1107 364 1190
intro 1191
dne 1192
mp 1105 1187 1193
intro 1194
mp 242 364 364
intro 1196
intro 1197
mp 1107 364 1198
intro 1199
dne 1200
mp 242 1195 1201
intro 1202
mp 1108 1203 364
mp 804 364 1204
intro 1205
gen 1206
mp 1110 1121 1207
intro 1208
dne 1209
intro 1210
mp 275 364 364
intro 1212
intro 1213
mp 277 364 1214
intro 1215
dne 1216
mp 275 1211 1217
intro 1218
mp 272 364 364
intro 1220
intro 1221
mp 277 364 1222
intro 1223
dne 1224
mp 272 1219 1225
intro 1226
mp 278 1227 364
mp 37 364 1228
intro 1229
gen 1230
mp 280 1104 1231
intro 1232
dne 1233
mp 86 364 1234
intro 1235
mp 286 364 364
intro 1237
intro 1238
mp 297 364 1239
intro 1240
dne 1241
mp 262 1242 364
subst 1052 1 0 1243 1061
mp 264 364 364
intro 1245
intro 1246
mp 284 364 1247
intro 1248
dne 1249
mp 262 1250 364
subst 250 0 1 1244 1251
mp 86 364 1252
intro 1253
mp 789 1236 1254
intro 1255
dne 1256
intro 1257
intro 1258
gen 1259
gen 1260
gen 1261
gen 1262
mp 304 1097 1263
intro 1264
= 206 166
imp 1266 76
all 1267
spec 195 109 364
= 190 227
imp 1270 76
all 1271
imp 1272 76
= 190 204
imp 1274 76
all 1275
imp 1276 76
= 205 5
imp 1278 76
all 1279
imp 1280 76
imp 1281 194
imp 1277 1282
spec 741 141 742
spec 1283 109 1284
spec 745 17 746
mp 1040 1286 1042
mp 1273 1285 1287
intro 946
intro 1289
mp 237 364 1290
intro 1291
dne 1292
mp 232 1288 1293
mp 402 1269 1294
= 109 17
imp 249 76
imp 1296 1297
imp 1298 76
= 205 6
imp 1300 76
all 1301
imp 1302 76
* 166 109
+ 1304 94
= 1305 403
imp 1306 76
imp 1303 1307
imp 1308 76
* 166 17
+ 1310 5
= 1311 403
imp 1312 76
imp 146 1313
imp 1314 76
= 95 206
imp 1316 76
all 1317
imp 1318 76
+ 206 1
= 1320 94
imp 1321 76
all 1322
imp 1323 76
+ 403 1
= 1325 5
imp 1326 76
all 1327
imp 1328 76
= 8 403
imp 1330 76
all 1331
imp 1332 76
imp 1333 855
imp 1329 1334
spec 187 109 364
spec 1335 17 1336
= 228 141
imp 1338 76
all 1339
imp 1340 76
* 6 94
+ 1342 17
= 1343 443
+ 51 109
= 1345 443
= 8 109
imp 1347 76
all 1348
imp 1349 76
imp 1346 1350
imp 1344 1351
imp 1341 1352
= 205 227
imp 1354 76
all 1355
imp 1356 76
* 141 5
+ 1358 94
= 1359 862
* 141 1
+ 1361 206
= 1362 862
imp 1363 177
imp 1360 1364
imp 1357 1365
all 1366
= 818 204
imp 1368 76
all 1369
imp 1370 76
* 227 5
+ 1372 109
= 1373 890
* 227 1
+ 1375 17
= 1376 890
imp 1377 177
imp 1374 1378
imp 1371 1379
all 1380
all 1381
= 213 916
= 216 916
imp 1384 177
imp 1383 1385
imp 211 1386
all 1387
all 1388
all 1389
v n11
= 213 1391
= 216 1391
imp 1393 177
imp 1392 1394
imp 211 1395
all 1396
all 1397
all 1398
all 1399
spec 225 403 364
spec 1400 1 1401
spec 1390 5 1402
spec 1382 94 1403
spec 1367 17 1404
spec 1353 109 1405
mp 146 1406 364
mp 1312 1407 364
mp 1306 1408 364
mp 1324 1337 1409
= 818 141
imp 1411 76
all 1412
imp 1413 76
* 6 206
+ 1415 109
= 1416 443
+ 51 17
= 1418 443
imp 1419 1333
imp 1417 1420
imp 1414 1421
= 840 227
imp 1423 76
all 1424
imp 1425 76
+ 1358 206
= 1427 862
+ 1361 94
= 1429 862
imp 1430 177
imp 1428 1431
imp 1426 1432
all 1433
s 443
+ 1435 1
= 1436 204
imp 1437 76
all 1438
imp 1439 76
+ 1372 403
= 1441 890
imp 1442 1378
imp 1440 1443
all 1444
all 1445
spec 1390 94 1402
spec 1446 5 1447
spec 1434 109 1448
spec 1422 17 1449
mp 1303 1450 364
mp 1306 1451 364
mp 1312 1452 364
mp 1319 1410 1453
mp 1296 364 1454
+ 1304 5
= 1305 1456
+ 1 109
= 1458 42
imp 1459 1296
+ 1 206
= 1461 13
imp 1462 1157
all 1463
spec 46 94 364
spec 1464 5 1465
spec 1460 1304 1466
= 1416 1
= 443 1
= 1343 1418
refl 109
law 1471
subst 675 109 17 1454 1472
refl 1311
law 1474
subst 1470 17 109 1473 1475
= 1 1343
subst 1477 1311 403 364 1475
subst 1469 1311 1456 1476 1478
subst 1468 403 1456 1479 364
mp 1457 1467 1480
mp 249 1455 1481
intro 1482
intro 1483
mp 1312 364 364
intro 1485
intro 1486
mp 1314 364 1487
intro 1488
dne 1489
mp 1312 1484 1490
intro 1491
mp 146 364 364
intro 1493
intro 1494
mp 1314 364 1495
intro 1496
dne 1497
mp 146 1492 1498
intro 1499
= 228 5
imp 1501 76
all 1502
imp 1503 76
* 1 94
+ 1505 17
= 1506 443
imp 1507 76
imp 1504 1508
imp 1509 76
subst 1510 206 166 364 364
mp 1315 1500 1511
intro 1512
mp 1306 364 364
intro 1514
intro 1515
mp 1308 364 1516
intro 1517
dne 1518
mp 1306 1513 1519
intro 1520
mp 1303 364 364
intro 1522
intro 1523
mp 1308 364 1524
intro 1525
dne 1526
mp 1303 1521 1527
intro 1528
= 818 5
imp 1530 76
all 1531
imp 1532 76
* 1 206
+ 1534 109
= 1535 443
imp 1536 76
imp 1533 1537
imp 1538 76
subst 1539 206 166 364 364
mp 1309 1529 1540
mp 1299 364 1541
intro 1542
gen 1543
mp 1268 1295 1544
intro 1545
dne 1546
intro 1547
intro 1548
gen 1549
gen 1550
gen 1551
gen 1552
gen 1553
gen 1554
mp 261 1265 1555
intro 1556
* 207 17
+ 1558 109
s 1559
+ 1560 1
= 1561 1559
imp 1562 76
all 1563
imp 1564 76
spec 154 213 364
* 207 5
+ 1567 94
+ 1568 1
= 1569 1559
imp 1570 76
all 1571
imp 1572 76
= 1561 1568
imp 1574 76
all 1575
imp 1576 76
* 839 94
+ 1578 206
s 1579
+ 1580 1
* 839 17
+ 1582 109
= 1581 1583
imp 1584 76
all 1585
imp 1586 76
+ 1583 1
= 1588 5
imp 1589 76
all 1590
imp 1591 76
= 1581 5
imp 1593 76
all 1594
imp 1595 76
imp 1592 1596
imp 1587 1597
* 1435 109
+ 1599 403
s 1600
+ 1601 1
= 1602 17
imp 1603 76
all 1604
imp 1605 76
= 1602 5
imp 1607 76
all 1608
imp 1609 76
imp 90 1610
imp 1606 1611
all 1612
s 213
spec 107 1614 364
spec 1613 216 1615
spec 1598 213 1616
+ 1558 207
+ 1618 1
= 1619 1568
imp 1620 76
all 1621
imp 1622 76
= 1561 1618
imp 1624 76
all 1625
imp 1626 76
+ 1578 839
= 1581 1628
imp 1629 76
all 1630
imp 1631 76
+ 1628 1
= 1633 5
imp 1634 76
all 1635
imp 1636 76
imp 1637 1596
imp 1632 1638
+ 212 204
spec 1613 1640 1615
spec 1639 216 1641
+ 1558 204
+ 1643 1
= 1644 1618
imp 1645 76
all 1646
imp 1647 76
= 1561 1643
imp 1649 76
all 1650
imp 1651 76
+ 1578 207
= 1581 1653
imp 1654 76
all 1655
imp 1656 76
+ 1653 1
= 1658 5
imp 1659 76
all 1660
imp 1661 76
imp 1662 1596
imp 1657 1663
+ 212 227
spec 1613 1665 1615
spec 1664 1640 1666
= 1614 1665
= 1560 1
imp 1669 1596
spec 92 1614 364
spec 1670 1665 1671
= 1 1643
addS 212 94
law 1674
refl 1665
law 1676
subst 1673 1665 1614 1675 1677
mp 1668 1672 1678
mp 1652 1667 1679
+ 1558 1
= 1681 1558
imp 1682 76
all 1683
imp 1684 76
+ 1578 1
= 1686 1578
imp 1687 76
all 1688
imp 1689 76
+ 1578 5
= 1658 1691
imp 1692 76
all 1693
imp 1694 76
imp 1533 1695
imp 1690 1696
+ 1599 1
= 1698 1599
imp 1699 76
all 1700
imp 1701 76
+ 1599 17
+ 1703 1
+ 1599 5
= 1704 1705
imp 1706 76
all 1707
imp 1708 76
imp 90 1709
imp 1702 1710
all 1711
s 862
* 1713 206
+ 1714 1
= 1715 94
imp 1716 76
all 1717
imp 1718 76
+ 1714 17
+ 1720 1
= 1721 117
imp 1722 76
all 1723
imp 1724 76
imp 90 1725
imp 1719 1726
all 1727
all 1728
spec 126 212 364
spec 1729 212 1730
spec 1712 227 1731
spec 1697 204 1732
spec 79 212 364
mp 1685 1733 1734
mp 211 1735 364
mp 1648 1680 1736
mp 1627 1642 1737
+ 1567 1
= 1739 1568
imp 1740 76
all 1741
imp 1742 76
= 1619 1567
imp 1744 76
all 1745
imp 1746 76
= 1633 1582
imp 1748 76
all 1749
imp 1750 76
+ 1582 1
= 1752 5
imp 1753 76
all 1754
imp 1755 76
imp 1756 1637
imp 1751 1757
+ 1599 1435
+ 1759 1
= 1760 17
imp 1761 76
all 1762
imp 1763 76
= 1760 5
imp 1765 76
all 1766
imp 1767 76
imp 90 1768
imp 1764 1769
all 1770
spec 107 1640 364
spec 1771 215 1772
spec 1758 216 1773
* 207 141
+ 1775 1
= 1776 1567
imp 1777 76
all 1778
imp 1779 76
= 1619 1775
imp 1781 76
all 1782
imp 1783 76
* 839 227
= 1633 1785
imp 1786 76
all 1787
imp 1788 76
+ 1785 1
= 1790 5
imp 1791 76
all 1792
imp 1793 76
imp 1794 1637
imp 1789 1795
* 204 6
spec 1771 1797 1772
spec 1796 215 1798
= 1640 1797
= 1618 1
imp 1801 1637
spec 92 1640 364
spec 1802 1797 1803
= 1 1775
mulS 204 5
law 1806
refl 1797
law 1808
subst 1805 1797 1640 1807 1809
mp 1800 1804 1810
mp 1784 1799 1811
= 818 207
imp 1813 76
all 1814
imp 1815 76
= 840 839
imp 1817 76
all 1818
imp 1819 76
* 839 5
= 1790 1821
imp 1822 76
all 1823
imp 1824 76
imp 1504 1825
imp 1820 1826
= 1436 1435
imp 1828 76
all 1829
imp 1830 76
* 1435 17
+ 1832 1
* 1435 5
= 1833 1834
imp 1835 76
all 1836
imp 1837 76
imp 90 1838
imp 1831 1839
all 1840
+ 1713 1
= 1842 94
imp 1843 76
all 1844
imp 1845 76
* 1713 17
+ 1847 1
= 1848 130
imp 1849 76
all 1850
imp 1851 76
imp 90 1852
imp 1846 1853
all 1854
all 1855
spec 139 204 364
spec 1856 204 1857
spec 1841 6 1858
spec 1827 1 1859
spec 79 204 364
mp 1816 1860 1861
mp 159 1862 364
mp 1780 1812 1863
mp 1747 1774 1864
= 216 216
spec 1741 17 364
refl 216
law 1868
mp 1866 1867 1869
intro 1870
mp 1743 1865 1871
mp 1623 1738 1872
mp 1577 1617 1873
= 216 213
= 1568 1
imp 1876 1592
spec 92 216 364
spec 1877 213 1878
= 1 1559
refl 213
law 1881
subst 1880 213 206 364 1882
subst 1876 206 213 1883 364
mp 1875 1879 1884
mp 1573 1874 1885
mp 1565 1566 1886
intro 1887
imp 177 76
spec 202 1 364
spec 201 5 1890
mp 1889 1891 364
mp 159 1888 1892
intro 1893
dne 1894
intro 1895
intro 1896
intro 1897
gen 1898
gen 1899
gen 1900
gen 1901
gen 1902
gen 1903
mp 226 1557 1904
intro 1905
imp 1052 76
spec 183 1 364
spec 182 5 1908
imp 103 76
= 8 94
imp 1911 76
all 1912
imp 1913 76
imp 1910 1914
spec 179 5 364
spec 1915 1 1916
mp 173 1917 364
mp 177 1909 1918
imp 250 103
spec 92 5 364
spec 1920 1 1921
subst 1052 1 5 364 1061
mp 86 1922 1923
mp 90 364 1924
intro 1925
mp 1907 1919 1926
intro 1927
gen 1928
gen 1929
mp 203 1906 1930
intro 1931
spec 171 1 364
spec 722 1 723
mp 194 1934 364
subst 1052 1 0 364 1061
mp 720 1935 1936
intro 1937
mp 165 1933 1938
intro 1939
gen 1940
mp 196 1932 1941
intro 1942
= 142 17
imp 1944 76
all 1945
imp 1946 76
spec 154 5 364
= 228 17
imp 1949 76
all 1950
imp 1951 76
imp 90 1504
imp 1952 1953
= 205 17
imp 1955 76
all 1956
imp 1957 76
imp 90 1281
imp 1958 1959
all 1960
spec 107 6 364
spec 1961 1 1962
spec 1954 5 1963
imp 251 1504
imp 103 1965
spec 183 5 364
spec 1966 1 1967
mp 90 1968 364
mp 160 1969 364
mp 159 1964 1970
mp 177 1971 364
mp 1947 1948 1972
intro 1973
dne 1974
intro 1975
intro 1976
gen 1977
gen 1978
mp 188 1943 1979
intro 1980
mp 165 1933 364
= 205 94
imp 1983 76
all 1984
imp 1985 76
spec 1984 1 364
+ 204 5
= 1988 1
= 1 115
refl 117
law 1991
subst 1990 117 17 364 1992
subst 338 17 117 1993 760
= 1988 110
refl 5
law 1996
subst 363 5 166 364 1997
+ 189 552
+ 94 166
+ 109 6
= 1 2001
= 2001 1
+ 94 190
+ 189 5
+ 109 2005
= 2006 1
+ 189 95
+ 109 5
+ 189 2009
= 2010 190
= 110 1458
spec 15 94 364
spec 2012 1 2013
refl 2008
law 2015
subst 2011 95 552 2014 2016
+ 109 190
+ 189 110
= 2018 2019
+ 206 8
+ 5 1320
= 2021 2022
all 2023
spec 34 94 364
spec 2024 189 2025
spec 2020 1 2026
subst 2007 2008 1999 2017 2027
= 2001 110
= 6 1
+ 1 189
spec 15 1 364
spec 14 189 2032
+ 5 189
= 1 2034
= 2034 1
+ 1 0
s 2037
+ 5 0
s 2039
= 2040 166
add0 1
law 2042
refl 2038
law 2044
subst 2041 2037 1 2043 2045
addS 1 0
law 2047
subst 2036 2038 166 2046 2048
refl 2031
law 2050
subst 2035 2031 166 2049 2051
subst 2030 2031 190 2033 2052
refl 2000
law 2054
subst 2029 166 190 2053 2055
subst 2003 2004 1999 2028 2056
subst 2002 2000 1999 2057 2055
+ 189 94
+ 2059 1
+ 189 109
+ 2061 5
= 2062 1
+ 2061 1
= 2064 2019
+ 2005 1
+ 189 8
= 2066 2067
all 2068
spec 23 189 364
spec 2069 94 2070
spec 2065 1 2071
subst 2063 2008 1999 2017 2072
= 1988 13
= 204 1
+ 94 189
spec 2012 189 2013
+ 109 189
= 1 2078
= 2078 1
+ 94 0
s 2081
+ 109 0
s 2083
= 2084 166
add0 94
law 2086
refl 2082
law 2088
subst 2085 2081 94 2087 2089
addS 94 0
law 2091
subst 2080 2082 227 2090 2092
refl 2076
law 2094
subst 2079 2076 227 2093 2095
subst 2075 2076 2059 2077 2096
refl 228
law 2098
subst 2074 227 2059 2097 2099
subst 1989 2060 1999 2073 2100
subst 1989 1999 2000 2058 2101
subst 1995 166 5 1998 2102
subst 1989 117 17 1994 2103
mp 1949 1987 2104
intro 2105
mp 1986 364 2106
intro 2107
gen 2108
mp 169 1982 2109
intro 2110
dne 2111
mp 1952 364 2112
intro 2113
= 94 95
= 1 2081
+ 17 0
add0 17
law 2118
refl 2117
law 2120
subst 2116 2117 17 2119 2121
subst 2115 0 1 1936 2122
subst 1158 25 5 364 2123
mp 37 364 2124
intro 2125
dne 2126
mp 1952 364 2127
intro 2128
mp 165 2114 2129
intro 2130
dne 2131
mp 1952 364 2132
intro 2133
gen 2134
mp 89 364 2135
intro 2136
dne 2137
intro 2138
intro 2139
gen 2140
gen 2141
mp 184 1981 2142
intro 2143
imp 159 76
= 8 141
imp 2146 76
all 2147
imp 2148 76
imp 2145 2149
all 2150
imp 179 2151
all 2152
imp 84 76
= 8 0
imp 2155 76
all 2156
imp 2157 76
imp 2154 2158
all 2159
ind 179
mp 84 364 748
intro 2162
dne 2163
intro 2164
gen 2165
mp 2160 2161 2166
= 25 227
imp 2168 76
all 2169
imp 2170 76
= 8 204
imp 2172 76
all 2173
imp 2174 76
spec 148 1 364
spec 147 17 2176
= 110 5
imp 2178 76
all 2179
imp 2180 76
imp 2181 76
imp 2182 1350
spec 2183 1 364
imp 2181 1303
spec 148 17 364
spec 2185 1 2186
mp 103 2187 364
subst 1281 166 5 1998 2188
mp 1952 364 2189
intro 2190
mp 1910 2184 2191
mp 1914 2177 2192
subst 2175 166 5 1998 2193
mp 2171 364 2194
intro 2195
gen 2196
mp 169 1982 2197
intro 2198
dne 2199
mp 2149 364 2200
intro 2201
= 8 227
imp 2203 76
all 2204
imp 2205 76
spec 84 6 364
subst 2206 0 1 1936 2207
mp 2149 364 2208
intro 2209
mp 165 2202 2210
intro 2211
dne 2212
intro 2213
gen 2214
intro 2215
gen 2216
mp 2153 2167 2217
mp 180 2144 2218
intro 2219
= 166 0
imp 2221 76
= 6 166
imp 2223 76
all 2224
imp 2225 76
imp 2222 2226
imp 171 2227
all 2228
imp 366 76
= 0 166
imp 2231 76
all 2232
imp 2233 76
imp 2230 2234
ind 171
mp 366 364 996
intro 2237
dne 2238
intro 2239
mp 2235 2236 2240
= 166 166
spec 2224 1 364
refl 166
law 2244
mp 2242 2243 2245
intro 2246
intro 2247
intro 2248
gen 2249
mp 2229 2241 2250
mp 172 2220 2251
intro 2252
mp 159 1964 364
spec 92 1 364
spec 91 5 2255
subst 363 5 1 364 1997
mp 1052 2256 2257
mp 177 2254 2258
mp 1947 1948 2259
intro 2260
intro 2261
gen 2262
gen 2263
mp 163 2253 2264
intro 2265
nz 1
law 2267
+ 5 166
= 2269 2039
+ 1 6
= 2271 2037
= 6 0
imp 2272 2273
+ 1 141
= 2275 13
= 141 5
imp 2276 2277
all 2278
spec 46 166 364
spec 2279 0 2280
spec 2274 5 2281
+ 17 6
= 2283 1
+ 141 5
= 2285 1
= 1 2117
add0 5
law 2288
refl 2039
law 2290
subst 2287 2039 5 2289 2291
subst 2286 5 2039 2292 364
+ 189 13
= 1 2285
+ 189 17
+ 2296 5
= 2297 1
+ 189 18
= 2299 190
= 25 42
spec 15 5 364
spec 2301 1 2302
refl 2067
law 2304
subst 2300 8 13 2303 2305
+ 2296 1
+ 189 25
= 2307 2308
spec 2069 5 2070
spec 2309 1 2310
subst 2298 2067 2294 2306 2311
= 2285 13
= 141 1
spec 2301 189 2302
+ 17 189
= 1 2316
= 2316 1
s 2117
= 2319 166
refl 2040
law 2321
subst 2320 2039 5 2289 2322
addS 5 0
law 2324
subst 2318 2040 6 2323 2325
refl 2034
law 2327
subst 2317 2034 6 2326 2328
subst 2314 2034 2005 2315 2329
refl 7
law 2331
subst 2313 6 2005 2330 2332
subst 2286 2066 2294 2312 2333
subst 2295 7 2294 2334 2332
+ 5 190
+ 17 2005
= 2337 1
+ 17 190
= 2339 2308
+ 94 8
+ 5 95
= 2341 2342
all 2343
spec 34 5 364
spec 2344 189 2345
spec 2340 1 2346
subst 2338 2067 2294 2306 2347
= 2283 25
refl 2269
law 2350
subst 2349 166 190 2053 2351
subst 2284 2336 2294 2348 2352
subst 2284 2294 7 2335 2353
subst 2284 7 2039 2293 2354
mp 2270 2282 2355
mp 2221 2268 2356
mp 76 364 2357
intro 2358
gen 2359
mp 152 364 2360
intro 2361
dne 2362
intro 2363
gen 2364
mp 155 2266 2365
intro 2366
spec 1339 1 364
+ 227 5
= 2369 166
= 1 117
refl 25
law 2372
subst 2371 25 5 364 2373
subst 363 5 25 2374 1997
= 2369 1
+ 189 42
s 25
s 117
= 1 2379
= 2379 1
+ 42 189
+ 5 94
+ 2383 189
= 2384 1
+ 1 2296
= 2336 2067
spec 34 1 364
spec 33 189 2388
spec 2387 17 2389
+ 1 2316
+ 5 2076
= 2392 8
= 95 552
spec 15 17 364
spec 2394 189 2395
refl 2391
law 2397
subst 2393 2316 2296 2396 2398
+ 2383 1
= 2400 2342
spec 23 1 364
spec 22 17 2402
spec 2401 189 2403
subst 2385 2391 2386 2399 2404
subst 2385 2386 2377 2390 2405
s 42
= 1 2384
+ 42 0
s 2409
+ 2383 0
s 2411
= 2412 166
add0 42
law 2414
refl 2410
law 2416
subst 2413 2409 42 2415 2417
addS 42 0
law 2419
subst 2385 2410 2407 2418 2420
refl 2382
law 2422
subst 2408 2382 2407 2421 2423
= 2379 166
spec 2394 1 2395
refl 2378
law 2427
subst 2425 25 42 2426 2428
subst 2381 2407 2382 2424 2429
subst 2381 2382 2377 2406 2430
subst 2380 2378 2377 2431 2428
+ 2059 5
= 2433 1
+ 189 117
= 2435 190
refl 2308
law 2437
subst 2436 25 42 2426 2438
= 2060 2008
spec 2069 17 2070
spec 2440 1 2441
subst 2434 2308 2377 2439 2442
= 2369 13
= 227 1
= 1 2076
= 2076 1
= 2082 166
refl 2319
law 2449
subst 2448 2117 17 2119 2450
addS 17 0
law 2452
subst 2447 2319 141 2451 2453
refl 2316
law 2455
subst 2446 2316 141 2454 2456
subst 2445 2316 2296 2396 2457
refl 142
law 2459
subst 2444 141 2296 2458 2460
subst 2376 2307 2377 2443 2461
subst 2376 2377 2378 2432 2462
subst 2370 25 5 2375 2463
mp 143 2368 2464
intro 2465
mp 1341 364 2466
intro 2467
gen 2468
mp 89 364 2469
intro 2470
dne 2471
intro 2472
gen 2473
gen 2474
mp 149 2367 2475
intro 2476
= 409 128
imp 2478 76
all 2479
imp 2480 76
* 403 109
+ 2482 1
= 2483 408
imp 2484 76
all 2485
imp 2486 76
* 5 94
+ 2488 567
+ 408 2489
= 2490 128
spec 2485 2489 364
* 17 109
+ 2493 57
+ 2482 2494
= 2495 1505
+ 206 5
+ 403 17
= 1 2498
refl 2497
law 2500
subst 2499 2497 109 364 2501
subst 675 109 2497 2502 1472
* 2498 5
+ 2493 2504
+ 2482 2505
* 2498 1
= 2506 2507
= 1 2009
refl 95
law 2510
subst 2509 95 17 364 2511
subst 338 17 95 2512 760
= 2506 1
* 94 206
+ 2488 2515
+ 1534 2516
+ 57 2517
* 2497 95
* 2498 2009
= 1 2520
= 2520 1
+ 5 206
* 2523 552
+ 17 403
+ 5 109
* 2525 2526
= 2527 1
+ 57 2488
+ 1534 2515
+ 2529 2530
* 5 17
+ 2532 2493
* 5 403
* 109 403
+ 2534 2535
+ 2533 2536
= 2537 1
+ 2488 2530
+ 57 2539
+ 2493 2536
+ 2532 2541
+ 2532 1
= 2542 2543
+ 2534 1
+ 2493 2545
+ 2493 1
+ 2534 2547
= 2546 2548
+ 2515 8
+ 2515 1
+ 5 2551
= 2550 2552
all 2553
spec 34 2488 364
spec 2554 1534 2555
spec 2549 2515 2556
refl 2540
law 2558
subst 2544 2539 2517 2557 2559
+ 2533 1
+ 2532 2547
= 2561 2562
* 17 94
+ 2564 5
+ 2565 1
+ 2564 8
= 2566 2567
all 2568
spec 23 57 364
spec 2569 2488 2570
spec 2563 2530 2571
subst 2538 2540 2518 2560 2572
* 5 552
* 206 552
+ 2574 2575
* 17 2526
* 403 2526
+ 2577 2578
= 2579 1
+ 2529 2575
+ 2533 2578
= 2582 2561
= 2578 1
+ 598 408
+ 462 2482
= 2586 1
+ 1534 408
+ 2534 2482
= 2589 2545
* 1 403
= 632 2591
spec 59 206 364
spec 2592 94 2593
refl 2588
law 2595
subst 2590 408 2515 2594 2596
+ 1 2482
= 2586 2598
spec 2592 1 2593
refl 2585
law 2601
subst 2599 598 1534 2600 2602
subst 2587 2588 2530 2597 2603
* 403 8
+ 462 632
= 2605 2606
* 443 8
* 443 1
+ 877 2609
= 2608 2610
all 2611
spec 67 206 364
spec 2612 1 2613
spec 2607 94 2614
subst 2584 2585 2530 2604 2615
refl 2581
law 2617
subst 2583 2575 2530 2616 2618
+ 1 2578
= 2579 2620
= 2577 1
+ 52 2488
+ 62 2493
+ 1 2493
= 2624 2625
* 1 17
= 63 2627
spec 59 5 364
spec 2628 1 2629
refl 2623
law 2631
subst 2626 52 57 2630 2632
* 94 8
+ 130 325
= 2634 2635
all 2636
spec 67 5 364
spec 2637 1 2638
spec 65 94 2639
subst 2622 2623 2529 2633 2640
refl 2576
law 2642
subst 2621 2574 2529 2641 2643
subst 2580 2581 2531 2619 2644
* 2525 1
+ 63 632
= 2646 2647
* 117 1
+ 325 52
= 2649 2650
all 2651
spec 73 5 364
spec 2652 206 2653
spec 2648 552 2654
subst 2528 2576 2531 2645 2655
subst 2528 2531 2518 2573 2656
* 2523 95
* 2525 2009
= 2659 2646
refl 2658
law 2661
subst 2660 95 552 2014 2662
* 1 2009
= 2520 2664
+ 1 403
= 1325 2666
spec 15 206 364
spec 2667 5 2668
refl 2519
law 2670
subst 2665 2497 2523 2669 2671
subst 2522 2658 2524 2663 2672
subst 2522 2524 2518 2657 2673
subst 2521 2519 2518 2674 2671
+ 1534 2488
+ 57 2676
+ 2515 2677
+ 2534 2493
+ 2532 2679
+ 2535 2680
= 2681 1
+ 2515 2676
+ 57 2683
+ 2535 2679
+ 2532 2685
= 2686 2543
= 2685 1
+ 2515 2488
+ 1534 2689
+ 2535 2493
+ 2534 2691
= 2692 2545
+ 2535 1
+ 1 2535
= 2694 2695
spec 15 2515 364
spec 2696 2488 2697
refl 2690
law 2699
subst 2693 2689 2516 2698 2700
+ 2535 2545
+ 2534 2694
= 2702 2703
* 206 443
+ 2705 8
+ 2705 1
+ 5 2707
= 2706 2708
all 2709
spec 34 2515 364
spec 2710 1534 2711
spec 2704 2488 2712
subst 2688 2690 2517 2701 2713
refl 2684
law 2715
subst 2687 2683 2517 2714 2716
+ 2535 2543
+ 2532 2694
= 2718 2719
spec 2710 57 2711
spec 2720 2676 2721
subst 2682 2684 2518 2717 2722
* 2497 1
+ 2488 2724
+ 2515 2725
+ 2535 2505
= 2727 2694
= 2505 1
+ 57 1534
+ 2488 2730
+ 2532 2534
+ 2493 2732
= 2733 1
+ 2488 1534
+ 57 2735
+ 2493 2534
+ 2532 2737
= 2738 2543
= 2547 2625
spec 15 2488 364
spec 2740 1534 2741
refl 2736
law 2743
subst 2739 2735 2676 2742 2744
+ 2493 2543
= 2746 2562
spec 2554 57 2555
spec 2747 1534 2748
subst 2734 2736 2677 2745 2749
= 2505 2547
= 2504 1
* 2523 1
* 2525 5
= 2754 1
+ 52 598
+ 62 462
= 2757 1
+ 57 598
+ 2532 462
= 2760 2543
refl 2759
law 2762
subst 2761 598 1534 2600 2763
+ 1 462
= 2757 2765
refl 2756
law 2767
subst 2766 52 57 2630 2768
subst 2758 2759 2730 2764 2769
spec 2648 1 2654
subst 2755 2756 2730 2770 2771
= 2504 57
refl 2724
law 2774
subst 2773 2497 2523 2669 2775
subst 2752 2753 2730 2772 2776
refl 2725
law 2778
subst 2751 2724 2730 2777 2779
subst 2729 2731 2677 2750 2780
refl 2726
law 2782
subst 2728 2725 2677 2781 2783
+ 1 2505
= 2506 2785
+ 408 2725
refl 2787
law 2788
subst 2786 408 2515 2594 2789
subst 2514 2726 2678 2784 2790
subst 2514 2678 2518 2723 2791
subst 2514 2518 2519 2675 2792
subst 2508 95 17 2513 2793
subst 2496 2497 109 2503 2794
mp 2491 2492 2795
intro 2796
mp 2487 364 2797
intro 2798
gen 2799
mp 98 364 2800
intro 2801
dne 2802
mp 2481 364 2803
intro 2804
gen 2805
mp 113 364 2806
intro 2807
dne 2808
intro 2809
intro 2810
gen 2811
gen 2812
gen 2813
gen 2814
mp 140 2477 2815
intro 2816
+ 206 94
+ 2818 1
= 2819 115
imp 2820 76
all 2821
imp 2822 76
+ 403 109
+ 2824 1
= 2825 2818
imp 2826 76
all 2827
imp 2828 76
+ 2818 8
= 2830 115
spec 2827 8 364
+ 2824 18
= 2833 552
+ 2498 1
= 2833 2835
= 2833 1
+ 94 206
+ 5 2838
+ 1 2839
+ 2497 95
+ 2498 2009
= 1 2842
= 2842 1
+ 2523 552
+ 2525 2526
= 2846 1
+ 1 2838
+ 5 2848
spec 2344 1 2345
spec 32 2838 2850
+ 206 552
+ 5 2852
+ 403 2526
+ 17 2854
= 2855 25
= 2854 1
+ 1 2818
+ 5 2824
= 2859 8
spec 2667 94 2668
refl 2858
law 2862
subst 2860 2818 2838 2861 2863
+ 403 8
+ 5 1325
= 2865 2866
+ 443 8
+ 443 1
+ 5 2869
= 2868 2870
all 2871
spec 34 206 364
spec 2872 1 2873
spec 2867 94 2874
subst 2857 2858 2848 2864 2875
refl 2853
law 2877
subst 2856 2852 2848 2876 2878
+ 2525 1
+ 17 1325
= 2880 2881
+ 117 1
= 2883 2341
all 2884
spec 23 5 364
spec 2885 206 2886
spec 2882 552 2887
subst 2847 2853 2849 2879 2888
subst 2847 2849 2840 2851 2889
+ 2523 95
+ 2525 2009
= 2892 2880
refl 2891
law 2894
subst 2893 95 552 2014 2895
+ 1 2009
= 2842 2897
refl 2841
law 2899
subst 2898 2497 2523 2669 2900
subst 2844 2891 2845 2896 2901
subst 2844 2845 2840 2890 2902
subst 2843 2841 2840 2903 2900
+ 2838 13
+ 109 403
+ 5 17
+ 2906 2907
= 2908 1
+ 1 2523
+ 94 2910
+ 5 2525
+ 109 2912
= 2913 1
+ 94 2523
+ 1 2915
+ 109 2525
+ 5 2917
= 2918 8
+ 109 25
+ 17 110
= 2920 2921
spec 2024 5 2025
spec 2922 206 2923
refl 2916
law 2925
subst 2919 2915 2839 2924 2926
+ 109 8
+ 5 110
= 2928 2929
spec 2024 1 2025
spec 2930 2523 2931
subst 2914 2916 2840 2927 2932
+ 206 13
+ 94 2934
+ 403 2907
+ 109 2936
= 2937 110
= 2936 1
+ 1 2497
+ 5 2498
= 2941 8
refl 2940
law 2943
subst 2942 2497 2523 2669 2944
spec 2867 5 2874
subst 2939 2940 2910 2945 2946
refl 2935
law 2948
subst 2938 2934 2910 2947 2949
+ 2906 1
+ 109 1325
= 2951 2952
+ 2497 1
= 2954 2021
all 2955
spec 23 94 364
spec 2956 206 2957
spec 2953 13 2958
subst 2909 2935 2911 2950 2959
subst 2909 2911 2840 2933 2960
+ 2838 8
+ 2906 18
= 2963 2951
refl 2962
law 2965
subst 2964 8 13 2303 2966
+ 1 18
= 2833 2968
refl 2830
law 2970
subst 2969 2818 2838 2861 2971
subst 2837 2962 2905 2967 2972
subst 2837 2905 2840 2961 2973
subst 2837 2840 2841 2904 2974
subst 2836 95 17 2513 2975
subst 2834 2497 109 2503 2976
mp 2831 2832 2977
intro 2978
mp 2829 364 2979
intro 2980
gen 2981
mp 98 364 2982
intro 2983
dne 2984
mp 2823 364 2985
intro 2986
gen 2987
mp 113 364 2988
intro 2989
dne 2990
intro 2991
intro 2992
gen 2993
gen 2994
gen 2995
gen 2996
mp 127 2817 2997
intro 2998
= 110 17
imp 3000 76
all 3001
imp 3002 76
= 2928 17
spec 1322 8 364
+ 206 18
= 3006 1
= 3006 13
+ 206 17
= 1 3009
refl 2009
law 3011
subst 3010 2009 94 364 3012
refl 94
law 3014
subst 645 94 2009 3013 3015
+ 1 2526
+ 2009 1
+ 3009 5
= 1 3019
= 3019 1
+ 2526 1
+ 17 206
+ 3023 5
= 3024 1
+ 5 1458
spec 32 109 2850
+ 17 2497
= 3028 25
= 1320 1461
spec 15 109 364
spec 3030 1 3031
refl 2929
law 3033
subst 3029 110 1458 3032 3034
+ 3023 1
+ 17 1320
= 3036 3037
spec 2885 109 2886
spec 3038 1 3039
subst 3025 2929 3026 3035 3040
subst 3025 3026 3017 3027 3041
= 3019 13
spec 3030 5 3031
refl 3018
law 3045
subst 3043 2009 2526 3044 3046
subst 3021 3022 3017 3042 3047
subst 3020 3018 3017 3048 3046
+ 109 13
+ 206 2907
= 3051 1
+ 5 3009
= 3053 8
refl 2897
law 3055
subst 3054 2009 2526 3044 3056
all 2867
spec 34 109 364
spec 3058 1 3059
spec 2023 5 3060
subst 3052 2897 3017 3057 3061
= 3006 1320
refl 2928
law 3064
subst 3063 8 13 2303 3065
subst 3007 3050 3017 3062 3066
subst 3007 3017 3018 3049 3067
subst 3008 2009 94 3016 3068
subst 3007 95 17 2513 3069
mp 3004 3005 3070
intro 3071
mp 1324 364 3072
intro 3073
gen 3074
mp 98 364 3075
intro 3076
dne 3077
mp 3003 364 3078
intro 3079
gen 3080
mp 98 364 3081
intro 3082
dne 3083
intro 3084
intro 3085
gen 3086
gen 3087
gen 3088
mp 108 2999 3089
intro 3090
= 2039 1
spec 88 0 364
= 2117 1
subst 3094 5 1 364 2289
mp 3092 3093 3095
intro 3096
intro 3097
gen 3098
gen 3099
mp 93 3091 3100
intro 3101
spec 82 1 364
spec 3 1 364
mp 3 3103 3104
intro 3105
gen 3106
mp 85 3102 3107
intro 3108
= 2037 1
spec 77 0 364
mp 3110 3111 2043
intro 3112
gen 3113
mp 80 3109 3114
intro 3115
+ 94 17
* 3117 5
= 3118 1
* 1 18
* 5 3117
= 3121 1
+ 2627 57
+ 2488 2532
= 3124 1
+ 63 57
+ 130 2532
= 3127 287
spec 59 1 364
spec 58 5 3129
refl 3126
law 3131
subst 3128 57 52 3130 3132
+ 1 2532
= 3124 3134
spec 58 17 3129
refl 3123
law 3137
subst 3135 2627 63 3136 3138
subst 3125 3126 70 3133 3139
* 5 95
+ 2488 52
= 3141 3142
spec 67 1 364
spec 66 17 3144
spec 3143 5 3145
subst 3122 3123 70 3140 3146
* 3117 1
* 1 3117
= 3148 3149
spec 59 18 364
spec 3150 1 3151
subst 3119 3120 70 3147 3152
gen 3153
gen 3154
gen 3155
mp 74 3116 3156
intro 3157
* 17 2269
* 17 166
+ 62 3160
= 3159 3161
imp 65 3162
all 3163
* 5 2037
* 5 0
+ 52 3166
= 3165 3167
ind 65
* 17 2039
= 3170 1
= 62 1
+ 52 0
+ 62 0
= 3174 309
* 17 0
= 1 3176
mul0 5
law 3178
refl 3166
law 3180
subst 3177 3166 0 3179 3181
refl 3173
law 3183
subst 3175 0 3166 3182 3184
= 1 3174
add0 52
law 3187
subst 3186 3173 52 3188 3184
subst 3172 3173 3167 3185 3189
= 3170 63
refl 3165
law 3192
subst 3191 2037 1 2043 3193
subst 3171 52 3167 3190 3194
mp 3168 3169 3195
* 94 2283
= 3197 1
* 17 9
s 18
* 94 3200
= 3201 1
+ 61 17
* 94 18
+ 3204 94
= 3205 1
+ 64 17
+ 273 130
+ 3208 94
= 3209 1
+ 63 17
+ 62 3211
+ 130 94
+ 273 3213
= 3214 274
* 94 6
= 1 3216
mulS 17 1
law 3218
refl 3160
law 3220
subst 3217 3160 3211 3219 3221
refl 3212
law 3223
subst 3215 3211 3160 3222 3224
+ 3208 1
+ 273 287
= 3226 3227
+ 1123 1
+ 233 8
= 3229 3230
all 3231
spec 23 62 364
spec 3232 63 3233
spec 3228 17 3234
subst 3210 3212 3161 3225 3235
= 3205 552
refl 3203
law 3238
subst 3237 61 64 364 3239
subst 3206 3207 3161 3236 3240
mulS 17 8
law 3242
subst 3202 3203 3161 3241 3243
= 3197 325
addS 5 1
law 3246
refl 3159
law 3248
subst 3245 2269 9 3247 3249
subst 3198 3199 3161 3244 3250
intro 3251
gen 3252
mp 3164 3196 3253
gen 3254
gen 3255
mp 68 3158 3256
intro 3257
* 5 166
* 166 5
= 3259 3260
imp 58 3261
all 3262
* 1 0
= 3264 48
ind 58
= 3166 1
* 0 5
= 1 3268
spec 49 1 364
refl 48
law 3271
subst 3269 48 0 3270 3272
mul0 1
law 3274
subst 3267 0 48 3273 3275
mp 3265 3266 3276
* 17 6
= 3278 1
+ 52 5
+ 62 17
= 3281 1
+ 57 5
* 6 17
= 1 3284
spec 55 1 364
spec 54 5 3286
refl 3260
law 3288
subst 3285 3260 3283 3287 3289
= 3281 42
refl 3280
law 3292
subst 3291 52 57 364 3293
subst 3282 3283 3260 3290 3294
mulS 5 1
law 3296
subst 3279 3280 3260 3295 3297
intro 3298
gen 3299
mp 3263 3277 3300
gen 3301
mp 60 3258 3302
intro 3303
* 6 166
+ 3259 166
= 3305 3306
imp 54 3307
all 3308
* 166 0
+ 3264 0
= 3310 3311
ind 54
* 6 0
= 3314 1
+ 3166 0
= 1 3316
add0 3264
law 3318
refl 3311
law 3320
subst 3317 3311 3264 3319 3321
= 1 3166
refl 3264
law 3324
subst 3323 3264 0 3275 3325
subst 720 3264 3311 3322 3326
mul0 166
law 3328
subst 3315 0 3311 3327 3329
mp 3312 3313 3330
* 141 6
= 3332 1
+ 51 6
+ 1358 141
= 3335 1
+ 53 6
+ 62 5
+ 3338 141
= 3339 1
+ 53 5
s 3341
+ 3338 17
s 3343
= 3344 1
+ 3280 1
s 3346
+ 3281 5
s 3348
= 3349 1
+ 3280 166
+ 3281 6
= 3352 2271
= 1 3278
refl 3259
law 3355
subst 3354 3259 3280 3297 3356
refl 3351
law 3358
subst 3353 3280 3259 3357 3359
= 1 3352
addS 3280 1
law 3362
subst 3361 3351 3347 3363 3359
subst 3350 3351 3306 3360 3364
= 3344 166
+ 3338 1
+ 309 5
= 3367 3368
+ 273 5
+ 3370 1
+ 274 5
= 3371 3372
all 3373
spec 29 52 364
spec 3374 1 3375
spec 3369 5 3376
refl 3342
law 3378
subst 3366 3341 3346 3377 3379
subst 3345 3347 3306 3365 3380
addS 53 5
law 3382
subst 3340 3342 3306 3381 3383
= 3335 2275
refl 3334
law 3386
subst 3385 51 53 364 3387
subst 3336 3337 3306 3384 3388
mulS 6 1
law 3390
subst 3333 3334 3306 3389 3391
intro 3392
gen 3393
mp 3309 3331 3394
gen 3395
mp 56 3304 3396
intro 3397
* 0 166
= 3399 0
imp 49 3400
all 3401
* 0 0
= 3403 0
ind 49
mul0 0
law 3406
mp 3404 3405 3407
* 0 6
= 3409 1
+ 48 0
+ 3268 0
= 3412 1
add0 48
law 3414
subst 3413 48 0 364 3415
mulS 0 1
law 3417
subst 3410 3411 0 3416 3418
intro 3419
gen 3420
mp 3402 3408 3421
mp 50 3398 3422
intro 3423
= 95 25
imp 3425 804
= 110 8
imp 3427 883
all 3428
spec 40 17 364
spec 3429 5 3430
spec 3426 1 3431
= 117 1
= 2383 1
spec 14 5 2032
subst 3434 13 8 3435 364
subst 3433 42 8 3436 2426
mp 36 3432 3437
intro 3438
gen 3439
gen 3440
gen 3441
mp 47 3424 3442
intro 3443
+ 17 166
= 3445 2269
imp 3446 37
imp 38 3447
all 3448
= 2039 2037
imp 3450 86
ind 38
subst 3094 2037 1 2043 364
subst 250 2039 1 3453 2292
intro 3454
mp 3451 3452 3455
= 2378 9
inj 25 8
law 3458
+ 94 6
= 3460 1
subst 3461 2269 9 3247 364
= 1 3460
addS 17 1
law 3464
refl 3445
law 3466
subst 3463 3445 2378 3465 3467
subst 2381 3445 9 3462 3468
mp 3457 3459 3469
mp 36 364 3470
intro 3471
intro 3472
gen 3473
mp 3449 3456 3474
gen 3475
gen 3476
mp 41 3444 3477
intro 3478
+ 94 18
= 3480 1
+ 3117 5
= 3482 1
+ 2907 1
+ 17 94
+ 3485 1
+ 17 95
= 3486 3487
spec 2885 17 2886
spec 3488 1 3489
= 3482 13
spec 2394 5 2395
refl 19
law 3493
subst 3491 18 2907 3492 3494
subst 3483 3484 31 3490 3495
= 1 3482
+ 3117 1
+ 94 25
= 3498 3499
= 3018 2928
all 3501
spec 23 17 364
spec 3502 5 3503
spec 3500 1 3504
subst 3497 19 20 3505 3494
subst 3481 19 31 3496 3506
gen 3507
gen 3508
gen 3509
mp 35 3479 3510
intro 3511
+ 17 13
+ 117 17
= 1 3514
spec 3502 1 3503
spec 2884 5 3516
refl 26
law 3518
subst 3515 26 3513 3517 3519
= 3480 95
refl 20
law 3522
subst 3521 8 13 2303 3523
subst 3481 3513 26 3520 3524
subst 3483 20 26 3525 3505
gen 3526
gen 3527
gen 3528
mp 30 3512 3529
intro 3530
+ 18 166
+ 17 2269
= 3532 3533
imp 21 3534
all 3535
+ 8 0
+ 5 2037
= 3537 3538
ind 21
+ 18 0
= 3541 1
= 18 25
= 1 2039
refl 2037
law 3545
subst 3544 2037 1 2043 3546
refl 8
law 3548
subst 3543 1 2037 3547 3549
add0 8
law 3551
subst 3542 8 3538 3550 3552
mp 3539 3540 3553
+ 3117 6
= 3555 1
s 19
s 3482
= 3558 1
s 20
s 3480
= 3561 1
+ 17 9
+ 94 3200
= 3564 95
= 1 2283
subst 3566 2269 9 3247 2351
refl 3563
law 3568
subst 3565 9 2269 3567 3569
= 1 3564
addS 17 8
law 3572
subst 3571 3563 3560 3573 3569
subst 3562 3563 3533 3570 3574
= 3558 166
refl 3557
law 3577
subst 3576 19 20 364 3578
subst 3559 3560 3533 3575 3579
addS 18 1
law 3581
subst 3556 3557 3533 3580 3582
intro 3583
gen 3584
mp 3536 3554 3585
gen 3586
gen 3587
mp 24 3531 3588
intro 3589
+ 166 5
= 2269 3591
imp 14 3592
all 3593
= 2037 2
ind 14
+ 0 5
= 1 3597
refl 2
law 3599
subst 3598 2 1 3104 3600
subst 3092 1 2 3601 2043
mp 3595 3596 3602
= 3200 1
s 13
+ 6 17
= 1 3606
spec 11 1 364
spec 10 5 3608
refl 3591
law 3610
subst 3607 3591 3605 3609 3611
= 3200 166
refl 9
law 3614
subst 3613 8 13 364 3615
subst 3604 3605 3591 3612 3616
subst 2284 9 3591 3617 3247
intro 3618
gen 3619
mp 3594 3603 3620
gen 3621
mp 16 3590 3622
intro 3623
+ 6 166
s 2269
= 3625 3626
imp 10 3627
all 3628
+ 166 0
= 3630 2038
ind 10
+ 6 0
= 3633 1
subst 2223 1 2037 3547 2245
add0 166
law 3636
subst 3634 166 2038 3635 3637
mp 3631 3632 3638
+ 141 6
= 3640 1
s 7
s 2285
= 3643 1
s 9
s 3200
= 3646 166
refl 3645
law 3648
subst 3647 9 2269 3567 3649
= 3643 166
refl 3642
law 3652
subst 3651 7 9 364 3653
subst 3644 3645 3626 3650 3654
addS 6 1
law 3656
subst 3641 3642 3626 3655 3657
intro 3658
gen 3659
mp 3629 3639 3660
gen 3661
mp 12 3624 3662
intro 3663
+ 0 166
= 3665 166
imp 3 3666
all 3667
+ 0 0
= 3669 0
ind 3
add0 0
law 3672
mp 3670 3671 3673
+ 0 6
= 3675 1
s 2
s 3597
= 3678 166
refl 3677
law 3680
subst 3679 2 1 364 3681
addS 0 1
law 3683
subst 3676 3677 166 3682 3684
intro 3685
gen 3686
mp 3668 3674 3687
mp 4 3664 3688"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((n0 * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n2 = 0) → ((n3 = n1) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (((n0 * n2) + n4) = n1))))) → ((((n0 = 0) → (n3 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = n1))))) → ((n2 = 0) ∧ (n3 = n1))))))))) :=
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
