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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n0
* 0 5
v n2
= 6 7
imp 8 3
all 9
imp 10 3
s 1
+ 12 5
= 13 0
imp 14 3
all 15
imp 16 3
+ 0 5
= 18 7
imp 19 3
all 20
imp 21 3
imp 22 3
imp 17 23
imp 24 3
imp 11 25
imp 4 26
all 27
all 28
imp 22 4
imp 17 30
all 31
all 32
* 7 5
v n3
= 34 35
imp 36 3
all 37
imp 38 3
s 7
+ 40 5
= 41 35
imp 42 3
all 43
imp 44 3
= 5 1
imp 2 46
= 13 7
imp 48 3
all 49
imp 50 3
s 0
+ 52 5
= 53 35
imp 54 3
all 55
imp 56 3
* 7 0
+ 58 5
= 59 35
imp 60 3
imp 57 61
imp 62 3
imp 63 3
all 64
imp 65 3
imp 51 66
imp 67 3
imp 47 68
imp 69 3
s 12
+ 71 5
= 72 0
imp 73 3
all 74
imp 75 3
imp 70 76
imp 45 77
imp 39 78
all 79
all 80
all 81
= 7 1
imp 83 3
imp 76 45
imp 8 85
imp 84 86
all 87
all 88
all 89
= 0 7
imp 91 3
= 6 35
imp 93 3
all 94
imp 95 3
imp 57 3
imp 96 97
imp 98 3
imp 11 99
imp 92 100
imp 39 101
imp 84 102
all 103
all 104
all 105
= 53 7
imp 107 3
all 108
imp 109 3
= 72 7
imp 111 3
all 112
imp 113 3
imp 110 114
imp 17 115
all 116
all 117
* 35 5
= 119 7
imp 120 3
all 121
imp 122 3
= 34 0
imp 124 3
all 125
imp 126 3
= 119 0
imp 128 3
all 129
imp 130 3
imp 127 131
imp 123 132
all 133
all 134
all 135
* 12 5
= 137 0
imp 138 3
all 139
imp 140 3
all 141
= 6 0
imp 143 3
all 144
imp 145 3
all 146
= 53 0
imp 148 3
all 149
imp 150 3
imp 151 3
all 152
imp 153 3
imp 147 154
imp 155 3
imp 156 3
imp 142 157
imp 158 3
imp 159 3
imp 136 160
imp 161 3
imp 162 3
imp 118 163
imp 164 3
imp 165 3
imp 106 166
imp 167 3
imp 168 3
imp 90 169
imp 170 3
imp 171 3
imp 82 172
imp 173 3
imp 174 3
imp 33 175
imp 176 3
imp 177 3
imp 29 178
imp 179 3"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 89
all 167
imp 168 89
imp 113 169
all 170
all 171
= 7 5
imp 173 89
all 174
imp 175 89
imp 176 89
all 177
= 165 5
imp 179 89
all 180
imp 181 89
imp 109 89
imp 182 183
all 184
all 185
= 1 0
imp 187 89
s 1
= 5 189
imp 190 89
all 191
imp 192 89
imp 188 193
all 194
imp 113 89
= 8 17
imp 197 89
all 198
imp 199 89
imp 196 200
all 201
all 202
imp 183 182
imp 113 204
all 205
all 206
imp 200 109
imp 113 208
all 209
all 210
= 48 5
imp 212 89
all 213
imp 214 89
imp 215 187
all 216
+ 51 1
= 218 5
imp 219 89
all 220
imp 221 89
= 25 69
imp 223 89
all 224
imp 225 89
imp 222 226
all 227
all 228
= 70 5
imp 230 89
all 231
imp 232 89
imp 188 113
imp 233 234
all 235
all 236
= 5 0
imp 238 89
= 59 17
imp 240 89
all 241
imp 242 89
imp 200 89
imp 222 244
imp 245 89
imp 243 246
imp 239 247
all 248
all 249
imp 200 239
imp 222 251
all 252
all 253
= 7 17
imp 255 89
all 256
imp 257 89
imp 196 258
all 259
all 260
imp 222 193
all 262
s 132
+ 264 1
v n5
s 266
= 265 267
imp 268 89
all 269
imp 270 89
* 264 5
+ 272 117
= 273 266
* 264 1
+ 275 17
= 276 266
imp 277 200
imp 274 278
imp 271 279
all 280
all 281
all 282
all 283
all 284
all 285
s 117
+ 287 1
= 288 266
imp 289 89
all 290
imp 291 89
* 132 117
+ 293 17
= 294 266
imp 295 89
imp 292 296
imp 297 89
= 7 266
imp 299 89
all 300
imp 301 89
* 132 5
+ 303 1
= 304 266
imp 305 89
imp 302 306
imp 307 89
= 117 5
= 17 1
imp 310 89
imp 309 311
imp 312 89
imp 308 313
imp 298 314
all 315
all 316
all 317
all 318
all 319
all 320
= 17 0
imp 322 238
= 218 117
imp 324 89
all 325
imp 326 89
= 7 132
imp 328 89
all 329
imp 330 89
* 117 17
+ 332 1
= 333 132
imp 334 89
imp 331 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 327 340
imp 341 89
imp 323 342
imp 343 89
imp 322 187
+ 153 1
= 346 132
imp 347 89
imp 331 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 327 353
imp 354 89
imp 345 355
imp 356 89
imp 357 109
imp 344 358
all 359
all 360
all 361
all 362
= 7 117
imp 364 89
all 365
imp 366 89
+ 69 1
= 368 117
imp 369 89
imp 367 370
imp 371 89
imp 372 344
all 373
all 374
all 375
all 376
* 117 1
= 378 17
imp 379 89
all 380
imp 381 89
= 346 17
imp 383 89
imp 331 384
imp 385 89
imp 386 89
all 387
imp 388 89
imp 327 389
imp 390 89
imp 345 391
imp 392 89
imp 393 230
imp 382 394
all 395
all 396
all 397
= 70 117
imp 399 89
all 400
imp 401 89
= 165 117
imp 403 89
all 404
imp 405 89
imp 238 187
= 218 17
imp 408 89
all 409
imp 410 89
imp 372 89
all 412
imp 413 89
imp 411 414
imp 415 89
imp 407 416
imp 417 89
s 51
+ 419 1
= 420 5
imp 421 89
all 422
imp 423 89
imp 418 424
imp 406 425
imp 402 426
all 427
all 428
all 429
= 265 117
imp 431 89
all 432
imp 433 89
s 151
+ 435 1
= 436 153
imp 437 89
all 438
imp 439 89
imp 113 440
imp 411 441
imp 434 442
all 443
all 444
all 445
all 446
imp 322 89
imp 424 406
imp 240 449
imp 448 450
all 451
all 452
all 453
= 378 5
imp 455 89
all 456
imp 457 89
imp 233 458
imp 382 459
all 460
all 461
all 462
= 5 17
imp 464 89
= 59 117
imp 466 89
all 467
imp 468 89
imp 367 89
imp 469 470
imp 471 89
imp 243 472
imp 465 473
imp 402 474
imp 448 475
all 476
all 477
all 478
= 420 17
imp 480 89
all 481
imp 482 89
imp 258 483
imp 222 484
all 485
all 486
imp 178 89
imp 93 488
imp 489 89
imp 490 89
imp 98 491
imp 492 89
imp 493 89
imp 463 494
imp 495 89
imp 496 89
imp 487 497
imp 498 89
imp 499 89
imp 479 500
imp 501 89
imp 502 89
imp 454 503
imp 504 89
imp 505 89
imp 430 506
imp 507 89
imp 508 89
imp 254 509
imp 510 89
hyp
mp 250 512 512
mp 254 512 512
mp 430 512 512
mp 454 512 512
mp 479 512 512
mp 487 512 512
mp 463 512 512
mp 98 512 512
mp 93 512 512
mp 178 521 512
intro 522
mp 490 520 523
intro 524
mp 493 519 525
intro 526
mp 496 518 527
intro 528
mp 499 517 529
intro 530
mp 502 516 531
intro 532
mp 505 515 533
intro 534
mp 508 514 535
intro 536
mp 511 513 537
intro 538
intro 539
spec 177 1 512
mp 176 541 512
intro 542
gen 543
mp 178 540 544
intro 545
spec 92 1 512
gen 547
mp 93 546 548
intro 549
spec 97 1 512
gen 551
mp 98 550 552
intro 553
= 420 6
imp 555 89
all 556
imp 557 89
= 420 164
imp 559 89
all 560
imp 561 89
imp 182 424
imp 562 563
imp 113 424
imp 483 565
all 566
spec 130 419 512
spec 567 189 568
spec 564 5 569
imp 222 558
spec 171 51 512
spec 571 1 572
mp 222 573 512
mp 558 570 574
mp 258 575 512
intro 576
intro 577
gen 578
gen 579
mp 487 554 580
intro 581
imp 458 233
imp 402 583
spec 462 1 512
spec 461 5 585
spec 584 17 586
mp 243 587 512
mp 402 588 512
mp 469 512 589
= 7 164
imp 591 89
all 592
imp 593 89
= 165 287
imp 595 89
all 596
imp 597 89
= 288 5
imp 599 89
all 600
imp 601 89
imp 602 182
imp 598 603
= 288 17
imp 605 89
all 606
imp 607 89
imp 113 602
imp 608 609
all 610
spec 130 189 512
spec 611 6 612
spec 604 17 613
spec 171 1 512
spec 170 5 615
spec 236 1 512
spec 235 5 617
mp 243 618 512
= 48 117
imp 620 89
all 621
imp 622 89
spec 216 17 512
= 59 132
imp 625 89
all 626
imp 627 89
subst 628 5 0 512 512
mp 623 624 629
mp 322 512 630
intro 631
mp 239 619 632
mp 200 616 633
mp 594 614 634
= 25 117
imp 636 89
all 637
imp 638 89
imp 311 602
imp 126 640
spec 206 5 512
spec 641 17 642
imp 188 126
imp 458 644
spec 236 5 512
spec 645 17 646
mp 402 647 512
mp 448 648 512
mp 639 643 649
mp 465 650 512
mp 406 635 651
mp 367 590 652
intro 653
intro 654
intro 655
intro 656
intro 657
gen 658
gen 659
gen 660
mp 479 582 661
intro 662
* 132 1
= 664 17
imp 665 89
all 666
imp 667 89
* 266 1
= 669 117
imp 670 89
all 671
imp 672 89
* 132 59
= 674 17
spec 671 59 512
* 266 69
= 677 1
* 303 1
* 266 17
* 680 5
= 681 1
= 681 64
refl 679
law 684
subst 683 303 117 512 685
subst 682 378 17 512 686
= 1 681
* 680 1
* 266 70
= 689 690
v n6
* 692 5
* 693 1
* 692 59
= 694 695
all 696
spec 86 132 512
spec 697 5 698
spec 691 1 699
subst 688 679 674 700 685
subst 678 679 17 687 701
mp 675 676 702
intro 703
mp 673 512 704
intro 705
gen 706
mp 381 512 707
intro 708
dne 709
mp 668 512 710
intro 711
gen 712
mp 381 512 713
intro 714
dne 715
intro 716
intro 717
gen 718
gen 719
gen 720
mp 463 663 721
intro 722
* 51 17
s 724
+ 725 1
= 726 117
imp 727 89
all 728
imp 729 89
= 165 725
imp 731 89
all 732
imp 733 89
* 51 117
s 735
= 288 736
imp 737 89
all 738
imp 739 89
+ 736 1
= 741 5
imp 742 89
all 743
imp 744 89
imp 745 602
imp 740 746
= 265 17
imp 748 89
all 749
imp 750 89
= 265 5
imp 752 89
all 753
imp 754 89
imp 113 755
imp 751 756
all 757
* 51 5
s 759
spec 130 6 512
spec 758 760 761
spec 747 17 762
= 6 760
= 164 1
imp 765 602
spec 115 6 512
spec 766 760 767
+ 51 5
= 1 725
= 725 1
+ 5 51
= 25 42
spec 15 5 512
spec 773 51 774
+ 17 51
= 1 776
= 776 1
+ 5 0
s 779
+ 17 0
s 781
= 782 189
add0 5
law 784
refl 780
law 786
subst 783 779 5 785 787
addS 5 0
law 789
subst 778 780 6 788 790
refl 772
law 792
subst 777 772 6 791 793
= 725 189
spec 56 5 512
refl 760
law 797
subst 795 759 5 796 798
subst 771 6 772 794 799
subst 771 772 769 775 800
subst 770 760 769 801 798
subst 765 772 769 775 794
subst 765 769 760 802 803
mp 764 768 804
mp 734 763 805
* 5 17
+ 807 1
= 808 117
imp 809 89
all 810
imp 811 89
= 726 807
imp 813 89
all 814
imp 815 89
* 17 117
= 741 817
imp 818 89
all 819
imp 820 89
+ 817 1
= 822 5
imp 823 89
all 824
imp 825 89
imp 826 745
imp 821 827
* 51 132
s 829
+ 830 1
= 831 17
imp 832 89
all 833
imp 834 89
= 831 5
imp 836 89
all 837
imp 838 89
imp 113 839
imp 835 840
all 841
spec 130 760 512
spec 842 64 843
spec 828 17 844
= 25 17
imp 846 89
all 847
imp 848 89
= 741 69
imp 850 89
all 851
imp 852 89
imp 126 853
imp 327 854
imp 483 855
= 420 117
imp 857 89
all 858
imp 859 89
= 726 153
imp 861 89
all 862
imp 863 89
imp 113 864
imp 411 865
imp 860 866
all 867
all 868
spec 446 51 512
spec 869 1 870
spec 868 5 871
spec 856 5 872
mp 424 873 512
= 0 5
imp 875 89
= 2 17
imp 877 89
all 878
imp 879 89
= 0 1
imp 881 89
imp 882 222
imp 107 883
spec 206 0 512
spec 884 5 885
spec 107 5 512
mp 880 886 887
= 117 1
= 69 1
spec 49 1 512
* 0 5
= 64 892
= 1 17
refl 5
law 895
subst 894 5 0 512 896
refl 48
law 898
subst 893 0 5 897 899
subst 890 48 0 891 900
= 1 69
refl 59
law 903
subst 902 59 17 512 904
subst 889 59 0 901 905
mp 322 512 906
intro 907
refl 0
law 909
subst 187 0 5 512 910
mp 238 908 911
intro 912
mp 876 888 913
mp 411 874 914
spec 102 5 512
mp 849 915 916
mp 816 845 917
= 64 17
= 807 1
imp 920 826
spec 115 64 512
spec 921 17 922
* 1 17
= 70 924
spec 66 5 512
spec 925 1 926
subst 902 59 64 927 904
subst 920 59 17 512 928
mp 919 923 929
mp 812 918 930
mp 730 806 931
intro 932
intro 933
intro 934
gen 935
gen 936
gen 937
mp 454 723 938
intro 939
* 264 17
+ 941 1
= 942 153
imp 943 89
all 944
imp 945 89
= 436 941
imp 947 89
all 948
imp 949 89
* 266 117
s 951
+ 952 1
* 267 117
= 953 954
imp 955 89
all 956
imp 957 89
+ 954 1
= 959 5
imp 960 89
all 961
imp 962 89
= 953 5
imp 964 89
all 965
imp 966 89
imp 963 967
imp 958 968
* 692 132
s 970
+ 971 1
= 972 17
imp 973 89
all 974
imp 975 89
= 972 5
imp 977 89
all 978
imp 979 89
imp 113 980
imp 976 981
all 982
* 287 5
s 153
spec 130 985 512
spec 983 984 986
spec 969 70 987
+ 151 51
+ 989 1
= 990 941
imp 991 89
all 992
imp 993 89
= 436 989
imp 995 89
all 996
imp 997 89
+ 951 51
= 953 999
imp 1000 89
all 1001
imp 1002 89
+ 999 1
= 1004 5
imp 1005 89
all 1006
imp 1007 89
imp 1008 967
imp 1003 1009
+ 153 51
spec 983 1011 986
spec 1010 984 1012
= 985 1011
= 435 1
imp 1015 967
spec 115 985 512
spec 1016 1011 1017
* 5 117
+ 51 1019
= 1 989
= 989 1
+ 1019 51
* 17 132
+ 1024 1
+ 1 1024
= 1025 1026
spec 15 1019 512
spec 1027 51 1028
+ 1 51
= 989 1030
* 1 132
= 664 1032
spec 66 117 512
spec 1033 5 1034
refl 1011
law 1036
subst 1031 153 1019 1035 1037
subst 1022 1023 1020 1029 1038
subst 1021 1011 1020 1039 1037
s 1019
+ 1024 51
= 1 1042
= 1042 1
+ 1019 0
s 1045
+ 1024 0
s 1047
= 1048 189
add0 1019
law 1050
refl 1046
law 1052
subst 1049 1045 1019 1051 1053
addS 1019 0
law 1055
subst 1044 1046 1041 1054 1056
refl 1023
law 1058
subst 1043 1023 1041 1057 1059
= 435 189
refl 985
law 1062
subst 1061 153 1019 1035 1063
subst 1015 1041 1023 1060 1064
subst 1015 1023 1020 1029 1065
subst 1015 1020 1011 1040 1066
mp 1014 1018 1067
mp 998 1013 1068
+ 151 17
+ 1070 1
= 1071 941
imp 1072 89
all 1073
imp 1074 89
= 990 1070
imp 1076 89
all 1077
imp 1078 89
+ 951 117
= 1004 1080
imp 1081 89
all 1082
imp 1083 89
+ 1080 1
= 1085 5
imp 1086 89
all 1087
imp 1088 89
imp 1089 1008
imp 1084 1090
+ 970 51
+ 1092 1
= 1093 17
imp 1094 89
all 1095
imp 1096 89
= 1093 5
imp 1098 89
all 1099
imp 1100 89
imp 113 1101
imp 1097 1102
all 1103
+ 153 5
spec 130 1011 512
spec 1104 1105 1106
spec 1091 984 1107
= 152 151
imp 1109 89
all 1110
imp 1111 89
+ 951 1
= 1113 951
imp 1114 89
all 1115
imp 1116 89
+ 951 5
= 1004 1118
imp 1119 89
all 1120
imp 1121 89
imp 222 1122
imp 1117 1123
+ 970 1
= 1125 970
imp 1126 89
all 1127
imp 1128 89
+ 970 17
+ 1130 1
+ 970 5
= 1131 1132
imp 1133 89
all 1134
imp 1135 89
imp 113 1136
imp 1129 1137
all 1138
v n7
* 1140 266
+ 1141 1
= 1142 117
imp 1143 89
all 1144
imp 1145 89
+ 1141 17
+ 1147 1
= 1148 140
imp 1149 89
all 1150
imp 1151 89
imp 113 1152
imp 1146 1153
all 1154
all 1155
spec 149 153 512
spec 1156 153 1157
spec 1139 51 1158
spec 1124 5 1159
spec 102 153 512
mp 1112 1160 1161
mp 411 1162 512
mp 1079 1108 1163
= 1105 984
= 1070 1
imp 1166 1089
spec 115 1105 512
spec 1167 984 1168
+ 5 1019
= 1 941
= 941 1
+ 51 117
* 1173 5
+ 51 132
* 1175 17
= 1176 1
+ 759 153
+ 724 151
= 1179 1
+ 5 153
+ 17 151
= 1182 25
refl 1181
law 1184
subst 1183 153 1019 1035 1185
+ 1 151
= 1179 1187
refl 1178
law 1189
subst 1188 759 5 796 1190
subst 1180 1181 1170 1186 1191
* 1175 1
+ 55 664
= 1193 1194
* 769 1
+ 55 59
= 1196 1197
all 1198
spec 80 51 512
spec 1199 117 1200
spec 1195 5 1201
subst 1177 1178 1170 1192 1202
= 941 924
= 264 1
+ 117 51
+ 1 132
= 133 1207
spec 15 117 512
spec 1208 51 1209
+ 132 51
= 1 1211
= 1211 1
+ 117 0
s 1214
+ 132 0
s 1216
= 1217 189
add0 117
law 1219
refl 1215
law 1221
subst 1218 1214 117 1220 1222
addS 117 0
law 1224
subst 1213 1215 287 1223 1225
refl 1206
law 1227
subst 1212 1206 287 1226 1228
subst 1205 1206 1173 1210 1229
refl 984
law 1231
subst 1204 287 1173 1230 1232
subst 1172 1174 1170 1203 1233
subst 1171 984 1170 1234 1232
+ 1019 5
spec 1027 5 1028
= 1070 42
refl 1105
law 1239
subst 1238 153 1019 1035 1240
subst 1166 1236 1170 1237 1241
subst 1166 1170 984 1235 1242
mp 1165 1169 1243
mp 1075 1164 1244
mp 994 1069 1245
mp 950 988 1246
+ 267 1
= 1248 132
imp 1249 89
all 1250
imp 1251 89
= 959 303
imp 1253 89
all 1254
imp 1255 89
imp 126 1256
imp 1252 1257
s 692
+ 1259 1
= 1260 266
imp 1261 89
all 1262
imp 1263 89
* 1259 17
+ 1265 1
* 266 5
= 1266 1267
imp 1268 89
all 1269
imp 1270 89
imp 113 1271
imp 1264 1272
all 1273
s 1140
+ 1275 1
= 1276 117
imp 1277 89
all 1278
imp 1279 89
* 1275 17
+ 1281 1
= 1282 153
imp 1283 89
all 1284
imp 1285 89
imp 113 1286
imp 1280 1287
all 1288
all 1289
spec 162 287 512
spec 1290 17 1291
spec 1274 5 1292
spec 1258 1 1293
mp 434 1294 512
mp 113 1295 512
mp 946 1247 1296
intro 1297
intro 1298
intro 1299
gen 1300
gen 1301
gen 1302
gen 1303
mp 447 940 1304
intro 1305
= 8 51
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
spec 260 1 512
spec 259 51 1312
= 165 17
imp 1314 89
all 1315
imp 1316 89
spec 177 5 512
= 288 132
imp 1319 89
all 1320
imp 1321 89
= 133 5
imp 1323 89
all 1324
imp 1325 89
imp 1326 602
imp 1322 1327
spec 758 17 761
spec 1328 5 1329
mp 406 1330 512
= 368 17
imp 1332 89
all 1333
imp 1334 89
= 118 69
imp 1336 89
all 1337
imp 1338 89
= 133 332
imp 1340 89
all 1341
imp 1342 89
= 333 5
imp 1344 89
all 1345
imp 1346 89
imp 1347 1326
imp 1343 1348
+ 266 1
= 1350 17
imp 1351 89
all 1352
imp 1353 89
= 1350 5
imp 1355 89
all 1356
imp 1357 89
imp 113 1358
imp 1354 1359
all 1360
spec 130 17 512
spec 1361 59 1362
spec 1349 5 1363
= 17 59
imp 889 1326
spec 115 17 512
spec 1366 59 1367
= 378 132
imp 1369 89
all 1370
imp 1371 89
imp 357 399
imp 1372 1373
= 117 0
imp 1375 187
= 218 132
imp 1377 89
all 1378
imp 1379 89
= 304 17
imp 1381 89
imp 302 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1380 1387
imp 1388 89
imp 1376 1389
imp 1390 89
imp 1391 455
imp 668 1392
all 1393
spec 397 5 512
spec 1394 17 1395
spec 1374 1 1396
mp 402 1397 512
mp 418 1398 512
subst 902 59 17 1399 904
mp 1365 1368 1400
mp 1339 1364 1401
* 17 51
+ 1403 1
= 1404 17
imp 1405 89
all 1406
imp 1407 89
= 368 1403
imp 1409 89
all 1410
imp 1411 89
* 117 51
= 333 1413
imp 1414 89
all 1415
imp 1416 89
+ 1413 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 1347
imp 1417 1423
+ 293 1
= 1425 17
imp 1426 89
all 1427
imp 1428 89
= 1425 5
imp 1430 89
all 1431
imp 1432 89
imp 113 1433
imp 1429 1434
all 1435
* 5 51
spec 130 59 512
spec 1436 1437 1438
spec 1424 5 1439
= 118 117
imp 1441 89
all 1442
imp 1443 89
= 333 153
imp 1445 89
all 1446
imp 1447 89
imp 113 1448
imp 1444 1449
= 133 132
imp 1451 89
all 1452
imp 1453 89
= 152 303
imp 1455 89
all 1456
imp 1457 89
imp 113 1458
imp 1454 1459
all 1460
= 1350 117
imp 1462 89
all 1463
imp 1464 89
+ 680 1
= 1466 153
imp 1467 89
all 1468
imp 1469 89
imp 113 1470
imp 1465 1471
all 1472
all 1473
spec 162 5 512
spec 1474 5 1475
spec 1461 1 1476
spec 1450 51 1477
mp 849 1478 916
mp 1310 1479 512
mp 1412 1440 1480
= 1437 5
= 1403 1
imp 1483 1422
spec 115 1437 512
spec 1484 5 1485
spec 53 5 512
mp 1482 1486 1487
mp 1408 1481 1488
mp 1335 1402 1489
mp 122 1331 1490
mp 1317 1318 1491
intro 1492
mp 1311 1313 1493
intro 1494
intro 1495
intro 1496
gen 1497
gen 1498
gen 1499
mp 430 1306 1500
intro 1501
= 153 17
imp 1375 89
= 151 1
= 151 664
= 304 117
imp 1507 89
imp 302 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1380 1513
imp 1514 89
imp 1376 1515
imp 1516 89
imp 1375 238
= 152 117
imp 1519 89
imp 302 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1380 1525
imp 1526 89
imp 1518 1527
imp 1528 89
= 132 0
imp 1530 322
= 218 266
imp 1532 89
all 1533
imp 1534 89
= 7 692
imp 1536 89
all 1537
imp 1538 89
= 1113 132
imp 1540 89
imp 1539 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1535 1546
imp 1547 89
imp 1531 1548
imp 1549 89
imp 1530 187
+ 1267 1
= 1552 132
imp 1553 89
imp 1539 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1535 1559
imp 1560 89
imp 1551 1561
imp 1562 89
imp 1563 310
imp 1550 1564
= 266 0
imp 1566 238
= 218 692
imp 1568 89
all 1569
imp 1570 89
= 7 1140
imp 1572 89
all 1573
imp 1574 89
* 692 17
+ 1576 1
= 1577 266
imp 1578 89
imp 1575 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1571 1584
imp 1585 89
imp 1567 1586
imp 1587 89
imp 1566 187
+ 693 1
= 1590 266
imp 1591 89
imp 1575 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1571 1597
imp 1598 89
imp 1589 1599
imp 1600 89
imp 1601 109
imp 1588 1602
all 1603
= 333 692
imp 1605 89
imp 331 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 327 1611
imp 1612 89
imp 323 1613
imp 1614 89
= 346 692
imp 1616 89
imp 331 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 327 1622
imp 1623 89
imp 345 1624
imp 1625 89
imp 1626 109
imp 1615 1627
all 1628
all 1629
spec 362 17 512
spec 1630 117 1631
spec 1604 5 1632
spec 1565 1 1633
mp 1529 1634 512
+ 378 0
= 1636 17
imp 1637 89
imp 1380 1638
imp 1639 89
imp 1530 238
= 1466 132
imp 1642 89
imp 1539 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1535 1648
imp 1649 89
imp 1641 1650
imp 1651 89
imp 1510 1652
imp 1556 1588
all 1654
= 368 266
imp 1656 89
imp 367 1657
imp 1658 89
imp 1659 1615
all 1660
all 1661
spec 376 17 512
spec 1662 117 1663
spec 1655 1 1664
spec 1653 0 1665
= 0 117
imp 1667 89
= 2 132
imp 1669 89
all 1670
imp 1671 89
spec 884 117 885
spec 107 117 512
mp 1672 1673 1674
subst 187 0 117 512 910
mp 1375 512 1676
intro 1677
mp 1668 1675 1678
mp 1380 512 1679
+ 303 0
= 1681 1
* 1 117
= 1 303
spec 1033 1 1034
refl 378
law 1686
subst 1684 378 1683 1685 1687
+ 1683 0
add0 1683
law 1690
+ 1 0
= 1681 1692
refl 1636
law 1694
subst 1693 378 1683 1685 1695
subst 1682 1689 1683 1691 1696
subst 1682 1683 378 1688 1697
subst 1682 378 17 512 1698
mp 1637 1680 1699
intro 1700
mp 1640 1666 1701
mp 1517 1635 1702
refl 153
law 1704
subst 1506 5 1 1703 1705
subst 1505 378 17 512 1706
mp 1503 512 1707
intro 1708
* 0 17
= 1710 1
= 892 1
= 892 64
= 1 132
refl 117
law 1715
subst 1714 117 0 512 1716
subst 1713 0 117 1717 899
subst 1712 378 17 512 1718
= 1 892
subst 1720 48 0 891 899
spec 49 5 512
subst 1711 0 48 1721 1722
subst 1711 48 17 1719 1723
= 151 924
subst 1725 117 0 512 1705
subst 1505 892 17 1724 1726
mp 1503 512 1727
intro 1728
mp 1504 1709 1729
intro 1730
dne 1731
mp 1503 512 1732
intro 1733
gen 1734
mp 381 512 1735
intro 1736
dne 1737
intro 1738
intro 1739
gen 1740
gen 1741
gen 1742
mp 398 1502 1743
intro 1744
= 0 17
imp 222 882
spec 185 0 512
spec 1747 17 1748
= 218 6
imp 1750 89
all 1751
imp 1752 89
= 218 164
imp 1754 89
all 1755
imp 1756 89
imp 182 222
imp 1757 1758
imp 113 222
imp 411 1760
all 1761
spec 130 51 512
spec 1762 189 1763
spec 1759 17 1764
imp 107 1753
spec 171 0 512
spec 1766 1 1767
spec 107 1 512
mp 107 1768 1769
mp 1753 1765 1770
mp 367 512 512
intro 1772
intro 1773
mp 371 512 1774
intro 1775
dne 1776
mp 367 1771 1777
mp 327 1749 1778
= 1 117
refl 17
law 1781
subst 1780 17 0 512 1782
mp 1746 1779 1783
intro 1784
dne 1785
intro 1786
mp 323 512 1787
spec 338 1 512
mp 372 1789 512
intro 1790
intro 1791
mp 341 1788 1792
intro 1793
intro 1794
gen 1795
gen 1796
gen 1797
gen 1798
mp 377 1745 1799
intro 1800
mp 341 512 512
intro 1802
intro 1803
mp 343 512 1804
intro 1805
dne 1806
imp 1746 89
= 2 117
imp 1809 89
all 1810
imp 1811 89
spec 884 17 885
spec 107 17 512
mp 1812 1813 1814
subst 187 0 17 512 910
mp 322 512 1816
intro 1817
mp 1808 1815 1818
mp 327 1807 1819
= 152 266
imp 1821 89
imp 302 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1380 1827
imp 1828 89
imp 1518 1829
mp 1828 512 512
intro 1831
intro 1832
mp 1830 512 1833
intro 1834
dne 1835
mp 1380 1836 1679
= 117 17
imp 1838 183
= 165 266
imp 1840 89
all 1841
imp 1842 89
+ 293 5
= 1844 266
imp 1845 89
imp 1843 1846
imp 1847 89
= 288 692
imp 1849 89
all 1850
imp 1851 89
* 266 132
+ 1853 17
= 1854 692
imp 1855 89
imp 1852 1856
imp 1857 89
= 1113 692
imp 1859 89
imp 1539 1860
imp 1861 89
= 132 117
imp 1863 311
imp 1864 89
imp 1862 1865
imp 1858 1866
= 265 1140
imp 1868 89
all 1869
imp 1870 89
* 692 266
+ 1872 117
= 1873 1140
imp 1874 89
imp 1871 1875
imp 1876 89
= 1590 1140
imp 1878 89
imp 1575 1879
imp 1880 89
= 266 5
imp 889 89
imp 1882 1883
imp 1884 89
imp 1881 1885
imp 1877 1886
all 1887
v n8
= 288 1889
imp 1890 89
all 1891
imp 1892 89
* 1140 692
+ 1894 17
= 1895 1889
imp 1896 89
imp 1893 1897
imp 1898 89
= 7 1889
imp 1900 89
all 1901
imp 1902 89
* 1140 5
+ 1904 1
= 1905 1889
imp 1906 89
imp 1903 1907
imp 1908 89
= 692 5
imp 1910 311
imp 1911 89
imp 1909 1912
imp 1899 1913
all 1914
all 1915
v n9
= 288 1917
imp 1918 89
all 1919
imp 1920 89
* 1889 117
+ 1922 17
= 1923 1917
imp 1924 89
imp 1921 1925
imp 1926 89
= 7 1917
imp 1928 89
all 1929
imp 1930 89
* 1889 5
+ 1932 1
= 1933 1917
imp 1934 89
imp 1931 1935
imp 1936 89
imp 1937 313
imp 1927 1938
all 1939
all 1940
all 1941
v n10
= 294 1943
imp 1944 89
imp 292 1945
imp 1946 89
= 304 1943
imp 1948 89
imp 302 1949
imp 1950 89
imp 1951 313
imp 1947 1952
all 1953
all 1954
all 1955
all 1956
spec 320 266 512
spec 1957 132 1958
spec 1942 117 1959
spec 1916 5 1960
spec 1888 17 1961
spec 1867 1 1962
mp 1848 1963 512
mp 1824 1964 512
mp 1838 512 512
intro 1966
intro 1967
mp 1839 1965 1968
intro 1969
dne 1970
intro 1971
mp 1821 512 512
intro 1973
intro 1974
mp 1823 512 1975
intro 1976
dne 1977
mp 1821 1972 1978
intro 1979
mp 302 512 512
intro 1981
intro 1982
mp 1823 512 1983
intro 1984
dne 1985
mp 302 1980 1986
intro 1987
mp 1824 1988 512
mp 1838 512 1989
intro 1990
gen 1991
mp 1826 1837 1992
intro 1993
dne 1994
intro 1995
mp 334 512 512
intro 1997
intro 1998
mp 336 512 1999
intro 2000
dne 2001
mp 334 1996 2002
intro 2003
mp 331 512 512
intro 2005
intro 2006
mp 336 512 2007
intro 2008
dne 2009
mp 331 2004 2010
intro 2011
mp 337 2012 512
mp 37 512 2013
intro 2014
gen 2015
mp 339 1820 2016
intro 2017
dne 2018
mp 109 512 2019
intro 2020
= 1 5
mp 345 512 512
intro 2023
intro 2024
mp 356 512 2025
intro 2026
dne 2027
mp 322 2028 512
refl 1
law 2030
subst 2022 1 0 2029 2031
mp 323 512 512
intro 2033
intro 2034
mp 343 512 2035
intro 2036
dne 2037
mp 322 2038 512
subst 310 0 1 2032 2039
mp 109 512 2040
intro 2041
mp 448 2021 2042
intro 2043
dne 2044
intro 2045
intro 2046
gen 2047
gen 2048
gen 2049
gen 2050
mp 363 1801 2051
intro 2052
= 266 189
imp 2054 89
all 2055
spec 262 132 512
= 218 287
imp 2058 89
all 2059
imp 2060 89
= 218 264
imp 2062 89
all 2063
imp 2064 89
imp 755 222
imp 2065 2066
spec 1762 164 1763
spec 2067 132 2068
spec 1766 17 1767
mp 1812 2070 1814
mp 2061 2069 2071
mp 292 512 512
intro 2073
intro 2074
mp 297 512 2075
intro 2076
dne 2077
mp 292 2072 2078
mp 1535 2057 2079
= 132 17
imp 309 89
imp 2081 2082
imp 2083 89
= 265 6
imp 2085 89
all 2086
imp 2087 89
* 189 132
+ 2089 117
= 2090 692
imp 2091 89
imp 2088 2092
imp 2093 89
* 189 17
+ 2095 5
= 2096 692
imp 2097 89
imp 169 2098
imp 2099 89
= 118 266
imp 2101 89
all 2102
imp 2103 89
+ 692 1
= 2105 5
imp 2106 89
all 2107
imp 2108 89
= 8 692
imp 2110 89
all 2111
imp 2112 89
= 266 1
imp 2113 2114
imp 2109 2115
spec 210 132 512
spec 2116 17 2117
= 288 164
imp 2119 89
all 2120
imp 2121 89
* 6 117
+ 2123 17
= 2124 1140
+ 58 132
= 2126 1140
= 8 132
imp 2128 89
all 2129
imp 2130 89
imp 2127 2131
imp 2125 2132
imp 2122 2133
= 265 287
imp 2135 89
all 2136
imp 2137 89
* 164 5
+ 2139 117
= 2140 1889
* 164 1
+ 2142 266
= 2143 1889
imp 2144 200
imp 2141 2145
imp 2138 2146
all 2147
= 1248 264
imp 2149 89
all 2150
imp 2151 89
+ 984 132
= 2153 1917
* 287 1
+ 2155 17
= 2156 1917
imp 2157 200
imp 2154 2158
imp 2152 2159
all 2160
all 2161
= 273 1943
= 276 1943
imp 2164 200
imp 2163 2165
imp 271 2166
all 2167
all 2168
all 2169
v n11
= 273 2171
= 276 2171
imp 2173 200
imp 2172 2174
imp 271 2175
all 2176
all 2177
all 2178
all 2179
spec 285 692 512
spec 2180 1 2181
spec 2170 5 2182
spec 2162 117 2183
spec 2148 17 2184
spec 2134 132 2185
mp 169 2186 512
mp 2097 2187 512
mp 2091 2188 512
mp 1465 2118 2189
= 1248 164
imp 2191 89
all 2192
imp 2193 89
* 6 266
+ 2195 132
= 2196 1140
+ 58 17
= 2198 1140
imp 2199 2113
imp 2197 2200
imp 2194 2201
= 1260 287
imp 2203 89
all 2204
imp 2205 89
+ 2139 266
= 2207 1889
+ 2142 117
= 2209 1889
imp 2210 200
imp 2208 2211
imp 2206 2212
all 2213
= 1276 264
imp 2215 89
all 2216
imp 2217 89
+ 984 692
= 2219 1917
imp 2220 2158
imp 2218 2221
all 2222
all 2223
spec 2170 117 2182
spec 2224 5 2225
spec 2214 132 2226
spec 2202 17 2227
mp 2088 2228 512
mp 2091 2229 512
mp 2097 2230 512
mp 2104 2190 2231
mp 2081 512 2232
+ 2089 5
= 2090 2234
= 1207 42
imp 2236 2081
+ 1 266
= 2238 13
imp 2239 1882
all 2240
spec 46 117 512
spec 2241 5 2242
spec 2237 2089 2243
= 2196 1
= 1140 1
= 2124 2198
= 1 266
refl 132
law 2249
subst 2248 132 17 2232 2250
refl 2096
law 2252
subst 2247 17 132 2251 2253
= 1 2124
subst 2255 2096 692 512 2253
subst 2246 2096 2234 2254 2256
subst 2245 692 2234 2257 512
mp 2235 2244 2258
mp 309 2233 2259
intro 2260
intro 2261
mp 2097 512 512
intro 2263
intro 2264
mp 2099 512 2265
intro 2266
dne 2267
mp 2097 2262 2268
intro 2269
mp 169 512 512
intro 2271
intro 2272
mp 2099 512 2273
intro 2274
dne 2275
mp 169 2270 2276
intro 2277
+ 1683 17
= 2279 1140
imp 2280 89
imp 602 2281
imp 2282 89
subst 2283 266 189 512 512
mp 2100 2278 2284
intro 2285
mp 2091 512 512
intro 2287
intro 2288
mp 2093 512 2289
intro 2290
dne 2291
mp 2091 2286 2292
intro 2293
mp 2088 512 512
intro 2295
intro 2296
mp 2093 512 2297
intro 2298
dne 2299
mp 2088 2294 2300
intro 2301
= 1248 5
imp 2303 89
all 2304
imp 2305 89
* 1 266
+ 2307 132
= 2308 1140
imp 2309 89
imp 2306 2310
imp 2311 89
subst 2312 266 189 512 512
mp 2094 2302 2313
mp 2084 512 2314
intro 2315
gen 2316
mp 2056 2080 2317
intro 2318
dne 2319
intro 2320
intro 2321
gen 2322
gen 2323
gen 2324
gen 2325
gen 2326
gen 2327
mp 321 2053 2328
intro 2329
* 267 17
+ 2331 132
s 2332
+ 2333 1
= 2334 2332
imp 2335 89
all 2336
imp 2337 89
spec 177 273 512
* 267 5
+ 2340 117
+ 2341 1
= 2342 2332
imp 2343 89
all 2344
imp 2345 89
= 2334 2341
imp 2347 89
all 2348
imp 2349 89
* 1259 117
+ 2351 266
s 2352
+ 2353 1
+ 1265 132
= 2354 2355
imp 2356 89
all 2357
imp 2358 89
+ 2355 1
= 2360 5
imp 2361 89
all 2362
imp 2363 89
= 2354 5
imp 2365 89
all 2366
imp 2367 89
imp 2364 2368
imp 2359 2369
* 1275 132
+ 2371 692
s 2372
+ 2373 1
= 2374 17
imp 2375 89
all 2376
imp 2377 89
= 2374 5
imp 2379 89
all 2380
imp 2381 89
imp 113 2382
imp 2378 2383
all 2384
s 273
spec 130 2386 512
spec 2385 276 2387
spec 2370 273 2388
+ 2331 267
+ 2390 1
= 2391 2341
imp 2392 89
all 2393
imp 2394 89
= 2334 2390
imp 2396 89
all 2397
imp 2398 89
+ 2351 1259
= 2354 2400
imp 2401 89
all 2402
imp 2403 89
+ 2400 1
= 2405 5
imp 2406 89
all 2407
imp 2408 89
imp 2409 2368
imp 2404 2410
+ 272 264
spec 2385 2412 2387
spec 2411 276 2413
+ 2331 264
+ 2415 1
= 2416 2390
imp 2417 89
all 2418
imp 2419 89
= 2334 2415
imp 2421 89
all 2422
imp 2423 89
+ 2351 267
= 2354 2425
imp 2426 89
all 2427
imp 2428 89
+ 2425 1
= 2430 5
imp 2431 89
all 2432
imp 2433 89
imp 2434 2368
imp 2429 2435
+ 272 287
spec 2385 2437 2387
spec 2436 2412 2438
= 2386 2437
= 2333 1
imp 2441 2368
spec 115 2386 512
spec 2442 2437 2443
= 1 2415
addS 272 117
law 2446
refl 2437
law 2448
subst 2445 2437 2386 2447 2449
mp 2440 2444 2450
mp 2424 2439 2451
+ 2331 1
= 2453 2331
imp 2454 89
all 2455
imp 2456 89
+ 2351 1
= 2458 2351
imp 2459 89
all 2460
imp 2461 89
+ 2351 5
= 2430 2463
imp 2464 89
all 2465
imp 2466 89
imp 2306 2467
imp 2462 2468
+ 2371 1
= 2470 2371
imp 2471 89
all 2472
imp 2473 89
+ 2371 17
+ 2475 1
+ 2371 5
= 2476 2477
imp 2478 89
all 2479
imp 2480 89
imp 113 2481
imp 2474 2482
all 2483
s 1889
* 2485 266
+ 2486 1
= 2487 117
imp 2488 89
all 2489
imp 2490 89
+ 2486 17
+ 2492 1
= 2493 140
imp 2494 89
all 2495
imp 2496 89
imp 113 2497
imp 2491 2498
all 2499
all 2500
spec 149 272 512
spec 2501 272 2502
spec 2484 287 2503
spec 2469 264 2504
spec 102 272 512
mp 2457 2505 2506
mp 271 2507 512
mp 2420 2452 2508
mp 2399 2414 2509
+ 2340 1
= 2511 2341
imp 2512 89
all 2513
imp 2514 89
= 2391 2340
imp 2516 89
all 2517
imp 2518 89
= 2405 1265
imp 2520 89
all 2521
imp 2522 89
= 1266 5
imp 2524 89
all 2525
imp 2526 89
imp 2527 2409
imp 2523 2528
+ 2371 1275
+ 2530 1
= 2531 17
imp 2532 89
all 2533
imp 2534 89
= 2531 5
imp 2536 89
all 2537
imp 2538 89
imp 113 2539
imp 2535 2540
all 2541
spec 130 2412 512
spec 2542 275 2543
spec 2529 276 2544
* 267 164
+ 2546 1
= 2547 2340
imp 2548 89
all 2549
imp 2550 89
= 2391 2546
imp 2552 89
all 2553
imp 2554 89
* 1259 287
= 2405 2556
imp 2557 89
all 2558
imp 2559 89
+ 2556 1
= 2561 5
imp 2562 89
all 2563
imp 2564 89
imp 2565 2409
imp 2560 2566
* 264 6
spec 2542 2568 2543
spec 2567 275 2569
= 2412 2568
= 2390 1
imp 2572 2409
spec 115 2412 512
spec 2573 2568 2574
= 1 2546
mulS 264 5
law 2577
refl 2568
law 2579
subst 2576 2568 2412 2578 2580
mp 2571 2575 2581
mp 2555 2570 2582
= 1248 267
imp 2584 89
all 2585
imp 2586 89
= 1260 1259
imp 2588 89
all 2589
imp 2590 89
* 1259 5
= 2561 2592
imp 2593 89
all 2594
imp 2595 89
imp 602 2596
imp 2591 2597
= 1276 1275
imp 2599 89
all 2600
imp 2601 89
* 1275 5
= 1282 2603
imp 2604 89
all 2605
imp 2606 89
imp 113 2607
imp 2602 2608
all 2609
+ 2485 1
= 2611 117
imp 2612 89
all 2613
imp 2614 89
* 2485 17
+ 2616 1
= 2617 153
imp 2618 89
all 2619
imp 2620 89
imp 113 2621
imp 2615 2622
all 2623
all 2624
spec 162 264 512
spec 2625 264 2626
spec 2610 6 2627
spec 2598 1 2628
spec 102 264 512
mp 2587 2629 2630
mp 182 2631 512
mp 2551 2583 2632
mp 2519 2545 2633
= 276 276
spec 2513 17 512
refl 276
law 2637
mp 2635 2636 2638
intro 2639
mp 2515 2634 2640
mp 2395 2510 2641
mp 2350 2389 2642
= 276 273
= 2341 1
imp 2645 2364
spec 115 276 512
spec 2646 273 2647
= 1 2332
refl 273
law 2650
subst 2649 273 266 512 2651
subst 2645 266 273 2652 512
mp 2644 2648 2653
mp 2346 2643 2654
mp 2338 2339 2655
intro 2656
spec 259 5 1312
mp 244 2658 512
mp 182 2657 2659
intro 2660
dne 2661
intro 2662
intro 2663
intro 2664
gen 2665
gen 2666
gen 2667
gen 2668
gen 2669
gen 2670
mp 286 2330 2671
intro 2672
spec 194 1 512
spec 1747 1 1748
mp 222 2675 512
subst 2022 1 0 512 2031
mp 881 2676 2677
intro 2678
mp 188 2674 2679
intro 2680
gen 2681
mp 263 2673 2682
intro 2683
imp 2022 89
spec 206 1 512
spec 205 5 2686
imp 126 89
= 8 117
imp 2689 89
all 2690
imp 2691 89
imp 2688 2692
spec 202 5 512
spec 2693 1 2694
mp 196 2695 512
mp 200 2687 2696
imp 310 126
spec 115 5 512
spec 2698 1 2699
subst 2022 1 5 512 2031
mp 109 2700 2701
mp 113 512 2702
intro 2703
mp 2685 2697 2704
intro 2705
gen 2706
gen 2707
mp 261 2684 2708
intro 2709
= 218 0
imp 2711 89
all 2712
imp 2713 89
spec 177 0 512
= 8 0
imp 2716 89
all 2717
imp 2718 89
spec 1762 1 1763
spec 1761 0 2720
mp 222 2721 512
subst 113 5 0 512 512
mp 2719 2722 2723
mp 2714 2715 2724
intro 2725
intro 2726
intro 2727
gen 2728
gen 2729
mp 254 2710 2730
intro 2731
spec 884 1 885
mp 107 2733 1769
= 48 17
imp 2735 89
all 2736
imp 2737 89
spec 216 5 512
subst 469 1 0 512 512
mp 2738 2739 2740
mp 238 512 2741
intro 2742
subst 187 0 1 512 910
mp 187 2743 2744
intro 2745
mp 882 2734 2746
mp 222 512 2747
mp 239 619 512
mp 200 2748 2749
intro 2750
intro 2751
intro 2752
gen 2753
gen 2754
mp 250 2732 2755
intro 2756
all 384
imp 2758 89
= 118 153
imp 2760 89
all 2761
imp 2762 89
= 133 151
imp 2764 89
all 2765
imp 2766 89
= 152 5
imp 2768 89
all 2769
imp 2770 89
imp 2771 1326
imp 2767 2772
spec 1361 70 1362
spec 2773 5 2774
= 133 303
imp 2776 89
all 2777
imp 2778 89
imp 222 2779
spec 228 17 512
spec 2780 1 2781
mp 187 512 2744
intro 2783
mp 882 2734 2784
mp 222 2782 2785
mp 2763 2775 2786
= 153 1
imp 2788 2771
spec 115 70 512
spec 2789 5 2790
mp 230 2791 512
mp 2759 2787 2792
intro 2793
* 17 0
mul0 17
law 2796
= 153 378
refl 70
law 2799
subst 2798 1 0 512 2800
subst 2788 2795 0 2797 2801
= 1 153
subst 2803 70 5 512 2800
subst 310 70 0 2802 2804
mp 238 512 2805
intro 2806
mp 188 2794 2807
mp 122 512 2808
intro 2809
gen 2810
mp 232 512 2811
intro 2812
dne 2813
intro 2814
intro 2815
gen 2816
gen 2817
mp 237 2757 2818
intro 2819
= 1404 69
imp 2821 89
all 2822
imp 2823 89
= 25 1403
imp 2825 89
all 2826
imp 2827 89
= 118 1413
imp 2829 89
all 2830
imp 2831 89
imp 1422 126
imp 2832 2833
= 133 17
imp 2835 89
all 2836
imp 2837 89
imp 113 1326
imp 2838 2839
all 2840
spec 130 5 512
spec 2841 1437 2842
spec 2834 59 2843
= 5 1437
spec 2698 1437 2699
= 1 1403
refl 1437
law 2848
subst 2847 1437 5 1487 2849
mp 2845 2846 2850
mp 2828 2844 2851
= 1418 153
imp 2853 89
all 2854
imp 2855 89
imp 222 2856
imp 1444 2857
spec 1461 51 1476
spec 2858 1 2859
mp 849 2860 916
mp 222 2861 512
mp 2824 2852 2862
intro 2863
gen 2864
gen 2865
mp 229 2820 2866
intro 2867
subst 1720 48 5 512 899
subst 310 48 0 891 2869
mp 238 512 2870
intro 2871
gen 2872
mp 214 512 2873
intro 2874
dne 2875
intro 2876
gen 2877
mp 217 2868 2878
intro 2879
spec 758 1 761
spec 610 5 2881
spec 641 1 642
mp 113 2883 512
mp 183 2884 512
mp 182 2882 2885
mp 200 2886 512
mp 1317 1318 2887
intro 2888
dne 2889
intro 2890
intro 2891
gen 2892
gen 2893
mp 211 2880 2894
intro 2895
mp 188 2674 512
spec 432 1 512
+ 264 5
= 2899 1
= 1 138
refl 140
law 2902
subst 2901 140 17 512 2903
subst 1780 17 140 2904 1782
= 2899 133
subst 894 5 189 512 896
+ 1 117
+ 51 2908
+ 117 189
+ 132 6
= 1 2911
= 2911 1
+ 117 218
+ 132 769
= 2915 1
+ 51 118
+ 132 5
+ 51 2918
= 2919 218
spec 1208 1 1209
refl 2917
law 2922
subst 2920 118 2908 2921 2923
+ 132 218
+ 51 133
= 2925 2926
+ 266 8
+ 5 1350
= 2928 2929
all 2930
spec 34 117 512
spec 2931 51 2932
spec 2927 1 2933
subst 2916 2917 2909 2924 2934
= 2911 133
= 6 1
spec 15 1 512
spec 14 51 2938
= 1 772
= 772 1
s 1692
= 780 189
add0 1
law 2944
refl 2942
law 2946
subst 2943 1692 1 2945 2947
addS 1 0
law 2949
subst 2941 2942 189 2948 2950
refl 1030
law 2952
subst 2940 1030 189 2951 2953
subst 2937 1030 218 2939 2954
refl 2910
law 2956
subst 2936 189 218 2955 2957
subst 2913 2914 2909 2935 2958
subst 2912 2910 2909 2959 2957
+ 1173 1
+ 1175 5
= 2962 1
+ 1175 1
= 2964 2926
+ 769 1
+ 51 8
= 2966 2967
all 2968
spec 23 51 512
spec 2969 117 2970
spec 2965 1 2971
subst 2963 2917 2909 2924 2972
= 2899 13
refl 288
law 2975
subst 2974 287 1173 1230 2976
subst 2900 2961 2909 2973 2977
subst 2900 2909 2910 2960 2978
subst 2906 189 5 2907 2979
subst 2900 140 17 2905 2980
mp 605 2898 2981
intro 2982
mp 434 512 2983
intro 2984
gen 2985
mp 192 2897 2986
intro 2987
dne 2988
mp 608 512 2989
intro 2990
= 117 118
= 1 1214
add0 17
law 2994
refl 781
law 2996
subst 2993 781 17 2995 2997
subst 2992 0 1 2677 2998
subst 889 25 5 512 2999
mp 37 512 3000
intro 3001
dne 3002
mp 608 512 3003
intro 3004
mp 188 2991 3005
intro 3006
dne 3007
mp 608 512 3008
intro 3009
gen 3010
mp 112 512 3011
intro 3012
dne 3013
intro 3014
intro 3015
gen 3016
gen 3017
mp 207 2896 3018
intro 3019
imp 182 89
= 8 164
imp 3022 89
all 3023
imp 3024 89
imp 3021 3025
all 3026
imp 202 3027
all 3028
imp 107 89
imp 3030 2719
all 3031
ind 202
mp 107 512 1769
intro 3034
dne 3035
intro 3036
gen 3037
mp 3032 3033 3038
= 25 287
imp 3040 89
all 3041
imp 3042 89
= 8 264
imp 3044 89
all 3045
imp 3046 89
spec 170 17 615
imp 1326 89
imp 3049 2131
spec 3050 1 512
imp 1326 2088
spec 171 17 512
spec 3052 1 3053
mp 126 3054 512
subst 755 189 5 2907 3055
mp 608 512 3056
intro 3057
mp 2688 3051 3058
mp 2692 3048 3059
subst 3047 189 5 2907 3060
mp 3043 512 3061
intro 3062
gen 3063
mp 192 2897 3064
intro 3065
dne 3066
mp 3025 512 3067
intro 3068
= 8 287
imp 3070 89
all 3071
imp 3072 89
spec 107 6 512
subst 3073 0 1 2677 3074
mp 3025 512 3075
intro 3076
mp 188 3069 3077
intro 3078
dne 3079
intro 3080
gen 3081
intro 3082
gen 3083
mp 3029 3039 3084
mp 203 3020 3085
intro 3086
= 189 0
imp 3088 89
= 6 189
imp 3090 89
all 3091
imp 3092 89
imp 3089 3093
imp 194 3094
all 3095
= 0 0
imp 3097 89
= 0 189
imp 3099 89
all 3100
imp 3101 89
imp 3098 3102
ind 194
mp 3097 512 910
intro 3105
dne 3106
intro 3107
mp 3103 3104 3108
= 189 189
spec 3091 1 512
refl 189
law 3112
mp 3110 3111 3113
intro 3114
intro 3115
intro 3116
gen 3117
mp 3096 3109 3118
mp 195 3087 3119
intro 3120
mp 182 2882 512
spec 115 1 512
spec 114 5 3123
subst 894 5 1 512 896
mp 2022 3124 3125
mp 200 3122 3126
mp 1317 1318 3127
intro 3128
intro 3129
gen 3130
gen 3131
mp 186 3121 3132
intro 3133
nz 1
law 3135
+ 5 189
= 3137 779
+ 1 6
= 3139 1692
= 6 0
imp 3140 3141
+ 1 164
= 3143 13
= 164 5
imp 3144 3145
all 3146
spec 46 189 512
spec 3147 0 3148
spec 3142 5 3149
+ 17 6
= 3151 1
+ 164 5
= 3153 1
= 1 781
refl 779
law 3156
subst 3155 779 5 785 3157
subst 3154 5 779 3158 512
+ 51 13
= 1 3153
+ 51 17
+ 3162 5
= 3163 1
+ 51 18
= 3165 218
spec 773 1 774
refl 2967
law 3168
subst 3166 8 13 3167 3169
+ 3162 1
+ 51 25
= 3171 3172
spec 2969 5 2970
spec 3173 1 3174
subst 3164 2967 3160 3170 3175
= 3153 13
refl 7
law 3178
subst 3177 6 769 803 3179
subst 3154 2966 3160 3176 3180
subst 3161 7 3160 3181 3179
+ 5 218
+ 17 769
= 3184 1
+ 17 218
= 3186 3172
+ 117 8
+ 5 118
= 3188 3189
all 3190
spec 34 5 512
spec 3191 51 3192
spec 3187 1 3193
subst 3185 2967 3160 3170 3194
= 3151 25
refl 3137
law 3197
subst 3196 189 218 2955 3198
subst 3152 3183 3160 3195 3199
subst 3152 3160 7 3182 3200
subst 3152 7 779 3159 3201
mp 3138 3150 3202
mp 3088 3136 3203
mp 89 512 3204
intro 3205
gen 3206
mp 175 512 3207
intro 3208
dne 3209
intro 3210
gen 3211
mp 178 3134 3212
intro 3213
spec 2120 1 512
+ 287 5
= 3216 189
= 1 140
refl 25
law 3219
subst 3218 25 5 512 3220
subst 894 5 25 3221 896
= 3216 1
+ 51 42
s 25
s 140
= 1 3226
= 3226 1
+ 42 51
+ 5 117
+ 3230 51
= 3231 1
+ 1 3162
= 3183 2967
spec 34 1 512
spec 33 51 3235
spec 3234 17 3236
+ 1 776
+ 5 1206
= 3239 8
= 118 2908
spec 15 17 512
spec 3241 51 3242
refl 3238
law 3244
subst 3240 776 3162 3243 3245
+ 3230 1
= 3247 3189
spec 23 1 512
spec 22 17 3249
spec 3248 51 3250
subst 3232 3238 3233 3246 3251
subst 3232 3233 3224 3237 3252
s 42
= 1 3231
+ 42 0
s 3256
+ 3230 0
s 3258
= 3259 189
add0 42
law 3261
refl 3257
law 3263
subst 3260 3256 42 3262 3264
addS 42 0
law 3266
subst 3232 3257 3254 3265 3267
refl 3229
law 3269
subst 3255 3229 3254 3268 3270
= 3226 189
spec 3241 1 3242
refl 3225
law 3274
subst 3272 25 42 3273 3275
subst 3228 3254 3229 3271 3276
subst 3228 3229 3224 3253 3277
subst 3227 3225 3224 3278 3275
+ 1173 5
= 3280 1
+ 51 140
= 3282 218
refl 3172
law 3284
subst 3283 25 42 3273 3285
= 2961 2917
spec 2969 17 2970
spec 3287 1 3288
subst 3281 3172 3224 3286 3289
= 3216 13
= 287 1
= 1 1206
= 1206 1
= 1215 189
refl 782
law 3296
subst 3295 781 17 2995 3297
addS 17 0
law 3299
subst 3294 782 164 3298 3300
refl 776
law 3302
subst 3293 776 164 3301 3303
subst 3292 776 3162 3243 3304
refl 165
law 3306
subst 3291 164 3162 3305 3307
subst 3223 3171 3224 3290 3308
subst 3223 3224 3225 3279 3309
subst 3217 25 5 3222 3310
mp 166 3215 3311
intro 3312
mp 2122 512 3313
intro 3314
gen 3315
mp 112 512 3316
intro 3317
dne 3318
intro 3319
gen 3320
gen 3321
mp 172 3214 3322
intro 3323
= 1113 151
imp 3325 89
all 3326
imp 3327 89
= 1125 951
imp 3329 89
all 3330
imp 3331 89
+ 1019 664
+ 951 3333
= 3334 151
spec 3330 3333 512
+ 1024 64
+ 970 3337
= 3338 1683
+ 266 5
+ 692 17
= 1 3341
refl 3340
law 3343
subst 3342 3340 132 512 3344
subst 2248 132 3340 3345 2250
* 3341 5
+ 1024 3347
+ 970 3348
* 3341 1
= 3349 3350
= 1 2918
refl 118
law 3353
subst 3352 118 17 512 3354
subst 1780 17 118 3355 1782
= 3349 1
* 117 266
+ 1019 3358
+ 2307 3359
+ 64 3360
* 3340 118
* 3341 2918
= 1 3363
= 3363 1
+ 5 266
* 3366 2908
+ 17 692
+ 5 132
* 3368 3369
= 3370 1
+ 64 1019
+ 2307 3358
+ 3372 3373
+ 807 1024
* 5 692
* 132 692
+ 3376 3377
+ 3375 3378
= 3379 1
+ 1019 3373
+ 64 3381
+ 1024 3378
+ 807 3383
= 3384 808
+ 3376 1
+ 1024 3386
+ 3376 1025
= 3387 3388
+ 3358 8
+ 3358 1
+ 5 3391
= 3390 3392
all 3393
spec 34 1019 512
spec 3394 2307 3395
spec 3389 3358 3396
refl 3382
law 3398
subst 3385 3381 3360 3397 3399
+ 3375 1
+ 807 1025
= 3401 3402
+ 817 5
+ 3404 1
+ 817 8
= 3405 3406
all 3407
spec 23 64 512
spec 3408 1019 3409
spec 3403 3373 3410
subst 3380 3382 3361 3400 3411
* 5 2908
* 266 2908
+ 3413 3414
* 17 3369
* 692 3369
+ 3416 3417
= 3418 1
+ 3372 3414
+ 3375 3417
= 3421 3401
= 3417 1
+ 669 951
+ 693 970
= 3425 1
+ 2307 951
+ 3376 970
= 3428 3386
* 692 1
* 1 692
= 3430 3431
spec 66 266 512
spec 3432 117 3433
refl 3427
law 3435
subst 3429 951 3358 3434 3436
+ 1 970
= 3425 3438
spec 3432 1 3433
refl 3424
law 3441
subst 3439 669 2307 3440 3442
subst 3426 3427 3373 3437 3443
* 692 8
+ 693 3430
= 3445 3446
* 1140 8
* 1140 1
+ 1904 3449
= 3448 3450
all 3451
spec 74 266 512
spec 3452 1 3453
spec 3447 117 3454
subst 3423 3424 3373 3444 3455
refl 3420
law 3457
subst 3422 3414 3373 3456 3458
+ 1 3417
= 3418 3460
= 3416 1
+ 59 1019
+ 69 1024
= 3464 1026
refl 3463
law 3466
subst 3465 59 64 927 3467
* 117 8
+ 153 378
= 3469 3470
all 3471
spec 74 5 512
spec 3472 1 3473
spec 72 117 3474
subst 3462 3463 3372 3468 3475
refl 3415
law 3477
subst 3461 3413 3372 3476 3478
subst 3419 3420 3374 3459 3479
* 3368 1
+ 70 3430
= 3481 3482
* 140 1
+ 378 59
= 3484 3485
all 3486
spec 80 5 512
spec 3487 266 3488
spec 3483 2908 3489
subst 3371 3415 3374 3480 3490
subst 3371 3374 3361 3412 3491
* 3366 118
* 3368 2918
= 3494 3481
refl 3493
law 3496
subst 3495 118 2908 2921 3497
* 1 2918
= 3363 3499
+ 1 692
= 2105 3501
spec 15 266 512
spec 3502 5 3503
refl 3362
law 3505
subst 3500 3340 3366 3504 3506
subst 3365 3493 3367 3498 3507
subst 3365 3367 3361 3492 3508
subst 3364 3362 3361 3509 3506
+ 2307 1019
+ 64 3511
+ 3358 3512
+ 3376 1024
+ 807 3514
+ 3377 3515
= 3516 1
+ 3358 3511
+ 64 3518
+ 3377 3514
+ 807 3520
= 3521 808
= 3520 1
+ 3358 1019
+ 2307 3524
+ 3377 1024
+ 3376 3526
= 3527 3386
+ 3377 1
+ 1 3377
= 3529 3530
spec 15 3358 512
spec 3531 1019 3532
refl 3525
law 3534
subst 3528 3524 3359 3533 3535
+ 3377 3386
+ 3376 3529
= 3537 3538
* 266 1140
+ 3540 8
+ 3540 1
+ 5 3542
= 3541 3543
all 3544
spec 34 3358 512
spec 3545 2307 3546
spec 3539 1019 3547
subst 3523 3525 3360 3536 3548
refl 3519
law 3550
subst 3522 3518 3360 3549 3551
+ 3377 808
+ 807 3529
= 3553 3554
spec 3545 64 3546
spec 3555 3511 3556
subst 3517 3519 3361 3552 3557
* 3340 1
+ 1019 3559
+ 3358 3560
+ 3377 3348
= 3562 3529
= 3348 1
+ 64 2307
+ 1019 3565
+ 807 3376
+ 1024 3567
= 3568 1
+ 1019 2307
+ 64 3570
+ 1024 3376
+ 807 3572
= 3573 808
spec 1027 2307 1028
refl 3571
law 3576
subst 3574 3570 3511 3575 3577
+ 1024 808
= 3579 3402
spec 3394 64 3395
spec 3580 2307 3581
subst 3569 3571 3512 3578 3582
= 3348 1025
= 3347 1
* 3366 1
* 3368 5
= 3587 1
+ 59 669
+ 69 693
= 3590 1
+ 64 669
+ 807 693
= 3593 808
refl 3592
law 3595
subst 3594 669 2307 3440 3596
+ 1 693
= 3590 3598
refl 3589
law 3600
subst 3599 59 64 927 3601
subst 3591 3592 3565 3597 3602
spec 3483 1 3489
subst 3588 3589 3565 3603 3604
= 3347 64
refl 3559
law 3607
subst 3606 3340 3366 3504 3608
subst 3585 3586 3565 3605 3609
refl 3560
law 3611
subst 3584 3559 3565 3610 3612
subst 3564 3566 3512 3583 3613
refl 3561
law 3615
subst 3563 3560 3512 3614 3616
+ 1 3348
= 3349 3618
+ 951 3560
refl 3620
law 3621
subst 3619 951 3358 3434 3622
subst 3357 3561 3513 3617 3623
subst 3357 3513 3361 3558 3624
subst 3357 3361 3362 3510 3625
subst 3351 118 17 3356 3626
subst 3339 3340 132 3346 3627
mp 3335 3336 3628
intro 3629
mp 3332 512 3630
intro 3631
gen 3632
mp 121 512 3633
intro 3634
dne 3635
mp 3328 512 3636
intro 3637
gen 3638
mp 136 512 3639
intro 3640
dne 3641
intro 3642
intro 3643
gen 3644
gen 3645
gen 3646
gen 3647
mp 163 3324 3648
intro 3649
+ 266 117
+ 3651 1
= 3652 138
imp 3653 89
all 3654
imp 3655 89
+ 692 132
+ 3657 1
= 3658 3651
imp 3659 89
all 3660
imp 3661 89
+ 3651 8
= 3663 138
spec 3660 8 512
+ 3657 18
= 3666 2908
+ 3341 1
= 3666 3668
= 3666 1
+ 117 266
+ 5 3671
+ 1 3672
+ 3340 118
+ 3341 2918
= 1 3675
= 3675 1
+ 3366 2908
+ 3368 3369
= 3679 1
+ 1 3671
+ 5 3681
spec 3191 1 3192
spec 32 3671 3683
+ 266 2908
+ 5 3685
+ 692 3369
+ 17 3687
= 3688 25
= 3687 1
+ 1 3651
+ 5 3657
= 3692 8
spec 3502 117 3503
refl 3691
law 3695
subst 3693 3651 3671 3694 3696
+ 692 8
+ 5 2105
= 3698 3699
+ 1140 8
+ 1140 1
+ 5 3702
= 3701 3703
all 3704
spec 34 266 512
spec 3705 1 3706
spec 3700 117 3707
subst 3690 3691 3681 3697 3708
refl 3686
law 3710
subst 3689 3685 3681 3709 3711
+ 3368 1
+ 17 2105
= 3713 3714
+ 140 1
= 3716 3188
all 3717
spec 23 5 512
spec 3718 266 3719
spec 3715 2908 3720
subst 3680 3686 3682 3712 3721
subst 3680 3682 3673 3684 3722
+ 3366 118
+ 3368 2918
= 3725 3713
refl 3724
law 3727
subst 3726 118 2908 2921 3728
+ 1 2918
= 3675 3730
refl 3674
law 3732
subst 3731 3340 3366 3504 3733
subst 3677 3724 3678 3729 3734
subst 3677 3678 3673 3723 3735
subst 3676 3674 3673 3736 3733
+ 3671 13
+ 132 692
+ 5 17
+ 3739 3740
= 3741 1
+ 1 3366
+ 117 3743
+ 5 3368
+ 132 3745
= 3746 1
+ 117 3366
+ 1 3748
+ 132 3368
+ 5 3750
= 3751 8
+ 132 25
+ 17 133
= 3753 3754
spec 2931 5 2932
spec 3755 266 3756
refl 3749
law 3758
subst 3752 3748 3672 3757 3759
+ 132 8
+ 5 133
= 3761 3762
spec 2931 1 2932
spec 3763 3366 3764
subst 3747 3749 3673 3760 3765
+ 266 13
+ 117 3767
+ 692 3740
+ 132 3769
= 3770 133
= 3769 1
+ 1 3340
+ 5 3341
= 3774 8
refl 3773
law 3776
subst 3775 3340 3366 3504 3777
spec 3700 5 3707
subst 3772 3773 3743 3778 3779
refl 3768
law 3781
subst 3771 3767 3743 3780 3782
+ 3739 1
+ 132 2105
= 3784 3785
+ 3340 1
= 3787 2928
all 3788
spec 23 117 512
spec 3789 266 3790
spec 3786 13 3791
subst 3742 3768 3744 3783 3792
subst 3742 3744 3673 3766 3793
+ 3671 8
+ 3739 18
= 3796 3784
refl 3795
law 3798
subst 3797 8 13 3167 3799
+ 1 18
= 3666 3801
refl 3663
law 3803
subst 3802 3651 3671 3694 3804
subst 3670 3795 3738 3800 3805
subst 3670 3738 3673 3794 3806
subst 3670 3673 3674 3737 3807
subst 3669 118 17 3356 3808
subst 3667 3340 132 3346 3809
mp 3664 3665 3810
intro 3811
mp 3662 512 3812
intro 3813
gen 3814
mp 121 512 3815
intro 3816
dne 3817
mp 3656 512 3818
intro 3819
gen 3820
mp 136 512 3821
intro 3822
dne 3823
intro 3824
intro 3825
gen 3826
gen 3827
gen 3828
gen 3829
mp 150 3650 3830
intro 3831
= 3761 17
spec 1463 8 512
+ 266 18
= 3835 1
= 3835 13
+ 266 17
= 1 3838
refl 2918
law 3840
subst 3839 2918 117 512 3841
subst 1714 117 2918 3842 1716
+ 1 3369
+ 2918 1
+ 3838 5
= 1 3846
= 3846 1
+ 3369 1
+ 17 266
+ 3850 5
= 3851 1
+ 5 1207
spec 32 132 3683
+ 17 3340
= 3855 25
= 1350 2238
spec 15 132 512
spec 3857 1 3858
refl 3762
law 3860
subst 3856 133 1207 3859 3861
+ 3850 1
+ 17 1350
= 3863 3864
spec 3718 132 3719
spec 3865 1 3866
subst 3852 3762 3853 3862 3867
subst 3852 3853 3844 3854 3868
= 3846 13
spec 3857 5 3858
refl 3845
law 3872
subst 3870 2918 3369 3871 3873
subst 3848 3849 3844 3869 3874
subst 3847 3845 3844 3875 3873
+ 132 13
+ 266 3740
= 3878 1
+ 5 3838
= 3880 8
refl 3730
law 3882
subst 3881 2918 3369 3871 3883
all 3700
spec 34 132 512
spec 3885 1 3886
spec 2930 5 3887
subst 3879 3730 3844 3884 3888
= 3835 1350
refl 3761
law 3891
subst 3890 8 13 3167 3892
subst 3836 3877 3844 3889 3893
subst 3836 3844 3845 3876 3894
subst 3837 2918 117 3843 3895
subst 3836 118 17 3356 3896
mp 3833 3834 3897
intro 3898
mp 1465 512 3899
intro 3900
gen 3901
mp 121 512 3902
intro 3903
dne 3904
mp 2838 512 3905
intro 3906
gen 3907
mp 121 512 3908
intro 3909
dne 3910
intro 3911
intro 3912
gen 3913
gen 3914
gen 3915
mp 131 3832 3916
intro 3917
= 779 1
spec 111 0 512
= 781 1
subst 3921 5 1 512 785
mp 3919 3920 3922
intro 3923
intro 3924
gen 3925
gen 3926
mp 116 3918 3927
intro 3928
spec 105 1 512
spec 3 1 512
mp 3 3930 3931
intro 3932
gen 3933
mp 108 3929 3934
intro 3935
= 1692 1
spec 100 0 512
mp 3937 3938 2945
intro 3939
gen 3940
mp 103 3936 3941
intro 3942
spec 95 1 512
spec 56 1 512
mp 56 3944 3945
intro 3946
gen 3947
mp 98 3943 3948
intro 3949
spec 90 51 512
spec 53 1 512
mp 53 3951 3952
intro 3953
gen 3954
mp 93 3950 3955
intro 3956
* 69 189
* 5 189
* 17 3959
= 3958 3960
imp 84 3961
all 3962
* 59 0
* 1 0
* 5 3965
= 3964 3966
ind 84
* 69 0
= 3969 1
* 5 0
= 2795 70
= 1 3971
mul0 1
law 3974
refl 3965
law 3976
subst 3973 3965 0 3975 3977
refl 3971
law 3979
subst 3972 0 3965 3978 3980
= 1 2795
mul0 5
law 3983
subst 3982 3971 0 3984 3980
subst 881 3971 3966 3981 3985
mul0 59
law 3987
subst 3970 0 3966 3986 3988
mp 3967 3968 3989
* 332 6
= 3991 1
+ 82 69
* 332 5
+ 3994 332
= 3995 1
+ 83 69
* 117 69
+ 3998 332
= 3999 1
+ 59 5
* 17 4001
+ 69 17
* 117 4003
= 4004 378
* 17 6
= 1 4006
mulS 5 1
law 4008
refl 3959
law 4010
subst 4007 3959 4001 4009 4011
refl 4002
law 4013
subst 4005 4001 3959 4012 4014
= 1 4004
* 117 368
+ 3998 378
= 4017 4018
* 132 8
+ 303 664
= 4020 4021
all 4022
spec 74 17 512
spec 4023 59 4024
spec 4019 5 4025
subst 4016 4002 3997 4026 4014
subst 4000 4002 3960 4015 4027
+ 1 332
= 3995 4029
refl 3993
law 4031
subst 4030 82 83 512 4032
subst 3996 3997 3960 4028 4033
mulS 69 1
law 4035
subst 3992 3993 3960 4034 4036
intro 4037
gen 4038
mp 3963 3990 4039
gen 4040
gen 4041
mp 87 3957 4042
intro 4043
+ 117 17
* 4045 5
= 4046 1
* 1 18
* 5 4045
= 4049 1
+ 924 64
+ 1019 807
= 4052 1
+ 70 64
+ 153 807
= 4055 346
spec 66 1 512
spec 65 5 4057
refl 4054
law 4059
subst 4056 64 59 4058 4060
+ 1 807
= 4052 4062
spec 65 17 4057
refl 4051
law 4065
subst 4063 924 70 4064 4066
subst 4053 4054 77 4061 4067
* 5 118
+ 1019 59
= 4069 4070
spec 74 1 512
spec 73 17 4072
spec 4071 5 4073
subst 4050 4051 77 4068 4074
* 4045 1
* 1 4045
= 4076 4077
spec 66 18 512
spec 4078 1 4079
subst 4047 4048 77 4075 4080
gen 4081
gen 4082
gen 4083
mp 81 4044 4084
intro 4085
* 17 3137
* 17 189
+ 69 4088
= 4087 4089
imp 72 4090
all 4091
* 5 1692
+ 59 3971
= 4093 4094
ind 72
* 17 779
= 4097 1
+ 59 0
+ 69 0
= 4100 368
refl 4099
law 4102
subst 4101 0 3971 3985 4103
= 1 4100
add0 59
law 4106
subst 4105 4099 59 4107 4103
subst 890 4099 4094 4104 4108
= 4097 70
refl 4093
law 4111
subst 4110 1692 1 2945 4112
subst 4098 59 4094 4109 4113
mp 4095 4096 4114
* 117 3151
= 4116 1
* 17 9
s 18
* 117 4119
= 4120 1
+ 68 17
* 117 18
+ 4123 117
= 4124 1
+ 71 17
+ 332 153
+ 4127 117
= 4128 1
+ 70 17
+ 69 4130
+ 153 117
+ 332 4132
= 4133 333
* 117 6
= 1 4135
mulS 17 1
law 4137
refl 4088
law 4139
subst 4136 4088 4130 4138 4140
refl 4131
law 4142
subst 4134 4130 4088 4141 4143
+ 4127 1
+ 332 346
= 4145 4146
+ 1844 1
+ 293 8
= 4148 4149
all 4150
spec 23 69 512
spec 4151 70 4152
spec 4147 17 4153
subst 4129 4131 4089 4144 4154
= 4124 2908
refl 4122
law 4157
subst 4156 68 71 512 4158
subst 4125 4126 4089 4155 4159
mulS 17 8
law 4161
subst 4121 4122 4089 4160 4162
= 4116 378
addS 5 1
law 4165
refl 4087
law 4167
subst 4164 3137 9 4166 4168
subst 4117 4118 4089 4163 4169
intro 4170
gen 4171
mp 4092 4115 4172
gen 4173
gen 4174
mp 75 4086 4175
intro 4176
* 189 5
= 3959 4178
imp 65 4179
all 4180
= 3965 48
ind 65
= 3971 1
subst 4184 0 48 1721 3975
mp 4182 4183 4185
= 4006 1
= 4003 1
+ 64 5
* 6 17
= 1 4190
spec 62 1 512
spec 61 5 4192
refl 4178
law 4194
subst 4191 4178 4189 4193 4195
= 4003 42
refl 4001
law 4198
subst 4197 59 64 512 4199
subst 4188 4189 4178 4196 4200
subst 4187 4001 4178 4201 4009
intro 4202
gen 4203
mp 4181 4186 4204
gen 4205
mp 67 4177 4206
intro 4207
* 6 189
+ 3959 189
= 4209 4210
imp 61 4211
all 4212
* 189 0
+ 3965 0
= 4214 4215
ind 61
* 6 0
= 4218 1
+ 3971 0
= 1 4220
add0 3965
law 4222
refl 4215
law 4224
subst 4221 4215 3965 4223 4225
subst 881 3965 4215 4226 3978
mul0 189
law 4228
subst 4219 0 4215 4227 4229
mp 4216 4217 4230
* 164 6
= 4232 1
+ 58 6
+ 2139 164
= 4235 1
+ 60 6
+ 69 5
+ 4238 164
= 4239 1
+ 60 5
s 4241
+ 4238 17
s 4243
= 4244 1
+ 4001 1
s 4246
+ 4003 5
s 4248
= 4249 1
+ 4001 189
+ 4003 6
= 4252 3139
refl 4251
law 4254
subst 4253 4001 3959 4012 4255
= 1 4252
addS 4001 1
law 4258
subst 4257 4251 4247 4259 4255
subst 4250 4251 4210 4256 4260
= 4244 189
+ 4238 1
+ 368 5
= 4263 4264
+ 332 5
+ 4266 1
+ 333 5
= 4267 4268
all 4269
spec 29 59 512
spec 4270 1 4271
spec 4265 5 4272
refl 4242
law 4274
subst 4262 4241 4246 4273 4275
subst 4245 4247 4210 4261 4276
addS 60 5
law 4278
subst 4240 4242 4210 4277 4279
= 4235 3143
refl 4234
law 4282
subst 4281 58 60 512 4283
subst 4236 4237 4210 4280 4284
mulS 6 1
law 4286
subst 4233 4234 4210 4285 4287
intro 4288
gen 4289
mp 4213 4231 4290
gen 4291
mp 63 4208 4292
intro 4293
* 51 189
= 4295 189
imp 56 4296
all 4297
* 51 0
= 4299 0
ind 56
mul0 51
law 4302
mp 4300 4301 4303
* 51 6
= 4305 1
+ 55 51
+ 759 51
= 4308 1
+ 55 0
s 4310
+ 759 0
s 4312
= 4313 1
s 55
= 760 189
refl 4315
law 4317
subst 4316 55 1 512 4318
= 4313 189
add0 55
law 4321
refl 4311
law 4323
subst 4320 4310 55 4322 4324
subst 4314 4315 189 4319 4325
addS 55 0
law 4327
subst 4309 4311 189 4326 4328
mulS 51 1
law 4330
subst 4306 4307 189 4329 4331
intro 4332
gen 4333
mp 4298 4304 4334
mp 57 4294 4335
intro 4336
= 1437 1
+ 3965 1
+ 3971 5
= 4340 1
= 4340 13
refl 4339
law 4343
subst 4342 3965 0 3975 4344
subst 4341 2 1 3931 4345
mulS 1 0
law 4347
subst 4338 4339 1 4346 4348
gen 4349
mp 54 4337 4350
intro 4351
* 0 189
= 4353 0
imp 49 4354
all 4355
* 0 0
= 4357 0
ind 49
mul0 0
law 4360
mp 4358 4359 4361
* 0 6
= 4363 1
+ 48 0
+ 892 0
= 4366 1
add0 48
law 4368
subst 4367 48 0 512 4369
mulS 0 1
law 4371
subst 4364 4365 0 4370 4372
intro 4373
gen 4374
mp 4356 4362 4375
mp 50 4352 4376
intro 4377
= 118 25
imp 4379 1838
= 133 8
= 132 5
imp 4381 4382
all 4383
spec 40 17 512
spec 4384 5 4385
spec 4380 1 4386
= 140 1
= 3230 1
spec 14 5 2938
subst 4389 13 8 4390 512
subst 4388 42 8 4391 3273
mp 36 4387 4392
intro 4393
gen 4394
gen 4395
gen 4396
mp 47 4378 4397
intro 4398
+ 17 189
= 4400 3137
imp 4401 37
imp 38 4402
all 4403
= 779 1692
imp 4405 109
ind 38
subst 3921 1692 1 2945 512
subst 310 779 1 4408 3158
intro 4409
mp 4406 4407 4410
= 3225 9
inj 25 8
law 4413
+ 117 6
= 4415 1
subst 4416 3137 9 4166 512
= 1 4415
addS 17 1
law 4419
refl 4400
law 4421
subst 4418 4400 3225 4420 4422
subst 3228 4400 9 4417 4423
mp 4412 4414 4424
mp 36 512 4425
intro 4426
intro 4427
gen 4428
mp 4404 4411 4429
gen 4430
gen 4431
mp 41 4399 4432
intro 4433
+ 117 18
= 4435 1
+ 4045 5
= 4437 1
+ 3740 1
+ 17 117
+ 4440 1
+ 17 118
= 4441 4442
spec 3718 17 3719
spec 4443 1 4444
= 4437 13
spec 3241 5 3242
refl 19
law 4448
subst 4446 18 3740 4447 4449
subst 4438 4439 31 4445 4450
= 1 4437
+ 4045 1
+ 117 25
= 4453 4454
= 3845 3761
all 4456
spec 23 17 512
spec 4457 5 4458
spec 4455 1 4459
subst 4452 19 20 4460 4449
subst 4436 19 31 4451 4461
gen 4462
gen 4463
gen 4464
mp 35 4434 4465
intro 4466
+ 17 13
+ 140 17
= 1 4469
spec 4457 1 4458
spec 3717 5 4471
refl 26
law 4473
subst 4470 26 4468 4472 4474
= 4435 118
refl 20
law 4477
subst 4476 8 13 3167 4478
subst 4436 4468 26 4475 4479
subst 4438 20 26 4480 4460
gen 4481
gen 4482
gen 4483
mp 30 4467 4484
intro 4485
+ 18 189
+ 17 3137
= 4487 4488
imp 21 4489
all 4490
+ 8 0
+ 5 1692
= 4492 4493
ind 21
+ 18 0
= 4496 1
= 18 25
= 1 779
refl 1692
law 4500
subst 4499 1692 1 2945 4501
refl 8
law 4503
subst 4498 1 1692 4502 4504
add0 8
law 4506
subst 4497 8 4493 4505 4507
mp 4494 4495 4508
+ 4045 6
= 4510 1
s 19
s 4437
= 4513 1
s 20
s 4435
= 4516 1
+ 17 9
+ 117 4119
= 4519 118
= 1 3151
subst 4521 3137 9 4166 3198
refl 4518
law 4523
subst 4520 9 3137 4522 4524
= 1 4519
addS 17 8
law 4527
subst 4526 4518 4515 4528 4524
subst 4517 4518 4488 4525 4529
= 4513 189
refl 4512
law 4532
subst 4531 19 20 512 4533
subst 4514 4515 4488 4530 4534
addS 18 1
law 4536
subst 4511 4512 4488 4535 4537
intro 4538
gen 4539
mp 4491 4509 4540
gen 4541
gen 4542
mp 24 4486 4543
intro 4544
+ 189 5
= 3137 4546
imp 14 4547
all 4548
= 1692 2
ind 14
+ 0 5
= 1 4552
refl 2
law 4554
subst 4553 2 1 3931 4555
subst 3919 1 2 4556 2945
mp 4550 4551 4557
= 4119 1
s 13
+ 6 17
= 1 4561
spec 11 1 512
spec 10 5 4563
refl 4546
law 4565
subst 4562 4546 4560 4564 4566
= 4119 189
refl 9
law 4569
subst 4568 8 13 512 4570
subst 4559 4560 4546 4567 4571
subst 3152 9 4546 4572 4166
intro 4573
gen 4574
mp 4549 4558 4575
gen 4576
mp 16 4545 4577
intro 4578
+ 6 189
s 3137
= 4580 4581
imp 10 4582
all 4583
+ 189 0
= 4585 2942
ind 10
+ 6 0
= 4588 1
subst 3090 1 1692 4502 3113
add0 189
law 4591
subst 4589 189 2942 4590 4592
mp 4586 4587 4593
+ 164 6
= 4595 1
s 7
s 3153
= 4598 1
s 9
s 4119
= 4601 189
refl 4600
law 4603
subst 4602 9 3137 4522 4604
= 4598 189
refl 4597
law 4607
subst 4606 7 9 512 4608
subst 4599 4600 4581 4605 4609
addS 6 1
law 4611
subst 4596 4597 4581 4610 4612
intro 4613
gen 4614
mp 4584 4594 4615
gen 4616
mp 12 4579 4617
intro 4618
+ 0 189
= 4620 189
imp 3 4621
all 4622
+ 0 0
= 4624 0
ind 3
add0 0
law 4627
mp 4625 4626 4628
+ 0 6
= 4630 1
s 2
s 4552
= 4633 189
refl 4632
law 4635
subst 4634 2 1 512 4636
addS 0 1
law 4638
subst 4631 4632 189 4637 4639
intro 4640
gen 4641
mp 4623 4629 4642
mp 4 4619 4643"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 6 result3 bodyOk))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n0 = 0) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 * n2) = n0) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → (((n1 = n0) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) * n1) = n0) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False)) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = n0) → False)) → False) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n0 = 0) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 * n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 * n2) = n0) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → ((∃ n3 : Nat, ((n1 * n3) = n0)) → (((n1 = n0) → False) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∃ n3 : Nat, ((n0 * n3) = n2))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) * n1) = n0))) ∧ (((∀ n0 : Nat, (∃ n1 : Nat, ((n0 * n1) = n0))) → (∃ n0 : Nat, (∃ n1 : Nat, (((Nat.succ n0) + n1) = n0)))) → False))))))))) :=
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
