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
= 6 82
imp 83 10
* 6 2
= 85 14
imp 86 10
all 87
imp 88 10
s 82
+ 90 2
= 91 6
imp 92 10
all 93
imp 94 10
+ 6 2
= 96 14
imp 97 10
all 98
imp 99 10
imp 100 10
imp 95 101
imp 102 10
imp 89 103
imp 84 104
all 105
all 106
imp 100 84
imp 95 108
all 109
all 110
* 90 2
= 112 6
imp 113 10
all 114
imp 115 10
all 116
= 85 6
imp 118 10
all 119
imp 120 10
all 121
= 2 2
all 123
* 90 4
s 125
= 91 126
imp 127 10
all 128
imp 129 10
v n5
* 2 126
+ 132 82
= 131 133
imp 134 10
all 135
imp 136 10
imp 137 10
imp 130 138
imp 139 10
* 1 4
s 141
= 32 142
imp 143 10
all 144
imp 145 10
* 2 142
+ 147 6
= 131 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 146 153
imp 154 10
= 3 26
imp 156 10
all 157
imp 158 10
* 1 33
s 160
= 25 161
imp 162 10
all 163
imp 164 10
* 2 161
+ 166 14
= 40 167
imp 168 10
all 169
imp 170 10
imp 171 10
imp 165 172
imp 173 10
s 1
* 175 33
s 176
= 32 177
imp 178 10
all 179
imp 180 10
* 2 177
+ 182 6
= 40 183
imp 184 10
all 185
imp 186 10
imp 187 10
imp 181 188
imp 189 10
+ 14 131
= 96 191
imp 192 10
all 193
imp 194 10
imp 190 195
imp 174 196
imp 159 197
all 198
all 199
all 200
* 0 14
= 96 202
imp 203 10
all 204
imp 205 10
imp 201 206
imp 155 207
imp 140 208
all 209
all 210
all 211
all 212
all 213
* 90 26
s 215
= 91 216
imp 217 10
all 218
imp 219 10
* 2 216
+ 221 82
= 33 222
imp 223 10
all 224
imp 225 10
imp 226 10
imp 220 227
imp 228 10
* 1 26
s 230
= 25 231
imp 232 10
all 233
imp 234 10
* 2 231
+ 236 14
= 33 237
imp 238 10
all 239
imp 240 10
imp 241 10
imp 235 242
imp 243 10
s 131
+ 245 2
= 246 40
imp 247 10
all 248
imp 249 10
+ 5 2
v n11
* 245 252
s 253
= 251 254
imp 255 10
all 256
imp 257 10
v n12
* 2 254
+ 260 4
= 259 261
imp 262 10
all 263
imp 264 10
imp 265 10
imp 258 266
imp 267 10
v n9
* 245 269
s 270
= 3 271
imp 272 10
all 273
imp 274 10
v n10
* 2 271
+ 277 0
= 276 278
imp 279 10
all 280
imp 281 10
imp 282 10
imp 275 283
imp 284 10
s 245
* 286 252
s 287
= 25 288
imp 289 10
all 290
imp 291 10
* 2 288
+ 293 14
= 259 294
imp 295 10
all 296
imp 297 10
imp 298 10
imp 292 299
imp 300 10
* 286 269
s 302
= 32 303
imp 304 10
all 305
imp 306 10
* 2 303
+ 308 6
= 276 309
imp 310 10
all 311
imp 312 10
imp 313 10
imp 307 314
imp 315 10
+ 4 2
= 317 0
imp 318 10
all 319
imp 320 10
+ 14 2
= 322 6
imp 323 10
all 324
imp 325 10
imp 321 326
imp 316 327
imp 301 328
imp 285 329
imp 268 330
imp 250 331
all 332
all 333
all 334
all 335
all 336
imp 337 326
imp 155 338
imp 244 339
imp 140 340
imp 229 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
* 90 131
s 350
= 91 351
imp 352 10
all 353
imp 354 10
* 2 351
+ 356 82
= 26 357
imp 358 10
all 359
imp 360 10
imp 361 10
imp 355 362
imp 363 10
* 24 131
s 365
= 32 366
imp 367 10
all 368
imp 369 10
* 2 366
+ 371 6
= 26 372
imp 373 10
all 374
imp 375 10
imp 376 10
imp 370 377
imp 378 10
= 3 131
imp 380 10
all 381
imp 382 10
* 1 40
s 384
= 25 385
imp 386 10
all 387
imp 388 10
* 2 385
+ 390 14
= 269 391
imp 392 10
all 393
imp 394 10
imp 395 10
imp 389 396
imp 397 10
= 32 231
imp 399 10
all 400
imp 401 10
+ 236 6
= 33 403
imp 404 10
all 405
imp 406 10
imp 407 10
imp 402 408
imp 409 10
+ 14 6
s 411
+ 412 2
* 175 40
s 414
= 413 415
imp 416 10
all 417
imp 418 10
* 2 415
+ 420 411
= 269 421
imp 422 10
all 423
imp 424 10
imp 425 10
imp 419 426
imp 427 10
imp 410 428
imp 398 429
imp 383 430
all 431
all 432
all 433
= 25 4
imp 435 10
all 436
imp 437 10
= 96 0
imp 439 10
all 440
imp 441 10
imp 379 442
imp 438 443
all 444
all 445
imp 434 446
imp 379 447
imp 364 448
all 449
all 450
all 451
all 452
all 453
all 454
s 90
+ 456 2
* 90 6
s 458
= 457 459
imp 460 10
all 461
imp 462 10
* 2 459
+ 464 90
= 14 465
imp 466 10
all 467
imp 468 10
imp 469 10
imp 463 470
imp 471 10
* 6 33
s 473
+ 474 2
s 24
* 476 0
s 477
= 475 478
imp 479 10
all 480
imp 481 10
* 2 478
+ 483 473
= 4 484
imp 485 10
all 486
imp 487 10
imp 488 10
imp 482 489
imp 490 10
imp 64 491
imp 30 492
all 493
all 494
imp 23 10
imp 495 496
imp 497 10
imp 498 10
imp 472 499
imp 500 10
imp 501 10
all 502
imp 503 10
imp 504 10
all 505
imp 506 10
imp 507 95
all 508
all 509
imp 95 510
all 511
= 91 131
imp 513 10
all 514
imp 515 10
= 25 40
imp 517 10
all 518
imp 519 10
* 6 269
s 521
+ 522 2
= 523 478
imp 524 10
all 525
imp 526 10
+ 483 521
= 4 528
imp 529 10
all 530
imp 531 10
imp 532 10
imp 527 533
imp 534 10
imp 64 535
imp 520 536
all 537
all 538
s 26
* 540 6
s 541
= 251 542
imp 543 10
all 544
imp 545 10
* 2 542
+ 547 4
= 14 548
imp 549 10
all 550
imp 551 10
imp 552 10
imp 546 553
imp 554 10
imp 555 10
imp 539 556
imp 557 10
imp 558 10
imp 472 559
imp 560 10
imp 561 10
all 562
imp 563 10
imp 564 10
all 565
imp 566 10
= 25 33
imp 568 10
all 569
imp 570 10
imp 571 536
all 572
all 573
* 245 6
s 575
= 3 576
imp 577 10
all 578
imp 579 10
* 2 576
+ 581 0
= 14 582
imp 583 10
all 584
imp 585 10
imp 586 10
imp 580 587
imp 588 10
imp 589 10
imp 574 590
imp 591 10
imp 592 10
imp 472 593
imp 594 10
imp 595 10
all 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 601 326
imp 567 602
imp 321 603
imp 516 604
all 605
all 606
all 607
all 608
all 609
= 251 576
imp 611 10
all 612
imp 613 10
+ 581 4
= 14 615
imp 616 10
all 617
imp 618 10
imp 619 10
imp 614 620
imp 621 10
imp 622 10
imp 574 623
imp 624 10
imp 625 10
imp 472 626
imp 627 10
imp 628 10
all 629
imp 630 10
imp 631 10
all 632
imp 633 10
* 6 40
s 635
+ 636 2
= 637 478
imp 638 10
all 639
imp 640 10
+ 483 635
= 4 642
imp 643 10
all 644
imp 645 10
imp 646 10
imp 641 647
imp 648 10
imp 64 649
imp 571 650
all 651
all 652
imp 653 590
imp 654 10
imp 655 10
imp 472 656
imp 657 10
imp 658 10
all 659
imp 660 10
imp 661 10
all 662
imp 663 10
imp 664 326
imp 634 665
all 666
all 667
all 668
imp 326 669
all 670
all 671
= 25 131
imp 673 10
all 674
imp 675 10
* 6 90
s 677
+ 678 2
= 679 478
imp 680 10
all 681
imp 682 10
+ 483 677
= 4 684
imp 685 10
all 686
imp 687 10
imp 688 10
imp 683 689
imp 690 10
imp 64 691
imp 676 692
all 693
all 694
* 1 6
s 696
= 457 697
imp 698 10
all 699
imp 700 10
* 2 697
+ 702 90
= 14 703
imp 704 10
all 705
imp 706 10
imp 707 10
imp 701 708
imp 709 10
imp 710 10
imp 695 711
imp 712 10
imp 713 10
imp 472 714
imp 715 10
imp 716 10
all 717
imp 718 10
imp 719 10
all 720
imp 721 10
all 722
= 25 82
imp 724 10
all 725
imp 726 10
* 6 26
s 728
+ 729 2
= 730 478
imp 731 10
all 732
imp 733 10
+ 483 728
= 4 735
imp 736 10
all 737
imp 738 10
imp 739 10
imp 734 740
imp 741 10
imp 64 742
imp 727 743
all 744
all 745
= 3 459
imp 747 10
all 748
imp 749 10
+ 464 0
= 14 751
imp 752 10
all 753
imp 754 10
imp 755 10
imp 750 756
imp 757 10
imp 758 10
imp 746 759
imp 760 10
imp 761 10
imp 472 762
imp 763 10
imp 764 10
all 765
imp 766 10
imp 767 10
all 768
imp 769 10
= 2 90
imp 770 771
all 772
all 773
= 25 90
imp 775 10
all 776
imp 777 10
* 6 131
s 779
+ 780 2
= 781 478
imp 782 10
all 783
imp 784 10
+ 483 779
= 4 786
imp 787 10
all 788
imp 789 10
imp 790 10
imp 785 791
imp 792 10
imp 64 793
imp 778 794
all 795
all 796
* 456 6
s 798
= 3 799
imp 800 10
all 801
imp 802 10
* 2 799
+ 804 0
= 14 805
imp 806 10
all 807
imp 808 10
imp 809 10
imp 803 810
imp 811 10
imp 812 10
imp 797 813
imp 814 10
imp 815 10
imp 472 816
imp 817 10
imp 818 10
all 819
imp 820 10
imp 821 10
all 822
imp 823 10
all 824
imp 825 10
imp 774 826
imp 827 10
imp 828 10
imp 723 829
imp 830 10
imp 831 10
imp 672 832
imp 833 10
imp 834 10
imp 610 835
imp 836 10
imp 837 10
imp 512 838
imp 839 10
imp 840 10
imp 455 841
imp 842 10
imp 843 10
imp 349 844
imp 845 10
imp 846 10
imp 214 847
imp 848 10
imp 849 10
imp 124 850
imp 851 10
imp 852 10
imp 122 853
imp 854 10
imp 855 10
imp 117 856
imp 857 10
imp 858 10
imp 111 859
imp 860 10
imp 861 10
imp 107 862
imp 863 10
imp 864 10
imp 81 865
imp 866 10"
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
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
+ 51 1
= 226 6
imp 227 89
all 228
imp 229 89
all 230
= 226 17
imp 232 89
all 233
imp 234 89
= 226 5
imp 236 89
all 237
imp 238 89
= 226 69
imp 240 89
all 241
imp 242 89
imp 239 243
imp 235 244
all 245
all 246
* 122 1
= 248 17
imp 249 89
all 250
imp 251 89
= 248 69
imp 253 89
all 254
imp 255 89
imp 252 256
all 257
all 258
all 259
imp 183 118
all 261
all 262
= 25 69
imp 264 89
all 265
imp 266 89
imp 239 267
all 268
all 269
= 8 122
imp 271 89
all 272
imp 273 89
= 59 17
imp 275 89
all 276
imp 277 89
imp 274 278
imp 239 279
all 280
imp 131 89
imp 281 282
imp 283 89
imp 284 89
imp 239 285
imp 286 89
imp 287 89
all 288
imp 289 89
all 290
all 291
s 122
= 7 293
imp 294 89
all 295
imp 296 89
* 293 1
+ 298 5
= 299 17
imp 300 89
all 301
imp 302 89
imp 303 89
imp 297 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
all 310
* 178 122
s 312
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 137
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
* 1 313
+ 327 5
= 137 328
imp 329 89
all 330
imp 331 89
imp 332 89
imp 317 333
imp 334 89
imp 326 335
all 336
all 337
all 338
all 339
imp 335 89
all 341
imp 342 89
all 343
all 344
all 345
imp 239 207
all 347
* 5 5
* 5 349
s 350
= 58 351
imp 352 89
all 353
imp 354 89
imp 239 355
all 356
* 122 17
* 358 59
* 158 70
= 359 360
all 361
all 362
all 363
all 364
= 226 137
imp 366 89
all 367
imp 368 89
= 8 137
imp 370 89
all 371
imp 372 89
v n5
= 59 374
imp 375 89
all 376
imp 377 89
imp 373 378
imp 239 379
all 380
= 25 122
imp 382 89
all 383
imp 384 89
= 7 17
imp 386 89
all 387
imp 388 89
* 178 374
s 390
* 391 5
* 293 374
s 393
* 394 1
s 395
= 392 396
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
imp 389 403
imp 385 404
imp 381 405
imp 369 406
all 407
all 408
all 409
all 410
s 70
* 5 412
+ 413 1
* 17 414
s 415
s 69
* 417 412
= 416 418
all 419
all 420
all 421
= 59 122
imp 423 89
all 424
imp 425 89
imp 214 426
imp 239 427
all 428
= 7 122
imp 430 89
all 431
imp 432 89
* 6 137
s 434
* 435 1
* 293 137
s 437
* 438 17
s 439
= 436 440
imp 441 89
all 442
imp 443 89
imp 433 444
all 445
imp 446 89
all 447
imp 448 89
imp 429 449
imp 235 450
all 451
all 452
s 298
+ 358 5
* 454 455
+ 17 456
* 1 455
+ 458 17
* 459 293
+ 460 5
= 457 461
all 462
all 463
all 464
all 465
= 179 438
imp 467 89
all 468
imp 469 89
* 1 438
+ 471 17
= 374 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 470 477
imp 478 89
* 438 1
= 480 5
imp 481 89
all 482
imp 483 89
+ 374 5
= 485 472
imp 486 89
all 487
imp 488 89
imp 489 89
imp 470 490
imp 491 89
imp 484 492
imp 479 493
all 494
all 495
all 496
all 497
all 498
= 226 122
imp 500 89
all 501
imp 502 89
= 59 137
imp 504 89
all 505
imp 506 89
imp 274 507
imp 239 508
all 509
= 5 472
imp 511 89
all 512
imp 513 89
imp 514 89
imp 470 515
imp 516 89
= 179 374
imp 518 89
all 519
imp 520 89
v n6
* 178 522
s 523
= 7 524
imp 525 89
all 526
imp 527 89
v n7
* 1 524
+ 530 5
= 529 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 528 536
imp 537 89
= 122 531
imp 539 89
all 540
imp 541 89
imp 542 89
imp 528 543
imp 544 89
imp 538 545
imp 521 546
all 547
all 548
imp 549 89
imp 517 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 274 555
imp 510 556
imp 503 557
all 558
all 559
all 560
all 561
imp 335 373
all 563
all 564
all 565
all 566
imp 210 389
all 568
all 569
s 137
+ 571 1
s 374
= 572 573
imp 574 89
all 575
imp 576 89
* 571 5
+ 578 122
= 579 374
* 571 1
+ 581 17
= 582 374
imp 583 214
imp 580 584
imp 577 585
all 586
all 587
all 588
all 589
all 590
all 591
= 179 293
imp 593 89
all 594
imp 595 89
+ 298 17
= 597 137
imp 598 89
all 599
imp 600 89
imp 601 89
imp 596 602
imp 603 89
= 299 137
imp 605 89
all 606
imp 607 89
imp 608 89
imp 297 609
imp 610 89
imp 611 114
imp 604 612
all 613
all 614
all 615
all 616
imp 335 326
all 618
all 619
all 620
all 621
= 7 438
imp 623 89
all 624
imp 625 89
+ 471 5
= 374 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 626 632
imp 633 89
imp 634 114
imp 479 635
all 636
all 637
all 638
all 639
all 640
= 138 5
imp 642 89
all 643
imp 644 89
* 178 137
s 646
= 7 647
imp 648 89
all 649
imp 650 89
* 1 647
+ 652 5
= 122 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 651 658
imp 659 89
imp 538 660
imp 521 661
all 662
all 663
imp 664 89
all 665
imp 666 89
imp 645 667
imp 281 668
imp 239 669
all 670
all 671
all 672
all 673
+ 293 1
s 578
= 675 676
imp 677 89
all 678
imp 679 89
* 1 676
+ 681 122
= 17 682
imp 683 89
all 684
imp 685 89
imp 686 89
imp 680 687
imp 688 89
= 179 522
imp 690 89
all 691
imp 692 89
* 178 529
s 694
= 7 695
imp 696 89
all 697
imp 698 89
v n8
* 1 695
+ 701 5
= 700 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 699 707
imp 708 89
imp 709 335
imp 693 710
all 711
all 712
imp 713 89
imp 689 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
all 722
all 723
all 724
all 725
= 48 5
imp 727 89
all 728
imp 729 89
imp 730 201
all 731
= 70 5
imp 733 89
all 734
imp 735 89
imp 202 118
imp 736 737
all 738
all 739
= 5 0
imp 741 89
imp 214 89
imp 239 743
imp 744 89
imp 278 745
imp 742 746
all 747
all 748
imp 214 742
imp 239 750
all 751
all 752
= 1 1
all 754
* 51 137
s 756
= 226 757
imp 758 89
all 759
imp 760 89
* 1 757
+ 762 0
= 374 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 761 768
imp 769 89
= 675 522
imp 771 89
all 772
imp 773 89
* 293 529
s 775
= 179 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 17
= 700 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
s 293
* 790 529
s 791
= 7 792
imp 793 89
all 794
imp 795 89
* 1 792
+ 797 5
= 700 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 796 803
imp 804 89
+ 17 374
= 8 806
imp 807 89
all 808
imp 809 89
imp 805 810
imp 789 811
imp 774 812
all 813
all 814
all 815
= 8 358
imp 817 89
all 818
imp 819 89
imp 816 820
imp 634 821
imp 770 822
all 823
all 824
all 825
all 826
all 827
* 51 522
s 829
= 226 830
imp 831 89
all 832
imp 833 89
* 1 830
+ 835 0
= 529 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 834 841
imp 842 89
* 293 522
s 844
= 179 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 17
= 529 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
+ 573 1
= 859 700
imp 860 89
all 861
imp 862 89
v n11
* 573 864
s 865
= 572 866
imp 867 89
all 868
imp 869 89
v n12
* 1 866
+ 872 137
= 871 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 870 878
imp 879 89
v n9
* 573 881
s 882
= 675 883
imp 884 89
all 885
imp 886 89
v n10
* 1 883
+ 889 122
= 888 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 887 895
imp 896 89
s 573
* 898 864
s 899
= 179 900
imp 901 89
all 902
imp 903 89
* 1 900
+ 905 17
= 871 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 904 911
imp 912 89
* 898 881
s 914
= 7 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 5
= 888 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
imp 142 118
imp 928 929
imp 913 930
imp 897 931
imp 880 932
imp 863 933
all 934
all 935
all 936
all 937
all 938
imp 939 118
imp 634 940
imp 858 941
imp 770 942
imp 843 943
all 944
all 945
all 946
all 947
all 948
all 949
all 950
* 51 374
s 952
= 226 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 0
= 522 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
= 7 391
imp 967 89
all 968
imp 969 89
* 1 391
+ 971 5
= 522 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
= 675 374
imp 980 89
all 981
imp 982 89
* 293 700
s 984
= 179 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 17
= 881 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
= 7 845
imp 999 89
all 1000
imp 1001 89
+ 850 5
= 529 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1002 1008
imp 1009 89
s 18
+ 1011 1
* 790 700
s 1013
= 1012 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 18
= 881 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
imp 1010 1027
imp 998 1028
imp 983 1029
all 1030
all 1031
all 1032
= 179 137
imp 1034 89
all 1035
imp 1036 89
imp 979 274
imp 1037 1038
all 1039
all 1040
imp 1033 1041
imp 979 1042
imp 966 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
s 51
+ 1051 1
* 51 5
s 1053
= 1052 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 51
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
= 179 0
imp 1068 89
all 1069
imp 1070 89
* 5 522
s 1072
+ 1073 1
s 178
* 1075 122
s 1076
= 1074 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 1072
= 137 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
imp 335 1090
imp 1071 1091
all 1092
all 1093
= 675 1054
imp 1095 89
all 1096
imp 1097 89
+ 1059 122
= 17 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1098 1104
imp 1105 89
imp 1106 89
imp 1094 1107
imp 1108 89
imp 1109 89
imp 1067 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
= 1 51
imp 1118 1119
all 1120
all 1121
s 522
= 179 1123
imp 1124 89
all 1125
imp 1126 89
* 5 529
s 1128
+ 1129 1
= 1130 1077
imp 1131 89
all 1132
imp 1133 89
+ 1082 1128
= 137 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1134 1140
imp 1141 89
imp 335 1142
imp 1127 1143
all 1144
all 1145
s 571
* 1147 5
s 1148
= 675 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 122
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
imp 1162 89
imp 1146 1163
imp 1164 89
imp 1165 89
imp 1067 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
= 179 529
imp 1175 89
all 1176
imp 1177 89
* 5 700
s 1179
+ 1180 1
= 1181 1077
imp 1182 89
all 1183
imp 1184 89
+ 1082 1179
= 137 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1185 1191
imp 1192 89
imp 335 1193
imp 1178 1194
all 1195
all 1196
* 573 5
s 1198
= 675 1199
imp 1200 89
all 1201
imp 1202 89
* 1 1199
+ 1204 122
= 17 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1203 1210
imp 1211 89
imp 1212 89
imp 1197 1213
imp 1214 89
imp 1215 89
imp 1067 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
* 1 122
= 5 1225
imp 1226 89
imp 1224 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1174 1232
all 1233
all 1234
all 1235
imp 693 1143
all 1237
all 1238
imp 689 89
imp 1239 1240
imp 1241 89
imp 1242 89
imp 1067 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 239
all 1252
all 1253
imp 239 1254
all 1255
* 5 374
s 1257
+ 1258 1
= 1259 1077
imp 1260 89
all 1261
imp 1262 89
+ 1082 1257
= 137 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1263 1269
imp 1270 89
imp 335 1271
imp 1071 1272
all 1273
all 1274
imp 1067 89
imp 1275 1276
imp 1277 89
imp 1278 89
imp 1067 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
all 1287
* 178 700
s 1289
= 7 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 5
= 881 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
imp 1303 538
imp 521 1304
all 1305
all 1306
= 179 122
imp 1308 89
all 1309
imp 1310 89
= 374 653
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 651 1316
imp 1317 89
imp 1318 538
imp 1311 1319
imp 1307 1320
all 1321
all 1322
all 1323
all 1324
all 1325
all 1326
all 1327
* 122 374
s 1329
+ 1330 1
= 1331 1149
imp 1332 89
all 1333
imp 1334 89
+ 1154 1329
= 17 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1335 1341
imp 1342 89
imp 1343 89
imp 1146 1344
imp 1345 89
imp 1346 89
imp 1067 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1251 1355
all 1356
all 1357
all 1358
imp 1251 89
all 1360
imp 1361 89
all 1362
all 1363
= 572 1199
imp 1365 89
all 1366
imp 1367 89
+ 1204 137
= 17 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1368 1374
imp 1375 89
imp 1376 89
imp 1197 1377
imp 1378 89
imp 1379 89
imp 1067 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1224 114
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
* 5 881
s 1395
+ 1396 1
= 1397 1077
imp 1398 89
all 1399
imp 1400 89
+ 1082 1395
= 137 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 335 1409
imp 693 1410
all 1411
all 1412
imp 1413 1240
imp 1414 89
imp 1415 89
imp 1067 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
+ 700 522
= 179 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 1410
all 1430
all 1431
* 374 122
s 1433
+ 1434 1
+ 522 137
s 1436
* 1437 5
s 1438
= 1435 1439
imp 1440 89
all 1441
imp 1442 89
* 1 1439
+ 1444 1433
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1443 1450
imp 1451 89
imp 1452 89
imp 1432 1453
imp 1454 89
imp 1455 89
imp 1067 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1424 1464
all 1465
all 1466
imp 1251 1467
all 1468
all 1469
all 1470
= 179 700
imp 1472 89
all 1473
imp 1474 89
imp 1475 1410
all 1476
all 1477
* 1123 5
s 1479
= 572 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 137
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
imp 1493 89
imp 1478 1494
imp 1495 89
imp 1496 89
imp 1067 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1178 1410
all 1506
all 1507
imp 1508 1213
imp 1509 89
imp 1510 89
imp 1067 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 736
imp 1505 1520
imp 142 1521
all 1522
all 1523
all 1524
all 1525
all 1526
= 226 374
imp 1528 89
all 1529
imp 1530 89
imp 1519 118
imp 1505 1532
imp 142 1533
imp 1531 1534
all 1535
all 1536
all 1537
all 1538
all 1539
imp 1508 1377
imp 1541 89
imp 1542 89
imp 1067 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1224 118
imp 1551 1552
all 1553
all 1554
all 1555
imp 118 1556
all 1557
all 1558
* 5 51
s 1560
+ 1561 1
= 1562 1077
imp 1563 89
all 1564
imp 1565 89
+ 1082 1560
= 137 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1566 1572
imp 1573 89
imp 335 1574
imp 521 1575
all 1576
all 1577
* 293 5
s 1579
= 1052 1580
imp 1581 89
all 1582
imp 1583 89
* 1 1580
+ 1585 51
= 17 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1584 1591
imp 1592 89
imp 1593 89
imp 1578 1594
imp 1595 89
imp 1596 89
imp 1067 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
all 1605
= 179 51
imp 1607 89
all 1608
imp 1609 89
imp 1610 1272
all 1611
all 1612
* 1051 5
s 1614
= 675 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 122
= 17 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
imp 1628 89
imp 1613 1629
imp 1630 89
imp 1631 89
imp 1067 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
all 1640
imp 1641 89
imp 1122 1642
imp 1643 89
imp 1644 89
imp 1606 1645
imp 1646 89
imp 1647 89
imp 1559 1648
imp 1649 89
imp 1650 89
imp 1540 1651
imp 1652 89
imp 1653 89
imp 1256 1654
imp 1655 89
imp 1656 89
imp 1050 1657
imp 1658 89
imp 1659 89
imp 951 1660
imp 1661 89
imp 1662 89
imp 828 1663
imp 1664 89
imp 1665 89
imp 755 1666
imp 1667 89
imp 1668 89
imp 93 1669
imp 1670 89
imp 1671 89
imp 98 1672
imp 1673 89
imp 1674 89
imp 753 1675
imp 1676 89
imp 1677 89
imp 749 1678
imp 1679 89
hyp
mp 726 1681 1681
mp 749 1681 1681
mp 753 1681 1681
mp 98 1681 1681
mp 93 1681 1681
mp 755 1681 1681
mp 828 1681 1681
mp 951 1681 1681
mp 1050 1681 1681
mp 1256 1681 1681
mp 1540 1681 1681
mp 1559 1681 1681
mp 1606 1681 1681
mp 1122 1681 1681
mp 1641 1695 1681
intro 1696
mp 1644 1694 1697
intro 1698
mp 1647 1693 1699
intro 1700
mp 1650 1692 1701
intro 1702
mp 1653 1691 1703
intro 1704
mp 1656 1690 1705
intro 1706
mp 1659 1689 1707
intro 1708
mp 1662 1688 1709
intro 1710
mp 1665 1687 1711
intro 1712
mp 1668 1686 1713
intro 1714
mp 1671 1685 1715
intro 1716
mp 1674 1684 1717
intro 1718
mp 1677 1683 1719
intro 1720
mp 1680 1682 1721
intro 1722
intro 1723
imp 1610 1091
all 1725
all 1726
imp 1727 1629
imp 1728 89
imp 1729 89
imp 1067 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
spec 56 1 1681
* 122 137
s 1740
+ 1741 1
= 1742 1615
imp 1743 89
all 1744
imp 1745 89
+ 1620 1740
= 17 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1746 1752
imp 1753 89
imp 1754 89
imp 1727 1755
imp 1756 89
imp 1757 89
imp 1067 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1118 1766
spec 1358 1 1681
spec 1357 0 1768
spec 1767 51 1769
spec 1287 1 1681
mp 1287 1770 1771
subst 1738 55 1 1739 1772
gen 1773
mp 1641 1724 1774
intro 1775
= 179 573
imp 1777 89
all 1778
imp 1779 89
imp 1780 1575
all 1781
all 1782
* 790 5
s 1784
= 1052 1785
imp 1786 89
all 1787
imp 1788 89
* 1 1785
+ 1790 51
= 17 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1789 1796
imp 1797 89
imp 1798 89
imp 1783 1799
imp 1800 89
imp 1801 89
imp 1067 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1605 1810
all 1811
imp 1071 1575
all 1813
all 1814
imp 1815 1276
imp 1816 89
imp 1817 89
imp 1067 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
ind 1605
spec 1287 51 1681
mp 1826 1827 1828
imp 1127 1575
all 1830
all 1831
imp 1832 1163
imp 1833 89
imp 1834 89
imp 1067 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
* 51 51
spec 56 51 1681
imp 693 1575
all 1846
all 1847
imp 1848 1240
imp 1849 89
imp 1850 89
imp 1067 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
* 122 51
s 1860
+ 1861 1
= 1862 1149
imp 1863 89
all 1864
imp 1865 89
+ 1154 1860
= 17 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1866 1872
imp 1873 89
imp 1874 89
imp 1832 1875
imp 1876 89
imp 1877 89
imp 1067 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1859 1886
all 1887
spec 1358 51 1681
spec 1888 1 1889
spec 1887 51 1890
mp 1605 1891 1681
subst 1843 1844 51 1845 1892
intro 1893
gen 1894
mp 1812 1829 1895
mp 1606 1776 1896
intro 1897
s 529
= 179 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 1410
all 1904
all 1905
* 898 5
s 1907
= 572 1908
imp 1909 89
all 1910
imp 1911 89
* 1 1908
+ 1913 137
= 17 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1912 1919
imp 1920 89
imp 1921 89
imp 1906 1922
imp 1923 89
imp 1924 89
imp 1067 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1903 1194
all 1934
all 1935
= 675 1908
imp 1937 89
all 1938
imp 1939 89
+ 1913 122
= 17 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1940 1946
imp 1947 89
imp 1948 89
imp 1936 1949
imp 1950 89
imp 1951 89
imp 1067 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 118
imp 1933 1961
all 1962
all 1963
imp 1555 1964
all 1965
imp 1071 1194
all 1967
all 1968
= 572 1054
imp 1970 89
all 1971
imp 1972 89
+ 1059 137
= 17 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1973 1979
imp 1980 89
imp 1981 89
imp 1969 1982
imp 1983 89
imp 1984 89
imp 1067 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1071 1143
all 1994
all 1995
imp 1996 1107
imp 1997 89
imp 1998 89
imp 1067 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 118
imp 1993 2008
all 2009
all 2010
ind 1555
= 17 1
imp 2013 131
spec 120 5 1681
spec 2014 1 2015
= 1 5
= 1 17
imp 1071 1410
all 2019
all 2020
imp 2021 1107
imp 2022 89
imp 2023 89
imp 1067 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 1119
spec 1121 122 1681
spec 2033 5 2034
mp 1993 2035 1681
refl 5
law 2037
subst 2018 5 51 2036 2038
= 51 1
imp 1969 1107
imp 2041 89
imp 2042 89
imp 1067 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 1119
spec 1121 17 1681
spec 2052 1 2053
mp 2007 2054 1681
refl 1
law 2056
subst 2017 1 51 2055 2057
refl 51
law 2059
subst 2040 51 1 2058 2060
subst 2017 51 5 2039 2061
mp 114 2016 2062
intro 2063
intro 2064
gen 2065
gen 2066
mp 2011 2012 2067
* 5 888
s 2069
+ 2070 1
= 2071 1077
imp 2072 89
all 2073
imp 2074 89
+ 1082 2069
= 137 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 335 2083
imp 1475 2084
all 2085
all 2086
= 675 1480
imp 2088 89
all 2089
imp 2090 89
+ 1485 122
= 17 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 2099 89
imp 2087 2100
imp 2101 89
imp 2102 89
imp 1067 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
* 1 374
= 17 2112
imp 2113 89
imp 2111 2114
imp 2115 89
imp 2116 89
all 2117
s 700
= 179 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 2084
all 2124
all 2125
s 1123
* 2127 5
s 2128
= 675 2129
imp 2130 89
all 2131
imp 2132 89
* 1 2129
+ 2134 122
= 17 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2133 2140
imp 2141 89
imp 2142 89
imp 2126 2143
imp 2144 89
imp 2145 89
imp 1067 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
= 179 881
imp 2155 89
all 2156
imp 2157 89
* 5 864
s 2159
+ 2160 1
= 2161 1077
imp 2162 89
all 2163
imp 2164 89
+ 1082 2159
= 137 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2165 2171
imp 2172 89
imp 335 2173
imp 2158 2174
all 2175
all 2176
* 1899 5
s 2178
= 675 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 122
= 17 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
imp 2192 89
imp 2177 2193
imp 2194 89
imp 2195 89
imp 1067 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
* 1 522
= 5 2205
imp 2206 89
imp 2204 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2154 2212
imp 1127 2174
all 2214
all 2215
imp 2216 1163
imp 2217 89
imp 2218 89
imp 1067 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
* 5 871
s 2228
+ 2229 1
= 2230 1077
imp 2231 89
all 2232
imp 2233 89
+ 1082 2228
= 137 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2234 2240
imp 2241 89
imp 335 2242
imp 1178 2243
all 2244
all 2245
imp 2246 1213
imp 2247 89
imp 2248 89
imp 1067 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
* 1 529
= 5 2258
imp 2259 89
imp 2257 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2227 2265
all 2266
spec 1235 137 1681
spec 2267 17 2268
spec 2213 5 2269
mp 1933 2270 1681
imp 2158 2084
all 2272
all 2273
imp 2274 2193
imp 2275 89
imp 2276 89
imp 1067 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 2114
imp 2286 89
imp 2287 89
all 2288
imp 2123 1410
all 2290
all 2291
= 572 2129
imp 2293 89
all 2294
imp 2295 89
+ 2134 137
= 17 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2296 2302
imp 2303 89
imp 2304 89
imp 2292 2305
imp 2306 89
imp 2307 89
imp 1067 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
s 881
= 179 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 2084
all 2322
all 2323
s 1899
* 2325 5
s 2326
= 675 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 122
= 17 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
imp 2340 89
imp 2324 2341
imp 2342 89
imp 2343 89
imp 1067 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
= 179 888
imp 2353 89
all 2354
imp 2355 89
imp 2356 2174
all 2357
all 2358
* 2119 5
s 2360
= 675 2361
imp 2362 89
all 2363
imp 2364 89
* 1 2361
+ 2366 122
= 17 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2365 2372
imp 2373 89
imp 2374 89
imp 2359 2375
imp 2376 89
imp 2377 89
imp 1067 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 2207
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2352 2391
spec 2267 122 2268
spec 2392 5 2393
mp 2316 2394 1681
* 17 529
+ 2396 1
= 2397 122
imp 2398 89
all 2399
imp 2400 89
= 138 2396
imp 2402 89
all 2403
imp 2404 89
+ 374 1
* 122 700
= 2406 2407
imp 2408 89
all 2409
imp 2410 89
+ 2407 1
= 2412 5
imp 2413 89
all 2414
imp 2415 89
= 2406 5
imp 2417 89
all 2418
imp 2419 89
imp 2416 2420
imp 2411 2421
+ 522 1
= 2423 17
imp 2424 89
all 2425
imp 2426 89
= 2423 5
imp 2428 89
all 2429
imp 2430 89
imp 118 2431
imp 2427 2432
all 2433
spec 135 122 1681
spec 2434 1072 2435
spec 2422 17 2436
= 122 1072
= 137 1
imp 2439 2420
spec 120 122 1681
spec 2440 1072 2441
mp 2438 2442 1681
mp 2405 2437 2443
+ 1072 1
= 2445 122
imp 2446 89
all 2447
imp 2448 89
= 2397 1072
imp 2450 89
all 2451
imp 2452 89
= 2412 2396
imp 2454 89
all 2455
imp 2456 89
= 2397 5
imp 2458 89
all 2459
imp 2460 89
imp 2461 2416
imp 2457 2462
* 137 881
+ 2464 1
= 2465 17
imp 2466 89
all 2467
imp 2468 89
= 2465 5
imp 2470 89
all 2471
imp 2472 89
imp 118 2473
imp 2469 2474
all 2475
spec 135 1072 1681
spec 2476 2112 2477
spec 2463 17 2478
+ 529 1
= 2480 522
imp 2481 89
all 2482
imp 2483 89
+ 700 1
= 2485 5
imp 2486 89
all 2487
imp 2488 89
= 2412 69
imp 2490 89
all 2491
imp 2492 89
imp 2489 2493
imp 127 2494
= 2406 122
imp 2496 89
all 2497
imp 2498 89
* 374 17
+ 2500 1
= 2501 158
imp 2502 89
all 2503
imp 2504 89
imp 118 2505
imp 2499 2506
all 2507
all 2508
spec 167 5 1681
spec 2509 1 2510
spec 165 522 2511
spec 2495 374 2512
= 572 2179
imp 2514 89
all 2515
imp 2516 89
+ 2184 137
= 17 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2517 2523
imp 2524 89
imp 2525 89
imp 2177 2526
imp 2527 89
imp 2528 89
imp 1067 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2356 2243
all 2538
all 2539
= 859 2361
imp 2541 89
all 2542
imp 2543 89
+ 2366 374
= 17 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2544 2550
imp 2551 89
imp 2552 89
imp 2540 2553
imp 2554 89
imp 2555 89
imp 1067 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2386 131
imp 2564 2565
= 179 864
imp 2567 89
all 2568
imp 2569 89
v n13
* 5 2571
s 2572
+ 2573 1
= 2574 1077
imp 2575 89
all 2576
imp 2577 89
+ 1082 2572
= 137 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2578 2584
imp 2585 89
imp 335 2586
imp 2570 2587
all 2588
all 2589
* 2317 5
s 2591
= 572 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 137
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
imp 2605 89
imp 2590 2606
imp 2607 89
imp 2608 89
imp 1067 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2570 2243
all 2618
all 2619
= 675 2592
imp 2621 89
all 2622
imp 2623 89
+ 2597 122
= 17 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 2632 89
imp 2620 2633
imp 2634 89
imp 2635 89
imp 1067 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 118
imp 2617 2645
all 2646
spec 2647 5 1681
spec 2566 1 2648
mp 2537 2649 1681
mp 2285 2650 1681
mp 118 2513 2651
mp 2484 2652 1681
mp 2453 2479 2653
= 2112 17
= 1072 1
imp 2656 2461
spec 120 2112 1681
spec 2657 17 2658
= 1 122
refl 17
law 2661
subst 2660 17 2112 1681 2662
mp 2655 2659 2663
mp 2449 2654 2664
mp 2401 2444 2665
intro 2666
mp 2113 1681 1681
intro 2668
intro 2669
mp 2286 1681 2670
intro 2671
dne 2672
mp 2113 2667 2673
intro 2674
mp 2285 1681 1681
intro 2676
intro 2677
mp 2286 1681 2678
intro 2679
dne 2680
mp 2285 2675 2681
intro 2682
mp 2287 2683 1681
mp 142 1681 2684
intro 2685
gen 2686
mp 2289 2395 2687
intro 2688
dne 2689
intro 2690
mp 2115 1681 2670
intro 2692
dne 2693
mp 2113 2691 2694
intro 2695
mp 2111 1681 1681
intro 2697
intro 2698
mp 2115 1681 2699
intro 2700
dne 2701
mp 2111 2696 2702
intro 2703
mp 2116 2704 1681
mp 127 1681 2705
intro 2706
gen 2707
mp 2118 2271 2708
intro 2709
dne 2710
intro 2711
intro 2712
gen 2713
gen 2714
intro 2715
gen 2716
mp 1966 2068 2717
intro 2718
gen 2719
gen 2720
mp 1559 1898 2721
intro 2722
= 248 5
imp 2724 89
all 2725
imp 2726 89
imp 202 131
imp 2727 2728
spec 739 5 1681
spec 2729 1 2730
= 2406 137
imp 2732 89
all 2733
imp 2734 89
= 859 2179
imp 2736 89
all 2737
imp 2738 89
+ 2184 374
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2739 2745
imp 2746 89
imp 2747 89
imp 2274 2748
imp 2749 89
imp 2750 89
imp 1067 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2111 2727
imp 2759 2760
imp 2735 2761
= 2423 374
imp 2763 89
all 2764
imp 2765 89
= 572 2361
imp 2767 89
all 2768
imp 2769 89
+ 2366 137
= 17 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2770 2776
imp 2777 89
imp 2778 89
imp 2359 2779
imp 2780 89
imp 2781 89
imp 1067 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2204 736
imp 2790 2791
imp 2766 2792
all 2793
= 2480 122
imp 2795 89
all 2796
imp 2797 89
imp 2620 2606
imp 2799 89
imp 2800 89
imp 1067 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2257 736
imp 2809 2810
imp 2798 2811
all 2812
all 2813
imp 1475 2587
all 2815
all 2816
imp 2817 1494
imp 2818 89
imp 2819 89
imp 1067 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 1178 2587
all 2829
all 2830
imp 2831 1213
imp 2832 89
imp 2833 89
imp 1067 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 736
imp 2828 2843
imp 142 2844
all 2845
all 2846
all 2847
spec 1526 137 1681
spec 2848 122 2849
spec 2814 17 2850
spec 2794 5 2851
spec 2762 1 2852
mp 142 2853 1681
mp 1505 2854 1681
mp 1519 2855 1681
mp 736 2731 2856
= 0 1
imp 2858 89
imp 239 2859
spec 199 0 1681
spec 2860 1 2861
imp 2111 239
imp 693 2174
all 2864
all 2865
imp 2866 1240
imp 2867 89
imp 2868 89
imp 1067 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 239
all 2878
spec 1255 137 1681
mp 1531 2880 1681
spec 2879 17 2881
spec 2863 1 2882
mp 1519 2883 1681
mp 239 2862 2884
subst 2017 1 0 1681 2057
mp 2858 2885 2886
intro 2887
mp 202 2857 2888
intro 2889
intro 2890
intro 2891
intro 2892
gen 2893
gen 2894
gen 2895
gen 2896
gen 2897
mp 1540 2723 2898
intro 2899
imp 2877 89
all 2901
imp 693 2243
all 2903
all 2904
imp 2905 1240
imp 2906 89
imp 2907 89
imp 1067 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
spec 1363 374 1681
spec 2919 1 2920
* 137 1
= 2922 122
imp 2923 89
all 2924
imp 2925 89
* 374 1
= 2927 5
imp 2928 89
all 2929
imp 2930 89
imp 2177 2748
imp 2932 89
imp 2933 89
imp 1067 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
* 522 122
s 2943
+ 2944 1
= 2945 2179
imp 2946 89
all 2947
imp 2948 89
+ 2184 2943
= 17 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 89
imp 2177 2958
imp 2959 89
imp 2960 89
imp 1067 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 529 137
s 2970
+ 2971 1
= 2972 2361
imp 2973 89
all 2974
imp 2975 89
+ 2366 2970
= 17 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2976 2982
imp 2983 89
imp 2984 89
imp 2540 2985
imp 2986 89
imp 2987 89
imp 1067 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2540 2375
imp 2997 89
imp 2998 89
imp 1067 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
* 137 5
= 3008 1
imp 3007 3009
imp 2996 3010
imp 2590 2633
imp 3012 89
imp 3013 89
imp 1067 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 114
imp 2617 3023
all 3024
v n14
* 5 3026
s 3027
+ 3028 1
= 3029 1077
imp 3030 89
all 3031
imp 3032 89
+ 1082 3027
= 137 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3033 3039
imp 3040 89
imp 335 3041
imp 1178 3042
all 3043
all 3044
imp 3045 1377
imp 3046 89
imp 3047 89
imp 1067 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3045 1213
imp 3057 89
imp 3058 89
imp 1067 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 114
imp 3056 3068
all 3069
all 3070
spec 1393 522 1681
spec 3071 137 3072
spec 3025 248 3073
spec 3011 17 3074
imp 521 2243
all 3076
all 3077
= 2972 1580
imp 3079 89
all 3080
imp 3081 89
+ 1585 2970
= 17 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3082 3088
imp 3089 89
imp 3090 89
imp 3078 3091
imp 3092 89
imp 3093 89
imp 1067 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
+ 864 529
= 179 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 2243
all 3108
all 3109
* 529 122
s 3111
+ 3112 1
+ 881 374
s 3114
* 3115 5
s 3116
= 3113 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 3111
= 17 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
imp 3130 89
imp 3110 3131
imp 3132 89
imp 3133 89
imp 1067 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 2257 3142
imp 693 2587
all 3144
all 3145
imp 3146 1240
imp 3147 89
imp 3148 89
imp 1067 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
+ 871 522
= 179 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 2587
all 3163
all 3164
* 700 122
s 3166
+ 3167 1
+ 888 137
s 3169
* 3170 5
s 3171
= 3168 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 3166
= 17 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
imp 3185 89
imp 3165 3186
imp 3187 89
imp 3188 89
imp 1067 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3157 3197
all 3198
+ 1123 1
= 3200 2361
imp 3201 89
all 3202
imp 3203 89
+ 2366 522
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3212 89
imp 2359 3213
imp 3214 89
imp 3215 89
imp 1067 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 693 3042
all 3225
all 3226
imp 3227 1240
imp 3228 89
imp 3229 89
imp 1067 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
+ 2571 522
= 179 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 3042
all 3244
all 3245
+ 864 137
s 3247
* 3248 5
s 3249
= 1435 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 1433
= 17 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
imp 3263 89
imp 3246 3264
imp 3265 89
imp 3266 89
imp 1067 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3238 3275
all 3276
all 3277
imp 2644 3278
v n15
* 5 3280
s 3281
+ 3282 1
= 3283 1077
imp 3284 89
all 3285
imp 3286 89
+ 1082 3281
= 137 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3287 3293
imp 3294 89
imp 335 3295
imp 693 3296
all 3297
all 3298
imp 3299 1240
imp 3300 89
imp 3301 89
imp 1067 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 1429 3296
all 3311
all 3312
imp 3313 1453
imp 3314 89
imp 3315 89
imp 1067 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3310 3324
all 3325
all 3326
imp 3157 3327
all 3328
spec 1470 522 1681
spec 3329 374 3330
spec 3279 122 3331
mp 3224 3332 1681
spec 3199 5 3333
spec 3143 1 3334
mp 2877 3335 1681
subst 3102 485 137 1681 3336
mp 2969 3075 3337
mp 2942 3338 1681
= 248 248
= 2922 3008
imp 3341 89
spec 3342 1 1681
refl 248
law 3344
mp 3340 3343 3345
intro 3346
subst 2931 248 17 3339 3347
mp 2926 1681 3348
intro 3349
gen 3350
mp 2902 2921 3351
intro 3352
dne 3353
mp 252 1681 3354
intro 3355
gen 3356
mp 141 1681 3357
intro 3358
dne 3359
intro 3360
intro 3361
intro 3362
gen 3363
gen 3364
gen 3365
gen 3366
gen 3367
mp 1527 2900 3368
intro 3369
imp 1127 1410
all 3371
all 3372
imp 3373 1163
imp 3374 89
imp 3375 89
imp 1067 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
+ 700 1123
= 179 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 1410
all 3390
all 3391
+ 522 571
s 3393
* 3394 5
s 3395
= 1435 3396
imp 3397 89
all 3398
imp 3399 89
* 1 3396
+ 3401 1433
= 17 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3400 3407
imp 3408 89
imp 3409 89
imp 3392 3410
imp 3411 89
imp 3412 89
imp 1067 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3384 3421
all 3422
imp 1466 3423
all 3424
+ 529 0
= 179 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 1194
all 3431
all 3432
* 137 122
s 3434
+ 3435 1
+ 374 0
s 3437
* 3438 5
s 3439
= 3436 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 3434
= 17 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
imp 3453 89
imp 3433 3454
imp 3455 89
imp 3456 89
imp 1067 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 2051 3465
all 3466
ind 1466
+ 700 0
= 179 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 1410
all 3474
all 3475
+ 522 0
s 3477
* 3478 5
s 3479
= 675 3480
imp 3481 89
all 3482
imp 3483 89
* 1 3480
+ 3485 122
= 17 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3484 3491
imp 3492 89
imp 3493 89
imp 3476 3494
imp 3495 89
imp 3496 89
imp 1067 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
= 1 69
= 70 17
spec 2033 1 2034
mp 2051 3508 1681
subst 2017 1 51 3509 2057
spec 53 5 1681
subst 3507 51 1 3510 3511
refl 59
law 3513
subst 3506 59 5 3512 3514
imp 521 1410
all 3516
all 3517
= 859 1580
imp 3519 89
all 3520
imp 3521 89
+ 1585 374
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3522 3528
imp 3529 89
imp 3530 89
imp 3518 3531
imp 3532 89
imp 3533 89
imp 1067 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
+ 17 0
+ 122 0
= 1 3544
add0 17
law 3546
refl 3543
law 3548
subst 3545 3543 17 3547 3549
subst 3542 17 3543 3550 1681
subst 3505 5 59 3515 3551
intro 3552
gen 3553
mp 3467 3468 3554
imp 1178 2084
all 3556
all 3557
imp 3558 1213
imp 3559 89
imp 3560 89
imp 1067 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
= 5 2112
imp 3570 89
imp 3569 3571
imp 3572 89
imp 3573 89
all 3574
imp 1903 2084
all 3576
all 3577
imp 3578 1949
imp 3579 89
imp 3580 89
imp 1067 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 1475 2174
all 3590
all 3591
imp 3592 2100
imp 3593 89
imp 3594 89
imp 1067 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 2207
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3589 3608
spec 2267 5 2268
spec 3609 1 3610
mp 3384 3611 1681
+ 881 1899
= 179 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 2084
all 3618
all 3619
* 522 137
s 3621
+ 3622 1
+ 529 573
s 3624
* 3625 5
s 3626
= 3623 3627
imp 3628 89
all 3629
imp 3630 89
* 1 3627
+ 3632 3621
= 17 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3631 3638
imp 3639 89
imp 3640 89
imp 3620 3641
imp 3642 89
imp 3643 89
imp 1067 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
+ 888 2119
= 179 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 2174
all 3658
all 3659
s 3385
* 3661 5
s 3662
= 675 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 122
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
imp 3676 89
imp 3660 3677
imp 3678 89
imp 3679 89
imp 1067 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
* 248 374
* 3008 522
= 3690 1
* 122 2112
* 137 1072
= 3693 2922
subst 2018 5 2112 1681 2038
refl 3692
law 3696
subst 3694 2112 5 3695 3697
* 1 1329
= 1 3693
= 3693 1
* 1225 374
* 5 137
* 3703 1
* 5 2922
= 3704 3705
spec 86 1 1681
spec 85 122 3707
spec 3706 374 3708
= 3690 2205
* 1 137
= 2922 3711
spec 66 122 1681
spec 3712 1 3713
refl 3689
law 3715
subst 3710 248 1225 3714 3716
= 1 3690
* 3008 1
* 137 59
= 3719 3720
* 374 5
* 3722 1
* 374 59
= 3723 3724
all 3725
spec 86 122 1681
spec 3726 1 3727
spec 3721 374 3728
subst 3718 3689 3692 3729 3716
subst 3701 3689 3702 3717 3730
subst 3701 3702 3699 3709 3731
subst 3700 3692 3699 3732 3697
subst 3691 3702 3699 3709 3717
subst 3691 3699 3692 3733 3734
subst 3691 3692 158 3698 3735
imp 521 2174
all 3737
all 3738
* 2970 881
s 3740
+ 3741 1
= 3742 1580
imp 3743 89
all 3744
imp 3745 89
+ 1585 3740
= 17 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3746 3752
imp 3753 89
imp 3754 89
imp 3739 3755
imp 3756 89
imp 3757 89
imp 1067 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
s 143
+ 137 178
+ 374 122
s 3769
= 3770 1
+ 17 137
+ 51 3772
+ 374 293
= 1 3774
= 3774 1
+ 51 17
+ 137 3777
+ 51 122
+ 374 3779
= 3780 1
+ 51 143
+ 51 3769
= 3783 226
+ 1 374
= 2406 3785
spec 15 137 1681
spec 3786 17 3787
refl 3782
law 3789
subst 3784 143 3772 3788 3790
+ 374 226
+ 51 2406
= 3792 3793
+ 522 8
+ 5 2423
= 3795 3796
all 3797
spec 34 137 1681
spec 3798 51 3799
spec 3794 17 3800
subst 3781 3782 3773 3791 3801
= 3774 2406
= 293 1
+ 17 51
+ 1 122
= 123 3806
spec 15 17 1681
spec 3807 51 3808
+ 122 51
= 1 3810
= 3810 1
s 3543
s 3544
= 3814 203
refl 3813
law 3816
subst 3815 3543 17 3547 3817
addS 17 0
law 3819
subst 3812 3813 178 3818 3820
refl 3805
law 3822
subst 3811 3805 178 3821 3823
subst 3804 3805 3777 3809 3824
refl 3768
law 3826
subst 3803 178 3777 3825 3827
subst 3776 3778 3773 3802 3828
subst 3775 3768 3773 3829 3827
+ 3772 51
+ 122 374
+ 3832 51
= 3833 1
+ 51 137
+ 17 3835
+ 122 226
+ 51 123
= 3837 3838
+ 137 8
+ 5 138
= 3840 3841
all 3842
spec 34 17 1681
spec 3843 51 3844
spec 3839 137 3845
+ 137 51
+ 17 3847
+ 374 51
+ 122 3849
= 3850 123
spec 3786 51 3787
refl 3848
law 3853
subst 3851 3847 3835 3852 3854
+ 3832 1
+ 122 2406
= 3856 3857
+ 137 5
+ 3859 1
= 3860 3840
all 3861
spec 23 17 1681
spec 3862 137 3863
spec 3858 51 3864
subst 3834 3848 3836 3855 3865
subst 3834 3836 3773 3846 3866
s 3772
= 1 3833
+ 3772 0
s 3870
+ 3832 0
s 3872
= 3873 203
add0 3772
law 3875
refl 3871
law 3877
subst 3874 3870 3772 3876 3878
addS 3772 0
law 3880
subst 3834 3871 3868 3879 3881
refl 3831
law 3883
subst 3869 3831 3868 3882 3884
= 3770 203
refl 3767
law 3887
subst 3886 143 3772 3788 3888
subst 3771 3868 3831 3885 3889
subst 3771 3831 3773 3867 3890
subst 3771 3773 3768 3830 3891
+ 881 529
= 179 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 2084
all 3898
all 3899
+ 529 374
s 3901
* 3902 5
s 3903
= 2945 3904
imp 3905 89
all 3906
imp 3907 89
* 1 3904
+ 3909 2943
= 17 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3908 3915
imp 3916 89
imp 3917 89
imp 3900 3918
imp 3919 89
imp 3920 89
imp 1067 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
+ 888 700
= 179 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 2174
all 3935
all 3936
s 1425
* 3938 5
s 3939
= 675 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 122
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
imp 3953 89
imp 3937 3954
imp 3955 89
imp 3956 89
imp 1067 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
s 3930
= 179 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 2174
all 3971
all 3972
* 122 881
s 3974
+ 3975 1
s 3938
* 3977 5
s 3978
= 3976 3979
imp 3980 89
all 3981
imp 3982 89
* 1 3979
+ 3984 3974
= 17 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3983 3990
imp 3991 89
imp 3992 89
imp 3973 3993
imp 3994 89
imp 3995 89
imp 1067 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 3965 4004
imp 1127 2243
all 4006
all 4007
* 122 888
s 4009
+ 4010 1
= 4011 1149
imp 4012 89
all 4013
imp 4014 89
+ 1154 4009
= 17 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4015 4021
imp 4022 89
imp 4023 89
imp 4008 4024
imp 4025 89
imp 4026 89
imp 1067 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 2916 4035
all 4036
spec 1358 374 1681
spec 4037 143 4038
spec 4005 248 4039
= 3113 3940
imp 4041 89
all 4042
imp 4043 89
+ 3945 3111
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 4052 89
imp 3937 4053
imp 4054 89
imp 4055 89
imp 1067 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 3603 4064
spec 4065 1 1681
mp 3569 4066 1681
mp 3929 4040 4067
subst 3766 3767 3768 3892 4068
subst 3688 3689 158 3736 4069
intro 4070
mp 3570 1681 1681
intro 4072
intro 4073
mp 3572 1681 4074
intro 4075
dne 4076
mp 3570 4071 4077
intro 4078
mp 3569 1681 1681
intro 4080
intro 4081
mp 3572 1681 4082
intro 4083
dne 4084
mp 3569 4079 4085
intro 4086
mp 3573 4087 1681
mp 3652 1681 4088
intro 4089
gen 4090
mp 3575 3612 4091
intro 4092
dne 4093
intro 4094
gen 4095
intro 4096
gen 4097
mp 3425 3555 4098
intro 4099
gen 4100
gen 4101
gen 4102
mp 1471 3370 4103
intro 4104
imp 1936 1922
imp 4106 89
imp 4107 89
imp 1067 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 1960 114
imp 4116 4117
all 4118
all 4119
imp 1392 4120
all 4121
imp 1996 1982
imp 4123 89
imp 4124 89
imp 1067 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 2007 114
imp 4133 4134
all 4135
all 4136
ind 1392
spec 2052 5 2053
mp 4133 4139 1681
subst 2013 51 1 2058 4140
intro 4141
intro 4142
gen 4143
gen 4144
mp 4137 4138 4145
imp 1478 2100
imp 4147 89
imp 4148 89
imp 1067 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
= 17 3711
imp 4158 89
imp 4157 4159
imp 4160 89
imp 4161 89
all 4162
imp 2292 2143
imp 4164 89
imp 4165 89
imp 1067 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 2285 3571
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4174 4179
imp 1127 2084
all 4181
all 4182
imp 4183 1163
imp 4184 89
imp 4185 89
imp 1067 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 1178 2174
all 4195
all 4196
imp 4197 1213
imp 4198 89
imp 4199 89
imp 1067 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 2207
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4194 4213
all 4214
spec 1235 122 1681
spec 4215 17 4216
spec 4180 5 4217
mp 4116 4218 1681
= 122 17
* 17 522
= 4221 1
subst 2660 17 2112 2673 2662
= 4221 2205
imp 2274 2526
imp 4225 89
imp 4226 89
imp 1067 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 2359 2553
imp 4236 89
imp 4237 89
imp 1067 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 2386 2013
imp 4246 4247
imp 2644 114
imp 2809 4249
all 4250
spec 4251 5 1681
spec 4248 1 4252
= 122 1257
imp 4254 89
imp 4235 4255
mp 4235 1681 1681
intro 4257
intro 4258
mp 4256 1681 4259
intro 4260
dne 4261
mp 4235 4253 4262
mp 2285 4263 2681
refl 1257
law 4265
subst 4224 5 1 4264 4266
subst 4222 2112 17 4223 4267
mp 4254 1681 1681
intro 4269
intro 4270
mp 4256 1681 4271
intro 4272
dne 4273
subst 2439 1257 17 4268 4274
mp 4220 1681 4275
intro 4276
gen 4277
mp 2289 2395 4278
intro 4279
dne 4280
mp 37 1681 4281
intro 4282
gen 4283
mp 4163 4219 4284
intro 4285
dne 4286
intro 4287
intro 4288
gen 4289
gen 4290
intro 4291
gen 4292
mp 4122 4146 4293
gen 4294
mp 1394 4105 4295
intro 4296
imp 1174 89
all 4298
imp 4299 89
imp 1362 4300
all 4301
imp 1118 89
all 4303
imp 4304 89
ind 1362
spec 4303 51 1681
mp 1287 4307 1771
intro 4308
mp 4305 4306 4309
imp 1960 89
all 4311
imp 4312 89
* 1 17
spec 4311 4314 1681
* 122 522
s 4316
+ 4317 1
= 4318 1908
imp 4319 89
all 4320
imp 4321 89
+ 1913 4316
= 17 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4322 4328
imp 4329 89
imp 4330 89
imp 1936 4331
imp 4332 89
imp 4333 89
imp 1067 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 1224 4342
* 122 529
s 4344
+ 4345 1
= 4346 1149
imp 4347 89
all 4348
imp 4349 89
+ 1154 4344
= 17 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4350 4356
imp 4357 89
imp 4358 89
imp 3373 4359
imp 4360 89
imp 4361 89
imp 1067 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 1424 4370
all 4371
spec 1358 17 1681
spec 4372 5 4373
spec 4343 1 4374
mp 1251 4375 1681
mp 1355 4315 4376
intro 4377
mp 4313 1681 4378
intro 4379
gen 4380
mp 1361 1681 4381
intro 4382
dne 4383
intro 4384
gen 4385
mp 4302 4310 4386
gen 4387
mp 1364 4297 4388
intro 4389
* 137 522
s 4391
+ 4392 1
= 4393 1908
imp 4394 89
all 4395
imp 4396 89
+ 1913 4391
= 17 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4397 4403
imp 4404 89
imp 4405 89
imp 1936 4406
imp 4407 89
imp 4408 89
imp 1067 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
* 374 529
s 4418
+ 4419 1
= 4420 2129
imp 4421 89
all 4422
imp 4423 89
+ 2134 4418
= 17 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
imp 4432 89
imp 2292 4433
imp 4434 89
imp 4435 89
imp 1067 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 979 335
imp 2123 4445
all 4446
all 4447
imp 4448 89
imp 4432 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 538 335
imp 2321 4457
all 4458
all 4459
imp 4460 89
imp 2340 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
* 17 137
= 881 702
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 699 4475
imp 4476 89
imp 4477 335
imp 693 4478
all 4479
all 4480
imp 4481 89
imp 689 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
all 4490
all 4491
spec 725 5 1681
spec 4492 1 4493
spec 723 293 4494
spec 4469 4470 4495
* 522 700
s 4497
+ 4498 1
= 4499 2327
imp 4500 89
all 4501
imp 4502 89
+ 2332 4497
= 17 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 4503 4509
imp 4510 89
imp 4511 89
imp 2324 4512
imp 4513 89
imp 4514 89
imp 1067 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
s 888
= 179 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 2174
all 4529
all 4530
* 529 881
s 4532
+ 4533 1
s 2119
* 4535 5
s 4536
= 4534 4537
imp 4538 89
all 4539
imp 4540 89
* 1 4537
+ 4542 4532
= 17 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4541 4548
imp 4549 89
imp 4550 89
imp 4531 4551
imp 4552 89
imp 4553 89
imp 1067 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
= 122 1060
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 1058 4567
imp 4568 89
= 374 328
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 317 4574
imp 4575 89
= 374 2076
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 2075 4581
imp 4582 89
imp 4576 4583
imp 2321 4584
all 4585
all 4586
= 122 4504
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4503 4592
imp 4593 89
imp 4594 89
imp 4587 4595
imp 4596 89
imp 4597 89
imp 4569 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
spec 4560 5 1681
spec 4601 1 1681
* 51 122
s 4606
= 1052 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 51
= 137 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
= 226 1123
imp 4621 89
all 4622
imp 4623 89
= 226 1899
imp 4625 89
all 4626
imp 4627 89
= 7 757
imp 4629 89
all 4630
imp 4631 89
+ 762 5
= 374 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
* 51 17
s 4641
= 7 4642
imp 4643 89
all 4644
imp 4645 89
* 1 4642
+ 4647 5
= 122 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4646 4653
imp 4654 89
imp 4640 4655
imp 4628 4656
spec 4447 0 1681
spec 4657 51 4658
spec 230 374 1681
mp 4624 4659 4660
mp 4620 4661 1681
mp 1067 1681 4662
= 5 529
imp 4664 89
* 1075 374
s 4666
= 1397 4667
imp 4668 89
all 4669
imp 4670 89
* 1 4667
+ 4672 1395
= 522 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4671 4678
imp 4679 89
+ 1075 1
= 4681 2119
imp 4682 89
all 4683
imp 4684 89
+ 790 1
= 4686 2317
imp 4687 89
all 4688
imp 4689 89
* 790 522
s 4691
= 7 4692
imp 4693 89
all 4694
imp 4695 89
* 1 4692
+ 4697 5
= 529 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4696 4703
imp 4704 89
* 790 137
s 4706
= 7 4707
imp 4708 89
all 4709
imp 4710 89
* 1 4707
+ 4712 5
= 374 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4711 4718
imp 4719 89
imp 4705 4720
imp 4690 4721
* 1 700
imp 709 979
imp 4528 4724
all 4725
spec 4726 6 1681
spec 4722 4723 4727
= 675 5
imp 4729 89
all 4730
imp 4731 89
= 4686 6
imp 4733 89
all 4734
imp 4735 89
imp 4732 4736
spec 185 6 1681
spec 4737 529 4738
mp 1475 4739 1681
mp 4685 4728 4740
= 675 881
imp 4742 89
all 4743
imp 4744 89
= 2071 4692
imp 4746 89
all 4747
imp 4748 89
+ 4697 2069
= 529 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 1010 4757
imp 4745 4758
* 1075 529
s 4760
= 2161 4761
imp 4762 89
all 4763
imp 4764 89
* 1 4761
+ 4766 2159
= 700 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4765 4772
imp 4773 89
imp 709 4774
imp 2356 4775
all 4776
spec 4777 5 1681
spec 4759 1 4778
mp 1475 4779 1681
all 4726
s 864
= 179 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 1304
all 4787
all 4788
= 675 2317
imp 4790 89
all 4791
imp 4792 89
imp 634 1010
imp 4793 4794
imp 4789 4795
s 871
= 179 4797
imp 4798 89
all 4799
imp 4800 89
* 178 881
s 4802
= 7 4803
imp 4804 89
all 4805
imp 4806 89
* 1 4803
+ 4808 5
= 888 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4807 4814
imp 4815 89
imp 4816 709
imp 4801 4817
all 4818
all 4819
imp 979 709
imp 4528 4821
imp 4820 4822
all 4823
* 178 888
s 4825
= 7 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 5
= 864 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
imp 4839 1303
imp 521 4840
all 4841
all 4842
imp 538 1303
imp 1311 4844
imp 4843 4845
all 4846
all 4847
* 178 864
s 4849
= 7 4850
imp 4851 89
all 4852
imp 4853 89
* 1 4850
+ 4855 5
= 871 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4854 4861
imp 4862 89
= 888 531
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 528 4868
imp 4869 89
imp 4863 4870
imp 521 4871
all 4872
all 4873
= 700 653
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 651 4879
imp 4880 89
imp 4881 4816
imp 1311 4882
imp 4874 4883
all 4884
all 4885
all 4886
* 178 871
s 4888
= 7 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 5
= 2571 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
imp 4902 538
imp 521 4903
all 4904
all 4905
imp 1318 4839
imp 1311 4907
imp 4906 4908
all 4909
all 4910
all 4911
all 4912
= 3026 1296
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 1294 4918
imp 4919 89
imp 4920 538
imp 521 4921
all 4922
all 4923
= 871 531
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 528 4929
imp 4930 89
imp 1318 4931
imp 1311 4932
imp 4924 4933
all 4934
all 4935
all 4936
all 4937
all 4938
spec 1327 374 1681
spec 4939 137 4940
spec 4913 122 4941
spec 4887 17 4942
spec 4848 1899 4943
spec 4824 5 4944
spec 4796 1 4945
mp 4781 4946 1681
mp 2123 4947 1681
mp 335 4948 1681
mp 979 4780 4949
mp 4680 4741 4950
intro 4951
= 25 700
imp 4953 89
all 4954
imp 4955 89
imp 2013 89
imp 4957 4732
imp 131 4958
spec 220 5 1681
spec 4959 529 4960
= 675 6
imp 4962 89
all 4963
imp 4964 89
imp 4965 131
spec 262 5 1681
spec 4966 529 4967
mp 2123 4968 1681
mp 4956 4961 4969
mp 4665 4970 1681
mp 1475 4952 4971
mp 1409 1681 4972
intro 4973
* 17 888
s 4975
+ 4976 1
s 6
* 4978 137
s 4979
= 4977 4980
imp 4981 89
all 4982
imp 4983 89
* 1 4980
+ 4985 4975
= 374 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 4984 4991
imp 4992 89
subst 2018 5 529 1681 2038
s 2317
* 4995 137
s 4996
= 2071 4997
imp 4998 89
all 4999
imp 5000 89
* 1 4997
+ 5002 2069
= 374 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5001 5008
imp 5009 89
* 2119 122
s 5011
= 7 5012
imp 5013 89
all 5014
imp 5015 89
* 1 5012
+ 5017 5
= 137 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5016 5023
imp 5024 89
+ 1899 1
= 5026 5012
imp 5027 89
all 5028
imp 5029 89
+ 5017 529
= 137 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
+ 2119 1
* 2317 137
s 5040
= 5039 5041
imp 5042 89
all 5043
imp 5044 89
* 1 5041
+ 5046 700
= 374 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5045 5052
imp 5053 89
= 7 5041
imp 5055 89
all 5056
imp 5057 89
+ 5046 5
= 374 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5058 5064
imp 5065 89
= 529 1
imp 5066 5067
imp 5054 5068
* 4524 374
s 5070
= 179 5071
imp 5072 89
all 5073
imp 5074 89
* 1 5071
+ 5076 17
= 522 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 5075 5082
imp 5083 89
= 7 5071
imp 5085 89
all 5086
imp 5087 89
+ 5076 5
= 522 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5088 5094
imp 5095 89
imp 5096 114
imp 5084 5097
all 5098
imp 1010 114
imp 858 5100
all 5101
all 5102
= 700 472
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 470 5108
imp 5109 89
= 700 627
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 626 5115
imp 5116 89
imp 5117 114
imp 5110 5118
all 5119
all 5120
all 5121
spec 640 122 1681
spec 5122 17 5123
spec 5103 529 5124
spec 5099 522 5125
spec 5069 1 5126
* 2119 374
s 5128
= 5026 5129
imp 5130 89
all 5131
imp 5132 89
* 1 5129
+ 5134 529
= 522 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5133 5140
imp 5141 89
= 5039 2119
imp 5143 89
all 5144
imp 5145 89
+ 2317 1
= 5147 2317
imp 5148 89
all 5149
imp 5150 89
* 2317 522
s 5152
= 7 5153
imp 5154 89
all 5155
imp 5156 89
* 1 5153
+ 5158 5
= 529 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5157 5164
imp 5165 89
imp 5166 5066
imp 5151 5167
spec 4726 529 1681
spec 5168 522 5169
spec 102 1899 1681
mp 5146 5170 5171
mp 5142 5172 1681
mp 5038 5127 5173
= 179 435
imp 5175 89
all 5176
imp 5177 89
* 1 435
+ 5179 17
= 374 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5178 5185
imp 5186 89
subst 5187 5 529 1681 1681
mp 5025 5174 5188
subst 5010 522 1 5189 1681
subst 4993 529 5 4994 5190
mp 1409 1681 5191
intro 5192
mp 4665 4974 5193
intro 5194
dne 5195
intro 5196
intro 5197
gen 5198
gen 5199
mp 2292 1681 5200
mp 4432 5201 1681
intro 5202
mp 4435 4663 5203
intro 5204
mp 4438 4605 5205
intro 5206
mp 4603 4604 5207
intro 5208
intro 5209
mp 4448 1681 1681
intro 5211
intro 5212
mp 4450 1681 5213
intro 5214
dne 5215
mp 4448 5210 5216
intro 5217
mp 4432 1681 1681
intro 5219
intro 5220
mp 4450 1681 5221
intro 5222
dne 5223
mp 4432 5218 5224
intro 5225
mp 4451 5226 1681
mp 4562 1681 5227
intro 5228
gen 5229
mp 4453 1681 5230
intro 5231
dne 5232
mp 4523 1681 5233
intro 5234
gen 5235
mp 4456 4496 5236
intro 5237
dne 5238
intro 5239
mp 689 1681 1681
intro 5241
intro 5242
mp 1241 1681 5243
intro 5244
dne 5245
mp 689 5240 5246
intro 5247
mp 1239 1681 1681
intro 5249
intro 5250
mp 1241 1681 5251
intro 5252
dne 5253
mp 1239 5248 5254
intro 5255
mp 1242 1681 1681
intro 5257
intro 5258
mp 1244 1681 5259
intro 5260
dne 5261
mp 1242 5256 5262
intro 5263
mp 1067 1681 1681
intro 5265
intro 5266
mp 1244 1681 5267
intro 5268
dne 5269
mp 1067 5264 5270
intro 5271
mp 1245 5272 1681
mp 4444 1681 5273
intro 5274
gen 5275
mp 1247 1681 5276
intro 5277
dne 5278
mp 4417 1681 5279
intro 5280
gen 5281
mp 1250 1681 5282
intro 5283
dne 5284
intro 5285
gen 5286
gen 5287
gen 5288
mp 1359 4390 5289
intro 5290
= 7 776
imp 5292 89
all 5293
imp 5294 89
+ 781 5
= 700 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5295 5301
imp 5302 89
imp 5303 89
all 5304
imp 1303 89
all 5306
imp 5307 89
= 888 328
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 317 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
all 5318
spec 345 522 1681
spec 5319 374 5320
spec 5308 5 5321
* 571 700
s 5323
= 7 5324
imp 5325 89
all 5326
imp 5327 89
* 1 5324
+ 5329 5
= 881 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5328 5335
imp 5336 89
= 179 394
imp 5338 89
all 5339
imp 5340 89
* 1 394
+ 5342 17
= 522 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5341 5348
imp 5349 89
= 7 394
imp 5351 89
all 5352
imp 5353 89
+ 5342 5
= 522 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 5354 5360
imp 5361 89
* 571 522
s 5363
= 179 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 17
= 529 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
= 7 5364
imp 5378 89
all 5379
imp 5380 89
+ 5369 5
= 529 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5381 5387
imp 5388 89
imp 5389 114
imp 5377 5390
* 573 529
s 5392
= 179 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 17
= 700 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
= 7 5393
imp 5407 89
all 5408
imp 5409 89
+ 5398 5
= 700 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5410 5416
imp 5417 89
imp 5418 114
imp 5406 5419
all 5420
= 7 985
imp 5422 89
all 5423
imp 5424 89
+ 990 5
= 881 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
imp 5433 114
imp 998 5434
all 5435
all 5436
= 888 472
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 470 5442
imp 5443 89
= 888 627
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 626 5449
imp 5450 89
imp 5451 114
imp 5444 5452
all 5453
all 5454
all 5455
spec 640 374 1681
spec 5456 137 5457
spec 5437 17 5458
spec 5421 1 5459
spec 5391 5 5460
= 675 137
imp 5462 89
all 5463
imp 5464 89
= 572 374
imp 5466 89
all 5467
imp 5468 89
imp 5337 5389
imp 5469 5470
imp 693 4817
all 5472
spec 5473 17 1681
spec 5471 1 5474
mp 5465 5475 1681
mp 5303 5476 1681
mp 5362 5461 5477
mp 5350 5478 1681
subst 5337 1 5 5479 1681
mp 789 1681 5480
intro 5481
gen 5482
mp 5305 5322 5483
intro 5484
dne 5485
intro 5486
intro 5487
intro 5488
gen 5489
gen 5490
gen 5491
gen 5492
gen 5493
gen 5494
gen 5495
mp 1328 5291 5496
intro 5497
= 51 1060
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 1058 5503
imp 5504 89
= 51 328
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 317 5510
imp 5511 89
s 3703
+ 5513 1
= 5514 1077
imp 5515 89
all 5516
imp 5517 89
+ 1082 3703
= 51 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
imp 5512 5526
imp 1071 5527
all 5528
all 5529
imp 5505 89
imp 5530 5531
imp 5532 89
imp 5533 89
imp 5505 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
spec 1285 51 1681
s 1844
= 1052 5541
imp 5542 89
all 5543
imp 5544 89
* 1 5541
+ 5546 51
= 51 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
* 178 51
s 5555
= 7 5556
imp 5557 89
all 5558
imp 5559 89
* 1 5556
+ 5561 5
= 51 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5560 5567
imp 5568 89
* 5 122
s 5570
+ 5571 1
* 1075 51
s 5573
= 5572 5574
imp 5575 89
all 5576
imp 5577 89
* 1 5574
+ 5579 5570
= 51 5580
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 5578 5585
imp 5586 89
imp 5569 5587
imp 1071 5588
all 5589
all 5590
imp 5554 89
imp 5591 5592
imp 5593 89
imp 5594 89
imp 5554 5595
imp 5596 89
spec 5537 51 1681
+ 1051 0
= 5599 5541
spec 5543 0 1681
= 5599 1
+ 51 51
= 1 5541
= 5541 1
= 1 5603
= 5603 1
+ 51 0
s 5608
= 5609 203
add0 51
law 5611
refl 5609
law 5613
subst 5610 5608 51 5612 5614
addS 51 0
law 5616
subst 5607 5609 1051 5615 5617
refl 5603
law 5619
subst 5606 5603 1051 5618 5620
= 5541 203
refl 5541
law 5623
subst 5622 1844 51 1845 5624
subst 5605 1051 5603 5621 5625
subst 5604 5541 5603 5626 5624
+ 5603 0
add0 5603
law 5629
+ 1 0
= 5599 5631
refl 5599
law 5633
subst 5632 1051 5603 5621 5634
subst 5602 5628 5603 5630 5635
subst 5602 5603 5541 5627 5636
mp 5600 5601 5637
intro 5638
mp 5545 1681 5639
* 0 5541
+ 5641 51
= 51 5642
spec 5549 0 1681
= 1 5642
= 5642 1
+ 0 51
spec 3 51 1681
+ 1 51
= 5642 5649
= 5641 1
* 0 5603
spec 49 5603 1681
= 5641 48
refl 5641
law 5655
subst 5654 5541 5603 5626 5656
subst 5651 5652 0 5653 5657
refl 5642
law 5659
subst 5650 5641 0 5658 5660
subst 5646 5647 51 5648 5661
subst 5645 5642 51 5662 5660
mp 5643 5644 5663
intro 5664
mp 5551 5640 5665
intro 5666
mp 5554 1681 5667
= 179 17
imp 5669 89
all 5670
imp 5671 89
spec 191 5 1681
= 2 17
imp 5674 89
all 5675
imp 5676 89
= 675 0
imp 5678 89
all 5679
imp 5680 89
imp 107 4732
imp 5681 5682
= 572 17
imp 5684 89
all 5685
imp 5686 89
= 572 5
imp 5688 89
all 5689
imp 5690 89
imp 118 5691
imp 5687 5692
all 5693
spec 135 6 1681
spec 5694 0 5695
spec 5683 5 5696
mp 1071 5697 1681
spec 107 5 1681
mp 5677 5698 5699
mp 5672 5673 5700
intro 5701
dne 5702
intro 5703
intro 5704
gen 5705
gen 5706
mp 5591 1681 5707
mp 5554 5708 5667
intro 5709
mp 5594 5668 5710
intro 5711
mp 5597 5598 5712
intro 5713
mp 5539 5540 5714
intro 5715
gen 5716
mp 1288 5498 5717
intro 5718
imp 1174 239
all 5720
imp 1253 5721
all 5722
imp 1118 239
all 5724
ind 1253
imp 2007 1119
spec 1121 5 1681
spec 5727 1 5728
mp 1118 5729 1681
subst 2017 1 51 5730 2057
spec 102 51 1681
subst 239 51 1 5731 5732
intro 5733
gen 5734
mp 5725 5726 5735
= 5 3711
imp 5737 89
imp 4157 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 1960 5743
imp 3575 89
imp 3384 5745
all 5746
spec 1235 17 1681
spec 5747 5 5748
spec 5744 1 5749
mp 1174 5750 1681
mp 1226 1681 1681
intro 5752
intro 5753
mp 1228 1681 5754
intro 5755
dne 5756
subst 2018 5 1225 5757 2038
spec 246 1 1681
spec 245 122 5759
imp 4157 239
spec 5761 1 1681
mp 1224 1681 1681
intro 5763
intro 5764
mp 1228 1681 5765
intro 5766
dne 5767
mp 1224 5762 5768
mp 239 5760 5769
mp 369 5770 1681
subst 239 1225 5 5758 5771
mp 235 1681 5772
intro 5773
gen 5774
mp 1231 5751 5775
intro 5776
dne 5777
intro 5778
gen 5779
intro 5780
gen 5781
mp 5723 5736 5782
intro 5783
gen 5784
mp 1256 5719 5785
intro 5786
imp 4163 89
= 122 2112
imp 5789 89
imp 2285 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
* 573 17
s 5796
= 7 5797
imp 5798 89
all 5799
imp 5800 89
* 1 5797
+ 5802 5
= 122 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5801 5808
imp 5809 89
imp 5810 89
all 5811
imp 4576 89
all 5813
imp 5814 89
all 5815
spec 345 5 1681
spec 5816 1 5817
spec 343 122 5818
= 137 2205
imp 5820 89
imp 2386 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
spec 5824 1 1681
= 137 1060
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 1058 5832
imp 5833 89
= 522 328
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 317 5839
imp 5840 89
= 522 1402
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 1401 5846
imp 5847 89
imp 5841 5848
imp 1475 5849
all 5850
all 5851
= 179 1480
imp 5853 89
all 5854
imp 5855 89
+ 1485 17
= 137 5857
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
imp 5856 5862
imp 5863 89
imp 5864 89
imp 5852 5865
imp 5866 89
imp 5867 89
imp 5834 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
spec 2283 17 1681
= 1052 4642
imp 5875 89
all 5876
imp 5877 89
+ 4647 51
= 122 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5878 5884
imp 5885 89
* 1075 137
s 5887
= 1181 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 1179
= 374 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
imp 1318 5901
imp 1178 5902
all 5903
all 5904
imp 5905 5811
imp 5906 89
imp 5907 89
imp 5886 5908
imp 5909 89
spec 5871 5 1681
mp 5886 1681 1681
= 675 2119
imp 5913 89
all 5914
imp 5915 89
* 790 374
s 5917
= 1397 5918
imp 5919 89
all 5920
imp 5921 89
* 1 5918
+ 5923 1395
= 522 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5922 5929
imp 5930 89
imp 5362 5931
imp 5916 5932
* 1075 522
s 5934
= 2071 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 2069
= 529 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
imp 538 5948
imp 2321 5949
all 5950
spec 5951 5 1681
spec 5933 1 5952
= 2480 1899
imp 5954 89
all 5955
imp 5956 89
= 675 700
imp 5958 89
all 5959
imp 5960 89
imp 2489 4732
imp 5961 5962
spec 5694 522 5695
spec 5963 1123 5964
mp 1178 5965 1681
spec 112 522 1681
mp 5957 5966 5967
mp 1903 5953 5968
mp 1318 5969 1681
intro 5970
intro 5971
gen 5972
gen 5973
mp 5905 1681 5974
mp 5810 5975 1681
intro 5976
mp 5907 5912 5977
intro 5978
mp 5910 5911 5979
intro 5980
mp 5873 5874 5981
intro 5982
mp 2285 1681 5983
* 898 17
s 5985
= 1074 5986
imp 5987 89
all 5988
imp 5989 89
* 1 5986
+ 5991 1072
= 122 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5990 5997
imp 5998 89
= 572 5986
imp 6000 89
all 6001
imp 6002 89
+ 5991 137
= 122 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6003 6009
imp 6010 89
* 2127 122
s 6012
= 859 6013
imp 6014 89
all 6015
imp 6016 89
* 1 6013
+ 6018 374
= 137 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 6017 6024
imp 6025 89
= 7 6013
imp 6027 89
all 6028
imp 6029 89
+ 6018 5
= 137 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6030 6036
imp 6037 89
imp 6038 2439
imp 6026 6039
* 2325 137
s 6041
= 179 6042
imp 6043 89
all 6044
imp 6045 89
* 1 6042
+ 6047 17
= 374 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 6046 6053
imp 6054 89
= 7 6042
imp 6056 89
all 6057
imp 6058 89
+ 6047 5
= 374 6060
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 6059 6065
imp 6066 89
imp 6067 114
imp 6055 6068
all 6069
imp 5362 114
imp 5350 6071
all 6072
all 6073
= 529 472
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 470 6079
imp 6080 89
= 529 627
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 626 6086
imp 6087 89
imp 6088 114
imp 6081 6089
all 6090
all 6091
all 6092
spec 640 17 1681
spec 6093 5 6094
spec 6074 571 6095
spec 6070 122 6096
spec 6040 2112 6097
mp 6011 6098 1681
= 859 573
imp 6100 89
all 6101
imp 6102 89
= 3200 1123
imp 6104 89
all 6105
imp 6106 89
* 1123 122
s 6108
= 7 6109
imp 6110 89
all 6111
imp 6112 89
* 1 6109
+ 6114 5
= 137 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6113 6120
imp 6121 89
= 1130 6013
imp 6123 89
all 6124
imp 6125 89
+ 6018 1128
= 137 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6126 6132
imp 6133 89
imp 6122 6134
imp 6107 6135
imp 1903 5902
all 6137
spec 6138 137 1681
spec 6136 1 6139
spec 102 571 1681
mp 6103 6140 6141
mp 5810 6142 1681
mp 5999 6099 6143
mp 5789 5984 6144
intro 6145
mp 5792 5827 6146
intro 6147
mp 5826 1681 6148
intro 6149
gen 6150
mp 5812 5819 6151
intro 6152
dne 6153
intro 6154
mp 1162 1681 1681
intro 6156
intro 6157
mp 1164 1681 6158
intro 6159
dne 6160
mp 1162 6155 6161
intro 6162
mp 1146 1681 1681
intro 6164
intro 6165
mp 1164 1681 6166
intro 6167
dne 6168
mp 1146 6163 6169
intro 6170
mp 1165 1681 1681
intro 6172
intro 6173
mp 1167 1681 6174
intro 6175
dne 6176
mp 1165 6171 6177
intro 6178
mp 1167 1681 5267
intro 6180
dne 6181
mp 1067 6179 6182
intro 6183
mp 1168 6184 1681
mp 5795 1681 6185
intro 6186
gen 6187
mp 1170 1681 6188
intro 6189
dne 6190
mp 5788 1681 6191
intro 6192
gen 6193
mp 1173 1681 6194
intro 6195
dne 6196
intro 6197
gen 6198
gen 6199
gen 6200
mp 1236 5787 6201
intro 6202
= 5 51
= 17 51
= 572 4642
imp 6206 89
all 6207
imp 6208 89
+ 4647 137
= 122 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6209 6215
imp 6216 89
= 122 1
imp 4655 6218
imp 6217 6219
= 179 4607
imp 6221 89
all 6222
imp 6223 89
+ 4612 17
= 137 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6224 6230
imp 6231 89
= 7 4607
imp 6233 89
all 6234
imp 6235 89
+ 4612 5
= 137 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6236 6242
imp 6243 89
imp 6244 114
imp 6232 6245
all 6246
= 522 472
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 470 6252
imp 6253 89
= 522 627
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 626 6259
imp 6260 89
imp 6261 114
imp 6254 6262
all 6263
all 6264
all 6265
spec 640 5 1681
spec 6266 1 6267
spec 638 0 6268
spec 6247 17 6269
spec 6220 51 6270
mp 1106 6271 1681
mp 1067 6272 1681
intro 6273
mp 1106 1681 1681
intro 6275
intro 6276
mp 1108 1681 6277
intro 6278
dne 6279
mp 1106 6274 6280
intro 6281
mp 1094 1681 1681
intro 6283
intro 6284
mp 1108 1681 6285
intro 6286
dne 6287
mp 1094 6282 6288
intro 6289
mp 1109 1681 1681
intro 6291
intro 6292
mp 1111 1681 6293
intro 6294
dne 6295
mp 1109 6290 6296
intro 6297
mp 1111 1681 5267
intro 6299
dne 6300
mp 1067 6298 6301
intro 6302
mp 1112 6303 1681
mp 6205 1681 6304
intro 6305
gen 6306
mp 1114 1681 6307
intro 6308
dne 6309
mp 6204 1681 6310
intro 6311
gen 6312
mp 1117 1681 6313
intro 6314
dne 6315
intro 6316
gen 6317
gen 6318
mp 1122 6203 6319
intro 6320
imp 709 274
imp 1037 6322
all 6323
all 6324
imp 709 6325
all 6326
imp 274 6327
all 6328
imp 538 274
imp 521 6330
all 6331
all 6332
imp 1010 6333
= 25 17
imp 6335 89
all 6336
imp 6337 89
spec 6328 5 1681
spec 102 5 1681
mp 6338 6339 6340
spec 6334 1 6341
mp 979 6342 1681
intro 6343
= 7 4761
imp 6345 89
all 6346
imp 6347 89
+ 4766 5
= 700 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6348 6354
imp 6355 89
= 179 571
imp 6357 89
all 6358
imp 6359 89
imp 6360 6322
all 6361
all 6362
imp 6356 6363
all 6364
imp 433 6365
imp 6328 6366
all 6367
= 7 830
imp 6369 89
all 6370
imp 6371 89
+ 835 5
= 529 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 6372 6378
imp 6379 89
imp 1071 6330
all 6381
all 6382
imp 6380 6383
all 6384
imp 5677 6385
ind 6328
intro 5707
gen 6388
intro 6389
mp 6386 6387 6390
* 573 888
s 6392
= 7 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 5
= 864 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
imp 6406 89
all 6407
imp 4863 89
all 6409
imp 6410 89
= 2571 328
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
imp 317 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
all 6421
spec 345 881 1681
spec 6422 700 6423
spec 6411 122 6424
= 25 137
imp 6426 89
all 6427
imp 6428 89
* 1123 881
s 6430
= 7 6431
imp 6432 89
all 6433
imp 6434 89
* 1 6431
+ 6436 5
= 888 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6435 6442
imp 6443 89
imp 6444 89
all 6445
imp 4839 89
all 6447
imp 6448 89
= 871 328
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 317 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
all 6459
spec 345 700 1681
spec 6460 529 6461
spec 6449 137 6462
= 123 374
imp 6464 89
all 6465
imp 6466 89
= 122 374
imp 6468 89
* 2127 864
s 6470
= 859 6471
imp 6472 89
all 6473
imp 6474 89
* 1 6471
+ 6476 374
= 871 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6475 6482
imp 6483 89
= 1012 6471
imp 6485 89
all 6486
imp 6487 89
+ 6476 18
= 871 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6488 6494
imp 6495 89
+ 122 17
s 6497
+ 6498 1
* 2325 871
s 6500
= 6499 6501
imp 6502 89
all 6503
imp 6504 89
* 1 6501
+ 6506 6497
= 2571 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6505 6512
imp 6513 89
= 7 6501
imp 6515 89
all 6516
imp 6517 89
+ 6506 5
= 2571 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6518 6524
imp 6525 89
= 18 1
imp 6526 6527
imp 6514 6528
* 4535 2571
s 6530
= 179 6531
imp 6532 89
all 6533
imp 6534 89
* 1 6531
+ 6536 17
= 3026 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 6535 6542
imp 6543 89
= 7 6531
imp 6545 89
all 6546
imp 6547 89
+ 6536 5
= 3026 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6548 6554
imp 6555 89
imp 6556 114
imp 6544 6557
all 6558
* 293 3026
s 6560
= 179 6561
imp 6562 89
all 6563
imp 6564 89
* 1 6561
+ 6566 17
= 3280 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6565 6572
imp 6573 89
= 7 6561
imp 6575 89
all 6576
imp 6577 89
+ 6566 5
= 3280 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6578 6584
imp 6585 89
imp 6586 114
imp 6574 6587
all 6588
all 6589
v n16
= 6591 472
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 470 6596
imp 6597 89
= 6591 627
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 626 6603
imp 6604 89
imp 6605 114
imp 6598 6606
all 6607
all 6608
all 6609
spec 640 864 1681
spec 6610 888 6611
spec 6590 573 6612
spec 6559 8 6613
spec 6529 137 6614
* 1123 864
s 6616
= 179 6617
imp 6618 89
all 6619
imp 6620 89
* 1 6617
+ 6622 17
= 871 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6621 6628
imp 6629 89
= 3200 700
imp 6631 89
all 6632
imp 6633 89
= 5026 881
imp 6635 89
all 6636
imp 6637 89
* 1899 871
s 6639
= 675 6640
imp 6641 89
all 6642
imp 6643 89
* 1 6640
+ 6645 122
= 2571 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6644 6651
imp 6652 89
* 1899 888
s 6654
= 7 6655
imp 6656 89
all 6657
imp 6658 89
* 1 6655
+ 6660 5
= 864 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6659 6666
imp 6667 89
s 145
+ 6669 1
= 6670 6501
imp 6671 89
all 6672
imp 6673 89
+ 6506 145
= 2571 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6674 6680
imp 6681 89
imp 6668 6682
imp 6653 6683
imp 6638 6684
= 5039 888
imp 6686 89
all 6687
imp 6688 89
* 2119 2571
s 6690
= 179 6691
imp 6692 89
all 6693
imp 6694 89
* 1 6691
+ 6696 17
= 3026 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6695 6702
imp 6703 89
* 2119 864
s 6705
= 7 6706
imp 6707 89
all 6708
imp 6709 89
* 1 6706
+ 6711 5
= 871 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6710 6717
imp 6718 89
= 1012 6531
imp 6720 89
all 6721
imp 6722 89
+ 6536 18
= 3026 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6723 6729
imp 6730 89
imp 6719 6731
imp 6704 6732
imp 6689 6733
all 6734
= 675 864
imp 6736 89
all 6737
imp 6738 89
* 293 871
s 6740
= 7 6741
imp 6742 89
all 6743
imp 6744 89
* 1 6741
+ 6746 5
= 2571 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6745 6752
imp 6753 89
* 790 3026
s 6755
= 1012 6756
imp 6757 89
all 6758
imp 6759 89
* 1 6756
+ 6761 18
= 3280 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6760 6767
imp 6768 89
imp 6754 6769
imp 6574 6770
imp 6739 6771
all 6772
all 6773
spec 6774 374 1681
spec 6735 5 6775
spec 6685 1 6776
mp 6634 6777 1681
mp 6630 6778 1681
mp 6444 6779 1681
mp 6496 6615 6780
mp 6484 6781 1681
= 25 18
imp 6783 89
all 6784
imp 6785 89
imp 131 645
imp 142 6787
= 2406 17
imp 6789 89
all 6790
imp 6791 89
imp 118 2420
imp 6792 6793
all 6794
spec 135 17 1681
spec 6795 5 6796
spec 6788 8 6797
* 571 881
s 6799
= 675 6800
imp 6801 89
all 6802
imp 6803 89
* 1 6800
+ 6805 122
= 888 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6804 6811
imp 6812 89
= 572 522
imp 6814 89
all 6815
imp 6816 89
= 859 529
imp 6818 89
all 6819
imp 6820 89
imp 6406 274
imp 6821 6822
imp 4863 373
imp 1475 6824
all 6825
= 7 6640
imp 6827 89
all 6828
imp 6829 89
+ 6645 5
= 2571 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6830 6836
imp 6837 89
imp 4902 274
imp 2158 6839
all 6840
all 6841
imp 6838 6842
= 2423 700
imp 6844 89
all 6845
imp 6846 89
= 2423 1123
imp 6848 89
all 6849
imp 6850 89
= 5026 5
imp 6852 89
all 6853
imp 6854 89
= 2480 5
imp 6856 89
all 6857
imp 6858 89
imp 6855 6859
imp 5957 6860
= 2485 17
imp 6862 89
all 6863
imp 6864 89
imp 118 2489
imp 6865 6866
all 6867
spec 135 374 1681
spec 6868 573 6869
spec 6861 529 6870
spec 112 374 1681
mp 6851 6871 6872
mp 6634 6873 1681
mp 6847 1681 6874
spec 6843 5 6875
mp 6630 6876 1681
spec 6826 122 6877
spec 6823 17 6878
= 138 522
imp 6880 89
all 6881
imp 6882 89
imp 2439 89
= 859 5
imp 6885 89
all 6886
imp 6887 89
imp 6884 6888
imp 2420 6889
spec 220 122 1681
spec 6890 374 6891
= 572 1123
imp 6893 89
all 6894
imp 6895 89
= 859 6
imp 6897 89
all 6898
imp 6899 89
imp 6900 2420
spec 262 122 1681
spec 6901 374 6902
mp 6896 6903 1681
mp 6883 6892 6904
mp 6469 6905 1681
mp 6817 6879 6906
mp 6813 6907 1681
mp 127 6798 6908
= 8 8
spec 6784 1 1681
refl 8
law 6912
mp 6910 6911 6913
intro 6914
mp 6786 6909 6915
subst 645 8 137 6782 6916
mp 6467 1681 6917
intro 6918
= 8 522
imp 6920 89
all 6921
imp 6922 89
= 675 6431
imp 6924 89
all 6925
imp 6926 89
+ 6436 122
= 888 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6927 6933
imp 6934 89
= 572 6655
imp 6936 89
all 6937
imp 6938 89
+ 6660 137
= 864 6940
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6939 6945
imp 6946 89
imp 6668 6218
imp 6947 6948
= 179 6706
imp 6950 89
all 6951
imp 6952 89
+ 6711 17
= 871 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6953 6959
imp 6960 89
imp 6719 114
imp 6961 6962
all 6963
= 179 6741
imp 6965 89
all 6966
imp 6967 89
+ 6746 17
= 2571 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6968 6974
imp 6975 89
imp 6754 114
imp 6976 6977
all 6978
all 6979
= 3026 472
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 470 6985
imp 6986 89
= 3026 627
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 626 6992
imp 6993 89
imp 6994 114
imp 6987 6995
all 6996
all 6997
all 6998
spec 640 881 1681
spec 6999 700 7000
spec 6980 374 7001
spec 6964 17 7002
spec 6949 1 7003
* 6 888
s 7005
= 572 7006
imp 7007 89
all 7008
imp 7009 89
* 1 7006
+ 7011 137
= 864 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7010 7017
imp 7018 89
subst 7019 122 374 1681 1681
mp 6935 7004 7020
mp 6444 7021 1681
subst 2660 17 1 7022 2662
= 13 8
= 8 18
imp 7025 89
spec 7026 5 1681
= 1 18
= 25 42
spec 15 5 1681
spec 7029 1 7030
subst 7028 8 13 7031 6913
mp 7024 7027 7032
intro 7033
subst 118 8 137 6782 7034
subst 6923 1 17 7023 7035
mp 6467 1681 7036
intro 7037
mp 6469 6919 7038
intro 7039
dne 7040
mp 6467 1681 7041
intro 7042
gen 7043
mp 6446 6463 7044
intro 7045
dne 7046
mp 6429 1681 7047
intro 7048
gen 7049
mp 6408 6425 7050
intro 7051
dne 7052
intro 7053
intro 7054
gen 7055
gen 7056
intro 7057
gen 7058
intro 7059
intro 7060
gen 7061
mp 6368 6391 7062
mp 6329 6344 7063
intro 7064
intro 7065
intro 7066
gen 7067
gen 7068
gen 7069
gen 7070
gen 7071
gen 7072
mp 1050 6321 7073
intro 7074
* 293 881
s 7076
= 179 7077
imp 7078 89
all 7079
imp 7080 89
* 1 7077
+ 7082 17
= 888 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7081 7088
imp 7089 89
imp 5303 118
imp 7090 7091
all 7092
all 7093
imp 373 7094
all 7095
* 571 529
s 7097
= 675 7098
imp 7099 89
all 7100
imp 7101 89
* 1 7098
+ 7103 122
= 700 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7102 7109
imp 7110 89
* 571 374
s 7112
= 7 7113
imp 7114 89
all 7115
imp 7116 89
* 1 7113
+ 7118 5
= 522 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7117 7124
imp 7125 89
imp 7126 131
imp 7111 7127
* 573 700
s 7129
= 179 7130
imp 7131 89
all 7132
imp 7133 89
* 1 7130
+ 7135 17
= 881 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7134 7141
imp 7142 89
* 573 522
s 7144
= 7 7145
imp 7146 89
all 7147
imp 7148 89
* 1 7145
+ 7150 5
= 529 7151
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 7149 7156
imp 7157 89
imp 7158 118
imp 7143 7159
all 7160
= 123 122
imp 7162 89
all 7163
imp 7164 89
spec 7095 17 1681
spec 102 17 1681
mp 7165 7166 7167
spec 7161 5 7168
spec 7128 1 7169
mp 858 7170 1681
mp 634 7171 1681
intro 7172
= 7 137
imp 7174 89
all 7175
imp 7176 89
* 790 881
s 7178
= 179 7179
imp 7180 89
all 7181
imp 7182 89
* 1 7179
+ 7184 17
= 888 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7183 7190
imp 7191 89
imp 805 118
imp 7192 7193
all 7194
all 7195
imp 7177 7196
imp 7095 7197
all 7198
= 2 122
imp 7200 89
all 7201
imp 7202 89
* 51 700
s 7204
= 179 7205
imp 7206 89
all 7207
imp 7208 89
* 1 7205
+ 7210 17
= 881 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7209 7216
imp 7217 89
imp 6380 118
imp 7218 7219
all 7220
all 7221
imp 7203 7222
ind 7095
= 25 0
imp 7225 89
all 7226
imp 7227 89
= 123 0
imp 7229 89
all 7230
imp 7231 89
imp 107 131
imp 7232 7233
= 138 17
imp 7235 89
all 7236
imp 7237 89
imp 118 645
imp 7238 7239
all 7240
spec 135 5 1681
spec 7241 0 7242
spec 7234 1 7243
spec 2014 0 2015
= 226 7205
imp 7246 89
all 7247
imp 7248 89
+ 7210 0
= 881 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7249 7255
imp 7256 89
* 51 881
s 7258
= 675 7259
imp 7260 89
all 7261
imp 7262 89
* 1 7259
+ 7264 122
= 888 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 7263 7270
imp 7271 89
= 7 7259
imp 7273 89
all 7274
imp 7275 89
+ 7264 5
= 888 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7276 7282
imp 7283 89
imp 7284 2013
imp 7272 7285
* 51 888
s 7287
= 179 7288
imp 7289 89
all 7290
imp 7291 89
* 1 7288
+ 7293 17
= 864 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7292 7299
imp 7300 89
= 7 7288
imp 7302 89
all 7303
imp 7304 89
+ 7293 5
= 864 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
imp 7313 114
imp 7301 7314
all 7315
* 293 864
s 7317
= 179 7318
imp 7319 89
all 7320
imp 7321 89
* 1 7318
+ 7323 17
= 871 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7322 7329
imp 7330 89
= 7 7318
imp 7332 89
all 7333
imp 7334 89
+ 7323 5
= 871 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7335 7341
imp 7342 89
imp 7343 114
imp 7331 7344
all 7345
all 7346
= 2571 472
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 470 7352
imp 7353 89
= 2571 627
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 626 7359
imp 7360 89
imp 7361 114
imp 7354 7362
all 7363
all 7364
all 7365
spec 640 700 1681
spec 7366 529 7367
spec 7347 0 7368
spec 7316 5 7369
spec 7286 0 7370
mp 7218 7371 1681
mp 7257 7372 1681
mp 741 7245 7373
mp 7228 7244 7374
= 2 0
imp 7376 89
all 7377
imp 7378 89
imp 107 107
imp 7379 7380
imp 118 107
imp 5677 7382
all 7383
spec 135 0 1681
spec 7384 0 7385
spec 7381 1 7386
spec 102 0 1681
mp 7379 7387 7388
imp 2858 107
spec 120 0 1681
spec 7390 1 7391
* 51 529
s 7393
= 179 7394
imp 7395 89
all 7396
imp 7397 89
* 1 7394
+ 7399 17
= 700 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7398 7405
imp 7406 89
= 7 7394
imp 7408 89
all 7409
imp 7410 89
+ 7399 5
= 700 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7411 7417
imp 7418 89
imp 7419 114
imp 7407 7420
= 7 7205
imp 7422 89
all 7423
imp 7424 89
+ 7210 5
= 881 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7425 7431
imp 7432 89
imp 7433 114
imp 7218 7434
all 7435
= 7 7077
imp 7437 89
all 7438
imp 7439 89
+ 7082 5
= 888 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7440 7446
imp 7447 89
imp 7448 114
imp 7090 7449
all 7450
all 7451
= 864 472
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 470 7457
imp 7458 89
= 864 627
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 626 7464
imp 7465 89
imp 7466 114
imp 7459 7467
all 7468
all 7469
all 7470
spec 640 522 1681
spec 7471 374 7472
spec 7452 0 7473
spec 7436 1 7474
spec 7421 0 7475
mp 6380 7476 1681
mp 843 7477 1681
subst 2017 1 0 7478 2057
mp 2858 7392 7479
mp 107 7389 7480
mp 107 7375 7481
intro 7482
intro 7483
gen 7484
gen 7485
intro 7486
mp 7223 7224 7487
* 571 888
s 7489
= 7 7490
imp 7491 89
all 7492
imp 7493 89
* 1 7490
+ 7495 5
= 864 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7494 7501
imp 7502 89
imp 7503 89
all 7504
spec 6411 17 6424
= 7 883
imp 7507 89
all 7508
imp 7509 89
+ 889 5
= 888 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 7510 7516
imp 7517 89
imp 7518 89
all 7519
spec 6449 122 6462
= 675 915
imp 7522 89
all 7523
imp 7524 89
+ 920 122
= 888 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 7525 7531
imp 7532 89
= 572 900
imp 7534 89
all 7535
imp 7536 89
+ 905 137
= 871 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 7537 7543
imp 7544 89
= 179 866
imp 7546 89
all 7547
imp 7548 89
+ 872 17
= 871 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7549 7555
imp 7556 89
= 3200 881
imp 7558 89
all 7559
imp 7560 89
* 1123 871
s 7562
= 675 7563
imp 7564 89
all 7565
imp 7566 89
* 1 7563
+ 7568 122
= 2571 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7567 7574
imp 7575 89
* 1123 888
s 7577
= 179 7578
imp 7579 89
all 7580
imp 7581 89
* 1 7578
+ 7583 17
= 864 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7582 7589
imp 7590 89
* 2127 871
s 7592
= 859 7593
imp 7594 89
all 7595
imp 7596 89
* 1 7593
+ 7598 374
= 2571 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7597 7604
imp 7605 89
* 2127 888
s 7607
= 7 7608
imp 7609 89
all 7610
imp 7611 89
* 1 7608
+ 7613 5
= 864 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7612 7619
imp 7620 89
imp 127 2420
imp 7621 7622
imp 7606 7623
imp 7591 7624
imp 7576 7625
imp 7561 7626
= 5026 888
imp 7628 89
all 7629
imp 7630 89
* 1899 2571
s 7632
= 572 7633
imp 7634 89
all 7635
imp 7636 89
* 1 7633
+ 7638 137
= 3026 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7637 7644
imp 7645 89
* 1899 864
s 7647
= 675 7648
imp 7649 89
all 7650
imp 7651 89
* 1 7648
+ 7653 122
= 871 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 7652 7659
imp 7660 89
* 2325 2571
s 7662
= 179 7663
imp 7664 89
all 7665
imp 7666 89
* 1 7663
+ 7668 17
= 3026 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7667 7674
imp 7675 89
* 2325 864
s 7677
= 7 7678
imp 7679 89
all 7680
imp 7681 89
* 1 7678
+ 7683 5
= 871 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7682 7689
imp 7690 89
imp 7691 929
imp 7676 7692
imp 7661 7693
imp 7646 7694
imp 7631 7695
all 7696
= 5039 864
imp 7698 89
all 7699
imp 7700 89
* 2119 3026
s 7702
= 859 7703
imp 7704 89
all 7705
imp 7706 89
* 1 7703
+ 7708 374
= 3280 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 7707 7714
imp 7715 89
* 2119 871
s 7717
= 675 7718
imp 7719 89
all 7720
imp 7721 89
* 1 7718
+ 7723 122
= 2571 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7722 7729
imp 7730 89
* 4535 3026
s 7732
= 179 7733
imp 7734 89
all 7735
imp 7736 89
* 1 7733
+ 7738 17
= 3280 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7737 7744
imp 7745 89
* 4535 871
s 7747
= 7 7748
imp 7749 89
all 7750
imp 7751 89
* 1 7748
+ 7753 5
= 2571 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7752 7759
imp 7760 89
imp 2499 118
imp 7761 7762
imp 7746 7763
imp 7731 7764
imp 7716 7765
imp 7701 7766
all 7767
all 7768
= 5147 871
imp 7770 89
all 7771
imp 7772 89
* 2317 3280
s 7774
= 572 7775
imp 7776 89
all 7777
imp 7778 89
* 1 7775
+ 7780 137
= 6591 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7779 7786
imp 7787 89
* 2317 2571
s 7789
= 675 7790
imp 7791 89
all 7792
imp 7793 89
* 1 7790
+ 7795 122
= 3026 7796
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 7794 7801
imp 7802 89
* 4995 3280
s 7804
= 179 7805
imp 7806 89
all 7807
imp 7808 89
* 1 7805
+ 7810 17
= 6591 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7809 7816
imp 7817 89
* 4995 2571
s 7819
= 7 7820
imp 7821 89
all 7822
imp 7823 89
* 1 7820
+ 7825 5
= 3026 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 7824 7831
imp 7832 89
imp 7833 929
imp 7818 7834
imp 7803 7835
imp 7788 7836
imp 7773 7837
all 7838
all 7839
all 7840
= 859 2571
imp 7842 89
all 7843
imp 7844 89
* 573 6591
s 7846
= 572 7847
imp 7848 89
all 7849
imp 7850 89
v n17
* 1 7847
+ 7853 137
= 7852 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7851 7859
imp 7860 89
* 573 3026
s 7862
= 675 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 122
= 3280 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
* 898 6591
s 7877
= 179 7878
imp 7879 89
all 7880
imp 7881 89
* 1 7878
+ 7883 17
= 7852 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7882 7889
imp 7890 89
* 898 3026
s 7892
= 7 7893
imp 7894 89
all 7895
imp 7896 89
* 1 7893
+ 7898 5
= 3280 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7897 7904
imp 7905 89
imp 7906 929
imp 7891 7907
imp 7876 7908
imp 7861 7909
imp 7845 7910
all 7911
all 7912
all 7913
all 7914
spec 7915 137 1681
spec 7841 5 7916
spec 7769 1 7917
spec 7697 122 7918
spec 7627 17 7919
mp 863 7920 1681
mp 7557 7921 1681
mp 7518 7922 1681
mp 7545 7923 1681
mp 7533 7924 1681
= 7 7578
imp 7926 89
all 7927
imp 7928 89
+ 7583 5
= 864 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7929 7935
imp 7936 89
imp 7937 131
imp 7576 7938
= 179 7633
imp 7940 89
all 7941
imp 7942 89
+ 7638 17
= 3026 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7943 7949
imp 7950 89
= 7 7648
imp 7952 89
all 7953
imp 7954 89
+ 7653 5
= 871 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7955 7961
imp 7962 89
imp 7963 118
imp 7951 7964
all 7965
= 2406 700
imp 7967 89
all 7968
imp 7969 89
= 2406 573
imp 7971 89
all 7972
imp 7973 89
= 3200 5
imp 7975 89
all 7976
imp 7977 89
imp 7978 2431
imp 6851 7979
= 2480 17
imp 7981 89
all 7982
imp 7983 89
imp 118 6859
imp 7984 7985
all 7986
spec 135 137 1681
spec 7987 571 7988
spec 7980 529 7989
spec 112 137 1681
mp 7974 7990 7991
mp 863 7992 1681
mp 7970 1681 7993
spec 7966 5 7994
spec 7939 1 7995
mp 7557 7996 1681
mp 7518 7997 1681
mp 118 7925 7998
mp 142 1681 7999
intro 8000
gen 8001
mp 7520 7521 8002
intro 8003
dne 8004
mp 127 1681 8005
intro 8006
gen 8007
mp 7505 7506 8008
intro 8009
dne 8010
intro 8011
intro 8012
gen 8013
gen 8014
intro 8015
intro 8016
gen 8017
mp 7199 7488 8018
mp 7096 7173 8019
intro 8020
intro 8021
intro 8022
intro 8023
intro 8024
gen 8025
gen 8026
gen 8027
gen 8028
gen 8029
gen 8030
gen 8031
mp 951 7075 8032
intro 8033
= 8 4470
imp 8035 89
all 8036
imp 8037 89
imp 538 8038
all 8039
imp 373 8040
all 8041
= 8 3434
imp 8043 89
all 8044
imp 8045 89
imp 7126 8046
spec 8041 17 1681
mp 7165 8048 7167
spec 8047 1 8049
mp 634 8050 1681
intro 8051
= 7 5935
imp 8053 89
all 8054
imp 8055 89
+ 5940 5
= 529 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8056 8062
imp 8063 89
= 8 646
imp 8065 89
all 8066
imp 8067 89
imp 8064 8068
all 8069
imp 7177 8070
imp 8041 8071
all 8072
= 7 953
imp 8074 89
all 8075
imp 8076 89
+ 958 5
= 522 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8077 8083
imp 8084 89
* 0 122
= 8 8086
imp 8087 89
all 8088
imp 8089 89
imp 8085 8090
all 8091
imp 7203 8092
ind 8041
= 2 8086
imp 8095 89
all 8096
imp 8097 89
= 8 0
imp 8099 89
all 8100
imp 8101 89
imp 107 118
imp 7228 8103
* 0 17
spec 135 1 1681
spec 134 0 8106
spec 8104 8105 8107
spec 120 1 1681
spec 119 0 8109
= 179 830
imp 8111 89
all 8112
imp 8113 89
+ 835 17
= 529 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8114 8120
imp 8121 89
imp 6380 114
imp 8122 8123
all 7421
spec 5437 0 5458
spec 8125 1 8126
spec 8124 0 8127
mp 8085 8128 1681
mp 966 8129 1681
mp 201 8110 8130
mp 8102 8108 8131
spec 7381 8105 7386
mp 7379 8133 7388
= 0 8105
spec 7390 8105 7391
= 1 8086
spec 49 17 1681
refl 8105
law 8139
subst 8137 8105 0 8138 8140
mp 8135 8136 8141
mp 8098 8134 8142
mp 8098 8132 8143
intro 8144
gen 8145
intro 8146
mp 8093 8094 8147
= 25 393
imp 8149 89
all 8150
imp 8151 89
+ 5 374
+ 8153 1
= 8154 393
imp 8155 89
all 8156
imp 8157 89
= 25 8153
imp 8159 89
all 8160
imp 8161 89
+ 17 522
= 123 8163
imp 8164 89
all 8165
imp 8166 89
+ 8163 1
= 8168 5
imp 8169 89
all 8170
imp 8171 89
imp 8172 131
imp 8167 8173
+ 1 137
spec 7241 8175 7242
spec 8174 646 8176
= 179 792
imp 8178 89
all 8179
imp 8180 89
+ 797 17
= 700 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8181 8187
imp 8188 89
= 572 529
imp 8190 89
all 8191
imp 8192 89
= 179 5324
imp 8194 89
all 8195
imp 8196 89
+ 5329 17
= 881 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8197 8203
imp 8204 89
* 1147 700
s 8206
= 7 8207
imp 8208 89
all 8209
imp 8210 89
* 1 8207
+ 8212 5
= 881 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8211 8218
imp 8219 89
= 8 8163
imp 8221 89
all 8222
imp 8223 89
imp 8220 8224
imp 8205 8225
imp 8193 8226
= 179 883
imp 8228 89
all 8229
imp 8230 89
+ 889 17
= 888 8232
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8231 8237
imp 8238 89
+ 17 529
= 8 8240
imp 8241 89
all 8242
imp 8243 89
imp 928 8244
imp 8239 8245
imp 863 8246
all 8247
* 293 888
s 8249
= 179 8250
imp 8251 89
all 8252
imp 8253 89
* 1 8250
+ 8255 17
= 864 8256
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 8254 8261
imp 8262 89
* 790 888
s 8264
= 7 8265
imp 8266 89
all 8267
imp 8268 89
* 1 8265
+ 8270 5
= 864 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8269 8276
imp 8277 89
+ 17 700
= 8 8279
imp 8280 89
all 8281
imp 8282 89
imp 8278 8283
imp 8263 8284
imp 4745 8285
all 8286
all 8287
spec 8288 17 1681
spec 8248 1 8289
spec 8227 5 8290
mp 774 8291 1681
mp 5303 8292 1681
mp 8189 8293 1681
mp 8162 8177 8294
= 8154 8153
imp 8296 89
all 8297
imp 8298 89
= 8168 8163
imp 8300 89
all 8301
imp 8302 89
imp 8172 8172
imp 8303 8304
+ 122 529
+ 8306 1
= 8307 17
imp 8308 89
all 8309
imp 8310 89
= 8307 5
imp 8312 89
all 8313
imp 8314 89
imp 118 8315
imp 8311 8316
all 8317
spec 135 8175 1681
spec 8318 8175 8319
spec 8305 646 8320
= 8175 8175
= 8153 1
imp 8323 8172
spec 120 8175 1681
spec 8324 8175 8325
refl 8175
law 8327
mp 8322 8326 8328
mp 8299 8321 8329
+ 1329 374
+ 8331 1
= 8332 393
imp 8333 89
all 8334
imp 8335 89
= 8154 8331
imp 8337 89
all 8338
imp 8339 89
+ 4391 522
= 8168 8341
imp 8342 89
all 8343
imp 8344 89
+ 8341 1
= 8346 5
imp 8347 89
all 8348
imp 8349 89
imp 8350 8172
imp 8345 8351
+ 4470 137
spec 8318 8353 8319
spec 8352 646 8354
= 2406 374
imp 8356 89
all 8357
imp 8358 89
= 8 1329
imp 8360 89
all 8361
imp 8362 89
= 25 4391
imp 8364 89
all 8365
imp 8366 89
+ 4391 5
= 8168 8368
imp 8369 89
all 8370
imp 8371 89
imp 2431 8372
imp 8367 8373
= 123 4418
imp 8375 89
all 8376
imp 8377 89
+ 6497 1
+ 4418 5
= 8379 8380
imp 8381 89
all 8382
imp 8383 89
imp 118 8384
imp 8378 8385
all 8386
spec 154 1 1681
spec 153 4470 8388
spec 8387 137 8389
spec 8374 137 8390
= 8 4391
imp 8392 89
all 8393
imp 8394 89
imp 5337 8395
= 123 522
imp 8397 89
all 8398
imp 8399 89
= 123 293
imp 8401 89
all 8402
imp 8403 89
= 138 571
imp 8405 89
all 8406
imp 8407 89
imp 5691 645
imp 8408 8409
spec 6795 178 6796
spec 8410 374 8411
spec 112 17 1681
mp 8404 8412 8413
mp 774 8414 1681
mp 8400 1681 8415
spec 8396 1 8416
mp 5303 8417 1681
mp 8363 8391 8418
spec 102 137 1681
mp 8359 8419 8420
mp 8340 8355 8421
= 8353 646
= 8331 1
imp 8424 8350
spec 120 8353 1681
spec 8425 646 8426
= 1 393
= 393 1
* 3777 137
* 3779 374
= 8431 1
+ 137 4470
spec 3786 4470 3787
+ 756 4470
+ 952 1329
+ 1 1329
= 8436 8437
spec 56 137 1681
refl 8435
law 8440
subst 8438 756 137 8439 8441
* 3779 1
+ 55 248
= 8443 8444
+ 51 5
* 8446 1
+ 55 59
= 8447 8448
all 8449
spec 80 51 1681
spec 8450 17 8451
spec 8445 137 8452
subst 8432 8435 8433 8442 8453
subst 8432 8433 8353 8434 8454
= 393 2112
refl 646
law 8457
subst 8456 178 3777 3825 8458
subst 8429 8430 8353 8455 8459
subst 8428 646 8353 8460 8458
mp 8423 8427 8461
mp 8336 8422 8462
mp 8158 8330 8463
mp 8158 8295 8464
mp 8152 1681 8465
intro 8466
gen 8467
mp 5305 5322 8468
intro 8469
dne 8470
intro 8471
gen 8472
intro 8473
intro 8474
gen 8475
mp 8073 8148 8476
mp 8042 8052 8477
intro 8478
intro 8479
intro 8480
gen 8481
gen 8482
gen 8483
gen 8484
gen 8485
mp 828 8034 8486
intro 8487
gen 2057
mp 755 8488 8489
intro 8490
spec 92 1 1681
gen 8492
mp 93 8491 8493
intro 8494
spec 97 1 1681
gen 8496
mp 98 8495 8497
intro 8498
= 226 0
imp 8500 89
all 8501
imp 8502 89
spec 191 0 1681
imp 118 239
imp 235 8505
all 8506
spec 135 51 1681
spec 8507 1 8508
spec 8506 0 8509
mp 239 8510 1681
subst 118 5 0 1681 1681
mp 8102 8511 8512
mp 8503 8504 8513
intro 8514
intro 8515
intro 8516
gen 8517
gen 8518
mp 753 8499 8519
intro 8520
imp 2859 239
imp 107 8522
spec 220 0 1681
spec 8523 1 8524
spec 107 1 1681
mp 107 8525 8526
= 48 17
imp 8528 89
all 8529
imp 8530 89
spec 731 5 1681
subst 426 1 0 1681 1681
mp 8531 8532 8533
mp 741 1681 8534
intro 8535
refl 0
law 8537
subst 201 0 1 1681 8538
mp 201 8536 8539
intro 8540
mp 2859 8527 8541
mp 239 1681 8542
spec 739 1 1681
spec 738 5 8544
mp 278 8545 1681
mp 742 8546 1681
mp 214 8543 8547
intro 8548
intro 8549
intro 8550
gen 8551
gen 8552
mp 749 8521 8553
intro 8554
+ 158 1
= 8556 17
imp 8557 89
all 8558
imp 8559 89
= 123 158
imp 8561 89
all 8562
imp 8563 89
= 138 156
imp 8565 89
all 8566
imp 8567 89
= 157 5
imp 8569 89
all 8570
imp 8571 89
imp 8572 645
imp 8568 8573
spec 6795 70 6796
spec 8574 5 8575
= 138 3008
imp 8577 89
all 8578
imp 8579 89
imp 239 8580
spec 269 17 1681
spec 8581 1 8582
mp 201 1681 8539
intro 8584
mp 2859 8527 8585
mp 239 8583 8586
mp 8564 8576 8587
= 158 1
imp 8589 8572
spec 120 70 1681
spec 8590 5 8591
mp 733 8592 1681
mp 8560 8588 8593
intro 8594
* 17 0
mul0 17
law 8597
= 158 248
refl 70
law 8600
subst 8599 1 0 1681 8601
subst 8589 8596 0 8598 8602
= 1 158
subst 8604 70 5 1681 8601
subst 2013 70 0 8603 8605
mp 741 1681 8606
intro 8607
mp 202 8595 8608
mp 127 1681 8609
intro 8610
gen 8611
mp 735 1681 8612
intro 8613
dne 8614
intro 8615
intro 8616
gen 8617
gen 8618
mp 740 8555 8619
intro 8620
spec 49 1 1681
* 0 5
= 1 8623
refl 48
law 8625
subst 8624 48 5 1681 8626
subst 2013 48 0 8622 8627
mp 741 1681 8628
intro 8629
gen 8630
mp 729 1681 8631
intro 8632
dne 8633
intro 8634
gen 8635
mp 732 8621 8636
intro 8637
imp 373 278
imp 239 8639
all 8640
+ 374 17
+ 8642 1
= 8643 5
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8641 8648
imp 8649 89
imp 8650 89
imp 239 8651
imp 8652 89
imp 8653 89
all 8654
+ 522 122
+ 8656 1
= 8657 5
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 281 8662
imp 8663 89
imp 8664 89
imp 239 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
spec 291 123 1681
spec 8670 5 8671
imp 1303 335
imp 1178 8673
all 8674
all 8675
imp 8676 89
imp 1376 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 709 660
imp 693 8686
all 8687
all 8688
imp 8689 89
all 8690
= 8 374
imp 8692 89
all 8693
imp 8694 89
imp 8695 278
imp 239 8696
all 8697
imp 1303 660
imp 1178 8699
all 8700
all 8701
imp 8702 89
all 8703
imp 8704 89
imp 2431 8705
imp 8698 8706
imp 239 8707
imp 4816 660
imp 521 8709
all 8710
all 8711
imp 8712 89
all 8713
imp 8714 89
imp 6859 8715
imp 281 8716
imp 239 8717
all 8718
= 864 531
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 528 8724
imp 8725 89
imp 8726 660
imp 521 8727
all 8728
all 8729
imp 8730 89
all 8731
imp 8732 89
imp 2489 8733
imp 281 8734
imp 239 8735
all 8736
all 8737
spec 673 137 1681
spec 8738 122 8739
spec 8719 17 8740
spec 8708 1 8741
mp 239 8742 1681
mp 8641 8743 1681
= 2406 8642
imp 8745 89
all 8746
imp 8747 89
= 2423 8656
imp 8749 89
all 8750
imp 8751 89
imp 8661 2431
imp 8752 8753
spec 7987 3859 7988
spec 8754 1 8755
= 3859 3859
spec 8746 5 1681
refl 3859
law 8759
mp 8757 8758 8760
intro 8761
mp 8748 8756 8762
mp 8647 8763 1681
mp 2420 8744 8764
= 859 1480
imp 8766 89
all 8767
imp 8768 89
+ 1485 374
= 17 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8769 8775
imp 8776 89
imp 4816 335
imp 1475 8778
all 8779
all 8780
imp 8781 89
imp 8777 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
* 573 122
s 8791
= 572 8792
imp 8793 89
all 8794
imp 8795 89
* 1 8792
+ 8797 137
= 5 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8796 8803
imp 8804 89
= 137 972
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
imp 970 8810
imp 8811 89
= 122 972
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 970 8817
imp 8818 89
imp 8812 8819
imp 1178 8820
all 8821
all 8822
imp 8823 89
imp 8805 8824
imp 8825 89
imp 8826 89
all 8827
imp 8695 426
imp 239 8829
all 8830
imp 6923 507
imp 239 8832
all 8833
* 1123 137
s 8835
= 179 8836
imp 8837 89
all 8838
imp 8839 89
* 1 8836
+ 8841 17
= 5 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8840 8847
imp 8848 89
= 374 531
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
imp 528 8854
imp 8855 89
imp 8856 545
imp 1475 8857
all 8858
all 8859
imp 8860 89
imp 8849 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 274 8866
imp 8834 8867
imp 503 8868
imp 274 378
imp 239 8870
all 8871
= 5 5343
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
imp 5341 8877
imp 8878 89
= 522 702
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 699 8884
imp 8885 89
= 122 702
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 699 8891
imp 8892 89
imp 8886 8893
imp 521 8894
all 8895
all 8896
imp 8897 89
imp 8879 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 373 8903
imp 8872 8904
imp 369 8905
all 8906
spec 561 1 1681
spec 560 5 8908
spec 8907 122 8909
spec 8869 17 8910
mp 235 8911 1681
mp 8831 8912 1681
= 8657 17
imp 8914 89
all 8915
imp 8916 89
= 123 8656
imp 8918 89
all 8919
imp 8920 89
+ 529 137
= 138 8922
imp 8923 89
all 8924
imp 8925 89
+ 8922 1
= 8927 5
imp 8928 89
all 8929
imp 8930 89
imp 8931 645
imp 8926 8932
spec 6795 8642 6796
spec 8933 5 8934
= 806 8642
spec 8919 374 1681
spec 3807 374 3808
mp 8936 8937 8938
intro 8939
mp 8921 8935 8940
mp 8917 8941 1681
mp 127 8913 8942
= 3200 2179
imp 8944 89
all 8945
imp 8946 89
+ 2184 522
= 17 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 8947 8953
imp 8954 89
imp 4839 335
imp 2158 8956
all 8957
all 8958
imp 8959 89
imp 8955 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
spec 8966 1 1681
imp 1303 8819
imp 1178 8970
all 8971
all 8972
imp 8973 89
imp 8805 8974
imp 8975 89
spec 8785 17 1681
mp 8805 1681 1681
= 374 1003
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
imp 1002 8983
imp 8984 89
= 137 1003
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 1002 8990
imp 8991 89
imp 8985 8992
imp 5961 8993
= 374 702
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 699 8999
imp 9000 89
imp 8886 9001
imp 2158 9002
all 9003
spec 9004 5 1681
spec 8994 1 9005
mp 1178 9006 1681
imp 7448 8985
imp 5961 9008
imp 4839 8886
imp 2158 9010
all 9011
spec 9012 5 1681
spec 9009 1 9013
mp 1178 9014 1681
mp 1303 9015 1681
mp 8812 9007 9016
intro 9017
intro 9018
gen 9019
gen 9020
mp 8973 8978 9021
intro 9022
mp 8976 8977 9023
intro 9024
mp 8787 8969 9025
intro 9026
intro 9027
mp 8823 1681 1681
intro 9029
intro 9030
mp 8825 1681 9031
intro 9032
dne 9033
mp 8823 9028 9034
intro 9035
intro 8978
intro 9037
mp 8825 1681 9038
intro 9039
dne 9040
mp 8805 9036 9041
intro 9042
mp 8826 9043 1681
mp 8968 1681 9044
intro 9045
gen 9046
mp 8828 8943 9047
intro 9048
dne 9049
mp 8790 1681 9050
intro 9051
gen 9052
mp 8691 8765 9053
intro 9054
dne 9055
intro 9056
mp 8647 1681 1681
intro 9058
intro 9059
mp 8649 1681 9060
intro 9061
dne 9062
mp 8647 9057 9063
intro 9064
mp 8641 1681 1681
intro 9066
intro 9067
mp 8649 1681 9068
intro 9069
dne 9070
mp 8641 9065 9071
intro 9072
mp 8650 1681 1681
intro 9074
intro 9075
mp 8652 1681 9076
intro 9077
dne 9078
mp 8650 9073 9079
intro 9080
mp 239 1681 1681
intro 9082
intro 9083
mp 8652 1681 9084
intro 9085
dne 9086
mp 239 9081 9087
intro 9088
mp 8653 9089 1681
mp 8685 1681 9090
intro 9091
gen 9092
mp 8655 8672 9093
intro 9094
dne 9095
gen 9096
gen 9097
gen 9098
gen 9099
mp 726 8638 9100
intro 9101
imp 709 8819
imp 1037 9103
all 9104
all 9105
imp 9106 89
all 9107
imp 9108 89
imp 274 9109
all 9110
spec 9110 5 1681
mp 6338 9112 6340
intro 9113
imp 6360 9103
all 9115
all 9116
imp 9117 89
all 9118
imp 9119 89
imp 433 9120
imp 9110 9121
all 9122
imp 1071 661
all 9124
all 9125
imp 9126 89
all 9127
imp 9128 89
imp 5677 9129
ind 9110
= 0 328
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 317 9136
imp 9137 89
imp 979 9138
imp 1071 9139
all 9140
all 9141
spec 9127 0 1681
mp 9142 9143 5707
intro 9144
intro 9145
mp 9130 9131 9146
mp 274 1681 1681
imp 1303 545
imp 1780 9149
all 9150
all 9151
imp 9152 89
all 9153
imp 9154 89
imp 1010 89
all 9156
imp 709 89
all 9158
imp 9159 89
= 881 328
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 317 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
all 9170
spec 345 374 1681
spec 9171 137 9172
spec 9160 5 9173
imp 4816 8893
imp 1127 9175
all 9176
all 9177
imp 9178 89
all 9179
imp 9180 89
= 179 7113
imp 9182 89
all 9183
imp 9184 89
+ 7118 17
= 5 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9185 9191
imp 9192 89
imp 9001 8893
imp 693 9194
all 9195
all 9196
imp 9197 89
imp 9193 9198
imp 9199 89
imp 9200 89
all 9201
= 59 522
imp 9203 89
all 9204
imp 9205 89
imp 8695 9206
imp 239 9207
all 9208
= 179 7145
imp 9210 89
all 9211
imp 9212 89
+ 7150 17
= 5 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9213 9219
imp 9220 89
= 522 1296
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 1294 9226
imp 9227 89
= 122 1296
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 1294 9233
imp 9234 89
imp 9228 9235
imp 1178 9236
all 9237
all 9238
imp 9239 89
imp 9221 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 8695 9245
imp 9209 9246
imp 1531 9247
= 226 522
imp 9249 89
all 9250
imp 9251 89
= 59 529
imp 9253 89
all 9254
imp 9255 89
imp 274 9256
imp 239 9257
all 9258
= 5 782
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 780 9264
imp 9265 89
= 529 4809
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 4807 9271
imp 9272 89
= 122 4809
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 4807 9278
imp 9279 89
imp 9273 9280
imp 521 9281
all 9282
all 9283
imp 9284 89
imp 9266 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 6923 9290
imp 9259 9291
imp 9252 9292
all 9293
= 700 531
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 528 9299
imp 9300 89
imp 9301 545
imp 521 9302
all 9303
all 9304
imp 9305 89
imp 517 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 274 9311
imp 510 9312
imp 503 9313
all 9314
all 9315
spec 561 5 1681
spec 9316 122 9317
spec 9294 17 9318
spec 9248 1 9319
mp 369 9320 1681
= 8 529
imp 9322 89
all 9323
imp 9324 89
imp 9325 9206
imp 239 9326
spec 9327 1 1681
mp 239 9328 1681
= 25 374
imp 9330 89
all 9331
imp 9332 89
imp 2420 118
imp 9333 9334
spec 134 122 8106
spec 9335 374 9336
mp 373 9337 1681
mp 6883 9338 1681
mp 6923 9329 9339
intro 9340
intro 9341
gen 9342
mp 381 9321 9343
= 2480 137
imp 9345 89
all 9346
imp 9347 89
imp 2489 118
imp 4956 9349
spec 134 522 8106
spec 9350 122 9351
= 7 7098
imp 9353 89
all 9354
imp 9355 89
+ 7103 5
= 700 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9356 9362
imp 9363 89
= 8 700
imp 9365 89
all 9366
imp 9367 89
imp 9364 9368
= 8 881
imp 9370 89
all 9371
imp 9372 89
imp 1303 9373
all 9374
= 8 888
imp 9376 89
all 9377
imp 9378 89
imp 5315 9379
all 9380
all 9381
spec 566 522 1681
spec 9382 374 9383
spec 9375 17 9384
spec 9369 1 9385
mp 1010 9386 1681
mp 9325 9352 9387
mp 9348 9388 1681
mp 373 9344 9389
imp 4839 9235
imp 1903 9391
all 9392
all 9393
imp 9394 89
all 9395
imp 9396 89
spec 9395 1 1681
= 5 374
imp 9399 89
= 675 529
imp 9401 89
all 9402
imp 9403 89
= 522 5426
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 5425 9409
imp 9410 89
= 137 5426
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 5425 9416
imp 9417 89
imp 9411 9418
imp 9404 9419
= 374 4809
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 4807 9425
imp 9426 89
imp 9273 9427
imp 1475 9428
all 9429
spec 9430 5 1681
spec 9420 1 9431
mp 693 9432 1681
= 7 8250
imp 9434 89
all 9435
imp 9436 89
+ 8255 5
= 864 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 9437 9443
imp 9444 89
imp 9445 9411
imp 9404 9446
imp 4863 9273
imp 1475 9448
all 9449
spec 9450 5 1681
spec 9447 1 9451
mp 693 9452 1681
mp 4816 9453 1681
mp 9001 9433 9454
intro 9455
= 25 522
imp 9457 89
all 9458
imp 9459 89
spec 4959 374 4960
spec 4966 374 4967
mp 1127 9462 1681
mp 9460 9461 9463
mp 9400 9464 1681
mp 693 9456 9465
mp 8893 1681 9466
intro 9467
* 6 700
s 9469
= 179 9470
imp 9471 89
all 9472
imp 9473 89
* 1 9470
+ 9475 17
= 137 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9474 9481
imp 9482 89
subst 2018 5 374 1681 2038
* 1899 700
s 9485
= 7 9486
imp 9487 89
all 9488
imp 9489 89
* 1 9486
+ 9491 5
= 137 9492
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
imp 9490 9497
imp 9498 89
= 572 6431
imp 9500 89
all 9501
imp 9502 89
+ 6436 137
= 888 9504
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 9503 9509
imp 9510 89
= 859 6655
imp 9512 89
all 9513
imp 9514 89
+ 6660 374
= 864 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 9515 9521
imp 9522 89
imp 6668 2439
imp 9523 9524
spec 6964 122 7002
spec 9525 1 9526
mp 9511 9527 1681
mp 6444 9528 1681
subst 9499 122 1 9529 1681
intro 9530
= 179 7006
imp 9532 89
all 9533
imp 9534 89
+ 7011 17
= 864 9536
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 9535 9541
imp 9542 89
= 1 522
refl 374
law 9545
subst 9544 374 5 9484 9546
subst 9543 5 374 9547 1681
mp 6444 9531 9548
subst 9483 374 5 9484 9549
mp 8893 1681 9550
intro 9551
mp 9400 9468 9552
intro 9553
dne 9554
intro 9555
intro 9556
gen 9557
gen 9558
mp 9178 9398 9559
intro 9560
intro 9561
mp 9197 1681 1681
intro 9563
intro 9564
mp 9199 1681 9565
intro 9566
dne 9567
mp 9197 9562 9568
intro 9569
mp 9193 1681 1681
intro 9571
intro 9572
mp 9199 1681 9573
intro 9574
dne 9575
mp 9193 9570 9576
intro 9577
mp 9200 9578 1681
mp 9397 1681 9579
intro 9580
gen 9581
mp 9202 9390 9582
intro 9583
dne 9584
mp 9181 1681 9585
intro 9586
gen 9587
mp 9157 9174 9588
intro 9589
dne 9590
mp 9155 1681 9591
intro 9592
gen 9593
mp 9108 9148 9594
intro 9595
dne 9596
intro 9597
= 25 178
imp 9599 89
all 9600
imp 9601 89
imp 196 118
imp 9602 9603
spec 134 203 8106
spec 9604 17 9605
spec 112 1 1681
mp 112 9606 9607
mp 433 9608 1681
mp 274 9598 9609
intro 9610
intro 9611
gen 9612
mp 9123 9147 9613
mp 9111 9114 9614
intro 9615
intro 9616
intro 9617
gen 9618
gen 9619
gen 9620
gen 9621
mp 674 9102 9622
intro 9623
+ 480 5
= 9625 374
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
imp 626 9630
imp 9631 89
+ 480 17
= 9633 374
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 470 9638
imp 9639 89
= 675 7113
imp 9641 89
all 9642
imp 9643 89
* 7113 1
+ 9645 122
= 9646 522
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
imp 9644 9651
imp 9652 89
+ 9645 5
= 9654 522
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
imp 7117 9659
imp 9660 89
imp 9661 2013
imp 9653 9662
* 7145 1
+ 9664 17
= 9665 529
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
imp 9213 9670
imp 9671 89
+ 9664 5
= 9673 529
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 7149 9678
imp 9679 89
imp 9680 114
imp 9672 9681
all 9682
= 597 700
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 596 9688
imp 9689 89
= 299 700
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 297 9695
imp 9696 89
imp 9697 114
imp 9690 9698
all 9699
all 9700
spec 616 137 1681
spec 9701 312 9702
spec 9683 5 9703
spec 9663 1 9704
imp 7126 9661
* 524 1
+ 9707 5
= 9708 529
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 528 9713
imp 9714 89
imp 538 9715
all 9716
= 700 328
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
imp 317 9722
imp 9723 89
= 319 700
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 317 9729
imp 9730 89
imp 9724 9731
all 9732
all 9733
spec 621 137 1681
spec 9734 122 9735
spec 9717 17 9736
spec 9706 5 9737
mp 479 9738 1681
mp 9640 9705 9739
spec 9706 1 9737
mp 634 9741 1681
mp 9632 9740 9742
intro 9743
intro 9744
gen 9745
gen 9746
gen 9747
gen 9748
gen 9749
mp 641 9624 9750
intro 9751
mp 317 1681 1681
intro 9753
intro 9754
mp 334 1681 9755
intro 9756
dne 9757
mp 317 1681 9758
mp 332 1681 1681
intro 9760
intro 9761
mp 334 1681 9762
intro 9763
dne 9764
spec 9635 1 1681
* 438 5
+ 9767 17
= 9768 1
= 1 374
refl 137
law 9771
subst 9770 137 328 1681 9772
= 9768 42
= 480 471
spec 66 313 1681
spec 9775 1 9776
refl 319
law 9778
subst 9774 318 327 9777 9779
subst 9769 328 137 9773 9780
mp 320 9766 9781
intro 9782
mp 9637 1681 9783
intro 9784
gen 9785
mp 331 9765 9786
intro 9787
dne 9788
mp 323 9759 9789
intro 9790
intro 9791
gen 9792
gen 9793
gen 9794
gen 9795
mp 622 9752 9796
intro 9797
imp 583 89
all 9799
+ 578 17
= 579 9801
= 8175 3806
= 137 122
imp 9803 9804
= 3785 13
= 374 5
imp 9806 9807
all 9808
spec 46 122 1681
spec 9809 17 9810
spec 9805 578 9811
+ 5796 137
= 9813 1
= 522 1
* 573 1
+ 9816 122
+ 5796 122
= 9817 9818
imp 274 2013
imp 131 9820
spec 224 5 1681
spec 9821 1 9822
= 675 573
imp 9824 89
all 9825
imp 9826 89
+ 1198 122
= 9828 522
+ 9816 137
= 9830 522
imp 9831 214
imp 9829 9832
imp 6896 9833
= 859 1899
imp 9835 89
all 9836
imp 9837 89
+ 1479 137
= 9839 529
* 1123 1
+ 9841 374
= 9842 529
imp 9843 214
imp 9840 9844
imp 9838 9845
all 9846
= 3200 2119
imp 9848 89
all 9849
imp 9850 89
+ 2178 374
= 9852 700
* 1899 1
+ 9854 17
= 9855 700
imp 9856 214
imp 9853 9857
imp 9851 9858
all 9859
all 9860
= 572 2317
imp 9862 89
all 9863
imp 9864 89
+ 2360 122
= 9866 881
* 2119 1
+ 9868 17
= 9869 881
imp 9870 214
imp 9867 9871
imp 9865 9872
all 9873
all 9874
all 9875
= 579 888
= 582 888
imp 9878 214
imp 9877 9879
imp 577 9880
all 9881
all 9882
all 9883
all 9884
spec 591 374 1681
spec 9885 137 9886
spec 9876 17 9887
spec 9861 122 9888
spec 9847 1 9889
spec 9834 5 9890
mp 9827 9891 1681
mp 583 9892 1681
mp 580 9893 1681
mp 118 9823 9894
= 859 1123
imp 9896 89
all 9897
imp 9898 89
= 9813 522
= 9817 522
imp 9901 274
imp 9900 9902
imp 9899 9903
= 3200 1899
imp 9905 89
all 9906
imp 9907 89
+ 1479 374
= 9909 529
+ 9841 137
= 9911 529
imp 9912 214
imp 9910 9913
imp 9908 9914
all 9915
= 5026 2119
imp 9917 89
all 9918
imp 9919 89
+ 2178 522
= 9921 700
imp 9922 9857
imp 9920 9923
all 9924
all 9925
spec 9876 122 9887
spec 9926 17 9927
spec 9916 5 9928
spec 9904 1 9929
mp 577 9930 1681
mp 580 9931 1681
mp 583 9932 1681
mp 214 9895 9933
subst 2018 5 1 9934 2038
subst 2017 1 5 9935 2057
refl 9801
law 9937
subst 9819 5 1 9936 9938
= 1 9828
refl 582
law 9941
subst 9940 582 374 1681 9942
subst 9815 582 9801 9939 9943
subst 9814 374 9801 9944 1681
mp 9802 9812 9945
mp 4220 1681 9946
intro 9947
gen 9948
mp 9800 1681 9949
intro 9950
dne 9951
mp 37 1681 9952
intro 9953
gen 9954
mp 600 1681 9955
intro 9956
dne 9957
intro 9958
mp 608 1681 1681
intro 9960
intro 9961
mp 610 1681 9962
intro 9963
dne 9964
mp 608 9959 9965
intro 9966
mp 297 1681 1681
intro 9968
intro 9969
mp 610 1681 9970
intro 9971
dne 9972
mp 297 9967 9973
intro 9974
mp 611 9975 1681
intro 9976
mp 601 1681 1681
intro 9978
intro 9979
mp 603 1681 9980
intro 9981
dne 9982
mp 601 9977 9983
intro 9984
mp 596 1681 1681
intro 9986
intro 9987
mp 603 1681 9988
intro 9989
dne 9990
mp 596 9985 9991
intro 9992
mp 604 9993 1681
intro 9994
intro 9995
gen 9996
gen 9997
gen 9998
gen 9999
mp 617 9798 10000
intro 10001
s 9813
+ 10003 1
= 10004 9813
imp 10005 89
all 10006
imp 10007 89
spec 191 579 1681
+ 9828 1
= 10010 9813
imp 10011 89
all 10012
imp 10013 89
= 10004 9828
imp 10015 89
all 10016
imp 10017 89
+ 6108 374
s 10019
+ 10020 1
* 1123 17
+ 10022 137
= 10021 10023
imp 10024 89
all 10025
imp 10026 89
+ 10023 1
= 10028 5
imp 10029 89
all 10030
imp 10031 89
= 10021 5
imp 10033 89
all 10034
imp 10035 89
imp 10032 10036
imp 10027 10037
* 1899 137
+ 10039 522
s 10040
+ 10041 1
= 10042 17
imp 10043 89
all 10044
imp 10045 89
= 10042 5
imp 10047 89
all 10048
imp 10049 89
imp 118 10050
imp 10046 10051
all 10052
s 579
spec 135 10054 1681
spec 10053 582 10055
spec 10038 579 10056
+ 5796 573
+ 10058 1
= 10059 9828
imp 10060 89
all 10061
imp 10062 89
= 10004 10058
imp 10064 89
all 10065
imp 10066 89
+ 6108 1123
= 10021 10068
imp 10069 89
all 10070
imp 10071 89
+ 10068 1
= 10073 5
imp 10074 89
all 10075
imp 10076 89
imp 10077 10036
imp 10072 10078
+ 578 571
spec 10053 10080 10055
spec 10079 582 10081
+ 5796 571
+ 10083 1
= 10084 10058
imp 10085 89
all 10086
imp 10087 89
= 10004 10083
imp 10089 89
all 10090
imp 10091 89
+ 6108 573
= 10021 10093
imp 10094 89
all 10095
imp 10096 89
+ 10093 1
= 10098 5
imp 10099 89
all 10100
imp 10101 89
imp 10102 10036
imp 10097 10103
+ 578 293
spec 10053 10105 10055
spec 10104 10080 10106
= 10054 10105
= 10003 1
imp 10109 10036
spec 120 10054 1681
spec 10110 10105 10111
= 1 10083
addS 578 122
law 10114
refl 10105
law 10116
subst 10113 10105 10054 10115 10117
mp 10108 10112 10118
mp 10092 10107 10119
+ 5796 1
= 10121 5796
imp 10122 89
all 10123
imp 10124 89
+ 6108 1
= 10126 6108
imp 10127 89
all 10128
imp 10129 89
+ 6108 5
= 10098 10131
imp 10132 89
all 10133
imp 10134 89
imp 6888 10135
imp 10130 10136
+ 10039 1
= 10138 10039
imp 10139 89
all 10140
imp 10141 89
+ 10039 17
+ 10143 1
+ 10039 5
= 10144 10145
imp 10146 89
all 10147
imp 10148 89
imp 118 10149
imp 10142 10150
all 10151
+ 5128 1
= 10153 122
imp 10154 89
all 10155
imp 10156 89
+ 5128 17
+ 10158 1
= 10159 145
imp 10160 89
all 10161
imp 10162 89
imp 118 10163
imp 10157 10164
all 10165
all 10166
spec 154 578 1681
spec 10167 578 10168
spec 10152 293 10169
spec 10137 571 10170
spec 102 578 1681
mp 10125 10171 10172
mp 577 10173 1681
mp 10088 10120 10174
mp 10067 10082 10175
+ 1198 1
= 10177 9828
imp 10178 89
all 10179
imp 10180 89
= 10059 1198
imp 10182 89
all 10183
imp 10184 89
= 10073 10022
imp 10186 89
all 10187
imp 10188 89
+ 10022 1
= 10190 5
imp 10191 89
all 10192
imp 10193 89
imp 10194 10077
imp 10189 10195
+ 10039 1899
+ 10197 1
= 10198 17
imp 10199 89
all 10200
imp 10201 89
= 10198 5
imp 10203 89
all 10204
imp 10205 89
imp 118 10206
imp 10202 10207
all 10208
spec 135 10080 1681
spec 10209 581 10210
spec 10196 582 10211
* 573 178
+ 10213 1
= 10214 1198
imp 10215 89
all 10216
imp 10217 89
= 10059 10213
imp 10219 89
all 10220
imp 10221 89
* 1123 293
= 10073 10223
imp 10224 89
all 10225
imp 10226 89
+ 10223 1
= 10228 5
imp 10229 89
all 10230
imp 10231 89
imp 10232 10077
imp 10227 10233
* 571 6
spec 10209 10235 10210
spec 10234 581 10236
= 10080 10235
= 10058 1
imp 10239 10077
spec 120 10080 1681
spec 10240 10235 10241
= 1 10213
mulS 571 5
law 10244
refl 10235
law 10246
subst 10243 10235 10080 10245 10247
mp 10238 10242 10248
mp 10222 10237 10249
= 10228 1479
imp 10251 89
all 10252
imp 10253 89
imp 4732 10254
imp 6107 10255
= 5026 1899
imp 10257 89
all 10258
imp 10259 89
* 1899 17
+ 10261 1
= 10262 2178
imp 10263 89
all 10264
imp 10265 89
imp 118 10266
imp 10260 10267
all 10268
= 5039 122
imp 10270 89
all 10271
imp 10272 89
* 2119 17
+ 10274 1
= 10275 158
imp 10276 89
all 10277
imp 10278 89
imp 118 10279
imp 10273 10280
all 10281
all 10282
spec 167 571 1681
spec 10283 571 10284
spec 10269 6 10285
spec 10256 1 10286
mp 6103 10287 6141
mp 196 10288 1681
mp 10218 10250 10289
mp 10185 10212 10290
= 582 582
spec 10179 17 1681
mp 10292 10293 9942
intro 10294
mp 10181 10291 10295
mp 10063 10176 10296
mp 10018 10057 10297
= 582 579
= 9828 1
imp 10300 10032
spec 120 582 1681
spec 10301 579 10302
= 1 9813
refl 579
law 10305
subst 10304 579 374 1681 10306
subst 10300 374 579 10307 1681
mp 10299 10303 10308
mp 10014 10298 10309
mp 10008 10009 10310
intro 10311
spec 569 1 1681
spec 568 5 10313
mp 743 10314 1681
mp 196 10312 10315
intro 10316
dne 10317
intro 10318
intro 10319
intro 10320
gen 10321
gen 10322
gen 10323
gen 10324
gen 10325
gen 10326
mp 592 10002 10327
intro 10328
imp 2017 89
spec 220 1 1681
spec 219 5 10331
imp 282 274
spec 216 5 1681
spec 10333 1 10334
mp 210 10335 1681
mp 214 10332 10336
subst 2017 1 5 1681 2057
mp 114 2016 10338
mp 118 1681 10339
intro 10340
mp 10330 10337 10341
intro 10342
gen 10343
gen 10344
mp 570 10329 10345
intro 10346
+ 5 327
= 10348 137
spec 9331 327 1681
* 5 438
+ 17 10351
= 10352 1
spec 7029 327 7030
subst 10353 328 137 9773 10354
mp 10349 10350 10355
intro 10356
mp 9333 1681 10357
intro 10358
gen 10359
mp 331 9765 10360
intro 10361
dne 10362
intro 10363
gen 10364
gen 10365
gen 10366
gen 10367
mp 567 10347 10368
intro 10369
* 6 374
s 10371
* 10372 1
* 7113 17
s 10374
= 10373 10375
imp 10376 89
all 10377
imp 10378 89
imp 7177 10379
all 10380
imp 10381 89
all 10382
imp 214 378
imp 239 10384
all 10385
* 6 522
s 10387
* 10388 1
* 845 17
s 10390
= 10389 10391
imp 10392 89
all 10393
imp 10394 89
imp 433 10395
all 10396
imp 10397 89
all 10398
imp 10399 89
imp 10386 10400
imp 369 10401
spec 452 17 1681
spec 10402 5 10403
mp 503 10404 1681
mp 510 10405 1681
+ 7118 122
= 5 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 9644 10412
imp 10413 89
imp 709 8893
imp 693 10415
all 10416
all 10417
imp 10418 89
imp 10414 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
s 9767
* 437 374
+ 10426 17
* 10425 10427
+ 374 10428
= 10429 472
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 470 10434
imp 10435 89
* 7145 122
s 10437
* 7144 529
+ 10439 137
* 10438 10440
+ 529 10441
= 10442 531
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 528 10447
imp 10448 89
imp 538 10449
imp 521 10450
all 10451
all 10452
imp 10453 89
imp 10436 10454
imp 10455 89
s 318
* 312 137
+ 10458 5
* 10457 10459
+ 137 10460
spec 10422 10461 1681
= 25 437
imp 10463 89
all 10464
imp 10465 89
imp 131 4965
spec 185 5 1681
spec 10467 312 10468
= 138 437
imp 10470 89
all 10471
imp 10472 89
imp 2420 131
imp 6467 10474
spec 7241 122 7242
spec 10475 312 10476
mp 6429 10477 1681
+ 756 1
= 10479 437
imp 10480 89
all 10481
imp 10482 89
= 138 756
imp 10484 89
all 10485
imp 10486 89
= 2406 952
imp 10488 89
all 10489
imp 10490 89
+ 952 1
= 10492 5
imp 10493 89
all 10494
imp 10495 89
imp 10496 2420
imp 10491 10497
spec 2434 4606 2435
spec 10498 312 10499
= 122 4606
spec 2440 4606 2441
= 1 756
spec 56 122 1681
refl 4606
law 10505
subst 10503 4606 122 10504 10506
mp 10501 10502 10507
mp 10487 10500 10508
= 138 137
imp 10510 89
all 10511
imp 10512 89
= 226 293
imp 10514 89
all 10515
imp 10516 89
= 226 571
imp 10518 89
all 10519
imp 10520 89
= 10492 578
imp 10522 89
all 10523
imp 10524 89
imp 2420 10525
imp 10521 10526
= 226 573
imp 10528 89
all 10529
imp 10530 89
+ 4641 1
= 10532 1198
imp 10533 89
all 10534
imp 10535 89
imp 118 10536
imp 10531 10537
all 10538
= 10532 158
imp 10540 89
all 10541
imp 10542 89
imp 118 10543
imp 503 10544
all 10545
all 10546
spec 167 51 1681
spec 10547 178 10548
spec 10539 122 10549
spec 10527 122 10550
spec 230 17 1681
mp 10517 10551 10552
spec 102 122 1681
mp 10513 10553 10554
mp 10483 10509 10555
mp 10473 10478 10556
mp 10466 10469 10557
mp 470 1681 10558
* 1 10459
+ 10560 137
* 10561 313
+ 10562 5
= 10461 10563
spec 10431 10561 1681
s 480
* 10566 10427
+ 374 10567
* 1 10427
+ 10569 374
* 10570 438
+ 10571 17
= 10568 10572
s 9645
* 7112 522
+ 10575 5
* 10574 10576
+ 522 10577
* 1 10576
+ 10579 522
* 10580 7113
+ 10581 5
= 10578 10582
all 10583
s 9664
* 7144 17
+ 10586 5
* 10585 10587
+ 17 10588
* 1 10587
+ 10590 17
* 10591 7145
+ 10592 5
= 10589 10593
all 10594
all 10595
spec 465 312 1681
spec 10596 137 10597
spec 10584 5 10598
spec 10573 1 10599
mp 10564 10565 10600
intro 10601
mp 10433 10559 10602
intro 10603
mp 10436 1681 10604
= 9707 10441
imp 10606 89
all 10607
imp 10608 89
* 776 1
= 10610 5
imp 10611 89
all 10612
imp 10613 89
+ 700 5
= 10615 782
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 780 10620
imp 10621 89
imp 10614 10622
imp 789 10623
+ 10575 122
* 10375 10625
* 5324 1
= 10627 5
imp 10628 89
all 10629
imp 10630 89
+ 881 5
= 10632 8198
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 8197 10637
imp 10638 89
imp 10631 10639
imp 8205 10640
all 10641
* 7077 1
= 10643 5
imp 10644 89
all 10645
imp 10646 89
+ 888 5
= 10648 7083
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 7081 10653
imp 10654 89
imp 10647 10655
imp 7090 10656
all 10657
all 10658
+ 864 5
= 10660 472
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
imp 470 10665
imp 10666 89
imp 484 10667
imp 7459 10668
all 10669
all 10670
all 10671
spec 498 522 1681
spec 10672 374 10673
spec 10659 5 10674
spec 10642 1 10675
spec 10624 10626 10676
mp 538 10677 1681
= 9707 10438
imp 10679 89
all 10680
imp 10681 89
* 1123 529
s 10683
* 10684 137
s 10685
= 10610 10686
imp 10687 89
all 10688
imp 10689 89
* 10686 5
= 10610 10691
imp 10692 89
all 10693
imp 10694 89
imp 10690 10695
= 10627 17
imp 10697 89
all 10698
imp 10699 89
= 10627 69
imp 10701 89
all 10702
imp 10703 89
imp 10700 10704
all 10705
spec 259 10372 1681
spec 10706 10375 10707
spec 10696 10625 10708
= 7 522
imp 10710 89
all 10711
imp 10712 89
* 6 529
s 10714
* 10715 1
= 10716 10686
imp 10717 89
all 10718
imp 10719 89
imp 10713 10720
spec 10721 5 1681
mp 521 10722 1681
mp 10682 10709 10723
mp 10609 10678 10724
intro 10725
intro 10726
gen 10727
gen 10728
mp 10453 10605 10729
intro 10730
mp 10456 10462 10731
intro 10732
mp 10424 1681 10733
intro 10734
gen 10735
mp 10383 10406 10736
intro 10737
dne 10738
intro 10739
intro 10740
intro 10741
gen 10742
gen 10743
gen 10744
gen 10745
mp 562 10370 10746
intro 10747
mp 470 1681 1681
intro 10749
intro 10750
mp 478 1681 10751
intro 10752
dne 10753
mp 470 1681 10754
mp 476 1681 1681
intro 10756
intro 10757
mp 478 1681 10758
intro 10759
dne 10760
+ 522 17
= 10762 10407
imp 10763 89
all 10764
imp 10765 89
= 9645 17
imp 10767 89
all 10768
+ 529 122
+ 7150 137
= 10770 10771
imp 10772 89
all 10773
imp 10774 89
* 8 7113
+ 10776 122
= 10762 10777
spec 10773 8 1681
* 18 7145
+ 10780 137
= 3806 10781
* 5 7113
+ 10783 122
= 1 529
refl 522
law 10786
subst 10785 522 10784 1681 10787
* 17 7145
+ 10789 137
+ 10790 1
= 10791 10781
* 7145 5
= 1 10793
refl 9645
law 10795
subst 10794 9645 17 1681 10796
subst 2660 17 9645 10797 2662
+ 10790 10793
= 10799 1
* 137 374
* 1 10801
* 5 10801
+ 1257 122
+ 10803 10804
+ 5 10805
+ 2112 10806
+ 10802 10807
+ 1 10808
= 1 10781
= 10781 1
+ 10803 1257
+ 5 10812
+ 2112 10813
+ 10802 10814
+ 1 10815
+ 10816 122
* 374 522
* 5 10818
* 17 10818
+ 10820 4221
+ 17 10821
+ 1072 10822
+ 10819 10823
+ 5 10824
+ 10825 137
= 10826 1
+ 10815 122
+ 1 10828
+ 10824 137
+ 5 10830
= 10831 8
= 10830 1
+ 10814 122
+ 10802 10834
+ 10823 137
+ 10819 10836
+ 10819 1
= 10837 10838
= 10836 1
+ 10813 122
+ 2112 10841
+ 10822 137
+ 1072 10843
= 10844 2445
= 10843 1
+ 10812 122
+ 5 10847
+ 10821 137
+ 17 10849
= 10850 25
+ 10821 1
+ 4221 1
+ 10820 10853
= 10852 10854
* 522 529
* 122 10856
+ 10857 5
+ 10858 1
+ 10857 8
= 10859 10860
all 10861
spec 23 10803 1681
spec 10862 1257 10863
spec 10855 122 10864
refl 10848
law 10866
subst 10851 10847 10805 10865 10867
+ 10822 1
+ 17 10852
= 10869 10870
+ 122 8
= 169 10872
all 10873
spec 23 5 1681
spec 10874 10812 10875
spec 10871 122 10876
subst 10846 10848 10806 10868 10877
refl 10842
law 10879
subst 10845 10841 10806 10878 10880
+ 10823 1
+ 1072 10869
= 10882 10883
+ 2396 5
+ 10885 1
+ 2396 8
= 10886 10887
all 10888
spec 23 2112 1681
spec 10889 10813 10890
spec 10884 122 10891
subst 10840 10842 10807 10881 10892
refl 10835
law 10894
subst 10839 10834 10807 10893 10895
+ 10824 1
+ 10819 10882
= 10897 10898
* 17 10856
+ 10900 5
+ 10901 1
+ 10900 8
= 10902 10903
all 10904
spec 23 10802 1681
spec 10905 10814 10906
spec 10899 122 10907
subst 10833 10835 10808 10896 10908
refl 10829
law 10910
subst 10832 10828 10808 10909 10911
+ 10825 1
+ 5 10897
= 10913 10914
spec 23 1 1681
spec 22 10815 10916
spec 10915 122 10917
subst 10827 10829 10809 10912 10918
= 10781 8175
= 10780 1
+ 10801 374
+ 51 10922
* 13 10923
+ 5 17
+ 10818 522
+ 51 10926
* 10925 10927
= 10928 1
+ 10802 2112
+ 1 10930
+ 10931 10813
+ 10819 1072
+ 5 10933
+ 10934 10822
= 10935 1
+ 10930 10813
+ 1 10937
+ 10933 10822
+ 5 10939
= 10940 8
+ 10933 1
+ 10819 2445
= 10942 10943
spec 10905 2112 10906
spec 10944 10813 10945
refl 10938
law 10947
subst 10941 10937 10815 10946 10948
+ 10934 1
+ 5 10942
= 10950 10951
spec 22 10930 10916
spec 10952 10813 10953
subst 10936 10938 10816 10949 10954
* 1 10923
* 5 10923
+ 10956 10957
* 5 10927
* 17 10927
+ 10959 10960
= 10961 1
+ 10931 10957
+ 10934 10960
= 10964 10950
= 10960 1
* 5 10922
+ 1560 10967
* 17 51
* 17 10926
+ 10969 10970
= 10971 1
+ 5 10967
+ 17 10970
= 10974 25
+ 10818 1
* 17 10976
+ 10820 70
= 10977 10978
* 122 8
+ 158 248
= 10980 10981
all 10982
spec 74 5 1681
spec 10983 10801 10984
spec 10979 374 10985
refl 10973
law 10987
subst 10975 10967 10812 10986 10988
+ 1 10970
= 10971 10990
refl 10968
law 10992
subst 10991 1560 5 3511 10993
subst 10972 10973 10813 10989 10994
* 17 226
+ 10969 70
= 10996 10997
spec 10983 51 10984
spec 10998 10922 10999
subst 10966 10968 10813 10995 11000
refl 10963
law 11002
subst 10965 10957 10813 11001 11003
+ 1 10960
= 10961 11005
= 10959 1
* 1 10922
+ 52 11008
* 5 10926
+ 1560 11010
= 11011 1
+ 1 11008
+ 5 11010
= 11014 8
* 5 10976
+ 10819 59
= 11016 11017
spec 74 1 1681
spec 73 10801 11019
spec 11018 374 11020
refl 11013
law 11022
subst 11015 11008 10930 11021 11023
+ 1 11010
= 11011 11025
spec 53 1 1681
refl 11009
law 11028
subst 11026 52 1 11027 11029
subst 11012 11013 10931 11024 11030
* 5 226
+ 1560 59
= 11032 11033
spec 73 51 11019
spec 11034 10922 11035
subst 11007 11009 10931 11031 11036
refl 10958
law 11038
subst 11006 10956 10931 11037 11039
subst 10962 10963 10932 11004 11040
* 10925 1
+ 59 70
= 11042 11043
spec 80 1 1681
spec 79 5 11045
spec 11044 10923 11046
subst 10929 10958 10932 11041 11047
subst 10929 10932 10816 10955 11048
* 13 7113
* 10925 7145
= 11051 11042
= 7145 1
+ 10922 51
+ 10926 51
= 11055 1
+ 51 374
+ 10801 11057
+ 10818 226
+ 51 10976
= 11059 11060
+ 10856 8
+ 10856 1
+ 5 11063
= 11062 11064
all 11065
spec 34 10801 1681
spec 11066 51 11067
spec 11061 374 11068
+ 10801 3849
+ 522 51
+ 10818 11071
= 11072 10976
+ 1 522
= 2423 11074
spec 15 374 1681
spec 11075 51 11076
refl 11070
law 11078
subst 11073 3849 11057 11077 11079
+ 10926 1
+ 10818 2423
= 11081 11082
+ 10856 5
+ 11084 1
= 11085 11062
all 11086
spec 23 10801 1681
spec 11087 374 11088
spec 11083 51 11089
subst 11056 11070 11058 11080 11090
subst 11056 11058 10923 11069 11091
s 10922
= 1 11055
+ 10922 0
s 11095
+ 10926 0
s 11097
= 11098 203
add0 10922
law 11100
refl 11096
law 11102
subst 11099 11095 10922 11101 11103
addS 10922 0
law 11105
subst 11056 11096 11093 11104 11106
refl 11054
law 11108
subst 11094 11054 11093 11107 11109
= 7145 203
= 7144 1
* 3835 374
* 11057 522
= 11114 1
+ 374 10801
spec 11075 10801 11076
+ 952 10801
+ 829 10818
+ 1 10818
= 11119 11120
spec 56 374 1681
refl 11118
law 11123
subst 11121 952 374 11122 11124
* 11057 1
+ 55 2927
= 11126 11127
spec 8450 137 8451
spec 11128 374 11129
subst 11115 11118 11116 11125 11130
subst 11115 11116 10922 11117 11131
= 7144 2205
= 573 1
= 1 3849
= 3849 1
+ 137 0
s 11137
= 3438 203
add0 137
law 11140
refl 11138
law 11142
subst 11139 11137 137 11141 11143
addS 137 0
law 11145
subst 11136 11138 571 11144 11146
refl 3847
law 11148
subst 11135 3847 571 11147 11149
subst 11134 3847 3835 3852 11150
refl 7112
law 11152
subst 11133 571 3835 11151 11153
subst 11112 11113 10922 11132 11154
refl 7113
law 11156
subst 11111 7112 10922 11155 11157
subst 11053 11093 11054 11110 11158
subst 11053 11054 10923 11092 11159
refl 11050
law 11161
subst 11052 7113 10923 11160 11162
= 10780 7150
refl 10776
law 11165
subst 11164 8 13 7031 11166
subst 10921 11050 10924 11163 11167
subst 10921 10924 10816 11049 11168
refl 10777
law 11170
subst 10920 10776 10816 11169 11171
subst 10811 10817 10809 10919 11172
subst 10810 10777 10809 11173 11171
+ 10806 10931
+ 4221 137
+ 10820 11176
+ 17 11177
+ 11178 10934
= 11179 1
+ 2112 10805
+ 10802 11181
+ 1 11182
+ 5 11183
+ 1072 11177
+ 10819 11185
+ 5 11186
+ 17 11187
= 11188 1
+ 5 11182
+ 1 11190
+ 17 11186
+ 5 11192
= 11193 8
= 11192 1
+ 5 11181
+ 10802 11196
+ 17 11185
+ 10819 11198
= 11199 10838
+ 17 2445
+ 1072 25
= 11201 11202
+ 5 123
= 10872 11204
all 11205
spec 34 5 1681
spec 11206 2112 11207
spec 11203 10805 11208
refl 11197
law 11210
subst 11200 11196 10807 11209 11211
+ 17 10838
+ 10819 25
= 11213 11214
spec 11206 10802 11207
spec 11215 11181 11216
subst 11195 11197 10808 11212 11217
refl 11191
law 11219
subst 11194 11190 10808 11218 11220
spec 11206 1 11207
spec 32 11182 11222
subst 11189 11191 10809 11221 11223
+ 10805 10931
+ 5 11225
+ 11177 10934
+ 17 11227
= 11228 25
= 11227 1
+ 2112 10804
+ 10802 11231
+ 1 11232
+ 10803 11233
+ 1072 11176
+ 10819 11235
+ 5 11236
+ 10820 11237
= 11238 1
+ 10803 11232
+ 1 11240
+ 10820 11236
+ 5 11242
= 11243 8
= 11242 1
+ 10803 11231
+ 10802 11246
+ 10820 11235
+ 10819 11248
= 11249 10838
+ 10820 2445
+ 10820 1
+ 1072 11252
= 11251 11253
+ 10857 1
+ 5 11255
= 10860 11256
all 11257
spec 34 10803 1681
spec 11258 2112 11259
spec 11254 10804 11260
refl 11247
law 11262
subst 11250 11246 11181 11261 11263
+ 10820 10838
+ 10819 11252
= 11265 11266
spec 11258 10802 11259
spec 11267 11231 11268
subst 11245 11247 11182 11264 11269
refl 11241
law 11271
subst 11244 11240 11182 11270 11272
+ 10820 8
+ 5 11252
= 11274 11275
spec 11258 1 11259
spec 11276 11232 11277
subst 11239 11241 11183 11273 11278
+ 10804 10931
+ 10803 11280
+ 11176 10934
+ 10820 11282
= 11283 11252
= 11282 1
+ 2112 122
+ 10802 11286
+ 1 11287
+ 1257 11288
+ 1072 137
+ 10819 11290
+ 5 11291
+ 4221 11292
= 11293 1
+ 1257 11287
+ 1 11295
+ 4221 11291
+ 5 11297
= 11298 8
= 11297 1
+ 1257 11286
+ 10802 11301
+ 4221 11290
+ 10819 11303
= 11304 10838
+ 4221 2445
+ 1072 10853
= 11306 11307
+ 4344 8
+ 4344 1
+ 5 11310
= 11309 11311
all 11312
spec 34 1257 1681
spec 11313 2112 11314
spec 11308 122 11315
refl 11302
law 11317
subst 11305 11301 11231 11316 11318
+ 4221 10838
+ 10819 10853
= 11320 11321
spec 11313 10802 11314
spec 11322 11286 11323
subst 11300 11302 11232 11319 11324
refl 11296
law 11326
subst 11299 11295 11232 11325 11327
+ 4221 8
+ 5 10853
= 11329 11330
spec 11313 1 11314
spec 11331 11287 11332
subst 11294 11296 11233 11328 11333
+ 122 10931
+ 1257 11335
+ 137 10934
+ 4221 11337
= 11338 10853
= 11337 1
+ 122 10930
+ 1 11341
+ 137 10933
+ 5 11343
= 11344 8
= 11343 1
+ 122 2112
+ 10802 11347
+ 137 1072
+ 10819 11349
= 11350 10838
= 138 8175
spec 15 122 1681
spec 11352 2112 11353
refl 11348
law 11355
subst 11351 11347 11286 11354 11356
+ 137 10838
+ 10819 138
= 11358 11359
+ 374 8
+ 5 2406
= 11361 11362
all 11363
spec 34 122 1681
spec 11364 10802 11365
spec 11360 2112 11366
subst 11346 11348 11287 11357 11367
refl 11342
law 11369
subst 11345 11341 11287 11368 11370
spec 11364 1 11365
spec 3842 10930 11372
subst 11340 11342 11288 11371 11373
refl 11336
law 11375
subst 11339 11335 11288 11374 11376
+ 11176 1
+ 4221 138
= 11378 11379
+ 4344 5
+ 11381 1
= 11382 11309
all 11383
spec 23 1257 1681
spec 11384 122 11385
spec 11380 10931 11386
subst 11285 11336 11289 11377 11387
subst 11285 11289 11233 11334 11388
refl 11281
law 11390
subst 11284 11280 11233 11389 11391
+ 11177 1
+ 10820 11378
= 11393 11394
spec 10862 10804 10863
spec 11395 10931 11396
subst 11230 11281 11234 11392 11397
subst 11230 11234 11183 11279 11398
refl 11226
law 11400
subst 11229 11225 11183 11399 11401
+ 11178 1
+ 17 11393
= 11403 11404
spec 10874 10805 10875
spec 11405 10931 11406
subst 11180 11226 11184 11402 11407
subst 11180 11184 10809 11224 11408
+ 10806 9645
+ 11178 10793
= 11411 11403
= 10793 1
* 10923 1
* 10927 5
= 11415 1
* 10922 1
+ 55 11417
* 10926 5
+ 1053 11419
= 11420 1
+ 1 11417
+ 5 11419
= 11423 8
= 11419 1
* 10801 1
+ 11426 2927
* 10818 5
* 522 5
+ 11428 11429
= 11430 1
+ 10802 2927
+ 10819 11429
= 11433 10838
* 522 1
= 11435 2205
spec 66 374 1681
spec 11436 1 11437
refl 11432
law 11439
subst 11434 2927 2112 11438 11440
+ 1 11429
= 11430 11442
= 11428 1
* 137 2112
* 374 1072
= 11446 1
* 3711 374
* 1257 1
* 5 2927
= 11449 11450
spec 85 137 3707
spec 11451 374 11452
* 2922 374
* 3722 522
= 11455 2205
= 2927 2112
spec 66 137 1681
spec 11457 1 11458
refl 11454
law 11460
subst 11456 2922 3711 11459 11461
= 1 11455
* 11429 1
* 522 59
= 11464 11465
all 11466
spec 86 137 1681
spec 11467 1 11468
spec 3725 374 11469
subst 11463 11454 11445 11470 11461
subst 11447 11454 11448 11462 11471
subst 11447 11448 10802 11453 11472
* 137 2927
* 374 11429
= 11475 2927
refl 11474
law 11477
subst 11476 2927 2112 11438 11478
* 10818 1
* 374 11435
= 11480 11481
spec 11467 374 11468
spec 11482 1 11483
subst 11444 11474 11445 11479 11484
subst 11444 11445 10802 11473 11485
refl 11427
law 11487
subst 11443 11426 10802 11486 11488
subst 11431 11432 10930 11441 11489
* 10926 1
+ 11480 11435
= 11491 11492
* 11084 1
* 10856 1
+ 11495 59
= 11494 11496
all 11497
spec 80 10801 1681
spec 11498 374 11499
spec 11493 1 11500
subst 11425 11427 10930 11490 11501
refl 11422
law 11503
subst 11424 11417 10930 11502 11504
+ 1 11419
= 11420 11506
refl 11418
law 11508
subst 11507 55 1 1739 11509
subst 11421 11422 10931 11505 11510
* 10927 1
+ 55 11491
= 11512 11513
spec 8450 10922 8451
spec 11514 1 11515
subst 11416 11418 10931 11511 11516
= 10793 64
subst 11518 7113 10923 11160 10796
subst 11413 11414 10931 11517 11519
refl 11410
law 11521
subst 11412 9645 10931 11520 11522
+ 1 10793
= 10799 11524
= 10790 1
= 10790 8175
= 10789 1
= 10789 70
refl 10783
law 11530
subst 11529 7113 10923 11160 11531
subst 11528 10957 10813 11001 11532
refl 10784
law 11534
subst 11527 10783 10813 11533 11535
subst 11526 10841 10806 10878 11536
+ 10784 9645
refl 11538
law 11539
subst 11525 10784 10806 11537 11540
subst 10800 11410 11175 11523 11541
subst 10800 11175 10809 11409 11542
subst 10800 10809 10777 11174 11543
subst 10792 9645 17 10798 11544
subst 10782 10784 522 10788 11545
mp 10778 10779 11546
intro 11547
mp 10775 1681 11548
intro 11549
gen 11550
mp 10769 1681 11551
intro 11552
dne 11553
mp 10766 1681 11554
intro 11555
gen 11556
mp 475 10761 11557
intro 11558
dne 11559
mp 489 10755 11560
intro 11561
intro 11562
intro 11563
gen 11564
gen 11565
gen 11566
gen 11567
gen 11568
mp 499 10748 11569
intro 11570
+ 3434 17
* 676 11572
+ 122 11573
= 11574 1
* 1 5570
* 17 122
* 1 11577
* 122 122
* 17 11579
* 1 11580
+ 17 11577
+ 5 11582
+ 11581 11583
+ 11578 11584
+ 11576 11585
+ 64 11586
* 5 11572
+ 11588 122
* 11589 571
+ 11590 17
= 1 11591
= 11591 1
+ 11581 11582
+ 11578 11594
+ 11576 11595
+ 64 11596
+ 11597 5
* 5 17
* 5 4470
* 5 1740
* 137 137
* 122 11602
* 5 11603
+ 122 1740
+ 11604 11605
+ 11601 11606
+ 11600 11607
+ 11599 11608
+ 11609 17
= 11610 1
+ 11596 5
+ 64 11612
+ 11608 17
+ 11599 11614
+ 11599 1
= 11615 11616
= 11614 1
+ 11595 5
+ 11576 11619
+ 11607 17
+ 11600 11621
+ 11600 1
= 11622 11623
= 11621 1
+ 11594 5
+ 11578 11626
+ 11606 17
+ 11601 11628
+ 11601 1
= 11629 11630
= 11628 1
+ 11582 5
+ 11581 11633
+ 11605 17
+ 11604 11635
+ 11604 1
= 11636 11637
= 11635 1
+ 5 11577
+ 17 11640
+ 122 25
+ 17 123
= 11642 11643
spec 3843 5 3844
spec 11644 11577 11645
+ 11577 5
+ 17 11647
+ 1740 17
+ 122 11649
= 11650 123
+ 1740 1
+ 1 1740
= 11652 11653
spec 15 11577 1681
spec 11654 5 11655
refl 11648
law 11657
subst 11651 11647 11640 11656 11658
+ 11605 1
+ 122 11652
= 11660 11661
spec 3862 11577 3863
spec 11662 5 11663
subst 11639 11648 11641 11659 11664
subst 11639 11641 11583 11646 11665
refl 11634
law 11667
subst 11638 11633 11583 11666 11668
+ 11606 1
+ 11604 11660
= 11670 11671
* 374 374
* 137 11673
* 17 11674
+ 11675 5
+ 11676 1
+ 11675 8
= 11677 11678
all 11679
spec 23 11581 1681
spec 11680 11582 11681
spec 11672 5 11682
subst 11632 11634 11584 11669 11683
refl 11627
law 11685
subst 11631 11626 11584 11684 11686
+ 11607 1
+ 11601 11670
= 11688 11689
* 17 10801
+ 11691 5
+ 11692 1
+ 11691 8
= 11693 11694
all 11695
spec 23 11578 1681
spec 11696 11594 11697
spec 11690 5 11698
subst 11625 11627 11585 11687 11699
refl 11620
law 11701
subst 11624 11619 11585 11700 11702
+ 11608 1
+ 11600 11688
= 11704 11705
* 17 1329
+ 11707 5
+ 11708 1
+ 11707 8
= 11709 11710
all 11711
spec 23 11576 1681
spec 11712 11595 11713
spec 11706 5 11714
subst 11618 11620 11586 11703 11715
refl 11613
law 11717
subst 11617 11612 11586 11716 11718
+ 11609 1
+ 11599 11704
= 11720 11721
+ 11647 1
+ 11577 8
= 11723 11724
all 11725
spec 23 64 1681
spec 11726 11596 11727
spec 11722 5 11728
subst 11611 11613 11587 11719 11729
= 11591 42
= 11590 1
+ 11578 17
+ 64 11733
* 11734 3779
+ 11601 122
+ 11599 11736
* 11737 3835
= 11738 1
+ 64 11576
+ 11740 11595
+ 11599 11600
+ 11742 1
+ 11599 11623
= 11743 11744
spec 11726 11576 11727
spec 11745 11595 11746
* 64 3779
* 11733 3779
+ 11748 11749
* 11599 3835
* 11736 3835
+ 11751 11752
= 11753 1
+ 11740 11749
+ 11742 11752
= 11756 11743
= 11752 1
+ 11578 11581
+ 11759 11582
+ 11601 11604
+ 11761 1
+ 11601 11637
= 11762 11763
spec 11696 11581 11697
spec 11764 11582 11765
* 11578 3779
* 17 3779
+ 11767 11768
* 11601 3835
* 122 3835
+ 11770 11771
= 11772 1
+ 11759 11768
+ 11761 11771
= 11775 11762
= 11771 1
+ 10969 11577
+ 1860 1740
= 11779 11653
spec 53 17 1681
refl 11778
law 11782
subst 11780 10969 17 11781 11783
* 122 226
+ 1860 248
= 11785 11786
* 137 8
+ 3008 2922
= 11788 11789
all 11790
spec 74 17 1681
spec 11791 51 11792
spec 11787 122 11793
subst 11777 11778 11582 11784 11794
refl 11774
law 11796
subst 11776 11768 11582 11795 11797
+ 1 11771
= 11772 11799
= 11770 1
* 11578 51
* 11578 122
+ 11802 11803
* 11601 51
* 11601 137
+ 11805 11806
= 11807 1
+ 11578 11803
+ 11601 11806
= 11810 11630
= 11806 1
* 11577 122
* 1 11813
* 1740 137
* 5 11815
= 11816 59
* 1740 1
* 122 2922
= 11818 11819
all 3721
spec 86 17 1681
spec 11821 122 11822
spec 11820 122 11823
refl 11814
law 11825
subst 11817 11813 11580 11824 11826
* 11601 1
* 5 11818
= 11828 11829
spec 85 11577 3707
spec 11830 122 11831
subst 11812 11814 11581 11827 11832
refl 11809
law 11834
subst 11811 11803 11581 11833 11835
+ 1 11806
= 11807 11837
spec 53 11578 1681
refl 11804
law 11840
subst 11838 11802 11578 11839 11841
subst 11808 11809 11759 11836 11842
* 11601 226
+ 11805 11828
= 11844 11845
* 11691 8
* 11691 5
* 11691 1
+ 11848 11849
= 11847 11850
all 11851
spec 74 11578 1681
spec 11852 51 11853
spec 11846 122 11854
subst 11801 11804 11759 11843 11855
refl 11769
law 11857
subst 11800 11767 11759 11856 11858
subst 11773 11774 11760 11798 11859
* 11736 1
+ 11828 248
= 11861 11862
* 11692 1
+ 11849 59
= 11864 11865
all 11866
spec 80 11578 1681
spec 11867 17 11868
spec 11863 3779 11869
subst 11758 11769 11760 11860 11870
subst 11758 11760 11595 11766 11871
refl 11755
law 11873
subst 11757 11749 11595 11872 11874
+ 1 11752
= 11753 11876
= 11751 1
* 64 51
* 64 122
+ 11879 11880
* 11599 51
* 11599 137
+ 11882 11883
= 11884 1
+ 64 11880
+ 11599 11883
= 11887 11616
* 11599 1
* 5 70
= 11889 11890
spec 85 5 3707
spec 11891 122 11892
refl 11886
law 11894
subst 11888 11880 11576 11893 11895
+ 1 11883
= 11884 11897
spec 53 64 1681
refl 11881
law 11900
subst 11898 11879 64 11899 11901
subst 11885 11886 11740 11896 11902
* 11599 226
+ 11882 11889
= 11904 11905
* 11577 8
* 11577 5
* 11577 1
+ 11908 11909
= 11907 11910
all 11911
spec 74 64 1681
spec 11912 51 11913
spec 11906 122 11914
subst 11878 11881 11740 11903 11915
refl 11750
law 11917
subst 11877 11748 11740 11916 11918
subst 11754 11755 11741 11875 11919
* 11737 1
+ 11889 11861
= 11921 11922
* 11647 1
+ 11909 59
= 11924 11925
all 11926
spec 80 64 1681
spec 11927 11733 11928
spec 11923 3779 11929
subst 11739 11750 11741 11920 11930
subst 11739 11741 11597 11747 11931
* 11734 293
* 11737 571
= 11934 11921
= 571 1
spec 11352 51 11353
= 1 3847
= 3847 1
= 11138 203
add0 122
law 11941
refl 3814
law 11943
subst 11940 3544 122 11942 11944
addS 122 0
law 11946
subst 11939 3814 293 11945 11947
refl 3810
law 11949
subst 11938 3810 293 11948 11950
subst 11936 3810 3779 11937 11951
refl 11933
law 11953
subst 11935 293 3779 11952 11954
* 1 571
= 11590 11956
= 11589 1
+ 64 11578
+ 11959 17
+ 11599 11601
+ 11961 1
+ 11599 11630
= 11962 11963
spec 11726 11578 11727
spec 11964 17 11965
= 11589 3806
= 11588 1
* 1 11640
* 5 25
+ 11599 59
= 11970 11971
spec 73 5 11019
spec 11972 11577 11973
= 11588 59
= 11572 1
= 11572 42
spec 3712 17 3713
refl 455
law 11979
subst 11977 358 11577 11978 11980
subst 11976 11647 11640 11656 11981
refl 458
law 11983
subst 11975 455 11640 11982 11984
subst 11968 11969 11959 11974 11985
refl 459
law 11987
subst 11967 458 11959 11986 11988
subst 11958 11960 11734 11966 11989
refl 460
law 11991
subst 11957 459 11734 11990 11992
subst 11732 11933 11735 11955 11993
subst 11732 11735 11597 11932 11994
refl 461
law 11996
subst 11731 460 11597 11995 11997
subst 11593 11598 11587 11730 11998
subst 11592 461 11587 11999 11997
+ 11581 11640
+ 11578 12001
+ 11576 12002
+ 64 12003
+ 17 12004
+ 17 1740
+ 11604 12006
+ 11601 12007
+ 11600 12008
+ 11599 12009
+ 122 12010
= 12011 1
+ 17 12003
+ 64 12013
+ 122 12009
+ 11599 12015
= 12016 11616
= 12015 1
+ 17 12002
+ 11576 12019
+ 122 12008
+ 11600 12021
= 12022 11623
= 12021 1
+ 17 12001
+ 11578 12025
+ 122 12007
+ 11601 12027
= 12028 11630
= 12027 1
+ 11581 11641
+ 122 12006
+ 11604 12032
= 12033 11637
refl 12031
law 12035
subst 12034 11641 11583 11646 12036
+ 122 11637
+ 11604 123
= 12038 12039
spec 3843 11581 3844
spec 12040 11640 12041
subst 12030 12031 11584 12037 12042
refl 12026
law 12044
subst 12029 12025 11584 12043 12045
+ 122 11630
+ 11601 123
= 12047 12048
spec 3843 11578 3844
spec 12049 12001 12050
subst 12024 12026 11585 12046 12051
refl 12020
law 12053
subst 12023 12019 11585 12052 12054
+ 122 11623
+ 11600 123
= 12056 12057
spec 3843 11576 3844
spec 12058 12002 12059
subst 12018 12020 11586 12055 12060
refl 12014
law 12062
subst 12017 12013 11586 12061 12063
+ 122 11616
+ 11599 123
= 12065 12066
spec 3843 64 3844
spec 12067 12003 12068
subst 12012 12014 11587 12064 12069
= 11574 123
= 11573 1
+ 1 1225
+ 51 12073
* 12074 11640
+ 5 3703
+ 51 12076
* 12077 12006
= 12078 1
+ 11576 11759
+ 64 12080
+ 11640 12081
+ 11600 11761
+ 11599 12083
+ 12006 12084
= 12085 1
+ 11581 11577
+ 11578 12087
+ 11576 12088
+ 64 12089
+ 5 12090
+ 11604 1740
+ 11601 12092
+ 11600 12093
+ 11599 12094
+ 17 12095
= 12096 1
+ 5 12089
+ 64 12098
+ 17 12094
+ 11599 12100
= 12101 11616
= 12100 1
+ 5 12088
+ 11576 12104
+ 17 12093
+ 11600 12106
= 12107 11623
= 12106 1
+ 5 12087
+ 11578 12110
+ 17 12092
+ 11601 12112
= 12113 11630
+ 17 11637
+ 11604 25
= 12115 12116
spec 11206 11581 11207
spec 12117 11577 12118
refl 12111
law 12120
subst 12114 12110 12001 12119 12121
+ 17 11630
+ 11601 25
= 12123 12124
spec 11206 11578 11207
spec 12125 12087 12126
subst 12109 12111 12002 12122 12127
refl 12105
law 12129
subst 12108 12104 12002 12128 12130
+ 17 11623
+ 11600 25
= 12132 12133
spec 11206 11576 11207
spec 12134 12088 12135
subst 12103 12105 12003 12131 12136
refl 12099
law 12138
subst 12102 12098 12003 12137 12139
+ 17 11616
+ 11599 25
= 12141 12142
spec 11206 64 11207
spec 12143 12089 12144
subst 12097 12099 12004 12140 12145
+ 11577 12081
+ 5 12147
+ 1740 12084
+ 17 12149
= 12150 25
= 12149 1
+ 11577 12080
+ 64 12153
+ 1740 12083
+ 11599 12155
= 12156 11616
= 12155 1
+ 11577 11759
+ 11576 12159
+ 1740 11761
+ 11600 12161
= 12162 11623
= 12161 1
+ 11577 11581
+ 11578 12165
+ 1740 11604
+ 11601 12167
= 12168 11630
spec 11654 11581 11655
refl 12166
law 12171
subst 12169 12165 12087 12170 12172
+ 1740 11630
+ 11601 11652
= 12174 12175
+ 10801 8
+ 10801 1
+ 5 12178
= 12177 12179
all 12180
spec 34 11577 1681
spec 12181 11578 12182
spec 12176 11581 12183
subst 12164 12166 12088 12173 12184
refl 12160
law 12186
subst 12163 12159 12088 12185 12187
+ 1740 11623
+ 11600 11652
= 12189 12190
spec 12181 11576 12182
spec 12191 11759 12192
subst 12158 12160 12089 12188 12193
refl 12154
law 12195
subst 12157 12153 12089 12194 12196
+ 1740 11616
+ 11599 11652
= 12198 12199
spec 12181 64 12182
spec 12200 12080 12201
subst 12152 12154 12090 12197 12202
refl 12148
law 12204
subst 12151 12147 12090 12203 12205
+ 12006 1
+ 17 11652
= 12207 12208
spec 10874 11577 10875
spec 12209 12081 12210
subst 12086 12148 12091 12206 12211
subst 12086 12091 12004 12146 12212
* 51 11640
* 12073 11640
+ 12214 12215
* 51 12006
* 12076 12006
+ 12217 12218
= 12219 1
+ 11640 12215
+ 12006 12218
= 12222 12207
= 12218 1
+ 11576 11581
+ 11959 12225
+ 11600 11604
+ 11961 12227
= 12228 1
+ 11578 12225
+ 64 12230
+ 11601 12227
+ 11599 12232
= 12233 11616
+ 11601 11623
+ 11600 11630
= 12235 12236
+ 11691 1
+ 5 12238
= 11694 12239
all 12240
spec 34 11578 1681
spec 12241 11576 12242
spec 12237 11581 12243
refl 12231
law 12245
subst 12234 12230 12080 12244 12246
spec 11964 12225 11965
subst 12229 12231 12081 12247 12248
* 1225 11640
+ 11969 12250
* 5 12006
* 3703 12006
+ 12252 12253
= 12254 1
+ 11959 12250
+ 11961 12253
= 12257 11962
= 12253 1
* 1225 5
* 1225 11577
+ 12260 12261
* 3703 17
* 3703 1740
+ 12263 12264
= 12265 1
+ 11576 12261
+ 11600 12264
= 12268 11623
= 12264 1
* 122 11577
* 1 12271
* 137 1740
* 5 12273
= 12274 59
= 12273 1
* 358 122
* 3434 137
= 12278 3711
refl 12277
law 12280
subst 12279 358 11577 11978 12281
= 1 12278
* 3434 1
* 137 248
= 12284 12285
spec 3726 17 3727
spec 12286 122 12287
subst 12283 12277 12271 12288 12281
subst 12276 12277 11813 12282 12289
subst 12276 11813 11580 11824 12290
refl 12272
law 12292
subst 12275 12271 11580 12291 12293
spec 3706 11577 3708
subst 12270 12272 11581 12294 12295
refl 12267
law 12297
subst 12269 12261 11581 12296 12298
+ 1 12264
= 12265 12300
= 12263 1
* 1 158
* 5 156
= 12304 59
spec 3712 5 3713
refl 12303
law 12307
subst 12305 158 5570 12306 12308
spec 3706 5 3708
subst 12302 12303 11576 12309 12310
refl 12262
law 12312
subst 12301 12260 11576 12311 12313
subst 12266 12267 12225 12299 12314
* 3703 25
+ 12263 3704
= 12316 12317
* 17 374
* 12319 8
* 12319 5
* 12319 1
+ 12321 12322
= 12320 12323
all 12324
spec 74 1225 1681
spec 12325 5 12326
spec 12318 11577 12327
subst 12259 12262 12225 12315 12328
refl 12256
law 12330
subst 12258 12250 12225 12329 12331
+ 1 12253
= 12254 12333
refl 12251
law 12335
subst 12334 11969 11959 11974 12336
subst 12255 12256 12226 12332 12337
* 12076 1
+ 59 3704
= 12339 12340
spec 79 1225 11045
spec 12341 11640 12342
subst 12224 12251 12226 12338 12343
subst 12224 12226 12081 12249 12344
refl 12221
law 12346
subst 12223 12215 12081 12345 12347
+ 1 12218
= 12219 12349
= 12217 1
* 51 11577
+ 1053 12352
* 51 1740
+ 4641 12354
= 12355 1
+ 5 12352
+ 17 12354
= 12358 25
spec 56 11577 1681
refl 12357
law 12361
subst 12359 12352 11577 12360 12362
+ 1 12354
= 12355 12364
spec 56 5 1681
refl 12353
law 12367
subst 12365 1053 5 12366 12368
subst 12356 12357 11640 12363 12369
* 51 25
+ 4641 55
= 12371 12372
* 51 8
+ 1053 55
= 12374 12375
all 12376
spec 74 51 1681
spec 12377 5 12378
spec 12373 11577 12379
subst 12351 12353 11640 12370 12380
refl 12216
law 12382
subst 12350 12214 11640 12381 12383
subst 12220 12221 12082 12348 12384
* 12077 1
+ 55 12339
= 12386 12387
spec 8450 12073 8451
spec 12388 11640 12389
subst 12079 12216 12082 12385 12390
subst 12079 12082 12004 12213 12391
* 12074 455
* 12077 11572
= 12394 12386
refl 12393
law 12396
subst 12395 455 11640 11982 12397
* 1 11572
= 11573 12399
= 676 1
+ 12073 51
+ 12076 51
= 12403 1
+ 51 1225
+ 1 12405
+ 5 226
+ 51 8
= 12407 12408
spec 34 1 1681
spec 33 51 12410
spec 12409 1225 12411
+ 1225 51
+ 1 12413
+ 3703 51
+ 5 12415
= 12416 8
+ 3703 1
+ 1 3703
= 12418 12419
spec 15 1225 1681
spec 12420 51 12421
refl 12414
law 12423
subst 12417 12413 12405 12422 12424
+ 12076 1
+ 5 12418
= 12426 12427
spec 22 1225 10916
spec 12428 51 12429
subst 12404 12414 12406 12425 12430
subst 12404 12406 12074 12412 12431
s 12073
= 1 12403
+ 12073 0
s 12435
+ 12076 0
s 12437
= 12438 203
add0 12073
law 12440
refl 12436
law 12442
subst 12439 12435 12073 12441 12443
addS 12073 0
law 12445
subst 12404 12436 12433 12444 12446
refl 12402
law 12448
subst 12434 12402 12433 12447 12449
= 676 203
= 578 1
* 3835 5
= 12453 1
+ 1053 3008
= 12455 1
+ 1 248
+ 5 3008
= 12458 8
refl 12457
law 12460
subst 12459 248 1225 3714 12461
+ 1 3008
= 12455 12463
refl 8444
law 12465
subst 12464 55 1 1739 12466
subst 12456 12457 12073 12462 12467
* 3835 1
+ 55 2922
= 12469 12470
spec 8450 122 8451
spec 12471 1 12472
subst 12454 8444 12073 12468 12473
= 578 64
refl 298
law 12476
subst 12475 293 3779 11952 12477
subst 12452 8443 12073 12474 12478
refl 454
law 12480
subst 12451 298 12073 12479 12481
subst 12401 12433 12402 12450 12482
subst 12401 12402 12074 12432 12483
refl 456
law 12485
subst 12400 454 12074 12484 12486
subst 12072 12393 12075 12398 12487
subst 12072 12075 12004 12392 12488
refl 457
law 12490
subst 12071 456 12004 12489 12491
subst 11575 12005 11587 12070 12492
subst 11575 11587 461 12000 12493
gen 12494
gen 12495
gen 12496
gen 12497
mp 466 11571 12498
intro 12499
imp 433 10379
all 12501
imp 12502 89
all 12503
imp 12504 89
imp 214 12505
all 12506
spec 12506 1 1681
spec 102 1 1681
mp 102 12508 12509
intro 12510
imp 297 10379
all 12512
imp 12513 89
all 12514
imp 12515 89
imp 389 12516
imp 12506 12517
all 12518
= 7 0
imp 12520 89
all 12521
imp 12522 89
imp 12523 444
all 12524
imp 12525 89
all 12526
imp 12527 89
imp 107 12528
ind 12506
* 6 122
s 12531
* 12532 1
* 313 0
s 12534
= 12533 12535
imp 12536 89
all 12537
imp 12538 89
imp 12523 12539
all 12540
spec 12526 0 1681
spec 191 1 1681
imp 107 196
imp 1071 12544
= 675 17
imp 12546 89
all 12547
imp 12548 89
imp 118 4732
imp 12549 12550
all 12551
spec 135 203 1681
spec 12552 0 12553
spec 12545 1 12554
mp 12523 12555 1681
mp 107 12556 8526
mp 190 12543 12557
intro 12558
dne 12559
intro 12560
gen 12561
mp 12541 12542 12562
intro 12563
intro 12564
mp 12529 12530 12565
spec 9604 5 9605
mp 112 12567 9607
mp 389 12568 1681
mp 214 1681 12569
= 7 571
imp 12571 89
all 12572
imp 12573 89
* 7145 17
s 12575
= 10389 12576
imp 12577 89
all 12578
imp 12579 89
imp 12574 12580
all 12581
imp 12582 89
all 12583
imp 12584 89
* 394 5
= 12586 10574
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
* 524 5
= 12593 10585
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
imp 7177 12600
imp 10513 12601
imp 9209 12602
imp 1531 12603
imp 6923 9256
imp 239 12605
all 12606
* 695 5
s 10610
= 12608 12609
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 389 12616
imp 9333 12617
imp 12607 12618
imp 9252 12619
all 12620
= 226 529
imp 12622 89
all 12623
imp 12624 89
= 59 700
imp 12626 89
all 12627
imp 12628 89
imp 373 12629
imp 239 12630
all 12631
* 1290 5
* 985 1
s 12634
= 12633 12635
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 389 12642
imp 385 12643
imp 12632 12644
imp 12625 12645
all 12646
all 12647
spec 410 122 1681
spec 12648 17 12649
spec 12621 17 12650
spec 12604 5 12651
mp 369 12652 1681
mp 381 12653 1681
mp 7165 12654 7167
mp 1311 12655 1681
= 7 573
imp 12657 89
all 12658
imp 12659 89
* 10684 17
s 12661
= 10716 12662
imp 12663 89
all 12664
imp 12665 89
imp 12660 12666
all 12667
imp 12668 89
all 12669
imp 12670 89
= 7 1123
imp 12672 89
all 12673
imp 12674 89
* 9470 1
* 9486 17
s 12677
= 12676 12678
imp 12679 89
all 12680
imp 12681 89
imp 12675 12682
all 12683
imp 12684 89
all 12685
imp 12686 89
* 137 12662
+ 12688 17
* 10684 12689
s 12690
= 10716 12691
imp 12692 89
all 12693
imp 12694 89
imp 12660 12695
all 12696
* 17 10574
+ 12698 1
spec 12685 12699 1681
* 1290 1
= 12701 5
imp 12702 89
all 12703
imp 12704 89
s 10793
* 10438 12706
* 122 12706
+ 12708 5
* 7145 12709
s 12710
= 1 12691
* 10684 1
s 12713
* 137 12714
+ 12715 1
* 10684 12716
s 12717
* 10686 12714
= 12718 12719
* 9486 1
s 12721
* 5 12722
+ 12723 1
* 9486 12724
s 12725
* 9486 5
s 12727
* 12728 12722
= 12726 12729
all 12730
spec 421 7145 1681
spec 12731 122 12732
spec 12720 5 12733
refl 12711
law 12735
subst 12712 12711 12707 12734 12736
= 1 137
imp 12738 89
* 10686 12662
= 10716 12740
imp 12741 89
all 12742
imp 12743 89
* 9486 374
s 12745
= 12701 12746
imp 12747 89
all 12748
imp 12749 89
* 12746 5
= 12701 12751
imp 12752 89
all 12753
imp 12754 89
imp 12750 12755
= 10643 17
imp 12757 89
all 12758
imp 12759 89
= 10643 69
imp 12761 89
all 12762
imp 12763 89
imp 12760 12764
all 12765
* 203 522
s 12767
spec 259 12768 1681
spec 12766 10438 12769
spec 12756 12706 12770
= 7 374
imp 12772 89
all 12773
imp 12774 89
= 12676 12746
imp 12776 89
all 12777
imp 12778 89
imp 10713 12779
spec 12780 1 1681
spec 219 137 10331
spec 262 1 1681
spec 261 137 12783
mp 12660 12784 1681
mp 8695 12782 12785
mp 12739 12786 1681
mp 12775 12781 12787
mp 10720 12771 12788
mp 12744 1681 12789
intro 12790
* 9486 122
s 12792
* 12746 12793
= 12676 12794
imp 12795 89
all 12796
imp 12797 89
subst 2017 1 137 1681 2057
* 1123 700
s 12800
* 12801 1
= 12802 5
imp 12803 89
all 12804
imp 12805 89
* 12706 10438
= 1 12740
* 10686 1
* 1 10686
= 12809 12810
spec 66 10438 1681
spec 12811 12706 12812
refl 12707
law 12814
subst 12808 12707 12807 12813 12815
* 5393 1
= 12817 12662
imp 12818 89
all 12819
imp 12820 89
= 12802 12793
imp 12822 89
all 12823
imp 12824 89
* 12793 5
= 12802 12826
imp 12827 89
all 12828
imp 12829 89
imp 12825 12830
* 1899 881
s 12832
* 12833 1
= 12834 17
imp 12835 89
all 12836
imp 12837 89
= 12834 69
imp 12839 89
all 12840
imp 12841 89
imp 12838 12842
all 12843
spec 259 5364 1681
spec 12844 12706 12845
spec 12831 10438 12846
* 5364 17
= 12848 12706
spec 12819 17 1681
mp 12849 12850 1681
intro 12851
mp 12821 12847 12852
subst 12806 12807 12707 12816 12853
subst 12798 137 1 12799 12854
mp 12744 1681 12855
intro 12856
mp 12739 12791 12857
intro 12858
dne 12859
subst 12705 12707 12711 12737 12860
intro 12861
gen 12862
mp 12697 12700 12863
intro 12864
mp 12687 1681 12865
intro 12866
gen 12867
mp 12589 1681 12868
intro 12869
dne 12870
mp 12671 1681 12871
intro 12872
gen 12873
mp 12592 12656 12874
intro 12875
dne 12876
mp 12585 1681 12877
intro 12878
gen 12879
mp 12504 12570 12880
intro 12881
dne 12882
intro 12883
intro 12884
gen 12885
mp 12519 12566 12886
mp 12507 12511 12887
intro 12888
intro 12889
gen 12890
gen 12891
mp 453 12500 12892
intro 12893
s 158
* 17 12895
+ 12896 5
* 122 12897
s 12898
= 12899 1
* 17 17
* 5 12901
* 1 12902
+ 4314 11599
+ 12903 12904
+ 51 12905
s 358
* 12907 12895
= 1 12908
= 12908 1
+ 51 11599
+ 51 4314
* 12911 12912
+ 51 11577
+ 51 5570
* 12914 12915
= 12916 1
+ 12903 11599
+ 12912 12918
* 5 11580
+ 12920 11577
+ 12915 12921
= 12922 1
+ 4314 12918
+ 51 12924
+ 5570 12921
+ 51 12926
= 12927 226
+ 12920 1
+ 5570 12929
+ 5570 1
+ 12920 12931
= 12930 12932
+ 4470 8
+ 4470 1
+ 5 12935
= 12934 12936
all 12937
spec 34 4314 1681
spec 12938 12903 12939
spec 12933 11599 12940
refl 12925
law 12942
subst 12928 12924 12905 12941 12943
+ 12915 1
+ 51 12931
= 12945 12946
+ 8446 1
= 12948 12408
all 12949
spec 23 51 1681
spec 12950 4314 12951
spec 12947 12918 12952
subst 12923 12925 12906 12944 12953
* 51 12912
* 11599 12912
+ 12955 12956
* 51 12915
* 11577 12915
+ 12958 12959
= 12960 1
+ 12912 12956
+ 12915 12959
= 12963 12945
= 12959 1
+ 11599 12903
+ 11577 1
+ 1 11577
= 12967 12968
spec 15 11599 1681
spec 12969 12903 12970
* 11599 4314
+ 11882 12972
* 11577 51
* 11577 5570
+ 12974 12975
= 12976 1
+ 11599 12972
+ 11577 12975
= 12979 12967
= 12975 1
* 1 12901
* 5 12982
* 5 11579
* 17 12984
= 12985 1
* 64 12901
spec 11891 12901 11892
* 59 12901
* 69 11579
* 1 11579
= 12990 12991
= 70 4314
spec 66 5 1681
spec 12993 1 12994
refl 12989
law 12996
subst 12992 59 64 12995 12997
= 1 12990
* 158 1
* 122 59
= 13000 13001
all 13002
spec 86 5 1681
spec 13003 1 13004
spec 84 12901 13005
subst 12999 12989 12983 13006 12997
subst 12986 12989 12987 12998 13007
subst 12986 12987 12903 12988 13008
* 17 4314
* 5 13010
* 122 5570
* 17 13012
= 13013 70
= 13012 1
* 4314 17
* 5570 1
* 5 248
= 13017 13018
spec 85 17 3707
spec 13019 17 13020
* 70 17
* 158 122
= 13023 1225
= 248 1225
spec 66 17 1681
spec 13025 1 13026
refl 13022
law 13028
subst 13024 70 4314 13027 13029
= 1 13023
spec 11821 1 11822
spec 13002 17 13032
subst 13031 13022 13010 13033 13029
subst 13015 13022 13016 13030 13034
subst 13015 13016 12982 13021 13035
refl 13011
law 13037
subst 13014 13010 12982 13036 13038
* 17 248
= 11909 13040
spec 13003 17 13004
spec 13041 4314 13042
subst 12981 13011 12983 13039 13043
subst 12981 12983 12903 13009 13044
refl 12978
law 13046
subst 12980 12972 12903 13045 13047
+ 1 12975
= 12976 13049
spec 53 11599 1681
refl 12973
law 13052
subst 13050 11882 11599 13051 13053
subst 12977 12978 12966 13048 13054
* 11577 226
+ 12974 11909
= 13056 13057
* 1740 8
* 1740 5
+ 13060 11818
= 13059 13061
all 13062
spec 74 11599 1681
spec 13063 51 13064
spec 13058 4314 13065
subst 12965 12973 12966 13055 13066
subst 12965 12966 12918 12971 13067
refl 12962
law 13069
subst 12964 12956 12918 13068 13070
+ 1 12959
= 12960 13072
= 12958 1
* 51 4314
+ 1844 13075
* 51 5570
+ 1844 13077
= 13078 1
+ 51 13075
+ 51 13077
= 13081 226
spec 56 4314 1681
refl 13080
law 13084
subst 13082 13075 4314 13083 13085
+ 1 13077
= 13078 13087
refl 13076
law 13089
subst 13088 1844 51 1845 13090
subst 13079 13080 12912 13086 13091
* 51 226
+ 1844 55
= 13093 13094
spec 12377 51 12378
spec 13095 4314 13096
subst 13074 13076 12912 13092 13097
refl 12957
law 13099
subst 13073 12955 12912 13098 13100
subst 12961 12962 12919 13071 13101
* 12914 1
+ 55 11909
= 13103 13104
spec 8450 11599 8451
spec 13105 12912 13106
subst 12917 12957 12919 13102 13107
subst 12917 12919 12906 12954 13108
* 12911 412
* 12914 12895
= 13111 13103
= 12895 1
+ 4314 51
+ 1 5570
= 12931 13115
spec 15 4314 1681
spec 13116 51 13117
s 4314
+ 5570 51
= 1 13120
= 13120 1
+ 4314 0
s 13123
+ 5570 0
s 13125
= 13126 203
add0 4314
law 13128
refl 13124
law 13130
subst 13127 13123 4314 13129 13131
addS 4314 0
law 13133
subst 13122 13124 13119 13132 13134
refl 13114
law 13136
subst 13121 13114 13119 13135 13137
= 12895 203
refl 412
law 13140
subst 13139 70 4314 13027 13141
subst 13113 13119 13114 13138 13142
subst 13113 13114 12912 13118 13143
refl 13110
law 13145
subst 13112 412 12912 13144 13146
* 1 12895
= 12908 13148
= 12907 1
+ 11599 51
spec 12969 51 12970
s 11599
+ 11577 51
= 1 13154
= 13154 1
+ 11599 0
s 13157
+ 11577 0
s 13159
= 13160 203
add0 11599
law 13162
refl 13158
law 13164
subst 13161 13157 11599 13163 13165
addS 11599 0
law 13167
subst 13156 13158 13153 13166 13168
refl 13151
law 13170
subst 13155 13151 13153 13169 13171
= 12907 203
spec 13025 5 13026
refl 417
law 13175
subst 13173 69 11599 13174 13176
subst 13150 13153 13151 13172 13177
subst 13150 13151 12911 13152 13178
refl 418
law 13180
subst 13149 417 12911 13179 13181
subst 12910 13110 12913 13147 13182
subst 12910 12913 12906 13109 13183
subst 12909 418 12906 13184 13181
+ 12905 51
+ 5570 11577
+ 12920 13187
+ 13188 51
= 13189 1
+ 51 12904
+ 12903 13191
+ 12920 226
+ 51 12929
= 13193 13194
* 17 11603
+ 13196 8
+ 13196 1
+ 5 13198
= 13197 13199
all 13200
spec 34 12903 1681
spec 13201 51 13202
spec 13195 12904 13203
+ 12904 51
+ 12903 13205
+ 13187 51
+ 12920 13207
= 13208 12929
= 13207 1
+ 4314 12911
+ 5570 226
= 13212 12946
spec 12938 51 12939
spec 13213 11599 13214
+ 4314 13151
+ 5570 13154
= 13217 12931
refl 13216
law 13219
subst 13218 13151 12911 13152 13220
+ 13187 1
+ 5570 12967
= 13222 13223
+ 4470 5
+ 13225 1
= 13226 12934
all 13227
spec 23 4314 1681
spec 13228 11599 13229
spec 13224 51 13230
subst 13210 13216 13211 13221 13231
subst 13210 13211 13191 13215 13232
refl 13206
law 13234
subst 13209 13205 13191 13233 13235
+ 13188 1
+ 12920 13222
= 13237 13238
+ 13196 5
+ 13240 1
= 13241 13197
all 13242
spec 23 12903 1681
spec 13243 12904 13244
spec 13239 51 13245
subst 13190 13206 13192 13236 13246
subst 13190 13192 12906 13204 13247
s 12905
= 1 13189
+ 12905 0
s 13251
+ 13188 0
s 13253
= 13254 203
add0 12905
law 13256
refl 13252
law 13258
subst 13255 13251 12905 13257 13259
addS 12905 0
law 13261
subst 13190 13252 13249 13260 13262
refl 13186
law 13264
subst 13250 13186 13249 13263 13265
= 12899 203
= 12898 1
* 1 11599
+ 13269 5
+ 1 13270
* 17 13271
* 5 11577
+ 13273 17
+ 5 13274
* 122 13275
= 13276 1
* 17 13270
+ 70 13278
* 122 13274
+ 158 13280
= 13281 1
+ 4314 13278
+ 5570 13280
= 13284 12931
= 13280 1
* 17 13269
+ 13287 69
* 122 13273
+ 13289 358
= 13290 1
+ 12903 69
+ 12920 358
= 13293 12929
refl 13292
law 13295
subst 13294 69 11599 13174 13296
+ 1 358
= 13290 13298
= 13289 1
* 17 11599
* 1 13301
* 5 12271
= 13303 59
= 12271 1
* 11599 17
spec 13041 17 13042
* 69 17
= 12277 1225
refl 13308
law 13310
subst 13309 69 11599 13174 13311
= 1 12277
* 358 1
* 122 70
= 13314 13315
spec 11821 5 11822
spec 13316 17 13317
subst 13313 13308 13301 13318 13311
subst 13305 13308 13306 13312 13319
subst 13305 13306 12902 13307 13320
refl 13302
law 13322
subst 13304 13301 12902 13321 13323
* 4314 11599
spec 13019 11599 13020
* 70 11599
* 158 11577
= 13328 11578
refl 13327
law 13330
subst 13329 70 4314 13027 13331
= 1 13328
spec 13002 11599 13032
subst 13333 13327 13287 13334 13331
subst 13300 13327 13325 13332 13335
subst 13300 13325 13302 13326 13336
subst 13300 13302 12903 13324 13337
refl 13288
law 13339
subst 13299 13287 12903 13338 13340
subst 13291 13292 12918 13297 13341
+ 13273 1
* 122 13343
+ 13289 248
= 13344 13345
spec 11791 13269 11792
spec 13346 5 13347
subst 13286 13288 12918 13342 13348
refl 13283
law 13350
subst 13285 13278 12918 13349 13351
+ 1 13280
= 13281 13353
refl 13279
law 13355
subst 13354 70 4314 13027 13356
subst 13282 13283 12924 13352 13357
spec 11791 1 11792
spec 10982 13270 13359
subst 13277 13279 12924 13358 13360
subst 13277 12924 12905 12941 13361
= 12898 248
= 12897 1
+ 13270 1
+ 13274 5
= 13366 1
+ 13269 13
+ 13273 8
+ 5 13343
= 13369 13370
* 17 1740
+ 13372 8
+ 13372 1
+ 5 13374
= 13373 13375
all 13376
spec 34 13269 1681
spec 13377 1 13378
spec 13371 5 13379
+ 13269 8
+ 13273 18
= 13382 13343
refl 13381
law 13384
subst 13383 8 13 7031 13385
+ 13274 1
+ 13273 25
= 13387 13388
+ 13372 5
+ 13390 1
= 13391 13373
all 13392
spec 23 13269 1681
spec 13393 5 13394
spec 13389 1 13395
subst 13367 13381 13368 13386 13396
subst 13367 13368 13271 13380 13397
= 12897 13
= 12896 1
* 5 12912
* 17 12915
= 13402 1
+ 5 13269
spec 7029 13269 7030
* 5 4314
+ 1560 13406
* 17 5570
+ 10969 13408
= 13409 1
+ 5 13406
+ 17 13408
= 13412 25
= 13408 1
* 64 17
spec 11891 17 11892
* 59 17
* 69 122
= 13418 1225
refl 13417
law 13420
subst 13419 59 64 12995 13421
= 1 13418
spec 84 17 13005
subst 13423 13417 13406 13424 13421
subst 13414 13417 13415 13422 13425
subst 13414 13415 13269 13416 13426
refl 13411
law 13428
subst 13413 13406 13269 13427 13429
+ 1 13408
= 13409 13431
refl 13407
law 13433
subst 13432 1560 5 3511 13434
subst 13410 13411 13404 13430 13435
spec 10998 4314 10999
subst 13403 13407 13404 13436 13437
subst 13403 13404 13270 13405 13438
= 12896 70
refl 413
law 13441
subst 13440 412 12912 13144 13442
subst 13400 13401 13270 13439 13443
refl 414
law 13445
subst 13399 413 13270 13444 13446
subst 13364 13365 13271 13398 13447
refl 415
law 13449
subst 13363 414 13271 13448 13450
subst 13268 13272 12905 13362 13451
refl 416
law 13453
subst 13267 415 12905 13452 13454
subst 12900 13249 13186 13266 13455
subst 12900 13186 12906 13248 13456
subst 12900 12906 418 13185 13457
gen 13458
gen 13459
gen 13460
mp 422 12894 13461
intro 13462
* 845 5
* 5364 1
s 13465
= 13464 13466
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
= 58 374
imp 13474 89
all 13475
spec 9208 203 1681
spec 230 1 1681
mp 230 13477 13478
= 123 137
imp 13480 89
all 13481
imp 13482 89
imp 645 196
imp 1037 13484
spec 12552 17 12553
spec 13485 122 13486
+ 203 5
= 13488 17
spec 431 5 1681
+ 6 17
= 13491 1
+ 51 13
+ 178 5
= 1 13494
= 13494 1
+ 3777 5
= 13497 1
+ 51 18
= 13499 226
refl 12408
law 13501
subst 13500 8 13 7031 13502
+ 3777 1
+ 51 25
= 13504 13505
spec 12950 5 12951
spec 13506 1 13507
subst 13498 12408 13493 13503 13508
= 13494 13
= 178 1
+ 5 51
spec 7029 51 7030
= 1 3805
= 3805 1
+ 5 0
s 13516
= 3813 203
add0 5
law 13519
refl 13517
law 13521
subst 13518 13516 5 13520 13522
addS 5 0
law 13524
subst 13515 13517 6 13523 13525
refl 13512
law 13527
subst 13514 13512 6 13526 13528
subst 13511 13512 8446 13513 13529
refl 7
law 13531
subst 13510 6 8446 13530 13532
subst 13496 12948 13493 13509 13533
subst 13495 7 13493 13534 13532
+ 226 5
spec 12950 1 12951
spec 12949 5 13537
= 13491 42
= 6 1
spec 15 1 1681
spec 14 51 13541
= 1 13512
= 13512 1
s 5631
= 13517 203
add0 1
law 13547
refl 13545
law 13549
subst 13546 5631 1 13548 13550
addS 1 0
law 13552
subst 13544 13545 203 13551 13553
refl 5649
law 13555
subst 13543 5649 203 13554 13556
subst 13540 5649 226 13542 13557
refl 13488
law 13559
subst 13539 203 226 13558 13560
subst 13492 13536 13493 13538 13561
subst 13492 13493 7 13535 13562
subst 13492 7 17 1681 13563
mp 13489 13490 13564
intro 13565
mp 433 13487 13566
mp 13483 13567 1681
mp 7177 13479 13568
* 7098 5
s 12817
= 13570 13571
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
* 845 1
* 844 844
* 844 13580
s 13581
= 13579 13582
imp 13583 89
all 13584
= 226 844
imp 13586 89
all 13587
imp 13588 89
spec 356 390 1681
= 226 578
imp 13591 89
all 13592
imp 13593 89
imp 239 13594
imp 10521 13595
spec 246 178 1681
spec 13596 374 13597
mp 10517 13598 10552
mp 9252 13599 1681
mp 13589 13590 13600
* 7130 5
s 12802
= 13602 13603
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
* 571 17
* 571 7097
* 13611 13612
+ 13613 5
* 7098 13614
= 13615 13571
imp 13616 89
all 13617
imp 13618 89
* 293 844
* 1579 13620
+ 13621 1
spec 13608 13622 1681
* 845 13622
* 5364 13621
s 13625
= 13624 13626
spec 13617 13621 1681
= 13615 1
* 845 13621
+ 13630 13579
* 7098 13613
+ 13632 13570
= 13633 1
+ 13630 13582
* 7097 7097
* 7097 13636
s 13637
+ 13632 13638
= 13639 1
* 523 13621
s 13641
+ 13630 13642
* 775 13613
s 13644
+ 13632 13645
= 13646 1
+ 845 523
* 13648 13621
s 13649
+ 7098 775
* 13651 13613
s 13652
* 1 13613
s 13654
= 13653 13655
= 1 5393
= 5393 1
+ 293 178
* 13659 522
s 13660
+ 571 293
* 13662 529
s 13663
= 13664 1
+ 844 523
s 13666
= 1 13651
+ 7098 1
+ 7097 1
s 13670
= 13669 13671
spec 11 844 1681
spec 13672 523 13673
refl 13648
law 13675
subst 13668 13648 13667 13674 13676
= 13664 203
* 13662 1
+ 581 298
= 13679 13680
+ 573 5
* 13682 1
+ 9816 59
= 13683 13684
all 13685
spec 80 293 1681
spec 13686 178 13687
spec 13681 522 13688
refl 13661
law 13690
subst 13678 13660 13666 13689 13691
subst 13665 13667 13648 13677 13692
s 2258
= 5393 13694
+ 293 17
s 13696
= 1 13662
addS 293 17
law 13699
refl 13659
law 13701
subst 13698 13659 13697 13700 13702
= 573 203
+ 571 122
= 1 13705
refl 13696
law 13707
subst 13706 13696 137 1681 13708
refl 571
law 13710
subst 13704 137 13696 13709 13711
subst 11134 13697 13659 13703 13712
refl 5364
law 13714
subst 13695 571 13659 13713 13715
subst 13658 13661 13648 13693 13716
subst 13657 5364 13648 13717 13715
refl 13650
law 13719
subst 13656 13648 5364 13718 13720
+ 13630 13641
s 13722
+ 13632 13644
s 13724
= 13725 203
= 1 13652
* 13651 1
* 7098 1
* 775 1
+ 13729 13730
= 13728 13731
+ 7130 5
* 13733 1
* 7130 1
+ 13735 59
= 13734 13736
all 13737
spec 80 845 1681
spec 13738 523 13739
spec 13732 13621 13740
refl 13649
law 13742
subst 13727 13649 13722 13741 13743
refl 13723
law 13745
subst 13726 13722 13649 13744 13746
addS 13630 13641
law 13748
subst 13647 13723 13650 13747 13749
subst 13647 13650 13626 13721 13750
+ 13632 203
= 13639 13752
= 1 13644
= 13644 1
* 178 1579
* 522 13620
* 13756 13757
* 529 13612
* 1 13759
= 13760 13637
* 293 13611
= 1 13762
= 13762 1
* 178 5
* 293 13765
* 293 17
* 571 13767
= 13768 581
refl 13766
law 13770
subst 13769 13765 522 1681 13771
+ 13273 5570
+ 11599 13773
+ 5 13774
= 1 13768
= 13768 1
+ 5 11599
* 3779 13778
* 3835 11582
= 13780 1
+ 13778 13773
+ 11582 1
+ 17 12967
= 13783 13784
spec 10874 11599 10875
spec 13785 13773 13786
* 51 13778
* 122 13778
+ 13788 13789
* 51 11582
* 137 11582
+ 13791 13792
= 13793 1
+ 13778 13789
+ 11582 13792
= 13796 13783
= 13792 1
+ 5570 13273
+ 1 4470
= 12935 13800
spec 15 5570 1681
spec 13801 13273 13802
* 122 11599
+ 158 13804
* 137 11577
+ 156 13806
= 13807 1
+ 5570 13804
+ 4470 13806
= 13810 12935
= 13806 1
* 5 358
* 17 3434
= 13814 70
refl 13813
law 13816
subst 13815 358 11577 11978 13817
* 5570 17
* 4470 1
* 17 2922
= 13820 13821
spec 13003 122 13004
spec 13822 17 13823
* 158 17
* 156 122
= 13826 1225
refl 13825
law 13828
subst 13827 158 5570 12306 13829
= 1 13826
* 156 1
* 137 70
= 13832 13833
spec 3726 5 3727
spec 13834 17 13835
subst 13831 13825 13804 13836 13829
subst 13812 13825 13819 13830 13837
subst 13812 13819 13813 13824 13838
subst 13812 13813 13273 13818 13839
refl 13809
law 13841
subst 13811 13804 13273 13840 13842
+ 1 13806
= 13807 13844
refl 13805
law 13846
subst 13845 158 5570 12306 13847
subst 13808 13809 13799 13843 13848
* 137 25
+ 156 2922
= 13850 13851
* 374 8
+ 3722 2927
= 13853 13854
all 13855
spec 74 122 1681
spec 13856 5 13857
spec 13852 11599 13858
subst 13798 13805 13799 13849 13859
subst 13798 13799 13773 13803 13860
refl 13795
law 13862
subst 13797 13789 13773 13861 13863
+ 1 13792
= 13793 13865
= 13791 1
* 51 11599
+ 1053 13868
+ 4641 12352
= 13870 1
+ 5 13868
+ 17 12352
= 13873 25
spec 56 11599 1681
refl 13872
law 13876
subst 13874 13868 11599 13875 13877
+ 1 12352
= 13870 13879
refl 13869
law 13881
subst 13880 1053 5 12366 13882
subst 13871 13872 13778 13878 13883
spec 12373 11599 12379
subst 13867 13869 13778 13884 13885
refl 13790
law 13887
subst 13866 13788 13778 13886 13888
subst 13794 13795 13782 13864 13889
spec 12471 13778 12472
subst 13781 13790 13782 13890 13891
subst 13781 13782 13775 13787 13892
* 3779 13765
* 3835 13767
= 13895 12469
= 13767 1
* 3777 5
* 3779 17
= 13899 1
+ 1053 69
+ 4641 358
= 13902 1
+ 5 69
+ 17 358
= 13905 25
refl 13904
law 13907
subst 13906 69 11599 13174 13908
= 13902 13298
refl 13901
law 13911
subst 13910 1053 5 12366 13912
subst 13903 13904 13778 13909 13913
spec 8445 5 8452
subst 13900 13901 13778 13914 13915
= 13767 4314
refl 13765
law 13918
subst 13917 178 3777 3825 13919
subst 13897 13898 13778 13916 13920
refl 13894
law 13922
subst 13896 13765 13778 13921 13923
* 1 13767
= 13768 13925
subst 13926 293 3779 11952 13771
subst 13777 13894 13779 13924 13927
subst 13777 13779 13775 13893 13928
subst 13776 13766 13775 13929 13771
+ 5 5570
* 3777 13931
+ 17 4470
* 3779 13933
= 13934 1
+ 11599 13273
+ 13931 13936
+ 11577 13372
+ 13933 13938
= 13939 1
+ 5570 13936
+ 5 13941
+ 4470 13938
+ 17 13943
= 13944 25
= 13943 1
+ 11599 13799
+ 4470 13372
+ 11577 13948
= 13949 12967
refl 13947
law 13951
subst 13950 13799 13773 13803 13952
+ 4470 12967
+ 11577 12935
= 13954 13955
+ 1329 8
+ 1329 1
+ 5 13958
= 13957 13959
all 13960
spec 34 5570 1681
spec 13961 11599 13962
spec 13956 13273 13963
subst 13946 13947 13774 13953 13964
refl 13942
law 13966
subst 13945 13941 13774 13965 13967
+ 13933 1
+ 17 12935
= 13969 13970
spec 10874 5570 10875
spec 13971 13936 13972
subst 13940 13942 13775 13968 13973
* 51 13931
* 17 13931
+ 13975 13976
* 51 13933
* 122 13933
+ 13978 13979
= 13980 1
+ 13931 13976
+ 13933 13979
= 13983 13969
= 13979 1
+ 69 13408
* 122 4470
+ 358 13987
= 13988 1
+ 11599 13408
+ 11577 13987
= 13991 12967
= 13987 1
* 11599 122
spec 13041 122 13042
* 358 137
= 13996 3711
refl 13418
law 13998
subst 13997 69 11599 13174 13999
= 1 13996
spec 13316 122 13317
subst 14001 13418 13408 14002 13999
subst 13993 13418 13994 14000 14003
subst 13993 13994 13273 13995 14004
refl 13990
law 14006
subst 13992 13408 13273 14005 14007
+ 1 13987
= 13988 14009
refl 13986
law 14011
subst 14010 69 11599 13174 14012
subst 13989 13990 13936 14008 14013
* 122 25
+ 358 248
= 14015 14016
spec 11791 5 11792
spec 14017 5570 14018
subst 13985 13986 13936 14014 14019
refl 13982
law 14021
subst 13984 13976 13936 14020 14022
+ 1 13979
= 13980 14024
= 13978 1
+ 1053 13077
* 51 4470
+ 4641 14028
= 14029 1
+ 5 13077
+ 17 14028
= 14032 25
spec 56 5570 1681
refl 14031
law 14035
subst 14033 13077 5570 14034 14036
+ 1 14028
= 14029 14038
refl 14027
law 14040
subst 14039 1053 5 12366 14041
subst 14030 14031 13931 14037 14042
spec 12373 5570 12379
subst 14026 14027 13931 14043 14044
refl 13977
law 14046
subst 14025 13975 13931 14045 14047
subst 13981 13982 13937 14023 14048
spec 8445 13931 8452
subst 13935 13977 13937 14049 14050
subst 13935 13937 13775 13974 14051
* 3777 1579
* 3779 13611
= 14054 8443
= 13611 1
* 3779 5
* 3835 17
= 14058 1
+ 1053 158
+ 4641 156
= 14061 1
+ 5 158
+ 17 156
= 14064 25
refl 14063
law 14066
subst 14065 158 5570 12306 14067
+ 1 156
= 14061 14069
refl 14060
law 14071
subst 14070 1053 5 12366 14072
subst 14062 14063 13931 14068 14073
spec 12471 5 12472
subst 14059 14060 13931 14074 14075
= 13611 4314
refl 1579
law 14078
subst 14077 293 3779 11952 14079
subst 14056 14057 13931 14076 14080
refl 14053
law 14082
subst 14055 1579 13931 14081 14083
* 1 13611
= 13762 14085
refl 13756
law 14087
subst 14086 178 3777 3825 14088
subst 13764 14053 13932 14084 14089
subst 13764 13932 13775 14052 14090
subst 13764 13775 13766 13930 14091
subst 13764 13766 844 13772 14092
subst 13763 13756 844 14093 14088
* 7097 1
= 14095 13637
= 1 13759
= 13759 1
* 522 293
* 14099 844
* 529 571
* 14101 7097
* 1 7097
= 14102 14103
* 529 1
= 14105 2258
spec 66 522 1681
spec 14106 293 14107
refl 14100
law 14109
subst 14104 14099 844 14108 14110
= 1 14102
* 14101 1
* 529 581
= 14113 14114
* 700 5
* 14116 1
* 700 59
= 14117 14118
all 14119
spec 86 522 1681
spec 14120 293 14121
spec 14115 844 14122
subst 14112 14100 13757 14123 14110
subst 14098 14100 13580 14111 14124
refl 13757
law 14126
subst 14097 13757 13580 14125 14127
refl 13581
law 14129
subst 14096 13580 13757 14128 14130
subst 13761 844 13756 14094 14131
* 13611 1
* 775 14133
* 13762 14105
= 14134 14135
* 5323 59
* 700 1
* 578 14138
= 14137 14139
all 14140
* 5796 59
* 1198 70
= 14142 14143
all 14144
all 14145
spec 364 178 1681
spec 14146 522 14147
spec 14141 1579 14148
spec 14136 13620 14149
subst 13755 13758 13581 14132 14150
refl 13641
law 14152
subst 13754 13641 13581 14151 14153
refl 13635
law 14155
subst 13753 13581 13641 14154 14156
subst 13640 13643 13626 13751 14157
+ 13632 1
= 13633 14159
refl 13631
law 14161
subst 14160 13579 13582 1681 14162
subst 13634 13635 13626 14158 14163
+ 13613 1
* 7098 14165
+ 13632 13729
= 14166 14167
* 7130 8
+ 13602 13735
= 14169 14170
all 14171
spec 74 845 1681
spec 14172 13621 14173
spec 14168 1 14174
subst 13629 13631 13626 14164 14175
mp 13627 13628 14176
intro 14177
mp 13619 13623 14178
intro 14179
mp 13610 1681 14180
intro 14181
gen 14182
mp 13585 13601 14183
intro 14184
dne 14185
mp 13578 1681 14186
intro 14187
gen 14188
mp 13476 13569 14189
intro 14190
dne 14191
mp 13473 1681 14192
intro 14193
gen 14194
mp 388 1681 14195
intro 14196
dne 14197
intro 14198
intro 14199
intro 14200
intro 14201
gen 14202
gen 14203
gen 14204
gen 14205
mp 411 13463 14206
intro 14207
* 3434 69
= 14209 1
* 122 83
* 122 69
* 137 14212
= 14213 1
* 122 11890
* 156 158
= 1 14216
spec 13834 70 13835
refl 360
law 14219
subst 14217 360 14215 14218 14220
= 14213 2922
= 14212 1
* 17 158
= 1 14224
= 14224 1
= 14224 70
refl 11890
law 14228
subst 14227 70 4314 13027 14229
subst 14226 13406 13269 13427 14230
subst 14225 11890 13269 14231 14229
* 17 64
= 13804 1
* 1 69
= 13813 59
refl 14235
law 14237
subst 14236 69 11599 13174 14238
* 4314 5
spec 13019 5 13020
* 70 5
= 13825 4314
refl 14242
law 14244
subst 14243 70 4314 13027 14245
= 1 13825
spec 13002 5 13032
subst 14247 14242 14233 14248 14245
subst 14234 14242 14240 14246 14249
subst 14234 14240 14235 14241 14250
subst 14234 14235 13269 14239 14251
= 14212 248
refl 83
law 14254
subst 14253 59 64 12995 14255
subst 14223 14233 13269 14252 14256
subst 14223 13269 11890 14232 14257
refl 14211
law 14259
subst 14222 83 11890 14258 14260
subst 14214 14215 360 14221 14261
spec 12286 59 12287
subst 14210 14211 360 14262 14263
gen 14264
gen 14265
gen 14266
gen 14267
mp 365 14208 14268
intro 14269
spec 347 1 1681
mp 239 14271 1681
* 178 1
* 17 12901
s 14274
= 14273 14275
imp 14276 89
all 14277
imp 14278 89
s 59
* 6 14280
= 14281 351
spec 14277 14280 1681
s 64
* 203 14284
* 1 1
* 1 14286
s 14287
= 14285 14288
subst 2018 5 203 1681 2038
* 6 5
s 14291
* 4978 14292
= 14293 1
+ 14286 14287
+ 14286 14295
+ 14286 14296
+ 1 14297
+ 1 14298
+ 1 14299
+ 51 14300
+ 51 14301
* 203 203
* 203 14303
s 14304
* 6 6
* 6 14306
s 14307
= 1 14308
= 14308 1
+ 14301 51
+ 349 350
+ 349 14312
+ 349 14313
+ 5 14314
+ 5 14315
+ 5 14316
+ 51 14317
+ 14318 51
= 14319 1
+ 14300 51
+ 51 14321
+ 14317 51
+ 51 14323
= 14324 226
= 14323 1
+ 51 14299
+ 1 14327
spec 12409 14299 12411
+ 14299 51
+ 1 14330
+ 14316 51
+ 5 14332
= 14333 8
= 14332 1
+ 51 14298
+ 1 14336
spec 12409 14298 12411
+ 14298 51
+ 1 14339
+ 14315 51
+ 5 14341
= 14342 8
= 14341 1
+ 51 14297
+ 1 14345
spec 12409 14297 12411
+ 14297 51
+ 1 14348
+ 14314 51
+ 5 14350
= 14351 8
= 14350 1
+ 51 14296
+ 14286 14354
+ 349 226
+ 349 1
+ 51 14357
= 14356 14358
+ 12901 8
+ 12901 1
+ 5 14361
= 14360 14362
all 14363
spec 34 14286 1681
spec 14364 51 14365
spec 14359 14296 14366
+ 14296 51
+ 14286 14368
+ 14313 51
+ 349 14370
= 14371 14357
= 14370 1
+ 51 14295
+ 14286 14374
spec 14359 14295 14366
+ 14295 51
+ 14286 14377
+ 14312 51
+ 349 14379
= 14380 14357
= 14379 1
+ 51 14287
+ 14286 14383
spec 14359 14287 14366
+ 14287 51
+ 14286 14386
+ 350 51
+ 349 14388
= 14389 14357
+ 350 1
+ 1 350
= 14391 14392
spec 15 14287 1681
spec 14393 51 14394
refl 14387
law 14396
subst 14390 14386 14383 14395 14397
+ 14312 1
+ 349 14391
= 14399 14400
+ 12901 5
+ 14402 1
= 14403 14360
all 14404
spec 23 14286 1681
spec 14405 14287 14406
spec 14401 51 14407
subst 14382 14387 14384 14398 14408
subst 14382 14384 14374 14385 14409
refl 14378
law 14411
subst 14381 14377 14374 14410 14412
+ 14313 1
+ 349 14399
= 14414 14415
spec 14405 14295 14406
spec 14416 51 14417
subst 14373 14378 14375 14413 14418
subst 14373 14375 14354 14376 14419
refl 14369
law 14421
subst 14372 14368 14354 14420 14422
+ 14314 1
+ 349 14414
= 14424 14425
spec 14405 14296 14406
spec 14426 51 14427
subst 14353 14369 14355 14423 14428
subst 14353 14355 14345 14367 14429
refl 14349
law 14431
subst 14352 14348 14345 14430 14432
+ 14315 1
+ 5 14424
= 14434 14435
spec 22 14297 10916
spec 14436 51 14437
subst 14344 14349 14346 14433 14438
subst 14344 14346 14336 14347 14439
refl 14340
law 14441
subst 14343 14339 14336 14440 14442
+ 14316 1
+ 5 14434
= 14444 14445
spec 22 14298 10916
spec 14446 51 14447
subst 14335 14340 14337 14443 14448
subst 14335 14337 14327 14338 14449
refl 14331
law 14451
subst 14334 14330 14327 14450 14452
+ 14317 1
+ 5 14444
= 14454 14455
spec 22 14299 10916
spec 14456 51 14457
subst 14326 14331 14328 14453 14458
subst 14326 14328 14301 14329 14459
refl 14322
law 14461
subst 14325 14321 14301 14460 14462
+ 14318 1
+ 51 14454
= 14464 14465
spec 12950 14300 12951
spec 14466 51 14467
subst 14320 14322 14302 14463 14468
s 14301
= 1 14319
+ 14301 0
s 14472
+ 14318 0
s 14474
= 14475 203
add0 14301
law 14477
refl 14473
law 14479
subst 14476 14472 14301 14478 14480
addS 14301 0
law 14482
subst 14320 14473 14470 14481 14483
refl 14311
law 14485
subst 14471 14311 14470 14484 14486
= 14308 203
= 14307 1
+ 1 14286
+ 1 14490
+ 51 14491
* 226 14492
+ 5 349
+ 5 14494
+ 51 14495
* 8446 14496
= 14497 1
+ 1 14296
+ 14492 14499
+ 5 14313
+ 14496 14501
= 14502 1
+ 14491 14499
+ 51 14504
+ 14495 14501
+ 51 14506
= 14507 226
= 14506 1
+ 14490 14499
+ 1 14510
+ 14494 14501
+ 5 14512
= 14513 8
= 14512 1
+ 14286 14499
+ 1 14516
+ 349 14501
+ 5 14518
= 14519 8
+ 349 8
+ 5 14357
= 14521 14522
spec 14364 1 14365
spec 14523 14296 14524
refl 14517
law 14526
subst 14520 14516 14298 14525 14527
+ 14494 1
= 14529 14522
spec 22 14286 10916
spec 14530 14499 14531
subst 14515 14517 14299 14528 14532
refl 14511
law 14534
subst 14514 14510 14299 14533 14535
+ 14495 1
+ 5 14529
= 14537 14538
spec 22 14490 10916
spec 14539 14499 14540
subst 14509 14511 14300 14536 14541
refl 14505
law 14543
subst 14508 14504 14300 14542 14544
+ 14496 1
+ 51 14537
= 14546 14547
spec 12950 14491 12951
spec 14548 14499 14549
subst 14503 14505 14301 14545 14550
* 51 14492
* 1 14492
+ 14552 14553
* 51 14496
* 5 14496
+ 14555 14556
= 14557 1
+ 14492 14553
+ 14496 14556
= 14560 14546
= 14556 1
* 1 14491
+ 52 14563
* 5 14495
+ 1560 14565
= 14566 1
+ 1 14563
+ 5 14565
= 14569 8
= 14565 1
* 1 14490
+ 14286 14572
* 5 14494
+ 349 14574
= 14575 14357
* 5 8
+ 349 59
= 14577 14578
spec 73 1 11019
spec 14579 14286 14580
refl 14573
law 14582
subst 14576 14572 14295 14581 14583
spec 14579 14490 14580
subst 14571 14573 14296 14584 14585
refl 14568
law 14587
subst 14570 14563 14296 14586 14588
+ 1 14565
= 14566 14590
refl 14564
law 14592
subst 14591 52 1 11027 14593
subst 14567 14568 14499 14589 14594
spec 11034 14491 11035
subst 14562 14564 14499 14595 14596
refl 14559
law 14598
subst 14561 14553 14499 14597 14599
+ 1 14556
= 14557 14601
= 14555 1
* 51 14491
+ 1844 14604
* 51 14495
+ 1844 14606
= 14607 1
+ 51 14604
+ 51 14606
= 14610 226
= 14606 1
* 51 14490
+ 55 14613
* 51 14494
+ 1053 14615
= 14616 1
+ 1 14613
+ 5 14615
= 14619 8
= 14615 1
* 51 14286
+ 55 14622
* 51 349
+ 1053 14624
= 14625 1
+ 1 14622
+ 5 14624
= 14628 8
spec 56 14286 1681
refl 14627
law 14631
subst 14629 14622 14286 14630 14632
+ 1 14624
= 14625 14634
refl 14623
law 14636
subst 14635 55 1 1739 14637
subst 14626 14627 14490 14633 14638
spec 12377 1 12378
spec 12376 14286 14640
subst 14621 14623 14490 14639 14641
refl 14618
law 14643
subst 14620 14613 14490 14642 14644
+ 1 14615
= 14616 14646
refl 14614
law 14648
subst 14647 55 1 1739 14649
subst 14617 14618 14491 14645 14650
spec 12376 14490 14640
subst 14612 14614 14491 14651 14652
refl 14609
law 14654
subst 14611 14604 14491 14653 14655
+ 1 14606
= 14607 14657
refl 14605
law 14659
subst 14658 1844 51 1845 14660
subst 14608 14609 14492 14656 14661
spec 13095 14491 13096
subst 14603 14605 14492 14662 14663
refl 14554
law 14665
subst 14602 14552 14492 14664 14666
subst 14558 14559 14500 14600 14667
spec 8450 1 8451
spec 8449 14492 14669
subst 14498 14554 14500 14668 14670
subst 14498 14500 14301 14551 14671
* 226 14303
* 8446 14306
= 14674 8447
= 14306 1
* 226 226
* 8446 8446
= 14678 1
+ 226 14490
spec 12949 14490 13537
* 1 226
+ 13093 14682
* 51 8446
* 5 8446
+ 14684 14685
= 14686 1
+ 226 14682
+ 8446 14685
= 14689 12948
= 14685 1
+ 52 14286
+ 1560 349
+ 1 349
= 14693 14694
refl 14692
law 14696
subst 14695 52 1 11027 14697
spec 11034 1 11035
subst 14691 14692 14490 14698 14699
refl 14688
law 14701
subst 14690 14682 14490 14700 14702
+ 1 14685
= 14686 14704
= 14684 1
+ 1844 1053
= 14707 1
+ 51 55
+ 51 1053
= 14710 226
refl 14709
law 14712
subst 14711 55 1 1739 14713
+ 1 1053
= 14707 14715
refl 13094
law 14717
subst 14716 1844 51 1845 14718
subst 14708 14709 226 14714 14719
spec 13095 1 13096
subst 14706 13094 226 14720 14721
refl 14683
law 14723
subst 14705 13093 226 14722 14724
subst 14687 14688 14680 14703 14725
spec 8449 226 14669
subst 14679 14683 14680 14726 14727
subst 14679 14680 14492 14681 14728
* 226 203
* 8446 6
= 14731 8447
refl 14730
law 14733
subst 14732 203 226 13558 14734
* 1 6
= 14306 14736
refl 14303
law 14738
subst 14737 203 226 13558 14739
subst 14676 14730 14677 14735 14740
subst 14676 14677 14492 14729 14741
refl 14673
law 14743
subst 14675 14303 14492 14742 14744
* 1 14306
= 14307 14746
refl 14304
law 14748
subst 14747 203 226 13558 14749
subst 14489 14673 14493 14745 14750
subst 14489 14493 14301 14672 14751
refl 14305
law 14753
subst 14488 14304 14301 14752 14754
subst 14310 14470 14311 14487 14755
subst 14310 14311 14302 14469 14756
subst 14309 14305 14302 14757 14754
+ 51 226
+ 51 14490
* 14759 14760
+ 51 8446
+ 51 14494
* 14762 14763
= 14764 1
+ 1 14499
+ 51 14766
+ 14760 14767
+ 5 14501
+ 51 14769
+ 14763 14770
= 14771 1
+ 14490 14767
+ 51 14773
+ 14494 14770
+ 51 14775
= 14776 226
= 14775 1
+ 14286 14767
+ 1 14779
+ 349 14770
+ 5 14781
= 14782 8
= 14781 1
+ 14286 14766
+ 51 14785
+ 349 14769
+ 51 14787
= 14788 226
= 14787 1
spec 14523 14499 14524
subst 14790 14517 14299 14528 14791
refl 14786
law 14793
subst 14789 14785 14299 14792 14794
spec 14359 14766 14366
subst 14784 14786 14327 14795 14796
refl 14780
law 14798
subst 14783 14779 14327 14797 14799
spec 14530 14767 14531
subst 14778 14780 14328 14800 14801
subst 14778 14328 14301 14329 14802
refl 14774
law 14804
subst 14777 14773 14301 14803 14805
+ 14763 1
+ 51 14529
= 14807 14808
spec 12950 14490 12951
spec 14809 14767 14810
subst 14772 14774 14302 14806 14811
* 51 14760
* 226 14760
+ 14813 14814
* 51 14763
* 8446 14763
+ 14816 14817
= 14818 1
+ 14760 14814
+ 14763 14817
= 14821 14807
= 14817 1
+ 1 14295
+ 14760 14824
+ 5 14312
+ 14763 14826
= 14827 1
+ 14490 14824
+ 51 14829
+ 14494 14826
+ 51 14831
= 14832 226
= 14831 1
+ 14286 14824
+ 1 14835
+ 349 14826
+ 5 14837
= 14838 8
spec 14523 14295 14524
refl 14836
law 14841
subst 14839 14835 14499 14840 14842
spec 14530 14824 14531
subst 14834 14836 14766 14843 14844
refl 14830
law 14846
subst 14833 14829 14766 14845 14847
spec 14809 14824 14810
subst 14828 14830 14767 14848 14849
* 1 14760
+ 14813 14851
* 5 14763
+ 14816 14853
= 14854 1
+ 14760 14851
+ 14763 14853
= 14857 14807
= 14853 1
+ 52 14572
+ 1560 14574
= 14861 1
+ 1 14572
+ 5 14574
= 14864 8
refl 14863
law 14866
subst 14865 14572 14295 14581 14867
+ 1 14574
= 14861 14869
refl 14860
law 14871
subst 14870 52 1 11027 14872
subst 14862 14863 14824 14868 14873
spec 11034 14490 11035
subst 14859 14860 14824 14874 14875
refl 14856
law 14877
subst 14858 14851 14824 14876 14878
+ 1 14853
= 14854 14880
= 14816 1
+ 1844 14613
+ 1844 14615
= 14884 1
+ 51 14613
+ 51 14615
= 14887 226
refl 14886
law 14889
subst 14888 14613 14490 14642 14890
= 14884 14646
refl 14883
law 14893
subst 14892 1844 51 1845 14894
subst 14885 14886 14760 14891 14895
spec 13095 14490 13096
subst 14882 14883 14760 14896 14897
refl 14852
law 14899
subst 14881 14813 14760 14898 14900
subst 14855 14856 14825 14879 14901
spec 8449 14760 14669
subst 14823 14852 14825 14902 14903
subst 14823 14825 14767 14850 14904
refl 14820
law 14906
subst 14822 14814 14767 14905 14907
+ 1 14817
= 14818 14909
refl 14815
law 14911
subst 14910 14813 14760 14898 14912
subst 14819 14820 14768 14908 14913
* 14762 1
+ 55 8447
= 14915 14916
spec 8450 226 8451
spec 14917 14760 14918
subst 14765 14815 14768 14914 14919
subst 14765 14768 14302 14812 14920
* 203 1
s 14922
* 14759 14923
* 14762 14292
= 14925 14915
= 14292 1
+ 14490 51
+ 14494 51
= 14929 1
+ 51 14286
+ 1 14931
spec 12409 14286 12411
+ 14286 51
+ 1 14934
+ 349 51
+ 5 14936
= 14937 8
= 14357 14694
spec 15 14286 1681
spec 14939 51 14940
refl 14935
law 14942
subst 14938 14934 14931 14941 14943
spec 14530 51 14531
subst 14930 14935 14932 14944 14945
subst 14930 14932 14760 14933 14946
s 14490
= 1 14929
+ 14490 0
s 14950
+ 14494 0
s 14952
= 14953 203
add0 14490
law 14955
refl 14951
law 14957
subst 14954 14950 14490 14956 14958
addS 14490 0
law 14960
subst 14930 14951 14948 14959 14961
refl 14928
law 14963
subst 14949 14928 14948 14962 14964
= 14292 203
= 14291 1
* 226 1
* 8446 5
= 14969 1
+ 55 14286
+ 1053 349
= 14972 14694
refl 14971
law 14974
subst 14973 55 1 1739 14975
spec 8449 1 14669
subst 14970 14971 14490 14976 14977
= 14291 64
refl 14922
law 14980
subst 14979 203 226 13558 14981
subst 14967 14968 14490 14978 14982
refl 14923
law 14984
subst 14966 14922 14490 14983 14985
subst 14927 14948 14928 14965 14986
subst 14927 14928 14760 14947 14987
refl 14924
law 14989
subst 14926 14923 14760 14988 14990
* 1 14292
= 14293 14992
s 203
= 4978 1
+ 226 51
+ 8446 51
= 14997 1
+ 51 5649
+ 51 13512
= 15000 226
refl 14999
law 15002
subst 15001 5649 226 13542 15003
spec 12949 51 13537
subst 14998 14999 14759 15004 15005
s 226
= 1 14997
+ 226 0
s 15009
+ 8446 0
s 15011
= 15012 203
add0 226
law 15014
refl 15010
law 15016
subst 15013 15009 226 15015 15017
addS 226 0
law 15019
subst 14998 15010 15007 15018 15020
refl 14996
law 15022
subst 15008 14996 15007 15021 15023
= 4978 203
refl 14994
law 15026
subst 15025 203 226 13558 15027
subst 14995 15007 14996 15024 15028
subst 14995 14996 14759 15006 15029
* 14994 14923
refl 15031
law 15032
subst 14993 14994 14759 15030 15033
subst 14294 14924 14761 14991 15034
subst 14294 14761 14302 14921 15035
subst 14294 14302 14305 14758 15036
subst 14289 203 5 14290 15037
mp 14282 14283 15038
intro 15039
mp 14279 1681 15040
intro 15041
gen 15042
mp 206 14272 15043
intro 15044
dne 15045
intro 15046
gen 15047
mp 357 14270 15048
intro 15049
spec 208 1 1681
mp 239 2862 1681
mp 2858 15052 2886
intro 15053
mp 202 15051 15054
intro 15055
gen 15056
mp 348 15050 15057
intro 15058
imp 326 89
all 15060
= 9625 17
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 626 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
* 203 5
spec 310 15072 1681
spec 15071 17 15073
imp 634 89
all 15075
imp 15076 89
spec 15075 1 1681
imp 9632 634
* 391 1
+ 15080 5
= 15081 522
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 970 15086
imp 15087 89
imp 15088 979
all 15089
= 319 529
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
imp 317 15095
imp 15096 89
= 529 328
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
imp 317 15102
imp 15103 89
imp 15097 15104
all 15105
all 15106
spec 339 122 1681
spec 15107 17 15108
spec 15090 5 15109
spec 15079 1 15110
mp 326 15111 1681
mp 335 15078 15112
intro 15113
mp 15077 1681 15114
intro 15115
gen 15116
mp 15061 15074 15117
intro 15118
dne 15119
gen 15120
gen 15121
gen 15122
mp 346 15059 15123
intro 15124
mp 325 1681 9755
intro 15126
dne 15127
mp 317 1681 15128
mp 323 1681 1681
intro 15130
intro 15131
mp 325 1681 15132
intro 15133
dne 15134
spec 474 1 1681
= 374 1
= 1 9768
subst 15138 319 137 1681 9779
subst 15137 319 328 9780 15139
mp 329 15136 15140
intro 15141
mp 476 1681 15142
intro 15143
gen 15144
mp 322 15135 15145
intro 15146
dne 15147
mp 332 15129 15148
intro 15149
intro 15150
gen 15151
gen 15152
gen 15153
gen 15154
mp 340 15125 15155
intro 15156
= 299 178
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 297 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 309 15167
all 15168
= 7 178
imp 15170 89
all 15171
imp 15172 89
+ 14273 5
= 15174 0
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 15173 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
ind 309
+ 58 0
= 15186 0
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 230 15191
imp 15192 89
spec 15182 0 1681
mp 230 1681 13478
* 203 0
+ 15196 0
= 15197 0
spec 15188 0 1681
* 6 0
+ 15200 0
= 15201 1
mul0 203
law 15203
add0 15196
law 15205
subst 15202 15196 0 15204 15206
mp 15198 15199 15207
intro 15208
mp 15190 15195 15209
intro 15210
mp 15193 15194 15211
intro 15212
mp 15184 15185 15213
+ 581 5
= 15215 293
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
imp 12574 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
mp 303 1681 1681
intro 15226
intro 15227
mp 305 1681 15228
intro 15229
dne 15230
+ 9816 5
= 15232 571
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 12660 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
= 6 293
imp 15243 89
= 4681 571
imp 15245 89
all 15246
imp 15247 89
+ 581 178
= 15249 293
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 15248 15254
imp 15255 89
spec 15240 6 1681
imp 13511 89
= 4686 5
imp 15259 89
all 15260
imp 15261 89
imp 15258 15262
imp 4732 15263
spec 220 6 1681
spec 15264 293 15265
mp 6360 15266 1681
mp 15244 15267 1681
mp 15248 1681 15268
+ 298 6
= 15270 178
spec 15251 1 1681
+ 578 178
= 15273 1
s 299
s 9801
= 15276 203
refl 15275
law 15278
subst 15277 299 17 1681 15279
addS 298 5
law 15281
subst 15274 15275 178 15280 15282
mp 15271 15272 15283
intro 15284
mp 15253 15269 15285
intro 15286
mp 15256 15257 15287
intro 15288
mp 15242 1681 15289
intro 15290
+ 581 0
= 15292 293
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
imp 10521 15297
imp 15298 89
spec 15240 0 1681
spec 230 122 1681
mp 10521 1681 15301
* 293 203
+ 15303 0
= 15304 178
spec 15294 203 1681
+ 10235 0
= 15307 1
+ 298 293
= 10080 1
+ 64 1
+ 64 178
= 15311 15312
= 1 571
= 1 178
refl 6
law 15316
subst 15315 6 293 1681 15317
refl 293
law 15319
subst 15314 293 6 15318 15320
+ 58 6
refl 15322
law 15323
subst 15313 6 293 15321 15324
subst 15310 15270 178 15283 15325
mulS 293 1
law 15327
add0 15303
law 15329
subst 15308 15303 15309 15328 15330
subst 15308 15309 178 15326 15331
mp 15305 15306 15332
intro 15333
mp 15296 15302 15334
intro 15335
mp 15299 15300 15336
intro 15337
mp 15242 1681 15338
intro 15339
mp 15244 15291 15340
intro 15341
dne 15342
mp 15242 1681 15343
intro 15344
gen 15345
mp 302 15231 15346
intro 15347
dne 15348
intro 15349
mp 305 1681 9970
intro 15351
dne 15352
mp 297 15350 15353
mp 15225 1681 15354
intro 15355
gen 15356
mp 308 1681 15357
intro 15358
dne 15359
intro 15360
gen 15361
mp 15169 15214 15362
gen 15363
mp 311 15157 15364
intro 15365
= 8 293
imp 15367 89
all 15368
imp 15369 89
imp 15370 278
imp 239 15371
all 15372
imp 15373 282
imp 15374 89
imp 15375 89
imp 239 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
imp 290 15381
all 15382
imp 8102 278
imp 239 15384
all 15385
imp 15386 210
imp 15387 89
imp 15388 89
imp 239 15389
imp 15390 89
imp 15391 89
all 15392
imp 15393 89
ind 290
= 59 178
imp 15396 89
all 15397
imp 15398 89
imp 8102 15399
imp 239 15400
all 15401
imp 112 89
imp 15402 15403
imp 15404 89
imp 15405 89
imp 230 15406
imp 15407 89
spec 15392 203 1681
mp 8102 8511 1681
mp 8503 8504 15410
intro 15411
dne 15412
intro 15413
intro 15414
gen 15415
mp 15402 1681 15416
mp 112 15417 9607
intro 15418
mp 15405 15195 15419
intro 15420
mp 15408 15409 15421
intro 15422
mp 15394 15395 15423
= 8 571
imp 15425 89
all 15426
imp 15427 89
imp 15428 278
imp 239 15429
all 15430
imp 645 89
imp 15431 15432
imp 15433 89
imp 15434 89
imp 239 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
* 5 178
= 226 15441
imp 15442 89
all 15443
imp 15444 89
* 17 293
= 59 15446
imp 15447 89
all 15448
imp 15449 89
imp 15370 15450
imp 239 15451
all 15452
= 123 15441
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 15453 15458
imp 15459 89
imp 15460 89
imp 15445 15461
imp 15462 89
spec 15438 14736 1681
= 226 178
imp 15465 89
all 15466
imp 15467 89
spec 245 6 5759
mp 239 15469 1681
spec 230 5 1681
mp 15468 15470 15471
mp 15445 1681 15472
imp 15315 89
= 70 122
imp 15475 89
all 15476
imp 15477 89
= 70 158
imp 15479 89
all 15480
imp 15481 89
imp 15478 15482
spec 259 1 1681
spec 258 5 15484
spec 15483 178 15485
imp 373 426
imp 239 15487
spec 15488 1 1681
mp 239 15489 1681
spec 261 17 12783
spec 219 178 10331
mp 15370 15492 1681
mp 15474 15493 1681
mp 297 15491 15494
mp 274 15490 15495
mp 278 15486 15496
mp 15450 1681 15497
intro 15498
= 64 15441
spec 15448 5 1681
= 4314 15446
subst 2017 1 178 1681 2057
* 1 293
= 298 15504
spec 66 178 1681
spec 15505 5 15506
subst 15502 178 1 15503 15507
mp 15500 15501 15508
intro 15509
mp 15450 1681 15510
intro 15511
mp 15474 15499 15512
intro 15513
dne 15514
intro 15515
intro 15516
gen 15517
mp 15453 1681 15518
= 8 15441
imp 15520 89
all 15521
imp 15522 89
spec 6795 1 6796
spec 7240 14736 15524
mp 131 15525 1681
spec 269 1 1681
spec 268 6 15527
mp 15468 15528 15471
mp 15523 15526 15529
mp 15457 15519 15530
intro 15531
mp 15460 15473 15532
intro 15533
mp 15463 15464 15534
intro 15535
intro 15536
mp 131 1681 1681
intro 15538
intro 15539
mp 283 1681 15540
intro 15541
dne 15542
mp 131 15537 15543
intro 15544
mp 281 1681 1681
intro 15546
intro 15547
mp 283 1681 15548
intro 15549
dne 15550
mp 281 15545 15551
intro 15552
mp 284 1681 1681
intro 15554
intro 15555
mp 286 1681 15556
intro 15557
dne 15558
mp 284 15553 15559
intro 15560
mp 286 1681 9084
intro 15562
dne 15563
mp 239 15561 15564
intro 15565
mp 287 15566 1681
mp 15440 1681 15567
intro 15568
gen 15569
mp 289 1681 15570
intro 15571
dne 15572
intro 15573
gen 15574
mp 15383 15424 15575
gen 15576
mp 292 15366 15577
intro 15578
+ 10969 1
= 15580 69
imp 15581 89
all 15582
imp 15583 89
= 25 10969
imp 15585 89
all 15586
imp 15587 89
= 123 1860
imp 15589 89
all 15590
imp 15591 89
+ 1860 1
= 15593 5
imp 15594 89
all 15595
imp 15596 89
imp 15597 131
imp 15592 15598
spec 7241 1560 7242
spec 15599 59 15600
= 5 1560
spec 2014 1560 2015
= 1 10969
refl 1560
law 15605
subst 15604 1560 5 3511 15606
mp 15602 15603 15607
mp 15588 15601 15608
= 15593 158
imp 15610 89
all 15611
imp 15612 89
imp 239 15613
imp 7165 15614
= 157 3008
imp 15616 89
all 15617
imp 15618 89
imp 118 15619
imp 10513 15620
all 15621
spec 2509 5 2510
spec 15622 51 15623
spec 15615 1 15624
mp 6338 15625 6340
mp 239 15626 1681
mp 15584 15609 15627
intro 15628
gen 15629
gen 15630
mp 270 15579 15631
intro 15632
+ 3805 1
= 15634 13512
imp 15635 89
all 15636
imp 15637 89
= 3860 18
imp 15639 89
all 15640
imp 15641 89
imp 15642 7238
all 15643
spec 176 5 1681
spec 15644 1 15645
spec 174 51 15646
= 179 13512
imp 15648 89
all 15649
imp 15650 89
= 15634 178
imp 15652 89
all 15653
imp 15654 89
+ 3810 1
= 15656 293
imp 15657 89
all 15658
imp 15659 89
= 15656 5
imp 15661 89
all 15662
imp 15663 89
imp 4732 15664
imp 15660 15665
+ 3847 1
= 15667 17
imp 15668 89
all 15669
imp 15670 89
= 15667 5
imp 15672 89
all 15673
imp 15674 89
imp 118 15675
imp 15671 15676
all 15677
spec 135 13512 1681
spec 15678 6 15679
spec 15666 5649 15680
= 13512 6
imp 13515 15664
spec 120 13512 1681
spec 15683 6 15684
subst 15315 6 8446 13530 15317
subst 13515 8446 6 15686 13513
mp 15682 15685 15687
mp 15655 15681 15688
= 7 13512
imp 15690 89
all 15691
imp 15692 89
= 675 178
imp 15694 89
all 15695
imp 15696 89
imp 196 4732
imp 15697 15698
spec 5694 203 5695
spec 15699 5649 15700
mp 183 15701 1681
= 203 5649
imp 13540 196
spec 120 203 1681
spec 15704 5649 15705
subst 13543 5649 226 13542 13556
subst 13540 226 5649 15707 13558
mp 15703 15706 15708
mp 15693 15702 15709
mp 15651 15689 15710
mp 15638 15647 15711
intro 15712
gen 15713
gen 15714
mp 263 15633 15715
intro 15716
= 2922 358
imp 15718 89
all 15719
imp 15720 89
* 122 64
= 15722 69
spec 15719 64 1681
* 137 11599
= 15725 1
* 248 5
* 3008 17
= 15728 4314
refl 15727
law 15730
subst 15729 248 17 1681 15731
= 1 15728
spec 3721 5 3728
subst 15733 15727 15722 15734 15731
subst 15726 15727 69 15732 15735
mp 15723 15724 15736
intro 15737
mp 15721 1681 15738
intro 15739
gen 15740
mp 251 1681 15741
intro 15742
dne 15743
intro 15744
gen 15745
gen 15746
gen 15747
mp 260 15717 15748
intro 15749
+ 1844 1
= 15751 69
imp 15752 89
all 15753
imp 15754 89
= 226 1844
imp 15756 89
all 15757
imp 15758 89
= 15751 5
imp 15760 89
all 15761
imp 15762 89
imp 15763 239
imp 15759 15764
spec 8507 1844 8508
spec 15765 59 15766
= 51 1844
imp 2040 239
spec 120 51 1681
spec 15769 1844 15770
= 1 1844
refl 1844
law 15773
subst 15772 1844 51 1845 15774
mp 15768 15771 15775
mp 15759 15767 15776
= 15751 158
imp 15778 89
all 15779
imp 15780 89
imp 239 15781
imp 503 15782
= 10532 3008
imp 15784 89
all 15785
imp 15786 89
imp 118 15787
imp 369 15788
all 15789
spec 10547 5 10548
spec 15790 51 15791
spec 15783 1 15792
mp 235 15793 1681
mp 239 15794 1681
mp 15755 15777 15795
intro 15796
intro 15797
gen 15798
gen 15799
mp 247 15750 15800
intro 15801
imp 107 230
spec 185 0 1681
spec 15803 1 15804
mp 107 15805 8526
gen 15806
mp 231 15802 15807
intro 15808
spec 5694 1 5695
spec 12551 5 15810
spec 4959 1 4960
mp 118 15812 1681
mp 197 15813 1681
mp 196 15811 15814
mp 214 15815 1681
mp 5672 5673 15816
intro 15817
dne 15818
intro 15819
intro 15820
gen 15821
gen 15822
mp 225 15809 15823
intro 15824
mp 202 15051 1681
= 572 122
imp 15827 89
all 15828
imp 15829 89
spec 15828 1 1681
+ 571 5
= 15832 1
= 1 143
refl 145
law 15835
subst 15834 145 17 1681 15836
subst 2660 17 145 15837 2662
= 15832 138
+ 51 3806
+ 122 203
+ 137 6
= 1 15842
= 15842 1
+ 137 8446
= 15845 1
+ 51 3859
= 15847 226
spec 11352 1 11353
refl 3838
law 15850
subst 15848 123 3806 15849 15851
+ 137 226
+ 51 138
= 15853 15854
spec 11364 51 11365
spec 15855 1 15856
subst 15846 3838 15840 15852 15857
= 15842 138
refl 15841
law 15860
subst 15859 203 226 13558 15861
subst 15844 3837 15840 15858 15862
subst 15843 15841 15840 15863 15861
+ 3779 1
+ 3835 5
= 15866 1
+ 3835 1
= 15868 15854
spec 12950 122 12951
spec 15869 1 15870
subst 15867 3838 15840 15852 15871
= 15832 13
refl 675
law 15874
subst 15873 293 3779 11952 15875
subst 15833 15865 15840 15872 15876
subst 15833 15840 15841 15864 15877
subst 15839 203 5 14290 15878
subst 15833 145 17 15838 15879
mp 12546 15831 15880
intro 15881
mp 15830 1681 15882
intro 15883
gen 15884
mp 206 15826 15885
intro 15886
dne 15887
mp 12549 1681 15888
intro 15889
= 122 123
subst 15891 0 1 2886 3550
subst 6218 25 5 1681 15892
mp 37 1681 15893
intro 15894
dne 15895
mp 12549 1681 15896
intro 15897
mp 202 15890 15898
intro 15899
dne 15900
mp 12549 1681 15901
intro 15902
gen 15903
mp 117 1681 15904
intro 15905
dne 15906
intro 15907
intro 15908
gen 15909
gen 15910
mp 221 15825 15911
intro 15912
imp 196 89
= 8 178
imp 15915 89
all 15916
imp 15917 89
imp 15914 15918
all 15919
imp 216 15920
all 15921
imp 107 89
imp 15923 8102
all 15924
ind 216
mp 107 1681 8526
intro 15927
dne 15928
intro 15929
gen 15930
mp 15925 15926 15931
= 25 293
imp 15933 89
all 15934
imp 15935 89
spec 185 1 1681
spec 184 17 15937
imp 15432 373
spec 15939 1 1681
= 572 6
imp 15941 89
all 15942
imp 15943 89
imp 645 15944
spec 185 17 1681
spec 15945 1 15946
mp 131 15947 1681
subst 5691 203 5 14290 15948
mp 12549 1681 15949
intro 15950
mp 282 15940 15951
mp 274 15938 15952
subst 15428 203 5 14290 15953
mp 15936 1681 15954
intro 15955
gen 15956
mp 206 15826 15957
intro 15958
dne 15959
mp 15918 1681 15960
intro 15961
spec 107 6 1681
subst 15370 0 1 2886 15963
mp 15918 1681 15964
intro 15965
mp 202 15962 15966
intro 15967
dne 15968
intro 15969
gen 15970
intro 15971
gen 15972
mp 15922 15932 15973
mp 217 15913 15974
intro 15975
= 203 0
imp 15977 89
= 6 203
imp 15979 89
all 15980
imp 15981 89
imp 15978 15982
imp 208 15983
all 15984
= 0 0
imp 15986 89
= 0 203
imp 15988 89
all 15989
imp 15990 89
imp 15987 15991
ind 208
mp 15986 1681 8538
intro 15994
dne 15995
intro 15996
mp 15992 15993 15997
= 203 203
spec 15980 1 1681
refl 203
law 16001
mp 15999 16000 16002
intro 16003
intro 16004
intro 16005
gen 16006
mp 15985 15998 16007
mp 209 15976 16008
intro 16009
mp 196 15811 1681
spec 119 5 8109
subst 2018 5 1 1681 2038
mp 2017 16012 16013
mp 214 16011 16014
mp 5672 5673 16015
intro 16016
intro 16017
gen 16018
gen 16019
mp 200 16010 16020
intro 16021
nz 1
law 16023
+ 5 203
= 16025 13516
+ 1 6
= 16027 5631
= 6 0
imp 16028 16029
+ 1 178
= 16031 13
= 178 5
imp 16032 16033
all 16034
spec 46 203 1681
spec 16035 0 16036
spec 16030 5 16037
+ 17 6
= 16039 1
= 1 3543
refl 13516
law 16042
subst 16041 13516 5 13520 16043
subst 13496 5 13516 16044 1681
+ 17 8446
= 16046 1
+ 17 226
= 16048 13505
spec 11206 51 11207
spec 16049 1 16050
subst 16047 12408 13493 13503 16051
= 16039 25
refl 16025
law 16054
subst 16053 203 226 13558 16055
subst 16040 12407 13493 16052 16056
subst 16040 13493 7 13535 16057
subst 16040 7 13516 16045 16058
mp 16026 16038 16059
mp 15977 16024 16060
mp 89 1681 16061
intro 16062
gen 16063
mp 189 1681 16064
intro 16065
dne 16066
intro 16067
gen 16068
mp 192 16022 16069
intro 16070
spec 15695 1 1681
+ 293 5
= 16073 203
= 1 145
refl 25
law 16076
subst 16075 25 5 1681 16077
subst 2018 5 25 16078 2038
= 16073 1
+ 51 42
s 25
= 1 6669
= 6669 1
+ 42 51
+ 5 122
+ 16086 51
= 16087 1
+ 1 3777
spec 12409 17 12411
+ 1 3805
+ 5 3810
= 16092 8
refl 16091
law 16094
subst 16093 3805 3777 3809 16095
+ 16086 1
= 16097 11204
spec 22 17 10916
spec 16098 51 16099
subst 16088 16091 16089 16096 16100
subst 16088 16089 16081 16090 16101
s 42
= 1 16087
+ 42 0
s 16105
+ 16086 0
s 16107
= 16108 203
add0 42
law 16110
refl 16106
law 16112
subst 16109 16105 42 16111 16113
addS 42 0
law 16115
subst 16088 16106 16103 16114 16116
refl 16085
law 16118
subst 16104 16085 16103 16117 16119
= 6669 203
spec 3807 1 3808
refl 16082
law 16123
subst 16121 25 42 16122 16124
subst 16084 16103 16085 16120 16125
subst 16084 16085 16081 16102 16126
subst 16083 16082 16081 16127 16124
+ 3779 5
= 16129 1
+ 51 145
= 16131 226
refl 13505
law 16133
subst 16132 25 42 16122 16134
= 15865 3838
spec 12950 17 12951
spec 16136 1 16137
subst 16130 13505 16081 16135 16138
= 16073 13
refl 179
law 16141
subst 16140 178 3777 3825 16142
subst 16080 13504 16081 16139 16143
subst 16080 16081 16082 16128 16144
subst 16074 25 5 16079 16145
mp 180 16072 16146
intro 16147
mp 15697 1681 16148
intro 16149
gen 16150
mp 117 1681 16151
intro 16152
dne 16153
intro 16154
gen 16155
gen 16156
mp 186 16071 16157
intro 16158
spec 140 1 1681
+ 123 5
= 16161 18
= 3860 123
= 3859 122
imp 16163 16164
= 8643 8
= 8642 5
imp 16166 16167
all 16168
spec 40 123 1681
spec 16169 17 16170
spec 16165 5 16171
+ 3859 17
= 16173 1
+ 1 16086
+ 143 5
= 1 16176
= 16176 1
+ 3772 5
= 16179 1
+ 5 3806
spec 32 122 11222
+ 17 3859
= 16183 25
refl 11204
law 16185
subst 16184 123 3806 15849 16186
+ 3772 1
+ 17 138
= 16188 16189
spec 10874 122 10875
spec 16190 1 16191
subst 16180 11204 16181 16187 16192
subst 16180 16181 16175 16182 16193
= 16176 13
spec 11352 5 11353
refl 169
law 16197
subst 16195 145 16086 16196 16198
subst 16178 16097 16175 16194 16199
subst 16177 169 16175 16200 16198
+ 3806 5
+ 5 137
+ 16203 17
= 16204 1
+ 1 145
+ 5 143
= 16207 8
refl 16206
law 16209
subst 16208 145 16086 16196 16210
+ 16203 1
= 16212 3841
spec 22 122 10916
spec 16213 5 16214
subst 16205 16206 16175 16211 16215
= 16173 42
refl 16161
law 16218
subst 16217 123 3806 15849 16219
subst 16174 16202 16175 16216 16220
subst 16174 16175 169 16201 16221
subst 16174 169 18 1681 16222
mp 16162 16172 16223
mp 124 16160 16224
intro 16225
mp 142 1681 16226
intro 16227
gen 16228
mp 172 1681 16229
intro 16230
dne 16231
intro 16232
gen 16233
gen 16234
gen 16235
mp 177 16159 16236
intro 16237
+ 1433 1
= 16239 156
imp 16240 89
all 16241
imp 16242 89
+ 3621 1
= 16244 1433
imp 16245 89
all 16246
imp 16247 89
+ 5570 2922
+ 1433 16249
= 16250 156
spec 16246 16249 1681
+ 4470 64
+ 3621 16253
= 16254 1225
= 1 10762
refl 485
law 16257
subst 16256 485 137 1681 16258
subst 9770 137 485 16259 9772
* 10762 5
+ 4470 16261
+ 3621 16262
* 10762 1
= 16263 16264
= 1 3859
refl 123
law 16267
subst 16266 123 17 1681 16268
subst 2660 17 123 16269 2662
= 16263 1
+ 5570 1329
+ 2112 16272
+ 64 16273
* 485 123
* 10762 3859
= 1 16276
= 16276 1
* 8153 3806
* 8163 16203
= 16280 1
+ 64 5570
+ 2112 1329
+ 16282 16283
+ 11599 4470
+ 1072 4391
+ 16285 16286
= 16287 1
+ 5570 16283
+ 64 16289
+ 4470 16286
+ 11599 16291
= 16292 11616
+ 4470 2445
+ 1072 12935
= 16294 16295
spec 13961 2112 13962
spec 16296 1329 16297
refl 16290
law 16299
subst 16293 16289 16273 16298 16300
+ 16285 1
+ 11599 12935
= 16302 16303
spec 11726 5570 11727
spec 16304 16283 16305
subst 16288 16290 16274 16301 16306
* 5 3806
* 374 3806
+ 16308 16309
* 17 16203
* 522 16203
+ 16311 16312
= 16313 1
+ 16282 16309
+ 16285 16312
= 16316 16302
= 16312 1
+ 2927 1433
+ 11429 3621
= 16320 1
+ 2112 1433
+ 1072 3621
= 16323 2445
spec 11436 122 11437
refl 16322
law 16326
subst 16324 1433 1329 16325 16327
+ 1 3621
= 16320 16329
refl 16319
law 16331
subst 16330 2927 2112 11438 16332
subst 16321 16322 16283 16328 16333
* 522 8
+ 11429 11435
= 16335 16336
* 529 8
* 529 5
+ 16339 14105
= 16338 16340
all 16341
spec 74 374 1681
spec 16342 1 16343
spec 16337 122 16344
subst 16318 16319 16283 16334 16345
refl 16315
law 16347
subst 16317 16309 16283 16346 16348
+ 1 16312
= 16313 16350
= 16311 1
+ 59 5570
+ 69 4470
= 16354 13800
refl 16353
law 16356
subst 16355 59 64 12995 16357
spec 10983 1 10984
spec 72 122 16359
subst 16352 16353 16282 16358 16360
refl 16310
law 16362
subst 16351 16308 16282 16361 16363
subst 16314 16315 16284 16349 16364
* 8163 1
+ 70 11435
= 16366 16367
* 145 1
+ 248 59
= 16369 16370
all 16371
spec 80 5 1681
spec 16372 374 16373
spec 16368 3806 16374
subst 16281 16310 16284 16365 16375
subst 16281 16284 16274 16307 16376
* 8153 123
* 8163 3859
= 16379 16366
refl 16378
law 16381
subst 16380 123 3806 15849 16382
* 1 3859
= 16276 16384
spec 11075 5 11076
refl 16275
law 16387
subst 16385 485 8153 16386 16388
subst 16278 16378 16279 16383 16389
subst 16278 16279 16274 16377 16390
subst 16277 16275 16274 16391 16388
+ 2112 5570
+ 64 16393
+ 1329 16394
+ 1072 4470
+ 11599 16396
+ 4391 16397
= 16398 1
+ 1329 16393
+ 64 16400
+ 4391 16396
+ 11599 16402
= 16403 11616
= 16402 1
+ 1329 5570
+ 2112 16406
+ 4391 4470
+ 1072 16408
= 16409 2445
+ 4391 1
+ 1 4391
= 16411 16412
spec 15 1329 1681
spec 16413 5570 16414
refl 16407
law 16416
subst 16410 16406 16272 16415 16417
+ 4391 2445
+ 1072 16411
= 16419 16420
+ 4418 8
+ 4418 1
+ 5 16423
= 16422 16424
all 16425
spec 34 1329 1681
spec 16426 2112 16427
spec 16421 5570 16428
subst 16405 16407 16273 16418 16429
refl 16401
law 16431
subst 16404 16400 16273 16430 16432
+ 4391 11616
+ 11599 16411
= 16434 16435
spec 16426 64 16427
spec 16436 16393 16437
subst 16399 16401 16274 16433 16438
* 485 1
+ 5570 16440
+ 1329 16441
+ 4391 16262
= 16443 16411
= 16262 1
+ 64 2112
+ 5570 16446
+ 11599 1072
+ 4470 16448
= 16449 1
+ 5570 2112
+ 64 16451
+ 4470 1072
+ 11599 16453
= 16454 11616
spec 13801 2112 13802
refl 16452
law 16457
subst 16455 16451 16393 16456 16458
+ 4470 11616
= 16460 16303
spec 13961 64 13962
spec 16461 2112 16462
subst 16450 16452 16394 16459 16463
= 16262 12935
= 16261 1
* 8153 1
* 8163 5
= 16468 1
+ 59 2927
+ 69 11429
= 16471 1
+ 64 2927
+ 11599 11429
= 16474 11616
refl 16473
law 16476
subst 16475 2927 2112 11438 16477
= 16471 11442
refl 16470
law 16480
subst 16479 59 64 12995 16481
subst 16472 16473 16446 16478 16482
spec 16368 1 16374
subst 16469 16470 16446 16483 16484
= 16261 64
refl 16440
law 16487
subst 16486 485 8153 16386 16488
subst 16466 16467 16446 16485 16489
refl 16441
law 16491
subst 16465 16440 16446 16490 16492
subst 16445 16447 16394 16464 16493
refl 16442
law 16495
subst 16444 16441 16394 16494 16496
+ 1 16262
= 16263 16498
+ 1433 16441
refl 16500
law 16501
subst 16499 1433 1329 16325 16502
subst 16271 16442 16395 16497 16503
subst 16271 16395 16274 16439 16504
subst 16271 16274 16275 16392 16505
subst 16265 123 17 16270 16506
subst 16255 485 137 16260 16507
mp 16251 16252 16508
intro 16509
mp 16248 1681 16510
intro 16511
gen 16512
mp 126 1681 16513
intro 16514
dne 16515
mp 16243 1681 16516
intro 16517
gen 16518
mp 141 1681 16519
intro 16520
dne 16521
intro 16522
intro 16523
gen 16524
gen 16525
gen 16526
gen 16527
mp 168 16238 16528
intro 16529
+ 3769 1
= 16531 143
imp 16532 89
all 16533
imp 16534 89
+ 1436 1
= 16536 3769
imp 16537 89
all 16538
imp 16539 89
+ 3769 8
= 16541 143
spec 16538 8 1681
+ 1436 18
= 16544 3806
+ 10762 1
= 16544 16546
= 16544 1
+ 5 3832
+ 1 16549
+ 485 123
+ 10762 3859
= 1 16552
= 16552 1
+ 8153 3806
+ 8163 16203
= 16556 1
+ 1 3832
+ 5 16558
spec 32 3832 11222
+ 374 3806
+ 5 16561
+ 522 16203
+ 17 16563
= 16564 25
= 16563 1
+ 1 3769
+ 5 1436
= 16568 8
spec 11075 122 11076
refl 16567
law 16571
subst 16569 3769 3832 16570 16572
+ 529 8
+ 5 2480
= 16574 16575
all 16576
spec 34 374 1681
spec 16577 1 16578
spec 3797 122 16579
subst 16566 16567 16558 16573 16580
refl 16562
law 16582
subst 16565 16561 16558 16581 16583
+ 17 2423
= 8168 16585
spec 10874 374 10875
spec 16586 3806 16587
subst 16557 16562 16559 16584 16588
subst 16557 16559 16550 16560 16589
+ 8153 123
+ 8163 3859
= 16592 8168
refl 16591
law 16594
subst 16593 123 3806 15849 16595
+ 1 3859
= 16552 16597
refl 16551
law 16599
subst 16598 485 8153 16386 16600
subst 16554 16591 16555 16596 16601
subst 16554 16555 16550 16590 16602
subst 16553 16551 16550 16603 16600
+ 3832 13
+ 137 522
+ 16606 10925
= 16607 1
+ 1 8153
+ 122 16609
+ 5 8163
+ 137 16611
= 16612 1
+ 122 8153
+ 1 16614
+ 137 8163
+ 5 16616
= 16617 8
+ 137 25
= 16619 16189
spec 11364 5 11365
spec 16620 374 16621
refl 16615
law 16623
subst 16618 16614 16549 16622 16624
spec 3842 8153 11372
subst 16613 16615 16550 16625 16626
+ 374 13
+ 122 16628
+ 522 10925
+ 137 16630
= 16631 138
= 16630 1
+ 1 485
+ 5 10762
= 16635 8
refl 16634
law 16637
subst 16636 485 8153 16386 16638
spec 3797 5 16579
subst 16633 16634 16609 16639 16640
refl 16629
law 16642
subst 16632 16628 16609 16641 16643
+ 16606 1
+ 137 2423
= 16645 16646
+ 485 1
= 16648 11361
all 16649
spec 23 122 1681
spec 16650 374 16651
spec 16647 13 16652
subst 16608 16629 16610 16644 16653
subst 16608 16610 16550 16627 16654
+ 3832 8
+ 16606 18
= 16657 16645
refl 16656
law 16659
subst 16658 8 13 7031 16660
+ 1 18
= 16544 16662
refl 16541
law 16664
subst 16663 3769 3832 16570 16665
subst 16548 16656 16605 16661 16666
subst 16548 16605 16550 16655 16667
subst 16548 16550 16551 16604 16668
subst 16547 123 17 16270 16669
subst 16545 485 137 16260 16670
mp 16542 16543 16671
intro 16672
mp 16540 1681 16673
intro 16674
gen 16675
mp 126 1681 16676
intro 16677
dne 16678
mp 16535 1681 16679
intro 16680
gen 16681
mp 141 1681 16682
intro 16683
dne 16684
intro 16685
intro 16686
gen 16687
gen 16688
gen 16689
gen 16690
mp 155 16530 16691
intro 16692
= 3840 17
spec 2497 8 1681
+ 374 18
= 16696 1
= 16696 13
= 1 8642
subst 16699 3859 122 1681 8760
refl 122
law 16701
subst 12738 122 3859 16700 16702
+ 1 16203
+ 8642 5
= 1 16705
= 16705 1
+ 806 5
= 16708 1
+ 5 8175
spec 32 137 11222
+ 17 485
= 16712 25
spec 3786 1 3787
refl 3841
law 16715
subst 16713 138 8175 16714 16716
+ 806 1
+ 17 2406
= 16718 16719
spec 10874 137 10875
spec 16720 1 16721
subst 16709 3841 16710 16717 16722
subst 16709 16710 16704 16711 16723
= 16705 13
spec 3786 5 3787
refl 3860
law 16727
subst 16725 3859 16203 16726 16728
subst 16707 16212 16704 16724 16729
subst 16706 3860 16704 16730 16728
+ 137 13
+ 374 10925
= 16733 1
+ 5 8642
= 16735 8
refl 16597
law 16737
subst 16736 3859 16203 16726 16738
spec 3798 1 3799
spec 11363 5 16740
subst 16734 16597 16704 16739 16741
= 16696 2406
refl 3840
law 16744
subst 16743 8 13 7031 16745
subst 16697 16732 16704 16742 16746
subst 16697 16704 3860 16731 16747
subst 16698 3859 122 16703 16748
subst 16697 123 17 16270 16749
mp 16694 16695 16750
intro 16751
mp 2499 1681 16752
intro 16753
gen 16754
mp 126 1681 16755
intro 16756
dne 16757
mp 7238 1681 16758
intro 16759
gen 16760
mp 126 1681 16761
intro 16762
dne 16763
intro 16764
intro 16765
gen 16766
gen 16767
gen 16768
mp 136 16693 16769
intro 16770
= 13516 1
spec 116 0 1681
= 3543 1
subst 16774 5 1 1681 13520
mp 16772 16773 16775
intro 16776
intro 16777
gen 16778
gen 16779
mp 121 16771 16780
intro 16781
= 5649 203
spec 110 51 1681
= 1 6
subst 16785 203 226 13558 16002
subst 13544 226 203 16786 13542
mp 16783 16784 16787
intro 16788
gen 16789
mp 113 16782 16790
intro 16791
spec 105 1 1681
spec 3 1 1681
mp 3 16793 16794
intro 16795
gen 16796
mp 108 16792 16797
intro 16798
= 5631 1
spec 100 0 1681
mp 16800 16801 13548
intro 16802
gen 16803
mp 103 16799 16804
intro 16805
spec 95 1 1681
mp 56 16807 1739
intro 16808
gen 16809
mp 98 16806 16810
intro 16811
spec 90 51 1681
mp 53 16813 11027
intro 16814
gen 16815
mp 93 16812 16816
intro 16817
* 69 203
* 5 203
* 17 16820
= 16819 16821
imp 84 16822
all 16823
* 59 0
* 1 0
* 5 16826
= 16825 16827
ind 84
* 69 0
= 16830 1
* 5 0
= 8596 70
= 1 16832
mul0 1
law 16835
refl 16826
law 16837
subst 16834 16826 0 16836 16838
refl 16832
law 16840
subst 16833 0 16826 16839 16841
= 1 8596
mul0 5
law 16844
subst 16843 16832 0 16845 16841
subst 2858 16832 16827 16842 16846
mul0 59
law 16848
subst 16831 0 16827 16847 16849
mp 16828 16829 16850
* 358 6
= 16852 1
+ 82 69
* 358 5
+ 16855 358
= 16856 1
+ 83 69
+ 14212 358
= 16859 1
+ 59 5
* 17 16861
+ 69 17
* 122 16863
= 16864 248
* 17 6
= 1 16866
mulS 5 1
law 16868
refl 16820
law 16870
subst 16867 16820 16861 16869 16871
refl 16862
law 16873
subst 16865 16861 16820 16872 16874
= 1 16864
+ 69 1
* 122 16877
+ 14212 248
= 16878 16879
spec 11791 59 11792
spec 16880 5 16881
subst 16876 16862 16858 16882 16874
subst 16860 16862 16821 16875 16883
= 16856 13298
refl 16854
law 16886
subst 16885 82 83 1681 16887
subst 16857 16858 16821 16884 16888
mulS 69 1
law 16890
subst 16853 16854 16821 16889 16891
intro 16892
gen 16893
mp 16824 16851 16894
gen 16895
gen 16896
mp 87 16818 16897
intro 16898
* 6497 5
= 16900 1
* 1 18
* 5 6497
= 16903 1
+ 4314 64
+ 5570 11599
= 16906 1
+ 70 64
+ 158 11599
= 16909 8556
spec 66 1 1681
spec 65 5 16911
refl 16908
law 16913
subst 16910 64 59 16912 16914
+ 1 11599
= 16906 16916
spec 65 17 16911
refl 16905
law 16919
subst 16917 4314 70 16918 16920
subst 16907 16908 77 16915 16921
* 5 123
+ 5570 59
= 16923 16924
spec 73 17 11019
spec 16925 5 16926
subst 16904 16905 77 16922 16927
* 6497 1
* 1 6497
= 16929 16930
spec 66 18 1681
spec 16931 1 16932
subst 16901 16902 77 16928 16933
gen 16934
gen 16935
gen 16936
mp 81 16899 16937
intro 16938
* 17 16025
* 17 203
+ 69 16941
= 16940 16942
imp 72 16943
all 16944
* 5 5631
+ 59 16832
= 16946 16947
ind 72
* 17 13516
= 16950 1
= 69 1
+ 59 0
+ 69 0
= 16954 16877
refl 16953
law 16956
subst 16955 0 16832 16846 16957
= 1 16954
add0 59
law 16960
subst 16959 16953 59 16961 16957
subst 16952 16953 16947 16958 16962
= 16950 70
refl 16946
law 16965
subst 16964 5631 1 13548 16966
subst 16951 59 16947 16963 16967
mp 16948 16949 16968
* 122 16039
= 16970 1
* 17 9
* 122 1011
= 16973 1
+ 68 17
* 122 18
+ 16976 122
= 16977 1
+ 71 17
+ 358 158
+ 16980 122
= 16981 1
+ 70 17
+ 69 16983
+ 158 122
+ 358 16985
+ 358 1
= 16986 16987
* 122 6
= 1 16989
mulS 17 1
law 16991
refl 16941
law 16993
subst 16990 16941 16983 16992 16994
refl 16984
law 16996
subst 16988 16983 16941 16995 16997
+ 16980 1
+ 358 8556
= 16999 17000
+ 3434 5
+ 17002 1
+ 3434 8
= 17003 17004
all 17005
spec 23 69 1681
spec 17006 70 17007
spec 17001 17 17008
subst 16982 16984 16942 16998 17009
= 16977 3806
refl 16975
law 17012
subst 17011 68 71 1681 17013
subst 16978 16979 16942 17010 17014
mulS 17 8
law 17016
subst 16974 16975 16942 17015 17017
= 16970 248
addS 5 1
law 17020
refl 16940
law 17022
subst 17019 16025 9 17021 17023
subst 16971 16972 16942 17018 17024
intro 17025
gen 17026
mp 16945 16969 17027
gen 17028
gen 17029
mp 75 16939 17030
intro 17031
= 16820 15072
imp 65 17033
all 17034
= 16826 48
ind 65
= 16832 1
subst 8624 48 0 8622 8626
subst 17038 0 48 17039 16836
mp 17036 17037 17040
= 16866 1
= 16863 1
+ 64 5
* 6 17
= 1 17045
spec 62 1 1681
spec 61 5 17047
refl 15072
law 17049
subst 17046 15072 17044 17048 17050
= 16863 42
refl 16861
law 17053
subst 17052 59 64 1681 17054
subst 17043 17044 15072 17051 17055
subst 17042 16861 15072 17056 16869
intro 17057
gen 17058
mp 17035 17041 17059
gen 17060
mp 67 17032 17061
intro 17062
* 6 203
+ 16820 203
= 17064 17065
imp 61 17066
all 17067
+ 16826 0
= 15196 17069
ind 61
= 15200 1
+ 16832 0
= 1 17073
add0 16826
law 17075
refl 17069
law 17077
subst 17074 17069 16826 17076 17078
subst 2858 16826 17069 17079 16839
subst 17072 0 17069 17080 15204
mp 17070 17071 17081
* 178 6
= 17083 1
+ 13765 178
= 17085 1
+ 60 6
+ 69 5
+ 17088 178
= 17089 1
+ 60 5
s 17091
+ 17088 17
s 17093
= 17094 1
+ 16861 1
s 17096
+ 16863 5
s 17098
= 17099 1
+ 16861 203
+ 16863 6
= 17102 16027
refl 17101
law 17104
subst 17103 16861 16820 16872 17105
= 1 17102
addS 16861 1
law 17108
subst 17107 17101 17097 17109 17105
subst 17100 17101 17065 17106 17110
= 17094 203
+ 17088 1
+ 16877 5
= 17113 17114
+ 455 1
+ 16987 5
= 17116 17117
all 17118
spec 29 59 1681
spec 17119 1 17120
spec 17115 5 17121
refl 17092
law 17123
subst 17112 17091 17096 17122 17124
subst 17095 17097 17065 17111 17125
addS 60 5
law 17127
subst 17090 17092 17065 17126 17128
= 17085 16031
subst 17130 58 60 1681 15324
subst 17086 17087 17065 17129 17131
mulS 6 1
law 17133
subst 17084 15322 17065 17132 17134
intro 17135
gen 17136
mp 17068 17082 17137
gen 17138
mp 63 17063 17139
intro 17140
* 51 203
= 17142 203
imp 56 17143
all 17144
* 51 0
= 17146 0
ind 56
mul0 51
law 17149
mp 17147 17148 17150
* 51 6
= 17152 1
+ 55 51
+ 1053 51
= 17155 1
+ 55 0
s 17157
+ 1053 0
s 17159
= 17160 1
s 55
= 1054 203
refl 17162
law 17164
subst 17163 55 1 1681 17165
= 17160 203
add0 55
law 17168
refl 17158
law 17170
subst 17167 17157 55 17169 17171
subst 17161 17162 203 17166 17172
addS 55 0
law 17174
subst 17156 17158 203 17173 17175
mulS 51 1
law 17177
subst 17153 17154 203 17176 17178
intro 17179
gen 17180
mp 17145 17151 17181
mp 57 17141 17182
intro 17183
= 1560 1
+ 16826 1
+ 16832 5
= 17187 1
= 17187 13
refl 17186
law 17190
subst 17189 16826 0 16836 17191
subst 17188 2 1 16794 17192
mulS 1 0
law 17194
subst 17185 17186 1 17193 17195
gen 17196
mp 54 17184 17197
intro 17198
* 0 203
= 17200 0
imp 49 17201
all 17202
* 0 0
= 17204 0
ind 49
mul0 0
law 17207
mp 17205 17206 17208
* 0 6
= 17210 1
+ 48 0
+ 8623 0
= 17213 1
add0 48
law 17215
subst 17214 48 0 1681 17216
mulS 0 1
law 17218
subst 17211 17212 0 17217 17219
intro 17220
gen 17221
mp 17203 17209 17222
mp 50 17199 17223
intro 17224
= 123 25
imp 17226 4220
= 138 8
= 137 5
imp 17228 17229
all 17230
spec 40 17 1681
spec 17231 5 17232
spec 17227 1 17233
= 145 1
= 16086 1
spec 14 5 13541
subst 17236 13 8 17237 1681
subst 17235 42 8 17238 16122
mp 36 17234 17239
intro 17240
gen 17241
gen 17242
gen 17243
mp 47 17225 17244
intro 17245
+ 17 203
= 17247 16025
imp 17248 37
imp 38 17249
all 17250
= 13516 5631
imp 17252 114
ind 38
subst 16774 5631 1 13548 1681
subst 2013 13516 1 17255 16044
intro 17256
mp 17253 17254 17257
= 16082 9
inj 25 8
law 17260
+ 122 6
= 17262 1
subst 17263 16025 9 17021 1681
= 1 17262
addS 17 1
law 17266
refl 17247
law 17268
subst 17265 17247 16082 17267 17269
subst 16084 17247 9 17264 17270
mp 17259 17261 17271
mp 36 1681 17272
intro 17273
intro 17274
gen 17275
mp 17251 17258 17276
gen 17277
gen 17278
mp 41 17246 17279
intro 17280
+ 122 18
= 17282 1
+ 6497 5
= 17284 1
+ 10925 1
+ 17 122
+ 17287 1
= 17288 11643
spec 10874 17 10875
spec 17289 1 17290
= 17284 13
spec 3807 5 3808
refl 19
law 17294
subst 17292 18 10925 17293 17295
subst 17285 17286 31 17291 17296
= 1 17284
= 8379 11642
spec 3862 5 3863
spec 17299 1 17300
subst 17298 19 20 17301 17295
subst 17283 19 31 17297 17302
gen 17303
gen 17304
gen 17305
mp 35 17281 17306
intro 17307
+ 17 13
+ 145 17
= 1 17310
spec 3862 1 3863
spec 10873 5 17312
refl 26
law 17314
subst 17311 26 17309 17313 17315
= 17282 123
refl 20
law 17318
subst 17317 8 13 7031 17319
subst 17283 17309 26 17316 17320
subst 17285 20 26 17321 17301
gen 17322
gen 17323
gen 17324
mp 30 17308 17325
intro 17326
+ 18 203
+ 17 16025
= 17328 17329
imp 21 17330
all 17331
+ 8 0
+ 5 5631
= 17333 17334
ind 21
+ 18 0
= 17337 1
= 18 25
= 1 13516
refl 5631
law 17341
subst 17340 5631 1 13548 17342
subst 17339 1 5631 17343 6913
add0 8
law 17345
subst 17338 8 17334 17344 17346
mp 17335 17336 17347
+ 6497 6
= 17349 1
s 19
s 17284
= 17352 1
s 20
s 17282
= 17355 1
+ 17 9
+ 122 1011
= 17358 123
= 1 16039
subst 17360 16025 9 17021 16055
refl 17357
law 17362
subst 17359 9 16025 17361 17363
= 1 17358
addS 17 8
law 17366
subst 17365 17357 17354 17367 17363
subst 17356 17357 17329 17364 17368
= 17352 203
refl 17351
law 17371
subst 17370 19 20 1681 17372
subst 17353 17354 17329 17369 17373
addS 18 1
law 17375
subst 17350 17351 17329 17374 17376
intro 17377
gen 17378
mp 17332 17348 17379
gen 17380
gen 17381
mp 24 17327 17382
intro 17383
= 16025 13488
imp 14 17385
all 17386
= 5631 2
ind 14
+ 0 5
= 1 17390
refl 2
law 17392
subst 17391 2 1 16794 17393
subst 16772 1 2 17394 13548
mp 17388 17389 17395
= 1011 1
s 13
= 1 13491
spec 11 1 1681
spec 10 5 17400
subst 17399 13488 17398 17401 13560
= 1011 203
refl 9
law 17404
subst 17403 8 13 1681 17405
subst 17397 17398 13488 17402 17406
subst 16040 9 13488 17407 17021
intro 17408
gen 17409
mp 17387 17396 17410
gen 17411
mp 16 17384 17412
intro 17413
+ 6 203
s 16025
= 17415 17416
imp 10 17417
all 17418
+ 203 0
= 17420 13545
ind 10
+ 6 0
= 17423 1
subst 15979 1 5631 17343 16002
add0 203
law 17426
subst 17424 203 13545 17425 17427
mp 17421 17422 17428
+ 178 6
= 17430 1
s 7
s 13494
= 17433 1
s 9
s 1011
= 17436 203
refl 17435
law 17438
subst 17437 9 16025 17361 17439
= 17433 203
refl 17432
law 17442
subst 17441 7 9 1681 17443
subst 17434 17435 17416 17440 17444
addS 6 1
law 17446
subst 17431 17432 17416 17445 17447
intro 17448
gen 17449
mp 17419 17429 17450
gen 17451
mp 12 17414 17452
intro 17453
+ 0 203
= 17455 203
imp 3 17456
all 17457
+ 0 0
= 17459 0
ind 3
add0 0
law 17462
mp 17460 17461 17463
+ 0 6
= 17465 1
s 2
s 17390
= 17468 203
refl 17467
law 17470
subst 17469 2 1 1681 17471
addS 0 1
law 17473
subst 17466 17467 203 17472 17474
intro 17475
gen 17476
mp 17458 17464 17477
mp 4 17454 17478"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 12
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 12 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 4 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n0 = 0) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) * n1) = n0) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False)) → ((((∀ n0 : Nat, (n0 = n0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 + n8) = (n6 + n3)) → False)) → False))))))) → ((∀ n5 : Nat, (((n4 + n5) = (n2 * n3)) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((n8 + n12) = n9) → False)) → False) → ((∀ n12 : Nat, (((n10 + n12) = n11) → False)) → False)))))))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 + n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n0 = 0) → False))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) * n1) = n0))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((n0 * n1) = n0))) ∧ ((∀ n0 : Nat, (n0 = n0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → (∃ n8 : Nat, ((n7 + n8) = (n6 + n3))))))))) → (∃ n5 : Nat, ((n4 + n5) = (n2 * n3))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)))) → ((∃ n12 : Nat, ((n8 + n12) = n9)) → (∃ n12 : Nat, ((n10 + n12) = n11))))))))))))) → (∃ n7 : Nat, ((n5 + n7) = n6)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n7 + n8))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 + n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ 0)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0))))))))))))))))))))))) :=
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
