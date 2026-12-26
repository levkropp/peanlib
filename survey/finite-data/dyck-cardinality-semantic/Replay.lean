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
s 83
+ 84 2
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 83 4
s 101
= 85 102
imp 103 10
all 104
imp 105 10
v n5
* 2 102
+ 108 83
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
= 32 4
imp 117 10
all 118
imp 119 10
+ 83 2
* 83 14
s 122
= 121 123
imp 124 10
all 125
imp 126 10
* 2 123
+ 128 82
= 0 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 127 134
imp 135 10
+ 107 2
v n9
= 137 138
imp 139 10
all 140
imp 141 10
+ 4 0
= 143 40
s 107
v n15
* 145 146
s 147
= 3 148
imp 149 10
all 150
imp 151 10
v n16
* 2 148
+ 154 0
= 153 155
imp 156 10
all 157
imp 158 10
imp 159 10
imp 152 160
imp 161 10
* 5 146
s 163
= 25 164
imp 165 10
all 166
imp 167 10
* 2 164
+ 169 14
= 153 170
imp 171 10
all 172
imp 173 10
imp 174 10
imp 168 175
imp 176 10
* 145 33
s 178
= 32 179
imp 180 10
all 181
imp 182 10
* 2 179
+ 184 6
= 40 185
imp 186 10
all 187
imp 188 10
imp 189 10
imp 183 190
imp 191 10
* 0 14
+ 6 193
s 194
+ 195 2
s 145
* 197 33
s 198
= 196 199
imp 200 10
all 201
imp 202 10
* 2 199
+ 204 194
= 40 205
imp 206 10
all 207
imp 208 10
imp 209 10
imp 203 210
imp 211 10
imp 192 212
imp 177 213
imp 162 214
imp 144 215
imp 142 216
all 217
all 218
all 219
all 220
all 221
s 5
* 223 14
s 224
= 32 225
imp 226 10
all 227
imp 228 10
* 2 225
+ 230 6
= 0 231
imp 232 10
all 233
imp 234 10
imp 235 10
imp 229 236
imp 237 10
v n10
* 223 239
s 240
= 32 241
imp 242 10
all 243
imp 244 10
v n11
* 2 241
+ 247 6
= 246 248
imp 249 10
all 250
imp 251 10
imp 252 10
imp 245 253
imp 254 10
imp 255 10
imp 238 256
imp 257 10
imp 258 10
imp 222 259
imp 260 10
imp 261 10
imp 136 262
imp 263 10
imp 264 10
all 265
imp 266 10
imp 267 10
all 268
imp 269 10
imp 270 10
all 271
imp 272 10
imp 120 273
all 274
v n13
* 145 276
s 277
= 3 278
imp 279 10
all 280
imp 281 10
v n14
* 2 278
+ 284 0
= 283 285
imp 286 10
all 287
imp 288 10
imp 289 10
imp 282 290
imp 291 10
* 5 276
s 293
= 25 294
imp 295 10
all 296
imp 297 10
* 2 294
+ 299 14
= 283 300
imp 301 10
all 302
imp 303 10
imp 304 10
imp 298 305
imp 306 10
imp 307 213
imp 292 308
imp 144 309
imp 142 310
all 311
all 312
all 313
all 314
all 315
* 223 40
s 317
= 32 318
imp 319 10
all 320
imp 321 10
* 2 318
+ 323 6
= 138 324
imp 325 10
all 326
imp 327 10
imp 328 10
imp 322 329
imp 330 10
imp 331 10
imp 238 332
imp 333 10
imp 334 10
imp 316 335
imp 336 10
imp 337 10
imp 136 338
imp 339 10
imp 340 10
all 341
imp 342 10
imp 343 10
all 344
imp 345 10
imp 346 10
all 347
imp 348 10
imp 120 349
all 350
* 1 26
s 352
= 25 353
imp 354 10
all 355
imp 356 10
* 2 353
+ 358 14
= 33 359
imp 360 10
all 361
imp 362 10
imp 363 10
imp 357 364
imp 365 10
* 1 4
s 367
= 32 368
imp 369 10
all 370
imp 371 10
* 2 368
+ 373 6
= 107 374
imp 375 10
all 376
imp 377 10
imp 378 10
imp 372 379
imp 380 10
= 6 2
imp 381 382
imp 366 383
imp 351 384
imp 275 385
imp 116 386
imp 100 387
all 388
all 389
all 390
all 391
all 392
all 393
all 394
imp 395 10
imp 81 396
imp 397 10"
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
= 113 512
imp 717 89
all 718
imp 719 89
v n13
* 283 721
s 722
= 169 723
imp 724 89
all 725
imp 726 89
v n14
* 1 723
+ 729 17
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
v n11
* 283 738
s 739
= 7 740
imp 741 89
all 742
imp 743 89
v n12
* 1 740
+ 746 5
= 745 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 744 752
imp 753 89
imp 754 104
imp 737 755
imp 720 756
all 757
all 758
all 759
+ 364 1
= 761 690
imp 762 89
all 763
imp 764 89
+ 127 112
= 766 519
v n15
* 563 768
s 769
= 665 770
imp 771 89
all 772
imp 773 89
v n16
* 1 770
+ 776 112
= 775 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 774 782
imp 783 89
* 561 768
s 785
= 169 786
imp 787 89
all 788
imp 789 89
* 1 786
+ 791 17
= 775 792
imp 793 89
all 794
imp 795 89
imp 796 89
imp 790 797
imp 798 89
* 563 738
s 800
= 7 801
imp 802 89
all 803
imp 804 89
* 1 801
+ 806 5
= 745 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 805 812
imp 813 89
+ 5 348
s 815
+ 816 1
s 563
* 818 738
s 819
= 817 820
imp 821 89
all 822
imp 823 89
* 1 820
+ 825 815
= 745 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 824 831
imp 832 89
imp 814 833
imp 799 834
imp 784 835
imp 767 836
imp 765 837
all 838
all 839
all 840
all 841
all 842
* 563 721
s 844
= 665 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 112
= 728 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
* 561 721
s 859
= 169 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 17
= 728 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
v n9
* 563 874
s 875
= 7 876
imp 877 89
all 878
imp 879 89
v n10
* 1 876
+ 882 5
= 881 883
imp 884 89
all 885
imp 886 89
imp 887 89
imp 880 888
imp 889 89
* 818 874
s 891
= 817 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 815
= 881 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
imp 890 905
imp 873 906
imp 858 907
imp 767 908
imp 765 909
all 910
all 911
all 912
all 913
all 914
* 51 512
s 916
= 216 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 0
= 519 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
* 51 127
s 931
= 216 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 0
= 364 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
s 283
* 946 512
s 947
= 169 948
imp 949 89
all 950
imp 951 89
* 1 948
+ 953 17
= 519 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
* 946 127
s 962
= 7 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 5
= 364 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
imp 976 104
imp 961 977
imp 945 978
imp 930 979
imp 915 980
imp 843 981
imp 760 982
all 983
all 984
all 985
all 986
all 987
all 988
all 989
all 990
all 991
all 992
all 993
s 51
+ 995 1
= 996 917
imp 997 89
all 998
imp 999 89
+ 922 51
= 519 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 1000 1006
imp 1007 89
= 996 932
imp 1009 89
all 1010
imp 1011 89
+ 937 51
= 364 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1012 1018
imp 1019 89
= 7 127
imp 1021 89
all 1022
imp 1023 89
* 51 17
s 1025
= 216 1026
imp 1027 89
all 1028
imp 1029 89
* 1 1026
+ 1031 0
= 112 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1030 1037
imp 1038 89
= 761 874
imp 1040 89
all 1041
imp 1042 89
= 766 690
* 563 519
s 1045
= 7 1046
imp 1047 89
all 1048
imp 1049 89
* 1 1046
+ 1051 5
= 690 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
* 818 519
s 1060
= 817 1061
imp 1062 89
all 1063
imp 1064 89
* 1 1061
+ 1066 815
= 690 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1065 1072
imp 1073 89
imp 1059 1074
imp 799 1075
imp 784 1076
imp 1044 1077
imp 1043 1078
all 1079
all 1080
all 1081
all 1082
all 1083
s 561
* 1085 17
s 1086
= 7 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 5
= 112 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
* 1085 881
s 1101
= 7 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 5
= 738 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
imp 1115 89
imp 1100 1116
imp 1117 89
imp 1118 89
imp 1084 1119
imp 1120 89
imp 1121 89
imp 1039 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1024 1133
all 1134
imp 873 1075
imp 858 1136
imp 1044 1137
imp 1043 1138
all 1139
all 1140
all 1141
all 1142
all 1143
* 1085 690
s 1145
= 7 1146
imp 1147 89
all 1148
imp 1149 89
* 1 1146
+ 1151 5
= 874 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1150 1157
imp 1158 89
imp 1159 89
imp 1100 1160
imp 1161 89
imp 1162 89
imp 1144 1163
imp 1164 89
imp 1165 89
imp 1039 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1024 1177
all 1178
* 283 512
s 1180
= 169 1181
imp 1182 89
all 1183
imp 1184 89
* 1 1181
+ 1186 17
= 519 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1185 1192
imp 1193 89
imp 1194 625
imp 1179 1195
imp 1135 1196
imp 1020 1197
imp 1008 1198
all 1199
all 1200
all 1201
all 1202
all 1203
all 1204
all 1205
hyp
mp 716 1207 1207
mp 1206 1208 1207
intro 1209
intro 1210
= 113 112
imp 1212 89
all 1213
imp 1214 89
= 128 127
imp 1216 89
all 1217
imp 1218 89
* 561 519
s 1220
= 665 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 112
= 690 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
* 561 364
s 1235
= 7 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 5
= 512 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
= 17 1
imp 1249 1250
imp 1234 1251
imp 1219 1252
= 761 364
imp 1254 89
all 1255
imp 1256 89
* 563 690
s 1258
= 169 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 17
= 874 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
* 563 512
s 1273
= 7 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 5
= 519 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
imp 1287 104
imp 1272 1288
imp 1257 1289
all 1290
* 283 874
s 1292
= 169 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 17
= 881 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
* 283 519
s 1307
= 7 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 5
= 690 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
imp 1321 104
imp 1306 1322
imp 720 1323
all 1324
all 1325
= 113 519
imp 1327 89
all 1328
imp 1329 89
* 283 881
s 1331
= 169 1332
imp 1333 89
all 1334
imp 1335 89
* 1 1332
+ 1337 17
= 738 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1336 1343
imp 1344 89
* 283 690
s 1346
= 7 1347
imp 1348 89
all 1349
imp 1350 89
* 1 1347
+ 1352 5
= 874 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1351 1358
imp 1359 89
imp 1360 104
imp 1345 1361
imp 1330 1362
all 1363
all 1364
imp 379 1365
all 1366
all 1367
= 7 6
imp 1369 89
all 1370
imp 1371 89
= 7 168
imp 1373 89
all 1374
imp 1375 89
imp 1376 1365
= 113 690
imp 1378 89
all 1379
imp 1380 89
= 169 740
imp 1382 89
all 1383
imp 1384 89
+ 746 17
= 745 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1385 1391
imp 1392 89
= 7 1293
imp 1394 89
all 1395
imp 1396 89
+ 1298 5
= 881 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1397 1403
imp 1404 89
imp 1405 104
imp 1393 1406
imp 1381 1407
all 1408
all 1409
imp 379 1410
all 1411
spec 1412 193 1207
spec 1377 1 1413
spec 92 193 1207
mp 1372 1414 1415
gen 1416
intro 1417
all 1377
imp 1367 1419
all 1420
= 7 0
imp 1422 89
all 1423
imp 1424 89
imp 1425 1326
all 1426
ind 1367
spec 181 1 1207
= 169 0
imp 1430 89
all 1431
imp 1432 89
imp 97 186
imp 1433 1434
= 665 17
imp 1436 89
all 1437
imp 1438 89
= 665 5
imp 1440 89
all 1441
imp 1442 89
imp 108 1443
imp 1439 1444
all 1445
spec 125 193 1207
spec 1446 0 1447
spec 1435 1 1448
mp 1425 1449 1207
spec 97 1 1207
mp 97 1450 1451
mp 180 1429 1452
intro 1453
dne 1454
intro 1455
gen 1456
mp 1427 1428 1457
= 17 0
imp 1459 89
= 112 193
imp 1461 89
all 1462
spec 198 17 1207
mp 1460 1464 1207
v n19
* 563 1466
s 1467
= 665 1468
imp 1469 89
all 1470
imp 1471 89
v n20
* 1 1468
+ 1474 112
= 1473 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1472 1480
imp 1481 89
* 561 1466
s 1483
= 169 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 17
= 1473 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 1075
imp 1482 1498
imp 1044 1499
imp 1043 1500
all 1501
all 1502
all 1503
all 1504
all 1505
* 1085 728
s 1507
= 7 1508
imp 1509 89
all 1510
imp 1511 89
* 1 1508
+ 1513 5
= 768 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1512 1519
imp 1520 89
imp 1521 89
imp 1100 1522
imp 1523 89
imp 1524 89
imp 1506 1525
imp 1526 89
imp 1527 89
imp 1039 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
= 7 690
imp 1539 89
all 1540
imp 1541 89
= 7 874
imp 1543 89
all 1544
imp 1545 89
* 563 1473
s 1547
= 665 1548
imp 1549 89
all 1550
imp 1551 89
v n21
* 1 1548
+ 1554 112
= 1553 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1552 1560
imp 1561 89
* 561 1473
s 1563
= 169 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 17
= 1553 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
imp 1577 1075
imp 1562 1578
imp 1044 1579
imp 1043 1580
all 1581
all 1582
all 1583
all 1584
all 1585
* 1085 768
s 1587
= 7 1588
imp 1589 89
all 1590
imp 1591 89
* 1 1588
+ 1593 5
= 775 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1592 1599
imp 1600 89
imp 1601 89
imp 1100 1602
imp 1603 89
imp 1604 89
imp 1586 1605
imp 1606 89
imp 1607 89
imp 1039 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1546 1619
spec 1620 1 1207
= 8 874
imp 1622 89
all 1623
imp 1624 89
subst 1625 112 193 1207 1207
mp 1542 1621 1626
= 112 17
= 127 112
= 364 127
= 761 745
imp 1631 89
all 1632
imp 1633 89
= 766 738
imp 1635 1579
imp 1634 1636
all 1637
all 1638
all 1639
all 1640
all 1641
s 519
s 1643
* 1644 17
s 1645
= 7 1646
imp 1647 89
all 1648
imp 1649 89
* 1 1646
+ 1651 5
= 112 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1650 1657
imp 1658 89
* 1644 768
s 1660
= 7 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 5
= 775 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
imp 1674 89
imp 1659 1675
imp 1676 89
imp 1677 89
imp 1642 1678
imp 1679 89
imp 1680 89
imp 1039 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
= 562 738
imp 1692 89
all 1693
imp 1694 89
= 7 745
imp 1696 89
all 1697
imp 1698 89
* 563 1553
s 1700
= 665 1701
imp 1702 89
all 1703
imp 1704 89
v n22
* 1 1701
+ 1707 112
= 1706 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1705 1713
imp 1714 89
* 561 1553
s 1716
= 169 1717
imp 1718 89
all 1719
imp 1720 89
* 1 1717
+ 1722 17
= 1706 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1721 1728
imp 1729 89
imp 1730 1075
imp 1715 1731
imp 1044 1732
imp 1043 1733
all 1734
all 1735
all 1736
all 1737
all 1738
* 1085 775
s 1740
= 7 1741
imp 1742 89
all 1743
imp 1744 89
v n17
* 1 1741
+ 1747 5
= 1746 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1745 1753
imp 1754 89
imp 1755 89
imp 1100 1756
imp 1757 89
imp 1758 89
imp 1739 1759
imp 1760 89
imp 1761 89
imp 1039 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1699 1773
spec 1774 112 1207
= 8 745
imp 1776 89
all 1777
imp 1778 89
subst 1779 512 283 1207 1207
mp 1695 1775 1780
= 512 364
= 519 512
= 690 519
= 874 1
= 127 1
s 690
+ 1787 1
= 1788 1661
imp 1789 89
all 1790
imp 1791 89
+ 1666 690
= 775 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1792 1798
imp 1799 89
s 1787
* 1801 775
s 1802
= 169 1803
imp 1804 89
all 1805
imp 1806 89
* 1 1803
+ 1808 17
= 1746 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1807 1814
imp 1815 89
= 7 1803
imp 1817 89
all 1818
imp 1819 89
+ 1808 5
= 1746 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1820 1826
imp 1827 89
imp 1828 104
imp 1816 1829
s 874
s 1831
* 1832 1746
s 1833
= 169 1834
imp 1835 89
all 1836
imp 1837 89
v n18
* 1 1834
+ 1840 17
= 1839 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1838 1846
imp 1847 89
= 7 1834
imp 1849 89
all 1850
imp 1851 89
+ 1840 5
= 1839 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1852 1858
imp 1859 89
imp 1860 104
imp 1848 1861
all 1862
* 283 1839
s 1864
= 169 1865
imp 1866 89
all 1867
imp 1868 89
* 1 1865
+ 1870 17
= 1466 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1869 1876
imp 1877 89
= 7 1865
imp 1879 89
all 1880
imp 1881 89
+ 1870 5
= 1466 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
imp 1890 104
imp 1878 1891
all 1892
all 1893
s 512
= 1473 462
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 460 1900
imp 1901 89
= 1473 617
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 616 1907
imp 1908 89
imp 1909 104
imp 1902 1910
all 1911
all 1912
all 1913
spec 630 768 1207
spec 1914 728 1915
spec 1894 1895 1916
spec 1863 1 1917
spec 1830 519 1918
mp 1674 1919 1207
+ 1831 1
* 6 775
s 1922
= 1921 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 874
= 1746 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
subst 1936 874 1895 1207 1207
mp 1800 1920 1937
* 1644 364
s 1939
= 562 1940
imp 1941 89
all 1942
imp 1943 89
* 1 1940
+ 1945 127
= 512 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
* 51 364
s 1954
= 216 1955
imp 1956 89
all 1957
imp 1958 89
* 1 1955
+ 1960 0
= 512 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1959 1966
imp 1967 89
* 563 1706
s 1969
= 665 1970
imp 1971 89
all 1972
imp 1973 89
v n23
* 1 1970
+ 1976 112
= 1975 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1974 1982
imp 1983 89
* 561 1706
s 1985
= 169 1986
imp 1987 89
all 1988
imp 1989 89
* 1 1986
+ 1991 17
= 1975 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1990 1997
imp 1998 89
* 563 881
s 2000
= 7 2001
imp 2002 89
all 2003
imp 2004 89
* 1 2001
+ 2006 5
= 738 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 2005 2012
imp 2013 89
* 818 881
s 2015
= 817 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 815
= 738 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
imp 2014 2029
imp 1999 2030
imp 1984 2031
imp 1635 2032
imp 1634 2033
all 2034
all 2035
all 2036
all 2037
all 2038
= 113 881
imp 2040 89
all 2041
imp 2042 89
* 283 1473
s 2044
= 169 2045
imp 2046 89
all 2047
imp 2048 89
* 1 2045
+ 2050 17
= 1553 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2049 2056
imp 2057 89
imp 2058 1891
imp 2043 2059
all 2060
all 2061
all 2062
= 113 738
imp 2064 89
all 2065
imp 2066 89
* 283 1553
s 2068
= 169 2069
imp 2070 89
all 2071
imp 2072 89
* 1 2069
+ 2074 17
= 1706 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2073 2080
imp 2081 89
* 283 1466
s 2083
= 7 2084
imp 2085 89
all 2086
imp 2087 89
* 1 2084
+ 2089 5
= 1473 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
imp 2097 104
imp 2082 2098
imp 2067 2099
all 2100
all 2101
all 2102
= 761 721
imp 2104 89
all 2105
imp 2106 89
= 766 745
* 563 1975
s 2109
= 665 2110
imp 2111 89
all 2112
imp 2113 89
v n24
* 1 2110
+ 2116 112
= 2115 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2114 2122
imp 2123 89
* 561 1975
s 2125
= 169 2126
imp 2127 89
all 2128
imp 2129 89
* 1 2126
+ 2131 17
= 2115 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2130 2137
imp 2138 89
imp 2139 834
imp 2124 2140
imp 2108 2141
imp 2107 2142
all 2143
all 2144
all 2145
all 2146
all 2147
= 7 1259
imp 2149 89
all 2150
imp 2151 89
+ 1264 5
= 874 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2152 2158
imp 2159 89
* 818 690
s 2161
= 817 2162
imp 2163 89
all 2164
imp 2165 89
* 1 2162
+ 2167 815
= 874 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2166 2173
imp 2174 89
imp 2160 2175
imp 1730 2176
imp 1715 2177
imp 2108 2178
imp 2107 2179
all 2180
all 2181
all 2182
all 2183
all 2184
* 51 112
s 2186
= 216 2187
imp 2188 89
all 2189
imp 2190 89
* 1 2187
+ 2192 0
= 127 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2191 2198
imp 2199 89
+ 563 1
* 1801 512
s 2202
= 2201 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 364
= 519 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
* 1801 112
s 2217
= 7 2218
imp 2219 89
all 2220
imp 2221 89
* 1 2218
+ 2223 5
= 127 2224
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 2222 2229
imp 2230 89
imp 2231 1786
imp 2216 2232
imp 2200 2233
imp 930 2234
imp 2185 2235
imp 2148 2236
imp 2103 2237
= 113 745
imp 2239 89
all 2240
imp 2241 89
* 283 1706
s 2243
= 169 2244
imp 2245 89
all 2246
imp 2247 89
* 1 2244
+ 2249 17
= 1975 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
= 7 2045
imp 2258 89
all 2259
imp 2260 89
+ 2050 5
= 1553 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 104
imp 2257 2270
imp 2242 2271
all 2272
all 2273
all 2274
= 761 728
imp 2276 89
all 2277
imp 2278 89
= 766 721
* 563 2115
s 2281
= 665 2282
imp 2283 89
all 2284
imp 2285 89
v n25
* 1 2282
+ 2288 112
= 2287 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2286 2294
imp 2295 89
* 561 2115
s 2297
= 169 2298
imp 2299 89
all 2300
imp 2301 89
* 1 2298
+ 2303 17
= 2287 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
* 563 745
s 2312
= 7 2313
imp 2314 89
all 2315
imp 2316 89
* 1 2313
+ 2318 5
= 721 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2317 2324
imp 2325 89
* 818 745
s 2327
= 817 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 815
= 721 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2326 2341
imp 2311 2342
imp 2296 2343
imp 2280 2344
imp 2279 2345
all 2346
all 2347
all 2348
all 2349
all 2350
imp 1999 906
imp 1984 2352
imp 2280 2353
imp 2279 2354
all 2355
all 2356
all 2357
all 2358
all 2359
* 51 519
s 2361
= 216 2362
imp 2363 89
all 2364
imp 2365 89
* 1 2362
+ 2367 0
= 690 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
* 1832 519
s 2376
= 169 2377
imp 2378 89
all 2379
imp 2380 89
* 1 2377
+ 2382 17
= 690 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2381 2388
imp 2389 89
* 1832 127
s 2391
= 7 2392
imp 2393 89
all 2394
imp 2395 89
* 1 2392
+ 2397 5
= 364 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2396 2403
imp 2404 89
imp 2405 104
imp 2390 2406
imp 945 2407
imp 2375 2408
imp 2360 2409
imp 2351 2410
imp 2275 2411
all 2412
* 283 1975
s 2414
= 169 2415
imp 2416 89
all 2417
imp 2418 89
* 1 2415
+ 2420 17
= 2115 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2419 2426
imp 2427 89
= 7 2069
imp 2429 89
all 2430
imp 2431 89
+ 2074 5
= 1706 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2432 2438
imp 2439 89
imp 2440 104
imp 2428 2441
imp 720 2442
all 2443
all 2444
all 2445
* 563 2287
s 2447
= 665 2448
imp 2449 89
all 2450
imp 2451 89
v n26
* 1 2448
+ 2454 112
= 2453 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2452 2460
imp 2461 89
* 561 2287
s 2463
= 169 2464
imp 2465 89
all 2466
imp 2467 89
* 1 2464
+ 2469 17
= 2453 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2468 2475
imp 2476 89
= 7 845
imp 2478 89
all 2479
imp 2480 89
+ 850 5
= 728 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2481 2487
imp 2488 89
* 818 721
s 2490
= 817 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 815
= 728 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
imp 2489 2504
imp 2477 2505
imp 2462 2506
imp 767 2507
imp 765 2508
all 2509
all 2510
all 2511
all 2512
all 2513
imp 2139 2030
imp 2124 2515
imp 767 2516
imp 765 2517
all 2518
all 2519
all 2520
all 2521
all 2522
* 51 690
s 2524
= 216 2525
imp 2526 89
all 2527
imp 2528 89
* 1 2525
+ 2530 0
= 874 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2529 2536
imp 2537 89
* 946 690
s 2539
= 169 2540
imp 2541 89
all 2542
imp 2543 89
* 1 2540
+ 2545 17
= 874 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2544 2551
imp 2552 89
* 946 364
s 2554
= 7 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 5
= 512 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
imp 2568 104
imp 2553 2569
imp 1968 2570
imp 2538 2571
imp 2523 2572
imp 2514 2573
imp 2446 2574
all 2575
all 2576
* 283 2115
s 2578
= 169 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 17
= 2287 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
= 7 2244
imp 2593 89
all 2594
imp 2595 89
+ 2249 5
= 1975 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 2604 104
imp 2592 2605
imp 720 2606
all 2607
all 2608
all 2609
* 563 2453
s 2611
= 665 2612
imp 2613 89
all 2614
imp 2615 89
v n27
* 1 2612
+ 2618 112
= 2617 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2616 2624
imp 2625 89
* 561 2453
s 2627
= 169 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 17
= 2617 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
* 563 728
s 2642
= 7 2643
imp 2644 89
all 2645
imp 2646 89
* 1 2643
+ 2648 5
= 768 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2647 2654
imp 2655 89
* 818 728
s 2657
= 817 2658
imp 2659 89
all 2660
imp 2661 89
* 1 2658
+ 2663 815
= 768 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2662 2669
imp 2670 89
imp 2656 2671
imp 2641 2672
imp 2626 2673
imp 767 2674
imp 765 2675
all 2676
all 2677
all 2678
all 2679
all 2680
= 745 883
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 880 2686
imp 2687 89
= 745 898
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 896 2693
imp 2694 89
imp 2688 2695
imp 2311 2696
imp 2296 2697
imp 767 2698
imp 765 2699
all 2700
all 2701
all 2702
all 2703
all 2704
* 51 874
s 2706
= 216 2707
imp 2708 89
all 2709
imp 2710 89
* 1 2707
+ 2712 0
= 881 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2711 2718
imp 2719 89
= 519 938
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 936 2725
imp 2726 89
* 946 874
s 2728
= 169 2729
imp 2730 89
all 2731
imp 2732 89
* 1 2729
+ 2734 17
= 881 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2733 2740
imp 2741 89
= 519 969
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 967 2747
imp 2748 89
imp 2749 104
imp 2742 2750
imp 2727 2751
imp 2720 2752
imp 2705 2753
imp 2681 2754
imp 2610 2755
all 2756
all 2757
all 2758
* 283 2287
s 2760
= 169 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 17
= 2453 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
= 7 2415
imp 2775 89
all 2776
imp 2777 89
+ 2420 5
= 2115 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2778 2784
imp 2785 89
imp 2786 104
imp 2774 2787
imp 720 2788
all 2789
all 2790
all 2791
* 563 2617
s 2793
= 665 2794
imp 2795 89
all 2796
imp 2797 89
v n28
* 1 2794
+ 2800 112
= 2799 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2798 2806
imp 2807 89
* 561 2617
s 2809
= 169 2810
imp 2811 89
all 2812
imp 2813 89
* 1 2810
+ 2815 17
= 2799 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2814 2821
imp 2822 89
= 7 770
imp 2824 89
all 2825
imp 2826 89
+ 776 5
= 775 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2827 2833
imp 2834 89
* 818 768
s 2836
= 817 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 815
= 775 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
imp 2835 2850
imp 2823 2851
imp 2808 2852
imp 767 2853
imp 765 2854
all 2855
all 2856
all 2857
all 2858
all 2859
imp 2477 906
imp 2462 2861
imp 767 2862
imp 765 2863
all 2864
all 2865
all 2866
all 2867
all 2868
* 51 881
s 2870
= 216 2871
imp 2872 89
all 2873
imp 2874 89
* 1 2871
+ 2876 0
= 738 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
* 946 881
s 2885
= 169 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 17
= 738 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
imp 2899 977
imp 945 2900
imp 2884 2901
imp 2869 2902
imp 2860 2903
imp 2792 2904
all 2905
all 2906
all 2907
all 2908
* 283 2453
s 2910
= 169 2911
imp 2912 89
all 2913
imp 2914 89
* 1 2911
+ 2916 17
= 2617 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2915 2922
imp 2923 89
= 7 2579
imp 2925 89
all 2926
imp 2927 89
+ 2584 5
= 2287 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2928 2934
imp 2935 89
imp 2936 104
imp 2924 2937
imp 720 2938
all 2939
all 2940
all 2941
* 563 2799
s 2943
= 665 2944
imp 2945 89
all 2946
imp 2947 89
v n29
* 1 2944
+ 2950 112
= 2949 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2948 2956
imp 2957 89
* 561 2799
s 2959
= 169 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 17
= 2949 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
= 1746 807
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 805 2978
imp 2979 89
= 1746 826
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 824 2985
imp 2986 89
imp 2980 2987
imp 2973 2988
imp 2958 2989
imp 767 2990
imp 765 2991
all 2992
all 2993
all 2994
all 2995
all 2996
imp 2641 906
imp 2626 2998
imp 767 2999
imp 765 3000
all 3001
all 3002
all 3003
all 3004
all 3005
= 745 923
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 921 3011
imp 3012 89
= 745 954
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 952 3018
imp 3019 89
imp 3020 977
imp 945 3021
imp 3013 3022
imp 3006 3023
imp 2997 3024
imp 2942 3025
all 3026
all 3027
all 3028
all 3029
all 3030
* 283 2617
s 3032
= 169 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 17
= 2799 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
= 7 2761
imp 3047 89
all 3048
imp 3049 89
+ 2766 5
= 2453 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3050 3056
imp 3057 89
imp 3058 104
imp 3046 3059
imp 720 3060
all 3061
all 3062
all 3063
* 563 2949
s 3065
= 665 3066
imp 3067 89
all 3068
imp 3069 89
v n30
* 1 3066
+ 3072 112
= 3071 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3070 3078
imp 3079 89
* 561 2949
s 3081
= 169 3082
imp 3083 89
all 3084
imp 3085 89
* 1 3082
+ 3087 17
= 3071 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3086 3093
imp 3094 89
imp 3095 834
imp 3080 3096
imp 767 3097
imp 765 3098
all 3099
all 3100
all 3101
all 3102
all 3103
imp 2823 906
imp 2808 3105
imp 767 3106
imp 765 3107
all 3108
all 3109
all 3110
all 3111
all 3112
imp 3113 980
imp 3104 3114
imp 3064 3115
all 3116
all 3117
all 3118
all 3119
all 3120
all 3121
* 283 2799
s 3123
= 169 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 17
= 2949 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
= 2617 747
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 744 3142
imp 3143 89
imp 3144 104
imp 3137 3145
imp 720 3146
all 3147
all 3148
all 3149
* 563 3071
s 3151
= 665 3152
imp 3153 89
all 3154
imp 3155 89
v n31
* 1 3152
+ 3158 112
= 3157 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3156 3164
imp 3165 89
* 561 3071
s 3167
= 169 3168
imp 3169 89
all 3170
imp 3171 89
* 1 3168
+ 3173 17
= 3157 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3172 3179
imp 3180 89
imp 3181 834
imp 3166 3182
imp 767 3183
imp 765 3184
all 3185
all 3186
all 3187
all 3188
all 3189
= 2949 851
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 849 3195
imp 3196 89
= 2949 866
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 864 3202
imp 3203 89
imp 3204 906
imp 3197 3205
imp 767 3206
imp 765 3207
all 3208
all 3209
all 3210
all 3211
all 3212
imp 3213 980
imp 3190 3214
imp 3150 3215
all 3216
all 3217
all 3218
all 3219
all 3220
all 3221
all 3222
* 283 2949
s 3224
= 169 3225
imp 3226 89
all 3227
imp 3228 89
* 1 3225
+ 3230 17
= 3071 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
imp 3238 755
imp 720 3239
all 3240
all 3241
all 3242
* 563 3157
s 3244
= 665 3245
imp 3246 89
all 3247
imp 3248 89
v n32
* 1 3245
+ 3251 112
= 3250 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3249 3257
imp 3258 89
* 561 3157
s 3260
= 169 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 17
= 3250 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 834
imp 3259 3275
imp 767 3276
imp 765 3277
all 3278
all 3279
all 3280
all 3281
all 3282
imp 3283 981
imp 3243 3284
all 3285
all 3286
all 3287
all 3288
all 3289
all 3290
all 3291
all 3292
= 3157 730
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 727 3298
imp 3299 89
imp 3300 755
imp 720 3301
all 3302
all 3303
all 3304
v n33
= 3306 777
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 774 3311
imp 3312 89
= 3306 792
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 790 3318
imp 3319 89
imp 3320 834
imp 3313 3321
imp 767 3322
imp 765 3323
all 3324
all 3325
all 3326
all 3327
all 3328
imp 3329 981
imp 3305 3330
all 3331
all 3332
all 3333
all 3334
all 3335
all 3336
all 3337
all 3338
all 3339
spec 993 1746 1207
spec 3340 775 3341
spec 3293 768 3342
spec 3223 728 3343
spec 3122 364 3344
spec 3031 127 3345
spec 2909 17 3346
spec 2759 5 3347
spec 2577 512 3348
spec 2413 112 3349
spec 2238 1 3350
= 113 1746
imp 3352 89
all 3353
imp 3354 89
= 128 1839
imp 3356 89
all 3357
imp 3358 89
= 665 1717
imp 3360 89
all 3361
imp 3362 89
+ 1722 112
= 1706 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3363 3369
imp 3370 89
= 7 1484
imp 3372 89
all 3373
imp 3374 89
+ 1489 5
= 1473 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3375 3381
imp 3382 89
imp 3383 1250
imp 3371 3384
imp 3359 3385
= 761 1466
imp 3387 89
all 3388
imp 3389 89
= 169 1970
imp 3391 89
all 3392
imp 3393 89
+ 1976 17
= 1975 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3394 3400
imp 3401 89
= 7 1548
imp 3403 89
all 3404
imp 3405 89
+ 1554 5
= 1553 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
imp 3414 104
imp 3402 3415
imp 3390 3416
all 3417
= 665 721
imp 3419 89
all 3420
imp 3421 89
= 7 728
imp 3423 89
all 3424
imp 3425 89
= 113 1473
imp 3427 89
all 3428
imp 3429 89
imp 3430 2442
all 3431
all 3432
imp 3426 3433
spec 3434 17 1207
= 562 5
imp 3436 89
all 3437
imp 3438 89
= 1 721
refl 745
law 3441
subst 3440 745 1831 1207 3442
= 562 6
imp 3444 89
all 3445
imp 3446 89
imp 635 3447
spec 175 17 1207
spec 3448 874 3449
mp 2043 3450 1207
subst 3439 1831 745 3443 3451
mp 3422 3435 3452
spec 3418 5 3453
spec 3386 1 3454
= 665 1746
imp 3456 89
all 3457
imp 3458 89
= 113 283
imp 3460 89
all 3461
imp 3462 89
= 128 561
imp 3464 89
all 3465
imp 3466 89
imp 3439 635
imp 3467 3468
= 761 17
imp 3470 89
all 3471
imp 3472 89
= 761 5
imp 3474 89
all 3475
imp 3476 89
imp 108 3477
imp 3473 3478
all 3479
spec 125 17 1207
spec 3480 168 3481
spec 3469 775 3482
spec 102 17 1207
mp 3463 3483 3484
+ 721 1
= 3486 1746
imp 3487 89
all 3488
imp 3489 89
= 562 728
imp 3491 89
all 3492
imp 3493 89
+ 728 1
= 3495 5
imp 3496 89
all 3497
imp 3498 89
imp 3499 3439
imp 3494 3500
= 2201 17
imp 3502 89
all 3503
imp 3504 89
= 2201 5
imp 3506 89
all 3507
imp 3508 89
imp 108 3509
imp 3505 3510
all 3511
spec 125 168 1207
spec 3512 745 3513
spec 3501 775 3514
mp 3422 3515 3452
mp 3490 3516 1207
mp 3459 3485 3517
mp 3355 3455 3518
mp 2058 3519 1207
mp 1890 3520 1207
intro 3521
intro 3522
intro 3523
gen 3524
gen 3525
gen 3526
mp 2063 3351 3527
mp 2039 3528 1207
mp 1642 3529 1207
mp 1968 3530 1207
mp 1039 3531 1207
mp 1953 3532 1207
mp 1659 3533 1207
subst 1786 1 519 1938 3534
* 1644 1746
s 3536
= 562 3537
imp 3538 89
all 3539
imp 3540 89
* 1 3537
+ 3542 127
= 1839 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3541 3548
imp 3549 89
= 1921 3537
imp 3551 89
all 3552
imp 3553 89
+ 3542 874
= 1839 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
s 881
+ 3563 1
* 1801 1839
s 3565
= 3564 3566
imp 3567 89
all 3568
imp 3569 89
* 1 3566
+ 3571 881
= 1466 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3570 3577
imp 3578 89
= 7 3566
imp 3580 89
all 3581
imp 3582 89
+ 3571 5
= 1466 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3583 3589
imp 3590 89
imp 3591 1785
imp 3579 3592
* 1832 1466
s 3594
= 169 3595
imp 3596 89
all 3597
imp 3598 89
* 1 3595
+ 3600 17
= 1473 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3599 3606
imp 3607 89
= 7 3595
imp 3609 89
all 3610
imp 3611 89
+ 3600 5
= 1473 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3612 3618
imp 3619 89
imp 3620 104
imp 3608 3621
all 3622
imp 2058 2270
all 3624
all 3625
= 1706 462
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 460 3631
imp 3632 89
= 1706 617
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 616 3638
imp 3639 89
imp 3640 104
imp 3633 3641
all 3642
all 3643
all 3644
spec 630 1746 1207
spec 3645 775 3646
spec 3626 1895 3647
spec 3623 690 3648
spec 3593 112 3649
* 6 1839
s 3651
= 3564 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 881
= 1466 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
subst 3665 874 1895 1207 1207
mp 3562 3650 3666
mp 3550 3667 1207
subst 1785 112 519 3535 3668
intro 3669
mp 1674 1207 1207
intro 3671
intro 3672
mp 1676 1207 3673
intro 3674
dne 3675
mp 1674 3670 3676
intro 3677
mp 1659 1207 1207
intro 3679
intro 3680
mp 1676 1207 3681
intro 3682
dne 3683
mp 1659 3678 3684
intro 3685
mp 1677 1207 1207
intro 3687
intro 3688
mp 1679 1207 3689
intro 3690
dne 3691
mp 1677 3686 3692
intro 3693
mp 1642 1207 1207
intro 3695
intro 3696
mp 1679 1207 3697
intro 3698
dne 3699
mp 1642 3694 3700
intro 3701
mp 1680 1207 1207
intro 3703
intro 3704
mp 1682 1207 3705
intro 3706
dne 3707
mp 1680 3702 3708
intro 3709
mp 1039 1207 1207
intro 3711
intro 3712
mp 1682 1207 3713
intro 3714
dne 3715
mp 1039 3710 3716
intro 3717
mp 1683 3718 1207
mp 1784 1207 3719
intro 3720
gen 3721
mp 1685 1207 3722
intro 3723
dne 3724
mp 1783 1207 3725
intro 3726
gen 3727
mp 1688 1207 3728
intro 3729
dne 3730
mp 1782 1207 3731
intro 3732
gen 3733
mp 1691 1781 3734
intro 3735
dne 3736
intro 3737
mp 1521 1207 1207
intro 3739
intro 3740
mp 1523 1207 3741
intro 3742
dne 3743
mp 1521 3738 3744
intro 3745
mp 1100 1207 1207
intro 3747
intro 3748
mp 1523 1207 3749
intro 3750
dne 3751
mp 1100 3746 3752
intro 3753
mp 1524 1207 1207
intro 3755
intro 3756
mp 1526 1207 3757
intro 3758
dne 3759
mp 1524 3754 3760
intro 3761
mp 1506 1207 1207
intro 3763
intro 3764
mp 1526 1207 3765
intro 3766
dne 3767
mp 1506 3762 3768
intro 3769
mp 1527 1207 1207
intro 3771
intro 3772
mp 1529 1207 3773
intro 3774
dne 3775
mp 1527 3770 3776
intro 3777
mp 1529 1207 3713
intro 3779
dne 3780
mp 1039 3778 3781
intro 3782
mp 1530 3783 1207
mp 1630 1207 3784
intro 3785
gen 3786
mp 1532 1207 3787
intro 3788
dne 3789
mp 1629 1207 3790
intro 3791
gen 3792
mp 1535 1207 3793
intro 3794
dne 3795
mp 1628 1207 3796
intro 3797
gen 3798
mp 1538 1627 3799
intro 3800
dne 3801
mp 37 1207 3802
intro 3803
gen 3804
mp 1463 1465 3805
intro 3806
dne 3807
mp 104 1207 3808
intro 3809
= 7 2525
imp 3811 89
all 3812
imp 3813 89
+ 2530 5
= 874 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3814 3820
imp 3821 89
= 996 2525
imp 3823 89
all 3824
imp 3825 89
+ 2530 51
= 874 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3826 3832
imp 3833 89
= 996 2707
imp 3835 89
all 3836
imp 3837 89
+ 2712 51
= 881 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
= 7 2707
imp 3847 89
all 3848
imp 3849 89
+ 2712 5
= 881 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3850 3856
imp 3857 89
= 51 1
imp 3858 3859
imp 3846 3860
= 169 2871
imp 3862 89
all 3863
imp 3864 89
+ 2876 17
= 738 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3865 3871
imp 3872 89
= 7 2871
imp 3874 89
all 3875
imp 3876 89
+ 2876 5
= 738 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3877 3883
imp 3884 89
imp 3885 104
imp 3873 3886
all 3887
imp 1393 755
all 3889
all 3890
= 721 462
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 460 3896
imp 3897 89
= 721 617
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 616 3903
imp 3904 89
imp 3905 104
imp 3898 3906
all 3907
all 3908
all 3909
spec 630 690 1207
spec 3910 519 3911
spec 3891 0 3912
spec 3888 51 3913
spec 3861 1 3914
mp 3834 3915 1207
* 6 874
s 3917
= 169 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 17
= 881 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
subst 3931 17 0 1207 1207
mp 3822 3916 3932
= 996 2871
imp 3934 89
all 3935
imp 3936 89
+ 2876 51
= 738 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3937 3943
imp 3944 89
* 51 738
s 3946
= 665 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 112
= 745 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
= 7 3947
imp 3961 89
all 3962
imp 3963 89
+ 3952 5
= 745 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 3964 3970
imp 3971 89
imp 3972 1250
imp 3960 3973
* 51 745
s 3975
= 169 3976
imp 3977 89
all 3978
imp 3979 89
* 1 3976
+ 3981 17
= 721 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3980 3987
imp 3988 89
= 7 3976
imp 3990 89
all 3991
imp 3992 89
+ 3981 5
= 721 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3993 3999
imp 4000 89
imp 4001 104
imp 3989 4002
all 4003
= 7 723
imp 4005 89
all 4006
imp 4007 89
+ 729 5
= 728 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4008 4014
imp 4015 89
imp 4016 104
imp 737 4017
all 4018
all 4019
= 768 462
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 460 4025
imp 4026 89
= 768 617
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 616 4032
imp 4033 89
imp 4034 104
imp 4027 4035
all 4036
all 4037
all 4038
spec 630 881 1207
spec 4039 874 4040
spec 4020 0 4041
spec 4004 5 4042
spec 3974 51 4043
* 6 738
s 4045
= 665 4046
imp 4047 89
all 4048
imp 4049 89
* 1 4046
+ 4051 112
= 745 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4050 4057
imp 4058 89
subst 4059 17 0 1207 1207
mp 3873 4044 4060
mp 3945 4061 1207
subst 1250 51 1 3933 4062
mp 104 1207 4063
intro 4064
mp 1460 3810 4065
intro 4066
dne 4067
intro 4068
intro 4069
intro 4070
gen 4071
gen 4072
intro 4073
= 113 874
imp 4075 89
all 4076
imp 4077 89
* 283 745
s 4079
= 169 4080
imp 4081 89
all 4082
imp 4083 89
* 1 4080
+ 4085 17
= 721 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4084 4091
imp 4092 89
= 7 1332
imp 4094 89
all 4095
imp 4096 89
+ 1337 5
= 738 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4097 4103
imp 4104 89
imp 4105 104
imp 4093 4106
imp 4078 4107
all 4108
all 4109
imp 1024 4110
spec 4111 1 1207
= 169 112
imp 4113 89
all 4114
imp 4115 89
imp 121 186
imp 4116 4117
spec 1446 5 1447
spec 4118 17 4119
mp 379 4120 1207
= 665 6
imp 4122 89
all 4123
imp 4124 89
imp 4125 121
spec 252 5 1207
spec 4126 17 4127
mp 586 4128 1207
mp 375 4121 4129
mp 423 4112 4130
intro 4131
gen 4132
mp 1412 4074 4133
intro 4134
gen 4135
intro 4136
gen 4137
mp 1421 1458 4138
mp 1368 1418 4139
spec 1326 17 4140
spec 1291 5 4141
spec 1253 1 4142
spec 92 17 1207
mp 1215 4143 4144
mp 1194 4145 1207
mp 624 4146 1207
intro 4147
intro 4148
intro 4149
intro 4150
intro 4151
intro 4152
gen 4153
gen 4154
gen 4155
gen 4156
gen 4157
gen 4158
gen 4159
mp 1206 1211 4160
intro 4161
* 1085 519
s 4163
= 665 4164
imp 4165 89
all 4166
imp 4167 89
* 1 4164
+ 4169 112
= 690 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
* 1085 364
s 4178
= 7 4179
imp 4180 89
all 4181
imp 4182 89
* 1 4179
+ 4184 5
= 512 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4183 4190
imp 4191 89
imp 4192 1250
imp 4177 4193
= 169 2162
imp 4195 89
all 4196
imp 4197 89
+ 2167 17
= 874 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4198 4204
imp 4205 89
* 818 512
s 4207
= 7 4208
imp 4209 89
all 4210
imp 4211 89
* 1 4208
+ 4213 5
= 519 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4212 4219
imp 4220 89
imp 4221 104
imp 4206 4222
all 4223
= 665 283
imp 4225 89
all 4226
imp 4227 89
= 8 561
imp 4229 89
all 4230
imp 4231 89
all 1323
all 4233
imp 4232 4234
= 7 561
imp 4236 89
all 4237
imp 4238 89
* 946 519
s 4240
= 7 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 5
= 690 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
imp 4254 104
imp 2742 4255
all 4256
all 4257
imp 4239 4258
imp 4235 4259
all 4260
= 2 283
imp 4262 89
all 4263
imp 4264 89
= 169 2525
imp 4266 89
all 4267
imp 4268 89
+ 2530 17
= 874 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4269 4275
imp 4276 89
= 7 917
imp 4278 89
all 4279
imp 4280 89
+ 922 5
= 519 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4281 4287
imp 4288 89
imp 4289 104
imp 4277 4290
all 4291
all 4292
imp 4265 4293
ind 4235
= 7 2362
imp 4296 89
all 4297
imp 4298 89
+ 2367 5
= 690 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 4299 4305
imp 4306 89
= 0 1
imp 4307 4308
imp 2375 4309
imp 3822 104
imp 4277 4311
all 4312
imp 1306 1406
all 4314
all 4315
= 738 462
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 460 4321
imp 4322 89
= 738 617
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 616 4328
imp 4329 89
imp 4330 104
imp 4323 4331
all 4332
all 4333
all 4334
spec 630 512 1207
spec 4335 364 4336
spec 4316 0 4337
spec 4313 0 4338
spec 4310 1 4339
mp 930 4340 1207
mp 4289 4341 1207
= 665 2707
imp 4343 89
all 4344
imp 4345 89
+ 2712 112
= 881 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4346 4352
imp 4353 89
imp 3858 1250
imp 4354 4355
spec 3888 5 3913
spec 4356 0 4357
mp 4277 4358 1207
mp 2538 4359 1207
subst 1250 0 1 4342 4360
intro 4361
intro 4362
gen 4363
gen 4364
intro 4365
mp 4294 4295 4366
= 665 1895
imp 4368 89
all 4369
imp 4370 89
imp 3447 635
spec 252 17 1207
spec 4372 364 4373
mp 4371 4374 1207
imp 2835 89
all 4376
* 168 775
s 4378
= 7 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 5
= 1746 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
= 1839 318
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 307 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
all 4405
spec 335 728 1207
spec 4406 721 4407
spec 4395 112 4408
* 1895 728
s 4410
= 7 4411
imp 4412 89
all 4413
imp 4414 89
* 1 4411
+ 4416 5
= 768 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4415 4422
imp 4423 89
imp 4424 89
all 4425
* 168 768
s 4427
= 7 4428
imp 4429 89
all 4430
imp 4431 89
* 1 4428
+ 4433 5
= 775 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4432 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
= 1746 318
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 307 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
all 4454
spec 335 721 1207
spec 4455 745 4456
spec 4444 127 4457
* 561 1746
s 4459
= 7 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 5
= 1839 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
imp 4473 89
all 4474
* 168 1839
s 4476
= 7 4477
imp 4478 89
all 4479
imp 4480 89
* 1 4477
+ 4482 5
= 1466 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4481 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
= 1473 318
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 307 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
all 4503
spec 335 775 1207
spec 4504 768 4505
spec 4493 17 4506
* 563 775
s 4508
= 7 4509
imp 4510 89
all 4511
imp 4512 89
* 1 4509
+ 4514 5
= 1746 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4513 4520
imp 4521 89
imp 4522 89
all 4523
* 168 1746
s 4525
= 7 4526
imp 4527 89
all 4528
imp 4529 89
* 1 4526
+ 4531 5
= 1839 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4530 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
= 1466 318
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 307 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
all 4552
spec 335 768 1207
spec 4553 728 4554
spec 4542 112 4555
* 1831 768
s 4557
= 7 4558
imp 4559 89
all 4560
imp 4561 89
* 1 4558
+ 4563 5
= 775 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4562 4569
imp 4570 89
imp 4571 89
all 4572
spec 4395 519 4408
* 3563 728
s 4575
= 7 4576
imp 4577 89
all 4578
imp 4579 89
* 1 4576
+ 4581 5
= 768 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 4580 4587
imp 4588 89
imp 4589 89
all 4590
spec 4444 690 4457
* 364 112
+ 5 4593
* 512 127
+ 17 4595
= 4596 1
+ 1 4593
+ 5 4595
= 4599 1
* 127 112
+ 1 4601
* 364 127
+ 5 4603
= 4604 1
+ 1 146
s 3563
* 4607 728
s 4608
= 1788 4609
imp 4610 89
all 4611
imp 4612 89
* 1 4609
+ 4614 690
= 768 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 4613 4620
imp 4621 89
s 4594
+ 4623 1
= 4624 4609
imp 4625 89
all 4626
imp 4627 89
+ 4614 4594
= 768 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4628 4634
imp 4635 89
s 4596
+ 4637 1
s 738
s 4639
* 4640 768
s 4641
= 4638 4642
imp 4643 89
all 4644
imp 4645 89
* 1 4642
+ 4647 4596
= 775 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4646 4653
imp 4654 89
= 7 4642
imp 4656 89
all 4657
imp 4658 89
+ 4647 5
= 775 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4659 4665
imp 4666 89
= 4594 1
imp 4667 4668
imp 4655 4669
s 745
s 4671
* 4672 775
s 4673
= 169 4674
imp 4675 89
all 4676
imp 4677 89
* 1 4674
+ 4679 17
= 1746 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 4678 4685
imp 4686 89
= 7 4674
imp 4688 89
all 4689
imp 4690 89
+ 4679 5
= 1746 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4691 4697
imp 4698 89
imp 4699 104
imp 4687 4700
all 4701
* 283 1746
s 4703
= 169 4704
imp 4705 89
all 4706
imp 4707 89
* 1 4704
+ 4709 17
= 1839 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 4708 4715
imp 4716 89
= 7 4704
imp 4718 89
all 4719
imp 4720 89
+ 4709 5
= 1839 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 4721 4727
imp 4728 89
imp 4729 104
imp 4717 4730
all 4731
all 4732
= 1466 462
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 460 4738
imp 4739 89
= 1466 617
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 616 4745
imp 4746 89
imp 4747 104
imp 4740 4748
all 4749
all 4750
all 4751
spec 630 728 1207
spec 4752 721 4753
spec 4733 1831 4754
spec 4702 4606 4755
spec 4670 519 4756
* 1643 1839
s 4758
= 665 4759
imp 4760 89
all 4761
imp 4762 89
* 1 4759
+ 4764 112
= 1466 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4763 4770
imp 4771 89
* 3563 1839
s 4773
= 2201 4774
imp 4775 89
all 4776
imp 4777 89
* 1 4774
+ 4779 364
= 1466 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4778 4785
imp 4786 89
+ 874 512
= 4788 745
+ 881 1
= 4790 721
imp 4791 89
all 4792
imp 4793 89
+ 738 1
= 4795 728
imp 4796 89
all 4797
imp 4798 89
+ 881 519
= 4800 721
+ 1895 1
* 4639 1466
s 4803
= 4802 4804
imp 4805 89
all 4806
imp 4807 89
* 1 4804
+ 4809 512
= 1473 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4808 4815
imp 4816 89
* 1787 1466
s 4818
= 562 4819
imp 4820 89
all 4821
imp 4822 89
* 1 4819
+ 4824 127
= 1473 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
imp 4823 4830
imp 4831 89
* 4639 768
s 4833
= 7 4834
imp 4835 89
all 4836
imp 4837 89
* 1 4834
+ 4839 5
= 775 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4838 4845
imp 4846 89
s 4599
+ 4848 1
= 4849 4642
imp 4850 89
all 4851
imp 4852 89
+ 4647 4599
= 775 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4853 4859
imp 4860 89
imp 4847 4861
imp 4832 4862
imp 4817 4863
imp 4801 4864
imp 4799 4865
+ 745 1
= 4867 768
imp 4868 89
all 4869
imp 4870 89
+ 738 690
= 4872 728
+ 1643 1
* 4671 1473
s 4875
= 4874 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 519
= 1553 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
* 1831 1473
s 4890
= 169 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 17
= 1553 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
* 4671 775
s 4905
= 7 4906
imp 4907 89
all 4908
imp 4909 89
* 1 4906
+ 4911 5
= 1746 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
* 519 17
+ 5 4920
s 4921
+ 4922 1
= 4923 4674
imp 4924 89
all 4925
imp 4926 89
+ 4679 4921
= 1746 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4927 4933
imp 4934 89
imp 4919 4935
imp 4904 4936
imp 4889 4937
imp 4873 4938
imp 4871 4939
all 4940
= 3486 775
imp 4942 89
all 4943
imp 4944 89
+ 745 874
= 4946 768
s 721
* 4948 1553
s 4949
= 665 4950
imp 4951 89
all 4952
imp 4953 89
* 1 4950
+ 4955 112
= 1706 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4954 4961
imp 4962 89
* 3563 1553
s 4964
= 169 4965
imp 4966 89
all 4967
imp 4968 89
* 1 4965
+ 4970 17
= 1706 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4969 4976
imp 4977 89
* 4948 1746
s 4979
= 7 4980
imp 4981 89
all 4982
imp 4983 89
* 1 4980
+ 4985 5
= 1839 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 4984 4991
imp 4992 89
s 4948
* 4994 1746
s 4995
= 817 4996
imp 4997 89
all 4998
imp 4999 89
* 1 4996
+ 5001 815
= 1839 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5000 5007
imp 5008 89
imp 4993 5009
imp 4978 5010
imp 4963 5011
imp 4947 5012
imp 4945 5013
all 5014
all 5015
= 3495 1746
imp 5017 89
all 5018
imp 5019 89
+ 721 112
= 5021 775
s 728
* 5023 1706
s 5024
= 665 5025
imp 5026 89
all 5027
imp 5028 89
* 1 5025
+ 5030 112
= 1975 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5029 5036
imp 5037 89
* 5023 1839
s 5039
= 7 5040
imp 5041 89
all 5042
imp 5043 89
* 1 5040
+ 5045 5
= 1466 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5044 5051
imp 5052 89
s 5023
* 5054 1839
s 5055
= 817 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 815
= 1466 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
imp 5053 5069
imp 1999 5070
imp 5038 5071
imp 5022 5072
imp 5020 5073
all 5074
all 5075
all 5076
= 761 1839
imp 5078 89
all 5079
imp 5080 89
= 766 1746
= 7 1468
imp 5083 89
all 5084
imp 5085 89
+ 1474 5
= 1473 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5086 5092
imp 5093 89
* 818 1466
s 5095
= 817 5096
imp 5097 89
all 5098
imp 5099 89
* 1 5096
+ 5101 815
= 1473 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 5100 5107
imp 5108 89
imp 5094 5109
imp 2139 5110
imp 2124 5111
imp 5082 5112
imp 5081 5113
all 5114
all 5115
all 5116
all 5117
spec 5118 874 1207
spec 5077 512 5119
spec 5016 127 5120
spec 4941 17 5121
spec 4866 1 5122
= 3564 4948
imp 5124 89
all 5125
imp 5126 89
+ 4639 1
= 5128 6
imp 5129 89
all 5130
imp 5131 89
= 4795 5
imp 5133 89
all 5134
imp 5135 89
imp 5132 5136
spec 252 874 1207
spec 5137 745 5138
mp 5127 5139 1207
mp 4794 5123 5140
mp 4789 5141 1207
mp 4787 5142 1207
mp 4772 5143 1207
mp 4589 5144 1207
mp 4636 4757 5145
mp 4622 5146 1207
* 364 1
+ 5 5148
= 5149 4594
= 1 127
* 1643 1473
s 5152
= 562 5153
imp 5154 89
all 5155
imp 5156 89
* 1 5153
+ 5158 127
= 1553 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5157 5164
imp 5165 89
+ 519 1
= 5167 721
imp 5168 89
all 5169
imp 5170 89
+ 690 1
= 5172 728
imp 5173 89
all 5174
imp 5175 89
* 1787 1553
s 5177
= 2201 5178
imp 5179 89
all 5180
imp 5181 89
* 1 5178
+ 5183 364
= 1706 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5182 5189
imp 5190 89
= 7 4819
imp 5192 89
all 5193
imp 5194 89
+ 4824 5
= 1473 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5195 5201
imp 5202 89
imp 5203 1786
imp 5191 5204
imp 5176 5205
+ 874 1
= 5207 768
imp 5208 89
all 5209
imp 5210 89
* 1831 1706
s 5212
= 169 5213
imp 5214 89
all 5215
imp 5216 89
* 1 5213
+ 5218 17
= 1975 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5217 5224
imp 5225 89
= 7 4891
imp 5227 89
all 5228
imp 5229 89
+ 4896 5
= 1553 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 5230 5236
imp 5237 89
imp 5238 104
imp 5226 5239
imp 5211 5240
all 5241
= 113 775
imp 5243 89
all 5244
imp 5245 89
imp 5246 2442
all 5247
all 5248
spec 5249 512 1207
spec 5242 112 5250
spec 5206 17 5251
+ 512 874
= 5253 745
spec 5169 874 1207
+ 519 881
= 5256 1
= 1 4800
+ 1 881
= 4790 5259
spec 15 874 1207
spec 5260 512 5261
refl 4788
law 5263
subst 5258 4788 5253 5262 5264
subst 5257 4788 745 1207 5265
mp 5254 5255 5266
intro 5267
mp 5171 5252 5268
mp 5166 5269 1207
mp 4772 5270 1207
refl 112
law 5272
subst 5151 112 17 5271 5273
refl 4606
law 5275
subst 5150 17 112 5274 5276
subst 4605 4606 519 5147 5277
* 1 127
+ 5 5279
= 5280 4604
= 1 512
* 3563 1473
s 5283
= 4802 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 512
= 1553 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
* 4639 1553
s 5298
= 4874 5299
imp 5300 89
all 5301
imp 5302 89
* 1 5299
+ 5304 519
= 1706 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5303 5310
imp 5311 89
= 7 4804
imp 5313 89
all 5314
imp 5315 89
+ 4809 5
= 1473 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5316 5322
imp 5323 89
= 512 1
imp 5324 5325
imp 5312 5326
imp 4799 5327
* 4671 1706
s 5329
= 169 5330
imp 5331 89
all 5332
imp 5333 89
* 1 5330
+ 5335 17
= 1975 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5334 5341
imp 5342 89
= 7 4876
imp 5344 89
all 5345
imp 5346 89
+ 4881 5
= 1553 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5347 5353
imp 5354 89
imp 5355 104
imp 5343 5356
imp 4871 5357
all 5358
spec 5249 874 1207
spec 5359 364 5360
spec 5328 127 5361
mp 4794 5362 5140
mp 5297 5363 1207
mp 4787 5364 1207
refl 364
law 5366
subst 5282 364 127 5365 5367
refl 4602
law 5369
subst 5281 127 364 5368 5370
subst 4600 4602 519 5278 5371
+ 1 4595
= 5373 4599
= 1 17
* 3563 775
s 5376
= 169 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 17
= 1746 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
* 4639 1746
s 5391
= 665 5392
imp 5393 89
all 5394
imp 5395 89
* 1 5392
+ 5397 112
= 1839 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5396 5403
imp 5404 89
imp 4847 1250
imp 5405 5406
* 4671 1839
s 5408
= 169 5409
imp 5410 89
all 5411
imp 5412 89
* 1 5409
+ 5414 17
= 1466 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5413 5420
imp 5421 89
imp 4919 104
imp 5422 5423
all 5424
= 4790 4948
imp 5426 89
all 5427
imp 5428 89
= 4790 3563
imp 5430 89
all 5431
imp 5432 89
= 4795 4639
imp 5434 89
all 5435
imp 5436 89
= 5128 5
imp 5438 89
all 5439
imp 5440 89
imp 5441 5136
imp 5437 5442
= 4867 17
imp 5444 89
all 5445
imp 5446 89
= 4867 5
imp 5448 89
all 5449
imp 5450 89
imp 108 5451
imp 5447 5452
all 5453
spec 125 874 1207
spec 5454 1831 5455
spec 5443 4671 5456
spec 102 874 1207
mp 5433 5457 5458
mp 5127 5459 1207
mp 5429 1207 5460
spec 5425 5 5461
spec 5407 1 5462
mp 5390 5463 1207
mp 4589 5464 1207
refl 5
law 5466
subst 5375 5 1 5465 5467
refl 4598
law 5469
subst 5374 1 5 5468 5470
subst 4597 4598 519 5372 5471
* 4607 775
s 5473
= 4638 5474
imp 5475 89
all 5476
imp 5477 89
* 1 5474
+ 5479 4596
= 1746 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5478 5485
imp 5486 89
= 1921 5474
imp 5488 89
all 5489
imp 5490 89
+ 5479 874
= 1746 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5491 5497
imp 5498 89
* 4640 1746
s 5500
= 3564 5501
imp 5502 89
all 5503
imp 5504 89
* 1 5501
+ 5506 881
= 1839 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5505 5512
imp 5513 89
= 7 5501
imp 5515 89
all 5516
imp 5517 89
+ 5506 5
= 1839 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
imp 5526 1785
imp 5514 5527
* 4672 1839
s 5529
= 169 5530
imp 5531 89
all 5532
imp 5533 89
* 1 5530
+ 5535 17
= 1466 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5534 5541
imp 5542 89
= 7 5530
imp 5544 89
all 5545
imp 5546 89
+ 5535 5
= 1466 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5547 5553
imp 5554 89
imp 5555 104
imp 5543 5556
all 5557
= 169 2084
imp 5559 89
all 5560
imp 5561 89
+ 2089 17
= 1473 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5570 2098
all 5571
all 5572
= 1553 462
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 460 5578
imp 5579 89
= 1553 617
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 616 5585
imp 5586 89
imp 5587 104
imp 5580 5588
all 5589
all 5590
all 5591
spec 630 775 1207
spec 5592 768 5593
spec 5573 1831 5594
spec 5558 690 5595
spec 5528 4594 5596
mp 5499 5597 1207
= 7 5392
imp 5599 89
all 5600
imp 5601 89
+ 5397 5
= 1839 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5602 5608
imp 5609 89
* 519 364
+ 5 5611
s 5612
+ 5613 1
= 5614 5501
imp 5615 89
all 5616
imp 5617 89
+ 5506 5612
= 1839 5619
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 5618 5624
imp 5625 89
imp 5610 5626
imp 5191 5627
imp 5312 5628
imp 4801 5629
imp 4799 5630
= 1788 5330
imp 5632 89
all 5633
imp 5634 89
+ 5335 690
= 1975 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5635 5641
imp 5642 89
= 7 5409
imp 5644 89
all 5645
imp 5646 89
+ 5414 5
= 1466 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5647 5653
imp 5654 89
* 690 17
+ 5 5656
s 5657
+ 5658 1
= 5659 5530
imp 5660 89
all 5661
imp 5662 89
+ 5535 5657
= 1466 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5663 5669
imp 5670 89
imp 5655 5671
imp 5226 5672
imp 5643 5673
imp 4873 5674
imp 4871 5675
all 5676
* 4948 1975
s 5678
= 665 5679
imp 5680 89
all 5681
imp 5682 89
* 1 5679
+ 5684 112
= 2115 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5683 5690
imp 5691 89
* 3563 1975
s 5693
= 169 5694
imp 5695 89
all 5696
imp 5697 89
* 1 5694
+ 5699 17
= 2115 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5698 5705
imp 5706 89
* 4948 1466
s 5708
= 7 5709
imp 5710 89
all 5711
imp 5712 89
* 1 5709
+ 5714 5
= 1473 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5713 5720
imp 5721 89
* 4994 1466
s 5723
= 817 5724
imp 5725 89
all 5726
imp 5727 89
* 1 5724
+ 5729 815
= 1473 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5728 5735
imp 5736 89
imp 5722 5737
imp 5707 5738
imp 5692 5739
imp 4947 5740
imp 4945 5741
all 5742
all 5743
* 5023 2115
s 5745
= 665 5746
imp 5747 89
all 5748
imp 5749 89
* 1 5746
+ 5751 112
= 2287 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5750 5757
imp 5758 89
* 5023 1473
s 5760
= 7 5761
imp 5762 89
all 5763
imp 5764 89
* 1 5761
+ 5766 5
= 1553 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5765 5772
imp 5773 89
* 5054 1473
s 5775
= 817 5776
imp 5777 89
all 5778
imp 5779 89
* 1 5776
+ 5781 815
= 1553 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5780 5787
imp 5788 89
imp 5774 5789
imp 2311 5790
imp 5759 5791
imp 5022 5792
imp 5020 5793
all 5794
all 5795
all 5796
= 7 1701
imp 5798 89
all 5799
imp 5800 89
+ 1707 5
= 1706 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5801 5807
imp 5808 89
* 818 1553
s 5810
= 817 5811
imp 5812 89
all 5813
imp 5814 89
* 1 5811
+ 5816 815
= 1706 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5815 5822
imp 5823 89
imp 5809 5824
imp 2477 5825
imp 2462 5826
imp 5082 5827
imp 5081 5828
all 5829
all 5830
all 5831
all 5832
spec 5833 874 1207
spec 5797 512 5834
spec 5744 364 5835
spec 5677 112 5836
spec 5631 5 5837
mp 4794 5838 5140
mp 4789 5839 1207
mp 5297 5840 1207
mp 5166 5841 1207
mp 5390 5842 1207
mp 5487 5598 5843
subst 1785 4594 519 5472 5844
mp 1784 1207 5845
intro 5846
gen 5847
mp 4591 4592 5848
intro 5849
dne 5850
mp 1783 1207 5851
intro 5852
gen 5853
mp 4573 4574 5854
intro 5855
dne 5856
mp 1782 1207 5857
intro 5858
gen 5859
mp 4524 4556 5860
intro 5861
dne 5862
mp 1630 1207 5863
intro 5864
gen 5865
mp 4475 4507 5866
intro 5867
dne 5868
mp 1629 1207 5869
intro 5870
gen 5871
mp 4426 4458 5872
intro 5873
dne 5874
mp 1628 1207 5875
intro 5876
gen 5877
mp 4377 4409 5878
intro 5879
dne 5880
mp 37 1207 5881
intro 5882
gen 5883
mp 719 4375 5884
intro 5885
dne 5886
intro 5887
intro 5888
gen 5889
gen 5890
intro 5891
intro 5892
gen 5893
mp 4261 4367 5894
spec 4235 168 5895
spec 92 168 1207
mp 4228 5896 5897
spec 4224 5 5898
spec 4194 1 5899
mp 961 5900 1207
mp 976 5901 1207
intro 5902
intro 5903
intro 5904
intro 5905
intro 5906
intro 5907
intro 5908
gen 5909
gen 5910
gen 5911
gen 5912
gen 5913
gen 5914
gen 5915
gen 5916
gen 5917
gen 5918
gen 5919
mp 994 4162 5920
intro 5921
imp 363 268
imp 229 5923
all 5924
+ 364 17
+ 5926 1
= 5927 5
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5925 5932
imp 5933 89
imp 5934 89
imp 229 5935
imp 5936 89
imp 5937 89
all 5938
+ 512 112
+ 5940 1
= 5941 5
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 271 5946
imp 5947 89
imp 5948 89
imp 229 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
spec 281 113 1207
spec 5954 5 5955
* 563 5
s 5957
= 562 5958
imp 5959 89
all 5960
imp 5961 89
* 1 5958
+ 5963 127
= 17 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5962 5969
imp 5970 89
= 169 519
imp 5972 89
all 5973
imp 5974 89
* 168 690
s 5976
= 7 5977
imp 5978 89
all 5979
imp 5980 89
* 1 5977
+ 5982 5
= 874 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5981 5988
imp 5989 89
imp 5990 325
imp 5975 5991
all 5992
all 5993
imp 5994 89
imp 5971 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 699 650
imp 683 6004
all 6005
all 6006
imp 6007 89
all 6008
= 8 364
imp 6010 89
all 6011
imp 6012 89
imp 6013 268
imp 229 6014
all 6015
+ 512 1
= 6017 5
imp 6018 89
all 6019
imp 6020 89
imp 5990 650
imp 5975 6022
all 6023
all 6024
imp 6025 89
all 6026
imp 6027 89
imp 6021 6028
imp 6016 6029
imp 229 6030
= 5167 5
imp 6032 89
all 6033
imp 6034 89
* 168 874
s 6036
= 7 6037
imp 6038 89
all 6039
imp 6040 89
* 1 6037
+ 6042 5
= 881 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6041 6048
imp 6049 89
imp 6050 650
imp 511 6051
all 6052
all 6053
imp 6054 89
all 6055
imp 6056 89
imp 6035 6057
imp 271 6058
imp 229 6059
all 6060
= 5172 5
imp 6062 89
all 6063
imp 6064 89
= 738 521
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 518 6070
imp 6071 89
imp 6072 650
imp 511 6073
all 6074
all 6075
imp 6076 89
all 6077
imp 6078 89
imp 6065 6079
imp 271 6080
imp 229 6081
all 6082
all 6083
spec 663 127 1207
spec 6084 112 6085
spec 6061 17 6086
spec 6031 1 6087
mp 229 6088 1207
mp 5925 6089 1207
= 761 5926
imp 6091 89
all 6092
imp 6093 89
= 6017 5940
imp 6095 89
all 6096
imp 6097 89
imp 5945 6021
imp 6098 6099
= 5167 17
imp 6101 89
all 6102
imp 6103 89
imp 108 6035
imp 6104 6105
all 6106
+ 127 5
spec 125 127 1207
spec 6107 6108 6109
spec 6100 1 6110
= 6108 6108
spec 6092 5 1207
refl 6108
law 6114
mp 6112 6113 6115
intro 6116
mp 6094 6111 6117
mp 5931 6118 1207
mp 3477 6090 6119
* 1895 5
s 6121
= 2201 6122
imp 6123 89
all 6124
imp 6125 89
* 1 6122
+ 6127 364
= 17 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
= 169 690
imp 6136 89
all 6137
imp 6138 89
imp 6050 325
imp 6139 6140
all 6141
all 6142
imp 6143 89
imp 6135 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
* 563 112
s 6153
= 562 6154
imp 6155 89
all 6156
imp 6157 89
* 1 6154
+ 6159 127
= 5 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6158 6165
imp 6166 89
= 7 381
imp 6168 89
all 6169
imp 6170 89
* 1 381
+ 6172 5
= 127 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6171 6178
imp 6179 89
= 112 6173
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6171 6185
imp 6186 89
imp 6180 6187
imp 5975 6188
all 6189
all 6190
imp 6191 89
imp 6167 6192
imp 6193 89
imp 6194 89
all 6195
imp 6013 416
imp 229 6197
all 6198
= 8 512
imp 6200 89
all 6201
imp 6202 89
imp 6203 497
imp 229 6204
all 6205
* 1895 127
s 6207
= 169 6208
imp 6209 89
all 6210
imp 6211 89
* 1 6208
+ 6213 17
= 5 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6212 6219
imp 6220 89
= 364 521
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 518 6226
imp 6227 89
imp 6228 535
imp 6139 6229
all 6230
all 6231
imp 6232 89
imp 6221 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 264 6238
imp 6206 6239
imp 493 6240
imp 264 368
imp 229 6242
all 6243
= 169 384
imp 6245 89
all 6246
imp 6247 89
* 1 384
+ 6249 17
= 5 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6248 6255
imp 6256 89
= 512 692
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 689 6262
imp 6263 89
= 112 692
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 689 6269
imp 6270 89
imp 6264 6271
imp 511 6272
all 6273
all 6274
imp 6275 89
imp 6257 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 363 6281
imp 6244 6282
imp 359 6283
all 6284
spec 551 1 1207
spec 550 5 6286
spec 6285 112 6287
spec 6241 17 6288
mp 225 6289 1207
mp 6199 6290 1207
= 5941 17
imp 6292 89
all 6293
imp 6294 89
= 113 5940
imp 6296 89
all 6297
imp 6298 89
+ 519 127
= 128 6300
imp 6301 89
all 6302
imp 6303 89
+ 6300 1
= 6305 5
imp 6306 89
all 6307
imp 6308 89
imp 6309 635
imp 6304 6310
spec 3480 5926 3481
spec 6311 5 6312
+ 17 364
= 6314 5926
spec 6297 364 1207
+ 1 112
= 113 6317
spec 15 17 1207
spec 6318 364 6319
mp 6315 6316 6320
intro 6321
mp 6299 6313 6322
mp 6295 6323 1207
mp 117 6291 6324
* 1643 5
s 6326
= 4802 6327
imp 6328 89
all 6329
imp 6330 89
* 1 6327
+ 6332 512
= 17 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6331 6338
imp 6339 89
= 169 874
imp 6341 89
all 6342
imp 6343 89
* 168 881
s 6345
= 7 6346
imp 6347 89
all 6348
imp 6349 89
* 1 6346
+ 6351 5
= 738 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6350 6357
imp 6358 89
imp 6359 325
imp 6344 6360
all 6361
all 6362
imp 6363 89
imp 6340 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
spec 6370 1 1207
imp 5990 6187
imp 5975 6374
all 6375
all 6376
imp 6377 89
imp 6167 6378
imp 6379 89
spec 6147 17 1207
mp 6167 1207 1207
= 665 690
imp 6383 89
all 6384
imp 6385 89
= 7 1181
imp 6387 89
all 6388
imp 6389 89
+ 1186 5
= 364 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6390 6396
imp 6397 89
= 127 6391
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6390 6403
imp 6404 89
imp 6398 6405
imp 6386 6406
= 364 692
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 689 6412
imp 6413 89
imp 6264 6414
imp 6344 6415
all 6416
spec 6417 5 1207
spec 6407 1 6418
mp 5975 6419 1207
imp 1405 6398
imp 6386 6421
imp 6359 6264
imp 6344 6423
all 6424
spec 6425 5 1207
spec 6422 1 6426
mp 5975 6427 1207
mp 5990 6428 1207
mp 6180 6420 6429
intro 6430
intro 6431
gen 6432
gen 6433
mp 6377 6382 6434
intro 6435
mp 6380 6381 6436
intro 6437
mp 6149 6373 6438
intro 6439
intro 6440
mp 6191 1207 1207
intro 6442
intro 6443
mp 6193 1207 6444
intro 6445
dne 6446
mp 6191 6441 6447
intro 6448
intro 6382
intro 6450
mp 6193 1207 6451
intro 6452
dne 6453
mp 6167 6449 6454
intro 6455
mp 6194 6456 1207
mp 6372 1207 6457
intro 6458
gen 6459
mp 6196 6325 6460
intro 6461
dne 6462
mp 6152 1207 6463
intro 6464
gen 6465
mp 6009 6120 6466
intro 6467
dne 6468
intro 6469
mp 5931 1207 1207
intro 6471
intro 6472
mp 5933 1207 6473
intro 6474
dne 6475
mp 5931 6470 6476
intro 6477
mp 5925 1207 1207
intro 6479
intro 6480
mp 5933 1207 6481
intro 6482
dne 6483
mp 5925 6478 6484
intro 6485
mp 5934 1207 1207
intro 6487
intro 6488
mp 5936 1207 6489
intro 6490
dne 6491
mp 5934 6486 6492
intro 6493
mp 229 1207 1207
intro 6495
intro 6496
mp 5936 1207 6497
intro 6498
dne 6499
mp 229 6494 6500
intro 6501
mp 5937 6502 1207
mp 6003 1207 6503
intro 6504
gen 6505
mp 5939 5956 6506
intro 6507
dne 6508
gen 6509
gen 6510
gen 6511
gen 6512
mp 716 5922 6513
intro 6514
= 169 127
imp 6516 89
all 6517
imp 6518 89
imp 699 6187
imp 6519 6520
all 6521
all 6522
imp 6523 89
all 6524
imp 6525 89
imp 264 6526
all 6527
= 25 17
imp 6529 89
all 6530
imp 6531 89
spec 6527 5 1207
spec 92 5 1207
mp 6532 6533 6534
intro 6535
= 169 561
imp 6537 89
all 6538
imp 6539 89
imp 6540 6520
all 6541
all 6542
imp 6543 89
all 6544
imp 6545 89
imp 423 6546
imp 6527 6547
all 6548
= 2 17
imp 6550 89
all 6551
imp 6552 89
imp 1433 651
all 6554
all 6555
imp 6556 89
all 6557
imp 6558 89
imp 6553 6559
ind 6527
= 512 6173
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6171 6566
imp 6567 89
= 0 318
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 307 6573
imp 6574 89
imp 6568 6575
imp 1433 6576
all 6577
all 6578
spec 6557 0 1207
= 169 17
imp 6581 89
all 6582
imp 6583 89
spec 181 5 1207
= 665 0
imp 6586 89
all 6587
imp 6588 89
imp 97 1443
imp 6589 6590
= 562 17
imp 6592 89
all 6593
imp 6594 89
imp 108 3439
imp 6595 6596
all 6597
spec 125 6 1207
spec 6598 0 6599
spec 6591 5 6600
mp 1433 6601 1207
spec 97 5 1207
mp 6553 6602 6603
mp 6584 6585 6604
intro 6605
dne 6606
intro 6607
intro 6608
gen 6609
gen 6610
mp 6579 6580 6611
intro 6612
intro 6613
mp 6560 6561 6614
mp 264 1207 1207
= 169 563
imp 6617 89
all 6618
imp 6619 89
imp 5990 535
imp 6620 6621
all 6622
all 6623
imp 6624 89
all 6625
imp 6626 89
= 519 6391
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 6390 6632
imp 6633 89
imp 6634 89
all 6635
imp 699 89
all 6637
imp 6638 89
= 874 318
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 307 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
all 6649
spec 335 364 1207
spec 6650 127 6651
spec 6639 5 6652
= 169 1895
imp 6654 89
all 6655
imp 6656 89
imp 6050 6271
imp 6657 6658
all 6659
all 6660
imp 6661 89
all 6662
imp 6663 89
= 169 1236
imp 6665 89
all 6666
imp 6667 89
+ 1241 17
= 5 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6668 6674
imp 6675 89
imp 6414 6271
imp 683 6677
all 6678
all 6679
imp 6680 89
imp 6676 6681
imp 6682 89
imp 6683 89
all 6684
= 216 364
imp 6686 89
all 6687
imp 6688 89
= 59 512
imp 6690 89
all 6691
imp 6692 89
imp 6013 6693
imp 229 6694
all 6695
= 169 1274
imp 6697 89
all 6698
imp 6699 89
+ 1279 17
= 5 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6700 6706
imp 6707 89
= 512 5983
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 5981 6713
imp 6714 89
= 112 5983
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 5981 6720
imp 6721 89
imp 6715 6722
imp 5975 6723
all 6724
all 6725
imp 6726 89
imp 6708 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6013 6732
imp 6696 6733
imp 6689 6734
= 216 512
imp 6736 89
all 6737
imp 6738 89
= 59 519
imp 6740 89
all 6741
imp 6742 89
imp 264 6743
imp 229 6744
all 6745
= 169 1308
imp 6747 89
all 6748
imp 6749 89
+ 1313 17
= 5 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6750 6756
imp 6757 89
= 519 6043
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6041 6763
imp 6764 89
= 112 6043
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6041 6770
imp 6771 89
imp 6765 6772
imp 511 6773
all 6774
all 6775
imp 6776 89
imp 6758 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6203 6782
imp 6746 6783
imp 6739 6784
all 6785
= 690 521
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 518 6791
imp 6792 89
imp 6793 535
imp 511 6794
all 6795
all 6796
imp 6797 89
imp 507 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 264 6803
imp 500 6804
imp 493 6805
all 6806
all 6807
spec 551 5 1207
spec 6808 112 6809
spec 6786 17 6810
spec 6735 1 6811
mp 359 6812 1207
= 8 519
imp 6814 89
all 6815
imp 6816 89
imp 6817 6693
imp 229 6818
spec 6819 1 1207
mp 229 6820 1207
= 128 512
imp 6822 89
all 6823
imp 6824 89
= 25 364
imp 6826 89
all 6827
imp 6828 89
imp 3477 108
imp 6829 6830
spec 125 1 1207
spec 124 112 6832
spec 6831 364 6833
mp 363 6834 1207
mp 6825 6835 1207
mp 6203 6821 6836
intro 6837
intro 6838
gen 6839
mp 371 6813 6840
= 5167 127
imp 6842 89
all 6843
imp 6844 89
= 25 690
imp 6846 89
all 6847
imp 6848 89
imp 6065 108
imp 6849 6850
spec 124 512 6832
spec 6851 112 6852
= 7 1221
imp 6854 89
all 6855
imp 6856 89
+ 1226 5
= 690 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6857 6863
imp 6864 89
= 8 690
imp 6866 89
all 6867
imp 6868 89
imp 6865 6869
imp 5990 1625
all 6871
= 881 318
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 307 6877
imp 6878 89
= 8 881
imp 6880 89
all 6881
imp 6882 89
imp 6879 6883
all 6884
all 6885
spec 556 512 1207
spec 6886 364 6887
spec 6872 17 6888
spec 6870 1 6889
mp 6634 6890 1207
mp 6817 6853 6891
mp 6845 6892 1207
mp 363 6841 6893
= 169 1643
imp 6895 89
all 6896
imp 6897 89
imp 6359 6722
imp 6898 6899
all 6900
all 6901
imp 6902 89
all 6903
imp 6904 89
spec 6903 1 1207
= 5 364
imp 6907 89
= 665 519
imp 6909 89
all 6910
imp 6911 89
= 512 1353
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 1351 6917
imp 6918 89
= 127 1353
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 1351 6924
imp 6925 89
imp 6919 6926
imp 6912 6927
= 364 6043
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6041 6933
imp 6934 89
imp 6765 6935
imp 6139 6936
all 6937
spec 6938 5 1207
spec 6928 1 6939
mp 683 6940 1207
imp 4105 6919
imp 6912 6942
* 168 738
s 6944
= 7 6945
imp 6946 89
all 6947
imp 6948 89
* 1 6945
+ 6950 5
= 745 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6949 6956
imp 6957 89
imp 6958 6765
imp 6139 6959
all 6960
spec 6961 5 1207
spec 6943 1 6962
mp 683 6963 1207
mp 6050 6964 1207
mp 6414 6941 6965
intro 6966
= 25 512
imp 6968 89
all 6969
imp 6970 89
imp 1250 89
imp 6972 1443
imp 121 6973
spec 210 5 1207
spec 6974 364 6975
spec 4126 364 4127
mp 6657 6977 1207
mp 6971 6976 6978
mp 6908 6979 1207
mp 683 6967 6980
mp 6271 1207 6981
intro 6982
* 6 690
s 6984
= 169 6985
imp 6986 89
all 6987
imp 6988 89
* 1 6985
+ 6990 17
= 127 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6989 6996
imp 6997 89
subst 5375 5 364 1207 5467
* 1895 874
s 7000
= 7 7001
imp 7002 89
all 7003
imp 7004 89
* 1 7001
+ 7006 5
= 881 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7005 7012
imp 7013 89
* 1643 690
s 7015
= 7 7016
imp 7017 89
all 7018
imp 7019 89
* 1 7016
+ 7021 5
= 127 7022
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7020 7027
imp 7028 89
= 562 7001
imp 7030 89
all 7031
imp 7032 89
+ 7006 127
= 881 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7033 7039
imp 7040 89
* 1643 881
s 7042
= 2201 7043
imp 7044 89
all 7045
imp 7046 89
* 1 7043
+ 7048 364
= 738 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7047 7054
imp 7055 89
= 7 7043
imp 7057 89
all 7058
imp 7059 89
+ 7048 5
= 738 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 7060 7066
imp 7067 89
imp 7068 1786
imp 7056 7069
* 1787 738
s 7071
= 169 7072
imp 7073 89
all 7074
imp 7075 89
* 1 7072
+ 7077 17
= 745 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
= 7 7072
imp 7086 89
all 7087
imp 7088 89
+ 7077 5
= 745 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7089 7095
imp 7096 89
imp 7097 104
imp 7085 7098
all 7099
= 7 4080
imp 7101 89
all 7102
imp 7103 89
+ 4085 5
= 721 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7104 7110
imp 7111 89
imp 7112 104
imp 4093 7113
all 7114
all 7115
= 728 462
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 460 7121
imp 7122 89
= 728 617
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 616 7128
imp 7129 89
imp 7130 104
imp 7123 7131
all 7132
all 7133
all 7134
spec 630 874 1207
spec 7135 690 7136
spec 7116 364 7137
spec 7100 112 7138
spec 7070 1 7139
mp 7041 7140 1207
mp 7014 7141 1207
subst 7029 112 1 7142 1207
intro 7143
* 6 881
s 7145
= 169 7146
imp 7147 89
all 7148
imp 7149 89
* 1 7146
+ 7151 17
= 738 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7150 7157
imp 7158 89
subst 5282 364 5 6999 5367
subst 7159 5 364 7160 1207
mp 7014 7144 7161
subst 6998 364 5 6999 7162
mp 6271 1207 7163
intro 7164
mp 6908 6983 7165
intro 7166
dne 7167
intro 7168
intro 7169
gen 7170
gen 7171
mp 6661 6906 7172
intro 7173
intro 7174
mp 6680 1207 1207
intro 7176
intro 7177
mp 6682 1207 7178
intro 7179
dne 7180
mp 6680 7175 7181
intro 7182
mp 6676 1207 1207
intro 7184
intro 7185
mp 6682 1207 7186
intro 7187
dne 7188
mp 6676 7183 7189
intro 7190
mp 6683 7191 1207
mp 6905 1207 7192
intro 7193
gen 7194
mp 6685 6894 7195
intro 7196
dne 7197
mp 6664 1207 7198
intro 7199
gen 7200
mp 6636 6653 7201
intro 7202
dne 7203
mp 6627 1207 7204
intro 7205
gen 7206
mp 6525 6616 7207
intro 7208
dne 7209
intro 7210
= 25 168
imp 7212 89
all 7213
imp 7214 89
imp 186 108
imp 7215 7216
spec 124 193 6832
spec 7217 17 7218
spec 102 1 1207
mp 102 7219 7220
mp 423 7221 1207
mp 264 7211 7222
intro 7223
intro 7224
gen 7225
mp 6549 6615 7226
mp 6528 6536 7227
intro 7228
intro 7229
intro 7230
gen 7231
gen 7232
gen 7233
gen 7234
mp 664 6515 7235
intro 7236
+ 470 5
= 7238 364
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 616 7243
imp 7244 89
+ 470 17
= 7246 364
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 460 7251
imp 7252 89
= 665 1236
imp 7254 89
all 7255
imp 7256 89
* 1236 1
+ 7258 112
= 7259 512
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7257 7264
imp 7265 89
+ 7258 5
= 7267 512
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 1240 7272
imp 7273 89
imp 7274 1250
imp 7266 7275
* 1274 1
+ 7277 17
= 7278 519
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 6700 7283
imp 7284 89
+ 7277 5
= 7286 519
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 1278 7291
imp 7292 89
imp 7293 104
imp 7285 7294
all 7295
= 587 690
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 586 7301
imp 7302 89
= 289 690
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 287 7308
imp 7309 89
imp 7310 104
imp 7303 7311
all 7312
all 7313
spec 606 127 1207
spec 7314 302 7315
spec 7296 5 7316
spec 7276 1 7317
imp 1249 7274
* 514 1
+ 7320 5
= 7321 519
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 518 7326
imp 7327 89
imp 528 7328
all 7329
= 690 318
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 307 7335
imp 7336 89
= 309 690
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 307 7342
imp 7343 89
imp 7337 7344
all 7345
all 7346
spec 611 127 1207
spec 7347 112 7348
spec 7330 17 7349
spec 7319 5 7350
mp 469 7351 1207
mp 7253 7318 7352
spec 7319 1 7350
mp 624 7354 1207
mp 7245 7353 7355
intro 7356
intro 7357
gen 7358
gen 7359
gen 7360
gen 7361
gen 7362
mp 631 7237 7363
intro 7364
mp 307 1207 1207
intro 7366
intro 7367
mp 324 1207 7368
intro 7369
dne 7370
mp 307 1207 7371
mp 322 1207 1207
intro 7373
intro 7374
mp 324 1207 7375
intro 7376
dne 7377
spec 7248 1 1207
* 428 5
+ 7380 17
= 7381 1
= 1 364
refl 127
law 7384
subst 7383 127 318 1207 7385
= 7381 42
= 470 461
spec 66 303 1207
spec 7388 1 7389
refl 309
law 7391
subst 7387 308 317 7390 7392
subst 7382 318 127 7386 7393
mp 310 7379 7394
intro 7395
mp 7250 1207 7396
intro 7397
gen 7398
mp 321 7378 7399
intro 7400
dne 7401
mp 313 7372 7402
intro 7403
intro 7404
gen 7405
gen 7406
gen 7407
gen 7408
mp 612 7365 7409
intro 7410
imp 573 89
all 7412
+ 568 17
= 569 7414
+ 1 127
= 7416 6317
imp 7417 1629
+ 1 364
= 7419 13
= 364 5
imp 7420 7421
all 7422
spec 46 112 1207
spec 7423 17 7424
spec 7418 568 7425
* 563 17
+ 7427 127
= 7428 1
* 563 1
+ 7430 112
+ 7427 112
= 7431 7432
= 1 5
imp 264 1250
imp 121 7435
spec 214 5 1207
spec 7436 1 7437
= 665 563
imp 7439 89
all 7440
imp 7441 89
= 562 1895
imp 7443 89
all 7444
imp 7445 89
+ 5957 112
= 7447 512
+ 7430 127
= 7449 512
imp 7450 204
imp 7448 7451
imp 7446 7452
= 2201 1643
imp 7454 89
all 7455
imp 7456 89
+ 6121 127
= 7458 519
* 1895 1
+ 7460 364
= 7461 519
imp 7462 204
imp 7459 7463
imp 7457 7464
all 7465
= 4802 1787
imp 7467 89
all 7468
imp 7469 89
+ 6326 364
= 7471 690
* 1643 1
+ 7473 17
= 7474 690
imp 7475 204
imp 7472 7476
imp 7470 7477
all 7478
all 7479
= 562 1831
imp 7481 89
all 7482
imp 7483 89
* 1787 5
+ 7485 112
= 7486 874
* 1787 1
+ 7488 17
= 7489 874
imp 7490 204
imp 7487 7491
imp 7484 7492
all 7493
all 7494
all 7495
= 569 881
= 572 881
imp 7498 204
imp 7497 7499
imp 567 7500
all 7501
all 7502
all 7503
all 7504
spec 581 364 1207
spec 7505 127 7506
spec 7496 17 7507
spec 7480 112 7508
spec 7466 1 7509
spec 7453 5 7510
mp 7442 7511 1207
mp 573 7512 1207
mp 570 7513 1207
mp 108 7438 7514
= 2201 1895
imp 7516 89
all 7517
imp 7518 89
= 7428 512
= 7431 512
imp 7521 264
imp 7520 7522
imp 7519 7523
= 4802 1643
imp 7525 89
all 7526
imp 7527 89
+ 6121 364
= 7529 519
+ 7460 127
= 7531 519
imp 7532 204
imp 7530 7533
imp 7528 7534
all 7535
= 4874 1787
imp 7537 89
all 7538
imp 7539 89
+ 6326 512
= 7541 690
imp 7542 7476
imp 7540 7543
all 7544
all 7545
spec 7496 112 7507
spec 7546 17 7547
spec 7536 5 7548
spec 7524 1 7549
mp 567 7550 1207
mp 570 7551 1207
mp 573 7552 1207
mp 204 7515 7553
subst 5375 5 1 7554 5467
refl 1
law 7556
subst 7434 1 5 7555 7557
refl 7414
law 7559
subst 7433 5 1 7558 7560
= 1 7447
refl 572
law 7563
subst 7562 572 364 1207 7564
subst 5325 572 7414 7561 7565
subst 7429 364 7414 7566 1207
mp 7415 7426 7567
mp 1628 1207 7568
intro 7569
gen 7570
mp 7413 1207 7571
intro 7572
dne 7573
mp 37 1207 7574
intro 7575
gen 7576
mp 590 1207 7577
intro 7578
dne 7579
intro 7580
mp 598 1207 1207
intro 7582
intro 7583
mp 600 1207 7584
intro 7585
dne 7586
mp 598 7581 7587
intro 7588
mp 287 1207 1207
intro 7590
intro 7591
mp 600 1207 7592
intro 7593
dne 7594
mp 287 7589 7595
intro 7596
mp 601 7597 1207
intro 7598
mp 591 1207 1207
intro 7600
intro 7601
mp 593 1207 7602
intro 7603
dne 7604
mp 591 7599 7605
intro 7606
mp 586 1207 1207
intro 7608
intro 7609
mp 593 1207 7610
intro 7611
dne 7612
mp 586 7607 7613
intro 7614
mp 594 7615 1207
intro 7616
intro 7617
gen 7618
gen 7619
gen 7620
gen 7621
mp 607 7411 7622
intro 7623
s 7428
+ 7625 1
= 7626 7428
imp 7627 89
all 7628
imp 7629 89
spec 181 569 1207
+ 7447 1
= 7632 7428
imp 7633 89
all 7634
imp 7635 89
= 7626 7447
imp 7637 89
all 7638
imp 7639 89
* 1895 112
+ 7641 364
s 7642
+ 7643 1
* 1895 17
+ 7645 127
= 7644 7646
imp 7647 89
all 7648
imp 7649 89
+ 7646 1
= 7651 5
imp 7652 89
all 7653
imp 7654 89
= 7644 5
imp 7656 89
all 7657
imp 7658 89
imp 7655 7659
imp 7650 7660
* 1643 127
+ 7662 512
s 7663
+ 7664 1
= 7665 17
imp 7666 89
all 7667
imp 7668 89
= 7665 5
imp 7670 89
all 7671
imp 7672 89
imp 108 7673
imp 7669 7674
all 7675
s 569
spec 125 7677 1207
spec 7676 572 7678
spec 7661 569 7679
+ 7427 563
+ 7681 1
= 7682 7447
imp 7683 89
all 7684
imp 7685 89
= 7626 7681
imp 7687 89
all 7688
imp 7689 89
+ 7641 1895
= 7644 7691
imp 7692 89
all 7693
imp 7694 89
+ 7691 1
= 7696 5
imp 7697 89
all 7698
imp 7699 89
imp 7700 7659
imp 7695 7701
+ 568 561
spec 7676 7703 7678
spec 7702 572 7704
+ 7427 561
+ 7706 1
= 7707 7681
imp 7708 89
all 7709
imp 7710 89
= 7626 7706
imp 7712 89
all 7713
imp 7714 89
+ 7641 563
= 7644 7716
imp 7717 89
all 7718
imp 7719 89
+ 7716 1
= 7721 5
imp 7722 89
all 7723
imp 7724 89
imp 7725 7659
imp 7720 7726
+ 568 283
spec 7676 7728 7678
spec 7727 7703 7729
= 7677 7728
= 7625 1
imp 7732 7659
spec 110 7677 1207
spec 7733 7728 7734
= 1 7706
addS 568 112
law 7737
refl 7728
law 7739
subst 7736 7728 7677 7738 7740
mp 7731 7735 7741
mp 7715 7730 7742
+ 7427 1
= 7744 7427
imp 7745 89
all 7746
imp 7747 89
+ 7641 1
= 7749 7641
imp 7750 89
all 7751
imp 7752 89
+ 7641 5
= 7721 7754
imp 7755 89
all 7756
imp 7757 89
imp 3509 7758
imp 7753 7759
+ 7662 1
= 7761 7662
imp 7762 89
all 7763
imp 7764 89
+ 7662 17
+ 7766 1
+ 7662 5
= 7767 7768
imp 7769 89
all 7770
imp 7771 89
imp 108 7772
imp 7765 7773
all 7774
* 1787 364
+ 7776 1
= 7777 112
imp 7778 89
all 7779
imp 7780 89
+ 7776 17
+ 7782 1
= 7783 135
imp 7784 89
all 7785
imp 7786 89
imp 108 7787
imp 7781 7788
all 7789
all 7790
spec 144 568 1207
spec 7791 568 7792
spec 7775 283 7793
spec 7760 561 7794
spec 92 568 1207
mp 7748 7795 7796
mp 567 7797 1207
mp 7711 7743 7798
mp 7690 7705 7799
+ 5957 1
= 7801 7447
imp 7802 89
all 7803
imp 7804 89
= 7682 5957
imp 7806 89
all 7807
imp 7808 89
= 7696 7645
imp 7810 89
all 7811
imp 7812 89
+ 7645 1
= 7814 5
imp 7815 89
all 7816
imp 7817 89
imp 7818 7700
imp 7813 7819
+ 7662 1643
+ 7821 1
= 7822 17
imp 7823 89
all 7824
imp 7825 89
= 7822 5
imp 7827 89
all 7828
imp 7829 89
imp 108 7830
imp 7826 7831
all 7832
spec 125 7703 1207
spec 7833 571 7834
spec 7820 572 7835
* 563 168
+ 7837 1
= 7838 5957
imp 7839 89
all 7840
imp 7841 89
= 7682 7837
imp 7843 89
all 7844
imp 7845 89
* 1895 283
= 7696 7847
imp 7848 89
all 7849
imp 7850 89
+ 7847 1
= 7852 5
imp 7853 89
all 7854
imp 7855 89
imp 7856 7700
imp 7851 7857
* 561 6
spec 7833 7859 7834
spec 7858 571 7860
= 7703 7859
= 7681 1
imp 7863 7700
spec 110 7703 1207
spec 7864 7859 7865
= 1 7837
mulS 561 5
law 7868
refl 7859
law 7870
subst 7867 7859 7703 7869 7871
mp 7862 7866 7872
mp 7846 7861 7873
= 2201 563
imp 7875 89
all 7876
imp 7877 89
= 4802 1895
imp 7879 89
all 7880
imp 7881 89
= 7852 6121
imp 7883 89
all 7884
imp 7885 89
imp 1443 7886
imp 7882 7887
= 4874 1643
imp 7889 89
all 7890
imp 7891 89
* 1643 17
+ 7893 1
= 7894 6326
imp 7895 89
all 7896
imp 7897 89
imp 108 7898
imp 7892 7899
all 7900
= 1788 112
imp 7902 89
all 7903
imp 7904 89
* 1787 17
+ 7906 1
= 7907 148
imp 7908 89
all 7909
imp 7910 89
imp 108 7911
imp 7905 7912
all 7913
all 7914
spec 157 561 1207
spec 7915 561 7916
spec 7901 6 7917
spec 7888 1 7918
spec 92 561 1207
mp 7878 7919 7920
mp 186 7921 1207
mp 7842 7874 7922
mp 7809 7836 7923
= 572 572
spec 7803 17 1207
mp 7925 7926 7564
intro 7927
mp 7805 7924 7928
mp 7686 7800 7929
mp 7640 7680 7930
= 572 569
= 7447 1
imp 7933 7655
spec 110 572 1207
spec 7934 569 7935
= 1 7428
refl 569
law 7938
subst 7937 569 364 1207 7939
subst 7933 364 569 7940 1207
mp 7932 7936 7941
mp 7636 7931 7942
mp 7630 7631 7943
intro 7944
imp 204 89
spec 559 1 1207
spec 558 5 7947
mp 7946 7948 1207
mp 186 7945 7949
intro 7950
dne 7951
intro 7952
intro 7953
intro 7954
gen 7955
gen 7956
gen 7957
gen 7958
gen 7959
gen 7960
mp 582 7624 7961
intro 7962
imp 7434 89
spec 210 1 1207
spec 209 5 7965
imp 272 264
spec 206 5 1207
spec 7967 1 7968
mp 200 7969 1207
mp 204 7966 7970
imp 1250 121
spec 110 5 1207
spec 7972 1 7973
subst 7434 1 5 1207 7557
mp 104 7974 7975
mp 108 1207 7976
intro 7977
mp 7964 7971 7978
intro 7979
gen 7980
gen 7981
mp 560 7963 7982
intro 7983
+ 5 317
= 7985 127
spec 6827 317 1207
* 5 428
+ 17 7988
= 7989 1
= 25 42
spec 15 5 1207
spec 7991 317 7992
subst 7990 318 127 7386 7993
mp 7986 7987 7994
intro 7995
mp 6829 1207 7996
intro 7997
gen 7998
mp 321 7378 7999
intro 8000
dne 8001
intro 8002
gen 8003
gen 8004
gen 8005
gen 8006
mp 557 7984 8007
intro 8008
* 6 364
s 8010
* 8011 1
* 1236 17
s 8013
= 8012 8014
imp 8015 89
all 8016
imp 8017 89
imp 1024 8018
all 8019
imp 8020 89
all 8021
imp 204 368
imp 229 8023
all 8024
* 6 512
s 8026
* 8027 1
* 1181 17
s 8029
= 8028 8030
imp 8031 89
all 8032
imp 8033 89
imp 423 8034
all 8035
imp 8036 89
all 8037
imp 8038 89
imp 8025 8039
imp 359 8040
spec 442 17 1207
spec 8041 5 8042
mp 493 8043 1207
mp 500 8044 1207
+ 1241 112
= 5 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 7257 8051
imp 8052 89
imp 699 6271
imp 683 8054
all 8055
all 8056
imp 8057 89
imp 8053 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
s 7380
* 427 364
+ 8065 17
* 8064 8066
+ 364 8067
= 8068 462
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 460 8073
imp 8074 89
* 1274 112
s 8076
* 1273 519
+ 8078 127
* 8077 8079
+ 519 8080
= 8081 521
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 518 8086
imp 8087 89
imp 528 8088
imp 511 8089
all 8090
all 8091
imp 8092 89
imp 8075 8093
imp 8094 89
s 308
* 302 127
+ 8097 5
* 8096 8098
+ 127 8099
spec 8061 8100 1207
= 25 427
imp 8102 89
all 8103
imp 8104 89
imp 121 4125
spec 175 5 1207
spec 8106 302 8107
= 128 427
imp 8109 89
all 8110
imp 8111 89
= 25 127
imp 8113 89
all 8114
imp 8115 89
= 113 364
imp 8117 89
all 8118
imp 8119 89
imp 3477 121
imp 8120 8121
= 128 17
imp 8123 89
all 8124
imp 8125 89
imp 108 635
imp 8126 8127
all 8128
spec 125 5 1207
spec 8129 112 8130
spec 8122 302 8131
mp 8116 8132 1207
+ 931 1
= 8134 427
imp 8135 89
all 8136
imp 8137 89
= 128 931
imp 8139 89
all 8140
imp 8141 89
= 761 1954
imp 8143 89
all 8144
imp 8145 89
+ 1954 1
= 8147 5
imp 8148 89
all 8149
imp 8150 89
imp 8151 3477
imp 8146 8152
= 6017 17
imp 8154 89
all 8155
imp 8156 89
imp 108 6021
imp 8157 8158
all 8159
spec 125 112 1207
spec 8160 2186 8161
spec 8153 302 8162
= 112 2186
imp 1786 3477
spec 110 112 1207
spec 8165 2186 8166
= 1 931
spec 56 112 1207
refl 2186
law 8170
subst 8168 2186 112 8169 8171
mp 8164 8167 8172
mp 8142 8163 8173
= 216 283
imp 8175 89
all 8176
imp 8177 89
= 216 561
imp 8179 89
all 8180
imp 8181 89
= 8147 568
imp 8183 89
all 8184
imp 8185 89
imp 3477 8186
imp 8182 8187
= 216 563
imp 8189 89
all 8190
imp 8191 89
+ 1025 1
= 8193 5957
imp 8194 89
all 8195
imp 8196 89
imp 108 8197
imp 8192 8198
all 8199
= 8193 148
imp 8201 89
all 8202
imp 8203 89
imp 108 8204
imp 493 8205
all 8206
all 8207
spec 157 51 1207
spec 8208 168 8209
spec 8200 112 8210
spec 8188 112 8211
spec 220 17 1207
mp 8178 8212 8213
spec 92 112 1207
mp 1219 8214 8215
mp 8138 8174 8216
mp 8112 8133 8217
mp 8105 8108 8218
mp 460 1207 8219
* 1 8098
+ 8221 127
* 8222 303
+ 8223 5
= 8100 8224
spec 8070 8222 1207
s 470
* 8227 8066
+ 364 8228
* 1 8066
+ 8230 364
* 8231 428
+ 8232 17
= 8229 8233
s 7258
* 1235 512
+ 8236 5
* 8235 8237
+ 512 8238
* 1 8237
+ 8240 512
* 8241 1236
+ 8242 5
= 8239 8243
all 8244
s 7277
* 1273 17
+ 8247 5
* 8246 8248
+ 17 8249
* 1 8248
+ 8251 17
* 8252 1274
+ 8253 5
= 8250 8254
all 8255
all 8256
spec 455 302 1207
spec 8257 127 8258
spec 8245 5 8259
spec 8234 1 8260
mp 8225 8226 8261
intro 8262
mp 8072 8220 8263
intro 8264
mp 8075 1207 8265
= 7320 8080
imp 8267 89
all 8268
imp 8269 89
= 690 6751
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 6750 8275
imp 8276 89
* 1308 1
= 8278 5
imp 8279 89
all 8280
imp 8281 89
+ 690 5
= 8283 6751
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 6750 8288
imp 8289 89
imp 8282 8290
imp 8277 8291
+ 8236 112
* 8014 8293
* 561 690
s 8295
= 169 8296
imp 8297 89
all 8298
imp 8299 89
* 1 8296
+ 8301 17
= 874 8302
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 8300 8307
imp 8308 89
* 8296 1
= 8310 5
imp 8311 89
all 8312
imp 8313 89
+ 874 5
= 8315 8302
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8300 8320
imp 8321 89
imp 8314 8322
imp 8309 8323
all 8324
* 1293 1
= 8326 5
imp 8327 89
all 8328
imp 8329 89
+ 881 5
= 8331 1299
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 1297 8336
imp 8337 89
imp 8330 8338
imp 1306 8339
all 8340
all 8341
+ 738 5
= 8343 462
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 460 8348
imp 8349 89
imp 474 8350
imp 4323 8351
all 8352
all 8353
all 8354
spec 488 512 1207
spec 8355 364 8356
spec 8342 5 8357
spec 8325 1 8358
spec 8292 8294 8359
mp 528 8360 1207
= 7320 8077
imp 8362 89
all 8363
imp 8364 89
* 1895 519
s 8366
* 8367 127
s 8368
= 8278 8369
imp 8370 89
all 8371
imp 8372 89
* 8369 5
= 8278 8374
imp 8375 89
all 8376
imp 8377 89
imp 8373 8378
= 8310 17
imp 8380 89
all 8381
imp 8382 89
= 8310 69
imp 8384 89
all 8385
imp 8386 89
imp 8383 8387
all 8388
spec 249 8011 1207
spec 8389 8014 8390
spec 8379 8293 8391
= 7 512
imp 8393 89
all 8394
imp 8395 89
* 6 519
s 8397
* 8398 1
= 8399 8369
imp 8400 89
all 8401
imp 8402 89
imp 8396 8403
spec 8404 5 1207
mp 511 8405 1207
mp 8365 8392 8406
mp 8270 8361 8407
intro 8408
intro 8409
gen 8410
gen 8411
mp 8092 8266 8412
intro 8413
mp 8095 8101 8414
intro 8415
mp 8063 1207 8416
intro 8417
gen 8418
mp 8022 8045 8419
intro 8420
dne 8421
intro 8422
intro 8423
intro 8424
gen 8425
gen 8426
gen 8427
gen 8428
mp 552 8009 8429
intro 8430
mp 460 1207 1207
intro 8432
intro 8433
mp 468 1207 8434
intro 8435
dne 8436
mp 460 1207 8437
mp 466 1207 1207
intro 8439
intro 8440
mp 468 1207 8441
intro 8442
dne 8443
+ 512 17
= 8445 8046
imp 8446 89
all 8447
imp 8448 89
= 7258 17
imp 8450 89
all 8451
+ 519 112
+ 1279 127
= 8453 8454
imp 8455 89
all 8456
imp 8457 89
* 8 1236
+ 8459 112
= 8445 8460
spec 8456 8 1207
* 18 1274
+ 8463 127
= 6317 8464
* 5 1236
+ 8466 112
= 1 519
refl 512
law 8469
subst 8468 512 8467 1207 8470
* 17 1274
+ 8472 127
+ 8473 1
= 8474 8464
= 1 112
* 1274 5
= 1 8477
refl 7258
law 8479
subst 8478 7258 17 1207 8480
refl 17
law 8482
subst 8476 17 7258 8481 8483
+ 8473 8477
= 8485 1
* 127 364
* 1 8487
* 1 364
* 5 8487
* 5 364
+ 8491 112
+ 8490 8492
+ 5 8493
+ 8489 8494
+ 8488 8495
+ 1 8496
= 1 8464
= 8464 1
+ 8490 8491
+ 5 8500
+ 8489 8501
+ 8488 8502
+ 1 8503
+ 8504 112
* 364 512
* 5 8506
* 5 512
* 17 8506
* 17 512
+ 8509 8510
+ 17 8511
+ 8508 8512
+ 8507 8513
+ 5 8514
+ 8515 127
= 8516 1
+ 8503 112
+ 1 8518
+ 8514 127
+ 5 8520
= 8521 8
= 8520 1
+ 8502 112
+ 8488 8524
+ 8513 127
+ 8507 8526
+ 8507 1
= 8527 8528
= 8526 1
+ 8501 112
+ 8489 8531
+ 8512 127
+ 8508 8533
+ 8508 1
= 8534 8535
= 8533 1
+ 8500 112
+ 5 8538
+ 8511 127
+ 17 8540
= 8541 25
+ 8511 1
+ 8510 1
+ 8509 8544
= 8543 8545
* 512 519
* 112 8547
+ 8548 5
+ 8549 1
+ 8548 8
= 8550 8551
all 8552
spec 23 8490 1207
spec 8553 8491 8554
spec 8546 112 8555
refl 8539
law 8557
subst 8542 8538 8493 8556 8558
+ 8512 1
+ 17 8543
= 8560 8561
+ 112 8
= 159 8563
all 8564
spec 23 5 1207
spec 8565 8500 8566
spec 8562 112 8567
subst 8537 8539 8494 8559 8568
refl 8532
law 8570
subst 8536 8531 8494 8569 8571
+ 8513 1
+ 8508 8560
= 8573 8574
* 17 519
+ 8576 5
+ 8577 1
+ 8576 8
= 8578 8579
all 8580
spec 23 8489 1207
spec 8581 8501 8582
spec 8575 112 8583
subst 8530 8532 8495 8572 8584
refl 8525
law 8586
subst 8529 8524 8495 8585 8587
+ 8514 1
+ 8507 8573
= 8589 8590
* 17 8547
+ 8592 5
+ 8593 1
+ 8592 8
= 8594 8595
all 8596
spec 23 8488 1207
spec 8597 8502 8598
spec 8591 112 8599
subst 8523 8525 8496 8588 8600
refl 8519
law 8602
subst 8522 8518 8496 8601 8603
+ 8515 1
+ 5 8589
= 8605 8606
spec 23 1 1207
spec 22 8503 8608
spec 8607 112 8609
subst 8517 8519 8497 8604 8610
= 8464 7416
= 8463 1
+ 8487 364
+ 51 8614
* 13 8615
+ 5 17
+ 8506 512
+ 51 8618
* 8617 8619
= 8620 1
+ 8488 8489
+ 1 8622
+ 8623 8501
+ 8507 8508
+ 5 8625
+ 8626 8512
= 8627 1
+ 8622 8501
+ 1 8629
+ 8625 8512
+ 5 8631
= 8632 8
+ 8625 1
+ 8507 8535
= 8634 8635
spec 8597 8489 8598
spec 8636 8501 8637
refl 8630
law 8639
subst 8633 8629 8503 8638 8640
+ 8626 1
+ 5 8634
= 8642 8643
spec 22 8622 8608
spec 8644 8501 8645
subst 8628 8630 8504 8641 8646
* 1 8615
* 5 8615
+ 8648 8649
* 5 8619
* 17 8619
+ 8651 8652
= 8653 1
+ 8623 8649
+ 8626 8652
= 8656 8642
= 8652 1
* 5 51
* 5 8614
+ 8659 8660
* 17 51
* 17 8618
+ 8662 8663
= 8664 1
+ 5 8660
+ 17 8663
= 8667 25
+ 8506 1
* 17 8669
+ 8509 70
= 8670 8671
* 112 8
+ 148 238
= 8673 8674
all 8675
spec 74 5 1207
spec 8676 8487 8677
spec 8672 364 8678
refl 8666
law 8680
subst 8668 8660 8500 8679 8681
+ 1 8663
= 8664 8683
spec 53 5 1207
refl 8661
law 8686
subst 8684 8659 5 8685 8687
subst 8665 8666 8501 8682 8688
* 17 216
+ 8662 70
= 8690 8691
spec 8676 51 8677
spec 8692 8614 8693
subst 8658 8661 8501 8689 8694
refl 8655
law 8696
subst 8657 8649 8501 8695 8697
+ 1 8652
= 8653 8699
= 8651 1
* 1 8614
+ 52 8702
* 5 8618
+ 8659 8704
= 8705 1
+ 1 8702
+ 5 8704
= 8708 8
* 5 8669
+ 8507 59
= 8710 8711
spec 74 1 1207
spec 73 8487 8713
spec 8712 364 8714
refl 8707
law 8716
subst 8709 8702 8622 8715 8717
+ 1 8704
= 8705 8719
spec 53 1 1207
refl 8703
law 8722
subst 8720 52 1 8721 8723
subst 8706 8707 8623 8718 8724
* 5 216
+ 8659 59
= 8726 8727
spec 73 51 8713
spec 8728 8614 8729
subst 8701 8703 8623 8725 8730
refl 8650
law 8732
subst 8700 8648 8623 8731 8733
subst 8654 8655 8624 8698 8734
* 8617 1
+ 59 70
= 8736 8737
spec 80 1 1207
spec 79 5 8739
spec 8738 8615 8740
subst 8621 8650 8624 8735 8741
subst 8621 8624 8504 8647 8742
* 13 1236
* 8617 1274
= 8745 8736
= 1274 1
+ 8614 51
+ 8618 51
= 8749 1
+ 51 364
+ 8487 8751
+ 8506 216
+ 51 8669
= 8753 8754
+ 8547 8
+ 8547 1
+ 5 8757
= 8756 8758
all 8759
spec 34 8487 1207
spec 8760 51 8761
spec 8755 364 8762
+ 364 51
+ 8487 8764
+ 512 51
+ 8506 8766
= 8767 8669
+ 1 512
= 6017 8769
spec 15 364 1207
spec 8770 51 8771
refl 8765
law 8773
subst 8768 8764 8751 8772 8774
+ 8618 1
+ 8506 6017
= 8776 8777
+ 8547 5
+ 8779 1
= 8780 8756
all 8781
spec 23 8487 1207
spec 8782 364 8783
spec 8778 51 8784
subst 8750 8765 8752 8775 8785
subst 8750 8752 8615 8763 8786
s 8614
= 1 8749
+ 8614 0
s 8790
+ 8618 0
s 8792
= 8793 193
add0 8614
law 8795
refl 8791
law 8797
subst 8794 8790 8614 8796 8798
addS 8614 0
law 8800
subst 8750 8791 8788 8799 8801
refl 8748
law 8803
subst 8789 8748 8788 8802 8804
= 1274 193
= 1273 1
+ 51 127
* 8808 364
* 8751 512
= 8810 1
+ 364 8487
spec 8770 8487 8771
+ 1954 8487
+ 916 8506
+ 1 8506
= 8815 8816
spec 56 364 1207
refl 8814
law 8819
subst 8817 1954 364 8818 8820
* 8751 1
+ 55 5148
= 8822 8823
+ 51 5
* 8825 1
+ 55 59
= 8826 8827
all 8828
spec 80 51 1207
spec 8829 127 8830
spec 8824 364 8831
subst 8811 8814 8812 8821 8832
subst 8811 8812 8614 8813 8833
* 1 512
= 1273 8835
= 563 1
+ 127 51
= 761 7419
spec 15 127 1207
spec 8839 51 8840
= 1 8764
= 8764 1
+ 127 0
s 8844
+ 364 0
s 8846
= 8847 193
add0 127
law 8849
refl 8845
law 8851
subst 8848 8844 127 8850 8852
addS 127 0
law 8854
subst 8843 8845 561 8853 8855
refl 8838
law 8857
subst 8842 8838 561 8856 8858
subst 8837 8838 8808 8841 8859
refl 1235
law 8861
subst 8836 561 8808 8860 8862
subst 8807 8809 8614 8834 8863
refl 1236
law 8865
subst 8806 1235 8614 8864 8866
subst 8747 8788 8748 8805 8867
subst 8747 8748 8615 8787 8868
refl 8744
law 8870
subst 8746 1236 8615 8869 8871
= 8463 1279
spec 7991 1 7992
refl 8459
law 8875
subst 8873 8 13 8874 8876
subst 8613 8744 8616 8872 8877
subst 8613 8616 8504 8743 8878
refl 8460
law 8880
subst 8612 8459 8504 8879 8881
subst 8499 8505 8497 8611 8882
subst 8498 8460 8497 8883 8881
+ 8494 8623
+ 8510 127
+ 8509 8886
+ 17 8887
+ 8888 8626
= 8889 1
+ 8489 8493
+ 8488 8891
+ 1 8892
+ 5 8893
+ 8508 8887
+ 8507 8895
+ 5 8896
+ 17 8897
= 8898 1
+ 5 8892
+ 1 8900
+ 17 8896
+ 5 8902
= 8903 8
= 8902 1
+ 5 8891
+ 8488 8906
+ 17 8895
+ 8507 8908
= 8909 8528
+ 17 8535
+ 8508 25
= 8911 8912
+ 5 113
= 8563 8914
all 8915
spec 34 5 1207
spec 8916 8489 8917
spec 8913 8493 8918
refl 8907
law 8920
subst 8910 8906 8495 8919 8921
+ 17 8528
+ 8507 25
= 8923 8924
spec 8916 8488 8917
spec 8925 8891 8926
subst 8905 8907 8496 8922 8927
refl 8901
law 8929
subst 8904 8900 8496 8928 8930
spec 8916 1 8917
spec 32 8892 8932
subst 8899 8901 8497 8931 8933
+ 8493 8623
+ 5 8935
+ 8887 8626
+ 17 8937
= 8938 25
= 8937 1
+ 8489 8492
+ 8488 8941
+ 1 8942
+ 8490 8943
+ 8508 8886
+ 8507 8945
+ 5 8946
+ 8509 8947
= 8948 1
+ 8490 8942
+ 1 8950
+ 8509 8946
+ 5 8952
= 8953 8
= 8952 1
+ 8490 8941
+ 8488 8956
+ 8509 8945
+ 8507 8958
= 8959 8528
+ 8509 8535
+ 8509 1
+ 8508 8962
= 8961 8963
+ 8548 1
+ 5 8965
= 8551 8966
all 8967
spec 34 8490 1207
spec 8968 8489 8969
spec 8964 8492 8970
refl 8957
law 8972
subst 8960 8956 8891 8971 8973
+ 8509 8528
+ 8507 8962
= 8975 8976
spec 8968 8488 8969
spec 8977 8941 8978
subst 8955 8957 8892 8974 8979
refl 8951
law 8981
subst 8954 8950 8892 8980 8982
+ 8509 8
+ 5 8962
= 8984 8985
spec 8968 1 8969
spec 8986 8942 8987
subst 8949 8951 8893 8983 8988
+ 8492 8623
+ 8490 8990
+ 8886 8626
+ 8509 8992
= 8993 8962
= 8992 1
+ 8489 112
+ 8488 8996
+ 1 8997
+ 8491 8998
+ 8508 127
+ 8507 9000
+ 5 9001
+ 8510 9002
= 9003 1
+ 8491 8997
+ 1 9005
+ 8510 9001
+ 5 9007
= 9008 8
= 9007 1
+ 8491 8996
+ 8488 9011
+ 8510 9000
+ 8507 9013
= 9014 8528
+ 8510 8535
+ 8508 8544
= 9016 9017
* 112 519
+ 9019 8
+ 9019 1
+ 5 9021
= 9020 9022
all 9023
spec 34 8491 1207
spec 9024 8489 9025
spec 9018 112 9026
refl 9012
law 9028
subst 9015 9011 8941 9027 9029
+ 8510 8528
+ 8507 8544
= 9031 9032
spec 9024 8488 9025
spec 9033 8996 9034
subst 9010 9012 8942 9030 9035
refl 9006
law 9037
subst 9009 9005 8942 9036 9038
+ 8510 8
+ 5 8544
= 9040 9041
spec 9024 1 9025
spec 9042 8997 9043
subst 9004 9006 8943 9039 9044
+ 112 8623
+ 8491 9046
+ 127 8626
+ 8510 9048
= 9049 8544
= 9048 1
+ 112 8622
+ 1 9052
+ 127 8625
+ 5 9054
= 9055 8
= 9054 1
+ 112 8489
+ 8488 9058
+ 127 8508
+ 8507 9060
= 9061 8528
= 128 7416
spec 15 112 1207
spec 9063 8489 9064
refl 9059
law 9066
subst 9062 9058 8996 9065 9067
+ 127 8528
+ 8507 128
= 9069 9070
+ 364 8
+ 5 761
= 9072 9073
all 9074
spec 34 112 1207
spec 9075 8488 9076
spec 9071 8489 9077
subst 9057 9059 8997 9068 9078
refl 9053
law 9080
subst 9056 9052 8997 9079 9081
+ 127 8
+ 5 128
= 9083 9084
spec 9075 1 9076
spec 9085 8622 9086
subst 9051 9053 8998 9082 9087
refl 9047
law 9089
subst 9050 9046 8998 9088 9090
+ 8886 1
+ 8510 128
= 9092 9093
+ 9019 5
+ 9095 1
= 9096 9020
all 9097
spec 23 8491 1207
spec 9098 112 9099
spec 9094 8623 9100
subst 8995 9047 8999 9091 9101
subst 8995 8999 8943 9045 9102
refl 8991
law 9104
subst 8994 8990 8943 9103 9105
+ 8887 1
+ 8509 9092
= 9107 9108
spec 8553 8492 8554
spec 9109 8623 9110
subst 8940 8991 8944 9106 9111
subst 8940 8944 8893 8989 9112
refl 8936
law 9114
subst 8939 8935 8893 9113 9115
+ 8888 1
+ 17 9107
= 9117 9118
spec 8565 8493 8566
spec 9119 8623 9120
subst 8890 8936 8894 9116 9121
subst 8890 8894 8497 8934 9122
+ 8494 7258
+ 8888 8477
= 9125 9117
= 8477 1
* 8615 1
* 8619 5
= 9129 1
* 8614 1
+ 55 9131
* 51 5
* 8618 5
+ 9133 9134
= 9135 1
+ 1 9131
+ 5 9134
= 9138 8
= 9134 1
* 8487 1
+ 9141 5148
* 8506 5
* 512 5
+ 9143 9144
= 9145 1
+ 8488 5148
+ 8507 9144
= 9148 8528
* 512 1
= 9150 8835
spec 66 364 1207
spec 9151 1 9152
refl 9147
law 9154
subst 9149 5148 8489 9153 9155
+ 1 9144
= 9145 9157
= 9143 1
* 127 8489
* 364 8508
= 9161 1
* 5279 364
* 8491 1
* 5 5148
= 9164 9165
spec 86 1 1207
spec 85 127 9167
spec 9166 364 9168
* 127 1
* 9170 364
* 364 5
* 9172 512
= 9173 8835
= 5148 8489
spec 66 127 1207
spec 9175 1 9176
refl 9171
law 9178
subst 9174 9170 5279 9177 9179
= 1 9173
* 9172 1
* 364 59
= 9182 9183
* 9144 1
* 512 59
= 9185 9186
all 9187
spec 86 127 1207
spec 9188 1 9189
spec 9184 364 9190
subst 9181 9171 9160 9191 9179
subst 9162 9171 9163 9180 9192
subst 9162 9163 8488 9169 9193
* 127 5148
* 364 9144
= 9196 5148
refl 9195
law 9198
subst 9197 5148 8489 9153 9199
* 8506 1
* 364 9150
= 9201 9202
spec 9188 364 9189
spec 9203 1 9204
subst 9159 9195 9160 9200 9205
subst 9159 9160 8488 9194 9206
refl 9142
law 9208
subst 9158 9141 8488 9207 9209
subst 9146 9147 8622 9156 9210
* 8618 1
+ 9201 9150
= 9212 9213
* 8779 1
* 8547 1
+ 9216 59
= 9215 9217
all 9218
spec 80 8487 1207
spec 9219 364 9220
spec 9214 1 9221
subst 9140 9142 8622 9211 9222
refl 9137
law 9224
subst 9139 9131 8622 9223 9225
+ 1 9134
= 9135 9227
spec 56 1 1207
refl 9132
law 9230
subst 9228 55 1 9229 9231
subst 9136 9137 8623 9226 9232
* 8619 1
+ 55 9212
= 9234 9235
spec 8829 8614 8830
spec 9236 1 9237
subst 9130 9132 8623 9233 9238
= 8477 64
subst 9240 1236 8615 8869 8480
subst 9127 9128 8623 9239 9241
refl 9124
law 9243
subst 9126 7258 8623 9242 9244
+ 1 8477
= 8485 9246
= 8473 1
= 8473 7416
= 8472 1
= 8472 70
refl 8466
law 9252
subst 9251 1236 8615 8869 9253
subst 9250 8649 8501 8695 9254
refl 8467
law 9256
subst 9249 8466 8501 9255 9257
subst 9248 8531 8494 8569 9258
+ 8467 7258
refl 9260
law 9261
subst 9247 8467 8494 9259 9262
subst 8486 9124 8885 9245 9263
subst 8486 8885 8497 9123 9264
subst 8486 8497 8460 8884 9265
subst 8475 7258 17 8484 9266
subst 8465 8467 512 8471 9267
mp 8461 8462 9268
intro 9269
mp 8458 1207 9270
intro 9271
gen 9272
mp 8452 1207 9273
intro 9274
dne 9275
mp 8449 1207 9276
intro 9277
gen 9278
mp 465 8444 9279
intro 9280
dne 9281
mp 479 8438 9282
intro 9283
intro 9284
intro 9285
gen 9286
gen 9287
gen 9288
gen 9289
gen 9290
mp 489 8431 9291
intro 9292
+ 4601 17
* 666 9294
+ 112 9295
= 9296 1
* 5 112
* 1 9298
* 17 112
* 1 9300
* 112 112
* 17 9302
* 1 9303
+ 17 9300
+ 5 9305
+ 9304 9306
+ 9301 9307
+ 9299 9308
+ 64 9309
* 5 9294
+ 9311 112
* 9312 561
+ 9313 17
= 1 9314
= 9314 1
+ 9304 9305
+ 9301 9317
+ 9299 9318
+ 64 9319
+ 9320 5
* 5 17
* 17 127
* 5 9323
* 112 127
* 5 9325
* 127 127
* 112 9327
* 5 9328
+ 112 9325
+ 9329 9330
+ 9326 9331
+ 9324 9332
+ 9322 9333
+ 9334 17
= 9335 1
+ 9319 5
+ 64 9337
+ 9333 17
+ 9322 9339
+ 9322 1
= 9340 9341
= 9339 1
+ 9318 5
+ 9299 9344
+ 9332 17
+ 9324 9346
+ 9324 1
= 9347 9348
= 9346 1
+ 9317 5
+ 9301 9351
+ 9331 17
+ 9326 9353
+ 9326 1
= 9354 9355
= 9353 1
+ 9305 5
+ 9304 9358
+ 9330 17
+ 9329 9360
+ 9329 1
= 9361 9362
= 9360 1
+ 5 9300
+ 17 9365
+ 112 25
+ 17 113
= 9367 9368
all 9085
spec 34 17 1207
spec 9370 5 9371
spec 9369 9300 9372
+ 9300 5
+ 17 9374
+ 9325 17
+ 112 9376
= 9377 113
+ 9325 1
+ 1 9325
= 9379 9380
spec 15 9300 1207
spec 9381 5 9382
refl 9375
law 9384
subst 9378 9374 9365 9383 9385
+ 9330 1
+ 112 9379
= 9387 9388
+ 6108 1
= 9390 9083
all 9391
spec 23 17 1207
spec 9392 9300 9393
spec 9389 5 9394
subst 9364 9375 9366 9386 9395
subst 9364 9366 9306 9373 9396
refl 9359
law 9398
subst 9363 9358 9306 9397 9399
+ 9331 1
+ 9329 9387
= 9401 9402
* 364 364
* 127 9404
* 17 9405
+ 9406 5
+ 9407 1
+ 9406 8
= 9408 9409
all 9410
spec 23 9304 1207
spec 9411 9305 9412
spec 9403 5 9413
subst 9357 9359 9307 9400 9414
refl 9352
law 9416
subst 9356 9351 9307 9415 9417
+ 9332 1
+ 9326 9401
= 9419 9420
* 17 8487
+ 9422 5
+ 9423 1
+ 9422 8
= 9424 9425
all 9426
spec 23 9301 1207
spec 9427 9317 9428
spec 9421 5 9429
subst 9350 9352 9308 9418 9430
refl 9345
law 9432
subst 9349 9344 9308 9431 9433
+ 9333 1
+ 9324 9419
= 9435 9436
* 112 364
* 17 9438
+ 9439 5
+ 9440 1
+ 9439 8
= 9441 9442
all 9443
spec 23 9299 1207
spec 9444 9318 9445
spec 9437 5 9446
subst 9343 9345 9309 9434 9447
refl 9338
law 9449
subst 9342 9337 9309 9448 9450
+ 9334 1
+ 9322 9435
= 9452 9453
+ 9374 1
+ 9300 8
= 9455 9456
all 9457
spec 23 64 1207
spec 9458 9319 9459
spec 9454 5 9460
subst 9336 9338 9310 9451 9461
= 9314 42
= 9313 1
+ 9301 17
+ 64 9465
+ 51 112
* 9466 9467
+ 9326 112
+ 9322 9469
* 9470 8808
= 9471 1
+ 64 9299
+ 9473 9318
+ 9322 9324
+ 9475 1
+ 9322 9348
= 9476 9477
spec 9458 9299 9459
spec 9478 9318 9479
* 64 9467
* 9465 9467
+ 9481 9482
* 9322 8808
* 9469 8808
+ 9484 9485
= 9486 1
+ 9473 9482
+ 9475 9485
= 9489 9476
= 9485 1
+ 9301 9304
+ 9492 9305
+ 9326 9329
+ 9494 1
+ 9326 9362
= 9495 9496
spec 9427 9304 9428
spec 9497 9305 9498
* 9301 9467
* 17 9467
+ 9500 9501
* 9326 8808
* 112 8808
+ 9503 9504
= 9505 1
+ 9492 9501
+ 9494 9504
= 9508 9495
= 9504 1
+ 8662 9300
* 112 51
+ 9512 9325
= 9513 9380
spec 53 17 1207
refl 9511
law 9516
subst 9514 8662 17 9515 9517
* 112 216
+ 9512 238
= 9519 9520
* 127 8
* 127 5
+ 9523 9170
= 9522 9524
all 9525
spec 74 17 1207
spec 9526 51 9527
spec 9521 112 9528
subst 9510 9511 9305 9518 9529
refl 9507
law 9531
subst 9509 9501 9305 9530 9532
+ 1 9504
= 9505 9534
= 9503 1
* 9301 51
* 9301 112
+ 9537 9538
* 9326 51
* 9326 127
+ 9540 9541
= 9542 1
+ 9301 9538
+ 9326 9541
= 9545 9355
= 9541 1
* 9300 112
* 1 9548
* 9325 127
* 5 9550
= 9551 59
* 9325 1
* 112 9170
= 9553 9554
* 9523 1
* 127 59
= 9556 9557
all 9558
spec 86 17 1207
spec 9559 112 9560
spec 9555 112 9561
refl 9549
law 9563
subst 9552 9548 9303 9562 9564
* 9326 1
* 5 9553
= 9566 9567
spec 85 9300 9167
spec 9568 112 9569
subst 9547 9549 9304 9565 9570
refl 9544
law 9572
subst 9546 9538 9304 9571 9573
+ 1 9541
= 9542 9575
spec 53 9301 1207
refl 9539
law 9578
subst 9576 9537 9301 9577 9579
subst 9543 9544 9492 9574 9580
* 9326 216
+ 9540 9566
= 9582 9583
* 9422 8
* 9422 5
* 9422 1
+ 9586 9587
= 9585 9588
all 9589
spec 74 9301 1207
spec 9590 51 9591
spec 9584 112 9592
subst 9536 9539 9492 9581 9593
refl 9502
law 9595
subst 9535 9500 9492 9594 9596
subst 9506 9507 9493 9533 9597
* 9469 1
+ 9566 238
= 9599 9600
* 9423 1
+ 9587 59
= 9602 9603
all 9604
spec 80 9301 1207
spec 9605 17 9606
spec 9601 9467 9607
subst 9491 9502 9493 9598 9608
subst 9491 9493 9318 9499 9609
refl 9488
law 9611
subst 9490 9482 9318 9610 9612
+ 1 9485
= 9486 9614
= 9484 1
* 64 51
* 64 112
+ 9617 9618
* 9322 51
* 9322 127
+ 9620 9621
= 9622 1
+ 64 9618
+ 9322 9621
= 9625 9341
* 9322 1
* 5 70
= 9627 9628
spec 85 5 9167
spec 9629 112 9630
refl 9624
law 9632
subst 9626 9618 9299 9631 9633
+ 1 9621
= 9622 9635
spec 53 64 1207
refl 9619
law 9638
subst 9636 9617 64 9637 9639
subst 9623 9624 9473 9634 9640
* 9322 216
+ 9620 9627
= 9642 9643
* 9300 8
* 9300 5
* 9300 1
+ 9646 9647
= 9645 9648
all 9649
spec 74 64 1207
spec 9650 51 9651
spec 9644 112 9652
subst 9616 9619 9473 9641 9653
refl 9483
law 9655
subst 9615 9481 9473 9654 9656
subst 9487 9488 9474 9613 9657
* 9470 1
+ 9627 9599
= 9659 9660
* 9374 1
+ 9647 59
= 9662 9663
all 9664
spec 80 64 1207
spec 9665 9465 9666
spec 9661 9467 9667
subst 9472 9483 9474 9658 9668
subst 9472 9474 9320 9480 9669
* 9466 283
* 9470 561
= 9672 9659
= 561 1
+ 112 51
spec 9063 51 9064
= 1 8838
= 8838 1
+ 112 0
s 9679
= 8845 193
add0 112
law 9682
refl 9680
law 9684
subst 9681 9679 112 9683 9685
addS 112 0
law 9687
subst 9678 9680 283 9686 9688
refl 9675
law 9690
subst 9677 9675 283 9689 9691
subst 9674 9675 9467 9676 9692
refl 9671
law 9694
subst 9673 283 9467 9693 9695
* 1 561
= 9313 9697
= 9312 1
+ 64 9301
+ 9700 17
+ 9322 9326
+ 9702 1
+ 9322 9355
= 9703 9704
spec 9458 9301 9459
spec 9705 17 9706
= 9312 6317
= 9311 1
* 1 9365
* 5 25
+ 9322 59
= 9711 9712
spec 73 5 8713
spec 9713 9300 9714
= 9311 59
= 9294 1
= 9294 42
= 9170 5279
spec 66 112 1207
spec 9719 17 9720
refl 445
law 9722
subst 9718 348 9300 9721 9723
subst 9717 9374 9365 9383 9724
refl 448
law 9726
subst 9716 445 9365 9725 9727
subst 9709 9710 9700 9715 9728
refl 449
law 9730
subst 9708 448 9700 9729 9731
subst 9699 9701 9466 9707 9732
refl 450
law 9734
subst 9698 449 9466 9733 9735
subst 9464 9671 9468 9696 9736
subst 9464 9468 9320 9670 9737
refl 451
law 9739
subst 9463 450 9320 9738 9740
subst 9316 9321 9310 9462 9741
subst 9315 451 9310 9742 9740
+ 9304 9365
+ 9301 9744
+ 9299 9745
+ 64 9746
+ 17 9747
+ 17 9325
+ 9329 9749
+ 9326 9750
+ 9324 9751
+ 9322 9752
+ 112 9753
= 9754 1
+ 17 9746
+ 64 9756
+ 112 9752
+ 9322 9758
= 9759 9341
= 9758 1
+ 17 9745
+ 9299 9762
+ 112 9751
+ 9324 9764
= 9765 9348
= 9764 1
+ 17 9744
+ 9301 9768
+ 112 9750
+ 9326 9770
= 9771 9355
= 9770 1
+ 9304 9366
+ 112 9749
+ 9329 9775
= 9776 9362
refl 9774
law 9778
subst 9777 9366 9306 9373 9779
+ 112 9362
+ 9329 113
= 9781 9782
spec 9370 9304 9371
spec 9783 9365 9784
subst 9773 9774 9307 9780 9785
refl 9769
law 9787
subst 9772 9768 9307 9786 9788
+ 112 9355
+ 9326 113
= 9790 9791
spec 9370 9301 9371
spec 9792 9744 9793
subst 9767 9769 9308 9789 9794
refl 9763
law 9796
subst 9766 9762 9308 9795 9797
+ 112 9348
+ 9324 113
= 9799 9800
spec 9370 9299 9371
spec 9801 9745 9802
subst 9761 9763 9309 9798 9803
refl 9757
law 9805
subst 9760 9756 9309 9804 9806
+ 112 9341
+ 9322 113
= 9808 9809
spec 9370 64 9371
spec 9810 9746 9811
subst 9755 9757 9310 9807 9812
= 9296 113
= 9295 1
* 1 112
+ 1 9816
+ 51 9817
* 9818 9365
* 5 127
+ 5 9820
+ 51 9821
* 9822 9749
= 9823 1
+ 9299 9492
+ 64 9825
+ 9365 9826
+ 9324 9494
+ 9322 9828
+ 9749 9829
= 9830 1
+ 9304 9300
+ 9301 9832
+ 9299 9833
+ 64 9834
+ 5 9835
+ 9329 9325
+ 9326 9837
+ 9324 9838
+ 9322 9839
+ 17 9840
= 9841 1
+ 5 9834
+ 64 9843
+ 17 9839
+ 9322 9845
= 9846 9341
= 9845 1
+ 5 9833
+ 9299 9849
+ 17 9838
+ 9324 9851
= 9852 9348
= 9851 1
+ 5 9832
+ 9301 9855
+ 17 9837
+ 9326 9857
= 9858 9355
+ 17 9362
+ 9329 25
= 9860 9861
spec 8916 9304 8917
spec 9862 9300 9863
refl 9856
law 9865
subst 9859 9855 9744 9864 9866
+ 17 9355
+ 9326 25
= 9868 9869
spec 8916 9301 8917
spec 9870 9832 9871
subst 9854 9856 9745 9867 9872
refl 9850
law 9874
subst 9853 9849 9745 9873 9875
+ 17 9348
+ 9324 25
= 9877 9878
spec 8916 9299 8917
spec 9879 9833 9880
subst 9848 9850 9746 9876 9881
refl 9844
law 9883
subst 9847 9843 9746 9882 9884
+ 17 9341
+ 9322 25
= 9886 9887
spec 8916 64 8917
spec 9888 9834 9889
subst 9842 9844 9747 9885 9890
+ 9300 9826
+ 5 9892
+ 9325 9829
+ 17 9894
= 9895 25
= 9894 1
+ 9300 9825
+ 64 9898
+ 9325 9828
+ 9322 9900
= 9901 9341
= 9900 1
+ 9300 9492
+ 9299 9904
+ 9325 9494
+ 9324 9906
= 9907 9348
= 9906 1
+ 9300 9304
+ 9301 9910
+ 9325 9329
+ 9326 9912
= 9913 9355
spec 9381 9304 9382
refl 9911
law 9916
subst 9914 9910 9832 9915 9917
+ 9325 9355
+ 9326 9379
= 9919 9920
+ 8487 8
+ 8487 1
+ 5 9923
= 9922 9924
all 9925
spec 34 9300 1207
spec 9926 9301 9927
spec 9921 9304 9928
subst 9909 9911 9833 9918 9929
refl 9905
law 9931
subst 9908 9904 9833 9930 9932
+ 9325 9348
+ 9324 9379
= 9934 9935
spec 9926 9299 9927
spec 9936 9492 9937
subst 9903 9905 9834 9933 9938
refl 9899
law 9940
subst 9902 9898 9834 9939 9941
+ 9325 9341
+ 9322 9379
= 9943 9944
spec 9926 64 9927
spec 9945 9825 9946
subst 9897 9899 9835 9942 9947
refl 9893
law 9949
subst 9896 9892 9835 9948 9950
+ 9749 1
+ 17 9379
= 9952 9953
spec 8565 9300 8566
spec 9954 9826 9955
subst 9831 9893 9836 9951 9956
subst 9831 9836 9747 9891 9957
* 51 9365
* 9817 9365
+ 9959 9960
* 51 9749
* 9821 9749
+ 9962 9963
= 9964 1
+ 9365 9960
+ 9749 9963
= 9967 9952
= 9963 1
+ 9299 9304
+ 9700 9970
+ 9324 9329
+ 9702 9972
= 9973 1
+ 9301 9970
+ 64 9975
+ 9326 9972
+ 9322 9977
= 9978 9341
+ 9326 9348
+ 9324 9355
= 9980 9981
+ 9422 1
+ 5 9983
= 9425 9984
all 9985
spec 34 9301 1207
spec 9986 9299 9987
spec 9982 9304 9988
refl 9976
law 9990
subst 9979 9975 9825 9989 9991
spec 9705 9970 9706
subst 9974 9976 9826 9992 9993
* 9816 9365
+ 9710 9995
* 5 9749
* 9820 9749
+ 9997 9998
= 9999 1
+ 9700 9995
+ 9702 9998
= 10002 9703
= 9998 1
* 9816 5
* 9816 9300
+ 10005 10006
* 9820 17
* 9820 9325
+ 10008 10009
= 10010 1
+ 9299 10006
+ 9324 10009
= 10013 9348
= 10009 1
* 112 9300
* 1 10016
* 127 9325
* 5 10018
= 10019 59
= 10018 1
* 348 112
* 4601 127
= 10023 5279
refl 10022
law 10025
subst 10024 348 9300 9721 10026
= 1 10023
* 4601 1
* 127 238
= 10029 10030
all 9184
spec 86 112 1207
spec 10032 17 10033
spec 10031 112 10034
subst 10028 10022 10016 10035 10026
subst 10021 10022 9548 10027 10036
subst 10021 9548 9303 9562 10037
refl 10017
law 10039
subst 10020 10016 9303 10038 10040
* 9820 1
* 5 9170
= 10042 10043
spec 85 112 9167
spec 10044 9300 10045
subst 10015 10017 9304 10041 10046
refl 10012
law 10048
subst 10014 10006 9304 10047 10049
+ 1 10009
= 10010 10051
= 10008 1
* 1 148
* 5 146
= 10055 59
spec 9719 5 9720
refl 10054
law 10058
subst 10056 148 9298 10057 10059
spec 10044 5 10045
subst 10053 10054 9299 10060 10061
refl 10007
law 10063
subst 10052 10005 9299 10062 10064
subst 10011 10012 9970 10050 10065
* 9820 25
+ 10008 10042
= 10067 10068
* 17 364
* 10070 8
* 10070 5
* 10070 1
+ 10072 10073
= 10071 10074
all 10075
spec 74 9816 1207
spec 10076 5 10077
spec 10069 9300 10078
subst 10004 10007 9970 10066 10079
refl 10001
law 10081
subst 10003 9995 9970 10080 10082
+ 1 9998
= 9999 10084
refl 9996
law 10086
subst 10085 9710 9700 9715 10087
subst 10000 10001 9971 10083 10088
* 9821 1
+ 59 10042
= 10090 10091
spec 79 9816 8739
spec 10092 9365 10093
subst 9969 9996 9971 10089 10094
subst 9969 9971 9826 9994 10095
refl 9966
law 10097
subst 9968 9960 9826 10096 10098
+ 1 9963
= 9964 10100
= 9962 1
* 51 9300
+ 9133 10103
* 51 9325
+ 1025 10105
= 10106 1
+ 5 10103
+ 17 10105
= 10109 25
spec 56 9300 1207
refl 10108
law 10112
subst 10110 10103 9300 10111 10113
+ 1 10105
= 10106 10115
spec 56 5 1207
refl 10104
law 10118
subst 10116 9133 5 10117 10119
subst 10107 10108 9365 10114 10120
* 51 25
+ 1025 55
= 10122 10123
* 51 8
+ 9133 55
= 10125 10126
all 10127
spec 74 51 1207
spec 10128 5 10129
spec 10124 9300 10130
subst 10102 10104 9365 10121 10131
refl 9961
law 10133
subst 10101 9959 9365 10132 10134
subst 9965 9966 9827 10099 10135
* 9822 1
+ 55 10090
= 10137 10138
spec 8829 9817 8830
spec 10139 9365 10140
subst 9824 9961 9827 10136 10141
subst 9824 9827 9747 9958 10142
* 9818 445
* 9822 9294
= 10145 10137
refl 10144
law 10147
subst 10146 445 9365 9725 10148
* 1 9294
= 9295 10150
= 666 1
+ 9817 51
+ 9821 51
= 10154 1
+ 51 9816
+ 1 10156
+ 5 216
+ 51 8
= 10158 10159
spec 34 1 1207
spec 33 51 10161
spec 10160 9816 10162
+ 9816 51
+ 1 10164
+ 9820 51
+ 5 10166
= 10167 8
+ 9820 1
+ 1 9820
= 10169 10170
spec 15 9816 1207
spec 10171 51 10172
refl 10165
law 10174
subst 10168 10164 10156 10173 10175
+ 9821 1
+ 5 10169
= 10177 10178
spec 22 9816 8608
spec 10179 51 10180
subst 10155 10165 10157 10176 10181
subst 10155 10157 9818 10163 10182
s 9817
= 1 10154
+ 9817 0
s 10186
+ 9821 0
s 10188
= 10189 193
add0 9817
law 10191
refl 10187
law 10193
subst 10190 10186 9817 10192 10194
addS 9817 0
law 10196
subst 10155 10187 10184 10195 10197
refl 10153
law 10199
subst 10185 10153 10184 10198 10200
= 666 193
= 568 1
* 9467 1
* 8808 5
= 10205 1
+ 55 238
+ 9133 9523
= 10208 1
+ 1 238
+ 5 9523
= 10211 8
spec 9719 1 9720
refl 10210
law 10214
subst 10212 238 9816 10213 10215
+ 1 9523
= 10208 10217
refl 10207
law 10219
subst 10218 55 1 9229 10220
subst 10209 10210 9817 10216 10221
* 8808 1
+ 55 9170
= 10223 10224
spec 8829 112 8830
spec 10225 1 10226
subst 10206 10207 9817 10222 10227
= 568 64
refl 288
law 10230
subst 10229 283 9467 9693 10231
subst 10203 10204 9817 10228 10232
refl 444
law 10234
subst 10202 288 9817 10233 10235
subst 10152 10184 10153 10201 10236
subst 10152 10153 9818 10183 10237
refl 446
law 10239
subst 10151 444 9818 10238 10240
subst 9815 10144 9819 10149 10241
subst 9815 9819 9747 10143 10242
refl 447
law 10244
subst 9814 446 9747 10243 10245
subst 9297 9748 9310 9813 10246
subst 9297 9310 451 9743 10247
gen 10248
gen 10249
gen 10250
gen 10251
mp 456 9293 10252
intro 10253
imp 423 8018
all 10255
imp 10256 89
all 10257
imp 10258 89
imp 204 10259
all 10260
spec 10260 1 1207
spec 92 1 1207
mp 92 10262 10263
intro 10264
imp 287 8018
all 10266
imp 10267 89
all 10268
imp 10269 89
imp 379 10270
imp 10260 10271
all 10272
imp 1425 434
all 10274
imp 10275 89
all 10276
imp 10277 89
imp 97 10278
ind 10260
* 6 112
s 10281
* 10282 1
* 303 0
s 10284
= 10283 10285
imp 10286 89
all 10287
imp 10288 89
imp 1425 10289
all 10290
spec 10276 0 1207
mp 10291 10292 1457
intro 10293
intro 10294
mp 10279 10280 10295
spec 7217 5 7218
mp 102 10297 7220
mp 379 10298 1207
mp 204 1207 10299
* 1274 17
s 10301
= 8028 10302
imp 10303 89
all 10304
imp 10305 89
imp 4239 10306
all 10307
imp 10308 89
all 10309
imp 10310 89
* 384 5
= 10312 8235
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
* 514 5
= 10319 8246
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 1024 10326
imp 1219 10327
imp 6696 10328
imp 6689 10329
imp 6203 6743
imp 229 10331
all 10332
* 685 5
s 8278
= 10334 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 379 10342
imp 6829 10343
imp 10333 10344
imp 6739 10345
all 10346
= 216 519
imp 10348 89
all 10349
imp 10350 89
= 59 690
imp 10352 89
all 10353
imp 10354 89
imp 363 10355
imp 229 10356
all 10357
* 5977 5
* 1347 1
s 10360
= 10359 10361
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 379 10368
imp 375 10369
imp 10358 10370
imp 10351 10371
all 10372
all 10373
spec 400 112 1207
spec 10374 17 10375
spec 10347 17 10376
spec 10330 5 10377
mp 359 10378 1207
mp 371 10379 1207
mp 1215 10380 4144
mp 4116 10381 1207
= 7 563
imp 10383 89
all 10384
imp 10385 89
* 8367 17
s 10387
= 8399 10388
imp 10389 89
all 10390
imp 10391 89
imp 10386 10392
all 10393
imp 10394 89
all 10395
imp 10396 89
= 7 1895
imp 10398 89
all 10399
imp 10400 89
* 6985 1
* 7016 17
s 10403
= 10402 10404
imp 10405 89
all 10406
imp 10407 89
imp 10401 10408
all 10409
imp 10410 89
all 10411
imp 10412 89
* 127 10388
+ 10414 17
* 8367 10415
s 10416
= 8399 10417
imp 10418 89
all 10419
imp 10420 89
imp 10386 10421
all 10422
* 17 8235
+ 10424 1
spec 10411 10425 1207
* 5977 1
= 10427 5
imp 10428 89
all 10429
imp 10430 89
s 8477
* 8077 10432
* 112 10432
+ 10434 5
* 1274 10435
s 10436
= 1 10417
* 8367 1
s 10439
* 127 10440
+ 10441 1
* 8367 10442
s 10443
* 8369 10440
= 10444 10445
* 7016 1
s 10447
* 5 10448
+ 10449 1
* 7016 10450
s 10451
* 7016 5
s 10453
* 10454 10448
= 10452 10455
all 10456
spec 411 1274 1207
spec 10457 112 10458
spec 10446 5 10459
refl 10437
law 10461
subst 10438 10437 10433 10460 10462
imp 5151 89
* 8369 10388
= 8399 10465
imp 10466 89
all 10467
imp 10468 89
* 7016 364
s 10470
= 10427 10471
imp 10472 89
all 10473
imp 10474 89
* 10471 5
= 10427 10476
imp 10477 89
all 10478
imp 10479 89
imp 10475 10480
= 8326 17
imp 10482 89
all 10483
imp 10484 89
= 8326 69
imp 10486 89
all 10487
imp 10488 89
imp 10485 10489
all 10490
* 193 512
s 10492
spec 249 10493 1207
spec 10491 8077 10494
spec 10481 10432 10495
= 7 364
imp 10497 89
all 10498
imp 10499 89
= 10402 10471
imp 10501 89
all 10502
imp 10503 89
imp 8396 10504
spec 10505 1 1207
spec 209 127 7965
spec 252 1 1207
spec 251 127 10508
mp 10386 10509 1207
mp 6013 10507 10510
mp 10464 10511 1207
mp 10500 10506 10512
mp 8403 10496 10513
mp 10469 1207 10514
intro 10515
* 7016 112
s 10517
* 10471 10518
= 10402 10519
imp 10520 89
all 10521
imp 10522 89
subst 7434 1 127 1207 7557
* 1895 690
s 10525
* 10526 1
= 10527 5
imp 10528 89
all 10529
imp 10530 89
* 10432 8077
= 1 10465
* 8369 1
* 1 8369
= 10534 10535
spec 66 8077 1207
spec 10536 10432 10537
refl 10433
law 10539
subst 10533 10433 10532 10538 10540
* 1046 1
= 10542 10388
imp 10543 89
all 10544
imp 10545 89
= 10527 10518
imp 10547 89
all 10548
imp 10549 89
* 10518 5
= 10527 10551
imp 10552 89
all 10553
imp 10554 89
imp 10550 10555
* 1643 874
s 10557
* 10558 1
= 10559 17
imp 10560 89
all 10561
imp 10562 89
= 10559 69
imp 10564 89
all 10565
imp 10566 89
imp 10563 10567
all 10568
* 561 512
s 10570
spec 249 10571 1207
spec 10569 10432 10572
spec 10556 8077 10573
* 10571 17
= 10575 10432
spec 10544 17 1207
mp 10576 10577 1207
intro 10578
mp 10546 10574 10579
subst 10531 10532 10433 10541 10580
subst 10523 127 1 10524 10581
mp 10469 1207 10582
intro 10583
mp 10464 10516 10584
intro 10585
dne 10586
subst 10431 10433 10437 10463 10587
intro 10588
gen 10589
mp 10423 10426 10590
intro 10591
mp 10413 1207 10592
intro 10593
gen 10594
mp 10315 1207 10595
intro 10596
dne 10597
mp 10397 1207 10598
intro 10599
gen 10600
mp 10318 10382 10601
intro 10602
dne 10603
mp 10311 1207 10604
intro 10605
gen 10606
mp 10258 10300 10607
intro 10608
dne 10609
intro 10610
intro 10611
gen 10612
mp 10273 10296 10613
mp 10261 10265 10614
intro 10615
intro 10616
gen 10617
gen 10618
mp 443 10254 10619
intro 10620
s 148
* 17 10622
+ 10623 5
* 112 10624
s 10625
= 10626 1
* 17 17
* 5 10628
* 1 10629
* 1 17
+ 10631 9322
+ 10630 10632
+ 51 10633
s 348
* 10635 10622
= 1 10636
= 10636 1
+ 51 9322
+ 51 10631
* 10639 10640
+ 51 9300
+ 51 9298
* 10642 10643
= 10644 1
+ 10630 9322
+ 10640 10646
* 5 9303
+ 10648 9300
+ 10643 10649
= 10650 1
+ 10631 10646
+ 51 10652
+ 9298 10649
+ 51 10654
= 10655 216
+ 10648 1
+ 9298 10657
+ 9298 1
+ 10648 10659
= 10658 10660
+ 9323 8
+ 9323 1
+ 5 10663
= 10662 10664
all 10665
spec 34 10631 1207
spec 10666 10630 10667
spec 10661 9322 10668
refl 10653
law 10670
subst 10656 10652 10633 10669 10671
+ 10643 1
+ 51 10659
= 10673 10674
+ 8825 1
= 10676 10159
all 10677
spec 23 51 1207
spec 10678 10631 10679
spec 10675 10646 10680
subst 10651 10653 10634 10672 10681
* 51 10640
* 9322 10640
+ 10683 10684
* 51 10643
* 9300 10643
+ 10686 10687
= 10688 1
+ 10640 10684
+ 10643 10687
= 10691 10673
= 10687 1
+ 9322 10630
+ 9300 1
+ 1 9300
= 10695 10696
spec 15 9322 1207
spec 10697 10630 10698
* 9322 10631
+ 9620 10700
* 9300 51
* 9300 9298
+ 10702 10703
= 10704 1
+ 9322 10700
+ 9300 10703
= 10707 10695
= 10703 1
* 1 10628
* 5 10710
* 5 9302
* 17 10712
= 10713 1
* 64 10628
spec 9629 10628 9630
* 59 10628
* 69 9302
* 1 9302
= 10718 10719
= 70 10631
spec 66 5 1207
spec 10721 1 10722
refl 10717
law 10724
subst 10720 59 64 10723 10725
= 1 10718
* 148 1
* 112 59
= 10728 10729
all 10730
spec 86 5 1207
spec 10731 1 10732
spec 84 10628 10733
subst 10727 10717 10711 10734 10725
subst 10714 10717 10715 10726 10735
subst 10714 10715 10630 10716 10736
* 17 10631
* 5 10738
* 112 9298
* 17 10740
= 10741 70
= 10740 1
* 10631 17
* 9298 1
* 5 238
= 10745 10746
spec 85 17 9167
spec 10747 17 10748
* 70 17
* 148 112
= 10751 9816
= 238 9816
spec 66 17 1207
spec 10753 1 10754
refl 10750
law 10756
subst 10752 70 10631 10755 10757
= 1 10751
spec 9559 1 9560
spec 10730 17 10760
subst 10759 10750 10738 10761 10757
subst 10743 10750 10744 10758 10762
subst 10743 10744 10710 10749 10763
refl 10739
law 10765
subst 10742 10738 10710 10764 10766
* 17 238
= 9647 10768
spec 10731 17 10732
spec 10769 10631 10770
subst 10709 10739 10711 10767 10771
subst 10709 10711 10630 10737 10772
refl 10706
law 10774
subst 10708 10700 10630 10773 10775
+ 1 10703
= 10704 10777
spec 53 9322 1207
refl 10701
law 10780
subst 10778 9620 9322 10779 10781
subst 10705 10706 10694 10776 10782
* 9300 216
+ 10702 9647
= 10784 10785
* 9325 8
* 9325 5
+ 10788 9553
= 10787 10789
all 10790
spec 74 9322 1207
spec 10791 51 10792
spec 10786 10631 10793
subst 10693 10701 10694 10783 10794
subst 10693 10694 10646 10699 10795
refl 10690
law 10797
subst 10692 10684 10646 10796 10798
+ 1 10687
= 10688 10800
= 10686 1
* 51 51
* 51 10631
+ 10803 10804
* 51 9298
+ 10803 10806
= 10807 1
+ 51 10804
+ 51 10806
= 10810 216
spec 56 10631 1207
refl 10809
law 10813
subst 10811 10804 10631 10812 10814
+ 1 10806
= 10807 10816
spec 56 51 1207
refl 10805
law 10819
subst 10817 10803 51 10818 10820
subst 10808 10809 10640 10815 10821
* 51 216
+ 10803 55
= 10823 10824
spec 10128 51 10129
spec 10825 10631 10826
subst 10802 10805 10640 10822 10827
refl 10685
law 10829
subst 10801 10683 10640 10828 10830
subst 10689 10690 10647 10799 10831
* 10642 1
+ 55 9647
= 10833 10834
spec 8829 9322 8830
spec 10835 10640 10836
subst 10645 10685 10647 10832 10837
subst 10645 10647 10634 10682 10838
* 10639 402
* 10642 10622
= 10841 10833
= 10622 1
+ 10631 51
+ 1 9298
= 10659 10845
spec 15 10631 1207
spec 10846 51 10847
s 10631
+ 9298 51
= 1 10850
= 10850 1
+ 10631 0
s 10853
+ 9298 0
s 10855
= 10856 193
add0 10631
law 10858
refl 10854
law 10860
subst 10857 10853 10631 10859 10861
addS 10631 0
law 10863
subst 10852 10854 10849 10862 10864
refl 10844
law 10866
subst 10851 10844 10849 10865 10867
= 10622 193
refl 402
law 10870
subst 10869 70 10631 10755 10871
subst 10843 10849 10844 10868 10872
subst 10843 10844 10640 10848 10873
refl 10840
law 10875
subst 10842 402 10640 10874 10876
* 1 10622
= 10636 10878
= 10635 1
+ 9322 51
spec 10697 51 10698
s 9322
+ 9300 51
= 1 10884
= 10884 1
+ 9322 0
s 10887
+ 9300 0
s 10889
= 10890 193
add0 9322
law 10892
refl 10888
law 10894
subst 10891 10887 9322 10893 10895
addS 9322 0
law 10897
subst 10886 10888 10883 10896 10898
refl 10881
law 10900
subst 10885 10881 10883 10899 10901
= 10635 193
spec 10753 5 10754
refl 407
law 10905
subst 10903 69 9322 10904 10906
subst 10880 10883 10881 10902 10907
subst 10880 10881 10639 10882 10908
refl 408
law 10910
subst 10879 407 10639 10909 10911
subst 10638 10840 10641 10877 10912
subst 10638 10641 10634 10839 10913
subst 10637 408 10634 10914 10911
+ 10633 51
+ 9298 9300
+ 10648 10917
+ 10918 51
= 10919 1
+ 51 10632
+ 10630 10921
+ 10648 216
+ 51 10657
= 10923 10924
* 17 9328
+ 10926 8
+ 10926 1
+ 5 10928
= 10927 10929
all 10930
spec 34 10630 1207
spec 10931 51 10932
spec 10925 10632 10933
+ 10632 51
+ 10630 10935
+ 10917 51
+ 10648 10937
= 10938 10657
= 10937 1
+ 10631 10639
+ 9298 216
= 10942 10674
spec 10666 51 10667
spec 10943 9322 10944
+ 10631 10881
+ 9298 10884
= 10947 10659
refl 10946
law 10949
subst 10948 10881 10639 10882 10950
+ 10917 1
+ 9298 10695
= 10952 10953
+ 9323 5
+ 10955 1
= 10956 10662
all 10957
spec 23 10631 1207
spec 10958 9322 10959
spec 10954 51 10960
subst 10940 10946 10941 10951 10961
subst 10940 10941 10921 10945 10962
refl 10936
law 10964
subst 10939 10935 10921 10963 10965
+ 10918 1
+ 10648 10952
= 10967 10968
+ 10926 5
+ 10970 1
= 10971 10927
all 10972
spec 23 10630 1207
spec 10973 10632 10974
spec 10969 51 10975
subst 10920 10936 10922 10966 10976
subst 10920 10922 10634 10934 10977
s 10633
= 1 10919
+ 10633 0
s 10981
+ 10918 0
s 10983
= 10984 193
add0 10633
law 10986
refl 10982
law 10988
subst 10985 10981 10633 10987 10989
addS 10633 0
law 10991
subst 10920 10982 10979 10990 10992
refl 10916
law 10994
subst 10980 10916 10979 10993 10995
= 10626 193
= 10625 1
* 1 9322
+ 10999 5
+ 1 11000
* 17 11001
* 5 9300
+ 11003 17
+ 5 11004
* 112 11005
= 11006 1
* 17 11000
+ 70 11008
* 112 11004
+ 148 11010
= 11011 1
+ 10631 11008
+ 9298 11010
= 11014 10659
= 11010 1
* 17 10999
+ 11017 69
* 112 11003
+ 11019 348
= 11020 1
+ 10630 69
+ 10648 348
= 11023 10657
refl 11022
law 11025
subst 11024 69 9322 10904 11026
+ 1 348
= 11020 11028
= 11019 1
* 17 9322
* 1 11031
* 5 10016
= 11033 59
= 10016 1
* 9322 17
spec 10769 17 10770
* 69 17
= 10022 9816
refl 11038
law 11040
subst 11039 69 9322 10904 11041
= 1 10022
* 348 1
* 112 70
= 11044 11045
spec 9559 5 9560
spec 11046 17 11047
subst 11043 11038 11031 11048 11041
subst 11035 11038 11036 11042 11049
subst 11035 11036 10629 11037 11050
refl 11032
law 11052
subst 11034 11031 10629 11051 11053
* 10631 9322
spec 10747 9322 10748
* 70 9322
* 148 9300
= 11058 9301
refl 11057
law 11060
subst 11059 70 10631 10755 11061
= 1 11058
spec 10730 9322 10760
subst 11063 11057 11017 11064 11061
subst 11030 11057 11055 11062 11065
subst 11030 11055 11032 11056 11066
subst 11030 11032 10630 11054 11067
refl 11018
law 11069
subst 11029 11017 10630 11068 11070
subst 11021 11022 10646 11027 11071
+ 11003 1
* 112 11073
+ 11019 238
= 11074 11075
spec 9526 10999 9527
spec 11076 5 11077
subst 11016 11018 10646 11072 11078
refl 11013
law 11080
subst 11015 11008 10646 11079 11081
+ 1 11010
= 11011 11083
refl 11009
law 11085
subst 11084 70 10631 10755 11086
subst 11012 11013 10652 11082 11087
spec 9526 1 9527
spec 8675 11000 11089
subst 11007 11009 10652 11088 11090
subst 11007 10652 10633 10669 11091
= 10625 238
= 10624 1
+ 11000 1
+ 11004 5
= 11096 1
+ 10999 13
+ 11003 8
+ 5 11073
= 11099 11100
* 17 9325
+ 11102 8
+ 11102 1
+ 5 11104
= 11103 11105
all 11106
spec 34 10999 1207
spec 11107 1 11108
spec 11101 5 11109
+ 10999 8
+ 11003 18
= 11112 11073
refl 11111
law 11114
subst 11113 8 13 8874 11115
+ 11004 1
+ 11003 25
= 11117 11118
+ 11102 5
+ 11120 1
= 11121 11103
all 11122
spec 23 10999 1207
spec 11123 5 11124
spec 11119 1 11125
subst 11097 11111 11098 11116 11126
subst 11097 11098 11001 11110 11127
= 10624 13
= 10623 1
* 5 10640
* 17 10643
= 11132 1
+ 5 10999
spec 7991 10999 7992
* 5 10631
+ 8659 11136
* 17 9298
+ 8662 11138
= 11139 1
+ 5 11136
+ 17 11138
= 11142 25
= 11138 1
* 64 17
spec 9629 17 9630
* 59 17
* 69 112
= 11148 9816
refl 11147
law 11150
subst 11149 59 64 10723 11151
= 1 11148
spec 84 17 10733
subst 11153 11147 11136 11154 11151
subst 11144 11147 11145 11152 11155
subst 11144 11145 10999 11146 11156
refl 11141
law 11158
subst 11143 11136 10999 11157 11159
+ 1 11138
= 11139 11161
refl 11137
law 11163
subst 11162 8659 5 8685 11164
subst 11140 11141 11134 11160 11165
spec 8692 10631 8693
subst 11133 11137 11134 11166 11167
subst 11133 11134 11000 11135 11168
= 10623 70
refl 403
law 11171
subst 11170 402 10640 10874 11172
subst 11130 11131 11000 11169 11173
refl 404
law 11175
subst 11129 403 11000 11174 11176
subst 11094 11095 11001 11128 11177
refl 405
law 11179
subst 11093 404 11001 11178 11180
subst 10998 11002 10633 11092 11181
refl 406
law 11183
subst 10997 405 10633 11182 11184
subst 10627 10979 10916 10996 11185
subst 10627 10916 10634 10978 11186
subst 10627 10634 408 10915 11187
gen 11188
gen 11189
gen 11190
mp 412 10621 11191
intro 11192
* 1181 5
* 10571 1
s 11195
= 11194 11196
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
= 58 364
imp 11204 89
all 11205
spec 6695 193 1207
spec 220 1 1207
mp 220 11207 11208
= 113 127
imp 11210 89
all 11211
imp 11212 89
imp 635 186
imp 6519 11214
spec 1446 17 1447
spec 11215 112 11216
+ 193 5
= 11218 17
spec 421 5 1207
+ 6 17
= 11221 1
+ 51 13
+ 168 5
= 1 11224
= 11224 1
+ 51 17
+ 11227 5
= 11228 1
+ 51 18
= 11230 216
refl 10159
law 11232
subst 11231 8 13 8874 11233
+ 11227 1
+ 51 25
= 11235 11236
spec 10678 5 10679
spec 11237 1 11238
subst 11229 10159 11223 11234 11239
= 11224 13
= 168 1
+ 5 51
spec 7991 51 7992
+ 17 51
= 1 11245
= 11245 1
+ 5 0
s 11248
+ 17 0
s 11250
= 11251 193
add0 5
law 11253
refl 11249
law 11255
subst 11252 11248 5 11254 11256
addS 5 0
law 11258
subst 11247 11249 6 11257 11259
refl 11243
law 11261
subst 11246 11243 6 11260 11262
subst 11242 11243 8825 11244 11263
refl 7
law 11265
subst 11241 6 8825 11264 11266
subst 11226 10676 11223 11240 11267
subst 11225 7 11223 11268 11266
+ 216 5
spec 10678 1 10679
spec 10677 5 11271
= 11221 42
= 6 1
+ 1 51
spec 15 1 1207
spec 14 51 11276
= 1 11243
= 11243 1
+ 1 0
s 11280
= 11249 193
add0 1
law 11283
refl 11281
law 11285
subst 11282 11280 1 11284 11286
addS 1 0
law 11288
subst 11279 11281 193 11287 11289
refl 11275
law 11291
subst 11278 11275 193 11290 11292
subst 11274 11275 216 11277 11293
refl 11218
law 11295
subst 11273 193 216 11294 11296
subst 11222 11270 11223 11272 11297
subst 11222 11223 7 11269 11298
subst 11222 7 17 1207 11299
mp 11219 11220 11300
intro 11301
mp 423 11217 11302
mp 11213 11303 1207
mp 1024 11209 11304
* 1221 5
s 10542
= 11306 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
* 1181 1
* 1180 1180
* 1180 11316
s 11317
= 11315 11318
imp 11319 89
all 11320
= 216 1180
imp 11322 89
all 11323
imp 11324 89
spec 346 380 1207
= 216 568
imp 11327 89
all 11328
imp 11329 89
imp 229 11330
imp 8182 11331
spec 236 168 1207
spec 11332 364 11333
mp 8178 11334 8213
mp 6739 11335 1207
mp 11325 11326 11336
* 1259 5
s 10527
= 11338 11339
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
* 561 17
* 561 1220
* 11347 11348
+ 11349 5
* 1221 11350
= 11351 11307
imp 11352 89
all 11353
imp 11354 89
* 283 5
* 283 1180
* 11356 11357
+ 11358 1
spec 11344 11359 1207
* 1181 11359
* 10571 11358
s 11362
= 11361 11363
spec 11353 11358 1207
= 11351 1
* 1181 11358
+ 11367 11315
* 1221 11349
+ 11369 11306
= 11370 1
+ 11367 11318
* 1220 1220
* 1220 11373
s 11374
+ 11369 11375
= 11376 1
* 513 11358
s 11378
+ 11367 11379
* 1307 11349
s 11381
+ 11369 11382
= 11383 1
+ 1181 513
* 11385 11358
s 11386
+ 1221 1307
* 11388 11349
s 11389
* 1 11349
s 11391
= 11390 11392
= 1 1046
= 1046 1
+ 283 168
* 11396 512
s 11397
+ 561 283
* 11399 519
s 11400
= 11401 1
+ 1180 513
s 11403
= 1 11388
+ 1221 1
+ 1220 1
s 11407
= 11406 11408
spec 11 1180 1207
spec 11409 513 11410
refl 11385
law 11412
subst 11405 11385 11404 11411 11413
= 11401 193
* 11399 1
+ 571 288
= 11416 11417
+ 563 5
* 11419 1
+ 7430 59
= 11420 11421
all 11422
spec 80 283 1207
spec 11423 168 11424
spec 11418 512 11425
refl 11398
law 11427
subst 11415 11397 11403 11426 11428
subst 11402 11404 11385 11414 11429
* 1 519
s 11431
= 1046 11432
+ 283 17
s 11434
= 1 11399
addS 283 17
law 11437
refl 11396
law 11439
subst 11436 11396 11435 11438 11440
= 563 193
+ 561 112
= 1 11443
refl 11434
law 11445
subst 11444 11434 127 1207 11446
refl 561
law 11448
subst 11442 127 11434 11447 11449
subst 8837 11435 11396 11441 11450
refl 10571
law 11452
subst 11433 561 11396 11451 11453
subst 11395 11398 11385 11430 11454
subst 11394 10571 11385 11455 11453
refl 11387
law 11457
subst 11393 11385 10571 11456 11458
+ 11367 11378
s 11460
+ 11369 11381
s 11462
= 11463 193
= 1 11389
* 11388 1
* 1221 1
* 1307 1
+ 11467 11468
= 11466 11469
+ 1259 5
* 11471 1
* 1259 1
+ 11473 59
= 11472 11474
all 11475
spec 80 1181 1207
spec 11476 513 11477
spec 11470 11358 11478
refl 11386
law 11480
subst 11465 11386 11460 11479 11481
refl 11461
law 11483
subst 11464 11460 11386 11482 11484
addS 11367 11378
law 11486
subst 11384 11461 11387 11485 11487
subst 11384 11387 11363 11459 11488
+ 11369 193
= 11376 11490
= 1 11381
= 11381 1
* 168 11356
* 512 11357
* 11494 11495
* 519 11348
* 1 11497
= 11498 11374
* 283 11347
= 1 11500
= 11500 1
* 168 5
* 283 11503
* 283 17
* 561 11505
= 11506 571
refl 11504
law 11508
subst 11507 11503 512 1207 11509
+ 11003 9298
+ 9322 11511
+ 5 11512
= 1 11506
= 11506 1
+ 5 9322
* 9467 11516
* 8808 9305
= 11518 1
+ 11516 11511
+ 9305 1
+ 17 10695
= 11521 11522
spec 8565 9322 8566
spec 11523 11511 11524
* 51 11516
* 112 11516
+ 11526 11527
* 51 9305
* 127 9305
+ 11529 11530
= 11531 1
+ 11516 11527
+ 9305 11530
= 11534 11521
= 11530 1
+ 9298 11003
+ 1 9323
= 10663 11538
spec 15 9298 1207
spec 11539 11003 11540
* 112 9322
+ 148 11542
* 127 9300
+ 146 11544
= 11545 1
+ 9298 11542
+ 9323 11544
= 11548 10663
= 11544 1
* 5 348
* 17 4601
= 11552 70
refl 11551
law 11554
subst 11553 348 9300 9721 11555
* 9298 17
* 9323 1
* 17 9170
= 11558 11559
spec 10731 112 10732
spec 11560 17 11561
* 148 17
* 146 112
= 11564 9816
refl 11563
law 11566
subst 11565 148 9298 10057 11567
= 1 11564
* 146 1
* 127 70
= 11570 11571
spec 10032 5 10033
spec 11572 17 11573
subst 11569 11563 11542 11574 11567
subst 11550 11563 11557 11568 11575
subst 11550 11557 11551 11562 11576
subst 11550 11551 11003 11556 11577
refl 11547
law 11579
subst 11549 11542 11003 11578 11580
+ 1 11544
= 11545 11582
refl 11543
law 11584
subst 11583 148 9298 10057 11585
subst 11546 11547 11537 11581 11586
* 127 25
+ 146 9170
= 11588 11589
* 364 8
+ 9172 5148
= 11591 11592
all 11593
spec 74 112 1207
spec 11594 5 11595
spec 11590 9322 11596
subst 11536 11543 11537 11587 11597
subst 11536 11537 11511 11541 11598
refl 11533
law 11600
subst 11535 11527 11511 11599 11601
+ 1 11530
= 11531 11603
= 11529 1
* 51 9322
+ 9133 11606
+ 1025 10103
= 11608 1
+ 5 11606
+ 17 10103
= 11611 25
spec 56 9322 1207
refl 11610
law 11614
subst 11612 11606 9322 11613 11615
+ 1 10103
= 11608 11617
refl 11607
law 11619
subst 11618 9133 5 10117 11620
subst 11609 11610 11516 11616 11621
spec 10124 9322 10130
subst 11605 11607 11516 11622 11623
refl 11528
law 11625
subst 11604 11526 11516 11624 11626
subst 11532 11533 11520 11602 11627
spec 10225 11516 10226
subst 11519 11528 11520 11628 11629
subst 11519 11520 11513 11525 11630
* 9467 11503
* 8808 11505
= 11633 10223
= 11505 1
* 11227 5
* 9467 17
= 11637 1
+ 9133 69
+ 1025 348
= 11640 1
+ 5 69
+ 17 348
= 11643 25
refl 11642
law 11645
subst 11644 69 9322 10904 11646
= 11640 11028
refl 11639
law 11649
subst 11648 9133 5 10117 11650
subst 11641 11642 11516 11647 11651
= 10204 10207
spec 8829 17 8830
spec 11653 5 11654
subst 11638 11639 11516 11652 11655
= 11505 10631
= 283 1
spec 6318 51 6319
= 1 9675
= 9675 1
= 9680 193
add0 17
law 11663
refl 11251
law 11665
subst 11662 11250 17 11664 11666
addS 17 0
law 11668
subst 11661 11251 168 11667 11669
refl 11245
law 11671
subst 11660 11245 168 11670 11672
subst 11658 11245 11227 11659 11673
refl 11503
law 11675
subst 11657 168 11227 11674 11676
subst 11635 11636 11516 11656 11677
refl 11632
law 11679
subst 11634 11503 11516 11678 11680
* 1 11505
= 11506 11682
subst 11683 283 9467 9693 11509
subst 11515 11632 11517 11681 11684
subst 11515 11517 11513 11631 11685
subst 11514 11504 11513 11686 11509
+ 5 9298
* 11227 11688
+ 17 9323
* 9467 11690
= 11691 1
+ 9322 11003
+ 11688 11693
+ 9300 11102
+ 11690 11695
= 11696 1
+ 9298 11693
+ 5 11698
+ 9323 11695
+ 17 11700
= 11701 25
= 11700 1
+ 9322 11537
+ 9323 11102
+ 9300 11705
= 11706 10695
refl 11704
law 11708
subst 11707 11537 11511 11541 11709
+ 9323 10695
+ 9300 10663
= 11711 11712
+ 9438 8
+ 9438 1
+ 5 11715
= 11714 11716
all 11717
spec 34 9298 1207
spec 11718 9322 11719
spec 11713 11003 11720
subst 11703 11704 11512 11710 11721
refl 11699
law 11723
subst 11702 11698 11512 11722 11724
+ 11690 1
+ 17 10663
= 11726 11727
spec 8565 9298 8566
spec 11728 11693 11729
subst 11697 11699 11513 11725 11730
* 51 11688
* 17 11688
+ 11732 11733
* 51 11690
* 112 11690
+ 11735 11736
= 11737 1
+ 11688 11733
+ 11690 11736
= 11740 11726
= 11736 1
+ 69 11138
* 112 9323
+ 348 11744
= 11745 1
+ 9322 11138
+ 9300 11744
= 11748 10695
= 11744 1
* 9322 112
spec 10769 112 10770
* 348 127
= 11753 5279
refl 11148
law 11755
subst 11754 69 9322 10904 11756
= 1 11753
spec 11046 112 11047
subst 11758 11148 11138 11759 11756
subst 11750 11148 11751 11757 11760
subst 11750 11751 11003 11752 11761
refl 11747
law 11763
subst 11749 11138 11003 11762 11764
+ 1 11744
= 11745 11766
refl 11743
law 11768
subst 11767 69 9322 10904 11769
subst 11746 11747 11693 11765 11770
* 112 25
+ 348 238
= 11772 11773
spec 9526 5 9527
spec 11774 9298 11775
subst 11742 11743 11693 11771 11776
refl 11739
law 11778
subst 11741 11733 11693 11777 11779
+ 1 11736
= 11737 11781
= 11735 1
+ 9133 10806
* 51 9323
+ 1025 11785
= 11786 1
+ 5 10806
+ 17 11785
= 11789 25
spec 56 9298 1207
refl 11788
law 11792
subst 11790 10806 9298 11791 11793
+ 1 11785
= 11786 11795
refl 11784
law 11797
subst 11796 9133 5 10117 11798
subst 11787 11788 11688 11794 11799
spec 10124 9298 10130
subst 11783 11784 11688 11800 11801
refl 11734
law 11803
subst 11782 11732 11688 11802 11804
subst 11738 11739 11694 11780 11805
spec 11653 11688 11654
subst 11692 11734 11694 11806 11807
subst 11692 11694 11513 11731 11808
* 11227 11356
* 9467 11347
= 11811 10204
= 11347 1
* 9467 5
* 8808 17
= 11815 1
+ 9133 148
+ 1025 146
= 11818 1
+ 5 148
+ 17 146
= 11821 25
refl 11820
law 11823
subst 11822 148 9298 10057 11824
= 11818 4606
refl 11817
law 11827
subst 11826 9133 5 10117 11828
subst 11819 11820 11688 11825 11829
spec 10225 5 10226
subst 11816 11817 11688 11830 11831
= 11347 10631
refl 11356
law 11834
subst 11833 283 9467 9693 11835
subst 11813 11814 11688 11832 11836
refl 11810
law 11838
subst 11812 11356 11688 11837 11839
* 1 11347
= 11500 11841
refl 11494
law 11843
subst 11842 168 11227 11674 11844
subst 11502 11810 11689 11840 11845
subst 11502 11689 11513 11809 11846
subst 11502 11513 11504 11687 11847
subst 11502 11504 1180 11510 11848
subst 11501 11494 1180 11849 11844
* 1220 1
= 11851 11374
= 1 11497
= 11497 1
* 512 283
* 11855 1180
* 519 561
* 11857 1220
* 1 1220
= 11858 11859
* 519 1
= 11861 11431
spec 66 512 1207
spec 11862 283 11863
refl 11856
law 11865
subst 11860 11855 1180 11864 11866
= 1 11858
* 11857 1
* 519 571
= 11869 11870
* 690 5
* 11872 1
* 690 59
= 11873 11874
all 11875
spec 86 512 1207
spec 11876 283 11877
spec 11871 1180 11878
subst 11868 11856 11495 11879 11866
subst 11854 11856 11316 11867 11880
refl 11495
law 11882
subst 11853 11495 11316 11881 11883
refl 11317
law 11885
subst 11852 11316 11495 11884 11886
subst 11499 1180 11494 11850 11887
* 11347 1
* 1307 11889
* 11500 11861
= 11890 11891
* 8295 59
* 690 1
* 568 11894
= 11893 11895
all 11896
* 7427 59
* 5957 70
= 11898 11899
all 11900
all 11901
spec 354 168 1207
spec 11902 512 11903
spec 11897 11356 11904
spec 11892 11357 11905
subst 11493 11496 11317 11888 11906
refl 11378
law 11908
subst 11492 11378 11317 11907 11909
refl 11372
law 11911
subst 11491 11317 11378 11910 11912
subst 11377 11380 11363 11489 11913
+ 11369 1
= 11370 11915
refl 11368
law 11917
subst 11916 11315 11318 1207 11918
subst 11371 11372 11363 11914 11919
+ 11349 1
* 1221 11921
+ 11369 11467
= 11922 11923
* 1259 8
+ 11338 11473
= 11925 11926
all 11927
spec 74 1181 1207
spec 11928 11358 11929
spec 11924 1 11930
subst 11366 11368 11363 11920 11931
mp 11364 11365 11932
intro 11933
mp 11355 11360 11934
intro 11935
mp 11346 1207 11936
intro 11937
gen 11938
mp 11321 11337 11939
intro 11940
dne 11941
mp 11314 1207 11942
intro 11943
gen 11944
mp 11206 11305 11945
intro 11946
dne 11947
mp 11203 1207 11948
intro 11949
gen 11950
mp 378 1207 11951
intro 11952
dne 11953
intro 11954
intro 11955
intro 11956
intro 11957
gen 11958
gen 11959
gen 11960
gen 11961
mp 401 11193 11962
intro 11963
* 4601 69
= 11965 1
* 112 83
* 112 69
* 127 11968
= 11969 1
* 112 9628
* 146 148
= 1 11972
spec 11572 70 11573
refl 350
law 11975
subst 11973 350 11971 11974 11976
= 11969 9170
= 11968 1
* 17 148
= 1 11980
= 11980 1
= 11980 70
refl 9628
law 11984
subst 11983 70 10631 10755 11985
subst 11982 11136 10999 11157 11986
subst 11981 9628 10999 11987 11985
* 17 64
= 11542 1
* 1 69
= 11551 59
refl 11991
law 11993
subst 11992 69 9322 10904 11994
* 10631 5
spec 10747 5 10748
* 70 5
= 11563 10631
refl 11998
law 12000
subst 11999 70 10631 10755 12001
= 1 11563
spec 10730 5 10760
subst 12003 11998 11989 12004 12001
subst 11990 11998 11996 12002 12005
subst 11990 11996 11991 11997 12006
subst 11990 11991 10999 11995 12007
= 11968 238
refl 83
law 12010
subst 12009 59 64 10723 12011
subst 11979 11989 10999 12008 12012
subst 11979 10999 9628 11988 12013
refl 11967
law 12015
subst 11978 83 9628 12014 12016
subst 11970 11971 350 11977 12017
spec 10031 59 10034
subst 11966 11967 350 12018 12019
gen 12020
gen 12021
gen 12022
gen 12023
mp 355 11964 12024
intro 12025
spec 337 1 1207
mp 229 12027 1207
* 168 1
* 17 10628
s 12030
= 12029 12031
imp 12032 89
all 12033
imp 12034 89
s 59
* 6 12036
= 12037 341
spec 12033 12036 1207
s 64
* 193 12040
* 1 1
* 1 12042
s 12043
= 12041 12044
subst 5375 5 193 1207 5467
s 6
* 6 5
s 12048
* 12047 12049
= 12050 1
+ 12042 12043
+ 12042 12052
+ 12042 12053
+ 1 12054
+ 1 12055
+ 1 12056
+ 51 12057
+ 51 12058
* 193 193
* 193 12060
s 12061
* 6 6
* 6 12063
s 12064
= 1 12065
= 12065 1
+ 12058 51
+ 339 340
+ 339 12069
+ 339 12070
+ 5 12071
+ 5 12072
+ 5 12073
+ 51 12074
+ 12075 51
= 12076 1
+ 12057 51
+ 51 12078
+ 12074 51
+ 51 12080
= 12081 216
= 12080 1
+ 51 12056
+ 1 12084
spec 10160 12056 10162
+ 12056 51
+ 1 12087
+ 12073 51
+ 5 12089
= 12090 8
= 12089 1
+ 51 12055
+ 1 12093
spec 10160 12055 10162
+ 12055 51
+ 1 12096
+ 12072 51
+ 5 12098
= 12099 8
= 12098 1
+ 51 12054
+ 1 12102
spec 10160 12054 10162
+ 12054 51
+ 1 12105
+ 12071 51
+ 5 12107
= 12108 8
= 12107 1
+ 51 12053
+ 12042 12111
+ 339 216
+ 339 1
+ 51 12114
= 12113 12115
+ 10628 8
+ 10628 1
+ 5 12118
= 12117 12119
all 12120
spec 34 12042 1207
spec 12121 51 12122
spec 12116 12053 12123
+ 12053 51
+ 12042 12125
+ 12070 51
+ 339 12127
= 12128 12114
= 12127 1
+ 51 12052
+ 12042 12131
spec 12116 12052 12123
+ 12052 51
+ 12042 12134
+ 12069 51
+ 339 12136
= 12137 12114
= 12136 1
+ 51 12043
+ 12042 12140
spec 12116 12043 12123
+ 12043 51
+ 12042 12143
+ 340 51
+ 339 12145
= 12146 12114
+ 340 1
+ 1 340
= 12148 12149
spec 15 12043 1207
spec 12150 51 12151
refl 12144
law 12153
subst 12147 12143 12140 12152 12154
+ 12069 1
+ 339 12148
= 12156 12157
+ 10628 5
+ 12159 1
= 12160 12117
all 12161
spec 23 12042 1207
spec 12162 12043 12163
spec 12158 51 12164
subst 12139 12144 12141 12155 12165
subst 12139 12141 12131 12142 12166
refl 12135
law 12168
subst 12138 12134 12131 12167 12169
+ 12070 1
+ 339 12156
= 12171 12172
spec 12162 12052 12163
spec 12173 51 12174
subst 12130 12135 12132 12170 12175
subst 12130 12132 12111 12133 12176
refl 12126
law 12178
subst 12129 12125 12111 12177 12179
+ 12071 1
+ 339 12171
= 12181 12182
spec 12162 12053 12163
spec 12183 51 12184
subst 12110 12126 12112 12180 12185
subst 12110 12112 12102 12124 12186
refl 12106
law 12188
subst 12109 12105 12102 12187 12189
+ 12072 1
+ 5 12181
= 12191 12192
spec 22 12054 8608
spec 12193 51 12194
subst 12101 12106 12103 12190 12195
subst 12101 12103 12093 12104 12196
refl 12097
law 12198
subst 12100 12096 12093 12197 12199
+ 12073 1
+ 5 12191
= 12201 12202
spec 22 12055 8608
spec 12203 51 12204
subst 12092 12097 12094 12200 12205
subst 12092 12094 12084 12095 12206
refl 12088
law 12208
subst 12091 12087 12084 12207 12209
+ 12074 1
+ 5 12201
= 12211 12212
spec 22 12056 8608
spec 12213 51 12214
subst 12083 12088 12085 12210 12215
subst 12083 12085 12058 12086 12216
refl 12079
law 12218
subst 12082 12078 12058 12217 12219
+ 12075 1
+ 51 12211
= 12221 12222
spec 10678 12057 10679
spec 12223 51 12224
subst 12077 12079 12059 12220 12225
s 12058
= 1 12076
+ 12058 0
s 12229
+ 12075 0
s 12231
= 12232 193
add0 12058
law 12234
refl 12230
law 12236
subst 12233 12229 12058 12235 12237
addS 12058 0
law 12239
subst 12077 12230 12227 12238 12240
refl 12068
law 12242
subst 12228 12068 12227 12241 12243
= 12065 193
= 12064 1
+ 1 12042
+ 1 12247
+ 51 12248
* 216 12249
+ 5 339
+ 5 12251
+ 51 12252
* 8825 12253
= 12254 1
+ 1 12053
+ 12249 12256
+ 5 12070
+ 12253 12258
= 12259 1
+ 12248 12256
+ 51 12261
+ 12252 12258
+ 51 12263
= 12264 216
= 12263 1
+ 12247 12256
+ 1 12267
+ 12251 12258
+ 5 12269
= 12270 8
= 12269 1
+ 12042 12256
+ 1 12273
+ 339 12258
+ 5 12275
= 12276 8
+ 339 8
+ 5 12114
= 12278 12279
spec 12121 1 12122
spec 12280 12053 12281
refl 12274
law 12283
subst 12277 12273 12055 12282 12284
+ 12251 1
= 12286 12279
spec 22 12042 8608
spec 12287 12256 12288
subst 12272 12274 12056 12285 12289
refl 12268
law 12291
subst 12271 12267 12056 12290 12292
+ 12252 1
+ 5 12286
= 12294 12295
spec 22 12247 8608
spec 12296 12256 12297
subst 12266 12268 12057 12293 12298
refl 12262
law 12300
subst 12265 12261 12057 12299 12301
+ 12253 1
+ 51 12294
= 12303 12304
spec 10678 12248 10679
spec 12305 12256 12306
subst 12260 12262 12058 12302 12307
* 51 12249
* 1 12249
+ 12309 12310
* 51 12253
* 5 12253
+ 12312 12313
= 12314 1
+ 12249 12310
+ 12253 12313
= 12317 12303
= 12313 1
* 1 12248
+ 52 12320
* 5 12252
+ 8659 12322
= 12323 1
+ 1 12320
+ 5 12322
= 12326 8
= 12322 1
* 1 12247
+ 12042 12329
* 5 12251
+ 339 12331
= 12332 12114
* 5 8
+ 339 59
= 12334 12335
spec 73 1 8713
spec 12336 12042 12337
refl 12330
law 12339
subst 12333 12329 12052 12338 12340
spec 12336 12247 12337
subst 12328 12330 12053 12341 12342
refl 12325
law 12344
subst 12327 12320 12053 12343 12345
+ 1 12322
= 12323 12347
refl 12321
law 12349
subst 12348 52 1 8721 12350
subst 12324 12325 12256 12346 12351
spec 8728 12248 8729
subst 12319 12321 12256 12352 12353
refl 12316
law 12355
subst 12318 12310 12256 12354 12356
+ 1 12313
= 12314 12358
= 12312 1
* 51 12248
+ 10803 12361
* 51 12252
+ 10803 12363
= 12364 1
+ 51 12361
+ 51 12363
= 12367 216
= 12363 1
* 51 12247
+ 55 12370
* 51 12251
+ 9133 12372
= 12373 1
+ 1 12370
+ 5 12372
= 12376 8
= 12372 1
* 51 12042
+ 55 12379
* 51 339
+ 9133 12381
= 12382 1
+ 1 12379
+ 5 12381
= 12385 8
spec 56 12042 1207
refl 12384
law 12388
subst 12386 12379 12042 12387 12389
+ 1 12381
= 12382 12391
refl 12380
law 12393
subst 12392 55 1 9229 12394
subst 12383 12384 12247 12390 12395
spec 10128 1 10129
spec 10127 12042 12397
subst 12378 12380 12247 12396 12398
refl 12375
law 12400
subst 12377 12370 12247 12399 12401
+ 1 12372
= 12373 12403
refl 12371
law 12405
subst 12404 55 1 9229 12406
subst 12374 12375 12248 12402 12407
spec 10127 12247 12397
subst 12369 12371 12248 12408 12409
refl 12366
law 12411
subst 12368 12361 12248 12410 12412
+ 1 12363
= 12364 12414
refl 12362
law 12416
subst 12415 10803 51 10818 12417
subst 12365 12366 12249 12413 12418
spec 10825 12248 10826
subst 12360 12362 12249 12419 12420
refl 12311
law 12422
subst 12359 12309 12249 12421 12423
subst 12315 12316 12257 12357 12424
spec 8829 1 8830
spec 8828 12249 12426
subst 12255 12311 12257 12425 12427
subst 12255 12257 12058 12308 12428
* 216 12060
* 8825 12063
= 12431 8826
= 12063 1
* 216 216
* 8825 8825
= 12435 1
+ 216 12247
spec 10677 12247 11271
* 1 216
+ 10823 12439
* 51 8825
* 5 8825
+ 12441 12442
= 12443 1
+ 216 12439
+ 8825 12442
= 12446 10676
= 12442 1
+ 52 12042
+ 8659 339
+ 1 339
= 12450 12451
refl 12449
law 12453
subst 12452 52 1 8721 12454
spec 8728 1 8729
subst 12448 12449 12247 12455 12456
refl 12445
law 12458
subst 12447 12439 12247 12457 12459
+ 1 12442
= 12443 12461
= 12441 1
+ 10803 9133
= 12464 1
+ 51 55
+ 51 9133
= 12467 216
refl 12466
law 12469
subst 12468 55 1 9229 12470
+ 1 9133
= 12464 12472
refl 10824
law 12474
subst 12473 10803 51 10818 12475
subst 12465 12466 216 12471 12476
spec 10825 1 10826
subst 12463 10824 216 12477 12478
refl 12440
law 12480
subst 12462 10823 216 12479 12481
subst 12444 12445 12437 12460 12482
spec 8828 216 12426
subst 12436 12440 12437 12483 12484
subst 12436 12437 12249 12438 12485
* 216 193
* 8825 6
= 12488 8826
refl 12487
law 12490
subst 12489 193 216 11294 12491
* 1 6
= 12063 12493
refl 12060
law 12495
subst 12494 193 216 11294 12496
subst 12433 12487 12434 12492 12497
subst 12433 12434 12249 12486 12498
refl 12430
law 12500
subst 12432 12060 12249 12499 12501
* 1 12063
= 12064 12503
refl 12061
law 12505
subst 12504 193 216 11294 12506
subst 12246 12430 12250 12502 12507
subst 12246 12250 12058 12429 12508
refl 12062
law 12510
subst 12245 12061 12058 12509 12511
subst 12067 12227 12068 12244 12512
subst 12067 12068 12059 12226 12513
subst 12066 12062 12059 12514 12511
+ 51 216
+ 51 12247
* 12516 12517
+ 51 8825
+ 51 12251
* 12519 12520
= 12521 1
+ 1 12256
+ 51 12523
+ 12517 12524
+ 5 12258
+ 51 12526
+ 12520 12527
= 12528 1
+ 12247 12524
+ 51 12530
+ 12251 12527
+ 51 12532
= 12533 216
= 12532 1
+ 12042 12524
+ 1 12536
+ 339 12527
+ 5 12538
= 12539 8
= 12538 1
+ 12042 12523
+ 51 12542
+ 339 12526
+ 51 12544
= 12545 216
= 12544 1
spec 12280 12256 12281
subst 12547 12274 12056 12285 12548
refl 12543
law 12550
subst 12546 12542 12056 12549 12551
spec 12116 12523 12123
subst 12541 12543 12084 12552 12553
refl 12537
law 12555
subst 12540 12536 12084 12554 12556
spec 12287 12524 12288
subst 12535 12537 12085 12557 12558
subst 12535 12085 12058 12086 12559
refl 12531
law 12561
subst 12534 12530 12058 12560 12562
+ 12520 1
+ 51 12286
= 12564 12565
spec 10678 12247 10679
spec 12566 12524 12567
subst 12529 12531 12059 12563 12568
* 51 12517
* 216 12517
+ 12570 12571
* 51 12520
* 8825 12520
+ 12573 12574
= 12575 1
+ 12517 12571
+ 12520 12574
= 12578 12564
= 12574 1
+ 1 12052
+ 12517 12581
+ 5 12069
+ 12520 12583
= 12584 1
+ 12247 12581
+ 51 12586
+ 12251 12583
+ 51 12588
= 12589 216
= 12588 1
+ 12042 12581
+ 1 12592
+ 339 12583
+ 5 12594
= 12595 8
spec 12280 12052 12281
refl 12593
law 12598
subst 12596 12592 12256 12597 12599
spec 12287 12581 12288
subst 12591 12593 12523 12600 12601
refl 12587
law 12603
subst 12590 12586 12523 12602 12604
spec 12566 12581 12567
subst 12585 12587 12524 12605 12606
* 1 12517
+ 12570 12608
* 5 12520
+ 12573 12610
= 12611 1
+ 12517 12608
+ 12520 12610
= 12614 12564
= 12610 1
+ 52 12329
+ 8659 12331
= 12618 1
+ 1 12329
+ 5 12331
= 12621 8
refl 12620
law 12623
subst 12622 12329 12052 12338 12624
+ 1 12331
= 12618 12626
refl 12617
law 12628
subst 12627 52 1 8721 12629
subst 12619 12620 12581 12625 12630
spec 8728 12247 8729
subst 12616 12617 12581 12631 12632
refl 12613
law 12634
subst 12615 12608 12581 12633 12635
+ 1 12610
= 12611 12637
= 12573 1
+ 10803 12370
+ 10803 12372
= 12641 1
+ 51 12370
+ 51 12372
= 12644 216
refl 12643
law 12646
subst 12645 12370 12247 12399 12647
= 12641 12403
refl 12640
law 12650
subst 12649 10803 51 10818 12651
subst 12642 12643 12517 12648 12652
spec 10825 12247 10826
subst 12639 12640 12517 12653 12654
refl 12609
law 12656
subst 12638 12570 12517 12655 12657
subst 12612 12613 12582 12636 12658
spec 8828 12517 12426
subst 12580 12609 12582 12659 12660
subst 12580 12582 12524 12607 12661
refl 12577
law 12663
subst 12579 12571 12524 12662 12664
+ 1 12574
= 12575 12666
refl 12572
law 12668
subst 12667 12570 12517 12655 12669
subst 12576 12577 12525 12665 12670
* 12519 1
+ 55 8826
= 12672 12673
spec 8829 216 8830
spec 12674 12517 12675
subst 12522 12572 12525 12671 12676
subst 12522 12525 12059 12569 12677
* 193 1
s 12679
* 12516 12680
* 12519 12049
= 12682 12672
= 12049 1
+ 12247 51
+ 12251 51
= 12686 1
+ 51 12042
+ 1 12688
spec 10160 12042 10162
+ 12042 51
+ 1 12691
+ 339 51
+ 5 12693
= 12694 8
= 12114 12451
spec 15 12042 1207
spec 12696 51 12697
refl 12692
law 12699
subst 12695 12691 12688 12698 12700
spec 12287 51 12288
subst 12687 12692 12689 12701 12702
subst 12687 12689 12517 12690 12703
s 12247
= 1 12686
+ 12247 0
s 12707
+ 12251 0
s 12709
= 12710 193
add0 12247
law 12712
refl 12708
law 12714
subst 12711 12707 12247 12713 12715
addS 12247 0
law 12717
subst 12687 12708 12705 12716 12718
refl 12685
law 12720
subst 12706 12685 12705 12719 12721
= 12049 193
= 12048 1
* 216 1
* 8825 5
= 12726 1
+ 55 12042
+ 9133 339
= 12729 12451
refl 12728
law 12731
subst 12730 55 1 9229 12732
spec 8828 1 12426
subst 12727 12728 12247 12733 12734
= 12048 64
refl 12679
law 12737
subst 12736 193 216 11294 12738
subst 12724 12725 12247 12735 12739
refl 12680
law 12741
subst 12723 12679 12247 12740 12742
subst 12684 12705 12685 12722 12743
subst 12684 12685 12517 12704 12744
refl 12681
law 12746
subst 12683 12680 12517 12745 12747
* 1 12049
= 12050 12749
s 193
= 12047 1
+ 216 51
+ 8825 51
= 12754 1
+ 51 11275
+ 51 11243
= 12757 216
refl 12756
law 12759
subst 12758 11275 216 11277 12760
spec 10677 51 11271
subst 12755 12756 12516 12761 12762
s 216
= 1 12754
+ 216 0
s 12766
+ 8825 0
s 12768
= 12769 193
add0 216
law 12771
refl 12767
law 12773
subst 12770 12766 216 12772 12774
addS 216 0
law 12776
subst 12755 12767 12764 12775 12777
refl 12753
law 12779
subst 12765 12753 12764 12778 12780
= 12047 193
refl 12751
law 12783
subst 12782 193 216 11294 12784
subst 12752 12764 12753 12781 12785
subst 12752 12753 12516 12763 12786
* 12751 12680
refl 12788
law 12789
subst 12750 12751 12516 12787 12790
subst 12051 12681 12518 12748 12791
subst 12051 12518 12059 12678 12792
subst 12051 12059 12062 12515 12793
subst 12045 193 5 12046 12794
mp 12038 12039 12795
intro 12796
mp 12035 1207 12797
intro 12798
gen 12799
mp 196 12028 12800
intro 12801
dne 12802
intro 12803
gen 12804
mp 347 12026 12805
intro 12806
spec 198 1 1207
imp 4308 89
imp 229 12809
spec 189 0 1207
spec 12810 1 12811
mp 229 12812 1207
subst 7434 1 0 1207 7557
mp 4308 12813 12814
intro 12815
mp 192 12808 12816
intro 12817
gen 12818
mp 338 12807 12819
intro 12820
imp 316 89
all 12822
= 7238 17
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
imp 616 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
* 193 5
spec 300 12834 1207
spec 12833 17 12835
imp 624 89
all 12837
imp 12838 89
spec 12837 1 1207
imp 7245 624
* 381 1
+ 12842 5
= 12843 512
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 6171 12848
imp 12849 89
imp 12850 6568
all 12851
= 309 519
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
imp 307 12857
imp 12858 89
= 519 318
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 307 12864
imp 12865 89
imp 12859 12866
all 12867
all 12868
spec 329 112 1207
spec 12869 17 12870
spec 12852 5 12871
spec 12841 1 12872
mp 316 12873 1207
mp 325 12840 12874
intro 12875
mp 12839 1207 12876
intro 12877
gen 12878
mp 12823 12836 12879
intro 12880
dne 12881
gen 12882
gen 12883
gen 12884
mp 336 12821 12885
intro 12886
mp 315 1207 7368
intro 12888
dne 12889
mp 307 1207 12890
mp 313 1207 1207
intro 12892
intro 12893
mp 315 1207 12894
intro 12895
dne 12896
spec 464 1 1207
= 364 1
= 1 7381
subst 12900 309 127 1207 7392
subst 12899 309 318 7393 12901
mp 319 12898 12902
intro 12903
mp 466 1207 12904
intro 12905
gen 12906
mp 312 12897 12907
intro 12908
dne 12909
mp 322 12891 12910
intro 12911
intro 12912
gen 12913
gen 12914
gen 12915
gen 12916
mp 330 12887 12917
intro 12918
= 289 168
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
imp 287 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 299 12929
all 12930
+ 12029 5
= 12932 0
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 1376 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
ind 299
+ 58 0
= 12944 0
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
imp 220 12949
imp 12950 89
spec 12940 0 1207
mp 220 1207 11208
* 193 0
+ 12954 0
= 12955 0
spec 12946 0 1207
* 6 0
+ 12958 0
= 12959 1
mul0 193
law 12961
add0 12954
law 12963
subst 12960 12954 0 12962 12964
mp 12956 12957 12965
intro 12966
mp 12948 12953 12967
intro 12968
mp 12951 12952 12969
intro 12970
mp 12942 12943 12971
+ 571 5
= 12973 283
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
imp 4239 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
mp 293 1207 1207
intro 12984
intro 12985
mp 295 1207 12986
intro 12987
dne 12988
+ 7430 5
= 12990 561
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
imp 10386 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
= 6 283
imp 13001 89
s 168
+ 13003 1
= 13004 561
imp 13005 89
all 13006
imp 13007 89
+ 571 168
= 13009 283
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 13008 13014
imp 13015 89
spec 12998 6 1207
imp 11242 89
+ 946 1
= 13019 5
imp 13020 89
all 13021
imp 13022 89
imp 13018 13023
imp 1443 13024
spec 210 6 1207
spec 13025 283 13026
mp 6540 13027 1207
mp 13002 13028 1207
mp 13008 1207 13029
+ 288 6
= 13031 168
spec 13011 1 1207
+ 568 168
= 13034 1
s 289
s 7414
= 13037 193
refl 13036
law 13039
subst 13038 289 17 1207 13040
addS 288 5
law 13042
subst 13035 13036 168 13041 13043
mp 13032 13033 13044
intro 13045
mp 13013 13030 13046
intro 13047
mp 13016 13017 13048
intro 13049
mp 13000 1207 13050
intro 13051
+ 571 0
= 13053 283
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
imp 8182 13058
imp 13059 89
spec 12998 0 1207
spec 220 112 1207
mp 8182 1207 13062
* 283 193
+ 13064 0
= 13065 168
spec 13055 193 1207
+ 7859 0
= 13068 1
+ 288 283
= 7703 1
+ 64 1
+ 64 168
= 13072 13073
= 1 561
= 1 168
refl 6
law 13077
subst 13076 6 283 1207 13078
refl 283
law 13080
subst 13075 283 6 13079 13081
+ 58 6
refl 13083
law 13084
subst 13074 6 283 13082 13085
subst 13071 13031 168 13044 13086
mulS 283 1
law 13088
add0 13064
law 13090
subst 13069 13064 13070 13089 13091
subst 13069 13070 168 13087 13092
mp 13066 13067 13093
intro 13094
mp 13057 13063 13095
intro 13096
mp 13060 13061 13097
intro 13098
mp 13000 1207 13099
intro 13100
mp 13002 13052 13101
intro 13102
dne 13103
mp 13000 1207 13104
intro 13105
gen 13106
mp 292 12989 13107
intro 13108
dne 13109
intro 13110
mp 295 1207 7592
intro 13112
dne 13113
mp 287 13111 13114
mp 12983 1207 13115
intro 13116
gen 13117
mp 298 1207 13118
intro 13119
dne 13120
intro 13121
gen 13122
mp 12931 12972 13123
gen 13124
mp 301 12919 13125
intro 13126
= 8 283
imp 13128 89
all 13129
imp 13130 89
imp 13131 268
imp 229 13132
all 13133
imp 13134 272
imp 13135 89
imp 13136 89
imp 229 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 280 13142
all 13143
= 8 0
imp 13145 89
all 13146
imp 13147 89
imp 13148 268
imp 229 13149
all 13150
imp 13151 200
imp 13152 89
imp 13153 89
imp 229 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
ind 280
= 59 168
imp 13161 89
all 13162
imp 13163 89
imp 13148 13164
imp 229 13165
all 13166
imp 102 89
imp 13167 13168
imp 13169 89
imp 13170 89
imp 220 13171
imp 13172 89
spec 13157 193 1207
= 216 0
imp 13175 89
all 13176
imp 13177 89
spec 181 0 1207
imp 108 229
imp 225 13180
all 13181
spec 125 51 1207
spec 13182 1 13183
spec 13181 0 13184
mp 229 13185 1207
mp 13148 13186 1207
mp 13178 13179 13187
intro 13188
dne 13189
intro 13190
intro 13191
gen 13192
mp 13167 1207 13193
mp 102 13194 7220
intro 13195
mp 13170 12953 13196
intro 13197
mp 13173 13174 13198
intro 13199
mp 13159 13160 13200
imp 4232 268
imp 229 13202
all 13203
imp 635 89
imp 13204 13205
imp 13206 89
imp 13207 89
imp 229 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
* 5 168
= 216 13214
imp 13215 89
all 13216
imp 13217 89
* 17 283
= 59 13219
imp 13220 89
all 13221
imp 13222 89
imp 13131 13223
imp 229 13224
all 13225
= 113 13214
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 13226 13231
imp 13232 89
imp 13233 89
imp 13218 13234
imp 13235 89
spec 13211 12493 1207
= 216 168
imp 13238 89
all 13239
imp 13240 89
spec 236 1 1207
spec 235 6 13242
mp 229 13243 1207
spec 220 5 1207
mp 13241 13244 13245
mp 13218 1207 13246
imp 13076 89
= 70 112
imp 13249 89
all 13250
imp 13251 89
= 70 148
imp 13253 89
all 13254
imp 13255 89
imp 13252 13256
spec 249 1 1207
spec 248 5 13258
spec 13257 168 13259
imp 363 416
imp 229 13261
spec 13262 1 1207
mp 229 13263 1207
spec 251 17 10508
spec 209 168 7965
mp 13131 13266 1207
mp 13248 13267 1207
mp 287 13265 13268
mp 264 13264 13269
mp 268 13260 13270
mp 13223 1207 13271
intro 13272
= 64 13214
spec 13221 5 1207
= 10631 13219
subst 7434 1 168 1207 7557
* 1 283
= 288 13278
spec 66 168 1207
spec 13279 5 13280
subst 13276 168 1 13277 13281
mp 13274 13275 13282
intro 13283
mp 13223 1207 13284
intro 13285
mp 13248 13273 13286
intro 13287
dne 13288
intro 13289
intro 13290
gen 13291
mp 13226 1207 13292
= 8 13214
imp 13294 89
all 13295
imp 13296 89
spec 3480 1 3481
spec 8128 12493 13298
mp 121 13299 1207
spec 259 1 1207
spec 258 6 13301
mp 13241 13302 13245
mp 13297 13300 13303
mp 13230 13293 13304
intro 13305
mp 13233 13247 13306
intro 13307
mp 13236 13237 13308
intro 13309
intro 13310
mp 121 1207 1207
intro 13312
intro 13313
mp 273 1207 13314
intro 13315
dne 13316
mp 121 13311 13317
intro 13318
mp 271 1207 1207
intro 13320
intro 13321
mp 273 1207 13322
intro 13323
dne 13324
mp 271 13319 13325
intro 13326
mp 274 1207 1207
intro 13328
intro 13329
mp 276 1207 13330
intro 13331
dne 13332
mp 274 13327 13333
intro 13334
mp 276 1207 6497
intro 13336
dne 13337
mp 229 13335 13338
intro 13339
mp 277 13340 1207
mp 13213 1207 13341
intro 13342
gen 13343
mp 279 1207 13344
intro 13345
dne 13346
intro 13347
gen 13348
mp 13144 13201 13349
gen 13350
mp 282 13127 13351
intro 13352
+ 8662 1
= 13354 69
imp 13355 89
all 13356
imp 13357 89
= 25 8662
imp 13359 89
all 13360
imp 13361 89
= 113 9512
imp 13363 89
all 13364
imp 13365 89
+ 9512 1
= 13367 5
imp 13368 89
all 13369
imp 13370 89
imp 13371 121
imp 13366 13372
spec 8129 8659 8130
spec 13373 59 13374
= 5 8659
spec 7972 8659 7973
= 1 8662
refl 8659
law 13379
subst 13378 8659 5 8685 13380
mp 13376 13377 13381
mp 13362 13375 13382
= 13367 148
imp 13384 89
all 13385
imp 13386 89
imp 229 13387
imp 1215 13388
= 147 9523
imp 13390 89
all 13391
imp 13392 89
imp 108 13393
imp 1219 13394
all 13395
= 761 112
imp 13397 89
all 13398
imp 13399 89
* 364 17
+ 13401 1
= 13402 148
imp 13403 89
all 13404
imp 13405 89
imp 108 13406
imp 13400 13407
all 13408
all 13409
spec 157 5 1207
spec 13410 5 13411
spec 13396 51 13412
spec 13389 1 13413
mp 6532 13414 6534
mp 229 13415 1207
mp 13358 13383 13416
intro 13417
gen 13418
gen 13419
mp 260 13353 13420
intro 13421
+ 11245 1
= 13423 11243
imp 13424 89
all 13425
imp 13426 89
= 9390 18
imp 13428 89
all 13429
imp 13430 89
imp 13431 8126
all 13432
spec 166 5 1207
spec 13433 1 13434
spec 164 51 13435
= 169 11243
imp 13437 89
all 13438
imp 13439 89
= 13423 168
imp 13441 89
all 13442
imp 13443 89
+ 9675 1
= 13445 283
imp 13446 89
all 13447
imp 13448 89
= 13445 5
imp 13450 89
all 13451
imp 13452 89
imp 1443 13453
imp 13449 13454
+ 8838 1
= 13456 17
imp 13457 89
all 13458
imp 13459 89
= 13456 5
imp 13461 89
all 13462
imp 13463 89
imp 108 13464
imp 13460 13465
all 13466
spec 125 11243 1207
spec 13467 6 13468
spec 13455 11275 13469
= 11243 6
imp 11247 13453
spec 110 11243 1207
spec 13472 6 13473
subst 13076 6 8825 11264 13078
subst 11247 8825 6 13475 11244
mp 13471 13474 13476
mp 13444 13470 13477
= 7 11243
imp 13479 89
all 13480
imp 13481 89
= 665 168
imp 13483 89
all 13484
imp 13485 89
imp 186 1443
imp 13486 13487
spec 6598 193 6599
spec 13488 11275 13489
mp 173 13490 1207
= 193 11275
imp 11274 186
spec 110 193 1207
spec 13493 11275 13494
subst 11278 11275 216 11277 11292
subst 11274 216 11275 13496 11294
mp 13492 13495 13497
mp 13482 13491 13498
mp 13440 13478 13499
mp 13427 13436 13500
intro 13501
gen 13502
gen 13503
mp 253 13422 13504
intro 13505
= 9170 348
imp 13507 89
all 13508
imp 13509 89
* 112 64
= 13511 69
spec 13508 64 1207
* 127 9322
= 13514 1
* 238 5
* 9523 17
= 13517 10631
refl 13516
law 13519
subst 13518 238 17 1207 13520
= 1 13517
spec 10032 1 10033
spec 9558 5 13523
subst 13522 13516 13511 13524 13520
subst 13515 13516 69 13521 13525
mp 13512 13513 13526
intro 13527
mp 13510 1207 13528
intro 13529
gen 13530
mp 241 1207 13531
intro 13532
dne 13533
intro 13534
gen 13535
gen 13536
gen 13537
mp 250 13506 13538
intro 13539
+ 10803 1
= 13541 69
imp 13542 89
all 13543
imp 13544 89
= 216 10803
imp 13546 89
all 13547
imp 13548 89
= 13541 5
imp 13550 89
all 13551
imp 13552 89
imp 13553 229
imp 13549 13554
spec 13182 10803 13183
spec 13555 59 13556
= 51 10803
imp 3859 229
spec 110 51 1207
spec 13559 10803 13560
= 1 10803
refl 10803
law 13563
subst 13562 10803 51 10818 13564
mp 13558 13561 13565
mp 13549 13557 13566
= 13541 148
imp 13568 89
all 13569
imp 13570 89
imp 229 13571
imp 493 13572
= 8193 9523
imp 13574 89
all 13575
imp 13576 89
imp 108 13577
imp 359 13578
all 13579
spec 8208 5 8209
spec 13580 51 13581
spec 13573 1 13582
mp 225 13583 1207
mp 229 13584 1207
mp 13545 13567 13585
intro 13586
intro 13587
gen 13588
gen 13589
mp 237 13540 13590
intro 13591
imp 97 220
spec 175 0 1207
spec 13593 1 13594
mp 97 13595 1451
gen 13596
mp 221 13592 13597
intro 13598
spec 6598 1 6599
spec 1445 5 13600
spec 6974 1 6975
mp 108 13602 1207
mp 187 13603 1207
mp 186 13601 13604
mp 204 13605 1207
mp 6584 6585 13606
intro 13607
dne 13608
intro 13609
intro 13610
gen 13611
gen 13612
mp 215 13599 13613
intro 13614
mp 192 12808 1207
= 562 112
imp 13617 89
all 13618
imp 13619 89
spec 13618 1 1207
+ 561 5
= 13622 1
= 1 133
refl 135
law 13625
subst 13624 135 17 1207 13626
subst 8476 17 135 13627 8483
= 13622 128
+ 51 6317
+ 112 193
+ 127 6
= 1 13632
= 13632 1
+ 112 216
+ 127 8825
= 13636 1
+ 51 113
+ 51 6108
= 13639 216
spec 9063 1 9064
refl 13638
law 13642
subst 13640 113 6317 13641 13643
+ 127 216
+ 51 128
= 13645 13646
spec 9075 51 9076
spec 13647 1 13648
subst 13637 13638 13630 13644 13649
= 13632 128
refl 13631
law 13652
subst 13651 193 216 11294 13653
subst 13634 13635 13630 13650 13654
subst 13633 13631 13630 13655 13653
+ 9467 1
+ 8808 5
= 13658 1
+ 8808 1
= 13660 13646
spec 10678 112 10679
spec 13661 1 13662
subst 13659 13638 13630 13644 13663
= 13622 13
refl 665
law 13666
subst 13665 283 9467 9693 13667
subst 13623 13657 13630 13664 13668
subst 13623 13630 13631 13656 13669
subst 13629 193 5 12046 13670
subst 13623 135 17 13628 13671
mp 1436 13621 13672
intro 13673
mp 13620 1207 13674
intro 13675
gen 13676
mp 196 13616 13677
intro 13678
dne 13679
mp 1439 1207 13680
intro 13681
= 112 1
= 112 113
= 1 9679
refl 11250
law 13686
subst 13685 11250 17 11664 13687
subst 13684 0 1 12814 13688
subst 13683 25 5 1207 13689
mp 37 1207 13690
intro 13691
dne 13692
mp 1439 1207 13693
intro 13694
mp 192 13682 13695
intro 13696
dne 13697
mp 1439 1207 13698
intro 13699
gen 13700
mp 107 1207 13701
intro 13702
dne 13703
intro 13704
intro 13705
gen 13706
gen 13707
mp 211 13615 13708
intro 13709
imp 186 89
= 8 168
imp 13712 89
all 13713
imp 13714 89
imp 13711 13715
all 13716
imp 206 13717
all 13718
imp 97 89
imp 13720 13148
all 13721
ind 206
mp 97 1207 1451
intro 13724
dne 13725
intro 13726
gen 13727
mp 13722 13723 13728
= 25 283
imp 13730 89
all 13731
imp 13732 89
spec 175 1 1207
spec 174 17 13734
imp 13205 363
spec 13736 1 1207
spec 3448 1 3449
mp 121 13738 1207
subst 3439 193 5 12046 13739
mp 1439 1207 13740
intro 13741
mp 272 13737 13742
mp 264 13735 13743
subst 4232 193 5 12046 13744
mp 13733 1207 13745
intro 13746
gen 13747
mp 196 13616 13748
intro 13749
dne 13750
mp 13715 1207 13751
intro 13752
spec 97 6 1207
subst 13131 0 1 12814 13754
mp 13715 1207 13755
intro 13756
mp 192 13753 13757
intro 13758
dne 13759
intro 13760
gen 13761
intro 13762
gen 13763
mp 13719 13729 13764
mp 207 13710 13765
intro 13766
= 193 0
imp 13768 89
= 6 193
imp 13770 89
all 13771
imp 13772 89
imp 13769 13773
imp 198 13774
all 13775
= 0 0
imp 13777 89
= 0 193
imp 13779 89
all 13780
imp 13781 89
imp 13778 13782
ind 198
refl 0
law 13785
mp 13777 1207 13786
intro 13787
dne 13788
intro 13789
mp 13783 13784 13790
= 193 193
spec 13771 1 1207
refl 193
law 13794
mp 13792 13793 13795
intro 13796
intro 13797
intro 13798
gen 13799
mp 13776 13791 13800
mp 199 13767 13801
intro 13802
mp 186 13601 1207
spec 110 1 1207
spec 109 5 13805
subst 5375 5 1 1207 5467
mp 7434 13806 13807
mp 204 13804 13808
mp 6584 6585 13809
intro 13810
intro 13811
gen 13812
gen 13813
mp 190 13803 13814
intro 13815
nz 1
law 13817
+ 5 193
= 13819 11248
+ 1 6
= 13821 11280
= 6 0
imp 13822 13823
+ 1 168
= 13825 13
= 168 5
imp 13826 13827
all 13828
spec 46 193 1207
spec 13829 0 13830
spec 13824 5 13831
+ 17 6
= 13833 1
= 1 11250
refl 11248
law 13836
subst 13835 11248 5 11254 13837
subst 11226 5 11248 13838 1207
+ 17 8825
= 13840 1
+ 17 216
= 13842 11236
spec 8916 51 8917
spec 13843 1 13844
subst 13841 10159 11223 11234 13845
= 13833 25
refl 13819
law 13848
subst 13847 193 216 11294 13849
subst 13834 10158 11223 13846 13850
subst 13834 11223 7 11269 13851
subst 13834 7 11248 13839 13852
mp 13820 13832 13853
mp 13768 13818 13854
mp 89 1207 13855
intro 13856
gen 13857
mp 179 1207 13858
intro 13859
dne 13860
intro 13861
gen 13862
mp 182 13816 13863
intro 13864
spec 13484 1 1207
+ 283 5
= 13867 193
= 1 135
refl 25
law 13870
subst 13869 25 5 1207 13871
subst 5375 5 25 13872 5467
= 13867 1
+ 51 42
s 25
s 135
= 1 13877
= 13877 1
+ 42 51
+ 5 112
+ 13881 51
= 13882 1
+ 1 11227
spec 10160 17 10162
+ 1 11245
+ 5 9675
= 13887 8
refl 13886
law 13889
subst 13888 11245 11227 11659 13890
+ 13881 1
= 13892 8914
spec 22 17 8608
spec 13893 51 13894
subst 13883 13886 13884 13891 13895
subst 13883 13884 13875 13885 13896
s 42
= 1 13882
+ 42 0
s 13900
+ 13881 0
s 13902
= 13903 193
add0 42
law 13905
refl 13901
law 13907
subst 13904 13900 42 13906 13908
addS 42 0
law 13910
subst 13883 13901 13898 13909 13911
refl 13880
law 13913
subst 13899 13880 13898 13912 13914
= 13877 193
spec 6318 1 6319
refl 13876
law 13918
subst 13916 25 42 13917 13919
subst 13879 13898 13880 13915 13920
subst 13879 13880 13875 13897 13921
subst 13878 13876 13875 13922 13919
+ 9467 5
= 13924 1
+ 51 135
= 13926 216
refl 11236
law 13928
subst 13927 25 42 13917 13929
= 13657 13638
spec 10678 17 10679
spec 13931 1 13932
subst 13925 11236 13875 13930 13933
= 13867 13
refl 169
law 13936
subst 13935 168 11227 11674 13937
subst 13874 11235 13875 13934 13938
subst 13874 13875 13876 13923 13939
subst 13868 25 5 13873 13940
mp 170 13866 13941
intro 13942
mp 13486 1207 13943
intro 13944
gen 13945
mp 107 1207 13946
intro 13947
dne 13948
intro 13949
gen 13950
gen 13951
mp 176 13865 13952
intro 13953
spec 130 1 1207
+ 113 5
= 13956 18
= 9390 113
= 6108 112
imp 13958 13959
= 5927 8
= 5926 5
imp 13961 13962
all 13963
spec 40 113 1207
spec 13964 17 13965
spec 13960 5 13966
+ 6108 17
= 13968 1
+ 1 13881
+ 133 5
= 1 13971
= 13971 1
+ 17 127
+ 13974 5
= 13975 1
+ 5 6317
spec 32 112 8932
+ 17 6108
= 13979 25
refl 8914
law 13981
subst 13980 113 6317 13641 13982
+ 13974 1
+ 17 128
= 13984 13985
spec 8565 112 8566
spec 13986 1 13987
subst 13976 8914 13977 13983 13988
subst 13976 13977 13970 13978 13989
= 13971 13
spec 9063 5 9064
refl 159
law 13993
subst 13991 135 13881 13992 13994
subst 13973 13892 13970 13990 13995
subst 13972 159 13970 13996 13994
+ 6317 5
+ 5 127
+ 13999 17
= 14000 1
+ 1 135
+ 5 133
= 14003 8
refl 14002
law 14005
subst 14004 135 13881 13992 14006
+ 13999 1
= 14008 9084
spec 22 112 8608
spec 14009 5 14010
subst 14001 14002 13970 14007 14011
= 13968 42
refl 13956
law 14014
subst 14013 113 6317 13641 14015
subst 13969 13998 13970 14012 14016
subst 13969 13970 159 13997 14017
subst 13969 159 18 1207 14018
mp 13957 13967 14019
mp 114 13955 14020
intro 14021
mp 132 1207 14022
intro 14023
gen 14024
mp 162 1207 14025
intro 14026
dne 14027
intro 14028
gen 14029
gen 14030
gen 14031
mp 167 13954 14032
intro 14033
+ 4593 1
= 14035 146
imp 14036 89
all 14037
imp 14038 89
+ 4595 1
= 14040 4593
imp 14041 89
all 14042
imp 14043 89
+ 9298 9170
+ 4593 14045
= 14046 146
spec 14042 14045 1207
+ 9323 64
+ 4595 14049
= 14050 9816
= 1 8445
refl 475
law 14053
subst 14052 475 127 1207 14054
subst 7383 127 475 14055 7385
* 8445 5
+ 9323 14057
+ 4595 14058
* 8445 1
= 14059 14060
= 1 6108
refl 113
law 14063
subst 14062 113 17 1207 14064
subst 8476 17 113 14065 8483
= 14059 1
+ 9298 9438
+ 8489 14068
+ 64 14069
* 475 113
* 8445 6108
= 1 14072
= 14072 1
+ 5 364
* 14075 6317
+ 17 512
* 14077 13999
= 14078 1
+ 64 9298
+ 8489 9438
+ 14080 14081
+ 9322 9323
* 127 512
+ 8508 14084
+ 14083 14085
= 14086 1
+ 9298 14081
+ 64 14088
+ 9323 14085
+ 9322 14090
= 14091 9341
+ 9323 8535
+ 8508 10663
= 14093 14094
spec 11718 8489 11719
spec 14095 9438 14096
refl 14089
law 14098
subst 14092 14088 14069 14097 14099
+ 14083 1
+ 9322 10663
= 14101 14102
spec 9458 9298 9459
spec 14103 14081 14104
subst 14087 14089 14070 14100 14105
* 5 6317
* 364 6317
+ 14107 14108
* 17 13999
* 512 13999
+ 14110 14111
= 14112 1
+ 14080 14108
+ 14083 14111
= 14115 14101
= 14111 1
+ 5148 4593
+ 9144 4595
= 14119 1
+ 8489 4593
+ 8508 4595
= 14122 8535
spec 9151 112 9152
refl 14121
law 14125
subst 14123 4593 9438 14124 14126
= 14119 5373
refl 14118
law 14129
subst 14128 5148 8489 9153 14130
subst 14120 14121 14081 14127 14131
* 512 8
+ 9144 9150
= 14133 14134
* 519 8
* 519 5
+ 14137 11861
= 14136 14138
all 14139
spec 74 364 1207
spec 14140 1 14141
spec 14135 112 14142
subst 14117 14118 14081 14132 14143
refl 14114
law 14145
subst 14116 14108 14081 14144 14146
+ 1 14111
= 14112 14148
= 14110 1
+ 59 9298
+ 69 9323
= 14152 11538
refl 14151
law 14154
subst 14153 59 64 10723 14155
spec 8676 1 8677
spec 72 112 14157
subst 14150 14151 14080 14156 14158
refl 14109
law 14160
subst 14149 14107 14080 14159 14161
subst 14113 14114 14082 14147 14162
* 14077 1
+ 70 9150
= 14164 14165
* 135 1
+ 238 59
= 14167 14168
all 14169
spec 80 5 1207
spec 14170 364 14171
spec 14166 6317 14172
subst 14079 14109 14082 14163 14173
subst 14079 14082 14070 14106 14174
* 14075 113
* 14077 6108
= 14177 14164
refl 14176
law 14179
subst 14178 113 6317 13641 14180
* 1 6108
= 14072 14182
spec 8770 5 8771
refl 14071
law 14185
subst 14183 475 14075 14184 14186
subst 14074 14176 14076 14181 14187
subst 14074 14076 14070 14175 14188
subst 14073 14071 14070 14189 14186
+ 8489 9298
+ 64 14191
+ 9438 14192
+ 8508 9323
+ 9322 14194
+ 14084 14195
= 14196 1
+ 9438 14191
+ 64 14198
+ 14084 14194
+ 9322 14200
= 14201 9341
= 14200 1
+ 9438 9298
+ 8489 14204
+ 14084 9323
+ 8508 14206
= 14207 8535
+ 14084 1
+ 1 14084
= 14209 14210
spec 15 9438 1207
spec 14211 9298 14212
refl 14205
law 14214
subst 14208 14204 14068 14213 14215
+ 14084 8535
+ 8508 14209
= 14217 14218
* 364 519
+ 14220 8
+ 14220 1
+ 5 14222
= 14221 14223
all 14224
spec 34 9438 1207
spec 14225 8489 14226
spec 14219 9298 14227
subst 14203 14205 14069 14216 14228
refl 14199
law 14230
subst 14202 14198 14069 14229 14231
+ 14084 9341
+ 9322 14209
= 14233 14234
spec 14225 64 14226
spec 14235 14191 14236
subst 14197 14199 14070 14232 14237
* 475 1
+ 9298 14239
+ 9438 14240
+ 14084 14058
= 14242 14209
= 14058 1
+ 64 8489
+ 9298 14245
+ 9322 8508
+ 9323 14247
= 14248 1
+ 9298 8489
+ 64 14250
+ 9323 8508
+ 9322 14252
= 14253 9341
spec 11539 8489 11540
refl 14251
law 14256
subst 14254 14250 14191 14255 14257
+ 9323 9341
= 14259 14102
spec 11718 64 11719
spec 14260 8489 14261
subst 14249 14251 14192 14258 14262
= 14058 10663
= 14057 1
* 14075 1
* 14077 5
= 14267 1
+ 59 5148
+ 69 9144
= 14270 1
+ 64 5148
+ 9322 9144
= 14273 9341
refl 14272
law 14275
subst 14274 5148 8489 9153 14276
= 14270 9157
refl 14269
law 14279
subst 14278 59 64 10723 14280
subst 14271 14272 14245 14277 14281
spec 14166 1 14172
subst 14268 14269 14245 14282 14283
= 14057 64
refl 14239
law 14286
subst 14285 475 14075 14184 14287
subst 14265 14266 14245 14284 14288
refl 14240
law 14290
subst 14264 14239 14245 14289 14291
subst 14244 14246 14192 14263 14292
refl 14241
law 14294
subst 14243 14240 14192 14293 14295
+ 1 14058
= 14059 14297
+ 4593 14240
refl 14299
law 14300
subst 14298 4593 9438 14124 14301
subst 14067 14241 14193 14296 14302
subst 14067 14193 14070 14238 14303
subst 14067 14070 14071 14190 14304
subst 14061 113 17 14066 14305
subst 14051 475 127 14056 14306
mp 14047 14048 14307
intro 14308
mp 14044 1207 14309
intro 14310
gen 14311
mp 116 1207 14312
intro 14313
dne 14314
mp 14039 1207 14315
intro 14316
gen 14317
mp 131 1207 14318
intro 14319
dne 14320
intro 14321
intro 14322
gen 14323
gen 14324
gen 14325
gen 14326
mp 158 14034 14327
intro 14328
+ 364 112
+ 14330 1
= 14331 133
imp 14332 89
all 14333
imp 14334 89
+ 512 127
+ 14336 1
= 14337 14330
imp 14338 89
all 14339
imp 14340 89
+ 14330 8
= 14342 133
spec 14339 8 1207
+ 14336 18
= 14345 6317
+ 8445 1
= 14345 14347
= 14345 1
+ 112 364
+ 5 14350
+ 1 14351
+ 475 113
+ 8445 6108
= 1 14354
= 14354 1
+ 14075 6317
+ 14077 13999
= 14358 1
+ 1 14350
+ 5 14360
spec 32 14350 8932
+ 364 6317
+ 5 14363
+ 512 13999
+ 17 14365
= 14366 25
= 14365 1
+ 1 14330
+ 5 14336
= 14370 8
spec 8770 112 8771
refl 14369
law 14373
subst 14371 14330 14350 14372 14374
+ 512 8
+ 5 6017
= 14376 14377
+ 519 8
+ 5 5167
= 14379 14380
all 14381
spec 34 364 1207
spec 14382 1 14383
spec 14378 112 14384
subst 14368 14369 14360 14375 14385
refl 14364
law 14387
subst 14367 14363 14360 14386 14388
+ 14077 1
+ 17 6017
= 14390 14391
spec 8565 364 8566
spec 14392 6317 14393
subst 14359 14364 14361 14389 14394
subst 14359 14361 14352 14362 14395
+ 14075 113
+ 14077 6108
= 14398 14390
refl 14397
law 14400
subst 14399 113 6317 13641 14401
+ 1 6108
= 14354 14403
refl 14353
law 14405
subst 14404 475 14075 14184 14406
subst 14356 14397 14357 14402 14407
subst 14356 14357 14352 14396 14408
subst 14355 14353 14352 14409 14406
+ 14350 13
+ 127 512
+ 14412 8617
= 14413 1
+ 1 14075
+ 112 14415
+ 5 14077
+ 127 14417
= 14418 1
+ 112 14075
+ 1 14420
+ 127 14077
+ 5 14422
= 14423 8
+ 127 25
= 14425 13985
spec 9075 5 9076
spec 14426 364 14427
refl 14421
law 14429
subst 14424 14420 14351 14428 14430
spec 9085 14075 9086
subst 14419 14421 14352 14431 14432
+ 364 13
+ 112 14434
+ 512 8617
+ 127 14436
= 14437 128
= 14436 1
+ 1 475
+ 5 8445
= 14441 8
refl 14440
law 14443
subst 14442 475 14075 14184 14444
spec 14378 5 14384
subst 14439 14440 14415 14445 14446
refl 14435
law 14448
subst 14438 14434 14415 14447 14449
+ 14412 1
+ 127 6017
= 14451 14452
+ 475 1
= 14454 9072
all 14455
spec 23 112 1207
spec 14456 364 14457
spec 14453 13 14458
subst 14414 14435 14416 14450 14459
subst 14414 14416 14352 14433 14460
+ 14350 8
+ 14412 18
= 14463 14451
refl 14462
law 14465
subst 14464 8 13 8874 14466
+ 1 18
= 14345 14468
refl 14342
law 14470
subst 14469 14330 14350 14372 14471
subst 14349 14462 14411 14467 14472
subst 14349 14411 14352 14461 14473
subst 14349 14352 14353 14410 14474
subst 14348 113 17 14066 14475
subst 14346 475 127 14056 14476
mp 14343 14344 14477
intro 14478
mp 14341 1207 14479
intro 14480
gen 14481
mp 116 1207 14482
intro 14483
dne 14484
mp 14335 1207 14485
intro 14486
gen 14487
mp 131 1207 14488
intro 14489
dne 14490
intro 14491
intro 14492
gen 14493
gen 14494
gen 14495
gen 14496
mp 145 14329 14497
intro 14498
= 9083 17
spec 13398 8 1207
+ 364 18
= 14502 1
= 14502 13
= 1 5926
subst 14505 6108 112 1207 6115
subst 5151 112 6108 14506 5273
+ 1 13999
+ 5926 5
= 1 14509
= 14509 1
+ 6314 5
= 14512 1
+ 5 7416
spec 32 127 8932
+ 17 475
= 14516 25
spec 8839 1 8840
refl 9084
law 14519
subst 14517 128 7416 14518 14520
+ 6314 1
+ 17 761
= 14522 14523
spec 8565 127 8566
spec 14524 1 14525
subst 14513 9084 14514 14521 14526
subst 14513 14514 14508 14515 14527
= 14509 13
spec 8839 5 8840
refl 9390
law 14531
subst 14529 6108 13999 14530 14532
subst 14511 14008 14508 14528 14533
subst 14510 9390 14508 14534 14532
+ 127 13
+ 364 8617
= 14537 1
+ 5 5926
= 14539 8
refl 14403
law 14541
subst 14540 6108 13999 14530 14542
all 14378
spec 34 127 1207
spec 14544 1 14545
spec 9074 5 14546
subst 14538 14403 14508 14543 14547
= 14502 761
refl 9083
law 14550
subst 14549 8 13 8874 14551
subst 14503 14536 14508 14548 14552
subst 14503 14508 9390 14535 14553
subst 14504 6108 112 14507 14554
subst 14503 113 17 14066 14555
mp 14500 14501 14556
intro 14557
mp 13400 1207 14558
intro 14559
gen 14560
mp 116 1207 14561
intro 14562
dne 14563
mp 8126 1207 14564
intro 14565
gen 14566
mp 116 1207 14567
intro 14568
dne 14569
intro 14570
intro 14571
gen 14572
gen 14573
gen 14574
mp 126 14499 14575
intro 14576
= 11248 1
spec 106 0 1207
= 11250 1
subst 14580 5 1 1207 11254
mp 14578 14579 14581
intro 14582
intro 14583
gen 14584
gen 14585
mp 111 14577 14586
intro 14587
= 11275 193
spec 100 51 1207
= 1 6
subst 14591 193 216 11294 13795
subst 11279 216 193 14592 11277
mp 14589 14590 14593
intro 14594
gen 14595
mp 103 14588 14596
intro 14597
spec 95 1 1207
spec 3 1 1207
mp 3 14599 14600
intro 14601
gen 14602
mp 98 14598 14603
intro 14604
= 11280 1
spec 90 0 1207
mp 14606 14607 11284
intro 14608
gen 14609
mp 93 14605 14610
intro 14611
* 69 193
* 5 193
* 17 14614
= 14613 14615
imp 84 14616
all 14617
* 59 0
* 1 0
* 5 14620
= 14619 14621
ind 84
* 69 0
= 14624 1
* 5 0
* 17 0
= 14627 70
= 1 14626
mul0 1
law 14630
refl 14620
law 14632
subst 14629 14620 0 14631 14633
refl 14626
law 14635
subst 14628 0 14620 14634 14636
= 1 14627
mul0 5
law 14639
subst 14638 14626 0 14640 14636
subst 4308 14626 14621 14637 14641
mul0 59
law 14643
subst 14625 0 14621 14642 14644
mp 14622 14623 14645
* 348 6
= 14647 1
+ 82 69
* 348 5
+ 14650 348
= 14651 1
+ 83 69
+ 11968 348
= 14654 1
+ 59 5
* 17 14656
+ 69 17
* 112 14658
= 14659 238
* 17 6
= 1 14661
mulS 5 1
law 14663
refl 14614
law 14665
subst 14662 14614 14656 14664 14666
refl 14657
law 14668
subst 14660 14656 14614 14667 14669
= 1 14659
+ 69 1
* 112 14672
+ 11968 238
= 14673 14674
spec 9526 59 9527
spec 14675 5 14676
subst 14671 14657 14653 14677 14669
subst 14655 14657 14615 14670 14678
= 14651 11028
refl 14649
law 14681
subst 14680 82 83 1207 14682
subst 14652 14653 14615 14679 14683
mulS 69 1
law 14685
subst 14648 14649 14615 14684 14686
intro 14687
gen 14688
mp 14618 14646 14689
gen 14690
gen 14691
mp 87 14612 14692
intro 14693
+ 112 17
* 14695 5
= 14696 1
* 1 18
* 5 14695
= 14699 1
+ 10631 64
+ 9298 9322
= 14702 1
+ 70 64
+ 148 9322
+ 148 1
= 14705 14706
spec 66 1 1207
spec 65 5 14708
refl 14704
law 14710
subst 14707 64 59 14709 14711
+ 1 9322
= 14702 14713
spec 65 17 14708
refl 14701
law 14716
subst 14714 10631 70 14715 14717
subst 14703 14704 77 14712 14718
* 5 113
+ 9298 59
= 14720 14721
spec 73 17 8713
spec 14722 5 14723
subst 14700 14701 77 14719 14724
* 14695 1
* 1 14695
= 14726 14727
spec 66 18 1207
spec 14728 1 14729
subst 14697 14698 77 14725 14730
gen 14731
gen 14732
gen 14733
mp 81 14694 14734
intro 14735
* 17 13819
* 17 193
+ 69 14738
= 14737 14739
imp 72 14740
all 14741
* 5 11280
+ 59 14626
= 14743 14744
ind 72
* 17 11248
= 14747 1
= 69 1
+ 59 0
+ 69 0
= 14751 14672
refl 14750
law 14753
subst 14752 0 14626 14641 14754
= 1 14751
add0 59
law 14757
subst 14756 14750 59 14758 14754
subst 14749 14750 14744 14755 14759
= 14747 70
refl 14743
law 14762
subst 14761 11280 1 11284 14763
subst 14748 59 14744 14760 14764
mp 14745 14746 14765
* 112 13833
= 14767 1
* 17 9
s 18
* 112 14770
= 14771 1
+ 68 17
* 112 18
+ 14774 112
= 14775 1
+ 71 17
+ 348 148
+ 14778 112
= 14779 1
+ 70 17
+ 69 14781
+ 148 112
+ 348 14783
+ 348 1
= 14784 14785
* 112 6
= 1 14787
mulS 17 1
law 14789
refl 14738
law 14791
subst 14788 14738 14781 14790 14792
refl 14782
law 14794
subst 14786 14781 14738 14793 14795
+ 14778 1
+ 348 14706
= 14797 14798
+ 4601 5
+ 14800 1
+ 4601 8
= 14801 14802
all 14803
spec 23 69 1207
spec 14804 70 14805
spec 14799 17 14806
subst 14780 14782 14739 14796 14807
= 14775 6317
refl 14773
law 14810
subst 14809 68 71 1207 14811
subst 14776 14777 14739 14808 14812
mulS 17 8
law 14814
subst 14772 14773 14739 14813 14815
= 14767 238
addS 5 1
law 14818
refl 14737
law 14820
subst 14817 13819 9 14819 14821
subst 14768 14769 14739 14816 14822
intro 14823
gen 14824
mp 14742 14766 14825
gen 14826
gen 14827
mp 75 14736 14828
intro 14829
= 14614 12834
imp 65 14831
all 14832
= 14620 48
ind 65
= 14626 1
* 0 5
= 1 14837
spec 49 1 1207
refl 48
law 14840
subst 14838 48 0 14839 14841
subst 14836 0 48 14842 14631
mp 14834 14835 14843
= 14661 1
= 14658 1
+ 64 5
* 6 17
= 1 14848
spec 62 1 1207
spec 61 5 14850
refl 12834
law 14852
subst 14849 12834 14847 14851 14853
= 14658 42
refl 14656
law 14856
subst 14855 59 64 1207 14857
subst 14846 14847 12834 14854 14858
subst 14845 14656 12834 14859 14664
intro 14860
gen 14861
mp 14833 14844 14862
gen 14863
mp 67 14830 14864
intro 14865
* 6 193
+ 14614 193
= 14867 14868
imp 61 14869
all 14870
+ 14620 0
= 12954 14872
ind 61
= 12958 1
+ 14626 0
= 1 14876
add0 14620
law 14878
refl 14872
law 14880
subst 14877 14872 14620 14879 14881
subst 4308 14620 14872 14882 14634
subst 14875 0 14872 14883 12962
mp 14873 14874 14884
* 168 6
= 14886 1
+ 11503 168
= 14888 1
+ 60 6
+ 69 5
+ 14891 168
= 14892 1
+ 60 5
s 14894
+ 14891 17
s 14896
= 14897 1
+ 14656 1
s 14899
+ 14658 5
s 14901
= 14902 1
+ 14656 193
+ 14658 6
= 14905 13821
refl 14904
law 14907
subst 14906 14656 14614 14667 14908
= 1 14905
addS 14656 1
law 14911
subst 14910 14904 14900 14912 14908
subst 14903 14904 14868 14909 14913
= 14897 193
+ 14891 1
+ 14672 5
= 14916 14917
+ 445 1
+ 14785 5
= 14919 14920
all 14921
spec 29 59 1207
spec 14922 1 14923
spec 14918 5 14924
refl 14895
law 14926
subst 14915 14894 14899 14925 14927
subst 14898 14900 14868 14914 14928
addS 60 5
law 14930
subst 14893 14895 14868 14929 14931
= 14888 13825
subst 14933 58 60 1207 13085
subst 14889 14890 14868 14932 14934
mulS 6 1
law 14936
subst 14887 13083 14868 14935 14937
intro 14938
gen 14939
mp 14871 14885 14940
gen 14941
mp 63 14866 14942
intro 14943
* 51 193
= 14945 193
imp 56 14946
all 14947
* 51 0
= 14949 0
ind 56
mul0 51
law 14952
mp 14950 14951 14953
* 51 6
= 14955 1
+ 55 51
+ 9133 51
= 14958 1
+ 55 0
s 14960
+ 9133 0
s 14962
= 14963 1
s 55
s 9133
= 14966 193
refl 14965
law 14968
subst 14967 55 1 1207 14969
= 14963 193
add0 55
law 14972
refl 14961
law 14974
subst 14971 14960 55 14973 14975
subst 14964 14965 193 14970 14976
addS 55 0
law 14978
subst 14959 14961 193 14977 14979
mulS 51 1
law 14981
subst 14956 14957 193 14980 14982
intro 14983
gen 14984
mp 14948 14954 14985
mp 57 14944 14986
intro 14987
= 8659 1
+ 14620 1
+ 14626 5
= 14991 1
= 14991 13
refl 14990
law 14994
subst 14993 14620 0 14631 14995
subst 14992 2 1 14600 14996
mulS 1 0
law 14998
subst 14989 14990 1 14997 14999
gen 15000
mp 54 14988 15001
intro 15002
* 0 193
= 15004 0
imp 49 15005
all 15006
* 0 0
= 15008 0
ind 49
mul0 0
law 15011
mp 15009 15010 15012
* 0 6
= 15014 1
+ 48 0
+ 14837 0
= 15017 1
add0 48
law 15019
subst 15018 48 0 1207 15020
mulS 0 1
law 15022
subst 15015 15016 0 15021 15023
intro 15024
gen 15025
mp 15007 15013 15026
mp 50 15003 15027
intro 15028
= 113 25
imp 15030 1628
= 128 8
= 127 5
imp 15032 15033
all 15034
spec 40 17 1207
spec 15035 5 15036
spec 15031 1 15037
= 135 1
= 13881 1
spec 14 5 11276
subst 15040 13 8 15041 1207
subst 15039 42 8 15042 13917
mp 36 15038 15043
intro 15044
gen 15045
gen 15046
gen 15047
mp 47 15029 15048
intro 15049
+ 17 193
= 15051 13819
imp 15052 37
imp 38 15053
all 15054
= 11248 11280
imp 15056 104
ind 38
subst 14580 11280 1 11284 1207
subst 1250 11248 1 15059 13838
intro 15060
mp 15057 15058 15061
= 13876 9
inj 25 8
law 15064
+ 112 6
= 15066 1
subst 15067 13819 9 14819 1207
= 1 15066
addS 17 1
law 15070
refl 15051
law 15072
subst 15069 15051 13876 15071 15073
subst 13879 15051 9 15068 15074
mp 15063 15065 15075
mp 36 1207 15076
intro 15077
intro 15078
gen 15079
mp 15055 15062 15080
gen 15081
gen 15082
mp 41 15050 15083
intro 15084
+ 112 18
= 15086 1
+ 14695 5
= 15088 1
+ 8617 1
+ 17 112
+ 15091 1
= 15092 9368
spec 8565 17 8566
spec 15093 1 15094
= 15088 13
spec 6318 5 6319
refl 19
law 15098
subst 15096 18 8617 15097 15099
subst 15089 15090 31 15095 15100
= 1 15088
+ 14695 1
= 15103 9367
spec 9392 5 9393
spec 15104 1 15105
subst 15102 19 20 15106 15099
subst 15087 19 31 15101 15107
gen 15108
gen 15109
gen 15110
mp 35 15085 15111
intro 15112
+ 17 13
+ 135 17
= 1 15115
spec 9392 1 9393
spec 8564 5 15117
refl 26
law 15119
subst 15116 26 15114 15118 15120
= 15086 113
refl 20
law 15123
subst 15122 8 13 8874 15124
subst 15087 15114 26 15121 15125
subst 15089 20 26 15126 15106
gen 15127
gen 15128
gen 15129
mp 30 15113 15130
intro 15131
+ 18 193
+ 17 13819
= 15133 15134
imp 21 15135
all 15136
+ 8 0
+ 5 11280
= 15138 15139
ind 21
+ 18 0
= 15142 1
= 18 25
= 1 11248
refl 11280
law 15146
subst 15145 11280 1 11284 15147
refl 8
law 15149
subst 15144 1 11280 15148 15150
add0 8
law 15152
subst 15143 8 15139 15151 15153
mp 15140 15141 15154
+ 14695 6
= 15156 1
s 19
s 15088
= 15159 1
s 20
s 15086
= 15162 1
+ 17 9
+ 112 14770
= 15165 113
= 1 13833
subst 15167 13819 9 14819 13849
refl 15164
law 15169
subst 15166 9 13819 15168 15170
= 1 15165
addS 17 8
law 15173
subst 15172 15164 15161 15174 15170
subst 15163 15164 15134 15171 15175
= 15159 193
refl 15158
law 15178
subst 15177 19 20 1207 15179
subst 15160 15161 15134 15176 15180
addS 18 1
law 15182
subst 15157 15158 15134 15181 15183
intro 15184
gen 15185
mp 15137 15155 15186
gen 15187
gen 15188
mp 24 15132 15189
intro 15190
= 13819 11218
imp 14 15192
all 15193
= 11280 2
ind 14
+ 0 5
= 1 15197
refl 2
law 15199
subst 15198 2 1 14600 15200
subst 14578 1 2 15201 11284
mp 15195 15196 15202
= 14770 1
s 13
= 1 11221
spec 11 1 1207
spec 10 5 15207
subst 15206 11218 15205 15208 11296
= 14770 193
refl 9
law 15211
subst 15210 8 13 1207 15212
subst 15204 15205 11218 15209 15213
subst 13834 9 11218 15214 14819
intro 15215
gen 15216
mp 15194 15203 15217
gen 15218
mp 16 15191 15219
intro 15220
+ 6 193
s 13819
= 15222 15223
imp 10 15224
all 15225
+ 193 0
= 15227 11281
ind 10
+ 6 0
= 15230 1
subst 13770 1 11280 15148 13795
add0 193
law 15233
subst 15231 193 11281 15232 15234
mp 15228 15229 15235
+ 168 6
= 15237 1
s 7
s 11224
= 15240 1
s 9
s 14770
= 15243 193
refl 15242
law 15245
subst 15244 9 13819 15168 15246
= 15240 193
refl 15239
law 15249
subst 15248 7 9 1207 15250
subst 15241 15242 15223 15247 15251
addS 6 1
law 15253
subst 15238 15239 15223 15252 15254
intro 15255
gen 15256
mp 15226 15236 15257
gen 15258
mp 12 15221 15259
intro 15260
+ 0 193
= 15262 193
imp 3 15263
all 15264
+ 0 0
= 15266 0
ind 3
add0 0
law 15269
mp 15267 15268 15270
+ 0 6
= 15272 1
s 2
s 15197
= 15275 193
refl 15274
law 15277
subst 15276 2 1 1207 15278
addS 0 1
law 15280
subst 15273 15274 193 15279 15281
intro 15282
gen 15283
mp 15265 15271 15284
mp 4 15261 15285"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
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
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n11 : Nat, ((n8 = ((n11 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((n11 + n16) = n7) → False)) → False) → (((n11 + n12) = n7) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n11) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ n11) * n9))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 + (n13 * n14))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) + (n15 + (n13 * n14)))) → False)) → False) → False)) → False))))))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n9))) → False)) → False) → (((∀ n11 : Nat, ((n8 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n9))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n11 : Nat, ((n8 = ((n11 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((n11 + n16) = n7) → False)) → False) → (((n11 + n12) = n7) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n11) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ n11) * n9))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 + (n13 * n14))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) → False)) → False) → (((∀ n16 : Nat, ((n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) + (n15 + (n13 * n14)))) → False)) → False) → False)) → False))))))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n9))) → False)) → False) → (((∀ n11 : Nat, ((n8 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n9))) + n10)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (n5 = n6)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n11 : Nat, (n8 = ((n11 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, ((n11 + n16) = n7)) → (((n11 + n12) = n7) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n11) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ n11) * n9))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 + (n13 * n14))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) + (n15 + (n13 * n14)))))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n9)))) ∧ (∃ n11 : Nat, (n8 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n9))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n10)))))))))))) → ((∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n11 : Nat, (n8 = ((n11 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, ((n11 + n16) = n7)) → (((n11 + n12) = n7) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n11) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ n11) * n9))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 + (n13 * n14))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n9)))) ∧ (∃ n16 : Nat, (n8 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) + (n15 + (n13 * n14)))))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n9)))) ∧ (∃ n11 : Nat, (n8 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n9))) + n10)))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n10)))))))))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (n5 = n6))))))))))))))) :=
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
