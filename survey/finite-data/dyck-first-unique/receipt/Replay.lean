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
+ 6 2
z
= 82 83
imp 84 10
all 85
imp 86 10
= 2 83
imp 87 88
all 89
s 83
+ 91 2
v n5
* 91 93
s 94
= 92 95
imp 96 10
all 97
imp 98 10
* 2 95
+ 100 83
= 26 101
imp 102 10
all 103
imp 104 10
imp 105 10
imp 99 106
imp 107 10
* 91 0
s 109
= 92 110
imp 111 10
all 112
imp 113 10
* 2 110
+ 115 83
= 4 116
imp 117 10
all 118
imp 119 10
imp 120 10
imp 114 121
imp 122 10
= 25 4
imp 124 10
all 125
imp 126 10
v n9
* 24 128
s 129
= 32 130
imp 131 10
all 132
imp 133 10
v n10
* 2 130
+ 136 6
= 135 137
imp 138 10
all 139
imp 140 10
imp 141 10
imp 134 142
imp 143 10
= 82 91
imp 145 10
all 146
imp 147 10
imp 144 148
imp 127 149
all 150
all 151
= 3 93
imp 153 10
all 154
imp 155 10
* 1 135
s 157
= 92 158
imp 159 10
all 160
imp 161 10
v n11
* 2 158
+ 164 83
= 163 165
imp 166 10
all 167
imp 168 10
imp 169 10
imp 162 170
imp 171 10
* 1 40
s 173
= 25 174
imp 175 10
all 176
imp 177 10
* 2 174
+ 179 14
= 128 180
imp 181 10
all 182
imp 183 10
imp 184 10
imp 178 185
imp 186 10
* 1 26
s 188
= 32 189
imp 190 10
all 191
imp 192 10
* 2 189
+ 194 6
= 33 195
imp 196 10
all 197
imp 198 10
imp 199 10
imp 193 200
imp 201 10
s 1
* 203 40
s 204
= 25 205
imp 206 10
all 207
imp 208 10
* 2 205
+ 210 14
= 128 211
imp 212 10
all 213
imp 214 10
imp 215 10
imp 209 216
imp 217 10
s 31
+ 219 2
* 203 26
s 221
= 220 222
imp 223 10
all 224
imp 225 10
* 2 222
+ 227 31
= 33 228
imp 229 10
all 230
imp 231 10
imp 232 10
imp 226 233
imp 234 10
imp 235 10
imp 218 236
imp 237 10
imp 202 238
imp 187 239
imp 172 240
imp 156 241
all 242
all 243
all 244
s 91
+ 246 2
= 247 158
imp 248 10
all 249
imp 250 10
+ 164 91
= 163 252
imp 253 10
all 254
imp 255 10
imp 256 10
imp 251 257
imp 258 10
s 24
+ 260 2
= 261 205
imp 262 10
all 263
imp 264 10
+ 210 24
= 128 266
imp 267 10
all 268
imp 269 10
imp 270 10
imp 265 271
imp 272 10
= 32 222
imp 274 10
all 275
imp 276 10
+ 227 6
= 33 278
imp 279 10
all 280
imp 281 10
imp 282 10
imp 277 283
imp 284 10
imp 285 10
imp 273 286
imp 287 10
imp 202 288
imp 187 289
imp 259 290
imp 156 291
all 292
all 293
all 294
+ 0 2
= 296 93
imp 297 10
all 298
imp 299 10
= 82 14
imp 301 10
all 302
imp 303 10
imp 202 304
imp 187 305
imp 300 306
all 307
all 308
all 309
= 3 4
imp 311 10
all 312
imp 313 10
= 6 2
imp 315 10
imp 285 316
imp 218 317
imp 314 318
all 319
all 320
all 321
* 203 33
s 323
= 25 324
imp 325 10
all 326
imp 327 10
* 2 324
+ 329 14
= 40 330
imp 331 10
all 332
imp 333 10
imp 334 10
imp 328 335
imp 336 10
* 203 93
s 338
= 32 339
imp 340 10
all 341
imp 342 10
* 2 339
+ 344 6
= 26 345
imp 346 10
all 347
imp 348 10
imp 349 10
imp 343 350
imp 351 10
imp 352 315
imp 337 353
imp 314 354
all 355
all 356
= 92 14
imp 358 10
all 359
imp 360 10
= 92 6
imp 362 10
all 363
imp 364 10
imp 361 365
imp 357 366
imp 322 367
imp 304 368
imp 310 369
imp 295 370
imp 245 371
imp 152 372
imp 123 373
imp 108 374
all 375
all 376
all 377
all 378
all 379
all 380
all 381
all 382
* 5 33
s 384
= 25 385
imp 386 10
all 387
imp 388 10
* 2 385
+ 390 14
= 40 391
imp 392 10
all 393
imp 394 10
imp 395 10
imp 389 396
imp 397 10
* 5 93
s 399
= 32 400
imp 401 10
all 402
imp 403 10
* 2 400
+ 405 6
= 26 406
imp 407 10
all 408
imp 409 10
imp 410 10
imp 404 411
imp 412 10
imp 413 315
imp 398 414
all 415
all 416
= 32 14
imp 418 10
all 419
imp 420 10
imp 361 421
imp 357 422
imp 322 423
imp 304 424
imp 417 425
all 426
all 427
all 428
all 429
all 430
all 431
s 26
* 433 128
s 434
= 25 435
imp 436 10
all 437
imp 438 10
* 2 435
+ 440 14
= 135 441
imp 442 10
all 443
imp 444 10
imp 445 10
imp 439 446
imp 447 10
* 433 33
s 449
= 32 450
imp 451 10
all 452
imp 453 10
* 2 450
+ 455 6
= 40 456
imp 457 10
all 458
imp 459 10
imp 460 10
imp 454 461
imp 462 10
imp 463 315
imp 448 464
all 465
all 466
= 296 4
imp 468 10
all 469
imp 470 10
= 3 26
imp 472 10
all 473
imp 474 10
* 203 135
s 476
= 25 477
imp 478 10
all 479
imp 480 10
* 2 477
+ 482 14
= 163 483
imp 484 10
all 485
imp 486 10
imp 487 10
imp 481 488
imp 489 10
= 32 205
imp 491 10
all 492
imp 493 10
+ 210 6
= 128 495
imp 496 10
all 497
imp 498 10
imp 499 10
imp 494 500
imp 501 10
imp 502 316
imp 490 503
imp 475 504
all 505
all 506
all 507
s 93
+ 509 2
= 510 26
imp 511 10
all 512
imp 513 10
s 509
* 515 128
s 516
= 25 517
imp 518 10
all 519
imp 520 10
* 2 517
+ 522 14
= 135 523
imp 524 10
all 525
imp 526 10
imp 527 10
imp 521 528
imp 529 10
* 515 33
s 531
= 32 532
imp 533 10
all 534
imp 535 10
* 2 532
+ 537 6
= 40 538
imp 539 10
all 540
imp 541 10
imp 542 10
imp 536 543
imp 544 10
imp 545 315
imp 530 546
imp 514 547
all 548
all 549
= 92 4
imp 551 10
all 552
imp 553 10
imp 554 354
imp 550 555
imp 508 556
imp 471 557
imp 467 558
all 559
all 560
all 561
all 562
all 563
all 564
all 565
all 566
= 296 40
imp 568 10
all 569
imp 570 10
* 1 163
s 572
= 25 573
imp 574 10
all 575
imp 576 10
v n12
* 2 573
+ 579 14
= 578 580
imp 581 10
all 582
imp 583 10
imp 584 10
imp 577 585
imp 586 10
* 1 128
s 588
= 32 589
imp 590 10
all 591
imp 592 10
* 2 589
+ 594 6
= 135 595
imp 596 10
all 597
imp 598 10
imp 599 10
imp 593 600
imp 601 10
imp 602 304
imp 587 603
imp 571 604
all 605
all 606
all 607
+ 4 2
= 609 93
imp 610 10
all 611
imp 612 10
= 3 33
imp 614 10
all 615
imp 616 10
* 203 163
s 618
= 25 619
imp 620 10
all 621
imp 622 10
* 2 619
+ 624 14
= 578 625
imp 626 10
all 627
imp 628 10
imp 629 10
imp 623 630
imp 631 10
* 203 128
s 633
= 32 634
imp 635 10
all 636
imp 637 10
* 2 634
+ 639 6
= 135 640
imp 641 10
all 642
imp 643 10
imp 644 10
imp 638 645
imp 646 10
imp 647 316
imp 632 648
imp 617 649
all 650
all 651
all 652
imp 285 421
imp 218 654
imp 314 655
imp 653 656
imp 613 657
imp 608 658
all 659
all 660
all 661
all 662
all 663
all 664
all 665
all 666
all 667
+ 14 2
= 669 0
imp 670 10
all 671
imp 672 10
= 25 634
imp 674 10
all 675
imp 676 10
+ 639 14
= 135 678
imp 679 10
all 680
imp 681 10
imp 682 10
imp 677 683
imp 684 10
= 32 324
imp 686 10
all 687
imp 688 10
+ 329 6
= 40 690
imp 691 10
all 692
imp 693 10
imp 694 10
imp 689 695
imp 696 10
imp 697 316
imp 685 698
imp 156 699
all 700
all 701
all 702
+ 5 2
= 704 93
imp 705 10
all 706
imp 707 10
s 5
* 709 40
s 710
= 25 711
imp 712 10
all 713
imp 714 10
* 2 711
+ 716 14
= 128 717
imp 718 10
all 719
imp 720 10
imp 721 10
imp 715 722
imp 723 10
* 709 26
s 725
= 32 726
imp 727 10
all 728
imp 729 10
* 2 726
+ 731 6
= 33 732
imp 733 10
all 734
imp 735 10
imp 736 10
imp 730 737
imp 738 10
imp 739 315
imp 724 740
imp 708 741
all 742
all 743
= 32 0
imp 745 10
all 746
imp 747 10
imp 314 699
all 749
all 750
all 751
imp 285 315
imp 218 753
imp 156 754
all 755
all 756
imp 757 315
imp 752 758
imp 748 759
imp 744 760
imp 703 761
imp 673 762
all 763
all 764
all 765
all 766
all 767
all 768
all 769
imp 770 10
imp 668 771
imp 772 10
imp 773 10
imp 567 774
imp 775 10
imp 776 10
imp 432 777
imp 778 10
imp 779 10
imp 383 780
imp 781 10
imp 782 10
imp 90 783
imp 784 10
imp 785 10
imp 81 786
imp 787 10"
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
= 8 0
imp 717 89
all 718
imp 719 89
imp 720 191
all 721
* 51 364
s 723
= 216 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 0
= 512 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
* 51 112
s 738
= 216 739
imp 740 89
all 741
imp 742 89
* 1 739
+ 744 0
= 127 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 743 750
imp 751 89
= 169 127
imp 753 89
all 754
imp 755 89
v n9
* 168 757
s 758
= 7 759
imp 760 89
all 761
imp 762 89
v n10
* 1 759
+ 765 5
= 764 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 763 771
imp 772 89
= 8 51
imp 774 89
all 775
imp 776 89
imp 773 777
imp 756 778
all 779
all 780
= 665 364
imp 782 89
all 783
imp 784 89
* 283 764
s 786
= 216 787
imp 788 89
all 789
imp 790 89
v n11
* 1 787
+ 793 0
= 792 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 791 799
imp 800 89
* 283 690
s 802
= 169 803
imp 804 89
all 805
imp 806 89
* 1 803
+ 808 17
= 757 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 807 814
imp 815 89
* 283 512
s 817
= 7 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 5
= 519 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
s 283
* 832 690
s 833
= 169 834
imp 835 89
all 836
imp 837 89
* 1 834
+ 839 17
= 757 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 838 845
imp 846 89
s 6
+ 848 1
* 832 512
s 850
= 849 851
imp 852 89
all 853
imp 854 89
* 1 851
+ 856 6
= 519 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 855 862
imp 863 89
imp 864 89
imp 847 865
imp 866 89
imp 831 867
imp 816 868
imp 801 869
imp 785 870
all 871
all 872
all 873
s 51
+ 875 1
= 876 787
imp 877 89
all 878
imp 879 89
+ 793 51
= 792 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 880 886
imp 887 89
s 168
+ 889 1
= 890 834
imp 891 89
all 892
imp 893 89
+ 839 168
= 757 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 894 900
imp 901 89
= 7 851
imp 903 89
all 904
imp 905 89
+ 856 5
= 519 907
imp 908 89
all 909
imp 910 89
imp 911 89
imp 906 912
imp 913 89
imp 914 89
imp 902 915
imp 916 89
imp 831 917
imp 816 918
imp 888 919
imp 785 920
all 921
all 922
all 923
= 113 364
imp 925 89
all 926
imp 927 89
imp 831 204
imp 816 929
imp 928 930
all 931
all 932
all 933
* 51 519
s 935
= 7 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 5
= 690 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
= 1 51
imp 949 950
imp 225 951
imp 934 952
imp 924 953
imp 874 954
imp 781 955
imp 752 956
imp 737 957
all 958
all 959
all 960
all 961
all 962
all 963
all 964
all 965
= 665 127
imp 967 89
all 968
imp 969 89
imp 914 187
imp 847 971
imp 970 972
all 973
all 974
all 975
* 832 519
s 977
= 169 978
imp 979 89
all 980
imp 981 89
* 1 978
+ 983 17
= 690 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
* 832 364
s 992
= 7 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 5
= 512 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
imp 1006 104
imp 991 1007
imp 970 1008
all 1009
all 1010
imp 225 229
imp 1011 1012
imp 976 1013
imp 204 1014
imp 934 1015
imp 924 1016
imp 874 1017
imp 781 1018
imp 752 1019
imp 737 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
* 561 519
s 1030
= 169 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 17
= 690 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
* 561 364
s 1045
= 7 1046
imp 1047 89
all 1048
imp 1049 89
* 1 1046
+ 1051 5
= 512 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1050 1057
imp 1058 89
imp 1059 104
imp 1044 1060
all 1061
all 1062
imp 225 379
imp 1011 1064
imp 976 1065
imp 204 1066
imp 1063 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
s 512
* 1075 757
s 1076
= 169 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 17
= 764 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
* 1075 519
s 1091
= 7 1092
imp 1093 89
all 1094
imp 1095 89
* 1 1092
+ 1097 5
= 690 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1096 1103
imp 1104 89
imp 1105 104
imp 1090 1106
all 1107
all 1108
= 113 127
imp 1110 89
all 1111
imp 1112 89
= 665 512
imp 1114 89
all 1115
imp 1116 89
* 832 764
s 1118
= 169 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 17
= 792 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
= 7 834
imp 1133 89
all 1134
imp 1135 89
+ 839 5
= 757 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1136 1142
imp 1143 89
imp 1144 187
imp 1132 1145
imp 1117 1146
all 1147
all 1148
all 1149
+ 563 1
= 1151 512
imp 1152 89
all 1153
imp 1154 89
s 563
* 1156 757
s 1157
= 169 1158
imp 1159 89
all 1160
imp 1161 89
* 1 1158
+ 1163 17
= 764 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1162 1169
imp 1170 89
* 1156 519
s 1172
= 7 1173
imp 1174 89
all 1175
imp 1176 89
* 1 1173
+ 1178 5
= 690 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
imp 1177 1184
imp 1185 89
imp 1186 104
imp 1171 1187
imp 1155 1188
all 1189
all 1190
imp 359 1008
imp 1191 1192
imp 1150 1193
imp 1113 1194
imp 1109 1195
all 1196
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
all 1203
= 113 690
imp 1205 89
all 1206
imp 1207 89
* 283 792
s 1209
= 169 1210
imp 1211 89
all 1212
imp 1213 89
v n12
* 1 1210
+ 1216 17
= 1215 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1214 1222
imp 1223 89
* 283 757
s 1225
= 7 1226
imp 1227 89
all 1228
imp 1229 89
* 1 1226
+ 1231 5
= 764 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1230 1237
imp 1238 89
imp 1239 204
imp 1224 1240
imp 1208 1241
all 1242
all 1243
all 1244
= 128 364
imp 1246 89
all 1247
imp 1248 89
= 665 519
imp 1250 89
all 1251
imp 1252 89
* 832 792
s 1254
= 169 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 17
= 1215 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
* 832 757
s 1269
= 7 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 5
= 764 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 187
imp 1268 1284
imp 1253 1285
all 1286
all 1287
all 1288
imp 914 379
imp 847 1290
imp 970 1291
imp 1289 1292
imp 1249 1293
imp 1245 1294
all 1295
all 1296
all 1297
all 1298
all 1299
all 1300
all 1301
all 1302
all 1303
= 169 1270
imp 1305 89
all 1306
imp 1307 89
+ 1275 17
= 764 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1308 1314
imp 1315 89
= 7 978
imp 1317 89
all 1318
imp 1319 89
+ 983 5
= 690 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
imp 1328 187
imp 1316 1329
imp 785 1330
all 1331
all 1332
all 1333
= 562 364
imp 1335 89
all 1336
imp 1337 89
s 561
* 1339 690
s 1340
= 169 1341
imp 1342 89
all 1343
imp 1344 89
* 1 1341
+ 1346 17
= 757 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1345 1352
imp 1353 89
* 1339 512
s 1355
= 7 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 5
= 519 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 104
imp 1354 1370
imp 1338 1371
all 1372
all 1373
imp 970 1330
all 1375
all 1376
all 1377
imp 914 104
imp 847 1379
imp 785 1380
all 1381
all 1382
imp 1383 104
imp 1378 1384
imp 423 1385
imp 1374 1386
imp 1334 1387
imp 375 1388
all 1389
all 1390
all 1391
all 1392
all 1393
all 1394
all 1395
imp 1396 89
imp 1304 1397
imp 1398 89
imp 1399 89
imp 1204 1400
imp 1401 89
imp 1402 89
imp 1074 1403
imp 1404 89
imp 1405 89
imp 1029 1406
imp 1407 89
imp 1408 89
imp 722 1409
imp 1410 89
hyp
mp 716 1412 1412
mp 722 1412 1412
mp 1029 1412 1412
mp 1074 1412 1412
mp 1204 1412 1412
mp 1304 1412 1412
mp 1396 1418 1412
intro 1419
mp 1399 1417 1420
intro 1421
mp 1402 1416 1422
intro 1423
mp 1405 1415 1424
intro 1425
mp 1408 1414 1426
intro 1427
mp 1411 1413 1428
intro 1429
intro 1430
* 889 519
s 1432
= 7 1433
imp 1434 89
all 1435
imp 1436 89
* 1 1433
+ 1438 5
= 690 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1437 1444
imp 1445 89
imp 1446 89
all 1447
* 168 690
s 1449
= 7 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 5
= 757 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
= 764 318
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 307 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
all 1476
spec 335 512 1412
spec 1477 364 1478
spec 1466 193 1479
all 915
imp 699 89
all 1482
imp 1483 89
= 757 318
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 307 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
all 1494
spec 335 364 1412
spec 1495 127 1496
spec 1484 6 1497
* 1339 757
s 1499
= 665 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 112
= 764 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
* 1339 519
s 1514
= 7 1515
imp 1516 89
all 1517
imp 1518 89
* 1 1515
+ 1520 5
= 690 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1519 1526
imp 1527 89
= 17 1
imp 1529 89
imp 1528 1530
imp 1513 1531
imp 1338 1532
* 1156 764
s 1534
= 169 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 17
= 792 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
* 1156 690
s 1549
= 7 1550
imp 1551 89
all 1552
imp 1553 89
* 1 1550
+ 1555 5
= 757 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
imp 1563 187
imp 1548 1564
imp 1155 1565
all 1566
spec 1288 17 1412
spec 1567 5 1568
spec 1533 1 1569
= 17 112
imp 1571 89
= 112 1
imp 1573 89
= 562 5
imp 1575 89
all 1576
imp 1577 89
imp 1574 1578
imp 635 1579
spec 210 17 1412
spec 1580 112 1581
imp 132 89
+ 364 1
= 1584 5
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
= 8 364
imp 1590 89
all 1591
imp 1592 89
imp 1589 1593
spec 206 112 1412
spec 1594 17 1595
mp 1583 1596 1412
mp 1113 1582 1597
= 112 17
= 1 112
refl 17
law 1601
subst 1600 17 112 1412 1602
mp 1599 1412 1603
intro 1604
mp 1572 1598 1605
mp 970 1570 1606
mp 847 1607 1412
mp 914 1608 1412
= 562 512
imp 1610 89
all 1611
imp 1612 89
imp 1528 1529
imp 1513 1614
imp 1613 1615
= 1151 519
imp 1617 89
all 1618
imp 1619 89
imp 1563 104
imp 1548 1621
imp 1620 1622
all 1623
spec 1624 5 1412
spec 1616 1 1625
mp 785 1626 1412
mp 847 1627 1412
mp 914 1628 1412
mp 104 1609 1629
mp 89 1412 1630
intro 1631
gen 1632
mp 1481 1498 1633
intro 1634
dne 1635
mp 89 1412 1636
intro 1637
gen 1638
mp 1448 1480 1639
intro 1640
dne 1641
intro 1642
dne 1643
mp 104 1412 1644
intro 1645
imp 1328 89
all 1647
spec 1466 6 1479
imp 1369 89
all 1650
spec 1484 168 1497
= 562 112
imp 1653 89
all 1654
imp 1655 89
= 1151 127
imp 1657 89
all 1658
imp 1659 89
= 665 1158
imp 1661 89
all 1662
imp 1663 89
+ 1163 112
= 764 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1664 1670
imp 1671 89
imp 1186 1530
imp 1672 1673
imp 1660 1674
+ 1075 1
= 1676 364
imp 1677 89
all 1678
imp 1679 89
s 1075
* 1681 764
s 1682
= 169 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 17
= 792 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
* 1681 690
s 1697
= 7 1698
imp 1699 89
all 1700
imp 1701 89
* 1 1698
+ 1703 5
= 757 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1702 1709
imp 1710 89
imp 1711 187
imp 1696 1712
imp 1680 1713
all 1714
imp 1117 1285
all 1716
all 1717
spec 1718 112 1412
spec 1715 5 1719
spec 1675 1 1720
imp 1599 89
= 127 1
imp 1723 89
= 1151 5
imp 1725 89
all 1726
imp 1727 89
imp 1724 1728
imp 1588 1729
spec 210 112 1412
spec 1730 17 1731
mp 132 1732 1412
mp 1722 1733 1412
mp 1656 1721 1734
mp 1354 1735 1412
mp 1369 1736 1412
imp 1186 1529
imp 1672 1738
imp 1155 1739
= 1676 519
imp 1741 89
all 1742
imp 1743 89
imp 1711 104
imp 1696 1745
imp 1744 1746
all 1747
spec 1748 5 1412
spec 1740 1 1749
imp 635 1728
imp 1660 1751
= 1676 17
imp 1753 89
all 1754
imp 1755 89
= 1676 5
imp 1757 89
all 1758
imp 1759 89
imp 108 1760
imp 1756 1761
all 1762
spec 125 283 1412
spec 1763 17 1764
spec 1752 127 1765
mp 1656 1766 1734
= 113 283
imp 1768 89
all 1769
imp 1770 89
= 128 561
imp 1772 89
all 1773
imp 1774 89
imp 1578 635
imp 1775 1776
= 1584 17
imp 1778 89
all 1779
imp 1780 89
imp 108 1588
imp 1781 1782
all 1783
spec 125 17 1412
spec 1784 168 1785
spec 1777 127 1786
spec 102 17 1412
mp 1771 1787 1788
mp 785 1789 1412
mp 928 1767 1790
mp 1338 1750 1791
mp 1354 1792 1412
mp 1369 1793 1412
mp 104 1737 1794
mp 89 1412 1795
intro 1796
gen 1797
mp 1651 1652 1798
intro 1799
dne 1800
mp 89 1412 1801
intro 1802
gen 1803
mp 1648 1649 1804
intro 1805
dne 1806
intro 1807
dne 1808
mp 104 1412 1809
intro 1810
mp 200 1646 1811
intro 1812
dne 1813
mp 104 1412 1814
intro 1815
mp 104 1412 1412
intro 1817
mp 187 1816 1818
intro 1819
dne 1820
intro 1821
intro 1822
intro 1823
intro 1824
intro 1825
intro 1826
gen 1827
gen 1828
gen 1829
gen 1830
gen 1831
gen 1832
gen 1833
mp 1396 1431 1834
intro 1835
= 1 5
imp 1837 89
spec 210 1 1412
spec 209 5 1839
imp 1528 264
imp 1513 1841
imp 1613 1842
imp 1563 204
imp 1548 1844
imp 1620 1845
all 1846
spec 1244 168 1412
spec 1847 5 1848
spec 1843 1 1849
imp 1588 1578
imp 1338 1851
= 1151 17
imp 1853 89
all 1854
imp 1855 89
imp 108 1728
imp 1856 1857
all 1858
spec 125 168 1412
spec 1859 112 1860
spec 1852 127 1861
mp 970 1862 1412
mp 1249 1863 1412
mp 785 1850 1864
mp 847 1865 1412
mp 914 1866 1412
mp 204 1840 1867
mp 970 1570 1412
mp 847 1869 1412
mp 914 1870 1412
refl 1
law 1872
subst 1837 1 5 1412 1873
mp 104 1871 1874
intro 1875
mp 1838 1868 1876
intro 1877
intro 1878
intro 1879
intro 1880
intro 1881
intro 1882
gen 1883
gen 1884
gen 1885
gen 1886
gen 1887
gen 1888
gen 1889
gen 1890
gen 1891
mp 1304 1836 1892
intro 1893
= 665 1341
imp 1895 89
all 1896
imp 1897 89
+ 1346 112
= 757 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
imp 1369 1529
imp 1906 1907
imp 1338 1908
spec 1190 5 1412
spec 1909 1 1910
s 519
* 1912 764
s 1913
= 169 1914
imp 1915 89
all 1916
imp 1917 89
* 1 1914
+ 1919 17
= 792 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1918 1925
imp 1926 89
* 1912 690
s 1928
= 7 1929
imp 1930 89
all 1931
imp 1932 89
* 1 1929
+ 1934 5
= 757 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1933 1940
imp 1941 89
imp 1942 104
imp 1927 1943
all 1944
all 1945
imp 970 1285
all 1947
all 1948
all 1949
imp 1144 104
imp 1132 1951
imp 1253 1952
all 1953
all 1954
= 216 364
imp 1956 89
all 1957
imp 1958 89
= 7 364
imp 1960 89
all 1961
imp 1962 89
imp 1959 1963
imp 1955 1964
imp 1950 1965
imp 1593 1966
imp 1946 1967
* 561 792
s 1969
= 169 1970
imp 1971 89
all 1972
imp 1973 89
* 1 1970
+ 1975 17
= 1215 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1974 1981
imp 1982 89
* 561 757
s 1984
= 7 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 5
= 764 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
imp 1998 104
imp 1983 1999
all 2000
all 2001
* 832 1215
s 2003
= 169 2004
imp 2005 89
all 2006
imp 2007 89
v n13
* 1 2004
+ 2010 17
= 2009 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2008 2016
imp 2017 89
= 7 1119
imp 2019 89
all 2020
imp 2021 89
+ 1124 5
= 792 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
imp 2030 187
imp 2018 2031
imp 970 2032
all 2033
all 2034
all 2035
imp 1283 104
imp 1268 2037
imp 970 2038
all 2039
all 2040
imp 2041 1064
imp 2036 2042
imp 204 2043
imp 2002 2044
all 2045
* 561 1215
s 2047
= 169 2048
imp 2049 89
all 2050
imp 2051 89
* 1 2048
+ 2053 17
= 2009 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2052 2059
imp 2060 89
= 792 1052
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 1050 2066
imp 2067 89
imp 2068 104
imp 2061 2069
all 2070
all 2071
* 832 2009
s 2073
= 169 2074
imp 2075 89
all 2076
imp 2077 89
v n14
* 1 2074
+ 2080 17
= 2079 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2078 2086
imp 2087 89
= 1215 907
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 906 2093
imp 2094 89
imp 2095 187
imp 2088 2096
imp 970 2097
all 2098
all 2099
all 2100
= 792 999
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 997 2106
imp 2107 89
imp 2108 104
imp 2018 2109
imp 970 2110
all 2111
all 2112
imp 2113 1064
imp 2101 2114
imp 204 2115
imp 2072 2116
all 2117
all 2118
* 561 2009
s 2120
= 169 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 17
= 2079 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
imp 2134 1060
all 2135
all 2136
* 832 2079
s 2138
= 169 2139
imp 2140 89
all 2141
imp 2142 89
v n15
* 1 2139
+ 2145 17
= 2144 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2143 2151
imp 2152 89
imp 2153 971
imp 970 2154
all 2155
all 2156
all 2157
imp 2088 1007
imp 970 2159
all 2160
all 2161
imp 2162 1064
imp 2158 2163
imp 204 2164
imp 2137 2165
all 2166
all 2167
all 2168
= 2144 1037
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 1035 2174
imp 2175 89
imp 2176 1060
all 2177
all 2178
v n16
= 2180 840
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 838 2185
imp 2186 89
imp 2187 971
imp 970 2188
all 2189
all 2190
all 2191
= 2144 984
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 982 2197
imp 2198 89
imp 2199 1007
imp 970 2200
all 2201
all 2202
imp 2203 1064
imp 2192 2204
imp 204 2205
imp 2179 2206
all 2207
all 2208
all 2209
all 2210
spec 1073 519 1412
spec 2211 512 2212
spec 2169 364 2213
spec 2119 127 2214
spec 2046 112 2215
spec 1968 17 2216
mp 1109 2217 1412
mp 1113 2218 1412
mp 1150 2219 1412
mp 1191 2220 1412
mp 359 2221 1412
mp 970 1911 2222
mp 991 2223 1412
mp 1006 2224 1412
intro 2225
intro 2226
intro 2227
intro 2228
intro 2229
intro 2230
intro 2231
gen 2232
gen 2233
gen 2234
gen 2235
gen 2236
gen 2237
gen 2238
gen 2239
mp 1204 1894 2240
intro 2241
mp 204 1840 1412
= 17 193
imp 2244 89
all 2245
= 5 0
imp 2247 89
spec 198 5 1412
= 0 5
= 0 1
imp 2251 89
imp 229 2252
spec 189 0 1412
spec 2253 5 2254
mp 225 2255 1412
= 1 17
refl 5
law 2258
subst 2257 5 0 1412 2259
mp 2250 2256 2260
intro 2261
mp 2248 2249 2262
= 7 1031
imp 2264 89
all 2265
imp 2266 89
+ 1036 5
= 690 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2267 2273
imp 2274 89
imp 2275 89
all 2276
spec 1466 17 1479
* 563 512
s 2279
= 7 2280
imp 2281 89
all 2282
imp 2283 89
* 1 2280
+ 2285 5
= 519 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2284 2291
imp 2292 89
imp 2293 89
all 2294
spec 1484 112 1497
= 283 1
= 1 127
refl 112
law 2299
subst 2298 112 127 1412 2300
= 1 364
refl 127
law 2303
subst 2302 127 168 1412 2304
subst 2297 127 112 2301 2305
spec 92 168 1412
subst 1578 168 112 2306 2307
mp 970 1570 2308
* 6 757
s 2310
= 665 2311
imp 2312 89
all 2313
imp 2314 89
* 1 2311
+ 2316 112
= 764 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2315 2322
imp 2323 89
subst 2324 127 168 1412 1412
mp 847 2309 2325
* 6 519
s 2327
= 169 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 17
= 690 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
subst 2341 127 168 1412 1412
mp 914 2326 2342
* 563 690
s 2344
= 169 2345
imp 2346 89
all 2347
imp 2348 89
* 1 2345
+ 2350 17
= 757 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2349 2356
imp 2357 89
= 665 1077
imp 2359 89
all 2360
imp 2361 89
+ 1082 112
= 764 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2362 2368
imp 2369 89
imp 1105 1529
imp 2370 2371
spec 1945 5 1412
spec 2372 1 2373
mp 2358 2374 1412
mp 2293 2375 1412
mp 104 2343 2376
mp 89 1412 2377
intro 2378
gen 2379
mp 2295 2296 2380
intro 2381
dne 2382
mp 89 1412 2383
intro 2384
gen 2385
mp 2277 2278 2386
intro 2387
dne 2388
mp 89 1412 2389
intro 2390
gen 2391
mp 2246 2263 2392
intro 2393
dne 2394
intro 2395
mp 1838 2243 2396
intro 2397
intro 2398
intro 2399
intro 2400
intro 2401
gen 2402
gen 2403
gen 2404
gen 2405
gen 2406
gen 2407
mp 1074 2242 2408
intro 2409
imp 2252 229
imp 97 2411
spec 210 0 1412
spec 2412 1 2413
spec 97 1 1412
mp 97 2414 2415
* 51 690
s 2417
= 7 2418
imp 2419 89
all 2420
imp 2421 89
* 1 2418
+ 2423 5
= 757 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2422 2429
imp 2430 89
imp 2431 89
all 2432
imp 773 89
all 2434
imp 2435 89
= 792 318
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 307 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
all 2446
spec 335 519 1412
spec 2447 512 2448
spec 2436 0 2449
= 216 0
imp 2451 89
all 2452
imp 2453 89
spec 181 0 1412
= 216 51
imp 2456 89
all 2457
imp 2458 89
imp 229 229
imp 2459 2460
imp 108 229
imp 225 2462
all 2463
spec 125 51 1412
spec 2464 51 2465
spec 2461 0 2466
spec 220 0 1412
mp 2459 2467 2468
* 889 127
s 2470
= 216 2471
imp 2472 89
all 2473
imp 2474 89
* 1 2471
+ 2476 0
= 364 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
* 889 512
s 2485
= 876 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 51
= 519 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
= 169 112
imp 2500 89
all 2501
imp 2502 89
= 876 978
imp 2504 89
all 2505
imp 2506 89
+ 983 51
= 690 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2507 2513
imp 2514 89
= 51 1
imp 1006 2516
imp 2515 2517
imp 970 2518
spec 1373 51 1412
spec 2519 0 2520
= 7 127
imp 2522 89
all 2523
imp 2524 89
subst 2525 0 5 2260 1412
mp 2503 2521 2526
* 848 519
s 2528
= 876 2529
imp 2530 89
all 2531
imp 2532 89
* 1 2529
+ 2534 51
= 690 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2533 2540
imp 2541 89
* 875 512
s 2543
= 876 2544
imp 2545 89
all 2546
imp 2547 89
* 1 2544
+ 2549 51
= 519 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2548 2555
imp 2556 89
* 875 127
s 2558
= 216 2559
imp 2560 89
all 2561
imp 2562 89
* 1 2559
+ 2564 0
= 364 2565
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 2563 2570
imp 2571 89
imp 2572 89
imp 2557 2573
* 51 127
s 2575
= 216 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 0
= 364 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
* 51 512
s 2590
= 216 2591
imp 2592 89
all 2593
imp 2594 89
* 1 2591
+ 2596 0
= 519 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2595 2602
imp 2603 89
= 876 2418
imp 2605 89
all 2606
imp 2607 89
+ 2423 51
= 757 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
* 51 757
s 2617
= 876 2618
imp 2619 89
all 2620
imp 2621 89
* 1 2618
+ 2623 51
= 764 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2622 2629
imp 2630 89
= 216 936
imp 2632 89
all 2633
imp 2634 89
+ 941 0
= 690 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2635 2641
imp 2642 89
= 7 724
imp 2644 89
all 2645
imp 2646 89
+ 729 5
= 512 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
* 875 519
s 2656
= 876 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 51
= 690 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
* 875 364
s 2671
= 7 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 5
= 512 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
imp 2685 89
imp 2670 2686
imp 2687 89
imp 2655 2688
imp 2643 2689
imp 2631 2690
imp 359 2691
* 51 764
s 2693
= 876 2694
imp 2695 89
all 2696
imp 2697 89
* 1 2694
+ 2699 51
= 792 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2698 2705
imp 2706 89
= 169 2418
imp 2708 89
all 2709
imp 2710 89
+ 2423 17
= 757 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2711 2717
imp 2718 89
= 7 2591
imp 2720 89
all 2721
imp 2722 89
+ 2596 5
= 519 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2723 2729
imp 2730 89
* 875 690
s 2732
= 890 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 168
= 757 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
= 7 2544
imp 2747 89
all 2748
imp 2749 89
+ 2549 5
= 519 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2750 2756
imp 2757 89
imp 2758 89
imp 2746 2759
imp 2760 89
imp 2731 2761
imp 2719 2762
imp 2707 2763
imp 1959 2764
all 2765
= 876 1210
imp 2767 89
all 2768
imp 2769 89
+ 1216 51
= 1215 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2770 2776
imp 2777 89
= 169 1226
imp 2779 89
all 2780
imp 2781 89
+ 1231 17
= 764 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
* 283 519
s 2791
= 7 2792
imp 2793 89
all 2794
imp 2795 89
* 1 2792
+ 2797 5
= 690 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2796 2803
imp 2804 89
= 890 1270
imp 2806 89
all 2807
imp 2808 89
+ 1275 168
= 764 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2809 2815
imp 2816 89
imp 2817 1647
imp 2818 89
imp 2805 2819
imp 2790 2820
imp 2778 2821
imp 1117 2822
all 2823
all 2824
spec 2825 0 1412
spec 2766 0 2826
spec 2692 0 2827
mp 493 2828 1412
= 7 2618
imp 2830 89
all 2831
imp 2832 89
+ 2623 5
= 764 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2833 2839
imp 2840 89
= 113 512
imp 2842 89
all 2843
imp 2844 89
imp 2805 204
imp 2790 2846
imp 2845 2847
all 2848
all 2849
all 2850
all 2825
= 216 1210
imp 2853 89
all 2854
imp 2855 89
+ 1216 0
= 1215 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2856 2862
imp 2863 89
= 849 978
imp 2865 89
all 2866
imp 2867 89
+ 983 6
= 690 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2868 2874
imp 2875 89
imp 2876 89
imp 1316 2877
imp 2878 89
imp 2805 2879
imp 2790 2880
imp 2864 2881
imp 1117 2882
all 2883
all 2884
all 2885
* 168 764
s 2887
= 7 2888
imp 2889 89
all 2890
imp 2891 89
* 1 2888
+ 2893 5
= 792 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2892 2899
imp 2900 89
imp 2901 777
imp 511 2902
all 2903
all 2904
* 168 792
s 2906
= 7 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 5
= 1215 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
imp 2920 777
imp 683 2921
all 2922
all 2923
* 283 1215
s 2925
= 216 2926
imp 2927 89
all 2928
imp 2929 89
* 1 2926
+ 2931 0
= 2009 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2930 2937
imp 2938 89
= 169 787
imp 2940 89
all 2941
imp 2942 89
+ 793 17
= 792 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2943 2949
imp 2950 89
= 7 803
imp 2952 89
all 2953
imp 2954 89
+ 808 5
= 757 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2955 2961
imp 2962 89
= 849 834
imp 2964 89
all 2965
imp 2966 89
+ 839 6
= 757 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2967 2973
imp 2974 89
imp 2975 89
imp 1132 2976
imp 2977 89
imp 2963 2978
imp 2951 2979
imp 2939 2980
imp 1253 2981
all 2982
all 2983
all 2984
= 876 2926
imp 2986 89
all 2987
imp 2988 89
+ 2931 51
= 2009 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2989 2995
imp 2996 89
= 890 1119
imp 2998 89
all 2999
imp 3000 89
+ 1124 168
= 792 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3001 3007
imp 3008 89
imp 1144 89
imp 3009 3010
imp 3011 89
imp 2963 3012
imp 2951 3013
imp 2997 3014
imp 1253 3015
all 3016
all 3017
all 3018
= 113 519
imp 3020 89
all 3021
imp 3022 89
imp 2963 204
imp 2951 3024
imp 3023 3025
all 3026
all 3027
all 3028
imp 2841 950
imp 359 3030
imp 3029 3031
imp 3019 3032
imp 2985 3033
imp 2924 3034
imp 737 3035
imp 2643 3036
= 216 2418
imp 3038 89
all 3039
imp 3040 89
+ 2423 0
= 757 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3041 3047
imp 3048 89
* 168 1215
s 3050
= 7 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 5
= 2009 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 3064 777
imp 756 3065
all 3066
all 3067
* 283 2009
s 3069
= 216 3070
imp 3071 89
all 3072
imp 3073 89
* 1 3070
+ 3075 0
= 2079 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3074 3081
imp 3082 89
= 849 1270
imp 3084 89
all 3085
imp 3086 89
+ 1275 6
= 764 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3087 3093
imp 3094 89
imp 3095 89
imp 1268 3096
imp 3097 89
imp 1239 3098
imp 1224 3099
imp 3083 3100
imp 785 3101
all 3102
all 3103
all 3104
= 876 3070
imp 3106 89
all 3107
imp 3108 89
+ 3075 51
= 2079 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3109 3115
imp 3116 89
= 890 1255
imp 3118 89
all 3119
imp 3120 89
+ 1260 168
= 1215 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3121 3127
imp 3128 89
imp 1283 89
imp 3129 3130
imp 3131 89
imp 1239 3132
imp 1224 3133
imp 3117 3134
imp 785 3135
all 3136
all 3137
all 3138
imp 928 1241
all 3140
all 3141
all 3142
= 7 2694
imp 3144 89
all 3145
imp 3146 89
+ 2699 5
= 792 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3147 3153
imp 3154 89
imp 3155 950
imp 225 3156
imp 3143 3157
imp 3139 3158
imp 3105 3159
imp 3068 3160
imp 2604 3161
imp 3049 3162
all 3163
= 216 2618
imp 3165 89
all 3166
imp 3167 89
+ 2623 0
= 764 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 3168 3174
imp 3175 89
= 690 745
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 743 3181
imp 3182 89
* 168 2009
s 3184
= 7 3185
imp 3186 89
all 3187
imp 3188 89
* 1 3185
+ 3190 5
= 2079 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3189 3196
imp 3197 89
imp 3198 777
imp 756 3199
all 3200
all 3201
* 283 2079
s 3203
= 216 3204
imp 3205 89
all 3206
imp 3207 89
* 1 3204
+ 3209 0
= 2144 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3208 3215
imp 3216 89
= 169 2926
imp 3218 89
all 3219
imp 3220 89
+ 2931 17
= 2009 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3221 3227
imp 3228 89
= 792 824
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 822 3234
imp 3235 89
= 792 857
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 855 3241
imp 3242 89
imp 3243 89
imp 2018 3244
imp 3245 89
imp 3236 3246
imp 3229 3247
imp 3217 3248
imp 785 3249
all 3250
all 3251
all 3252
= 876 3204
imp 3254 89
all 3255
imp 3256 89
+ 3209 51
= 2144 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3257 3263
imp 3264 89
= 890 2004
imp 3266 89
all 3267
imp 3268 89
+ 2010 168
= 2009 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3269 3275
imp 3276 89
= 792 907
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 906 3282
imp 3283 89
imp 3284 89
imp 3277 3285
imp 3286 89
imp 3236 3287
imp 3229 3288
imp 3265 3289
imp 785 3290
all 3291
all 3292
all 3293
imp 3236 204
imp 3229 3295
imp 928 3296
all 3297
all 3298
all 3299
* 51 792
s 3301
= 7 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 5
= 1215 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
imp 3315 950
imp 225 3316
imp 3300 3317
imp 3294 3318
imp 3253 3319
imp 3202 3320
imp 3183 3321
imp 3176 3322
all 3323
all 3324
= 216 2694
imp 3326 89
all 3327
imp 3328 89
+ 2699 0
= 792 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3329 3335
imp 3336 89
* 168 2079
s 3338
= 7 3339
imp 3340 89
all 3341
imp 3342 89
* 1 3339
+ 3344 5
= 2144 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3343 3350
imp 3351 89
imp 3352 777
imp 756 3353
all 3354
all 3355
* 283 2144
s 3357
= 216 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 0
= 2180 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
= 169 3070
imp 3372 89
all 3373
imp 3374 89
+ 3075 17
= 2079 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3375 3381
imp 3382 89
imp 2088 865
imp 3384 89
imp 831 3385
imp 3383 3386
imp 3371 3387
imp 785 3388
all 3389
all 3390
all 3391
= 876 3358
imp 3393 89
all 3394
imp 3395 89
+ 3363 51
= 2180 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3396 3402
imp 3403 89
= 890 2074
imp 3405 89
all 3406
imp 3407 89
+ 2080 168
= 2079 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3408 3414
imp 3415 89
imp 3416 915
imp 3417 89
imp 831 3418
imp 3383 3419
imp 3404 3420
imp 785 3421
all 3422
all 3423
all 3424
imp 3383 929
imp 928 3426
all 3427
all 3428
all 3429
* 51 1215
s 3431
= 7 3432
imp 3433 89
all 3434
imp 3435 89
* 1 3432
+ 3437 5
= 2009 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3436 3443
imp 3444 89
imp 3445 950
imp 225 3446
imp 3430 3447
imp 3425 3448
imp 3392 3449
imp 3356 3450
imp 752 3451
imp 3337 3452
all 3453
all 3454
all 3455
= 1215 730
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 728 3461
imp 3462 89
* 168 2144
s 3464
= 7 3465
imp 3466 89
all 3467
imp 3468 89
* 1 3465
+ 3470 5
= 2180 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3469 3476
imp 3477 89
imp 3478 777
imp 756 3479
all 3480
all 3481
* 283 2180
s 3483
= 216 3484
imp 3485 89
all 3486
imp 3487 89
v n17
* 1 3484
+ 3490 0
= 3489 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3488 3496
imp 3497 89
= 2144 809
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 807 3503
imp 3504 89
= 2144 840
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 838 3510
imp 3511 89
imp 3512 865
imp 3513 89
imp 831 3514
imp 3505 3515
imp 3498 3516
imp 785 3517
all 3518
all 3519
all 3520
= 876 3484
imp 3522 89
all 3523
imp 3524 89
+ 3490 51
= 3489 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3525 3531
imp 3532 89
= 2144 895
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 894 3538
imp 3539 89
imp 3540 915
imp 3541 89
imp 831 3542
imp 3505 3543
imp 3533 3544
imp 785 3545
all 3546
all 3547
all 3548
imp 3505 929
imp 928 3550
all 3551
all 3552
all 3553
* 51 2009
s 3555
= 7 3556
imp 3557 89
all 3558
imp 3559 89
* 1 3556
+ 3561 5
= 2079 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3560 3567
imp 3568 89
imp 3569 950
imp 225 3570
imp 3554 3571
imp 3549 3572
imp 3521 3573
imp 3482 3574
imp 752 3575
imp 3463 3576
all 3577
all 3578
all 3579
all 3580
* 168 2180
s 3582
= 7 3583
imp 3584 89
all 3585
imp 3586 89
* 1 3583
+ 3588 5
= 3489 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3587 3594
imp 3595 89
imp 3596 777
imp 756 3597
all 3598
all 3599
* 283 3489
s 3601
= 216 3602
imp 3603 89
all 3604
imp 3605 89
v n18
* 1 3602
+ 3608 0
= 3607 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3606 3614
imp 3615 89
imp 3616 869
imp 785 3617
all 3618
all 3619
all 3620
= 876 3602
imp 3622 89
all 3623
imp 3624 89
+ 3608 51
= 3607 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
imp 3633 919
imp 785 3634
all 3635
all 3636
all 3637
* 51 2079
s 3639
= 7 3640
imp 3641 89
all 3642
imp 3643 89
* 1 3640
+ 3645 5
= 2144 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3644 3651
imp 3652 89
imp 3653 950
imp 225 3654
imp 934 3655
imp 3638 3656
imp 3621 3657
imp 3600 3658
imp 752 3659
imp 737 3660
all 3661
all 3662
all 3663
all 3664
all 3665
= 3607 766
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 763 3671
imp 3672 89
imp 3673 777
imp 756 3674
all 3675
all 3676
v n19
= 3678 794
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 791 3683
imp 3684 89
imp 3685 869
imp 785 3686
all 3687
all 3688
all 3689
= 3678 881
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 880 3695
imp 3696 89
imp 3697 919
imp 785 3698
all 3699
all 3700
all 3701
= 2180 942
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 940 3707
imp 3708 89
imp 3709 950
imp 225 3710
imp 934 3711
imp 3702 3712
imp 3690 3713
imp 3677 3714
imp 752 3715
imp 737 3716
all 3717
all 3718
all 3719
all 3720
all 3721
all 3722
spec 965 690 1412
spec 3723 519 3724
spec 3666 512 3725
spec 3581 364 3726
spec 3456 127 3727
spec 3325 112 3728
spec 3164 17 3729
spec 3037 1 3730
mp 2604 3731 1412
mp 2589 3732 1412
mp 2905 3733 1412
mp 2886 3734 1412
mp 2852 3735 1412
mp 2851 3736 1412
mp 493 3737 1412
mp 2431 3738 1412
subst 2841 1 51 3739 1412
mp 2616 2829 3740
mp 2604 3741 1412
mp 2589 3742 1412
mp 2557 1412 1412
intro 3744
intro 3745
mp 2574 3743 3746
intro 3747
dne 3748
subst 2542 0 5 2260 3749
mp 2499 2527 3750
* 848 364
s 3752
= 216 3753
imp 3754 89
all 3755
imp 3756 89
* 1 3753
+ 3758 0
= 512 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3757 3764
imp 3765 89
mp 2572 1412 1412
intro 3767
intro 3768
mp 2574 3743 3769
intro 3770
dne 3771
subst 3766 0 5 2260 3772
mp 2484 3751 3773
spec 92 51 1412
subst 229 51 0 3774 3775
mp 2454 2469 3776
mp 2454 2455 3777
mp 89 1412 3778
intro 3779
gen 3780
mp 2433 2450 3781
intro 3782
dne 3783
intro 3784
refl 0
law 3786
subst 191 0 1 1412 3787
mp 191 3785 3788
intro 3789
mp 2252 2416 3790
intro 3791
intro 3792
intro 3793
intro 3794
intro 3795
intro 3796
intro 3797
intro 3798
intro 3799
intro 3800
gen 3801
gen 3802
gen 3803
gen 3804
gen 3805
gen 3806
gen 3807
gen 3808
mp 1029 2410 3809
intro 3810
spec 214 1 1412
spec 213 51 3812
imp 2431 777
imp 493 3814
spec 780 0 1412
spec 3815 1 3816
mp 225 3817 1412
mp 949 3818 1412
mp 777 3813 3819
mp 191 1412 3788
intro 3821
mp 2252 2416 3822
mp 229 3820 3823
mp 950 1412 3824
intro 3825
* 875 112
s 3827
= 876 3828
imp 3829 89
all 3830
imp 3831 89
* 1 3828
+ 3833 51
= 127 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3832 3839
imp 3840 89
= 216 2672
imp 3842 89
all 3843
imp 3844 89
+ 2677 0
= 512 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3845 3851
imp 3852 89
= 216 2544
imp 3854 89
all 3855
imp 3856 89
+ 2549 0
= 519 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3857 3863
imp 3864 89
= 7 2559
imp 3866 89
all 3867
imp 3868 89
+ 2564 5
= 364 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 3869 3875
imp 3876 89
imp 3877 720
imp 3865 3878
imp 493 3879
= 169 2657
imp 3881 89
all 3882
imp 3883 89
+ 2662 17
= 690 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3884 3890
imp 3891 89
imp 2685 204
imp 3892 3893
imp 359 3894
all 3895
spec 933 51 1412
spec 3896 0 3897
spec 3880 51 3898
mp 225 3899 1412
imp 3841 89
imp 3853 3901
= 7 2576
imp 3903 89
all 3904
imp 3905 89
+ 2581 5
= 364 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3906 3912
imp 3913 89
= 849 2559
imp 3915 89
all 3916
imp 3917 89
+ 2564 6
= 364 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3918 3924
imp 3925 89
imp 3926 89
imp 3865 3927
imp 3928 89
imp 3914 3929
imp 2604 3930
imp 3049 3931
imp 493 3932
= 169 936
imp 3934 89
all 3935
imp 3936 89
+ 941 17
= 690 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3937 3943
imp 3944 89
= 849 2672
imp 3946 89
all 3947
imp 3948 89
+ 2677 6
= 512 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3949 3955
imp 3956 89
imp 3957 89
imp 3892 3958
imp 3959 89
imp 2655 3960
imp 3945 3961
imp 3176 3962
imp 359 3963
all 3964
spec 873 0 1412
spec 3965 0 3966
spec 3933 0 3967
mp 225 3968 1412
subst 2431 1 0 1412 1412
mp 2643 3969 3970
mp 737 3971 1412
mp 752 3972 1412
mp 3853 1412 1412
intro 3974
intro 3975
mp 3902 3973 3976
intro 3977
dne 3978
mp 3853 3900 3979
mp 3841 1412 1412
intro 3981
intro 3982
mp 3902 3973 3983
intro 3984
dne 3985
mp 3841 3980 3986
mp 2454 2469 3987
mp 2454 2455 3988
intro 3989
dne 3990
mp 950 1412 3991
intro 3992
mp 192 3826 3993
intro 3994
dne 3995
intro 3996
intro 3997
intro 3998
intro 3999
intro 4000
intro 4001
intro 4002
intro 4003
gen 4004
gen 4005
gen 4006
gen 4007
gen 4008
gen 4009
gen 4010
gen 4011
mp 966 3811 4012
intro 4013
spec 213 0 3812
mp 720 4015 1412
mp 97 4016 2415
intro 4017
gen 4018
mp 722 4014 4019
intro 4020
imp 363 268
imp 229 4022
all 4023
+ 364 17
+ 4025 1
= 4026 5
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
imp 4033 89
imp 229 4034
imp 4035 89
imp 4036 89
all 4037
+ 512 112
+ 4039 1
= 4040 5
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 271 4045
imp 4046 89
imp 4047 89
imp 229 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
spec 281 113 1412
spec 4053 5 4054
* 563 5
s 4056
= 562 4057
imp 4058 89
all 4059
imp 4060 89
* 1 4057
+ 4062 127
= 17 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4061 4068
imp 4069 89
= 169 519
imp 4071 89
all 4072
imp 4073 89
imp 1463 325
imp 4074 4075
all 4076
all 4077
imp 4078 89
imp 4070 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 699 650
imp 683 4088
all 4089
all 4090
imp 4091 89
all 4092
imp 1593 268
imp 229 4094
all 4095
+ 512 1
= 4097 5
imp 4098 89
all 4099
imp 4100 89
imp 1463 650
imp 4074 4102
all 4103
all 4104
imp 4105 89
all 4106
imp 4107 89
imp 4101 4108
imp 4096 4109
imp 229 4110
+ 519 1
= 4112 5
imp 4113 89
all 4114
imp 4115 89
imp 773 650
imp 511 4117
all 4118
all 4119
imp 4120 89
all 4121
imp 4122 89
imp 4116 4123
imp 271 4124
imp 229 4125
all 4126
+ 690 1
= 4128 5
imp 4129 89
all 4130
imp 4131 89
= 792 521
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 518 4137
imp 4138 89
imp 4139 650
imp 511 4140
all 4141
all 4142
imp 4143 89
all 4144
imp 4145 89
imp 4132 4146
imp 271 4147
imp 229 4148
all 4149
all 4150
spec 663 127 1412
spec 4151 112 4152
spec 4127 17 4153
spec 4111 1 4154
mp 229 4155 1412
mp 4024 4156 1412
= 1584 4025
imp 4158 89
all 4159
imp 4160 89
= 4097 4039
imp 4162 89
all 4163
imp 4164 89
imp 4044 4101
imp 4165 4166
= 4112 17
imp 4168 89
all 4169
imp 4170 89
imp 108 4116
imp 4171 4172
all 4173
+ 127 5
spec 125 127 1412
spec 4174 4175 4176
spec 4167 1 4177
= 4175 4175
spec 4159 5 1412
refl 4175
law 4181
mp 4179 4180 4182
intro 4183
mp 4161 4178 4184
mp 4030 4185 1412
mp 1588 4157 4186
* 1075 5
s 4188
= 1151 4189
imp 4190 89
all 4191
imp 4192 89
* 1 4189
+ 4194 364
= 17 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4193 4200
imp 4201 89
= 169 690
imp 4203 89
all 4204
imp 4205 89
imp 773 325
imp 4206 4207
all 4208
all 4209
imp 4210 89
imp 4202 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
* 563 112
s 4220
= 562 4221
imp 4222 89
all 4223
imp 4224 89
* 1 4221
+ 4226 127
= 5 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4225 4232
imp 4233 89
= 7 381
imp 4235 89
all 4236
imp 4237 89
* 1 381
+ 4239 5
= 127 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 4238 4245
imp 4246 89
= 112 4240
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4238 4252
imp 4253 89
imp 4247 4254
imp 4074 4255
all 4256
all 4257
imp 4258 89
imp 4234 4259
imp 4260 89
imp 4261 89
all 4262
imp 1593 416
imp 229 4264
all 4265
= 8 512
imp 4267 89
all 4268
imp 4269 89
imp 4270 497
imp 229 4271
all 4272
* 1075 127
s 4274
= 169 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 17
= 5 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
= 364 521
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 518 4293
imp 4294 89
imp 4295 535
imp 4206 4296
all 4297
all 4298
imp 4299 89
imp 4288 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 264 4305
imp 4273 4306
imp 493 4307
imp 264 368
imp 229 4309
all 4310
= 169 384
imp 4312 89
all 4313
imp 4314 89
* 1 384
+ 4316 17
= 5 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
= 512 692
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 689 4329
imp 4330 89
= 112 692
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 689 4336
imp 4337 89
imp 4331 4338
imp 511 4339
all 4340
all 4341
imp 4342 89
imp 4324 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 363 4348
imp 4311 4349
imp 359 4350
all 4351
spec 551 1 1412
spec 550 5 4353
spec 4352 112 4354
spec 4308 17 4355
mp 225 4356 1412
mp 4266 4357 1412
= 4040 17
imp 4359 89
all 4360
imp 4361 89
= 113 4039
imp 4363 89
all 4364
imp 4365 89
+ 519 127
= 128 4367
imp 4368 89
all 4369
imp 4370 89
+ 4367 1
= 4372 5
imp 4373 89
all 4374
imp 4375 89
imp 4376 635
imp 4371 4377
spec 1784 4025 1785
spec 4378 5 4379
+ 17 364
= 4381 4025
spec 4364 364 1412
+ 1 112
= 113 4384
spec 15 17 1412
spec 4385 364 4386
mp 4382 4383 4387
intro 4388
mp 4366 4380 4389
mp 4362 4390 1412
mp 117 4358 4391
* 1912 5
s 4393
= 1676 4394
imp 4395 89
all 4396
imp 4397 89
* 1 4394
+ 4399 512
= 17 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4398 4405
imp 4406 89
= 169 757
imp 4408 89
all 4409
imp 4410 89
imp 2901 325
imp 4411 4412
all 4413
all 4414
imp 4415 89
imp 4407 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
spec 4422 1 1412
imp 1463 4254
imp 4074 4426
all 4427
all 4428
imp 4429 89
imp 4234 4430
imp 4431 89
spec 4214 17 1412
mp 4234 1412 1412
= 665 690
imp 4435 89
all 4436
imp 4437 89
= 364 824
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 822 4443
imp 4444 89
= 127 824
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 822 4450
imp 4451 89
imp 4445 4452
imp 4438 4453
= 364 692
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 689 4459
imp 4460 89
imp 4331 4461
imp 4411 4462
all 4463
spec 4464 5 1412
spec 4454 1 4465
mp 4074 4466 1412
imp 1239 4445
imp 4438 4468
imp 2901 4331
imp 4411 4470
all 4471
spec 4472 5 1412
spec 4469 1 4473
mp 4074 4474 1412
mp 1463 4475 1412
mp 4247 4467 4476
intro 4477
intro 4478
gen 4479
gen 4480
mp 4429 4434 4481
intro 4482
mp 4432 4433 4483
intro 4484
mp 4216 4425 4485
intro 4486
intro 4487
mp 4258 1412 1412
intro 4489
intro 4490
mp 4260 1412 4491
intro 4492
dne 4493
mp 4258 4488 4494
intro 4495
intro 4434
intro 4497
mp 4260 1412 4498
intro 4499
dne 4500
mp 4234 4496 4501
intro 4502
mp 4261 4503 1412
mp 4424 1412 4504
intro 4505
gen 4506
mp 4263 4392 4507
intro 4508
dne 4509
mp 4219 1412 4510
intro 4511
gen 4512
mp 4093 4187 4513
intro 4514
dne 4515
intro 4516
mp 4030 1412 1412
intro 4518
intro 4519
mp 4032 1412 4520
intro 4521
dne 4522
mp 4030 4517 4523
intro 4524
mp 4024 1412 1412
intro 4526
intro 4527
mp 4032 1412 4528
intro 4529
dne 4530
mp 4024 4525 4531
intro 4532
mp 4033 1412 1412
intro 4534
intro 4535
mp 4035 1412 4536
intro 4537
dne 4538
mp 4033 4533 4539
intro 4540
mp 229 1412 1412
intro 4542
intro 4543
mp 4035 1412 4544
intro 4545
dne 4546
mp 229 4541 4547
intro 4548
mp 4036 4549 1412
mp 4087 1412 4550
intro 4551
gen 4552
mp 4038 4055 4553
intro 4554
dne 4555
gen 4556
gen 4557
gen 4558
gen 4559
mp 716 4021 4560
intro 4561
imp 699 4254
imp 756 4563
all 4564
all 4565
imp 4566 89
all 4567
imp 4568 89
imp 264 4569
all 4570
= 25 17
imp 4572 89
all 4573
imp 4574 89
spec 4570 5 1412
spec 92 5 1412
mp 4575 4576 4577
intro 4578
= 169 561
imp 4580 89
all 4581
imp 4582 89
imp 4583 4563
all 4584
all 4585
imp 4586 89
all 4587
imp 4588 89
imp 423 4589
imp 4570 4590
all 4591
= 2 17
imp 4593 89
all 4594
imp 4595 89
= 169 0
imp 4597 89
all 4598
imp 4599 89
imp 4600 651
all 4601
all 4602
imp 4603 89
all 4604
imp 4605 89
imp 4596 4606
ind 4570
= 512 4240
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4238 4613
imp 4614 89
= 0 318
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 307 4620
imp 4621 89
imp 4615 4622
imp 4600 4623
all 4624
all 4625
spec 4604 0 1412
= 169 17
imp 4628 89
all 4629
imp 4630 89
spec 181 5 1412
= 665 0
imp 4633 89
all 4634
imp 4635 89
= 665 5
imp 4637 89
all 4638
imp 4639 89
imp 97 4640
imp 4636 4641
= 562 17
imp 4643 89
all 4644
imp 4645 89
imp 108 1578
imp 4646 4647
all 4648
spec 125 6 1412
spec 4649 0 4650
spec 4642 5 4651
mp 4600 4652 1412
spec 97 5 1412
mp 4596 4653 4654
mp 4631 4632 4655
intro 4656
dne 4657
intro 4658
intro 4659
gen 4660
gen 4661
mp 4626 4627 4662
intro 4663
intro 4664
mp 4607 4608 4665
mp 264 1412 1412
= 169 563
imp 4668 89
all 4669
imp 4670 89
imp 1463 535
imp 4671 4672
all 4673
all 4674
imp 4675 89
all 4676
imp 4677 89
imp 831 89
all 4679
spec 1484 5 1497
= 169 1075
imp 4682 89
all 4683
imp 4684 89
imp 773 4338
imp 4685 4686
all 4687
all 4688
imp 4689 89
all 4690
imp 4691 89
= 169 1046
imp 4693 89
all 4694
imp 4695 89
+ 1051 17
= 5 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4696 4702
imp 4703 89
imp 4461 4338
imp 683 4705
all 4706
all 4707
imp 4708 89
imp 4704 4709
imp 4710 89
imp 4711 89
all 4712
= 59 512
imp 4714 89
all 4715
imp 4716 89
imp 1593 4717
imp 229 4718
all 4719
= 169 2280
imp 4721 89
all 4722
imp 4723 89
+ 2285 17
= 5 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4724 4730
imp 4731 89
= 512 1456
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 1454 4737
imp 4738 89
= 112 1456
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 1454 4744
imp 4745 89
imp 4739 4746
imp 4074 4747
all 4748
all 4749
imp 4750 89
imp 4732 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 1593 4756
imp 4720 4757
imp 1959 4758
= 216 512
imp 4760 89
all 4761
imp 4762 89
= 59 519
imp 4764 89
all 4765
imp 4766 89
imp 264 4767
imp 229 4768
all 4769
= 169 2792
imp 4771 89
all 4772
imp 4773 89
+ 2797 17
= 5 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4774 4780
imp 4781 89
= 519 766
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 763 4787
imp 4788 89
= 112 766
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 763 4794
imp 4795 89
imp 4789 4796
imp 511 4797
all 4798
all 4799
imp 4800 89
imp 4782 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4270 4806
imp 4770 4807
imp 4763 4808
all 4809
= 690 521
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 518 4815
imp 4816 89
imp 4817 535
imp 511 4818
all 4819
all 4820
imp 4821 89
imp 507 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 264 4827
imp 500 4828
imp 493 4829
all 4830
all 4831
spec 551 5 1412
spec 4832 112 4833
spec 4810 17 4834
spec 4759 1 4835
mp 359 4836 1412
= 8 519
imp 4838 89
all 4839
imp 4840 89
imp 4841 4717
imp 229 4842
spec 4843 1 1412
mp 229 4844 1412
= 128 512
imp 4846 89
all 4847
imp 4848 89
= 25 364
imp 4850 89
all 4851
imp 4852 89
imp 1588 108
imp 4853 4854
spec 125 1 1412
spec 124 112 4856
spec 4855 364 4857
mp 363 4858 1412
mp 4849 4859 1412
mp 4270 4845 4860
intro 4861
intro 4862
gen 4863
mp 371 4837 4864
= 4112 127
imp 4866 89
all 4867
imp 4868 89
= 25 690
imp 4870 89
all 4871
imp 4872 89
imp 4132 108
imp 4873 4874
spec 124 512 4856
spec 4875 112 4876
= 8 690
imp 4878 89
all 4879
imp 4880 89
imp 2275 4881
= 8 757
imp 4883 89
all 4884
imp 4885 89
imp 1463 4886
all 4887
= 8 764
imp 4889 89
all 4890
imp 4891 89
imp 1473 4892
all 4893
all 4894
spec 556 512 1412
spec 4895 364 4896
spec 4888 17 4897
spec 4882 1 4898
mp 831 4899 1412
mp 4841 4877 4900
mp 4869 4901 1412
mp 363 4865 4902
= 169 1912
imp 4904 89
all 4905
imp 4906 89
imp 2901 4746
imp 4907 4908
all 4909
all 4910
imp 4911 89
all 4912
imp 4913 89
spec 4912 1 1412
= 5 364
imp 4916 89
= 512 2956
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 2955 4922
imp 4923 89
= 127 2956
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 2955 4929
imp 4930 89
imp 4924 4931
imp 1253 4932
= 364 766
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 763 4938
imp 4939 89
imp 4789 4940
imp 4206 4941
all 4942
spec 4943 5 1412
spec 4933 1 4944
mp 683 4945 1412
= 7 787
imp 4947 89
all 4948
imp 4949 89
+ 793 5
= 792 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4950 4956
imp 4957 89
imp 4958 4924
imp 1253 4959
imp 2920 4789
imp 4206 4961
all 4962
spec 4963 5 1412
spec 4960 1 4964
mp 683 4965 1412
mp 773 4966 1412
mp 4461 4946 4967
intro 4968
= 25 512
imp 4970 89
all 4971
imp 4972 89
imp 1530 4640
imp 121 4974
spec 210 5 1412
spec 4975 364 4976
= 665 6
imp 4978 89
all 4979
imp 4980 89
imp 4981 121
spec 252 5 1412
spec 4982 364 4983
mp 4685 4984 1412
mp 4973 4977 4985
mp 4917 4986 1412
mp 683 4969 4987
mp 4338 1412 4988
intro 4989
* 6 690
s 4991
= 169 4992
imp 4993 89
all 4994
imp 4995 89
* 1 4992
+ 4997 17
= 127 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4996 5003
imp 5004 89
subst 2257 5 364 1412 2259
= 7 1077
imp 5007 89
all 5008
imp 5009 89
+ 1082 5
= 764 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5010 5016
imp 5017 89
= 127 1935
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 1933 5023
imp 5024 89
= 562 1077
imp 5026 89
all 5027
imp 5028 89
+ 1082 127
= 764 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5029 5035
imp 5036 89
= 1151 1914
imp 5038 89
all 5039
imp 5040 89
+ 1919 364
= 792 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
= 7 1914
imp 5050 89
all 5051
imp 5052 89
+ 1919 5
= 792 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5053 5059
imp 5060 89
imp 5061 1723
imp 5049 5062
s 690
* 5064 792
s 5065
= 169 5066
imp 5067 89
all 5068
imp 5069 89
* 1 5066
+ 5071 17
= 1215 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5070 5077
imp 5078 89
= 7 5066
imp 5080 89
all 5081
imp 5082 89
+ 5071 5
= 1215 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5083 5089
imp 5090 89
imp 5091 104
imp 5079 5092
all 5093
= 7 2926
imp 5095 89
all 5096
imp 5097 89
+ 2931 5
= 2009 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
imp 5106 104
imp 3229 5107
all 5108
all 5109
= 2079 462
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 460 5115
imp 5116 89
= 2079 617
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 616 5122
imp 5123 89
imp 5124 104
imp 5117 5125
all 5126
all 5127
all 5128
spec 630 757 1412
spec 5129 690 5130
spec 5110 364 5131
spec 5094 112 5132
spec 5063 1 5133
mp 5037 5134 1412
mp 5018 5135 1412
subst 5025 112 1 5136 1412
intro 5137
* 6 764
s 5139
= 169 5140
imp 5141 89
all 5142
imp 5143 89
* 1 5140
+ 5145 17
= 792 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5144 5151
imp 5152 89
= 1 512
refl 364
law 5155
subst 5154 364 5 5006 5156
subst 5153 5 364 5157 1412
mp 5018 5138 5158
subst 5005 364 5 5006 5159
mp 4338 1412 5160
intro 5161
mp 4917 4990 5162
intro 5163
dne 5164
intro 5165
intro 5166
gen 5167
gen 5168
mp 4689 4915 5169
intro 5170
intro 5171
mp 4708 1412 1412
intro 5173
intro 5174
mp 4710 1412 5175
intro 5176
dne 5177
mp 4708 5172 5178
intro 5179
mp 4704 1412 1412
intro 5181
intro 5182
mp 4710 1412 5183
intro 5184
dne 5185
mp 4704 5180 5186
intro 5187
mp 4711 5188 1412
mp 4914 1412 5189
intro 5190
gen 5191
mp 4713 4903 5192
intro 5193
dne 5194
mp 4692 1412 5195
intro 5196
gen 5197
mp 4680 4681 5198
intro 5199
dne 5200
mp 4678 1412 5201
intro 5202
gen 5203
mp 4568 4667 5204
intro 5205
dne 5206
intro 5207
= 25 168
imp 5209 89
all 5210
imp 5211 89
imp 186 108
imp 5212 5213
spec 124 193 4856
spec 5214 17 5215
spec 102 1 1412
mp 102 5216 5217
mp 423 5218 1412
mp 264 5208 5219
intro 5220
intro 5221
gen 5222
mp 4592 4666 5223
mp 4571 4579 5224
intro 5225
intro 5226
intro 5227
gen 5228
gen 5229
gen 5230
gen 5231
mp 664 4562 5232
intro 5233
+ 470 5
= 5235 364
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 616 5240
imp 5241 89
+ 470 17
= 5243 364
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 460 5248
imp 5249 89
= 665 1046
imp 5251 89
all 5252
imp 5253 89
* 1046 1
+ 5255 112
= 5256 512
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5254 5261
imp 5262 89
+ 5255 5
= 5264 512
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 1050 5269
imp 5270 89
imp 5271 1529
imp 5263 5272
* 2280 1
+ 5274 17
= 5275 519
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 4724 5280
imp 5281 89
+ 5274 5
= 5283 519
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 2284 5288
imp 5289 89
imp 5290 104
imp 5282 5291
all 5292
= 587 690
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 586 5298
imp 5299 89
= 289 690
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 287 5305
imp 5306 89
imp 5307 104
imp 5300 5308
all 5309
all 5310
spec 606 127 1412
spec 5311 302 5312
spec 5293 5 5313
spec 5273 1 5314
imp 1059 5271
* 514 1
+ 5317 5
= 5318 519
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 518 5323
imp 5324 89
imp 528 5325
all 5326
= 690 318
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 307 5332
imp 5333 89
= 309 690
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 307 5339
imp 5340 89
imp 5334 5341
all 5342
all 5343
spec 611 127 1412
spec 5344 112 5345
spec 5327 17 5346
spec 5316 5 5347
mp 469 5348 1412
mp 5250 5315 5349
spec 5316 1 5347
mp 624 5351 1412
mp 5242 5350 5352
intro 5353
intro 5354
gen 5355
gen 5356
gen 5357
gen 5358
gen 5359
mp 631 5234 5360
intro 5361
mp 307 1412 1412
intro 5363
intro 5364
mp 324 1412 5365
intro 5366
dne 5367
mp 307 1412 5368
mp 322 1412 1412
intro 5370
intro 5371
mp 324 1412 5372
intro 5373
dne 5374
spec 5245 1 1412
* 428 5
+ 5377 17
= 5378 1
subst 2302 127 318 1412 2304
= 5378 42
= 470 461
spec 66 303 1412
spec 5382 1 5383
refl 309
law 5385
subst 5381 308 317 5384 5386
subst 5379 318 127 5380 5387
mp 310 5376 5388
intro 5389
mp 5247 1412 5390
intro 5391
gen 5392
mp 321 5375 5393
intro 5394
dne 5395
mp 313 5369 5396
intro 5397
intro 5398
gen 5399
gen 5400
gen 5401
gen 5402
mp 612 5362 5403
intro 5404
imp 573 89
all 5406
+ 568 17
= 569 5408
+ 1 127
= 5410 4384
= 127 112
imp 5411 5412
+ 1 364
= 5414 13
= 364 5
imp 5415 5416
all 5417
spec 46 112 1412
spec 5418 17 5419
spec 5413 568 5420
* 563 17
+ 5422 127
= 5423 1
= 512 1
* 563 1
+ 5426 112
+ 5422 112
= 5427 5428
imp 264 1529
imp 121 5430
spec 214 5 1412
spec 5431 1 5432
= 665 563
imp 5434 89
all 5435
imp 5436 89
= 562 1075
imp 5438 89
all 5439
imp 5440 89
+ 4056 112
= 5442 512
+ 5426 127
= 5444 512
imp 5445 204
imp 5443 5446
imp 5441 5447
= 1151 1912
imp 5449 89
all 5450
imp 5451 89
+ 4188 127
= 5453 519
* 1075 1
+ 5455 364
= 5456 519
imp 5457 204
imp 5454 5458
imp 5452 5459
all 5460
= 1676 5064
imp 5462 89
all 5463
imp 5464 89
+ 4393 364
= 5466 690
* 1912 1
+ 5468 17
= 5469 690
imp 5470 204
imp 5467 5471
imp 5465 5472
all 5473
all 5474
s 757
= 562 5476
imp 5477 89
all 5478
imp 5479 89
* 5064 5
+ 5481 112
= 5482 757
* 5064 1
+ 5484 17
= 5485 757
imp 5486 204
imp 5483 5487
imp 5480 5488
all 5489
all 5490
all 5491
= 569 764
= 572 764
imp 5494 204
imp 5493 5495
imp 567 5496
all 5497
all 5498
all 5499
all 5500
spec 581 364 1412
spec 5501 127 5502
spec 5492 17 5503
spec 5475 112 5504
spec 5461 1 5505
spec 5448 5 5506
mp 5437 5507 1412
mp 573 5508 1412
mp 570 5509 1412
mp 108 5433 5510
= 1151 1075
imp 5512 89
all 5513
imp 5514 89
= 5423 512
= 5427 512
imp 5517 264
imp 5516 5518
imp 5515 5519
= 1676 1912
imp 5521 89
all 5522
imp 5523 89
+ 4188 364
= 5525 519
+ 5455 127
= 5527 519
imp 5528 204
imp 5526 5529
imp 5524 5530
all 5531
+ 1912 1
= 5533 5064
imp 5534 89
all 5535
imp 5536 89
+ 4393 512
= 5538 690
imp 5539 5471
imp 5537 5540
all 5541
all 5542
spec 5492 112 5503
spec 5543 17 5544
spec 5532 5 5545
spec 5520 1 5546
mp 567 5547 1412
mp 570 5548 1412
mp 573 5549 1412
mp 204 5511 5550
subst 2257 5 1 5551 2259
subst 1837 1 5 5552 1873
refl 5408
law 5554
subst 5429 5 1 5553 5555
= 1 5442
refl 572
law 5558
subst 5557 572 364 1412 5559
subst 5425 572 5408 5556 5560
subst 5424 364 5408 5561 1412
mp 5409 5421 5562
mp 1599 1412 5563
intro 5564
gen 5565
mp 5407 1412 5566
intro 5567
dne 5568
mp 37 1412 5569
intro 5570
gen 5571
mp 590 1412 5572
intro 5573
dne 5574
intro 5575
mp 598 1412 1412
intro 5577
intro 5578
mp 600 1412 5579
intro 5580
dne 5581
mp 598 5576 5582
intro 5583
mp 287 1412 1412
intro 5585
intro 5586
mp 600 1412 5587
intro 5588
dne 5589
mp 287 5584 5590
intro 5591
mp 601 5592 1412
intro 5593
mp 591 1412 1412
intro 5595
intro 5596
mp 593 1412 5597
intro 5598
dne 5599
mp 591 5594 5600
intro 5601
mp 586 1412 1412
intro 5603
intro 5604
mp 593 1412 5605
intro 5606
dne 5607
mp 586 5602 5608
intro 5609
mp 594 5610 1412
intro 5611
intro 5612
gen 5613
gen 5614
gen 5615
gen 5616
mp 607 5405 5617
intro 5618
s 5423
+ 5620 1
= 5621 5423
imp 5622 89
all 5623
imp 5624 89
spec 181 569 1412
+ 5442 1
= 5627 5423
imp 5628 89
all 5629
imp 5630 89
= 5621 5442
imp 5632 89
all 5633
imp 5634 89
* 1075 112
+ 5636 364
s 5637
+ 5638 1
* 1075 17
+ 5640 127
= 5639 5641
imp 5642 89
all 5643
imp 5644 89
+ 5641 1
= 5646 5
imp 5647 89
all 5648
imp 5649 89
= 5639 5
imp 5651 89
all 5652
imp 5653 89
imp 5650 5654
imp 5645 5655
* 1912 127
+ 5657 512
s 5658
+ 5659 1
= 5660 17
imp 5661 89
all 5662
imp 5663 89
= 5660 5
imp 5665 89
all 5666
imp 5667 89
imp 108 5668
imp 5664 5669
all 5670
s 569
spec 125 5672 1412
spec 5671 572 5673
spec 5656 569 5674
+ 5422 563
+ 5676 1
= 5677 5442
imp 5678 89
all 5679
imp 5680 89
= 5621 5676
imp 5682 89
all 5683
imp 5684 89
+ 5636 1075
= 5639 5686
imp 5687 89
all 5688
imp 5689 89
+ 5686 1
= 5691 5
imp 5692 89
all 5693
imp 5694 89
imp 5695 5654
imp 5690 5696
+ 568 561
spec 5671 5698 5673
spec 5697 572 5699
+ 5422 561
+ 5701 1
= 5702 5676
imp 5703 89
all 5704
imp 5705 89
= 5621 5701
imp 5707 89
all 5708
imp 5709 89
+ 5636 563
= 5639 5711
imp 5712 89
all 5713
imp 5714 89
+ 5711 1
= 5716 5
imp 5717 89
all 5718
imp 5719 89
imp 5720 5654
imp 5715 5721
+ 568 283
spec 5671 5723 5673
spec 5722 5698 5724
= 5672 5723
= 5620 1
imp 5727 5654
spec 110 5672 1412
spec 5728 5723 5729
= 1 5701
addS 568 112
law 5732
refl 5723
law 5734
subst 5731 5723 5672 5733 5735
mp 5726 5730 5736
mp 5710 5725 5737
+ 5422 1
= 5739 5422
imp 5740 89
all 5741
imp 5742 89
+ 5636 1
= 5744 5636
imp 5745 89
all 5746
imp 5747 89
+ 5636 5
= 5716 5749
imp 5750 89
all 5751
imp 5752 89
imp 1728 5753
imp 5748 5754
+ 5657 1
= 5756 5657
imp 5757 89
all 5758
imp 5759 89
+ 5657 17
+ 5761 1
+ 5657 5
= 5762 5763
imp 5764 89
all 5765
imp 5766 89
imp 108 5767
imp 5760 5768
all 5769
* 5064 364
+ 5771 1
= 5772 112
imp 5773 89
all 5774
imp 5775 89
+ 5771 17
+ 5777 1
= 5778 135
imp 5779 89
all 5780
imp 5781 89
imp 108 5782
imp 5776 5783
all 5784
all 5785
spec 144 568 1412
spec 5786 568 5787
spec 5770 283 5788
spec 5755 561 5789
spec 92 568 1412
mp 5743 5790 5791
mp 567 5792 1412
mp 5706 5738 5793
mp 5685 5700 5794
+ 4056 1
= 5796 5442
imp 5797 89
all 5798
imp 5799 89
= 5677 4056
imp 5801 89
all 5802
imp 5803 89
= 5691 5640
imp 5805 89
all 5806
imp 5807 89
+ 5640 1
= 5809 5
imp 5810 89
all 5811
imp 5812 89
imp 5813 5695
imp 5808 5814
+ 5657 1912
+ 5816 1
= 5817 17
imp 5818 89
all 5819
imp 5820 89
= 5817 5
imp 5822 89
all 5823
imp 5824 89
imp 108 5825
imp 5821 5826
all 5827
spec 125 5698 1412
spec 5828 571 5829
spec 5815 572 5830
* 563 168
+ 5832 1
= 5833 4056
imp 5834 89
all 5835
imp 5836 89
= 5677 5832
imp 5838 89
all 5839
imp 5840 89
* 1075 283
= 5691 5842
imp 5843 89
all 5844
imp 5845 89
+ 5842 1
= 5847 5
imp 5848 89
all 5849
imp 5850 89
imp 5851 5695
imp 5846 5852
* 561 6
spec 5828 5854 5829
spec 5853 571 5855
= 5698 5854
= 5676 1
imp 5858 5695
spec 110 5698 1412
spec 5859 5854 5860
= 1 5832
mulS 561 5
law 5863
refl 5854
law 5865
subst 5862 5854 5698 5864 5866
mp 5857 5861 5867
mp 5841 5856 5868
= 1151 563
imp 5870 89
all 5871
imp 5872 89
= 1676 1075
imp 5874 89
all 5875
imp 5876 89
= 5847 4188
imp 5878 89
all 5879
imp 5880 89
imp 4640 5881
imp 5877 5882
= 5533 1912
imp 5884 89
all 5885
imp 5886 89
* 1912 17
+ 5888 1
= 5889 4393
imp 5890 89
all 5891
imp 5892 89
imp 108 5893
imp 5887 5894
all 5895
+ 5064 1
= 5897 112
imp 5898 89
all 5899
imp 5900 89
* 5064 17
+ 5902 1
= 5903 148
imp 5904 89
all 5905
imp 5906 89
imp 108 5907
imp 5901 5908
all 5909
all 5910
spec 157 561 1412
spec 5911 561 5912
spec 5896 6 5913
spec 5883 1 5914
spec 92 561 1412
mp 5873 5915 5916
mp 186 5917 1412
mp 5837 5869 5918
mp 5804 5831 5919
= 572 572
spec 5798 17 1412
mp 5921 5922 5559
intro 5923
mp 5800 5920 5924
mp 5681 5795 5925
mp 5635 5675 5926
= 572 569
= 5442 1
imp 5929 5650
spec 110 572 1412
spec 5930 569 5931
= 1 5423
refl 569
law 5934
subst 5933 569 364 1412 5935
subst 5929 364 569 5936 1412
mp 5928 5932 5937
mp 5631 5927 5938
mp 5625 5626 5939
intro 5940
imp 204 89
spec 559 1 1412
spec 558 5 5943
mp 5942 5944 1412
mp 186 5941 5945
intro 5946
dne 5947
intro 5948
intro 5949
intro 5950
gen 5951
gen 5952
gen 5953
gen 5954
gen 5955
gen 5956
mp 582 5619 5957
intro 5958
imp 272 264
spec 206 5 1412
spec 5960 1 5961
mp 200 5962 1412
mp 204 1840 5963
imp 1529 121
spec 110 5 1412
spec 5965 1 5966
mp 104 5967 1874
mp 108 1412 5968
intro 5969
mp 1838 5964 5970
intro 5971
gen 5972
gen 5973
mp 560 5959 5974
intro 5975
+ 5 317
= 5977 127
spec 4851 317 1412
* 5 428
+ 17 5980
= 5981 1
= 25 42
spec 15 5 1412
spec 5983 317 5984
subst 5982 318 127 5380 5985
mp 5978 5979 5986
intro 5987
mp 4853 1412 5988
intro 5989
gen 5990
mp 321 5375 5991
intro 5992
dne 5993
intro 5994
gen 5995
gen 5996
gen 5997
gen 5998
mp 557 5976 5999
intro 6000
* 6 364
s 6002
* 6003 1
* 1046 17
s 6005
= 6004 6006
imp 6007 89
all 6008
imp 6009 89
imp 2525 6010
all 6011
imp 6012 89
all 6013
imp 204 368
imp 229 6015
all 6016
* 6 512
s 6018
* 6019 1
* 818 17
s 6021
= 6020 6022
imp 6023 89
all 6024
imp 6025 89
imp 423 6026
all 6027
imp 6028 89
all 6029
imp 6030 89
imp 6017 6031
imp 359 6032
spec 442 17 1412
spec 6033 5 6034
mp 493 6035 1412
mp 500 6036 1412
+ 1051 112
= 5 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 5254 6043
imp 6044 89
imp 699 4338
imp 683 6046
all 6047
all 6048
imp 6049 89
imp 6045 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
s 5377
* 427 364
+ 6057 17
* 6056 6058
+ 364 6059
= 6060 462
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 460 6065
imp 6066 89
* 2280 112
s 6068
* 2279 519
+ 6070 127
* 6069 6071
+ 519 6072
= 6073 521
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 518 6078
imp 6079 89
imp 528 6080
imp 511 6081
all 6082
all 6083
imp 6084 89
imp 6067 6085
imp 6086 89
s 308
* 302 127
+ 6089 5
* 6088 6090
+ 127 6091
spec 6053 6092 1412
= 25 427
imp 6094 89
all 6095
imp 6096 89
imp 121 4981
spec 175 5 1412
spec 6098 302 6099
= 128 427
imp 6101 89
all 6102
imp 6103 89
= 25 127
imp 6105 89
all 6106
imp 6107 89
imp 1588 121
imp 928 6109
= 128 17
imp 6111 89
all 6112
imp 6113 89
imp 108 635
imp 6114 6115
all 6116
spec 125 5 1412
spec 6117 112 6118
spec 6110 302 6119
mp 6108 6120 1412
+ 2575 1
= 6122 427
imp 6123 89
all 6124
imp 6125 89
= 128 2575
imp 6127 89
all 6128
imp 6129 89
= 1584 723
imp 6131 89
all 6132
imp 6133 89
+ 723 1
= 6135 5
imp 6136 89
all 6137
imp 6138 89
imp 6139 1588
imp 6134 6140
= 4097 17
imp 6142 89
all 6143
imp 6144 89
imp 108 4101
imp 6145 6146
all 6147
spec 125 112 1412
spec 6148 738 6149
spec 6141 302 6150
= 112 738
imp 1723 1588
spec 110 112 1412
spec 6153 738 6154
= 1 2575
spec 56 112 1412
refl 738
law 6158
subst 6156 738 112 6157 6159
mp 6152 6155 6160
mp 6130 6151 6161
= 128 127
imp 6163 89
all 6164
imp 6165 89
= 216 283
imp 6167 89
all 6168
imp 6169 89
= 216 561
imp 6171 89
all 6172
imp 6173 89
= 6135 568
imp 6175 89
all 6176
imp 6177 89
imp 1588 6178
imp 6174 6179
= 216 563
imp 6181 89
all 6182
imp 6183 89
* 51 17
+ 6185 1
= 6186 4056
imp 6187 89
all 6188
imp 6189 89
imp 108 6190
imp 6184 6191
all 6192
= 6186 148
imp 6194 89
all 6195
imp 6196 89
imp 108 6197
imp 493 6198
all 6199
all 6200
spec 157 51 1412
spec 6201 168 6202
spec 6193 112 6203
spec 6180 112 6204
spec 220 17 1412
mp 6170 6205 6206
spec 92 112 1412
mp 6166 6207 6208
mp 6126 6162 6209
mp 6104 6121 6210
mp 6097 6100 6211
mp 460 1412 6212
* 1 6090
+ 6214 127
* 6215 303
+ 6216 5
= 6092 6217
spec 6062 6215 1412
s 470
* 6220 6058
+ 364 6221
* 1 6058
+ 6223 364
* 6224 428
+ 6225 17
= 6222 6226
s 5255
* 1045 512
+ 6229 5
* 6228 6230
+ 512 6231
* 1 6230
+ 6233 512
* 6234 1046
+ 6235 5
= 6232 6236
all 6237
s 5274
* 2279 17
+ 6240 5
* 6239 6241
+ 17 6242
* 1 6241
+ 6244 17
* 6245 2280
+ 6246 5
= 6243 6247
all 6248
all 6249
spec 455 302 1412
spec 6250 127 6251
spec 6238 5 6252
spec 6227 1 6253
mp 6218 6219 6254
intro 6255
mp 6064 6213 6256
intro 6257
mp 6067 1412 6258
= 5317 6072
imp 6260 89
all 6261
imp 6262 89
= 690 4775
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 4774 6268
imp 6269 89
* 2792 1
= 6271 5
imp 6272 89
all 6273
imp 6274 89
+ 690 5
= 6276 4775
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 4774 6281
imp 6282 89
imp 6275 6283
imp 6270 6284
+ 6229 112
* 6006 6286
* 561 690
s 6288
= 169 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 17
= 757 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
* 6289 1
= 6303 5
imp 6304 89
all 6305
imp 6306 89
+ 757 5
= 6308 6295
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6293 6313
imp 6314 89
imp 6307 6315
imp 6302 6316
all 6317
* 1226 1
= 6319 5
imp 6320 89
all 6321
imp 6322 89
+ 764 5
= 6324 2783
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 2782 6329
imp 6330 89
imp 6323 6331
imp 2790 6332
all 6333
all 6334
= 792 462
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 460 6340
imp 6341 89
+ 792 5
= 6343 462
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 460 6348
imp 6349 89
imp 474 6350
imp 6342 6351
all 6352
all 6353
all 6354
spec 488 512 1412
spec 6355 364 6356
spec 6335 5 6357
spec 6318 1 6358
spec 6285 6287 6359
mp 528 6360 1412
= 5317 6069
imp 6362 89
all 6363
imp 6364 89
* 1092 127
s 6366
= 6271 6367
imp 6368 89
all 6369
imp 6370 89
* 6367 5
= 6271 6372
imp 6373 89
all 6374
imp 6375 89
imp 6371 6376
= 6303 17
imp 6378 89
all 6379
imp 6380 89
= 6303 69
imp 6382 89
all 6383
imp 6384 89
imp 6381 6385
all 6386
spec 249 6003 1412
spec 6387 6006 6388
spec 6377 6286 6389
= 7 512
imp 6391 89
all 6392
imp 6393 89
* 2328 1
= 6395 6367
imp 6396 89
all 6397
imp 6398 89
imp 6394 6399
spec 6400 5 1412
mp 511 6401 1412
mp 6365 6390 6402
mp 6263 6361 6403
intro 6404
intro 6405
gen 6406
gen 6407
mp 6084 6259 6408
intro 6409
mp 6087 6093 6410
intro 6411
mp 6055 1412 6412
intro 6413
gen 6414
mp 6014 6037 6415
intro 6416
dne 6417
intro 6418
intro 6419
intro 6420
gen 6421
gen 6422
gen 6423
gen 6424
mp 552 6001 6425
intro 6426
mp 460 1412 1412
intro 6428
intro 6429
mp 468 1412 6430
intro 6431
dne 6432
mp 460 1412 6433
mp 466 1412 1412
intro 6435
intro 6436
mp 468 1412 6437
intro 6438
dne 6439
+ 512 17
= 6441 6038
imp 6442 89
all 6443
imp 6444 89
= 5255 17
imp 6446 89
all 6447
+ 519 112
+ 2285 127
= 6449 6450
imp 6451 89
all 6452
imp 6453 89
* 8 1046
+ 6455 112
= 6441 6456
spec 6452 8 1412
* 18 2280
+ 6459 127
= 4384 6460
* 5 1046
+ 6462 112
= 1 519
refl 512
law 6465
subst 6464 512 6463 1412 6466
* 17 2280
+ 6468 127
+ 6469 1
= 6470 6460
* 2280 5
= 1 6472
refl 5255
law 6474
subst 6473 5255 17 1412 6475
subst 1600 17 5255 6476 1602
+ 6469 6472
= 6478 1
* 127 364
* 1 6480
* 1 364
* 5 6480
* 5 364
+ 6484 112
+ 6483 6485
+ 5 6486
+ 6482 6487
+ 6481 6488
+ 1 6489
= 1 6460
= 6460 1
+ 6483 6484
+ 5 6493
+ 6482 6494
+ 6481 6495
+ 1 6496
+ 6497 112
* 364 512
* 5 6499
* 5 512
* 17 6499
* 17 512
+ 6502 6503
+ 17 6504
+ 6501 6505
+ 6500 6506
+ 5 6507
+ 6508 127
= 6509 1
+ 6496 112
+ 1 6511
+ 6507 127
+ 5 6513
= 6514 8
= 6513 1
+ 6495 112
+ 6481 6517
+ 6506 127
+ 6500 6519
+ 6500 1
= 6520 6521
= 6519 1
+ 6494 112
+ 6482 6524
+ 6505 127
+ 6501 6526
+ 6501 1
= 6527 6528
= 6526 1
+ 6493 112
+ 5 6531
+ 6504 127
+ 17 6533
= 6534 25
+ 6504 1
+ 6503 1
+ 6502 6537
= 6536 6538
* 512 519
* 112 6540
+ 6541 5
+ 6542 1
+ 6541 8
= 6543 6544
all 6545
spec 23 6483 1412
spec 6546 6484 6547
spec 6539 112 6548
refl 6532
law 6550
subst 6535 6531 6486 6549 6551
+ 6505 1
+ 17 6536
= 6553 6554
+ 112 8
= 159 6556
all 6557
spec 23 5 1412
spec 6558 6493 6559
spec 6555 112 6560
subst 6530 6532 6487 6552 6561
refl 6525
law 6563
subst 6529 6524 6487 6562 6564
+ 6506 1
+ 6501 6553
= 6566 6567
* 17 519
+ 6569 5
+ 6570 1
+ 6569 8
= 6571 6572
all 6573
spec 23 6482 1412
spec 6574 6494 6575
spec 6568 112 6576
subst 6523 6525 6488 6565 6577
refl 6518
law 6579
subst 6522 6517 6488 6578 6580
+ 6507 1
+ 6500 6566
= 6582 6583
* 17 6540
+ 6585 5
+ 6586 1
+ 6585 8
= 6587 6588
all 6589
spec 23 6481 1412
spec 6590 6495 6591
spec 6584 112 6592
subst 6516 6518 6489 6581 6593
refl 6512
law 6595
subst 6515 6511 6489 6594 6596
+ 6508 1
+ 5 6582
= 6598 6599
spec 23 1 1412
spec 22 6496 6601
spec 6600 112 6602
subst 6510 6512 6490 6597 6603
= 6460 5410
= 6459 1
+ 6480 364
+ 51 6607
* 13 6608
+ 5 17
+ 6499 512
+ 51 6611
* 6610 6612
= 6613 1
+ 6481 6482
+ 1 6615
+ 6616 6494
+ 6500 6501
+ 5 6618
+ 6619 6505
= 6620 1
+ 6615 6494
+ 1 6622
+ 6618 6505
+ 5 6624
= 6625 8
+ 6618 1
+ 6500 6528
= 6627 6628
spec 6590 6482 6591
spec 6629 6494 6630
refl 6623
law 6632
subst 6626 6622 6496 6631 6633
+ 6619 1
+ 5 6627
= 6635 6636
spec 22 6615 6601
spec 6637 6494 6638
subst 6621 6623 6497 6634 6639
* 1 6608
* 5 6608
+ 6641 6642
* 5 6612
* 17 6612
+ 6644 6645
= 6646 1
+ 6616 6642
+ 6619 6645
= 6649 6635
= 6645 1
* 5 51
* 5 6607
+ 6652 6653
* 17 51
* 17 6611
+ 6655 6656
= 6657 1
+ 5 6653
+ 17 6656
= 6660 25
+ 6499 1
* 17 6662
+ 6502 70
= 6663 6664
* 112 8
+ 148 238
= 6666 6667
all 6668
spec 74 5 1412
spec 6669 6480 6670
spec 6665 364 6671
refl 6659
law 6673
subst 6661 6653 6493 6672 6674
+ 1 6656
= 6657 6676
spec 53 5 1412
refl 6654
law 6679
subst 6677 6652 5 6678 6680
subst 6658 6659 6494 6675 6681
* 17 216
+ 6655 70
= 6683 6684
spec 6669 51 6670
spec 6685 6607 6686
subst 6651 6654 6494 6682 6687
refl 6648
law 6689
subst 6650 6642 6494 6688 6690
+ 1 6645
= 6646 6692
= 6644 1
* 1 6607
+ 52 6695
* 5 6611
+ 6652 6697
= 6698 1
+ 1 6695
+ 5 6697
= 6701 8
* 5 6662
+ 6500 59
= 6703 6704
spec 74 1 1412
spec 73 6480 6706
spec 6705 364 6707
refl 6700
law 6709
subst 6702 6695 6615 6708 6710
+ 1 6697
= 6698 6712
spec 53 1 1412
refl 6696
law 6715
subst 6713 52 1 6714 6716
subst 6699 6700 6616 6711 6717
* 5 216
+ 6652 59
= 6719 6720
spec 73 51 6706
spec 6721 6607 6722
subst 6694 6696 6616 6718 6723
refl 6643
law 6725
subst 6693 6641 6616 6724 6726
subst 6647 6648 6617 6691 6727
* 6610 1
+ 59 70
= 6729 6730
spec 80 1 1412
spec 79 5 6732
spec 6731 6608 6733
subst 6614 6643 6617 6728 6734
subst 6614 6617 6497 6640 6735
* 13 1046
* 6610 2280
= 6738 6729
= 2280 1
+ 6607 51
+ 6611 51
= 6742 1
+ 51 364
+ 6480 6744
+ 6499 216
+ 51 6662
= 6746 6747
+ 6540 8
+ 6540 1
+ 5 6750
= 6749 6751
all 6752
spec 34 6480 1412
spec 6753 51 6754
spec 6748 364 6755
+ 364 51
+ 6480 6757
+ 512 51
+ 6499 6759
= 6760 6662
+ 1 512
= 4097 6762
spec 15 364 1412
spec 6763 51 6764
refl 6758
law 6766
subst 6761 6757 6744 6765 6767
+ 6611 1
+ 6499 4097
= 6769 6770
+ 6540 5
+ 6772 1
= 6773 6749
all 6774
spec 23 6480 1412
spec 6775 364 6776
spec 6771 51 6777
subst 6743 6758 6745 6768 6778
subst 6743 6745 6608 6756 6779
s 6607
= 1 6742
+ 6607 0
s 6783
+ 6611 0
s 6785
= 6786 193
add0 6607
law 6788
refl 6784
law 6790
subst 6787 6783 6607 6789 6791
addS 6607 0
law 6793
subst 6743 6784 6781 6792 6794
refl 6741
law 6796
subst 6782 6741 6781 6795 6797
= 2280 193
= 2279 1
+ 51 127
* 6801 364
* 6744 512
= 6803 1
+ 364 6480
spec 6763 6480 6764
+ 723 6480
+ 2590 6499
+ 1 6499
= 6808 6809
spec 56 364 1412
refl 6807
law 6812
subst 6810 723 364 6811 6813
* 6744 1
* 364 1
+ 55 6816
= 6815 6817
+ 51 5
* 6819 1
+ 55 59
= 6820 6821
all 6822
spec 80 51 1412
spec 6823 127 6824
spec 6818 364 6825
subst 6804 6807 6805 6814 6826
subst 6804 6805 6607 6806 6827
* 1 512
= 2279 6829
= 563 1
+ 127 51
= 1584 5414
spec 15 127 1412
spec 6833 51 6834
= 1 6757
= 6757 1
+ 127 0
s 6838
+ 364 0
s 6840
= 6841 193
add0 127
law 6843
refl 6839
law 6845
subst 6842 6838 127 6844 6846
addS 127 0
law 6848
subst 6837 6839 561 6847 6849
refl 6832
law 6851
subst 6836 6832 561 6850 6852
subst 6831 6832 6801 6835 6853
refl 1045
law 6855
subst 6830 561 6801 6854 6856
subst 6800 6802 6607 6828 6857
refl 1046
law 6859
subst 6799 1045 6607 6858 6860
subst 6740 6781 6741 6798 6861
subst 6740 6741 6608 6780 6862
refl 6737
law 6864
subst 6739 1046 6608 6863 6865
= 6459 2285
spec 5983 1 5984
refl 6455
law 6869
subst 6867 8 13 6868 6870
subst 6606 6737 6609 6866 6871
subst 6606 6609 6497 6736 6872
refl 6456
law 6874
subst 6605 6455 6497 6873 6875
subst 6492 6498 6490 6604 6876
subst 6491 6456 6490 6877 6875
+ 6487 6616
+ 6503 127
+ 6502 6880
+ 17 6881
+ 6882 6619
= 6883 1
+ 6482 6486
+ 6481 6885
+ 1 6886
+ 5 6887
+ 6501 6881
+ 6500 6889
+ 5 6890
+ 17 6891
= 6892 1
+ 5 6886
+ 1 6894
+ 17 6890
+ 5 6896
= 6897 8
= 6896 1
+ 5 6885
+ 6481 6900
+ 17 6889
+ 6500 6902
= 6903 6521
+ 17 6528
+ 6501 25
= 6905 6906
+ 5 113
= 6556 6908
all 6909
spec 34 5 1412
spec 6910 6482 6911
spec 6907 6486 6912
refl 6901
law 6914
subst 6904 6900 6488 6913 6915
+ 17 6521
+ 6500 25
= 6917 6918
spec 6910 6481 6911
spec 6919 6885 6920
subst 6899 6901 6489 6916 6921
refl 6895
law 6923
subst 6898 6894 6489 6922 6924
spec 6910 1 6911
spec 32 6886 6926
subst 6893 6895 6490 6925 6927
+ 6486 6616
+ 5 6929
+ 6881 6619
+ 17 6931
= 6932 25
= 6931 1
+ 6482 6485
+ 6481 6935
+ 1 6936
+ 6483 6937
+ 6501 6880
+ 6500 6939
+ 5 6940
+ 6502 6941
= 6942 1
+ 6483 6936
+ 1 6944
+ 6502 6940
+ 5 6946
= 6947 8
= 6946 1
+ 6483 6935
+ 6481 6950
+ 6502 6939
+ 6500 6952
= 6953 6521
+ 6502 6528
+ 6502 1
+ 6501 6956
= 6955 6957
+ 6541 1
+ 5 6959
= 6544 6960
all 6961
spec 34 6483 1412
spec 6962 6482 6963
spec 6958 6485 6964
refl 6951
law 6966
subst 6954 6950 6885 6965 6967
+ 6502 6521
+ 6500 6956
= 6969 6970
spec 6962 6481 6963
spec 6971 6935 6972
subst 6949 6951 6886 6968 6973
refl 6945
law 6975
subst 6948 6944 6886 6974 6976
+ 6502 8
+ 5 6956
= 6978 6979
spec 6962 1 6963
spec 6980 6936 6981
subst 6943 6945 6887 6977 6982
+ 6485 6616
+ 6483 6984
+ 6880 6619
+ 6502 6986
= 6987 6956
= 6986 1
+ 6482 112
+ 6481 6990
+ 1 6991
+ 6484 6992
+ 6501 127
+ 6500 6994
+ 5 6995
+ 6503 6996
= 6997 1
+ 6484 6991
+ 1 6999
+ 6503 6995
+ 5 7001
= 7002 8
= 7001 1
+ 6484 6990
+ 6481 7005
+ 6503 6994
+ 6500 7007
= 7008 6521
+ 6503 6528
+ 6501 6537
= 7010 7011
* 112 519
+ 7013 8
+ 7013 1
+ 5 7015
= 7014 7016
all 7017
spec 34 6484 1412
spec 7018 6482 7019
spec 7012 112 7020
refl 7006
law 7022
subst 7009 7005 6935 7021 7023
+ 6503 6521
+ 6500 6537
= 7025 7026
spec 7018 6481 7019
spec 7027 6990 7028
subst 7004 7006 6936 7024 7029
refl 7000
law 7031
subst 7003 6999 6936 7030 7032
+ 6503 8
+ 5 6537
= 7034 7035
spec 7018 1 7019
spec 7036 6991 7037
subst 6998 7000 6937 7033 7038
+ 112 6616
+ 6484 7040
+ 127 6619
+ 6503 7042
= 7043 6537
= 7042 1
+ 112 6615
+ 1 7046
+ 127 6618
+ 5 7048
= 7049 8
= 7048 1
+ 112 6482
+ 6481 7052
+ 127 6501
+ 6500 7054
= 7055 6521
= 128 5410
spec 15 112 1412
spec 7057 6482 7058
refl 7053
law 7060
subst 7056 7052 6990 7059 7061
+ 127 6521
+ 6500 128
= 7063 7064
+ 364 8
+ 5 1584
= 7066 7067
all 7068
spec 34 112 1412
spec 7069 6481 7070
spec 7065 6482 7071
subst 7051 7053 6991 7062 7072
refl 7047
law 7074
subst 7050 7046 6991 7073 7075
+ 127 8
+ 5 128
= 7077 7078
spec 7069 1 7070
spec 7079 6615 7080
subst 7045 7047 6992 7076 7081
refl 7041
law 7083
subst 7044 7040 6992 7082 7084
+ 6880 1
+ 6503 128
= 7086 7087
+ 7013 5
+ 7089 1
= 7090 7014
all 7091
spec 23 6484 1412
spec 7092 112 7093
spec 7088 6616 7094
subst 6989 7041 6993 7085 7095
subst 6989 6993 6937 7039 7096
refl 6985
law 7098
subst 6988 6984 6937 7097 7099
+ 6881 1
+ 6502 7086
= 7101 7102
spec 6546 6485 6547
spec 7103 6616 7104
subst 6934 6985 6938 7100 7105
subst 6934 6938 6887 6983 7106
refl 6930
law 7108
subst 6933 6929 6887 7107 7109
+ 6882 1
+ 17 7101
= 7111 7112
spec 6558 6486 6559
spec 7113 6616 7114
subst 6884 6930 6888 7110 7115
subst 6884 6888 6490 6928 7116
+ 6487 5255
+ 6882 6472
= 7119 7111
= 6472 1
* 6608 1
* 6612 5
= 7123 1
* 6607 1
+ 55 7125
* 51 5
* 6611 5
+ 7127 7128
= 7129 1
+ 1 7125
+ 5 7128
= 7132 8
= 7128 1
* 6480 1
+ 7135 6816
* 6499 5
* 512 5
+ 7137 7138
= 7139 1
+ 6481 6816
+ 6500 7138
= 7142 6521
* 512 1
= 7144 6829
spec 66 364 1412
spec 7145 1 7146
refl 7141
law 7148
subst 7143 6816 6482 7147 7149
+ 1 7138
= 7139 7151
= 7137 1
* 127 6482
* 364 6501
= 7155 1
* 1 127
* 7157 364
* 6484 1
* 5 6816
= 7159 7160
spec 86 1 1412
spec 85 127 7162
spec 7161 364 7163
* 127 1
* 7165 364
* 364 5
* 7167 512
= 7168 6829
= 6816 6482
spec 66 127 1412
spec 7170 1 7171
refl 7166
law 7173
subst 7169 7165 7157 7172 7174
= 1 7168
* 7167 1
* 364 59
= 7177 7178
* 7138 1
* 512 59
= 7180 7181
all 7182
spec 86 127 1412
spec 7183 1 7184
spec 7179 364 7185
subst 7176 7166 7154 7186 7174
subst 7156 7166 7158 7175 7187
subst 7156 7158 6481 7164 7188
* 127 6816
* 364 7138
= 7191 6816
refl 7190
law 7193
subst 7192 6816 6482 7147 7194
* 6499 1
* 364 7144
= 7196 7197
spec 7183 364 7184
spec 7198 1 7199
subst 7153 7190 7154 7195 7200
subst 7153 7154 6481 7189 7201
refl 7136
law 7203
subst 7152 7135 6481 7202 7204
subst 7140 7141 6615 7150 7205
* 6611 1
+ 7196 7144
= 7207 7208
* 6772 1
* 6540 1
+ 7211 59
= 7210 7212
all 7213
spec 80 6480 1412
spec 7214 364 7215
spec 7209 1 7216
subst 7134 7136 6615 7206 7217
refl 7131
law 7219
subst 7133 7125 6615 7218 7220
+ 1 7128
= 7129 7222
spec 56 1 1412
refl 7126
law 7225
subst 7223 55 1 7224 7226
subst 7130 7131 6616 7221 7227
* 6612 1
+ 55 7207
= 7229 7230
spec 6823 6607 6824
spec 7231 1 7232
subst 7124 7126 6616 7228 7233
= 6472 64
subst 7235 1046 6608 6863 6475
subst 7121 7122 6616 7234 7236
refl 7118
law 7238
subst 7120 5255 6616 7237 7239
+ 1 6472
= 6478 7241
= 6469 1
= 6469 5410
= 6468 1
= 6468 70
refl 6462
law 7247
subst 7246 1046 6608 6863 7248
subst 7245 6642 6494 6688 7249
refl 6463
law 7251
subst 7244 6462 6494 7250 7252
subst 7243 6524 6487 6562 7253
+ 6463 5255
refl 7255
law 7256
subst 7242 6463 6487 7254 7257
subst 6479 7118 6879 7240 7258
subst 6479 6879 6490 7117 7259
subst 6479 6490 6456 6878 7260
subst 6471 5255 17 6477 7261
subst 6461 6463 512 6467 7262
mp 6457 6458 7263
intro 7264
mp 6454 1412 7265
intro 7266
gen 7267
mp 6448 1412 7268
intro 7269
dne 7270
mp 6445 1412 7271
intro 7272
gen 7273
mp 465 6440 7274
intro 7275
dne 7276
mp 479 6434 7277
intro 7278
intro 7279
intro 7280
gen 7281
gen 7282
gen 7283
gen 7284
gen 7285
mp 489 6427 7286
intro 7287
* 127 112
+ 7289 17
* 666 7290
+ 112 7291
= 7292 1
* 5 112
* 1 7294
* 17 112
* 1 7296
* 112 112
* 17 7298
* 1 7299
+ 17 7296
+ 5 7301
+ 7300 7302
+ 7297 7303
+ 7295 7304
+ 64 7305
* 5 7290
+ 7307 112
* 7308 561
+ 7309 17
= 1 7310
= 7310 1
+ 7300 7301
+ 7297 7313
+ 7295 7314
+ 64 7315
+ 7316 5
* 5 17
* 17 127
* 5 7319
* 112 127
* 5 7321
* 127 127
* 112 7323
* 5 7324
+ 112 7321
+ 7325 7326
+ 7322 7327
+ 7320 7328
+ 7318 7329
+ 7330 17
= 7331 1
+ 7315 5
+ 64 7333
+ 7329 17
+ 7318 7335
+ 7318 1
= 7336 7337
= 7335 1
+ 7314 5
+ 7295 7340
+ 7328 17
+ 7320 7342
+ 7320 1
= 7343 7344
= 7342 1
+ 7313 5
+ 7297 7347
+ 7327 17
+ 7322 7349
+ 7322 1
= 7350 7351
= 7349 1
+ 7301 5
+ 7300 7354
+ 7326 17
+ 7325 7356
+ 7325 1
= 7357 7358
= 7356 1
+ 5 7296
+ 17 7361
+ 112 25
+ 17 113
= 7363 7364
all 7079
spec 34 17 1412
spec 7366 5 7367
spec 7365 7296 7368
+ 7296 5
+ 17 7370
+ 7321 17
+ 112 7372
= 7373 113
+ 7321 1
+ 1 7321
= 7375 7376
spec 15 7296 1412
spec 7377 5 7378
refl 7371
law 7380
subst 7374 7370 7361 7379 7381
+ 7326 1
+ 112 7375
= 7383 7384
+ 4175 1
= 7386 7077
all 7387
spec 23 17 1412
spec 7388 7296 7389
spec 7385 5 7390
subst 7360 7371 7362 7382 7391
subst 7360 7362 7302 7369 7392
refl 7355
law 7394
subst 7359 7354 7302 7393 7395
+ 7327 1
+ 7325 7383
= 7397 7398
* 364 364
* 127 7400
* 17 7401
+ 7402 5
+ 7403 1
+ 7402 8
= 7404 7405
all 7406
spec 23 7300 1412
spec 7407 7301 7408
spec 7399 5 7409
subst 7353 7355 7303 7396 7410
refl 7348
law 7412
subst 7352 7347 7303 7411 7413
+ 7328 1
+ 7322 7397
= 7415 7416
* 17 6480
+ 7418 5
+ 7419 1
+ 7418 8
= 7420 7421
all 7422
spec 23 7297 1412
spec 7423 7313 7424
spec 7417 5 7425
subst 7346 7348 7304 7414 7426
refl 7341
law 7428
subst 7345 7340 7304 7427 7429
+ 7329 1
+ 7320 7415
= 7431 7432
* 112 364
* 17 7434
+ 7435 5
+ 7436 1
+ 7435 8
= 7437 7438
all 7439
spec 23 7295 1412
spec 7440 7314 7441
spec 7433 5 7442
subst 7339 7341 7305 7430 7443
refl 7334
law 7445
subst 7338 7333 7305 7444 7446
+ 7330 1
+ 7318 7431
= 7448 7449
+ 7370 1
+ 7296 8
= 7451 7452
all 7453
spec 23 64 1412
spec 7454 7315 7455
spec 7450 5 7456
subst 7332 7334 7306 7447 7457
= 7310 42
= 7309 1
+ 7297 17
+ 64 7461
+ 51 112
* 7462 7463
+ 7322 112
+ 7318 7465
* 7466 6801
= 7467 1
+ 64 7295
+ 7469 7314
+ 7318 7320
+ 7471 1
+ 7318 7344
= 7472 7473
spec 7454 7295 7455
spec 7474 7314 7475
* 64 7463
* 7461 7463
+ 7477 7478
* 7318 6801
* 7465 6801
+ 7480 7481
= 7482 1
+ 7469 7478
+ 7471 7481
= 7485 7472
= 7481 1
+ 7297 7300
+ 7488 7301
+ 7322 7325
+ 7490 1
+ 7322 7358
= 7491 7492
spec 7423 7300 7424
spec 7493 7301 7494
* 7297 7463
* 17 7463
+ 7496 7497
* 7322 6801
* 112 6801
+ 7499 7500
= 7501 1
+ 7488 7497
+ 7490 7500
= 7504 7491
= 7500 1
+ 6655 7296
* 112 51
+ 7508 7321
= 7509 7376
spec 53 17 1412
refl 7507
law 7512
subst 7510 6655 17 7511 7513
* 112 216
+ 7508 238
= 7515 7516
* 127 8
* 127 5
+ 7519 7165
= 7518 7520
all 7521
spec 74 17 1412
spec 7522 51 7523
spec 7517 112 7524
subst 7506 7507 7301 7514 7525
refl 7503
law 7527
subst 7505 7497 7301 7526 7528
+ 1 7500
= 7501 7530
= 7499 1
* 7297 51
* 7297 112
+ 7533 7534
* 7322 51
* 7322 127
+ 7536 7537
= 7538 1
+ 7297 7534
+ 7322 7537
= 7541 7351
= 7537 1
* 7296 112
* 1 7544
* 7321 127
* 5 7546
= 7547 59
* 7321 1
* 112 7165
= 7549 7550
* 7519 1
* 127 59
= 7552 7553
all 7554
spec 86 17 1412
spec 7555 112 7556
spec 7551 112 7557
refl 7545
law 7559
subst 7548 7544 7299 7558 7560
* 7322 1
* 5 7549
= 7562 7563
spec 85 7296 7162
spec 7564 112 7565
subst 7543 7545 7300 7561 7566
refl 7540
law 7568
subst 7542 7534 7300 7567 7569
+ 1 7537
= 7538 7571
spec 53 7297 1412
refl 7535
law 7574
subst 7572 7533 7297 7573 7575
subst 7539 7540 7488 7570 7576
* 7322 216
+ 7536 7562
= 7578 7579
* 7418 8
* 7418 5
* 7418 1
+ 7582 7583
= 7581 7584
all 7585
spec 74 7297 1412
spec 7586 51 7587
spec 7580 112 7588
subst 7532 7535 7488 7577 7589
refl 7498
law 7591
subst 7531 7496 7488 7590 7592
subst 7502 7503 7489 7529 7593
* 7465 1
+ 7562 238
= 7595 7596
* 7419 1
+ 7583 59
= 7598 7599
all 7600
spec 80 7297 1412
spec 7601 17 7602
spec 7597 7463 7603
subst 7487 7498 7489 7594 7604
subst 7487 7489 7314 7495 7605
refl 7484
law 7607
subst 7486 7478 7314 7606 7608
+ 1 7481
= 7482 7610
= 7480 1
* 64 51
* 64 112
+ 7613 7614
* 7318 51
* 7318 127
+ 7616 7617
= 7618 1
+ 64 7614
+ 7318 7617
= 7621 7337
* 7318 1
* 5 70
= 7623 7624
spec 85 5 7162
spec 7625 112 7626
refl 7620
law 7628
subst 7622 7614 7295 7627 7629
+ 1 7617
= 7618 7631
spec 53 64 1412
refl 7615
law 7634
subst 7632 7613 64 7633 7635
subst 7619 7620 7469 7630 7636
* 7318 216
+ 7616 7623
= 7638 7639
* 7296 8
* 7296 5
* 7296 1
+ 7642 7643
= 7641 7644
all 7645
spec 74 64 1412
spec 7646 51 7647
spec 7640 112 7648
subst 7612 7615 7469 7637 7649
refl 7479
law 7651
subst 7611 7477 7469 7650 7652
subst 7483 7484 7470 7609 7653
* 7466 1
+ 7623 7595
= 7655 7656
* 7370 1
+ 7643 59
= 7658 7659
all 7660
spec 80 64 1412
spec 7661 7461 7662
spec 7657 7463 7663
subst 7468 7479 7470 7654 7664
subst 7468 7470 7316 7476 7665
* 7462 283
* 7466 561
= 7668 7655
= 561 1
+ 112 51
spec 7057 51 7058
= 1 6832
= 6832 1
+ 112 0
s 7675
= 6839 193
add0 112
law 7678
refl 7676
law 7680
subst 7677 7675 112 7679 7681
addS 112 0
law 7683
subst 7674 7676 283 7682 7684
refl 7671
law 7686
subst 7673 7671 283 7685 7687
subst 7670 7671 7463 7672 7688
refl 7667
law 7690
subst 7669 283 7463 7689 7691
* 1 561
= 7309 7693
= 7308 1
+ 64 7297
+ 7696 17
+ 7318 7322
+ 7698 1
+ 7318 7351
= 7699 7700
spec 7454 7297 7455
spec 7701 17 7702
= 7308 4384
= 7307 1
* 1 7361
* 5 25
+ 7318 59
= 7707 7708
spec 73 5 6706
spec 7709 7296 7710
= 7307 59
= 7290 1
= 7290 42
= 7165 7157
spec 66 112 1412
spec 7715 17 7716
refl 445
law 7718
subst 7714 348 7296 7717 7719
subst 7713 7370 7361 7379 7720
refl 448
law 7722
subst 7712 445 7361 7721 7723
subst 7705 7706 7696 7711 7724
refl 449
law 7726
subst 7704 448 7696 7725 7727
subst 7695 7697 7462 7703 7728
refl 450
law 7730
subst 7694 449 7462 7729 7731
subst 7460 7667 7464 7692 7732
subst 7460 7464 7316 7666 7733
refl 451
law 7735
subst 7459 450 7316 7734 7736
subst 7312 7317 7306 7458 7737
subst 7311 451 7306 7738 7736
+ 7300 7361
+ 7297 7740
+ 7295 7741
+ 64 7742
+ 17 7743
+ 17 7321
+ 7325 7745
+ 7322 7746
+ 7320 7747
+ 7318 7748
+ 112 7749
= 7750 1
+ 17 7742
+ 64 7752
+ 112 7748
+ 7318 7754
= 7755 7337
= 7754 1
+ 17 7741
+ 7295 7758
+ 112 7747
+ 7320 7760
= 7761 7344
= 7760 1
+ 17 7740
+ 7297 7764
+ 112 7746
+ 7322 7766
= 7767 7351
= 7766 1
+ 7300 7362
+ 112 7745
+ 7325 7771
= 7772 7358
refl 7770
law 7774
subst 7773 7362 7302 7369 7775
+ 112 7358
+ 7325 113
= 7777 7778
spec 7366 7300 7367
spec 7779 7361 7780
subst 7769 7770 7303 7776 7781
refl 7765
law 7783
subst 7768 7764 7303 7782 7784
+ 112 7351
+ 7322 113
= 7786 7787
spec 7366 7297 7367
spec 7788 7740 7789
subst 7763 7765 7304 7785 7790
refl 7759
law 7792
subst 7762 7758 7304 7791 7793
+ 112 7344
+ 7320 113
= 7795 7796
spec 7366 7295 7367
spec 7797 7741 7798
subst 7757 7759 7305 7794 7799
refl 7753
law 7801
subst 7756 7752 7305 7800 7802
+ 112 7337
+ 7318 113
= 7804 7805
spec 7366 64 7367
spec 7806 7742 7807
subst 7751 7753 7306 7803 7808
= 7292 113
= 7291 1
* 1 112
+ 1 7812
+ 51 7813
* 7814 7361
* 5 127
+ 5 7816
+ 51 7817
* 7818 7745
= 7819 1
+ 7295 7488
+ 64 7821
+ 7361 7822
+ 7320 7490
+ 7318 7824
+ 7745 7825
= 7826 1
+ 7300 7296
+ 7297 7828
+ 7295 7829
+ 64 7830
+ 5 7831
+ 7325 7321
+ 7322 7833
+ 7320 7834
+ 7318 7835
+ 17 7836
= 7837 1
+ 5 7830
+ 64 7839
+ 17 7835
+ 7318 7841
= 7842 7337
= 7841 1
+ 5 7829
+ 7295 7845
+ 17 7834
+ 7320 7847
= 7848 7344
= 7847 1
+ 5 7828
+ 7297 7851
+ 17 7833
+ 7322 7853
= 7854 7351
+ 17 7358
+ 7325 25
= 7856 7857
spec 6910 7300 6911
spec 7858 7296 7859
refl 7852
law 7861
subst 7855 7851 7740 7860 7862
+ 17 7351
+ 7322 25
= 7864 7865
spec 6910 7297 6911
spec 7866 7828 7867
subst 7850 7852 7741 7863 7868
refl 7846
law 7870
subst 7849 7845 7741 7869 7871
+ 17 7344
+ 7320 25
= 7873 7874
spec 6910 7295 6911
spec 7875 7829 7876
subst 7844 7846 7742 7872 7877
refl 7840
law 7879
subst 7843 7839 7742 7878 7880
+ 17 7337
+ 7318 25
= 7882 7883
spec 6910 64 6911
spec 7884 7830 7885
subst 7838 7840 7743 7881 7886
+ 7296 7822
+ 5 7888
+ 7321 7825
+ 17 7890
= 7891 25
= 7890 1
+ 7296 7821
+ 64 7894
+ 7321 7824
+ 7318 7896
= 7897 7337
= 7896 1
+ 7296 7488
+ 7295 7900
+ 7321 7490
+ 7320 7902
= 7903 7344
= 7902 1
+ 7296 7300
+ 7297 7906
+ 7321 7325
+ 7322 7908
= 7909 7351
spec 7377 7300 7378
refl 7907
law 7912
subst 7910 7906 7828 7911 7913
+ 7321 7351
+ 7322 7375
= 7915 7916
+ 6480 8
+ 6480 1
+ 5 7919
= 7918 7920
all 7921
spec 34 7296 1412
spec 7922 7297 7923
spec 7917 7300 7924
subst 7905 7907 7829 7914 7925
refl 7901
law 7927
subst 7904 7900 7829 7926 7928
+ 7321 7344
+ 7320 7375
= 7930 7931
spec 7922 7295 7923
spec 7932 7488 7933
subst 7899 7901 7830 7929 7934
refl 7895
law 7936
subst 7898 7894 7830 7935 7937
+ 7321 7337
+ 7318 7375
= 7939 7940
spec 7922 64 7923
spec 7941 7821 7942
subst 7893 7895 7831 7938 7943
refl 7889
law 7945
subst 7892 7888 7831 7944 7946
+ 7745 1
+ 17 7375
= 7948 7949
spec 6558 7296 6559
spec 7950 7822 7951
subst 7827 7889 7832 7947 7952
subst 7827 7832 7743 7887 7953
* 51 7361
* 7813 7361
+ 7955 7956
* 51 7745
* 7817 7745
+ 7958 7959
= 7960 1
+ 7361 7956
+ 7745 7959
= 7963 7948
= 7959 1
+ 7295 7300
+ 7696 7966
+ 7320 7325
+ 7698 7968
= 7969 1
+ 7297 7966
+ 64 7971
+ 7322 7968
+ 7318 7973
= 7974 7337
+ 7322 7344
+ 7320 7351
= 7976 7977
+ 7418 1
+ 5 7979
= 7421 7980
all 7981
spec 34 7297 1412
spec 7982 7295 7983
spec 7978 7300 7984
refl 7972
law 7986
subst 7975 7971 7821 7985 7987
spec 7701 7966 7702
subst 7970 7972 7822 7988 7989
* 7812 7361
+ 7706 7991
* 5 7745
* 7816 7745
+ 7993 7994
= 7995 1
+ 7696 7991
+ 7698 7994
= 7998 7699
= 7994 1
* 7812 5
* 7812 7296
+ 8001 8002
* 7816 17
* 7816 7321
+ 8004 8005
= 8006 1
+ 7295 8002
+ 7320 8005
= 8009 7344
= 8005 1
* 112 7296
* 1 8012
* 127 7321
* 5 8014
= 8015 59
= 8014 1
* 348 112
* 7289 127
= 8019 7157
refl 8018
law 8021
subst 8020 348 7296 7717 8022
= 1 8019
* 7289 1
* 127 238
= 8025 8026
all 7179
spec 86 112 1412
spec 8028 17 8029
spec 8027 112 8030
subst 8024 8018 8012 8031 8022
subst 8017 8018 7544 8023 8032
subst 8017 7544 7299 7558 8033
refl 8013
law 8035
subst 8016 8012 7299 8034 8036
* 7816 1
* 5 7165
= 8038 8039
spec 85 112 7162
spec 8040 7296 8041
subst 8011 8013 7300 8037 8042
refl 8008
law 8044
subst 8010 8002 7300 8043 8045
+ 1 8005
= 8006 8047
= 8004 1
* 1 148
* 5 146
= 8051 59
spec 7715 5 7716
refl 8050
law 8054
subst 8052 148 7294 8053 8055
spec 8040 5 8041
subst 8049 8050 7295 8056 8057
refl 8003
law 8059
subst 8048 8001 7295 8058 8060
subst 8007 8008 7966 8046 8061
* 7816 25
+ 8004 8038
= 8063 8064
* 17 364
* 8066 8
* 8066 5
* 8066 1
+ 8068 8069
= 8067 8070
all 8071
spec 74 7812 1412
spec 8072 5 8073
spec 8065 7296 8074
subst 8000 8003 7966 8062 8075
refl 7997
law 8077
subst 7999 7991 7966 8076 8078
+ 1 7994
= 7995 8080
refl 7992
law 8082
subst 8081 7706 7696 7711 8083
subst 7996 7997 7967 8079 8084
* 7817 1
+ 59 8038
= 8086 8087
spec 79 7812 6732
spec 8088 7361 8089
subst 7965 7992 7967 8085 8090
subst 7965 7967 7822 7990 8091
refl 7962
law 8093
subst 7964 7956 7822 8092 8094
+ 1 7959
= 7960 8096
= 7958 1
* 51 7296
+ 7127 8099
* 51 7321
+ 6185 8101
= 8102 1
+ 5 8099
+ 17 8101
= 8105 25
spec 56 7296 1412
refl 8104
law 8108
subst 8106 8099 7296 8107 8109
+ 1 8101
= 8102 8111
spec 56 5 1412
refl 8100
law 8114
subst 8112 7127 5 8113 8115
subst 8103 8104 7361 8110 8116
* 51 25
+ 6185 55
= 8118 8119
* 51 8
+ 7127 55
= 8121 8122
all 8123
spec 74 51 1412
spec 8124 5 8125
spec 8120 7296 8126
subst 8098 8100 7361 8117 8127
refl 7957
law 8129
subst 8097 7955 7361 8128 8130
subst 7961 7962 7823 8095 8131
* 7818 1
+ 55 8086
= 8133 8134
spec 6823 7813 6824
spec 8135 7361 8136
subst 7820 7957 7823 8132 8137
subst 7820 7823 7743 7954 8138
* 7814 445
* 7818 7290
= 8141 8133
refl 8140
law 8143
subst 8142 445 7361 7721 8144
* 1 7290
= 7291 8146
= 666 1
+ 7813 51
+ 7817 51
= 8150 1
+ 51 7812
+ 1 8152
+ 5 216
+ 51 8
= 8154 8155
spec 34 1 1412
spec 33 51 8157
spec 8156 7812 8158
+ 7812 51
+ 1 8160
+ 7816 51
+ 5 8162
= 8163 8
+ 7816 1
+ 1 7816
= 8165 8166
spec 15 7812 1412
spec 8167 51 8168
refl 8161
law 8170
subst 8164 8160 8152 8169 8171
+ 7817 1
+ 5 8165
= 8173 8174
spec 22 7812 6601
spec 8175 51 8176
subst 8151 8161 8153 8172 8177
subst 8151 8153 7814 8159 8178
s 7813
= 1 8150
+ 7813 0
s 8182
+ 7817 0
s 8184
= 8185 193
add0 7813
law 8187
refl 8183
law 8189
subst 8186 8182 7813 8188 8190
addS 7813 0
law 8192
subst 8151 8183 8180 8191 8193
refl 8149
law 8195
subst 8181 8149 8180 8194 8196
= 666 193
= 568 1
* 7463 1
* 6801 5
= 8201 1
+ 55 238
+ 7127 7519
= 8204 1
+ 1 238
+ 5 7519
= 8207 8
spec 7715 1 7716
refl 8206
law 8210
subst 8208 238 7812 8209 8211
+ 1 7519
= 8204 8213
refl 8203
law 8215
subst 8214 55 1 7224 8216
subst 8205 8206 7813 8212 8217
* 6801 1
+ 55 7165
= 8219 8220
spec 6823 112 6824
spec 8221 1 8222
subst 8202 8203 7813 8218 8223
= 568 64
refl 288
law 8226
subst 8225 283 7463 7689 8227
subst 8199 8200 7813 8224 8228
refl 444
law 8230
subst 8198 288 7813 8229 8231
subst 8148 8180 8149 8197 8232
subst 8148 8149 7814 8179 8233
refl 446
law 8235
subst 8147 444 7814 8234 8236
subst 7811 8140 7815 8145 8237
subst 7811 7815 7743 8139 8238
refl 447
law 8240
subst 7810 446 7743 8239 8241
subst 7293 7744 7306 7809 8242
subst 7293 7306 451 7739 8243
gen 8244
gen 8245
gen 8246
gen 8247
mp 456 7288 8248
intro 8249
imp 423 6010
all 8251
imp 8252 89
all 8253
imp 8254 89
imp 204 8255
all 8256
spec 8256 1 1412
spec 92 1 1412
mp 92 8258 8259
intro 8260
imp 287 6010
all 8262
imp 8263 89
all 8264
imp 8265 89
imp 379 8266
imp 8256 8267
all 8268
= 7 0
imp 8270 89
all 8271
imp 8272 89
imp 8273 434
all 8274
imp 8275 89
all 8276
imp 8277 89
imp 97 8278
ind 8256
* 6 112
s 8281
* 8282 1
* 303 0
s 8284
= 8283 8285
imp 8286 89
all 8287
imp 8288 89
imp 8273 8289
all 8290
spec 8276 0 1412
spec 181 1 1412
imp 97 186
imp 4600 8294
= 665 17
imp 8296 89
all 8297
imp 8298 89
imp 108 4640
imp 8299 8300
all 8301
spec 125 193 1412
spec 8302 0 8303
spec 8295 1 8304
mp 8273 8305 1412
mp 97 8306 2415
mp 180 8293 8307
intro 8308
dne 8309
intro 8310
gen 8311
mp 8291 8292 8312
intro 8313
intro 8314
mp 8279 8280 8315
spec 5214 5 5215
mp 102 8317 5217
mp 379 8318 1412
mp 204 1412 8319
= 7 561
imp 8321 89
all 8322
imp 8323 89
* 2280 17
s 8325
= 6020 8326
imp 8327 89
all 8328
imp 8329 89
imp 8324 8330
all 8331
imp 8332 89
all 8333
imp 8334 89
* 384 5
= 8336 6228
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
= 113 112
imp 8343 89
all 8344
imp 8345 89
* 514 5
= 8347 6239
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 2525 8354
imp 6166 8355
imp 4720 8356
imp 1959 8357
imp 4270 4767
imp 229 8359
all 8360
* 685 5
s 6271
= 8362 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 379 8370
imp 4853 8371
imp 8361 8372
imp 4763 8373
all 8374
= 216 519
imp 8376 89
all 8377
imp 8378 89
= 59 690
imp 8380 89
all 8381
imp 8382 89
imp 363 8383
imp 229 8384
all 8385
* 1450 5
* 803 1
s 8388
= 8387 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 379 8396
imp 375 8397
imp 8386 8398
imp 8379 8399
all 8400
all 8401
spec 400 112 1412
spec 8402 17 8403
spec 8375 17 8404
spec 8358 5 8405
mp 359 8406 1412
mp 371 8407 1412
spec 92 17 1412
mp 8346 8408 8409
mp 2503 8410 1412
= 7 563
imp 8412 89
all 8413
imp 8414 89
* 1092 17
s 8416
= 6395 8417
imp 8418 89
all 8419
imp 8420 89
imp 8415 8421
all 8422
imp 8423 89
all 8424
imp 8425 89
= 7 1075
imp 8427 89
all 8428
imp 8429 89
* 4992 1
* 1929 17
s 8432
= 8431 8433
imp 8434 89
all 8435
imp 8436 89
imp 8430 8437
all 8438
imp 8439 89
all 8440
imp 8441 89
* 127 8417
+ 8443 17
* 1092 8444
s 8445
= 6395 8446
imp 8447 89
all 8448
imp 8449 89
imp 8415 8450
all 8451
* 17 6228
+ 8453 1
spec 8440 8454 1412
* 1450 1
= 8456 5
imp 8457 89
all 8458
imp 8459 89
s 6472
* 6069 8461
* 112 8461
+ 8463 5
* 2280 8464
s 8465
= 1 8446
* 1092 1
s 8468
* 127 8469
+ 8470 1
* 1092 8471
s 8472
* 6367 8469
= 8473 8474
* 1929 1
s 8476
* 5 8477
+ 8478 1
* 1929 8479
s 8480
* 1929 5
s 8482
* 8483 8477
= 8481 8484
all 8485
spec 411 2280 1412
spec 8486 112 8487
spec 8475 5 8488
refl 8466
law 8490
subst 8467 8466 8462 8489 8491
imp 2298 89
* 6367 8417
= 6395 8494
imp 8495 89
all 8496
imp 8497 89
* 1929 364
s 8499
= 8456 8500
imp 8501 89
all 8502
imp 8503 89
* 8500 5
= 8456 8505
imp 8506 89
all 8507
imp 8508 89
imp 8504 8509
= 6319 17
imp 8511 89
all 8512
imp 8513 89
= 6319 69
imp 8515 89
all 8516
imp 8517 89
imp 8514 8518
all 8519
* 193 512
s 8521
spec 249 8522 1412
spec 8520 6069 8523
spec 8510 8461 8524
= 8431 8500
imp 8526 89
all 8527
imp 8528 89
imp 6394 8529
spec 8530 1 1412
spec 209 127 1839
spec 252 1 1412
spec 251 127 8533
mp 8415 8534 1412
mp 1593 8532 8535
mp 8493 8536 1412
mp 1963 8531 8537
mp 6399 8525 8538
mp 8498 1412 8539
intro 8540
* 1929 112
s 8542
* 8500 8543
= 8431 8544
imp 8545 89
all 8546
imp 8547 89
subst 1837 1 127 1412 1873
* 1075 690
s 8550
* 8551 1
= 8552 5
imp 8553 89
all 8554
imp 8555 89
* 8461 6069
= 1 8494
* 6367 1
* 1 6367
= 8559 8560
spec 66 6069 1412
spec 8561 8461 8562
refl 8462
law 8564
subst 8558 8462 8557 8563 8565
* 563 519
s 8567
* 8568 1
= 8569 8417
imp 8570 89
all 8571
imp 8572 89
= 8552 8543
imp 8574 89
all 8575
imp 8576 89
* 8543 5
= 8552 8578
imp 8579 89
all 8580
imp 8581 89
imp 8577 8582
* 1912 757
s 8584
* 8585 1
= 8586 17
imp 8587 89
all 8588
imp 8589 89
= 8586 69
imp 8591 89
all 8592
imp 8593 89
imp 8590 8594
all 8595
* 561 512
s 8597
spec 249 8598 1412
spec 8596 8461 8599
spec 8583 6069 8600
* 8598 17
= 8602 8461
spec 8571 17 1412
mp 8603 8604 1412
intro 8605
mp 8573 8601 8606
subst 8556 8557 8462 8566 8607
subst 8548 127 1 8549 8608
mp 8498 1412 8609
intro 8610
mp 8493 8541 8611
intro 8612
dne 8613
subst 8460 8462 8466 8492 8614
intro 8615
gen 8616
mp 8452 8455 8617
intro 8618
mp 8442 1412 8619
intro 8620
gen 8621
mp 8339 1412 8622
intro 8623
dne 8624
mp 8426 1412 8625
intro 8626
gen 8627
mp 8342 8411 8628
intro 8629
dne 8630
mp 8335 1412 8631
intro 8632
gen 8633
mp 8254 8320 8634
intro 8635
dne 8636
intro 8637
intro 8638
gen 8639
mp 8269 8316 8640
mp 8257 8261 8641
intro 8642
intro 8643
gen 8644
gen 8645
mp 443 8250 8646
intro 8647
s 148
* 17 8649
+ 8650 5
* 112 8651
s 8652
= 8653 1
* 17 17
* 5 8655
* 1 8656
* 1 17
+ 8658 7318
+ 8657 8659
+ 51 8660
s 348
* 8662 8649
= 1 8663
= 8663 1
+ 51 7318
+ 51 8658
* 8666 8667
+ 51 7296
+ 51 7294
* 8669 8670
= 8671 1
+ 8657 7318
+ 8667 8673
* 5 7299
+ 8675 7296
+ 8670 8676
= 8677 1
+ 8658 8673
+ 51 8679
+ 7294 8676
+ 51 8681
= 8682 216
+ 8675 1
+ 7294 8684
+ 7294 1
+ 8675 8686
= 8685 8687
+ 7319 8
+ 7319 1
+ 5 8690
= 8689 8691
all 8692
spec 34 8658 1412
spec 8693 8657 8694
spec 8688 7318 8695
refl 8680
law 8697
subst 8683 8679 8660 8696 8698
+ 8670 1
+ 51 8686
= 8700 8701
+ 6819 1
= 8703 8155
all 8704
spec 23 51 1412
spec 8705 8658 8706
spec 8702 8673 8707
subst 8678 8680 8661 8699 8708
* 51 8667
* 7318 8667
+ 8710 8711
* 51 8670
* 7296 8670
+ 8713 8714
= 8715 1
+ 8667 8711
+ 8670 8714
= 8718 8700
= 8714 1
+ 7318 8657
+ 7296 1
+ 1 7296
= 8722 8723
spec 15 7318 1412
spec 8724 8657 8725
* 7318 8658
+ 7616 8727
* 7296 51
* 7296 7294
+ 8729 8730
= 8731 1
+ 7318 8727
+ 7296 8730
= 8734 8722
= 8730 1
* 1 8655
* 5 8737
* 5 7298
* 17 8739
= 8740 1
* 64 8655
spec 7625 8655 7626
* 59 8655
* 69 7298
* 1 7298
= 8745 8746
= 70 8658
spec 66 5 1412
spec 8748 1 8749
refl 8744
law 8751
subst 8747 59 64 8750 8752
= 1 8745
* 148 1
* 112 59
= 8755 8756
all 8757
spec 86 5 1412
spec 8758 1 8759
spec 84 8655 8760
subst 8754 8744 8738 8761 8752
subst 8741 8744 8742 8753 8762
subst 8741 8742 8657 8743 8763
* 17 8658
* 5 8765
* 112 7294
* 17 8767
= 8768 70
= 8767 1
* 8658 17
* 7294 1
* 5 238
= 8772 8773
spec 85 17 7162
spec 8774 17 8775
* 70 17
* 148 112
= 8778 7812
= 238 7812
spec 66 17 1412
spec 8780 1 8781
refl 8777
law 8783
subst 8779 70 8658 8782 8784
= 1 8778
spec 7555 1 7556
spec 8757 17 8787
subst 8786 8777 8765 8788 8784
subst 8770 8777 8771 8785 8789
subst 8770 8771 8737 8776 8790
refl 8766
law 8792
subst 8769 8765 8737 8791 8793
* 17 238
= 7643 8795
spec 8758 17 8759
spec 8796 8658 8797
subst 8736 8766 8738 8794 8798
subst 8736 8738 8657 8764 8799
refl 8733
law 8801
subst 8735 8727 8657 8800 8802
+ 1 8730
= 8731 8804
spec 53 7318 1412
refl 8728
law 8807
subst 8805 7616 7318 8806 8808
subst 8732 8733 8721 8803 8809
* 7296 216
+ 8729 7643
= 8811 8812
* 7321 8
* 7321 5
+ 8815 7549
= 8814 8816
all 8817
spec 74 7318 1412
spec 8818 51 8819
spec 8813 8658 8820
subst 8720 8728 8721 8810 8821
subst 8720 8721 8673 8726 8822
refl 8717
law 8824
subst 8719 8711 8673 8823 8825
+ 1 8714
= 8715 8827
= 8713 1
* 51 51
* 51 8658
+ 8830 8831
* 51 7294
+ 8830 8833
= 8834 1
+ 51 8831
+ 51 8833
= 8837 216
spec 56 8658 1412
refl 8836
law 8840
subst 8838 8831 8658 8839 8841
+ 1 8833
= 8834 8843
spec 56 51 1412
refl 8832
law 8846
subst 8844 8830 51 8845 8847
subst 8835 8836 8667 8842 8848
* 51 216
+ 8830 55
= 8850 8851
spec 8124 51 8125
spec 8852 8658 8853
subst 8829 8832 8667 8849 8854
refl 8712
law 8856
subst 8828 8710 8667 8855 8857
subst 8716 8717 8674 8826 8858
* 8669 1
+ 55 7643
= 8860 8861
spec 6823 7318 6824
spec 8862 8667 8863
subst 8672 8712 8674 8859 8864
subst 8672 8674 8661 8709 8865
* 8666 402
* 8669 8649
= 8868 8860
= 8649 1
+ 8658 51
+ 1 7294
= 8686 8872
spec 15 8658 1412
spec 8873 51 8874
s 8658
+ 7294 51
= 1 8877
= 8877 1
+ 8658 0
s 8880
+ 7294 0
s 8882
= 8883 193
add0 8658
law 8885
refl 8881
law 8887
subst 8884 8880 8658 8886 8888
addS 8658 0
law 8890
subst 8879 8881 8876 8889 8891
refl 8871
law 8893
subst 8878 8871 8876 8892 8894
= 8649 193
refl 402
law 8897
subst 8896 70 8658 8782 8898
subst 8870 8876 8871 8895 8899
subst 8870 8871 8667 8875 8900
refl 8867
law 8902
subst 8869 402 8667 8901 8903
* 1 8649
= 8663 8905
= 8662 1
+ 7318 51
spec 8724 51 8725
s 7318
+ 7296 51
= 1 8911
= 8911 1
+ 7318 0
s 8914
+ 7296 0
s 8916
= 8917 193
add0 7318
law 8919
refl 8915
law 8921
subst 8918 8914 7318 8920 8922
addS 7318 0
law 8924
subst 8913 8915 8910 8923 8925
refl 8908
law 8927
subst 8912 8908 8910 8926 8928
= 8662 193
spec 8780 5 8781
refl 407
law 8932
subst 8930 69 7318 8931 8933
subst 8907 8910 8908 8929 8934
subst 8907 8908 8666 8909 8935
refl 408
law 8937
subst 8906 407 8666 8936 8938
subst 8665 8867 8668 8904 8939
subst 8665 8668 8661 8866 8940
subst 8664 408 8661 8941 8938
+ 8660 51
+ 7294 7296
+ 8675 8944
+ 8945 51
= 8946 1
+ 51 8659
+ 8657 8948
+ 8675 216
+ 51 8684
= 8950 8951
* 17 7324
+ 8953 8
+ 8953 1
+ 5 8955
= 8954 8956
all 8957
spec 34 8657 1412
spec 8958 51 8959
spec 8952 8659 8960
+ 8659 51
+ 8657 8962
+ 8944 51
+ 8675 8964
= 8965 8684
= 8964 1
+ 8658 8666
+ 7294 216
= 8969 8701
spec 8693 51 8694
spec 8970 7318 8971
+ 8658 8908
+ 7294 8911
= 8974 8686
refl 8973
law 8976
subst 8975 8908 8666 8909 8977
+ 8944 1
+ 7294 8722
= 8979 8980
+ 7319 5
+ 8982 1
= 8983 8689
all 8984
spec 23 8658 1412
spec 8985 7318 8986
spec 8981 51 8987
subst 8967 8973 8968 8978 8988
subst 8967 8968 8948 8972 8989
refl 8963
law 8991
subst 8966 8962 8948 8990 8992
+ 8945 1
+ 8675 8979
= 8994 8995
+ 8953 5
+ 8997 1
= 8998 8954
all 8999
spec 23 8657 1412
spec 9000 8659 9001
spec 8996 51 9002
subst 8947 8963 8949 8993 9003
subst 8947 8949 8661 8961 9004
s 8660
= 1 8946
+ 8660 0
s 9008
+ 8945 0
s 9010
= 9011 193
add0 8660
law 9013
refl 9009
law 9015
subst 9012 9008 8660 9014 9016
addS 8660 0
law 9018
subst 8947 9009 9006 9017 9019
refl 8943
law 9021
subst 9007 8943 9006 9020 9022
= 8653 193
= 8652 1
* 1 7318
+ 9026 5
+ 1 9027
* 17 9028
* 5 7296
+ 9030 17
+ 5 9031
* 112 9032
= 9033 1
* 17 9027
+ 70 9035
* 112 9031
+ 148 9037
= 9038 1
+ 8658 9035
+ 7294 9037
= 9041 8686
= 9037 1
* 17 9026
+ 9044 69
* 112 9030
+ 9046 348
= 9047 1
+ 8657 69
+ 8675 348
= 9050 8684
refl 9049
law 9052
subst 9051 69 7318 8931 9053
+ 1 348
= 9047 9055
= 9046 1
* 17 7318
* 1 9058
* 5 8012
= 9060 59
= 8012 1
* 7318 17
spec 8796 17 8797
* 69 17
= 8018 7812
refl 9065
law 9067
subst 9066 69 7318 8931 9068
= 1 8018
* 348 1
* 112 70
= 9071 9072
spec 7555 5 7556
spec 9073 17 9074
subst 9070 9065 9058 9075 9068
subst 9062 9065 9063 9069 9076
subst 9062 9063 8656 9064 9077
refl 9059
law 9079
subst 9061 9058 8656 9078 9080
* 8658 7318
spec 8774 7318 8775
* 70 7318
* 148 7296
= 9085 7297
refl 9084
law 9087
subst 9086 70 8658 8782 9088
= 1 9085
spec 8757 7318 8787
subst 9090 9084 9044 9091 9088
subst 9057 9084 9082 9089 9092
subst 9057 9082 9059 9083 9093
subst 9057 9059 8657 9081 9094
refl 9045
law 9096
subst 9056 9044 8657 9095 9097
subst 9048 9049 8673 9054 9098
+ 9030 1
* 112 9100
+ 9046 238
= 9101 9102
spec 7522 9026 7523
spec 9103 5 9104
subst 9043 9045 8673 9099 9105
refl 9040
law 9107
subst 9042 9035 8673 9106 9108
+ 1 9037
= 9038 9110
refl 9036
law 9112
subst 9111 70 8658 8782 9113
subst 9039 9040 8679 9109 9114
spec 7522 1 7523
spec 6668 9027 9116
subst 9034 9036 8679 9115 9117
subst 9034 8679 8660 8696 9118
= 8652 238
= 8651 1
+ 9027 1
+ 9031 5
= 9123 1
+ 9026 13
+ 9030 8
+ 5 9100
= 9126 9127
* 17 7321
+ 9129 8
+ 9129 1
+ 5 9131
= 9130 9132
all 9133
spec 34 9026 1412
spec 9134 1 9135
spec 9128 5 9136
+ 9026 8
+ 9030 18
= 9139 9100
refl 9138
law 9141
subst 9140 8 13 6868 9142
+ 9031 1
+ 9030 25
= 9144 9145
+ 9129 5
+ 9147 1
= 9148 9130
all 9149
spec 23 9026 1412
spec 9150 5 9151
spec 9146 1 9152
subst 9124 9138 9125 9143 9153
subst 9124 9125 9028 9137 9154
= 8651 13
= 8650 1
* 5 8667
* 17 8670
= 9159 1
+ 5 9026
spec 5983 9026 5984
* 5 8658
+ 6652 9163
* 17 7294
+ 6655 9165
= 9166 1
+ 5 9163
+ 17 9165
= 9169 25
= 9165 1
* 64 17
spec 7625 17 7626
* 59 17
* 69 112
= 9175 7812
refl 9174
law 9177
subst 9176 59 64 8750 9178
= 1 9175
spec 84 17 8760
subst 9180 9174 9163 9181 9178
subst 9171 9174 9172 9179 9182
subst 9171 9172 9026 9173 9183
refl 9168
law 9185
subst 9170 9163 9026 9184 9186
+ 1 9165
= 9166 9188
refl 9164
law 9190
subst 9189 6652 5 6678 9191
subst 9167 9168 9161 9187 9192
spec 6685 8658 6686
subst 9160 9164 9161 9193 9194
subst 9160 9161 9027 9162 9195
= 8650 70
refl 403
law 9198
subst 9197 402 8667 8901 9199
subst 9157 9158 9027 9196 9200
refl 404
law 9202
subst 9156 403 9027 9201 9203
subst 9121 9122 9028 9155 9204
refl 405
law 9206
subst 9120 404 9028 9205 9207
subst 9025 9029 8660 9119 9208
refl 406
law 9210
subst 9024 405 8660 9209 9211
subst 8654 9006 8943 9023 9212
subst 8654 8943 8661 9005 9213
subst 8654 8661 408 8942 9214
gen 9215
gen 9216
gen 9217
mp 412 8648 9218
intro 9219
* 818 5
* 8598 1
s 9222
= 9221 9223
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
= 58 364
imp 9231 89
all 9232
spec 4719 193 1412
spec 220 1 1412
mp 220 9234 9235
imp 635 186
imp 756 9237
spec 8302 17 8303
spec 9238 112 9239
+ 193 5
= 9241 17
spec 421 5 1412
+ 6 17
= 9244 1
+ 51 13
+ 168 5
= 1 9247
= 9247 1
+ 51 17
+ 9250 5
= 9251 1
+ 51 18
= 9253 216
refl 8155
law 9255
subst 9254 8 13 6868 9256
+ 9250 1
+ 51 25
= 9258 9259
spec 8705 5 8706
spec 9260 1 9261
subst 9252 8155 9246 9257 9262
= 9247 13
= 168 1
+ 5 51
spec 5983 51 5984
+ 17 51
= 1 9268
= 9268 1
+ 5 0
s 9271
+ 17 0
s 9273
= 9274 193
add0 5
law 9276
refl 9272
law 9278
subst 9275 9271 5 9277 9279
addS 5 0
law 9281
subst 9270 9272 6 9280 9282
refl 9266
law 9284
subst 9269 9266 6 9283 9285
subst 9265 9266 6819 9267 9286
refl 7
law 9288
subst 9264 6 6819 9287 9289
subst 9249 8703 9246 9263 9290
subst 9248 7 9246 9291 9289
+ 216 5
spec 8705 1 8706
spec 8704 5 9294
= 9244 42
= 6 1
+ 1 51
spec 15 1 1412
spec 14 51 9299
= 1 9266
= 9266 1
+ 1 0
s 9303
= 9272 193
add0 1
law 9306
refl 9304
law 9308
subst 9305 9303 1 9307 9309
addS 1 0
law 9311
subst 9302 9304 193 9310 9312
refl 9298
law 9314
subst 9301 9298 193 9313 9315
subst 9297 9298 216 9300 9316
refl 9241
law 9318
subst 9296 193 216 9317 9319
subst 9245 9293 9246 9295 9320
subst 9245 9246 7 9292 9321
subst 9245 7 17 1412 9322
mp 9242 9243 9323
intro 9324
mp 423 9240 9325
mp 1113 9326 1412
mp 2525 9236 9327
* 1031 5
s 8569
= 9329 9330
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
* 818 1
* 817 817
* 817 9339
s 9340
= 9338 9341
imp 9342 89
all 9343
= 216 817
imp 9345 89
all 9346
imp 9347 89
spec 346 380 1412
= 216 568
imp 9350 89
all 9351
imp 9352 89
imp 229 9353
imp 6174 9354
spec 236 168 1412
spec 9355 364 9356
mp 6170 9357 6206
mp 4763 9358 1412
mp 9348 9349 9359
* 2345 5
s 8552
= 9361 9362
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
* 561 17
* 561 1030
* 9370 9371
+ 9372 5
* 1031 9373
= 9374 9330
imp 9375 89
all 9376
imp 9377 89
* 283 5
* 283 817
* 9379 9380
+ 9381 1
spec 9367 9382 1412
* 818 9382
* 8598 9381
s 9385
= 9384 9386
spec 9376 9381 1412
= 9374 1
* 818 9381
+ 9390 9338
* 1031 9372
+ 9392 9329
= 9393 1
+ 9390 9341
* 1030 1030
* 1030 9396
s 9397
+ 9392 9398
= 9399 1
* 513 9381
s 9401
+ 9390 9402
* 2791 9372
s 9404
+ 9392 9405
= 9406 1
+ 818 513
* 9408 9381
s 9409
+ 1031 2791
* 9411 9372
s 9412
* 1 9372
s 9414
= 9413 9415
= 1 8568
= 8568 1
+ 283 168
* 9419 512
s 9420
+ 561 283
* 9422 519
s 9423
= 9424 1
+ 817 513
s 9426
= 1 9411
+ 1031 1
+ 1030 1
s 9430
= 9429 9431
spec 11 817 1412
spec 9432 513 9433
refl 9408
law 9435
subst 9428 9408 9427 9434 9436
= 9424 193
* 9422 1
+ 571 288
= 9439 9440
+ 563 5
* 9442 1
+ 5426 59
= 9443 9444
all 9445
spec 80 283 1412
spec 9446 168 9447
spec 9441 512 9448
refl 9421
law 9450
subst 9438 9420 9426 9449 9451
subst 9425 9427 9408 9437 9452
* 1 519
s 9454
= 8568 9455
+ 283 17
s 9457
= 1 9422
addS 283 17
law 9460
refl 9419
law 9462
subst 9459 9419 9458 9461 9463
= 563 193
+ 561 112
= 1 9466
refl 9457
law 9468
subst 9467 9457 127 1412 9469
refl 561
law 9471
subst 9465 127 9457 9470 9472
subst 6831 9458 9419 9464 9473
refl 8598
law 9475
subst 9456 561 9419 9474 9476
subst 9418 9421 9408 9453 9477
subst 9417 8598 9408 9478 9476
refl 9410
law 9480
subst 9416 9408 8598 9479 9481
+ 9390 9401
s 9483
+ 9392 9404
s 9485
= 9486 193
= 1 9412
* 9411 1
* 1031 1
* 2791 1
+ 9490 9491
= 9489 9492
+ 2345 5
* 9494 1
* 2345 1
+ 9496 59
= 9495 9497
all 9498
spec 80 818 1412
spec 9499 513 9500
spec 9493 9381 9501
refl 9409
law 9503
subst 9488 9409 9483 9502 9504
refl 9484
law 9506
subst 9487 9483 9409 9505 9507
addS 9390 9401
law 9509
subst 9407 9484 9410 9508 9510
subst 9407 9410 9386 9482 9511
+ 9392 193
= 9399 9513
= 1 9404
= 9404 1
* 168 9379
* 512 9380
* 9517 9518
* 519 9371
* 1 9520
= 9521 9397
* 283 9370
= 1 9523
= 9523 1
* 168 5
* 283 9526
* 283 17
* 561 9528
= 9529 571
refl 9527
law 9531
subst 9530 9526 512 1412 9532
+ 9030 7294
+ 7318 9534
+ 5 9535
= 1 9529
= 9529 1
+ 5 7318
* 7463 9539
* 6801 7301
= 9541 1
+ 9539 9534
+ 7301 1
+ 17 8722
= 9544 9545
spec 6558 7318 6559
spec 9546 9534 9547
* 51 9539
* 112 9539
+ 9549 9550
* 51 7301
* 127 7301
+ 9552 9553
= 9554 1
+ 9539 9550
+ 7301 9553
= 9557 9544
= 9553 1
+ 7294 9030
+ 1 7319
= 8690 9561
spec 15 7294 1412
spec 9562 9030 9563
* 112 7318
+ 148 9565
* 127 7296
+ 146 9567
= 9568 1
+ 7294 9565
+ 7319 9567
= 9571 8690
= 9567 1
* 5 348
* 17 7289
= 9575 70
refl 9574
law 9577
subst 9576 348 7296 7717 9578
* 7294 17
* 7319 1
* 17 7165
= 9581 9582
spec 8758 112 8759
spec 9583 17 9584
* 148 17
* 146 112
= 9587 7812
refl 9586
law 9589
subst 9588 148 7294 8053 9590
= 1 9587
* 146 1
* 127 70
= 9593 9594
spec 8028 5 8029
spec 9595 17 9596
subst 9592 9586 9565 9597 9590
subst 9573 9586 9580 9591 9598
subst 9573 9580 9574 9585 9599
subst 9573 9574 9030 9579 9600
refl 9570
law 9602
subst 9572 9565 9030 9601 9603
+ 1 9567
= 9568 9605
refl 9566
law 9607
subst 9606 148 7294 8053 9608
subst 9569 9570 9560 9604 9609
* 127 25
+ 146 7165
= 9611 9612
* 364 8
+ 7167 6816
= 9614 9615
all 9616
spec 74 112 1412
spec 9617 5 9618
spec 9613 7318 9619
subst 9559 9566 9560 9610 9620
subst 9559 9560 9534 9564 9621
refl 9556
law 9623
subst 9558 9550 9534 9622 9624
+ 1 9553
= 9554 9626
= 9552 1
* 51 7318
+ 7127 9629
+ 6185 8099
= 9631 1
+ 5 9629
+ 17 8099
= 9634 25
spec 56 7318 1412
refl 9633
law 9637
subst 9635 9629 7318 9636 9638
+ 1 8099
= 9631 9640
refl 9630
law 9642
subst 9641 7127 5 8113 9643
subst 9632 9633 9539 9639 9644
spec 8120 7318 8126
subst 9628 9630 9539 9645 9646
refl 9551
law 9648
subst 9627 9549 9539 9647 9649
subst 9555 9556 9543 9625 9650
spec 8221 9539 8222
subst 9542 9551 9543 9651 9652
subst 9542 9543 9536 9548 9653
* 7463 9526
* 6801 9528
= 9656 8219
= 9528 1
* 9250 5
* 7463 17
= 9660 1
+ 7127 69
+ 6185 348
= 9663 1
+ 5 69
+ 17 348
= 9666 25
refl 9665
law 9668
subst 9667 69 7318 8931 9669
= 9663 9055
refl 9662
law 9672
subst 9671 7127 5 8113 9673
subst 9664 9665 9539 9670 9674
= 8200 8203
spec 6823 17 6824
spec 9676 5 9677
subst 9661 9662 9539 9675 9678
= 9528 8658
spec 4385 51 4386
= 1 7671
= 7671 1
= 7676 193
add0 17
law 9685
refl 9274
law 9687
subst 9684 9273 17 9686 9688
addS 17 0
law 9690
subst 9683 9274 168 9689 9691
refl 9268
law 9693
subst 9682 9268 168 9692 9694
subst 2297 9268 9250 9681 9695
refl 9526
law 9697
subst 9680 168 9250 9696 9698
subst 9658 9659 9539 9679 9699
refl 9655
law 9701
subst 9657 9526 9539 9700 9702
* 1 9528
= 9529 9704
subst 9705 283 7463 7689 9532
subst 9538 9655 9540 9703 9706
subst 9538 9540 9536 9654 9707
subst 9537 9527 9536 9708 9532
+ 5 7294
* 9250 9710
+ 17 7319
* 7463 9712
= 9713 1
+ 7318 9030
+ 9710 9715
+ 7296 9129
+ 9712 9717
= 9718 1
+ 7294 9715
+ 5 9720
+ 7319 9717
+ 17 9722
= 9723 25
= 9722 1
+ 7318 9560
+ 7319 9129
+ 7296 9727
= 9728 8722
refl 9726
law 9730
subst 9729 9560 9534 9564 9731
+ 7319 8722
+ 7296 8690
= 9733 9734
+ 7434 8
+ 7434 1
+ 5 9737
= 9736 9738
all 9739
spec 34 7294 1412
spec 9740 7318 9741
spec 9735 9030 9742
subst 9725 9726 9535 9732 9743
refl 9721
law 9745
subst 9724 9720 9535 9744 9746
+ 9712 1
+ 17 8690
= 9748 9749
spec 6558 7294 6559
spec 9750 9715 9751
subst 9719 9721 9536 9747 9752
* 51 9710
* 17 9710
+ 9754 9755
* 51 9712
* 112 9712
+ 9757 9758
= 9759 1
+ 9710 9755
+ 9712 9758
= 9762 9748
= 9758 1
+ 69 9165
* 112 7319
+ 348 9766
= 9767 1
+ 7318 9165
+ 7296 9766
= 9770 8722
= 9766 1
* 7318 112
spec 8796 112 8797
* 348 127
= 9775 7157
refl 9175
law 9777
subst 9776 69 7318 8931 9778
= 1 9775
spec 9073 112 9074
subst 9780 9175 9165 9781 9778
subst 9772 9175 9773 9779 9782
subst 9772 9773 9030 9774 9783
refl 9769
law 9785
subst 9771 9165 9030 9784 9786
+ 1 9766
= 9767 9788
refl 9765
law 9790
subst 9789 69 7318 8931 9791
subst 9768 9769 9715 9787 9792
* 112 25
+ 348 238
= 9794 9795
spec 7522 5 7523
spec 9796 7294 9797
subst 9764 9765 9715 9793 9798
refl 9761
law 9800
subst 9763 9755 9715 9799 9801
+ 1 9758
= 9759 9803
= 9757 1
+ 7127 8833
* 51 7319
+ 6185 9807
= 9808 1
+ 5 8833
+ 17 9807
= 9811 25
spec 56 7294 1412
refl 9810
law 9814
subst 9812 8833 7294 9813 9815
+ 1 9807
= 9808 9817
refl 9806
law 9819
subst 9818 7127 5 8113 9820
subst 9809 9810 9710 9816 9821
spec 8120 7294 8126
subst 9805 9806 9710 9822 9823
refl 9756
law 9825
subst 9804 9754 9710 9824 9826
subst 9760 9761 9716 9802 9827
spec 9676 9710 9677
subst 9714 9756 9716 9828 9829
subst 9714 9716 9536 9753 9830
* 9250 9379
* 7463 9370
= 9833 8200
= 9370 1
* 7463 5
* 6801 17
= 9837 1
+ 7127 148
+ 6185 146
= 9840 1
+ 5 148
+ 17 146
= 9843 25
refl 9842
law 9845
subst 9844 148 7294 8053 9846
+ 1 146
= 9840 9848
refl 9839
law 9850
subst 9849 7127 5 8113 9851
subst 9841 9842 9710 9847 9852
spec 8221 5 8222
subst 9838 9839 9710 9853 9854
= 9370 8658
refl 9379
law 9857
subst 9856 283 7463 7689 9858
subst 9835 9836 9710 9855 9859
refl 9832
law 9861
subst 9834 9379 9710 9860 9862
* 1 9370
= 9523 9864
refl 9517
law 9866
subst 9865 168 9250 9696 9867
subst 9525 9832 9711 9863 9868
subst 9525 9711 9536 9831 9869
subst 9525 9536 9527 9709 9870
subst 9525 9527 817 9533 9871
subst 9524 9517 817 9872 9867
* 1030 1
= 9874 9397
= 1 9520
= 9520 1
* 512 283
* 9878 817
* 519 561
* 9880 1030
* 1 1030
= 9881 9882
* 519 1
= 9884 9454
spec 66 512 1412
spec 9885 283 9886
refl 9879
law 9888
subst 9883 9878 817 9887 9889
= 1 9881
* 9880 1
* 519 571
= 9892 9893
* 690 5
* 9895 1
* 690 59
= 9896 9897
all 9898
spec 86 512 1412
spec 9899 283 9900
spec 9894 817 9901
subst 9891 9879 9518 9902 9889
subst 9877 9879 9339 9890 9903
refl 9518
law 9905
subst 9876 9518 9339 9904 9906
refl 9340
law 9908
subst 9875 9339 9518 9907 9909
subst 9522 817 9517 9873 9910
* 9370 1
* 2791 9912
* 9523 9884
= 9913 9914
* 6288 59
* 690 1
* 568 9917
= 9916 9918
all 9919
* 5422 59
* 4056 70
= 9921 9922
all 9923
all 9924
spec 354 168 1412
spec 9925 512 9926
spec 9920 9379 9927
spec 9915 9380 9928
subst 9516 9519 9340 9911 9929
refl 9401
law 9931
subst 9515 9401 9340 9930 9932
refl 9395
law 9934
subst 9514 9340 9401 9933 9935
subst 9400 9403 9386 9512 9936
+ 9392 1
= 9393 9938
refl 9391
law 9940
subst 9939 9338 9341 1412 9941
subst 9394 9395 9386 9937 9942
+ 9372 1
* 1031 9944
+ 9392 9490
= 9945 9946
* 2345 8
+ 9361 9496
= 9948 9949
all 9950
spec 74 818 1412
spec 9951 9381 9952
spec 9947 1 9953
subst 9389 9391 9386 9943 9954
mp 9387 9388 9955
intro 9956
mp 9378 9383 9957
intro 9958
mp 9369 1412 9959
intro 9960
gen 9961
mp 9344 9360 9962
intro 9963
dne 9964
mp 9337 1412 9965
intro 9966
gen 9967
mp 9233 9328 9968
intro 9969
dne 9970
mp 9230 1412 9971
intro 9972
gen 9973
mp 378 1412 9974
intro 9975
dne 9976
intro 9977
intro 9978
intro 9979
intro 9980
gen 9981
gen 9982
gen 9983
gen 9984
mp 401 9220 9985
intro 9986
* 7289 69
= 9988 1
* 112 83
* 112 69
* 127 9991
= 9992 1
* 112 7624
* 146 148
= 1 9995
spec 9595 70 9596
refl 350
law 9998
subst 9996 350 9994 9997 9999
= 9992 7165
= 9991 1
* 17 148
= 1 10003
= 10003 1
= 10003 70
refl 7624
law 10007
subst 10006 70 8658 8782 10008
subst 10005 9163 9026 9184 10009
subst 10004 7624 9026 10010 10008
* 17 64
= 9565 1
* 1 69
= 9574 59
refl 10014
law 10016
subst 10015 69 7318 8931 10017
* 8658 5
spec 8774 5 8775
* 70 5
= 9586 8658
refl 10021
law 10023
subst 10022 70 8658 8782 10024
= 1 9586
spec 8757 5 8787
subst 10026 10021 10012 10027 10024
subst 10013 10021 10019 10025 10028
subst 10013 10019 10014 10020 10029
subst 10013 10014 9026 10018 10030
= 9991 238
refl 83
law 10033
subst 10032 59 64 8750 10034
subst 10002 10012 9026 10031 10035
subst 10002 9026 7624 10011 10036
refl 9990
law 10038
subst 10001 83 7624 10037 10039
subst 9993 9994 350 10000 10040
spec 8027 59 8030
subst 9989 9990 350 10041 10042
gen 10043
gen 10044
gen 10045
gen 10046
mp 355 9987 10047
intro 10048
spec 337 1 1412
mp 229 10050 1412
* 168 1
* 17 8655
s 10053
= 10052 10054
imp 10055 89
all 10056
imp 10057 89
s 59
* 6 10059
= 10060 341
spec 10056 10059 1412
s 64
* 193 10063
* 1 1
* 1 10065
s 10066
= 10064 10067
subst 2257 5 193 1412 2259
* 6 5
s 10070
* 848 10071
= 10072 1
+ 10065 10066
+ 10065 10074
+ 10065 10075
+ 1 10076
+ 1 10077
+ 1 10078
+ 51 10079
+ 51 10080
* 193 193
* 193 10082
s 10083
* 6 6
* 6 10085
s 10086
= 1 10087
= 10087 1
+ 10080 51
+ 339 340
+ 339 10091
+ 339 10092
+ 5 10093
+ 5 10094
+ 5 10095
+ 51 10096
+ 10097 51
= 10098 1
+ 10079 51
+ 51 10100
+ 10096 51
+ 51 10102
= 10103 216
= 10102 1
+ 51 10078
+ 1 10106
spec 8156 10078 8158
+ 10078 51
+ 1 10109
+ 10095 51
+ 5 10111
= 10112 8
= 10111 1
+ 51 10077
+ 1 10115
spec 8156 10077 8158
+ 10077 51
+ 1 10118
+ 10094 51
+ 5 10120
= 10121 8
= 10120 1
+ 51 10076
+ 1 10124
spec 8156 10076 8158
+ 10076 51
+ 1 10127
+ 10093 51
+ 5 10129
= 10130 8
= 10129 1
+ 51 10075
+ 10065 10133
+ 339 216
+ 339 1
+ 51 10136
= 10135 10137
+ 8655 8
+ 8655 1
+ 5 10140
= 10139 10141
all 10142
spec 34 10065 1412
spec 10143 51 10144
spec 10138 10075 10145
+ 10075 51
+ 10065 10147
+ 10092 51
+ 339 10149
= 10150 10136
= 10149 1
+ 51 10074
+ 10065 10153
spec 10138 10074 10145
+ 10074 51
+ 10065 10156
+ 10091 51
+ 339 10158
= 10159 10136
= 10158 1
+ 51 10066
+ 10065 10162
spec 10138 10066 10145
+ 10066 51
+ 10065 10165
+ 340 51
+ 339 10167
= 10168 10136
+ 340 1
+ 1 340
= 10170 10171
spec 15 10066 1412
spec 10172 51 10173
refl 10166
law 10175
subst 10169 10165 10162 10174 10176
+ 10091 1
+ 339 10170
= 10178 10179
+ 8655 5
+ 10181 1
= 10182 10139
all 10183
spec 23 10065 1412
spec 10184 10066 10185
spec 10180 51 10186
subst 10161 10166 10163 10177 10187
subst 10161 10163 10153 10164 10188
refl 10157
law 10190
subst 10160 10156 10153 10189 10191
+ 10092 1
+ 339 10178
= 10193 10194
spec 10184 10074 10185
spec 10195 51 10196
subst 10152 10157 10154 10192 10197
subst 10152 10154 10133 10155 10198
refl 10148
law 10200
subst 10151 10147 10133 10199 10201
+ 10093 1
+ 339 10193
= 10203 10204
spec 10184 10075 10185
spec 10205 51 10206
subst 10132 10148 10134 10202 10207
subst 10132 10134 10124 10146 10208
refl 10128
law 10210
subst 10131 10127 10124 10209 10211
+ 10094 1
+ 5 10203
= 10213 10214
spec 22 10076 6601
spec 10215 51 10216
subst 10123 10128 10125 10212 10217
subst 10123 10125 10115 10126 10218
refl 10119
law 10220
subst 10122 10118 10115 10219 10221
+ 10095 1
+ 5 10213
= 10223 10224
spec 22 10077 6601
spec 10225 51 10226
subst 10114 10119 10116 10222 10227
subst 10114 10116 10106 10117 10228
refl 10110
law 10230
subst 10113 10109 10106 10229 10231
+ 10096 1
+ 5 10223
= 10233 10234
spec 22 10078 6601
spec 10235 51 10236
subst 10105 10110 10107 10232 10237
subst 10105 10107 10080 10108 10238
refl 10101
law 10240
subst 10104 10100 10080 10239 10241
+ 10097 1
+ 51 10233
= 10243 10244
spec 8705 10079 8706
spec 10245 51 10246
subst 10099 10101 10081 10242 10247
s 10080
= 1 10098
+ 10080 0
s 10251
+ 10097 0
s 10253
= 10254 193
add0 10080
law 10256
refl 10252
law 10258
subst 10255 10251 10080 10257 10259
addS 10080 0
law 10261
subst 10099 10252 10249 10260 10262
refl 10090
law 10264
subst 10250 10090 10249 10263 10265
= 10087 193
= 10086 1
+ 1 10065
+ 1 10269
+ 51 10270
* 216 10271
+ 5 339
+ 5 10273
+ 51 10274
* 6819 10275
= 10276 1
+ 1 10075
+ 10271 10278
+ 5 10092
+ 10275 10280
= 10281 1
+ 10270 10278
+ 51 10283
+ 10274 10280
+ 51 10285
= 10286 216
= 10285 1
+ 10269 10278
+ 1 10289
+ 10273 10280
+ 5 10291
= 10292 8
= 10291 1
+ 10065 10278
+ 1 10295
+ 339 10280
+ 5 10297
= 10298 8
+ 339 8
+ 5 10136
= 10300 10301
spec 10143 1 10144
spec 10302 10075 10303
refl 10296
law 10305
subst 10299 10295 10077 10304 10306
+ 10273 1
= 10308 10301
spec 22 10065 6601
spec 10309 10278 10310
subst 10294 10296 10078 10307 10311
refl 10290
law 10313
subst 10293 10289 10078 10312 10314
+ 10274 1
+ 5 10308
= 10316 10317
spec 22 10269 6601
spec 10318 10278 10319
subst 10288 10290 10079 10315 10320
refl 10284
law 10322
subst 10287 10283 10079 10321 10323
+ 10275 1
+ 51 10316
= 10325 10326
spec 8705 10270 8706
spec 10327 10278 10328
subst 10282 10284 10080 10324 10329
* 51 10271
* 1 10271
+ 10331 10332
* 51 10275
* 5 10275
+ 10334 10335
= 10336 1
+ 10271 10332
+ 10275 10335
= 10339 10325
= 10335 1
* 1 10270
+ 52 10342
* 5 10274
+ 6652 10344
= 10345 1
+ 1 10342
+ 5 10344
= 10348 8
= 10344 1
* 1 10269
+ 10065 10351
* 5 10273
+ 339 10353
= 10354 10136
* 5 8
+ 339 59
= 10356 10357
spec 73 1 6706
spec 10358 10065 10359
refl 10352
law 10361
subst 10355 10351 10074 10360 10362
spec 10358 10269 10359
subst 10350 10352 10075 10363 10364
refl 10347
law 10366
subst 10349 10342 10075 10365 10367
+ 1 10344
= 10345 10369
refl 10343
law 10371
subst 10370 52 1 6714 10372
subst 10346 10347 10278 10368 10373
spec 6721 10270 6722
subst 10341 10343 10278 10374 10375
refl 10338
law 10377
subst 10340 10332 10278 10376 10378
+ 1 10335
= 10336 10380
= 10334 1
* 51 10270
+ 8830 10383
* 51 10274
+ 8830 10385
= 10386 1
+ 51 10383
+ 51 10385
= 10389 216
= 10385 1
* 51 10269
+ 55 10392
* 51 10273
+ 7127 10394
= 10395 1
+ 1 10392
+ 5 10394
= 10398 8
= 10394 1
* 51 10065
+ 55 10401
* 51 339
+ 7127 10403
= 10404 1
+ 1 10401
+ 5 10403
= 10407 8
spec 56 10065 1412
refl 10406
law 10410
subst 10408 10401 10065 10409 10411
+ 1 10403
= 10404 10413
refl 10402
law 10415
subst 10414 55 1 7224 10416
subst 10405 10406 10269 10412 10417
spec 8124 1 8125
spec 8123 10065 10419
subst 10400 10402 10269 10418 10420
refl 10397
law 10422
subst 10399 10392 10269 10421 10423
+ 1 10394
= 10395 10425
refl 10393
law 10427
subst 10426 55 1 7224 10428
subst 10396 10397 10270 10424 10429
spec 8123 10269 10419
subst 10391 10393 10270 10430 10431
refl 10388
law 10433
subst 10390 10383 10270 10432 10434
+ 1 10385
= 10386 10436
refl 10384
law 10438
subst 10437 8830 51 8845 10439
subst 10387 10388 10271 10435 10440
spec 8852 10270 8853
subst 10382 10384 10271 10441 10442
refl 10333
law 10444
subst 10381 10331 10271 10443 10445
subst 10337 10338 10279 10379 10446
spec 6823 1 6824
spec 6822 10271 10448
subst 10277 10333 10279 10447 10449
subst 10277 10279 10080 10330 10450
* 216 10082
* 6819 10085
= 10453 6820
= 10085 1
* 216 216
* 6819 6819
= 10457 1
+ 216 10269
spec 8704 10269 9294
* 1 216
+ 8850 10461
* 51 6819
* 5 6819
+ 10463 10464
= 10465 1
+ 216 10461
+ 6819 10464
= 10468 8703
= 10464 1
+ 52 10065
+ 6652 339
+ 1 339
= 10472 10473
refl 10471
law 10475
subst 10474 52 1 6714 10476
spec 6721 1 6722
subst 10470 10471 10269 10477 10478
refl 10467
law 10480
subst 10469 10461 10269 10479 10481
+ 1 10464
= 10465 10483
= 10463 1
+ 8830 7127
= 10486 1
+ 51 55
+ 51 7127
= 10489 216
refl 10488
law 10491
subst 10490 55 1 7224 10492
+ 1 7127
= 10486 10494
refl 8851
law 10496
subst 10495 8830 51 8845 10497
subst 10487 10488 216 10493 10498
spec 8852 1 8853
subst 10485 8851 216 10499 10500
refl 10462
law 10502
subst 10484 8850 216 10501 10503
subst 10466 10467 10459 10482 10504
spec 6822 216 10448
subst 10458 10462 10459 10505 10506
subst 10458 10459 10271 10460 10507
* 216 193
* 6819 6
= 10510 6820
refl 10509
law 10512
subst 10511 193 216 9317 10513
* 1 6
= 10085 10515
refl 10082
law 10517
subst 10516 193 216 9317 10518
subst 10455 10509 10456 10514 10519
subst 10455 10456 10271 10508 10520
refl 10452
law 10522
subst 10454 10082 10271 10521 10523
* 1 10085
= 10086 10525
refl 10083
law 10527
subst 10526 193 216 9317 10528
subst 10268 10452 10272 10524 10529
subst 10268 10272 10080 10451 10530
refl 10084
law 10532
subst 10267 10083 10080 10531 10533
subst 10089 10249 10090 10266 10534
subst 10089 10090 10081 10248 10535
subst 10088 10084 10081 10536 10533
+ 51 216
+ 51 10269
* 10538 10539
+ 51 6819
+ 51 10273
* 10541 10542
= 10543 1
+ 1 10278
+ 51 10545
+ 10539 10546
+ 5 10280
+ 51 10548
+ 10542 10549
= 10550 1
+ 10269 10546
+ 51 10552
+ 10273 10549
+ 51 10554
= 10555 216
= 10554 1
+ 10065 10546
+ 1 10558
+ 339 10549
+ 5 10560
= 10561 8
= 10560 1
+ 10065 10545
+ 51 10564
+ 339 10548
+ 51 10566
= 10567 216
= 10566 1
spec 10302 10278 10303
subst 10569 10296 10078 10307 10570
refl 10565
law 10572
subst 10568 10564 10078 10571 10573
spec 10138 10545 10145
subst 10563 10565 10106 10574 10575
refl 10559
law 10577
subst 10562 10558 10106 10576 10578
spec 10309 10546 10310
subst 10557 10559 10107 10579 10580
subst 10557 10107 10080 10108 10581
refl 10553
law 10583
subst 10556 10552 10080 10582 10584
+ 10542 1
+ 51 10308
= 10586 10587
spec 8705 10269 8706
spec 10588 10546 10589
subst 10551 10553 10081 10585 10590
* 51 10539
* 216 10539
+ 10592 10593
* 51 10542
* 6819 10542
+ 10595 10596
= 10597 1
+ 10539 10593
+ 10542 10596
= 10600 10586
= 10596 1
+ 1 10074
+ 10539 10603
+ 5 10091
+ 10542 10605
= 10606 1
+ 10269 10603
+ 51 10608
+ 10273 10605
+ 51 10610
= 10611 216
= 10610 1
+ 10065 10603
+ 1 10614
+ 339 10605
+ 5 10616
= 10617 8
spec 10302 10074 10303
refl 10615
law 10620
subst 10618 10614 10278 10619 10621
spec 10309 10603 10310
subst 10613 10615 10545 10622 10623
refl 10609
law 10625
subst 10612 10608 10545 10624 10626
spec 10588 10603 10589
subst 10607 10609 10546 10627 10628
* 1 10539
+ 10592 10630
* 5 10542
+ 10595 10632
= 10633 1
+ 10539 10630
+ 10542 10632
= 10636 10586
= 10632 1
+ 52 10351
+ 6652 10353
= 10640 1
+ 1 10351
+ 5 10353
= 10643 8
refl 10642
law 10645
subst 10644 10351 10074 10360 10646
+ 1 10353
= 10640 10648
refl 10639
law 10650
subst 10649 52 1 6714 10651
subst 10641 10642 10603 10647 10652
spec 6721 10269 6722
subst 10638 10639 10603 10653 10654
refl 10635
law 10656
subst 10637 10630 10603 10655 10657
+ 1 10632
= 10633 10659
= 10595 1
+ 8830 10392
+ 8830 10394
= 10663 1
+ 51 10392
+ 51 10394
= 10666 216
refl 10665
law 10668
subst 10667 10392 10269 10421 10669
= 10663 10425
refl 10662
law 10672
subst 10671 8830 51 8845 10673
subst 10664 10665 10539 10670 10674
spec 8852 10269 8853
subst 10661 10662 10539 10675 10676
refl 10631
law 10678
subst 10660 10592 10539 10677 10679
subst 10634 10635 10604 10658 10680
spec 6822 10539 10448
subst 10602 10631 10604 10681 10682
subst 10602 10604 10546 10629 10683
refl 10599
law 10685
subst 10601 10593 10546 10684 10686
+ 1 10596
= 10597 10688
refl 10594
law 10690
subst 10689 10592 10539 10677 10691
subst 10598 10599 10547 10687 10692
* 10541 1
+ 55 6820
= 10694 10695
spec 6823 216 6824
spec 10696 10539 10697
subst 10544 10594 10547 10693 10698
subst 10544 10547 10081 10591 10699
* 193 1
s 10701
* 10538 10702
* 10541 10071
= 10704 10694
= 10071 1
+ 10269 51
+ 10273 51
= 10708 1
+ 51 10065
+ 1 10710
spec 8156 10065 8158
+ 10065 51
+ 1 10713
+ 339 51
+ 5 10715
= 10716 8
= 10136 10473
spec 15 10065 1412
spec 10718 51 10719
refl 10714
law 10721
subst 10717 10713 10710 10720 10722
spec 10309 51 10310
subst 10709 10714 10711 10723 10724
subst 10709 10711 10539 10712 10725
s 10269
= 1 10708
+ 10269 0
s 10729
+ 10273 0
s 10731
= 10732 193
add0 10269
law 10734
refl 10730
law 10736
subst 10733 10729 10269 10735 10737
addS 10269 0
law 10739
subst 10709 10730 10727 10738 10740
refl 10707
law 10742
subst 10728 10707 10727 10741 10743
= 10071 193
= 10070 1
* 216 1
* 6819 5
= 10748 1
+ 55 10065
+ 7127 339
= 10751 10473
refl 10750
law 10753
subst 10752 55 1 7224 10754
spec 6822 1 10448
subst 10749 10750 10269 10755 10756
= 10070 64
refl 10701
law 10759
subst 10758 193 216 9317 10760
subst 10746 10747 10269 10757 10761
refl 10702
law 10763
subst 10745 10701 10269 10762 10764
subst 10706 10727 10707 10744 10765
subst 10706 10707 10539 10726 10766
refl 10703
law 10768
subst 10705 10702 10539 10767 10769
* 1 10071
= 10072 10771
s 193
= 848 1
+ 216 51
+ 6819 51
= 10776 1
+ 51 9298
+ 51 9266
= 10779 216
refl 10778
law 10781
subst 10780 9298 216 9300 10782
spec 8704 51 9294
subst 10777 10778 10538 10783 10784
s 216
= 1 10776
+ 216 0
s 10788
+ 6819 0
s 10790
= 10791 193
add0 216
law 10793
refl 10789
law 10795
subst 10792 10788 216 10794 10796
addS 216 0
law 10798
subst 10777 10789 10786 10797 10799
refl 10775
law 10801
subst 10787 10775 10786 10800 10802
= 848 193
refl 10773
law 10805
subst 10804 193 216 9317 10806
subst 10774 10786 10775 10803 10807
subst 10774 10775 10538 10785 10808
* 10773 10702
refl 10810
law 10811
subst 10772 10773 10538 10809 10812
subst 10073 10703 10540 10770 10813
subst 10073 10540 10081 10700 10814
subst 10073 10081 10084 10537 10815
subst 10068 193 5 10069 10816
mp 10061 10062 10817
intro 10818
mp 10058 1412 10819
intro 10820
gen 10821
mp 196 10051 10822
intro 10823
dne 10824
intro 10825
gen 10826
mp 347 10049 10827
intro 10828
spec 198 1 1412
spec 2253 1 2254
mp 229 10831 1412
subst 1837 1 0 1412 1873
mp 2251 10832 10833
intro 10834
mp 192 10830 10835
intro 10836
gen 10837
mp 338 10829 10838
intro 10839
imp 316 89
all 10841
= 5235 17
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 616 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
* 193 5
spec 300 10853 1412
spec 10852 17 10854
imp 624 89
all 10856
imp 10857 89
spec 10856 1 1412
imp 5242 624
* 381 1
+ 10861 5
= 10862 512
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 4238 10867
imp 10868 89
imp 10869 4615
all 10870
= 309 519
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 307 10876
imp 10877 89
= 519 318
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 307 10883
imp 10884 89
imp 10878 10885
all 10886
all 10887
spec 329 112 1412
spec 10888 17 10889
spec 10871 5 10890
spec 10860 1 10891
mp 316 10892 1412
mp 325 10859 10893
intro 10894
mp 10858 1412 10895
intro 10896
gen 10897
mp 10842 10855 10898
intro 10899
dne 10900
gen 10901
gen 10902
gen 10903
mp 336 10840 10904
intro 10905
mp 315 1412 5365
intro 10907
dne 10908
mp 307 1412 10909
mp 313 1412 1412
intro 10911
intro 10912
mp 315 1412 10913
intro 10914
dne 10915
spec 464 1 1412
= 364 1
= 1 5378
subst 10919 309 127 1412 5386
subst 10918 309 318 5387 10920
mp 319 10917 10921
intro 10922
mp 466 1412 10923
intro 10924
gen 10925
mp 312 10916 10926
intro 10927
dne 10928
mp 322 10910 10929
intro 10930
intro 10931
gen 10932
gen 10933
gen 10934
gen 10935
mp 330 10906 10936
intro 10937
= 289 168
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
imp 287 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 299 10948
all 10949
= 7 168
imp 10951 89
all 10952
imp 10953 89
+ 10052 5
= 10955 0
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10954 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
ind 299
+ 58 0
= 10967 0
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
imp 220 10972
imp 10973 89
spec 10963 0 1412
mp 220 1412 9235
* 193 0
+ 10977 0
= 10978 0
spec 10969 0 1412
* 6 0
+ 10981 0
= 10982 1
mul0 193
law 10984
add0 10977
law 10986
subst 10983 10977 0 10985 10987
mp 10979 10980 10988
intro 10989
mp 10971 10976 10990
intro 10991
mp 10974 10975 10992
intro 10993
mp 10965 10966 10994
+ 571 5
= 10996 283
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 8324 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
mp 293 1412 1412
intro 11007
intro 11008
mp 295 1412 11009
intro 11010
dne 11011
+ 5426 5
= 11013 561
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 8415 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
= 6 283
imp 11024 89
= 890 561
imp 11026 89
all 11027
imp 11028 89
+ 571 168
= 11030 283
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
imp 11029 11035
imp 11036 89
spec 11021 6 1412
imp 9265 89
+ 832 1
= 11040 5
imp 11041 89
all 11042
imp 11043 89
imp 11039 11044
imp 4640 11045
spec 210 6 1412
spec 11046 283 11047
mp 4583 11048 1412
mp 11025 11049 1412
mp 11029 1412 11050
+ 288 6
= 11052 168
spec 11032 1 1412
+ 568 168
= 11055 1
s 289
s 5408
= 11058 193
refl 11057
law 11060
subst 11059 289 17 1412 11061
addS 288 5
law 11063
subst 11056 11057 168 11062 11064
mp 11053 11054 11065
intro 11066
mp 11034 11051 11067
intro 11068
mp 11037 11038 11069
intro 11070
mp 11023 1412 11071
intro 11072
+ 571 0
= 11074 283
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
imp 6174 11079
imp 11080 89
spec 11021 0 1412
spec 220 112 1412
mp 6174 1412 11083
* 283 193
+ 11085 0
= 11086 168
spec 11076 193 1412
+ 5854 0
= 11089 1
+ 288 283
= 5698 1
+ 64 1
+ 64 168
= 11093 11094
= 1 561
= 1 168
refl 6
law 11098
subst 11097 6 283 1412 11099
refl 283
law 11101
subst 11096 283 6 11100 11102
+ 58 6
refl 11104
law 11105
subst 11095 6 283 11103 11106
subst 11092 11052 168 11065 11107
mulS 283 1
law 11109
add0 11085
law 11111
subst 11090 11085 11091 11110 11112
subst 11090 11091 168 11108 11113
mp 11087 11088 11114
intro 11115
mp 11078 11084 11116
intro 11117
mp 11081 11082 11118
intro 11119
mp 11023 1412 11120
intro 11121
mp 11025 11073 11122
intro 11123
dne 11124
mp 11023 1412 11125
intro 11126
gen 11127
mp 292 11012 11128
intro 11129
dne 11130
intro 11131
mp 295 1412 5587
intro 11133
dne 11134
mp 287 11132 11135
mp 11006 1412 11136
intro 11137
gen 11138
mp 298 1412 11139
intro 11140
dne 11141
intro 11142
gen 11143
mp 10950 10995 11144
gen 11145
mp 301 10938 11146
intro 11147
= 8 283
imp 11149 89
all 11150
imp 11151 89
imp 11152 268
imp 229 11153
all 11154
imp 11155 272
imp 11156 89
imp 11157 89
imp 229 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 280 11163
all 11164
imp 720 268
imp 229 11166
all 11167
imp 11168 200
imp 11169 89
imp 11170 89
imp 229 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
ind 280
= 59 168
imp 11178 89
all 11179
imp 11180 89
imp 720 11181
imp 229 11182
all 11183
imp 102 89
imp 11184 11185
imp 11186 89
imp 11187 89
imp 220 11188
imp 11189 89
spec 11174 193 1412
spec 2464 1 2465
spec 2463 0 11192
mp 229 11193 1412
mp 720 11194 1412
mp 2454 2455 11195
intro 11196
dne 11197
intro 11198
intro 11199
gen 11200
mp 11184 1412 11201
mp 102 11202 5217
intro 11203
mp 11187 10976 11204
intro 11205
mp 11190 11191 11206
intro 11207
mp 11176 11177 11208
= 8 561
imp 11210 89
all 11211
imp 11212 89
imp 11213 268
imp 229 11214
all 11215
imp 635 89
imp 11216 11217
imp 11218 89
imp 11219 89
imp 229 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
* 5 168
= 216 11226
imp 11227 89
all 11228
imp 11229 89
* 17 283
= 59 11231
imp 11232 89
all 11233
imp 11234 89
imp 11152 11235
imp 229 11236
all 11237
= 113 11226
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 11238 11243
imp 11244 89
imp 11245 89
imp 11230 11246
imp 11247 89
spec 11223 10515 1412
= 216 168
imp 11250 89
all 11251
imp 11252 89
spec 236 1 1412
spec 235 6 11254
mp 229 11255 1412
spec 220 5 1412
mp 11253 11256 11257
mp 11230 1412 11258
imp 11097 89
= 70 112
imp 11261 89
all 11262
imp 11263 89
= 70 148
imp 11265 89
all 11266
imp 11267 89
imp 11264 11268
spec 249 1 1412
spec 248 5 11270
spec 11269 168 11271
imp 363 416
imp 229 11273
spec 11274 1 1412
mp 229 11275 1412
spec 251 17 8533
spec 209 168 1839
mp 11152 11278 1412
mp 11260 11279 1412
mp 287 11277 11280
mp 264 11276 11281
mp 268 11272 11282
mp 11235 1412 11283
intro 11284
= 64 11226
spec 11233 5 1412
= 8658 11231
subst 1837 1 168 1412 1873
* 1 283
= 288 11290
spec 66 168 1412
spec 11291 5 11292
subst 11288 168 1 11289 11293
mp 11286 11287 11294
intro 11295
mp 11235 1412 11296
intro 11297
mp 11260 11285 11298
intro 11299
dne 11300
intro 11301
intro 11302
gen 11303
mp 11238 1412 11304
= 8 11226
imp 11306 89
all 11307
imp 11308 89
spec 1784 1 1785
spec 6116 10515 11310
mp 121 11311 1412
spec 259 1 1412
spec 258 6 11313
mp 11253 11314 11257
mp 11309 11312 11315
mp 11242 11305 11316
intro 11317
mp 11245 11259 11318
intro 11319
mp 11248 11249 11320
intro 11321
intro 11322
mp 121 1412 1412
intro 11324
intro 11325
mp 273 1412 11326
intro 11327
dne 11328
mp 121 11323 11329
intro 11330
mp 271 1412 1412
intro 11332
intro 11333
mp 273 1412 11334
intro 11335
dne 11336
mp 271 11331 11337
intro 11338
mp 274 1412 1412
intro 11340
intro 11341
mp 276 1412 11342
intro 11343
dne 11344
mp 274 11339 11345
intro 11346
mp 276 1412 4544
intro 11348
dne 11349
mp 229 11347 11350
intro 11351
mp 277 11352 1412
mp 11225 1412 11353
intro 11354
gen 11355
mp 279 1412 11356
intro 11357
dne 11358
intro 11359
gen 11360
mp 11165 11209 11361
gen 11362
mp 282 11148 11363
intro 11364
+ 6655 1
= 11366 69
imp 11367 89
all 11368
imp 11369 89
= 25 6655
imp 11371 89
all 11372
imp 11373 89
= 113 7508
imp 11375 89
all 11376
imp 11377 89
+ 7508 1
= 11379 5
imp 11380 89
all 11381
imp 11382 89
imp 11383 121
imp 11378 11384
spec 6117 6652 6118
spec 11385 59 11386
= 5 6652
spec 5965 6652 5966
= 1 6655
refl 6652
law 11391
subst 11390 6652 5 6678 11392
mp 11388 11389 11393
mp 11374 11387 11394
= 11379 148
imp 11396 89
all 11397
imp 11398 89
imp 229 11399
imp 8346 11400
= 147 7519
imp 11402 89
all 11403
imp 11404 89
imp 108 11405
imp 6166 11406
all 11407
= 1584 112
imp 11409 89
all 11410
imp 11411 89
* 364 17
+ 11413 1
= 11414 148
imp 11415 89
all 11416
imp 11417 89
imp 108 11418
imp 11412 11419
all 11420
all 11421
spec 157 5 1412
spec 11422 5 11423
spec 11408 51 11424
spec 11401 1 11425
mp 4575 11426 4577
mp 229 11427 1412
mp 11370 11395 11428
intro 11429
gen 11430
gen 11431
mp 260 11365 11432
intro 11433
+ 9268 1
= 11435 9266
imp 11436 89
all 11437
imp 11438 89
= 7386 18
imp 11440 89
all 11441
imp 11442 89
imp 11443 6114
all 11444
spec 166 5 1412
spec 11445 1 11446
spec 164 51 11447
= 169 9266
imp 11449 89
all 11450
imp 11451 89
= 11435 168
imp 11453 89
all 11454
imp 11455 89
+ 7671 1
= 11457 283
imp 11458 89
all 11459
imp 11460 89
= 11457 5
imp 11462 89
all 11463
imp 11464 89
imp 4640 11465
imp 11461 11466
+ 6832 1
= 11468 17
imp 11469 89
all 11470
imp 11471 89
= 11468 5
imp 11473 89
all 11474
imp 11475 89
imp 108 11476
imp 11472 11477
all 11478
spec 125 9266 1412
spec 11479 6 11480
spec 11467 9298 11481
= 9266 6
imp 9270 11465
spec 110 9266 1412
spec 11484 6 11485
subst 11097 6 6819 9287 11099
subst 9270 6819 6 11487 9267
mp 11483 11486 11488
mp 11456 11482 11489
= 7 9266
imp 11491 89
all 11492
imp 11493 89
= 665 168
imp 11495 89
all 11496
imp 11497 89
imp 186 4640
imp 11498 11499
spec 4649 193 4650
spec 11500 9298 11501
mp 173 11502 1412
= 193 9298
imp 9297 186
spec 110 193 1412
spec 11505 9298 11506
subst 9301 9298 216 9300 9315
subst 9297 216 9298 11508 9317
mp 11504 11507 11509
mp 11494 11503 11510
mp 11452 11490 11511
mp 11439 11448 11512
intro 11513
gen 11514
gen 11515
mp 253 11434 11516
intro 11517
= 7165 348
imp 11519 89
all 11520
imp 11521 89
* 112 64
= 11523 69
spec 11520 64 1412
* 127 7318
= 11526 1
* 238 5
* 7519 17
= 11529 8658
refl 11528
law 11531
subst 11530 238 17 1412 11532
= 1 11529
spec 8028 1 8029
spec 7554 5 11535
subst 11534 11528 11523 11536 11532
subst 11527 11528 69 11533 11537
mp 11524 11525 11538
intro 11539
mp 11522 1412 11540
intro 11541
gen 11542
mp 241 1412 11543
intro 11544
dne 11545
intro 11546
gen 11547
gen 11548
gen 11549
mp 250 11518 11550
intro 11551
+ 8830 1
= 11553 69
imp 11554 89
all 11555
imp 11556 89
= 216 8830
imp 11558 89
all 11559
imp 11560 89
= 11553 5
imp 11562 89
all 11563
imp 11564 89
imp 11565 229
imp 11561 11566
spec 2464 8830 2465
spec 11567 59 11568
= 51 8830
imp 2516 229
spec 110 51 1412
spec 11571 8830 11572
= 1 8830
refl 8830
law 11575
subst 11574 8830 51 8845 11576
mp 11570 11573 11577
mp 11561 11569 11578
= 11553 148
imp 11580 89
all 11581
imp 11582 89
imp 229 11583
imp 493 11584
= 6186 7519
imp 11586 89
all 11587
imp 11588 89
imp 108 11589
imp 359 11590
all 11591
spec 6201 5 6202
spec 11592 51 11593
spec 11585 1 11594
mp 225 11595 1412
mp 229 11596 1412
mp 11557 11579 11597
intro 11598
intro 11599
gen 11600
gen 11601
mp 237 11552 11602
intro 11603
imp 97 220
spec 175 0 1412
spec 11605 1 11606
mp 97 11607 2415
gen 11608
mp 221 11604 11609
intro 11610
spec 4649 1 4650
spec 8301 5 11612
spec 4975 1 4976
mp 108 11614 1412
mp 187 11615 1412
mp 186 11613 11616
mp 204 11617 1412
mp 4631 4632 11618
intro 11619
dne 11620
intro 11621
intro 11622
gen 11623
gen 11624
mp 215 11611 11625
intro 11626
mp 192 10830 1412
spec 1654 1 1412
+ 561 5
= 11630 1
= 1 133
refl 135
law 11633
subst 11632 135 17 1412 11634
subst 1600 17 135 11635 1602
= 11630 128
+ 51 4384
+ 112 193
+ 127 6
= 1 11640
= 11640 1
+ 112 216
+ 127 6819
= 11644 1
+ 51 113
+ 51 4175
= 11647 216
spec 7057 1 7058
refl 11646
law 11650
subst 11648 113 4384 11649 11651
+ 127 216
+ 51 128
= 11653 11654
spec 7069 51 7070
spec 11655 1 11656
subst 11645 11646 11638 11652 11657
= 11640 128
refl 11639
law 11660
subst 11659 193 216 9317 11661
subst 11642 11643 11638 11658 11662
subst 11641 11639 11638 11663 11661
+ 7463 1
+ 6801 5
= 11666 1
+ 6801 1
= 11668 11654
spec 8705 112 8706
spec 11669 1 11670
subst 11667 11646 11638 11652 11671
= 11630 13
refl 665
law 11674
subst 11673 283 7463 7689 11675
subst 11631 11665 11638 11672 11676
subst 11631 11638 11639 11664 11677
subst 11637 193 5 10069 11678
subst 11631 135 17 11636 11679
mp 8296 11629 11680
intro 11681
mp 1656 1412 11682
intro 11683
gen 11684
mp 196 11628 11685
intro 11686
dne 11687
mp 8299 1412 11688
intro 11689
= 112 113
= 1 7675
refl 9273
law 11693
subst 11692 9273 17 9686 11694
subst 11691 0 1 10833 11695
subst 1573 25 5 1412 11696
mp 37 1412 11697
intro 11698
dne 11699
mp 8299 1412 11700
intro 11701
mp 192 11690 11702
intro 11703
dne 11704
mp 8299 1412 11705
intro 11706
gen 11707
mp 107 1412 11708
intro 11709
dne 11710
intro 11711
intro 11712
gen 11713
gen 11714
mp 211 11627 11715
intro 11716
imp 186 89
= 8 168
imp 11719 89
all 11720
imp 11721 89
imp 11718 11722
all 11723
imp 206 11724
all 11725
imp 97 89
imp 11727 720
all 11728
ind 206
mp 97 1412 2415
intro 11731
dne 11732
intro 11733
gen 11734
mp 11729 11730 11735
= 25 283
imp 11737 89
all 11738
imp 11739 89
spec 175 1 1412
spec 174 17 11741
imp 11217 363
spec 11743 1 1412
= 562 6
imp 11745 89
all 11746
imp 11747 89
imp 635 11748
spec 175 17 1412
spec 11749 1 11750
mp 121 11751 1412
subst 1578 193 5 10069 11752
mp 8299 1412 11753
intro 11754
mp 272 11744 11755
mp 264 11742 11756
subst 11213 193 5 10069 11757
mp 11740 1412 11758
intro 11759
gen 11760
mp 196 11628 11761
intro 11762
dne 11763
mp 11722 1412 11764
intro 11765
spec 97 6 1412
subst 11152 0 1 10833 11767
mp 11722 1412 11768
intro 11769
mp 192 11766 11770
intro 11771
dne 11772
intro 11773
gen 11774
intro 11775
gen 11776
mp 11726 11736 11777
mp 207 11717 11778
intro 11779
= 193 0
imp 11781 89
= 6 193
imp 11783 89
all 11784
imp 11785 89
imp 11782 11786
imp 198 11787
all 11788
= 0 0
imp 11790 89
= 0 193
imp 11792 89
all 11793
imp 11794 89
imp 11791 11795
ind 198
mp 11790 1412 3787
intro 11798
dne 11799
intro 11800
mp 11796 11797 11801
= 193 193
spec 11784 1 1412
refl 193
law 11805
mp 11803 11804 11806
intro 11807
intro 11808
intro 11809
gen 11810
mp 11789 11802 11811
mp 199 11780 11812
intro 11813
mp 186 11613 1412
spec 110 1 1412
spec 109 5 11816
subst 2257 5 1 1412 2259
mp 1837 11817 11818
mp 204 11815 11819
mp 4631 4632 11820
intro 11821
intro 11822
gen 11823
gen 11824
mp 190 11814 11825
intro 11826
nz 1
law 11828
+ 5 193
= 11830 9271
+ 1 6
= 11832 9303
= 6 0
imp 11833 11834
+ 1 168
= 11836 13
= 168 5
imp 11837 11838
all 11839
spec 46 193 1412
spec 11840 0 11841
spec 11835 5 11842
+ 17 6
= 11844 1
= 1 9273
refl 9271
law 11847
subst 11846 9271 5 9277 11848
subst 9249 5 9271 11849 1412
+ 17 6819
= 11851 1
+ 17 216
= 11853 9259
spec 6910 51 6911
spec 11854 1 11855
subst 11852 8155 9246 9257 11856
= 11844 25
refl 11830
law 11859
subst 11858 193 216 9317 11860
subst 11845 8154 9246 11857 11861
subst 11845 9246 7 9292 11862
subst 11845 7 9271 11850 11863
mp 11831 11843 11864
mp 11781 11829 11865
mp 89 1412 11866
intro 11867
gen 11868
mp 179 1412 11869
intro 11870
dne 11871
intro 11872
gen 11873
mp 182 11827 11874
intro 11875
spec 11496 1 1412
+ 283 5
= 11878 193
= 1 135
refl 25
law 11881
subst 11880 25 5 1412 11882
subst 2257 5 25 11883 2259
= 11878 1
+ 51 42
s 25
s 135
= 1 11888
= 11888 1
+ 42 51
+ 5 112
+ 11892 51
= 11893 1
+ 1 9250
spec 8156 17 8158
+ 1 9268
+ 5 7671
= 11898 8
refl 11897
law 11900
subst 11899 9268 9250 9681 11901
+ 11892 1
= 11903 6908
spec 22 17 6601
spec 11904 51 11905
subst 11894 11897 11895 11902 11906
subst 11894 11895 11886 11896 11907
s 42
= 1 11893
+ 42 0
s 11911
+ 11892 0
s 11913
= 11914 193
add0 42
law 11916
refl 11912
law 11918
subst 11915 11911 42 11917 11919
addS 42 0
law 11921
subst 11894 11912 11909 11920 11922
refl 11891
law 11924
subst 11910 11891 11909 11923 11925
= 11888 193
spec 4385 1 4386
refl 11887
law 11929
subst 11927 25 42 11928 11930
subst 11890 11909 11891 11926 11931
subst 11890 11891 11886 11908 11932
subst 11889 11887 11886 11933 11930
+ 7463 5
= 11935 1
+ 51 135
= 11937 216
refl 9259
law 11939
subst 11938 25 42 11928 11940
= 11665 11646
spec 8705 17 8706
spec 11942 1 11943
subst 11936 9259 11886 11941 11944
= 11878 13
refl 169
law 11947
subst 11946 168 9250 9696 11948
subst 11885 9258 11886 11945 11949
subst 11885 11886 11887 11934 11950
subst 11879 25 5 11884 11951
mp 170 11877 11952
intro 11953
mp 11498 1412 11954
intro 11955
gen 11956
mp 107 1412 11957
intro 11958
dne 11959
intro 11960
gen 11961
gen 11962
mp 176 11876 11963
intro 11964
spec 130 1 1412
+ 113 5
= 11967 18
= 7386 113
= 4175 112
imp 11969 11970
= 4026 8
= 4025 5
imp 11972 11973
all 11974
spec 40 113 1412
spec 11975 17 11976
spec 11971 5 11977
+ 4175 17
= 11979 1
+ 1 11892
+ 133 5
= 1 11982
= 11982 1
+ 17 127
+ 11985 5
= 11986 1
+ 5 4384
spec 32 112 6926
+ 17 4175
= 11990 25
refl 6908
law 11992
subst 11991 113 4384 11649 11993
+ 11985 1
+ 17 128
= 11995 11996
spec 6558 112 6559
spec 11997 1 11998
subst 11987 6908 11988 11994 11999
subst 11987 11988 11981 11989 12000
= 11982 13
spec 7057 5 7058
refl 159
law 12004
subst 12002 135 11892 12003 12005
subst 11984 11903 11981 12001 12006
subst 11983 159 11981 12007 12005
+ 4384 5
+ 5 127
+ 12010 17
= 12011 1
+ 1 135
+ 5 133
= 12014 8
refl 12013
law 12016
subst 12015 135 11892 12003 12017
+ 12010 1
= 12019 7078
spec 22 112 6601
spec 12020 5 12021
subst 12012 12013 11981 12018 12022
= 11979 42
refl 11967
law 12025
subst 12024 113 4384 11649 12026
subst 11980 12009 11981 12023 12027
subst 11980 11981 159 12008 12028
subst 11980 159 18 1412 12029
mp 11968 11978 12030
mp 114 11966 12031
intro 12032
mp 132 1412 12033
intro 12034
gen 12035
mp 162 1412 12036
intro 12037
dne 12038
intro 12039
gen 12040
gen 12041
gen 12042
mp 167 11965 12043
intro 12044
* 364 112
+ 12046 1
= 12047 146
imp 12048 89
all 12049
imp 12050 89
* 512 127
+ 12052 1
= 12053 12046
imp 12054 89
all 12055
imp 12056 89
+ 7294 7165
+ 12046 12058
= 12059 146
spec 12055 12058 1412
+ 7319 64
+ 12052 12062
= 12063 7812
= 1 6441
refl 475
law 12066
subst 12065 475 127 1412 12067
subst 2302 127 475 12068 2304
* 6441 5
+ 7319 12070
+ 12052 12071
* 6441 1
= 12072 12073
= 1 4175
refl 113
law 12076
subst 12075 113 17 1412 12077
subst 1600 17 113 12078 1602
= 12072 1
+ 7294 7434
+ 6482 12081
+ 64 12082
* 475 113
* 6441 4175
= 1 12085
= 12085 1
+ 5 364
* 12088 4384
+ 17 512
* 12090 12010
= 12091 1
+ 64 7294
+ 6482 7434
+ 12093 12094
+ 7318 7319
* 127 512
+ 6501 12097
+ 12096 12098
= 12099 1
+ 7294 12094
+ 64 12101
+ 7319 12098
+ 7318 12103
= 12104 7337
+ 7319 6528
+ 6501 8690
= 12106 12107
spec 9740 6482 9741
spec 12108 7434 12109
refl 12102
law 12111
subst 12105 12101 12082 12110 12112
+ 12096 1
+ 7318 8690
= 12114 12115
spec 7454 7294 7455
spec 12116 12094 12117
subst 12100 12102 12083 12113 12118
* 5 4384
* 364 4384
+ 12120 12121
* 17 12010
* 512 12010
+ 12123 12124
= 12125 1
+ 12093 12121
+ 12096 12124
= 12128 12114
= 12124 1
+ 6816 12046
+ 7138 12052
= 12132 1
+ 6482 12046
+ 6501 12052
= 12135 6528
spec 7145 112 7146
refl 12134
law 12138
subst 12136 12046 7434 12137 12139
+ 1 12052
= 12132 12141
refl 12131
law 12143
subst 12142 6816 6482 7147 12144
subst 12133 12134 12094 12140 12145
* 512 8
+ 7138 7144
= 12147 12148
* 519 8
* 519 5
+ 12151 9884
= 12150 12152
all 12153
spec 74 364 1412
spec 12154 1 12155
spec 12149 112 12156
subst 12130 12131 12094 12146 12157
refl 12127
law 12159
subst 12129 12121 12094 12158 12160
+ 1 12124
= 12125 12162
= 12123 1
+ 59 7294
+ 69 7319
= 12166 9561
refl 12165
law 12168
subst 12167 59 64 8750 12169
spec 6669 1 6670
spec 72 112 12171
subst 12164 12165 12093 12170 12172
refl 12122
law 12174
subst 12163 12120 12093 12173 12175
subst 12126 12127 12095 12161 12176
* 12090 1
+ 70 7144
= 12178 12179
* 135 1
+ 238 59
= 12181 12182
all 12183
spec 80 5 1412
spec 12184 364 12185
spec 12180 4384 12186
subst 12092 12122 12095 12177 12187
subst 12092 12095 12083 12119 12188
* 12088 113
* 12090 4175
= 12191 12178
refl 12190
law 12193
subst 12192 113 4384 11649 12194
* 1 4175
= 12085 12196
spec 6763 5 6764
refl 12084
law 12199
subst 12197 475 12088 12198 12200
subst 12087 12190 12089 12195 12201
subst 12087 12089 12083 12189 12202
subst 12086 12084 12083 12203 12200
+ 6482 7294
+ 64 12205
+ 7434 12206
+ 6501 7319
+ 7318 12208
+ 12097 12209
= 12210 1
+ 7434 12205
+ 64 12212
+ 12097 12208
+ 7318 12214
= 12215 7337
= 12214 1
+ 7434 7294
+ 6482 12218
+ 12097 7319
+ 6501 12220
= 12221 6528
+ 12097 1
+ 1 12097
= 12223 12224
spec 15 7434 1412
spec 12225 7294 12226
refl 12219
law 12228
subst 12222 12218 12081 12227 12229
+ 12097 6528
+ 6501 12223
= 12231 12232
* 364 519
+ 12234 8
+ 12234 1
+ 5 12236
= 12235 12237
all 12238
spec 34 7434 1412
spec 12239 6482 12240
spec 12233 7294 12241
subst 12217 12219 12082 12230 12242
refl 12213
law 12244
subst 12216 12212 12082 12243 12245
+ 12097 7337
+ 7318 12223
= 12247 12248
spec 12239 64 12240
spec 12249 12205 12250
subst 12211 12213 12083 12246 12251
* 475 1
+ 7294 12253
+ 7434 12254
+ 12097 12071
= 12256 12223
= 12071 1
+ 64 6482
+ 7294 12259
+ 7318 6501
+ 7319 12261
= 12262 1
+ 7294 6482
+ 64 12264
+ 7319 6501
+ 7318 12266
= 12267 7337
spec 9562 6482 9563
refl 12265
law 12270
subst 12268 12264 12205 12269 12271
+ 7319 7337
= 12273 12115
spec 9740 64 9741
spec 12274 6482 12275
subst 12263 12265 12206 12272 12276
= 12071 8690
= 12070 1
* 12088 1
* 12090 5
= 12281 1
+ 59 6816
+ 69 7138
= 12284 1
+ 64 6816
+ 7318 7138
= 12287 7337
refl 12286
law 12289
subst 12288 6816 6482 7147 12290
= 12284 7151
refl 12283
law 12293
subst 12292 59 64 8750 12294
subst 12285 12286 12259 12291 12295
spec 12180 1 12186
subst 12282 12283 12259 12296 12297
= 12070 64
refl 12253
law 12300
subst 12299 475 12088 12198 12301
subst 12279 12280 12259 12298 12302
refl 12254
law 12304
subst 12278 12253 12259 12303 12305
subst 12258 12260 12206 12277 12306
refl 12255
law 12308
subst 12257 12254 12206 12307 12309
+ 1 12071
= 12072 12311
+ 12046 12254
refl 12313
law 12314
subst 12312 12046 7434 12137 12315
subst 12080 12255 12207 12310 12316
subst 12080 12207 12083 12252 12317
subst 12080 12083 12084 12204 12318
subst 12074 113 17 12079 12319
subst 12064 475 127 12069 12320
mp 12060 12061 12321
intro 12322
mp 12057 1412 12323
intro 12324
gen 12325
mp 116 1412 12326
intro 12327
dne 12328
mp 12051 1412 12329
intro 12330
gen 12331
mp 131 1412 12332
intro 12333
dne 12334
intro 12335
intro 12336
gen 12337
gen 12338
gen 12339
gen 12340
mp 158 12045 12341
intro 12342
+ 364 112
+ 12344 1
= 12345 133
imp 12346 89
all 12347
imp 12348 89
+ 512 127
+ 12350 1
= 12351 12344
imp 12352 89
all 12353
imp 12354 89
+ 12344 8
= 12356 133
spec 12353 8 1412
+ 12350 18
= 12359 4384
+ 6441 1
= 12359 12361
= 12359 1
+ 112 364
+ 5 12364
+ 1 12365
+ 475 113
+ 6441 4175
= 1 12368
= 12368 1
+ 12088 4384
+ 12090 12010
= 12372 1
+ 1 12364
+ 5 12374
spec 32 12364 6926
+ 364 4384
+ 5 12377
+ 512 12010
+ 17 12379
= 12380 25
= 12379 1
+ 1 12344
+ 5 12350
= 12384 8
spec 6763 112 6764
refl 12383
law 12387
subst 12385 12344 12364 12386 12388
+ 512 8
+ 5 4097
= 12390 12391
+ 519 8
+ 5 4112
= 12393 12394
all 12395
spec 34 364 1412
spec 12396 1 12397
spec 12392 112 12398
subst 12382 12383 12374 12389 12399
refl 12378
law 12401
subst 12381 12377 12374 12400 12402
+ 12090 1
+ 17 4097
= 12404 12405
spec 6558 364 6559
spec 12406 4384 12407
subst 12373 12378 12375 12403 12408
subst 12373 12375 12366 12376 12409
+ 12088 113
+ 12090 4175
= 12412 12404
refl 12411
law 12414
subst 12413 113 4384 11649 12415
+ 1 4175
= 12368 12417
refl 12367
law 12419
subst 12418 475 12088 12198 12420
subst 12370 12411 12371 12416 12421
subst 12370 12371 12366 12410 12422
subst 12369 12367 12366 12423 12420
+ 12364 13
+ 127 512
+ 12426 6610
= 12427 1
+ 1 12088
+ 112 12429
+ 5 12090
+ 127 12431
= 12432 1
+ 112 12088
+ 1 12434
+ 127 12090
+ 5 12436
= 12437 8
+ 127 25
= 12439 11996
spec 7069 5 7070
spec 12440 364 12441
refl 12435
law 12443
subst 12438 12434 12365 12442 12444
spec 7079 12088 7080
subst 12433 12435 12366 12445 12446
+ 364 13
+ 112 12448
+ 512 6610
+ 127 12450
= 12451 128
= 12450 1
+ 1 475
+ 5 6441
= 12455 8
refl 12454
law 12457
subst 12456 475 12088 12198 12458
spec 12392 5 12398
subst 12453 12454 12429 12459 12460
refl 12449
law 12462
subst 12452 12448 12429 12461 12463
+ 12426 1
+ 127 4097
= 12465 12466
+ 475 1
= 12468 7066
all 12469
spec 23 112 1412
spec 12470 364 12471
spec 12467 13 12472
subst 12428 12449 12430 12464 12473
subst 12428 12430 12366 12447 12474
+ 12364 8
+ 12426 18
= 12477 12465
refl 12476
law 12479
subst 12478 8 13 6868 12480
+ 1 18
= 12359 12482
refl 12356
law 12484
subst 12483 12344 12364 12386 12485
subst 12363 12476 12425 12481 12486
subst 12363 12425 12366 12475 12487
subst 12363 12366 12367 12424 12488
subst 12362 113 17 12079 12489
subst 12360 475 127 12069 12490
mp 12357 12358 12491
intro 12492
mp 12355 1412 12493
intro 12494
gen 12495
mp 116 1412 12496
intro 12497
dne 12498
mp 12349 1412 12499
intro 12500
gen 12501
mp 131 1412 12502
intro 12503
dne 12504
intro 12505
intro 12506
gen 12507
gen 12508
gen 12509
gen 12510
mp 145 12343 12511
intro 12512
= 7077 17
spec 11410 8 1412
+ 364 18
= 12516 1
= 12516 13
= 1 4025
subst 12519 4175 112 1412 4182
subst 2298 112 4175 12520 2300
+ 1 12010
+ 4025 5
= 1 12523
= 12523 1
+ 4381 5
= 12526 1
+ 5 5410
spec 32 127 6926
+ 17 475
= 12530 25
spec 6833 1 6834
refl 7078
law 12533
subst 12531 128 5410 12532 12534
+ 4381 1
+ 17 1584
= 12536 12537
spec 6558 127 6559
spec 12538 1 12539
subst 12527 7078 12528 12535 12540
subst 12527 12528 12522 12529 12541
= 12523 13
spec 6833 5 6834
refl 7386
law 12545
subst 12543 4175 12010 12544 12546
subst 12525 12019 12522 12542 12547
subst 12524 7386 12522 12548 12546
+ 127 13
+ 364 6610
= 12551 1
+ 5 4025
= 12553 8
refl 12417
law 12555
subst 12554 4175 12010 12544 12556
all 12392
spec 34 127 1412
spec 12558 1 12559
spec 7068 5 12560
subst 12552 12417 12522 12557 12561
= 12516 1584
refl 7077
law 12564
subst 12563 8 13 6868 12565
subst 12517 12550 12522 12562 12566
subst 12517 12522 7386 12549 12567
subst 12518 4175 112 12521 12568
subst 12517 113 17 12079 12569
mp 12514 12515 12570
intro 12571
mp 11412 1412 12572
intro 12573
gen 12574
mp 116 1412 12575
intro 12576
dne 12577
mp 6114 1412 12578
intro 12579
gen 12580
mp 116 1412 12581
intro 12582
dne 12583
intro 12584
intro 12585
gen 12586
gen 12587
gen 12588
mp 126 12513 12589
intro 12590
= 9271 1
spec 106 0 1412
= 9273 1
subst 12594 5 1 1412 9277
mp 12592 12593 12595
intro 12596
intro 12597
gen 12598
gen 12599
mp 111 12591 12600
intro 12601
= 9298 193
spec 100 51 1412
= 1 6
subst 12605 193 216 9317 11806
subst 9302 216 193 12606 9300
mp 12603 12604 12607
intro 12608
gen 12609
mp 103 12602 12610
intro 12611
spec 95 1 1412
spec 3 1 1412
mp 3 12613 12614
intro 12615
gen 12616
mp 98 12612 12617
intro 12618
= 9303 1
spec 90 0 1412
mp 12620 12621 9307
intro 12622
gen 12623
mp 93 12619 12624
intro 12625
* 69 193
* 5 193
* 17 12628
= 12627 12629
imp 84 12630
all 12631
* 59 0
* 1 0
* 5 12634
= 12633 12635
ind 84
* 69 0
= 12638 1
* 5 0
* 17 0
= 12641 70
= 1 12640
mul0 1
law 12644
refl 12634
law 12646
subst 12643 12634 0 12645 12647
refl 12640
law 12649
subst 12642 0 12634 12648 12650
= 1 12641
mul0 5
law 12653
subst 12652 12640 0 12654 12650
subst 2251 12640 12635 12651 12655
mul0 59
law 12657
subst 12639 0 12635 12656 12658
mp 12636 12637 12659
* 348 6
= 12661 1
+ 82 69
* 348 5
+ 12664 348
= 12665 1
+ 83 69
+ 9991 348
= 12668 1
+ 59 5
* 17 12670
+ 69 17
* 112 12672
= 12673 238
* 17 6
= 1 12675
mulS 5 1
law 12677
refl 12628
law 12679
subst 12676 12628 12670 12678 12680
refl 12671
law 12682
subst 12674 12670 12628 12681 12683
= 1 12673
+ 69 1
* 112 12686
+ 9991 238
= 12687 12688
spec 7522 59 7523
spec 12689 5 12690
subst 12685 12671 12667 12691 12683
subst 12669 12671 12629 12684 12692
= 12665 9055
refl 12663
law 12695
subst 12694 82 83 1412 12696
subst 12666 12667 12629 12693 12697
mulS 69 1
law 12699
subst 12662 12663 12629 12698 12700
intro 12701
gen 12702
mp 12632 12660 12703
gen 12704
gen 12705
mp 87 12626 12706
intro 12707
+ 112 17
* 12709 5
= 12710 1
* 1 18
* 5 12709
= 12713 1
+ 8658 64
+ 7294 7318
= 12716 1
+ 70 64
+ 148 7318
+ 148 1
= 12719 12720
spec 66 1 1412
spec 65 5 12722
refl 12718
law 12724
subst 12721 64 59 12723 12725
+ 1 7318
= 12716 12727
spec 65 17 12722
refl 12715
law 12730
subst 12728 8658 70 12729 12731
subst 12717 12718 77 12726 12732
* 5 113
+ 7294 59
= 12734 12735
spec 73 17 6706
spec 12736 5 12737
subst 12714 12715 77 12733 12738
* 12709 1
* 1 12709
= 12740 12741
spec 66 18 1412
spec 12742 1 12743
subst 12711 12712 77 12739 12744
gen 12745
gen 12746
gen 12747
mp 81 12708 12748
intro 12749
* 17 11830
* 17 193
+ 69 12752
= 12751 12753
imp 72 12754
all 12755
* 5 9303
+ 59 12640
= 12757 12758
ind 72
* 17 9271
= 12761 1
= 69 1
+ 59 0
+ 69 0
= 12765 12686
refl 12764
law 12767
subst 12766 0 12640 12655 12768
= 1 12765
add0 59
law 12771
subst 12770 12764 59 12772 12768
subst 12763 12764 12758 12769 12773
= 12761 70
refl 12757
law 12776
subst 12775 9303 1 9307 12777
subst 12762 59 12758 12774 12778
mp 12759 12760 12779
* 112 11844
= 12781 1
* 17 9
s 18
* 112 12784
= 12785 1
+ 68 17
* 112 18
+ 12788 112
= 12789 1
+ 71 17
+ 348 148
+ 12792 112
= 12793 1
+ 70 17
+ 69 12795
+ 148 112
+ 348 12797
+ 348 1
= 12798 12799
* 112 6
= 1 12801
mulS 17 1
law 12803
refl 12752
law 12805
subst 12802 12752 12795 12804 12806
refl 12796
law 12808
subst 12800 12795 12752 12807 12809
+ 12792 1
+ 348 12720
= 12811 12812
+ 7289 5
+ 12814 1
+ 7289 8
= 12815 12816
all 12817
spec 23 69 1412
spec 12818 70 12819
spec 12813 17 12820
subst 12794 12796 12753 12810 12821
= 12789 4384
refl 12787
law 12824
subst 12823 68 71 1412 12825
subst 12790 12791 12753 12822 12826
mulS 17 8
law 12828
subst 12786 12787 12753 12827 12829
= 12781 238
addS 5 1
law 12832
refl 12751
law 12834
subst 12831 11830 9 12833 12835
subst 12782 12783 12753 12830 12836
intro 12837
gen 12838
mp 12756 12780 12839
gen 12840
gen 12841
mp 75 12750 12842
intro 12843
= 12628 10853
imp 65 12845
all 12846
= 12634 48
ind 65
= 12640 1
* 0 5
= 1 12851
spec 49 1 1412
refl 48
law 12854
subst 12852 48 0 12853 12855
subst 12850 0 48 12856 12645
mp 12848 12849 12857
= 12675 1
= 12672 1
+ 64 5
* 6 17
= 1 12862
spec 62 1 1412
spec 61 5 12864
refl 10853
law 12866
subst 12863 10853 12861 12865 12867
= 12672 42
refl 12670
law 12870
subst 12869 59 64 1412 12871
subst 12860 12861 10853 12868 12872
subst 12859 12670 10853 12873 12678
intro 12874
gen 12875
mp 12847 12858 12876
gen 12877
mp 67 12844 12878
intro 12879
* 6 193
+ 12628 193
= 12881 12882
imp 61 12883
all 12884
+ 12634 0
= 10977 12886
ind 61
= 10981 1
+ 12640 0
= 1 12890
add0 12634
law 12892
refl 12886
law 12894
subst 12891 12886 12634 12893 12895
subst 2251 12634 12886 12896 12648
subst 12889 0 12886 12897 10985
mp 12887 12888 12898
* 168 6
= 12900 1
+ 9526 168
= 12902 1
+ 60 6
+ 69 5
+ 12905 168
= 12906 1
+ 60 5
s 12908
+ 12905 17
s 12910
= 12911 1
+ 12670 1
s 12913
+ 12672 5
s 12915
= 12916 1
+ 12670 193
+ 12672 6
= 12919 11832
refl 12918
law 12921
subst 12920 12670 12628 12681 12922
= 1 12919
addS 12670 1
law 12925
subst 12924 12918 12914 12926 12922
subst 12917 12918 12882 12923 12927
= 12911 193
+ 12905 1
+ 12686 5
= 12930 12931
+ 445 1
+ 12799 5
= 12933 12934
all 12935
spec 29 59 1412
spec 12936 1 12937
spec 12932 5 12938
refl 12909
law 12940
subst 12929 12908 12913 12939 12941
subst 12912 12914 12882 12928 12942
addS 60 5
law 12944
subst 12907 12909 12882 12943 12945
= 12902 11836
subst 12947 58 60 1412 11106
subst 12903 12904 12882 12946 12948
mulS 6 1
law 12950
subst 12901 11104 12882 12949 12951
intro 12952
gen 12953
mp 12885 12899 12954
gen 12955
mp 63 12880 12956
intro 12957
* 51 193
= 12959 193
imp 56 12960
all 12961
* 51 0
= 12963 0
ind 56
mul0 51
law 12966
mp 12964 12965 12967
* 51 6
= 12969 1
+ 55 51
+ 7127 51
= 12972 1
+ 55 0
s 12974
+ 7127 0
s 12976
= 12977 1
s 55
s 7127
= 12980 193
refl 12979
law 12982
subst 12981 55 1 1412 12983
= 12977 193
add0 55
law 12986
refl 12975
law 12988
subst 12985 12974 55 12987 12989
subst 12978 12979 193 12984 12990
addS 55 0
law 12992
subst 12973 12975 193 12991 12993
mulS 51 1
law 12995
subst 12970 12971 193 12994 12996
intro 12997
gen 12998
mp 12962 12968 12999
mp 57 12958 13000
intro 13001
= 6652 1
+ 12634 1
+ 12640 5
= 13005 1
= 13005 13
refl 13004
law 13008
subst 13007 12634 0 12645 13009
subst 13006 2 1 12614 13010
mulS 1 0
law 13012
subst 13003 13004 1 13011 13013
gen 13014
mp 54 13002 13015
intro 13016
* 0 193
= 13018 0
imp 49 13019
all 13020
* 0 0
= 13022 0
ind 49
mul0 0
law 13025
mp 13023 13024 13026
* 0 6
= 13028 1
+ 48 0
+ 12851 0
= 13031 1
add0 48
law 13033
subst 13032 48 0 1412 13034
mulS 0 1
law 13036
subst 13029 13030 0 13035 13037
intro 13038
gen 13039
mp 13021 13027 13040
mp 50 13017 13041
intro 13042
= 113 25
imp 13044 1599
= 128 8
= 127 5
imp 13046 13047
all 13048
spec 40 17 1412
spec 13049 5 13050
spec 13045 1 13051
= 135 1
= 11892 1
spec 14 5 9299
subst 13054 13 8 13055 1412
subst 13053 42 8 13056 11928
mp 36 13052 13057
intro 13058
gen 13059
gen 13060
gen 13061
mp 47 13043 13062
intro 13063
+ 17 193
= 13065 11830
imp 13066 37
imp 38 13067
all 13068
= 9271 9303
imp 13070 104
ind 38
subst 12594 9303 1 9307 1412
subst 1529 9271 1 13073 11849
intro 13074
mp 13071 13072 13075
= 11887 9
inj 25 8
law 13078
+ 112 6
= 13080 1
subst 13081 11830 9 12833 1412
= 1 13080
addS 17 1
law 13084
refl 13065
law 13086
subst 13083 13065 11887 13085 13087
subst 11890 13065 9 13082 13088
mp 13077 13079 13089
mp 36 1412 13090
intro 13091
intro 13092
gen 13093
mp 13069 13076 13094
gen 13095
gen 13096
mp 41 13064 13097
intro 13098
+ 112 18
= 13100 1
+ 12709 5
= 13102 1
+ 6610 1
+ 17 112
+ 13105 1
= 13106 7364
spec 6558 17 6559
spec 13107 1 13108
= 13102 13
spec 4385 5 4386
refl 19
law 13112
subst 13110 18 6610 13111 13113
subst 13103 13104 31 13109 13114
= 1 13102
+ 12709 1
= 13117 7363
spec 7388 5 7389
spec 13118 1 13119
subst 13116 19 20 13120 13113
subst 13101 19 31 13115 13121
gen 13122
gen 13123
gen 13124
mp 35 13099 13125
intro 13126
+ 17 13
+ 135 17
= 1 13129
spec 7388 1 7389
spec 6557 5 13131
refl 26
law 13133
subst 13130 26 13128 13132 13134
= 13100 113
refl 20
law 13137
subst 13136 8 13 6868 13138
subst 13101 13128 26 13135 13139
subst 13103 20 26 13140 13120
gen 13141
gen 13142
gen 13143
mp 30 13127 13144
intro 13145
+ 18 193
+ 17 11830
= 13147 13148
imp 21 13149
all 13150
+ 8 0
+ 5 9303
= 13152 13153
ind 21
+ 18 0
= 13156 1
= 18 25
= 1 9271
refl 9303
law 13160
subst 13159 9303 1 9307 13161
refl 8
law 13163
subst 13158 1 9303 13162 13164
add0 8
law 13166
subst 13157 8 13153 13165 13167
mp 13154 13155 13168
+ 12709 6
= 13170 1
s 19
s 13102
= 13173 1
s 20
s 13100
= 13176 1
+ 17 9
+ 112 12784
= 13179 113
= 1 11844
subst 13181 11830 9 12833 11860
refl 13178
law 13183
subst 13180 9 11830 13182 13184
= 1 13179
addS 17 8
law 13187
subst 13186 13178 13175 13188 13184
subst 13177 13178 13148 13185 13189
= 13173 193
refl 13172
law 13192
subst 13191 19 20 1412 13193
subst 13174 13175 13148 13190 13194
addS 18 1
law 13196
subst 13171 13172 13148 13195 13197
intro 13198
gen 13199
mp 13151 13169 13200
gen 13201
gen 13202
mp 24 13146 13203
intro 13204
= 11830 9241
imp 14 13206
all 13207
= 9303 2
ind 14
+ 0 5
= 1 13211
refl 2
law 13213
subst 13212 2 1 12614 13214
subst 12592 1 2 13215 9307
mp 13209 13210 13216
= 12784 1
s 13
= 1 9244
spec 11 1 1412
spec 10 5 13221
subst 13220 9241 13219 13222 9319
= 12784 193
refl 9
law 13225
subst 13224 8 13 1412 13226
subst 13218 13219 9241 13223 13227
subst 11845 9 9241 13228 12833
intro 13229
gen 13230
mp 13208 13217 13231
gen 13232
mp 16 13205 13233
intro 13234
+ 6 193
s 11830
= 13236 13237
imp 10 13238
all 13239
+ 193 0
= 13241 9304
ind 10
+ 6 0
= 13244 1
subst 11783 1 9303 13162 11806
add0 193
law 13247
subst 13245 193 9304 13246 13248
mp 13242 13243 13249
+ 168 6
= 13251 1
s 7
s 9247
= 13254 1
s 9
s 12784
= 13257 193
refl 13256
law 13259
subst 13258 9 11830 13182 13260
= 13254 193
refl 13253
law 13263
subst 13262 7 9 1412 13264
subst 13255 13256 13237 13261 13265
addS 6 1
law 13267
subst 13252 13253 13237 13266 13268
intro 13269
gen 13270
mp 13240 13250 13271
gen 13272
mp 12 13235 13273
intro 13274
+ 0 193
= 13276 193
imp 3 13277
all 13278
+ 0 0
= 13280 0
ind 3
add0 0
law 13283
mp 13281 13282 13284
+ 0 6
= 13286 1
s 2
s 13211
= 13289 193
refl 13288
law 13291
subst 13290 2 1 1412 13292
addS 0 1
law 13294
subst 13287 13288 193 13293 13295
intro 13296
gen 13297
mp 13279 13285 13298
mp 4 13275 13299"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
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
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n9 + n10) = (Nat.succ 0)) → False)) → False))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))) → (((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n7) → False)) → False))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7))))) → (((∀ n6 : Nat, (((n5 + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → ((n7 = n8) → False))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7)))))) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9))))) → (((∀ n8 : Nat, (((n5 + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n10)) → False)) → False) → False)) → False) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False))))))) → (((∀ n9 : Nat, (((n5 + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)) → False)) → False) → False)) → False) → ((n10 = n11) → False))))))) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n7) → False)) → False)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)) → False)) → False) → False)) → False) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8)))))) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)) → False)) → False) → False)) → False) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8)))))) → (n5 = n6)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = 0)) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, ((n9 + n10) = (Nat.succ 0))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))) → ((∃ n8 : Nat, ((n7 + n8) = n6)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n7)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)))) → (n8 = n9)))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (∃ n8 : Nat, (((Nat.succ 0) + n8) = n7)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → (n6 = n7))))) → ((∃ n6 : Nat, ((n5 + n6) = n4)) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n5)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → ((n7 = n8) → False))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)))) → (n6 = n7)))))) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n4))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)))) → (n8 = n9))))) → ((∃ n8 : Nat, ((n5 + n8) = n4)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n10)))) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n9)))) → (n8 = n9)))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)))) → (n6 = n7)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = n10)))))))) → ((∃ n9 : Nat, ((n5 + n9) = n4)) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)))) → ((n10 = n11) → False))))))) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n5)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n7))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)))) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n8)))) → (n7 = n8)))))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)))) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → (n7 = n8)))))) → (n5 = n6)))))))))))))))))))) :=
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
