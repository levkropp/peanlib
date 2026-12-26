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
* 83 33
s 84
= 3 85
imp 86 10
all 87
imp 88 10
* 2 85
+ 90 0
= 40 91
imp 92 10
all 93
imp 94 10
imp 95 10
imp 89 96
imp 97 10
+ 83 2
v n5
* 83 100
s 101
= 99 102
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
+ 0 6
s 183
+ 184 2
s 5
* 186 157
s 187
= 185 188
imp 189 10
all 190
imp 191 10
v n12
* 2 188
+ 194 183
= 193 195
imp 196 10
all 197
imp 198 10
imp 199 10
imp 192 200
imp 201 10
+ 14 6
s 203
+ 204 2
* 186 173
s 206
= 205 207
imp 208 10
all 209
imp 210 10
* 2 207
+ 212 203
= 150 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 211 218
imp 219 10
imp 220 10
imp 202 221
imp 222 10
imp 223 10
all 224
imp 225 10
imp 182 226
imp 166 227
imp 149 228
all 229
all 230
all 231
+ 14 2
= 6 233
imp 232 234
imp 145 235
imp 130 236
imp 115 237
imp 98 238
all 239
all 240
all 241
all 242
all 243
all 244
all 245
all 246
+ 0 2
= 248 33
imp 249 10
all 250
imp 251 10
+ 6 2
= 253 14
imp 254 10
all 255
imp 256 10
imp 182 257
imp 166 258
imp 252 259
all 260
all 261
all 262
= 248 4
imp 264 10
all 265
imp 266 10
* 1 33
s 268
= 25 269
imp 270 10
all 271
imp 272 10
* 2 269
+ 274 14
= 40 275
imp 276 10
all 277
imp 278 10
imp 279 10
imp 273 280
imp 281 10
* 1 100
s 283
= 32 284
imp 285 10
all 286
imp 287 10
* 2 284
+ 289 6
= 26 290
imp 291 10
all 292
imp 293 10
imp 294 10
imp 288 295
imp 296 10
= 32 24
imp 298 10
all 299
imp 300 10
imp 297 301
imp 282 302
imp 267 303
imp 263 304
all 305
all 306
all 307
all 308
all 309
all 310
all 311
all 312
imp 313 10
imp 247 314
imp 315 10
imp 316 10
imp 81 317
imp 318 10"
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
* 51 519
s 717
= 665 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 112
= 690 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 51 364
s 732
= 216 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 0
= 512 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
* 561 519
s 747
= 169 748
imp 749 89
all 750
imp 751 89
* 1 748
+ 753 17
= 690 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 752 759
imp 760 89
* 561 364
s 762
= 7 763
imp 764 89
all 765
imp 766 89
* 1 763
+ 768 5
= 512 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 767 774
imp 775 89
= 665 519
imp 777 89
all 778
imp 779 89
v n10
* 283 781
s 782
= 169 783
imp 784 89
all 785
imp 786 89
v n11
* 1 783
+ 789 17
= 788 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 787 795
imp 796 89
* 283 690
s 798
= 7 799
imp 800 89
all 801
imp 802 89
v n9
* 1 799
+ 805 5
= 804 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 803 811
imp 812 89
s 135
+ 814 1
s 561
* 816 788
s 817
= 815 818
imp 819 89
all 820
imp 821 89
v n12
* 1 818
+ 824 135
= 823 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 822 830
imp 831 89
s 18
+ 833 1
* 816 804
s 835
= 834 836
imp 837 89
all 838
imp 839 89
* 1 836
+ 841 18
= 781 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 840 847
imp 848 89
imp 849 89
imp 832 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 813 855
imp 797 856
imp 780 857
all 858
all 859
all 860
= 5 25
imp 861 862
imp 776 863
imp 761 864
imp 746 865
imp 731 866
all 867
all 868
all 869
all 870
all 871
all 872
all 873
all 874
= 113 519
imp 876 89
all 877
imp 878 89
imp 813 204
imp 797 880
imp 879 881
all 882
all 883
all 884
= 113 127
imp 886 89
all 887
imp 888 89
* 283 519
s 890
= 169 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 17
= 690 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
= 7 384
imp 905 89
all 906
imp 907 89
* 1 384
+ 909 5
= 512 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
= 7 168
imp 918 89
all 919
imp 920 89
imp 917 921
imp 904 922
imp 889 923
imp 885 924
all 925
all 926
all 927
all 928
all 929
all 930
all 931
all 932
imp 933 89
imp 875 934
imp 935 89
hyp
mp 716 937 937
mp 875 937 937
mp 933 939 937
intro 940
mp 936 938 941
intro 942
intro 943
spec 175 1 937
spec 174 5 945
= 128 364
imp 947 89
all 948
imp 949 89
* 561 690
s 951
= 665 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 112
= 804 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 956 963
imp 964 89
* 561 512
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 519 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 264
imp 965 981
imp 950 982
+ 364 1
= 984 512
imp 985 89
all 986
imp 987 89
* 563 804
s 989
= 169 990
imp 991 89
all 992
imp 993 89
* 1 990
+ 995 17
= 781 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 994 1001
imp 1002 89
* 563 519
s 1004
= 7 1005
imp 1006 89
all 1007
imp 1008 89
* 1 1005
+ 1010 5
= 690 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1009 1016
imp 1017 89
imp 1018 204
imp 1003 1019
imp 988 1020
all 1021
spec 884 17 937
spec 1022 5 1023
spec 983 1 1024
mp 889 1025 937
mp 904 1026 937
mp 917 1027 937
mp 204 946 1028
intro 1029
intro 1030
intro 1031
intro 1032
gen 1033
gen 1034
gen 1035
gen 1036
gen 1037
gen 1038
gen 1039
gen 1040
mp 933 944 1041
intro 1042
= 8 364
imp 1044 89
all 1045
imp 1046 89
= 5 984
imp 813 1048
imp 797 1049
all 1050
all 1051
imp 1047 1052
all 1053
* 563 690
s 1055
= 665 1056
imp 1057 89
all 1058
imp 1059 89
* 1 1056
+ 1061 112
= 804 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1060 1067
imp 1068 89
* 563 512
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 519 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 17 113
imp 1084 1085
imp 1069 1086
s 512
* 1088 804
s 1089
= 169 1090
imp 1091 89
all 1092
imp 1093 89
* 1 1090
+ 1095 17
= 781 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1094 1101
imp 1102 89
* 1088 519
s 1104
= 7 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 5
= 690 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
= 5 128
imp 1118 1119
imp 1103 1120
all 1121
= 128 127
imp 1123 89
all 1124
imp 1125 89
spec 1053 112 937
spec 92 112 937
mp 1126 1127 1128
spec 1122 5 1129
spec 1087 1 1130
mp 761 1131 937
mp 776 1132 937
intro 1133
= 7 364
imp 1135 89
all 1136
imp 1137 89
s 283
* 1139 781
s 1140
= 169 1141
imp 1142 89
all 1143
imp 1144 89
* 1 1141
+ 1146 17
= 788 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 1145 1152
imp 1153 89
* 1139 690
s 1155
= 7 1156
imp 1157 89
all 1158
imp 1159 89
* 1 1156
+ 1161 5
= 804 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1160 1167
imp 1168 89
imp 1169 1048
imp 1154 1170
all 1171
all 1172
imp 1138 1173
imp 1053 1174
all 1175
= 2 127
imp 1177 89
all 1178
imp 1179 89
* 51 804
s 1181
= 169 1182
imp 1183 89
all 1184
imp 1185 89
* 1 1182
+ 1187 17
= 781 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1186 1193
imp 1194 89
= 7 718
imp 1196 89
all 1197
imp 1198 89
+ 723 5
= 690 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 1199 1205
imp 1206 89
imp 1207 1119
imp 1195 1208
all 1209
all 1210
imp 1180 1211
ind 1053
= 17 1
= 364 1
+ 127 0
+ 364 0
= 1217 984
= 1 5
= 216 718
imp 1220 89
all 1221
imp 1222 89
+ 723 0
= 690 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
* 51 690
s 1232
= 169 1233
imp 1234 89
all 1235
imp 1236 89
* 1 1233
+ 1238 17
= 804 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1237 1244
imp 1245 89
= 7 1233
imp 1247 89
all 1248
imp 1249 89
+ 1238 5
= 804 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1250 1256
imp 1257 89
imp 1258 104
imp 1246 1259
= 7 1182
imp 1261 89
all 1262
imp 1263 89
+ 1187 5
= 781 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1264 1270
imp 1271 89
imp 1272 104
imp 1195 1273
all 1274
= 7 783
imp 1276 89
all 1277
imp 1278 89
+ 789 5
= 788 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1279 1285
imp 1286 89
imp 1287 104
imp 797 1288
all 1289
all 1290
= 823 462
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 460 1296
imp 1297 89
= 823 617
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 616 1303
imp 1304 89
imp 1305 104
imp 1298 1306
all 1307
all 1308
all 1309
spec 630 519 937
spec 1310 512 1311
spec 1291 0 1312
spec 1275 1 1313
spec 1260 0 1314
mp 1207 1315 937
mp 1231 1316 937
refl 1
law 1318
subst 1219 1 0 1317 1319
refl 1216
law 1321
subst 1218 0 1 1320 1322
= 1 1217
add0 127
law 1325
subst 1324 1216 127 1326 1322
subst 1215 1216 128 1323 1327
+ 563 1
= 1329 1182
imp 1330 89
all 1331
imp 1332 89
+ 1187 364
= 781 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 1333 1339
imp 1340 89
* 51 781
s 1342
= 665 1343
imp 1344 89
all 1345
imp 1346 89
* 1 1343
+ 1348 112
= 788 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1347 1354
imp 1355 89
= 7 1343
imp 1357 89
all 1358
imp 1359 89
+ 1348 5
= 788 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 1360 1366
imp 1367 89
imp 1368 1214
imp 1356 1369
* 51 788
s 1371
= 169 1372
imp 1373 89
all 1374
imp 1375 89
* 1 1372
+ 1377 17
= 823 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 1376 1383
imp 1384 89
= 7 1372
imp 1386 89
all 1387
imp 1388 89
+ 1377 5
= 823 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1389 1395
imp 1396 89
imp 1397 104
imp 1385 1398
all 1399
* 283 823
s 1401
= 169 1402
imp 1403 89
all 1404
imp 1405 89
v n13
* 1 1402
+ 1408 17
= 1407 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1406 1414
imp 1415 89
= 7 1402
imp 1417 89
all 1418
imp 1419 89
+ 1408 5
= 1407 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1420 1426
imp 1427 89
imp 1428 104
imp 1416 1429
all 1430
all 1431
v n14
= 1433 462
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 460 1438
imp 1439 89
= 1433 617
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 616 1445
imp 1446 89
imp 1447 104
imp 1440 1448
all 1449
all 1450
all 1451
spec 630 804 937
spec 1452 690 1453
spec 1432 0 1454
spec 1400 5 1455
spec 1370 127 1456
mp 1195 1457 937
mp 1341 1458 937
subst 1214 127 128 1328 1459
intro 1460
intro 1461
gen 1462
gen 1463
intro 1464
mp 1212 1213 1465
* 561 788
s 1467
= 7 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 5
= 823 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
imp 1481 89
all 1482
* 168 823
s 1484
= 7 1485
imp 1486 89
all 1487
imp 1488 89
* 1 1485
+ 1490 5
= 1407 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
= 1433 318
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 307 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
all 1511
spec 335 781 937
spec 1512 804 1513
spec 1501 17 1514
+ 512 5
= 17 1516
* 563 781
s 1518
= 7 1519
imp 1520 89
all 1521
imp 1522 89
* 1 1519
+ 1524 5
= 788 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1523 1530
imp 1531 89
imp 1532 89
all 1533
* 168 788
s 1535
= 7 1536
imp 1537 89
all 1538
imp 1539 89
* 1 1536
+ 1541 5
= 823 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 1407 318
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 307 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
all 1562
spec 335 804 937
spec 1563 690 1564
spec 1552 112 1565
+ 519 17
= 112 1567
s 1088
* 1569 1407
s 1570
= 815 1571
imp 1572 89
all 1573
imp 1574 89
* 1 1571
+ 1576 135
= 1433 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1575 1582
imp 1583 89
* 1569 788
s 1585
= 834 1586
imp 1587 89
all 1588
imp 1589 89
* 1 1586
+ 1591 18
= 823 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1590 1597
imp 1598 89
imp 1599 89
imp 1584 1600
imp 1601 89
imp 1602 89
all 1603
* 563 823
s 1605
= 169 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 17
= 1407 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
= 1329 804
imp 1620 89
all 1621
imp 1622 89
+ 1088 1
= 1624 781
imp 1625 89
all 1626
imp 1627 89
* 1088 1407
s 1629
= 665 1630
imp 1631 89
all 1632
imp 1633 89
* 1 1630
+ 1635 112
= 1433 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1634 1641
imp 1642 89
* 1088 788
s 1644
= 7 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 5
= 823 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1649 1656
imp 1657 89
+ 127 5
s 1659
+ 1660 1
s 519
s 1662
* 1663 1433
s 1664
= 1661 1665
imp 1666 89
all 1667
imp 1668 89
v n15
* 1 1665
+ 1671 1659
= 1670 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1669 1677
imp 1678 89
* 1663 823
s 1680
= 834 1681
imp 1682 89
all 1683
imp 1684 89
* 1 1681
+ 1686 18
= 1407 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1685 1692
imp 1693 89
imp 1694 89
imp 1679 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1658 1700
imp 1643 1701
imp 1628 1702
+ 1662 1
= 1704 788
imp 1705 89
all 1706
imp 1707 89
* 1662 1433
s 1709
= 169 1710
imp 1711 89
all 1712
imp 1713 89
* 1 1710
+ 1715 17
= 1670 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1714 1721
imp 1722 89
* 1662 823
s 1724
= 7 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 5
= 1407 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
s 690
s 1739
* 1740 1670
s 1741
= 815 1742
imp 1743 89
all 1744
imp 1745 89
v n16
* 1 1742
+ 1748 135
= 1747 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1746 1754
imp 1755 89
* 1740 1407
s 1757
= 834 1758
imp 1759 89
all 1760
imp 1761 89
* 1 1758
+ 1763 18
= 1433 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
imp 1771 89
imp 1756 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1738 1777
imp 1723 1778
imp 1708 1779
all 1780
= 665 823
imp 1782 89
all 1783
imp 1784 89
* 283 1670
s 1786
= 169 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 17
= 1747 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
* 283 1407
s 1801
= 7 1802
imp 1803 89
all 1804
imp 1805 89
* 1 1802
+ 1807 5
= 1433 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1806 1813
imp 1814 89
* 816 1747
s 1816
= 815 1817
imp 1818 89
all 1819
imp 1820 89
v n17
* 1 1817
+ 1823 135
= 1822 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1821 1829
imp 1830 89
* 816 1433
s 1832
= 834 1833
imp 1834 89
all 1835
imp 1836 89
* 1 1833
+ 1838 18
= 1670 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1837 1844
imp 1845 89
imp 1846 89
imp 1831 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1815 1852
imp 1800 1853
imp 1785 1854
all 1855
all 1856
spec 1857 127 937
spec 1781 5 1858
spec 1703 1 1859
mp 1623 1860 937
mp 1619 1861 937
mp 1532 1862 937
+ 690 112
= 127 1864
= 135 1
+ 690 5
+ 1867 1
+ 804 17
+ 1869 5
= 1870 1
+ 690 8
+ 804 1
+ 804 127
= 1873 1874
= 1 18
= 562 1586
imp 1877 89
all 1878
imp 1879 89
+ 1591 127
= 823 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1880 1886
imp 1887 89
+ 112 17
s 1889
+ 1890 1
= 1891 1681
imp 1892 89
all 1893
imp 1894 89
+ 1686 1889
= 1407 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1895 1901
imp 1902 89
= 7 1681
imp 1904 89
all 1905
imp 1906 89
+ 1686 5
= 1407 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1907 1913
imp 1914 89
= 18 1
imp 1915 1916
imp 1903 1917
= 169 1758
imp 1919 89
all 1920
imp 1921 89
+ 1763 17
= 1433 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
= 7 1758
imp 1931 89
all 1932
imp 1933 89
+ 1763 5
= 1433 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1934 1940
imp 1941 89
imp 1942 104
imp 1930 1943
all 1944
* 283 1433
s 1946
= 169 1947
imp 1948 89
all 1949
imp 1950 89
* 1 1947
+ 1952 17
= 1670 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1951 1958
imp 1959 89
= 7 1947
imp 1961 89
all 1962
imp 1963 89
+ 1952 5
= 1670 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1964 1970
imp 1971 89
imp 1972 104
imp 1960 1973
all 1974
all 1975
= 1747 462
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 460 1981
imp 1982 89
= 1747 617
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 616 1988
imp 1989 89
imp 1990 104
imp 1983 1991
all 1992
all 1993
all 1994
spec 630 788 937
spec 1995 781 1996
spec 1976 563 1997
spec 1945 8 1998
spec 1918 112 1999
mp 1599 2000 937
mp 1888 2001 937
refl 8
law 2003
subst 1876 8 112 2002 2004
refl 1864
law 2006
subst 1875 112 8 2005 2007
+ 5 690
+ 1 2009
+ 804 18
= 1 2011
= 2011 1
+ 690 13
+ 5 17
+ 804 2015
= 2016 1
+ 1 1867
+ 5 1869
= 2019 8
+ 1 804
= 1873 2021
spec 15 690 937
spec 2022 5 2023
refl 2018
law 2025
subst 2020 1867 2009 2024 2026
+ 804 8
+ 5 1873
= 2028 2029
+ 781 8
+ 781 1
+ 5 2032
= 2031 2033
all 2034
spec 34 690 937
spec 2035 1 2036
spec 2030 5 2037
subst 2017 2018 2010 2027 2038
= 2011 1873
= 25 42
spec 15 5 937
spec 2041 1 2042
refl 1872
law 2044
subst 2040 8 13 2043 2045
subst 2013 2014 2010 2039 2046
subst 2012 1872 2010 2047 2045
+ 2009 1
+ 17 804
+ 2050 5
= 2051 1
+ 1 690
+ 5 2053
+ 112 8
+ 5 113
= 2055 2056
all 2057
spec 34 5 937
spec 2058 1 2059
spec 32 690 2060
+ 690 1
+ 5 2062
+ 804 5
+ 17 2064
= 2065 25
spec 2022 1 2023
refl 2063
law 2068
subst 2066 2062 2053 2067 2069
+ 2050 1
+ 17 1873
= 2071 2072
= 159 2055
all 2074
spec 23 5 937
spec 2075 690 2076
spec 2073 1 2077
subst 2052 2063 2054 2070 2078
subst 2052 2054 2010 2061 2079
= 1870 13
refl 1868
law 2082
subst 2081 1867 2009 2024 2083
subst 1871 2049 2010 2080 2084
subst 1871 2010 1872 2048 2085
subst 1871 1872 1864 2008 2086
= 13 1870
= 1 112
= 169 1645
imp 2090 89
all 2091
imp 2092 89
+ 1650 17
= 823 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
= 562 1710
imp 2102 89
all 2103
imp 2104 89
+ 1715 127
= 1670 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2105 2111
imp 2112 89
= 112 1873
imp 1738 2114
imp 2113 2115
* 1739 1670
s 2117
= 169 2118
imp 2119 89
all 2120
imp 2121 89
* 1 2118
+ 2123 17
= 1747 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2122 2129
imp 2130 89
* 1739 1407
s 2132
= 7 2133
imp 2134 89
all 2135
imp 2136 89
* 1 2133
+ 2138 5
= 1433 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2137 2144
imp 2145 89
= 5 2032
imp 2146 2147
imp 2131 2148
all 2149
+ 512 1
= 2151 781
imp 2152 89
all 2153
imp 2154 89
= 2151 1088
imp 2156 89
all 2157
imp 2158 89
+ 519 1
= 2160 1662
imp 2161 89
all 2162
imp 2163 89
= 1704 5
imp 2165 89
all 2166
imp 2167 89
= 2160 5
imp 2169 89
all 2170
imp 2171 89
imp 2168 2172
imp 2164 2173
= 2062 17
imp 2175 89
all 2176
imp 2177 89
= 2062 5
imp 2179 89
all 2180
imp 2181 89
imp 108 2182
imp 2178 2183
all 2184
spec 125 364 937
spec 2185 563 2186
spec 2174 804 2187
spec 102 364 937
mp 2159 2188 2189
mp 1628 2190 937
mp 2155 937 2191
spec 2150 17 2192
spec 2116 5 2193
mp 1643 2194 937
mp 2101 2195 937
refl 17
law 2197
subst 2089 17 1867 2196 2198
subst 2088 1867 17 2199 2083
subst 1866 1868 1864 2087 2200
= 1329 1571
imp 2202 89
all 2203
imp 2204 89
+ 1576 364
= 1433 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
= 1624 1665
imp 2214 89
all 2215
imp 2216 89
+ 1671 512
= 1670 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2217 2223
imp 2224 89
= 7 1665
imp 2226 89
all 2227
imp 2228 89
+ 1671 5
= 1670 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2229 2235
imp 2236 89
imp 2237 1215
imp 2225 2238
= 169 1742
imp 2240 89
all 2241
imp 2242 89
+ 1748 17
= 1747 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
= 7 1742
imp 2252 89
all 2253
imp 2254 89
+ 1748 5
= 1747 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2255 2261
imp 2262 89
imp 2263 104
imp 2251 2264
all 2265
* 283 1747
s 2267
= 169 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 17
= 1822 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
= 7 2268
imp 2282 89
all 2283
imp 2284 89
+ 2273 5
= 1822 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2285 2291
imp 2292 89
imp 2293 104
imp 2281 2294
all 2295
all 2296
v n18
= 2298 462
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 460 2303
imp 2304 89
= 2298 617
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 616 2310
imp 2311 89
imp 2312 104
imp 2305 2313
all 2314
all 2315
all 2316
spec 630 1407 937
spec 2317 823 2318
spec 2297 563 2319
spec 2266 127 2320
spec 2239 25 2321
mp 2213 2322 937
mp 1584 2323 937
subst 1215 25 1864 2201 2324
intro 2325
mp 1599 937 937
intro 2327
intro 2328
mp 1601 937 2329
intro 2330
dne 2331
mp 1599 2326 2332
intro 2333
mp 1584 937 937
intro 2335
intro 2336
mp 1601 937 2337
intro 2338
dne 2339
mp 1584 2334 2340
intro 2341
mp 1602 2342 937
mp 1865 937 2343
intro 2344
gen 2345
mp 1604 1863 2346
intro 2347
dne 2348
mp 1568 937 2349
intro 2350
gen 2351
mp 1534 1566 2352
intro 2353
dne 2354
mp 1517 937 2355
intro 2356
gen 2357
mp 1483 1515 2358
intro 2359
dne 2360
intro 2361
intro 2362
gen 2363
gen 2364
intro 2365
intro 2366
gen 2367
mp 1176 1466 2368
mp 1054 1134 2369
intro 2370
intro 2371
intro 2372
intro 2373
intro 2374
gen 2375
gen 2376
gen 2377
gen 2378
gen 2379
gen 2380
gen 2381
gen 2382
mp 875 1043 2383
intro 2384
imp 363 268
imp 229 2386
all 2387
+ 364 17
+ 2389 1
= 2390 5
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2397 89
imp 229 2398
imp 2399 89
imp 2400 89
all 2401
+ 512 112
+ 2403 1
= 2404 5
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 271 2409
imp 2410 89
imp 2411 89
imp 229 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
spec 281 113 937
spec 2417 5 2418
* 563 5
s 2420
= 562 2421
imp 2422 89
all 2423
imp 2424 89
* 1 2421
+ 2426 127
= 17 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2425 2432
imp 2433 89
= 169 519
imp 2435 89
all 2436
imp 2437 89
* 168 690
s 2439
= 7 2440
imp 2441 89
all 2442
imp 2443 89
* 1 2440
+ 2445 5
= 804 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2444 2451
imp 2452 89
imp 2453 325
imp 2438 2454
all 2455
all 2456
imp 2457 89
imp 2434 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 699 650
imp 683 2467
all 2468
all 2469
imp 2470 89
all 2471
= 984 5
imp 2473 89
all 2474
imp 2475 89
imp 1047 268
imp 229 2477
all 2478
= 2151 5
imp 2480 89
all 2481
imp 2482 89
imp 2453 650
imp 2438 2484
all 2485
all 2486
imp 2487 89
all 2488
imp 2489 89
imp 2483 2490
imp 2479 2491
imp 229 2492
* 168 804
s 2494
= 7 2495
imp 2496 89
all 2497
imp 2498 89
* 1 2495
+ 2500 5
= 781 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2499 2506
imp 2507 89
imp 2508 650
imp 511 2509
all 2510
all 2511
imp 2512 89
all 2513
imp 2514 89
imp 2172 2515
imp 271 2516
imp 229 2517
all 2518
= 788 521
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 518 2524
imp 2525 89
imp 2526 650
imp 511 2527
all 2528
all 2529
imp 2530 89
all 2531
imp 2532 89
imp 2182 2533
imp 271 2534
imp 229 2535
all 2536
all 2537
spec 663 127 937
spec 2538 112 2539
spec 2519 17 2540
spec 2493 1 2541
mp 229 2542 937
mp 2388 2543 937
= 984 2389
imp 2545 89
all 2546
imp 2547 89
= 2151 2403
imp 2549 89
all 2550
imp 2551 89
imp 2408 2483
imp 2552 2553
= 2160 17
imp 2555 89
all 2556
imp 2557 89
imp 108 2172
imp 2558 2559
all 2560
spec 125 127 937
spec 2561 1659 2562
spec 2554 1 2563
= 1659 1659
spec 2546 5 937
refl 1659
law 2567
mp 2565 2566 2568
intro 2569
mp 2548 2564 2570
mp 2394 2571 937
mp 2476 2544 2572
* 1088 5
s 2574
= 1329 2575
imp 2576 89
all 2577
imp 2578 89
* 1 2575
+ 2580 364
= 17 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2579 2586
imp 2587 89
= 169 690
imp 2589 89
all 2590
imp 2591 89
imp 2508 325
imp 2592 2593
all 2594
all 2595
imp 2596 89
imp 2588 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
* 563 112
s 2606
= 562 2607
imp 2608 89
all 2609
imp 2610 89
* 1 2607
+ 2612 127
= 5 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2611 2618
imp 2619 89
= 7 381
imp 2621 89
all 2622
imp 2623 89
* 1 381
+ 2625 5
= 127 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2624 2631
imp 2632 89
= 112 2626
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2624 2638
imp 2639 89
imp 2633 2640
imp 2438 2641
all 2642
all 2643
imp 2644 89
imp 2620 2645
imp 2646 89
imp 2647 89
all 2648
imp 1047 416
imp 229 2650
all 2651
= 8 512
imp 2653 89
all 2654
imp 2655 89
imp 2656 497
imp 229 2657
all 2658
* 1088 127
s 2660
= 169 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 17
= 5 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
= 364 521
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 518 2679
imp 2680 89
imp 2681 535
imp 2592 2682
all 2683
all 2684
imp 2685 89
imp 2674 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 264 2691
imp 2659 2692
imp 493 2693
imp 264 368
imp 229 2695
all 2696
= 169 384
imp 2698 89
all 2699
imp 2700 89
+ 909 17
= 5 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
= 512 692
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 689 2714
imp 2715 89
= 112 692
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 689 2721
imp 2722 89
imp 2716 2723
imp 511 2724
all 2725
all 2726
imp 2727 89
imp 2709 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 363 2733
imp 2697 2734
imp 359 2735
all 2736
spec 551 1 937
spec 550 5 2738
spec 2737 112 2739
spec 2694 17 2740
mp 225 2741 937
mp 2652 2742 937
= 2404 17
imp 2744 89
all 2745
imp 2746 89
= 113 2403
imp 2748 89
all 2749
imp 2750 89
+ 519 127
= 128 2752
imp 2753 89
all 2754
imp 2755 89
+ 2752 1
= 2757 5
imp 2758 89
all 2759
imp 2760 89
imp 2761 635
imp 2756 2762
= 984 17
imp 2764 89
all 2765
imp 2766 89
imp 108 2476
imp 2767 2768
all 2769
spec 125 17 937
spec 2770 2389 2771
spec 2763 5 2772
+ 17 364
= 2774 2389
spec 2749 364 937
+ 1 112
= 113 2777
spec 15 17 937
spec 2778 364 2779
mp 2775 2776 2780
intro 2781
mp 2751 2773 2782
mp 2747 2783 937
mp 117 2743 2784
* 1662 5
s 2786
= 1624 2787
imp 2788 89
all 2789
imp 2790 89
* 1 2787
+ 2792 512
= 17 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2791 2798
imp 2799 89
= 169 804
imp 2801 89
all 2802
imp 2803 89
* 168 781
s 2805
= 7 2806
imp 2807 89
all 2808
imp 2809 89
* 1 2806
+ 2811 5
= 788 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2810 2817
imp 2818 89
imp 2819 325
imp 2804 2820
all 2821
all 2822
imp 2823 89
imp 2800 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
spec 2830 1 937
imp 2453 2640
imp 2438 2834
all 2835
all 2836
imp 2837 89
imp 2620 2838
imp 2839 89
spec 2600 17 937
mp 2620 937 937
= 665 690
imp 2843 89
all 2844
imp 2845 89
* 283 512
s 2847
= 7 2848
imp 2849 89
all 2850
imp 2851 89
* 1 2848
+ 2853 5
= 364 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
= 127 2854
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2852 2866
imp 2867 89
imp 2861 2868
imp 2846 2869
= 364 692
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 689 2875
imp 2876 89
imp 2716 2877
imp 2804 2878
all 2879
spec 2880 5 937
spec 2870 1 2881
mp 2438 2882 937
* 283 804
s 2884
= 7 2885
imp 2886 89
all 2887
imp 2888 89
* 1 2885
+ 2890 5
= 781 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2889 2896
imp 2897 89
imp 2898 2861
imp 2846 2899
imp 2819 2716
imp 2804 2901
all 2902
spec 2903 5 937
spec 2900 1 2904
mp 2438 2905 937
mp 2453 2906 937
mp 2633 2883 2907
intro 2908
intro 2909
gen 2910
gen 2911
mp 2837 2842 2912
intro 2913
mp 2840 2841 2914
intro 2915
mp 2602 2833 2916
intro 2917
intro 2918
mp 2644 937 937
intro 2920
intro 2921
mp 2646 937 2922
intro 2923
dne 2924
mp 2644 2919 2925
intro 2926
intro 2842
intro 2928
mp 2646 937 2929
intro 2930
dne 2931
mp 2620 2927 2932
intro 2933
mp 2647 2934 937
mp 2832 937 2935
intro 2936
gen 2937
mp 2649 2785 2938
intro 2939
dne 2940
mp 2605 937 2941
intro 2942
gen 2943
mp 2472 2573 2944
intro 2945
dne 2946
intro 2947
mp 2394 937 937
intro 2949
intro 2950
mp 2396 937 2951
intro 2952
dne 2953
mp 2394 2948 2954
intro 2955
mp 2388 937 937
intro 2957
intro 2958
mp 2396 937 2959
intro 2960
dne 2961
mp 2388 2956 2962
intro 2963
mp 2397 937 937
intro 2965
intro 2966
mp 2399 937 2967
intro 2968
dne 2969
mp 2397 2964 2970
intro 2971
mp 229 937 937
intro 2973
intro 2974
mp 2399 937 2975
intro 2976
dne 2977
mp 229 2972 2978
intro 2979
mp 2400 2980 937
mp 2466 937 2981
intro 2982
gen 2983
mp 2402 2419 2984
intro 2985
dne 2986
gen 2987
gen 2988
gen 2989
gen 2990
mp 716 2385 2991
intro 2992
= 169 127
imp 2994 89
all 2995
imp 2996 89
imp 699 2640
imp 2997 2998
all 2999
all 3000
imp 3001 89
all 3002
imp 3003 89
imp 264 3004
all 3005
= 25 17
imp 3007 89
all 3008
imp 3009 89
spec 3005 5 937
spec 92 5 937
mp 3010 3011 3012
intro 3013
= 169 561
imp 3015 89
all 3016
imp 3017 89
imp 3018 2998
all 3019
all 3020
imp 3021 89
all 3022
imp 3023 89
imp 423 3024
imp 3005 3025
all 3026
= 2 17
imp 3028 89
all 3029
imp 3030 89
= 169 0
imp 3032 89
all 3033
imp 3034 89
imp 3035 651
all 3036
all 3037
imp 3038 89
all 3039
imp 3040 89
imp 3031 3041
ind 3005
= 512 2626
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 2624 3048
imp 3049 89
= 0 318
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 307 3055
imp 3056 89
imp 3050 3057
imp 3035 3058
all 3059
all 3060
spec 3039 0 937
= 169 17
imp 3063 89
all 3064
imp 3065 89
spec 181 5 937
= 665 0
imp 3068 89
all 3069
imp 3070 89
= 665 5
imp 3072 89
all 3073
imp 3074 89
imp 97 3075
imp 3071 3076
= 562 17
imp 3078 89
all 3079
imp 3080 89
= 562 5
imp 3082 89
all 3083
imp 3084 89
imp 108 3085
imp 3081 3086
all 3087
spec 125 6 937
spec 3088 0 3089
spec 3077 5 3090
mp 3035 3091 937
spec 97 5 937
mp 3031 3092 3093
mp 3066 3067 3094
intro 3095
dne 3096
intro 3097
intro 3098
gen 3099
gen 3100
mp 3061 3062 3101
intro 3102
intro 3103
mp 3042 3043 3104
mp 264 937 937
= 169 563
imp 3107 89
all 3108
imp 3109 89
imp 2453 535
imp 3110 3111
all 3112
all 3113
imp 3114 89
all 3115
imp 3116 89
= 519 2854
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 2852 3122
imp 3123 89
imp 3124 89
all 3125
imp 699 89
all 3127
imp 3128 89
= 804 318
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 307 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
all 3139
spec 335 364 937
spec 3140 127 3141
spec 3129 5 3142
= 169 1088
imp 3144 89
all 3145
imp 3146 89
imp 2508 2723
imp 3147 3148
all 3149
all 3150
imp 3151 89
all 3152
imp 3153 89
= 169 763
imp 3155 89
all 3156
imp 3157 89
+ 768 17
= 5 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3158 3164
imp 3165 89
imp 2877 2723
imp 683 3167
all 3168
all 3169
imp 3170 89
imp 3166 3171
imp 3172 89
imp 3173 89
all 3174
= 216 364
imp 3176 89
all 3177
imp 3178 89
= 59 512
imp 3180 89
all 3181
imp 3182 89
imp 1047 3183
imp 229 3184
all 3185
= 169 1071
imp 3187 89
all 3188
imp 3189 89
+ 1076 17
= 5 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3190 3196
imp 3197 89
= 512 2446
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 2444 3203
imp 3204 89
= 112 2446
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 2444 3210
imp 3211 89
imp 3205 3212
imp 2438 3213
all 3214
all 3215
imp 3216 89
imp 3198 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 1047 3222
imp 3186 3223
imp 3179 3224
= 216 512
imp 3226 89
all 3227
imp 3228 89
= 59 519
imp 3230 89
all 3231
imp 3232 89
imp 264 3233
imp 229 3234
all 3235
= 5 897
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 895 3241
imp 3242 89
= 519 2501
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 2499 3248
imp 3249 89
= 112 2501
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 2499 3255
imp 3256 89
imp 3250 3257
imp 511 3258
all 3259
all 3260
imp 3261 89
imp 3243 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 2656 3267
imp 3236 3268
imp 3229 3269
all 3270
= 690 521
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 518 3276
imp 3277 89
imp 3278 535
imp 511 3279
all 3280
all 3281
imp 3282 89
imp 507 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 264 3288
imp 500 3289
imp 493 3290
all 3291
all 3292
spec 551 5 937
spec 3293 112 3294
spec 3271 17 3295
spec 3225 1 3296
mp 359 3297 937
= 8 519
imp 3299 89
all 3300
imp 3301 89
imp 3302 3183
imp 229 3303
spec 3304 1 937
mp 229 3305 937
= 128 512
imp 3307 89
all 3308
imp 3309 89
= 25 364
imp 3311 89
all 3312
imp 3313 89
imp 2476 108
imp 3314 3315
spec 125 1 937
spec 124 112 3317
spec 3316 364 3318
mp 363 3319 937
mp 3310 3320 937
mp 2656 3306 3321
intro 3322
intro 3323
gen 3324
mp 371 3298 3325
= 2160 127
imp 3327 89
all 3328
imp 3329 89
= 25 690
imp 3331 89
all 3332
imp 3333 89
imp 2182 108
imp 3334 3335
spec 124 512 3317
spec 3336 112 3337
= 7 748
imp 3339 89
all 3340
imp 3341 89
+ 753 5
= 690 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3342 3348
imp 3349 89
= 8 690
imp 3351 89
all 3352
imp 3353 89
imp 3350 3354
= 8 804
imp 3356 89
all 3357
imp 3358 89
imp 2453 3359
all 3360
= 781 318
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 307 3366
imp 3367 89
= 8 781
imp 3369 89
all 3370
imp 3371 89
imp 3368 3372
all 3373
all 3374
spec 556 512 937
spec 3375 364 3376
spec 3361 17 3377
spec 3355 1 3378
mp 3124 3379 937
mp 3302 3338 3380
mp 3330 3381 937
mp 363 3326 3382
= 169 1662
imp 3384 89
all 3385
imp 3386 89
imp 2819 3212
imp 3387 3388
all 3389
all 3390
imp 3391 89
all 3392
imp 3393 89
spec 3392 1 937
= 5 364
imp 3396 89
= 512 806
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 803 3402
imp 3403 89
= 127 806
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 803 3409
imp 3410 89
imp 3404 3411
imp 780 3412
= 364 2501
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 2499 3418
imp 3419 89
imp 3250 3420
imp 2592 3421
all 3422
spec 3423 5 937
spec 3413 1 3424
mp 683 3425 937
imp 1287 3404
imp 780 3427
imp 1549 3250
imp 2592 3429
all 3430
spec 3431 5 937
spec 3428 1 3432
mp 683 3433 937
mp 2508 3434 937
mp 2877 3426 3435
intro 3436
= 25 512
imp 3438 89
all 3439
imp 3440 89
imp 1214 89
imp 3442 3075
imp 121 3443
spec 210 5 937
spec 3444 364 3445
= 665 6
imp 3447 89
all 3448
imp 3449 89
imp 3450 121
spec 252 5 937
spec 3451 364 3452
mp 3147 3453 937
mp 3441 3446 3454
mp 3397 3455 937
mp 683 3437 3456
mp 2723 937 3457
intro 3458
* 6 690
s 3460
= 169 3461
imp 3462 89
all 3463
imp 3464 89
* 1 3461
+ 3466 17
= 127 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3465 3472
imp 3473 89
= 1 17
refl 5
law 3476
subst 3475 5 364 937 3477
= 7 1090
imp 3479 89
all 3480
imp 3481 89
+ 1095 5
= 781 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
* 1662 690
s 3491
= 7 3492
imp 3493 89
all 3494
imp 3495 89
* 1 3492
+ 3497 5
= 127 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
= 562 1090
imp 3506 89
all 3507
imp 3508 89
+ 1095 127
= 781 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3509 3515
imp 3516 89
* 1662 781
s 3518
= 1329 3519
imp 3520 89
all 3521
imp 3522 89
* 1 3519
+ 3524 364
= 788 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3523 3530
imp 3531 89
= 7 3519
imp 3533 89
all 3534
imp 3535 89
+ 3524 5
= 788 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3536 3542
imp 3543 89
= 127 1
imp 3544 3545
imp 3532 3546
* 1739 788
s 3548
= 169 3549
imp 3550 89
all 3551
imp 3552 89
* 1 3549
+ 3554 17
= 823 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3553 3560
imp 3561 89
= 7 3549
imp 3563 89
all 3564
imp 3565 89
+ 3554 5
= 823 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
imp 3574 104
imp 3562 3575
all 3576
spec 1432 364 1454
spec 3577 112 3578
spec 3547 1 3579
mp 3517 3580 937
mp 3490 3581 937
subst 3505 112 1 3582 937
intro 3583
* 6 781
s 3585
= 169 3586
imp 3587 89
all 3588
imp 3589 89
* 1 3586
+ 3591 17
= 788 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3590 3597
imp 3598 89
= 1 512
refl 364
law 3601
subst 3600 364 5 3478 3602
subst 3599 5 364 3603 937
mp 3490 3584 3604
subst 3474 364 5 3478 3605
mp 2723 937 3606
intro 3607
mp 3397 3459 3608
intro 3609
dne 3610
intro 3611
intro 3612
gen 3613
gen 3614
mp 3151 3395 3615
intro 3616
intro 3617
mp 3170 937 937
intro 3619
intro 3620
mp 3172 937 3621
intro 3622
dne 3623
mp 3170 3618 3624
intro 3625
mp 3166 937 937
intro 3627
intro 3628
mp 3172 937 3629
intro 3630
dne 3631
mp 3166 3626 3632
intro 3633
mp 3173 3634 937
mp 3394 937 3635
intro 3636
gen 3637
mp 3175 3383 3638
intro 3639
dne 3640
mp 3154 937 3641
intro 3642
gen 3643
mp 3126 3143 3644
intro 3645
dne 3646
mp 3117 937 3647
intro 3648
gen 3649
mp 3003 3106 3650
intro 3651
dne 3652
intro 3653
= 25 168
imp 3655 89
all 3656
imp 3657 89
imp 186 108
imp 3658 3659
spec 124 193 3317
spec 3660 17 3661
spec 102 1 937
mp 102 3662 3663
mp 423 3664 937
mp 264 3654 3665
intro 3666
intro 3667
gen 3668
mp 3027 3105 3669
mp 3006 3014 3670
intro 3671
intro 3672
intro 3673
gen 3674
gen 3675
gen 3676
gen 3677
mp 664 2993 3678
intro 3679
+ 470 5
= 3681 364
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 616 3686
imp 3687 89
+ 470 17
= 3689 364
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 460 3694
imp 3695 89
= 665 763
imp 3697 89
all 3698
imp 3699 89
* 763 1
+ 3701 112
= 3702 512
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
+ 3701 5
= 3710 512
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 767 3715
imp 3716 89
imp 3717 1214
imp 3709 3718
* 1071 1
+ 3720 17
= 3721 519
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3190 3726
imp 3727 89
+ 3720 5
= 3729 519
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 1075 3734
imp 3735 89
imp 3736 104
imp 3728 3737
all 3738
= 587 690
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 586 3744
imp 3745 89
= 289 690
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 287 3751
imp 3752 89
imp 3753 104
imp 3746 3754
all 3755
all 3756
spec 606 127 937
spec 3757 302 3758
spec 3739 5 3759
spec 3719 1 3760
imp 776 3717
* 514 1
+ 3763 5
= 3764 519
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 518 3769
imp 3770 89
imp 528 3771
all 3772
= 690 318
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 307 3778
imp 3779 89
= 309 690
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 307 3785
imp 3786 89
imp 3780 3787
all 3788
all 3789
spec 611 127 937
spec 3790 112 3791
spec 3773 17 3792
spec 3762 5 3793
mp 469 3794 937
mp 3696 3761 3795
spec 3762 1 3793
mp 624 3797 937
mp 3688 3796 3798
intro 3799
intro 3800
gen 3801
gen 3802
gen 3803
gen 3804
gen 3805
mp 631 3680 3806
intro 3807
mp 307 937 937
intro 3809
intro 3810
mp 324 937 3811
intro 3812
dne 3813
mp 307 937 3814
mp 322 937 937
intro 3816
intro 3817
mp 324 937 3818
intro 3819
dne 3820
spec 3691 1 937
* 428 5
+ 3823 17
= 3824 1
= 1 364
refl 127
law 3827
subst 3826 127 318 937 3828
= 3824 42
= 470 461
spec 66 303 937
spec 3831 1 3832
refl 309
law 3834
subst 3830 308 317 3833 3835
subst 3825 318 127 3829 3836
mp 310 3822 3837
intro 3838
mp 3693 937 3839
intro 3840
gen 3841
mp 321 3821 3842
intro 3843
dne 3844
mp 313 3815 3845
intro 3846
intro 3847
gen 3848
gen 3849
gen 3850
gen 3851
mp 612 3808 3852
intro 3853
imp 573 89
all 3855
= 112 17
+ 568 17
= 569 3858
+ 1 127
= 3860 2777
= 127 112
imp 3861 3862
+ 1 364
= 3864 13
= 364 5
imp 3865 3866
all 3867
spec 46 112 937
spec 3868 17 3869
spec 3863 568 3870
* 563 17
+ 3872 127
= 3873 1
= 512 1
* 563 1
+ 3876 112
+ 3872 112
= 3877 3878
imp 264 1214
imp 121 3880
spec 214 5 937
spec 3881 1 3882
= 665 563
imp 3884 89
all 3885
imp 3886 89
= 562 1088
imp 3888 89
all 3889
imp 3890 89
+ 2420 112
= 3892 512
+ 3876 127
= 3894 512
imp 3895 204
imp 3893 3896
imp 3891 3897
= 1329 1662
imp 3899 89
all 3900
imp 3901 89
+ 2574 127
= 3903 519
* 1088 1
+ 3905 364
= 3906 519
imp 3907 204
imp 3904 3908
imp 3902 3909
all 3910
= 1624 1739
imp 3912 89
all 3913
imp 3914 89
+ 2786 364
= 3916 690
* 1662 1
+ 3918 17
= 3919 690
imp 3920 204
imp 3917 3921
imp 3915 3922
all 3923
all 3924
s 804
= 562 3926
imp 3927 89
all 3928
imp 3929 89
* 1739 5
+ 3931 112
= 3932 804
* 1739 1
+ 3934 17
= 3935 804
imp 3936 204
imp 3933 3937
imp 3930 3938
all 3939
all 3940
all 3941
= 569 781
= 572 781
imp 3944 204
imp 3943 3945
imp 567 3946
all 3947
all 3948
all 3949
all 3950
spec 581 364 937
spec 3951 127 3952
spec 3942 17 3953
spec 3925 112 3954
spec 3911 1 3955
spec 3898 5 3956
mp 3887 3957 937
mp 573 3958 937
mp 570 3959 937
mp 108 3883 3960
= 1329 1088
imp 3962 89
all 3963
imp 3964 89
= 3873 512
= 3877 512
imp 3967 264
imp 3966 3968
imp 3965 3969
= 1624 1662
imp 3971 89
all 3972
imp 3973 89
+ 2574 364
= 3975 519
+ 3905 127
= 3977 519
imp 3978 204
imp 3976 3979
imp 3974 3980
all 3981
= 1704 1739
imp 3983 89
all 3984
imp 3985 89
+ 2786 512
= 3987 690
imp 3988 3921
imp 3986 3989
all 3990
all 3991
spec 3942 112 3953
spec 3992 17 3993
spec 3982 5 3994
spec 3970 1 3995
mp 567 3996 937
mp 570 3997 937
mp 573 3998 937
mp 204 3961 3999
subst 3475 5 1 4000 3477
subst 1219 1 5 4001 1319
refl 3858
law 4003
subst 3879 5 1 4002 4004
= 1 3892
refl 572
law 4007
subst 4006 572 364 937 4008
subst 3875 572 3858 4005 4009
subst 3874 364 3858 4010 937
mp 3859 3871 4011
mp 3857 937 4012
intro 4013
gen 4014
mp 3856 937 4015
intro 4016
dne 4017
mp 37 937 4018
intro 4019
gen 4020
mp 590 937 4021
intro 4022
dne 4023
intro 4024
mp 598 937 937
intro 4026
intro 4027
mp 600 937 4028
intro 4029
dne 4030
mp 598 4025 4031
intro 4032
mp 287 937 937
intro 4034
intro 4035
mp 600 937 4036
intro 4037
dne 4038
mp 287 4033 4039
intro 4040
mp 601 4041 937
intro 4042
mp 591 937 937
intro 4044
intro 4045
mp 593 937 4046
intro 4047
dne 4048
mp 591 4043 4049
intro 4050
mp 586 937 937
intro 4052
intro 4053
mp 593 937 4054
intro 4055
dne 4056
mp 586 4051 4057
intro 4058
mp 594 4059 937
intro 4060
intro 4061
gen 4062
gen 4063
gen 4064
gen 4065
mp 607 3854 4066
intro 4067
s 3873
+ 4069 1
= 4070 3873
imp 4071 89
all 4072
imp 4073 89
spec 181 569 937
+ 3892 1
= 4076 3873
imp 4077 89
all 4078
imp 4079 89
= 4070 3892
imp 4081 89
all 4082
imp 4083 89
* 1088 112
+ 4085 364
s 4086
+ 4087 1
* 1088 17
+ 4089 127
= 4088 4090
imp 4091 89
all 4092
imp 4093 89
+ 4090 1
= 4095 5
imp 4096 89
all 4097
imp 4098 89
= 4088 5
imp 4100 89
all 4101
imp 4102 89
imp 4099 4103
imp 4094 4104
* 1662 127
+ 4106 512
s 4107
+ 4108 1
= 4109 17
imp 4110 89
all 4111
imp 4112 89
= 4109 5
imp 4114 89
all 4115
imp 4116 89
imp 108 4117
imp 4113 4118
all 4119
s 569
spec 125 4121 937
spec 4120 572 4122
spec 4105 569 4123
+ 3872 563
+ 4125 1
= 4126 3892
imp 4127 89
all 4128
imp 4129 89
= 4070 4125
imp 4131 89
all 4132
imp 4133 89
+ 4085 1088
= 4088 4135
imp 4136 89
all 4137
imp 4138 89
+ 4135 1
= 4140 5
imp 4141 89
all 4142
imp 4143 89
imp 4144 4103
imp 4139 4145
+ 568 561
spec 4120 4147 4122
spec 4146 572 4148
+ 3872 561
+ 4150 1
= 4151 4125
imp 4152 89
all 4153
imp 4154 89
= 4070 4150
imp 4156 89
all 4157
imp 4158 89
+ 4085 563
= 4088 4160
imp 4161 89
all 4162
imp 4163 89
+ 4160 1
= 4165 5
imp 4166 89
all 4167
imp 4168 89
imp 4169 4103
imp 4164 4170
+ 568 283
spec 4120 4172 4122
spec 4171 4147 4173
= 4121 4172
= 4069 1
imp 4176 4103
spec 110 4121 937
spec 4177 4172 4178
= 1 4150
addS 568 112
law 4181
refl 4172
law 4183
subst 4180 4172 4121 4182 4184
mp 4175 4179 4185
mp 4159 4174 4186
+ 3872 1
= 4188 3872
imp 4189 89
all 4190
imp 4191 89
+ 4085 1
= 4193 4085
imp 4194 89
all 4195
imp 4196 89
= 1329 5
imp 4198 89
all 4199
imp 4200 89
+ 4085 5
= 4165 4202
imp 4203 89
all 4204
imp 4205 89
imp 4201 4206
imp 4197 4207
+ 4106 1
= 4209 4106
imp 4210 89
all 4211
imp 4212 89
+ 4106 17
+ 4214 1
+ 4106 5
= 4215 4216
imp 4217 89
all 4218
imp 4219 89
imp 108 4220
imp 4213 4221
all 4222
* 1739 364
+ 4224 1
= 4225 112
imp 4226 89
all 4227
imp 4228 89
+ 4224 17
+ 4230 1
= 4231 135
imp 4232 89
all 4233
imp 4234 89
imp 108 4235
imp 4229 4236
all 4237
all 4238
spec 144 568 937
spec 4239 568 4240
spec 4223 283 4241
spec 4208 561 4242
spec 92 568 937
mp 4192 4243 4244
mp 567 4245 937
mp 4155 4187 4246
mp 4134 4149 4247
+ 2420 1
= 4249 3892
imp 4250 89
all 4251
imp 4252 89
= 4126 2420
imp 4254 89
all 4255
imp 4256 89
= 4140 4089
imp 4258 89
all 4259
imp 4260 89
+ 4089 1
= 4262 5
imp 4263 89
all 4264
imp 4265 89
imp 4266 4144
imp 4261 4267
+ 4106 1662
+ 4269 1
= 4270 17
imp 4271 89
all 4272
imp 4273 89
= 4270 5
imp 4275 89
all 4276
imp 4277 89
imp 108 4278
imp 4274 4279
all 4280
spec 125 4147 937
spec 4281 571 4282
spec 4268 572 4283
* 563 168
+ 4285 1
= 4286 2420
imp 4287 89
all 4288
imp 4289 89
= 4126 4285
imp 4291 89
all 4292
imp 4293 89
* 1088 283
= 4140 4295
imp 4296 89
all 4297
imp 4298 89
+ 4295 1
= 4300 5
imp 4301 89
all 4302
imp 4303 89
imp 4304 4144
imp 4299 4305
* 561 6
spec 4281 4307 4282
spec 4306 571 4308
= 4147 4307
= 4125 1
imp 4311 4144
spec 110 4147 937
spec 4312 4307 4313
= 1 4285
mulS 561 5
law 4316
refl 4307
law 4318
subst 4315 4307 4147 4317 4319
mp 4310 4314 4320
mp 4294 4309 4321
= 1329 563
imp 4323 89
all 4324
imp 4325 89
= 1624 1088
imp 4327 89
all 4328
imp 4329 89
= 4300 2574
imp 4331 89
all 4332
imp 4333 89
imp 3075 4334
imp 4330 4335
= 1704 1662
imp 4337 89
all 4338
imp 4339 89
* 1662 17
+ 4341 1
= 4342 2786
imp 4343 89
all 4344
imp 4345 89
imp 108 4346
imp 4340 4347
all 4348
+ 1739 1
= 4350 112
imp 4351 89
all 4352
imp 4353 89
* 1739 17
+ 4355 1
= 4356 148
imp 4357 89
all 4358
imp 4359 89
imp 108 4360
imp 4354 4361
all 4362
all 4363
spec 157 561 937
spec 4364 561 4365
spec 4349 6 4366
spec 4336 1 4367
spec 92 561 937
mp 4326 4368 4369
mp 186 4370 937
mp 4290 4322 4371
mp 4257 4284 4372
= 572 572
spec 4251 17 937
mp 4374 4375 4008
intro 4376
mp 4253 4373 4377
mp 4130 4248 4378
mp 4084 4124 4379
= 572 569
= 3892 1
imp 4382 4099
spec 110 572 937
spec 4383 569 4384
= 1 3873
refl 569
law 4387
subst 4386 569 364 937 4388
subst 4382 364 569 4389 937
mp 4381 4385 4390
mp 4080 4380 4391
mp 4074 4075 4392
intro 4393
imp 204 89
spec 559 1 937
spec 558 5 4396
mp 4395 4397 937
mp 186 4394 4398
intro 4399
dne 4400
intro 4401
intro 4402
intro 4403
gen 4404
gen 4405
gen 4406
gen 4407
gen 4408
gen 4409
mp 582 4068 4410
intro 4411
imp 1219 89
spec 210 1 937
spec 209 5 4414
imp 272 264
spec 206 5 937
spec 4416 1 4417
mp 200 4418 937
mp 204 4415 4419
imp 1214 121
spec 110 5 937
spec 4421 1 4422
subst 1219 1 5 937 1319
mp 104 4423 4424
mp 108 937 4425
intro 4426
mp 4413 4420 4427
intro 4428
gen 4429
gen 4430
mp 560 4412 4431
intro 4432
+ 5 317
= 4434 127
spec 3312 317 937
* 5 428
+ 17 4437
= 4438 1
spec 2041 317 2042
subst 4439 318 127 3829 4440
mp 4435 4436 4441
intro 4442
mp 3314 937 4443
intro 4444
gen 4445
mp 321 3821 4446
intro 4447
dne 4448
intro 4449
gen 4450
gen 4451
gen 4452
gen 4453
mp 557 4433 4454
intro 4455
= 7 127
imp 4457 89
all 4458
imp 4459 89
* 6 364
s 4461
* 4462 1
* 763 17
s 4464
= 4463 4465
imp 4466 89
all 4467
imp 4468 89
imp 4460 4469
all 4470
imp 4471 89
all 4472
imp 204 368
imp 229 4474
all 4475
* 6 512
s 4477
* 4478 1
* 2848 17
s 4480
= 4479 4481
imp 4482 89
all 4483
imp 4484 89
imp 423 4485
all 4486
imp 4487 89
all 4488
imp 4489 89
imp 4476 4490
imp 359 4491
spec 442 17 937
spec 4492 5 4493
mp 493 4494 937
mp 500 4495 937
+ 768 112
= 5 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 3700 4502
imp 4503 89
imp 699 2723
imp 683 4505
all 4506
all 4507
imp 4508 89
imp 4504 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
s 3823
* 427 364
+ 4516 17
* 4515 4517
+ 364 4518
= 4519 462
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 460 4524
imp 4525 89
* 1071 112
s 4527
* 1070 519
+ 4529 127
* 4528 4530
+ 519 4531
= 4532 521
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 518 4537
imp 4538 89
imp 528 4539
imp 511 4540
all 4541
all 4542
imp 4543 89
imp 4526 4544
imp 4545 89
s 308
* 302 127
+ 4548 5
* 4547 4549
+ 127 4550
spec 4512 4551 937
= 25 427
imp 4553 89
all 4554
imp 4555 89
imp 121 3450
spec 175 5 937
spec 4557 302 4558
= 128 427
imp 4560 89
all 4561
imp 4562 89
= 25 127
imp 4564 89
all 4565
imp 4566 89
= 113 364
imp 4568 89
all 4569
imp 4570 89
imp 2476 121
imp 4571 4572
= 128 17
imp 4574 89
all 4575
imp 4576 89
imp 108 635
imp 4577 4578
all 4579
spec 125 5 937
spec 4580 112 4581
spec 4573 302 4582
mp 4567 4583 937
* 51 127
+ 4585 1
= 4586 427
imp 4587 89
all 4588
imp 4589 89
= 128 4585
imp 4591 89
all 4592
imp 4593 89
= 984 732
imp 4595 89
all 4596
imp 4597 89
+ 732 1
= 4599 5
imp 4600 89
all 4601
imp 4602 89
imp 4603 2476
imp 4598 4604
= 2151 17
imp 4606 89
all 4607
imp 4608 89
imp 108 2483
imp 4609 4610
all 4611
* 51 112
spec 125 112 937
spec 4612 4613 4614
spec 4605 302 4615
= 112 4613
imp 3545 2476
spec 110 112 937
spec 4618 4613 4619
= 1 4585
spec 56 112 937
refl 4613
law 4623
subst 4621 4613 112 4622 4624
mp 4617 4620 4625
mp 4594 4616 4626
= 216 283
imp 4628 89
all 4629
imp 4630 89
= 216 561
imp 4632 89
all 4633
imp 4634 89
= 4599 568
imp 4636 89
all 4637
imp 4638 89
imp 2476 4639
imp 4635 4640
= 216 563
imp 4642 89
all 4643
imp 4644 89
* 51 17
+ 4646 1
= 4647 2420
imp 4648 89
all 4649
imp 4650 89
imp 108 4651
imp 4645 4652
all 4653
= 4647 148
imp 4655 89
all 4656
imp 4657 89
imp 108 4658
imp 493 4659
all 4660
all 4661
spec 157 51 937
spec 4662 168 4663
spec 4654 112 4664
spec 4641 112 4665
spec 220 17 937
mp 4631 4666 4667
mp 1126 4668 1128
mp 4590 4627 4669
mp 4563 4584 4670
mp 4556 4559 4671
mp 460 937 4672
* 1 4549
+ 4674 127
* 4675 303
+ 4676 5
= 4551 4677
spec 4521 4675 937
s 470
* 4680 4517
+ 364 4681
* 1 4517
+ 4683 364
* 4684 428
+ 4685 17
= 4682 4686
s 3701
* 762 512
+ 4689 5
* 4688 4690
+ 512 4691
* 1 4690
+ 4693 512
* 4694 763
+ 4695 5
= 4692 4696
all 4697
s 3720
* 1070 17
+ 4700 5
* 4699 4701
+ 17 4702
* 1 4701
+ 4704 17
* 4705 1071
+ 4706 5
= 4703 4707
all 4708
all 4709
spec 455 302 937
spec 4710 127 4711
spec 4698 5 4712
spec 4687 1 4713
mp 4678 4679 4714
intro 4715
mp 4523 4673 4716
intro 4717
mp 4526 937 4718
= 3763 4531
imp 4720 89
all 4721
imp 4722 89
* 891 1
= 4724 5
imp 4725 89
all 4726
imp 4727 89
= 1867 897
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 895 4733
imp 4734 89
imp 4728 4735
imp 904 4736
+ 4689 112
* 4465 4738
= 169 952
imp 4740 89
all 4741
imp 4742 89
+ 957 17
= 804 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
* 952 1
= 4752 5
imp 4753 89
all 4754
imp 4755 89
= 2064 4744
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4743 4761
imp 4762 89
imp 4756 4763
imp 4751 4764
all 4765
= 169 2885
imp 4767 89
all 4768
imp 4769 89
+ 2890 17
= 781 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4770 4776
imp 4777 89
* 2885 1
= 4779 5
imp 4780 89
all 4781
imp 4782 89
+ 781 5
= 4784 4771
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4770 4789
imp 4790 89
imp 4783 4791
imp 4778 4792
all 4793
all 4794
= 788 462
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 460 4800
imp 4801 89
+ 788 5
= 4803 462
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 460 4808
imp 4809 89
imp 474 4810
imp 4802 4811
all 4812
all 4813
all 4814
spec 488 512 937
spec 4815 364 4816
spec 4795 5 4817
spec 4766 1 4818
spec 4737 4739 4819
mp 528 4820 937
= 3763 4528
imp 4822 89
all 4823
imp 4824 89
* 1105 127
s 4826
= 4724 4827
imp 4828 89
all 4829
imp 4830 89
* 4827 5
= 4724 4832
imp 4833 89
all 4834
imp 4835 89
imp 4831 4836
= 4752 17
imp 4838 89
all 4839
imp 4840 89
= 4752 69
imp 4842 89
all 4843
imp 4844 89
imp 4841 4845
all 4846
spec 249 4462 937
spec 4847 4465 4848
spec 4837 4738 4849
= 7 512
imp 4851 89
all 4852
imp 4853 89
* 6 519
s 4855
* 4856 1
= 4857 4827
imp 4858 89
all 4859
imp 4860 89
imp 4854 4861
spec 4862 5 937
mp 511 4863 937
mp 4825 4850 4864
mp 4723 4821 4865
intro 4866
intro 4867
gen 4868
gen 4869
mp 4543 4719 4870
intro 4871
mp 4546 4552 4872
intro 4873
mp 4514 937 4874
intro 4875
gen 4876
mp 4473 4496 4877
intro 4878
dne 4879
intro 4880
intro 4881
intro 4882
gen 4883
gen 4884
gen 4885
gen 4886
mp 552 4456 4887
intro 4888
mp 460 937 937
intro 4890
intro 4891
mp 468 937 4892
intro 4893
dne 4894
mp 460 937 4895
mp 466 937 937
intro 4897
intro 4898
mp 468 937 4899
intro 4900
dne 4901
+ 512 17
= 4903 4497
imp 4904 89
all 4905
imp 4906 89
= 3701 17
imp 4908 89
all 4909
+ 519 112
+ 1076 127
= 4911 4912
imp 4913 89
all 4914
imp 4915 89
* 8 763
+ 4917 112
= 4903 4918
spec 4914 8 937
* 18 1071
+ 4921 127
= 2777 4922
* 5 763
+ 4924 112
= 1 519
refl 512
law 4927
subst 4926 512 4925 937 4928
* 17 1071
+ 4930 127
+ 4931 1
= 4932 4922
* 1071 5
= 1 4934
refl 3701
law 4936
subst 4935 3701 17 937 4937
subst 2089 17 3701 4938 2198
+ 4931 4934
= 4940 1
* 127 364
* 1 4942
* 1 364
* 5 4942
* 5 364
+ 4946 112
+ 4945 4947
+ 5 4948
+ 4944 4949
+ 4943 4950
+ 1 4951
= 1 4922
= 4922 1
+ 4945 4946
+ 5 4955
+ 4944 4956
+ 4943 4957
+ 1 4958
+ 4959 112
* 364 512
* 5 4961
* 5 512
* 17 4961
* 17 512
+ 4964 4965
+ 17 4966
+ 4963 4967
+ 4962 4968
+ 5 4969
+ 4970 127
= 4971 1
+ 4958 112
+ 1 4973
+ 4969 127
+ 5 4975
= 4976 8
= 4975 1
+ 4957 112
+ 4943 4979
+ 4968 127
+ 4962 4981
+ 4962 1
= 4982 4983
= 4981 1
+ 4956 112
+ 4944 4986
+ 4967 127
+ 4963 4988
+ 4963 1
= 4989 4990
= 4988 1
+ 4955 112
+ 5 4993
+ 4966 127
+ 17 4995
= 4996 25
+ 4966 1
+ 4965 1
+ 4964 4999
= 4998 5000
* 512 519
* 112 5002
+ 5003 5
+ 5004 1
+ 5003 8
= 5005 5006
all 5007
spec 23 4945 937
spec 5008 4946 5009
spec 5001 112 5010
refl 4994
law 5012
subst 4997 4993 4948 5011 5013
+ 4967 1
+ 17 4998
= 5015 5016
spec 2075 4955 2076
spec 5017 112 5018
subst 4992 4994 4949 5014 5019
refl 4987
law 5021
subst 4991 4986 4949 5020 5022
+ 4968 1
+ 4963 5015
= 5024 5025
* 17 519
+ 5027 5
+ 5028 1
+ 5027 8
= 5029 5030
all 5031
spec 23 4944 937
spec 5032 4956 5033
spec 5026 112 5034
subst 4985 4987 4950 5023 5035
refl 4980
law 5037
subst 4984 4979 4950 5036 5038
+ 4969 1
+ 4962 5024
= 5040 5041
* 17 5002
+ 5043 5
+ 5044 1
+ 5043 8
= 5045 5046
all 5047
spec 23 4943 937
spec 5048 4957 5049
spec 5042 112 5050
subst 4978 4980 4951 5039 5051
refl 4974
law 5053
subst 4977 4973 4951 5052 5054
+ 4970 1
+ 5 5040
= 5056 5057
spec 23 1 937
spec 22 4958 5059
spec 5058 112 5060
subst 4972 4974 4952 5055 5061
= 4922 3860
= 4921 1
+ 4942 364
+ 51 5065
* 13 5066
+ 4961 512
+ 51 5068
* 2015 5069
= 5070 1
+ 4943 4944
+ 1 5072
+ 5073 4956
+ 4962 4963
+ 5 5075
+ 5076 4967
= 5077 1
+ 5072 4956
+ 1 5079
+ 5075 4967
+ 5 5081
= 5082 8
+ 5075 1
+ 4962 4990
= 5084 5085
spec 5048 4944 5049
spec 5086 4956 5087
refl 5080
law 5089
subst 5083 5079 4958 5088 5090
+ 5076 1
+ 5 5084
= 5092 5093
spec 22 5072 5059
spec 5094 4956 5095
subst 5078 5080 4959 5091 5096
* 1 5066
* 5 5066
+ 5098 5099
* 5 5069
* 17 5069
+ 5101 5102
= 5103 1
+ 5073 5099
+ 5076 5102
= 5106 5092
= 5102 1
* 5 51
* 5 5065
+ 5109 5110
* 17 51
* 17 5068
+ 5112 5113
= 5114 1
+ 5 5110
+ 17 5113
= 5117 25
+ 4961 1
* 17 5119
+ 4964 70
= 5120 5121
* 112 8
+ 148 238
= 5123 5124
all 5125
spec 74 5 937
spec 5126 4942 5127
spec 5122 364 5128
refl 5116
law 5130
subst 5118 5110 4955 5129 5131
+ 1 5113
= 5114 5133
spec 53 5 937
refl 5111
law 5136
subst 5134 5109 5 5135 5137
subst 5115 5116 4956 5132 5138
* 17 216
+ 5112 70
= 5140 5141
spec 5126 51 5127
spec 5142 5065 5143
subst 5108 5111 4956 5139 5144
refl 5105
law 5146
subst 5107 5099 4956 5145 5147
+ 1 5102
= 5103 5149
= 5101 1
* 1 5065
+ 52 5152
* 5 5068
+ 5109 5154
= 5155 1
+ 1 5152
+ 5 5154
= 5158 8
* 5 5119
+ 4962 59
= 5160 5161
spec 74 1 937
spec 73 4942 5163
spec 5162 364 5164
refl 5157
law 5166
subst 5159 5152 5072 5165 5167
+ 1 5154
= 5155 5169
spec 53 1 937
refl 5153
law 5172
subst 5170 52 1 5171 5173
subst 5156 5157 5073 5168 5174
* 5 216
+ 5109 59
= 5176 5177
spec 73 51 5163
spec 5178 5065 5179
subst 5151 5153 5073 5175 5180
refl 5100
law 5182
subst 5150 5098 5073 5181 5183
subst 5104 5105 5074 5148 5184
* 2015 1
+ 59 70
= 5186 5187
spec 80 1 937
spec 79 5 5189
spec 5188 5066 5190
subst 5071 5100 5074 5185 5191
subst 5071 5074 4959 5097 5192
* 13 763
* 2015 1071
= 5195 5186
= 1071 1
+ 5065 51
+ 5068 51
= 5199 1
+ 51 364
+ 4942 5201
+ 4961 216
+ 51 5119
= 5203 5204
+ 5002 8
+ 5002 1
+ 5 5207
= 5206 5208
all 5209
spec 34 4942 937
spec 5210 51 5211
spec 5205 364 5212
+ 364 51
+ 4942 5214
+ 512 51
+ 4961 5216
= 5217 5119
+ 1 512
= 2151 5219
spec 15 364 937
spec 5220 51 5221
refl 5215
law 5223
subst 5218 5214 5201 5222 5224
+ 5068 1
+ 4961 2151
= 5226 5227
+ 5002 5
+ 5229 1
= 5230 5206
all 5231
spec 23 4942 937
spec 5232 364 5233
spec 5228 51 5234
subst 5200 5215 5202 5225 5235
subst 5200 5202 5066 5213 5236
s 5065
= 1 5199
+ 5065 0
s 5240
+ 5068 0
s 5242
= 5243 193
add0 5065
law 5245
refl 5241
law 5247
subst 5244 5240 5065 5246 5248
addS 5065 0
law 5250
subst 5200 5241 5238 5249 5251
refl 5198
law 5253
subst 5239 5198 5238 5252 5254
= 1071 193
= 1070 1
+ 51 127
* 5258 364
* 5201 512
= 5260 1
+ 364 4942
spec 5220 4942 5221
+ 732 4942
* 51 512
+ 5265 4961
+ 1 4961
= 5266 5267
spec 56 364 937
refl 5264
law 5270
subst 5268 732 364 5269 5271
* 5201 1
* 364 1
+ 55 5274
= 5273 5275
+ 51 5
* 5277 1
+ 55 59
= 5278 5279
all 5280
spec 80 51 937
spec 5281 127 5282
spec 5276 364 5283
subst 5261 5264 5262 5272 5284
subst 5261 5262 5065 5263 5285
* 1 512
= 1070 5287
= 563 1
+ 127 51
= 984 3864
spec 15 127 937
spec 5291 51 5292
= 1 5214
= 5214 1
s 1216
s 1217
= 5297 193
refl 5296
law 5299
subst 5298 1216 127 1326 5300
addS 127 0
law 5302
subst 5295 5296 561 5301 5303
refl 5290
law 5305
subst 5294 5290 561 5304 5306
subst 5289 5290 5258 5293 5307
refl 762
law 5309
subst 5288 561 5258 5308 5310
subst 5257 5259 5065 5286 5311
refl 763
law 5313
subst 5256 762 5065 5312 5314
subst 5197 5238 5198 5255 5315
subst 5197 5198 5066 5237 5316
refl 5194
law 5318
subst 5196 763 5066 5317 5319
= 4921 1076
refl 4917
law 5322
subst 5321 8 13 2043 5323
subst 5064 5194 5067 5320 5324
subst 5064 5067 4959 5193 5325
refl 4918
law 5327
subst 5063 4917 4959 5326 5328
subst 4954 4960 4952 5062 5329
subst 4953 4918 4952 5330 5328
+ 4949 5073
+ 4965 127
+ 4964 5333
+ 17 5334
+ 5335 5076
= 5336 1
+ 4944 4948
+ 4943 5338
+ 1 5339
+ 5 5340
+ 4963 5334
+ 4962 5342
+ 5 5343
+ 17 5344
= 5345 1
+ 5 5339
+ 1 5347
+ 17 5343
+ 5 5349
= 5350 8
= 5349 1
+ 5 5338
+ 4943 5353
+ 17 5342
+ 4962 5355
= 5356 4983
+ 17 4990
+ 4963 25
= 5358 5359
spec 2058 4944 2059
spec 5360 4948 5361
refl 5354
law 5363
subst 5357 5353 4950 5362 5364
+ 17 4983
+ 4962 25
= 5366 5367
spec 2058 4943 2059
spec 5368 5338 5369
subst 5352 5354 4951 5365 5370
refl 5348
law 5372
subst 5351 5347 4951 5371 5373
spec 32 5339 2060
subst 5346 5348 4952 5374 5375
+ 4948 5073
+ 5 5377
+ 5334 5076
+ 17 5379
= 5380 25
= 5379 1
+ 4944 4947
+ 4943 5383
+ 1 5384
+ 4945 5385
+ 4963 5333
+ 4962 5387
+ 5 5388
+ 4964 5389
= 5390 1
+ 4945 5384
+ 1 5392
+ 4964 5388
+ 5 5394
= 5395 8
= 5394 1
+ 4945 5383
+ 4943 5398
+ 4964 5387
+ 4962 5400
= 5401 4983
+ 4964 4990
+ 4964 1
+ 4963 5404
= 5403 5405
+ 5003 1
+ 5 5407
= 5006 5408
all 5409
spec 34 4945 937
spec 5410 4944 5411
spec 5406 4947 5412
refl 5399
law 5414
subst 5402 5398 5338 5413 5415
+ 4964 4983
+ 4962 5404
= 5417 5418
spec 5410 4943 5411
spec 5419 5383 5420
subst 5397 5399 5339 5416 5421
refl 5393
law 5423
subst 5396 5392 5339 5422 5424
+ 4964 8
+ 5 5404
= 5426 5427
spec 5410 1 5411
spec 5428 5384 5429
subst 5391 5393 5340 5425 5430
+ 4947 5073
+ 4945 5432
+ 5333 5076
+ 4964 5434
= 5435 5404
= 5434 1
+ 4944 112
+ 4943 5438
+ 1 5439
+ 4946 5440
+ 4963 127
+ 4962 5442
+ 5 5443
+ 4965 5444
= 5445 1
+ 4946 5439
+ 1 5447
+ 4965 5443
+ 5 5449
= 5450 8
= 5449 1
+ 4946 5438
+ 4943 5453
+ 4965 5442
+ 4962 5455
= 5456 4983
+ 4965 4990
+ 4963 4999
= 5458 5459
* 112 519
+ 5461 8
+ 5461 1
+ 5 5463
= 5462 5464
all 5465
spec 34 4946 937
spec 5466 4944 5467
spec 5460 112 5468
refl 5454
law 5470
subst 5457 5453 5383 5469 5471
+ 4965 4983
+ 4962 4999
= 5473 5474
spec 5466 4943 5467
spec 5475 5438 5476
subst 5452 5454 5384 5472 5477
refl 5448
law 5479
subst 5451 5447 5384 5478 5480
+ 4965 8
+ 5 4999
= 5482 5483
spec 5466 1 5467
spec 5484 5439 5485
subst 5446 5448 5385 5481 5486
+ 112 5073
+ 4946 5488
+ 127 5076
+ 4965 5490
= 5491 4999
= 5490 1
+ 112 5072
+ 1 5494
+ 127 5075
+ 5 5496
= 5497 8
= 5496 1
+ 112 4944
+ 4943 5500
+ 127 4963
+ 4962 5502
= 5503 4983
= 128 3860
spec 15 112 937
spec 5505 4944 5506
refl 5501
law 5508
subst 5504 5500 5438 5507 5509
+ 127 4983
+ 4962 128
= 5511 5512
+ 364 8
+ 5 984
= 5514 5515
all 5516
spec 34 112 937
spec 5517 4943 5518
spec 5513 4944 5519
subst 5499 5501 5439 5510 5520
refl 5495
law 5522
subst 5498 5494 5439 5521 5523
+ 127 8
+ 5 128
= 5525 5526
spec 5517 1 5518
spec 5527 5072 5528
subst 5493 5495 5440 5524 5529
refl 5489
law 5531
subst 5492 5488 5440 5530 5532
+ 5333 1
+ 4965 128
= 5534 5535
+ 5461 5
+ 5537 1
= 5538 5462
all 5539
spec 23 4946 937
spec 5540 112 5541
spec 5536 5073 5542
subst 5437 5489 5441 5533 5543
subst 5437 5441 5385 5487 5544
refl 5433
law 5546
subst 5436 5432 5385 5545 5547
+ 5334 1
+ 4964 5534
= 5549 5550
spec 5008 4947 5009
spec 5551 5073 5552
subst 5382 5433 5386 5548 5553
subst 5382 5386 5340 5431 5554
refl 5378
law 5556
subst 5381 5377 5340 5555 5557
+ 5335 1
+ 17 5549
= 5559 5560
spec 2075 4948 2076
spec 5561 5073 5562
subst 5337 5378 5341 5558 5563
subst 5337 5341 4952 5376 5564
+ 4949 3701
+ 5335 4934
= 5567 5559
= 4934 1
* 5066 1
* 5069 5
= 5571 1
* 5065 1
+ 55 5573
* 51 5
* 5068 5
+ 5575 5576
= 5577 1
+ 1 5573
+ 5 5576
= 5580 8
= 5576 1
* 4942 1
+ 5583 5274
* 4961 5
* 512 5
+ 5585 5586
= 5587 1
+ 4943 5274
+ 4962 5586
= 5590 4983
* 512 1
= 5592 5287
spec 66 364 937
spec 5593 1 5594
refl 5589
law 5596
subst 5591 5274 4944 5595 5597
+ 1 5586
= 5587 5599
= 5585 1
* 127 4944
* 364 4963
= 5603 1
* 1 127
* 5605 364
* 4946 1
* 5 5274
= 5607 5608
spec 86 1 937
spec 85 127 5610
spec 5609 364 5611
* 127 1
* 5613 364
* 364 5
* 5615 512
= 5616 5287
= 5274 4944
spec 66 127 937
spec 5618 1 5619
refl 5614
law 5621
subst 5617 5613 5605 5620 5622
= 1 5616
* 5615 1
* 364 59
= 5625 5626
* 5586 1
* 512 59
= 5628 5629
all 5630
spec 86 127 937
spec 5631 1 5632
spec 5627 364 5633
subst 5624 5614 5602 5634 5622
subst 5604 5614 5606 5623 5635
subst 5604 5606 4943 5612 5636
* 127 5274
* 364 5586
= 5639 5274
refl 5638
law 5641
subst 5640 5274 4944 5595 5642
* 4961 1
* 364 5592
= 5644 5645
spec 5631 364 5632
spec 5646 1 5647
subst 5601 5638 5602 5643 5648
subst 5601 5602 4943 5637 5649
refl 5584
law 5651
subst 5600 5583 4943 5650 5652
subst 5588 5589 5072 5598 5653
* 5068 1
+ 5644 5592
= 5655 5656
* 5229 1
* 5002 1
+ 5659 59
= 5658 5660
all 5661
spec 80 4942 937
spec 5662 364 5663
spec 5657 1 5664
subst 5582 5584 5072 5654 5665
refl 5579
law 5667
subst 5581 5573 5072 5666 5668
+ 1 5576
= 5577 5670
spec 56 1 937
refl 5574
law 5673
subst 5671 55 1 5672 5674
subst 5578 5579 5073 5669 5675
* 5069 1
+ 55 5655
= 5677 5678
spec 5281 5065 5282
spec 5679 1 5680
subst 5572 5574 5073 5676 5681
= 4934 64
subst 5683 763 5066 5317 4937
subst 5569 5570 5073 5682 5684
refl 5566
law 5686
subst 5568 3701 5073 5685 5687
+ 1 4934
= 4940 5689
= 4931 1
= 4931 3860
= 4930 1
= 4930 70
refl 4924
law 5695
subst 5694 763 5066 5317 5696
subst 5693 5099 4956 5145 5697
refl 4925
law 5699
subst 5692 4924 4956 5698 5700
subst 5691 4986 4949 5020 5701
+ 4925 3701
refl 5703
law 5704
subst 5690 4925 4949 5702 5705
subst 4941 5566 5332 5688 5706
subst 4941 5332 4952 5565 5707
subst 4941 4952 4918 5331 5708
subst 4933 3701 17 4939 5709
subst 4923 4925 512 4929 5710
mp 4919 4920 5711
intro 5712
mp 4916 937 5713
intro 5714
gen 5715
mp 4910 937 5716
intro 5717
dne 5718
mp 4907 937 5719
intro 5720
gen 5721
mp 465 4902 5722
intro 5723
dne 5724
mp 479 4896 5725
intro 5726
intro 5727
intro 5728
gen 5729
gen 5730
gen 5731
gen 5732
gen 5733
mp 489 4889 5734
intro 5735
* 127 112
+ 5737 17
* 666 5738
+ 112 5739
= 5740 1
* 5 112
* 1 5742
* 17 112
* 1 5744
* 112 112
* 17 5746
* 1 5747
+ 17 5744
+ 5 5749
+ 5748 5750
+ 5745 5751
+ 5743 5752
+ 64 5753
* 5 5738
+ 5755 112
* 5756 561
+ 5757 17
= 1 5758
= 5758 1
+ 5748 5749
+ 5745 5761
+ 5743 5762
+ 64 5763
+ 5764 5
* 5 17
* 17 127
* 5 5767
* 112 127
* 5 5769
* 127 127
* 112 5771
* 5 5772
+ 112 5769
+ 5773 5774
+ 5770 5775
+ 5768 5776
+ 5766 5777
+ 5778 17
= 5779 1
+ 5763 5
+ 64 5781
+ 5777 17
+ 5766 5783
+ 5766 1
= 5784 5785
= 5783 1
+ 5762 5
+ 5743 5788
+ 5776 17
+ 5768 5790
+ 5768 1
= 5791 5792
= 5790 1
+ 5761 5
+ 5745 5795
+ 5775 17
+ 5770 5797
+ 5770 1
= 5798 5799
= 5797 1
+ 5749 5
+ 5748 5802
+ 5774 17
+ 5773 5804
+ 5773 1
= 5805 5806
= 5804 1
+ 5 5744
+ 17 5809
+ 112 25
+ 17 113
= 5811 5812
all 5527
spec 34 17 937
spec 5814 5 5815
spec 5813 5744 5816
+ 5744 5
+ 17 5818
+ 5769 17
+ 112 5820
= 5821 113
+ 5769 1
+ 1 5769
= 5823 5824
spec 15 5744 937
spec 5825 5 5826
refl 5819
law 5828
subst 5822 5818 5809 5827 5829
+ 5774 1
+ 112 5823
= 5831 5832
+ 1659 1
= 5834 5525
all 5835
spec 23 17 937
spec 5836 5744 5837
spec 5833 5 5838
subst 5808 5819 5810 5830 5839
subst 5808 5810 5750 5817 5840
refl 5803
law 5842
subst 5807 5802 5750 5841 5843
+ 5775 1
+ 5773 5831
= 5845 5846
* 364 364
* 127 5848
* 17 5849
+ 5850 5
+ 5851 1
+ 5850 8
= 5852 5853
all 5854
spec 23 5748 937
spec 5855 5749 5856
spec 5847 5 5857
subst 5801 5803 5751 5844 5858
refl 5796
law 5860
subst 5800 5795 5751 5859 5861
+ 5776 1
+ 5770 5845
= 5863 5864
* 17 4942
+ 5866 5
+ 5867 1
+ 5866 8
= 5868 5869
all 5870
spec 23 5745 937
spec 5871 5761 5872
spec 5865 5 5873
subst 5794 5796 5752 5862 5874
refl 5789
law 5876
subst 5793 5788 5752 5875 5877
+ 5777 1
+ 5768 5863
= 5879 5880
* 112 364
* 17 5882
+ 5883 5
+ 5884 1
+ 5883 8
= 5885 5886
all 5887
spec 23 5743 937
spec 5888 5762 5889
spec 5881 5 5890
subst 5787 5789 5753 5878 5891
refl 5782
law 5893
subst 5786 5781 5753 5892 5894
+ 5778 1
+ 5766 5879
= 5896 5897
+ 5818 1
+ 5744 8
= 5899 5900
all 5901
spec 23 64 937
spec 5902 5763 5903
spec 5898 5 5904
subst 5780 5782 5754 5895 5905
= 5758 42
= 5757 1
+ 5745 17
+ 64 5909
+ 51 112
* 5910 5911
+ 5770 112
+ 5766 5913
* 5914 5258
= 5915 1
+ 64 5743
+ 5917 5762
+ 5766 5768
+ 5919 1
+ 5766 5792
= 5920 5921
spec 5902 5743 5903
spec 5922 5762 5923
* 64 5911
* 5909 5911
+ 5925 5926
* 5766 5258
* 5913 5258
+ 5928 5929
= 5930 1
+ 5917 5926
+ 5919 5929
= 5933 5920
= 5929 1
+ 5745 5748
+ 5936 5749
+ 5770 5773
+ 5938 1
+ 5770 5806
= 5939 5940
spec 5871 5748 5872
spec 5941 5749 5942
* 5745 5911
* 17 5911
+ 5944 5945
* 5770 5258
* 112 5258
+ 5947 5948
= 5949 1
+ 5936 5945
+ 5938 5948
= 5952 5939
= 5948 1
+ 5112 5744
* 112 51
+ 5956 5769
= 5957 5824
spec 53 17 937
refl 5955
law 5960
subst 5958 5112 17 5959 5961
* 112 216
+ 5956 238
= 5963 5964
* 127 8
* 127 5
+ 5967 5613
= 5966 5968
all 5969
spec 74 17 937
spec 5970 51 5971
spec 5965 112 5972
subst 5954 5955 5749 5962 5973
refl 5951
law 5975
subst 5953 5945 5749 5974 5976
+ 1 5948
= 5949 5978
= 5947 1
* 5745 51
* 5745 112
+ 5981 5982
* 5770 51
* 5770 127
+ 5984 5985
= 5986 1
+ 5745 5982
+ 5770 5985
= 5989 5799
= 5985 1
* 5744 112
* 1 5992
* 5769 127
* 5 5994
= 5995 59
* 5769 1
* 112 5613
= 5997 5998
* 5967 1
* 127 59
= 6000 6001
all 6002
spec 86 17 937
spec 6003 112 6004
spec 5999 112 6005
refl 5993
law 6007
subst 5996 5992 5747 6006 6008
* 5770 1
* 5 5997
= 6010 6011
spec 85 5744 5610
spec 6012 112 6013
subst 5991 5993 5748 6009 6014
refl 5988
law 6016
subst 5990 5982 5748 6015 6017
+ 1 5985
= 5986 6019
spec 53 5745 937
refl 5983
law 6022
subst 6020 5981 5745 6021 6023
subst 5987 5988 5936 6018 6024
* 5770 216
+ 5984 6010
= 6026 6027
* 5866 8
* 5866 5
* 5866 1
+ 6030 6031
= 6029 6032
all 6033
spec 74 5745 937
spec 6034 51 6035
spec 6028 112 6036
subst 5980 5983 5936 6025 6037
refl 5946
law 6039
subst 5979 5944 5936 6038 6040
subst 5950 5951 5937 5977 6041
* 5913 1
+ 6010 238
= 6043 6044
* 5867 1
+ 6031 59
= 6046 6047
all 6048
spec 80 5745 937
spec 6049 17 6050
spec 6045 5911 6051
subst 5935 5946 5937 6042 6052
subst 5935 5937 5762 5943 6053
refl 5932
law 6055
subst 5934 5926 5762 6054 6056
+ 1 5929
= 5930 6058
= 5928 1
* 64 51
* 64 112
+ 6061 6062
* 5766 51
* 5766 127
+ 6064 6065
= 6066 1
+ 64 6062
+ 5766 6065
= 6069 5785
* 5766 1
* 5 70
= 6071 6072
spec 85 5 5610
spec 6073 112 6074
refl 6068
law 6076
subst 6070 6062 5743 6075 6077
+ 1 6065
= 6066 6079
spec 53 64 937
refl 6063
law 6082
subst 6080 6061 64 6081 6083
subst 6067 6068 5917 6078 6084
* 5766 216
+ 6064 6071
= 6086 6087
* 5744 8
* 5744 5
* 5744 1
+ 6090 6091
= 6089 6092
all 6093
spec 74 64 937
spec 6094 51 6095
spec 6088 112 6096
subst 6060 6063 5917 6085 6097
refl 5927
law 6099
subst 6059 5925 5917 6098 6100
subst 5931 5932 5918 6057 6101
* 5914 1
+ 6071 6043
= 6103 6104
* 5818 1
+ 6091 59
= 6106 6107
all 6108
spec 80 64 937
spec 6109 5909 6110
spec 6105 5911 6111
subst 5916 5927 5918 6102 6112
subst 5916 5918 5764 5924 6113
* 5910 283
* 5914 561
= 6116 6103
= 561 1
+ 112 51
spec 5505 51 5506
= 1 5290
= 5290 1
+ 112 0
s 6123
= 5296 193
add0 112
law 6126
refl 6124
law 6128
subst 6125 6123 112 6127 6129
addS 112 0
law 6131
subst 6122 6124 283 6130 6132
refl 6119
law 6134
subst 6121 6119 283 6133 6135
subst 6118 6119 5911 6120 6136
refl 6115
law 6138
subst 6117 283 5911 6137 6139
* 1 561
= 5757 6141
= 5756 1
+ 64 5745
+ 6144 17
+ 5766 5770
+ 6146 1
+ 5766 5799
= 6147 6148
spec 5902 5745 5903
spec 6149 17 6150
= 5756 2777
= 5755 1
* 1 5809
* 5 25
+ 5766 59
= 6155 6156
spec 73 5 5163
spec 6157 5744 6158
= 5755 59
= 5738 1
= 5738 42
= 5613 5605
spec 66 112 937
spec 6163 17 6164
refl 445
law 6166
subst 6162 348 5744 6165 6167
subst 6161 5818 5809 5827 6168
refl 448
law 6170
subst 6160 445 5809 6169 6171
subst 6153 6154 6144 6159 6172
refl 449
law 6174
subst 6152 448 6144 6173 6175
subst 6143 6145 5910 6151 6176
refl 450
law 6178
subst 6142 449 5910 6177 6179
subst 5908 6115 5912 6140 6180
subst 5908 5912 5764 6114 6181
refl 451
law 6183
subst 5907 450 5764 6182 6184
subst 5760 5765 5754 5906 6185
subst 5759 451 5754 6186 6184
+ 5748 5809
+ 5745 6188
+ 5743 6189
+ 64 6190
+ 17 6191
+ 17 5769
+ 5773 6193
+ 5770 6194
+ 5768 6195
+ 5766 6196
+ 112 6197
= 6198 1
+ 17 6190
+ 64 6200
+ 112 6196
+ 5766 6202
= 6203 5785
= 6202 1
+ 17 6189
+ 5743 6206
+ 112 6195
+ 5768 6208
= 6209 5792
= 6208 1
+ 17 6188
+ 5745 6212
+ 112 6194
+ 5770 6214
= 6215 5799
= 6214 1
+ 5748 5810
+ 112 6193
+ 5773 6219
= 6220 5806
refl 6218
law 6222
subst 6221 5810 5750 5817 6223
+ 112 5806
+ 5773 113
= 6225 6226
spec 5814 5748 5815
spec 6227 5809 6228
subst 6217 6218 5751 6224 6229
refl 6213
law 6231
subst 6216 6212 5751 6230 6232
+ 112 5799
+ 5770 113
= 6234 6235
spec 5814 5745 5815
spec 6236 6188 6237
subst 6211 6213 5752 6233 6238
refl 6207
law 6240
subst 6210 6206 5752 6239 6241
+ 112 5792
+ 5768 113
= 6243 6244
spec 5814 5743 5815
spec 6245 6189 6246
subst 6205 6207 5753 6242 6247
refl 6201
law 6249
subst 6204 6200 5753 6248 6250
+ 112 5785
+ 5766 113
= 6252 6253
spec 5814 64 5815
spec 6254 6190 6255
subst 6199 6201 5754 6251 6256
= 5740 113
= 5739 1
* 1 112
+ 1 6260
+ 51 6261
* 6262 5809
* 5 127
+ 5 6264
+ 51 6265
* 6266 6193
= 6267 1
+ 5743 5936
+ 64 6269
+ 5809 6270
+ 5768 5938
+ 5766 6272
+ 6193 6273
= 6274 1
+ 5748 5744
+ 5745 6276
+ 5743 6277
+ 64 6278
+ 5 6279
+ 5773 5769
+ 5770 6281
+ 5768 6282
+ 5766 6283
+ 17 6284
= 6285 1
+ 5 6278
+ 64 6287
+ 17 6283
+ 5766 6289
= 6290 5785
= 6289 1
+ 5 6277
+ 5743 6293
+ 17 6282
+ 5768 6295
= 6296 5792
= 6295 1
+ 5 6276
+ 5745 6299
+ 17 6281
+ 5770 6301
= 6302 5799
+ 17 5806
+ 5773 25
= 6304 6305
spec 2058 5748 2059
spec 6306 5744 6307
refl 6300
law 6309
subst 6303 6299 6188 6308 6310
+ 17 5799
+ 5770 25
= 6312 6313
spec 2058 5745 2059
spec 6314 6276 6315
subst 6298 6300 6189 6311 6316
refl 6294
law 6318
subst 6297 6293 6189 6317 6319
+ 17 5792
+ 5768 25
= 6321 6322
spec 2058 5743 2059
spec 6323 6277 6324
subst 6292 6294 6190 6320 6325
refl 6288
law 6327
subst 6291 6287 6190 6326 6328
+ 17 5785
+ 5766 25
= 6330 6331
spec 2058 64 2059
spec 6332 6278 6333
subst 6286 6288 6191 6329 6334
+ 5744 6270
+ 5 6336
+ 5769 6273
+ 17 6338
= 6339 25
= 6338 1
+ 5744 6269
+ 64 6342
+ 5769 6272
+ 5766 6344
= 6345 5785
= 6344 1
+ 5744 5936
+ 5743 6348
+ 5769 5938
+ 5768 6350
= 6351 5792
= 6350 1
+ 5744 5748
+ 5745 6354
+ 5769 5773
+ 5770 6356
= 6357 5799
spec 5825 5748 5826
refl 6355
law 6360
subst 6358 6354 6276 6359 6361
+ 5769 5799
+ 5770 5823
= 6363 6364
+ 4942 8
+ 4942 1
+ 5 6367
= 6366 6368
all 6369
spec 34 5744 937
spec 6370 5745 6371
spec 6365 5748 6372
subst 6353 6355 6277 6362 6373
refl 6349
law 6375
subst 6352 6348 6277 6374 6376
+ 5769 5792
+ 5768 5823
= 6378 6379
spec 6370 5743 6371
spec 6380 5936 6381
subst 6347 6349 6278 6377 6382
refl 6343
law 6384
subst 6346 6342 6278 6383 6385
+ 5769 5785
+ 5766 5823
= 6387 6388
spec 6370 64 6371
spec 6389 6269 6390
subst 6341 6343 6279 6386 6391
refl 6337
law 6393
subst 6340 6336 6279 6392 6394
+ 6193 1
+ 17 5823
= 6396 6397
spec 2075 5744 2076
spec 6398 6270 6399
subst 6275 6337 6280 6395 6400
subst 6275 6280 6191 6335 6401
* 51 5809
* 6261 5809
+ 6403 6404
* 51 6193
* 6265 6193
+ 6406 6407
= 6408 1
+ 5809 6404
+ 6193 6407
= 6411 6396
= 6407 1
+ 5743 5748
+ 6144 6414
+ 5768 5773
+ 6146 6416
= 6417 1
+ 5745 6414
+ 64 6419
+ 5770 6416
+ 5766 6421
= 6422 5785
+ 5770 5792
+ 5768 5799
= 6424 6425
+ 5866 1
+ 5 6427
= 5869 6428
all 6429
spec 34 5745 937
spec 6430 5743 6431
spec 6426 5748 6432
refl 6420
law 6434
subst 6423 6419 6269 6433 6435
spec 6149 6414 6150
subst 6418 6420 6270 6436 6437
* 6260 5809
+ 6154 6439
* 5 6193
* 6264 6193
+ 6441 6442
= 6443 1
+ 6144 6439
+ 6146 6442
= 6446 6147
= 6442 1
* 6260 5
* 6260 5744
+ 6449 6450
* 6264 17
* 6264 5769
+ 6452 6453
= 6454 1
+ 5743 6450
+ 5768 6453
= 6457 5792
= 6453 1
* 112 5744
* 1 6460
* 127 5769
* 5 6462
= 6463 59
= 6462 1
* 348 112
* 5737 127
= 6467 5605
refl 6466
law 6469
subst 6468 348 5744 6165 6470
= 1 6467
* 5737 1
* 127 238
= 6473 6474
all 5627
spec 86 112 937
spec 6476 17 6477
spec 6475 112 6478
subst 6472 6466 6460 6479 6470
subst 6465 6466 5992 6471 6480
subst 6465 5992 5747 6006 6481
refl 6461
law 6483
subst 6464 6460 5747 6482 6484
* 6264 1
* 5 5613
= 6486 6487
spec 85 112 5610
spec 6488 5744 6489
subst 6459 6461 5748 6485 6490
refl 6456
law 6492
subst 6458 6450 5748 6491 6493
+ 1 6453
= 6454 6495
= 6452 1
* 1 148
* 5 146
= 6499 59
spec 6163 5 6164
refl 6498
law 6502
subst 6500 148 5742 6501 6503
spec 6488 5 6489
subst 6497 6498 5743 6504 6505
refl 6451
law 6507
subst 6496 6449 5743 6506 6508
subst 6455 6456 6414 6494 6509
* 6264 25
+ 6452 6486
= 6511 6512
* 17 364
* 6514 8
* 6514 5
* 6514 1
+ 6516 6517
= 6515 6518
all 6519
spec 74 6260 937
spec 6520 5 6521
spec 6513 5744 6522
subst 6448 6451 6414 6510 6523
refl 6445
law 6525
subst 6447 6439 6414 6524 6526
+ 1 6442
= 6443 6528
refl 6440
law 6530
subst 6529 6154 6144 6159 6531
subst 6444 6445 6415 6527 6532
* 6265 1
+ 59 6486
= 6534 6535
spec 79 6260 5189
spec 6536 5809 6537
subst 6413 6440 6415 6533 6538
subst 6413 6415 6270 6438 6539
refl 6410
law 6541
subst 6412 6404 6270 6540 6542
+ 1 6407
= 6408 6544
= 6406 1
* 51 5744
+ 5575 6547
* 51 5769
+ 4646 6549
= 6550 1
+ 5 6547
+ 17 6549
= 6553 25
spec 56 5744 937
refl 6552
law 6556
subst 6554 6547 5744 6555 6557
+ 1 6549
= 6550 6559
spec 56 5 937
refl 6548
law 6562
subst 6560 5575 5 6561 6563
subst 6551 6552 5809 6558 6564
* 51 25
+ 4646 55
= 6566 6567
* 51 8
+ 5575 55
= 6569 6570
all 6571
spec 74 51 937
spec 6572 5 6573
spec 6568 5744 6574
subst 6546 6548 5809 6565 6575
refl 6405
law 6577
subst 6545 6403 5809 6576 6578
subst 6409 6410 6271 6543 6579
* 6266 1
+ 55 6534
= 6581 6582
spec 5281 6261 5282
spec 6583 5809 6584
subst 6268 6405 6271 6580 6585
subst 6268 6271 6191 6402 6586
* 6262 445
* 6266 5738
= 6589 6581
refl 6588
law 6591
subst 6590 445 5809 6169 6592
* 1 5738
= 5739 6594
= 666 1
+ 6261 51
+ 6265 51
= 6598 1
+ 51 6260
+ 1 6600
+ 5 216
+ 51 8
= 6602 6603
spec 34 1 937
spec 33 51 6605
spec 6604 6260 6606
+ 6260 51
+ 1 6608
+ 6264 51
+ 5 6610
= 6611 8
+ 6264 1
+ 1 6264
= 6613 6614
spec 15 6260 937
spec 6615 51 6616
refl 6609
law 6618
subst 6612 6608 6600 6617 6619
+ 6265 1
+ 5 6613
= 6621 6622
spec 22 6260 5059
spec 6623 51 6624
subst 6599 6609 6601 6620 6625
subst 6599 6601 6262 6607 6626
s 6261
= 1 6598
+ 6261 0
s 6630
+ 6265 0
s 6632
= 6633 193
add0 6261
law 6635
refl 6631
law 6637
subst 6634 6630 6261 6636 6638
addS 6261 0
law 6640
subst 6599 6631 6628 6639 6641
refl 6597
law 6643
subst 6629 6597 6628 6642 6644
= 666 193
= 568 1
* 5911 1
* 5258 5
= 6649 1
+ 55 238
+ 5575 5967
= 6652 1
+ 1 238
+ 5 5967
= 6655 8
spec 6163 1 6164
refl 6654
law 6658
subst 6656 238 6260 6657 6659
+ 1 5967
= 6652 6661
refl 6651
law 6663
subst 6662 55 1 5672 6664
subst 6653 6654 6261 6660 6665
* 5258 1
+ 55 5613
= 6667 6668
spec 5281 112 5282
spec 6669 1 6670
subst 6650 6651 6261 6666 6671
= 568 64
refl 288
law 6674
subst 6673 283 5911 6137 6675
subst 6647 6648 6261 6672 6676
refl 444
law 6678
subst 6646 288 6261 6677 6679
subst 6596 6628 6597 6645 6680
subst 6596 6597 6262 6627 6681
refl 446
law 6683
subst 6595 444 6262 6682 6684
subst 6259 6588 6263 6593 6685
subst 6259 6263 6191 6587 6686
refl 447
law 6688
subst 6258 446 6191 6687 6689
subst 5741 6192 5754 6257 6690
subst 5741 5754 451 6187 6691
gen 6692
gen 6693
gen 6694
gen 6695
mp 456 5736 6696
intro 6697
imp 423 4469
all 6699
imp 6700 89
all 6701
imp 6702 89
imp 204 6703
all 6704
spec 6704 1 937
spec 92 1 937
mp 92 6706 6707
intro 6708
imp 287 4469
all 6710
imp 6711 89
all 6712
imp 6713 89
imp 379 6714
imp 6704 6715
all 6716
= 7 0
imp 6718 89
all 6719
imp 6720 89
imp 6721 434
all 6722
imp 6723 89
all 6724
imp 6725 89
imp 97 6726
ind 6704
* 6 112
s 6729
* 6730 1
* 303 0
s 6732
= 6731 6733
imp 6734 89
all 6735
imp 6736 89
imp 6721 6737
all 6738
spec 6724 0 937
spec 181 1 937
imp 97 186
imp 3035 6742
= 665 17
imp 6744 89
all 6745
imp 6746 89
imp 108 3075
imp 6747 6748
all 6749
spec 125 193 937
spec 6750 0 6751
spec 6743 1 6752
mp 6721 6753 937
spec 97 1 937
mp 97 6754 6755
mp 180 6741 6756
intro 6757
dne 6758
intro 6759
gen 6760
mp 6739 6740 6761
intro 6762
intro 6763
mp 6727 6728 6764
spec 3660 5 3661
mp 102 6766 3663
mp 379 6767 937
mp 204 937 6768
= 7 561
imp 6770 89
all 6771
imp 6772 89
* 1071 17
s 6774
= 4479 6775
imp 6776 89
all 6777
imp 6778 89
imp 6773 6779
all 6780
imp 6781 89
all 6782
imp 6783 89
* 384 5
= 6785 4688
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
= 169 112
imp 6792 89
all 6793
imp 6794 89
= 113 112
imp 6796 89
all 6797
imp 6798 89
* 514 5
= 6800 4699
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 4460 6807
imp 1126 6808
imp 3186 6809
imp 3179 6810
imp 2656 3233
imp 229 6812
all 6813
* 685 5
s 4724
= 6815 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 379 6823
imp 3314 6824
imp 6814 6825
imp 3229 6826
all 6827
= 216 519
imp 6829 89
all 6830
imp 6831 89
= 59 690
imp 6833 89
all 6834
imp 6835 89
imp 363 6836
imp 229 6837
all 6838
* 2440 5
* 799 1
s 6841
= 6840 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 379 6849
imp 375 6850
imp 6839 6851
imp 6832 6852
all 6853
all 6854
spec 400 112 937
spec 6855 17 6856
spec 6828 17 6857
spec 6811 5 6858
mp 359 6859 937
mp 371 6860 937
spec 92 17 937
mp 6799 6861 6862
mp 6795 6863 937
= 7 563
imp 6865 89
all 6866
imp 6867 89
* 1105 17
s 6869
= 4857 6870
imp 6871 89
all 6872
imp 6873 89
imp 6868 6874
all 6875
imp 6876 89
all 6877
imp 6878 89
= 7 1088
imp 6880 89
all 6881
imp 6882 89
* 3461 1
* 3492 17
s 6885
= 6884 6886
imp 6887 89
all 6888
imp 6889 89
imp 6883 6890
all 6891
imp 6892 89
all 6893
imp 6894 89
* 127 6870
+ 6896 17
* 1105 6897
s 6898
= 4857 6899
imp 6900 89
all 6901
imp 6902 89
imp 6868 6903
all 6904
* 17 4688
+ 6906 1
spec 6893 6907 937
* 2440 1
= 6909 5
imp 6910 89
all 6911
imp 6912 89
s 4934
* 4528 6914
* 112 6914
+ 6916 5
* 1071 6917
s 6918
= 1 6899
* 1105 1
s 6921
* 127 6922
+ 6923 1
* 1105 6924
s 6925
* 4827 6922
= 6926 6927
* 3492 1
s 6929
* 5 6930
+ 6931 1
* 3492 6932
s 6933
* 3492 5
s 6935
* 6936 6930
= 6934 6937
all 6938
spec 411 1071 937
spec 6939 112 6940
spec 6928 5 6941
refl 6919
law 6943
subst 6920 6919 6915 6942 6944
= 1 127
imp 6946 89
* 4827 6870
= 4857 6948
imp 6949 89
all 6950
imp 6951 89
* 3492 364
s 6953
= 6909 6954
imp 6955 89
all 6956
imp 6957 89
* 6954 5
= 6909 6959
imp 6960 89
all 6961
imp 6962 89
imp 6958 6963
= 4779 17
imp 6965 89
all 6966
imp 6967 89
= 4779 69
imp 6969 89
all 6970
imp 6971 89
imp 6968 6972
all 6973
* 193 512
s 6975
spec 249 6976 937
spec 6974 4528 6977
spec 6964 6914 6978
= 6884 6954
imp 6980 89
all 6981
imp 6982 89
imp 4854 6983
spec 6984 1 937
spec 209 127 4414
spec 252 1 937
spec 251 127 6987
mp 6868 6988 937
mp 1047 6986 6989
mp 6947 6990 937
mp 1138 6985 6991
mp 4861 6979 6992
mp 6952 937 6993
intro 6994
* 3492 112
s 6996
* 6954 6997
= 6884 6998
imp 6999 89
all 7000
imp 7001 89
subst 1219 1 127 937 1319
* 1088 690
s 7004
* 7005 1
= 7006 5
imp 7007 89
all 7008
imp 7009 89
* 6914 4528
= 1 6948
* 4827 1
* 1 4827
= 7013 7014
spec 66 4528 937
spec 7015 6914 7016
refl 6915
law 7018
subst 7012 6915 7011 7017 7019
* 1005 1
= 7021 6870
imp 7022 89
all 7023
imp 7024 89
= 7006 6997
imp 7026 89
all 7027
imp 7028 89
* 6997 5
= 7006 7030
imp 7031 89
all 7032
imp 7033 89
imp 7029 7034
* 1662 804
s 7036
* 7037 1
= 7038 17
imp 7039 89
all 7040
imp 7041 89
= 7038 69
imp 7043 89
all 7044
imp 7045 89
imp 7042 7046
all 7047
spec 249 967 937
spec 7048 6914 7049
spec 7035 4528 7050
* 967 17
= 7052 6914
spec 7023 17 937
mp 7053 7054 937
intro 7055
mp 7025 7051 7056
subst 7010 7011 6915 7020 7057
subst 7002 127 1 7003 7058
mp 6952 937 7059
intro 7060
mp 6947 6995 7061
intro 7062
dne 7063
subst 6913 6915 6919 6945 7064
intro 7065
gen 7066
mp 6905 6908 7067
intro 7068
mp 6895 937 7069
intro 7070
gen 7071
mp 6788 937 7072
intro 7073
dne 7074
mp 6879 937 7075
intro 7076
gen 7077
mp 6791 6864 7078
intro 7079
dne 7080
mp 6784 937 7081
intro 7082
gen 7083
mp 6702 6769 7084
intro 7085
dne 7086
intro 7087
intro 7088
gen 7089
mp 6717 6765 7090
mp 6705 6709 7091
intro 7092
intro 7093
gen 7094
gen 7095
mp 443 6698 7096
intro 7097
s 148
* 17 7099
+ 7100 5
* 112 7101
s 7102
= 7103 1
* 17 17
* 5 7105
* 1 7106
* 1 17
+ 7108 5766
+ 7107 7109
+ 51 7110
s 348
* 7112 7099
= 1 7113
= 7113 1
+ 51 5766
+ 51 7108
* 7116 7117
+ 51 5744
+ 51 5742
* 7119 7120
= 7121 1
+ 7107 5766
+ 7117 7123
* 5 5747
+ 7125 5744
+ 7120 7126
= 7127 1
+ 7108 7123
+ 51 7129
+ 5742 7126
+ 51 7131
= 7132 216
+ 7125 1
+ 5742 7134
+ 5742 1
+ 7125 7136
= 7135 7137
+ 5767 8
+ 5767 1
+ 5 7140
= 7139 7141
all 7142
spec 34 7108 937
spec 7143 7107 7144
spec 7138 5766 7145
refl 7130
law 7147
subst 7133 7129 7110 7146 7148
+ 7120 1
+ 51 7136
= 7150 7151
+ 5277 1
= 7153 6603
all 7154
spec 23 51 937
spec 7155 7108 7156
spec 7152 7123 7157
subst 7128 7130 7111 7149 7158
* 51 7117
* 5766 7117
+ 7160 7161
* 51 7120
* 5744 7120
+ 7163 7164
= 7165 1
+ 7117 7161
+ 7120 7164
= 7168 7150
= 7164 1
+ 5766 7107
+ 5744 1
+ 1 5744
= 7172 7173
spec 15 5766 937
spec 7174 7107 7175
* 5766 7108
+ 6064 7177
* 5744 51
* 5744 5742
+ 7179 7180
= 7181 1
+ 5766 7177
+ 5744 7180
= 7184 7172
= 7180 1
* 1 7105
* 5 7187
* 5 5746
* 17 7189
= 7190 1
* 64 7105
spec 6073 7105 6074
* 59 7105
* 69 5746
* 1 5746
= 7195 7196
= 70 7108
spec 66 5 937
spec 7198 1 7199
refl 7194
law 7201
subst 7197 59 64 7200 7202
= 1 7195
* 148 1
* 112 59
= 7205 7206
all 7207
spec 86 5 937
spec 7208 1 7209
spec 84 7105 7210
subst 7204 7194 7188 7211 7202
subst 7191 7194 7192 7203 7212
subst 7191 7192 7107 7193 7213
* 17 7108
* 5 7215
* 112 5742
* 17 7217
= 7218 70
= 7217 1
* 7108 17
* 5742 1
* 5 238
= 7222 7223
spec 85 17 5610
spec 7224 17 7225
* 70 17
* 148 112
= 7228 6260
= 238 6260
spec 66 17 937
spec 7230 1 7231
refl 7227
law 7233
subst 7229 70 7108 7232 7234
= 1 7228
spec 6003 1 6004
spec 7207 17 7237
subst 7236 7227 7215 7238 7234
subst 7220 7227 7221 7235 7239
subst 7220 7221 7187 7226 7240
refl 7216
law 7242
subst 7219 7215 7187 7241 7243
* 17 238
= 6091 7245
spec 7208 17 7209
spec 7246 7108 7247
subst 7186 7216 7188 7244 7248
subst 7186 7188 7107 7214 7249
refl 7183
law 7251
subst 7185 7177 7107 7250 7252
+ 1 7180
= 7181 7254
spec 53 5766 937
refl 7178
law 7257
subst 7255 6064 5766 7256 7258
subst 7182 7183 7171 7253 7259
* 5744 216
+ 7179 6091
= 7261 7262
* 5769 8
* 5769 5
+ 7265 5997
= 7264 7266
all 7267
spec 74 5766 937
spec 7268 51 7269
spec 7263 7108 7270
subst 7170 7178 7171 7260 7271
subst 7170 7171 7123 7176 7272
refl 7167
law 7274
subst 7169 7161 7123 7273 7275
+ 1 7164
= 7165 7277
= 7163 1
* 51 51
* 51 7108
+ 7280 7281
* 51 5742
+ 7280 7283
= 7284 1
+ 51 7281
+ 51 7283
= 7287 216
spec 56 7108 937
refl 7286
law 7290
subst 7288 7281 7108 7289 7291
+ 1 7283
= 7284 7293
spec 56 51 937
refl 7282
law 7296
subst 7294 7280 51 7295 7297
subst 7285 7286 7117 7292 7298
* 51 216
+ 7280 55
= 7300 7301
spec 6572 51 6573
spec 7302 7108 7303
subst 7279 7282 7117 7299 7304
refl 7162
law 7306
subst 7278 7160 7117 7305 7307
subst 7166 7167 7124 7276 7308
* 7119 1
+ 55 6091
= 7310 7311
spec 5281 5766 5282
spec 7312 7117 7313
subst 7122 7162 7124 7309 7314
subst 7122 7124 7111 7159 7315
* 7116 402
* 7119 7099
= 7318 7310
= 7099 1
+ 7108 51
+ 1 5742
= 7136 7322
spec 15 7108 937
spec 7323 51 7324
s 7108
+ 5742 51
= 1 7327
= 7327 1
+ 7108 0
s 7330
+ 5742 0
s 7332
= 7333 193
add0 7108
law 7335
refl 7331
law 7337
subst 7334 7330 7108 7336 7338
addS 7108 0
law 7340
subst 7329 7331 7326 7339 7341
refl 7321
law 7343
subst 7328 7321 7326 7342 7344
= 7099 193
refl 402
law 7347
subst 7346 70 7108 7232 7348
subst 7320 7326 7321 7345 7349
subst 7320 7321 7117 7325 7350
refl 7317
law 7352
subst 7319 402 7117 7351 7353
* 1 7099
= 7113 7355
= 7112 1
+ 5766 51
spec 7174 51 7175
s 5766
+ 5744 51
= 1 7361
= 7361 1
+ 5766 0
s 7364
+ 5744 0
s 7366
= 7367 193
add0 5766
law 7369
refl 7365
law 7371
subst 7368 7364 5766 7370 7372
addS 5766 0
law 7374
subst 7363 7365 7360 7373 7375
refl 7358
law 7377
subst 7362 7358 7360 7376 7378
= 7112 193
spec 7230 5 7231
refl 407
law 7382
subst 7380 69 5766 7381 7383
subst 7357 7360 7358 7379 7384
subst 7357 7358 7116 7359 7385
refl 408
law 7387
subst 7356 407 7116 7386 7388
subst 7115 7317 7118 7354 7389
subst 7115 7118 7111 7316 7390
subst 7114 408 7111 7391 7388
+ 7110 51
+ 5742 5744
+ 7125 7394
+ 7395 51
= 7396 1
+ 51 7109
+ 7107 7398
+ 7125 216
+ 51 7134
= 7400 7401
* 17 5772
+ 7403 8
+ 7403 1
+ 5 7405
= 7404 7406
all 7407
spec 34 7107 937
spec 7408 51 7409
spec 7402 7109 7410
+ 7109 51
+ 7107 7412
+ 7394 51
+ 7125 7414
= 7415 7134
= 7414 1
+ 7108 7116
+ 5742 216
= 7419 7151
spec 7143 51 7144
spec 7420 5766 7421
+ 7108 7358
+ 5742 7361
= 7424 7136
refl 7423
law 7426
subst 7425 7358 7116 7359 7427
+ 7394 1
+ 5742 7172
= 7429 7430
+ 5767 5
+ 7432 1
= 7433 7139
all 7434
spec 23 7108 937
spec 7435 5766 7436
spec 7431 51 7437
subst 7417 7423 7418 7428 7438
subst 7417 7418 7398 7422 7439
refl 7413
law 7441
subst 7416 7412 7398 7440 7442
+ 7395 1
+ 7125 7429
= 7444 7445
+ 7403 5
+ 7447 1
= 7448 7404
all 7449
spec 23 7107 937
spec 7450 7109 7451
spec 7446 51 7452
subst 7397 7413 7399 7443 7453
subst 7397 7399 7111 7411 7454
s 7110
= 1 7396
+ 7110 0
s 7458
+ 7395 0
s 7460
= 7461 193
add0 7110
law 7463
refl 7459
law 7465
subst 7462 7458 7110 7464 7466
addS 7110 0
law 7468
subst 7397 7459 7456 7467 7469
refl 7393
law 7471
subst 7457 7393 7456 7470 7472
= 7103 193
= 7102 1
* 1 5766
+ 7476 5
+ 1 7477
* 17 7478
* 5 5744
+ 7480 17
+ 5 7481
* 112 7482
= 7483 1
* 17 7477
+ 70 7485
* 112 7481
+ 148 7487
= 7488 1
+ 7108 7485
+ 5742 7487
= 7491 7136
= 7487 1
* 17 7476
+ 7494 69
* 112 7480
+ 7496 348
= 7497 1
+ 7107 69
+ 7125 348
= 7500 7134
refl 7499
law 7502
subst 7501 69 5766 7381 7503
+ 1 348
= 7497 7505
= 7496 1
* 17 5766
* 1 7508
* 5 6460
= 7510 59
= 6460 1
* 5766 17
spec 7246 17 7247
* 69 17
= 6466 6260
refl 7515
law 7517
subst 7516 69 5766 7381 7518
= 1 6466
* 348 1
* 112 70
= 7521 7522
spec 6003 5 6004
spec 7523 17 7524
subst 7520 7515 7508 7525 7518
subst 7512 7515 7513 7519 7526
subst 7512 7513 7106 7514 7527
refl 7509
law 7529
subst 7511 7508 7106 7528 7530
* 7108 5766
spec 7224 5766 7225
* 70 5766
* 148 5744
= 7535 5745
refl 7534
law 7537
subst 7536 70 7108 7232 7538
= 1 7535
spec 7207 5766 7237
subst 7540 7534 7494 7541 7538
subst 7507 7534 7532 7539 7542
subst 7507 7532 7509 7533 7543
subst 7507 7509 7107 7531 7544
refl 7495
law 7546
subst 7506 7494 7107 7545 7547
subst 7498 7499 7123 7504 7548
+ 7480 1
* 112 7550
+ 7496 238
= 7551 7552
spec 5970 7476 5971
spec 7553 5 7554
subst 7493 7495 7123 7549 7555
refl 7490
law 7557
subst 7492 7485 7123 7556 7558
+ 1 7487
= 7488 7560
refl 7486
law 7562
subst 7561 70 7108 7232 7563
subst 7489 7490 7129 7559 7564
spec 5970 1 5971
spec 5125 7477 7566
subst 7484 7486 7129 7565 7567
subst 7484 7129 7110 7146 7568
= 7102 238
= 7101 1
+ 7477 1
+ 7481 5
= 7573 1
+ 7476 13
+ 7480 8
+ 5 7550
= 7576 7577
* 17 5769
+ 7579 8
+ 7579 1
+ 5 7581
= 7580 7582
all 7583
spec 34 7476 937
spec 7584 1 7585
spec 7578 5 7586
+ 7476 8
+ 7480 18
= 7589 7550
refl 7588
law 7591
subst 7590 8 13 2043 7592
+ 7481 1
+ 7480 25
= 7594 7595
+ 7579 5
+ 7597 1
= 7598 7580
all 7599
spec 23 7476 937
spec 7600 5 7601
spec 7596 1 7602
subst 7574 7588 7575 7593 7603
subst 7574 7575 7478 7587 7604
= 7101 13
= 7100 1
* 5 7117
* 17 7120
= 7609 1
+ 5 7476
spec 2041 7476 2042
* 5 7108
+ 5109 7613
* 17 5742
+ 5112 7615
= 7616 1
+ 5 7613
+ 17 7615
= 7619 25
= 7615 1
* 64 17
spec 6073 17 6074
* 59 17
* 69 112
= 7625 6260
refl 7624
law 7627
subst 7626 59 64 7200 7628
= 1 7625
spec 84 17 7210
subst 7630 7624 7613 7631 7628
subst 7621 7624 7622 7629 7632
subst 7621 7622 7476 7623 7633
refl 7618
law 7635
subst 7620 7613 7476 7634 7636
+ 1 7615
= 7616 7638
refl 7614
law 7640
subst 7639 5109 5 5135 7641
subst 7617 7618 7611 7637 7642
spec 5142 7108 5143
subst 7610 7614 7611 7643 7644
subst 7610 7611 7477 7612 7645
= 7100 70
refl 403
law 7648
subst 7647 402 7117 7351 7649
subst 7607 7608 7477 7646 7650
refl 404
law 7652
subst 7606 403 7477 7651 7653
subst 7571 7572 7478 7605 7654
refl 405
law 7656
subst 7570 404 7478 7655 7657
subst 7475 7479 7110 7569 7658
refl 406
law 7660
subst 7474 405 7110 7659 7661
subst 7104 7456 7393 7473 7662
subst 7104 7393 7111 7455 7663
subst 7104 7111 408 7392 7664
gen 7665
gen 7666
gen 7667
mp 412 7098 7668
intro 7669
* 2848 5
* 967 1
s 7672
= 7671 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
= 58 364
imp 7681 89
all 7682
spec 3185 193 937
spec 220 1 937
mp 220 7684 7685
imp 635 186
imp 2997 7687
spec 6750 17 6751
spec 7688 112 7689
+ 193 5
= 7691 17
spec 421 5 937
+ 6 17
= 7694 1
+ 51 13
+ 168 5
= 1 7697
= 7697 1
+ 51 17
+ 7700 5
= 7701 1
+ 51 18
= 7703 216
refl 6603
law 7705
subst 7704 8 13 2043 7706
+ 7700 1
+ 51 25
= 7708 7709
spec 7155 5 7156
spec 7710 1 7711
subst 7702 6603 7696 7707 7712
= 7697 13
= 168 1
+ 5 51
spec 2041 51 2042
+ 17 51
= 1 7718
= 7718 1
+ 5 0
s 7721
+ 17 0
s 7723
= 7724 193
add0 5
law 7726
refl 7722
law 7728
subst 7725 7721 5 7727 7729
addS 5 0
law 7731
subst 7720 7722 6 7730 7732
refl 7716
law 7734
subst 7719 7716 6 7733 7735
subst 7715 7716 5277 7717 7736
refl 7
law 7738
subst 7714 6 5277 7737 7739
subst 7699 7153 7696 7713 7740
subst 7698 7 7696 7741 7739
+ 216 5
spec 7155 1 7156
spec 7154 5 7744
= 7694 42
= 6 1
+ 1 51
spec 15 1 937
spec 14 51 7749
= 1 7716
= 7716 1
+ 1 0
s 7753
= 7722 193
add0 1
law 7756
refl 7754
law 7758
subst 7755 7753 1 7757 7759
addS 1 0
law 7761
subst 7752 7754 193 7760 7762
refl 7748
law 7764
subst 7751 7748 193 7763 7765
subst 7747 7748 216 7750 7766
refl 7691
law 7768
subst 7746 193 216 7767 7769
subst 7695 7743 7696 7745 7770
subst 7695 7696 7 7742 7771
subst 7695 7 17 937 7772
mp 7692 7693 7773
intro 7774
mp 423 7690 7775
mp 889 7776 937
mp 4460 7686 7777
* 748 5
s 7021
= 7779 7780
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
* 2848 1
* 2847 2847
* 2847 7789
s 7790
= 7788 7791
imp 7792 89
all 7793
= 216 2847
imp 7795 89
all 7796
imp 7797 89
spec 346 380 937
= 216 568
imp 7800 89
all 7801
imp 7802 89
imp 229 7803
imp 4635 7804
spec 236 168 937
spec 7805 364 7806
mp 4631 7807 4667
mp 3229 7808 937
mp 7798 7799 7809
* 1056 5
s 7006
= 7811 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
* 561 17
* 561 747
* 7820 7821
+ 7822 5
* 748 7823
= 7824 7780
imp 7825 89
all 7826
imp 7827 89
* 283 5
* 283 2847
* 7829 7830
+ 7831 1
spec 7817 7832 937
* 2848 7832
* 967 7831
s 7835
= 7834 7836
spec 7826 7831 937
= 7824 1
* 2848 7831
+ 7840 7788
* 748 7822
+ 7842 7779
= 7843 1
+ 7840 7791
* 747 747
* 747 7846
s 7847
+ 7842 7848
= 7849 1
* 513 7831
s 7851
+ 7840 7852
* 890 7822
s 7854
+ 7842 7855
= 7856 1
+ 2848 513
* 7858 7831
s 7859
+ 748 890
* 7861 7822
s 7862
* 1 7822
s 7864
= 7863 7865
= 1 1005
= 1005 1
+ 283 168
* 7869 512
s 7870
+ 561 283
* 7872 519
s 7873
= 7874 1
+ 2847 513
s 7876
= 1 7861
+ 748 1
+ 747 1
s 7880
= 7879 7881
spec 11 2847 937
spec 7882 513 7883
refl 7858
law 7885
subst 7878 7858 7877 7884 7886
= 7874 193
* 7872 1
+ 571 288
= 7889 7890
+ 563 5
* 7892 1
+ 3876 59
= 7893 7894
all 7895
spec 80 283 937
spec 7896 168 7897
spec 7891 512 7898
refl 7871
law 7900
subst 7888 7870 7876 7899 7901
subst 7875 7877 7858 7887 7902
* 1 519
s 7904
= 1005 7905
+ 283 17
s 7907
= 1 7872
addS 283 17
law 7910
refl 7869
law 7912
subst 7909 7869 7908 7911 7913
= 563 193
+ 561 112
= 1 7916
refl 7907
law 7918
subst 7917 7907 127 937 7919
refl 561
law 7921
subst 7915 127 7907 7920 7922
subst 5289 7908 7869 7914 7923
refl 967
law 7925
subst 7906 561 7869 7924 7926
subst 7868 7871 7858 7903 7927
subst 7867 967 7858 7928 7926
refl 7860
law 7930
subst 7866 7858 967 7929 7931
+ 7840 7851
s 7933
+ 7842 7854
s 7935
= 7936 193
= 1 7862
* 7861 1
* 748 1
* 890 1
+ 7940 7941
= 7939 7942
+ 1056 5
* 7944 1
* 1056 1
+ 7946 59
= 7945 7947
all 7948
spec 80 2848 937
spec 7949 513 7950
spec 7943 7831 7951
refl 7859
law 7953
subst 7938 7859 7933 7952 7954
refl 7934
law 7956
subst 7937 7933 7859 7955 7957
addS 7840 7851
law 7959
subst 7857 7934 7860 7958 7960
subst 7857 7860 7836 7932 7961
+ 7842 193
= 7849 7963
= 1 7854
= 7854 1
* 168 7829
* 512 7830
* 7967 7968
* 519 7821
* 1 7970
= 7971 7847
* 283 7820
= 1 7973
= 7973 1
* 168 5
* 283 7976
* 283 17
* 561 7978
= 7979 571
refl 7977
law 7981
subst 7980 7976 512 937 7982
+ 7480 5742
+ 5766 7984
+ 5 7985
= 1 7979
= 7979 1
+ 5 5766
* 5911 7989
* 5258 5749
= 7991 1
+ 7989 7984
+ 5749 1
+ 17 7172
= 7994 7995
spec 2075 5766 2076
spec 7996 7984 7997
* 51 7989
* 112 7989
+ 7999 8000
* 51 5749
* 127 5749
+ 8002 8003
= 8004 1
+ 7989 8000
+ 5749 8003
= 8007 7994
= 8003 1
+ 5742 7480
+ 1 5767
= 7140 8011
spec 15 5742 937
spec 8012 7480 8013
* 112 5766
+ 148 8015
* 127 5744
+ 146 8017
= 8018 1
+ 5742 8015
+ 5767 8017
= 8021 7140
= 8017 1
* 5 348
* 17 5737
= 8025 70
refl 8024
law 8027
subst 8026 348 5744 6165 8028
* 5742 17
* 5767 1
* 17 5613
= 8031 8032
spec 7208 112 7209
spec 8033 17 8034
* 148 17
* 146 112
= 8037 6260
refl 8036
law 8039
subst 8038 148 5742 6501 8040
= 1 8037
* 146 1
* 127 70
= 8043 8044
spec 6476 5 6477
spec 8045 17 8046
subst 8042 8036 8015 8047 8040
subst 8023 8036 8030 8041 8048
subst 8023 8030 8024 8035 8049
subst 8023 8024 7480 8029 8050
refl 8020
law 8052
subst 8022 8015 7480 8051 8053
+ 1 8017
= 8018 8055
refl 8016
law 8057
subst 8056 148 5742 6501 8058
subst 8019 8020 8010 8054 8059
* 127 25
+ 146 5613
= 8061 8062
* 364 8
+ 5615 5274
= 8064 8065
all 8066
spec 74 112 937
spec 8067 5 8068
spec 8063 5766 8069
subst 8009 8016 8010 8060 8070
subst 8009 8010 7984 8014 8071
refl 8006
law 8073
subst 8008 8000 7984 8072 8074
+ 1 8003
= 8004 8076
= 8002 1
* 51 5766
+ 5575 8079
+ 4646 6547
= 8081 1
+ 5 8079
+ 17 6547
= 8084 25
spec 56 5766 937
refl 8083
law 8087
subst 8085 8079 5766 8086 8088
+ 1 6547
= 8081 8090
refl 8080
law 8092
subst 8091 5575 5 6561 8093
subst 8082 8083 7989 8089 8094
spec 6568 5766 6574
subst 8078 8080 7989 8095 8096
refl 8001
law 8098
subst 8077 7999 7989 8097 8099
subst 8005 8006 7993 8075 8100
spec 6669 7989 6670
subst 7992 8001 7993 8101 8102
subst 7992 7993 7986 7998 8103
* 5911 7976
* 5258 7978
= 8106 6667
= 7978 1
* 7700 5
* 5911 17
= 8110 1
+ 5575 69
+ 4646 348
= 8113 1
+ 5 69
+ 17 348
= 8116 25
refl 8115
law 8118
subst 8117 69 5766 7381 8119
= 8113 7505
refl 8112
law 8122
subst 8121 5575 5 6561 8123
subst 8114 8115 7989 8120 8124
= 6648 6651
spec 5281 17 5282
spec 8126 5 8127
subst 8111 8112 7989 8125 8128
= 7978 7108
= 283 1
spec 2778 51 2779
= 1 6119
= 6119 1
= 6124 193
add0 17
law 8136
refl 7724
law 8138
subst 8135 7723 17 8137 8139
addS 17 0
law 8141
subst 8134 7724 168 8140 8142
refl 7718
law 8144
subst 8133 7718 168 8143 8145
subst 8131 7718 7700 8132 8146
refl 7976
law 8148
subst 8130 168 7700 8147 8149
subst 8108 8109 7989 8129 8150
refl 8105
law 8152
subst 8107 7976 7989 8151 8153
* 1 7978
= 7979 8155
subst 8156 283 5911 6137 7982
subst 7988 8105 7990 8154 8157
subst 7988 7990 7986 8104 8158
subst 7987 7977 7986 8159 7982
+ 5 5742
* 7700 8161
+ 17 5767
* 5911 8163
= 8164 1
+ 5766 7480
+ 8161 8166
+ 5744 7579
+ 8163 8168
= 8169 1
+ 5742 8166
+ 5 8171
+ 5767 8168
+ 17 8173
= 8174 25
= 8173 1
+ 5766 8010
+ 5767 7579
+ 5744 8178
= 8179 7172
refl 8177
law 8181
subst 8180 8010 7984 8014 8182
+ 5767 7172
+ 5744 7140
= 8184 8185
+ 5882 8
+ 5882 1
+ 5 8188
= 8187 8189
all 8190
spec 34 5742 937
spec 8191 5766 8192
spec 8186 7480 8193
subst 8176 8177 7985 8183 8194
refl 8172
law 8196
subst 8175 8171 7985 8195 8197
+ 8163 1
+ 17 7140
= 8199 8200
spec 2075 5742 2076
spec 8201 8166 8202
subst 8170 8172 7986 8198 8203
* 51 8161
* 17 8161
+ 8205 8206
* 51 8163
* 112 8163
+ 8208 8209
= 8210 1
+ 8161 8206
+ 8163 8209
= 8213 8199
= 8209 1
+ 69 7615
* 112 5767
+ 348 8217
= 8218 1
+ 5766 7615
+ 5744 8217
= 8221 7172
= 8217 1
* 5766 112
spec 7246 112 7247
* 348 127
= 8226 5605
refl 7625
law 8228
subst 8227 69 5766 7381 8229
= 1 8226
spec 7523 112 7524
subst 8231 7625 7615 8232 8229
subst 8223 7625 8224 8230 8233
subst 8223 8224 7480 8225 8234
refl 8220
law 8236
subst 8222 7615 7480 8235 8237
+ 1 8217
= 8218 8239
refl 8216
law 8241
subst 8240 69 5766 7381 8242
subst 8219 8220 8166 8238 8243
* 112 25
+ 348 238
= 8245 8246
spec 5970 5 5971
spec 8247 5742 8248
subst 8215 8216 8166 8244 8249
refl 8212
law 8251
subst 8214 8206 8166 8250 8252
+ 1 8209
= 8210 8254
= 8208 1
+ 5575 7283
* 51 5767
+ 4646 8258
= 8259 1
+ 5 7283
+ 17 8258
= 8262 25
spec 56 5742 937
refl 8261
law 8265
subst 8263 7283 5742 8264 8266
+ 1 8258
= 8259 8268
refl 8257
law 8270
subst 8269 5575 5 6561 8271
subst 8260 8261 8161 8267 8272
spec 6568 5742 6574
subst 8256 8257 8161 8273 8274
refl 8207
law 8276
subst 8255 8205 8161 8275 8277
subst 8211 8212 8167 8253 8278
spec 8126 8161 8127
subst 8165 8207 8167 8279 8280
subst 8165 8167 7986 8204 8281
* 7700 7829
* 5911 7820
= 8284 6648
= 7820 1
* 5911 5
* 5258 17
= 8288 1
+ 5575 148
+ 4646 146
= 8291 1
+ 5 148
+ 17 146
= 8294 25
refl 8293
law 8296
subst 8295 148 5742 6501 8297
+ 1 146
= 8291 8299
refl 8290
law 8301
subst 8300 5575 5 6561 8302
subst 8292 8293 8161 8298 8303
spec 6669 5 6670
subst 8289 8290 8161 8304 8305
= 7820 7108
refl 7829
law 8308
subst 8307 283 5911 6137 8309
subst 8286 8287 8161 8306 8310
refl 8283
law 8312
subst 8285 7829 8161 8311 8313
* 1 7820
= 7973 8315
refl 7967
law 8317
subst 8316 168 7700 8147 8318
subst 7975 8283 8162 8314 8319
subst 7975 8162 7986 8282 8320
subst 7975 7986 7977 8160 8321
subst 7975 7977 2847 7983 8322
subst 7974 7967 2847 8323 8318
* 747 1
= 8325 7847
= 1 7970
= 7970 1
* 512 283
* 8329 2847
* 519 561
* 8331 747
* 1 747
= 8332 8333
* 519 1
= 8335 7904
spec 66 512 937
spec 8336 283 8337
refl 8330
law 8339
subst 8334 8329 2847 8338 8340
= 1 8332
* 8331 1
* 519 571
= 8343 8344
* 690 5
* 8346 1
* 690 59
= 8347 8348
all 8349
spec 86 512 937
spec 8350 283 8351
spec 8345 2847 8352
subst 8342 8330 7968 8353 8340
subst 8328 8330 7789 8341 8354
refl 7968
law 8356
subst 8327 7968 7789 8355 8357
refl 7790
law 8359
subst 8326 7789 7968 8358 8360
subst 7972 2847 7967 8324 8361
* 7820 1
* 890 8363
* 7973 8335
= 8364 8365
* 951 59
* 690 1
* 568 8368
= 8367 8369
all 8370
* 3872 59
* 2420 70
= 8372 8373
all 8374
all 8375
spec 354 168 937
spec 8376 512 8377
spec 8371 7829 8378
spec 8366 7830 8379
subst 7966 7969 7790 8362 8380
refl 7851
law 8382
subst 7965 7851 7790 8381 8383
refl 7845
law 8385
subst 7964 7790 7851 8384 8386
subst 7850 7853 7836 7962 8387
+ 7842 1
= 7843 8389
refl 7841
law 8391
subst 8390 7788 7791 937 8392
subst 7844 7845 7836 8388 8393
+ 7822 1
* 748 8395
+ 7842 7940
= 8396 8397
* 1056 8
+ 7811 7946
= 8399 8400
all 8401
spec 74 2848 937
spec 8402 7831 8403
spec 8398 1 8404
subst 7839 7841 7836 8394 8405
mp 7837 7838 8406
intro 8407
mp 7828 7833 8408
intro 8409
mp 7819 937 8410
intro 8411
gen 8412
mp 7794 7810 8413
intro 8414
dne 8415
mp 7787 937 8416
intro 8417
gen 8418
mp 7683 7778 8419
intro 8420
dne 8421
mp 7680 937 8422
intro 8423
gen 8424
mp 378 937 8425
intro 8426
dne 8427
intro 8428
intro 8429
intro 8430
intro 8431
gen 8432
gen 8433
gen 8434
gen 8435
mp 401 7670 8436
intro 8437
* 5737 69
= 8439 1
* 112 83
* 112 69
* 127 8442
= 8443 1
* 112 6072
* 146 148
= 1 8446
spec 8045 70 8046
refl 350
law 8449
subst 8447 350 8445 8448 8450
= 8443 5613
= 8442 1
* 17 148
= 1 8454
= 8454 1
= 8454 70
refl 6072
law 8458
subst 8457 70 7108 7232 8459
subst 8456 7613 7476 7634 8460
subst 8455 6072 7476 8461 8459
* 17 64
= 8015 1
* 1 69
= 8024 59
refl 8465
law 8467
subst 8466 69 5766 7381 8468
* 7108 5
spec 7224 5 7225
* 70 5
= 8036 7108
refl 8472
law 8474
subst 8473 70 7108 7232 8475
= 1 8036
spec 7207 5 7237
subst 8477 8472 8463 8478 8475
subst 8464 8472 8470 8476 8479
subst 8464 8470 8465 8471 8480
subst 8464 8465 7476 8469 8481
= 8442 238
refl 83
law 8484
subst 8483 59 64 7200 8485
subst 8453 8463 7476 8482 8486
subst 8453 7476 6072 8462 8487
refl 8441
law 8489
subst 8452 83 6072 8488 8490
subst 8444 8445 350 8451 8491
spec 6475 59 6478
subst 8440 8441 350 8492 8493
gen 8494
gen 8495
gen 8496
gen 8497
mp 355 8438 8498
intro 8499
spec 337 1 937
mp 229 8501 937
* 168 1
* 17 7105
s 8504
= 8503 8505
imp 8506 89
all 8507
imp 8508 89
s 59
* 6 8510
= 8511 341
spec 8507 8510 937
s 64
* 193 8514
* 1 1
* 1 8516
s 8517
= 8515 8518
subst 3475 5 193 937 3477
s 6
* 6 5
s 8522
* 8521 8523
= 8524 1
+ 8516 8517
+ 8516 8526
+ 8516 8527
+ 1 8528
+ 1 8529
+ 1 8530
+ 51 8531
+ 51 8532
* 193 193
* 193 8534
s 8535
* 6 6
* 6 8537
s 8538
= 1 8539
= 8539 1
+ 8532 51
+ 339 340
+ 339 8543
+ 339 8544
+ 5 8545
+ 5 8546
+ 5 8547
+ 51 8548
+ 8549 51
= 8550 1
+ 8531 51
+ 51 8552
+ 8548 51
+ 51 8554
= 8555 216
= 8554 1
+ 51 8530
+ 1 8558
spec 6604 8530 6606
+ 8530 51
+ 1 8561
+ 8547 51
+ 5 8563
= 8564 8
= 8563 1
+ 51 8529
+ 1 8567
spec 6604 8529 6606
+ 8529 51
+ 1 8570
+ 8546 51
+ 5 8572
= 8573 8
= 8572 1
+ 51 8528
+ 1 8576
spec 6604 8528 6606
+ 8528 51
+ 1 8579
+ 8545 51
+ 5 8581
= 8582 8
= 8581 1
+ 51 8527
+ 8516 8585
+ 339 216
+ 339 1
+ 51 8588
= 8587 8589
+ 7105 8
+ 7105 1
+ 5 8592
= 8591 8593
all 8594
spec 34 8516 937
spec 8595 51 8596
spec 8590 8527 8597
+ 8527 51
+ 8516 8599
+ 8544 51
+ 339 8601
= 8602 8588
= 8601 1
+ 51 8526
+ 8516 8605
spec 8590 8526 8597
+ 8526 51
+ 8516 8608
+ 8543 51
+ 339 8610
= 8611 8588
= 8610 1
+ 51 8517
+ 8516 8614
spec 8590 8517 8597
+ 8517 51
+ 8516 8617
+ 340 51
+ 339 8619
= 8620 8588
+ 340 1
+ 1 340
= 8622 8623
spec 15 8517 937
spec 8624 51 8625
refl 8618
law 8627
subst 8621 8617 8614 8626 8628
+ 8543 1
+ 339 8622
= 8630 8631
+ 7105 5
+ 8633 1
= 8634 8591
all 8635
spec 23 8516 937
spec 8636 8517 8637
spec 8632 51 8638
subst 8613 8618 8615 8629 8639
subst 8613 8615 8605 8616 8640
refl 8609
law 8642
subst 8612 8608 8605 8641 8643
+ 8544 1
+ 339 8630
= 8645 8646
spec 8636 8526 8637
spec 8647 51 8648
subst 8604 8609 8606 8644 8649
subst 8604 8606 8585 8607 8650
refl 8600
law 8652
subst 8603 8599 8585 8651 8653
+ 8545 1
+ 339 8645
= 8655 8656
spec 8636 8527 8637
spec 8657 51 8658
subst 8584 8600 8586 8654 8659
subst 8584 8586 8576 8598 8660
refl 8580
law 8662
subst 8583 8579 8576 8661 8663
+ 8546 1
+ 5 8655
= 8665 8666
spec 22 8528 5059
spec 8667 51 8668
subst 8575 8580 8577 8664 8669
subst 8575 8577 8567 8578 8670
refl 8571
law 8672
subst 8574 8570 8567 8671 8673
+ 8547 1
+ 5 8665
= 8675 8676
spec 22 8529 5059
spec 8677 51 8678
subst 8566 8571 8568 8674 8679
subst 8566 8568 8558 8569 8680
refl 8562
law 8682
subst 8565 8561 8558 8681 8683
+ 8548 1
+ 5 8675
= 8685 8686
spec 22 8530 5059
spec 8687 51 8688
subst 8557 8562 8559 8684 8689
subst 8557 8559 8532 8560 8690
refl 8553
law 8692
subst 8556 8552 8532 8691 8693
+ 8549 1
+ 51 8685
= 8695 8696
spec 7155 8531 7156
spec 8697 51 8698
subst 8551 8553 8533 8694 8699
s 8532
= 1 8550
+ 8532 0
s 8703
+ 8549 0
s 8705
= 8706 193
add0 8532
law 8708
refl 8704
law 8710
subst 8707 8703 8532 8709 8711
addS 8532 0
law 8713
subst 8551 8704 8701 8712 8714
refl 8542
law 8716
subst 8702 8542 8701 8715 8717
= 8539 193
= 8538 1
+ 1 8516
+ 1 8721
+ 51 8722
* 216 8723
+ 5 339
+ 5 8725
+ 51 8726
* 5277 8727
= 8728 1
+ 1 8527
+ 8723 8730
+ 5 8544
+ 8727 8732
= 8733 1
+ 8722 8730
+ 51 8735
+ 8726 8732
+ 51 8737
= 8738 216
= 8737 1
+ 8721 8730
+ 1 8741
+ 8725 8732
+ 5 8743
= 8744 8
= 8743 1
+ 8516 8730
+ 1 8747
+ 339 8732
+ 5 8749
= 8750 8
+ 339 8
+ 5 8588
= 8752 8753
spec 8595 1 8596
spec 8754 8527 8755
refl 8748
law 8757
subst 8751 8747 8529 8756 8758
+ 8725 1
= 8760 8753
spec 22 8516 5059
spec 8761 8730 8762
subst 8746 8748 8530 8759 8763
refl 8742
law 8765
subst 8745 8741 8530 8764 8766
+ 8726 1
+ 5 8760
= 8768 8769
spec 22 8721 5059
spec 8770 8730 8771
subst 8740 8742 8531 8767 8772
refl 8736
law 8774
subst 8739 8735 8531 8773 8775
+ 8727 1
+ 51 8768
= 8777 8778
spec 7155 8722 7156
spec 8779 8730 8780
subst 8734 8736 8532 8776 8781
* 51 8723
* 1 8723
+ 8783 8784
* 51 8727
* 5 8727
+ 8786 8787
= 8788 1
+ 8723 8784
+ 8727 8787
= 8791 8777
= 8787 1
* 1 8722
+ 52 8794
* 5 8726
+ 5109 8796
= 8797 1
+ 1 8794
+ 5 8796
= 8800 8
= 8796 1
* 1 8721
+ 8516 8803
* 5 8725
+ 339 8805
= 8806 8588
* 5 8
+ 339 59
= 8808 8809
spec 73 1 5163
spec 8810 8516 8811
refl 8804
law 8813
subst 8807 8803 8526 8812 8814
spec 8810 8721 8811
subst 8802 8804 8527 8815 8816
refl 8799
law 8818
subst 8801 8794 8527 8817 8819
+ 1 8796
= 8797 8821
refl 8795
law 8823
subst 8822 52 1 5171 8824
subst 8798 8799 8730 8820 8825
spec 5178 8722 5179
subst 8793 8795 8730 8826 8827
refl 8790
law 8829
subst 8792 8784 8730 8828 8830
+ 1 8787
= 8788 8832
= 8786 1
* 51 8722
+ 7280 8835
* 51 8726
+ 7280 8837
= 8838 1
+ 51 8835
+ 51 8837
= 8841 216
= 8837 1
* 51 8721
+ 55 8844
* 51 8725
+ 5575 8846
= 8847 1
+ 1 8844
+ 5 8846
= 8850 8
= 8846 1
* 51 8516
+ 55 8853
* 51 339
+ 5575 8855
= 8856 1
+ 1 8853
+ 5 8855
= 8859 8
spec 56 8516 937
refl 8858
law 8862
subst 8860 8853 8516 8861 8863
+ 1 8855
= 8856 8865
refl 8854
law 8867
subst 8866 55 1 5672 8868
subst 8857 8858 8721 8864 8869
spec 6572 1 6573
spec 6571 8516 8871
subst 8852 8854 8721 8870 8872
refl 8849
law 8874
subst 8851 8844 8721 8873 8875
+ 1 8846
= 8847 8877
refl 8845
law 8879
subst 8878 55 1 5672 8880
subst 8848 8849 8722 8876 8881
spec 6571 8721 8871
subst 8843 8845 8722 8882 8883
refl 8840
law 8885
subst 8842 8835 8722 8884 8886
+ 1 8837
= 8838 8888
refl 8836
law 8890
subst 8889 7280 51 7295 8891
subst 8839 8840 8723 8887 8892
spec 7302 8722 7303
subst 8834 8836 8723 8893 8894
refl 8785
law 8896
subst 8833 8783 8723 8895 8897
subst 8789 8790 8731 8831 8898
spec 5281 1 5282
spec 5280 8723 8900
subst 8729 8785 8731 8899 8901
subst 8729 8731 8532 8782 8902
* 216 8534
* 5277 8537
= 8905 5278
= 8537 1
* 216 216
* 5277 5277
= 8909 1
+ 216 8721
spec 7154 8721 7744
* 1 216
+ 7300 8913
* 51 5277
* 5 5277
+ 8915 8916
= 8917 1
+ 216 8913
+ 5277 8916
= 8920 7153
= 8916 1
+ 52 8516
+ 5109 339
+ 1 339
= 8924 8925
refl 8923
law 8927
subst 8926 52 1 5171 8928
spec 5178 1 5179
subst 8922 8923 8721 8929 8930
refl 8919
law 8932
subst 8921 8913 8721 8931 8933
+ 1 8916
= 8917 8935
= 8915 1
+ 7280 5575
= 8938 1
+ 51 55
+ 51 5575
= 8941 216
refl 8940
law 8943
subst 8942 55 1 5672 8944
+ 1 5575
= 8938 8946
refl 7301
law 8948
subst 8947 7280 51 7295 8949
subst 8939 8940 216 8945 8950
spec 7302 1 7303
subst 8937 7301 216 8951 8952
refl 8914
law 8954
subst 8936 7300 216 8953 8955
subst 8918 8919 8911 8934 8956
spec 5280 216 8900
subst 8910 8914 8911 8957 8958
subst 8910 8911 8723 8912 8959
* 216 193
* 5277 6
= 8962 5278
refl 8961
law 8964
subst 8963 193 216 7767 8965
* 1 6
= 8537 8967
refl 8534
law 8969
subst 8968 193 216 7767 8970
subst 8907 8961 8908 8966 8971
subst 8907 8908 8723 8960 8972
refl 8904
law 8974
subst 8906 8534 8723 8973 8975
* 1 8537
= 8538 8977
refl 8535
law 8979
subst 8978 193 216 7767 8980
subst 8720 8904 8724 8976 8981
subst 8720 8724 8532 8903 8982
refl 8536
law 8984
subst 8719 8535 8532 8983 8985
subst 8541 8701 8542 8718 8986
subst 8541 8542 8533 8700 8987
subst 8540 8536 8533 8988 8985
+ 51 216
+ 51 8721
* 8990 8991
+ 51 5277
+ 51 8725
* 8993 8994
= 8995 1
+ 1 8730
+ 51 8997
+ 8991 8998
+ 5 8732
+ 51 9000
+ 8994 9001
= 9002 1
+ 8721 8998
+ 51 9004
+ 8725 9001
+ 51 9006
= 9007 216
= 9006 1
+ 8516 8998
+ 1 9010
+ 339 9001
+ 5 9012
= 9013 8
= 9012 1
+ 8516 8997
+ 51 9016
+ 339 9000
+ 51 9018
= 9019 216
= 9018 1
spec 8754 8730 8755
subst 9021 8748 8530 8759 9022
refl 9017
law 9024
subst 9020 9016 8530 9023 9025
spec 8590 8997 8597
subst 9015 9017 8558 9026 9027
refl 9011
law 9029
subst 9014 9010 8558 9028 9030
spec 8761 8998 8762
subst 9009 9011 8559 9031 9032
subst 9009 8559 8532 8560 9033
refl 9005
law 9035
subst 9008 9004 8532 9034 9036
+ 8994 1
+ 51 8760
= 9038 9039
spec 7155 8721 7156
spec 9040 8998 9041
subst 9003 9005 8533 9037 9042
* 51 8991
* 216 8991
+ 9044 9045
* 51 8994
* 5277 8994
+ 9047 9048
= 9049 1
+ 8991 9045
+ 8994 9048
= 9052 9038
= 9048 1
+ 1 8526
+ 8991 9055
+ 5 8543
+ 8994 9057
= 9058 1
+ 8721 9055
+ 51 9060
+ 8725 9057
+ 51 9062
= 9063 216
= 9062 1
+ 8516 9055
+ 1 9066
+ 339 9057
+ 5 9068
= 9069 8
spec 8754 8526 8755
refl 9067
law 9072
subst 9070 9066 8730 9071 9073
spec 8761 9055 8762
subst 9065 9067 8997 9074 9075
refl 9061
law 9077
subst 9064 9060 8997 9076 9078
spec 9040 9055 9041
subst 9059 9061 8998 9079 9080
* 1 8991
+ 9044 9082
* 5 8994
+ 9047 9084
= 9085 1
+ 8991 9082
+ 8994 9084
= 9088 9038
= 9084 1
+ 52 8803
+ 5109 8805
= 9092 1
+ 1 8803
+ 5 8805
= 9095 8
refl 9094
law 9097
subst 9096 8803 8526 8812 9098
+ 1 8805
= 9092 9100
refl 9091
law 9102
subst 9101 52 1 5171 9103
subst 9093 9094 9055 9099 9104
spec 5178 8721 5179
subst 9090 9091 9055 9105 9106
refl 9087
law 9108
subst 9089 9082 9055 9107 9109
+ 1 9084
= 9085 9111
= 9047 1
+ 7280 8844
+ 7280 8846
= 9115 1
+ 51 8844
+ 51 8846
= 9118 216
refl 9117
law 9120
subst 9119 8844 8721 8873 9121
= 9115 8877
refl 9114
law 9124
subst 9123 7280 51 7295 9125
subst 9116 9117 8991 9122 9126
spec 7302 8721 7303
subst 9113 9114 8991 9127 9128
refl 9083
law 9130
subst 9112 9044 8991 9129 9131
subst 9086 9087 9056 9110 9132
spec 5280 8991 8900
subst 9054 9083 9056 9133 9134
subst 9054 9056 8998 9081 9135
refl 9051
law 9137
subst 9053 9045 8998 9136 9138
+ 1 9048
= 9049 9140
refl 9046
law 9142
subst 9141 9044 8991 9129 9143
subst 9050 9051 8999 9139 9144
* 8993 1
+ 55 5278
= 9146 9147
spec 5281 216 5282
spec 9148 8991 9149
subst 8996 9046 8999 9145 9150
subst 8996 8999 8533 9043 9151
* 193 1
s 9153
* 8990 9154
* 8993 8523
= 9156 9146
= 8523 1
+ 8721 51
+ 8725 51
= 9160 1
+ 51 8516
+ 1 9162
spec 6604 8516 6606
+ 8516 51
+ 1 9165
+ 339 51
+ 5 9167
= 9168 8
= 8588 8925
spec 15 8516 937
spec 9170 51 9171
refl 9166
law 9173
subst 9169 9165 9162 9172 9174
spec 8761 51 8762
subst 9161 9166 9163 9175 9176
subst 9161 9163 8991 9164 9177
s 8721
= 1 9160
+ 8721 0
s 9181
+ 8725 0
s 9183
= 9184 193
add0 8721
law 9186
refl 9182
law 9188
subst 9185 9181 8721 9187 9189
addS 8721 0
law 9191
subst 9161 9182 9179 9190 9192
refl 9159
law 9194
subst 9180 9159 9179 9193 9195
= 8523 193
= 8522 1
* 216 1
* 5277 5
= 9200 1
+ 55 8516
+ 5575 339
= 9203 8925
refl 9202
law 9205
subst 9204 55 1 5672 9206
spec 5280 1 8900
subst 9201 9202 8721 9207 9208
= 8522 64
refl 9153
law 9211
subst 9210 193 216 7767 9212
subst 9198 9199 8721 9209 9213
refl 9154
law 9215
subst 9197 9153 8721 9214 9216
subst 9158 9179 9159 9196 9217
subst 9158 9159 8991 9178 9218
refl 9155
law 9220
subst 9157 9154 8991 9219 9221
* 1 8523
= 8524 9223
s 193
= 8521 1
+ 216 51
+ 5277 51
= 9228 1
+ 51 7748
+ 51 7716
= 9231 216
refl 9230
law 9233
subst 9232 7748 216 7750 9234
spec 7154 51 7744
subst 9229 9230 8990 9235 9236
s 216
= 1 9228
+ 216 0
s 9240
+ 5277 0
s 9242
= 9243 193
add0 216
law 9245
refl 9241
law 9247
subst 9244 9240 216 9246 9248
addS 216 0
law 9250
subst 9229 9241 9238 9249 9251
refl 9227
law 9253
subst 9239 9227 9238 9252 9254
= 8521 193
refl 9225
law 9257
subst 9256 193 216 7767 9258
subst 9226 9238 9227 9255 9259
subst 9226 9227 8990 9237 9260
* 9225 9154
refl 9262
law 9263
subst 9224 9225 8990 9261 9264
subst 8525 9155 8992 9222 9265
subst 8525 8992 8533 9152 9266
subst 8525 8533 8536 8989 9267
subst 8519 193 5 8520 9268
mp 8512 8513 9269
intro 9270
mp 8509 937 9271
intro 9272
gen 9273
mp 196 8502 9274
intro 9275
dne 9276
intro 9277
gen 9278
mp 347 8500 9279
intro 9280
spec 198 1 937
= 0 1
imp 9283 89
imp 229 9284
spec 189 0 937
spec 9285 1 9286
mp 229 9287 937
subst 1219 1 0 937 1319
mp 9283 9288 9289
intro 9290
mp 192 9282 9291
intro 9292
gen 9293
mp 338 9281 9294
intro 9295
imp 316 89
all 9297
= 3681 17
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 616 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
* 193 5
spec 300 9309 937
spec 9308 17 9310
imp 624 89
all 9312
imp 9313 89
spec 9312 1 937
imp 3688 624
* 381 1
+ 9317 5
= 9318 512
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 2624 9323
imp 9324 89
imp 9325 3050
all 9326
= 309 519
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 307 9332
imp 9333 89
= 519 318
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 307 9339
imp 9340 89
imp 9334 9341
all 9342
all 9343
spec 329 112 937
spec 9344 17 9345
spec 9327 5 9346
spec 9316 1 9347
mp 316 9348 937
mp 325 9315 9349
intro 9350
mp 9314 937 9351
intro 9352
gen 9353
mp 9298 9311 9354
intro 9355
dne 9356
gen 9357
gen 9358
gen 9359
mp 336 9296 9360
intro 9361
mp 315 937 3811
intro 9363
dne 9364
mp 307 937 9365
mp 313 937 937
intro 9367
intro 9368
mp 315 937 9369
intro 9370
dne 9371
spec 464 1 937
= 1 3824
subst 9374 309 127 937 3835
subst 1215 309 318 3836 9375
mp 319 9373 9376
intro 9377
mp 466 937 9378
intro 9379
gen 9380
mp 312 9372 9381
intro 9382
dne 9383
mp 322 9366 9384
intro 9385
intro 9386
gen 9387
gen 9388
gen 9389
gen 9390
mp 330 9362 9391
intro 9392
= 289 168
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 287 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 299 9403
all 9404
+ 8503 5
= 9406 0
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 921 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
ind 299
+ 58 0
= 9418 0
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 220 9423
imp 9424 89
spec 9414 0 937
mp 220 937 7685
* 193 0
+ 9428 0
= 9429 0
spec 9420 0 937
* 6 0
+ 9432 0
= 9433 1
mul0 193
law 9435
add0 9428
law 9437
subst 9434 9428 0 9436 9438
mp 9430 9431 9439
intro 9440
mp 9422 9427 9441
intro 9442
mp 9425 9426 9443
intro 9444
mp 9416 9417 9445
+ 571 5
= 9447 283
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 6773 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
mp 293 937 937
intro 9458
intro 9459
mp 295 937 9460
intro 9461
dne 9462
+ 3876 5
= 9464 561
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
imp 6868 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
= 6 283
imp 9475 89
s 168
+ 9477 1
= 9478 561
imp 9479 89
all 9480
imp 9481 89
+ 571 168
= 9483 283
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
imp 9482 9488
imp 9489 89
spec 9472 6 937
imp 7715 89
+ 1139 1
= 9493 5
imp 9494 89
all 9495
imp 9496 89
imp 9492 9497
imp 3075 9498
spec 210 6 937
spec 9499 283 9500
mp 3018 9501 937
mp 9476 9502 937
mp 9482 937 9503
+ 288 6
= 9505 168
spec 9485 1 937
+ 568 168
= 9508 1
s 289
s 3858
= 9511 193
refl 9510
law 9513
subst 9512 289 17 937 9514
addS 288 5
law 9516
subst 9509 9510 168 9515 9517
mp 9506 9507 9518
intro 9519
mp 9487 9504 9520
intro 9521
mp 9490 9491 9522
intro 9523
mp 9474 937 9524
intro 9525
+ 571 0
= 9527 283
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 4635 9532
imp 9533 89
spec 9472 0 937
spec 220 112 937
mp 4635 937 9536
* 283 193
+ 9538 0
= 9539 168
spec 9529 193 937
+ 4307 0
= 9542 1
+ 288 283
= 4147 1
+ 64 1
+ 64 168
= 9546 9547
= 1 561
= 1 168
refl 6
law 9551
subst 9550 6 283 937 9552
refl 283
law 9554
subst 9549 283 6 9553 9555
+ 58 6
refl 9557
law 9558
subst 9548 6 283 9556 9559
subst 9545 9505 168 9518 9560
mulS 283 1
law 9562
add0 9538
law 9564
subst 9543 9538 9544 9563 9565
subst 9543 9544 168 9561 9566
mp 9540 9541 9567
intro 9568
mp 9531 9537 9569
intro 9570
mp 9534 9535 9571
intro 9572
mp 9474 937 9573
intro 9574
mp 9476 9526 9575
intro 9576
dne 9577
mp 9474 937 9578
intro 9579
gen 9580
mp 292 9463 9581
intro 9582
dne 9583
intro 9584
mp 295 937 4036
intro 9586
dne 9587
mp 287 9585 9588
mp 9457 937 9589
intro 9590
gen 9591
mp 298 937 9592
intro 9593
dne 9594
intro 9595
gen 9596
mp 9405 9446 9597
gen 9598
mp 301 9393 9599
intro 9600
= 8 283
imp 9602 89
all 9603
imp 9604 89
imp 9605 268
imp 229 9606
all 9607
imp 9608 272
imp 9609 89
imp 9610 89
imp 229 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 280 9616
all 9617
= 8 0
imp 9619 89
all 9620
imp 9621 89
imp 9622 268
imp 229 9623
all 9624
imp 9625 200
imp 9626 89
imp 9627 89
imp 229 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
ind 280
= 59 168
imp 9635 89
all 9636
imp 9637 89
imp 9622 9638
imp 229 9639
all 9640
imp 102 89
imp 9641 9642
imp 9643 89
imp 9644 89
imp 220 9645
imp 9646 89
spec 9631 193 937
= 216 0
imp 9649 89
all 9650
imp 9651 89
spec 181 0 937
imp 108 229
imp 225 9654
all 9655
spec 125 51 937
spec 9656 1 9657
spec 9655 0 9658
mp 229 9659 937
mp 9622 9660 937
mp 9652 9653 9661
intro 9662
dne 9663
intro 9664
intro 9665
gen 9666
mp 9641 937 9667
mp 102 9668 3663
intro 9669
mp 9644 9427 9670
intro 9671
mp 9647 9648 9672
intro 9673
mp 9633 9634 9674
= 8 561
imp 9676 89
all 9677
imp 9678 89
imp 9679 268
imp 229 9680
all 9681
imp 635 89
imp 9682 9683
imp 9684 89
imp 9685 89
imp 229 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
* 5 168
= 216 9692
imp 9693 89
all 9694
imp 9695 89
* 17 283
= 59 9697
imp 9698 89
all 9699
imp 9700 89
imp 9605 9701
imp 229 9702
all 9703
= 113 9692
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9704 9709
imp 9710 89
imp 9711 89
imp 9696 9712
imp 9713 89
spec 9689 8967 937
= 216 168
imp 9716 89
all 9717
imp 9718 89
spec 236 1 937
spec 235 6 9720
mp 229 9721 937
spec 220 5 937
mp 9719 9722 9723
mp 9696 937 9724
imp 9550 89
= 70 112
imp 9727 89
all 9728
imp 9729 89
= 70 148
imp 9731 89
all 9732
imp 9733 89
imp 9730 9734
spec 249 1 937
spec 248 5 9736
spec 9735 168 9737
imp 363 416
imp 229 9739
spec 9740 1 937
mp 229 9741 937
spec 251 17 6987
spec 209 168 4414
mp 9605 9744 937
mp 9726 9745 937
mp 287 9743 9746
mp 264 9742 9747
mp 268 9738 9748
mp 9701 937 9749
intro 9750
= 64 9692
spec 9699 5 937
= 7108 9697
subst 1219 1 168 937 1319
* 1 283
= 288 9756
spec 66 168 937
spec 9757 5 9758
subst 9754 168 1 9755 9759
mp 9752 9753 9760
intro 9761
mp 9701 937 9762
intro 9763
mp 9726 9751 9764
intro 9765
dne 9766
intro 9767
intro 9768
gen 9769
mp 9704 937 9770
= 8 9692
imp 9772 89
all 9773
imp 9774 89
spec 2770 1 2771
spec 4579 8967 9776
mp 121 9777 937
spec 259 1 937
spec 258 6 9779
mp 9719 9780 9723
mp 9775 9778 9781
mp 9708 9771 9782
intro 9783
mp 9711 9725 9784
intro 9785
mp 9714 9715 9786
intro 9787
intro 9788
mp 121 937 937
intro 9790
intro 9791
mp 273 937 9792
intro 9793
dne 9794
mp 121 9789 9795
intro 9796
mp 271 937 937
intro 9798
intro 9799
mp 273 937 9800
intro 9801
dne 9802
mp 271 9797 9803
intro 9804
mp 274 937 937
intro 9806
intro 9807
mp 276 937 9808
intro 9809
dne 9810
mp 274 9805 9811
intro 9812
mp 276 937 2975
intro 9814
dne 9815
mp 229 9813 9816
intro 9817
mp 277 9818 937
mp 9691 937 9819
intro 9820
gen 9821
mp 279 937 9822
intro 9823
dne 9824
intro 9825
gen 9826
mp 9618 9675 9827
gen 9828
mp 282 9601 9829
intro 9830
+ 5112 1
= 9832 69
imp 9833 89
all 9834
imp 9835 89
= 25 5112
imp 9837 89
all 9838
imp 9839 89
= 113 5956
imp 9841 89
all 9842
imp 9843 89
+ 5956 1
= 9845 5
imp 9846 89
all 9847
imp 9848 89
imp 9849 121
imp 9844 9850
spec 4580 5109 4581
spec 9851 59 9852
= 5 5109
spec 4421 5109 4422
= 1 5112
refl 5109
law 9857
subst 9856 5109 5 5135 9858
mp 9854 9855 9859
mp 9840 9853 9860
= 9845 148
imp 9862 89
all 9863
imp 9864 89
imp 229 9865
imp 6799 9866
= 147 5967
imp 9868 89
all 9869
imp 9870 89
imp 108 9871
imp 1126 9872
all 9873
= 984 112
imp 9875 89
all 9876
imp 9877 89
* 364 17
+ 9879 1
= 9880 148
imp 9881 89
all 9882
imp 9883 89
imp 108 9884
imp 9878 9885
all 9886
all 9887
spec 157 5 937
spec 9888 5 9889
spec 9874 51 9890
spec 9867 1 9891
mp 3010 9892 3012
mp 229 9893 937
mp 9836 9861 9894
intro 9895
gen 9896
gen 9897
mp 260 9831 9898
intro 9899
+ 7718 1
= 9901 7716
imp 9902 89
all 9903
imp 9904 89
= 5834 18
imp 9906 89
all 9907
imp 9908 89
imp 9909 4577
all 9910
spec 166 5 937
spec 9911 1 9912
spec 164 51 9913
= 169 7716
imp 9915 89
all 9916
imp 9917 89
= 9901 168
imp 9919 89
all 9920
imp 9921 89
+ 6119 1
= 9923 283
imp 9924 89
all 9925
imp 9926 89
= 9923 5
imp 9928 89
all 9929
imp 9930 89
imp 3075 9931
imp 9927 9932
+ 5290 1
= 9934 17
imp 9935 89
all 9936
imp 9937 89
= 9934 5
imp 9939 89
all 9940
imp 9941 89
imp 108 9942
imp 9938 9943
all 9944
spec 125 7716 937
spec 9945 6 9946
spec 9933 7748 9947
= 7716 6
imp 7720 9931
spec 110 7716 937
spec 9950 6 9951
subst 9550 6 5277 7737 9552
subst 7720 5277 6 9953 7717
mp 9949 9952 9954
mp 9922 9948 9955
= 7 7716
imp 9957 89
all 9958
imp 9959 89
= 665 168
imp 9961 89
all 9962
imp 9963 89
imp 186 3075
imp 9964 9965
spec 3088 193 3089
spec 9966 7748 9967
mp 173 9968 937
= 193 7748
imp 7747 186
spec 110 193 937
spec 9971 7748 9972
subst 7751 7748 216 7750 7765
subst 7747 216 7748 9974 7767
mp 9970 9973 9975
mp 9960 9969 9976
mp 9918 9956 9977
mp 9905 9914 9978
intro 9979
gen 9980
gen 9981
mp 253 9900 9982
intro 9983
= 5613 348
imp 9985 89
all 9986
imp 9987 89
* 112 64
= 9989 69
spec 9986 64 937
* 127 5766
= 9992 1
* 238 5
* 5967 17
= 9995 7108
refl 9994
law 9997
subst 9996 238 17 937 9998
= 1 9995
spec 6476 1 6477
spec 6002 5 10001
subst 10000 9994 9989 10002 9998
subst 9993 9994 69 9999 10003
mp 9990 9991 10004
intro 10005
mp 9988 937 10006
intro 10007
gen 10008
mp 241 937 10009
intro 10010
dne 10011
intro 10012
gen 10013
gen 10014
gen 10015
mp 250 9984 10016
intro 10017
+ 7280 1
= 10019 69
imp 10020 89
all 10021
imp 10022 89
= 216 7280
imp 10024 89
all 10025
imp 10026 89
= 10019 5
imp 10028 89
all 10029
imp 10030 89
imp 10031 229
imp 10027 10032
spec 9656 7280 9657
spec 10033 59 10034
= 51 7280
= 51 1
imp 10037 229
spec 110 51 937
spec 10038 7280 10039
= 1 7280
refl 7280
law 10042
subst 10041 7280 51 7295 10043
mp 10036 10040 10044
mp 10027 10035 10045
= 10019 148
imp 10047 89
all 10048
imp 10049 89
imp 229 10050
imp 493 10051
= 4647 5967
imp 10053 89
all 10054
imp 10055 89
imp 108 10056
imp 359 10057
all 10058
spec 4662 5 4663
spec 10059 51 10060
spec 10052 1 10061
mp 225 10062 937
mp 229 10063 937
mp 10023 10046 10064
intro 10065
intro 10066
gen 10067
gen 10068
mp 237 10018 10069
intro 10070
imp 97 220
spec 175 0 937
spec 10072 1 10073
mp 97 10074 6755
gen 10075
mp 221 10071 10076
intro 10077
spec 3088 1 3089
spec 6749 5 10079
spec 3444 1 3445
mp 108 10081 937
mp 187 10082 937
mp 186 10080 10083
mp 204 10084 937
mp 3066 3067 10085
intro 10086
dne 10087
intro 10088
intro 10089
gen 10090
gen 10091
mp 215 10078 10092
intro 10093
mp 192 9282 937
= 562 112
imp 10096 89
all 10097
imp 10098 89
spec 10097 1 937
+ 561 5
= 10101 1
= 1 133
refl 135
law 10104
subst 10103 135 17 937 10105
subst 2089 17 135 10106 2198
= 10101 128
+ 51 2777
+ 112 193
+ 127 6
= 1 10111
= 10111 1
+ 112 216
+ 127 5277
= 10115 1
+ 51 113
+ 51 1659
= 10118 216
spec 5505 1 5506
refl 10117
law 10121
subst 10119 113 2777 10120 10122
+ 127 216
+ 51 128
= 10124 10125
spec 5517 51 5518
spec 10126 1 10127
subst 10116 10117 10109 10123 10128
= 10111 128
refl 10110
law 10131
subst 10130 193 216 7767 10132
subst 10113 10114 10109 10129 10133
subst 10112 10110 10109 10134 10132
+ 5911 1
+ 5258 5
= 10137 1
+ 5258 1
= 10139 10125
spec 7155 112 7156
spec 10140 1 10141
subst 10138 10117 10109 10123 10142
= 10101 13
refl 665
law 10145
subst 10144 283 5911 6137 10146
subst 10102 10136 10109 10143 10147
subst 10102 10109 10110 10135 10148
subst 10108 193 5 8520 10149
subst 10102 135 17 10107 10150
mp 6744 10100 10151
intro 10152
mp 10099 937 10153
intro 10154
gen 10155
mp 196 10095 10156
intro 10157
dne 10158
mp 6747 937 10159
intro 10160
= 112 1
= 112 113
= 1 6123
refl 7723
law 10165
subst 10164 7723 17 8137 10166
subst 10163 0 1 9289 10167
subst 10162 25 5 937 10168
mp 37 937 10169
intro 10170
dne 10171
mp 6747 937 10172
intro 10173
mp 192 10161 10174
intro 10175
dne 10176
mp 6747 937 10177
intro 10178
gen 10179
mp 107 937 10180
intro 10181
dne 10182
intro 10183
intro 10184
gen 10185
gen 10186
mp 211 10094 10187
intro 10188
imp 186 89
= 8 168
imp 10191 89
all 10192
imp 10193 89
imp 10190 10194
all 10195
imp 206 10196
all 10197
imp 97 89
imp 10199 9622
all 10200
ind 206
mp 97 937 6755
intro 10203
dne 10204
intro 10205
gen 10206
mp 10201 10202 10207
= 25 283
imp 10209 89
all 10210
imp 10211 89
spec 174 17 945
imp 9683 363
spec 10214 1 937
= 562 6
imp 10216 89
all 10217
imp 10218 89
imp 635 10219
spec 175 17 937
spec 10220 1 10221
mp 121 10222 937
subst 3085 193 5 8520 10223
mp 6747 937 10224
intro 10225
mp 272 10215 10226
mp 264 10213 10227
subst 9679 193 5 8520 10228
mp 10212 937 10229
intro 10230
gen 10231
mp 196 10095 10232
intro 10233
dne 10234
mp 10194 937 10235
intro 10236
spec 97 6 937
subst 9605 0 1 9289 10238
mp 10194 937 10239
intro 10240
mp 192 10237 10241
intro 10242
dne 10243
intro 10244
gen 10245
intro 10246
gen 10247
mp 10198 10208 10248
mp 207 10189 10249
intro 10250
= 193 0
imp 10252 89
= 6 193
imp 10254 89
all 10255
imp 10256 89
imp 10253 10257
imp 198 10258
all 10259
= 0 0
imp 10261 89
= 0 193
imp 10263 89
all 10264
imp 10265 89
imp 10262 10266
ind 198
refl 0
law 10269
mp 10261 937 10270
intro 10271
dne 10272
intro 10273
mp 10267 10268 10274
= 193 193
spec 10255 1 937
refl 193
law 10278
mp 10276 10277 10279
intro 10280
intro 10281
intro 10282
gen 10283
mp 10260 10275 10284
mp 199 10251 10285
intro 10286
mp 186 10080 937
spec 110 1 937
spec 109 5 10289
subst 3475 5 1 937 3477
mp 1219 10290 10291
mp 204 10288 10292
mp 3066 3067 10293
intro 10294
intro 10295
gen 10296
gen 10297
mp 190 10287 10298
intro 10299
nz 1
law 10301
+ 5 193
= 10303 7721
+ 1 6
= 10305 7753
= 6 0
imp 10306 10307
+ 1 168
= 10309 13
= 168 5
imp 10310 10311
all 10312
spec 46 193 937
spec 10313 0 10314
spec 10308 5 10315
+ 17 6
= 10317 1
= 1 7723
refl 7721
law 10320
subst 10319 7721 5 7727 10321
subst 7699 5 7721 10322 937
+ 17 5277
= 10324 1
+ 17 216
= 10326 7709
spec 2058 51 2059
spec 10327 1 10328
subst 10325 6603 7696 7707 10329
= 10317 25
refl 10303
law 10332
subst 10331 193 216 7767 10333
subst 10318 6602 7696 10330 10334
subst 10318 7696 7 7742 10335
subst 10318 7 7721 10323 10336
mp 10304 10316 10337
mp 10252 10302 10338
mp 89 937 10339
intro 10340
gen 10341
mp 179 937 10342
intro 10343
dne 10344
intro 10345
gen 10346
mp 182 10300 10347
intro 10348
spec 9962 1 937
+ 283 5
= 10351 193
= 1 135
refl 25
law 10354
subst 10353 25 5 937 10355
subst 3475 5 25 10356 3477
= 10351 1
+ 51 42
s 25
= 1 814
= 814 1
+ 42 51
+ 5 112
+ 10364 51
= 10365 1
+ 1 7700
spec 6604 17 6606
+ 1 7718
+ 5 6119
= 10370 8
refl 10369
law 10372
subst 10371 7718 7700 8132 10373
+ 10364 1
= 10375 2056
spec 22 17 5059
spec 10376 51 10377
subst 10366 10369 10367 10374 10378
subst 10366 10367 10359 10368 10379
s 42
= 1 10365
+ 42 0
s 10383
+ 10364 0
s 10385
= 10386 193
add0 42
law 10388
refl 10384
law 10390
subst 10387 10383 42 10389 10391
addS 42 0
law 10393
subst 10366 10384 10381 10392 10394
refl 10363
law 10396
subst 10382 10363 10381 10395 10397
= 814 193
spec 2778 1 2779
refl 10360
law 10401
subst 10399 25 42 10400 10402
subst 10362 10381 10363 10398 10403
subst 10362 10363 10359 10380 10404
subst 10361 10360 10359 10405 10402
+ 5911 5
= 10407 1
+ 51 135
= 10409 216
refl 7709
law 10411
subst 10410 25 42 10400 10412
= 10136 10117
spec 7155 17 7156
spec 10414 1 10415
subst 10408 7709 10359 10413 10416
= 10351 13
refl 169
law 10419
subst 10418 168 7700 8147 10420
subst 10358 7708 10359 10417 10421
subst 10358 10359 10360 10406 10422
subst 10352 25 5 10357 10423
mp 170 10350 10424
intro 10425
mp 9964 937 10426
intro 10427
gen 10428
mp 107 937 10429
intro 10430
dne 10431
intro 10432
gen 10433
gen 10434
mp 176 10349 10435
intro 10436
spec 130 1 937
+ 113 5
= 10439 18
= 5834 113
= 1659 112
imp 10441 10442
= 2390 8
= 2389 5
imp 10444 10445
all 10446
spec 40 113 937
spec 10447 17 10448
spec 10443 5 10449
+ 1659 17
= 10451 1
+ 1 10364
+ 133 5
= 1 10454
= 10454 1
+ 17 127
+ 10457 5
= 10458 1
+ 5 2777
spec 32 112 2060
+ 17 1659
= 10462 25
refl 2056
law 10464
subst 10463 113 2777 10120 10465
+ 10457 1
+ 17 128
= 10467 10468
spec 2075 112 2076
spec 10469 1 10470
subst 10459 2056 10460 10466 10471
subst 10459 10460 10453 10461 10472
= 10454 13
spec 5505 5 5506
refl 159
law 10476
subst 10474 135 10364 10475 10477
subst 10456 10375 10453 10473 10478
subst 10455 159 10453 10479 10477
+ 2777 5
+ 5 127
+ 10482 17
= 10483 1
+ 1 135
+ 5 133
= 10486 8
refl 10485
law 10488
subst 10487 135 10364 10475 10489
+ 10482 1
= 10491 5526
spec 22 112 5059
spec 10492 5 10493
subst 10484 10485 10453 10490 10494
= 10451 42
refl 10439
law 10497
subst 10496 113 2777 10120 10498
subst 10452 10481 10453 10495 10499
subst 10452 10453 159 10480 10500
subst 10452 159 18 937 10501
mp 10440 10450 10502
mp 114 10438 10503
intro 10504
mp 132 937 10505
intro 10506
gen 10507
mp 162 937 10508
intro 10509
dne 10510
intro 10511
gen 10512
gen 10513
gen 10514
mp 167 10437 10515
intro 10516
* 364 112
+ 10518 1
= 10519 146
imp 10520 89
all 10521
imp 10522 89
* 512 127
+ 10524 1
= 10525 10518
imp 10526 89
all 10527
imp 10528 89
+ 5742 5613
+ 10518 10530
= 10531 146
spec 10527 10530 937
+ 5767 64
+ 10524 10534
= 10535 6260
= 1 4903
refl 475
law 10538
subst 10537 475 127 937 10539
subst 3826 127 475 10540 3828
* 4903 5
+ 5767 10542
+ 10524 10543
* 4903 1
= 10544 10545
= 1 1659
refl 113
law 10548
subst 10547 113 17 937 10549
subst 2089 17 113 10550 2198
= 10544 1
+ 5742 5882
+ 4944 10553
+ 64 10554
* 475 113
* 4903 1659
= 1 10557
= 10557 1
+ 5 364
* 10560 2777
+ 17 512
* 10562 10482
= 10563 1
+ 64 5742
+ 4944 5882
+ 10565 10566
+ 5766 5767
* 127 512
+ 4963 10569
+ 10568 10570
= 10571 1
+ 5742 10566
+ 64 10573
+ 5767 10570
+ 5766 10575
= 10576 5785
+ 5767 4990
+ 4963 7140
= 10578 10579
spec 8191 4944 8192
spec 10580 5882 10581
refl 10574
law 10583
subst 10577 10573 10554 10582 10584
+ 10568 1
+ 5766 7140
= 10586 10587
spec 5902 5742 5903
spec 10588 10566 10589
subst 10572 10574 10555 10585 10590
* 5 2777
* 364 2777
+ 10592 10593
* 17 10482
* 512 10482
+ 10595 10596
= 10597 1
+ 10565 10593
+ 10568 10596
= 10600 10586
= 10596 1
+ 5274 10518
+ 5586 10524
= 10604 1
+ 4944 10518
+ 4963 10524
= 10607 4990
spec 5593 112 5594
refl 10606
law 10610
subst 10608 10518 5882 10609 10611
+ 1 10524
= 10604 10613
refl 10603
law 10615
subst 10614 5274 4944 5595 10616
subst 10605 10606 10566 10612 10617
* 512 8
+ 5586 5592
= 10619 10620
* 519 8
* 519 5
+ 10623 8335
= 10622 10624
all 10625
spec 74 364 937
spec 10626 1 10627
spec 10621 112 10628
subst 10602 10603 10566 10618 10629
refl 10599
law 10631
subst 10601 10593 10566 10630 10632
+ 1 10596
= 10597 10634
= 10595 1
+ 59 5742
+ 69 5767
= 10638 8011
refl 10637
law 10640
subst 10639 59 64 7200 10641
spec 5126 1 5127
spec 72 112 10643
subst 10636 10637 10565 10642 10644
refl 10594
law 10646
subst 10635 10592 10565 10645 10647
subst 10598 10599 10567 10633 10648
* 10562 1
+ 70 5592
= 10650 10651
* 135 1
+ 238 59
= 10653 10654
all 10655
spec 80 5 937
spec 10656 364 10657
spec 10652 2777 10658
subst 10564 10594 10567 10649 10659
subst 10564 10567 10555 10591 10660
* 10560 113
* 10562 1659
= 10663 10650
refl 10662
law 10665
subst 10664 113 2777 10120 10666
* 1 1659
= 10557 10668
spec 5220 5 5221
refl 10556
law 10671
subst 10669 475 10560 10670 10672
subst 10559 10662 10561 10667 10673
subst 10559 10561 10555 10661 10674
subst 10558 10556 10555 10675 10672
+ 4944 5742
+ 64 10677
+ 5882 10678
+ 4963 5767
+ 5766 10680
+ 10569 10681
= 10682 1
+ 5882 10677
+ 64 10684
+ 10569 10680
+ 5766 10686
= 10687 5785
= 10686 1
+ 5882 5742
+ 4944 10690
+ 10569 5767
+ 4963 10692
= 10693 4990
+ 10569 1
+ 1 10569
= 10695 10696
spec 15 5882 937
spec 10697 5742 10698
refl 10691
law 10700
subst 10694 10690 10553 10699 10701
+ 10569 4990
+ 4963 10695
= 10703 10704
* 364 519
+ 10706 8
+ 10706 1
+ 5 10708
= 10707 10709
all 10710
spec 34 5882 937
spec 10711 4944 10712
spec 10705 5742 10713
subst 10689 10691 10554 10702 10714
refl 10685
law 10716
subst 10688 10684 10554 10715 10717
+ 10569 5785
+ 5766 10695
= 10719 10720
spec 10711 64 10712
spec 10721 10677 10722
subst 10683 10685 10555 10718 10723
* 475 1
+ 5742 10725
+ 5882 10726
+ 10569 10543
= 10728 10695
= 10543 1
+ 64 4944
+ 5742 10731
+ 5766 4963
+ 5767 10733
= 10734 1
+ 5742 4944
+ 64 10736
+ 5767 4963
+ 5766 10738
= 10739 5785
spec 8012 4944 8013
refl 10737
law 10742
subst 10740 10736 10677 10741 10743
+ 5767 5785
= 10745 10587
spec 8191 64 8192
spec 10746 4944 10747
subst 10735 10737 10678 10744 10748
= 10543 7140
= 10542 1
* 10560 1
* 10562 5
= 10753 1
+ 59 5274
+ 69 5586
= 10756 1
+ 64 5274
+ 5766 5586
= 10759 5785
refl 10758
law 10761
subst 10760 5274 4944 5595 10762
= 10756 5599
refl 10755
law 10765
subst 10764 59 64 7200 10766
subst 10757 10758 10731 10763 10767
spec 10652 1 10658
subst 10754 10755 10731 10768 10769
= 10542 64
refl 10725
law 10772
subst 10771 475 10560 10670 10773
subst 10751 10752 10731 10770 10774
refl 10726
law 10776
subst 10750 10725 10731 10775 10777
subst 10730 10732 10678 10749 10778
refl 10727
law 10780
subst 10729 10726 10678 10779 10781
+ 1 10543
= 10544 10783
+ 10518 10726
refl 10785
law 10786
subst 10784 10518 5882 10609 10787
subst 10552 10727 10679 10782 10788
subst 10552 10679 10555 10724 10789
subst 10552 10555 10556 10676 10790
subst 10546 113 17 10551 10791
subst 10536 475 127 10541 10792
mp 10532 10533 10793
intro 10794
mp 10529 937 10795
intro 10796
gen 10797
mp 116 937 10798
intro 10799
dne 10800
mp 10523 937 10801
intro 10802
gen 10803
mp 131 937 10804
intro 10805
dne 10806
intro 10807
intro 10808
gen 10809
gen 10810
gen 10811
gen 10812
mp 158 10517 10813
intro 10814
+ 364 112
+ 10816 1
= 10817 133
imp 10818 89
all 10819
imp 10820 89
+ 512 127
+ 10822 1
= 10823 10816
imp 10824 89
all 10825
imp 10826 89
+ 10816 8
= 10828 133
spec 10825 8 937
+ 10822 18
= 10831 2777
+ 4903 1
= 10831 10833
= 10831 1
+ 112 364
+ 5 10836
+ 1 10837
+ 475 113
+ 4903 1659
= 1 10840
= 10840 1
+ 10560 2777
+ 10562 10482
= 10844 1
+ 1 10836
+ 5 10846
spec 32 10836 2060
+ 364 2777
+ 5 10849
+ 512 10482
+ 17 10851
= 10852 25
= 10851 1
+ 1 10816
+ 5 10822
= 10856 8
spec 5220 112 5221
refl 10855
law 10859
subst 10857 10816 10836 10858 10860
+ 512 8
+ 5 2151
= 10862 10863
+ 519 8
+ 5 2160
= 10865 10866
all 10867
spec 34 364 937
spec 10868 1 10869
spec 10864 112 10870
subst 10854 10855 10846 10861 10871
refl 10850
law 10873
subst 10853 10849 10846 10872 10874
+ 10562 1
+ 17 2151
= 10876 10877
spec 2075 364 2076
spec 10878 2777 10879
subst 10845 10850 10847 10875 10880
subst 10845 10847 10838 10848 10881
+ 10560 113
+ 10562 1659
= 10884 10876
refl 10883
law 10886
subst 10885 113 2777 10120 10887
+ 1 1659
= 10840 10889
refl 10839
law 10891
subst 10890 475 10560 10670 10892
subst 10842 10883 10843 10888 10893
subst 10842 10843 10838 10882 10894
subst 10841 10839 10838 10895 10892
+ 10836 13
+ 127 512
+ 10898 2015
= 10899 1
+ 1 10560
+ 112 10901
+ 5 10562
+ 127 10903
= 10904 1
+ 112 10560
+ 1 10906
+ 127 10562
+ 5 10908
= 10909 8
+ 127 25
= 10911 10468
spec 5517 5 5518
spec 10912 364 10913
refl 10907
law 10915
subst 10910 10906 10837 10914 10916
spec 5527 10560 5528
subst 10905 10907 10838 10917 10918
+ 364 13
+ 112 10920
+ 512 2015
+ 127 10922
= 10923 128
= 10922 1
+ 1 475
+ 5 4903
= 10927 8
refl 10926
law 10929
subst 10928 475 10560 10670 10930
spec 10864 5 10870
subst 10925 10926 10901 10931 10932
refl 10921
law 10934
subst 10924 10920 10901 10933 10935
+ 10898 1
+ 127 2151
= 10937 10938
+ 475 1
= 10940 5514
all 10941
spec 23 112 937
spec 10942 364 10943
spec 10939 13 10944
subst 10900 10921 10902 10936 10945
subst 10900 10902 10838 10919 10946
+ 10836 8
+ 10898 18
= 10949 10937
refl 10948
law 10951
subst 10950 8 13 2043 10952
+ 1 18
= 10831 10954
refl 10828
law 10956
subst 10955 10816 10836 10858 10957
subst 10835 10948 10897 10953 10958
subst 10835 10897 10838 10947 10959
subst 10835 10838 10839 10896 10960
subst 10834 113 17 10551 10961
subst 10832 475 127 10541 10962
mp 10829 10830 10963
intro 10964
mp 10827 937 10965
intro 10966
gen 10967
mp 116 937 10968
intro 10969
dne 10970
mp 10821 937 10971
intro 10972
gen 10973
mp 131 937 10974
intro 10975
dne 10976
intro 10977
intro 10978
gen 10979
gen 10980
gen 10981
gen 10982
mp 145 10815 10983
intro 10984
= 5525 17
spec 9876 8 937
+ 364 18
= 10988 1
= 10988 13
= 1 2389
subst 10991 1659 112 937 2568
refl 112
law 10993
subst 6946 112 1659 10992 10994
+ 1 10482
+ 2389 5
= 1 10997
= 10997 1
+ 2774 5
= 11000 1
+ 5 3860
spec 32 127 2060
+ 17 475
= 11004 25
spec 5291 1 5292
refl 5526
law 11007
subst 11005 128 3860 11006 11008
+ 2774 1
+ 17 984
= 11010 11011
spec 2075 127 2076
spec 11012 1 11013
subst 11001 5526 11002 11009 11014
subst 11001 11002 10996 11003 11015
= 10997 13
spec 5291 5 5292
refl 5834
law 11019
subst 11017 1659 10482 11018 11020
subst 10999 10491 10996 11016 11021
subst 10998 5834 10996 11022 11020
+ 127 13
+ 364 2015
= 11025 1
+ 5 2389
= 11027 8
refl 10889
law 11029
subst 11028 1659 10482 11018 11030
all 10864
spec 34 127 937
spec 11032 1 11033
spec 5516 5 11034
subst 11026 10889 10996 11031 11035
= 10988 984
refl 5525
law 11038
subst 11037 8 13 2043 11039
subst 10989 11024 10996 11036 11040
subst 10989 10996 5834 11023 11041
subst 10990 1659 112 10995 11042
subst 10989 113 17 10551 11043
mp 10986 10987 11044
intro 11045
mp 9878 937 11046
intro 11047
gen 11048
mp 116 937 11049
intro 11050
dne 11051
mp 4577 937 11052
intro 11053
gen 11054
mp 116 937 11055
intro 11056
dne 11057
intro 11058
intro 11059
gen 11060
gen 11061
gen 11062
mp 126 10985 11063
intro 11064
= 7721 1
spec 106 0 937
= 7723 1
subst 11068 5 1 937 7727
mp 11066 11067 11069
intro 11070
intro 11071
gen 11072
gen 11073
mp 111 11065 11074
intro 11075
= 7748 193
spec 100 51 937
= 1 6
subst 11079 193 216 7767 10279
subst 7752 216 193 11080 7750
mp 11077 11078 11081
intro 11082
gen 11083
mp 103 11076 11084
intro 11085
spec 95 1 937
spec 3 1 937
mp 3 11087 11088
intro 11089
gen 11090
mp 98 11086 11091
intro 11092
= 7753 1
spec 90 0 937
mp 11094 11095 7757
intro 11096
gen 11097
mp 93 11093 11098
intro 11099
* 69 193
* 5 193
* 17 11102
= 11101 11103
imp 84 11104
all 11105
* 59 0
* 1 0
* 5 11108
= 11107 11109
ind 84
* 69 0
= 11112 1
* 5 0
* 17 0
= 11115 70
= 1 11114
mul0 1
law 11118
refl 11108
law 11120
subst 11117 11108 0 11119 11121
refl 11114
law 11123
subst 11116 0 11108 11122 11124
= 1 11115
mul0 5
law 11127
subst 11126 11114 0 11128 11124
subst 9283 11114 11109 11125 11129
mul0 59
law 11131
subst 11113 0 11109 11130 11132
mp 11110 11111 11133
* 348 6
= 11135 1
+ 82 69
* 348 5
+ 11138 348
= 11139 1
+ 83 69
+ 8442 348
= 11142 1
+ 59 5
* 17 11144
+ 69 17
* 112 11146
= 11147 238
* 17 6
= 1 11149
mulS 5 1
law 11151
refl 11102
law 11153
subst 11150 11102 11144 11152 11154
refl 11145
law 11156
subst 11148 11144 11102 11155 11157
= 1 11147
+ 69 1
* 112 11160
+ 8442 238
= 11161 11162
spec 5970 59 5971
spec 11163 5 11164
subst 11159 11145 11141 11165 11157
subst 11143 11145 11103 11158 11166
= 11139 7505
refl 11137
law 11169
subst 11168 82 83 937 11170
subst 11140 11141 11103 11167 11171
mulS 69 1
law 11173
subst 11136 11137 11103 11172 11174
intro 11175
gen 11176
mp 11106 11134 11177
gen 11178
gen 11179
mp 87 11100 11180
intro 11181
* 1889 5
= 11183 1
* 1 18
* 5 1889
= 11186 1
+ 7108 64
+ 5742 5766
= 11189 1
+ 70 64
+ 148 5766
+ 148 1
= 11192 11193
spec 66 1 937
spec 65 5 11195
refl 11191
law 11197
subst 11194 64 59 11196 11198
+ 1 5766
= 11189 11200
spec 65 17 11195
refl 11188
law 11203
subst 11201 7108 70 11202 11204
subst 11190 11191 77 11199 11205
* 5 113
+ 5742 59
= 11207 11208
spec 73 17 5163
spec 11209 5 11210
subst 11187 11188 77 11206 11211
* 1889 1
* 1 1889
= 11213 11214
spec 66 18 937
spec 11215 1 11216
subst 11184 11185 77 11212 11217
gen 11218
gen 11219
gen 11220
mp 81 11182 11221
intro 11222
* 17 10303
* 17 193
+ 69 11225
= 11224 11226
imp 72 11227
all 11228
* 5 7753
+ 59 11114
= 11230 11231
ind 72
* 17 7721
= 11234 1
= 69 1
+ 59 0
+ 69 0
= 11238 11160
refl 11237
law 11240
subst 11239 0 11114 11129 11241
= 1 11238
add0 59
law 11244
subst 11243 11237 59 11245 11241
subst 11236 11237 11231 11242 11246
= 11234 70
refl 11230
law 11249
subst 11248 7753 1 7757 11250
subst 11235 59 11231 11247 11251
mp 11232 11233 11252
* 112 10317
= 11254 1
* 17 9
* 112 833
= 11257 1
+ 68 17
* 112 18
+ 11260 112
= 11261 1
+ 71 17
+ 348 148
+ 11264 112
= 11265 1
+ 70 17
+ 69 11267
+ 148 112
+ 348 11269
+ 348 1
= 11270 11271
* 112 6
= 1 11273
mulS 17 1
law 11275
refl 11225
law 11277
subst 11274 11225 11267 11276 11278
refl 11268
law 11280
subst 11272 11267 11225 11279 11281
+ 11264 1
+ 348 11193
= 11283 11284
+ 5737 5
+ 11286 1
+ 5737 8
= 11287 11288
all 11289
spec 23 69 937
spec 11290 70 11291
spec 11285 17 11292
subst 11266 11268 11226 11282 11293
= 11261 2777
refl 11259
law 11296
subst 11295 68 71 937 11297
subst 11262 11263 11226 11294 11298
mulS 17 8
law 11300
subst 11258 11259 11226 11299 11301
= 11254 238
addS 5 1
law 11304
refl 11224
law 11306
subst 11303 10303 9 11305 11307
subst 11255 11256 11226 11302 11308
intro 11309
gen 11310
mp 11229 11253 11311
gen 11312
gen 11313
mp 75 11223 11314
intro 11315
= 11102 9309
imp 65 11317
all 11318
= 11108 48
ind 65
= 11114 1
* 0 5
= 1 11323
spec 49 1 937
refl 48
law 11326
subst 11324 48 0 11325 11327
subst 11322 0 48 11328 11119
mp 11320 11321 11329
= 11149 1
= 11146 1
+ 64 5
* 6 17
= 1 11334
spec 62 1 937
spec 61 5 11336
refl 9309
law 11338
subst 11335 9309 11333 11337 11339
= 11146 42
refl 11144
law 11342
subst 11341 59 64 937 11343
subst 11332 11333 9309 11340 11344
subst 11331 11144 9309 11345 11152
intro 11346
gen 11347
mp 11319 11330 11348
gen 11349
mp 67 11316 11350
intro 11351
* 6 193
+ 11102 193
= 11353 11354
imp 61 11355
all 11356
+ 11108 0
= 9428 11358
ind 61
= 9432 1
+ 11114 0
= 1 11362
add0 11108
law 11364
refl 11358
law 11366
subst 11363 11358 11108 11365 11367
subst 9283 11108 11358 11368 11122
subst 11361 0 11358 11369 9436
mp 11359 11360 11370
* 168 6
= 11372 1
+ 7976 168
= 11374 1
+ 60 6
+ 69 5
+ 11377 168
= 11378 1
+ 60 5
s 11380
+ 11377 17
s 11382
= 11383 1
+ 11144 1
s 11385
+ 11146 5
s 11387
= 11388 1
+ 11144 193
+ 11146 6
= 11391 10305
refl 11390
law 11393
subst 11392 11144 11102 11155 11394
= 1 11391
addS 11144 1
law 11397
subst 11396 11390 11386 11398 11394
subst 11389 11390 11354 11395 11399
= 11383 193
+ 11377 1
+ 11160 5
= 11402 11403
+ 445 1
+ 11271 5
= 11405 11406
all 11407
spec 29 59 937
spec 11408 1 11409
spec 11404 5 11410
refl 11381
law 11412
subst 11401 11380 11385 11411 11413
subst 11384 11386 11354 11400 11414
addS 60 5
law 11416
subst 11379 11381 11354 11415 11417
= 11374 10309
subst 11419 58 60 937 9559
subst 11375 11376 11354 11418 11420
mulS 6 1
law 11422
subst 11373 9557 11354 11421 11423
intro 11424
gen 11425
mp 11357 11371 11426
gen 11427
mp 63 11352 11428
intro 11429
* 51 193
= 11431 193
imp 56 11432
all 11433
* 51 0
= 11435 0
ind 56
mul0 51
law 11438
mp 11436 11437 11439
* 51 6
= 11441 1
+ 55 51
+ 5575 51
= 11444 1
+ 55 0
s 11446
+ 5575 0
s 11448
= 11449 1
s 55
s 5575
= 11452 193
refl 11451
law 11454
subst 11453 55 1 937 11455
= 11449 193
add0 55
law 11458
refl 11447
law 11460
subst 11457 11446 55 11459 11461
subst 11450 11451 193 11456 11462
addS 55 0
law 11464
subst 11445 11447 193 11463 11465
mulS 51 1
law 11467
subst 11442 11443 193 11466 11468
intro 11469
gen 11470
mp 11434 11440 11471
mp 57 11430 11472
intro 11473
= 5109 1
+ 11108 1
+ 11114 5
= 11477 1
= 11477 13
refl 11476
law 11480
subst 11479 11108 0 11119 11481
subst 11478 2 1 11088 11482
mulS 1 0
law 11484
subst 11475 11476 1 11483 11485
gen 11486
mp 54 11474 11487
intro 11488
* 0 193
= 11490 0
imp 49 11491
all 11492
* 0 0
= 11494 0
ind 49
mul0 0
law 11497
mp 11495 11496 11498
* 0 6
= 11500 1
+ 48 0
+ 11323 0
= 11503 1
add0 48
law 11505
subst 11504 48 0 937 11506
mulS 0 1
law 11508
subst 11501 11502 0 11507 11509
intro 11510
gen 11511
mp 11493 11499 11512
mp 50 11489 11513
intro 11514
= 113 25
imp 11516 3857
= 128 8
= 127 5
imp 11518 11519
all 11520
spec 40 17 937
spec 11521 5 11522
spec 11517 1 11523
= 10364 1
spec 14 5 7749
subst 11525 13 8 11526 937
subst 1866 42 8 11527 10400
mp 36 11524 11528
intro 11529
gen 11530
gen 11531
gen 11532
mp 47 11515 11533
intro 11534
+ 17 193
= 11536 10303
imp 11537 37
imp 38 11538
all 11539
= 7721 7753
imp 11541 104
ind 38
subst 11068 7753 1 7757 937
subst 1214 7721 1 11544 10322
intro 11545
mp 11542 11543 11546
= 10360 9
inj 25 8
law 11549
+ 112 6
= 11551 1
subst 11552 10303 9 11305 937
= 1 11551
addS 17 1
law 11555
refl 11536
law 11557
subst 11554 11536 10360 11556 11558
subst 10362 11536 9 11553 11559
mp 11548 11550 11560
mp 36 937 11561
intro 11562
intro 11563
gen 11564
mp 11540 11547 11565
gen 11566
gen 11567
mp 41 11535 11568
intro 11569
+ 112 18
= 11571 1
+ 1889 5
= 11573 1
+ 2015 1
+ 17 112
+ 11576 1
= 11577 5812
spec 2075 17 2076
spec 11578 1 11579
= 11573 13
spec 2778 5 2779
refl 19
law 11583
subst 11581 18 2015 11582 11584
subst 11574 11575 31 11580 11585
= 1 11573
+ 1889 1
= 11588 5811
spec 5836 5 5837
spec 11589 1 11590
subst 11587 19 20 11591 11584
subst 11572 19 31 11586 11592
gen 11593
gen 11594
gen 11595
mp 35 11570 11596
intro 11597
+ 17 13
+ 135 17
= 1 11600
spec 5836 1 5837
spec 2074 5 11602
refl 26
law 11604
subst 11601 26 11599 11603 11605
= 11571 113
refl 20
law 11608
subst 11607 8 13 2043 11609
subst 11572 11599 26 11606 11610
subst 11574 20 26 11611 11591
gen 11612
gen 11613
gen 11614
mp 30 11598 11615
intro 11616
+ 18 193
+ 17 10303
= 11618 11619
imp 21 11620
all 11621
+ 8 0
+ 5 7753
= 11623 11624
ind 21
+ 18 0
= 11627 1
= 18 25
= 1 7721
refl 7753
law 11631
subst 11630 7753 1 7757 11632
subst 11629 1 7753 11633 2004
add0 8
law 11635
subst 11628 8 11624 11634 11636
mp 11625 11626 11637
+ 1889 6
= 11639 1
s 19
s 11573
= 11642 1
s 20
s 11571
= 11645 1
+ 17 9
+ 112 833
= 11648 113
= 1 10317
subst 11650 10303 9 11305 10333
refl 11647
law 11652
subst 11649 9 10303 11651 11653
= 1 11648
addS 17 8
law 11656
subst 11655 11647 11644 11657 11653
subst 11646 11647 11619 11654 11658
= 11642 193
refl 11641
law 11661
subst 11660 19 20 937 11662
subst 11643 11644 11619 11659 11663
addS 18 1
law 11665
subst 11640 11641 11619 11664 11666
intro 11667
gen 11668
mp 11622 11638 11669
gen 11670
gen 11671
mp 24 11617 11672
intro 11673
= 10303 7691
imp 14 11675
all 11676
= 7753 2
ind 14
+ 0 5
= 1 11680
refl 2
law 11682
subst 11681 2 1 11088 11683
subst 11066 1 2 11684 7757
mp 11678 11679 11685
= 833 1
s 13
= 1 7694
spec 11 1 937
spec 10 5 11690
subst 11689 7691 11688 11691 7769
= 833 193
refl 9
law 11694
subst 11693 8 13 937 11695
subst 11687 11688 7691 11692 11696
subst 10318 9 7691 11697 11305
intro 11698
gen 11699
mp 11677 11686 11700
gen 11701
mp 16 11674 11702
intro 11703
+ 6 193
s 10303
= 11705 11706
imp 10 11707
all 11708
+ 193 0
= 11710 7754
ind 10
+ 6 0
= 11713 1
subst 10254 1 7753 11633 10279
add0 193
law 11716
subst 11714 193 7754 11715 11717
mp 11711 11712 11718
+ 168 6
= 11720 1
s 7
s 7697
= 11723 1
s 9
s 833
= 11726 193
refl 11725
law 11728
subst 11727 9 10303 11651 11729
= 11723 193
refl 11722
law 11732
subst 11731 7 9 937 11733
subst 11724 11725 11706 11730 11734
addS 6 1
law 11736
subst 11721 11722 11706 11735 11737
intro 11738
gen 11739
mp 11709 11719 11740
gen 11741
mp 12 11704 11742
intro 11743
+ 0 193
= 11745 193
imp 3 11746
all 11747
+ 0 0
= 11749 0
ind 3
add0 0
law 11752
mp 11750 11751 11753
+ 0 6
= 11755 1
s 2
s 11680
= 11758 193
refl 11757
law 11760
subst 11759 2 1 937 11761
addS 0 1
law 11763
subst 11756 11757 193 11762 11764
intro 11765
gen 11766
mp 11748 11754 11767
mp 4 11744 11768"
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
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = (n5 + n7))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))) → (((∀ n8 : Nat, (((n5 + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n6)) → False)) → False))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))))))))))))) → (n6 = (n5 + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))) → ((∃ n8 : Nat, ((n5 + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n5) * n3))) + n7)))) → (∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n6))))))))))))))))) :=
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
