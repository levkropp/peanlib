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
* 24 163
s 771
= 32 772
imp 773 10
all 774
imp 775 10
* 2 772
+ 777 6
= 578 778
imp 779 10
all 780
imp 781 10
imp 782 10
imp 776 783
imp 784 10
* 260 128
s 786
= 32 787
imp 788 10
all 789
imp 790 10
* 2 787
+ 792 6
= 135 793
imp 794 10
all 795
imp 796 10
imp 797 10
imp 791 798
imp 799 10
imp 785 800
imp 30 801
all 802
all 803
imp 49 800
imp 30 805
all 806
all 807
= 25 589
imp 809 10
all 810
imp 811 10
+ 594 14
= 135 813
imp 814 10
all 815
imp 816 10
imp 817 10
imp 812 818
imp 819 10
* 1 93
s 821
= 32 822
imp 823 10
all 824
imp 825 10
* 2 822
+ 827 6
= 26 828
imp 829 10
all 830
imp 831 10
imp 832 10
imp 826 833
imp 834 10
imp 835 315
imp 820 836
imp 314 837
imp 808 838
imp 804 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
all 847
all 848
all 849
imp 850 10
imp 770 851
imp 852 10
imp 853 10
imp 668 854
imp 855 10
imp 856 10
imp 567 857
imp 858 10
imp 859 10
imp 432 860
imp 861 10
imp 862 10
imp 383 863
imp 864 10
imp 865 10
imp 90 866
imp 867 10
imp 868 10
imp 81 869
imp 870 10"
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
* 168 792
s 1397
= 7 1398
imp 1399 89
all 1400
imp 1401 89
* 1 1398
+ 1403 5
= 1215 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
imp 1402 1409
imp 1410 89
* 889 757
s 1412
= 7 1413
imp 1414 89
all 1415
imp 1416 89
* 1 1413
+ 1418 5
= 764 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1417 1424
imp 1425 89
imp 1411 1426
imp 683 1427
all 1428
all 1429
imp 699 1426
imp 683 1431
all 1432
all 1433
= 169 1226
imp 1435 89
all 1436
imp 1437 89
+ 1231 17
= 764 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1438 1444
imp 1445 89
= 7 384
imp 1447 89
all 1448
imp 1449 89
* 1 384
+ 1451 5
= 512 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1450 1457
imp 1458 89
imp 1459 104
imp 1446 1460
imp 970 1461
imp 1434 1462
imp 1430 1463
all 1464
all 1465
all 1466
all 1467
all 1468
all 1469
all 1470
all 1471
all 1472
all 1473
imp 1474 89
imp 1396 1475
imp 1476 89
imp 1477 89
imp 1304 1478
imp 1479 89
imp 1480 89
imp 1204 1481
imp 1482 89
imp 1483 89
imp 1074 1484
imp 1485 89
imp 1486 89
imp 1029 1487
imp 1488 89
imp 1489 89
imp 722 1490
imp 1491 89
hyp
mp 716 1493 1493
mp 722 1493 1493
mp 1029 1493 1493
mp 1074 1493 1493
mp 1204 1493 1493
mp 1304 1493 1493
mp 1396 1493 1493
mp 1474 1500 1493
intro 1501
mp 1477 1499 1502
intro 1503
mp 1480 1498 1504
intro 1505
mp 1483 1497 1506
intro 1507
mp 1486 1496 1508
intro 1509
mp 1489 1495 1510
intro 1511
mp 1492 1494 1512
intro 1513
intro 1514
= 665 1341
imp 1516 89
all 1517
imp 1518 89
+ 1346 112
= 757 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1519 1525
imp 1526 89
= 7 1341
imp 1528 89
all 1529
imp 1530 89
+ 1346 5
= 757 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
= 17 1
imp 1539 1540
imp 1527 1541
= 7 1158
imp 1543 89
all 1544
imp 1545 89
+ 1163 5
= 764 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1546 1552
imp 1553 89
imp 1554 104
imp 1171 1555
all 1556
= 169 787
imp 1558 89
all 1559
imp 1560 89
+ 793 17
= 792 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
= 7 787
imp 1570 89
all 1571
imp 1572 89
+ 793 5
= 792 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1573 1579
imp 1580 89
imp 1581 104
imp 1569 1582
all 1583
all 1584
= 1215 462
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 460 1590
imp 1591 89
= 1215 617
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 616 1597
imp 1598 89
imp 1599 104
imp 1592 1600
all 1601
all 1602
all 1603
spec 630 519 1493
spec 1604 512 1605
spec 1585 168 1606
spec 1557 5 1607
spec 1542 1 1608
* 561 764
s 1610
= 7 1611
imp 1612 89
all 1613
imp 1614 89
* 1 1611
+ 1616 5
= 792 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1615 1622
imp 1623 89
imp 1624 1539
imp 1338 1625
spec 1429 17 1493
spec 1626 5 1627
mp 970 1628 1493
mp 1446 1629 1493
mp 991 1609 1630
* 561 512
s 1632
= 7 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 5
= 519 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
imp 1646 1539
imp 1338 1647
spec 1433 17 1493
spec 1648 1 1649
mp 970 1650 1493
mp 1459 1651 1493
mp 1328 1631 1652
intro 1653
intro 1654
intro 1655
intro 1656
intro 1657
gen 1658
gen 1659
gen 1660
gen 1661
gen 1662
gen 1663
gen 1664
gen 1665
gen 1666
gen 1667
mp 1474 1515 1668
intro 1669
* 889 519
s 1671
= 7 1672
imp 1673 89
all 1674
imp 1675 89
* 1 1672
+ 1677 5
= 690 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1676 1683
imp 1684 89
imp 1685 89
all 1686
* 168 690
s 1688
= 7 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 5
= 757 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
= 764 318
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 307 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
all 1715
spec 335 512 1493
spec 1716 364 1717
spec 1705 193 1718
all 915
imp 699 89
all 1721
imp 1722 89
= 757 318
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 307 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
all 1733
spec 335 364 1493
spec 1734 127 1735
spec 1723 6 1736
* 1339 757
s 1738
= 665 1739
imp 1740 89
all 1741
imp 1742 89
* 1 1739
+ 1744 112
= 764 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
* 1339 519
s 1753
= 7 1754
imp 1755 89
all 1756
imp 1757 89
* 1 1754
+ 1759 5
= 690 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1758 1765
imp 1766 89
imp 1540 89
imp 1767 1768
imp 1752 1769
imp 1338 1770
* 1156 764
s 1772
= 169 1773
imp 1774 89
all 1775
imp 1776 89
* 1 1773
+ 1778 17
= 792 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1777 1784
imp 1785 89
* 1156 690
s 1787
= 7 1788
imp 1789 89
all 1790
imp 1791 89
* 1 1788
+ 1793 5
= 757 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1792 1799
imp 1800 89
imp 1801 187
imp 1786 1802
imp 1155 1803
all 1804
spec 1288 17 1493
spec 1805 5 1806
spec 1771 1 1807
= 17 112
imp 1809 89
= 112 1
imp 1811 89
= 562 5
imp 1813 89
all 1814
imp 1815 89
imp 1812 1816
imp 635 1817
spec 210 17 1493
spec 1818 112 1819
imp 132 89
+ 364 1
= 1822 5
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
= 8 364
imp 1828 89
all 1829
imp 1830 89
imp 1827 1831
spec 206 112 1493
spec 1832 17 1833
mp 1821 1834 1493
mp 1113 1820 1835
= 112 17
= 1 112
refl 17
law 1839
subst 1838 17 112 1493 1840
mp 1837 1493 1841
intro 1842
mp 1810 1836 1843
mp 970 1808 1844
mp 847 1845 1493
mp 914 1846 1493
= 562 512
imp 1848 89
all 1849
imp 1850 89
imp 1767 1540
imp 1752 1852
imp 1851 1853
= 1151 519
imp 1855 89
all 1856
imp 1857 89
imp 1801 104
imp 1786 1859
imp 1858 1860
all 1861
spec 1862 5 1493
spec 1854 1 1863
mp 785 1864 1493
mp 847 1865 1493
mp 914 1866 1493
mp 104 1847 1867
mp 89 1493 1868
intro 1869
gen 1870
mp 1720 1737 1871
intro 1872
dne 1873
mp 89 1493 1874
intro 1875
gen 1876
mp 1687 1719 1877
intro 1878
dne 1879
intro 1880
dne 1881
mp 104 1493 1882
intro 1883
imp 1328 89
all 1885
spec 1705 6 1718
imp 1369 89
all 1888
spec 1723 168 1736
= 562 112
imp 1891 89
all 1892
imp 1893 89
= 1151 127
imp 1895 89
all 1896
imp 1897 89
= 665 1158
imp 1899 89
all 1900
imp 1901 89
+ 1163 112
= 764 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1902 1908
imp 1909 89
imp 1186 1768
imp 1910 1911
imp 1898 1912
+ 1075 1
= 1914 364
imp 1915 89
all 1916
imp 1917 89
s 1075
* 1919 764
s 1920
= 169 1921
imp 1922 89
all 1923
imp 1924 89
* 1 1921
+ 1926 17
= 792 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1925 1932
imp 1933 89
* 1919 690
s 1935
= 7 1936
imp 1937 89
all 1938
imp 1939 89
* 1 1936
+ 1941 5
= 757 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1940 1947
imp 1948 89
imp 1949 187
imp 1934 1950
imp 1918 1951
all 1952
imp 1117 1285
all 1954
all 1955
spec 1956 112 1493
spec 1953 5 1957
spec 1913 1 1958
imp 1837 89
= 127 1
imp 1961 89
= 1151 5
imp 1963 89
all 1964
imp 1965 89
imp 1962 1966
imp 1826 1967
spec 210 112 1493
spec 1968 17 1969
mp 132 1970 1493
mp 1960 1971 1493
mp 1894 1959 1972
mp 1354 1973 1493
mp 1369 1974 1493
imp 1186 1540
imp 1910 1976
imp 1155 1977
= 1914 519
imp 1979 89
all 1980
imp 1981 89
imp 1949 104
imp 1934 1983
imp 1982 1984
all 1985
spec 1986 5 1493
spec 1978 1 1987
imp 635 1966
imp 1898 1989
= 1914 17
imp 1991 89
all 1992
imp 1993 89
= 1914 5
imp 1995 89
all 1996
imp 1997 89
imp 108 1998
imp 1994 1999
all 2000
spec 125 283 1493
spec 2001 17 2002
spec 1990 127 2003
mp 1894 2004 1972
= 113 283
imp 2006 89
all 2007
imp 2008 89
= 128 561
imp 2010 89
all 2011
imp 2012 89
imp 1816 635
imp 2013 2014
= 1822 17
imp 2016 89
all 2017
imp 2018 89
imp 108 1826
imp 2019 2020
all 2021
spec 125 17 1493
spec 2022 168 2023
spec 2015 127 2024
spec 102 17 1493
mp 2009 2025 2026
mp 785 2027 1493
mp 928 2005 2028
mp 1338 1988 2029
mp 1354 2030 1493
mp 1369 2031 1493
mp 104 1975 2032
mp 89 1493 2033
intro 2034
gen 2035
mp 1889 1890 2036
intro 2037
dne 2038
mp 89 1493 2039
intro 2040
gen 2041
mp 1886 1887 2042
intro 2043
dne 2044
intro 2045
dne 2046
mp 104 1493 2047
intro 2048
mp 200 1884 2049
intro 2050
dne 2051
mp 104 1493 2052
intro 2053
mp 104 1493 1493
intro 2055
mp 187 2054 2056
intro 2057
dne 2058
intro 2059
intro 2060
intro 2061
intro 2062
intro 2063
intro 2064
gen 2065
gen 2066
gen 2067
gen 2068
gen 2069
gen 2070
gen 2071
mp 1396 1670 2072
intro 2073
= 1 5
imp 2075 89
spec 210 1 1493
spec 209 5 2077
imp 1767 264
imp 1752 2079
imp 1851 2080
imp 1801 204
imp 1786 2082
imp 1858 2083
all 2084
spec 1244 168 1493
spec 2085 5 2086
spec 2081 1 2087
imp 1826 1816
imp 1338 2089
= 1151 17
imp 2091 89
all 2092
imp 2093 89
imp 108 1966
imp 2094 2095
all 2096
spec 125 168 1493
spec 2097 112 2098
spec 2090 127 2099
mp 970 2100 1493
mp 1249 2101 1493
mp 785 2088 2102
mp 847 2103 1493
mp 914 2104 1493
mp 204 2078 2105
mp 970 1808 1493
mp 847 2107 1493
mp 914 2108 1493
refl 1
law 2110
subst 2075 1 5 1493 2111
mp 104 2109 2112
intro 2113
mp 2076 2106 2114
intro 2115
intro 2116
intro 2117
intro 2118
intro 2119
intro 2120
gen 2121
gen 2122
gen 2123
gen 2124
gen 2125
gen 2126
gen 2127
gen 2128
gen 2129
mp 1304 2074 2130
intro 2131
imp 1369 1540
imp 1527 2133
imp 1338 2134
spec 1190 5 1493
spec 2135 1 2136
s 519
* 2138 764
s 2139
= 169 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 17
= 792 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
* 2138 690
s 2154
= 7 2155
imp 2156 89
all 2157
imp 2158 89
* 1 2155
+ 2160 5
= 757 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2159 2166
imp 2167 89
imp 2168 104
imp 2153 2169
all 2170
all 2171
imp 970 1285
all 2173
all 2174
all 2175
imp 1144 104
imp 1132 2177
imp 1253 2178
all 2179
all 2180
= 216 364
imp 2182 89
all 2183
imp 2184 89
= 7 364
imp 2186 89
all 2187
imp 2188 89
imp 2185 2189
imp 2181 2190
imp 2176 2191
imp 1831 2192
imp 2172 2193
* 561 792
s 2195
= 169 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 17
= 1215 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
* 561 757
s 2210
= 7 2211
imp 2212 89
all 2213
imp 2214 89
* 1 2211
+ 2216 5
= 764 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2215 2222
imp 2223 89
imp 2224 104
imp 2209 2225
all 2226
all 2227
* 832 1215
s 2229
= 169 2230
imp 2231 89
all 2232
imp 2233 89
v n13
* 1 2230
+ 2236 17
= 2235 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2234 2242
imp 2243 89
= 7 1119
imp 2245 89
all 2246
imp 2247 89
+ 1124 5
= 792 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2248 2254
imp 2255 89
imp 2256 187
imp 2244 2257
imp 970 2258
all 2259
all 2260
all 2261
imp 1283 104
imp 1268 2263
imp 970 2264
all 2265
all 2266
imp 2267 1064
imp 2262 2268
imp 204 2269
imp 2228 2270
all 2271
* 561 1215
s 2273
= 169 2274
imp 2275 89
all 2276
imp 2277 89
* 1 2274
+ 2279 17
= 2235 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
= 792 1052
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 1050 2292
imp 2293 89
imp 2294 104
imp 2287 2295
all 2296
all 2297
* 832 2235
s 2299
= 169 2300
imp 2301 89
all 2302
imp 2303 89
v n14
* 1 2300
+ 2306 17
= 2305 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2304 2312
imp 2313 89
= 1215 907
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 906 2319
imp 2320 89
imp 2321 187
imp 2314 2322
imp 970 2323
all 2324
all 2325
all 2326
= 792 999
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 997 2332
imp 2333 89
imp 2334 104
imp 2244 2335
imp 970 2336
all 2337
all 2338
imp 2339 1064
imp 2327 2340
imp 204 2341
imp 2298 2342
all 2343
all 2344
* 561 2235
s 2346
= 169 2347
imp 2348 89
all 2349
imp 2350 89
* 1 2347
+ 2352 17
= 2305 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2351 2358
imp 2359 89
imp 2360 1060
all 2361
all 2362
* 832 2305
s 2364
= 169 2365
imp 2366 89
all 2367
imp 2368 89
v n15
* 1 2365
+ 2371 17
= 2370 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2369 2377
imp 2378 89
imp 2379 971
imp 970 2380
all 2381
all 2382
all 2383
imp 2314 1007
imp 970 2385
all 2386
all 2387
imp 2388 1064
imp 2384 2389
imp 204 2390
imp 2363 2391
all 2392
all 2393
all 2394
= 2370 1037
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 1035 2400
imp 2401 89
imp 2402 1060
all 2403
all 2404
v n16
= 2406 840
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 838 2411
imp 2412 89
imp 2413 971
imp 970 2414
all 2415
all 2416
all 2417
= 2370 984
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 982 2423
imp 2424 89
imp 2425 1007
imp 970 2426
all 2427
all 2428
imp 2429 1064
imp 2418 2430
imp 204 2431
imp 2405 2432
all 2433
all 2434
all 2435
all 2436
spec 1073 519 1493
spec 2437 512 2438
spec 2395 364 2439
spec 2345 127 2440
spec 2272 112 2441
spec 2194 17 2442
mp 1109 2443 1493
mp 1113 2444 1493
mp 1150 2445 1493
mp 1191 2446 1493
mp 359 2447 1493
mp 970 2137 2448
mp 991 2449 1493
mp 1006 2450 1493
intro 2451
intro 2452
intro 2453
intro 2454
intro 2455
intro 2456
intro 2457
gen 2458
gen 2459
gen 2460
gen 2461
gen 2462
gen 2463
gen 2464
gen 2465
mp 1204 2132 2466
intro 2467
mp 204 2078 1493
= 17 193
imp 2470 89
all 2471
= 5 0
imp 2473 89
spec 198 5 1493
= 0 5
= 0 1
imp 2477 89
imp 229 2478
spec 189 0 1493
spec 2479 5 2480
mp 225 2481 1493
= 1 17
refl 5
law 2484
subst 2483 5 0 1493 2485
mp 2476 2482 2486
intro 2487
mp 2474 2475 2488
= 7 1031
imp 2490 89
all 2491
imp 2492 89
+ 1036 5
= 690 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2493 2499
imp 2500 89
imp 2501 89
all 2502
spec 1705 17 1718
* 563 512
s 2505
= 7 2506
imp 2507 89
all 2508
imp 2509 89
* 1 2506
+ 2511 5
= 519 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2510 2517
imp 2518 89
imp 2519 89
all 2520
spec 1723 112 1736
= 283 1
= 1 127
refl 112
law 2525
subst 2524 112 127 1493 2526
= 1 364
refl 127
law 2529
subst 2528 127 168 1493 2530
subst 2523 127 112 2527 2531
spec 92 168 1493
subst 1816 168 112 2532 2533
mp 970 1808 2534
* 6 757
s 2536
= 665 2537
imp 2538 89
all 2539
imp 2540 89
* 1 2537
+ 2542 112
= 764 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2541 2548
imp 2549 89
subst 2550 127 168 1493 1493
mp 847 2535 2551
* 6 519
s 2553
= 169 2554
imp 2555 89
all 2556
imp 2557 89
* 1 2554
+ 2559 17
= 690 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2558 2565
imp 2566 89
subst 2567 127 168 1493 1493
mp 914 2552 2568
* 563 690
s 2570
= 169 2571
imp 2572 89
all 2573
imp 2574 89
* 1 2571
+ 2576 17
= 757 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2575 2582
imp 2583 89
= 665 1077
imp 2585 89
all 2586
imp 2587 89
+ 1082 112
= 764 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 1105 1540
imp 2596 2597
spec 2171 5 1493
spec 2598 1 2599
mp 2584 2600 1493
mp 2519 2601 1493
mp 104 2569 2602
mp 89 1493 2603
intro 2604
gen 2605
mp 2521 2522 2606
intro 2607
dne 2608
mp 89 1493 2609
intro 2610
gen 2611
mp 2503 2504 2612
intro 2613
dne 2614
mp 89 1493 2615
intro 2616
gen 2617
mp 2472 2489 2618
intro 2619
dne 2620
intro 2621
mp 2076 2469 2622
intro 2623
intro 2624
intro 2625
intro 2626
intro 2627
gen 2628
gen 2629
gen 2630
gen 2631
gen 2632
gen 2633
mp 1074 2468 2634
intro 2635
imp 2478 229
imp 97 2637
spec 210 0 1493
spec 2638 1 2639
spec 97 1 1493
mp 97 2640 2641
* 51 690
s 2643
= 7 2644
imp 2645 89
all 2646
imp 2647 89
* 1 2644
+ 2649 5
= 757 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2648 2655
imp 2656 89
imp 2657 89
all 2658
imp 773 89
all 2660
imp 2661 89
= 792 318
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 307 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
all 2672
spec 335 519 1493
spec 2673 512 2674
spec 2662 0 2675
= 216 0
imp 2677 89
all 2678
imp 2679 89
spec 181 0 1493
= 216 51
imp 2682 89
all 2683
imp 2684 89
imp 229 229
imp 2685 2686
imp 108 229
imp 225 2688
all 2689
spec 125 51 1493
spec 2690 51 2691
spec 2687 0 2692
spec 220 0 1493
mp 2685 2693 2694
* 889 127
s 2696
= 216 2697
imp 2698 89
all 2699
imp 2700 89
* 1 2697
+ 2702 0
= 364 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2701 2708
imp 2709 89
* 889 512
s 2711
= 876 2712
imp 2713 89
all 2714
imp 2715 89
* 1 2712
+ 2717 51
= 519 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2716 2723
imp 2724 89
= 169 112
imp 2726 89
all 2727
imp 2728 89
= 876 978
imp 2730 89
all 2731
imp 2732 89
+ 983 51
= 690 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2733 2739
imp 2740 89
= 51 1
imp 1006 2742
imp 2741 2743
imp 970 2744
spec 1373 51 1493
spec 2745 0 2746
= 7 127
imp 2748 89
all 2749
imp 2750 89
subst 2751 0 5 2486 1493
mp 2729 2747 2752
* 848 519
s 2754
= 876 2755
imp 2756 89
all 2757
imp 2758 89
* 1 2755
+ 2760 51
= 690 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2759 2766
imp 2767 89
* 875 512
s 2769
= 876 2770
imp 2771 89
all 2772
imp 2773 89
* 1 2770
+ 2775 51
= 519 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2774 2781
imp 2782 89
* 875 127
s 2784
= 216 2785
imp 2786 89
all 2787
imp 2788 89
* 1 2785
+ 2790 0
= 364 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2789 2796
imp 2797 89
imp 2798 89
imp 2783 2799
* 51 127
s 2801
= 216 2802
imp 2803 89
all 2804
imp 2805 89
* 1 2802
+ 2807 0
= 364 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
* 51 512
s 2816
= 216 2817
imp 2818 89
all 2819
imp 2820 89
* 1 2817
+ 2822 0
= 519 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
imp 2821 2828
imp 2829 89
= 876 2644
imp 2831 89
all 2832
imp 2833 89
+ 2649 51
= 757 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2834 2840
imp 2841 89
* 51 757
s 2843
= 876 2844
imp 2845 89
all 2846
imp 2847 89
* 1 2844
+ 2849 51
= 764 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2848 2855
imp 2856 89
= 216 936
imp 2858 89
all 2859
imp 2860 89
+ 941 0
= 690 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2861 2867
imp 2868 89
= 7 724
imp 2870 89
all 2871
imp 2872 89
+ 729 5
= 512 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
* 875 519
s 2882
= 876 2883
imp 2884 89
all 2885
imp 2886 89
* 1 2883
+ 2888 51
= 690 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2887 2894
imp 2895 89
* 875 364
s 2897
= 7 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 5
= 512 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
imp 2911 89
imp 2896 2912
imp 2913 89
imp 2881 2914
imp 2869 2915
imp 2857 2916
imp 359 2917
* 51 764
s 2919
= 876 2920
imp 2921 89
all 2922
imp 2923 89
* 1 2920
+ 2925 51
= 792 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2924 2931
imp 2932 89
= 169 2644
imp 2934 89
all 2935
imp 2936 89
+ 2649 17
= 757 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2937 2943
imp 2944 89
= 7 2817
imp 2946 89
all 2947
imp 2948 89
+ 2822 5
= 519 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
* 875 690
s 2958
= 890 2959
imp 2960 89
all 2961
imp 2962 89
* 1 2959
+ 2964 168
= 757 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2963 2970
imp 2971 89
= 7 2770
imp 2973 89
all 2974
imp 2975 89
+ 2775 5
= 519 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2976 2982
imp 2983 89
imp 2984 89
imp 2972 2985
imp 2986 89
imp 2957 2987
imp 2945 2988
imp 2933 2989
imp 2185 2990
all 2991
= 876 1210
imp 2993 89
all 2994
imp 2995 89
+ 1216 51
= 1215 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2996 3002
imp 3003 89
* 283 519
s 3005
= 7 3006
imp 3007 89
all 3008
imp 3009 89
* 1 3006
+ 3011 5
= 690 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3010 3017
imp 3018 89
= 890 1270
imp 3020 89
all 3021
imp 3022 89
+ 1275 168
= 764 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
imp 3031 1885
imp 3032 89
imp 3019 3033
imp 1446 3034
imp 3004 3035
imp 1117 3036
all 3037
all 3038
spec 3039 0 1493
spec 2992 0 3040
spec 2918 0 3041
mp 493 3042 1493
= 7 2844
imp 3044 89
all 3045
imp 3046 89
+ 2849 5
= 764 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
= 113 512
imp 3056 89
all 3057
imp 3058 89
imp 3019 204
imp 1446 3060
imp 3059 3061
all 3062
all 3063
all 3064
all 3039
= 216 1210
imp 3067 89
all 3068
imp 3069 89
+ 1216 0
= 1215 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3077 89
= 849 978
imp 3079 89
all 3080
imp 3081 89
+ 983 6
= 690 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3082 3088
imp 3089 89
imp 3090 89
imp 1316 3091
imp 3092 89
imp 3019 3093
imp 1446 3094
imp 3078 3095
imp 1117 3096
all 3097
all 3098
all 3099
* 168 764
s 3101
= 7 3102
imp 3103 89
all 3104
imp 3105 89
* 1 3102
+ 3107 5
= 792 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3106 3113
imp 3114 89
imp 3115 777
imp 511 3116
all 3117
all 3118
imp 1411 777
imp 683 3120
all 3121
all 3122
* 283 1215
s 3124
= 216 3125
imp 3126 89
all 3127
imp 3128 89
* 1 3125
+ 3130 0
= 2235 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3129 3136
imp 3137 89
= 7 803
imp 3139 89
all 3140
imp 3141 89
+ 808 5
= 757 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3142 3148
imp 3149 89
= 849 834
imp 3151 89
all 3152
imp 3153 89
+ 839 6
= 757 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
imp 3162 89
imp 1132 3163
imp 3164 89
imp 3150 3165
imp 1569 3166
imp 3138 3167
imp 1253 3168
all 3169
all 3170
all 3171
= 876 3125
imp 3173 89
all 3174
imp 3175 89
+ 3130 51
= 2235 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3176 3182
imp 3183 89
= 890 1119
imp 3185 89
all 3186
imp 3187 89
+ 1124 168
= 792 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3188 3194
imp 3195 89
imp 1144 89
imp 3196 3197
imp 3198 89
imp 3150 3199
imp 1569 3200
imp 3184 3201
imp 1253 3202
all 3203
all 3204
all 3205
= 113 519
imp 3207 89
all 3208
imp 3209 89
imp 3150 204
imp 1569 3211
imp 3210 3212
all 3213
all 3214
all 3215
imp 3055 950
imp 359 3217
imp 3216 3218
imp 3206 3219
imp 3172 3220
imp 3123 3221
imp 737 3222
imp 2869 3223
= 216 2644
imp 3225 89
all 3226
imp 3227 89
+ 2649 0
= 757 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3228 3234
imp 3235 89
* 168 1215
s 3237
= 7 3238
imp 3239 89
all 3240
imp 3241 89
* 1 3238
+ 3243 5
= 2235 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
imp 3251 777
imp 756 3252
all 3253
all 3254
* 283 2235
s 3256
= 216 3257
imp 3258 89
all 3259
imp 3260 89
* 1 3257
+ 3262 0
= 2305 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3261 3268
imp 3269 89
= 849 1270
imp 3271 89
all 3272
imp 3273 89
+ 1275 6
= 764 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3274 3280
imp 3281 89
imp 3282 89
imp 1268 3283
imp 3284 89
imp 1239 3285
imp 1224 3286
imp 3270 3287
imp 785 3288
all 3289
all 3290
all 3291
= 876 3257
imp 3293 89
all 3294
imp 3295 89
+ 3262 51
= 2305 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3296 3302
imp 3303 89
= 890 1255
imp 3305 89
all 3306
imp 3307 89
+ 1260 168
= 1215 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3308 3314
imp 3315 89
imp 1283 89
imp 3316 3317
imp 3318 89
imp 1239 3319
imp 1224 3320
imp 3304 3321
imp 785 3322
all 3323
all 3324
all 3325
imp 928 1241
all 3327
all 3328
all 3329
= 7 2920
imp 3331 89
all 3332
imp 3333 89
+ 2925 5
= 792 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3334 3340
imp 3341 89
imp 3342 950
imp 225 3343
imp 3330 3344
imp 3326 3345
imp 3292 3346
imp 3255 3347
imp 2830 3348
imp 3236 3349
all 3350
= 216 2844
imp 3352 89
all 3353
imp 3354 89
+ 2849 0
= 764 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
= 690 745
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 743 3368
imp 3369 89
* 168 2235
s 3371
= 7 3372
imp 3373 89
all 3374
imp 3375 89
* 1 3372
+ 3377 5
= 2305 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3376 3383
imp 3384 89
imp 3385 777
imp 756 3386
all 3387
all 3388
* 283 2305
s 3390
= 216 3391
imp 3392 89
all 3393
imp 3394 89
* 1 3391
+ 3396 0
= 2370 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3395 3402
imp 3403 89
= 169 3125
imp 3405 89
all 3406
imp 3407 89
+ 3130 17
= 2235 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3408 3414
imp 3415 89
= 792 824
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 822 3421
imp 3422 89
= 792 857
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 855 3428
imp 3429 89
imp 3430 89
imp 2244 3431
imp 3432 89
imp 3423 3433
imp 3416 3434
imp 3404 3435
imp 785 3436
all 3437
all 3438
all 3439
= 876 3391
imp 3441 89
all 3442
imp 3443 89
+ 3396 51
= 2370 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3444 3450
imp 3451 89
= 890 2230
imp 3453 89
all 3454
imp 3455 89
+ 2236 168
= 2235 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3456 3462
imp 3463 89
= 792 907
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 906 3469
imp 3470 89
imp 3471 89
imp 3464 3472
imp 3473 89
imp 3423 3474
imp 3416 3475
imp 3452 3476
imp 785 3477
all 3478
all 3479
all 3480
imp 3423 204
imp 3416 3482
imp 928 3483
all 3484
all 3485
all 3486
* 51 792
s 3488
= 7 3489
imp 3490 89
all 3491
imp 3492 89
* 1 3489
+ 3494 5
= 1215 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
imp 3502 950
imp 225 3503
imp 3487 3504
imp 3481 3505
imp 3440 3506
imp 3389 3507
imp 3370 3508
imp 3363 3509
all 3510
all 3511
= 216 2920
imp 3513 89
all 3514
imp 3515 89
+ 2925 0
= 792 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3516 3522
imp 3523 89
* 168 2305
s 3525
= 7 3526
imp 3527 89
all 3528
imp 3529 89
* 1 3526
+ 3531 5
= 2370 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3530 3537
imp 3538 89
imp 3539 777
imp 756 3540
all 3541
all 3542
* 283 2370
s 3544
= 216 3545
imp 3546 89
all 3547
imp 3548 89
* 1 3545
+ 3550 0
= 2406 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3549 3556
imp 3557 89
= 169 3257
imp 3559 89
all 3560
imp 3561 89
+ 3262 17
= 2305 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3562 3568
imp 3569 89
imp 2314 865
imp 3571 89
imp 831 3572
imp 3570 3573
imp 3558 3574
imp 785 3575
all 3576
all 3577
all 3578
= 876 3545
imp 3580 89
all 3581
imp 3582 89
+ 3550 51
= 2406 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3583 3589
imp 3590 89
= 890 2300
imp 3592 89
all 3593
imp 3594 89
+ 2306 168
= 2305 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3595 3601
imp 3602 89
imp 3603 915
imp 3604 89
imp 831 3605
imp 3570 3606
imp 3591 3607
imp 785 3608
all 3609
all 3610
all 3611
imp 3570 929
imp 928 3613
all 3614
all 3615
all 3616
* 51 1215
s 3618
= 7 3619
imp 3620 89
all 3621
imp 3622 89
* 1 3619
+ 3624 5
= 2235 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 3623 3630
imp 3631 89
imp 3632 950
imp 225 3633
imp 3617 3634
imp 3612 3635
imp 3579 3636
imp 3543 3637
imp 752 3638
imp 3524 3639
all 3640
all 3641
all 3642
= 1215 730
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 728 3648
imp 3649 89
* 168 2370
s 3651
= 7 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 5
= 2406 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
imp 3665 777
imp 756 3666
all 3667
all 3668
* 283 2406
s 3670
= 216 3671
imp 3672 89
all 3673
imp 3674 89
v n17
* 1 3671
+ 3677 0
= 3676 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3675 3683
imp 3684 89
= 2370 809
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 807 3690
imp 3691 89
= 2370 840
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 838 3697
imp 3698 89
imp 3699 865
imp 3700 89
imp 831 3701
imp 3692 3702
imp 3685 3703
imp 785 3704
all 3705
all 3706
all 3707
= 876 3671
imp 3709 89
all 3710
imp 3711 89
+ 3677 51
= 3676 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3712 3718
imp 3719 89
= 2370 895
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 894 3725
imp 3726 89
imp 3727 915
imp 3728 89
imp 831 3729
imp 3692 3730
imp 3720 3731
imp 785 3732
all 3733
all 3734
all 3735
imp 3692 929
imp 928 3737
all 3738
all 3739
all 3740
* 51 2235
s 3742
= 7 3743
imp 3744 89
all 3745
imp 3746 89
* 1 3743
+ 3748 5
= 2305 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3747 3754
imp 3755 89
imp 3756 950
imp 225 3757
imp 3741 3758
imp 3736 3759
imp 3708 3760
imp 3669 3761
imp 752 3762
imp 3650 3763
all 3764
all 3765
all 3766
all 3767
* 168 2406
s 3769
= 7 3770
imp 3771 89
all 3772
imp 3773 89
* 1 3770
+ 3775 5
= 3676 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3774 3781
imp 3782 89
imp 3783 777
imp 756 3784
all 3785
all 3786
* 283 3676
s 3788
= 216 3789
imp 3790 89
all 3791
imp 3792 89
v n18
* 1 3789
+ 3795 0
= 3794 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3793 3801
imp 3802 89
imp 3803 869
imp 785 3804
all 3805
all 3806
all 3807
= 876 3789
imp 3809 89
all 3810
imp 3811 89
+ 3795 51
= 3794 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3812 3818
imp 3819 89
imp 3820 919
imp 785 3821
all 3822
all 3823
all 3824
* 51 2305
s 3826
= 7 3827
imp 3828 89
all 3829
imp 3830 89
* 1 3827
+ 3832 5
= 2370 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3831 3838
imp 3839 89
imp 3840 950
imp 225 3841
imp 934 3842
imp 3825 3843
imp 3808 3844
imp 3787 3845
imp 752 3846
imp 737 3847
all 3848
all 3849
all 3850
all 3851
all 3852
= 3794 766
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 763 3858
imp 3859 89
imp 3860 777
imp 756 3861
all 3862
all 3863
v n19
= 3865 794
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 791 3870
imp 3871 89
imp 3872 869
imp 785 3873
all 3874
all 3875
all 3876
= 3865 881
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 880 3882
imp 3883 89
imp 3884 919
imp 785 3885
all 3886
all 3887
all 3888
= 2406 942
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 940 3894
imp 3895 89
imp 3896 950
imp 225 3897
imp 934 3898
imp 3889 3899
imp 3877 3900
imp 3864 3901
imp 752 3902
imp 737 3903
all 3904
all 3905
all 3906
all 3907
all 3908
all 3909
spec 965 690 1493
spec 3910 519 3911
spec 3853 512 3912
spec 3768 364 3913
spec 3643 127 3914
spec 3512 112 3915
spec 3351 17 3916
spec 3224 1 3917
mp 2830 3918 1493
mp 2815 3919 1493
mp 3119 3920 1493
mp 3100 3921 1493
mp 3066 3922 1493
mp 3065 3923 1493
mp 493 3924 1493
mp 2657 3925 1493
subst 3055 1 51 3926 1493
mp 2842 3043 3927
mp 2830 3928 1493
mp 2815 3929 1493
mp 2783 1493 1493
intro 3931
intro 3932
mp 2800 3930 3933
intro 3934
dne 3935
subst 2768 0 5 2486 3936
mp 2725 2753 3937
* 848 364
s 3939
= 216 3940
imp 3941 89
all 3942
imp 3943 89
* 1 3940
+ 3945 0
= 512 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3944 3951
imp 3952 89
mp 2798 1493 1493
intro 3954
intro 3955
mp 2800 3930 3956
intro 3957
dne 3958
subst 3953 0 5 2486 3959
mp 2710 3938 3960
spec 92 51 1493
subst 229 51 0 3961 3962
mp 2680 2695 3963
mp 2680 2681 3964
mp 89 1493 3965
intro 3966
gen 3967
mp 2659 2676 3968
intro 3969
dne 3970
intro 3971
refl 0
law 3973
subst 191 0 1 1493 3974
mp 191 3972 3975
intro 3976
mp 2478 2642 3977
intro 3978
intro 3979
intro 3980
intro 3981
intro 3982
intro 3983
intro 3984
intro 3985
intro 3986
intro 3987
gen 3988
gen 3989
gen 3990
gen 3991
gen 3992
gen 3993
gen 3994
gen 3995
mp 1029 2636 3996
intro 3997
spec 214 1 1493
spec 213 51 3999
imp 2657 777
imp 493 4001
spec 780 0 1493
spec 4002 1 4003
mp 225 4004 1493
mp 949 4005 1493
mp 777 4000 4006
mp 191 1493 3975
intro 4008
mp 2478 2642 4009
mp 229 4007 4010
mp 950 1493 4011
intro 4012
* 875 112
s 4014
= 876 4015
imp 4016 89
all 4017
imp 4018 89
* 1 4015
+ 4020 51
= 127 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4019 4026
imp 4027 89
= 216 2898
imp 4029 89
all 4030
imp 4031 89
+ 2903 0
= 512 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4032 4038
imp 4039 89
= 216 2770
imp 4041 89
all 4042
imp 4043 89
+ 2775 0
= 519 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
= 7 2785
imp 4053 89
all 4054
imp 4055 89
+ 2790 5
= 364 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4056 4062
imp 4063 89
imp 4064 720
imp 4052 4065
imp 493 4066
= 169 2883
imp 4068 89
all 4069
imp 4070 89
+ 2888 17
= 690 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4071 4077
imp 4078 89
imp 2911 204
imp 4079 4080
imp 359 4081
all 4082
spec 933 51 1493
spec 4083 0 4084
spec 4067 51 4085
mp 225 4086 1493
imp 4028 89
imp 4040 4088
= 7 2802
imp 4090 89
all 4091
imp 4092 89
+ 2807 5
= 364 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4093 4099
imp 4100 89
= 849 2785
imp 4102 89
all 4103
imp 4104 89
+ 2790 6
= 364 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4105 4111
imp 4112 89
imp 4113 89
imp 4052 4114
imp 4115 89
imp 4101 4116
imp 2830 4117
imp 3236 4118
imp 493 4119
= 169 936
imp 4121 89
all 4122
imp 4123 89
+ 941 17
= 690 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4124 4130
imp 4131 89
= 849 2898
imp 4133 89
all 4134
imp 4135 89
+ 2903 6
= 512 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 4136 4142
imp 4143 89
imp 4144 89
imp 4079 4145
imp 4146 89
imp 2881 4147
imp 4132 4148
imp 3363 4149
imp 359 4150
all 4151
spec 873 0 1493
spec 4152 0 4153
spec 4120 0 4154
mp 225 4155 1493
subst 2657 1 0 1493 1493
mp 2869 4156 4157
mp 737 4158 1493
mp 752 4159 1493
mp 4040 1493 1493
intro 4161
intro 4162
mp 4089 4160 4163
intro 4164
dne 4165
mp 4040 4087 4166
mp 4028 1493 1493
intro 4168
intro 4169
mp 4089 4160 4170
intro 4171
dne 4172
mp 4028 4167 4173
mp 2680 2695 4174
mp 2680 2681 4175
intro 4176
dne 4177
mp 950 1493 4178
intro 4179
mp 192 4013 4180
intro 4181
dne 4182
intro 4183
intro 4184
intro 4185
intro 4186
intro 4187
intro 4188
intro 4189
intro 4190
gen 4191
gen 4192
gen 4193
gen 4194
gen 4195
gen 4196
gen 4197
gen 4198
mp 966 3998 4199
intro 4200
spec 213 0 3999
mp 720 4202 1493
mp 97 4203 2641
intro 4204
gen 4205
mp 722 4201 4206
intro 4207
imp 363 268
imp 229 4209
all 4210
+ 364 17
+ 4212 1
= 4213 5
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4211 4218
imp 4219 89
imp 4220 89
imp 229 4221
imp 4222 89
imp 4223 89
all 4224
+ 512 112
+ 4226 1
= 4227 5
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 271 4232
imp 4233 89
imp 4234 89
imp 229 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
spec 281 113 1493
spec 4240 5 4241
* 563 5
s 4243
= 562 4244
imp 4245 89
all 4246
imp 4247 89
* 1 4244
+ 4249 127
= 17 4250
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 4248 4255
imp 4256 89
= 169 519
imp 4258 89
all 4259
imp 4260 89
imp 1702 325
imp 4261 4262
all 4263
all 4264
imp 4265 89
imp 4257 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 699 650
imp 683 4275
all 4276
all 4277
imp 4278 89
all 4279
imp 1831 268
imp 229 4281
all 4282
+ 512 1
= 4284 5
imp 4285 89
all 4286
imp 4287 89
imp 1702 650
imp 4261 4289
all 4290
all 4291
imp 4292 89
all 4293
imp 4294 89
imp 4288 4295
imp 4283 4296
imp 229 4297
+ 519 1
= 4299 5
imp 4300 89
all 4301
imp 4302 89
imp 773 650
imp 511 4304
all 4305
all 4306
imp 4307 89
all 4308
imp 4309 89
imp 4303 4310
imp 271 4311
imp 229 4312
all 4313
+ 690 1
= 4315 5
imp 4316 89
all 4317
imp 4318 89
= 792 521
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 518 4324
imp 4325 89
imp 4326 650
imp 511 4327
all 4328
all 4329
imp 4330 89
all 4331
imp 4332 89
imp 4319 4333
imp 271 4334
imp 229 4335
all 4336
all 4337
spec 663 127 1493
spec 4338 112 4339
spec 4314 17 4340
spec 4298 1 4341
mp 229 4342 1493
mp 4211 4343 1493
= 1822 4212
imp 4345 89
all 4346
imp 4347 89
= 4284 4226
imp 4349 89
all 4350
imp 4351 89
imp 4231 4288
imp 4352 4353
= 4299 17
imp 4355 89
all 4356
imp 4357 89
imp 108 4303
imp 4358 4359
all 4360
+ 127 5
spec 125 127 1493
spec 4361 4362 4363
spec 4354 1 4364
= 4362 4362
spec 4346 5 1493
refl 4362
law 4368
mp 4366 4367 4369
intro 4370
mp 4348 4365 4371
mp 4217 4372 1493
mp 1826 4344 4373
* 1075 5
s 4375
= 1151 4376
imp 4377 89
all 4378
imp 4379 89
* 1 4376
+ 4381 364
= 17 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4380 4387
imp 4388 89
= 169 690
imp 4390 89
all 4391
imp 4392 89
imp 773 325
imp 4393 4394
all 4395
all 4396
imp 4397 89
imp 4389 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
* 563 112
s 4407
= 562 4408
imp 4409 89
all 4410
imp 4411 89
* 1 4408
+ 4413 127
= 5 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4412 4419
imp 4420 89
= 7 381
imp 4422 89
all 4423
imp 4424 89
* 1 381
+ 4426 5
= 127 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4425 4432
imp 4433 89
= 112 4427
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4425 4439
imp 4440 89
imp 4434 4441
imp 4261 4442
all 4443
all 4444
imp 4445 89
imp 4421 4446
imp 4447 89
imp 4448 89
all 4449
imp 1831 416
imp 229 4451
all 4452
= 8 512
imp 4454 89
all 4455
imp 4456 89
imp 4457 497
imp 229 4458
all 4459
* 1075 127
s 4461
= 169 4462
imp 4463 89
all 4464
imp 4465 89
* 1 4462
+ 4467 17
= 5 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4466 4473
imp 4474 89
= 364 521
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 518 4480
imp 4481 89
imp 4482 535
imp 4393 4483
all 4484
all 4485
imp 4486 89
imp 4475 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 264 4492
imp 4460 4493
imp 493 4494
imp 264 368
imp 229 4496
all 4497
= 169 384
imp 4499 89
all 4500
imp 4501 89
+ 1451 17
= 5 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4502 4508
imp 4509 89
= 512 692
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 689 4515
imp 4516 89
= 112 692
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 689 4522
imp 4523 89
imp 4517 4524
imp 511 4525
all 4526
all 4527
imp 4528 89
imp 4510 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 363 4534
imp 4498 4535
imp 359 4536
all 4537
spec 551 1 1493
spec 550 5 4539
spec 4538 112 4540
spec 4495 17 4541
mp 225 4542 1493
mp 4453 4543 1493
= 4227 17
imp 4545 89
all 4546
imp 4547 89
= 113 4226
imp 4549 89
all 4550
imp 4551 89
+ 519 127
= 128 4553
imp 4554 89
all 4555
imp 4556 89
+ 4553 1
= 4558 5
imp 4559 89
all 4560
imp 4561 89
imp 4562 635
imp 4557 4563
spec 2022 4212 2023
spec 4564 5 4565
+ 17 364
= 4567 4212
spec 4550 364 1493
+ 1 112
= 113 4570
spec 15 17 1493
spec 4571 364 4572
mp 4568 4569 4573
intro 4574
mp 4552 4566 4575
mp 4548 4576 1493
mp 117 4544 4577
* 2138 5
s 4579
= 1914 4580
imp 4581 89
all 4582
imp 4583 89
* 1 4580
+ 4585 512
= 17 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4584 4591
imp 4592 89
= 169 757
imp 4594 89
all 4595
imp 4596 89
imp 3115 325
imp 4597 4598
all 4599
all 4600
imp 4601 89
imp 4593 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
spec 4608 1 1493
imp 1702 4441
imp 4261 4612
all 4613
all 4614
imp 4615 89
imp 4421 4616
imp 4617 89
spec 4401 17 1493
mp 4421 1493 1493
= 665 690
imp 4621 89
all 4622
imp 4623 89
= 364 824
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 822 4629
imp 4630 89
= 127 824
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 822 4636
imp 4637 89
imp 4631 4638
imp 4624 4639
= 364 692
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 689 4645
imp 4646 89
imp 4517 4647
imp 4597 4648
all 4649
spec 4650 5 1493
spec 4640 1 4651
mp 4261 4652 1493
imp 1239 4631
imp 4624 4654
imp 3115 4517
imp 4597 4656
all 4657
spec 4658 5 1493
spec 4655 1 4659
mp 4261 4660 1493
mp 1702 4661 1493
mp 4434 4653 4662
intro 4663
intro 4664
gen 4665
gen 4666
mp 4615 4620 4667
intro 4668
mp 4618 4619 4669
intro 4670
mp 4403 4611 4671
intro 4672
intro 4673
mp 4445 1493 1493
intro 4675
intro 4676
mp 4447 1493 4677
intro 4678
dne 4679
mp 4445 4674 4680
intro 4681
intro 4620
intro 4683
mp 4447 1493 4684
intro 4685
dne 4686
mp 4421 4682 4687
intro 4688
mp 4448 4689 1493
mp 4610 1493 4690
intro 4691
gen 4692
mp 4450 4578 4693
intro 4694
dne 4695
mp 4406 1493 4696
intro 4697
gen 4698
mp 4280 4374 4699
intro 4700
dne 4701
intro 4702
mp 4217 1493 1493
intro 4704
intro 4705
mp 4219 1493 4706
intro 4707
dne 4708
mp 4217 4703 4709
intro 4710
mp 4211 1493 1493
intro 4712
intro 4713
mp 4219 1493 4714
intro 4715
dne 4716
mp 4211 4711 4717
intro 4718
mp 4220 1493 1493
intro 4720
intro 4721
mp 4222 1493 4722
intro 4723
dne 4724
mp 4220 4719 4725
intro 4726
mp 229 1493 1493
intro 4728
intro 4729
mp 4222 1493 4730
intro 4731
dne 4732
mp 229 4727 4733
intro 4734
mp 4223 4735 1493
mp 4274 1493 4736
intro 4737
gen 4738
mp 4225 4242 4739
intro 4740
dne 4741
gen 4742
gen 4743
gen 4744
gen 4745
mp 716 4208 4746
intro 4747
imp 699 4441
imp 756 4749
all 4750
all 4751
imp 4752 89
all 4753
imp 4754 89
imp 264 4755
all 4756
= 25 17
imp 4758 89
all 4759
imp 4760 89
spec 4756 5 1493
spec 92 5 1493
mp 4761 4762 4763
intro 4764
= 169 561
imp 4766 89
all 4767
imp 4768 89
imp 4769 4749
all 4770
all 4771
imp 4772 89
all 4773
imp 4774 89
imp 423 4775
imp 4756 4776
all 4777
= 2 17
imp 4779 89
all 4780
imp 4781 89
= 169 0
imp 4783 89
all 4784
imp 4785 89
imp 4786 651
all 4787
all 4788
imp 4789 89
all 4790
imp 4791 89
imp 4782 4792
ind 4756
= 512 4427
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4425 4799
imp 4800 89
= 0 318
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 307 4806
imp 4807 89
imp 4801 4808
imp 4786 4809
all 4810
all 4811
spec 4790 0 1493
= 169 17
imp 4814 89
all 4815
imp 4816 89
spec 181 5 1493
= 665 0
imp 4819 89
all 4820
imp 4821 89
= 665 5
imp 4823 89
all 4824
imp 4825 89
imp 97 4826
imp 4822 4827
= 562 17
imp 4829 89
all 4830
imp 4831 89
imp 108 1816
imp 4832 4833
all 4834
spec 125 6 1493
spec 4835 0 4836
spec 4828 5 4837
mp 4786 4838 1493
spec 97 5 1493
mp 4782 4839 4840
mp 4817 4818 4841
intro 4842
dne 4843
intro 4844
intro 4845
gen 4846
gen 4847
mp 4812 4813 4848
intro 4849
intro 4850
mp 4793 4794 4851
mp 264 1493 1493
= 169 563
imp 4854 89
all 4855
imp 4856 89
imp 1702 535
imp 4857 4858
all 4859
all 4860
imp 4861 89
all 4862
imp 4863 89
imp 831 89
all 4865
spec 1723 5 1736
= 169 1075
imp 4868 89
all 4869
imp 4870 89
imp 773 4524
imp 4871 4872
all 4873
all 4874
imp 4875 89
all 4876
imp 4877 89
= 169 1046
imp 4879 89
all 4880
imp 4881 89
+ 1051 17
= 5 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4882 4888
imp 4889 89
imp 4647 4524
imp 683 4891
all 4892
all 4893
imp 4894 89
imp 4890 4895
imp 4896 89
imp 4897 89
all 4898
= 59 512
imp 4900 89
all 4901
imp 4902 89
imp 1831 4903
imp 229 4904
all 4905
= 169 2506
imp 4907 89
all 4908
imp 4909 89
+ 2511 17
= 5 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4910 4916
imp 4917 89
= 512 1695
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 1693 4923
imp 4924 89
= 112 1695
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 1693 4930
imp 4931 89
imp 4925 4932
imp 4261 4933
all 4934
all 4935
imp 4936 89
imp 4918 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 1831 4942
imp 4906 4943
imp 2185 4944
= 216 512
imp 4946 89
all 4947
imp 4948 89
= 59 519
imp 4950 89
all 4951
imp 4952 89
imp 264 4953
imp 229 4954
all 4955
= 169 3006
imp 4957 89
all 4958
imp 4959 89
+ 3011 17
= 5 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4960 4966
imp 4967 89
= 519 766
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 763 4973
imp 4974 89
= 112 766
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 763 4980
imp 4981 89
imp 4975 4982
imp 511 4983
all 4984
all 4985
imp 4986 89
imp 4968 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4457 4992
imp 4956 4993
imp 4949 4994
all 4995
= 690 521
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 518 5001
imp 5002 89
imp 5003 535
imp 511 5004
all 5005
all 5006
imp 5007 89
imp 507 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 264 5013
imp 500 5014
imp 493 5015
all 5016
all 5017
spec 551 5 1493
spec 5018 112 5019
spec 4996 17 5020
spec 4945 1 5021
mp 359 5022 1493
= 8 519
imp 5024 89
all 5025
imp 5026 89
imp 5027 4903
imp 229 5028
spec 5029 1 1493
mp 229 5030 1493
= 128 512
imp 5032 89
all 5033
imp 5034 89
= 25 364
imp 5036 89
all 5037
imp 5038 89
imp 1826 108
imp 5039 5040
spec 125 1 1493
spec 124 112 5042
spec 5041 364 5043
mp 363 5044 1493
mp 5035 5045 1493
mp 4457 5031 5046
intro 5047
intro 5048
gen 5049
mp 371 5023 5050
= 4299 127
imp 5052 89
all 5053
imp 5054 89
= 25 690
imp 5056 89
all 5057
imp 5058 89
imp 4319 108
imp 5059 5060
spec 124 512 5042
spec 5061 112 5062
= 8 690
imp 5064 89
all 5065
imp 5066 89
imp 2501 5067
= 8 757
imp 5069 89
all 5070
imp 5071 89
imp 1702 5072
all 5073
= 8 764
imp 5075 89
all 5076
imp 5077 89
imp 1712 5078
all 5079
all 5080
spec 556 512 1493
spec 5081 364 5082
spec 5074 17 5083
spec 5068 1 5084
mp 831 5085 1493
mp 5027 5063 5086
mp 5055 5087 1493
mp 363 5051 5088
= 169 2138
imp 5090 89
all 5091
imp 5092 89
imp 3115 4932
imp 5093 5094
all 5095
all 5096
imp 5097 89
all 5098
imp 5099 89
spec 5098 1 1493
= 5 364
imp 5102 89
= 512 3143
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 3142 5108
imp 5109 89
= 127 3143
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 3142 5115
imp 5116 89
imp 5110 5117
imp 1253 5118
= 364 766
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 763 5124
imp 5125 89
imp 4975 5126
imp 4393 5127
all 5128
spec 5129 5 1493
spec 5119 1 5130
mp 683 5131 1493
imp 1581 5110
imp 1253 5133
imp 1411 4975
imp 4393 5135
all 5136
spec 5137 5 1493
spec 5134 1 5138
mp 683 5139 1493
mp 773 5140 1493
mp 4647 5132 5141
intro 5142
= 25 512
imp 5144 89
all 5145
imp 5146 89
imp 1768 4826
imp 121 5148
spec 210 5 1493
spec 5149 364 5150
= 665 6
imp 5152 89
all 5153
imp 5154 89
imp 5155 121
spec 252 5 1493
spec 5156 364 5157
mp 4871 5158 1493
mp 5147 5151 5159
mp 5103 5160 1493
mp 683 5143 5161
mp 4524 1493 5162
intro 5163
* 6 690
s 5165
= 169 5166
imp 5167 89
all 5168
imp 5169 89
* 1 5166
+ 5171 17
= 127 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5170 5177
imp 5178 89
subst 2483 5 364 1493 2485
= 7 1077
imp 5181 89
all 5182
imp 5183 89
+ 1082 5
= 764 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5184 5190
imp 5191 89
= 127 2161
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 2159 5197
imp 5198 89
= 562 1077
imp 5200 89
all 5201
imp 5202 89
+ 1082 127
= 764 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5203 5209
imp 5210 89
= 1151 2140
imp 5212 89
all 5213
imp 5214 89
+ 2145 364
= 792 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
= 7 2140
imp 5224 89
all 5225
imp 5226 89
+ 2145 5
= 792 5228
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 5227 5233
imp 5234 89
imp 5235 1961
imp 5223 5236
s 690
* 5238 792
s 5239
= 169 5240
imp 5241 89
all 5242
imp 5243 89
* 1 5240
+ 5245 17
= 1215 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5244 5251
imp 5252 89
= 7 5240
imp 5254 89
all 5255
imp 5256 89
+ 5245 5
= 1215 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 104
imp 5253 5266
all 5267
= 7 3125
imp 5269 89
all 5270
imp 5271 89
+ 3130 5
= 2235 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5272 5278
imp 5279 89
imp 5280 104
imp 3416 5281
all 5282
all 5283
= 2305 462
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 460 5289
imp 5290 89
= 2305 617
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 616 5296
imp 5297 89
imp 5298 104
imp 5291 5299
all 5300
all 5301
all 5302
spec 630 757 1493
spec 5303 690 5304
spec 5284 364 5305
spec 5268 112 5306
spec 5237 1 5307
mp 5211 5308 1493
mp 5192 5309 1493
subst 5199 112 1 5310 1493
intro 5311
* 6 764
s 5313
= 169 5314
imp 5315 89
all 5316
imp 5317 89
* 1 5314
+ 5319 17
= 792 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5318 5325
imp 5326 89
= 1 512
refl 364
law 5329
subst 5328 364 5 5180 5330
subst 5327 5 364 5331 1493
mp 5192 5312 5332
subst 5179 364 5 5180 5333
mp 4524 1493 5334
intro 5335
mp 5103 5164 5336
intro 5337
dne 5338
intro 5339
intro 5340
gen 5341
gen 5342
mp 4875 5101 5343
intro 5344
intro 5345
mp 4894 1493 1493
intro 5347
intro 5348
mp 4896 1493 5349
intro 5350
dne 5351
mp 4894 5346 5352
intro 5353
mp 4890 1493 1493
intro 5355
intro 5356
mp 4896 1493 5357
intro 5358
dne 5359
mp 4890 5354 5360
intro 5361
mp 4897 5362 1493
mp 5100 1493 5363
intro 5364
gen 5365
mp 4899 5089 5366
intro 5367
dne 5368
mp 4878 1493 5369
intro 5370
gen 5371
mp 4866 4867 5372
intro 5373
dne 5374
mp 4864 1493 5375
intro 5376
gen 5377
mp 4754 4853 5378
intro 5379
dne 5380
intro 5381
= 25 168
imp 5383 89
all 5384
imp 5385 89
imp 186 108
imp 5386 5387
spec 124 193 5042
spec 5388 17 5389
spec 102 1 1493
mp 102 5390 5391
mp 423 5392 1493
mp 264 5382 5393
intro 5394
intro 5395
gen 5396
mp 4778 4852 5397
mp 4757 4765 5398
intro 5399
intro 5400
intro 5401
gen 5402
gen 5403
gen 5404
gen 5405
mp 664 4748 5406
intro 5407
+ 470 5
= 5409 364
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 616 5414
imp 5415 89
+ 470 17
= 5417 364
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 460 5422
imp 5423 89
= 665 1046
imp 5425 89
all 5426
imp 5427 89
* 1046 1
+ 5429 112
= 5430 512
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5428 5435
imp 5436 89
+ 5429 5
= 5438 512
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 1050 5443
imp 5444 89
imp 5445 1540
imp 5437 5446
* 2506 1
+ 5448 17
= 5449 519
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 4910 5454
imp 5455 89
+ 5448 5
= 5457 519
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 2510 5462
imp 5463 89
imp 5464 104
imp 5456 5465
all 5466
= 587 690
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 586 5472
imp 5473 89
= 289 690
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 287 5479
imp 5480 89
imp 5481 104
imp 5474 5482
all 5483
all 5484
spec 606 127 1493
spec 5485 302 5486
spec 5467 5 5487
spec 5447 1 5488
imp 1059 5445
* 514 1
+ 5491 5
= 5492 519
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 518 5497
imp 5498 89
imp 528 5499
all 5500
= 690 318
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 307 5506
imp 5507 89
= 309 690
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 307 5513
imp 5514 89
imp 5508 5515
all 5516
all 5517
spec 611 127 1493
spec 5518 112 5519
spec 5501 17 5520
spec 5490 5 5521
mp 469 5522 1493
mp 5424 5489 5523
spec 5490 1 5521
mp 624 5525 1493
mp 5416 5524 5526
intro 5527
intro 5528
gen 5529
gen 5530
gen 5531
gen 5532
gen 5533
mp 631 5408 5534
intro 5535
mp 307 1493 1493
intro 5537
intro 5538
mp 324 1493 5539
intro 5540
dne 5541
mp 307 1493 5542
mp 322 1493 1493
intro 5544
intro 5545
mp 324 1493 5546
intro 5547
dne 5548
spec 5419 1 1493
* 428 5
+ 5551 17
= 5552 1
subst 2528 127 318 1493 2530
= 5552 42
= 470 461
spec 66 303 1493
spec 5556 1 5557
refl 309
law 5559
subst 5555 308 317 5558 5560
subst 5553 318 127 5554 5561
mp 310 5550 5562
intro 5563
mp 5421 1493 5564
intro 5565
gen 5566
mp 321 5549 5567
intro 5568
dne 5569
mp 313 5543 5570
intro 5571
intro 5572
gen 5573
gen 5574
gen 5575
gen 5576
mp 612 5536 5577
intro 5578
imp 573 89
all 5580
+ 568 17
= 569 5582
+ 1 127
= 5584 4570
= 127 112
imp 5585 5586
+ 1 364
= 5588 13
= 364 5
imp 5589 5590
all 5591
spec 46 112 1493
spec 5592 17 5593
spec 5587 568 5594
* 563 17
+ 5596 127
= 5597 1
= 512 1
* 563 1
+ 5600 112
+ 5596 112
= 5601 5602
imp 264 1540
imp 121 5604
spec 214 5 1493
spec 5605 1 5606
= 665 563
imp 5608 89
all 5609
imp 5610 89
= 562 1075
imp 5612 89
all 5613
imp 5614 89
+ 4243 112
= 5616 512
+ 5600 127
= 5618 512
imp 5619 204
imp 5617 5620
imp 5615 5621
= 1151 2138
imp 5623 89
all 5624
imp 5625 89
+ 4375 127
= 5627 519
* 1075 1
+ 5629 364
= 5630 519
imp 5631 204
imp 5628 5632
imp 5626 5633
all 5634
= 1914 5238
imp 5636 89
all 5637
imp 5638 89
+ 4579 364
= 5640 690
* 2138 1
+ 5642 17
= 5643 690
imp 5644 204
imp 5641 5645
imp 5639 5646
all 5647
all 5648
s 757
= 562 5650
imp 5651 89
all 5652
imp 5653 89
* 5238 5
+ 5655 112
= 5656 757
* 5238 1
+ 5658 17
= 5659 757
imp 5660 204
imp 5657 5661
imp 5654 5662
all 5663
all 5664
all 5665
= 569 764
= 572 764
imp 5668 204
imp 5667 5669
imp 567 5670
all 5671
all 5672
all 5673
all 5674
spec 581 364 1493
spec 5675 127 5676
spec 5666 17 5677
spec 5649 112 5678
spec 5635 1 5679
spec 5622 5 5680
mp 5611 5681 1493
mp 573 5682 1493
mp 570 5683 1493
mp 108 5607 5684
= 1151 1075
imp 5686 89
all 5687
imp 5688 89
= 5597 512
= 5601 512
imp 5691 264
imp 5690 5692
imp 5689 5693
= 1914 2138
imp 5695 89
all 5696
imp 5697 89
+ 4375 364
= 5699 519
+ 5629 127
= 5701 519
imp 5702 204
imp 5700 5703
imp 5698 5704
all 5705
+ 2138 1
= 5707 5238
imp 5708 89
all 5709
imp 5710 89
+ 4579 512
= 5712 690
imp 5713 5645
imp 5711 5714
all 5715
all 5716
spec 5666 112 5677
spec 5717 17 5718
spec 5706 5 5719
spec 5694 1 5720
mp 567 5721 1493
mp 570 5722 1493
mp 573 5723 1493
mp 204 5685 5724
subst 2483 5 1 5725 2485
subst 2075 1 5 5726 2111
refl 5582
law 5728
subst 5603 5 1 5727 5729
= 1 5616
refl 572
law 5732
subst 5731 572 364 1493 5733
subst 5599 572 5582 5730 5734
subst 5598 364 5582 5735 1493
mp 5583 5595 5736
mp 1837 1493 5737
intro 5738
gen 5739
mp 5581 1493 5740
intro 5741
dne 5742
mp 37 1493 5743
intro 5744
gen 5745
mp 590 1493 5746
intro 5747
dne 5748
intro 5749
mp 598 1493 1493
intro 5751
intro 5752
mp 600 1493 5753
intro 5754
dne 5755
mp 598 5750 5756
intro 5757
mp 287 1493 1493
intro 5759
intro 5760
mp 600 1493 5761
intro 5762
dne 5763
mp 287 5758 5764
intro 5765
mp 601 5766 1493
intro 5767
mp 591 1493 1493
intro 5769
intro 5770
mp 593 1493 5771
intro 5772
dne 5773
mp 591 5768 5774
intro 5775
mp 586 1493 1493
intro 5777
intro 5778
mp 593 1493 5779
intro 5780
dne 5781
mp 586 5776 5782
intro 5783
mp 594 5784 1493
intro 5785
intro 5786
gen 5787
gen 5788
gen 5789
gen 5790
mp 607 5579 5791
intro 5792
s 5597
+ 5794 1
= 5795 5597
imp 5796 89
all 5797
imp 5798 89
spec 181 569 1493
+ 5616 1
= 5801 5597
imp 5802 89
all 5803
imp 5804 89
= 5795 5616
imp 5806 89
all 5807
imp 5808 89
* 1075 112
+ 5810 364
s 5811
+ 5812 1
* 1075 17
+ 5814 127
= 5813 5815
imp 5816 89
all 5817
imp 5818 89
+ 5815 1
= 5820 5
imp 5821 89
all 5822
imp 5823 89
= 5813 5
imp 5825 89
all 5826
imp 5827 89
imp 5824 5828
imp 5819 5829
* 2138 127
+ 5831 512
s 5832
+ 5833 1
= 5834 17
imp 5835 89
all 5836
imp 5837 89
= 5834 5
imp 5839 89
all 5840
imp 5841 89
imp 108 5842
imp 5838 5843
all 5844
s 569
spec 125 5846 1493
spec 5845 572 5847
spec 5830 569 5848
+ 5596 563
+ 5850 1
= 5851 5616
imp 5852 89
all 5853
imp 5854 89
= 5795 5850
imp 5856 89
all 5857
imp 5858 89
+ 5810 1075
= 5813 5860
imp 5861 89
all 5862
imp 5863 89
+ 5860 1
= 5865 5
imp 5866 89
all 5867
imp 5868 89
imp 5869 5828
imp 5864 5870
+ 568 561
spec 5845 5872 5847
spec 5871 572 5873
+ 5596 561
+ 5875 1
= 5876 5850
imp 5877 89
all 5878
imp 5879 89
= 5795 5875
imp 5881 89
all 5882
imp 5883 89
+ 5810 563
= 5813 5885
imp 5886 89
all 5887
imp 5888 89
+ 5885 1
= 5890 5
imp 5891 89
all 5892
imp 5893 89
imp 5894 5828
imp 5889 5895
+ 568 283
spec 5845 5897 5847
spec 5896 5872 5898
= 5846 5897
= 5794 1
imp 5901 5828
spec 110 5846 1493
spec 5902 5897 5903
= 1 5875
addS 568 112
law 5906
refl 5897
law 5908
subst 5905 5897 5846 5907 5909
mp 5900 5904 5910
mp 5884 5899 5911
+ 5596 1
= 5913 5596
imp 5914 89
all 5915
imp 5916 89
+ 5810 1
= 5918 5810
imp 5919 89
all 5920
imp 5921 89
+ 5810 5
= 5890 5923
imp 5924 89
all 5925
imp 5926 89
imp 1966 5927
imp 5922 5928
+ 5831 1
= 5930 5831
imp 5931 89
all 5932
imp 5933 89
+ 5831 17
+ 5935 1
+ 5831 5
= 5936 5937
imp 5938 89
all 5939
imp 5940 89
imp 108 5941
imp 5934 5942
all 5943
* 5238 364
+ 5945 1
= 5946 112
imp 5947 89
all 5948
imp 5949 89
+ 5945 17
+ 5951 1
= 5952 135
imp 5953 89
all 5954
imp 5955 89
imp 108 5956
imp 5950 5957
all 5958
all 5959
spec 144 568 1493
spec 5960 568 5961
spec 5944 283 5962
spec 5929 561 5963
spec 92 568 1493
mp 5917 5964 5965
mp 567 5966 1493
mp 5880 5912 5967
mp 5859 5874 5968
+ 4243 1
= 5970 5616
imp 5971 89
all 5972
imp 5973 89
= 5851 4243
imp 5975 89
all 5976
imp 5977 89
= 5865 5814
imp 5979 89
all 5980
imp 5981 89
+ 5814 1
= 5983 5
imp 5984 89
all 5985
imp 5986 89
imp 5987 5869
imp 5982 5988
+ 5831 2138
+ 5990 1
= 5991 17
imp 5992 89
all 5993
imp 5994 89
= 5991 5
imp 5996 89
all 5997
imp 5998 89
imp 108 5999
imp 5995 6000
all 6001
spec 125 5872 1493
spec 6002 571 6003
spec 5989 572 6004
* 563 168
+ 6006 1
= 6007 4243
imp 6008 89
all 6009
imp 6010 89
= 5851 6006
imp 6012 89
all 6013
imp 6014 89
* 1075 283
= 5865 6016
imp 6017 89
all 6018
imp 6019 89
+ 6016 1
= 6021 5
imp 6022 89
all 6023
imp 6024 89
imp 6025 5869
imp 6020 6026
* 561 6
spec 6002 6028 6003
spec 6027 571 6029
= 5872 6028
= 5850 1
imp 6032 5869
spec 110 5872 1493
spec 6033 6028 6034
= 1 6006
mulS 561 5
law 6037
refl 6028
law 6039
subst 6036 6028 5872 6038 6040
mp 6031 6035 6041
mp 6015 6030 6042
= 1151 563
imp 6044 89
all 6045
imp 6046 89
= 1914 1075
imp 6048 89
all 6049
imp 6050 89
= 6021 4375
imp 6052 89
all 6053
imp 6054 89
imp 4826 6055
imp 6051 6056
= 5707 2138
imp 6058 89
all 6059
imp 6060 89
* 2138 17
+ 6062 1
= 6063 4579
imp 6064 89
all 6065
imp 6066 89
imp 108 6067
imp 6061 6068
all 6069
+ 5238 1
= 6071 112
imp 6072 89
all 6073
imp 6074 89
* 5238 17
+ 6076 1
= 6077 148
imp 6078 89
all 6079
imp 6080 89
imp 108 6081
imp 6075 6082
all 6083
all 6084
spec 157 561 1493
spec 6085 561 6086
spec 6070 6 6087
spec 6057 1 6088
spec 92 561 1493
mp 6047 6089 6090
mp 186 6091 1493
mp 6011 6043 6092
mp 5978 6005 6093
= 572 572
spec 5972 17 1493
mp 6095 6096 5733
intro 6097
mp 5974 6094 6098
mp 5855 5969 6099
mp 5809 5849 6100
= 572 569
= 5616 1
imp 6103 5824
spec 110 572 1493
spec 6104 569 6105
= 1 5597
refl 569
law 6108
subst 6107 569 364 1493 6109
subst 6103 364 569 6110 1493
mp 6102 6106 6111
mp 5805 6101 6112
mp 5799 5800 6113
intro 6114
imp 204 89
spec 559 1 1493
spec 558 5 6117
mp 6116 6118 1493
mp 186 6115 6119
intro 6120
dne 6121
intro 6122
intro 6123
intro 6124
gen 6125
gen 6126
gen 6127
gen 6128
gen 6129
gen 6130
mp 582 5793 6131
intro 6132
imp 272 264
spec 206 5 1493
spec 6134 1 6135
mp 200 6136 1493
mp 204 2078 6137
imp 1540 121
spec 110 5 1493
spec 6139 1 6140
mp 104 6141 2112
mp 108 1493 6142
intro 6143
mp 2076 6138 6144
intro 6145
gen 6146
gen 6147
mp 560 6133 6148
intro 6149
+ 5 317
= 6151 127
spec 5037 317 1493
* 5 428
+ 17 6154
= 6155 1
= 25 42
spec 15 5 1493
spec 6157 317 6158
subst 6156 318 127 5554 6159
mp 6152 6153 6160
intro 6161
mp 5039 1493 6162
intro 6163
gen 6164
mp 321 5549 6165
intro 6166
dne 6167
intro 6168
gen 6169
gen 6170
gen 6171
gen 6172
mp 557 6150 6173
intro 6174
* 6 364
s 6176
* 6177 1
* 1046 17
s 6179
= 6178 6180
imp 6181 89
all 6182
imp 6183 89
imp 2751 6184
all 6185
imp 6186 89
all 6187
imp 204 368
imp 229 6189
all 6190
* 6 512
s 6192
* 6193 1
* 818 17
s 6195
= 6194 6196
imp 6197 89
all 6198
imp 6199 89
imp 423 6200
all 6201
imp 6202 89
all 6203
imp 6204 89
imp 6191 6205
imp 359 6206
spec 442 17 1493
spec 6207 5 6208
mp 493 6209 1493
mp 500 6210 1493
+ 1051 112
= 5 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 5428 6217
imp 6218 89
imp 699 4524
imp 683 6220
all 6221
all 6222
imp 6223 89
imp 6219 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
s 5551
* 427 364
+ 6231 17
* 6230 6232
+ 364 6233
= 6234 462
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 460 6239
imp 6240 89
* 2506 112
s 6242
* 2505 519
+ 6244 127
* 6243 6245
+ 519 6246
= 6247 521
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 518 6252
imp 6253 89
imp 528 6254
imp 511 6255
all 6256
all 6257
imp 6258 89
imp 6241 6259
imp 6260 89
s 308
* 302 127
+ 6263 5
* 6262 6264
+ 127 6265
spec 6227 6266 1493
= 25 427
imp 6268 89
all 6269
imp 6270 89
imp 121 5155
spec 175 5 1493
spec 6272 302 6273
= 128 427
imp 6275 89
all 6276
imp 6277 89
= 25 127
imp 6279 89
all 6280
imp 6281 89
imp 1826 121
imp 928 6283
= 128 17
imp 6285 89
all 6286
imp 6287 89
imp 108 635
imp 6288 6289
all 6290
spec 125 5 1493
spec 6291 112 6292
spec 6284 302 6293
mp 6282 6294 1493
+ 2801 1
= 6296 427
imp 6297 89
all 6298
imp 6299 89
= 128 2801
imp 6301 89
all 6302
imp 6303 89
= 1822 723
imp 6305 89
all 6306
imp 6307 89
+ 723 1
= 6309 5
imp 6310 89
all 6311
imp 6312 89
imp 6313 1826
imp 6308 6314
= 4284 17
imp 6316 89
all 6317
imp 6318 89
imp 108 4288
imp 6319 6320
all 6321
spec 125 112 1493
spec 6322 738 6323
spec 6315 302 6324
= 112 738
imp 1961 1826
spec 110 112 1493
spec 6327 738 6328
= 1 2801
spec 56 112 1493
refl 738
law 6332
subst 6330 738 112 6331 6333
mp 6326 6329 6334
mp 6304 6325 6335
= 128 127
imp 6337 89
all 6338
imp 6339 89
= 216 283
imp 6341 89
all 6342
imp 6343 89
= 216 561
imp 6345 89
all 6346
imp 6347 89
= 6309 568
imp 6349 89
all 6350
imp 6351 89
imp 1826 6352
imp 6348 6353
= 216 563
imp 6355 89
all 6356
imp 6357 89
* 51 17
+ 6359 1
= 6360 4243
imp 6361 89
all 6362
imp 6363 89
imp 108 6364
imp 6358 6365
all 6366
= 6360 148
imp 6368 89
all 6369
imp 6370 89
imp 108 6371
imp 493 6372
all 6373
all 6374
spec 157 51 1493
spec 6375 168 6376
spec 6367 112 6377
spec 6354 112 6378
spec 220 17 1493
mp 6344 6379 6380
spec 92 112 1493
mp 6340 6381 6382
mp 6300 6336 6383
mp 6278 6295 6384
mp 6271 6274 6385
mp 460 1493 6386
* 1 6264
+ 6388 127
* 6389 303
+ 6390 5
= 6266 6391
spec 6236 6389 1493
s 470
* 6394 6232
+ 364 6395
* 1 6232
+ 6397 364
* 6398 428
+ 6399 17
= 6396 6400
s 5429
* 1045 512
+ 6403 5
* 6402 6404
+ 512 6405
* 1 6404
+ 6407 512
* 6408 1046
+ 6409 5
= 6406 6410
all 6411
s 5448
* 2505 17
+ 6414 5
* 6413 6415
+ 17 6416
* 1 6415
+ 6418 17
* 6419 2506
+ 6420 5
= 6417 6421
all 6422
all 6423
spec 455 302 1493
spec 6424 127 6425
spec 6412 5 6426
spec 6401 1 6427
mp 6392 6393 6428
intro 6429
mp 6238 6387 6430
intro 6431
mp 6241 1493 6432
= 5491 6246
imp 6434 89
all 6435
imp 6436 89
= 690 4961
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 4960 6442
imp 6443 89
* 3006 1
= 6445 5
imp 6446 89
all 6447
imp 6448 89
+ 690 5
= 6450 4961
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 4960 6455
imp 6456 89
imp 6449 6457
imp 6444 6458
+ 6403 112
* 6180 6460
* 561 690
s 6462
= 169 6463
imp 6464 89
all 6465
imp 6466 89
* 1 6463
+ 6468 17
= 757 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6467 6474
imp 6475 89
* 6463 1
= 6477 5
imp 6478 89
all 6479
imp 6480 89
+ 757 5
= 6482 6469
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6467 6487
imp 6488 89
imp 6481 6489
imp 6476 6490
all 6491
* 1226 1
= 6493 5
imp 6494 89
all 6495
imp 6496 89
+ 764 5
= 6498 1439
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 1438 6503
imp 6504 89
imp 6497 6505
imp 1446 6506
all 6507
all 6508
= 792 462
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 460 6514
imp 6515 89
+ 792 5
= 6517 462
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 460 6522
imp 6523 89
imp 474 6524
imp 6516 6525
all 6526
all 6527
all 6528
spec 488 512 1493
spec 6529 364 6530
spec 6509 5 6531
spec 6492 1 6532
spec 6459 6461 6533
mp 528 6534 1493
= 5491 6243
imp 6536 89
all 6537
imp 6538 89
* 1092 127
s 6540
= 6445 6541
imp 6542 89
all 6543
imp 6544 89
* 6541 5
= 6445 6546
imp 6547 89
all 6548
imp 6549 89
imp 6545 6550
= 6477 17
imp 6552 89
all 6553
imp 6554 89
= 6477 69
imp 6556 89
all 6557
imp 6558 89
imp 6555 6559
all 6560
spec 249 6177 1493
spec 6561 6180 6562
spec 6551 6460 6563
= 7 512
imp 6565 89
all 6566
imp 6567 89
* 2554 1
= 6569 6541
imp 6570 89
all 6571
imp 6572 89
imp 6568 6573
spec 6574 5 1493
mp 511 6575 1493
mp 6539 6564 6576
mp 6437 6535 6577
intro 6578
intro 6579
gen 6580
gen 6581
mp 6258 6433 6582
intro 6583
mp 6261 6267 6584
intro 6585
mp 6229 1493 6586
intro 6587
gen 6588
mp 6188 6211 6589
intro 6590
dne 6591
intro 6592
intro 6593
intro 6594
gen 6595
gen 6596
gen 6597
gen 6598
mp 552 6175 6599
intro 6600
mp 460 1493 1493
intro 6602
intro 6603
mp 468 1493 6604
intro 6605
dne 6606
mp 460 1493 6607
mp 466 1493 1493
intro 6609
intro 6610
mp 468 1493 6611
intro 6612
dne 6613
+ 512 17
= 6615 6212
imp 6616 89
all 6617
imp 6618 89
= 5429 17
imp 6620 89
all 6621
+ 519 112
+ 2511 127
= 6623 6624
imp 6625 89
all 6626
imp 6627 89
* 8 1046
+ 6629 112
= 6615 6630
spec 6626 8 1493
* 18 2506
+ 6633 127
= 4570 6634
* 5 1046
+ 6636 112
= 1 519
refl 512
law 6639
subst 6638 512 6637 1493 6640
* 17 2506
+ 6642 127
+ 6643 1
= 6644 6634
* 2506 5
= 1 6646
refl 5429
law 6648
subst 6647 5429 17 1493 6649
subst 1838 17 5429 6650 1840
+ 6643 6646
= 6652 1
* 127 364
* 1 6654
* 1 364
* 5 6654
* 5 364
+ 6658 112
+ 6657 6659
+ 5 6660
+ 6656 6661
+ 6655 6662
+ 1 6663
= 1 6634
= 6634 1
+ 6657 6658
+ 5 6667
+ 6656 6668
+ 6655 6669
+ 1 6670
+ 6671 112
* 364 512
* 5 6673
* 5 512
* 17 6673
* 17 512
+ 6676 6677
+ 17 6678
+ 6675 6679
+ 6674 6680
+ 5 6681
+ 6682 127
= 6683 1
+ 6670 112
+ 1 6685
+ 6681 127
+ 5 6687
= 6688 8
= 6687 1
+ 6669 112
+ 6655 6691
+ 6680 127
+ 6674 6693
+ 6674 1
= 6694 6695
= 6693 1
+ 6668 112
+ 6656 6698
+ 6679 127
+ 6675 6700
+ 6675 1
= 6701 6702
= 6700 1
+ 6667 112
+ 5 6705
+ 6678 127
+ 17 6707
= 6708 25
+ 6678 1
+ 6677 1
+ 6676 6711
= 6710 6712
* 512 519
* 112 6714
+ 6715 5
+ 6716 1
+ 6715 8
= 6717 6718
all 6719
spec 23 6657 1493
spec 6720 6658 6721
spec 6713 112 6722
refl 6706
law 6724
subst 6709 6705 6660 6723 6725
+ 6679 1
+ 17 6710
= 6727 6728
+ 112 8
= 159 6730
all 6731
spec 23 5 1493
spec 6732 6667 6733
spec 6729 112 6734
subst 6704 6706 6661 6726 6735
refl 6699
law 6737
subst 6703 6698 6661 6736 6738
+ 6680 1
+ 6675 6727
= 6740 6741
* 17 519
+ 6743 5
+ 6744 1
+ 6743 8
= 6745 6746
all 6747
spec 23 6656 1493
spec 6748 6668 6749
spec 6742 112 6750
subst 6697 6699 6662 6739 6751
refl 6692
law 6753
subst 6696 6691 6662 6752 6754
+ 6681 1
+ 6674 6740
= 6756 6757
* 17 6714
+ 6759 5
+ 6760 1
+ 6759 8
= 6761 6762
all 6763
spec 23 6655 1493
spec 6764 6669 6765
spec 6758 112 6766
subst 6690 6692 6663 6755 6767
refl 6686
law 6769
subst 6689 6685 6663 6768 6770
+ 6682 1
+ 5 6756
= 6772 6773
spec 23 1 1493
spec 22 6670 6775
spec 6774 112 6776
subst 6684 6686 6664 6771 6777
= 6634 5584
= 6633 1
+ 6654 364
+ 51 6781
* 13 6782
+ 5 17
+ 6673 512
+ 51 6785
* 6784 6786
= 6787 1
+ 6655 6656
+ 1 6789
+ 6790 6668
+ 6674 6675
+ 5 6792
+ 6793 6679
= 6794 1
+ 6789 6668
+ 1 6796
+ 6792 6679
+ 5 6798
= 6799 8
+ 6792 1
+ 6674 6702
= 6801 6802
spec 6764 6656 6765
spec 6803 6668 6804
refl 6797
law 6806
subst 6800 6796 6670 6805 6807
+ 6793 1
+ 5 6801
= 6809 6810
spec 22 6789 6775
spec 6811 6668 6812
subst 6795 6797 6671 6808 6813
* 1 6782
* 5 6782
+ 6815 6816
* 5 6786
* 17 6786
+ 6818 6819
= 6820 1
+ 6790 6816
+ 6793 6819
= 6823 6809
= 6819 1
* 5 51
* 5 6781
+ 6826 6827
* 17 51
* 17 6785
+ 6829 6830
= 6831 1
+ 5 6827
+ 17 6830
= 6834 25
+ 6673 1
* 17 6836
+ 6676 70
= 6837 6838
* 112 8
+ 148 238
= 6840 6841
all 6842
spec 74 5 1493
spec 6843 6654 6844
spec 6839 364 6845
refl 6833
law 6847
subst 6835 6827 6667 6846 6848
+ 1 6830
= 6831 6850
spec 53 5 1493
refl 6828
law 6853
subst 6851 6826 5 6852 6854
subst 6832 6833 6668 6849 6855
* 17 216
+ 6829 70
= 6857 6858
spec 6843 51 6844
spec 6859 6781 6860
subst 6825 6828 6668 6856 6861
refl 6822
law 6863
subst 6824 6816 6668 6862 6864
+ 1 6819
= 6820 6866
= 6818 1
* 1 6781
+ 52 6869
* 5 6785
+ 6826 6871
= 6872 1
+ 1 6869
+ 5 6871
= 6875 8
* 5 6836
+ 6674 59
= 6877 6878
spec 74 1 1493
spec 73 6654 6880
spec 6879 364 6881
refl 6874
law 6883
subst 6876 6869 6789 6882 6884
+ 1 6871
= 6872 6886
spec 53 1 1493
refl 6870
law 6889
subst 6887 52 1 6888 6890
subst 6873 6874 6790 6885 6891
* 5 216
+ 6826 59
= 6893 6894
spec 73 51 6880
spec 6895 6781 6896
subst 6868 6870 6790 6892 6897
refl 6817
law 6899
subst 6867 6815 6790 6898 6900
subst 6821 6822 6791 6865 6901
* 6784 1
+ 59 70
= 6903 6904
spec 80 1 1493
spec 79 5 6906
spec 6905 6782 6907
subst 6788 6817 6791 6902 6908
subst 6788 6791 6671 6814 6909
* 13 1046
* 6784 2506
= 6912 6903
= 2506 1
+ 6781 51
+ 6785 51
= 6916 1
+ 51 364
+ 6654 6918
+ 6673 216
+ 51 6836
= 6920 6921
+ 6714 8
+ 6714 1
+ 5 6924
= 6923 6925
all 6926
spec 34 6654 1493
spec 6927 51 6928
spec 6922 364 6929
+ 364 51
+ 6654 6931
+ 512 51
+ 6673 6933
= 6934 6836
+ 1 512
= 4284 6936
spec 15 364 1493
spec 6937 51 6938
refl 6932
law 6940
subst 6935 6931 6918 6939 6941
+ 6785 1
+ 6673 4284
= 6943 6944
+ 6714 5
+ 6946 1
= 6947 6923
all 6948
spec 23 6654 1493
spec 6949 364 6950
spec 6945 51 6951
subst 6917 6932 6919 6942 6952
subst 6917 6919 6782 6930 6953
s 6781
= 1 6916
+ 6781 0
s 6957
+ 6785 0
s 6959
= 6960 193
add0 6781
law 6962
refl 6958
law 6964
subst 6961 6957 6781 6963 6965
addS 6781 0
law 6967
subst 6917 6958 6955 6966 6968
refl 6915
law 6970
subst 6956 6915 6955 6969 6971
= 2506 193
= 2505 1
+ 51 127
* 6975 364
* 6918 512
= 6977 1
+ 364 6654
spec 6937 6654 6938
+ 723 6654
+ 2816 6673
+ 1 6673
= 6982 6983
spec 56 364 1493
refl 6981
law 6986
subst 6984 723 364 6985 6987
* 6918 1
* 364 1
+ 55 6990
= 6989 6991
+ 51 5
* 6993 1
+ 55 59
= 6994 6995
all 6996
spec 80 51 1493
spec 6997 127 6998
spec 6992 364 6999
subst 6978 6981 6979 6988 7000
subst 6978 6979 6781 6980 7001
* 1 512
= 2505 7003
= 563 1
+ 127 51
= 1822 5588
spec 15 127 1493
spec 7007 51 7008
= 1 6931
= 6931 1
+ 127 0
s 7012
+ 364 0
s 7014
= 7015 193
add0 127
law 7017
refl 7013
law 7019
subst 7016 7012 127 7018 7020
addS 127 0
law 7022
subst 7011 7013 561 7021 7023
refl 7006
law 7025
subst 7010 7006 561 7024 7026
subst 7005 7006 6975 7009 7027
refl 1045
law 7029
subst 7004 561 6975 7028 7030
subst 6974 6976 6781 7002 7031
refl 1046
law 7033
subst 6973 1045 6781 7032 7034
subst 6914 6955 6915 6972 7035
subst 6914 6915 6782 6954 7036
refl 6911
law 7038
subst 6913 1046 6782 7037 7039
= 6633 2511
spec 6157 1 6158
refl 6629
law 7043
subst 7041 8 13 7042 7044
subst 6780 6911 6783 7040 7045
subst 6780 6783 6671 6910 7046
refl 6630
law 7048
subst 6779 6629 6671 7047 7049
subst 6666 6672 6664 6778 7050
subst 6665 6630 6664 7051 7049
+ 6661 6790
+ 6677 127
+ 6676 7054
+ 17 7055
+ 7056 6793
= 7057 1
+ 6656 6660
+ 6655 7059
+ 1 7060
+ 5 7061
+ 6675 7055
+ 6674 7063
+ 5 7064
+ 17 7065
= 7066 1
+ 5 7060
+ 1 7068
+ 17 7064
+ 5 7070
= 7071 8
= 7070 1
+ 5 7059
+ 6655 7074
+ 17 7063
+ 6674 7076
= 7077 6695
+ 17 6702
+ 6675 25
= 7079 7080
+ 5 113
= 6730 7082
all 7083
spec 34 5 1493
spec 7084 6656 7085
spec 7081 6660 7086
refl 7075
law 7088
subst 7078 7074 6662 7087 7089
+ 17 6695
+ 6674 25
= 7091 7092
spec 7084 6655 7085
spec 7093 7059 7094
subst 7073 7075 6663 7090 7095
refl 7069
law 7097
subst 7072 7068 6663 7096 7098
spec 7084 1 7085
spec 32 7060 7100
subst 7067 7069 6664 7099 7101
+ 6660 6790
+ 5 7103
+ 7055 6793
+ 17 7105
= 7106 25
= 7105 1
+ 6656 6659
+ 6655 7109
+ 1 7110
+ 6657 7111
+ 6675 7054
+ 6674 7113
+ 5 7114
+ 6676 7115
= 7116 1
+ 6657 7110
+ 1 7118
+ 6676 7114
+ 5 7120
= 7121 8
= 7120 1
+ 6657 7109
+ 6655 7124
+ 6676 7113
+ 6674 7126
= 7127 6695
+ 6676 6702
+ 6676 1
+ 6675 7130
= 7129 7131
+ 6715 1
+ 5 7133
= 6718 7134
all 7135
spec 34 6657 1493
spec 7136 6656 7137
spec 7132 6659 7138
refl 7125
law 7140
subst 7128 7124 7059 7139 7141
+ 6676 6695
+ 6674 7130
= 7143 7144
spec 7136 6655 7137
spec 7145 7109 7146
subst 7123 7125 7060 7142 7147
refl 7119
law 7149
subst 7122 7118 7060 7148 7150
+ 6676 8
+ 5 7130
= 7152 7153
spec 7136 1 7137
spec 7154 7110 7155
subst 7117 7119 7061 7151 7156
+ 6659 6790
+ 6657 7158
+ 7054 6793
+ 6676 7160
= 7161 7130
= 7160 1
+ 6656 112
+ 6655 7164
+ 1 7165
+ 6658 7166
+ 6675 127
+ 6674 7168
+ 5 7169
+ 6677 7170
= 7171 1
+ 6658 7165
+ 1 7173
+ 6677 7169
+ 5 7175
= 7176 8
= 7175 1
+ 6658 7164
+ 6655 7179
+ 6677 7168
+ 6674 7181
= 7182 6695
+ 6677 6702
+ 6675 6711
= 7184 7185
* 112 519
+ 7187 8
+ 7187 1
+ 5 7189
= 7188 7190
all 7191
spec 34 6658 1493
spec 7192 6656 7193
spec 7186 112 7194
refl 7180
law 7196
subst 7183 7179 7109 7195 7197
+ 6677 6695
+ 6674 6711
= 7199 7200
spec 7192 6655 7193
spec 7201 7164 7202
subst 7178 7180 7110 7198 7203
refl 7174
law 7205
subst 7177 7173 7110 7204 7206
+ 6677 8
+ 5 6711
= 7208 7209
spec 7192 1 7193
spec 7210 7165 7211
subst 7172 7174 7111 7207 7212
+ 112 6790
+ 6658 7214
+ 127 6793
+ 6677 7216
= 7217 6711
= 7216 1
+ 112 6789
+ 1 7220
+ 127 6792
+ 5 7222
= 7223 8
= 7222 1
+ 112 6656
+ 6655 7226
+ 127 6675
+ 6674 7228
= 7229 6695
= 128 5584
spec 15 112 1493
spec 7231 6656 7232
refl 7227
law 7234
subst 7230 7226 7164 7233 7235
+ 127 6695
+ 6674 128
= 7237 7238
+ 364 8
+ 5 1822
= 7240 7241
all 7242
spec 34 112 1493
spec 7243 6655 7244
spec 7239 6656 7245
subst 7225 7227 7165 7236 7246
refl 7221
law 7248
subst 7224 7220 7165 7247 7249
+ 127 8
+ 5 128
= 7251 7252
spec 7243 1 7244
spec 7253 6789 7254
subst 7219 7221 7166 7250 7255
refl 7215
law 7257
subst 7218 7214 7166 7256 7258
+ 7054 1
+ 6677 128
= 7260 7261
+ 7187 5
+ 7263 1
= 7264 7188
all 7265
spec 23 6658 1493
spec 7266 112 7267
spec 7262 6790 7268
subst 7163 7215 7167 7259 7269
subst 7163 7167 7111 7213 7270
refl 7159
law 7272
subst 7162 7158 7111 7271 7273
+ 7055 1
+ 6676 7260
= 7275 7276
spec 6720 6659 6721
spec 7277 6790 7278
subst 7108 7159 7112 7274 7279
subst 7108 7112 7061 7157 7280
refl 7104
law 7282
subst 7107 7103 7061 7281 7283
+ 7056 1
+ 17 7275
= 7285 7286
spec 6732 6660 6733
spec 7287 6790 7288
subst 7058 7104 7062 7284 7289
subst 7058 7062 6664 7102 7290
+ 6661 5429
+ 7056 6646
= 7293 7285
= 6646 1
* 6782 1
* 6786 5
= 7297 1
* 6781 1
+ 55 7299
* 51 5
* 6785 5
+ 7301 7302
= 7303 1
+ 1 7299
+ 5 7302
= 7306 8
= 7302 1
* 6654 1
+ 7309 6990
* 6673 5
* 512 5
+ 7311 7312
= 7313 1
+ 6655 6990
+ 6674 7312
= 7316 6695
* 512 1
= 7318 7003
spec 66 364 1493
spec 7319 1 7320
refl 7315
law 7322
subst 7317 6990 6656 7321 7323
+ 1 7312
= 7313 7325
= 7311 1
* 127 6656
* 364 6675
= 7329 1
* 1 127
* 7331 364
* 6658 1
* 5 6990
= 7333 7334
spec 86 1 1493
spec 85 127 7336
spec 7335 364 7337
* 127 1
* 7339 364
* 364 5
* 7341 512
= 7342 7003
= 6990 6656
spec 66 127 1493
spec 7344 1 7345
refl 7340
law 7347
subst 7343 7339 7331 7346 7348
= 1 7342
* 7341 1
* 364 59
= 7351 7352
* 7312 1
* 512 59
= 7354 7355
all 7356
spec 86 127 1493
spec 7357 1 7358
spec 7353 364 7359
subst 7350 7340 7328 7360 7348
subst 7330 7340 7332 7349 7361
subst 7330 7332 6655 7338 7362
* 127 6990
* 364 7312
= 7365 6990
refl 7364
law 7367
subst 7366 6990 6656 7321 7368
* 6673 1
* 364 7318
= 7370 7371
spec 7357 364 7358
spec 7372 1 7373
subst 7327 7364 7328 7369 7374
subst 7327 7328 6655 7363 7375
refl 7310
law 7377
subst 7326 7309 6655 7376 7378
subst 7314 7315 6789 7324 7379
* 6785 1
+ 7370 7318
= 7381 7382
* 6946 1
* 6714 1
+ 7385 59
= 7384 7386
all 7387
spec 80 6654 1493
spec 7388 364 7389
spec 7383 1 7390
subst 7308 7310 6789 7380 7391
refl 7305
law 7393
subst 7307 7299 6789 7392 7394
+ 1 7302
= 7303 7396
spec 56 1 1493
refl 7300
law 7399
subst 7397 55 1 7398 7400
subst 7304 7305 6790 7395 7401
* 6786 1
+ 55 7381
= 7403 7404
spec 6997 6781 6998
spec 7405 1 7406
subst 7298 7300 6790 7402 7407
= 6646 64
subst 7409 1046 6782 7037 6649
subst 7295 7296 6790 7408 7410
refl 7292
law 7412
subst 7294 5429 6790 7411 7413
+ 1 6646
= 6652 7415
= 6643 1
= 6643 5584
= 6642 1
= 6642 70
refl 6636
law 7421
subst 7420 1046 6782 7037 7422
subst 7419 6816 6668 6862 7423
refl 6637
law 7425
subst 7418 6636 6668 7424 7426
subst 7417 6698 6661 6736 7427
+ 6637 5429
refl 7429
law 7430
subst 7416 6637 6661 7428 7431
subst 6653 7292 7053 7414 7432
subst 6653 7053 6664 7291 7433
subst 6653 6664 6630 7052 7434
subst 6645 5429 17 6651 7435
subst 6635 6637 512 6641 7436
mp 6631 6632 7437
intro 7438
mp 6628 1493 7439
intro 7440
gen 7441
mp 6622 1493 7442
intro 7443
dne 7444
mp 6619 1493 7445
intro 7446
gen 7447
mp 465 6614 7448
intro 7449
dne 7450
mp 479 6608 7451
intro 7452
intro 7453
intro 7454
gen 7455
gen 7456
gen 7457
gen 7458
gen 7459
mp 489 6601 7460
intro 7461
* 127 112
+ 7463 17
* 666 7464
+ 112 7465
= 7466 1
* 5 112
* 1 7468
* 17 112
* 1 7470
* 112 112
* 17 7472
* 1 7473
+ 17 7470
+ 5 7475
+ 7474 7476
+ 7471 7477
+ 7469 7478
+ 64 7479
* 5 7464
+ 7481 112
* 7482 561
+ 7483 17
= 1 7484
= 7484 1
+ 7474 7475
+ 7471 7487
+ 7469 7488
+ 64 7489
+ 7490 5
* 5 17
* 17 127
* 5 7493
* 112 127
* 5 7495
* 127 127
* 112 7497
* 5 7498
+ 112 7495
+ 7499 7500
+ 7496 7501
+ 7494 7502
+ 7492 7503
+ 7504 17
= 7505 1
+ 7489 5
+ 64 7507
+ 7503 17
+ 7492 7509
+ 7492 1
= 7510 7511
= 7509 1
+ 7488 5
+ 7469 7514
+ 7502 17
+ 7494 7516
+ 7494 1
= 7517 7518
= 7516 1
+ 7487 5
+ 7471 7521
+ 7501 17
+ 7496 7523
+ 7496 1
= 7524 7525
= 7523 1
+ 7475 5
+ 7474 7528
+ 7500 17
+ 7499 7530
+ 7499 1
= 7531 7532
= 7530 1
+ 5 7470
+ 17 7535
+ 112 25
+ 17 113
= 7537 7538
all 7253
spec 34 17 1493
spec 7540 5 7541
spec 7539 7470 7542
+ 7470 5
+ 17 7544
+ 7495 17
+ 112 7546
= 7547 113
+ 7495 1
+ 1 7495
= 7549 7550
spec 15 7470 1493
spec 7551 5 7552
refl 7545
law 7554
subst 7548 7544 7535 7553 7555
+ 7500 1
+ 112 7549
= 7557 7558
+ 4362 1
= 7560 7251
all 7561
spec 23 17 1493
spec 7562 7470 7563
spec 7559 5 7564
subst 7534 7545 7536 7556 7565
subst 7534 7536 7476 7543 7566
refl 7529
law 7568
subst 7533 7528 7476 7567 7569
+ 7501 1
+ 7499 7557
= 7571 7572
* 364 364
* 127 7574
* 17 7575
+ 7576 5
+ 7577 1
+ 7576 8
= 7578 7579
all 7580
spec 23 7474 1493
spec 7581 7475 7582
spec 7573 5 7583
subst 7527 7529 7477 7570 7584
refl 7522
law 7586
subst 7526 7521 7477 7585 7587
+ 7502 1
+ 7496 7571
= 7589 7590
* 17 6654
+ 7592 5
+ 7593 1
+ 7592 8
= 7594 7595
all 7596
spec 23 7471 1493
spec 7597 7487 7598
spec 7591 5 7599
subst 7520 7522 7478 7588 7600
refl 7515
law 7602
subst 7519 7514 7478 7601 7603
+ 7503 1
+ 7494 7589
= 7605 7606
* 112 364
* 17 7608
+ 7609 5
+ 7610 1
+ 7609 8
= 7611 7612
all 7613
spec 23 7469 1493
spec 7614 7488 7615
spec 7607 5 7616
subst 7513 7515 7479 7604 7617
refl 7508
law 7619
subst 7512 7507 7479 7618 7620
+ 7504 1
+ 7492 7605
= 7622 7623
+ 7544 1
+ 7470 8
= 7625 7626
all 7627
spec 23 64 1493
spec 7628 7489 7629
spec 7624 5 7630
subst 7506 7508 7480 7621 7631
= 7484 42
= 7483 1
+ 7471 17
+ 64 7635
+ 51 112
* 7636 7637
+ 7496 112
+ 7492 7639
* 7640 6975
= 7641 1
+ 64 7469
+ 7643 7488
+ 7492 7494
+ 7645 1
+ 7492 7518
= 7646 7647
spec 7628 7469 7629
spec 7648 7488 7649
* 64 7637
* 7635 7637
+ 7651 7652
* 7492 6975
* 7639 6975
+ 7654 7655
= 7656 1
+ 7643 7652
+ 7645 7655
= 7659 7646
= 7655 1
+ 7471 7474
+ 7662 7475
+ 7496 7499
+ 7664 1
+ 7496 7532
= 7665 7666
spec 7597 7474 7598
spec 7667 7475 7668
* 7471 7637
* 17 7637
+ 7670 7671
* 7496 6975
* 112 6975
+ 7673 7674
= 7675 1
+ 7662 7671
+ 7664 7674
= 7678 7665
= 7674 1
+ 6829 7470
* 112 51
+ 7682 7495
= 7683 7550
spec 53 17 1493
refl 7681
law 7686
subst 7684 6829 17 7685 7687
* 112 216
+ 7682 238
= 7689 7690
* 127 8
* 127 5
+ 7693 7339
= 7692 7694
all 7695
spec 74 17 1493
spec 7696 51 7697
spec 7691 112 7698
subst 7680 7681 7475 7688 7699
refl 7677
law 7701
subst 7679 7671 7475 7700 7702
+ 1 7674
= 7675 7704
= 7673 1
* 7471 51
* 7471 112
+ 7707 7708
* 7496 51
* 7496 127
+ 7710 7711
= 7712 1
+ 7471 7708
+ 7496 7711
= 7715 7525
= 7711 1
* 7470 112
* 1 7718
* 7495 127
* 5 7720
= 7721 59
* 7495 1
* 112 7339
= 7723 7724
* 7693 1
* 127 59
= 7726 7727
all 7728
spec 86 17 1493
spec 7729 112 7730
spec 7725 112 7731
refl 7719
law 7733
subst 7722 7718 7473 7732 7734
* 7496 1
* 5 7723
= 7736 7737
spec 85 7470 7336
spec 7738 112 7739
subst 7717 7719 7474 7735 7740
refl 7714
law 7742
subst 7716 7708 7474 7741 7743
+ 1 7711
= 7712 7745
spec 53 7471 1493
refl 7709
law 7748
subst 7746 7707 7471 7747 7749
subst 7713 7714 7662 7744 7750
* 7496 216
+ 7710 7736
= 7752 7753
* 7592 8
* 7592 5
* 7592 1
+ 7756 7757
= 7755 7758
all 7759
spec 74 7471 1493
spec 7760 51 7761
spec 7754 112 7762
subst 7706 7709 7662 7751 7763
refl 7672
law 7765
subst 7705 7670 7662 7764 7766
subst 7676 7677 7663 7703 7767
* 7639 1
+ 7736 238
= 7769 7770
* 7593 1
+ 7757 59
= 7772 7773
all 7774
spec 80 7471 1493
spec 7775 17 7776
spec 7771 7637 7777
subst 7661 7672 7663 7768 7778
subst 7661 7663 7488 7669 7779
refl 7658
law 7781
subst 7660 7652 7488 7780 7782
+ 1 7655
= 7656 7784
= 7654 1
* 64 51
* 64 112
+ 7787 7788
* 7492 51
* 7492 127
+ 7790 7791
= 7792 1
+ 64 7788
+ 7492 7791
= 7795 7511
* 7492 1
* 5 70
= 7797 7798
spec 85 5 7336
spec 7799 112 7800
refl 7794
law 7802
subst 7796 7788 7469 7801 7803
+ 1 7791
= 7792 7805
spec 53 64 1493
refl 7789
law 7808
subst 7806 7787 64 7807 7809
subst 7793 7794 7643 7804 7810
* 7492 216
+ 7790 7797
= 7812 7813
* 7470 8
* 7470 5
* 7470 1
+ 7816 7817
= 7815 7818
all 7819
spec 74 64 1493
spec 7820 51 7821
spec 7814 112 7822
subst 7786 7789 7643 7811 7823
refl 7653
law 7825
subst 7785 7651 7643 7824 7826
subst 7657 7658 7644 7783 7827
* 7640 1
+ 7797 7769
= 7829 7830
* 7544 1
+ 7817 59
= 7832 7833
all 7834
spec 80 64 1493
spec 7835 7635 7836
spec 7831 7637 7837
subst 7642 7653 7644 7828 7838
subst 7642 7644 7490 7650 7839
* 7636 283
* 7640 561
= 7842 7829
= 561 1
+ 112 51
spec 7231 51 7232
= 1 7006
= 7006 1
+ 112 0
s 7849
= 7013 193
add0 112
law 7852
refl 7850
law 7854
subst 7851 7849 112 7853 7855
addS 112 0
law 7857
subst 7848 7850 283 7856 7858
refl 7845
law 7860
subst 7847 7845 283 7859 7861
subst 7844 7845 7637 7846 7862
refl 7841
law 7864
subst 7843 283 7637 7863 7865
* 1 561
= 7483 7867
= 7482 1
+ 64 7471
+ 7870 17
+ 7492 7496
+ 7872 1
+ 7492 7525
= 7873 7874
spec 7628 7471 7629
spec 7875 17 7876
= 7482 4570
= 7481 1
* 1 7535
* 5 25
+ 7492 59
= 7881 7882
spec 73 5 6880
spec 7883 7470 7884
= 7481 59
= 7464 1
= 7464 42
= 7339 7331
spec 66 112 1493
spec 7889 17 7890
refl 445
law 7892
subst 7888 348 7470 7891 7893
subst 7887 7544 7535 7553 7894
refl 448
law 7896
subst 7886 445 7535 7895 7897
subst 7879 7880 7870 7885 7898
refl 449
law 7900
subst 7878 448 7870 7899 7901
subst 7869 7871 7636 7877 7902
refl 450
law 7904
subst 7868 449 7636 7903 7905
subst 7634 7841 7638 7866 7906
subst 7634 7638 7490 7840 7907
refl 451
law 7909
subst 7633 450 7490 7908 7910
subst 7486 7491 7480 7632 7911
subst 7485 451 7480 7912 7910
+ 7474 7535
+ 7471 7914
+ 7469 7915
+ 64 7916
+ 17 7917
+ 17 7495
+ 7499 7919
+ 7496 7920
+ 7494 7921
+ 7492 7922
+ 112 7923
= 7924 1
+ 17 7916
+ 64 7926
+ 112 7922
+ 7492 7928
= 7929 7511
= 7928 1
+ 17 7915
+ 7469 7932
+ 112 7921
+ 7494 7934
= 7935 7518
= 7934 1
+ 17 7914
+ 7471 7938
+ 112 7920
+ 7496 7940
= 7941 7525
= 7940 1
+ 7474 7536
+ 112 7919
+ 7499 7945
= 7946 7532
refl 7944
law 7948
subst 7947 7536 7476 7543 7949
+ 112 7532
+ 7499 113
= 7951 7952
spec 7540 7474 7541
spec 7953 7535 7954
subst 7943 7944 7477 7950 7955
refl 7939
law 7957
subst 7942 7938 7477 7956 7958
+ 112 7525
+ 7496 113
= 7960 7961
spec 7540 7471 7541
spec 7962 7914 7963
subst 7937 7939 7478 7959 7964
refl 7933
law 7966
subst 7936 7932 7478 7965 7967
+ 112 7518
+ 7494 113
= 7969 7970
spec 7540 7469 7541
spec 7971 7915 7972
subst 7931 7933 7479 7968 7973
refl 7927
law 7975
subst 7930 7926 7479 7974 7976
+ 112 7511
+ 7492 113
= 7978 7979
spec 7540 64 7541
spec 7980 7916 7981
subst 7925 7927 7480 7977 7982
= 7466 113
= 7465 1
* 1 112
+ 1 7986
+ 51 7987
* 7988 7535
* 5 127
+ 5 7990
+ 51 7991
* 7992 7919
= 7993 1
+ 7469 7662
+ 64 7995
+ 7535 7996
+ 7494 7664
+ 7492 7998
+ 7919 7999
= 8000 1
+ 7474 7470
+ 7471 8002
+ 7469 8003
+ 64 8004
+ 5 8005
+ 7499 7495
+ 7496 8007
+ 7494 8008
+ 7492 8009
+ 17 8010
= 8011 1
+ 5 8004
+ 64 8013
+ 17 8009
+ 7492 8015
= 8016 7511
= 8015 1
+ 5 8003
+ 7469 8019
+ 17 8008
+ 7494 8021
= 8022 7518
= 8021 1
+ 5 8002
+ 7471 8025
+ 17 8007
+ 7496 8027
= 8028 7525
+ 17 7532
+ 7499 25
= 8030 8031
spec 7084 7474 7085
spec 8032 7470 8033
refl 8026
law 8035
subst 8029 8025 7914 8034 8036
+ 17 7525
+ 7496 25
= 8038 8039
spec 7084 7471 7085
spec 8040 8002 8041
subst 8024 8026 7915 8037 8042
refl 8020
law 8044
subst 8023 8019 7915 8043 8045
+ 17 7518
+ 7494 25
= 8047 8048
spec 7084 7469 7085
spec 8049 8003 8050
subst 8018 8020 7916 8046 8051
refl 8014
law 8053
subst 8017 8013 7916 8052 8054
+ 17 7511
+ 7492 25
= 8056 8057
spec 7084 64 7085
spec 8058 8004 8059
subst 8012 8014 7917 8055 8060
+ 7470 7996
+ 5 8062
+ 7495 7999
+ 17 8064
= 8065 25
= 8064 1
+ 7470 7995
+ 64 8068
+ 7495 7998
+ 7492 8070
= 8071 7511
= 8070 1
+ 7470 7662
+ 7469 8074
+ 7495 7664
+ 7494 8076
= 8077 7518
= 8076 1
+ 7470 7474
+ 7471 8080
+ 7495 7499
+ 7496 8082
= 8083 7525
spec 7551 7474 7552
refl 8081
law 8086
subst 8084 8080 8002 8085 8087
+ 7495 7525
+ 7496 7549
= 8089 8090
+ 6654 8
+ 6654 1
+ 5 8093
= 8092 8094
all 8095
spec 34 7470 1493
spec 8096 7471 8097
spec 8091 7474 8098
subst 8079 8081 8003 8088 8099
refl 8075
law 8101
subst 8078 8074 8003 8100 8102
+ 7495 7518
+ 7494 7549
= 8104 8105
spec 8096 7469 8097
spec 8106 7662 8107
subst 8073 8075 8004 8103 8108
refl 8069
law 8110
subst 8072 8068 8004 8109 8111
+ 7495 7511
+ 7492 7549
= 8113 8114
spec 8096 64 8097
spec 8115 7995 8116
subst 8067 8069 8005 8112 8117
refl 8063
law 8119
subst 8066 8062 8005 8118 8120
+ 7919 1
+ 17 7549
= 8122 8123
spec 6732 7470 6733
spec 8124 7996 8125
subst 8001 8063 8006 8121 8126
subst 8001 8006 7917 8061 8127
* 51 7535
* 7987 7535
+ 8129 8130
* 51 7919
* 7991 7919
+ 8132 8133
= 8134 1
+ 7535 8130
+ 7919 8133
= 8137 8122
= 8133 1
+ 7469 7474
+ 7870 8140
+ 7494 7499
+ 7872 8142
= 8143 1
+ 7471 8140
+ 64 8145
+ 7496 8142
+ 7492 8147
= 8148 7511
+ 7496 7518
+ 7494 7525
= 8150 8151
+ 7592 1
+ 5 8153
= 7595 8154
all 8155
spec 34 7471 1493
spec 8156 7469 8157
spec 8152 7474 8158
refl 8146
law 8160
subst 8149 8145 7995 8159 8161
spec 7875 8140 7876
subst 8144 8146 7996 8162 8163
* 7986 7535
+ 7880 8165
* 5 7919
* 7990 7919
+ 8167 8168
= 8169 1
+ 7870 8165
+ 7872 8168
= 8172 7873
= 8168 1
* 7986 5
* 7986 7470
+ 8175 8176
* 7990 17
* 7990 7495
+ 8178 8179
= 8180 1
+ 7469 8176
+ 7494 8179
= 8183 7518
= 8179 1
* 112 7470
* 1 8186
* 127 7495
* 5 8188
= 8189 59
= 8188 1
* 348 112
* 7463 127
= 8193 7331
refl 8192
law 8195
subst 8194 348 7470 7891 8196
= 1 8193
* 7463 1
* 127 238
= 8199 8200
all 7353
spec 86 112 1493
spec 8202 17 8203
spec 8201 112 8204
subst 8198 8192 8186 8205 8196
subst 8191 8192 7718 8197 8206
subst 8191 7718 7473 7732 8207
refl 8187
law 8209
subst 8190 8186 7473 8208 8210
* 7990 1
* 5 7339
= 8212 8213
spec 85 112 7336
spec 8214 7470 8215
subst 8185 8187 7474 8211 8216
refl 8182
law 8218
subst 8184 8176 7474 8217 8219
+ 1 8179
= 8180 8221
= 8178 1
* 1 148
* 5 146
= 8225 59
spec 7889 5 7890
refl 8224
law 8228
subst 8226 148 7468 8227 8229
spec 8214 5 8215
subst 8223 8224 7469 8230 8231
refl 8177
law 8233
subst 8222 8175 7469 8232 8234
subst 8181 8182 8140 8220 8235
* 7990 25
+ 8178 8212
= 8237 8238
* 17 364
* 8240 8
* 8240 5
* 8240 1
+ 8242 8243
= 8241 8244
all 8245
spec 74 7986 1493
spec 8246 5 8247
spec 8239 7470 8248
subst 8174 8177 8140 8236 8249
refl 8171
law 8251
subst 8173 8165 8140 8250 8252
+ 1 8168
= 8169 8254
refl 8166
law 8256
subst 8255 7880 7870 7885 8257
subst 8170 8171 8141 8253 8258
* 7991 1
+ 59 8212
= 8260 8261
spec 79 7986 6906
spec 8262 7535 8263
subst 8139 8166 8141 8259 8264
subst 8139 8141 7996 8164 8265
refl 8136
law 8267
subst 8138 8130 7996 8266 8268
+ 1 8133
= 8134 8270
= 8132 1
* 51 7470
+ 7301 8273
* 51 7495
+ 6359 8275
= 8276 1
+ 5 8273
+ 17 8275
= 8279 25
spec 56 7470 1493
refl 8278
law 8282
subst 8280 8273 7470 8281 8283
+ 1 8275
= 8276 8285
spec 56 5 1493
refl 8274
law 8288
subst 8286 7301 5 8287 8289
subst 8277 8278 7535 8284 8290
* 51 25
+ 6359 55
= 8292 8293
* 51 8
+ 7301 55
= 8295 8296
all 8297
spec 74 51 1493
spec 8298 5 8299
spec 8294 7470 8300
subst 8272 8274 7535 8291 8301
refl 8131
law 8303
subst 8271 8129 7535 8302 8304
subst 8135 8136 7997 8269 8305
* 7992 1
+ 55 8260
= 8307 8308
spec 6997 7987 6998
spec 8309 7535 8310
subst 7994 8131 7997 8306 8311
subst 7994 7997 7917 8128 8312
* 7988 445
* 7992 7464
= 8315 8307
refl 8314
law 8317
subst 8316 445 7535 7895 8318
* 1 7464
= 7465 8320
= 666 1
+ 7987 51
+ 7991 51
= 8324 1
+ 51 7986
+ 1 8326
+ 5 216
+ 51 8
= 8328 8329
spec 34 1 1493
spec 33 51 8331
spec 8330 7986 8332
+ 7986 51
+ 1 8334
+ 7990 51
+ 5 8336
= 8337 8
+ 7990 1
+ 1 7990
= 8339 8340
spec 15 7986 1493
spec 8341 51 8342
refl 8335
law 8344
subst 8338 8334 8326 8343 8345
+ 7991 1
+ 5 8339
= 8347 8348
spec 22 7986 6775
spec 8349 51 8350
subst 8325 8335 8327 8346 8351
subst 8325 8327 7988 8333 8352
s 7987
= 1 8324
+ 7987 0
s 8356
+ 7991 0
s 8358
= 8359 193
add0 7987
law 8361
refl 8357
law 8363
subst 8360 8356 7987 8362 8364
addS 7987 0
law 8366
subst 8325 8357 8354 8365 8367
refl 8323
law 8369
subst 8355 8323 8354 8368 8370
= 666 193
= 568 1
* 7637 1
* 6975 5
= 8375 1
+ 55 238
+ 7301 7693
= 8378 1
+ 1 238
+ 5 7693
= 8381 8
spec 7889 1 7890
refl 8380
law 8384
subst 8382 238 7986 8383 8385
+ 1 7693
= 8378 8387
refl 8377
law 8389
subst 8388 55 1 7398 8390
subst 8379 8380 7987 8386 8391
* 6975 1
+ 55 7339
= 8393 8394
spec 6997 112 6998
spec 8395 1 8396
subst 8376 8377 7987 8392 8397
= 568 64
refl 288
law 8400
subst 8399 283 7637 7863 8401
subst 8373 8374 7987 8398 8402
refl 444
law 8404
subst 8372 288 7987 8403 8405
subst 8322 8354 8323 8371 8406
subst 8322 8323 7988 8353 8407
refl 446
law 8409
subst 8321 444 7988 8408 8410
subst 7985 8314 7989 8319 8411
subst 7985 7989 7917 8313 8412
refl 447
law 8414
subst 7984 446 7917 8413 8415
subst 7467 7918 7480 7983 8416
subst 7467 7480 451 7913 8417
gen 8418
gen 8419
gen 8420
gen 8421
mp 456 7462 8422
intro 8423
imp 423 6184
all 8425
imp 8426 89
all 8427
imp 8428 89
imp 204 8429
all 8430
spec 8430 1 1493
spec 92 1 1493
mp 92 8432 8433
intro 8434
imp 287 6184
all 8436
imp 8437 89
all 8438
imp 8439 89
imp 379 8440
imp 8430 8441
all 8442
= 7 0
imp 8444 89
all 8445
imp 8446 89
imp 8447 434
all 8448
imp 8449 89
all 8450
imp 8451 89
imp 97 8452
ind 8430
* 6 112
s 8455
* 8456 1
* 303 0
s 8458
= 8457 8459
imp 8460 89
all 8461
imp 8462 89
imp 8447 8463
all 8464
spec 8450 0 1493
spec 181 1 1493
imp 97 186
imp 4786 8468
= 665 17
imp 8470 89
all 8471
imp 8472 89
imp 108 4826
imp 8473 8474
all 8475
spec 125 193 1493
spec 8476 0 8477
spec 8469 1 8478
mp 8447 8479 1493
mp 97 8480 2641
mp 180 8467 8481
intro 8482
dne 8483
intro 8484
gen 8485
mp 8465 8466 8486
intro 8487
intro 8488
mp 8453 8454 8489
spec 5388 5 5389
mp 102 8491 5391
mp 379 8492 1493
mp 204 1493 8493
= 7 561
imp 8495 89
all 8496
imp 8497 89
* 2506 17
s 8499
= 6194 8500
imp 8501 89
all 8502
imp 8503 89
imp 8498 8504
all 8505
imp 8506 89
all 8507
imp 8508 89
* 384 5
= 8510 6402
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
= 113 112
imp 8517 89
all 8518
imp 8519 89
* 514 5
= 8521 6413
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 2751 8528
imp 6340 8529
imp 4906 8530
imp 2185 8531
imp 4457 4953
imp 229 8533
all 8534
* 685 5
s 6445
= 8536 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 379 8544
imp 5039 8545
imp 8535 8546
imp 4949 8547
all 8548
= 216 519
imp 8550 89
all 8551
imp 8552 89
= 59 690
imp 8554 89
all 8555
imp 8556 89
imp 363 8557
imp 229 8558
all 8559
* 1689 5
* 803 1
s 8562
= 8561 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 379 8570
imp 375 8571
imp 8560 8572
imp 8553 8573
all 8574
all 8575
spec 400 112 1493
spec 8576 17 8577
spec 8549 17 8578
spec 8532 5 8579
mp 359 8580 1493
mp 371 8581 1493
spec 92 17 1493
mp 8520 8582 8583
mp 2729 8584 1493
= 7 563
imp 8586 89
all 8587
imp 8588 89
* 1092 17
s 8590
= 6569 8591
imp 8592 89
all 8593
imp 8594 89
imp 8589 8595
all 8596
imp 8597 89
all 8598
imp 8599 89
= 7 1075
imp 8601 89
all 8602
imp 8603 89
* 5166 1
* 2155 17
s 8606
= 8605 8607
imp 8608 89
all 8609
imp 8610 89
imp 8604 8611
all 8612
imp 8613 89
all 8614
imp 8615 89
* 127 8591
+ 8617 17
* 1092 8618
s 8619
= 6569 8620
imp 8621 89
all 8622
imp 8623 89
imp 8589 8624
all 8625
* 17 6402
+ 8627 1
spec 8614 8628 1493
* 1689 1
= 8630 5
imp 8631 89
all 8632
imp 8633 89
s 6646
* 6243 8635
* 112 8635
+ 8637 5
* 2506 8638
s 8639
= 1 8620
* 1092 1
s 8642
* 127 8643
+ 8644 1
* 1092 8645
s 8646
* 6541 8643
= 8647 8648
* 2155 1
s 8650
* 5 8651
+ 8652 1
* 2155 8653
s 8654
* 2155 5
s 8656
* 8657 8651
= 8655 8658
all 8659
spec 411 2506 1493
spec 8660 112 8661
spec 8649 5 8662
refl 8640
law 8664
subst 8641 8640 8636 8663 8665
imp 2524 89
* 6541 8591
= 6569 8668
imp 8669 89
all 8670
imp 8671 89
* 2155 364
s 8673
= 8630 8674
imp 8675 89
all 8676
imp 8677 89
* 8674 5
= 8630 8679
imp 8680 89
all 8681
imp 8682 89
imp 8678 8683
= 6493 17
imp 8685 89
all 8686
imp 8687 89
= 6493 69
imp 8689 89
all 8690
imp 8691 89
imp 8688 8692
all 8693
* 193 512
s 8695
spec 249 8696 1493
spec 8694 6243 8697
spec 8684 8635 8698
= 8605 8674
imp 8700 89
all 8701
imp 8702 89
imp 6568 8703
spec 8704 1 1493
spec 209 127 2077
spec 252 1 1493
spec 251 127 8707
mp 8589 8708 1493
mp 1831 8706 8709
mp 8667 8710 1493
mp 2189 8705 8711
mp 6573 8699 8712
mp 8672 1493 8713
intro 8714
* 2155 112
s 8716
* 8674 8717
= 8605 8718
imp 8719 89
all 8720
imp 8721 89
subst 2075 1 127 1493 2111
* 1075 690
s 8724
* 8725 1
= 8726 5
imp 8727 89
all 8728
imp 8729 89
* 8635 6243
= 1 8668
* 6541 1
* 1 6541
= 8733 8734
spec 66 6243 1493
spec 8735 8635 8736
refl 8636
law 8738
subst 8732 8636 8731 8737 8739
* 563 519
s 8741
* 8742 1
= 8743 8591
imp 8744 89
all 8745
imp 8746 89
= 8726 8717
imp 8748 89
all 8749
imp 8750 89
* 8717 5
= 8726 8752
imp 8753 89
all 8754
imp 8755 89
imp 8751 8756
* 2138 757
s 8758
* 8759 1
= 8760 17
imp 8761 89
all 8762
imp 8763 89
= 8760 69
imp 8765 89
all 8766
imp 8767 89
imp 8764 8768
all 8769
spec 249 1633 1493
spec 8770 8635 8771
spec 8757 6243 8772
* 1633 17
= 8774 8635
spec 8745 17 1493
mp 8775 8776 1493
intro 8777
mp 8747 8773 8778
subst 8730 8731 8636 8740 8779
subst 8722 127 1 8723 8780
mp 8672 1493 8781
intro 8782
mp 8667 8715 8783
intro 8784
dne 8785
subst 8634 8636 8640 8666 8786
intro 8787
gen 8788
mp 8626 8629 8789
intro 8790
mp 8616 1493 8791
intro 8792
gen 8793
mp 8513 1493 8794
intro 8795
dne 8796
mp 8600 1493 8797
intro 8798
gen 8799
mp 8516 8585 8800
intro 8801
dne 8802
mp 8509 1493 8803
intro 8804
gen 8805
mp 8428 8494 8806
intro 8807
dne 8808
intro 8809
intro 8810
gen 8811
mp 8443 8490 8812
mp 8431 8435 8813
intro 8814
intro 8815
gen 8816
gen 8817
mp 443 8424 8818
intro 8819
s 148
* 17 8821
+ 8822 5
* 112 8823
s 8824
= 8825 1
* 17 17
* 5 8827
* 1 8828
* 1 17
+ 8830 7492
+ 8829 8831
+ 51 8832
s 348
* 8834 8821
= 1 8835
= 8835 1
+ 51 7492
+ 51 8830
* 8838 8839
+ 51 7470
+ 51 7468
* 8841 8842
= 8843 1
+ 8829 7492
+ 8839 8845
* 5 7473
+ 8847 7470
+ 8842 8848
= 8849 1
+ 8830 8845
+ 51 8851
+ 7468 8848
+ 51 8853
= 8854 216
+ 8847 1
+ 7468 8856
+ 7468 1
+ 8847 8858
= 8857 8859
+ 7493 8
+ 7493 1
+ 5 8862
= 8861 8863
all 8864
spec 34 8830 1493
spec 8865 8829 8866
spec 8860 7492 8867
refl 8852
law 8869
subst 8855 8851 8832 8868 8870
+ 8842 1
+ 51 8858
= 8872 8873
+ 6993 1
= 8875 8329
all 8876
spec 23 51 1493
spec 8877 8830 8878
spec 8874 8845 8879
subst 8850 8852 8833 8871 8880
* 51 8839
* 7492 8839
+ 8882 8883
* 51 8842
* 7470 8842
+ 8885 8886
= 8887 1
+ 8839 8883
+ 8842 8886
= 8890 8872
= 8886 1
+ 7492 8829
+ 7470 1
+ 1 7470
= 8894 8895
spec 15 7492 1493
spec 8896 8829 8897
* 7492 8830
+ 7790 8899
* 7470 51
* 7470 7468
+ 8901 8902
= 8903 1
+ 7492 8899
+ 7470 8902
= 8906 8894
= 8902 1
* 1 8827
* 5 8909
* 5 7472
* 17 8911
= 8912 1
* 64 8827
spec 7799 8827 7800
* 59 8827
* 69 7472
* 1 7472
= 8917 8918
= 70 8830
spec 66 5 1493
spec 8920 1 8921
refl 8916
law 8923
subst 8919 59 64 8922 8924
= 1 8917
* 148 1
* 112 59
= 8927 8928
all 8929
spec 86 5 1493
spec 8930 1 8931
spec 84 8827 8932
subst 8926 8916 8910 8933 8924
subst 8913 8916 8914 8925 8934
subst 8913 8914 8829 8915 8935
* 17 8830
* 5 8937
* 112 7468
* 17 8939
= 8940 70
= 8939 1
* 8830 17
* 7468 1
* 5 238
= 8944 8945
spec 85 17 7336
spec 8946 17 8947
* 70 17
* 148 112
= 8950 7986
= 238 7986
spec 66 17 1493
spec 8952 1 8953
refl 8949
law 8955
subst 8951 70 8830 8954 8956
= 1 8950
spec 7729 1 7730
spec 8929 17 8959
subst 8958 8949 8937 8960 8956
subst 8942 8949 8943 8957 8961
subst 8942 8943 8909 8948 8962
refl 8938
law 8964
subst 8941 8937 8909 8963 8965
* 17 238
= 7817 8967
spec 8930 17 8931
spec 8968 8830 8969
subst 8908 8938 8910 8966 8970
subst 8908 8910 8829 8936 8971
refl 8905
law 8973
subst 8907 8899 8829 8972 8974
+ 1 8902
= 8903 8976
spec 53 7492 1493
refl 8900
law 8979
subst 8977 7790 7492 8978 8980
subst 8904 8905 8893 8975 8981
* 7470 216
+ 8901 7817
= 8983 8984
* 7495 8
* 7495 5
+ 8987 7723
= 8986 8988
all 8989
spec 74 7492 1493
spec 8990 51 8991
spec 8985 8830 8992
subst 8892 8900 8893 8982 8993
subst 8892 8893 8845 8898 8994
refl 8889
law 8996
subst 8891 8883 8845 8995 8997
+ 1 8886
= 8887 8999
= 8885 1
* 51 51
* 51 8830
+ 9002 9003
* 51 7468
+ 9002 9005
= 9006 1
+ 51 9003
+ 51 9005
= 9009 216
spec 56 8830 1493
refl 9008
law 9012
subst 9010 9003 8830 9011 9013
+ 1 9005
= 9006 9015
spec 56 51 1493
refl 9004
law 9018
subst 9016 9002 51 9017 9019
subst 9007 9008 8839 9014 9020
* 51 216
+ 9002 55
= 9022 9023
spec 8298 51 8299
spec 9024 8830 9025
subst 9001 9004 8839 9021 9026
refl 8884
law 9028
subst 9000 8882 8839 9027 9029
subst 8888 8889 8846 8998 9030
* 8841 1
+ 55 7817
= 9032 9033
spec 6997 7492 6998
spec 9034 8839 9035
subst 8844 8884 8846 9031 9036
subst 8844 8846 8833 8881 9037
* 8838 402
* 8841 8821
= 9040 9032
= 8821 1
+ 8830 51
+ 1 7468
= 8858 9044
spec 15 8830 1493
spec 9045 51 9046
s 8830
+ 7468 51
= 1 9049
= 9049 1
+ 8830 0
s 9052
+ 7468 0
s 9054
= 9055 193
add0 8830
law 9057
refl 9053
law 9059
subst 9056 9052 8830 9058 9060
addS 8830 0
law 9062
subst 9051 9053 9048 9061 9063
refl 9043
law 9065
subst 9050 9043 9048 9064 9066
= 8821 193
refl 402
law 9069
subst 9068 70 8830 8954 9070
subst 9042 9048 9043 9067 9071
subst 9042 9043 8839 9047 9072
refl 9039
law 9074
subst 9041 402 8839 9073 9075
* 1 8821
= 8835 9077
= 8834 1
+ 7492 51
spec 8896 51 8897
s 7492
+ 7470 51
= 1 9083
= 9083 1
+ 7492 0
s 9086
+ 7470 0
s 9088
= 9089 193
add0 7492
law 9091
refl 9087
law 9093
subst 9090 9086 7492 9092 9094
addS 7492 0
law 9096
subst 9085 9087 9082 9095 9097
refl 9080
law 9099
subst 9084 9080 9082 9098 9100
= 8834 193
spec 8952 5 8953
refl 407
law 9104
subst 9102 69 7492 9103 9105
subst 9079 9082 9080 9101 9106
subst 9079 9080 8838 9081 9107
refl 408
law 9109
subst 9078 407 8838 9108 9110
subst 8837 9039 8840 9076 9111
subst 8837 8840 8833 9038 9112
subst 8836 408 8833 9113 9110
+ 8832 51
+ 7468 7470
+ 8847 9116
+ 9117 51
= 9118 1
+ 51 8831
+ 8829 9120
+ 8847 216
+ 51 8856
= 9122 9123
* 17 7498
+ 9125 8
+ 9125 1
+ 5 9127
= 9126 9128
all 9129
spec 34 8829 1493
spec 9130 51 9131
spec 9124 8831 9132
+ 8831 51
+ 8829 9134
+ 9116 51
+ 8847 9136
= 9137 8856
= 9136 1
+ 8830 8838
+ 7468 216
= 9141 8873
spec 8865 51 8866
spec 9142 7492 9143
+ 8830 9080
+ 7468 9083
= 9146 8858
refl 9145
law 9148
subst 9147 9080 8838 9081 9149
+ 9116 1
+ 7468 8894
= 9151 9152
+ 7493 5
+ 9154 1
= 9155 8861
all 9156
spec 23 8830 1493
spec 9157 7492 9158
spec 9153 51 9159
subst 9139 9145 9140 9150 9160
subst 9139 9140 9120 9144 9161
refl 9135
law 9163
subst 9138 9134 9120 9162 9164
+ 9117 1
+ 8847 9151
= 9166 9167
+ 9125 5
+ 9169 1
= 9170 9126
all 9171
spec 23 8829 1493
spec 9172 8831 9173
spec 9168 51 9174
subst 9119 9135 9121 9165 9175
subst 9119 9121 8833 9133 9176
s 8832
= 1 9118
+ 8832 0
s 9180
+ 9117 0
s 9182
= 9183 193
add0 8832
law 9185
refl 9181
law 9187
subst 9184 9180 8832 9186 9188
addS 8832 0
law 9190
subst 9119 9181 9178 9189 9191
refl 9115
law 9193
subst 9179 9115 9178 9192 9194
= 8825 193
= 8824 1
* 1 7492
+ 9198 5
+ 1 9199
* 17 9200
* 5 7470
+ 9202 17
+ 5 9203
* 112 9204
= 9205 1
* 17 9199
+ 70 9207
* 112 9203
+ 148 9209
= 9210 1
+ 8830 9207
+ 7468 9209
= 9213 8858
= 9209 1
* 17 9198
+ 9216 69
* 112 9202
+ 9218 348
= 9219 1
+ 8829 69
+ 8847 348
= 9222 8856
refl 9221
law 9224
subst 9223 69 7492 9103 9225
+ 1 348
= 9219 9227
= 9218 1
* 17 7492
* 1 9230
* 5 8186
= 9232 59
= 8186 1
* 7492 17
spec 8968 17 8969
* 69 17
= 8192 7986
refl 9237
law 9239
subst 9238 69 7492 9103 9240
= 1 8192
* 348 1
* 112 70
= 9243 9244
spec 7729 5 7730
spec 9245 17 9246
subst 9242 9237 9230 9247 9240
subst 9234 9237 9235 9241 9248
subst 9234 9235 8828 9236 9249
refl 9231
law 9251
subst 9233 9230 8828 9250 9252
* 8830 7492
spec 8946 7492 8947
* 70 7492
* 148 7470
= 9257 7471
refl 9256
law 9259
subst 9258 70 8830 8954 9260
= 1 9257
spec 8929 7492 8959
subst 9262 9256 9216 9263 9260
subst 9229 9256 9254 9261 9264
subst 9229 9254 9231 9255 9265
subst 9229 9231 8829 9253 9266
refl 9217
law 9268
subst 9228 9216 8829 9267 9269
subst 9220 9221 8845 9226 9270
+ 9202 1
* 112 9272
+ 9218 238
= 9273 9274
spec 7696 9198 7697
spec 9275 5 9276
subst 9215 9217 8845 9271 9277
refl 9212
law 9279
subst 9214 9207 8845 9278 9280
+ 1 9209
= 9210 9282
refl 9208
law 9284
subst 9283 70 8830 8954 9285
subst 9211 9212 8851 9281 9286
spec 7696 1 7697
spec 6842 9199 9288
subst 9206 9208 8851 9287 9289
subst 9206 8851 8832 8868 9290
= 8824 238
= 8823 1
+ 9199 1
+ 9203 5
= 9295 1
+ 9198 13
+ 9202 8
+ 5 9272
= 9298 9299
* 17 7495
+ 9301 8
+ 9301 1
+ 5 9303
= 9302 9304
all 9305
spec 34 9198 1493
spec 9306 1 9307
spec 9300 5 9308
+ 9198 8
+ 9202 18
= 9311 9272
refl 9310
law 9313
subst 9312 8 13 7042 9314
+ 9203 1
+ 9202 25
= 9316 9317
+ 9301 5
+ 9319 1
= 9320 9302
all 9321
spec 23 9198 1493
spec 9322 5 9323
spec 9318 1 9324
subst 9296 9310 9297 9315 9325
subst 9296 9297 9200 9309 9326
= 8823 13
= 8822 1
* 5 8839
* 17 8842
= 9331 1
+ 5 9198
spec 6157 9198 6158
* 5 8830
+ 6826 9335
* 17 7468
+ 6829 9337
= 9338 1
+ 5 9335
+ 17 9337
= 9341 25
= 9337 1
* 64 17
spec 7799 17 7800
* 59 17
* 69 112
= 9347 7986
refl 9346
law 9349
subst 9348 59 64 8922 9350
= 1 9347
spec 84 17 8932
subst 9352 9346 9335 9353 9350
subst 9343 9346 9344 9351 9354
subst 9343 9344 9198 9345 9355
refl 9340
law 9357
subst 9342 9335 9198 9356 9358
+ 1 9337
= 9338 9360
refl 9336
law 9362
subst 9361 6826 5 6852 9363
subst 9339 9340 9333 9359 9364
spec 6859 8830 6860
subst 9332 9336 9333 9365 9366
subst 9332 9333 9199 9334 9367
= 8822 70
refl 403
law 9370
subst 9369 402 8839 9073 9371
subst 9329 9330 9199 9368 9372
refl 404
law 9374
subst 9328 403 9199 9373 9375
subst 9293 9294 9200 9327 9376
refl 405
law 9378
subst 9292 404 9200 9377 9379
subst 9197 9201 8832 9291 9380
refl 406
law 9382
subst 9196 405 8832 9381 9383
subst 8826 9178 9115 9195 9384
subst 8826 9115 8833 9177 9385
subst 8826 8833 408 9114 9386
gen 9387
gen 9388
gen 9389
mp 412 8820 9390
intro 9391
* 818 5
* 1633 1
s 9394
= 9393 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
= 58 364
imp 9403 89
all 9404
spec 4905 193 1493
spec 220 1 1493
mp 220 9406 9407
imp 635 186
imp 756 9409
spec 8476 17 8477
spec 9410 112 9411
+ 193 5
= 9413 17
spec 421 5 1493
+ 6 17
= 9416 1
+ 51 13
+ 168 5
= 1 9419
= 9419 1
+ 51 17
+ 9422 5
= 9423 1
+ 51 18
= 9425 216
refl 8329
law 9427
subst 9426 8 13 7042 9428
+ 9422 1
+ 51 25
= 9430 9431
spec 8877 5 8878
spec 9432 1 9433
subst 9424 8329 9418 9429 9434
= 9419 13
= 168 1
+ 5 51
spec 6157 51 6158
+ 17 51
= 1 9440
= 9440 1
+ 5 0
s 9443
+ 17 0
s 9445
= 9446 193
add0 5
law 9448
refl 9444
law 9450
subst 9447 9443 5 9449 9451
addS 5 0
law 9453
subst 9442 9444 6 9452 9454
refl 9438
law 9456
subst 9441 9438 6 9455 9457
subst 9437 9438 6993 9439 9458
refl 7
law 9460
subst 9436 6 6993 9459 9461
subst 9421 8875 9418 9435 9462
subst 9420 7 9418 9463 9461
+ 216 5
spec 8877 1 8878
spec 8876 5 9466
= 9416 42
= 6 1
+ 1 51
spec 15 1 1493
spec 14 51 9471
= 1 9438
= 9438 1
+ 1 0
s 9475
= 9444 193
add0 1
law 9478
refl 9476
law 9480
subst 9477 9475 1 9479 9481
addS 1 0
law 9483
subst 9474 9476 193 9482 9484
refl 9470
law 9486
subst 9473 9470 193 9485 9487
subst 9469 9470 216 9472 9488
refl 9413
law 9490
subst 9468 193 216 9489 9491
subst 9417 9465 9418 9467 9492
subst 9417 9418 7 9464 9493
subst 9417 7 17 1493 9494
mp 9414 9415 9495
intro 9496
mp 423 9412 9497
mp 1113 9498 1493
mp 2751 9408 9499
* 1031 5
s 8743
= 9501 9502
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
* 818 1
* 817 817
* 817 9511
s 9512
= 9510 9513
imp 9514 89
all 9515
= 216 817
imp 9517 89
all 9518
imp 9519 89
spec 346 380 1493
= 216 568
imp 9522 89
all 9523
imp 9524 89
imp 229 9525
imp 6348 9526
spec 236 168 1493
spec 9527 364 9528
mp 6344 9529 6380
mp 4949 9530 1493
mp 9520 9521 9531
* 2571 5
s 8726
= 9533 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
* 561 17
* 561 1030
* 9542 9543
+ 9544 5
* 1031 9545
= 9546 9502
imp 9547 89
all 9548
imp 9549 89
* 283 5
* 283 817
* 9551 9552
+ 9553 1
spec 9539 9554 1493
* 818 9554
* 1633 9553
s 9557
= 9556 9558
spec 9548 9553 1493
= 9546 1
* 818 9553
+ 9562 9510
* 1031 9544
+ 9564 9501
= 9565 1
+ 9562 9513
* 1030 1030
* 1030 9568
s 9569
+ 9564 9570
= 9571 1
* 513 9553
s 9573
+ 9562 9574
* 3005 9544
s 9576
+ 9564 9577
= 9578 1
+ 818 513
* 9580 9553
s 9581
+ 1031 3005
* 9583 9544
s 9584
* 1 9544
s 9586
= 9585 9587
= 1 8742
= 8742 1
+ 283 168
* 9591 512
s 9592
+ 561 283
* 9594 519
s 9595
= 9596 1
+ 817 513
s 9598
= 1 9583
+ 1031 1
+ 1030 1
s 9602
= 9601 9603
spec 11 817 1493
spec 9604 513 9605
refl 9580
law 9607
subst 9600 9580 9599 9606 9608
= 9596 193
* 9594 1
+ 571 288
= 9611 9612
+ 563 5
* 9614 1
+ 5600 59
= 9615 9616
all 9617
spec 80 283 1493
spec 9618 168 9619
spec 9613 512 9620
refl 9593
law 9622
subst 9610 9592 9598 9621 9623
subst 9597 9599 9580 9609 9624
* 1 519
s 9626
= 8742 9627
+ 283 17
s 9629
= 1 9594
addS 283 17
law 9632
refl 9591
law 9634
subst 9631 9591 9630 9633 9635
= 563 193
+ 561 112
= 1 9638
refl 9629
law 9640
subst 9639 9629 127 1493 9641
refl 561
law 9643
subst 9637 127 9629 9642 9644
subst 7005 9630 9591 9636 9645
refl 1633
law 9647
subst 9628 561 9591 9646 9648
subst 9590 9593 9580 9625 9649
subst 9589 1633 9580 9650 9648
refl 9582
law 9652
subst 9588 9580 1633 9651 9653
+ 9562 9573
s 9655
+ 9564 9576
s 9657
= 9658 193
= 1 9584
* 9583 1
* 1031 1
* 3005 1
+ 9662 9663
= 9661 9664
+ 2571 5
* 9666 1
* 2571 1
+ 9668 59
= 9667 9669
all 9670
spec 80 818 1493
spec 9671 513 9672
spec 9665 9553 9673
refl 9581
law 9675
subst 9660 9581 9655 9674 9676
refl 9656
law 9678
subst 9659 9655 9581 9677 9679
addS 9562 9573
law 9681
subst 9579 9656 9582 9680 9682
subst 9579 9582 9558 9654 9683
+ 9564 193
= 9571 9685
= 1 9576
= 9576 1
* 168 9551
* 512 9552
* 9689 9690
* 519 9543
* 1 9692
= 9693 9569
* 283 9542
= 1 9695
= 9695 1
* 168 5
* 283 9698
* 283 17
* 561 9700
= 9701 571
refl 9699
law 9703
subst 9702 9698 512 1493 9704
+ 9202 7468
+ 7492 9706
+ 5 9707
= 1 9701
= 9701 1
+ 5 7492
* 7637 9711
* 6975 7475
= 9713 1
+ 9711 9706
+ 7475 1
+ 17 8894
= 9716 9717
spec 6732 7492 6733
spec 9718 9706 9719
* 51 9711
* 112 9711
+ 9721 9722
* 51 7475
* 127 7475
+ 9724 9725
= 9726 1
+ 9711 9722
+ 7475 9725
= 9729 9716
= 9725 1
+ 7468 9202
+ 1 7493
= 8862 9733
spec 15 7468 1493
spec 9734 9202 9735
* 112 7492
+ 148 9737
* 127 7470
+ 146 9739
= 9740 1
+ 7468 9737
+ 7493 9739
= 9743 8862
= 9739 1
* 5 348
* 17 7463
= 9747 70
refl 9746
law 9749
subst 9748 348 7470 7891 9750
* 7468 17
* 7493 1
* 17 7339
= 9753 9754
spec 8930 112 8931
spec 9755 17 9756
* 148 17
* 146 112
= 9759 7986
refl 9758
law 9761
subst 9760 148 7468 8227 9762
= 1 9759
* 146 1
* 127 70
= 9765 9766
spec 8202 5 8203
spec 9767 17 9768
subst 9764 9758 9737 9769 9762
subst 9745 9758 9752 9763 9770
subst 9745 9752 9746 9757 9771
subst 9745 9746 9202 9751 9772
refl 9742
law 9774
subst 9744 9737 9202 9773 9775
+ 1 9739
= 9740 9777
refl 9738
law 9779
subst 9778 148 7468 8227 9780
subst 9741 9742 9732 9776 9781
* 127 25
+ 146 7339
= 9783 9784
* 364 8
+ 7341 6990
= 9786 9787
all 9788
spec 74 112 1493
spec 9789 5 9790
spec 9785 7492 9791
subst 9731 9738 9732 9782 9792
subst 9731 9732 9706 9736 9793
refl 9728
law 9795
subst 9730 9722 9706 9794 9796
+ 1 9725
= 9726 9798
= 9724 1
* 51 7492
+ 7301 9801
+ 6359 8273
= 9803 1
+ 5 9801
+ 17 8273
= 9806 25
spec 56 7492 1493
refl 9805
law 9809
subst 9807 9801 7492 9808 9810
+ 1 8273
= 9803 9812
refl 9802
law 9814
subst 9813 7301 5 8287 9815
subst 9804 9805 9711 9811 9816
spec 8294 7492 8300
subst 9800 9802 9711 9817 9818
refl 9723
law 9820
subst 9799 9721 9711 9819 9821
subst 9727 9728 9715 9797 9822
spec 8395 9711 8396
subst 9714 9723 9715 9823 9824
subst 9714 9715 9708 9720 9825
* 7637 9698
* 6975 9700
= 9828 8393
= 9700 1
* 9422 5
* 7637 17
= 9832 1
+ 7301 69
+ 6359 348
= 9835 1
+ 5 69
+ 17 348
= 9838 25
refl 9837
law 9840
subst 9839 69 7492 9103 9841
= 9835 9227
refl 9834
law 9844
subst 9843 7301 5 8287 9845
subst 9836 9837 9711 9842 9846
= 8374 8377
spec 6997 17 6998
spec 9848 5 9849
subst 9833 9834 9711 9847 9850
= 9700 8830
spec 4571 51 4572
= 1 7845
= 7845 1
= 7850 193
add0 17
law 9857
refl 9446
law 9859
subst 9856 9445 17 9858 9860
addS 17 0
law 9862
subst 9855 9446 168 9861 9863
refl 9440
law 9865
subst 9854 9440 168 9864 9866
subst 2523 9440 9422 9853 9867
refl 9698
law 9869
subst 9852 168 9422 9868 9870
subst 9830 9831 9711 9851 9871
refl 9827
law 9873
subst 9829 9698 9711 9872 9874
* 1 9700
= 9701 9876
subst 9877 283 7637 7863 9704
subst 9710 9827 9712 9875 9878
subst 9710 9712 9708 9826 9879
subst 9709 9699 9708 9880 9704
+ 5 7468
* 9422 9882
+ 17 7493
* 7637 9884
= 9885 1
+ 7492 9202
+ 9882 9887
+ 7470 9301
+ 9884 9889
= 9890 1
+ 7468 9887
+ 5 9892
+ 7493 9889
+ 17 9894
= 9895 25
= 9894 1
+ 7492 9732
+ 7493 9301
+ 7470 9899
= 9900 8894
refl 9898
law 9902
subst 9901 9732 9706 9736 9903
+ 7493 8894
+ 7470 8862
= 9905 9906
+ 7608 8
+ 7608 1
+ 5 9909
= 9908 9910
all 9911
spec 34 7468 1493
spec 9912 7492 9913
spec 9907 9202 9914
subst 9897 9898 9707 9904 9915
refl 9893
law 9917
subst 9896 9892 9707 9916 9918
+ 9884 1
+ 17 8862
= 9920 9921
spec 6732 7468 6733
spec 9922 9887 9923
subst 9891 9893 9708 9919 9924
* 51 9882
* 17 9882
+ 9926 9927
* 51 9884
* 112 9884
+ 9929 9930
= 9931 1
+ 9882 9927
+ 9884 9930
= 9934 9920
= 9930 1
+ 69 9337
* 112 7493
+ 348 9938
= 9939 1
+ 7492 9337
+ 7470 9938
= 9942 8894
= 9938 1
* 7492 112
spec 8968 112 8969
* 348 127
= 9947 7331
refl 9347
law 9949
subst 9948 69 7492 9103 9950
= 1 9947
spec 9245 112 9246
subst 9952 9347 9337 9953 9950
subst 9944 9347 9945 9951 9954
subst 9944 9945 9202 9946 9955
refl 9941
law 9957
subst 9943 9337 9202 9956 9958
+ 1 9938
= 9939 9960
refl 9937
law 9962
subst 9961 69 7492 9103 9963
subst 9940 9941 9887 9959 9964
* 112 25
+ 348 238
= 9966 9967
spec 7696 5 7697
spec 9968 7468 9969
subst 9936 9937 9887 9965 9970
refl 9933
law 9972
subst 9935 9927 9887 9971 9973
+ 1 9930
= 9931 9975
= 9929 1
+ 7301 9005
* 51 7493
+ 6359 9979
= 9980 1
+ 5 9005
+ 17 9979
= 9983 25
spec 56 7468 1493
refl 9982
law 9986
subst 9984 9005 7468 9985 9987
+ 1 9979
= 9980 9989
refl 9978
law 9991
subst 9990 7301 5 8287 9992
subst 9981 9982 9882 9988 9993
spec 8294 7468 8300
subst 9977 9978 9882 9994 9995
refl 9928
law 9997
subst 9976 9926 9882 9996 9998
subst 9932 9933 9888 9974 9999
spec 9848 9882 9849
subst 9886 9928 9888 10000 10001
subst 9886 9888 9708 9925 10002
* 9422 9551
* 7637 9542
= 10005 8374
= 9542 1
* 7637 5
* 6975 17
= 10009 1
+ 7301 148
+ 6359 146
= 10012 1
+ 5 148
+ 17 146
= 10015 25
refl 10014
law 10017
subst 10016 148 7468 8227 10018
+ 1 146
= 10012 10020
refl 10011
law 10022
subst 10021 7301 5 8287 10023
subst 10013 10014 9882 10019 10024
spec 8395 5 8396
subst 10010 10011 9882 10025 10026
= 9542 8830
refl 9551
law 10029
subst 10028 283 7637 7863 10030
subst 10007 10008 9882 10027 10031
refl 10004
law 10033
subst 10006 9551 9882 10032 10034
* 1 9542
= 9695 10036
refl 9689
law 10038
subst 10037 168 9422 9868 10039
subst 9697 10004 9883 10035 10040
subst 9697 9883 9708 10003 10041
subst 9697 9708 9699 9881 10042
subst 9697 9699 817 9705 10043
subst 9696 9689 817 10044 10039
* 1030 1
= 10046 9569
= 1 9692
= 9692 1
* 512 283
* 10050 817
* 519 561
* 10052 1030
* 1 1030
= 10053 10054
* 519 1
= 10056 9626
spec 66 512 1493
spec 10057 283 10058
refl 10051
law 10060
subst 10055 10050 817 10059 10061
= 1 10053
* 10052 1
* 519 571
= 10064 10065
* 690 5
* 10067 1
* 690 59
= 10068 10069
all 10070
spec 86 512 1493
spec 10071 283 10072
spec 10066 817 10073
subst 10063 10051 9690 10074 10061
subst 10049 10051 9511 10062 10075
refl 9690
law 10077
subst 10048 9690 9511 10076 10078
refl 9512
law 10080
subst 10047 9511 9690 10079 10081
subst 9694 817 9689 10045 10082
* 9542 1
* 3005 10084
* 9695 10056
= 10085 10086
* 6462 59
* 690 1
* 568 10089
= 10088 10090
all 10091
* 5596 59
* 4243 70
= 10093 10094
all 10095
all 10096
spec 354 168 1493
spec 10097 512 10098
spec 10092 9551 10099
spec 10087 9552 10100
subst 9688 9691 9512 10083 10101
refl 9573
law 10103
subst 9687 9573 9512 10102 10104
refl 9567
law 10106
subst 9686 9512 9573 10105 10107
subst 9572 9575 9558 9684 10108
+ 9564 1
= 9565 10110
refl 9563
law 10112
subst 10111 9510 9513 1493 10113
subst 9566 9567 9558 10109 10114
+ 9544 1
* 1031 10116
+ 9564 9662
= 10117 10118
* 2571 8
+ 9533 9668
= 10120 10121
all 10122
spec 74 818 1493
spec 10123 9553 10124
spec 10119 1 10125
subst 9561 9563 9558 10115 10126
mp 9559 9560 10127
intro 10128
mp 9550 9555 10129
intro 10130
mp 9541 1493 10131
intro 10132
gen 10133
mp 9516 9532 10134
intro 10135
dne 10136
mp 9509 1493 10137
intro 10138
gen 10139
mp 9405 9500 10140
intro 10141
dne 10142
mp 9402 1493 10143
intro 10144
gen 10145
mp 378 1493 10146
intro 10147
dne 10148
intro 10149
intro 10150
intro 10151
intro 10152
gen 10153
gen 10154
gen 10155
gen 10156
mp 401 9392 10157
intro 10158
* 7463 69
= 10160 1
* 112 83
* 112 69
* 127 10163
= 10164 1
* 112 7798
* 146 148
= 1 10167
spec 9767 70 9768
refl 350
law 10170
subst 10168 350 10166 10169 10171
= 10164 7339
= 10163 1
* 17 148
= 1 10175
= 10175 1
= 10175 70
refl 7798
law 10179
subst 10178 70 8830 8954 10180
subst 10177 9335 9198 9356 10181
subst 10176 7798 9198 10182 10180
* 17 64
= 9737 1
* 1 69
= 9746 59
refl 10186
law 10188
subst 10187 69 7492 9103 10189
* 8830 5
spec 8946 5 8947
* 70 5
= 9758 8830
refl 10193
law 10195
subst 10194 70 8830 8954 10196
= 1 9758
spec 8929 5 8959
subst 10198 10193 10184 10199 10196
subst 10185 10193 10191 10197 10200
subst 10185 10191 10186 10192 10201
subst 10185 10186 9198 10190 10202
= 10163 238
refl 83
law 10205
subst 10204 59 64 8922 10206
subst 10174 10184 9198 10203 10207
subst 10174 9198 7798 10183 10208
refl 10162
law 10210
subst 10173 83 7798 10209 10211
subst 10165 10166 350 10172 10212
spec 8201 59 8204
subst 10161 10162 350 10213 10214
gen 10215
gen 10216
gen 10217
gen 10218
mp 355 10159 10219
intro 10220
spec 337 1 1493
mp 229 10222 1493
* 168 1
* 17 8827
s 10225
= 10224 10226
imp 10227 89
all 10228
imp 10229 89
s 59
* 6 10231
= 10232 341
spec 10228 10231 1493
s 64
* 193 10235
* 1 1
* 1 10237
s 10238
= 10236 10239
subst 2483 5 193 1493 2485
* 6 5
s 10242
* 848 10243
= 10244 1
+ 10237 10238
+ 10237 10246
+ 10237 10247
+ 1 10248
+ 1 10249
+ 1 10250
+ 51 10251
+ 51 10252
* 193 193
* 193 10254
s 10255
* 6 6
* 6 10257
s 10258
= 1 10259
= 10259 1
+ 10252 51
+ 339 340
+ 339 10263
+ 339 10264
+ 5 10265
+ 5 10266
+ 5 10267
+ 51 10268
+ 10269 51
= 10270 1
+ 10251 51
+ 51 10272
+ 10268 51
+ 51 10274
= 10275 216
= 10274 1
+ 51 10250
+ 1 10278
spec 8330 10250 8332
+ 10250 51
+ 1 10281
+ 10267 51
+ 5 10283
= 10284 8
= 10283 1
+ 51 10249
+ 1 10287
spec 8330 10249 8332
+ 10249 51
+ 1 10290
+ 10266 51
+ 5 10292
= 10293 8
= 10292 1
+ 51 10248
+ 1 10296
spec 8330 10248 8332
+ 10248 51
+ 1 10299
+ 10265 51
+ 5 10301
= 10302 8
= 10301 1
+ 51 10247
+ 10237 10305
+ 339 216
+ 339 1
+ 51 10308
= 10307 10309
+ 8827 8
+ 8827 1
+ 5 10312
= 10311 10313
all 10314
spec 34 10237 1493
spec 10315 51 10316
spec 10310 10247 10317
+ 10247 51
+ 10237 10319
+ 10264 51
+ 339 10321
= 10322 10308
= 10321 1
+ 51 10246
+ 10237 10325
spec 10310 10246 10317
+ 10246 51
+ 10237 10328
+ 10263 51
+ 339 10330
= 10331 10308
= 10330 1
+ 51 10238
+ 10237 10334
spec 10310 10238 10317
+ 10238 51
+ 10237 10337
+ 340 51
+ 339 10339
= 10340 10308
+ 340 1
+ 1 340
= 10342 10343
spec 15 10238 1493
spec 10344 51 10345
refl 10338
law 10347
subst 10341 10337 10334 10346 10348
+ 10263 1
+ 339 10342
= 10350 10351
+ 8827 5
+ 10353 1
= 10354 10311
all 10355
spec 23 10237 1493
spec 10356 10238 10357
spec 10352 51 10358
subst 10333 10338 10335 10349 10359
subst 10333 10335 10325 10336 10360
refl 10329
law 10362
subst 10332 10328 10325 10361 10363
+ 10264 1
+ 339 10350
= 10365 10366
spec 10356 10246 10357
spec 10367 51 10368
subst 10324 10329 10326 10364 10369
subst 10324 10326 10305 10327 10370
refl 10320
law 10372
subst 10323 10319 10305 10371 10373
+ 10265 1
+ 339 10365
= 10375 10376
spec 10356 10247 10357
spec 10377 51 10378
subst 10304 10320 10306 10374 10379
subst 10304 10306 10296 10318 10380
refl 10300
law 10382
subst 10303 10299 10296 10381 10383
+ 10266 1
+ 5 10375
= 10385 10386
spec 22 10248 6775
spec 10387 51 10388
subst 10295 10300 10297 10384 10389
subst 10295 10297 10287 10298 10390
refl 10291
law 10392
subst 10294 10290 10287 10391 10393
+ 10267 1
+ 5 10385
= 10395 10396
spec 22 10249 6775
spec 10397 51 10398
subst 10286 10291 10288 10394 10399
subst 10286 10288 10278 10289 10400
refl 10282
law 10402
subst 10285 10281 10278 10401 10403
+ 10268 1
+ 5 10395
= 10405 10406
spec 22 10250 6775
spec 10407 51 10408
subst 10277 10282 10279 10404 10409
subst 10277 10279 10252 10280 10410
refl 10273
law 10412
subst 10276 10272 10252 10411 10413
+ 10269 1
+ 51 10405
= 10415 10416
spec 8877 10251 8878
spec 10417 51 10418
subst 10271 10273 10253 10414 10419
s 10252
= 1 10270
+ 10252 0
s 10423
+ 10269 0
s 10425
= 10426 193
add0 10252
law 10428
refl 10424
law 10430
subst 10427 10423 10252 10429 10431
addS 10252 0
law 10433
subst 10271 10424 10421 10432 10434
refl 10262
law 10436
subst 10422 10262 10421 10435 10437
= 10259 193
= 10258 1
+ 1 10237
+ 1 10441
+ 51 10442
* 216 10443
+ 5 339
+ 5 10445
+ 51 10446
* 6993 10447
= 10448 1
+ 1 10247
+ 10443 10450
+ 5 10264
+ 10447 10452
= 10453 1
+ 10442 10450
+ 51 10455
+ 10446 10452
+ 51 10457
= 10458 216
= 10457 1
+ 10441 10450
+ 1 10461
+ 10445 10452
+ 5 10463
= 10464 8
= 10463 1
+ 10237 10450
+ 1 10467
+ 339 10452
+ 5 10469
= 10470 8
+ 339 8
+ 5 10308
= 10472 10473
spec 10315 1 10316
spec 10474 10247 10475
refl 10468
law 10477
subst 10471 10467 10249 10476 10478
+ 10445 1
= 10480 10473
spec 22 10237 6775
spec 10481 10450 10482
subst 10466 10468 10250 10479 10483
refl 10462
law 10485
subst 10465 10461 10250 10484 10486
+ 10446 1
+ 5 10480
= 10488 10489
spec 22 10441 6775
spec 10490 10450 10491
subst 10460 10462 10251 10487 10492
refl 10456
law 10494
subst 10459 10455 10251 10493 10495
+ 10447 1
+ 51 10488
= 10497 10498
spec 8877 10442 8878
spec 10499 10450 10500
subst 10454 10456 10252 10496 10501
* 51 10443
* 1 10443
+ 10503 10504
* 51 10447
* 5 10447
+ 10506 10507
= 10508 1
+ 10443 10504
+ 10447 10507
= 10511 10497
= 10507 1
* 1 10442
+ 52 10514
* 5 10446
+ 6826 10516
= 10517 1
+ 1 10514
+ 5 10516
= 10520 8
= 10516 1
* 1 10441
+ 10237 10523
* 5 10445
+ 339 10525
= 10526 10308
* 5 8
+ 339 59
= 10528 10529
spec 73 1 6880
spec 10530 10237 10531
refl 10524
law 10533
subst 10527 10523 10246 10532 10534
spec 10530 10441 10531
subst 10522 10524 10247 10535 10536
refl 10519
law 10538
subst 10521 10514 10247 10537 10539
+ 1 10516
= 10517 10541
refl 10515
law 10543
subst 10542 52 1 6888 10544
subst 10518 10519 10450 10540 10545
spec 6895 10442 6896
subst 10513 10515 10450 10546 10547
refl 10510
law 10549
subst 10512 10504 10450 10548 10550
+ 1 10507
= 10508 10552
= 10506 1
* 51 10442
+ 9002 10555
* 51 10446
+ 9002 10557
= 10558 1
+ 51 10555
+ 51 10557
= 10561 216
= 10557 1
* 51 10441
+ 55 10564
* 51 10445
+ 7301 10566
= 10567 1
+ 1 10564
+ 5 10566
= 10570 8
= 10566 1
* 51 10237
+ 55 10573
* 51 339
+ 7301 10575
= 10576 1
+ 1 10573
+ 5 10575
= 10579 8
spec 56 10237 1493
refl 10578
law 10582
subst 10580 10573 10237 10581 10583
+ 1 10575
= 10576 10585
refl 10574
law 10587
subst 10586 55 1 7398 10588
subst 10577 10578 10441 10584 10589
spec 8298 1 8299
spec 8297 10237 10591
subst 10572 10574 10441 10590 10592
refl 10569
law 10594
subst 10571 10564 10441 10593 10595
+ 1 10566
= 10567 10597
refl 10565
law 10599
subst 10598 55 1 7398 10600
subst 10568 10569 10442 10596 10601
spec 8297 10441 10591
subst 10563 10565 10442 10602 10603
refl 10560
law 10605
subst 10562 10555 10442 10604 10606
+ 1 10557
= 10558 10608
refl 10556
law 10610
subst 10609 9002 51 9017 10611
subst 10559 10560 10443 10607 10612
spec 9024 10442 9025
subst 10554 10556 10443 10613 10614
refl 10505
law 10616
subst 10553 10503 10443 10615 10617
subst 10509 10510 10451 10551 10618
spec 6997 1 6998
spec 6996 10443 10620
subst 10449 10505 10451 10619 10621
subst 10449 10451 10252 10502 10622
* 216 10254
* 6993 10257
= 10625 6994
= 10257 1
* 216 216
* 6993 6993
= 10629 1
+ 216 10441
spec 8876 10441 9466
* 1 216
+ 9022 10633
* 51 6993
* 5 6993
+ 10635 10636
= 10637 1
+ 216 10633
+ 6993 10636
= 10640 8875
= 10636 1
+ 52 10237
+ 6826 339
+ 1 339
= 10644 10645
refl 10643
law 10647
subst 10646 52 1 6888 10648
spec 6895 1 6896
subst 10642 10643 10441 10649 10650
refl 10639
law 10652
subst 10641 10633 10441 10651 10653
+ 1 10636
= 10637 10655
= 10635 1
+ 9002 7301
= 10658 1
+ 51 55
+ 51 7301
= 10661 216
refl 10660
law 10663
subst 10662 55 1 7398 10664
+ 1 7301
= 10658 10666
refl 9023
law 10668
subst 10667 9002 51 9017 10669
subst 10659 10660 216 10665 10670
spec 9024 1 9025
subst 10657 9023 216 10671 10672
refl 10634
law 10674
subst 10656 9022 216 10673 10675
subst 10638 10639 10631 10654 10676
spec 6996 216 10620
subst 10630 10634 10631 10677 10678
subst 10630 10631 10443 10632 10679
* 216 193
* 6993 6
= 10682 6994
refl 10681
law 10684
subst 10683 193 216 9489 10685
* 1 6
= 10257 10687
refl 10254
law 10689
subst 10688 193 216 9489 10690
subst 10627 10681 10628 10686 10691
subst 10627 10628 10443 10680 10692
refl 10624
law 10694
subst 10626 10254 10443 10693 10695
* 1 10257
= 10258 10697
refl 10255
law 10699
subst 10698 193 216 9489 10700
subst 10440 10624 10444 10696 10701
subst 10440 10444 10252 10623 10702
refl 10256
law 10704
subst 10439 10255 10252 10703 10705
subst 10261 10421 10262 10438 10706
subst 10261 10262 10253 10420 10707
subst 10260 10256 10253 10708 10705
+ 51 216
+ 51 10441
* 10710 10711
+ 51 6993
+ 51 10445
* 10713 10714
= 10715 1
+ 1 10450
+ 51 10717
+ 10711 10718
+ 5 10452
+ 51 10720
+ 10714 10721
= 10722 1
+ 10441 10718
+ 51 10724
+ 10445 10721
+ 51 10726
= 10727 216
= 10726 1
+ 10237 10718
+ 1 10730
+ 339 10721
+ 5 10732
= 10733 8
= 10732 1
+ 10237 10717
+ 51 10736
+ 339 10720
+ 51 10738
= 10739 216
= 10738 1
spec 10474 10450 10475
subst 10741 10468 10250 10479 10742
refl 10737
law 10744
subst 10740 10736 10250 10743 10745
spec 10310 10717 10317
subst 10735 10737 10278 10746 10747
refl 10731
law 10749
subst 10734 10730 10278 10748 10750
spec 10481 10718 10482
subst 10729 10731 10279 10751 10752
subst 10729 10279 10252 10280 10753
refl 10725
law 10755
subst 10728 10724 10252 10754 10756
+ 10714 1
+ 51 10480
= 10758 10759
spec 8877 10441 8878
spec 10760 10718 10761
subst 10723 10725 10253 10757 10762
* 51 10711
* 216 10711
+ 10764 10765
* 51 10714
* 6993 10714
+ 10767 10768
= 10769 1
+ 10711 10765
+ 10714 10768
= 10772 10758
= 10768 1
+ 1 10246
+ 10711 10775
+ 5 10263
+ 10714 10777
= 10778 1
+ 10441 10775
+ 51 10780
+ 10445 10777
+ 51 10782
= 10783 216
= 10782 1
+ 10237 10775
+ 1 10786
+ 339 10777
+ 5 10788
= 10789 8
spec 10474 10246 10475
refl 10787
law 10792
subst 10790 10786 10450 10791 10793
spec 10481 10775 10482
subst 10785 10787 10717 10794 10795
refl 10781
law 10797
subst 10784 10780 10717 10796 10798
spec 10760 10775 10761
subst 10779 10781 10718 10799 10800
* 1 10711
+ 10764 10802
* 5 10714
+ 10767 10804
= 10805 1
+ 10711 10802
+ 10714 10804
= 10808 10758
= 10804 1
+ 52 10523
+ 6826 10525
= 10812 1
+ 1 10523
+ 5 10525
= 10815 8
refl 10814
law 10817
subst 10816 10523 10246 10532 10818
+ 1 10525
= 10812 10820
refl 10811
law 10822
subst 10821 52 1 6888 10823
subst 10813 10814 10775 10819 10824
spec 6895 10441 6896
subst 10810 10811 10775 10825 10826
refl 10807
law 10828
subst 10809 10802 10775 10827 10829
+ 1 10804
= 10805 10831
= 10767 1
+ 9002 10564
+ 9002 10566
= 10835 1
+ 51 10564
+ 51 10566
= 10838 216
refl 10837
law 10840
subst 10839 10564 10441 10593 10841
= 10835 10597
refl 10834
law 10844
subst 10843 9002 51 9017 10845
subst 10836 10837 10711 10842 10846
spec 9024 10441 9025
subst 10833 10834 10711 10847 10848
refl 10803
law 10850
subst 10832 10764 10711 10849 10851
subst 10806 10807 10776 10830 10852
spec 6996 10711 10620
subst 10774 10803 10776 10853 10854
subst 10774 10776 10718 10801 10855
refl 10771
law 10857
subst 10773 10765 10718 10856 10858
+ 1 10768
= 10769 10860
refl 10766
law 10862
subst 10861 10764 10711 10849 10863
subst 10770 10771 10719 10859 10864
* 10713 1
+ 55 6994
= 10866 10867
spec 6997 216 6998
spec 10868 10711 10869
subst 10716 10766 10719 10865 10870
subst 10716 10719 10253 10763 10871
* 193 1
s 10873
* 10710 10874
* 10713 10243
= 10876 10866
= 10243 1
+ 10441 51
+ 10445 51
= 10880 1
+ 51 10237
+ 1 10882
spec 8330 10237 8332
+ 10237 51
+ 1 10885
+ 339 51
+ 5 10887
= 10888 8
= 10308 10645
spec 15 10237 1493
spec 10890 51 10891
refl 10886
law 10893
subst 10889 10885 10882 10892 10894
spec 10481 51 10482
subst 10881 10886 10883 10895 10896
subst 10881 10883 10711 10884 10897
s 10441
= 1 10880
+ 10441 0
s 10901
+ 10445 0
s 10903
= 10904 193
add0 10441
law 10906
refl 10902
law 10908
subst 10905 10901 10441 10907 10909
addS 10441 0
law 10911
subst 10881 10902 10899 10910 10912
refl 10879
law 10914
subst 10900 10879 10899 10913 10915
= 10243 193
= 10242 1
* 216 1
* 6993 5
= 10920 1
+ 55 10237
+ 7301 339
= 10923 10645
refl 10922
law 10925
subst 10924 55 1 7398 10926
spec 6996 1 10620
subst 10921 10922 10441 10927 10928
= 10242 64
refl 10873
law 10931
subst 10930 193 216 9489 10932
subst 10918 10919 10441 10929 10933
refl 10874
law 10935
subst 10917 10873 10441 10934 10936
subst 10878 10899 10879 10916 10937
subst 10878 10879 10711 10898 10938
refl 10875
law 10940
subst 10877 10874 10711 10939 10941
* 1 10243
= 10244 10943
s 193
= 848 1
+ 216 51
+ 6993 51
= 10948 1
+ 51 9470
+ 51 9438
= 10951 216
refl 10950
law 10953
subst 10952 9470 216 9472 10954
spec 8876 51 9466
subst 10949 10950 10710 10955 10956
s 216
= 1 10948
+ 216 0
s 10960
+ 6993 0
s 10962
= 10963 193
add0 216
law 10965
refl 10961
law 10967
subst 10964 10960 216 10966 10968
addS 216 0
law 10970
subst 10949 10961 10958 10969 10971
refl 10947
law 10973
subst 10959 10947 10958 10972 10974
= 848 193
refl 10945
law 10977
subst 10976 193 216 9489 10978
subst 10946 10958 10947 10975 10979
subst 10946 10947 10710 10957 10980
* 10945 10874
refl 10982
law 10983
subst 10944 10945 10710 10981 10984
subst 10245 10875 10712 10942 10985
subst 10245 10712 10253 10872 10986
subst 10245 10253 10256 10709 10987
subst 10240 193 5 10241 10988
mp 10233 10234 10989
intro 10990
mp 10230 1493 10991
intro 10992
gen 10993
mp 196 10223 10994
intro 10995
dne 10996
intro 10997
gen 10998
mp 347 10221 10999
intro 11000
spec 198 1 1493
spec 2479 1 2480
mp 229 11003 1493
subst 2075 1 0 1493 2111
mp 2477 11004 11005
intro 11006
mp 192 11002 11007
intro 11008
gen 11009
mp 338 11001 11010
intro 11011
imp 316 89
all 11013
= 5409 17
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
imp 616 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
* 193 5
spec 300 11025 1493
spec 11024 17 11026
imp 624 89
all 11028
imp 11029 89
spec 11028 1 1493
imp 5416 624
* 381 1
+ 11033 5
= 11034 512
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 4425 11039
imp 11040 89
imp 11041 4801
all 11042
= 309 519
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 307 11048
imp 11049 89
= 519 318
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 307 11055
imp 11056 89
imp 11050 11057
all 11058
all 11059
spec 329 112 1493
spec 11060 17 11061
spec 11043 5 11062
spec 11032 1 11063
mp 316 11064 1493
mp 325 11031 11065
intro 11066
mp 11030 1493 11067
intro 11068
gen 11069
mp 11014 11027 11070
intro 11071
dne 11072
gen 11073
gen 11074
gen 11075
mp 336 11012 11076
intro 11077
mp 315 1493 5539
intro 11079
dne 11080
mp 307 1493 11081
mp 313 1493 1493
intro 11083
intro 11084
mp 315 1493 11085
intro 11086
dne 11087
spec 464 1 1493
= 364 1
= 1 5552
subst 11091 309 127 1493 5560
subst 11090 309 318 5561 11092
mp 319 11089 11093
intro 11094
mp 466 1493 11095
intro 11096
gen 11097
mp 312 11088 11098
intro 11099
dne 11100
mp 322 11082 11101
intro 11102
intro 11103
gen 11104
gen 11105
gen 11106
gen 11107
mp 330 11078 11108
intro 11109
= 289 168
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 287 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 299 11120
all 11121
= 7 168
imp 11123 89
all 11124
imp 11125 89
+ 10224 5
= 11127 0
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 11126 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
ind 299
+ 58 0
= 11139 0
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 220 11144
imp 11145 89
spec 11135 0 1493
mp 220 1493 9407
* 193 0
+ 11149 0
= 11150 0
spec 11141 0 1493
* 6 0
+ 11153 0
= 11154 1
mul0 193
law 11156
add0 11149
law 11158
subst 11155 11149 0 11157 11159
mp 11151 11152 11160
intro 11161
mp 11143 11148 11162
intro 11163
mp 11146 11147 11164
intro 11165
mp 11137 11138 11166
+ 571 5
= 11168 283
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 8498 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
mp 293 1493 1493
intro 11179
intro 11180
mp 295 1493 11181
intro 11182
dne 11183
+ 5600 5
= 11185 561
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 8589 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
= 6 283
imp 11196 89
= 890 561
imp 11198 89
all 11199
imp 11200 89
+ 571 168
= 11202 283
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 11201 11207
imp 11208 89
spec 11193 6 1493
imp 9437 89
+ 832 1
= 11212 5
imp 11213 89
all 11214
imp 11215 89
imp 11211 11216
imp 4826 11217
spec 210 6 1493
spec 11218 283 11219
mp 4769 11220 1493
mp 11197 11221 1493
mp 11201 1493 11222
+ 288 6
= 11224 168
spec 11204 1 1493
+ 568 168
= 11227 1
s 289
s 5582
= 11230 193
refl 11229
law 11232
subst 11231 289 17 1493 11233
addS 288 5
law 11235
subst 11228 11229 168 11234 11236
mp 11225 11226 11237
intro 11238
mp 11206 11223 11239
intro 11240
mp 11209 11210 11241
intro 11242
mp 11195 1493 11243
intro 11244
+ 571 0
= 11246 283
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 6348 11251
imp 11252 89
spec 11193 0 1493
spec 220 112 1493
mp 6348 1493 11255
* 283 193
+ 11257 0
= 11258 168
spec 11248 193 1493
+ 6028 0
= 11261 1
+ 288 283
= 5872 1
+ 64 1
+ 64 168
= 11265 11266
= 1 561
= 1 168
refl 6
law 11270
subst 11269 6 283 1493 11271
refl 283
law 11273
subst 11268 283 6 11272 11274
+ 58 6
refl 11276
law 11277
subst 11267 6 283 11275 11278
subst 11264 11224 168 11237 11279
mulS 283 1
law 11281
add0 11257
law 11283
subst 11262 11257 11263 11282 11284
subst 11262 11263 168 11280 11285
mp 11259 11260 11286
intro 11287
mp 11250 11256 11288
intro 11289
mp 11253 11254 11290
intro 11291
mp 11195 1493 11292
intro 11293
mp 11197 11245 11294
intro 11295
dne 11296
mp 11195 1493 11297
intro 11298
gen 11299
mp 292 11184 11300
intro 11301
dne 11302
intro 11303
mp 295 1493 5761
intro 11305
dne 11306
mp 287 11304 11307
mp 11178 1493 11308
intro 11309
gen 11310
mp 298 1493 11311
intro 11312
dne 11313
intro 11314
gen 11315
mp 11122 11167 11316
gen 11317
mp 301 11110 11318
intro 11319
= 8 283
imp 11321 89
all 11322
imp 11323 89
imp 11324 268
imp 229 11325
all 11326
imp 11327 272
imp 11328 89
imp 11329 89
imp 229 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 280 11335
all 11336
imp 720 268
imp 229 11338
all 11339
imp 11340 200
imp 11341 89
imp 11342 89
imp 229 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
ind 280
= 59 168
imp 11350 89
all 11351
imp 11352 89
imp 720 11353
imp 229 11354
all 11355
imp 102 89
imp 11356 11357
imp 11358 89
imp 11359 89
imp 220 11360
imp 11361 89
spec 11346 193 1493
spec 2690 1 2691
spec 2689 0 11364
mp 229 11365 1493
mp 720 11366 1493
mp 2680 2681 11367
intro 11368
dne 11369
intro 11370
intro 11371
gen 11372
mp 11356 1493 11373
mp 102 11374 5391
intro 11375
mp 11359 11148 11376
intro 11377
mp 11362 11363 11378
intro 11379
mp 11348 11349 11380
= 8 561
imp 11382 89
all 11383
imp 11384 89
imp 11385 268
imp 229 11386
all 11387
imp 635 89
imp 11388 11389
imp 11390 89
imp 11391 89
imp 229 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
* 5 168
= 216 11398
imp 11399 89
all 11400
imp 11401 89
* 17 283
= 59 11403
imp 11404 89
all 11405
imp 11406 89
imp 11324 11407
imp 229 11408
all 11409
= 113 11398
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 11410 11415
imp 11416 89
imp 11417 89
imp 11402 11418
imp 11419 89
spec 11395 10687 1493
= 216 168
imp 11422 89
all 11423
imp 11424 89
spec 236 1 1493
spec 235 6 11426
mp 229 11427 1493
spec 220 5 1493
mp 11425 11428 11429
mp 11402 1493 11430
imp 11269 89
= 70 112
imp 11433 89
all 11434
imp 11435 89
= 70 148
imp 11437 89
all 11438
imp 11439 89
imp 11436 11440
spec 249 1 1493
spec 248 5 11442
spec 11441 168 11443
imp 363 416
imp 229 11445
spec 11446 1 1493
mp 229 11447 1493
spec 251 17 8707
spec 209 168 2077
mp 11324 11450 1493
mp 11432 11451 1493
mp 287 11449 11452
mp 264 11448 11453
mp 268 11444 11454
mp 11407 1493 11455
intro 11456
= 64 11398
spec 11405 5 1493
= 8830 11403
subst 2075 1 168 1493 2111
* 1 283
= 288 11462
spec 66 168 1493
spec 11463 5 11464
subst 11460 168 1 11461 11465
mp 11458 11459 11466
intro 11467
mp 11407 1493 11468
intro 11469
mp 11432 11457 11470
intro 11471
dne 11472
intro 11473
intro 11474
gen 11475
mp 11410 1493 11476
= 8 11398
imp 11478 89
all 11479
imp 11480 89
spec 2022 1 2023
spec 6290 10687 11482
mp 121 11483 1493
spec 259 1 1493
spec 258 6 11485
mp 11425 11486 11429
mp 11481 11484 11487
mp 11414 11477 11488
intro 11489
mp 11417 11431 11490
intro 11491
mp 11420 11421 11492
intro 11493
intro 11494
mp 121 1493 1493
intro 11496
intro 11497
mp 273 1493 11498
intro 11499
dne 11500
mp 121 11495 11501
intro 11502
mp 271 1493 1493
intro 11504
intro 11505
mp 273 1493 11506
intro 11507
dne 11508
mp 271 11503 11509
intro 11510
mp 274 1493 1493
intro 11512
intro 11513
mp 276 1493 11514
intro 11515
dne 11516
mp 274 11511 11517
intro 11518
mp 276 1493 4730
intro 11520
dne 11521
mp 229 11519 11522
intro 11523
mp 277 11524 1493
mp 11397 1493 11525
intro 11526
gen 11527
mp 279 1493 11528
intro 11529
dne 11530
intro 11531
gen 11532
mp 11337 11381 11533
gen 11534
mp 282 11320 11535
intro 11536
+ 6829 1
= 11538 69
imp 11539 89
all 11540
imp 11541 89
= 25 6829
imp 11543 89
all 11544
imp 11545 89
= 113 7682
imp 11547 89
all 11548
imp 11549 89
+ 7682 1
= 11551 5
imp 11552 89
all 11553
imp 11554 89
imp 11555 121
imp 11550 11556
spec 6291 6826 6292
spec 11557 59 11558
= 5 6826
spec 6139 6826 6140
= 1 6829
refl 6826
law 11563
subst 11562 6826 5 6852 11564
mp 11560 11561 11565
mp 11546 11559 11566
= 11551 148
imp 11568 89
all 11569
imp 11570 89
imp 229 11571
imp 8520 11572
= 147 7693
imp 11574 89
all 11575
imp 11576 89
imp 108 11577
imp 6340 11578
all 11579
= 1822 112
imp 11581 89
all 11582
imp 11583 89
* 364 17
+ 11585 1
= 11586 148
imp 11587 89
all 11588
imp 11589 89
imp 108 11590
imp 11584 11591
all 11592
all 11593
spec 157 5 1493
spec 11594 5 11595
spec 11580 51 11596
spec 11573 1 11597
mp 4761 11598 4763
mp 229 11599 1493
mp 11542 11567 11600
intro 11601
gen 11602
gen 11603
mp 260 11537 11604
intro 11605
+ 9440 1
= 11607 9438
imp 11608 89
all 11609
imp 11610 89
= 7560 18
imp 11612 89
all 11613
imp 11614 89
imp 11615 6288
all 11616
spec 166 5 1493
spec 11617 1 11618
spec 164 51 11619
= 169 9438
imp 11621 89
all 11622
imp 11623 89
= 11607 168
imp 11625 89
all 11626
imp 11627 89
+ 7845 1
= 11629 283
imp 11630 89
all 11631
imp 11632 89
= 11629 5
imp 11634 89
all 11635
imp 11636 89
imp 4826 11637
imp 11633 11638
+ 7006 1
= 11640 17
imp 11641 89
all 11642
imp 11643 89
= 11640 5
imp 11645 89
all 11646
imp 11647 89
imp 108 11648
imp 11644 11649
all 11650
spec 125 9438 1493
spec 11651 6 11652
spec 11639 9470 11653
= 9438 6
imp 9442 11637
spec 110 9438 1493
spec 11656 6 11657
subst 11269 6 6993 9459 11271
subst 9442 6993 6 11659 9439
mp 11655 11658 11660
mp 11628 11654 11661
= 7 9438
imp 11663 89
all 11664
imp 11665 89
= 665 168
imp 11667 89
all 11668
imp 11669 89
imp 186 4826
imp 11670 11671
spec 4835 193 4836
spec 11672 9470 11673
mp 173 11674 1493
= 193 9470
imp 9469 186
spec 110 193 1493
spec 11677 9470 11678
subst 9473 9470 216 9472 9487
subst 9469 216 9470 11680 9489
mp 11676 11679 11681
mp 11666 11675 11682
mp 11624 11662 11683
mp 11611 11620 11684
intro 11685
gen 11686
gen 11687
mp 253 11606 11688
intro 11689
= 7339 348
imp 11691 89
all 11692
imp 11693 89
* 112 64
= 11695 69
spec 11692 64 1493
* 127 7492
= 11698 1
* 238 5
* 7693 17
= 11701 8830
refl 11700
law 11703
subst 11702 238 17 1493 11704
= 1 11701
spec 8202 1 8203
spec 7728 5 11707
subst 11706 11700 11695 11708 11704
subst 11699 11700 69 11705 11709
mp 11696 11697 11710
intro 11711
mp 11694 1493 11712
intro 11713
gen 11714
mp 241 1493 11715
intro 11716
dne 11717
intro 11718
gen 11719
gen 11720
gen 11721
mp 250 11690 11722
intro 11723
+ 9002 1
= 11725 69
imp 11726 89
all 11727
imp 11728 89
= 216 9002
imp 11730 89
all 11731
imp 11732 89
= 11725 5
imp 11734 89
all 11735
imp 11736 89
imp 11737 229
imp 11733 11738
spec 2690 9002 2691
spec 11739 59 11740
= 51 9002
imp 2742 229
spec 110 51 1493
spec 11743 9002 11744
= 1 9002
refl 9002
law 11747
subst 11746 9002 51 9017 11748
mp 11742 11745 11749
mp 11733 11741 11750
= 11725 148
imp 11752 89
all 11753
imp 11754 89
imp 229 11755
imp 493 11756
= 6360 7693
imp 11758 89
all 11759
imp 11760 89
imp 108 11761
imp 359 11762
all 11763
spec 6375 5 6376
spec 11764 51 11765
spec 11757 1 11766
mp 225 11767 1493
mp 229 11768 1493
mp 11729 11751 11769
intro 11770
intro 11771
gen 11772
gen 11773
mp 237 11724 11774
intro 11775
imp 97 220
spec 175 0 1493
spec 11777 1 11778
mp 97 11779 2641
gen 11780
mp 221 11776 11781
intro 11782
spec 4835 1 4836
spec 8475 5 11784
spec 5149 1 5150
mp 108 11786 1493
mp 187 11787 1493
mp 186 11785 11788
mp 204 11789 1493
mp 4817 4818 11790
intro 11791
dne 11792
intro 11793
intro 11794
gen 11795
gen 11796
mp 215 11783 11797
intro 11798
mp 192 11002 1493
spec 1892 1 1493
+ 561 5
= 11802 1
= 1 133
refl 135
law 11805
subst 11804 135 17 1493 11806
subst 1838 17 135 11807 1840
= 11802 128
+ 51 4570
+ 112 193
+ 127 6
= 1 11812
= 11812 1
+ 112 216
+ 127 6993
= 11816 1
+ 51 113
+ 51 4362
= 11819 216
spec 7231 1 7232
refl 11818
law 11822
subst 11820 113 4570 11821 11823
+ 127 216
+ 51 128
= 11825 11826
spec 7243 51 7244
spec 11827 1 11828
subst 11817 11818 11810 11824 11829
= 11812 128
refl 11811
law 11832
subst 11831 193 216 9489 11833
subst 11814 11815 11810 11830 11834
subst 11813 11811 11810 11835 11833
+ 7637 1
+ 6975 5
= 11838 1
+ 6975 1
= 11840 11826
spec 8877 112 8878
spec 11841 1 11842
subst 11839 11818 11810 11824 11843
= 11802 13
refl 665
law 11846
subst 11845 283 7637 7863 11847
subst 11803 11837 11810 11844 11848
subst 11803 11810 11811 11836 11849
subst 11809 193 5 10241 11850
subst 11803 135 17 11808 11851
mp 8470 11801 11852
intro 11853
mp 1894 1493 11854
intro 11855
gen 11856
mp 196 11800 11857
intro 11858
dne 11859
mp 8473 1493 11860
intro 11861
= 112 113
= 1 7849
refl 9445
law 11865
subst 11864 9445 17 9858 11866
subst 11863 0 1 11005 11867
subst 1811 25 5 1493 11868
mp 37 1493 11869
intro 11870
dne 11871
mp 8473 1493 11872
intro 11873
mp 192 11862 11874
intro 11875
dne 11876
mp 8473 1493 11877
intro 11878
gen 11879
mp 107 1493 11880
intro 11881
dne 11882
intro 11883
intro 11884
gen 11885
gen 11886
mp 211 11799 11887
intro 11888
imp 186 89
= 8 168
imp 11891 89
all 11892
imp 11893 89
imp 11890 11894
all 11895
imp 206 11896
all 11897
imp 97 89
imp 11899 720
all 11900
ind 206
mp 97 1493 2641
intro 11903
dne 11904
intro 11905
gen 11906
mp 11901 11902 11907
= 25 283
imp 11909 89
all 11910
imp 11911 89
spec 175 1 1493
spec 174 17 11913
imp 11389 363
spec 11915 1 1493
= 562 6
imp 11917 89
all 11918
imp 11919 89
imp 635 11920
spec 175 17 1493
spec 11921 1 11922
mp 121 11923 1493
subst 1816 193 5 10241 11924
mp 8473 1493 11925
intro 11926
mp 272 11916 11927
mp 264 11914 11928
subst 11385 193 5 10241 11929
mp 11912 1493 11930
intro 11931
gen 11932
mp 196 11800 11933
intro 11934
dne 11935
mp 11894 1493 11936
intro 11937
spec 97 6 1493
subst 11324 0 1 11005 11939
mp 11894 1493 11940
intro 11941
mp 192 11938 11942
intro 11943
dne 11944
intro 11945
gen 11946
intro 11947
gen 11948
mp 11898 11908 11949
mp 207 11889 11950
intro 11951
= 193 0
imp 11953 89
= 6 193
imp 11955 89
all 11956
imp 11957 89
imp 11954 11958
imp 198 11959
all 11960
= 0 0
imp 11962 89
= 0 193
imp 11964 89
all 11965
imp 11966 89
imp 11963 11967
ind 198
mp 11962 1493 3974
intro 11970
dne 11971
intro 11972
mp 11968 11969 11973
= 193 193
spec 11956 1 1493
refl 193
law 11977
mp 11975 11976 11978
intro 11979
intro 11980
intro 11981
gen 11982
mp 11961 11974 11983
mp 199 11952 11984
intro 11985
mp 186 11785 1493
spec 110 1 1493
spec 109 5 11988
subst 2483 5 1 1493 2485
mp 2075 11989 11990
mp 204 11987 11991
mp 4817 4818 11992
intro 11993
intro 11994
gen 11995
gen 11996
mp 190 11986 11997
intro 11998
nz 1
law 12000
+ 5 193
= 12002 9443
+ 1 6
= 12004 9475
= 6 0
imp 12005 12006
+ 1 168
= 12008 13
= 168 5
imp 12009 12010
all 12011
spec 46 193 1493
spec 12012 0 12013
spec 12007 5 12014
+ 17 6
= 12016 1
= 1 9445
refl 9443
law 12019
subst 12018 9443 5 9449 12020
subst 9421 5 9443 12021 1493
+ 17 6993
= 12023 1
+ 17 216
= 12025 9431
spec 7084 51 7085
spec 12026 1 12027
subst 12024 8329 9418 9429 12028
= 12016 25
refl 12002
law 12031
subst 12030 193 216 9489 12032
subst 12017 8328 9418 12029 12033
subst 12017 9418 7 9464 12034
subst 12017 7 9443 12022 12035
mp 12003 12015 12036
mp 11953 12001 12037
mp 89 1493 12038
intro 12039
gen 12040
mp 179 1493 12041
intro 12042
dne 12043
intro 12044
gen 12045
mp 182 11999 12046
intro 12047
spec 11668 1 1493
+ 283 5
= 12050 193
= 1 135
refl 25
law 12053
subst 12052 25 5 1493 12054
subst 2483 5 25 12055 2485
= 12050 1
+ 51 42
s 25
s 135
= 1 12060
= 12060 1
+ 42 51
+ 5 112
+ 12064 51
= 12065 1
+ 1 9422
spec 8330 17 8332
+ 1 9440
+ 5 7845
= 12070 8
refl 12069
law 12072
subst 12071 9440 9422 9853 12073
+ 12064 1
= 12075 7082
spec 22 17 6775
spec 12076 51 12077
subst 12066 12069 12067 12074 12078
subst 12066 12067 12058 12068 12079
s 42
= 1 12065
+ 42 0
s 12083
+ 12064 0
s 12085
= 12086 193
add0 42
law 12088
refl 12084
law 12090
subst 12087 12083 42 12089 12091
addS 42 0
law 12093
subst 12066 12084 12081 12092 12094
refl 12063
law 12096
subst 12082 12063 12081 12095 12097
= 12060 193
spec 4571 1 4572
refl 12059
law 12101
subst 12099 25 42 12100 12102
subst 12062 12081 12063 12098 12103
subst 12062 12063 12058 12080 12104
subst 12061 12059 12058 12105 12102
+ 7637 5
= 12107 1
+ 51 135
= 12109 216
refl 9431
law 12111
subst 12110 25 42 12100 12112
= 11837 11818
spec 8877 17 8878
spec 12114 1 12115
subst 12108 9431 12058 12113 12116
= 12050 13
refl 169
law 12119
subst 12118 168 9422 9868 12120
subst 12057 9430 12058 12117 12121
subst 12057 12058 12059 12106 12122
subst 12051 25 5 12056 12123
mp 170 12049 12124
intro 12125
mp 11670 1493 12126
intro 12127
gen 12128
mp 107 1493 12129
intro 12130
dne 12131
intro 12132
gen 12133
gen 12134
mp 176 12048 12135
intro 12136
spec 130 1 1493
+ 113 5
= 12139 18
= 7560 113
= 4362 112
imp 12141 12142
= 4213 8
= 4212 5
imp 12144 12145
all 12146
spec 40 113 1493
spec 12147 17 12148
spec 12143 5 12149
+ 4362 17
= 12151 1
+ 1 12064
+ 133 5
= 1 12154
= 12154 1
+ 17 127
+ 12157 5
= 12158 1
+ 5 4570
spec 32 112 7100
+ 17 4362
= 12162 25
refl 7082
law 12164
subst 12163 113 4570 11821 12165
+ 12157 1
+ 17 128
= 12167 12168
spec 6732 112 6733
spec 12169 1 12170
subst 12159 7082 12160 12166 12171
subst 12159 12160 12153 12161 12172
= 12154 13
spec 7231 5 7232
refl 159
law 12176
subst 12174 135 12064 12175 12177
subst 12156 12075 12153 12173 12178
subst 12155 159 12153 12179 12177
+ 4570 5
+ 5 127
+ 12182 17
= 12183 1
+ 1 135
+ 5 133
= 12186 8
refl 12185
law 12188
subst 12187 135 12064 12175 12189
+ 12182 1
= 12191 7252
spec 22 112 6775
spec 12192 5 12193
subst 12184 12185 12153 12190 12194
= 12151 42
refl 12139
law 12197
subst 12196 113 4570 11821 12198
subst 12152 12181 12153 12195 12199
subst 12152 12153 159 12180 12200
subst 12152 159 18 1493 12201
mp 12140 12150 12202
mp 114 12138 12203
intro 12204
mp 132 1493 12205
intro 12206
gen 12207
mp 162 1493 12208
intro 12209
dne 12210
intro 12211
gen 12212
gen 12213
gen 12214
mp 167 12137 12215
intro 12216
* 364 112
+ 12218 1
= 12219 146
imp 12220 89
all 12221
imp 12222 89
* 512 127
+ 12224 1
= 12225 12218
imp 12226 89
all 12227
imp 12228 89
+ 7468 7339
+ 12218 12230
= 12231 146
spec 12227 12230 1493
+ 7493 64
+ 12224 12234
= 12235 7986
= 1 6615
refl 475
law 12238
subst 12237 475 127 1493 12239
subst 2528 127 475 12240 2530
* 6615 5
+ 7493 12242
+ 12224 12243
* 6615 1
= 12244 12245
= 1 4362
refl 113
law 12248
subst 12247 113 17 1493 12249
subst 1838 17 113 12250 1840
= 12244 1
+ 7468 7608
+ 6656 12253
+ 64 12254
* 475 113
* 6615 4362
= 1 12257
= 12257 1
+ 5 364
* 12260 4570
+ 17 512
* 12262 12182
= 12263 1
+ 64 7468
+ 6656 7608
+ 12265 12266
+ 7492 7493
* 127 512
+ 6675 12269
+ 12268 12270
= 12271 1
+ 7468 12266
+ 64 12273
+ 7493 12270
+ 7492 12275
= 12276 7511
+ 7493 6702
+ 6675 8862
= 12278 12279
spec 9912 6656 9913
spec 12280 7608 12281
refl 12274
law 12283
subst 12277 12273 12254 12282 12284
+ 12268 1
+ 7492 8862
= 12286 12287
spec 7628 7468 7629
spec 12288 12266 12289
subst 12272 12274 12255 12285 12290
* 5 4570
* 364 4570
+ 12292 12293
* 17 12182
* 512 12182
+ 12295 12296
= 12297 1
+ 12265 12293
+ 12268 12296
= 12300 12286
= 12296 1
+ 6990 12218
+ 7312 12224
= 12304 1
+ 6656 12218
+ 6675 12224
= 12307 6702
spec 7319 112 7320
refl 12306
law 12310
subst 12308 12218 7608 12309 12311
+ 1 12224
= 12304 12313
refl 12303
law 12315
subst 12314 6990 6656 7321 12316
subst 12305 12306 12266 12312 12317
* 512 8
+ 7312 7318
= 12319 12320
* 519 8
* 519 5
+ 12323 10056
= 12322 12324
all 12325
spec 74 364 1493
spec 12326 1 12327
spec 12321 112 12328
subst 12302 12303 12266 12318 12329
refl 12299
law 12331
subst 12301 12293 12266 12330 12332
+ 1 12296
= 12297 12334
= 12295 1
+ 59 7468
+ 69 7493
= 12338 9733
refl 12337
law 12340
subst 12339 59 64 8922 12341
spec 6843 1 6844
spec 72 112 12343
subst 12336 12337 12265 12342 12344
refl 12294
law 12346
subst 12335 12292 12265 12345 12347
subst 12298 12299 12267 12333 12348
* 12262 1
+ 70 7318
= 12350 12351
* 135 1
+ 238 59
= 12353 12354
all 12355
spec 80 5 1493
spec 12356 364 12357
spec 12352 4570 12358
subst 12264 12294 12267 12349 12359
subst 12264 12267 12255 12291 12360
* 12260 113
* 12262 4362
= 12363 12350
refl 12362
law 12365
subst 12364 113 4570 11821 12366
* 1 4362
= 12257 12368
spec 6937 5 6938
refl 12256
law 12371
subst 12369 475 12260 12370 12372
subst 12259 12362 12261 12367 12373
subst 12259 12261 12255 12361 12374
subst 12258 12256 12255 12375 12372
+ 6656 7468
+ 64 12377
+ 7608 12378
+ 6675 7493
+ 7492 12380
+ 12269 12381
= 12382 1
+ 7608 12377
+ 64 12384
+ 12269 12380
+ 7492 12386
= 12387 7511
= 12386 1
+ 7608 7468
+ 6656 12390
+ 12269 7493
+ 6675 12392
= 12393 6702
+ 12269 1
+ 1 12269
= 12395 12396
spec 15 7608 1493
spec 12397 7468 12398
refl 12391
law 12400
subst 12394 12390 12253 12399 12401
+ 12269 6702
+ 6675 12395
= 12403 12404
* 364 519
+ 12406 8
+ 12406 1
+ 5 12408
= 12407 12409
all 12410
spec 34 7608 1493
spec 12411 6656 12412
spec 12405 7468 12413
subst 12389 12391 12254 12402 12414
refl 12385
law 12416
subst 12388 12384 12254 12415 12417
+ 12269 7511
+ 7492 12395
= 12419 12420
spec 12411 64 12412
spec 12421 12377 12422
subst 12383 12385 12255 12418 12423
* 475 1
+ 7468 12425
+ 7608 12426
+ 12269 12243
= 12428 12395
= 12243 1
+ 64 6656
+ 7468 12431
+ 7492 6675
+ 7493 12433
= 12434 1
+ 7468 6656
+ 64 12436
+ 7493 6675
+ 7492 12438
= 12439 7511
spec 9734 6656 9735
refl 12437
law 12442
subst 12440 12436 12377 12441 12443
+ 7493 7511
= 12445 12287
spec 9912 64 9913
spec 12446 6656 12447
subst 12435 12437 12378 12444 12448
= 12243 8862
= 12242 1
* 12260 1
* 12262 5
= 12453 1
+ 59 6990
+ 69 7312
= 12456 1
+ 64 6990
+ 7492 7312
= 12459 7511
refl 12458
law 12461
subst 12460 6990 6656 7321 12462
= 12456 7325
refl 12455
law 12465
subst 12464 59 64 8922 12466
subst 12457 12458 12431 12463 12467
spec 12352 1 12358
subst 12454 12455 12431 12468 12469
= 12242 64
refl 12425
law 12472
subst 12471 475 12260 12370 12473
subst 12451 12452 12431 12470 12474
refl 12426
law 12476
subst 12450 12425 12431 12475 12477
subst 12430 12432 12378 12449 12478
refl 12427
law 12480
subst 12429 12426 12378 12479 12481
+ 1 12243
= 12244 12483
+ 12218 12426
refl 12485
law 12486
subst 12484 12218 7608 12309 12487
subst 12252 12427 12379 12482 12488
subst 12252 12379 12255 12424 12489
subst 12252 12255 12256 12376 12490
subst 12246 113 17 12251 12491
subst 12236 475 127 12241 12492
mp 12232 12233 12493
intro 12494
mp 12229 1493 12495
intro 12496
gen 12497
mp 116 1493 12498
intro 12499
dne 12500
mp 12223 1493 12501
intro 12502
gen 12503
mp 131 1493 12504
intro 12505
dne 12506
intro 12507
intro 12508
gen 12509
gen 12510
gen 12511
gen 12512
mp 158 12217 12513
intro 12514
+ 364 112
+ 12516 1
= 12517 133
imp 12518 89
all 12519
imp 12520 89
+ 512 127
+ 12522 1
= 12523 12516
imp 12524 89
all 12525
imp 12526 89
+ 12516 8
= 12528 133
spec 12525 8 1493
+ 12522 18
= 12531 4570
+ 6615 1
= 12531 12533
= 12531 1
+ 112 364
+ 5 12536
+ 1 12537
+ 475 113
+ 6615 4362
= 1 12540
= 12540 1
+ 12260 4570
+ 12262 12182
= 12544 1
+ 1 12536
+ 5 12546
spec 32 12536 7100
+ 364 4570
+ 5 12549
+ 512 12182
+ 17 12551
= 12552 25
= 12551 1
+ 1 12516
+ 5 12522
= 12556 8
spec 6937 112 6938
refl 12555
law 12559
subst 12557 12516 12536 12558 12560
+ 512 8
+ 5 4284
= 12562 12563
+ 519 8
+ 5 4299
= 12565 12566
all 12567
spec 34 364 1493
spec 12568 1 12569
spec 12564 112 12570
subst 12554 12555 12546 12561 12571
refl 12550
law 12573
subst 12553 12549 12546 12572 12574
+ 12262 1
+ 17 4284
= 12576 12577
spec 6732 364 6733
spec 12578 4570 12579
subst 12545 12550 12547 12575 12580
subst 12545 12547 12538 12548 12581
+ 12260 113
+ 12262 4362
= 12584 12576
refl 12583
law 12586
subst 12585 113 4570 11821 12587
+ 1 4362
= 12540 12589
refl 12539
law 12591
subst 12590 475 12260 12370 12592
subst 12542 12583 12543 12588 12593
subst 12542 12543 12538 12582 12594
subst 12541 12539 12538 12595 12592
+ 12536 13
+ 127 512
+ 12598 6784
= 12599 1
+ 1 12260
+ 112 12601
+ 5 12262
+ 127 12603
= 12604 1
+ 112 12260
+ 1 12606
+ 127 12262
+ 5 12608
= 12609 8
+ 127 25
= 12611 12168
spec 7243 5 7244
spec 12612 364 12613
refl 12607
law 12615
subst 12610 12606 12537 12614 12616
spec 7253 12260 7254
subst 12605 12607 12538 12617 12618
+ 364 13
+ 112 12620
+ 512 6784
+ 127 12622
= 12623 128
= 12622 1
+ 1 475
+ 5 6615
= 12627 8
refl 12626
law 12629
subst 12628 475 12260 12370 12630
spec 12564 5 12570
subst 12625 12626 12601 12631 12632
refl 12621
law 12634
subst 12624 12620 12601 12633 12635
+ 12598 1
+ 127 4284
= 12637 12638
+ 475 1
= 12640 7240
all 12641
spec 23 112 1493
spec 12642 364 12643
spec 12639 13 12644
subst 12600 12621 12602 12636 12645
subst 12600 12602 12538 12619 12646
+ 12536 8
+ 12598 18
= 12649 12637
refl 12648
law 12651
subst 12650 8 13 7042 12652
+ 1 18
= 12531 12654
refl 12528
law 12656
subst 12655 12516 12536 12558 12657
subst 12535 12648 12597 12653 12658
subst 12535 12597 12538 12647 12659
subst 12535 12538 12539 12596 12660
subst 12534 113 17 12251 12661
subst 12532 475 127 12241 12662
mp 12529 12530 12663
intro 12664
mp 12527 1493 12665
intro 12666
gen 12667
mp 116 1493 12668
intro 12669
dne 12670
mp 12521 1493 12671
intro 12672
gen 12673
mp 131 1493 12674
intro 12675
dne 12676
intro 12677
intro 12678
gen 12679
gen 12680
gen 12681
gen 12682
mp 145 12515 12683
intro 12684
= 7251 17
spec 11582 8 1493
+ 364 18
= 12688 1
= 12688 13
= 1 4212
subst 12691 4362 112 1493 4369
subst 2524 112 4362 12692 2526
+ 1 12182
+ 4212 5
= 1 12695
= 12695 1
+ 4567 5
= 12698 1
+ 5 5584
spec 32 127 7100
+ 17 475
= 12702 25
spec 7007 1 7008
refl 7252
law 12705
subst 12703 128 5584 12704 12706
+ 4567 1
+ 17 1822
= 12708 12709
spec 6732 127 6733
spec 12710 1 12711
subst 12699 7252 12700 12707 12712
subst 12699 12700 12694 12701 12713
= 12695 13
spec 7007 5 7008
refl 7560
law 12717
subst 12715 4362 12182 12716 12718
subst 12697 12191 12694 12714 12719
subst 12696 7560 12694 12720 12718
+ 127 13
+ 364 6784
= 12723 1
+ 5 4212
= 12725 8
refl 12589
law 12727
subst 12726 4362 12182 12716 12728
all 12564
spec 34 127 1493
spec 12730 1 12731
spec 7242 5 12732
subst 12724 12589 12694 12729 12733
= 12688 1822
refl 7251
law 12736
subst 12735 8 13 7042 12737
subst 12689 12722 12694 12734 12738
subst 12689 12694 7560 12721 12739
subst 12690 4362 112 12693 12740
subst 12689 113 17 12251 12741
mp 12686 12687 12742
intro 12743
mp 11584 1493 12744
intro 12745
gen 12746
mp 116 1493 12747
intro 12748
dne 12749
mp 6288 1493 12750
intro 12751
gen 12752
mp 116 1493 12753
intro 12754
dne 12755
intro 12756
intro 12757
gen 12758
gen 12759
gen 12760
mp 126 12685 12761
intro 12762
= 9443 1
spec 106 0 1493
= 9445 1
subst 12766 5 1 1493 9449
mp 12764 12765 12767
intro 12768
intro 12769
gen 12770
gen 12771
mp 111 12763 12772
intro 12773
= 9470 193
spec 100 51 1493
= 1 6
subst 12777 193 216 9489 11978
subst 9474 216 193 12778 9472
mp 12775 12776 12779
intro 12780
gen 12781
mp 103 12774 12782
intro 12783
spec 95 1 1493
spec 3 1 1493
mp 3 12785 12786
intro 12787
gen 12788
mp 98 12784 12789
intro 12790
= 9475 1
spec 90 0 1493
mp 12792 12793 9479
intro 12794
gen 12795
mp 93 12791 12796
intro 12797
* 69 193
* 5 193
* 17 12800
= 12799 12801
imp 84 12802
all 12803
* 59 0
* 1 0
* 5 12806
= 12805 12807
ind 84
* 69 0
= 12810 1
* 5 0
* 17 0
= 12813 70
= 1 12812
mul0 1
law 12816
refl 12806
law 12818
subst 12815 12806 0 12817 12819
refl 12812
law 12821
subst 12814 0 12806 12820 12822
= 1 12813
mul0 5
law 12825
subst 12824 12812 0 12826 12822
subst 2477 12812 12807 12823 12827
mul0 59
law 12829
subst 12811 0 12807 12828 12830
mp 12808 12809 12831
* 348 6
= 12833 1
+ 82 69
* 348 5
+ 12836 348
= 12837 1
+ 83 69
+ 10163 348
= 12840 1
+ 59 5
* 17 12842
+ 69 17
* 112 12844
= 12845 238
* 17 6
= 1 12847
mulS 5 1
law 12849
refl 12800
law 12851
subst 12848 12800 12842 12850 12852
refl 12843
law 12854
subst 12846 12842 12800 12853 12855
= 1 12845
+ 69 1
* 112 12858
+ 10163 238
= 12859 12860
spec 7696 59 7697
spec 12861 5 12862
subst 12857 12843 12839 12863 12855
subst 12841 12843 12801 12856 12864
= 12837 9227
refl 12835
law 12867
subst 12866 82 83 1493 12868
subst 12838 12839 12801 12865 12869
mulS 69 1
law 12871
subst 12834 12835 12801 12870 12872
intro 12873
gen 12874
mp 12804 12832 12875
gen 12876
gen 12877
mp 87 12798 12878
intro 12879
+ 112 17
* 12881 5
= 12882 1
* 1 18
* 5 12881
= 12885 1
+ 8830 64
+ 7468 7492
= 12888 1
+ 70 64
+ 148 7492
+ 148 1
= 12891 12892
spec 66 1 1493
spec 65 5 12894
refl 12890
law 12896
subst 12893 64 59 12895 12897
+ 1 7492
= 12888 12899
spec 65 17 12894
refl 12887
law 12902
subst 12900 8830 70 12901 12903
subst 12889 12890 77 12898 12904
* 5 113
+ 7468 59
= 12906 12907
spec 73 17 6880
spec 12908 5 12909
subst 12886 12887 77 12905 12910
* 12881 1
* 1 12881
= 12912 12913
spec 66 18 1493
spec 12914 1 12915
subst 12883 12884 77 12911 12916
gen 12917
gen 12918
gen 12919
mp 81 12880 12920
intro 12921
* 17 12002
* 17 193
+ 69 12924
= 12923 12925
imp 72 12926
all 12927
* 5 9475
+ 59 12812
= 12929 12930
ind 72
* 17 9443
= 12933 1
= 69 1
+ 59 0
+ 69 0
= 12937 12858
refl 12936
law 12939
subst 12938 0 12812 12827 12940
= 1 12937
add0 59
law 12943
subst 12942 12936 59 12944 12940
subst 12935 12936 12930 12941 12945
= 12933 70
refl 12929
law 12948
subst 12947 9475 1 9479 12949
subst 12934 59 12930 12946 12950
mp 12931 12932 12951
* 112 12016
= 12953 1
* 17 9
s 18
* 112 12956
= 12957 1
+ 68 17
* 112 18
+ 12960 112
= 12961 1
+ 71 17
+ 348 148
+ 12964 112
= 12965 1
+ 70 17
+ 69 12967
+ 148 112
+ 348 12969
+ 348 1
= 12970 12971
* 112 6
= 1 12973
mulS 17 1
law 12975
refl 12924
law 12977
subst 12974 12924 12967 12976 12978
refl 12968
law 12980
subst 12972 12967 12924 12979 12981
+ 12964 1
+ 348 12892
= 12983 12984
+ 7463 5
+ 12986 1
+ 7463 8
= 12987 12988
all 12989
spec 23 69 1493
spec 12990 70 12991
spec 12985 17 12992
subst 12966 12968 12925 12982 12993
= 12961 4570
refl 12959
law 12996
subst 12995 68 71 1493 12997
subst 12962 12963 12925 12994 12998
mulS 17 8
law 13000
subst 12958 12959 12925 12999 13001
= 12953 238
addS 5 1
law 13004
refl 12923
law 13006
subst 13003 12002 9 13005 13007
subst 12954 12955 12925 13002 13008
intro 13009
gen 13010
mp 12928 12952 13011
gen 13012
gen 13013
mp 75 12922 13014
intro 13015
= 12800 11025
imp 65 13017
all 13018
= 12806 48
ind 65
= 12812 1
* 0 5
= 1 13023
spec 49 1 1493
refl 48
law 13026
subst 13024 48 0 13025 13027
subst 13022 0 48 13028 12817
mp 13020 13021 13029
= 12847 1
= 12844 1
+ 64 5
* 6 17
= 1 13034
spec 62 1 1493
spec 61 5 13036
refl 11025
law 13038
subst 13035 11025 13033 13037 13039
= 12844 42
refl 12842
law 13042
subst 13041 59 64 1493 13043
subst 13032 13033 11025 13040 13044
subst 13031 12842 11025 13045 12850
intro 13046
gen 13047
mp 13019 13030 13048
gen 13049
mp 67 13016 13050
intro 13051
* 6 193
+ 12800 193
= 13053 13054
imp 61 13055
all 13056
+ 12806 0
= 11149 13058
ind 61
= 11153 1
+ 12812 0
= 1 13062
add0 12806
law 13064
refl 13058
law 13066
subst 13063 13058 12806 13065 13067
subst 2477 12806 13058 13068 12820
subst 13061 0 13058 13069 11157
mp 13059 13060 13070
* 168 6
= 13072 1
+ 9698 168
= 13074 1
+ 60 6
+ 69 5
+ 13077 168
= 13078 1
+ 60 5
s 13080
+ 13077 17
s 13082
= 13083 1
+ 12842 1
s 13085
+ 12844 5
s 13087
= 13088 1
+ 12842 193
+ 12844 6
= 13091 12004
refl 13090
law 13093
subst 13092 12842 12800 12853 13094
= 1 13091
addS 12842 1
law 13097
subst 13096 13090 13086 13098 13094
subst 13089 13090 13054 13095 13099
= 13083 193
+ 13077 1
+ 12858 5
= 13102 13103
+ 445 1
+ 12971 5
= 13105 13106
all 13107
spec 29 59 1493
spec 13108 1 13109
spec 13104 5 13110
refl 13081
law 13112
subst 13101 13080 13085 13111 13113
subst 13084 13086 13054 13100 13114
addS 60 5
law 13116
subst 13079 13081 13054 13115 13117
= 13074 12008
subst 13119 58 60 1493 11278
subst 13075 13076 13054 13118 13120
mulS 6 1
law 13122
subst 13073 11276 13054 13121 13123
intro 13124
gen 13125
mp 13057 13071 13126
gen 13127
mp 63 13052 13128
intro 13129
* 51 193
= 13131 193
imp 56 13132
all 13133
* 51 0
= 13135 0
ind 56
mul0 51
law 13138
mp 13136 13137 13139
* 51 6
= 13141 1
+ 55 51
+ 7301 51
= 13144 1
+ 55 0
s 13146
+ 7301 0
s 13148
= 13149 1
s 55
s 7301
= 13152 193
refl 13151
law 13154
subst 13153 55 1 1493 13155
= 13149 193
add0 55
law 13158
refl 13147
law 13160
subst 13157 13146 55 13159 13161
subst 13150 13151 193 13156 13162
addS 55 0
law 13164
subst 13145 13147 193 13163 13165
mulS 51 1
law 13167
subst 13142 13143 193 13166 13168
intro 13169
gen 13170
mp 13134 13140 13171
mp 57 13130 13172
intro 13173
= 6826 1
+ 12806 1
+ 12812 5
= 13177 1
= 13177 13
refl 13176
law 13180
subst 13179 12806 0 12817 13181
subst 13178 2 1 12786 13182
mulS 1 0
law 13184
subst 13175 13176 1 13183 13185
gen 13186
mp 54 13174 13187
intro 13188
* 0 193
= 13190 0
imp 49 13191
all 13192
* 0 0
= 13194 0
ind 49
mul0 0
law 13197
mp 13195 13196 13198
* 0 6
= 13200 1
+ 48 0
+ 13023 0
= 13203 1
add0 48
law 13205
subst 13204 48 0 1493 13206
mulS 0 1
law 13208
subst 13201 13202 0 13207 13209
intro 13210
gen 13211
mp 13193 13199 13212
mp 50 13189 13213
intro 13214
= 113 25
imp 13216 1837
= 128 8
= 127 5
imp 13218 13219
all 13220
spec 40 17 1493
spec 13221 5 13222
spec 13217 1 13223
= 135 1
= 12064 1
spec 14 5 9471
subst 13226 13 8 13227 1493
subst 13225 42 8 13228 12100
mp 36 13224 13229
intro 13230
gen 13231
gen 13232
gen 13233
mp 47 13215 13234
intro 13235
+ 17 193
= 13237 12002
imp 13238 37
imp 38 13239
all 13240
= 9443 9475
imp 13242 104
ind 38
subst 12766 9475 1 9479 1493
subst 1540 9443 1 13245 12021
intro 13246
mp 13243 13244 13247
= 12059 9
inj 25 8
law 13250
+ 112 6
= 13252 1
subst 13253 12002 9 13005 1493
= 1 13252
addS 17 1
law 13256
refl 13237
law 13258
subst 13255 13237 12059 13257 13259
subst 12062 13237 9 13254 13260
mp 13249 13251 13261
mp 36 1493 13262
intro 13263
intro 13264
gen 13265
mp 13241 13248 13266
gen 13267
gen 13268
mp 41 13236 13269
intro 13270
+ 112 18
= 13272 1
+ 12881 5
= 13274 1
+ 6784 1
+ 17 112
+ 13277 1
= 13278 7538
spec 6732 17 6733
spec 13279 1 13280
= 13274 13
spec 4571 5 4572
refl 19
law 13284
subst 13282 18 6784 13283 13285
subst 13275 13276 31 13281 13286
= 1 13274
+ 12881 1
= 13289 7537
spec 7562 5 7563
spec 13290 1 13291
subst 13288 19 20 13292 13285
subst 13273 19 31 13287 13293
gen 13294
gen 13295
gen 13296
mp 35 13271 13297
intro 13298
+ 17 13
+ 135 17
= 1 13301
spec 7562 1 7563
spec 6731 5 13303
refl 26
law 13305
subst 13302 26 13300 13304 13306
= 13272 113
refl 20
law 13309
subst 13308 8 13 7042 13310
subst 13273 13300 26 13307 13311
subst 13275 20 26 13312 13292
gen 13313
gen 13314
gen 13315
mp 30 13299 13316
intro 13317
+ 18 193
+ 17 12002
= 13319 13320
imp 21 13321
all 13322
+ 8 0
+ 5 9475
= 13324 13325
ind 21
+ 18 0
= 13328 1
= 18 25
= 1 9443
refl 9475
law 13332
subst 13331 9475 1 9479 13333
refl 8
law 13335
subst 13330 1 9475 13334 13336
add0 8
law 13338
subst 13329 8 13325 13337 13339
mp 13326 13327 13340
+ 12881 6
= 13342 1
s 19
s 13274
= 13345 1
s 20
s 13272
= 13348 1
+ 17 9
+ 112 12956
= 13351 113
= 1 12016
subst 13353 12002 9 13005 12032
refl 13350
law 13355
subst 13352 9 12002 13354 13356
= 1 13351
addS 17 8
law 13359
subst 13358 13350 13347 13360 13356
subst 13349 13350 13320 13357 13361
= 13345 193
refl 13344
law 13364
subst 13363 19 20 1493 13365
subst 13346 13347 13320 13362 13366
addS 18 1
law 13368
subst 13343 13344 13320 13367 13369
intro 13370
gen 13371
mp 13323 13341 13372
gen 13373
gen 13374
mp 24 13318 13375
intro 13376
= 12002 9413
imp 14 13378
all 13379
= 9475 2
ind 14
+ 0 5
= 1 13383
refl 2
law 13385
subst 13384 2 1 12786 13386
subst 12764 1 2 13387 9479
mp 13381 13382 13388
= 12956 1
s 13
= 1 9416
spec 11 1 1493
spec 10 5 13393
subst 13392 9413 13391 13394 9491
= 12956 193
refl 9
law 13397
subst 13396 8 13 1493 13398
subst 13390 13391 9413 13395 13399
subst 12017 9 9413 13400 13005
intro 13401
gen 13402
mp 13380 13389 13403
gen 13404
mp 16 13377 13405
intro 13406
+ 6 193
s 12002
= 13408 13409
imp 10 13410
all 13411
+ 193 0
= 13413 9476
ind 10
+ 6 0
= 13416 1
subst 11955 1 9475 13334 11978
add0 193
law 13419
subst 13417 193 9476 13418 13420
mp 13414 13415 13421
+ 168 6
= 13423 1
s 7
s 9419
= 13426 1
s 9
s 12956
= 13429 193
refl 13428
law 13431
subst 13430 9 12002 13354 13432
= 13426 193
refl 13425
law 13435
subst 13434 7 9 1493 13436
subst 13427 13428 13409 13433 13437
addS 6 1
law 13439
subst 13424 13425 13409 13438 13440
intro 13441
gen 13442
mp 13412 13422 13443
gen 13444
mp 12 13407 13445
intro 13446
+ 0 193
= 13448 193
imp 3 13449
all 13450
+ 0 0
= 13452 0
ind 3
add0 0
law 13455
mp 13453 13454 13456
+ 0 6
= 13458 1
s 2
s 13383
= 13461 193
refl 13460
law 13463
subst 13462 2 1 1493 13464
addS 0 1
law 13466
subst 13459 13460 193 13465 13467
intro 13468
gen 13469
mp 13451 13457 13470
mp 4 13447 13471"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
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
    (link Peanis.Theory.pa target part7.rest 6 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n9 + n10) = (Nat.succ 0)) → False)) → False))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + n11) = n6) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((n10 + n11) = n9) → False)) → False))))))) → (((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n7) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)) → False)) → False) → False)) → False) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n7) → False)) → False))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7))))) → (((∀ n6 : Nat, (((n5 + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → ((n7 = n8) → False))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7)))))) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9))))) → (((∀ n8 : Nat, (((n5 + n8) = n4) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n10)) → False)) → False) → False)) → False) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)) → False)) → False) → False)) → False) → (n6 = n7)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n9 + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False))))))) → (((∀ n9 : Nat, (((n5 + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)) → False)) → False) → False)) → False) → ((n10 = n11) → False))))))) → (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n5) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n7) → False)) → False)))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)) → False)) → False) → False)) → False) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8)))))) → (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)) → False)) → False) → False)) → False) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)) → False)) → False) → False)) → False) → (n7 = n8)))))) → (n5 = n6)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)) → False)) → False) → False)) → False))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)) → False)) → False) → False)) → False))))) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n7) * n5))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = 0)) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, ((n9 + n10) = (Nat.succ 0))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (Nat.succ n10))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ n9)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (Nat.succ n9))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, ((n8 + n11) = n6)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (∃ n11 : Nat, ((n10 + n11) = n9)))))))) → ((∃ n8 : Nat, ((n7 + n8) = n6)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n7)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n10)))) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n9)))) → (n8 = n9)))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (∃ n8 : Nat, (((Nat.succ 0) + n8) = n7)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → (n6 = n7))))) → ((∃ n6 : Nat, ((n5 + n6) = n4)) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n5)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → ((n7 = n8) → False))))))) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)))) → (n6 = n7)))))) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n4))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)))) → (n8 = n9))))) → ((∃ n8 : Nat, ((n5 + n8) = n4)) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n10)))) → ((n9 = n10) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n9)))) → (n8 = n9)))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n7)))) → (n6 = n7)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n9 + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (∃ n12 : Nat, ((n11 + n12) = n10)))))))) → ((∃ n9 : Nat, ((n5 + n9) = n4)) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + n11)))) → ((n10 = n11) → False))))))) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n5)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → (∃ n9 : Nat, (((Nat.succ n8) + n9) = n7))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, ((n5 + n7) = n4)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)))) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + n8)))) → (n7 = n8)))))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n9)))) → ((n8 = n9) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n8)))) → (n7 = n8)))))) → (n5 = n6)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)))))))) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n7) * n5))) + n9)))) → (n8 = n9))))))))))))))))))))))) :=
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
