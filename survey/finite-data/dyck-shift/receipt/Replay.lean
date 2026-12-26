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
v n11
* 24 82
s 83
= 32 84
imp 85 10
all 86
imp 87 10
v n12
* 2 84
+ 90 6
= 89 91
imp 92 10
all 93
imp 94 10
imp 95 10
imp 88 96
imp 97 10
s 24
v n9
* 99 100
s 101
= 32 102
imp 103 10
all 104
imp 105 10
v n10
* 2 102
+ 108 6
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
imp 98 116
imp 30 117
all 118
all 119
imp 49 116
imp 30 121
all 122
all 123
= 3 4
imp 125 10
all 126
imp 127 10
* 1 100
s 129
= 25 130
imp 131 10
all 132
imp 133 10
* 2 130
+ 135 14
= 107 136
imp 137 10
all 138
imp 139 10
imp 140 10
imp 134 141
imp 142 10
v n5
* 1 144
s 145
= 32 146
imp 147 10
all 148
imp 149 10
* 2 146
+ 151 6
= 26 152
imp 153 10
all 154
imp 155 10
imp 156 10
imp 150 157
imp 158 10
= 6 2
imp 159 160
imp 143 161
imp 128 162
imp 124 163
imp 120 164
all 165
all 166
all 167
all 168
all 169
all 170
all 171
all 172
all 173
all 174
imp 175 10
imp 81 176
imp 177 10"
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
* 168 717
s 718
= 7 719
imp 720 89
all 721
imp 722 89
v n12
* 1 719
+ 725 5
= 724 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 723 731
imp 732 89
s 168
v n9
* 734 735
s 736
= 7 737
imp 738 89
all 739
imp 740 89
v n10
* 1 737
+ 743 5
= 742 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 741 749
imp 750 89
imp 733 751
imp 683 752
all 753
all 754
imp 699 751
imp 683 756
all 757
all 758
= 665 127
imp 760 89
all 761
imp 762 89
* 283 735
s 764
= 169 765
imp 766 89
all 767
imp 768 89
* 1 765
+ 770 17
= 742 771
imp 772 89
all 773
imp 774 89
imp 775 89
imp 769 776
imp 777 89
= 7 384
imp 779 89
all 780
imp 781 89
* 1 384
+ 783 5
= 512 784
imp 785 89
all 786
imp 787 89
imp 788 89
imp 782 789
imp 790 89
imp 791 104
imp 778 792
imp 763 793
imp 759 794
imp 755 795
all 796
all 797
all 798
all 799
all 800
all 801
all 802
all 803
all 804
all 805
hyp
mp 716 807 807
mp 806 808 807
intro 809
intro 810
s 283
* 812 519
s 813
= 7 814
imp 815 89
all 816
imp 817 89
* 1 814
+ 819 5
= 690 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 818 825
imp 826 89
= 169 814
imp 828 89
all 829
imp 830 89
+ 819 17
= 690 832
imp 833 89
all 834
imp 835 89
imp 836 89
imp 831 837
imp 838 89
s 561
* 840 690
s 841
= 665 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 112
= 735 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
= 7 842
imp 856 89
all 857
imp 858 89
+ 847 5
= 735 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 859 865
imp 866 89
= 17 1
imp 867 868
imp 855 869
s 563
* 871 735
s 872
= 169 873
imp 874 89
all 875
imp 876 89
* 1 873
+ 878 17
= 742 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 877 884
imp 885 89
= 7 873
imp 887 89
all 888
imp 889 89
+ 878 5
= 742 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 890 896
imp 897 89
imp 898 104
imp 886 899
all 900
* 283 742
s 902
= 169 903
imp 904 89
all 905
imp 906 89
* 1 903
+ 908 17
= 717 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 907 914
imp 915 89
= 7 903
imp 917 89
all 918
imp 919 89
+ 908 5
= 717 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 104
imp 916 929
all 930
all 931
= 724 462
imp 933 89
all 934
imp 935 89
imp 936 89
imp 460 937
imp 938 89
= 724 617
imp 940 89
all 941
imp 942 89
imp 943 89
imp 616 944
imp 945 89
imp 946 104
imp 939 947
all 948
all 949
all 950
spec 630 519 807
spec 951 512 952
spec 932 168 953
spec 901 5 954
spec 870 1 955
= 562 364
imp 957 89
all 958
imp 959 89
* 561 742
s 961
= 7 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 5
= 717 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 867
imp 960 976
spec 754 17 807
spec 977 5 978
mp 763 979 807
mp 778 980 807
mp 839 956 981
* 561 512
s 983
= 7 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 5
= 519 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
imp 997 867
imp 960 998
spec 758 17 807
spec 999 1 1000
mp 763 1001 807
mp 791 1002 807
mp 827 982 1003
intro 1004
intro 1005
intro 1006
intro 1007
intro 1008
gen 1009
gen 1010
gen 1011
gen 1012
gen 1013
gen 1014
gen 1015
gen 1016
gen 1017
gen 1018
mp 806 811 1019
intro 1020
imp 363 268
imp 229 1022
all 1023
+ 364 17
+ 1025 1
= 1026 5
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1024 1031
imp 1032 89
imp 1033 89
imp 229 1034
imp 1035 89
imp 1036 89
all 1037
+ 512 112
+ 1039 1
= 1040 5
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 271 1045
imp 1046 89
imp 1047 89
imp 229 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
spec 281 113 807
spec 1053 5 1054
* 563 5
s 1056
= 562 1057
imp 1058 89
all 1059
imp 1060 89
* 1 1057
+ 1062 127
= 17 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
= 169 519
imp 1071 89
all 1072
imp 1073 89
* 168 690
s 1075
= 7 1076
imp 1077 89
all 1078
imp 1079 89
* 1 1076
+ 1081 5
= 735 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1080 1087
imp 1088 89
imp 1089 325
imp 1074 1090
all 1091
all 1092
imp 1093 89
imp 1070 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 699 650
imp 683 1103
all 1104
all 1105
imp 1106 89
all 1107
+ 364 1
= 1109 5
imp 1110 89
all 1111
imp 1112 89
= 8 364
imp 1114 89
all 1115
imp 1116 89
imp 1117 268
imp 229 1118
all 1119
+ 512 1
= 1121 5
imp 1122 89
all 1123
imp 1124 89
imp 1089 650
imp 1074 1126
all 1127
all 1128
imp 1129 89
all 1130
imp 1131 89
imp 1125 1132
imp 1120 1133
imp 229 1134
+ 519 1
= 1136 5
imp 1137 89
all 1138
imp 1139 89
* 168 735
s 1141
= 7 1142
imp 1143 89
all 1144
imp 1145 89
* 1 1142
+ 1147 5
= 742 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1146 1153
imp 1154 89
imp 1155 650
imp 511 1156
all 1157
all 1158
imp 1159 89
all 1160
imp 1161 89
imp 1140 1162
imp 271 1163
imp 229 1164
all 1165
+ 690 1
= 1167 5
imp 1168 89
all 1169
imp 1170 89
= 717 521
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 518 1176
imp 1177 89
imp 1178 650
imp 511 1179
all 1180
all 1181
imp 1182 89
all 1183
imp 1184 89
imp 1171 1185
imp 271 1186
imp 229 1187
all 1188
all 1189
spec 663 127 807
spec 1190 112 1191
spec 1166 17 1192
spec 1135 1 1193
mp 229 1194 807
mp 1024 1195 807
= 1109 1025
imp 1197 89
all 1198
imp 1199 89
= 1121 1039
imp 1201 89
all 1202
imp 1203 89
imp 1044 1125
imp 1204 1205
= 1136 17
imp 1207 89
all 1208
imp 1209 89
imp 108 1140
imp 1210 1211
all 1212
+ 127 5
spec 125 127 807
spec 1213 1214 1215
spec 1206 1 1216
= 1214 1214
spec 1198 5 807
refl 1214
law 1220
mp 1218 1219 1221
intro 1222
mp 1200 1217 1223
mp 1030 1224 807
mp 1113 1196 1225
+ 563 1
s 512
* 1228 5
s 1229
= 1227 1230
imp 1231 89
all 1232
imp 1233 89
* 1 1230
+ 1235 364
= 17 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1234 1241
imp 1242 89
= 169 690
imp 1244 89
all 1245
imp 1246 89
imp 1155 325
imp 1247 1248
all 1249
all 1250
imp 1251 89
imp 1243 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
* 563 112
s 1261
= 562 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 127
= 5 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
= 7 381
imp 1276 89
all 1277
imp 1278 89
* 1 381
+ 1280 5
= 127 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1279 1286
imp 1287 89
= 112 1281
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1279 1293
imp 1294 89
imp 1288 1295
imp 1074 1296
all 1297
all 1298
imp 1299 89
imp 1275 1300
imp 1301 89
imp 1302 89
all 1303
imp 1117 416
imp 229 1305
all 1306
= 8 512
imp 1308 89
all 1309
imp 1310 89
imp 1311 497
imp 229 1312
all 1313
* 1228 127
s 1315
= 169 1316
imp 1317 89
all 1318
imp 1319 89
* 1 1316
+ 1321 17
= 5 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1320 1327
imp 1328 89
= 364 521
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 518 1334
imp 1335 89
imp 1336 535
imp 1247 1337
all 1338
all 1339
imp 1340 89
imp 1329 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 264 1346
imp 1314 1347
imp 493 1348
imp 264 368
imp 229 1350
all 1351
= 169 384
imp 1353 89
all 1354
imp 1355 89
+ 783 17
= 5 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1356 1362
imp 1363 89
= 512 692
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 689 1369
imp 1370 89
= 112 692
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 689 1376
imp 1377 89
imp 1371 1378
imp 511 1379
all 1380
all 1381
imp 1382 89
imp 1364 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 363 1388
imp 1352 1389
imp 359 1390
all 1391
spec 551 1 807
spec 550 5 1393
spec 1392 112 1394
spec 1349 17 1395
mp 225 1396 807
mp 1307 1397 807
= 1040 17
imp 1399 89
all 1400
imp 1401 89
= 113 1039
imp 1403 89
all 1404
imp 1405 89
+ 519 127
= 128 1407
imp 1408 89
all 1409
imp 1410 89
+ 1407 1
= 1412 5
imp 1413 89
all 1414
imp 1415 89
imp 1416 635
imp 1411 1417
= 1109 17
imp 1419 89
all 1420
imp 1421 89
imp 108 1113
imp 1422 1423
all 1424
spec 125 17 807
spec 1425 1025 1426
spec 1418 5 1427
+ 17 364
= 1429 1025
spec 1404 364 807
+ 1 112
= 113 1432
spec 15 17 807
spec 1433 364 1434
mp 1430 1431 1435
intro 1436
mp 1406 1428 1437
mp 1402 1438 807
mp 117 1398 1439
+ 1228 1
s 519
* 1442 5
s 1443
= 1441 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 512
= 17 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
= 169 735
imp 1458 89
all 1459
imp 1460 89
* 168 742
s 1462
= 7 1463
imp 1464 89
all 1465
imp 1466 89
* 1 1463
+ 1468 5
= 717 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1467 1474
imp 1475 89
imp 1476 325
imp 1461 1477
all 1478
all 1479
imp 1480 89
imp 1457 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
spec 1487 1 807
imp 1089 1295
imp 1074 1491
all 1492
all 1493
imp 1494 89
imp 1275 1495
imp 1496 89
spec 1255 17 807
mp 1275 807 807
= 665 690
imp 1500 89
all 1501
imp 1502 89
* 283 512
s 1504
= 7 1505
imp 1506 89
all 1507
imp 1508 89
* 1 1505
+ 1510 5
= 364 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1509 1516
imp 1517 89
= 127 1511
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1509 1523
imp 1524 89
imp 1518 1525
imp 1503 1526
= 364 692
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 689 1532
imp 1533 89
imp 1371 1534
imp 1461 1535
all 1536
spec 1537 5 807
spec 1527 1 1538
mp 1074 1539 807
= 7 765
imp 1541 89
all 1542
imp 1543 89
+ 770 5
= 742 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1544 1550
imp 1551 89
imp 1552 1518
imp 1503 1553
imp 1476 1371
imp 1461 1555
all 1556
spec 1557 5 807
spec 1554 1 1558
mp 1074 1559 807
mp 1089 1560 807
mp 1288 1540 1561
intro 1562
intro 1563
gen 1564
gen 1565
mp 1494 1499 1566
intro 1567
mp 1497 1498 1568
intro 1569
mp 1257 1490 1570
intro 1571
intro 1572
mp 1299 807 807
intro 1574
intro 1575
mp 1301 807 1576
intro 1577
dne 1578
mp 1299 1573 1579
intro 1580
intro 1499
intro 1582
mp 1301 807 1583
intro 1584
dne 1585
mp 1275 1581 1586
intro 1587
mp 1302 1588 807
mp 1489 807 1589
intro 1590
gen 1591
mp 1304 1440 1592
intro 1593
dne 1594
mp 1260 807 1595
intro 1596
gen 1597
mp 1108 1226 1598
intro 1599
dne 1600
intro 1601
mp 1030 807 807
intro 1603
intro 1604
mp 1032 807 1605
intro 1606
dne 1607
mp 1030 1602 1608
intro 1609
mp 1024 807 807
intro 1611
intro 1612
mp 1032 807 1613
intro 1614
dne 1615
mp 1024 1610 1616
intro 1617
mp 1033 807 807
intro 1619
intro 1620
mp 1035 807 1621
intro 1622
dne 1623
mp 1033 1618 1624
intro 1625
mp 229 807 807
intro 1627
intro 1628
mp 1035 807 1629
intro 1630
dne 1631
mp 229 1626 1632
intro 1633
mp 1036 1634 807
mp 1102 807 1635
intro 1636
gen 1637
mp 1038 1055 1638
intro 1639
dne 1640
gen 1641
gen 1642
gen 1643
gen 1644
mp 716 1021 1645
intro 1646
= 169 127
imp 1648 89
all 1649
imp 1650 89
imp 699 1295
imp 1651 1652
all 1653
all 1654
imp 1655 89
all 1656
imp 1657 89
imp 264 1658
all 1659
= 25 17
imp 1661 89
all 1662
imp 1663 89
spec 1659 5 807
spec 92 5 807
mp 1664 1665 1666
intro 1667
= 169 561
imp 1669 89
all 1670
imp 1671 89
imp 1672 1652
all 1673
all 1674
imp 1675 89
all 1676
imp 1677 89
imp 423 1678
imp 1659 1679
all 1680
= 2 17
imp 1682 89
all 1683
imp 1684 89
= 169 0
imp 1686 89
all 1687
imp 1688 89
imp 1689 651
all 1690
all 1691
imp 1692 89
all 1693
imp 1694 89
imp 1685 1695
ind 1659
= 512 1281
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1279 1702
imp 1703 89
= 0 318
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 307 1709
imp 1710 89
imp 1704 1711
imp 1689 1712
all 1713
all 1714
spec 1693 0 807
= 169 17
imp 1717 89
all 1718
imp 1719 89
spec 181 5 807
= 665 0
imp 1722 89
all 1723
imp 1724 89
= 665 5
imp 1726 89
all 1727
imp 1728 89
imp 97 1729
imp 1725 1730
= 562 17
imp 1732 89
all 1733
imp 1734 89
= 562 5
imp 1736 89
all 1737
imp 1738 89
imp 108 1739
imp 1735 1740
all 1741
spec 125 6 807
spec 1742 0 1743
spec 1731 5 1744
mp 1689 1745 807
spec 97 5 807
mp 1685 1746 1747
mp 1720 1721 1748
intro 1749
dne 1750
intro 1751
intro 1752
gen 1753
gen 1754
mp 1715 1716 1755
intro 1756
intro 1757
mp 1696 1697 1758
mp 264 807 807
= 169 563
imp 1761 89
all 1762
imp 1763 89
imp 1089 535
imp 1764 1765
all 1766
all 1767
imp 1768 89
all 1769
imp 1770 89
= 519 1511
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1509 1776
imp 1777 89
imp 1778 89
all 1779
imp 699 89
all 1781
imp 1782 89
= 735 318
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 307 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
all 1793
spec 335 364 807
spec 1794 127 1795
spec 1783 5 1796
= 169 1228
imp 1798 89
all 1799
imp 1800 89
imp 1155 1378
imp 1801 1802
all 1803
all 1804
imp 1805 89
all 1806
imp 1807 89
* 561 364
s 1809
= 169 1810
imp 1811 89
all 1812
imp 1813 89
* 1 1810
+ 1815 17
= 5 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
imp 1534 1378
imp 683 1824
all 1825
all 1826
imp 1827 89
imp 1823 1828
imp 1829 89
imp 1830 89
all 1831
= 216 364
imp 1833 89
all 1834
imp 1835 89
= 59 512
imp 1837 89
all 1838
imp 1839 89
imp 1117 1840
imp 229 1841
all 1842
* 563 512
s 1844
= 169 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 17
= 5 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
= 512 1082
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1080 1863
imp 1864 89
= 112 1082
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1080 1870
imp 1871 89
imp 1865 1872
imp 1074 1873
all 1874
all 1875
imp 1876 89
imp 1858 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1117 1882
imp 1843 1883
imp 1836 1884
= 216 512
imp 1886 89
all 1887
imp 1888 89
= 59 519
imp 1890 89
all 1891
imp 1892 89
imp 264 1893
imp 229 1894
all 1895
* 283 519
s 1897
= 169 1898
imp 1899 89
all 1900
imp 1901 89
* 1 1898
+ 1903 17
= 5 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1902 1909
imp 1910 89
= 519 1148
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1146 1916
imp 1917 89
= 112 1148
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1146 1923
imp 1924 89
imp 1918 1925
imp 511 1926
all 1927
all 1928
imp 1929 89
imp 1911 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1311 1935
imp 1896 1936
imp 1889 1937
all 1938
= 690 521
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 518 1944
imp 1945 89
imp 1946 535
imp 511 1947
all 1948
all 1949
imp 1950 89
imp 507 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 264 1956
imp 500 1957
imp 493 1958
all 1959
all 1960
spec 551 5 807
spec 1961 112 1962
spec 1939 17 1963
spec 1885 1 1964
mp 359 1965 807
= 8 519
imp 1967 89
all 1968
imp 1969 89
imp 1970 1840
imp 229 1971
spec 1972 1 807
mp 229 1973 807
= 128 512
imp 1975 89
all 1976
imp 1977 89
= 25 364
imp 1979 89
all 1980
imp 1981 89
imp 1113 108
imp 1982 1983
spec 125 1 807
spec 124 112 1985
spec 1984 364 1986
mp 363 1987 807
mp 1978 1988 807
mp 1311 1974 1989
intro 1990
intro 1991
gen 1992
mp 371 1966 1993
= 1136 127
imp 1995 89
all 1996
imp 1997 89
= 25 690
imp 1999 89
all 2000
imp 2001 89
imp 1171 108
imp 2002 2003
spec 124 512 1985
spec 2004 112 2005
* 561 519
s 2007
= 7 2008
imp 2009 89
all 2010
imp 2011 89
* 1 2008
+ 2013 5
= 690 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
= 8 690
imp 2022 89
all 2023
imp 2024 89
imp 2021 2025
= 8 735
imp 2027 89
all 2028
imp 2029 89
imp 1089 2030
all 2031
= 742 318
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 307 2037
imp 2038 89
= 8 742
imp 2040 89
all 2041
imp 2042 89
imp 2039 2043
all 2044
all 2045
spec 556 512 807
spec 2046 364 2047
spec 2032 17 2048
spec 2026 1 2049
mp 1778 2050 807
mp 1970 2006 2051
mp 1998 2052 807
mp 363 1994 2053
= 169 1442
imp 2055 89
all 2056
imp 2057 89
imp 1476 1872
imp 2058 2059
all 2060
all 2061
imp 2062 89
all 2063
imp 2064 89
spec 2063 1 807
= 5 364
imp 2067 89
= 665 519
imp 2069 89
all 2070
imp 2071 89
* 283 690
s 2073
= 7 2074
imp 2075 89
all 2076
imp 2077 89
* 1 2074
+ 2079 5
= 512 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2078 2085
imp 2086 89
= 127 2080
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2078 2092
imp 2093 89
imp 2087 2094
imp 2072 2095
= 364 1148
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 1146 2101
imp 2102 89
imp 1918 2103
imp 1247 2104
all 2105
spec 2106 5 807
spec 2096 1 2107
mp 683 2108 807
imp 928 2087
imp 2072 2110
imp 733 1918
imp 1247 2112
all 2113
spec 2114 5 807
spec 2111 1 2115
mp 683 2116 807
mp 1155 2117 807
mp 1534 2109 2118
intro 2119
= 25 512
imp 2121 89
all 2122
imp 2123 89
imp 868 89
imp 2125 1729
imp 121 2126
spec 210 5 807
spec 2127 364 2128
= 665 6
imp 2130 89
all 2131
imp 2132 89
imp 2133 121
spec 252 5 807
spec 2134 364 2135
mp 1801 2136 807
mp 2124 2129 2137
mp 2068 2138 807
mp 683 2120 2139
mp 1378 807 2140
intro 2141
* 6 690
s 2143
= 169 2144
imp 2145 89
all 2146
imp 2147 89
* 1 2144
+ 2149 17
= 127 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 2148 2155
imp 2156 89
= 1 17
refl 5
law 2159
subst 2158 5 364 807 2160
* 1228 735
s 2162
= 7 2163
imp 2164 89
all 2165
imp 2166 89
* 1 2163
+ 2168 5
= 742 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
* 1442 690
s 2177
= 7 2178
imp 2179 89
all 2180
imp 2181 89
* 1 2178
+ 2183 5
= 127 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2182 2189
imp 2190 89
= 562 2163
imp 2192 89
all 2193
imp 2194 89
+ 2168 127
= 742 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2195 2201
imp 2202 89
* 1442 742
s 2204
= 1227 2205
imp 2206 89
all 2207
imp 2208 89
* 1 2205
+ 2210 364
= 717 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
= 7 2205
imp 2219 89
all 2220
imp 2221 89
+ 2210 5
= 717 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2222 2228
imp 2229 89
= 127 1
imp 2230 2231
imp 2218 2232
s 690
* 2234 717
s 2235
= 169 2236
imp 2237 89
all 2238
imp 2239 89
* 1 2236
+ 2241 17
= 724 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2240 2247
imp 2248 89
= 7 2236
imp 2250 89
all 2251
imp 2252 89
+ 2241 5
= 724 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2253 2259
imp 2260 89
imp 2261 104
imp 2249 2262
all 2263
* 283 724
s 2265
= 169 2266
imp 2267 89
all 2268
imp 2269 89
v n13
* 1 2266
+ 2272 17
= 2271 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2270 2278
imp 2279 89
= 7 2266
imp 2281 89
all 2282
imp 2283 89
+ 2272 5
= 2271 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2284 2290
imp 2291 89
imp 2292 104
imp 2280 2293
all 2294
all 2295
v n14
= 2297 462
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 460 2302
imp 2303 89
= 2297 617
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 616 2309
imp 2310 89
imp 2311 104
imp 2304 2312
all 2313
all 2314
all 2315
spec 630 735 807
spec 2316 690 2317
spec 2296 364 2318
spec 2264 112 2319
spec 2233 1 2320
mp 2203 2321 807
mp 2176 2322 807
subst 2191 112 1 2323 807
intro 2324
* 6 742
s 2326
= 169 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 17
= 717 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
= 1 512
refl 364
law 2342
subst 2341 364 5 2161 2343
subst 2340 5 364 2344 807
mp 2176 2325 2345
subst 2157 364 5 2161 2346
mp 1378 807 2347
intro 2348
mp 2068 2142 2349
intro 2350
dne 2351
intro 2352
intro 2353
gen 2354
gen 2355
mp 1805 2066 2356
intro 2357
intro 2358
mp 1827 807 807
intro 2360
intro 2361
mp 1829 807 2362
intro 2363
dne 2364
mp 1827 2359 2365
intro 2366
mp 1823 807 807
intro 2368
intro 2369
mp 1829 807 2370
intro 2371
dne 2372
mp 1823 2367 2373
intro 2374
mp 1830 2375 807
mp 2065 807 2376
intro 2377
gen 2378
mp 1832 2054 2379
intro 2380
dne 2381
mp 1808 807 2382
intro 2383
gen 2384
mp 1780 1797 2385
intro 2386
dne 2387
mp 1771 807 2388
intro 2389
gen 2390
mp 1657 1760 2391
intro 2392
dne 2393
intro 2394
= 25 168
imp 2396 89
all 2397
imp 2398 89
imp 186 108
imp 2399 2400
spec 124 193 1985
spec 2401 17 2402
spec 102 1 807
mp 102 2403 2404
mp 423 2405 807
mp 264 2395 2406
intro 2407
intro 2408
gen 2409
mp 1681 1759 2410
mp 1660 1668 2411
intro 2412
intro 2413
intro 2414
gen 2415
gen 2416
gen 2417
gen 2418
mp 664 1647 2419
intro 2420
+ 470 5
= 2422 364
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 616 2427
imp 2428 89
+ 470 17
= 2430 364
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 460 2435
imp 2436 89
= 665 1810
imp 2438 89
all 2439
imp 2440 89
* 1810 1
+ 2442 112
= 2443 512
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
= 7 1810
imp 2451 89
all 2452
imp 2453 89
+ 2442 5
= 2455 512
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2454 2460
imp 2461 89
imp 2462 868
imp 2450 2463
* 1845 1
+ 2465 17
= 2466 519
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 1849 2471
imp 2472 89
= 7 1845
imp 2474 89
all 2475
imp 2476 89
+ 2465 5
= 2478 519
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2477 2483
imp 2484 89
imp 2485 104
imp 2473 2486
all 2487
= 587 690
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 586 2493
imp 2494 89
= 289 690
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 287 2500
imp 2501 89
imp 2502 104
imp 2495 2503
all 2504
all 2505
spec 606 127 807
spec 2506 302 2507
spec 2488 5 2508
spec 2464 1 2509
+ 1815 5
= 512 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2454 2516
imp 2517 89
imp 2518 2462
* 514 1
+ 2520 5
= 2521 519
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 518 2526
imp 2527 89
imp 528 2528
all 2529
= 690 318
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 307 2535
imp 2536 89
= 309 690
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 307 2542
imp 2543 89
imp 2537 2544
all 2545
all 2546
spec 611 127 807
spec 2547 112 2548
spec 2530 17 2549
spec 2519 5 2550
mp 469 2551 807
mp 2437 2510 2552
spec 2519 1 2550
mp 624 2554 807
mp 2429 2553 2555
intro 2556
intro 2557
gen 2558
gen 2559
gen 2560
gen 2561
gen 2562
mp 631 2421 2563
intro 2564
mp 307 807 807
intro 2566
intro 2567
mp 324 807 2568
intro 2569
dne 2570
mp 307 807 2571
mp 322 807 807
intro 2573
intro 2574
mp 324 807 2575
intro 2576
dne 2577
spec 2432 1 807
* 428 5
+ 2580 17
= 2581 1
= 1 364
refl 127
law 2584
subst 2583 127 318 807 2585
= 2581 42
= 470 461
spec 66 303 807
spec 2588 1 2589
refl 309
law 2591
subst 2587 308 317 2590 2592
subst 2582 318 127 2586 2593
mp 310 2579 2594
intro 2595
mp 2434 807 2596
intro 2597
gen 2598
mp 321 2578 2599
intro 2600
dne 2601
mp 313 2572 2602
intro 2603
intro 2604
gen 2605
gen 2606
gen 2607
gen 2608
mp 612 2565 2609
intro 2610
imp 573 89
all 2612
= 112 17
+ 568 17
= 569 2615
+ 1 127
= 2617 1432
= 127 112
imp 2618 2619
+ 1 364
= 2621 13
= 364 5
imp 2622 2623
all 2624
spec 46 112 807
spec 2625 17 2626
spec 2620 568 2627
* 563 17
+ 2629 127
= 2630 1
= 512 1
* 563 1
+ 2633 112
+ 2629 112
= 2634 2635
= 1 5
imp 264 868
imp 121 2638
spec 214 5 807
spec 2639 1 2640
= 665 563
imp 2642 89
all 2643
imp 2644 89
= 562 1228
imp 2646 89
all 2647
imp 2648 89
+ 1056 112
= 2650 512
+ 2633 127
= 2652 512
imp 2653 204
imp 2651 2654
imp 2649 2655
= 1227 1442
imp 2657 89
all 2658
imp 2659 89
+ 1229 127
= 2661 519
* 1228 1
+ 2663 364
= 2664 519
imp 2665 204
imp 2662 2666
imp 2660 2667
all 2668
= 1441 2234
imp 2670 89
all 2671
imp 2672 89
+ 1443 364
= 2674 690
* 1442 1
+ 2676 17
= 2677 690
imp 2678 204
imp 2675 2679
imp 2673 2680
all 2681
all 2682
s 735
= 562 2684
imp 2685 89
all 2686
imp 2687 89
* 2234 5
+ 2689 112
= 2690 735
* 2234 1
+ 2692 17
= 2693 735
imp 2694 204
imp 2691 2695
imp 2688 2696
all 2697
all 2698
all 2699
= 569 742
= 572 742
imp 2702 204
imp 2701 2703
imp 567 2704
all 2705
all 2706
all 2707
all 2708
spec 581 364 807
spec 2709 127 2710
spec 2700 17 2711
spec 2683 112 2712
spec 2669 1 2713
spec 2656 5 2714
mp 2645 2715 807
mp 573 2716 807
mp 570 2717 807
mp 108 2641 2718
= 1227 1228
imp 2720 89
all 2721
imp 2722 89
= 2630 512
= 2634 512
imp 2725 264
imp 2724 2726
imp 2723 2727
= 1441 1442
imp 2729 89
all 2730
imp 2731 89
+ 1229 364
= 2733 519
+ 2663 127
= 2735 519
imp 2736 204
imp 2734 2737
imp 2732 2738
all 2739
+ 1442 1
= 2741 2234
imp 2742 89
all 2743
imp 2744 89
+ 1443 512
= 2746 690
imp 2747 2679
imp 2745 2748
all 2749
all 2750
spec 2700 112 2711
spec 2751 17 2752
spec 2740 5 2753
spec 2728 1 2754
mp 567 2755 807
mp 570 2756 807
mp 573 2757 807
mp 204 2719 2758
subst 2158 5 1 2759 2160
refl 1
law 2761
subst 2637 1 5 2760 2762
refl 2615
law 2764
subst 2636 5 1 2763 2765
= 1 2650
refl 572
law 2768
subst 2767 572 364 807 2769
subst 2632 572 2615 2766 2770
subst 2631 364 2615 2771 807
mp 2616 2628 2772
mp 2614 807 2773
intro 2774
gen 2775
mp 2613 807 2776
intro 2777
dne 2778
mp 37 807 2779
intro 2780
gen 2781
mp 590 807 2782
intro 2783
dne 2784
intro 2785
mp 598 807 807
intro 2787
intro 2788
mp 600 807 2789
intro 2790
dne 2791
mp 598 2786 2792
intro 2793
mp 287 807 807
intro 2795
intro 2796
mp 600 807 2797
intro 2798
dne 2799
mp 287 2794 2800
intro 2801
mp 601 2802 807
intro 2803
mp 591 807 807
intro 2805
intro 2806
mp 593 807 2807
intro 2808
dne 2809
mp 591 2804 2810
intro 2811
mp 586 807 807
intro 2813
intro 2814
mp 593 807 2815
intro 2816
dne 2817
mp 586 2812 2818
intro 2819
mp 594 2820 807
intro 2821
intro 2822
gen 2823
gen 2824
gen 2825
gen 2826
mp 607 2611 2827
intro 2828
s 2630
+ 2830 1
= 2831 2630
imp 2832 89
all 2833
imp 2834 89
spec 181 569 807
+ 2650 1
= 2837 2630
imp 2838 89
all 2839
imp 2840 89
= 2831 2650
imp 2842 89
all 2843
imp 2844 89
* 1228 112
+ 2846 364
s 2847
+ 2848 1
* 1228 17
+ 2850 127
= 2849 2851
imp 2852 89
all 2853
imp 2854 89
+ 2851 1
= 2856 5
imp 2857 89
all 2858
imp 2859 89
= 2849 5
imp 2861 89
all 2862
imp 2863 89
imp 2860 2864
imp 2855 2865
* 1442 127
+ 2867 512
s 2868
+ 2869 1
= 2870 17
imp 2871 89
all 2872
imp 2873 89
= 2870 5
imp 2875 89
all 2876
imp 2877 89
imp 108 2878
imp 2874 2879
all 2880
s 569
spec 125 2882 807
spec 2881 572 2883
spec 2866 569 2884
+ 2629 563
+ 2886 1
= 2887 2650
imp 2888 89
all 2889
imp 2890 89
= 2831 2886
imp 2892 89
all 2893
imp 2894 89
+ 2846 1228
= 2849 2896
imp 2897 89
all 2898
imp 2899 89
+ 2896 1
= 2901 5
imp 2902 89
all 2903
imp 2904 89
imp 2905 2864
imp 2900 2906
+ 568 561
spec 2881 2908 2883
spec 2907 572 2909
+ 2629 561
+ 2911 1
= 2912 2886
imp 2913 89
all 2914
imp 2915 89
= 2831 2911
imp 2917 89
all 2918
imp 2919 89
+ 2846 563
= 2849 2921
imp 2922 89
all 2923
imp 2924 89
+ 2921 1
= 2926 5
imp 2927 89
all 2928
imp 2929 89
imp 2930 2864
imp 2925 2931
+ 568 283
spec 2881 2933 2883
spec 2932 2908 2934
= 2882 2933
= 2830 1
imp 2937 2864
spec 110 2882 807
spec 2938 2933 2939
= 1 2911
addS 568 112
law 2942
refl 2933
law 2944
subst 2941 2933 2882 2943 2945
mp 2936 2940 2946
mp 2920 2935 2947
+ 2629 1
= 2949 2629
imp 2950 89
all 2951
imp 2952 89
+ 2846 1
= 2954 2846
imp 2955 89
all 2956
imp 2957 89
= 1227 5
imp 2959 89
all 2960
imp 2961 89
+ 2846 5
= 2926 2963
imp 2964 89
all 2965
imp 2966 89
imp 2962 2967
imp 2958 2968
+ 2867 1
= 2970 2867
imp 2971 89
all 2972
imp 2973 89
+ 2867 17
+ 2975 1
+ 2867 5
= 2976 2977
imp 2978 89
all 2979
imp 2980 89
imp 108 2981
imp 2974 2982
all 2983
* 2234 364
+ 2985 1
= 2986 112
imp 2987 89
all 2988
imp 2989 89
+ 2985 17
+ 2991 1
= 2992 135
imp 2993 89
all 2994
imp 2995 89
imp 108 2996
imp 2990 2997
all 2998
all 2999
spec 144 568 807
spec 3000 568 3001
spec 2984 283 3002
spec 2969 561 3003
spec 92 568 807
mp 2953 3004 3005
mp 567 3006 807
mp 2916 2948 3007
mp 2895 2910 3008
+ 1056 1
= 3010 2650
imp 3011 89
all 3012
imp 3013 89
= 2887 1056
imp 3015 89
all 3016
imp 3017 89
= 2901 2850
imp 3019 89
all 3020
imp 3021 89
+ 2850 1
= 3023 5
imp 3024 89
all 3025
imp 3026 89
imp 3027 2905
imp 3022 3028
+ 2867 1442
+ 3030 1
= 3031 17
imp 3032 89
all 3033
imp 3034 89
= 3031 5
imp 3036 89
all 3037
imp 3038 89
imp 108 3039
imp 3035 3040
all 3041
spec 125 2908 807
spec 3042 571 3043
spec 3029 572 3044
* 563 168
+ 3046 1
= 3047 1056
imp 3048 89
all 3049
imp 3050 89
= 2887 3046
imp 3052 89
all 3053
imp 3054 89
* 1228 283
= 2901 3056
imp 3057 89
all 3058
imp 3059 89
+ 3056 1
= 3061 5
imp 3062 89
all 3063
imp 3064 89
imp 3065 2905
imp 3060 3066
* 561 6
spec 3042 3068 3043
spec 3067 571 3069
= 2908 3068
= 2886 1
imp 3072 2905
spec 110 2908 807
spec 3073 3068 3074
= 1 3046
mulS 561 5
law 3077
refl 3068
law 3079
subst 3076 3068 2908 3078 3080
mp 3071 3075 3081
mp 3055 3070 3082
= 1227 563
imp 3084 89
all 3085
imp 3086 89
= 1441 1228
imp 3088 89
all 3089
imp 3090 89
= 3061 1229
imp 3092 89
all 3093
imp 3094 89
imp 1729 3095
imp 3091 3096
= 2741 1442
imp 3098 89
all 3099
imp 3100 89
* 1442 17
+ 3102 1
= 3103 1443
imp 3104 89
all 3105
imp 3106 89
imp 108 3107
imp 3101 3108
all 3109
+ 2234 1
= 3111 112
imp 3112 89
all 3113
imp 3114 89
* 2234 17
+ 3116 1
= 3117 148
imp 3118 89
all 3119
imp 3120 89
imp 108 3121
imp 3115 3122
all 3123
all 3124
spec 157 561 807
spec 3125 561 3126
spec 3110 6 3127
spec 3097 1 3128
spec 92 561 807
mp 3087 3129 3130
mp 186 3131 807
mp 3051 3083 3132
mp 3018 3045 3133
= 572 572
spec 3012 17 807
mp 3135 3136 2769
intro 3137
mp 3014 3134 3138
mp 2891 3009 3139
mp 2845 2885 3140
= 572 569
= 2650 1
imp 3143 2860
spec 110 572 807
spec 3144 569 3145
= 1 2630
refl 569
law 3148
subst 3147 569 364 807 3149
subst 3143 364 569 3150 807
mp 3142 3146 3151
mp 2841 3141 3152
mp 2835 2836 3153
intro 3154
imp 204 89
spec 559 1 807
spec 558 5 3157
mp 3156 3158 807
mp 186 3155 3159
intro 3160
dne 3161
intro 3162
intro 3163
intro 3164
gen 3165
gen 3166
gen 3167
gen 3168
gen 3169
gen 3170
mp 582 2829 3171
intro 3172
imp 2637 89
spec 210 1 807
spec 209 5 3175
imp 272 264
spec 206 5 807
spec 3177 1 3178
mp 200 3179 807
mp 204 3176 3180
imp 868 121
spec 110 5 807
spec 3182 1 3183
subst 2637 1 5 807 2762
mp 104 3184 3185
mp 108 807 3186
intro 3187
mp 3174 3181 3188
intro 3189
gen 3190
gen 3191
mp 560 3173 3192
intro 3193
+ 5 317
= 3195 127
spec 1980 317 807
* 5 428
+ 17 3198
= 3199 1
= 25 42
spec 15 5 807
spec 3201 317 3202
subst 3200 318 127 2586 3203
mp 3196 3197 3204
intro 3205
mp 1982 807 3206
intro 3207
gen 3208
mp 321 2578 3209
intro 3210
dne 3211
intro 3212
gen 3213
gen 3214
gen 3215
gen 3216
mp 557 3194 3217
intro 3218
= 7 127
imp 3220 89
all 3221
imp 3222 89
* 6 364
s 3224
* 3225 1
* 1810 17
s 3227
= 3226 3228
imp 3229 89
all 3230
imp 3231 89
imp 3223 3232
all 3233
imp 3234 89
all 3235
imp 204 368
imp 229 3237
all 3238
* 6 512
s 3240
* 3241 1
* 1505 17
s 3243
= 3242 3244
imp 3245 89
all 3246
imp 3247 89
imp 423 3248
all 3249
imp 3250 89
all 3251
imp 3252 89
imp 3239 3253
imp 359 3254
spec 442 17 807
spec 3255 5 3256
mp 493 3257 807
mp 500 3258 807
+ 1815 112
= 5 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 2441 3265
imp 3266 89
imp 699 1378
imp 683 3268
all 3269
all 3270
imp 3271 89
imp 3267 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
s 2580
* 427 364
+ 3279 17
* 3278 3280
+ 364 3281
= 3282 462
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 460 3287
imp 3288 89
* 1845 112
s 3290
* 1844 519
+ 3292 127
* 3291 3293
+ 519 3294
= 3295 521
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 518 3300
imp 3301 89
imp 528 3302
imp 511 3303
all 3304
all 3305
imp 3306 89
imp 3289 3307
imp 3308 89
s 308
* 302 127
+ 3311 5
* 3310 3312
+ 127 3313
spec 3275 3314 807
= 25 427
imp 3316 89
all 3317
imp 3318 89
imp 121 2133
spec 175 5 807
spec 3320 302 3321
= 128 427
imp 3323 89
all 3324
imp 3325 89
= 25 127
imp 3327 89
all 3328
imp 3329 89
= 113 364
imp 3331 89
all 3332
imp 3333 89
imp 1113 121
imp 3334 3335
= 128 17
imp 3337 89
all 3338
imp 3339 89
imp 108 635
imp 3340 3341
all 3342
spec 125 5 807
spec 3343 112 3344
spec 3336 302 3345
mp 3330 3346 807
* 51 127
+ 3348 1
= 3349 427
imp 3350 89
all 3351
imp 3352 89
= 128 3348
imp 3354 89
all 3355
imp 3356 89
* 51 364
= 1109 3358
imp 3359 89
all 3360
imp 3361 89
+ 3358 1
= 3363 5
imp 3364 89
all 3365
imp 3366 89
imp 3367 1113
imp 3362 3368
= 1121 17
imp 3370 89
all 3371
imp 3372 89
imp 108 1125
imp 3373 3374
all 3375
* 51 112
spec 125 112 807
spec 3376 3377 3378
spec 3369 302 3379
= 112 3377
imp 2231 1113
spec 110 112 807
spec 3382 3377 3383
= 1 3348
spec 56 112 807
refl 3377
law 3387
subst 3385 3377 112 3386 3388
mp 3381 3384 3389
mp 3357 3380 3390
= 128 127
imp 3392 89
all 3393
imp 3394 89
= 216 283
imp 3396 89
all 3397
imp 3398 89
= 216 561
imp 3400 89
all 3401
imp 3402 89
= 3363 568
imp 3404 89
all 3405
imp 3406 89
imp 1113 3407
imp 3403 3408
= 216 563
imp 3410 89
all 3411
imp 3412 89
* 51 17
+ 3414 1
= 3415 1056
imp 3416 89
all 3417
imp 3418 89
imp 108 3419
imp 3413 3420
all 3421
= 3415 148
imp 3423 89
all 3424
imp 3425 89
imp 108 3426
imp 493 3427
all 3428
all 3429
spec 157 51 807
spec 3430 168 3431
spec 3422 112 3432
spec 3409 112 3433
spec 220 17 807
mp 3399 3434 3435
spec 92 112 807
mp 3395 3436 3437
mp 3353 3391 3438
mp 3326 3347 3439
mp 3319 3322 3440
mp 460 807 3441
* 1 3312
+ 3443 127
* 3444 303
+ 3445 5
= 3314 3446
spec 3284 3444 807
s 470
* 3449 3280
+ 364 3450
* 1 3280
+ 3452 364
* 3453 428
+ 3454 17
= 3451 3455
s 2442
* 1809 512
+ 3458 5
* 3457 3459
+ 512 3460
* 1 3459
+ 3462 512
* 3463 1810
+ 3464 5
= 3461 3465
all 3466
s 2465
* 1844 17
+ 3469 5
* 3468 3470
+ 17 3471
* 1 3470
+ 3473 17
* 3474 1845
+ 3475 5
= 3472 3476
all 3477
all 3478
spec 455 302 807
spec 3479 127 3480
spec 3467 5 3481
spec 3456 1 3482
mp 3447 3448 3483
intro 3484
mp 3286 3442 3485
intro 3486
mp 3289 807 3487
= 2520 3294
imp 3489 89
all 3490
imp 3491 89
= 690 1904
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 1902 3497
imp 3498 89
* 1898 1
= 3500 5
imp 3501 89
all 3502
imp 3503 89
+ 690 5
= 3505 1904
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 1902 3510
imp 3511 89
imp 3504 3512
imp 3499 3513
+ 3458 112
* 3228 3515
* 561 690
s 3517
= 169 3518
imp 3519 89
all 3520
imp 3521 89
* 1 3518
+ 3523 17
= 735 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3522 3529
imp 3530 89
* 3518 1
= 3532 5
imp 3533 89
all 3534
imp 3535 89
+ 735 5
= 3537 3524
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3522 3542
imp 3543 89
imp 3536 3544
imp 3531 3545
all 3546
* 765 1
= 3548 5
imp 3549 89
all 3550
imp 3551 89
+ 742 5
= 3553 771
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 769 3558
imp 3559 89
imp 3552 3560
imp 778 3561
all 3562
all 3563
= 717 462
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 460 3569
imp 3570 89
+ 717 5
= 3572 462
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 460 3577
imp 3578 89
imp 474 3579
imp 3571 3580
all 3581
all 3582
all 3583
spec 488 512 807
spec 3584 364 3585
spec 3564 5 3586
spec 3547 1 3587
spec 3514 3516 3588
mp 528 3589 807
= 2520 3291
imp 3591 89
all 3592
imp 3593 89
* 1228 519
s 3595
* 3596 127
s 3597
= 3500 3598
imp 3599 89
all 3600
imp 3601 89
* 3598 5
= 3500 3603
imp 3604 89
all 3605
imp 3606 89
imp 3602 3607
= 3532 17
imp 3609 89
all 3610
imp 3611 89
= 3532 69
imp 3613 89
all 3614
imp 3615 89
imp 3612 3616
all 3617
spec 249 3225 807
spec 3618 3228 3619
spec 3608 3515 3620
= 7 512
imp 3622 89
all 3623
imp 3624 89
* 6 519
s 3626
* 3627 1
= 3628 3598
imp 3629 89
all 3630
imp 3631 89
imp 3625 3632
spec 3633 5 807
mp 511 3634 807
mp 3594 3621 3635
mp 3492 3590 3636
intro 3637
intro 3638
gen 3639
gen 3640
mp 3306 3488 3641
intro 3642
mp 3309 3315 3643
intro 3644
mp 3277 807 3645
intro 3646
gen 3647
mp 3236 3259 3648
intro 3649
dne 3650
intro 3651
intro 3652
intro 3653
gen 3654
gen 3655
gen 3656
gen 3657
mp 552 3219 3658
intro 3659
mp 460 807 807
intro 3661
intro 3662
mp 468 807 3663
intro 3664
dne 3665
mp 460 807 3666
mp 466 807 807
intro 3668
intro 3669
mp 468 807 3670
intro 3671
dne 3672
+ 512 17
= 3674 3260
imp 3675 89
all 3676
imp 3677 89
= 2442 17
imp 3679 89
all 3680
+ 519 112
+ 1850 127
= 3682 3683
imp 3684 89
all 3685
imp 3686 89
* 8 1810
+ 3688 112
= 3674 3689
spec 3685 8 807
* 18 1845
+ 3692 127
= 1432 3693
* 5 1810
+ 3695 112
= 1 519
refl 512
law 3698
subst 3697 512 3696 807 3699
* 17 1845
+ 3701 127
+ 3702 1
= 3703 3693
= 1 112
* 1845 5
= 1 3706
refl 2442
law 3708
subst 3707 2442 17 807 3709
refl 17
law 3711
subst 3705 17 2442 3710 3712
+ 3702 3706
= 3714 1
* 127 364
* 1 3716
* 1 364
* 5 3716
* 5 364
+ 3720 112
+ 3719 3721
+ 5 3722
+ 3718 3723
+ 3717 3724
+ 1 3725
= 1 3693
= 3693 1
+ 3719 3720
+ 5 3729
+ 3718 3730
+ 3717 3731
+ 1 3732
+ 3733 112
* 364 512
* 5 3735
* 5 512
* 17 3735
* 17 512
+ 3738 3739
+ 17 3740
+ 3737 3741
+ 3736 3742
+ 5 3743
+ 3744 127
= 3745 1
+ 3732 112
+ 1 3747
+ 3743 127
+ 5 3749
= 3750 8
= 3749 1
+ 3731 112
+ 3717 3753
+ 3742 127
+ 3736 3755
+ 3736 1
= 3756 3757
= 3755 1
+ 3730 112
+ 3718 3760
+ 3741 127
+ 3737 3762
+ 3737 1
= 3763 3764
= 3762 1
+ 3729 112
+ 5 3767
+ 3740 127
+ 17 3769
= 3770 25
+ 3740 1
+ 3739 1
+ 3738 3773
= 3772 3774
* 512 519
* 112 3776
+ 3777 5
+ 3778 1
+ 3777 8
= 3779 3780
all 3781
spec 23 3719 807
spec 3782 3720 3783
spec 3775 112 3784
refl 3768
law 3786
subst 3771 3767 3722 3785 3787
+ 3741 1
+ 17 3772
= 3789 3790
+ 112 8
= 159 3792
all 3793
spec 23 5 807
spec 3794 3729 3795
spec 3791 112 3796
subst 3766 3768 3723 3788 3797
refl 3761
law 3799
subst 3765 3760 3723 3798 3800
+ 3742 1
+ 3737 3789
= 3802 3803
* 17 519
+ 3805 5
+ 3806 1
+ 3805 8
= 3807 3808
all 3809
spec 23 3718 807
spec 3810 3730 3811
spec 3804 112 3812
subst 3759 3761 3724 3801 3813
refl 3754
law 3815
subst 3758 3753 3724 3814 3816
+ 3743 1
+ 3736 3802
= 3818 3819
* 17 3776
+ 3821 5
+ 3822 1
+ 3821 8
= 3823 3824
all 3825
spec 23 3717 807
spec 3826 3731 3827
spec 3820 112 3828
subst 3752 3754 3725 3817 3829
refl 3748
law 3831
subst 3751 3747 3725 3830 3832
+ 3744 1
+ 5 3818
= 3834 3835
spec 23 1 807
spec 22 3732 3837
spec 3836 112 3838
subst 3746 3748 3726 3833 3839
= 3693 2617
= 3692 1
+ 3716 364
+ 51 3843
* 13 3844
+ 5 17
+ 3735 512
+ 51 3847
* 3846 3848
= 3849 1
+ 3717 3718
+ 1 3851
+ 3852 3730
+ 3736 3737
+ 5 3854
+ 3855 3741
= 3856 1
+ 3851 3730
+ 1 3858
+ 3854 3741
+ 5 3860
= 3861 8
+ 3854 1
+ 3736 3764
= 3863 3864
spec 3826 3718 3827
spec 3865 3730 3866
refl 3859
law 3868
subst 3862 3858 3732 3867 3869
+ 3855 1
+ 5 3863
= 3871 3872
spec 22 3851 3837
spec 3873 3730 3874
subst 3857 3859 3733 3870 3875
* 1 3844
* 5 3844
+ 3877 3878
* 5 3848
* 17 3848
+ 3880 3881
= 3882 1
+ 3852 3878
+ 3855 3881
= 3885 3871
= 3881 1
* 5 51
* 5 3843
+ 3888 3889
* 17 51
* 17 3847
+ 3891 3892
= 3893 1
+ 5 3889
+ 17 3892
= 3896 25
+ 3735 1
* 17 3898
+ 3738 70
= 3899 3900
* 112 8
+ 148 238
= 3902 3903
all 3904
spec 74 5 807
spec 3905 3716 3906
spec 3901 364 3907
refl 3895
law 3909
subst 3897 3889 3729 3908 3910
+ 1 3892
= 3893 3912
spec 53 5 807
refl 3890
law 3915
subst 3913 3888 5 3914 3916
subst 3894 3895 3730 3911 3917
* 17 216
+ 3891 70
= 3919 3920
spec 3905 51 3906
spec 3921 3843 3922
subst 3887 3890 3730 3918 3923
refl 3884
law 3925
subst 3886 3878 3730 3924 3926
+ 1 3881
= 3882 3928
= 3880 1
* 1 3843
+ 52 3931
* 5 3847
+ 3888 3933
= 3934 1
+ 1 3931
+ 5 3933
= 3937 8
* 5 3898
+ 3736 59
= 3939 3940
spec 74 1 807
spec 73 3716 3942
spec 3941 364 3943
refl 3936
law 3945
subst 3938 3931 3851 3944 3946
+ 1 3933
= 3934 3948
spec 53 1 807
refl 3932
law 3951
subst 3949 52 1 3950 3952
subst 3935 3936 3852 3947 3953
* 5 216
+ 3888 59
= 3955 3956
spec 73 51 3942
spec 3957 3843 3958
subst 3930 3932 3852 3954 3959
refl 3879
law 3961
subst 3929 3877 3852 3960 3962
subst 3883 3884 3853 3927 3963
* 3846 1
+ 59 70
= 3965 3966
spec 80 1 807
spec 79 5 3968
spec 3967 3844 3969
subst 3850 3879 3853 3964 3970
subst 3850 3853 3733 3876 3971
* 13 1810
* 3846 1845
= 3974 3965
= 1845 1
+ 3843 51
+ 3847 51
= 3978 1
+ 51 364
+ 3716 3980
+ 3735 216
+ 51 3898
= 3982 3983
+ 3776 8
+ 3776 1
+ 5 3986
= 3985 3987
all 3988
spec 34 3716 807
spec 3989 51 3990
spec 3984 364 3991
+ 364 51
+ 3716 3993
+ 512 51
+ 3735 3995
= 3996 3898
+ 1 512
= 1121 3998
spec 15 364 807
spec 3999 51 4000
refl 3994
law 4002
subst 3997 3993 3980 4001 4003
+ 3847 1
+ 3735 1121
= 4005 4006
+ 3776 5
+ 4008 1
= 4009 3985
all 4010
spec 23 3716 807
spec 4011 364 4012
spec 4007 51 4013
subst 3979 3994 3981 4004 4014
subst 3979 3981 3844 3992 4015
s 3843
= 1 3978
+ 3843 0
s 4019
+ 3847 0
s 4021
= 4022 193
add0 3843
law 4024
refl 4020
law 4026
subst 4023 4019 3843 4025 4027
addS 3843 0
law 4029
subst 3979 4020 4017 4028 4030
refl 3977
law 4032
subst 4018 3977 4017 4031 4033
= 1845 193
= 1844 1
+ 51 127
* 4037 364
* 3980 512
= 4039 1
+ 364 3716
spec 3999 3716 4000
+ 3358 3716
* 51 512
+ 4044 3735
+ 1 3735
= 4045 4046
spec 56 364 807
refl 4043
law 4049
subst 4047 3358 364 4048 4050
* 3980 1
* 364 1
+ 55 4053
= 4052 4054
+ 51 5
* 4056 1
+ 55 59
= 4057 4058
all 4059
spec 80 51 807
spec 4060 127 4061
spec 4055 364 4062
subst 4040 4043 4041 4051 4063
subst 4040 4041 3843 4042 4064
* 1 512
= 1844 4066
= 563 1
+ 127 51
= 1109 2621
spec 15 127 807
spec 4070 51 4071
= 1 3993
= 3993 1
+ 127 0
s 4075
+ 364 0
s 4077
= 4078 193
add0 127
law 4080
refl 4076
law 4082
subst 4079 4075 127 4081 4083
addS 127 0
law 4085
subst 4074 4076 561 4084 4086
refl 4069
law 4088
subst 4073 4069 561 4087 4089
subst 4068 4069 4037 4072 4090
refl 1809
law 4092
subst 4067 561 4037 4091 4093
subst 4036 4038 3843 4065 4094
refl 1810
law 4096
subst 4035 1809 3843 4095 4097
subst 3976 4017 3977 4034 4098
subst 3976 3977 3844 4016 4099
refl 3973
law 4101
subst 3975 1810 3844 4100 4102
= 3692 1850
spec 3201 1 3202
refl 3688
law 4106
subst 4104 8 13 4105 4107
subst 3842 3973 3845 4103 4108
subst 3842 3845 3733 3972 4109
refl 3689
law 4111
subst 3841 3688 3733 4110 4112
subst 3728 3734 3726 3840 4113
subst 3727 3689 3726 4114 4112
+ 3723 3852
+ 3739 127
+ 3738 4117
+ 17 4118
+ 4119 3855
= 4120 1
+ 3718 3722
+ 3717 4122
+ 1 4123
+ 5 4124
+ 3737 4118
+ 3736 4126
+ 5 4127
+ 17 4128
= 4129 1
+ 5 4123
+ 1 4131
+ 17 4127
+ 5 4133
= 4134 8
= 4133 1
+ 5 4122
+ 3717 4137
+ 17 4126
+ 3736 4139
= 4140 3757
+ 17 3764
+ 3737 25
= 4142 4143
+ 5 113
= 3792 4145
all 4146
spec 34 5 807
spec 4147 3718 4148
spec 4144 3722 4149
refl 4138
law 4151
subst 4141 4137 3724 4150 4152
+ 17 3757
+ 3736 25
= 4154 4155
spec 4147 3717 4148
spec 4156 4122 4157
subst 4136 4138 3725 4153 4158
refl 4132
law 4160
subst 4135 4131 3725 4159 4161
spec 4147 1 4148
spec 32 4123 4163
subst 4130 4132 3726 4162 4164
+ 3722 3852
+ 5 4166
+ 4118 3855
+ 17 4168
= 4169 25
= 4168 1
+ 3718 3721
+ 3717 4172
+ 1 4173
+ 3719 4174
+ 3737 4117
+ 3736 4176
+ 5 4177
+ 3738 4178
= 4179 1
+ 3719 4173
+ 1 4181
+ 3738 4177
+ 5 4183
= 4184 8
= 4183 1
+ 3719 4172
+ 3717 4187
+ 3738 4176
+ 3736 4189
= 4190 3757
+ 3738 3764
+ 3738 1
+ 3737 4193
= 4192 4194
+ 3777 1
+ 5 4196
= 3780 4197
all 4198
spec 34 3719 807
spec 4199 3718 4200
spec 4195 3721 4201
refl 4188
law 4203
subst 4191 4187 4122 4202 4204
+ 3738 3757
+ 3736 4193
= 4206 4207
spec 4199 3717 4200
spec 4208 4172 4209
subst 4186 4188 4123 4205 4210
refl 4182
law 4212
subst 4185 4181 4123 4211 4213
+ 3738 8
+ 5 4193
= 4215 4216
spec 4199 1 4200
spec 4217 4173 4218
subst 4180 4182 4124 4214 4219
+ 3721 3852
+ 3719 4221
+ 4117 3855
+ 3738 4223
= 4224 4193
= 4223 1
+ 3718 112
+ 3717 4227
+ 1 4228
+ 3720 4229
+ 3737 127
+ 3736 4231
+ 5 4232
+ 3739 4233
= 4234 1
+ 3720 4228
+ 1 4236
+ 3739 4232
+ 5 4238
= 4239 8
= 4238 1
+ 3720 4227
+ 3717 4242
+ 3739 4231
+ 3736 4244
= 4245 3757
+ 3739 3764
+ 3737 3773
= 4247 4248
* 112 519
+ 4250 8
+ 4250 1
+ 5 4252
= 4251 4253
all 4254
spec 34 3720 807
spec 4255 3718 4256
spec 4249 112 4257
refl 4243
law 4259
subst 4246 4242 4172 4258 4260
+ 3739 3757
+ 3736 3773
= 4262 4263
spec 4255 3717 4256
spec 4264 4227 4265
subst 4241 4243 4173 4261 4266
refl 4237
law 4268
subst 4240 4236 4173 4267 4269
+ 3739 8
+ 5 3773
= 4271 4272
spec 4255 1 4256
spec 4273 4228 4274
subst 4235 4237 4174 4270 4275
+ 112 3852
+ 3720 4277
+ 127 3855
+ 3739 4279
= 4280 3773
= 4279 1
+ 112 3851
+ 1 4283
+ 127 3854
+ 5 4285
= 4286 8
= 4285 1
+ 112 3718
+ 3717 4289
+ 127 3737
+ 3736 4291
= 4292 3757
= 128 2617
spec 15 112 807
spec 4294 3718 4295
refl 4290
law 4297
subst 4293 4289 4227 4296 4298
+ 127 3757
+ 3736 128
= 4300 4301
+ 364 8
+ 5 1109
= 4303 4304
all 4305
spec 34 112 807
spec 4306 3717 4307
spec 4302 3718 4308
subst 4288 4290 4228 4299 4309
refl 4284
law 4311
subst 4287 4283 4228 4310 4312
+ 127 8
+ 5 128
= 4314 4315
spec 4306 1 4307
spec 4316 3851 4317
subst 4282 4284 4229 4313 4318
refl 4278
law 4320
subst 4281 4277 4229 4319 4321
+ 4117 1
+ 3739 128
= 4323 4324
+ 4250 5
+ 4326 1
= 4327 4251
all 4328
spec 23 3720 807
spec 4329 112 4330
spec 4325 3852 4331
subst 4226 4278 4230 4322 4332
subst 4226 4230 4174 4276 4333
refl 4222
law 4335
subst 4225 4221 4174 4334 4336
+ 4118 1
+ 3738 4323
= 4338 4339
spec 3782 3721 3783
spec 4340 3852 4341
subst 4171 4222 4175 4337 4342
subst 4171 4175 4124 4220 4343
refl 4167
law 4345
subst 4170 4166 4124 4344 4346
+ 4119 1
+ 17 4338
= 4348 4349
spec 3794 3722 3795
spec 4350 3852 4351
subst 4121 4167 4125 4347 4352
subst 4121 4125 3726 4165 4353
+ 3723 2442
+ 4119 3706
= 4356 4348
= 3706 1
* 3844 1
* 3848 5
= 4360 1
* 3843 1
+ 55 4362
* 51 5
* 3847 5
+ 4364 4365
= 4366 1
+ 1 4362
+ 5 4365
= 4369 8
= 4365 1
* 3716 1
+ 4372 4053
* 3735 5
* 512 5
+ 4374 4375
= 4376 1
+ 3717 4053
+ 3736 4375
= 4379 3757
* 512 1
= 4381 4066
spec 66 364 807
spec 4382 1 4383
refl 4378
law 4385
subst 4380 4053 3718 4384 4386
+ 1 4375
= 4376 4388
= 4374 1
* 127 3718
* 364 3737
= 4392 1
* 1 127
* 4394 364
* 3720 1
* 5 4053
= 4396 4397
spec 86 1 807
spec 85 127 4399
spec 4398 364 4400
* 127 1
* 4402 364
* 364 5
* 4404 512
= 4405 4066
= 4053 3718
spec 66 127 807
spec 4407 1 4408
refl 4403
law 4410
subst 4406 4402 4394 4409 4411
= 1 4405
* 4404 1
* 364 59
= 4414 4415
* 4375 1
* 512 59
= 4417 4418
all 4419
spec 86 127 807
spec 4420 1 4421
spec 4416 364 4422
subst 4413 4403 4391 4423 4411
subst 4393 4403 4395 4412 4424
subst 4393 4395 3717 4401 4425
* 127 4053
* 364 4375
= 4428 4053
refl 4427
law 4430
subst 4429 4053 3718 4384 4431
* 3735 1
* 364 4381
= 4433 4434
spec 4420 364 4421
spec 4435 1 4436
subst 4390 4427 4391 4432 4437
subst 4390 4391 3717 4426 4438
refl 4373
law 4440
subst 4389 4372 3717 4439 4441
subst 4377 4378 3851 4387 4442
* 3847 1
+ 4433 4381
= 4444 4445
* 4008 1
* 3776 1
+ 4448 59
= 4447 4449
all 4450
spec 80 3716 807
spec 4451 364 4452
spec 4446 1 4453
subst 4371 4373 3851 4443 4454
refl 4368
law 4456
subst 4370 4362 3851 4455 4457
+ 1 4365
= 4366 4459
spec 56 1 807
refl 4363
law 4462
subst 4460 55 1 4461 4463
subst 4367 4368 3852 4458 4464
* 3848 1
+ 55 4444
= 4466 4467
spec 4060 3843 4061
spec 4468 1 4469
subst 4361 4363 3852 4465 4470
= 3706 64
subst 4472 1810 3844 4100 3709
subst 4358 4359 3852 4471 4473
refl 4355
law 4475
subst 4357 2442 3852 4474 4476
+ 1 3706
= 3714 4478
= 3702 1
= 3702 2617
= 3701 1
= 3701 70
refl 3695
law 4484
subst 4483 1810 3844 4100 4485
subst 4482 3878 3730 3924 4486
refl 3696
law 4488
subst 4481 3695 3730 4487 4489
subst 4480 3760 3723 3798 4490
+ 3696 2442
refl 4492
law 4493
subst 4479 3696 3723 4491 4494
subst 3715 4355 4116 4477 4495
subst 3715 4116 3726 4354 4496
subst 3715 3726 3689 4115 4497
subst 3704 2442 17 3713 4498
subst 3694 3696 512 3700 4499
mp 3690 3691 4500
intro 4501
mp 3687 807 4502
intro 4503
gen 4504
mp 3681 807 4505
intro 4506
dne 4507
mp 3678 807 4508
intro 4509
gen 4510
mp 465 3673 4511
intro 4512
dne 4513
mp 479 3667 4514
intro 4515
intro 4516
intro 4517
gen 4518
gen 4519
gen 4520
gen 4521
gen 4522
mp 489 3660 4523
intro 4524
* 127 112
+ 4526 17
* 666 4527
+ 112 4528
= 4529 1
* 5 112
* 1 4531
* 17 112
* 1 4533
* 112 112
* 17 4535
* 1 4536
+ 17 4533
+ 5 4538
+ 4537 4539
+ 4534 4540
+ 4532 4541
+ 64 4542
* 5 4527
+ 4544 112
* 4545 561
+ 4546 17
= 1 4547
= 4547 1
+ 4537 4538
+ 4534 4550
+ 4532 4551
+ 64 4552
+ 4553 5
* 5 17
* 17 127
* 5 4556
* 112 127
* 5 4558
* 127 127
* 112 4560
* 5 4561
+ 112 4558
+ 4562 4563
+ 4559 4564
+ 4557 4565
+ 4555 4566
+ 4567 17
= 4568 1
+ 4552 5
+ 64 4570
+ 4566 17
+ 4555 4572
+ 4555 1
= 4573 4574
= 4572 1
+ 4551 5
+ 4532 4577
+ 4565 17
+ 4557 4579
+ 4557 1
= 4580 4581
= 4579 1
+ 4550 5
+ 4534 4584
+ 4564 17
+ 4559 4586
+ 4559 1
= 4587 4588
= 4586 1
+ 4538 5
+ 4537 4591
+ 4563 17
+ 4562 4593
+ 4562 1
= 4594 4595
= 4593 1
+ 5 4533
+ 17 4598
+ 112 25
+ 17 113
= 4600 4601
all 4316
spec 34 17 807
spec 4603 5 4604
spec 4602 4533 4605
+ 4533 5
+ 17 4607
+ 4558 17
+ 112 4609
= 4610 113
+ 4558 1
+ 1 4558
= 4612 4613
spec 15 4533 807
spec 4614 5 4615
refl 4608
law 4617
subst 4611 4607 4598 4616 4618
+ 4563 1
+ 112 4612
= 4620 4621
+ 1214 1
= 4623 4314
all 4624
spec 23 17 807
spec 4625 4533 4626
spec 4622 5 4627
subst 4597 4608 4599 4619 4628
subst 4597 4599 4539 4606 4629
refl 4592
law 4631
subst 4596 4591 4539 4630 4632
+ 4564 1
+ 4562 4620
= 4634 4635
* 364 364
* 127 4637
* 17 4638
+ 4639 5
+ 4640 1
+ 4639 8
= 4641 4642
all 4643
spec 23 4537 807
spec 4644 4538 4645
spec 4636 5 4646
subst 4590 4592 4540 4633 4647
refl 4585
law 4649
subst 4589 4584 4540 4648 4650
+ 4565 1
+ 4559 4634
= 4652 4653
* 17 3716
+ 4655 5
+ 4656 1
+ 4655 8
= 4657 4658
all 4659
spec 23 4534 807
spec 4660 4550 4661
spec 4654 5 4662
subst 4583 4585 4541 4651 4663
refl 4578
law 4665
subst 4582 4577 4541 4664 4666
+ 4566 1
+ 4557 4652
= 4668 4669
* 112 364
* 17 4671
+ 4672 5
+ 4673 1
+ 4672 8
= 4674 4675
all 4676
spec 23 4532 807
spec 4677 4551 4678
spec 4670 5 4679
subst 4576 4578 4542 4667 4680
refl 4571
law 4682
subst 4575 4570 4542 4681 4683
+ 4567 1
+ 4555 4668
= 4685 4686
+ 4607 1
+ 4533 8
= 4688 4689
all 4690
spec 23 64 807
spec 4691 4552 4692
spec 4687 5 4693
subst 4569 4571 4543 4684 4694
= 4547 42
= 4546 1
+ 4534 17
+ 64 4698
+ 51 112
* 4699 4700
+ 4559 112
+ 4555 4702
* 4703 4037
= 4704 1
+ 64 4532
+ 4706 4551
+ 4555 4557
+ 4708 1
+ 4555 4581
= 4709 4710
spec 4691 4532 4692
spec 4711 4551 4712
* 64 4700
* 4698 4700
+ 4714 4715
* 4555 4037
* 4702 4037
+ 4717 4718
= 4719 1
+ 4706 4715
+ 4708 4718
= 4722 4709
= 4718 1
+ 4534 4537
+ 4725 4538
+ 4559 4562
+ 4727 1
+ 4559 4595
= 4728 4729
spec 4660 4537 4661
spec 4730 4538 4731
* 4534 4700
* 17 4700
+ 4733 4734
* 4559 4037
* 112 4037
+ 4736 4737
= 4738 1
+ 4725 4734
+ 4727 4737
= 4741 4728
= 4737 1
+ 3891 4533
* 112 51
+ 4745 4558
= 4746 4613
spec 53 17 807
refl 4744
law 4749
subst 4747 3891 17 4748 4750
* 112 216
+ 4745 238
= 4752 4753
* 127 8
* 127 5
+ 4756 4402
= 4755 4757
all 4758
spec 74 17 807
spec 4759 51 4760
spec 4754 112 4761
subst 4743 4744 4538 4751 4762
refl 4740
law 4764
subst 4742 4734 4538 4763 4765
+ 1 4737
= 4738 4767
= 4736 1
* 4534 51
* 4534 112
+ 4770 4771
* 4559 51
* 4559 127
+ 4773 4774
= 4775 1
+ 4534 4771
+ 4559 4774
= 4778 4588
= 4774 1
* 4533 112
* 1 4781
* 4558 127
* 5 4783
= 4784 59
* 4558 1
* 112 4402
= 4786 4787
* 4756 1
* 127 59
= 4789 4790
all 4791
spec 86 17 807
spec 4792 112 4793
spec 4788 112 4794
refl 4782
law 4796
subst 4785 4781 4536 4795 4797
* 4559 1
* 5 4786
= 4799 4800
spec 85 4533 4399
spec 4801 112 4802
subst 4780 4782 4537 4798 4803
refl 4777
law 4805
subst 4779 4771 4537 4804 4806
+ 1 4774
= 4775 4808
spec 53 4534 807
refl 4772
law 4811
subst 4809 4770 4534 4810 4812
subst 4776 4777 4725 4807 4813
* 4559 216
+ 4773 4799
= 4815 4816
* 4655 8
* 4655 5
* 4655 1
+ 4819 4820
= 4818 4821
all 4822
spec 74 4534 807
spec 4823 51 4824
spec 4817 112 4825
subst 4769 4772 4725 4814 4826
refl 4735
law 4828
subst 4768 4733 4725 4827 4829
subst 4739 4740 4726 4766 4830
* 4702 1
+ 4799 238
= 4832 4833
* 4656 1
+ 4820 59
= 4835 4836
all 4837
spec 80 4534 807
spec 4838 17 4839
spec 4834 4700 4840
subst 4724 4735 4726 4831 4841
subst 4724 4726 4551 4732 4842
refl 4721
law 4844
subst 4723 4715 4551 4843 4845
+ 1 4718
= 4719 4847
= 4717 1
* 64 51
* 64 112
+ 4850 4851
* 4555 51
* 4555 127
+ 4853 4854
= 4855 1
+ 64 4851
+ 4555 4854
= 4858 4574
* 4555 1
* 5 70
= 4860 4861
spec 85 5 4399
spec 4862 112 4863
refl 4857
law 4865
subst 4859 4851 4532 4864 4866
+ 1 4854
= 4855 4868
spec 53 64 807
refl 4852
law 4871
subst 4869 4850 64 4870 4872
subst 4856 4857 4706 4867 4873
* 4555 216
+ 4853 4860
= 4875 4876
* 4533 8
* 4533 5
* 4533 1
+ 4879 4880
= 4878 4881
all 4882
spec 74 64 807
spec 4883 51 4884
spec 4877 112 4885
subst 4849 4852 4706 4874 4886
refl 4716
law 4888
subst 4848 4714 4706 4887 4889
subst 4720 4721 4707 4846 4890
* 4703 1
+ 4860 4832
= 4892 4893
* 4607 1
+ 4880 59
= 4895 4896
all 4897
spec 80 64 807
spec 4898 4698 4899
spec 4894 4700 4900
subst 4705 4716 4707 4891 4901
subst 4705 4707 4553 4713 4902
* 4699 283
* 4703 561
= 4905 4892
= 561 1
+ 112 51
spec 4294 51 4295
= 1 4069
= 4069 1
+ 112 0
s 4912
= 4076 193
add0 112
law 4915
refl 4913
law 4917
subst 4914 4912 112 4916 4918
addS 112 0
law 4920
subst 4911 4913 283 4919 4921
refl 4908
law 4923
subst 4910 4908 283 4922 4924
subst 4907 4908 4700 4909 4925
refl 4904
law 4927
subst 4906 283 4700 4926 4928
* 1 561
= 4546 4930
= 4545 1
+ 64 4534
+ 4933 17
+ 4555 4559
+ 4935 1
+ 4555 4588
= 4936 4937
spec 4691 4534 4692
spec 4938 17 4939
= 4545 1432
= 4544 1
* 1 4598
* 5 25
+ 4555 59
= 4944 4945
spec 73 5 3942
spec 4946 4533 4947
= 4544 59
= 4527 1
= 4527 42
= 4402 4394
spec 66 112 807
spec 4952 17 4953
refl 445
law 4955
subst 4951 348 4533 4954 4956
subst 4950 4607 4598 4616 4957
refl 448
law 4959
subst 4949 445 4598 4958 4960
subst 4942 4943 4933 4948 4961
refl 449
law 4963
subst 4941 448 4933 4962 4964
subst 4932 4934 4699 4940 4965
refl 450
law 4967
subst 4931 449 4699 4966 4968
subst 4697 4904 4701 4929 4969
subst 4697 4701 4553 4903 4970
refl 451
law 4972
subst 4696 450 4553 4971 4973
subst 4549 4554 4543 4695 4974
subst 4548 451 4543 4975 4973
+ 4537 4598
+ 4534 4977
+ 4532 4978
+ 64 4979
+ 17 4980
+ 17 4558
+ 4562 4982
+ 4559 4983
+ 4557 4984
+ 4555 4985
+ 112 4986
= 4987 1
+ 17 4979
+ 64 4989
+ 112 4985
+ 4555 4991
= 4992 4574
= 4991 1
+ 17 4978
+ 4532 4995
+ 112 4984
+ 4557 4997
= 4998 4581
= 4997 1
+ 17 4977
+ 4534 5001
+ 112 4983
+ 4559 5003
= 5004 4588
= 5003 1
+ 4537 4599
+ 112 4982
+ 4562 5008
= 5009 4595
refl 5007
law 5011
subst 5010 4599 4539 4606 5012
+ 112 4595
+ 4562 113
= 5014 5015
spec 4603 4537 4604
spec 5016 4598 5017
subst 5006 5007 4540 5013 5018
refl 5002
law 5020
subst 5005 5001 4540 5019 5021
+ 112 4588
+ 4559 113
= 5023 5024
spec 4603 4534 4604
spec 5025 4977 5026
subst 5000 5002 4541 5022 5027
refl 4996
law 5029
subst 4999 4995 4541 5028 5030
+ 112 4581
+ 4557 113
= 5032 5033
spec 4603 4532 4604
spec 5034 4978 5035
subst 4994 4996 4542 5031 5036
refl 4990
law 5038
subst 4993 4989 4542 5037 5039
+ 112 4574
+ 4555 113
= 5041 5042
spec 4603 64 4604
spec 5043 4979 5044
subst 4988 4990 4543 5040 5045
= 4529 113
= 4528 1
* 1 112
+ 1 5049
+ 51 5050
* 5051 4598
* 5 127
+ 5 5053
+ 51 5054
* 5055 4982
= 5056 1
+ 4532 4725
+ 64 5058
+ 4598 5059
+ 4557 4727
+ 4555 5061
+ 4982 5062
= 5063 1
+ 4537 4533
+ 4534 5065
+ 4532 5066
+ 64 5067
+ 5 5068
+ 4562 4558
+ 4559 5070
+ 4557 5071
+ 4555 5072
+ 17 5073
= 5074 1
+ 5 5067
+ 64 5076
+ 17 5072
+ 4555 5078
= 5079 4574
= 5078 1
+ 5 5066
+ 4532 5082
+ 17 5071
+ 4557 5084
= 5085 4581
= 5084 1
+ 5 5065
+ 4534 5088
+ 17 5070
+ 4559 5090
= 5091 4588
+ 17 4595
+ 4562 25
= 5093 5094
spec 4147 4537 4148
spec 5095 4533 5096
refl 5089
law 5098
subst 5092 5088 4977 5097 5099
+ 17 4588
+ 4559 25
= 5101 5102
spec 4147 4534 4148
spec 5103 5065 5104
subst 5087 5089 4978 5100 5105
refl 5083
law 5107
subst 5086 5082 4978 5106 5108
+ 17 4581
+ 4557 25
= 5110 5111
spec 4147 4532 4148
spec 5112 5066 5113
subst 5081 5083 4979 5109 5114
refl 5077
law 5116
subst 5080 5076 4979 5115 5117
+ 17 4574
+ 4555 25
= 5119 5120
spec 4147 64 4148
spec 5121 5067 5122
subst 5075 5077 4980 5118 5123
+ 4533 5059
+ 5 5125
+ 4558 5062
+ 17 5127
= 5128 25
= 5127 1
+ 4533 5058
+ 64 5131
+ 4558 5061
+ 4555 5133
= 5134 4574
= 5133 1
+ 4533 4725
+ 4532 5137
+ 4558 4727
+ 4557 5139
= 5140 4581
= 5139 1
+ 4533 4537
+ 4534 5143
+ 4558 4562
+ 4559 5145
= 5146 4588
spec 4614 4537 4615
refl 5144
law 5149
subst 5147 5143 5065 5148 5150
+ 4558 4588
+ 4559 4612
= 5152 5153
+ 3716 8
+ 3716 1
+ 5 5156
= 5155 5157
all 5158
spec 34 4533 807
spec 5159 4534 5160
spec 5154 4537 5161
subst 5142 5144 5066 5151 5162
refl 5138
law 5164
subst 5141 5137 5066 5163 5165
+ 4558 4581
+ 4557 4612
= 5167 5168
spec 5159 4532 5160
spec 5169 4725 5170
subst 5136 5138 5067 5166 5171
refl 5132
law 5173
subst 5135 5131 5067 5172 5174
+ 4558 4574
+ 4555 4612
= 5176 5177
spec 5159 64 5160
spec 5178 5058 5179
subst 5130 5132 5068 5175 5180
refl 5126
law 5182
subst 5129 5125 5068 5181 5183
+ 4982 1
+ 17 4612
= 5185 5186
spec 3794 4533 3795
spec 5187 5059 5188
subst 5064 5126 5069 5184 5189
subst 5064 5069 4980 5124 5190
* 51 4598
* 5050 4598
+ 5192 5193
* 51 4982
* 5054 4982
+ 5195 5196
= 5197 1
+ 4598 5193
+ 4982 5196
= 5200 5185
= 5196 1
+ 4532 4537
+ 4933 5203
+ 4557 4562
+ 4935 5205
= 5206 1
+ 4534 5203
+ 64 5208
+ 4559 5205
+ 4555 5210
= 5211 4574
+ 4559 4581
+ 4557 4588
= 5213 5214
+ 4655 1
+ 5 5216
= 4658 5217
all 5218
spec 34 4534 807
spec 5219 4532 5220
spec 5215 4537 5221
refl 5209
law 5223
subst 5212 5208 5058 5222 5224
spec 4938 5203 4939
subst 5207 5209 5059 5225 5226
* 5049 4598
+ 4943 5228
* 5 4982
* 5053 4982
+ 5230 5231
= 5232 1
+ 4933 5228
+ 4935 5231
= 5235 4936
= 5231 1
* 5049 5
* 5049 4533
+ 5238 5239
* 5053 17
* 5053 4558
+ 5241 5242
= 5243 1
+ 4532 5239
+ 4557 5242
= 5246 4581
= 5242 1
* 112 4533
* 1 5249
* 127 4558
* 5 5251
= 5252 59
= 5251 1
* 348 112
* 4526 127
= 5256 4394
refl 5255
law 5258
subst 5257 348 4533 4954 5259
= 1 5256
* 4526 1
* 127 238
= 5262 5263
all 4416
spec 86 112 807
spec 5265 17 5266
spec 5264 112 5267
subst 5261 5255 5249 5268 5259
subst 5254 5255 4781 5260 5269
subst 5254 4781 4536 4795 5270
refl 5250
law 5272
subst 5253 5249 4536 5271 5273
* 5053 1
* 5 4402
= 5275 5276
spec 85 112 4399
spec 5277 4533 5278
subst 5248 5250 4537 5274 5279
refl 5245
law 5281
subst 5247 5239 4537 5280 5282
+ 1 5242
= 5243 5284
= 5241 1
* 1 148
* 5 146
= 5288 59
spec 4952 5 4953
refl 5287
law 5291
subst 5289 148 4531 5290 5292
spec 5277 5 5278
subst 5286 5287 4532 5293 5294
refl 5240
law 5296
subst 5285 5238 4532 5295 5297
subst 5244 5245 5203 5283 5298
* 5053 25
+ 5241 5275
= 5300 5301
* 17 364
* 5303 8
* 5303 5
* 5303 1
+ 5305 5306
= 5304 5307
all 5308
spec 74 5049 807
spec 5309 5 5310
spec 5302 4533 5311
subst 5237 5240 5203 5299 5312
refl 5234
law 5314
subst 5236 5228 5203 5313 5315
+ 1 5231
= 5232 5317
refl 5229
law 5319
subst 5318 4943 4933 4948 5320
subst 5233 5234 5204 5316 5321
* 5054 1
+ 59 5275
= 5323 5324
spec 79 5049 3968
spec 5325 4598 5326
subst 5202 5229 5204 5322 5327
subst 5202 5204 5059 5227 5328
refl 5199
law 5330
subst 5201 5193 5059 5329 5331
+ 1 5196
= 5197 5333
= 5195 1
* 51 4533
+ 4364 5336
* 51 4558
+ 3414 5338
= 5339 1
+ 5 5336
+ 17 5338
= 5342 25
spec 56 4533 807
refl 5341
law 5345
subst 5343 5336 4533 5344 5346
+ 1 5338
= 5339 5348
spec 56 5 807
refl 5337
law 5351
subst 5349 4364 5 5350 5352
subst 5340 5341 4598 5347 5353
* 51 25
+ 3414 55
= 5355 5356
* 51 8
+ 4364 55
= 5358 5359
all 5360
spec 74 51 807
spec 5361 5 5362
spec 5357 4533 5363
subst 5335 5337 4598 5354 5364
refl 5194
law 5366
subst 5334 5192 4598 5365 5367
subst 5198 5199 5060 5332 5368
* 5055 1
+ 55 5323
= 5370 5371
spec 4060 5050 4061
spec 5372 4598 5373
subst 5057 5194 5060 5369 5374
subst 5057 5060 4980 5191 5375
* 5051 445
* 5055 4527
= 5378 5370
refl 5377
law 5380
subst 5379 445 4598 4958 5381
* 1 4527
= 4528 5383
= 666 1
+ 5050 51
+ 5054 51
= 5387 1
+ 51 5049
+ 1 5389
+ 5 216
+ 51 8
= 5391 5392
spec 34 1 807
spec 33 51 5394
spec 5393 5049 5395
+ 5049 51
+ 1 5397
+ 5053 51
+ 5 5399
= 5400 8
+ 5053 1
+ 1 5053
= 5402 5403
spec 15 5049 807
spec 5404 51 5405
refl 5398
law 5407
subst 5401 5397 5389 5406 5408
+ 5054 1
+ 5 5402
= 5410 5411
spec 22 5049 3837
spec 5412 51 5413
subst 5388 5398 5390 5409 5414
subst 5388 5390 5051 5396 5415
s 5050
= 1 5387
+ 5050 0
s 5419
+ 5054 0
s 5421
= 5422 193
add0 5050
law 5424
refl 5420
law 5426
subst 5423 5419 5050 5425 5427
addS 5050 0
law 5429
subst 5388 5420 5417 5428 5430
refl 5386
law 5432
subst 5418 5386 5417 5431 5433
= 666 193
= 568 1
* 4700 1
* 4037 5
= 5438 1
+ 55 238
+ 4364 4756
= 5441 1
+ 1 238
+ 5 4756
= 5444 8
spec 4952 1 4953
refl 5443
law 5447
subst 5445 238 5049 5446 5448
+ 1 4756
= 5441 5450
refl 5440
law 5452
subst 5451 55 1 4461 5453
subst 5442 5443 5050 5449 5454
* 4037 1
+ 55 4402
= 5456 5457
spec 4060 112 4061
spec 5458 1 5459
subst 5439 5440 5050 5455 5460
= 568 64
refl 288
law 5463
subst 5462 283 4700 4926 5464
subst 5436 5437 5050 5461 5465
refl 444
law 5467
subst 5435 288 5050 5466 5468
subst 5385 5417 5386 5434 5469
subst 5385 5386 5051 5416 5470
refl 446
law 5472
subst 5384 444 5051 5471 5473
subst 5048 5377 5052 5382 5474
subst 5048 5052 4980 5376 5475
refl 447
law 5477
subst 5047 446 4980 5476 5478
subst 4530 4981 4543 5046 5479
subst 4530 4543 451 4976 5480
gen 5481
gen 5482
gen 5483
gen 5484
mp 456 4525 5485
intro 5486
imp 423 3232
all 5488
imp 5489 89
all 5490
imp 5491 89
imp 204 5492
all 5493
spec 5493 1 807
spec 92 1 807
mp 92 5495 5496
intro 5497
imp 287 3232
all 5499
imp 5500 89
all 5501
imp 5502 89
imp 379 5503
imp 5493 5504
all 5505
= 7 0
imp 5507 89
all 5508
imp 5509 89
imp 5510 434
all 5511
imp 5512 89
all 5513
imp 5514 89
imp 97 5515
ind 5493
* 6 112
s 5518
* 5519 1
* 303 0
s 5521
= 5520 5522
imp 5523 89
all 5524
imp 5525 89
imp 5510 5526
all 5527
spec 5513 0 807
spec 181 1 807
imp 97 186
imp 1689 5531
= 665 17
imp 5533 89
all 5534
imp 5535 89
imp 108 1729
imp 5536 5537
all 5538
spec 125 193 807
spec 5539 0 5540
spec 5532 1 5541
mp 5510 5542 807
spec 97 1 807
mp 97 5543 5544
mp 180 5530 5545
intro 5546
dne 5547
intro 5548
gen 5549
mp 5528 5529 5550
intro 5551
intro 5552
mp 5516 5517 5553
spec 2401 5 2402
mp 102 5555 2404
mp 379 5556 807
mp 204 807 5557
= 7 561
imp 5559 89
all 5560
imp 5561 89
* 1845 17
s 5563
= 3242 5564
imp 5565 89
all 5566
imp 5567 89
imp 5562 5568
all 5569
imp 5570 89
all 5571
imp 5572 89
* 384 5
= 5574 3457
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
= 169 112
imp 5581 89
all 5582
imp 5583 89
= 113 112
imp 5585 89
all 5586
imp 5587 89
* 514 5
= 5589 3468
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 3223 5596
imp 3395 5597
imp 1843 5598
imp 1836 5599
imp 1311 1893
imp 229 5601
all 5602
* 685 5
s 3500
= 5604 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 379 5612
imp 1982 5613
imp 5603 5614
imp 1889 5615
all 5616
= 216 519
imp 5618 89
all 5619
imp 5620 89
= 59 690
imp 5622 89
all 5623
imp 5624 89
imp 363 5625
imp 229 5626
all 5627
* 1076 5
* 2074 1
s 5630
= 5629 5631
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 379 5638
imp 375 5639
imp 5628 5640
imp 5621 5641
all 5642
all 5643
spec 400 112 807
spec 5644 17 5645
spec 5617 17 5646
spec 5600 5 5647
mp 359 5648 807
mp 371 5649 807
spec 92 17 807
mp 5588 5650 5651
mp 5584 5652 807
= 7 563
imp 5654 89
all 5655
imp 5656 89
* 3596 17
s 5658
= 3628 5659
imp 5660 89
all 5661
imp 5662 89
imp 5657 5663
all 5664
imp 5665 89
all 5666
imp 5667 89
= 7 1228
imp 5669 89
all 5670
imp 5671 89
* 2144 1
* 2178 17
s 5674
= 5673 5675
imp 5676 89
all 5677
imp 5678 89
imp 5672 5679
all 5680
imp 5681 89
all 5682
imp 5683 89
* 127 5659
+ 5685 17
* 3596 5686
s 5687
= 3628 5688
imp 5689 89
all 5690
imp 5691 89
imp 5657 5692
all 5693
* 17 3457
+ 5695 1
spec 5682 5696 807
* 1076 1
= 5698 5
imp 5699 89
all 5700
imp 5701 89
s 3706
* 3291 5703
* 112 5703
+ 5705 5
* 1845 5706
s 5707
= 1 5688
* 3596 1
s 5710
* 127 5711
+ 5712 1
* 3596 5713
s 5714
* 3598 5711
= 5715 5716
* 2178 1
s 5718
* 5 5719
+ 5720 1
* 2178 5721
s 5722
* 2178 5
s 5724
* 5725 5719
= 5723 5726
all 5727
spec 411 1845 807
spec 5728 112 5729
spec 5717 5 5730
refl 5708
law 5732
subst 5709 5708 5704 5731 5733
= 1 127
imp 5735 89
* 3598 5659
= 3628 5737
imp 5738 89
all 5739
imp 5740 89
* 2178 364
s 5742
= 5698 5743
imp 5744 89
all 5745
imp 5746 89
* 5743 5
= 5698 5748
imp 5749 89
all 5750
imp 5751 89
imp 5747 5752
= 3548 17
imp 5754 89
all 5755
imp 5756 89
= 3548 69
imp 5758 89
all 5759
imp 5760 89
imp 5757 5761
all 5762
* 193 512
s 5764
spec 249 5765 807
spec 5763 3291 5766
spec 5753 5703 5767
= 7 364
imp 5769 89
all 5770
imp 5771 89
= 5673 5743
imp 5773 89
all 5774
imp 5775 89
imp 3625 5776
spec 5777 1 807
spec 209 127 3175
spec 252 1 807
spec 251 127 5780
mp 5657 5781 807
mp 1117 5779 5782
mp 5736 5783 807
mp 5772 5778 5784
mp 3632 5768 5785
mp 5741 807 5786
intro 5787
* 2178 112
s 5789
* 5743 5790
= 5673 5791
imp 5792 89
all 5793
imp 5794 89
subst 2637 1 127 807 2762
* 1228 690
s 5797
* 5798 1
= 5799 5
imp 5800 89
all 5801
imp 5802 89
* 5703 3291
= 1 5737
* 3598 1
* 1 3598
= 5806 5807
spec 66 3291 807
spec 5808 5703 5809
refl 5704
law 5811
subst 5805 5704 5804 5810 5812
* 563 519
s 5814
* 5815 1
= 5816 5659
imp 5817 89
all 5818
imp 5819 89
= 5799 5790
imp 5821 89
all 5822
imp 5823 89
* 5790 5
= 5799 5825
imp 5826 89
all 5827
imp 5828 89
imp 5824 5829
* 1442 735
s 5831
* 5832 1
= 5833 17
imp 5834 89
all 5835
imp 5836 89
= 5833 69
imp 5838 89
all 5839
imp 5840 89
imp 5837 5841
all 5842
spec 249 984 807
spec 5843 5703 5844
spec 5830 3291 5845
* 984 17
= 5847 5703
spec 5818 17 807
mp 5848 5849 807
intro 5850
mp 5820 5846 5851
subst 5803 5804 5704 5813 5852
subst 5795 127 1 5796 5853
mp 5741 807 5854
intro 5855
mp 5736 5788 5856
intro 5857
dne 5858
subst 5702 5704 5708 5734 5859
intro 5860
gen 5861
mp 5694 5697 5862
intro 5863
mp 5684 807 5864
intro 5865
gen 5866
mp 5577 807 5867
intro 5868
dne 5869
mp 5668 807 5870
intro 5871
gen 5872
mp 5580 5653 5873
intro 5874
dne 5875
mp 5573 807 5876
intro 5877
gen 5878
mp 5491 5558 5879
intro 5880
dne 5881
intro 5882
intro 5883
gen 5884
mp 5506 5554 5885
mp 5494 5498 5886
intro 5887
intro 5888
gen 5889
gen 5890
mp 443 5487 5891
intro 5892
s 148
* 17 5894
+ 5895 5
* 112 5896
s 5897
= 5898 1
* 17 17
* 5 5900
* 1 5901
* 1 17
+ 5903 4555
+ 5902 5904
+ 51 5905
s 348
* 5907 5894
= 1 5908
= 5908 1
+ 51 4555
+ 51 5903
* 5911 5912
+ 51 4533
+ 51 4531
* 5914 5915
= 5916 1
+ 5902 4555
+ 5912 5918
* 5 4536
+ 5920 4533
+ 5915 5921
= 5922 1
+ 5903 5918
+ 51 5924
+ 4531 5921
+ 51 5926
= 5927 216
+ 5920 1
+ 4531 5929
+ 4531 1
+ 5920 5931
= 5930 5932
+ 4556 8
+ 4556 1
+ 5 5935
= 5934 5936
all 5937
spec 34 5903 807
spec 5938 5902 5939
spec 5933 4555 5940
refl 5925
law 5942
subst 5928 5924 5905 5941 5943
+ 5915 1
+ 51 5931
= 5945 5946
+ 4056 1
= 5948 5392
all 5949
spec 23 51 807
spec 5950 5903 5951
spec 5947 5918 5952
subst 5923 5925 5906 5944 5953
* 51 5912
* 4555 5912
+ 5955 5956
* 51 5915
* 4533 5915
+ 5958 5959
= 5960 1
+ 5912 5956
+ 5915 5959
= 5963 5945
= 5959 1
+ 4555 5902
+ 4533 1
+ 1 4533
= 5967 5968
spec 15 4555 807
spec 5969 5902 5970
* 4555 5903
+ 4853 5972
* 4533 51
* 4533 4531
+ 5974 5975
= 5976 1
+ 4555 5972
+ 4533 5975
= 5979 5967
= 5975 1
* 1 5900
* 5 5982
* 5 4535
* 17 5984
= 5985 1
* 64 5900
spec 4862 5900 4863
* 59 5900
* 69 4535
* 1 4535
= 5990 5991
= 70 5903
spec 66 5 807
spec 5993 1 5994
refl 5989
law 5996
subst 5992 59 64 5995 5997
= 1 5990
* 148 1
* 112 59
= 6000 6001
all 6002
spec 86 5 807
spec 6003 1 6004
spec 84 5900 6005
subst 5999 5989 5983 6006 5997
subst 5986 5989 5987 5998 6007
subst 5986 5987 5902 5988 6008
* 17 5903
* 5 6010
* 112 4531
* 17 6012
= 6013 70
= 6012 1
* 5903 17
* 4531 1
* 5 238
= 6017 6018
spec 85 17 4399
spec 6019 17 6020
* 70 17
* 148 112
= 6023 5049
= 238 5049
spec 66 17 807
spec 6025 1 6026
refl 6022
law 6028
subst 6024 70 5903 6027 6029
= 1 6023
spec 4792 1 4793
spec 6002 17 6032
subst 6031 6022 6010 6033 6029
subst 6015 6022 6016 6030 6034
subst 6015 6016 5982 6021 6035
refl 6011
law 6037
subst 6014 6010 5982 6036 6038
* 17 238
= 4880 6040
spec 6003 17 6004
spec 6041 5903 6042
subst 5981 6011 5983 6039 6043
subst 5981 5983 5902 6009 6044
refl 5978
law 6046
subst 5980 5972 5902 6045 6047
+ 1 5975
= 5976 6049
spec 53 4555 807
refl 5973
law 6052
subst 6050 4853 4555 6051 6053
subst 5977 5978 5966 6048 6054
* 4533 216
+ 5974 4880
= 6056 6057
* 4558 8
* 4558 5
+ 6060 4786
= 6059 6061
all 6062
spec 74 4555 807
spec 6063 51 6064
spec 6058 5903 6065
subst 5965 5973 5966 6055 6066
subst 5965 5966 5918 5971 6067
refl 5962
law 6069
subst 5964 5956 5918 6068 6070
+ 1 5959
= 5960 6072
= 5958 1
* 51 51
* 51 5903
+ 6075 6076
* 51 4531
+ 6075 6078
= 6079 1
+ 51 6076
+ 51 6078
= 6082 216
spec 56 5903 807
refl 6081
law 6085
subst 6083 6076 5903 6084 6086
+ 1 6078
= 6079 6088
spec 56 51 807
refl 6077
law 6091
subst 6089 6075 51 6090 6092
subst 6080 6081 5912 6087 6093
* 51 216
+ 6075 55
= 6095 6096
spec 5361 51 5362
spec 6097 5903 6098
subst 6074 6077 5912 6094 6099
refl 5957
law 6101
subst 6073 5955 5912 6100 6102
subst 5961 5962 5919 6071 6103
* 5914 1
+ 55 4880
= 6105 6106
spec 4060 4555 4061
spec 6107 5912 6108
subst 5917 5957 5919 6104 6109
subst 5917 5919 5906 5954 6110
* 5911 402
* 5914 5894
= 6113 6105
= 5894 1
+ 5903 51
+ 1 4531
= 5931 6117
spec 15 5903 807
spec 6118 51 6119
s 5903
+ 4531 51
= 1 6122
= 6122 1
+ 5903 0
s 6125
+ 4531 0
s 6127
= 6128 193
add0 5903
law 6130
refl 6126
law 6132
subst 6129 6125 5903 6131 6133
addS 5903 0
law 6135
subst 6124 6126 6121 6134 6136
refl 6116
law 6138
subst 6123 6116 6121 6137 6139
= 5894 193
refl 402
law 6142
subst 6141 70 5903 6027 6143
subst 6115 6121 6116 6140 6144
subst 6115 6116 5912 6120 6145
refl 6112
law 6147
subst 6114 402 5912 6146 6148
* 1 5894
= 5908 6150
= 5907 1
+ 4555 51
spec 5969 51 5970
s 4555
+ 4533 51
= 1 6156
= 6156 1
+ 4555 0
s 6159
+ 4533 0
s 6161
= 6162 193
add0 4555
law 6164
refl 6160
law 6166
subst 6163 6159 4555 6165 6167
addS 4555 0
law 6169
subst 6158 6160 6155 6168 6170
refl 6153
law 6172
subst 6157 6153 6155 6171 6173
= 5907 193
spec 6025 5 6026
refl 407
law 6177
subst 6175 69 4555 6176 6178
subst 6152 6155 6153 6174 6179
subst 6152 6153 5911 6154 6180
refl 408
law 6182
subst 6151 407 5911 6181 6183
subst 5910 6112 5913 6149 6184
subst 5910 5913 5906 6111 6185
subst 5909 408 5906 6186 6183
+ 5905 51
+ 4531 4533
+ 5920 6189
+ 6190 51
= 6191 1
+ 51 5904
+ 5902 6193
+ 5920 216
+ 51 5929
= 6195 6196
* 17 4561
+ 6198 8
+ 6198 1
+ 5 6200
= 6199 6201
all 6202
spec 34 5902 807
spec 6203 51 6204
spec 6197 5904 6205
+ 5904 51
+ 5902 6207
+ 6189 51
+ 5920 6209
= 6210 5929
= 6209 1
+ 5903 5911
+ 4531 216
= 6214 5946
spec 5938 51 5939
spec 6215 4555 6216
+ 5903 6153
+ 4531 6156
= 6219 5931
refl 6218
law 6221
subst 6220 6153 5911 6154 6222
+ 6189 1
+ 4531 5967
= 6224 6225
+ 4556 5
+ 6227 1
= 6228 5934
all 6229
spec 23 5903 807
spec 6230 4555 6231
spec 6226 51 6232
subst 6212 6218 6213 6223 6233
subst 6212 6213 6193 6217 6234
refl 6208
law 6236
subst 6211 6207 6193 6235 6237
+ 6190 1
+ 5920 6224
= 6239 6240
+ 6198 5
+ 6242 1
= 6243 6199
all 6244
spec 23 5902 807
spec 6245 5904 6246
spec 6241 51 6247
subst 6192 6208 6194 6238 6248
subst 6192 6194 5906 6206 6249
s 5905
= 1 6191
+ 5905 0
s 6253
+ 6190 0
s 6255
= 6256 193
add0 5905
law 6258
refl 6254
law 6260
subst 6257 6253 5905 6259 6261
addS 5905 0
law 6263
subst 6192 6254 6251 6262 6264
refl 6188
law 6266
subst 6252 6188 6251 6265 6267
= 5898 193
= 5897 1
* 1 4555
+ 6271 5
+ 1 6272
* 17 6273
* 5 4533
+ 6275 17
+ 5 6276
* 112 6277
= 6278 1
* 17 6272
+ 70 6280
* 112 6276
+ 148 6282
= 6283 1
+ 5903 6280
+ 4531 6282
= 6286 5931
= 6282 1
* 17 6271
+ 6289 69
* 112 6275
+ 6291 348
= 6292 1
+ 5902 69
+ 5920 348
= 6295 5929
refl 6294
law 6297
subst 6296 69 4555 6176 6298
+ 1 348
= 6292 6300
= 6291 1
* 17 4555
* 1 6303
* 5 5249
= 6305 59
= 5249 1
* 4555 17
spec 6041 17 6042
* 69 17
= 5255 5049
refl 6310
law 6312
subst 6311 69 4555 6176 6313
= 1 5255
* 348 1
* 112 70
= 6316 6317
spec 4792 5 4793
spec 6318 17 6319
subst 6315 6310 6303 6320 6313
subst 6307 6310 6308 6314 6321
subst 6307 6308 5901 6309 6322
refl 6304
law 6324
subst 6306 6303 5901 6323 6325
* 5903 4555
spec 6019 4555 6020
* 70 4555
* 148 4533
= 6330 4534
refl 6329
law 6332
subst 6331 70 5903 6027 6333
= 1 6330
spec 6002 4555 6032
subst 6335 6329 6289 6336 6333
subst 6302 6329 6327 6334 6337
subst 6302 6327 6304 6328 6338
subst 6302 6304 5902 6326 6339
refl 6290
law 6341
subst 6301 6289 5902 6340 6342
subst 6293 6294 5918 6299 6343
+ 6275 1
* 112 6345
+ 6291 238
= 6346 6347
spec 4759 6271 4760
spec 6348 5 6349
subst 6288 6290 5918 6344 6350
refl 6285
law 6352
subst 6287 6280 5918 6351 6353
+ 1 6282
= 6283 6355
refl 6281
law 6357
subst 6356 70 5903 6027 6358
subst 6284 6285 5924 6354 6359
spec 4759 1 4760
spec 3904 6272 6361
subst 6279 6281 5924 6360 6362
subst 6279 5924 5905 5941 6363
= 5897 238
= 5896 1
+ 6272 1
+ 6276 5
= 6368 1
+ 6271 13
+ 6275 8
+ 5 6345
= 6371 6372
* 17 4558
+ 6374 8
+ 6374 1
+ 5 6376
= 6375 6377
all 6378
spec 34 6271 807
spec 6379 1 6380
spec 6373 5 6381
+ 6271 8
+ 6275 18
= 6384 6345
refl 6383
law 6386
subst 6385 8 13 4105 6387
+ 6276 1
+ 6275 25
= 6389 6390
+ 6374 5
+ 6392 1
= 6393 6375
all 6394
spec 23 6271 807
spec 6395 5 6396
spec 6391 1 6397
subst 6369 6383 6370 6388 6398
subst 6369 6370 6273 6382 6399
= 5896 13
= 5895 1
* 5 5912
* 17 5915
= 6404 1
+ 5 6271
spec 3201 6271 3202
* 5 5903
+ 3888 6408
* 17 4531
+ 3891 6410
= 6411 1
+ 5 6408
+ 17 6410
= 6414 25
= 6410 1
* 64 17
spec 4862 17 4863
* 59 17
* 69 112
= 6420 5049
refl 6419
law 6422
subst 6421 59 64 5995 6423
= 1 6420
spec 84 17 6005
subst 6425 6419 6408 6426 6423
subst 6416 6419 6417 6424 6427
subst 6416 6417 6271 6418 6428
refl 6413
law 6430
subst 6415 6408 6271 6429 6431
+ 1 6410
= 6411 6433
refl 6409
law 6435
subst 6434 3888 5 3914 6436
subst 6412 6413 6406 6432 6437
spec 3921 5903 3922
subst 6405 6409 6406 6438 6439
subst 6405 6406 6272 6407 6440
= 5895 70
refl 403
law 6443
subst 6442 402 5912 6146 6444
subst 6402 6403 6272 6441 6445
refl 404
law 6447
subst 6401 403 6272 6446 6448
subst 6366 6367 6273 6400 6449
refl 405
law 6451
subst 6365 404 6273 6450 6452
subst 6270 6274 5905 6364 6453
refl 406
law 6455
subst 6269 405 5905 6454 6456
subst 5899 6251 6188 6268 6457
subst 5899 6188 5906 6250 6458
subst 5899 5906 408 6187 6459
gen 6460
gen 6461
gen 6462
mp 412 5893 6463
intro 6464
* 1505 5
* 984 1
s 6467
= 6466 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
= 58 364
imp 6476 89
all 6477
spec 1842 193 807
spec 220 1 807
mp 220 6479 6480
= 113 127
imp 6482 89
all 6483
imp 6484 89
imp 635 186
imp 1651 6486
spec 5539 17 5540
spec 6487 112 6488
+ 193 5
= 6490 17
spec 421 5 807
+ 6 17
= 6493 1
+ 51 13
+ 168 5
= 1 6496
= 6496 1
+ 51 17
+ 6499 5
= 6500 1
+ 51 18
= 6502 216
refl 5392
law 6504
subst 6503 8 13 4105 6505
+ 6499 1
+ 51 25
= 6507 6508
spec 5950 5 5951
spec 6509 1 6510
subst 6501 5392 6495 6506 6511
= 6496 13
= 168 1
+ 5 51
spec 3201 51 3202
+ 17 51
= 1 6517
= 6517 1
+ 5 0
s 6520
+ 17 0
s 6522
= 6523 193
add0 5
law 6525
refl 6521
law 6527
subst 6524 6520 5 6526 6528
addS 5 0
law 6530
subst 6519 6521 6 6529 6531
refl 6515
law 6533
subst 6518 6515 6 6532 6534
subst 6514 6515 4056 6516 6535
refl 7
law 6537
subst 6513 6 4056 6536 6538
subst 6498 5948 6495 6512 6539
subst 6497 7 6495 6540 6538
+ 216 5
spec 5950 1 5951
spec 5949 5 6543
= 6493 42
= 6 1
+ 1 51
spec 15 1 807
spec 14 51 6548
= 1 6515
= 6515 1
+ 1 0
s 6552
= 6521 193
add0 1
law 6555
refl 6553
law 6557
subst 6554 6552 1 6556 6558
addS 1 0
law 6560
subst 6551 6553 193 6559 6561
refl 6547
law 6563
subst 6550 6547 193 6562 6564
subst 6546 6547 216 6549 6565
refl 6490
law 6567
subst 6545 193 216 6566 6568
subst 6494 6542 6495 6544 6569
subst 6494 6495 7 6541 6570
subst 6494 7 17 807 6571
mp 6491 6492 6572
intro 6573
mp 423 6489 6574
mp 6485 6575 807
mp 3223 6481 6576
* 2008 5
s 5816
= 6578 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
* 1505 1
* 1504 1504
* 1504 6588
s 6589
= 6587 6590
imp 6591 89
all 6592
= 216 1504
imp 6594 89
all 6595
imp 6596 89
spec 346 380 807
= 216 568
imp 6599 89
all 6600
imp 6601 89
imp 229 6602
imp 3403 6603
spec 236 168 807
spec 6604 364 6605
mp 3399 6606 3435
mp 1889 6607 807
mp 6597 6598 6608
* 563 690
s 6610
* 6611 5
s 5799
= 6612 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
* 561 17
* 561 2007
* 6621 6622
+ 6623 5
* 2008 6624
= 6625 6579
imp 6626 89
all 6627
imp 6628 89
* 283 5
* 283 1504
* 6630 6631
+ 6632 1
spec 6618 6633 807
* 1505 6633
* 984 6632
s 6636
= 6635 6637
spec 6627 6632 807
= 6625 1
* 1505 6632
+ 6641 6587
* 2008 6623
+ 6643 6578
= 6644 1
+ 6641 6590
* 2007 2007
* 2007 6647
s 6648
+ 6643 6649
= 6650 1
* 513 6632
s 6652
+ 6641 6653
* 1897 6623
s 6655
+ 6643 6656
= 6657 1
+ 1505 513
* 6659 6632
s 6660
+ 2008 1897
* 6662 6623
s 6663
* 1 6623
s 6665
= 6664 6666
= 1 5815
= 5815 1
+ 283 168
* 6670 512
s 6671
+ 561 283
* 6673 519
s 6674
= 6675 1
+ 1504 513
s 6677
= 1 6662
+ 2008 1
+ 2007 1
s 6681
= 6680 6682
spec 11 1504 807
spec 6683 513 6684
refl 6659
law 6686
subst 6679 6659 6678 6685 6687
= 6675 193
* 6673 1
+ 571 288
= 6690 6691
+ 563 5
* 6693 1
+ 2633 59
= 6694 6695
all 6696
spec 80 283 807
spec 6697 168 6698
spec 6692 512 6699
refl 6672
law 6701
subst 6689 6671 6677 6700 6702
subst 6676 6678 6659 6688 6703
* 1 519
s 6705
= 5815 6706
+ 283 17
s 6708
= 1 6673
addS 283 17
law 6711
refl 6670
law 6713
subst 6710 6670 6709 6712 6714
= 563 193
+ 561 112
= 1 6717
refl 6708
law 6719
subst 6718 6708 127 807 6720
refl 561
law 6722
subst 6716 127 6708 6721 6723
subst 4068 6709 6670 6715 6724
refl 984
law 6726
subst 6707 561 6670 6725 6727
subst 6669 6672 6659 6704 6728
subst 6668 984 6659 6729 6727
refl 6661
law 6731
subst 6667 6659 984 6730 6732
+ 6641 6652
s 6734
+ 6643 6655
s 6736
= 6737 193
= 1 6663
* 6662 1
* 2008 1
* 1897 1
+ 6741 6742
= 6740 6743
+ 6611 5
* 6745 1
* 6611 1
+ 6747 59
= 6746 6748
all 6749
spec 80 1505 807
spec 6750 513 6751
spec 6744 6632 6752
refl 6660
law 6754
subst 6739 6660 6734 6753 6755
refl 6735
law 6757
subst 6738 6734 6660 6756 6758
addS 6641 6652
law 6760
subst 6658 6735 6661 6759 6761
subst 6658 6661 6637 6733 6762
+ 6643 193
= 6650 6764
= 1 6655
= 6655 1
* 168 6630
* 512 6631
* 6768 6769
* 519 6622
* 1 6771
= 6772 6648
* 283 6621
= 1 6774
= 6774 1
* 168 5
* 283 6777
* 283 17
* 561 6779
= 6780 571
refl 6778
law 6782
subst 6781 6777 512 807 6783
+ 6275 4531
+ 4555 6785
+ 5 6786
= 1 6780
= 6780 1
+ 5 4555
* 4700 6790
* 4037 4538
= 6792 1
+ 6790 6785
+ 4538 1
+ 17 5967
= 6795 6796
spec 3794 4555 3795
spec 6797 6785 6798
* 51 6790
* 112 6790
+ 6800 6801
* 51 4538
* 127 4538
+ 6803 6804
= 6805 1
+ 6790 6801
+ 4538 6804
= 6808 6795
= 6804 1
+ 4531 6275
+ 1 4556
= 5935 6812
spec 15 4531 807
spec 6813 6275 6814
* 112 4555
+ 148 6816
* 127 4533
+ 146 6818
= 6819 1
+ 4531 6816
+ 4556 6818
= 6822 5935
= 6818 1
* 5 348
* 17 4526
= 6826 70
refl 6825
law 6828
subst 6827 348 4533 4954 6829
* 4531 17
* 4556 1
* 17 4402
= 6832 6833
spec 6003 112 6004
spec 6834 17 6835
* 148 17
* 146 112
= 6838 5049
refl 6837
law 6840
subst 6839 148 4531 5290 6841
= 1 6838
* 146 1
* 127 70
= 6844 6845
spec 5265 5 5266
spec 6846 17 6847
subst 6843 6837 6816 6848 6841
subst 6824 6837 6831 6842 6849
subst 6824 6831 6825 6836 6850
subst 6824 6825 6275 6830 6851
refl 6821
law 6853
subst 6823 6816 6275 6852 6854
+ 1 6818
= 6819 6856
refl 6817
law 6858
subst 6857 148 4531 5290 6859
subst 6820 6821 6811 6855 6860
* 127 25
+ 146 4402
= 6862 6863
* 364 8
+ 4404 4053
= 6865 6866
all 6867
spec 74 112 807
spec 6868 5 6869
spec 6864 4555 6870
subst 6810 6817 6811 6861 6871
subst 6810 6811 6785 6815 6872
refl 6807
law 6874
subst 6809 6801 6785 6873 6875
+ 1 6804
= 6805 6877
= 6803 1
* 51 4555
+ 4364 6880
+ 3414 5336
= 6882 1
+ 5 6880
+ 17 5336
= 6885 25
spec 56 4555 807
refl 6884
law 6888
subst 6886 6880 4555 6887 6889
+ 1 5336
= 6882 6891
refl 6881
law 6893
subst 6892 4364 5 5350 6894
subst 6883 6884 6790 6890 6895
spec 5357 4555 5363
subst 6879 6881 6790 6896 6897
refl 6802
law 6899
subst 6878 6800 6790 6898 6900
subst 6806 6807 6794 6876 6901
spec 5458 6790 5459
subst 6793 6802 6794 6902 6903
subst 6793 6794 6787 6799 6904
* 4700 6777
* 4037 6779
= 6907 5456
= 6779 1
* 6499 5
* 4700 17
= 6911 1
+ 4364 69
+ 3414 348
= 6914 1
+ 5 69
+ 17 348
= 6917 25
refl 6916
law 6919
subst 6918 69 4555 6176 6920
= 6914 6300
refl 6913
law 6923
subst 6922 4364 5 5350 6924
subst 6915 6916 6790 6921 6925
= 5437 5440
spec 4060 17 4061
spec 6927 5 6928
subst 6912 6913 6790 6926 6929
= 6779 5903
= 283 1
spec 1433 51 1434
= 1 4908
= 4908 1
= 4913 193
add0 17
law 6937
refl 6523
law 6939
subst 6936 6522 17 6938 6940
addS 17 0
law 6942
subst 6935 6523 168 6941 6943
refl 6517
law 6945
subst 6934 6517 168 6944 6946
subst 6932 6517 6499 6933 6947
refl 6777
law 6949
subst 6931 168 6499 6948 6950
subst 6909 6910 6790 6930 6951
refl 6906
law 6953
subst 6908 6777 6790 6952 6954
* 1 6779
= 6780 6956
subst 6957 283 4700 4926 6783
subst 6789 6906 6791 6955 6958
subst 6789 6791 6787 6905 6959
subst 6788 6778 6787 6960 6783
+ 5 4531
* 6499 6962
+ 17 4556
* 4700 6964
= 6965 1
+ 4555 6275
+ 6962 6967
+ 4533 6374
+ 6964 6969
= 6970 1
+ 4531 6967
+ 5 6972
+ 4556 6969
+ 17 6974
= 6975 25
= 6974 1
+ 4555 6811
+ 4556 6374
+ 4533 6979
= 6980 5967
refl 6978
law 6982
subst 6981 6811 6785 6815 6983
+ 4556 5967
+ 4533 5935
= 6985 6986
+ 4671 8
+ 4671 1
+ 5 6989
= 6988 6990
all 6991
spec 34 4531 807
spec 6992 4555 6993
spec 6987 6275 6994
subst 6977 6978 6786 6984 6995
refl 6973
law 6997
subst 6976 6972 6786 6996 6998
+ 6964 1
+ 17 5935
= 7000 7001
spec 3794 4531 3795
spec 7002 6967 7003
subst 6971 6973 6787 6999 7004
* 51 6962
* 17 6962
+ 7006 7007
* 51 6964
* 112 6964
+ 7009 7010
= 7011 1
+ 6962 7007
+ 6964 7010
= 7014 7000
= 7010 1
+ 69 6410
* 112 4556
+ 348 7018
= 7019 1
+ 4555 6410
+ 4533 7018
= 7022 5967
= 7018 1
* 4555 112
spec 6041 112 6042
* 348 127
= 7027 4394
refl 6420
law 7029
subst 7028 69 4555 6176 7030
= 1 7027
spec 6318 112 6319
subst 7032 6420 6410 7033 7030
subst 7024 6420 7025 7031 7034
subst 7024 7025 6275 7026 7035
refl 7021
law 7037
subst 7023 6410 6275 7036 7038
+ 1 7018
= 7019 7040
refl 7017
law 7042
subst 7041 69 4555 6176 7043
subst 7020 7021 6967 7039 7044
* 112 25
+ 348 238
= 7046 7047
spec 4759 5 4760
spec 7048 4531 7049
subst 7016 7017 6967 7045 7050
refl 7013
law 7052
subst 7015 7007 6967 7051 7053
+ 1 7010
= 7011 7055
= 7009 1
+ 4364 6078
* 51 4556
+ 3414 7059
= 7060 1
+ 5 6078
+ 17 7059
= 7063 25
spec 56 4531 807
refl 7062
law 7066
subst 7064 6078 4531 7065 7067
+ 1 7059
= 7060 7069
refl 7058
law 7071
subst 7070 4364 5 5350 7072
subst 7061 7062 6962 7068 7073
spec 5357 4531 5363
subst 7057 7058 6962 7074 7075
refl 7008
law 7077
subst 7056 7006 6962 7076 7078
subst 7012 7013 6968 7054 7079
spec 6927 6962 6928
subst 6966 7008 6968 7080 7081
subst 6966 6968 6787 7005 7082
* 6499 6630
* 4700 6621
= 7085 5437
= 6621 1
* 4700 5
* 4037 17
= 7089 1
+ 4364 148
+ 3414 146
= 7092 1
+ 5 148
+ 17 146
= 7095 25
refl 7094
law 7097
subst 7096 148 4531 5290 7098
+ 1 146
= 7092 7100
refl 7091
law 7102
subst 7101 4364 5 5350 7103
subst 7093 7094 6962 7099 7104
spec 5458 5 5459
subst 7090 7091 6962 7105 7106
= 6621 5903
refl 6630
law 7109
subst 7108 283 4700 4926 7110
subst 7087 7088 6962 7107 7111
refl 7084
law 7113
subst 7086 6630 6962 7112 7114
* 1 6621
= 6774 7116
refl 6768
law 7118
subst 7117 168 6499 6948 7119
subst 6776 7084 6963 7115 7120
subst 6776 6963 6787 7083 7121
subst 6776 6787 6778 6961 7122
subst 6776 6778 1504 6784 7123
subst 6775 6768 1504 7124 7119
* 2007 1
= 7126 6648
= 1 6771
= 6771 1
* 512 283
* 7130 1504
* 519 561
* 7132 2007
* 1 2007
= 7133 7134
* 519 1
= 7136 6705
spec 66 512 807
spec 7137 283 7138
refl 7131
law 7140
subst 7135 7130 1504 7139 7141
= 1 7133
* 7132 1
* 519 571
= 7144 7145
* 690 5
* 7147 1
* 690 59
= 7148 7149
all 7150
spec 86 512 807
spec 7151 283 7152
spec 7146 1504 7153
subst 7143 7131 6769 7154 7141
subst 7129 7131 6588 7142 7155
refl 6769
law 7157
subst 7128 6769 6588 7156 7158
refl 6589
law 7160
subst 7127 6588 6769 7159 7161
subst 6773 1504 6768 7125 7162
* 6621 1
* 1897 7164
* 6774 7136
= 7165 7166
* 3517 59
* 690 1
* 568 7169
= 7168 7170
all 7171
* 2629 59
* 1056 70
= 7173 7174
all 7175
all 7176
spec 354 168 807
spec 7177 512 7178
spec 7172 6630 7179
spec 7167 6631 7180
subst 6767 6770 6589 7163 7181
refl 6652
law 7183
subst 6766 6652 6589 7182 7184
refl 6646
law 7186
subst 6765 6589 6652 7185 7187
subst 6651 6654 6637 6763 7188
+ 6643 1
= 6644 7190
refl 6642
law 7192
subst 7191 6587 6590 807 7193
subst 6645 6646 6637 7189 7194
+ 6623 1
* 2008 7196
+ 6643 6741
= 7197 7198
* 6611 8
+ 6612 6747
= 7200 7201
all 7202
spec 74 1505 807
spec 7203 6632 7204
spec 7199 1 7205
subst 6640 6642 6637 7195 7206
mp 6638 6639 7207
intro 7208
mp 6629 6634 7209
intro 7210
mp 6620 807 7211
intro 7212
gen 7213
mp 6593 6609 7214
intro 7215
dne 7216
mp 6586 807 7217
intro 7218
gen 7219
mp 6478 6577 7220
intro 7221
dne 7222
mp 6475 807 7223
intro 7224
gen 7225
mp 378 807 7226
intro 7227
dne 7228
intro 7229
intro 7230
intro 7231
intro 7232
gen 7233
gen 7234
gen 7235
gen 7236
mp 401 6465 7237
intro 7238
* 4526 69
= 7240 1
* 112 83
* 112 69
* 127 7243
= 7244 1
* 112 4861
* 146 148
= 1 7247
spec 6846 70 6847
refl 350
law 7250
subst 7248 350 7246 7249 7251
= 7244 4402
= 7243 1
* 17 148
= 1 7255
= 7255 1
= 7255 70
refl 4861
law 7259
subst 7258 70 5903 6027 7260
subst 7257 6408 6271 6429 7261
subst 7256 4861 6271 7262 7260
* 17 64
= 6816 1
* 1 69
= 6825 59
refl 7266
law 7268
subst 7267 69 4555 6176 7269
* 5903 5
spec 6019 5 6020
* 70 5
= 6837 5903
refl 7273
law 7275
subst 7274 70 5903 6027 7276
= 1 6837
spec 6002 5 6032
subst 7278 7273 7264 7279 7276
subst 7265 7273 7271 7277 7280
subst 7265 7271 7266 7272 7281
subst 7265 7266 6271 7270 7282
= 7243 238
refl 83
law 7285
subst 7284 59 64 5995 7286
subst 7254 7264 6271 7283 7287
subst 7254 6271 4861 7263 7288
refl 7242
law 7290
subst 7253 83 4861 7289 7291
subst 7245 7246 350 7252 7292
spec 5264 59 5267
subst 7241 7242 350 7293 7294
gen 7295
gen 7296
gen 7297
gen 7298
mp 355 7239 7299
intro 7300
spec 337 1 807
mp 229 7302 807
* 168 1
* 17 5900
s 7305
= 7304 7306
imp 7307 89
all 7308
imp 7309 89
s 59
* 6 7311
= 7312 341
spec 7308 7311 807
s 64
* 193 7315
* 1 1
* 1 7317
s 7318
= 7316 7319
subst 2158 5 193 807 2160
s 6
* 6 5
s 7323
* 7322 7324
= 7325 1
+ 7317 7318
+ 7317 7327
+ 7317 7328
+ 1 7329
+ 1 7330
+ 1 7331
+ 51 7332
+ 51 7333
* 193 193
* 193 7335
s 7336
* 6 6
* 6 7338
s 7339
= 1 7340
= 7340 1
+ 7333 51
+ 339 340
+ 339 7344
+ 339 7345
+ 5 7346
+ 5 7347
+ 5 7348
+ 51 7349
+ 7350 51
= 7351 1
+ 7332 51
+ 51 7353
+ 7349 51
+ 51 7355
= 7356 216
= 7355 1
+ 51 7331
+ 1 7359
spec 5393 7331 5395
+ 7331 51
+ 1 7362
+ 7348 51
+ 5 7364
= 7365 8
= 7364 1
+ 51 7330
+ 1 7368
spec 5393 7330 5395
+ 7330 51
+ 1 7371
+ 7347 51
+ 5 7373
= 7374 8
= 7373 1
+ 51 7329
+ 1 7377
spec 5393 7329 5395
+ 7329 51
+ 1 7380
+ 7346 51
+ 5 7382
= 7383 8
= 7382 1
+ 51 7328
+ 7317 7386
+ 339 216
+ 339 1
+ 51 7389
= 7388 7390
+ 5900 8
+ 5900 1
+ 5 7393
= 7392 7394
all 7395
spec 34 7317 807
spec 7396 51 7397
spec 7391 7328 7398
+ 7328 51
+ 7317 7400
+ 7345 51
+ 339 7402
= 7403 7389
= 7402 1
+ 51 7327
+ 7317 7406
spec 7391 7327 7398
+ 7327 51
+ 7317 7409
+ 7344 51
+ 339 7411
= 7412 7389
= 7411 1
+ 51 7318
+ 7317 7415
spec 7391 7318 7398
+ 7318 51
+ 7317 7418
+ 340 51
+ 339 7420
= 7421 7389
+ 340 1
+ 1 340
= 7423 7424
spec 15 7318 807
spec 7425 51 7426
refl 7419
law 7428
subst 7422 7418 7415 7427 7429
+ 7344 1
+ 339 7423
= 7431 7432
+ 5900 5
+ 7434 1
= 7435 7392
all 7436
spec 23 7317 807
spec 7437 7318 7438
spec 7433 51 7439
subst 7414 7419 7416 7430 7440
subst 7414 7416 7406 7417 7441
refl 7410
law 7443
subst 7413 7409 7406 7442 7444
+ 7345 1
+ 339 7431
= 7446 7447
spec 7437 7327 7438
spec 7448 51 7449
subst 7405 7410 7407 7445 7450
subst 7405 7407 7386 7408 7451
refl 7401
law 7453
subst 7404 7400 7386 7452 7454
+ 7346 1
+ 339 7446
= 7456 7457
spec 7437 7328 7438
spec 7458 51 7459
subst 7385 7401 7387 7455 7460
subst 7385 7387 7377 7399 7461
refl 7381
law 7463
subst 7384 7380 7377 7462 7464
+ 7347 1
+ 5 7456
= 7466 7467
spec 22 7329 3837
spec 7468 51 7469
subst 7376 7381 7378 7465 7470
subst 7376 7378 7368 7379 7471
refl 7372
law 7473
subst 7375 7371 7368 7472 7474
+ 7348 1
+ 5 7466
= 7476 7477
spec 22 7330 3837
spec 7478 51 7479
subst 7367 7372 7369 7475 7480
subst 7367 7369 7359 7370 7481
refl 7363
law 7483
subst 7366 7362 7359 7482 7484
+ 7349 1
+ 5 7476
= 7486 7487
spec 22 7331 3837
spec 7488 51 7489
subst 7358 7363 7360 7485 7490
subst 7358 7360 7333 7361 7491
refl 7354
law 7493
subst 7357 7353 7333 7492 7494
+ 7350 1
+ 51 7486
= 7496 7497
spec 5950 7332 5951
spec 7498 51 7499
subst 7352 7354 7334 7495 7500
s 7333
= 1 7351
+ 7333 0
s 7504
+ 7350 0
s 7506
= 7507 193
add0 7333
law 7509
refl 7505
law 7511
subst 7508 7504 7333 7510 7512
addS 7333 0
law 7514
subst 7352 7505 7502 7513 7515
refl 7343
law 7517
subst 7503 7343 7502 7516 7518
= 7340 193
= 7339 1
+ 1 7317
+ 1 7522
+ 51 7523
* 216 7524
+ 5 339
+ 5 7526
+ 51 7527
* 4056 7528
= 7529 1
+ 1 7328
+ 7524 7531
+ 5 7345
+ 7528 7533
= 7534 1
+ 7523 7531
+ 51 7536
+ 7527 7533
+ 51 7538
= 7539 216
= 7538 1
+ 7522 7531
+ 1 7542
+ 7526 7533
+ 5 7544
= 7545 8
= 7544 1
+ 7317 7531
+ 1 7548
+ 339 7533
+ 5 7550
= 7551 8
+ 339 8
+ 5 7389
= 7553 7554
spec 7396 1 7397
spec 7555 7328 7556
refl 7549
law 7558
subst 7552 7548 7330 7557 7559
+ 7526 1
= 7561 7554
spec 22 7317 3837
spec 7562 7531 7563
subst 7547 7549 7331 7560 7564
refl 7543
law 7566
subst 7546 7542 7331 7565 7567
+ 7527 1
+ 5 7561
= 7569 7570
spec 22 7522 3837
spec 7571 7531 7572
subst 7541 7543 7332 7568 7573
refl 7537
law 7575
subst 7540 7536 7332 7574 7576
+ 7528 1
+ 51 7569
= 7578 7579
spec 5950 7523 5951
spec 7580 7531 7581
subst 7535 7537 7333 7577 7582
* 51 7524
* 1 7524
+ 7584 7585
* 51 7528
* 5 7528
+ 7587 7588
= 7589 1
+ 7524 7585
+ 7528 7588
= 7592 7578
= 7588 1
* 1 7523
+ 52 7595
* 5 7527
+ 3888 7597
= 7598 1
+ 1 7595
+ 5 7597
= 7601 8
= 7597 1
* 1 7522
+ 7317 7604
* 5 7526
+ 339 7606
= 7607 7389
* 5 8
+ 339 59
= 7609 7610
spec 73 1 3942
spec 7611 7317 7612
refl 7605
law 7614
subst 7608 7604 7327 7613 7615
spec 7611 7522 7612
subst 7603 7605 7328 7616 7617
refl 7600
law 7619
subst 7602 7595 7328 7618 7620
+ 1 7597
= 7598 7622
refl 7596
law 7624
subst 7623 52 1 3950 7625
subst 7599 7600 7531 7621 7626
spec 3957 7523 3958
subst 7594 7596 7531 7627 7628
refl 7591
law 7630
subst 7593 7585 7531 7629 7631
+ 1 7588
= 7589 7633
= 7587 1
* 51 7523
+ 6075 7636
* 51 7527
+ 6075 7638
= 7639 1
+ 51 7636
+ 51 7638
= 7642 216
= 7638 1
* 51 7522
+ 55 7645
* 51 7526
+ 4364 7647
= 7648 1
+ 1 7645
+ 5 7647
= 7651 8
= 7647 1
* 51 7317
+ 55 7654
* 51 339
+ 4364 7656
= 7657 1
+ 1 7654
+ 5 7656
= 7660 8
spec 56 7317 807
refl 7659
law 7663
subst 7661 7654 7317 7662 7664
+ 1 7656
= 7657 7666
refl 7655
law 7668
subst 7667 55 1 4461 7669
subst 7658 7659 7522 7665 7670
spec 5361 1 5362
spec 5360 7317 7672
subst 7653 7655 7522 7671 7673
refl 7650
law 7675
subst 7652 7645 7522 7674 7676
+ 1 7647
= 7648 7678
refl 7646
law 7680
subst 7679 55 1 4461 7681
subst 7649 7650 7523 7677 7682
spec 5360 7522 7672
subst 7644 7646 7523 7683 7684
refl 7641
law 7686
subst 7643 7636 7523 7685 7687
+ 1 7638
= 7639 7689
refl 7637
law 7691
subst 7690 6075 51 6090 7692
subst 7640 7641 7524 7688 7693
spec 6097 7523 6098
subst 7635 7637 7524 7694 7695
refl 7586
law 7697
subst 7634 7584 7524 7696 7698
subst 7590 7591 7532 7632 7699
spec 4060 1 4061
spec 4059 7524 7701
subst 7530 7586 7532 7700 7702
subst 7530 7532 7333 7583 7703
* 216 7335
* 4056 7338
= 7706 4057
= 7338 1
* 216 216
* 4056 4056
= 7710 1
+ 216 7522
spec 5949 7522 6543
* 1 216
+ 6095 7714
* 51 4056
* 5 4056
+ 7716 7717
= 7718 1
+ 216 7714
+ 4056 7717
= 7721 5948
= 7717 1
+ 52 7317
+ 3888 339
+ 1 339
= 7725 7726
refl 7724
law 7728
subst 7727 52 1 3950 7729
spec 3957 1 3958
subst 7723 7724 7522 7730 7731
refl 7720
law 7733
subst 7722 7714 7522 7732 7734
+ 1 7717
= 7718 7736
= 7716 1
+ 6075 4364
= 7739 1
+ 51 55
+ 51 4364
= 7742 216
refl 7741
law 7744
subst 7743 55 1 4461 7745
+ 1 4364
= 7739 7747
refl 6096
law 7749
subst 7748 6075 51 6090 7750
subst 7740 7741 216 7746 7751
spec 6097 1 6098
subst 7738 6096 216 7752 7753
refl 7715
law 7755
subst 7737 6095 216 7754 7756
subst 7719 7720 7712 7735 7757
spec 4059 216 7701
subst 7711 7715 7712 7758 7759
subst 7711 7712 7524 7713 7760
* 216 193
* 4056 6
= 7763 4057
refl 7762
law 7765
subst 7764 193 216 6566 7766
* 1 6
= 7338 7768
refl 7335
law 7770
subst 7769 193 216 6566 7771
subst 7708 7762 7709 7767 7772
subst 7708 7709 7524 7761 7773
refl 7705
law 7775
subst 7707 7335 7524 7774 7776
* 1 7338
= 7339 7778
refl 7336
law 7780
subst 7779 193 216 6566 7781
subst 7521 7705 7525 7777 7782
subst 7521 7525 7333 7704 7783
refl 7337
law 7785
subst 7520 7336 7333 7784 7786
subst 7342 7502 7343 7519 7787
subst 7342 7343 7334 7501 7788
subst 7341 7337 7334 7789 7786
+ 51 216
+ 51 7522
* 7791 7792
+ 51 4056
+ 51 7526
* 7794 7795
= 7796 1
+ 1 7531
+ 51 7798
+ 7792 7799
+ 5 7533
+ 51 7801
+ 7795 7802
= 7803 1
+ 7522 7799
+ 51 7805
+ 7526 7802
+ 51 7807
= 7808 216
= 7807 1
+ 7317 7799
+ 1 7811
+ 339 7802
+ 5 7813
= 7814 8
= 7813 1
+ 7317 7798
+ 51 7817
+ 339 7801
+ 51 7819
= 7820 216
= 7819 1
spec 7555 7531 7556
subst 7822 7549 7331 7560 7823
refl 7818
law 7825
subst 7821 7817 7331 7824 7826
spec 7391 7798 7398
subst 7816 7818 7359 7827 7828
refl 7812
law 7830
subst 7815 7811 7359 7829 7831
spec 7562 7799 7563
subst 7810 7812 7360 7832 7833
subst 7810 7360 7333 7361 7834
refl 7806
law 7836
subst 7809 7805 7333 7835 7837
+ 7795 1
+ 51 7561
= 7839 7840
spec 5950 7522 5951
spec 7841 7799 7842
subst 7804 7806 7334 7838 7843
* 51 7792
* 216 7792
+ 7845 7846
* 51 7795
* 4056 7795
+ 7848 7849
= 7850 1
+ 7792 7846
+ 7795 7849
= 7853 7839
= 7849 1
+ 1 7327
+ 7792 7856
+ 5 7344
+ 7795 7858
= 7859 1
+ 7522 7856
+ 51 7861
+ 7526 7858
+ 51 7863
= 7864 216
= 7863 1
+ 7317 7856
+ 1 7867
+ 339 7858
+ 5 7869
= 7870 8
spec 7555 7327 7556
refl 7868
law 7873
subst 7871 7867 7531 7872 7874
spec 7562 7856 7563
subst 7866 7868 7798 7875 7876
refl 7862
law 7878
subst 7865 7861 7798 7877 7879
spec 7841 7856 7842
subst 7860 7862 7799 7880 7881
* 1 7792
+ 7845 7883
* 5 7795
+ 7848 7885
= 7886 1
+ 7792 7883
+ 7795 7885
= 7889 7839
= 7885 1
+ 52 7604
+ 3888 7606
= 7893 1
+ 1 7604
+ 5 7606
= 7896 8
refl 7895
law 7898
subst 7897 7604 7327 7613 7899
+ 1 7606
= 7893 7901
refl 7892
law 7903
subst 7902 52 1 3950 7904
subst 7894 7895 7856 7900 7905
spec 3957 7522 3958
subst 7891 7892 7856 7906 7907
refl 7888
law 7909
subst 7890 7883 7856 7908 7910
+ 1 7885
= 7886 7912
= 7848 1
+ 6075 7645
+ 6075 7647
= 7916 1
+ 51 7645
+ 51 7647
= 7919 216
refl 7918
law 7921
subst 7920 7645 7522 7674 7922
= 7916 7678
refl 7915
law 7925
subst 7924 6075 51 6090 7926
subst 7917 7918 7792 7923 7927
spec 6097 7522 6098
subst 7914 7915 7792 7928 7929
refl 7884
law 7931
subst 7913 7845 7792 7930 7932
subst 7887 7888 7857 7911 7933
spec 4059 7792 7701
subst 7855 7884 7857 7934 7935
subst 7855 7857 7799 7882 7936
refl 7852
law 7938
subst 7854 7846 7799 7937 7939
+ 1 7849
= 7850 7941
refl 7847
law 7943
subst 7942 7845 7792 7930 7944
subst 7851 7852 7800 7940 7945
* 7794 1
+ 55 4057
= 7947 7948
spec 4060 216 4061
spec 7949 7792 7950
subst 7797 7847 7800 7946 7951
subst 7797 7800 7334 7844 7952
* 193 1
s 7954
* 7791 7955
* 7794 7324
= 7957 7947
= 7324 1
+ 7522 51
+ 7526 51
= 7961 1
+ 51 7317
+ 1 7963
spec 5393 7317 5395
+ 7317 51
+ 1 7966
+ 339 51
+ 5 7968
= 7969 8
= 7389 7726
spec 15 7317 807
spec 7971 51 7972
refl 7967
law 7974
subst 7970 7966 7963 7973 7975
spec 7562 51 7563
subst 7962 7967 7964 7976 7977
subst 7962 7964 7792 7965 7978
s 7522
= 1 7961
+ 7522 0
s 7982
+ 7526 0
s 7984
= 7985 193
add0 7522
law 7987
refl 7983
law 7989
subst 7986 7982 7522 7988 7990
addS 7522 0
law 7992
subst 7962 7983 7980 7991 7993
refl 7960
law 7995
subst 7981 7960 7980 7994 7996
= 7324 193
= 7323 1
* 216 1
* 4056 5
= 8001 1
+ 55 7317
+ 4364 339
= 8004 7726
refl 8003
law 8006
subst 8005 55 1 4461 8007
spec 4059 1 7701
subst 8002 8003 7522 8008 8009
= 7323 64
refl 7954
law 8012
subst 8011 193 216 6566 8013
subst 7999 8000 7522 8010 8014
refl 7955
law 8016
subst 7998 7954 7522 8015 8017
subst 7959 7980 7960 7997 8018
subst 7959 7960 7792 7979 8019
refl 7956
law 8021
subst 7958 7955 7792 8020 8022
* 1 7324
= 7325 8024
s 193
= 7322 1
+ 216 51
+ 4056 51
= 8029 1
+ 51 6547
+ 51 6515
= 8032 216
refl 8031
law 8034
subst 8033 6547 216 6549 8035
spec 5949 51 6543
subst 8030 8031 7791 8036 8037
s 216
= 1 8029
+ 216 0
s 8041
+ 4056 0
s 8043
= 8044 193
add0 216
law 8046
refl 8042
law 8048
subst 8045 8041 216 8047 8049
addS 216 0
law 8051
subst 8030 8042 8039 8050 8052
refl 8028
law 8054
subst 8040 8028 8039 8053 8055
= 7322 193
refl 8026
law 8058
subst 8057 193 216 6566 8059
subst 8027 8039 8028 8056 8060
subst 8027 8028 7791 8038 8061
* 8026 7955
refl 8063
law 8064
subst 8025 8026 7791 8062 8065
subst 7326 7956 7793 8023 8066
subst 7326 7793 7334 7953 8067
subst 7326 7334 7337 7790 8068
subst 7320 193 5 7321 8069
mp 7313 7314 8070
intro 8071
mp 7310 807 8072
intro 8073
gen 8074
mp 196 7303 8075
intro 8076
dne 8077
intro 8078
gen 8079
mp 347 7301 8080
intro 8081
spec 198 1 807
= 0 1
imp 8084 89
imp 229 8085
spec 189 0 807
spec 8086 1 8087
mp 229 8088 807
subst 2637 1 0 807 2762
mp 8084 8089 8090
intro 8091
mp 192 8083 8092
intro 8093
gen 8094
mp 338 8082 8095
intro 8096
imp 316 89
all 8098
= 2422 17
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
imp 616 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
* 193 5
spec 300 8110 807
spec 8109 17 8111
imp 624 89
all 8113
imp 8114 89
spec 8113 1 807
imp 2429 624
* 381 1
+ 8118 5
= 8119 512
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 1279 8124
imp 8125 89
imp 8126 1704
all 8127
= 309 519
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 307 8133
imp 8134 89
= 519 318
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 307 8140
imp 8141 89
imp 8135 8142
all 8143
all 8144
spec 329 112 807
spec 8145 17 8146
spec 8128 5 8147
spec 8117 1 8148
mp 316 8149 807
mp 325 8116 8150
intro 8151
mp 8115 807 8152
intro 8153
gen 8154
mp 8099 8112 8155
intro 8156
dne 8157
gen 8158
gen 8159
gen 8160
mp 336 8097 8161
intro 8162
mp 315 807 2568
intro 8164
dne 8165
mp 307 807 8166
mp 313 807 807
intro 8168
intro 8169
mp 315 807 8170
intro 8171
dne 8172
spec 464 1 807
= 364 1
= 1 2581
subst 8176 309 127 807 2592
subst 8175 309 318 2593 8177
mp 319 8174 8178
intro 8179
mp 466 807 8180
intro 8181
gen 8182
mp 312 8173 8183
intro 8184
dne 8185
mp 322 8167 8186
intro 8187
intro 8188
gen 8189
gen 8190
gen 8191
gen 8192
mp 330 8163 8193
intro 8194
= 289 168
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 287 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 299 8205
all 8206
= 7 168
imp 8208 89
all 8209
imp 8210 89
+ 7304 5
= 8212 0
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 8211 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
ind 299
+ 58 0
= 8224 0
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 220 8229
imp 8230 89
spec 8220 0 807
mp 220 807 6480
* 193 0
+ 8234 0
= 8235 0
spec 8226 0 807
* 6 0
+ 8238 0
= 8239 1
mul0 193
law 8241
add0 8234
law 8243
subst 8240 8234 0 8242 8244
mp 8236 8237 8245
intro 8246
mp 8228 8233 8247
intro 8248
mp 8231 8232 8249
intro 8250
mp 8222 8223 8251
+ 571 5
= 8253 283
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 5562 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
mp 293 807 807
intro 8264
intro 8265
mp 295 807 8266
intro 8267
dne 8268
+ 2633 5
= 8270 561
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 5657 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
= 6 283
imp 8281 89
+ 734 1
= 8283 561
imp 8284 89
all 8285
imp 8286 89
+ 571 168
= 8288 283
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8287 8293
imp 8294 89
spec 8278 6 807
imp 6514 89
+ 812 1
= 8298 5
imp 8299 89
all 8300
imp 8301 89
imp 8297 8302
imp 1729 8303
spec 210 6 807
spec 8304 283 8305
mp 1672 8306 807
mp 8282 8307 807
mp 8287 807 8308
+ 288 6
= 8310 168
spec 8290 1 807
+ 568 168
= 8313 1
s 289
s 2615
= 8316 193
refl 8315
law 8318
subst 8317 289 17 807 8319
addS 288 5
law 8321
subst 8314 8315 168 8320 8322
mp 8311 8312 8323
intro 8324
mp 8292 8309 8325
intro 8326
mp 8295 8296 8327
intro 8328
mp 8280 807 8329
intro 8330
+ 571 0
= 8332 283
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 3403 8337
imp 8338 89
spec 8278 0 807
spec 220 112 807
mp 3403 807 8341
* 283 193
+ 8343 0
= 8344 168
spec 8334 193 807
+ 3068 0
= 8347 1
+ 288 283
= 2908 1
+ 64 1
+ 64 168
= 8351 8352
= 1 561
= 1 168
refl 6
law 8356
subst 8355 6 283 807 8357
refl 283
law 8359
subst 8354 283 6 8358 8360
+ 58 6
refl 8362
law 8363
subst 8353 6 283 8361 8364
subst 8350 8310 168 8323 8365
mulS 283 1
law 8367
add0 8343
law 8369
subst 8348 8343 8349 8368 8370
subst 8348 8349 168 8366 8371
mp 8345 8346 8372
intro 8373
mp 8336 8342 8374
intro 8375
mp 8339 8340 8376
intro 8377
mp 8280 807 8378
intro 8379
mp 8282 8331 8380
intro 8381
dne 8382
mp 8280 807 8383
intro 8384
gen 8385
mp 292 8269 8386
intro 8387
dne 8388
intro 8389
mp 295 807 2797
intro 8391
dne 8392
mp 287 8390 8393
mp 8263 807 8394
intro 8395
gen 8396
mp 298 807 8397
intro 8398
dne 8399
intro 8400
gen 8401
mp 8207 8252 8402
gen 8403
mp 301 8195 8404
intro 8405
= 8 283
imp 8407 89
all 8408
imp 8409 89
imp 8410 268
imp 229 8411
all 8412
imp 8413 272
imp 8414 89
imp 8415 89
imp 229 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 280 8421
all 8422
= 8 0
imp 8424 89
all 8425
imp 8426 89
imp 8427 268
imp 229 8428
all 8429
imp 8430 200
imp 8431 89
imp 8432 89
imp 229 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
ind 280
= 59 168
imp 8440 89
all 8441
imp 8442 89
imp 8427 8443
imp 229 8444
all 8445
imp 102 89
imp 8446 8447
imp 8448 89
imp 8449 89
imp 220 8450
imp 8451 89
spec 8436 193 807
= 216 0
imp 8454 89
all 8455
imp 8456 89
spec 181 0 807
imp 108 229
imp 225 8459
all 8460
spec 125 51 807
spec 8461 1 8462
spec 8460 0 8463
mp 229 8464 807
mp 8427 8465 807
mp 8457 8458 8466
intro 8467
dne 8468
intro 8469
intro 8470
gen 8471
mp 8446 807 8472
mp 102 8473 2404
intro 8474
mp 8449 8233 8475
intro 8476
mp 8452 8453 8477
intro 8478
mp 8438 8439 8479
= 8 561
imp 8481 89
all 8482
imp 8483 89
imp 8484 268
imp 229 8485
all 8486
imp 635 89
imp 8487 8488
imp 8489 89
imp 8490 89
imp 229 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
* 5 168
= 216 8497
imp 8498 89
all 8499
imp 8500 89
* 17 283
= 59 8502
imp 8503 89
all 8504
imp 8505 89
imp 8410 8506
imp 229 8507
all 8508
= 113 8497
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 8509 8514
imp 8515 89
imp 8516 89
imp 8501 8517
imp 8518 89
spec 8494 7768 807
= 216 168
imp 8521 89
all 8522
imp 8523 89
spec 236 1 807
spec 235 6 8525
mp 229 8526 807
spec 220 5 807
mp 8524 8527 8528
mp 8501 807 8529
imp 8355 89
= 70 112
imp 8532 89
all 8533
imp 8534 89
= 70 148
imp 8536 89
all 8537
imp 8538 89
imp 8535 8539
spec 249 1 807
spec 248 5 8541
spec 8540 168 8542
imp 363 416
imp 229 8544
spec 8545 1 807
mp 229 8546 807
spec 251 17 5780
spec 209 168 3175
mp 8410 8549 807
mp 8531 8550 807
mp 287 8548 8551
mp 264 8547 8552
mp 268 8543 8553
mp 8506 807 8554
intro 8555
= 64 8497
spec 8504 5 807
= 5903 8502
subst 2637 1 168 807 2762
* 1 283
= 288 8561
spec 66 168 807
spec 8562 5 8563
subst 8559 168 1 8560 8564
mp 8557 8558 8565
intro 8566
mp 8506 807 8567
intro 8568
mp 8531 8556 8569
intro 8570
dne 8571
intro 8572
intro 8573
gen 8574
mp 8509 807 8575
= 8 8497
imp 8577 89
all 8578
imp 8579 89
spec 1425 1 1426
spec 3342 7768 8581
mp 121 8582 807
spec 259 1 807
spec 258 6 8584
mp 8524 8585 8528
mp 8580 8583 8586
mp 8513 8576 8587
intro 8588
mp 8516 8530 8589
intro 8590
mp 8519 8520 8591
intro 8592
intro 8593
mp 121 807 807
intro 8595
intro 8596
mp 273 807 8597
intro 8598
dne 8599
mp 121 8594 8600
intro 8601
mp 271 807 807
intro 8603
intro 8604
mp 273 807 8605
intro 8606
dne 8607
mp 271 8602 8608
intro 8609
mp 274 807 807
intro 8611
intro 8612
mp 276 807 8613
intro 8614
dne 8615
mp 274 8610 8616
intro 8617
mp 276 807 1629
intro 8619
dne 8620
mp 229 8618 8621
intro 8622
mp 277 8623 807
mp 8496 807 8624
intro 8625
gen 8626
mp 279 807 8627
intro 8628
dne 8629
intro 8630
gen 8631
mp 8423 8480 8632
gen 8633
mp 282 8406 8634
intro 8635
+ 3891 1
= 8637 69
imp 8638 89
all 8639
imp 8640 89
= 25 3891
imp 8642 89
all 8643
imp 8644 89
= 113 4745
imp 8646 89
all 8647
imp 8648 89
+ 4745 1
= 8650 5
imp 8651 89
all 8652
imp 8653 89
imp 8654 121
imp 8649 8655
spec 3343 3888 3344
spec 8656 59 8657
= 5 3888
spec 3182 3888 3183
= 1 3891
refl 3888
law 8662
subst 8661 3888 5 3914 8663
mp 8659 8660 8664
mp 8645 8658 8665
= 8650 148
imp 8667 89
all 8668
imp 8669 89
imp 229 8670
imp 5588 8671
= 147 4756
imp 8673 89
all 8674
imp 8675 89
imp 108 8676
imp 3395 8677
all 8678
= 1109 112
imp 8680 89
all 8681
imp 8682 89
* 364 17
+ 8684 1
= 8685 148
imp 8686 89
all 8687
imp 8688 89
imp 108 8689
imp 8683 8690
all 8691
all 8692
spec 157 5 807
spec 8693 5 8694
spec 8679 51 8695
spec 8672 1 8696
mp 1664 8697 1666
mp 229 8698 807
mp 8641 8666 8699
intro 8700
gen 8701
gen 8702
mp 260 8636 8703
intro 8704
+ 6517 1
= 8706 6515
imp 8707 89
all 8708
imp 8709 89
= 4623 18
imp 8711 89
all 8712
imp 8713 89
imp 8714 3340
all 8715
spec 166 5 807
spec 8716 1 8717
spec 164 51 8718
= 169 6515
imp 8720 89
all 8721
imp 8722 89
= 8706 168
imp 8724 89
all 8725
imp 8726 89
+ 4908 1
= 8728 283
imp 8729 89
all 8730
imp 8731 89
= 8728 5
imp 8733 89
all 8734
imp 8735 89
imp 1729 8736
imp 8732 8737
+ 4069 1
= 8739 17
imp 8740 89
all 8741
imp 8742 89
= 8739 5
imp 8744 89
all 8745
imp 8746 89
imp 108 8747
imp 8743 8748
all 8749
spec 125 6515 807
spec 8750 6 8751
spec 8738 6547 8752
= 6515 6
imp 6519 8736
spec 110 6515 807
spec 8755 6 8756
subst 8355 6 4056 6536 8357
subst 6519 4056 6 8758 6516
mp 8754 8757 8759
mp 8727 8753 8760
= 7 6515
imp 8762 89
all 8763
imp 8764 89
= 665 168
imp 8766 89
all 8767
imp 8768 89
imp 186 1729
imp 8769 8770
spec 1742 193 1743
spec 8771 6547 8772
mp 173 8773 807
= 193 6547
imp 6546 186
spec 110 193 807
spec 8776 6547 8777
subst 6550 6547 216 6549 6564
subst 6546 216 6547 8779 6566
mp 8775 8778 8780
mp 8765 8774 8781
mp 8723 8761 8782
mp 8710 8719 8783
intro 8784
gen 8785
gen 8786
mp 253 8705 8787
intro 8788
= 4402 348
imp 8790 89
all 8791
imp 8792 89
* 112 64
= 8794 69
spec 8791 64 807
* 127 4555
= 8797 1
* 238 5
* 4756 17
= 8800 5903
refl 8799
law 8802
subst 8801 238 17 807 8803
= 1 8800
spec 5265 1 5266
spec 4791 5 8806
subst 8805 8799 8794 8807 8803
subst 8798 8799 69 8804 8808
mp 8795 8796 8809
intro 8810
mp 8793 807 8811
intro 8812
gen 8813
mp 241 807 8814
intro 8815
dne 8816
intro 8817
gen 8818
gen 8819
gen 8820
mp 250 8789 8821
intro 8822
+ 6075 1
= 8824 69
imp 8825 89
all 8826
imp 8827 89
= 216 6075
imp 8829 89
all 8830
imp 8831 89
= 8824 5
imp 8833 89
all 8834
imp 8835 89
imp 8836 229
imp 8832 8837
spec 8461 6075 8462
spec 8838 59 8839
= 51 6075
= 51 1
imp 8842 229
spec 110 51 807
spec 8843 6075 8844
= 1 6075
refl 6075
law 8847
subst 8846 6075 51 6090 8848
mp 8841 8845 8849
mp 8832 8840 8850
= 8824 148
imp 8852 89
all 8853
imp 8854 89
imp 229 8855
imp 493 8856
= 3415 4756
imp 8858 89
all 8859
imp 8860 89
imp 108 8861
imp 359 8862
all 8863
spec 3430 5 3431
spec 8864 51 8865
spec 8857 1 8866
mp 225 8867 807
mp 229 8868 807
mp 8828 8851 8869
intro 8870
intro 8871
gen 8872
gen 8873
mp 237 8823 8874
intro 8875
imp 97 220
spec 175 0 807
spec 8877 1 8878
mp 97 8879 5544
gen 8880
mp 221 8876 8881
intro 8882
spec 1742 1 1743
spec 5538 5 8884
spec 2127 1 2128
mp 108 8886 807
mp 187 8887 807
mp 186 8885 8888
mp 204 8889 807
mp 1720 1721 8890
intro 8891
dne 8892
intro 8893
intro 8894
gen 8895
gen 8896
mp 215 8883 8897
intro 8898
mp 192 8083 807
= 562 112
imp 8901 89
all 8902
imp 8903 89
spec 8902 1 807
+ 561 5
= 8906 1
= 1 133
refl 135
law 8909
subst 8908 135 17 807 8910
subst 3705 17 135 8911 3712
= 8906 128
+ 51 1432
+ 112 193
+ 127 6
= 1 8916
= 8916 1
+ 112 216
+ 127 4056
= 8920 1
+ 51 113
+ 51 1214
= 8923 216
spec 4294 1 4295
refl 8922
law 8926
subst 8924 113 1432 8925 8927
+ 127 216
+ 51 128
= 8929 8930
spec 4306 51 4307
spec 8931 1 8932
subst 8921 8922 8914 8928 8933
= 8916 128
refl 8915
law 8936
subst 8935 193 216 6566 8937
subst 8918 8919 8914 8934 8938
subst 8917 8915 8914 8939 8937
+ 4700 1
+ 4037 5
= 8942 1
+ 4037 1
= 8944 8930
spec 5950 112 5951
spec 8945 1 8946
subst 8943 8922 8914 8928 8947
= 8906 13
refl 665
law 8950
subst 8949 283 4700 4926 8951
subst 8907 8941 8914 8948 8952
subst 8907 8914 8915 8940 8953
subst 8913 193 5 7321 8954
subst 8907 135 17 8912 8955
mp 5533 8905 8956
intro 8957
mp 8904 807 8958
intro 8959
gen 8960
mp 196 8900 8961
intro 8962
dne 8963
mp 5536 807 8964
intro 8965
= 112 1
= 112 113
= 1 4912
refl 6522
law 8970
subst 8969 6522 17 6938 8971
subst 8968 0 1 8090 8972
subst 8967 25 5 807 8973
mp 37 807 8974
intro 8975
dne 8976
mp 5536 807 8977
intro 8978
mp 192 8966 8979
intro 8980
dne 8981
mp 5536 807 8982
intro 8983
gen 8984
mp 107 807 8985
intro 8986
dne 8987
intro 8988
intro 8989
gen 8990
gen 8991
mp 211 8899 8992
intro 8993
imp 186 89
= 8 168
imp 8996 89
all 8997
imp 8998 89
imp 8995 8999
all 9000
imp 206 9001
all 9002
imp 97 89
imp 9004 8427
all 9005
ind 206
mp 97 807 5544
intro 9008
dne 9009
intro 9010
gen 9011
mp 9006 9007 9012
= 25 283
imp 9014 89
all 9015
imp 9016 89
spec 175 1 807
spec 174 17 9018
imp 8488 363
spec 9020 1 807
= 562 6
imp 9022 89
all 9023
imp 9024 89
imp 635 9025
spec 175 17 807
spec 9026 1 9027
mp 121 9028 807
subst 1739 193 5 7321 9029
mp 5536 807 9030
intro 9031
mp 272 9021 9032
mp 264 9019 9033
subst 8484 193 5 7321 9034
mp 9017 807 9035
intro 9036
gen 9037
mp 196 8900 9038
intro 9039
dne 9040
mp 8999 807 9041
intro 9042
spec 97 6 807
subst 8410 0 1 8090 9044
mp 8999 807 9045
intro 9046
mp 192 9043 9047
intro 9048
dne 9049
intro 9050
gen 9051
intro 9052
gen 9053
mp 9003 9013 9054
mp 207 8994 9055
intro 9056
= 193 0
imp 9058 89
= 6 193
imp 9060 89
all 9061
imp 9062 89
imp 9059 9063
imp 198 9064
all 9065
= 0 0
imp 9067 89
= 0 193
imp 9069 89
all 9070
imp 9071 89
imp 9068 9072
ind 198
refl 0
law 9075
mp 9067 807 9076
intro 9077
dne 9078
intro 9079
mp 9073 9074 9080
= 193 193
spec 9061 1 807
refl 193
law 9084
mp 9082 9083 9085
intro 9086
intro 9087
intro 9088
gen 9089
mp 9066 9081 9090
mp 199 9057 9091
intro 9092
mp 186 8885 807
spec 110 1 807
spec 109 5 9095
subst 2158 5 1 807 2160
mp 2637 9096 9097
mp 204 9094 9098
mp 1720 1721 9099
intro 9100
intro 9101
gen 9102
gen 9103
mp 190 9093 9104
intro 9105
nz 1
law 9107
+ 5 193
= 9109 6520
+ 1 6
= 9111 6552
= 6 0
imp 9112 9113
+ 1 168
= 9115 13
= 168 5
imp 9116 9117
all 9118
spec 46 193 807
spec 9119 0 9120
spec 9114 5 9121
+ 17 6
= 9123 1
= 1 6522
refl 6520
law 9126
subst 9125 6520 5 6526 9127
subst 6498 5 6520 9128 807
+ 17 4056
= 9130 1
+ 17 216
= 9132 6508
spec 4147 51 4148
spec 9133 1 9134
subst 9131 5392 6495 6506 9135
= 9123 25
refl 9109
law 9138
subst 9137 193 216 6566 9139
subst 9124 5391 6495 9136 9140
subst 9124 6495 7 6541 9141
subst 9124 7 6520 9129 9142
mp 9110 9122 9143
mp 9058 9108 9144
mp 89 807 9145
intro 9146
gen 9147
mp 179 807 9148
intro 9149
dne 9150
intro 9151
gen 9152
mp 182 9106 9153
intro 9154
spec 8767 1 807
+ 283 5
= 9157 193
= 1 135
refl 25
law 9160
subst 9159 25 5 807 9161
subst 2158 5 25 9162 2160
= 9157 1
+ 51 42
s 25
s 135
= 1 9167
= 9167 1
+ 42 51
+ 5 112
+ 9171 51
= 9172 1
+ 1 6499
spec 5393 17 5395
+ 1 6517
+ 5 4908
= 9177 8
refl 9176
law 9179
subst 9178 6517 6499 6933 9180
+ 9171 1
= 9182 4145
spec 22 17 3837
spec 9183 51 9184
subst 9173 9176 9174 9181 9185
subst 9173 9174 9165 9175 9186
s 42
= 1 9172
+ 42 0
s 9190
+ 9171 0
s 9192
= 9193 193
add0 42
law 9195
refl 9191
law 9197
subst 9194 9190 42 9196 9198
addS 42 0
law 9200
subst 9173 9191 9188 9199 9201
refl 9170
law 9203
subst 9189 9170 9188 9202 9204
= 9167 193
spec 1433 1 1434
refl 9166
law 9208
subst 9206 25 42 9207 9209
subst 9169 9188 9170 9205 9210
subst 9169 9170 9165 9187 9211
subst 9168 9166 9165 9212 9209
+ 4700 5
= 9214 1
+ 51 135
= 9216 216
refl 6508
law 9218
subst 9217 25 42 9207 9219
= 8941 8922
spec 5950 17 5951
spec 9221 1 9222
subst 9215 6508 9165 9220 9223
= 9157 13
refl 169
law 9226
subst 9225 168 6499 6948 9227
subst 9164 6507 9165 9224 9228
subst 9164 9165 9166 9213 9229
subst 9158 25 5 9163 9230
mp 170 9156 9231
intro 9232
mp 8769 807 9233
intro 9234
gen 9235
mp 107 807 9236
intro 9237
dne 9238
intro 9239
gen 9240
gen 9241
mp 176 9155 9242
intro 9243
spec 130 1 807
+ 113 5
= 9246 18
= 4623 113
= 1214 112
imp 9248 9249
= 1026 8
= 1025 5
imp 9251 9252
all 9253
spec 40 113 807
spec 9254 17 9255
spec 9250 5 9256
+ 1214 17
= 9258 1
+ 1 9171
+ 133 5
= 1 9261
= 9261 1
+ 17 127
+ 9264 5
= 9265 1
+ 5 1432
spec 32 112 4163
+ 17 1214
= 9269 25
refl 4145
law 9271
subst 9270 113 1432 8925 9272
+ 9264 1
+ 17 128
= 9274 9275
spec 3794 112 3795
spec 9276 1 9277
subst 9266 4145 9267 9273 9278
subst 9266 9267 9260 9268 9279
= 9261 13
spec 4294 5 4295
refl 159
law 9283
subst 9281 135 9171 9282 9284
subst 9263 9182 9260 9280 9285
subst 9262 159 9260 9286 9284
+ 1432 5
+ 5 127
+ 9289 17
= 9290 1
+ 1 135
+ 5 133
= 9293 8
refl 9292
law 9295
subst 9294 135 9171 9282 9296
+ 9289 1
= 9298 4315
spec 22 112 3837
spec 9299 5 9300
subst 9291 9292 9260 9297 9301
= 9258 42
refl 9246
law 9304
subst 9303 113 1432 8925 9305
subst 9259 9288 9260 9302 9306
subst 9259 9260 159 9287 9307
subst 9259 159 18 807 9308
mp 9247 9257 9309
mp 114 9245 9310
intro 9311
mp 132 807 9312
intro 9313
gen 9314
mp 162 807 9315
intro 9316
dne 9317
intro 9318
gen 9319
gen 9320
gen 9321
mp 167 9244 9322
intro 9323
* 364 112
+ 9325 1
= 9326 146
imp 9327 89
all 9328
imp 9329 89
* 512 127
+ 9331 1
= 9332 9325
imp 9333 89
all 9334
imp 9335 89
+ 4531 4402
+ 9325 9337
= 9338 146
spec 9334 9337 807
+ 4556 64
+ 9331 9341
= 9342 5049
= 1 3674
refl 475
law 9345
subst 9344 475 127 807 9346
subst 2583 127 475 9347 2585
* 3674 5
+ 4556 9349
+ 9331 9350
* 3674 1
= 9351 9352
= 1 1214
refl 113
law 9355
subst 9354 113 17 807 9356
subst 3705 17 113 9357 3712
= 9351 1
+ 4531 4671
+ 3718 9360
+ 64 9361
* 475 113
* 3674 1214
= 1 9364
= 9364 1
+ 5 364
* 9367 1432
+ 17 512
* 9369 9289
= 9370 1
+ 64 4531
+ 3718 4671
+ 9372 9373
+ 4555 4556
* 127 512
+ 3737 9376
+ 9375 9377
= 9378 1
+ 4531 9373
+ 64 9380
+ 4556 9377
+ 4555 9382
= 9383 4574
+ 4556 3764
+ 3737 5935
= 9385 9386
spec 6992 3718 6993
spec 9387 4671 9388
refl 9381
law 9390
subst 9384 9380 9361 9389 9391
+ 9375 1
+ 4555 5935
= 9393 9394
spec 4691 4531 4692
spec 9395 9373 9396
subst 9379 9381 9362 9392 9397
* 5 1432
* 364 1432
+ 9399 9400
* 17 9289
* 512 9289
+ 9402 9403
= 9404 1
+ 9372 9400
+ 9375 9403
= 9407 9393
= 9403 1
+ 4053 9325
+ 4375 9331
= 9411 1
+ 3718 9325
+ 3737 9331
= 9414 3764
spec 4382 112 4383
refl 9413
law 9417
subst 9415 9325 4671 9416 9418
+ 1 9331
= 9411 9420
refl 9410
law 9422
subst 9421 4053 3718 4384 9423
subst 9412 9413 9373 9419 9424
* 512 8
+ 4375 4381
= 9426 9427
* 519 8
* 519 5
+ 9430 7136
= 9429 9431
all 9432
spec 74 364 807
spec 9433 1 9434
spec 9428 112 9435
subst 9409 9410 9373 9425 9436
refl 9406
law 9438
subst 9408 9400 9373 9437 9439
+ 1 9403
= 9404 9441
= 9402 1
+ 59 4531
+ 69 4556
= 9445 6812
refl 9444
law 9447
subst 9446 59 64 5995 9448
spec 3905 1 3906
spec 72 112 9450
subst 9443 9444 9372 9449 9451
refl 9401
law 9453
subst 9442 9399 9372 9452 9454
subst 9405 9406 9374 9440 9455
* 9369 1
+ 70 4381
= 9457 9458
* 135 1
+ 238 59
= 9460 9461
all 9462
spec 80 5 807
spec 9463 364 9464
spec 9459 1432 9465
subst 9371 9401 9374 9456 9466
subst 9371 9374 9362 9398 9467
* 9367 113
* 9369 1214
= 9470 9457
refl 9469
law 9472
subst 9471 113 1432 8925 9473
* 1 1214
= 9364 9475
spec 3999 5 4000
refl 9363
law 9478
subst 9476 475 9367 9477 9479
subst 9366 9469 9368 9474 9480
subst 9366 9368 9362 9468 9481
subst 9365 9363 9362 9482 9479
+ 3718 4531
+ 64 9484
+ 4671 9485
+ 3737 4556
+ 4555 9487
+ 9376 9488
= 9489 1
+ 4671 9484
+ 64 9491
+ 9376 9487
+ 4555 9493
= 9494 4574
= 9493 1
+ 4671 4531
+ 3718 9497
+ 9376 4556
+ 3737 9499
= 9500 3764
+ 9376 1
+ 1 9376
= 9502 9503
spec 15 4671 807
spec 9504 4531 9505
refl 9498
law 9507
subst 9501 9497 9360 9506 9508
+ 9376 3764
+ 3737 9502
= 9510 9511
* 364 519
+ 9513 8
+ 9513 1
+ 5 9515
= 9514 9516
all 9517
spec 34 4671 807
spec 9518 3718 9519
spec 9512 4531 9520
subst 9496 9498 9361 9509 9521
refl 9492
law 9523
subst 9495 9491 9361 9522 9524
+ 9376 4574
+ 4555 9502
= 9526 9527
spec 9518 64 9519
spec 9528 9484 9529
subst 9490 9492 9362 9525 9530
* 475 1
+ 4531 9532
+ 4671 9533
+ 9376 9350
= 9535 9502
= 9350 1
+ 64 3718
+ 4531 9538
+ 4555 3737
+ 4556 9540
= 9541 1
+ 4531 3718
+ 64 9543
+ 4556 3737
+ 4555 9545
= 9546 4574
spec 6813 3718 6814
refl 9544
law 9549
subst 9547 9543 9484 9548 9550
+ 4556 4574
= 9552 9394
spec 6992 64 6993
spec 9553 3718 9554
subst 9542 9544 9485 9551 9555
= 9350 5935
= 9349 1
* 9367 1
* 9369 5
= 9560 1
+ 59 4053
+ 69 4375
= 9563 1
+ 64 4053
+ 4555 4375
= 9566 4574
refl 9565
law 9568
subst 9567 4053 3718 4384 9569
= 9563 4388
refl 9562
law 9572
subst 9571 59 64 5995 9573
subst 9564 9565 9538 9570 9574
spec 9459 1 9465
subst 9561 9562 9538 9575 9576
= 9349 64
refl 9532
law 9579
subst 9578 475 9367 9477 9580
subst 9558 9559 9538 9577 9581
refl 9533
law 9583
subst 9557 9532 9538 9582 9584
subst 9537 9539 9485 9556 9585
refl 9534
law 9587
subst 9536 9533 9485 9586 9588
+ 1 9350
= 9351 9590
+ 9325 9533
refl 9592
law 9593
subst 9591 9325 4671 9416 9594
subst 9359 9534 9486 9589 9595
subst 9359 9486 9362 9531 9596
subst 9359 9362 9363 9483 9597
subst 9353 113 17 9358 9598
subst 9343 475 127 9348 9599
mp 9339 9340 9600
intro 9601
mp 9336 807 9602
intro 9603
gen 9604
mp 116 807 9605
intro 9606
dne 9607
mp 9330 807 9608
intro 9609
gen 9610
mp 131 807 9611
intro 9612
dne 9613
intro 9614
intro 9615
gen 9616
gen 9617
gen 9618
gen 9619
mp 158 9324 9620
intro 9621
+ 364 112
+ 9623 1
= 9624 133
imp 9625 89
all 9626
imp 9627 89
+ 512 127
+ 9629 1
= 9630 9623
imp 9631 89
all 9632
imp 9633 89
+ 9623 8
= 9635 133
spec 9632 8 807
+ 9629 18
= 9638 1432
+ 3674 1
= 9638 9640
= 9638 1
+ 112 364
+ 5 9643
+ 1 9644
+ 475 113
+ 3674 1214
= 1 9647
= 9647 1
+ 9367 1432
+ 9369 9289
= 9651 1
+ 1 9643
+ 5 9653
spec 32 9643 4163
+ 364 1432
+ 5 9656
+ 512 9289
+ 17 9658
= 9659 25
= 9658 1
+ 1 9623
+ 5 9629
= 9663 8
spec 3999 112 4000
refl 9662
law 9666
subst 9664 9623 9643 9665 9667
+ 512 8
+ 5 1121
= 9669 9670
+ 519 8
+ 5 1136
= 9672 9673
all 9674
spec 34 364 807
spec 9675 1 9676
spec 9671 112 9677
subst 9661 9662 9653 9668 9678
refl 9657
law 9680
subst 9660 9656 9653 9679 9681
+ 9369 1
+ 17 1121
= 9683 9684
spec 3794 364 3795
spec 9685 1432 9686
subst 9652 9657 9654 9682 9687
subst 9652 9654 9645 9655 9688
+ 9367 113
+ 9369 1214
= 9691 9683
refl 9690
law 9693
subst 9692 113 1432 8925 9694
+ 1 1214
= 9647 9696
refl 9646
law 9698
subst 9697 475 9367 9477 9699
subst 9649 9690 9650 9695 9700
subst 9649 9650 9645 9689 9701
subst 9648 9646 9645 9702 9699
+ 9643 13
+ 127 512
+ 9705 3846
= 9706 1
+ 1 9367
+ 112 9708
+ 5 9369
+ 127 9710
= 9711 1
+ 112 9367
+ 1 9713
+ 127 9369
+ 5 9715
= 9716 8
+ 127 25
= 9718 9275
spec 4306 5 4307
spec 9719 364 9720
refl 9714
law 9722
subst 9717 9713 9644 9721 9723
spec 4316 9367 4317
subst 9712 9714 9645 9724 9725
+ 364 13
+ 112 9727
+ 512 3846
+ 127 9729
= 9730 128
= 9729 1
+ 1 475
+ 5 3674
= 9734 8
refl 9733
law 9736
subst 9735 475 9367 9477 9737
spec 9671 5 9677
subst 9732 9733 9708 9738 9739
refl 9728
law 9741
subst 9731 9727 9708 9740 9742
+ 9705 1
+ 127 1121
= 9744 9745
+ 475 1
= 9747 4303
all 9748
spec 23 112 807
spec 9749 364 9750
spec 9746 13 9751
subst 9707 9728 9709 9743 9752
subst 9707 9709 9645 9726 9753
+ 9643 8
+ 9705 18
= 9756 9744
refl 9755
law 9758
subst 9757 8 13 4105 9759
+ 1 18
= 9638 9761
refl 9635
law 9763
subst 9762 9623 9643 9665 9764
subst 9642 9755 9704 9760 9765
subst 9642 9704 9645 9754 9766
subst 9642 9645 9646 9703 9767
subst 9641 113 17 9358 9768
subst 9639 475 127 9348 9769
mp 9636 9637 9770
intro 9771
mp 9634 807 9772
intro 9773
gen 9774
mp 116 807 9775
intro 9776
dne 9777
mp 9628 807 9778
intro 9779
gen 9780
mp 131 807 9781
intro 9782
dne 9783
intro 9784
intro 9785
gen 9786
gen 9787
gen 9788
gen 9789
mp 145 9622 9790
intro 9791
= 4314 17
spec 8681 8 807
+ 364 18
= 9795 1
= 9795 13
= 1 1025
subst 9798 1214 112 807 1221
refl 112
law 9800
subst 5735 112 1214 9799 9801
+ 1 9289
+ 1025 5
= 1 9804
= 9804 1
+ 1429 5
= 9807 1
+ 5 2617
spec 32 127 4163
+ 17 475
= 9811 25
spec 4070 1 4071
refl 4315
law 9814
subst 9812 128 2617 9813 9815
+ 1429 1
+ 17 1109
= 9817 9818
spec 3794 127 3795
spec 9819 1 9820
subst 9808 4315 9809 9816 9821
subst 9808 9809 9803 9810 9822
= 9804 13
spec 4070 5 4071
refl 4623
law 9826
subst 9824 1214 9289 9825 9827
subst 9806 9298 9803 9823 9828
subst 9805 4623 9803 9829 9827
+ 127 13
+ 364 3846
= 9832 1
+ 5 1025
= 9834 8
refl 9696
law 9836
subst 9835 1214 9289 9825 9837
all 9671
spec 34 127 807
spec 9839 1 9840
spec 4305 5 9841
subst 9833 9696 9803 9838 9842
= 9795 1109
refl 4314
law 9845
subst 9844 8 13 4105 9846
subst 9796 9831 9803 9843 9847
subst 9796 9803 4623 9830 9848
subst 9797 1214 112 9802 9849
subst 9796 113 17 9358 9850
mp 9793 9794 9851
intro 9852
mp 8683 807 9853
intro 9854
gen 9855
mp 116 807 9856
intro 9857
dne 9858
mp 3340 807 9859
intro 9860
gen 9861
mp 116 807 9862
intro 9863
dne 9864
intro 9865
intro 9866
gen 9867
gen 9868
gen 9869
mp 126 9792 9870
intro 9871
= 6520 1
spec 106 0 807
= 6522 1
subst 9875 5 1 807 6526
mp 9873 9874 9876
intro 9877
intro 9878
gen 9879
gen 9880
mp 111 9872 9881
intro 9882
= 6547 193
spec 100 51 807
= 1 6
subst 9886 193 216 6566 9085
subst 6551 216 193 9887 6549
mp 9884 9885 9888
intro 9889
gen 9890
mp 103 9883 9891
intro 9892
spec 95 1 807
spec 3 1 807
mp 3 9894 9895
intro 9896
gen 9897
mp 98 9893 9898
intro 9899
= 6552 1
spec 90 0 807
mp 9901 9902 6556
intro 9903
gen 9904
mp 93 9900 9905
intro 9906
* 69 193
* 5 193
* 17 9909
= 9908 9910
imp 84 9911
all 9912
* 59 0
* 1 0
* 5 9915
= 9914 9916
ind 84
* 69 0
= 9919 1
* 5 0
* 17 0
= 9922 70
= 1 9921
mul0 1
law 9925
refl 9915
law 9927
subst 9924 9915 0 9926 9928
refl 9921
law 9930
subst 9923 0 9915 9929 9931
= 1 9922
mul0 5
law 9934
subst 9933 9921 0 9935 9931
subst 8084 9921 9916 9932 9936
mul0 59
law 9938
subst 9920 0 9916 9937 9939
mp 9917 9918 9940
* 348 6
= 9942 1
+ 82 69
* 348 5
+ 9945 348
= 9946 1
+ 83 69
+ 7243 348
= 9949 1
+ 59 5
* 17 9951
+ 69 17
* 112 9953
= 9954 238
* 17 6
= 1 9956
mulS 5 1
law 9958
refl 9909
law 9960
subst 9957 9909 9951 9959 9961
refl 9952
law 9963
subst 9955 9951 9909 9962 9964
= 1 9954
+ 69 1
* 112 9967
+ 7243 238
= 9968 9969
spec 4759 59 4760
spec 9970 5 9971
subst 9966 9952 9948 9972 9964
subst 9950 9952 9910 9965 9973
= 9946 6300
refl 9944
law 9976
subst 9975 82 83 807 9977
subst 9947 9948 9910 9974 9978
mulS 69 1
law 9980
subst 9943 9944 9910 9979 9981
intro 9982
gen 9983
mp 9913 9941 9984
gen 9985
gen 9986
mp 87 9907 9987
intro 9988
+ 112 17
* 9990 5
= 9991 1
* 1 18
* 5 9990
= 9994 1
+ 5903 64
+ 4531 4555
= 9997 1
+ 70 64
+ 148 4555
+ 148 1
= 10000 10001
spec 66 1 807
spec 65 5 10003
refl 9999
law 10005
subst 10002 64 59 10004 10006
+ 1 4555
= 9997 10008
spec 65 17 10003
refl 9996
law 10011
subst 10009 5903 70 10010 10012
subst 9998 9999 77 10007 10013
* 5 113
+ 4531 59
= 10015 10016
spec 73 17 3942
spec 10017 5 10018
subst 9995 9996 77 10014 10019
* 9990 1
* 1 9990
= 10021 10022
spec 66 18 807
spec 10023 1 10024
subst 9992 9993 77 10020 10025
gen 10026
gen 10027
gen 10028
mp 81 9989 10029
intro 10030
* 17 9109
* 17 193
+ 69 10033
= 10032 10034
imp 72 10035
all 10036
* 5 6552
+ 59 9921
= 10038 10039
ind 72
* 17 6520
= 10042 1
= 69 1
+ 59 0
+ 69 0
= 10046 9967
refl 10045
law 10048
subst 10047 0 9921 9936 10049
= 1 10046
add0 59
law 10052
subst 10051 10045 59 10053 10049
subst 10044 10045 10039 10050 10054
= 10042 70
refl 10038
law 10057
subst 10056 6552 1 6556 10058
subst 10043 59 10039 10055 10059
mp 10040 10041 10060
* 112 9123
= 10062 1
* 17 9
s 18
* 112 10065
= 10066 1
+ 68 17
* 112 18
+ 10069 112
= 10070 1
+ 71 17
+ 348 148
+ 10073 112
= 10074 1
+ 70 17
+ 69 10076
+ 148 112
+ 348 10078
+ 348 1
= 10079 10080
* 112 6
= 1 10082
mulS 17 1
law 10084
refl 10033
law 10086
subst 10083 10033 10076 10085 10087
refl 10077
law 10089
subst 10081 10076 10033 10088 10090
+ 10073 1
+ 348 10001
= 10092 10093
+ 4526 5
+ 10095 1
+ 4526 8
= 10096 10097
all 10098
spec 23 69 807
spec 10099 70 10100
spec 10094 17 10101
subst 10075 10077 10034 10091 10102
= 10070 1432
refl 10068
law 10105
subst 10104 68 71 807 10106
subst 10071 10072 10034 10103 10107
mulS 17 8
law 10109
subst 10067 10068 10034 10108 10110
= 10062 238
addS 5 1
law 10113
refl 10032
law 10115
subst 10112 9109 9 10114 10116
subst 10063 10064 10034 10111 10117
intro 10118
gen 10119
mp 10037 10061 10120
gen 10121
gen 10122
mp 75 10031 10123
intro 10124
= 9909 8110
imp 65 10126
all 10127
= 9915 48
ind 65
= 9921 1
* 0 5
= 1 10132
spec 49 1 807
refl 48
law 10135
subst 10133 48 0 10134 10136
subst 10131 0 48 10137 9926
mp 10129 10130 10138
= 9956 1
= 9953 1
+ 64 5
* 6 17
= 1 10143
spec 62 1 807
spec 61 5 10145
refl 8110
law 10147
subst 10144 8110 10142 10146 10148
= 9953 42
refl 9951
law 10151
subst 10150 59 64 807 10152
subst 10141 10142 8110 10149 10153
subst 10140 9951 8110 10154 9959
intro 10155
gen 10156
mp 10128 10139 10157
gen 10158
mp 67 10125 10159
intro 10160
* 6 193
+ 9909 193
= 10162 10163
imp 61 10164
all 10165
+ 9915 0
= 8234 10167
ind 61
= 8238 1
+ 9921 0
= 1 10171
add0 9915
law 10173
refl 10167
law 10175
subst 10172 10167 9915 10174 10176
subst 8084 9915 10167 10177 9929
subst 10170 0 10167 10178 8242
mp 10168 10169 10179
* 168 6
= 10181 1
+ 6777 168
= 10183 1
+ 60 6
+ 69 5
+ 10186 168
= 10187 1
+ 60 5
s 10189
+ 10186 17
s 10191
= 10192 1
+ 9951 1
s 10194
+ 9953 5
s 10196
= 10197 1
+ 9951 193
+ 9953 6
= 10200 9111
refl 10199
law 10202
subst 10201 9951 9909 9962 10203
= 1 10200
addS 9951 1
law 10206
subst 10205 10199 10195 10207 10203
subst 10198 10199 10163 10204 10208
= 10192 193
+ 10186 1
+ 9967 5
= 10211 10212
+ 445 1
+ 10080 5
= 10214 10215
all 10216
spec 29 59 807
spec 10217 1 10218
spec 10213 5 10219
refl 10190
law 10221
subst 10210 10189 10194 10220 10222
subst 10193 10195 10163 10209 10223
addS 60 5
law 10225
subst 10188 10190 10163 10224 10226
= 10183 9115
subst 10228 58 60 807 8364
subst 10184 10185 10163 10227 10229
mulS 6 1
law 10231
subst 10182 8362 10163 10230 10232
intro 10233
gen 10234
mp 10166 10180 10235
gen 10236
mp 63 10161 10237
intro 10238
* 51 193
= 10240 193
imp 56 10241
all 10242
* 51 0
= 10244 0
ind 56
mul0 51
law 10247
mp 10245 10246 10248
* 51 6
= 10250 1
+ 55 51
+ 4364 51
= 10253 1
+ 55 0
s 10255
+ 4364 0
s 10257
= 10258 1
s 55
s 4364
= 10261 193
refl 10260
law 10263
subst 10262 55 1 807 10264
= 10258 193
add0 55
law 10267
refl 10256
law 10269
subst 10266 10255 55 10268 10270
subst 10259 10260 193 10265 10271
addS 55 0
law 10273
subst 10254 10256 193 10272 10274
mulS 51 1
law 10276
subst 10251 10252 193 10275 10277
intro 10278
gen 10279
mp 10243 10249 10280
mp 57 10239 10281
intro 10282
= 3888 1
+ 9915 1
+ 9921 5
= 10286 1
= 10286 13
refl 10285
law 10289
subst 10288 9915 0 9926 10290
subst 10287 2 1 9895 10291
mulS 1 0
law 10293
subst 10284 10285 1 10292 10294
gen 10295
mp 54 10283 10296
intro 10297
* 0 193
= 10299 0
imp 49 10300
all 10301
* 0 0
= 10303 0
ind 49
mul0 0
law 10306
mp 10304 10305 10307
* 0 6
= 10309 1
+ 48 0
+ 10132 0
= 10312 1
add0 48
law 10314
subst 10313 48 0 807 10315
mulS 0 1
law 10317
subst 10310 10311 0 10316 10318
intro 10319
gen 10320
mp 10302 10308 10321
mp 50 10298 10322
intro 10323
= 113 25
imp 10325 2614
= 128 8
= 127 5
imp 10327 10328
all 10329
spec 40 17 807
spec 10330 5 10331
spec 10326 1 10332
= 135 1
= 9171 1
spec 14 5 6548
subst 10335 13 8 10336 807
subst 10334 42 8 10337 9207
mp 36 10333 10338
intro 10339
gen 10340
gen 10341
gen 10342
mp 47 10324 10343
intro 10344
+ 17 193
= 10346 9109
imp 10347 37
imp 38 10348
all 10349
= 6520 6552
imp 10351 104
ind 38
subst 9875 6552 1 6556 807
subst 868 6520 1 10354 9128
intro 10355
mp 10352 10353 10356
= 9166 9
inj 25 8
law 10359
+ 112 6
= 10361 1
subst 10362 9109 9 10114 807
= 1 10361
addS 17 1
law 10365
refl 10346
law 10367
subst 10364 10346 9166 10366 10368
subst 9169 10346 9 10363 10369
mp 10358 10360 10370
mp 36 807 10371
intro 10372
intro 10373
gen 10374
mp 10350 10357 10375
gen 10376
gen 10377
mp 41 10345 10378
intro 10379
+ 112 18
= 10381 1
+ 9990 5
= 10383 1
+ 3846 1
+ 17 112
+ 10386 1
= 10387 4601
spec 3794 17 3795
spec 10388 1 10389
= 10383 13
spec 1433 5 1434
refl 19
law 10393
subst 10391 18 3846 10392 10394
subst 10384 10385 31 10390 10395
= 1 10383
+ 9990 1
= 10398 4600
spec 4625 5 4626
spec 10399 1 10400
subst 10397 19 20 10401 10394
subst 10382 19 31 10396 10402
gen 10403
gen 10404
gen 10405
mp 35 10380 10406
intro 10407
+ 17 13
+ 135 17
= 1 10410
spec 4625 1 4626
spec 3793 5 10412
refl 26
law 10414
subst 10411 26 10409 10413 10415
= 10381 113
refl 20
law 10418
subst 10417 8 13 4105 10419
subst 10382 10409 26 10416 10420
subst 10384 20 26 10421 10401
gen 10422
gen 10423
gen 10424
mp 30 10408 10425
intro 10426
+ 18 193
+ 17 9109
= 10428 10429
imp 21 10430
all 10431
+ 8 0
+ 5 6552
= 10433 10434
ind 21
+ 18 0
= 10437 1
= 18 25
= 1 6520
refl 6552
law 10441
subst 10440 6552 1 6556 10442
refl 8
law 10444
subst 10439 1 6552 10443 10445
add0 8
law 10447
subst 10438 8 10434 10446 10448
mp 10435 10436 10449
+ 9990 6
= 10451 1
s 19
s 10383
= 10454 1
s 20
s 10381
= 10457 1
+ 17 9
+ 112 10065
= 10460 113
= 1 9123
subst 10462 9109 9 10114 9139
refl 10459
law 10464
subst 10461 9 9109 10463 10465
= 1 10460
addS 17 8
law 10468
subst 10467 10459 10456 10469 10465
subst 10458 10459 10429 10466 10470
= 10454 193
refl 10453
law 10473
subst 10472 19 20 807 10474
subst 10455 10456 10429 10471 10475
addS 18 1
law 10477
subst 10452 10453 10429 10476 10478
intro 10479
gen 10480
mp 10432 10450 10481
gen 10482
gen 10483
mp 24 10427 10484
intro 10485
= 9109 6490
imp 14 10487
all 10488
= 6552 2
ind 14
+ 0 5
= 1 10492
refl 2
law 10494
subst 10493 2 1 9895 10495
subst 9873 1 2 10496 6556
mp 10490 10491 10497
= 10065 1
s 13
= 1 6493
spec 11 1 807
spec 10 5 10502
subst 10501 6490 10500 10503 6568
= 10065 193
refl 9
law 10506
subst 10505 8 13 807 10507
subst 10499 10500 6490 10504 10508
subst 9124 9 6490 10509 10114
intro 10510
gen 10511
mp 10489 10498 10512
gen 10513
mp 16 10486 10514
intro 10515
+ 6 193
s 9109
= 10517 10518
imp 10 10519
all 10520
+ 193 0
= 10522 6553
ind 10
+ 6 0
= 10525 1
subst 9060 1 6552 10443 9085
add0 193
law 10528
subst 10526 193 6553 10527 10529
mp 10523 10524 10530
+ 168 6
= 10532 1
s 7
s 6496
= 10535 1
s 9
s 10065
= 10538 193
refl 10537
law 10540
subst 10539 9 9109 10463 10541
= 10535 193
refl 10534
law 10544
subst 10543 7 9 807 10545
subst 10536 10537 10518 10542 10546
addS 6 1
law 10548
subst 10533 10534 10518 10547 10549
intro 10550
gen 10551
mp 10521 10531 10552
gen 10553
mp 12 10516 10554
intro 10555
+ 0 193
= 10557 193
imp 3 10558
all 10559
+ 0 0
= 10561 0
ind 3
add0 0
law 10564
mp 10562 10563 10565
+ 0 6
= 10567 1
s 2
s 10492
= 10570 193
refl 10569
law 10572
subst 10571 2 1 807 10573
addS 0 1
law 10575
subst 10568 10569 193 10574 10576
intro 10577
gen 10578
mp 10560 10566 10579
mp 4 10556 10580"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)) → False)) → False) → False)) → False))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)) → False)) → False) → False)) → False))))) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n7) * n5))) + n9)) → False)) → False) → False)) → False) → (n8 = n9)))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n11)))))))) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n7) * n5))) + n9)))) → (n8 = n9))))))))))))))))) :=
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
