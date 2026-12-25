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
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 24 6
s 101
+ 102 2
s 24
* 104 0
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 4 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
imp 64 119
imp 30 120
all 121
all 122
imp 23 10
imp 123 124
imp 125 10
imp 126 10
imp 100 127
imp 128 10
imp 129 10
all 130
imp 131 10
imp 132 10
all 133
imp 134 10
imp 135 10
all 136
imp 137 10
all 138
+ 33 14
= 2 140
* 6 14
s 142
+ 143 2
s 1
* 145 4
s 146
= 144 147
imp 148 10
all 149
imp 150 10
v n5
* 2 147
+ 153 142
= 152 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 151 159
imp 160 10
imp 141 161
all 162
imp 64 163
imp 30 164
all 165
all 166
imp 167 124
imp 168 10
imp 169 10
imp 100 170
imp 171 10
imp 172 10
all 173
imp 174 10
imp 175 10
all 176
imp 177 10
imp 178 10
all 179
imp 180 10
all 181
all 182
+ 0 2
= 184 40
imp 185 10
all 186
imp 187 10
+ 14 2
= 189 33
imp 188 190
+ 40 2
= 192 0
imp 193 10
all 194
imp 195 10
= 2 82
imp 196 197
imp 198 10
imp 191 199
imp 200 10
imp 201 161
all 202
imp 64 203
imp 30 204
all 205
all 206
imp 207 124
imp 208 10
imp 209 10
imp 100 210
imp 211 10
imp 212 10
all 213
imp 214 10
imp 215 10
all 216
imp 217 10
imp 218 10
all 219
imp 220 10
all 221
all 222
s 33
= 25 224
imp 225 10
all 226
imp 227 10
imp 228 120
all 229
all 230
s 152
s 232
* 233 6
s 234
= 3 235
imp 236 10
all 237
imp 238 10
* 2 235
+ 240 0
= 14 241
imp 242 10
all 243
imp 244 10
imp 245 10
imp 239 246
imp 247 10
imp 248 10
imp 231 249
imp 250 10
imp 251 10
imp 100 252
imp 253 10
imp 254 10
all 255
imp 256 10
imp 257 10
all 258
imp 259 10
imp 260 161
all 261
imp 64 262
imp 30 263
all 264
all 265
imp 266 124
imp 267 10
imp 268 10
imp 100 269
imp 270 10
imp 271 10
all 272
imp 273 10
imp 274 10
all 275
imp 276 10
imp 277 10
all 278
imp 279 10
all 280
* 84 33
s 282
= 25 283
imp 284 10
all 285
imp 286 10
imp 287 120
all 288
all 289
* 84 152
s 291
s 292
* 293 6
s 294
= 3 295
imp 296 10
all 297
imp 298 10
* 2 295
+ 300 0
= 14 301
imp 302 10
all 303
imp 304 10
imp 305 10
imp 299 306
imp 307 10
imp 308 10
imp 290 309
imp 310 10
imp 311 10
imp 100 312
imp 313 10
imp 314 10
all 315
imp 316 10
imp 317 10
all 318
imp 319 10
imp 320 161
all 321
imp 64 322
imp 30 323
all 324
all 325
imp 326 124
imp 327 10
imp 328 10
imp 100 329
imp 330 10
imp 331 10
all 332
imp 333 10
imp 334 10
all 335
imp 336 10
imp 337 10
all 338
imp 339 10
all 340
* 6 33
s 342
+ 343 2
= 344 106
imp 345 10
all 346
imp 347 10
+ 111 342
= 4 349
imp 350 10
all 351
imp 352 10
imp 353 10
imp 348 354
imp 355 10
imp 64 356
imp 30 357
all 358
all 359
imp 360 124
imp 361 10
imp 362 10
imp 100 363
imp 364 10
imp 365 10
all 366
imp 367 10
imp 368 10
all 369
imp 370 10
imp 371 10
all 372
imp 373 10
all 374
all 375
v n9
* 84 377
= 25 378
imp 379 10
all 380
imp 381 10
imp 382 263
all 383
all 384
s 26
+ 386 2
* 283 6
s 388
= 387 389
imp 390 10
all 391
imp 392 10
* 2 389
+ 394 26
= 14 395
imp 396 10
all 397
imp 398 10
imp 399 10
imp 393 400
imp 401 10
imp 402 10
imp 385 403
imp 404 10
imp 405 10
imp 100 406
imp 407 10
imp 408 10
all 409
imp 410 10
imp 411 10
all 412
imp 413 10
= 25 377
imp 415 10
all 416
imp 417 10
imp 418 323
all 419
all 420
+ 232 2
* 224 6
s 423
= 422 424
imp 425 10
all 426
imp 427 10
* 2 424
+ 429 152
= 14 430
imp 431 10
all 432
imp 433 10
imp 434 10
imp 428 435
imp 436 10
imp 437 10
imp 421 438
imp 439 10
imp 440 10
imp 100 441
imp 442 10
imp 443 10
all 444
imp 445 10
imp 446 10
all 447
imp 448 10
* 6 84
s 450
+ 451 2
= 452 106
imp 453 10
all 454
imp 455 10
+ 111 450
= 4 457
imp 458 10
all 459
imp 460 10
imp 461 10
imp 456 462
imp 463 10
imp 64 464
imp 418 465
all 466
all 467
+ 5 2
= 469 424
imp 470 10
all 471
imp 472 10
+ 429 4
= 14 474
imp 475 10
all 476
imp 477 10
imp 478 10
imp 473 479
imp 480 10
imp 481 10
imp 468 482
imp 483 10
imp 484 10
imp 100 485
imp 486 10
imp 487 10
all 488
imp 489 10
imp 490 10
all 491
imp 492 10
imp 418 120
all 494
all 495
= 3 424
imp 497 10
all 498
imp 499 10
+ 429 0
= 14 501
imp 502 10
all 503
imp 504 10
imp 505 10
imp 500 506
imp 507 10
imp 508 10
imp 496 509
imp 510 10
imp 511 10
imp 100 512
imp 513 10
imp 514 10
all 515
imp 516 10
imp 517 10
all 518
imp 519 10
* 14 14
* 521 6
* 522 2
= 0 523
imp 520 524
imp 493 525
imp 449 526
imp 414 527
all 528
all 529
all 530
all 531
all 532
imp 533 10
imp 376 534
imp 535 10
imp 536 10
imp 341 537
imp 538 10
imp 539 10
imp 281 540
imp 541 10
imp 542 10
imp 223 543
imp 544 10
imp 545 10
imp 183 546
imp 547 10
imp 548 10
imp 139 549
imp 550 10
imp 551 10
imp 81 552
imp 553 10"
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
s 51
+ 717 1
* 51 5
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 17 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
= 169 0
imp 734 89
all 735
imp 736 89
* 168 5
s 738
+ 739 1
s 168
* 741 112
s 742
= 740 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 738
= 127 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
imp 325 756
imp 737 757
all 758
all 759
imp 733 89
imp 760 761
imp 762 89
imp 763 89
imp 733 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
* 168 690
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n9
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 528
imp 511 789
all 790
all 791
= 169 112
imp 793 89
all 794
imp 795 89
= 364 643
imp 797 89
all 798
imp 799 89
imp 800 89
imp 641 801
imp 802 89
imp 803 528
imp 796 804
imp 792 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
imp 683 757
all 814
all 815
imp 679 89
imp 816 817
imp 818 89
imp 819 89
imp 733 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
s 512
= 169 829
imp 830 89
all 831
imp 832 89
imp 833 757
all 834
all 835
* 561 112
s 837
+ 838 1
s 561
* 840 5
s 841
= 839 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 837
= 17 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 836 856
imp 857 89
imp 858 89
imp 733 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 828 867
all 868
all 869
imp 828 89
all 871
imp 872 89
all 873
+ 364 17
= 1 875
* 5 17
s 877
+ 878 1
s 283
* 880 127
s 881
= 879 882
imp 883 89
all 884
imp 885 89
* 1 882
+ 887 877
= 364 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 886 893
imp 894 89
imp 876 895
all 896
imp 325 897
imp 737 898
all 899
all 900
imp 901 761
imp 902 89
imp 903 89
imp 733 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
all 912
= 169 519
imp 914 89
all 915
imp 916 89
+ 690 17
= 1 918
imp 919 895
all 920
imp 325 921
imp 917 922
all 923
all 924
* 563 5
s 926
= 562 927
imp 928 89
all 929
imp 930 89
* 1 927
+ 932 127
= 17 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 931 938
imp 939 89
imp 940 89
imp 925 941
imp 942 89
imp 943 89
imp 733 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
+ 112 17
= 1 953
s 519
= 169 955
imp 956 89
all 957
imp 958 89
imp 959 922
all 960
all 961
* 112 127
s 963
+ 964 1
s 563
* 966 5
s 967
= 965 968
imp 969 89
all 970
imp 971 89
* 1 968
+ 973 963
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 972 979
imp 980 89
imp 981 89
imp 962 982
imp 983 89
imp 984 89
imp 733 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 954 993
imp 952 994
all 995
all 996
all 997
all 998
+ 519 17
= 1 1000
imp 1001 895
all 1002
imp 325 1003
imp 683 1004
all 1005
all 1006
imp 1007 817
imp 1008 89
imp 1009 89
imp 733 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
all 1021
all 1022
= 113 512
imp 1024 89
all 1025
imp 1026 89
= 25 364
imp 1027 1028
+ 512 1
= 1030 112
imp 1031 89
all 1032
imp 1033 89
imp 1034 191
imp 1035 89
imp 1029 1036
imp 1037 89
imp 1038 895
all 1039
imp 325 1040
imp 737 1041
all 1042
all 1043
imp 1044 761
imp 1045 89
imp 1046 89
imp 733 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
all 1055
imp 375 201
imp 117 191
imp 1058 89
imp 1057 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
all 1064
all 1065
= 113 127
imp 1067 89
all 1068
imp 1069 89
= 18 112
imp 1070 1071
= 5 0
imp 132 1073
imp 1074 89
imp 1072 1075
imp 1076 89
imp 1070 372
imp 132 191
imp 1079 89
imp 1078 1080
imp 1081 89
imp 1082 104
imp 1077 1083
all 1084
all 1085
all 1086
all 1087
= 113 779
imp 1089 89
all 1090
imp 1091 89
= 25 690
imp 1092 1093
+ 779 1
= 1095 112
imp 1096 89
all 1097
imp 1098 89
imp 1099 191
imp 1100 89
imp 1094 1101
imp 1102 89
imp 1103 895
all 1104
imp 325 1105
imp 917 1106
all 1107
all 1108
imp 1109 941
imp 1110 89
imp 1111 89
imp 733 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 959 1106
all 1121
all 1122
imp 1123 982
imp 1124 89
imp 1125 89
imp 733 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1082 1134
imp 1120 1135
all 1136
all 1137
all 1138
all 1139
= 113 690
imp 1141 89
all 1142
imp 1143 89
= 25 519
imp 1144 1145
+ 690 1
= 1147 112
imp 1148 89
all 1149
imp 1150 89
imp 1151 191
imp 1152 89
imp 1146 1153
imp 1154 89
imp 1155 895
all 1156
imp 325 1157
imp 683 1158
all 1159
all 1160
imp 1161 817
imp 1162 89
imp 1163 89
imp 733 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
all 1175
all 1176
imp 959 757
all 1178
all 1179
= 665 968
imp 1181 89
all 1182
imp 1183 89
+ 973 112
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1180 1193
imp 1194 89
imp 1195 89
imp 733 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 895
all 1205
imp 325 1206
imp 737 1207
all 1208
all 1209
imp 1210 761
imp 1211 89
imp 1212 89
imp 733 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
= 665 720
imp 1222 89
all 1223
imp 1224 89
+ 725 112
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 760 1234
imp 1235 89
imp 1236 89
imp 733 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
= 1 51
imp 1245 1246
all 1247
= 665 842
imp 1249 89
all 1250
imp 1251 89
+ 847 112
= 17 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1252 1258
imp 1259 89
imp 1260 89
imp 836 1261
imp 1262 89
imp 1263 89
imp 733 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 917 757
all 1273
all 1274
= 665 927
imp 1276 89
all 1277
imp 1278 89
+ 932 112
= 17 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1279 1285
imp 1286 89
imp 1287 89
imp 1275 1288
imp 1289 89
imp 1290 89
imp 733 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
* 168 1
= 5 1300
imp 1301 89
imp 1299 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1272 1307
all 1308
all 1309
imp 1275 941
imp 1311 89
imp 1312 89
imp 733 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1299 104
imp 1321 1322
all 1323
all 1324
all 1325
imp 917 1207
all 1327
all 1328
imp 1329 941
imp 1330 89
imp 1331 89
imp 733 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 959 1207
all 1341
all 1342
imp 1343 982
imp 1344 89
imp 1345 89
imp 733 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1204 1354
imp 1340 1355
all 1356
all 1357
all 1358
imp 683 1207
all 1360
all 1361
imp 1362 817
imp 1363 89
imp 1364 89
imp 733 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
all 1376
* 717 519
s 1378
= 169 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 757
all 1384
all 1385
* 717 364
s 1387
s 1388
* 1389 5
s 1390
= 665 1391
imp 1392 89
all 1393
imp 1394 89
* 1 1391
+ 1396 112
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1395 1402
imp 1403 89
imp 1404 89
imp 1386 1405
imp 1406 89
imp 1407 89
imp 733 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 895
all 1417
imp 325 1418
imp 737 1419
all 1420
all 1421
imp 1422 761
imp 1423 89
imp 1424 89
imp 733 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 917 1419
all 1434
all 1435
imp 1436 941
imp 1437 89
imp 1438 89
imp 733 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 959 1419
all 1448
all 1449
imp 1450 982
imp 1451 89
imp 1452 89
imp 733 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1416 1461
imp 1447 1462
all 1463
all 1464
all 1465
imp 683 1419
all 1467
all 1468
imp 1469 817
imp 1470 89
imp 1471 89
imp 733 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
all 1483
* 5 364
s 1485
+ 1486 1
= 1487 743
imp 1488 89
all 1489
imp 1490 89
+ 748 1485
= 127 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 325 1499
imp 737 1500
all 1501
all 1502
imp 1503 761
imp 1504 89
imp 1505 89
imp 733 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
all 1514
* 5 519
s 1516
+ 1517 1
= 1518 743
imp 1519 89
all 1520
imp 1521 89
+ 748 1516
= 127 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1522 1528
imp 1529 89
imp 325 1530
imp 683 1531
all 1532
all 1533
imp 1534 817
imp 1535 89
imp 1536 89
imp 733 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 833 1531
all 1546
all 1547
* 112 364
s 1549
+ 1550 1
= 1551 842
imp 1552 89
all 1553
imp 1554 89
+ 847 1549
= 17 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1555 1561
imp 1562 89
imp 1563 89
imp 1548 1564
imp 1565 89
imp 1566 89
imp 733 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1545 1575
all 1576
all 1577
all 1578
imp 1545 89
all 1580
imp 1581 89
all 1582
all 1583
imp 1210 1234
imp 1585 89
imp 1586 89
imp 733 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 1246
all 1596
imp 1422 1234
imp 1598 89
imp 1599 89
imp 733 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 1246
all 1609
* 5 512
s 1611
+ 1612 1
= 1613 743
imp 1614 89
all 1615
imp 1616 89
+ 748 1611
= 127 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1617 1623
imp 1624 89
imp 325 1625
imp 737 1626
all 1627
all 1628
imp 1629 1234
imp 1630 89
imp 1631 89
imp 733 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 1246
all 1641
all 1642
= 562 968
imp 1644 89
all 1645
imp 1646 89
+ 973 127
= 17 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1654 89
imp 1655 89
imp 1343 1656
imp 1657 89
imp 1658 89
imp 733 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
= 169 690
imp 1668 89
all 1669
imp 1670 89
imp 1671 1207
all 1672
all 1673
* 829 5
s 1675
= 665 1676
imp 1677 89
all 1678
imp 1679 89
* 1 1676
+ 1681 112
= 17 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1680 1687
imp 1688 89
imp 1689 89
imp 1674 1690
imp 1691 89
imp 1692 89
imp 733 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
= 17 59
imp 1702 89
imp 1701 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1204 1708
imp 1667 1709
all 1710
all 1711
all 1712
imp 1329 1288
imp 1714 89
imp 1715 89
imp 733 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 104
imp 1340 1725
all 1726
all 1727
all 1728
+ 563 1
= 1730 1676
imp 1731 89
all 1732
imp 1733 89
+ 1681 364
= 17 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1734 1740
imp 1741 89
imp 1742 89
imp 1674 1743
imp 1744 89
imp 1745 89
imp 733 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
s 690
= 169 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 1207
all 1760
all 1761
s 829
* 1763 5
s 1764
= 562 1765
imp 1766 89
all 1767
imp 1768 89
* 1 1765
+ 1770 127
= 17 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1769 1776
imp 1777 89
imp 1778 89
imp 1762 1779
imp 1780 89
imp 1781 89
imp 733 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1759 757
all 1791
all 1792
= 665 1765
imp 1794 89
all 1795
imp 1796 89
+ 1770 112
= 17 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1797 1803
imp 1804 89
imp 1805 89
imp 1793 1806
imp 1807 89
imp 1808 89
imp 733 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
* 1 17
= 5 1818
imp 1817 1819
imp 1790 1820
imp 1754 1821
all 1822
all 1823
all 1824
all 1825
= 1 738
imp 1204 1827
imp 1321 1828
all 1829
all 1830
all 1831
imp 1450 1656
imp 1833 89
imp 1834 89
imp 733 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1671 1419
all 1844
all 1845
imp 1846 1690
imp 1847 89
imp 1848 89
imp 733 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 1703
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1416 1862
imp 1843 1863
all 1864
all 1865
all 1866
imp 1436 1288
imp 1868 89
imp 1869 89
imp 733 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 104
imp 1447 1879
all 1880
all 1881
all 1882
imp 1846 1743
imp 1884 89
imp 1885 89
imp 733 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1759 1419
all 1895
all 1896
imp 1897 1779
imp 1898 89
imp 1899 89
imp 733 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
* 717 690
s 1909
= 169 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 757
all 1915
all 1916
* 717 512
s 1918
s 1919
* 1920 5
s 1921
= 665 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 112
= 17 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
imp 1935 89
imp 1917 1936
imp 1937 89
imp 1938 89
imp 733 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 1819
imp 1908 1948
imp 1894 1949
all 1950
all 1951
all 1952
all 1953
imp 1548 1261
imp 1955 89
imp 1956 89
imp 733 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
* 5 690
s 1966
+ 1967 1
= 1968 743
imp 1969 89
all 1970
imp 1971 89
+ 748 1966
= 127 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
imp 325 1980
imp 917 1981
all 1982
all 1983
imp 1984 1288
imp 1985 89
imp 1986 89
imp 733 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
* 1 112
= 5 1996
imp 1997 89
imp 1995 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 1965 2003
all 2004
all 2005
all 2006
imp 1984 941
imp 2008 89
imp 2009 89
imp 733 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 1995 104
imp 2018 2019
all 2020
all 2021
all 2022
all 2023
imp 959 1981
all 2025
all 2026
imp 2027 1193
imp 2028 89
imp 2029 89
imp 733 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
* 5 112
= 1 2039
imp 2038 2040
imp 2018 2041
all 2042
all 2043
all 2044
all 2045
* 717 779
= 169 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 1207
all 2052
all 2053
+ 829 1
* 1379 5
s 2056
= 2055 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 512
= 17 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
imp 2070 89
imp 2054 2071
imp 2072 89
imp 2073 89
imp 733 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
= 169 779
imp 2083 89
all 2084
imp 2085 89
imp 2086 1419
all 2087
all 2088
* 955 5
s 2090
= 1730 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 364
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 2089 2105
imp 2106 89
imp 2107 89
imp 733 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
* 5 717
s 2117
+ 2118 1
= 2119 743
imp 2120 89
all 2121
imp 2122 89
+ 748 2117
= 127 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
imp 325 2131
imp 2086 2132
all 2133
all 2134
= 562 2091
imp 2136 89
all 2137
imp 2138 89
+ 2096 127
= 17 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2139 2145
imp 2146 89
imp 2147 89
imp 2135 2148
imp 2149 89
imp 2150 89
imp 733 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2086 757
all 2160
all 2161
= 665 2091
imp 2163 89
all 2164
imp 2165 89
+ 2096 112
= 17 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2173 89
imp 2174 89
imp 2162 2175
imp 2176 89
imp 2177 89
imp 733 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
* 17 17
* 2187 5
* 2188 1
= 112 2189
imp 2186 2190
imp 2159 2191
imp 2116 2192
imp 2082 2193
all 2194
all 2195
all 2196
all 2197
all 2198
imp 2199 89
imp 1584 2200
imp 2201 89
imp 2202 89
imp 1484 2203
imp 2204 89
imp 2205 89
imp 1377 2206
imp 2207 89
imp 2208 89
imp 1177 2209
imp 2210 89
imp 2211 89
imp 1023 2212
imp 2213 89
imp 2214 89
imp 874 2215
imp 2216 89
hyp
mp 716 2218 2218
mp 874 2218 2218
mp 1023 2218 2218
mp 1177 2218 2218
mp 1377 2218 2218
mp 1484 2218 2218
mp 1584 2218 2218
mp 2199 2225 2218
intro 2226
mp 2202 2224 2227
intro 2228
mp 2205 2223 2229
intro 2230
mp 2208 2222 2231
intro 2232
mp 2211 2221 2233
intro 2234
mp 2214 2220 2235
intro 2236
mp 2217 2219 2237
intro 2238
intro 2239
s 779
* 717 2241
= 169 2242
imp 2243 89
all 2244
imp 2245 89
imp 2246 1207
all 2247
all 2248
* 717 955
s 2250
* 2251 5
s 2252
= 2055 2253
imp 2254 89
all 2255
imp 2256 89
* 1 2253
+ 2258 512
= 17 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2257 2264
imp 2265 89
imp 2266 89
imp 2249 2267
imp 2268 89
imp 2269 89
imp 733 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
= 169 2241
imp 2279 89
all 2280
imp 2281 89
imp 2282 1419
all 2283
all 2284
s 955
* 2286 5
s 2287
= 1730 2288
imp 2289 89
all 2290
imp 2291 89
* 1 2288
+ 2293 364
= 17 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2292 2299
imp 2300 89
imp 2301 89
imp 2285 2302
imp 2303 89
imp 2304 89
imp 733 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2282 2132
all 2314
all 2315
= 562 2288
imp 2317 89
all 2318
imp 2319 89
+ 2293 127
= 17 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2320 2326
imp 2327 89
imp 2328 89
imp 2316 2329
imp 2330 89
imp 2331 89
imp 733 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2282 757
all 2341
all 2342
= 665 2288
imp 2344 89
all 2345
imp 2346 89
+ 2293 112
= 17 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2347 2353
imp 2354 89
imp 2355 89
imp 2343 2356
imp 2357 89
imp 2358 89
imp 733 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 2190
imp 2340 2368
imp 2313 2369
imp 2278 2370
all 2371
all 2372
all 2373
all 2374
imp 2198 2375
all 2376
* 717 0
= 169 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 1207
all 2383
all 2384
s 2378
* 2386 5
s 2387
= 2055 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 512
= 17 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
imp 2401 89
imp 2385 2402
imp 2403 89
imp 2404 89
imp 733 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
= 1730 720
imp 2414 89
all 2415
imp 2416 89
+ 725 364
= 17 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2417 2423
imp 2424 89
imp 2425 89
imp 1422 2426
imp 2427 89
imp 2428 89
imp 733 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 737 2132
all 2438
all 2439
= 562 720
imp 2441 89
all 2442
imp 2443 89
+ 725 127
= 17 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2444 2450
imp 2451 89
imp 2452 89
imp 2440 2453
imp 2454 89
imp 2455 89
imp 733 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 1245 2190
imp 2464 2465
imp 2437 2466
imp 2413 2467
all 2468
all 2469
all 2470
all 2471
ind 2198
= 127 1
* 1 1
* 2475 17
* 2476 5
= 51 2477
= 1 112
spec 1609 17 2218
mp 2437 2480 2218
refl 17
law 2482
subst 2479 17 51 2481 2483
* 51 51
* 2485 1
* 2486 5
= 51 2487
= 1 17
imp 2440 1234
imp 2490 89
imp 2491 89
imp 733 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 1246
spec 1642 717 2218
spec 2501 5 2502
mp 2464 2503 2218
refl 5
law 2505
subst 2489 5 51 2504 2506
* 2485 51
* 2508 1
= 51 2509
= 1 5
spec 1247 1 2218
mp 1245 2512 2218
refl 1
law 2514
subst 2511 1 51 2513 2515
* 2508 51
= 1 2517
= 2517 1
spec 56 51 2218
= 2517 52
= 2508 1
= 2508 52
refl 2508
law 2524
subst 2523 2485 51 2520 2525
subst 2522 2485 51 2520 2526
refl 2517
law 2528
subst 2521 2508 51 2527 2529
subst 2519 2485 51 2520 2530
subst 2518 2517 51 2531 2529
subst 2510 51 1 2516 2532
subst 2488 51 5 2507 2533
subst 2478 51 17 2484 2534
= 2055 720
imp 2536 89
all 2537
imp 2538 89
+ 725 512
= 17 2540
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2539 2545
imp 2546 89
imp 2547 89
imp 1210 2548
imp 2549 89
imp 2550 89
imp 733 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
spec 1596 112 2218
imp 511 1207
all 2561
all 2562
+ 955 1
* 283 5
s 2565
= 2564 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 519
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
imp 2579 89
imp 2563 2580
imp 2581 89
imp 2582 89
imp 733 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
= 2378 1
+ 51 51
* 2593 0
mul0 2593
law 2595
* 1 0
= 2378 2597
= 1 2593
= 2593 1
+ 51 0
s 2601
= 2602 193
add0 51
law 2604
refl 2602
law 2606
subst 2603 2601 51 2605 2607
addS 51 0
law 2609
subst 2600 2602 717 2608 2610
refl 2593
law 2612
subst 2599 2593 717 2611 2613
refl 2378
law 2615
subst 2598 717 2593 2614 2616
subst 2592 2594 0 2596 2617
subst 2591 2378 0 2618 2218
mp 2559 2560 2619
subst 2474 51 2189 2535 2620
intro 2621
intro 2622
intro 2623
intro 2624
gen 2625
gen 2626
gen 2627
gen 2628
mp 2472 2473 2629
v n10
* 717 2631
= 169 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 1207
all 2637
all 2638
* 1910 5
s 2640
= 665 2641
imp 2642 89
all 2643
imp 2644 89
* 1 2641
+ 2646 112
= 17 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2645 2652
imp 2653 89
imp 2654 89
imp 2639 2655
imp 2656 89
imp 2657 89
imp 733 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
* 717 127
spec 1376 2669 2218
* 112 112
* 2671 17
* 2672 5
= 127 2673
v n11
* 717 2675
s 2676
= 169 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 1207
all 2682
all 2683
s 2047
s 2685
* 2686 5
s 2687
= 665 2688
imp 2689 89
all 2690
imp 2691 89
* 1 2688
+ 2693 112
= 17 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 2692 2699
imp 2700 89
imp 2701 89
imp 2684 2702
imp 2703 89
imp 2704 89
imp 733 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
spec 1376 1388 2218
* 127 127
* 2717 112
* 2718 17
= 364 2719
v n12
= 169 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 1419
all 2726
all 2727
s 2631
* 2729 5
s 2730
= 665 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 112
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
imp 2744 89
imp 2728 2745
imp 2746 89
imp 2747 89
imp 733 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
spec 1483 512 2218
* 364 364
* 2760 127
* 2761 112
= 512 2762
v n13
= 169 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 2132
all 2769
all 2770
s 2675
* 2772 5
s 2773
= 665 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 112
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
imp 2787 89
imp 2771 2788
imp 2789 89
imp 2790 89
imp 733 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 683 2132
all 2802
all 2803
imp 2804 817
imp 2805 89
imp 2806 89
imp 733 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
spec 1583 717 2218
spec 2818 519 2819
* 512 512
* 2821 364
* 2822 127
= 519 2823
v n14
= 169 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 757
all 2830
all 2831
s 2721
* 2833 5
s 2834
= 665 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 112
= 17 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
imp 2848 89
imp 2832 2849
imp 2850 89
imp 2851 89
imp 733 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
spec 873 690 2218
* 519 519
* 2864 512
* 2865 364
= 690 2866
v n15
* 717 2868
s 2869
= 169 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 757
all 2875
all 2876
* 717 2764
s 2878
s 2879
* 2880 5
s 2881
= 665 2882
imp 2883 89
all 2884
imp 2885 89
* 1 2882
+ 2887 112
= 17 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
imp 2886 2893
imp 2894 89
imp 2895 89
imp 2877 2896
imp 2897 89
imp 2898 89
imp 733 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
spec 873 2685 2218
* 690 690
* 2911 519
* 2912 512
= 779 2913
v n16
* 717 2915
s 2916
s 2917
= 169 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 757
all 2923
all 2924
* 717 2825
s 2926
s 2927
s 2928
* 2929 5
s 2930
= 665 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 112
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2944 89
imp 2925 2945
imp 2946 89
imp 2947 89
imp 733 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
s 2632
s 2959
spec 873 2960 2218
* 779 779
* 2962 690
* 2963 519
= 2631 2964
= 2675 1
* 1 364
= 1611 1
* 1 1611
* 17 519
* 5 2970
= 2971 1
s 2677
* 2973 5
* 2974 1611
* 717 2721
s 2976
s 2977
* 2978 17
* 2979 2970
= 2980 1
* 5 2719
* 2974 2982
* 17 2762
* 2979 2984
= 2985 1
* 5 127
* 2987 2987
* 112 717
* 2988 2989
* 2772 17
* 2990 2991
* 2631 2631
* 2993 779
* 2994 690
= 1 2995
* 2475 779
* 2997 690
* 17 364
* 2999 2999
* 127 717
* 3000 3001
* 2833 112
* 3002 3003
= 2998 3004
= 1 2631
= 169 2917
imp 3007 89
all 3008
imp 3009 89
imp 3010 757
all 3011
all 3012
* 2928 5
s 3014
= 562 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 127
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
imp 3028 89
imp 3013 3029
imp 3030 89
imp 3031 89
imp 733 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
s 2915
= 169 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 1419
all 3046
all 3047
+ 2833 1
s 2825
s 3050
* 3051 5
s 3052
= 3049 3053
imp 3054 89
all 3055
imp 3056 89
* 1 3053
+ 3058 2721
= 17 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
imp 3066 89
imp 3048 3067
imp 3068 89
imp 3069 89
imp 733 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
= 169 2915
imp 3079 89
all 3080
imp 3081 89
imp 3082 1419
all 3083
all 3084
* 3050 5
s 3086
= 2564 3087
imp 3088 89
all 3089
imp 3090 89
* 1 3087
+ 3092 519
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3091 3098
imp 3099 89
imp 3100 89
imp 3085 3101
imp 3102 89
imp 3103 89
imp 733 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
v n17
= 169 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 1419
all 3118
all 3119
+ 1755 1
s 2868
* 3122 5
s 3123
= 3121 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 690
= 17 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
imp 3137 89
imp 3120 3138
imp 3139 89
imp 3140 89
imp 733 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
s 3113
= 169 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 1419
all 3155
all 3156
s 2764
+ 3158 1
s 3122
* 3160 5
s 3161
= 3159 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 2764
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
imp 3175 89
imp 3157 3176
imp 3177 89
imp 3178 89
imp 733 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
* 717 3113
s 3188
= 169 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 757
all 3194
all 3195
s 2870
* 3197 5
s 3198
= 665 3199
imp 3200 89
all 3201
imp 3202 89
* 1 3199
+ 3204 112
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
imp 3212 89
imp 3196 3213
imp 3214 89
imp 3215 89
imp 733 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
= 2631 2967
imp 3224 3225
imp 3187 3226
imp 3149 3227
v n18
= 169 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 1419
all 3234
all 3235
+ 2241 1
* 3041 5
s 3238
= 3237 3239
imp 3240 89
all 3241
imp 3242 89
* 1 3239
+ 3244 779
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3243 3250
imp 3251 89
imp 3252 89
imp 3236 3253
imp 3254 89
imp 3255 89
imp 733 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
s 3229
= 169 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 1419
all 3270
all 3271
s 3041
* 3273 5
s 3274
= 562 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 127
= 17 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3288 89
imp 3272 3289
imp 3290 89
imp 3291 89
imp 733 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
* 717 3229
s 3301
= 169 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 757
all 3307
all 3308
* 2918 5
s 3310
= 665 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 112
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
imp 3324 89
imp 3309 3325
imp 3326 89
imp 3327 89
imp 733 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
* 1 512
= 5 3337
imp 3336 3338
imp 3300 3339
imp 3264 3340
all 3341
v n19
= 169 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 1419
all 3348
all 3349
* 3150 5
s 3351
= 1730 3352
imp 3353 89
all 3354
imp 3355 89
* 1 3352
+ 3357 364
= 17 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3356 3363
imp 3364 89
imp 3365 89
imp 3350 3366
imp 3367 89
imp 3368 89
imp 733 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
s 3343
= 169 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 1419
all 3383
all 3384
s 3150
* 3386 5
s 3387
= 562 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 127
= 17 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
imp 3401 89
imp 3385 3402
imp 3403 89
imp 3404 89
imp 733 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
* 717 3343
s 3414
= 169 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 757
all 3420
all 3421
s 3189
* 3423 5
s 3424
= 665 3425
imp 3426 89
all 3427
imp 3428 89
* 1 3425
+ 3430 112
= 17 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3429 3436
imp 3437 89
imp 3438 89
imp 3422 3439
imp 3440 89
imp 3441 89
imp 733 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 1819
imp 3413 3451
imp 3377 3452
all 3453
all 3454
spec 1953 2675 2218
spec 3455 127 3456
spec 3342 779 3457
spec 3228 5 3458
mp 3112 3459 2218
mp 3078 3460 2218
mp 3040 3461 2218
refl 779
law 3463
subst 3006 779 2987 3462 3464
* 3000 1
* 3466 690
= 3467 3004
= 1 779
imp 3045 2132
all 3470
all 3471
+ 2772 1
= 3473 3053
imp 3474 89
all 3475
imp 3476 89
+ 3058 2675
= 17 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3477 3483
imp 3484 89
imp 3485 89
imp 3472 3486
imp 3487 89
imp 3488 89
imp 733 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3082 2132
all 3498
all 3499
= 2055 3087
imp 3501 89
all 3502
imp 3503 89
+ 3092 512
= 17 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3504 3510
imp 3511 89
imp 3512 89
imp 3500 3513
imp 3514 89
imp 3515 89
imp 733 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3117 2132
all 3525
all 3526
= 2564 3124
imp 3528 89
all 3529
imp 3530 89
+ 3129 519
= 17 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3531 3537
imp 3538 89
imp 3539 89
imp 3527 3540
imp 3541 89
imp 3542 89
imp 733 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3154 2132
all 3552
all 3553
= 665 3162
imp 3555 89
all 3556
imp 3557 89
+ 3167 112
= 17 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3558 3564
imp 3565 89
imp 3566 89
imp 3554 3567
imp 3568 89
imp 3569 89
imp 733 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
= 1 3001
imp 3578 3579
imp 3551 3580
imp 3233 2132
all 3582
all 3583
= 562 3239
imp 3585 89
all 3586
imp 3587 89
+ 3244 127
= 17 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3588 3594
imp 3595 89
imp 3596 89
imp 3584 3597
imp 3598 89
imp 3599 89
imp 733 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3269 2132
all 3609
all 3610
= 665 3275
imp 3612 89
all 3613
imp 3614 89
+ 3280 112
= 17 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3615 3621
imp 3622 89
imp 3623 89
imp 3611 3624
imp 3625 89
imp 3626 89
imp 733 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
= 1 2117
imp 3635 3636
imp 3608 3637
all 3638
imp 917 2132
all 3640
all 3641
imp 3642 941
imp 3643 89
imp 3644 89
imp 733 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 959 2132
all 3654
all 3655
imp 3656 1193
imp 3657 89
imp 3658 89
imp 733 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 3636
imp 3653 3668
all 3669
all 3670
spec 2045 717 2218
spec 3671 2675 3672
spec 3639 112 3673
spec 3581 690 3674
mp 3524 3675 2218
mp 3497 3676 2218
refl 690
law 3678
subst 3469 690 2989 3677 3679
* 3002 1
= 3681 3004
= 1 690
imp 3045 757
all 3684
all 3685
+ 2729 1
= 3687 3053
imp 3688 89
all 3689
imp 3690 89
+ 3058 2631
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3691 3697
imp 3698 89
imp 3699 89
imp 3686 3700
imp 3701 89
imp 3702 89
imp 733 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3082 757
all 3712
all 3713
= 1730 3087
imp 3715 89
all 3716
imp 3717 89
+ 3092 364
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 89
imp 3714 3727
imp 3728 89
imp 3729 89
imp 733 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3117 757
all 3739
all 3740
= 2055 3124
imp 3742 89
all 3743
imp 3744 89
+ 3129 512
= 17 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3745 3751
imp 3752 89
imp 3753 89
imp 3741 3754
imp 3755 89
imp 3756 89
imp 733 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3154 757
all 3766
all 3767
imp 3768 3567
imp 3769 89
imp 3770 89
imp 733 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
= 1 3003
imp 3779 3780
imp 3765 3781
imp 3233 757
all 3783
all 3784
imp 3785 3597
imp 3786 89
imp 3787 89
imp 733 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3269 757
all 3797
all 3798
imp 3799 3624
imp 3800 89
imp 3801 89
imp 733 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
* 3158 5
= 1 3811
imp 3810 3812
imp 3796 3813
all 3814
spec 1831 2675 2218
spec 3815 17 3816
spec 3782 519 3817
mp 3738 3818 2218
mp 3711 3819 2218
refl 519
law 3821
subst 3683 519 2991 3820 3822
refl 2992
law 3824
subst 3682 2991 519 3823 3825
subst 3468 2989 690 3680 3826
subst 3005 2987 779 3465 3827
refl 2964
law 3829
subst 2996 2964 2992 3828 3830
* 112 2717
* 17 3832
* 5 3833
* 5 3834
* 127 2675
* 127 3836
* 112 3837
* 17 3838
* 5 3839
* 5 3840
+ 3841 3841
+ 3835 3842
+ 3835 3843
= 1 3004
= 3004 1
* 5 3832
* 5 3847
+ 3848 3848
* 17 2675
+ 17 3850
* 3849 3851
* 127 2760
* 17 3853
* 17 3854
+ 3855 3855
* 112 2721
+ 112 3857
* 3856 3858
= 3859 1
+ 3835 3841
+ 3861 3861
* 112 3853
* 17 3863
* 17 3864
* 364 2721
* 364 3866
* 127 3867
* 112 3868
* 17 3869
* 17 3870
+ 3865 3871
+ 3872 3872
= 3873 1
+ 3841 3861
+ 3835 3875
+ 3871 3872
+ 3865 3877
+ 3865 1
= 3878 3879
+ 3871 3879
+ 3871 1
+ 3865 3882
= 3881 3883
* 512 2764
* 512 3885
* 364 3886
* 127 3887
* 112 3888
* 112 3889
+ 3890 8
+ 3890 1
+ 5 3892
= 3891 3893
all 3894
spec 34 3841 2218
spec 3895 3835 3896
spec 3884 3841 3897
refl 3876
law 3899
subst 3880 3875 3843 3898 3900
+ 3872 1
= 3902 3883
* 364 2821
* 127 3904
* 112 3905
* 112 3906
+ 3907 5
+ 3908 1
+ 3907 8
= 3909 3910
all 3911
spec 23 3835 2218
spec 3912 3841 3913
spec 3903 3861 3914
subst 3874 3876 3844 3901 3915
* 3848 3851
+ 3917 3917
* 3855 3858
+ 3919 3919
= 3920 1
+ 3861 3917
+ 3872 3919
= 3923 3902
= 3919 1
* 3848 17
* 3848 3850
+ 3926 3927
* 3855 112
* 3855 3857
+ 3929 3930
= 3931 1
+ 3835 3927
+ 3865 3930
= 3934 3879
= 3930 1
* 3847 3850
* 5 3937
* 3854 3857
* 17 3939
= 3940 70
= 3939 1
* 3832 3850
* 5 3943
* 3853 3857
* 17 3945
= 3946 70
= 3945 1
* 17 3837
* 112 3949
* 112 3867
* 127 3951
= 3952 1
* 17 112
* 3954 3837
* 963 1
* 127 1
* 112 3957
= 3956 3958
* 127 5
* 3960 1
* 127 59
= 3961 3962
all 3963
spec 86 17 2218
spec 3964 112 3965
spec 3959 3837 3966
* 348 3837
* 127 112
* 3969 3867
* 1 3867
= 3970 3971
* 1 127
= 3957 3973
spec 66 112 2218
spec 3974 17 3975
refl 3968
law 3977
subst 3972 348 3954 3976 3978
= 1 3970
* 3969 1
* 127 238
= 3981 3982
* 364 5
* 3984 1
* 364 59
= 3985 3986
all 3987
spec 86 112 2218
spec 3988 17 3989
spec 3983 3837 3990
subst 3980 3968 3950 3991 3978
subst 3953 3968 3955 3979 3992
subst 3953 3955 3839 3967 3993
* 2717 3850
* 112 3995
* 2760 3857
* 127 3997
= 3998 3957
= 3997 1
* 17 3836
* 127 4001
* 112 3866
* 364 4003
= 4004 1
* 17 127
* 4006 3836
* 1549 1
* 364 1
* 112 4009
= 4008 4010
spec 3964 127 3965
spec 4011 3836 4012
* 146 3836
* 364 112
* 4015 3866
* 1 3866
= 4016 4017
= 4009 2967
spec 66 127 2218
spec 4019 17 4020
refl 4014
law 4022
subst 4018 146 4006 4021 4023
= 1 4016
* 4015 1
* 364 238
= 4026 4027
* 512 5
* 4029 1
* 512 59
= 4030 4031
all 4032
spec 86 127 2218
spec 4033 17 4034
spec 4028 3836 4035
subst 4025 4014 4002 4036 4023
subst 4005 4014 4007 4024 4037
subst 4005 4007 3949 4013 4038
* 127 3850
* 127 4040
* 364 3857
* 364 4042
= 4043 4009
= 4042 1
* 4006 2675
spec 4011 2675 4012
* 146 2675
* 4015 2721
* 1 2721
= 4049 4050
refl 4048
law 4052
subst 4051 146 4006 4021 4053
= 1 4049
spec 4028 2675 4035
subst 4055 4048 4040 4056 4053
subst 4045 4048 4046 4054 4057
subst 4045 4046 4001 4047 4058
refl 4041
law 4060
subst 4044 4040 4001 4059 4061
* 2760 1
* 364 4009
= 4063 4064
spec 4033 127 4034
spec 4065 3850 4066
subst 4000 4041 4002 4062 4067
subst 4000 4002 3949 4039 4068
refl 3996
law 4070
subst 3999 3995 3949 4069 4071
* 3853 1
* 127 4063
= 4073 4074
spec 3988 2717 3989
spec 4075 3850 4076
subst 3948 3996 3950 4072 4077
subst 3948 3950 3839 3994 4078
refl 3944
law 4080
subst 3947 3943 3839 4079 4081
* 3854 1
* 17 4073
= 4083 4084
* 148 1
* 112 59
= 4086 4087
all 4088
spec 86 5 2218
spec 4089 3832 4090
spec 4085 3850 4091
subst 3942 3944 3840 4082 4092
refl 3938
law 4094
subst 3941 3937 3840 4093 4095
* 3855 1
* 17 4083
= 4097 4098
spec 4089 3847 4090
spec 4099 3850 4100
subst 3936 3938 3841 4096 4101
refl 3933
law 4103
subst 3935 3927 3841 4102 4104
+ 1 3930
= 3931 4106
= 3929 1
* 3847 17
* 5 4109
* 3854 112
* 17 4111
= 4112 70
= 4111 1
* 3832 17
* 5 4115
* 3853 112
* 17 4117
= 4118 70
= 4117 1
* 17 2717
* 112 4121
* 112 2760
* 127 4123
= 4124 1
* 3954 2717
spec 3959 2717 3966
* 348 2717
* 3969 2760
* 1 2760
= 4129 4130
refl 4128
law 4132
subst 4131 348 3954 3976 4133
= 1 4129
spec 3983 2717 3990
subst 4135 4128 4122 4136 4133
subst 4125 4128 4126 4134 4137
subst 4125 4126 3833 4127 4138
* 2717 17
* 112 4140
* 2760 112
* 127 4142
= 4143 3957
= 4142 1
* 127 4006
* 364 1549
= 4147 1
* 4006 127
spec 4011 127 4012
* 146 127
* 4015 364
= 4152 2967
refl 4151
law 4154
subst 4153 146 4006 4021 4155
= 1 4152
spec 4028 127 4035
subst 4157 4151 4146 4158 4155
subst 4148 4151 4149 4156 4159
subst 4148 4149 4121 4150 4160
* 127 146
* 364 4015
= 4163 4009
refl 4162
law 4165
subst 4164 146 4006 4021 4166
spec 4065 17 4066
subst 4145 4162 4146 4167 4168
subst 4145 4146 4121 4161 4169
refl 4141
law 4171
subst 4144 4140 4121 4170 4172
spec 4075 17 4076
subst 4120 4141 4122 4173 4174
subst 4120 4122 3833 4139 4175
refl 4116
law 4177
subst 4119 4115 3833 4176 4178
spec 4085 17 4091
subst 4114 4116 3834 4179 4180
refl 4110
law 4182
subst 4113 4109 3834 4181 4183
spec 4099 17 4100
subst 4108 4110 3835 4184 4185
refl 3928
law 4187
subst 4107 3926 3835 4186 4188
subst 3932 3933 3861 4105 4189
* 3855 113
+ 3929 4097
= 4191 4192
* 112 3904
* 112 4194
* 4195 8
* 4195 5
* 4195 1
+ 4197 4198
= 4196 4199
all 4200
spec 74 3848 2218
spec 4201 17 4202
spec 4193 3850 4203
subst 3925 3928 3861 4190 4204
refl 3922
law 4206
subst 3924 3917 3861 4205 4207
+ 1 3919
= 3920 4209
refl 3918
law 4211
subst 4210 3917 3861 4205 4212
subst 3921 3922 3862 4208 4213
* 3856 1
+ 4097 4097
= 4215 4216
+ 4195 5
* 4218 1
+ 4198 59
= 4219 4220
all 4221
spec 80 3848 2218
spec 4222 3848 4223
spec 4217 3851 4224
subst 3860 3918 3862 4214 4225
subst 3860 3862 3844 3916 4226
* 3849 2991
* 3856 3003
= 4229 4215
= 3003 1
+ 51 2675
* 4232 17
+ 51 2721
* 4234 112
= 4235 1
* 51 17
* 2675 17
+ 4237 4238
* 51 112
* 2721 112
+ 4240 4241
= 4242 1
+ 17 4238
+ 112 4241
= 4245 113
* 2721 1
= 4247 4050
spec 66 2675 2218
spec 4248 17 4249
refl 4244
law 4251
subst 4246 4238 3850 4250 4252
+ 1 4241
= 4242 4254
spec 56 17 2218
refl 4239
law 4257
subst 4255 4237 17 4256 4258
subst 4243 4244 3851 4253 4259
* 4234 1
+ 55 4247
= 4261 4262
+ 51 5
* 4264 1
+ 55 59
= 4265 4266
all 4267
spec 80 51 2218
spec 4268 2675 4269
spec 4263 17 4270
subst 4236 4239 3851 4260 4271
= 3003 1996
= 2833 1
+ 2675 51
+ 2721 1
+ 1 2721
= 4276 4277
spec 15 2675 2218
spec 4278 51 4279
+ 2721 51
= 1 4281
= 4281 1
+ 2675 0
s 4284
+ 2721 0
s 4286
= 4287 193
add0 2675
law 4289
refl 4285
law 4291
subst 4288 4284 2675 4290 4292
addS 2675 0
law 4294
subst 4283 4285 2772 4293 4295
refl 4275
law 4297
subst 4282 4275 2772 4296 4298
subst 4274 4275 4232 4280 4299
refl 2991
law 4301
subst 4273 2772 4232 4300 4302
subst 4231 4233 3851 4272 4303
refl 4228
law 4305
subst 4230 2991 3851 4304 4306
* 1 3003
= 3004 4308
= 3002 1
* 5 2717
* 5 4311
+ 112 112
* 4312 4313
* 17 2760
* 17 4315
+ 127 127
* 4316 4317
= 4318 1
* 4312 112
+ 4320 4320
* 4316 127
+ 4322 4322
= 4323 1
+ 3848 4320
+ 3855 4322
+ 3855 1
= 4326 4327
= 4322 1
* 4311 112
* 5 4330
* 4315 127
* 17 4332
= 4333 70
= 4332 1
* 5 2718
* 17 2761
= 4337 70
= 2761 1
* 127 963
* 127 364
* 364 4341
= 4342 1
* 963 127
* 4341 1
* 127 4009
= 4345 4346
spec 3988 127 3989
spec 4347 127 4348
* 3969 127
* 364 127
* 4351 364
= 4352 2967
spec 4019 112 4020
refl 4350
law 4355
subst 4353 3969 963 4354 4356
= 1 4352
* 4351 1
* 364 3957
= 4359 4360
spec 4033 112 4034
spec 4361 127 4362
subst 4358 4350 4340 4363 4356
subst 4343 4350 4344 4357 4364
subst 4343 4344 3832 4349 4365
* 127 3969
* 364 4351
= 4368 4009
refl 4367
law 4370
subst 4369 3969 963 4354 4371
spec 4065 112 4066
subst 4339 4367 4340 4372 4373
subst 4339 4340 3832 4366 4374
refl 4336
law 4376
subst 4338 2718 3832 4375 4377
* 4315 1
* 17 4063
= 4379 4380
spec 4089 2717 4090
spec 4381 112 4382
subst 4335 4336 3847 4378 4383
refl 4331
law 4385
subst 4334 4330 3847 4384 4386
* 4316 1
* 17 4379
= 4388 4389
spec 4089 4311 4090
spec 4390 112 4391
subst 4329 4331 3848 4387 4392
refl 4325
law 4394
subst 4328 4320 3848 4393 4395
+ 1 4322
= 4323 4397
refl 4321
law 4399
subst 4398 4320 3848 4393 4400
subst 4324 4325 3849 4396 4401
* 4316 128
+ 4322 4388
= 4403 4404
* 112 2821
* 112 4406
* 4407 8
* 4407 5
* 4407 1
+ 4409 4410
= 4408 4411
all 4412
spec 74 4312 2218
spec 4413 112 4414
spec 4405 112 4415
subst 4319 4321 3849 4402 4416
* 4312 2989
* 4316 3001
= 4419 4388
= 3001 1
* 112 2593
* 127 2593
= 4423 1
* 112 51
+ 4425 4425
* 127 51
+ 4427 4427
= 4428 1
+ 112 4425
+ 127 4427
= 4431 128
spec 53 112 2218
refl 4430
law 4434
subst 4432 4425 112 4433 4435
+ 1 4427
= 4428 4437
refl 4426
law 4439
subst 4438 4425 112 4433 4440
subst 4429 4430 4313 4436 4441
* 127 216
+ 4427 3957
= 4443 4444
* 364 8
+ 3984 4009
= 4446 4447
all 4448
spec 74 112 2218
spec 4449 51 4450
spec 4445 51 4451
subst 4424 4426 4313 4442 4452
= 3001 3957
refl 2989
law 4455
subst 4454 717 2593 2614 4456
subst 4421 4422 4313 4453 4457
refl 4418
law 4459
subst 4420 2989 4313 4458 4460
* 1 3001
= 3002 4462
= 3000 1
* 127 2987
* 5 4465
* 364 2999
* 17 4467
= 4468 70
= 4467 1
* 2987 127
* 2999 1
* 17 4009
= 4472 4473
spec 4089 127 4090
spec 4474 127 4475
* 3960 127
* 364 17
* 4478 364
= 4479 2967
spec 4019 5 4020
refl 4477
law 4482
subst 4480 3960 2987 4481 4483
= 1 4479
* 4478 1
* 364 70
= 4486 4487
spec 4033 5 4034
spec 4488 127 4489
subst 4485 4477 4465 4490 4483
subst 4470 4477 4471 4484 4491
subst 4470 4471 4311 4476 4492
refl 4466
law 4494
subst 4469 4465 4311 4493 4495
spec 4474 2987 4475
subst 4464 4466 4312 4496 4497
refl 2990
law 4499
subst 4463 2988 4312 4498 4500
subst 4310 4418 4314 4461 4501
subst 4310 4314 3849 4417 4502
subst 4309 2990 3849 4503 3825
subst 3846 4228 3852 4307 4504
subst 3846 3852 3844 4227 4505
subst 3845 2992 3844 4506 3825
* 5 2675
+ 4508 4508
+ 5 4509
+ 5 4510
* 4511 3834
* 17 2721
+ 4513 4513
+ 17 4514
+ 17 4515
* 4516 3864
= 4517 1
* 4510 3834
+ 3835 4519
* 4515 3864
+ 3865 4521
= 4522 3879
= 4521 1
* 4509 3834
+ 3835 4525
* 4514 3864
+ 3865 4527
= 4528 3879
= 4527 1
* 4508 3834
+ 4531 4531
* 4513 3864
+ 4533 4533
= 4534 1
+ 3841 4531
+ 3871 4533
= 4537 3882
= 4533 1
* 2675 3834
* 5 4540
* 2721 3864
* 17 4542
= 4543 70
= 4542 1
* 2675 3833
* 5 4546
* 2721 3863
* 17 4548
= 4549 70
= 4548 1
* 2675 3832
* 17 4552
* 2721 3853
* 112 4554
= 4555 238
= 4554 1
* 2675 2717
* 112 4558
* 2721 2760
* 127 4560
= 4561 3957
= 4560 1
* 2675 127
* 127 4564
* 2721 364
* 364 4566
= 4567 4009
spec 4248 127 4249
refl 4565
law 4570
subst 4568 4564 3836 4569 4571
* 3836 127
* 3866 1
* 364 4247
= 4574 4575
spec 4033 2675 4034
spec 4576 127 4577
* 4564 127
* 4566 364
= 4580 2967
refl 4579
law 4582
subst 4581 4564 3836 4569 4583
= 1 4580
* 4566 1
* 2721 4009
= 4586 4587
* 2764 5
* 4589 1
* 2764 59
= 4590 4591
all 4592
spec 86 2675 2218
spec 4593 127 4594
spec 4588 127 4595
subst 4585 4579 4558 4596 4583
subst 4563 4579 4573 4584 4597
subst 4563 4573 4565 4578 4598
subst 4563 4565 3837 4572 4599
refl 4559
law 4601
subst 4562 4558 3837 4600 4602
* 112 2675
* 4604 2717
* 127 2721
* 4606 1
* 127 4247
= 4607 4608
spec 3988 2675 3989
spec 4609 2717 4610
* 2675 112
* 4612 2717
* 2721 127
* 4614 2760
= 4615 4130
spec 4248 112 4249
refl 4613
law 4618
subst 4616 4612 4604 4617 4619
= 1 4615
* 4614 1
* 2721 3957
= 4622 4623
spec 4593 112 4594
spec 4624 2717 4625
subst 4621 4613 4552 4626 4619
subst 4557 4613 4605 4620 4627
subst 4557 4605 4559 4611 4628
subst 4557 4559 3838 4603 4629
refl 4553
law 4631
subst 4556 4552 3838 4630 4632
* 3850 3832
* 3857 1
* 112 4247
= 4635 4636
spec 3964 2675 3965
spec 4637 3832 4638
* 4238 3832
* 4241 3853
* 1 3853
= 4641 4642
refl 4640
law 4644
subst 4643 4238 3850 4250 4645
= 1 4641
* 4241 1
* 2721 238
= 4648 4649
spec 4593 17 4594
spec 4650 3832 4651
subst 4647 4640 4546 4652 4645
subst 4551 4640 4634 4646 4653
subst 4551 4634 4553 4639 4654
subst 4551 4553 3839 4633 4655
refl 4547
law 4657
subst 4550 4546 3839 4656 4658
* 4508 3833
* 4513 1
* 17 4247
= 4661 4662
spec 4089 2675 4090
spec 4663 3833 4664
* 2675 5
* 4666 3833
* 2721 17
* 4668 3863
* 1 3863
= 4669 4670
spec 4248 5 4249
refl 4667
law 4673
subst 4671 4666 4508 4672 4674
= 1 4669
* 4668 1
* 2721 70
= 4677 4678
spec 4593 5 4594
spec 4679 3833 4680
subst 4676 4667 4540 4681 4674
subst 4545 4667 4660 4675 4682
subst 4545 4660 4547 4665 4683
subst 4545 4547 3840 4659 4684
refl 4541
law 4686
subst 4544 4540 3840 4685 4687
spec 4663 3834 4664
subst 4539 4541 3841 4688 4689
refl 4536
law 4691
subst 4538 4531 3841 4690 4692
+ 1 4533
= 4534 4694
refl 4532
law 4696
subst 4695 4531 3841 4690 4697
subst 4535 4536 3842 4693 4698
* 4514 1
+ 4661 4661
= 4700 4701
* 112 2764
+ 4703 5
* 4704 1
* 4703 1
+ 4706 59
= 4705 4707
all 4708
spec 80 4508 2218
spec 4709 4508 4710
spec 4702 3834 4711
subst 4530 4532 3842 4699 4712
refl 4526
law 4714
subst 4529 4525 3842 4713 4715
* 4515 1
+ 70 4700
= 4717 4718
* 135 1
+ 238 59
= 4720 4721
all 4722
spec 80 5 2218
spec 4723 4509 4724
spec 4719 3834 4725
subst 4524 4526 3843 4716 4726
refl 4520
law 4728
subst 4523 4519 3843 4727 4729
* 4516 1
+ 70 4717
= 4731 4732
spec 4723 4510 4724
spec 4733 3834 4734
subst 4518 4520 3844 4730 4735
* 4511 2982
* 4516 2984
= 4738 4731
= 2984 70
= 2762 1
= 2762 1996
refl 2719
law 4743
subst 4742 2718 3832 4375 4744
subst 4741 4115 3833 4176 4745
refl 2982
law 4747
subst 4740 2719 3833 4746 4748
refl 4737
law 4750
subst 4739 2982 3834 4749 4751
* 1 2984
= 2985 4753
= 2979 1
+ 2675 2675
+ 51 4756
+ 51 4757
* 4758 5
+ 2721 2721
+ 51 4760
+ 51 4761
* 4762 17
= 4763 1
* 4757 5
+ 719 4765
* 4761 17
+ 4237 4767
= 4768 1
+ 5 4765
+ 17 4767
= 4771 25
= 4767 1
* 4756 5
+ 719 4774
* 4760 17
+ 4237 4776
= 4777 1
+ 5 4774
+ 17 4776
= 4780 25
= 4776 1
+ 4666 4666
+ 4668 4668
= 4784 1
+ 4508 4666
+ 4513 4668
+ 4513 1
= 4787 4788
refl 4786
law 4790
subst 4789 4666 4508 4672 4791
+ 1 4668
= 4784 4793
refl 4783
law 4795
subst 4794 4666 4508 4672 4796
subst 4785 4786 4509 4792 4797
* 4760 1
+ 4247 4247
= 4799 4800
+ 2764 5
* 4802 1
* 2764 1
+ 4804 59
= 4803 4805
all 4806
spec 80 2675 2218
spec 4807 2675 4808
spec 4801 5 4809
subst 4782 4783 4509 4798 4810
refl 4779
law 4812
subst 4781 4774 4509 4811 4813
+ 1 4776
= 4777 4815
spec 56 5 2218
refl 4775
law 4818
subst 4816 719 5 4817 4819
subst 4778 4779 4510 4814 4820
* 4761 1
+ 55 4799
= 4822 4823
spec 4268 4756 4269
spec 4824 5 4825
subst 4773 4775 4510 4821 4826
refl 4770
law 4828
subst 4772 4765 4510 4827 4829
+ 1 4767
= 4768 4831
refl 4766
law 4833
subst 4832 719 5 4817 4834
subst 4769 4770 4511 4830 4835
* 4762 1
+ 55 4822
= 4837 4838
spec 4268 4757 4269
spec 4839 5 4840
subst 4764 4766 4511 4836 4841
= 2979 1818
= 2978 1
+ 4757 51
+ 4761 51
= 4846 1
+ 4756 51
+ 51 4848
+ 4760 51
+ 51 4850
= 4851 216
= 4850 1
+ 2675 4232
+ 2721 216
+ 51 4276
= 4855 4856
+ 2764 8
+ 2764 1
+ 5 4859
= 4858 4860
all 4861
spec 34 2675 2218
spec 4862 51 4863
spec 4857 2675 4864
+ 2675 4275
+ 2721 4281
= 4867 4276
refl 4866
law 4869
subst 4868 4275 4232 4280 4870
+ 4760 1
+ 2721 4276
= 4872 4873
+ 4802 1
= 4875 4858
all 4876
spec 23 2675 2218
spec 4877 2675 4878
spec 4874 51 4879
subst 4853 4866 4854 4871 4880
subst 4853 4854 4757 4865 4881
refl 4849
law 4883
subst 4852 4848 4757 4882 4884
+ 4761 1
+ 51 4872
= 4886 4887
+ 4264 1
+ 51 8
= 4889 4890
all 4891
spec 23 51 2218
spec 4892 4756 4893
spec 4888 51 4894
subst 4847 4849 4758 4885 4895
s 4757
= 1 4846
+ 4757 0
s 4899
+ 4761 0
s 4901
= 4902 193
add0 4757
law 4904
refl 4900
law 4906
subst 4903 4899 4757 4905 4907
addS 4757 0
law 4909
subst 4847 4900 4897 4908 4910
refl 4845
law 4912
subst 4898 4845 4897 4911 4913
= 2978 193
= 2977 1
s 4756
= 1 4850
+ 4756 0
s 4919
+ 4760 0
s 4921
= 4922 193
add0 4756
law 4924
refl 4920
law 4926
subst 4923 4919 4756 4925 4927
addS 4756 0
law 4929
subst 4853 4920 4917 4928 4930
refl 4848
law 4932
subst 4918 4848 4917 4931 4933
= 2977 193
= 2976 1
* 2593 2675
* 2593 2721
= 4938 1
* 51 2675
+ 4940 4940
* 51 2721
+ 4942 4942
= 4943 1
+ 2675 4940
+ 2721 4942
= 4946 4276
spec 56 2675 2218
refl 4945
law 4949
subst 4947 4940 2675 4948 4950
+ 1 4942
= 4943 4952
refl 4941
law 4954
subst 4953 4940 2675 4948 4955
subst 4944 4945 4756 4951 4956
* 2593 1
+ 55 55
= 4958 4959
spec 4268 51 4269
spec 4960 2675 4961
subst 4939 4941 4756 4957 4962
= 2976 4050
refl 2676
law 4965
subst 4964 717 2593 2614 4966
subst 4936 4937 4756 4963 4967
refl 2677
law 4969
subst 4935 2676 4756 4968 4970
subst 4916 4917 4848 4934 4971
subst 4916 4848 4757 4882 4972
refl 2973
law 4974
subst 4915 2677 4757 4973 4975
subst 4844 4897 4845 4914 4976
subst 4844 4845 4758 4896 4977
refl 2974
law 4979
subst 4843 2973 4758 4978 4980
subst 4755 4759 4511 4842 4981
refl 2983
law 4983
subst 4754 2974 4511 4982 4984
subst 2986 4737 4512 4752 4985
subst 2986 4512 3844 4736 4986
subst 2986 3844 2992 4507 4987
subst 2986 2992 2964 3831 4988
* 2979 70
= 4990 2985
= 1 519
= 169 2916
imp 4993 89
all 4994
imp 4995 89
imp 4996 1207
all 4997
all 4998
* 2927 5
s 5000
= 3237 5001
imp 5002 89
all 5003
imp 5004 89
* 1 5001
+ 5006 779
= 17 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5005 5012
imp 5013 89
imp 5014 89
imp 4999 5015
imp 5016 89
imp 5017 89
imp 733 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
= 169 3188
imp 5027 89
all 5028
imp 5029 89
imp 5030 1207
all 5031
all 5032
* 2870 5
s 5034
= 3687 5035
imp 5036 89
all 5037
imp 5038 89
* 1 5035
+ 5040 2631
= 17 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 5039 5046
imp 5047 89
imp 5048 89
imp 5033 5049
imp 5050 89
imp 5051 89
imp 733 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
= 665 3124
imp 5061 89
all 5062
imp 5063 89
+ 3129 112
= 17 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5064 5070
imp 5071 89
imp 5072 89
imp 3741 5073
imp 5074 89
imp 5075 89
imp 733 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
* 2761 1
= 519 5085
imp 5084 5086
imp 3551 5087
imp 3149 5088
imp 5060 5089
= 169 3301
imp 5091 89
all 5092
imp 5093 89
imp 5094 1207
all 5095
all 5096
* 2917 5
s 5098
= 3473 5099
imp 5100 89
all 5101
imp 5102 89
* 1 5099
+ 5104 2675
= 17 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5103 5110
imp 5111 89
imp 5112 89
imp 5097 5113
imp 5114 89
imp 5115 89
imp 733 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
= 665 3239
imp 5125 89
all 5126
imp 5127 89
+ 3244 112
= 17 5129
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 5128 5134
imp 5135 89
imp 5136 89
imp 3785 5137
imp 5138 89
imp 5139 89
imp 733 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
* 2821 5
* 5149 1
= 690 5150
imp 5148 5151
imp 3608 5152
imp 3264 5153
imp 5124 5154
all 5155
= 169 3414
imp 5157 89
all 5158
imp 5159 89
imp 5160 1207
all 5161
all 5162
* 3189 5
s 5164
= 3049 5165
imp 5166 89
all 5167
imp 5168 89
* 1 5165
+ 5170 2721
= 17 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5169 5176
imp 5177 89
imp 5178 89
imp 5163 5179
imp 5180 89
imp 5181 89
imp 733 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 3347 2132
all 5191
all 5192
= 562 3352
imp 5194 89
all 5195
imp 5196 89
+ 3357 127
= 17 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5197 5203
imp 5204 89
imp 5205 89
imp 5193 5206
imp 5207 89
imp 5208 89
imp 733 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 3347 757
all 5218
all 5219
= 665 3352
imp 5221 89
all 5222
imp 5223 89
+ 3357 112
= 17 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5224 5230
imp 5231 89
imp 5232 89
imp 5220 5233
imp 5234 89
imp 5235 89
imp 733 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
= 779 2189
imp 5244 5245
imp 5217 5246
imp 3377 5247
imp 5190 5248
all 5249
all 5250
v n20
* 717 5252
= 169 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 1207
all 5258
all 5259
* 3302 5
s 5261
= 2055 5262
imp 5263 89
all 5264
imp 5265 89
* 1 5262
+ 5267 512
= 17 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5266 5273
imp 5274 89
imp 5275 89
imp 5260 5276
imp 5277 89
imp 5278 89
imp 733 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
= 169 5252
imp 5288 89
all 5289
imp 5290 89
imp 5291 1419
all 5292
all 5293
* 3265 5
s 5295
= 1730 5296
imp 5297 89
all 5298
imp 5299 89
* 1 5296
+ 5301 364
= 17 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5300 5307
imp 5308 89
imp 5309 89
imp 5294 5310
imp 5311 89
imp 5312 89
imp 733 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5291 2132
all 5322
all 5323
= 562 5296
imp 5325 89
all 5326
imp 5327 89
+ 5301 127
= 17 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5328 5334
imp 5335 89
imp 5336 89
imp 5324 5337
imp 5338 89
imp 5339 89
imp 733 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5291 757
all 5349
all 5350
= 665 5296
imp 5352 89
all 5353
imp 5354 89
+ 5301 112
= 17 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5355 5361
imp 5362 89
imp 5363 89
imp 5351 5364
imp 5365 89
imp 5366 89
imp 733 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 2190
imp 5348 5376
imp 5321 5377
imp 5287 5378
all 5379
all 5380
all 5381
spec 5382 512 2218
spec 5251 127 5383
spec 5156 112 5384
spec 5090 17 5385
mp 5026 5386 2218
mp 3112 5387 2218
mp 3524 5388 2218
mp 3738 5389 2218
refl 512
law 5391
subst 4992 512 2719 5390 5392
subst 4991 2719 512 5393 4984
subst 2981 2983 2964 4989 5394
* 1 2970
= 5396 2980
= 1730 3199
imp 5398 89
all 5399
imp 5400 89
+ 3204 364
= 17 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5401 5407
imp 5408 89
imp 5409 89
imp 3196 5410
imp 5411 89
imp 5412 89
imp 733 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
= 169 3423
imp 5422 89
all 5423
imp 5424 89
imp 5425 757
all 5426
all 5427
s 3197
* 5429 5
s 5430
= 665 5431
imp 5432 89
all 5433
imp 5434 89
* 1 5431
+ 5436 112
= 17 5437
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5435 5442
imp 5443 89
imp 5444 89
imp 5428 5445
imp 5446 89
imp 5447 89
imp 733 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
= 1 2979
imp 5456 5457
imp 5421 5458
= 562 3311
imp 5460 89
all 5461
imp 5462 89
+ 3316 127
= 17 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5463 5469
imp 5470 89
imp 5471 89
imp 3309 5472
imp 5473 89
imp 5474 89
imp 733 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
s 3302
= 169 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 757
all 5489
all 5490
s 2918
* 5492 5
s 5493
= 665 5494
imp 5495 89
all 5496
imp 5497 89
* 1 5494
+ 5499 112
= 17 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5498 5505
imp 5506 89
imp 5507 89
imp 5491 5508
imp 5509 89
imp 5510 89
imp 733 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
= 1 2881
imp 5519 5520
imp 5483 5521
all 5522
spec 1831 2677 2218
spec 5523 5 5524
spec 5459 1 5525
mp 3040 5526 2218
mp 2956 5527 2218
subst 2511 1 2974 5528 2515
refl 2975
law 5530
subst 5397 2974 1 5529 5531
subst 2972 2975 2964 5395 5532
= 59 2971
= 1 512
imp 3010 1207
all 5536
all 5537
= 3121 3015
imp 5539 89
all 5540
imp 5541 89
+ 3020 690
= 17 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5542 5548
imp 5549 89
imp 5550 89
imp 5538 5551
imp 5552 89
imp 5553 89
imp 733 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 3193 1207
all 5563
all 5564
= 3237 3199
imp 5566 89
all 5567
imp 5568 89
+ 3204 779
= 17 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 5577 89
imp 5565 5578
imp 5579 89
imp 5580 89
imp 733 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
* 1 519
= 512 5590
imp 3224 5591
imp 5589 5592
imp 5060 5593
imp 3306 1207
all 5595
all 5596
imp 5597 5472
imp 5598 89
imp 5599 89
imp 733 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
* 1 690
= 5 5609
imp 3336 5610
imp 5608 5611
imp 5124 5612
all 5613
= 1730 5165
imp 5615 89
all 5616
imp 5617 89
+ 5170 364
= 17 5619
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 5618 5624
imp 5625 89
imp 5626 89
imp 5163 5627
imp 5628 89
imp 5629 89
imp 733 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 3419 1207
all 5639
all 5640
= 562 3425
imp 5642 89
all 5643
imp 5644 89
+ 3430 127
= 17 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5645 5651
imp 5652 89
imp 5653 89
imp 5641 5654
imp 5655 89
imp 5656 89
imp 733 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 3451
imp 5638 5666
all 5667
all 5668
spec 1825 2676 2218
spec 5669 512 5670
spec 5614 364 5671
spec 5594 5 5672
mp 5026 5673 2218
mp 5562 5674 2218
mp 3040 5675 2218
refl 364
law 5677
subst 5535 364 1611 5676 5678
refl 2969
law 5680
subst 5534 1611 364 5679 5681
subst 2968 2969 2964 5533 5682
imp 2922 1207
all 5684
all 5685
= 3159 2931
imp 5687 89
all 5688
imp 5689 89
+ 2936 2764
= 17 5691
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 5690 5696
imp 5697 89
imp 5698 89
imp 5686 5699
imp 5700 89
imp 5701 89
imp 733 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5425 1207
all 5711
all 5712
+ 3050 1
= 5714 5431
imp 5715 89
all 5716
imp 5717 89
+ 5436 2825
= 17 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5718 5724
imp 5725 89
imp 5726 89
imp 5713 5727
imp 5728 89
imp 5729 89
imp 733 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
= 2675 3337
imp 5456 5739
imp 5738 5740
imp 5589 5741
= 3687 3311
imp 5743 89
all 5744
imp 5745 89
+ 3316 2631
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 5754 89
imp 5597 5755
imp 5756 89
imp 5757 89
imp 733 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5488 1207
all 5767
all 5768
= 562 5494
imp 5770 89
all 5771
imp 5772 89
+ 5499 127
= 17 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5773 5779
imp 5780 89
imp 5781 89
imp 5769 5782
imp 5783 89
imp 5784 89
imp 733 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
= 5 5590
imp 5519 5794
imp 5793 5795
imp 5766 5796
all 5797
= 1730 3425
imp 5799 89
all 5800
imp 5801 89
+ 3430 364
= 17 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5802 5808
imp 5809 89
imp 5810 89
imp 5641 5811
imp 5812 89
imp 5813 89
imp 733 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
s 3415
= 169 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 1207
all 5828
all 5829
s 3423
* 5831 5
s 5832
= 562 5833
imp 5834 89
all 5835
imp 5836 89
* 1 5833
+ 5838 127
= 17 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 5837 5844
imp 5845 89
imp 5846 89
imp 5830 5847
imp 5848 89
imp 5849 89
imp 733 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5827 757
all 5859
all 5860
= 665 5833
imp 5862 89
all 5863
imp 5864 89
+ 5838 112
= 17 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5865 5871
imp 5872 89
imp 5873 89
imp 5861 5874
imp 5875 89
imp 5876 89
imp 733 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 1819
imp 5858 5886
imp 5822 5887
all 5888
all 5889
spec 1825 2677 2218
spec 5890 364 5891
spec 5798 2631 5892
spec 5742 1 5893
mp 5562 5894 2218
= 5714 2566
imp 5896 89
all 5897
imp 5898 89
+ 2571 2825
= 17 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 89
imp 2563 5908
imp 5909 89
imp 5910 89
imp 733 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
* 717 2772
* 717 2833
= 5921 1
= 1 2978
subst 5923 2973 4758 4978 4975
* 2593 4232
* 2593 4234
= 5926 1
+ 4232 4232
+ 4234 4234
= 5929 1
+ 51 4854
+ 2721 4234
+ 51 5932
= 5933 216
refl 5931
law 5935
subst 5934 4854 4757 4865 5936
+ 4234 1
= 5938 4856
spec 4892 2675 4893
spec 5939 4232 5940
subst 5930 5931 4758 5937 5941
* 51 4232
+ 5943 5943
* 51 4234
+ 5945 5945
= 5946 1
+ 4232 5943
+ 4234 5945
= 5949 5938
= 5945 1
+ 2485 4940
+ 2485 4942
= 5953 1
+ 51 4940
+ 51 4942
= 5956 216
refl 5955
law 5958
subst 5957 4940 2675 4948 5959
= 5953 4952
refl 5952
law 5962
subst 5961 2485 51 2520 5963
subst 5954 5955 4232 5960 5964
* 51 216
+ 2485 55
= 5966 5967
* 51 8
+ 719 55
= 5969 5970
all 5971
spec 74 51 2218
spec 5972 51 5973
spec 5968 2675 5974
subst 5951 5952 4232 5965 5975
refl 5948
law 5977
subst 5950 5943 4232 5976 5978
+ 1 5945
= 5946 5980
refl 5944
law 5982
subst 5981 5943 4232 5976 5983
subst 5947 5948 5928 5979 5984
spec 4960 4232 4961
subst 5927 5944 5928 5985 5986
subst 5927 5928 4758 5942 5987
* 2593 2772
* 2593 2833
= 5990 4958
refl 5989
law 5992
subst 5991 2772 4232 4300 5993
* 1 2833
= 5921 5995
refl 5920
law 5997
subst 5996 717 2593 2614 5998
subst 5922 5989 5925 5994 5999
subst 5922 5925 4758 5988 6000
subst 5922 4758 2973 5924 6001
subst 5919 5920 2973 6002 2218
mp 5710 5895 6003
mp 2956 6004 2218
subst 2966 2967 2964 5683 6005
mp 2965 2218 6006
intro 6007
gen 6008
mp 2958 2961 6009
intro 6010
dne 6011
mp 2914 2218 6012
intro 6013
gen 6014
mp 2909 2910 6015
intro 6016
dne 6017
mp 2867 2218 6018
intro 6019
gen 6020
mp 2862 2863 6021
intro 6022
dne 6023
mp 2824 2218 6024
intro 6025
gen 6026
mp 2801 2820 6027
intro 6028
dne 6029
mp 2763 2218 6030
intro 6031
gen 6032
mp 2758 2759 6033
intro 6034
dne 6035
mp 2720 2218 6036
intro 6037
gen 6038
mp 2715 2716 6039
intro 6040
dne 6041
mp 2674 2218 6042
intro 6043
gen 6044
mp 2668 2670 6045
intro 6046
dne 6047
intro 6048
intro 6049
intro 6050
intro 6051
gen 6052
gen 6053
gen 6054
gen 6055
intro 6056
gen 6057
mp 2377 2630 6058
mp 2199 2240 6059
intro 6060
* 127 512
s 6062
+ 6063 1
= 6064 968
imp 6065 89
all 6066
imp 6067 89
+ 973 6062
= 17 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6068 6074
imp 6075 89
imp 6076 89
imp 2027 6077
imp 6078 89
imp 6079 89
imp 733 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
* 5 779
s 6089
+ 6090 1
= 6091 743
imp 6092 89
all 6093
imp 6094 89
+ 748 6089
= 127 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 6095 6101
imp 6102 89
imp 325 6103
imp 1759 6104
all 6105
all 6106
imp 6107 1779
imp 6108 89
imp 6109 89
imp 733 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6107 1806
imp 6119 89
imp 6120 89
imp 733 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 104
imp 6118 6130
* 5 2631
s 6132
+ 6133 1
= 6134 743
imp 6135 89
all 6136
imp 6137 89
+ 748 6132
= 127 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6138 6144
imp 6145 89
imp 325 6146
imp 2282 6147
all 6148
all 6149
imp 6150 2329
imp 6151 89
imp 6152 89
imp 733 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6150 2356
imp 6162 89
imp 6163 89
imp 733 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 104
imp 6161 6173
all 6174
s 4508
+ 6176 1
= 6177 743
imp 6178 89
all 6179
imp 6180 89
+ 748 4508
= 127 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6181 6187
imp 6188 89
imp 325 6189
imp 917 6190
all 6191
all 6192
imp 6193 941
imp 6194 89
imp 6195 89
imp 733 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6193 1288
imp 6205 89
imp 6206 89
imp 733 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 104
imp 6204 6216
all 6217
all 6218
spec 2023 112 2218
spec 6219 168 6220
spec 6175 1 6221
spec 6131 2039 6222
mp 2038 6223 2218
imp 1671 6104
all 6225
all 6226
imp 6227 1690
imp 6228 89
imp 6229 89
imp 733 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
* 112 519
s 6239
+ 6240 1
= 6241 1765
imp 6242 89
all 6243
imp 6244 89
+ 1770 6239
= 17 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6245 6251
imp 6252 89
imp 6253 89
imp 6107 6254
imp 6255 89
imp 6256 89
imp 733 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6238 6265
imp 683 6147
all 6267
all 6268
imp 6269 817
imp 6270 89
imp 6271 89
imp 733 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 833 6147
all 6281
all 6282
* 112 690
s 6284
+ 6285 1
= 6286 842
imp 6287 89
all 6288
imp 6289 89
+ 847 6284
= 17 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6290 6296
imp 6297 89
imp 6298 89
imp 6283 6299
imp 6300 89
imp 6301 89
imp 733 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6280 6310
all 6311
spec 1578 112 2218
spec 6312 17 6313
spec 6266 5 6314
mp 2018 6315 2218
mp 6088 6224 6316
intro 6317
intro 6318
gen 6319
gen 6320
gen 6321
gen 6322
mp 2046 6061 6323
intro 6324
imp 2027 1656
imp 6326 89
imp 6327 89
imp 733 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 2038 104
imp 6336 6337
all 6338
all 6339
imp 2022 6340
all 6341
imp 737 1531
all 6343
all 6344
imp 6345 2453
imp 6346 89
imp 6347 89
imp 733 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6345 1234
imp 6357 89
imp 6358 89
imp 733 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 104
imp 6356 6368
all 6369
all 6370
ind 2022
= 17 1
imp 737 1981
all 6374
all 6375
imp 6376 1234
imp 6377 89
imp 6378 89
imp 733 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 1246
spec 1642 17 2218
spec 6388 1 6389
mp 6367 6390 2218
subst 2511 1 51 6391 2515
spec 6388 5 6389
mp 6356 6393 2218
subst 6373 51 1 6392 6394
intro 6395
intro 6396
gen 6397
gen 6398
mp 6371 6372 6399
= 17 3973
imp 6401 89
imp 6238 6402
imp 6403 89
imp 6404 89
all 6405
imp 2086 6147
all 6407
all 6408
imp 6409 2175
imp 6410 89
imp 6411 89
imp 733 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
= 5 2967
imp 6421 89
imp 6420 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6129 6427
imp 6283 1261
imp 6429 89
imp 6430 89
imp 733 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 3338 89
imp 6215 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6439 6445
all 6446
spec 2006 112 2218
spec 6447 17 6448
spec 6428 5 6449
mp 6336 6450 2218
= 17 2967
imp 6452 89
imp 6420 6453
imp 6454 89
imp 6455 89
all 6456
= 169 2631
imp 6458 89
all 6459
imp 6460 89
imp 6461 6190
all 6462
all 6463
* 1755 5
s 6465
= 665 6466
imp 6467 89
all 6468
imp 6469 89
* 1 6466
+ 6471 112
= 17 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6470 6477
imp 6478 89
imp 6479 89
imp 6464 6480
imp 6481 89
imp 6482 89
imp 733 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 6440
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6172 6496
imp 833 6190
all 6498
all 6499
imp 6500 1261
imp 6501 89
imp 6502 89
imp 733 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
* 5 2721
s 6512
+ 6513 1
= 6514 743
imp 6515 89
all 6516
imp 6517 89
+ 748 6512
= 127 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6518 6524
imp 6525 89
imp 325 6526
imp 917 6527
all 6528
all 6529
imp 6530 1288
imp 6531 89
imp 6532 89
imp 733 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 5794 89
imp 6541 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6511 6547
all 6548
spec 2006 127 2218
spec 6549 112 6550
spec 6497 5 6551
mp 6118 6552 2218
= 112 17
* 17 512
= 6555 1
mp 6452 2218 2218
intro 6557
intro 6558
mp 6454 2218 6559
intro 6560
dne 6561
subst 2479 17 2967 6562 2483
= 6555 3337
imp 6409 2148
imp 6565 89
imp 6566 89
imp 733 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
= 1730 6466
imp 6576 89
all 6577
imp 6578 89
+ 6471 364
= 17 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6579 6585
imp 6586 89
imp 6587 89
imp 6464 6588
imp 6589 89
imp 6590 89
imp 733 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6491 6373
imp 6599 6600
= 169 2675
imp 6602 89
all 6603
imp 6604 89
imp 6605 6527
all 6606
all 6607
* 2241 5
s 6609
= 562 6610
imp 6611 89
all 6612
imp 6613 89
* 1 6610
+ 6615 127
= 17 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6614 6621
imp 6622 89
imp 6623 89
imp 6608 6624
imp 6625 89
imp 6626 89
imp 733 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
= 665 6610
imp 6636 89
all 6637
imp 6638 89
+ 6615 112
= 17 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6639 6645
imp 6646 89
imp 6647 89
imp 6608 6648
imp 6649 89
imp 6650 89
imp 733 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 104
imp 6635 6660
all 6661
spec 6662 5 2218
spec 6601 1 6663
= 112 1485
imp 6665 89
imp 6575 6666
mp 6575 2218 2218
intro 6668
intro 6669
mp 6667 2218 6670
intro 6671
dne 6672
mp 6575 6664 6673
mp 6420 2218 2218
intro 6675
intro 6676
mp 6454 2218 6677
intro 6678
dne 6679
mp 6420 6674 6680
refl 1485
law 6682
subst 6564 5 1 6681 6683
subst 6556 2967 17 6563 6684
mp 6665 2218 2218
intro 6686
intro 6687
mp 6667 2218 6688
intro 6689
dne 6690
subst 2474 1485 17 6685 6691
mp 6554 2218 6692
intro 6693
gen 6694
mp 6457 6553 6695
intro 6696
dne 6697
mp 37 2218 6698
intro 6699
gen 6700
mp 6406 6451 6701
intro 6702
dne 6703
intro 6704
intro 6705
gen 6706
gen 6707
intro 6708
gen 6709
mp 6342 6400 6710
gen 6711
mp 2024 6325 6712
intro 6713
imp 6406 89
= 112 2967
imp 6716 89
imp 6420 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
* 563 17
s 6723
= 7 6724
imp 6725 89
all 6726
imp 6727 89
* 1 6724
+ 6729 5
= 112 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6728 6735
imp 6736 89
imp 6737 89
all 6738
= 364 318
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 307 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
all 6749
spec 335 5 2218
spec 6750 1 6751
spec 333 112 6752
= 127 3337
imp 6754 89
imp 6491 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
spec 6758 1 2218
= 127 726
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 724 6766
imp 6767 89
= 512 318
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 307 6773
imp 6774 89
= 512 6096
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6095 6780
imp 6781 89
imp 6775 6782
imp 1671 6783
all 6784
all 6785
= 169 1676
imp 6787 89
all 6788
imp 6789 89
+ 1681 17
= 127 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6790 6796
imp 6797 89
imp 6798 89
imp 6786 6799
imp 6800 89
imp 6801 89
imp 6768 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
spec 6418 17 2218
s 4237
= 718 6809
imp 6810 89
all 6811
imp 6812 89
* 1 6809
+ 6814 51
= 112 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6813 6820
imp 6821 89
* 741 127
s 6823
= 1968 6824
imp 6825 89
all 6826
imp 6827 89
* 1 6824
+ 6829 1966
= 364 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6828 6835
imp 6836 89
imp 803 6837
imp 917 6838
all 6839
all 6840
imp 6841 6738
imp 6842 89
imp 6843 89
imp 6822 6844
imp 6845 89
spec 6805 5 2218
mp 6822 2218 2218
= 665 1755
imp 6849 89
all 6850
imp 6851 89
= 7 384
imp 6853 89
all 6854
imp 6855 89
* 1 384
+ 6857 5
= 512 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6856 6863
imp 6864 89
* 880 364
s 6866
= 6091 6867
imp 6868 89
all 6869
imp 6870 89
* 1 6867
+ 6872 6089
= 512 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6871 6878
imp 6879 89
imp 6865 6880
imp 6852 6881
* 741 512
s 6883
= 6134 6884
imp 6885 89
all 6886
imp 6887 89
* 1 6884
+ 6889 6132
= 519 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6888 6895
imp 6896 89
imp 528 6897
imp 2282 6898
all 6899
spec 6900 5 2218
spec 6882 1 6901
+ 519 1
= 6903 955
imp 6904 89
all 6905
imp 6906 89
= 665 690
imp 6908 89
all 6909
imp 6910 89
= 1147 5
imp 6912 89
all 6913
imp 6914 89
= 665 5
imp 6916 89
all 6917
imp 6918 89
imp 6915 6919
imp 6911 6920
= 562 17
imp 6922 89
all 6923
imp 6924 89
= 562 5
imp 6926 89
all 6927
imp 6928 89
imp 108 6929
imp 6925 6930
all 6931
spec 125 6 2218
spec 6932 512 6933
spec 6921 829 6934
mp 917 6935 2218
spec 102 512 2218
mp 6907 6936 6937
mp 959 6902 6938
mp 803 6939 2218
intro 6940
intro 6941
gen 6942
gen 6943
mp 6841 2218 6944
mp 6737 6945 2218
intro 6946
mp 6843 6848 6947
intro 6948
mp 6846 6847 6949
intro 6950
mp 6807 6808 6951
intro 6952
mp 6420 2218 6953
* 966 17
s 6955
= 1613 6956
imp 6957 89
all 6958
imp 6959 89
* 1 6956
+ 6961 1611
= 112 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6960 6967
imp 6968 89
= 562 6956
imp 6970 89
all 6971
imp 6972 89
+ 6961 127
= 112 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6973 6979
imp 6980 89
* 1763 112
s 6982
= 1730 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 364
= 127 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
= 7 6983
imp 6997 89
all 6998
imp 6999 89
+ 6988 5
= 127 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 7000 7006
imp 7007 89
imp 7008 2474
imp 6996 7009
* 2286 127
s 7011
= 169 7012
imp 7013 89
all 7014
imp 7015 89
* 1 7012
+ 7017 17
= 364 7018
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 7016 7023
imp 7024 89
= 7 7012
imp 7026 89
all 7027
imp 7028 89
+ 7017 5
= 364 7030
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 7029 7035
imp 7036 89
imp 7037 104
imp 7025 7038
all 7039
= 169 384
imp 7041 89
all 7042
imp 7043 89
+ 6857 17
= 512 7045
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 7044 7050
imp 7051 89
imp 6865 104
imp 7052 7053
all 7054
all 7055
= 519 462
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 460 7061
imp 7062 89
= 519 617
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 616 7068
imp 7069 89
imp 7070 104
imp 7063 7071
all 7072
all 7073
all 7074
spec 630 17 2218
spec 7075 5 7076
spec 7056 561 7077
spec 7040 112 7078
spec 7010 2967 7079
mp 6981 7080 2218
= 1730 563
imp 7082 89
all 7083
imp 7084 89
= 2055 829
imp 7086 89
all 7087
imp 7088 89
* 829 112
s 7090
= 7 7091
imp 7092 89
all 7093
imp 7094 89
* 1 7091
+ 7096 5
= 127 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7095 7102
imp 7103 89
= 1518 6983
imp 7105 89
all 7106
imp 7107 89
+ 6988 1516
= 127 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7108 7114
imp 7115 89
imp 7104 7116
imp 7089 7117
imp 959 6838
all 7119
spec 7120 127 2218
spec 7118 1 7121
spec 92 561 2218
mp 7085 7122 7123
mp 6737 7124 2218
mp 6969 7081 7125
mp 6716 6954 7126
intro 7127
mp 6719 6761 7128
intro 7129
mp 6760 2218 7130
intro 7131
gen 7132
mp 6739 6753 7133
intro 7134
dne 7135
intro 7136
mp 1260 2218 2218
intro 7138
intro 7139
mp 1955 2218 7140
intro 7141
dne 7142
mp 1260 7137 7143
intro 7144
mp 1548 2218 2218
intro 7146
intro 7147
mp 1955 2218 7148
intro 7149
dne 7150
mp 1548 7145 7151
intro 7152
mp 1956 2218 2218
intro 7154
intro 7155
mp 1958 2218 7156
intro 7157
dne 7158
mp 1956 7153 7159
intro 7160
mp 733 2218 2218
intro 7162
intro 7163
mp 1958 2218 7164
intro 7165
dne 7166
mp 733 7161 7167
intro 7168
mp 1959 7169 2218
mp 6722 2218 7170
intro 7171
gen 7172
mp 1961 2218 7173
intro 7174
dne 7175
mp 6715 2218 7176
intro 7177
gen 7178
mp 1964 2218 7179
intro 7180
dne 7181
intro 7182
gen 7183
gen 7184
gen 7185
mp 2007 6714 7186
intro 7187
= 1551 1765
imp 7189 89
all 7190
imp 7191 89
+ 1770 1549
= 17 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7192 7198
imp 7199 89
imp 7200 89
imp 1897 7201
imp 7202 89
imp 7203 89
imp 733 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 2285 2356
imp 7213 89
imp 7214 89
imp 733 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 6373
imp 2313 7224
= 169 2729
imp 7226 89
all 7227
imp 7228 89
imp 7229 1419
all 7230
all 7231
s 1755
* 7233 5
s 7234
= 562 7235
imp 7236 89
all 7237
imp 7238 89
* 1 7235
+ 7240 127
= 17 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7239 7246
imp 7247 89
imp 7248 89
imp 7232 7249
imp 7250 89
imp 7251 89
imp 733 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
= 665 7235
imp 7261 89
all 7262
imp 7263 89
+ 7240 112
= 17 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 7264 7270
imp 7271 89
imp 7272 89
imp 7232 7273
imp 7274 89
imp 7275 89
imp 733 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 104
imp 7260 7285
all 7286
spec 1882 283 2218
spec 7287 5 7288
spec 7225 1818 7289
mp 1908 7290 2218
= 2055 2091
imp 7292 89
all 7293
imp 7294 89
+ 2096 512
= 17 7296
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 7295 7301
imp 7302 89
imp 7303 89
imp 2089 7304
imp 7305 89
imp 7306 89
imp 733 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
= 169 2685
imp 7316 89
all 7317
imp 7318 89
imp 7319 757
all 7320
all 7321
s 1379
* 7323 5
s 7324
= 665 7325
imp 7326 89
all 7327
imp 7328 89
* 1 7325
+ 7330 112
= 17 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7329 7336
imp 7337 89
imp 7338 89
imp 7322 7339
imp 7340 89
imp 7341 89
imp 733 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
* 112 512
s 7351
+ 7352 1
= 7353 2288
imp 7354 89
all 7355
imp 7356 89
+ 2293 7351
= 17 7358
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 7357 7363
imp 7364 89
imp 7365 89
imp 2285 7366
imp 7367 89
imp 7368 89
imp 733 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7350 7377
imp 7315 7378
imp 6461 1419
all 7380
all 7381
= 562 6466
imp 7383 89
all 7384
imp 7385 89
+ 6471 127
= 17 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7386 7392
imp 7393 89
imp 7394 89
imp 7382 7395
imp 7396 89
imp 7397 89
imp 733 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
= 169 2959
imp 7407 89
all 7408
imp 7409 89
imp 7410 757
all 7411
all 7412
s 1910
* 7414 5
s 7415
= 665 7416
imp 7417 89
all 7418
imp 7419 89
* 1 7416
+ 7421 112
= 17 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7420 7427
imp 7428 89
imp 7429 89
imp 7413 7430
imp 7431 89
imp 7432 89
imp 733 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
= 965 7235
imp 7442 89
all 7443
imp 7444 89
+ 7240 963
= 17 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7445 7451
imp 7452 89
imp 7453 89
imp 7232 7454
imp 7455 89
imp 7456 89
imp 733 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7441 7465
imp 7406 7466
all 7467
spec 1465 112 2218
spec 7468 17 7469
spec 7379 1 7470
mp 1894 7471 2218
mp 1947 7472 2218
mp 7212 7291 7473
intro 7474
intro 7475
intro 7476
gen 7477
gen 7478
gen 7479
gen 7480
mp 1954 7188 7481
intro 7482
imp 1450 1193
imp 7484 89
imp 7485 89
imp 733 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 104
imp 1843 7495
all 7496
all 7497
imp 1882 7498
all 7499
imp 1422 2453
imp 7501 89
imp 7502 89
imp 733 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 1608 104
imp 7511 7512
all 7513
all 7514
ind 1882
spec 1609 1 2218
mp 1608 7517 2218
subst 2511 1 51 7518 2515
spec 1609 5 2218
mp 7511 7520 2218
subst 6373 51 1 7519 7521
intro 7522
intro 7523
gen 7524
gen 7525
mp 7515 7516 7526
imp 1947 89
all 7528
* 717 17
s 7530
spec 873 7531 2218
imp 2089 2175
imp 7533 89
imp 7534 89
imp 733 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
= 112 59
imp 7544 89
imp 7543 7545
imp 7546 89
imp 7547 89
all 7548
= 1730 1765
imp 7550 89
all 7551
imp 7552 89
+ 1770 364
= 17 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7553 7559
imp 7560 89
imp 7561 89
imp 1897 7562
imp 7563 89
imp 7564 89
imp 733 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
= 2055 2288
imp 7574 89
all 7575
imp 7576 89
+ 2293 512
= 17 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 7577 7583
imp 7584 89
imp 7585 89
imp 2285 7586
imp 7587 89
imp 7588 89
imp 733 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7382 6480
imp 7598 89
imp 7599 89
imp 733 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
= 127 59
imp 7609 89
imp 7608 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7350 7615
imp 7597 7616
imp 6605 1419
all 7618
all 7619
imp 7620 6648
imp 7621 89
imp 7622 89
imp 733 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 1703
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7441 7636
imp 7260 7637
all 7638
spec 1866 112 2218
spec 7639 17 7640
spec 7617 1 7641
mp 7573 7642 2218
mp 1947 7643 2218
= 112 70
imp 7645 89
imp 7608 7646
imp 7647 89
imp 7648 89
all 7649
= 562 7325
imp 7651 89
all 7652
imp 7653 89
+ 7330 127
= 17 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7654 7660
imp 7661 89
imp 7662 89
imp 7322 7663
imp 7664 89
imp 7665 89
imp 733 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
= 2055 7235
imp 7675 89
all 7676
imp 7677 89
+ 7240 512
= 17 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7678 7684
imp 7685 89
imp 7686 89
imp 7232 7687
imp 7688 89
imp 7689 89
imp 733 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7631 7610
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7441 7703
imp 7698 7704
= 169 2772
imp 7706 89
all 7707
imp 7708 89
imp 7709 1419
all 7710
all 7711
s 2241
* 7713 5
s 7714
= 562 7715
imp 7716 89
all 7717
imp 7718 89
* 1 7715
+ 7720 127
= 17 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7719 7726
imp 7727 89
imp 7728 89
imp 7712 7729
imp 7730 89
imp 7731 89
imp 733 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 2681 757
all 7741
all 7742
imp 7743 2702
imp 7744 89
imp 7745 89
imp 733 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 2756 1703
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7754 7759
imp 7740 7760
all 7761
spec 1866 127 2218
spec 7762 17 7763
spec 7705 5 7764
mp 2313 7765 2218
mp 7674 7766 2218
= 127 112
= 364 1
= 348 1
= 1 127
mp 7645 2218 2218
intro 7772
intro 7773
mp 7647 2218 7774
intro 7775
dne 7776
refl 112
law 7778
subst 7771 112 70 7777 7779
= 348 238
= 1730 6610
imp 7782 89
all 7783
imp 7784 89
+ 6615 364
= 17 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7785 7791
imp 7792 89
imp 7793 89
imp 7620 7794
imp 7795 89
imp 7796 89
imp 733 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7631 6373
imp 7805 7806
= 562 2731
imp 7808 89
all 7809
imp 7810 89
+ 2736 127
= 17 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 7811 7817
imp 7818 89
imp 7819 89
imp 2728 7820
imp 7821 89
imp 7822 89
imp 733 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 2756 104
imp 7831 7832
all 7833
spec 7834 5 2218
spec 7807 1 7835
= 127 69
imp 7837 89
imp 7406 7838
mp 7406 2218 2218
intro 7840
intro 7841
mp 7839 2218 7842
intro 7843
dne 7844
mp 7406 7836 7845
mp 7608 2218 2218
intro 7847
intro 7848
mp 7647 2218 7849
intro 7850
dne 7851
mp 7608 7846 7852
refl 69
law 7854
subst 7781 5 1 7853 7855
subst 7770 70 112 7780 7856
mp 7837 2218 2218
intro 7858
intro 7859
mp 7839 2218 7860
intro 7861
dne 7862
subst 7769 69 112 7857 7863
mp 7768 2218 7864
intro 7865
gen 7866
mp 7650 7767 7867
intro 7868
dne 7869
mp 6554 2218 7870
intro 7871
gen 7872
mp 7549 7644 7873
intro 7874
dne 7875
mp 37 2218 7876
intro 7877
gen 7878
mp 7529 7532 7879
intro 7880
dne 7881
intro 7882
intro 7883
gen 7884
gen 7885
intro 7886
gen 7887
mp 7500 7527 7888
mp 1883 7483 7889
intro 7890
imp 7543 7646
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
= 127 238
imp 7897 89
imp 7608 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
* 829 17
s 7904
= 7 7905
imp 7906 89
all 7907
imp 7908 89
* 1 7905
+ 7910 5
= 112 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 7909 7916
imp 7917 89
imp 7918 89
all 7919
spec 333 127 6752
= 364 3957
imp 7922 89
imp 7631 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
spec 7926 1 2218
= 519 888
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 886 7934
imp 7935 89
imp 1416 7936
all 7937
imp 6775 7938
imp 2086 7939
all 7940
all 7941
= 169 2091
imp 7943 89
all 7944
imp 7945 89
+ 2096 17
= 127 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7946 7952
imp 7953 89
imp 7954 89
imp 7942 7955
imp 7956 89
imp 7957 89
imp 6768 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
spec 7606 17 2218
= 879 6867
imp 7965 89
all 7966
imp 7967 89
+ 6872 877
= 512 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7968 7974
imp 7975 89
imp 1416 7976
all 7977
imp 803 7978
imp 1671 7979
all 7980
all 7981
imp 7982 7919
imp 7983 89
imp 7984 89
imp 6822 7985
imp 7986 89
spec 7961 5 2218
= 665 2241
imp 7989 89
all 7990
imp 7991 89
* 840 512
s 7993
= 879 7994
imp 7995 89
all 7996
imp 7997 89
* 1 7994
+ 7999 877
= 519 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7998 8005
imp 8006 89
imp 1947 8007
all 8008
imp 6865 8009
imp 7992 8010
* 880 519
s 8012
= 879 8013
imp 8014 89
all 8015
imp 8016 89
* 1 8013
+ 8018 877
= 690 8019
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 8017 8024
imp 8025 89
imp 1416 8026
all 8027
imp 528 8028
imp 7229 8029
all 8030
spec 8031 5 2218
spec 8011 1 8032
= 1147 1755
imp 8034 89
all 8035
imp 8036 89
= 665 779
imp 8038 89
all 8039
imp 8040 89
= 1095 5
imp 8042 89
all 8043
imp 8044 89
imp 8045 6919
imp 8041 8046
spec 6932 519 6933
spec 8047 955 8048
mp 1671 8049 2218
spec 102 519 2218
mp 8037 8050 8051
mp 1759 8033 8052
mp 803 8053 2218
intro 8054
intro 8055
gen 8056
gen 8057
mp 7982 2218 8058
mp 7918 8059 2218
intro 8060
mp 7984 6848 8061
intro 8062
mp 7987 7988 8063
intro 8064
mp 7963 7964 8065
intro 8066
mp 7608 2218 8067
s 3960
+ 8069 1
* 1763 17
s 8071
= 8070 8072
imp 8073 89
all 8074
imp 8075 89
* 1 8072
+ 8077 3960
= 112 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8076 8083
imp 8084 89
= 1730 8072
imp 8086 89
all 8087
imp 8088 89
+ 8077 364
= 112 8090
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 8089 8095
imp 8096 89
* 2286 112
s 8098
= 2055 8099
imp 8100 89
all 8101
imp 8102 89
* 1 8099
+ 8104 512
= 127 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8103 8110
imp 8111 89
= 7 8099
imp 8113 89
all 8114
imp 8115 89
+ 8104 5
= 127 8117
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 8116 8122
imp 8123 89
imp 8124 7769
imp 8112 8125
* 7233 127
s 8127
= 169 8128
imp 8129 89
all 8130
imp 8131 89
* 1 8128
+ 8133 17
= 364 8134
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 8132 8139
imp 8140 89
= 7 8128
imp 8142 89
all 8143
imp 8144 89
+ 8133 5
= 364 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8145 8151
imp 8152 89
imp 8153 104
imp 8141 8154
all 8155
spec 7056 563 7077
spec 8156 127 8157
spec 8126 238 8158
mp 8097 8159 2218
= 2055 7416
imp 8161 89
all 8162
imp 8163 89
+ 7421 512
= 17 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8164 8170
imp 8171 89
imp 8172 89
imp 7413 8173
imp 8174 89
imp 8175 89
imp 733 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
= 879 8099
imp 8185 89
all 8186
imp 8187 89
+ 8104 877
= 127 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8188 8194
imp 8195 89
imp 7754 8196
= 2564 955
imp 8198 89
all 8199
imp 8200 89
* 955 112
s 8202
= 7 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 5
= 127 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
= 169 2977
imp 8217 89
all 8218
imp 8219 89
imp 8220 757
all 8221
all 8222
* 2960 5
s 8224
= 665 8225
imp 8226 89
all 8227
imp 8228 89
* 1 8225
+ 8230 112
= 17 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8229 8236
imp 8237 89
imp 8238 89
imp 8223 8239
imp 8240 89
imp 8241 89
imp 733 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
= 879 8128
imp 8251 89
all 8252
imp 8253 89
+ 8133 877
= 364 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 8254 8260
imp 8261 89
imp 8250 8262
all 8263
imp 8216 8264
imp 8201 8265
imp 1759 7979
all 8267
spec 8268 364 2218
spec 8266 1 8269
spec 92 563 2218
mp 7089 8270 8271
mp 7918 8272 2218
spec 8197 112 8273
mp 8184 8274 2218
mp 8085 8160 8275
mp 7897 8068 8276
intro 8277
mp 7900 7929 8278
intro 8279
mp 7928 2218 8280
intro 8281
gen 8282
mp 7920 7921 8283
intro 8284
dne 8285
intro 8286
mp 1655 2218 2218
intro 8288
intro 8289
mp 1833 2218 8290
intro 8291
dne 8292
mp 1655 8287 8293
intro 8294
mp 1450 2218 2218
intro 8296
intro 8297
mp 1833 2218 8298
intro 8299
dne 8300
mp 1450 8295 8301
intro 8302
mp 1834 2218 2218
intro 8304
intro 8305
mp 1836 2218 8306
intro 8307
dne 8308
mp 1834 8303 8309
intro 8310
mp 1836 2218 7164
intro 8312
dne 8313
mp 733 8311 8314
intro 8315
mp 1837 8316 2218
mp 7903 2218 8317
intro 8318
gen 8319
mp 1839 2218 8320
intro 8321
dne 8322
mp 7896 2218 8323
intro 8324
gen 8325
mp 1842 2218 8326
intro 8327
dne 8328
intro 8329
intro 8330
gen 8331
gen 8332
gen 8333
mp 1867 7891 8334
intro 8335
* 563 127
s 8337
+ 8338 1
= 8339 968
imp 8340 89
all 8341
imp 8342 89
+ 973 8337
= 17 8344
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
imp 8343 8349
imp 8350 89
imp 8351 89
imp 1180 8352
imp 8353 89
imp 8354 89
imp 733 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 1793 1779
imp 8364 89
imp 8365 89
imp 733 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 1817 104
imp 8374 8375
imp 2343 2329
imp 8377 89
imp 8378 89
imp 733 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 2367 104
imp 8387 8388
all 8389
spec 1325 168 2218
spec 8390 1 8391
spec 8376 738 8392
mp 1204 8393 2218
imp 1671 757
all 8395
all 8396
imp 8397 1690
imp 8398 89
imp 8399 89
imp 733 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
+ 7091 1
= 8409 1765
imp 8410 89
all 8411
imp 8412 89
+ 1770 7090
= 17 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 8413 8419
imp 8420 89
imp 8421 89
imp 1793 8422
imp 8423 89
imp 8424 89
imp 733 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8408 8433
spec 869 17 2218
spec 8434 5 8435
mp 1321 8436 2218
mp 8363 8394 8437
intro 8438
intro 8439
gen 8440
gen 8441
gen 8442
mp 1832 8336 8443
intro 8444
imp 1762 7201
imp 8446 89
imp 8447 89
imp 733 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 2282 1207
all 8457
all 8458
imp 8459 2302
imp 8460 89
imp 8461 89
imp 733 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8459 2356
imp 8471 89
imp 8472 89
imp 733 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 6373
imp 8470 8482
imp 7229 1207
all 8484
all 8485
imp 8486 7249
imp 8487 89
imp 8488 89
imp 733 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8486 7273
imp 8498 89
imp 8499 89
imp 733 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 104
imp 8497 8509
all 8510
spec 1728 283 2218
spec 8511 5 8512
spec 8483 1818 8513
mp 1790 8514 2218
imp 2086 1207
all 8516
all 8517
imp 8518 7304
imp 8519 89
imp 8520 89
imp 733 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8459 7366
imp 8530 89
imp 8531 89
imp 733 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 2367 8540
imp 8529 8541
imp 6461 1207
all 8543
all 8544
imp 8545 7395
imp 8546 89
imp 8547 89
imp 733 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 7229 757
all 8557
all 8558
imp 8559 7273
imp 8560 89
imp 8561 89
imp 733 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8486 7454
imp 8571 89
imp 8572 89
imp 733 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8570 8581
imp 8556 8582
all 8583
spec 1358 112 2218
spec 8584 17 8585
spec 8542 1 8586
mp 1754 8587 2218
mp 1817 8588 2218
mp 8456 8515 8589
intro 8590
intro 8591
intro 8592
gen 8593
gen 8594
gen 8595
gen 8596
mp 1826 8445 8597
intro 8598
imp 1343 1193
imp 8600 89
imp 8601 89
imp 733 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 104
imp 1667 8611
all 8612
all 8613
imp 1728 8614
all 8615
imp 1210 2453
imp 8617 89
imp 8618 89
imp 733 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 1595 104
imp 8627 8628
all 8629
all 8630
ind 1728
spec 1596 1 2218
mp 1595 8633 2218
subst 2511 1 51 8634 2515
spec 1596 5 2218
mp 8627 8636 2218
subst 6373 51 1 8635 8637
intro 8638
intro 8639
gen 8640
gen 8641
mp 8631 8632 8642
imp 1817 89
all 8644
spec 873 168 2218
imp 8518 2175
imp 8647 89
imp 8648 89
imp 733 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 7545
imp 8658 89
imp 8659 89
all 8660
imp 1762 7562
imp 8662 89
imp 8663 89
imp 733 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8459 7586
imp 8673 89
imp 8674 89
imp 733 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8545 6480
imp 8684 89
imp 8685 89
imp 733 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 7610
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 2367 8699
imp 8683 8700
imp 6605 1207
all 8702
all 8703
imp 8704 6648
imp 8705 89
imp 8706 89
imp 733 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8715 1703
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8570 8720
imp 8497 8721
all 8722
spec 1712 112 2218
spec 8723 17 8724
spec 8701 1 8725
mp 8672 8726 2218
mp 1817 8727 2218
imp 8694 7646
imp 8729 89
imp 8730 89
all 8731
imp 8486 7687
imp 8733 89
imp 8734 89
imp 733 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8715 7610
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8570 8748
imp 8743 8749
imp 7709 1207
all 8751
all 8752
imp 8753 7729
imp 8754 89
imp 8755 89
imp 733 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 7709 757
all 8765
all 8766
= 665 7715
imp 8768 89
all 8769
imp 8770 89
+ 7720 112
= 17 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8771 8777
imp 8778 89
imp 8779 89
imp 8767 8780
imp 8781 89
imp 8782 89
imp 733 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 2725 1207
all 8792
all 8793
imp 8794 2745
imp 8795 89
imp 8796 89
imp 733 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 8805 1703
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8791 8810
imp 8764 8811
all 8812
spec 1712 127 2218
spec 8813 17 8814
spec 8750 5 8815
mp 8470 8816 2218
mp 8387 8817 2218
mp 8729 2218 7774
intro 8819
dne 8820
subst 7771 112 70 8821 7779
imp 8704 7794
imp 8823 89
imp 8824 89
imp 733 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8715 6373
imp 8833 8834
imp 8794 7820
imp 8836 89
imp 8837 89
imp 733 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8805 104
imp 8846 8847
all 8848
spec 8849 5 2218
spec 8835 1 8850
imp 8556 7838
mp 8556 2218 2218
intro 8853
intro 8854
mp 8852 2218 8855
intro 8856
dne 8857
mp 8556 8851 8858
mp 8694 2218 2218
intro 8860
intro 8861
mp 8729 2218 8862
intro 8863
dne 8864
mp 8694 8859 8865
subst 7781 5 1 8866 7855
subst 7770 70 112 8822 8867
mp 8852 2218 7860
intro 8869
dne 8870
subst 7769 69 112 8868 8871
mp 7768 2218 8872
intro 8873
gen 8874
mp 8732 8818 8875
intro 8876
dne 8877
mp 6554 2218 8878
intro 8879
gen 8880
mp 8661 8728 8881
intro 8882
dne 8883
mp 37 2218 8884
intro 8885
gen 8886
mp 8645 8646 8887
intro 8888
dne 8889
intro 8890
intro 8891
gen 8892
gen 8893
intro 8894
gen 8895
mp 8616 8643 8896
mp 1729 8599 8897
intro 8898
imp 8657 7646
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8694 7898
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8715 7923
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
spec 8912 1 2218
imp 1204 7936
all 8916
imp 6775 8917
imp 2086 8918
all 8919
all 8920
imp 8921 7955
imp 8922 89
imp 8923 89
imp 6768 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
spec 8692 17 2218
imp 1204 7976
all 8931
imp 803 8932
imp 1671 8933
all 8934
all 8935
imp 8936 7919
imp 8937 89
imp 8938 89
imp 6822 8939
imp 8940 89
spec 8927 5 2218
imp 1817 8007
all 8943
imp 6865 8944
imp 7992 8945
imp 1204 8026
all 8947
imp 528 8948
imp 7229 8949
all 8950
spec 8951 5 2218
spec 8946 1 8952
mp 1759 8953 8052
mp 803 8954 2218
intro 8955
intro 8956
gen 8957
gen 8958
mp 8936 2218 8959
mp 7918 8960 2218
intro 8961
mp 8938 6848 8962
intro 8963
mp 8941 8942 8964
intro 8965
mp 8929 8930 8966
intro 8967
mp 8694 2218 8968
imp 8559 7687
imp 8970 89
imp 8971 89
imp 733 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8791 8196
= 169 2833
imp 8982 89
all 8983
imp 8984 89
imp 8985 757
all 8986
all 8987
s 2729
* 8989 5
s 8990
= 665 8991
imp 8992 89
all 8993
imp 8994 89
* 1 8991
+ 8996 112
= 17 8997
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 8995 9002
imp 9003 89
imp 9004 89
imp 8988 9005
imp 9006 89
imp 9007 89
imp 733 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 8262
all 9017
imp 8216 9018
imp 8201 9019
imp 1759 8933
all 9021
spec 9022 364 2218
spec 9020 1 9023
mp 7089 9024 8271
mp 7918 9025 2218
spec 8981 112 9026
mp 8980 9027 2218
mp 8085 8160 9028
mp 7897 8969 9029
intro 9030
mp 8906 8915 9031
intro 9032
mp 8914 2218 9033
intro 9034
gen 9035
mp 7920 7921 9036
intro 9037
dne 9038
intro 9039
mp 1657 2218 8290
intro 9041
dne 9042
mp 1655 9040 9043
intro 9044
mp 1343 2218 2218
intro 9046
intro 9047
mp 1657 2218 9048
intro 9049
dne 9050
mp 1343 9045 9051
intro 9052
mp 1658 2218 2218
intro 9054
intro 9055
mp 1660 2218 9056
intro 9057
dne 9058
mp 1658 9053 9059
intro 9060
mp 1660 2218 7164
intro 9062
dne 9063
mp 733 9061 9064
intro 9065
mp 1661 9066 2218
mp 8909 2218 9067
intro 9068
gen 9069
mp 1663 2218 9070
intro 9071
dne 9072
mp 8904 2218 9073
intro 9074
gen 9075
mp 1666 2218 9076
intro 9077
dne 9078
intro 9079
intro 9080
gen 9081
gen 9082
gen 9083
mp 1713 8899 9084
intro 9085
= 5 51
= 17 51
= 562 6809
imp 9089 89
all 9090
imp 9091 89
+ 6814 127
= 112 9093
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 9092 9098
imp 9099 89
= 7 6809
imp 9101 89
all 9102
imp 9103 89
+ 6814 5
= 112 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 9104 9110
imp 9111 89
= 112 1
imp 9112 9113
imp 9100 9114
s 4240
= 169 9116
imp 9117 89
all 9118
imp 9119 89
* 1 9116
+ 9121 17
= 127 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 9120 9127
imp 9128 89
= 7 9116
imp 9130 89
all 9131
imp 9132 89
+ 9121 5
= 127 9134
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 9133 9139
imp 9140 89
imp 9141 104
imp 9129 9142
all 9143
= 512 462
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 460 9149
imp 9150 89
= 512 617
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 616 9156
imp 9157 89
imp 9158 104
imp 9151 9159
all 9160
all 9161
all 9162
spec 630 5 2218
spec 9163 1 9164
spec 628 0 9165
spec 9144 17 9166
spec 9115 51 9167
mp 1233 9168 2218
mp 733 9169 2218
intro 9170
mp 1233 2218 2218
intro 9172
intro 9173
mp 1630 2218 9174
intro 9175
dne 9176
mp 1233 9171 9177
intro 9178
mp 1629 2218 2218
intro 9180
intro 9181
mp 1630 2218 9182
intro 9183
dne 9184
mp 1629 9179 9185
intro 9186
mp 1631 2218 2218
intro 9188
intro 9189
mp 1633 2218 9190
intro 9191
dne 9192
mp 1631 9187 9193
intro 9194
mp 1633 2218 7164
intro 9196
dne 9197
mp 733 9195 9198
intro 9199
mp 1634 9200 2218
mp 9088 2218 9201
intro 9202
gen 9203
mp 1636 2218 9204
intro 9205
dne 9206
mp 9087 2218 9207
intro 9208
gen 9209
mp 1639 2218 9210
intro 9211
dne 9212
intro 9213
gen 9214
gen 9215
mp 1643 9086 9216
intro 9217
mp 1598 2218 9174
intro 9219
dne 9220
mp 1233 9171 9221
intro 9222
mp 1422 2218 2218
intro 9224
intro 9225
mp 1598 2218 9226
intro 9227
dne 9228
mp 1422 9223 9229
intro 9230
mp 1599 2218 2218
intro 9232
intro 9233
mp 1601 2218 9234
intro 9235
dne 9236
mp 1599 9231 9237
intro 9238
mp 1601 2218 7164
intro 9240
dne 9241
mp 733 9239 9242
intro 9243
mp 1602 9244 2218
mp 9088 2218 9245
intro 9246
gen 9247
mp 1604 2218 9248
intro 9249
dne 9250
mp 9087 2218 9251
intro 9252
gen 9253
mp 1607 2218 9254
intro 9255
dne 9256
intro 9257
gen 9258
mp 1610 9218 9259
intro 9260
mp 1585 2218 9174
intro 9262
dne 9263
mp 1233 9171 9264
intro 9265
mp 1210 2218 2218
intro 9267
intro 9268
mp 1585 2218 9269
intro 9270
dne 9271
mp 1210 9266 9272
intro 9273
mp 1586 2218 2218
intro 9275
intro 9276
mp 1588 2218 9277
intro 9278
dne 9279
mp 1586 9274 9280
intro 9281
mp 1588 2218 7164
intro 9283
dne 9284
mp 733 9282 9285
intro 9286
mp 1589 9287 2218
mp 9088 2218 9288
intro 9289
gen 9290
mp 1591 2218 9291
intro 9292
dne 9293
mp 9087 2218 9294
intro 9295
gen 9296
mp 1594 2218 9297
intro 9298
dne 9299
intro 9300
gen 9301
mp 1597 9261 9302
intro 9303
imp 1965 89
all 9305
imp 9306 89
imp 1582 9307
all 9308
imp 1640 89
all 9310
imp 9311 89
ind 1582
spec 9310 51 2218
spec 1514 1 2218
mp 1514 9314 9315
intro 9316
mp 9312 9313 9317
imp 2038 89
all 9319
imp 9320 89
spec 9319 1818 2218
= 7353 968
imp 9323 89
all 9324
imp 9325 89
+ 973 7351
= 17 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9326 9332
imp 9333 89
imp 9334 89
imp 2027 9335
imp 9336 89
imp 9337 89
imp 733 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 1995 9346
imp 683 6104
all 9348
all 9349
imp 9350 817
imp 9351 89
imp 9352 89
imp 733 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 833 6104
all 9362
all 9363
= 6241 842
imp 9365 89
all 9366
imp 9367 89
+ 847 6239
= 17 9369
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
imp 9368 9374
imp 9375 89
imp 9376 89
imp 9364 9377
imp 9378 89
imp 9379 89
imp 733 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9361 9388
all 9389
spec 1578 17 2218
spec 9390 5 9391
spec 9347 1 9392
mp 1545 9393 2218
mp 1575 9322 9394
intro 9395
mp 9321 2218 9396
intro 9397
gen 9398
mp 1581 2218 9399
intro 9400
dne 9401
intro 9402
gen 9403
mp 9309 9318 9404
gen 9405
mp 1584 9304 9406
intro 9407
* 364 519
s 9409
+ 9410 1
= 9411 1765
imp 9412 89
all 9413
imp 9414 89
+ 1770 9409
= 17 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9415 9421
imp 9422 89
imp 9423 89
imp 6107 9424
imp 9425 89
imp 9426 89
imp 733 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
= 7 381
imp 9436 89
all 9437
imp 9438 89
* 1 381
+ 9440 5
= 512 9441
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 9439 9446
imp 9447 89
imp 9448 325
imp 1759 9449
all 9450
all 9451
imp 9452 89
imp 9423 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 528 325
imp 2282 9461
all 9462
all 9463
imp 9464 89
imp 2355 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
= 779 692
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
imp 689 9478
imp 9479 89
imp 9480 325
imp 683 9481
all 9482
all 9483
imp 9484 89
imp 679 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
all 9493
all 9494
spec 715 5 2218
spec 9495 1 9496
spec 713 283 9497
spec 9473 4006 9498
* 512 690
s 9500
+ 9501 1
= 9502 2288
imp 9503 89
all 9504
imp 9505 89
+ 2293 9500
= 17 9507
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
imp 9506 9512
imp 9513 89
imp 9514 89
imp 6150 9515
imp 9516 89
imp 9517 89
imp 733 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 7229 6190
all 9527
all 9528
* 519 779
s 9530
+ 9531 1
= 9532 7235
imp 9533 89
all 9534
imp 9535 89
+ 7240 9530
= 17 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 9536 9542
imp 9543 89
imp 9544 89
imp 9529 9545
imp 9546 89
imp 9547 89
imp 733 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
= 112 726
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 724 9561
imp 9562 89
= 364 6139
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 6138 9568
imp 9569 89
imp 6746 9570
imp 2282 9571
all 9572
all 9573
= 112 9507
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
imp 9506 9579
imp 9580 89
imp 9581 89
imp 9574 9582
imp 9583 89
imp 9584 89
imp 9563 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
spec 9554 5 2218
spec 9588 1 2218
= 718 9116
imp 9593 89
all 9594
imp 9595 89
+ 9121 51
= 127 9597
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9596 9602
imp 9603 89
= 216 829
imp 9605 89
all 9606
imp 9607 89
= 216 955
imp 9609 89
all 9610
imp 9611 89
* 51 127
s 9613
= 7 9614
imp 9615 89
all 9616
imp 9617 89
* 1 9614
+ 9619 5
= 364 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9618 9625
imp 9626 89
imp 9627 9112
imp 9612 9628
spec 9451 0 2218
spec 9629 51 9630
spec 220 364 2218
mp 9608 9631 9632
mp 9604 9633 2218
mp 733 2218 9634
= 5 519
imp 9636 89
* 741 364
s 9638
= 6091 9639
imp 9640 89
all 9641
imp 9642 89
* 1 9639
+ 9644 6089
= 512 9645
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 9643 9650
imp 9651 89
+ 741 1
= 9653 1755
imp 9654 89
all 9655
imp 9656 89
+ 880 1
= 9658 2241
imp 9659 89
all 9660
imp 9661 89
* 880 512
s 9663
= 7 9664
imp 9665 89
all 9666
imp 9667 89
* 1 9664
+ 9669 5
= 519 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9668 9675
imp 9676 89
= 7 882
imp 9678 89
all 9679
imp 9680 89
+ 887 5
= 364 9682
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 9681 9687
imp 9688 89
imp 9677 9689
imp 9662 9690
imp 699 9448
imp 7229 9692
all 9693
spec 9694 6 2218
spec 9691 5609 9695
= 9658 6
imp 9697 89
all 9698
imp 9699 89
imp 6919 9700
spec 175 6 2218
spec 9701 519 9702
mp 1671 9703 2218
mp 9657 9696 9704
* 283 512
s 9706
= 7 9707
imp 9708 89
all 9709
imp 9710 89
* 1 9707
+ 9712 5
= 519 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9711 9718
imp 9719 89
= 6134 9664
imp 9721 89
all 9722
imp 9723 89
+ 9669 6132
= 519 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9724 9730
imp 9731 89
imp 9720 9732
imp 8041 9733
* 741 519
s 9735
= 6177 9736
imp 9737 89
all 9738
imp 9739 89
* 1 9736
+ 9741 4508
= 690 9742
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 9740 9747
imp 9748 89
imp 699 9749
imp 6461 9750
all 9751
spec 9752 5 2218
spec 9734 1 9753
mp 1671 9754 2218
all 9694
imp 7709 789
all 9757
all 9758
imp 624 9720
imp 7992 9760
imp 9759 9761
* 168 779
s 9763
= 7 9764
imp 9765 89
all 9766
imp 9767 89
* 1 9764
+ 9769 5
= 2631 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9768 9775
imp 9776 89
imp 9777 699
imp 8985 9778
all 9779
all 9780
imp 9448 699
imp 7229 9782
imp 9781 9783
all 9784
* 168 2631
s 9786
= 7 9787
imp 9788 89
all 9789
imp 9790 89
* 1 9787
+ 9792 5
= 2675 9793
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 9791 9798
imp 9799 89
imp 9800 788
imp 511 9801
all 9802
all 9803
imp 528 788
imp 796 9805
imp 9804 9806
all 9807
all 9808
* 168 2675
s 9810
= 7 9811
imp 9812 89
all 9813
imp 9814 89
* 1 9811
+ 9816 5
= 2721 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 9815 9822
imp 9823 89
= 2631 521
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 518 9829
imp 9830 89
imp 9824 9831
imp 511 9832
all 9833
all 9834
= 690 643
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 641 9840
imp 9841 89
imp 9842 9777
imp 796 9843
imp 9835 9844
all 9845
all 9846
all 9847
* 168 2721
s 9849
= 7 9850
imp 9851 89
all 9852
imp 9853 89
* 1 9850
+ 9855 5
= 2764 9856
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 9854 9861
imp 9862 89
imp 9863 528
imp 511 9864
all 9865
all 9866
imp 803 9800
imp 796 9868
imp 9867 9869
all 9870
all 9871
all 9872
all 9873
= 2825 781
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 778 9879
imp 9880 89
imp 9881 528
imp 511 9882
all 9883
all 9884
= 2721 521
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
imp 518 9890
imp 9891 89
imp 803 9892
imp 796 9893
imp 9885 9894
all 9895
all 9896
all 9897
all 9898
all 9899
spec 812 364 2218
spec 9900 127 9901
spec 9874 112 9902
spec 9848 17 9903
spec 9809 955 9904
spec 9785 5 9905
spec 9762 1 9906
mp 9756 9907 2218
mp 1759 9908 2218
mp 325 9909 2218
mp 9448 9755 9910
mp 9652 9705 9911
intro 9912
imp 1093 89
all 9914
imp 9915 89
imp 6373 89
imp 9917 6919
imp 121 9918
spec 210 5 2218
spec 9919 519 9920
= 665 6
imp 9922 89
all 9923
imp 9924 89
imp 9925 121
spec 252 5 2218
spec 9926 519 9927
mp 1759 9928 2218
mp 9916 9921 9929
mp 9637 9930 2218
mp 1671 9913 9931
mp 6103 2218 9932
intro 9933
* 17 2631
s 9935
+ 9936 1
s 6
* 9938 127
s 9939
= 9937 9940
imp 9941 89
all 9942
imp 9943 89
* 1 9940
+ 9945 9935
= 364 9946
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
imp 9944 9951
imp 9952 89
subst 2489 5 519 2218 2506
* 7713 127
s 9955
= 6134 9956
imp 9957 89
all 9958
imp 9959 89
* 1 9956
+ 9961 6132
= 364 9962
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
imp 9960 9967
imp 9968 89
* 1755 112
s 9970
= 7 9971
imp 9972 89
all 9973
imp 9974 89
* 1 9971
+ 9976 5
= 127 9977
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 9975 9982
imp 9983 89
= 2564 9971
imp 9985 89
all 9986
imp 9987 89
+ 9976 519
= 127 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9988 9994
imp 9995 89
* 2241 127
s 9997
= 3121 9998
imp 9999 89
all 10000
imp 10001 89
* 1 9998
+ 10003 690
= 364 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10002 10009
imp 10010 89
= 7 9998
imp 10012 89
all 10013
imp 10014 89
+ 10003 5
= 364 10016
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
imp 10015 10021
imp 10022 89
= 519 1
imp 10023 10024
imp 10011 10025
* 2729 364
s 10027
= 169 10028
imp 10029 89
all 10030
imp 10031 89
* 1 10028
+ 10033 17
= 512 10034
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 10032 10039
imp 10040 89
= 7 10028
imp 10042 89
all 10043
imp 10044 89
+ 10033 5
= 512 10046
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
imp 10045 10051
imp 10052 89
imp 10053 104
imp 10041 10054
all 10055
= 169 9707
imp 10057 89
all 10058
imp 10059 89
+ 9712 17
= 519 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10060 10066
imp 10067 89
imp 9720 104
imp 10068 10069
all 10070
all 10071
= 690 462
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 460 10077
imp 10078 89
= 690 617
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 616 10084
imp 10085 89
imp 10086 104
imp 10079 10087
all 10088
all 10089
all 10090
spec 630 112 2218
spec 10091 17 10092
spec 10072 519 10093
spec 10056 512 10094
spec 10026 1 10095
* 1755 364
s 10097
= 2564 10098
imp 10099 89
all 10100
imp 10101 89
* 1 10098
+ 10103 519
= 512 10104
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 10102 10109
imp 10110 89
= 3121 1755
imp 10112 89
all 10113
imp 10114 89
= 3237 2241
imp 10116 89
all 10117
imp 10118 89
* 2241 512
s 10120
= 7 10121
imp 10122 89
all 10123
imp 10124 89
* 1 10121
+ 10126 5
= 519 10127
imp 10128 89
all 10129
imp 10130 89
imp 10131 89
imp 10125 10132
imp 10133 89
imp 10134 10023
imp 10119 10135
spec 9694 519 2218
spec 10136 512 10137
spec 92 955 2218
mp 10115 10138 10139
mp 10111 10140 2218
mp 9996 10096 10141
= 169 425
imp 10143 89
all 10144
imp 10145 89
* 1 425
+ 10147 17
= 364 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10146 10153
imp 10154 89
subst 10155 5 519 2218 2218
mp 9984 10142 10156
subst 9969 512 1 10157 2218
subst 9953 519 5 9954 10158
mp 6103 2218 10159
intro 10160
mp 9637 9934 10161
intro 10162
dne 10163
intro 10164
intro 10165
gen 10166
gen 10167
mp 6107 2218 10168
mp 9423 10169 2218
intro 10170
mp 9426 9635 10171
intro 10172
mp 9429 9592 10173
intro 10174
mp 9590 9591 10175
intro 10176
intro 10177
mp 9452 2218 2218
intro 10179
intro 10180
mp 9454 2218 10181
intro 10182
dne 10183
mp 9452 10178 10184
intro 10185
mp 9423 2218 2218
intro 10187
intro 10188
mp 9454 2218 10189
intro 10190
dne 10191
mp 9423 10186 10192
intro 10193
mp 9455 10194 2218
mp 9556 2218 10195
intro 10196
gen 10197
mp 9457 2218 10198
intro 10199
dne 10200
mp 9526 2218 10201
intro 10202
gen 10203
mp 9460 9499 10204
intro 10205
dne 10206
intro 10207
mp 679 2218 2218
intro 10209
intro 10210
mp 1535 2218 10211
intro 10212
dne 10213
mp 679 10208 10214
intro 10215
mp 1534 2218 2218
intro 10217
intro 10218
mp 1535 2218 10219
intro 10220
dne 10221
mp 1534 10216 10222
intro 10223
mp 1536 2218 2218
intro 10225
intro 10226
mp 1538 2218 10227
intro 10228
dne 10229
mp 1536 10224 10230
intro 10231
mp 1538 2218 7164
intro 10233
dne 10234
mp 733 10232 10235
intro 10236
mp 1539 10237 2218
mp 9435 2218 10238
intro 10239
gen 10240
mp 1541 2218 10241
intro 10242
dne 10243
mp 6088 2218 10244
intro 10245
gen 10246
mp 1544 2218 10247
intro 10248
dne 10249
intro 10250
gen 10251
gen 10252
gen 10253
mp 1579 9408 10254
intro 10255
= 51 726
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 724 10261
imp 10262 89
= 51 318
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 307 10268
imp 10269 89
s 2987
+ 10271 1
= 10272 743
imp 10273 89
all 10274
imp 10275 89
+ 748 2987
= 51 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 10276 10282
imp 10283 89
imp 10270 10284
imp 737 10285
all 10286
all 10287
imp 10263 89
imp 10288 10289
imp 10290 89
imp 10291 89
imp 10263 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
spec 1512 51 2218
s 2485
= 718 10299
imp 10300 89
all 10301
imp 10302 89
* 1 10299
+ 10304 51
= 51 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10303 10310
imp 10311 89
* 168 51
s 10313
= 7 10314
imp 10315 89
all 10316
imp 10317 89
* 1 10314
+ 10319 5
= 51 10320
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
imp 10318 10325
imp 10326 89
s 2039
+ 10328 1
* 741 51
s 10330
= 10329 10331
imp 10332 89
all 10333
imp 10334 89
* 1 10331
+ 10336 2039
= 51 10337
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
imp 10335 10342
imp 10343 89
imp 10327 10344
imp 737 10345
all 10346
all 10347
imp 10312 89
imp 10348 10349
imp 10350 89
imp 10351 89
imp 10312 10352
imp 10353 89
spec 10295 51 2218
+ 717 0
= 10356 10299
spec 10301 0 2218
= 10356 1
= 1 10299
= 10299 1
= 10299 193
refl 10299
law 10363
subst 10362 2485 51 2520 10364
subst 10361 717 2593 2614 10365
subst 10360 10299 2593 10366 10364
+ 2593 0
add0 2593
law 10369
+ 1 0
= 10356 10371
refl 10356
law 10373
subst 10372 717 2593 2614 10374
subst 10359 10368 2593 10370 10375
subst 10359 2593 10299 10367 10376
mp 10357 10358 10377
intro 10378
mp 10303 2218 10379
* 0 10299
+ 10381 51
= 51 10382
spec 10307 0 2218
= 1 10382
= 10382 1
+ 0 51
spec 3 51 2218
+ 1 51
= 10382 10389
= 10381 1
* 0 2593
spec 49 2593 2218
= 10381 48
refl 10381
law 10395
subst 10394 10299 2593 10366 10396
subst 10391 10392 0 10393 10397
refl 10382
law 10399
subst 10390 10381 0 10398 10400
subst 10386 10387 51 10388 10401
subst 10385 10382 51 10402 10400
mp 10383 10384 10403
intro 10404
mp 10309 10380 10405
intro 10406
mp 10312 2218 10407
= 169 17
imp 10409 89
all 10410
imp 10411 89
spec 181 5 2218
= 2 17
imp 10414 89
all 10415
imp 10416 89
= 665 0
imp 10418 89
all 10419
imp 10420 89
imp 97 6919
imp 10421 10422
spec 6932 0 6933
spec 10423 5 10424
mp 737 10425 2218
spec 97 5 2218
mp 10417 10426 10427
mp 10412 10413 10428
intro 10429
dne 10430
intro 10431
intro 10432
gen 10433
gen 10434
mp 10348 2218 10435
mp 10312 10436 10407
intro 10437
mp 10351 10408 10438
intro 10439
mp 10354 10355 10440
intro 10441
mp 10297 10298 10442
intro 10443
gen 10444
mp 1515 10256 10445
intro 10446
imp 833 1419
all 10448
all 10449
imp 10450 1261
imp 10451 89
imp 10452 89
imp 733 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 1483 10464
all 10465
imp 1608 89
all 10467
imp 10468 89
ind 1483
spec 10467 51 2218
mp 1433 10471 2218
intro 10472
mp 10469 10470 10473
imp 7494 89
all 10475
imp 10476 89
imp 1416 89
all 10478
* 717 5
s 10480
spec 873 10481 2218
imp 1897 1806
imp 10483 89
imp 10484 89
imp 733 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
spec 10494 64 2218
imp 1947 7212
imp 1894 10498
imp 2089 2148
imp 10500 89
imp 10501 89
imp 733 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
= 965 2288
imp 10511 89
all 10512
imp 10513 89
+ 2293 963
= 17 10515
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 10514 10520
imp 10521 89
imp 10522 89
imp 2285 10523
imp 10524 89
imp 10525 89
imp 733 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 7350 10534
imp 10510 10535
all 10536
spec 1465 17 2218
spec 10537 5 10538
spec 10499 1 10539
mp 1447 10540 2218
mp 1416 10541 2218
mp 1461 10497 10542
intro 10543
mp 10496 2218 10544
intro 10545
gen 10546
mp 10479 10482 10547
intro 10548
dne 10549
mp 10477 2218 10550
intro 10551
gen 10552
mp 1482 2218 10553
intro 10554
dne 10555
intro 10556
gen 10557
mp 10466 10474 10558
mp 1484 10447 10559
intro 10560
s 4341
+ 10562 1
= 10563 1765
imp 10564 89
all 10565
imp 10566 89
+ 1770 4341
= 17 10568
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 10567 10573
imp 10574 89
imp 10575 89
imp 1897 10576
imp 10577 89
imp 10578 89
imp 733 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
* 364 512
s 10588
+ 10589 1
= 10590 2288
imp 10591 89
all 10592
imp 10593 89
+ 2293 10588
= 17 10595
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
imp 10594 10600
imp 10601 89
imp 10602 89
imp 2285 10603
imp 10604 89
imp 10605 89
imp 733 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 2282 9449
all 10615
all 10616
imp 10617 89
imp 10602 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 7229 9461
all 10626
all 10627
imp 10628 89
imp 7272 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
spec 713 561 9497
spec 10637 3954 10638
* 512 519
s 10640
+ 10641 1
= 10642 7235
imp 10643 89
all 10644
imp 10645 89
+ 7240 10640
= 17 10647
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
imp 10646 10652
imp 10653 89
imp 10654 89
imp 7232 10655
imp 10656 89
imp 10657 89
imp 733 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
* 519 690
s 10667
+ 10668 1
= 10669 7715
imp 10670 89
all 10671
imp 10672 89
+ 7720 10667
= 17 10674
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 10673 10679
imp 10680 89
imp 10681 89
imp 7712 10682
imp 10683 89
imp 10684 89
imp 733 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
= 512 888
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
imp 886 10698
imp 10699 89
imp 1416 10700
all 10701
imp 6746 10702
imp 7229 10703
all 10704
all 10705
= 112 10647
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 10646 10711
imp 10712 89
imp 10713 89
imp 10706 10714
imp 10715 89
imp 10716 89
imp 9563 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
spec 10691 5 2218
spec 10720 1 2218
= 216 1755
imp 10725 89
all 10726
imp 10727 89
imp 10728 9628
spec 10616 0 2218
spec 10729 51 10730
spec 220 512 2218
mp 9612 10731 10732
mp 9604 10733 2218
mp 733 2218 10734
= 5 690
imp 10736 89
= 879 9664
imp 10738 89
all 10739
imp 10740 89
+ 9669 877
= 519 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 10741 10747
imp 10748 89
= 9658 2729
imp 10750 89
all 10751
imp 10752 89
+ 840 1
= 10754 2772
imp 10755 89
all 10756
imp 10757 89
* 840 519
s 10759
= 7 10760
imp 10761 89
all 10762
imp 10763 89
* 1 10760
+ 10765 5
= 690 10766
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 10764 10771
imp 10772 89
* 840 364
s 10774
= 7 10775
imp 10776 89
all 10777
imp 10778 89
* 1 10775
+ 10780 5
= 512 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 10779 10786
imp 10787 89
imp 10773 10788
imp 10758 10789
imp 8985 789
all 10791
spec 10792 168 2218
spec 10790 64 10793
= 665 2631
imp 10795 89
all 10796
imp 10797 89
= 10754 6
imp 10799 89
all 10800
imp 10801 89
imp 6929 10802
spec 175 168 2218
spec 10803 779 10804
mp 10798 10805 2218
mp 10753 10794 10806
= 10329 10760
imp 10808 89
all 10809
imp 10810 89
+ 10765 2039
= 690 10812
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
imp 10811 10817
imp 10818 89
imp 1947 10819
= 562 2675
imp 10821 89
all 10822
imp 10823 89
* 561 519
s 10825
= 7 10826
imp 10827 89
all 10828
imp 10829 89
* 1 10826
+ 10831 5
= 690 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 10830 10837
imp 10838 89
* 966 690
s 10840
= 879 10841
imp 10842 89
all 10843
imp 10844 89
* 1 10841
+ 10846 877
= 779 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10845 10852
imp 10853 89
imp 7350 10854
all 10855
imp 10839 10856
imp 10824 10857
* 880 779
s 10859
= 879 10860
imp 10861 89
all 10862
imp 10863 89
* 1 10860
+ 10865 877
= 2631 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 10864 10871
imp 10872 89
imp 1416 10873
all 10874
imp 788 10875
imp 2725 10876
all 10877
spec 10878 17 2218
spec 10858 5 10879
mp 10798 10880 2218
= 665 2729
imp 10882 89
all 10883
imp 10884 89
all 10792
= 169 3158
imp 10887 89
all 10888
imp 10889 89
imp 10890 9778
all 10891
all 10892
= 562 2772
imp 10894 89
all 10895
imp 10896 89
* 561 364
s 10898
= 7 10899
imp 10900 89
all 10901
imp 10902 89
* 1 10899
+ 10904 5
= 512 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 10903 10910
imp 10911 89
imp 10912 10839
imp 10897 10913
imp 10893 10914
= 169 3050
imp 10916 89
all 10917
imp 10918 89
imp 10919 9801
all 10920
all 10921
imp 8985 9805
imp 10922 10923
all 10924
imp 9824 9777
imp 511 10926
all 10927
all 10928
imp 699 9777
imp 796 10930
imp 10929 10931
all 10932
all 10933
= 2675 521
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 518 10939
imp 10940 89
imp 9863 10941
imp 511 10942
all 10943
all 10944
= 779 643
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 641 10950
imp 10951 89
imp 10952 9800
imp 796 10953
imp 10945 10954
all 10955
all 10956
all 10957
* 168 2764
s 10959
= 7 10960
imp 10961 89
all 10962
imp 10963 89
* 1 10960
+ 10965 5
= 2825 10966
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
imp 10964 10971
imp 10972 89
imp 10973 528
imp 511 10974
all 10975
all 10976
imp 803 9824
imp 796 10978
imp 10977 10979
all 10980
all 10981
all 10982
all 10983
= 2868 781
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 778 10989
imp 10990 89
imp 10991 528
imp 511 10992
all 10993
all 10994
= 2764 521
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 518 11000
imp 11001 89
imp 803 11002
imp 796 11003
imp 10995 11004
all 11005
all 11006
all 11007
all 11008
all 11009
spec 812 512 2218
spec 11010 364 11011
spec 10984 127 11012
spec 10958 112 11013
spec 10934 2241 11014
spec 10925 17 11015
spec 10915 5 11016
mp 10886 11017 2218
mp 10885 11018 2218
mp 469 11019 2218
mp 10068 10881 11020
spec 10820 1 11021
mp 1416 11022 2218
mp 10749 10807 11023
intro 11024
gen 11025
intro 11026
= 25 779
imp 11028 89
all 11029
imp 11030 89
spec 9919 690 9920
spec 9926 690 9927
mp 2282 11033 2218
mp 11031 11032 11034
mp 10737 11035 2218
mp 2086 11027 11036
mp 1418 2218 11037
intro 11038
* 690 779
= 11040 1
= 59 877
* 2729 127
s 11043
= 169 11044
imp 11045 89
all 11046
imp 11047 89
* 1 11044
+ 11049 17
= 364 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11048 11055
imp 11056 89
= 3237 11044
imp 11058 89
all 11059
imp 11060 89
+ 11049 779
= 364 11062
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
imp 11061 11067
imp 11068 89
* 2772 364
s 11070
= 3687 11071
imp 11072 89
all 11073
imp 11074 89
* 1 11071
+ 11076 2631
= 512 11077
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
imp 11075 11082
imp 11083 89
= 7 11071
imp 11085 89
all 11086
imp 11087 89
+ 11076 5
= 512 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 11088 11094
imp 11095 89
= 779 1
imp 11096 11097
imp 11084 11098
* 2833 512
s 11100
= 169 11101
imp 11102 89
all 11103
imp 11104 89
* 1 11101
+ 11106 17
= 519 11107
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
imp 11105 11112
imp 11113 89
= 7 11101
imp 11115 89
all 11116
imp 11117 89
+ 11106 5
= 519 11119
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 11118 11124
imp 11125 89
imp 11126 104
imp 11114 11127
all 11128
* 283 519
s 11130
= 169 11131
imp 11132 89
all 11133
imp 11134 89
* 1 11131
+ 11136 17
= 690 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11135 11142
imp 11143 89
= 7 11131
imp 11145 89
all 11146
imp 11147 89
+ 11136 5
= 690 11149
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
imp 11148 11154
imp 11155 89
imp 11156 104
imp 11144 11157
all 11158
all 11159
= 779 462
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 460 11165
imp 11166 89
= 779 617
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 616 11172
imp 11173 89
imp 11174 104
imp 11167 11175
all 11176
all 11177
all 11178
spec 630 127 2218
spec 11179 112 11180
spec 11160 779 11181
spec 11129 690 11182
spec 11099 5 11183
* 2729 512
s 11185
= 3237 11186
imp 11187 89
all 11188
imp 11189 89
* 1 11186
+ 11191 779
= 519 11192
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
imp 11190 11197
imp 11198 89
= 3687 2729
imp 11200 89
all 11201
imp 11202 89
= 3473 2772
imp 11204 89
all 11205
imp 11206 89
* 2772 519
s 11208
= 7 11209
imp 11210 89
all 11211
imp 11212 89
* 1 11209
+ 11214 5
= 690 11215
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
imp 11213 11220
imp 11221 89
imp 11222 11096
imp 11207 11223
spec 10792 779 2218
spec 11224 690 11225
spec 92 2241 2218
mp 11203 11226 11227
mp 11199 11228 2218
mp 11069 11184 11229
* 6 364
s 11231
= 665 11232
imp 11233 89
all 11234
imp 11235 89
* 1 11232
+ 11237 112
= 512 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 11236 11243
imp 11244 89
subst 11245 17 779 2218 2218
mp 11057 11230 11246
subst 3469 690 5 11247 3679
refl 64
law 11249
subst 11042 5 690 11248 11250
* 1 779
= 11252 6089
= 169 2927
imp 11254 89
all 11255
imp 11256 89
imp 11257 757
all 11258
all 11259
* 2978 5
s 11261
= 665 11262
imp 11263 89
all 11264
imp 11265 89
* 1 11262
+ 11267 112
= 17 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 11266 11273
imp 11274 89
imp 11275 89
imp 11260 11276
imp 11277 89
imp 11278 89
imp 733 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
= 3687 11262
imp 11288 89
all 11289
imp 11290 89
+ 11267 2631
= 17 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11291 11297
imp 11298 89
imp 11299 89
imp 11260 11300
imp 11301 89
imp 11302 89
imp 733 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
= 3473 2882
imp 11312 89
all 11313
imp 11314 89
+ 2887 2675
= 17 11316
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
imp 11315 11321
imp 11322 89
imp 11323 89
imp 2877 11324
imp 11325 89
imp 11326 89
imp 733 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
= 690 1
imp 2907 11336
imp 11335 11337
= 665 3015
imp 11339 89
all 11340
imp 11341 89
+ 3020 112
= 17 11343
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 11342 11348
imp 11349 89
imp 11350 89
imp 3013 11351
imp 11352 89
imp 11353 89
imp 733 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
imp 11362 104
imp 3040 11363
all 11364
spec 1325 2685 2218
spec 11365 519 11366
spec 11338 1 11367
mp 11311 11368 2218
= 169 1388
imp 11370 89
all 11371
imp 11372 89
imp 11373 757
all 11374
all 11375
* 717 112
s 11377
s 11378
* 11379 5
s 11380
= 562 11381
imp 11382 89
all 11383
imp 11384 89
* 1 11381
+ 11386 127
= 17 11387
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
imp 11385 11392
imp 11393 89
imp 11394 89
imp 11376 11395
imp 11396 89
imp 11397 89
imp 733 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
subst 11406 17 779 2218 2218
mp 11287 11369 11407
subst 3683 519 1 11408 3822
refl 5609
law 11410
subst 11253 1 519 11409 11411
subst 11041 5609 64 11251 11412
* 779 2631
s 11414
+ 11415 1
* 9938 364
s 11417
= 11416 11418
imp 11419 89
all 11420
imp 11421 89
* 1 11418
+ 11423 11414
= 512 11424
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 11422 11429
imp 11430 89
subst 2479 17 779 2218 2483
subst 11431 779 17 11432 2218
subst 10788 10667 64 11413 11433
intro 11434
gen 11435
mp 1418 2218 11436
intro 11437
mp 10737 11039 11438
intro 11439
dne 11440
intro 11441
intro 11442
gen 11443
gen 11444
mp 2285 2218 11445
mp 10602 11446 2218
intro 11447
mp 10605 10735 11448
intro 11449
mp 10608 10724 11450
intro 11451
mp 10722 10723 11452
intro 11453
intro 11454
mp 10617 2218 2218
intro 11456
intro 11457
mp 10619 2218 11458
intro 11459
dne 11460
mp 10617 11455 11461
intro 11462
mp 10602 2218 2218
intro 11464
intro 11465
mp 10619 2218 11466
intro 11467
dne 11468
mp 10602 11463 11469
intro 11470
mp 10620 11471 2218
mp 10693 2218 11472
intro 11473
gen 11474
mp 10622 2218 11475
intro 11476
dne 11477
mp 10666 2218 11478
intro 11479
gen 11480
mp 10625 10639 11481
intro 11482
dne 11483
intro 11484
mp 940 2218 2218
intro 11486
intro 11487
mp 1437 2218 11488
intro 11489
dne 11490
mp 940 11485 11491
intro 11492
mp 1436 2218 2218
intro 11494
intro 11495
mp 1437 2218 11496
intro 11497
dne 11498
mp 1436 11493 11499
intro 11500
mp 1438 2218 2218
intro 11502
intro 11503
mp 1440 2218 11504
intro 11505
dne 11506
mp 1438 11501 11507
intro 11508
mp 1440 2218 7164
intro 11510
dne 11511
mp 733 11509 11512
intro 11513
mp 1441 11514 2218
mp 10614 2218 11515
intro 11516
gen 11517
mp 1443 2218 11518
intro 11519
dne 11520
mp 10587 2218 11521
intro 11522
gen 11523
mp 1446 2218 11524
intro 11525
dne 11526
intro 11527
intro 11528
gen 11529
gen 11530
gen 11531
mp 1466 10561 11532
intro 11533
= 51 888
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 886 11539
imp 11540 89
imp 1416 11541
all 11542
imp 10270 11543
imp 737 11544
all 11545
all 11546
imp 11547 10289
imp 11548 89
imp 11549 89
imp 10263 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
spec 1431 51 2218
* 880 51
s 11557
= 879 11558
imp 11559 89
all 11560
imp 11561 89
* 1 11558
+ 11563 877
= 51 11564
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 11562 11569
imp 11570 89
imp 1416 11571
all 11572
imp 10327 11573
imp 737 11574
all 11575
all 11576
imp 11577 10349
imp 11578 89
imp 11579 89
imp 10312 11580
imp 11581 89
spec 11553 51 2218
mp 11577 2218 10435
mp 10312 11584 10407
intro 11585
mp 11579 10408 11586
intro 11587
mp 11582 11583 11588
intro 11589
mp 11555 11556 11590
intro 11591
mp 1433 11534 11592
intro 11593
imp 833 1207
all 11595
all 11596
imp 11597 1261
imp 11598 89
imp 11599 89
imp 733 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 1376 11611
all 11612
imp 1595 89
all 11614
imp 11615 89
ind 1376
spec 11614 51 2218
mp 1221 11618 2218
intro 11619
mp 11616 11617 11620
imp 8610 89
all 11622
imp 11623 89
imp 1204 89
all 11625
spec 873 6 2218
imp 1762 1806
imp 11628 89
imp 11629 89
imp 733 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
spec 11639 64 2218
imp 1817 8456
imp 1754 11643
imp 8518 2148
imp 11645 89
imp 11646 89
imp 733 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 8459 10523
imp 11656 89
imp 11657 89
imp 733 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 2367 11666
imp 11655 11667
all 11668
spec 1358 17 2218
spec 11669 5 11670
spec 11644 1 11671
mp 1340 11672 2218
mp 1204 11673 2218
mp 1354 11642 11674
intro 11675
mp 11641 2218 11676
intro 11677
gen 11678
mp 11626 11627 11679
intro 11680
dne 11681
mp 11624 2218 11682
intro 11683
gen 11684
mp 1375 2218 11685
intro 11686
dne 11687
intro 11688
gen 11689
mp 11613 11621 11690
mp 1377 11594 11691
intro 11692
imp 1762 10576
imp 11694 89
imp 11695 89
imp 733 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 8459 10603
imp 11705 89
imp 11706 89
imp 733 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
imp 8486 10655
imp 11716 89
imp 11717 89
imp 733 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 8753 10682
imp 11727 89
imp 11728 89
imp 733 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 1204 10700
all 11738
imp 6746 11739
imp 7229 11740
all 11741
all 11742
imp 11743 10714
imp 11744 89
imp 11745 89
imp 9563 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
spec 11735 5 2218
spec 11749 1 2218
imp 1817 10819
imp 2367 10854
all 11755
imp 10839 11756
imp 10824 11757
imp 1204 10873
all 11759
imp 788 11760
imp 2725 11761
all 11762
spec 11763 17 2218
spec 11758 5 11764
mp 10798 11765 2218
mp 10068 11766 11020
spec 11754 1 11767
mp 1204 11768 2218
mp 10749 10807 11769
intro 11770
gen 11771
intro 11772
mp 2086 11773 11036
mp 1206 2218 11774
intro 11775
imp 10919 757
all 11777
all 11778
s 2833
* 11780 5
s 11781
= 665 11782
imp 11783 89
all 11784
imp 11785 89
* 1 11782
+ 11787 112
= 17 11788
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
imp 11786 11793
imp 11794 89
imp 11795 89
imp 11779 11796
imp 11797 89
imp 11798 89
imp 733 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
= 3687 11782
imp 11808 89
all 11809
imp 11810 89
+ 11787 2631
= 17 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 11811 11817
imp 11818 89
imp 11819 89
imp 11779 11820
imp 11821 89
imp 11822 89
imp 733 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
= 169 3122
imp 11832 89
all 11833
imp 11834 89
imp 11835 757
all 11836
all 11837
s 3158
* 11839 5
s 11840
= 3473 11841
imp 11842 89
all 11843
imp 11844 89
* 1 11841
+ 11846 2675
= 17 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11845 11852
imp 11853 89
imp 11854 89
imp 11838 11855
imp 11856 89
imp 11857 89
imp 733 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
= 665 11841
imp 11867 89
all 11868
imp 11869 89
+ 11846 112
= 17 11871
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
imp 11870 11876
imp 11877 89
imp 11878 89
imp 11838 11879
imp 11880 89
imp 11881 89
imp 733 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 11336
imp 11866 11891
= 562 3053
imp 11893 89
all 11894
imp 11895 89
+ 3058 127
= 17 11897
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 11896 11902
imp 11903 89
imp 11904 89
imp 3686 11905
imp 11906 89
imp 11907 89
imp 733 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
= 665 3053
imp 11917 89
all 11918
imp 11919 89
+ 3058 112
= 17 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11920 11926
imp 11927 89
imp 11928 89
imp 3686 11929
imp 11930 89
imp 11931 89
imp 733 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 11940 104
imp 11916 11941
all 11942
spec 1325 2241 2218
spec 11943 519 11944
spec 11892 1 11945
mp 11831 11946 2218
= 169 563
imp 11948 89
all 11949
imp 11950 89
imp 11951 757
all 11952
all 11953
* 880 5
s 11955
= 562 11956
imp 11957 89
all 11958
imp 11959 89
* 1 11956
+ 11961 127
= 17 11962
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
imp 11960 11967
imp 11968 89
imp 11969 89
imp 11954 11970
imp 11971 89
imp 11972 89
imp 733 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
subst 11981 17 779 2218 2218
mp 11807 11947 11982
subst 3683 519 1 11983 3822
subst 11253 1 519 11984 11411
subst 11041 5609 64 11251 11985
subst 10788 10667 64 11986 11433
intro 11987
gen 11988
mp 1206 2218 11989
intro 11990
mp 10737 11776 11991
intro 11992
dne 11993
intro 11994
intro 11995
gen 11996
gen 11997
mp 8459 2218 11998
mp 10602 11999 2218
intro 12000
mp 11706 10735 12001
intro 12002
mp 11709 11753 12003
intro 12004
mp 11751 11752 12005
intro 12006
intro 12007
mp 10617 12008 11461
intro 12009
mp 10602 12010 11469
intro 12011
mp 10620 12012 2218
mp 11737 2218 12013
intro 12014
gen 12015
mp 10622 2218 12016
intro 12017
dne 12018
mp 11726 2218 12019
intro 12020
gen 12021
mp 10625 10639 12022
intro 12023
dne 12024
intro 12025
mp 1330 2218 11488
intro 12027
dne 12028
mp 940 12026 12029
intro 12030
mp 1329 2218 2218
intro 12032
intro 12033
mp 1330 2218 12034
intro 12035
dne 12036
mp 1329 12031 12037
intro 12038
mp 1331 2218 2218
intro 12040
intro 12041
mp 1333 2218 12042
intro 12043
dne 12044
mp 1331 12039 12045
intro 12046
mp 1333 2218 7164
intro 12048
dne 12049
mp 733 12047 12050
intro 12051
mp 1334 12052 2218
mp 11715 2218 12053
intro 12054
gen 12055
mp 1336 2218 12056
intro 12057
dne 12058
mp 11704 2218 12059
intro 12060
gen 12061
mp 1339 2218 12062
intro 12063
dne 12064
intro 12065
intro 12066
gen 12067
gen 12068
gen 12069
mp 1359 11693 12070
intro 12071
imp 1180 1656
imp 12073 89
imp 12074 89
imp 733 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 1204 104
imp 12083 12084
all 12085
all 12086
imp 1325 12087
all 12088
imp 760 2453
imp 12090 89
imp 12091 89
imp 733 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 1245 104
imp 12100 12101
all 12102
all 12103
ind 1325
spec 1247 5 2218
mp 12100 12106 2218
subst 6373 51 1 2516 12107
intro 12108
intro 12109
gen 12110
gen 12111
mp 12104 12105 12112
= 17 288
imp 12114 89
imp 8408 12115
imp 12116 89
imp 12117 89
all 12118
= 5 571
imp 12120 89
imp 2186 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 1817 12126
spec 1309 17 2218
spec 12127 5 12128
mp 12083 12129 2218
= 17 571
imp 12131 89
imp 2186 12132
imp 12133 89
imp 12134 89
all 12135
imp 6461 757
all 12137
all 12138
imp 12139 6480
imp 12140 89
imp 12141 89
imp 733 12142
imp 12143 89
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
* 563 1
= 5 12151
imp 12152 89
imp 12150 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 2367 12158
spec 1309 112 2218
spec 12159 5 12160
mp 8374 12161 2218
= 6723 1
mp 12131 2218 2218
intro 12164
intro 12165
mp 12133 2218 12166
intro 12167
dne 12168
subst 2479 17 571 12169 2483
= 6723 12151
imp 2162 2148
imp 12172 89
imp 12173 89
imp 733 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12139 6588
imp 12183 89
imp 12184 89
imp 733 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12150 6373
imp 12193 12194
imp 6605 757
all 12196
all 12197
imp 12198 6624
imp 12199 89
imp 12200 89
imp 733 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12198 6648
imp 12210 89
imp 12211 89
imp 733 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12220 104
imp 12209 12221
all 12222
spec 12223 5 2218
spec 12195 1 12224
= 112 568
imp 12226 89
imp 12182 12227
mp 12182 2218 2218
intro 12229
intro 12230
mp 12228 2218 12231
intro 12232
dne 12233
mp 12182 12225 12234
mp 2186 2218 2218
intro 12236
intro 12237
mp 12133 2218 12238
intro 12239
dne 12240
mp 2186 12235 12241
refl 568
law 12243
subst 12171 5 1 12242 12244
subst 12163 571 17 12170 12245
mp 12226 2218 2218
intro 12247
intro 12248
mp 12228 2218 12249
intro 12250
dne 12251
subst 2474 568 17 12246 12252
mp 6554 2218 12253
intro 12254
gen 12255
mp 12136 12162 12256
intro 12257
dne 12258
mp 37 2218 12259
intro 12260
gen 12261
mp 12119 12130 12262
intro 12263
dne 12264
intro 12265
intro 12266
gen 12267
gen 12268
intro 12269
gen 12270
mp 12089 12113 12271
mp 1326 12072 12272
intro 12273
imp 12119 89
= 112 571
imp 12276 89
imp 2186 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
= 127 12151
imp 12283 89
imp 12150 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
spec 12287 1 2218
= 512 749
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 747 12295
imp 12296 89
imp 6775 12297
imp 1671 12298
all 12299
all 12300
imp 12301 6799
imp 12302 89
imp 12303 89
imp 6768 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
spec 2184 17 2218
= 740 6824
imp 12311 89
all 12312
imp 12313 89
+ 6829 738
= 364 12315
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 12314 12320
imp 12321 89
imp 803 12322
imp 917 12323
all 12324
all 12325
imp 12326 6738
imp 12327 89
imp 12328 89
imp 6822 12329
imp 12330 89
spec 12307 5 2218
+ 2566 1
= 12333 6867
imp 12334 89
all 12335
imp 12336 89
+ 6872 2565
= 512 12338
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 12337 12343
imp 12344 89
imp 6865 12345
imp 6852 12346
= 740 6884
imp 12348 89
all 12349
imp 12350 89
+ 6889 738
= 519 12352
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
imp 12351 12357
imp 12358 89
imp 528 12359
imp 2282 12360
all 12361
spec 12362 5 2218
spec 12347 1 12363
mp 959 12364 6938
mp 803 12365 2218
intro 12366
intro 12367
gen 12368
gen 12369
mp 12326 2218 12370
mp 6737 12371 2218
intro 12372
mp 12328 6848 12373
intro 12374
mp 12331 12332 12375
intro 12376
mp 12309 12310 12377
intro 12378
mp 2186 2218 12379
+ 927 1
= 12381 6956
imp 12382 89
all 12383
imp 12384 89
+ 6961 926
= 112 12386
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 12385 12391
imp 12392 89
spec 7010 571 7079
mp 6981 12394 2218
+ 1676 1
= 12396 6983
imp 12397 89
all 12398
imp 12399 89
+ 6988 1675
= 127 12401
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
imp 12400 12406
imp 12407 89
imp 7104 12408
imp 7089 12409
imp 959 12323
all 12411
spec 12412 127 2218
spec 12410 1 12413
mp 7085 12414 7123
mp 6737 12415 2218
mp 12393 12395 12416
mp 12276 12380 12417
intro 12418
mp 12279 12290 12419
intro 12420
mp 12289 2218 12421
intro 12422
gen 12423
mp 6739 6753 12424
intro 12425
dne 12426
intro 12427
mp 1262 2218 7140
intro 12429
dne 12430
mp 1260 12428 12431
intro 12432
mp 836 2218 2218
intro 12434
intro 12435
mp 1262 2218 12436
intro 12437
dne 12438
mp 836 12433 12439
intro 12440
mp 1263 2218 2218
intro 12442
intro 12443
mp 1265 2218 12444
intro 12445
dne 12446
mp 1263 12441 12447
intro 12448
mp 1265 2218 7164
intro 12450
dne 12451
mp 733 12449 12452
intro 12453
mp 1266 12454 2218
mp 12282 2218 12455
intro 12456
gen 12457
mp 1268 2218 12458
intro 12459
dne 12460
mp 12275 2218 12461
intro 12462
gen 12463
mp 1271 2218 12464
intro 12465
dne 12466
intro 12467
gen 12468
gen 12469
mp 1310 12274 12470
intro 12471
mp 1235 2218 9174
intro 12473
dne 12474
mp 1233 9171 12475
intro 12476
mp 760 2218 2218
intro 12478
intro 12479
mp 1235 2218 12480
intro 12481
dne 12482
mp 760 12477 12483
intro 12484
mp 1236 2218 2218
intro 12486
intro 12487
mp 1238 2218 12488
intro 12489
dne 12490
mp 1236 12485 12491
intro 12492
mp 1238 2218 7164
intro 12494
dne 12495
mp 733 12493 12496
intro 12497
mp 1239 12498 2218
mp 9088 2218 12499
intro 12500
gen 12501
mp 1241 2218 12502
intro 12503
dne 12504
mp 9087 2218 12505
intro 12506
gen 12507
mp 1244 2218 12508
intro 12509
dne 12510
intro 12511
gen 12512
mp 1248 12472 12513
intro 12514
imp 1204 11541
all 12516
imp 10270 12517
imp 737 12518
all 12519
all 12520
imp 12521 10289
imp 12522 89
imp 12523 89
imp 10263 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
spec 1219 51 2218
imp 1204 11571
all 12531
imp 10327 12532
imp 737 12533
all 12534
all 12535
imp 12536 10349
imp 12537 89
imp 12538 89
imp 10312 12539
imp 12540 89
spec 12527 51 2218
mp 12536 2218 10435
mp 10312 12543 10407
intro 12544
mp 12538 10408 12545
intro 12546
mp 12541 12542 12547
intro 12548
mp 12529 12530 12549
intro 12550
mp 1221 12515 12551
intro 12552
imp 833 1158
all 12554
all 12555
imp 12556 1261
imp 12557 89
imp 12558 89
imp 733 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 1175 12570
all 12571
= 113 519
imp 12573 89
all 12574
imp 12575 89
= 25 512
imp 12576 12577
= 6903 112
imp 12579 89
all 12580
imp 12581 89
imp 12582 191
imp 12583 89
imp 12578 12584
imp 12585 89
imp 12586 895
all 12587
imp 325 12588
imp 737 12589
all 12590
all 12591
imp 12592 1234
imp 12593 89
imp 12594 89
imp 733 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
ind 1175
spec 12604 51 2218
spec 1055 1 2218
mp 1055 12608 12609
intro 12610
mp 12606 12607 12611
imp 1123 1193
imp 12613 89
imp 12614 89
imp 733 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 1082 89
all 12627
imp 1028 89
all 12629
imp 12630 89
imp 12631 360
+ 364 1
= 12633 17
imp 12634 89
all 12635
imp 12636 89
imp 12637 191
imp 12638 89
imp 12632 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
spec 1065 17 2218
spec 12644 5 12645
= 113 2631
imp 12647 89
all 12648
imp 12649 89
imp 12650 11028
+ 2631 1
= 12652 112
imp 12653 89
all 12654
imp 12655 89
imp 12656 191
imp 12657 89
imp 12651 12658
imp 12659 89
imp 12660 895
all 12661
imp 325 12662
imp 1759 12663
all 12664
all 12665
imp 12666 1806
imp 12667 89
imp 12668 89
imp 733 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
spec 12678 64 2218
imp 1671 12663
all 12682
all 12683
imp 12684 1743
imp 12685 89
imp 12686 89
imp 733 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
= 128 364
imp 12696 89
all 12697
imp 12698 89
imp 12699 1067
= 12633 127
imp 12701 89
all 12702
imp 12703 89
imp 12704 191
imp 12705 89
imp 12700 12706
imp 12707 89
imp 12666 7201
imp 12709 89
imp 12710 89
imp 733 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12708 12719
imp 12695 12720
= 113 2675
imp 12722 89
all 12723
imp 12724 89
= 25 2631
imp 12725 12726
+ 2675 1
= 12728 112
imp 12729 89
all 12730
imp 12731 89
imp 12732 191
imp 12733 89
imp 12727 12734
imp 12735 89
imp 12736 895
all 12737
imp 325 12738
imp 2086 12739
all 12740
all 12741
imp 12742 2148
imp 12743 89
imp 12744 89
imp 733 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
= 12633 512
imp 12754 89
all 12755
imp 12756 89
imp 12757 12696
= 1030 364
imp 12759 89
all 12760
imp 12761 89
imp 12762 191
imp 12763 89
imp 12758 12764
imp 12765 89
imp 2282 12739
all 12767
all 12768
imp 12769 10523
imp 12770 89
imp 12771 89
imp 733 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 12766 12780
imp 12753 12781
all 12782
= 113 2721
imp 12784 89
all 12785
imp 12786 89
= 25 2675
imp 12787 12788
= 4276 112
imp 12790 89
all 12791
imp 12792 89
imp 12793 191
imp 12794 89
imp 12789 12795
imp 12796 89
imp 12797 895
all 12798
imp 325 12799
imp 917 12800
all 12801
all 12802
imp 12803 941
imp 12804 89
imp 12805 89
imp 733 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 959 12800
all 12815
all 12816
imp 12817 982
imp 12818 89
imp 12819 89
imp 733 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
imp 12586 12828
imp 12814 12829
all 12830
all 12831
spec 1139 112 2218
spec 12832 17 12833
spec 12783 5 12834
spec 12721 1 12835
mp 1120 12836 2218
mp 1082 12837 2218
mp 1134 12681 12838
intro 12839
mp 12680 2218 12840
intro 12841
gen 12842
mp 12628 12646 12843
intro 12844
dne 12845
mp 12626 2218 12846
intro 12847
gen 12848
mp 1174 2218 12849
intro 12850
dne 12851
intro 12852
gen 12853
mp 12572 12612 12854
gen 12855
mp 1177 12553 12856
intro 12857
imp 12666 10576
imp 12859 89
imp 12860 89
imp 733 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12769 10603
imp 12870 89
imp 12871 89
imp 733 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 7229 12800
all 12881
all 12882
imp 12883 10655
imp 12884 89
imp 12885 89
imp 733 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
= 113 2764
imp 12895 89
all 12896
imp 12897 89
= 25 2721
imp 12898 12899
= 4859 112
imp 12901 89
all 12902
imp 12903 89
imp 12904 191
imp 12905 89
imp 12900 12906
imp 12907 89
imp 12908 895
all 12909
imp 325 12910
imp 7709 12911
all 12912
all 12913
imp 12914 10682
imp 12915 89
imp 12916 89
imp 733 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12797 10700
all 12926
imp 6746 12927
imp 7229 12928
all 12929
all 12930
imp 12931 10714
imp 12932 89
imp 12933 89
imp 9563 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
spec 12923 5 2218
spec 12937 1 2218
= 128 2721
imp 12942 89
all 12943
imp 12944 89
imp 12945 12722
= 4276 127
imp 12947 89
all 12948
imp 12949 89
imp 12950 191
imp 12951 89
imp 12946 12952
imp 12953 89
imp 12954 10819
= 12633 2764
imp 12956 89
all 12957
imp 12958 89
imp 12959 12942
= 4859 364
imp 12961 89
all 12962
imp 12963 89
imp 12964 191
imp 12965 89
imp 12960 12966
imp 12967 89
imp 12968 10854
all 12969
imp 10839 12970
imp 10824 12971
= 113 2825
imp 12973 89
all 12974
imp 12975 89
= 25 2764
imp 12976 12977
+ 2825 1
= 12979 112
imp 12980 89
all 12981
imp 12982 89
imp 12983 191
imp 12984 89
imp 12978 12985
imp 12986 89
imp 12987 10873
all 12988
imp 788 12989
imp 2725 12990
all 12991
spec 12992 17 2218
spec 12972 5 12993
mp 10798 12994 2218
mp 10068 12995 11020
spec 12955 1 12996
mp 12736 12997 2218
mp 10749 10807 12998
intro 12999
gen 13000
intro 13001
mp 2086 13002 11036
mp 12738 2218 13003
intro 13004
= 12652 2675
imp 13006 89
all 13007
imp 13008 89
= 1095 2631
imp 13009 13010
= 12728 2631
imp 13012 89
all 13013
imp 13014 89
imp 13015 191
imp 13016 89
imp 13011 13017
imp 13018 89
+ 779 519
= 13020 2631
imp 13009 13021
= 519 0
imp 13015 13023
imp 13024 89
imp 13022 13025
imp 13026 89
= 12728 2721
imp 13028 89
all 13029
imp 13030 89
+ 2631 690
= 13032 2675
imp 13031 13033
= 4276 2675
imp 13035 89
all 13036
imp 13037 89
= 690 0
imp 13038 13039
imp 13040 89
imp 13034 13041
imp 13042 89
imp 13031 13006
imp 13038 191
imp 13045 89
imp 13044 13046
imp 13047 89
imp 13048 11336
imp 13043 13049
= 4276 2764
imp 13051 89
all 13052
imp 13053 89
+ 2675 5
= 13055 2721
imp 13054 13056
= 4859 2721
imp 13058 89
all 13059
imp 13060 89
imp 13061 1073
imp 13062 89
imp 13057 13063
imp 13064 89
imp 13054 13028
imp 13061 191
imp 13067 89
imp 13066 13068
imp 13069 89
imp 13070 104
imp 13065 13071
all 13072
= 18 2764
imp 12976 13074
imp 12983 1073
imp 13076 89
imp 13075 13077
imp 13078 89
imp 12987 104
imp 13079 13080
all 13081
all 13082
spec 1087 2631 2218
spec 13083 779 13084
spec 13073 519 13085
spec 13050 1 13086
mp 13027 13087 2218
= 8 2721
imp 13089 89
all 13090
imp 13091 89
= 13 2675
imp 13092 13093
= 4276 5
imp 13095 89
all 13096
imp 13097 89
imp 13098 1073
imp 13099 89
imp 13094 13100
imp 13101 89
subst 13102 17 779 2218 2218
mp 13019 13088 13103
subst 3683 519 1 13104 3822
subst 11253 1 519 13105 11411
subst 11041 5609 64 11251 13106
subst 10788 10667 64 13107 11433
intro 13108
gen 13109
mp 12738 2218 13110
intro 13111
mp 10737 13005 13112
intro 13113
dne 13114
intro 13115
intro 13116
gen 13117
gen 13118
mp 12769 2218 13119
mp 10602 13120 2218
intro 13121
mp 12871 10735 13122
intro 13123
mp 12874 12941 13124
intro 13125
mp 12939 12940 13126
intro 13127
intro 13128
mp 10617 13129 11461
intro 13130
mp 10602 13131 11469
intro 13132
mp 10620 13133 2218
mp 12925 2218 13134
intro 13135
gen 13136
mp 10622 2218 13137
intro 13138
dne 13139
mp 12894 2218 13140
intro 13141
gen 13142
mp 10625 10639 13143
intro 13144
dne 13145
intro 13146
mp 1110 2218 11488
intro 13148
dne 13149
mp 940 13147 13150
intro 13151
mp 1109 2218 2218
intro 13153
intro 13154
mp 1110 2218 13155
intro 13156
dne 13157
mp 1109 13152 13158
intro 13159
mp 1111 2218 2218
intro 13161
intro 13162
mp 1113 2218 13163
intro 13164
dne 13165
mp 1111 13160 13166
intro 13167
mp 1113 2218 7164
intro 13169
dne 13170
mp 733 13168 13171
intro 13172
mp 1114 13173 2218
mp 12880 2218 13174
intro 13175
gen 13176
mp 1116 2218 13177
intro 13178
dne 13179
mp 12869 2218 13180
intro 13181
gen 13182
mp 1119 2218 13183
intro 13184
dne 13185
intro 13186
intro 13187
gen 13188
gen 13189
gen 13190
gen 13191
mp 1140 12858 13192
intro 13193
imp 132 89
= 18 25
+ 1 112
= 13197 13
= 112 5
imp 13198 13199
all 13200
spec 46 5 2218
spec 13201 1 13202
spec 44 17 13203
= 953 1
= 1 135
mp 1078 2218 2218
intro 13207
intro 13208
mp 1081 2218 13209
intro 13210
dne 13211
= 12633 5
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
= 8 364
imp 13218 89
all 13219
imp 13220 89
imp 13217 13221
spec 206 112 2218
spec 13222 17 13223
mp 13195 13224 2218
mp 1070 13212 13225
refl 25
law 13227
subst 13206 25 112 13226 13228
mp 1072 2218 2218
intro 13230
intro 13231
mp 1076 2218 13232
intro 13233
dne 13234
mp 1070 13235 13225
subst 13205 112 25 13229 13236
mp 13196 13204 13237
mp 104 2218 13238
intro 13239
mp 1079 2218 2218
intro 13241
intro 13242
mp 1081 2218 13243
intro 13244
dne 13245
mp 132 13246 2218
subst 2511 1 0 13247 2515
mp 1074 2218 2218
intro 13249
intro 13250
mp 1076 2218 13251
intro 13252
dne 13253
mp 132 13254 2218
subst 6373 0 1 13248 13255
mp 104 2218 13256
intro 13257
mp 13195 13240 13258
intro 13259
dne 13260
intro 13261
intro 13262
gen 13263
gen 13264
gen 13265
gen 13266
mp 1088 13194 13267
intro 13268
imp 272 264
spec 206 5 2218
spec 13270 1 13271
mp 200 13272 2218
imp 12628 89
spec 12627 1 2218
intro 2218
mp 1057 2218 13276
mp 117 2218 2218
intro 13278
dne 13279
intro 13280
mp 1058 13277 13281
intro 13282
mp 1061 13275 13283
intro 13284
mp 13274 2218 13285
intro 13286
gen 13287
mp 203 13273 13288
intro 13289
dne 13290
mp 1064 2218 13291
intro 13292
= 10371 5
imp 204 13294
= 0 0
imp 108 13296
imp 13297 89
imp 13295 13298
imp 13299 89
spec 1062 0 2218
+ 5 0
= 13302 1
spec 214 1 2218
spec 213 5 13304
mp 204 13305 2218
mp 108 13306 2218
add0 1
law 13308
subst 13303 1 5 13307 13309
intro 13310
mp 13295 2218 13311
refl 0
law 13313
intro 13314
mp 13297 13312 13315
intro 13316
mp 13300 13301 13317
intro 13318
mp 1064 2218 13319
intro 13320
mp 200 13293 13321
intro 13322
dne 13323
gen 13324
gen 13325
mp 1066 13269 13326
intro 13327
= 113 364
imp 13329 89
all 13330
imp 13331 89
= 25 127
imp 13332 13333
= 12633 112
imp 13335 89
all 13336
imp 13337 89
imp 13338 191
imp 13339 89
imp 13334 13340
imp 13341 89
imp 13342 11541
all 13343
imp 10270 13344
imp 737 13345
all 13346
all 13347
imp 13348 10289
imp 13349 89
imp 13350 89
imp 10263 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
spec 1053 51 2218
imp 1082 11571
all 13358
imp 10327 13359
imp 737 13360
all 13361
all 13362
imp 13363 10349
imp 13364 89
imp 13365 89
imp 10312 13366
imp 13367 89
spec 13354 51 2218
mp 13363 2218 10435
mp 10312 13370 10407
intro 13371
mp 13365 10408 13372
intro 13373
mp 13368 13369 13374
intro 13375
mp 13356 13357 13376
intro 13377
gen 13378
mp 1056 13328 13379
intro 13380
imp 833 1004
all 13382
all 13383
imp 13384 1261
imp 13385 89
imp 13386 89
imp 733 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 1021 13398
all 13399
+ 512 17
= 1 13401
imp 13402 895
all 13403
imp 325 13404
imp 737 13405
all 13406
all 13407
imp 13408 1234
imp 13409 89
imp 13410 89
imp 733 13411
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
ind 1021
spec 13420 51 2218
spec 912 1 2218
mp 912 13424 13425
intro 13426
mp 13422 13423 13427
imp 962 1193
imp 13429 89
imp 13430 89
imp 733 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 954 89
all 13443
= 18 18
spec 13443 18 2218
refl 18
law 13447
mp 13445 13446 13448
intro 13449
+ 779 17
= 1 13451
imp 13452 895
all 13453
imp 325 13454
imp 1759 13455
all 13456
all 13457
imp 13458 1806
imp 13459 89
imp 13460 89
imp 733 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
spec 13470 64 2218
imp 1671 13455
all 13474
all 13475
imp 13476 1743
imp 13477 89
imp 13478 89
imp 733 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
+ 127 112
= 1 13488
imp 13458 7201
imp 13490 89
imp 13491 89
imp 733 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
imp 13489 13500
imp 13487 13501
+ 2631 17
= 1 13503
imp 13504 895
all 13505
imp 325 13506
imp 2086 13507
all 13508
all 13509
imp 13510 2148
imp 13511 89
imp 13512 89
imp 733 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
+ 364 127
= 1 13522
imp 2282 13507
all 13524
all 13525
imp 13526 10523
imp 13527 89
imp 13528 89
imp 733 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 13523 13537
imp 13521 13538
all 13539
+ 2675 17
= 1 13541
imp 13542 895
all 13543
imp 325 13544
imp 917 13545
all 13546
all 13547
imp 13548 941
imp 13549 89
imp 13550 89
imp 733 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 959 13545
all 13560
all 13561
imp 13562 982
imp 13563 89
imp 13564 89
imp 733 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
imp 13402 13573
imp 13559 13574
all 13575
all 13576
spec 998 112 2218
spec 13577 17 13578
spec 13540 5 13579
spec 13502 1 13580
mp 952 13581 2218
mp 954 13582 2218
mp 993 13473 13583
intro 13584
mp 13472 2218 13585
intro 13586
gen 13587
mp 13444 13450 13588
intro 13589
dne 13590
mp 13442 2218 13591
intro 13592
gen 13593
mp 1020 2218 13594
intro 13595
dne 13596
intro 13597
gen 13598
mp 13400 13428 13599
gen 13600
mp 1023 13381 13601
intro 13602
imp 13458 10576
imp 13604 89
imp 13605 89
imp 733 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13526 10603
imp 13615 89
imp 13616 89
imp 733 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 7229 13545
all 13626
all 13627
imp 13628 10655
imp 13629 89
imp 13630 89
imp 733 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
+ 2721 17
= 1 13640
imp 13641 895
all 13642
imp 325 13643
imp 7709 13644
all 13645
all 13646
imp 13647 10682
imp 13648 89
imp 13649 89
imp 733 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13542 10700
all 13659
imp 6746 13660
imp 7229 13661
all 13662
all 13663
imp 13664 10714
imp 13665 89
imp 13666 89
imp 9563 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
spec 13656 5 2218
spec 13670 1 2218
+ 2675 112
= 1 13675
imp 13676 10819
+ 2721 127
= 1 13678
imp 13679 10854
all 13680
imp 10839 13681
imp 10824 13682
+ 2764 17
= 1 13684
imp 13685 10873
all 13686
imp 788 13687
imp 2725 13688
all 13689
spec 13690 17 2218
spec 13683 5 13691
mp 10798 13692 2218
mp 10068 13693 11020
spec 13677 1 13694
mp 13504 13695 2218
mp 10749 10807 13696
intro 13697
gen 13698
intro 13699
mp 2086 13700 11036
mp 13506 2218 13701
intro 13702
+ 2631 779
= 5 12728
subst 13705 17 779 2218 2218
subst 2511 1 13704 13706 2515
subst 11336 13704 1 13707 2218
subst 3683 519 1 13708 3822
subst 11253 1 519 13709 11411
subst 11041 5609 64 11251 13710
subst 10788 10667 64 13711 11433
intro 13712
gen 13713
mp 13506 2218 13714
intro 13715
mp 10737 13703 13716
intro 13717
dne 13718
intro 13719
intro 13720
gen 13721
gen 13722
mp 13526 2218 13723
mp 10602 13724 2218
intro 13725
mp 13616 10735 13726
intro 13727
mp 13619 13674 13728
intro 13729
mp 13672 13673 13730
intro 13731
intro 13732
mp 10617 13733 11461
intro 13734
mp 10602 13735 11469
intro 13736
mp 10620 13737 2218
mp 13658 2218 13738
intro 13739
gen 13740
mp 10622 2218 13741
intro 13742
dne 13743
mp 13639 2218 13744
intro 13745
gen 13746
mp 10625 10639 13747
intro 13748
dne 13749
intro 13750
mp 942 2218 11488
intro 13752
dne 13753
mp 940 13751 13754
intro 13755
mp 925 2218 2218
intro 13757
intro 13758
mp 942 2218 13759
intro 13760
dne 13761
mp 925 13756 13762
intro 13763
mp 943 2218 2218
intro 13765
intro 13766
mp 945 2218 13767
intro 13768
dne 13769
mp 943 13764 13770
intro 13771
mp 945 2218 7164
intro 13773
dne 13774
mp 733 13772 13775
intro 13776
mp 946 13777 2218
mp 13625 2218 13778
intro 13779
gen 13780
mp 948 2218 13781
intro 13782
dne 13783
mp 13614 2218 13784
intro 13785
gen 13786
mp 951 2218 13787
intro 13788
dne 13789
intro 13790
intro 13791
gen 13792
gen 13793
gen 13794
gen 13795
mp 999 13603 13796
intro 13797
= 1 133
imp 13799 11541
all 13800
imp 10270 13801
imp 737 13802
all 13803
all 13804
imp 13805 10289
imp 13806 89
imp 13807 89
imp 10263 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
spec 910 51 2218
imp 954 11571
all 13815
imp 10327 13816
imp 737 13817
all 13818
all 13819
imp 13820 10349
imp 13821 89
imp 13822 89
imp 10312 13823
imp 13824 89
spec 13811 51 2218
mp 13820 2218 10435
mp 10312 13827 10407
intro 13828
mp 13822 10408 13829
intro 13830
mp 13825 13826 13831
intro 13832
mp 13813 13814 13833
intro 13834
gen 13835
mp 913 13798 13836
intro 13837
imp 1272 89
all 13839
imp 13840 89
imp 873 13841
all 13842
imp 1245 89
all 13844
imp 13845 89
ind 873
spec 13844 51 2218
mp 772 13848 2218
intro 13849
mp 13846 13847 13850
imp 11626 89
spec 11625 58 2218
* 563 112
s 13854
+ 13855 1
= 13856 968
imp 13857 89
all 13858
imp 13859 89
+ 973 13854
= 17 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13860 13866
imp 13867 89
imp 13868 89
imp 1180 13869
imp 13870 89
imp 13871 89
imp 733 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
imp 1299 13880
spec 869 5 2218
spec 13881 1 13882
mp 828 13883 2218
mp 867 13853 13884
intro 13885
mp 13852 2218 13886
intro 13887
gen 13888
mp 872 2218 13889
intro 13890
dne 13891
intro 13892
gen 13893
mp 13843 13851 13894
mp 874 13838 13895
intro 13896
* 829 364
s 13898
+ 13899 1
= 13900 1765
imp 13901 89
all 13902
imp 13903 89
+ 1770 13898
= 17 13905
imp 13906 89
all 13907
imp 13908 89
imp 13909 89
imp 13904 13910
imp 13911 89
imp 13912 89
imp 1793 13913
imp 13914 89
imp 13915 89
imp 733 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13912 9453
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
all 13930
* 283 17
spec 9473 13932 9498
* 955 512
s 13934
+ 13935 1
= 13936 2288
imp 13937 89
all 13938
imp 13939 89
+ 2293 13934
= 17 13941
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
imp 13940 13946
imp 13947 89
imp 13948 89
imp 2343 13949
imp 13950 89
imp 13951 89
imp 733 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
* 1755 519
s 13961
+ 13962 1
= 13963 7235
imp 13964 89
all 13965
imp 13966 89
+ 7240 13961
= 17 13968
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
imp 13967 13973
imp 13974 89
imp 13975 89
imp 8559 13976
imp 13977 89
imp 13978 89
imp 733 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
= 364 749
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
imp 747 13992
imp 13993 89
imp 6746 13994
imp 2282 13995
all 13996
all 13997
= 112 13941
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
imp 13940 14003
imp 14004 89
imp 14005 89
imp 13998 14006
imp 14007 89
imp 14008 89
imp 9563 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
spec 13985 5 2218
spec 14012 1 2218
= 740 9639
imp 14017 89
all 14018
imp 14019 89
+ 9644 738
= 512 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 14020 14026
imp 14027 89
spec 9691 58 9695
mp 9657 14029 9704
= 12333 9664
imp 14031 89
all 14032
imp 14033 89
+ 9669 2565
= 519 14035
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 14034 14040
imp 14041 89
imp 9720 14042
imp 8041 14043
= 740 9736
imp 14045 89
all 14046
imp 14047 89
+ 9741 738
= 690 14049
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 14048 14054
imp 14055 89
imp 699 14056
imp 6461 14057
all 14058
spec 14059 5 2218
spec 14044 1 14060
mp 1671 14061 2218
mp 9448 14062 9910
mp 14028 14030 14063
intro 14064
mp 1671 14065 9931
mp 756 2218 14066
intro 14067
* 6 17
s 14069
+ 14070 1
= 14071 9940
imp 14072 89
all 14073
imp 14074 89
+ 9945 14069
= 364 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14075 14081
imp 14082 89
+ 6610 1
= 14084 9956
imp 14085 89
all 14086
imp 14087 89
+ 9961 6609
= 364 14089
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14088 14094
imp 14095 89
subst 14096 512 1 10157 2218
subst 14083 519 5 9954 14097
mp 756 2218 14098
intro 14099
mp 9637 14068 14100
intro 14101
dne 14102
intro 14103
intro 14104
gen 14105
gen 14106
mp 1793 2218 14107
mp 13912 14108 2218
intro 14109
mp 13915 9635 14110
intro 14111
mp 13918 14016 14112
intro 14113
mp 14014 14015 14114
intro 14115
intro 14116
mp 13925 2218 10181
intro 14118
dne 14119
mp 9452 14117 14120
intro 14121
mp 13912 2218 2218
intro 14123
intro 14124
mp 13925 2218 14125
intro 14126
dne 14127
mp 13912 14122 14128
intro 14129
mp 13926 14130 2218
mp 13987 2218 14131
intro 14132
gen 14133
mp 13928 2218 14134
intro 14135
dne 14136
mp 13960 2218 14137
intro 14138
gen 14139
mp 13931 13933 14140
intro 14141
dne 14142
intro 14143
mp 818 2218 10211
intro 14145
dne 14146
mp 679 14144 14147
intro 14148
mp 816 2218 2218
intro 14150
intro 14151
mp 818 2218 14152
intro 14153
dne 14154
mp 816 14149 14155
intro 14156
mp 819 2218 2218
intro 14158
intro 14159
mp 821 2218 14160
intro 14161
dne 14162
mp 819 14157 14163
intro 14164
mp 821 2218 7164
intro 14166
dne 14167
mp 733 14165 14168
intro 14169
mp 822 14170 2218
mp 13924 2218 14171
intro 14172
gen 14173
mp 824 2218 14174
intro 14175
dne 14176
mp 8363 2218 14177
intro 14178
gen 14179
mp 827 2218 14180
intro 14181
dne 14182
intro 14183
gen 14184
gen 14185
mp 870 13897 14186
intro 14187
imp 11156 89
all 14189
imp 788 89
all 14191
imp 14192 89
= 2631 318
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
imp 307 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
all 14203
spec 335 512 2218
spec 14204 364 14205
spec 14193 5 14206
* 561 690
s 14208
= 7 14209
imp 14210 89
all 14211
imp 14212 89
* 1 14209
+ 14214 5
= 779 14215
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
imp 14213 14220
imp 14221 89
* 561 512
s 14223
= 169 14224
imp 14225 89
all 14226
imp 14227 89
* 1 14224
+ 14229 17
= 519 14230
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
imp 14228 14235
imp 14236 89
= 7 14224
imp 14238 89
all 14239
imp 14240 89
+ 14229 5
= 519 14242
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
imp 14241 14247
imp 14248 89
imp 14249 104
imp 14237 14250
* 563 519
s 14252
= 169 14253
imp 14254 89
all 14255
imp 14256 89
* 1 14253
+ 14258 17
= 690 14259
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 14257 14264
imp 14265 89
= 7 14253
imp 14267 89
all 14268
imp 14269 89
+ 14258 5
= 690 14271
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
imp 14270 14276
imp 14277 89
imp 14278 104
imp 14266 14279
all 14280
* 283 690
s 14282
= 169 14283
imp 14284 89
all 14285
imp 14286 89
* 1 14283
+ 14288 17
= 779 14289
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 14287 14294
imp 14295 89
= 7 14283
imp 14297 89
all 14298
imp 14299 89
+ 14288 5
= 779 14301
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
imp 14300 14306
imp 14307 89
imp 14308 104
imp 14296 14309
all 14310
all 14311
= 2631 462
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
imp 460 14317
imp 14318 89
= 2631 617
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 616 14324
imp 14325 89
imp 14326 104
imp 14319 14327
all 14328
all 14329
all 14330
spec 630 364 2218
spec 14331 127 14332
spec 14312 17 14333
spec 14281 1 14334
spec 14251 5 14335
= 665 127
imp 14337 89
all 14338
imp 14339 89
= 562 364
imp 14341 89
all 14342
imp 14343 89
imp 14222 14249
imp 14344 14345
imp 683 9778
all 14347
spec 14348 17 2218
spec 14346 1 14349
mp 14340 14350 2218
mp 11156 14351 2218
mp 6865 14336 14352
mp 7052 14353 2218
subst 14222 1 5 14354 2218
mp 11144 2218 14355
intro 14356
gen 14357
mp 14190 14207 14358
intro 14359
dne 14360
intro 14361
intro 14362
intro 14363
gen 14364
gen 14365
gen 14366
gen 14367
gen 14368
gen 14369
gen 14370
mp 813 14188 14371
intro 14372
= 51 749
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
imp 747 14378
imp 14379 89
imp 10270 14380
imp 737 14381
all 14382
all 14383
imp 14384 10289
imp 14385 89
imp 14386 89
imp 10263 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
spec 770 51 2218
= 740 10331
imp 14394 89
all 14395
imp 14396 89
+ 10336 738
= 51 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 14397 14403
imp 14404 89
imp 10327 14405
imp 737 14406
all 14407
all 14408
imp 14409 10349
imp 14410 89
imp 14411 89
imp 10312 14412
imp 14413 89
spec 14390 51 2218
mp 14409 2218 10435
mp 10312 14416 10407
intro 14417
mp 14411 10408 14418
intro 14419
mp 14414 14415 14420
intro 14421
mp 14392 14393 14422
intro 14423
mp 772 14373 14424
intro 14425
imp 363 268
imp 229 14427
all 14428
+ 875 1
= 14430 5
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
imp 14429 14435
imp 14436 89
imp 14437 89
imp 229 14438
imp 14439 89
imp 14440 89
all 14441
+ 512 112
+ 14443 1
= 14444 5
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
imp 271 14449
imp 14450 89
imp 14451 89
imp 229 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
spec 281 113 2218
spec 14457 5 14458
imp 788 325
imp 917 14460
all 14461
all 14462
imp 14463 89
imp 940 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 699 650
imp 683 14473
all 14474
all 14475
imp 14476 89
all 14477
imp 13221 268
imp 229 14479
all 14480
= 1030 5
imp 14482 89
all 14483
imp 14484 89
imp 788 650
imp 917 14486
all 14487
all 14488
imp 14489 89
all 14490
imp 14491 89
imp 14485 14492
imp 14481 14493
imp 229 14494
= 6903 5
imp 14496 89
all 14497
imp 14498 89
imp 9777 650
imp 511 14500
all 14501
all 14502
imp 14503 89
all 14504
imp 14505 89
imp 14499 14506
imp 271 14507
imp 229 14508
all 14509
imp 10941 650
imp 511 14511
all 14512
all 14513
imp 14514 89
all 14515
imp 14516 89
imp 6915 14517
imp 271 14518
imp 229 14519
all 14520
all 14521
spec 663 127 2218
spec 14522 112 14523
spec 14510 17 14524
spec 14495 1 14525
mp 229 14526 2218
mp 14429 14527 2218
= 12633 875
imp 14529 89
all 14530
imp 14531 89
= 1030 14443
imp 14533 89
all 14534
imp 14535 89
imp 14448 14485
imp 14536 14537
= 6903 17
imp 14539 89
all 14540
imp 14541 89
imp 108 14499
imp 14542 14543
all 14544
+ 127 5
spec 125 127 2218
spec 14545 14546 14547
spec 14538 1 14548
= 14546 14546
spec 14530 5 2218
refl 14546
law 14552
mp 14550 14551 14553
intro 14554
mp 14532 14549 14555
mp 14434 14556 2218
mp 13216 14528 14557
imp 9777 325
imp 1671 14559
all 14560
all 14561
imp 14562 89
imp 1742 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
= 562 13855
imp 14572 89
all 14573
imp 14574 89
* 1 13855
+ 14576 127
= 5 14577
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
imp 14575 14582
imp 14583 89
= 127 9441
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 9439 14589
imp 14590 89
= 112 9441
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
imp 9439 14596
imp 14597 89
imp 14591 14598
imp 917 14599
all 14600
all 14601
imp 14602 89
imp 14584 14603
imp 14604 89
imp 14605 89
all 14606
imp 13221 416
imp 229 14608
all 14609
= 8 512
imp 14611 89
all 14612
imp 14613 89
imp 14614 497
imp 229 14615
all 14616
* 829 127
s 14618
= 169 14619
imp 14620 89
all 14621
imp 14622 89
* 1 14619
+ 14624 17
= 5 14625
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
imp 14623 14630
imp 14631 89
= 364 521
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
imp 518 14637
imp 14638 89
imp 14639 535
imp 1671 14640
all 14641
all 14642
imp 14643 89
imp 14632 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
imp 264 14649
imp 14617 14650
imp 493 14651
imp 264 368
imp 229 14653
all 14654
= 5 7045
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 7044 14660
imp 14661 89
= 512 692
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
imp 689 14667
imp 14668 89
= 112 692
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 689 14674
imp 14675 89
imp 14669 14676
imp 511 14677
all 14678
all 14679
imp 14680 89
imp 14662 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 363 14686
imp 14655 14687
imp 359 14688
all 14689
spec 551 1 2218
spec 550 5 14691
spec 14690 112 14692
spec 14652 17 14693
mp 225 14694 2218
mp 14610 14695 2218
= 14444 17
imp 14697 89
all 14698
imp 14699 89
= 113 14443
imp 14701 89
all 14702
imp 14703 89
+ 519 127
= 128 14705
imp 14706 89
all 14707
imp 14708 89
+ 14705 1
= 14710 5
imp 14711 89
all 14712
imp 14713 89
imp 14714 635
imp 14709 14715
imp 108 13216
imp 12637 14717
all 14718
spec 125 17 2218
spec 14719 875 14720
spec 14716 5 14721
+ 17 364
= 14723 875
spec 14702 364 2218
= 113 13197
spec 15 17 2218
spec 14726 364 14727
mp 14724 14725 14728
intro 14729
mp 14704 14722 14730
mp 14700 14731 2218
mp 117 14696 14732
imp 9800 325
imp 2086 14734
all 14735
all 14736
imp 14737 89
imp 7303 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
spec 14744 1 2218
imp 788 14598
imp 917 14748
all 14749
all 14750
imp 14751 89
imp 14584 14752
imp 14753 89
spec 14566 17 2218
mp 14584 2218 2218
= 364 9713
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 9711 14761
imp 14762 89
= 127 9713
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
imp 9711 14768
imp 14769 89
imp 14763 14770
imp 6911 14771
= 364 692
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 689 14777
imp 14778 89
imp 14669 14779
imp 2086 14780
all 14781
spec 14782 5 2218
spec 14772 1 14783
mp 917 14784 2218
* 283 779
s 14786
= 7 14787
imp 14788 89
all 14789
imp 14790 89
* 1 14787
+ 14792 5
= 2631 14793
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
imp 14791 14798
imp 14799 89
imp 14800 14763
imp 6911 14801
imp 9800 14669
imp 2086 14803
all 14804
spec 14805 5 2218
spec 14802 1 14806
mp 917 14807 2218
mp 788 14808 2218
mp 14591 14785 14809
intro 14810
intro 14811
gen 14812
gen 14813
mp 14751 14756 14814
intro 14815
mp 14754 14755 14816
intro 14817
mp 14568 14747 14818
intro 14819
intro 14820
mp 14602 2218 2218
intro 14822
intro 14823
mp 14604 2218 14824
intro 14825
dne 14826
mp 14602 14821 14827
intro 14828
intro 14756
intro 14830
mp 14604 2218 14831
intro 14832
dne 14833
mp 14584 14829 14834
intro 14835
mp 14605 14836 2218
mp 14746 2218 14837
intro 14838
gen 14839
mp 14607 14733 14840
intro 14841
dne 14842
mp 14571 2218 14843
intro 14844
gen 14845
mp 14478 14558 14846
intro 14847
dne 14848
intro 14849
mp 14434 2218 2218
intro 14851
intro 14852
mp 14436 2218 14853
intro 14854
dne 14855
mp 14434 14850 14856
intro 14857
mp 14429 2218 2218
intro 14859
intro 14860
mp 14436 2218 14861
intro 14862
dne 14863
mp 14429 14858 14864
intro 14865
mp 14437 2218 2218
intro 14867
intro 14868
mp 14439 2218 14869
intro 14870
dne 14871
mp 14437 14866 14872
intro 14873
mp 229 2218 2218
intro 14875
intro 14876
mp 14439 2218 14877
intro 14878
dne 14879
mp 229 14874 14880
intro 14881
mp 14440 14882 2218
mp 14472 2218 14883
intro 14884
gen 14885
mp 14442 14459 14886
intro 14887
dne 14888
gen 14889
gen 14890
gen 14891
gen 14892
mp 716 14426 14893
intro 14894
= 169 127
imp 14896 89
all 14897
imp 14898 89
imp 699 14598
imp 14899 14900
all 14901
all 14902
imp 14903 89
all 14904
imp 14905 89
imp 264 14906
all 14907
= 25 17
imp 14909 89
all 14910
imp 14911 89
spec 14907 5 2218
spec 92 5 2218
mp 14912 14913 14914
intro 14915
= 169 561
imp 14917 89
all 14918
imp 14919 89
imp 14920 14900
all 14921
all 14922
imp 14923 89
all 14924
imp 14925 89
imp 423 14926
imp 14907 14927
all 14928
imp 737 651
all 14930
all 14931
imp 14932 89
all 14933
imp 14934 89
imp 10417 14935
ind 14907
= 0 318
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 307 14942
imp 14943 89
imp 9448 14944
imp 737 14945
all 14946
all 14947
spec 14933 0 2218
mp 14948 14949 10435
intro 14950
intro 14951
mp 14936 14937 14952
mp 264 2218 2218
imp 788 535
imp 11951 14955
all 14956
all 14957
imp 14958 89
all 14959
imp 14960 89
imp 9720 89
all 14962
imp 699 89
all 14964
imp 14965 89
= 779 318
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
imp 307 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
all 14976
spec 335 364 2218
spec 14977 127 14978
spec 14966 5 14979
imp 9777 14676
imp 833 14981
all 14982
all 14983
imp 14984 89
all 14985
imp 14986 89
= 169 10899
imp 14988 89
all 14989
imp 14990 89
+ 10904 17
= 5 14992
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
imp 14991 14997
imp 14998 89
imp 14779 14676
imp 683 15000
all 15001
all 15002
imp 15003 89
imp 14999 15004
imp 15005 89
imp 15006 89
all 15007
= 216 364
imp 15009 89
all 15010
imp 15011 89
= 59 512
imp 15013 89
all 15014
imp 15015 89
imp 13221 15016
imp 229 15017
all 15018
* 563 512
s 15020
= 169 15021
imp 15022 89
all 15023
imp 15024 89
* 1 15021
+ 15026 17
= 5 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15025 15032
imp 15033 89
= 512 781
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 778 15039
imp 15040 89
= 112 781
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
imp 778 15046
imp 15047 89
imp 15041 15048
imp 917 15049
all 15050
all 15051
imp 15052 89
imp 15034 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 13221 15058
imp 15019 15059
imp 15012 15060
= 216 512
imp 15062 89
all 15063
imp 15064 89
= 59 519
imp 15066 89
all 15067
imp 15068 89
imp 264 15069
imp 229 15070
all 15071
= 5 11137
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 11135 15077
imp 15078 89
= 519 9770
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
imp 9768 15084
imp 15085 89
= 112 9770
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
imp 9768 15091
imp 15092 89
imp 15086 15093
imp 511 15094
all 15095
all 15096
imp 15097 89
imp 15079 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 14614 15103
imp 15072 15104
imp 15065 15105
all 15106
= 690 521
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 518 15112
imp 15113 89
imp 15114 535
imp 511 15115
all 15116
all 15117
imp 15118 89
imp 507 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 264 15124
imp 500 15125
imp 493 15126
all 15127
all 15128
spec 551 5 2218
spec 15129 112 15130
spec 15107 17 15131
spec 15061 1 15132
mp 359 15133 2218
= 8 519
imp 15135 89
all 15136
imp 15137 89
imp 15138 15016
imp 229 15139
spec 15140 1 2218
mp 229 15141 2218
= 128 512
imp 15143 89
all 15144
imp 15145 89
imp 13216 108
imp 12631 15147
spec 125 1 2218
spec 124 112 15149
spec 15148 364 15150
mp 363 15151 2218
mp 15146 15152 2218
mp 14614 15142 15153
intro 15154
intro 15155
gen 15156
mp 371 15134 15157
= 6903 127
imp 15159 89
all 15160
imp 15161 89
imp 6915 108
imp 9916 15163
spec 124 512 15149
spec 15164 112 15165
= 8 690
imp 15167 89
all 15168
imp 15169 89
imp 10839 15170
= 8 779
imp 15172 89
all 15173
imp 15174 89
imp 788 15175
all 15176
= 8 2631
imp 15178 89
all 15179
imp 15180 89
imp 14200 15181
all 15182
all 15183
spec 556 512 2218
spec 15184 364 15185
spec 15177 17 15186
spec 15171 1 15187
mp 9720 15188 2218
mp 15138 15166 15189
mp 15162 15190 2218
mp 363 15158 15191
imp 9800 15048
imp 959 15193
all 15194
all 15195
imp 15196 89
all 15197
imp 15198 89
spec 15197 1 2218
= 5 364
imp 15201 89
= 665 519
imp 15203 89
all 15204
imp 15205 89
= 512 14301
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
imp 14300 15211
imp 15212 89
= 127 14301
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
imp 14300 15218
imp 15219 89
imp 15213 15220
imp 15206 15221
= 364 9770
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
imp 9768 15227
imp 15228 89
imp 15086 15229
imp 1671 15230
all 15231
spec 15232 5 2218
spec 15222 1 15233
mp 683 15234 2218
* 283 2631
s 15236
= 7 15237
imp 15238 89
all 15239
imp 15240 89
* 1 15237
+ 15242 5
= 2675 15243
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 15241 15248
imp 15249 89
imp 15250 15213
imp 15206 15251
imp 9824 15086
imp 1671 15253
all 15254
spec 15255 5 2218
spec 15252 1 15256
mp 683 15257 2218
mp 9777 15258 2218
mp 14779 15235 15259
intro 15260
imp 12577 89
all 15262
imp 15263 89
spec 9919 364 9920
spec 9926 364 9927
mp 833 15266 2218
mp 15264 15265 15267
mp 15202 15268 2218
mp 683 15261 15269
mp 14676 2218 15270
intro 15271
* 6 690
s 15273
= 169 15274
imp 15275 89
all 15276
imp 15277 89
* 1 15274
+ 15279 17
= 127 15280
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
imp 15278 15285
imp 15286 89
subst 2489 5 364 2218 2506
* 829 779
s 15289
= 7 15290
imp 15291 89
all 15292
imp 15293 89
* 1 15290
+ 15295 5
= 2631 15296
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
imp 15294 15301
imp 15302 89
* 955 690
s 15304
= 7 15305
imp 15306 89
all 15307
imp 15308 89
* 1 15305
+ 15310 5
= 127 15311
imp 15312 89
all 15313
imp 15314 89
imp 15315 89
imp 15309 15316
imp 15317 89
= 562 15290
imp 15319 89
all 15320
imp 15321 89
+ 15295 127
= 2631 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 15322 15328
imp 15329 89
* 955 2631
s 15331
= 1730 15332
imp 15333 89
all 15334
imp 15335 89
* 1 15332
+ 15337 364
= 2675 15338
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
imp 15336 15343
imp 15344 89
= 7 15332
imp 15346 89
all 15347
imp 15348 89
+ 15337 5
= 2675 15350
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 15349 15355
imp 15356 89
imp 15357 2474
imp 15345 15358
* 1755 2675
s 15360
= 169 15361
imp 15362 89
all 15363
imp 15364 89
* 1 15361
+ 15366 17
= 2721 15367
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
imp 15365 15372
imp 15373 89
= 7 15361
imp 15375 89
all 15376
imp 15377 89
+ 15366 5
= 2721 15379
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
imp 15378 15384
imp 15385 89
imp 15386 104
imp 15374 15387
all 15388
* 283 2721
s 15390
= 169 15391
imp 15392 89
all 15393
imp 15394 89
* 1 15391
+ 15396 17
= 2764 15397
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 15395 15402
imp 15403 89
= 7 15391
imp 15405 89
all 15406
imp 15407 89
+ 15396 5
= 2764 15409
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 15408 15414
imp 15415 89
imp 15416 104
imp 15404 15417
all 15418
all 15419
= 2825 462
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
imp 460 15425
imp 15426 89
= 2825 617
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
imp 616 15432
imp 15433 89
imp 15434 104
imp 15427 15435
all 15436
all 15437
all 15438
spec 630 779 2218
spec 15439 690 15440
spec 15420 364 15441
spec 15389 112 15442
spec 15359 1 15443
mp 15330 15444 2218
mp 15303 15445 2218
subst 15318 112 1 15446 2218
intro 15447
* 6 2631
s 15449
= 169 15450
imp 15451 89
all 15452
imp 15453 89
* 1 15450
+ 15455 17
= 2675 15456
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
imp 15454 15461
imp 15462 89
subst 5535 364 5 15288 5678
subst 15463 5 364 15464 2218
mp 15303 15448 15465
subst 15287 364 5 15288 15466
mp 14676 2218 15467
intro 15468
mp 15202 15272 15469
intro 15470
dne 15471
intro 15472
intro 15473
gen 15474
gen 15475
mp 14984 15200 15476
intro 15477
intro 15478
mp 15003 2218 2218
intro 15480
intro 15481
mp 15005 2218 15482
intro 15483
dne 15484
mp 15003 15479 15485
intro 15486
mp 14999 2218 2218
intro 15488
intro 15489
mp 15005 2218 15490
intro 15491
dne 15492
mp 14999 15487 15493
intro 15494
mp 15006 15495 2218
mp 15199 2218 15496
intro 15497
gen 15498
mp 15008 15192 15499
intro 15500
dne 15501
mp 14987 2218 15502
intro 15503
gen 15504
mp 14963 14980 15505
intro 15506
dne 15507
mp 14961 2218 15508
intro 15509
gen 15510
mp 14905 14954 15511
intro 15512
dne 15513
intro 15514
= 25 168
imp 15516 89
all 15517
imp 15518 89
imp 186 108
imp 15519 15520
spec 124 193 15149
spec 15521 17 15522
spec 102 1 2218
mp 102 15523 15524
mp 423 15525 2218
mp 264 15515 15526
intro 15527
intro 15528
gen 15529
mp 14929 14953 15530
mp 14908 14916 15531
intro 15532
intro 15533
intro 15534
gen 15535
gen 15536
gen 15537
gen 15538
mp 664 14895 15539
intro 15540
+ 470 5
= 15542 364
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
imp 616 15547
imp 15548 89
+ 470 17
= 15550 364
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
imp 460 15555
imp 15556 89
= 665 10899
imp 15558 89
all 15559
imp 15560 89
* 10899 1
+ 15562 112
= 15563 512
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
imp 15561 15568
imp 15569 89
+ 15562 5
= 15571 512
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
imp 10903 15576
imp 15577 89
imp 15578 6373
imp 15570 15579
* 15021 1
+ 15581 17
= 15582 519
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 15025 15587
imp 15588 89
= 7 15021
imp 15590 89
all 15591
imp 15592 89
+ 15581 5
= 15594 519
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
imp 15593 15599
imp 15600 89
imp 15601 104
imp 15589 15602
all 15603
= 587 690
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 586 15609
imp 15610 89
= 289 690
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 287 15616
imp 15617 89
imp 15618 104
imp 15611 15619
all 15620
all 15621
spec 606 127 2218
spec 15622 302 15623
spec 15604 5 15624
spec 15580 1 15625
imp 10912 15578
* 514 1
+ 15628 5
= 15629 519
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 518 15634
imp 15635 89
imp 528 15636
all 15637
= 690 318
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
imp 307 15643
imp 15644 89
= 309 690
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 307 15650
imp 15651 89
imp 15645 15652
all 15653
all 15654
spec 611 127 2218
spec 15655 112 15656
spec 15638 17 15657
spec 15627 5 15658
mp 469 15659 2218
mp 15557 15626 15660
spec 15627 1 15658
mp 624 15662 2218
mp 15549 15661 15663
intro 15664
intro 15665
gen 15666
gen 15667
gen 15668
gen 15669
gen 15670
mp 631 15541 15671
intro 15672
mp 307 2218 2218
intro 15674
intro 15675
mp 324 2218 15676
intro 15677
dne 15678
mp 307 2218 15679
mp 322 2218 2218
intro 15681
intro 15682
mp 324 2218 15683
intro 15684
dne 15685
spec 15552 1 2218
* 428 5
+ 15688 17
= 15689 1
= 1 364
refl 127
law 15692
subst 15691 127 318 2218 15693
= 15689 42
= 470 461
spec 66 303 2218
spec 15696 1 15697
refl 309
law 15699
subst 15695 308 317 15698 15700
subst 15690 318 127 15694 15701
mp 310 15687 15702
intro 15703
mp 15554 2218 15704
intro 15705
gen 15706
mp 321 15686 15707
intro 15708
dne 15709
mp 313 15680 15710
intro 15711
intro 15712
gen 15713
gen 15714
gen 15715
gen 15716
mp 612 15673 15717
intro 15718
imp 573 89
all 15720
+ 568 17
= 569 15722
+ 1 127
= 15724 13197
imp 15725 7768
+ 1 364
= 15727 13
= 364 5
imp 15728 15729
all 15730
spec 46 112 2218
spec 15731 17 15732
spec 15726 568 15733
+ 6723 127
= 15735 1
= 512 1
+ 12151 112
+ 6723 112
= 15738 15739
imp 264 6373
imp 121 15741
spec 214 5 2218
spec 15742 1 15743
= 665 563
imp 15745 89
all 15746
imp 15747 89
= 562 829
imp 15749 89
all 15750
imp 15751 89
+ 926 112
= 15753 512
+ 12151 127
= 15755 512
imp 15756 204
imp 15754 15757
imp 15752 15758
= 1730 955
imp 15760 89
all 15761
imp 15762 89
+ 1675 127
= 15764 519
* 829 1
+ 15766 364
= 15767 519
imp 15768 204
imp 15765 15769
imp 15763 15770
all 15771
= 2055 1755
imp 15773 89
all 15774
imp 15775 89
+ 2090 364
= 15777 690
* 955 1
+ 15779 17
= 15780 690
imp 15781 204
imp 15778 15782
imp 15776 15783
all 15784
all 15785
= 562 2241
imp 15787 89
all 15788
imp 15789 89
+ 6465 112
= 15791 779
* 1755 1
+ 15793 17
= 15794 779
imp 15795 204
imp 15792 15796
imp 15790 15797
all 15798
all 15799
all 15800
= 569 2631
= 572 2631
imp 15803 204
imp 15802 15804
imp 567 15805
all 15806
all 15807
all 15808
all 15809
spec 581 364 2218
spec 15810 127 15811
spec 15801 17 15812
spec 15786 112 15813
spec 15772 1 15814
spec 15759 5 15815
mp 15748 15816 2218
mp 573 15817 2218
mp 570 15818 2218
mp 108 15744 15819
= 1730 829
imp 15821 89
all 15822
imp 15823 89
= 15735 512
= 15738 512
imp 15826 264
imp 15825 15827
imp 15824 15828
= 2055 955
imp 15830 89
all 15831
imp 15832 89
+ 1675 364
= 15834 519
+ 15766 127
= 15836 519
imp 15837 204
imp 15835 15838
imp 15833 15839
all 15840
= 2564 1755
imp 15842 89
all 15843
imp 15844 89
+ 2090 512
= 15846 690
imp 15847 15782
imp 15845 15848
all 15849
all 15850
spec 15801 112 15812
spec 15851 17 15852
spec 15841 5 15853
spec 15829 1 15854
mp 567 15855 2218
mp 570 15856 2218
mp 573 15857 2218
mp 204 15820 15858
subst 2489 5 1 15859 2506
subst 2511 1 5 15860 2515
refl 15722
law 15862
subst 15740 5 1 15861 15863
= 1 15753
refl 572
law 15866
subst 15865 572 364 2218 15867
subst 15737 572 15722 15864 15868
subst 15736 364 15722 15869 2218
mp 15723 15734 15870
mp 6554 2218 15871
intro 15872
gen 15873
mp 15721 2218 15874
intro 15875
dne 15876
mp 37 2218 15877
intro 15878
gen 15879
mp 590 2218 15880
intro 15881
dne 15882
intro 15883
mp 598 2218 2218
intro 15885
intro 15886
mp 600 2218 15887
intro 15888
dne 15889
mp 598 15884 15890
intro 15891
mp 287 2218 2218
intro 15893
intro 15894
mp 600 2218 15895
intro 15896
dne 15897
mp 287 15892 15898
intro 15899
mp 601 15900 2218
intro 15901
mp 591 2218 2218
intro 15903
intro 15904
mp 593 2218 15905
intro 15906
dne 15907
mp 591 15902 15908
intro 15909
mp 586 2218 2218
intro 15911
intro 15912
mp 593 2218 15913
intro 15914
dne 15915
mp 586 15910 15916
intro 15917
mp 594 15918 2218
intro 15919
intro 15920
gen 15921
gen 15922
gen 15923
gen 15924
mp 607 15719 15925
intro 15926
s 15735
+ 15928 1
= 15929 15735
imp 15930 89
all 15931
imp 15932 89
spec 181 569 2218
+ 15753 1
= 15935 15735
imp 15936 89
all 15937
imp 15938 89
= 15929 15753
imp 15940 89
all 15941
imp 15942 89
+ 7090 364
s 15944
+ 15945 1
+ 7904 127
= 15946 15947
imp 15948 89
all 15949
imp 15950 89
+ 15947 1
= 15952 5
imp 15953 89
all 15954
imp 15955 89
= 15946 5
imp 15957 89
all 15958
imp 15959 89
imp 15956 15960
imp 15951 15961
* 955 127
+ 15963 512
s 15964
+ 15965 1
= 15966 17
imp 15967 89
all 15968
imp 15969 89
= 15966 5
imp 15971 89
all 15972
imp 15973 89
imp 108 15974
imp 15970 15975
all 15976
s 569
spec 125 15978 2218
spec 15977 572 15979
spec 15962 569 15980
+ 6723 563
+ 15982 1
= 15983 15753
imp 15984 89
all 15985
imp 15986 89
= 15929 15982
imp 15988 89
all 15989
imp 15990 89
+ 7090 829
= 15946 15992
imp 15993 89
all 15994
imp 15995 89
+ 15992 1
= 15997 5
imp 15998 89
all 15999
imp 16000 89
imp 16001 15960
imp 15996 16002
+ 568 561
spec 15977 16004 15979
spec 16003 572 16005
+ 6723 561
+ 16007 1
= 16008 15982
imp 16009 89
all 16010
imp 16011 89
= 15929 16007
imp 16013 89
all 16014
imp 16015 89
+ 7090 563
= 15946 16017
imp 16018 89
all 16019
imp 16020 89
+ 16017 1
= 16022 5
imp 16023 89
all 16024
imp 16025 89
imp 16026 15960
imp 16021 16027
+ 568 283
spec 15977 16029 15979
spec 16028 16004 16030
= 15978 16029
= 15928 1
imp 16033 15960
spec 110 15978 2218
spec 16034 16029 16035
= 1 16007
addS 568 112
law 16038
refl 16029
law 16040
subst 16037 16029 15978 16039 16041
mp 16032 16036 16042
mp 16016 16031 16043
+ 6723 1
= 16045 6723
imp 16046 89
all 16047
imp 16048 89
+ 7090 1
= 16050 7090
imp 16051 89
all 16052
imp 16053 89
= 1730 5
imp 16055 89
all 16056
imp 16057 89
+ 7090 5
= 16022 16059
imp 16060 89
all 16061
imp 16062 89
imp 16058 16063
imp 16054 16064
+ 15963 1
= 16066 15963
imp 16067 89
all 16068
imp 16069 89
+ 15963 17
+ 16071 1
+ 15963 5
= 16072 16073
imp 16074 89
all 16075
imp 16076 89
imp 108 16077
imp 16070 16078
all 16079
+ 10097 1
= 16081 112
imp 16082 89
all 16083
imp 16084 89
+ 10097 17
+ 16086 1
= 16087 135
imp 16088 89
all 16089
imp 16090 89
imp 108 16091
imp 16085 16092
all 16093
all 16094
spec 144 568 2218
spec 16095 568 16096
spec 16080 283 16097
spec 16065 561 16098
spec 92 568 2218
mp 16049 16099 16100
mp 567 16101 2218
mp 16012 16044 16102
mp 15991 16006 16103
+ 926 1
= 16105 15753
imp 16106 89
all 16107
imp 16108 89
= 15983 926
imp 16110 89
all 16111
imp 16112 89
= 15997 7904
imp 16114 89
all 16115
imp 16116 89
+ 7904 1
= 16118 5
imp 16119 89
all 16120
imp 16121 89
imp 16122 16001
imp 16117 16123
+ 15963 955
+ 16125 1
= 16126 17
imp 16127 89
all 16128
imp 16129 89
= 16126 5
imp 16131 89
all 16132
imp 16133 89
imp 108 16134
imp 16130 16135
all 16136
spec 125 16004 2218
spec 16137 571 16138
spec 16124 572 16139
* 563 168
+ 16141 1
= 16142 926
imp 16143 89
all 16144
imp 16145 89
= 15983 16141
imp 16147 89
all 16148
imp 16149 89
* 829 283
= 15997 16151
imp 16152 89
all 16153
imp 16154 89
+ 16151 1
= 16156 5
imp 16157 89
all 16158
imp 16159 89
imp 16160 16001
imp 16155 16161
* 561 6
spec 16137 16163 16138
spec 16162 571 16164
= 16004 16163
= 15982 1
imp 16167 16001
spec 110 16004 2218
spec 16168 16163 16169
= 1 16141
mulS 561 5
law 16172
refl 16163
law 16174
subst 16171 16163 16004 16173 16175
mp 16166 16170 16176
mp 16150 16165 16177
= 16156 1675
imp 16179 89
all 16180
imp 16181 89
imp 6919 16182
imp 7089 16183
* 955 17
+ 16185 1
= 16186 2090
imp 16187 89
all 16188
imp 16189 89
imp 108 16190
imp 8201 16191
all 16192
= 3121 112
imp 16194 89
all 16195
imp 16196 89
* 1755 17
+ 16198 1
= 16199 148
imp 16200 89
all 16201
imp 16202 89
imp 108 16203
imp 16197 16204
all 16205
all 16206
spec 157 561 2218
spec 16207 561 16208
spec 16193 6 16209
spec 16184 1 16210
mp 7085 16211 7123
mp 186 16212 2218
mp 16146 16178 16213
mp 16113 16140 16214
= 572 572
spec 16107 17 2218
mp 16216 16217 15867
intro 16218
mp 16109 16215 16219
mp 15987 16104 16220
mp 15943 15981 16221
= 572 569
= 15753 1
imp 16224 15956
spec 110 572 2218
spec 16225 569 16226
= 1 15735
refl 569
law 16229
subst 16228 569 364 2218 16230
subst 16224 364 569 16231 2218
mp 16223 16227 16232
mp 15939 16222 16233
mp 15933 15934 16234
intro 16235
imp 204 89
spec 559 1 2218
spec 558 5 16238
mp 16237 16239 2218
mp 186 16236 16240
intro 16241
dne 16242
intro 16243
intro 16244
intro 16245
gen 16246
gen 16247
gen 16248
gen 16249
gen 16250
gen 16251
mp 582 15927 16252
intro 16253
imp 2511 89
spec 210 1 2218
spec 209 5 16256
mp 204 16257 13273
imp 6373 121
spec 110 5 2218
spec 16259 1 16260
subst 2511 1 5 2218 2515
mp 104 16261 16262
mp 108 2218 16263
intro 16264
mp 16255 16258 16265
intro 16266
gen 16267
gen 16268
mp 560 16254 16269
intro 16270
+ 5 317
= 16272 127
spec 12629 317 2218
* 5 428
+ 17 16275
= 16276 1
= 25 42
spec 15 5 2218
spec 16278 317 16279
subst 16277 318 127 15694 16280
mp 16273 16274 16281
intro 16282
mp 12631 2218 16283
intro 16284
gen 16285
mp 321 15686 16286
intro 16287
dne 16288
intro 16289
gen 16290
gen 16291
gen 16292
gen 16293
mp 557 16271 16294
intro 16295
= 7 127
imp 16297 89
all 16298
imp 16299 89
* 11232 1
* 10899 17
s 16302
= 16301 16303
imp 16304 89
all 16305
imp 16306 89
imp 16300 16307
all 16308
imp 16309 89
all 16310
imp 204 368
imp 229 16312
all 16313
* 6 512
s 16315
* 16316 1
* 9707 17
s 16318
= 16317 16319
imp 16320 89
all 16321
imp 16322 89
imp 423 16323
all 16324
imp 16325 89
all 16326
imp 16327 89
imp 16314 16328
imp 359 16329
spec 442 17 2218
spec 16330 5 16331
mp 493 16332 2218
mp 500 16333 2218
+ 10904 112
= 5 16335
imp 16336 89
all 16337
imp 16338 89
imp 16339 89
imp 15561 16340
imp 16341 89
imp 699 14676
imp 683 16343
all 16344
all 16345
imp 16346 89
imp 16342 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
s 15688
* 427 364
+ 16354 17
* 16353 16355
+ 364 16356
= 16357 462
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
imp 460 16362
imp 16363 89
* 15021 112
s 16365
* 15020 519
+ 16367 127
* 16366 16368
+ 519 16369
= 16370 521
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
imp 518 16375
imp 16376 89
imp 528 16377
imp 511 16378
all 16379
all 16380
imp 16381 89
imp 16364 16382
imp 16383 89
s 308
* 302 127
+ 16386 5
* 16385 16387
+ 127 16388
spec 16350 16389 2218
= 25 427
imp 16391 89
all 16392
imp 16393 89
imp 121 9925
spec 175 5 2218
spec 16395 302 16396
= 128 427
imp 16398 89
all 16399
imp 16400 89
imp 13333 89
all 16402
imp 16403 89
imp 13216 121
imp 13332 16405
= 128 17
imp 16407 89
all 16408
imp 16409 89
imp 108 635
imp 16410 16411
all 16412
spec 125 5 2218
spec 16413 112 16414
spec 16406 302 16415
mp 16404 16416 2218
+ 9613 1
= 16418 427
imp 16419 89
all 16420
imp 16421 89
= 128 9613
imp 16423 89
all 16424
imp 16425 89
* 51 364
= 12633 16427
imp 16428 89
all 16429
imp 16430 89
+ 16427 1
= 16432 5
imp 16433 89
all 16434
imp 16435 89
imp 16436 13216
imp 16431 16437
= 1030 17
imp 16439 89
all 16440
imp 16441 89
imp 108 14485
imp 16442 16443
all 16444
spec 125 112 2218
spec 16445 4240 16446
spec 16438 302 16447
= 112 4240
imp 2474 13216
spec 110 112 2218
spec 16450 4240 16451
= 1 9613
spec 56 112 2218
refl 4240
law 16455
subst 16453 4240 112 16454 16456
mp 16449 16452 16457
mp 16426 16448 16458
= 128 127
imp 16460 89
all 16461
imp 16462 89
= 216 283
imp 16464 89
all 16465
imp 16466 89
= 216 561
imp 16468 89
all 16469
imp 16470 89
= 16432 568
imp 16472 89
all 16473
imp 16474 89
imp 13216 16475
imp 16471 16476
= 216 563
imp 16478 89
all 16479
imp 16480 89
+ 4237 1
= 16482 926
imp 16483 89
all 16484
imp 16485 89
imp 108 16486
imp 16481 16487
all 16488
= 16482 148
imp 16490 89
all 16491
imp 16492 89
imp 108 16493
imp 493 16494
all 16495
all 16496
spec 157 51 2218
spec 16497 168 16498
spec 16489 112 16499
spec 16477 112 16500
spec 220 17 2218
mp 16467 16501 16502
spec 92 112 2218
mp 16463 16503 16504
mp 16422 16459 16505
mp 16401 16417 16506
mp 16394 16397 16507
mp 460 2218 16508
* 1 16387
+ 16510 127
* 16511 303
+ 16512 5
= 16389 16513
spec 16359 16511 2218
s 470
* 16516 16355
+ 364 16517
* 1 16355
+ 16519 364
* 16520 428
+ 16521 17
= 16518 16522
s 15562
* 10898 512
+ 16525 5
* 16524 16526
+ 512 16527
* 1 16526
+ 16529 512
* 16530 10899
+ 16531 5
= 16528 16532
all 16533
s 15581
* 15020 17
+ 16536 5
* 16535 16537
+ 17 16538
* 1 16537
+ 16540 17
* 16541 15021
+ 16542 5
= 16539 16543
all 16544
all 16545
spec 455 302 2218
spec 16546 127 16547
spec 16534 5 16548
spec 16523 1 16549
mp 16514 16515 16550
intro 16551
mp 16361 16509 16552
intro 16553
mp 16364 2218 16554
= 15628 16369
imp 16556 89
all 16557
imp 16558 89
* 11131 1
= 16560 5
imp 16561 89
all 16562
imp 16563 89
+ 690 5
= 16565 11137
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
imp 11135 16570
imp 16571 89
imp 16564 16572
imp 11144 16573
+ 16525 112
* 16303 16575
= 169 14209
imp 16577 89
all 16578
imp 16579 89
+ 14214 17
= 779 16581
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
imp 16580 16586
imp 16587 89
* 14209 1
= 16589 5
imp 16590 89
all 16591
imp 16592 89
+ 779 5
= 16594 16581
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 16580 16599
imp 16600 89
imp 16593 16601
imp 16588 16602
all 16603
= 169 14787
imp 16605 89
all 16606
imp 16607 89
+ 14792 17
= 2631 16609
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
imp 16608 16614
imp 16615 89
* 14787 1
= 16617 5
imp 16618 89
all 16619
imp 16620 89
+ 2631 5
= 16622 16609
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 16608 16627
imp 16628 89
imp 16621 16629
imp 16616 16630
all 16631
all 16632
= 2675 462
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
imp 460 16638
imp 16639 89
= 13055 462
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
imp 460 16645
imp 16646 89
imp 474 16647
imp 16640 16648
all 16649
all 16650
all 16651
spec 488 512 2218
spec 16652 364 16653
spec 16633 5 16654
spec 16604 1 16655
spec 16574 16576 16656
mp 528 16657 2218
= 15628 16366
imp 16659 89
all 16660
imp 16661 89
* 829 519
s 16663
* 16664 127
s 16665
= 16560 16666
imp 16667 89
all 16668
imp 16669 89
* 16666 5
= 16560 16671
imp 16672 89
all 16673
imp 16674 89
imp 16670 16675
= 16589 17
imp 16677 89
all 16678
imp 16679 89
= 16589 69
imp 16681 89
all 16682
imp 16683 89
imp 16680 16684
all 16685
spec 249 11232 2218
spec 16686 16303 16687
spec 16676 16575 16688
= 7 512
imp 16690 89
all 16691
imp 16692 89
* 6 519
s 16694
* 16695 1
= 16696 16666
imp 16697 89
all 16698
imp 16699 89
imp 16693 16700
spec 16701 5 2218
mp 511 16702 2218
mp 16662 16689 16703
mp 16559 16658 16704
intro 16705
intro 16706
gen 16707
gen 16708
mp 16381 16555 16709
intro 16710
mp 16384 16390 16711
intro 16712
mp 16352 2218 16713
intro 16714
gen 16715
mp 16311 16334 16716
intro 16717
dne 16718
intro 16719
intro 16720
intro 16721
gen 16722
gen 16723
gen 16724
gen 16725
mp 552 16296 16726
intro 16727
mp 460 2218 2218
intro 16729
intro 16730
mp 468 2218 16731
intro 16732
dne 16733
mp 460 2218 16734
mp 466 2218 2218
intro 16736
intro 16737
mp 468 2218 16738
intro 16739
dne 16740
= 13401 16335
imp 16742 89
all 16743
imp 16744 89
= 15562 17
imp 16746 89
all 16747
+ 519 112
+ 15026 127
= 16749 16750
imp 16751 89
all 16752
imp 16753 89
* 8 10899
+ 16755 112
= 13401 16756
spec 16752 8 2218
* 18 15021
+ 16759 127
= 13197 16760
* 5 10899
+ 16762 112
subst 4992 512 16763 2218 5392
* 17 15021
+ 16765 127
+ 16766 1
= 16767 16760
* 15021 5
= 1 16769
refl 15562
law 16771
subst 16770 15562 17 2218 16772
subst 2479 17 15562 16773 2483
+ 16766 16769
= 16775 1
* 1 4341
* 5 4341
+ 1485 112
+ 16778 16779
+ 5 16780
+ 2967 16781
+ 16777 16782
+ 1 16783
= 1 16760
= 16760 1
+ 16778 1485
+ 5 16787
+ 2967 16788
+ 16777 16789
+ 1 16790
+ 16791 112
* 5 10588
* 17 10588
+ 16794 6555
+ 17 16795
+ 1611 16796
+ 16793 16797
+ 5 16798
+ 16799 127
= 16800 1
+ 16790 112
+ 1 16802
+ 16798 127
+ 5 16804
= 16805 8
= 16804 1
+ 16789 112
+ 16777 16808
+ 16797 127
+ 16793 16810
+ 16793 1
= 16811 16812
= 16810 1
+ 16788 112
+ 2967 16815
+ 16796 127
+ 1611 16817
+ 1611 1
= 16818 16819
= 16817 1
+ 16787 112
+ 5 16822
+ 16795 127
+ 17 16824
= 16825 25
+ 16795 1
+ 6555 1
+ 16794 16828
= 16827 16829
* 112 10640
+ 16831 5
+ 16832 1
+ 16831 8
= 16833 16834
all 16835
spec 23 16778 2218
spec 16836 1485 16837
spec 16830 112 16838
refl 16823
law 16840
subst 16826 16822 16780 16839 16841
+ 16796 1
+ 17 16827
= 16843 16844
+ 112 8
= 159 16846
all 16847
spec 23 5 2218
spec 16848 16787 16849
spec 16845 112 16850
subst 16821 16823 16781 16842 16851
refl 16816
law 16853
subst 16820 16815 16781 16852 16854
+ 16797 1
+ 1611 16843
= 16856 16857
+ 2970 5
+ 16859 1
+ 2970 8
= 16860 16861
all 16862
spec 23 2967 2218
spec 16863 16788 16864
spec 16858 112 16865
subst 16814 16816 16782 16855 16866
refl 16809
law 16868
subst 16813 16808 16782 16867 16869
+ 16798 1
+ 16793 16856
= 16871 16872
* 17 10640
+ 16874 5
+ 16875 1
+ 16874 8
= 16876 16877
all 16878
spec 23 16777 2218
spec 16879 16789 16880
spec 16873 112 16881
subst 16807 16809 16783 16870 16882
refl 16803
law 16884
subst 16806 16802 16783 16883 16885
+ 16799 1
+ 5 16871
= 16887 16888
spec 23 1 2218
spec 22 16790 16890
spec 16889 112 16891
subst 16801 16803 16784 16886 16892
= 16760 15724
= 16759 1
+ 4341 364
+ 51 16896
* 13 16897
+ 5 17
+ 10588 512
+ 51 16900
* 16899 16901
= 16902 1
+ 16777 2967
+ 1 16904
+ 16905 16788
+ 16793 1611
+ 5 16907
+ 16908 16796
= 16909 1
+ 16904 16788
+ 1 16911
+ 16907 16796
+ 5 16913
= 16914 8
+ 16907 1
+ 16793 16819
= 16916 16917
spec 16879 2967 16880
spec 16918 16788 16919
refl 16912
law 16921
subst 16915 16911 16790 16920 16922
+ 16908 1
+ 5 16916
= 16924 16925
spec 22 16904 16890
spec 16926 16788 16927
subst 16910 16912 16791 16923 16928
* 1 16897
* 5 16897
+ 16930 16931
* 5 16901
* 17 16901
+ 16933 16934
= 16935 1
+ 16905 16931
+ 16908 16934
= 16938 16924
= 16934 1
* 5 51
* 5 16896
+ 16941 16942
* 17 51
* 17 16900
+ 16944 16945
= 16946 1
+ 5 16942
+ 17 16945
= 16949 25
+ 10588 1
* 17 16951
+ 16794 70
= 16952 16953
* 112 8
+ 148 238
= 16955 16956
all 16957
spec 74 5 2218
spec 16958 4341 16959
spec 16954 364 16960
refl 16948
law 16962
subst 16950 16942 16787 16961 16963
+ 1 16945
= 16946 16965
spec 53 5 2218
refl 16943
law 16968
subst 16966 16941 5 16967 16969
subst 16947 16948 16788 16964 16970
* 17 216
+ 16944 70
= 16972 16973
spec 16958 51 16959
spec 16974 16896 16975
subst 16940 16943 16788 16971 16976
refl 16937
law 16978
subst 16939 16931 16788 16977 16979
+ 1 16934
= 16935 16981
= 16933 1
* 1 16896
+ 52 16984
* 5 16900
+ 16941 16986
= 16987 1
+ 1 16984
+ 5 16986
= 16990 8
* 5 16951
+ 16793 59
= 16992 16993
spec 74 1 2218
spec 73 4341 16995
spec 16994 364 16996
refl 16989
law 16998
subst 16991 16984 16904 16997 16999
+ 1 16986
= 16987 17001
spec 53 1 2218
refl 16985
law 17004
subst 17002 52 1 17003 17005
subst 16988 16989 16905 17000 17006
* 5 216
+ 16941 59
= 17008 17009
spec 73 51 16995
spec 17010 16896 17011
subst 16983 16985 16905 17007 17012
refl 16932
law 17014
subst 16982 16930 16905 17013 17015
subst 16936 16937 16906 16980 17016
* 16899 1
+ 59 70
= 17018 17019
spec 80 1 2218
spec 79 5 17021
spec 17020 16897 17022
subst 16903 16932 16906 17017 17023
subst 16903 16906 16791 16929 17024
* 13 10899
* 16899 15021
= 17027 17018
= 15021 1
+ 16896 51
+ 16900 51
= 17031 1
+ 51 364
+ 4341 17033
+ 10588 216
+ 51 16951
= 17035 17036
+ 10640 8
+ 10640 1
+ 5 17039
= 17038 17040
all 17041
spec 34 4341 2218
spec 17042 51 17043
spec 17037 364 17044
+ 364 51
+ 4341 17046
+ 512 51
+ 10588 17048
= 17049 16951
+ 1 512
= 1030 17051
spec 15 364 2218
spec 17052 51 17053
refl 17047
law 17055
subst 17050 17046 17033 17054 17056
+ 16900 1
+ 10588 1030
= 17058 17059
+ 10640 5
+ 17061 1
= 17062 17038
all 17063
spec 23 4341 2218
spec 17064 364 17065
spec 17060 51 17066
subst 17032 17047 17034 17057 17067
subst 17032 17034 16897 17045 17068
s 16896
= 1 17031
+ 16896 0
s 17072
+ 16900 0
s 17074
= 17075 193
add0 16896
law 17077
refl 17073
law 17079
subst 17076 17072 16896 17078 17080
addS 16896 0
law 17082
subst 17032 17073 17070 17081 17083
refl 17030
law 17085
subst 17071 17030 17070 17084 17086
= 15021 193
= 15020 1
+ 51 127
* 17090 364
* 17033 512
= 17092 1
+ 364 4341
spec 17052 4341 17053
+ 16427 4341
* 51 512
+ 17097 10588
+ 1 10588
= 17098 17099
spec 56 364 2218
refl 17096
law 17102
subst 17100 16427 364 17101 17103
* 17033 1
+ 55 4009
= 17105 17106
spec 4268 127 4269
spec 17107 364 17108
subst 17093 17096 17094 17104 17109
subst 17093 17094 16896 17095 17110
= 15020 3337
= 563 1
+ 127 51
= 12633 15727
spec 15 127 2218
spec 17115 51 17116
= 1 17046
= 17046 1
+ 127 0
s 17120
+ 364 0
s 17122
= 17123 193
add0 127
law 17125
refl 17121
law 17127
subst 17124 17120 127 17126 17128
addS 127 0
law 17130
subst 17119 17121 561 17129 17131
refl 17114
law 17133
subst 17118 17114 561 17132 17134
subst 17113 17114 17090 17117 17135
refl 10898
law 17137
subst 17112 561 17090 17136 17138
subst 17089 17091 16896 17111 17139
refl 10899
law 17141
subst 17088 10898 16896 17140 17142
subst 17029 17070 17030 17087 17143
subst 17029 17030 16897 17069 17144
refl 17026
law 17146
subst 17028 10899 16897 17145 17147
= 16759 15026
spec 16278 1 16279
refl 16755
law 17151
subst 17149 8 13 17150 17152
subst 16895 17026 16898 17148 17153
subst 16895 16898 16791 17025 17154
refl 16756
law 17156
subst 16894 16755 16791 17155 17157
subst 16786 16792 16784 16893 17158
subst 16785 16756 16784 17159 17157
+ 16781 16905
+ 6555 127
+ 16794 17162
+ 17 17163
+ 17164 16908
= 17165 1
+ 2967 16780
+ 16777 17167
+ 1 17168
+ 5 17169
+ 1611 17163
+ 16793 17171
+ 5 17172
+ 17 17173
= 17174 1
+ 5 17168
+ 1 17176
+ 17 17172
+ 5 17178
= 17179 8
= 17178 1
+ 5 17167
+ 16777 17182
+ 17 17171
+ 16793 17184
= 17185 16812
+ 17 16819
+ 1611 25
= 17187 17188
+ 5 113
= 16846 17190
all 17191
spec 34 5 2218
spec 17192 2967 17193
spec 17189 16780 17194
refl 17183
law 17196
subst 17186 17182 16782 17195 17197
+ 17 16812
+ 16793 25
= 17199 17200
spec 17192 16777 17193
spec 17201 17167 17202
subst 17181 17183 16783 17198 17203
refl 17177
law 17205
subst 17180 17176 16783 17204 17206
spec 17192 1 17193
spec 32 17168 17208
subst 17175 17177 16784 17207 17209
+ 16780 16905
+ 5 17211
+ 17163 16908
+ 17 17213
= 17214 25
= 17213 1
+ 2967 16779
+ 16777 17217
+ 1 17218
+ 16778 17219
+ 1611 17162
+ 16793 17221
+ 5 17222
+ 16794 17223
= 17224 1
+ 16778 17218
+ 1 17226
+ 16794 17222
+ 5 17228
= 17229 8
= 17228 1
+ 16778 17217
+ 16777 17232
+ 16794 17221
+ 16793 17234
= 17235 16812
+ 16794 16819
+ 16794 1
+ 1611 17238
= 17237 17239
+ 16831 1
+ 5 17241
= 16834 17242
all 17243
spec 34 16778 2218
spec 17244 2967 17245
spec 17240 16779 17246
refl 17233
law 17248
subst 17236 17232 17167 17247 17249
+ 16794 16812
+ 16793 17238
= 17251 17252
spec 17244 16777 17245
spec 17253 17217 17254
subst 17231 17233 17168 17250 17255
refl 17227
law 17257
subst 17230 17226 17168 17256 17258
+ 16794 8
+ 5 17238
= 17260 17261
spec 17244 1 17245
spec 17262 17218 17263
subst 17225 17227 17169 17259 17264
+ 16779 16905
+ 16778 17266
+ 17162 16908
+ 16794 17268
= 17269 17238
= 17268 1
+ 2967 112
+ 16777 17272
+ 1 17273
+ 1485 17274
+ 1611 127
+ 16793 17276
+ 5 17277
+ 6555 17278
= 17279 1
+ 1485 17273
+ 1 17281
+ 6555 17277
+ 5 17283
= 17284 8
= 17283 1
+ 1485 17272
+ 16777 17287
+ 6555 17276
+ 16793 17289
= 17290 16812
+ 6555 16819
+ 1611 16828
= 17292 17293
+ 6239 8
+ 6239 1
+ 5 17296
= 17295 17297
all 17298
spec 34 1485 2218
spec 17299 2967 17300
spec 17294 112 17301
refl 17288
law 17303
subst 17291 17287 17217 17302 17304
+ 6555 16812
+ 16793 16828
= 17306 17307
spec 17299 16777 17300
spec 17308 17272 17309
subst 17286 17288 17218 17305 17310
refl 17282
law 17312
subst 17285 17281 17218 17311 17313
+ 6555 8
+ 5 16828
= 17315 17316
spec 17299 1 17300
spec 17317 17273 17318
subst 17280 17282 17219 17314 17319
+ 112 16905
+ 1485 17321
+ 127 16908
+ 6555 17323
= 17324 16828
= 17323 1
+ 112 16904
+ 1 17327
+ 127 16907
+ 5 17329
= 17330 8
= 17329 1
+ 112 2967
+ 16777 17333
+ 127 1611
+ 16793 17335
= 17336 16812
= 128 15724
spec 15 112 2218
spec 17338 2967 17339
refl 17334
law 17341
subst 17337 17333 17272 17340 17342
+ 127 16812
+ 16793 128
= 17344 17345
+ 364 8
+ 5 12633
= 17347 17348
all 17349
spec 34 112 2218
spec 17350 16777 17351
spec 17346 2967 17352
subst 17332 17334 17273 17343 17353
refl 17328
law 17355
subst 17331 17327 17273 17354 17356
+ 127 8
+ 5 128
= 17358 17359
spec 17350 1 17351
spec 17360 16904 17361
subst 17326 17328 17274 17357 17362
refl 17322
law 17364
subst 17325 17321 17274 17363 17365
+ 17162 1
+ 6555 128
= 17367 17368
+ 6239 5
+ 17370 1
= 17371 17295
all 17372
spec 23 1485 2218
spec 17373 112 17374
spec 17369 16905 17375
subst 17271 17322 17275 17366 17376
subst 17271 17275 17219 17320 17377
refl 17267
law 17379
subst 17270 17266 17219 17378 17380
+ 17163 1
+ 16794 17367
= 17382 17383
spec 16836 16779 16837
spec 17384 16905 17385
subst 17216 17267 17220 17381 17386
subst 17216 17220 17169 17265 17387
refl 17212
law 17389
subst 17215 17211 17169 17388 17390
+ 17164 1
+ 17 17382
= 17392 17393
spec 16848 16780 16849
spec 17394 16905 17395
subst 17166 17212 17170 17391 17396
subst 17166 17170 16784 17210 17397
+ 16781 15562
+ 17164 16769
= 17400 17392
= 16769 1
* 16897 1
* 16901 5
= 17404 1
* 16896 1
+ 55 17406
* 16900 5
+ 719 17408
= 17409 1
+ 1 17406
+ 5 17408
= 17412 8
= 17408 1
+ 4345 4009
* 10588 5
+ 17416 4029
= 17417 1
+ 16777 4009
+ 16793 4029
= 17420 16812
* 512 1
= 17422 3337
spec 66 364 2218
spec 17423 1 17424
refl 17419
law 17426
subst 17421 4009 2967 17425 17427
+ 1 4029
= 17417 17429
= 17416 1
* 127 2967
* 364 1611
= 17433 1
* 3973 364
* 1485 1
* 5 4009
= 17436 17437
spec 86 1 2218
spec 85 127 17439
spec 17438 364 17440
* 3957 364
* 3984 512
= 17443 3337
spec 4019 1 4020
refl 17442
law 17446
subst 17444 3957 3973 17445 17447
= 1 17443
spec 4033 1 4034
spec 3987 364 17450
subst 17449 17442 17432 17451 17447
subst 17434 17442 17435 17448 17452
subst 17434 17435 16777 17441 17453
* 364 4029
= 17455 4009
refl 4346
law 17457
subst 17456 4009 2967 17425 17458
* 10588 1
* 364 17422
= 17460 17461
spec 4033 364 4034
spec 17462 1 17463
subst 17431 4346 17432 17459 17464
subst 17431 17432 16777 17454 17465
refl 17415
law 17467
subst 17430 4345 16777 17466 17468
subst 17418 17419 16904 17428 17469
* 16900 1
+ 17460 17422
= 17471 17472
* 17061 1
* 10640 1
+ 17475 59
= 17474 17476
all 17477
spec 80 4341 2218
spec 17478 364 17479
spec 17473 1 17480
subst 17414 17415 16904 17470 17481
refl 17411
law 17483
subst 17413 17406 16904 17482 17484
+ 1 17408
= 17409 17486
spec 56 1 2218
refl 17407
law 17489
subst 17487 55 1 17488 17490
subst 17410 17411 16905 17485 17491
* 16901 1
+ 55 17471
= 17493 17494
spec 4268 16896 4269
spec 17495 1 17496
subst 17405 17407 16905 17492 17497
= 16769 64
subst 17499 10899 16897 17145 16772
subst 17402 17403 16905 17498 17500
refl 17399
law 17502
subst 17401 15562 16905 17501 17503
+ 1 16769
= 16775 17505
= 16766 1
= 16766 15724
= 16765 1
= 16765 70
refl 16762
law 17511
subst 17510 10899 16897 17145 17512
subst 17509 16931 16788 16977 17513
refl 16763
law 17515
subst 17508 16762 16788 17514 17516
subst 17507 16815 16781 16852 17517
+ 16763 15562
refl 17519
law 17520
subst 17506 16763 16781 17518 17521
subst 16776 17399 17161 17504 17522
subst 16776 17161 16784 17398 17523
subst 16776 16784 16756 17160 17524
subst 16768 15562 17 16774 17525
subst 16761 16763 512 16764 17526
mp 16757 16758 17527
intro 17528
mp 16754 2218 17529
intro 17530
gen 17531
mp 16748 2218 17532
intro 17533
dne 17534
mp 16745 2218 17535
intro 17536
gen 17537
mp 465 16741 17538
intro 17539
dne 17540
mp 479 16735 17541
intro 17542
intro 17543
intro 17544
gen 17545
gen 17546
gen 17547
gen 17548
gen 17549
mp 489 16728 17550
intro 17551
+ 3969 17
* 666 17553
+ 112 17554
= 17555 1
* 1 2039
* 1 3954
* 17 2671
* 1 17559
+ 17 3954
+ 5 17561
+ 17560 17562
+ 17558 17563
+ 17557 17564
+ 64 17565
* 5 17553
+ 17567 112
* 17568 561
+ 17569 17
= 1 17570
= 17570 1
+ 17560 17561
+ 17558 17573
+ 17557 17574
+ 64 17575
+ 17576 5
* 5 4006
* 5 963
+ 112 963
+ 3847 17580
+ 17579 17581
+ 17578 17582
+ 877 17583
+ 17584 17
= 17585 1
+ 17575 5
+ 64 17587
+ 17583 17
+ 877 17589
+ 877 1
= 17590 17591
= 17589 1
+ 17574 5
+ 17557 17594
+ 17582 17
+ 17578 17596
+ 17578 1
= 17597 17598
= 17596 1
+ 17573 5
+ 17558 17601
+ 17581 17
+ 17579 17603
+ 17579 1
= 17604 17605
= 17603 1
+ 17561 5
+ 17560 17608
+ 17580 17
+ 3847 17610
+ 3847 1
= 17611 17612
= 17610 1
+ 5 3954
+ 17 17615
+ 112 25
+ 17 113
= 17617 17618
all 17360
spec 34 17 2218
spec 17620 5 17621
spec 17619 3954 17622
+ 3954 5
+ 17 17624
+ 963 17
+ 112 17626
= 17627 113
+ 963 1
+ 1 963
= 17629 17630
spec 15 3954 2218
spec 17631 5 17632
refl 17625
law 17634
subst 17628 17624 17615 17633 17635
+ 17580 1
+ 112 17629
= 17637 17638
+ 14546 1
= 17640 17358
all 17641
spec 23 17 2218
spec 17642 3954 17643
spec 17639 5 17644
subst 17614 17625 17616 17636 17645
subst 17614 17616 17562 17623 17646
refl 17609
law 17648
subst 17613 17608 17562 17647 17649
+ 17581 1
+ 3847 17637
= 17651 17652
+ 3854 5
+ 17654 1
+ 3854 8
= 17655 17656
all 17657
spec 23 17560 2218
spec 17658 17561 17659
spec 17653 5 17660
subst 17607 17609 17563 17650 17661
refl 17602
law 17663
subst 17606 17601 17563 17662 17664
+ 17582 1
+ 17579 17651
= 17666 17667
* 17 4341
+ 17669 5
+ 17670 1
+ 17669 8
= 17671 17672
all 17673
spec 23 17558 2218
spec 17674 17573 17675
spec 17668 5 17676
subst 17600 17602 17564 17665 17677
refl 17595
law 17679
subst 17599 17594 17564 17678 17680
+ 17583 1
+ 17578 17666
= 17682 17683
* 17 1549
+ 17685 5
+ 17686 1
+ 17685 8
= 17687 17688
all 17689
spec 23 17557 2218
spec 17690 17574 17691
spec 17684 5 17692
subst 17593 17595 17565 17681 17693
refl 17588
law 17695
subst 17592 17587 17565 17694 17696
+ 17584 1
+ 877 17682
= 17698 17699
+ 17624 1
+ 3954 8
= 17701 17702
all 17703
spec 23 64 2218
spec 17704 17575 17705
spec 17700 5 17706
subst 17586 17588 17566 17697 17707
= 17570 42
= 17569 1
+ 17558 17
+ 64 17711
+ 51 112
* 17712 17713
+ 17579 112
+ 877 17715
* 17716 17090
= 17717 1
+ 64 17557
+ 17719 17574
+ 877 17578
+ 17721 1
+ 877 17598
= 17722 17723
spec 17704 17557 17705
spec 17724 17574 17725
* 64 17713
* 17711 17713
+ 17727 17728
* 877 17090
* 17715 17090
+ 17730 17731
= 17732 1
+ 17719 17728
+ 17721 17731
= 17735 17722
= 17731 1
+ 17558 17560
+ 17738 17561
+ 17579 3847
+ 17740 1
+ 17579 17612
= 17741 17742
spec 17674 17560 17675
spec 17743 17561 17744
* 17558 17713
* 17 17713
+ 17746 17747
* 17579 17090
* 112 17090
+ 17749 17750
= 17751 1
+ 17738 17747
+ 17740 17750
= 17754 17741
= 17750 1
+ 16944 3954
+ 4425 963
= 17758 17630
spec 53 17 2218
refl 17757
law 17761
subst 17759 16944 17 17760 17762
* 112 216
+ 4425 238
= 17764 17765
* 127 8
+ 3960 3957
= 17767 17768
all 17769
spec 74 17 2218
spec 17770 51 17771
spec 17766 112 17772
subst 17756 17757 17561 17763 17773
refl 17753
law 17775
subst 17755 17747 17561 17774 17776
+ 1 17750
= 17751 17778
= 17749 1
* 17558 51
* 17558 112
+ 17781 17782
* 17579 51
* 17579 127
+ 17784 17785
= 17786 1
+ 17558 17782
+ 17579 17785
= 17789 17605
= 17785 1
* 3954 112
* 1 17792
* 5 4344
= 17794 59
spec 3959 112 3966
refl 17793
law 17797
subst 17795 17792 17559 17796 17798
* 17579 1
* 5 3956
= 17800 17801
spec 85 3954 17439
spec 17802 112 17803
subst 17791 17793 17560 17799 17804
refl 17788
law 17806
subst 17790 17782 17560 17805 17807
+ 1 17785
= 17786 17809
spec 53 17558 2218
refl 17783
law 17812
subst 17810 17781 17558 17811 17813
subst 17787 17788 17738 17808 17814
* 17579 216
+ 17784 17800
= 17816 17817
* 17669 8
* 17669 5
* 17669 1
+ 17820 17821
= 17819 17822
all 17823
spec 74 17558 2218
spec 17824 51 17825
spec 17818 112 17826
subst 17780 17783 17738 17815 17827
refl 17748
law 17829
subst 17779 17746 17738 17828 17830
subst 17752 17753 17739 17777 17831
* 17715 1
+ 17800 238
= 17833 17834
* 17670 1
+ 17821 59
= 17836 17837
all 17838
spec 80 17558 2218
spec 17839 17 17840
spec 17835 17713 17841
subst 17737 17748 17739 17832 17842
subst 17737 17739 17574 17745 17843
refl 17734
law 17845
subst 17736 17728 17574 17844 17846
+ 1 17731
= 17732 17848
= 17730 1
* 64 51
* 64 112
+ 17851 17852
* 877 51
* 877 127
+ 17854 17855
= 17856 1
+ 64 17852
+ 877 17855
= 17859 17591
* 877 1
* 5 70
= 17861 17862
spec 85 5 17439
spec 17863 112 17864
refl 17858
law 17866
subst 17860 17852 17557 17865 17867
+ 1 17855
= 17856 17869
spec 53 64 2218
refl 17853
law 17872
subst 17870 17851 64 17871 17873
subst 17857 17858 17719 17868 17874
* 877 216
+ 17854 17861
= 17876 17877
* 3954 8
* 3954 5
* 3954 1
+ 17880 17881
= 17879 17882
all 17883
spec 74 64 2218
spec 17884 51 17885
spec 17878 112 17886
subst 17850 17853 17719 17875 17887
refl 17729
law 17889
subst 17849 17727 17719 17888 17890
subst 17733 17734 17720 17847 17891
* 17716 1
+ 17861 17833
= 17893 17894
* 17624 1
+ 17881 59
= 17896 17897
all 17898
spec 80 64 2218
spec 17899 17711 17900
spec 17895 17713 17901
subst 17718 17729 17720 17892 17902
subst 17718 17720 17576 17726 17903
* 17712 283
* 17716 561
= 17906 17893
= 561 1
+ 112 51
spec 17338 51 17339
= 1 17114
= 17114 1
+ 112 0
s 17913
= 17121 193
add0 112
law 17916
refl 17914
law 17918
subst 17915 17913 112 17917 17919
addS 112 0
law 17921
subst 17912 17914 283 17920 17922
refl 17909
law 17924
subst 17911 17909 283 17923 17925
subst 17908 17909 17713 17910 17926
refl 17905
law 17928
subst 17907 283 17713 17927 17929
* 1 561
= 17569 17931
= 17568 1
+ 64 17558
+ 17934 17
+ 877 17579
+ 17936 1
+ 877 17605
= 17937 17938
spec 17704 17558 17705
spec 17939 17 17940
= 17568 13197
= 17567 1
* 1 17615
* 5 25
+ 877 59
= 17945 17946
spec 73 5 16995
spec 17947 3954 17948
= 17567 59
= 17553 1
= 17553 42
refl 445
law 17953
subst 17952 348 3954 3976 17954
subst 17951 17624 17615 17633 17955
refl 448
law 17957
subst 17950 445 17615 17956 17958
subst 17943 17944 17934 17949 17959
refl 449
law 17961
subst 17942 448 17934 17960 17962
subst 17933 17935 17712 17941 17963
refl 450
law 17965
subst 17932 449 17712 17964 17966
subst 17710 17905 17714 17930 17967
subst 17710 17714 17576 17904 17968
refl 451
law 17970
subst 17709 450 17576 17969 17971
subst 17572 17577 17566 17708 17972
subst 17571 451 17566 17973 17971
+ 17560 17615
+ 17558 17975
+ 17557 17976
+ 64 17977
+ 17 17978
+ 17 963
+ 3847 17980
+ 17579 17981
+ 17578 17982
+ 877 17983
+ 112 17984
= 17985 1
+ 17 17977
+ 64 17987
+ 112 17983
+ 877 17989
= 17990 17591
= 17989 1
+ 17 17976
+ 17557 17993
+ 112 17982
+ 17578 17995
= 17996 17598
= 17995 1
+ 17 17975
+ 17558 17999
+ 112 17981
+ 17579 18001
= 18002 17605
= 18001 1
+ 17560 17616
+ 112 17980
+ 3847 18006
= 18007 17612
refl 18005
law 18009
subst 18008 17616 17562 17623 18010
+ 112 17612
+ 3847 113
= 18012 18013
spec 17620 17560 17621
spec 18014 17615 18015
subst 18004 18005 17563 18011 18016
refl 18000
law 18018
subst 18003 17999 17563 18017 18019
+ 112 17605
+ 17579 113
= 18021 18022
spec 17620 17558 17621
spec 18023 17975 18024
subst 17998 18000 17564 18020 18025
refl 17994
law 18027
subst 17997 17993 17564 18026 18028
+ 112 17598
+ 17578 113
= 18030 18031
spec 17620 17557 17621
spec 18032 17976 18033
subst 17992 17994 17565 18029 18034
refl 17988
law 18036
subst 17991 17987 17565 18035 18037
+ 112 17591
+ 877 113
= 18039 18040
spec 17620 64 17621
spec 18041 17977 18042
subst 17986 17988 17566 18038 18043
= 17555 113
= 17554 1
+ 1 1996
+ 51 18047
* 18048 17615
+ 5 2987
+ 51 18050
* 18051 17980
= 18052 1
+ 17557 17738
+ 64 18054
+ 17615 18055
+ 17578 17740
+ 877 18057
+ 17980 18058
= 18059 1
+ 17560 3954
+ 17558 18061
+ 17557 18062
+ 64 18063
+ 5 18064
+ 3847 963
+ 17579 18066
+ 17578 18067
+ 877 18068
+ 17 18069
= 18070 1
+ 5 18063
+ 64 18072
+ 17 18068
+ 877 18074
= 18075 17591
= 18074 1
+ 5 18062
+ 17557 18078
+ 17 18067
+ 17578 18080
= 18081 17598
= 18080 1
+ 5 18061
+ 17558 18084
+ 17 18066
+ 17579 18086
= 18087 17605
+ 17 17612
+ 3847 25
= 18089 18090
spec 17192 17560 17193
spec 18091 3954 18092
refl 18085
law 18094
subst 18088 18084 17975 18093 18095
+ 17 17605
+ 17579 25
= 18097 18098
spec 17192 17558 17193
spec 18099 18061 18100
subst 18083 18085 17976 18096 18101
refl 18079
law 18103
subst 18082 18078 17976 18102 18104
+ 17 17598
+ 17578 25
= 18106 18107
spec 17192 17557 17193
spec 18108 18062 18109
subst 18077 18079 17977 18105 18110
refl 18073
law 18112
subst 18076 18072 17977 18111 18113
+ 17 17591
+ 877 25
= 18115 18116
spec 17192 64 17193
spec 18117 18063 18118
subst 18071 18073 17978 18114 18119
+ 3954 18055
+ 5 18121
+ 963 18058
+ 17 18123
= 18124 25
= 18123 1
+ 3954 18054
+ 64 18127
+ 963 18057
+ 877 18129
= 18130 17591
= 18129 1
+ 3954 17738
+ 17557 18133
+ 963 17740
+ 17578 18135
= 18136 17598
= 18135 1
+ 3954 17560
+ 17558 18139
+ 963 3847
+ 17579 18141
= 18142 17605
spec 17631 17560 17632
refl 18140
law 18145
subst 18143 18139 18061 18144 18146
+ 963 17605
+ 17579 17629
= 18148 18149
+ 4341 8
+ 4341 1
+ 5 18152
= 18151 18153
all 18154
spec 34 3954 2218
spec 18155 17558 18156
spec 18150 17560 18157
subst 18138 18140 18062 18147 18158
refl 18134
law 18160
subst 18137 18133 18062 18159 18161
+ 963 17598
+ 17578 17629
= 18163 18164
spec 18155 17557 18156
spec 18165 17738 18166
subst 18132 18134 18063 18162 18167
refl 18128
law 18169
subst 18131 18127 18063 18168 18170
+ 963 17591
+ 877 17629
= 18172 18173
spec 18155 64 18156
spec 18174 18054 18175
subst 18126 18128 18064 18171 18176
refl 18122
law 18178
subst 18125 18121 18064 18177 18179
+ 17980 1
+ 17 17629
= 18181 18182
spec 16848 3954 16849
spec 18183 18055 18184
subst 18060 18122 18065 18180 18185
subst 18060 18065 17978 18120 18186
* 51 17615
* 18047 17615
+ 18188 18189
* 51 17980
* 18050 17980
+ 18191 18192
= 18193 1
+ 17615 18189
+ 17980 18192
= 18196 18181
= 18192 1
+ 17557 17560
+ 17934 18199
+ 17578 3847
+ 17936 18201
= 18202 1
+ 17558 18199
+ 64 18204
+ 17579 18201
+ 877 18206
= 18207 17591
+ 17579 17598
+ 17578 17605
= 18209 18210
+ 17669 1
+ 5 18212
= 17672 18213
all 18214
spec 34 17558 2218
spec 18215 17557 18216
spec 18211 17560 18217
refl 18205
law 18219
subst 18208 18204 18054 18218 18220
spec 17939 18199 17940
subst 18203 18205 18055 18221 18222
* 1996 17615
+ 17944 18224
* 5 17980
* 2987 17980
+ 18226 18227
= 18228 1
+ 17934 18224
+ 17936 18227
= 18231 17937
= 18227 1
* 1996 5
* 1996 3954
+ 18234 18235
* 2987 17
* 2987 963
+ 18237 18238
= 18239 1
+ 17557 18235
+ 17578 18238
= 18242 17598
= 18238 1
* 112 3954
* 1 18245
* 5 4340
= 18247 59
= 4340 1
* 348 112
= 4350 3973
refl 18250
law 18252
subst 18251 348 3954 3976 18253
= 1 4350
spec 3983 112 3990
subst 18255 18250 18245 18256 18253
subst 18249 18250 17792 18254 18257
subst 18249 17792 17559 17796 18258
refl 18246
law 18260
subst 18248 18245 17559 18259 18261
* 2987 1
* 5 3957
= 18263 18264
spec 85 112 17439
spec 18265 3954 18266
subst 18244 18246 17560 18262 18267
refl 18241
law 18269
subst 18243 18235 17560 18268 18270
+ 1 18238
= 18239 18272
= 18237 1
* 1 148
* 5 146
= 18276 59
spec 3974 5 3975
refl 18275
law 18279
subst 18277 148 2039 18278 18280
spec 18265 5 18266
subst 18274 18275 17557 18281 18282
refl 18236
law 18284
subst 18273 18234 17557 18283 18285
subst 18240 18241 18199 18271 18286
* 2987 25
+ 18237 18263
= 18288 18289
* 2999 8
* 2999 5
+ 18292 4472
= 18291 18293
all 18294
spec 74 1996 2218
spec 18295 5 18296
spec 18290 3954 18297
subst 18233 18236 18199 18287 18298
refl 18230
law 18300
subst 18232 18224 18199 18299 18301
+ 1 18227
= 18228 18303
refl 18225
law 18305
subst 18304 17944 17934 17949 18306
subst 18229 18230 18200 18302 18307
* 18050 1
+ 59 18263
= 18309 18310
spec 79 1996 17021
spec 18311 17615 18312
subst 18198 18225 18200 18308 18313
subst 18198 18200 18055 18223 18314
refl 18195
law 18316
subst 18197 18189 18055 18315 18317
+ 1 18192
= 18193 18319
= 18191 1
* 51 3954
+ 719 18322
* 51 963
+ 4237 18324
= 18325 1
+ 5 18322
+ 17 18324
= 18328 25
spec 56 3954 2218
refl 18327
law 18331
subst 18329 18322 3954 18330 18332
+ 1 18324
= 18325 18334
refl 18323
law 18336
subst 18335 719 5 4817 18337
subst 18326 18327 17615 18333 18338
* 51 25
+ 4237 55
= 18340 18341
spec 5972 5 5973
spec 18342 3954 18343
subst 18321 18323 17615 18339 18344
refl 18190
law 18346
subst 18320 18188 17615 18345 18347
subst 18194 18195 18056 18318 18348
* 18051 1
+ 55 18309
= 18350 18351
spec 4268 18047 4269
spec 18352 17615 18353
subst 18053 18190 18056 18349 18354
subst 18053 18056 17978 18187 18355
* 18048 445
* 18051 17553
= 18358 18350
refl 18357
law 18360
subst 18359 445 17615 17956 18361
* 1 17553
= 17554 18363
= 666 1
+ 18047 51
+ 18050 51
= 18367 1
+ 51 1996
+ 1 18369
+ 5 216
= 18371 4890
spec 34 1 2218
spec 33 51 18373
spec 18372 1996 18374
+ 1996 51
+ 1 18376
+ 2987 51
+ 5 18378
= 18379 8
+ 2987 1
+ 1 2987
= 18381 18382
spec 15 1996 2218
spec 18383 51 18384
refl 18377
law 18386
subst 18380 18376 18369 18385 18387
+ 18050 1
+ 5 18381
= 18389 18390
spec 22 1996 16890
spec 18391 51 18392
subst 18368 18377 18370 18388 18393
subst 18368 18370 18048 18375 18394
s 18047
= 1 18367
+ 18047 0
s 18398
+ 18050 0
s 18400
= 18401 193
add0 18047
law 18403
refl 18399
law 18405
subst 18402 18398 18047 18404 18406
addS 18047 0
law 18408
subst 18368 18399 18396 18407 18409
refl 18366
law 18411
subst 18397 18366 18396 18410 18412
= 666 193
= 568 1
* 17713 1
* 17090 5
= 18417 1
+ 55 238
+ 719 3960
= 18420 1
+ 1 238
+ 5 3960
= 18423 8
spec 3974 1 3975
refl 18422
law 18426
subst 18424 238 1996 18425 18427
+ 1 3960
= 18420 18429
refl 18419
law 18431
subst 18430 55 1 17488 18432
subst 18421 18422 18047 18428 18433
* 17090 1
+ 55 3957
= 18435 18436
spec 4268 112 4269
spec 18437 1 18438
subst 18418 18419 18047 18434 18439
= 568 64
refl 288
law 18442
subst 18441 283 17713 17927 18443
subst 18415 18416 18047 18440 18444
refl 444
law 18446
subst 18414 288 18047 18445 18447
subst 18365 18396 18366 18413 18448
subst 18365 18366 18048 18395 18449
refl 446
law 18451
subst 18364 444 18048 18450 18452
subst 18046 18357 18049 18362 18453
subst 18046 18049 17978 18356 18454
refl 447
law 18456
subst 18045 446 17978 18455 18457
subst 17556 17979 17566 18044 18458
subst 17556 17566 451 17974 18459
gen 18460
gen 18461
gen 18462
gen 18463
mp 456 17552 18464
intro 18465
imp 423 16307
all 18467
imp 18468 89
all 18469
imp 18470 89
imp 204 18471
all 18472
spec 18472 1 2218
spec 92 1 2218
mp 92 18474 18475
intro 18476
imp 287 16307
all 18478
imp 18479 89
all 18480
imp 18481 89
imp 379 18482
imp 18472 18483
all 18484
= 7 0
imp 18486 89
all 18487
imp 18488 89
imp 18489 434
all 18490
imp 18491 89
all 18492
imp 18493 89
imp 97 18494
ind 18472
* 6 112
s 18497
* 18498 1
* 303 0
s 18500
= 18499 18501
imp 18502 89
all 18503
imp 18504 89
imp 18489 18505
all 18506
spec 18492 0 2218
spec 181 1 2218
imp 97 186
imp 737 18510
= 665 17
imp 18512 89
all 18513
imp 18514 89
imp 108 6919
imp 18515 18516
all 18517
spec 125 193 2218
spec 18518 0 18519
spec 18511 1 18520
mp 18489 18521 2218
spec 97 1 2218
mp 97 18522 18523
mp 180 18509 18524
intro 18525
dne 18526
intro 18527
gen 18528
mp 18507 18508 18529
intro 18530
intro 18531
mp 18495 18496 18532
spec 15521 5 15522
mp 102 18534 15524
mp 379 18535 2218
mp 204 2218 18536
= 7 561
imp 18538 89
all 18539
imp 18540 89
* 15021 17
s 18542
= 16317 18543
imp 18544 89
all 18545
imp 18546 89
imp 18541 18547
all 18548
imp 18549 89
all 18550
imp 18551 89
* 384 5
= 18553 16524
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
all 18558
= 113 112
imp 18560 89
all 18561
imp 18562 89
* 514 5
= 18564 16535
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 16300 18571
imp 16463 18572
imp 15019 18573
imp 15012 18574
imp 14614 15069
imp 229 18576
all 18577
* 685 5
s 16560
= 18579 18580
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
all 18585
imp 18586 89
imp 379 18587
imp 12631 18588
imp 18578 18589
imp 15065 18590
all 18591
= 216 519
imp 18593 89
all 18594
imp 18595 89
= 59 690
imp 18597 89
all 18598
imp 18599 89
imp 363 18600
imp 229 18601
all 18602
* 774 5
* 14283 1
s 18605
= 18604 18606
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
imp 379 18613
imp 375 18614
imp 18603 18615
imp 18596 18616
all 18617
all 18618
spec 400 112 2218
spec 18619 17 18620
spec 18592 17 18621
spec 18575 5 18622
mp 359 18623 2218
mp 371 18624 2218
spec 92 17 2218
mp 18563 18625 18626
mp 796 18627 2218
= 7 563
imp 18629 89
all 18630
imp 18631 89
* 16664 17
s 18633
= 16696 18634
imp 18635 89
all 18636
imp 18637 89
imp 18632 18638
all 18639
imp 18640 89
all 18641
imp 18642 89
= 7 829
imp 18644 89
all 18645
imp 18646 89
* 15274 1
* 15305 17
s 18649
= 18648 18650
imp 18651 89
all 18652
imp 18653 89
imp 18647 18654
all 18655
imp 18656 89
all 18657
imp 18658 89
* 127 18634
+ 18660 17
* 16664 18661
s 18662
= 16696 18663
imp 18664 89
all 18665
imp 18666 89
imp 18632 18667
all 18668
* 17 16524
+ 18670 1
spec 18657 18671 2218
* 774 1
= 18673 5
imp 18674 89
all 18675
imp 18676 89
s 16769
* 16366 18678
* 112 18678
+ 18680 5
* 15021 18681
s 18682
= 1 18663
* 16664 1
s 18685
* 127 18686
+ 18687 1
* 16664 18688
s 18689
* 16666 18686
= 18690 18691
* 15305 1
s 18693
* 5 18694
+ 18695 1
* 15305 18696
s 18697
* 15305 5
s 18699
* 18700 18694
= 18698 18701
all 18702
spec 411 15021 2218
spec 18703 112 18704
spec 18692 5 18705
refl 18683
law 18707
subst 18684 18683 18679 18706 18708
imp 7771 89
* 16666 18634
= 16696 18711
imp 18712 89
all 18713
imp 18714 89
* 15305 364
s 18716
= 18673 18717
imp 18718 89
all 18719
imp 18720 89
* 18717 5
= 18673 18722
imp 18723 89
all 18724
imp 18725 89
imp 18721 18726
= 16617 17
imp 18728 89
all 18729
imp 18730 89
= 16617 69
imp 18732 89
all 18733
imp 18734 89
imp 18731 18735
all 18736
* 193 512
s 18738
spec 249 18739 2218
spec 18737 16366 18740
spec 18727 18678 18741
= 7 364
imp 18743 89
all 18744
imp 18745 89
= 18648 18717
imp 18747 89
all 18748
imp 18749 89
imp 16693 18750
spec 18751 1 2218
spec 209 127 16256
spec 252 1 2218
spec 251 127 18754
mp 18632 18755 2218
mp 13221 18753 18756
mp 18710 18757 2218
mp 18746 18752 18758
mp 16700 18742 18759
mp 18715 2218 18760
intro 18761
* 15305 112
s 18763
* 18717 18764
= 18648 18765
imp 18766 89
all 18767
imp 18768 89
subst 2511 1 127 2218 2515
* 829 690
s 18771
* 18772 1
= 18773 5
imp 18774 89
all 18775
imp 18776 89
* 18678 16366
= 1 18711
* 16666 1
* 1 16666
= 18780 18781
spec 66 16366 2218
spec 18782 18678 18783
refl 18679
law 18785
subst 18779 18679 18778 18784 18786
* 14253 1
= 18788 18634
imp 18789 89
all 18790
imp 18791 89
= 18773 18764
imp 18793 89
all 18794
imp 18795 89
* 18764 5
= 18773 18797
imp 18798 89
all 18799
imp 18800 89
imp 18796 18801
* 955 779
s 18803
* 18804 1
= 18805 17
imp 18806 89
all 18807
imp 18808 89
= 18805 69
imp 18810 89
all 18811
imp 18812 89
imp 18809 18813
all 18814
spec 249 14224 2218
spec 18815 18678 18816
spec 18802 16366 18817
* 14224 17
= 18819 18678
spec 18790 17 2218
mp 18820 18821 2218
intro 18822
mp 18792 18818 18823
subst 18777 18778 18679 18787 18824
subst 18769 127 1 18770 18825
mp 18715 2218 18826
intro 18827
mp 18710 18762 18828
intro 18829
dne 18830
subst 18677 18679 18683 18709 18831
intro 18832
gen 18833
mp 18669 18672 18834
intro 18835
mp 18659 2218 18836
intro 18837
gen 18838
mp 18556 2218 18839
intro 18840
dne 18841
mp 18643 2218 18842
intro 18843
gen 18844
mp 18559 18628 18845
intro 18846
dne 18847
mp 18552 2218 18848
intro 18849
gen 18850
mp 18470 18537 18851
intro 18852
dne 18853
intro 18854
intro 18855
gen 18856
mp 18485 18533 18857
mp 18473 18477 18858
intro 18859
intro 18860
gen 18861
gen 18862
mp 443 18466 18863
intro 18864
s 148
* 17 18866
+ 18867 5
* 112 18868
s 18869
= 18870 1
* 5 2187
* 1 18872
+ 1818 877
+ 18873 18874
+ 51 18875
s 348
* 18877 18866
= 1 18878
= 18878 1
+ 51 877
+ 51 1818
* 18881 18882
+ 51 3954
+ 51 2039
* 18884 18885
= 18886 1
+ 18873 877
+ 18882 18888
* 5 17559
+ 18890 3954
+ 18885 18891
= 18892 1
+ 1818 18888
+ 51 18894
+ 2039 18891
+ 51 18896
= 18897 216
+ 18890 1
+ 2039 18899
+ 2039 1
+ 18890 18901
= 18900 18902
+ 4006 8
+ 4006 1
+ 5 18905
= 18904 18906
all 18907
spec 34 1818 2218
spec 18908 18873 18909
spec 18903 877 18910
refl 18895
law 18912
subst 18898 18894 18875 18911 18913
+ 18885 1
+ 51 18901
= 18915 18916
spec 4892 1818 4893
spec 18917 18888 18918
subst 18893 18895 18876 18914 18919
* 51 18882
* 877 18882
+ 18921 18922
* 51 18885
* 3954 18885
+ 18924 18925
= 18926 1
+ 18882 18922
+ 18885 18925
= 18929 18915
= 18925 1
+ 877 18873
+ 3954 1
+ 1 3954
= 18933 18934
spec 15 877 2218
spec 18935 18873 18936
* 877 1818
+ 17854 18938
* 3954 51
* 3954 2039
+ 18940 18941
= 18942 1
+ 877 18938
+ 3954 18941
= 18945 18933
= 18941 1
* 1 2187
* 5 18948
* 5 2671
* 17 18950
= 18951 1
* 64 2187
spec 17863 2187 17864
* 59 2187
* 69 2671
* 1 2671
= 18956 18957
= 70 1818
spec 66 5 2218
spec 18959 1 18960
refl 18955
law 18962
subst 18958 59 64 18961 18963
= 1 18956
spec 4089 1 4090
spec 84 2187 18966
subst 18965 18955 18949 18967 18963
subst 18952 18955 18953 18964 18968
subst 18952 18953 18873 18954 18969
* 17 1818
* 5 18971
* 112 2039
* 17 18973
= 18974 70
= 18973 1
* 1818 17
* 2039 1
* 5 238
= 18978 18979
spec 85 17 17439
spec 18980 17 18981
* 70 17
* 148 112
= 18984 1996
= 238 1996
spec 66 17 2218
spec 18986 1 18987
refl 18983
law 18989
subst 18985 70 1818 18988 18990
= 1 18984
spec 3964 1 3965
spec 4088 17 18993
subst 18992 18983 18971 18994 18990
subst 18976 18983 18977 18991 18995
subst 18976 18977 18948 18982 18996
refl 18972
law 18998
subst 18975 18971 18948 18997 18999
* 17 238
= 17881 19001
spec 4089 17 4090
spec 19002 1818 19003
subst 18947 18972 18949 19000 19004
subst 18947 18949 18873 18970 19005
refl 18944
law 19007
subst 18946 18938 18873 19006 19008
+ 1 18941
= 18942 19010
spec 53 877 2218
refl 18939
law 19013
subst 19011 17854 877 19012 19014
subst 18943 18944 18932 19009 19015
* 3954 216
+ 18940 17881
= 19017 19018
* 963 8
* 963 5
+ 19021 3956
= 19020 19022
all 19023
spec 74 877 2218
spec 19024 51 19025
spec 19019 1818 19026
subst 18931 18939 18932 19016 19027
subst 18931 18932 18888 18937 19028
refl 18928
law 19030
subst 18930 18922 18888 19029 19031
+ 1 18925
= 18926 19033
= 18924 1
* 51 1818
+ 2485 19036
* 51 2039
+ 2485 19038
= 19039 1
+ 51 19036
+ 51 19038
= 19042 216
spec 56 1818 2218
refl 19041
law 19045
subst 19043 19036 1818 19044 19046
+ 1 19038
= 19039 19048
refl 19037
law 19050
subst 19049 2485 51 2520 19051
subst 19040 19041 18882 19047 19052
spec 5968 1818 5974
subst 19035 19037 18882 19053 19054
refl 18923
law 19056
subst 19034 18921 18882 19055 19057
subst 18927 18928 18889 19032 19058
* 18884 1
+ 55 17881
= 19060 19061
spec 4268 877 4269
spec 19062 18882 19063
subst 18887 18923 18889 19059 19064
subst 18887 18889 18876 18920 19065
* 18881 402
* 18884 18866
= 19068 19060
= 18866 1
+ 1818 51
+ 1 2039
= 18901 19072
spec 15 1818 2218
spec 19073 51 19074
s 1818
+ 2039 51
= 1 19077
= 19077 1
+ 1818 0
s 19080
+ 2039 0
s 19082
= 19083 193
add0 1818
law 19085
refl 19081
law 19087
subst 19084 19080 1818 19086 19088
addS 1818 0
law 19090
subst 19079 19081 19076 19089 19091
refl 19071
law 19093
subst 19078 19071 19076 19092 19094
= 18866 193
refl 402
law 19097
subst 19096 70 1818 18988 19098
subst 19070 19076 19071 19095 19099
subst 19070 19071 18882 19075 19100
refl 19067
law 19102
subst 19069 402 18882 19101 19103
* 1 18866
= 18878 19105
= 18877 1
+ 877 51
spec 18935 51 18936
+ 3954 51
= 1 19110
= 19110 1
+ 877 0
s 19113
+ 3954 0
s 19115
= 19116 193
add0 877
law 19118
refl 19114
law 19120
subst 19117 19113 877 19119 19121
addS 877 0
law 19123
subst 19112 19114 878 19122 19124
refl 19108
law 19126
subst 19111 19108 878 19125 19127
= 18877 193
spec 18986 5 18987
refl 407
law 19131
subst 19129 69 877 19130 19132
subst 19107 878 19108 19128 19133
subst 19107 19108 18881 19109 19134
refl 408
law 19136
subst 19106 407 18881 19135 19137
subst 18880 19067 18883 19104 19138
subst 18880 18883 18876 19066 19139
subst 18879 408 18876 19140 19137
+ 18875 51
+ 2039 3954
+ 18890 19143
+ 19144 51
= 19145 1
+ 51 18874
+ 18873 19147
+ 18890 216
+ 51 18899
= 19149 19150
+ 3833 8
+ 3833 1
+ 5 19153
= 19152 19154
all 19155
spec 34 18873 2218
spec 19156 51 19157
spec 19151 18874 19158
+ 18874 51
+ 18873 19160
+ 19143 51
+ 18890 19162
= 19163 18899
= 19162 1
+ 1818 18881
+ 2039 216
= 19167 18916
spec 18908 51 18909
spec 19168 877 19169
+ 1818 19108
+ 2039 19110
= 19172 18901
refl 19171
law 19174
subst 19173 19108 18881 19109 19175
+ 19143 1
+ 2039 18933
= 19177 19178
+ 4006 5
+ 19180 1
= 19181 18904
all 19182
spec 23 1818 2218
spec 19183 877 19184
spec 19179 51 19185
subst 19165 19171 19166 19176 19186
subst 19165 19166 19147 19170 19187
refl 19161
law 19189
subst 19164 19160 19147 19188 19190
+ 19144 1
+ 18890 19177
= 19192 19193
+ 3833 5
+ 19195 1
= 19196 19152
all 19197
spec 23 18873 2218
spec 19198 18874 19199
spec 19194 51 19200
subst 19146 19161 19148 19191 19201
subst 19146 19148 18876 19159 19202
s 18875
= 1 19145
+ 18875 0
s 19206
+ 19144 0
s 19208
= 19209 193
add0 18875
law 19211
refl 19207
law 19213
subst 19210 19206 18875 19212 19214
addS 18875 0
law 19216
subst 19146 19207 19204 19215 19217
refl 19142
law 19219
subst 19205 19142 19204 19218 19220
= 18870 193
= 18869 1
* 1 877
+ 19224 5
+ 1 19225
* 17 19226
* 5 3954
+ 19228 17
+ 5 19229
* 112 19230
= 19231 1
* 17 19225
+ 70 19233
* 112 19229
+ 148 19235
= 19236 1
+ 1818 19233
+ 2039 19235
= 19239 18901
= 19235 1
* 17 19224
+ 19242 69
* 112 19228
+ 19244 348
= 19245 1
+ 18873 69
+ 18890 348
= 19248 18899
refl 19247
law 19250
subst 19249 69 877 19130 19251
+ 1 348
= 19245 19253
= 19244 1
* 17 877
* 1 19256
* 5 18245
= 19258 59
= 18245 1
* 877 17
spec 19002 17 19003
* 69 17
= 18250 1996
refl 19263
law 19265
subst 19264 69 877 19130 19266
= 1 18250
* 348 1
* 112 70
= 19269 19270
spec 3964 5 3965
spec 19271 17 19272
subst 19268 19263 19256 19273 19266
subst 19260 19263 19261 19267 19274
subst 19260 19261 18872 19262 19275
refl 19257
law 19277
subst 19259 19256 18872 19276 19278
* 1818 877
spec 18980 877 18981
* 70 877
* 148 3954
= 19283 17558
refl 19282
law 19285
subst 19284 70 1818 18988 19286
= 1 19283
spec 4088 877 18993
subst 19288 19282 19242 19289 19286
subst 19255 19282 19280 19287 19290
subst 19255 19280 19257 19281 19291
subst 19255 19257 18873 19279 19292
refl 19243
law 19294
subst 19254 19242 18873 19293 19295
subst 19246 19247 18888 19252 19296
+ 19228 1
* 112 19298
+ 19244 238
= 19299 19300
spec 17770 19224 17771
spec 19301 5 19302
subst 19241 19243 18888 19297 19303
refl 19238
law 19305
subst 19240 19233 18888 19304 19306
+ 1 19235
= 19236 19308
refl 19234
law 19310
subst 19309 70 1818 18988 19311
subst 19237 19238 18894 19307 19312
spec 17770 1 17771
spec 16957 19225 19314
subst 19232 19234 18894 19313 19315
subst 19232 18894 18875 18911 19316
= 18869 238
= 18868 1
+ 19225 1
+ 19229 5
= 19321 1
+ 19224 13
+ 19228 8
+ 5 19298
= 19324 19325
* 17 963
+ 19327 8
+ 19327 1
+ 5 19329
= 19328 19330
all 19331
spec 34 19224 2218
spec 19332 1 19333
spec 19326 5 19334
+ 19224 8
+ 19228 18
= 19337 19298
refl 19336
law 19339
subst 19338 8 13 17150 19340
+ 19229 1
+ 19228 25
= 19342 19343
+ 19327 5
+ 19345 1
= 19346 19328
all 19347
spec 23 19224 2218
spec 19348 5 19349
spec 19344 1 19350
subst 19322 19336 19323 19341 19351
subst 19322 19323 19226 19335 19352
= 18868 13
= 18867 1
* 5 18882
* 17 18885
= 19357 1
+ 5 19224
spec 16278 19224 16279
* 5 1818
+ 16941 19361
* 17 2039
+ 16944 19363
= 19364 1
+ 5 19361
+ 17 19363
= 19367 25
= 19363 1
* 64 17
spec 17863 17 17864
* 59 17
* 69 112
= 19373 1996
refl 19372
law 19375
subst 19374 59 64 18961 19376
= 1 19373
spec 84 17 18966
subst 19378 19372 19361 19379 19376
subst 19369 19372 19370 19377 19380
subst 19369 19370 19224 19371 19381
refl 19366
law 19383
subst 19368 19361 19224 19382 19384
+ 1 19363
= 19364 19386
refl 19362
law 19388
subst 19387 16941 5 16967 19389
subst 19365 19366 19359 19385 19390
spec 16974 1818 16975
subst 19358 19362 19359 19391 19392
subst 19358 19359 19225 19360 19393
= 18867 70
refl 403
law 19396
subst 19395 402 18882 19101 19397
subst 19355 19356 19225 19394 19398
refl 404
law 19400
subst 19354 403 19225 19399 19401
subst 19319 19320 19226 19353 19402
refl 405
law 19404
subst 19318 404 19226 19403 19405
subst 19223 19227 18875 19317 19406
refl 406
law 19408
subst 19222 405 18875 19407 19409
subst 18871 19204 19142 19221 19410
subst 18871 19142 18876 19203 19411
subst 18871 18876 408 19141 19412
gen 19413
gen 19414
gen 19415
mp 412 18865 19416
intro 19417
* 9707 5
* 14224 1
s 19420
= 19419 19421
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
= 58 364
imp 19429 89
all 19430
spec 15018 193 2218
spec 220 1 2218
mp 220 19432 19433
imp 635 186
imp 14899 19435
spec 18518 17 18519
spec 19436 112 19437
+ 193 5
= 19439 17
spec 421 5 2218
+ 6 17
= 19442 1
+ 51 13
+ 168 5
= 1 19445
= 19445 1
+ 51 17
+ 19448 5
= 19449 1
+ 51 18
= 19451 216
refl 4890
law 19453
subst 19452 8 13 17150 19454
+ 19448 1
+ 51 25
= 19456 19457
spec 4892 5 4893
spec 19458 1 19459
subst 19450 4890 19444 19455 19460
= 19445 13
= 168 1
+ 5 51
spec 16278 51 16279
+ 17 51
= 1 19466
= 19466 1
s 13302
+ 17 0
s 19470
= 19471 193
add0 5
law 19473
refl 19469
law 19475
subst 19472 13302 5 19474 19476
addS 5 0
law 19478
subst 19468 19469 6 19477 19479
refl 19464
law 19481
subst 19467 19464 6 19480 19482
subst 19463 19464 4264 19465 19483
refl 7
law 19485
subst 19462 6 4264 19484 19486
subst 19447 4889 19444 19461 19487
subst 19446 7 19444 19488 19486
+ 216 5
spec 4892 1 4893
spec 4891 5 19491
= 19442 42
= 6 1
spec 15 1 2218
spec 14 51 19495
= 1 19464
= 19464 1
s 10371
= 19469 193
refl 19499
law 19501
subst 19500 10371 1 13309 19502
addS 1 0
law 19504
subst 19498 19499 193 19503 19505
refl 10389
law 19507
subst 19497 10389 193 19506 19508
subst 19494 10389 216 19496 19509
refl 19439
law 19511
subst 19493 193 216 19510 19512
subst 19443 19490 19444 19492 19513
subst 19443 19444 7 19489 19514
subst 19443 7 17 2218 19515
mp 19440 19441 19516
intro 19517
mp 423 19438 19518
mp 1070 19519 2218
mp 16300 19434 19520
* 10826 5
s 18788
= 19522 19523
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
* 9707 1
* 9706 9706
* 9706 19532
s 19533
= 19531 19534
imp 19535 89
all 19536
= 216 9706
imp 19538 89
all 19539
imp 19540 89
spec 346 380 2218
= 216 568
imp 19543 89
all 19544
imp 19545 89
imp 229 19546
imp 16471 19547
spec 236 168 2218
spec 19548 364 19549
mp 16467 19550 16502
mp 15065 19551 2218
mp 19541 19542 19552
* 563 690
s 19554
* 19555 5
s 18773
= 19556 19557
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
all 19562
imp 19563 89
* 561 17
* 561 10825
* 19565 19566
+ 19567 5
* 10826 19568
= 19569 19523
imp 19570 89
all 19571
imp 19572 89
* 283 9706
* 2565 19574
+ 19575 1
spec 19562 19576 2218
* 9707 19576
* 14224 19575
s 19579
= 19578 19580
spec 19571 19575 2218
= 19569 1
* 9707 19575
+ 19584 19531
* 10826 19567
+ 19586 19522
= 19587 1
+ 19584 19534
* 10825 10825
* 10825 19590
s 19591
+ 19586 19592
= 19593 1
* 513 19575
s 19595
+ 19584 19596
* 11130 19567
s 19598
+ 19586 19599
= 19600 1
+ 9707 513
* 19602 19575
s 19603
+ 10826 11130
* 19605 19567
s 19606
* 1 19567
s 19608
= 19607 19609
= 1 14253
= 14253 1
+ 283 168
* 19613 512
s 19614
+ 561 283
* 19616 519
s 19617
= 19618 1
+ 9706 513
s 19620
= 1 19605
+ 10826 1
+ 10825 1
s 19624
= 19623 19625
spec 11 9706 2218
spec 19626 513 19627
refl 19602
law 19629
subst 19622 19602 19621 19628 19630
= 19618 193
* 19616 1
+ 571 288
= 19633 19634
+ 563 5
* 19636 1
+ 12151 59
= 19637 19638
all 19639
spec 80 283 2218
spec 19640 168 19641
spec 19635 512 19642
refl 19615
law 19644
subst 19632 19614 19620 19643 19645
subst 19619 19621 19602 19631 19646
s 5590
= 14253 19648
+ 283 17
s 19650
= 1 19616
addS 283 17
law 19653
refl 19613
law 19655
subst 19652 19613 19651 19654 19656
= 563 193
+ 561 112
= 1 19659
refl 19650
law 19661
subst 19660 19650 127 2218 19662
refl 561
law 19664
subst 19658 127 19650 19663 19665
subst 17113 19651 19613 19657 19666
refl 14224
law 19668
subst 19649 561 19613 19667 19669
subst 19612 19615 19602 19647 19670
subst 19611 14224 19602 19671 19669
refl 19604
law 19673
subst 19610 19602 14224 19672 19674
+ 19584 19595
s 19676
+ 19586 19598
s 19678
= 19679 193
= 1 19606
* 19605 1
* 10826 1
* 11130 1
+ 19683 19684
= 19682 19685
+ 19555 5
* 19687 1
* 19555 1
+ 19689 59
= 19688 19690
all 19691
spec 80 9707 2218
spec 19692 513 19693
spec 19686 19575 19694
refl 19603
law 19696
subst 19681 19603 19676 19695 19697
refl 19677
law 19699
subst 19680 19676 19603 19698 19700
addS 19584 19595
law 19702
subst 19601 19677 19604 19701 19703
subst 19601 19604 19580 19675 19704
+ 19586 193
= 19593 19706
= 1 19598
= 19598 1
* 168 2565
* 512 19574
* 19710 19711
* 519 19566
* 1 19713
= 19714 19591
* 283 19565
= 1 19716
= 19716 1
* 283 738
* 561 13932
= 19720 571
refl 19719
law 19722
subst 19721 738 512 2218 19723
+ 19228 2039
+ 877 19725
+ 5 19726
= 1 19720
= 19720 1
+ 5 877
* 17713 19730
* 17090 17561
= 19732 1
+ 19730 19725
+ 17561 1
+ 17 18933
= 19735 19736
spec 16848 877 16849
spec 19737 19725 19738
* 51 19730
* 112 19730
+ 19740 19741
* 51 17561
* 127 17561
+ 19743 19744
= 19745 1
+ 19730 19741
+ 17561 19744
= 19748 19735
= 19744 1
+ 2039 19228
+ 1 4006
= 18905 19752
spec 15 2039 2218
spec 19753 19228 19754
* 112 877
+ 148 19756
* 127 3954
+ 146 19758
= 19759 1
+ 2039 19756
+ 4006 19758
= 19762 18905
= 19758 1
* 5 348
* 17 3969
= 19766 70
refl 19765
law 19768
subst 19767 348 3954 3976 19769
* 2039 17
* 4006 1
* 17 3957
= 19772 19773
spec 4089 112 4090
spec 19774 17 19775
* 148 17
* 146 112
= 19778 1996
refl 19777
law 19780
subst 19779 148 2039 18278 19781
= 1 19778
* 146 1
* 127 70
= 19784 19785
spec 3988 5 3989
spec 19786 17 19787
subst 19783 19777 19756 19788 19781
subst 19764 19777 19771 19782 19789
subst 19764 19771 19765 19776 19790
subst 19764 19765 19228 19770 19791
refl 19761
law 19793
subst 19763 19756 19228 19792 19794
+ 1 19758
= 19759 19796
refl 19757
law 19798
subst 19797 148 2039 18278 19799
subst 19760 19761 19751 19795 19800
* 127 25
+ 146 3957
= 19802 19803
spec 4449 5 4450
spec 19804 877 19805
subst 19750 19757 19751 19801 19806
subst 19750 19751 19725 19755 19807
refl 19747
law 19809
subst 19749 19741 19725 19808 19810
+ 1 19744
= 19745 19812
= 19743 1
* 51 877
+ 719 19815
+ 4237 18322
= 19817 1
+ 5 19815
+ 17 18322
= 19820 25
spec 56 877 2218
refl 19819
law 19823
subst 19821 19815 877 19822 19824
+ 1 18322
= 19817 19826
refl 19816
law 19828
subst 19827 719 5 4817 19829
subst 19818 19819 19730 19825 19830
spec 18342 877 18343
subst 19814 19816 19730 19831 19832
refl 19742
law 19834
subst 19813 19740 19730 19833 19835
subst 19746 19747 19734 19811 19836
spec 18437 19730 18438
subst 19733 19742 19734 19837 19838
subst 19733 19734 19727 19739 19839
* 17713 738
* 17090 13932
= 19842 18435
= 13932 1
* 19448 5
* 17713 17
= 19846 1
+ 719 69
+ 4237 348
= 19849 1
+ 5 69
+ 17 348
= 19852 25
refl 19851
law 19854
subst 19853 69 877 19130 19855
= 19849 19253
refl 19848
law 19858
subst 19857 719 5 4817 19859
subst 19850 19851 19730 19856 19860
= 18416 18419
spec 4268 17 4269
spec 19862 5 19863
subst 19847 19848 19730 19861 19864
= 13932 1818
= 283 1
spec 14726 51 14727
= 1 17909
= 17909 1
= 17914 193
add0 17
law 19872
refl 19471
law 19874
subst 19871 19470 17 19873 19875
addS 17 0
law 19877
subst 19870 19471 168 19876 19878
refl 19466
law 19880
subst 19869 19466 168 19879 19881
subst 19867 19466 19448 19868 19882
refl 738
law 19884
subst 19866 168 19448 19883 19885
subst 19844 19845 19730 19865 19886
refl 19841
law 19888
subst 19843 738 19730 19887 19889
* 1 13932
= 19720 19891
subst 19892 283 17713 17927 19723
subst 19729 19841 19731 19890 19893
subst 19729 19731 19727 19840 19894
subst 19728 19719 19727 19895 19723
+ 5 2039
* 19448 19897
+ 17 4006
* 17713 19899
= 19900 1
+ 877 19228
+ 19897 19902
+ 3954 19327
+ 19899 19904
= 19905 1
+ 2039 19902
+ 5 19907
+ 4006 19904
+ 17 19909
= 19910 25
= 19909 1
+ 877 19751
+ 4006 19327
+ 3954 19914
= 19915 18933
refl 19913
law 19917
subst 19916 19751 19725 19755 19918
+ 4006 18933
+ 3954 18905
= 19920 19921
+ 1549 8
+ 1549 1
+ 5 19924
= 19923 19925
all 19926
spec 34 2039 2218
spec 19927 877 19928
spec 19922 19228 19929
subst 19912 19913 19726 19919 19930
refl 19908
law 19932
subst 19911 19907 19726 19931 19933
+ 19899 1
+ 17 18905
= 19935 19936
spec 16848 2039 16849
spec 19937 19902 19938
subst 19906 19908 19727 19934 19939
* 51 19897
* 17 19897
+ 19941 19942
* 51 19899
* 112 19899
+ 19944 19945
= 19946 1
+ 19897 19942
+ 19899 19945
= 19949 19935
= 19945 1
+ 69 19363
* 112 4006
+ 348 19953
= 19954 1
+ 877 19363
+ 3954 19953
= 19957 18933
= 19953 1
* 877 112
spec 19002 112 19003
* 348 127
= 19962 3973
refl 19373
law 19964
subst 19963 69 877 19130 19965
= 1 19962
spec 19271 112 19272
subst 19967 19373 19363 19968 19965
subst 19959 19373 19960 19966 19969
subst 19959 19960 19228 19961 19970
refl 19956
law 19972
subst 19958 19363 19228 19971 19973
+ 1 19953
= 19954 19975
refl 19952
law 19977
subst 19976 69 877 19130 19978
subst 19955 19956 19902 19974 19979
* 112 25
+ 348 238
= 19981 19982
spec 17770 5 17771
spec 19983 2039 19984
subst 19951 19952 19902 19980 19985
refl 19948
law 19987
subst 19950 19942 19902 19986 19988
+ 1 19945
= 19946 19990
= 19944 1
+ 719 19038
* 51 4006
+ 4237 19994
= 19995 1
+ 5 19038
+ 17 19994
= 19998 25
spec 56 2039 2218
refl 19997
law 20001
subst 19999 19038 2039 20000 20002
+ 1 19994
= 19995 20004
refl 19993
law 20006
subst 20005 719 5 4817 20007
subst 19996 19997 19897 20003 20008
spec 18342 2039 18343
subst 19992 19993 19897 20009 20010
refl 19943
law 20012
subst 19991 19941 19897 20011 20013
subst 19947 19948 19903 19989 20014
spec 19862 19897 19863
subst 19901 19943 19903 20015 20016
subst 19901 19903 19727 19940 20017
* 19448 2565
* 17713 19565
= 20020 18416
= 19565 1
* 17713 5
* 17090 17
= 20024 1
+ 719 148
+ 4237 146
= 20027 1
+ 5 148
+ 17 146
= 20030 25
refl 20029
law 20032
subst 20031 148 2039 18278 20033
+ 1 146
= 20027 20035
refl 20026
law 20037
subst 20036 719 5 4817 20038
subst 20028 20029 19897 20034 20039
spec 18437 5 18438
subst 20025 20026 19897 20040 20041
= 19565 1818
refl 2565
law 20044
subst 20043 283 17713 17927 20045
subst 20022 20023 19897 20042 20046
refl 20019
law 20048
subst 20021 2565 19897 20047 20049
* 1 19565
= 19716 20051
refl 19710
law 20053
subst 20052 168 19448 19883 20054
subst 19718 20019 19898 20050 20055
subst 19718 19898 19727 20018 20056
subst 19718 19727 19719 19896 20057
subst 19718 19719 9706 19724 20058
subst 19717 19710 9706 20059 20054
* 10825 1
= 20061 19591
= 1 19713
= 19713 1
* 512 283
* 20065 9706
* 519 561
* 20067 10825
* 1 10825
= 20068 20069
* 519 1
= 20071 5590
spec 66 512 2218
spec 20072 283 20073
refl 20066
law 20075
subst 20070 20065 9706 20074 20076
= 1 20068
* 20067 1
* 519 571
= 20079 20080
* 690 5
* 20082 1
* 690 59
= 20083 20084
all 20085
spec 86 512 2218
spec 20086 283 20087
spec 20081 9706 20088
subst 20078 20066 19711 20089 20076
subst 20064 20066 19532 20077 20090
refl 19711
law 20092
subst 20063 19711 19532 20091 20093
refl 19533
law 20095
subst 20062 19532 19711 20094 20096
subst 19715 9706 19710 20060 20097
* 19565 1
* 11130 20099
* 19716 20071
= 20100 20101
* 14208 59
* 690 1
* 568 20104
= 20103 20105
all 20106
* 6723 59
* 926 70
= 20108 20109
all 20110
all 20111
spec 354 168 2218
spec 20112 512 20113
spec 20107 2565 20114
spec 20102 19574 20115
subst 19709 19712 19533 20098 20116
refl 19595
law 20118
subst 19708 19595 19533 20117 20119
refl 19589
law 20121
subst 19707 19533 19595 20120 20122
subst 19594 19597 19580 19705 20123
+ 19586 1
= 19587 20125
refl 19585
law 20127
subst 20126 19531 19534 2218 20128
subst 19588 19589 19580 20124 20129
+ 19567 1
* 10826 20131
+ 19586 19683
= 20132 20133
* 19555 8
+ 19556 19689
= 20135 20136
all 20137
spec 74 9707 2218
spec 20138 19575 20139
spec 20134 1 20140
subst 19583 19585 19580 20130 20141
mp 19581 19582 20142
intro 20143
mp 19573 19577 20144
intro 20145
mp 19564 2218 20146
intro 20147
gen 20148
mp 19537 19553 20149
intro 20150
dne 20151
mp 19530 2218 20152
intro 20153
gen 20154
mp 19431 19521 20155
intro 20156
dne 20157
mp 19428 2218 20158
intro 20159
gen 20160
mp 378 2218 20161
intro 20162
dne 20163
intro 20164
intro 20165
intro 20166
intro 20167
gen 20168
gen 20169
gen 20170
gen 20171
mp 401 19418 20172
intro 20173
* 3969 69
= 20175 1
* 112 83
* 112 69
* 127 20178
= 20179 1
* 112 17862
* 146 148
= 1 20182
spec 19786 70 19787
refl 350
law 20185
subst 20183 350 20181 20184 20186
= 20179 3957
= 20178 1
* 17 148
= 1 20190
= 20190 1
= 20190 70
refl 17862
law 20194
subst 20193 70 1818 18988 20195
subst 20192 19361 19224 19382 20196
subst 20191 17862 19224 20197 20195
* 17 64
= 19756 1
* 1 69
= 19765 59
refl 20201
law 20203
subst 20202 69 877 19130 20204
* 1818 5
spec 18980 5 18981
* 70 5
= 19777 1818
refl 20208
law 20210
subst 20209 70 1818 18988 20211
= 1 19777
spec 4088 5 18993
subst 20213 20208 20199 20214 20211
subst 20200 20208 20206 20212 20215
subst 20200 20206 20201 20207 20216
subst 20200 20201 19224 20205 20217
= 20178 238
refl 83
law 20220
subst 20219 59 64 18961 20221
subst 20189 20199 19224 20218 20222
subst 20189 19224 17862 20198 20223
refl 20177
law 20225
subst 20188 83 17862 20224 20226
subst 20180 20181 350 20187 20227
spec 3983 59 3990
subst 20176 20177 350 20228 20229
gen 20230
gen 20231
gen 20232
gen 20233
mp 355 20174 20234
intro 20235
spec 337 1 2218
mp 229 20237 2218
* 17 2187
s 20239
= 1300 20240
imp 20241 89
all 20242
imp 20243 89
s 59
* 6 20245
= 20246 341
spec 20242 20245 2218
s 64
* 193 20249
* 1 2475
s 20251
= 20250 20252
subst 2489 5 193 2218 2506
* 6 5
s 20255
* 9938 20256
= 20257 1
+ 2475 20251
+ 2475 20259
+ 2475 20260
+ 1 20261
+ 1 20262
+ 1 20263
+ 51 20264
+ 51 20265
* 193 193
* 193 20267
s 20268
* 6 6
* 6 20270
s 20271
= 1 20272
= 20272 1
+ 20265 51
+ 339 340
+ 339 20276
+ 339 20277
+ 5 20278
+ 5 20279
+ 5 20280
+ 51 20281
+ 20282 51
= 20283 1
+ 20264 51
+ 51 20285
+ 20281 51
+ 51 20287
= 20288 216
= 20287 1
+ 51 20263
+ 1 20291
spec 18372 20263 18374
+ 20263 51
+ 1 20294
+ 20280 51
+ 5 20296
= 20297 8
= 20296 1
+ 51 20262
+ 1 20300
spec 18372 20262 18374
+ 20262 51
+ 1 20303
+ 20279 51
+ 5 20305
= 20306 8
= 20305 1
+ 51 20261
+ 1 20309
spec 18372 20261 18374
+ 20261 51
+ 1 20312
+ 20278 51
+ 5 20314
= 20315 8
= 20314 1
+ 51 20260
+ 2475 20318
+ 339 216
+ 339 1
+ 51 20321
= 20320 20322
+ 2187 8
+ 2187 1
+ 5 20325
= 20324 20326
all 20327
spec 34 2475 2218
spec 20328 51 20329
spec 20323 20260 20330
+ 20260 51
+ 2475 20332
+ 20277 51
+ 339 20334
= 20335 20321
= 20334 1
+ 51 20259
+ 2475 20338
spec 20323 20259 20330
+ 20259 51
+ 2475 20341
+ 20276 51
+ 339 20343
= 20344 20321
= 20343 1
+ 51 20251
+ 2475 20347
spec 20323 20251 20330
+ 20251 51
+ 2475 20350
+ 340 51
+ 339 20352
= 20353 20321
+ 340 1
+ 1 340
= 20355 20356
spec 15 20251 2218
spec 20357 51 20358
refl 20351
law 20360
subst 20354 20350 20347 20359 20361
+ 20276 1
+ 339 20355
= 20363 20364
+ 2187 5
+ 20366 1
= 20367 20324
all 20368
spec 23 2475 2218
spec 20369 20251 20370
spec 20365 51 20371
subst 20346 20351 20348 20362 20372
subst 20346 20348 20338 20349 20373
refl 20342
law 20375
subst 20345 20341 20338 20374 20376
+ 20277 1
+ 339 20363
= 20378 20379
spec 20369 20259 20370
spec 20380 51 20381
subst 20337 20342 20339 20377 20382
subst 20337 20339 20318 20340 20383
refl 20333
law 20385
subst 20336 20332 20318 20384 20386
+ 20278 1
+ 339 20378
= 20388 20389
spec 20369 20260 20370
spec 20390 51 20391
subst 20317 20333 20319 20387 20392
subst 20317 20319 20309 20331 20393
refl 20313
law 20395
subst 20316 20312 20309 20394 20396
+ 20279 1
+ 5 20388
= 20398 20399
spec 22 20261 16890
spec 20400 51 20401
subst 20308 20313 20310 20397 20402
subst 20308 20310 20300 20311 20403
refl 20304
law 20405
subst 20307 20303 20300 20404 20406
+ 20280 1
+ 5 20398
= 20408 20409
spec 22 20262 16890
spec 20410 51 20411
subst 20299 20304 20301 20407 20412
subst 20299 20301 20291 20302 20413
refl 20295
law 20415
subst 20298 20294 20291 20414 20416
+ 20281 1
+ 5 20408
= 20418 20419
spec 22 20263 16890
spec 20420 51 20421
subst 20290 20295 20292 20417 20422
subst 20290 20292 20265 20293 20423
refl 20286
law 20425
subst 20289 20285 20265 20424 20426
+ 20282 1
+ 51 20418
= 20428 20429
spec 4892 20264 4893
spec 20430 51 20431
subst 20284 20286 20266 20427 20432
s 20265
= 1 20283
+ 20265 0
s 20436
+ 20282 0
s 20438
= 20439 193
add0 20265
law 20441
refl 20437
law 20443
subst 20440 20436 20265 20442 20444
addS 20265 0
law 20446
subst 20284 20437 20434 20445 20447
refl 20275
law 20449
subst 20435 20275 20434 20448 20450
= 20272 193
= 20271 1
+ 1 2475
+ 1 20454
+ 51 20455
* 216 20456
+ 5 339
+ 5 20458
+ 51 20459
* 4264 20460
= 20461 1
+ 1 20260
+ 20456 20463
+ 5 20277
+ 20460 20465
= 20466 1
+ 20455 20463
+ 51 20468
+ 20459 20465
+ 51 20470
= 20471 216
= 20470 1
+ 20454 20463
+ 1 20474
+ 20458 20465
+ 5 20476
= 20477 8
= 20476 1
+ 2475 20463
+ 1 20480
+ 339 20465
+ 5 20482
= 20483 8
+ 339 8
+ 5 20321
= 20485 20486
spec 20328 1 20329
spec 20487 20260 20488
refl 20481
law 20490
subst 20484 20480 20262 20489 20491
+ 20458 1
= 20493 20486
spec 22 2475 16890
spec 20494 20463 20495
subst 20479 20481 20263 20492 20496
refl 20475
law 20498
subst 20478 20474 20263 20497 20499
+ 20459 1
+ 5 20493
= 20501 20502
spec 22 20454 16890
spec 20503 20463 20504
subst 20473 20475 20264 20500 20505
refl 20469
law 20507
subst 20472 20468 20264 20506 20508
+ 20460 1
+ 51 20501
= 20510 20511
spec 4892 20455 4893
spec 20512 20463 20513
subst 20467 20469 20265 20509 20514
* 51 20456
* 1 20456
+ 20516 20517
* 51 20460
* 5 20460
+ 20519 20520
= 20521 1
+ 20456 20517
+ 20460 20520
= 20524 20510
= 20520 1
* 1 20455
+ 52 20527
* 5 20459
+ 16941 20529
= 20530 1
+ 1 20527
+ 5 20529
= 20533 8
= 20529 1
* 1 20454
+ 2475 20536
* 5 20458
+ 339 20538
= 20539 20321
* 5 8
+ 339 59
= 20541 20542
spec 73 1 16995
spec 20543 2475 20544
refl 20537
law 20546
subst 20540 20536 20259 20545 20547
spec 20543 20454 20544
subst 20535 20537 20260 20548 20549
refl 20532
law 20551
subst 20534 20527 20260 20550 20552
+ 1 20529
= 20530 20554
refl 20528
law 20556
subst 20555 52 1 17003 20557
subst 20531 20532 20463 20553 20558
spec 17010 20455 17011
subst 20526 20528 20463 20559 20560
refl 20523
law 20562
subst 20525 20517 20463 20561 20563
+ 1 20520
= 20521 20565
= 20519 1
* 51 20455
+ 2485 20568
* 51 20459
+ 2485 20570
= 20571 1
+ 51 20568
+ 51 20570
= 20574 216
= 20570 1
* 51 20454
+ 55 20577
* 51 20458
+ 719 20579
= 20580 1
+ 1 20577
+ 5 20579
= 20583 8
= 20579 1
* 51 2475
+ 55 20586
* 51 339
+ 719 20588
= 20589 1
+ 1 20586
+ 5 20588
= 20592 8
spec 56 2475 2218
refl 20591
law 20595
subst 20593 20586 2475 20594 20596
+ 1 20588
= 20589 20598
refl 20587
law 20600
subst 20599 55 1 17488 20601
subst 20590 20591 20454 20597 20602
spec 5972 1 5973
spec 5971 2475 20604
subst 20585 20587 20454 20603 20605
refl 20582
law 20607
subst 20584 20577 20454 20606 20608
+ 1 20579
= 20580 20610
refl 20578
law 20612
subst 20611 55 1 17488 20613
subst 20581 20582 20455 20609 20614
spec 5971 20454 20604
subst 20576 20578 20455 20615 20616
refl 20573
law 20618
subst 20575 20568 20455 20617 20619
+ 1 20570
= 20571 20621
refl 20569
law 20623
subst 20622 2485 51 2520 20624
subst 20572 20573 20456 20620 20625
spec 5968 20455 5974
subst 20567 20569 20456 20626 20627
refl 20518
law 20629
subst 20566 20516 20456 20628 20630
subst 20522 20523 20464 20564 20631
spec 4268 1 4269
spec 4267 20456 20633
subst 20462 20518 20464 20632 20634
subst 20462 20464 20265 20515 20635
* 216 20267
* 4264 20270
= 20638 4265
= 20270 1
* 216 216
* 4264 4264
= 20642 1
+ 216 20454
spec 4891 20454 19491
* 1 216
+ 5966 20646
* 51 4264
* 5 4264
+ 20648 20649
= 20650 1
+ 216 20646
+ 4264 20649
= 20653 4889
= 20649 1
+ 52 2475
+ 16941 339
+ 1 339
= 20657 20658
refl 20656
law 20660
subst 20659 52 1 17003 20661
spec 17010 1 17011
subst 20655 20656 20454 20662 20663
refl 20652
law 20665
subst 20654 20646 20454 20664 20666
+ 1 20649
= 20650 20668
= 20648 1
+ 2485 719
= 20671 1
+ 51 55
+ 51 719
= 20674 216
refl 20673
law 20676
subst 20675 55 1 17488 20677
+ 1 719
= 20671 20679
refl 5967
law 20681
subst 20680 2485 51 2520 20682
subst 20672 20673 216 20678 20683
spec 5968 1 5974
subst 20670 5967 216 20684 20685
refl 20647
law 20687
subst 20669 5966 216 20686 20688
subst 20651 20652 20644 20667 20689
spec 4267 216 20633
subst 20643 20647 20644 20690 20691
subst 20643 20644 20456 20645 20692
* 216 193
* 4264 6
= 20695 4265
refl 20694
law 20697
subst 20696 193 216 19510 20698
* 1 6
= 20270 20700
refl 20267
law 20702
subst 20701 193 216 19510 20703
subst 20640 20694 20641 20699 20704
subst 20640 20641 20456 20693 20705
refl 20637
law 20707
subst 20639 20267 20456 20706 20708
* 1 20270
= 20271 20710
refl 20268
law 20712
subst 20711 193 216 19510 20713
subst 20453 20637 20457 20709 20714
subst 20453 20457 20265 20636 20715
refl 20269
law 20717
subst 20452 20268 20265 20716 20718
subst 20274 20434 20275 20451 20719
subst 20274 20275 20266 20433 20720
subst 20273 20269 20266 20721 20718
+ 51 216
+ 51 20454
* 20723 20724
+ 51 4264
+ 51 20458
* 20726 20727
= 20728 1
+ 1 20463
+ 51 20730
+ 20724 20731
+ 5 20465
+ 51 20733
+ 20727 20734
= 20735 1
+ 20454 20731
+ 51 20737
+ 20458 20734
+ 51 20739
= 20740 216
= 20739 1
+ 2475 20731
+ 1 20743
+ 339 20734
+ 5 20745
= 20746 8
= 20745 1
+ 2475 20730
+ 51 20749
+ 339 20733
+ 51 20751
= 20752 216
= 20751 1
spec 20487 20463 20488
subst 20754 20481 20263 20492 20755
refl 20750
law 20757
subst 20753 20749 20263 20756 20758
spec 20323 20730 20330
subst 20748 20750 20291 20759 20760
refl 20744
law 20762
subst 20747 20743 20291 20761 20763
spec 20494 20731 20495
subst 20742 20744 20292 20764 20765
subst 20742 20292 20265 20293 20766
refl 20738
law 20768
subst 20741 20737 20265 20767 20769
+ 20727 1
+ 51 20493
= 20771 20772
spec 4892 20454 4893
spec 20773 20731 20774
subst 20736 20738 20266 20770 20775
* 51 20724
* 216 20724
+ 20777 20778
* 51 20727
* 4264 20727
+ 20780 20781
= 20782 1
+ 20724 20778
+ 20727 20781
= 20785 20771
= 20781 1
+ 1 20259
+ 20724 20788
+ 5 20276
+ 20727 20790
= 20791 1
+ 20454 20788
+ 51 20793
+ 20458 20790
+ 51 20795
= 20796 216
= 20795 1
+ 2475 20788
+ 1 20799
+ 339 20790
+ 5 20801
= 20802 8
spec 20487 20259 20488
refl 20800
law 20805
subst 20803 20799 20463 20804 20806
spec 20494 20788 20495
subst 20798 20800 20730 20807 20808
refl 20794
law 20810
subst 20797 20793 20730 20809 20811
spec 20773 20788 20774
subst 20792 20794 20731 20812 20813
* 1 20724
+ 20777 20815
* 5 20727
+ 20780 20817
= 20818 1
+ 20724 20815
+ 20727 20817
= 20821 20771
= 20817 1
+ 52 20536
+ 16941 20538
= 20825 1
+ 1 20536
+ 5 20538
= 20828 8
refl 20827
law 20830
subst 20829 20536 20259 20545 20831
+ 1 20538
= 20825 20833
refl 20824
law 20835
subst 20834 52 1 17003 20836
subst 20826 20827 20788 20832 20837
spec 17010 20454 17011
subst 20823 20824 20788 20838 20839
refl 20820
law 20841
subst 20822 20815 20788 20840 20842
+ 1 20817
= 20818 20844
= 20780 1
+ 2485 20577
+ 2485 20579
= 20848 1
+ 51 20577
+ 51 20579
= 20851 216
refl 20850
law 20853
subst 20852 20577 20454 20606 20854
= 20848 20610
refl 20847
law 20857
subst 20856 2485 51 2520 20858
subst 20849 20850 20724 20855 20859
spec 5968 20454 5974
subst 20846 20847 20724 20860 20861
refl 20816
law 20863
subst 20845 20777 20724 20862 20864
subst 20819 20820 20789 20843 20865
spec 4267 20724 20633
subst 20787 20816 20789 20866 20867
subst 20787 20789 20731 20814 20868
refl 20784
law 20870
subst 20786 20778 20731 20869 20871
+ 1 20781
= 20782 20873
refl 20779
law 20875
subst 20874 20777 20724 20862 20876
subst 20783 20784 20732 20872 20877
* 20726 1
+ 55 4265
= 20879 20880
spec 4268 216 4269
spec 20881 20724 20882
subst 20729 20779 20732 20878 20883
subst 20729 20732 20266 20776 20884
* 193 1
s 20886
* 20723 20887
* 20726 20256
= 20889 20879
= 20256 1
+ 20454 51
+ 20458 51
= 20893 1
+ 51 2475
+ 1 20895
spec 18372 2475 18374
+ 2475 51
+ 1 20898
+ 339 51
+ 5 20900
= 20901 8
= 20321 20658
spec 15 2475 2218
spec 20903 51 20904
refl 20899
law 20906
subst 20902 20898 20895 20905 20907
spec 20494 51 20495
subst 20894 20899 20896 20908 20909
subst 20894 20896 20724 20897 20910
s 20454
= 1 20893
+ 20454 0
s 20914
+ 20458 0
s 20916
= 20917 193
add0 20454
law 20919
refl 20915
law 20921
subst 20918 20914 20454 20920 20922
addS 20454 0
law 20924
subst 20894 20915 20912 20923 20925
refl 20892
law 20927
subst 20913 20892 20912 20926 20928
= 20256 193
= 20255 1
* 216 1
* 4264 5
= 20933 1
+ 55 2475
+ 719 339
= 20936 20658
refl 20935
law 20938
subst 20937 55 1 17488 20939
spec 4267 1 20633
subst 20934 20935 20454 20940 20941
= 20255 64
refl 20886
law 20944
subst 20943 193 216 19510 20945
subst 20931 20932 20454 20942 20946
refl 20887
law 20948
subst 20930 20886 20454 20947 20949
subst 20891 20912 20892 20929 20950
subst 20891 20892 20724 20911 20951
refl 20888
law 20953
subst 20890 20887 20724 20952 20954
* 1 20256
= 20257 20956
s 193
= 9938 1
+ 216 51
+ 4264 51
= 20961 1
+ 51 10389
+ 51 19464
= 20964 216
refl 20963
law 20966
subst 20965 10389 216 19496 20967
spec 4891 51 19491
subst 20962 20963 20723 20968 20969
s 216
= 1 20961
+ 216 0
s 20973
+ 4264 0
s 20975
= 20976 193
add0 216
law 20978
refl 20974
law 20980
subst 20977 20973 216 20979 20981
addS 216 0
law 20983
subst 20962 20974 20971 20982 20984
refl 20960
law 20986
subst 20972 20960 20971 20985 20987
= 9938 193
refl 20958
law 20990
subst 20989 193 216 19510 20991
subst 20959 20971 20960 20988 20992
subst 20959 20960 20723 20970 20993
* 20958 20887
refl 20995
law 20996
subst 20957 20958 20723 20994 20997
subst 20258 20888 20725 20955 20998
subst 20258 20725 20266 20885 20999
subst 20258 20266 20269 20722 21000
subst 20253 193 5 20254 21001
mp 20247 20248 21002
intro 21003
mp 20244 2218 21004
intro 21005
gen 21006
mp 196 20238 21007
intro 21008
dne 21009
intro 21010
gen 21011
mp 347 20236 21012
intro 21013
spec 198 1 2218
= 0 1
imp 21016 89
imp 229 21017
spec 189 0 2218
spec 21018 1 21019
mp 229 21020 2218
subst 2511 1 0 2218 2515
mp 21016 21021 21022
intro 21023
mp 192 21015 21024
intro 21025
gen 21026
mp 338 21014 21027
intro 21028
imp 316 89
all 21030
= 15542 17
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
imp 616 21036
imp 21037 89
imp 21038 89
all 21039
imp 21040 89
* 193 5
spec 300 21042 2218
spec 21041 17 21043
imp 624 89
all 21045
imp 21046 89
spec 21045 1 2218
imp 15549 624
* 381 1
+ 21050 5
= 21051 512
imp 21052 89
all 21053
imp 21054 89
imp 21055 89
imp 9439 21056
imp 21057 89
imp 21058 9448
all 21059
= 309 519
imp 21061 89
all 21062
imp 21063 89
imp 21064 89
imp 307 21065
imp 21066 89
= 519 318
imp 21068 89
all 21069
imp 21070 89
imp 21071 89
imp 307 21072
imp 21073 89
imp 21067 21074
all 21075
all 21076
spec 329 112 2218
spec 21077 17 21078
spec 21060 5 21079
spec 21049 1 21080
mp 316 21081 2218
mp 325 21048 21082
intro 21083
mp 21047 2218 21084
intro 21085
gen 21086
mp 21031 21044 21087
intro 21088
dne 21089
gen 21090
gen 21091
gen 21092
mp 336 21029 21093
intro 21094
mp 315 2218 15676
intro 21096
dne 21097
mp 307 2218 21098
mp 313 2218 2218
intro 21100
intro 21101
mp 315 2218 21102
intro 21103
dne 21104
spec 464 1 2218
= 1 15689
subst 21107 309 127 2218 15700
subst 7769 309 318 15701 21108
mp 319 21106 21109
intro 21110
mp 466 2218 21111
intro 21112
gen 21113
mp 312 21105 21114
intro 21115
dne 21116
mp 322 21099 21117
intro 21118
intro 21119
gen 21120
gen 21121
gen 21122
gen 21123
mp 330 21095 21124
intro 21125
= 289 168
imp 21127 89
all 21128
imp 21129 89
imp 21130 89
imp 287 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 299 21136
all 21137
= 7 168
imp 21139 89
all 21140
imp 21141 89
+ 1300 5
= 21143 0
imp 21144 89
all 21145
imp 21146 89
imp 21147 89
imp 21142 21148
imp 21149 89
imp 21150 89
all 21151
imp 21152 89
ind 299
+ 58 0
= 21155 0
imp 21156 89
all 21157
imp 21158 89
imp 21159 89
imp 220 21160
imp 21161 89
spec 21151 0 2218
mp 220 2218 19433
* 193 0
+ 21165 0
= 21166 0
spec 21157 0 2218
* 6 0
+ 21169 0
= 21170 1
mul0 193
law 21172
add0 21165
law 21174
subst 21171 21165 0 21173 21175
mp 21167 21168 21176
intro 21177
mp 21159 21164 21178
intro 21179
mp 21162 21163 21180
intro 21181
mp 21153 21154 21182
+ 571 5
= 21184 283
imp 21185 89
all 21186
imp 21187 89
imp 21188 89
imp 18541 21189
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
mp 293 2218 2218
intro 21195
intro 21196
mp 295 2218 21197
intro 21198
dne 21199
+ 12151 5
= 21201 561
imp 21202 89
all 21203
imp 21204 89
imp 21205 89
imp 18632 21206
imp 21207 89
imp 21208 89
all 21209
imp 21210 89
= 6 283
imp 21212 89
= 9653 561
imp 21214 89
all 21215
imp 21216 89
+ 571 168
= 21218 283
imp 21219 89
all 21220
imp 21221 89
imp 21222 89
imp 21217 21223
imp 21224 89
spec 21209 6 2218
imp 19463 89
= 9658 5
imp 21228 89
all 21229
imp 21230 89
imp 21227 21231
imp 6919 21232
spec 210 6 2218
spec 21233 283 21234
mp 14920 21235 2218
mp 21213 21236 2218
mp 21217 2218 21237
+ 288 6
= 21239 168
spec 21220 1 2218
+ 568 168
= 21242 1
s 289
s 15722
= 21245 193
refl 21244
law 21247
subst 21246 289 17 2218 21248
addS 288 5
law 21250
subst 21243 21244 168 21249 21251
mp 21240 21241 21252
intro 21253
mp 21222 21238 21254
intro 21255
mp 21225 21226 21256
intro 21257
mp 21211 2218 21258
intro 21259
+ 571 0
= 21261 283
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
imp 16471 21266
imp 21267 89
spec 21209 0 2218
spec 220 112 2218
mp 16471 2218 21270
* 283 193
+ 21272 0
= 21273 168
spec 21263 193 2218
+ 16163 0
= 21276 1
+ 288 283
= 16004 1
+ 64 1
+ 64 168
= 21280 21281
= 1 561
= 1 168
refl 6
law 21285
subst 21284 6 283 2218 21286
refl 283
law 21288
subst 21283 283 6 21287 21289
+ 58 6
refl 21291
law 21292
subst 21282 6 283 21290 21293
subst 21279 21239 168 21252 21294
mulS 283 1
law 21296
add0 21272
law 21298
subst 21277 21272 21278 21297 21299
subst 21277 21278 168 21295 21300
mp 21274 21275 21301
intro 21302
mp 21265 21271 21303
intro 21304
mp 21268 21269 21305
intro 21306
mp 21211 2218 21307
intro 21308
mp 21213 21260 21309
intro 21310
dne 21311
mp 21211 2218 21312
intro 21313
gen 21314
mp 292 21200 21315
intro 21316
dne 21317
intro 21318
mp 295 2218 15895
intro 21320
dne 21321
mp 287 21319 21322
mp 21194 2218 21323
intro 21324
gen 21325
mp 298 2218 21326
intro 21327
dne 21328
intro 21329
gen 21330
mp 21138 21183 21331
gen 21332
mp 301 21126 21333
intro 21334
= 8 283
imp 21336 89
all 21337
imp 21338 89
imp 21339 268
imp 229 21340
all 21341
imp 21342 272
imp 21343 89
imp 21344 89
imp 229 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
imp 280 21350
all 21351
= 8 0
imp 21353 89
all 21354
imp 21355 89
imp 21356 268
imp 229 21357
all 21358
imp 21359 200
imp 21360 89
imp 21361 89
imp 229 21362
imp 21363 89
imp 21364 89
all 21365
imp 21366 89
ind 280
= 59 168
imp 21369 89
all 21370
imp 21371 89
imp 21356 21372
imp 229 21373
all 21374
imp 102 89
imp 21375 21376
imp 21377 89
imp 21378 89
imp 220 21379
imp 21380 89
spec 21365 193 2218
= 216 0
imp 21383 89
all 21384
imp 21385 89
spec 181 0 2218
imp 108 229
imp 225 21388
all 21389
spec 125 51 2218
spec 21390 1 21391
spec 21389 0 21392
mp 229 21393 2218
mp 21356 21394 2218
mp 21386 21387 21395
intro 21396
dne 21397
intro 21398
intro 21399
gen 21400
mp 21375 2218 21401
mp 102 21402 15524
intro 21403
mp 21378 21164 21404
intro 21405
mp 21381 21382 21406
intro 21407
mp 21367 21368 21408
= 8 561
imp 21410 89
all 21411
imp 21412 89
imp 21413 268
imp 229 21414
all 21415
imp 635 89
imp 21416 21417
imp 21418 89
imp 21419 89
imp 229 21420
imp 21421 89
imp 21422 89
all 21423
imp 21424 89
* 5 168
= 216 21426
imp 21427 89
all 21428
imp 21429 89
* 17 283
= 59 21431
imp 21432 89
all 21433
imp 21434 89
imp 21339 21435
imp 229 21436
all 21437
= 113 21426
imp 21439 89
all 21440
imp 21441 89
imp 21442 89
imp 21438 21443
imp 21444 89
imp 21445 89
imp 21430 21446
imp 21447 89
spec 21423 20700 2218
= 216 168
imp 21450 89
all 21451
imp 21452 89
spec 236 1 2218
spec 235 6 21454
mp 229 21455 2218
spec 220 5 2218
mp 21453 21456 21457
mp 21430 2218 21458
imp 21284 89
= 70 112
imp 21461 89
all 21462
imp 21463 89
= 70 148
imp 21465 89
all 21466
imp 21467 89
imp 21464 21468
spec 249 1 2218
spec 248 5 21470
spec 21469 168 21471
imp 363 416
imp 229 21473
spec 21474 1 2218
mp 229 21475 2218
spec 251 17 18754
spec 209 168 16256
mp 21339 21478 2218
mp 21460 21479 2218
mp 287 21477 21480
mp 264 21476 21481
mp 268 21472 21482
mp 21435 2218 21483
intro 21484
= 64 21426
spec 21433 5 2218
= 1818 21431
subst 2511 1 168 2218 2515
* 1 283
= 288 21490
spec 66 168 2218
spec 21491 5 21492
subst 21488 168 1 21489 21493
mp 21486 21487 21494
intro 21495
mp 21435 2218 21496
intro 21497
mp 21460 21485 21498
intro 21499
dne 21500
intro 21501
intro 21502
gen 21503
mp 21438 2218 21504
= 8 21426
imp 21506 89
all 21507
imp 21508 89
spec 14719 1 14720
spec 16412 20700 21510
mp 121 21511 2218
spec 259 1 2218
spec 258 6 21513
mp 21453 21514 21457
mp 21509 21512 21515
mp 21442 21505 21516
intro 21517
mp 21445 21459 21518
intro 21519
mp 21448 21449 21520
intro 21521
intro 21522
mp 121 2218 2218
intro 21524
intro 21525
mp 273 2218 21526
intro 21527
dne 21528
mp 121 21523 21529
intro 21530
mp 271 2218 2218
intro 21532
intro 21533
mp 273 2218 21534
intro 21535
dne 21536
mp 271 21531 21537
intro 21538
mp 274 2218 2218
intro 21540
intro 21541
mp 276 2218 21542
intro 21543
dne 21544
mp 274 21539 21545
intro 21546
mp 276 2218 14877
intro 21548
dne 21549
mp 229 21547 21550
intro 21551
mp 277 21552 2218
mp 21425 2218 21553
intro 21554
gen 21555
mp 279 2218 21556
intro 21557
dne 21558
intro 21559
gen 21560
mp 21352 21409 21561
gen 21562
mp 282 21335 21563
intro 21564
+ 16944 1
= 21566 69
imp 21567 89
all 21568
imp 21569 89
= 25 16944
imp 21571 89
all 21572
imp 21573 89
= 113 4425
imp 21575 89
all 21576
imp 21577 89
+ 4425 1
= 21579 5
imp 21580 89
all 21581
imp 21582 89
imp 21583 121
imp 21578 21584
spec 16413 16941 16414
spec 21585 59 21586
= 5 16941
spec 16259 16941 16260
= 1 16944
refl 16941
law 21591
subst 21590 16941 5 16967 21592
mp 21588 21589 21593
mp 21574 21587 21594
= 21579 148
imp 21596 89
all 21597
imp 21598 89
imp 229 21599
imp 18563 21600
= 147 3960
imp 21602 89
all 21603
imp 21604 89
imp 108 21605
imp 16463 21606
all 21607
+ 4478 1
= 21609 148
imp 21610 89
all 21611
imp 21612 89
imp 108 21613
imp 13338 21614
all 21615
all 21616
spec 157 5 2218
spec 21617 5 21618
spec 21608 51 21619
spec 21601 1 21620
mp 14912 21621 14914
mp 229 21622 2218
mp 21570 21595 21623
intro 21624
gen 21625
gen 21626
mp 260 21565 21627
intro 21628
+ 19466 1
= 21630 19464
imp 21631 89
all 21632
imp 21633 89
= 17640 18
imp 21635 89
all 21636
imp 21637 89
imp 21638 16410
all 21639
spec 166 5 2218
spec 21640 1 21641
spec 164 51 21642
= 169 19464
imp 21644 89
all 21645
imp 21646 89
= 21630 168
imp 21648 89
all 21649
imp 21650 89
+ 17909 1
= 21652 283
imp 21653 89
all 21654
imp 21655 89
= 21652 5
imp 21657 89
all 21658
imp 21659 89
imp 6919 21660
imp 21656 21661
+ 17114 1
= 21663 17
imp 21664 89
all 21665
imp 21666 89
= 21663 5
imp 21668 89
all 21669
imp 21670 89
imp 108 21671
imp 21667 21672
all 21673
spec 125 19464 2218
spec 21674 6 21675
spec 21662 10389 21676
= 19464 6
imp 19468 21660
spec 110 19464 2218
spec 21679 6 21680
subst 21284 6 4264 19484 21286
subst 19468 4264 6 21682 19465
mp 21678 21681 21683
mp 21651 21677 21684
= 7 19464
imp 21686 89
all 21687
imp 21688 89
= 665 168
imp 21690 89
all 21691
imp 21692 89
imp 186 6919
imp 21693 21694
spec 6932 193 6933
spec 21695 10389 21696
mp 173 21697 2218
= 193 10389
imp 19494 186
spec 110 193 2218
spec 21700 10389 21701
subst 19497 10389 216 19496 19508
subst 19494 216 10389 21703 19510
mp 21699 21702 21704
mp 21689 21698 21705
mp 21647 21685 21706
mp 21634 21643 21707
intro 21708
gen 21709
gen 21710
mp 253 21629 21711
intro 21712
= 3957 348
imp 21714 89
all 21715
imp 21716 89
* 112 64
= 21718 69
spec 21715 64 2218
* 127 877
= 21721 1
* 238 5
* 3960 17
= 21724 1818
refl 21723
law 21726
subst 21725 238 17 2218 21727
= 1 21724
spec 3988 1 3989
spec 3963 5 21730
subst 21729 21723 21718 21731 21727
subst 21722 21723 69 21728 21732
mp 21719 21720 21733
intro 21734
mp 21717 2218 21735
intro 21736
gen 21737
mp 241 2218 21738
intro 21739
dne 21740
intro 21741
gen 21742
gen 21743
gen 21744
mp 250 21713 21745
intro 21746
+ 2485 1
= 21748 69
imp 21749 89
all 21750
imp 21751 89
= 216 2485
imp 21753 89
all 21754
imp 21755 89
= 21748 5
imp 21757 89
all 21758
imp 21759 89
imp 21760 229
imp 21756 21761
spec 21390 2485 21391
spec 21762 59 21763
= 51 2485
= 51 1
imp 21766 229
spec 110 51 2218
spec 21767 2485 21768
= 1 2485
refl 2485
law 21771
subst 21770 2485 51 2520 21772
mp 21765 21769 21773
mp 21756 21764 21774
= 21748 148
imp 21776 89
all 21777
imp 21778 89
imp 229 21779
imp 493 21780
= 16482 3960
imp 21782 89
all 21783
imp 21784 89
imp 108 21785
imp 359 21786
all 21787
spec 16497 5 16498
spec 21788 51 21789
spec 21781 1 21790
mp 225 21791 2218
mp 229 21792 2218
mp 21752 21775 21793
intro 21794
intro 21795
gen 21796
gen 21797
mp 237 21747 21798
intro 21799
imp 97 220
spec 175 0 2218
spec 21801 1 21802
mp 97 21803 18523
gen 21804
mp 221 21800 21805
intro 21806
spec 6932 1 6933
spec 18517 5 21808
spec 9919 1 9920
mp 108 21810 2218
mp 187 21811 2218
mp 186 21809 21812
mp 204 21813 2218
mp 10412 10413 21814
intro 21815
dne 21816
intro 21817
intro 21818
gen 21819
gen 21820
mp 215 21807 21821
intro 21822
mp 192 21015 2218
= 562 112
imp 21825 89
all 21826
imp 21827 89
spec 21826 1 2218
+ 561 5
= 21830 1
refl 135
law 21832
subst 13799 135 17 2218 21833
subst 2479 17 135 21834 2483
= 21830 128
+ 51 13197
+ 112 193
+ 127 6
= 1 21839
= 21839 1
+ 112 216
+ 127 4264
= 21843 1
+ 51 113
+ 51 14546
= 21846 216
spec 17338 1 17339
refl 21845
law 21849
subst 21847 113 13197 21848 21850
+ 127 216
+ 51 128
= 21852 21853
spec 17350 51 17351
spec 21854 1 21855
subst 21844 21845 21837 21851 21856
= 21839 128
refl 21838
law 21859
subst 21858 193 216 19510 21860
subst 21841 21842 21837 21857 21861
subst 21840 21838 21837 21862 21860
+ 17713 1
+ 17090 5
= 21865 1
+ 17090 1
= 21867 21853
spec 4892 112 4893
spec 21868 1 21869
subst 21866 21845 21837 21851 21870
= 21830 13
refl 665
law 21873
subst 21872 283 17713 17927 21874
subst 21831 21864 21837 21871 21875
subst 21831 21837 21838 21863 21876
subst 21836 193 5 20254 21877
subst 21831 135 17 21835 21878
mp 18512 21829 21879
intro 21880
mp 21828 2218 21881
intro 21882
gen 21883
mp 196 21824 21884
intro 21885
dne 21886
mp 18515 2218 21887
intro 21888
= 112 113
= 1 17913
refl 19470
law 21892
subst 21891 19470 17 19873 21893
subst 21890 0 1 21022 21894
subst 9113 25 5 2218 21895
mp 37 2218 21896
intro 21897
dne 21898
mp 18515 2218 21899
intro 21900
mp 192 21889 21901
intro 21902
dne 21903
mp 18515 2218 21904
intro 21905
gen 21906
mp 107 2218 21907
intro 21908
dne 21909
intro 21910
intro 21911
gen 21912
gen 21913
mp 211 21823 21914
intro 21915
imp 186 89
= 8 168
imp 21918 89
all 21919
imp 21920 89
imp 21917 21921
all 21922
imp 206 21923
all 21924
imp 97 89
imp 21926 21356
all 21927
ind 206
mp 97 2218 18523
intro 21930
dne 21931
intro 21932
gen 21933
mp 21928 21929 21934
= 25 283
imp 21936 89
all 21937
imp 21938 89
spec 175 1 2218
spec 174 17 21940
imp 21417 363
spec 21942 1 2218
= 562 6
imp 21944 89
all 21945
imp 21946 89
imp 635 21947
spec 175 17 2218
spec 21948 1 21949
mp 121 21950 2218
subst 6929 193 5 20254 21951
mp 18515 2218 21952
intro 21953
mp 272 21943 21954
mp 264 21941 21955
subst 21413 193 5 20254 21956
mp 21939 2218 21957
intro 21958
gen 21959
mp 196 21824 21960
intro 21961
dne 21962
mp 21921 2218 21963
intro 21964
spec 97 6 2218
subst 21339 0 1 21022 21966
mp 21921 2218 21967
intro 21968
mp 192 21965 21969
intro 21970
dne 21971
intro 21972
gen 21973
intro 21974
gen 21975
mp 21925 21935 21976
mp 207 21916 21977
intro 21978
= 193 0
imp 21980 89
= 6 193
imp 21982 89
all 21983
imp 21984 89
imp 21981 21985
imp 198 21986
all 21987
imp 13296 89
= 0 193
imp 21990 89
all 21991
imp 21992 89
imp 21989 21993
ind 198
mp 13296 2218 13314
intro 21996
dne 21997
intro 21998
mp 21994 21995 21999
= 193 193
spec 21983 1 2218
refl 193
law 22003
mp 22001 22002 22004
intro 22005
intro 22006
intro 22007
gen 22008
mp 21988 22000 22009
mp 199 21979 22010
intro 22011
mp 186 21809 2218
spec 110 1 2218
spec 109 5 22014
subst 2489 5 1 2218 2506
mp 2511 22015 22016
mp 204 22013 22017
mp 10412 10413 22018
intro 22019
intro 22020
gen 22021
gen 22022
mp 190 22012 22023
intro 22024
nz 1
law 22026
+ 5 193
= 22028 13302
+ 1 6
= 22030 10371
= 6 0
imp 22031 22032
+ 1 168
= 22034 13
= 168 5
imp 22035 22036
all 22037
spec 46 193 2218
spec 22038 0 22039
spec 22033 5 22040
+ 17 6
= 22042 1
= 1 19470
refl 13302
law 22045
subst 22044 13302 5 19474 22046
subst 19447 5 13302 22047 2218
+ 17 4264
= 22049 1
+ 17 216
= 22051 19457
spec 17192 51 17193
spec 22052 1 22053
subst 22050 4890 19444 19455 22054
= 22042 25
refl 22028
law 22057
subst 22056 193 216 19510 22058
subst 22043 18371 19444 22055 22059
subst 22043 19444 7 19489 22060
subst 22043 7 13302 22048 22061
mp 22029 22041 22062
mp 21980 22027 22063
mp 89 2218 22064
intro 22065
gen 22066
mp 179 2218 22067
intro 22068
dne 22069
intro 22070
gen 22071
mp 182 22025 22072
intro 22073
spec 21691 1 2218
+ 283 5
= 22076 193
subst 13206 25 5 2218 13228
subst 2489 5 25 22078 2506
= 22076 1
+ 51 42
s 25
s 135
= 1 22083
= 22083 1
+ 42 51
+ 5 112
+ 22087 51
= 22088 1
+ 1 19448
spec 18372 17 18374
+ 1 19466
+ 5 17909
= 22093 8
refl 22092
law 22095
subst 22094 19466 19448 19868 22096
+ 22087 1
= 22098 17190
spec 22 17 16890
spec 22099 51 22100
subst 22089 22092 22090 22097 22101
subst 22089 22090 22081 22091 22102
s 42
= 1 22088
+ 42 0
s 22106
+ 22087 0
s 22108
= 22109 193
add0 42
law 22111
refl 22107
law 22113
subst 22110 22106 42 22112 22114
addS 42 0
law 22116
subst 22089 22107 22104 22115 22117
refl 22086
law 22119
subst 22105 22086 22104 22118 22120
= 22083 193
spec 14726 1 14727
refl 22082
law 22124
subst 22122 25 42 22123 22125
subst 22085 22104 22086 22121 22126
subst 22085 22086 22081 22103 22127
subst 22084 22082 22081 22128 22125
+ 17713 5
= 22130 1
+ 51 135
= 22132 216
refl 19457
law 22134
subst 22133 25 42 22123 22135
= 21864 21845
spec 4892 17 4893
spec 22137 1 22138
subst 22131 19457 22081 22136 22139
= 22076 13
refl 169
law 22142
subst 22141 168 19448 19883 22143
subst 22080 19456 22081 22140 22144
subst 22080 22081 22082 22129 22145
subst 22077 25 5 22079 22146
mp 170 22075 22147
intro 22148
mp 21693 2218 22149
intro 22150
gen 22151
mp 107 2218 22152
intro 22153
dne 22154
intro 22155
gen 22156
gen 22157
mp 176 22074 22158
intro 22159
spec 130 1 2218
+ 113 5
= 22162 18
= 17640 113
= 14546 112
imp 22164 22165
= 14430 8
= 875 5
imp 22167 22168
all 22169
spec 40 113 2218
spec 22170 17 22171
spec 22166 5 22172
+ 14546 17
= 22174 1
+ 1 22087
+ 133 5
= 1 22177
= 22177 1
+ 17 127
+ 22180 5
= 22181 1
+ 5 13197
spec 32 112 17208
+ 17 14546
= 22185 25
refl 17190
law 22187
subst 22186 113 13197 21848 22188
+ 22180 1
+ 17 128
= 22190 22191
spec 16848 112 16849
spec 22192 1 22193
subst 22182 17190 22183 22189 22194
subst 22182 22183 22176 22184 22195
= 22177 13
spec 17338 5 17339
refl 159
law 22199
subst 22197 135 22087 22198 22200
subst 22179 22098 22176 22196 22201
subst 22178 159 22176 22202 22200
+ 13197 5
+ 5 127
+ 22205 17
= 22206 1
+ 1 135
+ 5 133
= 22209 8
refl 22208
law 22211
subst 22210 135 22087 22198 22212
+ 22205 1
= 22214 17359
spec 22 112 16890
spec 22215 5 22216
subst 22207 22208 22176 22213 22217
= 22174 42
refl 22162
law 22220
subst 22219 113 13197 21848 22221
subst 22175 22204 22176 22218 22222
subst 22175 22176 159 22203 22223
subst 22175 159 18 2218 22224
mp 22163 22173 22225
mp 114 22161 22226
intro 22227
mp 132 2218 22228
intro 22229
gen 22230
mp 162 2218 22231
intro 22232
dne 22233
intro 22234
gen 22235
gen 22236
gen 22237
mp 167 22160 22238
intro 22239
+ 4015 1
= 22241 146
imp 22242 89
all 22243
imp 22244 89
* 512 127
+ 22246 1
= 22247 4015
imp 22248 89
all 22249
imp 22250 89
+ 2039 3957
+ 4015 22252
= 22253 146
spec 22249 22252 2218
+ 4006 64
+ 22246 22256
= 22257 1996
refl 475
law 22259
subst 13402 475 127 2218 22260
subst 15691 127 475 22261 15693
* 13401 5
+ 4006 22263
+ 22246 22264
* 13401 1
= 22265 22266
= 1 14546
refl 113
law 22269
subst 22268 113 17 2218 22270
subst 2479 17 113 22271 2483
= 22265 1
+ 2039 1549
+ 2967 22274
+ 64 22275
* 475 113
* 13401 14546
= 1 22278
= 22278 1
+ 5 364
* 22281 13197
+ 17 512
* 22283 22205
= 22284 1
+ 64 2039
+ 2967 1549
+ 22286 22287
+ 877 4006
+ 1611 6062
+ 22289 22290
= 22291 1
+ 2039 22287
+ 64 22293
+ 4006 22290
+ 877 22295
= 22296 17591
+ 4006 16819
+ 1611 18905
= 22298 22299
spec 19927 2967 19928
spec 22300 1549 22301
refl 22294
law 22303
subst 22297 22293 22275 22302 22304
+ 22289 1
+ 877 18905
= 22306 22307
spec 17704 2039 17705
spec 22308 22287 22309
subst 22292 22294 22276 22305 22310
* 5 13197
* 364 13197
+ 22312 22313
* 17 22205
* 512 22205
+ 22315 22316
= 22317 1
+ 22286 22313
+ 22289 22316
= 22320 22306
= 22316 1
+ 4009 4015
+ 4029 22246
= 22324 1
+ 2967 4015
+ 1611 22246
= 22327 16819
spec 17423 112 17424
refl 22326
law 22330
subst 22328 4015 1549 22329 22331
+ 1 22246
= 22324 22333
refl 22323
law 22335
subst 22334 4009 2967 17425 22336
subst 22325 22326 22287 22332 22337
* 512 8
+ 4029 17422
= 22339 22340
* 519 8
* 519 5
+ 22343 20071
= 22342 22344
all 22345
spec 74 364 2218
spec 22346 1 22347
spec 22341 112 22348
subst 22322 22323 22287 22338 22349
refl 22319
law 22351
subst 22321 22313 22287 22350 22352
+ 1 22316
= 22317 22354
= 22315 1
+ 59 2039
+ 69 4006
= 22358 19752
refl 22357
law 22360
subst 22359 59 64 18961 22361
spec 16958 1 16959
spec 72 112 22363
subst 22356 22357 22286 22362 22364
refl 22314
law 22366
subst 22355 22312 22286 22365 22367
subst 22318 22319 22288 22353 22368
* 22283 1
+ 70 17422
= 22370 22371
spec 4723 364 4724
spec 22372 13197 22373
subst 22285 22314 22288 22369 22374
subst 22285 22288 22276 22311 22375
* 22281 113
* 22283 14546
= 22378 22370
refl 22377
law 22380
subst 22379 113 13197 21848 22381
* 1 14546
= 22278 22383
spec 17052 5 17053
refl 22277
law 22386
subst 22384 475 22281 22385 22387
subst 22280 22377 22282 22382 22388
subst 22280 22282 22276 22376 22389
subst 22279 22277 22276 22390 22387
+ 2967 2039
+ 64 22392
+ 1549 22393
+ 1611 4006
+ 877 22395
+ 6062 22396
= 22397 1
+ 1549 22392
+ 64 22399
+ 6062 22395
+ 877 22401
= 22402 17591
= 22401 1
+ 1549 2039
+ 2967 22405
+ 6062 4006
+ 1611 22407
= 22408 16819
+ 6062 1
+ 1 6062
= 22410 22411
spec 15 1549 2218
spec 22412 2039 22413
refl 22406
law 22415
subst 22409 22405 22274 22414 22416
+ 6062 16819
+ 1611 22410
= 22418 22419
+ 9409 8
+ 9409 1
+ 5 22422
= 22421 22423
all 22424
spec 34 1549 2218
spec 22425 2967 22426
spec 22420 2039 22427
subst 22404 22406 22275 22417 22428
refl 22400
law 22430
subst 22403 22399 22275 22429 22431
+ 6062 17591
+ 877 22410
= 22433 22434
spec 22425 64 22426
spec 22435 22392 22436
subst 22398 22400 22276 22432 22437
* 475 1
+ 2039 22439
+ 1549 22440
+ 6062 22264
= 22442 22410
= 22264 1
+ 64 2967
+ 2039 22445
+ 877 1611
+ 4006 22447
= 22448 1
+ 2039 2967
+ 64 22450
+ 4006 1611
+ 877 22452
= 22453 17591
spec 19753 2967 19754
refl 22451
law 22456
subst 22454 22450 22392 22455 22457
+ 4006 17591
= 22459 22307
spec 19927 64 19928
spec 22460 2967 22461
subst 22449 22451 22393 22458 22462
= 22264 18905
= 22263 1
* 22281 1
* 22283 5
= 22467 1
+ 59 4009
+ 69 4029
= 22470 1
+ 64 4009
+ 877 4029
= 22473 17591
refl 22472
law 22475
subst 22474 4009 2967 17425 22476
= 22470 17429
refl 22469
law 22479
subst 22478 59 64 18961 22480
subst 22471 22472 22445 22477 22481
spec 22372 1 22373
subst 22468 22469 22445 22482 22483
= 22263 64
refl 22439
law 22486
subst 22485 475 22281 22385 22487
subst 22465 22466 22445 22484 22488
refl 22440
law 22490
subst 22464 22439 22445 22489 22491
subst 22444 22446 22393 22463 22492
refl 22441
law 22494
subst 22443 22440 22393 22493 22495
+ 1 22264
= 22265 22497
+ 4015 22440
refl 22499
law 22500
subst 22498 4015 1549 22329 22501
subst 22273 22441 22394 22496 22502
subst 22273 22394 22276 22438 22503
subst 22273 22276 22277 22391 22504
subst 22267 113 17 22272 22505
subst 22258 475 127 22262 22506
mp 22254 22255 22507
intro 22508
mp 22251 2218 22509
intro 22510
gen 22511
mp 116 2218 22512
intro 22513
dne 22514
mp 22245 2218 22515
intro 22516
gen 22517
mp 131 2218 22518
intro 22519
dne 22520
intro 22521
intro 22522
gen 22523
gen 22524
gen 22525
gen 22526
mp 158 22240 22527
intro 22528
+ 364 112
+ 22530 1
= 22531 133
imp 22532 89
all 22533
imp 22534 89
+ 512 127
+ 22536 1
= 22537 22530
imp 22538 89
all 22539
imp 22540 89
+ 22530 8
= 22542 133
spec 22539 8 2218
+ 22536 18
= 22545 13197
+ 13401 1
= 22545 22547
= 22545 1
+ 112 364
+ 5 22550
+ 1 22551
+ 475 113
+ 13401 14546
= 1 22554
= 22554 1
+ 22281 13197
+ 22283 22205
= 22558 1
+ 1 22550
+ 5 22560
spec 32 22550 17208
+ 364 13197
+ 5 22563
+ 512 22205
+ 17 22565
= 22566 25
= 22565 1
+ 1 22530
+ 5 22536
= 22570 8
spec 17052 112 17053
refl 22569
law 22573
subst 22571 22530 22550 22572 22574
+ 512 8
+ 5 1030
= 22576 22577
+ 519 8
+ 5 6903
= 22579 22580
all 22581
spec 34 364 2218
spec 22582 1 22583
spec 22578 112 22584
subst 22568 22569 22560 22575 22585
refl 22564
law 22587
subst 22567 22563 22560 22586 22588
+ 22283 1
+ 17 1030
= 22590 22591
spec 16848 364 16849
spec 22592 13197 22593
subst 22559 22564 22561 22589 22594
subst 22559 22561 22552 22562 22595
+ 22281 113
+ 22283 14546
= 22598 22590
refl 22597
law 22600
subst 22599 113 13197 21848 22601
+ 1 14546
= 22554 22603
refl 22553
law 22605
subst 22604 475 22281 22385 22606
subst 22556 22597 22557 22602 22607
subst 22556 22557 22552 22596 22608
subst 22555 22553 22552 22609 22606
+ 22550 13
+ 127 512
+ 22612 16899
= 22613 1
+ 1 22281
+ 112 22615
+ 5 22283
+ 127 22617
= 22618 1
+ 112 22281
+ 1 22620
+ 127 22283
+ 5 22622
= 22623 8
+ 127 25
= 22625 22191
spec 17350 5 17351
spec 22626 364 22627
refl 22621
law 22629
subst 22624 22620 22551 22628 22630
spec 17360 22281 17361
subst 22619 22621 22552 22631 22632
+ 364 13
+ 112 22634
+ 512 16899
+ 127 22636
= 22637 128
= 22636 1
+ 1 475
+ 5 13401
= 22641 8
refl 22640
law 22643
subst 22642 475 22281 22385 22644
spec 22578 5 22584
subst 22639 22640 22615 22645 22646
refl 22635
law 22648
subst 22638 22634 22615 22647 22649
+ 22612 1
+ 127 1030
= 22651 22652
+ 475 1
= 22654 17347
all 22655
spec 23 112 2218
spec 22656 364 22657
spec 22653 13 22658
subst 22614 22635 22616 22650 22659
subst 22614 22616 22552 22633 22660
+ 22550 8
+ 22612 18
= 22663 22651
refl 22662
law 22665
subst 22664 8 13 17150 22666
+ 1 18
= 22545 22668
refl 22542
law 22670
subst 22669 22530 22550 22572 22671
subst 22549 22662 22611 22667 22672
subst 22549 22611 22552 22661 22673
subst 22549 22552 22553 22610 22674
subst 22548 113 17 22272 22675
subst 22546 475 127 22262 22676
mp 22543 22544 22677
intro 22678
mp 22541 2218 22679
intro 22680
gen 22681
mp 116 2218 22682
intro 22683
dne 22684
mp 22535 2218 22685
intro 22686
gen 22687
mp 131 2218 22688
intro 22689
dne 22690
intro 22691
intro 22692
gen 22693
gen 22694
gen 22695
gen 22696
mp 145 22529 22697
intro 22698
= 17358 17
spec 13336 8 2218
+ 364 18
= 22702 1
= 22702 13
subst 876 14546 112 2218 14553
subst 7771 112 14546 22705 7779
+ 1 22205
+ 875 5
= 1 22708
= 22708 1
+ 14723 5
= 22711 1
+ 5 15724
spec 32 127 17208
+ 17 475
= 22715 25
spec 17115 1 17116
refl 17359
law 22718
subst 22716 128 15724 22717 22719
+ 14723 1
+ 17 12633
= 22721 22722
spec 16848 127 16849
spec 22723 1 22724
subst 22712 17359 22713 22720 22725
subst 22712 22713 22707 22714 22726
= 22708 13
spec 17115 5 17116
refl 17640
law 22730
subst 22728 14546 22205 22729 22731
subst 22710 22214 22707 22727 22732
subst 22709 17640 22707 22733 22731
+ 127 13
+ 364 16899
= 22736 1
+ 5 875
= 22738 8
refl 22603
law 22740
subst 22739 14546 22205 22729 22741
all 22578
spec 34 127 2218
spec 22743 1 22744
spec 17349 5 22745
subst 22737 22603 22707 22742 22746
= 22702 12633
refl 17358
law 22749
subst 22748 8 13 17150 22750
subst 22703 22735 22707 22747 22751
subst 22703 22707 17640 22734 22752
subst 22704 14546 112 22706 22753
subst 22703 113 17 22272 22754
mp 22700 22701 22755
intro 22756
mp 13338 2218 22757
intro 22758
gen 22759
mp 116 2218 22760
intro 22761
dne 22762
mp 16410 2218 22763
intro 22764
gen 22765
mp 116 2218 22766
intro 22767
dne 22768
intro 22769
intro 22770
gen 22771
gen 22772
gen 22773
mp 126 22699 22774
intro 22775
spec 106 0 2218
= 19470 1
subst 22778 5 1 2218 19474
mp 13303 22777 22779
intro 22780
intro 22781
gen 22782
gen 22783
mp 111 22776 22784
intro 22785
= 10389 193
spec 100 51 2218
= 1 6
subst 22789 193 216 19510 22004
subst 19498 216 193 22790 19496
mp 22787 22788 22791
intro 22792
gen 22793
mp 103 22786 22794
intro 22795
spec 95 1 2218
spec 3 1 2218
mp 3 22797 22798
intro 22799
gen 22800
mp 98 22796 22801
intro 22802
= 10371 1
spec 90 0 2218
mp 22804 22805 13309
intro 22806
gen 22807
mp 93 22803 22808
intro 22809
* 69 193
* 5 193
* 17 22812
= 22811 22813
imp 84 22814
all 22815
* 59 0
* 5 2597
= 22817 22818
ind 84
* 69 0
= 22821 1
* 5 0
* 17 0
= 22824 70
= 1 22823
mul0 1
law 22827
refl 2597
law 22829
subst 22826 2597 0 22828 22830
refl 22823
law 22832
subst 22825 0 2597 22831 22833
= 1 22824
mul0 5
law 22836
subst 22835 22823 0 22837 22833
subst 21016 22823 22818 22834 22838
mul0 59
law 22840
subst 22822 0 22818 22839 22841
mp 22819 22820 22842
* 348 6
= 22844 1
+ 82 69
* 348 5
+ 22847 348
= 22848 1
+ 83 69
+ 20178 348
= 22851 1
+ 59 5
* 17 22853
+ 69 17
* 112 22855
= 22856 238
* 17 6
= 1 22858
mulS 5 1
law 22860
refl 22812
law 22862
subst 22859 22812 22853 22861 22863
refl 22854
law 22865
subst 22857 22853 22812 22864 22866
= 1 22856
+ 69 1
* 112 22869
+ 20178 238
= 22870 22871
spec 17770 59 17771
spec 22872 5 22873
subst 22868 22854 22850 22874 22866
subst 22852 22854 22813 22867 22875
= 22848 19253
refl 22846
law 22878
subst 22877 82 83 2218 22879
subst 22849 22850 22813 22876 22880
mulS 69 1
law 22882
subst 22845 22846 22813 22881 22883
intro 22884
gen 22885
mp 22816 22843 22886
gen 22887
gen 22888
mp 87 22810 22889
intro 22890
* 953 5
= 22892 1
* 1 18
* 5 953
= 22895 1
+ 1818 64
+ 2039 877
= 22898 1
+ 70 64
+ 148 877
+ 148 1
= 22901 22902
spec 66 1 2218
spec 65 5 22904
refl 22900
law 22906
subst 22903 64 59 22905 22907
+ 1 877
= 22898 22909
spec 65 17 22904
refl 22897
law 22912
subst 22910 1818 70 22911 22913
subst 22899 22900 77 22908 22914
* 5 113
+ 2039 59
= 22916 22917
spec 73 17 16995
spec 22918 5 22919
subst 22896 22897 77 22915 22920
* 953 1
* 1 953
= 22922 22923
spec 66 18 2218
spec 22924 1 22925
subst 22893 22894 77 22921 22926
gen 22927
gen 22928
gen 22929
mp 81 22891 22930
intro 22931
* 17 22028
* 17 193
+ 69 22934
= 22933 22935
imp 72 22936
all 22937
* 5 10371
+ 59 22823
= 22939 22940
ind 72
* 17 13302
= 22943 1
= 69 1
+ 59 0
+ 69 0
= 22947 22869
refl 22946
law 22949
subst 22948 0 22823 22838 22950
= 1 22947
add0 59
law 22953
subst 22952 22946 59 22954 22950
subst 22945 22946 22940 22951 22955
= 22943 70
refl 22939
law 22958
subst 22957 10371 1 13309 22959
subst 22944 59 22940 22956 22960
mp 22941 22942 22961
* 112 22042
= 22963 1
* 17 9
s 18
* 112 22966
= 22967 1
+ 68 17
* 112 18
+ 22970 112
= 22971 1
+ 71 17
+ 348 148
+ 22974 112
= 22975 1
+ 70 17
+ 69 22977
+ 148 112
+ 348 22979
+ 348 1
= 22980 22981
* 112 6
= 1 22983
mulS 17 1
law 22985
refl 22934
law 22987
subst 22984 22934 22977 22986 22988
refl 22978
law 22990
subst 22982 22977 22934 22989 22991
+ 22974 1
+ 348 22902
= 22993 22994
+ 3969 5
+ 22996 1
+ 3969 8
= 22997 22998
all 22999
spec 23 69 2218
spec 23000 70 23001
spec 22995 17 23002
subst 22976 22978 22935 22992 23003
= 22971 13197
refl 22969
law 23006
subst 23005 68 71 2218 23007
subst 22972 22973 22935 23004 23008
mulS 17 8
law 23010
subst 22968 22969 22935 23009 23011
= 22963 238
addS 5 1
law 23014
refl 22933
law 23016
subst 23013 22028 9 23015 23017
subst 22964 22965 22935 23012 23018
intro 23019
gen 23020
mp 22938 22962 23021
gen 23022
gen 23023
mp 75 22932 23024
intro 23025
= 22812 21042
imp 65 23027
all 23028
= 2597 48
ind 65
= 22823 1
* 0 5
= 1 23033
spec 49 1 2218
refl 48
law 23036
subst 23034 48 0 23035 23037
subst 23032 0 48 23038 22828
mp 23030 23031 23039
= 22858 1
= 22855 1
+ 64 5
= 1 14069
spec 62 1 2218
spec 61 5 23045
refl 21042
law 23047
subst 23044 21042 23043 23046 23048
= 22855 42
refl 22853
law 23051
subst 23050 59 64 2218 23052
subst 23042 23043 21042 23049 23053
subst 23041 22853 21042 23054 22861
intro 23055
gen 23056
mp 23029 23040 23057
gen 23058
mp 67 23026 23059
intro 23060
* 6 193
+ 22812 193
= 23062 23063
imp 61 23064
all 23065
+ 2597 0
= 21165 23067
ind 61
= 21169 1
+ 22823 0
= 1 23071
add0 2597
law 23073
refl 23067
law 23075
subst 23072 23067 2597 23074 23076
subst 21016 2597 23067 23077 22831
subst 23070 0 23067 23078 21173
mp 23068 23069 23079
* 168 6
= 23081 1
+ 738 168
= 23083 1
+ 60 6
+ 69 5
+ 23086 168
= 23087 1
+ 60 5
s 23089
+ 23086 17
s 23091
= 23092 1
+ 22853 1
s 23094
+ 22855 5
s 23096
= 23097 1
+ 22853 193
+ 22855 6
= 23100 22030
refl 23099
law 23102
subst 23101 22853 22812 22864 23103
= 1 23100
addS 22853 1
law 23106
subst 23105 23099 23095 23107 23103
subst 23098 23099 23063 23104 23108
= 23092 193
+ 23086 1
+ 22869 5
= 23111 23112
+ 445 1
+ 22981 5
= 23114 23115
all 23116
spec 29 59 2218
spec 23117 1 23118
spec 23113 5 23119
refl 23090
law 23121
subst 23110 23089 23094 23120 23122
subst 23093 23095 23063 23109 23123
addS 60 5
law 23125
subst 23088 23090 23063 23124 23126
= 23083 22034
subst 23128 58 60 2218 21293
subst 23084 23085 23063 23127 23129
mulS 6 1
law 23131
subst 23082 21291 23063 23130 23132
intro 23133
gen 23134
mp 23066 23080 23135
gen 23136
mp 63 23061 23137
intro 23138
* 51 193
= 23140 193
imp 56 23141
all 23142
* 51 0
= 23144 0
ind 56
mul0 51
law 23147
mp 23145 23146 23148
* 51 6
= 23150 1
+ 55 51
+ 719 51
= 23153 1
+ 55 0
s 23155
+ 719 0
s 23157
= 23158 1
s 55
= 720 193
refl 23160
law 23162
subst 23161 55 1 2218 23163
= 23158 193
add0 55
law 23166
refl 23156
law 23168
subst 23165 23155 55 23167 23169
subst 23159 23160 193 23164 23170
addS 55 0
law 23172
subst 23154 23156 193 23171 23173
mulS 51 1
law 23175
subst 23151 23152 193 23174 23176
intro 23177
gen 23178
mp 23143 23149 23179
mp 57 23139 23180
intro 23181
= 16941 1
+ 2597 1
+ 22823 5
= 23185 1
= 23185 13
refl 23184
law 23188
subst 23187 2597 0 22828 23189
subst 23186 2 1 22798 23190
mulS 1 0
law 23192
subst 23183 23184 1 23191 23193
gen 23194
mp 54 23182 23195
intro 23196
* 0 193
= 23198 0
imp 49 23199
all 23200
* 0 0
= 23202 0
ind 49
mul0 0
law 23205
mp 23203 23204 23206
* 0 6
= 23208 1
+ 48 0
+ 23033 0
= 23211 1
add0 48
law 23213
subst 23212 48 0 2218 23214
mulS 0 1
law 23216
subst 23209 23210 0 23215 23217
intro 23218
gen 23219
mp 23201 23207 23220
mp 50 23197 23221
intro 23222
= 113 25
imp 23224 6554
= 128 8
= 127 5
imp 23226 23227
all 23228
spec 40 17 2218
spec 23229 5 23230
spec 23225 1 23231
= 135 1
= 22087 1
spec 14 5 19495
subst 23234 13 8 23235 2218
subst 23233 42 8 23236 22123
mp 36 23232 23237
intro 23238
gen 23239
gen 23240
gen 23241
mp 47 23223 23242
intro 23243
+ 17 193
= 23245 22028
imp 23246 37
imp 38 23247
all 23248
= 13302 10371
imp 23250 104
ind 38
subst 22778 10371 1 13309 2218
subst 6373 13302 1 23253 22047
intro 23254
mp 23251 23252 23255
= 22082 9
inj 25 8
law 23258
+ 112 6
= 23260 1
subst 23261 22028 9 23015 2218
= 1 23260
addS 17 1
law 23264
refl 23245
law 23266
subst 23263 23245 22082 23265 23267
subst 22085 23245 9 23262 23268
mp 23257 23259 23269
mp 36 2218 23270
intro 23271
intro 23272
gen 23273
mp 23249 23256 23274
gen 23275
gen 23276
mp 41 23244 23277
intro 23278
+ 112 18
= 23280 1
+ 953 5
= 23282 1
+ 16899 1
+ 17 112
+ 23285 1
= 23286 17618
spec 16848 17 16849
spec 23287 1 23288
= 23282 13
spec 14726 5 14727
refl 19
law 23292
subst 23290 18 16899 23291 23293
subst 23283 23284 31 23289 23294
= 1 23282
+ 953 1
= 23297 17617
spec 17642 5 17643
spec 23298 1 23299
subst 23296 19 20 23300 23293
subst 23281 19 31 23295 23301
gen 23302
gen 23303
gen 23304
mp 35 23279 23305
intro 23306
+ 17 13
+ 135 17
= 1 23309
spec 17642 1 17643
spec 16847 5 23311
refl 26
law 23313
subst 23310 26 23308 23312 23314
= 23280 113
refl 20
law 23317
subst 23316 8 13 17150 23318
subst 23281 23308 26 23315 23319
subst 23283 20 26 23320 23300
gen 23321
gen 23322
gen 23323
mp 30 23307 23324
intro 23325
+ 18 193
+ 17 22028
= 23327 23328
imp 21 23329
all 23330
+ 8 0
+ 5 10371
= 23332 23333
ind 21
+ 18 0
= 23336 1
= 1 13302
refl 10371
law 23339
subst 23338 10371 1 13309 23340
refl 8
law 23342
subst 13196 1 10371 23341 23343
add0 8
law 23345
subst 23337 8 23333 23344 23346
mp 23334 23335 23347
+ 953 6
= 23349 1
s 19
s 23282
= 23352 1
s 20
s 23280
= 23355 1
+ 17 9
+ 112 22966
= 23358 113
= 1 22042
subst 23360 22028 9 23015 22058
refl 23357
law 23362
subst 23359 9 22028 23361 23363
= 1 23358
addS 17 8
law 23366
subst 23365 23357 23354 23367 23363
subst 23356 23357 23328 23364 23368
= 23352 193
refl 23351
law 23371
subst 23370 19 20 2218 23372
subst 23353 23354 23328 23369 23373
addS 18 1
law 23375
subst 23350 23351 23328 23374 23376
intro 23377
gen 23378
mp 23331 23348 23379
gen 23380
gen 23381
mp 24 23326 23382
intro 23383
= 22028 19439
imp 14 23385
all 23386
= 10371 2
ind 14
+ 0 5
= 1 23390
refl 2
law 23392
subst 23391 2 1 22798 23393
subst 13303 1 2 23394 13309
mp 23388 23389 23395
= 22966 1
s 13
= 1 19442
spec 11 1 2218
spec 10 5 23400
subst 23399 19439 23398 23401 19512
= 22966 193
refl 9
law 23404
subst 23403 8 13 2218 23405
subst 23397 23398 19439 23402 23406
subst 22043 9 19439 23407 23015
intro 23408
gen 23409
mp 23387 23396 23410
gen 23411
mp 16 23384 23412
intro 23413
+ 6 193
s 22028
= 23415 23416
imp 10 23417
all 23418
+ 193 0
= 23420 19499
ind 10
+ 6 0
= 23423 1
subst 21982 1 10371 23341 22004
add0 193
law 23426
subst 23424 193 19499 23425 23427
mp 23421 23422 23428
+ 168 6
= 23430 1
s 7
s 19445
= 23433 1
s 9
s 22966
= 23436 193
refl 23435
law 23438
subst 23437 9 22028 23361 23439
= 23433 193
refl 23432
law 23442
subst 23441 7 9 2218 23443
subst 23434 23435 23416 23440 23444
addS 6 1
law 23446
subst 23431 23432 23416 23445 23447
intro 23448
gen 23449
mp 23419 23429 23450
gen 23451
mp 12 23414 23452
intro 23453
+ 0 193
= 23455 193
imp 3 23456
all 23457
+ 0 0
= 23459 0
ind 3
add0 0
law 23462
mp 23460 23461 23463
+ 0 6
= 23465 1
s 2
s 23390
= 23468 193
refl 23467
law 23470
subst 23469 2 1 2218 23471
addS 0 1
law 23473
subst 23466 23467 193 23472 23474
intro 23475
gen 23476
mp 23458 23464 23477
mp 4 23454 23478"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (∀ n7 : Nat, ((n7 = (n0 + n5)) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n7 * n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (∀ n7 : Nat, ((((((∀ n8 : Nat, (((n5 + n8) = n0) → False)) → False) → ((n5 + n7) = n0)) → ((((∀ n8 : Nat, (((n0 + n8) = n5) → False)) → False) → (n7 = 0)) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n7 * n6))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ n4)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n5)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n6 * n5))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n5)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n6 * n5))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n7)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n6))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (((n2 * n2) * n3) * n4))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (∀ n7 : Nat, ((n7 = (n0 + n5)) → ((∃ n8 : Nat, (((Nat.succ (n7 * n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n7 * n6))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (∀ n7 : Nat, ((((∃ n8 : Nat, ((n5 + n8) = n0)) → ((n5 + n7) = n0)) ∧ ((∃ n8 : Nat, ((n0 + n8) = n5)) → (n7 = 0))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n7 * n6))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ n4))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n8))) + n6)))))))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n5)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n6 * n5))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) * n8))) + n6)))))))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n5)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n6 * n5))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n7))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n11))) + n9)))))))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n9 * n8))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n6))) + n1)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) * n11))) + n9)))))))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n9 * n8))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)))))))) → (n1 = (((n2 * n2) * n3) * n4)))))))))))))))))) :=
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
