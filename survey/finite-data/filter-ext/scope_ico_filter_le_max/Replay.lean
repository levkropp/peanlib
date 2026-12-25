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
  peanis_table% "v n7
v n0
+ 0 1
v n6
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
+ 3 9
v n5
= 10 11
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 9 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
= 2 11
imp 25 5
all 26
imp 27 5
v n1
v n4
= 29 30
imp 28 31
+ 11 1
= 33 0
imp 34 5
all 35
imp 36 5
= 29 3
imp 37 38
imp 39 5
imp 32 40
imp 41 5
v n2
+ 43 1
= 44 3
imp 45 5
all 46
imp 47 5
+ 29 43
= 49 11
imp 48 50
= 14 43
imp 52 5
all 53
imp 54 5
= 43 19
imp 55 56
imp 57 5
imp 51 58
imp 59 5
s 29
+ 61 1
= 62 11
imp 63 5
all 64
imp 65 5
= 29 2
imp 67 5
imp 66 68
imp 69 5
imp 70 5
all 71
imp 72 5
= 33 29
imp 74 5
all 75
imp 76 5
imp 77 5
imp 73 78
imp 79 5
= 62 30
imp 81 5
all 82
imp 83 5
= 29 44
imp 85 5
imp 84 86
imp 87 5
imp 88 5
all 89
imp 90 5
imp 80 91
imp 91 80
imp 93 5
imp 92 94
imp 95 5
imp 60 96
imp 42 97
imp 24 98
all 99
all 100
all 101
all 102
all 103
all 104
all 105"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 11 9
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 20
+ 135 0
= 136 9
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 10 8
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 0 1
imp 150 83
s 0
= 8 152
imp 153 83
all 154
imp 155 83
imp 151 156
all 157
imp 97 83
= 11 20
imp 160 83
all 161
imp 162 83
imp 159 163
all 164
all 165
imp 93 83
= 136 8
imp 168 83
all 169
imp 170 83
imp 167 171
imp 97 172
all 173
all 174
= 28 101
imp 176 83
all 177
imp 178 83
imp 179 160
imp 106 150
imp 181 83
imp 180 182
imp 183 83
imp 184 180
all 185
all 186
all 187
= 10 20
imp 189 83
all 190
imp 191 83
imp 159 192
all 193
all 194
= 101 8
= 20 0
+ 101 20
= 198 11
imp 197 199
imp 196 200
all 201
all 202
all 203
all 204
+ 54 0
= 152 206
all 207
* 1 20
+ 209 0
= 8 210
imp 93 211
all 212
all 213
all 214
v n6
v n5
+ 216 217
= 218 20
+ 116 101
= 220 8
* 216 0
+ 222 116
* 217 0
+ 224 101
+ 223 225
+ 70 8
= 226 227
imp 221 228
imp 219 229
all 230
all 231
all 232
all 233
all 234
all 235
all 236
s 198
+ 238 0
= 239 124
imp 240 83
all 241
imp 242 83
imp 243 171
all 244
all 245
all 246
= 124 20
imp 121 248
= 102 116
imp 250 83
all 251
imp 252 83
= 8 1
imp 253 254
imp 255 83
imp 249 256
imp 257 83
= 117 8
imp 259 83
all 260
imp 261 83
= 10 101
imp 263 83
all 264
imp 265 83
= 8 117
imp 267 83
imp 266 268
imp 269 83
imp 270 83
all 271
imp 272 83
imp 266 273
imp 262 274
imp 258 275
all 276
all 277
all 278
all 279
= 0 8
imp 106 281
= 0 20
imp 179 283
imp 284 83
imp 282 285
imp 286 83
imp 287 284
all 288
all 289
all 290
imp 287 282
all 292
all 293
all 294
= 8 20
imp 121 296
= 8 101
imp 253 298
imp 299 83
imp 297 300
imp 301 83
imp 110 83
imp 262 303
imp 304 83
imp 97 305
imp 305 97
imp 307 83
imp 306 308
imp 309 83
imp 302 310
all 311
all 312
all 313
all 314
imp 171 83
imp 316 163
all 317
all 318
= 28 21
imp 320 83
all 321
imp 322 83
all 323
all 324
imp 171 243
all 326
all 327
all 328
imp 184 181
all 330
all 331
all 332
imp 266 83
imp 262 334
imp 335 83
imp 273 336
imp 258 337
all 338
all 339
all 340
all 341
= 10 116
imp 343 83
all 344
imp 345 83
= 8 28
imp 347 83
imp 346 348
imp 349 83
imp 350 83
all 351
imp 352 83
= 10 217
imp 354 83
all 355
imp 356 83
v n7
+ 358 0
= 8 359
imp 360 83
imp 357 361
imp 362 83
imp 363 83
all 364
imp 365 83
+ 217 0
= 367 8
imp 368 83
all 369
imp 370 83
imp 371 83
imp 366 372
imp 373 83
imp 353 374
imp 374 353
hyp
= 10 216
imp 378 83
all 379
imp 380 83
= 28 216
imp 382 83
all 383
imp 384 83
+ 8 20
= 386 217
imp 385 387
+ 216 0
= 389 20
imp 390 83
all 391
imp 392 83
= 20 1
imp 393 394
imp 395 83
imp 388 396
imp 397 83
= 102 358
imp 399 83
all 400
imp 401 83
+ 20 101
= 403 216
imp 402 404
= 359 101
imp 406 83
all 407
imp 408 83
= 101 1
imp 409 410
imp 411 83
imp 405 412
imp 413 83
= 10 358
imp 415 83
all 416
imp 417 83
= 8 102
imp 419 83
imp 357 420
imp 421 83
imp 422 83
all 423
imp 424 83
imp 418 425
imp 110 426
imp 414 427
v n8
= 117 429
imp 430 83
all 431
imp 432 83
= 124 358
imp 433 434
+ 429 0
= 436 116
imp 437 83
all 438
imp 439 83
imp 440 254
imp 441 83
imp 435 442
imp 443 83
= 10 429
imp 445 83
all 446
imp 447 83
imp 448 273
imp 262 449
imp 444 450
all 451
= 367 101
imp 453 83
all 454
imp 455 83
+ 116 8
= 457 20
imp 456 458
= 102 217
imp 460 83
all 461
imp 462 83
imp 463 254
imp 464 83
imp 459 465
imp 466 83
= 8 367
imp 468 83
imp 266 469
imp 470 83
imp 471 83
all 472
imp 473 83
imp 266 474
imp 371 475
imp 467 476
all 477
all 478
spec 279 8 377
spec 479 217 480
spec 452 20 481
spec 428 0 482
mp 398 483 377
= 359 8
imp 485 83
all 486
imp 487 83
imp 488 372
imp 489 83
imp 97 490
imp 490 97
imp 492 83
imp 491 493
= 359 217
imp 495 83
all 496
imp 497 83
= 8 116
imp 498 499
= 367 358
imp 501 83
all 502
imp 503 83
= 8 216
imp 504 505
imp 506 83
imp 500 507
imp 508 83
= 436 216
imp 510 83
all 511
imp 512 83
= 20 217
imp 513 514
= 389 429
imp 516 83
all 517
imp 518 83
= 20 358
imp 519 520
imp 521 83
imp 515 522
imp 523 83
= 436 8
imp 525 83
all 526
imp 527 83
= 389 8
imp 529 83
all 530
imp 531 83
imp 532 83
imp 528 533
imp 534 83
imp 110 535
imp 535 110
imp 537 83
imp 536 538
imp 539 83
imp 524 540
v n9
+ 542 0
= 543 358
imp 544 83
all 545
imp 546 83
imp 547 505
= 359 542
imp 549 83
all 550
imp 551 83
= 8 429
imp 552 553
imp 554 83
imp 548 555
imp 556 83
= 543 8
imp 558 83
all 559
imp 560 83
imp 488 83
imp 561 562
imp 563 83
imp 97 564
imp 564 97
imp 566 83
imp 565 567
imp 568 83
imp 557 569
all 570
v n10
+ 572 0
= 573 101
imp 574 83
all 575
imp 576 83
imp 577 296
= 102 572
imp 579 83
all 580
imp 581 83
= 8 542
imp 582 583
imp 584 83
imp 578 585
imp 586 83
= 573 8
imp 588 83
all 589
imp 590 83
imp 591 303
imp 592 83
imp 97 593
imp 593 97
imp 595 83
imp 594 596
imp 597 83
imp 587 598
all 599
all 600
spec 314 216 377
spec 601 116 602
spec 571 8 603
spec 541 0 604
mp 509 605 377
mp 492 377 377
intro 607
intro 608
mp 494 606 609
intro 610
dne 611
imp 381 83
imp 488 613
= 359 216
imp 615 83
all 616
imp 617 83
+ 216 101
= 619 217
imp 618 620
= 389 358
imp 622 83
all 623
imp 624 83
imp 625 410
imp 626 83
imp 621 627
imp 628 83
= 436 358
imp 630 83
all 631
imp 632 83
+ 358 116
= 634 216
imp 633 635
= 359 429
imp 637 83
all 638
imp 639 83
= 116 1
imp 640 641
imp 642 83
imp 636 643
imp 644 83
= 8 436
imp 646 83
imp 381 647
imp 648 83
imp 649 83
all 650
imp 651 83
imp 418 83
imp 528 653
imp 654 83
imp 652 655
imp 645 656
= 543 429
imp 658 83
all 659
imp 660 83
+ 429 8
= 662 358
imp 661 663
= 436 542
imp 665 83
all 666
imp 667 83
imp 668 254
imp 669 83
imp 664 670
imp 671 83
= 8 543
imp 673 83
imp 266 674
imp 675 83
imp 676 83
all 677
imp 678 83
imp 448 83
imp 561 680
imp 681 83
imp 679 682
imp 672 683
all 684
+ 542 8
= 686 20
imp 577 687
imp 582 254
imp 689 83
imp 688 690
imp 691 83
= 8 573
imp 693 83
imp 266 694
imp 695 83
imp 696 83
all 697
imp 698 83
imp 591 334
imp 700 83
imp 699 701
imp 692 702
all 703
all 704
spec 341 216 377
spec 705 217 706
spec 685 101 707
spec 657 0 708
mp 629 709 377
mp 366 710 377
mp 488 377 377
intro 712
intro 713
mp 614 711 714
intro 715
dne 716
mp 488 377 717
mp 371 718 377
intro 719
mp 490 612 720
mp 97 484 721
mp 381 377 377
intro 723
intro 724
mp 614 711 725
intro 726
dne 727
mp 381 722 728
intro 729
mp 371 377 377
intro 731
intro 732
mp 373 377 733
intro 734
dne 735
mp 371 730 736
intro 737
mp 366 377 377
intro 739
intro 740
mp 373 377 741
intro 742
dne 743
mp 366 738 744
intro 745
mp 374 746 377
intro 747
mp 376 377 748
imp 418 652
imp 528 750
imp 645 751
imp 448 679
imp 561 753
imp 672 754
all 755
imp 266 699
imp 591 757
imp 692 758
all 759
all 760
spec 279 216 377
spec 761 217 762
spec 756 101 763
spec 752 0 764
mp 629 765 377
mp 488 766 377
imp 97 613
imp 110 653
imp 769 83
imp 425 770
imp 414 771
imp 262 680
imp 773 83
imp 273 774
imp 444 775
all 776
imp 371 334
imp 778 83
imp 474 779
imp 467 780
all 781
all 782
spec 341 8 377
spec 783 217 784
spec 777 20 785
spec 772 0 786
mp 398 787 377
mp 353 788 377
mp 768 789 725
intro 790
dne 791
mp 381 767 792
mp 366 377 793
mp 371 794 377
intro 795
intro 796
mp 489 377 733
intro 798
dne 799
mp 371 797 800
intro 801
mp 489 377 714
intro 803
dne 804
mp 488 802 805
intro 806
mp 490 807 377
intro 808
mp 491 377 377
intro 810
intro 811
mp 494 606 812
intro 813
dne 814
mp 97 377 377
intro 816
intro 817
mp 768 789 818
intro 819
dne 820
mp 97 815 821
mp 490 809 822
intro 823
mp 375 749 824
intro 825
intro 826
intro 827
intro 828
gen 829
gen 830
gen 831
gen 832
gen 833
gen 834
gen 835
intro 836
= 367 20
imp 838 83
all 839
imp 840 83
= 136 116
imp 842 83
all 843
imp 844 83
imp 845 83
imp 841 846
imp 847 83
= 117 217
imp 849 83
all 850
imp 851 83
imp 852 83
= 122 101
refl 8
law 855
subst 283 8 117 377 856
+ 216 8
= 389 858
imp 859 83
all 860
imp 861 83
spec 324 116 377
spec 862 0 863
subst 532 117 8 857 864
mp 841 377 865
s 101
+ 867 0
= 868 8
imp 869 83
all 870
imp 871 83
+ 216 116
= 10 873
imp 874 83
all 875
imp 876 83
+ 216 20
s 878
+ 879 0
= 880 858
imp 881 83
all 882
imp 883 83
imp 171 884
+ 358 20
s 886
+ 887 0
+ 358 8
= 888 889
imp 890 83
all 891
imp 892 83
imp 171 893
all 894
spec 328 116 377
spec 895 0 896
spec 885 20 897
mp 266 898 377
subst 877 117 8 857 899
subst 872 122 101 377 900
mp 845 866 901
intro 902
intro 903
= 367 116
imp 905 83
all 906
imp 907 83
imp 908 854
imp 852 394
imp 910 83
imp 909 911
imp 912 83
= 389 217
imp 914 83
all 915
imp 916 83
imp 917 905
= 367 216
imp 919 83
all 920
imp 921 83
imp 922 150
imp 923 83
imp 918 924
imp 925 83
imp 926 918
= 11 217
imp 385 928
imp 393 150
imp 930 83
imp 929 931
imp 932 83
imp 933 929
all 934
spec 187 101 377
spec 935 116 936
spec 927 20 937
mp 913 938 377
s 217
+ 940 0
= 941 116
imp 942 83
all 943
imp 944 83
= 367 940
imp 946 83
all 947
imp 948 83
s 216
= 389 950
imp 951 83
all 952
imp 953 83
+ 950 0
= 955 8
imp 956 83
all 957
imp 958 83
imp 959 532
imp 954 960
= 359 20
imp 962 83
all 963
imp 964 83
imp 97 488
imp 965 966
all 967
s 116
spec 114 116 377
spec 968 969 970
spec 961 101 971
spec 91 116 377
mp 949 972 973
imp 372 357
spec 194 101 377
spec 975 116 976
mp 853 977 377
mp 945 974 978
mp 908 939 979
mp 854 904 980
mp 848 377 981
intro 982
spec 148 0 377
= 10 1
imp 985 83
all 986
imp 987 83
= 136 1
imp 989 83
all 990
imp 991 83
imp 86 171
imp 992 993
= 868 20
imp 995 83
all 996
imp 997 83
imp 97 872
imp 998 999
all 1000
spec 114 152 377
spec 1001 1 1002
spec 994 0 1003
imp 926 923
imp 933 930
all 1006
spec 332 101 377
spec 1007 116 1008
spec 1005 20 1009
mp 913 1010 377
mp 852 1011 377
subst 171 20 1 1012 377
mp 988 1004 1013
spec 86 0 377
mp 86 1014 1015
mp 147 984 1016
intro 1017
dne 1018
mp 848 377 1019
intro 1020
mp 853 983 1021
intro 1022
dne 1023
intro 1024
mp 267 377 377
intro 1026
intro 1027
mp 269 377 1028
intro 1029
dne 1030
mp 267 1025 1031
intro 1032
mp 266 377 377
intro 1034
intro 1035
mp 269 377 1036
intro 1037
dne 1038
mp 266 1033 1039
mp 848 377 1040
intro 1041
gen 1042
mp 272 377 1043
intro 1044
dne 1045
intro 1046
intro 1047
gen 1048
gen 1049
gen 1050
gen 1051
mp 342 837 1052
intro 1053
mp 181 377 377
intro 1055
intro 1056
mp 183 377 1057
intro 1058
dne 1059
mp 106 1060 377
intro 1061
intro 1062
gen 1063
gen 1064
gen 1065
mp 333 1054 1066
intro 1067
+ 124 0
= 1069 198
imp 1070 83
all 1071
imp 1072 83
imp 1073 83
= 123 8
imp 1075 83
all 1076
imp 1077 83
imp 1078 83
= 10 122
imp 1080 83
all 1081
imp 1082 83
imp 1079 1083
spec 194 28 377
spec 1084 21 1085
+ 8 198
s 1087
+ 1088 0
= 1089 1087
imp 1090 83
all 1091
imp 1092 83
+ 0 21
spec 148 1094 377
+ 135 124
+ 1096 0
= 1097 1087
imp 1098 83
all 1099
imp 1100 83
= 1089 1096
imp 1102 83
all 1103
imp 1104 83
+ 20 220
s 1106
+ 1107 0
+ 867 122
= 1108 1109
imp 1110 83
all 1111
imp 1112 83
+ 1109 0
= 1114 8
imp 1115 83
all 1116
imp 1117 83
= 1108 8
imp 1119 83
all 1120
imp 1121 83
imp 1118 1122
imp 1113 1123
+ 217 116
+ 101 1125
s 1126
+ 1127 0
= 1128 20
imp 1129 83
all 1130
imp 1131 83
= 1128 8
imp 1133 83
all 1134
imp 1135 83
imp 97 1136
imp 1132 1137
all 1138
+ 9 28
s 1094
spec 114 1141 377
spec 1139 1140 1142
spec 1124 1094 1143
+ 1141 1
= 1145 1140
spec 1103 1 377
+ 1088 1
= 1148 0
* 54 8
* 54 20
+ 1151 54
+ 1150 1152
+ 55 1153
= 0 1096
= 1096 0
+ 209 54
+ 1150 1157
+ 51 1158
* 1 8
+ 1151 1
+ 1160 1161
+ 55 1162
+ 1159 1163
+ 1158 1162
= 1165 1153
+ 1 54
= 1167 54
* 1 101
+ 1169 54
+ 1151 1170
* 54 101
+ 1172 1
+ 209 1173
+ 1171 1174
+ 1172 54
+ 1151 1176
= 1175 1177
+ 51 1171
+ 55 1174
+ 1179 1180
+ 55 1177
= 1181 1182
imp 1178 1183
imp 1168 1184
* 1 116
+ 1186 54
+ 1172 1187
* 54 116
+ 1189 1
+ 1169 1190
+ 1188 1191
= 1192 8
+ 51 1188
+ 55 1191
+ 1194 1195
+ 55 8
= 1196 1197
imp 1193 1198
imp 1168 1199
all 1200
= 1167 20
* 1 217
+ 1203 54
+ 1189 1204
* 54 217
+ 1206 1
+ 1186 1207
+ 1205 1208
= 1209 8
+ 51 1205
+ 55 1208
+ 1211 1212
= 1213 227
imp 1210 1214
imp 1202 1215
all 1216
all 1217
* 1 216
+ 1219 54
+ 1206 1220
+ 1221 101
= 1222 8
+ 51 1221
+ 55 101
+ 1224 1225
= 1226 227
imp 1223 1227
imp 1202 1228
all 1229
all 1230
all 1231
+ 51 116
+ 1233 1225
= 1234 227
imp 221 1235
imp 1202 1236
all 1237
all 1238
all 1239
all 1240
+ 1 217
= 1242 20
+ 1233 225
= 1244 227
imp 221 1245
imp 1243 1246
all 1247
all 1248
all 1249
all 1250
all 1251
spec 236 1 377
spec 1252 54 1253
spec 1241 1158 1254
spec 1232 1162 1255
spec 1218 54 1256
spec 1201 1153 1257
spec 1185 0 1258
spec 6 54 377
mp 1168 1259 1260
+ 1157 1161
= 1262 1152
+ 54 1
= 1264 54
+ 1170 1173
= 1266 1176
+ 55 1170
+ 51 1173
+ 1268 1269
+ 55 1176
= 1270 1271
imp 1267 1272
imp 1265 1273
+ 1187 1190
= 1275 8
+ 55 1187
+ 51 1190
+ 1277 1278
= 1279 1197
imp 1276 1280
imp 1265 1281
all 1282
= 1264 20
+ 1204 1207
= 1285 8
+ 55 1204
+ 51 1207
+ 1287 1288
= 1289 227
imp 1286 1290
imp 1284 1291
all 1292
all 1293
+ 1220 101
= 1295 8
+ 55 1220
+ 51 101
+ 1297 1298
= 1299 227
imp 1296 1300
imp 1284 1301
all 1302
all 1303
all 1304
+ 55 116
+ 1306 1298
= 1307 227
imp 221 1308
imp 1284 1309
all 1310
all 1311
all 1312
all 1313
+ 54 217
= 1315 20
+ 1306 225
= 1317 227
imp 221 1318
imp 1316 1319
all 1320
all 1321
all 1322
all 1323
all 1324
spec 236 54 377
spec 1325 1 1326
spec 1314 1157 1327
spec 1305 1161 1328
spec 1294 54 1329
spec 1283 1152 1330
spec 1274 8 1331
spec 3 54 377
mp 1265 1332 1333
+ 51 54
+ 55 1
+ 1335 1336
+ 55 54
= 1337 1338
imp 1265 1339
imp 1168 1340
= 1264 8
= 1337 1197
imp 1342 1343
imp 1168 1344
all 1345
= 1337 227
imp 1342 1347
imp 1202 1348
all 1349
all 1350
+ 54 101
= 1352 8
+ 1335 1225
= 1354 227
imp 1353 1355
imp 1202 1356
all 1357
all 1358
all 1359
spec 1241 54 1254
spec 1360 1 1361
spec 1351 54 1362
spec 1346 54 1363
spec 1341 20 1364
mp 1168 1365 1260
mp 1265 1366 1333
mp 1263 1334 1367
mp 1166 1261 1368
= 28 1163
= 9 1159
+ 1160 1171
= 135 1372
= 124 0
+ 1372 0
= 1096 1375
imp 1374 1376
imp 1373 1377
= 867 8
= 122 0
= 1109 11
imp 1380 1381
imp 1379 1382
all 1383
= 969 8
+ 969 20
= 1386 11
imp 197 1387
imp 1385 1388
all 1389
all 1390
spec 204 9 377
spec 1391 28 1392
spec 1384 1159 1393
spec 1378 1163 1394
= 135 0
+ 54 8
+ 54 20
= 1398 0
+ 1160 1157
+ 51 1400
+ 209 1
+ 1150 1402
+ 51 1403
+ 1401 1404
+ 1400 1403
= 1406 1158
+ 1 1
= 1408 1
+ 209 1170
+ 1169 1
+ 1151 1411
+ 1410 1412
= 1413 1171
+ 51 1410
+ 51 1412
+ 1415 1416
= 1417 1179
imp 1414 1418
imp 1409 1419
+ 1169 1187
+ 1186 1
+ 1172 1422
+ 1421 1423
= 1424 8
+ 51 1421
+ 51 1423
+ 1426 1427
+ 51 8
= 1428 1429
imp 1425 1430
imp 1409 1431
all 1432
= 1408 20
+ 1186 1204
+ 1203 1
+ 1189 1436
+ 1435 1437
= 1438 8
+ 51 1435
+ 51 1437
+ 1440 1441
= 1442 227
imp 1439 1443
imp 1434 1444
all 1445
all 1446
+ 1203 1220
+ 1448 101
= 1449 8
+ 51 1448
+ 1451 1298
= 1452 227
imp 1450 1453
imp 1434 1454
all 1455
all 1456
all 1457
+ 1233 1298
= 1459 227
imp 221 1460
imp 1434 1461
all 1462
all 1463
all 1464
all 1465
spec 1252 1 1253
spec 1466 1400 1467
spec 1458 1403 1468
spec 1447 1 1469
spec 1433 1158 1470
spec 1420 0 1471
spec 3 1 377
mp 1409 1472 1473
+ 1157 1402
= 1475 1157
+ 1170 1411
= 1477 1170
+ 51 1170
+ 55 1411
+ 1479 1480
= 1481 1268
imp 1478 1482
imp 1168 1483
+ 1187 1422
= 1485 8
+ 51 1187
+ 55 1422
+ 1487 1488
= 1489 1197
imp 1486 1490
imp 1168 1491
all 1492
+ 1204 1436
= 1494 8
+ 51 1204
+ 55 1436
+ 1496 1497
= 1498 227
imp 1495 1499
imp 1202 1500
all 1501
all 1502
+ 51 1220
+ 1504 1225
= 1505 227
imp 1296 1506
imp 1202 1507
all 1508
all 1509
all 1510
spec 1241 1157 1254
spec 1511 1402 1512
spec 1503 54 1513
spec 1493 1157 1514
spec 1484 8 1515
mp 1168 1516 1260
+ 51 1
+ 1335 1518
= 1519 1335
imp 1265 1520
imp 1409 1521
= 1519 1429
imp 1342 1523
imp 1409 1524
all 1525
= 1519 227
imp 1342 1527
imp 1434 1528
all 1529
all 1530
+ 1335 1298
= 1532 227
imp 1353 1533
imp 1434 1534
all 1535
all 1536
all 1537
spec 1466 54 1467
spec 1538 1 1539
spec 1531 1 1540
spec 1526 54 1541
spec 1522 20 1542
mp 1409 1543 1473
mp 1265 1544 1333
mp 1476 1517 1545
mp 1407 1474 1546
= 8 1404
= 54 1401
+ 1160 1410
= 54 1550
+ 1550 0
= 1398 1552
imp 197 1553
imp 1551 1554
= 54 8
= 101 0
= 1352 11
imp 1557 1558
imp 1556 1559
all 1560
= 1398 11
imp 197 1562
imp 1556 1563
all 1564
all 1565
spec 204 54 377
spec 1566 8 1567
spec 1561 1401 1568
spec 1555 1404 1569
= 54 1400
= 54 0
+ 1160 0
= 54 1573
imp 1572 1574
spec 214 0 377
spec 213 54 1576
spec 1575 1400 1577
= 54 1157
= 54 210
imp 1572 1580
+ 1169 0
= 8 1582
imp 93 1583
all 1584
spec 214 8 377
spec 1585 54 1586
spec 1581 1157 1587
= 54 54
= 54 1582
imp 1572 1590
+ 1186 0
= 8 1592
imp 93 1593
all 1594
spec 214 20 377
spec 1595 54 1596
spec 1591 54 1597
refl 54
law 1599
mp 1589 1598 1600
mp 1579 1588 1601
mp 1571 1578 1602
mp 1549 1570 1603
+ 1160 1412
= 0 1605
= 1605 0
+ 1 8
spec 6 8 377
+ 1 1403
+ 1 1412
= 1611 5
= 1412 0
+ 8 1
add0 8
law 1615
+ 8 1402
+ 20 1411
= 1618 28
= 1411 0
add0 1
law 1621
= 1411 2
spec 52 20 377
refl 1402
law 1625
subst 1623 209 1 1624 1626
subst 1620 1408 1 1622 1627
refl 1617
law 1629
subst 1619 1402 1 1628 1630
+ 0 1411
= 1412 1632
spec 56 8 377
refl 1403
law 1635
subst 1633 1150 8 1634 1636
subst 1613 1617 1614 1631 1637
subst 1613 1614 8 1616 1638
refl 1610
law 1640
subst 1612 1403 8 1639 1641
+ 0 1412
= 1605 1643
spec 52 0 377
refl 1404
law 1646
subst 1644 51 1 1645 1647
subst 1607 1610 1608 1642 1648
subst 1607 1608 8 1609 1649
subst 1606 1404 8 1650 1647
mp 1548 1604 1651
subst 1399 1405 1159 1547 1652
spec 207 8 377
subst 1396 1397 1159 1653 1654
mp 1371 1395 1655
+ 51 1162
+ 1160 1402
+ 55 1658
+ 1657 1659
+ 1162 1658
= 1661 1162
+ 209 1411
+ 1174 1663
= 1664 1174
+ 51 1174
+ 55 1663
+ 1666 1667
= 1668 1180
imp 1665 1669
imp 1168 1670
+ 1169 1422
+ 1191 1672
= 1673 8
+ 51 1191
+ 55 1672
+ 1675 1676
= 1677 1197
imp 1674 1678
imp 1168 1679
all 1680
+ 1186 1436
+ 1208 1682
= 1683 8
+ 51 1208
+ 55 1682
+ 1685 1686
= 1687 227
imp 1684 1688
imp 1202 1689
all 1690
all 1691
* 54 216
+ 1693 1
+ 1203 1694
+ 1695 101
= 1696 8
+ 51 1695
+ 1698 1225
= 1699 227
imp 1697 1700
imp 1202 1701
all 1702
all 1703
all 1704
spec 1241 1162 1254
spec 1705 1658 1706
spec 1692 54 1707
spec 1681 1162 1708
spec 1671 0 1709
mp 1168 1710 1260
+ 1161 1402
= 1712 1161
+ 1173 1411
= 1714 1173
+ 51 1411
+ 1269 1716
= 1717 1269
imp 1715 1718
imp 1409 1719
+ 1190 1422
= 1721 8
+ 51 1422
+ 1278 1723
= 1724 1429
imp 1722 1725
imp 1409 1726
all 1727
+ 1207 1436
= 1729 8
+ 51 1436
+ 1288 1731
= 1732 227
imp 1730 1733
imp 1434 1734
all 1735
all 1736
+ 1694 101
= 1738 8
+ 51 1694
+ 1740 1298
= 1741 227
imp 1739 1742
imp 1434 1743
all 1744
all 1745
all 1746
spec 1466 1161 1467
spec 1747 1402 1748
spec 1737 1 1749
spec 1728 1161 1750
spec 1720 8 1751
mp 1409 1752 1473
+ 1336 1518
= 1754 1336
imp 1409 1755
imp 1265 1756
= 1408 8
= 1754 1197
imp 1758 1759
imp 1265 1760
all 1761
= 1754 227
imp 1758 1763
imp 1284 1764
all 1765
all 1766
+ 1 101
= 1768 8
+ 1336 1298
= 1770 227
imp 1769 1771
imp 1284 1772
all 1773
all 1774
all 1775
spec 1314 1 1327
spec 1776 1 1777
spec 1767 54 1778
spec 1762 1 1779
spec 1757 20 1780
mp 1265 1781 1333
mp 1409 1782 1473
mp 1713 1753 1783
mp 1662 1711 1784
= 0 1659
= 20 1657
+ 1160 1174
= 101 1788
+ 1788 0
= 124 1790
imp 93 1791
imp 1789 1792
= 116 8
= 122 11
imp 197 1795
imp 1794 1796
all 1797
= 217 8
+ 217 20
= 1800 11
imp 197 1801
imp 1799 1802
all 1803
all 1804
spec 204 20 377
spec 1805 0 1806
spec 1798 1657 1807
spec 1793 1659 1808
= 0 1788
= 1788 0
+ 1 20
spec 6 20 377
+ 1 1162
+ 1 1174
= 1815 5
= 1174 0
+ 1 1161
+ 1 1173
= 1819 5
= 1173 0
+ 20 1
add0 20
law 1823
= 1173 2
spec 56 20 377
refl 1161
law 1827
subst 1825 1151 20 1826 1828
subst 1821 1822 20 1824 1829
refl 1818
law 1831
subst 1820 1161 20 1830 1832
+ 0 1173
= 1174 1834
spec 52 8 377
refl 1162
law 1837
subst 1835 1160 1 1836 1838
subst 1817 1818 1812 1833 1839
subst 1817 1812 20 1813 1840
refl 1814
law 1842
subst 1816 1162 20 1841 1843
+ 0 1174
= 1788 1845
refl 1657
law 1847
subst 1846 51 1 1645 1848
subst 1811 1814 1812 1844 1849
subst 1811 1812 20 1813 1850
subst 1810 1657 20 1851 1848
mp 1787 1809 1852
+ 1150 1663
= 0 1854
= 1854 0
add0 0
law 1857
+ 0 1658
+ 8 1663
= 1860 11
= 1663 0
+ 1 1402
+ 1 1411
= 1864 5
refl 1863
law 1866
subst 1865 1402 1 1628 1867
= 1663 1632
refl 1658
law 1870
subst 1869 1160 1 1836 1871
subst 1862 1863 1408 1868 1872
subst 1862 1408 1 1622 1873
refl 1859
law 1875
subst 1861 1658 1 1874 1876
+ 0 1663
= 1854 1878
spec 56 0 377
refl 1659
law 1881
subst 1879 55 0 1880 1882
subst 1856 1859 2 1877 1883
subst 1856 2 0 1858 1884
subst 1855 1659 0 1885 1882
mp 1786 1853 1886
subst 1374 1660 1163 1785 1887
mp 1370 1656 1888
subst 1156 1164 1154 1369 1889
refl 1140
law 1891
subst 1155 1140 1154 1890 1892
+ 51 1658
+ 1154 1894
+ 1153 1658
= 1896 1153
+ 1177 1663
= 1898 1177
+ 51 1663
+ 1182 1900
= 1901 1182
imp 1899 1902
imp 1265 1903
+ 1189 54
+ 1172 1905
+ 1906 1672
= 1907 8
+ 55 1906
+ 51 1672
+ 1909 1910
= 1911 1197
imp 1908 1912
imp 1265 1913
all 1914
+ 1206 54
+ 1189 1916
+ 1917 1682
= 1918 8
+ 55 1917
+ 51 1682
+ 1920 1921
= 1922 227
imp 1919 1923
imp 1284 1924
all 1925
all 1926
+ 1693 54
+ 1206 1928
+ 1929 101
= 1930 8
+ 55 1929
+ 1932 1298
= 1933 227
imp 1931 1934
imp 1284 1935
all 1936
all 1937
all 1938
spec 1314 1153 1327
spec 1939 1658 1940
spec 1927 54 1941
spec 1915 1153 1942
spec 1904 0 1943
mp 1265 1944 1333
+ 1152 1402
= 1946 1152
+ 1176 1411
= 1948 1176
+ 1271 1716
= 1950 1271
imp 1949 1951
imp 1265 1952
+ 1905 1422
= 1954 8
+ 55 1905
+ 1956 1723
= 1957 1197
imp 1955 1958
imp 1265 1959
all 1960
+ 1916 1436
= 1962 8
+ 55 1916
+ 1964 1731
= 1965 227
imp 1963 1966
imp 1284 1967
all 1968
all 1969
+ 1928 101
= 1971 8
+ 55 1928
+ 1973 1298
= 1974 227
imp 1972 1975
imp 1284 1976
all 1977
all 1978
all 1979
spec 1314 1152 1327
spec 1980 1402 1981
spec 1970 54 1982
spec 1961 1152 1983
spec 1953 8 1984
mp 1265 1985 1333
+ 1338 1518
= 1987 1338
imp 1265 1988
imp 1265 1989
= 1987 1197
imp 1342 1991
imp 1265 1992
all 1993
= 1987 227
imp 1342 1995
imp 1284 1996
all 1997
all 1998
+ 1338 1298
= 2000 227
imp 1353 2001
imp 1284 2002
all 2003
all 2004
all 2005
spec 1314 54 1327
spec 2006 1 2007
spec 1999 54 2008
spec 1994 54 2009
spec 1990 20 2010
mp 1265 2011 1333
mp 1265 2012 1333
mp 1947 1986 2013
mp 1897 1945 2014
= 1 1894
= 1141 1154
+ 1150 1177
= 1088 2018
= 1 0
+ 2018 0
= 1148 2021
imp 2020 2022
imp 2019 2023
= 1107 8
+ 1107 1
= 2026 11
imp 2020 2027
imp 2025 2028
all 2029
= 1127 8
+ 1127 20
= 2032 11
imp 197 2033
imp 2031 2034
all 2035
all 2036
spec 204 1141 377
spec 2037 1 2038
spec 2030 1154 2039
spec 2024 1894 2040
= 1088 0
+ 54 1094
+ 54 1087
= 2044 0
+ 1150 1161
+ 55 2046
+ 1401 2047
+ 1400 2046
= 2049 1153
+ 1151 1173
+ 1410 2051
= 2052 1177
+ 55 2051
+ 1415 2054
= 2055 1182
imp 2053 2056
imp 1168 2057
+ 1172 1190
+ 1421 2059
= 2060 8
+ 55 2059
+ 1426 2062
= 2063 1197
imp 2061 2064
imp 1168 2065
all 2066
+ 1189 1207
+ 1435 2068
= 2069 8
+ 55 2068
+ 1440 2071
= 2072 227
imp 2070 2073
imp 1202 2074
all 2075
all 2076
+ 1451 1225
= 2078 227
imp 1450 2079
imp 1202 2080
all 2081
all 2082
all 2083
spec 1241 1400 1254
spec 2084 2046 2085
spec 2077 54 2086
spec 2067 1153 2087
spec 2058 0 2088
mp 1168 2089 1260
+ 55 1173
+ 1479 2091
= 2092 1271
imp 1267 2093
imp 1168 2094
+ 55 1190
+ 1487 2096
= 2097 1197
imp 1276 2098
imp 1168 2099
all 2100
+ 55 1207
+ 1496 2102
= 2103 227
imp 1286 2104
imp 1202 2105
all 2106
all 2107
spec 1511 1161 1512
spec 2108 54 2109
spec 2101 1152 2110
spec 2095 8 2111
mp 1168 2112 1260
mp 1263 2113 1367
mp 2050 2090 2114
= 1094 2047
= 1087 0
= 2044 1552
imp 2117 2118
imp 1551 2119
= 1106 0
+ 54 1106
= 2122 11
imp 2121 2123
imp 1556 2124
all 2125
spec 1566 1094 1567
spec 2126 1401 2127
spec 2120 2047 2128
mp 1549 2129 1603
+ 51 2046
+ 1659 2131
+ 1658 2046
= 2133 2046
+ 1663 2051
= 2135 2051
+ 51 2051
+ 1667 2137
= 2138 2054
imp 2136 2139
imp 1265 2140
+ 1672 2059
= 2142 8
+ 51 2059
+ 1676 2144
= 2145 1197
imp 2143 2146
imp 1265 2147
all 2148
+ 1682 2068
= 2150 8
+ 51 2068
+ 1686 2152
= 2153 227
imp 2151 2154
imp 1284 2155
all 2156
all 2157
+ 1219 1
+ 1203 2159
+ 2160 101
= 2161 8
+ 55 2160
+ 2163 1298
= 2164 227
imp 2162 2165
imp 1284 2166
all 2167
all 2168
all 2169
spec 1314 1658 1327
spec 2170 2046 2171
spec 2158 54 2172
spec 2149 2046 2173
spec 2141 0 2174
mp 1265 2175 1333
+ 1402 1161
= 2177 1161
+ 1411 1173
= 2179 1173
+ 1716 2091
= 2181 2091
imp 2180 2182
imp 1168 2183
+ 1422 1190
= 2185 8
+ 1723 2096
= 2187 1197
imp 2186 2188
imp 1168 2189
all 2190
+ 1436 1207
= 2192 8
+ 1731 2102
= 2194 227
imp 2193 2195
imp 1202 2196
all 2197
all 2198
+ 2159 101
= 2200 8
+ 51 2159
+ 2202 1225
= 2203 227
imp 2201 2204
imp 1202 2205
all 2206
all 2207
all 2208
spec 1241 1402 1254
spec 2209 1161 2210
spec 2199 54 2211
spec 2191 1161 2212
spec 2184 8 2213
mp 1168 2214 1260
+ 1518 1336
= 2216 1336
imp 1409 2217
imp 1168 2218
= 2216 1197
imp 1758 2220
imp 1168 2221
all 2222
= 2216 227
imp 1758 2224
imp 1202 2225
all 2226
all 2227
+ 1518 1225
= 2229 227
imp 1769 2230
imp 1202 2231
all 2232
all 2233
all 2234
spec 1241 1 1254
spec 2235 1 2236
spec 2228 54 2237
spec 2223 1 2238
spec 2219 20 2239
mp 1168 2240 1260
mp 1409 2241 1473
mp 2178 2215 2242
mp 2134 2176 2243
= 21 2131
= 8 1854
= 198 0
+ 1854 0
= 1087 2248
imp 2247 2249
imp 2246 2250
= 220 0
= 1106 11
imp 2252 2253
imp 40 2254
all 2255
spec 204 0 377
spec 203 21 2257
spec 2256 1659 2258
spec 2251 2131 2259
mp 1786 2260 1886
+ 1657 1404
+ 1162 1403
= 2263 2046
+ 1174 1412
= 2265 2051
+ 1666 1416
= 2267 2137
imp 2266 2268
imp 1409 2269
+ 1191 1423
= 2271 8
+ 1675 1427
= 2273 1429
imp 2272 2274
imp 1409 2275
all 2276
+ 1208 1437
= 2278 8
+ 1685 1441
= 2280 227
imp 2279 2281
imp 1434 2282
all 2283
all 2284
+ 1698 1298
= 2286 227
imp 1697 2287
imp 1434 2288
all 2289
all 2290
all 2291
spec 1466 1162 1467
spec 2292 1403 2293
spec 2285 1 2294
spec 2277 2046 2295
spec 2270 0 2296
mp 1409 2297 1473
+ 1269 1480
= 2299 2091
imp 1715 2300
imp 1168 2301
+ 1278 1488
= 2303 1197
imp 1722 2304
imp 1168 2305
all 2306
+ 1288 1497
= 2308 227
imp 1730 2309
imp 1202 2310
all 2311
all 2312
+ 1740 1225
= 2314 227
imp 1739 2315
imp 1202 2316
all 2317
all 2318
all 2319
spec 1241 1161 1254
spec 2320 1402 2321
spec 2313 54 2322
spec 2307 1161 2323
spec 2302 8 2324
mp 1168 2325 1260
mp 1713 2326 1783
mp 2264 2298 2327
= 198 1790
imp 197 2329
imp 1789 2330
= 220 11
imp 1557 2332
imp 1794 2333
all 2334
spec 1805 8 1806
spec 2335 1657 2336
spec 2331 1404 2337
mp 1787 2338 1852
mp 1548 2339 1651
subst 2247 2262 2131 2328 2340
mp 2245 2261 2341
subst 2117 2132 2047 2244 2342
mp 2116 2130 2343
subst 2045 2048 1154 2115 2344
spec 207 1094 377
subst 2042 2043 1154 2345 2346
mp 2017 2041 2347
= 1 1658
= 1 1573
imp 2020 2350
spec 213 1 1576
spec 2351 1658 2352
= 1 1402
= 1 210
imp 2020 2355
spec 1585 1 1586
spec 2356 1402 2357
= 1 1
= 1 1582
imp 2020 2360
spec 1595 1 1596
spec 2361 1 2362
refl 1
law 2364
mp 2359 2363 2365
mp 2354 2358 2366
mp 2349 2353 2367
mp 2016 2348 2368
subst 1149 1895 1154 2015 2369
subst 1149 1154 1140 1893 2370
mp 1146 1147 2371
intro 2372
mp 1105 1144 2373
= 1114 21
imp 2375 83
all 2376
imp 2377 83
imp 1078 2378
imp 998 2379
+ 969 0
= 2381 101
imp 2382 83
all 2383
imp 2384 83
+ 1386 0
= 2386 124
imp 2387 83
all 2388
imp 2389 83
imp 97 2390
imp 2385 2391
all 2392
= 941 101
imp 2394 83
all 2395
imp 2396 83
+ 940 20
+ 2398 0
= 2399 124
imp 2400 83
all 2401
imp 2402 83
imp 97 2403
imp 2397 2404
all 2405
all 2406
spec 133 9 377
spec 2407 0 2408
spec 2393 28 2409
spec 2380 21 2410
mp 171 2411 377
mp 1073 2412 377
mp 1101 2374 2413
mp 1093 1095 2414
intro 2415
mp 1074 1086 2416
intro 2417
gen 2418
gen 2419
gen 2420
mp 329 1068 2421
intro 2422
s 21
+ 2424 0
= 2425 20
imp 2426 83
all 2427
imp 2428 83
imp 2429 83
= 239 8
imp 2431 83
all 2432
imp 2433 83
imp 2434 83
= 11 198
imp 2436 83
all 2437
imp 2438 83
imp 2435 2439
spec 318 11 377
spec 2440 8 2441
= 136 20
imp 2443 83
all 2444
imp 2445 83
spec 148 8 377
= 136 2424
imp 2448 83
all 2449
imp 2450 83
= 868 238
imp 2452 83
all 2453
imp 2454 83
imp 2434 872
imp 2455 2456
= 2381 20
imp 2458 83
all 2459
imp 2460 83
= 2381 8
imp 2462 83
all 2463
imp 2464 83
imp 97 2465
imp 2461 2466
all 2467
spec 114 9 377
spec 2468 12 2469
spec 2457 8 2470
spec 2449 0 377
+ 135 8
= 2473 0
+ 1150 54
+ 55 2475
= 0 2424
= 2424 0
+ 54 11
+ 54 21
= 2480 0
+ 1160 54
+ 51 2482
+ 1150 1
+ 55 2484
+ 2483 2485
+ 2482 2484
= 2487 2475
+ 51 1157
+ 55 1161
+ 2489 2490
+ 55 1152
= 2491 2492
imp 1263 2493
imp 1168 2494
= 1266 8
= 2092 1197
imp 2496 2497
imp 1168 2498
all 2499
= 2097 227
imp 1276 2501
imp 1202 2502
all 2503
all 2504
+ 1204 101
= 2506 8
+ 1496 1225
= 2508 227
imp 2507 2509
imp 1202 2510
all 2511
all 2512
all 2513
spec 1241 2482 1254
spec 2514 2484 2515
spec 2505 54 2516
spec 2500 2475 2517
spec 2495 0 2518
mp 1168 2519 1260
spec 1341 8 1364
mp 1168 2521 1260
mp 1265 2522 1333
mp 2488 2520 2523
= 11 2485
= 54 2483
= 21 0
+ 1400 0
= 2480 2528
imp 2527 2529
imp 1571 2530
+ 54 198
= 2532 11
imp 2247 2533
imp 1556 2534
all 2535
spec 1566 11 1567
spec 2536 2483 2537
spec 2531 2485 2538
= 54 2482
spec 1575 2482 1577
spec 1581 54 1587
mp 1589 2542 1600
mp 2540 2541 2543
mp 2526 2539 2544
+ 51 2484
+ 1160 1
+ 55 2547
+ 2546 2548
+ 2484 2547
= 2550 2484
+ 51 1161
+ 55 1402
+ 2552 2553
= 2554 2490
imp 1713 2555
imp 1168 2556
= 1714 8
= 2299 1197
imp 2558 2559
imp 1168 2560
all 2561
= 2303 227
imp 1722 2563
imp 1202 2564
all 2565
all 2566
+ 1207 101
= 2568 8
+ 1288 1225
= 2570 227
imp 2569 2571
imp 1202 2572
all 2573
all 2574
all 2575
spec 1241 2484 1254
spec 2576 2547 2577
spec 2567 54 2578
spec 2562 2484 2579
spec 2557 0 2580
mp 1168 2581 1260
spec 1757 8 1780
mp 1265 2583 1333
mp 1409 2584 1473
mp 2551 2582 2585
= 0 2548
= 8 2546
= 20 1162
+ 1162 0
= 21 2590
imp 93 2591
imp 2589 2592
all 1798
spec 204 8 377
spec 2594 0 2595
spec 202 2546 2596
spec 2593 2548 2597
= 0 1162
= 1162 0
+ 1 2484
= 1818 5
= 1161 0
= 1161 2
refl 2484
law 2605
subst 2604 1150 8 1634 2606
subst 2603 1614 8 1616 2607
refl 2601
law 2609
subst 2602 2484 8 2608 2610
+ 0 1161
= 1162 2612
refl 2546
law 2614
subst 2613 51 1 1645 2615
subst 2600 2601 1608 2611 2616
subst 2600 1608 8 1609 2617
subst 2599 2546 8 2618 2615
mp 2588 2598 2619
= 0 1403
= 1403 0
+ 0 2547
= 1617 11
= 1402 0
= 1402 2
refl 2547
law 2627
subst 2626 1160 1 1836 2628
subst 2625 1408 1 1622 2629
refl 2623
law 2631
subst 2624 2547 1 2630 2632
+ 0 1402
= 1403 2634
refl 2548
law 2636
subst 2635 55 0 1880 2637
subst 2622 2623 2 2633 2638
subst 2622 2 0 1858 2639
subst 2621 2548 0 2640 2637
mp 2587 2620 2641
subst 2527 2549 2485 2586 2642
mp 2525 2545 2643
subst 2481 2486 2476 2524 2644
spec 207 11 377
subst 2478 2479 2476 2645 2646
refl 12
law 2648
subst 2477 12 2476 2647 2649
+ 51 2475
+ 2651 2548
+ 2475 2547
= 2653 2475
+ 51 1152
+ 2655 2553
= 2656 2492
imp 1947 2657
imp 1168 2658
= 1948 8
+ 51 1176
+ 2661 1480
= 2662 1197
imp 2660 2663
imp 1168 2664
all 2665
+ 51 1905
+ 2667 1488
= 2668 227
imp 1955 2669
imp 1202 2670
all 2671
all 2672
+ 1916 101
= 2674 8
+ 51 1916
+ 2676 1225
= 2677 227
imp 2675 2678
imp 1202 2679
all 2680
all 2681
all 2682
spec 1241 2475 1254
spec 2683 2547 2684
spec 2673 54 2685
spec 2666 2475 2686
spec 2659 0 2687
mp 1168 2688 1260
spec 1990 8 2010
mp 1265 2690 1333
mp 1265 2691 1333
mp 2654 2689 2692
= 9 2651
+ 1160 1152
= 135 2695
+ 2695 0
= 2473 2697
imp 93 2698
imp 2696 2699
+ 867 20
= 2701 11
imp 197 2702
imp 1379 2703
all 2704
spec 1391 0 1392
spec 2705 2651 2706
spec 2700 2548 2707
+ 2483 2546
+ 2489 2552
= 2710 2655
imp 1263 2711
imp 1409 2712
+ 1479 1269
= 2714 1429
imp 2496 2715
imp 1409 2716
all 2717
+ 1487 1278
= 2719 227
imp 1276 2720
imp 1434 2721
all 2722
all 2723
+ 1496 1298
= 2725 227
imp 2507 2726
imp 1434 2727
all 2728
all 2729
all 2730
spec 1466 2482 1467
spec 2731 2484 2732
spec 2724 1 2733
spec 2718 2475 2734
spec 2713 0 2735
mp 1409 2736 1473
mp 2488 2737 2523
= 1398 2528
imp 197 2739
imp 1571 2740
spec 1561 2483 1568
spec 2741 2546 2742
mp 2526 2743 2544
mp 2588 2744 2619
subst 1399 2709 2651 2738 2745
subst 1396 1397 2651 2746 1654
mp 2694 2708 2747
mp 2587 2748 2641
subst 2474 2652 2476 2693 2749
subst 2474 2476 12 2650 2750
mp 13 2472 2751
intro 2752
mp 2451 2471 2753
mp 2429 2754 377
mp 2446 2447 2755
intro 2756
mp 2430 2442 2757
gen 2758
gen 2759
mp 325 2423 2760
intro 2761
imp 163 83
spec 194 0 377
spec 193 8 2764
mp 2763 2765 377
mp 171 377 2766
intro 2767
dne 2768
intro 2769
gen 2770
gen 2771
mp 319 2762 2772
intro 2773
imp 121 83
mp 262 377 377
imp 371 262
imp 852 2777
imp 97 371
imp 841 2779
all 2780
spec 114 20 377
spec 2781 101 2782
spec 2778 0 2783
= 868 116
imp 2785 83
all 2786
imp 2787 83
= 102 867
imp 2789 83
all 2790
imp 2791 83
= 117 969
imp 2793 83
all 2794
imp 2795 83
imp 2465 262
imp 2796 2797
spec 2781 135 2782
spec 2798 101 2799
spec 91 20 377
mp 2792 2800 2801
spec 975 20 976
mp 2775 2803 377
mp 2788 2802 2804
mp 253 2784 2805
mp 262 2806 377
mp 110 2776 2807
intro 2808
intro 2809
subst 163 8 101 377 377
mp 262 2810 2811
intro 2812
mp 306 377 2813
subst 283 8 101 377 856
intro 2776
intro 2816
mp 304 377 2817
intro 2818
dne 2819
subst 163 101 8 2815 2820
intro 2821
mp 307 2814 2822
intro 2823
intro 2824
= 0 101
imp 908 2826
= 0 116
imp 852 2828
imp 2829 83
imp 2827 2830
imp 2831 83
imp 2832 2829
imp 393 281
= 0 217
imp 385 2835
imp 2836 83
imp 2834 2837
imp 2838 83
imp 2839 2836
all 2840
spec 290 101 377
spec 2841 20 2842
spec 2833 8 2843
mp 302 2844 377
mp 253 2845 2805
mp 298 2825 2846
mp 310 377 2847
intro 2848
imp 262 371
imp 908 2850
imp 97 532
imp 393 2852
all 2853
spec 114 101 377
spec 2854 20 2855
spec 2851 0 2856
mp 121 2857 377
mp 110 2858 377
mp 262 377 2859
mp 110 2860 377
intro 2861
intro 2862
subst 163 8 20 377 377
mp 110 2863 2864
intro 2865
mp 306 377 2866
subst 283 8 20 377 856
mp 110 377 377
intro 2869
intro 2870
mp 304 377 2871
intro 2872
dne 2873
subst 163 20 8 2868 2874
intro 2875
mp 307 2867 2876
intro 2877
intro 2878
imp 2832 2827
imp 2839 2834
all 2881
spec 294 101 377
spec 2882 20 2883
spec 2880 8 2884
mp 302 2885 377
mp 121 2886 377
mp 296 2879 2887
mp 310 377 2888
intro 2889
mp 2775 2849 2890
intro 2891
dne 2892
intro 2893
gen 2894
gen 2895
gen 2896
gen 2897
mp 315 2774 2898
intro 2899
mp 282 377 377
intro 2901
intro 2902
mp 286 377 2903
intro 2904
dne 2905
mp 106 2906 377
intro 2907
intro 2908
gen 2909
gen 2910
gen 2911
mp 295 2900 2912
intro 2913
mp 284 377 377
intro 2915
intro 2916
mp 286 377 2917
intro 2918
dne 2919
mp 179 2920 377
intro 2921
intro 2922
gen 2923
gen 2924
gen 2925
mp 291 2914 2926
intro 2927
= 20 367
imp 2929 83
imp 346 2930
imp 2931 83
imp 2932 83
all 2933
imp 2934 83
spec 2933 0 377
+ 217 8
s 2937
+ 2938 0
+ 217 101
= 2939 2940
imp 2941 83
all 2942
imp 2943 83
imp 884 171
imp 893 171
all 2946
spec 246 116 377
spec 2947 0 2948
spec 2945 20 2949
= 880 8
imp 2951 83
all 2952
imp 2953 83
= 0 2940
refl 122
law 2956
subst 2955 122 101 377 2957
= 0 2937
refl 117
law 2960
subst 2959 117 8 377 2961
subst 357 8 117 2962 377
subst 2954 101 122 2958 2963
mp 2944 2950 2964
mp 266 377 2965
mp 267 2966 2962
intro 2967
mp 270 2936 2968
intro 2969
mp 2935 377 2970
intro 2971
gen 2972
mp 261 377 2973
intro 2974
dne 2975
intro 2976
imp 908 118
imp 852 150
imp 2979 83
imp 2978 2980
imp 2981 83
imp 2982 2978
= 28 217
imp 2984 83
all 2985
imp 2986 83
= 11 116
imp 2987 2988
imp 841 150
imp 2990 83
imp 2989 2991
imp 2992 83
imp 2993 2989
all 2994
spec 187 20 377
spec 2995 101 2996
spec 2983 8 2997
mp 258 2998 377
= 941 8
imp 3000 83
all 3001
imp 3002 83
imp 3003 371
imp 949 3004
spec 2854 867 2855
spec 3005 20 3006
spec 91 101 377
mp 2796 3007 3008
= 2381 9
imp 3010 83
all 3011
imp 3012 83
= 941 135
imp 3014 83
all 3015
imp 3016 83
imp 171 3003
imp 3017 3018
= 955 20
imp 3020 83
all 3021
imp 3022 83
imp 97 959
imp 3023 3024
all 3025
spec 114 867 377
spec 3026 152 3027
spec 3019 20 3028
= 941 9
imp 3030 83
all 3031
imp 3032 83
imp 371 3033
spec 142 101 377
spec 3034 0 3035
mp 262 3036 377
mp 3013 3029 3037
mp 266 3038 377
mp 2385 3009 3039
mp 121 2999 3040
mp 248 2977 3041
intro 3042
intro 3043
intro 3044
gen 3045
gen 3046
gen 3047
gen 3048
mp 280 2928 3049
intro 3050
+ 124 20
s 3052
+ 3053 0
= 3054 3052
imp 3055 83
all 3056
imp 3057 83
spec 148 29 377
+ 238 8
+ 3060 0
= 3061 3052
imp 3062 83
all 3063
imp 3064 83
= 3054 3060
imp 3066 83
all 3067
imp 3068 83
+ 122 101
s 3070
+ 3071 0
s 220
+ 3073 20
= 3072 3074
imp 3075 83
all 3076
imp 3077 83
+ 3074 0
= 3079 8
imp 3080 83
all 3081
imp 3082 83
= 3072 8
imp 3084 83
all 3085
imp 3086 83
imp 3083 3087
imp 3078 3088
+ 2940 116
s 3090
+ 3091 0
= 3092 20
imp 3093 83
all 3094
imp 3095 83
= 3092 8
imp 3097 83
all 3098
imp 3099 83
imp 97 3100
imp 3096 3101
all 3102
s 29
spec 114 3104 377
spec 3103 2425 3105
spec 3089 29 3106
+ 3104 1
= 3108 2425
spec 3067 1 377
+ 3053 1
= 3111 0
= 0 3060
= 3060 0
+ 51 1153
+ 3115 1659
+ 51 1177
+ 3117 1667
= 3118 1182
imp 1899 3119
imp 1168 3120
+ 51 1906
+ 3122 1676
= 3123 1197
imp 1908 3124
imp 1168 3125
all 3126
+ 51 1917
+ 3128 1686
= 3129 227
imp 1919 3130
imp 1202 3131
all 3132
all 3133
+ 51 1929
+ 3135 1225
= 3136 227
imp 1931 3137
imp 1202 3138
all 3139
all 3140
all 3141
spec 1241 1153 1254
spec 3142 1658 3143
spec 3134 54 3144
spec 3127 1153 3145
spec 3121 0 3146
mp 1168 3147 1260
mp 1897 3148 2014
= 2424 3115
+ 1160 1177
= 238 3151
+ 3151 0
= 3060 3153
imp 93 3154
imp 3152 3155
= 3073 8
= 3074 11
imp 197 3158
imp 3157 3159
all 3160
s 1125
= 3162 8
+ 3162 20
= 3164 11
imp 197 3165
imp 3163 3166
all 3167
all 3168
spec 204 2424 377
spec 3169 0 3170
spec 3161 3115 3171
spec 3156 1659 3172
= 238 0
= 2532 0
+ 1401 2131
+ 1415 2137
= 3177 3117
imp 2053 3178
imp 1409 3179
+ 1426 2144
= 3181 1429
imp 2061 3182
imp 1409 3183
all 3184
+ 1440 2152
= 3186 227
imp 2070 3187
imp 1434 3188
all 3189
all 3190
spec 1458 2046 1468
spec 3191 1 3192
spec 3185 1153 3193
spec 3180 0 3194
mp 1409 3195 1473
mp 2050 3196 2114
= 2532 1552
imp 2247 3198
imp 1551 3199
+ 54 220
= 3201 11
imp 2252 3202
imp 1556 3203
all 3204
spec 1566 21 1567
spec 3205 1401 3206
spec 3200 2131 3207
mp 1549 3208 1603
mp 2245 3209 2341
subst 3175 3176 3115 3197 3210
spec 207 21 377
subst 3174 2480 3115 3211 3212
mp 3150 3173 3213
mp 1786 3214 1886
subst 3114 3116 1154 3149 3215
refl 2425
law 3217
subst 3113 2425 1154 3216 3218
= 3104 1154
= 3053 2018
= 3111 2021
imp 2020 3222
imp 3221 3223
= 3071 8
+ 3071 1
= 3226 11
imp 2020 3227
imp 3225 3228
all 3229
= 3091 8
+ 3091 20
= 3232 11
imp 197 3233
imp 3231 3234
all 3235
all 3236
spec 204 3104 377
spec 3237 1 3238
spec 3230 1154 3239
spec 3224 1894 3240
= 3053 0
+ 54 29
+ 54 3052
= 3244 0
= 29 2047
= 3052 0
= 3244 1552
imp 3247 3248
imp 1551 3249
= 3070 0
+ 54 3070
= 3252 11
imp 3251 3253
imp 1556 3254
all 3255
spec 1566 29 1567
spec 3256 1401 3257
spec 3250 2047 3258
mp 1549 3259 1603
+ 1163 1404
+ 1180 1416
= 3262 2054
imp 2266 3263
imp 1265 3264
+ 1195 1427
= 3266 1197
imp 2272 3267
imp 1265 3268
all 3269
+ 1212 1441
= 3271 227
imp 2279 3272
imp 1284 3273
all 3274
all 3275
+ 55 1695
+ 3277 1298
= 3278 227
imp 1697 3279
imp 1284 3280
all 3281
all 3282
all 3283
spec 1314 1162 1327
spec 3284 1403 3285
spec 3276 54 3286
spec 3270 2046 3287
spec 3265 0 3288
mp 1265 3289 1333
mp 2264 3290 2327
+ 1150 1174
= 124 3292
+ 3292 0
= 3052 3294
imp 197 3295
imp 3293 3296
= 122 8
= 3070 11
imp 1557 3299
imp 3298 3300
all 3301
= 2940 8
+ 2940 20
= 3304 11
imp 197 3305
imp 3303 3306
all 3307
all 3308
spec 204 28 377
spec 3309 8 3310
spec 3302 1163 3311
spec 3297 1404 3312
mp 1370 3313 1888
mp 1548 3314 1651
subst 3247 3261 2047 3291 3315
mp 3246 3260 3316
subst 3245 2048 1154 2115 3317
spec 207 29 377
subst 3242 3243 1154 3318 3319
mp 3220 3241 3320
mp 2016 3321 2368
subst 3112 1895 1154 2015 3322
subst 3112 1154 2425 3219 3323
mp 3109 3110 3324
intro 3325
mp 3069 3107 3326
+ 3073 0
= 3328 122
imp 3329 83
all 3330
imp 3331 83
+ 122 8
= 3079 3333
imp 3334 83
all 3335
imp 3336 83
imp 97 3337
imp 3332 3338
+ 3162 0
= 3340 2940
imp 3341 83
all 3342
imp 3343 83
+ 3164 0
+ 2940 8
= 3345 3346
imp 3347 83
all 3348
imp 3349 83
imp 97 3350
imp 3344 3351
all 3352
s 218
+ 3354 0
= 3355 101
imp 3356 83
all 3357
imp 3358 83
+ 3354 20
+ 3360 0
= 3361 124
imp 3362 83
all 3363
imp 3364 83
imp 97 3365
imp 3359 3366
all 3367
all 3368
spec 133 2424 377
spec 3369 28 3370
spec 3353 0 3371
spec 3339 8 3372
mp 243 3373 377
mp 163 3374 377
mp 3065 3327 3375
mp 3058 3059 3376
intro 3377
mp 2763 2765 3378
intro 3379
gen 3380
gen 3381
gen 3382
mp 247 3051 3383
intro 3384
* 358 8
+ 3386 217
* 216 8
+ 3388 116
+ 3387 3389
= 3390 0
* 218 0
+ 3392 220
+ 358 216
* 3394 8
+ 3395 1125
= 3396 0
+ 70 220
* 101 8
+ 3399 1125
+ 3399 0
= 3400 3401
refl 3398
law 3403
subst 3402 220 8 377 3404
+ 64 1125
= 3396 3406
refl 3393
law 3408
subst 3407 218 20 377 3409
subst 3397 3398 227 3405 3410
* 0 217
* 0 216
+ 101 116
+ 3413 3414
+ 3412 3415
= 0 3396
+ 3412 3413
+ 3418 3414
* 8 216
* 8 358
+ 3420 3421
+ 3422 0
+ 3421 0
+ 3420 3424
= 3423 3425
* 20 358
+ 3427 8
+ 3428 0
+ 3427 11
= 3429 3430
all 3431
spec 26 3412 377
spec 3432 3413 3433
spec 3426 3414 3434
+ 3418 220
+ 3422 1125
= 3437 3423
+ 0 217
= 367 3439
spec 18 116 377
spec 3440 101 3441
refl 3436
law 3443
subst 3438 220 3414 3442 3444
+ 0 1125
= 3396 3446
= 3395 0
+ 217 216
* 3449 0
+ 216 358
* 3451 8
= 3452 0
+ 224 222
+ 3388 3386
= 3455 0
+ 3412 222
+ 3420 3386
+ 3420 0
= 3458 3459
* 358 0
* 0 358
= 3461 3462
spec 66 216 377
spec 3463 0 3464
refl 3457
law 3466
subst 3460 222 3413 3465 3467
+ 0 3386
= 3455 3469
= 222 3413
spec 66 217 377
spec 3471 0 3472
refl 3454
law 3474
subst 3470 224 3412 3473 3475
subst 3456 3457 3418 3468 3476
* 3451 0
+ 222 3461
= 3478 3479
* 889 0
+ 3461 59
= 3481 3482
all 3483
spec 80 217 377
spec 3484 216 3485
spec 3480 0 3486
subst 3453 3454 3418 3477 3487
= 3395 64
+ 0 358
= 359 3490
spec 18 216 377
spec 3491 217 3492
refl 3392
law 3494
subst 3489 218 3449 3493 3495
subst 3448 3450 3418 3488 3496
subst 3447 3392 3418 3497 3409
subst 3397 3436 3419 3445 3498
subst 3397 3419 3416 3435 3499
subst 3417 3393 3416 3500 3409
+ 3413 116
+ 3412 101
+ 3502 3503
+ 3421 217
+ 3420 116
+ 3505 3506
= 3507 0
+ 3412 3414
+ 3413 3509
+ 3421 3459
= 3511 3425
* 20 429
+ 3513 11
+ 3513 0
+ 8 3515
= 3514 3516
all 3517
spec 37 3413 377
spec 3518 3412 3519
spec 3512 3414 3520
+ 116 3503
+ 3413 3522
+ 217 3506
+ 3421 3524
= 3525 3424
= 3524 0
+ 3412 220
+ 3420 1125
= 3529 3459
refl 3528
law 3531
subst 3530 220 3414 3442 3532
+ 217 3459
+ 3420 367
= 3534 3535
+ 216 11
+ 8 389
= 3537 3538
all 3539
spec 37 116 377
spec 3540 3412 3541
spec 3536 101 3542
subst 3527 3528 3509 3533 3543
refl 3523
law 3545
subst 3526 3522 3509 3544 3546
+ 3505 0
+ 3421 367
= 3548 3549
+ 3513 8
+ 3551 0
= 3552 3514
all 3553
spec 26 3413 377
spec 3554 116 3555
spec 3550 3503 3556
subst 3508 3523 3510 3547 3557
subst 3508 3510 3416 3521 3558
+ 3502 225
+ 3505 3389
= 3561 3548
+ 0 116
= 3389 3563
refl 225
law 3565
subst 3564 224 3412 3473 3566
refl 3560
law 3568
subst 3562 225 3503 3567 3569
+ 0 3389
= 3390 3571
= 3387 3439
refl 223
law 3574
subst 3573 222 3413 3465 3575
refl 226
law 3577
subst 3572 223 3502 3576 3578
subst 3391 3560 3504 3570 3579
subst 3391 3504 3416 3559 3580
subst 3391 3416 3393 3501 3581
subst 3391 3393 227 3411 3582
intro 3583
intro 3584
gen 3585
gen 3586
gen 3587
gen 3588
gen 3589
gen 3590
gen 3591
mp 237 3385 3592
intro 3593
+ 1169 8
= 0 3595
= 3595 0
spec 6 0 377
= 3595 16
refl 210
law 3600
subst 3599 209 1 1624 3601
subst 3597 5 0 3598 3602
subst 3596 210 0 3603 3601
subst 197 0 210 3604 377
intro 3605
gen 3606
gen 3607
gen 3608
mp 215 3594 3609
intro 3610
= 9 0
+ 0 54
spec 18 0 377
spec 17 54 3614
+ 8 54
= 0 3616
= 3616 0
s 2
s 1614
= 3620 152
refl 3619
law 3622
subst 3621 2 0 1858 3623
addS 0 1
law 3625
subst 3618 3619 152 3624 3626
refl 3613
law 3628
subst 3617 3613 152 3627 3629
subst 3612 3613 206 3615 3630
gen 3631
mp 208 3611 3632
intro 3633
= 403 28
refl 386
law 3636
subst 3635 20 0 377 3637
+ 0 101
= 220 3639
refl 198
law 3641
subst 3640 101 8 377 3642
subst 2252 386 11 3638 3643
intro 3644
intro 3645
gen 3646
gen 3647
gen 3648
gen 3649
mp 205 3634 3650
intro 3651
imp 281 83
spec 174 0 377
spec 173 8 3654
= 11 101
imp 3656 83
all 3657
imp 3658 83
imp 303 3659
spec 165 8 377
spec 3660 0 3661
mp 159 3662 377
mp 163 3655 3663
imp 197 110
spec 99 8 377
spec 3665 0 3666
refl 0
law 3668
subst 281 0 8 377 3669
mp 93 3667 3670
mp 97 377 3671
intro 3672
mp 3653 3664 3673
intro 3674
gen 3675
gen 3676
mp 195 3652 3677
intro 3678
mp 180 377 377
intro 3680
intro 3681
mp 183 377 3682
intro 3683
dne 3684
mp 179 3685 377
intro 3686
intro 3687
gen 3688
gen 3689
gen 3690
mp 188 3679 3691
intro 3692
spec 157 0 377
mp 151 3694 377
spec 2383 0 377
+ 969 8
= 3697 0
= 0 122
refl 124
law 3700
subst 3699 124 20 377 3701
refl 20
law 3703
subst 2826 20 124 3702 3704
= 3697 117
subst 283 8 152 377 856
+ 54 3639
+ 101 152
+ 116 9
= 0 3710
= 3710 0
+ 101 206
+ 116 1397
= 3714 0
+ 54 102
+ 54 457
= 3717 206
= 117 3563
spec 18 101 377
spec 3719 0 3720
refl 3716
law 3722
subst 3718 102 3639 3721 3723
+ 116 206
+ 54 117
= 3725 3726
+ 217 11
+ 8 367
= 3728 3729
all 3730
spec 37 101 377
spec 3731 54 3732
spec 3727 0 3733
subst 3715 3716 3708 3724 3734
= 3710 117
refl 3709
law 3737
subst 3736 152 206 3631 3738
subst 3712 3713 3708 3735 3739
subst 3711 3709 3708 3740 3738
+ 1352 0
+ 54 116
+ 3743 8
= 3744 0
+ 3743 0
= 3746 3726
+ 1397 0
= 3748 2479
all 3749
spec 26 54 377
spec 3750 101 3751
spec 3747 0 3752
subst 3745 3716 3708 3724 3753
= 3697 16
= 969 0
+ 101 54
spec 3719 54 3720
+ 116 54
= 0 3759
= 3759 0
+ 101 1
s 3762
+ 116 1
s 3764
= 3765 152
add0 101
law 3767
refl 3763
law 3769
subst 3766 3762 101 3768 3770
addS 101 1
law 3772
subst 3761 3763 867 3771 3773
refl 3757
law 3775
subst 3760 3757 867 3774 3776
subst 3756 3757 1352 3758 3777
refl 868
law 3779
subst 3755 867 1352 3778 3780
subst 3698 3742 3708 3754 3781
subst 3698 3708 3709 3741 3782
subst 3706 152 8 3707 3783
subst 3698 124 20 3705 3784
mp 995 3696 3785
intro 3786
mp 2385 377 3787
intro 3788
gen 3789
mp 155 3695 3790
intro 3791
dne 3792
mp 998 377 3793
intro 3794
= 101 102
subst 281 0 1 377 3669
= 0 3762
refl 1822
law 3799
subst 3798 1822 20 1824 3800
subst 3796 1 0 3797 3801
subst 1557 28 8 377 3802
mp 40 377 3803
intro 3804
dne 3805
mp 998 377 3806
intro 3807
mp 151 3795 3808
intro 3809
dne 3810
mp 998 377 3811
intro 3812
gen 3813
mp 96 377 3814
intro 3815
dne 3816
intro 3817
intro 3818
gen 3819
gen 3820
mp 175 3693 3821
intro 3822
= 11 135
imp 3824 83
all 3825
imp 3826 83
imp 316 3827
all 3828
imp 165 3829
all 3830
imp 86 83
= 11 1
imp 3833 83
all 3834
imp 3835 83
imp 3832 3836
all 3837
ind 165
mp 86 377 1015
intro 3840
dne 3841
intro 3842
gen 3843
mp 3838 3839 3844
= 28 867
imp 3846 83
all 3847
imp 3848 83
= 11 969
imp 3850 83
all 3851
imp 3852 83
spec 142 0 377
spec 141 20 3854
imp 262 83
imp 2988 83
all 3857
imp 3858 83
imp 3856 3859
spec 3860 0 377
imp 262 3013
spec 142 20 377
spec 3862 0 3863
mp 110 3864 377
subst 2465 152 8 3707 3865
mp 998 377 3866
intro 3867
mp 303 3861 3868
mp 3659 3855 3869
subst 3853 152 8 3707 3870
mp 3849 377 3871
intro 3872
gen 3873
mp 155 3695 3874
intro 3875
dne 3876
mp 3827 377 3877
intro 3878
= 11 867
imp 3880 83
all 3881
imp 3882 83
spec 86 9 377
subst 3883 1 0 3797 3884
mp 3827 377 3885
intro 3886
mp 151 3879 3887
intro 3888
dne 3889
intro 3890
gen 3891
intro 3892
gen 3893
mp 3831 3845 3894
mp 166 3823 3895
intro 3896
= 152 1
imp 3898 83
= 9 152
imp 3900 83
all 3901
imp 3902 83
imp 3899 3903
imp 157 3904
all 3905
imp 2359 83
= 1 152
imp 3908 83
all 3909
imp 3910 83
imp 3907 3911
ind 157
mp 2359 377 2365
intro 3914
dne 3915
intro 3916
mp 3912 3913 3917
= 152 152
spec 3901 0 377
refl 152
law 3921
mp 3919 3920 3922
intro 3923
intro 3924
intro 3925
gen 3926
mp 3906 3918 3927
mp 158 3897 3928
intro 3929
nz 0
law 3931
+ 8 152
= 3933 1614
+ 0 9
= 3935 2
= 9 1
imp 3936 3937
+ 0 135
= 3939 16
= 135 8
imp 3940 3941
all 3942
spec 49 152 377
spec 3943 1 3944
spec 3938 8 3945
+ 20 9
= 3947 0
= 0 1822
refl 1614
law 3950
subst 3949 1614 8 1616 3951
subst 2474 8 1614 3952 377
+ 54 16
= 0 2473
+ 1398 8
= 3956 0
= 2480 206
= 28 45
spec 18 8 377
spec 3959 0 3960
refl 2479
law 3962
subst 3958 11 16 3961 3963
+ 1398 0
+ 54 28
= 3965 3966
spec 3750 8 3751
spec 3967 0 3968
subst 3957 2479 3954 3964 3969
= 2473 16
spec 3959 54 3960
+ 20 54
= 0 3973
= 3973 0
s 1822
= 3976 152
refl 3620
law 3978
subst 3977 1614 8 1616 3979
addS 8 1
law 3981
subst 3975 3620 9 3980 3982
refl 3616
law 3984
subst 3974 3616 9 3983 3985
subst 1396 3616 1397 3972 3986
refl 10
law 3988
subst 3971 9 1397 3987 3989
subst 2474 3748 3954 3970 3990
subst 3955 10 3954 3991 3989
+ 8 206
+ 20 1397
= 3994 0
+ 20 206
= 3996 3966
+ 101 11
+ 8 102
= 3998 3999
all 4000
spec 37 8 377
spec 4001 54 4002
spec 3997 0 4003
subst 3995 2479 3954 3964 4004
= 3947 28
refl 3933
law 4007
subst 4006 152 206 3631 4008
subst 3948 3993 3954 4005 4009
subst 3948 3954 10 3992 4010
subst 3948 10 1614 3953 4011
mp 3934 3946 4012
mp 3898 3932 4013
mp 83 377 4014
intro 4015
gen 4016
mp 146 377 4017
intro 4018
dne 4019
intro 4020
gen 4021
mp 149 3930 4022
intro 4023
= 868 135
imp 4025 83
all 4026
imp 4027 83
spec 4026 0 377
+ 867 8
= 4030 152
= 0 124
refl 28
law 4033
subst 4032 28 8 377 4034
subst 283 8 28 4035 856
= 4030 0
+ 54 45
s 28
s 124
= 0 4040
= 4040 0
+ 45 54
+ 8 101
+ 4044 54
= 4045 0
+ 0 1398
= 3993 2479
spec 37 0 377
spec 36 54 4049
spec 4048 20 4050
+ 0 3973
+ 8 3757
= 4053 11
= 102 3639
spec 18 20 377
spec 4055 54 4056
refl 4052
law 4058
subst 4054 3973 1398 4057 4059
+ 4044 0
= 4061 3999
spec 26 0 377
spec 25 20 4063
spec 4062 54 4064
subst 4046 4052 4047 4060 4065
subst 4046 4047 4038 4051 4066
s 45
= 0 4045
+ 45 1
s 4070
+ 4044 1
s 4072
= 4073 152
add0 45
law 4075
refl 4071
law 4077
subst 4074 4070 45 4076 4078
addS 45 1
law 4080
subst 4046 4071 4068 4079 4081
refl 4043
law 4083
subst 4069 4043 4068 4082 4084
= 4040 152
spec 4055 0 4056
refl 4039
law 4088
subst 4086 28 45 4087 4089
subst 4042 4068 4043 4085 4090
subst 4042 4043 4038 4067 4091
subst 4041 4039 4038 4092 4089
+ 1352 8
= 4094 0
+ 54 124
= 4096 206
refl 3966
law 4098
subst 4097 28 45 4087 4099
= 3742 3716
spec 3750 20 3751
spec 4101 0 4102
subst 4095 3966 4038 4100 4103
= 4030 16
= 867 0
= 0 3757
= 3757 0
= 3763 152
refl 3976
law 4110
subst 4109 1822 20 1824 4111
addS 20 1
law 4113
subst 4108 3976 135 4112 4114
refl 3973
law 4116
subst 4107 3973 135 4115 4117
subst 4106 3973 1398 4057 4118
refl 136
law 4120
subst 4105 135 1398 4119 4121
subst 4037 3965 4038 4104 4122
subst 4037 4038 4039 4093 4123
subst 4031 28 8 4036 4124
mp 137 4029 4125
intro 4126
mp 4028 377 4127
intro 4128
gen 4129
mp 96 377 4130
intro 4131
dne 4132
intro 4133
gen 4134
gen 4135
mp 143 4024 4136
intro 4137
+ 2940 0
= 4139 122
imp 4140 83
all 4141
imp 4142 83
+ 873 0
= 4144 2940
imp 4145 83
all 4146
imp 4147 83
+ 2940 11
= 4149 122
spec 4146 11 377
+ 873 21
= 4152 3639
= 0 878
refl 2937
law 4155
subst 4154 2937 116 377 4156
refl 116
law 4158
subst 2835 116 2937 4157 4159
+ 878 0
= 4152 4161
= 0 457
refl 102
law 4164
subst 4163 102 20 377 4165
subst 2826 20 102 4166 3704
= 4152 0
+ 101 217
+ 8 4169
+ 0 4170
+ 2937 102
+ 878 457
= 0 4173
= 4173 0
+ 8 217
+ 4176 3639
+ 20 216
+ 8 116
+ 4178 4179
= 4180 0
+ 0 4169
+ 8 4182
spec 4001 0 4002
spec 35 4169 4184
+ 217 3639
+ 8 4186
+ 216 4179
+ 20 4188
= 4189 28
= 4188 0
+ 0 2940
+ 8 873
= 4193 11
+ 0 216
= 389 4195
spec 18 217 377
spec 4196 101 4197
refl 4192
law 4199
subst 4194 2940 4169 4198 4200
+ 358 11
+ 8 359
= 4202 4203
all 4204
spec 37 217 377
spec 4205 0 4206
spec 3539 101 4207
subst 4191 4192 4182 4201 4208
refl 4187
law 4210
subst 4190 4186 4182 4209 4211
+ 4178 0
+ 20 389
= 4213 4214
= 1069 3998
all 4216
spec 26 8 377
spec 4217 217 4218
spec 4215 3639 4219
subst 4181 4187 4183 4212 4220
subst 4181 4183 4171 4185 4221
+ 4176 102
+ 4178 457
= 4224 4213
refl 4223
law 4226
subst 4225 102 3639 3721 4227
+ 0 457
= 4173 4229
spec 4196 8 4197
refl 4172
law 4232
subst 4230 2937 4176 4231 4233
subst 4175 4223 4177 4228 4234
subst 4175 4177 4171 4222 4235
subst 4174 4172 4171 4236 4233
+ 4169 16
+ 116 216
+ 4239 386
= 4240 0
+ 0 4176
+ 101 4242
+ 8 4178
+ 116 4244
= 4245 0
+ 101 4176
+ 0 4247
+ 116 4178
+ 8 4249
= 4250 11
+ 116 28
+ 20 117
= 4252 4253
spec 3731 8 3732
spec 4254 217 4255
refl 4248
law 4257
subst 4251 4247 4170 4256 4258
+ 116 11
+ 8 117
= 4260 4261
spec 3731 0 3732
spec 4262 4176 4263
subst 4246 4248 4171 4259 4264
+ 217 16
+ 101 4266
+ 216 386
+ 116 4268
= 4269 117
= 4268 0
+ 0 2937
+ 8 878
= 4273 11
refl 4272
law 4275
subst 4274 2937 4176 4231 4276
spec 3539 8 4207
subst 4271 4272 4242 4277 4278
refl 4267
law 4280
subst 4270 4266 4242 4279 4281
+ 4239 0
+ 116 389
= 4283 4284
+ 2937 0
= 4286 3728
all 4287
spec 26 101 377
spec 4288 217 4289
spec 4285 16 4290
subst 4241 4267 4243 4282 4291
subst 4241 4243 4171 4265 4292
+ 4169 11
+ 4239 21
= 4295 4283
refl 4294
law 4297
subst 4296 11 16 3961 4298
= 4152 1094
refl 4149
law 4301
subst 4300 2940 4169 4198 4302
subst 4168 4294 4238 4299 4303
subst 4168 4238 4171 4293 4304
subst 4168 4171 4172 4237 4305
subst 4162 102 20 4167 4306
subst 4153 2937 116 4160 4307
mp 4150 4151 4308
intro 4309
mp 4148 377 4310
intro 4311
gen 4312
mp 105 377 4313
intro 4314
dne 4315
mp 4143 377 4316
intro 4317
gen 4318
mp 120 377 4319
intro 4320
dne 4321
intro 4322
intro 4323
gen 4324
gen 4325
gen 4326
gen 4327
mp 134 4138 4328
intro 4329
= 117 20
imp 4331 83
all 4332
imp 4333 83
= 4260 20
spec 454 11 377
+ 217 21
= 4337 0
= 4337 16
= 0 1800
refl 457
law 4341
subst 4340 457 101 377 4342
refl 101
law 4344
subst 2828 101 457 4343 4345
+ 0 4179
+ 457 0
+ 1800 8
= 0 4349
= 4349 0
+ 4179 0
+ 20 217
+ 4353 8
= 4354 0
+ 8 3563
spec 35 116 4184
+ 20 2937
= 4358 28
spec 3440 0 3441
refl 4261
law 4361
subst 4359 117 3563 4360 4362
+ 4353 0
+ 20 367
= 4364 4365
spec 4217 116 4218
spec 4366 0 4367
subst 4355 4261 4356 4363 4368
subst 4355 4356 4347 4357 4369
= 4349 16
spec 3440 8 3441
refl 4348
law 4373
subst 4371 457 4179 4372 4374
subst 4351 4352 4347 4370 4375
subst 4350 4348 4347 4376 4374
+ 116 16
+ 217 386
= 4379 0
+ 8 1800
= 4381 11
refl 4229
law 4383
subst 4382 457 4179 4372 4384
spec 3540 0 3541
spec 3730 8 4386
subst 4380 4229 4347 4385 4387
= 4337 367
refl 4260
law 4390
subst 4389 11 16 3961 4391
subst 4338 4378 4347 4388 4392
subst 4338 4347 4348 4377 4393
subst 4339 457 101 4346 4394
subst 4338 102 20 4167 4395
mp 4335 4336 4396
intro 4397
mp 456 377 4398
intro 4399
gen 4400
mp 105 377 4401
intro 4402
dne 4403
mp 4334 377 4404
intro 4405
gen 4406
mp 105 377 4407
intro 4408
dne 4409
intro 4410
intro 4411
gen 4412
gen 4413
gen 4414
mp 115 4330 4415
intro 4416
= 1614 0
spec 95 1 377
= 1822 0
subst 4420 8 0 377 1616
mp 4418 4419 4421
intro 4422
intro 4423
gen 4424
gen 4425
mp 100 4417 4426
intro 4427
= 3613 152
spec 89 54 377
= 0 9
subst 4431 152 206 3631 3922
subst 3618 206 152 4432 3615
mp 4429 4430 4433
intro 4434
gen 4435
mp 92 4428 4436
intro 4437
spec 84 0 377
mp 6 4439 3598
intro 4440
gen 4441
mp 87 4438 4442
intro 4443
* 198 8
= 4445 0
* 0 21
* 8 198
= 4448 0
* 0 20
+ 4450 64
* 8 101
* 8 20
+ 4452 4453
= 4454 0
+ 70 64
+ 3399 4453
= 4457 3401
spec 66 0 377
spec 65 8 4459
refl 4456
law 4461
subst 4458 64 59 4460 4462
+ 0 4453
= 4454 4464
spec 65 20 4459
refl 4451
law 4467
subst 4465 4450 70 4466 4468
subst 4455 4456 77 4463 4469
* 8 102
+ 4452 59
= 4471 4472
spec 74 0 377
spec 73 20 4474
spec 4473 8 4475
subst 4449 4451 77 4470 4476
* 198 0
* 0 198
= 4478 4479
spec 66 21 377
spec 4480 0 4481
subst 4446 4447 77 4477 4482
gen 4483
gen 4484
gen 4485
mp 81 4444 4486
intro 4487
* 20 3933
* 20 152
+ 69 4490
= 4489 4491
imp 72 4492
all 4493
* 8 2
* 8 1
+ 59 4496
= 4495 4497
ind 72
* 20 1614
= 4500 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4504 4505
* 20 1
= 0 4507
mul0 8
law 4509
refl 4496
law 4511
subst 4508 4496 1 4510 4512
refl 4503
law 4514
subst 4506 1 4496 4513 4515
= 0 4504
add0 59
law 4518
subst 4517 4503 59 4519 4515
subst 4502 4503 4497 4516 4520
= 4500 70
refl 4495
law 4523
subst 4522 2 0 1858 4524
subst 4501 59 4497 4521 4525
mp 4498 4499 4526
* 101 3947
= 4528 0
* 20 12
* 101 2424
= 4531 0
+ 68 20
* 101 21
+ 4534 101
= 4535 0
+ 71 20
* 101 20
+ 4538 3399
+ 4539 101
= 4540 0
+ 70 20
+ 69 4542
+ 3399 101
+ 4538 4544
+ 4538 0
= 4545 4546
* 101 9
= 0 4548
mulS 20 0
law 4550
refl 4490
law 4552
subst 4549 4490 4542 4551 4553
refl 4543
law 4555
subst 4547 4542 4490 4554 4556
+ 4539 0
+ 4538 3401
= 4558 4559
* 116 101
+ 4561 8
+ 4562 0
+ 4561 11
= 4563 4564
all 4565
spec 26 69 377
spec 4566 70 4567
spec 4560 20 4568
subst 4541 4543 4491 4557 4569
= 4535 3639
refl 4533
law 4572
subst 4571 68 71 377 4573
subst 4536 4537 4491 4570 4574
mulS 20 11
law 4576
subst 4532 4533 4491 4575 4577
* 101 0
= 4528 4579
addS 8 0
law 4581
refl 4489
law 4583
subst 4580 3933 12 4582 4584
subst 4529 4530 4491 4578 4585
intro 4586
gen 4587
mp 4494 4527 4588
gen 4589
gen 4590
mp 75 4488 4591
intro 4592
* 8 152
* 152 8
= 4594 4595
imp 65 4596
all 4597
* 0 1
= 4599 51
ind 65
= 4496 0
= 0 1160
refl 51
law 4604
subst 4603 51 1 1645 4605
mul0 0
law 4607
subst 4602 1 51 4606 4608
mp 4600 4601 4609
* 20 9
= 4611 0
+ 59 8
+ 69 20
= 4614 0
+ 64 8
* 9 20
= 0 4617
spec 62 0 377
spec 61 8 4619
refl 4595
law 4621
subst 4618 4595 4616 4620 4622
= 4614 45
refl 4613
law 4625
subst 4624 59 64 377 4626
subst 4615 4616 4595 4623 4627
mulS 8 0
law 4629
subst 4612 4613 4595 4628 4630
intro 4631
gen 4632
mp 4598 4610 4633
gen 4634
mp 67 4593 4635
intro 4636
* 9 152
+ 4594 152
= 4638 4639
imp 61 4640
all 4641
* 152 1
+ 4599 1
= 4643 4644
ind 61
* 9 1
= 4647 0
+ 4496 1
= 0 4649
add0 4599
law 4651
refl 4644
law 4653
subst 4650 4644 4599 4652 4654
= 0 4496
refl 4599
law 4657
subst 4656 4599 1 4608 4658
subst 2020 4599 4644 4655 4659
mul0 152
law 4661
subst 4648 1 4644 4660 4662
mp 4645 4646 4663
* 135 9
= 4665 0
+ 58 9
* 135 8
+ 4668 135
= 4669 0
+ 60 9
+ 69 8
+ 4672 135
= 4673 0
+ 60 8
s 4675
+ 4672 20
s 4677
= 4678 0
+ 4613 0
s 4680
+ 4614 8
s 4682
= 4683 0
+ 4613 152
+ 4614 9
= 4686 3935
= 0 4611
refl 4594
law 4689
subst 4688 4594 4613 4630 4690
refl 4685
law 4692
subst 4687 4613 4594 4691 4693
= 0 4686
addS 4613 0
law 4696
subst 4695 4685 4681 4697 4693
subst 4684 4685 4639 4694 4698
= 4678 152
+ 4672 0
+ 4505 8
= 4701 4702
+ 4538 8
+ 4704 0
+ 4546 8
= 4705 4706
all 4707
spec 32 59 377
spec 4708 0 4709
spec 4703 8 4710
refl 4676
law 4712
subst 4700 4675 4680 4711 4713
subst 4679 4681 4639 4699 4714
addS 60 8
law 4716
subst 4674 4676 4639 4715 4717
= 4669 3939
refl 4667
law 4720
subst 4719 58 60 377 4721
subst 4670 4671 4639 4718 4722
mulS 9 0
law 4724
subst 4666 4667 4639 4723 4725
intro 4726
gen 4727
mp 4642 4664 4728
gen 4729
mp 63 4637 4730
intro 4731
* 54 152
= 4733 152
imp 56 4734
all 4735
* 54 1
= 4737 1
ind 56
mul0 54
law 4740
mp 4738 4739 4741
* 54 9
= 4743 0
= 2475 0
s 1336
s 2484
= 4747 0
s 55
s 1150
= 4750 152
refl 4749
law 4752
subst 4751 55 0 377 4753
= 4747 152
add0 55
law 4756
refl 4746
law 4758
subst 4755 1336 55 4757 4759
subst 4748 4749 152 4754 4760
addS 55 1
law 4762
subst 4745 4746 152 4761 4763
mulS 54 0
law 4765
subst 4744 1338 152 4764 4766
intro 4767
gen 4768
mp 4736 4742 4769
mp 57 4732 4770
intro 4771
* 1 152
= 4773 1
imp 52 4774
all 4775
* 1 1
= 4777 1
ind 52
mul0 1
law 4780
mp 4778 4779 4781
* 1 9
= 4783 0
= 2547 0
add0 51
law 4786
subst 4785 51 1 377 4787
mulS 1 0
law 4789
subst 4784 1518 1 4788 4790
intro 4791
gen 4792
mp 4776 4782 4793
mp 53 4772 4794
intro 4795
= 102 28
= 101 20
imp 4797 4798
= 117 11
imp 4800 1794
all 4801
spec 43 20 377
spec 4802 8 4803
spec 4799 0 4804
= 4044 0
spec 17 8 3614
subst 4806 16 11 4807 377
subst 1374 45 11 4808 4087
mp 39 4805 4809
intro 4810
gen 4811
gen 4812
gen 4813
mp 50 4796 4814
intro 4815
+ 20 152
= 4817 3933
imp 4818 40
imp 41 4819
all 4820
= 1614 2
imp 4822 93
ind 41
subst 4420 2 0 1858 377
subst 197 1614 0 4825 3952
intro 4826
mp 4823 4824 4827
= 4039 12
inj 28 11
law 4830
+ 101 9
= 4832 0
subst 4833 3933 12 4582 377
= 0 4832
addS 20 0
law 4836
refl 4817
law 4838
subst 4835 4817 4039 4837 4839
subst 4042 4817 12 4834 4840
mp 4829 4831 4841
mp 39 377 4842
intro 4843
intro 4844
gen 4845
mp 4821 4828 4846
gen 4847
gen 4848
mp 44 4816 4849
intro 4850
+ 101 21
= 4852 0
+ 198 8
= 4854 0
+ 386 0
+ 403 0
+ 20 102
= 4857 4858
spec 4217 20 4218
spec 4859 0 4860
= 4854 16
spec 4055 8 4056
refl 22
law 4864
subst 4862 21 386 4863 4865
subst 4855 4856 34 4861 4866
= 0 4854
+ 198 0
+ 101 28
= 4869 4870
= 4348 4260
all 4872
spec 26 20 377
spec 4873 8 4874
spec 4871 0 4875
subst 4868 22 23 4876 4865
subst 4853 22 34 4867 4877
gen 4878
gen 4879
gen 4880
mp 38 4851 4881
intro 4882
+ 20 16
= 0 3052
spec 4873 0 4874
spec 4216 8 4886
refl 29
law 4888
subst 4885 29 4884 4887 4889
= 4852 102
refl 23
law 4892
subst 4891 11 16 3961 4893
subst 4853 4884 29 4890 4894
subst 4855 23 29 4895 4876
gen 4896
gen 4897
gen 4898
mp 33 4883 4899
intro 4900
+ 21 152
+ 20 3933
= 4902 4903
imp 24 4904
all 4905
+ 11 1
+ 8 2
= 4907 4908
ind 24
+ 21 1
= 4911 0
= 21 28
= 0 1614
refl 2
law 4915
subst 4914 2 0 1858 4916
refl 11
law 4918
subst 4913 0 2 4917 4919
add0 11
law 4921
subst 4912 11 4908 4920 4922
mp 4909 4910 4923
+ 198 9
= 4925 0
s 22
s 4854
= 4928 0
s 23
s 4852
= 4931 0
+ 20 12
+ 101 2424
= 4934 102
= 0 3947
subst 4936 3933 12 4582 4008
refl 4933
law 4938
subst 4935 12 3933 4937 4939
= 0 4934
addS 20 11
law 4942
subst 4941 4933 4930 4943 4939
subst 4932 4933 4903 4940 4944
= 4928 152
refl 4927
law 4947
subst 4946 22 23 377 4948
subst 4929 4930 4903 4945 4949
addS 21 0
law 4951
subst 4926 4927 4903 4950 4952
intro 4953
gen 4954
mp 4906 4924 4955
gen 4956
gen 4957
mp 27 4901 4958
intro 4959
+ 152 8
= 3933 4961
imp 17 4962
all 4963
= 2 5
ind 17
= 0 1608
refl 5
law 4968
subst 4967 5 0 3598 4969
subst 4418 0 5 4970 1858
mp 4965 4966 4971
s 16
+ 9 20
= 0 4974
spec 14 0 377
spec 13 8 4976
refl 4961
law 4978
subst 4975 4961 4973 4977 4979
= 2424 152
subst 4981 11 16 377 2649
subst 2478 4973 4961 4980 4982
subst 3948 12 4961 4983 4582
intro 4984
gen 4985
mp 4964 4972 4986
gen 4987
mp 19 4960 4988
intro 4989
+ 9 152
s 3933
= 4991 4992
imp 13 4993
all 4994
+ 152 1
= 4996 3619
ind 13
+ 9 1
= 4999 0
subst 3900 0 2 4917 3922
add0 152
law 5002
subst 5000 152 3619 5001 5003
mp 4997 4998 5004
+ 135 9
= 5006 0
s 10
s 2473
= 5009 0
s 12
s 2424
= 5012 152
refl 5011
law 5014
subst 5013 12 3933 4937 5015
= 5009 152
refl 5008
law 5018
subst 5017 10 12 377 5019
subst 5010 5011 4992 5016 5020
addS 9 0
law 5022
subst 5007 5008 4992 5021 5023
intro 5024
gen 5025
mp 4995 5005 5026
gen 5027
mp 15 4990 5028
intro 5029
+ 1 152
= 5031 152
imp 6 5032
all 5033
ind 6
mp 1409 5035 1622
+ 1 9
= 5037 0
s 5
s 1608
= 5040 152
refl 5039
law 5042
subst 5041 5 0 377 5043
addS 1 0
law 5045
subst 5038 5039 152 5044 5046
intro 5047
gen 5048
mp 5034 5036 5049
mp 7 5030 5050
intro 5051
gen 1858
mp 4 5052 5053"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 7 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 3 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n7 : Nat, (((n0 + n7) = n2) → False)) → False) → (n5 = n2)) → ((((∀ n7 : Nat, (((n2 + n7) = n0) → False)) → False) → (n5 = n0)) → False)) → False) → ((((((∀ n7 : Nat, (((n5 + n7) = n1) → False)) → False) → ((n5 + n4) = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = n5) → False)) → False) → (n4 = 0)) → False)) → False) → (((((((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((n6 = (n0 + n7)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = n6) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((n6 = (n5 + n7)) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → ((n6 = (n5 + n7)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((n6 = (n0 + n7)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = n6) → False)) → False) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, ((n0 + n7) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (n3 = 0))) → ((((∃ n7 : Nat, ((n0 + n7) = n2)) → (n5 = n2)) ∧ ((∃ n7 : Nat, ((n2 + n7) = n0)) → (n5 = n0))) → ((((∃ n7 : Nat, ((n5 + n7) = n1)) → ((n5 + n4) = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n5)) → (n4 = 0))) → ((((∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) ∧ (n6 = (n0 + n7)))) ∧ (∃ n7 : Nat, ((n2 + n7) = n6))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (n6 = (n5 + n7))))) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (n6 = (n5 + n7)))) → ((∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) ∧ (n6 = (n0 + n7)))) ∧ (∃ n7 : Nat, ((n2 + n7) = n6))))))))))))))) :=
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
