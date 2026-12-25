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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 3 9
v n2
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
s 0
+ 25 1
= 26 3
imp 27 5
all 28
imp 29 5
s 9
+ 31 1
= 32 3
imp 33 5
all 34
imp 35 5
= 9 2
imp 37 5
imp 36 38
imp 39 5
imp 40 5
all 41
imp 42 5
+ 9 1
= 44 0
imp 45 5
all 46
imp 47 5
imp 48 5
imp 43 49
imp 50 5
= 1 3
imp 51 52
imp 52 51
imp 54 5
imp 53 55
imp 56 5
imp 30 57
imp 24 58
all 59
all 60
all 61
all 62"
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
imp 163 93
imp 97 176
all 177
all 178
= 28 101
imp 180 83
all 181
imp 182 83
imp 183 160
imp 106 150
imp 185 83
imp 184 186
imp 187 83
imp 188 184
all 189
all 190
all 191
= 10 20
imp 193 83
all 194
imp 195 83
imp 159 196
all 197
all 198
imp 171 83
imp 200 163
all 201
all 202
= 101 8
= 20 0
+ 101 20
= 206 11
imp 205 207
imp 204 208
all 209
all 210
all 211
all 212
+ 54 0
= 152 214
all 215
* 1 20
+ 217 0
= 8 218
imp 93 219
all 220
all 221
all 222
v n6
v n5
+ 224 225
= 226 20
+ 116 101
= 228 8
* 224 0
+ 230 116
* 225 0
+ 232 101
+ 231 233
+ 70 8
= 234 235
imp 229 236
imp 227 237
all 238
all 239
all 240
all 241
all 242
all 243
all 244
= 28 21
imp 246 83
all 247
imp 248 83
all 249
all 250
s 206
+ 252 0
= 253 124
imp 254 83
all 255
imp 256 83
imp 171 257
all 258
all 259
all 260
imp 188 185
all 262
all 263
all 264
= 124 20
imp 121 266
= 102 116
imp 268 83
all 269
imp 270 83
= 8 1
imp 271 272
imp 273 83
imp 267 274
imp 275 83
= 10 101
imp 277 83
all 278
imp 279 83
= 8 117
imp 281 83
imp 280 282
imp 283 83
imp 284 83
all 285
imp 286 83
= 117 8
imp 288 83
all 289
imp 290 83
imp 280 83
imp 291 292
imp 293 83
imp 287 294
imp 276 295
all 296
all 297
all 298
all 299
imp 257 171
all 301
all 302
all 303
imp 280 287
imp 291 305
imp 276 306
all 307
all 308
all 309
all 310
= 0 101
= 11 116
imp 313 83
all 314
imp 315 83
imp 316 83
imp 287 317
imp 318 83
imp 312 319
imp 319 312
hyp
spec 178 0 322
spec 177 101 323
mp 316 324 322
+ 225 0
= 326 116
imp 327 83
all 328
imp 329 83
= 122 101
imp 330 331
= 117 225
imp 333 83
all 334
imp 335 83
= 20 1
imp 336 337
imp 338 83
imp 332 339
imp 340 83
= 10 116
imp 342 83
all 343
imp 344 83
= 8 326
imp 346 83
imp 345 347
imp 348 83
imp 349 83
all 350
imp 351 83
= 326 8
imp 353 83
all 354
imp 355 83
imp 345 83
imp 356 357
imp 358 83
imp 352 359
imp 341 360
+ 224 0
= 362 225
imp 363 83
all 364
imp 365 83
+ 225 8
= 367 116
imp 366 368
= 326 224
imp 370 83
all 371
imp 372 83
imp 373 272
imp 374 83
imp 369 375
imp 376 83
= 8 362
imp 378 83
imp 280 379
imp 380 83
imp 381 83
all 382
imp 383 83
= 362 8
imp 385 83
all 386
imp 387 83
= 10 225
imp 389 83
all 390
imp 391 83
imp 392 83
imp 388 393
imp 394 83
imp 384 395
imp 377 396
all 397
v n7
+ 399 0
= 400 101
imp 401 83
all 402
imp 403 83
+ 224 8
= 405 20
imp 404 406
= 102 399
imp 408 83
all 409
imp 410 83
imp 411 272
imp 412 83
imp 407 413
imp 414 83
= 8 400
imp 416 83
imp 280 417
imp 418 83
imp 419 83
all 420
imp 421 83
= 400 8
imp 423 83
all 424
imp 425 83
imp 426 292
imp 427 83
imp 422 428
imp 415 429
all 430
all 431
spec 299 101 322
spec 432 20 433
spec 398 8 434
spec 361 0 435
mp 276 436 322
mp 287 437 322
mp 291 322 322
intro 439
intro 440
mp 293 438 441
intro 442
dne 443
mp 291 325 444
intro 445
mp 316 322 322
intro 447
intro 448
mp 318 322 449
intro 450
dne 451
mp 316 446 452
intro 453
mp 287 322 322
intro 455
intro 456
mp 318 322 457
intro 458
dne 459
mp 287 454 460
intro 461
mp 319 462 322
intro 463
mp 321 322 464
imp 345 352
imp 356 466
imp 341 467
imp 392 384
imp 388 469
imp 377 470
all 471
imp 280 422
imp 426 473
imp 415 474
all 475
all 476
spec 310 101 322
spec 477 20 478
spec 472 8 479
spec 468 0 480
mp 276 481 322
= 101 0
= 116 0
imp 484 356
spec 99 101 322
spec 485 0 486
= 0 8
refl 0
law 489
subst 488 0 101 322 490
mp 483 487 491
mp 291 482 492
subst 345 101 0 491 322
mp 280 493 494
mp 287 322 495
spec 99 0 322
spec 98 101 497
mp 312 498 322
mp 316 496 499
intro 500
intro 501
mp 320 465 502
intro 503
intro 504
intro 505
gen 506
gen 507
gen 508
gen 509
intro 510
= 20 326
imp 512 83
imp 345 513
imp 514 83
imp 515 83
all 516
imp 517 83
spec 516 0 322
s 367
+ 520 0
+ 225 101
= 521 522
imp 523 83
all 524
imp 525 83
+ 224 20
s 527
+ 528 0
= 529 405
imp 530 83
all 531
imp 532 83
imp 533 171
+ 399 20
s 535
+ 536 0
+ 399 8
= 537 538
imp 539 83
all 540
imp 541 83
imp 542 171
all 543
spec 303 116 322
spec 544 0 545
spec 534 20 546
= 529 8
imp 548 83
all 549
imp 550 83
= 0 522
refl 122
law 553
subst 552 122 101 322 554
= 0 367
refl 117
law 557
subst 556 117 8 322 558
subst 392 8 117 559 322
subst 551 101 122 555 560
mp 526 547 561
mp 280 322 562
mp 281 563 559
intro 564
mp 284 519 565
intro 566
mp 518 322 567
intro 568
gen 569
mp 290 322 570
intro 571
dne 572
intro 573
imp 330 118
imp 336 150
imp 576 83
imp 575 577
imp 578 83
imp 579 575
= 28 225
imp 581 83
all 582
imp 583 83
imp 584 313
= 326 20
imp 586 83
all 587
imp 588 83
imp 589 150
imp 590 83
imp 585 591
imp 592 83
imp 593 585
all 594
spec 191 20 322
spec 595 101 596
spec 580 8 597
mp 276 598 322
s 116
+ 600 0
= 601 101
imp 602 83
all 603
imp 604 83
= 117 600
imp 606 83
all 607
imp 608 83
s 225
= 326 610
imp 611 83
all 612
imp 613 83
+ 610 0
= 615 8
imp 616 83
all 617
imp 618 83
imp 619 356
imp 614 620
= 362 20
imp 622 83
all 623
imp 624 83
imp 97 388
imp 625 626
all 627
s 101
spec 114 101 322
spec 628 629 630
spec 621 20 631
spec 91 101 322
mp 609 632 633
= 601 9
imp 635 83
all 636
imp 637 83
= 615 135
imp 639 83
all 640
imp 641 83
imp 171 619
imp 642 643
s 224
+ 645 0
= 646 20
imp 647 83
all 648
imp 649 83
= 646 8
imp 651 83
all 652
imp 653 83
imp 97 654
imp 650 655
all 656
spec 114 629 322
spec 657 152 658
spec 644 20 659
= 615 9
imp 661 83
all 662
imp 663 83
imp 356 664
spec 142 101 322
spec 665 0 666
mp 291 667 322
mp 638 660 668
mp 280 669 322
mp 605 634 670
mp 121 599 671
mp 266 574 672
intro 673
intro 674
intro 675
gen 676
gen 677
gen 678
gen 679
mp 311 511 680
intro 681
imp 163 83
spec 198 0 322
spec 197 8 684
+ 124 20
s 686
+ 687 0
= 688 686
imp 689 83
all 690
imp 691 83
spec 148 29 322
+ 252 8
+ 694 0
= 695 686
imp 696 83
all 697
imp 698 83
= 688 694
imp 700 83
all 701
imp 702 83
+ 122 101
s 704
+ 705 0
s 228
+ 707 20
= 706 708
imp 709 83
all 710
imp 711 83
+ 708 0
= 713 8
imp 714 83
all 715
imp 716 83
= 706 8
imp 718 83
all 719
imp 720 83
imp 717 721
imp 712 722
+ 522 116
s 724
+ 725 0
= 726 20
imp 727 83
all 728
imp 729 83
= 726 8
imp 731 83
all 732
imp 733 83
imp 97 734
imp 730 735
all 736
s 21
+ 738 0
s 29
spec 114 740 322
spec 737 739 741
spec 723 29 742
+ 740 1
= 744 739
spec 701 1 322
+ 687 1
= 747 0
* 54 8
* 54 20
+ 750 54
+ 749 751
+ 55 752
= 0 694
= 694 0
+ 51 752
* 1 8
+ 217 1
+ 757 758
+ 55 759
+ 756 760
+ 752 759
= 762 752
+ 1 54
= 764 54
* 54 101
+ 766 54
+ 750 767
* 1 101
+ 769 1
+ 217 770
+ 768 771
= 772 768
+ 51 768
+ 55 771
+ 774 775
+ 55 768
= 776 777
imp 773 778
imp 765 779
* 54 116
+ 781 54
+ 766 782
* 1 116
+ 784 1
+ 769 785
+ 783 786
= 787 8
+ 51 783
+ 55 786
+ 789 790
+ 55 8
= 791 792
imp 788 793
imp 765 794
all 795
= 764 20
* 54 225
+ 798 54
+ 781 799
* 1 225
+ 801 1
+ 784 802
+ 800 803
= 804 8
+ 51 800
+ 55 803
+ 806 807
= 808 235
imp 805 809
imp 797 810
all 811
all 812
* 54 224
+ 814 54
+ 798 815
+ 816 101
= 817 8
+ 51 816
+ 55 101
+ 819 820
= 821 235
imp 818 822
imp 797 823
all 824
all 825
all 826
+ 51 116
+ 828 820
= 829 235
imp 229 830
imp 797 831
all 832
all 833
all 834
all 835
+ 1 225
= 837 20
+ 828 233
= 839 235
imp 229 840
imp 838 841
all 842
all 843
all 844
all 845
all 846
spec 244 1 322
spec 847 54 848
spec 836 752 849
spec 827 759 850
spec 813 54 851
spec 796 752 852
spec 780 0 853
spec 6 54 322
mp 765 854 855
+ 751 758
= 857 751
+ 54 1
= 859 54
+ 767 770
= 861 767
+ 55 767
+ 51 770
+ 863 864
= 865 863
imp 862 866
imp 860 867
+ 782 785
= 869 8
+ 55 782
+ 51 785
+ 871 872
= 873 792
imp 870 874
imp 860 875
all 876
= 859 20
+ 799 802
= 879 8
+ 55 799
+ 51 802
+ 881 882
= 883 235
imp 880 884
imp 878 885
all 886
all 887
+ 815 101
= 889 8
+ 55 815
+ 51 101
+ 891 892
= 893 235
imp 890 894
imp 878 895
all 896
all 897
all 898
+ 55 116
+ 900 892
= 901 235
imp 229 902
imp 878 903
all 904
all 905
all 906
all 907
+ 54 225
= 909 20
+ 900 233
= 911 235
imp 229 912
imp 910 913
all 914
all 915
all 916
all 917
all 918
spec 244 54 322
spec 919 1 920
spec 908 751 921
spec 899 758 922
spec 888 54 923
spec 877 751 924
spec 868 8 925
spec 3 54 322
mp 860 926 927
+ 55 54
+ 51 1
+ 929 930
= 931 929
imp 860 932
imp 860 933
= 859 8
= 931 792
imp 935 936
imp 860 937
all 938
= 931 235
imp 935 940
imp 878 941
all 942
all 943
+ 54 101
= 945 8
+ 929 892
= 947 235
imp 946 948
imp 878 949
all 950
all 951
all 952
spec 908 54 921
spec 953 1 954
spec 944 54 955
spec 939 54 956
spec 934 20 957
mp 860 958 927
mp 860 959 927
mp 858 928 960
mp 763 856 961
= 0 760
= 738 756
+ 757 768
= 252 965
+ 965 0
= 694 967
imp 93 968
imp 966 969
= 707 8
= 708 11
imp 205 972
imp 971 973
all 974
+ 225 116
s 976
= 977 8
+ 977 20
= 979 11
imp 205 980
imp 978 981
all 982
all 983
spec 212 738 322
spec 984 0 985
spec 975 756 986
spec 970 760 987
= 252 0
+ 54 21
+ 54 206
= 991 0
+ 217 54
+ 757 993
+ 51 994
+ 750 1
+ 749 996
+ 51 997
+ 995 998
+ 994 997
= 1000 752
+ 1 1
= 1002 1
+ 769 54
+ 217 1004
+ 766 1
+ 750 1006
+ 1005 1007
= 1008 768
+ 51 1005
+ 51 1007
+ 1010 1011
= 1012 774
imp 1009 1013
imp 1003 1014
+ 784 54
+ 769 1016
+ 781 1
+ 766 1018
+ 1017 1019
= 1020 8
+ 51 1017
+ 51 1019
+ 1022 1023
+ 51 8
= 1024 1025
imp 1021 1026
imp 1003 1027
all 1028
= 1002 20
+ 801 54
+ 784 1031
+ 798 1
+ 781 1033
+ 1032 1034
= 1035 8
+ 51 1032
+ 51 1034
+ 1037 1038
= 1039 235
imp 1036 1040
imp 1030 1041
all 1042
all 1043
* 1 224
+ 1045 54
+ 801 1046
+ 1047 101
= 1048 8
+ 51 1047
+ 1050 892
= 1051 235
imp 1049 1052
imp 1030 1053
all 1054
all 1055
all 1056
+ 828 892
= 1058 235
imp 229 1059
imp 1030 1060
all 1061
all 1062
all 1063
all 1064
spec 847 1 848
spec 1065 994 1066
spec 1057 997 1067
spec 1044 1 1068
spec 1029 752 1069
spec 1015 0 1070
spec 3 1 322
mp 1003 1071 1072
+ 993 996
= 1074 751
+ 1004 1006
= 1076 767
+ 51 1004
+ 55 1006
+ 1078 1079
= 1080 863
imp 1077 1081
imp 765 1082
+ 1016 1018
= 1084 8
+ 51 1016
+ 55 1018
+ 1086 1087
= 1088 792
imp 1085 1089
imp 765 1090
all 1091
+ 1031 1033
= 1093 8
+ 51 1031
+ 55 1033
+ 1095 1096
= 1097 235
imp 1094 1098
imp 797 1099
all 1100
all 1101
+ 1046 101
= 1103 8
+ 51 1046
+ 1105 820
= 1106 235
imp 1104 1107
imp 797 1108
all 1109
all 1110
all 1111
spec 836 993 849
spec 1112 996 1113
spec 1102 54 1114
spec 1092 751 1115
spec 1083 8 1116
mp 765 1117 855
+ 51 54
+ 55 1
+ 1119 1120
= 1121 929
imp 860 1122
imp 765 1123
= 1121 792
imp 935 1125
imp 765 1126
all 1127
= 1121 235
imp 935 1129
imp 797 1130
all 1131
all 1132
+ 1119 820
= 1134 235
imp 946 1135
imp 797 1136
all 1137
all 1138
all 1139
spec 836 54 849
spec 1140 1 1141
spec 1133 54 1142
spec 1128 54 1143
spec 1124 20 1144
mp 765 1145 855
mp 860 1146 927
mp 1075 1118 1147
mp 1001 1073 1148
= 21 998
= 54 995
+ 757 1005
= 54 1152
= 206 0
+ 1152 0
= 991 1155
imp 1154 1156
imp 1153 1157
= 54 8
= 228 0
+ 54 228
= 1161 11
imp 1160 1162
imp 1159 1163
all 1164
+ 54 20
= 1166 11
imp 205 1167
imp 1159 1168
all 1169
all 1170
spec 212 54 322
spec 1171 21 1172
spec 1165 995 1173
spec 1158 998 1174
= 54 994
= 54 0
+ 757 0
= 54 1178
imp 1177 1179
spec 222 0 322
spec 221 54 1181
spec 1180 994 1182
= 54 993
= 54 218
imp 1177 1185
+ 769 0
= 8 1187
imp 93 1188
all 1189
spec 222 8 322
spec 1190 54 1191
spec 1186 993 1192
= 54 54
= 54 1187
imp 1177 1195
+ 784 0
= 8 1197
imp 93 1198
all 1199
spec 222 20 322
spec 1200 54 1201
spec 1196 54 1202
refl 54
law 1204
mp 1194 1203 1205
mp 1184 1193 1206
mp 1176 1183 1207
mp 1151 1175 1208
+ 757 996
+ 51 1210
+ 749 758
+ 51 1212
+ 1211 1213
+ 1210 1212
= 1215 997
+ 217 1006
+ 750 770
+ 1217 1218
= 1219 1007
+ 51 1217
+ 51 1218
+ 1221 1222
= 1223 1011
imp 1220 1224
imp 1003 1225
+ 769 1018
+ 766 785
+ 1227 1228
= 1229 8
+ 51 1227
+ 51 1228
+ 1231 1232
= 1233 1025
imp 1230 1234
imp 1003 1235
all 1236
+ 784 1033
+ 781 802
+ 1238 1239
= 1240 8
+ 51 1238
+ 51 1239
+ 1242 1243
= 1244 235
imp 1241 1245
imp 1030 1246
all 1247
all 1248
+ 814 1
+ 801 1250
+ 1251 101
= 1252 8
+ 51 1251
+ 1254 892
= 1255 235
imp 1253 1256
imp 1030 1257
all 1258
all 1259
all 1260
spec 1065 1210 1066
spec 1261 1212 1262
spec 1249 1 1263
spec 1237 997 1264
spec 1226 0 1265
mp 1003 1266 1072
+ 996 758
= 1268 996
+ 1006 770
= 1270 1006
+ 51 1006
+ 55 770
+ 1272 1273
= 1274 1079
imp 1271 1275
imp 765 1276
+ 1018 785
= 1278 8
+ 51 1018
+ 55 785
+ 1280 1281
= 1282 792
imp 1279 1283
imp 765 1284
all 1285
+ 1033 802
= 1287 8
+ 51 1033
+ 55 802
+ 1289 1290
= 1291 235
imp 1288 1292
imp 797 1293
all 1294
all 1295
+ 1250 101
= 1297 8
+ 51 1250
+ 1299 820
= 1300 235
imp 1298 1301
imp 797 1302
all 1303
all 1304
all 1305
spec 836 996 849
spec 1306 758 1307
spec 1296 54 1308
spec 1286 996 1309
spec 1277 8 1310
mp 765 1311 855
+ 1120 930
= 1313 1120
imp 1003 1314
imp 860 1315
= 1002 8
= 1313 792
imp 1317 1318
imp 860 1319
all 1320
= 1313 235
imp 1317 1322
imp 878 1323
all 1324
all 1325
+ 1 101
= 1327 8
+ 1120 892
= 1329 235
imp 1328 1330
imp 878 1331
all 1332
all 1333
all 1334
spec 908 1 921
spec 1335 1 1336
spec 1326 54 1337
spec 1321 1 1338
spec 1316 20 1339
mp 860 1340 927
mp 1003 1341 1072
mp 1269 1312 1342
mp 1216 1267 1343
= 8 1213
= 20 1211
+ 757 1217
= 101 1347
+ 1347 0
= 206 1349
imp 205 1350
imp 1348 1351
= 116 8
= 228 11
imp 483 1354
imp 1353 1355
all 1356
= 225 8
+ 225 20
= 1359 11
imp 205 1360
imp 1358 1361
all 1362
all 1363
spec 212 20 322
spec 1364 8 1365
spec 1357 1211 1366
spec 1352 1213 1367
= 0 1347
= 1347 0
+ 1 20
spec 6 20 322
+ 1 1210
+ 1 1217
= 1374 5
= 1217 0
+ 1 996
+ 1 1006
= 1378 5
= 1006 0
+ 20 1
add0 20
law 1382
= 1006 2
spec 56 20 322
refl 996
law 1386
subst 1384 750 20 1385 1387
subst 1380 1381 20 1383 1388
refl 1377
law 1390
subst 1379 996 20 1389 1391
+ 0 1006
= 1217 1393
spec 52 8 322
refl 1210
law 1396
subst 1394 757 1 1395 1397
subst 1376 1377 1371 1392 1398
subst 1376 1371 20 1372 1399
refl 1373
law 1401
subst 1375 1210 20 1400 1402
+ 0 1217
= 1347 1404
spec 52 0 322
refl 1211
law 1407
subst 1405 51 1 1406 1408
subst 1370 1373 1371 1403 1409
subst 1370 1371 20 1372 1410
subst 1369 1211 20 1411 1408
mp 1346 1368 1412
+ 757 1218
= 0 1414
= 1414 0
+ 1 8
spec 6 8 322
+ 1 1212
+ 1 1218
= 1420 5
= 1218 0
+ 8 1
add0 8
law 1424
+ 8 758
+ 20 770
= 1427 28
= 770 0
add0 1
law 1430
= 770 2
spec 52 20 322
refl 758
law 1434
subst 1432 217 1 1433 1435
subst 1429 1002 1 1431 1436
refl 1426
law 1438
subst 1428 758 1 1437 1439
+ 0 770
= 1218 1441
spec 56 8 322
refl 1212
law 1444
subst 1442 749 8 1443 1445
subst 1422 1426 1423 1440 1446
subst 1422 1423 8 1425 1447
refl 1419
law 1449
subst 1421 1212 8 1448 1450
+ 0 1218
= 1414 1452
refl 1213
law 1454
subst 1453 51 1 1406 1455
subst 1416 1419 1417 1451 1456
subst 1416 1417 8 1418 1457
subst 1415 1213 8 1458 1455
mp 1345 1413 1459
subst 1154 1214 998 1344 1460
mp 1150 1209 1461
subst 992 999 756 1149 1462
spec 215 21 322
subst 989 990 756 1463 1464
mp 964 988 1465
+ 749 771
= 0 1467
= 1467 0
add0 0
law 1470
+ 0 759
+ 8 771
= 1473 11
= 771 0
+ 1 758
+ 1 770
= 1477 5
refl 1476
law 1479
subst 1478 758 1 1437 1480
= 771 1441
refl 759
law 1483
subst 1482 757 1 1395 1484
subst 1475 1476 1002 1481 1485
subst 1475 1002 1 1431 1486
refl 1472
law 1488
subst 1474 759 1 1487 1489
+ 0 771
= 1467 1491
spec 56 0 322
refl 760
law 1494
subst 1492 55 0 1493 1495
subst 1469 1472 2 1490 1496
subst 1469 2 0 1471 1497
subst 1468 760 0 1498 1495
mp 963 1466 1499
subst 755 761 753 962 1500
refl 739
law 1502
subst 754 739 753 1501 1503
+ 51 759
+ 753 1505
+ 51 771
+ 777 1507
= 1508 777
imp 773 1509
imp 860 1510
+ 55 783
+ 51 786
+ 1512 1513
= 1514 792
imp 788 1515
imp 860 1516
all 1517
+ 55 800
+ 51 803
+ 1519 1520
= 1521 235
imp 805 1522
imp 878 1523
all 1524
all 1525
+ 55 816
+ 1527 892
= 1528 235
imp 818 1529
imp 878 1530
all 1531
all 1532
all 1533
spec 908 752 921
spec 1534 759 1535
spec 1526 54 1536
spec 1518 752 1537
spec 1511 0 1538
mp 860 1539 927
mp 763 1540 961
= 1 1505
= 740 753
+ 749 768
= 687 1544
= 1 0
+ 1544 0
= 747 1547
imp 1546 1548
imp 1545 1549
= 705 8
+ 705 1
= 1552 11
imp 1546 1553
imp 1551 1554
all 1555
= 725 8
+ 725 20
= 1558 11
imp 205 1559
imp 1557 1560
all 1561
all 1562
spec 212 740 322
spec 1563 1 1564
spec 1556 753 1565
spec 1550 1505 1566
= 687 0
+ 54 29
+ 54 686
= 1570 0
+ 55 997
+ 995 1572
+ 55 1007
+ 1010 1574
= 1575 777
imp 1009 1576
imp 765 1577
+ 55 1019
+ 1022 1579
= 1580 792
imp 1021 1581
imp 765 1582
all 1583
+ 55 1034
+ 1037 1585
= 1586 235
imp 1036 1587
imp 797 1588
all 1589
all 1590
+ 1050 820
= 1592 235
imp 1049 1593
imp 797 1594
all 1595
all 1596
all 1597
spec 836 994 849
spec 1598 997 1599
spec 1591 54 1600
spec 1584 752 1601
spec 1578 0 1602
mp 765 1603 855
mp 1001 1604 1148
= 29 1572
= 686 0
= 1570 1155
imp 1607 1608
imp 1153 1609
= 704 0
+ 54 704
= 1612 11
imp 1611 1613
imp 1159 1614
all 1615
spec 1171 29 1172
spec 1616 995 1617
spec 1610 1572 1618
mp 1151 1619 1208
+ 55 1210
+ 1621 1213
+ 55 1217
+ 1623 1222
= 1624 1574
imp 1220 1625
imp 860 1626
+ 55 1227
+ 1628 1232
= 1629 792
imp 1230 1630
imp 860 1631
all 1632
+ 55 1238
+ 1634 1243
= 1635 235
imp 1241 1636
imp 878 1637
all 1638
all 1639
+ 55 1251
+ 1641 892
= 1642 235
imp 1253 1643
imp 878 1644
all 1645
all 1646
all 1647
spec 908 1210 921
spec 1648 1212 1649
spec 1640 54 1650
spec 1633 997 1651
spec 1627 0 1652
mp 860 1653 927
mp 1216 1654 1343
= 28 1621
+ 749 1217
= 124 1657
+ 1657 0
= 686 1659
imp 205 1660
imp 1658 1661
= 122 8
= 704 11
imp 483 1664
imp 1663 1665
all 1666
= 522 8
+ 522 20
= 1669 11
imp 205 1670
imp 1668 1671
all 1672
all 1673
spec 212 28 322
spec 1674 8 1675
spec 1667 1621 1676
spec 1662 1213 1677
= 124 0
+ 1211 760
+ 1210 759
= 1681 1210
+ 1217 771
= 1683 1217
+ 1221 775
= 1685 1623
imp 1684 1686
imp 765 1687
+ 1227 786
= 1689 8
+ 1231 790
= 1691 792
imp 1690 1692
imp 765 1693
all 1694
+ 1238 803
= 1696 8
+ 1242 807
= 1698 235
imp 1697 1699
imp 797 1700
all 1701
all 1702
+ 1254 820
= 1704 235
imp 1253 1705
imp 797 1706
all 1707
all 1708
all 1709
spec 836 1210 849
spec 1710 759 1711
spec 1703 54 1712
spec 1695 1210 1713
spec 1688 0 1714
mp 765 1715 855
+ 1272 864
= 1717 1272
imp 1271 1718
imp 1003 1719
+ 1280 872
= 1721 1025
imp 1279 1722
imp 1003 1723
all 1724
+ 1289 882
= 1726 235
imp 1288 1727
imp 1030 1728
all 1729
all 1730
+ 1299 892
= 1732 235
imp 1298 1733
imp 1030 1734
all 1735
all 1736
all 1737
spec 1065 996 1066
spec 1738 758 1739
spec 1731 1 1740
spec 1725 996 1741
spec 1720 8 1742
mp 1003 1743 1072
mp 1269 1744 1342
mp 1682 1716 1745
= 124 1349
imp 93 1747
imp 1348 1748
= 122 11
imp 205 1750
imp 1353 1751
all 1752
spec 1364 0 1365
spec 1753 1211 1754
spec 1749 760 1755
mp 1346 1756 1412
mp 963 1757 1499
subst 1679 1680 1621 1746 1758
mp 1656 1678 1759
mp 1345 1760 1459
subst 1607 1622 1572 1655 1761
mp 1606 1620 1762
subst 1571 1573 753 1605 1763
spec 215 29 322
subst 1568 1569 753 1764 1765
mp 1543 1567 1766
= 1 759
= 1 1178
imp 1546 1769
spec 221 1 1181
spec 1770 759 1771
= 1 758
= 1 218
imp 1546 1774
spec 1190 1 1191
spec 1775 758 1776
= 1 1
= 1 1187
imp 1546 1779
spec 1200 1 1201
spec 1780 1 1781
refl 1
law 1783
mp 1778 1782 1784
mp 1773 1777 1785
mp 1768 1772 1786
mp 1542 1767 1787
subst 748 1506 753 1541 1788
subst 748 753 739 1504 1789
mp 745 746 1790
intro 1791
mp 703 743 1792
+ 707 0
= 1794 122
imp 1795 83
all 1796
imp 1797 83
+ 122 8
= 713 1799
imp 1800 83
all 1801
imp 1802 83
imp 97 1803
imp 1798 1804
+ 977 0
= 1806 522
imp 1807 83
all 1808
imp 1809 83
+ 979 0
+ 522 8
= 1811 1812
imp 1813 83
all 1814
imp 1815 83
imp 97 1816
imp 1810 1817
all 1818
s 226
+ 1820 0
= 1821 101
imp 1822 83
all 1823
imp 1824 83
+ 1820 20
+ 1826 0
= 1827 124
imp 1828 83
all 1829
imp 1830 83
imp 97 1831
imp 1825 1832
all 1833
all 1834
spec 133 738 322
spec 1835 28 1836
spec 1819 0 1837
spec 1805 8 1838
mp 257 1839 322
mp 163 1840 322
mp 699 1793 1841
mp 692 693 1842
intro 1843
mp 683 685 1844
intro 1845
gen 1846
gen 1847
gen 1848
mp 304 682 1849
intro 1850
= 136 116
imp 1852 83
all 1853
imp 1854 83
imp 1855 83
imp 589 1856
imp 1857 83
imp 336 83
= 0 20
refl 8
law 1861
subst 1860 8 117 322 1862
= 362 405
imp 1864 83
all 1865
imp 1866 83
spec 250 116 322
spec 1867 0 1868
subst 388 117 8 1863 1869
mp 589 322 1870
+ 629 0
= 1872 8
imp 1873 83
all 1874
imp 1875 83
+ 224 116
= 10 1877
imp 1878 83
all 1879
imp 1880 83
imp 171 533
imp 171 542
all 1883
spec 260 116 322
spec 1884 0 1885
spec 1882 20 1886
mp 280 1887 322
subst 1881 117 8 1863 1888
subst 1876 122 101 322 1889
mp 1855 1871 1890
intro 1891
intro 1892
imp 366 327
imp 373 150
imp 1895 83
imp 1894 1896
imp 1897 83
imp 1898 1894
= 28 224
imp 1900 83
all 1901
imp 1902 83
= 11 225
imp 1903 1904
imp 625 150
imp 1906 83
imp 1905 1907
imp 1908 83
imp 1909 1905
all 1910
spec 191 101 322
spec 1911 116 1912
spec 1899 20 1913
mp 341 1914 322
= 615 116
imp 1916 83
all 1917
imp 1918 83
= 362 645
imp 1920 83
all 1921
imp 1922 83
imp 654 388
imp 1923 1924
= 400 20
imp 1926 83
all 1927
imp 1928 83
imp 97 426
imp 1929 1930
all 1931
spec 114 116 322
spec 1932 600 1933
spec 1925 101 1934
spec 91 116 322
mp 614 1935 1936
imp 356 83
imp 1938 392
spec 198 101 322
spec 1939 116 1940
mp 1859 1941 322
mp 1919 1937 1942
mp 330 1915 1943
mp 331 1893 1944
mp 1858 322 1945
intro 1946
spec 148 0 322
= 10 1
imp 1949 83
all 1950
imp 1951 83
= 136 1
imp 1953 83
all 1954
imp 1955 83
imp 86 171
imp 1956 1957
= 1872 20
imp 1959 83
all 1960
imp 1961 83
imp 97 1876
imp 1962 1963
all 1964
spec 114 152 322
spec 1965 1 1966
spec 1958 0 1967
imp 1898 1895
imp 1909 1906
all 1970
spec 264 101 322
spec 1971 116 1972
spec 1969 20 1973
mp 341 1974 322
mp 336 1975 322
subst 171 20 1 1976 322
mp 1952 1968 1977
spec 86 0 322
mp 86 1978 1979
mp 147 1948 1980
intro 1981
dne 1982
mp 1858 322 1983
intro 1984
mp 1859 1947 1985
intro 1986
dne 1987
intro 1988
mp 281 322 322
intro 1990
intro 1991
mp 283 322 1992
intro 1993
dne 1994
mp 281 1989 1995
intro 1996
mp 280 322 322
intro 1998
intro 1999
mp 283 322 2000
intro 2001
dne 2002
mp 280 1997 2003
mp 1858 322 2004
intro 2005
gen 2006
mp 286 322 2007
intro 2008
dne 2009
intro 2010
intro 2011
gen 2012
gen 2013
gen 2014
gen 2015
mp 300 1851 2016
intro 2017
mp 185 322 322
intro 2019
intro 2020
mp 187 322 2021
intro 2022
dne 2023
mp 106 2024 322
intro 2025
intro 2026
gen 2027
gen 2028
gen 2029
mp 265 2018 2030
intro 2031
+ 124 0
= 2033 206
imp 2034 83
all 2035
imp 2036 83
imp 2037 83
= 123 8
imp 2039 83
all 2040
imp 2041 83
imp 2042 83
= 10 122
imp 2044 83
all 2045
imp 2046 83
imp 2043 2047
spec 198 28 322
spec 2048 21 2049
+ 8 206
s 2051
+ 2052 0
= 2053 2051
imp 2054 83
all 2055
imp 2056 83
+ 0 21
spec 148 2058 322
+ 135 124
+ 2060 0
= 2061 2051
imp 2062 83
all 2063
imp 2064 83
= 2053 2060
imp 2066 83
all 2067
imp 2068 83
+ 20 228
s 2070
+ 2071 0
+ 629 122
= 2072 2073
imp 2074 83
all 2075
imp 2076 83
+ 2073 0
= 2078 8
imp 2079 83
all 2080
imp 2081 83
= 2072 8
imp 2083 83
all 2084
imp 2085 83
imp 2082 2086
imp 2077 2087
+ 101 976
s 2089
+ 2090 0
= 2091 20
imp 2092 83
all 2093
imp 2094 83
= 2091 8
imp 2096 83
all 2097
imp 2098 83
imp 97 2099
imp 2095 2100
all 2101
+ 9 28
s 2058
spec 114 2104 322
spec 2102 2103 2105
spec 2088 2058 2106
+ 2104 1
= 2108 2103
spec 2067 1 322
+ 2052 1
= 2111 0
= 0 2060
= 2060 0
+ 749 993
+ 51 2115
+ 2116 1621
+ 2115 1210
= 2118 752
+ 750 1004
+ 2120 1217
= 2121 768
+ 51 2120
+ 2123 1623
= 2124 777
imp 2122 2125
imp 765 2126
+ 766 1016
+ 2128 1227
= 2129 8
+ 51 2128
+ 2131 1628
= 2132 792
imp 2130 2133
imp 765 2134
all 2135
+ 781 1031
+ 2137 1238
= 2138 8
+ 51 2137
+ 2140 1634
= 2141 235
imp 2139 2142
imp 797 2143
all 2144
all 2145
+ 798 1046
+ 2147 101
= 2148 8
+ 51 2147
+ 2150 820
= 2151 235
imp 2149 2152
imp 797 2153
all 2154
all 2155
all 2156
spec 836 2115 849
spec 2157 1210 2158
spec 2146 54 2159
spec 2136 752 2160
spec 2127 0 2161
mp 765 2162 855
+ 55 1004
+ 2164 1272
= 2165 863
imp 1077 2166
imp 860 2167
+ 55 1016
+ 2169 1280
= 2170 792
imp 1085 2171
imp 860 2172
all 2173
+ 55 1031
+ 2175 1289
= 2176 235
imp 1094 2177
imp 878 2178
all 2179
all 2180
+ 55 1046
+ 2182 892
= 2183 235
imp 1104 2184
imp 878 2185
all 2186
all 2187
all 2188
spec 908 993 921
spec 2189 996 2190
spec 2181 54 2191
spec 2174 751 2192
spec 2168 8 2193
mp 860 2194 927
mp 1075 2195 1147
mp 2119 2163 2196
= 9 2116
+ 757 2120
= 135 2199
+ 2199 0
= 2060 2201
imp 1679 2202
imp 2200 2203
= 629 8
= 122 0
= 2073 11
imp 2206 2207
imp 2205 2208
all 2209
= 600 8
+ 600 20
= 2212 11
imp 205 2213
imp 2211 2214
all 2215
all 2216
spec 212 9 322
spec 2217 28 2218
spec 2210 2116 2219
spec 2204 1621 2220
= 135 0
+ 54 8
= 1166 0
+ 995 1213
+ 994 1212
= 2226 2115
+ 1005 1218
= 2228 2120
+ 1010 1222
= 2230 2123
imp 2229 2231
imp 1003 2232
+ 1017 1228
= 2234 8
+ 1022 1232
= 2236 1025
imp 2235 2237
imp 1003 2238
all 2239
+ 1032 1239
= 2241 8
+ 1037 1243
= 2243 235
imp 2242 2244
imp 1030 2245
all 2246
all 2247
spec 1057 1212 1067
spec 2248 1 2249
spec 2240 2115 2250
spec 2233 0 2251
mp 1003 2252 1072
+ 993 758
= 2254 993
+ 1004 770
= 2256 1004
+ 1078 1273
= 2258 2164
imp 2257 2259
imp 765 2260
+ 1016 785
= 2262 8
+ 1086 1281
= 2264 792
imp 2263 2265
imp 765 2266
all 2267
+ 1031 802
= 2269 8
+ 1095 1290
= 2271 235
imp 2270 2272
imp 797 2273
all 2274
all 2275
spec 1112 758 1113
spec 2276 54 2277
spec 2268 993 2278
spec 2261 8 2279
mp 765 2280 855
+ 1119 930
= 2282 1119
imp 860 2283
imp 1003 2284
= 2282 1025
imp 935 2286
imp 1003 2287
all 2288
= 2282 235
imp 935 2290
imp 1030 2291
all 2292
all 2293
+ 1119 892
= 2295 235
imp 946 2296
imp 1030 2297
all 2298
all 2299
all 2300
spec 1065 54 1066
spec 2301 1 2302
spec 2294 1 2303
spec 2289 54 2304
spec 2285 20 2305
mp 1003 2306 1072
mp 860 2307 927
mp 2255 2281 2308
mp 2227 2253 2309
= 1166 1155
imp 205 2311
imp 1153 2312
= 945 11
imp 483 2314
imp 1159 2315
all 2316
spec 1171 8 1172
spec 2317 995 2318
spec 2313 1213 2319
mp 1151 2320 1208
mp 1345 2321 1459
subst 2224 2225 2116 2310 2322
spec 215 8 322
subst 2222 2223 2116 2323 2324
mp 2198 2221 2325
mp 1656 2326 1759
subst 2114 2117 753 2197 2327
refl 2103
law 2329
subst 2113 2103 753 2328 2330
= 2104 753
= 2052 1544
= 2111 1547
imp 1546 2334
imp 2333 2335
= 2071 8
+ 2071 1
= 2338 11
imp 1546 2339
imp 2337 2340
all 2341
= 2090 8
+ 2090 20
= 2344 11
imp 205 2345
imp 2343 2346
all 2347
all 2348
spec 212 2104 322
spec 2349 1 2350
spec 2342 753 2351
spec 2336 1505 2352
= 2052 0
+ 54 2058
+ 54 2051
= 2356 0
= 2058 1572
= 2051 0
= 2356 1155
imp 2359 2360
imp 1153 2361
= 2070 0
+ 54 2070
= 2364 11
imp 2363 2365
imp 1159 2366
all 2367
spec 1171 2058 1172
spec 2368 995 2369
spec 2362 1572 2370
mp 1151 2371 1208
+ 760 998
+ 759 997
= 2374 997
+ 771 1007
= 2376 1007
+ 775 1011
= 2378 1574
imp 2377 2379
imp 860 2380
+ 786 1019
= 2382 8
+ 790 1023
= 2384 792
imp 2383 2385
imp 860 2386
all 2387
+ 803 1034
= 2389 8
+ 807 1038
= 2391 235
imp 2390 2392
imp 878 2393
all 2394
all 2395
+ 1045 1
+ 801 2397
+ 2398 101
= 2399 8
+ 55 2398
+ 2401 892
= 2402 235
imp 2400 2403
imp 878 2404
all 2405
all 2406
all 2407
spec 908 759 921
spec 2408 997 2409
spec 2396 54 2410
spec 2388 997 2411
spec 2381 0 2412
mp 860 2413 927
+ 758 996
= 2415 996
+ 770 1006
= 2417 1006
+ 864 1079
= 2419 1079
imp 2418 2420
imp 765 2421
+ 785 1018
= 2423 8
+ 872 1087
= 2425 792
imp 2424 2426
imp 765 2427
all 2428
+ 802 1033
= 2430 8
+ 882 1096
= 2432 235
imp 2431 2433
imp 797 2434
all 2435
all 2436
+ 2397 101
= 2438 8
+ 51 2397
+ 2440 820
= 2441 235
imp 2439 2442
imp 797 2443
all 2444
all 2445
all 2446
spec 836 758 849
spec 2447 996 2448
spec 2437 54 2449
spec 2429 996 2450
spec 2422 8 2451
mp 765 2452 855
+ 930 1120
= 2454 1120
imp 1003 2455
imp 765 2456
= 2454 792
imp 1317 2458
imp 765 2459
all 2460
= 2454 235
imp 1317 2462
imp 797 2463
all 2464
all 2465
+ 930 820
= 2467 235
imp 1328 2468
imp 797 2469
all 2470
all 2471
all 2472
spec 836 1 849
spec 2473 1 2474
spec 2466 54 2475
spec 2461 1 2476
spec 2457 20 2477
mp 765 2478 855
mp 1003 2479 1072
mp 2416 2453 2480
mp 2375 2414 2481
= 8 1467
+ 1467 0
= 2051 2484
imp 1154 2485
imp 2483 2486
= 2070 11
imp 1160 2488
imp 40 2489
all 2490
spec 212 0 322
spec 211 21 2492
spec 2491 760 2493
spec 2487 998 2494
mp 963 2495 1499
mp 1150 2496 1461
subst 2359 2373 1572 2482 2497
mp 2358 2372 2498
subst 2357 1573 753 1605 2499
spec 215 2058 322
subst 2354 2355 753 2500 2501
mp 2332 2353 2502
mp 1542 2503 1787
subst 2112 1506 753 1541 2504
subst 2112 753 2103 2331 2505
mp 2109 2110 2506
intro 2507
mp 2069 2107 2508
= 2078 21
imp 2510 83
all 2511
imp 2512 83
imp 2042 2513
imp 1962 2514
+ 2212 0
= 2516 124
imp 2517 83
all 2518
imp 2519 83
imp 97 2520
imp 605 2521
all 2522
= 615 101
imp 2524 83
all 2525
imp 2526 83
+ 610 20
+ 2528 0
= 2529 124
imp 2530 83
all 2531
imp 2532 83
imp 97 2533
imp 2527 2534
all 2535
all 2536
spec 133 9 322
spec 2537 0 2538
spec 2523 28 2539
spec 2515 21 2540
mp 171 2541 322
mp 2037 2542 322
mp 2065 2509 2543
mp 2057 2059 2544
intro 2545
mp 2038 2050 2546
intro 2547
gen 2548
gen 2549
gen 2550
mp 261 2032 2551
intro 2552
= 739 20
imp 2554 83
all 2555
imp 2556 83
imp 2557 83
= 253 8
imp 2559 83
all 2560
imp 2561 83
imp 2562 83
= 11 206
imp 2564 83
all 2565
imp 2566 83
imp 2563 2567
spec 202 11 322
spec 2568 8 2569
= 136 20
imp 2571 83
all 2572
imp 2573 83
spec 148 8 322
= 136 738
imp 2576 83
all 2577
imp 2578 83
= 1872 252
imp 2580 83
all 2581
imp 2582 83
imp 2562 1876
imp 2583 2584
= 601 20
imp 2586 83
all 2587
imp 2588 83
= 601 8
imp 2590 83
all 2591
imp 2592 83
imp 97 2593
imp 2589 2594
all 2595
spec 114 9 322
spec 2596 12 2597
spec 2585 8 2598
spec 2577 0 322
+ 135 8
= 2601 0
+ 749 54
+ 55 2603
= 0 738
= 738 0
+ 54 11
= 990 0
+ 757 54
+ 51 2609
+ 749 1
+ 55 2611
+ 2610 2612
+ 2609 2611
= 2614 2603
+ 51 993
+ 55 996
+ 2616 2617
+ 55 751
= 2618 2619
imp 1075 2620
imp 765 2621
= 1076 8
= 1080 792
imp 2623 2624
imp 765 2625
all 2626
= 1088 235
imp 1085 2628
imp 797 2629
all 2630
all 2631
+ 1031 101
= 2633 8
+ 1095 820
= 2635 235
imp 2634 2636
imp 797 2637
all 2638
all 2639
all 2640
spec 836 2609 849
spec 2641 2611 2642
spec 2632 54 2643
spec 2627 2603 2644
spec 2622 0 2645
mp 765 2646 855
spec 1124 8 1144
mp 765 2648 855
mp 860 2649 927
mp 2615 2647 2650
= 11 2612
= 54 2610
= 21 0
+ 994 0
= 990 2655
imp 2654 2656
imp 1176 2657
= 991 11
imp 1154 2659
imp 1159 2660
all 2661
spec 1171 11 1172
spec 2662 2610 2663
spec 2658 2612 2664
= 54 2609
spec 1180 2609 1182
spec 1186 54 1192
mp 1194 2668 1205
mp 2666 2667 2669
mp 2653 2665 2670
+ 51 2611
+ 757 1
+ 55 2673
+ 2672 2674
+ 2611 2673
= 2676 2611
+ 51 996
+ 55 758
+ 2678 2679
= 2680 2617
imp 1269 2681
imp 765 2682
= 1270 8
= 1274 792
imp 2684 2685
imp 765 2686
all 2687
= 1282 235
imp 1279 2689
imp 797 2690
all 2691
all 2692
+ 1033 101
= 2694 8
+ 1289 820
= 2696 235
imp 2695 2697
imp 797 2698
all 2699
all 2700
all 2701
spec 836 2611 849
spec 2702 2673 2703
spec 2693 54 2704
spec 2688 2611 2705
spec 2683 0 2706
mp 765 2707 855
spec 1316 8 1339
mp 860 2709 927
mp 1003 2710 1072
mp 2677 2708 2711
= 0 2674
= 8 2672
= 20 1210
+ 1210 0
= 21 2716
imp 93 2717
imp 2715 2718
all 1753
spec 212 8 322
spec 2720 0 2721
spec 210 2672 2722
spec 2719 2674 2723
= 0 1210
= 1210 0
+ 1 2611
= 1377 5
= 996 0
= 996 2
refl 2611
law 2731
subst 2730 749 8 1443 2732
subst 2729 1423 8 1425 2733
refl 2727
law 2735
subst 2728 2611 8 2734 2736
+ 0 996
= 1210 2738
refl 2672
law 2740
subst 2739 51 1 1406 2741
subst 2726 2727 1417 2737 2742
subst 2726 1417 8 1418 2743
subst 2725 2672 8 2744 2741
mp 2714 2724 2745
= 0 1212
= 1212 0
+ 0 2673
= 1426 11
= 758 0
= 758 2
refl 2673
law 2753
subst 2752 757 1 1395 2754
subst 2751 1002 1 1431 2755
refl 2749
law 2757
subst 2750 2673 1 2756 2758
+ 0 758
= 1212 2760
refl 2674
law 2762
subst 2761 55 0 1493 2763
subst 2748 2749 2 2759 2764
subst 2748 2 0 1471 2765
subst 2747 2674 0 2766 2763
mp 2713 2746 2767
subst 2654 2675 2612 2712 2768
mp 2652 2671 2769
subst 2608 2613 2604 2651 2770
spec 215 11 322
subst 2606 2607 2604 2771 2772
refl 12
law 2774
subst 2605 12 2604 2773 2775
+ 51 2603
+ 2777 2674
+ 2603 2673
= 2779 2603
+ 51 751
+ 2781 2679
= 2782 2619
imp 858 2783
imp 765 2784
= 861 8
+ 51 767
+ 2787 1273
= 2788 792
imp 2786 2789
imp 765 2790
all 2791
+ 51 782
+ 2793 1281
= 2794 235
imp 870 2795
imp 797 2796
all 2797
all 2798
+ 799 101
= 2800 8
+ 51 799
+ 2802 820
= 2803 235
imp 2801 2804
imp 797 2805
all 2806
all 2807
all 2808
spec 836 2603 849
spec 2809 2673 2810
spec 2799 54 2811
spec 2792 2603 2812
spec 2785 0 2813
mp 765 2814 855
spec 934 8 957
mp 860 2816 927
mp 860 2817 927
mp 2780 2815 2818
= 9 2777
+ 757 751
= 135 2821
+ 2821 0
= 2601 2823
imp 93 2824
imp 2822 2825
+ 629 20
= 2827 11
imp 205 2828
imp 2205 2829
all 2830
spec 2217 0 2218
spec 2831 2777 2832
spec 2826 2674 2833
+ 2610 2672
+ 2616 2678
= 2836 2781
imp 1075 2837
imp 1003 2838
+ 1078 1272
= 2840 1025
imp 2623 2841
imp 1003 2842
all 2843
+ 1086 1280
= 2845 235
imp 1085 2846
imp 1030 2847
all 2848
all 2849
+ 1095 892
= 2851 235
imp 2634 2852
imp 1030 2853
all 2854
all 2855
all 2856
spec 1065 2609 1066
spec 2857 2611 2858
spec 2850 1 2859
spec 2844 2603 2860
spec 2839 0 2861
mp 1003 2862 1072
mp 2615 2863 2650
= 1166 2655
imp 205 2865
imp 1176 2866
spec 2317 2610 2318
spec 2867 2672 2868
mp 2653 2869 2670
mp 2714 2870 2745
subst 2224 2835 2777 2864 2871
subst 2222 2223 2777 2872 2324
mp 2820 2834 2873
mp 2713 2874 2767
subst 2602 2778 2604 2819 2875
subst 2602 2604 12 2776 2876
mp 13 2600 2877
intro 2878
mp 2579 2599 2879
mp 2557 2880 322
mp 2574 2575 2881
intro 2882
mp 2558 2570 2883
gen 2884
gen 2885
mp 251 2553 2886
intro 2887
* 399 8
+ 2889 225
* 224 8
+ 2891 116
+ 2890 2892
= 2893 0
* 226 0
+ 2895 228
+ 399 224
* 2897 8
+ 2898 976
= 2899 0
+ 70 228
* 101 8
+ 2902 976
+ 2902 0
= 2903 2904
refl 2901
law 2906
subst 2905 228 8 322 2907
+ 64 976
= 2899 2909
refl 2896
law 2911
subst 2910 226 20 322 2912
subst 2900 2901 235 2908 2913
* 0 225
* 0 224
+ 101 116
+ 2916 2917
+ 2915 2918
= 0 2899
+ 2915 2916
+ 2921 2917
* 8 224
* 8 399
+ 2923 2924
+ 2925 0
+ 2924 0
+ 2923 2927
= 2926 2928
* 20 399
+ 2930 8
+ 2931 0
+ 2930 11
= 2932 2933
all 2934
spec 26 2915 322
spec 2935 2916 2936
spec 2929 2917 2937
+ 2921 228
+ 2925 976
= 2940 2926
+ 0 225
= 326 2942
spec 18 116 322
spec 2943 101 2944
refl 2939
law 2946
subst 2941 228 2917 2945 2947
+ 0 976
= 2899 2949
= 2898 0
+ 225 224
* 2952 0
+ 224 399
* 2954 8
= 2955 0
+ 232 230
+ 2891 2889
= 2958 0
+ 2915 230
+ 2923 2889
+ 2923 0
= 2961 2962
* 399 0
* 0 399
= 2964 2965
spec 66 224 322
spec 2966 0 2967
refl 2960
law 2969
subst 2963 230 2916 2968 2970
+ 0 2889
= 2958 2972
= 230 2916
spec 66 225 322
spec 2974 0 2975
refl 2957
law 2977
subst 2973 232 2915 2976 2978
subst 2959 2960 2921 2971 2979
* 2954 0
+ 230 2964
= 2981 2982
* 538 0
+ 2964 59
= 2984 2985
all 2986
spec 80 225 322
spec 2987 224 2988
spec 2983 0 2989
subst 2956 2957 2921 2980 2990
= 2898 64
+ 0 399
= 400 2993
spec 18 224 322
spec 2994 225 2995
refl 2895
law 2997
subst 2992 226 2952 2996 2998
subst 2951 2953 2921 2991 2999
subst 2950 2895 2921 3000 2912
subst 2900 2939 2922 2948 3001
subst 2900 2922 2919 2938 3002
subst 2920 2896 2919 3003 2912
+ 2916 116
+ 2915 101
+ 3005 3006
+ 2924 225
+ 2923 116
+ 3008 3009
= 3010 0
+ 2915 2917
+ 2916 3012
+ 2924 2962
= 3014 2928
v n8
* 20 3016
+ 3017 11
+ 3017 0
+ 8 3019
= 3018 3020
all 3021
spec 37 2916 322
spec 3022 2915 3023
spec 3015 2917 3024
+ 116 3006
+ 2916 3026
+ 225 3009
+ 2924 3028
= 3029 2927
= 3028 0
+ 2915 228
+ 2923 976
= 3033 2962
refl 3032
law 3035
subst 3034 228 2917 2945 3036
+ 225 2962
+ 2923 326
= 3038 3039
+ 224 11
+ 8 362
= 3041 3042
all 3043
spec 37 116 322
spec 3044 2915 3045
spec 3040 101 3046
subst 3031 3032 3012 3037 3047
refl 3027
law 3049
subst 3030 3026 3012 3048 3050
+ 3008 0
+ 2924 326
= 3052 3053
+ 3017 8
+ 3055 0
= 3056 3018
all 3057
spec 26 2916 322
spec 3058 116 3059
spec 3054 3006 3060
subst 3011 3027 3013 3051 3061
subst 3011 3013 2919 3025 3062
+ 3005 233
+ 3008 2892
= 3065 3052
+ 0 116
= 2892 3067
refl 233
law 3069
subst 3068 232 2915 2976 3070
refl 3064
law 3072
subst 3066 233 3006 3071 3073
+ 0 2892
= 2893 3075
= 2890 2942
refl 231
law 3078
subst 3077 230 2916 2968 3079
refl 234
law 3081
subst 3076 231 3005 3080 3082
subst 2894 3064 3007 3074 3083
subst 2894 3007 2919 3063 3084
subst 2894 2919 2896 3004 3085
subst 2894 2896 235 2914 3086
intro 3087
intro 3088
gen 3089
gen 3090
gen 3091
gen 3092
gen 3093
gen 3094
gen 3095
mp 245 2888 3096
intro 3097
+ 769 8
= 0 3099
= 3099 0
spec 6 0 322
= 3099 16
refl 218
law 3104
subst 3103 217 1 1433 3105
subst 3101 5 0 3102 3106
subst 3100 218 0 3107 3105
subst 205 0 218 3108 322
intro 3109
gen 3110
gen 3111
gen 3112
mp 223 3098 3113
intro 3114
= 9 0
+ 0 54
spec 18 0 322
spec 17 54 3118
+ 8 54
= 0 3120
= 3120 0
s 2
s 1423
= 3124 152
refl 3123
law 3126
subst 3125 2 0 1471 3127
addS 0 1
law 3129
subst 3122 3123 152 3128 3130
refl 3117
law 3132
subst 3121 3117 152 3131 3133
subst 3116 3117 214 3119 3134
gen 3135
mp 216 3115 3136
intro 3137
+ 8 20
+ 20 101
= 3140 28
refl 3139
law 3142
subst 3141 20 0 322 3143
+ 0 101
= 228 3145
refl 206
law 3147
subst 3146 101 8 322 3148
subst 1160 3139 11 3144 3149
intro 3150
intro 3151
gen 3152
gen 3153
gen 3154
gen 3155
mp 213 3138 3156
intro 3157
mp 683 685 322
mp 171 322 3159
intro 3160
dne 3161
intro 3162
gen 3163
gen 3164
mp 203 3158 3165
intro 3166
imp 488 83
spec 174 0 322
spec 173 8 3169
imp 110 83
= 11 101
imp 3172 83
all 3173
imp 3174 83
imp 3171 3175
spec 165 8 322
spec 3176 0 3177
mp 159 3178 322
mp 163 3170 3179
imp 205 110
spec 99 8 322
spec 3181 0 3182
subst 488 0 8 322 490
mp 93 3183 3184
mp 97 322 3185
intro 3186
mp 3168 3180 3187
intro 3188
gen 3189
gen 3190
mp 199 3167 3191
intro 3192
mp 184 322 322
intro 3194
intro 3195
mp 187 322 3196
intro 3197
dne 3198
mp 183 3199 322
intro 3200
intro 3201
gen 3202
gen 3203
gen 3204
mp 192 3193 3205
intro 3206
spec 2596 0 2597
spec 1964 8 3208
imp 205 83
imp 3210 1876
imp 110 3211
spec 174 8 322
spec 3212 0 3213
mp 97 3214 322
mp 167 3215 322
mp 171 3209 3216
mp 163 3217 322
mp 2574 2575 3218
intro 3219
dne 3220
intro 3221
intro 3222
gen 3223
gen 3224
mp 179 3207 3225
intro 3226
spec 157 0 322
mp 151 3228 322
spec 603 0 322
+ 600 8
= 3231 0
= 0 122
refl 124
law 3234
subst 3233 124 20 322 3235
refl 20
law 3237
subst 312 20 124 3236 3238
= 3231 117
subst 1860 8 152 322 1862
+ 54 3145
+ 101 152
+ 116 9
= 0 3244
= 3244 0
+ 101 214
+ 116 2223
= 3248 0
+ 54 102
+ 116 8
+ 54 3251
= 3252 214
= 117 3067
spec 18 101 322
spec 3254 0 3255
refl 3250
law 3257
subst 3253 102 3145 3256 3258
+ 116 214
+ 54 117
= 3260 3261
+ 225 11
+ 8 326
= 3263 3264
all 3265
spec 37 101 322
spec 3266 54 3267
spec 3262 0 3268
subst 3249 3250 3242 3259 3269
= 3244 117
refl 3243
law 3272
subst 3271 152 214 3135 3273
subst 3246 3247 3242 3270 3274
subst 3245 3243 3242 3275 3273
+ 945 0
+ 54 116
+ 3278 8
= 3279 0
+ 3278 0
= 3281 3261
+ 2223 0
= 3283 2607
all 3284
spec 26 54 322
spec 3285 101 3286
spec 3282 0 3287
subst 3280 3250 3242 3259 3288
= 3231 16
= 600 0
+ 101 54
spec 3254 54 3255
+ 116 54
= 0 3294
= 3294 0
+ 101 1
s 3297
+ 116 1
s 3299
= 3300 152
add0 101
law 3302
refl 3298
law 3304
subst 3301 3297 101 3303 3305
addS 101 1
law 3307
subst 3296 3298 629 3306 3308
refl 3292
law 3310
subst 3295 3292 629 3309 3311
subst 3291 3292 945 3293 3312
refl 1872
law 3314
subst 3290 629 945 3313 3315
subst 3232 3277 3242 3289 3316
subst 3232 3242 3243 3276 3317
subst 3240 152 8 3241 3318
subst 3232 124 20 3239 3319
mp 1959 3230 3320
intro 3321
mp 605 322 3322
intro 3323
gen 3324
mp 155 3229 3325
intro 3326
dne 3327
mp 1962 322 3328
intro 3329
= 101 102
subst 488 0 1 322 490
= 0 3297
refl 1381
law 3334
subst 3333 1381 20 1383 3335
subst 3331 1 0 3332 3336
subst 483 28 8 322 3337
mp 40 322 3338
intro 3339
dne 3340
mp 1962 322 3341
intro 3342
mp 151 3330 3343
intro 3344
dne 3345
mp 1962 322 3346
intro 3347
gen 3348
mp 96 322 3349
intro 3350
dne 3351
intro 3352
intro 3353
gen 3354
gen 3355
mp 175 3227 3356
intro 3357
= 11 135
imp 3359 83
all 3360
imp 3361 83
imp 200 3362
all 3363
imp 165 3364
all 3365
imp 86 83
= 11 1
imp 3368 83
all 3369
imp 3370 83
imp 3367 3371
all 3372
ind 165
mp 86 322 1979
intro 3375
dne 3376
intro 3377
gen 3378
mp 3373 3374 3379
= 28 629
imp 3381 83
all 3382
imp 3383 83
= 11 600
imp 3385 83
all 3386
imp 3387 83
spec 142 0 322
spec 141 20 3389
imp 291 83
imp 3391 316
spec 3392 0 322
imp 291 638
spec 142 20 322
spec 3394 0 3395
mp 110 3396 322
subst 2593 152 8 3241 3397
mp 1962 322 3398
intro 3399
mp 3171 3393 3400
mp 3175 3390 3401
subst 3388 152 8 3241 3402
mp 3384 322 3403
intro 3404
gen 3405
mp 155 3229 3406
intro 3407
dne 3408
mp 3362 322 3409
intro 3410
= 11 629
imp 3412 83
all 3413
imp 3414 83
spec 86 9 322
subst 3415 1 0 3332 3416
mp 3362 322 3417
intro 3418
mp 151 3411 3419
intro 3420
dne 3421
intro 3422
gen 3423
intro 3424
gen 3425
mp 3366 3380 3426
mp 166 3358 3427
intro 3428
= 152 1
imp 3430 83
= 9 152
imp 3432 83
all 3433
imp 3434 83
imp 3431 3435
imp 157 3436
all 3437
imp 1778 83
= 1 152
imp 3440 83
all 3441
imp 3442 83
imp 3439 3443
ind 157
mp 1778 322 1784
intro 3446
dne 3447
intro 3448
mp 3444 3445 3449
= 152 152
spec 3433 0 322
refl 152
law 3453
mp 3451 3452 3454
intro 3455
intro 3456
intro 3457
gen 3458
mp 3438 3450 3459
mp 158 3429 3460
intro 3461
nz 0
law 3463
+ 8 152
= 3465 1423
+ 0 9
= 3467 2
= 9 1
imp 3468 3469
+ 0 135
= 3471 16
= 135 8
imp 3472 3473
all 3474
spec 49 152 322
spec 3475 1 3476
spec 3470 8 3477
+ 20 9
= 3479 0
= 0 1381
refl 1423
law 3482
subst 3481 1423 8 1425 3483
subst 2602 8 1423 3484 322
+ 54 16
= 0 2601
+ 1166 8
= 3488 0
= 990 214
= 28 45
spec 18 8 322
spec 3491 0 3492
refl 2607
law 3494
subst 3490 11 16 3493 3495
+ 1166 0
+ 54 28
= 3497 3498
spec 3285 8 3286
spec 3499 0 3500
subst 3489 2607 3486 3496 3501
= 2601 16
spec 3491 54 3492
+ 20 54
= 0 3505
= 3505 0
s 1381
= 3508 152
refl 3124
law 3510
subst 3509 1423 8 1425 3511
addS 8 1
law 3513
subst 3507 3124 9 3512 3514
refl 3120
law 3516
subst 3506 3120 9 3515 3517
subst 2222 3120 2223 3504 3518
refl 10
law 3520
subst 3503 9 2223 3519 3521
subst 2602 3283 3486 3502 3522
subst 3487 10 3486 3523 3521
+ 8 214
+ 20 2223
= 3526 0
+ 20 214
= 3528 3498
+ 101 11
+ 8 102
= 3530 3531
all 3532
spec 37 8 322
spec 3533 54 3534
spec 3529 0 3535
subst 3527 2607 3486 3496 3536
= 3479 28
refl 3465
law 3539
subst 3538 152 214 3135 3540
subst 3480 3525 3486 3537 3541
subst 3480 3486 10 3524 3542
subst 3480 10 1423 3485 3543
mp 3466 3478 3544
mp 3430 3464 3545
mp 83 322 3546
intro 3547
gen 3548
mp 146 322 3549
intro 3550
dne 3551
intro 3552
gen 3553
mp 149 3462 3554
intro 3555
= 1872 135
imp 3557 83
all 3558
imp 3559 83
spec 3558 0 322
+ 629 8
= 3562 152
= 0 124
refl 28
law 3565
subst 3564 28 8 322 3566
subst 1860 8 28 3567 1862
= 3562 0
+ 54 45
s 28
s 124
= 0 3572
= 3572 0
+ 45 54
+ 8 101
+ 3576 54
= 3577 0
+ 0 1166
= 3525 2607
spec 37 0 322
spec 36 54 3581
spec 3580 20 3582
+ 0 3505
+ 8 3292
= 3585 11
= 102 3145
spec 18 20 322
spec 3587 54 3588
refl 3584
law 3590
subst 3586 3505 1166 3589 3591
+ 3576 0
= 3593 3531
spec 26 0 322
spec 25 20 3595
spec 3594 54 3596
subst 3578 3584 3579 3592 3597
subst 3578 3579 3570 3583 3598
s 45
= 0 3577
+ 45 1
s 3602
+ 3576 1
s 3604
= 3605 152
add0 45
law 3607
refl 3603
law 3609
subst 3606 3602 45 3608 3610
addS 45 1
law 3612
subst 3578 3603 3600 3611 3613
refl 3575
law 3615
subst 3601 3575 3600 3614 3616
= 3572 152
spec 3587 0 3588
refl 3571
law 3620
subst 3618 28 45 3619 3621
subst 3574 3600 3575 3617 3622
subst 3574 3575 3570 3599 3623
subst 3573 3571 3570 3624 3621
+ 945 8
= 3626 0
+ 54 124
= 3628 214
refl 3498
law 3630
subst 3629 28 45 3619 3631
= 3277 3250
spec 3285 20 3286
spec 3633 0 3634
subst 3627 3498 3570 3632 3635
= 3562 16
= 629 0
= 0 3292
= 3292 0
= 3298 152
refl 3508
law 3642
subst 3641 1381 20 1383 3643
addS 20 1
law 3645
subst 3640 3508 135 3644 3646
refl 3505
law 3648
subst 3639 3505 135 3647 3649
subst 3638 3505 1166 3589 3650
refl 136
law 3652
subst 3637 135 1166 3651 3653
subst 3569 3497 3570 3636 3654
subst 3569 3570 3571 3625 3655
subst 3563 28 8 3568 3656
mp 137 3561 3657
intro 3658
mp 3560 322 3659
intro 3660
gen 3661
mp 96 322 3662
intro 3663
dne 3664
intro 3665
gen 3666
gen 3667
mp 143 3556 3668
intro 3669
+ 522 0
= 3671 122
imp 3672 83
all 3673
imp 3674 83
+ 1877 0
= 3676 522
imp 3677 83
all 3678
imp 3679 83
+ 522 11
= 3681 122
spec 3678 11 322
+ 1877 21
= 3684 3145
= 0 225
= 0 527
refl 367
law 3688
subst 3687 367 116 322 3689
refl 116
law 3691
subst 3686 116 367 3690 3692
+ 527 0
= 3684 3694
= 0 3251
refl 102
law 3697
subst 3696 102 20 322 3698
subst 312 20 102 3699 3238
= 3684 0
+ 101 225
+ 8 3702
+ 0 3703
+ 367 102
+ 527 3251
= 0 3706
= 3706 0
+ 8 225
+ 3709 3145
+ 20 224
+ 8 116
+ 3711 3712
= 3713 0
+ 0 3702
+ 8 3715
spec 3533 0 3534
spec 35 3702 3717
+ 225 3145
+ 8 3719
+ 224 3712
+ 20 3721
= 3722 28
= 3721 0
+ 0 522
+ 8 1877
= 3726 11
+ 0 224
= 362 3728
spec 18 225 322
spec 3729 101 3730
refl 3725
law 3732
subst 3727 522 3702 3731 3733
+ 399 11
+ 8 400
= 3735 3736
all 3737
spec 37 225 322
spec 3738 0 3739
spec 3043 101 3740
subst 3724 3725 3715 3734 3741
refl 3720
law 3743
subst 3723 3719 3715 3742 3744
+ 3711 0
+ 20 362
= 3746 3747
= 2033 3530
all 3749
spec 26 8 322
spec 3750 225 3751
spec 3748 3145 3752
subst 3714 3720 3716 3745 3753
subst 3714 3716 3704 3718 3754
+ 3709 102
+ 3711 3251
= 3757 3746
refl 3756
law 3759
subst 3758 102 3145 3256 3760
+ 0 3251
= 3706 3762
spec 3729 8 3730
refl 3705
law 3765
subst 3763 367 3709 3764 3766
subst 3708 3756 3710 3761 3767
subst 3708 3710 3704 3755 3768
subst 3707 3705 3704 3769 3766
+ 3702 16
+ 116 224
+ 3772 3139
= 3773 0
+ 0 3709
+ 101 3775
+ 8 3711
+ 116 3777
= 3778 0
+ 101 3709
+ 0 3780
+ 116 3711
+ 8 3782
= 3783 11
+ 116 28
+ 20 117
= 3785 3786
spec 3266 8 3267
spec 3787 225 3788
refl 3781
law 3790
subst 3784 3780 3703 3789 3791
+ 116 11
+ 8 117
= 3793 3794
spec 3266 0 3267
spec 3795 3709 3796
subst 3779 3781 3704 3792 3797
+ 225 16
+ 101 3799
+ 224 3139
+ 116 3801
= 3802 117
= 3801 0
+ 0 367
+ 8 527
= 3806 11
refl 3805
law 3808
subst 3807 367 3709 3764 3809
spec 3043 8 3740
subst 3804 3805 3775 3810 3811
refl 3800
law 3813
subst 3803 3799 3775 3812 3814
+ 3772 0
+ 116 362
= 3816 3817
+ 367 0
= 3819 3263
all 3820
spec 26 101 322
spec 3821 225 3822
spec 3818 16 3823
subst 3774 3800 3776 3815 3824
subst 3774 3776 3704 3798 3825
+ 3702 11
+ 3772 21
= 3828 3816
refl 3827
law 3830
subst 3829 11 16 3493 3831
= 3684 2058
refl 3681
law 3834
subst 3833 522 3702 3731 3835
subst 3701 3827 3771 3832 3836
subst 3701 3771 3704 3826 3837
subst 3701 3704 3705 3770 3838
subst 3695 102 20 3700 3839
subst 3685 367 116 3693 3840
mp 3682 3683 3841
intro 3842
mp 3680 322 3843
intro 3844
gen 3845
mp 105 322 3846
intro 3847
dne 3848
mp 3675 322 3849
intro 3850
gen 3851
mp 120 322 3852
intro 3853
dne 3854
intro 3855
intro 3856
gen 3857
gen 3858
gen 3859
gen 3860
mp 134 3670 3861
intro 3862
= 117 20
imp 3864 83
all 3865
imp 3866 83
= 326 101
imp 3868 83
all 3869
imp 3870 83
= 3793 20
spec 3869 11 322
+ 225 21
= 3874 0
= 3874 16
= 0 116
= 0 1359
refl 3251
law 3879
subst 3878 3251 101 322 3880
refl 101
law 3882
subst 3877 101 3251 3881 3883
+ 0 3712
+ 3251 0
+ 1359 8
= 0 3887
= 3887 0
+ 3712 0
+ 20 225
+ 3891 8
= 3892 0
+ 8 3067
spec 35 116 3717
+ 20 367
= 3896 28
spec 2943 0 2944
refl 3794
law 3899
subst 3897 117 3067 3898 3900
+ 3891 0
+ 20 326
= 3902 3903
spec 3750 116 3751
spec 3904 0 3905
subst 3893 3794 3894 3901 3906
subst 3893 3894 3885 3895 3907
= 3887 16
spec 2943 8 2944
refl 3886
law 3911
subst 3909 3251 3712 3910 3912
subst 3889 3890 3885 3908 3913
subst 3888 3886 3885 3914 3912
+ 116 16
+ 225 3139
= 3917 0
+ 8 1359
= 3919 11
refl 3762
law 3921
subst 3920 3251 3712 3910 3922
spec 3044 0 3045
spec 3265 8 3924
subst 3918 3762 3885 3923 3925
= 3874 326
refl 3793
law 3928
subst 3927 11 16 3493 3929
subst 3875 3916 3885 3926 3930
subst 3875 3885 3886 3915 3931
subst 3876 3251 101 3884 3932
subst 3875 102 20 3700 3933
mp 3872 3873 3934
intro 3935
mp 3871 322 3936
intro 3937
gen 3938
mp 105 322 3939
intro 3940
dne 3941
mp 3867 322 3942
intro 3943
gen 3944
mp 105 322 3945
intro 3946
dne 3947
intro 3948
intro 3949
gen 3950
gen 3951
gen 3952
mp 115 3863 3953
intro 3954
= 1423 0
spec 95 1 322
= 1381 0
subst 3958 8 0 322 1425
mp 3956 3957 3959
intro 3960
intro 3961
gen 3962
gen 3963
mp 100 3955 3964
intro 3965
= 3117 152
spec 89 54 322
= 0 9
subst 3969 152 214 3135 3454
subst 3122 214 152 3970 3119
mp 3967 3968 3971
intro 3972
gen 3973
mp 92 3966 3974
intro 3975
spec 84 0 322
mp 6 3977 3102
intro 3978
gen 3979
mp 87 3976 3980
intro 3981
* 206 8
= 3983 0
* 0 21
* 8 206
= 3986 0
* 0 20
+ 3988 64
* 8 101
* 8 20
+ 3990 3991
= 3992 0
+ 70 64
+ 2902 3991
= 3995 2904
spec 66 0 322
spec 65 8 3997
refl 3994
law 3999
subst 3996 64 59 3998 4000
+ 0 3991
= 3992 4002
spec 65 20 3997
refl 3989
law 4005
subst 4003 3988 70 4004 4006
subst 3993 3994 77 4001 4007
* 8 102
+ 3990 59
= 4009 4010
spec 74 0 322
spec 73 20 4012
spec 4011 8 4013
subst 3987 3989 77 4008 4014
* 206 0
* 0 206
= 4016 4017
spec 66 21 322
spec 4018 0 4019
subst 3984 3985 77 4015 4020
gen 4021
gen 4022
gen 4023
mp 81 3982 4024
intro 4025
* 20 3465
* 20 152
+ 69 4028
= 4027 4029
imp 72 4030
all 4031
* 8 2
* 8 1
+ 59 4034
= 4033 4035
ind 72
* 20 1423
= 4038 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4042 4043
* 20 1
= 0 4045
mul0 8
law 4047
refl 4034
law 4049
subst 4046 4034 1 4048 4050
refl 4041
law 4052
subst 4044 1 4034 4051 4053
= 0 4042
add0 59
law 4056
subst 4055 4041 59 4057 4053
subst 4040 4041 4035 4054 4058
= 4038 70
refl 4033
law 4061
subst 4060 2 0 1471 4062
subst 4039 59 4035 4059 4063
mp 4036 4037 4064
* 101 3479
= 4066 0
* 20 12
* 101 738
= 4069 0
+ 68 20
* 101 21
+ 4072 101
= 4073 0
+ 71 20
* 101 20
+ 4076 2902
+ 4077 101
= 4078 0
+ 70 20
+ 69 4080
+ 2902 101
+ 4076 4082
+ 4076 0
= 4083 4084
* 101 9
= 0 4086
mulS 20 0
law 4088
refl 4028
law 4090
subst 4087 4028 4080 4089 4091
refl 4081
law 4093
subst 4085 4080 4028 4092 4094
+ 4077 0
+ 4076 2904
= 4096 4097
* 116 101
+ 4099 8
+ 4100 0
+ 4099 11
= 4101 4102
all 4103
spec 26 69 322
spec 4104 70 4105
spec 4098 20 4106
subst 4079 4081 4029 4095 4107
= 4073 3145
refl 4071
law 4110
subst 4109 68 71 322 4111
subst 4074 4075 4029 4108 4112
mulS 20 11
law 4114
subst 4070 4071 4029 4113 4115
* 101 0
= 4066 4117
addS 8 0
law 4119
refl 4027
law 4121
subst 4118 3465 12 4120 4122
subst 4067 4068 4029 4116 4123
intro 4124
gen 4125
mp 4032 4065 4126
gen 4127
gen 4128
mp 75 4026 4129
intro 4130
* 8 152
* 152 8
= 4132 4133
imp 65 4134
all 4135
* 0 1
= 4137 51
ind 65
= 4034 0
= 0 757
refl 51
law 4142
subst 4141 51 1 1406 4143
mul0 0
law 4145
subst 4140 1 51 4144 4146
mp 4138 4139 4147
* 20 9
= 4149 0
+ 59 8
+ 69 20
= 4152 0
+ 64 8
* 9 20
= 0 4155
spec 62 0 322
spec 61 8 4157
refl 4133
law 4159
subst 4156 4133 4154 4158 4160
= 4152 45
refl 4151
law 4163
subst 4162 59 64 322 4164
subst 4153 4154 4133 4161 4165
mulS 8 0
law 4167
subst 4150 4151 4133 4166 4168
intro 4169
gen 4170
mp 4136 4148 4171
gen 4172
mp 67 4131 4173
intro 4174
* 9 152
+ 4132 152
= 4176 4177
imp 61 4178
all 4179
* 152 1
+ 4137 1
= 4181 4182
ind 61
* 9 1
= 4185 0
+ 4034 1
= 0 4187
add0 4137
law 4189
refl 4182
law 4191
subst 4188 4182 4137 4190 4192
= 0 4034
refl 4137
law 4195
subst 4194 4137 1 4146 4196
subst 1546 4137 4182 4193 4197
mul0 152
law 4199
subst 4186 1 4182 4198 4200
mp 4183 4184 4201
* 135 9
= 4203 0
+ 58 9
* 135 8
+ 4206 135
= 4207 0
+ 60 9
+ 69 8
+ 4210 135
= 4211 0
+ 60 8
s 4213
+ 4210 20
s 4215
= 4216 0
+ 4151 0
s 4218
+ 4152 8
s 4220
= 4221 0
+ 4151 152
+ 4152 9
= 4224 3467
= 0 4149
refl 4132
law 4227
subst 4226 4132 4151 4168 4228
refl 4223
law 4230
subst 4225 4151 4132 4229 4231
= 0 4224
addS 4151 0
law 4234
subst 4233 4223 4219 4235 4231
subst 4222 4223 4177 4232 4236
= 4216 152
+ 4210 0
+ 4043 8
= 4239 4240
+ 4076 8
+ 4242 0
+ 4084 8
= 4243 4244
all 4245
spec 32 59 322
spec 4246 0 4247
spec 4241 8 4248
refl 4214
law 4250
subst 4238 4213 4218 4249 4251
subst 4217 4219 4177 4237 4252
addS 60 8
law 4254
subst 4212 4214 4177 4253 4255
= 4207 3471
refl 4205
law 4258
subst 4257 58 60 322 4259
subst 4208 4209 4177 4256 4260
mulS 9 0
law 4262
subst 4204 4205 4177 4261 4263
intro 4264
gen 4265
mp 4180 4202 4266
gen 4267
mp 63 4175 4268
intro 4269
* 54 152
= 4271 152
imp 56 4272
all 4273
* 54 1
= 4275 1
ind 56
mul0 54
law 4278
mp 4276 4277 4279
* 54 9
= 4281 0
= 2603 0
s 1120
s 2611
= 4285 0
s 55
s 749
= 4288 152
refl 4287
law 4290
subst 4289 55 0 322 4291
= 4285 152
add0 55
law 4294
refl 4284
law 4296
subst 4293 1120 55 4295 4297
subst 4286 4287 152 4292 4298
addS 55 1
law 4300
subst 4283 4284 152 4299 4301
mulS 54 0
law 4303
subst 4282 929 152 4302 4304
intro 4305
gen 4306
mp 4274 4280 4307
mp 57 4270 4308
intro 4309
* 1 152
= 4311 1
imp 52 4312
all 4313
* 1 1
= 4315 1
ind 52
mul0 1
law 4318
mp 4316 4317 4319
* 1 9
= 4321 0
= 2673 0
add0 51
law 4324
subst 4323 51 1 322 4325
mulS 1 0
law 4327
subst 4322 930 1 4326 4328
intro 4329
gen 4330
mp 4314 4320 4331
mp 53 4310 4332
intro 4333
= 102 28
= 101 20
imp 4335 4336
= 117 11
imp 4338 1353
all 4339
spec 43 20 322
spec 4340 8 4341
spec 4337 0 4342
= 3576 0
spec 17 8 3118
subst 4344 16 11 4345 322
subst 1679 45 11 4346 3619
mp 39 4343 4347
intro 4348
gen 4349
gen 4350
gen 4351
mp 50 4334 4352
intro 4353
+ 20 152
= 4355 3465
imp 4356 40
imp 41 4357
all 4358
= 1423 2
imp 4360 93
ind 41
subst 3958 2 0 1471 322
subst 205 1423 0 4363 3484
intro 4364
mp 4361 4362 4365
= 3571 12
inj 28 11
law 4368
+ 101 9
= 4370 0
subst 4371 3465 12 4120 322
= 0 4370
addS 20 0
law 4374
refl 4355
law 4376
subst 4373 4355 3571 4375 4377
subst 3574 4355 12 4372 4378
mp 4367 4369 4379
mp 39 322 4380
intro 4381
intro 4382
gen 4383
mp 4359 4366 4384
gen 4385
gen 4386
mp 44 4354 4387
intro 4388
+ 101 21
= 4390 0
+ 206 8
= 4392 0
+ 3139 0
+ 3140 0
+ 20 102
= 4395 4396
spec 3750 20 3751
spec 4397 0 4398
= 4392 16
spec 3587 8 3588
refl 22
law 4402
subst 4400 21 3139 4401 4403
subst 4393 4394 34 4399 4404
= 0 4392
+ 206 0
+ 101 28
= 4407 4408
= 3886 3793
all 4410
spec 26 20 322
spec 4411 8 4412
spec 4409 0 4413
subst 4406 22 23 4414 4403
subst 4391 22 34 4405 4415
gen 4416
gen 4417
gen 4418
mp 38 4389 4419
intro 4420
+ 20 16
= 0 686
spec 4411 0 4412
spec 3749 8 4424
refl 29
law 4426
subst 4423 29 4422 4425 4427
= 4390 102
refl 23
law 4430
subst 4429 11 16 3493 4431
subst 4391 4422 29 4428 4432
subst 4393 23 29 4433 4414
gen 4434
gen 4435
gen 4436
mp 33 4421 4437
intro 4438
+ 21 152
+ 20 3465
= 4440 4441
imp 24 4442
all 4443
+ 11 1
+ 8 2
= 4445 4446
ind 24
+ 21 1
= 4449 0
= 21 28
= 0 1423
refl 2
law 4453
subst 4452 2 0 1471 4454
refl 11
law 4456
subst 4451 0 2 4455 4457
add0 11
law 4459
subst 4450 11 4446 4458 4460
mp 4447 4448 4461
+ 206 9
= 4463 0
s 22
s 4392
= 4466 0
s 23
s 4390
= 4469 0
+ 20 12
+ 101 738
= 4472 102
= 0 3479
subst 4474 3465 12 4120 3540
refl 4471
law 4476
subst 4473 12 3465 4475 4477
= 0 4472
addS 20 11
law 4480
subst 4479 4471 4468 4481 4477
subst 4470 4471 4441 4478 4482
= 4466 152
refl 4465
law 4485
subst 4484 22 23 322 4486
subst 4467 4468 4441 4483 4487
addS 21 0
law 4489
subst 4464 4465 4441 4488 4490
intro 4491
gen 4492
mp 4444 4462 4493
gen 4494
gen 4495
mp 27 4439 4496
intro 4497
+ 152 8
= 3465 4499
imp 17 4500
all 4501
= 2 5
ind 17
= 0 1417
refl 5
law 4506
subst 4505 5 0 3102 4507
subst 3956 0 5 4508 1471
mp 4503 4504 4509
s 16
+ 9 20
= 0 4512
spec 14 0 322
spec 13 8 4514
refl 4499
law 4516
subst 4513 4499 4511 4515 4517
= 738 152
subst 4519 11 16 322 2775
subst 2606 4511 4499 4518 4520
subst 3480 12 4499 4521 4120
intro 4522
gen 4523
mp 4502 4510 4524
gen 4525
mp 19 4498 4526
intro 4527
+ 9 152
s 3465
= 4529 4530
imp 13 4531
all 4532
+ 152 1
= 4534 3123
ind 13
+ 9 1
= 4537 0
subst 3432 0 2 4455 3454
add0 152
law 4540
subst 4538 152 3123 4539 4541
mp 4535 4536 4542
+ 135 9
= 4544 0
s 10
s 2601
= 4547 0
s 12
s 738
= 4550 152
refl 4549
law 4552
subst 4551 12 3465 4475 4553
= 4547 152
refl 4546
law 4556
subst 4555 10 12 322 4557
subst 4548 4549 4530 4554 4558
addS 9 0
law 4560
subst 4545 4546 4530 4559 4561
intro 4562
gen 4563
mp 4533 4543 4564
gen 4565
mp 15 4528 4566
intro 4567
+ 1 152
= 4569 152
imp 6 4570
all 4571
ind 6
mp 1003 4573 1431
+ 1 9
= 4575 0
s 5
s 1417
= 4578 152
refl 4577
law 4580
subst 4579 5 0 322 4581
addS 1 0
law 4583
subst 4576 4577 152 4582 4584
intro 4585
gen 4586
mp 4572 4574 4587
mp 7 4568 4588
intro 4589
gen 1471
mp 4 4590 4591"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 3 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (((((((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((n3 = (n0 + n4)) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → False)) → False) → (n3 = n0)) → (((n3 = n0) → ((((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((n3 = (n0 + n4)) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = 0))) → ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((((∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (n3 = (n0 + n4)))) ∧ (∃ n4 : Nat, ((n3 + n4) = n0))) → (n3 = n0)) ∧ ((n3 = n0) → ((∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (n3 = (n0 + n4)))) ∧ (∃ n4 : Nat, ((n3 + n4) = n0))))))))))) :=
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
