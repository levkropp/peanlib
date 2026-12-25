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
  peanis_table% "v n6
v n0
+ 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 3 9
v n4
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
+ 3 29
v n3
= 30 31
imp 28 32
+ 11 1
= 34 0
imp 35 5
all 36
imp 37 5
= 29 19
imp 38 39
imp 40 5
imp 33 41
imp 42 5
= 34 3
imp 44 5
all 45
imp 46 5
s 29
+ 48 1
= 49 11
imp 50 5
all 51
imp 52 5
= 29 2
imp 54 5
imp 53 55
imp 56 5
imp 57 5
all 58
imp 59 5
imp 53 5
imp 60 61
imp 62 5
= 49 31
imp 64 5
all 65
imp 66 5
imp 67 55
imp 68 5
imp 69 5
all 70
imp 71 5
imp 63 72
imp 72 63
imp 74 5
imp 73 75
imp 76 5
imp 47 77
imp 43 78
imp 24 79
all 80
all 81
all 82
all 83
all 84
all 85"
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
imp 171 83
imp 281 163
all 282
all 283
= 28 21
imp 285 83
all 286
imp 287 83
all 288
all 289
imp 171 243
all 291
all 292
all 293
imp 184 181
all 295
all 296
all 297
imp 266 83
imp 262 299
imp 300 83
imp 273 301
imp 258 302
all 303
all 304
all 305
all 306
+ 216 0
= 8 308
imp 309 83
imp 266 310
imp 311 83
imp 312 83
all 313
imp 314 83
= 10 116
imp 316 83
all 317
imp 318 83
imp 319 310
imp 320 83
imp 321 83
all 322
imp 323 83
imp 319 83
imp 324 325
imp 326 83
imp 315 327
imp 327 315
hyp
= 308 8
imp 331 83
all 332
imp 333 83
= 308 116
imp 335 83
all 336
imp 337 83
+ 217 8
= 339 101
imp 338 340
= 117 216
imp 342 83
all 343
imp 344 83
imp 345 254
imp 346 83
imp 341 347
imp 348 83
v n7
+ 350 0
= 351 217
imp 352 83
all 353
imp 354 83
+ 216 20
= 356 116
imp 355 357
+ 217 0
= 359 350
imp 360 83
all 361
imp 362 83
= 20 1
imp 363 364
imp 365 83
imp 358 366
imp 367 83
= 351 8
imp 369 83
all 370
imp 371 83
= 10 217
imp 373 83
all 374
imp 375 83
= 8 351
imp 377 83
imp 319 378
imp 379 83
imp 380 83
all 381
imp 382 83
imp 376 383
imp 372 384
imp 368 385
v n8
+ 387 0
= 388 216
imp 389 83
all 390
imp 391 83
+ 350 8
= 393 217
imp 392 394
= 308 387
imp 396 83
all 397
imp 398 83
imp 399 254
imp 400 83
imp 395 401
imp 402 83
= 388 8
imp 404 83
all 405
imp 406 83
= 10 216
imp 408 83
all 409
imp 410 83
= 8 388
imp 412 83
imp 266 413
imp 414 83
imp 415 83
all 416
imp 417 83
imp 411 418
imp 407 419
imp 403 420
all 421
v n9
+ 423 0
= 424 101
imp 425 83
all 426
imp 427 83
+ 387 8
= 429 20
imp 428 430
= 102 423
imp 432 83
all 433
imp 434 83
imp 435 254
imp 436 83
imp 431 437
imp 438 83
= 424 8
imp 440 83
all 441
imp 442 83
= 8 424
imp 444 83
imp 266 445
imp 446 83
imp 447 83
all 448
imp 449 83
imp 266 450
imp 443 451
imp 439 452
all 453
all 454
spec 279 217 330
spec 455 101 456
spec 422 8 457
spec 386 0 458
mp 349 459 330
imp 376 83
imp 334 461
= 308 217
imp 463 83
all 464
imp 465 83
+ 217 20
= 467 116
imp 466 468
= 359 216
imp 470 83
all 471
imp 472 83
imp 473 364
imp 474 83
imp 469 475
imp 476 83
= 351 216
imp 478 83
all 479
imp 480 83
+ 216 101
= 482 217
imp 481 483
= 308 350
imp 485 83
all 486
imp 487 83
= 101 1
imp 488 489
imp 490 83
imp 484 491
imp 492 83
imp 376 378
imp 494 83
imp 495 83
all 496
imp 497 83
imp 411 83
imp 372 499
imp 500 83
imp 498 501
imp 493 502
= 388 350
imp 504 83
all 505
imp 506 83
= 393 216
imp 507 508
= 351 387
imp 510 83
all 511
imp 512 83
imp 513 254
imp 514 83
imp 509 515
imp 516 83
= 10 350
imp 518 83
all 519
imp 520 83
imp 521 83
imp 407 522
imp 523 83
imp 418 524
imp 517 525
all 526
imp 443 299
imp 528 83
imp 450 529
imp 439 530
all 531
all 532
spec 306 217 330
spec 533 116 534
spec 527 20 535
spec 503 0 536
mp 477 537 330
mp 324 538 330
mp 334 330 330
intro 540
intro 541
mp 462 539 542
intro 543
dne 544
mp 334 460 545
mp 319 546 330
intro 547
mp 319 330 330
intro 549
intro 550
mp 326 330 551
intro 552
dne 553
mp 319 548 554
intro 555
mp 324 330 330
intro 557
intro 558
mp 326 330 559
intro 560
dne 561
mp 324 556 562
intro 563
mp 327 564 330
intro 565
mp 329 330 566
imp 411 498
imp 372 568
imp 493 569
imp 521 418
imp 407 571
imp 517 572
all 573
spec 455 116 456
spec 574 20 575
spec 570 0 576
mp 477 577 330
imp 334 325
imp 372 461
imp 580 83
imp 383 581
imp 368 582
imp 407 499
imp 584 83
imp 418 585
imp 403 586
all 587
spec 533 101 534
spec 588 8 589
spec 583 0 590
mp 349 591 330
mp 315 592 330
mp 579 593 542
intro 594
dne 595
mp 334 578 596
= 117 217
imp 598 83
all 599
imp 600 83
= 136 217
imp 602 83
all 603
imp 604 83
= 359 8
imp 606 83
all 607
imp 608 83
imp 609 171
imp 605 610
s 101
+ 612 0
= 613 20
imp 614 83
all 615
imp 616 83
= 613 8
imp 618 83
all 619
imp 620 83
imp 97 621
imp 617 622
all 623
spec 114 152 330
spec 624 101 625
spec 611 116 626
mp 579 593 551
intro 628
dne 629
mp 319 627 630
mp 601 631 330
mp 376 597 632
mp 324 330 633
mp 319 634 630
intro 635
intro 636
mp 328 567 637
intro 638
intro 639
intro 640
intro 641
gen 642
gen 643
gen 644
gen 645
gen 646
gen 647
intro 648
= 359 20
imp 650 83
all 651
imp 652 83
= 136 116
imp 654 83
all 655
imp 656 83
imp 657 83
imp 653 658
imp 659 83
imp 601 83
= 122 101
= 0 20
refl 8
law 664
subst 663 8 117 330 665
+ 216 8
= 308 667
imp 668 83
all 669
imp 670 83
spec 289 116 330
spec 671 0 672
subst 334 117 8 666 673
mp 653 330 674
+ 216 116
= 10 676
imp 677 83
all 678
imp 679 83
s 356
+ 681 0
= 682 667
imp 683 83
all 684
imp 685 83
imp 171 686
+ 350 20
s 688
+ 689 0
= 690 393
imp 691 83
all 692
imp 693 83
imp 171 694
all 695
spec 293 116 330
spec 696 0 697
spec 687 20 698
mp 266 699 330
subst 680 117 8 666 700
subst 621 122 101 330 701
mp 657 675 702
intro 703
intro 704
= 359 116
imp 706 83
all 707
imp 708 83
imp 709 662
imp 601 364
imp 711 83
imp 710 712
imp 713 83
imp 466 706
imp 473 150
imp 716 83
imp 715 717
imp 718 83
imp 719 715
= 28 216
imp 721 83
all 722
imp 723 83
= 11 217
imp 724 725
= 308 20
imp 727 83
all 728
imp 729 83
imp 730 150
imp 731 83
imp 726 732
imp 733 83
imp 734 726
all 735
spec 187 101 330
spec 736 116 737
spec 720 20 738
mp 714 739 330
s 217
+ 741 0
= 742 116
imp 743 83
all 744
imp 745 83
= 359 741
imp 747 83
all 748
imp 749 83
s 216
= 308 751
imp 752 83
all 753
imp 754 83
+ 751 0
= 756 8
imp 757 83
all 758
imp 759 83
imp 760 334
imp 755 761
= 351 20
imp 763 83
all 764
imp 765 83
imp 97 372
imp 766 767
all 768
s 116
spec 114 116 330
spec 769 770 771
spec 762 101 772
spec 91 116 330
mp 750 773 774
imp 609 83
imp 776 376
spec 194 101 330
spec 777 116 778
mp 661 779 330
mp 746 775 780
mp 709 740 781
mp 662 705 782
mp 660 330 783
intro 784
spec 148 0 330
= 10 1
imp 787 83
all 788
imp 789 83
= 136 1
imp 791 83
all 792
imp 793 83
imp 86 171
imp 794 795
spec 624 1 625
spec 796 0 797
imp 719 716
imp 734 731
all 800
spec 297 101 330
spec 801 116 802
spec 799 20 803
mp 714 804 330
mp 601 805 330
subst 171 20 1 806 330
mp 790 798 807
spec 86 0 330
mp 86 808 809
mp 147 786 810
intro 811
dne 812
mp 660 330 813
intro 814
mp 661 785 815
intro 816
dne 817
intro 818
mp 267 330 330
intro 820
intro 821
mp 269 330 822
intro 823
dne 824
mp 267 819 825
intro 826
mp 266 330 330
intro 828
intro 829
mp 269 330 830
intro 831
dne 832
mp 266 827 833
mp 660 330 834
intro 835
gen 836
mp 272 330 837
intro 838
dne 839
intro 840
intro 841
gen 842
gen 843
gen 844
gen 845
mp 307 649 846
intro 847
mp 181 330 330
intro 849
intro 850
mp 183 330 851
intro 852
dne 853
mp 106 854 330
intro 855
intro 856
gen 857
gen 858
gen 859
mp 298 848 860
intro 861
+ 124 0
= 863 198
imp 864 83
all 865
imp 866 83
imp 867 83
= 123 8
imp 869 83
all 870
imp 871 83
imp 872 83
= 10 122
imp 874 83
all 875
imp 876 83
imp 873 877
spec 194 28 330
spec 878 21 879
+ 8 198
s 881
+ 882 0
= 883 881
imp 884 83
all 885
imp 886 83
+ 0 21
spec 148 888 330
+ 135 124
+ 890 0
= 891 881
imp 892 83
all 893
imp 894 83
= 883 890
imp 896 83
all 897
imp 898 83
+ 20 220
s 900
+ 901 0
+ 612 122
= 902 903
imp 904 83
all 905
imp 906 83
+ 903 0
= 908 8
imp 909 83
all 910
imp 911 83
= 902 8
imp 913 83
all 914
imp 915 83
imp 912 916
imp 907 917
+ 217 116
+ 101 919
s 920
+ 921 0
= 922 20
imp 923 83
all 924
imp 925 83
= 922 8
imp 927 83
all 928
imp 929 83
imp 97 930
imp 926 931
all 932
+ 9 28
s 888
spec 114 935 330
spec 933 934 936
spec 918 888 937
+ 935 1
= 939 934
spec 897 1 330
+ 882 1
= 942 0
* 54 8
* 54 20
+ 945 54
+ 944 946
+ 55 947
= 0 890
= 890 0
+ 209 54
+ 944 951
+ 51 952
* 1 8
+ 945 1
+ 954 955
+ 55 956
+ 953 957
+ 952 956
= 959 947
+ 1 54
= 961 54
* 1 101
+ 963 54
+ 945 964
* 54 101
+ 966 1
+ 209 967
+ 965 968
+ 966 54
+ 945 970
= 969 971
+ 51 965
+ 55 968
+ 973 974
+ 55 971
= 975 976
imp 972 977
imp 962 978
* 1 116
+ 980 54
+ 966 981
* 54 116
+ 983 1
+ 963 984
+ 982 985
= 986 8
+ 51 982
+ 55 985
+ 988 989
+ 55 8
= 990 991
imp 987 992
imp 962 993
all 994
= 961 20
* 1 217
+ 997 54
+ 983 998
* 54 217
+ 1000 1
+ 980 1001
+ 999 1002
= 1003 8
+ 51 999
+ 55 1002
+ 1005 1006
= 1007 227
imp 1004 1008
imp 996 1009
all 1010
all 1011
* 1 216
+ 1013 54
+ 1000 1014
+ 1015 101
= 1016 8
+ 51 1015
+ 55 101
+ 1018 1019
= 1020 227
imp 1017 1021
imp 996 1022
all 1023
all 1024
all 1025
+ 51 116
+ 1027 1019
= 1028 227
imp 221 1029
imp 996 1030
all 1031
all 1032
all 1033
all 1034
+ 1 217
= 1036 20
+ 1027 225
= 1038 227
imp 221 1039
imp 1037 1040
all 1041
all 1042
all 1043
all 1044
all 1045
spec 236 1 330
spec 1046 54 1047
spec 1035 952 1048
spec 1026 956 1049
spec 1012 54 1050
spec 995 947 1051
spec 979 0 1052
spec 6 54 330
mp 962 1053 1054
+ 951 955
= 1056 946
+ 54 1
= 1058 54
+ 964 967
= 1060 970
+ 55 964
+ 51 967
+ 1062 1063
+ 55 970
= 1064 1065
imp 1061 1066
imp 1059 1067
+ 981 984
= 1069 8
+ 55 981
+ 51 984
+ 1071 1072
= 1073 991
imp 1070 1074
imp 1059 1075
all 1076
= 1058 20
+ 998 1001
= 1079 8
+ 55 998
+ 51 1001
+ 1081 1082
= 1083 227
imp 1080 1084
imp 1078 1085
all 1086
all 1087
+ 1014 101
= 1089 8
+ 55 1014
+ 51 101
+ 1091 1092
= 1093 227
imp 1090 1094
imp 1078 1095
all 1096
all 1097
all 1098
+ 55 116
+ 1100 1092
= 1101 227
imp 221 1102
imp 1078 1103
all 1104
all 1105
all 1106
all 1107
+ 54 217
= 1109 20
+ 1100 225
= 1111 227
imp 221 1112
imp 1110 1113
all 1114
all 1115
all 1116
all 1117
all 1118
spec 236 54 330
spec 1119 1 1120
spec 1108 951 1121
spec 1099 955 1122
spec 1088 54 1123
spec 1077 946 1124
spec 1068 8 1125
spec 3 54 330
mp 1059 1126 1127
+ 51 54
+ 55 1
+ 1129 1130
+ 55 54
= 1131 1132
imp 1059 1133
imp 962 1134
= 1058 8
= 1131 991
imp 1136 1137
imp 962 1138
all 1139
= 1131 227
imp 1136 1141
imp 996 1142
all 1143
all 1144
+ 54 101
= 1146 8
+ 1129 1019
= 1148 227
imp 1147 1149
imp 996 1150
all 1151
all 1152
all 1153
spec 1035 54 1048
spec 1154 1 1155
spec 1145 54 1156
spec 1140 54 1157
spec 1135 20 1158
mp 962 1159 1054
mp 1059 1160 1127
mp 1057 1128 1161
mp 960 1055 1162
= 28 957
= 9 953
+ 954 965
= 135 1166
= 124 0
+ 1166 0
= 890 1169
imp 1168 1170
imp 1167 1171
= 612 8
= 122 0
= 903 11
imp 1174 1175
imp 1173 1176
all 1177
= 770 8
+ 770 20
= 1180 11
imp 197 1181
imp 1179 1182
all 1183
all 1184
spec 204 9 330
spec 1185 28 1186
spec 1178 953 1187
spec 1172 957 1188
= 135 0
+ 54 8
+ 54 20
= 1192 0
+ 954 951
+ 51 1194
+ 209 1
+ 944 1196
+ 51 1197
+ 1195 1198
+ 1194 1197
= 1200 952
+ 1 1
= 1202 1
+ 209 964
+ 963 1
+ 945 1205
+ 1204 1206
= 1207 965
+ 51 1204
+ 51 1206
+ 1209 1210
= 1211 973
imp 1208 1212
imp 1203 1213
+ 963 981
+ 980 1
+ 966 1216
+ 1215 1217
= 1218 8
+ 51 1215
+ 51 1217
+ 1220 1221
+ 51 8
= 1222 1223
imp 1219 1224
imp 1203 1225
all 1226
= 1202 20
+ 980 998
+ 997 1
+ 983 1230
+ 1229 1231
= 1232 8
+ 51 1229
+ 51 1231
+ 1234 1235
= 1236 227
imp 1233 1237
imp 1228 1238
all 1239
all 1240
+ 997 1014
+ 1242 101
= 1243 8
+ 51 1242
+ 1245 1092
= 1246 227
imp 1244 1247
imp 1228 1248
all 1249
all 1250
all 1251
+ 1027 1092
= 1253 227
imp 221 1254
imp 1228 1255
all 1256
all 1257
all 1258
all 1259
spec 1046 1 1047
spec 1260 1194 1261
spec 1252 1197 1262
spec 1241 1 1263
spec 1227 952 1264
spec 1214 0 1265
spec 3 1 330
mp 1203 1266 1267
+ 951 1196
= 1269 951
+ 964 1205
= 1271 964
+ 51 964
+ 55 1205
+ 1273 1274
= 1275 1062
imp 1272 1276
imp 962 1277
+ 981 1216
= 1279 8
+ 51 981
+ 55 1216
+ 1281 1282
= 1283 991
imp 1280 1284
imp 962 1285
all 1286
+ 998 1230
= 1288 8
+ 51 998
+ 55 1230
+ 1290 1291
= 1292 227
imp 1289 1293
imp 996 1294
all 1295
all 1296
+ 51 1014
+ 1298 1019
= 1299 227
imp 1090 1300
imp 996 1301
all 1302
all 1303
all 1304
spec 1035 951 1048
spec 1305 1196 1306
spec 1297 54 1307
spec 1287 951 1308
spec 1278 8 1309
mp 962 1310 1054
+ 51 1
+ 1129 1312
= 1313 1129
imp 1059 1314
imp 1203 1315
= 1313 1223
imp 1136 1317
imp 1203 1318
all 1319
= 1313 227
imp 1136 1321
imp 1228 1322
all 1323
all 1324
+ 1129 1092
= 1326 227
imp 1147 1327
imp 1228 1328
all 1329
all 1330
all 1331
spec 1260 54 1261
spec 1332 1 1333
spec 1325 1 1334
spec 1320 54 1335
spec 1316 20 1336
mp 1203 1337 1267
mp 1059 1338 1127
mp 1270 1311 1339
mp 1201 1268 1340
= 8 1198
= 54 1195
+ 954 1204
= 54 1344
+ 1344 0
= 1192 1346
imp 197 1347
imp 1345 1348
= 54 8
= 101 0
= 1146 11
imp 1351 1352
imp 1350 1353
all 1354
= 1192 11
imp 197 1356
imp 1350 1357
all 1358
all 1359
spec 204 54 330
spec 1360 8 1361
spec 1355 1195 1362
spec 1349 1198 1363
= 54 1194
= 54 0
+ 954 0
= 54 1367
imp 1366 1368
spec 214 0 330
spec 213 54 1370
spec 1369 1194 1371
= 54 951
= 54 210
imp 1366 1374
+ 963 0
= 8 1376
imp 93 1377
all 1378
spec 214 8 330
spec 1379 54 1380
spec 1375 951 1381
= 54 54
= 54 1376
imp 1366 1384
+ 980 0
= 8 1386
imp 93 1387
all 1388
spec 214 20 330
spec 1389 54 1390
spec 1385 54 1391
refl 54
law 1393
mp 1383 1392 1394
mp 1373 1382 1395
mp 1365 1372 1396
mp 1343 1364 1397
+ 954 1206
= 0 1399
= 1399 0
+ 1 8
spec 6 8 330
+ 1 1197
+ 1 1206
= 1405 5
= 1206 0
+ 8 1
add0 8
law 1409
+ 8 1196
+ 20 1205
= 1412 28
= 1205 0
add0 1
law 1415
= 1205 2
spec 52 20 330
refl 1196
law 1419
subst 1417 209 1 1418 1420
subst 1414 1202 1 1416 1421
refl 1411
law 1423
subst 1413 1196 1 1422 1424
+ 0 1205
= 1206 1426
spec 56 8 330
refl 1197
law 1429
subst 1427 944 8 1428 1430
subst 1407 1411 1408 1425 1431
subst 1407 1408 8 1410 1432
refl 1404
law 1434
subst 1406 1197 8 1433 1435
+ 0 1206
= 1399 1437
spec 52 0 330
refl 1198
law 1440
subst 1438 51 1 1439 1441
subst 1401 1404 1402 1436 1442
subst 1401 1402 8 1403 1443
subst 1400 1198 8 1444 1441
mp 1342 1398 1445
subst 1193 1199 953 1341 1446
spec 207 8 330
subst 1190 1191 953 1447 1448
mp 1165 1189 1449
+ 51 956
+ 954 1196
+ 55 1452
+ 1451 1453
+ 956 1452
= 1455 956
+ 209 1205
+ 968 1457
= 1458 968
+ 51 968
+ 55 1457
+ 1460 1461
= 1462 974
imp 1459 1463
imp 962 1464
+ 963 1216
+ 985 1466
= 1467 8
+ 51 985
+ 55 1466
+ 1469 1470
= 1471 991
imp 1468 1472
imp 962 1473
all 1474
+ 980 1230
+ 1002 1476
= 1477 8
+ 51 1002
+ 55 1476
+ 1479 1480
= 1481 227
imp 1478 1482
imp 996 1483
all 1484
all 1485
* 54 216
+ 1487 1
+ 997 1488
+ 1489 101
= 1490 8
+ 51 1489
+ 1492 1019
= 1493 227
imp 1491 1494
imp 996 1495
all 1496
all 1497
all 1498
spec 1035 956 1048
spec 1499 1452 1500
spec 1486 54 1501
spec 1475 956 1502
spec 1465 0 1503
mp 962 1504 1054
+ 955 1196
= 1506 955
+ 967 1205
= 1508 967
+ 51 1205
+ 1063 1510
= 1511 1063
imp 1509 1512
imp 1203 1513
+ 984 1216
= 1515 8
+ 51 1216
+ 1072 1517
= 1518 1223
imp 1516 1519
imp 1203 1520
all 1521
+ 1001 1230
= 1523 8
+ 51 1230
+ 1082 1525
= 1526 227
imp 1524 1527
imp 1228 1528
all 1529
all 1530
+ 1488 101
= 1532 8
+ 51 1488
+ 1534 1092
= 1535 227
imp 1533 1536
imp 1228 1537
all 1538
all 1539
all 1540
spec 1260 955 1261
spec 1541 1196 1542
spec 1531 1 1543
spec 1522 955 1544
spec 1514 8 1545
mp 1203 1546 1267
+ 1130 1312
= 1548 1130
imp 1203 1549
imp 1059 1550
= 1202 8
= 1548 991
imp 1552 1553
imp 1059 1554
all 1555
= 1548 227
imp 1552 1557
imp 1078 1558
all 1559
all 1560
+ 1 101
= 1562 8
+ 1130 1092
= 1564 227
imp 1563 1565
imp 1078 1566
all 1567
all 1568
all 1569
spec 1108 1 1121
spec 1570 1 1571
spec 1561 54 1572
spec 1556 1 1573
spec 1551 20 1574
mp 1059 1575 1127
mp 1203 1576 1267
mp 1507 1547 1577
mp 1456 1505 1578
= 0 1453
= 20 1451
+ 954 968
= 101 1582
+ 1582 0
= 124 1584
imp 93 1585
imp 1583 1586
= 116 8
= 122 11
imp 197 1589
imp 1588 1590
all 1591
= 217 8
= 467 11
imp 197 1594
imp 1593 1595
all 1596
all 1597
spec 204 20 330
spec 1598 0 1599
spec 1592 1451 1600
spec 1587 1453 1601
= 0 1582
= 1582 0
+ 1 20
spec 6 20 330
+ 1 956
+ 1 968
= 1608 5
= 968 0
+ 1 955
+ 1 967
= 1612 5
= 967 0
+ 20 1
add0 20
law 1616
= 967 2
spec 56 20 330
refl 955
law 1620
subst 1618 945 20 1619 1621
subst 1614 1615 20 1617 1622
refl 1611
law 1624
subst 1613 955 20 1623 1625
+ 0 967
= 968 1627
spec 52 8 330
refl 956
law 1630
subst 1628 954 1 1629 1631
subst 1610 1611 1605 1626 1632
subst 1610 1605 20 1606 1633
refl 1607
law 1635
subst 1609 956 20 1634 1636
+ 0 968
= 1582 1638
refl 1451
law 1640
subst 1639 51 1 1439 1641
subst 1604 1607 1605 1637 1642
subst 1604 1605 20 1606 1643
subst 1603 1451 20 1644 1641
mp 1581 1602 1645
+ 944 1457
= 0 1647
= 1647 0
add0 0
law 1650
+ 0 1452
+ 8 1457
= 1653 11
= 1457 0
+ 1 1196
+ 1 1205
= 1657 5
refl 1656
law 1659
subst 1658 1196 1 1422 1660
= 1457 1426
refl 1452
law 1663
subst 1662 954 1 1629 1664
subst 1655 1656 1202 1661 1665
subst 1655 1202 1 1416 1666
refl 1652
law 1668
subst 1654 1452 1 1667 1669
+ 0 1457
= 1647 1671
spec 56 0 330
refl 1453
law 1674
subst 1672 55 0 1673 1675
subst 1649 1652 2 1670 1676
subst 1649 2 0 1651 1677
subst 1648 1453 0 1678 1675
mp 1580 1646 1679
subst 1168 1454 957 1579 1680
mp 1164 1450 1681
subst 950 958 948 1163 1682
refl 934
law 1684
subst 949 934 948 1683 1685
+ 51 1452
+ 948 1687
+ 947 1452
= 1689 947
+ 971 1457
= 1691 971
+ 51 1457
+ 976 1693
= 1694 976
imp 1692 1695
imp 1059 1696
+ 983 54
+ 966 1698
+ 1699 1466
= 1700 8
+ 55 1699
+ 51 1466
+ 1702 1703
= 1704 991
imp 1701 1705
imp 1059 1706
all 1707
+ 1000 54
+ 983 1709
+ 1710 1476
= 1711 8
+ 55 1710
+ 51 1476
+ 1713 1714
= 1715 227
imp 1712 1716
imp 1078 1717
all 1718
all 1719
+ 1487 54
+ 1000 1721
+ 1722 101
= 1723 8
+ 55 1722
+ 1725 1092
= 1726 227
imp 1724 1727
imp 1078 1728
all 1729
all 1730
all 1731
spec 1108 947 1121
spec 1732 1452 1733
spec 1720 54 1734
spec 1708 947 1735
spec 1697 0 1736
mp 1059 1737 1127
+ 946 1196
= 1739 946
+ 970 1205
= 1741 970
+ 1065 1510
= 1743 1065
imp 1742 1744
imp 1059 1745
+ 1698 1216
= 1747 8
+ 55 1698
+ 1749 1517
= 1750 991
imp 1748 1751
imp 1059 1752
all 1753
+ 1709 1230
= 1755 8
+ 55 1709
+ 1757 1525
= 1758 227
imp 1756 1759
imp 1078 1760
all 1761
all 1762
+ 1721 101
= 1764 8
+ 55 1721
+ 1766 1092
= 1767 227
imp 1765 1768
imp 1078 1769
all 1770
all 1771
all 1772
spec 1108 946 1121
spec 1773 1196 1774
spec 1763 54 1775
spec 1754 946 1776
spec 1746 8 1777
mp 1059 1778 1127
+ 1132 1312
= 1780 1132
imp 1059 1781
imp 1059 1782
= 1780 991
imp 1136 1784
imp 1059 1785
all 1786
= 1780 227
imp 1136 1788
imp 1078 1789
all 1790
all 1791
+ 1132 1092
= 1793 227
imp 1147 1794
imp 1078 1795
all 1796
all 1797
all 1798
spec 1108 54 1121
spec 1799 1 1800
spec 1792 54 1801
spec 1787 54 1802
spec 1783 20 1803
mp 1059 1804 1127
mp 1059 1805 1127
mp 1740 1779 1806
mp 1690 1738 1807
= 1 1687
= 935 948
+ 944 971
= 882 1811
= 1 0
+ 1811 0
= 942 1814
imp 1813 1815
imp 1812 1816
= 901 8
+ 901 1
= 1819 11
imp 1813 1820
imp 1818 1821
all 1822
= 921 8
+ 921 20
= 1825 11
imp 197 1826
imp 1824 1827
all 1828
all 1829
spec 204 935 330
spec 1830 1 1831
spec 1823 948 1832
spec 1817 1687 1833
= 882 0
+ 54 888
+ 54 881
= 1837 0
+ 944 955
+ 55 1839
+ 1195 1840
+ 1194 1839
= 1842 947
+ 945 967
+ 1204 1844
= 1845 971
+ 55 1844
+ 1209 1847
= 1848 976
imp 1846 1849
imp 962 1850
+ 966 984
+ 1215 1852
= 1853 8
+ 55 1852
+ 1220 1855
= 1856 991
imp 1854 1857
imp 962 1858
all 1859
+ 983 1001
+ 1229 1861
= 1862 8
+ 55 1861
+ 1234 1864
= 1865 227
imp 1863 1866
imp 996 1867
all 1868
all 1869
+ 1245 1019
= 1871 227
imp 1244 1872
imp 996 1873
all 1874
all 1875
all 1876
spec 1035 1194 1048
spec 1877 1839 1878
spec 1870 54 1879
spec 1860 947 1880
spec 1851 0 1881
mp 962 1882 1054
+ 55 967
+ 1273 1884
= 1885 1065
imp 1061 1886
imp 962 1887
+ 55 984
+ 1281 1889
= 1890 991
imp 1070 1891
imp 962 1892
all 1893
+ 55 1001
+ 1290 1895
= 1896 227
imp 1080 1897
imp 996 1898
all 1899
all 1900
spec 1305 955 1306
spec 1901 54 1902
spec 1894 946 1903
spec 1888 8 1904
mp 962 1905 1054
mp 1057 1906 1161
mp 1843 1883 1907
= 888 1840
= 881 0
= 1837 1346
imp 1910 1911
imp 1345 1912
= 900 0
+ 54 900
= 1915 11
imp 1914 1916
imp 1350 1917
all 1918
spec 1360 888 1361
spec 1919 1195 1920
spec 1913 1840 1921
mp 1343 1922 1397
+ 51 1839
+ 1453 1924
+ 1452 1839
= 1926 1839
+ 1457 1844
= 1928 1844
+ 51 1844
+ 1461 1930
= 1931 1847
imp 1929 1932
imp 1059 1933
+ 1466 1852
= 1935 8
+ 51 1852
+ 1470 1937
= 1938 991
imp 1936 1939
imp 1059 1940
all 1941
+ 1476 1861
= 1943 8
+ 51 1861
+ 1480 1945
= 1946 227
imp 1944 1947
imp 1078 1948
all 1949
all 1950
+ 1013 1
+ 997 1952
+ 1953 101
= 1954 8
+ 55 1953
+ 1956 1092
= 1957 227
imp 1955 1958
imp 1078 1959
all 1960
all 1961
all 1962
spec 1108 1452 1121
spec 1963 1839 1964
spec 1951 54 1965
spec 1942 1839 1966
spec 1934 0 1967
mp 1059 1968 1127
+ 1196 955
= 1970 955
+ 1205 967
= 1972 967
+ 1510 1884
= 1974 1884
imp 1973 1975
imp 962 1976
+ 1216 984
= 1978 8
+ 1517 1889
= 1980 991
imp 1979 1981
imp 962 1982
all 1983
+ 1230 1001
= 1985 8
+ 1525 1895
= 1987 227
imp 1986 1988
imp 996 1989
all 1990
all 1991
+ 1952 101
= 1993 8
+ 51 1952
+ 1995 1019
= 1996 227
imp 1994 1997
imp 996 1998
all 1999
all 2000
all 2001
spec 1035 1196 1048
spec 2002 955 2003
spec 1992 54 2004
spec 1984 955 2005
spec 1977 8 2006
mp 962 2007 1054
+ 1312 1130
= 2009 1130
imp 1203 2010
imp 962 2011
= 2009 991
imp 1552 2013
imp 962 2014
all 2015
= 2009 227
imp 1552 2017
imp 996 2018
all 2019
all 2020
+ 1312 1019
= 2022 227
imp 1563 2023
imp 996 2024
all 2025
all 2026
all 2027
spec 1035 1 1048
spec 2028 1 2029
spec 2021 54 2030
spec 2016 1 2031
spec 2012 20 2032
mp 962 2033 1054
mp 1203 2034 1267
mp 1971 2008 2035
mp 1927 1969 2036
= 21 1924
= 8 1647
= 198 0
+ 1647 0
= 881 2041
imp 2040 2042
imp 2039 2043
= 220 0
= 900 11
imp 2045 2046
imp 40 2047
all 2048
spec 204 0 330
spec 203 21 2050
spec 2049 1453 2051
spec 2044 1924 2052
mp 1580 2053 1679
+ 1451 1198
+ 956 1197
= 2056 1839
+ 968 1206
= 2058 1844
+ 1460 1210
= 2060 1930
imp 2059 2061
imp 1203 2062
+ 985 1217
= 2064 8
+ 1469 1221
= 2066 1223
imp 2065 2067
imp 1203 2068
all 2069
+ 1002 1231
= 2071 8
+ 1479 1235
= 2073 227
imp 2072 2074
imp 1228 2075
all 2076
all 2077
+ 1492 1092
= 2079 227
imp 1491 2080
imp 1228 2081
all 2082
all 2083
all 2084
spec 1260 956 1261
spec 2085 1197 2086
spec 2078 1 2087
spec 2070 1839 2088
spec 2063 0 2089
mp 1203 2090 1267
+ 1063 1274
= 2092 1884
imp 1509 2093
imp 962 2094
+ 1072 1282
= 2096 991
imp 1516 2097
imp 962 2098
all 2099
+ 1082 1291
= 2101 227
imp 1524 2102
imp 996 2103
all 2104
all 2105
+ 1534 1019
= 2107 227
imp 1533 2108
imp 996 2109
all 2110
all 2111
all 2112
spec 1035 955 1048
spec 2113 1196 2114
spec 2106 54 2115
spec 2100 955 2116
spec 2095 8 2117
mp 962 2118 1054
mp 1507 2119 1577
mp 2057 2091 2120
= 198 1584
imp 197 2122
imp 1583 2123
= 220 11
imp 1351 2125
imp 1588 2126
all 2127
spec 1598 8 1599
spec 2128 1451 2129
spec 2124 1198 2130
mp 1581 2131 1645
mp 1342 2132 1445
subst 2040 2055 1924 2121 2133
mp 2038 2054 2134
subst 1910 1925 1840 2037 2135
mp 1909 1923 2136
subst 1838 1841 948 1908 2137
spec 207 888 330
subst 1835 1836 948 2138 2139
mp 1810 1834 2140
= 1 1452
= 1 1367
imp 1813 2143
spec 213 1 1370
spec 2144 1452 2145
= 1 1196
= 1 210
imp 1813 2148
spec 1379 1 1380
spec 2149 1196 2150
= 1 1
= 1 1376
imp 1813 2153
spec 1389 1 1390
spec 2154 1 2155
refl 1
law 2157
mp 2152 2156 2158
mp 2147 2151 2159
mp 2142 2146 2160
mp 1809 2141 2161
subst 943 1688 948 1808 2162
subst 943 948 934 1686 2163
mp 940 941 2164
intro 2165
mp 899 938 2166
= 908 21
imp 2168 83
all 2169
imp 2170 83
imp 872 2171
imp 617 2172
+ 770 0
= 2174 101
imp 2175 83
all 2176
imp 2177 83
+ 1180 0
= 2179 124
imp 2180 83
all 2181
imp 2182 83
imp 97 2183
imp 2178 2184
all 2185
= 742 101
imp 2187 83
all 2188
imp 2189 83
+ 741 20
+ 2191 0
= 2192 124
imp 2193 83
all 2194
imp 2195 83
imp 97 2196
imp 2190 2197
all 2198
all 2199
spec 133 9 330
spec 2200 0 2201
spec 2186 28 2202
spec 2173 21 2203
mp 171 2204 330
mp 867 2205 330
mp 895 2167 2206
mp 887 889 2207
intro 2208
mp 868 880 2209
intro 2210
gen 2211
gen 2212
gen 2213
mp 294 862 2214
intro 2215
s 21
+ 2217 0
= 2218 20
imp 2219 83
all 2220
imp 2221 83
imp 2222 83
= 239 8
imp 2224 83
all 2225
imp 2226 83
imp 2227 83
= 11 198
imp 2229 83
all 2230
imp 2231 83
imp 2228 2232
spec 283 11 330
spec 2233 8 2234
= 136 20
imp 2236 83
all 2237
imp 2238 83
spec 148 8 330
= 136 2217
imp 2241 83
all 2242
imp 2243 83
= 613 238
imp 2245 83
all 2246
imp 2247 83
imp 2227 621
imp 2248 2249
= 2174 20
imp 2251 83
all 2252
imp 2253 83
= 2174 8
imp 2255 83
all 2256
imp 2257 83
imp 97 2258
imp 2254 2259
all 2260
spec 114 9 330
spec 2261 12 2262
spec 2250 8 2263
spec 2242 0 330
+ 135 8
= 2266 0
+ 944 54
+ 55 2268
= 0 2217
= 2217 0
+ 54 11
+ 54 21
= 2273 0
+ 954 54
+ 51 2275
+ 944 1
+ 55 2277
+ 2276 2278
+ 2275 2277
= 2280 2268
+ 51 951
+ 55 955
+ 2282 2283
+ 55 946
= 2284 2285
imp 1057 2286
imp 962 2287
= 1060 8
= 1885 991
imp 2289 2290
imp 962 2291
all 2292
= 1890 227
imp 1070 2294
imp 996 2295
all 2296
all 2297
+ 998 101
= 2299 8
+ 1290 1019
= 2301 227
imp 2300 2302
imp 996 2303
all 2304
all 2305
all 2306
spec 1035 2275 1048
spec 2307 2277 2308
spec 2298 54 2309
spec 2293 2268 2310
spec 2288 0 2311
mp 962 2312 1054
spec 1135 8 1158
mp 962 2314 1054
mp 1059 2315 1127
mp 2281 2313 2316
= 11 2278
= 54 2276
= 21 0
+ 1194 0
= 2273 2321
imp 2320 2322
imp 1365 2323
+ 54 198
= 2325 11
imp 2040 2326
imp 1350 2327
all 2328
spec 1360 11 1361
spec 2329 2276 2330
spec 2324 2278 2331
= 54 2275
spec 1369 2275 1371
spec 1375 54 1381
mp 1383 2335 1394
mp 2333 2334 2336
mp 2319 2332 2337
+ 51 2277
+ 954 1
+ 55 2340
+ 2339 2341
+ 2277 2340
= 2343 2277
+ 51 955
+ 55 1196
+ 2345 2346
= 2347 2283
imp 1507 2348
imp 962 2349
= 1508 8
= 2092 991
imp 2351 2352
imp 962 2353
all 2354
= 2096 227
imp 1516 2356
imp 996 2357
all 2358
all 2359
+ 1001 101
= 2361 8
+ 1082 1019
= 2363 227
imp 2362 2364
imp 996 2365
all 2366
all 2367
all 2368
spec 1035 2277 1048
spec 2369 2340 2370
spec 2360 54 2371
spec 2355 2277 2372
spec 2350 0 2373
mp 962 2374 1054
spec 1551 8 1574
mp 1059 2376 1127
mp 1203 2377 1267
mp 2344 2375 2378
= 0 2341
= 8 2339
= 20 956
+ 956 0
= 21 2383
imp 93 2384
imp 2382 2385
all 1592
spec 204 8 330
spec 2387 0 2388
spec 202 2339 2389
spec 2386 2341 2390
= 0 956
= 956 0
+ 1 2277
= 1611 5
= 955 0
= 955 2
refl 2277
law 2398
subst 2397 944 8 1428 2399
subst 2396 1408 8 1410 2400
refl 2394
law 2402
subst 2395 2277 8 2401 2403
+ 0 955
= 956 2405
refl 2339
law 2407
subst 2406 51 1 1439 2408
subst 2393 2394 1402 2404 2409
subst 2393 1402 8 1403 2410
subst 2392 2339 8 2411 2408
mp 2381 2391 2412
= 0 1197
= 1197 0
+ 0 2340
= 1411 11
= 1196 0
= 1196 2
refl 2340
law 2420
subst 2419 954 1 1629 2421
subst 2418 1202 1 1416 2422
refl 2416
law 2424
subst 2417 2340 1 2423 2425
+ 0 1196
= 1197 2427
refl 2341
law 2429
subst 2428 55 0 1673 2430
subst 2415 2416 2 2426 2431
subst 2415 2 0 1651 2432
subst 2414 2341 0 2433 2430
mp 2380 2413 2434
subst 2320 2342 2278 2379 2435
mp 2318 2338 2436
subst 2274 2279 2269 2317 2437
spec 207 11 330
subst 2271 2272 2269 2438 2439
refl 12
law 2441
subst 2270 12 2269 2440 2442
+ 51 2268
+ 2444 2341
+ 2268 2340
= 2446 2268
+ 51 946
+ 2448 2346
= 2449 2285
imp 1740 2450
imp 962 2451
= 1741 8
+ 51 970
+ 2454 1274
= 2455 991
imp 2453 2456
imp 962 2457
all 2458
+ 51 1698
+ 2460 1282
= 2461 227
imp 1748 2462
imp 996 2463
all 2464
all 2465
+ 1709 101
= 2467 8
+ 51 1709
+ 2469 1019
= 2470 227
imp 2468 2471
imp 996 2472
all 2473
all 2474
all 2475
spec 1035 2268 1048
spec 2476 2340 2477
spec 2466 54 2478
spec 2459 2268 2479
spec 2452 0 2480
mp 962 2481 1054
spec 1783 8 1803
mp 1059 2483 1127
mp 1059 2484 1127
mp 2447 2482 2485
= 9 2444
+ 954 946
= 135 2488
+ 2488 0
= 2266 2490
imp 93 2491
imp 2489 2492
+ 612 20
= 2494 11
imp 197 2495
imp 1173 2496
all 2497
spec 1185 0 1186
spec 2498 2444 2499
spec 2493 2341 2500
+ 2276 2339
+ 2282 2345
= 2503 2448
imp 1057 2504
imp 1203 2505
+ 1273 1063
= 2507 1223
imp 2289 2508
imp 1203 2509
all 2510
+ 1281 1072
= 2512 227
imp 1070 2513
imp 1228 2514
all 2515
all 2516
+ 1290 1092
= 2518 227
imp 2300 2519
imp 1228 2520
all 2521
all 2522
all 2523
spec 1260 2275 1261
spec 2524 2277 2525
spec 2517 1 2526
spec 2511 2268 2527
spec 2506 0 2528
mp 1203 2529 1267
mp 2281 2530 2316
= 1192 2321
imp 197 2532
imp 1365 2533
spec 1355 2276 1362
spec 2534 2339 2535
mp 2319 2536 2337
mp 2381 2537 2412
subst 1193 2502 2444 2531 2538
subst 1190 1191 2444 2539 1448
mp 2487 2501 2540
mp 2380 2541 2434
subst 2267 2445 2269 2486 2542
subst 2267 2269 12 2443 2543
mp 13 2265 2544
intro 2545
mp 2244 2264 2546
mp 2222 2547 330
mp 2239 2240 2548
intro 2549
mp 2223 2235 2550
gen 2551
gen 2552
mp 290 2216 2553
intro 2554
imp 163 83
spec 194 0 330
spec 193 8 2557
mp 2556 2558 330
mp 171 330 2559
intro 2560
dne 2561
intro 2562
gen 2563
gen 2564
mp 284 2555 2565
intro 2566
= 20 359
imp 2568 83
imp 319 2569
imp 2570 83
imp 2571 83
all 2572
imp 2573 83
spec 2572 0 330
s 339
+ 2576 0
+ 217 101
= 2577 2578
imp 2579 83
all 2580
imp 2581 83
imp 686 171
imp 694 171
all 2584
spec 246 116 330
spec 2585 0 2586
spec 2583 20 2587
= 682 8
imp 2589 83
all 2590
imp 2591 83
= 0 2578
refl 122
law 2594
subst 2593 122 101 330 2595
= 0 339
refl 117
law 2598
subst 2597 117 8 330 2599
subst 376 8 117 2600 330
subst 2592 101 122 2596 2601
mp 2582 2588 2602
mp 266 330 2603
mp 267 2604 2600
intro 2605
mp 270 2575 2606
intro 2607
mp 2574 330 2608
intro 2609
gen 2610
mp 261 330 2611
intro 2612
dne 2613
intro 2614
imp 709 118
imp 601 150
imp 2617 83
imp 2616 2618
imp 2619 83
imp 2620 2616
= 28 217
imp 2622 83
all 2623
imp 2624 83
= 11 116
imp 2625 2626
imp 653 150
imp 2628 83
imp 2627 2629
imp 2630 83
imp 2631 2627
all 2632
spec 187 20 330
spec 2633 101 2634
spec 2621 8 2635
mp 258 2636 330
= 117 770
imp 2638 83
all 2639
imp 2640 83
= 742 8
imp 2642 83
all 2643
imp 2644 83
imp 2645 609
imp 750 2646
imp 97 334
imp 730 2648
all 2649
spec 114 101 330
spec 2650 612 2651
spec 2647 20 2652
spec 91 101 330
mp 2641 2653 2654
= 2174 9
imp 2656 83
all 2657
imp 2658 83
= 742 135
imp 2660 83
all 2661
imp 2662 83
imp 171 2645
imp 2663 2664
= 756 20
imp 2666 83
all 2667
imp 2668 83
imp 97 760
imp 2669 2670
all 2671
spec 114 612 330
spec 2672 152 2673
spec 2665 20 2674
= 742 9
imp 2676 83
all 2677
imp 2678 83
imp 609 2679
spec 142 101 330
spec 2680 0 2681
mp 262 2682 330
mp 2659 2675 2683
mp 266 2684 330
mp 2178 2655 2685
mp 121 2637 2686
mp 248 2615 2687
intro 2688
intro 2689
intro 2690
gen 2691
gen 2692
gen 2693
gen 2694
mp 280 2567 2695
intro 2696
+ 124 20
s 2698
+ 2699 0
= 2700 2698
imp 2701 83
all 2702
imp 2703 83
spec 148 29 330
+ 238 8
+ 2706 0
= 2707 2698
imp 2708 83
all 2709
imp 2710 83
= 2700 2706
imp 2712 83
all 2713
imp 2714 83
+ 122 101
s 2716
+ 2717 0
s 220
+ 2719 20
= 2718 2720
imp 2721 83
all 2722
imp 2723 83
+ 2720 0
= 2725 8
imp 2726 83
all 2727
imp 2728 83
= 2718 8
imp 2730 83
all 2731
imp 2732 83
imp 2729 2733
imp 2724 2734
+ 2578 116
s 2736
+ 2737 0
= 2738 20
imp 2739 83
all 2740
imp 2741 83
= 2738 8
imp 2743 83
all 2744
imp 2745 83
imp 97 2746
imp 2742 2747
all 2748
s 29
spec 114 2750 330
spec 2749 2218 2751
spec 2735 29 2752
+ 2750 1
= 2754 2218
spec 2713 1 330
+ 2699 1
= 2757 0
= 0 2706
= 2706 0
+ 51 947
+ 2761 1453
+ 51 971
+ 2763 1461
= 2764 976
imp 1692 2765
imp 962 2766
+ 51 1699
+ 2768 1470
= 2769 991
imp 1701 2770
imp 962 2771
all 2772
+ 51 1710
+ 2774 1480
= 2775 227
imp 1712 2776
imp 996 2777
all 2778
all 2779
+ 51 1722
+ 2781 1019
= 2782 227
imp 1724 2783
imp 996 2784
all 2785
all 2786
all 2787
spec 1035 947 1048
spec 2788 1452 2789
spec 2780 54 2790
spec 2773 947 2791
spec 2767 0 2792
mp 962 2793 1054
mp 1690 2794 1807
= 2217 2761
+ 954 971
= 238 2797
+ 2797 0
= 2706 2799
imp 93 2800
imp 2798 2801
= 2719 8
= 2720 11
imp 197 2804
imp 2803 2805
all 2806
s 919
= 2808 8
+ 2808 20
= 2810 11
imp 197 2811
imp 2809 2812
all 2813
all 2814
spec 204 2217 330
spec 2815 0 2816
spec 2807 2761 2817
spec 2802 1453 2818
= 238 0
= 2325 0
+ 1195 1924
+ 1209 1930
= 2823 2763
imp 1846 2824
imp 1203 2825
+ 1220 1937
= 2827 1223
imp 1854 2828
imp 1203 2829
all 2830
+ 1234 1945
= 2832 227
imp 1863 2833
imp 1228 2834
all 2835
all 2836
spec 1252 1839 1262
spec 2837 1 2838
spec 2831 947 2839
spec 2826 0 2840
mp 1203 2841 1267
mp 1843 2842 1907
= 2325 1346
imp 2040 2844
imp 1345 2845
+ 54 220
= 2847 11
imp 2045 2848
imp 1350 2849
all 2850
spec 1360 21 1361
spec 2851 1195 2852
spec 2846 1924 2853
mp 1343 2854 1397
mp 2038 2855 2134
subst 2821 2822 2761 2843 2856
spec 207 21 330
subst 2820 2273 2761 2857 2858
mp 2796 2819 2859
mp 1580 2860 1679
subst 2760 2762 948 2795 2861
refl 2218
law 2863
subst 2759 2218 948 2862 2864
= 2750 948
= 2699 1811
= 2757 1814
imp 1813 2868
imp 2867 2869
= 2717 8
+ 2717 1
= 2872 11
imp 1813 2873
imp 2871 2874
all 2875
= 2737 8
+ 2737 20
= 2878 11
imp 197 2879
imp 2877 2880
all 2881
all 2882
spec 204 2750 330
spec 2883 1 2884
spec 2876 948 2885
spec 2870 1687 2886
= 2699 0
+ 54 29
+ 54 2698
= 2890 0
= 29 1840
= 2698 0
= 2890 1346
imp 2893 2894
imp 1345 2895
= 2716 0
+ 54 2716
= 2898 11
imp 2897 2899
imp 1350 2900
all 2901
spec 1360 29 1361
spec 2902 1195 2903
spec 2896 1840 2904
mp 1343 2905 1397
+ 957 1198
+ 974 1210
= 2908 1847
imp 2059 2909
imp 1059 2910
+ 989 1221
= 2912 991
imp 2065 2913
imp 1059 2914
all 2915
+ 1006 1235
= 2917 227
imp 2072 2918
imp 1078 2919
all 2920
all 2921
+ 55 1489
+ 2923 1092
= 2924 227
imp 1491 2925
imp 1078 2926
all 2927
all 2928
all 2929
spec 1108 956 1121
spec 2930 1197 2931
spec 2922 54 2932
spec 2916 1839 2933
spec 2911 0 2934
mp 1059 2935 1127
mp 2057 2936 2120
+ 944 968
= 124 2938
+ 2938 0
= 2698 2940
imp 197 2941
imp 2939 2942
= 122 8
= 2716 11
imp 1351 2945
imp 2944 2946
all 2947
= 2578 8
+ 2578 20
= 2950 11
imp 197 2951
imp 2949 2952
all 2953
all 2954
spec 204 28 330
spec 2955 8 2956
spec 2948 957 2957
spec 2943 1198 2958
mp 1164 2959 1681
mp 1342 2960 1445
subst 2893 2907 1840 2937 2961
mp 2892 2906 2962
subst 2891 1841 948 1908 2963
spec 207 29 330
subst 2888 2889 948 2964 2965
mp 2866 2887 2966
mp 1809 2967 2161
subst 2758 1688 948 1808 2968
subst 2758 948 2218 2865 2969
mp 2755 2756 2970
intro 2971
mp 2715 2753 2972
+ 2719 0
= 2974 122
imp 2975 83
all 2976
imp 2977 83
+ 122 8
= 2725 2979
imp 2980 83
all 2981
imp 2982 83
imp 97 2983
imp 2978 2984
+ 2808 0
= 2986 2578
imp 2987 83
all 2988
imp 2989 83
+ 2810 0
+ 2578 8
= 2991 2992
imp 2993 83
all 2994
imp 2995 83
imp 97 2996
imp 2990 2997
all 2998
s 218
+ 3000 0
= 3001 101
imp 3002 83
all 3003
imp 3004 83
+ 3000 20
+ 3006 0
= 3007 124
imp 3008 83
all 3009
imp 3010 83
imp 97 3011
imp 3005 3012
all 3013
all 3014
spec 133 2217 330
spec 3015 28 3016
spec 2999 0 3017
spec 2985 8 3018
mp 243 3019 330
mp 163 3020 330
mp 2711 2973 3021
mp 2704 2705 3022
intro 3023
mp 2556 2558 3024
intro 3025
gen 3026
gen 3027
gen 3028
mp 247 2697 3029
intro 3030
* 350 8
+ 3032 217
* 216 8
+ 3034 116
+ 3033 3035
= 3036 0
* 218 0
+ 3038 220
+ 350 216
* 3040 8
+ 3041 919
= 3042 0
+ 70 220
* 101 8
+ 3045 919
+ 3045 0
= 3046 3047
refl 3044
law 3049
subst 3048 220 8 330 3050
+ 64 919
= 3042 3052
refl 3039
law 3054
subst 3053 218 20 330 3055
subst 3043 3044 227 3051 3056
* 0 217
* 0 216
+ 101 116
+ 3059 3060
+ 3058 3061
= 0 3042
+ 3058 3059
+ 3064 3060
* 8 216
* 8 350
+ 3066 3067
+ 3068 0
+ 3067 0
+ 3066 3070
= 3069 3071
* 20 350
+ 3073 8
+ 3074 0
+ 3073 11
= 3075 3076
all 3077
spec 26 3058 330
spec 3078 3059 3079
spec 3072 3060 3080
+ 3064 220
+ 3068 919
= 3083 3069
+ 0 217
= 359 3085
spec 18 116 330
spec 3086 101 3087
refl 3082
law 3089
subst 3084 220 3060 3088 3090
+ 0 919
= 3042 3092
= 3041 0
+ 217 216
* 3095 0
+ 216 350
* 3097 8
= 3098 0
+ 224 222
+ 3034 3032
= 3101 0
+ 3058 222
+ 3066 3032
+ 3066 0
= 3104 3105
* 350 0
* 0 350
= 3107 3108
spec 66 216 330
spec 3109 0 3110
refl 3103
law 3112
subst 3106 222 3059 3111 3113
+ 0 3032
= 3101 3115
= 222 3059
spec 66 217 330
spec 3117 0 3118
refl 3100
law 3120
subst 3116 224 3058 3119 3121
subst 3102 3103 3064 3114 3122
* 3097 0
+ 222 3107
= 3124 3125
* 393 0
+ 3107 59
= 3127 3128
all 3129
spec 80 217 330
spec 3130 216 3131
spec 3126 0 3132
subst 3099 3100 3064 3123 3133
= 3041 64
+ 0 350
= 351 3136
spec 18 216 330
spec 3137 217 3138
refl 3038
law 3140
subst 3135 218 3095 3139 3141
subst 3094 3096 3064 3134 3142
subst 3093 3038 3064 3143 3055
subst 3043 3082 3065 3091 3144
subst 3043 3065 3062 3081 3145
subst 3063 3039 3062 3146 3055
+ 3059 116
+ 3058 101
+ 3148 3149
+ 3067 217
+ 3066 116
+ 3151 3152
= 3153 0
+ 3058 3060
+ 3059 3155
+ 3067 3105
= 3157 3071
* 20 387
+ 3159 11
+ 3159 0
+ 8 3161
= 3160 3162
all 3163
spec 37 3059 330
spec 3164 3058 3165
spec 3158 3060 3166
+ 116 3149
+ 3059 3168
+ 217 3152
+ 3067 3170
= 3171 3070
= 3170 0
+ 3058 220
+ 3066 919
= 3175 3105
refl 3174
law 3177
subst 3176 220 3060 3088 3178
+ 217 3105
+ 3066 359
= 3180 3181
+ 216 11
+ 8 308
= 3183 3184
all 3185
spec 37 116 330
spec 3186 3058 3187
spec 3182 101 3188
subst 3173 3174 3155 3179 3189
refl 3169
law 3191
subst 3172 3168 3155 3190 3192
+ 3151 0
+ 3067 359
= 3194 3195
+ 3159 8
+ 3197 0
= 3198 3160
all 3199
spec 26 3059 330
spec 3200 116 3201
spec 3196 3149 3202
subst 3154 3169 3156 3193 3203
subst 3154 3156 3062 3167 3204
+ 3148 225
+ 3151 3035
= 3207 3194
+ 0 116
= 3035 3209
refl 225
law 3211
subst 3210 224 3058 3119 3212
refl 3206
law 3214
subst 3208 225 3149 3213 3215
+ 0 3035
= 3036 3217
= 3033 3085
refl 223
law 3220
subst 3219 222 3059 3111 3221
refl 226
law 3223
subst 3218 223 3148 3222 3224
subst 3037 3206 3150 3216 3225
subst 3037 3150 3062 3205 3226
subst 3037 3062 3039 3147 3227
subst 3037 3039 227 3057 3228
intro 3229
intro 3230
gen 3231
gen 3232
gen 3233
gen 3234
gen 3235
gen 3236
gen 3237
mp 237 3031 3238
intro 3239
+ 963 8
= 0 3241
= 3241 0
spec 6 0 330
= 3241 16
refl 210
law 3246
subst 3245 209 1 1418 3247
subst 3243 5 0 3244 3248
subst 3242 210 0 3249 3247
subst 197 0 210 3250 330
intro 3251
gen 3252
gen 3253
gen 3254
mp 215 3240 3255
intro 3256
= 9 0
+ 0 54
spec 18 0 330
spec 17 54 3260
+ 8 54
= 0 3262
= 3262 0
s 2
s 1408
= 3266 152
refl 3265
law 3268
subst 3267 2 0 1651 3269
addS 0 1
law 3271
subst 3264 3265 152 3270 3272
refl 3259
law 3274
subst 3263 3259 152 3273 3275
subst 3258 3259 206 3261 3276
gen 3277
mp 208 3257 3278
intro 3279
+ 8 20
+ 20 101
= 3282 28
refl 3281
law 3284
subst 3283 20 0 330 3285
+ 0 101
= 220 3287
refl 198
law 3289
subst 3288 101 8 330 3290
subst 2045 3281 11 3286 3291
intro 3292
intro 3293
gen 3294
gen 3295
gen 3296
gen 3297
mp 205 3280 3298
intro 3299
= 0 8
imp 3301 83
spec 174 0 330
spec 173 8 3303
imp 110 83
= 11 101
imp 3306 83
all 3307
imp 3308 83
imp 3305 3309
spec 165 8 330
spec 3310 0 3311
mp 159 3312 330
mp 163 3304 3313
imp 197 110
spec 99 8 330
spec 3315 0 3316
refl 0
law 3318
subst 3301 0 8 330 3319
mp 93 3317 3320
mp 97 330 3321
intro 3322
mp 3302 3314 3323
intro 3324
gen 3325
gen 3326
mp 195 3300 3327
intro 3328
mp 180 330 330
intro 3330
intro 3331
mp 183 330 3332
intro 3333
dne 3334
mp 179 3335 330
intro 3336
intro 3337
gen 3338
gen 3339
gen 3340
mp 188 3329 3341
intro 3342
spec 157 0 330
mp 151 3344 330
spec 2176 0 330
+ 770 8
= 3347 0
= 0 101
= 0 122
refl 124
law 3351
subst 3350 124 20 330 3352
refl 20
law 3354
subst 3349 20 124 3353 3355
= 3347 117
subst 663 8 152 330 665
+ 54 3287
+ 101 152
+ 116 9
= 0 3361
= 3361 0
+ 101 206
+ 116 1191
= 3365 0
+ 54 102
+ 116 8
+ 54 3368
= 3369 206
= 117 3209
spec 18 101 330
spec 3371 0 3372
refl 3367
law 3374
subst 3370 102 3287 3373 3375
+ 116 206
+ 54 117
= 3377 3378
+ 217 11
+ 8 359
= 3380 3381
all 3382
spec 37 101 330
spec 3383 54 3384
spec 3379 0 3385
subst 3366 3367 3359 3376 3386
= 3361 117
refl 3360
law 3389
subst 3388 152 206 3277 3390
subst 3363 3364 3359 3387 3391
subst 3362 3360 3359 3392 3390
+ 1146 0
+ 54 116
+ 3395 8
= 3396 0
+ 3395 0
= 3398 3378
+ 1191 0
= 3400 2272
all 3401
spec 26 54 330
spec 3402 101 3403
spec 3399 0 3404
subst 3397 3367 3359 3376 3405
= 3347 16
= 770 0
+ 101 54
spec 3371 54 3372
+ 116 54
= 0 3411
= 3411 0
+ 101 1
s 3414
+ 116 1
s 3416
= 3417 152
add0 101
law 3419
refl 3415
law 3421
subst 3418 3414 101 3420 3422
addS 101 1
law 3424
subst 3413 3415 612 3423 3425
refl 3409
law 3427
subst 3412 3409 612 3426 3428
subst 3408 3409 1146 3410 3429
refl 613
law 3431
subst 3407 612 1146 3430 3432
subst 3348 3394 3359 3406 3433
subst 3348 3359 3360 3393 3434
subst 3357 152 8 3358 3435
subst 3348 124 20 3356 3436
mp 614 3346 3437
intro 3438
mp 2178 330 3439
intro 3440
gen 3441
mp 155 3345 3442
intro 3443
dne 3444
mp 617 330 3445
intro 3446
= 101 102
subst 3301 0 1 330 3319
= 0 3414
refl 1615
law 3451
subst 3450 1615 20 1617 3452
subst 3448 1 0 3449 3453
subst 1351 28 8 330 3454
mp 40 330 3455
intro 3456
dne 3457
mp 617 330 3458
intro 3459
mp 151 3447 3460
intro 3461
dne 3462
mp 617 330 3463
intro 3464
gen 3465
mp 96 330 3466
intro 3467
dne 3468
intro 3469
intro 3470
gen 3471
gen 3472
mp 175 3343 3473
intro 3474
= 11 135
imp 3476 83
all 3477
imp 3478 83
imp 281 3479
all 3480
imp 165 3481
all 3482
imp 86 83
= 11 1
imp 3485 83
all 3486
imp 3487 83
imp 3484 3488
all 3489
ind 165
mp 86 330 809
intro 3492
dne 3493
intro 3494
gen 3495
mp 3490 3491 3496
= 28 612
imp 3498 83
all 3499
imp 3500 83
= 11 770
imp 3502 83
all 3503
imp 3504 83
spec 142 0 330
spec 141 20 3506
imp 262 83
imp 2626 83
all 3509
imp 3510 83
imp 3508 3511
spec 3512 0 330
imp 262 2659
spec 142 20 330
spec 3514 0 3515
mp 110 3516 330
subst 2258 152 8 3358 3517
mp 617 330 3518
intro 3519
mp 3305 3513 3520
mp 3309 3507 3521
subst 3505 152 8 3358 3522
mp 3501 330 3523
intro 3524
gen 3525
mp 155 3345 3526
intro 3527
dne 3528
mp 3479 330 3529
intro 3530
= 11 612
imp 3532 83
all 3533
imp 3534 83
spec 86 9 330
subst 3535 1 0 3449 3536
mp 3479 330 3537
intro 3538
mp 151 3531 3539
intro 3540
dne 3541
intro 3542
gen 3543
intro 3544
gen 3545
mp 3483 3497 3546
mp 166 3475 3547
intro 3548
= 152 1
imp 3550 83
= 9 152
imp 3552 83
all 3553
imp 3554 83
imp 3551 3555
imp 157 3556
all 3557
imp 2152 83
= 1 152
imp 3560 83
all 3561
imp 3562 83
imp 3559 3563
ind 157
mp 2152 330 2158
intro 3566
dne 3567
intro 3568
mp 3564 3565 3569
= 152 152
spec 3553 0 330
refl 152
law 3573
mp 3571 3572 3574
intro 3575
intro 3576
intro 3577
gen 3578
mp 3558 3570 3579
mp 158 3549 3580
intro 3581
nz 0
law 3583
+ 8 152
= 3585 1408
+ 0 9
= 3587 2
= 9 1
imp 3588 3589
+ 0 135
= 3591 16
= 135 8
imp 3592 3593
all 3594
spec 49 152 330
spec 3595 1 3596
spec 3590 8 3597
+ 20 9
= 3599 0
= 0 1615
refl 1408
law 3602
subst 3601 1408 8 1410 3603
subst 2267 8 1408 3604 330
+ 54 16
= 0 2266
+ 1192 8
= 3608 0
= 2273 206
= 28 45
spec 18 8 330
spec 3611 0 3612
refl 2272
law 3614
subst 3610 11 16 3613 3615
+ 1192 0
+ 54 28
= 3617 3618
spec 3402 8 3403
spec 3619 0 3620
subst 3609 2272 3606 3616 3621
= 2266 16
spec 3611 54 3612
+ 20 54
= 0 3625
= 3625 0
s 1615
= 3628 152
refl 3266
law 3630
subst 3629 1408 8 1410 3631
addS 8 1
law 3633
subst 3627 3266 9 3632 3634
refl 3262
law 3636
subst 3626 3262 9 3635 3637
subst 1190 3262 1191 3624 3638
refl 10
law 3640
subst 3623 9 1191 3639 3641
subst 2267 3400 3606 3622 3642
subst 3607 10 3606 3643 3641
+ 8 206
+ 20 1191
= 3646 0
+ 20 206
= 3648 3618
+ 101 11
+ 8 102
= 3650 3651
all 3652
spec 37 8 330
spec 3653 54 3654
spec 3649 0 3655
subst 3647 2272 3606 3616 3656
= 3599 28
refl 3585
law 3659
subst 3658 152 206 3277 3660
subst 3600 3645 3606 3657 3661
subst 3600 3606 10 3644 3662
subst 3600 10 1408 3605 3663
mp 3586 3598 3664
mp 3550 3584 3665
mp 83 330 3666
intro 3667
gen 3668
mp 146 330 3669
intro 3670
dne 3671
intro 3672
gen 3673
mp 149 3582 3674
intro 3675
= 613 135
imp 3677 83
all 3678
imp 3679 83
spec 3678 0 330
+ 612 8
= 3682 152
= 0 124
refl 28
law 3685
subst 3684 28 8 330 3686
subst 663 8 28 3687 665
= 3682 0
+ 54 45
s 28
s 124
= 0 3692
= 3692 0
+ 45 54
+ 8 101
+ 3696 54
= 3697 0
+ 0 1192
= 3645 2272
spec 37 0 330
spec 36 54 3701
spec 3700 20 3702
+ 0 3625
+ 8 3409
= 3705 11
= 102 3287
spec 18 20 330
spec 3707 54 3708
refl 3704
law 3710
subst 3706 3625 1192 3709 3711
+ 3696 0
= 3713 3651
spec 26 0 330
spec 25 20 3715
spec 3714 54 3716
subst 3698 3704 3699 3712 3717
subst 3698 3699 3690 3703 3718
s 45
= 0 3697
+ 45 1
s 3722
+ 3696 1
s 3724
= 3725 152
add0 45
law 3727
refl 3723
law 3729
subst 3726 3722 45 3728 3730
addS 45 1
law 3732
subst 3698 3723 3720 3731 3733
refl 3695
law 3735
subst 3721 3695 3720 3734 3736
= 3692 152
spec 3707 0 3708
refl 3691
law 3740
subst 3738 28 45 3739 3741
subst 3694 3720 3695 3737 3742
subst 3694 3695 3690 3719 3743
subst 3693 3691 3690 3744 3741
+ 1146 8
= 3746 0
+ 54 124
= 3748 206
refl 3618
law 3750
subst 3749 28 45 3739 3751
= 3394 3367
spec 3402 20 3403
spec 3753 0 3754
subst 3747 3618 3690 3752 3755
= 3682 16
= 612 0
= 0 3409
= 3409 0
= 3415 152
refl 3628
law 3762
subst 3761 1615 20 1617 3763
addS 20 1
law 3765
subst 3760 3628 135 3764 3766
refl 3625
law 3768
subst 3759 3625 135 3767 3769
subst 3758 3625 1192 3709 3770
refl 136
law 3772
subst 3757 135 1192 3771 3773
subst 3689 3617 3690 3756 3774
subst 3689 3690 3691 3745 3775
subst 3683 28 8 3688 3776
mp 137 3681 3777
intro 3778
mp 3680 330 3779
intro 3780
gen 3781
mp 96 330 3782
intro 3783
dne 3784
intro 3785
gen 3786
gen 3787
mp 143 3676 3788
intro 3789
+ 2578 0
= 3791 122
imp 3792 83
all 3793
imp 3794 83
+ 676 0
= 3796 2578
imp 3797 83
all 3798
imp 3799 83
+ 2578 11
= 3801 122
spec 3798 11 330
+ 676 21
= 3804 3287
= 0 217
= 0 356
refl 339
law 3808
subst 3807 339 116 330 3809
refl 116
law 3811
subst 3806 116 339 3810 3812
+ 356 0
= 3804 3814
= 0 3368
refl 102
law 3817
subst 3816 102 20 330 3818
subst 3349 20 102 3819 3355
= 3804 0
+ 101 217
+ 8 3822
+ 0 3823
+ 339 102
+ 356 3368
= 0 3826
= 3826 0
+ 8 217
+ 3829 3287
+ 20 216
+ 8 116
+ 3831 3832
= 3833 0
+ 0 3822
+ 8 3835
spec 3653 0 3654
spec 35 3822 3837
+ 217 3287
+ 8 3839
+ 216 3832
+ 20 3841
= 3842 28
= 3841 0
+ 0 2578
+ 8 676
= 3846 11
+ 0 216
= 308 3848
spec 18 217 330
spec 3849 101 3850
refl 3845
law 3852
subst 3847 2578 3822 3851 3853
+ 350 11
+ 8 351
= 3855 3856
all 3857
spec 37 217 330
spec 3858 0 3859
spec 3185 101 3860
subst 3844 3845 3835 3854 3861
refl 3840
law 3863
subst 3843 3839 3835 3862 3864
+ 3831 0
+ 20 308
= 3866 3867
= 863 3650
all 3869
spec 26 8 330
spec 3870 217 3871
spec 3868 3287 3872
subst 3834 3840 3836 3865 3873
subst 3834 3836 3824 3838 3874
+ 3829 102
+ 3831 3368
= 3877 3866
refl 3876
law 3879
subst 3878 102 3287 3373 3880
+ 0 3368
= 3826 3882
spec 3849 8 3850
refl 3825
law 3885
subst 3883 339 3829 3884 3886
subst 3828 3876 3830 3881 3887
subst 3828 3830 3824 3875 3888
subst 3827 3825 3824 3889 3886
+ 3822 16
+ 116 216
+ 3892 3281
= 3893 0
+ 0 3829
+ 101 3895
+ 8 3831
+ 116 3897
= 3898 0
+ 101 3829
+ 0 3900
+ 116 3831
+ 8 3902
= 3903 11
+ 116 28
+ 20 117
= 3905 3906
spec 3383 8 3384
spec 3907 217 3908
refl 3901
law 3910
subst 3904 3900 3823 3909 3911
+ 116 11
+ 8 117
= 3913 3914
spec 3383 0 3384
spec 3915 3829 3916
subst 3899 3901 3824 3912 3917
+ 217 16
+ 101 3919
+ 216 3281
+ 116 3921
= 3922 117
= 3921 0
+ 0 339
+ 8 356
= 3926 11
refl 3925
law 3928
subst 3927 339 3829 3884 3929
spec 3185 8 3860
subst 3924 3925 3895 3930 3931
refl 3920
law 3933
subst 3923 3919 3895 3932 3934
+ 3892 0
+ 116 308
= 3936 3937
+ 339 0
= 3939 3380
all 3940
spec 26 101 330
spec 3941 217 3942
spec 3938 16 3943
subst 3894 3920 3896 3935 3944
subst 3894 3896 3824 3918 3945
+ 3822 11
+ 3892 21
= 3948 3936
refl 3947
law 3950
subst 3949 11 16 3613 3951
= 3804 888
refl 3801
law 3954
subst 3953 2578 3822 3851 3955
subst 3821 3947 3891 3952 3956
subst 3821 3891 3824 3946 3957
subst 3821 3824 3825 3890 3958
subst 3815 102 20 3820 3959
subst 3805 339 116 3813 3960
mp 3802 3803 3961
intro 3962
mp 3800 330 3963
intro 3964
gen 3965
mp 105 330 3966
intro 3967
dne 3968
mp 3795 330 3969
intro 3970
gen 3971
mp 120 330 3972
intro 3973
dne 3974
intro 3975
intro 3976
gen 3977
gen 3978
gen 3979
gen 3980
mp 134 3790 3981
intro 3982
= 117 20
imp 3984 83
all 3985
imp 3986 83
= 359 101
imp 3988 83
all 3989
imp 3990 83
= 3913 20
spec 3989 11 330
+ 217 21
= 3994 0
= 3994 16
= 0 116
= 0 467
refl 3368
law 3999
subst 3998 3368 101 330 4000
refl 101
law 4002
subst 3997 101 3368 4001 4003
+ 0 3832
+ 3368 0
+ 467 8
= 0 4007
= 4007 0
+ 3832 0
+ 20 217
+ 4011 8
= 4012 0
+ 8 3209
spec 35 116 3837
+ 20 339
= 4016 28
spec 3086 0 3087
refl 3914
law 4019
subst 4017 117 3209 4018 4020
+ 4011 0
+ 20 359
= 4022 4023
spec 3870 116 3871
spec 4024 0 4025
subst 4013 3914 4014 4021 4026
subst 4013 4014 4005 4015 4027
= 4007 16
spec 3086 8 3087
refl 4006
law 4031
subst 4029 3368 3832 4030 4032
subst 4009 4010 4005 4028 4033
subst 4008 4006 4005 4034 4032
+ 116 16
+ 217 3281
= 4037 0
+ 8 467
= 4039 11
refl 3882
law 4041
subst 4040 3368 3832 4030 4042
spec 3186 0 3187
spec 3382 8 4044
subst 4038 3882 4005 4043 4045
= 3994 359
refl 3913
law 4048
subst 4047 11 16 3613 4049
subst 3995 4036 4005 4046 4050
subst 3995 4005 4006 4035 4051
subst 3996 3368 101 4004 4052
subst 3995 102 20 3820 4053
mp 3992 3993 4054
intro 4055
mp 3991 330 4056
intro 4057
gen 4058
mp 105 330 4059
intro 4060
dne 4061
mp 3987 330 4062
intro 4063
gen 4064
mp 105 330 4065
intro 4066
dne 4067
intro 4068
intro 4069
gen 4070
gen 4071
gen 4072
mp 115 3983 4073
intro 4074
= 1408 0
spec 95 1 330
= 1615 0
subst 4078 8 0 330 1410
mp 4076 4077 4079
intro 4080
intro 4081
gen 4082
gen 4083
mp 100 4075 4084
intro 4085
= 3259 152
spec 89 54 330
= 0 9
subst 4089 152 206 3277 3574
subst 3264 206 152 4090 3261
mp 4087 4088 4091
intro 4092
gen 4093
mp 92 4086 4094
intro 4095
spec 84 0 330
mp 6 4097 3244
intro 4098
gen 4099
mp 87 4096 4100
intro 4101
* 198 8
= 4103 0
* 0 21
* 8 198
= 4106 0
* 0 20
+ 4108 64
* 8 101
* 8 20
+ 4110 4111
= 4112 0
+ 70 64
+ 3045 4111
= 4115 3047
spec 66 0 330
spec 65 8 4117
refl 4114
law 4119
subst 4116 64 59 4118 4120
+ 0 4111
= 4112 4122
spec 65 20 4117
refl 4109
law 4125
subst 4123 4108 70 4124 4126
subst 4113 4114 77 4121 4127
* 8 102
+ 4110 59
= 4129 4130
spec 74 0 330
spec 73 20 4132
spec 4131 8 4133
subst 4107 4109 77 4128 4134
* 198 0
* 0 198
= 4136 4137
spec 66 21 330
spec 4138 0 4139
subst 4104 4105 77 4135 4140
gen 4141
gen 4142
gen 4143
mp 81 4102 4144
intro 4145
* 20 3585
* 20 152
+ 69 4148
= 4147 4149
imp 72 4150
all 4151
* 8 2
* 8 1
+ 59 4154
= 4153 4155
ind 72
* 20 1408
= 4158 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4162 4163
* 20 1
= 0 4165
mul0 8
law 4167
refl 4154
law 4169
subst 4166 4154 1 4168 4170
refl 4161
law 4172
subst 4164 1 4154 4171 4173
= 0 4162
add0 59
law 4176
subst 4175 4161 59 4177 4173
subst 4160 4161 4155 4174 4178
= 4158 70
refl 4153
law 4181
subst 4180 2 0 1651 4182
subst 4159 59 4155 4179 4183
mp 4156 4157 4184
* 101 3599
= 4186 0
* 20 12
* 101 2217
= 4189 0
+ 68 20
* 101 21
+ 4192 101
= 4193 0
+ 71 20
* 101 20
+ 4196 3045
+ 4197 101
= 4198 0
+ 70 20
+ 69 4200
+ 3045 101
+ 4196 4202
+ 4196 0
= 4203 4204
* 101 9
= 0 4206
mulS 20 0
law 4208
refl 4148
law 4210
subst 4207 4148 4200 4209 4211
refl 4201
law 4213
subst 4205 4200 4148 4212 4214
+ 4197 0
+ 4196 3047
= 4216 4217
* 116 101
+ 4219 8
+ 4220 0
+ 4219 11
= 4221 4222
all 4223
spec 26 69 330
spec 4224 70 4225
spec 4218 20 4226
subst 4199 4201 4149 4215 4227
= 4193 3287
refl 4191
law 4230
subst 4229 68 71 330 4231
subst 4194 4195 4149 4228 4232
mulS 20 11
law 4234
subst 4190 4191 4149 4233 4235
* 101 0
= 4186 4237
addS 8 0
law 4239
refl 4147
law 4241
subst 4238 3585 12 4240 4242
subst 4187 4188 4149 4236 4243
intro 4244
gen 4245
mp 4152 4185 4246
gen 4247
gen 4248
mp 75 4146 4249
intro 4250
* 8 152
* 152 8
= 4252 4253
imp 65 4254
all 4255
* 0 1
= 4257 51
ind 65
= 4154 0
= 0 954
refl 51
law 4262
subst 4261 51 1 1439 4263
mul0 0
law 4265
subst 4260 1 51 4264 4266
mp 4258 4259 4267
* 20 9
= 4269 0
+ 59 8
+ 69 20
= 4272 0
+ 64 8
* 9 20
= 0 4275
spec 62 0 330
spec 61 8 4277
refl 4253
law 4279
subst 4276 4253 4274 4278 4280
= 4272 45
refl 4271
law 4283
subst 4282 59 64 330 4284
subst 4273 4274 4253 4281 4285
mulS 8 0
law 4287
subst 4270 4271 4253 4286 4288
intro 4289
gen 4290
mp 4256 4268 4291
gen 4292
mp 67 4251 4293
intro 4294
* 9 152
+ 4252 152
= 4296 4297
imp 61 4298
all 4299
* 152 1
+ 4257 1
= 4301 4302
ind 61
* 9 1
= 4305 0
+ 4154 1
= 0 4307
add0 4257
law 4309
refl 4302
law 4311
subst 4308 4302 4257 4310 4312
= 0 4154
refl 4257
law 4315
subst 4314 4257 1 4266 4316
subst 1813 4257 4302 4313 4317
mul0 152
law 4319
subst 4306 1 4302 4318 4320
mp 4303 4304 4321
* 135 9
= 4323 0
+ 58 9
* 135 8
+ 4326 135
= 4327 0
+ 60 9
+ 69 8
+ 4330 135
= 4331 0
+ 60 8
s 4333
+ 4330 20
s 4335
= 4336 0
+ 4271 0
s 4338
+ 4272 8
s 4340
= 4341 0
+ 4271 152
+ 4272 9
= 4344 3587
= 0 4269
refl 4252
law 4347
subst 4346 4252 4271 4288 4348
refl 4343
law 4350
subst 4345 4271 4252 4349 4351
= 0 4344
addS 4271 0
law 4354
subst 4353 4343 4339 4355 4351
subst 4342 4343 4297 4352 4356
= 4336 152
+ 4330 0
+ 4163 8
= 4359 4360
+ 4196 8
+ 4362 0
+ 4204 8
= 4363 4364
all 4365
spec 32 59 330
spec 4366 0 4367
spec 4361 8 4368
refl 4334
law 4370
subst 4358 4333 4338 4369 4371
subst 4337 4339 4297 4357 4372
addS 60 8
law 4374
subst 4332 4334 4297 4373 4375
= 4327 3591
refl 4325
law 4378
subst 4377 58 60 330 4379
subst 4328 4329 4297 4376 4380
mulS 9 0
law 4382
subst 4324 4325 4297 4381 4383
intro 4384
gen 4385
mp 4300 4322 4386
gen 4387
mp 63 4295 4388
intro 4389
* 54 152
= 4391 152
imp 56 4392
all 4393
* 54 1
= 4395 1
ind 56
mul0 54
law 4398
mp 4396 4397 4399
* 54 9
= 4401 0
= 2268 0
s 1130
s 2277
= 4405 0
s 55
s 944
= 4408 152
refl 4407
law 4410
subst 4409 55 0 330 4411
= 4405 152
add0 55
law 4414
refl 4404
law 4416
subst 4413 1130 55 4415 4417
subst 4406 4407 152 4412 4418
addS 55 1
law 4420
subst 4403 4404 152 4419 4421
mulS 54 0
law 4423
subst 4402 1132 152 4422 4424
intro 4425
gen 4426
mp 4394 4400 4427
mp 57 4390 4428
intro 4429
* 1 152
= 4431 1
imp 52 4432
all 4433
* 1 1
= 4435 1
ind 52
mul0 1
law 4438
mp 4436 4437 4439
* 1 9
= 4441 0
= 2340 0
add0 51
law 4444
subst 4443 51 1 330 4445
mulS 1 0
law 4447
subst 4442 1312 1 4446 4448
intro 4449
gen 4450
mp 4434 4440 4451
mp 53 4430 4452
intro 4453
= 102 28
= 101 20
imp 4455 4456
= 117 11
imp 4458 1588
all 4459
spec 43 20 330
spec 4460 8 4461
spec 4457 0 4462
= 3696 0
spec 17 8 3260
subst 4464 16 11 4465 330
subst 1168 45 11 4466 3739
mp 39 4463 4467
intro 4468
gen 4469
gen 4470
gen 4471
mp 50 4454 4472
intro 4473
+ 20 152
= 4475 3585
imp 4476 40
imp 41 4477
all 4478
= 1408 2
imp 4480 93
ind 41
subst 4078 2 0 1651 330
subst 197 1408 0 4483 3604
intro 4484
mp 4481 4482 4485
= 3691 12
inj 28 11
law 4488
+ 101 9
= 4490 0
subst 4491 3585 12 4240 330
= 0 4490
addS 20 0
law 4494
refl 4475
law 4496
subst 4493 4475 3691 4495 4497
subst 3694 4475 12 4492 4498
mp 4487 4489 4499
mp 39 330 4500
intro 4501
intro 4502
gen 4503
mp 4479 4486 4504
gen 4505
gen 4506
mp 44 4474 4507
intro 4508
+ 101 21
= 4510 0
+ 198 8
= 4512 0
+ 3281 0
+ 3282 0
+ 20 102
= 4515 4516
spec 3870 20 3871
spec 4517 0 4518
= 4512 16
spec 3707 8 3708
refl 22
law 4522
subst 4520 21 3281 4521 4523
subst 4513 4514 34 4519 4524
= 0 4512
+ 198 0
+ 101 28
= 4527 4528
= 4006 3913
all 4530
spec 26 20 330
spec 4531 8 4532
spec 4529 0 4533
subst 4526 22 23 4534 4523
subst 4511 22 34 4525 4535
gen 4536
gen 4537
gen 4538
mp 38 4509 4539
intro 4540
+ 20 16
= 0 2698
spec 4531 0 4532
spec 3869 8 4544
refl 29
law 4546
subst 4543 29 4542 4545 4547
= 4510 102
refl 23
law 4550
subst 4549 11 16 3613 4551
subst 4511 4542 29 4548 4552
subst 4513 23 29 4553 4534
gen 4554
gen 4555
gen 4556
mp 33 4541 4557
intro 4558
+ 21 152
+ 20 3585
= 4560 4561
imp 24 4562
all 4563
+ 11 1
+ 8 2
= 4565 4566
ind 24
+ 21 1
= 4569 0
= 21 28
= 0 1408
refl 2
law 4573
subst 4572 2 0 1651 4574
refl 11
law 4576
subst 4571 0 2 4575 4577
add0 11
law 4579
subst 4570 11 4566 4578 4580
mp 4567 4568 4581
+ 198 9
= 4583 0
s 22
s 4512
= 4586 0
s 23
s 4510
= 4589 0
+ 20 12
+ 101 2217
= 4592 102
= 0 3599
subst 4594 3585 12 4240 3660
refl 4591
law 4596
subst 4593 12 3585 4595 4597
= 0 4592
addS 20 11
law 4600
subst 4599 4591 4588 4601 4597
subst 4590 4591 4561 4598 4602
= 4586 152
refl 4585
law 4605
subst 4604 22 23 330 4606
subst 4587 4588 4561 4603 4607
addS 21 0
law 4609
subst 4584 4585 4561 4608 4610
intro 4611
gen 4612
mp 4564 4582 4613
gen 4614
gen 4615
mp 27 4559 4616
intro 4617
+ 152 8
= 3585 4619
imp 17 4620
all 4621
= 2 5
ind 17
= 0 1402
refl 5
law 4626
subst 4625 5 0 3244 4627
subst 4076 0 5 4628 1651
mp 4623 4624 4629
s 16
+ 9 20
= 0 4632
spec 14 0 330
spec 13 8 4634
refl 4619
law 4636
subst 4633 4619 4631 4635 4637
= 2217 152
subst 4639 11 16 330 2442
subst 2271 4631 4619 4638 4640
subst 3600 12 4619 4641 4240
intro 4642
gen 4643
mp 4622 4630 4644
gen 4645
mp 19 4618 4646
intro 4647
+ 9 152
s 3585
= 4649 4650
imp 13 4651
all 4652
+ 152 1
= 4654 3265
ind 13
+ 9 1
= 4657 0
subst 3552 0 2 4575 3574
add0 152
law 4660
subst 4658 152 3265 4659 4661
mp 4655 4656 4662
+ 135 9
= 4664 0
s 10
s 2266
= 4667 0
s 12
s 2217
= 4670 152
refl 4669
law 4672
subst 4671 12 3585 4595 4673
= 4667 152
refl 4666
law 4676
subst 4675 10 12 330 4677
subst 4668 4669 4650 4674 4678
addS 9 0
law 4680
subst 4665 4666 4650 4679 4681
intro 4682
gen 4683
mp 4653 4663 4684
gen 4685
mp 15 4648 4686
intro 4687
+ 1 152
= 4689 152
imp 6 4690
all 4691
ind 6
mp 1203 4693 1416
+ 1 9
= 4695 0
s 5
s 1402
= 4698 152
refl 4697
law 4700
subst 4699 5 0 330 4701
addS 1 0
law 4703
subst 4696 4697 152 4702 4704
intro 4705
gen 4706
mp 4692 4694 4707
mp 7 4688 4708
intro 4709
gen 1651
mp 4 4710 4711"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 7 result1
    (link Peanis.Theory.pa target part1.rest 3 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = n2) → False)) → False) → ((n0 + n4) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = n0) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → (((((((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((n5 = (n0 + n6)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((n5 = (n0 + n6)) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((n5 = (n0 + n6)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((n5 = (n0 + n6)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (n3 = 0))) → ((((∃ n6 : Nat, ((n0 + n6) = n2)) → ((n0 + n4) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n0)) → (n4 = 0))) → ((∃ n6 : Nat, ((n2 + n6) = n1)) → ((((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (n5 = (n0 + n6)))) ∧ (∃ n6 : Nat, (((Nat.succ n5) + n6) = n2))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (n5 = (n0 + n6))))) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (n5 = (n0 + n6)))) → ((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (n5 = (n0 + n6)))) ∧ (∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)))))))))))))) :=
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
