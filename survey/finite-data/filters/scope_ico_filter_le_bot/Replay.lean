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
  peanis_table% "v n5
v n0
+ 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 3 9
v n3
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
v n1
s 25
+ 26 1
= 27 3
imp 28 5
all 29
imp 30 5
= 25 2
imp 32 5
imp 31 33
imp 34 5
imp 35 5
all 36
imp 37 5
+ 9 1
= 39 0
imp 40 5
all 41
imp 42 5
= 39 25
imp 44 5
all 45
imp 46 5
imp 43 47
imp 38 48
imp 24 49
all 50
all 51
all 52
all 53
all 54"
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
imp 171 83
imp 196 163
all 197
all 198
= 101 8
= 20 0
+ 101 20
= 202 11
imp 201 203
imp 200 204
all 205
all 206
all 207
all 208
+ 54 0
= 152 210
all 211
* 1 20
+ 213 0
= 8 214
imp 93 215
all 216
all 217
all 218
v n6
v n5
+ 220 221
= 222 20
+ 116 101
= 224 8
* 220 0
+ 226 116
* 221 0
+ 228 101
+ 227 229
+ 70 8
= 230 231
imp 225 232
imp 223 233
all 234
all 235
all 236
all 237
all 238
all 239
all 240
= 28 21
imp 242 83
all 243
imp 244 83
all 245
all 246
s 202
+ 248 0
= 249 124
imp 250 83
all 251
imp 252 83
imp 171 253
all 254
all 255
all 256
imp 184 181
all 258
all 259
all 260
= 124 20
imp 121 262
= 102 116
imp 264 83
all 265
imp 266 83
= 8 1
imp 267 268
imp 269 83
imp 263 270
imp 271 83
= 10 101
imp 273 83
all 274
imp 275 83
= 8 117
imp 277 83
imp 276 278
imp 279 83
imp 280 83
all 281
imp 282 83
= 117 8
imp 284 83
all 285
imp 286 83
imp 276 83
imp 287 288
imp 289 83
imp 283 290
imp 272 291
all 292
all 293
all 294
all 295
+ 221 0
= 297 8
imp 298 83
all 299
imp 300 83
= 10 116
imp 302 83
all 303
imp 304 83
imp 305 83
imp 301 306
imp 307 83
= 28 221
imp 309 83
all 310
imp 311 83
= 102 220
imp 313 83
all 314
imp 315 83
+ 220 0
= 317 8
imp 318 83
all 319
imp 320 83
imp 321 110
imp 316 322
= 117 20
imp 324 83
all 325
imp 326 83
imp 97 287
imp 327 328
all 329
hyp
spec 114 8 331
spec 330 116 332
spec 323 0 333
mp 312 334 331
mp 301 335 331
intro 336
mp 305 331 331
intro 338
intro 339
mp 307 331 340
intro 341
dne 342
mp 305 337 343
intro 344
mp 301 331 331
intro 346
intro 347
mp 307 331 348
intro 349
dne 350
mp 301 345 351
intro 352
= 8 297
imp 354 83
imp 305 355
imp 356 83
imp 357 83
all 358
imp 359 83
= 297 116
imp 361 83
all 362
imp 363 83
= 122 101
imp 364 365
= 117 221
imp 367 83
all 368
imp 369 83
= 20 1
imp 370 371
imp 372 83
imp 366 373
imp 374 83
= 317 221
imp 376 83
all 377
imp 378 83
+ 221 101
= 380 116
imp 379 381
= 297 220
imp 383 83
all 384
imp 385 83
= 101 1
imp 386 387
imp 388 83
imp 382 389
imp 390 83
= 10 221
imp 392 83
all 393
imp 394 83
= 8 317
imp 396 83
imp 395 397
imp 398 83
imp 399 83
all 400
imp 401 83
imp 395 83
imp 321 403
imp 404 83
imp 402 405
imp 391 406
v n7
+ 408 0
= 409 220
imp 410 83
all 411
imp 412 83
+ 220 8
= 414 221
imp 413 415
= 317 408
imp 417 83
all 418
imp 419 83
imp 420 268
imp 421 83
imp 416 422
imp 423 83
= 8 409
imp 425 83
imp 276 426
imp 427 83
imp 428 83
all 429
imp 430 83
= 409 8
imp 432 83
all 433
imp 434 83
= 10 220
imp 436 83
all 437
imp 438 83
imp 439 83
imp 435 440
imp 441 83
imp 431 442
imp 424 443
all 444
v n8
+ 446 0
= 447 101
imp 448 83
all 449
imp 450 83
+ 408 8
= 452 20
imp 451 453
= 102 446
imp 455 83
all 456
imp 457 83
imp 458 268
imp 459 83
imp 454 460
imp 461 83
= 8 447
imp 463 83
imp 276 464
imp 465 83
imp 466 83
all 467
imp 468 83
= 447 8
imp 470 83
all 471
imp 472 83
imp 473 288
imp 474 83
imp 469 475
imp 462 476
all 477
all 478
spec 295 116 331
spec 479 101 480
spec 445 20 481
spec 407 0 482
mp 375 483 331
mp 360 484 331
mp 308 353 485
intro 486
intro 487
intro 488
gen 489
gen 490
gen 491
gen 492
gen 493
intro 494
= 297 20
imp 496 83
all 497
imp 498 83
= 136 116
imp 500 83
all 501
imp 502 83
imp 503 83
imp 499 504
imp 505 83
imp 370 83
= 0 20
refl 8
law 509
subst 508 8 117 331 510
= 317 414
imp 512 83
all 513
imp 514 83
spec 246 116 331
spec 515 0 516
subst 321 117 8 511 517
mp 499 331 518
s 101
+ 520 0
= 521 8
imp 522 83
all 523
imp 524 83
+ 220 116
= 10 526
imp 527 83
all 528
imp 529 83
+ 220 20
s 531
+ 532 0
= 533 414
imp 534 83
all 535
imp 536 83
imp 171 537
+ 408 20
s 539
+ 540 0
= 541 452
imp 542 83
all 543
imp 544 83
imp 171 545
all 546
spec 256 116 331
spec 547 0 548
spec 538 20 549
mp 276 550 331
subst 530 117 8 511 551
subst 525 122 101 331 552
mp 503 519 553
intro 554
intro 555
imp 379 361
imp 386 150
imp 558 83
imp 557 559
imp 560 83
imp 561 557
= 28 220
imp 563 83
all 564
imp 565 83
= 11 221
imp 566 567
= 317 20
imp 569 83
all 570
imp 571 83
imp 572 150
imp 573 83
imp 568 574
imp 575 83
imp 576 568
all 577
spec 187 101 331
spec 578 116 579
spec 562 20 580
mp 375 581 331
s 221
+ 583 0
= 584 116
imp 585 83
all 586
imp 587 83
= 297 583
imp 589 83
all 590
imp 591 83
s 220
= 317 593
imp 594 83
all 595
imp 596 83
+ 593 0
= 598 8
imp 599 83
all 600
imp 601 83
imp 602 321
imp 597 603
= 409 20
imp 605 83
all 606
imp 607 83
imp 97 435
imp 608 609
all 610
s 116
spec 114 116 331
spec 611 612 613
spec 604 101 614
spec 91 116 331
mp 592 615 616
imp 301 83
imp 618 395
spec 194 101 331
spec 619 116 620
mp 507 621 331
mp 588 617 622
mp 364 582 623
mp 365 556 624
mp 506 331 625
intro 626
spec 148 0 331
= 10 1
imp 629 83
all 630
imp 631 83
= 136 1
imp 633 83
all 634
imp 635 83
imp 86 171
imp 636 637
= 521 20
imp 639 83
all 640
imp 641 83
imp 97 525
imp 642 643
all 644
spec 114 152 331
spec 645 1 646
spec 638 0 647
imp 561 558
imp 576 573
all 650
spec 260 101 331
spec 651 116 652
spec 649 20 653
mp 375 654 331
mp 370 655 331
subst 171 20 1 656 331
mp 632 648 657
spec 86 0 331
mp 86 658 659
mp 147 628 660
intro 661
dne 662
mp 506 331 663
intro 664
mp 507 627 665
intro 666
dne 667
intro 668
mp 277 331 331
intro 670
intro 671
mp 279 331 672
intro 673
dne 674
mp 277 669 675
intro 676
mp 276 331 331
intro 678
intro 679
mp 279 331 680
intro 681
dne 682
mp 276 677 683
mp 506 331 684
intro 685
gen 686
mp 282 331 687
intro 688
dne 689
intro 690
intro 691
gen 692
gen 693
gen 694
gen 695
mp 296 495 696
intro 697
mp 181 331 331
intro 699
intro 700
mp 183 331 701
intro 702
dne 703
mp 106 704 331
intro 705
intro 706
gen 707
gen 708
gen 709
mp 261 698 710
intro 711
+ 124 0
= 713 202
imp 714 83
all 715
imp 716 83
imp 717 83
= 123 8
imp 719 83
all 720
imp 721 83
imp 722 83
= 10 122
imp 724 83
all 725
imp 726 83
imp 723 727
spec 194 28 331
spec 728 21 729
+ 8 202
s 731
+ 732 0
= 733 731
imp 734 83
all 735
imp 736 83
+ 0 21
spec 148 738 331
+ 135 124
+ 740 0
= 741 731
imp 742 83
all 743
imp 744 83
= 733 740
imp 746 83
all 747
imp 748 83
+ 20 224
s 750
+ 751 0
+ 520 122
= 752 753
imp 754 83
all 755
imp 756 83
+ 753 0
= 758 8
imp 759 83
all 760
imp 761 83
= 752 8
imp 763 83
all 764
imp 765 83
imp 762 766
imp 757 767
+ 221 116
+ 101 769
s 770
+ 771 0
= 772 20
imp 773 83
all 774
imp 775 83
= 772 8
imp 777 83
all 778
imp 779 83
imp 97 780
imp 776 781
all 782
+ 9 28
s 738
spec 114 785 331
spec 783 784 786
spec 768 738 787
+ 785 1
= 789 784
spec 747 1 331
+ 732 1
= 792 0
* 54 8
* 54 20
+ 795 54
+ 794 796
+ 55 797
= 0 740
= 740 0
+ 213 54
+ 794 801
+ 51 802
* 1 8
+ 795 1
+ 804 805
+ 55 806
+ 803 807
+ 802 806
= 809 797
+ 1 54
= 811 54
* 1 101
+ 813 54
+ 795 814
* 54 101
+ 816 1
+ 213 817
+ 815 818
+ 816 54
+ 795 820
= 819 821
+ 51 815
+ 55 818
+ 823 824
+ 55 821
= 825 826
imp 822 827
imp 812 828
* 1 116
+ 830 54
+ 816 831
* 54 116
+ 833 1
+ 813 834
+ 832 835
= 836 8
+ 51 832
+ 55 835
+ 838 839
+ 55 8
= 840 841
imp 837 842
imp 812 843
all 844
= 811 20
* 1 221
+ 847 54
+ 833 848
* 54 221
+ 850 1
+ 830 851
+ 849 852
= 853 8
+ 51 849
+ 55 852
+ 855 856
= 857 231
imp 854 858
imp 846 859
all 860
all 861
* 1 220
+ 863 54
+ 850 864
+ 865 101
= 866 8
+ 51 865
+ 55 101
+ 868 869
= 870 231
imp 867 871
imp 846 872
all 873
all 874
all 875
+ 51 116
+ 877 869
= 878 231
imp 225 879
imp 846 880
all 881
all 882
all 883
all 884
+ 1 221
= 886 20
+ 877 229
= 888 231
imp 225 889
imp 887 890
all 891
all 892
all 893
all 894
all 895
spec 240 1 331
spec 896 54 897
spec 885 802 898
spec 876 806 899
spec 862 54 900
spec 845 797 901
spec 829 0 902
spec 6 54 331
mp 812 903 904
+ 801 805
= 906 796
+ 54 1
= 908 54
+ 814 817
= 910 820
+ 55 814
+ 51 817
+ 912 913
+ 55 820
= 914 915
imp 911 916
imp 909 917
+ 831 834
= 919 8
+ 55 831
+ 51 834
+ 921 922
= 923 841
imp 920 924
imp 909 925
all 926
= 908 20
+ 848 851
= 929 8
+ 55 848
+ 51 851
+ 931 932
= 933 231
imp 930 934
imp 928 935
all 936
all 937
+ 864 101
= 939 8
+ 55 864
+ 51 101
+ 941 942
= 943 231
imp 940 944
imp 928 945
all 946
all 947
all 948
+ 55 116
+ 950 942
= 951 231
imp 225 952
imp 928 953
all 954
all 955
all 956
all 957
+ 54 221
= 959 20
+ 950 229
= 961 231
imp 225 962
imp 960 963
all 964
all 965
all 966
all 967
all 968
spec 240 54 331
spec 969 1 970
spec 958 801 971
spec 949 805 972
spec 938 54 973
spec 927 796 974
spec 918 8 975
spec 3 54 331
mp 909 976 977
+ 51 54
+ 55 1
+ 979 980
+ 55 54
= 981 982
imp 909 983
imp 812 984
= 908 8
= 981 841
imp 986 987
imp 812 988
all 989
= 981 231
imp 986 991
imp 846 992
all 993
all 994
+ 54 101
= 996 8
+ 979 869
= 998 231
imp 997 999
imp 846 1000
all 1001
all 1002
all 1003
spec 885 54 898
spec 1004 1 1005
spec 995 54 1006
spec 990 54 1007
spec 985 20 1008
mp 812 1009 904
mp 909 1010 977
mp 907 978 1011
mp 810 905 1012
= 28 807
= 9 803
+ 804 815
= 135 1016
= 124 0
+ 1016 0
= 740 1019
imp 1018 1020
imp 1017 1021
= 520 8
= 122 0
= 753 11
imp 1024 1025
imp 1023 1026
all 1027
= 612 8
+ 612 20
= 1030 11
imp 201 1031
imp 1029 1032
all 1033
all 1034
spec 208 9 331
spec 1035 28 1036
spec 1028 803 1037
spec 1022 807 1038
= 135 0
+ 54 8
+ 54 20
= 1042 0
+ 804 801
+ 51 1044
+ 213 1
+ 794 1046
+ 51 1047
+ 1045 1048
+ 1044 1047
= 1050 802
+ 1 1
= 1052 1
+ 213 814
+ 813 1
+ 795 1055
+ 1054 1056
= 1057 815
+ 51 1054
+ 51 1056
+ 1059 1060
= 1061 823
imp 1058 1062
imp 1053 1063
+ 813 831
+ 830 1
+ 816 1066
+ 1065 1067
= 1068 8
+ 51 1065
+ 51 1067
+ 1070 1071
+ 51 8
= 1072 1073
imp 1069 1074
imp 1053 1075
all 1076
= 1052 20
+ 830 848
+ 847 1
+ 833 1080
+ 1079 1081
= 1082 8
+ 51 1079
+ 51 1081
+ 1084 1085
= 1086 231
imp 1083 1087
imp 1078 1088
all 1089
all 1090
+ 847 864
+ 1092 101
= 1093 8
+ 51 1092
+ 1095 942
= 1096 231
imp 1094 1097
imp 1078 1098
all 1099
all 1100
all 1101
+ 877 942
= 1103 231
imp 225 1104
imp 1078 1105
all 1106
all 1107
all 1108
all 1109
spec 896 1 897
spec 1110 1044 1111
spec 1102 1047 1112
spec 1091 1 1113
spec 1077 802 1114
spec 1064 0 1115
spec 3 1 331
mp 1053 1116 1117
+ 801 1046
= 1119 801
+ 814 1055
= 1121 814
+ 51 814
+ 55 1055
+ 1123 1124
= 1125 912
imp 1122 1126
imp 812 1127
+ 831 1066
= 1129 8
+ 51 831
+ 55 1066
+ 1131 1132
= 1133 841
imp 1130 1134
imp 812 1135
all 1136
+ 848 1080
= 1138 8
+ 51 848
+ 55 1080
+ 1140 1141
= 1142 231
imp 1139 1143
imp 846 1144
all 1145
all 1146
+ 51 864
+ 1148 869
= 1149 231
imp 940 1150
imp 846 1151
all 1152
all 1153
all 1154
spec 885 801 898
spec 1155 1046 1156
spec 1147 54 1157
spec 1137 801 1158
spec 1128 8 1159
mp 812 1160 904
+ 51 1
+ 979 1162
= 1163 979
imp 909 1164
imp 1053 1165
= 1163 1073
imp 986 1167
imp 1053 1168
all 1169
= 1163 231
imp 986 1171
imp 1078 1172
all 1173
all 1174
+ 979 942
= 1176 231
imp 997 1177
imp 1078 1178
all 1179
all 1180
all 1181
spec 1110 54 1111
spec 1182 1 1183
spec 1175 1 1184
spec 1170 54 1185
spec 1166 20 1186
mp 1053 1187 1117
mp 909 1188 977
mp 1120 1161 1189
mp 1051 1118 1190
= 8 1048
= 54 1045
+ 804 1054
= 54 1194
+ 1194 0
= 1042 1196
imp 201 1197
imp 1195 1198
= 54 8
= 101 0
= 996 11
imp 1201 1202
imp 1200 1203
all 1204
= 1042 11
imp 201 1206
imp 1200 1207
all 1208
all 1209
spec 208 54 331
spec 1210 8 1211
spec 1205 1045 1212
spec 1199 1048 1213
= 54 1044
= 54 0
+ 804 0
= 54 1217
imp 1216 1218
spec 218 0 331
spec 217 54 1220
spec 1219 1044 1221
= 54 801
= 54 214
imp 1216 1224
+ 813 0
= 8 1226
imp 93 1227
all 1228
spec 218 8 331
spec 1229 54 1230
spec 1225 801 1231
= 54 54
= 54 1226
imp 1216 1234
+ 830 0
= 8 1236
imp 93 1237
all 1238
spec 218 20 331
spec 1239 54 1240
spec 1235 54 1241
refl 54
law 1243
mp 1233 1242 1244
mp 1223 1232 1245
mp 1215 1222 1246
mp 1193 1214 1247
+ 804 1056
= 0 1249
= 1249 0
+ 1 8
spec 6 8 331
+ 1 1047
+ 1 1056
= 1255 5
= 1056 0
+ 8 1
add0 8
law 1259
+ 8 1046
+ 20 1055
= 1262 28
= 1055 0
add0 1
law 1265
= 1055 2
spec 52 20 331
refl 1046
law 1269
subst 1267 213 1 1268 1270
subst 1264 1052 1 1266 1271
refl 1261
law 1273
subst 1263 1046 1 1272 1274
+ 0 1055
= 1056 1276
spec 56 8 331
refl 1047
law 1279
subst 1277 794 8 1278 1280
subst 1257 1261 1258 1275 1281
subst 1257 1258 8 1260 1282
refl 1254
law 1284
subst 1256 1047 8 1283 1285
+ 0 1056
= 1249 1287
spec 52 0 331
refl 1048
law 1290
subst 1288 51 1 1289 1291
subst 1251 1254 1252 1286 1292
subst 1251 1252 8 1253 1293
subst 1250 1048 8 1294 1291
mp 1192 1248 1295
subst 1043 1049 803 1191 1296
spec 211 8 331
subst 1040 1041 803 1297 1298
mp 1015 1039 1299
+ 51 806
+ 804 1046
+ 55 1302
+ 1301 1303
+ 806 1302
= 1305 806
+ 213 1055
+ 818 1307
= 1308 818
+ 51 818
+ 55 1307
+ 1310 1311
= 1312 824
imp 1309 1313
imp 812 1314
+ 813 1066
+ 835 1316
= 1317 8
+ 51 835
+ 55 1316
+ 1319 1320
= 1321 841
imp 1318 1322
imp 812 1323
all 1324
+ 830 1080
+ 852 1326
= 1327 8
+ 51 852
+ 55 1326
+ 1329 1330
= 1331 231
imp 1328 1332
imp 846 1333
all 1334
all 1335
* 54 220
+ 1337 1
+ 847 1338
+ 1339 101
= 1340 8
+ 51 1339
+ 1342 869
= 1343 231
imp 1341 1344
imp 846 1345
all 1346
all 1347
all 1348
spec 885 806 898
spec 1349 1302 1350
spec 1336 54 1351
spec 1325 806 1352
spec 1315 0 1353
mp 812 1354 904
+ 805 1046
= 1356 805
+ 817 1055
= 1358 817
+ 51 1055
+ 913 1360
= 1361 913
imp 1359 1362
imp 1053 1363
+ 834 1066
= 1365 8
+ 51 1066
+ 922 1367
= 1368 1073
imp 1366 1369
imp 1053 1370
all 1371
+ 851 1080
= 1373 8
+ 51 1080
+ 932 1375
= 1376 231
imp 1374 1377
imp 1078 1378
all 1379
all 1380
+ 1338 101
= 1382 8
+ 51 1338
+ 1384 942
= 1385 231
imp 1383 1386
imp 1078 1387
all 1388
all 1389
all 1390
spec 1110 805 1111
spec 1391 1046 1392
spec 1381 1 1393
spec 1372 805 1394
spec 1364 8 1395
mp 1053 1396 1117
+ 980 1162
= 1398 980
imp 1053 1399
imp 909 1400
= 1052 8
= 1398 841
imp 1402 1403
imp 909 1404
all 1405
= 1398 231
imp 1402 1407
imp 928 1408
all 1409
all 1410
+ 1 101
= 1412 8
+ 980 942
= 1414 231
imp 1413 1415
imp 928 1416
all 1417
all 1418
all 1419
spec 958 1 971
spec 1420 1 1421
spec 1411 54 1422
spec 1406 1 1423
spec 1401 20 1424
mp 909 1425 977
mp 1053 1426 1117
mp 1357 1397 1427
mp 1306 1355 1428
= 0 1303
= 20 1301
+ 804 818
= 101 1432
+ 1432 0
= 124 1434
imp 93 1435
imp 1433 1436
= 116 8
= 122 11
imp 201 1439
imp 1438 1440
all 1441
= 221 8
+ 221 20
= 1444 11
imp 201 1445
imp 1443 1446
all 1447
all 1448
spec 208 20 331
spec 1449 0 1450
spec 1442 1301 1451
spec 1437 1303 1452
= 0 1432
= 1432 0
+ 1 20
spec 6 20 331
+ 1 806
+ 1 818
= 1459 5
= 818 0
+ 1 805
+ 1 817
= 1463 5
= 817 0
+ 20 1
add0 20
law 1467
= 817 2
spec 56 20 331
refl 805
law 1471
subst 1469 795 20 1470 1472
subst 1465 1466 20 1468 1473
refl 1462
law 1475
subst 1464 805 20 1474 1476
+ 0 817
= 818 1478
spec 52 8 331
refl 806
law 1481
subst 1479 804 1 1480 1482
subst 1461 1462 1456 1477 1483
subst 1461 1456 20 1457 1484
refl 1458
law 1486
subst 1460 806 20 1485 1487
+ 0 818
= 1432 1489
refl 1301
law 1491
subst 1490 51 1 1289 1492
subst 1455 1458 1456 1488 1493
subst 1455 1456 20 1457 1494
subst 1454 1301 20 1495 1492
mp 1431 1453 1496
+ 794 1307
= 0 1498
= 1498 0
add0 0
law 1501
+ 0 1302
+ 8 1307
= 1504 11
= 1307 0
+ 1 1046
+ 1 1055
= 1508 5
refl 1507
law 1510
subst 1509 1046 1 1272 1511
= 1307 1276
refl 1302
law 1514
subst 1513 804 1 1480 1515
subst 1506 1507 1052 1512 1516
subst 1506 1052 1 1266 1517
refl 1503
law 1519
subst 1505 1302 1 1518 1520
+ 0 1307
= 1498 1522
spec 56 0 331
refl 1303
law 1525
subst 1523 55 0 1524 1526
subst 1500 1503 2 1521 1527
subst 1500 2 0 1502 1528
subst 1499 1303 0 1529 1526
mp 1430 1497 1530
subst 1018 1304 807 1429 1531
mp 1014 1300 1532
subst 800 808 798 1013 1533
refl 784
law 1535
subst 799 784 798 1534 1536
+ 51 1302
+ 798 1538
+ 797 1302
= 1540 797
+ 821 1307
= 1542 821
+ 51 1307
+ 826 1544
= 1545 826
imp 1543 1546
imp 909 1547
+ 833 54
+ 816 1549
+ 1550 1316
= 1551 8
+ 55 1550
+ 51 1316
+ 1553 1554
= 1555 841
imp 1552 1556
imp 909 1557
all 1558
+ 850 54
+ 833 1560
+ 1561 1326
= 1562 8
+ 55 1561
+ 51 1326
+ 1564 1565
= 1566 231
imp 1563 1567
imp 928 1568
all 1569
all 1570
+ 1337 54
+ 850 1572
+ 1573 101
= 1574 8
+ 55 1573
+ 1576 942
= 1577 231
imp 1575 1578
imp 928 1579
all 1580
all 1581
all 1582
spec 958 797 971
spec 1583 1302 1584
spec 1571 54 1585
spec 1559 797 1586
spec 1548 0 1587
mp 909 1588 977
+ 796 1046
= 1590 796
+ 820 1055
= 1592 820
+ 915 1360
= 1594 915
imp 1593 1595
imp 909 1596
+ 1549 1066
= 1598 8
+ 55 1549
+ 1600 1367
= 1601 841
imp 1599 1602
imp 909 1603
all 1604
+ 1560 1080
= 1606 8
+ 55 1560
+ 1608 1375
= 1609 231
imp 1607 1610
imp 928 1611
all 1612
all 1613
+ 1572 101
= 1615 8
+ 55 1572
+ 1617 942
= 1618 231
imp 1616 1619
imp 928 1620
all 1621
all 1622
all 1623
spec 958 796 971
spec 1624 1046 1625
spec 1614 54 1626
spec 1605 796 1627
spec 1597 8 1628
mp 909 1629 977
+ 982 1162
= 1631 982
imp 909 1632
imp 909 1633
= 1631 841
imp 986 1635
imp 909 1636
all 1637
= 1631 231
imp 986 1639
imp 928 1640
all 1641
all 1642
+ 982 942
= 1644 231
imp 997 1645
imp 928 1646
all 1647
all 1648
all 1649
spec 958 54 971
spec 1650 1 1651
spec 1643 54 1652
spec 1638 54 1653
spec 1634 20 1654
mp 909 1655 977
mp 909 1656 977
mp 1591 1630 1657
mp 1541 1589 1658
= 1 1538
= 785 798
+ 794 821
= 732 1662
= 1 0
+ 1662 0
= 792 1665
imp 1664 1666
imp 1663 1667
= 751 8
+ 751 1
= 1670 11
imp 1664 1671
imp 1669 1672
all 1673
= 771 8
+ 771 20
= 1676 11
imp 201 1677
imp 1675 1678
all 1679
all 1680
spec 208 785 331
spec 1681 1 1682
spec 1674 798 1683
spec 1668 1538 1684
= 732 0
+ 54 738
+ 54 731
= 1688 0
+ 794 805
+ 55 1690
+ 1045 1691
+ 1044 1690
= 1693 797
+ 795 817
+ 1054 1695
= 1696 821
+ 55 1695
+ 1059 1698
= 1699 826
imp 1697 1700
imp 812 1701
+ 816 834
+ 1065 1703
= 1704 8
+ 55 1703
+ 1070 1706
= 1707 841
imp 1705 1708
imp 812 1709
all 1710
+ 833 851
+ 1079 1712
= 1713 8
+ 55 1712
+ 1084 1715
= 1716 231
imp 1714 1717
imp 846 1718
all 1719
all 1720
+ 1095 869
= 1722 231
imp 1094 1723
imp 846 1724
all 1725
all 1726
all 1727
spec 885 1044 898
spec 1728 1690 1729
spec 1721 54 1730
spec 1711 797 1731
spec 1702 0 1732
mp 812 1733 904
+ 55 817
+ 1123 1735
= 1736 915
imp 911 1737
imp 812 1738
+ 55 834
+ 1131 1740
= 1741 841
imp 920 1742
imp 812 1743
all 1744
+ 55 851
+ 1140 1746
= 1747 231
imp 930 1748
imp 846 1749
all 1750
all 1751
spec 1155 805 1156
spec 1752 54 1753
spec 1745 796 1754
spec 1739 8 1755
mp 812 1756 904
mp 907 1757 1011
mp 1694 1734 1758
= 738 1691
= 731 0
= 1688 1196
imp 1761 1762
imp 1195 1763
= 750 0
+ 54 750
= 1766 11
imp 1765 1767
imp 1200 1768
all 1769
spec 1210 738 1211
spec 1770 1045 1771
spec 1764 1691 1772
mp 1193 1773 1247
+ 51 1690
+ 1303 1775
+ 1302 1690
= 1777 1690
+ 1307 1695
= 1779 1695
+ 51 1695
+ 1311 1781
= 1782 1698
imp 1780 1783
imp 909 1784
+ 1316 1703
= 1786 8
+ 51 1703
+ 1320 1788
= 1789 841
imp 1787 1790
imp 909 1791
all 1792
+ 1326 1712
= 1794 8
+ 51 1712
+ 1330 1796
= 1797 231
imp 1795 1798
imp 928 1799
all 1800
all 1801
+ 863 1
+ 847 1803
+ 1804 101
= 1805 8
+ 55 1804
+ 1807 942
= 1808 231
imp 1806 1809
imp 928 1810
all 1811
all 1812
all 1813
spec 958 1302 971
spec 1814 1690 1815
spec 1802 54 1816
spec 1793 1690 1817
spec 1785 0 1818
mp 909 1819 977
+ 1046 805
= 1821 805
+ 1055 817
= 1823 817
+ 1360 1735
= 1825 1735
imp 1824 1826
imp 812 1827
+ 1066 834
= 1829 8
+ 1367 1740
= 1831 841
imp 1830 1832
imp 812 1833
all 1834
+ 1080 851
= 1836 8
+ 1375 1746
= 1838 231
imp 1837 1839
imp 846 1840
all 1841
all 1842
+ 1803 101
= 1844 8
+ 51 1803
+ 1846 869
= 1847 231
imp 1845 1848
imp 846 1849
all 1850
all 1851
all 1852
spec 885 1046 898
spec 1853 805 1854
spec 1843 54 1855
spec 1835 805 1856
spec 1828 8 1857
mp 812 1858 904
+ 1162 980
= 1860 980
imp 1053 1861
imp 812 1862
= 1860 841
imp 1402 1864
imp 812 1865
all 1866
= 1860 231
imp 1402 1868
imp 846 1869
all 1870
all 1871
+ 1162 869
= 1873 231
imp 1413 1874
imp 846 1875
all 1876
all 1877
all 1878
spec 885 1 898
spec 1879 1 1880
spec 1872 54 1881
spec 1867 1 1882
spec 1863 20 1883
mp 812 1884 904
mp 1053 1885 1117
mp 1822 1859 1886
mp 1778 1820 1887
= 21 1775
= 8 1498
= 202 0
+ 1498 0
= 731 1892
imp 1891 1893
imp 1890 1894
= 224 0
= 750 11
imp 1896 1897
imp 40 1898
all 1899
spec 208 0 331
spec 207 21 1901
spec 1900 1303 1902
spec 1895 1775 1903
mp 1430 1904 1530
+ 1301 1048
+ 806 1047
= 1907 1690
+ 818 1056
= 1909 1695
+ 1310 1060
= 1911 1781
imp 1910 1912
imp 1053 1913
+ 835 1067
= 1915 8
+ 1319 1071
= 1917 1073
imp 1916 1918
imp 1053 1919
all 1920
+ 852 1081
= 1922 8
+ 1329 1085
= 1924 231
imp 1923 1925
imp 1078 1926
all 1927
all 1928
+ 1342 942
= 1930 231
imp 1341 1931
imp 1078 1932
all 1933
all 1934
all 1935
spec 1110 806 1111
spec 1936 1047 1937
spec 1929 1 1938
spec 1921 1690 1939
spec 1914 0 1940
mp 1053 1941 1117
+ 913 1124
= 1943 1735
imp 1359 1944
imp 812 1945
+ 922 1132
= 1947 841
imp 1366 1948
imp 812 1949
all 1950
+ 932 1141
= 1952 231
imp 1374 1953
imp 846 1954
all 1955
all 1956
+ 1384 869
= 1958 231
imp 1383 1959
imp 846 1960
all 1961
all 1962
all 1963
spec 885 805 898
spec 1964 1046 1965
spec 1957 54 1966
spec 1951 805 1967
spec 1946 8 1968
mp 812 1969 904
mp 1357 1970 1427
mp 1908 1942 1971
= 202 1434
imp 201 1973
imp 1433 1974
= 224 11
imp 1201 1976
imp 1438 1977
all 1978
spec 1449 8 1450
spec 1979 1301 1980
spec 1975 1048 1981
mp 1431 1982 1496
mp 1192 1983 1295
subst 1891 1906 1775 1972 1984
mp 1889 1905 1985
subst 1761 1776 1691 1888 1986
mp 1760 1774 1987
subst 1689 1692 798 1759 1988
spec 211 738 331
subst 1686 1687 798 1989 1990
mp 1661 1685 1991
= 1 1302
= 1 1217
imp 1664 1994
spec 217 1 1220
spec 1995 1302 1996
= 1 1046
= 1 214
imp 1664 1999
spec 1229 1 1230
spec 2000 1046 2001
= 1 1
= 1 1226
imp 1664 2004
spec 1239 1 1240
spec 2005 1 2006
refl 1
law 2008
mp 2003 2007 2009
mp 1998 2002 2010
mp 1993 1997 2011
mp 1660 1992 2012
subst 793 1539 798 1659 2013
subst 793 798 784 1537 2014
mp 790 791 2015
intro 2016
mp 749 788 2017
= 758 21
imp 2019 83
all 2020
imp 2021 83
imp 722 2022
imp 642 2023
+ 612 0
= 2025 101
imp 2026 83
all 2027
imp 2028 83
+ 1030 0
= 2030 124
imp 2031 83
all 2032
imp 2033 83
imp 97 2034
imp 2029 2035
all 2036
= 584 101
imp 2038 83
all 2039
imp 2040 83
+ 583 20
+ 2042 0
= 2043 124
imp 2044 83
all 2045
imp 2046 83
imp 97 2047
imp 2041 2048
all 2049
all 2050
spec 133 9 331
spec 2051 0 2052
spec 2037 28 2053
spec 2024 21 2054
mp 171 2055 331
mp 717 2056 331
mp 745 2018 2057
mp 737 739 2058
intro 2059
mp 718 730 2060
intro 2061
gen 2062
gen 2063
gen 2064
mp 257 712 2065
intro 2066
s 21
+ 2068 0
= 2069 20
imp 2070 83
all 2071
imp 2072 83
imp 2073 83
= 249 8
imp 2075 83
all 2076
imp 2077 83
imp 2078 83
= 11 202
imp 2080 83
all 2081
imp 2082 83
imp 2079 2083
spec 198 11 331
spec 2084 8 2085
= 136 20
imp 2087 83
all 2088
imp 2089 83
spec 148 8 331
= 136 2068
imp 2092 83
all 2093
imp 2094 83
= 521 248
imp 2096 83
all 2097
imp 2098 83
imp 2078 525
imp 2099 2100
= 2025 20
imp 2102 83
all 2103
imp 2104 83
= 2025 8
imp 2106 83
all 2107
imp 2108 83
imp 97 2109
imp 2105 2110
all 2111
spec 114 9 331
spec 2112 12 2113
spec 2101 8 2114
spec 2093 0 331
+ 135 8
= 2117 0
+ 794 54
+ 55 2119
= 0 2068
= 2068 0
+ 54 11
+ 54 21
= 2124 0
+ 804 54
+ 51 2126
+ 794 1
+ 55 2128
+ 2127 2129
+ 2126 2128
= 2131 2119
+ 51 801
+ 55 805
+ 2133 2134
+ 55 796
= 2135 2136
imp 907 2137
imp 812 2138
= 910 8
= 1736 841
imp 2140 2141
imp 812 2142
all 2143
= 1741 231
imp 920 2145
imp 846 2146
all 2147
all 2148
+ 848 101
= 2150 8
+ 1140 869
= 2152 231
imp 2151 2153
imp 846 2154
all 2155
all 2156
all 2157
spec 885 2126 898
spec 2158 2128 2159
spec 2149 54 2160
spec 2144 2119 2161
spec 2139 0 2162
mp 812 2163 904
spec 985 8 1008
mp 812 2165 904
mp 909 2166 977
mp 2132 2164 2167
= 11 2129
= 54 2127
= 21 0
+ 1044 0
= 2124 2172
imp 2171 2173
imp 1215 2174
+ 54 202
= 2176 11
imp 1891 2177
imp 1200 2178
all 2179
spec 1210 11 1211
spec 2180 2127 2181
spec 2175 2129 2182
= 54 2126
spec 1219 2126 1221
spec 1225 54 1231
mp 1233 2186 1244
mp 2184 2185 2187
mp 2170 2183 2188
+ 51 2128
+ 804 1
+ 55 2191
+ 2190 2192
+ 2128 2191
= 2194 2128
+ 51 805
+ 55 1046
+ 2196 2197
= 2198 2134
imp 1357 2199
imp 812 2200
= 1358 8
= 1943 841
imp 2202 2203
imp 812 2204
all 2205
= 1947 231
imp 1366 2207
imp 846 2208
all 2209
all 2210
+ 851 101
= 2212 8
+ 932 869
= 2214 231
imp 2213 2215
imp 846 2216
all 2217
all 2218
all 2219
spec 885 2128 898
spec 2220 2191 2221
spec 2211 54 2222
spec 2206 2128 2223
spec 2201 0 2224
mp 812 2225 904
spec 1401 8 1424
mp 909 2227 977
mp 1053 2228 1117
mp 2195 2226 2229
= 0 2192
= 8 2190
= 20 806
+ 806 0
= 21 2234
imp 93 2235
imp 2233 2236
all 1442
spec 208 8 331
spec 2238 0 2239
spec 206 2190 2240
spec 2237 2192 2241
= 0 806
= 806 0
+ 1 2128
= 1462 5
= 805 0
= 805 2
refl 2128
law 2249
subst 2248 794 8 1278 2250
subst 2247 1258 8 1260 2251
refl 2245
law 2253
subst 2246 2128 8 2252 2254
+ 0 805
= 806 2256
refl 2190
law 2258
subst 2257 51 1 1289 2259
subst 2244 2245 1252 2255 2260
subst 2244 1252 8 1253 2261
subst 2243 2190 8 2262 2259
mp 2232 2242 2263
= 0 1047
= 1047 0
+ 0 2191
= 1261 11
= 1046 0
= 1046 2
refl 2191
law 2271
subst 2270 804 1 1480 2272
subst 2269 1052 1 1266 2273
refl 2267
law 2275
subst 2268 2191 1 2274 2276
+ 0 1046
= 1047 2278
refl 2192
law 2280
subst 2279 55 0 1524 2281
subst 2266 2267 2 2277 2282
subst 2266 2 0 1502 2283
subst 2265 2192 0 2284 2281
mp 2231 2264 2285
subst 2171 2193 2129 2230 2286
mp 2169 2189 2287
subst 2125 2130 2120 2168 2288
spec 211 11 331
subst 2122 2123 2120 2289 2290
refl 12
law 2292
subst 2121 12 2120 2291 2293
+ 51 2119
+ 2295 2192
+ 2119 2191
= 2297 2119
+ 51 796
+ 2299 2197
= 2300 2136
imp 1591 2301
imp 812 2302
= 1592 8
+ 51 820
+ 2305 1124
= 2306 841
imp 2304 2307
imp 812 2308
all 2309
+ 51 1549
+ 2311 1132
= 2312 231
imp 1599 2313
imp 846 2314
all 2315
all 2316
+ 1560 101
= 2318 8
+ 51 1560
+ 2320 869
= 2321 231
imp 2319 2322
imp 846 2323
all 2324
all 2325
all 2326
spec 885 2119 898
spec 2327 2191 2328
spec 2317 54 2329
spec 2310 2119 2330
spec 2303 0 2331
mp 812 2332 904
spec 1634 8 1654
mp 909 2334 977
mp 909 2335 977
mp 2298 2333 2336
= 9 2295
+ 804 796
= 135 2339
+ 2339 0
= 2117 2341
imp 93 2342
imp 2340 2343
+ 520 20
= 2345 11
imp 201 2346
imp 1023 2347
all 2348
spec 1035 0 1036
spec 2349 2295 2350
spec 2344 2192 2351
+ 2127 2190
+ 2133 2196
= 2354 2299
imp 907 2355
imp 1053 2356
+ 1123 913
= 2358 1073
imp 2140 2359
imp 1053 2360
all 2361
+ 1131 922
= 2363 231
imp 920 2364
imp 1078 2365
all 2366
all 2367
+ 1140 942
= 2369 231
imp 2151 2370
imp 1078 2371
all 2372
all 2373
all 2374
spec 1110 2126 1111
spec 2375 2128 2376
spec 2368 1 2377
spec 2362 2119 2378
spec 2357 0 2379
mp 1053 2380 1117
mp 2132 2381 2167
= 1042 2172
imp 201 2383
imp 1215 2384
spec 1205 2127 1212
spec 2385 2190 2386
mp 2170 2387 2188
mp 2232 2388 2263
subst 1043 2353 2295 2382 2389
subst 1040 1041 2295 2390 1298
mp 2338 2352 2391
mp 2231 2392 2285
subst 2118 2296 2120 2337 2393
subst 2118 2120 12 2294 2394
mp 13 2116 2395
intro 2396
mp 2095 2115 2397
mp 2073 2398 331
mp 2090 2091 2399
intro 2400
mp 2074 2086 2401
gen 2402
gen 2403
mp 247 2067 2404
intro 2405
* 408 8
+ 2407 221
* 220 8
+ 2409 116
+ 2408 2410
= 2411 0
* 222 0
+ 2413 224
+ 408 220
* 2415 8
+ 2416 769
= 2417 0
+ 70 224
* 101 8
+ 2420 769
+ 2420 0
= 2421 2422
refl 2419
law 2424
subst 2423 224 8 331 2425
+ 64 769
= 2417 2427
refl 2414
law 2429
subst 2428 222 20 331 2430
subst 2418 2419 231 2426 2431
* 0 221
* 0 220
+ 101 116
+ 2434 2435
+ 2433 2436
= 0 2417
+ 2433 2434
+ 2439 2435
* 8 220
* 8 408
+ 2441 2442
+ 2443 0
+ 2442 0
+ 2441 2445
= 2444 2446
* 20 408
+ 2448 8
+ 2449 0
+ 2448 11
= 2450 2451
all 2452
spec 26 2433 331
spec 2453 2434 2454
spec 2447 2435 2455
+ 2439 224
+ 2443 769
= 2458 2444
+ 0 221
= 297 2460
spec 18 116 331
spec 2461 101 2462
refl 2457
law 2464
subst 2459 224 2435 2463 2465
+ 0 769
= 2417 2467
= 2416 0
+ 221 220
* 2470 0
+ 220 408
* 2472 8
= 2473 0
+ 228 226
+ 2409 2407
= 2476 0
+ 2433 226
+ 2441 2407
+ 2441 0
= 2479 2480
* 408 0
* 0 408
= 2482 2483
spec 66 220 331
spec 2484 0 2485
refl 2478
law 2487
subst 2481 226 2434 2486 2488
+ 0 2407
= 2476 2490
= 226 2434
spec 66 221 331
spec 2492 0 2493
refl 2475
law 2495
subst 2491 228 2433 2494 2496
subst 2477 2478 2439 2489 2497
* 2472 0
+ 226 2482
= 2499 2500
* 452 0
+ 2482 59
= 2502 2503
all 2504
spec 80 221 331
spec 2505 220 2506
spec 2501 0 2507
subst 2474 2475 2439 2498 2508
= 2416 64
+ 0 408
= 409 2511
spec 18 220 331
spec 2512 221 2513
refl 2413
law 2515
subst 2510 222 2470 2514 2516
subst 2469 2471 2439 2509 2517
subst 2468 2413 2439 2518 2430
subst 2418 2457 2440 2466 2519
subst 2418 2440 2437 2456 2520
subst 2438 2414 2437 2521 2430
+ 2434 116
+ 2433 101
+ 2523 2524
+ 2442 221
+ 2441 116
+ 2526 2527
= 2528 0
+ 2433 2435
+ 2434 2530
+ 2442 2480
= 2532 2446
* 20 446
+ 2534 11
+ 2534 0
+ 8 2536
= 2535 2537
all 2538
spec 37 2434 331
spec 2539 2433 2540
spec 2533 2435 2541
+ 116 2524
+ 2434 2543
+ 221 2527
+ 2442 2545
= 2546 2445
= 2545 0
+ 2433 224
+ 2441 769
= 2550 2480
refl 2549
law 2552
subst 2551 224 2435 2463 2553
+ 221 2480
+ 2441 297
= 2555 2556
+ 220 11
+ 8 317
= 2558 2559
all 2560
spec 37 116 331
spec 2561 2433 2562
spec 2557 101 2563
subst 2548 2549 2530 2554 2564
refl 2544
law 2566
subst 2547 2543 2530 2565 2567
+ 2526 0
+ 2442 297
= 2569 2570
+ 2534 8
+ 2572 0
= 2573 2535
all 2574
spec 26 2434 331
spec 2575 116 2576
spec 2571 2524 2577
subst 2529 2544 2531 2568 2578
subst 2529 2531 2437 2542 2579
+ 2523 229
+ 2526 2410
= 2582 2569
+ 0 116
= 2410 2584
refl 229
law 2586
subst 2585 228 2433 2494 2587
refl 2581
law 2589
subst 2583 229 2524 2588 2590
+ 0 2410
= 2411 2592
= 2408 2460
refl 227
law 2595
subst 2594 226 2434 2486 2596
refl 230
law 2598
subst 2593 227 2523 2597 2599
subst 2412 2581 2525 2591 2600
subst 2412 2525 2437 2580 2601
subst 2412 2437 2414 2522 2602
subst 2412 2414 231 2432 2603
intro 2604
intro 2605
gen 2606
gen 2607
gen 2608
gen 2609
gen 2610
gen 2611
gen 2612
mp 241 2406 2613
intro 2614
+ 813 8
= 0 2616
= 2616 0
spec 6 0 331
= 2616 16
refl 214
law 2621
subst 2620 213 1 1268 2622
subst 2618 5 0 2619 2623
subst 2617 214 0 2624 2622
subst 201 0 214 2625 331
intro 2626
gen 2627
gen 2628
gen 2629
mp 219 2615 2630
intro 2631
= 9 0
+ 0 54
spec 18 0 331
spec 17 54 2635
+ 8 54
= 0 2637
= 2637 0
s 2
s 1258
= 2641 152
refl 2640
law 2643
subst 2642 2 0 1502 2644
addS 0 1
law 2646
subst 2639 2640 152 2645 2647
refl 2634
law 2649
subst 2638 2634 152 2648 2650
subst 2633 2634 210 2636 2651
gen 2652
mp 212 2632 2653
intro 2654
+ 8 20
+ 20 101
= 2657 28
refl 2656
law 2659
subst 2658 20 0 331 2660
+ 0 101
= 224 2662
refl 202
law 2664
subst 2663 101 8 331 2665
subst 1896 2656 11 2661 2666
intro 2667
intro 2668
gen 2669
gen 2670
gen 2671
gen 2672
mp 209 2655 2673
intro 2674
imp 163 83
spec 194 0 331
spec 193 8 2677
mp 2676 2678 331
mp 171 331 2679
intro 2680
dne 2681
intro 2682
gen 2683
gen 2684
mp 199 2675 2685
intro 2686
= 0 8
imp 2688 83
spec 174 0 331
spec 173 8 2690
imp 110 83
= 11 101
imp 2693 83
all 2694
imp 2695 83
imp 2692 2696
spec 165 8 331
spec 2697 0 2698
mp 159 2699 331
mp 163 2691 2700
imp 201 110
spec 99 8 331
spec 2702 0 2703
refl 0
law 2705
subst 2688 0 8 331 2706
mp 93 2704 2707
mp 97 331 2708
intro 2709
mp 2689 2701 2710
intro 2711
gen 2712
gen 2713
mp 195 2687 2714
intro 2715
mp 180 331 331
intro 2717
intro 2718
mp 183 331 2719
intro 2720
dne 2721
mp 179 2722 331
intro 2723
intro 2724
gen 2725
gen 2726
gen 2727
mp 188 2716 2728
intro 2729
spec 157 0 331
mp 151 2731 331
spec 2027 0 331
+ 612 8
= 2734 0
= 0 101
= 0 122
refl 124
law 2738
subst 2737 124 20 331 2739
refl 20
law 2741
subst 2736 20 124 2740 2742
= 2734 117
subst 508 8 152 331 510
+ 54 2662
+ 101 152
+ 116 9
= 0 2748
= 2748 0
+ 101 210
+ 116 1041
= 2752 0
+ 54 102
+ 116 8
+ 54 2755
= 2756 210
= 117 2584
spec 18 101 331
spec 2758 0 2759
refl 2754
law 2761
subst 2757 102 2662 2760 2762
+ 116 210
+ 54 117
= 2764 2765
+ 221 11
+ 8 297
= 2767 2768
all 2769
spec 37 101 331
spec 2770 54 2771
spec 2766 0 2772
subst 2753 2754 2746 2763 2773
= 2748 117
refl 2747
law 2776
subst 2775 152 210 2652 2777
subst 2750 2751 2746 2774 2778
subst 2749 2747 2746 2779 2777
+ 996 0
+ 54 116
+ 2782 8
= 2783 0
+ 2782 0
= 2785 2765
+ 1041 0
= 2787 2123
all 2788
spec 26 54 331
spec 2789 101 2790
spec 2786 0 2791
subst 2784 2754 2746 2763 2792
= 2734 16
= 612 0
+ 101 54
spec 2758 54 2759
+ 116 54
= 0 2798
= 2798 0
+ 101 1
s 2801
+ 116 1
s 2803
= 2804 152
add0 101
law 2806
refl 2802
law 2808
subst 2805 2801 101 2807 2809
addS 101 1
law 2811
subst 2800 2802 520 2810 2812
refl 2796
law 2814
subst 2799 2796 520 2813 2815
subst 2795 2796 996 2797 2816
refl 521
law 2818
subst 2794 520 996 2817 2819
subst 2735 2781 2746 2793 2820
subst 2735 2746 2747 2780 2821
subst 2744 152 8 2745 2822
subst 2735 124 20 2743 2823
mp 639 2733 2824
intro 2825
mp 2029 331 2826
intro 2827
gen 2828
mp 155 2732 2829
intro 2830
dne 2831
mp 642 331 2832
intro 2833
= 101 102
subst 2688 0 1 331 2706
= 0 2801
refl 1466
law 2838
subst 2837 1466 20 1468 2839
subst 2835 1 0 2836 2840
subst 1201 28 8 331 2841
mp 40 331 2842
intro 2843
dne 2844
mp 642 331 2845
intro 2846
mp 151 2834 2847
intro 2848
dne 2849
mp 642 331 2850
intro 2851
gen 2852
mp 96 331 2853
intro 2854
dne 2855
intro 2856
intro 2857
gen 2858
gen 2859
mp 175 2730 2860
intro 2861
= 11 135
imp 2863 83
all 2864
imp 2865 83
imp 196 2866
all 2867
imp 165 2868
all 2869
imp 86 83
= 11 1
imp 2872 83
all 2873
imp 2874 83
imp 2871 2875
all 2876
ind 165
mp 86 331 659
intro 2879
dne 2880
intro 2881
gen 2882
mp 2877 2878 2883
= 28 520
imp 2885 83
all 2886
imp 2887 83
= 11 612
imp 2889 83
all 2890
imp 2891 83
spec 142 0 331
spec 141 20 2893
imp 287 83
= 11 116
imp 2896 83
all 2897
imp 2898 83
imp 2895 2899
spec 2900 0 331
= 2025 9
imp 2902 83
all 2903
imp 2904 83
imp 287 2905
spec 142 20 331
spec 2906 0 2907
mp 110 2908 331
subst 2109 152 8 2745 2909
mp 642 331 2910
intro 2911
mp 2692 2901 2912
mp 2696 2894 2913
subst 2892 152 8 2745 2914
mp 2888 331 2915
intro 2916
gen 2917
mp 155 2732 2918
intro 2919
dne 2920
mp 2866 331 2921
intro 2922
= 11 520
imp 2924 83
all 2925
imp 2926 83
spec 86 9 331
subst 2927 1 0 2836 2928
mp 2866 331 2929
intro 2930
mp 151 2923 2931
intro 2932
dne 2933
intro 2934
gen 2935
intro 2936
gen 2937
mp 2870 2884 2938
mp 166 2862 2939
intro 2940
= 152 1
imp 2942 83
= 9 152
imp 2944 83
all 2945
imp 2946 83
imp 2943 2947
imp 157 2948
all 2949
imp 2003 83
= 1 152
imp 2952 83
all 2953
imp 2954 83
imp 2951 2955
ind 157
mp 2003 331 2009
intro 2958
dne 2959
intro 2960
mp 2956 2957 2961
= 152 152
spec 2945 0 331
refl 152
law 2965
mp 2963 2964 2966
intro 2967
intro 2968
intro 2969
gen 2970
mp 2950 2962 2971
mp 158 2941 2972
intro 2973
nz 0
law 2975
+ 8 152
= 2977 1258
+ 0 9
= 2979 2
= 9 1
imp 2980 2981
+ 0 135
= 2983 16
= 135 8
imp 2984 2985
all 2986
spec 49 152 331
spec 2987 1 2988
spec 2982 8 2989
+ 20 9
= 2991 0
= 0 1466
refl 1258
law 2994
subst 2993 1258 8 1260 2995
subst 2118 8 1258 2996 331
+ 54 16
= 0 2117
+ 1042 8
= 3000 0
= 2124 210
= 28 45
spec 18 8 331
spec 3003 0 3004
refl 2123
law 3006
subst 3002 11 16 3005 3007
+ 1042 0
+ 54 28
= 3009 3010
spec 2789 8 2790
spec 3011 0 3012
subst 3001 2123 2998 3008 3013
= 2117 16
spec 3003 54 3004
+ 20 54
= 0 3017
= 3017 0
s 1466
= 3020 152
refl 2641
law 3022
subst 3021 1258 8 1260 3023
addS 8 1
law 3025
subst 3019 2641 9 3024 3026
refl 2637
law 3028
subst 3018 2637 9 3027 3029
subst 1040 2637 1041 3016 3030
refl 10
law 3032
subst 3015 9 1041 3031 3033
subst 2118 2787 2998 3014 3034
subst 2999 10 2998 3035 3033
+ 8 210
+ 20 1041
= 3038 0
+ 20 210
= 3040 3010
+ 101 11
+ 8 102
= 3042 3043
all 3044
spec 37 8 331
spec 3045 54 3046
spec 3041 0 3047
subst 3039 2123 2998 3008 3048
= 2991 28
refl 2977
law 3051
subst 3050 152 210 2652 3052
subst 2992 3037 2998 3049 3053
subst 2992 2998 10 3036 3054
subst 2992 10 1258 2997 3055
mp 2978 2990 3056
mp 2942 2976 3057
mp 83 331 3058
intro 3059
gen 3060
mp 146 331 3061
intro 3062
dne 3063
intro 3064
gen 3065
mp 149 2974 3066
intro 3067
= 521 135
imp 3069 83
all 3070
imp 3071 83
spec 3070 0 331
+ 520 8
= 3074 152
= 0 124
refl 28
law 3077
subst 3076 28 8 331 3078
subst 508 8 28 3079 510
= 3074 0
+ 54 45
s 28
s 124
= 0 3084
= 3084 0
+ 45 54
+ 8 101
+ 3088 54
= 3089 0
+ 0 1042
= 3037 2123
spec 37 0 331
spec 36 54 3093
spec 3092 20 3094
+ 0 3017
+ 8 2796
= 3097 11
= 102 2662
spec 18 20 331
spec 3099 54 3100
refl 3096
law 3102
subst 3098 3017 1042 3101 3103
+ 3088 0
= 3105 3043
spec 26 0 331
spec 25 20 3107
spec 3106 54 3108
subst 3090 3096 3091 3104 3109
subst 3090 3091 3082 3095 3110
s 45
= 0 3089
+ 45 1
s 3114
+ 3088 1
s 3116
= 3117 152
add0 45
law 3119
refl 3115
law 3121
subst 3118 3114 45 3120 3122
addS 45 1
law 3124
subst 3090 3115 3112 3123 3125
refl 3087
law 3127
subst 3113 3087 3112 3126 3128
= 3084 152
spec 3099 0 3100
refl 3083
law 3132
subst 3130 28 45 3131 3133
subst 3086 3112 3087 3129 3134
subst 3086 3087 3082 3111 3135
subst 3085 3083 3082 3136 3133
+ 996 8
= 3138 0
+ 54 124
= 3140 210
refl 3010
law 3142
subst 3141 28 45 3131 3143
= 2781 2754
spec 2789 20 2790
spec 3145 0 3146
subst 3139 3010 3082 3144 3147
= 3074 16
= 520 0
= 0 2796
= 2796 0
= 2802 152
refl 3020
law 3154
subst 3153 1466 20 1468 3155
addS 20 1
law 3157
subst 3152 3020 135 3156 3158
refl 3017
law 3160
subst 3151 3017 135 3159 3161
subst 3150 3017 1042 3101 3162
refl 136
law 3164
subst 3149 135 1042 3163 3165
subst 3081 3009 3082 3148 3166
subst 3081 3082 3083 3137 3167
subst 3075 28 8 3080 3168
mp 137 3073 3169
intro 3170
mp 3072 331 3171
intro 3172
gen 3173
mp 96 331 3174
intro 3175
dne 3176
intro 3177
gen 3178
gen 3179
mp 143 3068 3180
intro 3181
+ 380 0
= 3183 122
imp 3184 83
all 3185
imp 3186 83
+ 526 0
= 3188 380
imp 3189 83
all 3190
imp 3191 83
+ 380 11
= 3193 122
spec 3190 11 331
+ 526 21
= 3196 2662
+ 221 8
= 0 221
= 0 531
refl 3198
law 3201
subst 3200 3198 116 331 3202
refl 116
law 3204
subst 3199 116 3198 3203 3205
+ 531 0
= 3196 3207
= 0 2755
refl 102
law 3210
subst 3209 102 20 331 3211
subst 2736 20 102 3212 2742
= 3196 0
+ 101 221
+ 8 3215
+ 0 3216
+ 3198 102
+ 531 2755
= 0 3219
= 3219 0
+ 8 221
+ 3222 2662
+ 20 220
+ 8 116
+ 3224 3225
= 3226 0
+ 0 3215
+ 8 3228
spec 3045 0 3046
spec 35 3215 3230
+ 221 2662
+ 8 3232
+ 220 3225
+ 20 3234
= 3235 28
= 3234 0
+ 0 380
+ 8 526
= 3239 11
+ 0 220
= 317 3241
spec 18 221 331
spec 3242 101 3243
refl 3238
law 3245
subst 3240 380 3215 3244 3246
+ 408 11
+ 8 409
= 3248 3249
all 3250
spec 37 221 331
spec 3251 0 3252
spec 2560 101 3253
subst 3237 3238 3228 3247 3254
refl 3233
law 3256
subst 3236 3232 3228 3255 3257
+ 3224 0
+ 20 317
= 3259 3260
= 713 3042
all 3262
spec 26 8 331
spec 3263 221 3264
spec 3261 2662 3265
subst 3227 3233 3229 3258 3266
subst 3227 3229 3217 3231 3267
+ 3222 102
+ 3224 2755
= 3270 3259
refl 3269
law 3272
subst 3271 102 2662 2760 3273
+ 0 2755
= 3219 3275
spec 3242 8 3243
refl 3218
law 3278
subst 3276 3198 3222 3277 3279
subst 3221 3269 3223 3274 3280
subst 3221 3223 3217 3268 3281
subst 3220 3218 3217 3282 3279
+ 3215 16
+ 116 220
+ 3285 2656
= 3286 0
+ 0 3222
+ 101 3288
+ 8 3224
+ 116 3290
= 3291 0
+ 101 3222
+ 0 3293
+ 116 3224
+ 8 3295
= 3296 11
+ 116 28
+ 20 117
= 3298 3299
spec 2770 8 2771
spec 3300 221 3301
refl 3294
law 3303
subst 3297 3293 3216 3302 3304
+ 116 11
+ 8 117
= 3306 3307
spec 2770 0 2771
spec 3308 3222 3309
subst 3292 3294 3217 3305 3310
+ 221 16
+ 101 3312
+ 220 2656
+ 116 3314
= 3315 117
= 3314 0
+ 0 3198
+ 8 531
= 3319 11
refl 3318
law 3321
subst 3320 3198 3222 3277 3322
spec 2560 8 3253
subst 3317 3318 3288 3323 3324
refl 3313
law 3326
subst 3316 3312 3288 3325 3327
+ 3285 0
+ 116 317
= 3329 3330
+ 3198 0
= 3332 2767
all 3333
spec 26 101 331
spec 3334 221 3335
spec 3331 16 3336
subst 3287 3313 3289 3328 3337
subst 3287 3289 3217 3311 3338
+ 3215 11
+ 3285 21
= 3341 3329
refl 3340
law 3343
subst 3342 11 16 3005 3344
= 3196 738
refl 3193
law 3347
subst 3346 380 3215 3244 3348
subst 3214 3340 3284 3345 3349
subst 3214 3284 3217 3339 3350
subst 3214 3217 3218 3283 3351
subst 3208 102 20 3213 3352
subst 3197 3198 116 3206 3353
mp 3194 3195 3354
intro 3355
mp 3192 331 3356
intro 3357
gen 3358
mp 105 331 3359
intro 3360
dne 3361
mp 3187 331 3362
intro 3363
gen 3364
mp 120 331 3365
intro 3366
dne 3367
intro 3368
intro 3369
gen 3370
gen 3371
gen 3372
gen 3373
mp 134 3182 3374
intro 3375
= 297 101
imp 3377 83
all 3378
imp 3379 83
= 3306 20
spec 3378 11 331
+ 221 21
= 3383 0
= 3383 16
= 0 116
= 0 1444
refl 2755
law 3388
subst 3387 2755 101 331 3389
refl 101
law 3391
subst 3386 101 2755 3390 3392
+ 0 3225
+ 2755 0
+ 1444 8
= 0 3396
= 3396 0
+ 3225 0
+ 20 221
+ 3400 8
= 3401 0
+ 8 2584
spec 35 116 3230
+ 20 3198
= 3405 28
spec 2461 0 2462
refl 3307
law 3408
subst 3406 117 2584 3407 3409
+ 3400 0
+ 20 297
= 3411 3412
spec 3263 116 3264
spec 3413 0 3414
subst 3402 3307 3403 3410 3415
subst 3402 3403 3394 3404 3416
= 3396 16
spec 2461 8 2462
refl 3395
law 3420
subst 3418 2755 3225 3419 3421
subst 3398 3399 3394 3417 3422
subst 3397 3395 3394 3423 3421
+ 116 16
+ 221 2656
= 3426 0
+ 8 1444
= 3428 11
refl 3275
law 3430
subst 3429 2755 3225 3419 3431
spec 2561 0 2562
spec 2769 8 3433
subst 3427 3275 3394 3432 3434
= 3383 297
refl 3306
law 3437
subst 3436 11 16 3005 3438
subst 3384 3425 3394 3435 3439
subst 3384 3394 3395 3424 3440
subst 3385 2755 101 3393 3441
subst 3384 102 20 3213 3442
mp 3381 3382 3443
intro 3444
mp 3380 331 3445
intro 3446
gen 3447
mp 105 331 3448
intro 3449
dne 3450
mp 327 331 3451
intro 3452
gen 3453
mp 105 331 3454
intro 3455
dne 3456
intro 3457
intro 3458
gen 3459
gen 3460
gen 3461
mp 115 3376 3462
intro 3463
= 1258 0
spec 95 1 331
= 1466 0
subst 3467 8 0 331 1260
mp 3465 3466 3468
intro 3469
intro 3470
gen 3471
gen 3472
mp 100 3464 3473
intro 3474
= 2634 152
spec 89 54 331
= 0 9
subst 3478 152 210 2652 2966
subst 2639 210 152 3479 2636
mp 3476 3477 3480
intro 3481
gen 3482
mp 92 3475 3483
intro 3484
spec 84 0 331
mp 6 3486 2619
intro 3487
gen 3488
mp 87 3485 3489
intro 3490
* 202 8
= 3492 0
* 0 21
* 8 202
= 3495 0
* 0 20
+ 3497 64
* 8 101
* 8 20
+ 3499 3500
= 3501 0
+ 70 64
+ 2420 3500
= 3504 2422
spec 66 0 331
spec 65 8 3506
refl 3503
law 3508
subst 3505 64 59 3507 3509
+ 0 3500
= 3501 3511
spec 65 20 3506
refl 3498
law 3514
subst 3512 3497 70 3513 3515
subst 3502 3503 77 3510 3516
* 8 102
+ 3499 59
= 3518 3519
spec 74 0 331
spec 73 20 3521
spec 3520 8 3522
subst 3496 3498 77 3517 3523
* 202 0
* 0 202
= 3525 3526
spec 66 21 331
spec 3527 0 3528
subst 3493 3494 77 3524 3529
gen 3530
gen 3531
gen 3532
mp 81 3491 3533
intro 3534
* 20 2977
* 20 152
+ 69 3537
= 3536 3538
imp 72 3539
all 3540
* 8 2
* 8 1
+ 59 3543
= 3542 3544
ind 72
* 20 1258
= 3547 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3551 3552
* 20 1
= 0 3554
mul0 8
law 3556
refl 3543
law 3558
subst 3555 3543 1 3557 3559
refl 3550
law 3561
subst 3553 1 3543 3560 3562
= 0 3551
add0 59
law 3565
subst 3564 3550 59 3566 3562
subst 3549 3550 3544 3563 3567
= 3547 70
refl 3542
law 3570
subst 3569 2 0 1502 3571
subst 3548 59 3544 3568 3572
mp 3545 3546 3573
* 101 2991
= 3575 0
* 20 12
* 101 2068
= 3578 0
+ 68 20
* 101 21
+ 3581 101
= 3582 0
+ 71 20
* 101 20
+ 3585 2420
+ 3586 101
= 3587 0
+ 70 20
+ 69 3589
+ 2420 101
+ 3585 3591
+ 3585 0
= 3592 3593
* 101 9
= 0 3595
mulS 20 0
law 3597
refl 3537
law 3599
subst 3596 3537 3589 3598 3600
refl 3590
law 3602
subst 3594 3589 3537 3601 3603
+ 3586 0
+ 3585 2422
= 3605 3606
* 116 101
+ 3608 8
+ 3609 0
+ 3608 11
= 3610 3611
all 3612
spec 26 69 331
spec 3613 70 3614
spec 3607 20 3615
subst 3588 3590 3538 3604 3616
= 3582 2662
refl 3580
law 3619
subst 3618 68 71 331 3620
subst 3583 3584 3538 3617 3621
mulS 20 11
law 3623
subst 3579 3580 3538 3622 3624
* 101 0
= 3575 3626
addS 8 0
law 3628
refl 3536
law 3630
subst 3627 2977 12 3629 3631
subst 3576 3577 3538 3625 3632
intro 3633
gen 3634
mp 3541 3574 3635
gen 3636
gen 3637
mp 75 3535 3638
intro 3639
* 8 152
* 152 8
= 3641 3642
imp 65 3643
all 3644
* 0 1
= 3646 51
ind 65
= 3543 0
= 0 804
refl 51
law 3651
subst 3650 51 1 1289 3652
mul0 0
law 3654
subst 3649 1 51 3653 3655
mp 3647 3648 3656
* 20 9
= 3658 0
+ 59 8
+ 69 20
= 3661 0
+ 64 8
* 9 20
= 0 3664
spec 62 0 331
spec 61 8 3666
refl 3642
law 3668
subst 3665 3642 3663 3667 3669
= 3661 45
refl 3660
law 3672
subst 3671 59 64 331 3673
subst 3662 3663 3642 3670 3674
mulS 8 0
law 3676
subst 3659 3660 3642 3675 3677
intro 3678
gen 3679
mp 3645 3657 3680
gen 3681
mp 67 3640 3682
intro 3683
* 9 152
+ 3641 152
= 3685 3686
imp 61 3687
all 3688
* 152 1
+ 3646 1
= 3690 3691
ind 61
* 9 1
= 3694 0
+ 3543 1
= 0 3696
add0 3646
law 3698
refl 3691
law 3700
subst 3697 3691 3646 3699 3701
= 0 3543
refl 3646
law 3704
subst 3703 3646 1 3655 3705
subst 1664 3646 3691 3702 3706
mul0 152
law 3708
subst 3695 1 3691 3707 3709
mp 3692 3693 3710
* 135 9
= 3712 0
+ 58 9
* 135 8
+ 3715 135
= 3716 0
+ 60 9
+ 69 8
+ 3719 135
= 3720 0
+ 60 8
s 3722
+ 3719 20
s 3724
= 3725 0
+ 3660 0
s 3727
+ 3661 8
s 3729
= 3730 0
+ 3660 152
+ 3661 9
= 3733 2979
= 0 3658
refl 3641
law 3736
subst 3735 3641 3660 3677 3737
refl 3732
law 3739
subst 3734 3660 3641 3738 3740
= 0 3733
addS 3660 0
law 3743
subst 3742 3732 3728 3744 3740
subst 3731 3732 3686 3741 3745
= 3725 152
+ 3719 0
+ 3552 8
= 3748 3749
+ 3585 8
+ 3751 0
+ 3593 8
= 3752 3753
all 3754
spec 32 59 331
spec 3755 0 3756
spec 3750 8 3757
refl 3723
law 3759
subst 3747 3722 3727 3758 3760
subst 3726 3728 3686 3746 3761
addS 60 8
law 3763
subst 3721 3723 3686 3762 3764
= 3716 2983
refl 3714
law 3767
subst 3766 58 60 331 3768
subst 3717 3718 3686 3765 3769
mulS 9 0
law 3771
subst 3713 3714 3686 3770 3772
intro 3773
gen 3774
mp 3689 3711 3775
gen 3776
mp 63 3684 3777
intro 3778
* 54 152
= 3780 152
imp 56 3781
all 3782
* 54 1
= 3784 1
ind 56
mul0 54
law 3787
mp 3785 3786 3788
* 54 9
= 3790 0
= 2119 0
s 980
s 2128
= 3794 0
s 55
s 794
= 3797 152
refl 3796
law 3799
subst 3798 55 0 331 3800
= 3794 152
add0 55
law 3803
refl 3793
law 3805
subst 3802 980 55 3804 3806
subst 3795 3796 152 3801 3807
addS 55 1
law 3809
subst 3792 3793 152 3808 3810
mulS 54 0
law 3812
subst 3791 982 152 3811 3813
intro 3814
gen 3815
mp 3783 3789 3816
mp 57 3779 3817
intro 3818
* 1 152
= 3820 1
imp 52 3821
all 3822
* 1 1
= 3824 1
ind 52
mul0 1
law 3827
mp 3825 3826 3828
* 1 9
= 3830 0
= 2191 0
add0 51
law 3833
subst 3832 51 1 331 3834
mulS 1 0
law 3836
subst 3831 1162 1 3835 3837
intro 3838
gen 3839
mp 3823 3829 3840
mp 53 3819 3841
intro 3842
= 102 28
= 101 20
imp 3844 3845
= 117 11
imp 3847 1438
all 3848
spec 43 20 331
spec 3849 8 3850
spec 3846 0 3851
= 3088 0
spec 17 8 2635
subst 3853 16 11 3854 331
subst 1018 45 11 3855 3131
mp 39 3852 3856
intro 3857
gen 3858
gen 3859
gen 3860
mp 50 3843 3861
intro 3862
+ 20 152
= 3864 2977
imp 3865 40
imp 41 3866
all 3867
= 1258 2
imp 3869 93
ind 41
subst 3467 2 0 1502 331
subst 201 1258 0 3872 2996
intro 3873
mp 3870 3871 3874
= 3083 12
inj 28 11
law 3877
+ 101 9
= 3879 0
subst 3880 2977 12 3629 331
= 0 3879
addS 20 0
law 3883
refl 3864
law 3885
subst 3882 3864 3083 3884 3886
subst 3086 3864 12 3881 3887
mp 3876 3878 3888
mp 39 331 3889
intro 3890
intro 3891
gen 3892
mp 3868 3875 3893
gen 3894
gen 3895
mp 44 3863 3896
intro 3897
+ 101 21
= 3899 0
+ 202 8
= 3901 0
+ 2656 0
+ 2657 0
+ 20 102
= 3904 3905
spec 3263 20 3264
spec 3906 0 3907
= 3901 16
spec 3099 8 3100
refl 22
law 3911
subst 3909 21 2656 3910 3912
subst 3902 3903 34 3908 3913
= 0 3901
+ 202 0
+ 101 28
= 3916 3917
= 3395 3306
all 3919
spec 26 20 331
spec 3920 8 3921
spec 3918 0 3922
subst 3915 22 23 3923 3912
subst 3900 22 34 3914 3924
gen 3925
gen 3926
gen 3927
mp 38 3898 3928
intro 3929
+ 20 16
+ 124 20
= 0 3932
spec 3920 0 3921
spec 3262 8 3934
refl 29
law 3936
subst 3933 29 3931 3935 3937
= 3899 102
refl 23
law 3940
subst 3939 11 16 3005 3941
subst 3900 3931 29 3938 3942
subst 3902 23 29 3943 3923
gen 3944
gen 3945
gen 3946
mp 33 3930 3947
intro 3948
+ 21 152
+ 20 2977
= 3950 3951
imp 24 3952
all 3953
+ 11 1
+ 8 2
= 3955 3956
ind 24
+ 21 1
= 3959 0
= 21 28
= 0 1258
refl 2
law 3963
subst 3962 2 0 1502 3964
refl 11
law 3966
subst 3961 0 2 3965 3967
add0 11
law 3969
subst 3960 11 3956 3968 3970
mp 3957 3958 3971
+ 202 9
= 3973 0
s 22
s 3901
= 3976 0
s 23
s 3899
= 3979 0
+ 20 12
+ 101 2068
= 3982 102
= 0 2991
subst 3984 2977 12 3629 3052
refl 3981
law 3986
subst 3983 12 2977 3985 3987
= 0 3982
addS 20 11
law 3990
subst 3989 3981 3978 3991 3987
subst 3980 3981 3951 3988 3992
= 3976 152
refl 3975
law 3995
subst 3994 22 23 331 3996
subst 3977 3978 3951 3993 3997
addS 21 0
law 3999
subst 3974 3975 3951 3998 4000
intro 4001
gen 4002
mp 3954 3972 4003
gen 4004
gen 4005
mp 27 3949 4006
intro 4007
+ 152 8
= 2977 4009
imp 17 4010
all 4011
= 2 5
ind 17
= 0 1252
refl 5
law 4016
subst 4015 5 0 2619 4017
subst 3465 0 5 4018 1502
mp 4013 4014 4019
s 16
+ 9 20
= 0 4022
spec 14 0 331
spec 13 8 4024
refl 4009
law 4026
subst 4023 4009 4021 4025 4027
= 2068 152
subst 4029 11 16 331 2293
subst 2122 4021 4009 4028 4030
subst 2992 12 4009 4031 3629
intro 4032
gen 4033
mp 4012 4020 4034
gen 4035
mp 19 4008 4036
intro 4037
+ 9 152
s 2977
= 4039 4040
imp 13 4041
all 4042
+ 152 1
= 4044 2640
ind 13
+ 9 1
= 4047 0
subst 2944 0 2 3965 2966
add0 152
law 4050
subst 4048 152 2640 4049 4051
mp 4045 4046 4052
+ 135 9
= 4054 0
s 10
s 2117
= 4057 0
s 12
s 2068
= 4060 152
refl 4059
law 4062
subst 4061 12 2977 3985 4063
= 4057 152
refl 4056
law 4066
subst 4065 10 12 331 4067
subst 4058 4059 4040 4064 4068
addS 9 0
law 4070
subst 4055 4056 4040 4069 4071
intro 4072
gen 4073
mp 4043 4053 4074
gen 4075
mp 15 4038 4076
intro 4077
+ 1 152
= 4079 152
imp 6 4080
all 4081
ind 6
mp 1053 4083 1266
+ 1 9
= 4085 0
s 5
s 1252
= 4088 152
refl 4087
law 4090
subst 4089 5 0 331 4091
addS 1 0
law 4093
subst 4086 4087 152 4092 4094
intro 4095
gen 4096
mp 4082 4084 4097
mp 7 4078 4098
intro 4099
gen 1502
mp 4 4100 4101"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((n4 = (n0 + n5)) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (n2 = 0))) → ((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (n4 = (n0 + n5)))) → ((∃ n5 : Nat, ((n3 + n5) = n0)) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
