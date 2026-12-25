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
= 27 9
imp 44 5
all 45
imp 46 5
imp 47 5
imp 43 48
imp 38 49
imp 24 50
all 51
all 52
all 53
all 54
all 55"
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
hyp
spec 148 0 309
= 136 101
imp 311 83
all 312
imp 313 83
imp 110 171
imp 314 315
s 101
+ 317 0
= 318 20
imp 319 83
all 320
imp 321 83
= 318 8
imp 323 83
all 324
imp 325 83
imp 97 326
imp 322 327
all 328
spec 114 152 309
spec 329 8 330
spec 316 0 331
mp 192 332 309
= 28 221
imp 334 83
all 335
imp 336 83
= 102 220
imp 338 83
all 339
imp 340 83
+ 220 0
= 342 8
imp 343 83
all 344
imp 345 83
imp 346 110
imp 341 347
= 117 20
imp 349 83
all 350
imp 351 83
imp 97 287
imp 352 353
all 354
spec 114 8 309
spec 355 116 356
spec 348 0 357
mp 337 358 309
mp 301 359 309
mp 97 333 360
mp 147 310 361
intro 362
intro 363
mp 305 309 309
intro 365
intro 366
mp 307 309 367
intro 368
dne 369
mp 305 364 370
intro 371
mp 301 309 309
intro 373
intro 374
mp 307 309 375
intro 376
dne 377
mp 301 372 378
intro 379
= 8 297
imp 381 83
imp 305 382
imp 383 83
imp 384 83
all 385
imp 386 83
= 297 116
imp 388 83
all 389
imp 390 83
= 122 101
imp 391 392
= 117 221
imp 394 83
all 395
imp 396 83
= 20 1
imp 397 398
imp 399 83
imp 393 400
imp 401 83
= 342 221
imp 403 83
all 404
imp 405 83
+ 221 101
= 407 116
imp 406 408
= 297 220
imp 410 83
all 411
imp 412 83
= 101 1
imp 413 414
imp 415 83
imp 409 416
imp 417 83
= 10 221
imp 419 83
all 420
imp 421 83
= 8 342
imp 423 83
imp 422 424
imp 425 83
imp 426 83
all 427
imp 428 83
imp 422 83
imp 346 430
imp 431 83
imp 429 432
imp 418 433
v n7
+ 435 0
= 436 220
imp 437 83
all 438
imp 439 83
+ 220 8
= 441 221
imp 440 442
= 342 435
imp 444 83
all 445
imp 446 83
imp 447 268
imp 448 83
imp 443 449
imp 450 83
= 8 436
imp 452 83
imp 276 453
imp 454 83
imp 455 83
all 456
imp 457 83
= 436 8
imp 459 83
all 460
imp 461 83
= 10 220
imp 463 83
all 464
imp 465 83
imp 466 83
imp 462 467
imp 468 83
imp 458 469
imp 451 470
all 471
v n8
+ 473 0
= 474 101
imp 475 83
all 476
imp 477 83
+ 435 8
= 479 20
imp 478 480
= 102 473
imp 482 83
all 483
imp 484 83
imp 485 268
imp 486 83
imp 481 487
imp 488 83
= 8 474
imp 490 83
imp 276 491
imp 492 83
imp 493 83
all 494
imp 495 83
= 474 8
imp 497 83
all 498
imp 499 83
imp 500 288
imp 501 83
imp 496 502
imp 489 503
all 504
all 505
spec 295 116 309
spec 506 101 507
spec 472 20 508
spec 434 0 509
mp 402 510 309
mp 387 511 309
mp 308 380 512
intro 513
intro 514
intro 515
gen 516
gen 517
gen 518
gen 519
gen 520
intro 521
= 297 20
imp 523 83
all 524
imp 525 83
= 136 116
imp 527 83
all 528
imp 529 83
imp 530 83
imp 526 531
imp 532 83
imp 397 83
= 0 20
refl 8
law 536
subst 535 8 117 309 537
= 342 441
imp 539 83
all 540
imp 541 83
spec 246 116 309
spec 542 0 543
subst 346 117 8 538 544
mp 526 309 545
+ 220 116
= 10 547
imp 548 83
all 549
imp 550 83
+ 220 20
s 552
+ 553 0
= 554 441
imp 555 83
all 556
imp 557 83
imp 171 558
+ 435 20
s 560
+ 561 0
= 562 479
imp 563 83
all 564
imp 565 83
imp 171 566
all 567
spec 256 116 309
spec 568 0 569
spec 559 20 570
mp 276 571 309
subst 551 117 8 538 572
subst 326 122 101 309 573
mp 530 546 574
intro 575
intro 576
imp 406 388
imp 413 150
imp 579 83
imp 578 580
imp 581 83
imp 582 578
= 28 220
imp 584 83
all 585
imp 586 83
= 11 221
imp 587 588
= 342 20
imp 590 83
all 591
imp 592 83
imp 593 150
imp 594 83
imp 589 595
imp 596 83
imp 597 589
all 598
spec 187 101 309
spec 599 116 600
spec 583 20 601
mp 402 602 309
s 221
+ 604 0
= 605 116
imp 606 83
all 607
imp 608 83
= 297 604
imp 610 83
all 611
imp 612 83
s 220
= 342 614
imp 615 83
all 616
imp 617 83
+ 614 0
= 619 8
imp 620 83
all 621
imp 622 83
imp 623 346
imp 618 624
= 436 20
imp 626 83
all 627
imp 628 83
imp 97 462
imp 629 630
all 631
s 116
spec 114 116 309
spec 632 633 634
spec 625 101 635
spec 91 116 309
mp 613 636 637
imp 301 83
imp 639 422
spec 194 101 309
spec 640 116 641
mp 534 642 309
mp 609 638 643
mp 391 603 644
mp 392 577 645
mp 533 309 646
intro 647
= 10 1
imp 649 83
all 650
imp 651 83
= 136 1
imp 653 83
all 654
imp 655 83
imp 86 171
imp 656 657
spec 329 1 330
spec 658 0 659
imp 582 579
imp 597 594
all 662
spec 260 101 309
spec 663 116 664
spec 661 20 665
mp 402 666 309
mp 397 667 309
subst 171 20 1 668 309
mp 652 660 669
spec 86 0 309
mp 86 670 671
mp 147 310 672
intro 673
dne 674
mp 533 309 675
intro 676
mp 534 648 677
intro 678
dne 679
intro 680
mp 277 309 309
intro 682
intro 683
mp 279 309 684
intro 685
dne 686
mp 277 681 687
intro 688
mp 276 309 309
intro 690
intro 691
mp 279 309 692
intro 693
dne 694
mp 276 689 695
mp 533 309 696
intro 697
gen 698
mp 282 309 699
intro 700
dne 701
intro 702
intro 703
gen 704
gen 705
gen 706
gen 707
mp 296 522 708
intro 709
mp 181 309 309
intro 711
intro 712
mp 183 309 713
intro 714
dne 715
mp 106 716 309
intro 717
intro 718
gen 719
gen 720
gen 721
mp 261 710 722
intro 723
+ 124 0
= 725 202
imp 726 83
all 727
imp 728 83
imp 729 83
= 123 8
imp 731 83
all 732
imp 733 83
imp 734 83
= 10 122
imp 736 83
all 737
imp 738 83
imp 735 739
spec 194 28 309
spec 740 21 741
+ 8 202
s 743
+ 744 0
= 745 743
imp 746 83
all 747
imp 748 83
+ 0 21
spec 148 750 309
+ 135 124
+ 752 0
= 753 743
imp 754 83
all 755
imp 756 83
= 745 752
imp 758 83
all 759
imp 760 83
+ 20 224
s 762
+ 763 0
+ 317 122
= 764 765
imp 766 83
all 767
imp 768 83
+ 765 0
= 770 8
imp 771 83
all 772
imp 773 83
= 764 8
imp 775 83
all 776
imp 777 83
imp 774 778
imp 769 779
+ 221 116
+ 101 781
s 782
+ 783 0
= 784 20
imp 785 83
all 786
imp 787 83
= 784 8
imp 789 83
all 790
imp 791 83
imp 97 792
imp 788 793
all 794
+ 9 28
s 750
spec 114 797 309
spec 795 796 798
spec 780 750 799
+ 797 1
= 801 796
spec 759 1 309
+ 744 1
= 804 0
* 54 8
* 54 20
+ 807 54
+ 806 808
+ 55 809
= 0 752
= 752 0
+ 213 54
+ 806 813
+ 51 814
* 1 8
+ 807 1
+ 816 817
+ 55 818
+ 815 819
+ 814 818
= 821 809
+ 1 54
= 823 54
* 1 101
+ 825 54
+ 807 826
* 54 101
+ 828 1
+ 213 829
+ 827 830
+ 828 54
+ 807 832
= 831 833
+ 51 827
+ 55 830
+ 835 836
+ 55 833
= 837 838
imp 834 839
imp 824 840
* 1 116
+ 842 54
+ 828 843
* 54 116
+ 845 1
+ 825 846
+ 844 847
= 848 8
+ 51 844
+ 55 847
+ 850 851
+ 55 8
= 852 853
imp 849 854
imp 824 855
all 856
= 823 20
* 1 221
+ 859 54
+ 845 860
* 54 221
+ 862 1
+ 842 863
+ 861 864
= 865 8
+ 51 861
+ 55 864
+ 867 868
= 869 231
imp 866 870
imp 858 871
all 872
all 873
* 1 220
+ 875 54
+ 862 876
+ 877 101
= 878 8
+ 51 877
+ 55 101
+ 880 881
= 882 231
imp 879 883
imp 858 884
all 885
all 886
all 887
+ 51 116
+ 889 881
= 890 231
imp 225 891
imp 858 892
all 893
all 894
all 895
all 896
+ 1 221
= 898 20
+ 889 229
= 900 231
imp 225 901
imp 899 902
all 903
all 904
all 905
all 906
all 907
spec 240 1 309
spec 908 54 909
spec 897 814 910
spec 888 818 911
spec 874 54 912
spec 857 809 913
spec 841 0 914
spec 6 54 309
mp 824 915 916
+ 813 817
= 918 808
+ 54 1
= 920 54
+ 826 829
= 922 832
+ 55 826
+ 51 829
+ 924 925
+ 55 832
= 926 927
imp 923 928
imp 921 929
+ 843 846
= 931 8
+ 55 843
+ 51 846
+ 933 934
= 935 853
imp 932 936
imp 921 937
all 938
= 920 20
+ 860 863
= 941 8
+ 55 860
+ 51 863
+ 943 944
= 945 231
imp 942 946
imp 940 947
all 948
all 949
+ 876 101
= 951 8
+ 55 876
+ 51 101
+ 953 954
= 955 231
imp 952 956
imp 940 957
all 958
all 959
all 960
+ 55 116
+ 962 954
= 963 231
imp 225 964
imp 940 965
all 966
all 967
all 968
all 969
+ 54 221
= 971 20
+ 962 229
= 973 231
imp 225 974
imp 972 975
all 976
all 977
all 978
all 979
all 980
spec 240 54 309
spec 981 1 982
spec 970 813 983
spec 961 817 984
spec 950 54 985
spec 939 808 986
spec 930 8 987
spec 3 54 309
mp 921 988 989
+ 51 54
+ 55 1
+ 991 992
+ 55 54
= 993 994
imp 921 995
imp 824 996
= 920 8
= 993 853
imp 998 999
imp 824 1000
all 1001
= 993 231
imp 998 1003
imp 858 1004
all 1005
all 1006
+ 54 101
= 1008 8
+ 991 881
= 1010 231
imp 1009 1011
imp 858 1012
all 1013
all 1014
all 1015
spec 897 54 910
spec 1016 1 1017
spec 1007 54 1018
spec 1002 54 1019
spec 997 20 1020
mp 824 1021 916
mp 921 1022 989
mp 919 990 1023
mp 822 917 1024
= 28 819
= 9 815
+ 816 827
= 135 1028
= 124 0
+ 1028 0
= 752 1031
imp 1030 1032
imp 1029 1033
= 317 8
= 122 0
= 765 11
imp 1036 1037
imp 1035 1038
all 1039
= 633 8
+ 633 20
= 1042 11
imp 201 1043
imp 1041 1044
all 1045
all 1046
spec 208 9 309
spec 1047 28 1048
spec 1040 815 1049
spec 1034 819 1050
= 135 0
+ 54 8
+ 54 20
= 1054 0
+ 816 813
+ 51 1056
+ 213 1
+ 806 1058
+ 51 1059
+ 1057 1060
+ 1056 1059
= 1062 814
+ 1 1
= 1064 1
+ 213 826
+ 825 1
+ 807 1067
+ 1066 1068
= 1069 827
+ 51 1066
+ 51 1068
+ 1071 1072
= 1073 835
imp 1070 1074
imp 1065 1075
+ 825 843
+ 842 1
+ 828 1078
+ 1077 1079
= 1080 8
+ 51 1077
+ 51 1079
+ 1082 1083
+ 51 8
= 1084 1085
imp 1081 1086
imp 1065 1087
all 1088
= 1064 20
+ 842 860
+ 859 1
+ 845 1092
+ 1091 1093
= 1094 8
+ 51 1091
+ 51 1093
+ 1096 1097
= 1098 231
imp 1095 1099
imp 1090 1100
all 1101
all 1102
+ 859 876
+ 1104 101
= 1105 8
+ 51 1104
+ 1107 954
= 1108 231
imp 1106 1109
imp 1090 1110
all 1111
all 1112
all 1113
+ 889 954
= 1115 231
imp 225 1116
imp 1090 1117
all 1118
all 1119
all 1120
all 1121
spec 908 1 909
spec 1122 1056 1123
spec 1114 1059 1124
spec 1103 1 1125
spec 1089 814 1126
spec 1076 0 1127
spec 3 1 309
mp 1065 1128 1129
+ 813 1058
= 1131 813
+ 826 1067
= 1133 826
+ 51 826
+ 55 1067
+ 1135 1136
= 1137 924
imp 1134 1138
imp 824 1139
+ 843 1078
= 1141 8
+ 51 843
+ 55 1078
+ 1143 1144
= 1145 853
imp 1142 1146
imp 824 1147
all 1148
+ 860 1092
= 1150 8
+ 51 860
+ 55 1092
+ 1152 1153
= 1154 231
imp 1151 1155
imp 858 1156
all 1157
all 1158
+ 51 876
+ 1160 881
= 1161 231
imp 952 1162
imp 858 1163
all 1164
all 1165
all 1166
spec 897 813 910
spec 1167 1058 1168
spec 1159 54 1169
spec 1149 813 1170
spec 1140 8 1171
mp 824 1172 916
+ 51 1
+ 991 1174
= 1175 991
imp 921 1176
imp 1065 1177
= 1175 1085
imp 998 1179
imp 1065 1180
all 1181
= 1175 231
imp 998 1183
imp 1090 1184
all 1185
all 1186
+ 991 954
= 1188 231
imp 1009 1189
imp 1090 1190
all 1191
all 1192
all 1193
spec 1122 54 1123
spec 1194 1 1195
spec 1187 1 1196
spec 1182 54 1197
spec 1178 20 1198
mp 1065 1199 1129
mp 921 1200 989
mp 1132 1173 1201
mp 1063 1130 1202
= 8 1060
= 54 1057
+ 816 1066
= 54 1206
+ 1206 0
= 1054 1208
imp 201 1209
imp 1207 1210
= 54 8
= 101 0
= 1008 11
imp 1213 1214
imp 1212 1215
all 1216
= 1054 11
imp 201 1218
imp 1212 1219
all 1220
all 1221
spec 208 54 309
spec 1222 8 1223
spec 1217 1057 1224
spec 1211 1060 1225
= 54 1056
= 54 0
+ 816 0
= 54 1229
imp 1228 1230
spec 218 0 309
spec 217 54 1232
spec 1231 1056 1233
= 54 813
= 54 214
imp 1228 1236
+ 825 0
= 8 1238
imp 93 1239
all 1240
spec 218 8 309
spec 1241 54 1242
spec 1237 813 1243
= 54 54
= 54 1238
imp 1228 1246
+ 842 0
= 8 1248
imp 93 1249
all 1250
spec 218 20 309
spec 1251 54 1252
spec 1247 54 1253
refl 54
law 1255
mp 1245 1254 1256
mp 1235 1244 1257
mp 1227 1234 1258
mp 1205 1226 1259
+ 816 1068
= 0 1261
= 1261 0
+ 1 8
spec 6 8 309
+ 1 1059
+ 1 1068
= 1267 5
= 1068 0
+ 8 1
add0 8
law 1271
+ 8 1058
+ 20 1067
= 1274 28
= 1067 0
add0 1
law 1277
= 1067 2
spec 52 20 309
refl 1058
law 1281
subst 1279 213 1 1280 1282
subst 1276 1064 1 1278 1283
refl 1273
law 1285
subst 1275 1058 1 1284 1286
+ 0 1067
= 1068 1288
spec 56 8 309
refl 1059
law 1291
subst 1289 806 8 1290 1292
subst 1269 1273 1270 1287 1293
subst 1269 1270 8 1272 1294
refl 1266
law 1296
subst 1268 1059 8 1295 1297
+ 0 1068
= 1261 1299
spec 52 0 309
refl 1060
law 1302
subst 1300 51 1 1301 1303
subst 1263 1266 1264 1298 1304
subst 1263 1264 8 1265 1305
subst 1262 1060 8 1306 1303
mp 1204 1260 1307
subst 1055 1061 815 1203 1308
spec 211 8 309
subst 1052 1053 815 1309 1310
mp 1027 1051 1311
+ 51 818
+ 816 1058
+ 55 1314
+ 1313 1315
+ 818 1314
= 1317 818
+ 213 1067
+ 830 1319
= 1320 830
+ 51 830
+ 55 1319
+ 1322 1323
= 1324 836
imp 1321 1325
imp 824 1326
+ 825 1078
+ 847 1328
= 1329 8
+ 51 847
+ 55 1328
+ 1331 1332
= 1333 853
imp 1330 1334
imp 824 1335
all 1336
+ 842 1092
+ 864 1338
= 1339 8
+ 51 864
+ 55 1338
+ 1341 1342
= 1343 231
imp 1340 1344
imp 858 1345
all 1346
all 1347
* 54 220
+ 1349 1
+ 859 1350
+ 1351 101
= 1352 8
+ 51 1351
+ 1354 881
= 1355 231
imp 1353 1356
imp 858 1357
all 1358
all 1359
all 1360
spec 897 818 910
spec 1361 1314 1362
spec 1348 54 1363
spec 1337 818 1364
spec 1327 0 1365
mp 824 1366 916
+ 817 1058
= 1368 817
+ 829 1067
= 1370 829
+ 51 1067
+ 925 1372
= 1373 925
imp 1371 1374
imp 1065 1375
+ 846 1078
= 1377 8
+ 51 1078
+ 934 1379
= 1380 1085
imp 1378 1381
imp 1065 1382
all 1383
+ 863 1092
= 1385 8
+ 51 1092
+ 944 1387
= 1388 231
imp 1386 1389
imp 1090 1390
all 1391
all 1392
+ 1350 101
= 1394 8
+ 51 1350
+ 1396 954
= 1397 231
imp 1395 1398
imp 1090 1399
all 1400
all 1401
all 1402
spec 1122 817 1123
spec 1403 1058 1404
spec 1393 1 1405
spec 1384 817 1406
spec 1376 8 1407
mp 1065 1408 1129
+ 992 1174
= 1410 992
imp 1065 1411
imp 921 1412
= 1064 8
= 1410 853
imp 1414 1415
imp 921 1416
all 1417
= 1410 231
imp 1414 1419
imp 940 1420
all 1421
all 1422
+ 1 101
= 1424 8
+ 992 954
= 1426 231
imp 1425 1427
imp 940 1428
all 1429
all 1430
all 1431
spec 970 1 983
spec 1432 1 1433
spec 1423 54 1434
spec 1418 1 1435
spec 1413 20 1436
mp 921 1437 989
mp 1065 1438 1129
mp 1369 1409 1439
mp 1318 1367 1440
= 0 1315
= 20 1313
+ 816 830
= 101 1444
+ 1444 0
= 124 1446
imp 93 1447
imp 1445 1448
= 116 8
= 122 11
imp 201 1451
imp 1450 1452
all 1453
= 221 8
+ 221 20
= 1456 11
imp 201 1457
imp 1455 1458
all 1459
all 1460
spec 208 20 309
spec 1461 0 1462
spec 1454 1313 1463
spec 1449 1315 1464
= 0 1444
= 1444 0
+ 1 20
spec 6 20 309
+ 1 818
+ 1 830
= 1471 5
= 830 0
+ 1 817
+ 1 829
= 1475 5
= 829 0
+ 20 1
add0 20
law 1479
= 829 2
spec 56 20 309
refl 817
law 1483
subst 1481 807 20 1482 1484
subst 1477 1478 20 1480 1485
refl 1474
law 1487
subst 1476 817 20 1486 1488
+ 0 829
= 830 1490
spec 52 8 309
refl 818
law 1493
subst 1491 816 1 1492 1494
subst 1473 1474 1468 1489 1495
subst 1473 1468 20 1469 1496
refl 1470
law 1498
subst 1472 818 20 1497 1499
+ 0 830
= 1444 1501
refl 1313
law 1503
subst 1502 51 1 1301 1504
subst 1467 1470 1468 1500 1505
subst 1467 1468 20 1469 1506
subst 1466 1313 20 1507 1504
mp 1443 1465 1508
+ 806 1319
= 0 1510
= 1510 0
add0 0
law 1513
+ 0 1314
+ 8 1319
= 1516 11
= 1319 0
+ 1 1058
+ 1 1067
= 1520 5
refl 1519
law 1522
subst 1521 1058 1 1284 1523
= 1319 1288
refl 1314
law 1526
subst 1525 816 1 1492 1527
subst 1518 1519 1064 1524 1528
subst 1518 1064 1 1278 1529
refl 1515
law 1531
subst 1517 1314 1 1530 1532
+ 0 1319
= 1510 1534
spec 56 0 309
refl 1315
law 1537
subst 1535 55 0 1536 1538
subst 1512 1515 2 1533 1539
subst 1512 2 0 1514 1540
subst 1511 1315 0 1541 1538
mp 1442 1509 1542
subst 1030 1316 819 1441 1543
mp 1026 1312 1544
subst 812 820 810 1025 1545
refl 796
law 1547
subst 811 796 810 1546 1548
+ 51 1314
+ 810 1550
+ 809 1314
= 1552 809
+ 833 1319
= 1554 833
+ 51 1319
+ 838 1556
= 1557 838
imp 1555 1558
imp 921 1559
+ 845 54
+ 828 1561
+ 1562 1328
= 1563 8
+ 55 1562
+ 51 1328
+ 1565 1566
= 1567 853
imp 1564 1568
imp 921 1569
all 1570
+ 862 54
+ 845 1572
+ 1573 1338
= 1574 8
+ 55 1573
+ 51 1338
+ 1576 1577
= 1578 231
imp 1575 1579
imp 940 1580
all 1581
all 1582
+ 1349 54
+ 862 1584
+ 1585 101
= 1586 8
+ 55 1585
+ 1588 954
= 1589 231
imp 1587 1590
imp 940 1591
all 1592
all 1593
all 1594
spec 970 809 983
spec 1595 1314 1596
spec 1583 54 1597
spec 1571 809 1598
spec 1560 0 1599
mp 921 1600 989
+ 808 1058
= 1602 808
+ 832 1067
= 1604 832
+ 927 1372
= 1606 927
imp 1605 1607
imp 921 1608
+ 1561 1078
= 1610 8
+ 55 1561
+ 1612 1379
= 1613 853
imp 1611 1614
imp 921 1615
all 1616
+ 1572 1092
= 1618 8
+ 55 1572
+ 1620 1387
= 1621 231
imp 1619 1622
imp 940 1623
all 1624
all 1625
+ 1584 101
= 1627 8
+ 55 1584
+ 1629 954
= 1630 231
imp 1628 1631
imp 940 1632
all 1633
all 1634
all 1635
spec 970 808 983
spec 1636 1058 1637
spec 1626 54 1638
spec 1617 808 1639
spec 1609 8 1640
mp 921 1641 989
+ 994 1174
= 1643 994
imp 921 1644
imp 921 1645
= 1643 853
imp 998 1647
imp 921 1648
all 1649
= 1643 231
imp 998 1651
imp 940 1652
all 1653
all 1654
+ 994 954
= 1656 231
imp 1009 1657
imp 940 1658
all 1659
all 1660
all 1661
spec 970 54 983
spec 1662 1 1663
spec 1655 54 1664
spec 1650 54 1665
spec 1646 20 1666
mp 921 1667 989
mp 921 1668 989
mp 1603 1642 1669
mp 1553 1601 1670
= 1 1550
= 797 810
+ 806 833
= 744 1674
= 1 0
+ 1674 0
= 804 1677
imp 1676 1678
imp 1675 1679
= 763 8
+ 763 1
= 1682 11
imp 1676 1683
imp 1681 1684
all 1685
= 783 8
+ 783 20
= 1688 11
imp 201 1689
imp 1687 1690
all 1691
all 1692
spec 208 797 309
spec 1693 1 1694
spec 1686 810 1695
spec 1680 1550 1696
= 744 0
+ 54 750
+ 54 743
= 1700 0
+ 806 817
+ 55 1702
+ 1057 1703
+ 1056 1702
= 1705 809
+ 807 829
+ 1066 1707
= 1708 833
+ 55 1707
+ 1071 1710
= 1711 838
imp 1709 1712
imp 824 1713
+ 828 846
+ 1077 1715
= 1716 8
+ 55 1715
+ 1082 1718
= 1719 853
imp 1717 1720
imp 824 1721
all 1722
+ 845 863
+ 1091 1724
= 1725 8
+ 55 1724
+ 1096 1727
= 1728 231
imp 1726 1729
imp 858 1730
all 1731
all 1732
+ 1107 881
= 1734 231
imp 1106 1735
imp 858 1736
all 1737
all 1738
all 1739
spec 897 1056 910
spec 1740 1702 1741
spec 1733 54 1742
spec 1723 809 1743
spec 1714 0 1744
mp 824 1745 916
+ 55 829
+ 1135 1747
= 1748 927
imp 923 1749
imp 824 1750
+ 55 846
+ 1143 1752
= 1753 853
imp 932 1754
imp 824 1755
all 1756
+ 55 863
+ 1152 1758
= 1759 231
imp 942 1760
imp 858 1761
all 1762
all 1763
spec 1167 817 1168
spec 1764 54 1765
spec 1757 808 1766
spec 1751 8 1767
mp 824 1768 916
mp 919 1769 1023
mp 1706 1746 1770
= 750 1703
= 743 0
= 1700 1208
imp 1773 1774
imp 1207 1775
= 762 0
+ 54 762
= 1778 11
imp 1777 1779
imp 1212 1780
all 1781
spec 1222 750 1223
spec 1782 1057 1783
spec 1776 1703 1784
mp 1205 1785 1259
+ 51 1702
+ 1315 1787
+ 1314 1702
= 1789 1702
+ 1319 1707
= 1791 1707
+ 51 1707
+ 1323 1793
= 1794 1710
imp 1792 1795
imp 921 1796
+ 1328 1715
= 1798 8
+ 51 1715
+ 1332 1800
= 1801 853
imp 1799 1802
imp 921 1803
all 1804
+ 1338 1724
= 1806 8
+ 51 1724
+ 1342 1808
= 1809 231
imp 1807 1810
imp 940 1811
all 1812
all 1813
+ 875 1
+ 859 1815
+ 1816 101
= 1817 8
+ 55 1816
+ 1819 954
= 1820 231
imp 1818 1821
imp 940 1822
all 1823
all 1824
all 1825
spec 970 1314 983
spec 1826 1702 1827
spec 1814 54 1828
spec 1805 1702 1829
spec 1797 0 1830
mp 921 1831 989
+ 1058 817
= 1833 817
+ 1067 829
= 1835 829
+ 1372 1747
= 1837 1747
imp 1836 1838
imp 824 1839
+ 1078 846
= 1841 8
+ 1379 1752
= 1843 853
imp 1842 1844
imp 824 1845
all 1846
+ 1092 863
= 1848 8
+ 1387 1758
= 1850 231
imp 1849 1851
imp 858 1852
all 1853
all 1854
+ 1815 101
= 1856 8
+ 51 1815
+ 1858 881
= 1859 231
imp 1857 1860
imp 858 1861
all 1862
all 1863
all 1864
spec 897 1058 910
spec 1865 817 1866
spec 1855 54 1867
spec 1847 817 1868
spec 1840 8 1869
mp 824 1870 916
+ 1174 992
= 1872 992
imp 1065 1873
imp 824 1874
= 1872 853
imp 1414 1876
imp 824 1877
all 1878
= 1872 231
imp 1414 1880
imp 858 1881
all 1882
all 1883
+ 1174 881
= 1885 231
imp 1425 1886
imp 858 1887
all 1888
all 1889
all 1890
spec 897 1 910
spec 1891 1 1892
spec 1884 54 1893
spec 1879 1 1894
spec 1875 20 1895
mp 824 1896 916
mp 1065 1897 1129
mp 1834 1871 1898
mp 1790 1832 1899
= 21 1787
= 8 1510
= 202 0
+ 1510 0
= 743 1904
imp 1903 1905
imp 1902 1906
= 224 0
= 762 11
imp 1908 1909
imp 40 1910
all 1911
spec 208 0 309
spec 207 21 1913
spec 1912 1315 1914
spec 1907 1787 1915
mp 1442 1916 1542
+ 1313 1060
+ 818 1059
= 1919 1702
+ 830 1068
= 1921 1707
+ 1322 1072
= 1923 1793
imp 1922 1924
imp 1065 1925
+ 847 1079
= 1927 8
+ 1331 1083
= 1929 1085
imp 1928 1930
imp 1065 1931
all 1932
+ 864 1093
= 1934 8
+ 1341 1097
= 1936 231
imp 1935 1937
imp 1090 1938
all 1939
all 1940
+ 1354 954
= 1942 231
imp 1353 1943
imp 1090 1944
all 1945
all 1946
all 1947
spec 1122 818 1123
spec 1948 1059 1949
spec 1941 1 1950
spec 1933 1702 1951
spec 1926 0 1952
mp 1065 1953 1129
+ 925 1136
= 1955 1747
imp 1371 1956
imp 824 1957
+ 934 1144
= 1959 853
imp 1378 1960
imp 824 1961
all 1962
+ 944 1153
= 1964 231
imp 1386 1965
imp 858 1966
all 1967
all 1968
+ 1396 881
= 1970 231
imp 1395 1971
imp 858 1972
all 1973
all 1974
all 1975
spec 897 817 910
spec 1976 1058 1977
spec 1969 54 1978
spec 1963 817 1979
spec 1958 8 1980
mp 824 1981 916
mp 1369 1982 1439
mp 1920 1954 1983
= 202 1446
imp 201 1985
imp 1445 1986
= 224 11
imp 1213 1988
imp 1450 1989
all 1990
spec 1461 8 1462
spec 1991 1313 1992
spec 1987 1060 1993
mp 1443 1994 1508
mp 1204 1995 1307
subst 1903 1918 1787 1984 1996
mp 1901 1917 1997
subst 1773 1788 1703 1900 1998
mp 1772 1786 1999
subst 1701 1704 810 1771 2000
spec 211 750 309
subst 1698 1699 810 2001 2002
mp 1673 1697 2003
= 1 1314
= 1 1229
imp 1676 2006
spec 217 1 1232
spec 2007 1314 2008
= 1 1058
= 1 214
imp 1676 2011
spec 1241 1 1242
spec 2012 1058 2013
= 1 1
= 1 1238
imp 1676 2016
spec 1251 1 1252
spec 2017 1 2018
refl 1
law 2020
mp 2015 2019 2021
mp 2010 2014 2022
mp 2005 2009 2023
mp 1672 2004 2024
subst 805 1551 810 1671 2025
subst 805 810 796 1549 2026
mp 802 803 2027
intro 2028
mp 761 800 2029
= 770 21
imp 2031 83
all 2032
imp 2033 83
imp 734 2034
imp 322 2035
+ 633 0
= 2037 101
imp 2038 83
all 2039
imp 2040 83
+ 1042 0
= 2042 124
imp 2043 83
all 2044
imp 2045 83
imp 97 2046
imp 2041 2047
all 2048
= 605 101
imp 2050 83
all 2051
imp 2052 83
+ 604 20
+ 2054 0
= 2055 124
imp 2056 83
all 2057
imp 2058 83
imp 97 2059
imp 2053 2060
all 2061
all 2062
spec 133 9 309
spec 2063 0 2064
spec 2049 28 2065
spec 2036 21 2066
mp 171 2067 309
mp 729 2068 309
mp 757 2030 2069
mp 749 751 2070
intro 2071
mp 730 742 2072
intro 2073
gen 2074
gen 2075
gen 2076
mp 257 724 2077
intro 2078
s 21
+ 2080 0
= 2081 20
imp 2082 83
all 2083
imp 2084 83
imp 2085 83
= 249 8
imp 2087 83
all 2088
imp 2089 83
imp 2090 83
= 11 202
imp 2092 83
all 2093
imp 2094 83
imp 2091 2095
spec 198 11 309
spec 2096 8 2097
= 136 20
imp 2099 83
all 2100
imp 2101 83
spec 148 8 309
= 136 2080
imp 2104 83
all 2105
imp 2106 83
= 318 248
imp 2108 83
all 2109
imp 2110 83
imp 2090 326
imp 2111 2112
= 2037 20
imp 2114 83
all 2115
imp 2116 83
= 2037 8
imp 2118 83
all 2119
imp 2120 83
imp 97 2121
imp 2117 2122
all 2123
spec 114 9 309
spec 2124 12 2125
spec 2113 8 2126
spec 2105 0 309
+ 135 8
= 2129 0
+ 806 54
+ 55 2131
= 0 2080
= 2080 0
+ 54 11
+ 54 21
= 2136 0
+ 816 54
+ 51 2138
+ 806 1
+ 55 2140
+ 2139 2141
+ 2138 2140
= 2143 2131
+ 51 813
+ 55 817
+ 2145 2146
+ 55 808
= 2147 2148
imp 919 2149
imp 824 2150
= 922 8
= 1748 853
imp 2152 2153
imp 824 2154
all 2155
= 1753 231
imp 932 2157
imp 858 2158
all 2159
all 2160
+ 860 101
= 2162 8
+ 1152 881
= 2164 231
imp 2163 2165
imp 858 2166
all 2167
all 2168
all 2169
spec 897 2138 910
spec 2170 2140 2171
spec 2161 54 2172
spec 2156 2131 2173
spec 2151 0 2174
mp 824 2175 916
spec 997 8 1020
mp 824 2177 916
mp 921 2178 989
mp 2144 2176 2179
= 11 2141
= 54 2139
= 21 0
+ 1056 0
= 2136 2184
imp 2183 2185
imp 1227 2186
+ 54 202
= 2188 11
imp 1903 2189
imp 1212 2190
all 2191
spec 1222 11 1223
spec 2192 2139 2193
spec 2187 2141 2194
= 54 2138
spec 1231 2138 1233
spec 1237 54 1243
mp 1245 2198 1256
mp 2196 2197 2199
mp 2182 2195 2200
+ 51 2140
+ 816 1
+ 55 2203
+ 2202 2204
+ 2140 2203
= 2206 2140
+ 51 817
+ 55 1058
+ 2208 2209
= 2210 2146
imp 1369 2211
imp 824 2212
= 1370 8
= 1955 853
imp 2214 2215
imp 824 2216
all 2217
= 1959 231
imp 1378 2219
imp 858 2220
all 2221
all 2222
+ 863 101
= 2224 8
+ 944 881
= 2226 231
imp 2225 2227
imp 858 2228
all 2229
all 2230
all 2231
spec 897 2140 910
spec 2232 2203 2233
spec 2223 54 2234
spec 2218 2140 2235
spec 2213 0 2236
mp 824 2237 916
spec 1413 8 1436
mp 921 2239 989
mp 1065 2240 1129
mp 2207 2238 2241
= 0 2204
= 8 2202
= 20 818
+ 818 0
= 21 2246
imp 93 2247
imp 2245 2248
all 1454
spec 208 8 309
spec 2250 0 2251
spec 206 2202 2252
spec 2249 2204 2253
= 0 818
= 818 0
+ 1 2140
= 1474 5
= 817 0
= 817 2
refl 2140
law 2261
subst 2260 806 8 1290 2262
subst 2259 1270 8 1272 2263
refl 2257
law 2265
subst 2258 2140 8 2264 2266
+ 0 817
= 818 2268
refl 2202
law 2270
subst 2269 51 1 1301 2271
subst 2256 2257 1264 2267 2272
subst 2256 1264 8 1265 2273
subst 2255 2202 8 2274 2271
mp 2244 2254 2275
= 0 1059
= 1059 0
+ 0 2203
= 1273 11
= 1058 0
= 1058 2
refl 2203
law 2283
subst 2282 816 1 1492 2284
subst 2281 1064 1 1278 2285
refl 2279
law 2287
subst 2280 2203 1 2286 2288
+ 0 1058
= 1059 2290
refl 2204
law 2292
subst 2291 55 0 1536 2293
subst 2278 2279 2 2289 2294
subst 2278 2 0 1514 2295
subst 2277 2204 0 2296 2293
mp 2243 2276 2297
subst 2183 2205 2141 2242 2298
mp 2181 2201 2299
subst 2137 2142 2132 2180 2300
spec 211 11 309
subst 2134 2135 2132 2301 2302
refl 12
law 2304
subst 2133 12 2132 2303 2305
+ 51 2131
+ 2307 2204
+ 2131 2203
= 2309 2131
+ 51 808
+ 2311 2209
= 2312 2148
imp 1603 2313
imp 824 2314
= 1604 8
+ 51 832
+ 2317 1136
= 2318 853
imp 2316 2319
imp 824 2320
all 2321
+ 51 1561
+ 2323 1144
= 2324 231
imp 1611 2325
imp 858 2326
all 2327
all 2328
+ 1572 101
= 2330 8
+ 51 1572
+ 2332 881
= 2333 231
imp 2331 2334
imp 858 2335
all 2336
all 2337
all 2338
spec 897 2131 910
spec 2339 2203 2340
spec 2329 54 2341
spec 2322 2131 2342
spec 2315 0 2343
mp 824 2344 916
spec 1646 8 1666
mp 921 2346 989
mp 921 2347 989
mp 2310 2345 2348
= 9 2307
+ 816 808
= 135 2351
+ 2351 0
= 2129 2353
imp 93 2354
imp 2352 2355
+ 317 20
= 2357 11
imp 201 2358
imp 1035 2359
all 2360
spec 1047 0 1048
spec 2361 2307 2362
spec 2356 2204 2363
+ 2139 2202
+ 2145 2208
= 2366 2311
imp 919 2367
imp 1065 2368
+ 1135 925
= 2370 1085
imp 2152 2371
imp 1065 2372
all 2373
+ 1143 934
= 2375 231
imp 932 2376
imp 1090 2377
all 2378
all 2379
+ 1152 954
= 2381 231
imp 2163 2382
imp 1090 2383
all 2384
all 2385
all 2386
spec 1122 2138 1123
spec 2387 2140 2388
spec 2380 1 2389
spec 2374 2131 2390
spec 2369 0 2391
mp 1065 2392 1129
mp 2144 2393 2179
= 1054 2184
imp 201 2395
imp 1227 2396
spec 1217 2139 1224
spec 2397 2202 2398
mp 2182 2399 2200
mp 2244 2400 2275
subst 1055 2365 2307 2394 2401
subst 1052 1053 2307 2402 1310
mp 2350 2364 2403
mp 2243 2404 2297
subst 2130 2308 2132 2349 2405
subst 2130 2132 12 2306 2406
mp 13 2128 2407
intro 2408
mp 2107 2127 2409
mp 2085 2410 309
mp 2102 2103 2411
intro 2412
mp 2086 2098 2413
gen 2414
gen 2415
mp 247 2079 2416
intro 2417
* 435 8
+ 2419 221
* 220 8
+ 2421 116
+ 2420 2422
= 2423 0
* 222 0
+ 2425 224
+ 435 220
* 2427 8
+ 2428 781
= 2429 0
+ 70 224
* 101 8
+ 2432 781
+ 2432 0
= 2433 2434
refl 2431
law 2436
subst 2435 224 8 309 2437
+ 64 781
= 2429 2439
refl 2426
law 2441
subst 2440 222 20 309 2442
subst 2430 2431 231 2438 2443
* 0 221
* 0 220
+ 101 116
+ 2446 2447
+ 2445 2448
= 0 2429
+ 2445 2446
+ 2451 2447
* 8 220
* 8 435
+ 2453 2454
+ 2455 0
+ 2454 0
+ 2453 2457
= 2456 2458
* 20 435
+ 2460 8
+ 2461 0
+ 2460 11
= 2462 2463
all 2464
spec 26 2445 309
spec 2465 2446 2466
spec 2459 2447 2467
+ 2451 224
+ 2455 781
= 2470 2456
+ 0 221
= 297 2472
spec 18 116 309
spec 2473 101 2474
refl 2469
law 2476
subst 2471 224 2447 2475 2477
+ 0 781
= 2429 2479
= 2428 0
+ 221 220
* 2482 0
+ 220 435
* 2484 8
= 2485 0
+ 228 226
+ 2421 2419
= 2488 0
+ 2445 226
+ 2453 2419
+ 2453 0
= 2491 2492
* 435 0
* 0 435
= 2494 2495
spec 66 220 309
spec 2496 0 2497
refl 2490
law 2499
subst 2493 226 2446 2498 2500
+ 0 2419
= 2488 2502
= 226 2446
spec 66 221 309
spec 2504 0 2505
refl 2487
law 2507
subst 2503 228 2445 2506 2508
subst 2489 2490 2451 2501 2509
* 2484 0
+ 226 2494
= 2511 2512
* 479 0
+ 2494 59
= 2514 2515
all 2516
spec 80 221 309
spec 2517 220 2518
spec 2513 0 2519
subst 2486 2487 2451 2510 2520
= 2428 64
+ 0 435
= 436 2523
spec 18 220 309
spec 2524 221 2525
refl 2425
law 2527
subst 2522 222 2482 2526 2528
subst 2481 2483 2451 2521 2529
subst 2480 2425 2451 2530 2442
subst 2430 2469 2452 2478 2531
subst 2430 2452 2449 2468 2532
subst 2450 2426 2449 2533 2442
+ 2446 116
+ 2445 101
+ 2535 2536
+ 2454 221
+ 2453 116
+ 2538 2539
= 2540 0
+ 2445 2447
+ 2446 2542
+ 2454 2492
= 2544 2458
* 20 473
+ 2546 11
+ 2546 0
+ 8 2548
= 2547 2549
all 2550
spec 37 2446 309
spec 2551 2445 2552
spec 2545 2447 2553
+ 116 2536
+ 2446 2555
+ 221 2539
+ 2454 2557
= 2558 2457
= 2557 0
+ 2445 224
+ 2453 781
= 2562 2492
refl 2561
law 2564
subst 2563 224 2447 2475 2565
+ 221 2492
+ 2453 297
= 2567 2568
+ 220 11
+ 8 342
= 2570 2571
all 2572
spec 37 116 309
spec 2573 2445 2574
spec 2569 101 2575
subst 2560 2561 2542 2566 2576
refl 2556
law 2578
subst 2559 2555 2542 2577 2579
+ 2538 0
+ 2454 297
= 2581 2582
+ 2546 8
+ 2584 0
= 2585 2547
all 2586
spec 26 2446 309
spec 2587 116 2588
spec 2583 2536 2589
subst 2541 2556 2543 2580 2590
subst 2541 2543 2449 2554 2591
+ 2535 229
+ 2538 2422
= 2594 2581
+ 0 116
= 2422 2596
refl 229
law 2598
subst 2597 228 2445 2506 2599
refl 2593
law 2601
subst 2595 229 2536 2600 2602
+ 0 2422
= 2423 2604
= 2420 2472
refl 227
law 2607
subst 2606 226 2446 2498 2608
refl 230
law 2610
subst 2605 227 2535 2609 2611
subst 2424 2593 2537 2603 2612
subst 2424 2537 2449 2592 2613
subst 2424 2449 2426 2534 2614
subst 2424 2426 231 2444 2615
intro 2616
intro 2617
gen 2618
gen 2619
gen 2620
gen 2621
gen 2622
gen 2623
gen 2624
mp 241 2418 2625
intro 2626
+ 825 8
= 0 2628
= 2628 0
spec 6 0 309
= 2628 16
refl 214
law 2633
subst 2632 213 1 1280 2634
subst 2630 5 0 2631 2635
subst 2629 214 0 2636 2634
subst 201 0 214 2637 309
intro 2638
gen 2639
gen 2640
gen 2641
mp 219 2627 2642
intro 2643
= 9 0
+ 0 54
spec 18 0 309
spec 17 54 2647
+ 8 54
= 0 2649
= 2649 0
s 2
s 1270
= 2653 152
refl 2652
law 2655
subst 2654 2 0 1514 2656
addS 0 1
law 2658
subst 2651 2652 152 2657 2659
refl 2646
law 2661
subst 2650 2646 152 2660 2662
subst 2645 2646 210 2648 2663
gen 2664
mp 212 2644 2665
intro 2666
+ 8 20
+ 20 101
= 2669 28
refl 2668
law 2671
subst 2670 20 0 309 2672
+ 0 101
= 224 2674
refl 202
law 2676
subst 2675 101 8 309 2677
subst 1908 2668 11 2673 2678
intro 2679
intro 2680
gen 2681
gen 2682
gen 2683
gen 2684
mp 209 2667 2685
intro 2686
imp 163 83
spec 194 0 309
spec 193 8 2689
mp 2688 2690 309
mp 171 309 2691
intro 2692
dne 2693
intro 2694
gen 2695
gen 2696
mp 199 2687 2697
intro 2698
= 0 8
imp 2700 83
spec 174 0 309
spec 173 8 2702
imp 110 83
= 11 101
imp 2705 83
all 2706
imp 2707 83
imp 2704 2708
spec 165 8 309
spec 2709 0 2710
mp 159 2711 309
mp 163 2703 2712
imp 201 110
spec 99 8 309
spec 2714 0 2715
refl 0
law 2717
subst 2700 0 8 309 2718
mp 93 2716 2719
mp 97 309 2720
intro 2721
mp 2701 2713 2722
intro 2723
gen 2724
gen 2725
mp 195 2699 2726
intro 2727
mp 180 309 309
intro 2729
intro 2730
mp 183 309 2731
intro 2732
dne 2733
mp 179 2734 309
intro 2735
intro 2736
gen 2737
gen 2738
gen 2739
mp 188 2728 2740
intro 2741
spec 157 0 309
mp 151 2743 309
spec 2039 0 309
+ 633 8
= 2746 0
= 0 101
= 0 122
refl 124
law 2750
subst 2749 124 20 309 2751
refl 20
law 2753
subst 2748 20 124 2752 2754
= 2746 117
subst 535 8 152 309 537
+ 54 2674
+ 101 152
+ 116 9
= 0 2760
= 2760 0
+ 101 210
+ 116 1053
= 2764 0
+ 54 102
+ 116 8
+ 54 2767
= 2768 210
= 117 2596
spec 18 101 309
spec 2770 0 2771
refl 2766
law 2773
subst 2769 102 2674 2772 2774
+ 116 210
+ 54 117
= 2776 2777
+ 221 11
+ 8 297
= 2779 2780
all 2781
spec 37 101 309
spec 2782 54 2783
spec 2778 0 2784
subst 2765 2766 2758 2775 2785
= 2760 117
refl 2759
law 2788
subst 2787 152 210 2664 2789
subst 2762 2763 2758 2786 2790
subst 2761 2759 2758 2791 2789
+ 1008 0
+ 54 116
+ 2794 8
= 2795 0
+ 2794 0
= 2797 2777
+ 1053 0
= 2799 2135
all 2800
spec 26 54 309
spec 2801 101 2802
spec 2798 0 2803
subst 2796 2766 2758 2775 2804
= 2746 16
= 633 0
+ 101 54
spec 2770 54 2771
+ 116 54
= 0 2810
= 2810 0
+ 101 1
s 2813
+ 116 1
s 2815
= 2816 152
add0 101
law 2818
refl 2814
law 2820
subst 2817 2813 101 2819 2821
addS 101 1
law 2823
subst 2812 2814 317 2822 2824
refl 2808
law 2826
subst 2811 2808 317 2825 2827
subst 2807 2808 1008 2809 2828
refl 318
law 2830
subst 2806 317 1008 2829 2831
subst 2747 2793 2758 2805 2832
subst 2747 2758 2759 2792 2833
subst 2756 152 8 2757 2834
subst 2747 124 20 2755 2835
mp 319 2745 2836
intro 2837
mp 2041 309 2838
intro 2839
gen 2840
mp 155 2744 2841
intro 2842
dne 2843
mp 322 309 2844
intro 2845
= 101 102
subst 2700 0 1 309 2718
= 0 2813
refl 1478
law 2850
subst 2849 1478 20 1480 2851
subst 2847 1 0 2848 2852
subst 1213 28 8 309 2853
mp 40 309 2854
intro 2855
dne 2856
mp 322 309 2857
intro 2858
mp 151 2846 2859
intro 2860
dne 2861
mp 322 309 2862
intro 2863
gen 2864
mp 96 309 2865
intro 2866
dne 2867
intro 2868
intro 2869
gen 2870
gen 2871
mp 175 2742 2872
intro 2873
= 11 135
imp 2875 83
all 2876
imp 2877 83
imp 196 2878
all 2879
imp 165 2880
all 2881
imp 86 83
= 11 1
imp 2884 83
all 2885
imp 2886 83
imp 2883 2887
all 2888
ind 165
mp 86 309 671
intro 2891
dne 2892
intro 2893
gen 2894
mp 2889 2890 2895
= 28 317
imp 2897 83
all 2898
imp 2899 83
= 11 633
imp 2901 83
all 2902
imp 2903 83
spec 142 0 309
spec 141 20 2905
imp 287 83
= 11 116
imp 2908 83
all 2909
imp 2910 83
imp 2907 2911
spec 2912 0 309
= 2037 9
imp 2914 83
all 2915
imp 2916 83
imp 287 2917
spec 142 20 309
spec 2918 0 2919
mp 110 2920 309
subst 2121 152 8 2757 2921
mp 322 309 2922
intro 2923
mp 2704 2913 2924
mp 2708 2906 2925
subst 2904 152 8 2757 2926
mp 2900 309 2927
intro 2928
gen 2929
mp 155 2744 2930
intro 2931
dne 2932
mp 2878 309 2933
intro 2934
= 11 317
imp 2936 83
all 2937
imp 2938 83
spec 86 9 309
subst 2939 1 0 2848 2940
mp 2878 309 2941
intro 2942
mp 151 2935 2943
intro 2944
dne 2945
intro 2946
gen 2947
intro 2948
gen 2949
mp 2882 2896 2950
mp 166 2874 2951
intro 2952
= 152 1
imp 2954 83
= 9 152
imp 2956 83
all 2957
imp 2958 83
imp 2955 2959
imp 157 2960
all 2961
imp 2015 83
= 1 152
imp 2964 83
all 2965
imp 2966 83
imp 2963 2967
ind 157
mp 2015 309 2021
intro 2970
dne 2971
intro 2972
mp 2968 2969 2973
= 152 152
spec 2957 0 309
refl 152
law 2977
mp 2975 2976 2978
intro 2979
intro 2980
intro 2981
gen 2982
mp 2962 2974 2983
mp 158 2953 2984
intro 2985
nz 0
law 2987
+ 8 152
= 2989 1270
+ 0 9
= 2991 2
= 9 1
imp 2992 2993
+ 0 135
= 2995 16
= 135 8
imp 2996 2997
all 2998
spec 49 152 309
spec 2999 1 3000
spec 2994 8 3001
+ 20 9
= 3003 0
= 0 1478
refl 1270
law 3006
subst 3005 1270 8 1272 3007
subst 2130 8 1270 3008 309
+ 54 16
= 0 2129
+ 1054 8
= 3012 0
= 2136 210
= 28 45
spec 18 8 309
spec 3015 0 3016
refl 2135
law 3018
subst 3014 11 16 3017 3019
+ 1054 0
+ 54 28
= 3021 3022
spec 2801 8 2802
spec 3023 0 3024
subst 3013 2135 3010 3020 3025
= 2129 16
spec 3015 54 3016
+ 20 54
= 0 3029
= 3029 0
s 1478
= 3032 152
refl 2653
law 3034
subst 3033 1270 8 1272 3035
addS 8 1
law 3037
subst 3031 2653 9 3036 3038
refl 2649
law 3040
subst 3030 2649 9 3039 3041
subst 1052 2649 1053 3028 3042
refl 10
law 3044
subst 3027 9 1053 3043 3045
subst 2130 2799 3010 3026 3046
subst 3011 10 3010 3047 3045
+ 8 210
+ 20 1053
= 3050 0
+ 20 210
= 3052 3022
+ 101 11
+ 8 102
= 3054 3055
all 3056
spec 37 8 309
spec 3057 54 3058
spec 3053 0 3059
subst 3051 2135 3010 3020 3060
= 3003 28
refl 2989
law 3063
subst 3062 152 210 2664 3064
subst 3004 3049 3010 3061 3065
subst 3004 3010 10 3048 3066
subst 3004 10 1270 3009 3067
mp 2990 3002 3068
mp 2954 2988 3069
mp 83 309 3070
intro 3071
gen 3072
mp 146 309 3073
intro 3074
dne 3075
intro 3076
gen 3077
mp 149 2986 3078
intro 3079
= 318 135
imp 3081 83
all 3082
imp 3083 83
spec 3082 0 309
+ 317 8
= 3086 152
= 0 124
refl 28
law 3089
subst 3088 28 8 309 3090
subst 535 8 28 3091 537
= 3086 0
+ 54 45
s 28
s 124
= 0 3096
= 3096 0
+ 45 54
+ 8 101
+ 3100 54
= 3101 0
+ 0 1054
= 3049 2135
spec 37 0 309
spec 36 54 3105
spec 3104 20 3106
+ 0 3029
+ 8 2808
= 3109 11
= 102 2674
spec 18 20 309
spec 3111 54 3112
refl 3108
law 3114
subst 3110 3029 1054 3113 3115
+ 3100 0
= 3117 3055
spec 26 0 309
spec 25 20 3119
spec 3118 54 3120
subst 3102 3108 3103 3116 3121
subst 3102 3103 3094 3107 3122
s 45
= 0 3101
+ 45 1
s 3126
+ 3100 1
s 3128
= 3129 152
add0 45
law 3131
refl 3127
law 3133
subst 3130 3126 45 3132 3134
addS 45 1
law 3136
subst 3102 3127 3124 3135 3137
refl 3099
law 3139
subst 3125 3099 3124 3138 3140
= 3096 152
spec 3111 0 3112
refl 3095
law 3144
subst 3142 28 45 3143 3145
subst 3098 3124 3099 3141 3146
subst 3098 3099 3094 3123 3147
subst 3097 3095 3094 3148 3145
+ 1008 8
= 3150 0
+ 54 124
= 3152 210
refl 3022
law 3154
subst 3153 28 45 3143 3155
= 2793 2766
spec 2801 20 2802
spec 3157 0 3158
subst 3151 3022 3094 3156 3159
= 3086 16
= 317 0
= 0 2808
= 2808 0
= 2814 152
refl 3032
law 3166
subst 3165 1478 20 1480 3167
addS 20 1
law 3169
subst 3164 3032 135 3168 3170
refl 3029
law 3172
subst 3163 3029 135 3171 3173
subst 3162 3029 1054 3113 3174
refl 136
law 3176
subst 3161 135 1054 3175 3177
subst 3093 3021 3094 3160 3178
subst 3093 3094 3095 3149 3179
subst 3087 28 8 3092 3180
mp 137 3085 3181
intro 3182
mp 3084 309 3183
intro 3184
gen 3185
mp 96 309 3186
intro 3187
dne 3188
intro 3189
gen 3190
gen 3191
mp 143 3080 3192
intro 3193
+ 407 0
= 3195 122
imp 3196 83
all 3197
imp 3198 83
+ 547 0
= 3200 407
imp 3201 83
all 3202
imp 3203 83
+ 407 11
= 3205 122
spec 3202 11 309
+ 547 21
= 3208 2674
+ 221 8
= 0 221
= 0 552
refl 3210
law 3213
subst 3212 3210 116 309 3214
refl 116
law 3216
subst 3211 116 3210 3215 3217
+ 552 0
= 3208 3219
= 0 2767
refl 102
law 3222
subst 3221 102 20 309 3223
subst 2748 20 102 3224 2754
= 3208 0
+ 101 221
+ 8 3227
+ 0 3228
+ 3210 102
+ 552 2767
= 0 3231
= 3231 0
+ 8 221
+ 3234 2674
+ 20 220
+ 8 116
+ 3236 3237
= 3238 0
+ 0 3227
+ 8 3240
spec 3057 0 3058
spec 35 3227 3242
+ 221 2674
+ 8 3244
+ 220 3237
+ 20 3246
= 3247 28
= 3246 0
+ 0 407
+ 8 547
= 3251 11
+ 0 220
= 342 3253
spec 18 221 309
spec 3254 101 3255
refl 3250
law 3257
subst 3252 407 3227 3256 3258
+ 435 11
+ 8 436
= 3260 3261
all 3262
spec 37 221 309
spec 3263 0 3264
spec 2572 101 3265
subst 3249 3250 3240 3259 3266
refl 3245
law 3268
subst 3248 3244 3240 3267 3269
+ 3236 0
+ 20 342
= 3271 3272
= 725 3054
all 3274
spec 26 8 309
spec 3275 221 3276
spec 3273 2674 3277
subst 3239 3245 3241 3270 3278
subst 3239 3241 3229 3243 3279
+ 3234 102
+ 3236 2767
= 3282 3271
refl 3281
law 3284
subst 3283 102 2674 2772 3285
+ 0 2767
= 3231 3287
spec 3254 8 3255
refl 3230
law 3290
subst 3288 3210 3234 3289 3291
subst 3233 3281 3235 3286 3292
subst 3233 3235 3229 3280 3293
subst 3232 3230 3229 3294 3291
+ 3227 16
+ 116 220
+ 3297 2668
= 3298 0
+ 0 3234
+ 101 3300
+ 8 3236
+ 116 3302
= 3303 0
+ 101 3234
+ 0 3305
+ 116 3236
+ 8 3307
= 3308 11
+ 116 28
+ 20 117
= 3310 3311
spec 2782 8 2783
spec 3312 221 3313
refl 3306
law 3315
subst 3309 3305 3228 3314 3316
+ 116 11
+ 8 117
= 3318 3319
spec 2782 0 2783
spec 3320 3234 3321
subst 3304 3306 3229 3317 3322
+ 221 16
+ 101 3324
+ 220 2668
+ 116 3326
= 3327 117
= 3326 0
+ 0 3210
+ 8 552
= 3331 11
refl 3330
law 3333
subst 3332 3210 3234 3289 3334
spec 2572 8 3265
subst 3329 3330 3300 3335 3336
refl 3325
law 3338
subst 3328 3324 3300 3337 3339
+ 3297 0
+ 116 342
= 3341 3342
+ 3210 0
= 3344 2779
all 3345
spec 26 101 309
spec 3346 221 3347
spec 3343 16 3348
subst 3299 3325 3301 3340 3349
subst 3299 3301 3229 3323 3350
+ 3227 11
+ 3297 21
= 3353 3341
refl 3352
law 3355
subst 3354 11 16 3017 3356
= 3208 750
refl 3205
law 3359
subst 3358 407 3227 3256 3360
subst 3226 3352 3296 3357 3361
subst 3226 3296 3229 3351 3362
subst 3226 3229 3230 3295 3363
subst 3220 102 20 3225 3364
subst 3209 3210 116 3218 3365
mp 3206 3207 3366
intro 3367
mp 3204 309 3368
intro 3369
gen 3370
mp 105 309 3371
intro 3372
dne 3373
mp 3199 309 3374
intro 3375
gen 3376
mp 120 309 3377
intro 3378
dne 3379
intro 3380
intro 3381
gen 3382
gen 3383
gen 3384
gen 3385
mp 134 3194 3386
intro 3387
= 297 101
imp 3389 83
all 3390
imp 3391 83
= 3318 20
spec 3390 11 309
+ 221 21
= 3395 0
= 3395 16
= 0 116
= 0 1456
refl 2767
law 3400
subst 3399 2767 101 309 3401
refl 101
law 3403
subst 3398 101 2767 3402 3404
+ 0 3237
+ 2767 0
+ 1456 8
= 0 3408
= 3408 0
+ 3237 0
+ 20 221
+ 3412 8
= 3413 0
+ 8 2596
spec 35 116 3242
+ 20 3210
= 3417 28
spec 2473 0 2474
refl 3319
law 3420
subst 3418 117 2596 3419 3421
+ 3412 0
+ 20 297
= 3423 3424
spec 3275 116 3276
spec 3425 0 3426
subst 3414 3319 3415 3422 3427
subst 3414 3415 3406 3416 3428
= 3408 16
spec 2473 8 2474
refl 3407
law 3432
subst 3430 2767 3237 3431 3433
subst 3410 3411 3406 3429 3434
subst 3409 3407 3406 3435 3433
+ 116 16
+ 221 2668
= 3438 0
+ 8 1456
= 3440 11
refl 3287
law 3442
subst 3441 2767 3237 3431 3443
spec 2573 0 2574
spec 2781 8 3445
subst 3439 3287 3406 3444 3446
= 3395 297
refl 3318
law 3449
subst 3448 11 16 3017 3450
subst 3396 3437 3406 3447 3451
subst 3396 3406 3407 3436 3452
subst 3397 2767 101 3405 3453
subst 3396 102 20 3225 3454
mp 3393 3394 3455
intro 3456
mp 3392 309 3457
intro 3458
gen 3459
mp 105 309 3460
intro 3461
dne 3462
mp 352 309 3463
intro 3464
gen 3465
mp 105 309 3466
intro 3467
dne 3468
intro 3469
intro 3470
gen 3471
gen 3472
gen 3473
mp 115 3388 3474
intro 3475
= 1270 0
spec 95 1 309
= 1478 0
subst 3479 8 0 309 1272
mp 3477 3478 3480
intro 3481
intro 3482
gen 3483
gen 3484
mp 100 3476 3485
intro 3486
= 2646 152
spec 89 54 309
= 0 9
subst 3490 152 210 2664 2978
subst 2651 210 152 3491 2648
mp 3488 3489 3492
intro 3493
gen 3494
mp 92 3487 3495
intro 3496
spec 84 0 309
mp 6 3498 2631
intro 3499
gen 3500
mp 87 3497 3501
intro 3502
* 202 8
= 3504 0
* 0 21
* 8 202
= 3507 0
* 0 20
+ 3509 64
* 8 101
* 8 20
+ 3511 3512
= 3513 0
+ 70 64
+ 2432 3512
= 3516 2434
spec 66 0 309
spec 65 8 3518
refl 3515
law 3520
subst 3517 64 59 3519 3521
+ 0 3512
= 3513 3523
spec 65 20 3518
refl 3510
law 3526
subst 3524 3509 70 3525 3527
subst 3514 3515 77 3522 3528
* 8 102
+ 3511 59
= 3530 3531
spec 74 0 309
spec 73 20 3533
spec 3532 8 3534
subst 3508 3510 77 3529 3535
* 202 0
* 0 202
= 3537 3538
spec 66 21 309
spec 3539 0 3540
subst 3505 3506 77 3536 3541
gen 3542
gen 3543
gen 3544
mp 81 3503 3545
intro 3546
* 20 2989
* 20 152
+ 69 3549
= 3548 3550
imp 72 3551
all 3552
* 8 2
* 8 1
+ 59 3555
= 3554 3556
ind 72
* 20 1270
= 3559 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3563 3564
* 20 1
= 0 3566
mul0 8
law 3568
refl 3555
law 3570
subst 3567 3555 1 3569 3571
refl 3562
law 3573
subst 3565 1 3555 3572 3574
= 0 3563
add0 59
law 3577
subst 3576 3562 59 3578 3574
subst 3561 3562 3556 3575 3579
= 3559 70
refl 3554
law 3582
subst 3581 2 0 1514 3583
subst 3560 59 3556 3580 3584
mp 3557 3558 3585
* 101 3003
= 3587 0
* 20 12
* 101 2080
= 3590 0
+ 68 20
* 101 21
+ 3593 101
= 3594 0
+ 71 20
* 101 20
+ 3597 2432
+ 3598 101
= 3599 0
+ 70 20
+ 69 3601
+ 2432 101
+ 3597 3603
+ 3597 0
= 3604 3605
* 101 9
= 0 3607
mulS 20 0
law 3609
refl 3549
law 3611
subst 3608 3549 3601 3610 3612
refl 3602
law 3614
subst 3606 3601 3549 3613 3615
+ 3598 0
+ 3597 2434
= 3617 3618
* 116 101
+ 3620 8
+ 3621 0
+ 3620 11
= 3622 3623
all 3624
spec 26 69 309
spec 3625 70 3626
spec 3619 20 3627
subst 3600 3602 3550 3616 3628
= 3594 2674
refl 3592
law 3631
subst 3630 68 71 309 3632
subst 3595 3596 3550 3629 3633
mulS 20 11
law 3635
subst 3591 3592 3550 3634 3636
* 101 0
= 3587 3638
addS 8 0
law 3640
refl 3548
law 3642
subst 3639 2989 12 3641 3643
subst 3588 3589 3550 3637 3644
intro 3645
gen 3646
mp 3553 3586 3647
gen 3648
gen 3649
mp 75 3547 3650
intro 3651
* 8 152
* 152 8
= 3653 3654
imp 65 3655
all 3656
* 0 1
= 3658 51
ind 65
= 3555 0
= 0 816
refl 51
law 3663
subst 3662 51 1 1301 3664
mul0 0
law 3666
subst 3661 1 51 3665 3667
mp 3659 3660 3668
* 20 9
= 3670 0
+ 59 8
+ 69 20
= 3673 0
+ 64 8
* 9 20
= 0 3676
spec 62 0 309
spec 61 8 3678
refl 3654
law 3680
subst 3677 3654 3675 3679 3681
= 3673 45
refl 3672
law 3684
subst 3683 59 64 309 3685
subst 3674 3675 3654 3682 3686
mulS 8 0
law 3688
subst 3671 3672 3654 3687 3689
intro 3690
gen 3691
mp 3657 3669 3692
gen 3693
mp 67 3652 3694
intro 3695
* 9 152
+ 3653 152
= 3697 3698
imp 61 3699
all 3700
* 152 1
+ 3658 1
= 3702 3703
ind 61
* 9 1
= 3706 0
+ 3555 1
= 0 3708
add0 3658
law 3710
refl 3703
law 3712
subst 3709 3703 3658 3711 3713
= 0 3555
refl 3658
law 3716
subst 3715 3658 1 3667 3717
subst 1676 3658 3703 3714 3718
mul0 152
law 3720
subst 3707 1 3703 3719 3721
mp 3704 3705 3722
* 135 9
= 3724 0
+ 58 9
* 135 8
+ 3727 135
= 3728 0
+ 60 9
+ 69 8
+ 3731 135
= 3732 0
+ 60 8
s 3734
+ 3731 20
s 3736
= 3737 0
+ 3672 0
s 3739
+ 3673 8
s 3741
= 3742 0
+ 3672 152
+ 3673 9
= 3745 2991
= 0 3670
refl 3653
law 3748
subst 3747 3653 3672 3689 3749
refl 3744
law 3751
subst 3746 3672 3653 3750 3752
= 0 3745
addS 3672 0
law 3755
subst 3754 3744 3740 3756 3752
subst 3743 3744 3698 3753 3757
= 3737 152
+ 3731 0
+ 3564 8
= 3760 3761
+ 3597 8
+ 3763 0
+ 3605 8
= 3764 3765
all 3766
spec 32 59 309
spec 3767 0 3768
spec 3762 8 3769
refl 3735
law 3771
subst 3759 3734 3739 3770 3772
subst 3738 3740 3698 3758 3773
addS 60 8
law 3775
subst 3733 3735 3698 3774 3776
= 3728 2995
refl 3726
law 3779
subst 3778 58 60 309 3780
subst 3729 3730 3698 3777 3781
mulS 9 0
law 3783
subst 3725 3726 3698 3782 3784
intro 3785
gen 3786
mp 3701 3723 3787
gen 3788
mp 63 3696 3789
intro 3790
* 54 152
= 3792 152
imp 56 3793
all 3794
* 54 1
= 3796 1
ind 56
mul0 54
law 3799
mp 3797 3798 3800
* 54 9
= 3802 0
= 2131 0
s 992
s 2140
= 3806 0
s 55
s 806
= 3809 152
refl 3808
law 3811
subst 3810 55 0 309 3812
= 3806 152
add0 55
law 3815
refl 3805
law 3817
subst 3814 992 55 3816 3818
subst 3807 3808 152 3813 3819
addS 55 1
law 3821
subst 3804 3805 152 3820 3822
mulS 54 0
law 3824
subst 3803 994 152 3823 3825
intro 3826
gen 3827
mp 3795 3801 3828
mp 57 3791 3829
intro 3830
* 1 152
= 3832 1
imp 52 3833
all 3834
* 1 1
= 3836 1
ind 52
mul0 1
law 3839
mp 3837 3838 3840
* 1 9
= 3842 0
= 2203 0
add0 51
law 3845
subst 3844 51 1 309 3846
mulS 1 0
law 3848
subst 3843 1174 1 3847 3849
intro 3850
gen 3851
mp 3835 3841 3852
mp 53 3831 3853
intro 3854
= 102 28
= 101 20
imp 3856 3857
= 117 11
imp 3859 1450
all 3860
spec 43 20 309
spec 3861 8 3862
spec 3858 0 3863
= 3100 0
spec 17 8 2647
subst 3865 16 11 3866 309
subst 1030 45 11 3867 3143
mp 39 3864 3868
intro 3869
gen 3870
gen 3871
gen 3872
mp 50 3855 3873
intro 3874
+ 20 152
= 3876 2989
imp 3877 40
imp 41 3878
all 3879
= 1270 2
imp 3881 93
ind 41
subst 3479 2 0 1514 309
subst 201 1270 0 3884 3008
intro 3885
mp 3882 3883 3886
= 3095 12
inj 28 11
law 3889
+ 101 9
= 3891 0
subst 3892 2989 12 3641 309
= 0 3891
addS 20 0
law 3895
refl 3876
law 3897
subst 3894 3876 3095 3896 3898
subst 3098 3876 12 3893 3899
mp 3888 3890 3900
mp 39 309 3901
intro 3902
intro 3903
gen 3904
mp 3880 3887 3905
gen 3906
gen 3907
mp 44 3875 3908
intro 3909
+ 101 21
= 3911 0
+ 202 8
= 3913 0
+ 2668 0
+ 2669 0
+ 20 102
= 3916 3917
spec 3275 20 3276
spec 3918 0 3919
= 3913 16
spec 3111 8 3112
refl 22
law 3923
subst 3921 21 2668 3922 3924
subst 3914 3915 34 3920 3925
= 0 3913
+ 202 0
+ 101 28
= 3928 3929
= 3407 3318
all 3931
spec 26 20 309
spec 3932 8 3933
spec 3930 0 3934
subst 3927 22 23 3935 3924
subst 3912 22 34 3926 3936
gen 3937
gen 3938
gen 3939
mp 38 3910 3940
intro 3941
+ 20 16
+ 124 20
= 0 3944
spec 3932 0 3933
spec 3274 8 3946
refl 29
law 3948
subst 3945 29 3943 3947 3949
= 3911 102
refl 23
law 3952
subst 3951 11 16 3017 3953
subst 3912 3943 29 3950 3954
subst 3914 23 29 3955 3935
gen 3956
gen 3957
gen 3958
mp 33 3942 3959
intro 3960
+ 21 152
+ 20 2989
= 3962 3963
imp 24 3964
all 3965
+ 11 1
+ 8 2
= 3967 3968
ind 24
+ 21 1
= 3971 0
= 21 28
= 0 1270
refl 2
law 3975
subst 3974 2 0 1514 3976
refl 11
law 3978
subst 3973 0 2 3977 3979
add0 11
law 3981
subst 3972 11 3968 3980 3982
mp 3969 3970 3983
+ 202 9
= 3985 0
s 22
s 3913
= 3988 0
s 23
s 3911
= 3991 0
+ 20 12
+ 101 2080
= 3994 102
= 0 3003
subst 3996 2989 12 3641 3064
refl 3993
law 3998
subst 3995 12 2989 3997 3999
= 0 3994
addS 20 11
law 4002
subst 4001 3993 3990 4003 3999
subst 3992 3993 3963 4000 4004
= 3988 152
refl 3987
law 4007
subst 4006 22 23 309 4008
subst 3989 3990 3963 4005 4009
addS 21 0
law 4011
subst 3986 3987 3963 4010 4012
intro 4013
gen 4014
mp 3966 3984 4015
gen 4016
gen 4017
mp 27 3961 4018
intro 4019
+ 152 8
= 2989 4021
imp 17 4022
all 4023
= 2 5
ind 17
= 0 1264
refl 5
law 4028
subst 4027 5 0 2631 4029
subst 3477 0 5 4030 1514
mp 4025 4026 4031
s 16
+ 9 20
= 0 4034
spec 14 0 309
spec 13 8 4036
refl 4021
law 4038
subst 4035 4021 4033 4037 4039
= 2080 152
subst 4041 11 16 309 2305
subst 2134 4033 4021 4040 4042
subst 3004 12 4021 4043 3641
intro 4044
gen 4045
mp 4024 4032 4046
gen 4047
mp 19 4020 4048
intro 4049
+ 9 152
s 2989
= 4051 4052
imp 13 4053
all 4054
+ 152 1
= 4056 2652
ind 13
+ 9 1
= 4059 0
subst 2956 0 2 3977 2978
add0 152
law 4062
subst 4060 152 2652 4061 4063
mp 4057 4058 4064
+ 135 9
= 4066 0
s 10
s 2129
= 4069 0
s 12
s 2080
= 4072 152
refl 4071
law 4074
subst 4073 12 2989 3997 4075
= 4069 152
refl 4068
law 4078
subst 4077 10 12 309 4079
subst 4070 4071 4052 4076 4080
addS 9 0
law 4082
subst 4067 4068 4052 4081 4083
intro 4084
gen 4085
mp 4055 4065 4086
gen 4087
mp 15 4050 4088
intro 4089
+ 1 152
= 4091 152
imp 6 4092
all 4093
ind 6
mp 1065 4095 1278
+ 1 9
= 4097 0
s 5
s 1264
= 4100 152
refl 4099
law 4102
subst 4101 5 0 309 4103
addS 1 0
law 4105
subst 4098 4099 152 4104 4106
intro 4107
gen 4108
mp 4094 4096 4109
mp 7 4090 4110
intro 4111
gen 1514
mp 4 4112 4113"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((n4 = (n0 + n5)) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (n2 = 0))) → ((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (n4 = (n0 + n5)))) → ((∃ n5 : Nat, ((n3 + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → False))))))))) :=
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
