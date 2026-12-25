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
= 14 11
imp 25 5
all 26
imp 27 5
v n1
+ 11 29
v n3
= 30 31
imp 28 32
+ 11 1
= 34 3
imp 35 5
all 36
imp 37 5
= 29 19
imp 38 39
imp 40 5
imp 33 41
imp 42 5
s 29
+ 44 1
= 45 11
imp 46 5
all 47
imp 48 5
= 29 2
imp 50 5
imp 49 51
imp 52 5
imp 53 5
all 54
imp 55 5
= 45 31
imp 57 5
all 58
imp 59 5
= 29 14
imp 61 5
imp 60 62
imp 63 5
imp 64 5
all 65
imp 66 5
imp 67 5
imp 56 68
imp 43 69
imp 24 70
all 71
all 72
all 73
all 74
all 75
all 76"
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
+ 220 0
= 297 8
imp 298 83
all 299
imp 300 83
= 10 221
imp 302 83
all 303
imp 304 83
imp 305 83
imp 301 306
imp 307 83
hyp
spec 148 0 309
+ 221 0
= 311 8
imp 312 83
all 313
imp 314 83
= 136 220
imp 316 83
all 317
imp 318 83
imp 301 171
imp 319 320
s 101
+ 322 0
= 323 20
imp 324 83
all 325
imp 326 83
= 323 8
imp 328 83
all 329
imp 330 83
imp 97 331
imp 327 332
all 333
spec 114 152 309
spec 334 116 335
spec 321 0 336
mp 305 337 309
= 10 116
imp 339 83
all 340
imp 341 83
imp 342 83
imp 315 343
= 8 311
imp 345 83
imp 276 346
imp 347 83
imp 348 83
all 349
imp 350 83
= 311 116
imp 352 83
all 353
imp 354 83
+ 116 8
= 356 101
imp 355 357
= 117 221
imp 359 83
all 360
imp 361 83
imp 362 268
imp 363 83
imp 358 364
imp 365 83
= 297 221
imp 367 83
all 368
imp 369 83
+ 221 20
= 371 116
imp 370 372
= 311 220
imp 374 83
all 375
imp 376 83
= 20 1
imp 377 378
imp 379 83
imp 373 380
imp 381 83
= 8 297
imp 383 83
imp 342 384
imp 385 83
imp 386 83
all 387
imp 388 83
imp 389 308
imp 382 390
v n7
+ 392 0
= 393 220
imp 394 83
all 395
imp 396 83
+ 220 8
= 398 221
imp 397 399
= 297 392
imp 401 83
all 402
imp 403 83
imp 404 268
imp 405 83
imp 400 406
imp 407 83
= 8 393
imp 409 83
imp 276 410
imp 411 83
imp 412 83
all 413
imp 414 83
= 393 8
imp 416 83
all 417
imp 418 83
= 10 220
imp 420 83
all 421
imp 422 83
imp 423 83
imp 419 424
imp 425 83
imp 415 426
imp 408 427
all 428
v n8
+ 430 0
= 431 101
imp 432 83
all 433
imp 434 83
+ 392 8
= 436 20
imp 435 437
= 102 430
imp 439 83
all 440
imp 441 83
imp 442 268
imp 443 83
imp 438 444
imp 445 83
= 8 431
imp 447 83
imp 276 448
imp 449 83
imp 450 83
all 451
imp 452 83
= 431 8
imp 454 83
all 455
imp 456 83
imp 457 288
imp 458 83
imp 453 459
imp 446 460
all 461
all 462
spec 295 116 309
spec 463 101 464
spec 429 8 465
spec 391 0 466
mp 366 467 309
mp 351 468 309
mp 315 309 309
intro 470
intro 471
mp 344 469 472
intro 473
dne 474
mp 315 338 475
mp 147 310 476
intro 477
mp 305 309 309
intro 479
intro 480
mp 307 309 481
intro 482
dne 483
mp 305 478 484
intro 485
mp 301 309 309
intro 487
intro 488
mp 307 309 489
intro 490
dne 491
mp 301 486 492
intro 493
+ 220 101
= 495 221
imp 397 496
= 101 1
imp 404 498
imp 499 83
imp 497 500
imp 501 83
imp 305 410
imp 503 83
imp 504 83
all 505
imp 506 83
imp 507 426
imp 502 508
= 431 392
imp 510 83
all 511
imp 512 83
= 436 220
imp 513 514
= 393 430
imp 516 83
all 517
imp 518 83
imp 519 268
imp 520 83
imp 515 521
imp 522 83
= 10 392
imp 524 83
all 525
imp 526 83
imp 527 83
imp 457 528
imp 529 83
imp 453 530
imp 523 531
all 532
v n9
+ 534 0
= 535 101
imp 536 83
all 537
imp 538 83
+ 430 8
= 540 20
imp 539 541
= 102 534
imp 543 83
all 544
imp 545 83
imp 546 268
imp 547 83
imp 542 548
imp 549 83
= 8 535
imp 551 83
imp 276 552
imp 553 83
imp 554 83
all 555
imp 556 83
= 535 8
imp 558 83
all 559
imp 560 83
imp 561 288
imp 562 83
imp 557 563
imp 550 564
all 565
all 566
spec 295 221 309
spec 567 116 568
spec 533 20 569
spec 509 0 570
mp 382 571 309
mp 389 572 309
mp 308 494 573
intro 574
intro 575
intro 576
intro 577
gen 578
gen 579
gen 580
gen 581
gen 582
gen 583
intro 584
= 311 20
imp 586 83
all 587
imp 588 83
= 136 116
imp 590 83
all 591
imp 592 83
imp 593 83
imp 589 594
imp 595 83
imp 362 83
= 122 101
= 0 20
refl 8
law 600
subst 599 8 117 309 601
= 297 398
imp 603 83
all 604
imp 605 83
spec 246 116 309
spec 606 0 607
subst 301 117 8 602 608
mp 589 309 609
+ 220 116
= 10 611
imp 612 83
all 613
imp 614 83
+ 220 20
s 616
+ 617 0
= 618 398
imp 619 83
all 620
imp 621 83
imp 171 622
+ 392 20
s 624
+ 625 0
= 626 436
imp 627 83
all 628
imp 629 83
imp 171 630
all 631
spec 256 116 309
spec 632 0 633
spec 623 20 634
mp 276 635 309
subst 615 117 8 602 636
subst 331 122 101 309 637
mp 593 610 638
intro 639
intro 640
imp 355 598
imp 362 378
imp 643 83
imp 642 644
imp 645 83
imp 370 352
imp 377 150
imp 648 83
imp 647 649
imp 650 83
imp 651 647
= 28 220
imp 653 83
all 654
imp 655 83
= 11 221
imp 656 657
= 297 20
imp 659 83
all 660
imp 661 83
imp 662 150
imp 663 83
imp 658 664
imp 665 83
imp 666 658
all 667
spec 187 101 309
spec 668 116 669
spec 652 20 670
mp 646 671 309
s 221
+ 673 0
= 674 116
imp 675 83
all 676
imp 677 83
= 311 673
imp 679 83
all 680
imp 681 83
s 220
= 297 683
imp 684 83
all 685
imp 686 83
+ 683 0
= 688 8
imp 689 83
all 690
imp 691 83
imp 692 301
imp 687 693
= 393 20
imp 695 83
all 696
imp 697 83
imp 97 419
imp 698 699
all 700
s 116
spec 114 116 309
spec 701 702 703
spec 694 101 704
spec 91 116 309
mp 682 705 706
imp 315 83
imp 708 305
spec 194 101 309
spec 709 116 710
mp 597 711 309
mp 678 707 712
mp 355 672 713
mp 598 641 714
mp 596 309 715
intro 716
= 10 1
imp 718 83
all 719
imp 720 83
= 136 1
imp 722 83
all 723
imp 724 83
imp 86 171
imp 725 726
spec 334 1 335
spec 727 0 728
imp 651 648
imp 666 663
all 731
spec 260 101 309
spec 732 116 733
spec 730 20 734
mp 646 735 309
mp 362 736 309
subst 171 20 1 737 309
mp 721 729 738
spec 86 0 309
mp 86 739 740
mp 147 310 741
intro 742
dne 743
mp 596 309 744
intro 745
mp 597 717 746
intro 747
dne 748
intro 749
mp 277 309 309
intro 751
intro 752
mp 279 309 753
intro 754
dne 755
mp 277 750 756
intro 757
mp 276 309 309
intro 759
intro 760
mp 279 309 761
intro 762
dne 763
mp 276 758 764
mp 596 309 765
intro 766
gen 767
mp 282 309 768
intro 769
dne 770
intro 771
intro 772
gen 773
gen 774
gen 775
gen 776
mp 296 585 777
intro 778
mp 181 309 309
intro 780
intro 781
mp 183 309 782
intro 783
dne 784
mp 106 785 309
intro 786
intro 787
gen 788
gen 789
gen 790
mp 261 779 791
intro 792
+ 124 0
= 794 202
imp 795 83
all 796
imp 797 83
imp 798 83
= 123 8
imp 800 83
all 801
imp 802 83
imp 803 83
= 10 122
imp 805 83
all 806
imp 807 83
imp 804 808
spec 194 28 309
spec 809 21 810
+ 8 202
s 812
+ 813 0
= 814 812
imp 815 83
all 816
imp 817 83
+ 0 21
spec 148 819 309
+ 135 124
+ 821 0
= 822 812
imp 823 83
all 824
imp 825 83
= 814 821
imp 827 83
all 828
imp 829 83
+ 20 224
s 831
+ 832 0
+ 322 122
= 833 834
imp 835 83
all 836
imp 837 83
+ 834 0
= 839 8
imp 840 83
all 841
imp 842 83
= 833 8
imp 844 83
all 845
imp 846 83
imp 843 847
imp 838 848
+ 221 116
+ 101 850
s 851
+ 852 0
= 853 20
imp 854 83
all 855
imp 856 83
= 853 8
imp 858 83
all 859
imp 860 83
imp 97 861
imp 857 862
all 863
+ 9 28
s 819
spec 114 866 309
spec 864 865 867
spec 849 819 868
+ 866 1
= 870 865
spec 828 1 309
+ 813 1
= 873 0
* 54 8
* 54 20
+ 876 54
+ 875 877
+ 55 878
= 0 821
= 821 0
+ 213 54
+ 875 882
+ 51 883
* 1 8
+ 876 1
+ 885 886
+ 55 887
+ 884 888
+ 883 887
= 890 878
+ 1 54
= 892 54
* 1 101
+ 894 54
+ 876 895
* 54 101
+ 897 1
+ 213 898
+ 896 899
+ 897 54
+ 876 901
= 900 902
+ 51 896
+ 55 899
+ 904 905
+ 55 902
= 906 907
imp 903 908
imp 893 909
* 1 116
+ 911 54
+ 897 912
* 54 116
+ 914 1
+ 894 915
+ 913 916
= 917 8
+ 51 913
+ 55 916
+ 919 920
+ 55 8
= 921 922
imp 918 923
imp 893 924
all 925
= 892 20
* 1 221
+ 928 54
+ 914 929
* 54 221
+ 931 1
+ 911 932
+ 930 933
= 934 8
+ 51 930
+ 55 933
+ 936 937
= 938 231
imp 935 939
imp 927 940
all 941
all 942
* 1 220
+ 944 54
+ 931 945
+ 946 101
= 947 8
+ 51 946
+ 55 101
+ 949 950
= 951 231
imp 948 952
imp 927 953
all 954
all 955
all 956
+ 51 116
+ 958 950
= 959 231
imp 225 960
imp 927 961
all 962
all 963
all 964
all 965
+ 1 221
= 967 20
+ 958 229
= 969 231
imp 225 970
imp 968 971
all 972
all 973
all 974
all 975
all 976
spec 240 1 309
spec 977 54 978
spec 966 883 979
spec 957 887 980
spec 943 54 981
spec 926 878 982
spec 910 0 983
spec 6 54 309
mp 893 984 985
+ 882 886
= 987 877
+ 54 1
= 989 54
+ 895 898
= 991 901
+ 55 895
+ 51 898
+ 993 994
+ 55 901
= 995 996
imp 992 997
imp 990 998
+ 912 915
= 1000 8
+ 55 912
+ 51 915
+ 1002 1003
= 1004 922
imp 1001 1005
imp 990 1006
all 1007
= 989 20
+ 929 932
= 1010 8
+ 55 929
+ 51 932
+ 1012 1013
= 1014 231
imp 1011 1015
imp 1009 1016
all 1017
all 1018
+ 945 101
= 1020 8
+ 55 945
+ 51 101
+ 1022 1023
= 1024 231
imp 1021 1025
imp 1009 1026
all 1027
all 1028
all 1029
+ 55 116
+ 1031 1023
= 1032 231
imp 225 1033
imp 1009 1034
all 1035
all 1036
all 1037
all 1038
+ 54 221
= 1040 20
+ 1031 229
= 1042 231
imp 225 1043
imp 1041 1044
all 1045
all 1046
all 1047
all 1048
all 1049
spec 240 54 309
spec 1050 1 1051
spec 1039 882 1052
spec 1030 886 1053
spec 1019 54 1054
spec 1008 877 1055
spec 999 8 1056
spec 3 54 309
mp 990 1057 1058
+ 51 54
+ 55 1
+ 1060 1061
+ 55 54
= 1062 1063
imp 990 1064
imp 893 1065
= 989 8
= 1062 922
imp 1067 1068
imp 893 1069
all 1070
= 1062 231
imp 1067 1072
imp 927 1073
all 1074
all 1075
+ 54 101
= 1077 8
+ 1060 950
= 1079 231
imp 1078 1080
imp 927 1081
all 1082
all 1083
all 1084
spec 966 54 979
spec 1085 1 1086
spec 1076 54 1087
spec 1071 54 1088
spec 1066 20 1089
mp 893 1090 985
mp 990 1091 1058
mp 988 1059 1092
mp 891 986 1093
= 28 888
= 9 884
+ 885 896
= 135 1097
= 124 0
+ 1097 0
= 821 1100
imp 1099 1101
imp 1098 1102
= 322 8
= 122 0
= 834 11
imp 1105 1106
imp 1104 1107
all 1108
= 702 8
+ 702 20
= 1111 11
imp 201 1112
imp 1110 1113
all 1114
all 1115
spec 208 9 309
spec 1116 28 1117
spec 1109 884 1118
spec 1103 888 1119
= 135 0
+ 54 8
+ 54 20
= 1123 0
+ 885 882
+ 51 1125
+ 213 1
+ 875 1127
+ 51 1128
+ 1126 1129
+ 1125 1128
= 1131 883
+ 1 1
= 1133 1
+ 213 895
+ 894 1
+ 876 1136
+ 1135 1137
= 1138 896
+ 51 1135
+ 51 1137
+ 1140 1141
= 1142 904
imp 1139 1143
imp 1134 1144
+ 894 912
+ 911 1
+ 897 1147
+ 1146 1148
= 1149 8
+ 51 1146
+ 51 1148
+ 1151 1152
+ 51 8
= 1153 1154
imp 1150 1155
imp 1134 1156
all 1157
= 1133 20
+ 911 929
+ 928 1
+ 914 1161
+ 1160 1162
= 1163 8
+ 51 1160
+ 51 1162
+ 1165 1166
= 1167 231
imp 1164 1168
imp 1159 1169
all 1170
all 1171
+ 928 945
+ 1173 101
= 1174 8
+ 51 1173
+ 1176 1023
= 1177 231
imp 1175 1178
imp 1159 1179
all 1180
all 1181
all 1182
+ 958 1023
= 1184 231
imp 225 1185
imp 1159 1186
all 1187
all 1188
all 1189
all 1190
spec 977 1 978
spec 1191 1125 1192
spec 1183 1128 1193
spec 1172 1 1194
spec 1158 883 1195
spec 1145 0 1196
spec 3 1 309
mp 1134 1197 1198
+ 882 1127
= 1200 882
+ 895 1136
= 1202 895
+ 51 895
+ 55 1136
+ 1204 1205
= 1206 993
imp 1203 1207
imp 893 1208
+ 912 1147
= 1210 8
+ 51 912
+ 55 1147
+ 1212 1213
= 1214 922
imp 1211 1215
imp 893 1216
all 1217
+ 929 1161
= 1219 8
+ 51 929
+ 55 1161
+ 1221 1222
= 1223 231
imp 1220 1224
imp 927 1225
all 1226
all 1227
+ 51 945
+ 1229 950
= 1230 231
imp 1021 1231
imp 927 1232
all 1233
all 1234
all 1235
spec 966 882 979
spec 1236 1127 1237
spec 1228 54 1238
spec 1218 882 1239
spec 1209 8 1240
mp 893 1241 985
+ 51 1
+ 1060 1243
= 1244 1060
imp 990 1245
imp 1134 1246
= 1244 1154
imp 1067 1248
imp 1134 1249
all 1250
= 1244 231
imp 1067 1252
imp 1159 1253
all 1254
all 1255
+ 1060 1023
= 1257 231
imp 1078 1258
imp 1159 1259
all 1260
all 1261
all 1262
spec 1191 54 1192
spec 1263 1 1264
spec 1256 1 1265
spec 1251 54 1266
spec 1247 20 1267
mp 1134 1268 1198
mp 990 1269 1058
mp 1201 1242 1270
mp 1132 1199 1271
= 8 1129
= 54 1126
+ 885 1135
= 54 1275
+ 1275 0
= 1123 1277
imp 201 1278
imp 1276 1279
= 54 8
= 101 0
= 1077 11
imp 1282 1283
imp 1281 1284
all 1285
= 1123 11
imp 201 1287
imp 1281 1288
all 1289
all 1290
spec 208 54 309
spec 1291 8 1292
spec 1286 1126 1293
spec 1280 1129 1294
= 54 1125
= 54 0
+ 885 0
= 54 1298
imp 1297 1299
spec 218 0 309
spec 217 54 1301
spec 1300 1125 1302
= 54 882
= 54 214
imp 1297 1305
+ 894 0
= 8 1307
imp 93 1308
all 1309
spec 218 8 309
spec 1310 54 1311
spec 1306 882 1312
= 54 54
= 54 1307
imp 1297 1315
+ 911 0
= 8 1317
imp 93 1318
all 1319
spec 218 20 309
spec 1320 54 1321
spec 1316 54 1322
refl 54
law 1324
mp 1314 1323 1325
mp 1304 1313 1326
mp 1296 1303 1327
mp 1274 1295 1328
+ 885 1137
= 0 1330
= 1330 0
+ 1 8
spec 6 8 309
+ 1 1128
+ 1 1137
= 1336 5
= 1137 0
+ 8 1
add0 8
law 1340
+ 8 1127
+ 20 1136
= 1343 28
= 1136 0
add0 1
law 1346
= 1136 2
spec 52 20 309
refl 1127
law 1350
subst 1348 213 1 1349 1351
subst 1345 1133 1 1347 1352
refl 1342
law 1354
subst 1344 1127 1 1353 1355
+ 0 1136
= 1137 1357
spec 56 8 309
refl 1128
law 1360
subst 1358 875 8 1359 1361
subst 1338 1342 1339 1356 1362
subst 1338 1339 8 1341 1363
refl 1335
law 1365
subst 1337 1128 8 1364 1366
+ 0 1137
= 1330 1368
spec 52 0 309
refl 1129
law 1371
subst 1369 51 1 1370 1372
subst 1332 1335 1333 1367 1373
subst 1332 1333 8 1334 1374
subst 1331 1129 8 1375 1372
mp 1273 1329 1376
subst 1124 1130 884 1272 1377
spec 211 8 309
subst 1121 1122 884 1378 1379
mp 1096 1120 1380
+ 51 887
+ 885 1127
+ 55 1383
+ 1382 1384
+ 887 1383
= 1386 887
+ 213 1136
+ 899 1388
= 1389 899
+ 51 899
+ 55 1388
+ 1391 1392
= 1393 905
imp 1390 1394
imp 893 1395
+ 894 1147
+ 916 1397
= 1398 8
+ 51 916
+ 55 1397
+ 1400 1401
= 1402 922
imp 1399 1403
imp 893 1404
all 1405
+ 911 1161
+ 933 1407
= 1408 8
+ 51 933
+ 55 1407
+ 1410 1411
= 1412 231
imp 1409 1413
imp 927 1414
all 1415
all 1416
* 54 220
+ 1418 1
+ 928 1419
+ 1420 101
= 1421 8
+ 51 1420
+ 1423 950
= 1424 231
imp 1422 1425
imp 927 1426
all 1427
all 1428
all 1429
spec 966 887 979
spec 1430 1383 1431
spec 1417 54 1432
spec 1406 887 1433
spec 1396 0 1434
mp 893 1435 985
+ 886 1127
= 1437 886
+ 898 1136
= 1439 898
+ 51 1136
+ 994 1441
= 1442 994
imp 1440 1443
imp 1134 1444
+ 915 1147
= 1446 8
+ 51 1147
+ 1003 1448
= 1449 1154
imp 1447 1450
imp 1134 1451
all 1452
+ 932 1161
= 1454 8
+ 51 1161
+ 1013 1456
= 1457 231
imp 1455 1458
imp 1159 1459
all 1460
all 1461
+ 1419 101
= 1463 8
+ 51 1419
+ 1465 1023
= 1466 231
imp 1464 1467
imp 1159 1468
all 1469
all 1470
all 1471
spec 1191 886 1192
spec 1472 1127 1473
spec 1462 1 1474
spec 1453 886 1475
spec 1445 8 1476
mp 1134 1477 1198
+ 1061 1243
= 1479 1061
imp 1134 1480
imp 990 1481
= 1133 8
= 1479 922
imp 1483 1484
imp 990 1485
all 1486
= 1479 231
imp 1483 1488
imp 1009 1489
all 1490
all 1491
+ 1 101
= 1493 8
+ 1061 1023
= 1495 231
imp 1494 1496
imp 1009 1497
all 1498
all 1499
all 1500
spec 1039 1 1052
spec 1501 1 1502
spec 1492 54 1503
spec 1487 1 1504
spec 1482 20 1505
mp 990 1506 1058
mp 1134 1507 1198
mp 1438 1478 1508
mp 1387 1436 1509
= 0 1384
= 20 1382
+ 885 899
= 101 1513
+ 1513 0
= 124 1515
imp 93 1516
imp 1514 1517
= 116 8
= 122 11
imp 201 1520
imp 1519 1521
all 1522
= 221 8
= 371 11
imp 201 1525
imp 1524 1526
all 1527
all 1528
spec 208 20 309
spec 1529 0 1530
spec 1523 1382 1531
spec 1518 1384 1532
= 0 1513
= 1513 0
+ 1 20
spec 6 20 309
+ 1 887
+ 1 899
= 1539 5
= 899 0
+ 1 886
+ 1 898
= 1543 5
= 898 0
+ 20 1
add0 20
law 1547
= 898 2
spec 56 20 309
refl 886
law 1551
subst 1549 876 20 1550 1552
subst 1545 1546 20 1548 1553
refl 1542
law 1555
subst 1544 886 20 1554 1556
+ 0 898
= 899 1558
spec 52 8 309
refl 887
law 1561
subst 1559 885 1 1560 1562
subst 1541 1542 1536 1557 1563
subst 1541 1536 20 1537 1564
refl 1538
law 1566
subst 1540 887 20 1565 1567
+ 0 899
= 1513 1569
refl 1382
law 1571
subst 1570 51 1 1370 1572
subst 1535 1538 1536 1568 1573
subst 1535 1536 20 1537 1574
subst 1534 1382 20 1575 1572
mp 1512 1533 1576
+ 875 1388
= 0 1578
= 1578 0
add0 0
law 1581
+ 0 1383
+ 8 1388
= 1584 11
= 1388 0
+ 1 1127
+ 1 1136
= 1588 5
refl 1587
law 1590
subst 1589 1127 1 1353 1591
= 1388 1357
refl 1383
law 1594
subst 1593 885 1 1560 1595
subst 1586 1587 1133 1592 1596
subst 1586 1133 1 1347 1597
refl 1583
law 1599
subst 1585 1383 1 1598 1600
+ 0 1388
= 1578 1602
spec 56 0 309
refl 1384
law 1605
subst 1603 55 0 1604 1606
subst 1580 1583 2 1601 1607
subst 1580 2 0 1582 1608
subst 1579 1384 0 1609 1606
mp 1511 1577 1610
subst 1099 1385 888 1510 1611
mp 1095 1381 1612
subst 881 889 879 1094 1613
refl 865
law 1615
subst 880 865 879 1614 1616
+ 51 1383
+ 879 1618
+ 878 1383
= 1620 878
+ 902 1388
= 1622 902
+ 51 1388
+ 907 1624
= 1625 907
imp 1623 1626
imp 990 1627
+ 914 54
+ 897 1629
+ 1630 1397
= 1631 8
+ 55 1630
+ 51 1397
+ 1633 1634
= 1635 922
imp 1632 1636
imp 990 1637
all 1638
+ 931 54
+ 914 1640
+ 1641 1407
= 1642 8
+ 55 1641
+ 51 1407
+ 1644 1645
= 1646 231
imp 1643 1647
imp 1009 1648
all 1649
all 1650
+ 1418 54
+ 931 1652
+ 1653 101
= 1654 8
+ 55 1653
+ 1656 1023
= 1657 231
imp 1655 1658
imp 1009 1659
all 1660
all 1661
all 1662
spec 1039 878 1052
spec 1663 1383 1664
spec 1651 54 1665
spec 1639 878 1666
spec 1628 0 1667
mp 990 1668 1058
+ 877 1127
= 1670 877
+ 901 1136
= 1672 901
+ 996 1441
= 1674 996
imp 1673 1675
imp 990 1676
+ 1629 1147
= 1678 8
+ 55 1629
+ 1680 1448
= 1681 922
imp 1679 1682
imp 990 1683
all 1684
+ 1640 1161
= 1686 8
+ 55 1640
+ 1688 1456
= 1689 231
imp 1687 1690
imp 1009 1691
all 1692
all 1693
+ 1652 101
= 1695 8
+ 55 1652
+ 1697 1023
= 1698 231
imp 1696 1699
imp 1009 1700
all 1701
all 1702
all 1703
spec 1039 877 1052
spec 1704 1127 1705
spec 1694 54 1706
spec 1685 877 1707
spec 1677 8 1708
mp 990 1709 1058
+ 1063 1243
= 1711 1063
imp 990 1712
imp 990 1713
= 1711 922
imp 1067 1715
imp 990 1716
all 1717
= 1711 231
imp 1067 1719
imp 1009 1720
all 1721
all 1722
+ 1063 1023
= 1724 231
imp 1078 1725
imp 1009 1726
all 1727
all 1728
all 1729
spec 1039 54 1052
spec 1730 1 1731
spec 1723 54 1732
spec 1718 54 1733
spec 1714 20 1734
mp 990 1735 1058
mp 990 1736 1058
mp 1671 1710 1737
mp 1621 1669 1738
= 1 1618
= 866 879
+ 875 902
= 813 1742
= 1 0
+ 1742 0
= 873 1745
imp 1744 1746
imp 1743 1747
= 832 8
+ 832 1
= 1750 11
imp 1744 1751
imp 1749 1752
all 1753
= 852 8
+ 852 20
= 1756 11
imp 201 1757
imp 1755 1758
all 1759
all 1760
spec 208 866 309
spec 1761 1 1762
spec 1754 879 1763
spec 1748 1618 1764
= 813 0
+ 54 819
+ 54 812
= 1768 0
+ 875 886
+ 55 1770
+ 1126 1771
+ 1125 1770
= 1773 878
+ 876 898
+ 1135 1775
= 1776 902
+ 55 1775
+ 1140 1778
= 1779 907
imp 1777 1780
imp 893 1781
+ 897 915
+ 1146 1783
= 1784 8
+ 55 1783
+ 1151 1786
= 1787 922
imp 1785 1788
imp 893 1789
all 1790
+ 914 932
+ 1160 1792
= 1793 8
+ 55 1792
+ 1165 1795
= 1796 231
imp 1794 1797
imp 927 1798
all 1799
all 1800
+ 1176 950
= 1802 231
imp 1175 1803
imp 927 1804
all 1805
all 1806
all 1807
spec 966 1125 979
spec 1808 1770 1809
spec 1801 54 1810
spec 1791 878 1811
spec 1782 0 1812
mp 893 1813 985
+ 55 898
+ 1204 1815
= 1816 996
imp 992 1817
imp 893 1818
+ 55 915
+ 1212 1820
= 1821 922
imp 1001 1822
imp 893 1823
all 1824
+ 55 932
+ 1221 1826
= 1827 231
imp 1011 1828
imp 927 1829
all 1830
all 1831
spec 1236 886 1237
spec 1832 54 1833
spec 1825 877 1834
spec 1819 8 1835
mp 893 1836 985
mp 988 1837 1092
mp 1774 1814 1838
= 819 1771
= 812 0
= 1768 1277
imp 1841 1842
imp 1276 1843
= 831 0
+ 54 831
= 1846 11
imp 1845 1847
imp 1281 1848
all 1849
spec 1291 819 1292
spec 1850 1126 1851
spec 1844 1771 1852
mp 1274 1853 1328
+ 51 1770
+ 1384 1855
+ 1383 1770
= 1857 1770
+ 1388 1775
= 1859 1775
+ 51 1775
+ 1392 1861
= 1862 1778
imp 1860 1863
imp 990 1864
+ 1397 1783
= 1866 8
+ 51 1783
+ 1401 1868
= 1869 922
imp 1867 1870
imp 990 1871
all 1872
+ 1407 1792
= 1874 8
+ 51 1792
+ 1411 1876
= 1877 231
imp 1875 1878
imp 1009 1879
all 1880
all 1881
+ 944 1
+ 928 1883
+ 1884 101
= 1885 8
+ 55 1884
+ 1887 1023
= 1888 231
imp 1886 1889
imp 1009 1890
all 1891
all 1892
all 1893
spec 1039 1383 1052
spec 1894 1770 1895
spec 1882 54 1896
spec 1873 1770 1897
spec 1865 0 1898
mp 990 1899 1058
+ 1127 886
= 1901 886
+ 1136 898
= 1903 898
+ 1441 1815
= 1905 1815
imp 1904 1906
imp 893 1907
+ 1147 915
= 1909 8
+ 1448 1820
= 1911 922
imp 1910 1912
imp 893 1913
all 1914
+ 1161 932
= 1916 8
+ 1456 1826
= 1918 231
imp 1917 1919
imp 927 1920
all 1921
all 1922
+ 1883 101
= 1924 8
+ 51 1883
+ 1926 950
= 1927 231
imp 1925 1928
imp 927 1929
all 1930
all 1931
all 1932
spec 966 1127 979
spec 1933 886 1934
spec 1923 54 1935
spec 1915 886 1936
spec 1908 8 1937
mp 893 1938 985
+ 1243 1061
= 1940 1061
imp 1134 1941
imp 893 1942
= 1940 922
imp 1483 1944
imp 893 1945
all 1946
= 1940 231
imp 1483 1948
imp 927 1949
all 1950
all 1951
+ 1243 950
= 1953 231
imp 1494 1954
imp 927 1955
all 1956
all 1957
all 1958
spec 966 1 979
spec 1959 1 1960
spec 1952 54 1961
spec 1947 1 1962
spec 1943 20 1963
mp 893 1964 985
mp 1134 1965 1198
mp 1902 1939 1966
mp 1858 1900 1967
= 21 1855
= 8 1578
= 202 0
+ 1578 0
= 812 1972
imp 1971 1973
imp 1970 1974
= 224 0
= 831 11
imp 1976 1977
imp 40 1978
all 1979
spec 208 0 309
spec 207 21 1981
spec 1980 1384 1982
spec 1975 1855 1983
mp 1511 1984 1610
+ 1382 1129
+ 887 1128
= 1987 1770
+ 899 1137
= 1989 1775
+ 1391 1141
= 1991 1861
imp 1990 1992
imp 1134 1993
+ 916 1148
= 1995 8
+ 1400 1152
= 1997 1154
imp 1996 1998
imp 1134 1999
all 2000
+ 933 1162
= 2002 8
+ 1410 1166
= 2004 231
imp 2003 2005
imp 1159 2006
all 2007
all 2008
+ 1423 1023
= 2010 231
imp 1422 2011
imp 1159 2012
all 2013
all 2014
all 2015
spec 1191 887 1192
spec 2016 1128 2017
spec 2009 1 2018
spec 2001 1770 2019
spec 1994 0 2020
mp 1134 2021 1198
+ 994 1205
= 2023 1815
imp 1440 2024
imp 893 2025
+ 1003 1213
= 2027 922
imp 1447 2028
imp 893 2029
all 2030
+ 1013 1222
= 2032 231
imp 1455 2033
imp 927 2034
all 2035
all 2036
+ 1465 950
= 2038 231
imp 1464 2039
imp 927 2040
all 2041
all 2042
all 2043
spec 966 886 979
spec 2044 1127 2045
spec 2037 54 2046
spec 2031 886 2047
spec 2026 8 2048
mp 893 2049 985
mp 1438 2050 1508
mp 1988 2022 2051
= 202 1515
imp 201 2053
imp 1514 2054
= 224 11
imp 1282 2056
imp 1519 2057
all 2058
spec 1529 8 1530
spec 2059 1382 2060
spec 2055 1129 2061
mp 1512 2062 1576
mp 1273 2063 1376
subst 1971 1986 1855 2052 2064
mp 1969 1985 2065
subst 1841 1856 1771 1968 2066
mp 1840 1854 2067
subst 1769 1772 879 1839 2068
spec 211 819 309
subst 1766 1767 879 2069 2070
mp 1741 1765 2071
= 1 1383
= 1 1298
imp 1744 2074
spec 217 1 1301
spec 2075 1383 2076
= 1 1127
= 1 214
imp 1744 2079
spec 1310 1 1311
spec 2080 1127 2081
= 1 1
= 1 1307
imp 1744 2084
spec 1320 1 1321
spec 2085 1 2086
refl 1
law 2088
mp 2083 2087 2089
mp 2078 2082 2090
mp 2073 2077 2091
mp 1740 2072 2092
subst 874 1619 879 1739 2093
subst 874 879 865 1617 2094
mp 871 872 2095
intro 2096
mp 830 869 2097
= 839 21
imp 2099 83
all 2100
imp 2101 83
imp 803 2102
imp 327 2103
+ 702 0
= 2105 101
imp 2106 83
all 2107
imp 2108 83
+ 1111 0
= 2110 124
imp 2111 83
all 2112
imp 2113 83
imp 97 2114
imp 2109 2115
all 2116
= 674 101
imp 2118 83
all 2119
imp 2120 83
+ 673 20
+ 2122 0
= 2123 124
imp 2124 83
all 2125
imp 2126 83
imp 97 2127
imp 2121 2128
all 2129
all 2130
spec 133 9 309
spec 2131 0 2132
spec 2117 28 2133
spec 2104 21 2134
mp 171 2135 309
mp 798 2136 309
mp 826 2098 2137
mp 818 820 2138
intro 2139
mp 799 811 2140
intro 2141
gen 2142
gen 2143
gen 2144
mp 257 793 2145
intro 2146
s 21
+ 2148 0
= 2149 20
imp 2150 83
all 2151
imp 2152 83
imp 2153 83
= 249 8
imp 2155 83
all 2156
imp 2157 83
imp 2158 83
= 11 202
imp 2160 83
all 2161
imp 2162 83
imp 2159 2163
spec 198 11 309
spec 2164 8 2165
= 136 20
imp 2167 83
all 2168
imp 2169 83
spec 148 8 309
= 136 2148
imp 2172 83
all 2173
imp 2174 83
= 323 248
imp 2176 83
all 2177
imp 2178 83
imp 2158 331
imp 2179 2180
= 2105 20
imp 2182 83
all 2183
imp 2184 83
= 2105 8
imp 2186 83
all 2187
imp 2188 83
imp 97 2189
imp 2185 2190
all 2191
spec 114 9 309
spec 2192 12 2193
spec 2181 8 2194
spec 2173 0 309
+ 135 8
= 2197 0
+ 875 54
+ 55 2199
= 0 2148
= 2148 0
+ 54 11
+ 54 21
= 2204 0
+ 885 54
+ 51 2206
+ 875 1
+ 55 2208
+ 2207 2209
+ 2206 2208
= 2211 2199
+ 51 882
+ 55 886
+ 2213 2214
+ 55 877
= 2215 2216
imp 988 2217
imp 893 2218
= 991 8
= 1816 922
imp 2220 2221
imp 893 2222
all 2223
= 1821 231
imp 1001 2225
imp 927 2226
all 2227
all 2228
+ 929 101
= 2230 8
+ 1221 950
= 2232 231
imp 2231 2233
imp 927 2234
all 2235
all 2236
all 2237
spec 966 2206 979
spec 2238 2208 2239
spec 2229 54 2240
spec 2224 2199 2241
spec 2219 0 2242
mp 893 2243 985
spec 1066 8 1089
mp 893 2245 985
mp 990 2246 1058
mp 2212 2244 2247
= 11 2209
= 54 2207
= 21 0
+ 1125 0
= 2204 2252
imp 2251 2253
imp 1296 2254
+ 54 202
= 2256 11
imp 1971 2257
imp 1281 2258
all 2259
spec 1291 11 1292
spec 2260 2207 2261
spec 2255 2209 2262
= 54 2206
spec 1300 2206 1302
spec 1306 54 1312
mp 1314 2266 1325
mp 2264 2265 2267
mp 2250 2263 2268
+ 51 2208
+ 885 1
+ 55 2271
+ 2270 2272
+ 2208 2271
= 2274 2208
+ 51 886
+ 55 1127
+ 2276 2277
= 2278 2214
imp 1438 2279
imp 893 2280
= 1439 8
= 2023 922
imp 2282 2283
imp 893 2284
all 2285
= 2027 231
imp 1447 2287
imp 927 2288
all 2289
all 2290
+ 932 101
= 2292 8
+ 1013 950
= 2294 231
imp 2293 2295
imp 927 2296
all 2297
all 2298
all 2299
spec 966 2208 979
spec 2300 2271 2301
spec 2291 54 2302
spec 2286 2208 2303
spec 2281 0 2304
mp 893 2305 985
spec 1482 8 1505
mp 990 2307 1058
mp 1134 2308 1198
mp 2275 2306 2309
= 0 2272
= 8 2270
= 20 887
+ 887 0
= 21 2314
imp 93 2315
imp 2313 2316
all 1523
spec 208 8 309
spec 2318 0 2319
spec 206 2270 2320
spec 2317 2272 2321
= 0 887
= 887 0
+ 1 2208
= 1542 5
= 886 0
= 886 2
refl 2208
law 2329
subst 2328 875 8 1359 2330
subst 2327 1339 8 1341 2331
refl 2325
law 2333
subst 2326 2208 8 2332 2334
+ 0 886
= 887 2336
refl 2270
law 2338
subst 2337 51 1 1370 2339
subst 2324 2325 1333 2335 2340
subst 2324 1333 8 1334 2341
subst 2323 2270 8 2342 2339
mp 2312 2322 2343
= 0 1128
= 1128 0
+ 0 2271
= 1342 11
= 1127 0
= 1127 2
refl 2271
law 2351
subst 2350 885 1 1560 2352
subst 2349 1133 1 1347 2353
refl 2347
law 2355
subst 2348 2271 1 2354 2356
+ 0 1127
= 1128 2358
refl 2272
law 2360
subst 2359 55 0 1604 2361
subst 2346 2347 2 2357 2362
subst 2346 2 0 1582 2363
subst 2345 2272 0 2364 2361
mp 2311 2344 2365
subst 2251 2273 2209 2310 2366
mp 2249 2269 2367
subst 2205 2210 2200 2248 2368
spec 211 11 309
subst 2202 2203 2200 2369 2370
refl 12
law 2372
subst 2201 12 2200 2371 2373
+ 51 2199
+ 2375 2272
+ 2199 2271
= 2377 2199
+ 51 877
+ 2379 2277
= 2380 2216
imp 1671 2381
imp 893 2382
= 1672 8
+ 51 901
+ 2385 1205
= 2386 922
imp 2384 2387
imp 893 2388
all 2389
+ 51 1629
+ 2391 1213
= 2392 231
imp 1679 2393
imp 927 2394
all 2395
all 2396
+ 1640 101
= 2398 8
+ 51 1640
+ 2400 950
= 2401 231
imp 2399 2402
imp 927 2403
all 2404
all 2405
all 2406
spec 966 2199 979
spec 2407 2271 2408
spec 2397 54 2409
spec 2390 2199 2410
spec 2383 0 2411
mp 893 2412 985
spec 1714 8 1734
mp 990 2414 1058
mp 990 2415 1058
mp 2378 2413 2416
= 9 2375
+ 885 877
= 135 2419
+ 2419 0
= 2197 2421
imp 93 2422
imp 2420 2423
+ 322 20
= 2425 11
imp 201 2426
imp 1104 2427
all 2428
spec 1116 0 1117
spec 2429 2375 2430
spec 2424 2272 2431
+ 2207 2270
+ 2213 2276
= 2434 2379
imp 988 2435
imp 1134 2436
+ 1204 994
= 2438 1154
imp 2220 2439
imp 1134 2440
all 2441
+ 1212 1003
= 2443 231
imp 1001 2444
imp 1159 2445
all 2446
all 2447
+ 1221 1023
= 2449 231
imp 2231 2450
imp 1159 2451
all 2452
all 2453
all 2454
spec 1191 2206 1192
spec 2455 2208 2456
spec 2448 1 2457
spec 2442 2199 2458
spec 2437 0 2459
mp 1134 2460 1198
mp 2212 2461 2247
= 1123 2252
imp 201 2463
imp 1296 2464
spec 1286 2207 1293
spec 2465 2270 2466
mp 2250 2467 2268
mp 2312 2468 2343
subst 1124 2433 2375 2462 2469
subst 1121 1122 2375 2470 1379
mp 2418 2432 2471
mp 2311 2472 2365
subst 2198 2376 2200 2417 2473
subst 2198 2200 12 2374 2474
mp 13 2196 2475
intro 2476
mp 2175 2195 2477
mp 2153 2478 309
mp 2170 2171 2479
intro 2480
mp 2154 2166 2481
gen 2482
gen 2483
mp 247 2147 2484
intro 2485
* 392 8
+ 2487 221
* 220 8
+ 2489 116
+ 2488 2490
= 2491 0
* 222 0
+ 2493 224
+ 392 220
* 2495 8
+ 2496 850
= 2497 0
+ 70 224
* 101 8
+ 2500 850
+ 2500 0
= 2501 2502
refl 2499
law 2504
subst 2503 224 8 309 2505
+ 64 850
= 2497 2507
refl 2494
law 2509
subst 2508 222 20 309 2510
subst 2498 2499 231 2506 2511
* 0 221
* 0 220
+ 101 116
+ 2514 2515
+ 2513 2516
= 0 2497
+ 2513 2514
+ 2519 2515
* 8 220
* 8 392
+ 2521 2522
+ 2523 0
+ 2522 0
+ 2521 2525
= 2524 2526
* 20 392
+ 2528 8
+ 2529 0
+ 2528 11
= 2530 2531
all 2532
spec 26 2513 309
spec 2533 2514 2534
spec 2527 2515 2535
+ 2519 224
+ 2523 850
= 2538 2524
+ 0 221
= 311 2540
spec 18 116 309
spec 2541 101 2542
refl 2537
law 2544
subst 2539 224 2515 2543 2545
+ 0 850
= 2497 2547
= 2496 0
+ 221 220
* 2550 0
+ 220 392
* 2552 8
= 2553 0
+ 228 226
+ 2489 2487
= 2556 0
+ 2513 226
+ 2521 2487
+ 2521 0
= 2559 2560
* 392 0
* 0 392
= 2562 2563
spec 66 220 309
spec 2564 0 2565
refl 2558
law 2567
subst 2561 226 2514 2566 2568
+ 0 2487
= 2556 2570
= 226 2514
spec 66 221 309
spec 2572 0 2573
refl 2555
law 2575
subst 2571 228 2513 2574 2576
subst 2557 2558 2519 2569 2577
* 2552 0
+ 226 2562
= 2579 2580
* 436 0
+ 2562 59
= 2582 2583
all 2584
spec 80 221 309
spec 2585 220 2586
spec 2581 0 2587
subst 2554 2555 2519 2578 2588
= 2496 64
+ 0 392
= 393 2591
spec 18 220 309
spec 2592 221 2593
refl 2493
law 2595
subst 2590 222 2550 2594 2596
subst 2549 2551 2519 2589 2597
subst 2548 2493 2519 2598 2510
subst 2498 2537 2520 2546 2599
subst 2498 2520 2517 2536 2600
subst 2518 2494 2517 2601 2510
+ 2514 116
+ 2513 101
+ 2603 2604
+ 2522 221
+ 2521 116
+ 2606 2607
= 2608 0
+ 2513 2515
+ 2514 2610
+ 2522 2560
= 2612 2526
* 20 430
+ 2614 11
+ 2614 0
+ 8 2616
= 2615 2617
all 2618
spec 37 2514 309
spec 2619 2513 2620
spec 2613 2515 2621
+ 116 2604
+ 2514 2623
+ 221 2607
+ 2522 2625
= 2626 2525
= 2625 0
+ 2513 224
+ 2521 850
= 2630 2560
refl 2629
law 2632
subst 2631 224 2515 2543 2633
+ 221 2560
+ 2521 311
= 2635 2636
+ 220 11
+ 8 297
= 2638 2639
all 2640
spec 37 116 309
spec 2641 2513 2642
spec 2637 101 2643
subst 2628 2629 2610 2634 2644
refl 2624
law 2646
subst 2627 2623 2610 2645 2647
+ 2606 0
+ 2522 311
= 2649 2650
+ 2614 8
+ 2652 0
= 2653 2615
all 2654
spec 26 2514 309
spec 2655 116 2656
spec 2651 2604 2657
subst 2609 2624 2611 2648 2658
subst 2609 2611 2517 2622 2659
+ 2603 229
+ 2606 2490
= 2662 2649
+ 0 116
= 2490 2664
refl 229
law 2666
subst 2665 228 2513 2574 2667
refl 2661
law 2669
subst 2663 229 2604 2668 2670
+ 0 2490
= 2491 2672
= 2488 2540
refl 227
law 2675
subst 2674 226 2514 2566 2676
refl 230
law 2678
subst 2673 227 2603 2677 2679
subst 2492 2661 2605 2671 2680
subst 2492 2605 2517 2660 2681
subst 2492 2517 2494 2602 2682
subst 2492 2494 231 2512 2683
intro 2684
intro 2685
gen 2686
gen 2687
gen 2688
gen 2689
gen 2690
gen 2691
gen 2692
mp 241 2486 2693
intro 2694
+ 894 8
= 0 2696
= 2696 0
spec 6 0 309
= 2696 16
refl 214
law 2701
subst 2700 213 1 1349 2702
subst 2698 5 0 2699 2703
subst 2697 214 0 2704 2702
subst 201 0 214 2705 309
intro 2706
gen 2707
gen 2708
gen 2709
mp 219 2695 2710
intro 2711
= 9 0
+ 0 54
spec 18 0 309
spec 17 54 2715
+ 8 54
= 0 2717
= 2717 0
s 2
s 1339
= 2721 152
refl 2720
law 2723
subst 2722 2 0 1582 2724
addS 0 1
law 2726
subst 2719 2720 152 2725 2727
refl 2714
law 2729
subst 2718 2714 152 2728 2730
subst 2713 2714 210 2716 2731
gen 2732
mp 212 2712 2733
intro 2734
+ 8 20
+ 20 101
= 2737 28
refl 2736
law 2739
subst 2738 20 0 309 2740
+ 0 101
= 224 2742
refl 202
law 2744
subst 2743 101 8 309 2745
subst 1976 2736 11 2741 2746
intro 2747
intro 2748
gen 2749
gen 2750
gen 2751
gen 2752
mp 209 2735 2753
intro 2754
imp 163 83
spec 194 0 309
spec 193 8 2757
mp 2756 2758 309
mp 171 309 2759
intro 2760
dne 2761
intro 2762
gen 2763
gen 2764
mp 199 2755 2765
intro 2766
= 0 8
imp 2768 83
spec 174 0 309
spec 173 8 2770
imp 110 83
= 11 101
imp 2773 83
all 2774
imp 2775 83
imp 2772 2776
spec 165 8 309
spec 2777 0 2778
mp 159 2779 309
mp 163 2771 2780
imp 201 110
spec 99 8 309
spec 2782 0 2783
refl 0
law 2785
subst 2768 0 8 309 2786
mp 93 2784 2787
mp 97 309 2788
intro 2789
mp 2769 2781 2790
intro 2791
gen 2792
gen 2793
mp 195 2767 2794
intro 2795
mp 180 309 309
intro 2797
intro 2798
mp 183 309 2799
intro 2800
dne 2801
mp 179 2802 309
intro 2803
intro 2804
gen 2805
gen 2806
gen 2807
mp 188 2796 2808
intro 2809
spec 157 0 309
mp 151 2811 309
spec 2107 0 309
+ 702 8
= 2814 0
= 0 101
= 0 122
refl 124
law 2818
subst 2817 124 20 309 2819
refl 20
law 2821
subst 2816 20 124 2820 2822
= 2814 117
subst 599 8 152 309 601
+ 54 2742
+ 101 152
+ 116 9
= 0 2828
= 2828 0
+ 101 210
+ 116 1122
= 2832 0
+ 54 102
+ 54 356
= 2835 210
= 117 2664
spec 18 101 309
spec 2837 0 2838
refl 2834
law 2840
subst 2836 102 2742 2839 2841
+ 116 210
+ 54 117
= 2843 2844
+ 221 11
+ 8 311
= 2846 2847
all 2848
spec 37 101 309
spec 2849 54 2850
spec 2845 0 2851
subst 2833 2834 2826 2842 2852
= 2828 117
refl 2827
law 2855
subst 2854 152 210 2732 2856
subst 2830 2831 2826 2853 2857
subst 2829 2827 2826 2858 2856
+ 1077 0
+ 54 116
+ 2861 8
= 2862 0
+ 2861 0
= 2864 2844
+ 1122 0
= 2866 2203
all 2867
spec 26 54 309
spec 2868 101 2869
spec 2865 0 2870
subst 2863 2834 2826 2842 2871
= 2814 16
= 702 0
+ 101 54
spec 2837 54 2838
+ 116 54
= 0 2877
= 2877 0
+ 101 1
s 2880
+ 116 1
s 2882
= 2883 152
add0 101
law 2885
refl 2881
law 2887
subst 2884 2880 101 2886 2888
addS 101 1
law 2890
subst 2879 2881 322 2889 2891
refl 2875
law 2893
subst 2878 2875 322 2892 2894
subst 2874 2875 1077 2876 2895
refl 323
law 2897
subst 2873 322 1077 2896 2898
subst 2815 2860 2826 2872 2899
subst 2815 2826 2827 2859 2900
subst 2824 152 8 2825 2901
subst 2815 124 20 2823 2902
mp 324 2813 2903
intro 2904
mp 2109 309 2905
intro 2906
gen 2907
mp 155 2812 2908
intro 2909
dne 2910
mp 327 309 2911
intro 2912
= 101 102
subst 2768 0 1 309 2786
= 0 2880
refl 1546
law 2917
subst 2916 1546 20 1548 2918
subst 2914 1 0 2915 2919
subst 1282 28 8 309 2920
mp 40 309 2921
intro 2922
dne 2923
mp 327 309 2924
intro 2925
mp 151 2913 2926
intro 2927
dne 2928
mp 327 309 2929
intro 2930
gen 2931
mp 96 309 2932
intro 2933
dne 2934
intro 2935
intro 2936
gen 2937
gen 2938
mp 175 2810 2939
intro 2940
= 11 135
imp 2942 83
all 2943
imp 2944 83
imp 196 2945
all 2946
imp 165 2947
all 2948
imp 86 83
= 11 1
imp 2951 83
all 2952
imp 2953 83
imp 2950 2954
all 2955
ind 165
mp 86 309 740
intro 2958
dne 2959
intro 2960
gen 2961
mp 2956 2957 2962
= 28 322
imp 2964 83
all 2965
imp 2966 83
= 11 702
imp 2968 83
all 2969
imp 2970 83
spec 142 0 309
spec 141 20 2972
imp 287 83
= 11 116
imp 2975 83
all 2976
imp 2977 83
imp 2974 2978
spec 2979 0 309
= 2105 9
imp 2981 83
all 2982
imp 2983 83
imp 287 2984
spec 142 20 309
spec 2985 0 2986
mp 110 2987 309
subst 2189 152 8 2825 2988
mp 327 309 2989
intro 2990
mp 2772 2980 2991
mp 2776 2973 2992
subst 2971 152 8 2825 2993
mp 2967 309 2994
intro 2995
gen 2996
mp 155 2812 2997
intro 2998
dne 2999
mp 2945 309 3000
intro 3001
= 11 322
imp 3003 83
all 3004
imp 3005 83
spec 86 9 309
subst 3006 1 0 2915 3007
mp 2945 309 3008
intro 3009
mp 151 3002 3010
intro 3011
dne 3012
intro 3013
gen 3014
intro 3015
gen 3016
mp 2949 2963 3017
mp 166 2941 3018
intro 3019
= 152 1
imp 3021 83
= 9 152
imp 3023 83
all 3024
imp 3025 83
imp 3022 3026
imp 157 3027
all 3028
imp 2083 83
= 1 152
imp 3031 83
all 3032
imp 3033 83
imp 3030 3034
ind 157
mp 2083 309 2089
intro 3037
dne 3038
intro 3039
mp 3035 3036 3040
= 152 152
spec 3024 0 309
refl 152
law 3044
mp 3042 3043 3045
intro 3046
intro 3047
intro 3048
gen 3049
mp 3029 3041 3050
mp 158 3020 3051
intro 3052
nz 0
law 3054
+ 8 152
= 3056 1339
+ 0 9
= 3058 2
= 9 1
imp 3059 3060
+ 0 135
= 3062 16
= 135 8
imp 3063 3064
all 3065
spec 49 152 309
spec 3066 1 3067
spec 3061 8 3068
+ 20 9
= 3070 0
= 0 1546
refl 1339
law 3073
subst 3072 1339 8 1341 3074
subst 2198 8 1339 3075 309
+ 54 16
= 0 2197
+ 1123 8
= 3079 0
= 2204 210
= 28 45
spec 18 8 309
spec 3082 0 3083
refl 2203
law 3085
subst 3081 11 16 3084 3086
+ 1123 0
+ 54 28
= 3088 3089
spec 2868 8 2869
spec 3090 0 3091
subst 3080 2203 3077 3087 3092
= 2197 16
spec 3082 54 3083
+ 20 54
= 0 3096
= 3096 0
s 1546
= 3099 152
refl 2721
law 3101
subst 3100 1339 8 1341 3102
addS 8 1
law 3104
subst 3098 2721 9 3103 3105
refl 2717
law 3107
subst 3097 2717 9 3106 3108
subst 1121 2717 1122 3095 3109
refl 10
law 3111
subst 3094 9 1122 3110 3112
subst 2198 2866 3077 3093 3113
subst 3078 10 3077 3114 3112
+ 8 210
+ 20 1122
= 3117 0
+ 20 210
= 3119 3089
+ 101 11
+ 8 102
= 3121 3122
all 3123
spec 37 8 309
spec 3124 54 3125
spec 3120 0 3126
subst 3118 2203 3077 3087 3127
= 3070 28
refl 3056
law 3130
subst 3129 152 210 2732 3131
subst 3071 3116 3077 3128 3132
subst 3071 3077 10 3115 3133
subst 3071 10 1339 3076 3134
mp 3057 3069 3135
mp 3021 3055 3136
mp 83 309 3137
intro 3138
gen 3139
mp 146 309 3140
intro 3141
dne 3142
intro 3143
gen 3144
mp 149 3053 3145
intro 3146
= 323 135
imp 3148 83
all 3149
imp 3150 83
spec 3149 0 309
+ 322 8
= 3153 152
= 0 124
refl 28
law 3156
subst 3155 28 8 309 3157
subst 599 8 28 3158 601
= 3153 0
+ 54 45
s 28
s 124
= 0 3163
= 3163 0
+ 45 54
+ 8 101
+ 3167 54
= 3168 0
+ 0 1123
= 3116 2203
spec 37 0 309
spec 36 54 3172
spec 3171 20 3173
+ 0 3096
+ 8 2875
= 3176 11
= 102 2742
spec 18 20 309
spec 3178 54 3179
refl 3175
law 3181
subst 3177 3096 1123 3180 3182
+ 3167 0
= 3184 3122
spec 26 0 309
spec 25 20 3186
spec 3185 54 3187
subst 3169 3175 3170 3183 3188
subst 3169 3170 3161 3174 3189
s 45
= 0 3168
+ 45 1
s 3193
+ 3167 1
s 3195
= 3196 152
add0 45
law 3198
refl 3194
law 3200
subst 3197 3193 45 3199 3201
addS 45 1
law 3203
subst 3169 3194 3191 3202 3204
refl 3166
law 3206
subst 3192 3166 3191 3205 3207
= 3163 152
spec 3178 0 3179
refl 3162
law 3211
subst 3209 28 45 3210 3212
subst 3165 3191 3166 3208 3213
subst 3165 3166 3161 3190 3214
subst 3164 3162 3161 3215 3212
+ 1077 8
= 3217 0
+ 54 124
= 3219 210
refl 3089
law 3221
subst 3220 28 45 3210 3222
= 2860 2834
spec 2868 20 2869
spec 3224 0 3225
subst 3218 3089 3161 3223 3226
= 3153 16
= 322 0
= 0 2875
= 2875 0
= 2881 152
refl 3099
law 3233
subst 3232 1546 20 1548 3234
addS 20 1
law 3236
subst 3231 3099 135 3235 3237
refl 3096
law 3239
subst 3230 3096 135 3238 3240
subst 3229 3096 1123 3180 3241
refl 136
law 3243
subst 3228 135 1123 3242 3244
subst 3160 3088 3161 3227 3245
subst 3160 3161 3162 3216 3246
subst 3154 28 8 3159 3247
mp 137 3152 3248
intro 3249
mp 3151 309 3250
intro 3251
gen 3252
mp 96 309 3253
intro 3254
dne 3255
intro 3256
gen 3257
gen 3258
mp 143 3147 3259
intro 3260
+ 221 101
+ 3262 0
= 3263 122
imp 3264 83
all 3265
imp 3266 83
+ 611 0
= 3268 3262
imp 3269 83
all 3270
imp 3271 83
+ 3262 11
= 3273 122
spec 3270 11 309
+ 611 21
= 3276 2742
+ 221 8
= 0 221
= 0 616
refl 3278
law 3281
subst 3280 3278 116 309 3282
refl 116
law 3284
subst 3279 116 3278 3283 3285
+ 616 0
= 3276 3287
= 0 356
refl 102
law 3290
subst 3289 102 20 309 3291
subst 2816 20 102 3292 2822
= 3276 0
+ 101 221
+ 8 3295
+ 0 3296
+ 3278 102
+ 616 356
= 0 3299
= 3299 0
+ 8 221
+ 3302 2742
+ 20 220
+ 8 116
+ 3304 3305
= 3306 0
+ 0 3295
+ 8 3308
spec 3124 0 3125
spec 35 3295 3310
+ 221 2742
+ 8 3312
+ 220 3305
+ 20 3314
= 3315 28
= 3314 0
+ 0 3262
+ 8 611
= 3319 11
+ 0 220
= 297 3321
spec 18 221 309
spec 3322 101 3323
refl 3318
law 3325
subst 3320 3262 3295 3324 3326
+ 392 11
+ 8 393
= 3328 3329
all 3330
spec 37 221 309
spec 3331 0 3332
spec 2640 101 3333
subst 3317 3318 3308 3327 3334
refl 3313
law 3336
subst 3316 3312 3308 3335 3337
+ 3304 0
+ 20 297
= 3339 3340
= 794 3121
all 3342
spec 26 8 309
spec 3343 221 3344
spec 3341 2742 3345
subst 3307 3313 3309 3338 3346
subst 3307 3309 3297 3311 3347
+ 3302 102
+ 3304 356
= 3350 3339
refl 3349
law 3352
subst 3351 102 2742 2839 3353
+ 0 356
= 3299 3355
spec 3322 8 3323
refl 3298
law 3358
subst 3356 3278 3302 3357 3359
subst 3301 3349 3303 3354 3360
subst 3301 3303 3297 3348 3361
subst 3300 3298 3297 3362 3359
+ 3295 16
+ 116 220
+ 3365 2736
= 3366 0
+ 0 3302
+ 101 3368
+ 8 3304
+ 116 3370
= 3371 0
+ 101 3302
+ 0 3373
+ 116 3304
+ 8 3375
= 3376 11
+ 116 28
+ 20 117
= 3378 3379
spec 2849 8 2850
spec 3380 221 3381
refl 3374
law 3383
subst 3377 3373 3296 3382 3384
+ 116 11
+ 8 117
= 3386 3387
spec 2849 0 2850
spec 3388 3302 3389
subst 3372 3374 3297 3385 3390
+ 221 16
+ 101 3392
+ 220 2736
+ 116 3394
= 3395 117
= 3394 0
+ 0 3278
+ 8 616
= 3399 11
refl 3398
law 3401
subst 3400 3278 3302 3357 3402
spec 2640 8 3333
subst 3397 3398 3368 3403 3404
refl 3393
law 3406
subst 3396 3392 3368 3405 3407
+ 3365 0
+ 116 297
= 3409 3410
+ 3278 0
= 3412 2846
all 3413
spec 26 101 309
spec 3414 221 3415
spec 3411 16 3416
subst 3367 3393 3369 3408 3417
subst 3367 3369 3297 3391 3418
+ 3295 11
+ 3365 21
= 3421 3409
refl 3420
law 3423
subst 3422 11 16 3084 3424
= 3276 819
refl 3273
law 3427
subst 3426 3262 3295 3324 3428
subst 3294 3420 3364 3425 3429
subst 3294 3364 3297 3419 3430
subst 3294 3297 3298 3363 3431
subst 3288 102 20 3293 3432
subst 3277 3278 116 3286 3433
mp 3274 3275 3434
intro 3435
mp 3272 309 3436
intro 3437
gen 3438
mp 105 309 3439
intro 3440
dne 3441
mp 3267 309 3442
intro 3443
gen 3444
mp 120 309 3445
intro 3446
dne 3447
intro 3448
intro 3449
gen 3450
gen 3451
gen 3452
gen 3453
mp 134 3261 3454
intro 3455
= 117 20
imp 3457 83
all 3458
imp 3459 83
= 311 101
imp 3461 83
all 3462
imp 3463 83
= 3386 20
spec 3462 11 309
+ 221 21
= 3467 0
= 3467 16
= 0 116
= 0 371
refl 356
law 3472
subst 3471 356 101 309 3473
refl 101
law 3475
subst 3470 101 356 3474 3476
+ 0 3305
+ 356 0
+ 371 8
= 0 3480
= 3480 0
+ 3305 0
+ 20 221
+ 3484 8
= 3485 0
+ 8 2664
spec 35 116 3310
+ 20 3278
= 3489 28
spec 2541 0 2542
refl 3387
law 3492
subst 3490 117 2664 3491 3493
+ 3484 0
+ 20 311
= 3495 3496
spec 3343 116 3344
spec 3497 0 3498
subst 3486 3387 3487 3494 3499
subst 3486 3487 3478 3488 3500
= 3480 16
spec 2541 8 2542
refl 3479
law 3504
subst 3502 356 3305 3503 3505
subst 3482 3483 3478 3501 3506
subst 3481 3479 3478 3507 3505
+ 116 16
+ 221 2736
= 3510 0
+ 8 371
= 3512 11
refl 3355
law 3514
subst 3513 356 3305 3503 3515
spec 2641 0 2642
spec 2848 8 3517
subst 3511 3355 3478 3516 3518
= 3467 311
refl 3386
law 3521
subst 3520 11 16 3084 3522
subst 3468 3509 3478 3519 3523
subst 3468 3478 3479 3508 3524
subst 3469 356 101 3477 3525
subst 3468 102 20 3293 3526
mp 3465 3466 3527
intro 3528
mp 3464 309 3529
intro 3530
gen 3531
mp 105 309 3532
intro 3533
dne 3534
mp 3460 309 3535
intro 3536
gen 3537
mp 105 309 3538
intro 3539
dne 3540
intro 3541
intro 3542
gen 3543
gen 3544
gen 3545
mp 115 3456 3546
intro 3547
= 1339 0
spec 95 1 309
= 1546 0
subst 3551 8 0 309 1341
mp 3549 3550 3552
intro 3553
intro 3554
gen 3555
gen 3556
mp 100 3548 3557
intro 3558
= 2714 152
spec 89 54 309
= 0 9
subst 3562 152 210 2732 3045
subst 2719 210 152 3563 2716
mp 3560 3561 3564
intro 3565
gen 3566
mp 92 3559 3567
intro 3568
spec 84 0 309
mp 6 3570 2699
intro 3571
gen 3572
mp 87 3569 3573
intro 3574
* 202 8
= 3576 0
* 0 21
* 8 202
= 3579 0
* 0 20
+ 3581 64
* 8 101
* 8 20
+ 3583 3584
= 3585 0
+ 70 64
+ 2500 3584
= 3588 2502
spec 66 0 309
spec 65 8 3590
refl 3587
law 3592
subst 3589 64 59 3591 3593
+ 0 3584
= 3585 3595
spec 65 20 3590
refl 3582
law 3598
subst 3596 3581 70 3597 3599
subst 3586 3587 77 3594 3600
* 8 102
+ 3583 59
= 3602 3603
spec 74 0 309
spec 73 20 3605
spec 3604 8 3606
subst 3580 3582 77 3601 3607
* 202 0
* 0 202
= 3609 3610
spec 66 21 309
spec 3611 0 3612
subst 3577 3578 77 3608 3613
gen 3614
gen 3615
gen 3616
mp 81 3575 3617
intro 3618
* 20 3056
* 20 152
+ 69 3621
= 3620 3622
imp 72 3623
all 3624
* 8 2
* 8 1
+ 59 3627
= 3626 3628
ind 72
* 20 1339
= 3631 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3635 3636
* 20 1
= 0 3638
mul0 8
law 3640
refl 3627
law 3642
subst 3639 3627 1 3641 3643
refl 3634
law 3645
subst 3637 1 3627 3644 3646
= 0 3635
add0 59
law 3649
subst 3648 3634 59 3650 3646
subst 3633 3634 3628 3647 3651
= 3631 70
refl 3626
law 3654
subst 3653 2 0 1582 3655
subst 3632 59 3628 3652 3656
mp 3629 3630 3657
* 101 3070
= 3659 0
* 20 12
* 101 2148
= 3662 0
+ 68 20
* 101 21
+ 3665 101
= 3666 0
+ 71 20
* 101 20
+ 3669 2500
+ 3670 101
= 3671 0
+ 70 20
+ 69 3673
+ 2500 101
+ 3669 3675
+ 3669 0
= 3676 3677
* 101 9
= 0 3679
mulS 20 0
law 3681
refl 3621
law 3683
subst 3680 3621 3673 3682 3684
refl 3674
law 3686
subst 3678 3673 3621 3685 3687
+ 3670 0
+ 3669 2502
= 3689 3690
* 116 101
+ 3692 8
+ 3693 0
+ 3692 11
= 3694 3695
all 3696
spec 26 69 309
spec 3697 70 3698
spec 3691 20 3699
subst 3672 3674 3622 3688 3700
= 3666 2742
refl 3664
law 3703
subst 3702 68 71 309 3704
subst 3667 3668 3622 3701 3705
mulS 20 11
law 3707
subst 3663 3664 3622 3706 3708
* 101 0
= 3659 3710
addS 8 0
law 3712
refl 3620
law 3714
subst 3711 3056 12 3713 3715
subst 3660 3661 3622 3709 3716
intro 3717
gen 3718
mp 3625 3658 3719
gen 3720
gen 3721
mp 75 3619 3722
intro 3723
* 8 152
* 152 8
= 3725 3726
imp 65 3727
all 3728
* 0 1
= 3730 51
ind 65
= 3627 0
= 0 885
refl 51
law 3735
subst 3734 51 1 1370 3736
mul0 0
law 3738
subst 3733 1 51 3737 3739
mp 3731 3732 3740
* 20 9
= 3742 0
+ 59 8
+ 69 20
= 3745 0
+ 64 8
* 9 20
= 0 3748
spec 62 0 309
spec 61 8 3750
refl 3726
law 3752
subst 3749 3726 3747 3751 3753
= 3745 45
refl 3744
law 3756
subst 3755 59 64 309 3757
subst 3746 3747 3726 3754 3758
mulS 8 0
law 3760
subst 3743 3744 3726 3759 3761
intro 3762
gen 3763
mp 3729 3741 3764
gen 3765
mp 67 3724 3766
intro 3767
* 9 152
+ 3725 152
= 3769 3770
imp 61 3771
all 3772
* 152 1
+ 3730 1
= 3774 3775
ind 61
* 9 1
= 3778 0
+ 3627 1
= 0 3780
add0 3730
law 3782
refl 3775
law 3784
subst 3781 3775 3730 3783 3785
= 0 3627
refl 3730
law 3788
subst 3787 3730 1 3739 3789
subst 1744 3730 3775 3786 3790
mul0 152
law 3792
subst 3779 1 3775 3791 3793
mp 3776 3777 3794
* 135 9
= 3796 0
+ 58 9
* 135 8
+ 3799 135
= 3800 0
+ 60 9
+ 69 8
+ 3803 135
= 3804 0
+ 60 8
s 3806
+ 3803 20
s 3808
= 3809 0
+ 3744 0
s 3811
+ 3745 8
s 3813
= 3814 0
+ 3744 152
+ 3745 9
= 3817 3058
= 0 3742
refl 3725
law 3820
subst 3819 3725 3744 3761 3821
refl 3816
law 3823
subst 3818 3744 3725 3822 3824
= 0 3817
addS 3744 0
law 3827
subst 3826 3816 3812 3828 3824
subst 3815 3816 3770 3825 3829
= 3809 152
+ 3803 0
+ 3636 8
= 3832 3833
+ 3669 8
+ 3835 0
+ 3677 8
= 3836 3837
all 3838
spec 32 59 309
spec 3839 0 3840
spec 3834 8 3841
refl 3807
law 3843
subst 3831 3806 3811 3842 3844
subst 3810 3812 3770 3830 3845
addS 60 8
law 3847
subst 3805 3807 3770 3846 3848
= 3800 3062
refl 3798
law 3851
subst 3850 58 60 309 3852
subst 3801 3802 3770 3849 3853
mulS 9 0
law 3855
subst 3797 3798 3770 3854 3856
intro 3857
gen 3858
mp 3773 3795 3859
gen 3860
mp 63 3768 3861
intro 3862
* 54 152
= 3864 152
imp 56 3865
all 3866
* 54 1
= 3868 1
ind 56
mul0 54
law 3871
mp 3869 3870 3872
* 54 9
= 3874 0
= 2199 0
s 1061
s 2208
= 3878 0
s 55
s 875
= 3881 152
refl 3880
law 3883
subst 3882 55 0 309 3884
= 3878 152
add0 55
law 3887
refl 3877
law 3889
subst 3886 1061 55 3888 3890
subst 3879 3880 152 3885 3891
addS 55 1
law 3893
subst 3876 3877 152 3892 3894
mulS 54 0
law 3896
subst 3875 1063 152 3895 3897
intro 3898
gen 3899
mp 3867 3873 3900
mp 57 3863 3901
intro 3902
* 1 152
= 3904 1
imp 52 3905
all 3906
* 1 1
= 3908 1
ind 52
mul0 1
law 3911
mp 3909 3910 3912
* 1 9
= 3914 0
= 2271 0
add0 51
law 3917
subst 3916 51 1 309 3918
mulS 1 0
law 3920
subst 3915 1243 1 3919 3921
intro 3922
gen 3923
mp 3907 3913 3924
mp 53 3903 3925
intro 3926
= 102 28
= 101 20
imp 3928 3929
= 117 11
imp 3931 1519
all 3932
spec 43 20 309
spec 3933 8 3934
spec 3930 0 3935
= 3167 0
spec 17 8 2715
subst 3937 16 11 3938 309
subst 1099 45 11 3939 3210
mp 39 3936 3940
intro 3941
gen 3942
gen 3943
gen 3944
mp 50 3927 3945
intro 3946
+ 20 152
= 3948 3056
imp 3949 40
imp 41 3950
all 3951
= 1339 2
imp 3953 93
ind 41
subst 3551 2 0 1582 309
subst 201 1339 0 3956 3075
intro 3957
mp 3954 3955 3958
= 3162 12
inj 28 11
law 3961
+ 101 9
= 3963 0
subst 3964 3056 12 3713 309
= 0 3963
addS 20 0
law 3967
refl 3948
law 3969
subst 3966 3948 3162 3968 3970
subst 3165 3948 12 3965 3971
mp 3960 3962 3972
mp 39 309 3973
intro 3974
intro 3975
gen 3976
mp 3952 3959 3977
gen 3978
gen 3979
mp 44 3947 3980
intro 3981
+ 101 21
= 3983 0
+ 202 8
= 3985 0
+ 2736 0
+ 2737 0
+ 20 102
= 3988 3989
spec 3343 20 3344
spec 3990 0 3991
= 3985 16
spec 3178 8 3179
refl 22
law 3995
subst 3993 21 2736 3994 3996
subst 3986 3987 34 3992 3997
= 0 3985
+ 202 0
+ 101 28
= 4000 4001
= 3479 3386
all 4003
spec 26 20 309
spec 4004 8 4005
spec 4002 0 4006
subst 3999 22 23 4007 3996
subst 3984 22 34 3998 4008
gen 4009
gen 4010
gen 4011
mp 38 3982 4012
intro 4013
+ 20 16
+ 124 20
= 0 4016
spec 4004 0 4005
spec 3342 8 4018
refl 29
law 4020
subst 4017 29 4015 4019 4021
= 3983 102
refl 23
law 4024
subst 4023 11 16 3084 4025
subst 3984 4015 29 4022 4026
subst 3986 23 29 4027 4007
gen 4028
gen 4029
gen 4030
mp 33 4014 4031
intro 4032
+ 21 152
+ 20 3056
= 4034 4035
imp 24 4036
all 4037
+ 11 1
+ 8 2
= 4039 4040
ind 24
+ 21 1
= 4043 0
= 21 28
= 0 1339
refl 2
law 4047
subst 4046 2 0 1582 4048
refl 11
law 4050
subst 4045 0 2 4049 4051
add0 11
law 4053
subst 4044 11 4040 4052 4054
mp 4041 4042 4055
+ 202 9
= 4057 0
s 22
s 3985
= 4060 0
s 23
s 3983
= 4063 0
+ 20 12
+ 101 2148
= 4066 102
= 0 3070
subst 4068 3056 12 3713 3131
refl 4065
law 4070
subst 4067 12 3056 4069 4071
= 0 4066
addS 20 11
law 4074
subst 4073 4065 4062 4075 4071
subst 4064 4065 4035 4072 4076
= 4060 152
refl 4059
law 4079
subst 4078 22 23 309 4080
subst 4061 4062 4035 4077 4081
addS 21 0
law 4083
subst 4058 4059 4035 4082 4084
intro 4085
gen 4086
mp 4038 4056 4087
gen 4088
gen 4089
mp 27 4033 4090
intro 4091
+ 152 8
= 3056 4093
imp 17 4094
all 4095
= 2 5
ind 17
= 0 1333
refl 5
law 4100
subst 4099 5 0 2699 4101
subst 3549 0 5 4102 1582
mp 4097 4098 4103
s 16
+ 9 20
= 0 4106
spec 14 0 309
spec 13 8 4108
refl 4093
law 4110
subst 4107 4093 4105 4109 4111
= 2148 152
subst 4113 11 16 309 2373
subst 2202 4105 4093 4112 4114
subst 3071 12 4093 4115 3713
intro 4116
gen 4117
mp 4096 4104 4118
gen 4119
mp 19 4092 4120
intro 4121
+ 9 152
s 3056
= 4123 4124
imp 13 4125
all 4126
+ 152 1
= 4128 2720
ind 13
+ 9 1
= 4131 0
subst 3023 0 2 4049 3045
add0 152
law 4134
subst 4132 152 2720 4133 4135
mp 4129 4130 4136
+ 135 9
= 4138 0
s 10
s 2197
= 4141 0
s 12
s 2148
= 4144 152
refl 4143
law 4146
subst 4145 12 3056 4069 4147
= 4141 152
refl 4140
law 4150
subst 4149 10 12 309 4151
subst 4142 4143 4124 4148 4152
addS 9 0
law 4154
subst 4139 4140 4124 4153 4155
intro 4156
gen 4157
mp 4127 4137 4158
gen 4159
mp 15 4122 4160
intro 4161
+ 1 152
= 4163 152
imp 6 4164
all 4165
ind 6
mp 1134 4167 1347
+ 1 9
= 4169 0
s 5
s 1333
= 4172 152
refl 4171
law 4174
subst 4173 5 0 309 4175
addS 1 0
law 4177
subst 4170 4171 152 4176 4178
intro 4179
gen 4180
mp 4166 4168 4181
mp 7 4162 4182
intro 4183
gen 1582
mp 4 4184 4185"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((n1 + n4) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((n5 = (n0 + n6)) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((n5 = (n1 + n6)) → False)) → False) → False)) → False) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (n3 = 0))) → ((((∃ n6 : Nat, ((n1 + n6) = n2)) → ((n1 + n4) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (n4 = 0))) → ((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (n5 = (n0 + n6)))) → ((∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) ∧ (n5 = (n1 + n6)))) → False)))))))))) :=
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
