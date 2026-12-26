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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
+ 4 10
= 3 11
imp 12 6
all 13
imp 14 6
imp 9 15
all 16
all 17
all 18
= 3 10
imp 20 6
all 21
imp 22 6
+ 4 0
s 24
+ 25 2
= 26 11
imp 27 6
all 28
imp 29 6
imp 23 30
all 31
all 32
all 33
+ 10 2
+ 10 0
= 35 36
imp 37 6
all 38
imp 39 6
all 40
all 41
+ 4 2
= 43 0
s 10
+ 45 2
v n4
+ 47 4
= 46 48
imp 49 6
all 50
imp 51 6
imp 52 9
imp 44 53
all 54
all 55
all 56
all 57
= 36 35
= 0 2
imp 59 60
all 61
all 62
all 63
= 3 45
imp 65 6
all 66
imp 67 6
+ 0 2
= 69 10
imp 70 6
all 71
imp 72 6
imp 68 73
all 74
all 75
= 35 0
imp 77 6
all 78
imp 79 6
= 2 0
imp 80 81
imp 68 82
all 83
all 84
s 1
+ 86 2
= 87 45
imp 88 6
all 89
imp 90 6
imp 23 91
all 92
all 93
= 3 1
imp 95 6
all 96
imp 97 6
all 98
imp 99 6
imp 94 100
imp 101 6
imp 102 6
imp 85 103
imp 104 6
imp 105 6
imp 76 106
imp 107 6
imp 108 6
imp 64 109
imp 110 6
imp 111 6
imp 58 112
imp 113 6
imp 114 6
imp 42 115
imp 116 6
imp 117 6
imp 34 118
imp 119 6
imp 120 6
imp 19 121
imp 122 6"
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
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
= 96 8
= 20 0
+ 96 20
= 184 11
imp 183 185
imp 182 186
all 187
all 188
all 189
all 190
+ 54 0
= 147 192
all 193
* 1 20
+ 195 0
= 8 196
imp 88 197
all 198
all 199
all 200
v n6
v n5
+ 202 203
= 204 20
+ 111 96
= 206 8
* 202 0
+ 208 111
* 203 0
+ 210 96
+ 209 211
+ 70 8
= 212 213
imp 207 214
imp 205 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
imp 166 83
imp 224 158
all 225
all 226
s 119
+ 228 0
= 229 184
imp 230 83
all 231
imp 232 83
imp 178 233
all 234
all 235
all 236
= 28 21
imp 238 83
all 239
imp 240 83
all 241
all 242
= 131 206
imp 244 83
all 245
imp 246 83
= 10 96
imp 248 83
all 249
imp 250 83
imp 247 251
imp 102 252
all 253
all 254
all 255
all 256
= 21 28
imp 258 88
all 259
all 260
all 261
= 10 130
imp 263 83
all 264
imp 265 83
imp 266 158
all 267
all 268
= 0 8
imp 92 270
imp 266 271
all 272
all 273
s 9
+ 275 0
= 276 130
imp 277 83
all 278
imp 279 83
imp 178 280
all 281
all 282
= 10 9
imp 284 83
all 285
imp 286 83
all 287
imp 288 83
imp 283 289
imp 290 83
imp 291 83
imp 274 292
imp 293 83
imp 294 83
imp 269 295
imp 296 83
imp 297 83
imp 262 298
imp 299 83
imp 300 83
imp 257 301
imp 302 83
imp 303 83
imp 243 304
imp 305 83
imp 306 83
imp 237 307
imp 308 83
= 10 184
imp 310 83
all 311
imp 312 83
imp 251 313
all 314
all 315
all 316
hyp
+ 184 0
= 319 8
imp 320 83
all 321
imp 322 83
imp 323 83
+ 206 0
= 325 8
imp 326 83
all 327
imp 328 83
imp 329 83
= 10 206
imp 331 83
all 332
imp 333 83
imp 330 334
spec 180 21 318
spec 335 0 336
= 229 119
imp 338 83
all 339
imp 340 83
spec 143 28 318
+ 9 184
+ 343 0
= 344 119
imp 345 83
all 346
imp 347 83
= 229 343
imp 349 83
all 350
imp 351 83
s 117
+ 353 0
+ 130 206
= 354 355
imp 356 83
all 357
imp 358 83
+ 355 0
= 360 8
imp 361 83
all 362
imp 363 83
= 354 8
imp 365 83
all 366
imp 367 83
imp 364 368
imp 359 369
+ 203 96
s 371
+ 372 0
= 373 20
imp 374 83
all 375
imp 376 83
= 373 8
imp 378 83
all 379
imp 380 83
imp 92 381
imp 377 382
all 383
+ 147 21
s 28
spec 109 386 318
spec 384 385 387
spec 370 28 388
+ 386 8
= 390 385
spec 350 8 318
+ 228 20
= 393 0
* 54 8
* 54 20
+ 396 54
+ 395 397
+ 55 398
= 0 343
= 343 0
* 1 8
+ 195 54
+ 402 403
+ 55 404
+ 396 1
+ 395 406
+ 51 407
+ 405 408
+ 404 407
= 410 398
+ 54 1
= 412 54
* 1 96
+ 414 54
+ 195 415
* 54 96
+ 417 1
+ 396 418
+ 416 419
+ 417 54
+ 396 421
= 420 422
+ 55 416
+ 51 419
+ 424 425
+ 55 422
= 426 427
imp 423 428
imp 413 429
* 1 111
+ 431 54
+ 414 432
* 54 111
+ 434 1
+ 417 435
+ 433 436
= 437 8
+ 55 433
+ 51 436
+ 439 440
+ 55 8
= 441 442
imp 438 443
imp 413 444
all 445
= 412 20
* 1 203
+ 448 54
+ 431 449
* 54 203
+ 451 1
+ 434 452
+ 450 453
= 454 8
+ 55 450
+ 51 453
+ 456 457
= 458 213
imp 455 459
imp 447 460
all 461
all 462
* 1 202
+ 464 54
+ 448 465
+ 466 96
= 467 8
+ 55 466
+ 51 96
+ 469 470
= 471 213
imp 468 472
imp 447 473
all 474
all 475
all 476
+ 55 111
+ 478 470
= 479 213
imp 207 480
imp 447 481
all 482
all 483
all 484
all 485
+ 54 203
= 487 20
+ 478 211
= 489 213
imp 207 490
imp 488 491
all 492
all 493
all 494
all 495
all 496
spec 222 54 318
spec 497 1 498
spec 486 404 499
spec 477 407 500
spec 463 54 501
spec 446 398 502
spec 430 0 503
spec 3 54 318
mp 413 504 505
+ 403 406
= 507 397
+ 1 54
= 509 54
+ 415 418
= 511 421
+ 51 415
+ 55 418
+ 513 514
+ 55 421
= 515 516
imp 512 517
imp 510 518
+ 432 435
= 520 8
+ 51 432
+ 55 435
+ 522 523
= 524 442
imp 521 525
imp 510 526
all 527
= 509 20
+ 449 452
= 530 8
+ 51 449
+ 55 452
+ 532 533
= 534 213
imp 531 535
imp 529 536
all 537
all 538
+ 465 96
= 540 8
+ 51 465
+ 55 96
+ 542 543
= 544 213
imp 541 545
imp 529 546
all 547
all 548
all 549
+ 51 111
+ 551 543
= 552 213
imp 207 553
imp 529 554
all 555
all 556
all 557
all 558
+ 1 203
= 560 20
+ 551 211
= 562 213
imp 207 563
imp 561 564
all 565
all 566
all 567
all 568
all 569
spec 222 1 318
spec 570 54 571
spec 559 403 572
spec 550 406 573
spec 539 54 574
spec 528 397 575
spec 519 8 576
spec 6 54 318
mp 510 577 578
+ 51 54
+ 55 1
+ 580 581
+ 55 54
= 582 583
imp 413 584
imp 510 585
= 412 8
= 582 442
imp 587 588
imp 510 589
all 590
= 582 213
imp 587 592
imp 529 593
all 594
all 595
+ 54 96
= 597 8
+ 580 543
= 599 213
imp 598 600
imp 529 601
all 602
all 603
all 604
spec 559 54 572
spec 605 1 606
spec 596 54 607
spec 591 54 608
spec 586 20 609
mp 510 610 578
mp 413 611 505
mp 508 579 612
mp 411 506 613
= 21 408
= 147 405
+ 395 416
= 9 617
= 184 0
+ 617 0
= 343 620
imp 619 621
imp 618 622
= 130 8
= 206 0
= 355 11
imp 625 626
imp 624 627
all 628
s 96
= 630 8
+ 630 20
= 632 11
imp 183 633
imp 631 634
all 635
all 636
spec 190 147 318
spec 637 21 638
spec 629 405 639
spec 623 408 640
= 9 0
+ 54 8
= 643 0
+ 51 404
+ 195 1
+ 402 646
+ 55 647
+ 645 648
+ 404 647
= 650 404
+ 414 1
+ 195 652
+ 416 653
= 654 416
+ 51 416
+ 55 653
+ 656 657
= 658 424
imp 655 659
imp 510 660
+ 431 1
+ 414 662
+ 433 663
= 664 8
+ 51 433
+ 55 663
+ 666 667
= 668 442
imp 665 669
imp 510 670
all 671
+ 448 1
+ 431 673
+ 450 674
= 675 8
+ 51 450
+ 55 674
+ 677 678
= 679 213
imp 676 680
imp 529 681
all 682
all 683
+ 51 466
+ 685 543
= 686 213
imp 468 687
imp 529 688
all 689
all 690
all 691
spec 559 404 572
spec 692 647 693
spec 684 54 694
spec 672 404 695
spec 661 0 696
mp 510 697 578
+ 403 646
= 699 403
+ 1 1
= 701 1
+ 415 652
= 703 415
+ 51 652
+ 513 705
= 706 513
imp 704 707
imp 702 708
+ 432 662
= 710 8
+ 51 662
+ 522 712
+ 51 8
= 713 714
imp 711 715
imp 702 716
all 717
= 701 20
+ 449 673
= 720 8
+ 51 673
+ 532 722
= 723 213
imp 721 724
imp 719 725
all 726
all 727
+ 542 470
= 729 213
imp 541 730
imp 719 731
all 732
all 733
all 734
+ 551 470
= 736 213
imp 207 737
imp 719 738
all 739
all 740
all 741
all 742
spec 570 1 571
spec 743 403 744
spec 735 646 745
spec 728 1 746
spec 718 403 747
spec 709 8 748
spec 3 1 318
mp 702 749 750
+ 51 1
+ 580 752
= 753 580
imp 413 754
imp 702 755
= 753 714
imp 587 757
imp 702 758
all 759
= 753 213
imp 587 761
imp 719 762
all 763
all 764
+ 580 470
= 766 213
imp 598 767
imp 719 768
all 769
all 770
all 771
spec 743 54 744
spec 772 1 773
spec 765 1 774
spec 760 54 775
spec 756 20 776
mp 702 777 750
mp 413 778 505
mp 700 751 779
mp 651 698 780
= 0 648
= 54 645
+ 402 416
= 54 784
+ 784 0
= 643 786
imp 88 787
imp 785 788
= 54 8
+ 54 20
= 791 11
imp 183 792
imp 790 793
all 794
all 795
spec 190 54 318
spec 796 0 797
spec 795 645 798
spec 789 648 799
= 54 404
= 54 0
+ 402 0
= 54 803
imp 802 804
spec 200 0 318
spec 199 54 806
spec 805 404 807
= 54 403
= 54 196
imp 802 810
+ 414 0
= 8 812
imp 88 813
all 814
spec 200 8 318
spec 815 54 816
spec 811 403 817
= 54 54
= 54 812
imp 802 820
+ 431 0
= 8 822
imp 88 823
all 824
spec 200 20 318
spec 825 54 826
spec 821 54 827
refl 54
law 829
mp 819 828 830
mp 809 818 831
mp 801 808 832
mp 783 800 833
+ 395 653
= 0 835
= 835 0
add0 0
law 838
+ 0 647
+ 8 653
= 841 11
= 653 0
add0 1
law 844
+ 1 646
+ 1 652
= 847 5
= 652 0
= 652 2
spec 52 20 318
refl 646
law 852
subst 850 195 1 851 853
subst 849 701 1 845 854
refl 846
law 856
subst 848 646 1 855 857
+ 0 652
= 653 859
spec 52 8 318
refl 647
law 862
subst 860 402 1 861 863
subst 843 846 701 858 864
subst 843 701 1 845 865
refl 840
law 867
subst 842 647 1 866 868
+ 0 653
= 835 870
spec 56 0 318
refl 648
law 873
subst 871 55 0 872 874
subst 837 840 2 869 875
subst 837 2 0 839 876
subst 836 648 0 877 874
mp 782 834 878
subst 644 649 405 781 879
spec 193 0 318
subst 642 192 405 880 881
mp 616 641 882
+ 402 406
+ 51 884
+ 395 646
+ 51 886
+ 885 887
+ 884 886
= 889 407
+ 195 418
+ 396 652
+ 891 892
= 893 419
+ 51 891
+ 51 892
+ 895 896
= 897 425
imp 894 898
imp 702 899
+ 414 435
+ 417 662
+ 901 902
= 903 8
+ 51 901
+ 51 902
+ 905 906
= 907 714
imp 904 908
imp 702 909
all 910
+ 431 452
+ 434 673
+ 912 913
= 914 8
+ 51 912
+ 51 913
+ 916 917
= 918 213
imp 915 919
imp 719 920
all 921
all 922
* 54 202
+ 924 1
+ 448 925
+ 926 96
= 927 8
+ 51 926
+ 929 470
= 930 213
imp 928 931
imp 719 932
all 933
all 934
all 935
spec 743 884 744
spec 936 886 937
spec 923 1 938
spec 911 407 939
spec 900 0 940
mp 702 941 750
+ 406 646
= 943 406
+ 418 652
= 945 418
+ 51 418
+ 55 652
+ 947 948
= 949 514
imp 946 950
imp 510 951
+ 435 662
= 953 8
+ 51 435
+ 55 662
+ 955 956
= 957 442
imp 954 958
imp 510 959
all 960
+ 452 673
= 962 8
+ 51 452
+ 55 673
+ 964 965
= 966 213
imp 963 967
imp 529 968
all 969
all 970
+ 925 96
= 972 8
+ 51 925
+ 974 543
= 975 213
imp 973 976
imp 529 977
all 978
all 979
all 980
spec 559 406 572
spec 981 646 982
spec 971 54 983
spec 961 406 984
spec 952 8 985
mp 510 986 578
+ 581 752
= 988 581
imp 702 989
imp 413 990
= 701 8
= 988 442
imp 992 993
imp 413 994
all 995
= 988 213
imp 992 997
imp 447 998
all 999
all 1000
+ 1 96
= 1002 8
+ 581 470
= 1004 213
imp 1003 1005
imp 447 1006
all 1007
all 1008
all 1009
spec 486 1 499
spec 1010 1 1011
spec 1001 54 1012
spec 996 1 1013
spec 991 20 1014
mp 413 1015 505
mp 702 1016 750
mp 944 987 1017
mp 890 942 1018
= 8 887
= 20 885
+ 402 891
= 96 1022
+ 1022 0
= 184 1024
imp 183 1025
imp 1023 1026
= 111 8
= 96 0
= 206 11
imp 1029 1030
imp 1028 1031
all 1032
= 203 8
+ 203 20
= 1035 11
imp 183 1036
imp 1034 1037
all 1038
all 1039
spec 190 20 318
spec 1040 8 1041
spec 1033 885 1042
spec 1027 887 1043
= 0 1022
= 1022 0
+ 1 20
spec 6 20 318
+ 1 884
+ 1 891
= 1050 5
= 891 0
+ 1 406
+ 1 418
= 1054 5
= 418 0
+ 20 1
add0 20
law 1058
= 418 2
spec 56 20 318
refl 406
law 1062
subst 1060 396 20 1061 1063
subst 1056 1057 20 1059 1064
refl 1053
law 1066
subst 1055 406 20 1065 1067
+ 0 418
= 891 1069
refl 884
law 1071
subst 1070 402 1 861 1072
subst 1052 1053 1047 1068 1073
subst 1052 1047 20 1048 1074
refl 1049
law 1076
subst 1051 884 20 1075 1077
+ 0 891
= 1022 1079
spec 52 0 318
refl 885
law 1082
subst 1080 51 1 1081 1083
subst 1046 1049 1047 1078 1084
subst 1046 1047 20 1048 1085
subst 1045 885 20 1086 1083
mp 1021 1044 1087
+ 402 892
= 0 1089
= 1089 0
+ 1 8
spec 6 8 318
+ 1 886
+ 1 892
= 1095 5
= 892 0
+ 8 1
add0 8
law 1099
+ 8 646
+ 20 652
= 1102 28
refl 1101
law 1104
subst 1103 646 1 855 1105
= 892 859
spec 56 8 318
refl 886
law 1109
subst 1107 395 8 1108 1110
subst 1097 1101 1098 1106 1111
subst 1097 1098 8 1100 1112
refl 1094
law 1114
subst 1096 886 8 1113 1115
+ 0 892
= 1089 1117
refl 887
law 1119
subst 1118 51 1 1081 1120
subst 1091 1094 1092 1116 1121
subst 1091 1092 8 1093 1122
subst 1090 887 8 1123 1120
mp 1020 1088 1124
subst 619 888 408 1019 1125
mp 615 883 1126
subst 401 409 399 614 1127
refl 385
law 1129
subst 400 385 399 1128 1130
+ 402 397
+ 55 1132
+ 1133 887
+ 1132 886
= 1135 398
+ 195 421
+ 1137 892
= 1138 422
+ 55 1137
+ 1140 896
= 1141 427
imp 1139 1142
imp 413 1143
+ 434 54
+ 414 1145
+ 1146 902
= 1147 8
+ 55 1146
+ 1149 906
= 1150 442
imp 1148 1151
imp 413 1152
all 1153
+ 451 54
+ 431 1155
+ 1156 913
= 1157 8
+ 55 1156
+ 1159 917
= 1160 213
imp 1158 1161
imp 447 1162
all 1163
all 1164
+ 924 54
+ 448 1166
+ 1167 96
= 1168 8
+ 55 1167
+ 1170 470
= 1171 213
imp 1169 1172
imp 447 1173
all 1174
all 1175
all 1176
spec 486 1132 499
spec 1177 886 1178
spec 1165 54 1179
spec 1154 398 1180
spec 1144 0 1181
mp 413 1182 505
+ 397 646
= 1184 397
+ 421 652
= 1186 421
+ 51 421
+ 1188 948
= 1189 516
imp 1187 1190
imp 510 1191
+ 1145 662
= 1193 8
+ 51 1145
+ 1195 956
= 1196 442
imp 1194 1197
imp 510 1198
all 1199
+ 1155 673
= 1201 8
+ 51 1155
+ 1203 965
= 1204 213
imp 1202 1205
imp 529 1206
all 1207
all 1208
+ 1166 96
= 1210 8
+ 51 1166
+ 1212 543
= 1213 213
imp 1211 1214
imp 529 1215
all 1216
all 1217
all 1218
spec 559 397 572
spec 1219 646 1220
spec 1209 54 1221
spec 1200 397 1222
spec 1192 8 1223
mp 510 1224 578
+ 583 752
= 1226 583
imp 413 1227
imp 413 1228
= 1226 442
imp 587 1230
imp 413 1231
all 1232
= 1226 213
imp 587 1234
imp 447 1235
all 1236
all 1237
+ 583 470
= 1239 213
imp 598 1240
imp 447 1241
all 1242
all 1243
all 1244
spec 486 54 499
spec 1245 1 1246
spec 1238 54 1247
spec 1233 54 1248
spec 1229 20 1249
mp 413 1250 505
mp 413 1251 505
mp 1185 1225 1252
mp 1136 1183 1253
= 386 1133
+ 395 1137
= 228 1256
+ 1256 0
= 393 1258
imp 183 1259
imp 1257 1260
= 353 8
+ 353 96
= 1263 11
imp 1029 1264
imp 1262 1265
all 1266
= 372 8
+ 372 20
= 1269 11
imp 183 1270
imp 1268 1271
all 1272
all 1273
spec 190 386 318
spec 1274 8 1275
spec 1267 1133 1276
spec 1261 887 1277
= 228 0
+ 54 28
+ 54 119
= 1281 0
+ 55 884
+ 645 1283
+ 404 884
= 1285 1132
+ 416 891
= 1287 1137
+ 55 891
+ 656 1289
= 1290 1140
imp 1288 1291
imp 510 1292
+ 433 901
= 1294 8
+ 55 901
+ 666 1296
= 1297 442
imp 1295 1298
imp 510 1299
all 1300
+ 450 912
= 1302 8
+ 55 912
+ 677 1304
= 1305 213
imp 1303 1306
imp 529 1307
all 1308
all 1309
spec 692 884 693
spec 1310 54 1311
spec 1301 1132 1312
spec 1293 0 1313
mp 510 1314 578
+ 513 947
= 1316 1188
imp 512 1317
imp 702 1318
+ 522 955
= 1320 714
imp 521 1321
imp 702 1322
all 1323
+ 532 964
= 1325 213
imp 531 1326
imp 719 1327
all 1328
all 1329
spec 735 406 745
spec 1330 1 1331
spec 1324 397 1332
spec 1319 8 1333
mp 702 1334 750
mp 508 1335 612
mp 1286 1315 1336
= 28 1283
= 119 0
= 1281 786
imp 1339 1340
imp 785 1341
= 117 0
+ 54 117
= 1344 11
imp 1343 1345
imp 790 1346
all 1347
spec 796 28 797
spec 1348 645 1349
spec 1342 1283 1350
mp 783 1351 833
+ 885 648
+ 884 647
= 1354 884
+ 891 653
= 1356 891
+ 895 657
= 1358 1289
imp 1357 1359
imp 510 1360
+ 901 663
= 1362 8
+ 905 667
= 1364 442
imp 1363 1365
imp 510 1366
all 1367
+ 912 674
= 1369 8
+ 916 678
= 1371 213
imp 1370 1372
imp 529 1373
all 1374
all 1375
+ 929 543
= 1377 213
imp 928 1378
imp 529 1379
all 1380
all 1381
all 1382
spec 559 884 572
spec 1383 647 1384
spec 1376 54 1385
spec 1368 884 1386
spec 1361 0 1387
mp 510 1388 578
+ 947 705
= 1390 947
imp 946 1391
imp 702 1392
+ 955 712
= 1394 714
imp 954 1395
imp 702 1396
all 1397
+ 964 722
= 1399 213
imp 963 1400
imp 719 1401
all 1402
all 1403
+ 974 470
= 1405 213
imp 973 1406
imp 719 1407
all 1408
all 1409
all 1410
spec 743 406 744
spec 1411 646 1412
spec 1404 1 1413
spec 1398 406 1414
spec 1393 8 1415
mp 702 1416 750
mp 944 1417 1017
mp 1355 1389 1418
= 119 1024
imp 88 1420
imp 1023 1421
= 117 11
imp 183 1423
imp 1028 1424
all 1425
spec 1040 0 1041
spec 1426 885 1427
spec 1422 648 1428
mp 1021 1429 1087
mp 782 1430 878
subst 1339 1353 1283 1419 1431
mp 1338 1352 1432
subst 1282 1284 1133 1337 1433
spec 193 28 318
subst 1279 1280 1133 1434 1435
mp 1255 1278 1436
mp 1020 1437 1124
subst 394 1134 399 1254 1438
subst 394 399 385 1131 1439
mp 391 392 1440
intro 1441
mp 352 389 1442
= 131 111
imp 1444 83
all 1445
imp 1446 83
+ 111 8
= 360 1448
imp 1449 83
all 1450
imp 1451 83
imp 329 1452
imp 1447 1453
+ 630 0
= 1455 203
imp 1456 83
all 1457
imp 1458 83
+ 632 0
+ 203 8
= 1460 1461
imp 1462 83
all 1463
imp 1464 83
imp 92 1465
imp 1459 1466
all 1467
s 111
+ 1469 0
= 1470 96
imp 1471 83
all 1472
imp 1473 83
+ 1469 20
+ 1475 0
= 1476 119
imp 1477 83
all 1478
imp 1479 83
imp 92 1480
imp 1474 1481
all 1482
all 1483
spec 128 147 318
spec 1484 20 1485
spec 1468 21 1486
spec 1454 0 1487
mp 251 1488 318
mp 323 1489 318
mp 348 1443 1490
mp 341 342 1491
intro 1492
mp 324 337 1493
intro 1494
gen 1495
gen 1496
gen 1497
mp 317 318 1498
= 319 119
imp 1500 83
all 1501
imp 1502 83
imp 1503 83
spec 335 28 336
+ 20 119
s 1506
+ 1507 0
= 1508 1506
imp 1509 83
all 1510
imp 1511 83
spec 143 34 318
= 344 1506
imp 1514 83
all 1515
imp 1516 83
= 1508 343
imp 1518 83
all 1519
imp 1520 83
+ 96 117
s 1522
+ 1523 0
= 1524 355
imp 1525 83
all 1526
imp 1527 83
= 1524 8
imp 1529 83
all 1530
imp 1531 83
imp 364 1532
imp 1528 1533
+ 111 371
s 1535
+ 1536 0
= 1537 20
imp 1538 83
all 1539
imp 1540 83
= 1537 8
imp 1542 83
all 1543
imp 1544 83
imp 92 1545
imp 1541 1546
all 1547
s 34
spec 109 1549 318
spec 1548 385 1550
spec 1534 34 1551
+ 1549 1
= 1553 385
spec 1519 1 318
+ 1507 1
= 1556 0
+ 51 647
+ 399 1558
+ 398 647
= 1560 398
+ 422 653
= 1562 422
+ 51 653
+ 427 1564
= 1565 427
imp 1563 1566
imp 413 1567
+ 417 1145
+ 1569 663
= 1570 8
+ 55 1569
+ 51 663
+ 1572 1573
= 1574 442
imp 1571 1575
imp 413 1576
all 1577
+ 434 1155
+ 1579 674
= 1580 8
+ 55 1579
+ 51 674
+ 1582 1583
= 1584 213
imp 1581 1585
imp 447 1586
all 1587
all 1588
+ 451 1166
+ 1590 96
= 1591 8
+ 55 1590
+ 1593 470
= 1594 213
imp 1592 1595
imp 447 1596
all 1597
all 1598
all 1599
spec 486 398 499
spec 1600 647 1601
spec 1589 54 1602
spec 1578 398 1603
spec 1568 0 1604
mp 413 1605 505
+ 516 705
= 1607 516
imp 1187 1608
imp 413 1609
+ 55 1145
+ 1611 712
= 1612 442
imp 1194 1613
imp 413 1614
all 1615
+ 55 1155
+ 1617 722
= 1618 213
imp 1202 1619
imp 447 1620
all 1621
all 1622
+ 55 1166
+ 1624 470
= 1625 213
imp 1211 1626
imp 447 1627
all 1628
all 1629
all 1630
spec 486 397 499
spec 1631 646 1632
spec 1623 54 1633
spec 1616 397 1634
spec 1610 8 1635
mp 413 1636 505
mp 1185 1637 1252
mp 1561 1606 1638
= 1 1558
= 1549 399
+ 395 422
= 1507 1642
= 1 0
+ 1642 0
= 1556 1645
imp 1644 1646
imp 1643 1647
= 1523 8
+ 1523 1
= 1650 11
imp 1644 1651
imp 1649 1652
all 1653
= 1536 8
+ 1536 20
= 1656 11
imp 183 1657
imp 1655 1658
all 1659
all 1660
spec 190 1549 318
spec 1661 1 1662
spec 1654 399 1663
spec 1648 1558 1664
= 1507 0
+ 54 34
+ 54 1506
= 1668 0
+ 55 407
+ 645 1670
+ 55 419
+ 656 1672
= 1673 427
imp 423 1674
imp 510 1675
+ 55 436
+ 666 1677
= 1678 442
imp 438 1679
imp 510 1680
all 1681
+ 55 453
+ 677 1683
= 1684 213
imp 455 1685
imp 529 1686
all 1687
all 1688
spec 692 407 693
spec 1689 54 1690
spec 1682 398 1691
spec 1676 0 1692
mp 510 1693 578
mp 411 1694 613
= 34 1670
= 1506 0
= 1668 786
imp 1697 1698
imp 785 1699
= 1522 0
+ 54 1522
= 1702 11
imp 1701 1703
imp 790 1704
all 1705
spec 796 34 797
spec 1706 645 1707
spec 1700 1670 1708
mp 783 1709 833
+ 887 1283
+ 886 884
= 1712 407
+ 892 891
= 1714 419
+ 896 1289
= 1716 1672
imp 1715 1717
imp 510 1718
+ 902 901
= 1720 8
+ 906 1296
= 1722 442
imp 1721 1723
imp 510 1724
all 1725
+ 913 912
= 1727 8
+ 917 1304
= 1729 213
imp 1728 1730
imp 529 1731
all 1732
all 1733
+ 464 1
+ 451 1735
+ 1736 96
= 1737 8
+ 51 1736
+ 1739 543
= 1740 213
imp 1738 1741
imp 529 1742
all 1743
all 1744
all 1745
spec 559 886 572
spec 1746 884 1747
spec 1734 54 1748
spec 1726 407 1749
spec 1719 0 1750
mp 510 1751 578
+ 646 406
= 1753 406
+ 652 418
= 1755 418
+ 948 947
= 1757 514
imp 1756 1758
imp 413 1759
+ 662 435
= 1761 8
+ 956 955
= 1763 442
imp 1762 1764
imp 413 1765
all 1766
+ 673 452
= 1768 8
+ 965 964
= 1770 213
imp 1769 1771
imp 447 1772
all 1773
all 1774
+ 1735 96
= 1776 8
+ 55 1735
+ 1778 470
= 1779 213
imp 1777 1780
imp 447 1781
all 1782
all 1783
all 1784
spec 486 646 499
spec 1785 406 1786
spec 1775 54 1787
spec 1767 406 1788
spec 1760 8 1789
mp 413 1790 505
+ 752 581
= 1792 581
imp 702 1793
imp 510 1794
= 1792 442
imp 992 1796
imp 510 1797
all 1798
= 1792 213
imp 992 1800
imp 529 1801
all 1802
all 1803
+ 752 543
= 1805 213
imp 1003 1806
imp 529 1807
all 1808
all 1809
all 1810
spec 559 1 572
spec 1811 1 1812
spec 1804 54 1813
spec 1799 1 1814
spec 1795 20 1815
mp 510 1816 578
mp 702 1817 750
mp 1754 1791 1818
mp 1713 1752 1819
= 20 1089
+ 1089 0
= 1506 1822
imp 1339 1823
imp 1821 1824
= 1522 11
imp 1343 1826
imp 182 1827
all 1828
all 1426
spec 190 8 318
spec 1830 28 1831
spec 1829 887 1832
spec 1825 1283 1833
mp 1020 1834 1124
mp 1338 1835 1432
subst 1697 1711 1670 1820 1836
mp 1696 1710 1837
subst 1669 1671 399 1695 1838
spec 193 34 318
subst 1666 1667 399 1839 1840
mp 1641 1665 1841
= 1 647
= 1 803
imp 1644 1844
spec 199 1 806
spec 1845 647 1846
= 1 646
= 1 196
imp 1644 1849
spec 815 1 816
spec 1850 646 1851
= 1 1
= 1 812
imp 1644 1854
spec 825 1 826
spec 1855 1 1856
refl 1
law 1858
mp 1853 1857 1859
mp 1848 1852 1860
mp 1843 1847 1861
mp 1640 1842 1862
subst 1557 1559 399 1639 1863
subst 1557 399 385 1131 1864
mp 1554 1555 1865
intro 1866
mp 1521 1552 1867
= 131 96
imp 1869 83
all 1870
imp 1871 83
= 360 119
imp 1873 83
all 1874
imp 1875 83
imp 329 1876
imp 1872 1877
= 1455 111
imp 1879 83
all 1880
imp 1881 83
= 1460 1448
imp 1883 83
all 1884
imp 1885 83
imp 92 1886
imp 1882 1887
all 1888
spec 1484 8 1485
spec 1889 21 1890
spec 1878 28 1891
mp 178 1892 318
mp 1503 1893 318
mp 1517 1868 1894
mp 1512 1513 1895
intro 1896
mp 1504 1505 1897
intro 1898
gen 1899
gen 1900
gen 1901
mp 237 318 1902
s 21
+ 1904 0
= 1905 20
imp 1906 83
all 1907
imp 1908 83
imp 1909 83
s 184
+ 1911 0
= 1912 8
imp 1913 83
all 1914
imp 1915 83
imp 1916 83
= 11 184
imp 1918 83
all 1919
imp 1920 83
imp 1917 1921
spec 226 11 318
spec 1922 8 1923
= 131 20
imp 1925 83
all 1926
imp 1927 83
spec 143 8 318
= 131 1904
imp 1930 83
all 1931
imp 1932 83
= 1455 1911
imp 1934 83
all 1935
imp 1936 83
= 1455 8
imp 1938 83
all 1939
imp 1940 83
imp 1916 1941
imp 1937 1942
= 1470 20
imp 1944 83
all 1945
imp 1946 83
= 1470 8
imp 1948 83
all 1949
imp 1950 83
imp 92 1951
imp 1947 1952
all 1953
spec 109 9 318
spec 1954 12 1955
spec 1943 8 1956
spec 1931 0 318
+ 130 8
= 1959 0
+ 395 54
+ 55 1961
= 0 1904
= 1904 0
+ 54 11
+ 54 21
= 1966 0
+ 402 54
+ 51 1968
+ 395 1
+ 55 1970
+ 1969 1971
+ 1968 1970
= 1973 1961
+ 51 403
+ 55 406
+ 1975 1976
+ 55 397
= 1977 1978
imp 508 1979
imp 510 1980
= 511 8
= 515 442
imp 1982 1983
imp 510 1984
all 1985
= 524 213
imp 521 1987
imp 529 1988
all 1989
all 1990
+ 449 96
= 1992 8
+ 532 543
= 1994 213
imp 1993 1995
imp 529 1996
all 1997
all 1998
all 1999
spec 559 1968 572
spec 2000 1970 2001
spec 1991 54 2002
spec 1986 1961 2003
spec 1981 0 2004
mp 510 2005 578
spec 586 8 609
mp 510 2007 578
mp 413 2008 505
mp 1974 2006 2009
= 11 1971
= 54 1969
= 21 0
+ 404 0
= 1966 2014
imp 2013 2015
imp 801 2016
+ 54 184
= 2018 11
imp 619 2019
imp 790 2020
all 2021
spec 796 11 797
spec 2022 1969 2023
spec 2017 1971 2024
= 54 1968
spec 805 1968 807
spec 811 54 817
mp 819 2028 830
mp 2026 2027 2029
mp 2012 2025 2030
+ 51 1970
+ 402 1
+ 55 2033
+ 2032 2034
+ 1970 2033
= 2036 1970
+ 51 406
+ 55 646
+ 2038 2039
= 2040 1976
imp 944 2041
imp 510 2042
= 945 8
= 949 442
imp 2044 2045
imp 510 2046
all 2047
= 957 213
imp 954 2049
imp 529 2050
all 2051
all 2052
+ 452 96
= 2054 8
+ 964 543
= 2056 213
imp 2055 2057
imp 529 2058
all 2059
all 2060
all 2061
spec 559 1970 572
spec 2062 2033 2063
spec 2053 54 2064
spec 2048 1970 2065
spec 2043 0 2066
mp 510 2067 578
spec 991 8 1014
mp 413 2069 505
mp 702 2070 750
mp 2037 2068 2071
= 0 2034
= 8 2032
= 20 884
+ 884 0
= 21 2076
imp 88 2077
imp 2075 2078
spec 1830 0 1831
spec 188 2032 2080
spec 2079 2034 2081
= 0 884
= 884 0
+ 1 1970
= 1053 5
= 406 0
= 406 2
refl 1970
law 2089
subst 2088 395 8 1108 2090
subst 2087 1098 8 1100 2091
refl 2085
law 2093
subst 2086 1970 8 2092 2094
+ 0 406
= 884 2096
refl 2032
law 2098
subst 2097 51 1 1081 2099
subst 2084 2085 1092 2095 2100
subst 2084 1092 8 1093 2101
subst 2083 2032 8 2102 2099
mp 2074 2082 2103
= 0 886
= 886 0
+ 0 2033
= 1101 11
= 646 0
= 646 2
refl 2033
law 2111
subst 2110 402 1 861 2112
subst 2109 701 1 845 2113
refl 2107
law 2115
subst 2108 2033 1 2114 2116
+ 0 646
= 886 2118
refl 2034
law 2120
subst 2119 55 0 872 2121
subst 2106 2107 2 2117 2122
subst 2106 2 0 839 2123
subst 2105 2034 0 2124 2121
mp 2073 2104 2125
subst 2013 2035 1971 2072 2126
mp 2011 2031 2127
subst 1967 1972 1962 2010 2128
spec 193 11 318
subst 1964 1965 1962 2129 2130
refl 12
law 2132
subst 1963 12 1962 2131 2133
+ 51 1961
+ 2135 2034
+ 1961 2033
= 2137 1961
+ 51 397
+ 2139 2039
= 2140 1978
imp 1185 2141
imp 510 2142
= 1186 8
= 1189 442
imp 2144 2145
imp 510 2146
all 2147
= 1196 213
imp 1194 2149
imp 529 2150
all 2151
all 2152
+ 1155 96
= 2154 8
+ 1203 543
= 2156 213
imp 2155 2157
imp 529 2158
all 2159
all 2160
all 2161
spec 559 1961 572
spec 2162 2033 2163
spec 2153 54 2164
spec 2148 1961 2165
spec 2143 0 2166
mp 510 2167 578
spec 1229 8 1249
mp 413 2169 505
mp 413 2170 505
mp 2138 2168 2171
= 9 2135
= 130 1132
+ 1132 0
= 1959 2175
imp 88 2176
imp 2174 2177
= 1469 8
= 1475 11
imp 183 2180
imp 2179 2181
all 2182
all 2183
spec 190 9 318
spec 2184 0 2185
spec 636 2135 2186
spec 2178 2034 2187
= 130 0
= 791 0
+ 1969 2032
+ 1975 2038
= 2192 2139
imp 508 2193
imp 702 2194
= 1316 714
imp 1982 2196
imp 702 2197
all 2198
= 1320 213
imp 521 2200
imp 719 2201
all 2202
all 2203
+ 532 470
= 2205 213
imp 1993 2206
imp 719 2207
all 2208
all 2209
all 2210
spec 743 1968 744
spec 2211 1970 2212
spec 2204 1 2213
spec 2199 1961 2214
spec 2195 0 2215
mp 702 2216 750
mp 1974 2217 2009
= 791 2014
imp 183 2219
imp 801 2220
= 597 11
imp 1029 2222
imp 790 2223
all 2224
spec 796 8 797
spec 2225 1969 2226
spec 2221 2032 2227
mp 2012 2228 2030
mp 2074 2229 2103
subst 2190 2191 2135 2218 2230
spec 193 8 318
subst 2189 643 2135 2231 2232
mp 2173 2188 2233
mp 2073 2234 2125
subst 1960 2136 1962 2172 2235
subst 1960 1962 12 2134 2236
mp 13 1958 2237
intro 2238
mp 1933 1957 2239
mp 1909 2240 318
mp 1928 1929 2241
intro 2242
mp 1910 1924 2243
gen 2244
gen 2245
mp 243 318 2246
imp 105 83
= 112 8
imp 2249 83
all 2250
imp 2251 83
imp 2252 83
= 10 111
imp 2254 83
all 2255
imp 2256 83
imp 2253 2257
spec 180 20 318
spec 2258 0 2259
+ 20 206
+ 2261 8
s 2262
+ 2263 0
= 2264 2262
imp 2265 83
all 2266
imp 2267 83
+ 8 184
+ 2269 0
spec 143 2270 318
+ 1448 130
+ 2272 96
+ 2273 0
= 2274 2262
imp 2275 83
all 2276
imp 2277 83
= 2264 2273
imp 2279 83
all 2280
imp 2281 83
+ 203 111
+ 96 2283
+ 2284 20
s 2285
+ 2286 0
+ 1035 630
+ 2288 111
= 2287 2289
imp 2290 83
all 2291
imp 2292 83
+ 2289 0
= 2294 8
imp 2295 83
all 2296
imp 2297 83
= 2287 8
imp 2299 83
all 2300
imp 2301 83
imp 2298 2302
imp 2293 2303
+ 111 204
+ 2305 96
s 2306
+ 2307 0
= 2308 20
imp 2309 83
all 2310
imp 2311 83
= 2308 8
imp 2313 83
all 2314
imp 2315 83
imp 92 2316
imp 2312 2317
all 2318
+ 97 9
+ 2320 20
s 2270
spec 109 2322 318
spec 2319 2321 2323
spec 2304 2270 2324
+ 2322 1
= 2326 2321
spec 2280 1 318
+ 2263 1
= 2329 0
+ 55 1642
= 0 2273
= 2273 0
+ 55 1256
+ 51 1089
+ 2334 2335
+ 1256 1089
= 2337 1642
+ 396 1146
+ 195 902
+ 2339 2340
+ 396 1569
= 2341 2342
+ 55 2339
+ 51 2340
+ 2344 2345
+ 55 2342
= 2346 2347
imp 2343 2348
imp 413 2349
+ 417 1156
+ 414 913
+ 2351 2352
= 2353 8
+ 55 2351
+ 51 2352
+ 2355 2356
= 2357 442
imp 2354 2358
imp 413 2359
all 2360
+ 434 1167
+ 431 1736
+ 2362 2363
= 2364 8
+ 55 2362
+ 51 2363
+ 2366 2367
= 2368 213
imp 2365 2369
imp 447 2370
all 2371
all 2372
v n7
* 54 2374
+ 2375 54
+ 464 2376
+ 451 2377
+ 2378 96
= 2379 8
+ 55 2378
+ 2381 470
= 2382 213
imp 2380 2383
imp 447 2384
all 2385
all 2386
all 2387
spec 486 1256 499
spec 2388 1089 2389
spec 2373 54 2390
spec 2361 1642 2391
spec 2350 0 2392
mp 413 2393 505
= 1147 1569
= 1150 1572
imp 2395 2396
imp 413 2397
= 1160 442
imp 1158 2399
imp 413 2400
all 2401
+ 1167 1736
= 2403 8
+ 1170 1739
= 2405 213
imp 2404 2406
imp 447 2407
all 2408
all 2409
+ 2377 96
= 2411 8
+ 55 2377
+ 2413 470
= 2414 213
imp 2412 2415
imp 447 2416
all 2417
all 2418
all 2419
spec 486 1137 499
spec 2420 892 2421
spec 2410 54 2422
spec 2402 422 2423
spec 2398 8 2424
mp 413 2425 505
= 1193 1145
= 1196 1611
imp 2427 2428
imp 510 2429
= 1204 442
imp 1202 2431
imp 510 2432
all 2433
+ 1166 1735
= 2435 8
+ 1212 1778
= 2437 213
imp 2436 2438
imp 529 2439
all 2440
all 2441
+ 2376 96
= 2443 8
+ 51 2376
+ 2445 543
= 2446 213
imp 2444 2447
imp 529 2448
all 2449
all 2450
all 2451
spec 559 421 572
spec 2452 652 2453
spec 2442 54 2454
spec 2434 421 2455
spec 2430 20 2456
mp 510 2457 578
spec 1229 96 1249
mp 413 2459 505
mp 413 2460 505
mp 1187 2458 2461
mp 1139 2426 2462
mp 2338 2394 2463
= 20 2335
= 2320 2334
+ 395 2339
= 2272 2467
+ 2467 0
= 2273 2469
imp 1029 2470
imp 2468 2471
= 2288 8
= 111 0
= 2289 11
imp 2474 2475
imp 2473 2476
all 2477
+ 202 96
+ 2479 1469
= 2480 8
+ 2480 20
= 2482 11
imp 183 2483
imp 2481 2484
all 2485
all 2486
spec 190 2320 318
spec 2487 20 2488
spec 2478 2334 2489
spec 2472 2335 2490
= 2272 0
+ 55 1022
+ 51 617
+ 2493 2494
+ 1022 617
= 2496 1256
+ 195 901
+ 396 433
+ 2498 2499
= 2500 2339
+ 55 2498
+ 51 2499
+ 2502 2503
= 2504 2344
imp 2501 2505
imp 413 2506
+ 414 912
+ 417 450
+ 2508 2509
= 2510 8
+ 55 2508
+ 51 2509
+ 2512 2513
= 2514 442
imp 2511 2515
imp 413 2516
all 2517
+ 431 926
+ 434 466
+ 2519 2520
= 2521 8
+ 55 2519
+ 51 2520
+ 2523 2524
= 2525 213
imp 2522 2526
imp 447 2527
all 2528
all 2529
+ 2375 1
+ 464 2531
+ 448 2532
+ 2533 96
= 2534 8
+ 55 2533
+ 2536 470
= 2537 213
imp 2535 2538
imp 447 2539
all 2540
all 2541
all 2542
spec 486 1022 499
spec 2543 617 2544
spec 2530 54 2545
spec 2518 1256 2546
spec 2507 0 2547
mp 413 2548 505
+ 891 416
= 2550 1137
+ 901 433
= 2552 1146
+ 905 439
= 2554 1149
imp 2553 2555
imp 510 2556
+ 912 450
= 2558 8
+ 916 456
= 2560 442
imp 2559 2561
imp 510 2562
all 2563
+ 926 466
= 2565 8
+ 929 469
= 2567 213
imp 2566 2568
imp 529 2569
all 2570
all 2571
+ 2532 96
= 2573 8
+ 51 2532
+ 2575 543
= 2576 213
imp 2574 2577
imp 529 2578
all 2579
all 2580
all 2581
spec 559 891 572
spec 2582 416 2583
spec 2572 54 2584
spec 2564 1137 2585
spec 2557 8 2586
mp 510 2587 578
+ 418 415
= 2589 421
+ 435 432
= 2591 1145
+ 955 522
= 2593 1195
imp 2592 2594
imp 702 2595
+ 452 449
= 2597 8
+ 964 532
= 2599 714
imp 2598 2600
imp 702 2601
all 2602
+ 925 465
= 2604 8
+ 974 542
= 2606 213
imp 2605 2607
imp 719 2608
all 2609
all 2610
+ 2531 96
= 2612 8
+ 51 2531
+ 2614 470
= 2615 213
imp 2613 2616
imp 719 2617
all 2618
all 2619
all 2620
spec 743 418 744
spec 2621 415 2622
spec 2611 1 2623
spec 2603 421 2624
spec 2596 20 2625
mp 702 2626 750
+ 581 580
= 2628 583
imp 510 2629
imp 413 2630
= 509 8
= 2628 442
imp 2632 2633
imp 413 2634
all 2635
= 2628 213
imp 2632 2637
imp 447 2638
all 2639
all 2640
spec 1010 54 1011
spec 2641 54 2642
spec 2636 54 2643
spec 2631 96 2644
mp 413 2645 505
mp 510 2646 578
mp 2590 2627 2647
mp 2551 2588 2648
mp 2497 2549 2649
= 9 2494
= 97 2493
+ 395 2498
= 1448 2653
+ 2653 0
= 2272 2655
imp 2189 2656
imp 2654 2657
= 1035 8
= 630 0
= 2288 11
imp 2660 2661
imp 2659 2662
all 2663
= 2479 8
+ 2479 20
= 2666 11
imp 183 2667
imp 2665 2668
all 2669
all 2670
spec 190 97 318
spec 2671 9 2672
spec 2664 2493 2673
spec 2658 2494 2674
= 1448 0
+ 51 1022
+ 402 653
+ 55 2678
+ 2677 2679
+ 1022 2678
= 2681 1022
+ 195 663
+ 2498 2683
= 2684 2498
+ 51 2498
+ 55 2683
+ 2686 2687
= 2688 2502
imp 2685 2689
imp 510 2690
+ 414 674
+ 2508 2692
= 2693 8
+ 51 2508
+ 55 2692
+ 2695 2696
= 2697 442
imp 2694 2698
imp 510 2699
all 2700
+ 448 1735
+ 431 2702
+ 2519 2703
= 2704 8
+ 51 2519
+ 55 2703
+ 2706 2707
= 2708 213
imp 2705 2709
imp 529 2710
all 2711
all 2712
+ 51 2533
+ 2714 543
= 2715 213
imp 2535 2716
imp 529 2717
all 2718
all 2719
all 2720
spec 559 1022 572
spec 2721 2678 2722
spec 2713 54 2723
spec 2701 1022 2724
spec 2691 0 2725
mp 510 2726 578
= 1362 901
+ 905 1573
= 2729 905
imp 2728 2730
imp 702 2731
+ 916 1583
= 2733 714
imp 1370 2734
imp 702 2735
all 2736
+ 926 2702
= 2738 8
+ 51 2702
+ 929 2740
= 2741 213
imp 2739 2742
imp 719 2743
all 2744
all 2745
+ 2575 470
= 2747 213
imp 2574 2748
imp 719 2749
all 2750
all 2751
all 2752
spec 743 891 744
spec 2753 653 2754
spec 2746 1 2755
spec 2737 891 2756
spec 2732 8 2757
mp 702 2758 750
= 953 435
= 1394 955
imp 2760 2761
imp 702 2762
= 1399 714
imp 963 2764
imp 702 2765
all 2766
+ 925 1735
= 2768 8
+ 51 1735
+ 974 2770
= 2771 213
imp 2769 2772
imp 719 2773
all 2774
all 2775
spec 2621 652 2622
spec 2776 1 2777
spec 2767 418 2778
spec 2763 20 2779
mp 702 2780 750
spec 991 96 1014
mp 413 2782 505
mp 702 2783 750
mp 946 2781 2784
mp 1357 2759 2785
mp 2682 2727 2786
= 0 2679
= 96 2677
+ 402 2498
= 111 2790
+ 2790 0
= 1448 2792
imp 88 2793
imp 2791 2794
= 202 8
+ 202 20
= 2797 11
imp 183 2798
imp 2796 2799
all 2800
all 2801
spec 190 96 318
spec 2802 0 2803
spec 1039 2677 2804
spec 2795 2679 2805
= 0 2790
= 2790 0
spec 6 96 318
+ 1 1022
+ 1 2498
= 2811 5
= 2498 0
+ 1 901
= 2814 5
= 901 0
+ 1 435
= 2817 5
= 435 0
+ 96 1
add0 96
law 2821
= 435 2
spec 56 96 318
refl 418
law 2825
subst 2823 417 96 2824 2826
subst 2819 2820 96 2822 2827
refl 1054
law 2829
subst 2818 418 96 2828 2830
+ 0 435
= 901 2832
refl 891
law 2834
subst 2833 195 1 851 2835
subst 2816 1054 1002 2831 2836
subst 2816 1002 96 2809 2837
refl 1050
law 2839
subst 2815 891 96 2838 2840
+ 0 901
= 2498 2842
refl 1022
law 2844
subst 2843 402 1 861 2845
subst 2813 1050 1002 2841 2846
subst 2813 1002 96 2809 2847
refl 2810
law 2849
subst 2812 1022 96 2848 2850
+ 0 2498
= 2790 2852
refl 2677
law 2854
subst 2853 51 1 1081 2855
subst 2808 2810 1002 2851 2856
subst 2808 1002 96 2809 2857
subst 2807 2677 96 2858 2855
mp 2789 2806 2859
+ 395 2683
= 0 2861
= 2861 0
+ 0 2678
+ 8 2683
= 2865 11
= 2683 0
+ 1 653
+ 1 663
= 2869 5
= 663 0
+ 1 662
= 2872 5
= 662 0
= 662 2
spec 52 96 318
refl 652
law 2877
subst 2875 414 1 2876 2878
subst 2874 701 1 845 2879
refl 847
law 2881
subst 2873 652 1 2880 2882
+ 0 662
= 663 2884
refl 653
law 2886
subst 2885 195 1 851 2887
subst 2871 847 701 2883 2888
subst 2871 701 1 845 2889
refl 2868
law 2891
subst 2870 653 1 2890 2892
+ 0 663
= 2683 2894
refl 2678
law 2896
subst 2895 402 1 861 2897
subst 2867 2868 701 2893 2898
subst 2867 701 1 845 2899
refl 2864
law 2901
subst 2866 2678 1 2900 2902
+ 0 2683
= 2861 2904
refl 2679
law 2906
subst 2905 55 0 872 2907
subst 2863 2864 2 2903 2908
subst 2863 2 0 839 2909
subst 2862 2679 0 2910 2907
mp 2788 2860 2911
subst 2676 2680 2493 2787 2912
mp 2652 2675 2913
+ 51 784
+ 51 835
+ 2915 2916
+ 784 835
= 2918 617
+ 195 433
+ 396 663
+ 2920 2921
= 2922 2499
+ 51 2920
+ 51 2921
+ 2924 2925
= 2926 2503
imp 2923 2927
imp 702 2928
+ 414 450
+ 417 674
+ 2930 2931
= 2932 8
+ 51 2930
+ 51 2931
+ 2934 2935
= 2936 714
imp 2933 2937
imp 702 2938
all 2939
+ 431 466
+ 434 2702
+ 2941 2942
= 2943 8
+ 51 2941
+ 51 2942
+ 2945 2946
= 2947 213
imp 2944 2948
imp 719 2949
all 2950
all 2951
* 1 2374
+ 2953 54
+ 464 2954
+ 448 2955
+ 2956 96
= 2957 8
+ 51 2956
+ 2959 470
= 2960 213
imp 2958 2961
imp 719 2962
all 2963
all 2964
all 2965
spec 743 784 744
spec 2966 835 2967
spec 2952 1 2968
spec 2940 617 2969
spec 2929 0 2970
mp 702 2971 750
= 664 433
= 668 439
imp 2973 2974
imp 510 2975
= 679 442
imp 676 2977
imp 510 2978
all 2979
+ 466 2702
= 2981 8
+ 55 2702
+ 685 2983
= 2984 213
imp 2982 2985
imp 529 2986
all 2987
all 2988
+ 2955 96
= 2990 8
+ 51 2955
+ 2992 543
= 2993 213
imp 2991 2994
imp 529 2995
all 2996
all 2997
all 2998
spec 559 416 572
spec 2999 653 3000
spec 2989 54 3001
spec 2980 416 3002
spec 2976 8 3003
mp 510 3004 578
= 710 432
= 713 522
imp 3006 3007
imp 702 3008
= 723 714
imp 721 3010
imp 702 3011
all 3012
+ 465 1735
= 3014 8
+ 542 2770
= 3016 213
imp 3015 3017
imp 719 3018
all 3019
all 3020
+ 2954 96
= 3022 8
+ 51 2954
+ 3024 470
= 3025 213
imp 3023 3026
imp 719 3027
all 3028
all 3029
all 3030
spec 743 415 744
spec 3031 652 3032
spec 3021 1 3033
spec 3013 415 3034
spec 3009 20 3035
mp 702 3036 750
spec 756 96 776
mp 702 3038 750
mp 413 3039 505
mp 704 3037 3040
mp 655 3005 3041
mp 2919 2972 3042
= 8 2916
= 54 2915
+ 402 2920
= 54 3046
+ 3046 0
= 791 3048
imp 183 3049
imp 3047 3050
spec 2225 2915 2226
spec 3051 2916 3052
spec 805 784 807
= 54 416
spec 811 416 817
= 54 415
spec 821 415 827
= 54 822
imp 802 3059
+ 448 0
= 8 3061
imp 88 3062
all 3063
spec 200 96 318
spec 3064 54 3065
spec 3060 54 3066
mp 819 3067 830
mp 3057 3058 3068
mp 3055 3056 3069
mp 785 3054 3070
mp 3045 3053 3071
+ 402 2921
= 0 3073
= 3073 0
+ 1 835
+ 1 2921
= 3077 5
= 2921 0
+ 20 663
= 3080 28
refl 841
law 3082
subst 3081 653 1 2890 3083
= 2921 2894
refl 835
law 3086
subst 3085 395 8 1108 3087
subst 3079 841 1098 3084 3088
subst 3079 1098 8 1100 3089
refl 3076
law 3091
subst 3078 835 8 3090 3092
+ 0 2921
= 3073 3094
refl 2916
law 3096
subst 3095 51 1 1081 3097
subst 3075 3076 1092 3093 3098
subst 3075 1092 8 1093 3099
subst 3074 2916 8 3100 3097
mp 3044 3072 3101
subst 2190 2917 2494 3043 3102
subst 2189 643 2494 3103 2232
mp 2651 2914 3104
subst 2492 2495 2334 2650 3105
mp 2466 2491 3106
+ 402 2340
= 0 3108
= 3108 0
+ 1 1089
+ 1 2340
= 3112 5
= 2340 0
+ 1 902
= 3115 5
= 902 0
+ 96 662
= 3118 97
refl 1102
law 3120
subst 3119 652 1 2880 3121
= 902 2884
refl 892
law 3124
subst 3123 396 20 1061 3125
subst 3117 1102 1057 3122 3126
subst 3117 1057 20 1059 3127
refl 1095
law 3129
subst 3116 892 20 3128 3130
+ 0 902
= 2340 3132
refl 1089
law 3134
subst 3133 402 1 861 3135
subst 3114 1095 1047 3131 3136
subst 3114 1047 20 1048 3137
refl 3111
law 3139
subst 3113 1089 20 3138 3140
+ 0 2340
= 3108 3142
refl 2335
law 3144
subst 3143 51 1 1081 3145
subst 3110 3111 1047 3141 3146
subst 3110 1047 20 1048 3147
subst 3109 2335 20 3148 3145
mp 2465 3107 3149
subst 2333 2336 2331 2464 3150
refl 2321
law 3152
subst 2332 2321 2331 3151 3153
+ 51 2678
+ 2331 3155
+ 1642 2678
= 3157 1642
+ 2342 2683
= 3159 2342
+ 51 2683
+ 2347 3161
= 3162 2347
imp 3160 3163
imp 413 3164
+ 417 1579
+ 3166 2692
= 3167 8
+ 55 3166
+ 51 2692
+ 3169 3170
= 3171 442
imp 3168 3172
imp 413 3173
all 3174
+ 434 1590
+ 3176 2703
= 3177 8
+ 55 3176
+ 51 2703
+ 3179 3180
= 3181 213
imp 3178 3182
imp 447 3183
all 3184
all 3185
+ 924 2376
+ 451 3187
+ 3188 96
= 3189 8
+ 55 3188
+ 3191 470
= 3192 213
imp 3190 3193
imp 447 3194
all 3195
all 3196
all 3197
spec 486 1642 499
spec 3198 2678 3199
spec 3186 54 3200
spec 3175 1642 3201
spec 3165 0 3202
mp 413 3203 505
= 1570 1569
= 1574 1572
imp 3205 3206
imp 413 3207
= 1584 442
imp 1581 3209
imp 413 3210
all 3211
+ 1590 2702
= 3213 8
+ 1593 2740
= 3215 213
imp 3214 3216
imp 447 3217
all 3218
all 3219
+ 3187 96
= 3221 8
+ 55 3187
+ 3223 470
= 3224 213
imp 3222 3225
imp 447 3226
all 3227
all 3228
all 3229
spec 486 422 499
spec 3230 653 3231
spec 3220 54 3232
spec 3212 422 3233
spec 3208 8 3234
mp 413 3235 505
= 1612 1611
imp 2427 3237
imp 413 3238
= 1618 442
imp 1202 3240
imp 413 3241
all 3242
+ 1624 2770
= 3244 213
imp 2436 3245
imp 447 3246
all 3247
all 3248
+ 55 2376
+ 3250 470
= 3251 213
imp 2444 3252
imp 447 3253
all 3254
all 3255
all 3256
spec 486 421 499
spec 3257 652 3258
spec 3249 54 3259
spec 3243 421 3260
spec 3239 20 3261
mp 413 3262 505
mp 1187 3263 2461
mp 1563 3236 3264
mp 3158 3204 3265
= 1 3155
= 2322 2331
+ 395 2342
= 2263 3269
+ 3269 0
= 2329 3271
imp 1644 3272
imp 3270 3273
= 2286 8
+ 2286 1
= 3276 11
imp 1644 3277
imp 3275 3278
all 3279
= 2307 8
+ 2307 20
= 3282 11
imp 183 3283
imp 3281 3284
all 3285
all 3286
spec 190 2322 318
spec 3287 1 3288
spec 3280 2331 3289
spec 3274 3155 3290
= 2263 0
+ 54 2270
+ 54 2262
= 3294 0
+ 395 419
+ 55 3296
+ 2915 3297
+ 784 3296
= 3299 1642
+ 396 436
+ 2920 3301
= 3302 2342
+ 55 3301
+ 2924 3304
= 3305 2347
imp 3303 3306
imp 510 3307
+ 417 453
+ 2930 3309
= 3310 8
+ 55 3309
+ 2934 3312
= 3313 442
imp 3311 3314
imp 510 3315
all 3316
+ 451 925
+ 434 3318
+ 2941 3319
= 3320 8
+ 55 3319
+ 2945 3322
= 3323 213
imp 3321 3324
imp 529 3325
all 3326
all 3327
+ 2959 543
= 3329 213
imp 2958 3330
imp 529 3331
all 3332
all 3333
all 3334
spec 559 784 572
spec 3335 3296 3336
spec 3328 54 3337
spec 3317 1642 3338
spec 3308 0 3339
mp 510 3340 578
= 437 1569
= 1678 1572
imp 3342 3343
imp 510 3344
= 1684 442
imp 455 3346
imp 510 3347
all 3348
+ 466 3318
= 3350 8
+ 55 3318
+ 685 3352
= 3353 213
imp 3351 3354
imp 529 3355
all 3356
all 3357
spec 2999 419 3000
spec 3358 54 3359
spec 3349 422 3360
spec 3345 8 3361
mp 510 3362 578
= 520 1145
= 524 1611
imp 3364 3365
imp 510 3366
= 534 442
imp 531 3368
imp 510 3369
all 3370
+ 465 925
= 3372 8
+ 55 925
+ 542 3374
= 3375 213
imp 3373 3376
imp 529 3377
all 3378
all 3379
+ 3024 543
= 3381 213
imp 3023 3382
imp 529 3383
all 3384
all 3385
all 3386
spec 559 415 572
spec 3387 418 3388
spec 3380 54 3389
spec 3371 421 3390
spec 3367 20 3391
mp 510 3392 578
spec 586 96 609
mp 510 3394 578
mp 413 3395 505
mp 512 3393 3396
mp 423 3363 3397
mp 3300 3341 3398
= 2270 3297
= 2262 0
= 3294 3048
imp 3401 3402
imp 3047 3403
= 2285 0
+ 54 2285
= 3406 11
imp 3405 3407
imp 790 3408
all 3409
spec 796 2270 797
spec 3410 2915 3411
spec 3404 3297 3412
mp 3045 3413 3071
+ 51 3296
+ 3415 2679
+ 3296 2678
= 3417 3296
+ 3301 2683
= 3419 3301
+ 51 3301
+ 3421 2687
= 3422 3304
imp 3420 3423
imp 510 3424
+ 3309 2692
= 3426 8
+ 51 3309
+ 3428 2696
= 3429 442
imp 3427 3430
imp 510 3431
all 3432
+ 3319 2703
= 3434 8
+ 51 3319
+ 3436 2707
= 3437 213
imp 3435 3438
imp 529 3439
all 3440
all 3441
+ 924 2531
+ 451 3443
+ 3444 96
= 3445 8
+ 51 3444
+ 3447 543
= 3448 213
imp 3446 3449
imp 529 3450
all 3451
all 3452
all 3453
spec 559 3296 572
spec 3454 2678 3455
spec 3442 54 3456
spec 3433 3296 3457
spec 3425 0 3458
mp 510 3459 578
+ 419 653
= 3461 419
+ 436 663
= 3463 436
+ 1677 1573
= 3465 1677
imp 3464 3466
imp 413 3467
+ 453 674
= 3469 8
+ 1683 1583
= 3471 442
imp 3470 3472
imp 413 3473
all 3474
+ 3318 2702
= 3476 8
+ 3352 2740
= 3478 213
imp 3477 3479
imp 447 3480
all 3481
all 3482
+ 3443 96
= 3484 8
+ 55 3443
+ 3486 470
= 3487 213
imp 3485 3488
imp 447 3489
all 3490
all 3491
all 3492
spec 486 419 499
spec 3493 653 3494
spec 3483 54 3495
spec 3475 419 3496
spec 3468 8 3497
mp 413 3498 505
+ 523 712
= 3500 523
imp 2760 3501
imp 413 3502
+ 533 722
= 3504 442
imp 963 3505
imp 413 3506
all 3507
+ 3374 2770
= 3509 213
imp 2769 3510
imp 447 3511
all 3512
all 3513
+ 55 2531
+ 3515 470
= 3516 213
imp 2613 3517
imp 447 3518
all 3519
all 3520
all 3521
spec 486 418 499
spec 3522 652 3523
spec 3514 54 3524
spec 3508 418 3525
spec 3503 20 3526
mp 413 3527 505
mp 946 3528 2784
mp 3462 3499 3529
mp 3418 3460 3530
= 2269 3415
+ 402 3301
= 2261 3533
+ 3533 0
= 2262 3535
imp 88 3536
imp 3534 3537
= 2284 8
= 2285 11
imp 183 3540
imp 3539 3541
all 3542
= 2305 8
+ 2305 20
= 3545 11
imp 183 3546
imp 3544 3547
all 3548
all 3549
spec 190 2269 318
spec 3550 0 3551
spec 3543 3415 3552
spec 3538 2679 3553
= 2261 0
+ 402 419
+ 51 3556
+ 2916 3557
+ 835 3556
= 3559 3296
+ 195 436
+ 2921 3561
= 3562 3301
+ 51 3561
+ 2925 3564
= 3565 3421
imp 3563 3566
imp 702 3567
+ 414 453
+ 2931 3569
= 3570 8
+ 51 3569
+ 2935 3572
= 3573 714
imp 3571 3574
imp 702 3575
all 3576
+ 431 3318
+ 2942 3578
= 3579 8
+ 51 3578
+ 2946 3581
= 3582 213
imp 3580 3583
imp 719 3584
all 3585
all 3586
+ 2953 1
+ 464 3588
+ 451 3589
+ 3590 96
= 3591 8
+ 51 3590
+ 3593 470
= 3594 213
imp 3592 3595
imp 719 3596
all 3597
all 3598
all 3599
spec 743 835 744
spec 3600 3556 3601
spec 3587 1 3602
spec 3577 3296 3603
spec 3568 0 3604
mp 702 3605 750
+ 653 419
= 3607 419
+ 663 436
= 3609 436
+ 667 440
= 3611 1677
imp 3610 3612
imp 413 3613
+ 674 453
= 3615 8
+ 678 457
= 3617 442
imp 3616 3618
imp 413 3619
all 3620
+ 2702 3318
= 3622 8
+ 51 3318
+ 2983 3624
= 3625 213
imp 3623 3626
imp 447 3627
all 3628
all 3629
+ 3589 96
= 3631 8
+ 55 3589
+ 3633 470
= 3634 213
imp 3632 3635
imp 447 3636
all 3637
all 3638
all 3639
spec 486 653 499
spec 3640 419 3641
spec 3630 54 3642
spec 3621 419 3643
spec 3614 8 3644
mp 413 3645 505
= 1761 435
+ 712 523
= 3648 523
imp 3647 3649
imp 510 3650
+ 722 533
= 3652 442
imp 1769 3653
imp 510 3654
all 3655
+ 1735 925
= 3657 8
+ 2770 3374
= 3659 213
imp 3658 3660
imp 529 3661
all 3662
all 3663
+ 3588 96
= 3665 8
+ 51 3588
+ 3667 543
= 3668 213
imp 3666 3669
imp 529 3670
all 3671
all 3672
all 3673
spec 559 652 572
spec 3674 418 3675
spec 3664 54 3676
spec 3656 418 3677
spec 3651 20 3678
mp 510 3679 578
spec 1795 96 1815
mp 510 3681 578
mp 702 3682 750
mp 1756 3680 3683
mp 3608 3646 3684
mp 3560 3606 3685
= 184 3557
= 20 3073
+ 3073 0
= 2261 3689
imp 625 3690
imp 3688 3691
= 2283 0
= 2284 11
imp 3693 3694
imp 182 3695
all 3696
spec 1830 184 1831
spec 3697 2916 3698
spec 3692 3557 3699
mp 3044 3700 3101
+ 2677 2335
+ 1022 1089
= 3703 3556
+ 2498 2340
= 3705 3561
+ 2686 2345
= 3707 3564
imp 3706 3708
imp 702 3709
+ 2508 2352
= 3711 8
+ 2695 2356
= 3713 714
imp 3712 3714
imp 702 3715
all 3716
+ 2519 2363
= 3718 8
+ 2706 2367
= 3720 213
imp 3719 3721
imp 719 3722
all 3723
all 3724
+ 2714 470
= 3726 213
imp 2535 3727
imp 719 3728
all 3729
all 3730
all 3731
spec 743 1022 744
spec 3732 1089 3733
spec 3725 1 3734
spec 3717 3556 3735
spec 3710 0 3736
mp 702 3737 750
= 903 436
= 907 440
imp 3739 3740
imp 702 3741
= 918 714
imp 915 3743
imp 702 3744
all 3745
+ 926 1736
= 3747 8
+ 929 1739
= 3749 213
imp 3748 3750
imp 719 3751
all 3752
all 3753
spec 2753 892 2754
spec 3754 1 3755
spec 3746 419 3756
spec 3742 8 3757
mp 702 3758 750
= 957 523
imp 2760 3760
imp 510 3761
= 966 442
imp 963 3763
imp 510 3764
all 3765
+ 974 1778
= 3767 213
imp 2769 3768
imp 529 3769
all 3770
all 3771
+ 2614 543
= 3773 213
imp 2613 3774
imp 529 3775
all 3776
all 3777
all 3778
spec 559 418 572
spec 3779 652 3780
spec 3772 54 3781
spec 3766 418 3782
spec 3762 20 3783
mp 510 3784 578
mp 946 3785 2784
mp 894 3759 3786
mp 3704 3738 3787
= 206 2792
imp 1029 3789
imp 2791 3790
= 2283 11
imp 2474 3792
imp 1034 3793
all 3794
spec 2802 20 2803
spec 3795 2677 3796
spec 3791 2335 3797
mp 2789 3798 2859
mp 2465 3799 3149
subst 625 3702 3557 3788 3800
mp 3687 3701 3801
subst 3555 3558 3415 3686 3802
mp 3532 3554 3803
mp 2788 3804 2911
subst 3401 3416 3297 3531 3805
mp 3400 3414 3806
subst 3295 3298 2331 3399 3807
spec 193 2270 318
subst 3292 3293 2331 3808 3809
mp 3268 3291 3810
= 1 2678
spec 1845 2678 1846
= 1 653
spec 1850 653 1851
= 1 652
spec 1855 652 1856
= 1 822
imp 1644 3818
spec 3064 1 3065
spec 3819 1 3820
mp 1853 3821 1859
mp 3816 3817 3822
mp 3814 3815 3823
mp 3812 3813 3824
mp 3267 3811 3825
subst 2330 3156 2331 3266 3826
subst 2330 2331 2321 3154 3827
mp 2327 2328 3828
intro 3829
mp 2282 2325 3830
+ 2272 0
= 3832 2261
imp 3833 83
all 3834
imp 3835 83
+ 2288 0
= 3837 2284
imp 3838 83
all 3839
imp 3840 83
+ 2284 8
= 2294 3842
imp 3843 83
all 3844
imp 3845 83
imp 2252 3846
imp 3841 3847
+ 2480 0
= 3849 2305
imp 3850 83
all 3851
imp 3852 83
+ 2482 0
+ 2305 8
= 3854 3855
imp 3856 83
all 3857
imp 3858 83
imp 92 3859
imp 3853 3860
all 3861
+ 2374 111
s 203
+ 3863 3864
+ 3865 0
= 3866 96
imp 3867 83
all 3868
imp 3869 83
+ 3865 20
+ 3871 0
= 3872 119
imp 3873 83
all 3874
imp 3875 83
imp 92 3876
imp 3870 3877
all 3878
all 3879
spec 128 2320 318
spec 3880 2269 3881
spec 3862 20 3882
spec 3848 0 3883
+ 1448 0
= 3885 20
imp 3886 83
all 3887
imp 3888 83
+ 1035 0
= 3890 96
imp 3891 83
all 3892
imp 3893 83
= 3837 119
imp 3895 83
all 3896
imp 3897 83
imp 1941 3898
imp 3894 3899
+ 2479 0
= 3901 111
imp 3902 83
all 3903
imp 3904 83
+ 2666 0
= 3906 1448
imp 3907 83
all 3908
imp 3909 83
imp 92 3910
imp 3905 3911
all 3912
+ 3863 0
= 3914 96
imp 3915 83
all 3916
imp 3917 83
+ 3863 20
+ 3919 0
= 3920 119
imp 3921 83
all 3922
imp 3923 83
imp 92 3924
imp 3918 3925
all 3926
all 3927
spec 128 97 318
spec 3928 8 3929
spec 3913 9 3930
spec 3900 184 3931
= 3890 8
imp 3933 83
all 3934
imp 3935 83
imp 2676 3936
spec 94 97 318
spec 3937 8 3938
mp 102 3939 318
mp 3889 3932 3940
mp 247 3941 318
mp 3836 3884 3942
mp 105 3943 318
mp 2278 3831 3944
mp 2268 2271 3945
intro 3946
mp 2248 2260 3947
intro 3948
intro 3949
gen 3950
gen 3951
gen 3952
gen 3953
mp 257 318 3954
= 11 96
imp 3956 83
all 3957
imp 3958 83
imp 3959 183
imp 105 3960
spec 173 8 318
spec 3961 0 3962
imp 178 83
spec 226 0 318
spec 225 8 3965
+ 119 20
s 3967
+ 3968 0
= 3969 3967
imp 3970 83
all 3971
imp 3972 83
spec 143 29 318
+ 184 9
+ 3975 0
= 3976 3967
imp 3977 83
all 3978
imp 3979 83
= 3969 3975
imp 3981 83
all 3982
imp 3983 83
+ 117 96
s 3985
+ 3986 0
+ 206 130
= 3987 3988
imp 3989 83
all 3990
imp 3991 83
+ 3988 0
= 3993 8
imp 3994 83
all 3995
imp 3996 83
= 3987 8
imp 3998 83
all 3999
imp 4000 83
imp 3997 4001
imp 3992 4002
+ 371 111
s 4004
+ 4005 0
= 4006 20
imp 4007 83
all 4008
imp 4009 83
= 4006 8
imp 4011 83
all 4012
imp 4013 83
imp 92 4014
imp 4010 4015
all 4016
+ 21 147
s 29
spec 109 4019 318
spec 4017 4018 4020
spec 4003 29 4021
+ 4019 1
= 4023 4018
spec 3982 1 318
+ 3968 1
= 4026 0
= 0 3975
= 3975 0
+ 408 405
+ 407 404
= 4031 398
+ 419 416
= 4033 422
+ 425 424
= 4035 427
imp 4034 4036
imp 510 4037
+ 436 433
= 4039 8
+ 440 439
= 4041 442
imp 4040 4042
imp 510 4043
all 4044
+ 453 450
= 4046 8
+ 457 456
= 4048 213
imp 4047 4049
imp 529 4050
all 4051
all 4052
+ 3318 96
= 4054 8
+ 3624 543
= 4056 213
imp 4055 4057
imp 529 4058
all 4059
all 4060
all 4061
spec 559 407 572
spec 4062 404 4063
spec 4053 54 4064
spec 4045 398 4065
spec 4038 0 4066
mp 510 4067 578
+ 406 403
= 4069 397
+ 514 513
= 4071 516
imp 2590 4072
imp 413 4073
= 2591 8
+ 523 522
= 4076 442
imp 4075 4077
imp 413 4078
all 4079
+ 533 532
= 4081 213
imp 2598 4082
imp 447 4083
all 4084
all 4085
+ 3374 470
= 4087 213
imp 973 4088
imp 447 4089
all 4090
all 4091
all 4092
spec 486 406 499
spec 4093 403 4094
spec 4086 54 4095
spec 4080 397 4096
spec 4074 8 4097
mp 413 4098 505
spec 2631 20 2644
mp 413 4100 505
mp 510 4101 578
mp 4070 4099 4102
mp 4032 4068 4103
= 184 3556
+ 3556 0
= 3975 4106
imp 642 4107
imp 4105 4108
= 3988 11
imp 2189 4110
imp 207 4111
all 4112
= 2283 8
+ 2283 20
= 4115 11
imp 183 4116
imp 4114 4117
all 4118
all 4119
spec 190 21 318
spec 4120 147 4121
spec 4113 408 4122
spec 4109 405 4123
mp 615 4124 1126
mp 616 4125 882
subst 4029 4030 399 4104 4126
refl 4018
law 4128
subst 4028 4018 399 4127 4129
= 4019 399
= 3968 1642
= 4026 1645
imp 1644 4133
imp 4132 4134
= 3986 8
+ 3986 1
= 4137 11
imp 1644 4138
imp 4136 4139
all 4140
= 4005 8
+ 4005 20
= 4143 11
imp 183 4144
imp 4142 4145
all 4146
all 4147
spec 190 4019 318
spec 4148 1 4149
spec 4141 399 4150
spec 4135 1558 4151
= 3968 0
+ 54 29
+ 54 3967
= 4155 0
= 29 1670
= 3967 0
= 4155 786
imp 4158 4159
imp 785 4160
= 3985 0
+ 54 3985
= 4163 11
imp 4162 4164
imp 790 4165
all 4166
spec 796 29 797
spec 4167 645 4168
spec 4161 1670 4169
mp 783 4170 833
+ 1283 887
+ 1289 896
= 4173 1672
imp 894 4174
imp 413 4175
+ 1296 906
= 4177 442
imp 904 4178
imp 413 4179
all 4180
+ 1304 917
= 4182 213
imp 915 4183
imp 447 4184
all 4185
all 4186
+ 55 926
+ 4188 470
= 4189 213
imp 928 4190
imp 447 4191
all 4192
all 4193
all 4194
spec 486 884 499
spec 4195 886 4196
spec 4187 54 4197
spec 4181 407 4198
spec 4176 0 4199
mp 413 4200 505
mp 890 4201 1018
+ 395 891
= 119 4203
+ 4203 0
= 3967 4205
imp 183 4206
imp 4204 4207
= 117 8
= 3985 11
imp 1029 4210
imp 4209 4211
all 4212
= 371 8
+ 371 20
= 4215 11
imp 183 4216
imp 4214 4217
all 4218
all 4219
spec 190 28 318
spec 4220 8 4221
spec 4213 1283 4222
spec 4208 887 4223
mp 1338 4224 1432
mp 1020 4225 1124
subst 4158 4172 1670 4202 4226
mp 4157 4171 4227
subst 4156 1671 399 1695 4228
spec 193 29 318
subst 4153 4154 399 4229 4230
mp 4131 4152 4231
mp 1640 4232 1862
subst 4027 1559 399 1639 4233
subst 4027 399 4018 4130 4234
mp 4024 4025 4235
intro 4236
mp 3984 4022 4237
= 325 117
imp 4239 83
all 4240
imp 4241 83
+ 117 8
= 3993 4243
imp 4244 83
all 4245
imp 4246 83
imp 166 4247
imp 4242 4248
+ 2283 0
= 4250 371
imp 4251 83
all 4252
imp 4253 83
+ 4115 0
+ 371 8
= 4255 4256
imp 4257 83
all 4258
imp 4259 83
imp 92 4260
imp 4254 4261
all 4262
+ 204 0
= 4264 96
imp 4265 83
all 4266
imp 4267 83
+ 204 20
+ 4269 0
= 4270 119
imp 4271 83
all 4272
imp 4273 83
imp 92 4274
imp 4268 4275
all 4276
all 4277
spec 128 21 318
spec 4278 28 4279
spec 4263 147 4280
spec 4249 8 4281
imp 619 329
spec 94 21 318
spec 4283 28 4284
mp 258 4285 318
mp 1503 4282 4286
mp 178 4287 318
mp 3980 4238 4288
mp 3973 3974 4289
intro 4290
mp 3964 3966 4291
mp 92 3963 4292
imp 1941 83
imp 4294 3959
spec 226 8 318
spec 4295 0 4296
+ 184 8
s 4298
+ 4299 0
= 4300 4298
imp 4301 83
all 4302
imp 4303 83
spec 143 22 318
+ 119 130
+ 4306 0
= 4307 4298
imp 4308 83
all 4309
imp 4310 83
= 4300 4306
imp 4312 83
all 4313
imp 4314 83
+ 206 20
s 4316
+ 4317 0
+ 117 630
= 4318 4319
imp 4320 83
all 4321
imp 4322 83
+ 4319 0
= 4324 8
imp 4325 83
all 4326
imp 4327 83
= 4318 8
imp 4329 83
all 4330
imp 4331 83
imp 4328 4332
imp 4323 4333
+ 2283 96
s 4335
+ 4336 0
= 4337 20
imp 4338 83
all 4339
imp 4340 83
= 4337 8
imp 4342 83
all 4343
imp 4344 83
imp 92 4345
imp 4341 4346
all 4347
+ 28 9
s 22
spec 109 4350 318
spec 4348 4349 4351
spec 4334 22 4352
+ 4350 1
= 4354 4349
spec 4313 1 318
+ 4299 1
= 4357 0
= 0 4306
= 4306 0
+ 395 403
+ 51 4361
+ 1283 4362
+ 884 4361
= 4364 398
+ 396 415
+ 891 4366
= 4367 422
+ 51 4366
+ 1289 4369
= 4370 427
imp 4368 4371
imp 413 4372
+ 417 432
+ 901 4374
= 4375 8
+ 51 4374
+ 1296 4377
= 4378 442
imp 4376 4379
imp 413 4380
all 4381
+ 434 449
+ 912 4383
= 4384 8
+ 51 4383
+ 1304 4386
= 4387 213
imp 4385 4388
imp 447 4389
all 4390
all 4391
spec 4195 4361 4196
spec 4392 54 4393
spec 4382 398 4394
spec 4373 0 4395
mp 413 4396 505
+ 55 415
+ 947 4398
= 4399 516
imp 2590 4400
imp 510 4401
+ 55 432
+ 955 4403
= 4404 442
imp 4075 4405
imp 510 4406
all 4407
+ 55 449
+ 964 4409
= 4410 213
imp 2598 4411
imp 529 4412
all 4413
all 4414
spec 981 403 982
spec 4415 54 4416
spec 4408 397 4417
spec 4402 8 4418
mp 510 4419 578
mp 4070 4420 4102
mp 4365 4397 4421
= 9 4362
= 4306 4205
imp 2189 4424
imp 4204 4425
= 4319 11
imp 2660 4427
imp 4209 4428
all 4429
spec 4220 9 4221
spec 4430 1283 4431
spec 4426 4362 4432
mp 1338 4433 1432
+ 645 887
+ 404 886
= 4436 4361
+ 416 892
= 4438 4366
+ 656 896
= 4440 4369
imp 4439 4441
imp 702 4442
+ 433 902
= 4444 8
+ 666 906
= 4446 714
imp 4445 4447
imp 702 4448
all 4449
+ 450 913
= 4451 8
+ 677 917
= 4453 213
imp 4452 4454
imp 719 4455
all 4456
all 4457
+ 685 470
= 4459 213
imp 468 4460
imp 719 4461
all 4462
all 4463
all 4464
spec 743 404 744
spec 4465 886 4466
spec 4458 1 4467
spec 4450 4361 4468
spec 4443 0 4469
mp 702 4470 750
+ 513 948
= 4472 4398
imp 704 4473
imp 510 4474
+ 522 956
= 4476 442
imp 711 4477
imp 510 4478
all 4479
+ 532 965
= 4481 213
imp 721 4482
imp 529 4483
all 4484
all 4485
spec 550 646 573
spec 4486 54 4487
spec 4480 403 4488
spec 4475 8 4489
mp 510 4490 578
mp 700 4491 779
mp 4437 4471 4492
= 791 786
imp 183 4494
imp 785 4495
spec 2225 645 2226
spec 4496 887 4497
mp 783 4498 833
mp 1020 4499 1124
subst 2190 4435 4362 4493 4500
subst 2189 643 4362 4501 2232
mp 4423 4434 4502
subst 4360 4363 399 4422 4503
refl 4349
law 4505
subst 4359 4349 399 4504 4506
= 4350 399
= 4299 1642
= 4357 1645
imp 1644 4510
imp 4509 4511
= 4317 8
+ 4317 1
= 4514 11
imp 1644 4515
imp 4513 4516
all 4517
= 4336 8
+ 4336 20
= 4520 11
imp 183 4521
imp 4519 4522
all 4523
all 4524
spec 190 4350 318
spec 4525 1 4526
spec 4518 399 4527
spec 4512 1558 4528
= 4299 0
+ 54 22
+ 54 4298
= 4532 0
= 22 1670
= 4298 0
= 4532 786
imp 4535 4536
imp 785 4537
= 4316 0
+ 54 4316
= 4540 11
imp 4539 4541
imp 790 4542
all 4543
spec 796 22 797
spec 4544 645 4545
spec 4538 1670 4546
mp 783 4547 833
+ 408 648
+ 407 647
= 4550 407
+ 425 657
= 4552 1672
imp 3462 4553
imp 510 4554
= 3463 8
+ 440 667
= 4557 442
imp 4556 4558
imp 510 4559
all 4560
+ 457 678
= 4562 213
imp 3470 4563
imp 529 4564
all 4565
all 4566
spec 4062 647 4063
spec 4567 54 4568
spec 4561 407 4569
spec 4555 0 4570
mp 510 4571 578
+ 514 705
= 4573 514
imp 946 4574
imp 413 4575
= 3500 442
imp 954 4577
imp 413 4578
all 4579
= 3504 213
imp 963 4581
imp 447 4582
all 4583
all 4584
spec 4093 646 4094
spec 4585 54 4586
spec 4580 406 4587
spec 4576 8 4588
mp 413 4589 505
mp 944 4590 1017
mp 4551 4572 4591
= 4298 4106
imp 88 4593
imp 4105 4594
= 4316 11
imp 183 4596
imp 207 4597
all 4598
spec 4120 0 4121
spec 4599 408 4600
spec 4595 648 4601
mp 615 4602 1126
mp 782 4603 878
subst 4535 4549 1670 4592 4604
mp 4534 4548 4605
subst 4533 1671 399 1695 4606
spec 193 22 318
subst 4530 4531 399 4607 4608
mp 4508 4529 4609
mp 1640 4610 1862
subst 4358 1559 399 1639 4611
subst 4358 399 4349 4507 4612
mp 4355 4356 4613
intro 4614
mp 4315 4353 4615
+ 119 0
= 4617 184
imp 4618 83
all 4619
imp 4620 83
= 118 206
imp 4622 83
all 4623
imp 4624 83
+ 206 8
= 4324 4626
imp 4627 83
all 4628
imp 4629 83
imp 1941 4630
imp 4625 4631
+ 371 0
= 4633 2283
imp 4634 83
all 4635
imp 4636 83
+ 4215 0
+ 2283 8
= 4638 4639
imp 4640 83
all 4641
imp 4642 83
imp 92 4643
imp 4637 4644
all 4645
+ 202 111
+ 4647 0
= 4648 96
imp 4649 83
all 4650
imp 4651 83
+ 4647 20
+ 4653 0
= 4654 119
imp 4655 83
all 4656
imp 4657 83
imp 92 4658
imp 4652 4659
all 4660
all 4661
spec 128 28 318
spec 4662 21 4663
spec 4646 9 4664
spec 4632 0 4665
= 118 8
imp 4667 83
all 4668
imp 4669 83
imp 1339 4670
spec 94 28 318
spec 4671 21 4672
= 0 184
refl 21
law 4675
subst 4674 21 28 318 4676
mp 238 4673 4677
mp 4621 4666 4678
mp 166 4679 318
mp 4311 4616 4680
mp 4304 4305 4681
intro 4682
mp 224 4297 4683
mp 158 4293 4684
intro 4685
gen 4686
gen 4687
gen 4688
mp 262 318 4689
s 1959
+ 4691 0
= 4692 1959
imp 4693 83
all 4694
imp 4695 83
spec 143 10 318
+ 9 130
+ 4698 0
= 4699 1959
imp 4700 83
all 4701
imp 4702 83
= 4692 4698
imp 4704 83
all 4705
imp 4706 83
s 632
+ 4708 0
+ 130 630
= 4709 4710
imp 4711 83
all 4712
imp 4713 83
+ 4710 0
= 4715 8
imp 4716 83
all 4717
imp 4718 83
= 4709 8
imp 4720 83
all 4721
imp 4722 83
imp 4719 4723
imp 4714 4724
+ 1469 96
s 4726
+ 4727 0
= 4728 20
imp 4729 83
all 4730
imp 4731 83
= 4728 8
imp 4733 83
all 4734
imp 4735 83
imp 92 4736
imp 4732 4737
all 4738
+ 147 9
s 10
spec 109 4741 318
spec 4739 4740 4742
spec 4725 10 4743
+ 4741 1
= 4745 4740
spec 4705 1 318
+ 4691 1
= 4748 0
s 54
+ 395 4750
+ 55 4751
= 0 4698
= 4698 0
+ 55 1968
+ 4755 2135
+ 1968 1961
= 4757 4751
+ 403 397
+ 396 4750
= 4759 4760
+ 55 403
+ 4762 2139
+ 55 4760
= 4763 4764
imp 4761 4765
imp 413 4766
+ 415 421
= 4768 8
+ 4398 1188
= 4770 442
imp 4769 4771
imp 413 4772
all 4773
+ 432 1145
= 4775 8
+ 4403 1195
= 4777 213
imp 4776 4778
imp 447 4779
all 4780
all 4781
+ 4409 470
= 4783 213
imp 1993 4784
imp 447 4785
all 4786
all 4787
all 4788
spec 486 1968 499
spec 4789 1961 4790
spec 4782 54 4791
spec 4774 4751 4792
spec 4767 0 4793
mp 413 4794 505
+ 54 54
= 4796 4750
+ 580 583
+ 55 4750
= 4798 4799
imp 4797 4800
imp 510 4801
= 4796 8
= 4798 442
imp 4803 4804
imp 510 4805
all 4806
= 4798 213
imp 4803 4808
imp 529 4809
all 4810
all 4811
spec 605 54 606
spec 4812 54 4813
spec 4807 4750 4814
spec 4802 8 4815
mp 510 4816 578
= 4796 0
s 412
= 4819 147
refl 4819
law 4821
subst 4820 412 54 505 4822
addS 54 1
law 4824
subst 4818 4819 4750 4823 4825
mp 4797 4817 4826
mp 4758 4795 4827
= 147 4755
= 9 4361
+ 4361 0
= 4698 4831
imp 2189 4832
imp 4830 4833
= 4710 11
imp 2660 4835
imp 624 4836
all 4837
spec 637 9 638
spec 4838 4755 4839
spec 4834 2135 4840
+ 1969 2034
+ 1968 2033
= 4843 1968
+ 1975 2039
= 4845 4762
imp 700 4846
imp 510 4847
= 703 8
= 4472 442
imp 4849 4850
imp 510 4851
all 4852
= 4476 213
imp 711 4854
imp 529 4855
all 4856
all 4857
spec 2000 2033 2001
spec 4858 54 4859
spec 4853 1968 4860
spec 4848 0 4861
mp 510 4862 578
spec 756 8 776
mp 702 4864 750
mp 413 4865 505
mp 4844 4863 4866
= 643 2014
imp 88 4868
imp 801 4869
spec 795 1969 798
spec 4870 2034 4871
mp 2012 4872 2030
mp 2073 4873 2125
subst 644 4842 4755 4867 4874
subst 642 192 4755 4875 881
mp 4829 4841 4876
mp 2173 4877 2233
subst 4754 4756 4752 4828 4878
refl 4740
law 4880
subst 4753 4740 4752 4879 4881
+ 51 2033
+ 4752 4883
+ 4751 2033
= 4885 4751
+ 4760 646
= 4887 4760
+ 51 646
+ 4764 4889
= 4890 4764
imp 4888 4891
imp 413 4892
+ 417 4750
+ 4894 652
= 4895 8
+ 55 4894
+ 4897 705
= 4898 442
imp 4896 4899
imp 413 4900
all 4901
+ 434 4750
+ 4903 662
= 4904 8
+ 55 4903
+ 4906 712
= 4907 213
imp 4905 4908
imp 447 4909
all 4910
all 4911
+ 451 4750
+ 4913 96
= 4914 8
+ 55 4913
+ 4916 470
= 4917 213
imp 4915 4918
imp 447 4919
all 4920
all 4921
all 4922
spec 486 4751 499
spec 4923 2033 4924
spec 4912 54 4925
spec 4902 4751 4926
spec 4893 0 4927
mp 413 4928 505
+ 4750 1
= 4930 4750
+ 4799 752
= 4932 4799
imp 4931 4933
imp 413 4934
= 4930 8
= 4932 442
imp 4936 4937
imp 413 4938
all 4939
= 4932 213
imp 4936 4941
imp 447 4942
all 4943
all 4944
+ 4750 96
= 4946 8
+ 4799 470
= 4948 213
imp 4947 4949
imp 447 4950
all 4951
all 4952
all 4953
spec 486 4750 499
spec 4954 1 4955
spec 4945 54 4956
spec 4940 4750 4957
spec 4935 8 4958
mp 413 4959 505
spec 3 4750 318
mp 4931 4960 4961
mp 4886 4929 4962
= 1 4883
= 4741 4752
+ 395 4760
= 4691 4966
+ 4966 0
= 4748 4968
imp 1644 4969
imp 4967 4970
= 4708 8
+ 4708 1
= 4973 11
imp 1644 4974
imp 4972 4975
all 4976
= 4727 8
+ 4727 20
= 4979 11
imp 183 4980
imp 4978 4981
all 4982
all 4983
spec 190 4741 318
spec 4984 1 4985
spec 4977 4752 4986
spec 4971 4883 4987
= 4691 0
+ 54 10
+ 54 1959
= 4991 0
+ 1969 1962
+ 1975 1978
= 4994 4764
imp 4761 4995
imp 510 4996
+ 513 516
= 4998 442
imp 4769 4999
imp 510 5000
all 5001
+ 522 1611
= 5003 213
imp 4776 5004
imp 529 5005
all 5006
all 5007
spec 2000 1961 2001
spec 5008 54 5009
spec 5002 4751 5010
spec 4997 0 5011
mp 510 5012 578
mp 4758 5013 4827
= 10 1962
= 4991 2014
imp 1960 5016
imp 801 5017
= 632 0
+ 54 632
= 5020 11
imp 5019 5021
imp 790 5022
all 5023
spec 796 10 797
spec 5024 1969 5025
spec 5018 1962 5026
mp 2012 5027 2030
mp 5015 5028 2236
subst 4992 4993 4752 5014 5029
spec 193 10 318
subst 4989 4990 4752 5030 5031
mp 4965 4988 5032
= 1 2033
spec 1845 2033 1846
spec 1850 1 1851
mp 1853 5036 1859
mp 5034 5035 5037
mp 4964 5033 5038
subst 4749 4884 4752 4963 5039
subst 4749 4752 4740 4882 5040
mp 4746 4747 5041
intro 5042
mp 4707 4744 5043
= 131 630
imp 5045 83
all 5046
imp 5047 83
+ 630 8
= 4715 5049
imp 5050 83
all 5051
imp 5052 83
imp 1941 5053
imp 5048 5054
= 1455 1469
imp 5056 83
all 5057
imp 5058 83
+ 1469 8
= 1460 5060
imp 5061 83
all 5062
imp 5063 83
imp 92 5064
imp 5059 5065
all 5066
spec 1484 9 1485
spec 5067 9 5068
spec 5055 0 5069
mp 266 5070 318
mp 166 5071 318
mp 4703 5044 5072
mp 4696 4697 5073
intro 5074
mp 224 4297 5075
intro 5076
gen 5077
gen 5078
mp 269 318 5079
spec 173 0 318
spec 172 8 5081
mp 158 5082 5076
+ 8 20
s 5084
+ 5085 0
= 5086 5084
imp 5087 83
all 5088
imp 5089 83
spec 143 16 318
+ 20 9
+ 5092 0
= 5093 5084
imp 5094 83
all 5095
imp 5096 83
= 5086 5092
imp 5098 83
all 5099
imp 5100 83
+ 20 96
s 5102
+ 5103 0
+ 96 130
= 5104 5105
imp 5106 83
all 5107
imp 5108 83
+ 5105 0
= 5110 8
imp 5111 83
all 5112
imp 5113 83
= 5104 8
imp 5115 83
all 5116
imp 5117 83
imp 5114 5118
imp 5109 5119
+ 96 111
s 5121
+ 5122 0
= 5123 20
imp 5124 83
all 5125
imp 5126 83
= 5123 8
imp 5128 83
all 5129
imp 5130 83
imp 92 5131
imp 5127 5132
all 5133
+ 8 147
s 16
spec 109 5136 318
spec 5134 5135 5137
spec 5120 16 5138
+ 5136 1
= 5140 5135
spec 5099 1 318
+ 5085 1
= 5143 0
= 0 5092
= 5092 0
+ 2032 4755
+ 1970 1968
= 5148 1961
+ 2038 4762
= 5150 1978
imp 4070 5151
imp 510 5152
= 2589 8
= 4399 442
imp 5154 5155
imp 510 5156
all 5157
= 4404 213
imp 4075 5159
imp 529 5160
all 5161
all 5162
spec 2062 1968 2063
spec 5163 54 5164
spec 5158 1961 5165
spec 5153 0 5166
mp 510 5167 578
spec 2631 8 2644
mp 413 5169 505
mp 510 5170 578
mp 5149 5168 5171
= 5092 2076
imp 642 5173
imp 2075 5174
= 5105 11
imp 2189 5176
imp 182 5177
all 5178
spec 1830 147 1831
spec 5179 2032 5180
spec 5175 4755 5181
mp 2074 5182 2103
mp 4829 5183 4876
subst 5146 5147 1962 5172 5184
refl 5135
law 5186
subst 5145 5135 1962 5185 5187
+ 1962 4883
+ 1978 4889
= 5190 1978
imp 1185 5191
imp 413 5192
= 1607 442
imp 2144 5194
imp 413 5195
all 5196
= 1612 213
imp 1194 5198
imp 447 5199
all 5200
all 5201
+ 1617 470
= 5203 213
imp 2155 5204
imp 447 5205
all 5206
all 5207
all 5208
spec 486 1961 499
spec 5209 2033 5210
spec 5202 54 5211
spec 5197 1961 5212
spec 5193 0 5213
mp 413 5214 505
mp 2138 5215 2171
= 5136 1962
= 5085 398
+ 398 0
= 5143 5219
imp 1644 5220
imp 5218 5221
= 5103 8
+ 5103 1
= 5224 11
imp 1644 5225
imp 5223 5226
all 5227
= 5122 8
+ 5122 20
= 5230 11
imp 183 5231
imp 5229 5232
all 5233
all 5234
spec 190 5136 318
spec 5235 1 5236
spec 5228 1962 5237
spec 5222 4883 5238
= 5085 0
+ 54 16
+ 54 5084
= 5242 0
= 16 1971
= 5084 0
= 5242 2014
imp 5245 5246
imp 801 5247
= 5102 0
+ 54 5102
= 5250 11
imp 5249 5251
imp 790 5252
all 5253
spec 796 16 797
spec 5254 1969 5255
spec 5248 1971 5256
mp 2012 5257 2030
+ 2034 2032
+ 2033 1970
= 5260 1970
+ 2039 2038
= 5262 1976
imp 1754 5263
imp 413 5264
= 1755 8
= 1757 442
imp 5266 5267
imp 413 5268
all 5269
= 1763 213
imp 1762 5271
imp 447 5272
all 5273
all 5274
+ 673 96
= 5276 8
+ 965 470
= 5278 213
imp 5277 5279
imp 447 5280
all 5281
all 5282
all 5283
spec 486 2033 499
spec 5284 1970 5285
spec 5275 54 5286
spec 5270 1970 5287
spec 5265 0 5288
mp 413 5289 505
spec 1795 8 1815
mp 510 5291 578
mp 702 5292 750
mp 5261 5290 5293
= 8 886
+ 886 0
= 5084 5296
imp 183 5297
imp 5295 5298
= 5102 11
imp 1029 5300
imp 40 5301
all 5302
spec 190 0 318
spec 189 8 5304
spec 5303 2034 5305
spec 5299 2032 5306
mp 2073 5307 2125
mp 2074 5308 2103
subst 5245 5259 1971 5294 5309
mp 5244 5258 5310
subst 5243 1972 1962 2010 5311
spec 193 16 318
subst 5240 5241 1962 5312 5313
mp 5217 5239 5314
mp 4964 5315 5038
subst 5144 5189 1962 5216 5316
subst 5144 1962 5135 5188 5317
mp 5141 5142 5318
intro 5319
mp 5101 5139 5320
= 5110 21
imp 5322 83
all 5323
imp 5324 83
imp 166 5325
imp 101 5326
+ 203 0
= 5328 96
imp 5329 83
all 5330
imp 5331 83
= 3890 119
imp 5333 83
all 5334
imp 5335 83
imp 92 5336
imp 5332 5337
all 5338
all 5339
spec 128 8 318
spec 5340 0 5341
spec 126 147 5342
spec 5327 8 5343
mp 92 5344 318
mp 178 5345 318
mp 5097 5321 5346
mp 5090 5091 5347
intro 5348
mp 3964 3966 5349
mp 92 5083 5350
intro 5351
intro 5352
gen 5353
gen 5354
mp 274 318 5355
imp 135 83
= 10 630
imp 5358 83
all 5359
imp 5360 83
imp 4294 5361
spec 180 9 318
spec 5362 147 5363
s 5092
+ 5365 0
= 5366 5092
imp 5367 83
all 5368
imp 5369 83
spec 143 5135 318
= 4699 5092
imp 5372 83
all 5373
imp 5374 83
= 5366 4698
imp 5376 83
all 5377
imp 5378 83
s 5105
+ 5380 0
= 5381 4710
imp 5382 83
all 5383
imp 5384 83
= 5381 8
imp 5386 83
all 5387
imp 5388 83
imp 4719 5389
imp 5385 5390
+ 111 630
s 5392
+ 5393 0
= 5394 20
imp 5395 83
all 5396
imp 5397 83
= 5394 8
imp 5399 83
all 5400
imp 5401 83
imp 92 5402
imp 5398 5403
all 5404
s 5135
spec 109 5406 318
spec 5405 4740 5407
spec 5391 5135 5408
+ 5406 1
= 5410 4740
spec 5377 1 318
+ 5365 1
= 5413 0
= 5406 4752
= 5365 4966
= 5413 4968
imp 1644 5417
imp 5416 5418
= 5380 8
+ 5380 1
= 5421 11
imp 1644 5422
imp 5420 5423
all 5424
= 5393 8
+ 5393 20
= 5427 11
imp 183 5428
imp 5426 5429
all 5430
all 5431
spec 190 5406 318
spec 5432 1 5433
spec 5425 4752 5434
spec 5419 4883 5435
= 5365 0
+ 54 5135
+ 54 5092
= 5439 0
= 5135 1962
= 5439 2014
imp 5146 5442
imp 801 5443
= 5105 0
+ 54 5105
= 5446 11
imp 5445 5447
imp 790 5448
all 5449
spec 796 5135 797
spec 5450 1969 5451
spec 5444 1962 5452
mp 2012 5453 2030
mp 5441 5454 5185
subst 5440 4993 4752 5014 5455
spec 193 5135 318
subst 5437 5438 4752 5456 5457
mp 5415 5436 5458
mp 4964 5459 5038
subst 5414 4884 4752 4963 5460
subst 5414 4752 4740 4882 5461
mp 5411 5412 5462
intro 5463
mp 5379 5409 5464
= 4715 119
imp 5466 83
all 5467
imp 5468 83
imp 1941 5469
imp 1872 5470
spec 1889 9 1890
spec 5471 147 5472
mp 178 5473 318
mp 135 5474 318
mp 5375 5465 5475
mp 5370 5371 5476
intro 5477
mp 5357 5364 5478
intro 5479
gen 5480
gen 5481
mp 283 318 5482
imp 224 266
spec 180 147 318
spec 5484 0 5485
spec 143 0 318
= 131 130
imp 5488 83
all 5489
imp 5490 83
imp 166 166
imp 5491 5492
= 1455 20
imp 5494 83
all 5495
imp 5496 83
imp 92 1941
imp 5497 5498
all 5499
spec 109 147 318
spec 5500 147 5501
spec 5493 0 5502
+ 147 1
= 5504 147
spec 285 1 318
+ 9 1
= 5507 0
= 0 9
spec 586 0 609
mp 510 5510 578
mp 413 5511 505
= 0 581
= 54 580
+ 1968 0
= 643 5515
imp 88 5516
imp 2026 5517
spec 795 580 798
spec 5518 581 5519
spec 805 54 807
mp 819 5521 830
mp 5514 5520 5522
= 0 1970
= 1970 0
= 1970 2
refl 581
law 5527
subst 5526 55 0 872 5528
subst 5525 2 0 839 5529
subst 5524 581 0 5530 5528
mp 5513 5523 5531
subst 644 582 583 5512 5532
subst 642 192 583 5533 881
refl 147
law 5535
subst 5509 147 583 5534 5536
spec 1229 0 1249
mp 413 5538 505
mp 413 5539 505
= 1 752
= 147 583
= 9 1961
+ 1961 0
= 5507 5544
imp 1644 5545
imp 5543 5546
+ 130 1
= 5548 11
imp 1644 5549
imp 624 5550
all 5551
spec 637 1 638
spec 5552 583 5553
spec 5547 752 5554
mp 5542 5555 5534
spec 1845 1 1846
mp 1853 5557 1859
mp 5541 5556 5558
subst 5508 1226 583 5540 5559
subst 5508 583 147 5537 5560
mp 5505 5506 5561
intro 5562
mp 287 5503 5563
mp 142 5564 318
mp 142 5487 5565
intro 5566
mp 143 5486 5567
gen 5568
mp 288 5483 5569
intro 5570
mp 291 5356 5571
intro 5572
mp 294 5080 5573
intro 5574
mp 297 4690 5575
intro 5576
mp 300 3955 5577
intro 5578
mp 303 2247 5579
intro 5580
mp 306 1903 5581
intro 5582
mp 309 1499 5583
intro 5584
intro 5585
imp 158 83
spec 180 0 318
spec 179 8 5588
mp 5587 5589 318
mp 166 318 5590
intro 5591
dne 5592
intro 5593
gen 5594
gen 5595
mp 227 5586 5596
intro 5597
* 2374 8
+ 5599 203
* 202 8
+ 5601 111
+ 5600 5602
= 5603 0
* 204 0
+ 5605 206
+ 2374 202
* 5607 8
+ 5608 2283
= 5609 0
+ 70 206
* 96 8
+ 5612 2283
+ 5612 0
= 5613 5614
refl 5611
law 5616
subst 5615 206 8 318 5617
+ 64 2283
= 5609 5619
refl 5606
law 5621
subst 5620 204 20 318 5622
subst 5610 5611 213 5618 5623
* 0 203
* 0 202
+ 5626 5121
+ 5625 5627
= 0 5609
+ 5625 5626
+ 5630 5121
* 8 202
* 8 2374
+ 5632 5633
+ 5634 0
+ 5633 0
+ 5632 5636
= 5635 5637
* 20 2374
+ 5639 8
+ 5640 0
+ 5639 11
= 5641 5642
all 5643
spec 26 5625 318
spec 5644 5626 5645
spec 5638 5121 5646
+ 5630 206
+ 5634 2283
= 5649 5635
+ 0 203
= 5328 5651
spec 18 111 318
spec 5652 96 5653
refl 5648
law 5655
subst 5650 206 5121 5654 5656
+ 0 2283
= 5609 5658
= 5608 0
+ 203 202
* 5661 0
+ 202 2374
* 5663 8
= 5664 0
+ 210 208
+ 5601 5599
= 5667 0
+ 5625 208
+ 5632 5599
+ 5632 0
= 5670 5671
* 2374 0
* 0 2374
= 5673 5674
spec 66 202 318
spec 5675 0 5676
refl 5669
law 5678
subst 5672 208 5626 5677 5679
+ 0 5599
= 5667 5681
= 208 5626
spec 66 203 318
spec 5683 0 5684
refl 5666
law 5686
subst 5682 210 5625 5685 5687
subst 5668 5669 5630 5680 5688
* 5663 0
+ 208 5673
= 5690 5691
+ 2374 8
* 5693 0
+ 5673 59
= 5694 5695
all 5696
spec 80 203 318
spec 5697 202 5698
spec 5692 0 5699
subst 5665 5666 5630 5689 5700
= 5608 64
+ 2374 0
+ 0 2374
= 5703 5704
spec 18 202 318
spec 5705 203 5706
refl 5605
law 5708
subst 5702 204 5661 5707 5709
subst 5660 5662 5630 5701 5710
subst 5659 5605 5630 5711 5622
subst 5610 5648 5631 5657 5712
subst 5610 5631 5628 5647 5713
subst 5629 5606 5628 5714 5622
+ 5626 111
+ 5625 96
+ 5716 5717
+ 5633 203
+ 5632 111
+ 5719 5720
= 5721 0
+ 5625 5121
+ 5626 5723
+ 5633 5671
= 5725 5637
v n8
* 20 5727
+ 5728 11
+ 5728 0
+ 8 5730
= 5729 5731
all 5732
spec 37 5626 318
spec 5733 5625 5734
spec 5726 5121 5735
+ 111 5717
+ 5626 5737
+ 203 5720
+ 5633 5739
= 5740 5636
= 5739 0
+ 5625 206
+ 5632 2283
= 5744 5671
refl 5743
law 5746
subst 5745 206 5121 5654 5747
+ 203 5671
+ 5632 5328
= 5749 5750
+ 202 11
+ 202 0
+ 8 5753
= 5752 5754
all 5755
spec 37 111 318
spec 5756 5625 5757
spec 5751 96 5758
subst 5742 5743 5723 5748 5759
refl 5738
law 5761
subst 5741 5737 5723 5760 5762
+ 5719 0
+ 5633 5328
= 5764 5765
+ 5728 8
+ 5767 0
= 5768 5729
all 5769
spec 26 5626 318
spec 5770 111 5771
spec 5766 5717 5772
subst 5722 5738 5724 5763 5773
subst 5722 5724 5628 5736 5774
+ 5716 211
+ 5719 5602
= 5777 5764
+ 0 111
= 5602 5779
refl 211
law 5781
subst 5780 210 5625 5685 5782
refl 5776
law 5784
subst 5778 211 5717 5783 5785
+ 0 5602
= 5603 5787
= 5600 5651
refl 209
law 5790
subst 5789 208 5626 5677 5791
refl 212
law 5793
subst 5788 209 5716 5792 5794
subst 5604 5776 5718 5786 5795
subst 5604 5718 5628 5775 5796
subst 5604 5628 5606 5715 5797
subst 5604 5606 213 5624 5798
intro 5799
intro 5800
gen 5801
gen 5802
gen 5803
gen 5804
gen 5805
gen 5806
gen 5807
mp 223 5598 5808
intro 5809
+ 414 8
= 0 5811
= 5811 0
spec 6 0 318
= 5811 16
refl 196
law 5816
subst 5815 195 1 851 5817
subst 5813 5 0 5814 5818
subst 5812 196 0 5819 5817
subst 183 0 196 5820 318
intro 5821
gen 5822
gen 5823
gen 5824
mp 201 5810 5825
intro 5826
+ 0 54
spec 18 0 318
spec 17 54 5829
+ 8 54
= 0 5831
= 5831 0
s 2
s 1098
= 5835 147
refl 5834
law 5837
subst 5836 2 0 839 5838
addS 0 1
law 5840
subst 5833 5834 147 5839 5841
refl 5828
law 5843
subst 5832 5828 147 5842 5844
subst 642 5828 192 5830 5845
gen 5846
mp 194 5827 5847
intro 5848
= 5102 28
refl 5084
law 5851
subst 5850 20 0 318 5852
+ 0 96
= 206 5854
refl 184
law 5856
subst 5855 96 8 318 5857
subst 625 5084 11 5853 5858
intro 5859
intro 5860
gen 5861
gen 5862
gen 5863
gen 5864
mp 191 5849 5865
intro 5866
imp 270 83
spec 169 0 318
spec 168 8 5869
imp 2248 3959
spec 160 8 318
spec 5871 0 5872
mp 154 5873 318
mp 158 5870 5874
imp 183 105
spec 94 8 318
spec 5876 0 5877
refl 0
law 5879
subst 270 0 8 318 5880
mp 88 5878 5881
mp 92 318 5882
intro 5883
mp 5868 5875 5884
intro 5885
gen 5886
gen 5887
mp 181 5867 5888
intro 5889
spec 1954 0 1955
spec 5499 8 5891
imp 183 83
imp 5893 1941
imp 105 5894
spec 169 8 318
spec 5895 0 5896
mp 92 5897 318
mp 162 5898 318
mp 166 5892 5899
mp 158 5900 318
mp 1928 1929 5901
intro 5902
dne 5903
intro 5904
intro 5905
gen 5906
gen 5907
mp 174 5890 5908
intro 5909
spec 152 0 318
mp 146 5911 318
spec 1472 0 318
= 5060 0
= 0 96
= 0 117
refl 119
law 5917
subst 5916 119 20 318 5918
refl 20
law 5920
subst 5915 20 119 5919 5921
= 5060 112
= 0 20
refl 8
law 5925
subst 5924 8 147 318 5926
+ 54 5854
+ 96 147
+ 111 9
= 0 5930
= 5930 0
+ 96 192
+ 111 643
= 5934 0
+ 54 97
+ 54 1448
= 5937 192
= 112 5779
spec 18 96 318
spec 5939 0 5940
refl 5936
law 5942
subst 5938 97 5854 5941 5943
+ 111 192
+ 54 112
= 5945 5946
+ 203 11
+ 8 5328
= 5948 5949
all 5950
spec 37 96 318
spec 5951 54 5952
spec 5947 0 5953
subst 5935 5936 5928 5944 5954
= 5930 112
refl 5929
law 5957
subst 5956 147 192 5846 5958
subst 5932 5933 5928 5955 5959
subst 5931 5929 5928 5960 5958
+ 597 0
+ 54 111
+ 5963 8
= 5964 0
+ 5963 0
= 5966 5946
+ 643 0
= 5968 1965
all 5969
spec 26 54 318
spec 5970 96 5971
spec 5967 0 5972
subst 5965 5936 5928 5944 5973
= 5060 16
= 1469 0
+ 96 54
spec 5939 54 5940
+ 111 54
= 0 5979
= 5979 0
s 2820
+ 111 1
s 5983
= 5984 147
refl 5982
law 5986
subst 5985 2820 96 2822 5987
addS 96 1
law 5989
subst 5981 5982 630 5988 5990
refl 5977
law 5992
subst 5980 5977 630 5991 5993
subst 5976 5977 597 5978 5994
refl 1455
law 5996
subst 5975 630 597 5995 5997
subst 5914 5962 5928 5974 5998
subst 5914 5928 5929 5961 5999
subst 5923 147 8 5927 6000
subst 5914 119 20 5922 6001
mp 5494 5913 6002
intro 6003
mp 1474 318 6004
intro 6005
gen 6006
mp 150 5912 6007
intro 6008
dne 6009
mp 5497 318 6010
intro 6011
= 96 97
subst 270 0 1 318 5880
= 0 2820
refl 1057
law 6016
subst 6015 1057 20 1059 6017
subst 6013 1 0 6014 6018
subst 1029 28 8 318 6019
mp 40 318 6020
intro 6021
dne 6022
mp 5497 318 6023
intro 6024
mp 146 6012 6025
intro 6026
dne 6027
mp 5497 318 6028
intro 6029
gen 6030
mp 91 318 6031
intro 6032
dne 6033
intro 6034
intro 6035
gen 6036
gen 6037
mp 170 5910 6038
intro 6039
= 11 130
imp 6041 83
all 6042
imp 6043 83
imp 224 6044
all 6045
imp 160 6046
all 6047
imp 86 83
= 11 1
imp 6050 83
all 6051
imp 6052 83
imp 6049 6053
all 6054
ind 160
spec 86 0 318
mp 86 318 6057
intro 6058
dne 6059
intro 6060
gen 6061
mp 6055 6056 6062
= 28 630
imp 6064 83
all 6065
imp 6066 83
= 11 1469
imp 6068 83
all 6069
imp 6070 83
spec 137 0 318
spec 136 20 6072
= 11 111
imp 6074 83
all 6075
imp 6076 83
imp 2253 6077
spec 6078 0 318
= 1470 9
imp 6080 83
all 6081
imp 6082 83
imp 2252 6083
spec 137 20 318
spec 6084 0 6085
mp 105 6086 318
subst 1951 147 8 5927 6087
mp 5497 318 6088
intro 6089
mp 2248 6079 6090
mp 3959 6073 6091
subst 6071 147 8 5927 6092
mp 6067 318 6093
intro 6094
gen 6095
mp 150 5912 6096
intro 6097
dne 6098
mp 6044 318 6099
intro 6100
= 11 630
imp 6102 83
all 6103
imp 6104 83
spec 86 9 318
subst 6105 1 0 6014 6106
mp 6044 318 6107
intro 6108
mp 146 6101 6109
intro 6110
dne 6111
intro 6112
gen 6113
intro 6114
gen 6115
mp 6048 6063 6116
mp 161 6040 6117
intro 6118
= 147 1
imp 6120 83
= 9 147
imp 6122 83
all 6123
imp 6124 83
imp 6121 6125
imp 152 6126
all 6127
imp 1853 83
= 1 147
imp 6130 83
all 6131
imp 6132 83
imp 6129 6133
ind 152
mp 1853 318 1859
intro 6136
dne 6137
intro 6138
mp 6134 6135 6139
= 147 147
spec 6123 0 318
mp 6141 6142 5536
intro 6143
intro 6144
intro 6145
gen 6146
mp 6128 6140 6147
mp 153 6119 6148
intro 6149
nz 0
law 6151
= 5135 1098
+ 0 9
= 6154 2
= 9 1
imp 6155 6156
+ 0 130
= 6158 16
imp 6159 624
all 6160
spec 49 147 318
spec 6161 1 6162
spec 6157 8 6163
= 0 1057
refl 1098
law 6166
subst 6165 1098 8 1100 6167
subst 1960 8 1098 6168 318
= 0 1959
+ 791 8
= 6171 0
= 1966 192
= 28 45
spec 18 8 318
spec 6174 0 6175
refl 1965
law 6177
subst 6173 11 16 6176 6178
+ 791 0
= 6180 1280
spec 5970 8 5971
spec 6181 0 6182
subst 6172 1965 5241 6179 6183
= 1959 16
spec 6174 54 6175
+ 20 54
= 0 6187
= 6187 0
s 1057
= 6190 147
refl 5835
law 6192
subst 6191 1098 8 1100 6193
addS 8 1
law 6195
subst 6189 5835 9 6194 6196
refl 5831
law 6198
subst 6188 5831 9 6197 6199
subst 2189 5831 643 6186 6200
refl 10
law 6202
subst 6185 9 643 6201 6203
subst 1960 5968 5241 6184 6204
subst 6170 10 5241 6205 6203
+ 8 192
+ 20 643
= 6208 0
+ 20 192
= 6210 1280
+ 96 11
+ 8 97
= 6212 6213
all 6214
spec 37 8 318
spec 6215 54 6216
spec 6211 0 6217
subst 6209 1965 5241 6179 6218
= 5092 28
subst 6220 147 192 5846 5187
subst 5146 6207 5241 6219 6221
subst 5146 5241 10 6206 6222
subst 5146 10 1098 6169 6223
mp 6153 6164 6224
mp 6120 6152 6225
mp 83 318 6226
intro 6227
gen 6228
mp 141 318 6229
intro 6230
dne 6231
intro 6232
gen 6233
mp 144 6150 6234
intro 6235
= 1455 130
imp 6237 83
all 6238
imp 6239 83
spec 6238 0 318
= 5049 147
= 0 119
refl 28
law 6244
subst 6243 28 8 318 6245
subst 5924 8 28 6246 5926
= 5049 0
+ 54 45
= 0 228
+ 45 54
+ 8 96
+ 6252 54
= 6253 0
+ 0 791
= 6207 1965
spec 37 0 318
spec 36 54 6257
spec 6256 20 6258
+ 0 6187
+ 8 5977
= 6261 11
= 97 5854
spec 18 20 318
spec 6263 54 6264
refl 6260
law 6266
subst 6262 6187 791 6265 6267
+ 6252 0
= 6269 6213
spec 26 0 318
spec 25 20 6271
spec 6270 54 6272
subst 6254 6260 6255 6268 6273
subst 6254 6255 6249 6259 6274
s 45
= 0 6253
+ 45 1
s 6278
+ 6252 1
s 6280
= 6281 147
add0 45
law 6283
refl 6279
law 6285
subst 6282 6278 45 6284 6286
addS 45 1
law 6288
subst 6254 6279 6276 6287 6289
refl 6251
law 6291
subst 6277 6251 6276 6290 6292
= 228 147
spec 6263 0 6264
refl 386
law 6296
subst 6294 28 45 6295 6297
subst 1279 6276 6251 6293 6298
subst 1279 6251 6249 6275 6299
subst 6250 386 6249 6300 6297
+ 597 8
= 6302 0
= 1281 192
refl 1280
law 6305
subst 6304 28 45 6295 6306
= 5962 5936
spec 5970 20 5971
spec 6308 0 6309
subst 6303 1280 6249 6307 6310
= 5049 16
= 0 5977
= 5977 0
= 5982 147
refl 6190
law 6316
subst 6315 1057 20 1059 6317
addS 20 1
law 6319
subst 6314 6190 130 6318 6320
refl 6187
law 6322
subst 6313 6187 130 6321 6323
subst 2660 6187 791 6265 6324
refl 131
law 6326
subst 6312 130 791 6325 6327
subst 6248 6180 6249 6311 6328
subst 6248 6249 386 6301 6329
subst 6242 28 8 6247 6330
mp 132 6241 6331
intro 6332
mp 6240 318 6333
intro 6334
gen 6335
mp 91 318 6336
intro 6337
dne 6338
intro 6339
gen 6340
gen 6341
mp 138 6236 6342
intro 6343
= 4633 117
imp 6345 83
all 6346
imp 6347 83
= 4648 371
imp 6349 83
all 6350
imp 6351 83
+ 371 11
= 6353 117
spec 6350 11 318
+ 4647 21
= 6356 5854
= 0 203
= 0 2797
refl 1461
law 6360
subst 6359 1461 111 318 6361
refl 111
law 6363
subst 6358 111 1461 6362 6364
+ 2797 0
= 6356 6366
= 0 1448
refl 97
law 6369
subst 6368 97 20 318 6370
subst 5915 20 97 6371 5921
= 6356 0
+ 96 203
+ 8 6374
+ 0 6375
+ 1461 97
+ 2797 1448
= 0 6378
= 6378 0
+ 8 203
+ 6381 5854
+ 20 202
+ 8 111
+ 6383 6384
= 6385 0
+ 0 6374
+ 8 6387
spec 6215 0 6216
spec 35 6374 6389
+ 203 5854
+ 8 6391
+ 202 6384
+ 20 6393
= 6394 28
= 6393 0
+ 0 371
+ 8 4647
= 6398 11
+ 0 202
= 5753 6400
spec 18 203 318
spec 6401 96 6402
refl 6397
law 6404
subst 6399 371 6374 6403 6405
+ 2374 11
+ 8 5703
= 6407 6408
all 6409
spec 37 203 318
spec 6410 0 6411
spec 5755 96 6412
subst 6396 6397 6387 6406 6413
refl 6392
law 6415
subst 6395 6391 6387 6414 6416
+ 6383 0
+ 20 5753
= 6418 6419
= 4617 6212
all 6421
spec 26 8 318
spec 6422 203 6423
spec 6420 5854 6424
subst 6386 6392 6388 6417 6425
subst 6386 6388 6376 6390 6426
+ 6381 97
+ 6383 1448
= 6429 6418
refl 6428
law 6431
subst 6430 97 5854 5941 6432
+ 0 1448
= 6378 6434
spec 6401 8 6402
refl 6377
law 6437
subst 6435 1461 6381 6436 6438
subst 6380 6428 6382 6433 6439
subst 6380 6382 6376 6427 6440
subst 6379 6377 6376 6441 6438
+ 6374 16
+ 111 202
+ 6444 5084
= 6445 0
+ 0 6381
+ 96 6447
+ 8 6383
+ 111 6449
= 6450 0
+ 96 6381
+ 0 6452
+ 111 6383
+ 8 6454
= 6455 11
+ 111 28
+ 20 112
= 6457 6458
spec 5951 8 5952
spec 6459 203 6460
refl 6453
law 6462
subst 6456 6452 6375 6461 6463
+ 111 11
+ 8 112
= 6465 6466
spec 5951 0 5952
spec 6467 6381 6468
subst 6451 6453 6376 6464 6469
+ 203 16
+ 96 6471
+ 202 5084
+ 111 6473
= 6474 112
= 6473 0
+ 0 1461
+ 8 2797
= 6478 11
refl 6477
law 6480
subst 6479 1461 6381 6436 6481
spec 5755 8 6412
subst 6476 6477 6447 6482 6483
refl 6472
law 6485
subst 6475 6471 6447 6484 6486
+ 6444 0
+ 111 5753
= 6488 6489
+ 1461 0
= 6491 5948
all 6492
spec 26 96 318
spec 6493 203 6494
spec 6490 16 6495
subst 6446 6472 6448 6487 6496
subst 6446 6448 6376 6470 6497
+ 6374 11
+ 6444 21
= 6500 6488
refl 6499
law 6502
subst 6501 11 16 6176 6503
+ 0 21
= 6356 6505
refl 6353
law 6507
subst 6506 371 6374 6403 6508
subst 6373 6499 6443 6504 6509
subst 6373 6443 6376 6498 6510
subst 6373 6376 6377 6442 6511
subst 6367 97 20 6372 6512
subst 6357 1461 111 6365 6513
mp 6354 6355 6514
intro 6515
mp 6352 318 6516
intro 6517
gen 6518
mp 100 318 6519
intro 6520
dne 6521
mp 6348 318 6522
intro 6523
gen 6524
mp 115 318 6525
intro 6526
dne 6527
intro 6528
intro 6529
gen 6530
gen 6531
gen 6532
gen 6533
mp 129 6344 6534
intro 6535
= 112 20
imp 6537 83
all 6538
imp 6539 83
= 6465 20
spec 5330 11 318
+ 203 21
= 6543 0
= 6543 16
= 0 111
= 0 1035
refl 1448
law 6548
subst 6547 1448 96 318 6549
refl 96
law 6551
subst 6546 96 1448 6550 6552
+ 0 6384
+ 1035 8
= 0 6555
= 6555 0
+ 6384 0
+ 20 203
+ 6559 8
= 6560 0
+ 8 5779
spec 35 111 6389
+ 20 1461
= 6564 28
spec 5652 0 5653
refl 6466
law 6567
subst 6565 112 5779 6566 6568
+ 6559 0
+ 20 5328
= 6570 6571
spec 6422 111 6423
spec 6572 0 6573
subst 6561 6466 6562 6569 6574
subst 6561 6562 6554 6563 6575
= 6555 16
spec 5652 8 5653
refl 3885
law 6579
subst 6577 1448 6384 6578 6580
subst 6557 6558 6554 6576 6581
subst 6556 3885 6554 6582 6580
+ 111 16
+ 203 5084
= 6585 0
+ 8 1035
= 6587 11
refl 6434
law 6589
subst 6588 1448 6384 6578 6590
spec 5756 0 5757
spec 5950 8 6592
subst 6586 6434 6554 6591 6593
= 6543 5328
refl 6465
law 6596
subst 6595 11 16 6176 6597
subst 6544 6584 6554 6594 6598
subst 6544 6554 3885 6583 6599
subst 6545 1448 96 6553 6600
subst 6544 97 20 6372 6601
mp 6541 6542 6602
intro 6603
mp 5332 318 6604
intro 6605
gen 6606
mp 100 318 6607
intro 6608
dne 6609
mp 6540 318 6610
intro 6611
gen 6612
mp 100 318 6613
intro 6614
dne 6615
intro 6616
intro 6617
gen 6618
gen 6619
gen 6620
mp 110 6536 6621
intro 6622
= 1098 0
spec 90 1 318
= 1057 0
subst 6626 8 0 318 1100
mp 6624 6625 6627
intro 6628
intro 6629
gen 6630
gen 6631
mp 95 6623 6632
intro 6633
spec 84 0 318
mp 6 6635 5814
intro 6636
gen 6637
mp 87 6634 6638
intro 6639
* 184 8
= 6641 0
* 0 21
* 8 184
= 6644 0
* 0 20
+ 6646 64
* 8 96
* 8 20
+ 6648 6649
= 6650 0
+ 70 64
+ 5612 6649
= 6653 5614
spec 66 0 318
spec 65 8 6655
refl 6652
law 6657
subst 6654 64 59 6656 6658
+ 0 6649
= 6650 6660
spec 65 20 6655
refl 6647
law 6663
subst 6661 6646 70 6662 6664
subst 6651 6652 77 6659 6665
* 8 97
+ 6648 59
= 6667 6668
spec 74 0 318
spec 73 20 6670
spec 6669 8 6671
subst 6645 6647 77 6666 6672
* 184 0
* 0 184
= 6674 6675
spec 66 21 318
spec 6676 0 6677
subst 6642 6643 77 6673 6678
gen 6679
gen 6680
gen 6681
mp 81 6640 6682
intro 6683
* 20 5135
* 20 147
+ 69 6686
= 6685 6687
imp 72 6688
all 6689
* 8 2
* 8 1
+ 59 6692
= 6691 6693
ind 72
* 20 1098
= 6696 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 6700 6701
* 20 1
= 0 6703
mul0 8
law 6705
refl 6692
law 6707
subst 6704 6692 1 6706 6708
refl 6699
law 6710
subst 6702 1 6692 6709 6711
= 0 6700
add0 59
law 6714
subst 6713 6699 59 6715 6711
subst 6698 6699 6693 6712 6716
= 6696 70
refl 6691
law 6719
subst 6718 2 0 839 6720
subst 6697 59 6693 6717 6721
mp 6694 6695 6722
* 96 5092
= 6724 0
* 20 12
* 96 1904
= 6727 0
+ 68 20
* 96 21
+ 6730 96
= 6731 0
+ 71 20
* 96 20
+ 6734 5612
+ 6735 96
= 6736 0
+ 70 20
+ 69 6738
+ 5612 96
+ 6734 6740
+ 6734 0
= 6741 6742
* 96 9
= 0 6744
mulS 20 0
law 6746
refl 6686
law 6748
subst 6745 6686 6738 6747 6749
refl 6739
law 6751
subst 6743 6738 6686 6750 6752
+ 6735 0
+ 6734 5614
= 6754 6755
* 111 96
+ 6757 8
+ 6758 0
+ 6757 11
= 6759 6760
all 6761
spec 26 69 318
spec 6762 70 6763
spec 6756 20 6764
subst 6737 6739 6687 6753 6765
= 6731 5854
refl 6729
law 6768
subst 6767 68 71 318 6769
subst 6732 6733 6687 6766 6770
mulS 20 11
law 6772
subst 6728 6729 6687 6771 6773
* 96 0
= 6724 6775
addS 8 0
law 6777
refl 6685
law 6779
subst 6776 5135 12 6778 6780
subst 6725 6726 6687 6774 6781
intro 6782
gen 6783
mp 6690 6723 6784
gen 6785
gen 6786
mp 75 6684 6787
intro 6788
* 8 147
* 147 8
= 6790 6791
imp 65 6792
all 6793
* 0 1
= 6795 51
ind 65
= 6692 0
= 0 402
refl 51
law 6800
subst 6799 51 1 1081 6801
mul0 0
law 6803
subst 6798 1 51 6802 6804
mp 6796 6797 6805
* 20 9
= 6807 0
+ 59 8
+ 69 20
= 6810 0
+ 64 8
* 9 20
= 0 6813
spec 62 0 318
spec 61 8 6815
refl 6791
law 6817
subst 6814 6791 6812 6816 6818
= 6810 45
refl 6809
law 6821
subst 6820 59 64 318 6822
subst 6811 6812 6791 6819 6823
mulS 8 0
law 6825
subst 6808 6809 6791 6824 6826
intro 6827
gen 6828
mp 6794 6806 6829
gen 6830
mp 67 6789 6831
intro 6832
* 9 147
+ 6790 147
= 6834 6835
imp 61 6836
all 6837
* 147 1
+ 6795 1
= 6839 6840
ind 61
* 9 1
= 6843 0
+ 6692 1
= 0 6845
add0 6795
law 6847
refl 6840
law 6849
subst 6846 6840 6795 6848 6850
= 0 6692
refl 6795
law 6853
subst 6852 6795 1 6804 6854
subst 1644 6795 6840 6851 6855
mul0 147
law 6857
subst 6844 1 6840 6856 6858
mp 6841 6842 6859
* 130 9
= 6861 0
+ 58 9
* 130 8
+ 6864 130
= 6865 0
+ 60 9
+ 69 8
+ 6868 130
= 6869 0
+ 60 8
s 6871
+ 6868 20
s 6873
= 6874 0
+ 6809 0
s 6876
+ 6810 8
s 6878
= 6879 0
+ 6809 147
+ 6810 9
= 6882 6154
= 0 6807
refl 6790
law 6885
subst 6884 6790 6809 6826 6886
refl 6881
law 6888
subst 6883 6809 6790 6887 6889
= 0 6882
addS 6809 0
law 6892
subst 6891 6881 6877 6893 6889
subst 6880 6881 6835 6890 6894
= 6874 147
+ 6868 0
+ 6701 8
= 6897 6898
+ 6734 8
+ 6900 0
+ 6742 8
= 6901 6902
all 6903
spec 32 59 318
spec 6904 0 6905
spec 6899 8 6906
refl 6872
law 6908
subst 6896 6871 6876 6907 6909
subst 6875 6877 6835 6895 6910
addS 60 8
law 6912
subst 6870 6872 6835 6911 6913
= 6865 6158
refl 6863
law 6916
subst 6915 58 60 318 6917
subst 6866 6867 6835 6914 6918
mulS 9 0
law 6920
subst 6862 6863 6835 6919 6921
intro 6922
gen 6923
mp 6838 6860 6924
gen 6925
mp 63 6833 6926
intro 6927
* 54 147
= 6929 147
imp 56 6930
all 6931
* 54 1
= 6933 1
ind 56
mul0 54
law 6936
mp 6934 6935 6937
* 54 9
= 6939 0
= 1961 0
s 581
s 1970
= 6943 0
s 55
s 395
= 6946 147
refl 6945
law 6948
subst 6947 55 0 318 6949
= 6943 147
add0 55
law 6952
refl 6942
law 6954
subst 6951 581 55 6953 6955
subst 6944 6945 147 6950 6956
addS 55 1
law 6958
subst 6941 6942 147 6957 6959
mulS 54 0
law 6961
subst 6940 583 147 6960 6962
intro 6963
gen 6964
mp 6932 6938 6965
mp 57 6928 6966
intro 6967
* 1 147
= 6969 1
imp 52 6970
all 6971
* 1 1
= 6973 1
ind 52
mul0 1
law 6976
mp 6974 6975 6977
* 1 9
= 6979 0
= 2033 0
add0 51
law 6982
subst 6981 51 1 318 6983
mulS 1 0
law 6985
subst 6980 752 1 6984 6986
intro 6987
gen 6988
mp 6972 6978 6989
mp 53 6968 6990
intro 6991
= 97 28
= 96 20
imp 6993 6994
= 112 11
imp 6996 1028
all 6997
spec 43 20 318
spec 6998 8 6999
spec 6995 0 7000
= 6252 0
spec 17 8 5829
subst 7002 16 11 7003 318
subst 1339 45 11 7004 6295
mp 39 7001 7005
intro 7006
gen 7007
gen 7008
gen 7009
mp 50 6992 7010
intro 7011
+ 20 147
= 7013 5135
imp 7014 40
imp 41 7015
all 7016
= 1098 2
imp 7018 88
ind 41
subst 6626 2 0 839 318
subst 183 1098 0 7021 6168
intro 7022
mp 7019 7020 7023
= 386 12
inj 28 11
law 7026
+ 96 9
= 7028 0
subst 7029 5135 12 6778 318
= 0 7028
addS 20 0
law 7032
refl 7013
law 7034
subst 7031 7013 386 7033 7035
subst 1279 7013 12 7030 7036
mp 7025 7027 7037
mp 39 318 7038
intro 7039
intro 7040
gen 7041
mp 7017 7024 7042
gen 7043
gen 7044
mp 44 7012 7045
intro 7046
+ 96 21
= 7048 0
+ 5084 0
+ 5102 0
+ 20 97
= 7051 7052
spec 6422 20 6423
spec 7053 0 7054
= 4298 16
spec 6263 8 6264
refl 22
law 7058
subst 7056 21 5084 7057 7059
subst 4535 7050 34 7055 7060
= 0 4298
+ 96 28
= 319 7063
= 3885 6465
all 7065
spec 26 20 318
spec 7066 8 7067
spec 7064 0 7068
subst 7062 22 23 7069 7059
subst 7049 22 34 7061 7070
gen 7071
gen 7072
gen 7073
mp 38 7047 7074
intro 7075
+ 20 16
= 0 3967
spec 7066 0 7067
spec 6421 8 7079
refl 29
law 7081
subst 7078 29 7077 7080 7082
= 7048 97
refl 23
law 7085
subst 7084 11 16 6176 7086
subst 7049 7077 29 7083 7087
subst 4535 23 29 7088 7069
gen 7089
gen 7090
gen 7091
mp 33 7076 7092
intro 7093
+ 20 5135
= 4018 7095
imp 24 7096
all 7097
+ 11 1
+ 8 2
= 7099 7100
ind 24
+ 21 1
= 7103 0
= 0 1098
refl 2
law 7106
subst 7105 2 0 839 7107
refl 11
law 7109
subst 258 0 2 7108 7110
add0 11
law 7112
subst 7104 11 7100 7111 7113
mp 7101 7102 7114
s 23
s 7048
= 7117 0
+ 20 12
+ 96 1904
= 7120 97
subst 5145 5135 12 6778 5187
refl 7119
law 7123
subst 7121 12 5135 7122 7124
= 0 7120
addS 20 11
law 7127
subst 7126 7119 7116 7128 7124
subst 7118 7119 7095 7125 7129
= 4299 147
refl 4350
law 7132
subst 7131 22 23 318 7133
subst 4530 7116 7095 7130 7134
addS 21 0
law 7136
subst 4029 4350 7095 7135 7137
intro 7138
gen 7139
mp 7098 7115 7140
gen 7141
gen 7142
mp 27 7094 7143
intro 7144
+ 147 8
= 5135 7146
imp 17 7147
all 7148
= 2 5
ind 17
= 0 1092
refl 5
law 7153
subst 7152 5 0 5814 7154
subst 6624 0 5 7155 839
mp 7150 7151 7156
+ 9 20
= 0 7158
spec 14 0 318
spec 13 8 7160
refl 7146
law 7162
subst 7159 7146 5136 7161 7163
= 1904 147
subst 7165 11 16 318 2133
subst 1964 5136 7146 7164 7166
subst 5146 12 7146 7167 6778
intro 7168
gen 7169
mp 7149 7157 7170
gen 7171
mp 19 7145 7172
intro 7173
+ 9 147
= 7175 5406
imp 13 7176
all 7177
= 5504 5834
ind 13
subst 6122 0 2 7108 5536
add0 147
law 7182
subst 5508 147 5834 7181 7183
mp 7179 7180 7184
+ 130 9
= 7186 0
s 12
s 1904
= 7189 147
refl 7188
law 7191
subst 7190 12 5135 7122 7192
= 4691 147
refl 4741
law 7195
subst 7194 10 12 318 7196
subst 4989 7188 5406 7193 7197
addS 9 0
law 7199
subst 7187 4741 5406 7198 7200
intro 7201
gen 7202
mp 7178 7185 7203
gen 7204
mp 15 7174 7205
intro 7206
+ 1 147
= 7208 147
imp 6 7209
all 7210
ind 6
mp 702 7212 845
+ 1 9
= 7214 0
s 5
s 1092
= 7217 147
refl 7216
law 7219
subst 7218 5 0 318 7220
addS 1 0
law 7222
subst 7215 7216 147 7221 7223
intro 7224
gen 7225
mp 7211 7213 7226
mp 7 7207 7227
intro 7228
gen 839
mp 4 7229 7230"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + n1)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 + n2)) + n3) = (n0 + n1)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((n0 + n2) = (n0 + n1)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) = n2) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = (n0 + n2)) → (n1 = n2))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False) → (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (n1 = n0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False)))) → ((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ n0)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ (n0 + n2)) + n3) = (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((n0 + n2) = (n0 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n3) = n2) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + n1))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = (n0 + n2)) → (n1 = n2))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, ((n1 + n2) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0))) → ((∃ n2 : Nat, ((n0 + n2) = n1)) → (n1 = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ n0)))))))))))) :=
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
