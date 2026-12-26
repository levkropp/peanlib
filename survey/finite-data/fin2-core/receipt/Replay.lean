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
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
all 10
+ 5 2
v n2
= 12 13
imp 14 7
all 15
imp 16 7
s 5
+ 18 2
s 13
= 19 20
imp 21 7
all 22
imp 23 7
imp 17 24
all 25
all 26
imp 24 17
all 28
all 29
+ 4 2
s 31
= 32 13
s 12
= 34 20
imp 33 35
all 36
all 37
all 38
s 2
+ 4 40
s 41
= 42 20
imp 33 43
all 44
all 45
all 46
+ 13 4
s 48
v n3
= 49 50
+ 13 2
s 52
= 53 50
= 4 2
imp 54 55
imp 51 56
all 57
all 58
all 59
all 60
imp 61 7
imp 47 62
imp 63 7
imp 64 7
imp 39 65
imp 66 7
imp 67 7
imp 30 68
imp 69 7
imp 70 7
imp 27 71
imp 72 7
imp 73 7
imp 11 74
imp 75 7"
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
s 9
+ 228 0
= 229 130
imp 230 83
all 231
imp 232 83
imp 178 233
all 234
all 235
imp 233 178
all 237
all 238
= 12 20
s 10
= 241 130
imp 240 242
all 243
all 244
all 245
+ 8 147
s 247
= 248 130
imp 240 249
all 250
all 251
all 252
s 21
= 254 96
s 28
= 256 96
imp 257 88
imp 255 258
all 259
all 260
all 261
all 262
imp 263 83
imp 253 264
imp 265 83
imp 266 83
imp 246 267
imp 268 83
imp 269 83
imp 239 270
imp 271 83
imp 272 83
imp 236 273
imp 274 83
= 192 9
imp 276 83
all 277
imp 278 83
all 279
hyp
= 10 1
imp 282 83
all 283
imp 284 83
imp 285 83
= 10 130
imp 287 83
all 288
imp 289 83
imp 224 290
spec 180 147 281
spec 291 1 292
= 192 1
imp 294 83
all 295
imp 296 83
spec 143 1 281
= 192 130
imp 299 83
all 300
imp 301 83
= 192 8
imp 303 83
all 304
imp 305 83
imp 166 306
imp 302 307
= 192 20
imp 309 83
all 310
imp 311 83
imp 92 306
imp 312 313
all 314
spec 109 54 281
spec 315 147 316
spec 308 1 317
= 192 147
spec 277 0 281
+ 54 8
= 321 0
+ 55 54
= 0 9
= 9 0
+ 51 54
+ 55 1
+ 326 327
+ 54 1
= 329 54
+ 1 54
= 331 54
= 328 323
imp 330 333
imp 332 334
= 329 8
+ 55 8
= 328 337
imp 336 338
imp 332 339
all 340
= 331 20
= 328 213
imp 336 343
imp 342 344
all 345
all 346
+ 54 96
= 348 8
+ 55 96
+ 326 350
= 351 213
imp 349 352
imp 342 353
all 354
all 355
all 356
+ 51 111
+ 358 350
= 359 213
imp 207 360
imp 342 361
all 362
all 363
all 364
all 365
+ 1 203
= 367 20
+ 358 211
= 369 213
imp 207 370
imp 368 371
all 372
all 373
all 374
all 375
all 376
spec 222 1 281
spec 377 54 378
spec 366 54 379
spec 357 1 380
spec 347 54 381
spec 341 54 382
spec 335 0 383
spec 6 54 281
mp 332 384 385
spec 3 54 281
mp 330 386 387
= 0 327
= 54 326
* 1 8
+ 391 54
= 54 392
+ 392 0
= 321 394
imp 88 395
imp 393 396
= 54 8
+ 54 20
= 399 11
imp 183 400
imp 398 401
all 402
all 403
spec 190 54 281
spec 404 0 405
spec 403 326 406
spec 397 327 407
= 54 54
= 54 0
+ 391 0
= 54 411
imp 410 412
spec 200 0 281
spec 199 54 414
spec 413 54 415
refl 54
law 417
mp 409 416 418
mp 390 408 419
* 54 8
+ 421 1
= 0 422
= 422 0
add0 0
law 425
= 422 2
spec 56 0 281
refl 327
law 429
subst 427 55 0 428 430
subst 424 2 0 426 431
subst 423 327 0 432 430
mp 389 420 433
subst 322 328 323 388 434
spec 193 0 281
subst 325 192 323 435 436
refl 147
law 438
subst 324 147 323 437 439
= 329 0
+ 51 1
+ 326 442
+ 1 1
= 444 1
= 443 326
imp 330 446
imp 445 447
+ 51 8
= 443 449
imp 336 450
imp 445 451
all 452
= 444 20
= 443 213
imp 336 455
imp 454 456
all 457
all 458
+ 51 96
+ 326 460
= 461 213
imp 349 462
imp 454 463
all 464
all 465
all 466
+ 358 460
= 468 213
imp 207 469
imp 454 470
all 471
all 472
all 473
all 474
spec 377 1 378
spec 475 54 476
spec 467 1 477
spec 459 1 478
spec 453 54 479
spec 448 0 480
spec 3 1 281
mp 445 481 482
mp 330 483 387
= 1 442
= 1 0
= 329 394
imp 486 487
imp 393 488
= 329 11
imp 486 490
imp 398 491
all 492
spec 404 1 405
spec 493 326 494
spec 489 442 495
mp 390 496 419
= 1 1
= 1 411
imp 486 499
spec 199 1 414
spec 500 1 501
refl 1
law 503
mp 498 502 504
mp 485 497 505
subst 441 443 326 484 506
spec 193 1 281
subst 410 329 326 507 508
mp 390 408 509
mp 389 510 433
subst 322 328 323 388 511
subst 322 323 147 440 512
mp 319 320 513
intro 514
mp 279 318 515
mp 285 516 281
mp 297 298 517
intro 518
mp 286 293 519
gen 520
mp 280 281 521
imp 135 83
s 96
+ 524 0
= 525 8
imp 526 83
all 527
imp 528 83
imp 529 83
= 10 524
imp 531 83
all 532
imp 533 83
imp 530 534
spec 180 9 281
spec 535 147 536
+ 20 9
s 538
+ 539 0
= 540 538
imp 541 83
all 542
imp 543 83
spec 143 247 281
+ 9 130
+ 546 0
= 547 538
imp 548 83
all 549
imp 550 83
= 540 546
imp 552 83
all 553
imp 554 83
+ 96 130
s 556
+ 557 0
+ 130 524
= 558 559
imp 560 83
all 561
imp 562 83
+ 559 0
= 564 8
imp 565 83
all 566
imp 567 83
= 558 8
imp 569 83
all 570
imp 571 83
imp 568 572
imp 563 573
+ 111 524
s 575
+ 576 0
= 577 20
imp 578 83
all 579
imp 580 83
= 577 8
imp 582 83
all 583
imp 584 83
imp 92 585
imp 581 586
all 587
+ 147 9
spec 109 248 281
spec 588 589 590
spec 574 247 591
+ 248 1
= 593 589
spec 553 1 281
+ 539 1
= 596 0
s 54
+ 421 598
+ 55 599
= 0 546
= 546 0
+ 55 392
+ 421 54
+ 51 604
+ 603 605
+ 392 604
= 607 599
+ 195 54
* 54 20
+ 610 54
+ 609 611
+ 610 598
= 612 613
+ 55 609
+ 51 611
+ 615 616
+ 55 613
= 617 618
imp 614 619
imp 330 620
* 1 96
+ 622 54
* 54 96
+ 624 54
+ 623 625
= 626 8
+ 55 623
+ 51 625
+ 628 629
= 630 337
imp 627 631
imp 330 632
all 633
= 329 20
* 1 111
+ 636 54
* 54 111
+ 638 54
+ 637 639
= 640 8
+ 55 637
+ 51 639
+ 642 643
= 644 213
imp 641 645
imp 635 646
all 647
all 648
* 1 203
+ 650 54
+ 651 96
= 652 8
+ 55 651
+ 654 460
= 655 213
imp 653 656
imp 635 657
all 658
all 659
all 660
+ 55 111
+ 662 460
= 663 213
imp 207 664
imp 635 665
all 666
all 667
all 668
all 669
+ 54 203
= 671 20
+ 662 211
= 673 213
imp 207 674
imp 672 675
all 676
all 677
all 678
all 679
all 680
spec 222 54 281
spec 681 1 682
spec 670 392 683
spec 661 604 684
spec 649 54 685
spec 634 599 686
spec 621 0 687
mp 330 688 387
+ 54 54
= 690 598
+ 326 323
+ 55 598
= 692 693
imp 691 694
imp 332 695
= 690 8
= 692 337
imp 697 698
imp 332 699
all 700
= 692 213
imp 697 702
imp 342 703
all 704
all 705
spec 357 54 380
spec 706 54 707
spec 701 598 708
spec 696 8 709
mp 332 710 385
= 690 0
s 329
= 713 147
refl 713
law 715
subst 714 329 54 387 716
addS 54 1
law 718
subst 712 713 598 717 719
mp 691 711 720
mp 608 689 721
= 9 605
= 147 603
+ 421 609
= 9 725
= 130 0
+ 725 0
= 546 728
imp 727 729
imp 726 730
= 130 8
= 524 0
= 559 11
imp 733 734
imp 732 735
all 736
= 524 8
+ 524 20
= 739 11
imp 183 740
imp 738 741
all 742
all 743
spec 190 147 281
spec 744 9 745
spec 737 603 746
spec 731 605 747
+ 51 392
+ 391 1
+ 55 750
+ 749 751
+ 392 750
= 753 392
+ 195 1
+ 609 755
= 756 609
+ 51 609
+ 55 755
+ 758 759
= 760 615
imp 757 761
imp 332 762
+ 622 1
+ 623 764
= 765 8
+ 51 623
+ 55 764
+ 767 768
= 769 337
imp 766 770
imp 332 771
all 772
+ 636 1
+ 637 774
= 775 8
+ 51 637
+ 55 774
+ 777 778
= 779 213
imp 776 780
imp 342 781
all 782
all 783
+ 51 651
+ 785 350
= 786 213
imp 653 787
imp 342 788
all 789
all 790
all 791
spec 366 392 379
spec 792 750 793
spec 784 54 794
spec 773 392 795
spec 763 0 796
mp 332 797 385
spec 448 8 480
mp 445 799 482
mp 330 800 387
mp 754 798 801
= 0 751
= 54 749
+ 391 609
= 54 805
+ 805 0
= 321 807
imp 88 808
imp 806 809
spec 403 749 406
spec 810 751 811
spec 413 392 415
= 54 196
imp 410 814
+ 622 0
= 8 816
imp 88 817
all 818
spec 200 8 281
spec 819 54 820
spec 815 54 821
mp 409 822 418
mp 393 813 823
mp 804 812 824
+ 421 755
= 0 826
= 826 0
+ 0 750
+ 8 755
= 830 11
= 755 0
add0 1
law 833
= 755 2
spec 52 8 281
refl 750
law 837
subst 835 391 1 836 838
subst 832 444 1 834 839
refl 829
law 841
subst 831 750 1 840 842
+ 0 755
= 826 844
refl 751
law 846
subst 845 55 0 428 847
subst 828 829 2 843 848
subst 828 2 0 426 849
subst 827 751 0 850 847
mp 803 825 851
subst 322 752 603 802 852
subst 325 192 603 853 436
mp 724 748 854
= 399 0
+ 51 422
+ 749 857
+ 392 422
= 859 604
+ 610 1
+ 609 861
= 862 611
+ 51 861
+ 758 864
= 865 616
imp 863 866
imp 445 867
+ 624 1
+ 623 869
= 870 8
+ 51 869
+ 767 872
= 873 449
imp 871 874
imp 445 875
all 876
+ 638 1
+ 637 878
= 879 8
+ 51 878
+ 777 881
= 882 213
imp 880 883
imp 454 884
all 885
all 886
+ 785 460
= 888 213
imp 653 889
imp 454 890
all 891
all 892
all 893
spec 475 392 476
spec 894 422 895
spec 887 1 896
spec 877 604 897
spec 868 0 898
mp 445 899 482
spec 335 8 383
mp 332 901 385
mp 330 902 387
mp 860 900 903
= 8 857
= 399 807
imp 183 906
imp 806 907
= 96 0
= 348 11
imp 909 910
imp 398 911
all 912
spec 404 8 405
spec 913 749 914
spec 908 857 915
mp 804 916 824
+ 391 861
= 0 918
= 918 0
+ 1 8
spec 6 8 281
+ 1 422
+ 1 861
= 924 5
= 861 0
+ 8 1
add0 8
law 928
= 861 2
spec 56 8 281
refl 422
law 932
subst 930 421 8 931 933
subst 926 927 8 929 934
refl 923
law 936
subst 925 422 8 935 937
+ 0 861
= 918 939
spec 52 0 281
refl 857
law 942
subst 940 51 1 941 943
subst 920 923 921 938 944
subst 920 921 8 922 945
subst 919 857 8 946 943
mp 905 917 947
subst 856 858 605 904 948
spec 193 8 281
subst 727 321 605 949 950
mp 723 855 951
subst 602 606 600 722 952
refl 589
law 954
subst 601 589 600 953 955
+ 51 750
+ 600 957
+ 599 750
= 959 599
+ 613 755
= 961 613
+ 51 755
+ 618 963
= 964 618
imp 962 965
imp 330 966
+ 624 598
+ 968 764
= 969 8
+ 55 968
+ 51 764
+ 971 972
= 973 337
imp 970 974
imp 330 975
all 976
+ 638 598
+ 978 774
= 979 8
+ 55 978
+ 51 774
+ 981 982
= 983 213
imp 980 984
imp 635 985
all 986
all 987
* 54 203
+ 989 598
+ 990 96
= 991 8
+ 55 990
+ 993 460
= 994 213
imp 992 995
imp 635 996
all 997
all 998
all 999
spec 670 599 683
spec 1000 750 1001
spec 988 54 1002
spec 977 599 1003
spec 967 0 1004
mp 330 1005 387
+ 598 1
= 1007 598
+ 693 442
= 1009 693
imp 1008 1010
imp 330 1011
= 1007 8
= 1009 337
imp 1013 1014
imp 330 1015
all 1016
= 1009 213
imp 1013 1018
imp 635 1019
all 1020
all 1021
+ 598 96
= 1023 8
+ 693 460
= 1025 213
imp 1024 1026
imp 635 1027
all 1028
all 1029
all 1030
spec 670 598 683
spec 1031 1 1032
spec 1022 54 1033
spec 1017 598 1034
spec 1012 8 1035
mp 330 1036 387
spec 3 598 281
mp 1008 1037 1038
mp 960 1006 1039
= 1 957
= 248 600
+ 421 613
= 539 1043
+ 1043 0
= 596 1045
imp 486 1046
imp 1044 1047
= 557 8
+ 557 1
= 1050 11
imp 486 1051
imp 1049 1052
all 1053
= 576 8
+ 576 20
= 1056 11
imp 183 1057
imp 1055 1058
all 1059
all 1060
spec 190 248 281
spec 1061 1 1062
spec 1054 600 1063
spec 1048 957 1064
= 539 0
+ 54 247
+ 54 538
= 1068 0
+ 55 604
+ 749 1070
+ 55 611
+ 758 1072
= 1073 618
imp 614 1074
imp 332 1075
+ 55 625
+ 767 1077
= 1078 337
imp 627 1079
imp 332 1080
all 1081
+ 55 639
+ 777 1083
= 1084 213
imp 641 1085
imp 342 1086
all 1087
all 1088
spec 792 604 793
spec 1089 54 1090
spec 1082 599 1091
spec 1076 0 1092
mp 332 1093 385
mp 608 1094 721
= 247 1070
= 538 0
= 1068 807
imp 1097 1098
imp 806 1099
= 556 0
+ 54 556
= 1102 11
imp 1101 1103
imp 398 1104
all 1105
spec 404 247 405
spec 1106 749 1107
spec 1100 1070 1108
mp 804 1109 824
+ 857 603
+ 422 392
= 1112 604
+ 861 609
= 1114 611
+ 864 615
= 1116 1072
imp 1115 1117
imp 332 1118
+ 869 623
= 1120 8
+ 872 628
= 1122 337
imp 1121 1123
imp 332 1124
all 1125
+ 878 637
= 1127 8
+ 881 642
= 1129 213
imp 1128 1130
imp 342 1131
all 1132
all 1133
+ 989 1
+ 1135 96
= 1136 8
+ 51 1135
+ 1138 350
= 1139 213
imp 1137 1140
imp 342 1141
all 1142
all 1143
all 1144
spec 366 422 379
spec 1145 392 1146
spec 1134 54 1147
spec 1126 604 1148
spec 1119 0 1149
mp 332 1150 385
+ 327 326
= 1152 323
imp 332 1153
imp 330 1154
= 331 8
= 1152 337
imp 1156 1157
imp 330 1158
all 1159
= 1152 213
imp 1156 1161
imp 635 1162
all 1163
all 1164
+ 1 96
= 1166 8
+ 327 460
= 1168 213
imp 1167 1169
imp 635 1170
all 1171
all 1172
all 1173
spec 670 1 683
spec 1174 54 1175
spec 1165 54 1176
spec 1160 54 1177
spec 1155 8 1178
mp 330 1179 387
mp 332 1180 385
mp 1113 1151 1181
= 20 918
+ 918 0
= 538 1184
imp 325 1185
imp 1183 1186
= 556 11
imp 727 1188
imp 182 1189
all 1190
= 111 8
= 117 11
imp 183 1193
imp 1192 1194
all 1195
all 1196
spec 190 8 281
spec 1197 147 1198
spec 1191 857 1199
spec 1187 603 1200
mp 905 1201 947
mp 724 1202 854
subst 1097 1111 1070 1182 1203
mp 1096 1110 1204
subst 1069 1071 600 1095 1205
spec 193 247 281
subst 1066 1067 600 1206 1207
mp 1042 1065 1208
= 1 750
spec 500 750 501
= 1 196
imp 486 1212
spec 819 1 820
spec 1213 1 1214
mp 498 1215 504
mp 1210 1211 1216
mp 1041 1209 1217
subst 597 958 600 1040 1218
subst 597 600 589 956 1219
mp 594 595 1220
intro 1221
mp 555 592 1222
= 131 96
imp 1224 83
all 1225
imp 1226 83
= 564 119
imp 1228 83
all 1229
imp 1230 83
imp 529 1231
imp 1227 1232
= 525 111
imp 1234 83
all 1235
imp 1236 83
+ 739 0
+ 111 8
= 1238 1239
imp 1240 83
all 1241
imp 1242 83
imp 92 1243
imp 1237 1244
all 1245
s 111
+ 1247 0
= 1248 96
imp 1249 83
all 1250
imp 1251 83
+ 1247 20
+ 1253 0
= 1254 119
imp 1255 83
all 1256
imp 1257 83
imp 92 1258
imp 1252 1259
all 1260
all 1261
spec 128 147 281
spec 1262 8 1263
spec 1246 9 1264
spec 1233 147 1265
mp 178 1266 281
mp 135 1267 281
mp 551 1223 1268
mp 544 545 1269
intro 1270
mp 523 537 1271
intro 1272
gen 1273
gen 1274
mp 236 281 1275
imp 105 83
= 10 96
imp 1278 83
all 1279
imp 1280 83
imp 1277 1281
spec 180 8 281
spec 1282 0 1283
+ 130 8
s 1285
+ 1286 0
= 1287 1285
imp 1288 83
all 1289
imp 1290 83
spec 143 10 281
+ 228 20
+ 1293 0
= 1294 1285
imp 1295 83
all 1296
imp 1297 83
= 1287 1293
imp 1299 83
all 1300
imp 1301 83
s 739
+ 1303 0
s 130
+ 1305 96
= 1304 1306
imp 1307 83
all 1308
imp 1309 83
+ 1306 0
= 1311 8
imp 1312 83
all 1313
imp 1314 83
= 1304 8
imp 1316 83
all 1317
imp 1318 83
imp 1315 1319
imp 1310 1320
+ 1247 96
s 1322
+ 1323 0
= 1324 20
imp 1325 83
all 1326
imp 1327 83
= 1324 8
imp 1329 83
all 1330
imp 1331 83
imp 92 1332
imp 1328 1333
all 1334
s 147
+ 1336 8
spec 109 241 281
spec 1335 1337 1338
spec 1321 10 1339
+ 241 1
= 1341 1337
spec 1300 1 281
+ 1286 1
= 1344 0
= 0 1293
= 1293 0
+ 391 598
+ 55 1348
+ 1349 857
+ 1348 422
= 1351 599
+ 195 598
+ 1353 861
= 1354 613
+ 55 1353
+ 1356 864
= 1357 618
imp 1355 1358
imp 330 1359
+ 622 598
+ 1361 869
= 1362 8
+ 55 1361
+ 1364 872
= 1365 337
imp 1363 1366
imp 330 1367
all 1368
+ 636 598
+ 1370 878
= 1371 8
+ 55 1370
+ 1373 881
= 1374 213
imp 1372 1375
imp 635 1376
all 1377
all 1378
+ 650 598
+ 1380 96
= 1381 8
+ 55 1380
+ 1383 460
= 1384 213
imp 1382 1385
imp 635 1386
all 1387
all 1388
all 1389
spec 670 1348 683
spec 1390 422 1391
spec 1379 54 1392
spec 1369 599 1393
spec 1360 0 1394
mp 330 1395 387
+ 51 598
+ 1397 327
= 1398 693
imp 1008 1399
imp 332 1400
= 1398 337
imp 1013 1402
imp 332 1403
all 1404
= 1398 213
imp 1013 1406
imp 342 1407
all 1408
all 1409
+ 1397 350
= 1411 213
imp 1024 1412
imp 342 1413
all 1414
all 1415
all 1416
spec 366 598 379
spec 1417 1 1418
spec 1410 54 1419
spec 1405 598 1420
spec 1401 8 1421
mp 332 1422 385
mp 1008 1423 1038
mp 1352 1396 1424
= 1336 1349
+ 421 1353
= 228 1427
+ 1427 0
= 1293 1429
imp 183 1430
imp 1428 1431
= 1305 8
= 1306 11
imp 909 1434
imp 1433 1435
all 1436
s 524
= 1438 8
+ 1438 20
= 1440 11
imp 183 1441
imp 1439 1442
all 1443
all 1444
spec 190 1336 281
spec 1445 8 1446
spec 1437 1349 1447
spec 1432 857 1448
= 228 0
+ 54 147
+ 54 9
= 1452 0
+ 749 603
+ 392 392
= 1455 1348
+ 609 609
= 1457 1353
+ 758 615
= 1459 1356
imp 1458 1460
imp 332 1461
+ 623 623
= 1463 8
+ 767 628
= 1465 337
imp 1464 1466
imp 332 1467
all 1468
+ 637 637
= 1470 8
+ 777 642
= 1472 213
imp 1471 1473
imp 342 1474
all 1475
all 1476
spec 792 392 793
spec 1477 54 1478
spec 1469 1348 1479
spec 1462 0 1480
mp 332 1481 385
+ 326 326
= 1483 1397
imp 691 1484
imp 445 1485
= 1483 449
imp 697 1487
imp 445 1488
all 1489
= 1483 213
imp 697 1491
imp 454 1492
all 1493
all 1494
spec 467 54 477
spec 1495 1 1496
spec 1490 598 1497
spec 1486 8 1498
mp 445 1499 482
mp 691 1500 720
mp 1456 1482 1501
= 1452 807
imp 325 1503
imp 806 1504
+ 54 130
= 1506 11
imp 727 1507
imp 398 1508
all 1509
spec 404 147 405
spec 1510 749 1511
spec 1505 603 1512
mp 804 1513 824
mp 724 1514 854
subst 1453 1454 1349 1502 1515
spec 193 147 281
subst 1450 1451 1349 1516 1517
mp 1426 1449 1518
mp 905 1519 947
subst 1347 1350 600 1425 1520
refl 1337
law 1522
subst 1346 1337 600 1521 1523
= 241 600
= 1286 1043
= 1344 1045
imp 486 1527
imp 1526 1528
= 1303 8
+ 1303 1
= 1531 11
imp 486 1532
imp 1530 1533
all 1534
= 1323 8
+ 1323 20
= 1537 11
imp 183 1538
imp 1536 1539
all 1540
all 1541
spec 190 241 281
spec 1542 1 1543
spec 1535 600 1544
spec 1529 957 1545
= 1286 0
+ 54 10
+ 54 1285
= 1549 0
= 10 1070
= 1285 0
= 1549 807
imp 1552 1553
imp 806 1554
= 739 0
+ 54 739
= 1557 11
imp 1556 1558
imp 398 1559
all 1560
spec 404 10 405
spec 1561 749 1562
spec 1555 1070 1563
mp 804 1564 824
+ 605 751
+ 604 750
= 1567 604
+ 611 755
= 1569 611
+ 616 759
= 1571 1072
imp 1570 1572
imp 332 1573
+ 625 764
= 1575 8
+ 629 768
= 1577 337
imp 1576 1578
imp 332 1579
all 1580
+ 639 774
= 1582 8
+ 643 778
= 1584 213
imp 1583 1585
imp 342 1586
all 1587
all 1588
+ 989 54
+ 1590 96
= 1591 8
+ 51 1590
+ 1593 350
= 1594 213
imp 1592 1595
imp 342 1596
all 1597
all 1598
all 1599
spec 366 604 379
spec 1600 750 1601
spec 1589 54 1602
spec 1581 604 1603
spec 1574 0 1604
mp 332 1605 385
+ 323 442
= 1607 323
imp 330 1608
imp 330 1609
= 1607 337
imp 336 1611
imp 330 1612
all 1613
= 1607 213
imp 336 1615
imp 635 1616
all 1617
all 1618
+ 323 460
= 1620 213
imp 349 1621
imp 635 1622
all 1623
all 1624
all 1625
spec 670 54 683
spec 1626 1 1627
spec 1619 54 1628
spec 1614 54 1629
spec 1610 8 1630
mp 330 1631 387
mp 330 1632 387
mp 1568 1606 1633
+ 391 611
= 130 1635
+ 1635 0
= 1285 1637
imp 88 1638
imp 1636 1639
= 1247 8
= 1253 11
imp 183 1642
imp 1641 1643
all 1644
all 1645
spec 190 9 281
spec 1646 0 1647
spec 743 605 1648
spec 1640 751 1649
mp 723 1650 951
mp 803 1651 851
subst 1552 1566 1070 1634 1652
mp 1551 1565 1653
subst 1550 1071 600 1095 1654
spec 193 10 281
subst 1547 1548 600 1655 1656
mp 1525 1546 1657
mp 1041 1658 1217
subst 1345 958 600 1040 1659
subst 1345 600 1337 1524 1660
mp 1342 1343 1661
intro 1662
mp 1302 1340 1663
+ 1305 0
= 1665 524
imp 1666 83
all 1667
imp 1668 83
+ 524 8
= 1311 1670
imp 1671 83
all 1672
imp 1673 83
imp 105 1674
imp 1669 1675
+ 1438 0
= 1677 1247
imp 1678 83
all 1679
imp 1680 83
+ 1440 0
+ 1247 8
= 1682 1683
imp 1684 83
all 1685
imp 1686 83
imp 92 1687
imp 1681 1688
all 1689
s 1247
+ 1691 0
= 1692 96
imp 1693 83
all 1694
imp 1695 83
+ 1691 20
+ 1697 0
= 1698 119
imp 1699 83
all 1700
imp 1701 83
imp 92 1702
imp 1696 1703
all 1704
all 1705
spec 128 1336 281
spec 1706 9 1707
spec 1690 8 1708
spec 1676 0 1709
mp 233 1710 281
mp 92 1711 281
mp 1298 1664 1712
mp 1291 1292 1713
intro 1714
mp 154 1284 1715
intro 1716
gen 1717
gen 1718
mp 239 281 1719
= 525 1286
imp 1721 83
all 1722
imp 1723 83
= 1287 524
imp 1725 83
all 1726
imp 1727 83
= 11 1303
imp 1729 83
all 1730
imp 1731 83
imp 1732 1547
imp 1319 1733
spec 173 241 281
spec 1734 130 1735
= 1677 1286
imp 1737 83
all 1738
imp 1739 83
imp 1740 83
= 1692 8
imp 1742 83
all 1743
imp 1744 83
imp 1745 83
= 11 1247
imp 1747 83
all 1748
imp 1749 83
imp 1746 1750
spec 226 130 281
spec 1751 241 1752
+ 96 1286
s 1754
+ 1755 0
= 1756 1754
imp 1757 83
all 1758
imp 1759 83
+ 20 241
spec 143 1761 281
+ 254 1438
+ 1763 0
= 1764 1754
imp 1765 83
all 1766
imp 1767 83
= 1756 1763
imp 1769 83
all 1770
imp 1771 83
+ 111 1303
s 1773
+ 1774 0
s 184
+ 1776 1691
= 1775 1777
imp 1778 83
all 1779
imp 1780 83
+ 1777 0
= 1782 8
imp 1783 83
all 1784
imp 1785 83
= 1775 8
imp 1787 83
all 1788
imp 1789 83
imp 1786 1790
imp 1781 1791
+ 203 1323
s 1793
+ 1794 0
= 1795 20
imp 1796 83
all 1797
imp 1798 83
= 1795 8
imp 1800 83
all 1801
imp 1802 83
imp 92 1803
imp 1799 1804
all 1805
+ 12 1305
s 1761
spec 109 1808 281
spec 1806 1807 1809
spec 1792 1761 1810
+ 1808 1
= 1812 1807
spec 1770 1 281
+ 1755 1
= 1815 0
s 598
+ 610 1817
+ 421 1818
+ 55 1819
= 0 1763
= 1763 0
+ 55 725
+ 391 613
+ 51 1824
+ 1823 1825
+ 725 1824
= 1827 1819
+ 610 623
+ 195 968
+ 1829 1830
+ 624 1817
+ 610 1832
= 1831 1833
+ 55 1829
+ 51 1830
+ 1835 1836
+ 55 1833
= 1837 1838
imp 1834 1839
imp 330 1840
+ 624 637
+ 622 978
+ 1842 1843
= 1844 8
+ 55 1842
+ 51 1843
+ 1846 1847
= 1848 337
imp 1845 1849
imp 330 1850
all 1851
+ 638 651
+ 636 990
+ 1853 1854
= 1855 8
+ 55 1853
+ 51 1854
+ 1857 1858
= 1859 213
imp 1856 1860
imp 635 1861
all 1862
all 1863
* 1 202
+ 1865 54
+ 989 1866
+ 1867 96
= 1868 8
+ 55 1867
+ 1870 460
= 1871 213
imp 1869 1872
imp 635 1873
all 1874
all 1875
all 1876
spec 670 725 683
spec 1877 1824 1878
spec 1864 54 1879
spec 1852 1819 1880
spec 1841 0 1881
mp 330 1882 387
+ 609 613
= 1884 1818
+ 623 968
= 1886 1832
+ 51 968
+ 628 1888
+ 55 1832
= 1889 1890
imp 1887 1891
imp 330 1892
+ 637 978
= 1894 8
+ 51 978
+ 642 1896
= 1897 337
imp 1895 1898
imp 330 1899
all 1900
+ 651 990
= 1902 8
+ 51 990
+ 654 1904
= 1905 213
imp 1903 1906
imp 635 1907
all 1908
all 1909
+ 1866 96
= 1911 8
+ 55 1866
+ 1913 460
= 1914 213
imp 1912 1915
imp 635 1916
all 1917
all 1918
all 1919
spec 670 609 683
spec 1920 613 1921
spec 1910 54 1922
spec 1901 1818 1923
spec 1893 8 1924
mp 330 1925 387
+ 54 598
= 1927 1817
+ 326 693
+ 55 1817
= 1929 1930
imp 1928 1931
imp 332 1932
= 1927 8
= 1929 337
imp 1934 1935
imp 332 1936
all 1937
= 1929 213
imp 1934 1939
imp 342 1940
all 1941
all 1942
spec 357 598 380
spec 1943 54 1944
spec 1938 1817 1945
spec 1933 20 1946
mp 332 1947 385
= 1927 0
+ 598 54
= 1950 0
s 1007
= 1952 147
refl 1952
law 1954
subst 1953 1007 598 1038 1955
addS 598 1
law 1957
subst 1951 1952 1817 1956 1958
+ 0 54
= 192 1960
spec 18 54 281
spec 1961 598 1962
subst 1949 1950 1817 1959 1963
mp 1928 1948 1964
mp 1885 1926 1965
mp 1828 1883 1966
= 1305 1825
= 12 1823
+ 421 1829
= 254 1970
= 1438 0
+ 1970 0
= 1763 1973
imp 1972 1974
imp 1971 1975
= 1776 8
= 1691 0
= 1777 11
imp 1978 1979
imp 1977 1980
all 1981
s 206
= 1983 8
+ 1983 20
= 1985 11
imp 183 1986
imp 1984 1987
all 1988
all 1989
spec 190 12 281
spec 1990 1305 1991
spec 1982 1823 1992
spec 1976 1825 1993
= 254 0
+ 54 11
+ 54 21
= 1997 0
+ 51 805
+ 55 826
+ 1999 2000
+ 805 826
= 2002 725
+ 195 623
+ 610 764
+ 2004 2005
= 2006 1829
+ 51 2004
+ 55 2005
+ 2008 2009
= 2010 1835
imp 2007 2011
imp 332 2012
+ 622 637
+ 624 774
+ 2014 2015
= 2016 8
+ 51 2014
+ 55 2015
+ 2018 2019
= 2020 337
imp 2017 2021
imp 332 2022
all 2023
+ 636 651
+ 650 1
+ 638 2026
+ 2025 2027
= 2028 8
+ 51 2025
+ 55 2027
+ 2030 2031
= 2032 213
imp 2029 2033
imp 342 2034
all 2035
all 2036
+ 650 1866
+ 2038 96
= 2039 8
+ 51 2038
+ 2041 350
= 2042 213
imp 2040 2043
imp 342 2044
all 2045
all 2046
all 2047
spec 366 805 379
spec 2048 826 2049
spec 2037 54 2050
spec 2024 725 2051
spec 2013 0 2052
mp 332 2053 385
= 765 623
= 769 628
imp 2055 2056
imp 332 2057
= 779 337
imp 776 2059
imp 332 2060
all 2061
+ 651 2026
= 2063 8
+ 55 2026
+ 785 2065
= 2066 213
imp 2064 2067
imp 342 2068
all 2069
all 2070
+ 51 1866
+ 2072 350
= 2073 213
imp 1912 2074
imp 342 2075
all 2076
all 2077
all 2078
spec 366 609 379
spec 2079 755 2080
spec 2071 54 2081
spec 2062 609 2082
spec 2058 8 2083
mp 332 2084 385
spec 448 20 480
mp 445 2086 482
mp 330 2087 387
mp 757 2085 2088
mp 2003 2054 2089
= 11 2000
= 54 1999
+ 391 2004
= 54 2093
= 21 0
+ 2093 0
= 1997 2096
imp 2095 2097
imp 2094 2098
= 184 0
+ 54 184
= 2101 11
imp 2100 2102
imp 398 2103
all 2104
spec 404 11 405
spec 2105 1999 2106
spec 2099 2000 2107
spec 413 805 415
= 54 609
spec 815 609 821
= 54 816
imp 410 2112
+ 636 0
= 8 2114
imp 88 2115
all 2116
spec 200 20 281
spec 2117 54 2118
spec 2113 54 2119
mp 409 2120 418
mp 2110 2111 2121
mp 806 2109 2122
mp 2092 2108 2123
+ 51 826
+ 391 755
+ 55 2126
+ 2125 2127
+ 826 2126
= 2129 826
+ 195 764
+ 2005 2131
= 2132 2005
+ 51 2005
+ 55 2131
+ 2134 2135
= 2136 2009
imp 2133 2137
imp 332 2138
+ 622 774
+ 2015 2140
= 2141 8
+ 51 2015
+ 55 2140
+ 2143 2144
= 2145 337
imp 2142 2146
imp 332 2147
all 2148
+ 636 2026
+ 2027 2150
= 2151 8
+ 51 2027
+ 55 2150
+ 2153 2154
= 2155 213
imp 2152 2156
imp 342 2157
all 2158
all 2159
+ 1865 1
+ 989 2161
+ 2162 96
= 2163 8
+ 51 2162
+ 2165 350
= 2166 213
imp 2164 2167
imp 342 2168
all 2169
all 2170
all 2171
spec 366 826 379
spec 2172 2126 2173
spec 2160 54 2174
spec 2149 826 2175
spec 2139 0 2176
mp 332 2177 385
+ 755 755
= 2179 755
+ 764 764
= 2181 764
+ 768 972
= 2183 768
imp 2182 2184
imp 330 2185
+ 774 774
= 2187 8
+ 778 982
= 2189 337
imp 2188 2190
imp 330 2191
all 2192
+ 2026 2026
= 2194 8
+ 51 2026
+ 2065 2196
= 2197 213
imp 2195 2198
imp 635 2199
all 2200
all 2201
+ 2161 96
= 2203 8
+ 55 2161
+ 2205 460
= 2206 213
imp 2204 2207
imp 635 2208
all 2209
all 2210
all 2211
spec 670 755 683
spec 2212 755 2213
spec 2202 54 2214
spec 2193 755 2215
spec 2186 8 2216
mp 330 2217 387
+ 442 442
= 2219 442
imp 445 2220
imp 445 2221
= 444 8
= 2219 449
imp 2223 2224
imp 445 2225
all 2226
= 2219 213
imp 2223 2228
imp 454 2229
all 2230
all 2231
+ 442 460
= 2233 213
imp 1167 2234
imp 454 2235
all 2236
all 2237
all 2238
spec 475 1 476
spec 2239 1 2240
spec 2232 1 2241
spec 2227 1 2242
spec 2222 20 2243
mp 445 2244 482
mp 445 2245 482
mp 2180 2218 2246
mp 2130 2178 2247
= 0 2127
= 8 2125
+ 391 2005
= 20 2251
+ 2251 0
= 21 2253
imp 88 2254
imp 2252 2255
spec 1197 0 1198
spec 188 2125 2257
spec 2256 2127 2258
= 0 2251
= 2251 0
+ 1 826
+ 1 2005
= 2263 5
= 2005 0
+ 20 764
= 2266 28
= 764 0
= 764 2
spec 52 20 281
refl 755
law 2271
subst 2269 195 1 2270 2272
subst 2268 444 1 834 2273
refl 830
law 2275
subst 2267 755 1 2274 2276
+ 0 764
= 2005 2278
refl 826
law 2280
subst 2279 421 8 931 2281
subst 2265 830 927 2277 2282
subst 2265 927 8 929 2283
refl 2262
law 2285
subst 2264 826 8 2284 2286
+ 0 2005
= 2251 2288
refl 2125
law 2290
subst 2289 51 1 941 2291
subst 2261 2262 921 2287 2292
subst 2261 921 8 922 2293
subst 2260 2125 8 2294 2291
mp 2250 2259 2295
+ 421 2131
= 0 2297
= 2297 0
+ 0 2126
+ 8 2131
= 2301 11
= 2131 0
+ 1 755
+ 1 764
= 2305 5
refl 2304
law 2307
subst 2306 755 1 2274 2308
= 2131 2278
refl 2126
law 2311
subst 2310 391 1 836 2312
subst 2303 2304 444 2309 2313
subst 2303 444 1 834 2314
refl 2300
law 2316
subst 2302 2126 1 2315 2317
+ 0 2131
= 2297 2319
refl 2127
law 2321
subst 2320 55 0 428 2322
subst 2299 2300 2 2318 2323
subst 2299 2 0 426 2324
subst 2298 2127 0 2325 2322
mp 2249 2296 2326
subst 2095 2128 2000 2248 2327
mp 2091 2124 2328
subst 1998 2001 1823 2090 2329
spec 193 11 281
subst 1995 1996 1823 2330 2331
mp 1969 1994 2332
+ 54 524
= 2334 0
+ 51 1635
+ 1999 2336
+ 805 1635
= 2338 1824
+ 195 625
+ 2004 2340
= 2341 1830
+ 51 2340
+ 2008 2343
= 2344 1836
imp 2342 2345
imp 445 2346
+ 622 639
+ 2014 2348
= 2349 8
+ 51 2348
+ 2018 2351
= 2352 449
imp 2350 2353
imp 445 2354
all 2355
+ 636 1590
+ 2025 2357
= 2358 8
+ 51 2357
+ 2030 2360
= 2361 213
imp 2359 2362
imp 454 2363
all 2364
all 2365
+ 2041 460
= 2367 213
imp 2040 2368
imp 454 2369
all 2370
all 2371
all 2372
spec 475 805 476
spec 2373 1635 2374
spec 2366 1 2375
spec 2356 1824 2376
spec 2347 0 2377
mp 445 2378 482
= 626 968
+ 767 629
= 2381 1888
imp 2380 2382
imp 445 2383
+ 777 643
= 2385 449
imp 641 2386
imp 445 2387
all 2388
+ 651 1590
= 2390 8
+ 785 1593
= 2392 213
imp 2391 2393
imp 454 2394
all 2395
all 2396
+ 2072 460
= 2398 213
imp 1912 2399
imp 454 2400
all 2401
all 2402
all 2403
spec 475 609 476
spec 2404 611 2405
spec 2397 1 2406
spec 2389 613 2407
spec 2384 8 2408
mp 445 2409 482
spec 696 20 709
mp 332 2411 385
mp 691 2412 720
mp 614 2410 2413
mp 2339 2379 2414
= 130 2336
= 2334 2096
imp 733 2417
imp 2094 2418
= 1247 0
+ 54 1247
= 2421 11
imp 2420 2422
imp 398 2423
all 2424
spec 404 130 405
spec 2425 1999 2426
spec 2419 2336 2427
mp 2092 2428 2123
= 348 0
+ 51 918
+ 1999 2431
+ 805 918
= 2433 1635
+ 195 869
+ 2004 2435
= 2436 2340
+ 51 2435
+ 2008 2438
= 2439 2343
imp 2437 2440
imp 445 2441
+ 622 878
+ 2014 2443
= 2444 8
+ 51 2443
+ 2018 2446
= 2447 449
imp 2445 2448
imp 445 2449
all 2450
+ 636 1135
+ 2025 2452
= 2453 8
+ 51 2452
+ 2030 2455
= 2456 213
imp 2454 2457
imp 454 2458
all 2459
all 2460
spec 2373 918 2374
spec 2461 1 2462
spec 2451 1635 2463
spec 2442 0 2464
mp 445 2465 482
= 870 625
= 873 629
imp 2467 2468
imp 445 2469
= 882 449
imp 880 2471
imp 445 2472
all 2473
+ 651 1135
= 2475 8
+ 785 1138
= 2477 213
imp 2476 2478
imp 454 2479
all 2480
all 2481
spec 2404 861 2405
spec 2482 1 2483
spec 2474 611 2484
spec 2470 8 2485
mp 445 2486 482
spec 335 20 383
mp 332 2488 385
mp 330 2489 387
mp 863 2487 2490
mp 2434 2466 2491
= 20 2431
= 348 2096
imp 909 2494
imp 2094 2495
= 111 0
+ 54 111
= 2498 11
imp 2497 2499
imp 398 2500
all 2501
spec 404 20 405
spec 2502 1999 2503
spec 2496 2431 2504
mp 2092 2505 2123
+ 391 2435
= 0 2507
= 2507 0
+ 1 20
spec 6 20 281
+ 1 918
+ 1 2435
= 2513 5
= 2435 0
+ 1 869
= 2516 5
= 869 0
+ 20 1
add0 20
law 2520
= 869 2
spec 56 20 281
refl 861
law 2524
subst 2522 610 20 2523 2525
subst 2518 2519 20 2521 2526
refl 924
law 2528
subst 2517 861 20 2527 2529
+ 0 869
= 2435 2531
refl 918
law 2533
subst 2532 391 1 836 2534
subst 2515 924 2510 2530 2535
subst 2515 2510 20 2511 2536
refl 2512
law 2538
subst 2514 918 20 2537 2539
+ 0 2435
= 2507 2541
refl 2431
law 2543
subst 2542 51 1 941 2544
subst 2509 2512 2510 2540 2545
subst 2509 2510 20 2511 2546
subst 2508 2431 20 2547 2544
mp 2493 2506 2548
subst 2430 2432 2336 2492 2549
spec 193 20 281
subst 733 399 2336 2550 2551
mp 2416 2429 2552
subst 2335 2337 1825 2415 2553
spec 193 130 281
subst 1972 1506 1825 2554 2555
mp 1968 2333 2556
subst 1822 1826 1820 1967 2557
refl 1807
law 2559
subst 1821 1807 1820 2558 2560
+ 51 2126
+ 1820 2562
+ 1819 2126
= 2564 1819
+ 1833 2131
= 2566 1833
+ 51 2131
+ 1838 2568
= 2569 1838
imp 2567 2570
imp 330 2571
+ 638 1817
+ 624 2573
+ 2574 2140
= 2575 8
+ 55 2574
+ 51 2140
+ 2577 2578
= 2579 337
imp 2576 2580
imp 330 2581
all 2582
+ 989 1817
+ 638 2584
+ 2585 2150
= 2586 8
+ 55 2585
+ 51 2150
+ 2588 2589
= 2590 213
imp 2587 2591
imp 635 2592
all 2593
all 2594
* 54 202
+ 2596 1817
+ 989 2597
+ 2598 96
= 2599 8
+ 55 2598
+ 2601 460
= 2602 213
imp 2600 2603
imp 635 2604
all 2605
all 2606
all 2607
spec 670 1819 683
spec 2608 2126 2609
spec 2595 54 2610
spec 2583 1819 2611
spec 2572 0 2612
mp 330 2613 387
+ 1818 755
= 2615 1818
+ 1832 764
= 2617 1832
+ 1890 972
= 2619 1890
imp 2618 2620
imp 330 2621
+ 2573 774
= 2623 8
+ 55 2573
+ 2625 982
= 2626 337
imp 2624 2627
imp 330 2628
all 2629
+ 2584 2026
= 2631 8
+ 55 2584
+ 2633 2196
= 2634 213
imp 2632 2635
imp 635 2636
all 2637
all 2638
+ 2597 96
= 2640 8
+ 55 2597
+ 2642 460
= 2643 213
imp 2641 2644
imp 635 2645
all 2646
all 2647
all 2648
spec 670 1818 683
spec 2649 755 2650
spec 2639 54 2651
spec 2630 1818 2652
spec 2622 8 2653
mp 330 2654 387
+ 1817 1
= 2656 1817
+ 1930 442
= 2658 1930
imp 2657 2659
imp 330 2660
= 2656 8
= 2658 337
imp 2662 2663
imp 330 2664
all 2665
= 2658 213
imp 2662 2667
imp 635 2668
all 2669
all 2670
+ 1817 96
= 2672 8
+ 1930 460
= 2674 213
imp 2673 2675
imp 635 2676
all 2677
all 2678
all 2679
spec 670 1817 683
spec 2680 1 2681
spec 2671 54 2682
spec 2666 1817 2683
spec 2661 20 2684
mp 330 2685 387
spec 3 1817 281
mp 2657 2686 2687
mp 2616 2655 2688
mp 2565 2614 2689
= 1 2562
= 1808 1820
+ 421 1833
= 1755 2693
+ 2693 0
= 1815 2695
imp 486 2696
imp 2694 2697
= 1774 8
+ 1774 1
= 2700 11
imp 486 2701
imp 2699 2702
all 2703
= 1794 8
+ 1794 20
= 2706 11
imp 183 2707
imp 2705 2708
all 2709
all 2710
spec 190 1808 281
spec 2711 1 2712
spec 2704 1820 2713
spec 2698 2562 2714
= 1755 0
+ 54 1761
+ 54 1754
= 2718 0
+ 55 1043
+ 1999 2720
+ 805 1043
= 2722 1819
+ 610 968
+ 2004 2724
= 2725 1833
+ 55 2724
+ 2008 2727
= 2728 1838
imp 2726 2729
imp 332 2730
+ 624 978
+ 2014 2732
= 2733 8
+ 55 2732
+ 2018 2735
= 2736 337
imp 2734 2737
imp 332 2738
all 2739
+ 638 990
+ 2025 2741
= 2742 8
+ 55 2741
+ 2030 2744
= 2745 213
imp 2743 2746
imp 342 2747
all 2748
all 2749
spec 2048 1043 2049
spec 2750 54 2751
spec 2740 1819 2752
spec 2731 0 2753
mp 332 2754 385
+ 767 971
= 2756 1890
imp 1887 2757
imp 332 2758
+ 777 981
= 2760 337
imp 1895 2761
imp 332 2762
all 2763
+ 785 993
= 2765 213
imp 1903 2766
imp 342 2767
all 2768
all 2769
spec 2079 613 2080
spec 2770 54 2771
spec 2764 1818 2772
spec 2759 8 2773
mp 332 2774 385
mp 1885 2775 1965
mp 2723 2755 2776
= 1761 2720
= 1754 0
= 2718 2096
imp 2779 2780
imp 2094 2781
= 1773 0
+ 54 1773
= 2784 11
imp 2783 2785
imp 398 2786
all 2787
spec 404 1761 405
spec 2788 1999 2789
spec 2782 2720 2790
mp 2092 2791 2123
+ 55 1427
+ 2431 2793
+ 918 1427
= 2795 1043
+ 610 1361
+ 2435 2797
= 2798 2724
+ 55 2797
+ 2438 2800
= 2801 2727
imp 2799 2802
imp 332 2803
+ 624 1370
+ 2443 2805
= 2806 8
+ 55 2805
+ 2446 2808
= 2809 337
imp 2807 2810
imp 332 2811
all 2812
+ 638 1380
+ 2452 2814
= 2815 8
+ 55 2814
+ 2455 2817
= 2818 213
imp 2816 2819
imp 342 2820
all 2821
all 2822
+ 2596 1
+ 650 2824
+ 2825 96
= 2826 8
+ 51 2825
+ 2828 350
= 2829 213
imp 2827 2830
imp 342 2831
all 2832
all 2833
all 2834
spec 366 918 379
spec 2835 1427 2836
spec 2823 54 2837
spec 2813 1043 2838
spec 2804 0 2839
mp 332 2840 385
+ 861 1353
= 2842 613
+ 869 1361
= 2844 968
+ 872 1364
= 2846 971
imp 2845 2847
imp 332 2848
+ 878 1370
= 2850 8
+ 881 1373
= 2852 337
imp 2851 2853
imp 332 2854
all 2855
+ 1135 1380
= 2857 8
+ 1138 1383
= 2859 213
imp 2858 2860
imp 342 2861
all 2862
all 2863
+ 2824 96
= 2865 8
+ 51 2824
+ 2867 350
= 2868 213
imp 2866 2869
imp 342 2870
all 2871
all 2872
all 2873
spec 366 861 379
spec 2874 1353 2875
spec 2864 54 2876
spec 2856 613 2877
spec 2849 8 2878
mp 332 2879 385
+ 1 598
= 2881 598
+ 327 1397
= 2883 693
imp 2882 2884
imp 330 2885
= 2881 8
= 2883 337
imp 2887 2888
imp 330 2889
all 2890
= 2883 213
imp 2887 2892
imp 635 2893
all 2894
all 2895
spec 1174 598 1175
spec 2896 54 2897
spec 2891 598 2898
spec 2886 20 2899
mp 330 2900 387
spec 6 598 281
mp 2882 2901 2902
mp 2843 2880 2903
mp 2796 2841 2904
= 241 2793
= 96 2507
+ 2507 0
= 1754 2908
imp 1547 2909
imp 2907 2910
= 1303 0
= 1773 11
imp 2912 2913
imp 1192 2914
all 2915
= 203 8
+ 203 20
= 2918 11
imp 183 2919
imp 2917 2920
all 2921
all 2922
spec 190 20 281
spec 2923 241 2924
spec 2916 2431 2925
spec 2911 2793 2926
mp 2493 2927 2548
+ 1999 1823
+ 805 725
= 2930 1427
+ 2004 1829
= 2932 2797
+ 2008 1835
= 2934 2800
imp 2933 2935
imp 332 2936
+ 2014 1842
= 2938 8
+ 2018 1846
= 2940 337
imp 2939 2941
imp 332 2942
all 2943
+ 2025 1853
= 2945 8
+ 2030 1857
= 2947 213
imp 2946 2948
imp 342 2949
all 2950
all 2951
spec 2048 725 2049
spec 2952 54 2953
spec 2944 1427 2954
spec 2937 0 2955
mp 332 2956 385
= 1463 1361
= 1465 1364
imp 2958 2959
imp 332 2960
= 1472 337
imp 1471 2962
imp 332 2963
all 2964
+ 651 651
= 2966 8
+ 785 654
= 2968 213
imp 2967 2969
imp 342 2970
all 2971
all 2972
spec 2079 609 2080
spec 2973 54 2974
spec 2965 1353 2975
spec 2961 8 2976
mp 332 2977 385
spec 1486 20 1498
mp 445 2979 482
mp 691 2980 720
mp 1458 2978 2981
mp 2931 2957 2982
= 10 1823
= 1549 2096
imp 1552 2985
imp 2094 2986
spec 1561 1999 1562
spec 2987 1823 2988
mp 2092 2989 2123
+ 51 725
+ 2991 2127
+ 725 2126
= 2993 725
+ 1829 2131
= 2995 1829
+ 51 1829
+ 2997 2135
= 2998 1835
imp 2996 2999
imp 332 3000
+ 1842 2140
= 3002 8
+ 51 1842
+ 3004 2144
= 3005 337
imp 3003 3006
imp 332 3007
all 3008
+ 1853 2150
= 3010 8
+ 51 1853
+ 3012 2154
= 3013 213
imp 3011 3014
imp 342 3015
all 3016
all 3017
+ 51 1867
+ 3019 350
= 3020 213
imp 1869 3021
imp 342 3022
all 3023
all 3024
all 3025
spec 366 725 379
spec 3026 2126 3027
spec 3018 54 3028
spec 3009 725 3029
spec 3001 0 3030
mp 332 3031 385
+ 628 972
= 3033 628
imp 2055 3034
imp 330 3035
+ 642 982
= 3037 337
imp 776 3038
imp 330 3039
all 3040
+ 654 2196
= 3042 213
imp 2064 3043
imp 635 3044
all 3045
all 3046
spec 1920 755 1921
spec 3047 54 3048
spec 3041 609 3049
spec 3036 8 3050
mp 330 3051 387
mp 757 3052 2088
mp 2994 3032 3053
= 9 2991
+ 391 1829
= 130 3056
+ 3056 0
= 1285 3058
imp 88 3059
imp 3057 3060
spec 743 2991 1648
spec 3061 2127 3062
+ 1999 2125
+ 2008 2134
= 3065 2997
imp 2007 3066
imp 445 3067
+ 2018 2143
= 3069 449
imp 2017 3070
imp 445 3071
all 3072
+ 2030 2153
= 3074 213
imp 2029 3075
imp 454 3076
all 3077
all 3078
spec 2373 826 2374
spec 3079 1 3080
spec 3073 725 3081
spec 3068 0 3082
mp 445 3083 482
mp 2003 3084 2089
= 399 2096
imp 183 3086
imp 2094 3087
spec 913 1999 914
spec 3088 2125 3089
mp 2092 3090 2123
mp 2250 3091 2295
subst 856 3064 2991 3085 3092
subst 727 321 2991 3093 950
mp 3055 3063 3094
mp 2249 3095 2326
subst 1552 2992 1823 3054 3096
mp 2984 2990 3097
subst 1550 2929 2793 2983 3098
subst 1547 1548 2793 3099 1656
mp 2906 2928 3100
subst 2779 2794 2720 2905 3101
mp 2778 2792 3102
subst 2719 2721 1820 2777 3103
spec 193 1761 281
subst 2716 2717 1820 3104 3105
mp 2692 2715 3106
= 1 2126
spec 500 2126 501
= 1 755
spec 1213 755 1214
= 1 816
imp 486 3112
spec 2117 1 2118
spec 3113 1 3114
mp 498 3115 504
mp 3110 3111 3116
mp 3108 3109 3117
mp 2691 3107 3118
subst 1816 2563 1820 2690 3119
subst 1816 1820 1807 2561 3120
mp 1813 1814 3121
intro 3122
mp 1772 1811 3123
+ 254 0
= 3125 96
imp 3126 83
all 3127
imp 3128 83
+ 1776 0
= 3130 111
imp 3131 83
all 3132
imp 3133 83
= 1782 1239
imp 3135 83
all 3136
imp 3137 83
imp 1745 3138
imp 3134 3139
+ 1983 0
= 3141 203
imp 3142 83
all 3143
imp 3144 83
+ 1985 0
+ 203 8
= 3146 3147
imp 3148 83
all 3149
imp 3150 83
imp 92 3151
imp 3145 3152
all 3153
+ 203 111
s 3155
+ 3156 0
= 3157 96
imp 3158 83
all 3159
imp 3160 83
+ 3156 20
+ 3162 0
= 3163 119
imp 3164 83
all 3165
imp 3166 83
imp 92 3167
imp 3161 3168
all 3169
all 3170
spec 128 12 281
spec 3171 20 3172
spec 3154 1305 3173
spec 3140 241 3174
= 3130 8
imp 3176 83
all 3177
imp 3178 83
imp 1995 3179
spec 94 12 281
spec 3180 20 3181
mp 240 3182 281
mp 3129 3175 3183
mp 1740 3184 281
mp 1768 3124 3185
mp 1760 1762 3186
intro 3187
mp 1741 1753 3188
mp 1728 1736 3189
s 1286
+ 3191 0
= 3192 524
imp 3193 83
all 3194
imp 3195 83
imp 3196 83
s 1303
+ 3198 0
= 3199 8
imp 3200 83
all 3201
imp 3202 83
imp 3203 83
imp 3204 1732
spec 226 241 281
spec 3205 130 3206
+ 254 524
s 3208
+ 3209 0
= 3210 3208
imp 3211 83
all 3212
imp 3213 83
+ 12 130
spec 143 3215 281
+ 96 3191
+ 3217 0
= 3218 3208
imp 3219 83
all 3220
imp 3221 83
= 3210 3217
imp 3223 83
all 3224
imp 3225 83
+ 1776 1247
s 3227
+ 3228 0
+ 111 3198
= 3229 3230
imp 3231 83
all 3232
imp 3233 83
+ 3230 0
= 3235 8
imp 3236 83
all 3237
imp 3238 83
= 3229 8
imp 3240 83
all 3241
imp 3242 83
imp 3239 3243
imp 3234 3244
s 203
+ 1983 3246
s 3247
+ 3248 0
= 3249 20
imp 3250 83
all 3251
imp 3252 83
= 3249 8
imp 3254 83
all 3255
imp 3256 83
imp 92 3257
imp 3253 3258
all 3259
s 241
+ 20 3261
s 3215
spec 109 3263 281
spec 3260 3262 3264
spec 3245 3215 3265
+ 3263 1
= 3267 3262
spec 3224 1 281
+ 3209 1
= 3270 0
= 0 3217
= 3217 0
+ 195 1817
+ 421 3274
+ 55 3275
+ 2431 3276
+ 918 3275
= 3278 1819
+ 622 1817
+ 610 3280
+ 2435 3281
= 3282 1833
+ 55 3281
+ 2438 3284
= 3285 1838
imp 3283 3286
imp 332 3287
+ 636 1817
+ 624 3289
+ 2443 3290
= 3291 8
+ 55 3290
+ 2446 3293
= 3294 337
imp 3292 3295
imp 332 3296
all 3297
+ 650 1817
+ 638 3299
+ 2452 3300
= 3301 8
+ 55 3300
+ 2455 3303
= 3304 213
imp 3302 3305
imp 342 3306
all 3307
all 3308
spec 2835 3275 2836
spec 3309 54 3310
spec 3298 1819 3311
spec 3288 0 3312
mp 332 3313 385
+ 861 3274
= 3315 1818
+ 869 3280
= 3317 1832
+ 55 3280
+ 872 3319
= 3320 1890
imp 3318 3321
imp 332 3322
+ 878 3289
= 3324 8
+ 55 3289
+ 881 3326
= 3327 337
imp 3325 3328
imp 332 3329
all 3330
+ 1135 3299
= 3332 8
+ 55 3299
+ 1138 3334
= 3335 213
imp 3333 3336
imp 342 3337
all 3338
all 3339
spec 2874 3274 2875
spec 3340 54 3341
spec 3331 1818 3342
spec 3323 8 3343
mp 332 3344 385
+ 1 1817
= 3346 1817
+ 51 1817
+ 327 3348
= 3349 1930
imp 3347 3350
imp 330 3351
= 3346 8
= 3349 337
imp 3353 3354
imp 330 3355
all 3356
= 3349 213
imp 3353 3358
imp 635 3359
all 3360
all 3361
spec 1174 1817 1175
spec 3362 54 3363
spec 3357 1817 3364
spec 3352 20 3365
mp 330 3366 387
spec 6 1817 281
mp 3347 3367 3368
mp 3316 3345 3369
mp 3279 3314 3370
= 3261 3276
= 3191 0
= 3217 2908
imp 3373 3374
imp 2907 3375
= 3198 0
= 3230 11
imp 3377 3378
imp 1192 3379
all 3380
spec 2923 3261 2924
spec 3381 2431 3382
spec 3376 3276 3383
mp 2493 3384 2548
+ 54 241
+ 54 1286
= 3387 0
+ 1999 2793
+ 805 1427
= 3390 3275
+ 2004 2797
= 3392 3281
+ 2008 2800
= 3394 3284
imp 3393 3395
imp 332 3396
+ 2014 2805
= 3398 8
+ 2018 2808
= 3400 337
imp 3399 3401
imp 332 3402
all 3403
+ 2025 2814
= 3405 8
+ 2030 2817
= 3407 213
imp 3406 3408
imp 342 3409
all 3410
all 3411
spec 2048 1427 2049
spec 3412 54 3413
spec 3404 3275 3414
spec 3397 0 3415
mp 332 3416 385
+ 609 1353
= 3418 3274
+ 623 1361
= 3420 3280
+ 767 1364
= 3422 3319
imp 3421 3423
imp 332 3424
+ 637 1370
= 3426 8
+ 777 1373
= 3428 337
imp 3427 3429
imp 332 3430
all 3431
+ 651 1380
= 3433 8
+ 785 1383
= 3435 213
imp 3434 3436
imp 342 3437
all 3438
all 3439
spec 2079 1353 2080
spec 3440 54 3441
spec 3432 3274 3442
spec 3425 8 3443
mp 332 3444 385
+ 326 1397
= 3446 3348
imp 1928 3447
imp 445 3448
= 3446 449
imp 1934 3450
imp 445 3451
all 3452
= 3446 213
imp 1934 3454
imp 454 3455
all 3456
all 3457
spec 467 598 477
spec 3458 1 3459
spec 3453 1817 3460
spec 3449 20 3461
mp 445 3462 482
mp 1928 3463 1964
mp 3419 3445 3464
mp 3391 3417 3465
= 3387 2096
imp 1547 3467
imp 2094 3468
+ 54 1303
= 3470 11
imp 2912 3471
imp 398 3472
all 3473
spec 404 241 405
spec 3474 1999 3475
spec 3469 2793 3476
mp 2092 3477 2123
mp 2906 3478 3100
subst 3388 3389 3276 3466 3479
spec 193 241 281
subst 3373 3386 3276 3480 3481
mp 3372 3385 3482
subst 3273 3277 1820 3371 3483
refl 3262
law 3485
subst 3272 3262 1820 3484 3486
= 3263 1820
= 3209 2693
= 3270 2695
imp 486 3490
imp 3489 3491
= 3228 8
+ 3228 1
= 3494 11
imp 486 3495
imp 3493 3496
all 3497
= 3248 8
+ 3248 20
= 3500 11
imp 183 3501
imp 3499 3502
all 3503
all 3504
spec 190 3263 281
spec 3505 1 3506
spec 3498 1820 3507
spec 3492 2562 3508
= 3209 0
+ 54 3215
+ 54 3208
= 3512 0
= 3215 2720
= 3208 0
= 3512 2096
imp 3515 3516
imp 2094 3517
= 3227 0
+ 54 3227
= 3520 11
imp 3519 3521
imp 398 3522
all 3523
spec 404 3215 405
spec 3524 1999 3525
spec 3518 2720 3526
mp 2092 3527 2123
+ 1823 2336
+ 725 1635
= 3530 1043
+ 1829 2340
= 3532 2724
+ 1835 2343
= 3534 2727
imp 3533 3535
imp 330 3536
+ 1842 2348
= 3538 8
+ 1846 2351
= 3540 337
imp 3539 3541
imp 330 3542
all 3543
+ 1853 2357
= 3545 8
+ 1857 2360
= 3547 213
imp 3546 3548
imp 635 3549
all 3550
all 3551
spec 1877 1635 1878
spec 3552 54 3553
spec 3544 1043 3554
spec 3537 0 3555
mp 330 3556 387
= 630 971
imp 2380 3558
imp 330 3559
= 644 337
imp 641 3561
imp 330 3562
all 3563
+ 654 1593
= 3565 213
imp 2391 3566
imp 635 3567
all 3568
all 3569
spec 1920 611 1921
spec 3570 54 3571
spec 3564 613 3572
spec 3560 8 3573
mp 330 3574 387
mp 614 3575 2413
mp 3531 3557 3576
= 3208 1973
imp 733 3578
imp 1971 3579
= 3227 11
imp 2420 3581
imp 1977 3582
all 3583
spec 1990 130 1991
spec 3584 1823 3585
spec 3580 2336 3586
mp 1969 3587 2332
mp 2416 3588 2552
subst 3515 3529 2720 3577 3589
mp 3514 3528 3590
subst 3513 2721 1820 2777 3591
spec 193 3215 281
subst 3510 3511 1820 3592 3593
mp 3488 3509 3594
mp 2691 3595 3118
subst 3271 2563 1820 2690 3596
subst 3271 1820 3262 3487 3597
mp 3268 3269 3598
intro 3599
mp 3226 3266 3600
= 97 254
imp 3602 83
all 3603
imp 3604 83
= 112 1776
imp 3606 83
all 3607
imp 3608 83
+ 1776 8
= 3235 3610
imp 3611 83
all 3612
imp 3613 83
imp 3203 3614
imp 3609 3615
+ 203 0
= 3617 1983
imp 3618 83
all 3619
imp 3620 83
+ 2918 0
+ 1983 8
= 3622 3623
imp 3624 83
all 3625
imp 3626 83
imp 92 3627
imp 3621 3628
all 3629
+ 202 0
= 3631 96
imp 3632 83
all 3633
imp 3634 83
+ 202 20
+ 3636 0
= 3637 119
imp 3638 83
all 3639
imp 3640 83
imp 92 3641
imp 3635 3642
all 3643
all 3644
spec 128 20 281
spec 3645 12 3646
spec 3630 3261 3647
spec 3616 130 3648
= 20 12
= 112 8
imp 3651 83
all 3652
imp 3653 83
imp 909 3654
spec 94 20 281
spec 3655 12 3656
= 0 254
refl 12
law 3659
subst 3658 12 20 281 3660
mp 3650 3657 3661
mp 3605 3649 3662
mp 3196 3663 281
mp 3222 3601 3664
mp 3214 3216 3665
intro 3666
mp 3197 3207 3667
mp 1724 3190 3668
intro 3669
gen 3670
gen 3671
gen 3672
mp 246 281 3673
= 525 539
imp 3675 83
all 3676
imp 3677 83
= 540 524
imp 3679 83
all 3680
imp 3681 83
= 11 557
imp 3683 83
all 3684
imp 3685 83
imp 3686 1066
imp 572 3687
spec 173 248 281
spec 3688 130 3689
= 1677 539
imp 3691 83
all 3692
imp 3693 83
imp 3694 83
spec 1751 248 1752
+ 96 539
s 3697
+ 3698 0
= 3699 3697
imp 3700 83
all 3701
imp 3702 83
+ 20 248
spec 143 3704 281
= 1764 3697
imp 3706 83
all 3707
imp 3708 83
= 3699 1763
imp 3710 83
all 3711
imp 3712 83
+ 111 557
s 3714
+ 3715 0
= 3716 1777
imp 3717 83
all 3718
imp 3719 83
= 3716 8
imp 3721 83
all 3722
imp 3723 83
imp 1786 3724
imp 3720 3725
+ 203 576
s 3727
+ 3728 0
= 3729 20
imp 3730 83
all 3731
imp 3732 83
= 3729 8
imp 3734 83
all 3735
imp 3736 83
imp 92 3737
imp 3733 3738
all 3739
s 3704
spec 109 3741 281
spec 3740 1807 3742
spec 3726 3704 3743
+ 3741 1
= 3745 1807
spec 3711 1 281
+ 3698 1
= 3748 0
= 3741 1820
= 3698 2693
= 3748 2695
imp 486 3752
imp 3751 3753
= 3715 8
+ 3715 1
= 3756 11
imp 486 3757
imp 3755 3758
all 3759
= 3728 8
+ 3728 20
= 3762 11
imp 183 3763
imp 3761 3764
all 3765
all 3766
spec 190 3741 281
spec 3767 1 3768
spec 3760 1820 3769
spec 3754 2562 3770
= 3698 0
+ 54 3704
+ 54 3697
= 3774 0
= 3704 2720
= 3697 0
= 3774 2096
imp 3777 3778
imp 2094 3779
= 3714 0
+ 54 3714
= 3782 11
imp 3781 3783
imp 398 3784
all 3785
spec 404 3704 405
spec 3786 1999 3787
spec 3780 2720 3788
mp 2092 3789 2123
= 248 2793
= 3697 2908
imp 1066 3792
imp 2907 3793
= 557 0
= 3714 11
imp 3795 3796
imp 1192 3797
all 3798
spec 2923 248 2924
spec 3799 2431 3800
spec 3794 2793 3801
mp 2493 3802 2548
= 247 1823
= 1068 2096
imp 1097 3805
imp 2094 3806
spec 1106 1999 1107
spec 3807 1823 3808
mp 2092 3809 2123
+ 55 805
+ 2125 3811
+ 826 805
= 3813 725
+ 2005 2004
= 3815 1829
+ 55 2004
+ 2134 3817
= 3818 1835
imp 3816 3819
imp 332 3820
+ 2015 2014
= 3822 8
+ 55 2014
+ 2143 3824
= 3825 337
imp 3823 3826
imp 332 3827
all 3828
+ 2027 2025
= 3830 8
+ 55 2025
+ 2153 3832
= 3833 213
imp 3831 3834
imp 342 3835
all 3836
all 3837
spec 2172 805 2173
spec 3838 54 3839
spec 3829 725 3840
spec 3821 0 3841
mp 332 3842 385
+ 755 609
= 3844 609
+ 764 623
= 3846 623
+ 768 767
= 3848 628
imp 3847 3849
imp 330 3850
+ 774 637
= 3852 8
+ 778 777
= 3854 337
imp 3853 3855
imp 330 3856
all 3857
+ 2026 651
= 3859 8
+ 2065 785
= 3861 213
imp 3860 3862
imp 635 3863
all 3864
all 3865
spec 2212 609 2213
spec 3866 54 3867
spec 3858 609 3868
spec 3851 8 3869
mp 330 3870 387
+ 442 326
= 3872 326
imp 332 3873
imp 445 3874
= 3872 449
imp 1156 3876
imp 445 3877
all 3878
= 3872 213
imp 1156 3880
imp 454 3881
all 3882
all 3883
spec 2239 54 2240
spec 3884 1 3885
spec 3879 54 3886
spec 3875 20 3887
mp 445 3888 482
mp 332 3889 385
mp 3845 3871 3890
mp 3814 3843 3891
= 147 3811
= 538 2253
imp 325 3894
imp 2252 3895
spec 1191 2125 1199
spec 3896 3811 3897
mp 2250 3898 2295
+ 1999 2127
+ 805 2126
= 3901 805
+ 2004 2131
= 3903 2004
+ 2008 2135
= 3905 3817
imp 3904 3906
imp 332 3907
+ 2014 2140
= 3909 8
+ 2018 2144
= 3911 337
imp 3910 3912
imp 332 3913
all 3914
+ 2025 2150
= 3916 8
+ 2030 2154
= 3918 213
imp 3917 3919
imp 342 3920
all 3921
all 3922
spec 2048 2126 2049
spec 3923 54 3924
spec 3915 805 3925
spec 3908 0 3926
mp 332 3927 385
+ 767 972
= 3929 767
imp 2055 3930
imp 445 3931
+ 777 982
= 3933 449
imp 776 3934
imp 445 3935
all 3936
+ 785 2196
= 3938 213
imp 2064 3939
imp 454 3940
all 3941
all 3942
spec 2404 755 2405
spec 3943 1 3944
spec 3937 609 3945
spec 3932 8 3946
mp 445 3947 482
mp 757 3948 2088
mp 3902 3928 3949
= 321 2096
imp 88 3951
imp 2094 3952
spec 403 1999 406
spec 3953 2127 3954
mp 2092 3955 2123
mp 2249 3956 2326
subst 322 3900 3811 3950 3957
subst 325 192 3811 3958 436
mp 3893 3899 3959
subst 1097 3812 1823 3892 3960
mp 3804 3810 3961
subst 1069 2929 2793 2983 3962
subst 1066 1067 2793 3963 1207
mp 3791 3803 3964
subst 3777 2794 2720 2905 3965
mp 3776 3790 3966
subst 3775 2721 1820 2777 3967
spec 193 3704 281
subst 3772 3773 1820 3968 3969
mp 3750 3771 3970
mp 2691 3971 3118
subst 3749 2563 1820 2690 3972
subst 3749 1820 1807 2561 3973
mp 3746 3747 3974
intro 3975
mp 3713 3744 3976
spec 3140 248 3174
mp 3129 3978 3183
mp 3694 3979 281
mp 3709 3977 3980
mp 3703 3705 3981
intro 3982
mp 3695 3696 3983
mp 3682 3690 3984
s 539
+ 3986 0
= 3987 524
imp 3988 83
all 3989
imp 3990 83
imp 3991 83
s 557
+ 3993 0
= 3994 8
imp 3995 83
all 3996
imp 3997 83
imp 3998 83
imp 3999 3686
spec 226 248 281
spec 4000 130 4001
+ 96 3986
+ 4003 0
= 4004 3208
imp 4005 83
all 4006
imp 4007 83
= 3210 4003
imp 4009 83
all 4010
imp 4011 83
+ 111 3993
= 3229 4013
imp 4014 83
all 4015
imp 4016 83
+ 4013 0
= 4018 8
imp 4019 83
all 4020
imp 4021 83
imp 4022 3243
imp 4017 4023
s 248
+ 20 4025
spec 3260 4026 3264
spec 4024 3215 4027
= 3267 4026
spec 4010 1 281
= 0 4003
= 4003 0
= 4025 3276
= 3986 0
= 4003 2908
imp 4034 4035
imp 2907 4036
= 3993 0
= 4013 11
imp 4038 4039
imp 1192 4040
all 4041
spec 2923 4025 2924
spec 4042 2431 4043
spec 4037 3276 4044
mp 2493 4045 2548
+ 54 248
+ 54 539
= 4048 0
= 4048 2096
imp 1066 4050
imp 2094 4051
+ 54 557
= 4053 11
imp 3795 4054
imp 398 4055
all 4056
spec 404 248 405
spec 4057 1999 4058
spec 4052 2793 4059
mp 2092 4060 2123
mp 3791 4061 3964
subst 4049 3389 3276 3466 4062
spec 193 248 281
subst 4034 4047 3276 4063 4064
mp 4033 4046 4065
subst 4032 3277 1820 3371 4066
refl 4026
law 4068
subst 4031 4026 1820 4067 4069
subst 3271 1820 4026 4070 3597
mp 4029 4030 4071
intro 4072
mp 4012 4028 4073
= 4018 3610
imp 4075 83
all 4076
imp 4077 83
imp 3998 4078
imp 3609 4079
spec 3630 4025 3647
spec 4080 130 4081
mp 3605 4082 3662
mp 3991 4083 281
mp 4008 4074 4084
mp 3214 3216 4085
intro 4086
mp 3992 4002 4087
mp 3678 3985 4088
intro 4089
gen 4090
gen 4091
gen 4092
mp 253 281 4093
= 11 96
imp 4095 83
all 4096
imp 4097 83
imp 4098 183
imp 105 4099
spec 173 8 281
spec 4100 0 4101
imp 178 83
spec 226 0 281
spec 225 8 4104
s 119
+ 111 4106
+ 4107 20
s 4108
+ 4109 0
= 4110 4108
imp 4111 83
all 4112
imp 4113 83
+ 96 256
+ 4115 8
spec 143 4116 281
+ 1776 111
+ 4118 9
+ 4119 0
= 4120 4108
imp 4121 83
all 4122
imp 4123 83
= 4110 4119
imp 4125 83
all 4126
imp 4127 83
s 117
+ 203 4129
+ 4130 96
s 4131
+ 4132 0
+ 1983 203
+ 4134 130
= 4133 4135
imp 4136 83
all 4137
imp 4138 83
+ 4135 0
= 4140 8
imp 4141 83
all 4142
imp 4143 83
= 4133 8
imp 4145 83
all 4146
imp 4147 83
imp 4144 4148
imp 4139 4149
+ 203 96
s 4151
+ 202 4152
+ 4153 111
s 4154
+ 4155 0
= 4156 20
imp 4157 83
all 4158
imp 4159 83
= 4156 8
imp 4161 83
all 4162
imp 4163 83
imp 92 4164
imp 4160 4165
all 4166
+ 254 96
+ 4168 147
s 4116
spec 109 4170 281
spec 4167 4169 4171
spec 4150 4116 4172
+ 4170 1
= 4174 4169
spec 4126 1 281
+ 4109 1
= 4177 0
+ 421 2724
+ 55 4179
= 0 4119
= 4119 0
+ 610 625
+ 421 4183
+ 51 4184
+ 55 2093
+ 4185 4186
+ 4184 2093
= 4188 4179
+ 624 639
+ 610 4190
+ 195 2014
+ 4191 4192
+ 610 2732
= 4193 4194
+ 51 4191
+ 55 4192
+ 4196 4197
+ 55 4194
= 4198 4199
imp 4195 4200
imp 332 4201
+ 638 1590
+ 624 4203
+ 622 2025
+ 4204 4205
= 4206 8
+ 51 4204
+ 55 4205
+ 4208 4209
= 4210 337
imp 4207 4211
imp 332 4212
all 4213
+ 2596 54
+ 989 4215
+ 638 4216
+ 636 2038
+ 4217 4218
= 4219 8
+ 51 4217
+ 55 4218
+ 4221 4222
= 4223 213
imp 4220 4224
imp 342 4225
all 4226
all 4227
v n7
* 54 4229
+ 4230 54
+ 2596 4231
+ 989 4232
+ 4233 96
= 4234 8
+ 51 4233
+ 4236 350
= 4237 213
imp 4235 4238
imp 342 4239
all 4240
all 4241
all 4242
spec 366 4184 379
spec 4243 2093 4244
spec 4228 54 4245
spec 4214 4179 4246
spec 4202 0 4247
mp 332 4248 385
+ 4183 2004
= 4250 2724
+ 4190 2014
= 4252 2732
+ 55 4190
+ 4254 2018
= 4255 2735
imp 4253 4256
imp 330 4257
+ 4203 2025
= 4259 8
+ 55 4203
+ 4261 2030
= 4262 337
imp 4260 4263
imp 330 4264
all 4265
+ 4216 2038
= 4267 8
+ 55 4216
+ 4269 2041
= 4270 213
imp 4268 4271
imp 635 4272
all 4273
all 4274
+ 4232 96
= 4276 8
+ 55 4232
+ 4278 460
= 4279 213
imp 4277 4280
imp 635 4281
all 4282
all 4283
all 4284
spec 670 4183 683
spec 4285 2004 4286
spec 4275 54 4287
spec 4266 2724 4288
spec 4258 8 4289
mp 330 4290 387
+ 625 623
= 4292 968
+ 639 637
= 4294 978
+ 1083 777
= 4296 981
imp 4295 4297
imp 330 4298
+ 1590 651
= 4300 8
+ 55 1590
+ 4302 785
= 4303 337
imp 4301 4304
imp 330 4305
all 4306
+ 4215 1866
= 4308 8
+ 55 4215
+ 4310 2072
= 4311 213
imp 4309 4312
imp 635 4313
all 4314
all 4315
+ 4231 96
= 4317 8
+ 55 4231
+ 4319 460
= 4320 213
imp 4318 4321
imp 635 4322
all 4323
all 4324
all 4325
spec 670 625 683
spec 4326 623 4327
spec 4316 54 4328
spec 4307 968 4329
spec 4299 20 4330
mp 330 4331 387
+ 323 326
= 4333 693
imp 691 4334
imp 330 4335
= 4333 337
imp 697 4337
imp 330 4338
all 4339
= 4333 213
imp 697 4341
imp 635 4342
all 4343
all 4344
spec 1626 54 1627
spec 4345 54 4346
spec 4340 598 4347
spec 4336 96 4348
mp 330 4349 387
mp 691 4350 720
mp 4293 4332 4351
mp 4251 4291 4352
mp 4189 4249 4353
= 147 4186
= 4168 4185
+ 391 4191
= 4118 4357
+ 4357 0
= 4119 4359
imp 325 4360
imp 4358 4361
= 4134 8
= 4135 11
imp 727 4364
imp 4363 4365
all 4366
+ 3156 202
= 4368 8
+ 4368 20
= 4370 11
imp 183 4371
imp 4369 4372
all 4373
all 4374
spec 190 4168 281
spec 4375 147 4376
spec 4367 4185 4377
spec 4362 4186 4378
= 4118 0
+ 51 1970
+ 51 2507
+ 4381 4382
+ 1970 2507
= 4384 4184
+ 610 1842
+ 195 2443
+ 4386 4387
= 4388 4191
+ 51 4386
+ 51 4387
+ 4390 4391
= 4392 4196
imp 4389 4393
imp 445 4394
+ 624 1853
+ 622 2452
+ 4396 4397
= 4398 8
+ 51 4396
+ 51 4397
+ 4400 4401
= 4402 449
imp 4399 4403
imp 445 4404
all 4405
+ 638 1867
+ 636 2825
+ 4407 4408
= 4409 8
+ 51 4407
+ 51 4408
+ 4411 4412
= 4413 213
imp 4410 4414
imp 454 4415
all 4416
all 4417
* 1 4229
+ 4419 54
+ 2596 4420
+ 989 4421
+ 4422 96
= 4423 8
+ 51 4422
+ 4425 460
= 4426 213
imp 4424 4427
imp 454 4428
all 4429
all 4430
all 4431
spec 475 1970 476
spec 4432 2507 4433
spec 4418 1 4434
spec 4406 4184 4435
spec 4395 0 4436
mp 445 4437 482
+ 1829 2435
= 4439 4183
+ 1842 2443
= 4441 4190
+ 1846 2446
= 4443 4254
imp 4442 4444
imp 330 4445
+ 1853 2452
= 4447 8
+ 1857 2455
= 4449 337
imp 4448 4450
imp 330 4451
all 4452
+ 1867 2825
= 4454 8
+ 1870 2828
= 4456 213
imp 4455 4457
imp 635 4458
all 4459
all 4460
+ 4421 96
= 4462 8
+ 55 4421
+ 4464 460
= 4465 213
imp 4463 4466
imp 635 4467
all 4468
all 4469
all 4470
spec 670 1829 683
spec 4471 2435 4472
spec 4461 54 4473
spec 4453 4183 4474
spec 4446 8 4475
mp 330 4476 387
= 879 639
+ 642 881
= 4479 1083
imp 4478 4480
imp 330 4481
+ 654 1138
= 4483 337
imp 2476 4484
imp 330 4485
all 4486
+ 1866 2824
= 4488 8
+ 1913 2867
= 4490 213
imp 4489 4491
imp 635 4492
all 4493
all 4494
+ 4420 96
= 4496 8
+ 55 4420
+ 4498 460
= 4499 213
imp 4497 4500
imp 635 4501
all 4502
all 4503
all 4504
spec 670 623 683
spec 4505 869 4506
spec 4495 54 4507
spec 4487 625 4508
spec 4482 20 4509
mp 330 4510 387
spec 335 96 383
mp 332 4512 385
mp 330 4513 387
mp 2467 4511 4514
mp 4440 4477 4515
mp 4385 4438 4516
= 96 4382
= 254 4381
+ 391 4386
= 1776 4520
+ 4520 0
= 4118 4522
imp 2497 4523
imp 4521 4524
= 203 0
= 4134 11
imp 4526 4527
imp 1984 4528
all 4529
= 3156 8
= 3162 11
imp 183 4532
imp 4531 4533
all 4534
all 4535
spec 190 254 281
spec 4536 96 4537
spec 4530 4381 4538
spec 4525 4382 4539
= 1776 0
= 2101 0
+ 51 2093
+ 421 2005
+ 51 4544
+ 4543 4545
+ 2093 4544
= 4547 1970
+ 610 2015
+ 4192 4549
= 4550 4386
+ 51 4192
+ 51 4549
+ 4552 4553
= 4554 4390
imp 4551 4555
imp 445 4556
+ 624 2027
+ 4205 4558
= 4559 8
+ 51 4205
+ 51 4558
+ 4561 4562
= 4563 449
imp 4560 4564
imp 445 4565
all 4566
+ 638 2162
+ 4218 4568
= 4569 8
+ 51 4218
+ 51 4568
+ 4571 4572
= 4573 213
imp 4570 4574
imp 454 4575
all 4576
all 4577
+ 1865 4420
+ 650 4579
+ 4580 96
= 4581 8
+ 51 4580
+ 4583 460
= 4584 213
imp 4582 4585
imp 454 4586
all 4587
all 4588
all 4589
spec 475 2093 476
spec 4590 4544 4591
spec 4578 1 4592
spec 4567 1970 4593
spec 4557 0 4594
mp 445 4595 482
= 2016 1842
= 2020 1846
imp 4597 4598
imp 332 4599
= 2032 337
imp 2029 4601
imp 332 4602
all 4603
+ 2038 2162
= 4605 8
+ 55 2162
+ 2041 4607
= 4608 213
imp 4606 4609
imp 342 4610
all 4611
all 4612
+ 4579 96
= 4614 8
+ 51 4579
+ 4616 350
= 4617 213
imp 4615 4618
imp 342 4619
all 4620
all 4621
all 4622
spec 366 2004 379
spec 4623 2005 4624
spec 4613 54 4625
spec 4604 1829 4626
spec 4600 8 4627
mp 332 4628 385
= 775 637
= 779 642
imp 4630 4631
imp 332 4632
= 2066 337
imp 2064 4634
imp 332 4635
all 4636
+ 1866 2161
= 4638 8
+ 2072 2205
= 4640 213
imp 4639 4641
imp 342 4642
all 4643
all 4644
+ 51 4420
+ 4646 350
= 4647 213
imp 4497 4648
imp 342 4649
all 4650
all 4651
all 4652
spec 366 623 379
spec 4653 764 4654
spec 4645 54 4655
spec 4637 623 4656
spec 4633 20 4657
mp 332 4658 385
spec 448 96 480
mp 445 4660 482
mp 330 4661 387
mp 2055 4659 4662
mp 2007 4629 4663
mp 4548 4596 4664
= 21 4545
= 54 4543
+ 391 4192
= 54 4668
+ 4668 0
= 2101 4670
imp 2100 4671
imp 4669 4672
= 206 0
+ 54 206
= 4675 11
imp 4674 4676
imp 398 4677
all 4678
spec 404 21 405
spec 4679 4543 4680
spec 4673 4545 4681
spec 413 2093 415
= 54 2004
spec 815 2004 821
= 54 623
spec 2113 623 2119
= 54 2114
imp 410 4688
+ 650 0
= 8 4690
imp 88 4691
all 4692
spec 200 96 281
spec 4693 54 4694
spec 4689 54 4695
mp 409 4696 418
mp 4686 4687 4697
mp 4684 4685 4698
mp 2094 4683 4699
mp 4667 4682 4700
+ 51 2251
+ 51 2297
+ 4702 4703
+ 2251 2297
= 4705 4544
+ 195 2015
+ 610 2140
+ 4707 4708
= 4709 4549
+ 51 4707
+ 51 4708
+ 4711 4712
= 4713 4553
imp 4710 4714
imp 445 4715
+ 622 2027
+ 624 2150
+ 4717 4718
= 4719 8
+ 51 4717
+ 51 4718
+ 4721 4722
= 4723 449
imp 4720 4724
imp 445 4725
all 4726
+ 636 2162
+ 650 2161
+ 638 4729
+ 4728 4730
= 4731 8
+ 51 4728
+ 51 4730
+ 4733 4734
= 4735 213
imp 4732 4736
imp 454 4737
all 4738
all 4739
+ 4419 1
+ 2596 4741
+ 650 4742
+ 4743 96
= 4744 8
+ 51 4743
+ 4746 460
= 4747 213
imp 4745 4748
imp 454 4749
all 4750
all 4751
all 4752
spec 475 2251 476
spec 4753 2297 4754
spec 4740 1 4755
spec 4727 4544 4756
spec 4716 0 4757
mp 445 4758 482
= 2141 2015
= 2145 2019
imp 4760 4761
imp 332 4762
= 2155 337
imp 2152 4764
imp 332 4765
all 4766
+ 2162 4729
= 4768 8
+ 55 4729
+ 2165 4770
= 4771 213
imp 4769 4772
imp 342 4773
all 4774
all 4775
+ 4742 96
= 4777 8
+ 51 4742
+ 4779 350
= 4780 213
imp 4778 4781
imp 342 4782
all 4783
all 4784
all 4785
spec 366 2005 379
spec 4786 2131 4787
spec 4776 54 4788
spec 4767 2005 4789
spec 4763 8 4790
mp 332 4791 385
= 2187 774
= 2189 778
imp 4793 4794
imp 330 4795
= 2197 337
imp 2195 4797
imp 330 4798
all 4799
+ 2161 2161
= 4801 8
+ 51 2161
+ 2205 4803
= 4804 213
imp 4802 4805
imp 635 4806
all 4807
all 4808
+ 4741 96
= 4810 8
+ 55 4741
+ 4812 460
= 4813 213
imp 4811 4814
imp 635 4815
all 4816
all 4817
all 4818
spec 670 764 683
spec 4819 764 4820
spec 4809 54 4821
spec 4800 764 4822
spec 4796 20 4823
mp 330 4824 387
spec 2222 96 2243
mp 445 4826 482
mp 445 4827 482
mp 2182 4825 4828
mp 2133 4792 4829
mp 4706 4759 4830
= 8 4703
= 20 4702
+ 391 4707
= 96 4834
+ 4834 0
= 184 4836
imp 183 4837
imp 4835 4838
= 206 11
imp 909 4840
imp 1192 4841
all 4842
spec 2923 8 2924
spec 4843 4702 4844
spec 4839 4703 4845
= 0 4834
= 4834 0
+ 1 2251
+ 1 4707
= 4850 5
= 4707 0
+ 1 2015
= 4853 5
= 2015 0
+ 96 774
= 4856 97
= 774 0
= 774 2
spec 52 96 281
refl 764
law 4861
subst 4859 622 1 4860 4862
subst 4858 444 1 834 4863
refl 2266
law 4865
subst 4857 764 1 4864 4866
+ 0 774
= 2015 4868
refl 2005
law 4870
subst 4869 610 20 2523 4871
subst 4855 2266 2519 4867 4872
subst 4855 2519 20 2521 4873
refl 2263
law 4875
subst 4854 2005 20 4874 4876
+ 0 2015
= 4707 4878
refl 2251
law 4880
subst 4879 391 1 836 4881
subst 4852 2263 2510 4877 4882
subst 4852 2510 20 2511 4883
refl 4849
law 4885
subst 4851 2251 20 4884 4886
+ 0 4707
= 4834 4888
refl 4702
law 4890
subst 4889 51 1 941 4891
subst 4848 4849 2510 4887 4892
subst 4848 2510 20 2511 4893
subst 4847 4702 20 4894 4891
mp 4833 4846 4895
+ 391 4708
= 0 4897
= 4897 0
+ 1 2297
+ 1 4708
= 4901 5
= 4708 0
+ 20 2140
= 4904 28
= 2140 0
+ 1 774
= 4907 5
refl 2305
law 4909
subst 4908 764 1 4864 4910
= 2140 4868
refl 2131
law 4913
subst 4912 195 1 2270 4914
subst 4906 2305 444 4911 4915
subst 4906 444 1 834 4916
refl 2301
law 4918
subst 4905 2131 1 4917 4919
+ 0 2140
= 4708 4921
refl 2297
law 4923
subst 4922 421 8 931 4924
subst 4903 2301 927 4920 4925
subst 4903 927 8 929 4926
refl 4900
law 4928
subst 4902 2297 8 4927 4929
+ 0 4708
= 4897 4931
refl 4703
law 4933
subst 4932 51 1 941 4934
subst 4899 4900 921 4930 4935
subst 4899 921 8 922 4936
subst 4898 4703 8 4937 4934
mp 4832 4896 4938
subst 2100 4704 4545 4831 4939
mp 4666 4701 4940
subst 4542 4546 4381 4665 4941
spec 193 21 281
subst 4541 1997 4381 4942 4943
mp 4519 4540 4944
+ 391 4387
= 0 4946
= 4946 0
spec 6 96 281
+ 1 2507
+ 1 4387
= 4951 5
= 4387 0
+ 1 2443
= 4954 5
= 2443 0
+ 1 878
= 4957 5
= 878 0
+ 96 1
add0 96
law 4961
= 878 2
spec 56 96 281
refl 869
law 4965
subst 4963 624 96 4964 4966
subst 4959 4960 96 4962 4967
refl 2516
law 4969
subst 4958 869 96 4968 4970
+ 0 878
= 2443 4972
refl 2435
law 4974
subst 4973 195 1 2270 4975
subst 4956 2516 1166 4971 4976
subst 4956 1166 96 4949 4977
refl 2513
law 4979
subst 4955 2435 96 4978 4980
+ 0 2443
= 4387 4982
refl 2507
law 4984
subst 4983 391 1 836 4985
subst 4953 2513 1166 4981 4986
subst 4953 1166 96 4949 4987
refl 4950
law 4989
subst 4952 2507 96 4988 4990
+ 0 4387
= 4946 4992
refl 4382
law 4994
subst 4993 51 1 941 4995
subst 4948 4950 1166 4991 4996
subst 4948 1166 96 4949 4997
subst 4947 4382 96 4998 4995
mp 4518 4945 4999
subst 4380 4383 4185 4517 5000
mp 4356 4379 5001
+ 391 2131
+ 55 5003
+ 4543 5004
+ 2093 5003
= 5006 2093
+ 195 2140
+ 4192 5008
= 5009 4192
+ 55 5008
+ 4552 5011
= 5012 4197
imp 5010 5013
imp 332 5014
+ 622 2150
+ 4205 5016
= 5017 8
+ 55 5016
+ 4561 5019
= 5020 337
imp 5018 5021
imp 332 5022
all 5023
+ 636 4729
+ 4218 5025
= 5026 8
+ 55 5025
+ 4571 5028
= 5029 213
imp 5027 5030
imp 342 5031
all 5032
all 5033
+ 4583 350
= 5035 213
imp 4582 5036
imp 342 5037
all 5038
all 5039
all 5040
spec 366 2093 379
spec 5041 5003 5042
spec 5034 54 5043
spec 5024 2093 5044
spec 5015 0 5045
mp 332 5046 385
= 3909 2014
+ 2018 2578
= 5049 2018
imp 5048 5050
imp 445 5051
+ 2030 2589
= 5053 449
imp 3917 5054
imp 445 5055
all 5056
+ 2038 4729
= 5058 8
+ 51 4729
+ 2041 5060
= 5061 213
imp 5059 5062
imp 454 5063
all 5064
all 5065
+ 4616 460
= 5067 213
imp 4615 5068
imp 454 5069
all 5070
all 5071
all 5072
spec 475 2004 476
spec 5073 2131 5074
spec 5066 1 5075
spec 5057 2004 5076
spec 5052 8 5077
mp 445 5078 482
= 3933 777
imp 4630 5080
imp 445 5081
= 3938 449
imp 2064 5083
imp 445 5084
all 5085
+ 2072 4803
= 5087 213
imp 4639 5088
imp 454 5089
all 5090
all 5091
+ 4646 460
= 5093 213
imp 4497 5094
imp 454 5095
all 5096
all 5097
all 5098
spec 475 623 476
spec 5099 764 5100
spec 5092 1 5101
spec 5086 623 5102
spec 5082 20 5103
mp 445 5104 482
mp 2055 5105 4662
mp 3904 5079 5106
mp 5007 5047 5107
= 0 5004
= 321 4670
imp 88 5110
imp 4669 5111
spec 403 4543 406
spec 5112 5004 5113
mp 4667 5114 4700
+ 421 5008
= 0 5116
= 5116 0
+ 0 5003
+ 8 5008
= 5120 11
= 5008 0
+ 1 2131
+ 1 2140
= 5124 5
refl 5123
law 5126
subst 5125 2131 1 4917 5127
= 5008 4921
refl 5003
law 5130
subst 5129 391 1 836 5131
subst 5122 5123 444 5128 5132
subst 5122 444 1 834 5133
refl 5119
law 5135
subst 5121 5003 1 5134 5136
+ 0 5008
= 5116 5138
refl 5004
law 5140
subst 5139 55 0 428 5141
subst 5118 5119 2 5137 5142
subst 5118 2 0 426 5143
subst 5117 5004 0 5144 5141
mp 5109 5115 5145
subst 322 5005 4186 5108 5146
subst 325 192 4186 5147 436
mp 4355 5002 5148
subst 4182 4187 4180 4354 5149
refl 4169
law 5151
subst 4181 4169 4180 5150 5152
+ 51 5003
+ 4180 5154
+ 4179 5003
= 5156 4179
+ 4194 5008
= 5158 4194
+ 51 5008
+ 4199 5160
= 5161 4199
imp 5159 5162
imp 330 5163
+ 624 2741
+ 5165 5016
= 5166 8
+ 55 5165
+ 51 5016
+ 5168 5169
= 5170 337
imp 5167 5171
imp 330 5172
all 5173
+ 2596 598
+ 989 5175
+ 638 5176
+ 5177 5025
= 5178 8
+ 55 5177
+ 51 5025
+ 5180 5181
= 5182 213
imp 5179 5183
imp 635 5184
all 5185
all 5186
+ 4230 598
+ 2596 5188
+ 989 5189
+ 5190 96
= 5191 8
+ 55 5190
+ 5193 460
= 5194 213
imp 5192 5195
imp 635 5196
all 5197
all 5198
all 5199
spec 670 4179 683
spec 5200 5003 5201
spec 5187 54 5202
spec 5174 4179 5203
spec 5164 0 5204
mp 330 5205 387
+ 2724 2131
= 5207 2724
+ 2732 2140
= 5209 2732
+ 2735 2578
= 5211 2735
imp 5210 5212
imp 330 5213
+ 2741 2150
= 5215 8
+ 2744 2589
= 5217 337
imp 5216 5218
imp 330 5219
all 5220
+ 5176 4729
= 5222 8
+ 55 5176
+ 5224 5060
= 5225 213
imp 5223 5226
imp 635 5227
all 5228
all 5229
+ 5189 96
= 5231 8
+ 55 5189
+ 5233 460
= 5234 213
imp 5232 5235
imp 635 5236
all 5237
all 5238
all 5239
spec 670 2724 683
spec 5240 2131 5241
spec 5230 54 5242
spec 5221 2724 5243
spec 5214 8 5244
mp 330 5245 387
= 969 968
= 979 978
= 983 981
imp 5248 5249
imp 330 5250
+ 990 2026
= 5252 8
+ 993 2196
= 5254 337
imp 5253 5255
imp 330 5256
all 5257
+ 5175 2161
= 5259 8
+ 55 5175
+ 5261 4803
= 5262 213
imp 5260 5263
imp 635 5264
all 5265
all 5266
+ 5188 96
= 5268 8
+ 55 5188
+ 5270 460
= 5271 213
imp 5269 5272
imp 635 5273
all 5274
all 5275
all 5276
spec 670 968 683
spec 5277 764 5278
spec 5267 54 5279
spec 5258 968 5280
spec 5251 20 5281
mp 330 5282 387
spec 1012 96 1035
mp 330 5284 387
mp 1008 5285 1038
mp 5247 5283 5286
mp 5208 5246 5287
mp 5157 5206 5288
= 1 5154
= 4170 4180
+ 421 4194
= 4109 5292
+ 5292 0
= 4177 5294
imp 486 5295
imp 5293 5296
= 4132 8
+ 4132 1
= 5299 11
imp 486 5300
imp 5298 5301
all 5302
= 4155 8
+ 4155 20
= 5305 11
imp 183 5306
imp 5304 5307
all 5308
all 5309
spec 190 4170 281
spec 5310 1 5311
spec 5303 4180 5312
spec 5297 5154 5313
= 4109 0
+ 54 4116
+ 54 4108
= 5317 0
+ 55 4184
+ 4543 5319
+ 2093 4184
= 5321 4179
+ 4192 4191
= 5323 4194
+ 55 4191
+ 4552 5325
= 5326 4199
imp 5324 5327
imp 332 5328
+ 4205 4204
= 5330 8
+ 55 4204
+ 4561 5332
= 5333 337
imp 5331 5334
imp 332 5335
all 5336
+ 4218 4217
= 5338 8
+ 55 4217
+ 4571 5340
= 5341 213
imp 5339 5342
imp 342 5343
all 5344
all 5345
spec 5041 4184 5042
spec 5346 54 5347
spec 5337 4179 5348
spec 5329 0 5349
mp 332 5350 385
+ 2004 4183
= 5352 2724
+ 2014 4190
= 5354 2732
+ 2018 4254
= 5356 2735
imp 5355 5357
imp 332 5358
+ 2025 4203
= 5360 8
+ 2030 4261
= 5362 337
imp 5361 5363
imp 332 5364
all 5365
+ 2038 4216
= 5367 8
+ 2041 4269
= 5369 213
imp 5368 5370
imp 342 5371
all 5372
all 5373
spec 4623 4183 4624
spec 5374 54 5375
spec 5366 2724 5376
spec 5359 8 5377
mp 332 5378 385
= 640 978
= 1084 981
imp 5380 5381
imp 332 5382
+ 785 4302
= 5384 337
imp 2391 5385
imp 332 5386
all 5387
+ 1866 4215
= 5389 8
+ 2072 4310
= 5391 213
imp 5390 5392
imp 342 5393
all 5394
all 5395
spec 4653 625 4654
spec 5396 54 5397
spec 5388 968 5398
spec 5383 20 5399
mp 332 5400 385
spec 696 96 709
mp 332 5402 385
mp 691 5403 720
mp 2380 5401 5404
mp 5353 5379 5405
mp 5322 5351 5406
= 4116 5319
= 4108 0
= 5317 4670
imp 5409 5410
imp 4669 5411
= 4131 0
+ 54 4131
= 5414 11
imp 5413 5415
imp 398 5416
all 5417
spec 404 4116 405
spec 5418 4543 5419
spec 5412 5319 5420
mp 4667 5421 4700
+ 391 4183
+ 55 5423
+ 5424 4703
+ 5423 2297
= 5426 4184
+ 195 4190
+ 5428 4708
= 5429 4191
+ 55 5428
+ 5431 4712
= 5432 5325
imp 5430 5433
imp 330 5434
+ 622 4203
+ 5436 4718
= 5437 8
+ 55 5436
+ 5439 4722
= 5440 337
imp 5438 5441
imp 330 5442
all 5443
+ 636 4216
+ 5445 4730
= 5446 8
+ 55 5445
+ 5448 4734
= 5449 213
imp 5447 5450
imp 635 5451
all 5452
all 5453
+ 650 4232
+ 5455 96
= 5456 8
+ 55 5455
+ 5458 460
= 5459 213
imp 5457 5460
imp 635 5461
all 5462
all 5463
all 5464
spec 670 5423 683
spec 5465 2297 5466
spec 5454 54 5467
spec 5444 4184 5468
spec 5435 0 5469
mp 330 5470 387
+ 4183 2131
= 5472 4183
+ 4190 2140
= 5474 4190
+ 51 4190
+ 5476 2144
= 5477 4254
imp 5475 5478
imp 332 5479
+ 4203 2150
= 5481 8
+ 51 4203
+ 5483 2154
= 5484 337
imp 5482 5485
imp 332 5486
all 5487
+ 4216 4729
= 5489 8
+ 51 4216
+ 5491 4770
= 5492 213
imp 5490 5493
imp 342 5494
all 5495
all 5496
+ 51 4232
+ 5498 350
= 5499 213
imp 4277 5500
imp 342 5501
all 5502
all 5503
all 5504
spec 366 4183 379
spec 5505 2131 5506
spec 5497 54 5507
spec 5488 4183 5508
spec 5480 8 5509
mp 332 5510 385
= 1575 625
= 1582 639
+ 1083 982
= 5514 1083
imp 5513 5515
imp 330 5516
+ 1590 2026
= 5518 8
+ 4302 2196
= 5520 337
imp 5519 5521
imp 330 5522
all 5523
+ 4215 2161
= 5525 8
+ 4310 4803
= 5527 213
imp 5526 5528
imp 635 5529
all 5530
all 5531
spec 4326 764 4327
spec 5532 54 5533
spec 5524 625 5534
spec 5517 20 5535
mp 330 5536 387
spec 1610 96 1630
mp 330 5538 387
mp 330 5539 387
mp 5512 5537 5540
mp 5473 5511 5541
mp 5427 5471 5542
= 4115 5424
+ 421 5428
= 4107 5545
+ 5545 0
= 4108 5547
imp 183 5548
imp 5546 5549
= 4130 8
= 4131 11
imp 909 5552
imp 5551 5553
all 5554
= 4153 8
+ 4153 20
= 5557 11
imp 183 5558
imp 5556 5559
all 5560
all 5561
spec 190 4115 281
spec 5562 8 5563
spec 5555 5424 5564
spec 5550 4703 5565
= 4107 0
+ 55 3056
+ 4382 5568
+ 2507 3056
= 5570 5423
+ 195 1842
+ 4387 5572
= 5573 5428
+ 55 5572
+ 4391 5575
= 5576 5431
imp 5574 5577
imp 332 5578
+ 622 1853
+ 4397 5580
= 5581 8
+ 55 5580
+ 4401 5583
= 5584 337
imp 5582 5585
imp 332 5586
all 5587
+ 636 1867
+ 4408 5589
= 5590 8
+ 55 5589
+ 4412 5592
= 5593 213
imp 5591 5594
imp 342 5595
all 5596
all 5597
+ 4230 1
+ 1865 5599
+ 650 5600
+ 5601 96
= 5602 8
+ 51 5601
+ 5604 350
= 5605 213
imp 5603 5606
imp 342 5607
all 5608
all 5609
all 5610
spec 366 2507 379
spec 5611 3056 5612
spec 5598 54 5613
spec 5588 5423 5614
spec 5579 0 5615
mp 332 5616 385
+ 2435 1829
= 5618 4183
+ 2443 1842
= 5620 4190
+ 2446 3004
= 5622 5476
imp 5621 5623
imp 445 5624
+ 2452 1853
= 5626 8
+ 2455 3012
= 5628 449
imp 5627 5629
imp 445 5630
all 5631
+ 2825 1867
= 5633 8
+ 2828 3019
= 5635 213
imp 5634 5636
imp 454 5637
all 5638
all 5639
+ 5600 96
= 5641 8
+ 51 5600
+ 5643 460
= 5644 213
imp 5642 5645
imp 454 5646
all 5647
all 5648
all 5649
spec 475 2435 476
spec 5650 1829 5651
spec 5640 1 5652
spec 5632 4183 5653
spec 5625 8 5654
mp 445 5655 482
= 1120 625
= 1127 639
= 1129 1083
imp 5658 5659
imp 332 5660
+ 1135 651
= 5662 8
+ 1138 654
= 5664 337
imp 5663 5665
imp 332 5666
all 5667
+ 2824 1866
= 5669 8
+ 2867 1913
= 5671 213
imp 5670 5672
imp 342 5673
all 5674
all 5675
+ 5599 96
= 5677 8
+ 51 5599
+ 5679 350
= 5680 213
imp 5678 5681
imp 342 5682
all 5683
all 5684
all 5685
spec 366 869 379
spec 5686 623 5687
spec 5676 54 5688
spec 5668 625 5689
spec 5661 20 5690
mp 332 5691 385
spec 1155 96 1178
mp 330 5693 387
mp 332 5694 385
mp 5657 5692 5695
mp 5619 5656 5696
mp 5571 5617 5697
= 256 5568
= 111 4946
= 4106 0
+ 4946 0
= 4107 5702
imp 5701 5703
imp 5700 5704
= 4129 0
= 4130 11
imp 5706 5707
imp 2917 5708
all 5709
= 202 8
= 3636 11
imp 183 5712
imp 5711 5713
all 5714
all 5715
spec 190 96 281
spec 5716 256 5717
spec 5710 4382 5718
spec 5705 5568 5719
mp 4518 5720 4999
+ 54 28
+ 54 119
= 5723 0
+ 55 2251
+ 4543 5725
+ 2093 2251
= 5727 3056
+ 4192 4707
= 5729 5572
+ 55 4707
+ 4552 5731
= 5732 5575
imp 5730 5733
imp 332 5734
+ 4205 4717
= 5736 8
+ 55 4717
+ 4561 5738
= 5739 337
imp 5737 5740
imp 332 5741
all 5742
+ 4218 4728
= 5744 8
+ 55 4728
+ 4571 5746
= 5747 213
imp 5745 5748
imp 342 5749
all 5750
all 5751
spec 5041 2251 5042
spec 5752 54 5753
spec 5743 3056 5754
spec 5735 0 5755
mp 332 5756 385
= 3069 3004
imp 4597 5758
imp 445 5759
= 3074 449
imp 2029 5761
imp 445 5762
all 5763
+ 2041 2165
= 5765 213
imp 4606 5766
imp 454 5767
all 5768
all 5769
spec 5073 2005 5074
spec 5770 1 5771
spec 5764 1829 5772
spec 5760 8 5773
mp 445 5774 482
mp 2007 5775 4663
mp 5728 5757 5776
= 28 5725
= 119 0
= 5723 4670
imp 5779 5780
imp 4669 5781
= 117 0
+ 54 117
= 5784 11
imp 5783 5785
imp 398 5786
all 5787
spec 404 28 405
spec 5788 4543 5789
spec 5782 5725 5790
mp 4667 5791 4700
+ 4702 5004
+ 2251 5003
= 5794 2251
+ 4707 5008
= 5796 4707
+ 4711 5011
= 5798 5731
imp 5797 5799
imp 332 5800
+ 4717 5016
= 5802 8
+ 4721 5019
= 5804 337
imp 5803 5805
imp 332 5806
all 5807
+ 4728 5025
= 5809 8
+ 4733 5028
= 5811 213
imp 5810 5812
imp 342 5813
all 5814
all 5815
+ 4746 350
= 5817 213
imp 4745 5818
imp 342 5819
all 5820
all 5821
all 5822
spec 366 2251 379
spec 5823 5003 5824
spec 5816 54 5825
spec 5808 2251 5826
spec 5801 0 5827
mp 332 5828 385
+ 2143 2578
= 5830 2143
imp 4760 5831
imp 445 5832
+ 2153 2589
= 5834 449
imp 2152 5835
imp 445 5836
all 5837
+ 2165 5060
= 5839 213
imp 4769 5840
imp 454 5841
all 5842
all 5843
+ 4779 460
= 5845 213
imp 4778 5846
imp 454 5847
all 5848
all 5849
all 5850
spec 475 2005 476
spec 5851 2131 5852
spec 5844 1 5853
spec 5838 2005 5854
spec 5833 8 5855
mp 445 5856 482
mp 2133 5857 4829
mp 5795 5829 5858
= 119 4836
imp 88 5860
imp 4835 5861
spec 2923 0 2924
spec 1196 4702 5863
spec 5862 5004 5864
mp 4833 5865 4895
mp 5109 5866 5145
subst 5779 5793 5725 5859 5867
mp 5778 5792 5868
subst 5724 5726 5568 5777 5869
spec 193 28 281
subst 5701 5722 5568 5870 5871
mp 5699 5721 5872
subst 5567 5569 5424 5698 5873
mp 5544 5566 5874
mp 4832 5875 4938
subst 5409 5425 5319 5543 5876
mp 5408 5422 5877
subst 5318 5320 4180 5407 5878
spec 193 4116 281
subst 5315 5316 4180 5879 5880
mp 5291 5314 5881
= 1 5003
spec 500 5003 501
= 1 2131
spec 1213 2131 1214
= 1 764
spec 3113 764 3114
= 1 2114
imp 486 5889
spec 4693 1 4694
spec 5890 1 5891
mp 498 5892 504
mp 5887 5888 5893
mp 5885 5886 5894
mp 5883 5884 5895
mp 5290 5882 5896
subst 4178 5155 4180 5289 5897
subst 4178 4180 4169 5153 5898
mp 4175 4176 5899
intro 5900
mp 4128 4173 5901
+ 4118 0
= 5903 4107
imp 5904 83
all 5905
imp 5906 83
+ 4134 0
= 5908 4130
imp 5909 83
all 5910
imp 5911 83
+ 4130 8
= 4140 5913
imp 5914 83
all 5915
imp 5916 83
imp 166 5917
imp 5912 5918
+ 4368 0
= 5920 4153
imp 5921 83
all 5922
imp 5923 83
+ 4370 0
+ 4153 8
= 5925 5926
imp 5927 83
all 5928
imp 5929 83
imp 92 5930
imp 5924 5931
all 5932
s 204
+ 5934 4229
+ 5935 0
= 5936 96
imp 5937 83
all 5938
imp 5939 83
+ 5935 20
+ 5941 0
= 5942 119
imp 5943 83
all 5944
imp 5945 83
imp 92 5946
imp 5940 5947
all 5948
all 5949
spec 128 4168 281
spec 5950 4115 5951
spec 5933 147 5952
spec 5919 8 5953
= 112 4106
imp 5955 83
all 5956
imp 5957 83
= 3617 8
imp 5959 83
all 5960
imp 5961 83
= 5908 3147
imp 5963 83
all 5964
imp 5965 83
imp 5962 5966
imp 3145 5967
= 3157 202
imp 5969 83
all 5970
imp 5971 83
+ 202 8
= 3163 5973
imp 5974 83
all 5975
imp 5976 83
imp 92 5977
imp 5972 5978
all 5979
+ 5934 0
= 5981 96
imp 5982 83
all 5983
imp 5984 83
+ 5934 20
+ 5986 0
= 5987 119
imp 5988 83
all 5989
imp 5990 83
imp 92 5991
imp 5985 5992
all 5993
all 5994
spec 128 254 281
spec 5995 96 5996
spec 5980 96 5997
spec 5968 256 5998
= 3141 8
imp 6000 83
all 6001
imp 6002 83
imp 4541 6003
spec 94 254 281
spec 6004 96 6005
mp 255 6006 281
mp 3134 5999 6007
= 96 256
imp 2497 5962
spec 94 96 281
spec 6010 256 6011
= 0 4106
refl 256
law 6014
subst 6013 256 96 281 6015
mp 6009 6012 6016
mp 5958 6008 6017
mp 5907 5954 6018
mp 178 6019 281
mp 4124 5902 6020
mp 4114 4117 6021
intro 6022
mp 4103 4105 6023
mp 92 4102 6024
imp 530 4098
spec 226 8 281
spec 6026 0 6027
+ 4118 8
s 6029
+ 6030 0
= 6031 6029
imp 6032 83
all 6033
imp 6034 83
+ 4168 0
spec 143 6036 281
+ 4107 130
+ 6038 0
= 6039 6029
imp 6040 83
all 6041
imp 6042 83
= 6031 6038
imp 6044 83
all 6045
imp 6046 83
+ 4134 20
s 6048
+ 6049 0
+ 4130 524
= 6050 6051
imp 6052 83
all 6053
imp 6054 83
+ 6051 0
= 6056 8
imp 6057 83
all 6058
imp 6059 83
= 6050 8
imp 6061 83
all 6062
imp 6063 83
imp 6060 6064
imp 6055 6065
+ 4368 96
s 6067
+ 6068 0
= 6069 20
imp 6070 83
all 6071
imp 6072 83
= 6069 8
imp 6074 83
all 6075
imp 6076 83
imp 92 6077
imp 6073 6078
all 6079
+ 4115 9
s 6036
spec 109 6082 281
spec 6080 6081 6083
spec 6066 6036 6084
+ 6082 1
= 6086 6081
spec 6045 1 281
+ 6030 1
= 6089 0
= 0 6038
= 6038 0
+ 421 2004
+ 51 6093
+ 5424 6094
+ 5423 6093
= 6096 4179
+ 610 2014
+ 5428 6098
= 6099 4194
+ 51 6098
+ 5431 6101
= 6102 4199
imp 6100 6103
imp 330 6104
+ 624 2025
+ 5436 6106
= 6107 8
+ 51 6106
+ 5439 6109
= 6110 337
imp 6108 6111
imp 330 6112
all 6113
+ 638 2038
+ 5445 6115
= 6116 8
+ 51 6115
+ 5448 6118
= 6119 213
imp 6117 6120
imp 635 6121
all 6122
all 6123
spec 5465 6093 5466
spec 6124 54 6125
spec 6114 4179 6126
spec 6105 0 6127
mp 330 6128 387
+ 5476 3824
= 6130 2735
imp 4253 6131
imp 332 6132
+ 5483 3832
= 6134 337
imp 4260 6135
imp 332 6136
all 6137
+ 55 2038
+ 5491 6139
= 6140 213
imp 4268 6141
imp 342 6142
all 6143
all 6144
spec 5505 2004 5506
spec 6145 54 6146
spec 6138 2724 6147
spec 6133 8 6148
mp 332 6149 385
mp 4251 6150 4352
mp 6097 6129 6151
= 9 6094
= 6038 5547
imp 727 6154
imp 5546 6155
= 6051 11
imp 733 6157
imp 5551 6158
all 6159
spec 5562 9 5563
spec 6160 5424 6161
spec 6156 6094 6162
mp 5544 6163 5874
+ 4543 4703
+ 2093 2297
= 6166 6093
+ 4192 4708
= 6168 6098
+ 4552 4712
= 6170 6101
imp 6169 6171
imp 445 6172
+ 4205 4718
= 6174 8
+ 4561 4722
= 6176 449
imp 6175 6177
imp 445 6178
all 6179
+ 4218 4730
= 6181 8
+ 4571 4734
= 6183 213
imp 6182 6184
imp 454 6185
all 6186
all 6187
spec 4590 2297 4591
spec 6188 1 6189
spec 6180 6093 6190
spec 6173 0 6191
mp 445 6192 482
= 3911 3824
imp 5048 6194
imp 332 6195
= 3918 337
imp 3917 6197
imp 332 6198
all 6199
+ 2041 4770
= 6201 213
imp 5059 6202
imp 342 6203
all 6204
all 6205
spec 4623 2131 4624
spec 6206 54 6207
spec 6200 2004 6208
spec 6196 8 6209
mp 332 6210 385
mp 3904 6211 5106
mp 6167 6193 6212
= 399 4670
imp 183 6214
imp 4669 6215
spec 913 4543 914
spec 6216 4703 6217
mp 4667 6218 4700
mp 4832 6219 4938
subst 856 6165 6094 6213 6220
subst 727 321 6094 6221 950
mp 6153 6164 6222
subst 6092 6095 4180 6152 6223
refl 6081
law 6225
subst 6091 6081 4180 6224 6226
= 6082 4180
= 6030 5292
= 6089 5294
imp 486 6230
imp 6229 6231
= 6049 8
+ 6049 1
= 6234 11
imp 486 6235
imp 6233 6236
all 6237
= 6068 8
+ 6068 20
= 6240 11
imp 183 6241
imp 6239 6242
all 6243
all 6244
spec 190 6082 281
spec 6245 1 6246
spec 6238 4180 6247
spec 6232 5154 6248
= 6030 0
+ 54 6036
+ 54 6029
= 6252 0
= 6036 5319
= 6029 0
= 6252 4670
imp 6255 6256
imp 4669 6257
= 6048 0
+ 54 6048
= 6260 11
imp 6259 6261
imp 398 6262
all 6263
spec 404 6036 405
spec 6264 4543 6265
spec 6258 5319 6266
mp 4667 6267 4700
+ 4185 5004
+ 4184 5003
= 6270 4184
+ 4191 5008
= 6272 4191
+ 4196 5011
= 6274 5325
imp 6273 6275
imp 332 6276
+ 4204 5016
= 6278 8
+ 4208 5019
= 6280 337
imp 6279 6281
imp 332 6282
all 6283
+ 4217 5025
= 6285 8
+ 4221 5028
= 6287 213
imp 6286 6288
imp 342 6289
all 6290
all 6291
spec 4243 5003 4244
spec 6292 54 6293
spec 6284 4184 6294
spec 6277 0 6295
mp 332 6296 385
+ 4254 2578
= 6298 4254
imp 5475 6299
imp 330 6300
+ 4261 2589
= 6302 337
imp 5482 6303
imp 330 6304
all 6305
+ 4269 5060
= 6307 213
imp 5490 6308
imp 635 6309
all 6310
all 6311
spec 4285 2131 4286
spec 6312 54 6313
spec 6306 4183 6314
spec 6301 8 6315
mp 330 6316 387
mp 5473 6317 5541
mp 6271 6297 6318
= 6029 4359
imp 88 6320
imp 4358 6321
= 6048 11
imp 183 6323
imp 4363 6324
all 6325
spec 4375 0 4376
spec 6326 4185 6327
spec 6322 5004 6328
mp 4356 6329 5001
mp 5109 6330 5145
subst 6255 6269 5319 6319 6331
mp 6254 6268 6332
subst 6253 5320 4180 5407 6333
spec 193 6036 281
subst 6250 6251 4180 6334 6335
mp 6228 6249 6336
mp 5290 6337 5896
subst 6090 5155 4180 5289 6338
subst 6090 4180 6081 6227 6339
mp 6087 6088 6340
intro 6341
mp 6047 6085 6342
+ 4107 0
= 6344 4118
imp 6345 83
all 6346
imp 6347 83
+ 4130 0
= 6349 4134
imp 6350 83
all 6351
imp 6352 83
+ 4134 8
= 6056 6354
imp 6355 83
all 6356
imp 6357 83
imp 529 6358
imp 6353 6359
+ 4153 0
= 6361 4368
imp 6362 83
all 6363
imp 6364 83
+ 5557 0
+ 4368 8
= 6366 6367
imp 6368 83
all 6369
imp 6370 83
imp 92 6371
imp 6365 6372
all 6373
+ 202 111
s 6375
+ 4229 6376
+ 6377 0
= 6378 96
imp 6379 83
all 6380
imp 6381 83
+ 6377 20
+ 6383 0
= 6384 119
imp 6385 83
all 6386
imp 6387 83
imp 92 6388
imp 6382 6389
all 6390
all 6391
spec 128 4115 281
spec 6392 4168 6393
spec 6374 9 6394
spec 6360 0 6395
+ 4106 0
= 6397 111
imp 6398 83
all 6399
imp 6400 83
+ 4129 0
= 6402 8
imp 6403 83
all 6404
imp 6405 83
= 6349 3623
imp 6407 83
all 6408
imp 6409 83
imp 6406 6410
imp 3621 6411
= 3631 3156
imp 6413 83
all 6414
imp 6415 83
+ 3156 8
= 3637 6417
imp 6418 83
all 6419
imp 6420 83
imp 92 6421
imp 6416 6422
all 6423
+ 4229 0
= 6425 96
imp 6426 83
all 6427
imp 6428 83
+ 4229 20
+ 6430 0
= 6431 119
imp 6432 83
all 6433
imp 6434 83
imp 92 6435
imp 6429 6436
all 6437
all 6438
spec 128 96 281
spec 6439 254 6440
spec 6424 256 6441
spec 6412 96 6442
= 96 254
spec 6010 254 6011
= 0 1776
refl 254
law 6447
subst 6446 254 96 281 6448
mp 6444 6445 6449
mp 3609 6443 6450
imp 5701 6406
spec 94 256 281
spec 6452 96 6453
mp 257 6454 281
mp 6401 6451 6455
mp 6348 6396 6456
mp 166 6457 281
mp 6043 6343 6458
mp 6035 6037 6459
intro 6460
mp 224 6028 6461
mp 158 6025 6462
intro 6463
intro 6464
gen 6465
gen 6466
gen 6467
gen 6468
mp 263 4094 6469
intro 6470
mp 266 3674 6471
intro 6472
mp 269 1720 6473
intro 6474
mp 272 1276 6475
intro 6476
mp 275 522 6477
intro 6478
intro 6479
imp 158 83
spec 180 0 281
spec 179 8 6482
mp 6481 6483 281
mp 166 281 6484
intro 6485
dne 6486
intro 6487
gen 6488
gen 6489
mp 227 6480 6490
intro 6491
* 4229 8
+ 6493 203
* 202 8
+ 6495 111
+ 6494 6496
= 6497 0
* 204 0
+ 6499 206
+ 4229 202
* 6501 8
+ 6502 3155
= 6503 0
+ 70 206
* 96 8
+ 6506 3155
+ 6506 0
= 6507 6508
refl 6505
law 6510
subst 6509 206 8 281 6511
+ 64 3155
= 6503 6513
refl 6500
law 6515
subst 6514 204 20 281 6516
subst 6504 6505 213 6512 6517
* 0 203
* 0 202
+ 96 111
+ 6520 6521
+ 6519 6522
= 0 6503
+ 6519 6520
+ 6525 6521
* 8 202
* 8 4229
+ 6527 6528
+ 6529 0
+ 6528 0
+ 6527 6531
= 6530 6532
* 20 4229
+ 6534 8
+ 6535 0
+ 6534 11
= 6536 6537
all 6538
spec 26 6519 281
spec 6539 6520 6540
spec 6533 6521 6541
+ 6525 206
+ 6529 3155
= 6544 6530
+ 0 203
= 3617 6546
spec 18 111 281
spec 6547 96 6548
refl 6543
law 6550
subst 6545 206 6521 6549 6551
+ 0 3155
= 6503 6553
= 6502 0
+ 203 202
* 6556 0
+ 202 4229
* 6558 8
= 6559 0
+ 210 208
+ 6495 6493
= 6562 0
+ 6519 208
+ 6527 6493
+ 6527 0
= 6565 6566
* 4229 0
* 0 4229
= 6568 6569
spec 66 202 281
spec 6570 0 6571
refl 6564
law 6573
subst 6567 208 6520 6572 6574
+ 0 6493
= 6562 6576
= 208 6520
spec 66 203 281
spec 6578 0 6579
refl 6561
law 6581
subst 6577 210 6519 6580 6582
subst 6563 6564 6525 6575 6583
* 6558 0
+ 208 6568
= 6585 6586
+ 4229 8
* 6588 0
+ 6568 59
= 6589 6590
all 6591
spec 80 203 281
spec 6592 202 6593
spec 6587 0 6594
subst 6560 6561 6525 6584 6595
= 6502 64
+ 0 4229
= 6425 6598
spec 18 202 281
spec 6599 203 6600
refl 6499
law 6602
subst 6597 204 6556 6601 6603
subst 6555 6557 6525 6596 6604
subst 6554 6499 6525 6605 6516
subst 6504 6543 6526 6552 6606
subst 6504 6526 6523 6542 6607
subst 6524 6500 6523 6608 6516
+ 6520 111
+ 6519 96
+ 6610 6611
+ 6528 203
+ 6527 111
+ 6613 6614
= 6615 0
+ 6519 6521
+ 6520 6617
+ 6528 6566
= 6619 6532
v n8
* 20 6621
+ 6622 11
+ 6622 0
+ 8 6624
= 6623 6625
all 6626
spec 37 6520 281
spec 6627 6519 6628
spec 6620 6521 6629
+ 111 6611
+ 6520 6631
+ 203 6614
+ 6528 6633
= 6634 6531
= 6633 0
+ 6519 206
+ 6527 3155
= 6638 6566
refl 6637
law 6640
subst 6639 206 6521 6549 6641
+ 203 6566
+ 6527 3617
= 6643 6644
+ 202 11
+ 8 3631
= 6646 6647
all 6648
spec 37 111 281
spec 6649 6519 6650
spec 6645 96 6651
subst 6636 6637 6617 6642 6652
refl 6632
law 6654
subst 6635 6631 6617 6653 6655
+ 6613 0
+ 6528 3617
= 6657 6658
+ 6622 8
+ 6660 0
= 6661 6623
all 6662
spec 26 6520 281
spec 6663 111 6664
spec 6659 6611 6665
subst 6616 6632 6618 6656 6666
subst 6616 6618 6523 6630 6667
+ 6610 211
+ 6613 6496
= 6670 6657
+ 0 111
= 6496 6672
refl 211
law 6674
subst 6673 210 6519 6580 6675
refl 6669
law 6677
subst 6671 211 6611 6676 6678
+ 0 6496
= 6497 6680
= 6494 6546
refl 209
law 6683
subst 6682 208 6520 6572 6684
refl 212
law 6686
subst 6681 209 6610 6685 6687
subst 6498 6669 6612 6679 6688
subst 6498 6612 6523 6668 6689
subst 6498 6523 6500 6609 6690
subst 6498 6500 213 6518 6691
intro 6692
intro 6693
gen 6694
gen 6695
gen 6696
gen 6697
gen 6698
gen 6699
gen 6700
mp 223 6492 6701
intro 6702
+ 622 8
= 0 6704
= 6704 0
spec 6 0 281
= 6704 16
refl 196
law 6709
subst 6708 195 1 2270 6710
subst 6706 5 0 6707 6711
subst 6705 196 0 6712 6710
subst 183 0 196 6713 281
intro 6714
gen 6715
gen 6716
gen 6717
mp 201 6703 6718
intro 6719
spec 18 0 281
spec 17 54 6721
+ 8 54
= 0 6723
= 6723 0
s 2
s 927
= 6727 147
refl 6726
law 6729
subst 6728 2 0 426 6730
addS 0 1
law 6732
subst 6725 6726 147 6731 6733
refl 1960
law 6735
subst 6724 1960 147 6734 6736
subst 325 1960 192 6722 6737
gen 6738
mp 194 6720 6739
intro 6740
+ 8 20
+ 20 96
= 6743 28
refl 6742
law 6745
subst 6744 20 0 281 6746
+ 0 96
= 206 6748
refl 184
law 6750
subst 6749 96 8 281 6751
subst 4674 6742 11 6747 6752
intro 6753
intro 6754
gen 6755
gen 6756
gen 6757
gen 6758
mp 191 6741 6759
intro 6760
= 0 8
imp 6762 83
spec 169 0 281
spec 168 8 6764
imp 1277 4098
spec 160 8 281
spec 6766 0 6767
mp 154 6768 281
mp 158 6765 6769
imp 183 105
spec 94 8 281
spec 6771 0 6772
refl 0
law 6774
subst 6762 0 8 281 6775
mp 88 6773 6776
mp 92 281 6777
intro 6778
mp 6763 6770 6779
intro 6780
gen 6781
gen 6782
mp 181 6761 6783
intro 6784
= 131 20
imp 6786 83
all 6787
imp 6788 83
spec 143 8 281
= 525 20
imp 6791 83
all 6792
imp 6793 83
imp 92 529
imp 6794 6795
= 1248 20
imp 6797 83
all 6798
imp 6799 83
= 1248 8
imp 6801 83
all 6802
imp 6803 83
imp 92 6804
imp 6800 6805
all 6806
spec 109 9 281
spec 6807 0 6808
spec 6796 8 6809
imp 183 83
imp 6811 529
imp 105 6812
spec 169 8 281
spec 6813 0 6814
mp 92 6815 281
mp 162 6816 281
mp 166 6810 6817
mp 158 6818 281
mp 6789 6790 6819
intro 6820
dne 6821
intro 6822
intro 6823
gen 6824
gen 6825
mp 174 6785 6826
intro 6827
spec 152 0 281
mp 146 6829 281
spec 1250 0 281
= 1683 0
= 0 96
= 0 117
refl 119
law 6835
subst 6834 119 20 281 6836
refl 20
law 6838
subst 6833 20 119 6837 6839
= 1683 112
= 0 20
refl 8
law 6843
subst 6842 8 147 281 6844
+ 54 6748
+ 96 147
+ 111 9
= 0 6848
= 6848 0
+ 96 192
+ 111 321
= 6852 0
+ 54 97
+ 54 1239
= 6855 192
= 112 6672
spec 18 96 281
spec 6857 0 6858
refl 6854
law 6860
subst 6856 97 6748 6859 6861
+ 111 192
+ 54 112
= 6863 6864
+ 203 11
+ 8 3617
= 6866 6867
all 6868
spec 37 96 281
spec 6869 54 6870
spec 6865 0 6871
subst 6853 6854 6846 6862 6872
= 6848 112
refl 6847
law 6875
subst 6874 147 192 6738 6876
subst 6850 6851 6846 6873 6877
subst 6849 6847 6846 6878 6876
+ 348 0
+ 2498 8
= 6881 0
+ 2498 0
= 6883 6864
+ 321 0
= 6885 1996
all 6886
spec 26 54 281
spec 6887 96 6888
spec 6884 0 6889
subst 6882 6854 6846 6862 6890
= 1683 16
+ 96 54
spec 6857 54 6858
+ 111 54
= 0 6895
= 6895 0
s 4960
+ 111 1
s 6899
= 6900 147
refl 6898
law 6902
subst 6901 4960 96 4962 6903
addS 96 1
law 6905
subst 6897 6898 524 6904 6906
refl 6893
law 6908
subst 6896 6893 524 6907 6909
subst 2420 6893 348 6894 6910
refl 525
law 6912
subst 6892 524 348 6911 6913
subst 6832 6880 6846 6891 6914
subst 6832 6846 6847 6879 6915
subst 6841 147 8 6845 6916
subst 6832 119 20 6840 6917
mp 6791 6831 6918
intro 6919
mp 1252 281 6920
intro 6921
gen 6922
mp 150 6830 6923
intro 6924
dne 6925
mp 6794 281 6926
intro 6927
= 96 97
subst 6762 0 1 281 6775
= 0 4960
refl 2519
law 6932
subst 6931 2519 20 2521 6933
subst 6929 1 0 6930 6934
subst 909 28 8 281 6935
mp 40 281 6936
intro 6937
dne 6938
mp 6794 281 6939
intro 6940
mp 146 6928 6941
intro 6942
dne 6943
mp 6794 281 6944
intro 6945
gen 6946
mp 91 281 6947
intro 6948
dne 6949
intro 6950
intro 6951
gen 6952
gen 6953
mp 170 6828 6954
intro 6955
= 11 130
imp 6957 83
all 6958
imp 6959 83
imp 224 6960
all 6961
imp 160 6962
all 6963
imp 86 83
= 11 1
imp 6966 83
all 6967
imp 6968 83
imp 6965 6969
all 6970
ind 160
spec 86 0 281
mp 86 281 6973
intro 6974
dne 6975
intro 6976
gen 6977
mp 6971 6972 6978
= 28 524
imp 6980 83
all 6981
imp 6982 83
spec 137 0 281
spec 136 20 6984
imp 3654 83
= 11 111
imp 6987 83
all 6988
imp 6989 83
imp 6986 6990
spec 6991 0 281
= 1248 9
imp 6993 83
all 6994
imp 6995 83
imp 3654 6996
spec 137 20 281
spec 6997 0 6998
mp 105 6999 281
subst 6804 147 8 6845 7000
mp 6794 281 7001
intro 7002
mp 1277 6992 7003
mp 4098 6985 7004
subst 1750 147 8 6845 7005
mp 6983 281 7006
intro 7007
gen 7008
mp 150 6830 7009
intro 7010
dne 7011
mp 6960 281 7012
intro 7013
= 11 524
imp 7015 83
all 7016
imp 7017 83
spec 86 9 281
subst 7018 1 0 6930 7019
mp 6960 281 7020
intro 7021
mp 146 7014 7022
intro 7023
dne 7024
intro 7025
gen 7026
intro 7027
gen 7028
mp 6964 6979 7029
mp 161 6956 7030
intro 7031
= 147 1
imp 7033 83
= 9 147
imp 7035 83
all 7036
imp 7037 83
imp 7034 7038
imp 152 7039
all 7040
imp 498 83
= 1 147
imp 7043 83
all 7044
imp 7045 83
imp 7042 7046
ind 152
mp 498 281 504
intro 7049
dne 7050
intro 7051
mp 7047 7048 7052
= 147 147
spec 7036 0 281
mp 7054 7055 439
intro 7056
intro 7057
intro 7058
gen 7059
mp 7041 7053 7060
mp 153 7032 7061
intro 7062
nz 0
law 7064
= 247 927
+ 0 9
= 7067 2
= 9 1
imp 7068 7069
+ 0 130
= 7071 16
imp 7072 732
all 7073
spec 49 147 281
spec 7074 1 7075
spec 7070 8 7076
= 0 2519
refl 927
law 7079
subst 7078 927 8 929 7080
subst 1552 8 927 7081 281
+ 54 16
= 0 1285
+ 399 8
= 7085 0
= 1997 192
= 28 45
spec 18 8 281
spec 7088 0 7089
refl 1996
law 7091
subst 7087 11 16 7090 7092
+ 399 0
= 7094 5722
spec 6887 8 6888
spec 7095 0 7096
subst 7086 1996 7083 7093 7097
= 1285 16
spec 7088 54 7089
+ 20 54
= 0 7101
= 7101 0
s 2519
= 7104 147
refl 6727
law 7106
subst 7105 927 8 929 7107
addS 8 1
law 7109
subst 7103 6727 9 7108 7110
refl 6723
law 7112
subst 7102 6723 9 7111 7113
subst 727 6723 321 7100 7114
refl 10
law 7116
subst 7099 9 321 7115 7117
subst 1552 6885 7083 7098 7118
subst 7084 10 7083 7119 7117
+ 8 192
+ 20 321
= 7122 0
+ 20 192
= 7124 5722
+ 96 11
+ 8 97
= 7126 7127
all 7128
spec 37 8 281
spec 7129 54 7130
spec 7125 0 7131
subst 7123 1996 7083 7093 7132
= 538 28
refl 247
law 7135
subst 7134 147 192 6738 7136
subst 1097 7121 7083 7133 7137
subst 1097 7083 10 7120 7138
subst 1097 10 927 7082 7139
mp 7066 7077 7140
mp 7033 7065 7141
mp 83 281 7142
intro 7143
gen 7144
mp 141 281 7145
intro 7146
dne 7147
intro 7148
gen 7149
mp 144 7063 7150
intro 7151
= 525 130
imp 7153 83
all 7154
imp 7155 83
spec 7154 0 281
= 1670 147
= 0 119
refl 28
law 7160
subst 7159 28 8 281 7161
subst 6842 8 28 7162 6844
= 1670 0
+ 54 45
+ 45 54
+ 8 96
+ 7167 54
= 7168 0
+ 0 399
= 7121 1996
spec 37 0 281
spec 36 54 7172
spec 7171 20 7173
+ 0 7101
+ 8 6893
= 7176 11
= 97 6748
spec 18 20 281
spec 7178 54 7179
refl 7175
law 7181
subst 7177 7101 399 7180 7182
+ 7167 0
= 7184 7127
spec 26 0 281
spec 25 20 7186
spec 7185 54 7187
subst 7169 7175 7170 7183 7188
subst 7169 7170 7165 7174 7189
s 45
= 0 7168
+ 45 1
s 7193
+ 7167 1
s 7195
= 7196 147
add0 45
law 7198
refl 7194
law 7200
subst 7197 7193 45 7199 7201
addS 45 1
law 7203
subst 7169 7194 7191 7202 7204
refl 7166
law 7206
subst 7192 7166 7191 7205 7207
= 4106 147
spec 7178 0 7179
subst 7209 28 45 7210 6015
subst 5701 7191 7166 7208 7211
subst 5701 7166 7165 7190 7212
subst 6013 256 7165 7213 6015
+ 348 8
= 7215 0
= 5723 192
refl 5722
law 7218
subst 7217 28 45 7210 7219
= 6880 6854
spec 6887 20 6888
spec 7221 0 7222
subst 7216 5722 7165 7220 7223
= 1670 16
= 0 6893
= 6893 0
= 6898 147
refl 7104
law 7229
subst 7228 2519 20 2521 7230
addS 20 1
law 7232
subst 7227 7104 130 7231 7233
refl 7101
law 7235
subst 7226 7101 130 7234 7236
subst 733 7101 399 7180 7237
refl 131
law 7239
subst 7225 130 399 7238 7240
subst 7164 7094 7165 7224 7241
subst 7164 7165 256 7214 7242
subst 7158 28 8 7163 7243
mp 132 7157 7244
intro 7245
mp 7156 281 7246
intro 7247
gen 7248
mp 91 281 7249
intro 7250
dne 7251
intro 7252
gen 7253
gen 7254
mp 138 7152 7255
intro 7256
+ 4151 0
= 7258 117
imp 7259 83
all 7260
imp 7261 83
+ 6375 0
= 7263 4151
imp 7264 83
all 7265
imp 7266 83
+ 4151 11
= 7268 117
spec 7265 11 281
+ 6375 21
= 7271 6748
= 0 203
= 0 3636
refl 3147
law 7275
subst 7274 3147 111 281 7276
refl 111
law 7278
subst 7273 111 3147 7277 7279
= 7271 3637
= 0 1239
refl 97
law 7283
subst 7282 97 20 281 7284
subst 6833 20 97 7285 6839
= 7271 0
+ 96 203
+ 8 7288
+ 0 7289
+ 3147 97
+ 3636 1239
= 0 7292
= 7292 0
+ 8 203
+ 7295 6748
+ 20 202
+ 8 111
+ 7297 7298
= 7299 0
+ 0 7288
+ 8 7301
spec 7129 0 7130
spec 35 7288 7303
+ 203 6748
+ 8 7305
+ 202 7298
+ 20 7307
= 7308 28
= 7307 0
+ 0 4151
+ 8 6375
= 7312 11
+ 0 202
= 3631 7314
spec 18 203 281
spec 7315 96 7316
refl 7311
law 7318
subst 7313 4151 7288 7317 7319
+ 4229 11
+ 8 6425
= 7321 7322
all 7323
spec 37 203 281
spec 7324 0 7325
spec 6648 96 7326
subst 7310 7311 7301 7320 7327
refl 7306
law 7329
subst 7309 7305 7301 7328 7330
+ 7297 0
+ 20 3631
= 7332 7333
+ 119 0
= 7335 7126
all 7336
spec 26 8 281
spec 7337 203 7338
spec 7334 6748 7339
subst 7300 7306 7302 7331 7340
subst 7300 7302 7290 7304 7341
+ 7295 97
+ 7297 1239
= 7344 7332
refl 7343
law 7346
subst 7345 97 6748 6859 7347
+ 0 1239
= 7292 7349
spec 7315 8 7316
refl 7291
law 7352
subst 7350 3147 7295 7351 7353
subst 7294 7343 7296 7348 7354
subst 7294 7296 7290 7342 7355
subst 7293 7291 7290 7356 7353
+ 7288 16
+ 111 202
+ 7359 6742
= 7360 0
+ 0 7295
+ 96 7362
+ 8 7297
+ 111 7364
= 7365 0
+ 96 7295
+ 0 7367
+ 111 7297
+ 8 7369
= 7370 11
+ 111 28
+ 20 112
= 7372 7373
spec 6869 8 6870
spec 7374 203 7375
refl 7368
law 7377
subst 7371 7367 7289 7376 7378
+ 111 11
+ 8 112
= 7380 7381
spec 6869 0 6870
spec 7382 7295 7383
subst 7366 7368 7290 7379 7384
+ 203 16
+ 96 7386
+ 202 6742
+ 111 7388
= 7389 112
= 7388 0
+ 0 3147
+ 8 3636
= 7393 11
refl 7392
law 7395
subst 7394 3147 7295 7351 7396
spec 6648 8 7326
subst 7391 7392 7362 7397 7398
refl 7387
law 7400
subst 7390 7386 7362 7399 7401
+ 7359 0
+ 111 3631
= 7403 7404
+ 3147 0
= 7406 6866
all 7407
spec 26 96 281
spec 7408 203 7409
spec 7405 16 7410
subst 7361 7387 7363 7402 7411
subst 7361 7363 7290 7385 7412
+ 7288 11
+ 7359 21
= 7415 7403
refl 7414
law 7417
subst 7416 11 16 7090 7418
+ 0 21
= 7271 7420
refl 7268
law 7422
subst 7421 4151 7288 7317 7423
subst 7287 7414 7358 7419 7424
subst 7287 7358 7290 7413 7425
subst 7287 7290 7291 7357 7426
subst 7281 97 20 7286 7427
subst 7272 3147 111 7280 7428
mp 7269 7270 7429
intro 7430
mp 7267 281 7431
intro 7432
gen 7433
mp 100 281 7434
intro 7435
dne 7436
mp 7262 281 7437
intro 7438
gen 7439
mp 115 281 7440
intro 7441
dne 7442
intro 7443
intro 7444
gen 7445
gen 7446
gen 7447
gen 7448
mp 129 7257 7449
intro 7450
= 112 20
imp 7452 83
all 7453
imp 7454 83
= 3617 96
imp 7456 83
all 7457
imp 7458 83
= 7380 20
spec 7457 11 281
+ 203 21
= 7462 0
= 7462 16
= 0 111
= 0 2918
refl 1239
law 7467
subst 7466 1239 96 281 7468
refl 96
law 7470
subst 7465 96 1239 7469 7471
+ 0 7298
+ 1239 0
+ 2918 8
= 0 7475
= 7475 0
+ 7298 0
+ 20 203
+ 7479 8
= 7480 0
+ 8 6672
spec 35 111 7303
+ 20 3147
= 7484 28
spec 6547 0 6548
refl 7381
law 7487
subst 7485 112 6672 7486 7488
+ 7479 0
+ 20 3617
= 7490 7491
spec 7337 111 7338
spec 7492 0 7493
subst 7481 7381 7482 7489 7494
subst 7481 7482 7473 7483 7495
= 7475 16
spec 6547 8 6548
refl 7474
law 7499
subst 7497 1239 7298 7498 7500
subst 7477 7478 7473 7496 7501
subst 7476 7474 7473 7502 7500
+ 111 16
+ 203 6742
= 7505 0
+ 8 2918
= 7507 11
refl 7349
law 7509
subst 7508 1239 7298 7498 7510
spec 6649 0 6650
spec 6868 8 7512
subst 7506 7349 7473 7511 7513
= 7462 3617
refl 7380
law 7516
subst 7515 11 16 7090 7517
subst 7463 7504 7473 7514 7518
subst 7463 7473 7474 7503 7519
subst 7464 1239 96 7472 7520
subst 7463 97 20 7286 7521
mp 7460 7461 7522
intro 7523
mp 7459 281 7524
intro 7525
gen 7526
mp 100 281 7527
intro 7528
dne 7529
mp 7455 281 7530
intro 7531
gen 7532
mp 100 281 7533
intro 7534
dne 7535
intro 7536
intro 7537
gen 7538
gen 7539
gen 7540
mp 110 7451 7541
intro 7542
= 927 0
spec 90 1 281
= 2519 0
subst 7546 8 0 281 929
mp 7544 7545 7547
intro 7548
intro 7549
gen 7550
gen 7551
mp 95 7543 7552
intro 7553
spec 84 0 281
mp 6 7555 6707
intro 7556
gen 7557
mp 87 7554 7558
intro 7559
* 184 8
= 7561 0
* 0 21
* 8 184
= 7564 0
* 0 20
+ 7566 64
* 8 96
* 8 20
+ 7568 7569
= 7570 0
+ 70 64
+ 6506 7569
= 7573 6508
spec 66 0 281
spec 65 8 7575
refl 7572
law 7577
subst 7574 64 59 7576 7578
+ 0 7569
= 7570 7580
spec 65 20 7575
refl 7567
law 7583
subst 7581 7566 70 7582 7584
subst 7571 7572 77 7579 7585
* 8 97
+ 7568 59
= 7587 7588
spec 74 0 281
spec 73 20 7590
spec 7589 8 7591
subst 7565 7567 77 7586 7592
* 184 0
* 0 184
= 7594 7595
spec 66 21 281
spec 7596 0 7597
subst 7562 7563 77 7593 7598
gen 7599
gen 7600
gen 7601
mp 81 7560 7602
intro 7603
* 20 247
* 20 147
+ 69 7606
= 7605 7607
imp 72 7608
all 7609
* 8 2
* 8 1
+ 59 7612
= 7611 7613
ind 72
* 20 927
= 7616 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 7620 7621
* 20 1
= 0 7623
mul0 8
law 7625
refl 7612
law 7627
subst 7624 7612 1 7626 7628
refl 7619
law 7630
subst 7622 1 7612 7629 7631
= 0 7620
add0 59
law 7634
subst 7633 7619 59 7635 7631
subst 7618 7619 7613 7632 7636
= 7616 70
refl 7611
law 7639
subst 7638 2 0 426 7640
subst 7617 59 7613 7637 7641
mp 7614 7615 7642
* 96 538
= 7644 0
* 20 12
* 96 254
= 7647 0
+ 68 20
* 96 21
+ 7650 96
= 7651 0
+ 71 20
* 96 20
+ 7654 6506
+ 7655 96
= 7656 0
+ 70 20
+ 69 7658
+ 6506 96
+ 7654 7660
+ 7654 0
= 7661 7662
* 96 9
= 0 7664
mulS 20 0
law 7666
refl 7606
law 7668
subst 7665 7606 7658 7667 7669
refl 7659
law 7671
subst 7663 7658 7606 7670 7672
+ 7655 0
+ 7654 6508
= 7674 7675
* 111 96
+ 7677 8
+ 7678 0
+ 7677 11
= 7679 7680
all 7681
spec 26 69 281
spec 7682 70 7683
spec 7676 20 7684
subst 7657 7659 7607 7673 7685
= 7651 6748
refl 7649
law 7688
subst 7687 68 71 281 7689
subst 7652 7653 7607 7686 7690
mulS 20 11
law 7692
subst 7648 7649 7607 7691 7693
* 96 0
= 7644 7695
addS 8 0
law 7697
refl 7605
law 7699
subst 7696 247 12 7698 7700
subst 7645 7646 7607 7694 7701
intro 7702
gen 7703
mp 7610 7643 7704
gen 7705
gen 7706
mp 75 7604 7707
intro 7708
* 8 147
* 147 8
= 7710 7711
imp 65 7712
all 7713
* 0 1
= 7715 51
ind 65
= 7612 0
= 0 391
refl 51
law 7720
subst 7719 51 1 941 7721
mul0 0
law 7723
subst 7718 1 51 7722 7724
mp 7716 7717 7725
* 20 9
= 7727 0
+ 59 8
+ 69 20
= 7730 0
+ 64 8
* 9 20
= 0 7733
spec 62 0 281
spec 61 8 7735
refl 7711
law 7737
subst 7734 7711 7732 7736 7738
= 7730 45
refl 7729
law 7741
subst 7740 59 64 281 7742
subst 7731 7732 7711 7739 7743
mulS 8 0
law 7745
subst 7728 7729 7711 7744 7746
intro 7747
gen 7748
mp 7714 7726 7749
gen 7750
mp 67 7709 7751
intro 7752
* 9 147
+ 7710 147
= 7754 7755
imp 61 7756
all 7757
* 147 1
+ 7715 1
= 7759 7760
ind 61
* 9 1
= 7763 0
+ 7612 1
= 0 7765
add0 7715
law 7767
refl 7760
law 7769
subst 7766 7760 7715 7768 7770
= 0 7612
refl 7715
law 7773
subst 7772 7715 1 7724 7774
subst 486 7715 7760 7771 7775
mul0 147
law 7777
subst 7764 1 7760 7776 7778
mp 7761 7762 7779
* 130 9
= 7781 0
+ 58 9
* 130 8
+ 7784 130
= 7785 0
+ 60 9
+ 69 8
+ 7788 130
= 7789 0
+ 60 8
s 7791
+ 7788 20
s 7793
= 7794 0
+ 7729 0
s 7796
+ 7730 8
s 7798
= 7799 0
+ 7729 147
+ 7730 9
= 7802 7067
= 0 7727
refl 7710
law 7805
subst 7804 7710 7729 7746 7806
refl 7801
law 7808
subst 7803 7729 7710 7807 7809
= 0 7802
addS 7729 0
law 7812
subst 7811 7801 7797 7813 7809
subst 7800 7801 7755 7810 7814
= 7794 147
+ 7788 0
+ 7621 8
= 7817 7818
+ 7654 8
+ 7820 0
+ 7662 8
= 7821 7822
all 7823
spec 32 59 281
spec 7824 0 7825
spec 7819 8 7826
refl 7792
law 7828
subst 7816 7791 7796 7827 7829
subst 7795 7797 7755 7815 7830
addS 60 8
law 7832
subst 7790 7792 7755 7831 7833
= 7785 7071
refl 7783
law 7836
subst 7835 58 60 281 7837
subst 7786 7787 7755 7834 7838
mulS 9 0
law 7840
subst 7782 7783 7755 7839 7841
intro 7842
gen 7843
mp 7758 7780 7844
gen 7845
mp 63 7753 7846
intro 7847
* 54 147
= 7849 147
imp 56 7850
all 7851
* 54 1
= 7853 1
ind 56
mul0 54
law 7856
mp 7854 7855 7857
* 54 9
= 7859 0
= 604 0
s 327
s 422
= 7863 0
s 55
s 421
= 7866 147
refl 7865
law 7868
subst 7867 55 0 281 7869
= 7863 147
add0 55
law 7872
refl 7862
law 7874
subst 7871 327 55 7873 7875
subst 7864 7865 147 7870 7876
addS 55 1
law 7878
subst 7861 7862 147 7877 7879
mulS 54 0
law 7881
subst 7860 323 147 7880 7882
intro 7883
gen 7884
mp 7852 7858 7885
mp 57 7848 7886
intro 7887
* 1 147
= 7889 1
imp 52 7890
all 7891
* 1 1
= 7893 1
ind 52
mul0 1
law 7896
mp 7894 7895 7897
* 1 9
= 7899 0
= 750 0
add0 51
law 7902
subst 7901 51 1 281 7903
mulS 1 0
law 7905
subst 7900 442 1 7904 7906
intro 7907
gen 7908
mp 7892 7898 7909
mp 53 7888 7910
intro 7911
= 97 28
= 96 20
imp 7913 7914
= 112 11
imp 7916 1192
all 7917
spec 43 20 281
spec 7918 8 7919
spec 7915 0 7920
= 7167 0
spec 17 8 6721
subst 7922 16 11 7923 281
subst 5779 45 11 7924 7210
mp 39 7921 7925
intro 7926
gen 7927
gen 7928
gen 7929
mp 50 7912 7930
intro 7931
+ 20 147
= 7933 247
imp 7934 40
imp 41 7935
all 7936
= 927 2
imp 7938 88
ind 41
subst 7546 2 0 426 281
subst 183 927 0 7941 7081
intro 7942
mp 7939 7940 7943
= 256 12
inj 28 11
law 7946
+ 96 9
= 7948 0
subst 7949 247 12 7698 281
= 0 7948
addS 20 0
law 7952
refl 7933
law 7954
subst 7951 7933 256 7953 7955
subst 5701 7933 12 7950 7956
mp 7945 7947 7957
mp 39 281 7958
intro 7959
intro 7960
gen 7961
mp 7937 7944 7962
gen 7963
gen 7964
mp 44 7932 7965
intro 7966
+ 96 21
= 7968 0
+ 184 8
= 7970 0
+ 6742 0
+ 6743 0
+ 20 97
= 7973 7974
spec 7337 20 7338
spec 7975 0 7976
= 7970 16
spec 7178 8 7179
refl 22
law 7980
subst 7978 21 6742 7979 7981
subst 7971 7972 34 7977 7982
= 0 7970
+ 184 0
+ 96 28
= 7985 7986
= 7474 7380
all 7988
spec 26 20 281
spec 7989 8 7990
spec 7987 0 7991
subst 7984 22 23 7992 7981
subst 7969 22 34 7983 7993
gen 7994
gen 7995
gen 7996
mp 38 7967 7997
intro 7998
+ 20 16
+ 119 20
= 0 8001
spec 7989 0 7990
spec 7336 8 8003
refl 29
law 8005
subst 8002 29 8000 8004 8006
= 7968 97
refl 23
law 8009
subst 8008 11 16 7090 8010
subst 7969 8000 29 8007 8011
subst 7971 23 29 8012 7992
gen 8013
gen 8014
gen 8015
mp 33 7999 8016
intro 8017
+ 21 147
+ 20 247
= 8019 8020
imp 24 8021
all 8022
+ 11 1
+ 8 2
= 8024 8025
ind 24
+ 21 1
= 8028 0
= 21 28
= 0 927
refl 2
law 8032
subst 8031 2 0 426 8033
refl 11
law 8035
subst 8030 0 2 8034 8036
add0 11
law 8038
subst 8029 11 8025 8037 8039
mp 8026 8027 8040
+ 184 9
= 8042 0
s 22
s 7970
= 8045 0
s 23
s 7968
= 8048 0
+ 20 12
+ 96 254
= 8051 97
= 0 538
subst 8053 247 12 7698 7136
refl 8050
law 8055
subst 8052 12 247 8054 8056
= 0 8051
addS 20 11
law 8059
subst 8058 8050 8047 8060 8056
subst 8049 8050 8020 8057 8061
= 8045 147
refl 8044
law 8064
subst 8063 22 23 281 8065
subst 8046 8047 8020 8062 8066
addS 21 0
law 8068
subst 8043 8044 8020 8067 8069
intro 8070
gen 8071
mp 8023 8041 8072
gen 8073
gen 8074
mp 27 8018 8075
intro 8076
+ 147 8
= 247 8078
imp 17 8079
all 8080
= 2 5
ind 17
= 0 921
refl 5
law 8085
subst 8084 5 0 6707 8086
subst 7544 0 5 8087 426
mp 8082 8083 8088
s 16
+ 9 20
= 0 8091
spec 14 0 281
spec 13 8 8093
refl 8078
law 8095
subst 8092 8078 8090 8094 8096
= 254 147
subst 8098 11 16 281 3660
subst 1995 8090 8078 8097 8099
subst 1097 12 8078 8100 7698
intro 8101
gen 8102
mp 8081 8089 8103
gen 8104
mp 19 8077 8105
intro 8106
+ 9 147
= 8108 248
imp 13 8109
all 8110
+ 147 1
= 8112 6726
ind 13
+ 9 1
= 8115 0
subst 7035 0 2 8034 439
add0 147
law 8118
subst 8116 147 6726 8117 8119
mp 8113 8114 8120
+ 130 9
= 8122 0
s 12
s 254
= 8125 147
refl 8124
law 8127
subst 8126 12 247 8054 8128
= 1286 147
refl 241
law 8131
subst 8130 10 12 281 8132
subst 1547 8124 248 8129 8133
addS 9 0
law 8135
subst 8123 241 248 8134 8136
intro 8137
gen 8138
mp 8111 8121 8139
gen 8140
mp 15 8107 8141
intro 8142
+ 1 147
= 8144 147
imp 6 8145
all 8146
ind 6
mp 445 8148 834
+ 1 9
= 8150 0
s 5
s 921
= 8153 147
refl 8152
law 8155
subst 8154 5 0 281 8156
addS 1 0
law 8158
subst 8151 8152 147 8157 8159
intro 8160
gen 8161
mp 8147 8149 8162
mp 7 8143 8163
intro 8164
gen 426
mp 4 8165 8166"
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
    (((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → ((Nat.succ ((Nat.succ n1) + n2)) = (Nat.succ n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → ((Nat.succ (n1 + (Nat.succ n2))) = (Nat.succ n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((Nat.succ (n1 + n2)) = n0) → (((Nat.succ (n1 + n3)) = n0) → (n2 = n3))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → ((Nat.succ ((Nat.succ n1) + n2)) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → ((Nat.succ (n1 + (Nat.succ n2))) = (Nat.succ n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((Nat.succ (n1 + n2)) = n0) → (((Nat.succ (n1 + n3)) = n0) → (n2 = n3)))))))))))) :=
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
