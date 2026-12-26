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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
= 24 49
imp 108 9
all 109
imp 110 9
v n8
* 5 112
s 113
+ 114 3
= 115 55
imp 116 9
all 117
imp 118 9
+ 60 113
= 39 120
imp 121 9
all 122
imp 123 9
imp 124 9
imp 119 125
imp 126 9
imp 48 127
imp 111 128
all 129
all 130
+ 75 3
v n5
s 133
* 134 5
s 135
= 132 136
imp 137 9
all 138
imp 139 9
* 3 136
+ 141 39
= 13 142
imp 143 9
all 144
imp 145 9
imp 146 9
imp 140 147
imp 148 9
imp 149 9
imp 131 150
imp 151 9
imp 152 9
imp 22 153
imp 154 9
imp 155 9
all 156
imp 157 9
imp 158 9
all 159
imp 160 9
= 74 136
imp 162 9
all 163
imp 164 9
+ 141 32
= 13 166
imp 167 9
all 168
imp 169 9
imp 170 9
imp 165 171
imp 172 9
imp 173 9
imp 131 174
imp 175 9
imp 176 9
imp 22 177
imp 178 9
imp 179 9
all 180
imp 181 9
imp 182 9
all 183
imp 184 9
= 5 3
imp 185 186
imp 161 187
all 188
all 189
all 190
all 191
imp 192 9
imp 107 193
imp 194 9"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 722 859
imp 941 89
all 942
imp 943 89
+ 864 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 853 953
imp 954 89
imp 955 89
imp 232 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 576
imp 965 89
all 966
imp 967 89
* 5 747
s 969
+ 970 1
= 971 258
imp 972 89
all 973
imp 974 89
+ 263 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 251 983
imp 968 984
all 985
all 986
* 620 5
s 988
= 722 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 232 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 1 112
= 5 1015
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 964 1022
all 1023
all 1024
all 1025
= 619 989
imp 1027 89
all 1028
imp 1029 89
+ 994 127
= 17 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
imp 1038 89
imp 987 1039
imp 1040 89
imp 1041 89
imp 232 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1014 104
imp 1050 1051
all 1052
all 1053
all 1054
all 1055
hyp
mp 893 1057 1057
mp 1056 1058 1057
intro 1059
intro 1060
= 169 747
imp 1062 89
all 1063
imp 1064 89
* 5 780
s 1066
+ 1067 1
= 1068 258
imp 1069 89
all 1070
imp 1071 89
+ 263 1066
= 127 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 251 1080
imp 1065 1081
all 1082
all 1083
+ 620 1
* 846 5
s 1086
= 1085 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 252
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1084 1101
imp 1102 89
imp 1103 89
imp 232 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 722 1087
imp 1113 89
all 1114
imp 1115 89
+ 1092 112
= 17 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1116 1122
imp 1123 89
imp 1124 89
imp 1084 1125
imp 1126 89
imp 1127 89
imp 232 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
= 17 1
imp 1136 1137
imp 1112 1138
= 169 780
imp 1140 89
all 1141
imp 1142 89
v n10
* 5 1144
s 1145
+ 1146 1
= 1147 258
imp 1148 89
all 1149
imp 1150 89
+ 263 1145
= 127 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1151 1157
imp 1158 89
imp 251 1159
imp 1143 1160
all 1161
all 1162
s 576
* 1164 5
s 1165
= 619 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 127
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 89
imp 1163 1180
imp 1181 89
imp 1182 89
imp 232 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
= 722 1166
imp 1192 89
all 1193
imp 1194 89
+ 1171 112
= 17 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1195 1201
imp 1202 89
imp 1203 89
imp 1163 1204
imp 1205 89
imp 1206 89
imp 232 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 104
imp 1191 1216
all 1217
v n11
* 5 1219
s 1220
+ 1221 1
= 1222 258
imp 1223 89
all 1224
imp 1225 89
+ 263 1220
= 127 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1226 1232
imp 1233 89
imp 251 1234
imp 968 1235
all 1236
all 1237
imp 1238 1039
imp 1239 89
imp 1240 89
imp 232 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1238 1003
imp 1250 89
imp 1251 89
imp 232 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 104
imp 1249 1261
all 1262
all 1263
spec 1055 112 1057
spec 1264 17 1265
spec 1218 5 1266
spec 1139 1 1267
mp 1050 1268 1057
mp 1014 1269 1057
intro 1270
intro 1271
gen 1272
gen 1273
gen 1274
gen 1275
mp 1056 1061 1276
intro 1277
= 169 1164
imp 1279 89
all 1280
imp 1281 89
imp 1282 984
all 1283
all 1284
s 620
* 1286 5
s 1287
= 619 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 127
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 232 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
= 722 1288
imp 1314 89
all 1315
imp 1316 89
+ 1293 112
= 17 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1317 1323
imp 1324 89
imp 1325 89
imp 1285 1326
imp 1327 89
imp 1328 89
imp 232 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 104
imp 1313 1338
all 1339
all 1340
imp 1054 1341
all 1342
imp 236 830
all 1344
all 1345
= 619 219
imp 1347 89
all 1348
imp 1349 89
+ 224 127
= 17 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1350 1356
imp 1357 89
imp 1358 89
imp 1346 1359
imp 1360 89
imp 1361 89
imp 232 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1346 925
imp 1371 89
imp 1372 89
imp 232 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 104
imp 1370 1382
all 1383
all 1384
ind 1054
= 1 5
imp 236 984
all 1388
all 1389
imp 1390 925
imp 1391 89
imp 1392 89
imp 232 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 937
spec 939 17 1057
spec 1402 1 1403
mp 1381 1404 1057
refl 1
law 1406
subst 1387 1 51 1405 1407
spec 1402 5 1403
mp 1370 1409 1057
subst 1137 51 1 1408 1410
intro 1411
intro 1412
gen 1413
gen 1414
mp 1385 1386 1415
* 1 127
= 17 1417
imp 1418 89
imp 1136 1419
imp 1420 89
imp 1421 89
all 1422
s 747
= 169 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 1081
all 1429
all 1430
s 846
* 1432 5
s 1433
= 722 1434
imp 1435 89
all 1436
imp 1437 89
* 1 1434
+ 1439 112
= 17 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
imp 1438 1445
imp 1446 89
imp 1447 89
imp 1431 1448
imp 1449 89
imp 1450 89
imp 232 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
* 1 252
= 5 1460
imp 1461 89
imp 1215 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1459 1467
imp 850 1160
all 1469
all 1470
imp 1471 953
imp 1472 89
imp 1473 89
imp 232 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
* 1 569
= 5 1483
imp 1484 89
imp 1260 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1482 1490
all 1491
spec 1025 112 1057
spec 1492 17 1493
spec 1468 5 1494
mp 1313 1495 1057
= 17 1460
imp 1497 89
imp 1215 1498
imp 1499 89
imp 1500 89
all 1501
= 619 1434
imp 1503 89
all 1504
imp 1505 89
+ 1439 127
= 17 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1506 1512
imp 1513 89
imp 1514 89
imp 1431 1515
imp 1516 89
imp 1517 89
imp 232 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
s 780
= 169 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 1160
all 1532
all 1533
s 1164
* 1535 5
s 1536
= 722 1537
imp 1538 89
all 1539
imp 1540 89
* 1 1537
+ 1542 112
= 17 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1541 1548
imp 1549 89
imp 1550 89
imp 1534 1551
imp 1552 89
imp 1553 89
imp 232 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
= 169 1144
imp 1563 89
all 1564
imp 1565 89
imp 1566 1235
all 1567
all 1568
* 1424 5
s 1570
= 722 1571
imp 1572 89
all 1573
imp 1574 89
* 1 1571
+ 1576 112
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1575 1582
imp 1583 89
imp 1584 89
imp 1569 1585
imp 1586 89
imp 1587 89
imp 232 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 1485
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1562 1601
imp 850 1235
all 1603
all 1604
imp 1605 953
imp 1606 89
imp 1607 89
imp 232 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
v n12
* 5 1617
s 1618
+ 1619 1
= 1620 258
imp 1621 89
all 1622
imp 1623 89
+ 263 1618
= 127 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1624 1630
imp 1631 89
imp 251 1632
imp 968 1633
all 1634
all 1635
imp 1636 1003
imp 1637 89
imp 1638 89
imp 232 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
* 1 576
= 5 1648
imp 1649 89
imp 1647 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1616 1655
all 1656
spec 1025 127 1057
spec 1657 112 1658
spec 1602 5 1659
mp 1526 1660 1057
= 112 17
= 127 1
* 17 569
= 1664 1
= 1 112
mp 1497 1057 1057
intro 1667
intro 1668
mp 1499 1057 1669
intro 1670
dne 1671
refl 17
law 1673
subst 1666 17 1460 1672 1674
= 1664 1483
= 1085 1571
imp 1677 89
all 1678
imp 1679 89
+ 1576 252
= 17 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1680 1686
imp 1687 89
imp 1688 89
imp 1569 1689
imp 1690 89
imp 1691 89
imp 232 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1596 1137
imp 1700 1701
= 169 1219
imp 1703 89
all 1704
imp 1705 89
imp 1706 1633
all 1707
all 1708
* 1527 5
s 1710
= 619 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 127
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 89
imp 1709 1725
imp 1726 89
imp 1727 89
imp 232 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 722 1711
imp 1737 89
all 1738
imp 1739 89
+ 1716 112
= 17 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1740 1746
imp 1747 89
imp 1748 89
imp 1709 1749
imp 1750 89
imp 1751 89
imp 232 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 104
imp 1736 1761
all 1762
spec 1763 5 1057
spec 1702 1 1764
= 112 253
imp 1766 89
imp 1191 1767
mp 1191 1057 1057
intro 1769
intro 1770
mp 1768 1057 1771
intro 1772
dne 1773
mp 1191 1765 1774
mp 1215 1057 1057
intro 1776
intro 1777
mp 1499 1057 1778
intro 1779
dne 1780
mp 1215 1775 1781
refl 253
law 1783
subst 1676 5 1 1782 1784
subst 1665 1460 17 1675 1785
mp 1766 1057 1057
intro 1787
intro 1788
mp 1768 1057 1789
intro 1790
dne 1791
subst 1663 253 17 1786 1792
mp 1662 1057 1793
intro 1794
gen 1795
mp 1502 1661 1796
intro 1797
dne 1798
mp 37 1057 1799
intro 1800
gen 1801
mp 1423 1496 1802
intro 1803
dne 1804
intro 1805
intro 1806
gen 1807
gen 1808
intro 1809
gen 1810
mp 1343 1416 1811
gen 1812
mp 1056 1278 1813
intro 1814
imp 1423 89
= 112 1460
imp 1817 89
imp 1215 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
* 620 17
s 1824
= 7 1825
imp 1826 89
all 1827
imp 1828 89
* 1 1825
+ 1830 5
= 112 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1829 1836
imp 1837 89
imp 1838 89
all 1839
= 252 244
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 242 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
all 1850
spec 393 5 1057
spec 1851 1 1852
spec 391 112 1853
= 127 1483
imp 1855 89
imp 1596 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
spec 1859 1 1057
= 127 225
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 223 1867
imp 1868 89
= 569 244
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 242 1874
imp 1875 89
= 569 1073
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1072 1881
imp 1882 89
imp 1876 1883
imp 1065 1884
all 1885
all 1886
= 169 1087
imp 1888 89
all 1889
imp 1890 89
+ 1092 17
= 127 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1891 1897
imp 1898 89
imp 1899 89
imp 1887 1900
imp 1901 89
imp 1902 89
imp 1869 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
spec 1213 17 1057
* 51 17
s 1910
= 217 1911
imp 1912 89
all 1913
imp 1914 89
* 1 1911
+ 1916 51
= 112 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1915 1922
imp 1923 89
* 256 127
s 1925
= 971 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 969
= 252 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
imp 804 1939
imp 968 1940
all 1941
all 1942
imp 1943 1839
imp 1944 89
imp 1945 89
imp 1924 1946
imp 1947 89
spec 1906 5 1057
mp 1924 1057 1057
= 722 1424
imp 1951 89
all 1952
imp 1953 89
= 7 441
imp 1955 89
all 1956
imp 1957 89
* 1 441
+ 1959 5
= 569 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
s 356
* 1968 252
s 1969
= 1068 1970
imp 1971 89
all 1972
imp 1973 89
* 1 1970
+ 1975 1066
= 569 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1974 1981
imp 1982 89
imp 1967 1983
imp 1954 1984
* 256 569
s 1986
= 1147 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 1145
= 576 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
imp 585 2000
imp 1531 2001
all 2002
spec 2003 5 1057
spec 1985 1 2004
+ 576 1
= 2006 1164
imp 2007 89
all 2008
imp 2009 89
= 722 747
imp 2011 89
all 2012
imp 2013 89
+ 747 1
= 2015 5
imp 2016 89
all 2017
imp 2018 89
= 722 5
imp 2020 89
all 2021
imp 2022 89
imp 2019 2023
imp 2014 2024
= 619 17
imp 2026 89
all 2027
imp 2028 89
= 619 5
imp 2030 89
all 2031
imp 2032 89
imp 108 2033
imp 2029 2034
all 2035
spec 125 6 1057
spec 2036 569 2037
spec 2025 846 2038
mp 968 2039 1057
spec 102 569 1057
mp 2010 2040 2041
mp 1282 2005 2042
mp 804 2043 1057
intro 2044
intro 2045
gen 2046
gen 2047
mp 1943 1057 2048
mp 1838 2049 1057
intro 2050
mp 1945 1950 2051
intro 2052
mp 1948 1949 2053
intro 2054
mp 1908 1909 2055
intro 2056
mp 1215 1057 2057
* 1286 17
s 2059
= 896 2060
imp 2061 89
all 2062
imp 2063 89
* 1 2060
+ 2065 894
= 112 2066
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 2064 2071
imp 2072 89
= 619 2060
imp 2074 89
all 2075
imp 2076 89
+ 2065 127
= 112 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2077 2083
imp 2084 89
* 1432 112
s 2086
= 1085 2087
imp 2088 89
all 2089
imp 2090 89
* 1 2087
+ 2092 252
= 127 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2091 2098
imp 2099 89
= 7 2087
imp 2101 89
all 2102
imp 2103 89
+ 2092 5
= 127 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2104 2110
imp 2111 89
imp 2112 1663
imp 2100 2113
* 1535 127
s 2115
= 169 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 17
= 252 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
= 7 2116
imp 2130 89
all 2131
imp 2132 89
+ 2121 5
= 252 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2133 2139
imp 2140 89
imp 2141 104
imp 2129 2142
all 2143
= 169 441
imp 2145 89
all 2146
imp 2147 89
+ 1959 17
= 569 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 1967 104
imp 2156 2157
all 2158
all 2159
= 576 519
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 517 2165
imp 2166 89
= 576 674
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 673 2172
imp 2173 89
imp 2174 104
imp 2167 2175
all 2176
all 2177
all 2178
spec 687 17 1057
spec 2179 5 2180
spec 2160 618 2181
spec 2144 112 2182
spec 2114 1460 2183
mp 2085 2184 1057
= 1085 620
imp 2186 89
all 2187
imp 2188 89
+ 846 1
= 2190 846
imp 2191 89
all 2192
imp 2193 89
* 846 112
s 2195
= 7 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 5
= 127 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
= 817 2087
imp 2210 89
all 2211
imp 2212 89
+ 2092 815
= 127 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2213 2219
imp 2220 89
imp 2209 2221
imp 2194 2222
imp 1282 1940
all 2224
spec 2225 127 1057
spec 2223 1 2226
spec 92 618 1057
mp 2189 2227 2228
mp 1838 2229 1057
mp 2073 2185 2230
mp 1817 2058 2231
intro 2232
mp 1820 1862 2233
intro 2234
mp 1861 1057 2235
intro 2236
gen 2237
mp 1840 1854 2238
intro 2239
dne 2240
intro 2241
mp 952 1057 1057
intro 2243
intro 2244
mp 954 1057 2245
intro 2246
dne 2247
mp 952 2242 2248
intro 2249
mp 853 1057 1057
intro 2251
intro 2252
mp 954 1057 2253
intro 2254
dne 2255
mp 853 2250 2256
intro 2257
mp 955 1057 1057
intro 2259
intro 2260
mp 957 1057 2261
intro 2262
dne 2263
mp 955 2258 2264
intro 2265
mp 232 1057 1057
intro 2267
intro 2268
mp 957 1057 2269
intro 2270
dne 2271
mp 232 2266 2272
intro 2273
mp 958 2274 1057
mp 1823 1057 2275
intro 2276
gen 2277
mp 960 1057 2278
intro 2279
dne 2280
mp 1816 1057 2281
intro 2282
gen 2283
mp 963 1057 2284
intro 2285
dne 2286
intro 2287
gen 2288
gen 2289
gen 2290
mp 1026 1815 2291
intro 2292
= 5 51
= 17 51
= 619 1911
imp 2296 89
all 2297
imp 2298 89
+ 1916 127
= 112 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2299 2305
imp 2306 89
= 7 1911
imp 2308 89
all 2309
imp 2310 89
+ 1916 5
= 112 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
= 112 1
imp 2319 2320
imp 2307 2321
* 51 112
s 2323
= 169 2324
imp 2325 89
all 2326
imp 2327 89
* 1 2324
+ 2329 17
= 127 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2328 2335
imp 2336 89
= 7 2324
imp 2338 89
all 2339
imp 2340 89
+ 2329 5
= 127 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2341 2347
imp 2348 89
imp 2349 104
imp 2337 2350
all 2351
= 569 519
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 517 2357
imp 2358 89
= 569 674
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 673 2364
imp 2365 89
imp 2366 104
imp 2359 2367
all 2368
all 2369
all 2370
spec 687 5 1057
spec 2371 1 2372
spec 685 0 2373
spec 2352 17 2374
spec 2322 51 2375
mp 924 2376 1057
mp 232 2377 1057
intro 2378
mp 924 1057 1057
intro 2380
intro 2381
mp 926 1057 2382
intro 2383
dne 2384
mp 924 2379 2385
intro 2386
mp 912 1057 1057
intro 2388
intro 2389
mp 926 1057 2390
intro 2391
dne 2392
mp 912 2387 2393
intro 2394
mp 927 1057 1057
intro 2396
intro 2397
mp 929 1057 2398
intro 2399
dne 2400
mp 927 2395 2401
intro 2402
mp 929 1057 2269
intro 2404
dne 2405
mp 232 2403 2406
intro 2407
mp 930 2408 1057
mp 2295 1057 2409
intro 2410
gen 2411
mp 932 1057 2412
intro 2413
dne 2414
mp 2294 1057 2415
intro 2416
gen 2417
mp 935 1057 2418
intro 2419
dne 2420
intro 2421
gen 2422
gen 2423
mp 940 2293 2424
intro 2425
imp 964 89
all 2427
imp 2428 89
imp 891 2429
all 2430
imp 936 89
all 2432
imp 2433 89
ind 891
spec 2432 51 1057
spec 287 1 1057
mp 287 2436 2437
intro 2438
mp 2434 2435 2439
imp 1337 89
all 2441
imp 2442 89
* 1 17
spec 2441 2444 1057
* 112 569
s 2446
+ 2447 1
= 2448 1288
imp 2449 89
all 2450
imp 2451 89
+ 1293 2446
= 17 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2460 89
imp 1285 2461
imp 2462 89
imp 2463 89
imp 232 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 1014 2472
imp 740 1081
all 2474
all 2475
imp 2476 834
imp 2477 89
imp 2478 89
imp 232 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 850 1081
all 2488
all 2489
* 112 576
s 2491
+ 2492 1
= 2493 859
imp 2494 89
all 2495
imp 2496 89
+ 864 2491
= 17 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2497 2503
imp 2504 89
imp 2505 89
imp 2490 2506
imp 2507 89
imp 2508 89
imp 232 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2487 2517
all 2518
spec 887 17 1057
spec 2519 5 2520
spec 2473 1 2521
mp 845 2522 1057
mp 884 2445 2523
intro 2524
mp 2443 1057 2525
intro 2526
gen 2527
mp 890 1057 2528
intro 2529
dne 2530
intro 2531
gen 2532
mp 2431 2440 2533
gen 2534
mp 893 2426 2535
intro 2536
* 127 569
s 2538
+ 2539 1
= 2540 1288
imp 2541 89
all 2542
imp 2543 89
+ 1293 2538
= 17 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2544 2550
imp 2551 89
imp 2552 89
imp 1285 2553
imp 2554 89
imp 2555 89
imp 232 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
* 252 576
s 2565
+ 2566 1
= 2567 1434
imp 2568 89
all 2569
imp 2570 89
+ 1439 2565
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
imp 2579 89
imp 1431 2580
imp 2581 89
imp 2582 89
imp 232 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
= 7 438
imp 2592 89
all 2593
imp 2594 89
* 1 438
+ 2596 5
= 569 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2595 2602
imp 2603 89
imp 2604 251
imp 1428 2605
all 2606
all 2607
imp 2608 89
imp 2579 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 585 251
imp 1531 2617
all 2618
all 2619
imp 2620 89
imp 1550 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
* 17 127
= 780 749
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 746 2635
imp 2636 89
imp 2637 251
imp 740 2638
all 2639
all 2640
imp 2641 89
imp 736 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
all 2650
all 2651
spec 772 5 1057
spec 2652 1 2653
spec 770 356 2654
spec 2629 2630 2655
* 569 747
s 2657
+ 2658 1
= 2659 1537
imp 2660 89
all 2661
imp 2662 89
+ 1542 2657
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 2671 89
imp 1534 2672
imp 2673 89
imp 2674 89
imp 232 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
s 1144
= 169 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 1235
all 2689
all 2690
* 576 780
s 2692
+ 2693 1
s 1424
* 2695 5
s 2696
= 2694 2697
imp 2698 89
all 2699
imp 2700 89
* 1 2697
+ 2702 2692
= 17 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2701 2708
imp 2709 89
imp 2710 89
imp 2691 2711
imp 2712 89
imp 2713 89
imp 232 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
= 112 225
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 223 2727
imp 2728 89
= 252 1152
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 1151 2734
imp 2735 89
imp 1847 2736
imp 1531 2737
all 2738
all 2739
= 112 2664
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2663 2745
imp 2746 89
imp 2747 89
imp 2740 2748
imp 2749 89
imp 2750 89
imp 2729 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
spec 2720 5 1057
spec 2754 1 1057
= 217 2324
imp 2759 89
all 2760
imp 2761 89
+ 2329 51
= 127 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2762 2768
imp 2769 89
= 289 846
imp 2771 89
all 2772
imp 2773 89
= 289 1164
imp 2775 89
all 2776
imp 2777 89
* 51 127
s 2779
= 7 2780
imp 2781 89
all 2782
imp 2783 89
* 1 2780
+ 2785 5
= 252 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2784 2791
imp 2792 89
imp 2793 2319
imp 2778 2794
spec 2607 0 1057
spec 2795 51 2796
spec 293 252 1057
mp 2774 2797 2798
mp 2770 2799 1057
mp 232 1057 2800
= 5 576
imp 2802 89
* 256 252
s 2804
= 1068 2805
imp 2806 89
all 2807
imp 2808 89
* 1 2805
+ 2810 1066
= 569 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2809 2816
imp 2817 89
+ 256 1
= 2819 1424
imp 2820 89
all 2821
imp 2822 89
+ 1968 1
= 2824 1527
imp 2825 89
all 2826
imp 2827 89
* 1968 569
s 2829
= 7 2830
imp 2831 89
all 2832
imp 2833 89
* 1 2830
+ 2835 5
= 576 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2834 2841
imp 2842 89
* 1968 127
s 2844
= 7 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 5
= 252 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
imp 2843 2858
imp 2828 2859
* 1 747
imp 756 2604
imp 2688 2862
all 2863
spec 2864 6 1057
spec 2860 2861 2865
= 2824 6
imp 2867 89
all 2868
imp 2869 89
imp 2023 2870
spec 175 6 1057
spec 2871 576 2872
mp 1065 2873 1057
mp 2823 2866 2874
= 722 780
imp 2876 89
all 2877
imp 2878 89
* 356 569
s 2880
= 7 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 5
= 576 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
= 1147 2830
imp 2895 89
all 2896
imp 2897 89
+ 2835 1145
= 576 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2898 2904
imp 2905 89
imp 2894 2906
imp 2879 2907
* 256 576
s 2909
= 1222 2910
imp 2911 89
all 2912
imp 2913 89
* 1 2910
+ 2915 1220
= 747 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2914 2921
imp 2922 89
imp 756 2923
imp 1566 2924
all 2925
spec 2926 5 1057
spec 2908 1 2927
mp 1065 2928 1057
all 2864
s 1219
= 169 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 790
all 2936
all 2937
= 722 1527
imp 2939 89
all 2940
imp 2941 89
imp 681 2894
imp 2942 2943
imp 2938 2944
s 1617
= 169 2946
imp 2947 89
all 2948
imp 2949 89
* 168 780
s 2951
= 7 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 5
= 1144 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
imp 2965 756
imp 2950 2966
all 2967
all 2968
imp 2604 756
imp 2688 2970
imp 2969 2971
all 2972
* 168 1144
s 2974
= 7 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 5
= 1219 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2988 789
imp 568 2989
all 2990
all 2991
imp 585 789
imp 797 2993
imp 2992 2994
all 2995
all 2996
* 168 1219
s 2998
= 7 2999
imp 3000 89
all 3001
imp 3002 89
* 1 2999
+ 3004 5
= 1617 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3003 3010
imp 3011 89
= 1144 578
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 575 3017
imp 3018 89
imp 3012 3019
imp 568 3020
all 3021
all 3022
= 747 700
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 698 3028
imp 3029 89
imp 3030 2965
imp 797 3031
imp 3023 3032
all 3033
all 3034
all 3035
* 168 1617
s 3037
= 7 3038
imp 3039 89
all 3040
imp 3041 89
v n13
* 1 3038
+ 3044 5
= 3043 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3042 3050
imp 3051 89
imp 3052 585
imp 568 3053
all 3054
all 3055
imp 804 2988
imp 797 3057
imp 3056 3058
all 3059
all 3060
all 3061
all 3062
v n14
= 3064 782
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 779 3069
imp 3070 89
imp 3071 585
imp 568 3072
all 3073
all 3074
= 1617 578
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 575 3080
imp 3081 89
imp 804 3082
imp 797 3083
imp 3075 3084
all 3085
all 3086
all 3087
all 3088
all 3089
spec 813 252 1057
spec 3090 127 3091
spec 3063 112 3092
spec 3036 17 3093
spec 2997 1164 3094
spec 2973 5 3095
spec 2945 1 3096
mp 2930 3097 1057
mp 1428 3098 1057
mp 251 3099 1057
mp 2604 2929 3100
mp 2818 2875 3101
intro 3102
= 25 747
imp 3104 89
all 3105
imp 3106 89
imp 1137 89
imp 3108 2023
imp 121 3109
spec 210 5 1057
spec 3110 576 3111
= 722 6
imp 3113 89
all 3114
imp 3115 89
imp 3116 121
spec 325 5 1057
spec 3117 576 3118
mp 1428 3119 1057
mp 3107 3112 3120
mp 2803 3121 1057
mp 1065 3103 3122
mp 1080 1057 3123
intro 3124
* 17 1144
s 3126
+ 3127 1
s 6
* 3129 127
s 3130
= 3128 3131
imp 3132 89
all 3133
imp 3134 89
* 1 3131
+ 3136 3126
= 252 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3135 3142
imp 3143 89
= 1 17
refl 5
law 3146
subst 3145 5 576 1057 3147
s 1527
* 3149 127
s 3150
= 1147 3151
imp 3152 89
all 3153
imp 3154 89
* 1 3151
+ 3156 1145
= 252 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3155 3162
imp 3163 89
* 1424 112
s 3165
= 7 3166
imp 3167 89
all 3168
imp 3169 89
* 1 3166
+ 3171 5
= 127 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3170 3177
imp 3178 89
+ 1164 1
= 3180 3166
imp 3181 89
all 3182
imp 3183 89
+ 3171 576
= 127 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3184 3190
imp 3191 89
+ 1424 1
* 1527 127
s 3194
= 3193 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 747
= 252 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
= 7 3195
imp 3209 89
all 3210
imp 3211 89
+ 3200 5
= 252 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
= 576 1
imp 3220 3221
imp 3208 3222
* 2684 252
s 3224
= 169 3225
imp 3226 89
all 3227
imp 3228 89
* 1 3225
+ 3230 17
= 569 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
= 7 3225
imp 3239 89
all 3240
imp 3241 89
+ 3230 5
= 569 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3242 3248
imp 3249 89
imp 3250 104
imp 3238 3251
all 3252
= 169 2881
imp 3254 89
all 3255
imp 3256 89
+ 2886 17
= 576 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3257 3263
imp 3264 89
imp 2894 104
imp 3265 3266
all 3267
all 3268
= 747 519
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 517 3274
imp 3275 89
= 747 674
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 673 3281
imp 3282 89
imp 3283 104
imp 3276 3284
all 3285
all 3286
all 3287
spec 687 112 1057
spec 3288 17 3289
spec 3269 576 3290
spec 3253 569 3291
spec 3223 1 3292
* 1424 252
s 3294
= 3180 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 576
= 569 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
= 3193 1424
imp 3309 89
all 3310
imp 3311 89
+ 1527 1
= 3313 1527
imp 3314 89
all 3315
imp 3316 89
* 1527 569
s 3318
= 7 3319
imp 3320 89
all 3321
imp 3322 89
* 1 3319
+ 3324 5
= 576 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3323 3330
imp 3331 89
imp 3332 3220
imp 3317 3333
spec 2864 576 1057
spec 3334 569 3335
spec 92 1164 1057
mp 3312 3336 3337
mp 3308 3338 1057
mp 3192 3293 3339
= 169 482
imp 3341 89
all 3342
imp 3343 89
* 1 482
+ 3345 17
= 252 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
subst 3353 5 576 1057 1057
mp 3179 3340 3354
subst 3164 569 1 3355 1057
subst 3144 576 5 3148 3356
mp 1080 1057 3357
intro 3358
mp 2803 3125 3359
intro 3360
dne 3361
intro 3362
intro 3363
gen 3364
gen 3365
mp 1431 1057 3366
mp 2579 3367 1057
intro 3368
mp 2582 2801 3369
intro 3370
mp 2585 2758 3371
intro 3372
mp 2756 2757 3373
intro 3374
intro 3375
mp 2608 1057 1057
intro 3377
intro 3378
mp 2610 1057 3379
intro 3380
dne 3381
mp 2608 3376 3382
intro 3383
mp 2579 1057 1057
intro 3385
intro 3386
mp 2610 1057 3387
intro 3388
dne 3389
mp 2579 3384 3390
intro 3391
mp 2611 3392 1057
mp 2722 1057 3393
intro 3394
gen 3395
mp 2613 1057 3396
intro 3397
dne 3398
mp 2683 1057 3399
intro 3400
gen 3401
mp 2616 2656 3402
intro 3403
dne 3404
intro 3405
mp 736 1057 1057
intro 3407
intro 3408
mp 835 1057 3409
intro 3410
dne 3411
mp 736 3406 3412
intro 3413
mp 833 1057 1057
intro 3415
intro 3416
mp 835 1057 3417
intro 3418
dne 3419
mp 833 3414 3420
intro 3421
mp 836 1057 1057
intro 3423
intro 3424
mp 838 1057 3425
intro 3426
dne 3427
mp 836 3422 3428
intro 3429
mp 838 1057 2269
intro 3431
dne 3432
mp 232 3430 3433
intro 3434
mp 839 3435 1057
mp 2591 1057 3436
intro 3437
gen 3438
mp 841 1057 3439
intro 3440
dne 3441
mp 2564 1057 3442
intro 3443
gen 3444
mp 844 1057 3445
intro 3446
dne 3447
intro 3448
gen 3449
gen 3450
gen 3451
mp 888 2537 3452
intro 3453
* 356 576
s 3455
= 7 3456
imp 3457 89
all 3458
imp 3459 89
* 1 3456
+ 3461 5
= 747 3462
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 3460 3467
imp 3468 89
imp 3469 89
all 3470
imp 789 89
all 3472
imp 3473 89
= 1144 244
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 242 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
all 3484
spec 393 569 1057
spec 3485 252 3486
spec 3474 5 3487
= 169 3456
imp 3489 89
all 3490
imp 3491 89
+ 3461 17
= 747 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3492 3498
imp 3499 89
* 618 747
s 3501
= 7 3502
imp 3503 89
all 3504
imp 3505 89
* 1 3502
+ 3507 5
= 780 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3506 3513
imp 3514 89
* 618 569
s 3516
= 169 3517
imp 3518 89
all 3519
imp 3520 89
* 1 3517
+ 3522 17
= 576 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3521 3528
imp 3529 89
= 7 3517
imp 3531 89
all 3532
imp 3533 89
+ 3522 5
= 576 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3534 3540
imp 3541 89
imp 3542 104
imp 3530 3543
* 620 576
s 3545
= 169 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 17
= 747 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
= 7 3546
imp 3560 89
all 3561
imp 3562 89
+ 3551 5
= 747 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3563 3569
imp 3570 89
imp 3571 104
imp 3559 3572
all 3573
* 356 747
s 3575
= 169 3576
imp 3577 89
all 3578
imp 3579 89
* 1 3576
+ 3581 17
= 780 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3580 3587
imp 3588 89
= 7 3576
imp 3590 89
all 3591
imp 3592 89
+ 3581 5
= 780 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 104
imp 3589 3602
all 3603
all 3604
= 1144 519
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 517 3610
imp 3611 89
= 1144 674
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 673 3617
imp 3618 89
imp 3619 104
imp 3612 3620
all 3621
all 3622
all 3623
spec 687 252 1057
spec 3624 127 3625
spec 3605 17 3626
spec 3574 1 3627
spec 3544 5 3628
= 722 127
imp 3630 89
all 3631
imp 3632 89
= 619 252
imp 3634 89
all 3635
imp 3636 89
imp 3515 3542
imp 3637 3638
imp 740 2966
all 3640
spec 3641 17 1057
spec 3639 1 3642
mp 3633 3643 1057
mp 3469 3644 1057
mp 1967 3629 3645
mp 2156 3646 1057
subst 3515 1 5 3647 1057
mp 3500 1057 3648
intro 3649
gen 3650
mp 3471 3488 3651
intro 3652
dne 3653
intro 3654
intro 3655
intro 3656
gen 3657
gen 3658
gen 3659
gen 3660
gen 3661
gen 3662
gen 3663
mp 814 3454 3664
intro 3665
imp 421 341
imp 302 3667
all 3668
+ 252 17
+ 3670 1
= 3671 5
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
imp 3678 89
imp 302 3679
imp 3680 89
imp 3681 89
all 3682
+ 569 112
+ 3684 1
= 3685 5
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
imp 344 3690
imp 3691 89
imp 3692 89
imp 302 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
spec 354 113 1057
spec 3698 5 3699
imp 789 251
imp 968 3701
all 3702
all 3703
imp 3704 89
imp 1038 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 756 707
imp 740 3714
all 3715
all 3716
imp 3717 89
all 3718
+ 252 1
= 3720 5
imp 3721 89
all 3722
imp 3723 89
= 8 252
imp 3725 89
all 3726
imp 3727 89
imp 3728 341
imp 302 3729
all 3730
+ 569 1
= 3732 5
imp 3733 89
all 3734
imp 3735 89
imp 789 707
imp 968 3737
all 3738
all 3739
imp 3740 89
all 3741
imp 3742 89
imp 3736 3743
imp 3731 3744
imp 302 3745
= 2006 5
imp 3747 89
all 3748
imp 3749 89
imp 2965 707
imp 568 3751
all 3752
all 3753
imp 3754 89
all 3755
imp 3756 89
imp 3750 3757
imp 344 3758
imp 302 3759
all 3760
= 1219 578
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 575 3766
imp 3767 89
imp 3768 707
imp 568 3769
all 3770
all 3771
imp 3772 89
all 3773
imp 3774 89
imp 2019 3775
imp 344 3776
imp 302 3777
all 3778
all 3779
spec 720 127 1057
spec 3780 112 3781
spec 3761 17 3782
spec 3746 1 3783
mp 302 3784 1057
mp 3669 3785 1057
= 3720 3670
imp 3787 89
all 3788
imp 3789 89
= 3732 3684
imp 3791 89
all 3792
imp 3793 89
imp 3689 3736
imp 3794 3795
= 2006 17
imp 3797 89
all 3798
imp 3799 89
imp 108 3750
imp 3800 3801
all 3802
+ 127 5
spec 125 127 1057
spec 3803 3804 3805
spec 3796 1 3806
= 3804 3804
spec 3788 5 1057
refl 3804
law 3810
mp 3808 3809 3811
intro 3812
mp 3790 3807 3813
mp 3675 3814 1057
mp 3724 3786 3815
imp 2965 251
imp 1065 3817
all 3818
all 3819
imp 3820 89
imp 1100 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
* 620 112
s 3830
= 619 3831
imp 3832 89
all 3833
imp 3834 89
* 1 3831
+ 3836 127
= 5 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3835 3842
imp 3843 89
= 127 2597
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 2595 3849
imp 3850 89
= 112 2597
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 2595 3856
imp 3857 89
imp 3851 3858
imp 968 3859
all 3860
all 3861
imp 3862 89
imp 3844 3863
imp 3864 89
imp 3865 89
all 3866
imp 3728 473
imp 302 3868
all 3869
= 8 569
imp 3871 89
all 3872
imp 3873 89
imp 3874 554
imp 302 3875
all 3876
* 846 127
s 3878
= 169 3879
imp 3880 89
all 3881
imp 3882 89
* 1 3879
+ 3884 17
= 5 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3883 3890
imp 3891 89
= 252 578
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 575 3897
imp 3898 89
imp 3899 592
imp 1065 3900
all 3901
all 3902
imp 3903 89
imp 3892 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 337 3909
imp 3877 3910
imp 550 3911
imp 337 425
imp 302 3913
all 3914
= 5 2149
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 2148 3920
imp 3921 89
= 569 749
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 746 3927
imp 3928 89
= 112 749
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 746 3934
imp 3935 89
imp 3929 3936
imp 568 3937
all 3938
all 3939
imp 3940 89
imp 3922 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 421 3946
imp 3915 3947
imp 417 3948
all 3949
spec 608 1 1057
spec 607 5 3951
spec 3950 112 3952
spec 3912 17 3953
mp 298 3954 1057
mp 3870 3955 1057
= 3685 17
imp 3957 89
all 3958
imp 3959 89
= 113 3684
imp 3961 89
all 3962
imp 3963 89
+ 576 127
= 128 3965
imp 3966 89
all 3967
imp 3968 89
+ 3965 1
= 3970 5
imp 3971 89
all 3972
imp 3973 89
imp 3974 692
imp 3969 3975
= 3720 17
imp 3977 89
all 3978
imp 3979 89
imp 108 3724
imp 3980 3981
all 3982
spec 125 17 1057
spec 3983 3670 3984
spec 3976 5 3985
+ 17 252
= 3987 3670
spec 3962 252 1057
+ 1 112
= 113 3990
spec 15 17 1057
spec 3991 252 3992
mp 3988 3989 3993
intro 3994
mp 3964 3986 3995
mp 3960 3996 1057
mp 117 3956 3997
= 2190 1166
imp 3999 89
all 4000
imp 4001 89
+ 1171 569
= 17 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4002 4008
imp 4009 89
imp 2988 251
imp 1143 4011
all 4012
all 4013
imp 4014 89
imp 4010 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
spec 4021 1 1057
imp 789 3858
imp 968 4025
all 4026
all 4027
imp 4028 89
imp 3844 4029
imp 4030 89
spec 3824 17 1057
mp 3844 1057 1057
= 252 2887
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 2885 4038
imp 4039 89
= 127 2887
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 2885 4045
imp 4046 89
imp 4040 4047
imp 2014 4048
= 252 749
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 746 4054
imp 4055 89
imp 3929 4056
imp 1143 4057
all 4058
spec 4059 5 1057
spec 4049 1 4060
mp 968 4061 1057
* 356 780
s 4063
= 7 4064
imp 4065 89
all 4066
imp 4067 89
* 1 4064
+ 4069 5
= 1144 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4068 4075
imp 4076 89
imp 4077 4040
imp 2014 4078
imp 2988 3929
imp 1143 4080
all 4081
spec 4082 5 1057
spec 4079 1 4083
mp 968 4084 1057
mp 789 4085 1057
mp 3851 4062 4086
intro 4087
intro 4088
gen 4089
gen 4090
mp 4028 4033 4091
intro 4092
mp 4031 4032 4093
intro 4094
mp 3826 4024 4095
intro 4096
intro 4097
mp 3862 1057 1057
intro 4099
intro 4100
mp 3864 1057 4101
intro 4102
dne 4103
mp 3862 4098 4104
intro 4105
intro 4033
intro 4107
mp 3864 1057 4108
intro 4109
dne 4110
mp 3844 4106 4111
intro 4112
mp 3865 4113 1057
mp 4023 1057 4114
intro 4115
gen 4116
mp 3867 3998 4117
intro 4118
dne 4119
mp 3829 1057 4120
intro 4121
gen 4122
mp 3719 3816 4123
intro 4124
dne 4125
intro 4126
mp 3675 1057 1057
intro 4128
intro 4129
mp 3677 1057 4130
intro 4131
dne 4132
mp 3675 4127 4133
intro 4134
mp 3669 1057 1057
intro 4136
intro 4137
mp 3677 1057 4138
intro 4139
dne 4140
mp 3669 4135 4141
intro 4142
mp 3678 1057 1057
intro 4144
intro 4145
mp 3680 1057 4146
intro 4147
dne 4148
mp 3678 4143 4149
intro 4150
mp 302 1057 1057
intro 4152
intro 4153
mp 3680 1057 4154
intro 4155
dne 4156
mp 302 4151 4157
intro 4158
mp 3681 4159 1057
mp 3713 1057 4160
intro 4161
gen 4162
mp 3683 3700 4163
intro 4164
dne 4165
gen 4166
gen 4167
gen 4168
gen 4169
mp 773 3666 4170
intro 4171
= 169 127
imp 4173 89
all 4174
imp 4175 89
imp 756 3858
imp 4176 4177
all 4178
all 4179
imp 4180 89
all 4181
imp 4182 89
imp 337 4183
all 4184
= 25 17
imp 4186 89
all 4187
imp 4188 89
spec 4184 5 1057
spec 92 5 1057
mp 4189 4190 4191
intro 4192
= 169 618
imp 4194 89
all 4195
imp 4196 89
imp 4197 4177
all 4198
all 4199
imp 4200 89
all 4201
imp 4202 89
imp 480 4203
imp 4184 4204
all 4205
= 2 17
imp 4207 89
all 4208
imp 4209 89
imp 236 708
all 4211
all 4212
imp 4213 89
all 4214
imp 4215 89
imp 4210 4216
ind 4184
= 0 244
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 242 4223
imp 4224 89
imp 2604 4225
imp 236 4226
all 4227
all 4228
spec 4214 0 1057
= 169 17
imp 4231 89
all 4232
imp 4233 89
spec 181 5 1057
= 722 0
imp 4236 89
all 4237
imp 4238 89
imp 97 2023
imp 4239 4240
spec 2036 0 2037
spec 4241 5 4242
mp 236 4243 1057
spec 97 5 1057
mp 4210 4244 4245
mp 4234 4235 4246
intro 4247
dne 4248
intro 4249
intro 4250
gen 4251
gen 4252
mp 4229 4230 4253
intro 4254
intro 4255
mp 4217 4218 4256
mp 337 1057 1057
= 169 620
imp 4259 89
all 4260
imp 4261 89
imp 789 592
imp 4262 4263
all 4264
all 4265
imp 4266 89
all 4267
imp 4268 89
imp 2894 89
all 4270
imp 756 89
all 4272
imp 4273 89
= 780 244
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 242 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
all 4284
spec 393 252 1057
spec 4285 127 4286
spec 4274 5 4287
imp 2965 3936
imp 850 4289
all 4290
all 4291
imp 4292 89
all 4293
imp 4294 89
* 618 252
s 4296
= 169 4297
imp 4298 89
all 4299
imp 4300 89
* 1 4297
+ 4302 17
= 5 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4301 4308
imp 4309 89
imp 4056 3936
imp 740 4311
all 4312
all 4313
imp 4314 89
imp 4310 4315
imp 4316 89
imp 4317 89
all 4318
= 289 252
imp 4320 89
all 4321
imp 4322 89
= 59 569
imp 4324 89
all 4325
imp 4326 89
imp 3728 4327
imp 302 4328
all 4329
* 620 569
s 4331
= 169 4332
imp 4333 89
all 4334
imp 4335 89
* 1 4332
+ 4337 17
= 5 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4336 4343
imp 4344 89
= 569 782
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 779 4350
imp 4351 89
= 112 782
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 779 4357
imp 4358 89
imp 4352 4359
imp 968 4360
all 4361
all 4362
imp 4363 89
imp 4345 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 3728 4369
imp 4330 4370
imp 4323 4371
= 289 569
imp 4373 89
all 4374
imp 4375 89
= 59 576
imp 4377 89
all 4378
imp 4379 89
imp 337 4380
imp 302 4381
all 4382
= 5 3493
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 3492 4388
imp 4389 89
= 576 2958
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 2956 4395
imp 4396 89
= 112 2958
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 2956 4402
imp 4403 89
imp 4397 4404
imp 568 4405
all 4406
all 4407
imp 4408 89
imp 4390 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 3874 4414
imp 4383 4415
imp 4376 4416
all 4417
= 747 578
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 575 4423
imp 4424 89
imp 4425 592
imp 568 4426
all 4427
all 4428
imp 4429 89
imp 564 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 337 4435
imp 557 4436
imp 550 4437
all 4438
all 4439
spec 608 5 1057
spec 4440 112 4441
spec 4418 17 4442
spec 4372 1 4443
mp 417 4444 1057
= 8 576
imp 4446 89
all 4447
imp 4448 89
imp 4449 4327
imp 302 4450
spec 4451 1 1057
mp 302 4452 1057
= 128 569
imp 4454 89
all 4455
imp 4456 89
= 25 252
imp 4458 89
all 4459
imp 4460 89
imp 3724 108
imp 4461 4462
spec 125 1 1057
spec 124 112 4464
spec 4463 252 4465
mp 421 4466 1057
mp 4457 4467 1057
mp 3874 4453 4468
intro 4469
intro 4470
gen 4471
mp 428 4445 4472
= 2006 127
imp 4474 89
all 4475
imp 4476 89
imp 2019 108
imp 3107 4478
spec 124 569 4464
spec 4479 112 4480
* 618 576
s 4482
= 7 4483
imp 4484 89
all 4485
imp 4486 89
* 1 4483
+ 4488 5
= 747 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4487 4494
imp 4495 89
= 8 747
imp 4497 89
all 4498
imp 4499 89
imp 4496 4500
= 8 780
imp 4502 89
all 4503
imp 4504 89
imp 789 4505
all 4506
= 8 1144
imp 4508 89
all 4509
imp 4510 89
imp 3481 4511
all 4512
all 4513
spec 613 569 1057
spec 4514 252 4515
spec 4507 17 4516
spec 4501 1 4517
mp 2894 4518 1057
mp 4449 4481 4519
mp 4477 4520 1057
mp 421 4473 4521
imp 2988 4359
imp 1282 4523
all 4524
all 4525
imp 4526 89
all 4527
imp 4528 89
spec 4527 1 1057
= 5 252
imp 4531 89
= 722 576
imp 4533 89
all 4534
imp 4535 89
= 569 3594
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 3593 4541
imp 4542 89
= 127 3594
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 3593 4548
imp 4549 89
imp 4543 4550
imp 4536 4551
= 252 2958
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 2956 4557
imp 4558 89
imp 4397 4559
imp 1065 4560
all 4561
spec 4562 5 1057
spec 4552 1 4563
mp 740 4564 1057
* 356 1144
s 4566
= 7 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 5
= 1219 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
imp 4580 4543
imp 4536 4581
imp 3012 4397
imp 1065 4583
all 4584
spec 4585 5 1057
spec 4582 1 4586
mp 740 4587 1057
mp 2965 4588 1057
mp 4056 4565 4589
intro 4590
= 25 569
imp 4592 89
all 4593
imp 4594 89
spec 3110 252 3111
spec 3117 252 3118
mp 850 4597 1057
mp 4595 4596 4598
mp 4532 4599 1057
mp 740 4591 4600
mp 3936 1057 4601
intro 4602
* 6 747
s 4604
= 169 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 17
= 127 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
subst 3145 5 252 1057 3147
* 846 780
s 4620
= 7 4621
imp 4622 89
all 4623
imp 4624 89
* 1 4621
+ 4626 5
= 1144 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4625 4632
imp 4633 89
* 1164 747
s 4635
= 7 4636
imp 4637 89
all 4638
imp 4639 89
* 1 4636
+ 4641 5
= 127 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4640 4647
imp 4648 89
= 619 4621
imp 4650 89
all 4651
imp 4652 89
+ 4626 127
= 1144 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4653 4659
imp 4660 89
* 1164 1144
s 4662
= 1085 4663
imp 4664 89
all 4665
imp 4666 89
* 1 4663
+ 4668 252
= 1219 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4667 4674
imp 4675 89
= 7 4663
imp 4677 89
all 4678
imp 4679 89
+ 4668 5
= 1219 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
imp 4688 1663
imp 4676 4689
* 1424 1219
s 4691
= 169 4692
imp 4693 89
all 4694
imp 4695 89
* 1 4692
+ 4697 17
= 1617 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4696 4703
imp 4704 89
= 7 4692
imp 4706 89
all 4707
imp 4708 89
+ 4697 5
= 1617 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 4709 4715
imp 4716 89
imp 4717 104
imp 4705 4718
all 4719
* 356 1617
s 4721
= 169 4722
imp 4723 89
all 4724
imp 4725 89
* 1 4722
+ 4727 17
= 3043 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4726 4733
imp 4734 89
= 7 4722
imp 4736 89
all 4737
imp 4738 89
+ 4727 5
= 3043 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 4739 4745
imp 4746 89
imp 4747 104
imp 4735 4748
all 4749
all 4750
= 3064 519
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 517 4756
imp 4757 89
= 3064 674
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 673 4763
imp 4764 89
imp 4765 104
imp 4758 4766
all 4767
all 4768
all 4769
spec 687 780 1057
spec 4770 747 4771
spec 4751 252 4772
spec 4720 112 4773
spec 4690 1 4774
mp 4661 4775 1057
mp 4634 4776 1057
subst 4649 112 1 4777 1057
intro 4778
* 6 1144
s 4780
= 169 4781
imp 4782 89
all 4783
imp 4784 89
* 1 4781
+ 4786 17
= 1219 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4785 4792
imp 4793 89
= 1 569
refl 252
law 4796
subst 4795 252 5 4619 4797
subst 4794 5 252 4798 1057
mp 4634 4779 4799
subst 4618 252 5 4619 4800
mp 3936 1057 4801
intro 4802
mp 4532 4603 4803
intro 4804
dne 4805
intro 4806
intro 4807
gen 4808
gen 4809
mp 4292 4530 4810
intro 4811
intro 4812
mp 4314 1057 1057
intro 4814
intro 4815
mp 4316 1057 4816
intro 4817
dne 4818
mp 4314 4813 4819
intro 4820
mp 4310 1057 1057
intro 4822
intro 4823
mp 4316 1057 4824
intro 4825
dne 4826
mp 4310 4821 4827
intro 4828
mp 4317 4829 1057
mp 4529 1057 4830
intro 4831
gen 4832
mp 4319 4522 4833
intro 4834
dne 4835
mp 4295 1057 4836
intro 4837
gen 4838
mp 4271 4288 4839
intro 4840
dne 4841
mp 4269 1057 4842
intro 4843
gen 4844
mp 4182 4258 4845
intro 4846
dne 4847
intro 4848
= 25 168
imp 4850 89
all 4851
imp 4852 89
imp 186 108
imp 4853 4854
spec 124 193 4464
spec 4855 17 4856
spec 102 1 1057
mp 102 4857 4858
mp 480 4859 1057
mp 337 4849 4860
intro 4861
intro 4862
gen 4863
mp 4206 4257 4864
mp 4185 4193 4865
intro 4866
intro 4867
intro 4868
gen 4869
gen 4870
gen 4871
gen 4872
mp 721 4172 4873
intro 4874
+ 527 5
= 4876 252
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 673 4881
imp 4882 89
+ 527 17
= 4884 252
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 517 4889
imp 4890 89
= 722 4297
imp 4892 89
all 4893
imp 4894 89
* 4297 1
+ 4896 112
= 4897 569
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
= 7 4297
imp 4905 89
all 4906
imp 4907 89
+ 4896 5
= 4909 569
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4908 4914
imp 4915 89
imp 4916 1137
imp 4904 4917
* 4332 1
+ 4919 17
= 4920 576
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4336 4925
imp 4926 89
= 7 4332
imp 4928 89
all 4929
imp 4930 89
+ 4919 5
= 4932 576
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4931 4937
imp 4938 89
imp 4939 104
imp 4927 4940
all 4941
= 644 747
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 643 4947
imp 4948 89
= 362 747
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 360 4954
imp 4955 89
imp 4956 104
imp 4949 4957
all 4958
all 4959
spec 663 127 1057
spec 4960 237 4961
spec 4942 5 4962
spec 4918 1 4963
+ 4302 5
= 569 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4908 4970
imp 4971 89
imp 4972 4916
* 571 1
+ 4974 5
= 4975 576
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 575 4980
imp 4981 89
imp 585 4982
all 4983
= 747 244
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 242 4989
imp 4990 89
= 376 747
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 242 4996
imp 4997 89
imp 4991 4998
all 4999
all 5000
spec 668 127 1057
spec 5001 112 5002
spec 4984 17 5003
spec 4973 5 5004
mp 526 5005 1057
mp 4891 4964 5006
spec 4973 1 5004
mp 681 5008 1057
mp 4883 5007 5009
intro 5010
intro 5011
gen 5012
gen 5013
gen 5014
gen 5015
gen 5016
mp 688 4875 5017
intro 5018
mp 242 1057 1057
intro 5020
intro 5021
mp 250 1057 5022
intro 5023
dne 5024
mp 242 1057 5025
mp 248 1057 1057
intro 5027
intro 5028
mp 250 1057 5029
intro 5030
dne 5031
spec 4886 1 1057
* 485 5
+ 5034 17
= 5035 1
= 1 252
refl 127
law 5038
subst 5037 127 244 1057 5039
= 5035 42
= 527 518
spec 66 238 1057
spec 5042 1 5043
refl 376
law 5045
subst 5041 375 243 5044 5046
subst 5036 244 127 5040 5047
mp 377 5033 5048
intro 5049
mp 4888 1057 5050
intro 5051
gen 5052
mp 247 5032 5053
intro 5054
dne 5055
mp 380 5026 5056
intro 5057
intro 5058
gen 5059
gen 5060
gen 5061
gen 5062
mp 669 5019 5063
intro 5064
imp 630 89
all 5066
+ 625 17
= 626 5068
+ 1 127
= 5070 3990
= 127 112
imp 5071 5072
+ 1 252
= 5074 13
= 252 5
imp 5075 5076
all 5077
spec 46 112 1057
spec 5078 17 5079
spec 5073 625 5080
+ 1824 127
= 5082 1
= 569 1
* 620 1
+ 5085 112
+ 1824 112
= 5086 5087
imp 337 1137
imp 121 5089
spec 214 5 1057
spec 5090 1 5091
= 722 620
imp 5093 89
all 5094
imp 5095 89
= 619 846
imp 5097 89
all 5098
imp 5099 89
+ 988 112
= 5101 569
+ 5085 127
= 5103 569
imp 5104 204
imp 5102 5105
imp 5100 5106
= 1085 1164
imp 5108 89
all 5109
imp 5110 89
+ 1086 127
= 5112 576
* 846 1
+ 5114 252
= 5115 576
imp 5116 204
imp 5113 5117
imp 5111 5118
all 5119
= 2190 1424
imp 5121 89
all 5122
imp 5123 89
+ 1165 252
= 5125 747
* 1164 1
+ 5127 17
= 5128 747
imp 5129 204
imp 5126 5130
imp 5124 5131
all 5132
all 5133
= 619 1527
imp 5135 89
all 5136
imp 5137 89
+ 1570 112
= 5139 780
* 1424 1
+ 5141 17
= 5142 780
imp 5143 204
imp 5140 5144
imp 5138 5145
all 5146
all 5147
all 5148
= 626 1144
= 629 1144
imp 5151 204
imp 5150 5152
imp 624 5153
all 5154
all 5155
all 5156
all 5157
spec 638 252 1057
spec 5158 127 5159
spec 5149 17 5160
spec 5134 112 5161
spec 5120 1 5162
spec 5107 5 5163
mp 5096 5164 1057
mp 630 5165 1057
mp 627 5166 1057
mp 108 5092 5167
= 1085 846
imp 5169 89
all 5170
imp 5171 89
= 5082 569
= 5086 569
imp 5174 337
imp 5173 5175
imp 5172 5176
= 2190 1164
imp 5178 89
all 5179
imp 5180 89
+ 1086 252
= 5182 576
+ 5114 127
= 5184 576
imp 5185 204
imp 5183 5186
imp 5181 5187
all 5188
= 3180 1424
imp 5190 89
all 5191
imp 5192 89
+ 1165 569
= 5194 747
imp 5195 5130
imp 5193 5196
all 5197
all 5198
spec 5149 112 5160
spec 5199 17 5200
spec 5189 5 5201
spec 5177 1 5202
mp 624 5203 1057
mp 627 5204 1057
mp 630 5205 1057
mp 204 5168 5206
subst 3145 5 1 5207 3147
subst 1387 1 5 5208 1407
refl 5068
law 5210
subst 5088 5 1 5209 5211
= 1 5101
refl 629
law 5214
subst 5213 629 252 1057 5215
subst 5084 629 5068 5212 5216
subst 5083 252 5068 5217 1057
mp 5069 5081 5218
mp 1662 1057 5219
intro 5220
gen 5221
mp 5067 1057 5222
intro 5223
dne 5224
mp 37 1057 5225
intro 5226
gen 5227
mp 647 1057 5228
intro 5229
dne 5230
intro 5231
mp 655 1057 1057
intro 5233
intro 5234
mp 657 1057 5235
intro 5236
dne 5237
mp 655 5232 5238
intro 5239
mp 360 1057 1057
intro 5241
intro 5242
mp 657 1057 5243
intro 5244
dne 5245
mp 360 5240 5246
intro 5247
mp 658 5248 1057
intro 5249
mp 648 1057 1057
intro 5251
intro 5252
mp 650 1057 5253
intro 5254
dne 5255
mp 648 5250 5256
intro 5257
mp 643 1057 1057
intro 5259
intro 5260
mp 650 1057 5261
intro 5262
dne 5263
mp 643 5258 5264
intro 5265
mp 651 5266 1057
intro 5267
intro 5268
gen 5269
gen 5270
gen 5271
gen 5272
mp 664 5065 5273
intro 5274
s 5082
+ 5276 1
= 5277 5082
imp 5278 89
all 5279
imp 5280 89
spec 181 626 1057
+ 5101 1
= 5283 5082
imp 5284 89
all 5285
imp 5286 89
= 5277 5101
imp 5288 89
all 5289
imp 5290 89
+ 2195 252
s 5292
+ 5293 1
* 846 17
+ 5295 127
= 5294 5296
imp 5297 89
all 5298
imp 5299 89
+ 5296 1
= 5301 5
imp 5302 89
all 5303
imp 5304 89
= 5294 5
imp 5306 89
all 5307
imp 5308 89
imp 5305 5309
imp 5300 5310
* 1164 127
+ 5312 569
s 5313
+ 5314 1
= 5315 17
imp 5316 89
all 5317
imp 5318 89
= 5315 5
imp 5320 89
all 5321
imp 5322 89
imp 108 5323
imp 5319 5324
all 5325
s 626
spec 125 5327 1057
spec 5326 629 5328
spec 5311 626 5329
+ 1824 620
+ 5331 1
= 5332 5101
imp 5333 89
all 5334
imp 5335 89
= 5277 5331
imp 5337 89
all 5338
imp 5339 89
+ 2195 846
= 5294 5341
imp 5342 89
all 5343
imp 5344 89
+ 5341 1
= 5346 5
imp 5347 89
all 5348
imp 5349 89
imp 5350 5309
imp 5345 5351
+ 625 618
spec 5326 5353 5328
spec 5352 629 5354
+ 1824 618
+ 5356 1
= 5357 5331
imp 5358 89
all 5359
imp 5360 89
= 5277 5356
imp 5362 89
all 5363
imp 5364 89
+ 2195 620
= 5294 5366
imp 5367 89
all 5368
imp 5369 89
+ 5366 1
= 5371 5
imp 5372 89
all 5373
imp 5374 89
imp 5375 5309
imp 5370 5376
+ 625 356
spec 5326 5378 5328
spec 5377 5353 5379
= 5327 5378
= 5276 1
imp 5382 5309
spec 110 5327 1057
spec 5383 5378 5384
= 1 5356
addS 625 112
law 5387
refl 5378
law 5389
subst 5386 5378 5327 5388 5390
mp 5381 5385 5391
mp 5365 5380 5392
+ 1824 1
= 5394 1824
imp 5395 89
all 5396
imp 5397 89
+ 2195 1
= 5399 2195
imp 5400 89
all 5401
imp 5402 89
= 1085 5
imp 5404 89
all 5405
imp 5406 89
+ 2195 5
= 5371 5408
imp 5409 89
all 5410
imp 5411 89
imp 5407 5412
imp 5403 5413
+ 5312 1
= 5415 5312
imp 5416 89
all 5417
imp 5418 89
+ 5312 17
+ 5420 1
+ 5312 5
= 5421 5422
imp 5423 89
all 5424
imp 5425 89
imp 108 5426
imp 5419 5427
all 5428
+ 3294 1
= 5430 112
imp 5431 89
all 5432
imp 5433 89
+ 3294 17
+ 5435 1
= 5436 135
imp 5437 89
all 5438
imp 5439 89
imp 108 5440
imp 5434 5441
all 5442
all 5443
spec 144 625 1057
spec 5444 625 5445
spec 5429 356 5446
spec 5414 618 5447
spec 92 625 1057
mp 5398 5448 5449
mp 624 5450 1057
mp 5361 5393 5451
mp 5340 5355 5452
+ 988 1
= 5454 5101
imp 5455 89
all 5456
imp 5457 89
= 5332 988
imp 5459 89
all 5460
imp 5461 89
= 5346 5295
imp 5463 89
all 5464
imp 5465 89
+ 5295 1
= 5467 5
imp 5468 89
all 5469
imp 5470 89
imp 5471 5350
imp 5466 5472
+ 5312 1164
+ 5474 1
= 5475 17
imp 5476 89
all 5477
imp 5478 89
= 5475 5
imp 5480 89
all 5481
imp 5482 89
imp 108 5483
imp 5479 5484
all 5485
spec 125 5353 1057
spec 5486 628 5487
spec 5473 629 5488
* 620 168
+ 5490 1
= 5491 988
imp 5492 89
all 5493
imp 5494 89
= 5332 5490
imp 5496 89
all 5497
imp 5498 89
* 846 356
= 5346 5500
imp 5501 89
all 5502
imp 5503 89
+ 5500 1
= 5505 5
imp 5506 89
all 5507
imp 5508 89
imp 5509 5350
imp 5504 5510
* 618 6
spec 5486 5512 5487
spec 5511 628 5513
= 5353 5512
= 5331 1
imp 5516 5350
spec 110 5353 1057
spec 5517 5512 5518
= 1 5490
mulS 618 5
law 5521
refl 5512
law 5523
subst 5520 5512 5353 5522 5524
mp 5515 5519 5525
mp 5499 5514 5526
= 5505 1086
imp 5528 89
all 5529
imp 5530 89
imp 2023 5531
imp 2194 5532
= 3180 1164
imp 5534 89
all 5535
imp 5536 89
* 1164 17
+ 5538 1
= 5539 1165
imp 5540 89
all 5541
imp 5542 89
imp 108 5543
imp 5537 5544
all 5545
= 3193 112
imp 5547 89
all 5548
imp 5549 89
* 1424 17
+ 5551 1
= 5552 148
imp 5553 89
all 5554
imp 5555 89
imp 108 5556
imp 5550 5557
all 5558
all 5559
spec 157 618 1057
spec 5560 618 5561
spec 5546 6 5562
spec 5533 1 5563
mp 2189 5564 2228
mp 186 5565 1057
mp 5495 5527 5566
mp 5462 5489 5567
= 629 629
spec 5456 17 1057
mp 5569 5570 5215
intro 5571
mp 5458 5568 5572
mp 5336 5453 5573
mp 5291 5330 5574
= 629 626
= 5101 1
imp 5577 5305
spec 110 629 1057
spec 5578 626 5579
= 1 5082
refl 626
law 5582
subst 5581 626 252 1057 5583
subst 5577 252 626 5584 1057
mp 5576 5580 5585
mp 5287 5575 5586
mp 5281 5282 5587
intro 5588
imp 204 89
spec 616 1 1057
spec 615 5 5591
mp 5590 5592 1057
mp 186 5589 5593
intro 5594
dne 5595
intro 5596
intro 5597
intro 5598
gen 5599
gen 5600
gen 5601
gen 5602
gen 5603
gen 5604
mp 639 5275 5605
intro 5606
imp 1387 89
spec 210 1 1057
spec 209 5 5609
imp 345 337
spec 206 5 1057
spec 5611 1 5612
mp 200 5613 1057
mp 204 5610 5614
imp 1137 121
spec 110 5 1057
spec 5616 1 5617
subst 1387 1 5 1057 1407
mp 104 5618 5619
mp 108 1057 5620
intro 5621
mp 5608 5615 5622
intro 5623
gen 5624
gen 5625
mp 617 5607 5626
intro 5627
+ 5 243
= 5629 127
spec 4459 243 1057
* 5 485
+ 17 5632
= 5633 1
= 25 42
spec 15 5 1057
spec 5635 243 5636
subst 5634 244 127 5040 5637
mp 5630 5631 5638
intro 5639
mp 4461 1057 5640
intro 5641
gen 5642
mp 247 5032 5643
intro 5644
dne 5645
intro 5646
gen 5647
gen 5648
gen 5649
gen 5650
mp 614 5628 5651
intro 5652
= 7 127
imp 5654 89
all 5655
imp 5656 89
* 6 252
s 5658
* 5659 1
* 4297 17
s 5661
= 5660 5662
imp 5663 89
all 5664
imp 5665 89
imp 5657 5666
all 5667
imp 5668 89
all 5669
imp 204 425
imp 302 5671
all 5672
* 6 569
s 5674
* 5675 1
* 2881 17
s 5677
= 5676 5678
imp 5679 89
all 5680
imp 5681 89
imp 480 5682
all 5683
imp 5684 89
all 5685
imp 5686 89
imp 5673 5687
imp 417 5688
spec 499 17 1057
spec 5689 5 5690
mp 550 5691 1057
mp 557 5692 1057
+ 4302 112
= 5 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 4895 5699
imp 5700 89
imp 756 3936
imp 740 5702
all 5703
all 5704
imp 5705 89
imp 5701 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
s 5034
* 484 252
+ 5713 17
* 5712 5714
+ 252 5715
= 5716 519
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 517 5721
imp 5722 89
* 4332 112
s 5724
* 4331 576
+ 5726 127
* 5725 5727
+ 576 5728
= 5729 578
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 575 5734
imp 5735 89
imp 585 5736
imp 568 5737
all 5738
all 5739
imp 5740 89
imp 5723 5741
imp 5742 89
s 375
* 237 127
+ 5745 5
* 5744 5746
+ 127 5747
spec 5709 5748 1057
= 25 484
imp 5750 89
all 5751
imp 5752 89
imp 121 3116
spec 175 5 1057
spec 5754 237 5755
= 128 484
imp 5757 89
all 5758
imp 5759 89
= 25 127
imp 5761 89
all 5762
imp 5763 89
= 113 252
imp 5765 89
all 5766
imp 5767 89
imp 3724 121
imp 5768 5769
= 128 17
imp 5771 89
all 5772
imp 5773 89
imp 108 692
imp 5774 5775
all 5776
spec 125 5 1057
spec 5777 112 5778
spec 5770 237 5779
mp 5764 5780 1057
+ 2779 1
= 5782 484
imp 5783 89
all 5784
imp 5785 89
= 128 2779
imp 5787 89
all 5788
imp 5789 89
* 51 252
= 3720 5791
imp 5792 89
all 5793
imp 5794 89
+ 5791 1
= 5796 5
imp 5797 89
all 5798
imp 5799 89
imp 5800 3724
imp 5795 5801
= 3732 17
imp 5803 89
all 5804
imp 5805 89
imp 108 3736
imp 5806 5807
all 5808
spec 125 112 1057
spec 5809 2323 5810
spec 5802 237 5811
= 112 2323
imp 1663 3724
spec 110 112 1057
spec 5814 2323 5815
= 1 2779
spec 56 112 1057
refl 2323
law 5819
subst 5817 2323 112 5818 5820
mp 5813 5816 5821
mp 5790 5812 5822
= 128 127
imp 5824 89
all 5825
imp 5826 89
= 289 356
imp 5828 89
all 5829
imp 5830 89
= 289 618
imp 5832 89
all 5833
imp 5834 89
= 5796 625
imp 5836 89
all 5837
imp 5838 89
imp 3724 5839
imp 5835 5840
= 289 620
imp 5842 89
all 5843
imp 5844 89
+ 1910 1
= 5846 988
imp 5847 89
all 5848
imp 5849 89
imp 108 5850
imp 5845 5851
all 5852
= 5846 148
imp 5854 89
all 5855
imp 5856 89
imp 108 5857
imp 550 5858
all 5859
all 5860
spec 157 51 1057
spec 5861 168 5862
spec 5853 112 5863
spec 5841 112 5864
spec 293 17 1057
mp 5831 5865 5866
spec 92 112 1057
mp 5827 5867 5868
mp 5786 5823 5869
mp 5760 5781 5870
mp 5753 5756 5871
mp 517 1057 5872
* 1 5746
+ 5874 127
* 5875 238
+ 5876 5
= 5748 5877
spec 5718 5875 1057
s 527
* 5880 5714
+ 252 5881
* 1 5714
+ 5883 252
* 5884 485
+ 5885 17
= 5882 5886
s 4896
* 4296 569
+ 5889 5
* 5888 5890
+ 569 5891
* 1 5890
+ 5893 569
* 5894 4297
+ 5895 5
= 5892 5896
all 5897
s 4919
* 4331 17
+ 5900 5
* 5899 5901
+ 17 5902
* 1 5901
+ 5904 17
* 5905 4332
+ 5906 5
= 5903 5907
all 5908
all 5909
spec 512 237 1057
spec 5910 127 5911
spec 5898 5 5912
spec 5887 1 5913
mp 5878 5879 5914
intro 5915
mp 5720 5873 5916
intro 5917
mp 5723 1057 5918
= 4974 5728
imp 5920 89
all 5921
imp 5922 89
* 3456 1
= 5924 5
imp 5925 89
all 5926
imp 5927 89
+ 747 5
= 5929 3493
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 3492 5934
imp 5935 89
imp 5928 5936
imp 3500 5937
+ 5889 112
* 5662 5939
= 169 3502
imp 5941 89
all 5942
imp 5943 89
+ 3507 17
= 780 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5944 5950
imp 5951 89
* 3502 1
= 5953 5
imp 5954 89
all 5955
imp 5956 89
+ 780 5
= 5958 5945
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5944 5963
imp 5964 89
imp 5957 5965
imp 5952 5966
all 5967
= 169 4064
imp 5969 89
all 5970
imp 5971 89
+ 4069 17
= 1144 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5972 5978
imp 5979 89
* 4064 1
= 5981 5
imp 5982 89
all 5983
imp 5984 89
+ 1144 5
= 5986 5973
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5972 5991
imp 5992 89
imp 5985 5993
imp 5980 5994
all 5995
all 5996
= 1219 519
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 517 6002
imp 6003 89
+ 1219 5
= 6005 519
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 517 6010
imp 6011 89
imp 531 6012
imp 6004 6013
all 6014
all 6015
all 6016
spec 545 569 1057
spec 6017 252 6018
spec 5997 5 6019
spec 5968 1 6020
spec 5938 5940 6021
mp 585 6022 1057
= 4974 5725
imp 6024 89
all 6025
imp 6026 89
* 846 576
s 6028
* 6029 127
s 6030
= 5924 6031
imp 6032 89
all 6033
imp 6034 89
* 6031 5
= 5924 6036
imp 6037 89
all 6038
imp 6039 89
imp 6035 6040
= 5953 17
imp 6042 89
all 6043
imp 6044 89
= 5953 69
imp 6046 89
all 6047
imp 6048 89
imp 6045 6049
all 6050
spec 322 5659 1057
spec 6051 5662 6052
spec 6041 5939 6053
= 7 569
imp 6055 89
all 6056
imp 6057 89
* 6 576
s 6059
* 6060 1
= 6061 6031
imp 6062 89
all 6063
imp 6064 89
imp 6058 6065
spec 6066 5 1057
mp 568 6067 1057
mp 6027 6054 6068
mp 5923 6023 6069
intro 6070
intro 6071
gen 6072
gen 6073
mp 5740 5919 6074
intro 6075
mp 5743 5749 6076
intro 6077
mp 5711 1057 6078
intro 6079
gen 6080
mp 5670 5693 6081
intro 6082
dne 6083
intro 6084
intro 6085
intro 6086
gen 6087
gen 6088
gen 6089
gen 6090
mp 609 5653 6091
intro 6092
mp 517 1057 1057
intro 6094
intro 6095
mp 525 1057 6096
intro 6097
dne 6098
mp 517 1057 6099
mp 523 1057 1057
intro 6101
intro 6102
mp 525 1057 6103
intro 6104
dne 6105
+ 569 17
= 6107 5694
imp 6108 89
all 6109
imp 6110 89
= 4896 17
imp 6112 89
all 6113
+ 576 112
+ 4337 127
= 6115 6116
imp 6117 89
all 6118
imp 6119 89
* 8 4297
+ 6121 112
= 6107 6122
spec 6118 8 1057
* 18 4332
+ 6125 127
= 3990 6126
* 5 4297
+ 6128 112
= 1 576
refl 569
law 6131
subst 6130 569 6129 1057 6132
* 17 4332
+ 6134 127
+ 6135 1
= 6136 6126
* 4332 5
= 1 6138
refl 4896
law 6140
subst 6139 4896 17 1057 6141
subst 1666 17 4896 6142 1674
+ 6135 6138
= 6144 1
* 127 252
* 1 6146
* 5 6146
+ 253 112
+ 6148 6149
+ 5 6150
+ 1460 6151
+ 6147 6152
+ 1 6153
= 1 6126
= 6126 1
+ 6148 253
+ 5 6157
+ 1460 6158
+ 6147 6159
+ 1 6160
+ 6161 112
* 252 569
* 5 6163
* 17 6163
+ 6165 1664
+ 17 6166
+ 894 6167
+ 6164 6168
+ 5 6169
+ 6170 127
= 6171 1
+ 6160 112
+ 1 6173
+ 6169 127
+ 5 6175
= 6176 8
= 6175 1
+ 6159 112
+ 6147 6179
+ 6168 127
+ 6164 6181
+ 6164 1
= 6182 6183
= 6181 1
+ 6158 112
+ 1460 6186
+ 6167 127
+ 894 6188
+ 894 1
= 6189 6190
= 6188 1
+ 6157 112
+ 5 6193
+ 6166 127
+ 17 6195
= 6196 25
+ 6166 1
+ 1664 1
+ 6165 6199
= 6198 6200
* 569 576
* 112 6202
+ 6203 5
+ 6204 1
+ 6203 8
= 6205 6206
all 6207
spec 23 6148 1057
spec 6208 253 6209
spec 6201 112 6210
refl 6194
law 6212
subst 6197 6193 6150 6211 6213
+ 6167 1
+ 17 6198
= 6215 6216
+ 112 8
= 159 6218
all 6219
spec 23 5 1057
spec 6220 6157 6221
spec 6217 112 6222
subst 6192 6194 6151 6214 6223
refl 6187
law 6225
subst 6191 6186 6151 6224 6226
+ 6168 1
+ 894 6215
= 6228 6229
* 17 576
+ 6231 5
+ 6232 1
+ 6231 8
= 6233 6234
all 6235
spec 23 1460 1057
spec 6236 6158 6237
spec 6230 112 6238
subst 6185 6187 6152 6227 6239
refl 6180
law 6241
subst 6184 6179 6152 6240 6242
+ 6169 1
+ 6164 6228
= 6244 6245
* 17 6202
+ 6247 5
+ 6248 1
+ 6247 8
= 6249 6250
all 6251
spec 23 6147 1057
spec 6252 6159 6253
spec 6246 112 6254
subst 6178 6180 6153 6243 6255
refl 6174
law 6257
subst 6177 6173 6153 6256 6258
+ 6170 1
+ 5 6244
= 6260 6261
spec 23 1 1057
spec 22 6160 6263
spec 6262 112 6264
subst 6172 6174 6154 6259 6265
= 6126 5070
= 6125 1
+ 6146 252
+ 51 6269
* 13 6270
+ 5 17
+ 6163 569
+ 51 6273
* 6272 6274
= 6275 1
+ 6147 1460
+ 1 6277
+ 6278 6158
+ 6164 894
+ 5 6280
+ 6281 6167
= 6282 1
+ 6277 6158
+ 1 6284
+ 6280 6167
+ 5 6286
= 6287 8
+ 6280 1
+ 6164 6190
= 6289 6290
spec 6252 1460 6253
spec 6291 6158 6292
refl 6285
law 6294
subst 6288 6284 6160 6293 6295
+ 6281 1
+ 5 6289
= 6297 6298
spec 22 6277 6263
spec 6299 6158 6300
subst 6283 6285 6161 6296 6301
* 1 6270
* 5 6270
+ 6303 6304
* 5 6274
* 17 6274
+ 6306 6307
= 6308 1
+ 6278 6304
+ 6281 6307
= 6311 6297
= 6307 1
* 5 51
* 5 6269
+ 6314 6315
* 17 51
* 17 6273
+ 6317 6318
= 6319 1
+ 5 6315
+ 17 6318
= 6322 25
+ 6163 1
* 17 6324
+ 6165 70
= 6325 6326
* 112 8
+ 148 311
= 6328 6329
all 6330
spec 74 5 1057
spec 6331 6146 6332
spec 6327 252 6333
refl 6321
law 6335
subst 6323 6315 6157 6334 6336
+ 1 6318
= 6319 6338
spec 53 5 1057
refl 6316
law 6341
subst 6339 6314 5 6340 6342
subst 6320 6321 6158 6337 6343
* 17 289
+ 6317 70
= 6345 6346
spec 6331 51 6332
spec 6347 6269 6348
subst 6313 6316 6158 6344 6349
refl 6310
law 6351
subst 6312 6304 6158 6350 6352
+ 1 6307
= 6308 6354
= 6306 1
* 1 6269
+ 52 6357
* 5 6273
+ 6314 6359
= 6360 1
+ 1 6357
+ 5 6359
= 6363 8
* 5 6324
+ 6164 59
= 6365 6366
spec 74 1 1057
spec 73 6146 6368
spec 6367 252 6369
refl 6362
law 6371
subst 6364 6357 6277 6370 6372
+ 1 6359
= 6360 6374
spec 53 1 1057
refl 6358
law 6377
subst 6375 52 1 6376 6378
subst 6361 6362 6278 6373 6379
* 5 289
+ 6314 59
= 6381 6382
spec 73 51 6368
spec 6383 6269 6384
subst 6356 6358 6278 6380 6385
refl 6305
law 6387
subst 6355 6303 6278 6386 6388
subst 6309 6310 6279 6353 6389
* 6272 1
+ 59 70
= 6391 6392
spec 80 1 1057
spec 79 5 6394
spec 6393 6270 6395
subst 6276 6305 6279 6390 6396
subst 6276 6279 6161 6302 6397
* 13 4297
* 6272 4332
= 6400 6391
= 4332 1
+ 6269 51
+ 6273 51
= 6404 1
+ 51 252
+ 6146 6406
+ 6163 289
+ 51 6324
= 6408 6409
+ 6202 8
+ 6202 1
+ 5 6412
= 6411 6413
all 6414
spec 34 6146 1057
spec 6415 51 6416
spec 6410 252 6417
+ 252 51
+ 6146 6419
+ 569 51
+ 6163 6421
= 6422 6324
+ 1 569
= 3732 6424
spec 15 252 1057
spec 6425 51 6426
refl 6420
law 6428
subst 6423 6419 6406 6427 6429
+ 6273 1
+ 6163 3732
= 6431 6432
+ 6202 5
+ 6434 1
= 6435 6411
all 6436
spec 23 6146 1057
spec 6437 252 6438
spec 6433 51 6439
subst 6405 6420 6407 6430 6440
subst 6405 6407 6270 6418 6441
s 6269
= 1 6404
+ 6269 0
s 6445
+ 6273 0
s 6447
= 6448 193
add0 6269
law 6450
refl 6446
law 6452
subst 6449 6445 6269 6451 6453
addS 6269 0
law 6455
subst 6405 6446 6443 6454 6456
refl 6403
law 6458
subst 6444 6403 6443 6457 6459
= 4332 193
= 4331 1
+ 51 127
* 6463 252
* 6406 569
= 6465 1
+ 252 6146
spec 6425 6146 6426
+ 5791 6146
* 51 569
+ 6470 6163
+ 1 6163
= 6471 6472
spec 56 252 1057
refl 6469
law 6475
subst 6473 5791 252 6474 6476
* 6406 1
* 252 1
+ 55 6479
= 6478 6480
+ 51 5
* 6482 1
+ 55 59
= 6483 6484
all 6485
spec 80 51 1057
spec 6486 127 6487
spec 6481 252 6488
subst 6466 6469 6467 6477 6489
subst 6466 6467 6269 6468 6490
= 4331 1483
= 620 1
+ 127 51
= 3720 5074
spec 15 127 1057
spec 6495 51 6496
= 1 6419
= 6419 1
+ 127 0
s 6500
+ 252 0
s 6502
= 6503 193
add0 127
law 6505
refl 6501
law 6507
subst 6504 6500 127 6506 6508
addS 127 0
law 6510
subst 6499 6501 618 6509 6511
refl 6494
law 6513
subst 6498 6494 618 6512 6514
subst 6493 6494 6463 6497 6515
refl 4296
law 6517
subst 6492 618 6463 6516 6518
subst 6462 6464 6269 6491 6519
refl 4297
law 6521
subst 6461 4296 6269 6520 6522
subst 6402 6443 6403 6460 6523
subst 6402 6403 6270 6442 6524
refl 6399
law 6526
subst 6401 4297 6270 6525 6527
= 6125 4337
spec 5635 1 5636
refl 6121
law 6531
subst 6529 8 13 6530 6532
subst 6268 6399 6271 6528 6533
subst 6268 6271 6161 6398 6534
refl 6122
law 6536
subst 6267 6121 6161 6535 6537
subst 6156 6162 6154 6266 6538
subst 6155 6122 6154 6539 6537
+ 6151 6278
+ 1664 127
+ 6165 6542
+ 17 6543
+ 6544 6281
= 6545 1
+ 1460 6150
+ 6147 6547
+ 1 6548
+ 5 6549
+ 894 6543
+ 6164 6551
+ 5 6552
+ 17 6553
= 6554 1
+ 5 6548
+ 1 6556
+ 17 6552
+ 5 6558
= 6559 8
= 6558 1
+ 5 6547
+ 6147 6562
+ 17 6551
+ 6164 6564
= 6565 6183
+ 17 6190
+ 894 25
= 6567 6568
+ 5 113
= 6218 6570
all 6571
spec 34 5 1057
spec 6572 1460 6573
spec 6569 6150 6574
refl 6563
law 6576
subst 6566 6562 6152 6575 6577
+ 17 6183
+ 6164 25
= 6579 6580
spec 6572 6147 6573
spec 6581 6547 6582
subst 6561 6563 6153 6578 6583
refl 6557
law 6585
subst 6560 6556 6153 6584 6586
spec 6572 1 6573
spec 32 6548 6588
subst 6555 6557 6154 6587 6589
+ 6150 6278
+ 5 6591
+ 6543 6281
+ 17 6593
= 6594 25
= 6593 1
+ 1460 6149
+ 6147 6597
+ 1 6598
+ 6148 6599
+ 894 6542
+ 6164 6601
+ 5 6602
+ 6165 6603
= 6604 1
+ 6148 6598
+ 1 6606
+ 6165 6602
+ 5 6608
= 6609 8
= 6608 1
+ 6148 6597
+ 6147 6612
+ 6165 6601
+ 6164 6614
= 6615 6183
+ 6165 6190
+ 6165 1
+ 894 6618
= 6617 6619
+ 6203 1
+ 5 6621
= 6206 6622
all 6623
spec 34 6148 1057
spec 6624 1460 6625
spec 6620 6149 6626
refl 6613
law 6628
subst 6616 6612 6547 6627 6629
+ 6165 6183
+ 6164 6618
= 6631 6632
spec 6624 6147 6625
spec 6633 6597 6634
subst 6611 6613 6548 6630 6635
refl 6607
law 6637
subst 6610 6606 6548 6636 6638
+ 6165 8
+ 5 6618
= 6640 6641
spec 6624 1 6625
spec 6642 6598 6643
subst 6605 6607 6549 6639 6644
+ 6149 6278
+ 6148 6646
+ 6542 6281
+ 6165 6648
= 6649 6618
= 6648 1
+ 1460 112
+ 6147 6652
+ 1 6653
+ 253 6654
+ 894 127
+ 6164 6656
+ 5 6657
+ 1664 6658
= 6659 1
+ 253 6653
+ 1 6661
+ 1664 6657
+ 5 6663
= 6664 8
= 6663 1
+ 253 6652
+ 6147 6667
+ 1664 6656
+ 6164 6669
= 6670 6183
+ 1664 6190
+ 894 6199
= 6672 6673
+ 2491 8
+ 2491 1
+ 5 6676
= 6675 6677
all 6678
spec 34 253 1057
spec 6679 1460 6680
spec 6674 112 6681
refl 6668
law 6683
subst 6671 6667 6597 6682 6684
+ 1664 6183
+ 6164 6199
= 6686 6687
spec 6679 6147 6680
spec 6688 6652 6689
subst 6666 6668 6598 6685 6690
refl 6662
law 6692
subst 6665 6661 6598 6691 6693
+ 1664 8
+ 5 6199
= 6695 6696
spec 6679 1 6680
spec 6697 6653 6698
subst 6660 6662 6599 6694 6699
+ 112 6278
+ 253 6701
+ 127 6281
+ 1664 6703
= 6704 6199
= 6703 1
+ 112 6277
+ 1 6707
+ 127 6280
+ 5 6709
= 6710 8
= 6709 1
+ 112 1460
+ 6147 6713
+ 127 894
+ 6164 6715
= 6716 6183
= 128 5070
spec 15 112 1057
spec 6718 1460 6719
refl 6714
law 6721
subst 6717 6713 6652 6720 6722
+ 127 6183
+ 6164 128
= 6724 6725
+ 252 8
+ 5 3720
= 6727 6728
all 6729
spec 34 112 1057
spec 6730 6147 6731
spec 6726 1460 6732
subst 6712 6714 6653 6723 6733
refl 6708
law 6735
subst 6711 6707 6653 6734 6736
+ 127 8
+ 5 128
= 6738 6739
spec 6730 1 6731
spec 6740 6277 6741
subst 6706 6708 6654 6737 6742
refl 6702
law 6744
subst 6705 6701 6654 6743 6745
+ 6542 1
+ 1664 128
= 6747 6748
+ 2491 5
+ 6750 1
= 6751 6675
all 6752
spec 23 253 1057
spec 6753 112 6754
spec 6749 6278 6755
subst 6651 6702 6655 6746 6756
subst 6651 6655 6599 6700 6757
refl 6647
law 6759
subst 6650 6646 6599 6758 6760
+ 6543 1
+ 6165 6747
= 6762 6763
spec 6208 6149 6209
spec 6764 6278 6765
subst 6596 6647 6600 6761 6766
subst 6596 6600 6549 6645 6767
refl 6592
law 6769
subst 6595 6591 6549 6768 6770
+ 6544 1
+ 17 6762
= 6772 6773
spec 6220 6150 6221
spec 6774 6278 6775
subst 6546 6592 6550 6771 6776
subst 6546 6550 6154 6590 6777
+ 6151 4896
+ 6544 6138
= 6780 6772
= 6138 1
* 6270 1
* 6274 5
= 6784 1
* 6269 1
+ 55 6786
* 6273 5
+ 218 6788
= 6789 1
+ 1 6786
+ 5 6788
= 6792 8
= 6788 1
* 6146 1
+ 6795 6479
* 6163 5
* 569 5
+ 6797 6798
= 6799 1
+ 6147 6479
+ 6164 6798
= 6802 6183
* 569 1
= 6804 1483
spec 66 252 1057
spec 6805 1 6806
refl 6801
law 6808
subst 6803 6479 1460 6807 6809
+ 1 6798
= 6799 6811
= 6797 1
* 127 1460
* 252 894
= 6815 1
* 1417 252
* 253 1
* 5 6479
= 6818 6819
spec 86 1 1057
spec 85 127 6821
spec 6820 252 6822
* 127 1
* 6824 252
* 252 5
* 6826 569
= 6827 1483
= 6479 1460
spec 66 127 1057
spec 6829 1 6830
refl 6825
law 6832
subst 6828 6824 1417 6831 6833
= 1 6827
* 6826 1
* 252 59
= 6836 6837
* 6798 1
* 569 59
= 6839 6840
all 6841
spec 86 127 1057
spec 6842 1 6843
spec 6838 252 6844
subst 6835 6825 6814 6845 6833
subst 6816 6825 6817 6834 6846
subst 6816 6817 6147 6823 6847
* 127 6479
* 252 6798
= 6850 6479
refl 6849
law 6852
subst 6851 6479 1460 6807 6853
* 6163 1
* 252 6804
= 6855 6856
spec 6842 252 6843
spec 6857 1 6858
subst 6813 6849 6814 6854 6859
subst 6813 6814 6147 6848 6860
refl 6796
law 6862
subst 6812 6795 6147 6861 6863
subst 6800 6801 6277 6810 6864
* 6273 1
+ 6855 6804
= 6866 6867
* 6434 1
* 6202 1
+ 6870 59
= 6869 6871
all 6872
spec 80 6146 1057
spec 6873 252 6874
spec 6868 1 6875
subst 6794 6796 6277 6865 6876
refl 6791
law 6878
subst 6793 6786 6277 6877 6879
+ 1 6788
= 6789 6881
spec 56 1 1057
refl 6787
law 6884
subst 6882 55 1 6883 6885
subst 6790 6791 6278 6880 6886
* 6274 1
+ 55 6866
= 6888 6889
spec 6486 6269 6487
spec 6890 1 6891
subst 6785 6787 6278 6887 6892
= 6138 64
subst 6894 4297 6270 6525 6141
subst 6782 6783 6278 6893 6895
refl 6779
law 6897
subst 6781 4896 6278 6896 6898
+ 1 6138
= 6144 6900
= 6135 1
= 6135 5070
= 6134 1
= 6134 70
refl 6128
law 6906
subst 6905 4297 6270 6525 6907
subst 6904 6304 6158 6350 6908
refl 6129
law 6910
subst 6903 6128 6158 6909 6911
subst 6902 6186 6151 6224 6912
+ 6129 4896
refl 6914
law 6915
subst 6901 6129 6151 6913 6916
subst 6145 6779 6541 6899 6917
subst 6145 6541 6154 6778 6918
subst 6145 6154 6122 6540 6919
subst 6137 4896 17 6143 6920
subst 6127 6129 569 6133 6921
mp 6123 6124 6922
intro 6923
mp 6120 1057 6924
intro 6925
gen 6926
mp 6114 1057 6927
intro 6928
dne 6929
mp 6111 1057 6930
intro 6931
gen 6932
mp 522 6106 6933
intro 6934
dne 6935
mp 536 6100 6936
intro 6937
intro 6938
intro 6939
gen 6940
gen 6941
gen 6942
gen 6943
gen 6944
mp 546 6093 6945
intro 6946
* 127 112
+ 6948 17
* 723 6949
+ 112 6950
= 6951 1
* 5 112
* 1 6953
* 17 112
* 1 6955
* 112 112
* 17 6957
* 1 6958
+ 17 6955
+ 5 6960
+ 6959 6961
+ 6956 6962
+ 6954 6963
+ 64 6964
* 5 6949
+ 6966 112
* 6967 618
+ 6968 17
= 1 6969
= 6969 1
+ 6959 6960
+ 6956 6972
+ 6954 6973
+ 64 6974
+ 6975 5
* 5 17
* 5 2630
* 112 127
* 5 6979
* 127 127
* 112 6981
* 5 6982
+ 112 6979
+ 6983 6984
+ 6980 6985
+ 6978 6986
+ 6977 6987
+ 6988 17
= 6989 1
+ 6974 5
+ 64 6991
+ 6987 17
+ 6977 6993
+ 6977 1
= 6994 6995
= 6993 1
+ 6973 5
+ 6954 6998
+ 6986 17
+ 6978 7000
+ 6978 1
= 7001 7002
= 7000 1
+ 6972 5
+ 6956 7005
+ 6985 17
+ 6980 7007
+ 6980 1
= 7008 7009
= 7007 1
+ 6960 5
+ 6959 7012
+ 6984 17
+ 6983 7014
+ 6983 1
= 7015 7016
= 7014 1
+ 5 6955
+ 17 7019
+ 112 25
+ 17 113
= 7021 7022
all 6740
spec 34 17 1057
spec 7024 5 7025
spec 7023 6955 7026
+ 6955 5
+ 17 7028
+ 6979 17
+ 112 7030
= 7031 113
+ 6979 1
+ 1 6979
= 7033 7034
spec 15 6955 1057
spec 7035 5 7036
refl 7029
law 7038
subst 7032 7028 7019 7037 7039
+ 6984 1
+ 112 7033
= 7041 7042
+ 3804 1
= 7044 6738
all 7045
spec 23 17 1057
spec 7046 6955 7047
spec 7043 5 7048
subst 7018 7029 7020 7040 7049
subst 7018 7020 6961 7027 7050
refl 7013
law 7052
subst 7017 7012 6961 7051 7053
+ 6985 1
+ 6983 7041
= 7055 7056
* 252 252
* 127 7058
* 17 7059
+ 7060 5
+ 7061 1
+ 7060 8
= 7062 7063
all 7064
spec 23 6959 1057
spec 7065 6960 7066
spec 7057 5 7067
subst 7011 7013 6962 7054 7068
refl 7006
law 7070
subst 7010 7005 6962 7069 7071
+ 6986 1
+ 6980 7055
= 7073 7074
* 17 6146
+ 7076 5
+ 7077 1
+ 7076 8
= 7078 7079
all 7080
spec 23 6956 1057
spec 7081 6972 7082
spec 7075 5 7083
subst 7004 7006 6963 7072 7084
refl 6999
law 7086
subst 7003 6998 6963 7085 7087
+ 6987 1
+ 6978 7073
= 7089 7090
* 17 854
+ 7092 5
+ 7093 1
+ 7092 8
= 7094 7095
all 7096
spec 23 6954 1057
spec 7097 6973 7098
spec 7091 5 7099
subst 6997 6999 6964 7088 7100
refl 6992
law 7102
subst 6996 6991 6964 7101 7103
+ 6988 1
+ 6977 7089
= 7105 7106
+ 7028 1
+ 6955 8
= 7108 7109
all 7110
spec 23 64 1057
spec 7111 6974 7112
spec 7107 5 7113
subst 6990 6992 6965 7104 7114
= 6969 42
= 6968 1
+ 6956 17
+ 64 7118
+ 51 112
* 7119 7120
+ 6980 112
+ 6977 7122
* 7123 6463
= 7124 1
+ 64 6954
+ 7126 6973
+ 6977 6978
+ 7128 1
+ 6977 7002
= 7129 7130
spec 7111 6954 7112
spec 7131 6973 7132
* 64 7120
* 7118 7120
+ 7134 7135
* 6977 6463
* 7122 6463
+ 7137 7138
= 7139 1
+ 7126 7135
+ 7128 7138
= 7142 7129
= 7138 1
+ 6956 6959
+ 7145 6960
+ 6980 6983
+ 7147 1
+ 6980 7016
= 7148 7149
spec 7081 6959 7082
spec 7150 6960 7151
* 6956 7120
* 17 7120
+ 7153 7154
* 6980 6463
* 112 6463
+ 7156 7157
= 7158 1
+ 7145 7154
+ 7147 7157
= 7161 7148
= 7157 1
+ 6317 6955
* 112 51
+ 7165 6979
= 7166 7034
spec 53 17 1057
refl 7164
law 7169
subst 7167 6317 17 7168 7170
* 112 289
+ 7165 311
= 7172 7173
* 127 8
* 127 5
+ 7176 6824
= 7175 7177
all 7178
spec 74 17 1057
spec 7179 51 7180
spec 7174 112 7181
subst 7163 7164 6960 7171 7182
refl 7160
law 7184
subst 7162 7154 6960 7183 7185
+ 1 7157
= 7158 7187
= 7156 1
* 6956 51
* 6956 112
+ 7190 7191
* 6980 51
* 6980 127
+ 7193 7194
= 7195 1
+ 6956 7191
+ 6980 7194
= 7198 7009
= 7194 1
* 6955 112
* 1 7201
* 6979 127
* 5 7203
= 7204 59
* 6979 1
* 112 6824
= 7206 7207
* 7176 1
* 127 59
= 7209 7210
all 7211
spec 86 17 1057
spec 7212 112 7213
spec 7208 112 7214
refl 7202
law 7216
subst 7205 7201 6958 7215 7217
* 6980 1
* 5 7206
= 7219 7220
spec 85 6955 6821
spec 7221 112 7222
subst 7200 7202 6959 7218 7223
refl 7197
law 7225
subst 7199 7191 6959 7224 7226
+ 1 7194
= 7195 7228
spec 53 6956 1057
refl 7192
law 7231
subst 7229 7190 6956 7230 7232
subst 7196 7197 7145 7227 7233
* 6980 289
+ 7193 7219
= 7235 7236
* 7076 8
* 7076 5
* 7076 1
+ 7239 7240
= 7238 7241
all 7242
spec 74 6956 1057
spec 7243 51 7244
spec 7237 112 7245
subst 7189 7192 7145 7234 7246
refl 7155
law 7248
subst 7188 7153 7145 7247 7249
subst 7159 7160 7146 7186 7250
* 7122 1
+ 7219 311
= 7252 7253
* 7077 1
+ 7240 59
= 7255 7256
all 7257
spec 80 6956 1057
spec 7258 17 7259
spec 7254 7120 7260
subst 7144 7155 7146 7251 7261
subst 7144 7146 6973 7152 7262
refl 7141
law 7264
subst 7143 7135 6973 7263 7265
+ 1 7138
= 7139 7267
= 7137 1
* 64 51
* 64 112
+ 7270 7271
* 6977 51
* 6977 127
+ 7273 7274
= 7275 1
+ 64 7271
+ 6977 7274
= 7278 6995
* 6977 1
* 5 70
= 7280 7281
spec 85 5 6821
spec 7282 112 7283
refl 7277
law 7285
subst 7279 7271 6954 7284 7286
+ 1 7274
= 7275 7288
spec 53 64 1057
refl 7272
law 7291
subst 7289 7270 64 7290 7292
subst 7276 7277 7126 7287 7293
* 6977 289
+ 7273 7280
= 7295 7296
* 6955 8
* 6955 5
* 6955 1
+ 7299 7300
= 7298 7301
all 7302
spec 74 64 1057
spec 7303 51 7304
spec 7297 112 7305
subst 7269 7272 7126 7294 7306
refl 7136
law 7308
subst 7268 7134 7126 7307 7309
subst 7140 7141 7127 7266 7310
* 7123 1
+ 7280 7252
= 7312 7313
* 7028 1
+ 7300 59
= 7315 7316
all 7317
spec 80 64 1057
spec 7318 7118 7319
spec 7314 7120 7320
subst 7125 7136 7127 7311 7321
subst 7125 7127 6975 7133 7322
* 7119 356
* 7123 618
= 7325 7312
= 618 1
+ 112 51
spec 6718 51 6719
= 1 6494
= 6494 1
+ 112 0
s 7332
= 6501 193
add0 112
law 7335
refl 7333
law 7337
subst 7334 7332 112 7336 7338
addS 112 0
law 7340
subst 7331 7333 356 7339 7341
refl 7328
law 7343
subst 7330 7328 356 7342 7344
subst 7327 7328 7120 7329 7345
refl 7324
law 7347
subst 7326 356 7120 7346 7348
* 1 618
= 6968 7350
= 6967 1
+ 64 6956
+ 7353 17
+ 6977 6980
+ 7355 1
+ 6977 7009
= 7356 7357
spec 7111 6956 7112
spec 7358 17 7359
= 6967 3990
= 6966 1
* 1 7019
* 5 25
+ 6977 59
= 7364 7365
spec 73 5 6368
spec 7366 6955 7367
= 6966 59
= 6949 1
= 6949 42
= 6824 1417
spec 66 112 1057
spec 7372 17 7373
refl 502
law 7375
subst 7371 406 6955 7374 7376
subst 7370 7028 7019 7037 7377
refl 505
law 7379
subst 7369 502 7019 7378 7380
subst 7362 7363 7353 7368 7381
refl 506
law 7383
subst 7361 505 7353 7382 7384
subst 7352 7354 7119 7360 7385
refl 507
law 7387
subst 7351 506 7119 7386 7388
subst 7117 7324 7121 7349 7389
subst 7117 7121 6975 7323 7390
refl 508
law 7392
subst 7116 507 6975 7391 7393
subst 6971 6976 6965 7115 7394
subst 6970 508 6965 7395 7393
+ 6959 7019
+ 6956 7397
+ 6954 7398
+ 64 7399
+ 17 7400
+ 17 6979
+ 6983 7402
+ 6980 7403
+ 6978 7404
+ 6977 7405
+ 112 7406
= 7407 1
+ 17 7399
+ 64 7409
+ 112 7405
+ 6977 7411
= 7412 6995
= 7411 1
+ 17 7398
+ 6954 7415
+ 112 7404
+ 6978 7417
= 7418 7002
= 7417 1
+ 17 7397
+ 6956 7421
+ 112 7403
+ 6980 7423
= 7424 7009
= 7423 1
+ 6959 7020
+ 112 7402
+ 6983 7428
= 7429 7016
refl 7427
law 7431
subst 7430 7020 6961 7027 7432
+ 112 7016
+ 6983 113
= 7434 7435
spec 7024 6959 7025
spec 7436 7019 7437
subst 7426 7427 6962 7433 7438
refl 7422
law 7440
subst 7425 7421 6962 7439 7441
+ 112 7009
+ 6980 113
= 7443 7444
spec 7024 6956 7025
spec 7445 7397 7446
subst 7420 7422 6963 7442 7447
refl 7416
law 7449
subst 7419 7415 6963 7448 7450
+ 112 7002
+ 6978 113
= 7452 7453
spec 7024 6954 7025
spec 7454 7398 7455
subst 7414 7416 6964 7451 7456
refl 7410
law 7458
subst 7413 7409 6964 7457 7459
+ 112 6995
+ 6977 113
= 7461 7462
spec 7024 64 7025
spec 7463 7399 7464
subst 7408 7410 6965 7460 7465
= 6951 113
= 6950 1
+ 1 1015
+ 51 7469
* 7470 7019
* 5 127
+ 5 7472
+ 51 7473
* 7474 7402
= 7475 1
+ 6954 7145
+ 64 7477
+ 7019 7478
+ 6978 7147
+ 6977 7480
+ 7402 7481
= 7482 1
+ 6959 6955
+ 6956 7484
+ 6954 7485
+ 64 7486
+ 5 7487
+ 6983 6979
+ 6980 7489
+ 6978 7490
+ 6977 7491
+ 17 7492
= 7493 1
+ 5 7486
+ 64 7495
+ 17 7491
+ 6977 7497
= 7498 6995
= 7497 1
+ 5 7485
+ 6954 7501
+ 17 7490
+ 6978 7503
= 7504 7002
= 7503 1
+ 5 7484
+ 6956 7507
+ 17 7489
+ 6980 7509
= 7510 7009
+ 17 7016
+ 6983 25
= 7512 7513
spec 6572 6959 6573
spec 7514 6955 7515
refl 7508
law 7517
subst 7511 7507 7397 7516 7518
+ 17 7009
+ 6980 25
= 7520 7521
spec 6572 6956 6573
spec 7522 7484 7523
subst 7506 7508 7398 7519 7524
refl 7502
law 7526
subst 7505 7501 7398 7525 7527
+ 17 7002
+ 6978 25
= 7529 7530
spec 6572 6954 6573
spec 7531 7485 7532
subst 7500 7502 7399 7528 7533
refl 7496
law 7535
subst 7499 7495 7399 7534 7536
+ 17 6995
+ 6977 25
= 7538 7539
spec 6572 64 6573
spec 7540 7486 7541
subst 7494 7496 7400 7537 7542
+ 6955 7478
+ 5 7544
+ 6979 7481
+ 17 7546
= 7547 25
= 7546 1
+ 6955 7477
+ 64 7550
+ 6979 7480
+ 6977 7552
= 7553 6995
= 7552 1
+ 6955 7145
+ 6954 7556
+ 6979 7147
+ 6978 7558
= 7559 7002
= 7558 1
+ 6955 6959
+ 6956 7562
+ 6979 6983
+ 6980 7564
= 7565 7009
spec 7035 6959 7036
refl 7563
law 7568
subst 7566 7562 7484 7567 7569
+ 6979 7009
+ 6980 7033
= 7571 7572
+ 6146 8
+ 6146 1
+ 5 7575
= 7574 7576
all 7577
spec 34 6955 1057
spec 7578 6956 7579
spec 7573 6959 7580
subst 7561 7563 7485 7570 7581
refl 7557
law 7583
subst 7560 7556 7485 7582 7584
+ 6979 7002
+ 6978 7033
= 7586 7587
spec 7578 6954 7579
spec 7588 7145 7589
subst 7555 7557 7486 7585 7590
refl 7551
law 7592
subst 7554 7550 7486 7591 7593
+ 6979 6995
+ 6977 7033
= 7595 7596
spec 7578 64 7579
spec 7597 7477 7598
subst 7549 7551 7487 7594 7599
refl 7545
law 7601
subst 7548 7544 7487 7600 7602
+ 7402 1
+ 17 7033
= 7604 7605
spec 6220 6955 6221
spec 7606 7478 7607
subst 7483 7545 7488 7603 7608
subst 7483 7488 7400 7543 7609
* 51 7019
* 7469 7019
+ 7611 7612
* 51 7402
* 7473 7402
+ 7614 7615
= 7616 1
+ 7019 7612
+ 7402 7615
= 7619 7604
= 7615 1
+ 6954 6959
+ 7353 7622
+ 6978 6983
+ 7355 7624
= 7625 1
+ 6956 7622
+ 64 7627
+ 6980 7624
+ 6977 7629
= 7630 6995
+ 6980 7002
+ 6978 7009
= 7632 7633
+ 7076 1
+ 5 7635
= 7079 7636
all 7637
spec 34 6956 1057
spec 7638 6954 7639
spec 7634 6959 7640
refl 7628
law 7642
subst 7631 7627 7477 7641 7643
spec 7358 7622 7359
subst 7626 7628 7478 7644 7645
* 1015 7019
+ 7363 7647
* 5 7402
* 7472 7402
+ 7649 7650
= 7651 1
+ 7353 7647
+ 7355 7650
= 7654 7356
= 7650 1
* 1015 5
* 1015 6955
+ 7657 7658
* 7472 17
* 7472 6979
+ 7660 7661
= 7662 1
+ 6954 7658
+ 6978 7661
= 7665 7002
= 7661 1
* 112 6955
* 1 7668
* 127 6979
* 5 7670
= 7671 59
= 7670 1
* 406 112
* 6948 127
= 7675 1417
refl 7674
law 7677
subst 7676 406 6955 7374 7678
= 1 7675
* 6948 1
* 127 311
= 7681 7682
all 6838
spec 86 112 1057
spec 7684 17 7685
spec 7683 112 7686
subst 7680 7674 7668 7687 7678
subst 7673 7674 7201 7679 7688
subst 7673 7201 6958 7215 7689
refl 7669
law 7691
subst 7672 7668 6958 7690 7692
* 7472 1
* 5 6824
= 7694 7695
spec 85 112 6821
spec 7696 6955 7697
subst 7667 7669 6959 7693 7698
refl 7664
law 7700
subst 7666 7658 6959 7699 7701
+ 1 7661
= 7662 7703
= 7660 1
* 1 148
* 5 146
= 7707 59
spec 7372 5 7373
refl 7706
law 7710
subst 7708 148 6953 7709 7711
spec 7696 5 7697
subst 7705 7706 6954 7712 7713
refl 7659
law 7715
subst 7704 7657 6954 7714 7716
subst 7663 7664 7622 7702 7717
* 7472 25
+ 7660 7694
= 7719 7720
* 17 252
* 7722 8
* 7722 5
* 7722 1
+ 7724 7725
= 7723 7726
all 7727
spec 74 1015 1057
spec 7728 5 7729
spec 7721 6955 7730
subst 7656 7659 7622 7718 7731
refl 7653
law 7733
subst 7655 7647 7622 7732 7734
+ 1 7650
= 7651 7736
refl 7648
law 7738
subst 7737 7363 7353 7368 7739
subst 7652 7653 7623 7735 7740
* 7473 1
+ 59 7694
= 7742 7743
spec 79 1015 6394
spec 7744 7019 7745
subst 7621 7648 7623 7741 7746
subst 7621 7623 7478 7646 7747
refl 7618
law 7749
subst 7620 7612 7478 7748 7750
+ 1 7615
= 7616 7752
= 7614 1
* 51 6955
+ 218 7755
* 51 6979
+ 1910 7757
= 7758 1
+ 5 7755
+ 17 7757
= 7761 25
spec 56 6955 1057
refl 7760
law 7764
subst 7762 7755 6955 7763 7765
+ 1 7757
= 7758 7767
spec 56 5 1057
refl 7756
law 7770
subst 7768 218 5 7769 7771
subst 7759 7760 7019 7766 7772
* 51 25
+ 1910 55
= 7774 7775
* 51 8
+ 218 55
= 7777 7778
all 7779
spec 74 51 1057
spec 7780 5 7781
spec 7776 6955 7782
subst 7754 7756 7019 7773 7783
refl 7613
law 7785
subst 7753 7611 7019 7784 7786
subst 7617 7618 7479 7751 7787
* 7474 1
+ 55 7742
= 7789 7790
spec 6486 7469 6487
spec 7791 7019 7792
subst 7476 7613 7479 7788 7793
subst 7476 7479 7400 7610 7794
* 7470 502
* 7474 6949
= 7797 7789
refl 7796
law 7799
subst 7798 502 7019 7378 7800
* 1 6949
= 6950 7802
= 723 1
+ 7469 51
+ 7473 51
= 7806 1
+ 51 1015
+ 1 7808
+ 5 289
+ 51 8
= 7810 7811
spec 34 1 1057
spec 33 51 7813
spec 7812 1015 7814
+ 1015 51
+ 1 7816
+ 7472 51
+ 5 7818
= 7819 8
+ 7472 1
+ 1 7472
= 7821 7822
spec 15 1015 1057
spec 7823 51 7824
refl 7817
law 7826
subst 7820 7816 7808 7825 7827
+ 7473 1
+ 5 7821
= 7829 7830
spec 22 1015 6263
spec 7831 51 7832
subst 7807 7817 7809 7828 7833
subst 7807 7809 7470 7815 7834
s 7469
= 1 7806
+ 7469 0
s 7838
+ 7473 0
s 7840
= 7841 193
add0 7469
law 7843
refl 7839
law 7845
subst 7842 7838 7469 7844 7846
addS 7469 0
law 7848
subst 7807 7839 7836 7847 7849
refl 7805
law 7851
subst 7837 7805 7836 7850 7852
= 723 193
= 625 1
* 7120 1
* 6463 5
= 7857 1
+ 55 311
+ 218 7176
= 7860 1
+ 1 311
+ 5 7176
= 7863 8
spec 7372 1 7373
refl 7862
law 7866
subst 7864 311 1015 7865 7867
+ 1 7176
= 7860 7869
refl 7859
law 7871
subst 7870 55 1 6883 7872
subst 7861 7862 7469 7868 7873
* 6463 1
+ 55 6824
= 7875 7876
spec 6486 112 6487
spec 7877 1 7878
subst 7858 7859 7469 7874 7879
= 625 64
refl 361
law 7882
subst 7881 356 7120 7346 7883
subst 7855 7856 7469 7880 7884
refl 501
law 7886
subst 7854 361 7469 7885 7887
subst 7804 7836 7805 7853 7888
subst 7804 7805 7470 7835 7889
refl 503
law 7891
subst 7803 501 7470 7890 7892
subst 7468 7796 7471 7801 7893
subst 7468 7471 7400 7795 7894
refl 504
law 7896
subst 7467 503 7400 7895 7897
subst 6952 7401 6965 7466 7898
subst 6952 6965 508 7396 7899
gen 7900
gen 7901
gen 7902
gen 7903
mp 513 6947 7904
intro 7905
imp 480 5666
all 7907
imp 7908 89
all 7909
imp 7910 89
imp 204 7911
all 7912
spec 7912 1 1057
spec 92 1 1057
mp 92 7914 7915
intro 7916
imp 360 5666
all 7918
imp 7919 89
all 7920
imp 7921 89
imp 436 7922
imp 7912 7923
all 7924
= 7 0
imp 7926 89
all 7927
imp 7928 89
imp 7929 491
all 7930
imp 7931 89
all 7932
imp 7933 89
imp 97 7934
ind 7912
* 6 112
s 7937
* 7938 1
* 238 0
s 7940
= 7939 7941
imp 7942 89
all 7943
imp 7944 89
imp 7929 7945
all 7946
spec 7932 0 1057
spec 181 1 1057
imp 97 186
imp 236 7950
= 722 17
imp 7952 89
all 7953
imp 7954 89
imp 108 2023
imp 7955 7956
all 7957
spec 125 193 1057
spec 7958 0 7959
spec 7951 1 7960
mp 7929 7961 1057
spec 97 1 1057
mp 97 7962 7963
mp 180 7949 7964
intro 7965
dne 7966
intro 7967
gen 7968
mp 7947 7948 7969
intro 7970
intro 7971
mp 7935 7936 7972
spec 4855 5 4856
mp 102 7974 4858
mp 436 7975 1057
mp 204 1057 7976
= 7 618
imp 7978 89
all 7979
imp 7980 89
* 4332 17
s 7982
= 5676 7983
imp 7984 89
all 7985
imp 7986 89
imp 7981 7987
all 7988
imp 7989 89
all 7990
imp 7991 89
* 441 5
= 7993 5888
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
= 113 112
imp 8000 89
all 8001
imp 8002 89
* 571 5
= 8004 5899
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 5657 8011
imp 5827 8012
imp 4330 8013
imp 4323 8014
imp 3874 4380
imp 302 8016
all 8017
* 742 5
s 5924
= 8019 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 436 8027
imp 4461 8028
imp 8018 8029
imp 4376 8030
all 8031
= 289 576
imp 8033 89
all 8034
imp 8035 89
= 59 747
imp 8037 89
all 8038
imp 8039 89
imp 421 8040
imp 302 8041
all 8042
* 775 5
* 3576 1
s 8045
= 8044 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 436 8053
imp 432 8054
imp 8043 8055
imp 8036 8056
all 8057
all 8058
spec 457 112 1057
spec 8059 17 8060
spec 8032 17 8061
spec 8015 5 8062
mp 417 8063 1057
mp 428 8064 1057
spec 92 17 1057
mp 8003 8065 8066
mp 797 8067 1057
= 7 620
imp 8069 89
all 8070
imp 8071 89
* 6029 17
s 8073
= 6061 8074
imp 8075 89
all 8076
imp 8077 89
imp 8072 8078
all 8079
imp 8080 89
all 8081
imp 8082 89
= 7 846
imp 8084 89
all 8085
imp 8086 89
* 4605 1
* 4636 17
s 8089
= 8088 8090
imp 8091 89
all 8092
imp 8093 89
imp 8087 8094
all 8095
imp 8096 89
all 8097
imp 8098 89
* 127 8074
+ 8100 17
* 6029 8101
s 8102
= 6061 8103
imp 8104 89
all 8105
imp 8106 89
imp 8072 8107
all 8108
* 17 5888
+ 8110 1
spec 8097 8111 1057
* 775 1
= 8113 5
imp 8114 89
all 8115
imp 8116 89
s 6138
* 5725 8118
* 112 8118
+ 8120 5
* 4332 8121
s 8122
= 1 8103
* 6029 1
s 8125
* 127 8126
+ 8127 1
* 6029 8128
s 8129
* 6031 8126
= 8130 8131
* 4636 1
s 8133
* 5 8134
+ 8135 1
* 4636 8136
s 8137
* 4636 5
s 8139
* 8140 8134
= 8138 8141
all 8142
spec 468 4332 1057
spec 8143 112 8144
spec 8132 5 8145
refl 8123
law 8147
subst 8124 8123 8119 8146 8148
= 1 127
imp 8150 89
* 6031 8074
= 6061 8152
imp 8153 89
all 8154
imp 8155 89
* 4636 252
s 8157
= 8113 8158
imp 8159 89
all 8160
imp 8161 89
* 8158 5
= 8113 8163
imp 8164 89
all 8165
imp 8166 89
imp 8162 8167
= 5981 17
imp 8169 89
all 8170
imp 8171 89
= 5981 69
imp 8173 89
all 8174
imp 8175 89
imp 8172 8176
all 8177
* 193 569
s 8179
spec 322 8180 1057
spec 8178 5725 8181
spec 8168 8118 8182
= 7 252
imp 8184 89
all 8185
imp 8186 89
= 8088 8158
imp 8188 89
all 8189
imp 8190 89
imp 6058 8191
spec 8192 1 1057
spec 209 127 5609
spec 325 1 1057
spec 324 127 8195
mp 8072 8196 1057
mp 3728 8194 8197
mp 8151 8198 1057
mp 8187 8193 8199
mp 6065 8183 8200
mp 8156 1057 8201
intro 8202
* 4636 112
s 8204
* 8158 8205
= 8088 8206
imp 8207 89
all 8208
imp 8209 89
subst 1387 1 127 1057 1407
* 846 747
s 8212
* 8213 1
= 8214 5
imp 8215 89
all 8216
imp 8217 89
* 8118 5725
= 1 8152
* 6031 1
* 1 6031
= 8221 8222
spec 66 5725 1057
spec 8223 8118 8224
refl 8119
law 8226
subst 8220 8119 8219 8225 8227
* 3546 1
= 8229 8074
imp 8230 89
all 8231
imp 8232 89
= 8214 8205
imp 8234 89
all 8235
imp 8236 89
* 8205 5
= 8214 8238
imp 8239 89
all 8240
imp 8241 89
imp 8237 8242
* 1164 780
s 8244
* 8245 1
= 8246 17
imp 8247 89
all 8248
imp 8249 89
= 8246 69
imp 8251 89
all 8252
imp 8253 89
imp 8250 8254
all 8255
spec 322 3517 1057
spec 8256 8118 8257
spec 8243 5725 8258
* 3517 17
= 8260 8118
spec 8231 17 1057
mp 8261 8262 1057
intro 8263
mp 8233 8259 8264
subst 8218 8219 8119 8228 8265
subst 8210 127 1 8211 8266
mp 8156 1057 8267
intro 8268
mp 8151 8203 8269
intro 8270
dne 8271
subst 8117 8119 8123 8149 8272
intro 8273
gen 8274
mp 8109 8112 8275
intro 8276
mp 8099 1057 8277
intro 8278
gen 8279
mp 7996 1057 8280
intro 8281
dne 8282
mp 8083 1057 8283
intro 8284
gen 8285
mp 7999 8068 8286
intro 8287
dne 8288
mp 7992 1057 8289
intro 8290
gen 8291
mp 7910 7977 8292
intro 8293
dne 8294
intro 8295
intro 8296
gen 8297
mp 7925 7973 8298
mp 7913 7917 8299
intro 8300
intro 8301
gen 8302
gen 8303
mp 500 7906 8304
intro 8305
s 148
* 17 8307
+ 8308 5
* 112 8309
s 8310
= 8311 1
* 17 17
* 5 8313
* 1 8314
+ 2444 6977
+ 8315 8316
+ 51 8317
s 406
* 8319 8307
= 1 8320
= 8320 1
+ 51 6977
+ 51 2444
* 8323 8324
+ 51 6955
+ 51 6953
* 8326 8327
= 8328 1
+ 8315 6977
+ 8324 8330
* 5 6958
+ 8332 6955
+ 8327 8333
= 8334 1
+ 2444 8330
+ 51 8336
+ 6953 8333
+ 51 8338
= 8339 289
+ 8332 1
+ 6953 8341
+ 6953 1
+ 8332 8343
= 8342 8344
+ 2630 8
+ 2630 1
+ 5 8347
= 8346 8348
all 8349
spec 34 2444 1057
spec 8350 8315 8351
spec 8345 6977 8352
refl 8337
law 8354
subst 8340 8336 8317 8353 8355
+ 8327 1
+ 51 8343
= 8357 8358
+ 6482 1
= 8360 7811
all 8361
spec 23 51 1057
spec 8362 2444 8363
spec 8359 8330 8364
subst 8335 8337 8318 8356 8365
* 51 8324
* 6977 8324
+ 8367 8368
* 51 8327
* 6955 8327
+ 8370 8371
= 8372 1
+ 8324 8368
+ 8327 8371
= 8375 8357
= 8371 1
+ 6977 8315
+ 6955 1
+ 1 6955
= 8379 8380
spec 15 6977 1057
spec 8381 8315 8382
* 6977 2444
+ 7273 8384
* 6955 51
* 6955 6953
+ 8386 8387
= 8388 1
+ 6977 8384
+ 6955 8387
= 8391 8379
= 8387 1
* 1 8313
* 5 8394
* 5 6957
* 17 8396
= 8397 1
* 64 8313
spec 7282 8313 7283
* 59 8313
* 69 6957
* 1 6957
= 8402 8403
= 70 2444
spec 66 5 1057
spec 8405 1 8406
refl 8401
law 8408
subst 8404 59 64 8407 8409
= 1 8402
* 148 1
* 112 59
= 8412 8413
all 8414
spec 86 5 1057
spec 8415 1 8416
spec 84 8313 8417
subst 8411 8401 8395 8418 8409
subst 8398 8401 8399 8410 8419
subst 8398 8399 8315 8400 8420
* 17 2444
* 5 8422
* 112 6953
* 17 8424
= 8425 70
= 8424 1
* 2444 17
* 6953 1
* 5 311
= 8429 8430
spec 85 17 6821
spec 8431 17 8432
* 70 17
* 148 112
= 8435 1015
= 311 1015
spec 66 17 1057
spec 8437 1 8438
refl 8434
law 8440
subst 8436 70 2444 8439 8441
= 1 8435
spec 7212 1 7213
spec 8414 17 8444
subst 8443 8434 8422 8445 8441
subst 8427 8434 8428 8442 8446
subst 8427 8428 8394 8433 8447
refl 8423
law 8449
subst 8426 8422 8394 8448 8450
* 17 311
= 7300 8452
spec 8415 17 8416
spec 8453 2444 8454
subst 8393 8423 8395 8451 8455
subst 8393 8395 8315 8421 8456
refl 8390
law 8458
subst 8392 8384 8315 8457 8459
+ 1 8387
= 8388 8461
spec 53 6977 1057
refl 8385
law 8464
subst 8462 7273 6977 8463 8465
subst 8389 8390 8378 8460 8466
* 6955 289
+ 8386 7300
= 8468 8469
* 6979 8
* 6979 5
+ 8472 7206
= 8471 8473
all 8474
spec 74 6977 1057
spec 8475 51 8476
spec 8470 2444 8477
subst 8377 8385 8378 8467 8478
subst 8377 8378 8330 8383 8479
refl 8374
law 8481
subst 8376 8368 8330 8480 8482
+ 1 8371
= 8372 8484
= 8370 1
* 51 51
* 51 2444
+ 8487 8488
* 51 6953
+ 8487 8490
= 8491 1
+ 51 8488
+ 51 8490
= 8494 289
spec 56 2444 1057
refl 8493
law 8497
subst 8495 8488 2444 8496 8498
+ 1 8490
= 8491 8500
spec 56 51 1057
refl 8489
law 8503
subst 8501 8487 51 8502 8504
subst 8492 8493 8324 8499 8505
* 51 289
+ 8487 55
= 8507 8508
spec 7780 51 7781
spec 8509 2444 8510
subst 8486 8489 8324 8506 8511
refl 8369
law 8513
subst 8485 8367 8324 8512 8514
subst 8373 8374 8331 8483 8515
* 8326 1
+ 55 7300
= 8517 8518
spec 6486 6977 6487
spec 8519 8324 8520
subst 8329 8369 8331 8516 8521
subst 8329 8331 8318 8366 8522
* 8323 459
* 8326 8307
= 8525 8517
= 8307 1
+ 2444 51
+ 1 6953
= 8343 8529
spec 15 2444 1057
spec 8530 51 8531
s 2444
+ 6953 51
= 1 8534
= 8534 1
+ 2444 0
s 8537
+ 6953 0
s 8539
= 8540 193
add0 2444
law 8542
refl 8538
law 8544
subst 8541 8537 2444 8543 8545
addS 2444 0
law 8547
subst 8536 8538 8533 8546 8548
refl 8528
law 8550
subst 8535 8528 8533 8549 8551
= 8307 193
refl 459
law 8554
subst 8553 70 2444 8439 8555
subst 8527 8533 8528 8552 8556
subst 8527 8528 8324 8532 8557
refl 8524
law 8559
subst 8526 459 8324 8558 8560
* 1 8307
= 8320 8562
= 8319 1
+ 6977 51
spec 8381 51 8382
s 6977
+ 6955 51
= 1 8568
= 8568 1
+ 6977 0
s 8571
+ 6955 0
s 8573
= 8574 193
add0 6977
law 8576
refl 8572
law 8578
subst 8575 8571 6977 8577 8579
addS 6977 0
law 8581
subst 8570 8572 8567 8580 8582
refl 8565
law 8584
subst 8569 8565 8567 8583 8585
= 8319 193
spec 8437 5 8438
refl 464
law 8589
subst 8587 69 6977 8588 8590
subst 8564 8567 8565 8586 8591
subst 8564 8565 8323 8566 8592
refl 465
law 8594
subst 8563 464 8323 8593 8595
subst 8322 8524 8325 8561 8596
subst 8322 8325 8318 8523 8597
subst 8321 465 8318 8598 8595
+ 8317 51
+ 6953 6955
+ 8332 8601
+ 8602 51
= 8603 1
+ 51 8316
+ 8315 8605
+ 8332 289
+ 51 8341
= 8607 8608
* 17 6982
+ 8610 8
+ 8610 1
+ 5 8612
= 8611 8613
all 8614
spec 34 8315 1057
spec 8615 51 8616
spec 8609 8316 8617
+ 8316 51
+ 8315 8619
+ 8601 51
+ 8332 8621
= 8622 8341
= 8621 1
+ 2444 8323
+ 6953 289
= 8626 8358
spec 8350 51 8351
spec 8627 6977 8628
+ 2444 8565
+ 6953 8568
= 8631 8343
refl 8630
law 8633
subst 8632 8565 8323 8566 8634
+ 8601 1
+ 6953 8379
= 8636 8637
+ 2630 5
+ 8639 1
= 8640 8346
all 8641
spec 23 2444 1057
spec 8642 6977 8643
spec 8638 51 8644
subst 8624 8630 8625 8635 8645
subst 8624 8625 8605 8629 8646
refl 8620
law 8648
subst 8623 8619 8605 8647 8649
+ 8602 1
+ 8332 8636
= 8651 8652
+ 8610 5
+ 8654 1
= 8655 8611
all 8656
spec 23 8315 1057
spec 8657 8316 8658
spec 8653 51 8659
subst 8604 8620 8606 8650 8660
subst 8604 8606 8318 8618 8661
s 8317
= 1 8603
+ 8317 0
s 8665
+ 8602 0
s 8667
= 8668 193
add0 8317
law 8670
refl 8666
law 8672
subst 8669 8665 8317 8671 8673
addS 8317 0
law 8675
subst 8604 8666 8663 8674 8676
refl 8600
law 8678
subst 8664 8600 8663 8677 8679
= 8311 193
= 8310 1
* 1 6977
+ 8683 5
+ 1 8684
* 17 8685
* 5 6955
+ 8687 17
+ 5 8688
* 112 8689
= 8690 1
* 17 8684
+ 70 8692
* 112 8688
+ 148 8694
= 8695 1
+ 2444 8692
+ 6953 8694
= 8698 8343
= 8694 1
* 17 8683
+ 8701 69
* 112 8687
+ 8703 406
= 8704 1
+ 8315 69
+ 8332 406
= 8707 8341
refl 8706
law 8709
subst 8708 69 6977 8588 8710
+ 1 406
= 8704 8712
= 8703 1
* 17 6977
* 1 8715
* 5 7668
= 8717 59
= 7668 1
* 6977 17
spec 8453 17 8454
* 69 17
= 7674 1015
refl 8722
law 8724
subst 8723 69 6977 8588 8725
= 1 7674
* 406 1
* 112 70
= 8728 8729
spec 7212 5 7213
spec 8730 17 8731
subst 8727 8722 8715 8732 8725
subst 8719 8722 8720 8726 8733
subst 8719 8720 8314 8721 8734
refl 8716
law 8736
subst 8718 8715 8314 8735 8737
* 2444 6977
spec 8431 6977 8432
* 70 6977
* 148 6955
= 8742 6956
refl 8741
law 8744
subst 8743 70 2444 8439 8745
= 1 8742
spec 8414 6977 8444
subst 8747 8741 8701 8748 8745
subst 8714 8741 8739 8746 8749
subst 8714 8739 8716 8740 8750
subst 8714 8716 8315 8738 8751
refl 8702
law 8753
subst 8713 8701 8315 8752 8754
subst 8705 8706 8330 8711 8755
+ 8687 1
* 112 8757
+ 8703 311
= 8758 8759
spec 7179 8683 7180
spec 8760 5 8761
subst 8700 8702 8330 8756 8762
refl 8697
law 8764
subst 8699 8692 8330 8763 8765
+ 1 8694
= 8695 8767
refl 8693
law 8769
subst 8768 70 2444 8439 8770
subst 8696 8697 8336 8766 8771
spec 7179 1 7180
spec 6330 8684 8773
subst 8691 8693 8336 8772 8774
subst 8691 8336 8317 8353 8775
= 8310 311
= 8309 1
+ 8684 1
+ 8688 5
= 8780 1
+ 8683 13
+ 8687 8
+ 5 8757
= 8783 8784
* 17 6979
+ 8786 8
+ 8786 1
+ 5 8788
= 8787 8789
all 8790
spec 34 8683 1057
spec 8791 1 8792
spec 8785 5 8793
+ 8683 8
+ 8687 18
= 8796 8757
refl 8795
law 8798
subst 8797 8 13 6530 8799
+ 8688 1
+ 8687 25
= 8801 8802
+ 8786 5
+ 8804 1
= 8805 8787
all 8806
spec 23 8683 1057
spec 8807 5 8808
spec 8803 1 8809
subst 8781 8795 8782 8800 8810
subst 8781 8782 8685 8794 8811
= 8309 13
= 8308 1
* 5 8324
* 17 8327
= 8816 1
+ 5 8683
spec 5635 8683 5636
* 5 2444
+ 6314 8820
* 17 6953
+ 6317 8822
= 8823 1
+ 5 8820
+ 17 8822
= 8826 25
= 8822 1
* 64 17
spec 7282 17 7283
* 59 17
* 69 112
= 8832 1015
refl 8831
law 8834
subst 8833 59 64 8407 8835
= 1 8832
spec 84 17 8417
subst 8837 8831 8820 8838 8835
subst 8828 8831 8829 8836 8839
subst 8828 8829 8683 8830 8840
refl 8825
law 8842
subst 8827 8820 8683 8841 8843
+ 1 8822
= 8823 8845
refl 8821
law 8847
subst 8846 6314 5 6340 8848
subst 8824 8825 8818 8844 8849
spec 6347 2444 6348
subst 8817 8821 8818 8850 8851
subst 8817 8818 8684 8819 8852
= 8308 70
refl 460
law 8855
subst 8854 459 8324 8558 8856
subst 8814 8815 8684 8853 8857
refl 461
law 8859
subst 8813 460 8684 8858 8860
subst 8778 8779 8685 8812 8861
refl 462
law 8863
subst 8777 461 8685 8862 8864
subst 8682 8686 8317 8776 8865
refl 463
law 8867
subst 8681 462 8317 8866 8868
subst 8312 8663 8600 8680 8869
subst 8312 8600 8318 8662 8870
subst 8312 8318 465 8599 8871
gen 8872
gen 8873
gen 8874
mp 469 8306 8875
intro 8876
* 2881 5
* 3517 1
s 8879
= 8878 8880
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
= 58 252
imp 8888 89
all 8889
spec 4329 193 1057
spec 293 1 1057
mp 293 8891 8892
= 113 127
imp 8894 89
all 8895
imp 8896 89
imp 692 186
imp 4176 8898
spec 7958 17 7959
spec 8899 112 8900
+ 193 5
= 8902 17
spec 478 5 1057
+ 6 17
= 8905 1
+ 51 13
+ 168 5
= 1 8908
= 8908 1
+ 51 17
+ 8911 5
= 8912 1
+ 51 18
= 8914 289
refl 7811
law 8916
subst 8915 8 13 6530 8917
+ 8911 1
+ 51 25
= 8919 8920
spec 8362 5 8363
spec 8921 1 8922
subst 8913 7811 8907 8918 8923
= 8908 13
= 168 1
+ 5 51
spec 5635 51 5636
+ 17 51
= 1 8929
= 8929 1
+ 5 0
s 8932
+ 17 0
s 8934
= 8935 193
add0 5
law 8937
refl 8933
law 8939
subst 8936 8932 5 8938 8940
addS 5 0
law 8942
subst 8931 8933 6 8941 8943
refl 8927
law 8945
subst 8930 8927 6 8944 8946
subst 8926 8927 6482 8928 8947
refl 7
law 8949
subst 8925 6 6482 8948 8950
subst 8910 8360 8907 8924 8951
subst 8909 7 8907 8952 8950
+ 289 5
spec 8362 1 8363
spec 8361 5 8955
= 8905 42
= 6 1
+ 1 51
spec 15 1 1057
spec 14 51 8960
= 1 8927
= 8927 1
+ 1 0
s 8964
= 8933 193
add0 1
law 8967
refl 8965
law 8969
subst 8966 8964 1 8968 8970
addS 1 0
law 8972
subst 8963 8965 193 8971 8973
refl 8959
law 8975
subst 8962 8959 193 8974 8976
subst 8958 8959 289 8961 8977
refl 8902
law 8979
subst 8957 193 289 8978 8980
subst 8906 8954 8907 8956 8981
subst 8906 8907 7 8953 8982
subst 8906 7 17 1057 8983
mp 8903 8904 8984
intro 8985
mp 480 8901 8986
mp 8897 8987 1057
mp 5657 8893 8988
* 4483 5
s 8229
= 8990 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
* 2881 1
* 2880 2880
* 2880 9000
s 9001
= 8999 9002
imp 9003 89
all 9004
= 289 2880
imp 9006 89
all 9007
imp 9008 89
spec 404 437 1057
= 289 625
imp 9011 89
all 9012
imp 9013 89
imp 302 9014
imp 5835 9015
spec 309 168 1057
spec 9016 252 9017
mp 5831 9018 5866
mp 4376 9019 1057
mp 9009 9010 9020
* 620 747
s 9022
* 9023 5
s 8214
= 9024 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
* 618 17
* 618 4482
* 9033 9034
+ 9035 5
* 4483 9036
= 9037 8991
imp 9038 89
all 9039
imp 9040 89
* 356 5
* 356 2880
* 9042 9043
+ 9044 1
spec 9030 9045 1057
* 2881 9045
* 3517 9044
s 9048
= 9047 9049
spec 9039 9044 1057
= 9037 1
* 2881 9044
+ 9053 8999
* 4483 9035
+ 9055 8990
= 9056 1
+ 9053 9002
* 4482 4482
* 4482 9059
s 9060
+ 9055 9061
= 9062 1
* 570 9044
s 9064
+ 9053 9065
* 3455 9035
s 9067
+ 9055 9068
= 9069 1
+ 2881 570
* 9071 9044
s 9072
+ 4483 3455
* 9074 9035
s 9075
* 1 9035
s 9077
= 9076 9078
= 1 3546
= 3546 1
+ 356 168
* 9082 569
s 9083
+ 618 356
* 9085 576
s 9086
= 9087 1
+ 2880 570
s 9089
= 1 9074
+ 4483 1
+ 4482 1
s 9093
= 9092 9094
spec 11 2880 1057
spec 9095 570 9096
refl 9071
law 9098
subst 9091 9071 9090 9097 9099
= 9087 193
* 9085 1
+ 628 361
= 9102 9103
+ 620 5
* 9105 1
+ 5085 59
= 9106 9107
all 9108
spec 80 356 1057
spec 9109 168 9110
spec 9104 569 9111
refl 9084
law 9113
subst 9101 9083 9089 9112 9114
subst 9088 9090 9071 9100 9115
s 1648
= 3546 9117
+ 356 17
s 9119
= 1 9085
addS 356 17
law 9122
refl 9082
law 9124
subst 9121 9082 9120 9123 9125
= 620 193
+ 618 112
= 1 9128
refl 9119
law 9130
subst 9129 9119 127 1057 9131
refl 618
law 9133
subst 9127 127 9119 9132 9134
subst 6493 9120 9082 9126 9135
refl 3517
law 9137
subst 9118 618 9082 9136 9138
subst 9081 9084 9071 9116 9139
subst 9080 3517 9071 9140 9138
refl 9073
law 9142
subst 9079 9071 3517 9141 9143
+ 9053 9064
s 9145
+ 9055 9067
s 9147
= 9148 193
= 1 9075
* 9074 1
* 4483 1
* 3455 1
+ 9152 9153
= 9151 9154
+ 9023 5
* 9156 1
* 9023 1
+ 9158 59
= 9157 9159
all 9160
spec 80 2881 1057
spec 9161 570 9162
spec 9155 9044 9163
refl 9072
law 9165
subst 9150 9072 9145 9164 9166
refl 9146
law 9168
subst 9149 9145 9072 9167 9169
addS 9053 9064
law 9171
subst 9070 9146 9073 9170 9172
subst 9070 9073 9049 9144 9173
+ 9055 193
= 9062 9175
= 1 9067
= 9067 1
* 168 9042
* 569 9043
* 9179 9180
* 576 9034
* 1 9182
= 9183 9060
* 356 9033
= 1 9185
= 9185 1
* 168 5
* 356 9188
* 356 17
* 618 9190
= 9191 628
refl 9189
law 9193
subst 9192 9188 569 1057 9194
+ 8687 6953
+ 6977 9196
+ 5 9197
= 1 9191
= 9191 1
+ 5 6977
* 7120 9201
* 6463 6960
= 9203 1
+ 9201 9196
+ 6960 1
+ 17 8379
= 9206 9207
spec 6220 6977 6221
spec 9208 9196 9209
* 51 9201
* 112 9201
+ 9211 9212
* 51 6960
* 127 6960
+ 9214 9215
= 9216 1
+ 9201 9212
+ 6960 9215
= 9219 9206
= 9215 1
+ 6953 8687
+ 1 2630
= 8347 9223
spec 15 6953 1057
spec 9224 8687 9225
* 112 6977
+ 148 9227
* 127 6955
+ 146 9229
= 9230 1
+ 6953 9227
+ 2630 9229
= 9233 8347
= 9229 1
* 5 406
* 17 6948
= 9237 70
refl 9236
law 9239
subst 9238 406 6955 7374 9240
* 6953 17
* 2630 1
* 17 6824
= 9243 9244
spec 8415 112 8416
spec 9245 17 9246
* 148 17
* 146 112
= 9249 1015
refl 9248
law 9251
subst 9250 148 6953 7709 9252
= 1 9249
* 146 1
* 127 70
= 9255 9256
spec 7684 5 7685
spec 9257 17 9258
subst 9254 9248 9227 9259 9252
subst 9235 9248 9242 9253 9260
subst 9235 9242 9236 9247 9261
subst 9235 9236 8687 9241 9262
refl 9232
law 9264
subst 9234 9227 8687 9263 9265
+ 1 9229
= 9230 9267
refl 9228
law 9269
subst 9268 148 6953 7709 9270
subst 9231 9232 9222 9266 9271
* 127 25
+ 146 6824
= 9273 9274
* 252 8
+ 6826 6479
= 9276 9277
all 9278
spec 74 112 1057
spec 9279 5 9280
spec 9275 6977 9281
subst 9221 9228 9222 9272 9282
subst 9221 9222 9196 9226 9283
refl 9218
law 9285
subst 9220 9212 9196 9284 9286
+ 1 9215
= 9216 9288
= 9214 1
* 51 6977
+ 218 9291
+ 1910 7755
= 9293 1
+ 5 9291
+ 17 7755
= 9296 25
spec 56 6977 1057
refl 9295
law 9299
subst 9297 9291 6977 9298 9300
+ 1 7755
= 9293 9302
refl 9292
law 9304
subst 9303 218 5 7769 9305
subst 9294 9295 9201 9301 9306
spec 7776 6977 7782
subst 9290 9292 9201 9307 9308
refl 9213
law 9310
subst 9289 9211 9201 9309 9311
subst 9217 9218 9205 9287 9312
spec 7877 9201 7878
subst 9204 9213 9205 9313 9314
subst 9204 9205 9198 9210 9315
* 7120 9188
* 6463 9190
= 9318 7875
= 9190 1
* 8911 5
* 7120 17
= 9322 1
+ 218 69
+ 1910 406
= 9325 1
+ 5 69
+ 17 406
= 9328 25
refl 9327
law 9330
subst 9329 69 6977 8588 9331
= 9325 8712
refl 9324
law 9334
subst 9333 218 5 7769 9335
subst 9326 9327 9201 9332 9336
= 7856 7859
spec 6486 17 6487
spec 9338 5 9339
subst 9323 9324 9201 9337 9340
= 9190 2444
= 356 1
spec 3991 51 3992
= 1 7328
= 7328 1
= 7333 193
add0 17
law 9348
refl 8935
law 9350
subst 9347 8934 17 9349 9351
addS 17 0
law 9353
subst 9346 8935 168 9352 9354
refl 8929
law 9356
subst 9345 8929 168 9355 9357
subst 9343 8929 8911 9344 9358
refl 9188
law 9360
subst 9342 168 8911 9359 9361
subst 9320 9321 9201 9341 9362
refl 9317
law 9364
subst 9319 9188 9201 9363 9365
* 1 9190
= 9191 9367
subst 9368 356 7120 7346 9194
subst 9200 9317 9202 9366 9369
subst 9200 9202 9198 9316 9370
subst 9199 9189 9198 9371 9194
+ 5 6953
* 8911 9373
+ 17 2630
* 7120 9375
= 9376 1
+ 6977 8687
+ 9373 9378
+ 6955 8786
+ 9375 9380
= 9381 1
+ 6953 9378
+ 5 9383
+ 2630 9380
+ 17 9385
= 9386 25
= 9385 1
+ 6977 9222
+ 2630 8786
+ 6955 9390
= 9391 8379
refl 9389
law 9393
subst 9392 9222 9196 9226 9394
+ 2630 8379
+ 6955 8347
= 9396 9397
+ 854 8
+ 854 1
+ 5 9400
= 9399 9401
all 9402
spec 34 6953 1057
spec 9403 6977 9404
spec 9398 8687 9405
subst 9388 9389 9197 9395 9406
refl 9384
law 9408
subst 9387 9383 9197 9407 9409
+ 9375 1
+ 17 8347
= 9411 9412
spec 6220 6953 6221
spec 9413 9378 9414
subst 9382 9384 9198 9410 9415
* 51 9373
* 17 9373
+ 9417 9418
* 51 9375
* 112 9375
+ 9420 9421
= 9422 1
+ 9373 9418
+ 9375 9421
= 9425 9411
= 9421 1
+ 69 8822
* 112 2630
+ 406 9429
= 9430 1
+ 6977 8822
+ 6955 9429
= 9433 8379
= 9429 1
* 6977 112
spec 8453 112 8454
* 406 127
= 9438 1417
refl 8832
law 9440
subst 9439 69 6977 8588 9441
= 1 9438
spec 8730 112 8731
subst 9443 8832 8822 9444 9441
subst 9435 8832 9436 9442 9445
subst 9435 9436 8687 9437 9446
refl 9432
law 9448
subst 9434 8822 8687 9447 9449
+ 1 9429
= 9430 9451
refl 9428
law 9453
subst 9452 69 6977 8588 9454
subst 9431 9432 9378 9450 9455
* 112 25
+ 406 311
= 9457 9458
spec 7179 5 7180
spec 9459 6953 9460
subst 9427 9428 9378 9456 9461
refl 9424
law 9463
subst 9426 9418 9378 9462 9464
+ 1 9421
= 9422 9466
= 9420 1
+ 218 8490
* 51 2630
+ 1910 9470
= 9471 1
+ 5 8490
+ 17 9470
= 9474 25
spec 56 6953 1057
refl 9473
law 9477
subst 9475 8490 6953 9476 9478
+ 1 9470
= 9471 9480
refl 9469
law 9482
subst 9481 218 5 7769 9483
subst 9472 9473 9373 9479 9484
spec 7776 6953 7782
subst 9468 9469 9373 9485 9486
refl 9419
law 9488
subst 9467 9417 9373 9487 9489
subst 9423 9424 9379 9465 9490
spec 9338 9373 9339
subst 9377 9419 9379 9491 9492
subst 9377 9379 9198 9416 9493
* 8911 9042
* 7120 9033
= 9496 7856
= 9033 1
* 7120 5
* 6463 17
= 9500 1
+ 218 148
+ 1910 146
= 9503 1
+ 5 148
+ 17 146
= 9506 25
refl 9505
law 9508
subst 9507 148 6953 7709 9509
+ 1 146
= 9503 9511
refl 9502
law 9513
subst 9512 218 5 7769 9514
subst 9504 9505 9373 9510 9515
spec 7877 5 7878
subst 9501 9502 9373 9516 9517
= 9033 2444
refl 9042
law 9520
subst 9519 356 7120 7346 9521
subst 9498 9499 9373 9518 9522
refl 9495
law 9524
subst 9497 9042 9373 9523 9525
* 1 9033
= 9185 9527
refl 9179
law 9529
subst 9528 168 8911 9359 9530
subst 9187 9495 9374 9526 9531
subst 9187 9374 9198 9494 9532
subst 9187 9198 9189 9372 9533
subst 9187 9189 2880 9195 9534
subst 9186 9179 2880 9535 9530
* 4482 1
= 9537 9060
= 1 9182
= 9182 1
* 569 356
* 9541 2880
* 576 618
* 9543 4482
* 1 4482
= 9544 9545
* 576 1
= 9547 1648
spec 66 569 1057
spec 9548 356 9549
refl 9542
law 9551
subst 9546 9541 2880 9550 9552
= 1 9544
* 9543 1
* 576 628
= 9555 9556
* 747 5
* 9558 1
* 747 59
= 9559 9560
all 9561
spec 86 569 1057
spec 9562 356 9563
spec 9557 2880 9564
subst 9554 9542 9180 9565 9552
subst 9540 9542 9000 9553 9566
refl 9180
law 9568
subst 9539 9180 9000 9567 9569
refl 9001
law 9571
subst 9538 9000 9180 9570 9572
subst 9184 2880 9179 9536 9573
* 9033 1
* 3455 9575
* 9185 9547
= 9576 9577
* 3501 59
* 747 1
* 625 9580
= 9579 9581
all 9582
* 1824 59
* 988 70
= 9584 9585
all 9586
all 9587
spec 412 168 1057
spec 9588 569 9589
spec 9583 9042 9590
spec 9578 9043 9591
subst 9178 9181 9001 9574 9592
refl 9064
law 9594
subst 9177 9064 9001 9593 9595
refl 9058
law 9597
subst 9176 9001 9064 9596 9598
subst 9063 9066 9049 9174 9599
+ 9055 1
= 9056 9601
refl 9054
law 9603
subst 9602 8999 9002 1057 9604
subst 9057 9058 9049 9600 9605
+ 9035 1
* 4483 9607
+ 9055 9152
= 9608 9609
* 9023 8
+ 9024 9158
= 9611 9612
all 9613
spec 74 2881 1057
spec 9614 9044 9615
spec 9610 1 9616
subst 9052 9054 9049 9606 9617
mp 9050 9051 9618
intro 9619
mp 9041 9046 9620
intro 9621
mp 9032 1057 9622
intro 9623
gen 9624
mp 9005 9021 9625
intro 9626
dne 9627
mp 8998 1057 9628
intro 9629
gen 9630
mp 8890 8989 9631
intro 9632
dne 9633
mp 8887 1057 9634
intro 9635
gen 9636
mp 435 1057 9637
intro 9638
dne 9639
intro 9640
intro 9641
intro 9642
intro 9643
gen 9644
gen 9645
gen 9646
gen 9647
mp 458 8877 9648
intro 9649
* 6948 69
= 9651 1
* 112 83
* 112 69
* 127 9654
= 9655 1
* 112 7281
* 146 148
= 1 9658
spec 9257 70 9258
refl 408
law 9661
subst 9659 408 9657 9660 9662
= 9655 6824
= 9654 1
* 17 148
= 1 9666
= 9666 1
= 9666 70
refl 7281
law 9670
subst 9669 70 2444 8439 9671
subst 9668 8820 8683 8841 9672
subst 9667 7281 8683 9673 9671
* 17 64
= 9227 1
* 1 69
= 9236 59
refl 9677
law 9679
subst 9678 69 6977 8588 9680
* 2444 5
spec 8431 5 8432
* 70 5
= 9248 2444
refl 9684
law 9686
subst 9685 70 2444 8439 9687
= 1 9248
spec 8414 5 8444
subst 9689 9684 9675 9690 9687
subst 9676 9684 9682 9688 9691
subst 9676 9682 9677 9683 9692
subst 9676 9677 8683 9681 9693
= 9654 311
refl 83
law 9696
subst 9695 59 64 8407 9697
subst 9665 9675 8683 9694 9698
subst 9665 8683 7281 9674 9699
refl 9653
law 9701
subst 9664 83 7281 9700 9702
subst 9656 9657 408 9663 9703
spec 7683 59 7686
subst 9652 9653 408 9704 9705
gen 9706
gen 9707
gen 9708
gen 9709
mp 413 9650 9710
intro 9711
spec 395 1 1057
mp 302 9713 1057
* 168 1
* 17 8313
s 9716
= 9715 9717
imp 9718 89
all 9719
imp 9720 89
s 59
* 6 9722
= 9723 399
spec 9719 9722 1057
s 64
* 193 9726
* 1 1
* 1 9728
s 9729
= 9727 9730
subst 3145 5 193 1057 3147
* 6 5
s 9733
* 3129 9734
= 9735 1
+ 9728 9729
+ 9728 9737
+ 9728 9738
+ 1 9739
+ 1 9740
+ 1 9741
+ 51 9742
+ 51 9743
* 193 193
* 193 9745
s 9746
* 6 6
* 6 9748
s 9749
= 1 9750
= 9750 1
+ 9743 51
+ 397 398
+ 397 9754
+ 397 9755
+ 5 9756
+ 5 9757
+ 5 9758
+ 51 9759
+ 9760 51
= 9761 1
+ 9742 51
+ 51 9763
+ 9759 51
+ 51 9765
= 9766 289
= 9765 1
+ 51 9741
+ 1 9769
spec 7812 9741 7814
+ 9741 51
+ 1 9772
+ 9758 51
+ 5 9774
= 9775 8
= 9774 1
+ 51 9740
+ 1 9778
spec 7812 9740 7814
+ 9740 51
+ 1 9781
+ 9757 51
+ 5 9783
= 9784 8
= 9783 1
+ 51 9739
+ 1 9787
spec 7812 9739 7814
+ 9739 51
+ 1 9790
+ 9756 51
+ 5 9792
= 9793 8
= 9792 1
+ 51 9738
+ 9728 9796
+ 397 289
+ 397 1
+ 51 9799
= 9798 9800
+ 8313 8
+ 8313 1
+ 5 9803
= 9802 9804
all 9805
spec 34 9728 1057
spec 9806 51 9807
spec 9801 9738 9808
+ 9738 51
+ 9728 9810
+ 9755 51
+ 397 9812
= 9813 9799
= 9812 1
+ 51 9737
+ 9728 9816
spec 9801 9737 9808
+ 9737 51
+ 9728 9819
+ 9754 51
+ 397 9821
= 9822 9799
= 9821 1
+ 51 9729
+ 9728 9825
spec 9801 9729 9808
+ 9729 51
+ 9728 9828
+ 398 51
+ 397 9830
= 9831 9799
+ 398 1
+ 1 398
= 9833 9834
spec 15 9729 1057
spec 9835 51 9836
refl 9829
law 9838
subst 9832 9828 9825 9837 9839
+ 9754 1
+ 397 9833
= 9841 9842
+ 8313 5
+ 9844 1
= 9845 9802
all 9846
spec 23 9728 1057
spec 9847 9729 9848
spec 9843 51 9849
subst 9824 9829 9826 9840 9850
subst 9824 9826 9816 9827 9851
refl 9820
law 9853
subst 9823 9819 9816 9852 9854
+ 9755 1
+ 397 9841
= 9856 9857
spec 9847 9737 9848
spec 9858 51 9859
subst 9815 9820 9817 9855 9860
subst 9815 9817 9796 9818 9861
refl 9811
law 9863
subst 9814 9810 9796 9862 9864
+ 9756 1
+ 397 9856
= 9866 9867
spec 9847 9738 9848
spec 9868 51 9869
subst 9795 9811 9797 9865 9870
subst 9795 9797 9787 9809 9871
refl 9791
law 9873
subst 9794 9790 9787 9872 9874
+ 9757 1
+ 5 9866
= 9876 9877
spec 22 9739 6263
spec 9878 51 9879
subst 9786 9791 9788 9875 9880
subst 9786 9788 9778 9789 9881
refl 9782
law 9883
subst 9785 9781 9778 9882 9884
+ 9758 1
+ 5 9876
= 9886 9887
spec 22 9740 6263
spec 9888 51 9889
subst 9777 9782 9779 9885 9890
subst 9777 9779 9769 9780 9891
refl 9773
law 9893
subst 9776 9772 9769 9892 9894
+ 9759 1
+ 5 9886
= 9896 9897
spec 22 9741 6263
spec 9898 51 9899
subst 9768 9773 9770 9895 9900
subst 9768 9770 9743 9771 9901
refl 9764
law 9903
subst 9767 9763 9743 9902 9904
+ 9760 1
+ 51 9896
= 9906 9907
spec 8362 9742 8363
spec 9908 51 9909
subst 9762 9764 9744 9905 9910
s 9743
= 1 9761
+ 9743 0
s 9914
+ 9760 0
s 9916
= 9917 193
add0 9743
law 9919
refl 9915
law 9921
subst 9918 9914 9743 9920 9922
addS 9743 0
law 9924
subst 9762 9915 9912 9923 9925
refl 9753
law 9927
subst 9913 9753 9912 9926 9928
= 9750 193
= 9749 1
+ 1 9728
+ 1 9932
+ 51 9933
* 289 9934
+ 5 397
+ 5 9936
+ 51 9937
* 6482 9938
= 9939 1
+ 1 9738
+ 9934 9941
+ 5 9755
+ 9938 9943
= 9944 1
+ 9933 9941
+ 51 9946
+ 9937 9943
+ 51 9948
= 9949 289
= 9948 1
+ 9932 9941
+ 1 9952
+ 9936 9943
+ 5 9954
= 9955 8
= 9954 1
+ 9728 9941
+ 1 9958
+ 397 9943
+ 5 9960
= 9961 8
+ 397 8
+ 5 9799
= 9963 9964
spec 9806 1 9807
spec 9965 9738 9966
refl 9959
law 9968
subst 9962 9958 9740 9967 9969
+ 9936 1
= 9971 9964
spec 22 9728 6263
spec 9972 9941 9973
subst 9957 9959 9741 9970 9974
refl 9953
law 9976
subst 9956 9952 9741 9975 9977
+ 9937 1
+ 5 9971
= 9979 9980
spec 22 9932 6263
spec 9981 9941 9982
subst 9951 9953 9742 9978 9983
refl 9947
law 9985
subst 9950 9946 9742 9984 9986
+ 9938 1
+ 51 9979
= 9988 9989
spec 8362 9933 8363
spec 9990 9941 9991
subst 9945 9947 9743 9987 9992
* 51 9934
* 1 9934
+ 9994 9995
* 51 9938
* 5 9938
+ 9997 9998
= 9999 1
+ 9934 9995
+ 9938 9998
= 10002 9988
= 9998 1
* 1 9933
+ 52 10005
* 5 9937
+ 6314 10007
= 10008 1
+ 1 10005
+ 5 10007
= 10011 8
= 10007 1
* 1 9932
+ 9728 10014
* 5 9936
+ 397 10016
= 10017 9799
* 5 8
+ 397 59
= 10019 10020
spec 73 1 6368
spec 10021 9728 10022
refl 10015
law 10024
subst 10018 10014 9737 10023 10025
spec 10021 9932 10022
subst 10013 10015 9738 10026 10027
refl 10010
law 10029
subst 10012 10005 9738 10028 10030
+ 1 10007
= 10008 10032
refl 10006
law 10034
subst 10033 52 1 6376 10035
subst 10009 10010 9941 10031 10036
spec 6383 9933 6384
subst 10004 10006 9941 10037 10038
refl 10001
law 10040
subst 10003 9995 9941 10039 10041
+ 1 9998
= 9999 10043
= 9997 1
* 51 9933
+ 8487 10046
* 51 9937
+ 8487 10048
= 10049 1
+ 51 10046
+ 51 10048
= 10052 289
= 10048 1
* 51 9932
+ 55 10055
* 51 9936
+ 218 10057
= 10058 1
+ 1 10055
+ 5 10057
= 10061 8
= 10057 1
* 51 9728
+ 55 10064
* 51 397
+ 218 10066
= 10067 1
+ 1 10064
+ 5 10066
= 10070 8
spec 56 9728 1057
refl 10069
law 10073
subst 10071 10064 9728 10072 10074
+ 1 10066
= 10067 10076
refl 10065
law 10078
subst 10077 55 1 6883 10079
subst 10068 10069 9932 10075 10080
spec 7780 1 7781
spec 7779 9728 10082
subst 10063 10065 9932 10081 10083
refl 10060
law 10085
subst 10062 10055 9932 10084 10086
+ 1 10057
= 10058 10088
refl 10056
law 10090
subst 10089 55 1 6883 10091
subst 10059 10060 9933 10087 10092
spec 7779 9932 10082
subst 10054 10056 9933 10093 10094
refl 10051
law 10096
subst 10053 10046 9933 10095 10097
+ 1 10048
= 10049 10099
refl 10047
law 10101
subst 10100 8487 51 8502 10102
subst 10050 10051 9934 10098 10103
spec 8509 9933 8510
subst 10045 10047 9934 10104 10105
refl 9996
law 10107
subst 10044 9994 9934 10106 10108
subst 10000 10001 9942 10042 10109
spec 6486 1 6487
spec 6485 9934 10111
subst 9940 9996 9942 10110 10112
subst 9940 9942 9743 9993 10113
* 289 9745
* 6482 9748
= 10116 6483
= 9748 1
* 289 289
* 6482 6482
= 10120 1
+ 289 9932
spec 8361 9932 8955
* 1 289
+ 8507 10124
* 51 6482
* 5 6482
+ 10126 10127
= 10128 1
+ 289 10124
+ 6482 10127
= 10131 8360
= 10127 1
+ 52 9728
+ 6314 397
+ 1 397
= 10135 10136
refl 10134
law 10138
subst 10137 52 1 6376 10139
spec 6383 1 6384
subst 10133 10134 9932 10140 10141
refl 10130
law 10143
subst 10132 10124 9932 10142 10144
+ 1 10127
= 10128 10146
= 10126 1
+ 8487 218
= 10149 1
+ 51 55
+ 51 218
= 10152 289
refl 10151
law 10154
subst 10153 55 1 6883 10155
+ 1 218
= 10149 10157
refl 8508
law 10159
subst 10158 8487 51 8502 10160
subst 10150 10151 289 10156 10161
spec 8509 1 8510
subst 10148 8508 289 10162 10163
refl 10125
law 10165
subst 10147 8507 289 10164 10166
subst 10129 10130 10122 10145 10167
spec 6485 289 10111
subst 10121 10125 10122 10168 10169
subst 10121 10122 9934 10123 10170
* 289 193
* 6482 6
= 10173 6483
refl 10172
law 10175
subst 10174 193 289 8978 10176
* 1 6
= 9748 10178
refl 9745
law 10180
subst 10179 193 289 8978 10181
subst 10118 10172 10119 10177 10182
subst 10118 10119 9934 10171 10183
refl 10115
law 10185
subst 10117 9745 9934 10184 10186
* 1 9748
= 9749 10188
refl 9746
law 10190
subst 10189 193 289 8978 10191
subst 9931 10115 9935 10187 10192
subst 9931 9935 9743 10114 10193
refl 9747
law 10195
subst 9930 9746 9743 10194 10196
subst 9752 9912 9753 9929 10197
subst 9752 9753 9744 9911 10198
subst 9751 9747 9744 10199 10196
+ 51 289
+ 51 9932
* 10201 10202
+ 51 6482
+ 51 9936
* 10204 10205
= 10206 1
+ 1 9941
+ 51 10208
+ 10202 10209
+ 5 9943
+ 51 10211
+ 10205 10212
= 10213 1
+ 9932 10209
+ 51 10215
+ 9936 10212
+ 51 10217
= 10218 289
= 10217 1
+ 9728 10209
+ 1 10221
+ 397 10212
+ 5 10223
= 10224 8
= 10223 1
+ 9728 10208
+ 51 10227
+ 397 10211
+ 51 10229
= 10230 289
= 10229 1
spec 9965 9941 9966
subst 10232 9959 9741 9970 10233
refl 10228
law 10235
subst 10231 10227 9741 10234 10236
spec 9801 10208 9808
subst 10226 10228 9769 10237 10238
refl 10222
law 10240
subst 10225 10221 9769 10239 10241
spec 9972 10209 9973
subst 10220 10222 9770 10242 10243
subst 10220 9770 9743 9771 10244
refl 10216
law 10246
subst 10219 10215 9743 10245 10247
+ 10205 1
+ 51 9971
= 10249 10250
spec 8362 9932 8363
spec 10251 10209 10252
subst 10214 10216 9744 10248 10253
* 51 10202
* 289 10202
+ 10255 10256
* 51 10205
* 6482 10205
+ 10258 10259
= 10260 1
+ 10202 10256
+ 10205 10259
= 10263 10249
= 10259 1
+ 1 9737
+ 10202 10266
+ 5 9754
+ 10205 10268
= 10269 1
+ 9932 10266
+ 51 10271
+ 9936 10268
+ 51 10273
= 10274 289
= 10273 1
+ 9728 10266
+ 1 10277
+ 397 10268
+ 5 10279
= 10280 8
spec 9965 9737 9966
refl 10278
law 10283
subst 10281 10277 9941 10282 10284
spec 9972 10266 9973
subst 10276 10278 10208 10285 10286
refl 10272
law 10288
subst 10275 10271 10208 10287 10289
spec 10251 10266 10252
subst 10270 10272 10209 10290 10291
* 1 10202
+ 10255 10293
* 5 10205
+ 10258 10295
= 10296 1
+ 10202 10293
+ 10205 10295
= 10299 10249
= 10295 1
+ 52 10014
+ 6314 10016
= 10303 1
+ 1 10014
+ 5 10016
= 10306 8
refl 10305
law 10308
subst 10307 10014 9737 10023 10309
+ 1 10016
= 10303 10311
refl 10302
law 10313
subst 10312 52 1 6376 10314
subst 10304 10305 10266 10310 10315
spec 6383 9932 6384
subst 10301 10302 10266 10316 10317
refl 10298
law 10319
subst 10300 10293 10266 10318 10320
+ 1 10295
= 10296 10322
= 10258 1
+ 8487 10055
+ 8487 10057
= 10326 1
+ 51 10055
+ 51 10057
= 10329 289
refl 10328
law 10331
subst 10330 10055 9932 10084 10332
= 10326 10088
refl 10325
law 10335
subst 10334 8487 51 8502 10336
subst 10327 10328 10202 10333 10337
spec 8509 9932 8510
subst 10324 10325 10202 10338 10339
refl 10294
law 10341
subst 10323 10255 10202 10340 10342
subst 10297 10298 10267 10321 10343
spec 6485 10202 10111
subst 10265 10294 10267 10344 10345
subst 10265 10267 10209 10292 10346
refl 10262
law 10348
subst 10264 10256 10209 10347 10349
+ 1 10259
= 10260 10351
refl 10257
law 10353
subst 10352 10255 10202 10340 10354
subst 10261 10262 10210 10350 10355
* 10204 1
+ 55 6483
= 10357 10358
spec 6486 289 6487
spec 10359 10202 10360
subst 10207 10257 10210 10356 10361
subst 10207 10210 9744 10254 10362
* 193 1
s 10364
* 10201 10365
* 10204 9734
= 10367 10357
= 9734 1
+ 9932 51
+ 9936 51
= 10371 1
+ 51 9728
+ 1 10373
spec 7812 9728 7814
+ 9728 51
+ 1 10376
+ 397 51
+ 5 10378
= 10379 8
= 9799 10136
spec 15 9728 1057
spec 10381 51 10382
refl 10377
law 10384
subst 10380 10376 10373 10383 10385
spec 9972 51 9973
subst 10372 10377 10374 10386 10387
subst 10372 10374 10202 10375 10388
s 9932
= 1 10371
+ 9932 0
s 10392
+ 9936 0
s 10394
= 10395 193
add0 9932
law 10397
refl 10393
law 10399
subst 10396 10392 9932 10398 10400
addS 9932 0
law 10402
subst 10372 10393 10390 10401 10403
refl 10370
law 10405
subst 10391 10370 10390 10404 10406
= 9734 193
= 9733 1
* 289 1
* 6482 5
= 10411 1
+ 55 9728
+ 218 397
= 10414 10136
refl 10413
law 10416
subst 10415 55 1 6883 10417
spec 6485 1 10111
subst 10412 10413 9932 10418 10419
= 9733 64
refl 10364
law 10422
subst 10421 193 289 8978 10423
subst 10409 10410 9932 10420 10424
refl 10365
law 10426
subst 10408 10364 9932 10425 10427
subst 10369 10390 10370 10407 10428
subst 10369 10370 10202 10389 10429
refl 10366
law 10431
subst 10368 10365 10202 10430 10432
* 1 9734
= 9735 10434
s 193
= 3129 1
+ 289 51
+ 6482 51
= 10439 1
+ 51 8959
+ 51 8927
= 10442 289
refl 10441
law 10444
subst 10443 8959 289 8961 10445
spec 8361 51 8955
subst 10440 10441 10201 10446 10447
s 289
= 1 10439
+ 289 0
s 10451
+ 6482 0
s 10453
= 10454 193
add0 289
law 10456
refl 10452
law 10458
subst 10455 10451 289 10457 10459
addS 289 0
law 10461
subst 10440 10452 10449 10460 10462
refl 10438
law 10464
subst 10450 10438 10449 10463 10465
= 3129 193
refl 10436
law 10468
subst 10467 193 289 8978 10469
subst 10437 10449 10438 10466 10470
subst 10437 10438 10201 10448 10471
* 10436 10365
refl 10473
law 10474
subst 10435 10436 10201 10472 10475
subst 9736 10366 10203 10433 10476
subst 9736 10203 9744 10363 10477
subst 9736 9744 9747 10200 10478
subst 9731 193 5 9732 10479
mp 9724 9725 10480
intro 10481
mp 9721 1057 10482
intro 10483
gen 10484
mp 196 9714 10485
intro 10486
dne 10487
intro 10488
gen 10489
mp 405 9712 10490
intro 10491
spec 198 1 1057
= 0 1
imp 10494 89
imp 302 10495
spec 189 0 1057
spec 10496 1 10497
mp 302 10498 1057
subst 1387 1 0 1057 1407
mp 10494 10499 10500
intro 10501
mp 192 10493 10502
intro 10503
gen 10504
mp 396 10492 10505
intro 10506
imp 383 89
all 10508
= 4876 17
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
imp 673 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
* 193 5
spec 373 10520 1057
spec 10519 17 10521
imp 681 89
all 10523
imp 10524 89
spec 10523 1 1057
imp 4883 681
* 438 1
+ 10528 5
= 10529 569
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
imp 2595 10534
imp 10535 89
imp 10536 2604
all 10537
= 376 576
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 242 10543
imp 10544 89
= 576 244
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 242 10550
imp 10551 89
imp 10545 10552
all 10553
all 10554
spec 387 112 1057
spec 10555 17 10556
spec 10538 5 10557
spec 10527 1 10558
mp 383 10559 1057
mp 251 10526 10560
intro 10561
mp 10525 1057 10562
intro 10563
gen 10564
mp 10509 10522 10565
intro 10566
dne 10567
gen 10568
gen 10569
gen 10570
mp 394 10507 10571
intro 10572
mp 382 1057 5022
intro 10574
dne 10575
mp 242 1057 10576
mp 380 1057 1057
intro 10578
intro 10579
mp 382 1057 10580
intro 10581
dne 10582
spec 521 1 1057
= 252 1
= 1 5035
subst 10586 376 127 1057 5046
subst 10585 376 244 5047 10587
mp 245 10584 10588
intro 10589
mp 523 1057 10590
intro 10591
gen 10592
mp 379 10583 10593
intro 10594
dne 10595
mp 248 10577 10596
intro 10597
intro 10598
gen 10599
gen 10600
gen 10601
gen 10602
mp 388 10573 10603
intro 10604
= 362 168
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 360 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 372 10615
all 10616
= 7 168
imp 10618 89
all 10619
imp 10620 89
+ 9715 5
= 10622 0
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10621 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
ind 372
+ 58 0
= 10634 0
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 293 10639
imp 10640 89
spec 10630 0 1057
mp 293 1057 8892
* 193 0
+ 10644 0
= 10645 0
spec 10636 0 1057
* 6 0
+ 10648 0
= 10649 1
mul0 193
law 10651
add0 10644
law 10653
subst 10650 10644 0 10652 10654
mp 10646 10647 10655
intro 10656
mp 10638 10643 10657
intro 10658
mp 10641 10642 10659
intro 10660
mp 10632 10633 10661
+ 628 5
= 10663 356
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 7981 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
mp 366 1057 1057
intro 10674
intro 10675
mp 368 1057 10676
intro 10677
dne 10678
+ 5085 5
= 10680 618
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 8072 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
= 6 356
imp 10691 89
= 2819 618
imp 10693 89
all 10694
imp 10695 89
+ 628 168
= 10697 356
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10696 10702
imp 10703 89
spec 10688 6 1057
imp 8926 89
= 2824 5
imp 10707 89
all 10708
imp 10709 89
imp 10706 10710
imp 2023 10711
spec 210 6 1057
spec 10712 356 10713
mp 4197 10714 1057
mp 10692 10715 1057
mp 10696 1057 10716
+ 361 6
= 10718 168
spec 10699 1 1057
+ 625 168
= 10721 1
s 362
s 5068
= 10724 193
refl 10723
law 10726
subst 10725 362 17 1057 10727
addS 361 5
law 10729
subst 10722 10723 168 10728 10730
mp 10719 10720 10731
intro 10732
mp 10701 10717 10733
intro 10734
mp 10704 10705 10735
intro 10736
mp 10690 1057 10737
intro 10738
+ 628 0
= 10740 356
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 5835 10745
imp 10746 89
spec 10688 0 1057
spec 293 112 1057
mp 5835 1057 10749
* 356 193
+ 10751 0
= 10752 168
spec 10742 193 1057
+ 5512 0
= 10755 1
+ 361 356
= 5353 1
+ 64 1
+ 64 168
= 10759 10760
= 1 618
= 1 168
refl 6
law 10764
subst 10763 6 356 1057 10765
refl 356
law 10767
subst 10762 356 6 10766 10768
+ 58 6
refl 10770
law 10771
subst 10761 6 356 10769 10772
subst 10758 10718 168 10731 10773
mulS 356 1
law 10775
add0 10751
law 10777
subst 10756 10751 10757 10776 10778
subst 10756 10757 168 10774 10779
mp 10753 10754 10780
intro 10781
mp 10744 10750 10782
intro 10783
mp 10747 10748 10784
intro 10785
mp 10690 1057 10786
intro 10787
mp 10692 10739 10788
intro 10789
dne 10790
mp 10690 1057 10791
intro 10792
gen 10793
mp 365 10679 10794
intro 10795
dne 10796
intro 10797
mp 368 1057 5243
intro 10799
dne 10800
mp 360 10798 10801
mp 10673 1057 10802
intro 10803
gen 10804
mp 371 1057 10805
intro 10806
dne 10807
intro 10808
gen 10809
mp 10617 10662 10810
gen 10811
mp 374 10605 10812
intro 10813
= 8 356
imp 10815 89
all 10816
imp 10817 89
imp 10818 341
imp 302 10819
all 10820
imp 10821 345
imp 10822 89
imp 10823 89
imp 302 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 353 10829
all 10830
= 8 0
imp 10832 89
all 10833
imp 10834 89
imp 10835 341
imp 302 10836
all 10837
imp 10838 200
imp 10839 89
imp 10840 89
imp 302 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
ind 353
= 59 168
imp 10848 89
all 10849
imp 10850 89
imp 10835 10851
imp 302 10852
all 10853
imp 102 89
imp 10854 10855
imp 10856 89
imp 10857 89
imp 293 10858
imp 10859 89
spec 10844 193 1057
= 289 0
imp 10862 89
all 10863
imp 10864 89
spec 181 0 1057
imp 108 302
imp 298 10867
all 10868
spec 125 51 1057
spec 10869 1 10870
spec 10868 0 10871
mp 302 10872 1057
mp 10835 10873 1057
mp 10865 10866 10874
intro 10875
dne 10876
intro 10877
intro 10878
gen 10879
mp 10854 1057 10880
mp 102 10881 4858
intro 10882
mp 10857 10643 10883
intro 10884
mp 10860 10861 10885
intro 10886
mp 10846 10847 10887
= 8 618
imp 10889 89
all 10890
imp 10891 89
imp 10892 341
imp 302 10893
all 10894
imp 692 89
imp 10895 10896
imp 10897 89
imp 10898 89
imp 302 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
* 5 168
= 289 10905
imp 10906 89
all 10907
imp 10908 89
* 17 356
= 59 10910
imp 10911 89
all 10912
imp 10913 89
imp 10818 10914
imp 302 10915
all 10916
= 113 10905
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
imp 10917 10922
imp 10923 89
imp 10924 89
imp 10909 10925
imp 10926 89
spec 10902 10178 1057
= 289 168
imp 10929 89
all 10930
imp 10931 89
spec 309 1 1057
spec 308 6 10933
mp 302 10934 1057
spec 293 5 1057
mp 10932 10935 10936
mp 10909 1057 10937
imp 10763 89
= 70 112
imp 10940 89
all 10941
imp 10942 89
= 70 148
imp 10944 89
all 10945
imp 10946 89
imp 10943 10947
spec 322 1 1057
spec 321 5 10949
spec 10948 168 10950
imp 421 473
imp 302 10952
spec 10953 1 1057
mp 302 10954 1057
spec 324 17 8195
spec 209 168 5609
mp 10818 10957 1057
mp 10939 10958 1057
mp 360 10956 10959
mp 337 10955 10960
mp 341 10951 10961
mp 10914 1057 10962
intro 10963
= 64 10905
spec 10912 5 1057
= 2444 10910
subst 1387 1 168 1057 1407
* 1 356
= 361 10969
spec 66 168 1057
spec 10970 5 10971
subst 10967 168 1 10968 10972
mp 10965 10966 10973
intro 10974
mp 10914 1057 10975
intro 10976
mp 10939 10964 10977
intro 10978
dne 10979
intro 10980
intro 10981
gen 10982
mp 10917 1057 10983
= 8 10905
imp 10985 89
all 10986
imp 10987 89
spec 3983 1 3984
spec 5776 10178 10989
mp 121 10990 1057
spec 332 1 1057
spec 331 6 10992
mp 10932 10993 10936
mp 10988 10991 10994
mp 10921 10984 10995
intro 10996
mp 10924 10938 10997
intro 10998
mp 10927 10928 10999
intro 11000
intro 11001
mp 121 1057 1057
intro 11003
intro 11004
mp 346 1057 11005
intro 11006
dne 11007
mp 121 11002 11008
intro 11009
mp 344 1057 1057
intro 11011
intro 11012
mp 346 1057 11013
intro 11014
dne 11015
mp 344 11010 11016
intro 11017
mp 347 1057 1057
intro 11019
intro 11020
mp 349 1057 11021
intro 11022
dne 11023
mp 347 11018 11024
intro 11025
mp 349 1057 4154
intro 11027
dne 11028
mp 302 11026 11029
intro 11030
mp 350 11031 1057
mp 10904 1057 11032
intro 11033
gen 11034
mp 352 1057 11035
intro 11036
dne 11037
intro 11038
gen 11039
mp 10831 10888 11040
gen 11041
mp 355 10814 11042
intro 11043
+ 6317 1
= 11045 69
imp 11046 89
all 11047
imp 11048 89
= 25 6317
imp 11050 89
all 11051
imp 11052 89
= 113 7165
imp 11054 89
all 11055
imp 11056 89
+ 7165 1
= 11058 5
imp 11059 89
all 11060
imp 11061 89
imp 11062 121
imp 11057 11063
spec 5777 6314 5778
spec 11064 59 11065
= 5 6314
spec 5616 6314 5617
= 1 6317
refl 6314
law 11070
subst 11069 6314 5 6340 11071
mp 11067 11068 11072
mp 11053 11066 11073
= 11058 148
imp 11075 89
all 11076
imp 11077 89
imp 302 11078
imp 8003 11079
= 147 7176
imp 11081 89
all 11082
imp 11083 89
imp 108 11084
imp 5827 11085
all 11086
= 3720 112
imp 11088 89
all 11089
imp 11090 89
* 252 17
+ 11092 1
= 11093 148
imp 11094 89
all 11095
imp 11096 89
imp 108 11097
imp 11091 11098
all 11099
all 11100
spec 157 5 1057
spec 11101 5 11102
spec 11087 51 11103
spec 11080 1 11104
mp 4189 11105 4191
mp 302 11106 1057
mp 11049 11074 11107
intro 11108
gen 11109
gen 11110
mp 333 11044 11111
intro 11112
+ 8929 1
= 11114 8927
imp 11115 89
all 11116
imp 11117 89
= 7044 18
imp 11119 89
all 11120
imp 11121 89
imp 11122 5774
all 11123
spec 166 5 1057
spec 11124 1 11125
spec 164 51 11126
= 169 8927
imp 11128 89
all 11129
imp 11130 89
= 11114 168
imp 11132 89
all 11133
imp 11134 89
+ 7328 1
= 11136 356
imp 11137 89
all 11138
imp 11139 89
= 11136 5
imp 11141 89
all 11142
imp 11143 89
imp 2023 11144
imp 11140 11145
+ 6494 1
= 11147 17
imp 11148 89
all 11149
imp 11150 89
= 11147 5
imp 11152 89
all 11153
imp 11154 89
imp 108 11155
imp 11151 11156
all 11157
spec 125 8927 1057
spec 11158 6 11159
spec 11146 8959 11160
= 8927 6
imp 8931 11144
spec 110 8927 1057
spec 11163 6 11164
subst 10763 6 6482 8948 10765
subst 8931 6482 6 11166 8928
mp 11162 11165 11167
mp 11135 11161 11168
= 7 8927
imp 11170 89
all 11171
imp 11172 89
= 722 168
imp 11174 89
all 11175
imp 11176 89
imp 186 2023
imp 11177 11178
spec 2036 193 2037
spec 11179 8959 11180
mp 173 11181 1057
= 193 8959
imp 8958 186
spec 110 193 1057
spec 11184 8959 11185
subst 8962 8959 289 8961 8976
subst 8958 289 8959 11187 8978
mp 11183 11186 11188
mp 11173 11182 11189
mp 11131 11169 11190
mp 11118 11127 11191
intro 11192
gen 11193
gen 11194
mp 326 11113 11195
intro 11196
= 6824 406
imp 11198 89
all 11199
imp 11200 89
* 112 64
= 11202 69
spec 11199 64 1057
* 127 6977
= 11205 1
* 311 5
* 7176 17
= 11208 2444
refl 11207
law 11210
subst 11209 311 17 1057 11211
= 1 11208
spec 7684 1 7685
spec 7211 5 11214
subst 11213 11207 11202 11215 11211
subst 11206 11207 69 11212 11216
mp 11203 11204 11217
intro 11218
mp 11201 1057 11219
intro 11220
gen 11221
mp 314 1057 11222
intro 11223
dne 11224
intro 11225
gen 11226
gen 11227
gen 11228
mp 323 11197 11229
intro 11230
+ 8487 1
= 11232 69
imp 11233 89
all 11234
imp 11235 89
= 289 8487
imp 11237 89
all 11238
imp 11239 89
= 11232 5
imp 11241 89
all 11242
imp 11243 89
imp 11244 302
imp 11240 11245
spec 10869 8487 10870
spec 11246 59 11247
= 51 8487
= 51 1
imp 11250 302
spec 110 51 1057
spec 11251 8487 11252
= 1 8487
refl 8487
law 11255
subst 11254 8487 51 8502 11256
mp 11249 11253 11257
mp 11240 11248 11258
= 11232 148
imp 11260 89
all 11261
imp 11262 89
imp 302 11263
imp 550 11264
= 5846 7176
imp 11266 89
all 11267
imp 11268 89
imp 108 11269
imp 417 11270
all 11271
spec 5861 5 5862
spec 11272 51 11273
spec 11265 1 11274
mp 298 11275 1057
mp 302 11276 1057
mp 11236 11259 11277
intro 11278
intro 11279
gen 11280
gen 11281
mp 310 11231 11282
intro 11283
imp 97 293
spec 175 0 1057
spec 11285 1 11286
mp 97 11287 7963
gen 11288
mp 294 11284 11289
intro 11290
= 51 225
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 223 11296
imp 11297 89
= 51 244
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
imp 242 11303
imp 11304 89
s 7472
+ 11306 1
= 11307 258
imp 11308 89
all 11309
imp 11310 89
+ 263 7472
= 51 11312
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 11311 11317
imp 11318 89
imp 11305 11319
imp 236 11320
all 11321
all 11322
imp 11298 89
imp 11323 11324
imp 11325 89
imp 11326 89
imp 11298 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
spec 285 51 1057
s 8487
= 217 11334
imp 11335 89
all 11336
imp 11337 89
* 1 11334
+ 11339 51
= 51 11340
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 11338 11345
imp 11346 89
* 168 51
s 11348
= 7 11349
imp 11350 89
all 11351
imp 11352 89
* 1 11349
+ 11354 5
= 51 11355
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
imp 11353 11360
imp 11361 89
s 6953
+ 11363 1
* 256 51
s 11365
= 11364 11366
imp 11367 89
all 11368
imp 11369 89
* 1 11366
+ 11371 6953
= 51 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 11370 11377
imp 11378 89
imp 11362 11379
imp 236 11380
all 11381
all 11382
imp 11347 89
imp 11383 11384
imp 11385 89
imp 11386 89
imp 11347 11387
imp 11388 89
spec 11330 51 1057
+ 216 0
= 11391 11334
spec 11336 0 1057
= 11391 1
+ 51 51
= 1 11334
= 11334 1
= 1 11395
= 11395 1
+ 51 0
s 11400
= 11401 193
add0 51
law 11403
refl 11401
law 11405
subst 11402 11400 51 11404 11406
addS 51 0
law 11408
subst 11399 11401 216 11407 11409
refl 11395
law 11411
subst 11398 11395 216 11410 11412
= 11334 193
refl 11334
law 11415
subst 11414 8487 51 8502 11416
subst 11397 216 11395 11413 11417
subst 11396 11334 11395 11418 11416
+ 11395 0
add0 11395
law 11421
= 11391 8964
refl 11391
law 11424
subst 11423 216 11395 11413 11425
subst 11394 11420 11395 11422 11426
subst 11394 11395 11334 11419 11427
mp 11392 11393 11428
intro 11429
mp 11338 1057 11430
* 0 11334
+ 11432 51
= 51 11433
spec 11342 0 1057
= 1 11433
= 11433 1
+ 0 51
spec 3 51 1057
= 11433 8959
= 11432 1
* 0 11395
spec 49 11395 1057
= 11432 48
refl 11432
law 11445
subst 11444 11334 11395 11418 11446
subst 11441 11442 0 11443 11447
refl 11433
law 11449
subst 11440 11432 0 11448 11450
subst 11437 11438 51 11439 11451
subst 11436 11433 51 11452 11450
mp 11434 11435 11453
intro 11454
mp 11344 11431 11455
intro 11456
mp 11347 1057 11457
mp 11383 1057 4253
mp 11347 11459 11457
intro 11460
mp 11386 11458 11461
intro 11462
mp 11389 11390 11463
intro 11464
mp 11332 11333 11465
intro 11466
gen 11467
mp 288 11291 11468
intro 11469
spec 2036 1 2037
spec 7957 5 11471
spec 3110 1 3111
mp 108 11473 1057
mp 187 11474 1057
mp 186 11472 11475
mp 204 11476 1057
mp 4234 4235 11477
intro 11478
dne 11479
intro 11480
intro 11481
gen 11482
gen 11483
mp 215 11470 11484
intro 11485
mp 192 10493 1057
= 619 112
imp 11488 89
all 11489
imp 11490 89
spec 11489 1 1057
+ 618 5
= 11493 1
= 1 133
refl 135
law 11496
subst 11495 135 17 1057 11497
subst 1666 17 135 11498 1674
= 11493 128
+ 51 3990
+ 112 193
+ 127 6
= 1 11503
= 11503 1
+ 112 289
+ 127 6482
= 11507 1
+ 51 113
+ 51 3804
= 11510 289
spec 6718 1 6719
refl 11509
law 11513
subst 11511 113 3990 11512 11514
+ 127 289
+ 51 128
= 11516 11517
spec 6730 51 6731
spec 11518 1 11519
subst 11508 11509 11501 11515 11520
= 11503 128
refl 11502
law 11523
subst 11522 193 289 8978 11524
subst 11505 11506 11501 11521 11525
subst 11504 11502 11501 11526 11524
+ 7120 1
+ 6463 5
= 11529 1
+ 6463 1
= 11531 11517
spec 8362 112 8363
spec 11532 1 11533
subst 11530 11509 11501 11515 11534
= 11493 13
refl 722
law 11537
subst 11536 356 7120 7346 11538
subst 11494 11528 11501 11535 11539
subst 11494 11501 11502 11527 11540
subst 11500 193 5 9732 11541
subst 11494 135 17 11499 11542
mp 7952 11492 11543
intro 11544
mp 11491 1057 11545
intro 11546
gen 11547
mp 196 11487 11548
intro 11549
dne 11550
mp 7955 1057 11551
intro 11552
= 112 113
= 1 7332
refl 8934
law 11556
subst 11555 8934 17 9349 11557
subst 11554 0 1 10500 11558
subst 2320 25 5 1057 11559
mp 37 1057 11560
intro 11561
dne 11562
mp 7955 1057 11563
intro 11564
mp 192 11553 11565
intro 11566
dne 11567
mp 7955 1057 11568
intro 11569
gen 11570
mp 107 1057 11571
intro 11572
dne 11573
intro 11574
intro 11575
gen 11576
gen 11577
mp 211 11486 11578
intro 11579
imp 186 89
= 8 168
imp 11582 89
all 11583
imp 11584 89
imp 11581 11585
all 11586
imp 206 11587
all 11588
imp 97 89
imp 11590 10835
all 11591
ind 206
mp 97 1057 7963
intro 11594
dne 11595
intro 11596
gen 11597
mp 11592 11593 11598
= 25 356
imp 11600 89
all 11601
imp 11602 89
spec 175 1 1057
spec 174 17 11604
imp 10896 421
spec 11606 1 1057
= 619 6
imp 11608 89
all 11609
imp 11610 89
imp 692 11611
spec 175 17 1057
spec 11612 1 11613
mp 121 11614 1057
subst 2033 193 5 9732 11615
mp 7955 1057 11616
intro 11617
mp 345 11607 11618
mp 337 11605 11619
subst 10892 193 5 9732 11620
mp 11603 1057 11621
intro 11622
gen 11623
mp 196 11487 11624
intro 11625
dne 11626
mp 11585 1057 11627
intro 11628
spec 97 6 1057
subst 10818 0 1 10500 11630
mp 11585 1057 11631
intro 11632
mp 192 11629 11633
intro 11634
dne 11635
intro 11636
gen 11637
intro 11638
gen 11639
mp 11589 11599 11640
mp 207 11580 11641
intro 11642
= 193 0
imp 11644 89
= 6 193
imp 11646 89
all 11647
imp 11648 89
imp 11645 11649
imp 198 11650
all 11651
= 0 0
imp 11653 89
= 0 193
imp 11655 89
all 11656
imp 11657 89
imp 11654 11658
ind 198
refl 0
law 11661
mp 11653 1057 11662
intro 11663
dne 11664
intro 11665
mp 11659 11660 11666
= 193 193
spec 11647 1 1057
refl 193
law 11670
mp 11668 11669 11671
intro 11672
intro 11673
intro 11674
gen 11675
mp 11652 11667 11676
mp 199 11643 11677
intro 11678
mp 186 11472 1057
spec 110 1 1057
spec 109 5 11681
subst 3145 5 1 1057 3147
mp 1387 11682 11683
mp 204 11680 11684
mp 4234 4235 11685
intro 11686
intro 11687
gen 11688
gen 11689
mp 190 11679 11690
intro 11691
nz 1
law 11693
+ 5 193
= 11695 8932
+ 1 6
= 11697 8964
= 6 0
imp 11698 11699
+ 1 168
= 11701 13
= 168 5
imp 11702 11703
all 11704
spec 46 193 1057
spec 11705 0 11706
spec 11700 5 11707
+ 17 6
= 11709 1
= 1 8934
refl 8932
law 11712
subst 11711 8932 5 8938 11713
subst 8910 5 8932 11714 1057
+ 17 6482
= 11716 1
+ 17 289
= 11718 8920
spec 6572 51 6573
spec 11719 1 11720
subst 11717 7811 8907 8918 11721
= 11709 25
refl 11695
law 11724
subst 11723 193 289 8978 11725
subst 11710 7810 8907 11722 11726
subst 11710 8907 7 8953 11727
subst 11710 7 8932 11715 11728
mp 11696 11708 11729
mp 11644 11694 11730
mp 89 1057 11731
intro 11732
gen 11733
mp 179 1057 11734
intro 11735
dne 11736
intro 11737
gen 11738
mp 182 11692 11739
intro 11740
spec 11175 1 1057
+ 356 5
= 11743 193
= 1 135
refl 25
law 11746
subst 11745 25 5 1057 11747
subst 3145 5 25 11748 3147
= 11743 1
+ 51 42
s 25
s 135
= 1 11753
= 11753 1
+ 42 51
+ 5 112
+ 11757 51
= 11758 1
+ 1 8911
spec 7812 17 7814
+ 1 8929
+ 5 7328
= 11763 8
refl 11762
law 11765
subst 11764 8929 8911 9344 11766
+ 11757 1
= 11768 6570
spec 22 17 6263
spec 11769 51 11770
subst 11759 11762 11760 11767 11771
subst 11759 11760 11751 11761 11772
s 42
= 1 11758
+ 42 0
s 11776
+ 11757 0
s 11778
= 11779 193
add0 42
law 11781
refl 11777
law 11783
subst 11780 11776 42 11782 11784
addS 42 0
law 11786
subst 11759 11777 11774 11785 11787
refl 11756
law 11789
subst 11775 11756 11774 11788 11790
= 11753 193
spec 3991 1 3992
refl 11752
law 11794
subst 11792 25 42 11793 11795
subst 11755 11774 11756 11791 11796
subst 11755 11756 11751 11773 11797
subst 11754 11752 11751 11798 11795
+ 7120 5
= 11800 1
+ 51 135
= 11802 289
refl 8920
law 11804
subst 11803 25 42 11793 11805
= 11528 11509
spec 8362 17 8363
spec 11807 1 11808
subst 11801 8920 11751 11806 11809
= 11743 13
refl 169
law 11812
subst 11811 168 8911 9359 11813
subst 11750 8919 11751 11810 11814
subst 11750 11751 11752 11799 11815
subst 11744 25 5 11749 11816
mp 170 11742 11817
intro 11818
mp 11177 1057 11819
intro 11820
gen 11821
mp 107 1057 11822
intro 11823
dne 11824
intro 11825
gen 11826
gen 11827
mp 176 11741 11828
intro 11829
spec 130 1 1057
+ 113 5
= 11832 18
= 7044 113
= 3804 112
imp 11834 11835
= 3671 8
= 3670 5
imp 11837 11838
all 11839
spec 40 113 1057
spec 11840 17 11841
spec 11836 5 11842
+ 3804 17
= 11844 1
+ 1 11757
+ 133 5
= 1 11847
= 11847 1
+ 17 127
+ 11850 5
= 11851 1
+ 5 3990
spec 32 112 6588
+ 17 3804
= 11855 25
refl 6570
law 11857
subst 11856 113 3990 11512 11858
+ 11850 1
+ 17 128
= 11860 11861
spec 6220 112 6221
spec 11862 1 11863
subst 11852 6570 11853 11859 11864
subst 11852 11853 11846 11854 11865
= 11847 13
spec 6718 5 6719
refl 159
law 11869
subst 11867 135 11757 11868 11870
subst 11849 11768 11846 11866 11871
subst 11848 159 11846 11872 11870
+ 3990 5
+ 5 127
+ 11875 17
= 11876 1
+ 1 135
+ 5 133
= 11879 8
refl 11878
law 11881
subst 11880 135 11757 11868 11882
+ 11875 1
= 11884 6739
spec 22 112 6263
spec 11885 5 11886
subst 11877 11878 11846 11883 11887
= 11844 42
refl 11832
law 11890
subst 11889 113 3990 11512 11891
subst 11845 11874 11846 11888 11892
subst 11845 11846 159 11873 11893
subst 11845 159 18 1057 11894
mp 11833 11843 11895
mp 114 11831 11896
intro 11897
mp 132 1057 11898
intro 11899
gen 11900
mp 162 1057 11901
intro 11902
dne 11903
intro 11904
gen 11905
gen 11906
gen 11907
mp 167 11830 11908
intro 11909
* 252 112
+ 11911 1
= 11912 146
imp 11913 89
all 11914
imp 11915 89
* 569 127
+ 11917 1
= 11918 11911
imp 11919 89
all 11920
imp 11921 89
+ 6953 6824
+ 11911 11923
= 11924 146
spec 11920 11923 1057
+ 2630 64
+ 11917 11927
= 11928 1015
= 1 6107
refl 532
law 11931
subst 11930 532 127 1057 11932
subst 5037 127 532 11933 5039
* 6107 5
+ 2630 11935
+ 11917 11936
* 6107 1
= 11937 11938
= 1 3804
refl 113
law 11941
subst 11940 113 17 1057 11942
subst 1666 17 113 11943 1674
= 11937 1
+ 6953 854
+ 1460 11946
+ 64 11947
* 532 113
* 6107 3804
= 1 11950
= 11950 1
+ 5 252
* 11953 3990
+ 17 569
* 11955 11875
= 11956 1
+ 64 6953
+ 1460 854
+ 11958 11959
+ 6977 2630
+ 894 2538
+ 11961 11962
= 11963 1
+ 6953 11959
+ 64 11965
+ 2630 11962
+ 6977 11967
= 11968 6995
+ 2630 6190
+ 894 8347
= 11970 11971
spec 9403 1460 9404
spec 11972 854 11973
refl 11966
law 11975
subst 11969 11965 11947 11974 11976
+ 11961 1
+ 6977 8347
= 11978 11979
spec 7111 6953 7112
spec 11980 11959 11981
subst 11964 11966 11948 11977 11982
* 5 3990
* 252 3990
+ 11984 11985
* 17 11875
* 569 11875
+ 11987 11988
= 11989 1
+ 11958 11985
+ 11961 11988
= 11992 11978
= 11988 1
+ 6479 11911
+ 6798 11917
= 11996 1
+ 1460 11911
+ 894 11917
= 11999 6190
spec 6805 112 6806
refl 11998
law 12002
subst 12000 11911 854 12001 12003
+ 1 11917
= 11996 12005
refl 11995
law 12007
subst 12006 6479 1460 6807 12008
subst 11997 11998 11959 12004 12009
* 569 8
+ 6798 6804
= 12011 12012
* 576 8
* 576 5
+ 12015 9547
= 12014 12016
all 12017
spec 74 252 1057
spec 12018 1 12019
spec 12013 112 12020
subst 11994 11995 11959 12010 12021
refl 11991
law 12023
subst 11993 11985 11959 12022 12024
+ 1 11988
= 11989 12026
= 11987 1
+ 59 6953
+ 69 2630
= 12030 9223
refl 12029
law 12032
subst 12031 59 64 8407 12033
spec 6331 1 6332
spec 72 112 12035
subst 12028 12029 11958 12034 12036
refl 11986
law 12038
subst 12027 11984 11958 12037 12039
subst 11990 11991 11960 12025 12040
* 11955 1
+ 70 6804
= 12042 12043
* 135 1
+ 311 59
= 12045 12046
all 12047
spec 80 5 1057
spec 12048 252 12049
spec 12044 3990 12050
subst 11957 11986 11960 12041 12051
subst 11957 11960 11948 11983 12052
* 11953 113
* 11955 3804
= 12055 12042
refl 12054
law 12057
subst 12056 113 3990 11512 12058
* 1 3804
= 11950 12060
spec 6425 5 6426
refl 11949
law 12063
subst 12061 532 11953 12062 12064
subst 11952 12054 11954 12059 12065
subst 11952 11954 11948 12053 12066
subst 11951 11949 11948 12067 12064
+ 1460 6953
+ 64 12069
+ 854 12070
+ 894 2630
+ 6977 12072
+ 2538 12073
= 12074 1
+ 854 12069
+ 64 12076
+ 2538 12072
+ 6977 12078
= 12079 6995
= 12078 1
+ 854 6953
+ 1460 12082
+ 2538 2630
+ 894 12084
= 12085 6190
+ 2538 1
+ 1 2538
= 12087 12088
spec 15 854 1057
spec 12089 6953 12090
refl 12083
law 12092
subst 12086 12082 11946 12091 12093
+ 2538 6190
+ 894 12087
= 12095 12096
+ 2565 8
+ 2565 1
+ 5 12099
= 12098 12100
all 12101
spec 34 854 1057
spec 12102 1460 12103
spec 12097 6953 12104
subst 12081 12083 11947 12094 12105
refl 12077
law 12107
subst 12080 12076 11947 12106 12108
+ 2538 6995
+ 6977 12087
= 12110 12111
spec 12102 64 12103
spec 12112 12069 12113
subst 12075 12077 11948 12109 12114
* 532 1
+ 6953 12116
+ 854 12117
+ 2538 11936
= 12119 12087
= 11936 1
+ 64 1460
+ 6953 12122
+ 6977 894
+ 2630 12124
= 12125 1
+ 6953 1460
+ 64 12127
+ 2630 894
+ 6977 12129
= 12130 6995
spec 9224 1460 9225
refl 12128
law 12133
subst 12131 12127 12069 12132 12134
+ 2630 6995
= 12136 11979
spec 9403 64 9404
spec 12137 1460 12138
subst 12126 12128 12070 12135 12139
= 11936 8347
= 11935 1
* 11953 1
* 11955 5
= 12144 1
+ 59 6479
+ 69 6798
= 12147 1
+ 64 6479
+ 6977 6798
= 12150 6995
refl 12149
law 12152
subst 12151 6479 1460 6807 12153
= 12147 6811
refl 12146
law 12156
subst 12155 59 64 8407 12157
subst 12148 12149 12122 12154 12158
spec 12044 1 12050
subst 12145 12146 12122 12159 12160
= 11935 64
refl 12116
law 12163
subst 12162 532 11953 12062 12164
subst 12142 12143 12122 12161 12165
refl 12117
law 12167
subst 12141 12116 12122 12166 12168
subst 12121 12123 12070 12140 12169
refl 12118
law 12171
subst 12120 12117 12070 12170 12172
+ 1 11936
= 11937 12174
+ 11911 12117
refl 12176
law 12177
subst 12175 11911 854 12001 12178
subst 11945 12118 12071 12173 12179
subst 11945 12071 11948 12115 12180
subst 11945 11948 11949 12068 12181
subst 11939 113 17 11944 12182
subst 11929 532 127 11934 12183
mp 11925 11926 12184
intro 12185
mp 11922 1057 12186
intro 12187
gen 12188
mp 116 1057 12189
intro 12190
dne 12191
mp 11916 1057 12192
intro 12193
gen 12194
mp 131 1057 12195
intro 12196
dne 12197
intro 12198
intro 12199
gen 12200
gen 12201
gen 12202
gen 12203
mp 158 11910 12204
intro 12205
+ 252 112
+ 12207 1
= 12208 133
imp 12209 89
all 12210
imp 12211 89
+ 569 127
+ 12213 1
= 12214 12207
imp 12215 89
all 12216
imp 12217 89
+ 12207 8
= 12219 133
spec 12216 8 1057
+ 12213 18
= 12222 3990
+ 6107 1
= 12222 12224
= 12222 1
+ 112 252
+ 5 12227
+ 1 12228
+ 532 113
+ 6107 3804
= 1 12231
= 12231 1
+ 11953 3990
+ 11955 11875
= 12235 1
+ 1 12227
+ 5 12237
spec 32 12227 6588
+ 252 3990
+ 5 12240
+ 569 11875
+ 17 12242
= 12243 25
= 12242 1
+ 1 12207
+ 5 12213
= 12247 8
spec 6425 112 6426
refl 12246
law 12250
subst 12248 12207 12227 12249 12251
+ 569 8
+ 5 3732
= 12253 12254
+ 576 8
+ 5 2006
= 12256 12257
all 12258
spec 34 252 1057
spec 12259 1 12260
spec 12255 112 12261
subst 12245 12246 12237 12252 12262
refl 12241
law 12264
subst 12244 12240 12237 12263 12265
+ 11955 1
+ 17 3732
= 12267 12268
spec 6220 252 6221
spec 12269 3990 12270
subst 12236 12241 12238 12266 12271
subst 12236 12238 12229 12239 12272
+ 11953 113
+ 11955 3804
= 12275 12267
refl 12274
law 12277
subst 12276 113 3990 11512 12278
+ 1 3804
= 12231 12280
refl 12230
law 12282
subst 12281 532 11953 12062 12283
subst 12233 12274 12234 12279 12284
subst 12233 12234 12229 12273 12285
subst 12232 12230 12229 12286 12283
+ 12227 13
+ 127 569
+ 12289 6272
= 12290 1
+ 1 11953
+ 112 12292
+ 5 11955
+ 127 12294
= 12295 1
+ 112 11953
+ 1 12297
+ 127 11955
+ 5 12299
= 12300 8
+ 127 25
= 12302 11861
spec 6730 5 6731
spec 12303 252 12304
refl 12298
law 12306
subst 12301 12297 12228 12305 12307
spec 6740 11953 6741
subst 12296 12298 12229 12308 12309
+ 252 13
+ 112 12311
+ 569 6272
+ 127 12313
= 12314 128
= 12313 1
+ 1 532
+ 5 6107
= 12318 8
refl 12317
law 12320
subst 12319 532 11953 12062 12321
spec 12255 5 12261
subst 12316 12317 12292 12322 12323
refl 12312
law 12325
subst 12315 12311 12292 12324 12326
+ 12289 1
+ 127 3732
= 12328 12329
+ 532 1
= 12331 6727
all 12332
spec 23 112 1057
spec 12333 252 12334
spec 12330 13 12335
subst 12291 12312 12293 12327 12336
subst 12291 12293 12229 12310 12337
+ 12227 8
+ 12289 18
= 12340 12328
refl 12339
law 12342
subst 12341 8 13 6530 12343
+ 1 18
= 12222 12345
refl 12219
law 12347
subst 12346 12207 12227 12249 12348
subst 12226 12339 12288 12344 12349
subst 12226 12288 12229 12338 12350
subst 12226 12229 12230 12287 12351
subst 12225 113 17 11944 12352
subst 12223 532 127 11934 12353
mp 12220 12221 12354
intro 12355
mp 12218 1057 12356
intro 12357
gen 12358
mp 116 1057 12359
intro 12360
dne 12361
mp 12212 1057 12362
intro 12363
gen 12364
mp 131 1057 12365
intro 12366
dne 12367
intro 12368
intro 12369
gen 12370
gen 12371
gen 12372
gen 12373
mp 145 12206 12374
intro 12375
= 6738 17
spec 11089 8 1057
+ 252 18
= 12379 1
= 12379 13
= 1 3670
subst 12382 3804 112 1057 3811
refl 112
law 12384
subst 8150 112 3804 12383 12385
+ 1 11875
+ 3670 5
= 1 12388
= 12388 1
+ 3987 5
= 12391 1
+ 5 5070
spec 32 127 6588
+ 17 532
= 12395 25
spec 6495 1 6496
refl 6739
law 12398
subst 12396 128 5070 12397 12399
+ 3987 1
+ 17 3720
= 12401 12402
spec 6220 127 6221
spec 12403 1 12404
subst 12392 6739 12393 12400 12405
subst 12392 12393 12387 12394 12406
= 12388 13
spec 6495 5 6496
refl 7044
law 12410
subst 12408 3804 11875 12409 12411
subst 12390 11884 12387 12407 12412
subst 12389 7044 12387 12413 12411
+ 127 13
+ 252 6272
= 12416 1
+ 5 3670
= 12418 8
refl 12280
law 12420
subst 12419 3804 11875 12409 12421
all 12255
spec 34 127 1057
spec 12423 1 12424
spec 6729 5 12425
subst 12417 12280 12387 12422 12426
= 12379 3720
refl 6738
law 12429
subst 12428 8 13 6530 12430
subst 12380 12415 12387 12427 12431
subst 12380 12387 7044 12414 12432
subst 12381 3804 112 12386 12433
subst 12380 113 17 11944 12434
mp 12377 12378 12435
intro 12436
mp 11091 1057 12437
intro 12438
gen 12439
mp 116 1057 12440
intro 12441
dne 12442
mp 5774 1057 12443
intro 12444
gen 12445
mp 116 1057 12446
intro 12447
dne 12448
intro 12449
intro 12450
gen 12451
gen 12452
gen 12453
mp 126 12376 12454
intro 12455
= 8932 1
spec 106 0 1057
= 8934 1
subst 12459 5 1 1057 8938
mp 12457 12458 12460
intro 12461
intro 12462
gen 12463
gen 12464
mp 111 12456 12465
intro 12466
= 8959 193
spec 100 51 1057
= 1 6
subst 12470 193 289 8978 11671
subst 8963 289 193 12471 8961
mp 12468 12469 12472
intro 12473
gen 12474
mp 103 12467 12475
intro 12476
spec 95 1 1057
spec 3 1 1057
mp 3 12478 12479
intro 12480
gen 12481
mp 98 12477 12482
intro 12483
= 8964 1
spec 90 0 1057
mp 12485 12486 8968
intro 12487
gen 12488
mp 93 12484 12489
intro 12490
* 69 193
* 5 193
* 17 12493
= 12492 12494
imp 84 12495
all 12496
* 59 0
* 1 0
* 5 12499
= 12498 12500
ind 84
* 69 0
= 12503 1
* 5 0
* 17 0
= 12506 70
= 1 12505
mul0 1
law 12509
refl 12499
law 12511
subst 12508 12499 0 12510 12512
refl 12505
law 12514
subst 12507 0 12499 12513 12515
= 1 12506
mul0 5
law 12518
subst 12517 12505 0 12519 12515
subst 10494 12505 12500 12516 12520
mul0 59
law 12522
subst 12504 0 12500 12521 12523
mp 12501 12502 12524
* 406 6
= 12526 1
+ 82 69
* 406 5
+ 12529 406
= 12530 1
+ 83 69
+ 9654 406
= 12533 1
+ 59 5
* 17 12535
+ 69 17
* 112 12537
= 12538 311
* 17 6
= 1 12540
mulS 5 1
law 12542
refl 12493
law 12544
subst 12541 12493 12535 12543 12545
refl 12536
law 12547
subst 12539 12535 12493 12546 12548
= 1 12538
+ 69 1
* 112 12551
+ 9654 311
= 12552 12553
spec 7179 59 7180
spec 12554 5 12555
subst 12550 12536 12532 12556 12548
subst 12534 12536 12494 12549 12557
= 12530 8712
refl 12528
law 12560
subst 12559 82 83 1057 12561
subst 12531 12532 12494 12558 12562
mulS 69 1
law 12564
subst 12527 12528 12494 12563 12565
intro 12566
gen 12567
mp 12497 12525 12568
gen 12569
gen 12570
mp 87 12491 12571
intro 12572
+ 112 17
* 12574 5
= 12575 1
* 1 18
* 5 12574
= 12578 1
+ 2444 64
+ 6953 6977
= 12581 1
+ 70 64
+ 148 6977
+ 148 1
= 12584 12585
spec 66 1 1057
spec 65 5 12587
refl 12583
law 12589
subst 12586 64 59 12588 12590
+ 1 6977
= 12581 12592
spec 65 17 12587
refl 12580
law 12595
subst 12593 2444 70 12594 12596
subst 12582 12583 77 12591 12597
* 5 113
+ 6953 59
= 12599 12600
spec 73 17 6368
spec 12601 5 12602
subst 12579 12580 77 12598 12603
* 12574 1
* 1 12574
= 12605 12606
spec 66 18 1057
spec 12607 1 12608
subst 12576 12577 77 12604 12609
gen 12610
gen 12611
gen 12612
mp 81 12573 12613
intro 12614
* 17 11695
* 17 193
+ 69 12617
= 12616 12618
imp 72 12619
all 12620
* 5 8964
+ 59 12505
= 12622 12623
ind 72
* 17 8932
= 12626 1
= 69 1
+ 59 0
+ 69 0
= 12630 12551
refl 12629
law 12632
subst 12631 0 12505 12520 12633
= 1 12630
add0 59
law 12636
subst 12635 12629 59 12637 12633
subst 12628 12629 12623 12634 12638
= 12626 70
refl 12622
law 12641
subst 12640 8964 1 8968 12642
subst 12627 59 12623 12639 12643
mp 12624 12625 12644
* 112 11709
= 12646 1
* 17 9
s 18
* 112 12649
= 12650 1
+ 68 17
* 112 18
+ 12653 112
= 12654 1
+ 71 17
+ 406 148
+ 12657 112
= 12658 1
+ 70 17
+ 69 12660
+ 148 112
+ 406 12662
+ 406 1
= 12663 12664
* 112 6
= 1 12666
mulS 17 1
law 12668
refl 12617
law 12670
subst 12667 12617 12660 12669 12671
refl 12661
law 12673
subst 12665 12660 12617 12672 12674
+ 12657 1
+ 406 12585
= 12676 12677
+ 6948 5
+ 12679 1
+ 6948 8
= 12680 12681
all 12682
spec 23 69 1057
spec 12683 70 12684
spec 12678 17 12685
subst 12659 12661 12618 12675 12686
= 12654 3990
refl 12652
law 12689
subst 12688 68 71 1057 12690
subst 12655 12656 12618 12687 12691
mulS 17 8
law 12693
subst 12651 12652 12618 12692 12694
= 12646 311
addS 5 1
law 12697
refl 12616
law 12699
subst 12696 11695 9 12698 12700
subst 12647 12648 12618 12695 12701
intro 12702
gen 12703
mp 12621 12645 12704
gen 12705
gen 12706
mp 75 12615 12707
intro 12708
= 12493 10520
imp 65 12710
all 12711
= 12499 48
ind 65
= 12505 1
* 0 5
= 1 12716
spec 49 1 1057
refl 48
law 12719
subst 12717 48 0 12718 12720
subst 12715 0 48 12721 12510
mp 12713 12714 12722
= 12540 1
= 12537 1
+ 64 5
* 6 17
= 1 12727
spec 62 1 1057
spec 61 5 12729
refl 10520
law 12731
subst 12728 10520 12726 12730 12732
= 12537 42
refl 12535
law 12735
subst 12734 59 64 1057 12736
subst 12725 12726 10520 12733 12737
subst 12724 12535 10520 12738 12543
intro 12739
gen 12740
mp 12712 12723 12741
gen 12742
mp 67 12709 12743
intro 12744
* 6 193
+ 12493 193
= 12746 12747
imp 61 12748
all 12749
+ 12499 0
= 10644 12751
ind 61
= 10648 1
+ 12505 0
= 1 12755
add0 12499
law 12757
refl 12751
law 12759
subst 12756 12751 12499 12758 12760
subst 10494 12499 12751 12761 12513
subst 12754 0 12751 12762 10652
mp 12752 12753 12763
* 168 6
= 12765 1
+ 9188 168
= 12767 1
+ 60 6
+ 69 5
+ 12770 168
= 12771 1
+ 60 5
s 12773
+ 12770 17
s 12775
= 12776 1
+ 12535 1
s 12778
+ 12537 5
s 12780
= 12781 1
+ 12535 193
+ 12537 6
= 12784 11697
refl 12783
law 12786
subst 12785 12535 12493 12546 12787
= 1 12784
addS 12535 1
law 12790
subst 12789 12783 12779 12791 12787
subst 12782 12783 12747 12788 12792
= 12776 193
+ 12770 1
+ 12551 5
= 12795 12796
+ 502 1
+ 12664 5
= 12798 12799
all 12800
spec 29 59 1057
spec 12801 1 12802
spec 12797 5 12803
refl 12774
law 12805
subst 12794 12773 12778 12804 12806
subst 12777 12779 12747 12793 12807
addS 60 5
law 12809
subst 12772 12774 12747 12808 12810
= 12767 11701
subst 12812 58 60 1057 10772
subst 12768 12769 12747 12811 12813
mulS 6 1
law 12815
subst 12766 10770 12747 12814 12816
intro 12817
gen 12818
mp 12750 12764 12819
gen 12820
mp 63 12745 12821
intro 12822
* 51 193
= 12824 193
imp 56 12825
all 12826
* 51 0
= 12828 0
ind 56
mul0 51
law 12831
mp 12829 12830 12832
* 51 6
= 12834 1
+ 55 51
+ 218 51
= 12837 1
+ 55 0
s 12839
+ 218 0
s 12841
= 12842 1
s 55
= 219 193
refl 12844
law 12846
subst 12845 55 1 1057 12847
= 12842 193
add0 55
law 12850
refl 12840
law 12852
subst 12849 12839 55 12851 12853
subst 12843 12844 193 12848 12854
addS 55 0
law 12856
subst 12838 12840 193 12855 12857
mulS 51 1
law 12859
subst 12835 12836 193 12858 12860
intro 12861
gen 12862
mp 12827 12833 12863
mp 57 12823 12864
intro 12865
= 6314 1
+ 12499 1
+ 12505 5
= 12869 1
= 12869 13
refl 12868
law 12872
subst 12871 12499 0 12510 12873
subst 12870 2 1 12479 12874
mulS 1 0
law 12876
subst 12867 12868 1 12875 12877
gen 12878
mp 54 12866 12879
intro 12880
* 0 193
= 12882 0
imp 49 12883
all 12884
* 0 0
= 12886 0
ind 49
mul0 0
law 12889
mp 12887 12888 12890
* 0 6
= 12892 1
+ 48 0
+ 12716 0
= 12895 1
add0 48
law 12897
subst 12896 48 0 1057 12898
mulS 0 1
law 12900
subst 12893 12894 0 12899 12901
intro 12902
gen 12903
mp 12885 12891 12904
mp 50 12881 12905
intro 12906
= 113 25
imp 12908 1662
= 128 8
= 127 5
imp 12910 12911
all 12912
spec 40 17 1057
spec 12913 5 12914
spec 12909 1 12915
= 135 1
= 11757 1
spec 14 5 8960
subst 12918 13 8 12919 1057
subst 12917 42 8 12920 11793
mp 36 12916 12921
intro 12922
gen 12923
gen 12924
gen 12925
mp 47 12907 12926
intro 12927
+ 17 193
= 12929 11695
imp 12930 37
imp 38 12931
all 12932
= 8932 8964
imp 12934 104
ind 38
subst 12459 8964 1 8968 1057
subst 1137 8932 1 12937 11714
intro 12938
mp 12935 12936 12939
= 11752 9
inj 25 8
law 12942
+ 112 6
= 12944 1
subst 12945 11695 9 12698 1057
= 1 12944
addS 17 1
law 12948
refl 12929
law 12950
subst 12947 12929 11752 12949 12951
subst 11755 12929 9 12946 12952
mp 12941 12943 12953
mp 36 1057 12954
intro 12955
intro 12956
gen 12957
mp 12933 12940 12958
gen 12959
gen 12960
mp 41 12928 12961
intro 12962
+ 112 18
= 12964 1
+ 12574 5
= 12966 1
+ 6272 1
+ 17 112
+ 12969 1
= 12970 7022
spec 6220 17 6221
spec 12971 1 12972
= 12966 13
spec 3991 5 3992
refl 19
law 12976
subst 12974 18 6272 12975 12977
subst 12967 12968 31 12973 12978
= 1 12966
+ 12574 1
= 12981 7021
spec 7046 5 7047
spec 12982 1 12983
subst 12980 19 20 12984 12977
subst 12965 19 31 12979 12985
gen 12986
gen 12987
gen 12988
mp 35 12963 12989
intro 12990
+ 17 13
+ 135 17
= 1 12993
spec 7046 1 7047
spec 6219 5 12995
refl 26
law 12997
subst 12994 26 12992 12996 12998
= 12964 113
refl 20
law 13001
subst 13000 8 13 6530 13002
subst 12965 12992 26 12999 13003
subst 12967 20 26 13004 12984
gen 13005
gen 13006
gen 13007
mp 30 12991 13008
intro 13009
+ 18 193
+ 17 11695
= 13011 13012
imp 21 13013
all 13014
+ 8 0
+ 5 8964
= 13016 13017
ind 21
+ 18 0
= 13020 1
= 18 25
= 1 8932
refl 8964
law 13024
subst 13023 8964 1 8968 13025
refl 8
law 13027
subst 13022 1 8964 13026 13028
add0 8
law 13030
subst 13021 8 13017 13029 13031
mp 13018 13019 13032
+ 12574 6
= 13034 1
s 19
s 12966
= 13037 1
s 20
s 12964
= 13040 1
+ 17 9
+ 112 12649
= 13043 113
= 1 11709
subst 13045 11695 9 12698 11725
refl 13042
law 13047
subst 13044 9 11695 13046 13048
= 1 13043
addS 17 8
law 13051
subst 13050 13042 13039 13052 13048
subst 13041 13042 13012 13049 13053
= 13037 193
refl 13036
law 13056
subst 13055 19 20 1057 13057
subst 13038 13039 13012 13054 13058
addS 18 1
law 13060
subst 13035 13036 13012 13059 13061
intro 13062
gen 13063
mp 13015 13033 13064
gen 13065
gen 13066
mp 24 13010 13067
intro 13068
= 11695 8902
imp 14 13070
all 13071
= 8964 2
ind 14
+ 0 5
= 1 13075
refl 2
law 13077
subst 13076 2 1 12479 13078
subst 12457 1 2 13079 8968
mp 13073 13074 13080
= 12649 1
s 13
= 1 8905
spec 11 1 1057
spec 10 5 13085
subst 13084 8902 13083 13086 8980
= 12649 193
refl 9
law 13089
subst 13088 8 13 1057 13090
subst 13082 13083 8902 13087 13091
subst 11710 9 8902 13092 12698
intro 13093
gen 13094
mp 13072 13081 13095
gen 13096
mp 16 13069 13097
intro 13098
+ 6 193
s 11695
= 13100 13101
imp 10 13102
all 13103
+ 193 0
= 13105 8965
ind 10
+ 6 0
= 13108 1
subst 11646 1 8964 13026 11671
add0 193
law 13111
subst 13109 193 8965 13110 13112
mp 13106 13107 13113
+ 168 6
= 13115 1
s 7
s 8908
= 13118 1
s 9
s 12649
= 13121 193
refl 13120
law 13123
subst 13122 9 11695 13046 13124
= 13118 193
refl 13117
law 13127
subst 13126 7 9 1057 13128
subst 13119 13120 13101 13125 13129
addS 6 1
law 13131
subst 13116 13117 13101 13130 13132
intro 13133
gen 13134
mp 13104 13114 13135
gen 13136
mp 12 13099 13137
intro 13138
+ 0 193
= 13140 193
imp 3 13141
all 13142
+ 0 0
= 13144 0
ind 3
add0 0
law 13147
mp 13145 13146 13148
+ 0 6
= 13150 1
s 2
s 13075
= 13153 193
refl 13152
law 13155
subst 13154 2 1 1057 13156
addS 0 1
law 13158
subst 13151 13152 193 13157 13159
intro 13160
gen 13161
mp 13143 13149 13162
mp 4 13139 13163"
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
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n2 = n3)))))))) :=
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
