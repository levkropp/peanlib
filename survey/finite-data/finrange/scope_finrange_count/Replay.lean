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
= 25 0
imp 82 10
all 83
imp 84 10
z
s 86
+ 87 2
* 87 4
s 89
= 88 90
imp 91 10
all 92
imp 93 10
v n5
* 2 90
+ 96 86
= 95 97
imp 98 10
all 99
imp 100 10
imp 101 10
imp 94 102
imp 103 10
* 1 4
s 105
= 32 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 6
= 95 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
= 25 95
imp 120 10
all 121
imp 122 10
* 24 26
s 124
= 32 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 6
= 33 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
= 6 0
s 31
+ 140 2
s 24
* 142 26
s 143
= 141 144
imp 145 10
all 146
imp 147 10
* 2 144
+ 149 31
= 33 150
imp 151 10
all 152
imp 153 10
imp 154 10
imp 148 155
imp 156 10
imp 139 157
imp 139 10
= 32 144
imp 160 10
all 161
imp 162 10
+ 149 6
= 33 164
imp 165 10
all 166
imp 167 10
imp 168 10
imp 163 169
imp 170 10
imp 159 171
imp 172 10
imp 158 173
imp 174 10
imp 138 175
imp 123 176
all 177
all 178
= 2 87
imp 179 180
imp 119 181
imp 104 182
imp 85 183
all 184
all 185
all 186
all 187
all 188
imp 189 10
imp 81 190
imp 191 10"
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
= 169 112
imp 717 89
all 718
imp 719 89
* 51 127
s 721
= 216 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 0
= 364 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
= 5 112
s 6
+ 737 1
s 168
* 739 512
s 740
= 738 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 6
= 519 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 736 754
imp 736 89
= 7 741
imp 757 89
all 758
imp 759 89
+ 746 5
= 519 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 760 766
imp 767 89
imp 756 768
imp 769 89
imp 755 770
imp 771 89
imp 528 772
imp 511 773
all 774
all 775
= 1 51
imp 776 777
imp 624 778
imp 735 779
imp 720 780
all 781
all 782
all 783
all 784
all 785
hyp
mp 716 787 787
mp 786 788 787
intro 789
intro 790
= 665 5
imp 792 89
all 793
imp 794 89
s 51
+ 796 1
* 6 364
s 798
= 797 799
imp 800 89
all 801
imp 802 89
* 1 799
+ 804 51
= 512 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 803 810
imp 811 89
imp 795 812
= 216 799
imp 814 89
all 815
imp 816 89
+ 804 0
= 512 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 817 823
imp 824 89
imp 264 825
imp 826 89
imp 813 827
imp 828 89
imp 363 829
all 830
= 797 428
imp 832 89
all 833
imp 834 89
+ 461 51
= 364 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 835 841
imp 842 89
* 561 364
s 844
= 169 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 17
= 512 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
= 7 845
imp 859 89
all 860
imp 861 89
+ 850 5
= 512 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 862 868
imp 869 89
imp 870 104
imp 858 871
* 563 512
s 873
= 169 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 17
= 519 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
= 7 874
imp 888 89
all 889
imp 890 89
+ 879 5
= 519 892
imp 893 89
all 894
imp 895 89
imp 896 89
imp 891 897
imp 898 89
imp 899 104
imp 887 900
all 901
* 283 519
s 903
= 169 904
imp 905 89
all 906
imp 907 89
* 1 904
+ 909 17
= 690 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
= 7 904
imp 918 89
all 919
imp 920 89
+ 909 5
= 690 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 921 927
imp 928 89
imp 929 104
imp 917 930
all 931
all 932
v n9
= 934 462
imp 935 89
all 936
imp 937 89
imp 938 89
imp 460 939
imp 940 89
= 934 617
imp 942 89
all 943
imp 944 89
imp 945 89
imp 616 946
imp 947 89
imp 948 104
imp 941 949
all 950
all 951
all 952
spec 630 127 787
spec 953 112 954
spec 933 17 955
spec 902 1 956
spec 872 51 957
mp 624 958 787
imp 720 843
= 216 428
imp 961 89
all 962
imp 963 89
+ 461 0
= 364 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
imp 117 972
imp 973 89
imp 960 974
= 113 112
imp 976 89
all 977
imp 978 89
spec 830 17 787
spec 92 17 787
mp 979 980 981
mp 960 787 787
intro 983
intro 984
mp 975 982 985
intro 986
dne 987
mp 720 988 787
mp 843 959 989
intro 990
= 7 127
imp 992 89
all 993
imp 994 89
= 665 6
imp 996 89
all 997
imp 998 89
* 737 364
s 1000
= 797 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 51
= 512 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
imp 999 1014
= 216 1001
imp 1016 89
all 1017
imp 1018 89
+ 1006 0
= 512 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
imp 423 1027
imp 1028 89
imp 1015 1029
imp 1030 89
imp 995 1031
imp 830 1032
all 1033
= 2 112
imp 1035 89
all 1036
imp 1037 89
= 169 0
imp 1039 89
all 1040
imp 1041 89
= 797 722
imp 1043 89
all 1044
imp 1045 89
+ 727 51
= 364 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1046 1052
imp 1053 89
imp 1042 1054
= 2 17
imp 1056 89
all 1057
imp 1058 89
imp 1059 735
imp 1060 89
imp 1055 1061
imp 1062 89
imp 1038 1063
ind 830
= 169 17
imp 1066 89
all 1067
imp 1068 89
spec 181 5 787
= 665 0
imp 1071 89
all 1072
imp 1073 89
imp 97 795
imp 1074 1075
= 562 17
imp 1077 89
all 1078
imp 1079 89
= 562 5
imp 1081 89
all 1082
imp 1083 89
imp 108 1084
imp 1080 1085
all 1086
spec 125 6 787
spec 1087 0 1088
spec 1076 5 1089
mp 1042 1090 787
spec 97 5 787
mp 1059 1091 1092
mp 1069 1070 1093
intro 1094
dne 1095
intro 1096
mp 1055 787 1097
intro 787
mp 1060 1098 1099
intro 1100
intro 1101
mp 1064 1065 1102
= 1 17
imp 1104 89
s 796
+ 1106 1
= 1107 1001
imp 1108 89
all 1109
imp 1110 89
+ 1006 796
= 512 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1111 1117
imp 1118 89
imp 1104 1119
imp 1105 1014
imp 1121 89
imp 1120 1122
= 5 127
* 739 519
s 1125
= 738 1126
imp 1127 89
all 1128
imp 1129 89
* 1 1126
+ 1131 6
= 690 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1130 1137
imp 1138 89
imp 1124 1139
imp 1124 89
= 7 1126
imp 1142 89
all 1143
imp 1144 89
+ 1131 5
= 690 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
imp 1141 1153
imp 1154 89
imp 1140 1155
imp 1156 89
imp 699 1157
imp 683 1158
all 1159
spec 1160 1 787
spec 774 51 1161
mp 995 1162 787
= 25 168
imp 1164 89
all 1165
imp 1166 89
imp 186 108
imp 1167 1168
spec 125 1 787
spec 124 193 1170
spec 1169 112 1171
spec 102 1 787
mp 102 1172 1173
mp 995 1174 787
mp 363 787 1175
mp 813 787 787
intro 1177
intro 1178
mp 828 1176 1179
intro 1180
dne 1181
= 17 1
imp 1183 89
= 112 1
imp 1185 89
imp 1186 1084
imp 635 1187
spec 210 17 787
spec 1188 1 1189
= 562 6
imp 1191 89
all 1192
imp 1193 89
imp 1194 635
spec 252 17 787
spec 1195 1 1196
mp 999 1197 787
mp 121 1190 1198
= 1 112
refl 17
law 1201
subst 1200 17 1 787 1202
mp 1104 787 1203
intro 1204
mp 1184 1199 1205
mp 795 1182 1206
mp 812 1163 1207
mp 1121 787 787
intro 1209
intro 1210
mp 1123 1208 1211
intro 1212
dne 1213
mp 1105 1214 787
mp 1014 787 1215
intro 1216
imp 1104 1014
imp 1105 1027
imp 1219 89
imp 1218 1220
spec 774 0 1161
mp 995 1222 787
mp 826 787 787
intro 1224
intro 1225
mp 828 1176 1226
intro 1227
dne 1228
spec 110 1 787
spec 109 17 1230
mp 1104 1231 787
mp 264 1229 1232
mp 825 1223 1233
mp 1218 787 787
intro 1235
intro 1236
mp 1221 1234 1237
intro 1238
dne 1239
mp 1104 1240 787
mp 1014 787 1241
intro 1242
mp 1105 1217 1243
intro 1244
dne 1245
intro 1246
mp 1015 787 1247
spec 1169 17 1171
mp 102 1249 1173
mp 423 1250 787
mp 264 1229 1251
mp 825 1223 1252
mp 1219 787 787
intro 1254
intro 1255
mp 1221 1253 1256
intro 1257
dne 1258
spec 189 1 787
spec 188 17 1260
mp 423 1261 787
mp 1105 1259 1262
intro 1263
mp 1028 1248 1264
intro 1265
intro 1266
intro 1267
gen 1268
mp 1034 1103 1269
mp 831 991 1270
intro 1271
intro 1272
intro 1273
intro 1274
gen 1275
gen 1276
gen 1277
gen 1278
gen 1279
mp 786 791 1280
intro 1281
imp 363 268
imp 229 1283
all 1284
+ 364 17
+ 1286 1
= 1287 5
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1285 1292
imp 1293 89
imp 1294 89
imp 229 1295
imp 1296 89
imp 1297 89
all 1298
+ 512 112
+ 1300 1
= 1301 5
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 271 1306
imp 1307 89
imp 1308 89
imp 229 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
spec 281 113 787
spec 1314 5 1315
* 563 5
s 1317
= 562 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 127
= 17 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
= 169 519
imp 1332 89
all 1333
imp 1334 89
* 168 690
s 1336
= 7 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 5
= 934 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
imp 1350 325
imp 1335 1351
all 1352
all 1353
imp 1354 89
imp 1331 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 699 650
imp 683 1364
all 1365
all 1366
imp 1367 89
all 1368
+ 364 1
= 1370 5
imp 1371 89
all 1372
imp 1373 89
= 8 364
imp 1375 89
all 1376
imp 1377 89
imp 1378 268
imp 229 1379
all 1380
+ 512 1
= 1382 5
imp 1383 89
all 1384
imp 1385 89
imp 1350 650
imp 1335 1387
all 1388
all 1389
imp 1390 89
all 1391
imp 1392 89
imp 1386 1393
imp 1381 1394
imp 229 1395
+ 519 1
= 1397 5
imp 1398 89
all 1399
imp 1400 89
* 168 934
s 1402
= 7 1403
imp 1404 89
all 1405
imp 1406 89
v n10
* 1 1403
+ 1409 5
= 1408 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1407 1415
imp 1416 89
imp 1417 650
imp 511 1418
all 1419
all 1420
imp 1421 89
all 1422
imp 1423 89
imp 1401 1424
imp 271 1425
imp 229 1426
all 1427
+ 690 1
= 1429 5
imp 1430 89
all 1431
imp 1432 89
v n11
= 1434 521
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 518 1439
imp 1440 89
imp 1441 650
imp 511 1442
all 1443
all 1444
imp 1445 89
all 1446
imp 1447 89
imp 1433 1448
imp 271 1449
imp 229 1450
all 1451
all 1452
spec 663 127 787
spec 1453 112 1454
spec 1428 17 1455
spec 1396 1 1456
mp 229 1457 787
mp 1285 1458 787
= 1370 1286
imp 1460 89
all 1461
imp 1462 89
= 1382 1300
imp 1464 89
all 1465
imp 1466 89
imp 1305 1386
imp 1467 1468
= 1397 17
imp 1470 89
all 1471
imp 1472 89
imp 108 1401
imp 1473 1474
all 1475
+ 127 5
spec 125 127 787
spec 1476 1477 1478
spec 1469 1 1479
= 1477 1477
spec 1461 5 787
refl 1477
law 1483
mp 1481 1482 1484
intro 1485
mp 1463 1480 1486
mp 1291 1487 787
mp 1374 1459 1488
+ 563 1
s 512
* 1491 5
s 1492
= 1490 1493
imp 1494 89
all 1495
imp 1496 89
* 1 1493
+ 1498 364
= 17 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1497 1504
imp 1505 89
= 169 690
imp 1507 89
all 1508
imp 1509 89
imp 1417 325
imp 1510 1511
all 1512
all 1513
imp 1514 89
imp 1506 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
* 563 112
s 1524
= 562 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 127
= 5 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
= 7 381
imp 1539 89
all 1540
imp 1541 89
* 1 381
+ 1543 5
= 127 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
= 112 1544
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1542 1556
imp 1557 89
imp 1551 1558
imp 1335 1559
all 1560
all 1561
imp 1562 89
imp 1538 1563
imp 1564 89
imp 1565 89
all 1566
imp 1378 416
imp 229 1568
all 1569
= 8 512
imp 1571 89
all 1572
imp 1573 89
imp 1574 497
imp 229 1575
all 1576
* 1491 127
s 1578
= 169 1579
imp 1580 89
all 1581
imp 1582 89
* 1 1579
+ 1584 17
= 5 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1583 1590
imp 1591 89
= 364 521
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 518 1597
imp 1598 89
imp 1599 535
imp 1510 1600
all 1601
all 1602
imp 1603 89
imp 1592 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 264 1609
imp 1577 1610
imp 493 1611
imp 264 368
imp 229 1613
all 1614
= 169 384
imp 1616 89
all 1617
imp 1618 89
* 1 384
+ 1620 17
= 5 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
= 512 692
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 689 1633
imp 1634 89
= 112 692
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 689 1640
imp 1641 89
imp 1635 1642
imp 511 1643
all 1644
all 1645
imp 1646 89
imp 1628 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 363 1652
imp 1615 1653
imp 359 1654
all 1655
spec 551 1 787
spec 550 5 1657
spec 1656 112 1658
spec 1612 17 1659
mp 225 1660 787
mp 1570 1661 787
= 1301 17
imp 1663 89
all 1664
imp 1665 89
= 113 1300
imp 1667 89
all 1668
imp 1669 89
+ 519 127
= 128 1671
imp 1672 89
all 1673
imp 1674 89
+ 1671 1
= 1676 5
imp 1677 89
all 1678
imp 1679 89
imp 1680 635
imp 1675 1681
= 1370 17
imp 1683 89
all 1684
imp 1685 89
imp 108 1374
imp 1686 1687
all 1688
spec 125 17 787
spec 1689 1286 1690
spec 1682 5 1691
+ 17 364
= 1693 1286
spec 1668 364 787
+ 1 112
= 113 1696
spec 15 17 787
spec 1697 364 1698
mp 1694 1695 1699
intro 1700
mp 1670 1692 1701
mp 1666 1702 787
mp 117 1662 1703
+ 1491 1
s 519
* 1706 5
s 1707
= 1705 1708
imp 1709 89
all 1710
imp 1711 89
* 1 1708
+ 1713 512
= 17 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1712 1719
imp 1720 89
= 169 934
imp 1722 89
all 1723
imp 1724 89
* 168 1408
s 1726
= 7 1727
imp 1728 89
all 1729
imp 1730 89
* 1 1727
+ 1732 5
= 1434 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1731 1738
imp 1739 89
imp 1740 325
imp 1725 1741
all 1742
all 1743
imp 1744 89
imp 1721 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
spec 1751 1 787
imp 1350 1558
imp 1335 1755
all 1756
all 1757
imp 1758 89
imp 1538 1759
imp 1760 89
spec 1518 17 787
mp 1538 787 787
= 665 690
imp 1764 89
all 1765
imp 1766 89
* 283 512
s 1768
= 7 1769
imp 1770 89
all 1771
imp 1772 89
* 1 1769
+ 1774 5
= 364 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1773 1780
imp 1781 89
= 127 1775
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1773 1787
imp 1788 89
imp 1782 1789
imp 1767 1790
= 364 692
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 689 1796
imp 1797 89
imp 1635 1798
imp 1725 1799
all 1800
spec 1801 5 787
spec 1791 1 1802
mp 1335 1803 787
* 283 934
s 1805
= 7 1806
imp 1807 89
all 1808
imp 1809 89
* 1 1806
+ 1811 5
= 1408 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1810 1817
imp 1818 89
imp 1819 1782
imp 1767 1820
imp 1740 1635
imp 1725 1822
all 1823
spec 1824 5 787
spec 1821 1 1825
mp 1335 1826 787
mp 1350 1827 787
mp 1551 1804 1828
intro 1829
intro 1830
gen 1831
gen 1832
mp 1758 1763 1833
intro 1834
mp 1761 1762 1835
intro 1836
mp 1520 1754 1837
intro 1838
intro 1839
mp 1562 787 787
intro 1841
intro 1842
mp 1564 787 1843
intro 1844
dne 1845
mp 1562 1840 1846
intro 1847
intro 1763
intro 1849
mp 1564 787 1850
intro 1851
dne 1852
mp 1538 1848 1853
intro 1854
mp 1565 1855 787
mp 1753 787 1856
intro 1857
gen 1858
mp 1567 1704 1859
intro 1860
dne 1861
mp 1523 787 1862
intro 1863
gen 1864
mp 1369 1489 1865
intro 1866
dne 1867
intro 1868
mp 1291 787 787
intro 1870
intro 1871
mp 1293 787 1872
intro 1873
dne 1874
mp 1291 1869 1875
intro 1876
mp 1285 787 787
intro 1878
intro 1879
mp 1293 787 1880
intro 1881
dne 1882
mp 1285 1877 1883
intro 1884
mp 1294 787 787
intro 1886
intro 1887
mp 1296 787 1888
intro 1889
dne 1890
mp 1294 1885 1891
intro 1892
mp 229 787 787
intro 1894
intro 1895
mp 1296 787 1896
intro 1897
dne 1898
mp 229 1893 1899
intro 1900
mp 1297 1901 787
mp 1363 787 1902
intro 1903
gen 1904
mp 1299 1316 1905
intro 1906
dne 1907
gen 1908
gen 1909
gen 1910
gen 1911
mp 716 1282 1912
intro 1913
= 169 127
imp 1915 89
all 1916
imp 1917 89
imp 699 1558
imp 1918 1919
all 1920
all 1921
imp 1922 89
all 1923
imp 1924 89
imp 264 1925
all 1926
= 25 17
imp 1928 89
all 1929
imp 1930 89
spec 1926 5 787
spec 92 5 787
mp 1931 1932 1933
intro 1934
= 169 561
imp 1936 89
all 1937
imp 1938 89
imp 1939 1919
all 1940
all 1941
imp 1942 89
all 1943
imp 1944 89
imp 423 1945
imp 1926 1946
all 1947
imp 1042 651
all 1949
all 1950
imp 1951 89
all 1952
imp 1953 89
imp 1059 1954
ind 1926
= 512 1544
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
imp 1542 1961
imp 1962 89
= 0 318
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 307 1968
imp 1969 89
imp 1963 1970
imp 1042 1971
all 1972
all 1973
spec 1952 0 787
intro 1097
gen 1976
gen 1977
mp 1974 1975 1978
intro 1979
intro 1980
mp 1955 1956 1981
mp 264 787 787
= 169 563
imp 1984 89
all 1985
imp 1986 89
imp 1350 535
imp 1987 1988
all 1989
all 1990
imp 1991 89
all 1992
imp 1993 89
= 519 1775
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1773 1999
imp 2000 89
imp 2001 89
all 2002
imp 699 89
all 2004
imp 2005 89
= 934 318
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 307 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
all 2016
spec 335 364 787
spec 2017 127 2018
spec 2006 5 2019
= 169 1491
imp 2021 89
all 2022
imp 2023 89
imp 1417 1642
imp 2024 2025
all 2026
all 2027
imp 2028 89
all 2029
imp 2030 89
= 5 851
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 849 2036
imp 2037 89
imp 1798 1642
imp 683 2039
all 2040
all 2041
imp 2042 89
imp 2038 2043
imp 2044 89
imp 2045 89
all 2046
= 216 364
imp 2048 89
all 2049
imp 2050 89
= 59 512
imp 2052 89
all 2053
imp 2054 89
imp 1378 2055
imp 229 2056
all 2057
= 5 880
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 878 2063
imp 2064 89
= 512 1343
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 1341 2070
imp 2071 89
= 112 1343
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 1341 2077
imp 2078 89
imp 2072 2079
imp 1335 2080
all 2081
all 2082
imp 2083 89
imp 2065 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 1378 2089
imp 2058 2090
imp 2051 2091
= 216 512
imp 2093 89
all 2094
imp 2095 89
= 59 519
imp 2097 89
all 2098
imp 2099 89
imp 264 2100
imp 229 2101
all 2102
= 5 910
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 908 2108
imp 2109 89
= 519 1410
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 1407 2115
imp 2116 89
= 112 1410
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 1407 2122
imp 2123 89
imp 2117 2124
imp 511 2125
all 2126
all 2127
imp 2128 89
imp 2110 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 1574 2134
imp 2103 2135
imp 2096 2136
all 2137
= 690 521
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 518 2143
imp 2144 89
imp 2145 535
imp 511 2146
all 2147
all 2148
imp 2149 89
imp 507 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 264 2155
imp 500 2156
imp 493 2157
all 2158
all 2159
spec 551 5 787
spec 2160 112 2161
spec 2138 17 2162
spec 2092 1 2163
mp 359 2164 787
= 8 519
imp 2166 89
all 2167
imp 2168 89
imp 2169 2055
imp 229 2170
spec 2171 1 787
mp 229 2172 787
= 128 512
imp 2174 89
all 2175
imp 2176 89
= 25 364
imp 2178 89
all 2179
imp 2180 89
imp 1374 108
imp 2181 2182
spec 124 112 1170
spec 2183 364 2184
mp 363 2185 787
mp 2177 2186 787
mp 1574 2173 2187
intro 2188
intro 2189
gen 2190
mp 371 2165 2191
= 1397 127
imp 2193 89
all 2194
imp 2195 89
= 25 690
imp 2197 89
all 2198
imp 2199 89
imp 1433 108
imp 2200 2201
spec 124 512 1170
spec 2202 112 2203
* 561 519
s 2205
= 7 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 5
= 690 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
= 8 690
imp 2220 89
all 2221
imp 2222 89
imp 2219 2223
= 8 934
imp 2225 89
all 2226
imp 2227 89
imp 1350 2228
all 2229
= 1408 318
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 307 2235
imp 2236 89
= 8 1408
imp 2238 89
all 2239
imp 2240 89
imp 2237 2241
all 2242
all 2243
spec 556 512 787
spec 2244 364 2245
spec 2230 17 2246
spec 2224 1 2247
mp 2001 2248 787
mp 2169 2204 2249
mp 2196 2250 787
mp 363 2192 2251
= 169 1706
imp 2253 89
all 2254
imp 2255 89
imp 1740 2079
imp 2256 2257
all 2258
all 2259
imp 2260 89
all 2261
imp 2262 89
spec 2261 1 787
= 5 364
imp 2265 89
= 665 519
imp 2267 89
all 2268
imp 2269 89
* 283 690
s 2271
= 7 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 5
= 512 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
= 127 2278
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2276 2290
imp 2291 89
imp 2285 2292
imp 2270 2293
= 364 1410
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 1407 2299
imp 2300 89
imp 2117 2301
imp 1510 2302
all 2303
spec 2304 5 787
spec 2294 1 2305
mp 683 2306 787
* 283 1408
s 2308
= 7 2309
imp 2310 89
all 2311
imp 2312 89
* 1 2309
+ 2314 5
= 1434 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2313 2320
imp 2321 89
imp 2322 2285
imp 2270 2323
* 168 1434
s 2325
= 7 2326
imp 2327 89
all 2328
imp 2329 89
v n12
* 1 2326
+ 2332 5
= 2331 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2330 2338
imp 2339 89
imp 2340 2117
imp 1510 2341
all 2342
spec 2343 5 787
spec 2324 1 2344
mp 683 2345 787
mp 1417 2346 787
mp 1798 2307 2347
intro 2348
= 25 512
imp 2350 89
all 2351
imp 2352 89
imp 1184 795
imp 121 2354
spec 210 5 787
spec 2355 364 2356
imp 999 121
spec 252 5 787
spec 2358 364 2359
mp 2024 2360 787
mp 2353 2357 2361
mp 2266 2362 787
mp 683 2349 2363
mp 1642 787 2364
intro 2365
* 6 690
s 2367
= 169 2368
imp 2369 89
all 2370
imp 2371 89
* 1 2368
+ 2373 17
= 127 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2372 2379
imp 2380 89
refl 5
law 2382
subst 1104 5 364 787 2383
* 1491 934
s 2385
= 7 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 5
= 1408 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
* 1706 690
s 2400
= 7 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 5
= 127 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
= 562 2386
imp 2415 89
all 2416
imp 2417 89
+ 2391 127
= 1408 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2418 2424
imp 2425 89
* 1706 1408
s 2427
= 1490 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 364
= 1434 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
= 7 2428
imp 2442 89
all 2443
imp 2444 89
+ 2433 5
= 1434 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2445 2451
imp 2452 89
= 127 1
imp 2453 2454
imp 2441 2455
s 690
* 2457 1434
s 2458
= 169 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 17
= 2331 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
= 7 2459
imp 2473 89
all 2474
imp 2475 89
+ 2464 5
= 2331 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 2484 104
imp 2472 2485
all 2486
* 283 2331
s 2488
= 169 2489
imp 2490 89
all 2491
imp 2492 89
v n13
* 1 2489
+ 2495 17
= 2494 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2493 2501
imp 2502 89
= 7 2489
imp 2504 89
all 2505
imp 2506 89
+ 2495 5
= 2494 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2507 2513
imp 2514 89
imp 2515 104
imp 2503 2516
all 2517
all 2518
v n14
= 2520 462
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 460 2525
imp 2526 89
= 2520 617
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 616 2532
imp 2533 89
imp 2534 104
imp 2527 2535
all 2536
all 2537
all 2538
spec 630 934 787
spec 2539 690 2540
spec 2519 364 2541
spec 2487 112 2542
spec 2456 1 2543
mp 2426 2544 787
mp 2399 2545 787
subst 2414 112 1 2546 787
intro 2547
* 6 1408
s 2549
= 169 2550
imp 2551 89
all 2552
imp 2553 89
* 1 2550
+ 2555 17
= 1434 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2554 2561
imp 2562 89
= 1 512
refl 364
law 2565
subst 2564 364 5 2384 2566
subst 2563 5 364 2567 787
mp 2399 2548 2568
subst 2381 364 5 2384 2569
mp 1642 787 2570
intro 2571
mp 2266 2366 2572
intro 2573
dne 2574
intro 2575
intro 2576
gen 2577
gen 2578
mp 2028 2264 2579
intro 2580
intro 2581
mp 2042 787 787
intro 2583
intro 2584
mp 2044 787 2585
intro 2586
dne 2587
mp 2042 2582 2588
intro 2589
mp 2038 787 787
intro 2591
intro 2592
mp 2044 787 2593
intro 2594
dne 2595
mp 2038 2590 2596
intro 2597
mp 2045 2598 787
mp 2263 787 2599
intro 2600
gen 2601
mp 2047 2252 2602
intro 2603
dne 2604
mp 2031 787 2605
intro 2606
gen 2607
mp 2003 2020 2608
intro 2609
dne 2610
mp 1994 787 2611
intro 2612
gen 2613
mp 1924 1983 2614
intro 2615
dne 2616
intro 2617
mp 264 2618 1251
intro 2619
intro 2620
gen 2621
mp 1948 1982 2622
mp 1927 1935 2623
intro 2624
intro 2625
intro 2626
gen 2627
gen 2628
gen 2629
gen 2630
mp 664 1914 2631
intro 2632
+ 470 5
= 2634 364
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 616 2639
imp 2640 89
+ 470 17
= 2642 364
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 460 2647
imp 2648 89
= 665 845
imp 2650 89
all 2651
imp 2652 89
* 845 1
+ 2654 112
= 2655 512
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2653 2660
imp 2661 89
+ 2654 5
= 2663 512
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 862 2668
imp 2669 89
imp 2670 1183
imp 2662 2671
* 874 1
+ 2673 17
= 2674 519
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 878 2679
imp 2680 89
+ 2673 5
= 2682 519
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 891 2687
imp 2688 89
imp 2689 104
imp 2681 2690
all 2691
= 587 690
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 586 2697
imp 2698 89
= 289 690
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 287 2704
imp 2705 89
imp 2706 104
imp 2699 2707
all 2708
all 2709
spec 606 127 787
spec 2710 302 2711
spec 2692 5 2712
spec 2672 1 2713
imp 870 2670
* 514 1
+ 2716 5
= 2717 519
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 518 2722
imp 2723 89
imp 528 2724
all 2725
= 690 318
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 307 2731
imp 2732 89
= 309 690
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 307 2738
imp 2739 89
imp 2733 2740
all 2741
all 2742
spec 611 127 787
spec 2743 112 2744
spec 2726 17 2745
spec 2715 5 2746
mp 469 2747 787
mp 2649 2714 2748
spec 2715 1 2746
mp 624 2750 787
mp 2641 2749 2751
intro 2752
intro 2753
gen 2754
gen 2755
gen 2756
gen 2757
gen 2758
mp 631 2633 2759
intro 2760
mp 307 787 787
intro 2762
intro 2763
mp 324 787 2764
intro 2765
dne 2766
mp 307 787 2767
mp 322 787 787
intro 2769
intro 2770
mp 324 787 2771
intro 2772
dne 2773
spec 2644 1 787
* 428 5
+ 2776 17
= 2777 1
= 1 364
refl 127
law 2780
subst 2779 127 318 787 2781
= 2777 42
= 470 461
spec 66 303 787
spec 2784 1 2785
refl 309
law 2787
subst 2783 308 317 2786 2788
subst 2778 318 127 2782 2789
mp 310 2775 2790
intro 2791
mp 2646 787 2792
intro 2793
gen 2794
mp 321 2774 2795
intro 2796
dne 2797
mp 313 2768 2798
intro 2799
intro 2800
gen 2801
gen 2802
gen 2803
gen 2804
mp 612 2761 2805
intro 2806
imp 573 89
all 2808
= 112 17
+ 568 17
= 569 2811
+ 1 127
= 2813 1696
= 127 112
imp 2814 2815
+ 1 364
= 2817 13
= 364 5
imp 2818 2819
all 2820
spec 46 112 787
spec 2821 17 2822
spec 2816 568 2823
* 563 17
+ 2825 127
= 2826 1
= 512 1
* 563 1
+ 2829 112
+ 2825 112
= 2830 2831
= 1 5
imp 264 1183
imp 121 2834
spec 214 5 787
spec 2835 1 2836
= 665 563
imp 2838 89
all 2839
imp 2840 89
= 562 1491
imp 2842 89
all 2843
imp 2844 89
+ 1317 112
= 2846 512
+ 2829 127
= 2848 512
imp 2849 204
imp 2847 2850
imp 2845 2851
= 1490 1706
imp 2853 89
all 2854
imp 2855 89
+ 1492 127
= 2857 519
* 1491 1
+ 2859 364
= 2860 519
imp 2861 204
imp 2858 2862
imp 2856 2863
all 2864
= 1705 2457
imp 2866 89
all 2867
imp 2868 89
+ 1707 364
= 2870 690
* 1706 1
+ 2872 17
= 2873 690
imp 2874 204
imp 2871 2875
imp 2869 2876
all 2877
all 2878
s 934
= 562 2880
imp 2881 89
all 2882
imp 2883 89
* 2457 5
+ 2885 112
= 2886 934
* 2457 1
+ 2888 17
= 2889 934
imp 2890 204
imp 2887 2891
imp 2884 2892
all 2893
all 2894
all 2895
= 569 1408
= 572 1408
imp 2898 204
imp 2897 2899
imp 567 2900
all 2901
all 2902
all 2903
all 2904
spec 581 364 787
spec 2905 127 2906
spec 2896 17 2907
spec 2879 112 2908
spec 2865 1 2909
spec 2852 5 2910
mp 2841 2911 787
mp 573 2912 787
mp 570 2913 787
mp 108 2837 2914
= 1490 1491
imp 2916 89
all 2917
imp 2918 89
= 2826 512
= 2830 512
imp 2921 264
imp 2920 2922
imp 2919 2923
= 1705 1706
imp 2925 89
all 2926
imp 2927 89
+ 1492 364
= 2929 519
+ 2859 127
= 2931 519
imp 2932 204
imp 2930 2933
imp 2928 2934
all 2935
+ 1706 1
= 2937 2457
imp 2938 89
all 2939
imp 2940 89
+ 1707 512
= 2942 690
imp 2943 2875
imp 2941 2944
all 2945
all 2946
spec 2896 112 2907
spec 2947 17 2948
spec 2936 5 2949
spec 2924 1 2950
mp 567 2951 787
mp 570 2952 787
mp 573 2953 787
mp 204 2915 2954
subst 1104 5 1 2955 2383
refl 1
law 2957
subst 2833 1 5 2956 2958
refl 2811
law 2960
subst 2832 5 1 2959 2961
= 1 2846
refl 572
law 2964
subst 2963 572 364 787 2965
subst 2828 572 2811 2962 2966
subst 2827 364 2811 2967 787
mp 2812 2824 2968
mp 2810 787 2969
intro 2970
gen 2971
mp 2809 787 2972
intro 2973
dne 2974
mp 37 787 2975
intro 2976
gen 2977
mp 590 787 2978
intro 2979
dne 2980
intro 2981
mp 598 787 787
intro 2983
intro 2984
mp 600 787 2985
intro 2986
dne 2987
mp 598 2982 2988
intro 2989
mp 287 787 787
intro 2991
intro 2992
mp 600 787 2993
intro 2994
dne 2995
mp 287 2990 2996
intro 2997
mp 601 2998 787
intro 2999
mp 591 787 787
intro 3001
intro 3002
mp 593 787 3003
intro 3004
dne 3005
mp 591 3000 3006
intro 3007
mp 586 787 787
intro 3009
intro 3010
mp 593 787 3011
intro 3012
dne 3013
mp 586 3008 3014
intro 3015
mp 594 3016 787
intro 3017
intro 3018
gen 3019
gen 3020
gen 3021
gen 3022
mp 607 2807 3023
intro 3024
s 2826
+ 3026 1
= 3027 2826
imp 3028 89
all 3029
imp 3030 89
spec 181 569 787
+ 2846 1
= 3033 2826
imp 3034 89
all 3035
imp 3036 89
= 3027 2846
imp 3038 89
all 3039
imp 3040 89
* 1491 112
+ 3042 364
s 3043
+ 3044 1
* 1491 17
+ 3046 127
= 3045 3047
imp 3048 89
all 3049
imp 3050 89
+ 3047 1
= 3052 5
imp 3053 89
all 3054
imp 3055 89
= 3045 5
imp 3057 89
all 3058
imp 3059 89
imp 3056 3060
imp 3051 3061
* 1706 127
+ 3063 512
s 3064
+ 3065 1
= 3066 17
imp 3067 89
all 3068
imp 3069 89
= 3066 5
imp 3071 89
all 3072
imp 3073 89
imp 108 3074
imp 3070 3075
all 3076
s 569
spec 125 3078 787
spec 3077 572 3079
spec 3062 569 3080
+ 2825 563
+ 3082 1
= 3083 2846
imp 3084 89
all 3085
imp 3086 89
= 3027 3082
imp 3088 89
all 3089
imp 3090 89
+ 3042 1491
= 3045 3092
imp 3093 89
all 3094
imp 3095 89
+ 3092 1
= 3097 5
imp 3098 89
all 3099
imp 3100 89
imp 3101 3060
imp 3096 3102
+ 568 561
spec 3077 3104 3079
spec 3103 572 3105
+ 2825 561
+ 3107 1
= 3108 3082
imp 3109 89
all 3110
imp 3111 89
= 3027 3107
imp 3113 89
all 3114
imp 3115 89
+ 3042 563
= 3045 3117
imp 3118 89
all 3119
imp 3120 89
+ 3117 1
= 3122 5
imp 3123 89
all 3124
imp 3125 89
imp 3126 3060
imp 3121 3127
+ 568 283
spec 3077 3129 3079
spec 3128 3104 3130
= 3078 3129
= 3026 1
imp 3133 3060
spec 110 3078 787
spec 3134 3129 3135
= 1 3107
addS 568 112
law 3138
refl 3129
law 3140
subst 3137 3129 3078 3139 3141
mp 3132 3136 3142
mp 3116 3131 3143
+ 2825 1
= 3145 2825
imp 3146 89
all 3147
imp 3148 89
+ 3042 1
= 3150 3042
imp 3151 89
all 3152
imp 3153 89
= 1490 5
imp 3155 89
all 3156
imp 3157 89
+ 3042 5
= 3122 3159
imp 3160 89
all 3161
imp 3162 89
imp 3158 3163
imp 3154 3164
+ 3063 1
= 3166 3063
imp 3167 89
all 3168
imp 3169 89
+ 3063 17
+ 3171 1
+ 3063 5
= 3172 3173
imp 3174 89
all 3175
imp 3176 89
imp 108 3177
imp 3170 3178
all 3179
* 2457 364
+ 3181 1
= 3182 112
imp 3183 89
all 3184
imp 3185 89
+ 3181 17
+ 3187 1
= 3188 135
imp 3189 89
all 3190
imp 3191 89
imp 108 3192
imp 3186 3193
all 3194
all 3195
spec 144 568 787
spec 3196 568 3197
spec 3180 283 3198
spec 3165 561 3199
spec 92 568 787
mp 3149 3200 3201
mp 567 3202 787
mp 3112 3144 3203
mp 3091 3106 3204
+ 1317 1
= 3206 2846
imp 3207 89
all 3208
imp 3209 89
= 3083 1317
imp 3211 89
all 3212
imp 3213 89
= 3097 3046
imp 3215 89
all 3216
imp 3217 89
+ 3046 1
= 3219 5
imp 3220 89
all 3221
imp 3222 89
imp 3223 3101
imp 3218 3224
+ 3063 1706
+ 3226 1
= 3227 17
imp 3228 89
all 3229
imp 3230 89
= 3227 5
imp 3232 89
all 3233
imp 3234 89
imp 108 3235
imp 3231 3236
all 3237
spec 125 3104 787
spec 3238 571 3239
spec 3225 572 3240
* 563 168
+ 3242 1
= 3243 1317
imp 3244 89
all 3245
imp 3246 89
= 3083 3242
imp 3248 89
all 3249
imp 3250 89
* 1491 283
= 3097 3252
imp 3253 89
all 3254
imp 3255 89
+ 3252 1
= 3257 5
imp 3258 89
all 3259
imp 3260 89
imp 3261 3101
imp 3256 3262
* 561 6
spec 3238 3264 3239
spec 3263 571 3265
= 3104 3264
= 3082 1
imp 3268 3101
spec 110 3104 787
spec 3269 3264 3270
= 1 3242
mulS 561 5
law 3273
refl 3264
law 3275
subst 3272 3264 3104 3274 3276
mp 3267 3271 3277
mp 3251 3266 3278
= 1490 563
imp 3280 89
all 3281
imp 3282 89
= 1705 1491
imp 3284 89
all 3285
imp 3286 89
= 3257 1492
imp 3288 89
all 3289
imp 3290 89
imp 795 3291
imp 3287 3292
= 2937 1706
imp 3294 89
all 3295
imp 3296 89
* 1706 17
+ 3298 1
= 3299 1707
imp 3300 89
all 3301
imp 3302 89
imp 108 3303
imp 3297 3304
all 3305
+ 2457 1
= 3307 112
imp 3308 89
all 3309
imp 3310 89
* 2457 17
+ 3312 1
= 3313 148
imp 3314 89
all 3315
imp 3316 89
imp 108 3317
imp 3311 3318
all 3319
all 3320
spec 157 561 787
spec 3321 561 3322
spec 3306 6 3323
spec 3293 1 3324
spec 92 561 787
mp 3283 3325 3326
mp 186 3327 787
mp 3247 3279 3328
mp 3214 3241 3329
= 572 572
spec 3208 17 787
mp 3331 3332 2965
intro 3333
mp 3210 3330 3334
mp 3087 3205 3335
mp 3041 3081 3336
= 572 569
= 2846 1
imp 3339 3056
spec 110 572 787
spec 3340 569 3341
= 1 2826
refl 569
law 3344
subst 3343 569 364 787 3345
subst 3339 364 569 3346 787
mp 3338 3342 3347
mp 3037 3337 3348
mp 3031 3032 3349
intro 3350
imp 204 89
spec 559 1 787
spec 558 5 3353
mp 3352 3354 787
mp 186 3351 3355
intro 3356
dne 3357
intro 3358
intro 3359
intro 3360
gen 3361
gen 3362
gen 3363
gen 3364
gen 3365
gen 3366
mp 582 3025 3367
intro 3368
imp 2833 89
spec 210 1 787
spec 209 5 3371
imp 272 264
spec 206 5 787
spec 3373 1 3374
mp 200 3375 787
mp 204 3372 3376
imp 1183 121
spec 110 5 787
spec 3378 1 3379
subst 2833 1 5 787 2958
mp 104 3380 3381
mp 108 787 3382
intro 3383
mp 3370 3377 3384
intro 3385
gen 3386
gen 3387
mp 560 3369 3388
intro 3389
+ 5 317
= 3391 127
spec 2179 317 787
* 5 428
+ 17 3394
= 3395 1
= 25 42
spec 15 5 787
spec 3397 317 3398
subst 3396 318 127 2782 3399
mp 3392 3393 3400
intro 3401
mp 2181 787 3402
intro 3403
gen 3404
mp 321 2774 3405
intro 3406
dne 3407
intro 3408
gen 3409
gen 3410
gen 3411
gen 3412
mp 557 3390 3413
intro 3414
* 799 1
* 845 17
s 3417
= 3416 3418
imp 3419 89
all 3420
imp 3421 89
imp 995 3422
all 3423
imp 3424 89
all 3425
imp 204 368
imp 229 3427
all 3428
* 6 512
s 3430
* 3431 1
* 1769 17
s 3433
= 3432 3434
imp 3435 89
all 3436
imp 3437 89
imp 423 3438
all 3439
imp 3440 89
all 3441
imp 3442 89
imp 3429 3443
imp 359 3444
spec 442 17 787
spec 3445 5 3446
mp 493 3447 787
mp 500 3448 787
+ 850 112
= 5 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 2653 3455
imp 3456 89
imp 699 1642
imp 683 3458
all 3459
all 3460
imp 3461 89
imp 3457 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
s 2776
* 427 364
+ 3469 17
* 3468 3470
+ 364 3471
= 3472 462
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 460 3477
imp 3478 89
* 874 112
s 3480
* 873 519
+ 3482 127
* 3481 3483
+ 519 3484
= 3485 521
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 518 3490
imp 3491 89
imp 528 3492
imp 511 3493
all 3494
all 3495
imp 3496 89
imp 3479 3497
imp 3498 89
s 308
* 302 127
+ 3501 5
* 3500 3502
+ 127 3503
spec 3465 3504 787
= 25 427
imp 3506 89
all 3507
imp 3508 89
imp 121 999
spec 175 5 787
spec 3510 302 3511
= 128 427
imp 3513 89
all 3514
imp 3515 89
= 25 127
imp 3517 89
all 3518
imp 3519 89
= 113 364
imp 3521 89
all 3522
imp 3523 89
imp 1374 121
imp 3524 3525
= 128 17
imp 3527 89
all 3528
imp 3529 89
imp 108 635
imp 3530 3531
all 3532
spec 125 5 787
spec 3533 112 3534
spec 3526 302 3535
mp 3520 3536 787
+ 721 1
= 3538 427
imp 3539 89
all 3540
imp 3541 89
= 128 721
imp 3543 89
all 3544
imp 3545 89
* 51 364
= 1370 3547
imp 3548 89
all 3549
imp 3550 89
+ 3547 1
= 3552 5
imp 3553 89
all 3554
imp 3555 89
imp 3556 1374
imp 3551 3557
= 1382 17
imp 3559 89
all 3560
imp 3561 89
imp 108 1386
imp 3562 3563
all 3564
* 51 112
spec 125 112 787
spec 3565 3566 3567
spec 3558 302 3568
= 112 3566
imp 2454 1374
spec 110 112 787
spec 3571 3566 3572
= 1 721
spec 56 112 787
refl 3566
law 3576
subst 3574 3566 112 3575 3577
mp 3570 3573 3578
mp 3546 3569 3579
= 128 127
imp 3581 89
all 3582
imp 3583 89
= 216 283
imp 3585 89
all 3586
imp 3587 89
= 216 561
imp 3589 89
all 3590
imp 3591 89
= 3552 568
imp 3593 89
all 3594
imp 3595 89
imp 1374 3596
imp 3592 3597
= 216 563
imp 3599 89
all 3600
imp 3601 89
* 51 17
+ 3603 1
= 3604 1317
imp 3605 89
all 3606
imp 3607 89
imp 108 3608
imp 3602 3609
all 3610
= 3604 148
imp 3612 89
all 3613
imp 3614 89
imp 108 3615
imp 493 3616
all 3617
all 3618
spec 157 51 787
spec 3619 168 3620
spec 3611 112 3621
spec 3598 112 3622
spec 220 17 787
mp 3588 3623 3624
spec 92 112 787
mp 3584 3625 3626
mp 3542 3580 3627
mp 3516 3537 3628
mp 3509 3512 3629
mp 460 787 3630
* 1 3502
+ 3632 127
* 3633 303
+ 3634 5
= 3504 3635
spec 3474 3633 787
s 470
* 3638 3470
+ 364 3639
* 1 3470
+ 3641 364
* 3642 428
+ 3643 17
= 3640 3644
s 2654
* 844 512
+ 3647 5
* 3646 3648
+ 512 3649
* 1 3648
+ 3651 512
* 3652 845
+ 3653 5
= 3650 3654
all 3655
s 2673
* 873 17
+ 3658 5
* 3657 3659
+ 17 3660
* 1 3659
+ 3662 17
* 3663 874
+ 3664 5
= 3661 3665
all 3666
all 3667
spec 455 302 787
spec 3668 127 3669
spec 3656 5 3670
spec 3645 1 3671
mp 3636 3637 3672
intro 3673
mp 3476 3631 3674
intro 3675
mp 3479 787 3676
= 2716 3484
imp 3678 89
all 3679
imp 3680 89
* 904 1
= 3682 5
imp 3683 89
all 3684
imp 3685 89
+ 690 5
= 3687 910
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 908 3692
imp 3693 89
imp 3686 3694
imp 917 3695
+ 3647 112
* 3418 3697
* 561 690
s 3699
= 169 3700
imp 3701 89
all 3702
imp 3703 89
* 1 3700
+ 3705 17
= 934 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3704 3711
imp 3712 89
* 3700 1
= 3714 5
imp 3715 89
all 3716
imp 3717 89
+ 934 5
= 3719 3706
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3704 3724
imp 3725 89
imp 3718 3726
imp 3713 3727
all 3728
= 169 1806
imp 3730 89
all 3731
imp 3732 89
+ 1811 17
= 1408 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
* 1806 1
= 3742 5
imp 3743 89
all 3744
imp 3745 89
+ 1408 5
= 3747 3734
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3733 3752
imp 3753 89
imp 3746 3754
imp 3741 3755
all 3756
all 3757
= 1434 462
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 460 3763
imp 3764 89
+ 1434 5
= 3766 462
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 460 3771
imp 3772 89
imp 474 3773
imp 3765 3774
all 3775
all 3776
all 3777
spec 488 512 787
spec 3778 364 3779
spec 3758 5 3780
spec 3729 1 3781
spec 3696 3698 3782
mp 528 3783 787
= 2716 3481
imp 3785 89
all 3786
imp 3787 89
* 1491 519
s 3789
* 3790 127
s 3791
= 3682 3792
imp 3793 89
all 3794
imp 3795 89
* 3792 5
= 3682 3797
imp 3798 89
all 3799
imp 3800 89
imp 3796 3801
= 3714 17
imp 3803 89
all 3804
imp 3805 89
= 3714 69
imp 3807 89
all 3808
imp 3809 89
imp 3806 3810
all 3811
spec 249 799 787
spec 3812 3418 3813
spec 3802 3697 3814
= 7 512
imp 3816 89
all 3817
imp 3818 89
* 6 519
s 3820
* 3821 1
= 3822 3792
imp 3823 89
all 3824
imp 3825 89
imp 3819 3826
spec 3827 5 787
mp 511 3828 787
mp 3788 3815 3829
mp 3681 3784 3830
intro 3831
intro 3832
gen 3833
gen 3834
mp 3496 3677 3835
intro 3836
mp 3499 3505 3837
intro 3838
mp 3467 787 3839
intro 3840
gen 3841
mp 3426 3449 3842
intro 3843
dne 3844
intro 3845
intro 3846
intro 3847
gen 3848
gen 3849
gen 3850
gen 3851
mp 552 3415 3852
intro 3853
mp 460 787 787
intro 3855
intro 3856
mp 468 787 3857
intro 3858
dne 3859
mp 460 787 3860
mp 466 787 787
intro 3862
intro 3863
mp 468 787 3864
intro 3865
dne 3866
+ 512 17
= 3868 3450
imp 3869 89
all 3870
imp 3871 89
= 2654 17
imp 3873 89
all 3874
+ 519 112
+ 879 127
= 3876 3877
imp 3878 89
all 3879
imp 3880 89
* 8 845
+ 3882 112
= 3868 3883
spec 3879 8 787
* 18 874
+ 3886 127
= 1696 3887
* 5 845
+ 3889 112
= 1 519
refl 512
law 3892
subst 3891 512 3890 787 3893
* 17 874
+ 3895 127
+ 3896 1
= 3897 3887
* 874 5
= 1 3899
refl 2654
law 3901
subst 3900 2654 17 787 3902
subst 1200 17 2654 3903 1202
+ 3896 3899
= 3905 1
* 127 364
* 1 3907
* 1 364
* 5 3907
* 5 364
+ 3911 112
+ 3910 3912
+ 5 3913
+ 3909 3914
+ 3908 3915
+ 1 3916
= 1 3887
= 3887 1
+ 3910 3911
+ 5 3920
+ 3909 3921
+ 3908 3922
+ 1 3923
+ 3924 112
* 364 512
* 5 3926
* 5 512
* 17 3926
* 17 512
+ 3929 3930
+ 17 3931
+ 3928 3932
+ 3927 3933
+ 5 3934
+ 3935 127
= 3936 1
+ 3923 112
+ 1 3938
+ 3934 127
+ 5 3940
= 3941 8
= 3940 1
+ 3922 112
+ 3908 3944
+ 3933 127
+ 3927 3946
+ 3927 1
= 3947 3948
= 3946 1
+ 3921 112
+ 3909 3951
+ 3932 127
+ 3928 3953
+ 3928 1
= 3954 3955
= 3953 1
+ 3920 112
+ 5 3958
+ 3931 127
+ 17 3960
= 3961 25
+ 3931 1
+ 3930 1
+ 3929 3964
= 3963 3965
* 512 519
* 112 3967
+ 3968 5
+ 3969 1
+ 3968 8
= 3970 3971
all 3972
spec 23 3910 787
spec 3973 3911 3974
spec 3966 112 3975
refl 3959
law 3977
subst 3962 3958 3913 3976 3978
+ 3932 1
+ 17 3963
= 3980 3981
+ 112 8
= 159 3983
all 3984
spec 23 5 787
spec 3985 3920 3986
spec 3982 112 3987
subst 3957 3959 3914 3979 3988
refl 3952
law 3990
subst 3956 3951 3914 3989 3991
+ 3933 1
+ 3928 3980
= 3993 3994
* 17 519
+ 3996 5
+ 3997 1
+ 3996 8
= 3998 3999
all 4000
spec 23 3909 787
spec 4001 3921 4002
spec 3995 112 4003
subst 3950 3952 3915 3992 4004
refl 3945
law 4006
subst 3949 3944 3915 4005 4007
+ 3934 1
+ 3927 3993
= 4009 4010
* 17 3967
+ 4012 5
+ 4013 1
+ 4012 8
= 4014 4015
all 4016
spec 23 3908 787
spec 4017 3922 4018
spec 4011 112 4019
subst 3943 3945 3916 4008 4020
refl 3939
law 4022
subst 3942 3938 3916 4021 4023
+ 3935 1
+ 5 4009
= 4025 4026
spec 23 1 787
spec 22 3923 4028
spec 4027 112 4029
subst 3937 3939 3917 4024 4030
= 3887 2813
= 3886 1
+ 3907 364
+ 51 4034
* 13 4035
+ 5 17
+ 3926 512
+ 51 4038
* 4037 4039
= 4040 1
+ 3908 3909
+ 1 4042
+ 4043 3921
+ 3927 3928
+ 5 4045
+ 4046 3932
= 4047 1
+ 4042 3921
+ 1 4049
+ 4045 3932
+ 5 4051
= 4052 8
+ 4045 1
+ 3927 3955
= 4054 4055
spec 4017 3909 4018
spec 4056 3921 4057
refl 4050
law 4059
subst 4053 4049 3923 4058 4060
+ 4046 1
+ 5 4054
= 4062 4063
spec 22 4042 4028
spec 4064 3921 4065
subst 4048 4050 3924 4061 4066
* 1 4035
* 5 4035
+ 4068 4069
* 5 4039
* 17 4039
+ 4071 4072
= 4073 1
+ 4043 4069
+ 4046 4072
= 4076 4062
= 4072 1
* 5 51
* 5 4034
+ 4079 4080
* 17 51
* 17 4038
+ 4082 4083
= 4084 1
+ 5 4080
+ 17 4083
= 4087 25
+ 3926 1
* 17 4089
+ 3929 70
= 4090 4091
* 112 8
+ 148 238
= 4093 4094
all 4095
spec 74 5 787
spec 4096 3907 4097
spec 4092 364 4098
refl 4086
law 4100
subst 4088 4080 3920 4099 4101
+ 1 4083
= 4084 4103
spec 53 5 787
refl 4081
law 4106
subst 4104 4079 5 4105 4107
subst 4085 4086 3921 4102 4108
* 17 216
+ 4082 70
= 4110 4111
spec 4096 51 4097
spec 4112 4034 4113
subst 4078 4081 3921 4109 4114
refl 4075
law 4116
subst 4077 4069 3921 4115 4117
+ 1 4072
= 4073 4119
= 4071 1
* 1 4034
+ 52 4122
* 5 4038
+ 4079 4124
= 4125 1
+ 1 4122
+ 5 4124
= 4128 8
* 5 4089
+ 3927 59
= 4130 4131
spec 74 1 787
spec 73 3907 4133
spec 4132 364 4134
refl 4127
law 4136
subst 4129 4122 4042 4135 4137
+ 1 4124
= 4125 4139
spec 53 1 787
refl 4123
law 4142
subst 4140 52 1 4141 4143
subst 4126 4127 4043 4138 4144
* 5 216
+ 4079 59
= 4146 4147
spec 73 51 4133
spec 4148 4034 4149
subst 4121 4123 4043 4145 4150
refl 4070
law 4152
subst 4120 4068 4043 4151 4153
subst 4074 4075 4044 4118 4154
* 4037 1
+ 59 70
= 4156 4157
spec 80 1 787
spec 79 5 4159
spec 4158 4035 4160
subst 4041 4070 4044 4155 4161
subst 4041 4044 3924 4067 4162
* 13 845
* 4037 874
= 4165 4156
= 874 1
+ 4034 51
+ 4038 51
= 4169 1
+ 51 364
+ 3907 4171
+ 3926 216
+ 51 4089
= 4173 4174
+ 3967 8
+ 3967 1
+ 5 4177
= 4176 4178
all 4179
spec 34 3907 787
spec 4180 51 4181
spec 4175 364 4182
+ 364 51
+ 3907 4184
+ 512 51
+ 3926 4186
= 4187 4089
+ 1 512
= 1382 4189
spec 15 364 787
spec 4190 51 4191
refl 4185
law 4193
subst 4188 4184 4171 4192 4194
+ 4038 1
+ 3926 1382
= 4196 4197
+ 3967 5
+ 4199 1
= 4200 4176
all 4201
spec 23 3907 787
spec 4202 364 4203
spec 4198 51 4204
subst 4170 4185 4172 4195 4205
subst 4170 4172 4035 4183 4206
s 4034
= 1 4169
+ 4034 0
s 4210
+ 4038 0
s 4212
= 4213 193
add0 4034
law 4215
refl 4211
law 4217
subst 4214 4210 4034 4216 4218
addS 4034 0
law 4220
subst 4170 4211 4208 4219 4221
refl 4168
law 4223
subst 4209 4168 4208 4222 4224
= 874 193
= 873 1
+ 51 127
* 4228 364
* 4171 512
= 4230 1
+ 364 3907
spec 4190 3907 4191
+ 3547 3907
* 51 512
+ 4235 3926
+ 1 3926
= 4236 4237
spec 56 364 787
refl 4234
law 4240
subst 4238 3547 364 4239 4241
* 4171 1
* 364 1
+ 55 4244
= 4243 4245
+ 51 5
* 4247 1
+ 55 59
= 4248 4249
all 4250
spec 80 51 787
spec 4251 127 4252
spec 4246 364 4253
subst 4231 4234 4232 4242 4254
subst 4231 4232 4034 4233 4255
* 1 512
= 873 4257
= 563 1
+ 127 51
= 1370 2817
spec 15 127 787
spec 4261 51 4262
= 1 4184
= 4184 1
+ 127 0
s 4266
+ 364 0
s 4268
= 4269 193
add0 127
law 4271
refl 4267
law 4273
subst 4270 4266 127 4272 4274
addS 127 0
law 4276
subst 4265 4267 561 4275 4277
refl 4260
law 4279
subst 4264 4260 561 4278 4280
subst 4259 4260 4228 4263 4281
refl 844
law 4283
subst 4258 561 4228 4282 4284
subst 4227 4229 4034 4256 4285
refl 845
law 4287
subst 4226 844 4034 4286 4288
subst 4167 4208 4168 4225 4289
subst 4167 4168 4035 4207 4290
refl 4164
law 4292
subst 4166 845 4035 4291 4293
= 3886 879
spec 3397 1 3398
refl 3882
law 4297
subst 4295 8 13 4296 4298
subst 4033 4164 4036 4294 4299
subst 4033 4036 3924 4163 4300
refl 3883
law 4302
subst 4032 3882 3924 4301 4303
subst 3919 3925 3917 4031 4304
subst 3918 3883 3917 4305 4303
+ 3914 4043
+ 3930 127
+ 3929 4308
+ 17 4309
+ 4310 4046
= 4311 1
+ 3909 3913
+ 3908 4313
+ 1 4314
+ 5 4315
+ 3928 4309
+ 3927 4317
+ 5 4318
+ 17 4319
= 4320 1
+ 5 4314
+ 1 4322
+ 17 4318
+ 5 4324
= 4325 8
= 4324 1
+ 5 4313
+ 3908 4328
+ 17 4317
+ 3927 4330
= 4331 3948
+ 17 3955
+ 3928 25
= 4333 4334
+ 5 113
= 3983 4336
all 4337
spec 34 5 787
spec 4338 3909 4339
spec 4335 3913 4340
refl 4329
law 4342
subst 4332 4328 3915 4341 4343
+ 17 3948
+ 3927 25
= 4345 4346
spec 4338 3908 4339
spec 4347 4313 4348
subst 4327 4329 3916 4344 4349
refl 4323
law 4351
subst 4326 4322 3916 4350 4352
spec 4338 1 4339
spec 32 4314 4354
subst 4321 4323 3917 4353 4355
+ 3913 4043
+ 5 4357
+ 4309 4046
+ 17 4359
= 4360 25
= 4359 1
+ 3909 3912
+ 3908 4363
+ 1 4364
+ 3910 4365
+ 3928 4308
+ 3927 4367
+ 5 4368
+ 3929 4369
= 4370 1
+ 3910 4364
+ 1 4372
+ 3929 4368
+ 5 4374
= 4375 8
= 4374 1
+ 3910 4363
+ 3908 4378
+ 3929 4367
+ 3927 4380
= 4381 3948
+ 3929 3955
+ 3929 1
+ 3928 4384
= 4383 4385
+ 3968 1
+ 5 4387
= 3971 4388
all 4389
spec 34 3910 787
spec 4390 3909 4391
spec 4386 3912 4392
refl 4379
law 4394
subst 4382 4378 4313 4393 4395
+ 3929 3948
+ 3927 4384
= 4397 4398
spec 4390 3908 4391
spec 4399 4363 4400
subst 4377 4379 4314 4396 4401
refl 4373
law 4403
subst 4376 4372 4314 4402 4404
+ 3929 8
+ 5 4384
= 4406 4407
spec 4390 1 4391
spec 4408 4364 4409
subst 4371 4373 4315 4405 4410
+ 3912 4043
+ 3910 4412
+ 4308 4046
+ 3929 4414
= 4415 4384
= 4414 1
+ 3909 112
+ 3908 4418
+ 1 4419
+ 3911 4420
+ 3928 127
+ 3927 4422
+ 5 4423
+ 3930 4424
= 4425 1
+ 3911 4419
+ 1 4427
+ 3930 4423
+ 5 4429
= 4430 8
= 4429 1
+ 3911 4418
+ 3908 4433
+ 3930 4422
+ 3927 4435
= 4436 3948
+ 3930 3955
+ 3928 3964
= 4438 4439
* 112 519
+ 4441 8
+ 4441 1
+ 5 4443
= 4442 4444
all 4445
spec 34 3911 787
spec 4446 3909 4447
spec 4440 112 4448
refl 4434
law 4450
subst 4437 4433 4363 4449 4451
+ 3930 3948
+ 3927 3964
= 4453 4454
spec 4446 3908 4447
spec 4455 4418 4456
subst 4432 4434 4364 4452 4457
refl 4428
law 4459
subst 4431 4427 4364 4458 4460
+ 3930 8
+ 5 3964
= 4462 4463
spec 4446 1 4447
spec 4464 4419 4465
subst 4426 4428 4365 4461 4466
+ 112 4043
+ 3911 4468
+ 127 4046
+ 3930 4470
= 4471 3964
= 4470 1
+ 112 4042
+ 1 4474
+ 127 4045
+ 5 4476
= 4477 8
= 4476 1
+ 112 3909
+ 3908 4480
+ 127 3928
+ 3927 4482
= 4483 3948
= 128 2813
spec 15 112 787
spec 4485 3909 4486
refl 4481
law 4488
subst 4484 4480 4418 4487 4489
+ 127 3948
+ 3927 128
= 4491 4492
+ 364 8
+ 5 1370
= 4494 4495
all 4496
spec 34 112 787
spec 4497 3908 4498
spec 4493 3909 4499
subst 4479 4481 4419 4490 4500
refl 4475
law 4502
subst 4478 4474 4419 4501 4503
+ 127 8
+ 5 128
= 4505 4506
spec 4497 1 4498
spec 4507 4042 4508
subst 4473 4475 4420 4504 4509
refl 4469
law 4511
subst 4472 4468 4420 4510 4512
+ 4308 1
+ 3930 128
= 4514 4515
+ 4441 5
+ 4517 1
= 4518 4442
all 4519
spec 23 3911 787
spec 4520 112 4521
spec 4516 4043 4522
subst 4417 4469 4421 4513 4523
subst 4417 4421 4365 4467 4524
refl 4413
law 4526
subst 4416 4412 4365 4525 4527
+ 4309 1
+ 3929 4514
= 4529 4530
spec 3973 3912 3974
spec 4531 4043 4532
subst 4362 4413 4366 4528 4533
subst 4362 4366 4315 4411 4534
refl 4358
law 4536
subst 4361 4357 4315 4535 4537
+ 4310 1
+ 17 4529
= 4539 4540
spec 3985 3913 3986
spec 4541 4043 4542
subst 4312 4358 4316 4538 4543
subst 4312 4316 3917 4356 4544
+ 3914 2654
+ 4310 3899
= 4547 4539
= 3899 1
* 4035 1
* 4039 5
= 4551 1
* 4034 1
+ 55 4553
* 51 5
* 4038 5
+ 4555 4556
= 4557 1
+ 1 4553
+ 5 4556
= 4560 8
= 4556 1
* 3907 1
+ 4563 4244
* 3926 5
* 512 5
+ 4565 4566
= 4567 1
+ 3908 4244
+ 3927 4566
= 4570 3948
* 512 1
= 4572 4257
spec 66 364 787
spec 4573 1 4574
refl 4569
law 4576
subst 4571 4244 3909 4575 4577
+ 1 4566
= 4567 4579
= 4565 1
* 127 3909
* 364 3928
= 4583 1
* 1 127
* 4585 364
* 3911 1
* 5 4244
= 4587 4588
spec 86 1 787
spec 85 127 4590
spec 4589 364 4591
* 127 1
* 4593 364
* 364 5
* 4595 512
= 4596 4257
= 4244 3909
spec 66 127 787
spec 4598 1 4599
refl 4594
law 4601
subst 4597 4593 4585 4600 4602
= 1 4596
* 4595 1
* 364 59
= 4605 4606
* 4566 1
* 512 59
= 4608 4609
all 4610
spec 86 127 787
spec 4611 1 4612
spec 4607 364 4613
subst 4604 4594 4582 4614 4602
subst 4584 4594 4586 4603 4615
subst 4584 4586 3908 4592 4616
* 127 4244
* 364 4566
= 4619 4244
refl 4618
law 4621
subst 4620 4244 3909 4575 4622
* 3926 1
* 364 4572
= 4624 4625
spec 4611 364 4612
spec 4626 1 4627
subst 4581 4618 4582 4623 4628
subst 4581 4582 3908 4617 4629
refl 4564
law 4631
subst 4580 4563 3908 4630 4632
subst 4568 4569 4042 4578 4633
* 4038 1
+ 4624 4572
= 4635 4636
* 4199 1
* 3967 1
+ 4639 59
= 4638 4640
all 4641
spec 80 3907 787
spec 4642 364 4643
spec 4637 1 4644
subst 4562 4564 4042 4634 4645
refl 4559
law 4647
subst 4561 4553 4042 4646 4648
+ 1 4556
= 4557 4650
spec 56 1 787
refl 4554
law 4653
subst 4651 55 1 4652 4654
subst 4558 4559 4043 4649 4655
* 4039 1
+ 55 4635
= 4657 4658
spec 4251 4034 4252
spec 4659 1 4660
subst 4552 4554 4043 4656 4661
= 3899 64
subst 4663 845 4035 4291 3902
subst 4549 4550 4043 4662 4664
refl 4546
law 4666
subst 4548 2654 4043 4665 4667
+ 1 3899
= 3905 4669
= 3896 1
= 3896 2813
= 3895 1
= 3895 70
refl 3889
law 4675
subst 4674 845 4035 4291 4676
subst 4673 4069 3921 4115 4677
refl 3890
law 4679
subst 4672 3889 3921 4678 4680
subst 4671 3951 3914 3989 4681
+ 3890 2654
refl 4683
law 4684
subst 4670 3890 3914 4682 4685
subst 3906 4546 4307 4668 4686
subst 3906 4307 3917 4545 4687
subst 3906 3917 3883 4306 4688
subst 3898 2654 17 3904 4689
subst 3888 3890 512 3894 4690
mp 3884 3885 4691
intro 4692
mp 3881 787 4693
intro 4694
gen 4695
mp 3875 787 4696
intro 4697
dne 4698
mp 3872 787 4699
intro 4700
gen 4701
mp 465 3867 4702
intro 4703
dne 4704
mp 479 3861 4705
intro 4706
intro 4707
intro 4708
gen 4709
gen 4710
gen 4711
gen 4712
gen 4713
mp 489 3854 4714
intro 4715
* 127 112
+ 4717 17
* 666 4718
+ 112 4719
= 4720 1
* 5 112
* 1 4722
* 17 112
* 1 4724
* 112 112
* 17 4726
* 1 4727
+ 17 4724
+ 5 4729
+ 4728 4730
+ 4725 4731
+ 4723 4732
+ 64 4733
* 5 4718
+ 4735 112
* 4736 561
+ 4737 17
= 1 4738
= 4738 1
+ 4728 4729
+ 4725 4741
+ 4723 4742
+ 64 4743
+ 4744 5
* 5 17
* 17 127
* 5 4747
* 112 127
* 5 4749
* 127 127
* 112 4751
* 5 4752
+ 112 4749
+ 4753 4754
+ 4750 4755
+ 4748 4756
+ 4746 4757
+ 4758 17
= 4759 1
+ 4743 5
+ 64 4761
+ 4757 17
+ 4746 4763
+ 4746 1
= 4764 4765
= 4763 1
+ 4742 5
+ 4723 4768
+ 4756 17
+ 4748 4770
+ 4748 1
= 4771 4772
= 4770 1
+ 4741 5
+ 4725 4775
+ 4755 17
+ 4750 4777
+ 4750 1
= 4778 4779
= 4777 1
+ 4729 5
+ 4728 4782
+ 4754 17
+ 4753 4784
+ 4753 1
= 4785 4786
= 4784 1
+ 5 4724
+ 17 4789
+ 112 25
+ 17 113
= 4791 4792
all 4507
spec 34 17 787
spec 4794 5 4795
spec 4793 4724 4796
+ 4724 5
+ 17 4798
+ 4749 17
+ 112 4800
= 4801 113
+ 4749 1
+ 1 4749
= 4803 4804
spec 15 4724 787
spec 4805 5 4806
refl 4799
law 4808
subst 4802 4798 4789 4807 4809
+ 4754 1
+ 112 4803
= 4811 4812
+ 1477 1
= 4814 4505
all 4815
spec 23 17 787
spec 4816 4724 4817
spec 4813 5 4818
subst 4788 4799 4790 4810 4819
subst 4788 4790 4730 4797 4820
refl 4783
law 4822
subst 4787 4782 4730 4821 4823
+ 4755 1
+ 4753 4811
= 4825 4826
* 364 364
* 127 4828
* 17 4829
+ 4830 5
+ 4831 1
+ 4830 8
= 4832 4833
all 4834
spec 23 4728 787
spec 4835 4729 4836
spec 4827 5 4837
subst 4781 4783 4731 4824 4838
refl 4776
law 4840
subst 4780 4775 4731 4839 4841
+ 4756 1
+ 4750 4825
= 4843 4844
* 17 3907
+ 4846 5
+ 4847 1
+ 4846 8
= 4848 4849
all 4850
spec 23 4725 787
spec 4851 4741 4852
spec 4845 5 4853
subst 4774 4776 4732 4842 4854
refl 4769
law 4856
subst 4773 4768 4732 4855 4857
+ 4757 1
+ 4748 4843
= 4859 4860
* 112 364
* 17 4862
+ 4863 5
+ 4864 1
+ 4863 8
= 4865 4866
all 4867
spec 23 4723 787
spec 4868 4742 4869
spec 4861 5 4870
subst 4767 4769 4733 4858 4871
refl 4762
law 4873
subst 4766 4761 4733 4872 4874
+ 4758 1
+ 4746 4859
= 4876 4877
+ 4798 1
+ 4724 8
= 4879 4880
all 4881
spec 23 64 787
spec 4882 4743 4883
spec 4878 5 4884
subst 4760 4762 4734 4875 4885
= 4738 42
= 4737 1
+ 4725 17
+ 64 4889
+ 51 112
* 4890 4891
+ 4750 112
+ 4746 4893
* 4894 4228
= 4895 1
+ 64 4723
+ 4897 4742
+ 4746 4748
+ 4899 1
+ 4746 4772
= 4900 4901
spec 4882 4723 4883
spec 4902 4742 4903
* 64 4891
* 4889 4891
+ 4905 4906
* 4746 4228
* 4893 4228
+ 4908 4909
= 4910 1
+ 4897 4906
+ 4899 4909
= 4913 4900
= 4909 1
+ 4725 4728
+ 4916 4729
+ 4750 4753
+ 4918 1
+ 4750 4786
= 4919 4920
spec 4851 4728 4852
spec 4921 4729 4922
* 4725 4891
* 17 4891
+ 4924 4925
* 4750 4228
* 112 4228
+ 4927 4928
= 4929 1
+ 4916 4925
+ 4918 4928
= 4932 4919
= 4928 1
+ 4082 4724
* 112 51
+ 4936 4749
= 4937 4804
spec 53 17 787
refl 4935
law 4940
subst 4938 4082 17 4939 4941
* 112 216
+ 4936 238
= 4943 4944
* 127 8
* 127 5
+ 4947 4593
= 4946 4948
all 4949
spec 74 17 787
spec 4950 51 4951
spec 4945 112 4952
subst 4934 4935 4729 4942 4953
refl 4931
law 4955
subst 4933 4925 4729 4954 4956
+ 1 4928
= 4929 4958
= 4927 1
* 4725 51
* 4725 112
+ 4961 4962
* 4750 51
* 4750 127
+ 4964 4965
= 4966 1
+ 4725 4962
+ 4750 4965
= 4969 4779
= 4965 1
* 4724 112
* 1 4972
* 4749 127
* 5 4974
= 4975 59
* 4749 1
* 112 4593
= 4977 4978
* 4947 1
* 127 59
= 4980 4981
all 4982
spec 86 17 787
spec 4983 112 4984
spec 4979 112 4985
refl 4973
law 4987
subst 4976 4972 4727 4986 4988
* 4750 1
* 5 4977
= 4990 4991
spec 85 4724 4590
spec 4992 112 4993
subst 4971 4973 4728 4989 4994
refl 4968
law 4996
subst 4970 4962 4728 4995 4997
+ 1 4965
= 4966 4999
spec 53 4725 787
refl 4963
law 5002
subst 5000 4961 4725 5001 5003
subst 4967 4968 4916 4998 5004
* 4750 216
+ 4964 4990
= 5006 5007
* 4846 8
* 4846 5
* 4846 1
+ 5010 5011
= 5009 5012
all 5013
spec 74 4725 787
spec 5014 51 5015
spec 5008 112 5016
subst 4960 4963 4916 5005 5017
refl 4926
law 5019
subst 4959 4924 4916 5018 5020
subst 4930 4931 4917 4957 5021
* 4893 1
+ 4990 238
= 5023 5024
* 4847 1
+ 5011 59
= 5026 5027
all 5028
spec 80 4725 787
spec 5029 17 5030
spec 5025 4891 5031
subst 4915 4926 4917 5022 5032
subst 4915 4917 4742 4923 5033
refl 4912
law 5035
subst 4914 4906 4742 5034 5036
+ 1 4909
= 4910 5038
= 4908 1
* 64 51
* 64 112
+ 5041 5042
* 4746 51
* 4746 127
+ 5044 5045
= 5046 1
+ 64 5042
+ 4746 5045
= 5049 4765
* 4746 1
* 5 70
= 5051 5052
spec 85 5 4590
spec 5053 112 5054
refl 5048
law 5056
subst 5050 5042 4723 5055 5057
+ 1 5045
= 5046 5059
spec 53 64 787
refl 5043
law 5062
subst 5060 5041 64 5061 5063
subst 5047 5048 4897 5058 5064
* 4746 216
+ 5044 5051
= 5066 5067
* 4724 8
* 4724 5
* 4724 1
+ 5070 5071
= 5069 5072
all 5073
spec 74 64 787
spec 5074 51 5075
spec 5068 112 5076
subst 5040 5043 4897 5065 5077
refl 4907
law 5079
subst 5039 4905 4897 5078 5080
subst 4911 4912 4898 5037 5081
* 4894 1
+ 5051 5023
= 5083 5084
* 4798 1
+ 5071 59
= 5086 5087
all 5088
spec 80 64 787
spec 5089 4889 5090
spec 5085 4891 5091
subst 4896 4907 4898 5082 5092
subst 4896 4898 4744 4904 5093
* 4890 283
* 4894 561
= 5096 5083
= 561 1
+ 112 51
spec 4485 51 4486
= 1 4260
= 4260 1
+ 112 0
s 5103
= 4267 193
add0 112
law 5106
refl 5104
law 5108
subst 5105 5103 112 5107 5109
addS 112 0
law 5111
subst 5102 5104 283 5110 5112
refl 5099
law 5114
subst 5101 5099 283 5113 5115
subst 5098 5099 4891 5100 5116
refl 5095
law 5118
subst 5097 283 4891 5117 5119
* 1 561
= 4737 5121
= 4736 1
+ 64 4725
+ 5124 17
+ 4746 4750
+ 5126 1
+ 4746 4779
= 5127 5128
spec 4882 4725 4883
spec 5129 17 5130
= 4736 1696
= 4735 1
* 1 4789
* 5 25
+ 4746 59
= 5135 5136
spec 73 5 4133
spec 5137 4724 5138
= 4735 59
= 4718 1
= 4718 42
= 4593 4585
spec 66 112 787
spec 5143 17 5144
refl 445
law 5146
subst 5142 348 4724 5145 5147
subst 5141 4798 4789 4807 5148
refl 448
law 5150
subst 5140 445 4789 5149 5151
subst 5133 5134 5124 5139 5152
refl 449
law 5154
subst 5132 448 5124 5153 5155
subst 5123 5125 4890 5131 5156
refl 450
law 5158
subst 5122 449 4890 5157 5159
subst 4888 5095 4892 5120 5160
subst 4888 4892 4744 5094 5161
refl 451
law 5163
subst 4887 450 4744 5162 5164
subst 4740 4745 4734 4886 5165
subst 4739 451 4734 5166 5164
+ 4728 4789
+ 4725 5168
+ 4723 5169
+ 64 5170
+ 17 5171
+ 17 4749
+ 4753 5173
+ 4750 5174
+ 4748 5175
+ 4746 5176
+ 112 5177
= 5178 1
+ 17 5170
+ 64 5180
+ 112 5176
+ 4746 5182
= 5183 4765
= 5182 1
+ 17 5169
+ 4723 5186
+ 112 5175
+ 4748 5188
= 5189 4772
= 5188 1
+ 17 5168
+ 4725 5192
+ 112 5174
+ 4750 5194
= 5195 4779
= 5194 1
+ 4728 4790
+ 112 5173
+ 4753 5199
= 5200 4786
refl 5198
law 5202
subst 5201 4790 4730 4797 5203
+ 112 4786
+ 4753 113
= 5205 5206
spec 4794 4728 4795
spec 5207 4789 5208
subst 5197 5198 4731 5204 5209
refl 5193
law 5211
subst 5196 5192 4731 5210 5212
+ 112 4779
+ 4750 113
= 5214 5215
spec 4794 4725 4795
spec 5216 5168 5217
subst 5191 5193 4732 5213 5218
refl 5187
law 5220
subst 5190 5186 4732 5219 5221
+ 112 4772
+ 4748 113
= 5223 5224
spec 4794 4723 4795
spec 5225 5169 5226
subst 5185 5187 4733 5222 5227
refl 5181
law 5229
subst 5184 5180 4733 5228 5230
+ 112 4765
+ 4746 113
= 5232 5233
spec 4794 64 4795
spec 5234 5170 5235
subst 5179 5181 4734 5231 5236
= 4720 113
= 4719 1
* 1 112
+ 1 5240
+ 51 5241
* 5242 4789
* 5 127
+ 5 5244
+ 51 5245
* 5246 5173
= 5247 1
+ 4723 4916
+ 64 5249
+ 4789 5250
+ 4748 4918
+ 4746 5252
+ 5173 5253
= 5254 1
+ 4728 4724
+ 4725 5256
+ 4723 5257
+ 64 5258
+ 5 5259
+ 4753 4749
+ 4750 5261
+ 4748 5262
+ 4746 5263
+ 17 5264
= 5265 1
+ 5 5258
+ 64 5267
+ 17 5263
+ 4746 5269
= 5270 4765
= 5269 1
+ 5 5257
+ 4723 5273
+ 17 5262
+ 4748 5275
= 5276 4772
= 5275 1
+ 5 5256
+ 4725 5279
+ 17 5261
+ 4750 5281
= 5282 4779
+ 17 4786
+ 4753 25
= 5284 5285
spec 4338 4728 4339
spec 5286 4724 5287
refl 5280
law 5289
subst 5283 5279 5168 5288 5290
+ 17 4779
+ 4750 25
= 5292 5293
spec 4338 4725 4339
spec 5294 5256 5295
subst 5278 5280 5169 5291 5296
refl 5274
law 5298
subst 5277 5273 5169 5297 5299
+ 17 4772
+ 4748 25
= 5301 5302
spec 4338 4723 4339
spec 5303 5257 5304
subst 5272 5274 5170 5300 5305
refl 5268
law 5307
subst 5271 5267 5170 5306 5308
+ 17 4765
+ 4746 25
= 5310 5311
spec 4338 64 4339
spec 5312 5258 5313
subst 5266 5268 5171 5309 5314
+ 4724 5250
+ 5 5316
+ 4749 5253
+ 17 5318
= 5319 25
= 5318 1
+ 4724 5249
+ 64 5322
+ 4749 5252
+ 4746 5324
= 5325 4765
= 5324 1
+ 4724 4916
+ 4723 5328
+ 4749 4918
+ 4748 5330
= 5331 4772
= 5330 1
+ 4724 4728
+ 4725 5334
+ 4749 4753
+ 4750 5336
= 5337 4779
spec 4805 4728 4806
refl 5335
law 5340
subst 5338 5334 5256 5339 5341
+ 4749 4779
+ 4750 4803
= 5343 5344
+ 3907 8
+ 3907 1
+ 5 5347
= 5346 5348
all 5349
spec 34 4724 787
spec 5350 4725 5351
spec 5345 4728 5352
subst 5333 5335 5257 5342 5353
refl 5329
law 5355
subst 5332 5328 5257 5354 5356
+ 4749 4772
+ 4748 4803
= 5358 5359
spec 5350 4723 5351
spec 5360 4916 5361
subst 5327 5329 5258 5357 5362
refl 5323
law 5364
subst 5326 5322 5258 5363 5365
+ 4749 4765
+ 4746 4803
= 5367 5368
spec 5350 64 5351
spec 5369 5249 5370
subst 5321 5323 5259 5366 5371
refl 5317
law 5373
subst 5320 5316 5259 5372 5374
+ 5173 1
+ 17 4803
= 5376 5377
spec 3985 4724 3986
spec 5378 5250 5379
subst 5255 5317 5260 5375 5380
subst 5255 5260 5171 5315 5381
* 51 4789
* 5241 4789
+ 5383 5384
* 51 5173
* 5245 5173
+ 5386 5387
= 5388 1
+ 4789 5384
+ 5173 5387
= 5391 5376
= 5387 1
+ 4723 4728
+ 5124 5394
+ 4748 4753
+ 5126 5396
= 5397 1
+ 4725 5394
+ 64 5399
+ 4750 5396
+ 4746 5401
= 5402 4765
+ 4750 4772
+ 4748 4779
= 5404 5405
+ 4846 1
+ 5 5407
= 4849 5408
all 5409
spec 34 4725 787
spec 5410 4723 5411
spec 5406 4728 5412
refl 5400
law 5414
subst 5403 5399 5249 5413 5415
spec 5129 5394 5130
subst 5398 5400 5250 5416 5417
* 5240 4789
+ 5134 5419
* 5 5173
* 5244 5173
+ 5421 5422
= 5423 1
+ 5124 5419
+ 5126 5422
= 5426 5127
= 5422 1
* 5240 5
* 5240 4724
+ 5429 5430
* 5244 17
* 5244 4749
+ 5432 5433
= 5434 1
+ 4723 5430
+ 4748 5433
= 5437 4772
= 5433 1
* 112 4724
* 1 5440
* 127 4749
* 5 5442
= 5443 59
= 5442 1
* 348 112
* 4717 127
= 5447 4585
refl 5446
law 5449
subst 5448 348 4724 5145 5450
= 1 5447
* 4717 1
* 127 238
= 5453 5454
all 4607
spec 86 112 787
spec 5456 17 5457
spec 5455 112 5458
subst 5452 5446 5440 5459 5450
subst 5445 5446 4972 5451 5460
subst 5445 4972 4727 4986 5461
refl 5441
law 5463
subst 5444 5440 4727 5462 5464
* 5244 1
* 5 4593
= 5466 5467
spec 85 112 4590
spec 5468 4724 5469
subst 5439 5441 4728 5465 5470
refl 5436
law 5472
subst 5438 5430 4728 5471 5473
+ 1 5433
= 5434 5475
= 5432 1
* 1 148
* 5 146
= 5479 59
spec 5143 5 5144
refl 5478
law 5482
subst 5480 148 4722 5481 5483
spec 5468 5 5469
subst 5477 5478 4723 5484 5485
refl 5431
law 5487
subst 5476 5429 4723 5486 5488
subst 5435 5436 5394 5474 5489
* 5244 25
+ 5432 5466
= 5491 5492
* 17 364
* 5494 8
* 5494 5
* 5494 1
+ 5496 5497
= 5495 5498
all 5499
spec 74 5240 787
spec 5500 5 5501
spec 5493 4724 5502
subst 5428 5431 5394 5490 5503
refl 5425
law 5505
subst 5427 5419 5394 5504 5506
+ 1 5422
= 5423 5508
refl 5420
law 5510
subst 5509 5134 5124 5139 5511
subst 5424 5425 5395 5507 5512
* 5245 1
+ 59 5466
= 5514 5515
spec 79 5240 4159
spec 5516 4789 5517
subst 5393 5420 5395 5513 5518
subst 5393 5395 5250 5418 5519
refl 5390
law 5521
subst 5392 5384 5250 5520 5522
+ 1 5387
= 5388 5524
= 5386 1
* 51 4724
+ 4555 5527
* 51 4749
+ 3603 5529
= 5530 1
+ 5 5527
+ 17 5529
= 5533 25
spec 56 4724 787
refl 5532
law 5536
subst 5534 5527 4724 5535 5537
+ 1 5529
= 5530 5539
spec 56 5 787
refl 5528
law 5542
subst 5540 4555 5 5541 5543
subst 5531 5532 4789 5538 5544
* 51 25
+ 3603 55
= 5546 5547
* 51 8
+ 4555 55
= 5549 5550
all 5551
spec 74 51 787
spec 5552 5 5553
spec 5548 4724 5554
subst 5526 5528 4789 5545 5555
refl 5385
law 5557
subst 5525 5383 4789 5556 5558
subst 5389 5390 5251 5523 5559
* 5246 1
+ 55 5514
= 5561 5562
spec 4251 5241 4252
spec 5563 4789 5564
subst 5248 5385 5251 5560 5565
subst 5248 5251 5171 5382 5566
* 5242 445
* 5246 4718
= 5569 5561
refl 5568
law 5571
subst 5570 445 4789 5149 5572
* 1 4718
= 4719 5574
= 666 1
+ 5241 51
+ 5245 51
= 5578 1
+ 51 5240
+ 1 5580
+ 5 216
+ 51 8
= 5582 5583
spec 34 1 787
spec 33 51 5585
spec 5584 5240 5586
+ 5240 51
+ 1 5588
+ 5244 51
+ 5 5590
= 5591 8
+ 5244 1
+ 1 5244
= 5593 5594
spec 15 5240 787
spec 5595 51 5596
refl 5589
law 5598
subst 5592 5588 5580 5597 5599
+ 5245 1
+ 5 5593
= 5601 5602
spec 22 5240 4028
spec 5603 51 5604
subst 5579 5589 5581 5600 5605
subst 5579 5581 5242 5587 5606
s 5241
= 1 5578
+ 5241 0
s 5610
+ 5245 0
s 5612
= 5613 193
add0 5241
law 5615
refl 5611
law 5617
subst 5614 5610 5241 5616 5618
addS 5241 0
law 5620
subst 5579 5611 5608 5619 5621
refl 5577
law 5623
subst 5609 5577 5608 5622 5624
= 666 193
= 568 1
* 4891 1
* 4228 5
= 5629 1
+ 55 238
+ 4555 4947
= 5632 1
+ 1 238
+ 5 4947
= 5635 8
spec 5143 1 5144
refl 5634
law 5638
subst 5636 238 5240 5637 5639
+ 1 4947
= 5632 5641
refl 5631
law 5643
subst 5642 55 1 4652 5644
subst 5633 5634 5241 5640 5645
* 4228 1
+ 55 4593
= 5647 5648
spec 4251 112 4252
spec 5649 1 5650
subst 5630 5631 5241 5646 5651
= 568 64
refl 288
law 5654
subst 5653 283 4891 5117 5655
subst 5627 5628 5241 5652 5656
refl 444
law 5658
subst 5626 288 5241 5657 5659
subst 5576 5608 5577 5625 5660
subst 5576 5577 5242 5607 5661
refl 446
law 5663
subst 5575 444 5242 5662 5664
subst 5239 5568 5243 5573 5665
subst 5239 5243 5171 5567 5666
refl 447
law 5668
subst 5238 446 5171 5667 5669
subst 4721 5172 4734 5237 5670
subst 4721 4734 451 5167 5671
gen 5672
gen 5673
gen 5674
gen 5675
mp 456 4716 5676
intro 5677
imp 423 3422
all 5679
imp 5680 89
all 5681
imp 5682 89
imp 204 5683
all 5684
spec 5684 1 787
spec 92 1 787
mp 92 5686 5687
intro 5688
imp 287 3422
all 5690
imp 5691 89
all 5692
imp 5693 89
imp 379 5694
imp 5684 5695
all 5696
= 7 0
imp 5698 89
all 5699
imp 5700 89
imp 5701 434
all 5702
imp 5703 89
all 5704
imp 5705 89
imp 97 5706
ind 5684
* 6 112
s 5709
* 5710 1
* 303 0
s 5712
= 5711 5713
imp 5714 89
all 5715
imp 5716 89
imp 5701 5717
all 5718
spec 5704 0 787
spec 181 1 787
imp 97 186
imp 1042 5722
= 665 17
imp 5724 89
all 5725
imp 5726 89
imp 108 795
imp 5727 5728
all 5729
spec 125 193 787
spec 5730 0 5731
spec 5723 1 5732
mp 5701 5733 787
spec 97 1 787
mp 97 5734 5735
mp 180 5721 5736
intro 5737
dne 5738
intro 5739
gen 5740
mp 5719 5720 5741
intro 5742
intro 5743
mp 5707 5708 5744
spec 1169 5 1171
mp 102 5746 1173
mp 379 5747 787
mp 204 787 5748
= 7 561
imp 5750 89
all 5751
imp 5752 89
* 874 17
s 5754
= 3432 5755
imp 5756 89
all 5757
imp 5758 89
imp 5753 5759
all 5760
imp 5761 89
all 5762
imp 5763 89
* 384 5
= 5765 3646
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
* 514 5
= 5772 3657
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 995 5779
imp 3584 5780
imp 2058 5781
imp 2051 5782
imp 1574 2100
imp 229 5784
all 5785
* 685 5
s 3682
= 5787 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 379 5795
imp 2181 5796
imp 5786 5797
imp 2096 5798
all 5799
= 216 519
imp 5801 89
all 5802
imp 5803 89
= 59 690
imp 5805 89
all 5806
imp 5807 89
imp 363 5808
imp 229 5809
all 5810
* 1337 5
* 2272 1
s 5813
= 5812 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 379 5821
imp 375 5822
imp 5811 5823
imp 5804 5824
all 5825
all 5826
spec 400 112 787
spec 5827 17 5828
spec 5800 17 5829
spec 5783 5 5830
mp 359 5831 787
mp 371 5832 787
mp 979 5833 981
mp 720 5834 787
= 7 563
imp 5836 89
all 5837
imp 5838 89
* 3790 17
s 5840
= 3822 5841
imp 5842 89
all 5843
imp 5844 89
imp 5839 5845
all 5846
imp 5847 89
all 5848
imp 5849 89
= 7 1491
imp 5851 89
all 5852
imp 5853 89
* 2368 1
* 2401 17
s 5856
= 5855 5857
imp 5858 89
all 5859
imp 5860 89
imp 5854 5861
all 5862
imp 5863 89
all 5864
imp 5865 89
* 127 5841
+ 5867 17
* 3790 5868
s 5869
= 3822 5870
imp 5871 89
all 5872
imp 5873 89
imp 5839 5874
all 5875
* 17 3646
+ 5877 1
spec 5864 5878 787
* 1337 1
= 5880 5
imp 5881 89
all 5882
imp 5883 89
s 3899
* 3481 5885
* 112 5885
+ 5887 5
* 874 5888
s 5889
= 1 5870
* 3790 1
s 5892
* 127 5893
+ 5894 1
* 3790 5895
s 5896
* 3792 5893
= 5897 5898
* 2401 1
s 5900
* 5 5901
+ 5902 1
* 2401 5903
s 5904
* 2401 5
s 5906
* 5907 5901
= 5905 5908
all 5909
spec 411 874 787
spec 5910 112 5911
spec 5899 5 5912
refl 5890
law 5914
subst 5891 5890 5886 5913 5915
= 1 127
imp 5917 89
* 3792 5841
= 3822 5919
imp 5920 89
all 5921
imp 5922 89
* 2401 364
s 5924
= 5880 5925
imp 5926 89
all 5927
imp 5928 89
* 5925 5
= 5880 5930
imp 5931 89
all 5932
imp 5933 89
imp 5929 5934
= 3742 17
imp 5936 89
all 5937
imp 5938 89
= 3742 69
imp 5940 89
all 5941
imp 5942 89
imp 5939 5943
all 5944
* 193 512
s 5946
spec 249 5947 787
spec 5945 3481 5948
spec 5935 5885 5949
= 7 364
imp 5951 89
all 5952
imp 5953 89
= 5855 5925
imp 5955 89
all 5956
imp 5957 89
imp 3819 5958
spec 5959 1 787
spec 209 127 3371
spec 252 1 787
spec 251 127 5962
mp 5839 5963 787
mp 1378 5961 5964
mp 5918 5965 787
mp 5954 5960 5966
mp 3826 5950 5967
mp 5923 787 5968
intro 5969
* 2401 112
s 5971
* 5925 5972
= 5855 5973
imp 5974 89
all 5975
imp 5976 89
subst 2833 1 127 787 2958
* 1491 690
s 5979
* 5980 1
= 5981 5
imp 5982 89
all 5983
imp 5984 89
* 5885 3481
= 1 5919
* 3792 1
* 1 3792
= 5988 5989
spec 66 3481 787
spec 5990 5885 5991
refl 5886
law 5993
subst 5987 5886 5986 5992 5994
* 563 519
s 5996
* 5997 1
= 5998 5841
imp 5999 89
all 6000
imp 6001 89
= 5981 5972
imp 6003 89
all 6004
imp 6005 89
* 5972 5
= 5981 6007
imp 6008 89
all 6009
imp 6010 89
imp 6006 6011
* 1706 934
s 6013
* 6014 1
= 6015 17
imp 6016 89
all 6017
imp 6018 89
= 6015 69
imp 6020 89
all 6021
imp 6022 89
imp 6019 6023
all 6024
* 561 512
s 6026
spec 249 6027 787
spec 6025 5885 6028
spec 6012 3481 6029
* 6027 17
= 6031 5885
spec 6000 17 787
mp 6032 6033 787
intro 6034
mp 6002 6030 6035
subst 5985 5986 5886 5995 6036
subst 5977 127 1 5978 6037
mp 5923 787 6038
intro 6039
mp 5918 5970 6040
intro 6041
dne 6042
subst 5884 5886 5890 5916 6043
intro 6044
gen 6045
mp 5876 5879 6046
intro 6047
mp 5866 787 6048
intro 6049
gen 6050
mp 5768 787 6051
intro 6052
dne 6053
mp 5850 787 6054
intro 6055
gen 6056
mp 5771 5835 6057
intro 6058
dne 6059
mp 5764 787 6060
intro 6061
gen 6062
mp 5682 5749 6063
intro 6064
dne 6065
intro 6066
intro 6067
gen 6068
mp 5697 5745 6069
mp 5685 5689 6070
intro 6071
intro 6072
gen 6073
gen 6074
mp 443 5678 6075
intro 6076
s 148
* 17 6078
+ 6079 5
* 112 6080
s 6081
= 6082 1
* 17 17
* 5 6084
* 1 6085
* 1 17
+ 6087 4746
+ 6086 6088
+ 51 6089
s 348
* 6091 6078
= 1 6092
= 6092 1
+ 51 4746
+ 51 6087
* 6095 6096
+ 51 4724
+ 51 4722
* 6098 6099
= 6100 1
+ 6086 4746
+ 6096 6102
* 5 4727
+ 6104 4724
+ 6099 6105
= 6106 1
+ 6087 6102
+ 51 6108
+ 4722 6105
+ 51 6110
= 6111 216
+ 6104 1
+ 4722 6113
+ 4722 1
+ 6104 6115
= 6114 6116
+ 4747 8
+ 4747 1
+ 5 6119
= 6118 6120
all 6121
spec 34 6087 787
spec 6122 6086 6123
spec 6117 4746 6124
refl 6109
law 6126
subst 6112 6108 6089 6125 6127
+ 6099 1
+ 51 6115
= 6129 6130
+ 4247 1
= 6132 5583
all 6133
spec 23 51 787
spec 6134 6087 6135
spec 6131 6102 6136
subst 6107 6109 6090 6128 6137
* 51 6096
* 4746 6096
+ 6139 6140
* 51 6099
* 4724 6099
+ 6142 6143
= 6144 1
+ 6096 6140
+ 6099 6143
= 6147 6129
= 6143 1
+ 4746 6086
+ 4724 1
+ 1 4724
= 6151 6152
spec 15 4746 787
spec 6153 6086 6154
* 4746 6087
+ 5044 6156
* 4724 51
* 4724 4722
+ 6158 6159
= 6160 1
+ 4746 6156
+ 4724 6159
= 6163 6151
= 6159 1
* 1 6084
* 5 6166
* 5 4726
* 17 6168
= 6169 1
* 64 6084
spec 5053 6084 5054
* 59 6084
* 69 4726
* 1 4726
= 6174 6175
= 70 6087
spec 66 5 787
spec 6177 1 6178
refl 6173
law 6180
subst 6176 59 64 6179 6181
= 1 6174
* 148 1
* 112 59
= 6184 6185
all 6186
spec 86 5 787
spec 6187 1 6188
spec 84 6084 6189
subst 6183 6173 6167 6190 6181
subst 6170 6173 6171 6182 6191
subst 6170 6171 6086 6172 6192
* 17 6087
* 5 6194
* 112 4722
* 17 6196
= 6197 70
= 6196 1
* 6087 17
* 4722 1
* 5 238
= 6201 6202
spec 85 17 4590
spec 6203 17 6204
* 70 17
* 148 112
= 6207 5240
= 238 5240
spec 66 17 787
spec 6209 1 6210
refl 6206
law 6212
subst 6208 70 6087 6211 6213
= 1 6207
spec 4983 1 4984
spec 6186 17 6216
subst 6215 6206 6194 6217 6213
subst 6199 6206 6200 6214 6218
subst 6199 6200 6166 6205 6219
refl 6195
law 6221
subst 6198 6194 6166 6220 6222
* 17 238
= 5071 6224
spec 6187 17 6188
spec 6225 6087 6226
subst 6165 6195 6167 6223 6227
subst 6165 6167 6086 6193 6228
refl 6162
law 6230
subst 6164 6156 6086 6229 6231
+ 1 6159
= 6160 6233
spec 53 4746 787
refl 6157
law 6236
subst 6234 5044 4746 6235 6237
subst 6161 6162 6150 6232 6238
* 4724 216
+ 6158 5071
= 6240 6241
* 4749 8
* 4749 5
+ 6244 4977
= 6243 6245
all 6246
spec 74 4746 787
spec 6247 51 6248
spec 6242 6087 6249
subst 6149 6157 6150 6239 6250
subst 6149 6150 6102 6155 6251
refl 6146
law 6253
subst 6148 6140 6102 6252 6254
+ 1 6143
= 6144 6256
= 6142 1
* 51 51
* 51 6087
+ 6259 6260
* 51 4722
+ 6259 6262
= 6263 1
+ 51 6260
+ 51 6262
= 6266 216
spec 56 6087 787
refl 6265
law 6269
subst 6267 6260 6087 6268 6270
+ 1 6262
= 6263 6272
spec 56 51 787
refl 6261
law 6275
subst 6273 6259 51 6274 6276
subst 6264 6265 6096 6271 6277
* 51 216
+ 6259 55
= 6279 6280
spec 5552 51 5553
spec 6281 6087 6282
subst 6258 6261 6096 6278 6283
refl 6141
law 6285
subst 6257 6139 6096 6284 6286
subst 6145 6146 6103 6255 6287
* 6098 1
+ 55 5071
= 6289 6290
spec 4251 4746 4252
spec 6291 6096 6292
subst 6101 6141 6103 6288 6293
subst 6101 6103 6090 6138 6294
* 6095 402
* 6098 6078
= 6297 6289
= 6078 1
+ 6087 51
+ 1 4722
= 6115 6301
spec 15 6087 787
spec 6302 51 6303
s 6087
+ 4722 51
= 1 6306
= 6306 1
+ 6087 0
s 6309
+ 4722 0
s 6311
= 6312 193
add0 6087
law 6314
refl 6310
law 6316
subst 6313 6309 6087 6315 6317
addS 6087 0
law 6319
subst 6308 6310 6305 6318 6320
refl 6300
law 6322
subst 6307 6300 6305 6321 6323
= 6078 193
refl 402
law 6326
subst 6325 70 6087 6211 6327
subst 6299 6305 6300 6324 6328
subst 6299 6300 6096 6304 6329
refl 6296
law 6331
subst 6298 402 6096 6330 6332
* 1 6078
= 6092 6334
= 6091 1
+ 4746 51
spec 6153 51 6154
s 4746
+ 4724 51
= 1 6340
= 6340 1
+ 4746 0
s 6343
+ 4724 0
s 6345
= 6346 193
add0 4746
law 6348
refl 6344
law 6350
subst 6347 6343 4746 6349 6351
addS 4746 0
law 6353
subst 6342 6344 6339 6352 6354
refl 6337
law 6356
subst 6341 6337 6339 6355 6357
= 6091 193
spec 6209 5 6210
refl 407
law 6361
subst 6359 69 4746 6360 6362
subst 6336 6339 6337 6358 6363
subst 6336 6337 6095 6338 6364
refl 408
law 6366
subst 6335 407 6095 6365 6367
subst 6094 6296 6097 6333 6368
subst 6094 6097 6090 6295 6369
subst 6093 408 6090 6370 6367
+ 6089 51
+ 4722 4724
+ 6104 6373
+ 6374 51
= 6375 1
+ 51 6088
+ 6086 6377
+ 6104 216
+ 51 6113
= 6379 6380
* 17 4752
+ 6382 8
+ 6382 1
+ 5 6384
= 6383 6385
all 6386
spec 34 6086 787
spec 6387 51 6388
spec 6381 6088 6389
+ 6088 51
+ 6086 6391
+ 6373 51
+ 6104 6393
= 6394 6113
= 6393 1
+ 6087 6095
+ 4722 216
= 6398 6130
spec 6122 51 6123
spec 6399 4746 6400
+ 6087 6337
+ 4722 6340
= 6403 6115
refl 6402
law 6405
subst 6404 6337 6095 6338 6406
+ 6373 1
+ 4722 6151
= 6408 6409
+ 4747 5
+ 6411 1
= 6412 6118
all 6413
spec 23 6087 787
spec 6414 4746 6415
spec 6410 51 6416
subst 6396 6402 6397 6407 6417
subst 6396 6397 6377 6401 6418
refl 6392
law 6420
subst 6395 6391 6377 6419 6421
+ 6374 1
+ 6104 6408
= 6423 6424
+ 6382 5
+ 6426 1
= 6427 6383
all 6428
spec 23 6086 787
spec 6429 6088 6430
spec 6425 51 6431
subst 6376 6392 6378 6422 6432
subst 6376 6378 6090 6390 6433
s 6089
= 1 6375
+ 6089 0
s 6437
+ 6374 0
s 6439
= 6440 193
add0 6089
law 6442
refl 6438
law 6444
subst 6441 6437 6089 6443 6445
addS 6089 0
law 6447
subst 6376 6438 6435 6446 6448
refl 6372
law 6450
subst 6436 6372 6435 6449 6451
= 6082 193
= 6081 1
* 1 4746
+ 6455 5
+ 1 6456
* 17 6457
* 5 4724
+ 6459 17
+ 5 6460
* 112 6461
= 6462 1
* 17 6456
+ 70 6464
* 112 6460
+ 148 6466
= 6467 1
+ 6087 6464
+ 4722 6466
= 6470 6115
= 6466 1
* 17 6455
+ 6473 69
* 112 6459
+ 6475 348
= 6476 1
+ 6086 69
+ 6104 348
= 6479 6113
refl 6478
law 6481
subst 6480 69 4746 6360 6482
+ 1 348
= 6476 6484
= 6475 1
* 17 4746
* 1 6487
* 5 5440
= 6489 59
= 5440 1
* 4746 17
spec 6225 17 6226
* 69 17
= 5446 5240
refl 6494
law 6496
subst 6495 69 4746 6360 6497
= 1 5446
* 348 1
* 112 70
= 6500 6501
spec 4983 5 4984
spec 6502 17 6503
subst 6499 6494 6487 6504 6497
subst 6491 6494 6492 6498 6505
subst 6491 6492 6085 6493 6506
refl 6488
law 6508
subst 6490 6487 6085 6507 6509
* 6087 4746
spec 6203 4746 6204
* 70 4746
* 148 4724
= 6514 4725
refl 6513
law 6516
subst 6515 70 6087 6211 6517
= 1 6514
spec 6186 4746 6216
subst 6519 6513 6473 6520 6517
subst 6486 6513 6511 6518 6521
subst 6486 6511 6488 6512 6522
subst 6486 6488 6086 6510 6523
refl 6474
law 6525
subst 6485 6473 6086 6524 6526
subst 6477 6478 6102 6483 6527
+ 6459 1
* 112 6529
+ 6475 238
= 6530 6531
spec 4950 6455 4951
spec 6532 5 6533
subst 6472 6474 6102 6528 6534
refl 6469
law 6536
subst 6471 6464 6102 6535 6537
+ 1 6466
= 6467 6539
refl 6465
law 6541
subst 6540 70 6087 6211 6542
subst 6468 6469 6108 6538 6543
spec 4950 1 4951
spec 4095 6456 6545
subst 6463 6465 6108 6544 6546
subst 6463 6108 6089 6125 6547
= 6081 238
= 6080 1
+ 6456 1
+ 6460 5
= 6552 1
+ 6455 13
+ 6459 8
+ 5 6529
= 6555 6556
* 17 4749
+ 6558 8
+ 6558 1
+ 5 6560
= 6559 6561
all 6562
spec 34 6455 787
spec 6563 1 6564
spec 6557 5 6565
+ 6455 8
+ 6459 18
= 6568 6529
refl 6567
law 6570
subst 6569 8 13 4296 6571
+ 6460 1
+ 6459 25
= 6573 6574
+ 6558 5
+ 6576 1
= 6577 6559
all 6578
spec 23 6455 787
spec 6579 5 6580
spec 6575 1 6581
subst 6553 6567 6554 6572 6582
subst 6553 6554 6457 6566 6583
= 6080 13
= 6079 1
* 5 6096
* 17 6099
= 6588 1
+ 5 6455
spec 3397 6455 3398
* 5 6087
+ 4079 6592
* 17 4722
+ 4082 6594
= 6595 1
+ 5 6592
+ 17 6594
= 6598 25
= 6594 1
* 64 17
spec 5053 17 5054
* 59 17
* 69 112
= 6604 5240
refl 6603
law 6606
subst 6605 59 64 6179 6607
= 1 6604
spec 84 17 6189
subst 6609 6603 6592 6610 6607
subst 6600 6603 6601 6608 6611
subst 6600 6601 6455 6602 6612
refl 6597
law 6614
subst 6599 6592 6455 6613 6615
+ 1 6594
= 6595 6617
refl 6593
law 6619
subst 6618 4079 5 4105 6620
subst 6596 6597 6590 6616 6621
spec 4112 6087 4113
subst 6589 6593 6590 6622 6623
subst 6589 6590 6456 6591 6624
= 6079 70
refl 403
law 6627
subst 6626 402 6096 6330 6628
subst 6586 6587 6456 6625 6629
refl 404
law 6631
subst 6585 403 6456 6630 6632
subst 6550 6551 6457 6584 6633
refl 405
law 6635
subst 6549 404 6457 6634 6636
subst 6454 6458 6089 6548 6637
refl 406
law 6639
subst 6453 405 6089 6638 6640
subst 6083 6435 6372 6452 6641
subst 6083 6372 6090 6434 6642
subst 6083 6090 408 6371 6643
gen 6644
gen 6645
gen 6646
mp 412 6077 6647
intro 6648
* 1769 5
* 6027 1
s 6651
= 6650 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
= 58 364
imp 6660 89
all 6661
spec 2057 193 787
spec 220 1 787
mp 220 6663 6664
= 113 127
imp 6666 89
all 6667
imp 6668 89
imp 635 186
imp 1918 6670
spec 5730 17 5731
spec 6671 112 6672
+ 193 5
= 6674 17
spec 421 5 787
+ 6 17
= 6677 1
+ 51 13
+ 168 5
= 1 6680
= 6680 1
+ 51 17
+ 6683 5
= 6684 1
+ 51 18
= 6686 216
refl 5583
law 6688
subst 6687 8 13 4296 6689
+ 6683 1
+ 51 25
= 6691 6692
spec 6134 5 6135
spec 6693 1 6694
subst 6685 5583 6679 6690 6695
= 6680 13
= 168 1
+ 5 51
spec 3397 51 3398
+ 17 51
= 1 6701
= 6701 1
+ 5 0
s 6704
+ 17 0
s 6706
= 6707 193
add0 5
law 6709
refl 6705
law 6711
subst 6708 6704 5 6710 6712
addS 5 0
law 6714
subst 6703 6705 6 6713 6715
refl 6699
law 6717
subst 6702 6699 6 6716 6718
subst 6698 6699 4247 6700 6719
refl 7
law 6721
subst 6697 6 4247 6720 6722
subst 6682 6132 6679 6696 6723
subst 6681 7 6679 6724 6722
+ 216 5
spec 6134 1 6135
spec 6133 5 6727
= 6677 42
= 6 1
+ 1 51
spec 15 1 787
spec 14 51 6732
= 1 6699
= 6699 1
+ 1 0
s 6736
= 6705 193
add0 1
law 6739
refl 6737
law 6741
subst 6738 6736 1 6740 6742
addS 1 0
law 6744
subst 6735 6737 193 6743 6745
refl 6731
law 6747
subst 6734 6731 193 6746 6748
subst 6730 6731 216 6733 6749
refl 6674
law 6751
subst 6729 193 216 6750 6752
subst 6678 6726 6679 6728 6753
subst 6678 6679 7 6725 6754
subst 6678 7 17 787 6755
mp 6675 6676 6756
intro 6757
mp 423 6673 6758
mp 6669 6759 787
mp 995 6665 6760
* 2206 5
s 5998
= 6762 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
* 1769 1
* 1768 1768
* 1768 6772
s 6773
= 6771 6774
imp 6775 89
all 6776
= 216 1768
imp 6778 89
all 6779
imp 6780 89
spec 346 380 787
= 216 568
imp 6783 89
all 6784
imp 6785 89
imp 229 6786
imp 3592 6787
spec 236 168 787
spec 6788 364 6789
mp 3588 6790 3624
mp 2096 6791 787
mp 6781 6782 6792
* 563 690
s 6794
* 6795 5
s 5981
= 6796 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
* 561 17
* 561 2205
* 6805 6806
+ 6807 5
* 2206 6808
= 6809 6763
imp 6810 89
all 6811
imp 6812 89
* 283 5
* 283 1768
* 6814 6815
+ 6816 1
spec 6802 6817 787
* 1769 6817
* 6027 6816
s 6820
= 6819 6821
spec 6811 6816 787
= 6809 1
* 1769 6816
+ 6825 6771
* 2206 6807
+ 6827 6762
= 6828 1
+ 6825 6774
* 2205 2205
* 2205 6831
s 6832
+ 6827 6833
= 6834 1
* 513 6816
s 6836
+ 6825 6837
* 903 6807
s 6839
+ 6827 6840
= 6841 1
+ 1769 513
* 6843 6816
s 6844
+ 2206 903
* 6846 6807
s 6847
* 1 6807
s 6849
= 6848 6850
= 1 5997
= 5997 1
+ 283 168
* 6854 512
s 6855
+ 561 283
* 6857 519
s 6858
= 6859 1
+ 1768 513
s 6861
= 1 6846
+ 2206 1
+ 2205 1
s 6865
= 6864 6866
spec 11 1768 787
spec 6867 513 6868
refl 6843
law 6870
subst 6863 6843 6862 6869 6871
= 6859 193
* 6857 1
+ 571 288
= 6874 6875
+ 563 5
* 6877 1
+ 2829 59
= 6878 6879
all 6880
spec 80 283 787
spec 6881 168 6882
spec 6876 512 6883
refl 6856
law 6885
subst 6873 6855 6861 6884 6886
subst 6860 6862 6843 6872 6887
* 1 519
s 6889
= 5997 6890
+ 283 17
s 6892
= 1 6857
addS 283 17
law 6895
refl 6854
law 6897
subst 6894 6854 6893 6896 6898
= 563 193
+ 561 112
= 1 6901
refl 6892
law 6903
subst 6902 6892 127 787 6904
refl 561
law 6906
subst 6900 127 6892 6905 6907
subst 4259 6893 6854 6899 6908
refl 6027
law 6910
subst 6891 561 6854 6909 6911
subst 6853 6856 6843 6888 6912
subst 6852 6027 6843 6913 6911
refl 6845
law 6915
subst 6851 6843 6027 6914 6916
+ 6825 6836
s 6918
+ 6827 6839
s 6920
= 6921 193
= 1 6847
* 6846 1
* 2206 1
* 903 1
+ 6925 6926
= 6924 6927
+ 6795 5
* 6929 1
* 6795 1
+ 6931 59
= 6930 6932
all 6933
spec 80 1769 787
spec 6934 513 6935
spec 6928 6816 6936
refl 6844
law 6938
subst 6923 6844 6918 6937 6939
refl 6919
law 6941
subst 6922 6918 6844 6940 6942
addS 6825 6836
law 6944
subst 6842 6919 6845 6943 6945
subst 6842 6845 6821 6917 6946
+ 6827 193
= 6834 6948
= 1 6839
= 6839 1
* 168 6814
* 512 6815
* 6952 6953
* 519 6806
* 1 6955
= 6956 6832
* 283 6805
= 1 6958
= 6958 1
* 168 5
* 283 6961
* 283 17
* 561 6963
= 6964 571
refl 6962
law 6966
subst 6965 6961 512 787 6967
+ 6459 4722
+ 4746 6969
+ 5 6970
= 1 6964
= 6964 1
+ 5 4746
* 4891 6974
* 4228 4729
= 6976 1
+ 6974 6969
+ 4729 1
+ 17 6151
= 6979 6980
spec 3985 4746 3986
spec 6981 6969 6982
* 51 6974
* 112 6974
+ 6984 6985
* 51 4729
* 127 4729
+ 6987 6988
= 6989 1
+ 6974 6985
+ 4729 6988
= 6992 6979
= 6988 1
+ 4722 6459
+ 1 4747
= 6119 6996
spec 15 4722 787
spec 6997 6459 6998
* 112 4746
+ 148 7000
* 127 4724
+ 146 7002
= 7003 1
+ 4722 7000
+ 4747 7002
= 7006 6119
= 7002 1
* 5 348
* 17 4717
= 7010 70
refl 7009
law 7012
subst 7011 348 4724 5145 7013
* 4722 17
* 4747 1
* 17 4593
= 7016 7017
spec 6187 112 6188
spec 7018 17 7019
* 148 17
* 146 112
= 7022 5240
refl 7021
law 7024
subst 7023 148 4722 5481 7025
= 1 7022
* 146 1
* 127 70
= 7028 7029
spec 5456 5 5457
spec 7030 17 7031
subst 7027 7021 7000 7032 7025
subst 7008 7021 7015 7026 7033
subst 7008 7015 7009 7020 7034
subst 7008 7009 6459 7014 7035
refl 7005
law 7037
subst 7007 7000 6459 7036 7038
+ 1 7002
= 7003 7040
refl 7001
law 7042
subst 7041 148 4722 5481 7043
subst 7004 7005 6995 7039 7044
* 127 25
+ 146 4593
= 7046 7047
* 364 8
+ 4595 4244
= 7049 7050
all 7051
spec 74 112 787
spec 7052 5 7053
spec 7048 4746 7054
subst 6994 7001 6995 7045 7055
subst 6994 6995 6969 6999 7056
refl 6991
law 7058
subst 6993 6985 6969 7057 7059
+ 1 6988
= 6989 7061
= 6987 1
* 51 4746
+ 4555 7064
+ 3603 5527
= 7066 1
+ 5 7064
+ 17 5527
= 7069 25
spec 56 4746 787
refl 7068
law 7072
subst 7070 7064 4746 7071 7073
+ 1 5527
= 7066 7075
refl 7065
law 7077
subst 7076 4555 5 5541 7078
subst 7067 7068 6974 7074 7079
spec 5548 4746 5554
subst 7063 7065 6974 7080 7081
refl 6986
law 7083
subst 7062 6984 6974 7082 7084
subst 6990 6991 6978 7060 7085
spec 5649 6974 5650
subst 6977 6986 6978 7086 7087
subst 6977 6978 6971 6983 7088
* 4891 6961
* 4228 6963
= 7091 5647
= 6963 1
* 6683 5
* 4891 17
= 7095 1
+ 4555 69
+ 3603 348
= 7098 1
+ 5 69
+ 17 348
= 7101 25
refl 7100
law 7103
subst 7102 69 4746 6360 7104
= 7098 6484
refl 7097
law 7107
subst 7106 4555 5 5541 7108
subst 7099 7100 6974 7105 7109
= 5628 5631
spec 4251 17 4252
spec 7111 5 7112
subst 7096 7097 6974 7110 7113
= 6963 6087
= 283 1
spec 1697 51 1698
= 1 5099
= 5099 1
= 5104 193
add0 17
law 7121
refl 6707
law 7123
subst 7120 6706 17 7122 7124
addS 17 0
law 7126
subst 7119 6707 168 7125 7127
refl 6701
law 7129
subst 7118 6701 168 7128 7130
subst 7116 6701 6683 7117 7131
refl 6961
law 7133
subst 7115 168 6683 7132 7134
subst 7093 7094 6974 7114 7135
refl 7090
law 7137
subst 7092 6961 6974 7136 7138
* 1 6963
= 6964 7140
subst 7141 283 4891 5117 6967
subst 6973 7090 6975 7139 7142
subst 6973 6975 6971 7089 7143
subst 6972 6962 6971 7144 6967
+ 5 4722
* 6683 7146
+ 17 4747
* 4891 7148
= 7149 1
+ 4746 6459
+ 7146 7151
+ 4724 6558
+ 7148 7153
= 7154 1
+ 4722 7151
+ 5 7156
+ 4747 7153
+ 17 7158
= 7159 25
= 7158 1
+ 4746 6995
+ 4747 6558
+ 4724 7163
= 7164 6151
refl 7162
law 7166
subst 7165 6995 6969 6999 7167
+ 4747 6151
+ 4724 6119
= 7169 7170
+ 4862 8
+ 4862 1
+ 5 7173
= 7172 7174
all 7175
spec 34 4722 787
spec 7176 4746 7177
spec 7171 6459 7178
subst 7161 7162 6970 7168 7179
refl 7157
law 7181
subst 7160 7156 6970 7180 7182
+ 7148 1
+ 17 6119
= 7184 7185
spec 3985 4722 3986
spec 7186 7151 7187
subst 7155 7157 6971 7183 7188
* 51 7146
* 17 7146
+ 7190 7191
* 51 7148
* 112 7148
+ 7193 7194
= 7195 1
+ 7146 7191
+ 7148 7194
= 7198 7184
= 7194 1
+ 69 6594
* 112 4747
+ 348 7202
= 7203 1
+ 4746 6594
+ 4724 7202
= 7206 6151
= 7202 1
* 4746 112
spec 6225 112 6226
* 348 127
= 7211 4585
refl 6604
law 7213
subst 7212 69 4746 6360 7214
= 1 7211
spec 6502 112 6503
subst 7216 6604 6594 7217 7214
subst 7208 6604 7209 7215 7218
subst 7208 7209 6459 7210 7219
refl 7205
law 7221
subst 7207 6594 6459 7220 7222
+ 1 7202
= 7203 7224
refl 7201
law 7226
subst 7225 69 4746 6360 7227
subst 7204 7205 7151 7223 7228
* 112 25
+ 348 238
= 7230 7231
spec 4950 5 4951
spec 7232 4722 7233
subst 7200 7201 7151 7229 7234
refl 7197
law 7236
subst 7199 7191 7151 7235 7237
+ 1 7194
= 7195 7239
= 7193 1
+ 4555 6262
* 51 4747
+ 3603 7243
= 7244 1
+ 5 6262
+ 17 7243
= 7247 25
spec 56 4722 787
refl 7246
law 7250
subst 7248 6262 4722 7249 7251
+ 1 7243
= 7244 7253
refl 7242
law 7255
subst 7254 4555 5 5541 7256
subst 7245 7246 7146 7252 7257
spec 5548 4722 5554
subst 7241 7242 7146 7258 7259
refl 7192
law 7261
subst 7240 7190 7146 7260 7262
subst 7196 7197 7152 7238 7263
spec 7111 7146 7112
subst 7150 7192 7152 7264 7265
subst 7150 7152 6971 7189 7266
* 6683 6814
* 4891 6805
= 7269 5628
= 6805 1
* 4891 5
* 4228 17
= 7273 1
+ 4555 148
+ 3603 146
= 7276 1
+ 5 148
+ 17 146
= 7279 25
refl 7278
law 7281
subst 7280 148 4722 5481 7282
+ 1 146
= 7276 7284
refl 7275
law 7286
subst 7285 4555 5 5541 7287
subst 7277 7278 7146 7283 7288
spec 5649 5 5650
subst 7274 7275 7146 7289 7290
= 6805 6087
refl 6814
law 7293
subst 7292 283 4891 5117 7294
subst 7271 7272 7146 7291 7295
refl 7268
law 7297
subst 7270 6814 7146 7296 7298
* 1 6805
= 6958 7300
refl 6952
law 7302
subst 7301 168 6683 7132 7303
subst 6960 7268 7147 7299 7304
subst 6960 7147 6971 7267 7305
subst 6960 6971 6962 7145 7306
subst 6960 6962 1768 6968 7307
subst 6959 6952 1768 7308 7303
* 2205 1
= 7310 6832
= 1 6955
= 6955 1
* 512 283
* 7314 1768
* 519 561
* 7316 2205
* 1 2205
= 7317 7318
* 519 1
= 7320 6889
spec 66 512 787
spec 7321 283 7322
refl 7315
law 7324
subst 7319 7314 1768 7323 7325
= 1 7317
* 7316 1
* 519 571
= 7328 7329
* 690 5
* 7331 1
* 690 59
= 7332 7333
all 7334
spec 86 512 787
spec 7335 283 7336
spec 7330 1768 7337
subst 7327 7315 6953 7338 7325
subst 7313 7315 6772 7326 7339
refl 6953
law 7341
subst 7312 6953 6772 7340 7342
refl 6773
law 7344
subst 7311 6772 6953 7343 7345
subst 6957 1768 6952 7309 7346
* 6805 1
* 903 7348
* 6958 7320
= 7349 7350
* 3699 59
* 690 1
* 568 7353
= 7352 7354
all 7355
* 2825 59
* 1317 70
= 7357 7358
all 7359
all 7360
spec 354 168 787
spec 7361 512 7362
spec 7356 6814 7363
spec 7351 6815 7364
subst 6951 6954 6773 7347 7365
refl 6836
law 7367
subst 6950 6836 6773 7366 7368
refl 6830
law 7370
subst 6949 6773 6836 7369 7371
subst 6835 6838 6821 6947 7372
+ 6827 1
= 6828 7374
refl 6826
law 7376
subst 7375 6771 6774 787 7377
subst 6829 6830 6821 7373 7378
+ 6807 1
* 2206 7380
+ 6827 6925
= 7381 7382
* 6795 8
+ 6796 6931
= 7384 7385
all 7386
spec 74 1769 787
spec 7387 6816 7388
spec 7383 1 7389
subst 6824 6826 6821 7379 7390
mp 6822 6823 7391
intro 7392
mp 6813 6818 7393
intro 7394
mp 6804 787 7395
intro 7396
gen 7397
mp 6777 6793 7398
intro 7399
dne 7400
mp 6770 787 7401
intro 7402
gen 7403
mp 6662 6761 7404
intro 7405
dne 7406
mp 6659 787 7407
intro 7408
gen 7409
mp 378 787 7410
intro 7411
dne 7412
intro 7413
intro 7414
intro 7415
intro 7416
gen 7417
gen 7418
gen 7419
gen 7420
mp 401 6649 7421
intro 7422
* 4717 69
= 7424 1
* 112 83
* 112 69
* 127 7427
= 7428 1
* 112 5052
* 146 148
= 1 7431
spec 7030 70 7031
refl 350
law 7434
subst 7432 350 7430 7433 7435
= 7428 4593
= 7427 1
* 17 148
= 1 7439
= 7439 1
= 7439 70
refl 5052
law 7443
subst 7442 70 6087 6211 7444
subst 7441 6592 6455 6613 7445
subst 7440 5052 6455 7446 7444
* 17 64
= 7000 1
* 1 69
= 7009 59
refl 7450
law 7452
subst 7451 69 4746 6360 7453
* 6087 5
spec 6203 5 6204
* 70 5
= 7021 6087
refl 7457
law 7459
subst 7458 70 6087 6211 7460
= 1 7021
spec 6186 5 6216
subst 7462 7457 7448 7463 7460
subst 7449 7457 7455 7461 7464
subst 7449 7455 7450 7456 7465
subst 7449 7450 6455 7454 7466
= 7427 238
refl 83
law 7469
subst 7468 59 64 6179 7470
subst 7438 7448 6455 7467 7471
subst 7438 6455 5052 7447 7472
refl 7426
law 7474
subst 7437 83 5052 7473 7475
subst 7429 7430 350 7436 7476
spec 5455 59 5458
subst 7425 7426 350 7477 7478
gen 7479
gen 7480
gen 7481
gen 7482
mp 355 7423 7483
intro 7484
spec 337 1 787
mp 229 7486 787
* 168 1
* 17 6084
s 7489
= 7488 7490
imp 7491 89
all 7492
imp 7493 89
s 59
* 6 7495
= 7496 341
spec 7492 7495 787
s 64
* 193 7499
* 1 1
* 1 7501
s 7502
= 7500 7503
subst 1104 5 193 787 2383
* 6 5
s 7506
* 737 7507
= 7508 1
+ 7501 7502
+ 7501 7510
+ 7501 7511
+ 1 7512
+ 1 7513
+ 1 7514
+ 51 7515
+ 51 7516
* 193 193
* 193 7518
s 7519
* 6 6
* 6 7521
s 7522
= 1 7523
= 7523 1
+ 7516 51
+ 339 340
+ 339 7527
+ 339 7528
+ 5 7529
+ 5 7530
+ 5 7531
+ 51 7532
+ 7533 51
= 7534 1
+ 7515 51
+ 51 7536
+ 7532 51
+ 51 7538
= 7539 216
= 7538 1
+ 51 7514
+ 1 7542
spec 5584 7514 5586
+ 7514 51
+ 1 7545
+ 7531 51
+ 5 7547
= 7548 8
= 7547 1
+ 51 7513
+ 1 7551
spec 5584 7513 5586
+ 7513 51
+ 1 7554
+ 7530 51
+ 5 7556
= 7557 8
= 7556 1
+ 51 7512
+ 1 7560
spec 5584 7512 5586
+ 7512 51
+ 1 7563
+ 7529 51
+ 5 7565
= 7566 8
= 7565 1
+ 51 7511
+ 7501 7569
+ 339 216
+ 339 1
+ 51 7572
= 7571 7573
+ 6084 8
+ 6084 1
+ 5 7576
= 7575 7577
all 7578
spec 34 7501 787
spec 7579 51 7580
spec 7574 7511 7581
+ 7511 51
+ 7501 7583
+ 7528 51
+ 339 7585
= 7586 7572
= 7585 1
+ 51 7510
+ 7501 7589
spec 7574 7510 7581
+ 7510 51
+ 7501 7592
+ 7527 51
+ 339 7594
= 7595 7572
= 7594 1
+ 51 7502
+ 7501 7598
spec 7574 7502 7581
+ 7502 51
+ 7501 7601
+ 340 51
+ 339 7603
= 7604 7572
+ 340 1
+ 1 340
= 7606 7607
spec 15 7502 787
spec 7608 51 7609
refl 7602
law 7611
subst 7605 7601 7598 7610 7612
+ 7527 1
+ 339 7606
= 7614 7615
+ 6084 5
+ 7617 1
= 7618 7575
all 7619
spec 23 7501 787
spec 7620 7502 7621
spec 7616 51 7622
subst 7597 7602 7599 7613 7623
subst 7597 7599 7589 7600 7624
refl 7593
law 7626
subst 7596 7592 7589 7625 7627
+ 7528 1
+ 339 7614
= 7629 7630
spec 7620 7510 7621
spec 7631 51 7632
subst 7588 7593 7590 7628 7633
subst 7588 7590 7569 7591 7634
refl 7584
law 7636
subst 7587 7583 7569 7635 7637
+ 7529 1
+ 339 7629
= 7639 7640
spec 7620 7511 7621
spec 7641 51 7642
subst 7568 7584 7570 7638 7643
subst 7568 7570 7560 7582 7644
refl 7564
law 7646
subst 7567 7563 7560 7645 7647
+ 7530 1
+ 5 7639
= 7649 7650
spec 22 7512 4028
spec 7651 51 7652
subst 7559 7564 7561 7648 7653
subst 7559 7561 7551 7562 7654
refl 7555
law 7656
subst 7558 7554 7551 7655 7657
+ 7531 1
+ 5 7649
= 7659 7660
spec 22 7513 4028
spec 7661 51 7662
subst 7550 7555 7552 7658 7663
subst 7550 7552 7542 7553 7664
refl 7546
law 7666
subst 7549 7545 7542 7665 7667
+ 7532 1
+ 5 7659
= 7669 7670
spec 22 7514 4028
spec 7671 51 7672
subst 7541 7546 7543 7668 7673
subst 7541 7543 7516 7544 7674
refl 7537
law 7676
subst 7540 7536 7516 7675 7677
+ 7533 1
+ 51 7669
= 7679 7680
spec 6134 7515 6135
spec 7681 51 7682
subst 7535 7537 7517 7678 7683
s 7516
= 1 7534
+ 7516 0
s 7687
+ 7533 0
s 7689
= 7690 193
add0 7516
law 7692
refl 7688
law 7694
subst 7691 7687 7516 7693 7695
addS 7516 0
law 7697
subst 7535 7688 7685 7696 7698
refl 7526
law 7700
subst 7686 7526 7685 7699 7701
= 7523 193
= 7522 1
+ 1 7501
+ 1 7705
+ 51 7706
* 216 7707
+ 5 339
+ 5 7709
+ 51 7710
* 4247 7711
= 7712 1
+ 1 7511
+ 7707 7714
+ 5 7528
+ 7711 7716
= 7717 1
+ 7706 7714
+ 51 7719
+ 7710 7716
+ 51 7721
= 7722 216
= 7721 1
+ 7705 7714
+ 1 7725
+ 7709 7716
+ 5 7727
= 7728 8
= 7727 1
+ 7501 7714
+ 1 7731
+ 339 7716
+ 5 7733
= 7734 8
+ 339 8
+ 5 7572
= 7736 7737
spec 7579 1 7580
spec 7738 7511 7739
refl 7732
law 7741
subst 7735 7731 7513 7740 7742
+ 7709 1
= 7744 7737
spec 22 7501 4028
spec 7745 7714 7746
subst 7730 7732 7514 7743 7747
refl 7726
law 7749
subst 7729 7725 7514 7748 7750
+ 7710 1
+ 5 7744
= 7752 7753
spec 22 7705 4028
spec 7754 7714 7755
subst 7724 7726 7515 7751 7756
refl 7720
law 7758
subst 7723 7719 7515 7757 7759
+ 7711 1
+ 51 7752
= 7761 7762
spec 6134 7706 6135
spec 7763 7714 7764
subst 7718 7720 7516 7760 7765
* 51 7707
* 1 7707
+ 7767 7768
* 51 7711
* 5 7711
+ 7770 7771
= 7772 1
+ 7707 7768
+ 7711 7771
= 7775 7761
= 7771 1
* 1 7706
+ 52 7778
* 5 7710
+ 4079 7780
= 7781 1
+ 1 7778
+ 5 7780
= 7784 8
= 7780 1
* 1 7705
+ 7501 7787
* 5 7709
+ 339 7789
= 7790 7572
* 5 8
+ 339 59
= 7792 7793
spec 73 1 4133
spec 7794 7501 7795
refl 7788
law 7797
subst 7791 7787 7510 7796 7798
spec 7794 7705 7795
subst 7786 7788 7511 7799 7800
refl 7783
law 7802
subst 7785 7778 7511 7801 7803
+ 1 7780
= 7781 7805
refl 7779
law 7807
subst 7806 52 1 4141 7808
subst 7782 7783 7714 7804 7809
spec 4148 7706 4149
subst 7777 7779 7714 7810 7811
refl 7774
law 7813
subst 7776 7768 7714 7812 7814
+ 1 7771
= 7772 7816
= 7770 1
* 51 7706
+ 6259 7819
* 51 7710
+ 6259 7821
= 7822 1
+ 51 7819
+ 51 7821
= 7825 216
= 7821 1
* 51 7705
+ 55 7828
* 51 7709
+ 4555 7830
= 7831 1
+ 1 7828
+ 5 7830
= 7834 8
= 7830 1
* 51 7501
+ 55 7837
* 51 339
+ 4555 7839
= 7840 1
+ 1 7837
+ 5 7839
= 7843 8
spec 56 7501 787
refl 7842
law 7846
subst 7844 7837 7501 7845 7847
+ 1 7839
= 7840 7849
refl 7838
law 7851
subst 7850 55 1 4652 7852
subst 7841 7842 7705 7848 7853
spec 5552 1 5553
spec 5551 7501 7855
subst 7836 7838 7705 7854 7856
refl 7833
law 7858
subst 7835 7828 7705 7857 7859
+ 1 7830
= 7831 7861
refl 7829
law 7863
subst 7862 55 1 4652 7864
subst 7832 7833 7706 7860 7865
spec 5551 7705 7855
subst 7827 7829 7706 7866 7867
refl 7824
law 7869
subst 7826 7819 7706 7868 7870
+ 1 7821
= 7822 7872
refl 7820
law 7874
subst 7873 6259 51 6274 7875
subst 7823 7824 7707 7871 7876
spec 6281 7706 6282
subst 7818 7820 7707 7877 7878
refl 7769
law 7880
subst 7817 7767 7707 7879 7881
subst 7773 7774 7715 7815 7882
spec 4251 1 4252
spec 4250 7707 7884
subst 7713 7769 7715 7883 7885
subst 7713 7715 7516 7766 7886
* 216 7518
* 4247 7521
= 7889 4248
= 7521 1
* 216 216
* 4247 4247
= 7893 1
+ 216 7705
spec 6133 7705 6727
* 1 216
+ 6279 7897
* 51 4247
* 5 4247
+ 7899 7900
= 7901 1
+ 216 7897
+ 4247 7900
= 7904 6132
= 7900 1
+ 52 7501
+ 4079 339
+ 1 339
= 7908 7909
refl 7907
law 7911
subst 7910 52 1 4141 7912
spec 4148 1 4149
subst 7906 7907 7705 7913 7914
refl 7903
law 7916
subst 7905 7897 7705 7915 7917
+ 1 7900
= 7901 7919
= 7899 1
+ 6259 4555
= 7922 1
+ 51 55
+ 51 4555
= 7925 216
refl 7924
law 7927
subst 7926 55 1 4652 7928
+ 1 4555
= 7922 7930
refl 6280
law 7932
subst 7931 6259 51 6274 7933
subst 7923 7924 216 7929 7934
spec 6281 1 6282
subst 7921 6280 216 7935 7936
refl 7898
law 7938
subst 7920 6279 216 7937 7939
subst 7902 7903 7895 7918 7940
spec 4250 216 7884
subst 7894 7898 7895 7941 7942
subst 7894 7895 7707 7896 7943
* 216 193
* 4247 6
= 7946 4248
refl 7945
law 7948
subst 7947 193 216 6750 7949
* 1 6
= 7521 7951
refl 7518
law 7953
subst 7952 193 216 6750 7954
subst 7891 7945 7892 7950 7955
subst 7891 7892 7707 7944 7956
refl 7888
law 7958
subst 7890 7518 7707 7957 7959
* 1 7521
= 7522 7961
refl 7519
law 7963
subst 7962 193 216 6750 7964
subst 7704 7888 7708 7960 7965
subst 7704 7708 7516 7887 7966
refl 7520
law 7968
subst 7703 7519 7516 7967 7969
subst 7525 7685 7526 7702 7970
subst 7525 7526 7517 7684 7971
subst 7524 7520 7517 7972 7969
+ 51 216
+ 51 7705
* 7974 7975
+ 51 4247
+ 51 7709
* 7977 7978
= 7979 1
+ 1 7714
+ 51 7981
+ 7975 7982
+ 5 7716
+ 51 7984
+ 7978 7985
= 7986 1
+ 7705 7982
+ 51 7988
+ 7709 7985
+ 51 7990
= 7991 216
= 7990 1
+ 7501 7982
+ 1 7994
+ 339 7985
+ 5 7996
= 7997 8
= 7996 1
+ 7501 7981
+ 51 8000
+ 339 7984
+ 51 8002
= 8003 216
= 8002 1
spec 7738 7714 7739
subst 8005 7732 7514 7743 8006
refl 8001
law 8008
subst 8004 8000 7514 8007 8009
spec 7574 7981 7581
subst 7999 8001 7542 8010 8011
refl 7995
law 8013
subst 7998 7994 7542 8012 8014
spec 7745 7982 7746
subst 7993 7995 7543 8015 8016
subst 7993 7543 7516 7544 8017
refl 7989
law 8019
subst 7992 7988 7516 8018 8020
+ 7978 1
+ 51 7744
= 8022 8023
spec 6134 7705 6135
spec 8024 7982 8025
subst 7987 7989 7517 8021 8026
* 51 7975
* 216 7975
+ 8028 8029
* 51 7978
* 4247 7978
+ 8031 8032
= 8033 1
+ 7975 8029
+ 7978 8032
= 8036 8022
= 8032 1
+ 1 7510
+ 7975 8039
+ 5 7527
+ 7978 8041
= 8042 1
+ 7705 8039
+ 51 8044
+ 7709 8041
+ 51 8046
= 8047 216
= 8046 1
+ 7501 8039
+ 1 8050
+ 339 8041
+ 5 8052
= 8053 8
spec 7738 7510 7739
refl 8051
law 8056
subst 8054 8050 7714 8055 8057
spec 7745 8039 7746
subst 8049 8051 7981 8058 8059
refl 8045
law 8061
subst 8048 8044 7981 8060 8062
spec 8024 8039 8025
subst 8043 8045 7982 8063 8064
* 1 7975
+ 8028 8066
* 5 7978
+ 8031 8068
= 8069 1
+ 7975 8066
+ 7978 8068
= 8072 8022
= 8068 1
+ 52 7787
+ 4079 7789
= 8076 1
+ 1 7787
+ 5 7789
= 8079 8
refl 8078
law 8081
subst 8080 7787 7510 7796 8082
+ 1 7789
= 8076 8084
refl 8075
law 8086
subst 8085 52 1 4141 8087
subst 8077 8078 8039 8083 8088
spec 4148 7705 4149
subst 8074 8075 8039 8089 8090
refl 8071
law 8092
subst 8073 8066 8039 8091 8093
+ 1 8068
= 8069 8095
= 8031 1
+ 6259 7828
+ 6259 7830
= 8099 1
+ 51 7828
+ 51 7830
= 8102 216
refl 8101
law 8104
subst 8103 7828 7705 7857 8105
= 8099 7861
refl 8098
law 8108
subst 8107 6259 51 6274 8109
subst 8100 8101 7975 8106 8110
spec 6281 7705 6282
subst 8097 8098 7975 8111 8112
refl 8067
law 8114
subst 8096 8028 7975 8113 8115
subst 8070 8071 8040 8094 8116
spec 4250 7975 7884
subst 8038 8067 8040 8117 8118
subst 8038 8040 7982 8065 8119
refl 8035
law 8121
subst 8037 8029 7982 8120 8122
+ 1 8032
= 8033 8124
refl 8030
law 8126
subst 8125 8028 7975 8113 8127
subst 8034 8035 7983 8123 8128
* 7977 1
+ 55 4248
= 8130 8131
spec 4251 216 4252
spec 8132 7975 8133
subst 7980 8030 7983 8129 8134
subst 7980 7983 7517 8027 8135
* 193 1
s 8137
* 7974 8138
* 7977 7507
= 8140 8130
= 7507 1
+ 7705 51
+ 7709 51
= 8144 1
+ 51 7501
+ 1 8146
spec 5584 7501 5586
+ 7501 51
+ 1 8149
+ 339 51
+ 5 8151
= 8152 8
= 7572 7909
spec 15 7501 787
spec 8154 51 8155
refl 8150
law 8157
subst 8153 8149 8146 8156 8158
spec 7745 51 7746
subst 8145 8150 8147 8159 8160
subst 8145 8147 7975 8148 8161
s 7705
= 1 8144
+ 7705 0
s 8165
+ 7709 0
s 8167
= 8168 193
add0 7705
law 8170
refl 8166
law 8172
subst 8169 8165 7705 8171 8173
addS 7705 0
law 8175
subst 8145 8166 8163 8174 8176
refl 8143
law 8178
subst 8164 8143 8163 8177 8179
= 7507 193
= 7506 1
* 216 1
* 4247 5
= 8184 1
+ 55 7501
+ 4555 339
= 8187 7909
refl 8186
law 8189
subst 8188 55 1 4652 8190
spec 4250 1 7884
subst 8185 8186 7705 8191 8192
= 7506 64
refl 8137
law 8195
subst 8194 193 216 6750 8196
subst 8182 8183 7705 8193 8197
refl 8138
law 8199
subst 8181 8137 7705 8198 8200
subst 8142 8163 8143 8180 8201
subst 8142 8143 7975 8162 8202
refl 8139
law 8204
subst 8141 8138 7975 8203 8205
* 1 7507
= 7508 8207
s 193
= 737 1
+ 216 51
+ 4247 51
= 8212 1
+ 51 6731
+ 51 6699
= 8215 216
refl 8214
law 8217
subst 8216 6731 216 6733 8218
spec 6133 51 6727
subst 8213 8214 7974 8219 8220
s 216
= 1 8212
+ 216 0
s 8224
+ 4247 0
s 8226
= 8227 193
add0 216
law 8229
refl 8225
law 8231
subst 8228 8224 216 8230 8232
addS 216 0
law 8234
subst 8213 8225 8222 8233 8235
refl 8211
law 8237
subst 8223 8211 8222 8236 8238
= 737 193
refl 8209
law 8241
subst 8240 193 216 6750 8242
subst 8210 8222 8211 8239 8243
subst 8210 8211 7974 8221 8244
* 8209 8138
refl 8246
law 8247
subst 8208 8209 7974 8245 8248
subst 7509 8139 7976 8206 8249
subst 7509 7976 7517 8136 8250
subst 7509 7517 7520 7973 8251
subst 7504 193 5 7505 8252
mp 7497 7498 8253
intro 8254
mp 7494 787 8255
intro 8256
gen 8257
mp 196 7487 8258
intro 8259
dne 8260
intro 8261
gen 8262
mp 347 7485 8263
intro 8264
spec 198 1 787
= 0 1
imp 8267 89
imp 229 8268
spec 189 0 787
spec 8269 1 8270
mp 229 8271 787
subst 2833 1 0 787 2958
mp 8267 8272 8273
intro 8274
mp 192 8266 8275
intro 8276
gen 8277
mp 338 8265 8278
intro 8279
imp 316 89
all 8281
= 2634 17
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 616 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
* 193 5
spec 300 8293 787
spec 8292 17 8294
imp 624 89
all 8296
imp 8297 89
spec 8296 1 787
imp 2641 624
* 381 1
+ 8301 5
= 8302 512
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
imp 1542 8307
imp 8308 89
imp 8309 1963
all 8310
= 309 519
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 307 8316
imp 8317 89
= 519 318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 307 8323
imp 8324 89
imp 8318 8325
all 8326
all 8327
spec 329 112 787
spec 8328 17 8329
spec 8311 5 8330
spec 8300 1 8331
mp 316 8332 787
mp 325 8299 8333
intro 8334
mp 8298 787 8335
intro 8336
gen 8337
mp 8282 8295 8338
intro 8339
dne 8340
gen 8341
gen 8342
gen 8343
mp 336 8280 8344
intro 8345
mp 315 787 2764
intro 8347
dne 8348
mp 307 787 8349
mp 313 787 787
intro 8351
intro 8352
mp 315 787 8353
intro 8354
dne 8355
spec 464 1 787
= 364 1
= 1 2777
subst 8359 309 127 787 2788
subst 8358 309 318 2789 8360
mp 319 8357 8361
intro 8362
mp 466 787 8363
intro 8364
gen 8365
mp 312 8356 8366
intro 8367
dne 8368
mp 322 8350 8369
intro 8370
intro 8371
gen 8372
gen 8373
gen 8374
gen 8375
mp 330 8346 8376
intro 8377
= 289 168
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 287 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 299 8388
all 8389
= 7 168
imp 8391 89
all 8392
imp 8393 89
+ 7488 5
= 8395 0
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8394 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
ind 299
+ 58 0
= 8407 0
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 220 8412
imp 8413 89
spec 8403 0 787
mp 220 787 6664
* 193 0
+ 8417 0
= 8418 0
spec 8409 0 787
* 6 0
+ 8421 0
= 8422 1
mul0 193
law 8424
add0 8417
law 8426
subst 8423 8417 0 8425 8427
mp 8419 8420 8428
intro 8429
mp 8411 8416 8430
intro 8431
mp 8414 8415 8432
intro 8433
mp 8405 8406 8434
+ 571 5
= 8436 283
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 5753 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
mp 293 787 787
intro 8447
intro 8448
mp 295 787 8449
intro 8450
dne 8451
+ 2829 5
= 8453 561
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 5839 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
= 6 283
imp 8464 89
+ 739 1
= 8466 561
imp 8467 89
all 8468
imp 8469 89
+ 571 168
= 8471 283
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
imp 8470 8476
imp 8477 89
spec 8461 6 787
imp 6698 89
s 283
+ 8481 1
= 8482 5
imp 8483 89
all 8484
imp 8485 89
imp 8480 8486
imp 795 8487
spec 210 6 787
spec 8488 283 8489
mp 1939 8490 787
mp 8465 8491 787
mp 8470 787 8492
+ 288 6
= 8494 168
spec 8473 1 787
+ 568 168
= 8497 1
s 289
s 2811
= 8500 193
refl 8499
law 8502
subst 8501 289 17 787 8503
addS 288 5
law 8505
subst 8498 8499 168 8504 8506
mp 8495 8496 8507
intro 8508
mp 8475 8493 8509
intro 8510
mp 8478 8479 8511
intro 8512
mp 8463 787 8513
intro 8514
+ 571 0
= 8516 283
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 3592 8521
imp 8522 89
spec 8461 0 787
spec 220 112 787
mp 3592 787 8525
* 283 193
+ 8527 0
= 8528 168
spec 8518 193 787
+ 3264 0
= 8531 1
+ 288 283
= 3104 1
+ 64 1
+ 64 168
= 8535 8536
= 1 561
= 1 168
refl 6
law 8540
subst 8539 6 283 787 8541
refl 283
law 8543
subst 8538 283 6 8542 8544
+ 58 6
refl 8546
law 8547
subst 8537 6 283 8545 8548
subst 8534 8494 168 8507 8549
mulS 283 1
law 8551
add0 8527
law 8553
subst 8532 8527 8533 8552 8554
subst 8532 8533 168 8550 8555
mp 8529 8530 8556
intro 8557
mp 8520 8526 8558
intro 8559
mp 8523 8524 8560
intro 8561
mp 8463 787 8562
intro 8563
mp 8465 8515 8564
intro 8565
dne 8566
mp 8463 787 8567
intro 8568
gen 8569
mp 292 8452 8570
intro 8571
dne 8572
intro 8573
mp 295 787 2993
intro 8575
dne 8576
mp 287 8574 8577
mp 8446 787 8578
intro 8579
gen 8580
mp 298 787 8581
intro 8582
dne 8583
intro 8584
gen 8585
mp 8390 8435 8586
gen 8587
mp 301 8378 8588
intro 8589
= 8 283
imp 8591 89
all 8592
imp 8593 89
imp 8594 268
imp 229 8595
all 8596
imp 8597 272
imp 8598 89
imp 8599 89
imp 229 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 280 8605
all 8606
= 8 0
imp 8608 89
all 8609
imp 8610 89
imp 8611 268
imp 229 8612
all 8613
imp 8614 200
imp 8615 89
imp 8616 89
imp 229 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
ind 280
= 59 168
imp 8624 89
all 8625
imp 8626 89
imp 8611 8627
imp 229 8628
all 8629
imp 102 89
imp 8630 8631
imp 8632 89
imp 8633 89
imp 220 8634
imp 8635 89
spec 8620 193 787
= 216 0
imp 8638 89
all 8639
imp 8640 89
spec 181 0 787
imp 108 229
imp 225 8643
all 8644
spec 125 51 787
spec 8645 1 8646
spec 8644 0 8647
mp 229 8648 787
mp 8611 8649 787
mp 8641 8642 8650
intro 8651
dne 8652
intro 8653
intro 8654
gen 8655
mp 8630 787 8656
mp 102 8657 1173
intro 8658
mp 8633 8416 8659
intro 8660
mp 8636 8637 8661
intro 8662
mp 8622 8623 8663
= 8 561
imp 8665 89
all 8666
imp 8667 89
imp 8668 268
imp 229 8669
all 8670
imp 635 89
imp 8671 8672
imp 8673 89
imp 8674 89
imp 229 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
* 5 168
= 216 8681
imp 8682 89
all 8683
imp 8684 89
* 17 283
= 59 8686
imp 8687 89
all 8688
imp 8689 89
imp 8594 8690
imp 229 8691
all 8692
= 113 8681
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8693 8698
imp 8699 89
imp 8700 89
imp 8685 8701
imp 8702 89
spec 8678 7951 787
= 216 168
imp 8705 89
all 8706
imp 8707 89
spec 236 1 787
spec 235 6 8709
mp 229 8710 787
spec 220 5 787
mp 8708 8711 8712
mp 8685 787 8713
imp 8539 89
= 70 112
imp 8716 89
all 8717
imp 8718 89
= 70 148
imp 8720 89
all 8721
imp 8722 89
imp 8719 8723
spec 249 1 787
spec 248 5 8725
spec 8724 168 8726
imp 363 416
imp 229 8728
spec 8729 1 787
mp 229 8730 787
spec 251 17 5962
spec 209 168 3371
mp 8594 8733 787
mp 8715 8734 787
mp 287 8732 8735
mp 264 8731 8736
mp 268 8727 8737
mp 8690 787 8738
intro 8739
= 64 8681
spec 8688 5 787
= 6087 8686
subst 2833 1 168 787 2958
* 1 283
= 288 8745
spec 66 168 787
spec 8746 5 8747
subst 8743 168 1 8744 8748
mp 8741 8742 8749
intro 8750
mp 8690 787 8751
intro 8752
mp 8715 8740 8753
intro 8754
dne 8755
intro 8756
intro 8757
gen 8758
mp 8693 787 8759
= 8 8681
imp 8761 89
all 8762
imp 8763 89
spec 1689 1 1690
spec 3532 7951 8765
mp 121 8766 787
spec 259 1 787
spec 258 6 8768
mp 8708 8769 8712
mp 8764 8767 8770
mp 8697 8760 8771
intro 8772
mp 8700 8714 8773
intro 8774
mp 8703 8704 8775
intro 8776
intro 8777
mp 121 787 787
intro 8779
intro 8780
mp 273 787 8781
intro 8782
dne 8783
mp 121 8778 8784
intro 8785
mp 271 787 787
intro 8787
intro 8788
mp 273 787 8789
intro 8790
dne 8791
mp 271 8786 8792
intro 8793
mp 274 787 787
intro 8795
intro 8796
mp 276 787 8797
intro 8798
dne 8799
mp 274 8794 8800
intro 8801
mp 276 787 1896
intro 8803
dne 8804
mp 229 8802 8805
intro 8806
mp 277 8807 787
mp 8680 787 8808
intro 8809
gen 8810
mp 279 787 8811
intro 8812
dne 8813
intro 8814
gen 8815
mp 8607 8664 8816
gen 8817
mp 282 8590 8818
intro 8819
+ 4082 1
= 8821 69
imp 8822 89
all 8823
imp 8824 89
= 25 4082
imp 8826 89
all 8827
imp 8828 89
= 113 4936
imp 8830 89
all 8831
imp 8832 89
+ 4936 1
= 8834 5
imp 8835 89
all 8836
imp 8837 89
imp 8838 121
imp 8833 8839
spec 3533 4079 3534
spec 8840 59 8841
= 5 4079
spec 3378 4079 3379
= 1 4082
refl 4079
law 8846
subst 8845 4079 5 4105 8847
mp 8843 8844 8848
mp 8829 8842 8849
= 8834 148
imp 8851 89
all 8852
imp 8853 89
imp 229 8854
imp 979 8855
= 147 4947
imp 8857 89
all 8858
imp 8859 89
imp 108 8860
imp 3584 8861
all 8862
= 1370 112
imp 8864 89
all 8865
imp 8866 89
* 364 17
+ 8868 1
= 8869 148
imp 8870 89
all 8871
imp 8872 89
imp 108 8873
imp 8867 8874
all 8875
all 8876
spec 157 5 787
spec 8877 5 8878
spec 8863 51 8879
spec 8856 1 8880
mp 1931 8881 1933
mp 229 8882 787
mp 8825 8850 8883
intro 8884
gen 8885
gen 8886
mp 260 8820 8887
intro 8888
+ 6701 1
= 8890 6699
imp 8891 89
all 8892
imp 8893 89
= 4814 18
imp 8895 89
all 8896
imp 8897 89
imp 8898 3530
all 8899
spec 166 5 787
spec 8900 1 8901
spec 164 51 8902
= 169 6699
imp 8904 89
all 8905
imp 8906 89
= 8890 168
imp 8908 89
all 8909
imp 8910 89
+ 5099 1
= 8912 283
imp 8913 89
all 8914
imp 8915 89
= 8912 5
imp 8917 89
all 8918
imp 8919 89
imp 795 8920
imp 8916 8921
+ 4260 1
= 8923 17
imp 8924 89
all 8925
imp 8926 89
= 8923 5
imp 8928 89
all 8929
imp 8930 89
imp 108 8931
imp 8927 8932
all 8933
spec 125 6699 787
spec 8934 6 8935
spec 8922 6731 8936
= 6699 6
imp 6703 8920
spec 110 6699 787
spec 8939 6 8940
subst 8539 6 4247 6720 8541
subst 6703 4247 6 8942 6700
mp 8938 8941 8943
mp 8911 8937 8944
= 7 6699
imp 8946 89
all 8947
imp 8948 89
= 665 168
imp 8950 89
all 8951
imp 8952 89
imp 186 795
imp 8953 8954
spec 1087 193 1088
spec 8955 6731 8956
mp 173 8957 787
= 193 6731
imp 6730 186
spec 110 193 787
spec 8960 6731 8961
subst 6734 6731 216 6733 6748
subst 6730 216 6731 8963 6750
mp 8959 8962 8964
mp 8949 8958 8965
mp 8907 8945 8966
mp 8894 8903 8967
intro 8968
gen 8969
gen 8970
mp 253 8889 8971
intro 8972
= 4593 348
imp 8974 89
all 8975
imp 8976 89
* 112 64
= 8978 69
spec 8975 64 787
* 127 4746
= 8981 1
* 238 5
* 4947 17
= 8984 6087
refl 8983
law 8986
subst 8985 238 17 787 8987
= 1 8984
spec 5456 1 5457
spec 4982 5 8990
subst 8989 8983 8978 8991 8987
subst 8982 8983 69 8988 8992
mp 8979 8980 8993
intro 8994
mp 8977 787 8995
intro 8996
gen 8997
mp 241 787 8998
intro 8999
dne 9000
intro 9001
gen 9002
gen 9003
gen 9004
mp 250 8973 9005
intro 9006
+ 6259 1
= 9008 69
imp 9009 89
all 9010
imp 9011 89
= 216 6259
imp 9013 89
all 9014
imp 9015 89
= 9008 5
imp 9017 89
all 9018
imp 9019 89
imp 9020 229
imp 9016 9021
spec 8645 6259 8646
spec 9022 59 9023
= 51 6259
= 51 1
imp 9026 229
spec 110 51 787
spec 9027 6259 9028
= 1 6259
refl 6259
law 9031
subst 9030 6259 51 6274 9032
mp 9025 9029 9033
mp 9016 9024 9034
= 9008 148
imp 9036 89
all 9037
imp 9038 89
imp 229 9039
imp 493 9040
= 3604 4947
imp 9042 89
all 9043
imp 9044 89
imp 108 9045
imp 359 9046
all 9047
spec 3619 5 3620
spec 9048 51 9049
spec 9041 1 9050
mp 225 9051 787
mp 229 9052 787
mp 9012 9035 9053
intro 9054
intro 9055
gen 9056
gen 9057
mp 237 9007 9058
intro 9059
imp 97 220
spec 175 0 787
spec 9061 1 9062
mp 97 9063 5735
gen 9064
mp 221 9060 9065
intro 9066
spec 1087 1 1088
spec 5729 5 9068
spec 2355 1 2356
mp 108 9070 787
mp 187 9071 787
mp 186 9069 9072
mp 204 9073 787
mp 1069 1070 9074
intro 9075
dne 9076
intro 9077
intro 9078
gen 9079
gen 9080
mp 215 9067 9081
intro 9082
mp 192 8266 787
= 562 112
imp 9085 89
all 9086
imp 9087 89
spec 9086 1 787
+ 561 5
= 9090 1
= 1 133
refl 135
law 9093
subst 9092 135 17 787 9094
subst 1200 17 135 9095 1202
= 9090 128
+ 51 1696
+ 112 193
+ 127 6
= 1 9100
= 9100 1
+ 112 216
+ 127 4247
= 9104 1
+ 51 113
+ 51 1477
= 9107 216
spec 4485 1 4486
refl 9106
law 9110
subst 9108 113 1696 9109 9111
+ 127 216
+ 51 128
= 9113 9114
spec 4497 51 4498
spec 9115 1 9116
subst 9105 9106 9098 9112 9117
= 9100 128
refl 9099
law 9120
subst 9119 193 216 6750 9121
subst 9102 9103 9098 9118 9122
subst 9101 9099 9098 9123 9121
+ 4891 1
+ 4228 5
= 9126 1
+ 4228 1
= 9128 9114
spec 6134 112 6135
spec 9129 1 9130
subst 9127 9106 9098 9112 9131
= 9090 13
refl 665
law 9134
subst 9133 283 4891 5117 9135
subst 9091 9125 9098 9132 9136
subst 9091 9098 9099 9124 9137
subst 9097 193 5 7505 9138
subst 9091 135 17 9096 9139
mp 5724 9089 9140
intro 9141
mp 9088 787 9142
intro 9143
gen 9144
mp 196 9084 9145
intro 9146
dne 9147
mp 5727 787 9148
intro 9149
= 112 113
= 1 5103
refl 6706
law 9153
subst 9152 6706 17 7122 9154
subst 9151 0 1 8273 9155
subst 1185 25 5 787 9156
mp 37 787 9157
intro 9158
dne 9159
mp 5727 787 9160
intro 9161
mp 192 9150 9162
intro 9163
dne 9164
mp 5727 787 9165
intro 9166
gen 9167
mp 107 787 9168
intro 9169
dne 9170
intro 9171
intro 9172
gen 9173
gen 9174
mp 211 9083 9175
intro 9176
imp 186 89
= 8 168
imp 9179 89
all 9180
imp 9181 89
imp 9178 9182
all 9183
imp 206 9184
all 9185
imp 97 89
imp 9187 8611
all 9188
ind 206
mp 97 787 5735
intro 9191
dne 9192
intro 9193
gen 9194
mp 9189 9190 9195
= 25 283
imp 9197 89
all 9198
imp 9199 89
spec 175 1 787
spec 174 17 9201
imp 8672 363
spec 9203 1 787
imp 635 1194
spec 175 17 787
spec 9205 1 9206
mp 121 9207 787
subst 1084 193 5 7505 9208
mp 5727 787 9209
intro 9210
mp 272 9204 9211
mp 264 9202 9212
subst 8668 193 5 7505 9213
mp 9200 787 9214
intro 9215
gen 9216
mp 196 9084 9217
intro 9218
dne 9219
mp 9182 787 9220
intro 9221
spec 97 6 787
subst 8594 0 1 8273 9223
mp 9182 787 9224
intro 9225
mp 192 9222 9226
intro 9227
dne 9228
intro 9229
gen 9230
intro 9231
gen 9232
mp 9186 9196 9233
mp 207 9177 9234
intro 9235
= 193 0
imp 9237 89
= 6 193
imp 9239 89
all 9240
imp 9241 89
imp 9238 9242
imp 198 9243
all 9244
= 0 0
imp 9246 89
= 0 193
imp 9248 89
all 9249
imp 9250 89
imp 9247 9251
ind 198
refl 0
law 9254
mp 9246 787 9255
intro 9256
dne 9257
intro 9258
mp 9252 9253 9259
= 193 193
spec 9240 1 787
refl 193
law 9263
mp 9261 9262 9264
intro 9265
intro 9266
intro 9267
gen 9268
mp 9245 9260 9269
mp 199 9236 9270
intro 9271
mp 186 9069 787
spec 109 5 1230
subst 1104 5 1 787 2383
mp 2833 9274 9275
mp 204 9273 9276
mp 1069 1070 9277
intro 9278
intro 9279
gen 9280
gen 9281
mp 190 9272 9282
intro 9283
nz 1
law 9285
+ 5 193
= 9287 6704
+ 1 6
= 9289 6736
= 6 0
imp 9290 9291
+ 1 168
= 9293 13
= 168 5
imp 9294 9295
all 9296
spec 46 193 787
spec 9297 0 9298
spec 9292 5 9299
+ 17 6
= 9301 1
= 1 6706
refl 6704
law 9304
subst 9303 6704 5 6710 9305
subst 6682 5 6704 9306 787
+ 17 4247
= 9308 1
+ 17 216
= 9310 6692
spec 4338 51 4339
spec 9311 1 9312
subst 9309 5583 6679 6690 9313
= 9301 25
refl 9287
law 9316
subst 9315 193 216 6750 9317
subst 9302 5582 6679 9314 9318
subst 9302 6679 7 6725 9319
subst 9302 7 6704 9307 9320
mp 9288 9300 9321
mp 9237 9286 9322
mp 89 787 9323
intro 9324
gen 9325
mp 179 787 9326
intro 9327
dne 9328
intro 9329
gen 9330
mp 182 9284 9331
intro 9332
spec 8951 1 787
+ 283 5
= 9335 193
= 1 135
refl 25
law 9338
subst 9337 25 5 787 9339
subst 1104 5 25 9340 2383
= 9335 1
+ 51 42
s 25
s 135
= 1 9345
= 9345 1
+ 42 51
+ 5 112
+ 9349 51
= 9350 1
+ 1 6683
spec 5584 17 5586
+ 1 6701
+ 5 5099
= 9355 8
refl 9354
law 9357
subst 9356 6701 6683 7117 9358
+ 9349 1
= 9360 4336
spec 22 17 4028
spec 9361 51 9362
subst 9351 9354 9352 9359 9363
subst 9351 9352 9343 9353 9364
s 42
= 1 9350
+ 42 0
s 9368
+ 9349 0
s 9370
= 9371 193
add0 42
law 9373
refl 9369
law 9375
subst 9372 9368 42 9374 9376
addS 42 0
law 9378
subst 9351 9369 9366 9377 9379
refl 9348
law 9381
subst 9367 9348 9366 9380 9382
= 9345 193
spec 1697 1 1698
refl 9344
law 9386
subst 9384 25 42 9385 9387
subst 9347 9366 9348 9383 9388
subst 9347 9348 9343 9365 9389
subst 9346 9344 9343 9390 9387
+ 4891 5
= 9392 1
+ 51 135
= 9394 216
refl 6692
law 9396
subst 9395 25 42 9385 9397
= 9125 9106
spec 6134 17 6135
spec 9399 1 9400
subst 9393 6692 9343 9398 9401
= 9335 13
refl 169
law 9404
subst 9403 168 6683 7132 9405
subst 9342 6691 9343 9402 9406
subst 9342 9343 9344 9391 9407
subst 9336 25 5 9341 9408
mp 170 9334 9409
intro 9410
mp 8953 787 9411
intro 9412
gen 9413
mp 107 787 9414
intro 9415
dne 9416
intro 9417
gen 9418
gen 9419
mp 176 9333 9420
intro 9421
spec 130 1 787
+ 113 5
= 9424 18
= 4814 113
= 1477 112
imp 9426 9427
= 1287 8
= 1286 5
imp 9429 9430
all 9431
spec 40 113 787
spec 9432 17 9433
spec 9428 5 9434
+ 1477 17
= 9436 1
+ 1 9349
+ 133 5
= 1 9439
= 9439 1
+ 17 127
+ 9442 5
= 9443 1
+ 5 1696
spec 32 112 4354
+ 17 1477
= 9447 25
refl 4336
law 9449
subst 9448 113 1696 9109 9450
+ 9442 1
+ 17 128
= 9452 9453
spec 3985 112 3986
spec 9454 1 9455
subst 9444 4336 9445 9451 9456
subst 9444 9445 9438 9446 9457
= 9439 13
spec 4485 5 4486
refl 159
law 9461
subst 9459 135 9349 9460 9462
subst 9441 9360 9438 9458 9463
subst 9440 159 9438 9464 9462
+ 1696 5
+ 5 127
+ 9467 17
= 9468 1
+ 1 135
+ 5 133
= 9471 8
refl 9470
law 9473
subst 9472 135 9349 9460 9474
+ 9467 1
= 9476 4506
spec 22 112 4028
spec 9477 5 9478
subst 9469 9470 9438 9475 9479
= 9436 42
refl 9424
law 9482
subst 9481 113 1696 9109 9483
subst 9437 9466 9438 9480 9484
subst 9437 9438 159 9465 9485
subst 9437 159 18 787 9486
mp 9425 9435 9487
mp 114 9423 9488
intro 9489
mp 132 787 9490
intro 9491
gen 9492
mp 162 787 9493
intro 9494
dne 9495
intro 9496
gen 9497
gen 9498
gen 9499
mp 167 9422 9500
intro 9501
* 364 112
+ 9503 1
= 9504 146
imp 9505 89
all 9506
imp 9507 89
* 512 127
+ 9509 1
= 9510 9503
imp 9511 89
all 9512
imp 9513 89
+ 4722 4593
+ 9503 9515
= 9516 146
spec 9512 9515 787
+ 4747 64
+ 9509 9519
= 9520 5240
= 1 3868
refl 475
law 9523
subst 9522 475 127 787 9524
subst 2779 127 475 9525 2781
* 3868 5
+ 4747 9527
+ 9509 9528
* 3868 1
= 9529 9530
= 1 1477
refl 113
law 9533
subst 9532 113 17 787 9534
subst 1200 17 113 9535 1202
= 9529 1
+ 4722 4862
+ 3909 9538
+ 64 9539
* 475 113
* 3868 1477
= 1 9542
= 9542 1
+ 5 364
* 9545 1696
+ 17 512
* 9547 9467
= 9548 1
+ 64 4722
+ 3909 4862
+ 9550 9551
+ 4746 4747
* 127 512
+ 3928 9554
+ 9553 9555
= 9556 1
+ 4722 9551
+ 64 9558
+ 4747 9555
+ 4746 9560
= 9561 4765
+ 4747 3955
+ 3928 6119
= 9563 9564
spec 7176 3909 7177
spec 9565 4862 9566
refl 9559
law 9568
subst 9562 9558 9539 9567 9569
+ 9553 1
+ 4746 6119
= 9571 9572
spec 4882 4722 4883
spec 9573 9551 9574
subst 9557 9559 9540 9570 9575
* 5 1696
* 364 1696
+ 9577 9578
* 17 9467
* 512 9467
+ 9580 9581
= 9582 1
+ 9550 9578
+ 9553 9581
= 9585 9571
= 9581 1
+ 4244 9503
+ 4566 9509
= 9589 1
+ 3909 9503
+ 3928 9509
= 9592 3955
spec 4573 112 4574
refl 9591
law 9595
subst 9593 9503 4862 9594 9596
+ 1 9509
= 9589 9598
refl 9588
law 9600
subst 9599 4244 3909 4575 9601
subst 9590 9591 9551 9597 9602
* 512 8
+ 4566 4572
= 9604 9605
* 519 8
* 519 5
+ 9608 7320
= 9607 9609
all 9610
spec 74 364 787
spec 9611 1 9612
spec 9606 112 9613
subst 9587 9588 9551 9603 9614
refl 9584
law 9616
subst 9586 9578 9551 9615 9617
+ 1 9581
= 9582 9619
= 9580 1
+ 59 4722
+ 69 4747
= 9623 6996
refl 9622
law 9625
subst 9624 59 64 6179 9626
spec 4096 1 4097
spec 72 112 9628
subst 9621 9622 9550 9627 9629
refl 9579
law 9631
subst 9620 9577 9550 9630 9632
subst 9583 9584 9552 9618 9633
* 9547 1
+ 70 4572
= 9635 9636
* 135 1
+ 238 59
= 9638 9639
all 9640
spec 80 5 787
spec 9641 364 9642
spec 9637 1696 9643
subst 9549 9579 9552 9634 9644
subst 9549 9552 9540 9576 9645
* 9545 113
* 9547 1477
= 9648 9635
refl 9647
law 9650
subst 9649 113 1696 9109 9651
* 1 1477
= 9542 9653
spec 4190 5 4191
refl 9541
law 9656
subst 9654 475 9545 9655 9657
subst 9544 9647 9546 9652 9658
subst 9544 9546 9540 9646 9659
subst 9543 9541 9540 9660 9657
+ 3909 4722
+ 64 9662
+ 4862 9663
+ 3928 4747
+ 4746 9665
+ 9554 9666
= 9667 1
+ 4862 9662
+ 64 9669
+ 9554 9665
+ 4746 9671
= 9672 4765
= 9671 1
+ 4862 4722
+ 3909 9675
+ 9554 4747
+ 3928 9677
= 9678 3955
+ 9554 1
+ 1 9554
= 9680 9681
spec 15 4862 787
spec 9682 4722 9683
refl 9676
law 9685
subst 9679 9675 9538 9684 9686
+ 9554 3955
+ 3928 9680
= 9688 9689
* 364 519
+ 9691 8
+ 9691 1
+ 5 9693
= 9692 9694
all 9695
spec 34 4862 787
spec 9696 3909 9697
spec 9690 4722 9698
subst 9674 9676 9539 9687 9699
refl 9670
law 9701
subst 9673 9669 9539 9700 9702
+ 9554 4765
+ 4746 9680
= 9704 9705
spec 9696 64 9697
spec 9706 9662 9707
subst 9668 9670 9540 9703 9708
* 475 1
+ 4722 9710
+ 4862 9711
+ 9554 9528
= 9713 9680
= 9528 1
+ 64 3909
+ 4722 9716
+ 4746 3928
+ 4747 9718
= 9719 1
+ 4722 3909
+ 64 9721
+ 4747 3928
+ 4746 9723
= 9724 4765
spec 6997 3909 6998
refl 9722
law 9727
subst 9725 9721 9662 9726 9728
+ 4747 4765
= 9730 9572
spec 7176 64 7177
spec 9731 3909 9732
subst 9720 9722 9663 9729 9733
= 9528 6119
= 9527 1
* 9545 1
* 9547 5
= 9738 1
+ 59 4244
+ 69 4566
= 9741 1
+ 64 4244
+ 4746 4566
= 9744 4765
refl 9743
law 9746
subst 9745 4244 3909 4575 9747
= 9741 4579
refl 9740
law 9750
subst 9749 59 64 6179 9751
subst 9742 9743 9716 9748 9752
spec 9637 1 9643
subst 9739 9740 9716 9753 9754
= 9527 64
refl 9710
law 9757
subst 9756 475 9545 9655 9758
subst 9736 9737 9716 9755 9759
refl 9711
law 9761
subst 9735 9710 9716 9760 9762
subst 9715 9717 9663 9734 9763
refl 9712
law 9765
subst 9714 9711 9663 9764 9766
+ 1 9528
= 9529 9768
+ 9503 9711
refl 9770
law 9771
subst 9769 9503 4862 9594 9772
subst 9537 9712 9664 9767 9773
subst 9537 9664 9540 9709 9774
subst 9537 9540 9541 9661 9775
subst 9531 113 17 9536 9776
subst 9521 475 127 9526 9777
mp 9517 9518 9778
intro 9779
mp 9514 787 9780
intro 9781
gen 9782
mp 116 787 9783
intro 9784
dne 9785
mp 9508 787 9786
intro 9787
gen 9788
mp 131 787 9789
intro 9790
dne 9791
intro 9792
intro 9793
gen 9794
gen 9795
gen 9796
gen 9797
mp 158 9502 9798
intro 9799
+ 364 112
+ 9801 1
= 9802 133
imp 9803 89
all 9804
imp 9805 89
+ 512 127
+ 9807 1
= 9808 9801
imp 9809 89
all 9810
imp 9811 89
+ 9801 8
= 9813 133
spec 9810 8 787
+ 9807 18
= 9816 1696
+ 3868 1
= 9816 9818
= 9816 1
+ 112 364
+ 5 9821
+ 1 9822
+ 475 113
+ 3868 1477
= 1 9825
= 9825 1
+ 9545 1696
+ 9547 9467
= 9829 1
+ 1 9821
+ 5 9831
spec 32 9821 4354
+ 364 1696
+ 5 9834
+ 512 9467
+ 17 9836
= 9837 25
= 9836 1
+ 1 9801
+ 5 9807
= 9841 8
spec 4190 112 4191
refl 9840
law 9844
subst 9842 9801 9821 9843 9845
+ 512 8
+ 5 1382
= 9847 9848
+ 519 8
+ 5 1397
= 9850 9851
all 9852
spec 34 364 787
spec 9853 1 9854
spec 9849 112 9855
subst 9839 9840 9831 9846 9856
refl 9835
law 9858
subst 9838 9834 9831 9857 9859
+ 9547 1
+ 17 1382
= 9861 9862
spec 3985 364 3986
spec 9863 1696 9864
subst 9830 9835 9832 9860 9865
subst 9830 9832 9823 9833 9866
+ 9545 113
+ 9547 1477
= 9869 9861
refl 9868
law 9871
subst 9870 113 1696 9109 9872
+ 1 1477
= 9825 9874
refl 9824
law 9876
subst 9875 475 9545 9655 9877
subst 9827 9868 9828 9873 9878
subst 9827 9828 9823 9867 9879
subst 9826 9824 9823 9880 9877
+ 9821 13
+ 127 512
+ 9883 4037
= 9884 1
+ 1 9545
+ 112 9886
+ 5 9547
+ 127 9888
= 9889 1
+ 112 9545
+ 1 9891
+ 127 9547
+ 5 9893
= 9894 8
+ 127 25
= 9896 9453
spec 4497 5 4498
spec 9897 364 9898
refl 9892
law 9900
subst 9895 9891 9822 9899 9901
spec 4507 9545 4508
subst 9890 9892 9823 9902 9903
+ 364 13
+ 112 9905
+ 512 4037
+ 127 9907
= 9908 128
= 9907 1
+ 1 475
+ 5 3868
= 9912 8
refl 9911
law 9914
subst 9913 475 9545 9655 9915
spec 9849 5 9855
subst 9910 9911 9886 9916 9917
refl 9906
law 9919
subst 9909 9905 9886 9918 9920
+ 9883 1
+ 127 1382
= 9922 9923
+ 475 1
= 9925 4494
all 9926
spec 23 112 787
spec 9927 364 9928
spec 9924 13 9929
subst 9885 9906 9887 9921 9930
subst 9885 9887 9823 9904 9931
+ 9821 8
+ 9883 18
= 9934 9922
refl 9933
law 9936
subst 9935 8 13 4296 9937
+ 1 18
= 9816 9939
refl 9813
law 9941
subst 9940 9801 9821 9843 9942
subst 9820 9933 9882 9938 9943
subst 9820 9882 9823 9932 9944
subst 9820 9823 9824 9881 9945
subst 9819 113 17 9536 9946
subst 9817 475 127 9526 9947
mp 9814 9815 9948
intro 9949
mp 9812 787 9950
intro 9951
gen 9952
mp 116 787 9953
intro 9954
dne 9955
mp 9806 787 9956
intro 9957
gen 9958
mp 131 787 9959
intro 9960
dne 9961
intro 9962
intro 9963
gen 9964
gen 9965
gen 9966
gen 9967
mp 145 9800 9968
intro 9969
= 4505 17
spec 8865 8 787
+ 364 18
= 9973 1
= 9973 13
= 1 1286
subst 9976 1477 112 787 1484
refl 112
law 9978
subst 5917 112 1477 9977 9979
+ 1 9467
+ 1286 5
= 1 9982
= 9982 1
+ 1693 5
= 9985 1
+ 5 2813
spec 32 127 4354
+ 17 475
= 9989 25
spec 4261 1 4262
refl 4506
law 9992
subst 9990 128 2813 9991 9993
+ 1693 1
+ 17 1370
= 9995 9996
spec 3985 127 3986
spec 9997 1 9998
subst 9986 4506 9987 9994 9999
subst 9986 9987 9981 9988 10000
= 9982 13
spec 4261 5 4262
refl 4814
law 10004
subst 10002 1477 9467 10003 10005
subst 9984 9476 9981 10001 10006
subst 9983 4814 9981 10007 10005
+ 127 13
+ 364 4037
= 10010 1
+ 5 1286
= 10012 8
refl 9874
law 10014
subst 10013 1477 9467 10003 10015
all 9849
spec 34 127 787
spec 10017 1 10018
spec 4496 5 10019
subst 10011 9874 9981 10016 10020
= 9973 1370
refl 4505
law 10023
subst 10022 8 13 4296 10024
subst 9974 10009 9981 10021 10025
subst 9974 9981 4814 10008 10026
subst 9975 1477 112 9980 10027
subst 9974 113 17 9536 10028
mp 9971 9972 10029
intro 10030
mp 8867 787 10031
intro 10032
gen 10033
mp 116 787 10034
intro 10035
dne 10036
mp 3530 787 10037
intro 10038
gen 10039
mp 116 787 10040
intro 10041
dne 10042
intro 10043
intro 10044
gen 10045
gen 10046
gen 10047
mp 126 9970 10048
intro 10049
= 6704 1
spec 106 0 787
= 6706 1
subst 10053 5 1 787 6710
mp 10051 10052 10054
intro 10055
intro 10056
gen 10057
gen 10058
mp 111 10050 10059
intro 10060
= 6731 193
spec 100 51 787
= 1 6
subst 10064 193 216 6750 9264
subst 6735 216 193 10065 6733
mp 10062 10063 10066
intro 10067
gen 10068
mp 103 10061 10069
intro 10070
spec 95 1 787
spec 3 1 787
mp 3 10072 10073
intro 10074
gen 10075
mp 98 10071 10076
intro 10077
= 6736 1
spec 90 0 787
mp 10079 10080 6740
intro 10081
gen 10082
mp 93 10078 10083
intro 10084
* 69 193
* 5 193
* 17 10087
= 10086 10088
imp 84 10089
all 10090
* 59 0
* 1 0
* 5 10093
= 10092 10094
ind 84
* 69 0
= 10097 1
* 5 0
* 17 0
= 10100 70
= 1 10099
mul0 1
law 10103
refl 10093
law 10105
subst 10102 10093 0 10104 10106
refl 10099
law 10108
subst 10101 0 10093 10107 10109
= 1 10100
mul0 5
law 10112
subst 10111 10099 0 10113 10109
subst 8267 10099 10094 10110 10114
mul0 59
law 10116
subst 10098 0 10094 10115 10117
mp 10095 10096 10118
* 348 6
= 10120 1
+ 82 69
* 348 5
+ 10123 348
= 10124 1
+ 83 69
+ 7427 348
= 10127 1
+ 59 5
* 17 10129
+ 69 17
* 112 10131
= 10132 238
* 17 6
= 1 10134
mulS 5 1
law 10136
refl 10087
law 10138
subst 10135 10087 10129 10137 10139
refl 10130
law 10141
subst 10133 10129 10087 10140 10142
= 1 10132
+ 69 1
* 112 10145
+ 7427 238
= 10146 10147
spec 4950 59 4951
spec 10148 5 10149
subst 10144 10130 10126 10150 10142
subst 10128 10130 10088 10143 10151
= 10124 6484
refl 10122
law 10154
subst 10153 82 83 787 10155
subst 10125 10126 10088 10152 10156
mulS 69 1
law 10158
subst 10121 10122 10088 10157 10159
intro 10160
gen 10161
mp 10091 10119 10162
gen 10163
gen 10164
mp 87 10085 10165
intro 10166
+ 112 17
* 10168 5
= 10169 1
* 1 18
* 5 10168
= 10172 1
+ 6087 64
+ 4722 4746
= 10175 1
+ 70 64
+ 148 4746
+ 148 1
= 10178 10179
spec 66 1 787
spec 65 5 10181
refl 10177
law 10183
subst 10180 64 59 10182 10184
+ 1 4746
= 10175 10186
spec 65 17 10181
refl 10174
law 10189
subst 10187 6087 70 10188 10190
subst 10176 10177 77 10185 10191
* 5 113
+ 4722 59
= 10193 10194
spec 73 17 4133
spec 10195 5 10196
subst 10173 10174 77 10192 10197
* 10168 1
* 1 10168
= 10199 10200
spec 66 18 787
spec 10201 1 10202
subst 10170 10171 77 10198 10203
gen 10204
gen 10205
gen 10206
mp 81 10167 10207
intro 10208
* 17 9287
* 17 193
+ 69 10211
= 10210 10212
imp 72 10213
all 10214
* 5 6736
+ 59 10099
= 10216 10217
ind 72
* 17 6704
= 10220 1
= 69 1
+ 59 0
+ 69 0
= 10224 10145
refl 10223
law 10226
subst 10225 0 10099 10114 10227
= 1 10224
add0 59
law 10230
subst 10229 10223 59 10231 10227
subst 10222 10223 10217 10228 10232
= 10220 70
refl 10216
law 10235
subst 10234 6736 1 6740 10236
subst 10221 59 10217 10233 10237
mp 10218 10219 10238
* 112 9301
= 10240 1
* 17 9
s 18
* 112 10243
= 10244 1
+ 68 17
* 112 18
+ 10247 112
= 10248 1
+ 71 17
+ 348 148
+ 10251 112
= 10252 1
+ 70 17
+ 69 10254
+ 148 112
+ 348 10256
+ 348 1
= 10257 10258
* 112 6
= 1 10260
mulS 17 1
law 10262
refl 10211
law 10264
subst 10261 10211 10254 10263 10265
refl 10255
law 10267
subst 10259 10254 10211 10266 10268
+ 10251 1
+ 348 10179
= 10270 10271
+ 4717 5
+ 10273 1
+ 4717 8
= 10274 10275
all 10276
spec 23 69 787
spec 10277 70 10278
spec 10272 17 10279
subst 10253 10255 10212 10269 10280
= 10248 1696
refl 10246
law 10283
subst 10282 68 71 787 10284
subst 10249 10250 10212 10281 10285
mulS 17 8
law 10287
subst 10245 10246 10212 10286 10288
= 10240 238
addS 5 1
law 10291
refl 10210
law 10293
subst 10290 9287 9 10292 10294
subst 10241 10242 10212 10289 10295
intro 10296
gen 10297
mp 10215 10239 10298
gen 10299
gen 10300
mp 75 10209 10301
intro 10302
= 10087 8293
imp 65 10304
all 10305
= 10093 48
ind 65
= 10099 1
* 0 5
= 1 10310
spec 49 1 787
refl 48
law 10313
subst 10311 48 0 10312 10314
subst 10309 0 48 10315 10104
mp 10307 10308 10316
= 10134 1
= 10131 1
+ 64 5
* 6 17
= 1 10321
spec 62 1 787
spec 61 5 10323
refl 8293
law 10325
subst 10322 8293 10320 10324 10326
= 10131 42
refl 10129
law 10329
subst 10328 59 64 787 10330
subst 10319 10320 8293 10327 10331
subst 10318 10129 8293 10332 10137
intro 10333
gen 10334
mp 10306 10317 10335
gen 10336
mp 67 10303 10337
intro 10338
* 6 193
+ 10087 193
= 10340 10341
imp 61 10342
all 10343
+ 10093 0
= 8417 10345
ind 61
= 8421 1
+ 10099 0
= 1 10349
add0 10093
law 10351
refl 10345
law 10353
subst 10350 10345 10093 10352 10354
subst 8267 10093 10345 10355 10107
subst 10348 0 10345 10356 8425
mp 10346 10347 10357
* 168 6
= 10359 1
+ 6961 168
= 10361 1
+ 60 6
+ 69 5
+ 10364 168
= 10365 1
+ 60 5
s 10367
+ 10364 17
s 10369
= 10370 1
+ 10129 1
s 10372
+ 10131 5
s 10374
= 10375 1
+ 10129 193
+ 10131 6
= 10378 9289
refl 10377
law 10380
subst 10379 10129 10087 10140 10381
= 1 10378
addS 10129 1
law 10384
subst 10383 10377 10373 10385 10381
subst 10376 10377 10341 10382 10386
= 10370 193
+ 10364 1
+ 10145 5
= 10389 10390
+ 445 1
+ 10258 5
= 10392 10393
all 10394
spec 29 59 787
spec 10395 1 10396
spec 10391 5 10397
refl 10368
law 10399
subst 10388 10367 10372 10398 10400
subst 10371 10373 10341 10387 10401
addS 60 5
law 10403
subst 10366 10368 10341 10402 10404
= 10361 9293
subst 10406 58 60 787 8548
subst 10362 10363 10341 10405 10407
mulS 6 1
law 10409
subst 10360 8546 10341 10408 10410
intro 10411
gen 10412
mp 10344 10358 10413
gen 10414
mp 63 10339 10415
intro 10416
* 51 193
= 10418 193
imp 56 10419
all 10420
* 51 0
= 10422 0
ind 56
mul0 51
law 10425
mp 10423 10424 10426
* 51 6
= 10428 1
+ 55 51
+ 4555 51
= 10431 1
+ 55 0
s 10433
+ 4555 0
s 10435
= 10436 1
s 55
s 4555
= 10439 193
refl 10438
law 10441
subst 10440 55 1 787 10442
= 10436 193
add0 55
law 10445
refl 10434
law 10447
subst 10444 10433 55 10446 10448
subst 10437 10438 193 10443 10449
addS 55 0
law 10451
subst 10432 10434 193 10450 10452
mulS 51 1
law 10454
subst 10429 10430 193 10453 10455
intro 10456
gen 10457
mp 10421 10427 10458
mp 57 10417 10459
intro 10460
= 4079 1
+ 10093 1
+ 10099 5
= 10464 1
= 10464 13
refl 10463
law 10467
subst 10466 10093 0 10104 10468
subst 10465 2 1 10073 10469
mulS 1 0
law 10471
subst 10462 10463 1 10470 10472
gen 10473
mp 54 10461 10474
intro 10475
* 0 193
= 10477 0
imp 49 10478
all 10479
* 0 0
= 10481 0
ind 49
mul0 0
law 10484
mp 10482 10483 10485
* 0 6
= 10487 1
+ 48 0
+ 10310 0
= 10490 1
add0 48
law 10492
subst 10491 48 0 787 10493
mulS 0 1
law 10495
subst 10488 10489 0 10494 10496
intro 10497
gen 10498
mp 10480 10486 10499
mp 50 10476 10500
intro 10501
= 113 25
imp 10503 2810
= 128 8
= 127 5
imp 10505 10506
all 10507
spec 40 17 787
spec 10508 5 10509
spec 10504 1 10510
= 135 1
= 9349 1
spec 14 5 6732
subst 10513 13 8 10514 787
subst 10512 42 8 10515 9385
mp 36 10511 10516
intro 10517
gen 10518
gen 10519
gen 10520
mp 47 10502 10521
intro 10522
+ 17 193
= 10524 9287
imp 10525 37
imp 38 10526
all 10527
= 6704 6736
imp 10529 104
ind 38
subst 10053 6736 1 6740 787
subst 1183 6704 1 10532 9306
intro 10533
mp 10530 10531 10534
= 9344 9
inj 25 8
law 10537
+ 112 6
= 10539 1
subst 10540 9287 9 10292 787
= 1 10539
addS 17 1
law 10543
refl 10524
law 10545
subst 10542 10524 9344 10544 10546
subst 9347 10524 9 10541 10547
mp 10536 10538 10548
mp 36 787 10549
intro 10550
intro 10551
gen 10552
mp 10528 10535 10553
gen 10554
gen 10555
mp 41 10523 10556
intro 10557
+ 112 18
= 10559 1
+ 10168 5
= 10561 1
+ 4037 1
+ 17 112
+ 10564 1
= 10565 4792
spec 3985 17 3986
spec 10566 1 10567
= 10561 13
spec 1697 5 1698
refl 19
law 10571
subst 10569 18 4037 10570 10572
subst 10562 10563 31 10568 10573
= 1 10561
+ 10168 1
= 10576 4791
spec 4816 5 4817
spec 10577 1 10578
subst 10575 19 20 10579 10572
subst 10560 19 31 10574 10580
gen 10581
gen 10582
gen 10583
mp 35 10558 10584
intro 10585
+ 17 13
+ 135 17
= 1 10588
spec 4816 1 4817
spec 3984 5 10590
refl 26
law 10592
subst 10589 26 10587 10591 10593
= 10559 113
refl 20
law 10596
subst 10595 8 13 4296 10597
subst 10560 10587 26 10594 10598
subst 10562 20 26 10599 10579
gen 10600
gen 10601
gen 10602
mp 30 10586 10603
intro 10604
+ 18 193
+ 17 9287
= 10606 10607
imp 21 10608
all 10609
+ 8 0
+ 5 6736
= 10611 10612
ind 21
+ 18 0
= 10615 1
= 18 25
= 1 6704
refl 6736
law 10619
subst 10618 6736 1 6740 10620
refl 8
law 10622
subst 10617 1 6736 10621 10623
add0 8
law 10625
subst 10616 8 10612 10624 10626
mp 10613 10614 10627
+ 10168 6
= 10629 1
s 19
s 10561
= 10632 1
s 20
s 10559
= 10635 1
+ 17 9
+ 112 10243
= 10638 113
= 1 9301
subst 10640 9287 9 10292 9317
refl 10637
law 10642
subst 10639 9 9287 10641 10643
= 1 10638
addS 17 8
law 10646
subst 10645 10637 10634 10647 10643
subst 10636 10637 10607 10644 10648
= 10632 193
refl 10631
law 10651
subst 10650 19 20 787 10652
subst 10633 10634 10607 10649 10653
addS 18 1
law 10655
subst 10630 10631 10607 10654 10656
intro 10657
gen 10658
mp 10610 10628 10659
gen 10660
gen 10661
mp 24 10605 10662
intro 10663
= 9287 6674
imp 14 10665
all 10666
= 6736 2
ind 14
+ 0 5
= 1 10670
refl 2
law 10672
subst 10671 2 1 10073 10673
subst 10051 1 2 10674 6740
mp 10668 10669 10675
= 10243 1
s 13
= 1 6677
spec 11 1 787
spec 10 5 10680
subst 10679 6674 10678 10681 6752
= 10243 193
refl 9
law 10684
subst 10683 8 13 787 10685
subst 10677 10678 6674 10682 10686
subst 9302 9 6674 10687 10292
intro 10688
gen 10689
mp 10667 10676 10690
gen 10691
mp 16 10664 10692
intro 10693
+ 6 193
s 9287
= 10695 10696
imp 10 10697
all 10698
+ 193 0
= 10700 6737
ind 10
+ 6 0
= 10703 1
subst 9239 1 6736 10621 9264
add0 193
law 10706
subst 10704 193 6737 10705 10707
mp 10701 10702 10708
+ 168 6
= 10710 1
s 7
s 6680
= 10713 1
s 9
s 10243
= 10716 193
refl 10715
law 10718
subst 10717 9 9287 10641 10719
= 10713 193
refl 10712
law 10722
subst 10721 7 9 787 10723
subst 10714 10715 10696 10720 10724
addS 6 1
law 10726
subst 10711 10712 10696 10725 10727
intro 10728
gen 10729
mp 10699 10709 10730
gen 10731
mp 12 10694 10732
intro 10733
+ 0 193
= 10735 193
imp 3 10736
all 10737
+ 0 0
= 10739 0
ind 3
add0 0
law 10742
mp 10740 10741 10743
+ 0 6
= 10745 1
s 2
s 10670
= 10748 193
refl 10747
law 10750
subst 10749 2 1 787 10751
addS 0 1
law 10753
subst 10746 10747 193 10752 10754
intro 10755
gen 10756
mp 10738 10744 10757
mp 4 10734 10758"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((((n5 = n3) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((n5 = n3) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (n4 = (Nat.succ 0))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((n5 = n3) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (Nat.succ n6)))))) ∧ (((n5 = n3) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n6)))))))))) → (n4 = (Nat.succ 0)))))))))))) :=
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
