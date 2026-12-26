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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
v n0
+ 0 1
+ 1 0
= 2 3
all 4
all 5
s 1
+ 0 7
s 2
= 8 9
all 10
all 11
* 0 7
* 0 1
+ 14 0
= 13 15
all 16
all 17
* 1 0
= 14 19
all 20
all 21
v n2
+ 23 0
+ 24 1
+ 23 2
= 25 26
all 27
all 28
all 29
z
+ 1 31
= 32 1
all 33
* 1 31
= 35 31
all 36
bot
imp 37 38
imp 34 39
imp 40 38
imp 41 38
imp 30 42
imp 43 38
imp 44 38
imp 22 45
imp 46 38
imp 47 38
imp 18 48
imp 49 38
imp 50 38
imp 12 51
imp 52 38
imp 53 38
imp 6 54
imp 55 38
+ 23 1
v n3
= 57 58
imp 59 38
all 60
imp 61 38
= 2 23
imp 62 63
+ 58 1
= 65 23
imp 66 38
all 67
imp 68 38
= 1 31
imp 69 70
imp 71 38
imp 64 72
imp 73 38
imp 74 64
all 75
all 76
all 77
imp 74 71
all 79
all 80
all 81
imp 82 38
imp 78 83
imp 84 38
imp 85 38
imp 56 86
imp 87 38"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
v n3
= 25 61
bot
imp 62 63
all 64
imp 65 63
= 8 17
imp 66 67
+ 61 1
= 69 17
imp 70 63
all 71
imp 72 63
= 1 0
imp 73 74
imp 75 63
imp 68 76
imp 77 63
imp 78 68
all 79
all 80
all 81
imp 78 75
all 83
all 84
all 85
imp 86 63
imp 82 87
imp 88 63
s 1
+ 5 90
= 91 9
all 92
all 93
* 5 90
+ 44 5
= 95 96
all 97
all 98
+ 1 0
= 100 1
all 101
* 1 0
= 103 0
all 104
imp 105 63
imp 102 106
imp 107 63
imp 108 63
imp 24 109
imp 110 63
imp 111 63
imp 52 112
imp 113 63
imp 114 63
imp 99 115
imp 116 63
imp 117 63
imp 94 118
imp 119 63
imp 120 63
imp 16 121
imp 122 63
hyp
+ 1 17
= 25 125
spec 15 5 124
spec 126 1 127
gen 128
gen 129
mp 16 124 130
+ 17 6
= 132 1
+ 39 13
s 18
= 1 135
= 135 1
+ 13 39
+ 5 17
+ 139 39
= 140 1
+ 39 5
+ 1 142
+ 39 1
+ 5 144
+ 39 8
= 145 146
spec 34 1 124
spec 33 39 148
spec 147 5 149
+ 5 39
+ 1 151
+ 17 39
+ 5 153
= 154 8
spec 126 39 127
refl 152
law 157
subst 155 151 142 156 158
+ 139 1
= 160 31
spec 23 1 124
spec 22 5 162
spec 161 39 163
subst 141 152 143 159 164
subst 141 143 134 150 165
s 13
= 1 140
+ 13 0
s 169
+ 139 0
s 171
= 172 90
add0 13
law 174
refl 170
law 176
subst 173 169 13 175 177
addS 13 0
law 179
subst 141 170 167 178 180
refl 138
law 182
subst 168 138 167 181 183
= 135 90
refl 9
law 186
subst 185 8 13 128 187
subst 137 167 138 184 188
subst 137 138 134 166 189
subst 136 9 134 190 187
+ 17 142
= 192 1
+ 39 18
= 194 144
refl 146
law 196
subst 195 8 13 128 197
+ 17 144
+ 39 25
= 199 200
+ 61 8
+ 5 69
= 202 203
all 204
spec 34 5 124
spec 205 39 206
spec 201 1 207
subst 193 146 134 198 208
= 132 25
= 6 1
+ 1 39
spec 15 1 124
spec 14 39 213
= 1 151
= 151 1
s 100
+ 5 0
s 218
= 219 90
add0 1
law 221
refl 217
law 223
subst 220 100 1 222 224
addS 1 0
law 226
subst 216 217 90 225 227
refl 212
law 229
subst 215 212 90 228 230
subst 211 212 144 214 231
refl 91
law 233
subst 210 90 144 232 234
subst 133 145 134 209 235
subst 133 134 9 191 236
gen 237
gen 238
mp 94 124 239
* 17 6
= 241 1
+ 49 5
+ 54 17
= 1 244
= 244 125
* 1 17
= 55 247
spec 51 5 124
spec 248 1 249
refl 96
law 251
subst 246 44 49 250 252
subst 245 96 243 253 252
* 5 144
* 17 142
= 256 1
+ 5 49
spec 126 49 127
* 5 39
+ 260 44
* 17 39
+ 262 54
= 263 1
+ 5 44
+ 17 54
= 266 25
refl 265
law 268
subst 267 44 49 250 269
+ 1 54
= 263 271
spec 41 5 124
refl 261
law 274
subst 272 260 5 273 275
subst 264 265 258 270 276
* 17 144
+ 262 55
= 278 279
* 61 8
* 61 5
* 61 1
+ 282 283
= 281 284
all 285
spec 59 5 124
spec 286 39 287
spec 280 1 288
subst 257 261 258 277 289
subst 257 258 243 259 290
= 241 55
refl 95
law 293
subst 292 90 144 232 294
subst 242 255 243 291 295
subst 242 243 96 254 296
gen 297
gen 298
mp 99 124 299
gen 250
gen 301
mp 52 124 302
+ 61 17
+ 304 5
= 305 1
+ 1 139
+ 61 18
= 1 308
= 308 1
+ 17 13
+ 61 139
= 312 1
+ 1 18
+ 5 304
= 315 8
+ 1 61
= 69 317
spec 15 17 124
spec 318 5 319
refl 314
law 321
subst 316 18 139 320 322
v n4
+ 324 8
+ 324 1
+ 5 326
= 325 327
all 328
spec 34 17 124
spec 329 1 330
spec 204 5 331
subst 313 314 307 323 332
= 308 69
refl 20
law 335
subst 334 8 13 128 336
subst 310 311 307 333 337
subst 309 20 307 338 336
+ 17 61
+ 340 5
= 341 1
+ 5 125
spec 205 1 206
spec 32 17 344
+ 61 5
+ 17 346
= 347 25
spec 318 1 319
refl 31
law 350
subst 348 25 125 349 351
+ 340 1
+ 17 69
= 353 354
+ 346 1
= 356 202
all 357
spec 23 5 124
spec 358 17 359
spec 355 1 360
subst 342 31 343 352 361
subst 342 343 307 345 362
= 305 13
refl 19
law 365
subst 364 18 139 320 366
subst 306 160 307 363 367
subst 306 307 20 339 368
gen 369
gen 370
gen 371
mp 24 124 372
gen 222
mp 102 124 374
mul0 1
law 376
gen 377
mp 105 375 378
intro 379
mp 108 373 380
intro 381
mp 111 303 382
intro 383
mp 114 300 384
intro 385
mp 117 240 386
intro 387
mp 120 131 388
intro 389
mp 123 124 390
mp 68 124 124
intro 392
intro 393
mp 77 124 394
intro 395
dne 396
mp 66 397 124
intro 398
intro 399
gen 400
gen 401
gen 402
mp 82 124 403
mp 75 124 124
intro 405
intro 406
mp 77 124 407
intro 408
dne 409
mp 73 410 124
intro 411
intro 412
gen 413
gen 414
gen 415
mp 86 404 416
intro 417
mp 89 391 418
intro 419
intro 420
* 17 91
* 17 90
+ 54 423
= 422 424
imp 57 425
all 426
* 5 100
* 5 0
+ 44 429
= 428 430
ind 57
* 17 218
= 433 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 437 438
* 17 0
= 1 440
mul0 5
law 442
refl 429
law 444
subst 441 429 0 443 445
refl 436
law 447
subst 439 0 429 446 448
= 1 437
add0 44
law 451
subst 450 436 44 452 448
subst 435 436 430 449 453
= 433 55
refl 428
law 456
subst 455 100 1 222 457
subst 434 44 430 454 458
mp 431 432 459
* 61 132
= 461 1
* 17 9
* 61 135
= 464 1
+ 53 17
* 61 18
+ 467 61
= 468 1
+ 56 17
* 61 17
+ 471 282
+ 472 61
= 473 1
+ 55 17
+ 54 475
+ 282 61
+ 471 477
+ 471 1
= 478 479
* 61 6
= 1 481
mulS 17 1
law 483
refl 423
law 485
subst 482 423 475 484 486
refl 476
law 488
subst 480 475 423 487 489
+ 472 1
+ 282 1
+ 471 492
= 491 493
* 324 61
+ 495 5
+ 496 1
+ 495 8
= 497 498
all 499
spec 23 54 124
spec 500 55 501
spec 494 17 502
subst 474 476 424 490 503
= 468 317
refl 466
law 506
subst 505 53 56 124 507
subst 469 470 424 504 508
mulS 17 8
law 510
subst 465 466 424 509 511
= 461 283
addS 5 1
law 514
refl 422
law 516
subst 513 91 9 515 517
subst 462 463 424 512 518
intro 519
gen 520
mp 427 460 521
gen 522
gen 523
mp 60 421 524
intro 525
* 90 5
= 95 527
imp 50 528
all 529
= 103 36
ind 50
= 429 1
* 0 5
= 1 534
spec 37 1 124
refl 36
law 537
subst 535 36 0 536 538
subst 533 0 36 539 377
mp 531 532 540
= 244 1
* 6 17
= 1 543
spec 47 1 124
spec 46 5 545
refl 527
law 547
subst 544 527 243 546 548
subst 246 44 49 124 252
subst 542 243 527 549 550
mulS 5 1
law 552
subst 242 96 527 551 553
intro 554
gen 555
mp 530 541 556
gen 557
mp 52 526 558
intro 559
* 6 90
+ 95 90
= 561 562
imp 46 563
all 564
* 90 0
+ 103 0
= 566 567
ind 46
* 6 0
= 570 1
= 0 1
+ 429 0
= 1 573
add0 103
law 575
refl 567
law 577
subst 574 567 103 576 578
= 1 429
refl 103
law 581
subst 580 103 0 377 582
subst 572 103 567 579 583
mul0 90
law 585
subst 571 0 567 584 586
mp 568 569 587
s 17
* 589 6
= 590 1
+ 43 6
* 589 5
+ 593 589
= 594 1
+ 45 6
+ 54 5
+ 597 589
= 598 1
+ 45 5
s 600
+ 597 17
s 602
= 603 1
+ 96 1
s 605
+ 244 5
s 607
= 608 1
+ 96 90
+ 244 6
+ 1 6
= 611 612
= 1 241
subst 614 95 96 553 294
refl 610
law 616
subst 613 96 95 615 617
= 1 611
addS 96 1
law 620
subst 619 610 606 621 617
subst 609 610 562 618 622
= 603 90
+ 597 1
+ 438 5
= 625 626
+ 471 5
+ 628 1
+ 479 5
= 629 630
all 631
spec 29 44 124
spec 632 1 633
spec 627 5 634
refl 601
law 636
subst 624 600 605 635 637
subst 604 606 562 623 638
addS 45 5
law 640
subst 599 601 562 639 641
+ 1 589
= 594 643
refl 592
law 645
subst 644 43 45 124 646
subst 595 596 562 642 647
mulS 6 1
law 649
subst 591 592 562 648 650
intro 651
gen 652
mp 565 588 653
gen 654
mp 48 560 655
intro 656
= 260 1
+ 103 1
+ 429 5
= 660 1
spec 3 1 124
= 660 13
refl 659
law 664
subst 663 103 0 377 665
subst 661 2 1 662 666
mulS 1 0
law 668
subst 658 659 1 667 669
gen 670
mp 42 657 671
intro 672
* 0 90
= 674 0
imp 37 675
all 676
* 0 0
= 678 0
ind 37
mul0 0
law 681
mp 679 680 682
* 0 6
= 684 1
+ 36 0
+ 534 0
= 687 1
add0 36
law 689
subst 688 36 0 124 690
mulS 0 1
law 692
subst 685 686 0 691 693
intro 694
gen 695
mp 677 683 696
mp 38 673 697
intro 698
subst 306 160 31 361 367
= 1 305
+ 304 1
+ 61 25
= 702 703
+ 324 5
+ 705 1
= 706 325
all 707
spec 23 17 124
spec 708 5 709
spec 704 1 710
subst 701 19 20 711 366
subst 310 19 31 700 712
gen 713
gen 714
gen 715
mp 35 699 716
intro 717
+ 346 17
= 1 719
spec 708 1 709
spec 357 5 721
refl 26
law 723
subst 720 26 311 722 724
subst 310 311 26 725 337
subst 306 20 26 726 711
gen 727
gen 728
gen 729
mp 30 718 730
intro 731
+ 18 90
+ 17 91
= 733 734
imp 21 735
all 736
+ 8 0
+ 5 100
= 738 739
ind 21
+ 18 0
= 742 1
= 18 25
= 1 218
refl 100
law 746
subst 745 100 1 222 747
refl 8
law 749
subst 744 1 100 748 750
add0 8
law 752
subst 743 8 739 751 753
mp 740 741 754
+ 304 6
= 756 1
s 19
s 305
= 759 1
s 20
s 308
= 762 1
+ 17 9
+ 61 135
= 765 69
= 1 132
subst 767 91 9 515 234
refl 764
law 769
subst 766 9 91 768 770
= 1 765
addS 17 8
law 773
subst 772 764 761 774 770
subst 763 764 734 771 775
= 759 90
refl 758
law 778
subst 777 19 20 124 779
subst 760 761 734 776 780
addS 18 1
law 782
subst 757 758 734 781 783
intro 784
gen 785
mp 737 755 786
gen 787
gen 788
mp 24 732 789
intro 790
+ 90 5
= 91 792
imp 14 793
all 794
= 100 2
ind 14
= 218 1
+ 0 5
= 1 799
refl 2
law 801
subst 800 2 1 662 802
subst 798 1 2 803 222
mp 796 797 804
+ 6 17
= 1 806
spec 11 1 124
spec 10 5 808
refl 792
law 810
subst 807 792 167 809 811
subst 185 8 13 124 187
subst 137 167 792 812 813
subst 133 9 792 814 515
intro 815
gen 816
mp 795 805 817
gen 818
mp 16 791 819
intro 820
+ 6 90
s 91
= 822 823
imp 10 824
all 825
+ 90 0
= 827 217
ind 10
+ 6 0
= 830 1
= 6 90
refl 90
law 833
subst 832 1 100 748 834
add0 90
law 836
subst 831 90 217 835 837
mp 828 829 838
+ 589 6
= 840 1
s 7
+ 589 5
s 843
= 844 1
s 9
s 135
= 847 90
refl 846
law 849
subst 848 9 91 768 850
= 844 90
refl 842
law 853
subst 852 7 9 124 854
subst 845 846 823 851 855
addS 6 1
law 857
subst 841 842 823 856 858
intro 859
gen 860
mp 826 839 861
gen 862
mp 12 821 863
intro 864
+ 0 90
= 866 90
imp 3 867
all 868
+ 0 0
= 870 0
ind 3
add0 0
law 873
mp 871 872 874
+ 0 6
= 876 1
s 2
s 799
= 879 90
refl 878
law 881
subst 880 2 1 124 882
addS 0 1
law 884
subst 877 878 90 883 885
intro 886
gen 887
mp 869 875 888
mp 4 865 889"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) → ((((∀ n0 : Nat, ((n0 + 0) = n0)) → ((∀ n0 : Nat, ((n0 * 0) = 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) ∧ ((∀ n0 : Nat, ((n0 + 0) = n0)) ∧ (∀ n0 : Nat, ((n0 * 0) = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0)))))))) :=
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
