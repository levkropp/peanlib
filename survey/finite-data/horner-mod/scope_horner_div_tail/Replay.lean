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
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
= 0 10
= 2 10
imp 11 12
s 10
+ 14 2
= 15 4
imp 16 6
all 17
imp 18 6
v n1
s 20
+ 21 2
v n5
= 22 23
imp 24 6
all 25
imp 26 6
* 4 20
+ 28 2
v n2
* 4 30
+ 0 31
= 29 32
imp 33 6
imp 27 34
imp 35 6
imp 36 6
all 37
imp 38 6
imp 19 39
imp 40 6
imp 13 41
imp 42 6
= 2 20
imp 43 44
imp 9 45
all 46
all 47
all 48
all 49"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 0
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 7 109
imp 269 76
all 270
imp 271 76
* 94 17
+ 273 1
= 274 109
imp 275 76
imp 272 276
imp 277 76
imp 278 76
all 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
imp 262 164
+ 130 1
= 287 109
imp 288 76
imp 272 289
imp 290 76
imp 291 76
all 292
imp 293 76
imp 268 294
imp 295 76
imp 286 296
imp 297 76
imp 298 86
imp 285 299
all 300
all 301
all 302
all 303
= 7 94
imp 305 76
all 306
imp 307 76
+ 62 1
= 309 94
imp 310 76
imp 308 311
imp 312 76
imp 313 285
all 314
all 315
all 316
all 317
= 94 0
imp 319 263
= 190 109
imp 321 76
all 322
imp 323 76
+ 94 128
= 129 325
imp 326 76
imp 242 327
imp 328 76
imp 329 76
all 330
imp 331 76
imp 324 332
imp 333 76
imp 320 334
imp 335 76
imp 319 164
= 244 325
imp 338 76
imp 242 339
imp 340 76
imp 341 76
all 342
imp 343 76
imp 324 344
imp 345 76
imp 337 346
imp 347 76
= 109 0
imp 349 263
= 190 206
imp 351 76
all 352
imp 353 76
v n6
= 7 355
imp 356 76
all 357
imp 358 76
* 206 17
+ 360 1
* 206 94
+ 109 362
= 361 363
imp 364 76
imp 359 365
imp 366 76
imp 367 76
all 368
imp 369 76
imp 354 370
imp 371 76
imp 350 372
imp 373 76
imp 349 164
* 206 5
+ 376 1
= 377 363
imp 378 76
imp 359 379
imp 380 76
imp 381 76
all 382
imp 383 76
imp 354 384
imp 385 76
imp 375 386
imp 387 76
imp 388 86
imp 374 389
= 206 0
imp 391 263
= 190 355
imp 393 76
all 394
imp 395 76
v n7
= 7 397
imp 398 76
all 399
imp 400 76
* 355 17
+ 402 1
* 355 109
+ 206 404
= 403 405
imp 406 76
imp 401 407
imp 408 76
imp 409 76
all 410
imp 411 76
imp 396 412
imp 413 76
imp 392 414
imp 415 76
imp 391 164
* 355 5
+ 418 1
= 419 405
imp 420 76
imp 401 421
imp 422 76
imp 423 76
all 424
imp 425 76
imp 396 426
imp 427 76
imp 417 428
imp 429 76
imp 430 86
imp 416 431
all 432
* 397 206
+ 355 434
= 274 435
imp 436 76
imp 272 437
imp 438 76
imp 439 76
all 440
imp 441 76
imp 268 442
imp 443 76
imp 264 444
imp 445 76
= 287 435
imp 447 76
imp 272 448
imp 449 76
imp 450 76
all 451
imp 452 76
imp 268 453
imp 454 76
imp 286 455
imp 456 76
imp 457 86
imp 446 458
all 459
all 460
+ 17 130
hyp
spec 303 462 463
spec 461 94 464
spec 433 1 465
spec 390 5 466
mp 348 467 463
= 228 109
imp 469 76
all 470
imp 471 76
+ 130 17
= 473 462
imp 474 76
imp 472 475
imp 476 76
imp 349 262
+ 362 1
= 479 363
imp 480 76
imp 359 481
imp 482 76
imp 483 76
all 484
imp 485 76
imp 354 486
imp 487 76
imp 478 488
imp 489 76
imp 329 490
imp 381 416
all 492
= 309 405
imp 494 76
imp 308 495
imp 496 76
imp 497 446
all 498
all 499
spec 317 462 463
spec 500 94 501
spec 493 5 502
spec 491 17 503
mp 472 463 463
+ 128 94
= 506 1
* 5 94
+ 508 17
= 1 325
= 325 1
+ 17 508
+ 1 94
= 95 513
spec 15 17 463
spec 514 508 515
= 325 95
* 109 1
* 1 109
= 518 519
spec 59 94 463
spec 520 5 521
refl 462
law 523
subst 517 130 508 522 524
subst 511 512 509 516 525
subst 510 462 509 526 524
= 506 513
refl 473
law 529
subst 528 130 508 522 530
subst 507 509 462 527 531
mp 474 505 532
intro 533
mp 477 504 534
mp 336 468 535
intro 536
intro 537
gen 538
gen 539
gen 540
gen 541
intro 542
= 0 17
= 0 1
imp 545 76
imp 194 546
spec 162 0 463
spec 547 17 548
= 190 6
imp 550 76
all 551
imp 552 76
= 190 141
imp 554 76
all 555
imp 556 76
imp 159 194
imp 557 558
= 190 17
imp 560 76
all 561
imp 562 76
imp 90 194
imp 563 564
all 565
spec 107 189 463
spec 566 166 567
spec 559 17 568
imp 84 553
spec 148 0 463
spec 570 1 571
spec 84 1 463
mp 84 572 573
mp 553 569 574
mp 308 463 463
intro 576
intro 577
mp 312 463 578
intro 579
dne 580
mp 308 575 581
mp 268 549 582
= 1 94
refl 17
law 585
subst 584 17 0 463 586
mp 544 583 587
intro 588
dne 589
intro 590
mp 264 463 591
spec 279 1 463
mp 313 593 463
intro 594
intro 595
mp 282 592 596
intro 597
intro 598
gen 599
gen 600
gen 601
gen 602
mp 318 543 603
intro 604
imp 262 76
mp 282 463 463
intro 607
intro 608
mp 284 463 609
intro 610
dne 611
imp 544 76
= 2 94
imp 614 76
all 615
imp 616 76
imp 546 194
imp 84 618
spec 183 0 463
spec 619 17 620
spec 84 17 463
mp 617 621 622
refl 0
law 624
subst 164 0 17 463 625
mp 262 463 626
intro 627
mp 613 623 628
mp 268 612 629
= 129 206
imp 631 76
imp 242 632
imp 633 76
imp 634 76
all 635
imp 636 76
imp 324 637
imp 638 76
imp 320 639
mp 638 463 463
intro 641
intro 642
mp 640 463 643
intro 644
dne 645
= 0 94
imp 647 76
= 2 109
imp 649 76
all 650
imp 651 76
spec 619 94 620
spec 84 94 463
mp 652 653 654
subst 164 0 94 463 625
mp 319 463 656
intro 657
mp 648 655 658
mp 324 646 659
= 94 17
imp 661 160
= 142 206
imp 663 76
all 664
imp 665 76
+ 233 5
= 667 206
imp 668 76
imp 666 669
imp 670 76
= 228 355
imp 672 76
all 673
imp 674 76
* 206 109
+ 676 17
= 677 355
imp 678 76
imp 675 679
imp 680 76
= 479 355
imp 682 76
imp 359 683
imp 684 76
= 109 94
imp 686 251
imp 687 76
imp 685 688
imp 681 689
= 205 397
imp 691 76
all 692
imp 693 76
* 355 206
+ 695 94
= 696 397
imp 697 76
imp 694 698
imp 699 76
= 419 397
imp 701 76
imp 401 702
imp 703 76
= 206 5
= 94 1
imp 706 76
imp 705 707
imp 708 76
imp 704 709
imp 700 710
all 711
v n8
= 228 713
imp 714 76
all 715
imp 716 76
* 397 355
+ 718 17
= 719 713
imp 720 76
imp 717 721
imp 722 76
= 7 713
imp 724 76
all 725
imp 726 76
* 397 5
+ 728 1
= 729 713
imp 730 76
imp 727 731
imp 732 76
= 355 5
imp 734 251
imp 735 76
imp 733 736
imp 723 737
all 738
all 739
v n9
= 228 741
imp 742 76
all 743
imp 744 76
* 713 94
+ 746 17
= 747 741
imp 748 76
imp 745 749
imp 750 76
= 7 741
imp 752 76
all 753
imp 754 76
* 713 5
+ 756 1
= 757 741
imp 758 76
imp 755 759
imp 760 76
imp 761 253
imp 751 762
all 763
all 764
all 765
v n10
= 234 767
imp 768 76
imp 232 769
imp 770 76
= 244 767
imp 772 76
imp 242 773
imp 774 76
imp 775 253
imp 771 776
all 777
all 778
all 779
all 780
spec 260 206 463
spec 781 109 782
spec 766 94 783
spec 740 5 784
spec 712 17 785
spec 690 1 786
mp 671 787 463
mp 634 788 463
mp 661 463 463
intro 790
intro 791
mp 662 789 792
intro 793
dne 794
intro 795
mp 631 463 463
intro 797
intro 798
mp 633 463 799
intro 800
dne 801
mp 631 796 802
intro 803
mp 242 463 463
intro 805
intro 806
mp 633 463 807
intro 808
dne 809
mp 242 804 810
intro 811
mp 634 812 463
mp 661 463 813
intro 814
gen 815
mp 636 660 816
intro 817
dne 818
intro 819
mp 275 463 463
intro 821
intro 822
mp 277 463 823
intro 824
dne 825
mp 275 820 826
intro 827
mp 272 463 463
intro 829
intro 830
mp 277 463 831
intro 832
dne 833
mp 272 828 834
intro 835
mp 278 836 463
mp 37 463 837
intro 838
gen 839
mp 280 630 840
intro 841
dne 842
mp 86 463 843
intro 844
= 1 5
mp 286 463 463
intro 847
intro 848
mp 297 463 849
intro 850
dne 851
mp 262 852 463
refl 1
law 854
subst 846 1 0 853 855
mp 264 463 463
intro 857
intro 858
mp 284 463 859
intro 860
dne 861
mp 262 862 463
subst 250 0 1 856 863
mp 86 463 864
intro 865
mp 606 845 866
intro 867
dne 868
intro 869
intro 870
gen 871
gen 872
gen 873
gen 874
mp 304 605 875
intro 876
= 206 166
imp 878 76
all 879
spec 195 109 463
= 190 227
imp 882 76
all 883
imp 884 76
= 190 204
imp 886 76
all 887
imp 888 76
= 205 5
imp 890 76
all 891
imp 892 76
imp 893 194
imp 889 894
spec 566 141 567
spec 895 109 896
spec 570 17 571
mp 617 898 622
mp 885 897 899
mp 232 463 463
intro 901
intro 902
mp 237 463 903
intro 904
dne 905
mp 232 900 906
mp 354 881 907
= 109 17
imp 249 76
imp 909 910
imp 911 76
= 205 6
imp 913 76
all 914
imp 915 76
* 166 109
+ 917 94
= 918 355
imp 919 76
imp 916 920
imp 921 76
* 166 17
+ 923 5
= 924 355
imp 925 76
imp 146 926
imp 927 76
= 95 206
imp 929 76
all 930
imp 931 76
+ 206 1
= 933 94
imp 934 76
all 935
imp 936 76
+ 355 1
= 938 5
imp 939 76
all 940
imp 941 76
= 8 355
imp 943 76
all 944
imp 945 76
= 206 1
imp 946 947
imp 942 948
spec 187 109 463
spec 949 17 950
= 228 141
imp 952 76
all 953
imp 954 76
* 6 94
+ 956 17
= 957 397
+ 51 109
= 959 397
= 8 109
imp 961 76
all 962
imp 963 76
imp 960 964
imp 958 965
imp 955 966
= 205 227
imp 968 76
all 969
imp 970 76
* 141 5
+ 972 94
= 973 713
* 141 1
+ 975 206
= 976 713
imp 977 177
imp 974 978
imp 971 979
all 980
+ 207 1
= 982 204
imp 983 76
all 984
imp 985 76
* 227 5
+ 987 109
= 988 741
* 227 1
+ 990 17
= 991 741
imp 992 177
imp 989 993
imp 986 994
all 995
all 996
= 213 767
= 216 767
imp 999 177
imp 998 1000
imp 211 1001
all 1002
all 1003
all 1004
v n11
= 213 1006
= 216 1006
imp 1008 177
imp 1007 1009
imp 211 1010
all 1011
all 1012
all 1013
all 1014
spec 225 355 463
spec 1015 1 1016
spec 1005 5 1017
spec 997 94 1018
spec 981 17 1019
spec 967 109 1020
mp 146 1021 463
mp 925 1022 463
mp 919 1023 463
mp 937 951 1024
= 982 141
imp 1026 76
all 1027
imp 1028 76
* 6 206
+ 1030 109
= 1031 397
+ 51 17
= 1033 397
imp 1034 946
imp 1032 1035
imp 1029 1036
s 355
+ 1038 1
= 1039 227
imp 1040 76
all 1041
imp 1042 76
+ 972 206
= 1044 713
+ 975 94
= 1046 713
imp 1047 177
imp 1045 1048
imp 1043 1049
all 1050
s 397
+ 1052 1
= 1053 204
imp 1054 76
all 1055
imp 1056 76
+ 987 355
= 1058 741
imp 1059 993
imp 1057 1060
all 1061
all 1062
spec 1005 94 1017
spec 1063 5 1064
spec 1051 109 1065
spec 1037 17 1066
mp 916 1067 463
mp 919 1068 463
mp 925 1069 463
mp 932 1025 1070
mp 909 463 1071
+ 917 5
= 918 1073
+ 1 109
= 1075 42
imp 1076 909
+ 1 206
= 1078 13
imp 1079 705
all 1080
spec 46 94 463
spec 1081 5 1082
spec 1077 917 1083
= 1031 1
= 397 1
= 957 1033
= 1 206
refl 109
law 1089
subst 1088 109 17 1071 1090
refl 924
law 1092
subst 1087 17 109 1091 1093
= 1 957
subst 1095 924 355 463 1093
subst 1086 924 1073 1094 1096
subst 1085 355 1073 1097 463
mp 1074 1084 1098
mp 249 1072 1099
intro 1100
intro 1101
mp 925 463 463
intro 1103
intro 1104
mp 927 463 1105
intro 1106
dne 1107
mp 925 1102 1108
intro 1109
mp 146 463 463
intro 1111
intro 1112
mp 927 463 1113
intro 1114
dne 1115
mp 146 1110 1116
intro 1117
= 228 5
imp 1119 76
all 1120
imp 1121 76
* 1 94
+ 1123 17
= 1124 397
imp 1125 76
imp 1122 1126
imp 1127 76
subst 1128 206 166 463 463
mp 928 1118 1129
intro 1130
mp 919 463 463
intro 1132
intro 1133
mp 921 463 1134
intro 1135
dne 1136
mp 919 1131 1137
intro 1138
mp 916 463 463
intro 1140
intro 1141
mp 921 463 1142
intro 1143
dne 1144
mp 916 1139 1145
intro 1146
= 982 5
imp 1148 76
all 1149
imp 1150 76
* 1 206
+ 1152 109
= 1153 397
imp 1154 76
imp 1151 1155
imp 1156 76
subst 1157 206 166 463 463
mp 922 1147 1158
mp 912 463 1159
intro 1160
gen 1161
mp 880 908 1162
intro 1163
dne 1164
intro 1165
intro 1166
gen 1167
gen 1168
gen 1169
gen 1170
gen 1171
gen 1172
mp 261 877 1173
intro 1174
* 207 17
+ 1176 109
s 1177
+ 1178 1
= 1179 1177
imp 1180 76
all 1181
imp 1182 76
spec 154 213 463
* 207 5
+ 1185 94
+ 1186 1
= 1187 1177
imp 1188 76
all 1189
imp 1190 76
= 1179 1186
imp 1192 76
all 1193
imp 1194 76
* 1038 94
+ 1196 206
s 1197
+ 1198 1
* 1038 17
+ 1200 109
= 1199 1201
imp 1202 76
all 1203
imp 1204 76
+ 1201 1
= 1206 5
imp 1207 76
all 1208
imp 1209 76
= 1199 5
imp 1211 76
all 1212
imp 1213 76
imp 1210 1214
imp 1205 1215
* 1052 109
+ 1217 355
s 1218
+ 1219 1
= 1220 17
imp 1221 76
all 1222
imp 1223 76
= 1220 5
imp 1225 76
all 1226
imp 1227 76
imp 90 1228
imp 1224 1229
all 1230
s 213
spec 107 1232 463
spec 1231 216 1233
spec 1216 213 1234
+ 1176 207
+ 1236 1
= 1237 1186
imp 1238 76
all 1239
imp 1240 76
= 1179 1236
imp 1242 76
all 1243
imp 1244 76
+ 1196 1038
= 1199 1246
imp 1247 76
all 1248
imp 1249 76
+ 1246 1
= 1251 5
imp 1252 76
all 1253
imp 1254 76
imp 1255 1214
imp 1250 1256
+ 212 204
spec 1231 1258 1233
spec 1257 216 1259
+ 1176 204
+ 1261 1
= 1262 1236
imp 1263 76
all 1264
imp 1265 76
= 1179 1261
imp 1267 76
all 1268
imp 1269 76
+ 1196 207
= 1199 1271
imp 1272 76
all 1273
imp 1274 76
+ 1271 1
= 1276 5
imp 1277 76
all 1278
imp 1279 76
imp 1280 1214
imp 1275 1281
+ 212 227
spec 1231 1283 1233
spec 1282 1258 1284
= 1232 1283
= 1178 1
imp 1287 1214
spec 92 1232 463
spec 1288 1283 1289
= 1 1261
addS 212 94
law 1292
refl 1283
law 1294
subst 1291 1283 1232 1293 1295
mp 1286 1290 1296
mp 1270 1285 1297
+ 1176 1
= 1299 1176
imp 1300 76
all 1301
imp 1302 76
+ 1196 1
= 1304 1196
imp 1305 76
all 1306
imp 1307 76
+ 1196 5
= 1276 1309
imp 1310 76
all 1311
imp 1312 76
imp 1151 1313
imp 1308 1314
+ 1217 1
= 1316 1217
imp 1317 76
all 1318
imp 1319 76
+ 1217 17
+ 1321 1
+ 1217 5
= 1322 1323
imp 1324 76
all 1325
imp 1326 76
imp 90 1327
imp 1320 1328
all 1329
s 713
* 1331 206
+ 1332 1
= 1333 94
imp 1334 76
all 1335
imp 1336 76
+ 1332 17
+ 1338 1
= 1339 117
imp 1340 76
all 1341
imp 1342 76
imp 90 1343
imp 1337 1344
all 1345
all 1346
spec 126 212 463
spec 1347 212 1348
spec 1330 227 1349
spec 1315 204 1350
spec 79 212 463
mp 1303 1351 1352
mp 211 1353 463
mp 1266 1298 1354
mp 1245 1260 1355
+ 1185 1
= 1357 1186
imp 1358 76
all 1359
imp 1360 76
= 1237 1185
imp 1362 76
all 1363
imp 1364 76
= 1251 1200
imp 1366 76
all 1367
imp 1368 76
+ 1200 1
= 1370 5
imp 1371 76
all 1372
imp 1373 76
imp 1374 1255
imp 1369 1375
+ 1217 1052
+ 1377 1
= 1378 17
imp 1379 76
all 1380
imp 1381 76
= 1378 5
imp 1383 76
all 1384
imp 1385 76
imp 90 1386
imp 1382 1387
all 1388
spec 107 1258 463
spec 1389 215 1390
spec 1376 216 1391
* 207 141
+ 1393 1
= 1394 1185
imp 1395 76
all 1396
imp 1397 76
= 1237 1393
imp 1399 76
all 1400
imp 1401 76
* 1038 227
= 1251 1403
imp 1404 76
all 1405
imp 1406 76
+ 1403 1
= 1408 5
imp 1409 76
all 1410
imp 1411 76
imp 1412 1255
imp 1407 1413
* 204 6
spec 1389 1415 1390
spec 1414 215 1416
= 1258 1415
= 1236 1
imp 1419 1255
spec 92 1258 463
spec 1420 1415 1421
= 1 1393
mulS 204 5
law 1424
refl 1415
law 1426
subst 1423 1415 1258 1425 1427
mp 1418 1422 1428
mp 1402 1417 1429
= 982 207
imp 1431 76
all 1432
imp 1433 76
= 1039 1038
imp 1435 76
all 1436
imp 1437 76
* 1038 5
= 1408 1439
imp 1440 76
all 1441
imp 1442 76
imp 1122 1443
imp 1438 1444
= 1053 1052
imp 1446 76
all 1447
imp 1448 76
* 1052 17
+ 1450 1
* 1052 5
= 1451 1452
imp 1453 76
all 1454
imp 1455 76
imp 90 1456
imp 1449 1457
all 1458
+ 1331 1
= 1460 94
imp 1461 76
all 1462
imp 1463 76
* 1331 17
+ 1465 1
= 1466 130
imp 1467 76
all 1468
imp 1469 76
imp 90 1470
imp 1464 1471
all 1472
all 1473
spec 139 204 463
spec 1474 204 1475
spec 1459 6 1476
spec 1445 1 1477
spec 79 204 463
mp 1434 1478 1479
mp 159 1480 463
mp 1398 1430 1481
mp 1365 1392 1482
= 216 216
spec 1359 17 463
refl 216
law 1486
mp 1484 1485 1487
intro 1488
mp 1361 1483 1489
mp 1241 1356 1490
mp 1195 1235 1491
= 216 213
= 1186 1
imp 1494 1210
spec 92 216 463
spec 1495 213 1496
= 1 1177
refl 213
law 1499
subst 1498 213 206 463 1500
subst 1494 206 213 1501 463
mp 1493 1497 1502
mp 1191 1492 1503
mp 1183 1184 1504
intro 1505
imp 177 76
spec 202 1 463
spec 201 5 1508
mp 1507 1509 463
mp 159 1506 1510
intro 1511
dne 1512
intro 1513
intro 1514
intro 1515
gen 1516
gen 1517
gen 1518
gen 1519
gen 1520
gen 1521
mp 226 1175 1522
intro 1523
imp 846 76
spec 183 1 463
spec 182 5 1526
imp 103 76
= 8 94
imp 1529 76
all 1530
imp 1531 76
imp 1528 1532
spec 179 5 463
spec 1533 1 1534
mp 173 1535 463
mp 177 1527 1536
imp 250 103
spec 92 5 463
spec 1538 1 1539
subst 846 1 5 463 855
mp 86 1540 1541
mp 90 463 1542
intro 1543
mp 1525 1537 1544
intro 1545
gen 1546
gen 1547
mp 203 1524 1548
intro 1549
spec 171 1 463
spec 547 1 548
mp 194 1552 463
subst 846 1 0 463 855
mp 545 1553 1554
intro 1555
mp 165 1551 1556
intro 1557
gen 1558
mp 196 1550 1559
intro 1560
= 142 17
imp 1562 76
all 1563
imp 1564 76
spec 154 5 463
= 228 17
imp 1567 76
all 1568
imp 1569 76
imp 90 1122
imp 1570 1571
= 205 17
imp 1573 76
all 1574
imp 1575 76
imp 90 893
imp 1576 1577
all 1578
spec 107 6 463
spec 1579 1 1580
spec 1572 5 1581
imp 251 1122
imp 103 1583
spec 183 5 463
spec 1584 1 1585
mp 90 1586 463
mp 160 1587 463
mp 159 1582 1588
mp 177 1589 463
mp 1565 1566 1590
intro 1591
dne 1592
intro 1593
intro 1594
gen 1595
gen 1596
mp 188 1561 1597
intro 1598
mp 165 1551 463
= 205 94
imp 1601 76
all 1602
imp 1603 76
spec 1602 1 463
+ 204 5
= 1606 1
= 1 115
refl 117
law 1609
subst 1608 117 17 463 1610
subst 584 17 117 1611 586
= 1606 110
= 1 17
refl 5
law 1615
subst 1614 5 166 463 1616
+ 189 513
+ 94 166
+ 109 6
= 1 1620
= 1620 1
+ 94 190
+ 189 5
+ 109 1624
= 1625 1
+ 189 95
+ 109 5
+ 189 1628
= 1629 190
= 110 1075
spec 15 94 463
spec 1631 1 1632
refl 1627
law 1634
subst 1630 95 513 1633 1635
+ 109 190
+ 189 110
= 1637 1638
+ 206 8
+ 5 933
= 1640 1641
all 1642
spec 34 94 463
spec 1643 189 1644
spec 1639 1 1645
subst 1626 1627 1618 1636 1646
= 1620 110
= 6 1
+ 1 189
spec 15 1 463
spec 14 189 1651
+ 5 189
= 1 1653
= 1653 1
+ 1 0
s 1656
+ 5 0
s 1658
= 1659 166
add0 1
law 1661
refl 1657
law 1663
subst 1660 1656 1 1662 1664
addS 1 0
law 1666
subst 1655 1657 166 1665 1667
refl 1650
law 1669
subst 1654 1650 166 1668 1670
subst 1649 1650 190 1652 1671
refl 1619
law 1673
subst 1648 166 190 1672 1674
subst 1622 1623 1618 1647 1675
subst 1621 1619 1618 1676 1674
+ 189 94
+ 1678 1
+ 189 109
+ 1680 5
= 1681 1
+ 1680 1
= 1683 1638
+ 1624 1
+ 189 8
= 1685 1686
all 1687
spec 23 189 463
spec 1688 94 1689
spec 1684 1 1690
subst 1682 1627 1618 1636 1691
= 1606 13
= 204 1
+ 94 189
spec 1631 189 1632
+ 109 189
= 1 1697
= 1697 1
+ 94 0
s 1700
+ 109 0
s 1702
= 1703 166
add0 94
law 1705
refl 1701
law 1707
subst 1704 1700 94 1706 1708
addS 94 0
law 1710
subst 1699 1701 227 1709 1711
refl 1695
law 1713
subst 1698 1695 227 1712 1714
subst 1694 1695 1678 1696 1715
refl 228
law 1717
subst 1693 227 1678 1716 1718
subst 1607 1679 1618 1692 1719
subst 1607 1618 1619 1677 1720
subst 1613 166 5 1617 1721
subst 1607 117 17 1612 1722
mp 1567 1605 1723
intro 1724
mp 1604 463 1725
intro 1726
gen 1727
mp 169 1600 1728
intro 1729
dne 1730
mp 1570 463 1731
intro 1732
= 94 95
= 1 1700
+ 17 0
add0 17
law 1737
refl 1736
law 1739
subst 1735 1736 17 1738 1740
subst 1734 0 1 1554 1741
subst 706 25 5 463 1742
mp 37 463 1743
intro 1744
dne 1745
mp 1570 463 1746
intro 1747
mp 165 1733 1748
intro 1749
dne 1750
mp 1570 463 1751
intro 1752
gen 1753
mp 89 463 1754
intro 1755
dne 1756
intro 1757
intro 1758
gen 1759
gen 1760
mp 184 1599 1761
intro 1762
imp 159 76
= 8 141
imp 1765 76
all 1766
imp 1767 76
imp 1764 1768
all 1769
imp 179 1770
all 1771
imp 84 76
= 8 0
imp 1774 76
all 1775
imp 1776 76
imp 1773 1777
all 1778
ind 179
mp 84 463 573
intro 1781
dne 1782
intro 1783
gen 1784
mp 1779 1780 1785
= 25 227
imp 1787 76
all 1788
imp 1789 76
= 8 204
imp 1791 76
all 1792
imp 1793 76
spec 148 1 463
spec 147 17 1795
= 110 5
imp 1797 76
all 1798
imp 1799 76
imp 1800 76
imp 1801 964
spec 1802 1 463
imp 1800 916
spec 148 17 463
spec 1804 1 1805
mp 103 1806 463
subst 893 166 5 1617 1807
mp 1570 463 1808
intro 1809
mp 1528 1803 1810
mp 1532 1796 1811
subst 1794 166 5 1617 1812
mp 1790 463 1813
intro 1814
gen 1815
mp 169 1600 1816
intro 1817
dne 1818
mp 1768 463 1819
intro 1820
= 8 227
imp 1822 76
all 1823
imp 1824 76
spec 84 6 463
subst 1825 0 1 1554 1826
mp 1768 463 1827
intro 1828
mp 165 1821 1829
intro 1830
dne 1831
intro 1832
gen 1833
intro 1834
gen 1835
mp 1772 1786 1836
mp 180 1763 1837
intro 1838
= 166 0
imp 1840 76
= 6 166
imp 1842 76
all 1843
imp 1844 76
imp 1841 1845
imp 171 1846
all 1847
= 0 0
imp 1849 76
= 0 166
imp 1851 76
all 1852
imp 1853 76
imp 1850 1854
ind 171
mp 1849 463 625
intro 1857
dne 1858
intro 1859
mp 1855 1856 1860
= 166 166
spec 1843 1 463
refl 166
law 1864
mp 1862 1863 1865
intro 1866
intro 1867
intro 1868
gen 1869
mp 1848 1861 1870
mp 172 1839 1871
intro 1872
mp 159 1582 463
spec 92 1 463
spec 91 5 1875
subst 1614 5 1 463 1616
mp 846 1876 1877
mp 177 1874 1878
mp 1565 1566 1879
intro 1880
intro 1881
gen 1882
gen 1883
mp 163 1873 1884
intro 1885
nz 1
law 1887
+ 5 166
= 1889 1658
+ 1 6
= 1891 1656
= 6 0
imp 1892 1893
+ 1 141
= 1895 13
= 141 5
imp 1896 1897
all 1898
spec 46 166 463
spec 1899 0 1900
spec 1894 5 1901
+ 17 6
= 1903 1
+ 141 5
= 1905 1
= 1 1736
add0 5
law 1908
refl 1658
law 1910
subst 1907 1658 5 1909 1911
subst 1906 5 1658 1912 463
+ 189 13
= 1 1905
+ 189 17
+ 1916 5
= 1917 1
+ 189 18
= 1919 190
= 25 42
spec 15 5 463
spec 1921 1 1922
refl 1686
law 1924
subst 1920 8 13 1923 1925
+ 1916 1
+ 189 25
= 1927 1928
spec 1688 5 1689
spec 1929 1 1930
subst 1918 1686 1914 1926 1931
= 1905 13
= 141 1
spec 1921 189 1922
+ 17 189
= 1 1936
= 1936 1
s 1736
= 1939 166
refl 1659
law 1941
subst 1940 1658 5 1909 1942
addS 5 0
law 1944
subst 1938 1659 6 1943 1945
refl 1653
law 1947
subst 1937 1653 6 1946 1948
subst 1934 1653 1624 1935 1949
refl 7
law 1951
subst 1933 6 1624 1950 1952
subst 1906 1685 1914 1932 1953
subst 1915 7 1914 1954 1952
+ 5 190
+ 17 1624
= 1957 1
+ 17 190
= 1959 1928
+ 94 8
+ 5 95
= 1961 1962
all 1963
spec 34 5 463
spec 1964 189 1965
spec 1960 1 1966
subst 1958 1686 1914 1926 1967
= 1903 25
refl 1889
law 1970
subst 1969 166 190 1672 1971
subst 1904 1956 1914 1968 1972
subst 1904 1914 7 1955 1973
subst 1904 7 1658 1913 1974
mp 1890 1902 1975
mp 1840 1888 1976
mp 76 463 1977
intro 1978
gen 1979
mp 152 463 1980
intro 1981
dne 1982
intro 1983
gen 1984
mp 155 1886 1985
intro 1986
spec 953 1 463
+ 227 5
= 1989 166
= 1 117
refl 25
law 1992
subst 1991 25 5 463 1993
subst 1614 5 25 1994 1616
= 1989 1
+ 189 42
s 25
s 117
= 1 1999
= 1999 1
+ 42 189
+ 5 94
+ 2003 189
= 2004 1
+ 1 1916
= 1956 1686
spec 34 1 463
spec 33 189 2008
spec 2007 17 2009
+ 1 1936
+ 5 1695
= 2012 8
spec 514 189 515
refl 2011
law 2015
subst 2013 1936 1916 2014 2016
+ 2003 1
= 2018 1962
spec 23 1 463
spec 22 17 2020
spec 2019 189 2021
subst 2005 2011 2006 2017 2022
subst 2005 2006 1997 2010 2023
s 42
= 1 2004
+ 42 0
s 2027
+ 2003 0
s 2029
= 2030 166
add0 42
law 2032
refl 2028
law 2034
subst 2031 2027 42 2033 2035
addS 42 0
law 2037
subst 2005 2028 2025 2036 2038
refl 2002
law 2040
subst 2026 2002 2025 2039 2041
= 1999 166
spec 514 1 515
refl 1998
law 2045
subst 2043 25 42 2044 2046
subst 2001 2025 2002 2042 2047
subst 2001 2002 1997 2024 2048
subst 2000 1998 1997 2049 2046
+ 1678 5
= 2051 1
+ 189 117
= 2053 190
refl 1928
law 2055
subst 2054 25 42 2044 2056
= 1679 1627
spec 1688 17 1689
spec 2058 1 2059
subst 2052 1928 1997 2057 2060
= 1989 13
= 227 1
= 1 1695
= 1695 1
= 1701 166
refl 1939
law 2067
subst 2066 1736 17 1738 2068
addS 17 0
law 2070
subst 2065 1939 141 2069 2071
refl 1936
law 2073
subst 2064 1936 141 2072 2074
subst 2063 1936 1916 2014 2075
refl 142
law 2077
subst 2062 141 1916 2076 2078
subst 1996 1927 1997 2061 2079
subst 1996 1997 1998 2050 2080
subst 1990 25 5 1995 2081
mp 143 1988 2082
intro 2083
mp 955 463 2084
intro 2085
gen 2086
mp 89 463 2087
intro 2088
dne 2089
intro 2090
gen 2091
gen 2092
mp 149 1987 2093
intro 2094
= 479 128
imp 2096 76
all 2097
imp 2098 76
+ 404 1
= 2100 362
imp 2101 76
all 2102
imp 2103 76
+ 508 518
+ 362 2105
= 2106 128
spec 2102 2105 463
* 17 109
+ 2109 57
+ 404 2110
= 2111 1123
+ 206 5
+ 355 17
= 1 2114
refl 2113
law 2116
subst 2115 2113 109 463 2117
subst 1088 109 2113 2118 1090
* 2114 5
+ 2109 2120
+ 404 2121
* 2114 1
= 2122 2123
= 1 1628
refl 95
law 2126
subst 2125 95 17 463 2127
subst 584 17 95 2128 586
= 2122 1
* 94 206
+ 508 2131
+ 1152 2132
+ 57 2133
* 2113 95
* 2114 1628
= 1 2136
= 2136 1
+ 5 206
* 2139 513
+ 17 355
+ 5 109
* 2141 2142
= 2143 1
+ 57 508
+ 1152 2131
+ 2145 2146
* 5 17
+ 2148 2109
* 5 355
* 109 355
+ 2150 2151
+ 2149 2152
= 2153 1
+ 508 2146
+ 57 2155
+ 2109 2152
+ 2148 2157
+ 2148 1
= 2158 2159
+ 2150 1
+ 2109 2161
+ 2109 1
+ 2150 2163
= 2162 2164
+ 2131 8
+ 2131 1
+ 5 2167
= 2166 2168
all 2169
spec 34 508 463
spec 2170 1152 2171
spec 2165 2131 2172
refl 2156
law 2174
subst 2160 2155 2133 2173 2175
+ 2149 1
+ 2148 2163
= 2177 2178
* 17 94
+ 2180 5
+ 2181 1
+ 2180 8
= 2182 2183
all 2184
spec 23 57 463
spec 2185 508 2186
spec 2179 2146 2187
subst 2154 2156 2134 2176 2188
* 5 513
* 206 513
+ 2190 2191
* 17 2142
* 355 2142
+ 2193 2194
= 2195 1
+ 2145 2191
+ 2149 2194
= 2198 2177
= 2194 1
* 206 1
+ 2201 362
+ 418 404
= 2203 1
+ 1152 362
+ 2150 404
= 2206 2161
* 355 1
* 1 355
= 2208 2209
spec 59 206 463
spec 2210 94 2211
refl 2205
law 2213
subst 2207 362 2131 2212 2214
+ 1 404
= 2203 2216
spec 2210 1 2211
refl 2202
law 2219
subst 2217 2201 1152 2218 2220
subst 2204 2205 2146 2215 2221
* 355 8
+ 418 2208
= 2223 2224
* 397 8
* 397 1
+ 728 2227
= 2226 2228
all 2229
spec 67 206 463
spec 2230 1 2231
spec 2225 94 2232
subst 2200 2202 2146 2222 2233
refl 2197
law 2235
subst 2199 2191 2146 2234 2236
+ 1 2194
= 2195 2238
= 2193 1
+ 52 508
+ 62 2109
+ 1 2109
= 2242 2243
* 1 17
= 63 2245
spec 59 5 463
spec 2246 1 2247
refl 2241
law 2249
subst 2244 52 57 2248 2250
* 94 8
* 94 1
+ 130 2253
= 2252 2254
all 2255
spec 67 5 463
spec 2256 1 2257
spec 65 94 2258
subst 2240 2241 2145 2251 2259
refl 2192
law 2261
subst 2239 2190 2145 2260 2262
subst 2196 2197 2147 2237 2263
* 2141 1
+ 63 2208
= 2265 2266
* 117 1
+ 2253 52
= 2268 2269
all 2270
spec 73 5 463
spec 2271 206 2272
spec 2267 513 2273
subst 2144 2192 2147 2264 2274
subst 2144 2147 2134 2189 2275
* 2139 95
* 2141 1628
= 2278 2265
refl 2277
law 2280
subst 2279 95 513 1633 2281
* 1 1628
= 2136 2283
+ 1 355
= 938 2285
spec 15 206 463
spec 2286 5 2287
refl 2135
law 2289
subst 2284 2113 2139 2288 2290
subst 2138 2277 2140 2282 2291
subst 2138 2140 2134 2276 2292
subst 2137 2135 2134 2293 2290
+ 1152 508
+ 57 2295
+ 2131 2296
+ 2150 2109
+ 2148 2298
+ 2151 2299
= 2300 1
+ 2131 2295
+ 57 2302
+ 2151 2298
+ 2148 2304
= 2305 2159
= 2304 1
+ 2131 508
+ 1152 2308
+ 2151 2109
+ 2150 2310
= 2311 2161
+ 2151 1
+ 1 2151
= 2313 2314
spec 15 2131 463
spec 2315 508 2316
refl 2309
law 2318
subst 2312 2308 2132 2317 2319
+ 2151 2161
+ 2150 2313
= 2321 2322
* 206 397
+ 2324 8
+ 2324 1
+ 5 2326
= 2325 2327
all 2328
spec 34 2131 463
spec 2329 1152 2330
spec 2323 508 2331
subst 2307 2309 2133 2320 2332
refl 2303
law 2334
subst 2306 2302 2133 2333 2335
+ 2151 2159
+ 2148 2313
= 2337 2338
spec 2329 57 2330
spec 2339 2295 2340
subst 2301 2303 2134 2336 2341
* 2113 1
+ 508 2343
+ 2131 2344
+ 2151 2121
= 2346 2313
= 2121 1
+ 57 1152
+ 508 2349
+ 2148 2150
+ 2109 2351
= 2352 1
+ 508 1152
+ 57 2354
+ 2109 2150
+ 2148 2356
= 2357 2159
= 2163 2243
spec 15 508 463
spec 2359 1152 2360
refl 2355
law 2362
subst 2358 2354 2295 2361 2363
+ 2109 2159
= 2365 2178
spec 2170 57 2171
spec 2366 1152 2367
subst 2353 2355 2296 2364 2368
= 2121 2163
= 2120 1
* 2139 1
* 2141 5
= 2373 1
+ 52 2201
+ 62 418
= 2376 1
+ 57 2201
+ 2148 418
= 2379 2159
refl 2378
law 2381
subst 2380 2201 1152 2218 2382
+ 1 418
= 2376 2384
refl 2375
law 2386
subst 2385 52 57 2248 2387
subst 2377 2378 2349 2383 2388
spec 2267 1 2273
subst 2374 2375 2349 2389 2390
= 2120 57
refl 2343
law 2393
subst 2392 2113 2139 2288 2394
subst 2371 2372 2349 2391 2395
refl 2344
law 2397
subst 2370 2343 2349 2396 2398
subst 2348 2350 2296 2369 2399
refl 2345
law 2401
subst 2347 2344 2296 2400 2402
+ 1 2121
= 2122 2404
+ 362 2344
refl 2406
law 2407
subst 2405 362 2131 2212 2408
subst 2130 2345 2297 2403 2409
subst 2130 2297 2134 2342 2410
subst 2130 2134 2135 2294 2411
subst 2124 95 17 2129 2412
subst 2112 2113 109 2119 2413
mp 2107 2108 2414
intro 2415
mp 2104 463 2416
intro 2417
gen 2418
mp 98 463 2419
intro 2420
dne 2421
mp 2099 463 2422
intro 2423
gen 2424
mp 113 463 2425
intro 2426
dne 2427
intro 2428
intro 2429
gen 2430
gen 2431
gen 2432
gen 2433
mp 140 2095 2434
intro 2435
+ 206 94
+ 2437 1
= 2438 115
imp 2439 76
all 2440
imp 2441 76
+ 355 109
+ 2443 1
= 2444 2437
imp 2445 76
all 2446
imp 2447 76
+ 2437 8
= 2449 115
spec 2446 8 463
+ 2443 18
= 2452 513
+ 2114 1
= 2452 2454
= 2452 1
+ 94 206
+ 5 2457
+ 1 2458
+ 2113 95
+ 2114 1628
= 1 2461
= 2461 1
+ 2139 513
+ 2141 2142
= 2465 1
+ 1 2457
+ 5 2467
spec 1964 1 1965
spec 32 2457 2469
+ 206 513
+ 5 2471
+ 355 2142
+ 17 2473
= 2474 25
= 2473 1
+ 1 2437
+ 5 2443
= 2478 8
spec 2286 94 2287
refl 2477
law 2481
subst 2479 2437 2457 2480 2482
+ 355 8
+ 5 938
= 2484 2485
+ 397 8
+ 397 1
+ 5 2488
= 2487 2489
all 2490
spec 34 206 463
spec 2491 1 2492
spec 2486 94 2493
subst 2476 2477 2467 2483 2494
refl 2472
law 2496
subst 2475 2471 2467 2495 2497
+ 2141 1
+ 17 938
= 2499 2500
+ 117 1
= 2502 1961
all 2503
spec 23 5 463
spec 2504 206 2505
spec 2501 513 2506
subst 2466 2472 2468 2498 2507
subst 2466 2468 2459 2470 2508
+ 2139 95
+ 2141 1628
= 2511 2499
refl 2510
law 2513
subst 2512 95 513 1633 2514
+ 1 1628
= 2461 2516
refl 2460
law 2518
subst 2517 2113 2139 2288 2519
subst 2463 2510 2464 2515 2520
subst 2463 2464 2459 2509 2521
subst 2462 2460 2459 2522 2519
+ 2457 13
+ 109 355
+ 5 17
+ 2525 2526
= 2527 1
+ 1 2139
+ 94 2529
+ 5 2141
+ 109 2531
= 2532 1
+ 94 2139
+ 1 2534
+ 109 2141
+ 5 2536
= 2537 8
+ 109 25
+ 17 110
= 2539 2540
spec 1643 5 1644
spec 2541 206 2542
refl 2535
law 2544
subst 2538 2534 2458 2543 2545
+ 109 8
+ 5 110
= 2547 2548
spec 1643 1 1644
spec 2549 2139 2550
subst 2533 2535 2459 2546 2551
+ 206 13
+ 94 2553
+ 355 2526
+ 109 2555
= 2556 110
= 2555 1
+ 1 2113
+ 5 2114
= 2560 8
refl 2559
law 2562
subst 2561 2113 2139 2288 2563
spec 2486 5 2493
subst 2558 2559 2529 2564 2565
refl 2554
law 2567
subst 2557 2553 2529 2566 2568
+ 2525 1
+ 109 938
= 2570 2571
+ 2113 1
= 2573 1640
all 2574
spec 23 94 463
spec 2575 206 2576
spec 2572 13 2577
subst 2528 2554 2530 2569 2578
subst 2528 2530 2459 2552 2579
+ 2457 8
+ 2525 18
= 2582 2570
refl 2581
law 2584
subst 2583 8 13 1923 2585
+ 1 18
= 2452 2587
refl 2449
law 2589
subst 2588 2437 2457 2480 2590
subst 2456 2581 2524 2586 2591
subst 2456 2524 2459 2580 2592
subst 2456 2459 2460 2523 2593
subst 2455 95 17 2129 2594
subst 2453 2113 109 2119 2595
mp 2450 2451 2596
intro 2597
mp 2448 463 2598
intro 2599
gen 2600
mp 98 463 2601
intro 2602
dne 2603
mp 2442 463 2604
intro 2605
gen 2606
mp 113 463 2607
intro 2608
dne 2609
intro 2610
intro 2611
gen 2612
gen 2613
gen 2614
gen 2615
mp 127 2436 2616
intro 2617
= 110 17
imp 2619 76
all 2620
imp 2621 76
= 2547 17
spec 935 8 463
+ 206 18
= 2625 1
= 2625 13
= 1 109
+ 206 17
= 1 2629
refl 1628
law 2631
subst 2630 1628 94 463 2632
refl 94
law 2634
subst 2628 94 1628 2633 2635
+ 1 2142
+ 1628 1
+ 2629 5
= 1 2639
= 2639 1
+ 2142 1
+ 17 206
+ 2643 5
= 2644 1
+ 5 1075
spec 32 109 2469
+ 17 2113
= 2648 25
= 933 1078
spec 15 109 463
spec 2650 1 2651
refl 2548
law 2653
subst 2649 110 1075 2652 2654
+ 2643 1
+ 17 933
= 2656 2657
spec 2504 109 2505
spec 2658 1 2659
subst 2645 2548 2646 2655 2660
subst 2645 2646 2637 2647 2661
= 2639 13
spec 2650 5 2651
refl 2638
law 2665
subst 2663 1628 2142 2664 2666
subst 2641 2642 2637 2662 2667
subst 2640 2638 2637 2668 2666
+ 109 13
+ 206 2526
= 2671 1
+ 5 2629
= 2673 8
refl 2516
law 2675
subst 2674 1628 2142 2664 2676
all 2486
spec 34 109 463
spec 2678 1 2679
spec 1642 5 2680
subst 2672 2516 2637 2677 2681
= 2625 933
refl 2547
law 2684
subst 2683 8 13 1923 2685
subst 2626 2670 2637 2682 2686
subst 2626 2637 2638 2669 2687
subst 2627 1628 94 2636 2688
subst 2626 95 17 2129 2689
mp 2623 2624 2690
intro 2691
mp 937 463 2692
intro 2693
gen 2694
mp 98 463 2695
intro 2696
dne 2697
mp 2622 463 2698
intro 2699
gen 2700
mp 98 463 2701
intro 2702
dne 2703
intro 2704
intro 2705
gen 2706
gen 2707
gen 2708
mp 108 2618 2709
intro 2710
= 1658 1
spec 88 0 463
= 1736 1
subst 2714 5 1 463 1909
mp 2712 2713 2715
intro 2716
intro 2717
gen 2718
gen 2719
mp 93 2711 2720
intro 2721
spec 82 1 463
spec 3 1 463
mp 3 2723 2724
intro 2725
gen 2726
mp 85 2722 2727
intro 2728
= 1656 1
spec 77 0 463
mp 2730 2731 1662
intro 2732
gen 2733
mp 80 2729 2734
intro 2735
+ 94 17
* 2737 5
= 2738 1
* 1 18
* 5 2737
= 2741 1
+ 2245 57
+ 508 2148
= 2744 1
+ 63 57
+ 130 2148
= 2747 287
spec 59 1 463
spec 58 5 2749
refl 2746
law 2751
subst 2748 57 52 2750 2752
+ 1 2148
= 2744 2754
spec 58 17 2749
refl 2743
law 2757
subst 2755 2245 63 2756 2758
subst 2745 2746 70 2753 2759
* 5 95
+ 508 52
= 2761 2762
spec 67 1 463
spec 66 17 2764
spec 2763 5 2765
subst 2742 2743 70 2760 2766
* 2737 1
* 1 2737
= 2768 2769
spec 59 18 463
spec 2770 1 2771
subst 2739 2740 70 2767 2772
gen 2773
gen 2774
gen 2775
mp 74 2736 2776
intro 2777
* 17 1889
* 17 166
+ 62 2780
= 2779 2781
imp 65 2782
all 2783
* 5 1656
* 5 0
+ 52 2786
= 2785 2787
ind 65
* 17 1658
= 2790 1
= 62 1
+ 52 0
+ 62 0
= 2794 309
* 17 0
= 1 2796
mul0 5
law 2798
refl 2786
law 2800
subst 2797 2786 0 2799 2801
refl 2793
law 2803
subst 2795 0 2786 2802 2804
= 1 2794
add0 52
law 2807
subst 2806 2793 52 2808 2804
subst 2792 2793 2787 2805 2809
= 2790 63
refl 2785
law 2812
subst 2811 1656 1 1662 2813
subst 2791 52 2787 2810 2814
mp 2788 2789 2815
* 94 1903
= 2817 1
* 17 9
s 18
* 94 2820
= 2821 1
+ 61 17
* 94 18
+ 2824 94
= 2825 1
+ 64 17
+ 273 130
+ 2828 94
= 2829 1
+ 63 17
+ 62 2831
+ 130 94
+ 273 2833
= 2834 274
* 94 6
= 1 2836
mulS 17 1
law 2838
refl 2780
law 2840
subst 2837 2780 2831 2839 2841
refl 2832
law 2843
subst 2835 2831 2780 2842 2844
+ 2828 1
+ 273 287
= 2846 2847
+ 667 1
+ 233 8
= 2849 2850
all 2851
spec 23 62 463
spec 2852 63 2853
spec 2848 17 2854
subst 2830 2832 2781 2845 2855
= 2825 513
refl 2823
law 2858
subst 2857 61 64 463 2859
subst 2826 2827 2781 2856 2860
mulS 17 8
law 2862
subst 2822 2823 2781 2861 2863
= 2817 2253
addS 5 1
law 2866
refl 2779
law 2868
subst 2865 1889 9 2867 2869
subst 2818 2819 2781 2864 2870
intro 2871
gen 2872
mp 2784 2816 2873
gen 2874
gen 2875
mp 68 2778 2876
intro 2877
* 5 166
* 166 5
= 2879 2880
imp 58 2881
all 2882
* 1 0
= 2884 48
ind 58
= 2786 1
* 0 5
= 1 2888
spec 49 1 463
refl 48
law 2891
subst 2889 48 0 2890 2892
mul0 1
law 2894
subst 2887 0 48 2893 2895
mp 2885 2886 2896
* 17 6
= 2898 1
+ 52 5
+ 62 17
= 2901 1
+ 57 5
* 6 17
= 1 2904
spec 55 1 463
spec 54 5 2906
refl 2880
law 2908
subst 2905 2880 2903 2907 2909
= 2901 42
refl 2900
law 2912
subst 2911 52 57 463 2913
subst 2902 2903 2880 2910 2914
mulS 5 1
law 2916
subst 2899 2900 2880 2915 2917
intro 2918
gen 2919
mp 2883 2897 2920
gen 2921
mp 60 2878 2922
intro 2923
* 6 166
+ 2879 166
= 2925 2926
imp 54 2927
all 2928
* 166 0
+ 2884 0
= 2930 2931
ind 54
* 6 0
= 2934 1
+ 2786 0
= 1 2936
add0 2884
law 2938
refl 2931
law 2940
subst 2937 2931 2884 2939 2941
= 1 2786
refl 2884
law 2944
subst 2943 2884 0 2895 2945
subst 545 2884 2931 2942 2946
mul0 166
law 2948
subst 2935 0 2931 2947 2949
mp 2932 2933 2950
* 141 6
= 2952 1
+ 51 6
+ 972 141
= 2955 1
+ 53 6
+ 62 5
+ 2958 141
= 2959 1
+ 53 5
s 2961
+ 2958 17
s 2963
= 2964 1
+ 2900 1
s 2966
+ 2901 5
s 2968
= 2969 1
+ 2900 166
+ 2901 6
= 2972 1891
= 1 2898
refl 2879
law 2975
subst 2974 2879 2900 2917 2976
refl 2971
law 2978
subst 2973 2900 2879 2977 2979
= 1 2972
addS 2900 1
law 2982
subst 2981 2971 2967 2983 2979
subst 2970 2971 2926 2980 2984
= 2964 166
+ 2958 1
+ 309 5
= 2987 2988
+ 273 5
+ 2990 1
+ 274 5
= 2991 2992
all 2993
spec 29 52 463
spec 2994 1 2995
spec 2989 5 2996
refl 2962
law 2998
subst 2986 2961 2966 2997 2999
subst 2965 2967 2926 2985 3000
addS 53 5
law 3002
subst 2960 2962 2926 3001 3003
= 2955 1895
refl 2954
law 3006
subst 3005 51 53 463 3007
subst 2956 2957 2926 3004 3008
mulS 6 1
law 3010
subst 2953 2954 2926 3009 3011
intro 3012
gen 3013
mp 2929 2951 3014
gen 3015
mp 56 2924 3016
intro 3017
* 0 166
= 3019 0
imp 49 3020
all 3021
* 0 0
= 3023 0
ind 49
mul0 0
law 3026
mp 3024 3025 3027
* 0 6
= 3029 1
+ 48 0
+ 2888 0
= 3032 1
add0 48
law 3034
subst 3033 48 0 463 3035
mulS 0 1
law 3037
subst 3030 3031 0 3036 3038
intro 3039
gen 3040
mp 3022 3028 3041
mp 50 3018 3042
intro 3043
= 95 25
imp 3045 661
= 110 8
= 109 5
imp 3047 3048
all 3049
spec 40 17 463
spec 3050 5 3051
spec 3046 1 3052
= 117 1
= 2003 1
spec 14 5 1651
subst 3055 13 8 3056 463
subst 3054 42 8 3057 2044
mp 36 3053 3058
intro 3059
gen 3060
gen 3061
gen 3062
mp 47 3044 3063
intro 3064
+ 17 166
= 3066 1889
imp 3067 37
imp 38 3068
all 3069
= 1658 1656
imp 3071 86
ind 38
subst 2714 1656 1 1662 463
subst 250 1658 1 3074 1912
intro 3075
mp 3072 3073 3076
= 1998 9
inj 25 8
law 3079
+ 94 6
= 3081 1
subst 3082 1889 9 2867 463
= 1 3081
addS 17 1
law 3085
refl 3066
law 3087
subst 3084 3066 1998 3086 3088
subst 2001 3066 9 3083 3089
mp 3078 3080 3090
mp 36 463 3091
intro 3092
intro 3093
gen 3094
mp 3070 3077 3095
gen 3096
gen 3097
mp 41 3065 3098
intro 3099
+ 94 18
= 3101 1
+ 2737 5
= 3103 1
+ 2526 1
+ 17 94
+ 3106 1
+ 17 95
= 3107 3108
spec 2504 17 2505
spec 3109 1 3110
= 3103 13
spec 514 5 515
refl 19
law 3114
subst 3112 18 2526 3113 3115
subst 3104 3105 31 3111 3116
= 1 3103
+ 2737 1
+ 94 25
= 3119 3120
= 2638 2547
all 3122
spec 23 17 463
spec 3123 5 3124
spec 3121 1 3125
subst 3118 19 20 3126 3115
subst 3102 19 31 3117 3127
gen 3128
gen 3129
gen 3130
mp 35 3100 3131
intro 3132
+ 17 13
+ 117 17
= 1 3135
spec 3123 1 3124
spec 2503 5 3137
refl 26
law 3139
subst 3136 26 3134 3138 3140
= 3101 95
refl 20
law 3143
subst 3142 8 13 1923 3144
subst 3102 3134 26 3141 3145
subst 3104 20 26 3146 3126
gen 3147
gen 3148
gen 3149
mp 30 3133 3150
intro 3151
+ 18 166
+ 17 1889
= 3153 3154
imp 21 3155
all 3156
+ 8 0
+ 5 1656
= 3158 3159
ind 21
+ 18 0
= 3162 1
= 18 25
= 1 1658
refl 1656
law 3166
subst 3165 1656 1 1662 3167
refl 8
law 3169
subst 3164 1 1656 3168 3170
add0 8
law 3172
subst 3163 8 3159 3171 3173
mp 3160 3161 3174
+ 2737 6
= 3176 1
s 19
s 3103
= 3179 1
s 20
s 3101
= 3182 1
+ 17 9
+ 94 2820
= 3185 95
= 1 1903
subst 3187 1889 9 2867 1971
refl 3184
law 3189
subst 3186 9 1889 3188 3190
= 1 3185
addS 17 8
law 3193
subst 3192 3184 3181 3194 3190
subst 3183 3184 3154 3191 3195
= 3179 166
refl 3178
law 3198
subst 3197 19 20 463 3199
subst 3180 3181 3154 3196 3200
addS 18 1
law 3202
subst 3177 3178 3154 3201 3203
intro 3204
gen 3205
mp 3157 3175 3206
gen 3207
gen 3208
mp 24 3152 3209
intro 3210
+ 166 5
= 1889 3212
imp 14 3213
all 3214
= 1656 2
ind 14
+ 0 5
= 1 3218
refl 2
law 3220
subst 3219 2 1 2724 3221
subst 2712 1 2 3222 1662
mp 3216 3217 3223
= 2820 1
s 13
+ 6 17
= 1 3227
spec 11 1 463
spec 10 5 3229
refl 3212
law 3231
subst 3228 3212 3226 3230 3232
= 2820 166
refl 9
law 3235
subst 3234 8 13 463 3236
subst 3225 3226 3212 3233 3237
subst 1904 9 3212 3238 2867
intro 3239
gen 3240
mp 3215 3224 3241
gen 3242
mp 16 3211 3243
intro 3244
+ 6 166
s 1889
= 3246 3247
imp 10 3248
all 3249
+ 166 0
= 3251 1657
ind 10
+ 6 0
= 3254 1
subst 1842 1 1656 3168 1865
add0 166
law 3257
subst 3255 166 1657 3256 3258
mp 3252 3253 3259
+ 141 6
= 3261 1
s 7
s 1905
= 3264 1
s 9
s 2820
= 3267 166
refl 3266
law 3269
subst 3268 9 1889 3188 3270
= 3264 166
refl 3263
law 3273
subst 3272 7 9 463 3274
subst 3265 3266 3247 3271 3275
addS 6 1
law 3277
subst 3262 3263 3247 3276 3278
intro 3279
gen 3280
mp 3250 3260 3281
gen 3282
mp 12 3245 3283
intro 3284
+ 0 166
= 3286 166
imp 3 3287
all 3288
+ 0 0
= 3290 0
ind 3
add0 0
law 3293
mp 3291 3292 3294
+ 0 6
= 3296 1
s 2
s 3218
= 3299 166
refl 3298
law 3301
subst 3300 2 1 463 3302
addS 0 1
law 3304
subst 3297 3298 166 3303 3305
intro 3306
gen 3307
mp 3289 3295 3308
mp 4 3285 3309"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (((((n0 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((n0 * n3) + n4) = (n1 + (n0 * n2))) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((((n0 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (((n0 * n3) + n4) = (n1 + (n0 * n2))))))) → (n3 = n2))))))) :=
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
