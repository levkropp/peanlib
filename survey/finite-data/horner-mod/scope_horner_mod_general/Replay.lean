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
z
s 82
+ 83 2
v n12
* 83 85
s 86
= 84 87
imp 88 10
all 89
imp 90 10
v n13
* 2 87
+ 93 82
= 92 94
imp 95 10
all 96
imp 97 10
imp 98 10
imp 91 99
imp 100 10
v n10
* 83 102
s 103
= 84 104
imp 105 10
all 106
imp 107 10
v n11
* 2 104
+ 110 82
= 109 111
imp 112 10
all 113
imp 114 10
imp 115 10
imp 108 116
imp 117 10
v n5
s 119
+ 120 2
v n9
s 122
* 123 85
s 124
= 121 125
imp 126 10
all 127
imp 128 10
* 2 125
+ 130 119
= 92 131
imp 132 10
all 133
imp 134 10
imp 135 10
imp 129 136
imp 137 10
+ 5 2
* 123 102
s 140
= 139 141
imp 142 10
all 143
imp 144 10
* 2 141
+ 146 4
= 109 147
imp 148 10
all 149
imp 150 10
imp 151 10
imp 145 152
imp 153 10
= 3 85
imp 155 10
all 156
imp 157 10
v n15
* 1 159
s 160
= 25 161
imp 162 10
all 163
imp 164 10
v n16
* 2 161
+ 167 14
= 166 168
imp 169 10
all 170
imp 171 10
imp 172 10
imp 165 173
imp 174 10
* 1 92
s 176
= 32 177
imp 178 10
all 179
imp 180 10
v n14
* 2 177
+ 183 6
= 182 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 181 189
imp 190 10
* 85 0
+ 6 192
s 193
+ 194 2
s 5
* 196 166
s 197
= 195 198
imp 199 10
all 200
imp 201 10
v n17
* 2 198
+ 204 193
= 203 205
imp 206 10
all 207
imp 208 10
imp 209 10
imp 202 210
imp 211 10
* 109 14
+ 6 213
s 214
+ 215 2
* 196 182
s 217
= 216 218
imp 219 10
all 220
imp 221 10
* 2 218
+ 223 214
= 159 224
imp 225 10
all 226
imp 227 10
imp 228 10
imp 222 229
imp 230 10
imp 231 10
imp 212 232
imp 233 10
imp 234 10
all 235
imp 236 10
imp 191 237
imp 175 238
imp 158 239
all 240
all 241
all 242
= 119 82
= 14 33
imp 244 245
= 84 26
imp 247 10
all 248
imp 249 10
= 3 26
imp 251 10
all 252
imp 253 10
* 26 2
+ 255 0
= 256 40
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
imp 250 263
imp 264 10
imp 246 265
imp 266 10
= 14 26
imp 244 268
= 256 33
imp 270 10
all 271
imp 272 10
imp 273 10
imp 254 274
imp 275 10
imp 250 276
imp 277 10
imp 269 278
imp 279 10
= 6 4
imp 244 281
+ 255 14
= 283 119
imp 284 10
all 285
imp 286 10
imp 287 10
imp 30 288
imp 289 10
imp 250 290
imp 291 10
imp 282 292
imp 293 10
= 2 0
imp 244 295
= 32 26
imp 297 10
all 298
imp 299 10
+ 255 6
= 301 4
imp 302 10
all 303
imp 304 10
imp 305 10
imp 300 306
imp 307 10
imp 250 308
imp 309 10
imp 296 310
imp 311 10
= 6 2
imp 312 313
imp 294 314
imp 280 315
imp 267 316
imp 243 317
imp 154 318
imp 138 319
imp 118 320
imp 101 321
all 322
all 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
all 332
all 333
all 334
imp 335 10
imp 81 336
imp 337 10"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
= 70 5
imp 722 89
all 723
imp 724 89
imp 197 113
imp 725 726
all 727
all 728
= 8 0
imp 730 89
all 731
imp 732 89
imp 733 196
all 734
= 243 18
imp 736 89
all 737
imp 738 89
= 243 5
imp 740 89
all 741
imp 742 89
imp 739 743
imp 247 744
all 745
all 746
all 747
imp 739 247
imp 743 749
all 750
all 751
all 752
+ 17 153
+ 0 243
= 754 755
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
imp 762 725
all 763
all 764
+ 17 132
* 369 5
+ 766 767
+ 17 117
* 369 1
+ 769 770
= 768 771
imp 772 89
all 773
imp 774 89
imp 775 89
all 776
imp 777 89
+ 132 767
+ 117 770
= 779 780
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 778 787
all 788
all 789
all 790
all 791
* 132 5
+ 117 793
* 132 1
+ 17 795
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
+ 17 793
+ 117 795
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 803 812
all 813
all 814
all 815
imp 787 778
all 817
all 818
all 819
all 820
imp 725 762
all 822
all 823
+ 117 17
+ 825 795
= 794 826
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 743
imp 743 833
imp 835 89
imp 834 836
imp 837 89
all 838
all 839
all 840
+ 769 1
= 842 5
imp 843 89
all 844
imp 845 89
imp 191 846
imp 803 847
all 848
all 849
all 850
+ 5 117
= 174 852
imp 853 89
all 854
imp 855 89
imp 856 113
imp 803 857
all 858
all 859
all 860
= 174 117
imp 862 89
all 863
imp 864 89
imp 428 109
imp 865 866
imp 803 867
all 868
all 869
all 870
+ 117 767
+ 17 770
= 872 873
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
= 779 873
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 880 887
imp 787 888
all 889
all 890
all 891
all 892
+ 69 1
= 894 117
imp 895 89
imp 428 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 234 904
all 905
all 906
= 17 0
= 5 0
imp 908 909
= 7 132
imp 911 89
all 912
imp 913 89
+ 353 1
= 915 132
imp 916 89
imp 914 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 498 922
imp 923 89
imp 910 924
imp 925 89
imp 898 926
all 927
all 928
all 929
all 930
imp 909 196
imp 230 901
imp 933 89
imp 932 934
imp 935 89
imp 936 89
all 937
imp 938 89
all 939
all 940
= 670 369
imp 942 89
all 943
imp 944 89
* 132 117
+ 946 17
= 947 369
imp 948 89
imp 945 949
imp 950 89
= 7 369
imp 952 89
all 953
imp 954 89
+ 793 1
= 956 369
imp 957 89
imp 955 958
imp 959 89
= 117 5
= 17 1
imp 962 89
imp 961 963
imp 964 89
imp 960 965
imp 951 966
all 967
all 968
all 969
all 970
all 971
all 972
= 1 117
imp 908 974
+ 243 5
= 976 132
imp 977 89
all 978
imp 979 89
imp 980 89
imp 428 981
imp 982 89
imp 498 983
imp 984 89
imp 975 985
imp 986 89
imp 987 898
imp 926 988
imp 498 989
all 990
all 991
all 992
all 993
imp 987 895
imp 926 995
all 996
all 997
all 998
all 999
= 1 17
imp 909 1001
+ 70 5
= 1003 117
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 384 1008
imp 1009 89
imp 230 1010
imp 1011 89
imp 1002 1012
imp 1013 89
+ 132 243
= 754 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1014 1022
all 1023
all 1024
all 1025
+ 17 243
= 754 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
all 1034
all 1035
* 0 5
+ 117 1037
+ 17 48
= 1038 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 109
imp 109 1046
imp 1048 89
imp 1047 1049
imp 1050 89
all 1051
all 1052
= 132 0
= 5 117
imp 1054 1055
= 221 369
imp 1057 89
all 1058
imp 1059 89
+ 770 17
= 1061 132
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 516 1066
imp 1067 89
imp 1060 1068
imp 1069 89
imp 1056 1070
imp 1071 89
imp 1054 1001
+ 770 5
= 1074 117
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 955 1079
imp 1080 89
imp 1060 1081
imp 1082 89
imp 1073 1083
imp 1084 89
* 517 5
+ 369 1086
* 517 1
+ 132 1088
= 1087 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 109
imp 109 1096
imp 1098 89
imp 1097 1099
imp 1100 89
imp 1085 1101
imp 1072 1102
all 1103
all 1104
all 1105
all 1106
all 1107
+ 138 767
+ 825 770
= 1109 1110
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 787 1117
all 1118
all 1119
all 1120
all 1121
+ 117 1086
+ 17 1088
= 1123 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
+ 369 117
+ 1132 1086
+ 138 1088
= 1133 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1131 1141
imp 1096 1142
all 1143
all 1144
all 1145
all 1146
all 1147
+ 151 767
+ 353 770
= 1149 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 787 1157
all 1158
all 1159
all 1160
all 1161
* 17 132
+ 1163 767
* 17 117
+ 1165 770
= 1164 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 787 1173
all 1174
all 1175
all 1176
all 1177
* 369 117
+ 1179 1086
+ 151 1088
= 1180 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1131 1188
imp 1096 1189
all 1190
all 1191
all 1192
all 1193
all 1194
v n9
* 51 1196
s 1197
= 221 1198
imp 1199 89
all 1200
imp 1201 89
v n10
* 1 1198
+ 1204 0
= 1203 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1202 1210
imp 1211 89
* 51 524
s 1213
= 221 1214
imp 1215 89
all 1216
imp 1217 89
* 1 1214
+ 1219 0
= 695 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1218 1225
imp 1226 89
s 517
* 1228 1196
s 1229
= 174 1230
imp 1231 89
all 1232
imp 1233 89
* 1 1230
+ 1235 17
= 1203 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1234 1241
imp 1242 89
* 1228 524
s 1244
= 7 1245
imp 1246 89
all 1247
imp 1248 89
* 1 1245
+ 1250 5
= 695 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1249 1256
imp 1257 89
= 670 1196
imp 1259 89
all 1260
imp 1261 89
v n12
* 288 1263
s 1264
= 174 1265
imp 1266 89
all 1267
imp 1268 89
v n13
* 1 1265
+ 1271 17
= 1270 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1269 1277
imp 1278 89
* 288 1203
s 1280
= 7 1281
imp 1282 89
all 1283
imp 1284 89
v n11
* 1 1281
+ 1287 5
= 1286 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1285 1293
imp 1294 89
* 1196 117
+ 5 1296
s 1297
+ 1298 1
s 566
* 1300 1270
s 1301
= 1299 1302
imp 1303 89
all 1304
imp 1305 89
v n14
* 1 1302
+ 1308 1297
= 1307 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1306 1314
imp 1315 89
* 695 17
+ 5 1317
s 1318
+ 1319 1
* 1300 1286
s 1321
= 1320 1322
imp 1323 89
all 1324
imp 1325 89
* 1 1322
+ 1327 1318
= 1263 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1326 1333
imp 1334 89
imp 1335 89
imp 1316 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1295 1341
imp 1279 1342
imp 1262 1343
all 1344
all 1345
all 1346
+ 517 793
+ 369 795
= 1348 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 803
imp 1347 1357
imp 1258 1358
imp 1243 1359
imp 1227 1360
imp 1212 1361
all 1362
all 1363
all 1364
all 1365
all 1366
all 1367
all 1368
all 1369
all 1370
all 1371
* 51 1263
s 1373
= 221 1374
imp 1375 89
all 1376
imp 1377 89
* 1 1374
+ 1379 0
= 1270 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
* 51 1203
s 1388
= 221 1389
imp 1390 89
all 1391
imp 1392 89
* 1 1389
+ 1394 0
= 1286 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1393 1400
imp 1401 89
+ 568 1
s 1196
* 1404 1263
s 1405
= 1403 1406
imp 1407 89
all 1408
imp 1409 89
* 1 1406
+ 1411 369
= 1270 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1410 1417
imp 1418 89
* 1404 1203
s 1420
= 567 1421
imp 1422 89
all 1423
imp 1424 89
* 1 1421
+ 1426 132
= 1286 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1425 1432
imp 1433 89
= 670 1263
imp 1435 89
all 1436
imp 1437 89
v n15
* 288 1439
s 1440
= 174 1441
imp 1442 89
all 1443
imp 1444 89
v n16
* 1 1441
+ 1447 17
= 1446 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1445 1453
imp 1454 89
* 288 1270
s 1456
= 7 1457
imp 1458 89
all 1459
imp 1460 89
* 1 1457
+ 1462 5
= 1307 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1461 1468
imp 1469 89
* 1263 117
+ 5 1471
s 1472
+ 1473 1
* 1300 1446
s 1475
= 1474 1476
imp 1477 89
all 1478
imp 1479 89
v n17
* 1 1476
+ 1482 1472
= 1481 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1480 1488
imp 1489 89
* 1286 17
+ 5 1491
s 1492
+ 1493 1
* 1300 1307
s 1495
= 1494 1496
imp 1497 89
all 1498
imp 1499 89
* 1 1496
+ 1501 1492
= 1439 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1500 1507
imp 1508 89
imp 1509 89
imp 1490 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1470 1515
imp 1455 1516
imp 1438 1517
all 1518
all 1519
all 1520
= 369 0
= 17 524
imp 1522 1523
= 221 517
imp 1525 89
all 1526
imp 1527 89
= 670 517
imp 1529 89
all 1530
imp 1531 89
+ 1088 117
= 1533 695
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1532 1538
imp 1539 89
imp 1528 1540
imp 1541 89
imp 1524 1542
imp 1543 89
= 17 517
imp 1522 1545
= 1533 524
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1532 1551
imp 1552 89
imp 1528 1553
imp 1554 89
imp 1546 1555
imp 1556 89
= 5 132
imp 1522 1558
+ 1088 17
= 1560 369
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 688 1565
imp 1566 89
imp 1528 1567
imp 1568 89
imp 1559 1569
imp 1570 89
imp 1522 974
= 7 517
imp 1573 89
all 1574
imp 1575 89
+ 1088 5
= 1577 132
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1576 1582
imp 1583 89
imp 1528 1584
imp 1585 89
imp 1572 1586
imp 1587 89
imp 1588 109
imp 1571 1589
imp 1557 1590
imp 1544 1591
imp 1521 1592
imp 1434 1593
imp 1419 1594
imp 1402 1595
imp 1387 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
all 1608
all 1609
hyp
mp 721 1611 1611
mp 1610 1612 1611
intro 1613
intro 1614
* 524 5
+ 517 1616
* 524 1
+ 369 1618
= 1617 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 109
imp 109 1626
imp 1628 89
imp 1627 1629
= 517 0
= 17 369
imp 1631 1632
= 221 524
imp 1634 89
all 1635
imp 1636 89
= 670 524
imp 1638 89
all 1639
imp 1640 89
+ 1618 117
= 1642 517
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1641 1647
imp 1648 89
imp 1637 1649
imp 1650 89
imp 1633 1651
imp 1652 89
= 1 132
imp 1631 1654
= 7 524
imp 1656 89
all 1657
imp 1658 89
+ 1618 5
= 1660 369
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1659 1665
imp 1666 89
imp 1637 1667
imp 1668 89
imp 1655 1669
imp 1670 89
* 695 5
+ 524 1672
* 695 1
+ 517 1674
= 1673 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 962
imp 962 1682
imp 1684 89
imp 1683 1685
imp 1686 89
imp 1671 1687
imp 1653 1688
= 524 0
= 5 517
imp 1690 1691
= 221 695
imp 1693 89
all 1694
imp 1695 89
= 174 695
imp 1697 89
all 1698
imp 1699 89
+ 1674 17
= 1701 524
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1700 1706
imp 1707 89
imp 1696 1708
imp 1709 89
imp 1692 1710
imp 1711 89
= 1 369
imp 1690 1713
= 7 695
imp 1715 89
all 1716
imp 1717 89
+ 1674 5
= 1719 517
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1718 1724
imp 1725 89
imp 1696 1726
imp 1727 89
imp 1714 1728
imp 1729 89
* 1196 5
+ 695 1731
* 1196 1
+ 524 1733
= 1732 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 109
imp 109 1741
imp 1743 89
imp 1742 1744
imp 1745 89
imp 1730 1746
imp 1712 1747
all 1748
= 695 0
= 5 524
imp 1750 1751
= 221 1196
imp 1753 89
all 1754
imp 1755 89
= 174 1196
imp 1757 89
all 1758
imp 1759 89
+ 1733 17
= 1761 695
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1760 1766
imp 1767 89
imp 1756 1768
imp 1769 89
imp 1752 1770
imp 1771 89
imp 1750 1001
= 7 1196
imp 1774 89
all 1775
imp 1776 89
+ 1733 5
= 1778 117
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1777 1783
imp 1784 89
imp 1756 1785
imp 1786 89
imp 1773 1787
imp 1788 89
* 1203 5
+ 1196 1790
* 1203 1
+ 132 1792
= 1791 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 109
imp 109 1800
imp 1802 89
imp 1801 1803
imp 1804 89
imp 1789 1805
imp 1772 1806
all 1807
all 1808
= 1196 0
imp 1810 1055
= 221 1203
imp 1812 89
all 1813
imp 1814 89
= 174 1203
imp 1816 89
all 1817
imp 1818 89
+ 1792 17
= 1820 132
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1819 1825
imp 1826 89
imp 1815 1827
imp 1828 89
imp 1811 1829
imp 1830 89
imp 1810 1001
= 7 1203
imp 1833 89
all 1834
imp 1835 89
+ 1792 5
= 1837 117
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1836 1842
imp 1843 89
imp 1815 1844
imp 1845 89
imp 1832 1846
imp 1847 89
* 1286 5
+ 369 1849
* 1286 1
+ 132 1851
= 1850 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 109
imp 109 1859
imp 1861 89
imp 1860 1862
imp 1863 89
imp 1848 1864
imp 1831 1865
all 1866
all 1867
all 1868
spec 1107 369 1611
spec 1869 132 1870
spec 1809 117 1871
spec 1749 5 1872
spec 1689 1 1873
mp 1571 1874 1611
mp 1588 1875 1611
mp 1627 1611 1611
intro 1877
intro 1878
mp 1630 1876 1879
intro 1880
dne 1881
+ 1196 1616
+ 695 1618
= 1883 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
* 51 1270
s 1892
= 221 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 0
= 1307 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
* 51 1286
s 1907
= 221 1908
imp 1909 89
all 1910
imp 1911 89
* 1 1908
+ 1913 0
= 1263 1914
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 1912 1919
imp 1920 89
+ 1228 1
s 1203
* 1923 1270
s 1924
= 1922 1925
imp 1926 89
all 1927
imp 1928 89
* 1 1925
+ 1930 517
= 1307 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1929 1936
imp 1937 89
* 1923 1286
s 1939
= 7 1940
imp 1941 89
all 1942
imp 1943 89
* 1 1940
+ 1945 5
= 1263 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
= 670 1270
imp 1954 89
all 1955
imp 1956 89
* 288 1446
s 1958
= 174 1959
imp 1960 89
all 1961
imp 1962 89
* 1 1959
+ 1964 17
= 1481 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1963 1970
imp 1971 89
* 288 1307
s 1973
= 7 1974
imp 1975 89
all 1976
imp 1977 89
* 1 1974
+ 1979 5
= 1439 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1978 1985
imp 1986 89
* 1270 117
+ 5 1988
s 1989
+ 1990 1
* 1300 1481
s 1992
= 1991 1993
imp 1994 89
all 1995
imp 1996 89
v n18
* 1 1993
+ 1999 1989
= 1998 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1997 2005
imp 2006 89
* 1263 17
+ 5 2008
s 2009
+ 2010 1
* 1300 1439
s 2012
= 2011 2013
imp 2014 89
all 2015
imp 2016 89
* 1 2013
+ 2018 2009
= 1446 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2017 2024
imp 2025 89
imp 2026 89
imp 2007 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 1987 2032
imp 1972 2033
imp 1957 2034
all 2035
all 2036
all 2037
+ 1203 1672
+ 1196 1674
= 2039 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
+ 17 1674
= 1673 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2047 2055
imp 2038 2056
imp 1953 2057
imp 1938 2058
imp 1921 2059
imp 1906 2060
* 51 1307
s 2062
= 221 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 0
= 1439 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
s 1286
* 2077 1307
s 2078
= 174 2079
imp 2080 89
all 2081
imp 2082 89
* 1 2079
+ 2084 17
= 1439 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2083 2090
imp 2091 89
* 2077 1263
s 2093
= 7 2094
imp 2095 89
all 2096
imp 2097 89
* 1 2094
+ 2099 5
= 1270 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2098 2105
imp 2106 89
= 670 1307
imp 2108 89
all 2109
imp 2110 89
* 288 1481
s 2112
= 174 2113
imp 2114 89
all 2115
imp 2116 89
* 1 2113
+ 2118 17
= 1998 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 2117 2124
imp 2125 89
= 7 1441
imp 2127 89
all 2128
imp 2129 89
+ 1447 5
= 1446 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2130 2136
imp 2137 89
* 1307 117
+ 5 2139
s 2140
+ 2141 1
* 1300 1998
s 2143
= 2142 2144
imp 2145 89
all 2146
imp 2147 89
v n19
* 1 2144
+ 2150 2140
= 2149 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2148 2156
imp 2157 89
* 1270 17
+ 5 2159
s 2160
+ 2161 1
= 2162 1476
imp 2163 89
all 2164
imp 2165 89
+ 1482 2160
= 1481 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2173 89
imp 2174 89
imp 2158 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2138 2180
imp 2126 2181
imp 2111 2182
all 2183
all 2184
all 2185
+ 1286 1731
+ 1203 1733
= 2187 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
+ 117 1731
+ 17 1733
= 2196 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2195 2204
imp 2186 2205
imp 2107 2206
imp 2092 2207
imp 1387 2208
imp 2076 2209
all 2210
* 51 1439
s 2212
= 221 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 0
= 1446 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
s 1263
* 2227 1439
s 2228
= 174 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 17
= 1446 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
* 2227 1270
s 2243
= 7 2244
imp 2245 89
all 2246
imp 2247 89
* 1 2244
+ 2249 5
= 1307 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
= 670 1439
imp 2258 89
all 2259
imp 2260 89
* 288 1998
s 2262
= 174 2263
imp 2264 89
all 2265
imp 2266 89
* 1 2263
+ 2268 17
= 2149 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2267 2274
imp 2275 89
= 7 1959
imp 2277 89
all 2278
imp 2279 89
+ 1964 5
= 1481 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2280 2286
imp 2287 89
* 1439 117
+ 5 2289
s 2290
+ 2291 1
* 1300 2149
s 2293
= 2292 2294
imp 2295 89
all 2296
imp 2297 89
v n20
* 1 2294
+ 2300 2290
= 2299 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2298 2306
imp 2307 89
* 1307 17
+ 5 2309
s 2310
+ 2311 1
= 2312 1993
imp 2313 89
all 2314
imp 2315 89
+ 1999 2310
= 1998 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2316 2322
imp 2323 89
imp 2324 89
imp 2308 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2288 2330
imp 2276 2331
imp 2261 2332
all 2333
all 2334
all 2335
+ 1263 793
+ 1286 795
= 2337 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 803
imp 2336 2346
imp 2257 2347
imp 2242 2348
imp 1906 2349
imp 2226 2350
all 2351
all 2352
* 51 1446
s 2354
= 221 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 0
= 1481 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
s 1270
* 2369 1446
s 2370
= 174 2371
imp 2372 89
all 2373
imp 2374 89
* 1 2371
+ 2376 17
= 1481 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2375 2382
imp 2383 89
* 2369 1307
s 2385
= 7 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 5
= 1439 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
= 670 1446
imp 2400 89
all 2401
imp 2402 89
* 288 2149
s 2404
= 174 2405
imp 2406 89
all 2407
imp 2408 89
* 1 2405
+ 2410 17
= 2299 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2409 2416
imp 2417 89
= 7 2113
imp 2419 89
all 2420
imp 2421 89
+ 2118 5
= 1998 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
* 1446 117
+ 5 2431
s 2432
+ 2433 1
* 1300 2299
s 2435
= 2434 2436
imp 2437 89
all 2438
imp 2439 89
v n21
* 1 2436
+ 2442 2432
= 2441 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2440 2448
imp 2449 89
= 1320 2144
imp 2451 89
all 2452
imp 2453 89
+ 2150 1318
= 2149 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2454 2460
imp 2461 89
imp 2462 89
imp 2450 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2430 2468
imp 2418 2469
imp 2403 2470
all 2471
all 2472
all 2473
+ 1270 793
= 2475 1349
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 803
imp 2474 2483
imp 2399 2484
imp 2384 2485
imp 2076 2486
imp 2368 2487
all 2488
all 2489
all 2490
* 51 1481
s 2492
= 221 2493
imp 2494 89
all 2495
imp 2496 89
* 1 2493
+ 2498 0
= 1998 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2497 2504
imp 2505 89
s 1307
* 2507 1481
s 2508
= 174 2509
imp 2510 89
all 2511
imp 2512 89
* 1 2509
+ 2514 17
= 1998 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2513 2520
imp 2521 89
* 2507 1439
s 2523
= 7 2524
imp 2525 89
all 2526
imp 2527 89
* 1 2524
+ 2529 5
= 1446 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2528 2535
imp 2536 89
= 670 1481
imp 2538 89
all 2539
imp 2540 89
* 288 2299
s 2542
= 174 2543
imp 2544 89
all 2545
imp 2546 89
* 1 2543
+ 2548 17
= 2441 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2547 2554
imp 2555 89
= 7 2263
imp 2557 89
all 2558
imp 2559 89
+ 2268 5
= 2149 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2560 2566
imp 2567 89
* 1300 2441
s 2569
= 1299 2570
imp 2571 89
all 2572
imp 2573 89
v n22
* 1 2570
+ 2576 1297
= 2575 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2574 2582
imp 2583 89
= 1320 2294
imp 2585 89
all 2586
imp 2587 89
+ 2300 1318
= 2299 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 2584 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2568 2602
imp 2556 2603
imp 2541 2604
all 2605
all 2606
all 2607
imp 2608 1357
imp 2537 2609
imp 2522 2610
imp 2226 2611
imp 2506 2612
all 2613
all 2614
all 2615
all 2616
* 51 1998
s 2618
= 221 2619
imp 2620 89
all 2621
imp 2622 89
* 1 2619
+ 2624 0
= 2149 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2623 2630
imp 2631 89
* 1228 1998
s 2633
= 174 2634
imp 2635 89
all 2636
imp 2637 89
* 1 2634
+ 2639 17
= 2149 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2638 2645
imp 2646 89
* 1228 1446
s 2648
= 7 2649
imp 2650 89
all 2651
imp 2652 89
* 1 2649
+ 2654 5
= 1481 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2653 2660
imp 2661 89
* 288 2441
s 2663
= 174 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 17
= 2575 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
= 7 2405
imp 2678 89
all 2679
imp 2680 89
+ 2410 5
= 2299 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2681 2687
imp 2688 89
* 1300 2575
s 2690
= 1299 2691
imp 2692 89
all 2693
imp 2694 89
v n23
* 1 2691
+ 2697 1297
= 2696 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2695 2703
imp 2704 89
= 1320 2436
imp 2706 89
all 2707
imp 2708 89
+ 2442 1318
= 2441 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2709 2715
imp 2716 89
imp 2717 89
imp 2705 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2689 2723
imp 2677 2724
imp 1262 2725
all 2726
all 2727
all 2728
imp 2729 1357
imp 2662 2730
imp 2647 2731
imp 2368 2732
imp 2632 2733
all 2734
all 2735
all 2736
all 2737
all 2738
* 51 2149
s 2740
= 221 2741
imp 2742 89
all 2743
imp 2744 89
* 1 2741
+ 2746 0
= 2299 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2745 2752
imp 2753 89
= 1998 1220
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 1218 2759
imp 2760 89
* 1228 2149
s 2762
= 174 2763
imp 2764 89
all 2765
imp 2766 89
* 1 2763
+ 2768 17
= 2299 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2767 2774
imp 2775 89
= 1998 1251
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 1249 2781
imp 2782 89
* 288 2575
s 2784
= 174 2785
imp 2786 89
all 2787
imp 2788 89
* 1 2785
+ 2790 17
= 2696 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2789 2796
imp 2797 89
= 2441 1288
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 1285 2803
imp 2804 89
* 1300 2696
s 2806
= 1299 2807
imp 2808 89
all 2809
imp 2810 89
v n24
* 1 2807
+ 2813 1297
= 2812 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2811 2819
imp 2820 89
= 2575 1328
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 1326 2826
imp 2827 89
imp 2828 89
imp 2821 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2805 2834
imp 2798 2835
imp 1262 2836
all 2837
all 2838
all 2839
imp 2840 1357
imp 2783 2841
imp 2776 2842
imp 2761 2843
imp 2754 2844
all 2845
all 2846
all 2847
all 2848
all 2849
all 2850
* 51 2299
s 2852
= 221 2853
imp 2854 89
all 2855
imp 2856 89
* 1 2853
+ 2858 0
= 2441 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2857 2864
imp 2865 89
* 1228 2299
s 2867
= 174 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 17
= 2441 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
* 288 2696
s 2882
= 174 2883
imp 2884 89
all 2885
imp 2886 89
* 1 2883
+ 2888 17
= 2812 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2887 2894
imp 2895 89
* 1300 2812
s 2897
= 1299 2898
imp 2899 89
all 2900
imp 2901 89
v n25
* 1 2898
+ 2904 1297
= 2903 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2902 2910
imp 2911 89
imp 2912 1336
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 1295 2917
imp 2896 2918
imp 1262 2919
all 2920
all 2921
all 2922
imp 2923 1357
imp 1258 2924
imp 2881 2925
imp 1227 2926
imp 2866 2927
all 2928
all 2929
all 2930
all 2931
all 2932
all 2933
all 2934
= 2575 1205
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 1202 2940
imp 2941 89
= 2575 1236
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 1234 2947
imp 2948 89
= 2903 1272
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 1269 2954
imp 2955 89
v n26
= 2957 1309
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 1306 2962
imp 2963 89
imp 2964 1336
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 1295 2969
imp 2956 2970
imp 1262 2971
all 2972
all 2973
all 2974
imp 2975 1357
imp 1258 2976
imp 2949 2977
imp 1227 2978
imp 2942 2979
all 2980
all 2981
all 2982
all 2983
all 2984
all 2985
all 2986
all 2987
spec 1371 1263 1611
spec 2988 1286 2989
spec 2935 1203 2990
spec 2851 1196 2991
spec 2739 695 2992
spec 2617 524 2993
spec 2491 517 2994
spec 2353 369 2995
spec 2211 132 2996
spec 2061 117 2997
mp 1387 2998 1611
mp 1402 2999 1611
mp 1419 3000 1611
mp 1434 3001 1611
mp 1521 3002 1611
= 17 17
imp 1891 3004
imp 3004 1891
imp 3006 89
imp 3005 3007
= 117 695
imp 1631 3009
= 567 524
imp 3011 89
all 3012
imp 3013 89
+ 1618 132
= 3015 1196
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3014 3020
imp 3021 89
imp 1637 3022
imp 3023 89
imp 3010 3024
imp 3025 89
= 1 524
imp 1631 3027
= 1660 695
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 1659 3033
imp 3034 89
imp 1637 3035
imp 3036 89
imp 3028 3037
imp 3038 89
= 117 1
imp 2047 3040
imp 3040 2047
imp 3042 89
imp 3041 3043
imp 3044 89
imp 3039 3045
imp 3026 3046
= 5 1196
imp 1690 3048
= 1701 1203
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 1700 3054
imp 3055 89
imp 1696 3056
imp 3057 89
imp 3049 3058
imp 3059 89
= 1 695
imp 1690 3061
= 1719 1196
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 1718 3067
imp 3068 89
imp 1696 3069
imp 3070 89
imp 3062 3071
imp 3072 89
imp 2195 109
imp 109 2195
imp 3075 89
imp 3074 3076
imp 3077 89
imp 3073 3078
imp 3060 3079
all 3080
= 5 1203
imp 1750 3082
= 1761 1286
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 1760 3088
imp 3089 89
imp 1756 3090
imp 3091 89
imp 3083 3092
imp 3093 89
+ 1263 1790
= 3095 1793
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 109
imp 109 3102
imp 3104 89
imp 3103 3105
imp 3106 89
imp 1789 3107
imp 3094 3108
all 3109
all 3110
spec 1869 524 1870
spec 3111 517 3112
spec 3081 17 3113
spec 3047 17 3114
mp 1544 3115 1611
mp 1557 3116 1611
mp 3006 1611 1611
intro 3118
intro 3119
mp 3008 3117 3120
intro 3121
dne 3122
refl 17
law 3124
mp 3004 3123 3125
mp 1891 3003 3126
mp 1626 1882 3127
intro 3128
intro 3129
intro 3130
intro 3131
intro 3132
intro 3133
intro 3134
intro 3135
intro 3136
gen 3137
gen 3138
gen 3139
gen 3140
gen 3141
gen 3142
gen 3143
gen 3144
gen 3145
gen 3146
gen 3147
gen 3148
gen 3149
mp 1610 1615 3150
intro 3151
= 8 524
imp 3153 89
all 3154
imp 3155 89
+ 117 1616
+ 17 1618
= 3157 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 1295 3165
imp 1279 3166
all 3167
all 3168
imp 3156 3169
all 3170
s 524
* 3172 1203
s 3173
= 670 3174
imp 3175 89
all 3176
imp 3177 89
* 1 3174
+ 3179 117
= 1286 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3178 3185
imp 3186 89
* 3172 695
s 3188
= 7 3189
imp 3190 89
all 3191
imp 3192 89
* 1 3189
+ 3194 5
= 1196 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3193 3200
imp 3201 89
imp 3202 887
imp 3187 3203
s 695
* 3205 1286
s 3206
= 174 3207
imp 3208 89
all 3209
imp 3210 89
* 1 3207
+ 3212 17
= 1263 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3211 3218
imp 3219 89
* 3205 1196
s 3221
= 7 3222
imp 3223 89
all 3224
imp 3225 89
* 1 3222
+ 3227 5
= 1203 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3226 3233
imp 3234 89
imp 3235 1131
imp 3220 3236
all 3237
+ 517 1
= 3239 517
imp 3240 89
all 3241
imp 3242 89
spec 3170 369 1611
spec 97 369 1611
mp 3243 3244 3245
spec 3238 5 3246
spec 3204 1 3247
mp 1243 3248 1611
mp 1258 3249 1611
intro 3250
s 288
* 3252 1263
s 3253
= 174 3254
imp 3255 89
all 3256
imp 3257 89
* 1 3254
+ 3259 17
= 1270 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3258 3265
imp 3266 89
* 3252 1203
s 3268
= 7 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 5
= 1286 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 3165
imp 3267 3283
all 3284
all 3285
imp 1659 3286
imp 3170 3287
all 3288
= 2 517
imp 3290 89
all 3291
imp 3292 89
= 174 1908
imp 3294 89
all 3295
imp 3296 89
+ 1913 17
= 1263 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3297 3303
imp 3304 89
= 7 1198
imp 3306 89
all 3307
imp 3308 89
+ 1204 5
= 1203 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3309 3315
imp 3316 89
imp 3317 1131
imp 3305 3318
all 3319
all 3320
imp 3293 3321
ind 3170
+ 132 1616
= 3324 3158
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
= 7 1389
imp 3332 89
all 3333
imp 3334 89
+ 1394 5
= 1286 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3335 3341
imp 3342 89
= 0 1
imp 3343 3344
imp 1402 3345
= 7 1908
imp 3347 89
all 3348
imp 3349 89
+ 1913 5
= 1263 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3350 3356
imp 3357 89
imp 3358 109
imp 3305 3359
all 3360
= 7 1265
imp 3362 89
all 3363
imp 3364 89
+ 1271 5
= 1270 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 3373 109
imp 1279 3374
all 3375
all 3376
= 1307 467
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 465 3382
imp 3383 89
= 1307 622
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 621 3389
imp 3390 89
imp 3391 109
imp 3384 3392
all 3393
all 3394
all 3395
spec 635 1196 1611
spec 3396 695 3397
spec 3377 0 3398
spec 3361 0 3399
spec 3346 1 3400
mp 1212 3401 1611
mp 3317 3402 1611
+ 17 1616
+ 0 1618
= 3404 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
= 7 1374
imp 3413 89
all 3414
imp 3415 89
+ 1379 5
= 1270 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
imp 3424 3344
imp 1387 3425
= 174 1893
imp 3427 89
all 3428
imp 3429 89
+ 1898 17
= 1307 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3430 3436
imp 3437 89
= 7 1893
imp 3439 89
all 3440
imp 3441 89
+ 1898 5
= 1307 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3442 3448
imp 3449 89
imp 3450 109
imp 3438 3451
all 3452
= 174 1974
imp 3454 89
all 3455
imp 3456 89
+ 1979 17
= 1439 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3457 3463
imp 3464 89
imp 1987 109
imp 3465 3466
all 3467
all 3468
= 1446 467
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 465 3474
imp 3475 89
= 1446 622
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 621 3481
imp 3482 89
imp 3483 109
imp 3476 3484
all 3485
all 3486
all 3487
spec 635 1286 1611
spec 3488 1203 3489
spec 3469 0 3490
spec 3453 0 3491
spec 3426 5 3492
mp 1921 3493 1611
mp 3305 3494 1611
= 3404 3158
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
spec 1035 132 1611
spec 3502 0 3503
subst 3412 0 5 3495 3504
subst 3331 0 1 3403 3505
intro 3506
intro 3507
gen 3508
gen 3509
intro 3510
mp 3322 3323 3511
* 566 1270
s 3513
= 7 3514
imp 3515 89
all 3516
imp 3517 89
* 1 3514
+ 3519 5
= 1307 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3518 3525
imp 3526 89
imp 3527 89
all 3528
* 173 1307
s 3530
= 7 3531
imp 3532 89
all 3533
imp 3534 89
* 1 3531
+ 3536 5
= 1439 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3535 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
= 1446 323
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 312 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
all 3557
spec 340 1263 1611
spec 3558 1286 3559
spec 3547 17 3560
+ 132 1672
+ 117 1674
= 3562 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
* 568 1263
s 3571
= 7 3572
imp 3573 89
all 3574
imp 3575 89
* 1 3572
+ 3577 5
= 1270 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 3576 3583
imp 3584 89
imp 3585 89
all 3586
* 173 1270
s 3588
= 7 3589
imp 3590 89
all 3591
imp 3592 89
* 1 3589
+ 3594 5
= 1307 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3593 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
= 1439 323
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 312 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
all 3615
spec 340 1286 1611
spec 3616 1203 3617
spec 3605 117 3618
+ 369 1731
+ 132 1733
= 3620 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
* 1286 117
+ 5 3629
s 3630
+ 3631 1
s 1228
* 3633 1439
s 3634
= 3632 3635
imp 3636 89
all 3637
imp 3638 89
* 1 3635
+ 3640 3630
= 1446 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3639 3646
imp 3647 89
* 1203 17
+ 5 3649
s 3650
+ 3651 1
* 3633 1270
s 3653
= 3652 3654
imp 3655 89
all 3656
imp 3657 89
* 1 3654
+ 3659 3650
= 1307 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3658 3665
imp 3666 89
imp 3667 89
imp 3648 3668
imp 3669 89
imp 3670 89
all 3671
* 568 1307
s 3673
= 174 3674
imp 3675 89
all 3676
imp 3677 89
* 1 3674
+ 3679 17
= 1439 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3678 3685
imp 3686 89
= 1403 1286
imp 3688 89
all 3689
imp 3690 89
= 1922 1263
imp 3692 89
all 3693
imp 3694 89
* 1228 1439
s 3696
= 670 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 117
= 1446 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
* 1228 1270
s 3711
= 7 3712
imp 3713 89
all 3714
imp 3715 89
* 1 3712
+ 3717 5
= 1307 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3716 3723
imp 3724 89
* 1263 132
+ 5 3726
s 3727
+ 3728 1
s 3172
* 3730 1446
s 3731
= 3729 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 3727
= 1481 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
* 3730 1307
s 3746
= 1494 3747
imp 3748 89
all 3749
imp 3750 89
* 1 3747
+ 3752 1492
= 1439 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3751 3758
imp 3759 89
imp 3760 89
imp 3745 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3725 3766
imp 3710 3767
imp 3695 3768
+ 3172 1
= 3770 1270
imp 3771 89
all 3772
imp 3773 89
* 3172 1446
s 3775
= 174 3776
imp 3777 89
all 3778
imp 3779 89
* 1 3776
+ 3781 17
= 1481 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 3780 3787
imp 3788 89
* 3172 1307
s 3790
= 7 3791
imp 3792 89
all 3793
imp 3794 89
* 1 3791
+ 3796 5
= 1439 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3795 3802
imp 3803 89
s 3205
* 3805 1481
s 3806
= 1991 3807
imp 3808 89
all 3809
imp 3810 89
* 1 3807
+ 3812 1989
= 1998 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3811 3818
imp 3819 89
* 3805 1439
s 3821
= 2011 3822
imp 3823 89
all 3824
imp 3825 89
* 1 3822
+ 3827 2009
= 1446 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 3826 3833
imp 3834 89
imp 3835 89
imp 3820 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3804 3841
imp 3789 3842
imp 3774 3843
all 3844
spec 2185 132 1611
spec 3845 5 3846
spec 3769 1 3847
mp 3691 3848 1611
mp 3687 3849 1611
mp 3585 3850 1611
+ 517 1790
+ 369 1792
= 3852 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
+ 524 1849
+ 17 1851
= 3861 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
+ 1 1731
= 567 3654
imp 3871 89
all 3872
imp 3873 89
+ 3659 132
= 1307 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3874 3880
imp 3881 89
+ 17 3629
s 3883
+ 3884 1
= 3885 3747
imp 3886 89
all 3887
imp 3888 89
+ 3752 3883
= 1439 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3889 3895
imp 3896 89
= 7 3747
imp 3898 89
all 3899
imp 3900 89
+ 3752 5
= 1439 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3901 3907
imp 3908 89
= 3650 1
imp 3909 3910
imp 3897 3911
= 174 3822
imp 3913 89
all 3914
imp 3915 89
+ 3827 17
= 1446 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3916 3922
imp 3923 89
= 7 3822
imp 3925 89
all 3926
imp 3927 89
+ 3827 5
= 1446 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3928 3934
imp 3935 89
imp 3936 109
imp 3924 3937
all 3938
imp 2288 109
imp 1972 3940
all 3941
all 3942
= 1998 467
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 465 3948
imp 3949 89
= 1998 622
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 621 3955
imp 3956 89
imp 3957 109
imp 3950 3958
all 3959
all 3960
all 3961
spec 635 1270 1611
spec 3962 1263 3963
spec 3943 568 3964
spec 3939 3870 3965
spec 3912 117 3966
mp 3667 3967 1611
mp 3882 3968 1611
+ 17 1849
+ 117 3726
+ 3971 1851
= 3970 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
+ 1 3649
= 1403 3635
imp 3981 89
all 3982
imp 3983 89
+ 3640 369
= 1446 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3984 3990
imp 3991 89
+ 17 3726
s 3993
+ 3994 1
= 3995 3732
imp 3996 89
all 3997
imp 3998 89
+ 3737 3993
= 1481 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3999 4005
imp 4006 89
= 7 3732
imp 4008 89
all 4009
imp 4010 89
+ 3737 5
= 1481 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4011 4017
imp 4018 89
= 3630 1
imp 4019 4020
imp 4007 4021
= 174 3807
imp 4023 89
all 4024
imp 4025 89
+ 3812 17
= 1998 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
imp 4026 4032
imp 4033 89
= 7 3807
imp 4035 89
all 4036
imp 4037 89
+ 3812 5
= 1998 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4038 4044
imp 4045 89
imp 4046 109
imp 4034 4047
all 4048
imp 2568 109
imp 2276 4050
all 4051
all 4052
= 2299 467
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 465 4058
imp 4059 89
= 2299 622
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 621 4065
imp 4066 89
imp 4067 109
imp 4060 4068
all 4069
all 4070
all 4071
spec 635 1439 1611
spec 4072 1307 4073
spec 4053 568 4074
spec 4049 3980 4075
spec 4022 132 4076
mp 3648 4077 1611
mp 3992 4078 1611
+ 3726 1790
+ 3629 1792
= 4080 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
+ 17 1790
+ 17 1792
= 4089 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
+ 117 1849
+ 117 1851
= 4098 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
* 1270 369
+ 4107 1849
= 4108 3862
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
+ 117 4107
+ 4116 1849
+ 825 1851
= 4117 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4115 4125
imp 4106 4126
* 1263 5
+ 132 4128
* 1263 1
+ 132 4130
= 4129 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
+ 117 4128
+ 17 4130
= 4139 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
+ 132 117
+ 4148 4128
+ 138 4130
= 4149 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4147 4157
imp 4138 4158
all 4159
* 1270 5
+ 369 4161
* 1270 1
+ 132 4163
= 4162 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
+ 117 4161
+ 17 4163
= 4172 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
+ 1132 4161
+ 138 4163
= 4181 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4180 4189
imp 4171 4190
all 4191
all 4192
* 1307 5
+ 369 4194
* 1307 1
+ 132 4196
= 4195 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
+ 117 4194
+ 17 4196
= 4205 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
+ 1132 4194
+ 138 4196
= 4214 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4213 4222
imp 4204 4223
all 4224
all 4225
all 4226
spec 1147 695 1611
spec 4227 1 4228
spec 4193 1 4229
spec 4160 3649 4230
spec 4127 1731 4231
= 3970 3862
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
spec 1035 695 1611
spec 4239 1 4240
mp 4097 4232 4241
+ 132 1790
+ 117 1792
= 4243 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
+ 1286 1792
= 3095 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
+ 1270 1849
+ 1263 1851
= 4260 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
= 1850 3862
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
+ 2008 1851
= 4108 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4275 4283
imp 4268 4284
+ 1307 4128
+ 1270 4130
= 4286 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
+ 2139 4128
+ 2159 4130
= 4295 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4147 4303
imp 4294 4304
all 4305
+ 1439 4161
= 4307 4164
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
+ 2289 4161
+ 151 4163
= 4315 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4180 4323
imp 4314 4324
all 4325
all 4326
+ 1179 4194
+ 151 4196
= 4328 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4213 4336
imp 4204 4337
all 4338
all 4339
all 4340
spec 1194 695 1611
spec 4341 1203 4342
spec 4327 1196 4343
spec 4306 17 4344
spec 4285 5 4345
mp 4259 4346 1611
= 174 3712
imp 4348 89
all 4349
imp 4350 89
+ 3717 17
= 1307 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4351 4357
imp 4358 89
= 567 3776
imp 4360 89
all 4361
imp 4362 89
+ 3781 132
= 1481 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
imp 3804 4275
imp 4371 4372
* 3205 1481
s 4374
= 174 4375
imp 4376 89
all 4377
imp 4378 89
* 1 4375
+ 4380 17
= 1998 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4379 4386
imp 4387 89
* 3205 1439
s 4389
= 7 4390
imp 4391 89
all 4392
imp 4393 89
* 1 4390
+ 4395 5
= 1446 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4394 4401
imp 4402 89
imp 4403 4147
imp 4388 4404
all 4405
= 3239 1263
imp 4407 89
all 4408
imp 4409 89
= 3239 1228
imp 4411 89
all 4412
imp 4413 89
+ 524 1
= 4415 3172
imp 4416 89
all 4417
imp 4418 89
= 3770 5
imp 4420 89
all 4421
imp 4422 89
= 4415 5
imp 4424 89
all 4425
imp 4426 89
imp 4423 4427
imp 4419 4428
+ 695 1
= 4430 17
imp 4431 89
all 4432
imp 4433 89
= 4430 5
imp 4435 89
all 4436
imp 4437 89
imp 113 4438
imp 4434 4439
all 4440
spec 130 369 1611
spec 4441 568 4442
spec 4429 1286 4443
spec 107 369 1611
mp 4414 4444 4445
mp 3695 4446 1611
mp 4410 1611 4447
spec 4406 17 4448
spec 4373 5 4449
mp 3710 4450 1611
mp 4359 4451 1611
mp 4251 4347 4452
mp 4088 4242 4453
subst 3979 3980 132 4079 4454
subst 3869 3870 117 3969 4455
intro 4456
mp 3667 1611 1611
intro 4458
intro 4459
mp 3669 1611 4460
intro 4461
dne 4462
mp 3667 4457 4463
intro 4464
mp 3648 1611 1611
intro 4466
intro 4467
mp 3669 1611 4468
intro 4469
dne 4470
mp 3648 4465 4471
intro 4472
mp 3670 4473 1611
mp 3860 1611 4474
intro 4475
gen 4476
mp 3672 3851 4477
intro 4478
dne 4479
mp 3628 1611 4480
intro 4481
gen 4482
mp 3587 3619 4483
intro 4484
dne 4485
mp 3570 1611 4486
intro 4487
gen 4488
mp 3529 3561 4489
intro 4490
dne 4491
intro 4492
intro 4493
gen 4494
gen 4495
intro 4496
intro 4497
gen 4498
mp 3289 3512 4499
mp 3171 3251 4500
intro 4501
intro 4502
intro 4503
intro 4504
intro 4505
intro 4506
gen 4507
gen 4508
gen 4509
gen 4510
gen 4511
gen 4512
gen 4513
gen 4514
gen 4515
gen 4516
mp 1372 3152 4517
intro 4518
+ 946 1086
= 4520 1181
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
+ 946 1088
= 1180 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
* 517 132
+ 4536 1616
* 369 132
+ 4538 1618
= 4537 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
+ 4538 1616
= 4547 3158
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
= 4537 3158
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4554 4561
imp 4546 4562
* 524 369
+ 4564 1672
= 4565 3563
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
+ 117 1672
= 4573 2048
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 4565 2048
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4580 4587
imp 4572 4588
all 4589
+ 132 1731
+ 117 1733
= 4591 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
= 4591 2197
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 2204 4606
imp 4599 4607
all 4608
all 4609
spec 892 132 1611
spec 4610 153 4611
spec 4590 69 4612
spec 4563 70 4613
* 517 17
+ 4615 1616
* 369 17
+ 4617 1618
= 4616 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 1626 4625
= 1673 3563
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
* 524 17
+ 4634 1672
+ 353 1674
= 4635 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4633 4643
all 4644
+ 151 1731
+ 353 1733
= 4646 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4599 4654
all 4655
all 4656
spec 1161 132 1611
spec 4657 117 4658
spec 4645 17 4659
spec 4626 5 4660
mp 1096 4661 1611
mp 4535 4614 4662
+ 117 1618
= 3324 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
+ 1163 1616
+ 1165 1618
= 4672 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4671 4680
+ 369 1672
= 4682 3563
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
* 17 369
+ 4690 1672
+ 1165 1674
= 4691 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4689 4699
all 4700
+ 1163 1731
+ 1165 1733
= 4702 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4599 4710
all 4711
all 4712
spec 1177 132 1611
spec 4713 5 4714
spec 4701 1 4715
spec 4681 17 4716
mp 1131 4717 1611
mp 4527 4663 4718
intro 4719
intro 4720
gen 4721
gen 4722
gen 4723
gen 4724
gen 4725
mp 1195 4519 4726
intro 4727
* 117 369
+ 4729 1086
* 117 132
+ 4731 1088
= 4730 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
* 132 517
+ 4740 1616
* 132 369
+ 4742 1618
= 4741 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
* 517 353
+ 4729 4751
= 4752 4732
imp 4753 89
all 4754
imp 4755 89
spec 4748 69 1611
* 369 69
+ 1163 4758
* 369 70
+ 1165 4760
= 4759 4761
spec 4754 70 1611
= 4752 1
* 17 779
+ 369 4615
* 117 4766
= 4767 1
* 17 780
+ 132 1086
* 117 4770
= 4771 1
* 1 4690
+ 4773 1165
* 517 153
+ 4731 4775
= 1 4776
= 4776 1
+ 1165 4773
+ 4731 1
+ 1 4731
= 4780 4781
spec 15 1165 1611
spec 4782 4773 4783
= 4776 4780
= 4775 1
* 1 17
* 369 4787
* 5 117
* 517 4789
= 4790 1
* 1 4617
* 517 117
* 5 4793
= 4794 59
* 1 517
= 1088 4796
spec 66 369 1611
spec 4797 17 4798
refl 4792
law 4800
subst 4795 4617 4690 4799 4801
* 1 369
* 4803 17
* 5 517
* 4805 1
* 5 1088
= 4806 4807
spec 86 1 1611
spec 85 369 4809
spec 4808 17 4810
* 770 17
* 1086 117
* 1 117
= 4813 4814
spec 4797 1 4798
refl 4812
law 4817
subst 4815 770 4803 4816 4818
= 1 4813
* 1086 1
* 517 59
= 4821 4822
* 1616 1
* 524 59
= 4824 4825
all 4826
spec 86 369 1611
spec 4827 1 4828
spec 4823 17 4829
subst 4820 4812 4788 4830 4818
subst 4791 4812 4804 4819 4831
subst 4791 4804 4792 4811 4832
subst 4791 4792 4773 4802 4833
= 4775 1088
= 243 4814
spec 66 17 1611
spec 4836 1 4837
refl 4760
law 4839
subst 4835 70 4787 4838 4840
subst 4786 4788 4773 4834 4841
refl 4761
law 4843
subst 4785 4760 4773 4842 4844
subst 4778 4779 4774 4784 4845
subst 4777 4761 4774 4846 4844
+ 4803 117
* 17 4848
+ 4805 132
* 117 4850
= 4851 1
* 17 4803
+ 4853 1165
* 117 4805
+ 4855 4731
= 4856 4781
= 4855 1
* 4787 369
* 4789 1
* 5 243
= 4860 4861
spec 85 17 4809
spec 4862 369 4863
* 70 369
* 153 517
= 4866 4796
refl 4865
law 4868
subst 4867 70 4787 4838 4869
= 1 4866
* 153 1
* 117 59
= 4872 4873
* 793 1
* 132 59
= 4875 4876
all 4877
spec 86 17 1611
spec 4878 1 4879
spec 4874 369 4880
subst 4871 4865 4853 4881 4869
subst 4858 4865 4859 4870 4882
subst 4858 4859 4773 4864 4883
refl 4854
law 4885
subst 4857 4853 4773 4884 4886
+ 4805 1
* 117 4888
+ 4855 243
= 4889 4890
* 132 8
+ 793 795
= 4892 4893
all 4894
spec 74 17 1611
spec 4895 4803 4896
spec 4891 117 4897
subst 4852 4854 4774 4887 4898
= 4771 243
= 4770 1
+ 117 4803
+ 1 132
= 133 4903
spec 15 117 1611
spec 4904 4803 4905
= 4770 133
refl 780
law 4908
subst 4907 770 4803 4816 4909
subst 4901 4902 4848 4906 4910
refl 4769
law 4912
subst 4900 780 4848 4911 4913
subst 4772 4849 4774 4899 4914
subst 4772 4774 4761 4847 4915
= 4767 243
refl 4765
law 4918
subst 4917 779 780 1611 4919
subst 4768 4769 4761 4916 4920
* 5 4690
+ 4922 1163
= 1 4767
* 5 369
+ 4925 132
* 17 4926
* 17 517
+ 4928 369
* 117 4929
= 4930 1
* 17 4925
+ 4932 1163
* 117 4928
+ 4934 4729
+ 1 4729
= 4935 4936
= 4934 1
* 5 17
* 4939 369
* 1165 1
* 17 243
= 4941 4942
all 4874
spec 86 5 1611
spec 4944 17 4945
spec 4943 369 4946
* 69 369
* 353 517
= 4949 4796
spec 4836 5 4837
refl 4948
law 4952
subst 4950 69 4939 4951 4953
= 1 4949
* 353 1
* 117 70
= 4956 4957
spec 4878 5 4879
spec 4958 369 4959
subst 4955 4948 4932 4960 4953
subst 4938 4948 4940 4954 4961
subst 4938 4940 4922 4947 4962
refl 4933
law 4964
subst 4937 4932 4922 4963 4965
+ 4928 1
* 117 4967
+ 4934 243
= 4968 4969
spec 4895 4925 4896
spec 4970 132 4971
subst 4931 4933 4923 4966 4972
= 4766 1
+ 132 4925
+ 369 1
+ 1 369
= 4976 4977
spec 15 132 1611
spec 4978 4925 4979
= 4766 4976
spec 4797 5 4798
refl 779
law 4983
subst 4981 767 4925 4982 4984
subst 4974 4975 4926 4980 4985
subst 4917 779 4926 4986 4919
subst 4768 4927 4923 4973 4987
subst 4924 4765 4923 4988 4919
+ 1163 4922
+ 4729 1
= 4991 4936
spec 15 1163 1611
spec 4992 4922 4993
= 4752 4991
= 4751 1
* 369 4939
* 517 1165
= 4998 1
* 5 4617
* 17 4793
= 5001 70
refl 5000
law 5003
subst 5002 4617 4690 4799 5004
* 4925 17
* 4928 1
* 17 1088
= 5007 5008
spec 4944 369 4945
spec 5009 17 5010
* 767 17
* 4615 117
= 5013 4814
refl 5012
law 5015
subst 5014 767 4925 4982 5016
= 1 5013
* 4615 1
* 517 70
= 5019 5020
spec 4827 5 4828
spec 5021 17 5022
subst 5018 5012 4997 5023 5016
subst 4999 5012 5006 5017 5024
subst 4999 5006 5000 5011 5025
subst 4999 5000 4922 5005 5026
= 4751 1088
refl 4758
law 5029
subst 5028 69 4939 4951 5030
subst 4996 4997 4922 5027 5031
refl 4759
law 5033
subst 4995 4758 4922 5032 5034
subst 4764 4990 4923 4994 5035
subst 4764 4923 4765 4989 5036
subst 4764 4765 4761 4921 5037
mp 4762 4763 5038
intro 5039
mp 4756 4757 5040
intro 5041
mp 4750 1611 5042
intro 5043
gen 5044
mp 783 1611 5045
intro 5046
dne 5047
mp 4739 1611 5048
intro 5049
gen 5050
mp 786 1611 5051
intro 5052
dne 5053
intro 5054
gen 5055
gen 5056
gen 5057
gen 5058
mp 1178 4728 5059
intro 5060
+ 1179 4751
= 5062 4528
imp 5063 89
all 5064
imp 5065 89
spec 4544 69 1611
+ 151 4758
+ 353 4760
= 5068 5069
spec 5064 70 1611
= 5062 1
* 779 17
* 4766 117
= 5074 1
* 780 17
* 4770 117
= 5077 1
+ 946 4775
= 1 5079
= 5079 1
+ 1 4775
= 5079 5082
* 1 132
= 795 5084
spec 66 117 1611
spec 5085 17 5086
refl 5069
law 5088
subst 5083 353 1165 5087 5089
subst 5081 4761 4779 4845 5090
subst 5081 4779 4774 4784 5091
subst 5080 5069 4774 5092 5089
* 4848 17
* 4850 117
= 5095 1
+ 4804 353
* 4805 117
+ 5098 946
= 5099 1
+ 4773 353
* 117 517
* 5 5102
+ 5103 946
+ 5103 1
= 5104 5105
refl 5101
law 5107
subst 5106 353 1165 5087 5108
+ 1 946
= 5099 5110
= 5098 1
subst 5112 4792 4773 4802 4811
refl 5097
law 5114
subst 5111 4804 4773 5113 5115
subst 5100 5101 4774 5109 5116
* 4850 1
+ 4806 795
= 5118 5119
* 17 524
+ 5121 5
* 5122 1
* 5121 1
+ 5124 59
= 5123 5125
all 5126
spec 80 4803 1611
spec 5127 117 5128
spec 5120 17 5129
subst 5096 5097 4774 5117 5130
= 5077 4814
refl 5076
law 5133
subst 5132 780 4848 4911 5134
subst 5078 5094 4774 5131 5135
subst 5078 4774 5069 5093 5136
= 5074 4814
refl 5073
law 5139
subst 5138 779 780 1611 5140
subst 5075 5076 5069 5137 5141
= 1 5074
* 4926 17
* 4929 117
= 5145 1
+ 5006 151
* 4928 117
+ 5148 1179
= 5149 1
+ 4922 151
* 17 5102
+ 5152 1179
+ 5152 1
= 5153 5154
= 770 4803
spec 66 132 1611
spec 5156 17 5157
refl 5151
law 5159
subst 5155 151 1163 5158 5160
+ 1 1179
= 5149 5162
= 5148 1
subst 5164 5000 4922 5005 5011
refl 5147
law 5166
subst 5163 5006 4922 5165 5167
subst 5150 5151 4923 5161 5168
* 4929 1
+ 5007 770
= 5170 5171
* 117 524
+ 5173 5
* 5174 1
* 5173 1
+ 5176 59
= 5175 5177
all 5178
spec 80 4925 1611
spec 5179 132 5180
spec 5172 17 5181
subst 5146 5147 4923 5169 5182
subst 5138 779 4926 4986 5140
subst 5075 5144 4923 5183 5184
subst 5143 5073 4923 5185 5140
+ 1 4751
= 5062 5187
refl 5068
law 5189
subst 5188 151 1163 5158 5190
subst 5072 4759 4990 5035 5191
subst 5072 4990 4923 4994 5192
subst 5072 4923 5073 5186 5193
subst 5072 5073 5069 5142 5194
mp 5070 5071 5195
intro 5196
mp 5066 5067 5197
intro 5198
mp 4546 1611 5199
intro 5200
gen 5201
mp 783 1611 5202
intro 5203
dne 5204
mp 4535 1611 5205
intro 5206
gen 5207
mp 786 1611 5208
intro 5209
dne 5210
intro 5211
gen 5212
gen 5213
gen 5214
gen 5215
mp 1162 5061 5216
intro 5217
+ 4148 1086
= 5219 1134
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
+ 4148 1088
= 1133 5227
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
+ 517 132
+ 5235 1616
+ 369 132
+ 5237 1618
= 5236 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
+ 5237 1616
= 5246 3158
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
= 5236 3158
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5253 5260
imp 5245 5261
+ 524 369
+ 5263 1672
= 5264 3563
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
= 5264 2048
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 4580 5278
imp 5271 5279
all 5280
spec 4610 140 4611
spec 5281 18 5282
spec 5262 25 5283
+ 517 17
+ 5285 1616
+ 369 17
+ 5287 1618
= 5286 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 1626 5295
+ 524 17
+ 5297 1672
+ 825 1674
= 5298 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 4633 5306
all 5307
+ 138 1731
+ 825 1733
= 5309 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 4599 5317
all 5318
all 5319
spec 1121 132 1611
spec 5320 117 5321
spec 5308 17 5322
spec 5296 5 5323
mp 1096 5324 1611
mp 5234 5284 5325
+ 766 1616
+ 769 1618
= 5327 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 4671 5335
+ 17 369
+ 5337 1672
+ 769 1674
= 5338 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 4689 5346
all 5347
+ 766 1731
+ 769 1733
= 5349 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 4599 5357
all 5358
all 5359
spec 820 132 1611
spec 5360 5 5361
spec 5348 1 5362
spec 5336 17 5363
mp 1131 5364 1611
mp 5226 5326 5365
intro 5366
intro 5367
gen 5368
gen 5369
gen 5370
gen 5371
gen 5372
mp 1148 5218 5373
intro 5374
+ 1132 4615
= 5376 5227
imp 5377 89
all 5378
imp 5379 89
spec 5243 5 1611
spec 5378 1 1611
= 5376 1
+ 779 17
+ 4766 117
= 5385 1
+ 780 17
+ 4770 117
= 5388 1
+ 4803 769
= 1 5219
= 5219 1
+ 769 4803
+ 117 132
+ 5394 4805
= 5395 1
+ 17 4848
+ 117 4888
+ 4805 118
= 5398 5399
+ 132 8
+ 5 133
= 5401 5402
all 5403
spec 34 17 1611
spec 5404 4803 5405
spec 5400 117 5406
+ 17 4902
+ 132 4805
+ 117 5409
= 5410 118
refl 5408
law 5412
subst 5411 4902 4848 4906 5413
+ 5394 1
+ 117 133
= 5415 5416
+ 132 5
+ 5418 1
= 5419 5401
all 5420
spec 23 17 1611
spec 5421 117 5422
spec 5417 4803 5423
subst 5396 5408 5397 5414 5424
subst 5396 5397 5390 5407 5425
+ 5394 1086
= 5427 5415
refl 771
law 5429
subst 5428 770 4803 4816 5430
+ 1 1086
= 5219 5432
spec 4904 17 4905
refl 1110
law 5435
subst 5433 825 769 5434 5436
subst 5392 771 5393 5431 5437
subst 5392 5393 5390 5426 5438
subst 5391 1110 5390 5439 5436
+ 4848 17
+ 4850 117
= 5442 1
+ 4803 825
+ 4805 4148
= 5445 4888
refl 5444
law 5447
subst 5446 825 769 5434 5448
+ 4850 1
+ 4805 133
= 5450 5451
+ 5122 1
+ 5121 8
= 5453 5454
all 5455
spec 23 4803 1611
spec 5456 117 5457
spec 5452 17 5458
subst 5443 5444 5390 5449 5459
+ 1 117
= 5388 5461
refl 5387
law 5463
subst 5462 780 4848 4911 5464
subst 5389 5441 5390 5460 5465
subst 5389 5390 1110 5440 5466
= 5385 5461
refl 5384
law 5469
subst 5468 779 780 1611 5470
subst 5386 5387 1110 5467 5471
+ 4925 766
= 1 5385
+ 4926 17
+ 4929 117
= 5476 1
+ 4925 138
+ 4928 1132
= 5479 4967
spec 4978 17 4979
refl 5478
law 5482
subst 5480 138 766 5481 5483
+ 4929 1
+ 4928 4976
= 5485 5486
+ 5174 1
+ 5173 8
= 5488 5489
all 5490
spec 23 4925 1611
spec 5491 132 5492
spec 5487 17 5493
subst 5477 5478 5473 5484 5494
subst 5468 779 4926 4986 5470
subst 5386 5475 5473 5495 5496
subst 5474 5384 5473 5497 5470
+ 766 4925
+ 117 369
+ 5500 4928
= 5501 1
+ 17 4926
+ 117 4967
+ 4928 118
= 5504 5505
spec 5404 4925 5405
spec 5506 132 5507
+ 17 4975
+ 369 4928
+ 117 5510
= 5511 118
refl 5509
law 5513
subst 5512 4975 4926 4980 5514
+ 5500 1
+ 117 4976
= 5516 5517
spec 5421 132 5422
spec 5518 4925 5519
subst 5502 5509 5503 5515 5520
subst 5502 5503 5473 5508 5521
+ 5500 4615
= 5523 5516
refl 768
law 5525
subst 5524 767 4925 4982 5526
+ 1 4615
= 5376 5528
refl 1109
law 5530
subst 5529 138 766 5481 5531
subst 5383 768 5499 5527 5532
subst 5383 5499 5473 5522 5533
subst 5383 5473 5384 5498 5534
subst 5383 5384 1110 5472 5535
mp 1111 5382 5536
intro 5537
mp 5380 5381 5538
intro 5539
mp 5245 1611 5540
intro 5541
gen 5542
mp 783 1611 5543
intro 5544
dne 5545
mp 5234 1611 5546
intro 5547
gen 5548
mp 786 1611 5549
intro 5550
dne 5551
intro 5552
gen 5553
gen 5554
gen 5555
gen 5556
mp 1122 5375 5557
intro 5558
imp 1054 89
imp 1576 962
imp 1532 5561
imp 3331 5562
= 174 524
imp 5564 89
all 5565
imp 5566 89
imp 1659 109
imp 5567 5568
imp 4580 5569
all 5570
spec 870 132 1611
spec 5571 5 5572
spec 5563 1 5573
= 1087 1124
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
+ 369 1088
= 1123 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
+ 517 1618
= 3324 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
= 1617 3158
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 3331
imp 5597 5605
= 4682 2048
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 4580 5613
imp 4689 5614
all 5615
spec 4610 5 4611
spec 5616 117 5617
spec 5606 1 5618
imp 1522 1654
= 1577 369
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 1576 5625
imp 5626 89
imp 1528 5627
imp 5628 89
imp 5620 5629
imp 5630 89
= 3404 5590
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5631 5638
imp 909 1713
= 1003 517
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 384 5645
imp 5646 89
imp 230 5647
imp 5648 89
imp 5640 5649
imp 5650 89
+ 524 243
= 754 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5651 5659
all 5660
spec 1025 117 1611
spec 5661 132 5662
spec 5639 5 5663
mp 1072 5664 1611
mp 5589 5619 5665
= 4770 1124
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
+ 369 1616
= 5674 3158
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 5604
imp 1626 5682
imp 4580 2055
imp 4633 5684
all 5685
spec 4610 117 4611
spec 5686 17 5687
spec 5683 1 5688
mp 1096 5689 1611
+ 17 1086
= 5691 1089
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
= 3404 4664
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 3165 5705
+ 17 1672
= 5707 3563
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 4580 5714
all 5715
spec 815 132 1611
spec 5716 1 5717
spec 5706 17 5718
= 3404 1619
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 1588 5726
imp 909 1654
= 1003 369
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 384 5733
imp 5734 89
imp 230 5735
imp 5736 89
imp 5728 5737
imp 5738 89
+ 517 243
= 754 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5739 5747
all 5748
spec 1025 17 1611
spec 5749 132 5750
spec 5727 1 5751
mp 1085 5752 1611
mp 5698 5719 5753
mp 5673 5690 5754
mp 5581 5666 5755
mp 1131 5574 5756
mp 1069 1611 1611
intro 5758
intro 5759
mp 1071 1611 5760
intro 5761
dne 5762
= 0 132
imp 5764 89
= 2 369
imp 5766 89
all 5767
imp 5768 89
imp 3344 89
imp 5770 234
imp 102 5771
spec 215 0 1611
spec 5772 132 5773
spec 102 132 1611
mp 5769 5774 5775
refl 0
law 5777
subst 196 0 132 1611 5778
mp 1054 1611 5779
intro 5780
mp 5765 5776 5781
mp 1060 5763 5782
mp 516 1611 1611
intro 5784
intro 5785
mp 1067 5783 5786
intro 5787
dne 5788
mp 516 5757 5789
mp 1082 1611 1611
intro 5791
intro 5792
mp 1084 1611 5793
intro 5794
dne 5795
mp 1060 5796 5782
mp 955 1611 1611
intro 5798
intro 5799
mp 1080 5797 5800
intro 5801
dne 5802
mp 955 5790 5803
mp 109 1611 5804
intro 5805
= 132 1
= 1 5
mp 1073 1611 1611
intro 5809
intro 5810
mp 1084 1611 5811
intro 5812
dne 5813
mp 1054 5814 1611
refl 1
law 5816
subst 5808 1 17 5815 5817
+ 369 1037
+ 132 48
= 5819 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
= 117 17
imp 5827 5828
imp 5828 5827
imp 5830 89
imp 5829 5831
+ 517 1037
= 5833 1039
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 5807
imp 5807 5840
imp 5842 89
imp 5841 5843
imp 5844 89
spec 1052 117 1611
spec 5845 17 5846
mp 5829 1611 1611
intro 5848
intro 5849
mp 5832 5847 5850
intro 5851
dne 5852
+ 517 69
+ 369 70
= 5854 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
subst 5862 132 0 1611 1611
mp 5827 5853 5863
subst 5807 17 1 5818 5864
mp 1056 1611 1611
intro 5866
intro 5867
mp 1071 1611 5868
intro 5869
dne 5870
mp 1054 5871 1611
subst 962 117 1 5865 5872
mp 109 1611 5873
intro 5874
mp 5560 5806 5875
intro 5876
dne 5877
intro 5878
mp 1097 1611 5879
= 1123 1089
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
+ 117 1088
= 1087 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
+ 132 1618
= 1617 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 3331 5604
imp 5903 5904
spec 5686 5 5687
spec 5905 17 5906
= 3404 5896
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 3331 5914
spec 5716 5 5717
spec 5915 117 5916
mp 5589 5917 5665
mp 5895 5907 5918
refl 5
law 5920
subst 1001 5 1 1611 5921
subst 5726 1 5 5922 5753
mp 5887 5919 5923
intro 5924
mp 1098 5880 5925
intro 5926
intro 5927
intro 5928
gen 5929
gen 5930
gen 5931
gen 5932
gen 5933
mp 1108 5559 5934
intro 5935
* 0 17
+ 132 5937
= 5938 1
= 1038 1
+ 17 0
add0 17
law 5942
= 1038 118
spec 49 1 1611
refl 1039
law 5946
subst 5944 48 0 5945 5947
subst 5940 5941 17 5943 5948
subst 5939 1039 17 5949 1611
= 1 5938
+ 117 0
add0 117
law 5953
= 5938 133
spec 49 5 1611
refl 1038
law 5957
subst 5955 1037 0 5956 5958
subst 5939 5952 117 5954 5959
subst 5951 1038 117 5960 5958
subst 5807 1038 17 5950 5961
mp 5828 1611 5962
intro 5963
gen 5964
mp 1042 1611 5965
intro 5966
dne 5967
mp 37 1611 5968
intro 5969
gen 5970
mp 1045 1611 5971
intro 5972
dne 5973
intro 5974
mp 1047 1611 5975
+ 132 1037
= 5977 1039
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
+ 17 1037
= 5985 1039
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
spec 1035 0 1611
spec 5992 5 5993
subst 5984 5 1 1611 5994
intro 5995
mp 1048 5976 5996
intro 5997
gen 5998
gen 5999
mp 1053 5936 6000
intro 6001
* 17 0
+ 5 6003
+ 5 70
= 6004 6005
imp 6006 89
all 6007
imp 6008 89
spec 1032 0 1611
* 5 0
+ 1 6011
= 6012 6012
spec 6007 0 1611
refl 6012
law 6015
mp 6013 6014 6016
intro 6017
mp 6009 6010 6018
intro 6019
gen 6020
gen 6021
mp 1036 6002 6022
intro 6023
imp 908 196
+ 153 1
= 6026 132
imp 6027 89
imp 914 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 498 6033
imp 6034 89
imp 6025 6035
imp 6036 89
imp 6037 89
all 6038
= 894 369
imp 6040 89
imp 428 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 230 6046
imp 6047 89
imp 932 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
spec 940 17 1611
spec 6053 5 6054
= 794 1349
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
spec 6060 1 1611
+ 117 6003
= 6005 6064
spec 1017 0 1611
= 754 1
+ 153 17
= 6068 1
* 117 0
+ 132 6070
= 1 6071
= 6071 1
= 6071 133
mul0 17
law 6075
refl 6064
law 6077
subst 6074 6003 0 6076 6078
subst 6073 5952 117 5954 6079
subst 6072 6064 117 6080 6078
imp 908 1055
+ 243 17
= 6083 132
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 865 6088
imp 6089 89
imp 498 6090
imp 6091 89
imp 6082 6092
imp 6093 89
= 117 0
imp 6095 909
= 152 369
imp 6097 89
imp 955 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 364 6103
imp 6104 89
imp 6096 6105
imp 6106 89
imp 6095 1654
+ 795 5
= 6109 369
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 914 6114
imp 6115 89
imp 364 6116
imp 6117 89
imp 6108 6118
imp 6119 89
imp 6120 6027
imp 6107 6121
imp 1054 909
+ 4617 1
= 6124 517
imp 6125 89
imp 1576 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 1060 6131
imp 6132 89
imp 6123 6133
imp 6134 89
imp 1054 1713
= 1074 517
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 955 6141
imp 6142 89
imp 1060 6143
imp 6144 89
imp 6136 6145
imp 6146 89
imp 6147 957
imp 6135 6148
all 6149
= 915 524
imp 6151 89
imp 914 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 498 6157
imp 6158 89
imp 910 6159
imp 6160 89
= 1 517
imp 908 6162
= 976 524
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 428 6168
imp 6169 89
imp 498 6170
imp 6171 89
imp 6163 6172
imp 6173 89
= 894 517
imp 6174 6175
imp 6161 6176
all 6177
all 6178
spec 999 117 1611
spec 6179 17 6180
spec 6150 1 6181
spec 6122 5 6182
mp 6037 6183 1611
mp 6094 6184 1611
subst 6069 117 6064 6081 6185
+ 4787 5
= 1 6068
= 6068 42
refl 1003
law 6190
subst 6189 70 4787 4838 6191
subst 6188 1003 6187 6192 6191
+ 5 4787
= 25 42
spec 15 5 1611
spec 6195 4787 6196
= 754 25
refl 6005
law 6199
subst 6198 70 4787 4838 6200
subst 6067 6194 6187 6197 6201
subst 6067 6187 1003 6193 6202
subst 6067 1003 6064 6186 6203
mp 6065 6066 6204
intro 6205
mp 1019 6063 6206
intro 6207
mp 6062 1611 6208
intro 6209
gen 6210
mp 6039 6055 6211
intro 6212
dne 6213
intro 6214
gen 6215
gen 6216
gen 6217
mp 1026 6024 6218
intro 6219
imp 908 89
imp 6095 908
+ 946 1
= 6223 369
imp 6224 89
imp 955 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 364 6230
imp 6231 89
imp 6222 6232
imp 6233 89
imp 6120 919
imp 6234 6235
imp 364 6236
imp 6147 960
imp 6135 6238
imp 1060 6239
all 6240
imp 6175 89
imp 428 6242
imp 6243 89
imp 6174 6244
imp 6161 6245
imp 498 6246
all 6247
all 6248
spec 993 117 1611
spec 6249 17 6250
spec 6241 5 6251
spec 6237 1 6252
= 0 17
imp 6254 89
= 2 117
imp 6256 89
all 6257
imp 6258 89
spec 5772 17 5773
spec 102 17 1611
mp 6259 6260 6261
subst 196 0 17 1611 5778
mp 908 1611 6263
intro 6264
mp 6255 6262 6265
mp 498 6253 6266
mp 926 6267 1611
mp 987 6268 1611
mp 895 1611 1611
intro 6270
intro 6271
mp 897 6269 6272
intro 6273
dne 6274
mp 895 1611 6275
intro 6276
= 450 1
mp 975 1611 1611
intro 6279
intro 6280
mp 986 1611 6281
intro 6282
dne 6283
mp 908 6284 1611
spec 3 1 1611
= 450 13
= 353 1
= 353 4787
refl 69
law 6290
subst 6289 17 0 1611 6291
subst 6288 1037 0 5956 6292
refl 894
law 6294
subst 6287 69 0 6293 6295
subst 6278 2 1 6286 6296
subst 6278 1 117 6285 6297
mp 895 1611 6298
intro 6299
mp 6221 6277 6300
intro 6301
dne 6302
intro 6303
intro 6304
gen 6305
gen 6306
gen 6307
gen 6308
mp 1000 6220 6309
intro 6310
mp 923 1611 1611
intro 6312
intro 6313
mp 925 1611 6314
intro 6315
dne 6316
mp 498 6317 1611
= 174 132
imp 6319 89
all 6320
imp 6321 89
= 450 132
imp 6323 89
imp 6322 6324
imp 6325 89
+ 795 17
= 6327 369
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6322 6332
imp 6333 89
imp 945 6329
imp 6335 89
+ 4538 1
= 6337 517
imp 6338 89
imp 1576 6339
imp 6340 89
= 5 17
imp 6342 89
imp 3040 6343
+ 946 5
= 6345 369
imp 6346 89
imp 516 6347
imp 6348 89
+ 4538 17
= 6350 517
imp 6351 89
imp 1532 6352
imp 6353 89
+ 767 1
= 6355 517
imp 6356 89
imp 1576 6357
imp 6358 89
= 132 5
imp 6360 963
imp 6361 89
imp 6359 6362
imp 6354 6363
* 517 369
+ 6365 117
= 6366 524
imp 6367 89
imp 3014 6368
imp 6369 89
+ 1086 1
= 6371 524
imp 6372 89
imp 1659 6373
imp 6374 89
= 369 5
imp 3040 89
imp 6376 6377
imp 6378 89
imp 6375 6379
imp 6370 6380
all 6381
= 670 695
imp 6383 89
all 6384
imp 6385 89
* 524 517
+ 6387 17
= 6388 695
imp 6389 89
imp 6386 6390
imp 6391 89
+ 1616 1
= 6393 695
imp 6394 89
imp 1718 6395
imp 6396 89
= 517 5
imp 6398 963
imp 6399 89
imp 6397 6400
imp 6392 6401
all 6402
all 6403
* 695 117
+ 6405 17
= 6406 1196
imp 6407 89
imp 1262 6408
imp 6409 89
+ 1672 1
= 6411 1196
imp 6412 89
imp 1777 6413
imp 6414 89
imp 6415 965
imp 6410 6416
all 6417
all 6418
all 6419
= 947 1203
imp 6421 89
imp 945 6422
imp 6423 89
= 956 1203
imp 6425 89
imp 955 6426
imp 6427 89
imp 6428 965
imp 6424 6429
all 6430
all 6431
all 6432
all 6433
spec 972 369 1611
spec 6434 132 6435
spec 6420 117 6436
spec 6404 5 6437
spec 6382 1 6438
spec 6364 17 6439
mp 6349 6440 1611
mp 6336 6441 1611
mp 6342 1611 1611
intro 6443
intro 6444
mp 6344 6442 6445
intro 6446
dne 6447
subst 6341 5 17 6448 1611
intro 6449
mp 945 1611 1611
mp 6328 6451 1611
intro 6452
mp 6336 6450 6453
mp 951 1611 6454
intro 6455
gen 6456
mp 6330 1611 6457
intro 6458
dne 6459
intro 6460
mp 6331 1611 1611
intro 6462
intro 6463
mp 6333 1611 6464
intro 6465
dne 6466
mp 6331 6461 6467
intro 6468
mp 6322 1611 1611
intro 6470
intro 6471
mp 6333 1611 6472
intro 6473
dne 6474
mp 6322 6469 6475
intro 6476
imp 6095 1558
imp 364 6334
imp 6479 89
imp 6478 6480
mp 6479 1611 1611
intro 6482
intro 6483
mp 6481 1611 6484
intro 6485
dne 6486
mp 364 6487 1611
mp 6334 6477 6488
intro 6489
mp 916 1611 1611
intro 6491
intro 6492
mp 918 1611 6493
intro 6494
dne 6495
mp 916 6490 6496
intro 6497
mp 914 1611 1611
intro 6499
intro 6500
mp 918 1611 6501
intro 6502
dne 6503
mp 914 6498 6504
intro 6505
mp 919 6506 1611
mp 6326 1611 6507
intro 6508
gen 6509
mp 921 6318 6510
intro 6511
dne 6512
intro 6513
intro 6514
intro 6515
gen 6516
gen 6517
gen 6518
gen 6519
mp 994 6311 6520
intro 6521
= 369 198
imp 6523 89
all 6524
spec 342 132 1611
= 221 288
imp 6527 89
all 6528
imp 6529 89
= 221 566
imp 6531 89
all 6532
imp 6533 89
= 567 5
imp 6535 89
all 6536
imp 6537 89
imp 6538 234
imp 6534 6539
imp 113 234
imp 230 6541
all 6542
spec 130 51 1611
spec 6543 173 6544
spec 6540 132 6545
imp 102 225
spec 180 0 1611
spec 6547 17 6548
mp 6259 6549 6261
mp 6530 6546 6550
intro 6451
intro 6552
mp 950 1611 6553
intro 6554
dne 6555
mp 945 6551 6556
mp 1060 6526 6557
= 132 17
imp 961 89
imp 6559 6560
imp 6561 89
= 567 6
imp 6563 89
all 6564
imp 6565 89
* 198 132
+ 6567 117
= 6568 517
imp 6569 89
imp 6566 6570
imp 6571 89
* 198 17
+ 6573 5
= 6574 517
imp 6575 89
imp 178 6576
imp 6577 89
= 118 369
imp 6579 89
all 6580
imp 6581 89
= 4976 117
imp 6583 89
all 6584
imp 6585 89
= 3239 5
imp 6587 89
all 6588
imp 6589 89
= 8 517
imp 6591 89
all 6592
imp 6593 89
= 369 1
imp 6594 6595
imp 6590 6596
spec 219 132 1611
spec 6597 17 6598
= 670 173
imp 6600 89
all 6601
imp 6602 89
* 6 117
+ 6604 17
= 6605 524
+ 58 132
= 6607 524
imp 6608 368
imp 6606 6609
imp 6603 6610
= 567 288
imp 6612 89
all 6613
imp 6614 89
* 173 5
+ 6616 117
= 6617 695
* 173 1
+ 6619 369
= 6620 695
imp 6621 209
imp 6618 6622
imp 6615 6623
all 6624
= 1403 566
imp 6626 89
all 6627
imp 6628 89
* 288 5
+ 6630 132
= 6631 1196
= 592 1196
imp 6633 209
imp 6632 6634
imp 6629 6635
all 6636
all 6637
= 574 1203
= 577 1203
imp 6640 209
imp 6639 6641
imp 572 6642
all 6643
all 6644
all 6645
= 574 1286
= 577 1286
imp 6648 209
imp 6647 6649
imp 572 6650
all 6651
all 6652
all 6653
all 6654
spec 586 517 1611
spec 6655 1 6656
spec 6646 5 6657
spec 6638 117 6658
spec 6625 17 6659
spec 6611 132 6660
mp 178 6661 1611
mp 6575 6662 1611
mp 6569 6663 1611
mp 6586 6599 6664
= 1403 173
imp 6666 89
all 6667
imp 6668 89
* 6 369
+ 6670 132
= 6671 524
+ 58 17
= 6673 524
imp 6674 6594
imp 6672 6675
imp 6669 6676
= 1922 288
imp 6678 89
all 6679
imp 6680 89
+ 6616 369
= 6682 695
+ 6619 117
= 6684 695
imp 6685 209
imp 6683 6686
imp 6681 6687
all 6688
= 3770 566
imp 6690 89
all 6691
imp 6692 89
+ 6630 517
= 6694 1196
imp 6695 6634
imp 6693 6696
all 6697
all 6698
spec 6646 117 6657
spec 6699 5 6700
spec 6689 132 6701
spec 6677 17 6702
mp 6566 6703 1611
mp 6569 6704 1611
mp 6575 6705 1611
mp 6582 6665 6706
mp 6559 1611 6707
+ 6567 5
= 6568 6709
= 4903 42
imp 6711 6559
= 4977 13
imp 6713 6376
all 6714
spec 46 117 1611
spec 6715 5 6716
spec 6712 6567 6717
= 6671 1
= 524 1
= 6605 6673
refl 132
law 6722
subst 1713 132 17 6707 6723
refl 6574
law 6725
subst 6721 17 132 6724 6726
= 1 6605
subst 6728 6574 517 1611 6726
subst 6720 6574 6709 6727 6729
subst 6719 517 6709 6730 1611
mp 6710 6718 6731
mp 961 6708 6732
intro 6733
intro 6734
mp 6575 1611 1611
intro 6736
intro 6737
mp 6577 1611 6738
intro 6739
dne 6740
mp 6575 6735 6741
intro 6742
mp 178 1611 1611
intro 6744
intro 6745
mp 6577 1611 6746
intro 6747
dne 6748
mp 178 6743 6749
intro 6750
= 670 5
imp 6752 89
all 6753
imp 6754 89
+ 4814 17
= 6756 524
imp 6757 89
imp 6755 6758
imp 6759 89
subst 6760 369 198 1611 1611
mp 6578 6751 6761
intro 6762
mp 6569 1611 1611
intro 6764
intro 6765
mp 6571 1611 6766
intro 6767
dne 6768
mp 6569 6763 6769
intro 6770
mp 6566 1611 1611
intro 6772
intro 6773
mp 6571 1611 6774
intro 6775
dne 6776
mp 6566 6771 6777
intro 6778
= 1403 5
imp 6780 89
all 6781
imp 6782 89
+ 4803 132
= 6784 524
imp 6785 89
imp 6783 6786
imp 6787 89
subst 6788 369 198 1611 1611
mp 6572 6779 6789
mp 6562 1611 6790
intro 6791
gen 6792
mp 6525 6558 6793
intro 6794
dne 6795
intro 6796
intro 6797
gen 6798
gen 6799
gen 6800
gen 6801
gen 6802
gen 6803
mp 973 6522 6804
intro 6805
= 894 132
imp 6807 89
imp 428 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 234 6816
spec 906 5 1611
spec 6817 1 6818
spec 5772 1 5773
spec 102 1 1611
mp 102 6820 6821
subst 196 0 1 1611 5778
mp 196 1611 6823
intro 6824
mp 5770 6822 6825
mp 234 6819 6826
imp 6039 89
imp 6095 196
imp 960 89
all 6830
imp 6831 89
imp 364 6832
imp 6833 89
imp 6829 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
spec 6837 5 1611
imp 919 6234
imp 960 6135
all 6842
imp 6244 6161
all 6844
all 6845
spec 930 117 1611
spec 6846 17 6847
spec 6843 5 6848
spec 6841 1 6849
mp 898 6850 1611
mp 926 6840 6851
intro 6852
mp 6839 1611 6853
intro 6854
gen 6855
mp 900 1611 6856
intro 6857
dne 6858
mp 6828 1611 6859
intro 6860
gen 6861
mp 903 6827 6862
intro 6863
dne 6864
mp 939 1611 6865
intro 6866
= 0 0
imp 196 6868
+ 6011 1
= 6870 17
imp 6871 89
imp 384 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 234 6877
imp 6878 89
imp 6869 6879
imp 6880 89
spec 937 0 1611
intro 5778
mp 6869 1611 6883
imp 234 5770
spec 194 0 1611
spec 6885 1 6886
mp 234 6887 1611
subst 5808 1 0 1611 5817
mp 3344 6888 6889
intro 6890
dne 6891
intro 6892
mp 6878 6884 6893
intro 6894
mp 6881 6882 6895
intro 6896
mp 939 1611 6897
intro 6898
mp 197 6867 6899
intro 6900
dne 6901
gen 6902
gen 6903
mp 941 6806 6904
intro 6905
spec 6885 17 6886
= 221 173
imp 6908 89
all 6909
imp 6910 89
imp 191 234
imp 6911 6912
spec 6543 198 6544
spec 6913 17 6914
spec 6547 1 6548
mp 102 6916 6821
mp 225 6915 6917
mp 428 1611 1611
intro 6919
intro 6920
mp 897 1611 6921
intro 6922
dne 6923
mp 428 6918 6924
mp 498 6907 6925
subst 974 17 0 1611 3125
mp 6254 6926 6927
intro 6928
dne 6929
intro 6930
mp 910 1611 6931
spec 920 1 1611
mp 898 6933 1611
intro 6934
intro 6935
mp 923 6932 6936
intro 6937
intro 6938
gen 6939
gen 6940
gen 6941
gen 6942
mp 931 6906 6943
intro 6944
spec 342 1 1611
mp 234 6946 1611
imp 6033 89
all 6948
imp 6949 89
imp 6046 89
all 6951
imp 6952 89
subst 1001 5 198 1611 5921
= 7 173
imp 6955 89
all 6956
imp 6957 89
+ 6619 5
= 6959 132
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6958 6964
imp 6965 89
imp 6966 89
all 6967
spec 305 1 1611
spec 304 17 6969
= 7 566
imp 6971 89
all 6972
imp 6973 89
+ 6630 1
= 6975 369
imp 6976 89
imp 6974 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
= 7 568
imp 6986 89
all 6987
imp 6988 89
+ 573 1
= 6990 517
imp 6991 89
imp 6989 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
spec 6998 1 1611
imp 591 6961
imp 7002 89
spec 6980 5 1611
mp 591 1611 1611
mp 6960 7005 1611
intro 7006
mp 7003 7004 7007
intro 7008
mp 6982 7001 7009
intro 7010
mp 7000 1611 7011
intro 7012
gen 7013
mp 6962 1611 7014
intro 7015
dne 7016
intro 7017
mp 6963 1611 1611
intro 7019
intro 7020
mp 6965 1611 7021
intro 7022
dne 7023
mp 6963 7018 7024
intro 7025
mp 6958 1611 1611
intro 7027
intro 7028
mp 6965 1611 7029
intro 7030
dne 7031
mp 6958 7026 7032
intro 7033
mp 6966 7034 1611
mp 6985 1611 7035
intro 7036
gen 7037
mp 6968 6970 7038
intro 7039
dne 7040
subst 6953 198 5 6954 7041
mp 6950 1611 7042
intro 7043
gen 7044
mp 201 6947 7045
intro 7046
dne 7047
intro 7048
gen 7049
gen 7050
mp 907 6945 7051
intro 7052
= 5674 5896
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
+ 369 1674
= 1673 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
+ 517 1733
= 1732 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
* 695 138
+ 524 7076
= 7077 7060
imp 7078 89
all 7079
imp 7080 89
spec 7073 140 1611
* 524 140
+ 517 7083
* 524 25
+ 132 7085
= 7084 7086
spec 7079 25 1611
= 7077 1
* 524 117
+ 517 7090
+ 7091 1616
* 695 132
+ 524 7093
+ 7094 1317
= 7095 1
+ 369 4634
+ 7097 1616
+ 517 6405
+ 7099 1317
= 7100 1
+ 5674 4634
+ 517 1317
+ 7103 6405
= 7104 1
+ 5896 4634
+ 4682 6405
= 7107 1
* 1 524
+ 5121 132
+ 7109 7110
* 695 140
+ 369 7112
= 1 7113
= 7113 1
+ 7109 5121
+ 132 7116
* 5 695
* 117 695
+ 7118 7119
+ 369 7120
= 7121 1
+ 132 5121
+ 7109 7123
+ 369 7119
+ 7118 7125
+ 7118 1
= 7126 7127
spec 4978 5121 4979
refl 7124
law 7130
subst 7128 7123 7110 7129 7131
+ 369 7127
+ 7118 4976
= 7133 7134
+ 517 8
+ 5 3239
= 7136 7137
all 7138
spec 34 132 1611
spec 7139 7109 7140
spec 7135 5121 7141
subst 7122 7124 7111 7132 7142
= 7113 4976
= 7112 1
* 524 42
* 695 852
= 7147 1
+ 1618 4634
+ 1672 6405
= 7150 1
+ 7109 4634
+ 7118 6405
= 7153 7127
* 1 695
= 1674 7155
spec 66 524 1611
spec 7156 17 7157
refl 7152
law 7159
subst 7154 4634 5121 7158 7160
+ 1 6405
= 7150 7162
spec 7156 1 7157
refl 7149
law 7165
subst 7163 1618 7109 7164 7166
subst 7151 7152 7116 7161 7167
* 695 8
+ 1672 1674
= 7169 7170
* 1196 8
+ 1731 1733
= 7172 7173
all 7174
spec 74 524 1611
spec 7175 1 7176
spec 7171 17 7177
subst 7148 7149 7116 7168 7178
= 7112 1674
= 118 5461
spec 15 17 1611
spec 7181 1 7182
refl 7085
law 7184
subst 7180 25 42 7183 7185
subst 7145 7146 7116 7179 7186
refl 7086
law 7188
subst 7144 7085 7116 7187 7189
subst 7115 7117 7111 7143 7190
subst 7114 7086 7111 7191 7189
+ 7109 132
+ 7193 5121
+ 7118 369
+ 7195 7119
= 7196 1
+ 7195 1
= 7198 7134
* 17 1196
+ 7200 5
+ 7201 1
+ 7200 8
= 7202 7203
all 7204
spec 23 7109 1611
spec 7205 132 7206
spec 7199 5121 7207
subst 7197 7124 7111 7132 7208
+ 7193 4634
+ 7195 6405
= 7211 7198
refl 7210
law 7213
subst 7212 4634 5121 7158 7214
= 7107 7162
= 4682 1
+ 132 7109
spec 4978 7109 4979
= 4682 4976
refl 5896
law 7221
subst 7220 1618 7109 7164 7222
subst 7217 7218 7193 7219 7223
refl 7106
law 7225
subst 7216 5896 7193 7224 7226
subst 7108 7210 7194 7215 7227
subst 7108 7194 7111 7209 7228
subst 7108 7111 7086 7192 7229
= 7104 7162
refl 7102
law 7232
subst 7231 5674 5896 1611 7233
subst 7105 7106 7086 7230 7234
* 5 524
+ 5121 369
+ 7236 7237
= 1 7104
+ 7236 369
+ 7240 5121
* 17 695
+ 7242 517
+ 7243 7119
= 7244 1
+ 369 5121
+ 7236 7246
+ 517 7119
+ 7242 7248
+ 7242 1
= 7249 7250
+ 1 517
= 3239 7252
spec 15 369 1611
spec 7253 5121 7254
refl 7247
law 7256
subst 7251 7246 7237 7255 7257
+ 7243 1
+ 7242 3239
= 7259 7260
* 117 1196
+ 7262 5
+ 7263 1
+ 7262 8
= 7264 7265
all 7266
spec 23 7236 1611
spec 7267 369 7268
spec 7261 5121 7269
subst 7245 7247 7238 7258 7270
+ 7240 4634
+ 7243 6405
= 7273 7259
refl 7272
law 7275
subst 7274 4634 5121 7158 7276
= 7103 1
+ 369 7236
spec 7253 7236 7254
= 7103 3239
spec 7156 5 7157
refl 5674
law 7283
subst 7281 1616 7236 7282 7284
subst 7278 7279 7240 7280 7285
subst 7231 5674 7240 7286 7233
subst 7105 7272 7241 7277 7287
subst 7105 7241 7238 7271 7288
subst 7239 7102 7238 7289 7233
+ 7237 7236
+ 7119 517
+ 7292 7242
= 7293 1
+ 5121 7240
+ 7119 7250
+ 7119 1
+ 7242 7297
= 7296 7298
* 132 1196
+ 7300 8
+ 7300 1
+ 5 7302
= 7301 7303
all 7304
spec 34 5121 1611
spec 7305 7236 7306
spec 7299 369 7307
+ 5121 7279
+ 517 7242
+ 7119 7310
= 7311 7297
refl 7309
law 7313
subst 7312 7279 7240 7280 7314
+ 7292 1
+ 7119 3239
= 7316 7317
+ 7300 5
+ 7319 1
= 7320 7301
all 7321
spec 23 5121 1611
spec 7322 369 7323
spec 7318 7236 7324
subst 7294 7309 7295 7315 7325
subst 7294 7295 7238 7308 7326
+ 7237 1616
+ 7292 1317
= 7329 7316
refl 7328
law 7331
subst 7330 1616 7236 7282 7332
+ 1 1317
= 7100 7334
= 7099 1
= 7099 3239
refl 7097
law 7338
subst 7337 4634 5121 7158 7339
subst 7336 7246 7237 7255 7340
refl 7098
law 7342
subst 7335 7097 7237 7341 7343
subst 7101 7328 7291 7333 7344
subst 7101 7291 7238 7327 7345
subst 7101 7238 7102 7290 7346
subst 7101 7102 7086 7235 7347
= 7095 7334
refl 7092
law 7350
subst 7349 7091 7097 1611 7351
subst 7096 7098 7086 7348 7352
+ 5173 517
+ 7236 7354
= 1 7095
+ 7354 7236
* 132 695
+ 7358 524
+ 7359 7242
= 7360 1
+ 7236 517
+ 5173 7362
+ 7358 7250
+ 7358 1
+ 7242 7365
= 7364 7366
* 369 1196
+ 7368 8
+ 7368 1
+ 5 7370
= 7369 7371
all 7372
spec 34 5173 1611
spec 7373 7236 7374
spec 7367 517 7375
+ 517 7236
+ 5173 7377
+ 524 7242
+ 7358 7379
= 7380 7365
+ 1 524
= 4415 7382
spec 15 517 1611
spec 7383 7236 7384
refl 7378
law 7386
subst 7381 7377 7362 7385 7387
+ 7359 1
+ 7358 4415
= 7389 7390
+ 7368 5
+ 7392 1
= 7393 7369
all 7394
spec 23 5173 1611
spec 7395 517 7396
spec 7391 7236 7397
subst 7361 7378 7363 7388 7398
subst 7361 7363 7355 7376 7399
+ 7354 1616
+ 7359 1317
= 7402 7389
refl 7401
law 7404
subst 7403 1616 7236 7282 7405
= 7094 1
+ 517 5173
spec 7383 5173 7384
= 7094 4415
spec 7156 117 7157
refl 7091
law 7412
subst 7410 7090 5173 7411 7413
subst 7407 7408 7354 7409 7414
subst 7349 7091 7354 7415 7351
subst 7096 7401 7357 7406 7416
subst 7096 7357 7355 7400 7417
subst 7356 7092 7355 7418 7351
+ 7236 5173
+ 517 7420
+ 7242 7358
+ 524 7422
= 7423 1
+ 7236 7408
+ 524 7358
+ 7242 7426
= 7427 7250
refl 7425
law 7429
subst 7428 7408 7354 7409 7430
+ 524 7250
+ 7242 4415
= 7432 7433
+ 695 8
+ 5 4430
= 7435 7436
all 7437
spec 34 517 1611
spec 7438 7236 7439
spec 7434 5173 7440
subst 7424 7425 7355 7431 7441
= 7077 4415
= 7076 1
* 524 852
* 695 766
= 7446 1
+ 1616 7090
+ 1317 7093
= 7449 1
+ 7236 7090
+ 7242 7093
= 7452 7250
refl 7451
law 7454
subst 7453 7090 5173 7411 7455
+ 1 7093
= 7449 7457
refl 7448
law 7459
subst 7458 1616 7236 7282 7460
subst 7450 7451 7420 7456 7461
* 695 25
+ 1317 1674
= 7463 7464
spec 7175 5 7176
spec 7465 117 7466
subst 7447 7448 7420 7462 7467
= 7076 1674
spec 4904 5 4905
refl 7083
law 7471
subst 7469 140 852 7470 7472
subst 7444 7445 7420 7468 7473
refl 7084
law 7475
subst 7443 7083 7420 7474 7476
subst 7089 7421 7355 7442 7477
subst 7089 7355 7092 7419 7478
subst 7089 7092 7086 7353 7479
mp 7087 7088 7480
intro 7481
mp 7081 7082 7482
intro 7483
mp 7075 1611 7484
intro 7485
gen 7486
mp 7056 1611 7487
intro 7488
dne 7489
mp 7067 1611 7490
intro 7491
gen 7492
mp 7059 1611 7493
intro 7494
dne 7495
mp 5903 1611 7496
intro 7497
gen 7498
mp 783 1611 7499
intro 7500
dne 7501
mp 5895 1611 7502
intro 7503
gen 7504
mp 786 1611 7505
intro 7506
dne 7507
intro 7508
intro 7509
gen 7510
gen 7511
gen 7512
gen 7513
mp 893 7053 7514
intro 7515
imp 269 962
imp 126 7517
spec 219 5 1611
spec 7518 1 7519
+ 5 132
= 670 7521
imp 7522 89
all 7523
imp 7524 89
imp 7525 126
imp 887 7526
+ 5 369
= 174 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 113
imp 1131 7533
all 7534
spec 860 17 1611
spec 7535 5 7536
spec 7527 1 7537
mp 803 7538 1611
= 118 852
imp 7540 89
all 7541
imp 7542 89
= 670 132
imp 7544 89
all 7545
imp 7546 89
imp 640 6755
imp 7547 7548
= 567 17
imp 7550 89
all 7551
imp 7552 89
imp 113 6538
imp 7553 7554
all 7555
spec 130 6 1611
spec 7556 17 7557
spec 7549 42 7558
mp 865 7559 1611
spec 7541 1 1611
mp 6195 7561 7183
intro 7562
mp 7543 7560 7563
mp 856 7539 7564
mp 113 7520 7565
= 7 769
imp 7567 89
all 7568
imp 7569 89
= 174 7521
imp 7571 89
all 7572
imp 7573 89
imp 7574 113
imp 880 7575
spec 7535 1 7536
spec 7576 5 7577
+ 17 767
+ 132 770
= 7579 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 887 7587
= 5691 5888
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 1131 7595
all 7596
spec 815 17 1611
spec 7597 5 7598
spec 7588 1 7599
mp 803 7600 1611
mp 812 7578 7601
= 118 769
imp 7603 89
all 7604
imp 7605 89
imp 640 191
imp 6322 7607
+ 5 17
= 670 17
imp 7610 89
all 7611
imp 7612 89
imp 113 6755
imp 7613 7614
all 7615
spec 130 198 1611
spec 7616 17 7617
spec 7608 7609 7618
mp 428 7619 1611
= 18 7609
spec 7604 5 1611
spec 7181 5 7182
mp 7621 7622 7623
intro 7624
mp 7606 7620 7625
mp 7570 7602 7626
mp 209 7566 7627
intro 7628
intro 7629
intro 7630
gen 7631
gen 7632
gen 7633
mp 871 7516 7634
intro 7635
= 174 17
imp 7637 89
all 7638
imp 7639 89
spec 186 5 1611
+ 852 1
= 7642 17
imp 7643 89
all 7644
imp 7645 89
= 670 766
imp 7647 89
all 7648
imp 7649 89
+ 766 1
= 7651 5
imp 7652 89
all 7653
imp 7654 89
imp 7655 6755
imp 7650 7656
spec 7556 42 7557
spec 7657 5 7658
mp 856 7659 1611
imp 191 7655
imp 880 7661
+ 5337 1
= 7663 5
imp 7664 89
all 7665
imp 7666 89
imp 191 7667
imp 1131 7668
all 7669
spec 850 17 1611
spec 7670 1 7671
spec 7662 5 7672
mp 812 7673 7601
imp 277 428
spec 564 5 1611
spec 7675 1 7676
mp 205 7677 1611
mp 384 7674 7678
mp 7646 7660 7679
mp 7640 7641 7680
intro 7681
dne 7682
intro 7683
intro 7684
gen 7685
gen 7686
gen 7687
mp 861 7636 7688
intro 7689
= 25 173
imp 7691 89
all 7692
imp 7693 89
= 118 288
imp 7695 89
all 7696
imp 7697 89
imp 6755 126
imp 7698 7699
= 133 17
imp 7701 89
all 7702
imp 7703 89
imp 113 640
imp 7704 7705
all 7706
spec 130 5 1611
spec 7707 6 7708
spec 7700 1 7709
spec 107 5 1611
mp 7694 7710 7711
mp 191 7712 1611
= 5415 17
imp 7714 89
all 7715
imp 7716 89
= 164 17
imp 7718 89
all 7719
imp 7720 89
= 5415 140
imp 7722 89
all 7723
imp 7724 89
+ 132 369
+ 7726 1
= 7727 138
imp 7728 89
all 7729
imp 7730 89
= 139 5
imp 7732 89
all 7733
imp 7734 89
= 7727 5
imp 7736 89
all 7737
imp 7738 89
imp 7735 7739
imp 7731 7740
+ 369 517
+ 7742 1
= 7743 17
imp 7744 89
all 7745
imp 7746 89
= 7743 5
imp 7748 89
all 7749
imp 7750 89
imp 113 7751
imp 7747 7752
all 7753
spec 130 769 1611
spec 7754 25 7755
spec 7741 5 7756
= 118 117
imp 7758 89
all 7759
imp 7760 89
= 133 132
imp 7762 89
all 7763
imp 7764 89
= 4976 5
imp 7766 89
all 7767
imp 7768 89
= 7727 5418
imp 7770 89
all 7771
imp 7772 89
imp 7769 7773
imp 7765 7774
= 4976 369
imp 7776 89
all 7777
imp 7778 89
+ 5287 1
= 7780 480
imp 7781 89
all 7782
imp 7783 89
imp 113 7784
imp 7779 7785
all 7786
= 3239 117
imp 7788 89
all 7789
imp 7790 89
+ 5285 1
= 7792 140
imp 7793 89
all 7794
imp 7795 89
imp 113 7796
imp 7791 7797
all 7798
all 7799
spec 149 17 1611
spec 7800 17 7801
spec 7787 117 7802
spec 7775 1 7803
spec 97 17 1611
mp 7761 7804 7805
= 795 5
imp 7807 89
all 7808
imp 7809 89
= 770 5
imp 7811 89
all 7812
imp 7813 89
imp 197 7769
imp 7814 7815
spec 728 117 1611
spec 7816 1 7817
+ 138 770
= 779 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 7810
imp 7810 7826
imp 7828 89
imp 7827 7829
+ 5287 1088
= 1087 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 7814
imp 7814 7838
imp 7840 89
imp 7839 7841
imp 7842 89
+ 825 1618
= 3157 7844
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
= 1088 5
imp 7852 89
all 7853
imp 7854 89
imp 7851 7855
imp 7855 7851
imp 7857 89
imp 7856 7858
imp 7859 89
all 7860
spec 840 117 1611
spec 7861 17 7862
spec 7843 1 7863
mp 7827 1611 1611
intro 7865
intro 7866
mp 7830 7864 7867
intro 7868
dne 7869
= 1 140
refl 25
law 7872
subst 7871 25 5 1611 7873
subst 5581 5 25 7874 1611
mp 7826 7870 7875
mp 7810 7818 7876
mp 197 7877 1611
mp 640 7806 7878
mp 7725 7757 7879
= 140 1
imp 7881 7735
spec 115 25 1611
spec 7882 5 7883
mp 110 7884 1611
mp 7721 7880 7885
intro 7886
imp 6538 6377
spec 194 17 1611
spec 7888 5 7889
mp 7613 7890 1611
= 5952 1
= 5952 118
refl 5941
law 7894
subst 7893 0 1 6889 7895
subst 7892 25 5 1611 7896
= 1 5952
subst 7898 5941 17 5943 7895
subst 3040 5941 5 7897 7899
mp 37 7891 7900
intro 7901
mp 197 7887 7902
mp 7717 1611 7903
intro 7904
gen 7905
mp 112 7713 7906
intro 7907
dne 7908
intro 7909
intro 7910
gen 7911
gen 7912
gen 7913
mp 851 7690 7914
intro 7915
+ 0 795
= 804 7917
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
+ 0 770
= 7579 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 7810
spec 764 17 1611
spec 7933 1 7934
+ 825 793
+ 5952 795
= 7936 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
+ 769 767
+ 5941 770
= 7945 7946
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
= 872 7925
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7953 7960
+ 766 1086
+ 769 1088
= 7962 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
= 4770 5888
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7970 7977
all 7978
imp 5335 4671
all 7980
all 7981
spec 791 17 1611
spec 7982 1 7983
spec 7979 0 7984
spec 7961 5 7985
+ 4148 767
= 7987 873
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
+ 5 0
= 1 5941
add0 5
law 7997
refl 7995
law 7999
subst 7996 7995 5 7998 8000
refl 8
law 8002
spec 7588 8 7599
mp 833 8004 1611
subst 7587 8 8 8003 8005
subst 7994 5 7995 8001 8006
mp 7944 7986 8007
mp 7924 7935 8008
intro 8009
mp 834 1611 8010
= 7936 805
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
+ 4148 770
= 7579 8019
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 7994 8026
spec 7597 8 7598
spec 8027 5 8028
+ 132 0
+ 8030 770
= 7579 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 7960 7953
imp 7977 7970
all 8040
all 5336
all 8042
spec 820 17 1611
spec 8043 1 8044
spec 8041 0 8045
spec 8039 5 8046
imp 7810 7932
spec 823 17 1611
spec 8048 1 8049
mp 743 8050 1611
mp 7924 8047 8051
subst 8038 8 8 8003 8052
subst 7994 7995 5 7998 8053
mp 8018 8029 8054
intro 8055
mp 835 8011 8056
intro 8057
gen 8058
gen 8059
gen 8060
mp 841 7916 8061
intro 8062
= 794 7917
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
+ 17 6070
= 8071 755
imp 8072 89
all 8073
imp 8074 89
spec 8068 0 1611
+ 0 70
= 6004 8077
spec 8073 1 1611
= 8071 1
= 153 1
+ 0 153
= 1 8082
= 8082 1
+ 0 4787
spec 3 4787 1611
= 8082 2
refl 8077
law 8088
subst 8087 70 4787 4838 8089
subst 8084 8085 4787 8086 8090
subst 8083 8077 4787 8091 8089
subst 8081 4787 8077 8092 4838
= 1 153
refl 70
law 8095
subst 8094 70 5 1611 8096
subst 962 70 8077 8093 8097
= 8071 25
refl 6004
law 8100
subst 8099 6003 0 6076 8101
subst 8080 7995 5 7998 8102
subst 8080 5 8077 8098 8103
mp 8078 8079 8104
intro 8105
mp 8075 8076 8106
intro 8107
mp 8070 1611 8108
intro 8109
gen 8110
mp 724 1611 8111
intro 8112
dne 8113
intro 8114
gen 8115
gen 8116
mp 824 8063 8117
intro 8118
+ 5500 1086
+ 5394 1088
= 8120 8121
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
+ 132 517
+ 8129 1616
+ 7726 1618
= 8130 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
= 5523 8121
imp 8139 89
all 8140
imp 8141 89
spec 8136 5 1611
spec 8140 1 1611
= 5523 1
+ 17 779
+ 117 4766
= 8147 1
+ 17 780
+ 117 4770
= 8150 1
= 1 5427
= 5427 1
subst 8153 5393 5390 5426 5431
subst 8152 771 5390 8154 5430
= 8150 118
refl 8149
law 8157
subst 8156 780 4848 4911 8158
subst 8151 5397 5390 5407 8159
subst 8151 5390 771 8155 8160
= 8147 118
refl 8146
law 8163
subst 8162 779 780 1611 8164
subst 8148 8149 771 8161 8165
= 1 8147
subst 8162 779 4926 4986 8164
subst 8148 5503 5473 5508 8168
subst 8167 8146 5473 8169 8164
subst 8145 5499 5473 5522 5527
subst 8145 5473 8146 8170 8171
subst 8145 8146 771 8166 8172
mp 772 8144 8173
intro 8174
mp 8142 8143 8175
intro 8176
mp 8138 1611 8177
intro 8178
gen 8179
mp 783 1611 8180
intro 8181
dne 8182
mp 8128 1611 8183
intro 8184
gen 8185
mp 786 1611 8186
intro 8187
dne 8188
intro 8189
gen 8190
gen 8191
gen 8192
gen 8193
mp 821 8119 8194
intro 8195
= 872 7580
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
= 4770 5582
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
spec 8208 1 1611
= 796 794
spec 8198 5 1611
+ 132 4617
= 1 8214
refl 794
law 8216
subst 8215 794 796 1611 8217
mp 8212 8213 8218
intro 8219
mp 8200 8211 8220
intro 8221
mp 8210 1611 8222
intro 8223
gen 8224
mp 799 1611 8225
intro 8226
dne 8227
mp 8203 1611 8228
intro 8229
gen 8230
mp 802 1611 8231
intro 8232
dne 8233
intro 8234
gen 8235
gen 8236
gen 8237
mp 816 8196 8238
intro 8239
= 4766 1089
imp 8241 89
all 8242
imp 8243 89
spec 1624 5 1611
spec 8242 1 1611
= 8146 8149
+ 1 4766
+ 1 4770
= 8248 8249
= 4766 4770
imp 8250 8251
+ 1 7091
= 8253 13
= 7091 5
imp 8254 8255
all 8256
spec 46 779 1611
spec 8257 780 8258
spec 8252 17 8259
= 1 8150
subst 8261 8149 5390 8160 8158
subst 8153 5390 8149 8262 8154
subst 8145 771 8149 8263 1611
= 1 5523
subst 8265 768 5473 8171 5526
subst 8148 5473 768 8266 8169
subst 8148 768 8149 8264 8267
mp 8247 8260 8268
mp 781 8246 8269
intro 8270
mp 8244 8245 8271
intro 8272
mp 1626 1611 8273
intro 8274
gen 8275
mp 774 1611 8276
intro 8277
dne 8278
mp 1096 1611 8279
intro 8280
gen 8281
mp 777 1611 8282
intro 8283
dne 8284
intro 8285
gen 8286
gen 8287
gen 8288
gen 8289
mp 792 8240 8290
intro 8291
= 795 117
imp 8293 89
all 8294
imp 8295 89
+ 117 151
= 795 8297
imp 8298 89
all 8299
imp 8300 89
= 795 151
imp 8302 89
all 8303
imp 8304 89
= 770 5418
imp 8306 89
all 8307
imp 8308 89
= 770 132
imp 8310 89
all 8311
imp 8312 89
imp 8309 8313
imp 7814 8314
= 1088 18
imp 8316 89
all 8317
imp 8318 89
= 1088 17
imp 8320 89
all 8321
imp 8322 89
imp 8319 8323
imp 7855 8324
all 8325
spec 752 117 1611
spec 8326 17 8327
spec 8315 153 8328
= 153 153
spec 8303 5 1611
refl 153
law 8332
mp 8330 8331 8333
intro 8334
mp 8305 8329 8335
= 243 754
spec 8299 1 1611
= 793 1
= 1 8297
refl 754
law 8341
subst 8340 754 755 1611 8342
+ 0 793
= 1 8344
= 8344 1
+ 0 4814
spec 3 4814 1611
= 8344 2
spec 5085 1 5086
refl 755
law 8351
subst 8349 243 4814 8350 8352
subst 8346 8347 4814 8348 8353
subst 8345 755 4814 8354 8352
subst 8339 4814 755 8355 8350
subst 8339 755 754 8343 8356
mp 8337 8338 8357
intro 8358
mp 8301 8336 8359
mp 8296 1611 8360
intro 8361
gen 8362
mp 758 1611 8363
intro 8364
dne 8365
mp 247 1611 8366
intro 8367
gen 8368
mp 761 1611 8369
intro 8370
dne 8371
intro 8372
gen 8373
gen 8374
mp 765 8292 8375
intro 8376
= 243 7609
imp 8378 89
all 8379
imp 8380 89
= 795 17
imp 8382 89
all 8383
imp 8384 89
= 795 18
imp 8386 89
all 8387
imp 8388 89
imp 8389 7810
imp 8385 8390
= 770 17
imp 8392 89
all 8393
imp 8394 89
= 770 18
imp 8396 89
all 8397
imp 8398 89
imp 8399 7814
imp 8395 8400
all 8401
spec 747 17 1611
spec 8402 1 8403
spec 8391 5 8404
mp 743 8405 1611
spec 6195 1 6196
subst 7810 8 13 8407 1611
mp 8381 8406 8408
intro 8409
intro 8410
gen 8411
gen 8412
gen 8413
mp 753 8377 8414
intro 8415
= 795 825
imp 8417 89
all 8418
= 770 117
imp 8420 89
all 8421
imp 8422 89
+ 4148 1
= 8424 132
imp 8425 89
all 8426
imp 8427 89
spec 92 132 1611
subst 7855 0 17 6927 8429
intro 8430
= 118 0
imp 8432 89
all 8433
imp 8434 89
spec 734 17 1611
+ 0 132
= 5415 8437
imp 8438 89
all 8439
imp 8440 89
+ 0 5
= 5419 8442
imp 8443 89
all 8444
imp 8445 89
= 133 0
imp 8447 89
all 8448
imp 8449 89
imp 8446 8450
+ 480 1
= 8452 18
imp 8453 89
all 8454
imp 8455 89
= 4976 17
imp 8457 89
all 8458
imp 8459 89
imp 8456 8460
all 8461
spec 171 17 1611
spec 8462 0 8463
spec 8451 117 8464
= 8424 8437
imp 8466 89
all 8467
imp 8468 89
= 5415 4148
imp 8470 89
all 8471
imp 8472 89
= 7727 5237
imp 8474 89
all 8475
imp 8476 89
+ 5237 1
= 8478 5
imp 8479 89
all 8480
imp 8481 89
imp 8482 7739
imp 8477 8483
+ 0 117
spec 7754 825 7755
spec 8484 8485 8486
= 769 825
= 5394 1
imp 8489 7739
spec 115 769 1611
spec 8490 825 8491
= 1 4148
refl 825
law 8494
subst 8493 825 769 5434 8495
mp 8488 8492 8496
mp 8473 8487 8497
= 133 8437
imp 8499 89
all 8500
imp 8501 89
= 8478 369
imp 8503 89
all 8504
imp 8505 89
imp 7769 8482
imp 8506 8507
+ 517 369
+ 8509 1
= 8510 17
imp 8511 89
all 8512
imp 8513 89
= 8510 5
imp 8515 89
all 8516
imp 8517 89
imp 113 8518
imp 8514 8519
all 8520
spec 130 825 1611
spec 8521 117 8522
spec 8508 8485 8523
mp 8428 8524 1611
= 117 8485
imp 5807 7769
spec 115 117 1611
spec 8527 8485 8528
= 1 8437
spec 3 117 1611
refl 8485
law 8532
subst 8530 8485 117 8531 8533
mp 8526 8529 8534
mp 8502 8525 8535
mp 8469 8498 8536
mp 8441 8465 8537
mp 8435 8436 8538
mp 908 8431 8539
intro 8540
= 6355 132
imp 8542 89
all 8543
imp 8544 89
= 8424 767
imp 8546 89
all 8547
imp 8548 89
= 8478 4615
imp 8550 89
all 8551
imp 8552 89
+ 4615 1
= 8554 5
imp 8555 89
all 8556
imp 8557 89
imp 8558 8482
imp 8553 8559
spec 8521 795 8522
spec 8560 117 8561
= 825 795
= 4148 1
imp 8564 8482
spec 115 825 1611
spec 8565 795 8566
= 1 767
refl 795
law 8569
subst 8568 795 825 1611 8570
mp 8563 8567 8571
mp 8549 8562 8572
= 6124 132
imp 8574 89
all 8575
imp 8576 89
= 6355 4617
imp 8578 89
all 8579
imp 8580 89
= 8554 4793
imp 8582 89
all 8583
imp 8584 89
+ 4793 1
= 8586 5
imp 8587 89
all 8588
imp 8589 89
imp 8590 8558
imp 8585 8591
+ 7090 1
= 8593 17
imp 8594 89
all 8595
imp 8596 89
= 8593 5
imp 8598 89
all 8599
imp 8600 89
imp 113 8601
imp 8597 8602
all 8603
spec 130 795 1611
spec 8604 793 8605
spec 8592 117 8606
= 8554 1086
imp 8608 89
all 8609
imp 8610 89
imp 113 8611
imp 3243 8612
= 4415 524
imp 8614 89
all 8615
imp 8616 89
+ 4634 1
= 8618 1616
imp 8619 89
all 8620
imp 8621 89
imp 113 8622
imp 8617 8623
all 8624
= 4430 117
imp 8626 89
all 8627
imp 8628 89
+ 1317 1
= 8630 153
imp 8631 89
all 8632
imp 8633 89
imp 113 8634
imp 8629 8635
all 8636
all 8637
spec 162 132 1611
spec 8638 132 8639
spec 8625 1 8640
spec 8613 5 8641
spec 97 132 1611
mp 7779 8642 8643
imp 277 269
spec 211 5 1611
spec 8645 1 8646
mp 205 8647 1611
mp 209 8644 8648
mp 8581 8607 8649
= 793 117
= 4617 1
imp 8652 8590
spec 115 793 1611
spec 8653 117 8654
mp 8651 8655 1611
mp 8577 8650 8656
mp 8545 8573 8657
mp 8428 8541 8658
mp 8423 1611 8659
intro 8660
= 1088 132
imp 8662 89
all 8663
imp 8664 89
spec 8663 1 1611
= 7580 4148
= 5432 4903
= 1086 132
imp 8668 8669
+ 1 4634
= 8671 13
= 4634 5
imp 8672 8673
all 8674
spec 46 770 1611
spec 8675 117 8676
spec 8670 132 8677
= 1087 1
+ 4617 770
+ 4793 1086
= 8681 1
* 369 25
* 517 140
= 8684 1
= 8684 1088
refl 8683
law 8687
subst 8686 25 5 1611 8688
subst 8685 767 4148 1611 8689
= 1 8684
* 517 118
+ 4793 1088
= 8692 8693
* 524 8
+ 1616 1618
= 8695 8696
all 8697
spec 74 369 1611
spec 8698 17 8699
spec 8694 1 8700
subst 8691 8683 8680 8701 8688
subst 8682 8683 4148 8690 8702
= 1087 5432
= 1 4793
refl 4617
law 8706
subst 8705 4617 132 1611 8707
refl 7580
law 8709
subst 8704 132 4617 8708 8710
subst 8679 8680 4148 8703 8711
mp 8667 8678 8712
mp 8420 8666 8713
intro 8714
mp 8665 1611 8715
intro 8716
gen 8717
mp 112 1611 8718
intro 8719
dne 8720
mp 8423 1611 8721
intro 8722
mp 205 8661 8723
intro 8724
dne 8725
mp 8423 1611 8726
intro 8727
gen 8728
mp 8419 1611 8729
intro 8730
dne 8731
mp 8385 1611 8732
intro 8733
gen 8734
mp 246 1611 8735
intro 8736
dne 8737
intro 8738
intro 8739
gen 8740
gen 8741
gen 8742
mp 748 8416 8743
intro 8744
spec 219 1 1611
spec 218 0 8746
mp 733 8747 1611
mp 102 8748 6821
intro 8749
gen 8750
mp 735 8745 8751
intro 8752
= 6026 17
imp 8754 89
all 8755
imp 8756 89
= 118 153
imp 8758 89
all 8759
imp 8760 89
= 133 151
imp 8762 89
all 8763
imp 8764 89
= 152 5
imp 8766 89
all 8767
imp 8768 89
imp 8769 640
imp 8765 8770
imp 113 7769
imp 8460 8772
all 8773
spec 130 17 1611
spec 8774 70 8775
spec 8771 5 8776
= 133 793
imp 8778 89
all 8779
imp 8780 89
imp 234 8781
spec 264 17 1611
spec 8782 1 8783
mp 234 8784 6826
mp 8761 8777 8785
imp 8081 8769
spec 115 70 1611
spec 8787 5 8788
mp 722 8789 1611
mp 8757 8786 8790
intro 8791
= 153 243
subst 8793 1 0 1611 8096
subst 8081 6003 0 6076 8794
subst 962 70 0 8795 8097
mp 909 1611 8796
intro 8797
mp 197 8792 8798
mp 122 1611 8799
intro 8800
gen 8801
mp 724 1611 8802
intro 8803
dne 8804
intro 8805
intro 8806
gen 8807
gen 8808
mp 729 8753 8809
intro 8810
imp 368 273
imp 234 8812
all 8813
= 7780 5
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 8814 8819
imp 8820 89
imp 8821 89
imp 234 8822
imp 8823 89
imp 8824 89
all 8825
+ 517 117
+ 8827 1
= 8828 5
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 276 8833
imp 8834 89
imp 8835 89
imp 234 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
spec 286 118 1611
spec 8841 5 8842
* 568 5
s 8844
= 567 8845
imp 8846 89
all 8847
imp 8848 89
* 1 8845
+ 8850 132
= 17 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
imp 8849 8856
imp 8857 89
* 173 695
s 8859
= 7 8860
imp 8861 89
all 8862
imp 8863 89
* 1 8860
+ 8865 5
= 1196 8866
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 8864 8871
imp 8872 89
imp 8873 330
imp 5567 8874
all 8875
all 8876
imp 8877 89
imp 8858 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 704 655
imp 688 8887
all 8888
all 8889
imp 8890 89
all 8891
= 8 369
imp 8893 89
all 8894
imp 8895 89
imp 8896 273
imp 234 8897
all 8898
imp 8873 655
imp 5567 8900
all 8901
all 8902
imp 8903 89
all 8904
imp 8905 89
imp 6590 8906
imp 8899 8907
imp 234 8908
* 173 1196
s 8910
= 7 8911
imp 8912 89
all 8913
imp 8914 89
* 1 8911
+ 8916 5
= 1203 8917
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
imp 8915 8922
imp 8923 89
imp 8924 655
imp 516 8925
all 8926
all 8927
imp 8928 89
all 8929
imp 8930 89
imp 4427 8931
imp 276 8932
imp 234 8933
all 8934
= 1286 526
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 523 8940
imp 8941 89
imp 8942 655
imp 516 8943
all 8944
all 8945
imp 8946 89
all 8947
imp 8948 89
imp 4438 8949
imp 276 8950
imp 234 8951
all 8952
all 8953
spec 668 132 1611
spec 8954 117 8955
spec 8935 17 8956
spec 8909 1 8957
mp 234 8958 1611
mp 8814 8959 1611
= 4976 5287
imp 8961 89
all 8962
imp 8963 89
= 3239 8827
imp 8965 89
all 8966
imp 8967 89
imp 8832 6590
imp 8968 8969
= 4415 17
imp 8971 89
all 8972
imp 8973 89
imp 113 4427
imp 8974 8975
all 8976
spec 130 132 1611
spec 8977 5418 8978
spec 8970 1 8979
= 5418 5418
spec 8962 5 1611
refl 5418
law 8983
mp 8981 8982 8984
intro 8985
mp 8964 8980 8986
mp 8818 8987 1611
mp 7769 8960 8988
* 1228 5
s 8990
= 1403 8991
imp 8992 89
all 8993
imp 8994 89
* 1 8991
+ 8996 369
= 17 8997
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 8995 9002
imp 9003 89
imp 8924 330
imp 1700 9005
all 9006
all 9007
imp 9008 89
imp 9004 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
* 568 117
s 9018
= 567 9019
imp 9020 89
all 9021
imp 9022 89
* 1 9019
+ 9024 132
= 5 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 9023 9030
imp 9031 89
= 7 386
imp 9033 89
all 9034
imp 9035 89
* 1 386
+ 9037 5
= 132 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9036 9043
imp 9044 89
= 117 9038
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
imp 9036 9050
imp 9051 89
imp 9045 9052
imp 5567 9053
all 9054
all 9055
imp 9056 89
imp 9032 9057
imp 9058 89
imp 9059 89
all 9060
imp 8896 421
imp 234 9062
all 9063
imp 6594 502
imp 234 9065
all 9066
* 1228 132
s 9068
= 174 9069
imp 9070 89
all 9071
imp 9072 89
* 1 9069
+ 9074 17
= 5 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
imp 9073 9080
imp 9081 89
= 369 526
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 523 9087
imp 9088 89
imp 9089 540
imp 1700 9090
all 9091
all 9092
imp 9093 89
imp 9082 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 269 9099
imp 9067 9100
imp 498 9101
imp 269 373
imp 234 9103
all 9104
= 174 389
imp 9106 89
all 9107
imp 9108 89
* 1 389
+ 9110 17
= 5 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 9109 9116
imp 9117 89
= 517 697
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 694 9123
imp 9124 89
= 117 697
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 694 9130
imp 9131 89
imp 9125 9132
imp 516 9133
all 9134
all 9135
imp 9136 89
imp 9118 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 368 9142
imp 9105 9143
imp 364 9144
all 9145
spec 556 1 1611
spec 555 5 9147
spec 9146 117 9148
spec 9102 17 9149
mp 230 9150 1611
mp 9064 9151 1611
= 8828 17
imp 9153 89
all 9154
imp 9155 89
= 118 8827
imp 9157 89
all 9158
imp 9159 89
+ 524 132
= 133 9161
imp 9162 89
all 9163
imp 9164 89
+ 9161 1
= 9166 5
imp 9167 89
all 9168
imp 9169 89
imp 9170 640
imp 9165 9171
spec 8774 5287 8775
spec 9172 5 9173
= 5337 5287
spec 9158 369 1611
spec 7181 369 7182
mp 9175 9176 9177
intro 9178
mp 9160 9174 9179
mp 9156 9180 1611
mp 122 9152 9181
* 3172 5
s 9183
= 1922 9184
imp 9185 89
all 9186
imp 9187 89
* 1 9184
+ 9189 517
= 17 9190
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
imp 9188 9195
imp 9196 89
* 173 1203
s 9198
= 7 9199
imp 9200 89
all 9201
imp 9202 89
* 1 9199
+ 9204 5
= 1286 9205
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
imp 9203 9210
imp 9211 89
imp 9212 330
imp 1760 9213
all 9214
all 9215
imp 9216 89
imp 9197 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
spec 9223 1 1611
imp 8873 9052
imp 5567 9227
all 9228
all 9229
imp 9230 89
imp 9032 9231
imp 9232 89
spec 9012 17 1611
mp 9032 1611 1611
* 288 517
s 9236
= 7 9237
imp 9238 89
all 9239
imp 9240 89
* 1 9237
+ 9242 5
= 369 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9241 9248
imp 9249 89
= 132 9243
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 9241 9255
imp 9256 89
imp 9250 9257
imp 6386 9258
= 369 697
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 694 9264
imp 9265 89
imp 9125 9266
imp 1760 9267
all 9268
spec 9269 5 1611
spec 9259 1 9270
mp 5567 9271 1611
* 288 1196
s 9273
= 7 9274
imp 9275 89
all 9276
imp 9277 89
* 1 9274
+ 9279 5
= 1203 9280
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 9278 9285
imp 9286 89
imp 9287 9250
imp 6386 9288
imp 9212 9125
imp 1760 9290
all 9291
spec 9292 5 1611
spec 9289 1 9293
mp 5567 9294 1611
mp 8873 9295 1611
mp 9045 9272 9296
intro 9297
intro 9298
gen 9299
gen 9300
mp 9230 9235 9301
intro 9302
mp 9233 9234 9303
intro 9304
mp 9014 9226 9305
intro 9306
intro 9307
mp 9056 1611 1611
intro 9309
intro 9310
mp 9058 1611 9311
intro 9312
dne 9313
mp 9056 9308 9314
intro 9315
intro 9235
intro 9317
mp 9058 1611 9318
intro 9319
dne 9320
mp 9032 9316 9321
intro 9322
mp 9059 9323 1611
mp 9225 1611 9324
intro 9325
gen 9326
mp 9061 9182 9327
intro 9328
dne 9329
mp 9017 1611 9330
intro 9331
gen 9332
mp 8892 8989 9333
intro 9334
dne 9335
intro 9336
mp 8818 1611 1611
intro 9338
intro 9339
mp 8820 1611 9340
intro 9341
dne 9342
mp 8818 9337 9343
intro 9344
mp 8814 1611 1611
intro 9346
intro 9347
mp 8820 1611 9348
intro 9349
dne 9350
mp 8814 9345 9351
intro 9352
mp 8821 1611 1611
intro 9354
intro 9355
mp 8823 1611 9356
intro 9357
dne 9358
mp 8821 9353 9359
intro 9360
mp 234 1611 1611
intro 9362
intro 9363
mp 8823 1611 9364
intro 9365
dne 9366
mp 234 9361 9367
intro 9368
mp 8824 9369 1611
mp 8886 1611 9370
intro 9371
gen 9372
mp 8826 8843 9373
intro 9374
dne 9375
gen 9376
gen 9377
gen 9378
gen 9379
mp 721 8811 9380
intro 9381
imp 704 9052
imp 6322 9383
all 9384
all 9385
imp 9386 89
all 9387
imp 9388 89
imp 269 9389
all 9390
= 25 17
imp 9392 89
all 9393
imp 9394 89
spec 9390 5 1611
spec 97 5 1611
mp 9395 9396 9397
intro 9398
= 174 566
imp 9400 89
all 9401
imp 9402 89
imp 9403 9383
all 9404
all 9405
imp 9406 89
all 9407
imp 9408 89
imp 428 9409
imp 9390 9410
all 9411
= 2 17
imp 9413 89
all 9414
imp 9415 89
= 174 0
imp 9417 89
all 9418
imp 9419 89
imp 9420 656
all 9421
all 9422
imp 9423 89
all 9424
imp 9425 89
imp 9416 9426
ind 9390
= 517 9038
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
imp 9036 9433
imp 9434 89
= 0 323
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 312 9440
imp 9441 89
imp 9435 9442
imp 9420 9443
all 9444
all 9445
spec 9424 0 1611
= 670 0
imp 9448 89
all 9449
imp 9450 89
imp 102 6755
imp 9451 9452
spec 7556 0 7557
spec 9453 5 9454
mp 9420 9455 1611
spec 102 5 1611
mp 9416 9456 9457
mp 7640 7641 9458
intro 9459
dne 9460
intro 9461
intro 9462
gen 9463
gen 9464
mp 9446 9447 9465
intro 9466
intro 9467
mp 9427 9428 9468
mp 269 1611 1611
= 174 568
imp 9471 89
all 9472
imp 9473 89
imp 8873 540
imp 9474 9475
all 9476
all 9477
imp 9478 89
all 9479
imp 9480 89
= 524 9243
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9241 9486
imp 9487 89
imp 9488 89
all 9489
imp 704 89
all 9491
imp 9492 89
= 1196 323
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
imp 312 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
all 9503
spec 340 369 1611
spec 9504 132 9505
spec 9493 5 9506
= 174 1228
imp 9508 89
all 9509
imp 9510 89
imp 8924 9132
imp 9511 9512
all 9513
all 9514
imp 9515 89
all 9516
imp 9517 89
* 566 369
s 9519
= 174 9520
imp 9521 89
all 9522
imp 9523 89
* 1 9520
+ 9525 17
= 5 9526
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 9524 9531
imp 9532 89
imp 9266 9132
imp 688 9534
all 9535
all 9536
imp 9537 89
imp 9533 9538
imp 9539 89
imp 9540 89
all 9541
= 59 517
imp 9543 89
all 9544
imp 9545 89
imp 8896 9546
imp 234 9547
all 9548
* 568 517
s 9550
= 174 9551
imp 9552 89
all 9553
imp 9554 89
* 1 9551
+ 9556 17
= 5 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9555 9562
imp 9563 89
= 517 8866
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 8864 9569
imp 9570 89
= 117 8866
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 8864 9576
imp 9577 89
imp 9571 9578
imp 5567 9579
all 9580
all 9581
imp 9582 89
imp 9564 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 8896 9588
imp 9549 9589
imp 1060 9590
= 59 524
imp 9592 89
all 9593
imp 9594 89
imp 269 9595
imp 234 9596
all 9597
* 288 524
s 9599
= 174 9600
imp 9601 89
all 9602
imp 9603 89
* 1 9600
+ 9605 17
= 5 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 9604 9611
imp 9612 89
= 524 8917
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 8915 9618
imp 9619 89
= 117 8917
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 8915 9625
imp 9626 89
imp 9620 9627
imp 516 9628
all 9629
all 9630
imp 9631 89
imp 9613 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 6594 9637
imp 9598 9638
imp 1528 9639
all 9640
= 695 526
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 523 9646
imp 9647 89
imp 9648 540
imp 516 9649
all 9650
all 9651
imp 9652 89
imp 512 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 269 9658
imp 505 9659
imp 498 9660
all 9661
all 9662
spec 556 5 1611
spec 9663 117 9664
spec 9641 17 9665
spec 9591 1 9666
mp 364 9667 1611
imp 3156 9546
imp 234 9669
spec 9670 1 1611
mp 234 9671 1611
= 133 517
imp 9673 89
all 9674
imp 9675 89
= 25 369
imp 9677 89
all 9678
imp 9679 89
imp 7769 113
imp 9680 9681
spec 130 1 1611
spec 129 117 9683
spec 9682 369 9684
mp 368 9685 1611
mp 9676 9686 1611
mp 6594 9672 9687
intro 9688
intro 9689
gen 9690
mp 376 9668 9691
= 4415 132
imp 9693 89
all 9694
imp 9695 89
= 25 695
imp 9697 89
all 9698
imp 9699 89
imp 4438 113
imp 9700 9701
spec 129 517 9683
spec 9702 117 9703
* 566 524
s 9705
= 7 9706
imp 9707 89
all 9708
imp 9709 89
* 1 9706
+ 9711 5
= 695 9712
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 9710 9717
imp 9718 89
= 8 695
imp 9720 89
all 9721
imp 9722 89
imp 9719 9723
= 8 1196
imp 9725 89
all 9726
imp 9727 89
imp 8873 9728
all 9729
= 1203 323
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 312 9735
imp 9736 89
= 8 1203
imp 9738 89
all 9739
imp 9740 89
imp 9737 9741
all 9742
all 9743
spec 561 517 1611
spec 9744 369 9745
spec 9730 17 9746
spec 9724 1 9747
mp 9488 9748 1611
mp 3156 9704 9749
mp 9696 9750 1611
mp 368 9692 9751
= 174 3172
imp 9753 89
all 9754
imp 9755 89
imp 9212 9578
imp 9756 9757
all 9758
all 9759
imp 9760 89
all 9761
imp 9762 89
spec 9761 1 1611
= 5 369
imp 9765 89
* 288 695
s 9767
= 7 9768
imp 9769 89
all 9770
imp 9771 89
* 1 9768
+ 9773 5
= 517 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9772 9779
imp 9780 89
= 132 9774
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9772 9786
imp 9787 89
imp 9781 9788
imp 1641 9789
= 369 8917
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 8915 9795
imp 9796 89
imp 9620 9797
imp 1700 9798
all 9799
spec 9800 5 1611
spec 9790 1 9801
mp 688 9802 1611
imp 1295 9781
imp 1641 9804
* 173 1286
s 9806
= 7 9807
imp 9808 89
all 9809
imp 9810 89
* 1 9807
+ 9812 5
= 1263 9813
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
imp 9811 9818
imp 9819 89
imp 9820 9620
imp 1700 9821
all 9822
spec 9823 5 1611
spec 9805 1 9824
mp 688 9825 1611
mp 8924 9826 1611
mp 9266 9803 9827
intro 9828
= 25 517
imp 9830 89
all 9831
imp 9832 89
imp 963 6755
imp 126 9834
spec 215 5 1611
spec 9835 369 9836
= 670 6
imp 9838 89
all 9839
imp 9840 89
imp 9841 126
spec 257 5 1611
spec 9842 369 9843
mp 9511 9844 1611
mp 9833 9837 9845
mp 9766 9846 1611
mp 688 9829 9847
mp 9132 1611 9848
intro 9849
* 6 695
s 9851
= 174 9852
imp 9853 89
all 9854
imp 9855 89
* 1 9852
+ 9857 17
= 132 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9856 9863
imp 9864 89
subst 1001 5 369 1611 5921
= 7 1230
imp 9867 89
all 9868
imp 9869 89
+ 1235 5
= 1203 9871
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 9870 9876
imp 9877 89
= 132 3195
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 3193 9883
imp 9884 89
= 567 1230
imp 9886 89
all 9887
imp 9888 89
+ 1235 132
= 1203 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9889 9895
imp 9896 89
= 1403 3174
imp 9898 89
all 9899
imp 9900 89
+ 3179 369
= 1286 9902
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 9901 9907
imp 9908 89
= 7 3174
imp 9910 89
all 9911
imp 9912 89
+ 3179 5
= 1286 9914
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 9913 9919
imp 9920 89
imp 9921 5807
imp 9909 9922
= 7 3207
imp 9924 89
all 9925
imp 9926 89
+ 3212 5
= 1263 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9927 9933
imp 9934 89
imp 9935 109
imp 3220 9936
all 9937
spec 3377 369 3398
spec 9938 117 9939
spec 9923 1 9940
mp 9897 9941 1611
mp 9878 9942 1611
subst 9885 117 1 9943 1611
intro 9944
* 6 1203
s 9946
= 174 9947
imp 9948 89
all 9949
imp 9950 89
* 1 9947
+ 9952 17
= 1286 9953
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
imp 9951 9958
imp 9959 89
refl 369
law 9961
subst 6162 369 5 9866 9962
subst 9960 5 369 9963 1611
mp 9878 9945 9964
subst 9865 369 5 9866 9965
mp 9132 1611 9966
intro 9967
mp 9766 9850 9968
intro 9969
dne 9970
intro 9971
intro 9972
gen 9973
gen 9974
mp 9515 9764 9975
intro 9976
intro 9977
mp 9537 1611 1611
intro 9979
intro 9980
mp 9539 1611 9981
intro 9982
dne 9983
mp 9537 9978 9984
intro 9985
mp 9533 1611 1611
intro 9987
intro 9988
mp 9539 1611 9989
intro 9990
dne 9991
mp 9533 9986 9992
intro 9993
mp 9540 9994 1611
mp 9763 1611 9995
intro 9996
gen 9997
mp 9542 9752 9998
intro 9999
dne 10000
mp 9518 1611 10001
intro 10002
gen 10003
mp 9490 9507 10004
intro 10005
dne 10006
mp 9481 1611 10007
intro 10008
gen 10009
mp 9388 9470 10010
intro 10011
dne 10012
intro 10013
imp 191 113
imp 7694 10015
spec 129 198 9683
spec 10016 17 10017
spec 107 1 1611
mp 107 10018 10019
mp 428 10020 1611
mp 269 10014 10021
intro 10022
intro 10023
gen 10024
mp 9412 9469 10025
mp 9391 9399 10026
intro 10027
intro 10028
intro 10029
gen 10030
gen 10031
gen 10032
gen 10033
mp 669 9382 10034
intro 10035
+ 475 5
= 10037 369
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 621 10042
imp 10043 89
+ 475 17
= 10045 369
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 465 10050
imp 10051 89
= 670 9520
imp 10053 89
all 10054
imp 10055 89
* 9520 1
+ 10057 117
= 10058 517
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10056 10063
imp 10064 89
= 7 9520
imp 10066 89
all 10067
imp 10068 89
+ 10057 5
= 10070 517
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
imp 10069 10075
imp 10076 89
imp 10077 962
imp 10065 10078
* 9551 1
+ 10080 17
= 10081 524
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 9555 10086
imp 10087 89
= 7 9551
imp 10089 89
all 10090
imp 10091 89
+ 10080 5
= 10093 524
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
imp 10092 10098
imp 10099 89
imp 10100 109
imp 10088 10101
all 10102
= 592 695
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 591 10108
imp 10109 89
= 294 695
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 292 10115
imp 10116 89
imp 10117 109
imp 10110 10118
all 10119
all 10120
spec 611 132 1611
spec 10121 307 10122
spec 10103 5 10123
spec 10079 1 10124
+ 9525 5
= 517 10126
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 10069 10131
imp 10132 89
imp 10133 10077
* 519 1
+ 10135 5
= 10136 524
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 523 10141
imp 10142 89
imp 533 10143
all 10144
= 695 323
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
imp 312 10150
imp 10151 89
= 314 695
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 312 10157
imp 10158 89
imp 10152 10159
all 10160
all 10161
spec 616 132 1611
spec 10162 117 10163
spec 10145 17 10164
spec 10134 5 10165
mp 474 10166 1611
mp 10052 10125 10167
spec 10134 1 10165
mp 629 10169 1611
mp 10044 10168 10170
intro 10171
intro 10172
gen 10173
gen 10174
gen 10175
gen 10176
gen 10177
mp 636 10036 10178
intro 10179
mp 312 1611 1611
intro 10181
intro 10182
mp 329 1611 10183
intro 10184
dne 10185
mp 312 1611 10186
mp 327 1611 1611
intro 10188
intro 10189
mp 329 1611 10190
intro 10191
dne 10192
spec 10047 1 1611
* 433 5
+ 10195 17
= 10196 1
subst 1713 132 323 1611 6723
= 10196 42
= 475 466
spec 66 308 1611
spec 10200 1 10201
refl 314
law 10203
subst 10199 313 322 10202 10204
subst 10197 323 132 10198 10205
mp 315 10194 10206
intro 10207
mp 10049 1611 10208
intro 10209
gen 10210
mp 326 10193 10211
intro 10212
dne 10213
mp 318 10187 10214
intro 10215
intro 10216
gen 10217
gen 10218
gen 10219
gen 10220
mp 617 10180 10221
intro 10222
imp 578 89
all 10224
+ 573 17
= 574 10226
= 4903 5461
= 132 117
imp 10228 10229
spec 6715 17 6716
spec 10230 573 10231
* 568 17
+ 10233 132
= 10234 1
= 517 1
* 568 1
+ 10237 117
+ 10233 117
= 10238 10239
= 670 568
imp 10241 89
all 10242
imp 10243 89
= 567 1228
imp 10245 89
all 10246
imp 10247 89
+ 8844 117
= 10249 517
+ 10237 132
= 10251 517
imp 10252 209
imp 10250 10253
imp 10248 10254
= 1403 3172
imp 10256 89
all 10257
imp 10258 89
+ 8990 132
= 10260 524
* 1228 1
+ 10262 369
= 10263 524
imp 10264 209
imp 10261 10265
imp 10259 10266
all 10267
= 1922 3205
imp 10269 89
all 10270
imp 10271 89
+ 9183 369
= 10273 695
* 3172 1
+ 10275 17
= 10276 695
imp 10277 209
imp 10274 10278
imp 10272 10279
all 10280
all 10281
= 567 1404
imp 10283 89
all 10284
imp 10285 89
* 3205 5
+ 10287 117
= 10288 1196
* 3205 1
+ 10290 17
= 10291 1196
imp 10292 209
imp 10289 10293
imp 10286 10294
all 10295
all 10296
all 10297
all 6646
spec 586 369 1611
spec 10299 132 10300
spec 10298 17 10301
spec 10282 117 10302
spec 10268 1 10303
spec 10255 5 10304
mp 10244 10305 1611
mp 578 10306 1611
mp 575 10307 1611
mp 113 7520 10308
= 1403 1228
imp 10310 89
all 10311
imp 10312 89
= 10234 517
= 10238 517
imp 10315 269
imp 10314 10316
imp 10313 10317
= 1922 3172
imp 10319 89
all 10320
imp 10321 89
+ 8990 369
= 10323 524
+ 10262 132
= 10325 524
imp 10326 209
imp 10324 10327
imp 10322 10328
all 10329
= 3770 3205
imp 10331 89
all 10332
imp 10333 89
+ 9183 517
= 10335 695
imp 10336 10278
imp 10334 10337
all 10338
all 10339
spec 10298 117 10301
spec 10340 17 10341
spec 10330 5 10342
spec 10318 1 10343
mp 572 10344 1611
mp 575 10345 1611
mp 578 10346 1611
mp 209 10309 10347
subst 1001 5 1 10348 5921
subst 5808 1 5 10349 5817
refl 10226
law 10351
subst 10240 5 1 10350 10352
= 1 10249
refl 577
law 10355
subst 10354 577 369 1611 10356
subst 10236 577 10226 10353 10357
subst 10235 369 10226 10358 1611
mp 10227 10232 10359
mp 5828 1611 10360
intro 10361
gen 10362
mp 10225 1611 10363
intro 10364
dne 10365
mp 37 1611 10366
intro 10367
gen 10368
mp 595 1611 10369
intro 10370
dne 10371
intro 10372
mp 603 1611 1611
intro 10374
intro 10375
mp 605 1611 10376
intro 10377
dne 10378
mp 603 10373 10379
intro 10380
mp 292 1611 1611
intro 10382
intro 10383
mp 605 1611 10384
intro 10385
dne 10386
mp 292 10381 10387
intro 10388
mp 606 10389 1611
intro 10390
mp 596 1611 1611
intro 10392
intro 10393
mp 598 1611 10394
intro 10395
dne 10396
mp 596 10391 10397
intro 10398
intro 7005
intro 10400
mp 598 1611 10401
intro 10402
dne 10403
mp 591 10399 10404
intro 10405
mp 599 10406 1611
intro 10407
intro 10408
gen 10409
gen 10410
gen 10411
gen 10412
mp 612 10223 10413
intro 10414
s 10234
+ 10416 1
= 10417 10234
imp 10418 89
all 10419
imp 10420 89
spec 186 574 1611
+ 10249 1
= 10423 10234
imp 10424 89
all 10425
imp 10426 89
= 10417 10249
imp 10428 89
all 10429
imp 10430 89
* 1228 117
+ 10432 369
s 10433
+ 10434 1
* 1228 17
+ 10436 132
= 10435 10437
imp 10438 89
all 10439
imp 10440 89
+ 10437 1
= 10442 5
imp 10443 89
all 10444
imp 10445 89
= 10435 5
imp 10447 89
all 10448
imp 10449 89
imp 10446 10450
imp 10441 10451
* 3172 132
+ 10453 517
s 10454
+ 10455 1
= 10456 17
imp 10457 89
all 10458
imp 10459 89
= 10456 5
imp 10461 89
all 10462
imp 10463 89
imp 113 10464
imp 10460 10465
all 10466
s 574
spec 130 10468 1611
spec 10467 577 10469
spec 10452 574 10470
+ 10233 568
+ 10472 1
= 10473 10249
imp 10474 89
all 10475
imp 10476 89
= 10417 10472
imp 10478 89
all 10479
imp 10480 89
+ 10432 1228
= 10435 10482
imp 10483 89
all 10484
imp 10485 89
+ 10482 1
= 10487 5
imp 10488 89
all 10489
imp 10490 89
imp 10491 10450
imp 10486 10492
+ 573 566
spec 10467 10494 10469
spec 10493 577 10495
+ 10233 566
+ 10497 1
= 10498 10472
imp 10499 89
all 10500
imp 10501 89
= 10417 10497
imp 10503 89
all 10504
imp 10505 89
+ 10432 568
= 10435 10507
imp 10508 89
all 10509
imp 10510 89
+ 10507 1
= 10512 5
imp 10513 89
all 10514
imp 10515 89
imp 10516 10450
imp 10511 10517
+ 573 288
spec 10467 10519 10469
spec 10518 10494 10520
= 10468 10519
= 10416 1
imp 10523 10450
spec 115 10468 1611
spec 10524 10519 10525
= 1 10497
addS 573 117
law 10528
refl 10519
law 10530
subst 10527 10519 10468 10529 10531
mp 10522 10526 10532
mp 10506 10521 10533
+ 10233 1
= 10535 10233
imp 10536 89
all 10537
imp 10538 89
+ 10432 1
= 10540 10432
imp 10541 89
all 10542
imp 10543 89
+ 10432 5
= 10512 10545
imp 10546 89
all 10547
imp 10548 89
imp 6783 10549
imp 10544 10550
+ 10453 1
= 10552 10453
imp 10553 89
all 10554
imp 10555 89
+ 10453 17
+ 10557 1
+ 10453 5
= 10558 10559
imp 10560 89
all 10561
imp 10562 89
imp 113 10563
imp 10556 10564
all 10565
* 3205 369
+ 10567 1
= 10568 117
imp 10569 89
all 10570
imp 10571 89
+ 10567 17
+ 10573 1
= 10574 140
imp 10575 89
all 10576
imp 10577 89
imp 113 10578
imp 10572 10579
all 10580
all 10581
spec 149 573 1611
spec 10582 573 10583
spec 10566 288 10584
spec 10551 566 10585
spec 97 573 1611
mp 10539 10586 10587
mp 572 10588 1611
mp 10502 10534 10589
mp 10481 10496 10590
+ 8844 1
= 10592 10249
imp 10593 89
all 10594
imp 10595 89
= 10473 8844
imp 10597 89
all 10598
imp 10599 89
= 10487 10436
imp 10601 89
all 10602
imp 10603 89
+ 10436 1
= 10605 5
imp 10606 89
all 10607
imp 10608 89
imp 10609 10491
imp 10604 10610
+ 10453 3172
+ 10612 1
= 10613 17
imp 10614 89
all 10615
imp 10616 89
= 10613 5
imp 10618 89
all 10619
imp 10620 89
imp 113 10621
imp 10617 10622
all 10623
spec 130 10494 1611
spec 10624 576 10625
spec 10611 577 10626
* 568 173
+ 10628 1
= 10629 8844
imp 10630 89
all 10631
imp 10632 89
= 10473 10628
imp 10634 89
all 10635
imp 10636 89
* 1228 288
= 10487 10638
imp 10639 89
all 10640
imp 10641 89
+ 10638 1
= 10643 5
imp 10644 89
all 10645
imp 10646 89
imp 10647 10491
imp 10642 10648
* 566 6
spec 10624 10650 10625
spec 10649 576 10651
= 10494 10650
= 10472 1
imp 10654 10491
spec 115 10494 1611
spec 10655 10650 10656
= 1 10628
mulS 566 5
law 10659
refl 10650
law 10661
subst 10658 10650 10494 10660 10662
mp 10653 10657 10663
mp 10637 10652 10664
= 1403 568
imp 10666 89
all 10667
imp 10668 89
= 1922 1228
imp 10670 89
all 10671
imp 10672 89
= 10643 8990
imp 10674 89
all 10675
imp 10676 89
imp 6755 10677
imp 10673 10678
= 3770 3172
imp 10680 89
all 10681
imp 10682 89
* 3172 17
+ 10684 1
= 10685 9183
imp 10686 89
all 10687
imp 10688 89
imp 113 10689
imp 10683 10690
all 10691
+ 3205 1
= 10693 117
imp 10694 89
all 10695
imp 10696 89
* 3205 17
+ 10698 1
= 10699 153
imp 10700 89
all 10701
imp 10702 89
imp 113 10703
imp 10697 10704
all 10705
all 10706
spec 162 566 1611
spec 10707 566 10708
spec 10692 6 10709
spec 10679 1 10710
spec 97 566 1611
mp 10669 10711 10712
mp 191 10713 1611
mp 10633 10665 10714
mp 10600 10627 10715
= 577 577
spec 10594 17 1611
mp 10717 10718 10356
intro 10719
mp 10596 10716 10720
mp 10477 10591 10721
mp 10431 10471 10722
= 577 574
= 10249 1
imp 10725 10446
spec 115 577 1611
spec 10726 574 10727
= 1 10234
refl 574
law 10730
subst 10729 574 369 1611 10731
subst 10725 369 574 10732 1611
mp 10724 10728 10733
mp 10427 10723 10734
mp 10421 10422 10735
intro 10736
imp 209 89
spec 564 1 1611
spec 563 5 10739
mp 10738 10740 1611
mp 191 10737 10741
intro 10742
dne 10743
intro 10744
intro 10745
intro 10746
gen 10747
gen 10748
gen 10749
gen 10750
gen 10751
gen 10752
mp 587 10415 10753
intro 10754
imp 5808 89
spec 215 1 1611
spec 214 5 10757
mp 209 10758 8648
imp 962 126
spec 115 5 1611
spec 10760 1 10761
subst 5808 1 5 1611 5817
mp 109 10762 10763
mp 113 1611 10764
intro 10765
mp 10756 10759 10766
intro 10767
gen 10768
gen 10769
mp 565 10755 10770
intro 10771
+ 5 322
= 10773 132
spec 9678 322 1611
* 5 433
+ 17 10776
= 10777 1
spec 6195 322 6196
subst 10778 323 132 10198 10779
mp 10774 10775 10780
intro 10781
mp 9680 1611 10782
intro 10783
gen 10784
mp 326 10193 10785
intro 10786
dne 10787
intro 10788
gen 10789
gen 10790
gen 10791
gen 10792
mp 562 10772 10793
intro 10794
s 6670
* 10796 1
* 9520 17
s 10798
= 10797 10799
imp 10800 89
all 10801
imp 10802 89
imp 914 10803
all 10804
imp 10805 89
all 10806
imp 209 373
imp 234 10808
all 10809
* 6 517
s 10811
* 10812 1
* 9237 17
s 10814
= 10813 10815
imp 10816 89
all 10817
imp 10818 89
imp 428 10819
all 10820
imp 10821 89
all 10822
imp 10823 89
imp 10810 10824
imp 364 10825
spec 447 17 1611
spec 10826 5 10827
mp 498 10828 1611
mp 505 10829 1611
+ 9525 117
= 5 10831
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10056 10836
imp 10837 89
imp 704 9132
imp 688 10839
all 10840
all 10841
imp 10842 89
imp 10838 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
s 10195
* 432 369
+ 10850 17
* 10849 10851
+ 369 10852
= 10853 467
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 465 10858
imp 10859 89
* 9551 117
s 10861
* 9550 524
+ 10863 132
* 10862 10864
+ 524 10865
= 10866 526
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 523 10871
imp 10872 89
imp 533 10873
imp 516 10874
all 10875
all 10876
imp 10877 89
imp 10860 10878
imp 10879 89
s 313
* 307 132
+ 10882 5
* 10881 10883
+ 132 10884
spec 10846 10885 1611
= 25 432
imp 10887 89
all 10888
imp 10889 89
imp 126 9841
spec 180 5 1611
spec 10891 307 10892
= 133 432
imp 10894 89
all 10895
imp 10896 89
= 25 132
imp 10898 89
all 10899
imp 10900 89
imp 7769 126
imp 6582 10902
spec 7707 117 7708
spec 10903 307 10904
mp 10901 10905 1611
* 51 132
+ 10907 1
= 10908 432
imp 10909 89
all 10910
imp 10911 89
= 133 10907
imp 10913 89
all 10914
imp 10915 89
* 51 369
= 4976 10917
imp 10918 89
all 10919
imp 10920 89
+ 10917 1
= 10922 5
imp 10923 89
all 10924
imp 10925 89
imp 10926 7769
imp 10921 10927
= 3239 17
imp 10929 89
all 10930
imp 10931 89
imp 113 6590
imp 10932 10933
all 10934
* 51 117
spec 130 117 1611
spec 10935 10936 10937
spec 10928 307 10938
= 117 10936
spec 8527 10936 8528
= 1 10907
spec 56 117 1611
refl 10936
law 10944
subst 10942 10936 117 10943 10945
mp 10940 10941 10946
mp 10916 10939 10947
= 10922 573
imp 10949 89
all 10950
imp 10951 89
imp 7769 10952
imp 6534 10953
= 221 568
imp 10955 89
all 10956
imp 10957 89
* 51 17
+ 10959 1
= 10960 8844
imp 10961 89
all 10962
imp 10963 89
imp 113 10964
imp 10958 10965
all 10966
= 10960 153
imp 10968 89
all 10969
imp 10970 89
imp 113 10971
imp 498 10972
all 10973
all 10974
spec 162 51 1611
spec 10975 173 10976
spec 10967 117 10977
spec 10954 117 10978
spec 225 17 1611
mp 6530 10979 10980
spec 97 117 1611
mp 7765 10981 10982
mp 10912 10948 10983
mp 10897 10906 10984
mp 10890 10893 10985
mp 465 1611 10986
* 1 10883
+ 10988 132
* 10989 308
+ 10990 5
= 10885 10991
spec 10855 10989 1611
s 475
* 10994 10851
+ 369 10995
* 1 10851
+ 10997 369
* 10998 433
+ 10999 17
= 10996 11000
s 10057
* 9519 517
+ 11003 5
* 11002 11004
+ 517 11005
* 1 11004
+ 11007 517
* 11008 9520
+ 11009 5
= 11006 11010
all 11011
s 10080
* 9550 17
+ 11014 5
* 11013 11015
+ 17 11016
* 1 11015
+ 11018 17
* 11019 9551
+ 11020 5
= 11017 11021
all 11022
all 11023
spec 460 307 1611
spec 11024 132 11025
spec 11012 5 11026
spec 11001 1 11027
mp 10992 10993 11028
intro 11029
mp 10857 10987 11030
intro 11031
mp 10860 1611 11032
= 10135 10865
imp 11034 89
all 11035
imp 11036 89
= 695 9606
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 9604 11042
imp 11043 89
* 9600 1
= 11045 5
imp 11046 89
all 11047
imp 11048 89
+ 695 5
= 11050 9606
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 9604 11055
imp 11056 89
imp 11049 11057
imp 11044 11058
+ 11003 117
* 10799 11060
* 566 695
s 11062
= 174 11063
imp 11064 89
all 11065
imp 11066 89
* 1 11063
+ 11068 17
= 1196 11069
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11067 11074
imp 11075 89
* 11063 1
= 11077 5
imp 11078 89
all 11079
imp 11080 89
+ 1196 5
= 11082 11069
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 11067 11087
imp 11088 89
imp 11081 11089
imp 11076 11090
all 11091
= 174 9274
imp 11093 89
all 11094
imp 11095 89
+ 9279 17
= 1203 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11096 11102
imp 11103 89
* 9274 1
= 11105 5
imp 11106 89
all 11107
imp 11108 89
+ 1203 5
= 11110 11097
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 11096 11115
imp 11116 89
imp 11109 11117
imp 11104 11118
all 11119
all 11120
= 1286 467
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
imp 465 11126
imp 11127 89
+ 1286 5
= 11129 467
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 465 11134
imp 11135 89
imp 479 11136
imp 11128 11137
all 11138
all 11139
all 11140
spec 493 517 1611
spec 11141 369 11142
spec 11121 5 11143
spec 11092 1 11144
spec 11059 11061 11145
mp 533 11146 1611
= 10135 10862
imp 11148 89
all 11149
imp 11150 89
* 1245 132
s 11152
= 11045 11153
imp 11154 89
all 11155
imp 11156 89
* 11153 5
= 11045 11158
imp 11159 89
all 11160
imp 11161 89
imp 11157 11162
= 11077 17
imp 11164 89
all 11165
imp 11166 89
= 11077 69
imp 11168 89
all 11169
imp 11170 89
imp 11167 11171
all 11172
spec 254 10796 1611
spec 11173 10799 11174
spec 11163 11060 11175
* 6 524
s 11177
* 11178 1
= 11179 11153
imp 11180 89
all 11181
imp 11182 89
imp 1576 11183
spec 11184 5 1611
mp 516 11185 1611
mp 11151 11176 11186
mp 11037 11147 11187
intro 11188
intro 11189
gen 11190
gen 11191
mp 10877 11033 11192
intro 11193
mp 10880 10886 11194
intro 11195
mp 10848 1611 11196
intro 11197
gen 11198
mp 10807 10830 11199
intro 11200
dne 11201
intro 11202
intro 11203
intro 11204
gen 11205
gen 11206
gen 11207
gen 11208
mp 557 10795 11209
intro 11210
mp 465 1611 1611
intro 11212
intro 11213
mp 473 1611 11214
intro 11215
dne 11216
mp 465 1611 11217
mp 471 1611 1611
intro 11219
intro 11220
mp 473 1611 11221
intro 11222
dne 11223
= 5285 10831
imp 11225 89
all 11226
imp 11227 89
= 10057 17
imp 11229 89
all 11230
+ 524 117
+ 9556 132
= 11232 11233
imp 11234 89
all 11235
imp 11236 89
* 8 9520
+ 11238 117
= 5285 11239
spec 11235 8 1611
* 18 9551
+ 11242 132
= 5461 11243
* 5 9520
+ 11245 117
refl 517
law 11247
subst 3027 517 11246 1611 11248
* 17 9551
+ 11250 132
+ 11251 1
= 11252 11243
* 9551 5
= 1 11254
refl 10057
law 11256
subst 11255 10057 17 1611 11257
subst 974 17 10057 11258 3125
+ 11251 11254
= 11260 1
* 1 4742
* 5 4742
+ 4925 117
+ 11263 11264
+ 5 11265
+ 4803 11266
+ 11262 11267
+ 1 11268
= 1 11243
= 11243 1
+ 11263 4925
+ 5 11272
+ 4803 11273
+ 11262 11274
+ 1 11275
+ 11276 117
* 369 517
* 5 11278
* 17 11278
+ 11280 4928
+ 17 11281
+ 4805 11282
+ 11279 11283
+ 5 11284
+ 11285 132
= 11286 1
+ 11275 117
+ 1 11288
+ 11284 132
+ 5 11290
= 11291 8
= 11290 1
+ 11274 117
+ 11262 11294
+ 11283 132
+ 11279 11296
+ 11279 1
= 11297 11298
= 11296 1
+ 11273 117
+ 4803 11301
+ 11282 132
+ 4805 11303
= 11304 4888
= 11303 1
+ 11272 117
+ 5 11307
+ 11281 132
+ 17 11309
= 11310 25
+ 11281 1
+ 11280 4967
= 11312 11313
* 517 524
* 117 11315
+ 11316 5
+ 11317 1
+ 11316 8
= 11318 11319
all 11320
spec 23 11263 1611
spec 11321 4925 11322
spec 11314 117 11323
refl 11308
law 11325
subst 11311 11307 11265 11324 11326
+ 11282 1
+ 17 11312
= 11328 11329
+ 117 8
= 164 11331
all 11332
spec 23 5 1611
spec 11333 11272 11334
spec 11330 117 11335
subst 11306 11308 11266 11327 11336
refl 11302
law 11338
subst 11305 11301 11266 11337 11339
+ 11283 1
+ 4805 11328
= 11341 11342
spec 5456 11273 5457
spec 11343 117 11344
subst 11300 11302 11267 11340 11345
refl 11295
law 11347
subst 11299 11294 11267 11346 11348
+ 11284 1
+ 11279 11341
= 11350 11351
* 17 11315
+ 11353 5
+ 11354 1
+ 11353 8
= 11355 11356
all 11357
spec 23 11262 1611
spec 11358 11274 11359
spec 11352 117 11360
subst 11293 11295 11268 11349 11361
refl 11289
law 11363
subst 11292 11288 11268 11362 11364
+ 11285 1
+ 5 11350
= 11366 11367
spec 23 1 1611
spec 22 11275 11369
spec 11368 117 11370
subst 11287 11289 11269 11365 11371
= 11243 4903
= 11242 1
+ 4742 369
+ 51 11375
* 13 11376
+ 11278 517
+ 51 11378
* 7609 11379
= 11380 1
+ 11262 4803
+ 1 11382
+ 11383 11273
+ 11279 4805
+ 5 11385
+ 11386 11282
= 11387 1
+ 11382 11273
+ 1 11389
+ 11385 11282
+ 5 11391
= 11392 8
+ 11385 1
+ 11279 4888
= 11394 11395
spec 11358 4803 11359
spec 11396 11273 11397
refl 11390
law 11399
subst 11393 11389 11275 11398 11400
+ 11386 1
+ 5 11394
= 11402 11403
spec 22 11382 11369
spec 11404 11273 11405
subst 11388 11390 11276 11401 11406
* 1 11376
* 5 11376
+ 11408 11409
* 5 11379
* 17 11379
+ 11411 11412
= 11413 1
+ 11383 11409
+ 11386 11412
= 11416 11402
= 11412 1
* 5 51
* 5 11375
+ 11419 11420
* 17 51
* 17 11378
+ 11422 11423
= 11424 1
+ 5 11420
+ 17 11423
= 11427 25
+ 11278 1
* 17 11429
+ 11280 70
= 11430 11431
* 117 8
+ 153 243
= 11433 11434
all 11435
spec 74 5 1611
spec 11436 4742 11437
spec 11432 369 11438
refl 11426
law 11440
subst 11428 11420 11272 11439 11441
+ 1 11423
= 11424 11443
spec 53 5 1611
refl 11421
law 11446
subst 11444 11419 5 11445 11447
subst 11425 11426 11273 11442 11448
* 17 221
+ 11422 70
= 11450 11451
spec 11436 51 11437
spec 11452 11375 11453
subst 11418 11421 11273 11449 11454
refl 11415
law 11456
subst 11417 11409 11273 11455 11457
+ 1 11412
= 11413 11459
= 11411 1
* 1 11375
+ 52 11462
* 5 11378
+ 11419 11464
= 11465 1
+ 1 11462
+ 5 11464
= 11468 8
* 5 11429
+ 11279 59
= 11470 11471
spec 74 1 1611
spec 73 4742 11473
spec 11472 369 11474
refl 11467
law 11476
subst 11469 11462 11382 11475 11477
+ 1 11464
= 11465 11479
spec 53 1 1611
refl 11463
law 11482
subst 11480 52 1 11481 11483
subst 11466 11467 11383 11478 11484
* 5 221
+ 11419 59
= 11486 11487
spec 73 51 11473
spec 11488 11375 11489
subst 11461 11463 11383 11485 11490
refl 11410
law 11492
subst 11460 11408 11383 11491 11493
subst 11414 11415 11384 11458 11494
* 7609 1
+ 59 70
= 11496 11497
spec 80 1 1611
spec 79 5 11499
spec 11498 11376 11500
subst 11381 11410 11384 11495 11501
subst 11381 11384 11276 11407 11502
* 13 9520
* 7609 9551
= 11505 11496
= 9551 1
+ 11375 51
+ 11378 51
= 11509 1
+ 51 369
+ 4742 11511
+ 11278 221
+ 51 11429
= 11513 11514
+ 11315 8
+ 11315 1
+ 5 11517
= 11516 11518
all 11519
spec 34 4742 1611
spec 11520 51 11521
spec 11515 369 11522
+ 369 51
+ 4742 11524
+ 517 51
+ 11278 11526
= 11527 11429
spec 7253 51 7254
refl 11525
law 11530
subst 11528 11524 11511 11529 11531
+ 11378 1
+ 11278 3239
= 11533 11534
+ 11315 5
+ 11536 1
= 11537 11516
all 11538
spec 23 4742 1611
spec 11539 369 11540
spec 11535 51 11541
subst 11510 11525 11512 11532 11542
subst 11510 11512 11376 11523 11543
s 11375
= 1 11509
+ 11375 0
s 11547
+ 11378 0
s 11549
= 11550 198
add0 11375
law 11552
refl 11548
law 11554
subst 11551 11547 11375 11553 11555
addS 11375 0
law 11557
subst 11510 11548 11545 11556 11558
refl 11508
law 11560
subst 11546 11508 11545 11559 11561
= 9551 198
= 9550 1
+ 51 132
* 11565 369
* 11511 517
= 11567 1
+ 369 4742
spec 7253 4742 7254
+ 10917 4742
* 51 517
+ 11572 11278
+ 1 11278
= 11573 11574
spec 56 369 1611
refl 11571
law 11577
subst 11575 10917 369 11576 11578
* 11511 1
+ 55 770
= 11580 11581
+ 51 5
* 11583 1
+ 55 59
= 11584 11585
all 11586
spec 80 51 1611
spec 11587 132 11588
spec 11582 369 11589
subst 11568 11571 11569 11579 11590
subst 11568 11569 11375 11570 11591
= 9550 4796
= 568 1
+ 132 51
spec 4978 51 4979
= 1 11524
= 11524 1
s 8030
+ 369 0
s 11600
= 11601 198
add0 132
law 11603
refl 11599
law 11605
subst 11602 8030 132 11604 11606
addS 132 0
law 11608
subst 11598 11599 566 11607 11609
refl 11595
law 11611
subst 11597 11595 566 11610 11612
subst 11594 11595 11565 11596 11613
refl 9519
law 11615
subst 11593 566 11565 11614 11616
subst 11564 11566 11375 11592 11617
refl 9520
law 11619
subst 11563 9519 11375 11618 11620
subst 11507 11545 11508 11562 11621
subst 11507 11508 11376 11544 11622
refl 11504
law 11624
subst 11506 9520 11376 11623 11625
= 11242 9556
refl 11238
law 11628
subst 11627 8 13 8407 11629
subst 11374 11504 11377 11626 11630
subst 11374 11377 11276 11503 11631
refl 11239
law 11633
subst 11373 11238 11276 11632 11634
subst 11271 11277 11269 11372 11635
subst 11270 11239 11269 11636 11634
+ 11266 11383
+ 4928 132
+ 11280 11639
+ 17 11640
+ 11641 11386
= 11642 1
+ 4803 11265
+ 11262 11644
+ 1 11645
+ 5 11646
+ 4805 11640
+ 11279 11648
+ 5 11649
+ 17 11650
= 11651 1
+ 5 11645
+ 1 11653
+ 17 11649
+ 5 11655
= 11656 8
= 11655 1
+ 5 11644
+ 11262 11659
+ 17 11648
+ 11279 11661
= 11662 11298
+ 17 4888
+ 4805 25
= 11664 11665
+ 5 118
= 11331 11667
all 11668
spec 34 5 1611
spec 11669 4803 11670
spec 11666 11265 11671
refl 11660
law 11673
subst 11663 11659 11267 11672 11674
+ 17 11298
+ 11279 25
= 11676 11677
spec 11669 11262 11670
spec 11678 11644 11679
subst 11658 11660 11268 11675 11680
refl 11654
law 11682
subst 11657 11653 11268 11681 11683
spec 11669 1 11670
spec 32 11645 11685
subst 11652 11654 11269 11684 11686
+ 11265 11383
+ 5 11688
+ 11640 11386
+ 17 11690
= 11691 25
= 11690 1
+ 4803 11264
+ 11262 11694
+ 1 11695
+ 11263 11696
+ 4805 11639
+ 11279 11698
+ 5 11699
+ 11280 11700
= 11701 1
+ 11263 11695
+ 1 11703
+ 11280 11699
+ 5 11705
= 11706 8
= 11705 1
+ 11263 11694
+ 11262 11709
+ 11280 11698
+ 11279 11711
= 11712 11298
+ 11280 4888
+ 11280 1
+ 4805 11715
= 11714 11716
+ 11316 1
+ 5 11718
= 11319 11719
all 11720
spec 34 11263 1611
spec 11721 4803 11722
spec 11717 11264 11723
refl 11710
law 11725
subst 11713 11709 11644 11724 11726
+ 11280 11298
+ 11279 11715
= 11728 11729
spec 11721 11262 11722
spec 11730 11694 11731
subst 11708 11710 11645 11727 11732
refl 11704
law 11734
subst 11707 11703 11645 11733 11735
+ 11280 8
+ 5 11715
= 11737 11738
spec 11721 1 11722
spec 11739 11695 11740
subst 11702 11704 11646 11736 11741
+ 11264 11383
+ 11263 11743
+ 11639 11386
+ 11280 11745
= 11746 11715
= 11745 1
+ 11262 4848
+ 1 11749
+ 4925 11750
+ 11279 4850
+ 5 11752
+ 4928 11753
= 11754 1
+ 4925 11749
+ 1 11756
+ 4928 11752
+ 5 11758
= 11759 8
= 11758 1
+ 4925 4848
+ 11262 11762
+ 4928 4850
+ 11279 11764
= 11765 11298
+ 4928 4888
+ 4805 4967
= 11767 11768
+ 5173 1
+ 5 11770
= 5489 11771
all 11772
spec 34 4925 1611
spec 11773 4803 11774
spec 11769 117 11775
refl 11763
law 11777
subst 11766 11762 11694 11776 11778
+ 4928 11298
+ 11279 4967
= 11780 11781
spec 11773 11262 11774
spec 11782 4848 11783
subst 11761 11763 11695 11779 11784
refl 11757
law 11786
subst 11760 11756 11695 11785 11787
+ 4928 8
+ 5 4967
= 11789 11790
spec 11773 1 11774
spec 11791 11749 11792
subst 11755 11757 11696 11788 11793
+ 117 11383
+ 4925 11795
+ 132 11386
+ 4928 11797
= 11798 4967
= 11797 1
+ 117 11382
+ 1 11801
+ 132 11385
+ 5 11803
= 11804 8
= 11803 1
+ 11262 4902
+ 11279 5409
= 11808 11298
refl 11807
law 11810
subst 11809 4902 4848 4906 11811
+ 132 11298
+ 11279 133
= 11813 11814
+ 369 8
+ 5 4976
= 11816 11817
all 11818
spec 34 117 1611
spec 11819 11262 11820
spec 11815 4803 11821
subst 11806 11807 11749 11812 11822
refl 11802
law 11824
subst 11805 11801 11749 11823 11825
spec 11819 1 11820
spec 5403 11382 11827
subst 11800 11802 11750 11826 11828
refl 11796
law 11830
subst 11799 11795 11750 11829 11831
+ 11639 1
+ 4928 133
= 11833 11834
spec 5491 117 5492
spec 11835 11383 11836
subst 11748 11796 11751 11832 11837
subst 11748 11751 11696 11794 11838
refl 11744
law 11840
subst 11747 11743 11696 11839 11841
+ 11640 1
+ 11280 11833
= 11843 11844
spec 11321 11264 11322
spec 11845 11383 11846
subst 11693 11744 11697 11842 11847
subst 11693 11697 11646 11742 11848
refl 11689
law 11850
subst 11692 11688 11646 11849 11851
+ 11641 1
+ 17 11843
= 11853 11854
spec 11333 11265 11334
spec 11855 11383 11856
subst 11643 11689 11647 11852 11857
subst 11643 11647 11269 11687 11858
+ 11266 10057
+ 11641 11254
= 11861 11853
= 11254 1
* 11376 1
* 11379 5
= 11865 1
* 11375 1
+ 55 11867
* 51 5
* 11378 5
+ 11869 11870
= 11871 1
+ 1 11867
+ 5 11870
= 11874 8
= 11870 1
* 4742 1
+ 11877 770
* 11278 5
+ 11879 1086
= 11880 1
+ 11262 770
+ 11279 1086
= 11883 11298
refl 11882
law 11885
subst 11884 770 4803 4816 11886
= 11880 5432
= 11879 1
* 132 4803
* 369 4805
= 11891 1
* 5084 369
* 4925 1
* 5 770
= 11894 11895
spec 85 132 4809
spec 11896 369 11897
* 795 369
* 767 517
= 11900 4796
spec 5156 1 5157
refl 11899
law 11903
subst 11901 795 5084 11902 11904
= 1 11900
* 767 1
* 369 59
= 11907 11908
all 4823
spec 86 132 1611
spec 11910 1 11911
spec 11909 369 11912
subst 11906 11899 11890 11913 11904
subst 11892 11899 11893 11905 11914
subst 11892 11893 11262 11898 11915
* 132 770
* 369 1086
= 11918 770
refl 11917
law 11920
subst 11919 770 4803 4816 11921
* 11278 1
* 369 1088
= 11923 11924
spec 11910 369 11911
spec 11925 1 11926
subst 11889 11917 11890 11922 11927
subst 11889 11890 11262 11916 11928
refl 11878
law 11930
subst 11888 11877 11262 11929 11931
subst 11881 11882 11382 11887 11932
* 11378 1
+ 11923 1088
= 11934 11935
* 11536 1
* 11315 1
+ 11938 59
= 11937 11939
all 11940
spec 80 4742 1611
spec 11941 369 11942
spec 11936 1 11943
subst 11876 11878 11382 11933 11944
refl 11873
law 11946
subst 11875 11867 11382 11945 11947
+ 1 11870
= 11871 11949
spec 56 1 1611
refl 11868
law 11952
subst 11950 55 1 11951 11953
subst 11872 11873 11383 11948 11954
* 11379 1
+ 55 11934
= 11956 11957
spec 11587 11375 11588
spec 11958 1 11959
subst 11866 11868 11383 11955 11960
= 11254 64
subst 11962 9520 11376 11623 11257
subst 11863 11864 11383 11961 11963
refl 11860
law 11965
subst 11862 10057 11383 11964 11966
+ 1 11254
= 11260 11968
= 11251 1
= 11251 4903
= 11250 1
= 11250 70
refl 11245
law 11974
subst 11973 9520 11376 11623 11975
subst 11972 11409 11273 11455 11976
refl 11246
law 11978
subst 11971 11245 11273 11977 11979
subst 11970 11301 11266 11337 11980
+ 11246 10057
refl 11982
law 11983
subst 11969 11246 11266 11981 11984
subst 11261 11860 11638 11967 11985
subst 11261 11638 11269 11859 11986
subst 11261 11269 11239 11637 11987
subst 11253 10057 17 11259 11988
subst 11244 11246 517 11249 11989
mp 11240 11241 11990
intro 11991
mp 11237 1611 11992
intro 11993
gen 11994
mp 11231 1611 11995
intro 11996
dne 11997
mp 11228 1611 11998
intro 11999
gen 12000
mp 470 11224 12001
intro 12002
dne 12003
mp 484 11218 12004
intro 12005
intro 12006
intro 12007
gen 12008
gen 12009
gen 12010
gen 12011
gen 12012
mp 494 11211 12013
intro 12014
* 671 947
+ 117 12016
= 12017 1
* 1 4789
* 1 1165
* 117 117
* 17 12021
* 1 12022
+ 17 1165
+ 5 12024
+ 12023 12025
+ 12020 12026
+ 12019 12027
+ 64 12028
* 5 947
+ 12030 117
* 12031 566
+ 12032 17
= 1 12033
= 12033 1
+ 12023 12024
+ 12020 12036
+ 12019 12037
+ 64 12038
+ 12039 5
* 5 1163
* 5 4731
* 132 132
* 117 12043
* 5 12044
+ 117 4731
+ 12045 12046
+ 12042 12047
+ 12041 12048
+ 4939 12049
+ 12050 17
= 12051 1
+ 12038 5
+ 64 12053
+ 12049 17
+ 4939 12055
+ 4939 1
= 12056 12057
= 12055 1
+ 12037 5
+ 12019 12060
+ 12048 17
+ 12041 12062
+ 12041 1
= 12063 12064
= 12062 1
+ 12036 5
+ 12020 12067
+ 12047 17
+ 12042 12069
+ 12042 1
= 12070 12071
= 12069 1
+ 12024 5
+ 12023 12074
+ 12046 17
+ 12045 12076
+ 12045 1
= 12077 12078
= 12076 1
+ 5 1165
+ 17 12081
+ 117 25
+ 17 118
= 12083 12084
spec 5404 5 5405
spec 12085 1165 12086
+ 1165 5
+ 17 12088
+ 4731 17
+ 117 12090
= 12091 118
spec 4782 5 4783
refl 12089
law 12094
subst 12092 12088 12081 12093 12095
+ 12046 1
+ 117 4780
= 12097 12098
spec 5421 1165 5422
spec 12099 5 12100
subst 12080 12089 12082 12096 12101
subst 12080 12082 12025 12087 12102
refl 12075
law 12104
subst 12079 12074 12025 12103 12105
+ 12047 1
+ 12045 12097
= 12107 12108
* 369 369
* 132 12110
* 17 12111
+ 12112 5
+ 12113 1
+ 12112 8
= 12114 12115
all 12116
spec 23 12023 1611
spec 12117 12024 12118
spec 12109 5 12119
subst 12073 12075 12026 12106 12120
refl 12068
law 12122
subst 12072 12067 12026 12121 12123
+ 12048 1
+ 12042 12107
= 12125 12126
* 17 4742
+ 12128 5
+ 12129 1
+ 12128 8
= 12130 12131
all 12132
spec 23 12020 1611
spec 12133 12036 12134
spec 12127 5 12135
subst 12066 12068 12027 12124 12136
refl 12061
law 12138
subst 12065 12060 12027 12137 12139
+ 12049 1
+ 12041 12125
= 12141 12142
* 17 4729
+ 12144 5
+ 12145 1
+ 12144 8
= 12146 12147
all 12148
spec 23 12019 1611
spec 12149 12037 12150
spec 12143 5 12151
subst 12059 12061 12028 12140 12152
refl 12054
law 12154
subst 12058 12053 12028 12153 12155
+ 12050 1
+ 4939 12141
= 12157 12158
+ 12088 1
+ 1165 8
= 12160 12161
all 12162
spec 23 64 1611
spec 12163 12038 12164
spec 12159 5 12165
subst 12052 12054 12029 12156 12166
= 12033 42
= 12032 1
+ 12020 17
+ 64 12170
+ 51 117
* 12171 12172
+ 12042 117
+ 4939 12174
* 12175 11565
= 12176 1
+ 64 12019
+ 12178 12037
+ 4939 12041
+ 12180 1
+ 4939 12064
= 12181 12182
spec 12163 12019 12164
spec 12183 12037 12184
* 64 12172
* 12170 12172
+ 12186 12187
* 4939 11565
* 12174 11565
+ 12189 12190
= 12191 1
+ 12178 12187
+ 12180 12190
= 12194 12181
= 12190 1
+ 12020 12023
+ 12197 12024
+ 12042 12045
+ 12199 1
+ 12042 12078
= 12200 12201
spec 12133 12023 12134
spec 12202 12024 12203
* 12020 12172
* 17 12172
+ 12205 12206
* 12042 11565
* 117 11565
+ 12208 12209
= 12210 1
+ 12197 12206
+ 12199 12209
= 12213 12200
= 12209 1
+ 11422 1165
* 117 51
+ 12217 4731
= 12218 4781
spec 53 17 1611
refl 12216
law 12221
subst 12219 11422 17 12220 12222
* 117 221
+ 12217 243
= 12224 12225
spec 4895 51 4896
spec 12226 117 12227
subst 12215 12216 12024 12223 12228
refl 12212
law 12230
subst 12214 12206 12024 12229 12231
+ 1 12209
= 12210 12233
= 12208 1
* 12020 51
* 12020 117
+ 12236 12237
* 12042 51
* 12042 132
+ 12239 12240
= 12241 1
+ 12020 12237
+ 12042 12240
= 12244 12071
= 12240 1
* 1165 117
* 1 12247
* 4731 132
* 5 12249
= 12250 59
* 4731 1
* 117 795
= 12252 12253
spec 4878 117 4879
spec 12254 117 12255
refl 12248
law 12257
subst 12251 12247 12022 12256 12258
* 12042 1
* 5 12252
= 12260 12261
spec 85 1165 4809
spec 12262 117 12263
subst 12246 12248 12023 12259 12264
refl 12243
law 12266
subst 12245 12237 12023 12265 12267
+ 1 12240
= 12241 12269
spec 53 12020 1611
refl 12238
law 12272
subst 12270 12236 12020 12271 12273
subst 12242 12243 12197 12268 12274
* 12042 221
+ 12239 12260
= 12276 12277
* 12128 8
* 12128 5
* 12128 1
+ 12280 12281
= 12279 12282
all 12283
spec 74 12020 1611
spec 12284 51 12285
spec 12278 117 12286
subst 12235 12238 12197 12275 12287
refl 12207
law 12289
subst 12234 12205 12197 12288 12290
subst 12211 12212 12198 12232 12291
* 12174 1
+ 12260 243
= 12293 12294
* 12129 1
+ 12281 59
= 12296 12297
all 12298
spec 80 12020 1611
spec 12299 17 12300
spec 12295 12172 12301
subst 12196 12207 12198 12292 12302
subst 12196 12198 12037 12204 12303
refl 12193
law 12305
subst 12195 12187 12037 12304 12306
+ 1 12190
= 12191 12308
= 12189 1
* 64 51
* 64 117
+ 12311 12312
* 4939 51
* 4939 132
+ 12314 12315
= 12316 1
+ 64 12312
+ 4939 12315
= 12319 12057
* 4939 1
* 5 70
= 12321 12322
spec 85 5 4809
spec 12323 117 12324
refl 12318
law 12326
subst 12320 12312 12019 12325 12327
+ 1 12315
= 12316 12329
spec 53 64 1611
refl 12313
law 12332
subst 12330 12311 64 12331 12333
subst 12317 12318 12178 12328 12334
* 4939 221
+ 12314 12321
= 12336 12337
* 1165 8
* 1165 5
+ 12340 4941
= 12339 12341
all 12342
spec 74 64 1611
spec 12343 51 12344
spec 12338 117 12345
subst 12310 12313 12178 12335 12346
refl 12188
law 12348
subst 12309 12186 12178 12347 12349
subst 12192 12193 12179 12307 12350
* 12175 1
+ 12321 12293
= 12352 12353
* 12088 1
+ 4941 59
= 12355 12356
all 12357
spec 80 64 1611
spec 12358 12170 12359
spec 12354 12172 12360
subst 12177 12188 12179 12351 12361
subst 12177 12179 12039 12185 12362
* 12171 288
* 12175 566
= 12365 12352
= 566 1
+ 117 51
spec 4904 51 4905
= 1 11595
= 11595 1
s 5952
= 11599 198
refl 12372
law 12374
subst 12373 5952 117 5954 12375
addS 117 0
law 12377
subst 12371 12372 288 12376 12378
refl 12368
law 12380
subst 12370 12368 288 12379 12381
subst 12367 12368 12172 12369 12382
refl 12364
law 12384
subst 12366 288 12172 12383 12385
* 1 566
= 12032 12387
= 12031 1
+ 64 12020
+ 12390 17
+ 4939 12042
+ 12392 1
+ 4939 12071
= 12393 12394
spec 12163 12020 12164
spec 12395 17 12396
= 12031 5461
= 12030 1
* 1 12081
* 5 25
+ 4939 59
= 12401 12402
spec 73 5 11473
spec 12403 1165 12404
= 12030 59
= 947 1
= 947 42
refl 450
law 12409
subst 12408 353 1165 5087 12410
subst 12407 12088 12081 12093 12411
refl 453
law 12413
subst 12406 450 12081 12412 12414
subst 12399 12400 12390 12405 12415
refl 454
law 12417
subst 12398 453 12390 12416 12418
subst 12389 12391 12171 12397 12419
refl 455
law 12421
subst 12388 454 12171 12420 12422
subst 12169 12364 12173 12386 12423
subst 12169 12173 12039 12363 12424
refl 456
law 12426
subst 12168 455 12039 12425 12427
subst 12035 12040 12029 12167 12428
subst 12034 456 12029 12429 12427
+ 12023 12081
+ 12020 12431
+ 12019 12432
+ 64 12433
+ 17 12434
+ 17 4731
+ 12045 12436
+ 12042 12437
+ 12041 12438
+ 4939 12439
+ 117 12440
= 12441 1
+ 17 12433
+ 64 12443
+ 117 12439
+ 4939 12445
= 12446 12057
= 12445 1
+ 17 12432
+ 12019 12449
+ 117 12438
+ 12041 12451
= 12452 12064
= 12451 1
+ 17 12431
+ 12020 12455
+ 117 12437
+ 12042 12457
= 12458 12071
= 12457 1
+ 12023 12082
+ 117 12436
+ 12045 12462
= 12463 12078
refl 12461
law 12465
subst 12464 12082 12025 12087 12466
+ 117 12078
+ 12045 118
= 12468 12469
spec 5404 12023 5405
spec 12470 12081 12471
subst 12460 12461 12026 12467 12472
refl 12456
law 12474
subst 12459 12455 12026 12473 12475
+ 117 12071
+ 12042 118
= 12477 12478
spec 5404 12020 5405
spec 12479 12431 12480
subst 12454 12456 12027 12476 12481
refl 12450
law 12483
subst 12453 12449 12027 12482 12484
+ 117 12064
+ 12041 118
= 12486 12487
spec 5404 12019 5405
spec 12488 12432 12489
subst 12448 12450 12028 12485 12490
refl 12444
law 12492
subst 12447 12443 12028 12491 12493
+ 117 12057
+ 4939 118
= 12495 12496
spec 5404 64 5405
spec 12497 12433 12498
subst 12442 12444 12029 12494 12499
= 12017 118
= 12016 1
+ 1 4814
+ 51 12503
* 12504 12081
* 5 132
+ 5 12506
+ 51 12507
* 12508 12436
= 12509 1
+ 12019 12197
+ 64 12511
+ 12081 12512
+ 12041 12199
+ 4939 12514
+ 12436 12515
= 12516 1
+ 12023 1165
+ 12020 12518
+ 12019 12519
+ 64 12520
+ 5 12521
+ 12045 4731
+ 12042 12523
+ 12041 12524
+ 4939 12525
+ 17 12526
= 12527 1
+ 5 12520
+ 64 12529
+ 17 12525
+ 4939 12531
= 12532 12057
= 12531 1
+ 5 12519
+ 12019 12535
+ 17 12524
+ 12041 12537
= 12538 12064
= 12537 1
+ 5 12518
+ 12020 12541
+ 17 12523
+ 12042 12543
= 12544 12071
+ 17 12078
+ 12045 25
= 12546 12547
spec 11669 12023 11670
spec 12548 1165 12549
refl 12542
law 12551
subst 12545 12541 12431 12550 12552
+ 17 12071
+ 12042 25
= 12554 12555
spec 11669 12020 11670
spec 12556 12518 12557
subst 12540 12542 12432 12553 12558
refl 12536
law 12560
subst 12539 12535 12432 12559 12561
+ 17 12064
+ 12041 25
= 12563 12564
spec 11669 12019 11670
spec 12565 12519 12566
subst 12534 12536 12433 12562 12567
refl 12530
law 12569
subst 12533 12529 12433 12568 12570
+ 17 12057
+ 4939 25
= 12572 12573
spec 11669 64 11670
spec 12574 12520 12575
subst 12528 12530 12434 12571 12576
+ 1165 12512
+ 5 12578
+ 4731 12515
+ 17 12580
= 12581 25
= 12580 1
+ 1165 12511
+ 64 12584
+ 4731 12514
+ 4939 12586
= 12587 12057
= 12586 1
+ 1165 12197
+ 12019 12590
+ 4731 12199
+ 12041 12592
= 12593 12064
= 12592 1
+ 1165 12023
+ 12020 12596
+ 4731 12045
+ 12042 12598
= 12599 12071
spec 4782 12023 4783
refl 12597
law 12602
subst 12600 12596 12518 12601 12603
+ 4731 12071
+ 12042 4780
= 12605 12606
+ 4742 8
+ 4742 1
+ 5 12609
= 12608 12610
all 12611
spec 34 1165 1611
spec 12612 12020 12613
spec 12607 12023 12614
subst 12595 12597 12519 12604 12615
refl 12591
law 12617
subst 12594 12590 12519 12616 12618
+ 4731 12064
+ 12041 4780
= 12620 12621
spec 12612 12019 12613
spec 12622 12197 12623
subst 12589 12591 12520 12619 12624
refl 12585
law 12626
subst 12588 12584 12520 12625 12627
+ 4731 12057
+ 4939 4780
= 12629 12630
spec 12612 64 12613
spec 12631 12511 12632
subst 12583 12585 12521 12628 12633
refl 12579
law 12635
subst 12582 12578 12521 12634 12636
+ 12436 1
+ 17 4780
= 12638 12639
spec 11333 1165 11334
spec 12640 12512 12641
subst 12517 12579 12522 12637 12642
subst 12517 12522 12434 12577 12643
* 51 12081
* 12503 12081
+ 12645 12646
* 51 12436
* 12507 12436
+ 12648 12649
= 12650 1
+ 12081 12646
+ 12436 12649
= 12653 12638
= 12649 1
+ 12019 12023
+ 12390 12656
+ 12041 12045
+ 12392 12658
= 12659 1
+ 12020 12656
+ 64 12661
+ 12042 12658
+ 4939 12663
= 12664 12057
+ 12042 12064
+ 12041 12071
= 12666 12667
+ 12128 1
+ 5 12669
= 12131 12670
all 12671
spec 34 12020 1611
spec 12672 12019 12673
spec 12668 12023 12674
refl 12662
law 12676
subst 12665 12661 12511 12675 12677
spec 12395 12656 12396
subst 12660 12662 12512 12678 12679
* 4814 12081
+ 12400 12681
* 5 12436
* 12506 12436
+ 12683 12684
= 12685 1
+ 12390 12681
+ 12392 12684
= 12688 12393
= 12684 1
* 4814 5
* 4814 1165
+ 12691 12692
* 12506 17
* 12506 4731
+ 12694 12695
= 12696 1
+ 12019 12692
+ 12041 12695
= 12699 12064
= 12695 1
* 117 1165
* 1 12702
* 132 4731
* 5 12704
= 12705 59
= 12704 1
* 353 117
* 946 132
= 12709 5084
refl 12708
law 12711
subst 12710 353 1165 5087 12712
= 1 12709
* 946 1
* 132 243
= 12715 12716
all 11909
spec 86 117 1611
spec 12718 17 12719
spec 12717 117 12720
subst 12714 12708 12702 12721 12712
subst 12707 12708 12247 12713 12722
subst 12707 12247 12022 12256 12723
refl 12703
law 12725
subst 12706 12702 12022 12724 12726
* 12506 1
* 5 795
= 12728 12729
spec 85 117 4809
spec 12730 1165 12731
subst 12701 12703 12023 12727 12732
refl 12698
law 12734
subst 12700 12692 12023 12733 12735
+ 1 12695
= 12696 12737
= 12694 1
* 1 153
* 5 151
= 12741 59
spec 5085 5 5086
refl 12740
law 12744
subst 12742 153 4789 12743 12745
spec 12730 5 12731
subst 12739 12740 12019 12746 12747
refl 12693
law 12749
subst 12738 12691 12019 12748 12750
subst 12697 12698 12656 12736 12751
* 12506 25
+ 12694 12728
= 12753 12754
* 4690 8
* 4690 5
* 4690 1
+ 12757 12758
= 12756 12759
all 12760
spec 74 4814 1611
spec 12761 5 12762
spec 12755 1165 12763
subst 12690 12693 12656 12752 12764
refl 12687
law 12766
subst 12689 12681 12656 12765 12767
+ 1 12684
= 12685 12769
refl 12682
law 12771
subst 12770 12400 12390 12405 12772
subst 12686 12687 12657 12768 12773
* 12507 1
+ 59 12728
= 12775 12776
spec 79 4814 11499
spec 12777 12081 12778
subst 12655 12682 12657 12774 12779
subst 12655 12657 12512 12680 12780
refl 12652
law 12782
subst 12654 12646 12512 12781 12783
+ 1 12649
= 12650 12785
= 12648 1
* 51 1165
+ 11869 12788
* 51 4731
+ 10959 12790
= 12791 1
+ 5 12788
+ 17 12790
= 12794 25
spec 56 1165 1611
refl 12793
law 12797
subst 12795 12788 1165 12796 12798
+ 1 12790
= 12791 12800
spec 56 5 1611
refl 12789
law 12803
subst 12801 11869 5 12802 12804
subst 12792 12793 12081 12799 12805
* 51 25
+ 10959 55
= 12807 12808
* 51 8
+ 11869 55
= 12810 12811
all 12812
spec 74 51 1611
spec 12813 5 12814
spec 12809 1165 12815
subst 12787 12789 12081 12806 12816
refl 12647
law 12818
subst 12786 12645 12081 12817 12819
subst 12651 12652 12513 12784 12820
* 12508 1
+ 55 12775
= 12822 12823
spec 11587 12503 11588
spec 12824 12081 12825
subst 12510 12647 12513 12821 12826
subst 12510 12513 12434 12644 12827
* 12504 450
* 12508 947
= 12830 12822
refl 12829
law 12832
subst 12831 450 12081 12412 12833
* 1 947
= 12016 12835
= 671 1
+ 12503 51
+ 12507 51
= 12839 1
+ 51 4814
+ 1 12841
+ 5 221
+ 51 8
= 12843 12844
spec 34 1 1611
spec 33 51 12846
spec 12845 4814 12847
+ 4814 51
+ 1 12849
+ 12506 51
+ 5 12851
= 12852 8
+ 12506 1
+ 1 12506
= 12854 12855
spec 15 4814 1611
spec 12856 51 12857
refl 12850
law 12859
subst 12853 12849 12841 12858 12860
+ 12507 1
+ 5 12854
= 12862 12863
spec 22 4814 11369
spec 12864 51 12865
subst 12840 12850 12842 12861 12866
subst 12840 12842 12504 12848 12867
s 12503
= 1 12839
+ 12503 0
s 12871
+ 12507 0
s 12873
= 12874 198
add0 12503
law 12876
refl 12872
law 12878
subst 12875 12871 12503 12877 12879
addS 12503 0
law 12881
subst 12840 12872 12869 12880 12882
refl 12838
law 12884
subst 12870 12838 12869 12883 12885
= 671 198
= 573 1
* 12172 1
* 11565 5
= 12890 1
+ 55 243
+ 11869 793
= 12893 1
+ 1 243
+ 5 793
= 12896 8
refl 12895
law 12898
subst 12897 243 4814 8350 12899
+ 1 793
= 12893 12901
refl 12892
law 12903
subst 12902 55 1 11951 12904
subst 12894 12895 12503 12900 12905
* 11565 1
+ 55 795
= 12907 12908
spec 11587 117 11588
spec 12909 1 12910
subst 12891 12892 12503 12906 12911
= 573 64
refl 293
law 12914
subst 12913 288 12172 12383 12915
subst 12888 12889 12503 12912 12916
refl 449
law 12918
subst 12887 293 12503 12917 12919
subst 12837 12869 12838 12886 12920
subst 12837 12838 12504 12868 12921
refl 451
law 12923
subst 12836 449 12504 12922 12924
subst 12502 12829 12505 12834 12925
subst 12502 12505 12434 12828 12926
refl 452
law 12928
subst 12501 451 12434 12927 12929
subst 12018 12435 12029 12500 12930
subst 12018 12029 456 12430 12931
gen 12932
gen 12933
gen 12934
gen 12935
mp 461 12015 12936
intro 12937
imp 428 10803
all 12939
imp 12940 89
all 12941
imp 12942 89
imp 209 12943
all 12944
spec 12944 1 1611
spec 97 1 1611
mp 97 12946 12947
intro 12948
imp 292 10803
all 12950
imp 12951 89
all 12952
imp 12953 89
imp 384 12954
imp 12944 12955
all 12956
= 7 0
imp 12958 89
all 12959
imp 12960 89
imp 12961 439
all 12962
imp 12963 89
all 12964
imp 12965 89
imp 102 12966
ind 12944
s 6604
* 12969 1
* 308 0
s 12971
= 12970 12972
imp 12973 89
all 12974
imp 12975 89
imp 12961 12976
all 12977
spec 12964 0 1611
spec 186 1 1611
imp 102 191
imp 9420 12981
spec 7616 0 7617
spec 12982 1 12983
mp 12961 12984 1611
mp 102 12985 6821
mp 185 12980 12986
intro 12987
dne 12988
intro 12989
gen 12990
mp 12978 12979 12991
intro 12992
intro 12993
mp 12967 12968 12994
spec 10016 5 10017
mp 107 12996 10019
mp 384 12997 1611
mp 209 1611 12998
* 9551 17
s 13000
= 10813 13001
imp 13002 89
all 13003
imp 13004 89
imp 6974 13005
all 13006
imp 13007 89
all 13008
imp 13009 89
* 389 5
= 13011 11002
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
* 519 5
= 13018 11013
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 914 13025
imp 7765 13026
imp 9549 13027
imp 1060 13028
imp 6594 9595
imp 234 13030
all 13031
* 690 5
s 11045
= 13033 13034
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 384 13041
imp 9680 13042
imp 13032 13043
imp 1528 13044
all 13045
= 59 695
imp 13047 89
all 13048
imp 13049 89
imp 368 13050
imp 234 13051
all 13052
* 8860 5
* 9768 1
s 13055
= 13054 13056
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 384 13063
imp 380 13064
imp 13053 13065
imp 1637 13066
all 13067
all 13068
spec 405 117 1611
spec 13069 17 13070
spec 13046 17 13071
spec 13029 5 13072
mp 364 13073 1611
mp 376 13074 1611
mp 7761 13075 7805
mp 865 13076 1611
* 1245 17
s 13078
= 11179 13079
imp 13080 89
all 13081
imp 13082 89
imp 6989 13083
all 13084
imp 13085 89
all 13086
imp 13087 89
= 7 1228
imp 13089 89
all 13090
imp 13091 89
* 9852 1
* 3189 17
s 13094
= 13093 13095
imp 13096 89
all 13097
imp 13098 89
imp 13092 13099
all 13100
imp 13101 89
all 13102
imp 13103 89
* 132 13079
+ 13105 17
* 1245 13106
s 13107
= 11179 13108
imp 13109 89
all 13110
imp 13111 89
imp 6989 13112
all 13113
* 17 11002
+ 13115 1
spec 13102 13116 1611
* 8860 1
= 13118 5
imp 13119 89
all 13120
imp 13121 89
s 11254
* 10862 13123
* 117 13123
+ 13125 5
* 9551 13126
s 13127
= 1 13108
* 1245 1
s 13130
* 132 13131
+ 13132 1
* 1245 13133
s 13134
* 11153 13131
= 13135 13136
* 3189 1
s 13138
* 5 13139
+ 13140 1
* 3189 13141
s 13142
* 3189 5
s 13144
* 13145 13139
= 13143 13146
all 13147
spec 416 9551 1611
spec 13148 117 13149
spec 13137 5 13150
refl 13128
law 13152
subst 13129 13128 13124 13151 13153
imp 1654 89
* 11153 13079
= 11179 13156
imp 13157 89
all 13158
imp 13159 89
* 3189 369
s 13161
= 13118 13162
imp 13163 89
all 13164
imp 13165 89
* 13162 5
= 13118 13167
imp 13168 89
all 13169
imp 13170 89
imp 13166 13171
= 11105 17
imp 13173 89
all 13174
imp 13175 89
= 11105 69
imp 13177 89
all 13178
imp 13179 89
imp 13176 13180
all 13181
* 198 517
s 13183
spec 254 13184 1611
spec 13182 10862 13185
spec 13172 13123 13186
= 13093 13162
imp 13188 89
all 13189
imp 13190 89
imp 1576 13191
spec 13192 1 1611
spec 214 132 10757
spec 257 1 1611
spec 256 132 13195
mp 6989 13196 1611
mp 8896 13194 13197
mp 13155 13198 1611
mp 955 13193 13199
mp 11183 13187 13200
mp 13160 1611 13201
intro 13202
* 3189 117
s 13204
* 13162 13205
= 13093 13206
imp 13207 89
all 13208
imp 13209 89
subst 5808 1 132 1611 5817
* 1228 695
s 13212
* 13213 1
= 13214 5
imp 13215 89
all 13216
imp 13217 89
* 13123 10862
= 1 13156
* 11153 1
* 1 11153
= 13221 13222
spec 66 10862 1611
spec 13223 13123 13224
refl 13124
law 13226
subst 13220 13124 13219 13225 13227
* 568 524
s 13229
* 13230 1
= 13231 13079
imp 13232 89
all 13233
imp 13234 89
= 13214 13205
imp 13236 89
all 13237
imp 13238 89
* 13205 5
= 13214 13240
imp 13241 89
all 13242
imp 13243 89
imp 13239 13244
* 3172 1196
s 13246
* 13247 1
= 13248 17
imp 13249 89
all 13250
imp 13251 89
= 13248 69
imp 13253 89
all 13254
imp 13255 89
imp 13252 13256
all 13257
* 566 517
s 13259
spec 254 13260 1611
spec 13258 13123 13261
spec 13245 10862 13262
* 13260 17
= 13264 13123
spec 13233 17 1611
mp 13265 13266 1611
intro 13267
mp 13235 13263 13268
subst 13218 13219 13124 13228 13269
subst 13210 132 1 13211 13270
mp 13160 1611 13271
intro 13272
mp 13155 13203 13273
intro 13274
dne 13275
subst 13122 13124 13128 13154 13276
intro 13277
gen 13278
mp 13114 13117 13279
intro 13280
mp 13104 1611 13281
intro 13282
gen 13283
mp 13014 1611 13284
intro 13285
dne 13286
mp 13088 1611 13287
intro 13288
gen 13289
mp 13017 13077 13290
intro 13291
dne 13292
mp 13010 1611 13293
intro 13294
gen 13295
mp 12942 12999 13296
intro 13297
dne 13298
intro 13299
intro 13300
gen 13301
mp 12957 12995 13302
mp 12945 12949 13303
intro 13304
intro 13305
gen 13306
gen 13307
mp 448 12938 13308
intro 13309
s 153
* 17 13311
+ 13312 5
* 117 13313
s 13314
= 13315 1
* 17 17
* 5 13317
* 1 13318
+ 4787 4939
+ 13319 13320
+ 51 13321
s 353
* 13323 13311
= 1 13324
= 13324 1
+ 51 4939
+ 51 4787
* 13327 13328
+ 51 1165
+ 51 4789
* 13330 13331
= 13332 1
+ 13319 4939
+ 13328 13334
* 5 12022
+ 13336 1165
+ 13331 13337
= 13338 1
+ 4787 13334
+ 51 13340
+ 4789 13337
+ 51 13342
= 13343 221
+ 13336 1
+ 4789 13345
+ 4789 1
+ 13336 13347
= 13346 13348
+ 1163 8
+ 1163 1
+ 5 13351
= 13350 13352
all 13353
spec 34 4787 1611
spec 13354 13319 13355
spec 13349 4939 13356
refl 13341
law 13358
subst 13344 13340 13321 13357 13359
+ 13331 1
+ 51 13347
= 13361 13362
+ 11583 1
= 13364 12844
all 13365
spec 23 51 1611
spec 13366 4787 13367
spec 13363 13334 13368
subst 13339 13341 13322 13360 13369
* 51 13328
* 4939 13328
+ 13371 13372
* 51 13331
* 1165 13331
+ 13374 13375
= 13376 1
+ 13328 13372
+ 13331 13375
= 13379 13361
= 13375 1
+ 4939 13319
+ 1165 1
+ 1 1165
= 13383 13384
spec 15 4939 1611
spec 13385 13319 13386
* 4939 4787
+ 12314 13388
* 1165 51
* 1165 4789
+ 13390 13391
= 13392 1
+ 4939 13388
+ 1165 13391
= 13395 13383
= 13391 1
* 1 13317
* 5 13398
* 5 12021
* 17 13400
= 13401 1
* 64 13317
spec 12323 13317 12324
* 59 13317
* 69 12021
* 1 12021
= 13406 13407
= 70 4787
spec 66 5 1611
spec 13409 1 13410
refl 13405
law 13412
subst 13408 59 64 13411 13413
= 1 13406
spec 4944 1 4945
spec 84 13317 13416
subst 13415 13405 13399 13417 13413
subst 13402 13405 13403 13414 13418
subst 13402 13403 13319 13404 13419
* 17 4787
* 5 13421
* 117 4789
* 17 13423
= 13424 70
= 13423 1
* 4787 17
spec 4862 17 4863
* 70 17
* 153 117
= 13430 4814
refl 13429
law 13432
subst 13431 70 4787 4838 13433
= 1 13430
spec 4874 17 4880
subst 13435 13429 13421 13436 13433
subst 13426 13429 13427 13434 13437
subst 13426 13427 13398 13428 13438
refl 13422
law 13440
subst 13425 13421 13398 13439 13441
spec 4943 4787 4946
subst 13397 13422 13399 13442 13443
subst 13397 13399 13319 13420 13444
refl 13394
law 13446
subst 13396 13388 13319 13445 13447
+ 1 13391
= 13392 13449
spec 53 4939 1611
refl 13389
law 13452
subst 13450 12314 4939 13451 13453
subst 13393 13394 13382 13448 13454
* 1165 221
+ 13390 4941
= 13456 13457
* 4731 8
* 4731 5
+ 13460 12252
= 13459 13461
all 13462
spec 74 4939 1611
spec 13463 51 13464
spec 13458 4787 13465
subst 13381 13389 13382 13455 13466
subst 13381 13382 13334 13387 13467
refl 13378
law 13469
subst 13380 13372 13334 13468 13470
+ 1 13375
= 13376 13472
= 13374 1
* 51 51
* 51 4787
+ 13475 13476
* 51 4789
+ 13475 13478
= 13479 1
+ 51 13476
+ 51 13478
= 13482 221
spec 56 4787 1611
refl 13481
law 13485
subst 13483 13476 4787 13484 13486
+ 1 13478
= 13479 13488
spec 56 51 1611
refl 13477
law 13491
subst 13489 13475 51 13490 13492
subst 13480 13481 13328 13487 13493
* 51 221
+ 13475 55
= 13495 13496
spec 12813 51 12814
spec 13497 4787 13498
subst 13474 13477 13328 13494 13499
refl 13373
law 13501
subst 13473 13371 13328 13500 13502
subst 13377 13378 13335 13471 13503
* 13330 1
+ 55 4941
= 13505 13506
spec 11587 4939 11588
spec 13507 13328 13508
subst 13333 13373 13335 13504 13509
subst 13333 13335 13322 13370 13510
* 13327 407
* 13330 13311
= 13513 13505
= 13311 1
+ 4787 51
+ 1 4789
= 13347 13517
spec 15 4787 1611
spec 13518 51 13519
s 4787
+ 4789 51
= 1 13522
= 13522 1
+ 4787 0
s 13525
+ 4789 0
s 13527
= 13528 198
add0 4787
law 13530
refl 13526
law 13532
subst 13529 13525 4787 13531 13533
addS 4787 0
law 13535
subst 13524 13526 13521 13534 13536
refl 13516
law 13538
subst 13523 13516 13521 13537 13539
= 13311 198
refl 407
law 13542
subst 13541 70 4787 4838 13543
subst 13515 13521 13516 13540 13544
subst 13515 13516 13328 13520 13545
refl 13512
law 13547
subst 13514 407 13328 13546 13548
* 1 13311
= 13324 13550
= 13323 1
+ 4939 51
spec 13385 51 13386
s 4939
+ 1165 51
= 1 13556
= 13556 1
+ 4939 0
s 13559
+ 1165 0
s 13561
= 13562 198
add0 4939
law 13564
refl 13560
law 13566
subst 13563 13559 4939 13565 13567
addS 4939 0
law 13569
subst 13558 13560 13555 13568 13570
refl 13553
law 13572
subst 13557 13553 13555 13571 13573
= 13323 198
refl 412
law 13576
subst 13575 69 4939 4951 13577
subst 13552 13555 13553 13574 13578
subst 13552 13553 13327 13554 13579
refl 413
law 13581
subst 13551 412 13327 13580 13582
subst 13326 13512 13329 13549 13583
subst 13326 13329 13322 13511 13584
subst 13325 413 13322 13585 13582
+ 13321 51
+ 4789 1165
+ 13336 13588
+ 13589 51
= 13590 1
+ 51 13320
+ 13319 13592
+ 13336 221
+ 51 13345
= 13594 13595
* 17 12044
+ 13597 8
+ 13597 1
+ 5 13599
= 13598 13600
all 13601
spec 34 13319 1611
spec 13602 51 13603
spec 13596 13320 13604
+ 13320 51
+ 13319 13606
+ 13588 51
+ 13336 13608
= 13609 13345
= 13608 1
+ 4787 13327
+ 4789 221
= 13613 13362
spec 13354 51 13355
spec 13614 4939 13615
+ 4787 13553
+ 4789 13556
= 13618 13347
refl 13617
law 13620
subst 13619 13553 13327 13554 13621
+ 13588 1
+ 4789 13383
= 13623 13624
+ 1163 5
+ 13626 1
= 13627 13350
all 13628
spec 23 4787 1611
spec 13629 4939 13630
spec 13625 51 13631
subst 13611 13617 13612 13622 13632
subst 13611 13612 13592 13616 13633
refl 13607
law 13635
subst 13610 13606 13592 13634 13636
+ 13589 1
+ 13336 13623
= 13638 13639
+ 13597 5
+ 13641 1
= 13642 13598
all 13643
spec 23 13319 1611
spec 13644 13320 13645
spec 13640 51 13646
subst 13591 13607 13593 13637 13647
subst 13591 13593 13322 13605 13648
s 13321
= 1 13590
+ 13321 0
s 13652
+ 13589 0
s 13654
= 13655 198
add0 13321
law 13657
refl 13653
law 13659
subst 13656 13652 13321 13658 13660
addS 13321 0
law 13662
subst 13591 13653 13650 13661 13663
refl 13587
law 13665
subst 13651 13587 13650 13664 13666
= 13315 198
= 13314 1
* 1 4939
+ 13670 5
+ 1 13671
* 17 13672
* 5 1165
+ 13674 17
+ 5 13675
* 117 13676
= 13677 1
* 17 13671
+ 70 13679
* 117 13675
+ 153 13681
= 13682 1
+ 4787 13679
+ 4789 13681
= 13685 13347
= 13681 1
* 17 13670
+ 13688 69
* 117 13674
+ 13690 353
= 13691 1
+ 13319 69
+ 13336 353
= 13694 13345
refl 13693
law 13696
subst 13695 69 4939 4951 13697
+ 1 353
= 13691 13699
= 13690 1
* 17 4939
* 1 13702
* 5 12702
= 13704 59
= 12702 1
* 4939 17
spec 4943 17 4946
* 69 17
= 12708 4814
refl 13709
law 13711
subst 13710 69 4939 4951 13712
= 1 12708
spec 4958 17 4959
subst 13714 13709 13702 13715 13712
subst 13706 13709 13707 13713 13716
subst 13706 13707 13318 13708 13717
refl 13703
law 13719
subst 13705 13702 13318 13718 13720
* 4787 4939
spec 4862 4939 4863
* 70 4939
* 153 1165
= 13725 12020
refl 13724
law 13727
subst 13726 70 4787 4838 13728
= 1 13725
spec 4874 4939 4880
subst 13730 13724 13688 13731 13728
subst 13701 13724 13722 13729 13732
subst 13701 13722 13703 13723 13733
subst 13701 13703 13319 13721 13734
refl 13689
law 13736
subst 13700 13688 13319 13735 13737
subst 13692 13693 13334 13698 13738
+ 13674 1
* 117 13740
+ 13690 243
= 13741 13742
spec 4895 13670 4896
spec 13743 5 13744
subst 13687 13689 13334 13739 13745
refl 13684
law 13747
subst 13686 13679 13334 13746 13748
+ 1 13681
= 13682 13750
refl 13680
law 13752
subst 13751 70 4787 4838 13753
subst 13683 13684 13340 13749 13754
spec 4895 1 4896
spec 11435 13671 13756
subst 13678 13680 13340 13755 13757
subst 13678 13340 13321 13357 13758
= 13314 243
= 13313 1
+ 13671 1
+ 13675 5
= 13763 1
+ 13670 13
+ 13674 8
+ 5 13740
= 13766 13767
* 17 4731
+ 13769 8
+ 13769 1
+ 5 13771
= 13770 13772
all 13773
spec 34 13670 1611
spec 13774 1 13775
spec 13768 5 13776
+ 13670 8
+ 13674 18
= 13779 13740
refl 13778
law 13781
subst 13780 8 13 8407 13782
+ 13675 1
+ 13674 25
= 13784 13785
+ 13769 5
+ 13787 1
= 13788 13770
all 13789
spec 23 13670 1611
spec 13790 5 13791
spec 13786 1 13792
subst 13764 13778 13765 13783 13793
subst 13764 13765 13672 13777 13794
= 13313 13
= 13312 1
* 5 13328
* 17 13331
= 13799 1
+ 5 13670
spec 6195 13670 6196
* 5 4787
+ 11419 13803
* 17 4789
+ 11422 13805
= 13806 1
+ 5 13803
+ 17 13805
= 13809 25
= 13805 1
* 64 17
spec 12323 17 12324
* 59 17
* 69 117
= 13815 4814
refl 13814
law 13817
subst 13816 59 64 13411 13818
= 1 13815
spec 84 17 13416
subst 13820 13814 13803 13821 13818
subst 13811 13814 13812 13819 13822
subst 13811 13812 13670 13813 13823
refl 13808
law 13825
subst 13810 13803 13670 13824 13826
+ 1 13805
= 13806 13828
refl 13804
law 13830
subst 13829 11419 5 11445 13831
subst 13807 13808 13801 13827 13832
spec 11452 4787 11453
subst 13800 13804 13801 13833 13834
subst 13800 13801 13671 13802 13835
= 13312 70
refl 408
law 13838
subst 13837 407 13328 13546 13839
subst 13797 13798 13671 13836 13840
refl 409
law 13842
subst 13796 408 13671 13841 13843
subst 13761 13762 13672 13795 13844
refl 410
law 13846
subst 13760 409 13672 13845 13847
subst 13669 13673 13321 13759 13848
refl 411
law 13850
subst 13668 410 13321 13849 13851
subst 13316 13650 13587 13667 13852
subst 13316 13587 13322 13649 13853
subst 13316 13322 413 13586 13854
gen 13855
gen 13856
gen 13857
mp 417 13310 13858
intro 13859
* 9237 5
* 13260 1
s 13862
= 13861 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
= 58 369
imp 13871 89
all 13872
spec 9548 198 1611
spec 225 1 1611
mp 225 13874 13875
= 118 132
imp 13877 89
all 13878
imp 13879 89
spec 7608 117 7618
+ 198 5
= 13882 17
spec 426 5 1611
+ 6 17
= 13885 1
+ 51 13
+ 173 5
= 1 13888
= 13888 1
+ 51 17
+ 13891 5
= 13892 1
+ 51 18
= 13894 221
refl 12844
law 13896
subst 13895 8 13 8407 13897
+ 13891 1
+ 51 25
= 13899 13900
spec 13366 5 13367
spec 13901 1 13902
subst 13893 12844 13887 13898 13903
= 13888 13
= 173 1
+ 5 51
spec 6195 51 6196
+ 17 51
= 1 13909
= 13909 1
s 7995
s 5941
= 13913 198
refl 13912
law 13915
subst 13914 7995 5 7998 13916
addS 5 0
law 13918
subst 13911 13912 6 13917 13919
refl 13907
law 13921
subst 13910 13907 6 13920 13922
subst 13906 13907 11583 13908 13923
refl 7
law 13925
subst 13905 6 11583 13924 13926
subst 13890 13364 13887 13904 13927
subst 13889 7 13887 13928 13926
+ 221 5
spec 13366 1 13367
spec 13365 5 13931
= 13885 42
= 6 1
+ 1 51
spec 15 1 1611
spec 14 51 13936
= 1 13907
= 13907 1
+ 1 0
s 13940
= 13912 198
add0 1
law 13943
refl 13941
law 13945
subst 13942 13940 1 13944 13946
addS 1 0
law 13948
subst 13939 13941 198 13947 13949
refl 13935
law 13951
subst 13938 13935 198 13950 13952
subst 13934 13935 221 13937 13953
refl 13882
law 13955
subst 13933 198 221 13954 13956
subst 13886 13930 13887 13932 13957
subst 13886 13887 7 13929 13958
subst 13886 7 17 1611 13959
mp 13883 13884 13960
intro 13961
mp 428 13881 13962
mp 13880 13963 1611
mp 914 13876 13964
* 9706 5
s 13231
= 13966 13967
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
* 9237 1
* 9236 9236
* 9236 13976
s 13977
= 13975 13978
imp 13979 89
all 13980
= 221 9236
imp 13982 89
all 13983
imp 13984 89
spec 351 385 1611
= 221 573
imp 13987 89
all 13988
imp 13989 89
imp 234 13990
imp 6534 13991
spec 241 173 1611
spec 13992 369 13993
mp 6530 13994 10980
mp 1528 13995 1611
mp 13985 13986 13996
* 568 695
s 13998
* 13999 5
s 13214
= 14000 14001
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
* 566 17
* 566 9705
* 14009 14010
+ 14011 5
* 9706 14012
= 14013 13967
imp 14014 89
all 14015
imp 14016 89
* 288 9236
* 6630 14018
+ 14019 1
spec 14006 14020 1611
* 9237 14020
* 13260 14019
s 14023
= 14022 14024
spec 14015 14019 1611
= 14013 1
* 9237 14019
+ 14028 13975
* 9706 14011
+ 14030 13966
= 14031 1
+ 14028 13978
* 9705 9705
* 9705 14034
s 14035
+ 14030 14036
= 14037 1
* 518 14019
s 14039
+ 14028 14040
* 9599 14011
s 14042
+ 14030 14043
= 14044 1
+ 9237 518
* 14046 14019
s 14047
+ 9706 9599
* 14049 14011
s 14050
* 1 14011
s 14052
= 14051 14053
= 1 13230
= 13230 1
+ 288 173
* 14057 517
s 14058
+ 566 288
* 14060 524
s 14061
= 14062 1
+ 9236 518
s 14064
= 1 14049
+ 9706 1
+ 9705 1
s 14068
= 14067 14069
spec 11 9236 1611
spec 14070 518 14071
refl 14046
law 14073
subst 14066 14046 14065 14072 14074
= 14062 198
* 14060 1
+ 576 293
= 14077 14078
+ 568 5
* 14080 1
+ 10237 59
= 14081 14082
all 14083
spec 80 288 1611
spec 14084 173 14085
spec 14079 517 14086
refl 14059
law 14088
subst 14076 14058 14064 14087 14089
subst 14063 14065 14046 14075 14090
s 7109
= 13230 14092
+ 288 17
s 14094
= 1 14060
addS 288 17
law 14097
refl 14057
law 14099
subst 14096 14057 14095 14098 14100
= 568 198
+ 566 117
= 1 14103
refl 14094
law 14105
subst 14104 14094 132 1611 14106
refl 566
law 14108
subst 14102 132 14094 14107 14109
subst 11594 14095 14057 14101 14110
refl 13260
law 14112
subst 14093 566 14057 14111 14113
subst 14056 14059 14046 14091 14114
subst 14055 13260 14046 14115 14113
refl 14048
law 14117
subst 14054 14046 13260 14116 14118
+ 14028 14039
s 14120
+ 14030 14042
s 14122
= 14123 198
= 1 14050
* 14049 1
* 9706 1
* 9599 1
+ 14127 14128
= 14126 14129
+ 13999 5
* 14131 1
* 13999 1
+ 14133 59
= 14132 14134
all 14135
spec 80 9237 1611
spec 14136 518 14137
spec 14130 14019 14138
refl 14047
law 14140
subst 14125 14047 14120 14139 14141
refl 14121
law 14143
subst 14124 14120 14047 14142 14144
addS 14028 14039
law 14146
subst 14045 14121 14048 14145 14147
subst 14045 14048 14024 14119 14148
+ 14030 198
= 14037 14150
= 1 14042
= 14042 1
* 173 6630
* 517 14018
* 14154 14155
* 524 14010
* 1 14157
= 14158 14035
* 288 14009
= 1 14160
= 14160 1
* 288 6616
* 288 17
* 566 14164
= 14165 576
refl 14163
law 14167
subst 14166 6616 517 1611 14168
+ 13674 4789
+ 4939 14170
+ 5 14171
= 1 14165
= 14165 1
+ 5 4939
* 12172 14175
* 11565 12024
= 14177 1
+ 14175 14170
+ 12024 1
+ 17 13383
= 14180 14181
spec 11333 4939 11334
spec 14182 14170 14183
* 51 14175
* 117 14175
+ 14185 14186
* 51 12024
* 132 12024
+ 14188 14189
= 14190 1
+ 14175 14186
+ 12024 14189
= 14193 14180
= 14189 1
+ 4789 13674
+ 1 1163
= 13351 14197
spec 15 4789 1611
spec 14198 13674 14199
* 117 4939
+ 153 14201
* 132 1165
+ 151 14203
= 14204 1
+ 4789 14201
+ 1163 14203
= 14207 13351
= 14203 1
* 5 353
* 17 946
= 14211 70
refl 14210
law 14213
subst 14212 353 1165 5087 14214
* 4789 17
* 1163 1
* 17 795
= 14217 14218
spec 4944 117 4945
spec 14219 17 14220
* 153 17
* 151 117
= 14223 4814
refl 14222
law 14225
subst 14224 153 4789 12743 14226
= 1 14223
* 151 1
* 132 70
= 14229 14230
spec 12718 5 12719
spec 14231 17 14232
subst 14228 14222 14201 14233 14226
subst 14209 14222 14216 14227 14234
subst 14209 14216 14210 14221 14235
subst 14209 14210 13674 14215 14236
refl 14206
law 14238
subst 14208 14201 13674 14237 14239
+ 1 14203
= 14204 14241
refl 14202
law 14243
subst 14242 153 4789 12743 14244
subst 14205 14206 14196 14240 14245
* 132 25
+ 151 795
= 14247 14248
* 369 8
+ 767 770
= 14250 14251
all 14252
spec 74 117 1611
spec 14253 5 14254
spec 14249 4939 14255
subst 14195 14202 14196 14246 14256
subst 14195 14196 14170 14200 14257
refl 14192
law 14259
subst 14194 14186 14170 14258 14260
+ 1 14189
= 14190 14262
= 14188 1
* 51 4939
+ 11869 14265
+ 10959 12788
= 14267 1
+ 5 14265
+ 17 12788
= 14270 25
spec 56 4939 1611
refl 14269
law 14273
subst 14271 14265 4939 14272 14274
+ 1 12788
= 14267 14276
refl 14266
law 14278
subst 14277 11869 5 12802 14279
subst 14268 14269 14175 14275 14280
spec 12809 4939 12815
subst 14264 14266 14175 14281 14282
refl 14187
law 14284
subst 14263 14185 14175 14283 14285
subst 14191 14192 14179 14261 14286
spec 12909 14175 12910
subst 14178 14187 14179 14287 14288
subst 14178 14179 14172 14184 14289
* 12172 6616
* 11565 14164
= 14292 12907
= 14164 1
* 13891 5
* 12172 17
= 14296 1
+ 11869 69
+ 10959 353
= 14299 1
+ 5 69
+ 17 353
= 14302 25
refl 14301
law 14304
subst 14303 69 4939 4951 14305
= 14299 13699
refl 14298
law 14308
subst 14307 11869 5 12802 14309
subst 14300 14301 14175 14306 14310
= 12889 12892
spec 11587 17 11588
spec 14312 5 14313
subst 14297 14298 14175 14311 14314
= 14164 4787
= 288 1
spec 7181 51 7182
= 1 12368
= 12368 1
= 12372 198
refl 13913
law 14322
subst 14321 5941 17 5943 14323
addS 17 0
law 14325
subst 14320 13913 173 14324 14326
refl 13909
law 14328
subst 14319 13909 173 14327 14329
subst 14317 13909 13891 14318 14330
refl 6616
law 14332
subst 14316 173 13891 14331 14333
subst 14294 14295 14175 14315 14334
refl 14291
law 14336
subst 14293 6616 14175 14335 14337
* 1 14164
= 14165 14339
subst 14340 288 12172 12383 14168
subst 14174 14291 14176 14338 14341
subst 14174 14176 14172 14290 14342
subst 14173 14163 14172 14343 14168
+ 5 4789
* 13891 14345
+ 17 1163
* 12172 14347
= 14348 1
+ 4939 13674
+ 14345 14350
+ 1165 13769
+ 14347 14352
= 14353 1
+ 4789 14350
+ 5 14355
+ 1163 14352
+ 17 14357
= 14358 25
= 14357 1
+ 4939 14196
+ 1163 13769
+ 1165 14362
= 14363 13383
refl 14361
law 14365
subst 14364 14196 14170 14200 14366
+ 1163 13383
+ 1165 13351
= 14368 14369
+ 4729 8
+ 5 4991
= 14371 14372
all 14373
spec 34 4789 1611
spec 14374 4939 14375
spec 14370 13674 14376
subst 14360 14361 14171 14367 14377
refl 14356
law 14379
subst 14359 14355 14171 14378 14380
+ 14347 1
+ 17 13351
= 14382 14383
spec 11333 4789 11334
spec 14384 14350 14385
subst 14354 14356 14172 14381 14386
* 51 14345
* 17 14345
+ 14388 14389
* 51 14347
* 117 14347
+ 14391 14392
= 14393 1
+ 14345 14389
+ 14347 14392
= 14396 14382
= 14392 1
+ 69 13805
* 117 1163
+ 353 14400
= 14401 1
+ 4939 13805
+ 1165 14400
= 14404 13383
= 14400 1
* 4939 117
spec 4943 117 4946
* 353 132
= 14409 5084
refl 13815
law 14411
subst 14410 69 4939 4951 14412
= 1 14409
spec 4958 117 4959
subst 14414 13815 13805 14415 14412
subst 14406 13815 14407 14413 14416
subst 14406 14407 13674 14408 14417
refl 14403
law 14419
subst 14405 13805 13674 14418 14420
+ 1 14400
= 14401 14422
refl 14399
law 14424
subst 14423 69 4939 4951 14425
subst 14402 14403 14350 14421 14426
* 117 25
+ 353 243
= 14428 14429
spec 4895 5 4896
spec 14430 4789 14431
subst 14398 14399 14350 14427 14432
refl 14395
law 14434
subst 14397 14389 14350 14433 14435
+ 1 14392
= 14393 14437
= 14391 1
+ 11869 13478
* 51 1163
+ 10959 14441
= 14442 1
+ 5 13478
+ 17 14441
= 14445 25
spec 56 4789 1611
refl 14444
law 14448
subst 14446 13478 4789 14447 14449
+ 1 14441
= 14442 14451
refl 14440
law 14453
subst 14452 11869 5 12802 14454
subst 14443 14444 14345 14450 14455
spec 12809 4789 12815
subst 14439 14440 14345 14456 14457
refl 14390
law 14459
subst 14438 14388 14345 14458 14460
subst 14394 14395 14351 14436 14461
spec 14312 14345 14313
subst 14349 14390 14351 14462 14463
subst 14349 14351 14172 14387 14464
* 13891 6630
* 12172 14009
= 14467 12889
= 14009 1
* 12172 5
* 11565 17
= 14471 1
+ 11869 153
+ 10959 151
= 14474 1
+ 5 153
+ 17 151
= 14477 25
refl 14476
law 14479
subst 14478 153 4789 12743 14480
+ 1 151
= 14474 14482
refl 14473
law 14484
subst 14483 11869 5 12802 14485
subst 14475 14476 14345 14481 14486
spec 12909 5 12910
subst 14472 14473 14345 14487 14488
= 14009 4787
refl 6630
law 14491
subst 14490 288 12172 12383 14492
subst 14469 14470 14345 14489 14493
refl 14466
law 14495
subst 14468 6630 14345 14494 14496
* 1 14009
= 14160 14498
refl 14154
law 14500
subst 14499 173 13891 14331 14501
subst 14162 14466 14346 14497 14502
subst 14162 14346 14172 14465 14503
subst 14162 14172 14163 14344 14504
subst 14162 14163 9236 14169 14505
subst 14161 14154 9236 14506 14501
* 9705 1
= 14508 14035
= 1 14157
= 14157 1
* 517 288
* 14512 9236
* 524 566
* 14514 9705
* 1 9705
= 14515 14516
= 1618 7109
spec 66 517 1611
spec 14518 288 14519
refl 14513
law 14521
subst 14517 14512 9236 14520 14522
= 1 14515
* 14514 1
* 524 576
= 14525 14526
* 1672 1
* 695 59
= 14528 14529
all 14530
spec 86 517 1611
spec 14531 288 14532
spec 14527 9236 14533
subst 14524 14513 14155 14534 14522
subst 14511 14513 13976 14523 14535
refl 14155
law 14537
subst 14510 14155 13976 14536 14538
refl 13977
law 14540
subst 14509 13976 14155 14539 14541
subst 14159 9236 14154 14507 14542
* 14009 1
* 9599 14544
* 14160 1618
= 14545 14546
* 11062 59
* 573 1674
= 14548 14549
all 14550
* 10233 59
* 8844 70
= 14552 14553
all 14554
all 14555
spec 359 173 1611
spec 14556 517 14557
spec 14551 6630 14558
spec 14547 14018 14559
subst 14153 14156 13977 14543 14560
refl 14039
law 14562
subst 14152 14039 13977 14561 14563
refl 14033
law 14565
subst 14151 13977 14039 14564 14566
subst 14038 14041 14024 14149 14567
+ 14030 1
= 14031 14569
refl 14029
law 14571
subst 14570 13975 13978 1611 14572
subst 14032 14033 14024 14568 14573
+ 14011 1
* 9706 14575
+ 14030 14127
= 14576 14577
* 13999 8
+ 14000 14133
= 14579 14580
all 14581
spec 74 9237 1611
spec 14582 14019 14583
spec 14578 1 14584
subst 14027 14029 14024 14574 14585
mp 14025 14026 14586
intro 14587
mp 14017 14021 14588
intro 14589
mp 14008 1611 14590
intro 14591
gen 14592
mp 13981 13997 14593
intro 14594
dne 14595
mp 13974 1611 14596
intro 14597
gen 14598
mp 13873 13965 14599
intro 14600
dne 14601
mp 13870 1611 14602
intro 14603
gen 14604
mp 383 1611 14605
intro 14606
dne 14607
intro 14608
intro 14609
intro 14610
intro 14611
gen 14612
gen 14613
gen 14614
gen 14615
mp 406 13860 14616
intro 14617
* 946 69
= 14619 1
* 117 83
* 117 69
* 132 14622
= 14623 1
* 117 12322
* 151 153
= 1 14626
spec 14231 70 14232
refl 355
law 14629
subst 14627 355 14625 14628 14630
= 14623 795
= 14622 1
* 17 153
= 1 14634
= 14634 1
= 14634 70
refl 12322
law 14638
subst 14637 70 4787 4838 14639
subst 14636 13803 13670 13824 14640
subst 14635 12322 13670 14641 14639
* 17 64
= 14201 1
* 1 69
= 14210 59
refl 14645
law 14647
subst 14646 69 4939 4951 14648
* 4787 5
spec 4862 5 4863
* 70 5
= 14222 4787
refl 14652
law 14654
subst 14653 70 4787 4838 14655
= 1 14222
spec 4874 5 4880
subst 14657 14652 14643 14658 14655
subst 14644 14652 14650 14656 14659
subst 14644 14650 14645 14651 14660
subst 14644 14645 13670 14649 14661
= 14622 243
refl 83
law 14664
subst 14663 59 64 13411 14665
subst 14633 14643 13670 14662 14666
subst 14633 13670 12322 14642 14667
refl 14621
law 14669
subst 14632 83 12322 14668 14670
subst 14624 14625 355 14631 14671
spec 12717 59 12720
subst 14620 14621 355 14672 14673
gen 14674
gen 14675
gen 14676
gen 14677
mp 360 14618 14678
intro 14679
* 17 13317
s 14681
= 6619 14682
imp 14683 89
all 14684
imp 14685 89
s 59
* 6 14687
= 14688 346
spec 14684 14687 1611
s 64
* 198 14691
* 1 1
* 1 14693
s 14694
= 14692 14695
s 6
* 6 5
s 14698
* 14697 14699
= 14700 1
+ 14693 14694
+ 14693 14702
+ 14693 14703
+ 1 14704
+ 1 14705
+ 1 14706
+ 51 14707
+ 51 14708
* 198 198
* 198 14710
s 14711
* 6 6
* 6 14713
s 14714
= 1 14715
= 14715 1
+ 14708 51
+ 344 345
+ 344 14719
+ 344 14720
+ 5 14721
+ 5 14722
+ 5 14723
+ 51 14724
+ 14725 51
= 14726 1
+ 14707 51
+ 51 14728
+ 14724 51
+ 51 14730
= 14731 221
= 14730 1
+ 51 14706
+ 1 14734
spec 12845 14706 12847
+ 14706 51
+ 1 14737
+ 14723 51
+ 5 14739
= 14740 8
= 14739 1
+ 51 14705
+ 1 14743
spec 12845 14705 12847
+ 14705 51
+ 1 14746
+ 14722 51
+ 5 14748
= 14749 8
= 14748 1
+ 51 14704
+ 1 14752
spec 12845 14704 12847
+ 14704 51
+ 1 14755
+ 14721 51
+ 5 14757
= 14758 8
= 14757 1
+ 51 14703
+ 14693 14761
+ 344 221
+ 344 1
+ 51 14764
= 14763 14765
+ 13317 8
+ 13317 1
+ 5 14768
= 14767 14769
all 14770
spec 34 14693 1611
spec 14771 51 14772
spec 14766 14703 14773
+ 14703 51
+ 14693 14775
+ 14720 51
+ 344 14777
= 14778 14764
= 14777 1
+ 51 14702
+ 14693 14781
spec 14766 14702 14773
+ 14702 51
+ 14693 14784
+ 14719 51
+ 344 14786
= 14787 14764
= 14786 1
+ 51 14694
+ 14693 14790
spec 14766 14694 14773
+ 14694 51
+ 14693 14793
+ 345 51
+ 344 14795
= 14796 14764
+ 345 1
+ 1 345
= 14798 14799
spec 15 14694 1611
spec 14800 51 14801
refl 14794
law 14803
subst 14797 14793 14790 14802 14804
+ 14719 1
+ 344 14798
= 14806 14807
+ 13317 5
+ 14809 1
= 14810 14767
all 14811
spec 23 14693 1611
spec 14812 14694 14813
spec 14808 51 14814
subst 14789 14794 14791 14805 14815
subst 14789 14791 14781 14792 14816
refl 14785
law 14818
subst 14788 14784 14781 14817 14819
+ 14720 1
+ 344 14806
= 14821 14822
spec 14812 14702 14813
spec 14823 51 14824
subst 14780 14785 14782 14820 14825
subst 14780 14782 14761 14783 14826
refl 14776
law 14828
subst 14779 14775 14761 14827 14829
+ 14721 1
+ 344 14821
= 14831 14832
spec 14812 14703 14813
spec 14833 51 14834
subst 14760 14776 14762 14830 14835
subst 14760 14762 14752 14774 14836
refl 14756
law 14838
subst 14759 14755 14752 14837 14839
+ 14722 1
+ 5 14831
= 14841 14842
spec 22 14704 11369
spec 14843 51 14844
subst 14751 14756 14753 14840 14845
subst 14751 14753 14743 14754 14846
refl 14747
law 14848
subst 14750 14746 14743 14847 14849
+ 14723 1
+ 5 14841
= 14851 14852
spec 22 14705 11369
spec 14853 51 14854
subst 14742 14747 14744 14850 14855
subst 14742 14744 14734 14745 14856
refl 14738
law 14858
subst 14741 14737 14734 14857 14859
+ 14724 1
+ 5 14851
= 14861 14862
spec 22 14706 11369
spec 14863 51 14864
subst 14733 14738 14735 14860 14865
subst 14733 14735 14708 14736 14866
refl 14729
law 14868
subst 14732 14728 14708 14867 14869
+ 14725 1
+ 51 14861
= 14871 14872
spec 13366 14707 13367
spec 14873 51 14874
subst 14727 14729 14709 14870 14875
s 14708
= 1 14726
+ 14708 0
s 14879
+ 14725 0
s 14881
= 14882 198
add0 14708
law 14884
refl 14880
law 14886
subst 14883 14879 14708 14885 14887
addS 14708 0
law 14889
subst 14727 14880 14877 14888 14890
refl 14718
law 14892
subst 14878 14718 14877 14891 14893
= 14715 198
= 14714 1
+ 1 14693
+ 1 14897
+ 51 14898
* 221 14899
+ 5 344
+ 5 14901
+ 51 14902
* 11583 14903
= 14904 1
+ 1 14703
+ 14899 14906
+ 5 14720
+ 14903 14908
= 14909 1
+ 14898 14906
+ 51 14911
+ 14902 14908
+ 51 14913
= 14914 221
= 14913 1
+ 14897 14906
+ 1 14917
+ 14901 14908
+ 5 14919
= 14920 8
= 14919 1
+ 14693 14906
+ 1 14923
+ 344 14908
+ 5 14925
= 14926 8
+ 344 8
+ 5 14764
= 14928 14929
spec 14771 1 14772
spec 14930 14703 14931
refl 14924
law 14933
subst 14927 14923 14705 14932 14934
+ 14901 1
= 14936 14929
spec 22 14693 11369
spec 14937 14906 14938
subst 14922 14924 14706 14935 14939
refl 14918
law 14941
subst 14921 14917 14706 14940 14942
+ 14902 1
+ 5 14936
= 14944 14945
spec 22 14897 11369
spec 14946 14906 14947
subst 14916 14918 14707 14943 14948
refl 14912
law 14950
subst 14915 14911 14707 14949 14951
+ 14903 1
+ 51 14944
= 14953 14954
spec 13366 14898 13367
spec 14955 14906 14956
subst 14910 14912 14708 14952 14957
* 51 14899
* 1 14899
+ 14959 14960
* 51 14903
* 5 14903
+ 14962 14963
= 14964 1
+ 14899 14960
+ 14903 14963
= 14967 14953
= 14963 1
* 1 14898
+ 52 14970
* 5 14902
+ 11419 14972
= 14973 1
+ 1 14970
+ 5 14972
= 14976 8
= 14972 1
* 1 14897
+ 14693 14979
* 5 14901
+ 344 14981
= 14982 14764
* 5 8
+ 344 59
= 14984 14985
spec 73 1 11473
spec 14986 14693 14987
refl 14980
law 14989
subst 14983 14979 14702 14988 14990
spec 14986 14897 14987
subst 14978 14980 14703 14991 14992
refl 14975
law 14994
subst 14977 14970 14703 14993 14995
+ 1 14972
= 14973 14997
refl 14971
law 14999
subst 14998 52 1 11481 15000
subst 14974 14975 14906 14996 15001
spec 11488 14898 11489
subst 14969 14971 14906 15002 15003
refl 14966
law 15005
subst 14968 14960 14906 15004 15006
+ 1 14963
= 14964 15008
= 14962 1
* 51 14898
+ 13475 15011
* 51 14902
+ 13475 15013
= 15014 1
+ 51 15011
+ 51 15013
= 15017 221
= 15013 1
* 51 14897
+ 55 15020
* 51 14901
+ 11869 15022
= 15023 1
+ 1 15020
+ 5 15022
= 15026 8
= 15022 1
* 51 14693
+ 55 15029
* 51 344
+ 11869 15031
= 15032 1
+ 1 15029
+ 5 15031
= 15035 8
spec 56 14693 1611
refl 15034
law 15038
subst 15036 15029 14693 15037 15039
+ 1 15031
= 15032 15041
refl 15030
law 15043
subst 15042 55 1 11951 15044
subst 15033 15034 14897 15040 15045
spec 12813 1 12814
spec 12812 14693 15047
subst 15028 15030 14897 15046 15048
refl 15025
law 15050
subst 15027 15020 14897 15049 15051
+ 1 15022
= 15023 15053
refl 15021
law 15055
subst 15054 55 1 11951 15056
subst 15024 15025 14898 15052 15057
spec 12812 14897 15047
subst 15019 15021 14898 15058 15059
refl 15016
law 15061
subst 15018 15011 14898 15060 15062
+ 1 15013
= 15014 15064
refl 15012
law 15066
subst 15065 13475 51 13490 15067
subst 15015 15016 14899 15063 15068
spec 13497 14898 13498
subst 15010 15012 14899 15069 15070
refl 14961
law 15072
subst 15009 14959 14899 15071 15073
subst 14965 14966 14907 15007 15074
spec 11587 1 11588
spec 11586 14899 15076
subst 14905 14961 14907 15075 15077
subst 14905 14907 14708 14958 15078
* 221 14710
* 11583 14713
= 15081 11584
= 14713 1
* 221 221
* 11583 11583
= 15085 1
+ 221 14897
spec 13365 14897 13931
* 1 221
+ 13495 15089
* 51 11583
* 5 11583
+ 15091 15092
= 15093 1
+ 221 15089
+ 11583 15092
= 15096 13364
= 15092 1
+ 52 14693
+ 11419 344
+ 1 344
= 15100 15101
refl 15099
law 15103
subst 15102 52 1 11481 15104
spec 11488 1 11489
subst 15098 15099 14897 15105 15106
refl 15095
law 15108
subst 15097 15089 14897 15107 15109
+ 1 15092
= 15093 15111
= 15091 1
+ 13475 11869
= 15114 1
+ 51 55
+ 51 11869
= 15117 221
refl 15116
law 15119
subst 15118 55 1 11951 15120
+ 1 11869
= 15114 15122
refl 13496
law 15124
subst 15123 13475 51 13490 15125
subst 15115 15116 221 15121 15126
spec 13497 1 13498
subst 15113 13496 221 15127 15128
refl 15090
law 15130
subst 15112 13495 221 15129 15131
subst 15094 15095 15087 15110 15132
spec 11586 221 15076
subst 15086 15090 15087 15133 15134
subst 15086 15087 14899 15088 15135
* 221 198
* 11583 6
= 15138 11584
refl 15137
law 15140
subst 15139 198 221 13954 15141
* 1 6
= 14713 15143
refl 14710
law 15145
subst 15144 198 221 13954 15146
subst 15083 15137 15084 15142 15147
subst 15083 15084 14899 15136 15148
refl 15080
law 15150
subst 15082 14710 14899 15149 15151
* 1 14713
= 14714 15153
refl 14711
law 15155
subst 15154 198 221 13954 15156
subst 14896 15080 14900 15152 15157
subst 14896 14900 14708 15079 15158
refl 14712
law 15160
subst 14895 14711 14708 15159 15161
subst 14717 14877 14718 14894 15162
subst 14717 14718 14709 14876 15163
subst 14716 14712 14709 15164 15161
+ 51 221
+ 51 14897
* 15166 15167
+ 51 11583
+ 51 14901
* 15169 15170
= 15171 1
+ 1 14906
+ 51 15173
+ 15167 15174
+ 5 14908
+ 51 15176
+ 15170 15177
= 15178 1
+ 14897 15174
+ 51 15180
+ 14901 15177
+ 51 15182
= 15183 221
= 15182 1
+ 14693 15174
+ 1 15186
+ 344 15177
+ 5 15188
= 15189 8
= 15188 1
+ 14693 15173
+ 51 15192
+ 344 15176
+ 51 15194
= 15195 221
= 15194 1
spec 14930 14906 14931
subst 15197 14924 14706 14935 15198
refl 15193
law 15200
subst 15196 15192 14706 15199 15201
spec 14766 15173 14773
subst 15191 15193 14734 15202 15203
refl 15187
law 15205
subst 15190 15186 14734 15204 15206
spec 14937 15174 14938
subst 15185 15187 14735 15207 15208
subst 15185 14735 14708 14736 15209
refl 15181
law 15211
subst 15184 15180 14708 15210 15212
+ 15170 1
+ 51 14936
= 15214 15215
spec 13366 14897 13367
spec 15216 15174 15217
subst 15179 15181 14709 15213 15218
* 51 15167
* 221 15167
+ 15220 15221
* 51 15170
* 11583 15170
+ 15223 15224
= 15225 1
+ 15167 15221
+ 15170 15224
= 15228 15214
= 15224 1
+ 1 14702
+ 15167 15231
+ 5 14719
+ 15170 15233
= 15234 1
+ 14897 15231
+ 51 15236
+ 14901 15233
+ 51 15238
= 15239 221
= 15238 1
+ 14693 15231
+ 1 15242
+ 344 15233
+ 5 15244
= 15245 8
spec 14930 14702 14931
refl 15243
law 15248
subst 15246 15242 14906 15247 15249
spec 14937 15231 14938
subst 15241 15243 15173 15250 15251
refl 15237
law 15253
subst 15240 15236 15173 15252 15254
spec 15216 15231 15217
subst 15235 15237 15174 15255 15256
* 1 15167
+ 15220 15258
* 5 15170
+ 15223 15260
= 15261 1
+ 15167 15258
+ 15170 15260
= 15264 15214
= 15260 1
+ 52 14979
+ 11419 14981
= 15268 1
+ 1 14979
+ 5 14981
= 15271 8
refl 15270
law 15273
subst 15272 14979 14702 14988 15274
+ 1 14981
= 15268 15276
refl 15267
law 15278
subst 15277 52 1 11481 15279
subst 15269 15270 15231 15275 15280
spec 11488 14897 11489
subst 15266 15267 15231 15281 15282
refl 15263
law 15284
subst 15265 15258 15231 15283 15285
+ 1 15260
= 15261 15287
= 15223 1
+ 13475 15020
+ 13475 15022
= 15291 1
+ 51 15020
+ 51 15022
= 15294 221
refl 15293
law 15296
subst 15295 15020 14897 15049 15297
= 15291 15053
refl 15290
law 15300
subst 15299 13475 51 13490 15301
subst 15292 15293 15167 15298 15302
spec 13497 14897 13498
subst 15289 15290 15167 15303 15304
refl 15259
law 15306
subst 15288 15220 15167 15305 15307
subst 15262 15263 15232 15286 15308
spec 11586 15167 15076
subst 15230 15259 15232 15309 15310
subst 15230 15232 15174 15257 15311
refl 15227
law 15313
subst 15229 15221 15174 15312 15314
+ 1 15224
= 15225 15316
refl 15222
law 15318
subst 15317 15220 15167 15305 15319
subst 15226 15227 15175 15315 15320
* 15169 1
+ 55 11584
= 15322 15323
spec 11587 221 11588
spec 15324 15167 15325
subst 15172 15222 15175 15321 15326
subst 15172 15175 14709 15219 15327
* 198 1
s 15329
* 15166 15330
* 15169 14699
= 15332 15322
= 14699 1
+ 14897 51
+ 14901 51
= 15336 1
+ 51 14693
+ 1 15338
spec 12845 14693 12847
+ 14693 51
+ 1 15341
+ 344 51
+ 5 15343
= 15344 8
= 14764 15101
spec 15 14693 1611
spec 15346 51 15347
refl 15342
law 15349
subst 15345 15341 15338 15348 15350
spec 14937 51 14938
subst 15337 15342 15339 15351 15352
subst 15337 15339 15167 15340 15353
s 14897
= 1 15336
+ 14897 0
s 15357
+ 14901 0
s 15359
= 15360 198
add0 14897
law 15362
refl 15358
law 15364
subst 15361 15357 14897 15363 15365
addS 14897 0
law 15367
subst 15337 15358 15355 15366 15368
refl 15335
law 15370
subst 15356 15335 15355 15369 15371
= 14699 198
= 14698 1
* 221 1
* 11583 5
= 15376 1
+ 55 14693
+ 11869 344
= 15379 15101
refl 15378
law 15381
subst 15380 55 1 11951 15382
spec 11586 1 15076
subst 15377 15378 14897 15383 15384
= 14698 64
refl 15329
law 15387
subst 15386 198 221 13954 15388
subst 15374 15375 14897 15385 15389
refl 15330
law 15391
subst 15373 15329 14897 15390 15392
subst 15334 15355 15335 15372 15393
subst 15334 15335 15167 15354 15394
refl 15331
law 15396
subst 15333 15330 15167 15395 15397
* 1 14699
= 14700 15399
s 198
= 14697 1
+ 221 51
+ 11583 51
= 15404 1
+ 51 13935
+ 51 13907
= 15407 221
refl 15406
law 15409
subst 15408 13935 221 13937 15410
spec 13365 51 13931
subst 15405 15406 15166 15411 15412
s 221
= 1 15404
+ 221 0
s 15416
+ 11583 0
s 15418
= 15419 198
add0 221
law 15421
refl 15417
law 15423
subst 15420 15416 221 15422 15424
addS 221 0
law 15426
subst 15405 15417 15414 15425 15427
refl 15403
law 15429
subst 15415 15403 15414 15428 15430
= 14697 198
refl 15401
law 15433
subst 15432 198 221 13954 15434
subst 15402 15414 15403 15431 15435
subst 15402 15403 15166 15413 15436
* 15401 15330
refl 15438
law 15439
subst 15400 15401 15166 15437 15440
subst 14701 15331 15168 15398 15441
subst 14701 15168 14709 15328 15442
subst 14701 14709 14712 15165 15443
subst 14696 198 5 6954 15444
mp 14689 14690 15445
intro 15446
mp 14686 1611 15447
intro 15448
gen 15449
mp 201 6947 15450
intro 15451
dne 15452
intro 15453
gen 15454
mp 352 14680 15455
intro 15456
spec 203 1 1611
mp 197 15458 6891
intro 15459
gen 15460
mp 343 15457 15461
intro 15462
imp 321 89
all 15464
= 10037 17
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
imp 621 15470
imp 15471 89
imp 15472 89
all 15473
imp 15474 89
* 198 5
spec 305 15476 1611
spec 15475 17 15477
imp 629 89
all 15479
imp 15480 89
spec 15479 1 1611
imp 10044 629
* 386 1
+ 15484 5
= 15485 517
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
imp 9036 15490
imp 15491 89
imp 15492 9435
all 15493
= 314 524
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 312 15499
imp 15500 89
= 524 323
imp 15502 89
all 15503
imp 15504 89
imp 15505 89
imp 312 15506
imp 15507 89
imp 15501 15508
all 15509
all 15510
spec 334 117 1611
spec 15511 17 15512
spec 15494 5 15513
spec 15483 1 15514
mp 321 15515 1611
mp 330 15482 15516
intro 15517
mp 15481 1611 15518
intro 15519
gen 15520
mp 15465 15478 15521
intro 15522
dne 15523
gen 15524
gen 15525
gen 15526
mp 341 15463 15527
intro 15528
mp 320 1611 10183
intro 15530
dne 15531
mp 312 1611 15532
mp 318 1611 1611
intro 15534
intro 15535
mp 320 1611 15536
intro 15537
dne 15538
spec 469 1 1611
= 1 10196
subst 15541 314 132 1611 10204
subst 6595 314 323 10205 15542
mp 324 15540 15543
intro 15544
mp 471 1611 15545
intro 15546
gen 15547
mp 317 15539 15548
intro 15549
dne 15550
mp 327 15533 15551
intro 15552
intro 15553
gen 15554
gen 15555
gen 15556
gen 15557
mp 335 15529 15558
intro 15559
= 294 173
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 292 15565
imp 15566 89
imp 15567 89
all 15568
imp 15569 89
imp 304 15570
all 15571
= 6959 0
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
imp 6958 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
ind 304
+ 58 0
= 15584 0
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
imp 225 15589
imp 15590 89
spec 15580 0 1611
mp 225 1611 13875
* 198 0
+ 15594 0
= 15595 0
spec 15586 0 1611
* 6 0
+ 15598 0
= 15599 1
mul0 198
law 15601
add0 15594
law 15603
subst 15600 15594 0 15602 15604
mp 15596 15597 15605
intro 15606
mp 15588 15593 15607
intro 15608
mp 15591 15592 15609
intro 15610
mp 15582 15583 15611
+ 576 5
= 15613 288
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
imp 6974 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
mp 298 1611 1611
intro 15624
intro 15625
mp 300 1611 15626
intro 15627
dne 15628
+ 10237 5
= 15630 566
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 6989 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
= 6 288
imp 15641 89
s 173
+ 15643 1
= 15644 566
imp 15645 89
all 15646
imp 15647 89
+ 576 173
= 15649 288
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 15648 15654
imp 15655 89
spec 15638 6 1611
imp 13906 89
+ 3252 1
= 15659 5
imp 15660 89
all 15661
imp 15662 89
imp 15658 15663
imp 6755 15664
spec 215 6 1611
spec 15665 288 15666
mp 9403 15667 1611
mp 15642 15668 1611
mp 15648 1611 15669
+ 293 6
= 15671 173
spec 15651 1 1611
+ 573 173
= 15674 1
s 294
s 10226
= 15677 198
refl 15676
law 15679
subst 15678 294 17 1611 15680
addS 293 5
law 15682
subst 15675 15676 173 15681 15683
mp 15672 15673 15684
intro 15685
mp 15653 15670 15686
intro 15687
mp 15656 15657 15688
intro 15689
mp 15640 1611 15690
intro 15691
+ 576 0
= 15693 288
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
imp 6534 15698
imp 15699 89
spec 15638 0 1611
spec 225 117 1611
mp 6534 1611 15702
* 288 198
+ 15704 0
= 15705 173
spec 15695 198 1611
+ 10650 0
= 15708 1
+ 293 288
= 10494 1
+ 64 1
+ 64 173
= 15712 15713
= 1 566
= 1 173
refl 6
law 15717
subst 15716 6 288 1611 15718
refl 288
law 15720
subst 15715 288 6 15719 15721
+ 58 6
refl 15723
law 15724
subst 15714 6 288 15722 15725
subst 15711 15671 173 15684 15726
mulS 288 1
law 15728
add0 15704
law 15730
subst 15709 15704 15710 15729 15731
subst 15709 15710 173 15727 15732
mp 15706 15707 15733
intro 15734
mp 15697 15703 15735
intro 15736
mp 15700 15701 15737
intro 15738
mp 15640 1611 15739
intro 15740
mp 15642 15692 15741
intro 15742
dne 15743
mp 15640 1611 15744
intro 15745
gen 15746
mp 297 15629 15747
intro 15748
dne 15749
intro 15750
mp 300 1611 10384
intro 15752
dne 15753
mp 292 15751 15754
mp 15623 1611 15755
intro 15756
gen 15757
mp 303 1611 15758
intro 15759
dne 15760
intro 15761
gen 15762
mp 15572 15612 15763
gen 15764
mp 306 15560 15765
intro 15766
= 8 288
imp 15768 89
all 15769
imp 15770 89
imp 15771 273
imp 234 15772
all 15773
imp 15774 277
imp 15775 89
imp 15776 89
imp 234 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 285 15782
all 15783
imp 733 273
imp 234 15785
all 15786
imp 15787 205
imp 15788 89
imp 15789 89
imp 234 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
ind 285
= 59 173
imp 15797 89
all 15798
imp 15799 89
imp 733 15800
imp 234 15801
all 15802
imp 107 89
imp 15803 15804
imp 15805 89
imp 15806 89
imp 225 15807
imp 15808 89
spec 15793 198 1611
= 221 0
imp 15811 89
all 15812
imp 15813 89
spec 186 0 1611
spec 6543 1 6544
spec 6542 0 15816
mp 234 15817 1611
mp 733 15818 1611
mp 15814 15815 15819
intro 15820
dne 15821
intro 15822
intro 15823
gen 15824
mp 15803 1611 15825
mp 107 15826 10019
intro 15827
mp 15806 15593 15828
intro 15829
mp 15809 15810 15830
intro 15831
mp 15795 15796 15832
= 8 566
imp 15834 89
all 15835
imp 15836 89
imp 15837 273
imp 234 15838
all 15839
imp 640 89
imp 15840 15841
imp 15842 89
imp 15843 89
imp 234 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
* 5 173
= 221 15850
imp 15851 89
all 15852
imp 15853 89
* 17 288
= 59 15855
imp 15856 89
all 15857
imp 15858 89
imp 15771 15859
imp 234 15860
all 15861
= 118 15850
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 15862 15867
imp 15868 89
imp 15869 89
imp 15854 15870
imp 15871 89
spec 15847 15143 1611
spec 241 1 1611
spec 240 6 15874
mp 234 15875 1611
spec 225 5 1611
mp 6911 15876 15877
mp 15854 1611 15878
imp 15716 89
= 70 117
imp 15881 89
all 15882
imp 15883 89
= 70 153
imp 15885 89
all 15886
imp 15887 89
imp 15884 15888
spec 254 1 1611
spec 253 5 15890
spec 15889 173 15891
imp 368 421
imp 234 15893
spec 15894 1 1611
mp 234 15895 1611
spec 256 17 13195
spec 214 173 10757
mp 15771 15898 1611
mp 15880 15899 1611
mp 292 15897 15900
mp 269 15896 15901
mp 273 15892 15902
mp 15859 1611 15903
intro 15904
= 64 15850
spec 15857 5 1611
= 4787 15855
subst 5808 1 173 1611 5817
* 1 288
= 293 15910
spec 66 173 1611
spec 15911 5 15912
subst 15908 173 1 15909 15913
mp 15906 15907 15914
intro 15915
mp 15859 1611 15916
intro 15917
mp 15880 15905 15918
intro 15919
dne 15920
intro 15921
intro 15922
gen 15923
mp 15862 1611 15924
= 8 15850
imp 15926 89
all 15927
imp 15928 89
spec 8774 1 8775
spec 7706 15143 15930
mp 126 15931 1611
spec 264 1 1611
spec 263 6 15933
mp 6911 15934 15877
mp 15929 15932 15935
mp 15866 15925 15936
intro 15937
mp 15869 15879 15938
intro 15939
mp 15872 15873 15940
intro 15941
intro 15942
mp 126 1611 1611
intro 15944
intro 15945
mp 278 1611 15946
intro 15947
dne 15948
mp 126 15943 15949
intro 15950
mp 276 1611 1611
intro 15952
intro 15953
mp 278 1611 15954
intro 15955
dne 15956
mp 276 15951 15957
intro 15958
mp 279 1611 1611
intro 15960
intro 15961
mp 281 1611 15962
intro 15963
dne 15964
mp 279 15959 15965
intro 15966
mp 281 1611 9364
intro 15968
dne 15969
mp 234 15967 15970
intro 15971
mp 282 15972 1611
mp 15849 1611 15973
intro 15974
gen 15975
mp 284 1611 15976
intro 15977
dne 15978
intro 15979
gen 15980
mp 15784 15833 15981
gen 15982
mp 287 15767 15983
intro 15984
+ 11422 1
= 15986 69
imp 15987 89
all 15988
imp 15989 89
= 25 11422
imp 15991 89
all 15992
imp 15993 89
= 118 12217
imp 15995 89
all 15996
imp 15997 89
+ 12217 1
= 15999 5
imp 16000 89
all 16001
imp 16002 89
imp 16003 126
imp 15998 16004
spec 7707 11419 7708
spec 16005 59 16006
= 5 11419
spec 10760 11419 10761
= 1 11422
refl 11419
law 16011
subst 16010 11419 5 11445 16012
mp 16008 16009 16013
mp 15994 16007 16014
= 15999 153
imp 16016 89
all 16017
imp 16018 89
imp 234 16019
imp 7761 16020
= 152 793
imp 16022 89
all 16023
imp 16024 89
imp 113 16025
imp 7765 16026
all 16027
= 6124 153
imp 16029 89
all 16030
imp 16031 89
imp 113 16032
imp 6586 16033
all 16034
all 16035
spec 162 5 1611
spec 16036 5 16037
spec 16028 51 16038
spec 16021 1 16039
mp 9395 16040 9397
mp 234 16041 1611
mp 15990 16015 16042
intro 16043
gen 16044
gen 16045
mp 265 15985 16046
intro 16047
+ 13909 1
= 16049 13907
imp 16050 89
all 16051
imp 16052 89
= 5419 18
imp 16054 89
all 16055
imp 16056 89
imp 16057 7704
all 16058
spec 171 5 1611
spec 16059 1 16060
spec 169 51 16061
= 174 13907
imp 16063 89
all 16064
imp 16065 89
= 16049 173
imp 16067 89
all 16068
imp 16069 89
+ 12368 1
= 16071 288
imp 16072 89
all 16073
imp 16074 89
= 16071 5
imp 16076 89
all 16077
imp 16078 89
imp 6755 16079
imp 16075 16080
+ 11595 1
= 16082 17
imp 16083 89
all 16084
imp 16085 89
= 16082 5
imp 16087 89
all 16088
imp 16089 89
imp 113 16090
imp 16086 16091
all 16092
spec 130 13907 1611
spec 16093 6 16094
spec 16081 13935 16095
= 13907 6
imp 13911 16079
spec 115 13907 1611
spec 16098 6 16099
subst 15716 6 11583 13924 15718
subst 13911 11583 6 16101 13908
mp 16097 16100 16102
mp 16070 16096 16103
= 7 13907
imp 16105 89
all 16106
imp 16107 89
imp 191 6755
imp 6603 16109
spec 7556 198 7557
spec 16110 13935 16111
mp 178 16112 1611
= 198 13935
imp 13934 191
spec 115 198 1611
spec 16115 13935 16116
subst 13938 13935 221 13937 13952
subst 13934 221 13935 16118 13954
mp 16114 16117 16119
mp 16108 16113 16120
mp 16066 16104 16121
mp 16053 16062 16122
intro 16123
gen 16124
gen 16125
mp 258 16048 16126
intro 16127
= 795 353
imp 16129 89
all 16130
imp 16131 89
* 117 64
= 16133 69
spec 16130 64 1611
* 132 4939
= 16136 1
* 243 5
* 793 17
= 16139 4787
refl 16138
law 16141
subst 16140 243 17 1611 16142
= 1 16139
spec 12718 1 12719
spec 4877 5 16145
subst 16144 16138 16133 16146 16142
subst 16137 16138 69 16143 16147
mp 16134 16135 16148
intro 16149
mp 16132 1611 16150
intro 16151
gen 16152
mp 246 1611 16153
intro 16154
dne 16155
intro 16156
gen 16157
gen 16158
gen 16159
mp 255 16128 16160
intro 16161
+ 13475 1
= 16163 69
imp 16164 89
all 16165
imp 16166 89
= 221 13475
imp 16168 89
all 16169
imp 16170 89
= 16163 5
imp 16172 89
all 16173
imp 16174 89
imp 16175 234
imp 16171 16176
spec 6543 13475 6544
spec 16177 59 16178
= 51 13475
= 51 1
imp 16181 234
spec 115 51 1611
spec 16182 13475 16183
= 1 13475
refl 13475
law 16186
subst 16185 13475 51 13490 16187
mp 16180 16184 16188
mp 16171 16179 16189
= 16163 153
imp 16191 89
all 16192
imp 16193 89
imp 234 16194
imp 498 16195
= 10960 793
imp 16197 89
all 16198
imp 16199 89
imp 113 16200
imp 364 16201
all 16202
spec 10975 5 10976
spec 16203 51 16204
spec 16196 1 16205
mp 230 16206 1611
mp 234 16207 1611
mp 16167 16190 16208
intro 16209
intro 16210
gen 16211
gen 16212
mp 242 16162 16213
intro 16214
gen 6917
mp 226 16215 16216
intro 16217
spec 7556 1 7557
spec 7615 5 16219
spec 9835 1 9836
mp 113 16221 1611
mp 192 16222 1611
mp 191 16220 16223
mp 209 16224 1611
mp 7640 7641 16225
intro 16226
dne 16227
intro 16228
intro 16229
gen 16230
gen 16231
mp 220 16218 16232
intro 16233
mp 197 15458 1611
= 567 117
imp 16236 89
all 16237
imp 16238 89
spec 16237 1 1611
+ 566 5
= 16241 1
= 1 138
refl 140
law 16244
subst 16243 140 17 1611 16245
subst 974 17 140 16246 3125
= 16241 133
+ 51 5461
+ 117 198
+ 132 6
= 1 16251
= 16251 1
+ 117 221
+ 132 11583
= 16255 1
+ 51 118
+ 51 5418
= 16258 221
spec 4904 1 4905
refl 16257
law 16261
subst 16259 118 5461 16260 16262
+ 132 221
+ 51 133
= 16264 16265
spec 11819 51 11820
spec 16266 1 16267
subst 16256 16257 16249 16263 16268
= 16251 133
refl 16250
law 16271
subst 16270 198 221 13954 16272
subst 16253 16254 16249 16269 16273
subst 16252 16250 16249 16274 16272
+ 12172 1
+ 11565 5
= 16277 1
+ 11565 1
= 16279 16265
spec 13366 117 13367
spec 16280 1 16281
subst 16278 16257 16249 16263 16282
= 16241 13
refl 670
law 16285
subst 16284 288 12172 12383 16286
subst 16242 16276 16249 16283 16287
subst 16242 16249 16250 16275 16288
subst 16248 198 5 6954 16289
subst 16242 140 17 16247 16290
mp 7610 16240 16291
intro 16292
mp 16239 1611 16293
intro 16294
gen 16295
mp 201 16235 16296
intro 16297
dne 16298
mp 7613 1611 16299
intro 16300
= 117 118
subst 16302 0 1 6889 7899
subst 3040 25 5 1611 16303
mp 37 1611 16304
intro 16305
dne 16306
mp 7613 1611 16307
intro 16308
mp 197 16301 16309
intro 16310
dne 16311
mp 7613 1611 16312
intro 16313
gen 16314
mp 112 1611 16315
intro 16316
dne 16317
intro 16318
intro 16319
gen 16320
gen 16321
mp 216 16234 16322
intro 16323
imp 191 89
= 8 173
imp 16326 89
all 16327
imp 16328 89
imp 16325 16329
all 16330
imp 211 16331
all 16332
imp 102 89
imp 16334 733
all 16335
ind 211
mp 102 1611 6821
intro 16338
dne 16339
intro 16340
gen 16341
mp 16336 16337 16342
= 25 288
imp 16344 89
all 16345
imp 16346 89
spec 180 1 1611
spec 179 17 16348
imp 15841 368
spec 16350 1 1611
imp 640 6566
spec 180 17 1611
spec 16352 1 16353
mp 126 16354 1611
subst 6538 198 5 6954 16355
mp 7613 1611 16356
intro 16357
mp 277 16351 16358
mp 269 16349 16359
subst 15837 198 5 6954 16360
mp 16347 1611 16361
intro 16362
gen 16363
mp 201 16235 16364
intro 16365
dne 16366
mp 16329 1611 16367
intro 16368
spec 102 6 1611
subst 15771 0 1 6889 16370
mp 16329 1611 16371
intro 16372
mp 197 16369 16373
intro 16374
dne 16375
intro 16376
gen 16377
intro 16378
gen 16379
mp 16333 16343 16380
mp 212 16324 16381
intro 16382
= 198 0
imp 16384 89
= 6 198
imp 16386 89
all 16387
imp 16388 89
imp 16385 16389
imp 203 16390
all 16391
imp 6868 89
= 0 198
imp 16394 89
all 16395
imp 16396 89
imp 16393 16397
ind 203
mp 6868 1611 5778
intro 16400
dne 16401
intro 16402
mp 16398 16399 16403
= 198 198
spec 16387 1 1611
refl 198
law 16407
mp 16405 16406 16408
intro 16409
intro 16410
intro 16411
gen 16412
mp 16392 16404 16413
mp 204 16383 16414
intro 16415
mp 191 16220 1611
spec 115 1 1611
spec 114 5 16418
mp 5808 16419 5922
mp 209 16417 16420
mp 7640 7641 16421
intro 16422
intro 16423
gen 16424
gen 16425
mp 195 16416 16426
intro 16427
nz 1
law 16429
+ 5 198
= 16431 7995
+ 1 6
= 16433 13940
= 6 0
imp 16434 16435
+ 1 173
= 16437 13
= 173 5
imp 16438 16439
all 16440
spec 46 198 1611
spec 16441 0 16442
spec 16436 5 16443
+ 17 6
= 16445 1
subst 13890 5 7995 8001 1611
+ 17 11583
= 16448 1
+ 17 221
= 16450 13900
spec 11669 51 11670
spec 16451 1 16452
subst 16449 12844 13887 13898 16453
= 16445 25
refl 16431
law 16456
subst 16455 198 221 13954 16457
subst 16446 12843 13887 16454 16458
subst 16446 13887 7 13929 16459
subst 16446 7 7995 16447 16460
mp 16432 16444 16461
mp 16384 16430 16462
mp 89 1611 16463
intro 16464
gen 16465
mp 184 1611 16466
intro 16467
dne 16468
intro 16469
gen 16470
mp 187 16428 16471
intro 16472
spec 6601 1 1611
+ 288 5
= 16475 198
subst 1001 5 25 7874 5921
= 16475 1
+ 51 42
s 25
s 140
= 1 16481
= 16481 1
+ 42 51
+ 852 51
= 16485 1
+ 1 13891
spec 12845 17 12847
+ 1 13909
+ 5 12368
= 16490 8
refl 16489
law 16492
subst 16491 13909 13891 14318 16493
= 7642 11667
spec 22 17 11369
spec 16495 51 16496
subst 16486 16489 16487 16494 16497
subst 16486 16487 16479 16488 16498
s 42
= 1 16485
+ 42 0
s 16502
+ 852 0
s 16504
= 16505 198
add0 42
law 16507
refl 16503
law 16509
subst 16506 16502 42 16508 16510
addS 42 0
law 16512
subst 16486 16503 16500 16511 16513
refl 16484
law 16515
subst 16501 16484 16500 16514 16516
= 16481 198
refl 16480
law 16519
subst 16518 25 42 7183 16520
subst 16483 16500 16484 16517 16521
subst 16483 16484 16479 16499 16522
subst 16482 16480 16479 16523 16520
+ 12172 5
= 16525 1
+ 51 140
= 16527 221
refl 13900
law 16529
subst 16528 25 42 7183 16530
= 16276 16257
spec 13366 17 13367
spec 16532 1 16533
subst 16526 13900 16479 16531 16534
= 16475 13
refl 174
law 16537
subst 16536 173 13891 14331 16538
subst 16478 13899 16479 16535 16539
subst 16478 16479 16480 16524 16540
subst 16476 25 5 16477 16541
mp 175 16474 16542
intro 16543
mp 6603 1611 16544
intro 16545
gen 16546
mp 112 1611 16547
intro 16548
dne 16549
intro 16550
gen 16551
gen 16552
mp 181 16473 16553
intro 16554
spec 135 1 1611
+ 118 5
= 16557 18
= 5419 118
= 5418 117
imp 16559 16560
= 7780 8
= 5287 5
imp 16562 16563
all 16564
spec 40 118 1611
spec 16565 17 16566
spec 16561 5 16567
+ 5418 17
= 16569 1
+ 1 852
+ 138 5
= 1 16572
= 16572 1
+ 766 5
= 16575 1
+ 5 5461
spec 32 117 11685
+ 17 5418
= 16579 25
refl 11667
law 16581
subst 16580 118 5461 16260 16582
+ 17 133
= 7651 16584
spec 11333 117 11334
spec 16585 1 16586
subst 16576 11667 16577 16583 16587
subst 16576 16577 16571 16578 16588
= 16572 13
refl 164
law 16591
subst 16590 140 852 7470 16592
subst 16574 7642 16571 16589 16593
subst 16573 164 16571 16594 16592
+ 5461 5
+ 7521 17
= 16597 1
+ 1 140
+ 5 138
= 16600 8
refl 16599
law 16602
subst 16601 140 852 7470 16603
+ 7521 1
= 16605 5402
spec 22 117 11369
spec 16606 5 16607
subst 16598 16599 16571 16604 16608
= 16569 42
refl 16557
law 16611
subst 16610 118 5461 16260 16612
subst 16570 16596 16571 16609 16613
subst 16570 16571 164 16595 16614
subst 16570 164 18 1611 16615
mp 16558 16568 16616
mp 119 16556 16617
intro 16618
mp 137 1611 16619
intro 16620
gen 16621
mp 167 1611 16622
intro 16623
dne 16624
intro 16625
gen 16626
gen 16627
gen 16628
mp 172 16555 16629
intro 16630
+ 1179 1
= 16632 151
imp 16633 89
all 16634
imp 16635 89
+ 4536 1
= 16637 1179
imp 16638 89
all 16639
imp 16640 89
+ 4789 795
+ 1179 16642
= 16643 151
spec 16639 16642 1611
+ 1163 64
+ 4536 16646
= 16647 4814
= 1 5285
refl 480
law 16650
subst 16649 480 132 1611 16651
subst 1713 132 480 16652 6723
* 5285 5
+ 1163 16654
+ 4536 16655
* 5285 1
= 16656 16657
= 1 5418
refl 118
law 16660
subst 16659 118 17 1611 16661
subst 974 17 118 16662 3125
= 16656 1
+ 4789 4729
+ 4803 16665
+ 64 16666
* 480 118
* 5285 5418
= 1 16669
= 16669 1
* 7528 5461
+ 17 517
* 16673 7521
= 16674 1
+ 64 4789
+ 4803 4729
+ 16676 16677
+ 4939 1163
+ 4805 4740
+ 16679 16680
= 16681 1
+ 4789 16677
+ 64 16683
+ 1163 16680
+ 4939 16685
= 16686 12057
+ 1163 4888
+ 4805 13351
= 16688 16689
spec 14374 4803 14375
spec 16690 4729 16691
refl 16684
law 16693
subst 16687 16683 16666 16692 16694
+ 16679 1
+ 4939 13351
= 16696 16697
spec 12163 4789 12164
spec 16698 16677 16699
subst 16682 16684 16667 16695 16700
* 5 5461
* 369 5461
+ 16702 16703
* 17 7521
* 517 7521
+ 16705 16706
= 16707 1
+ 16676 16703
+ 16679 16706
= 16710 16696
= 16706 1
+ 770 1179
+ 1086 4536
= 16714 1
+ 4803 1179
+ 4805 4536
= 16717 4888
spec 4797 117 4798
refl 16716
law 16720
subst 16718 1179 4729 16719 16721
+ 1 4536
= 16714 16723
refl 16713
law 16725
subst 16724 770 4803 4816 16726
subst 16715 16716 16677 16722 16727
* 517 8
+ 1086 1088
= 16729 16730
spec 8698 1 8699
spec 16731 117 16732
subst 16712 16713 16677 16728 16733
refl 16709
law 16735
subst 16711 16703 16677 16734 16736
+ 1 16706
= 16707 16738
= 16705 1
+ 59 4789
+ 69 1163
= 16742 14197
refl 16741
law 16744
subst 16743 59 64 13411 16745
spec 11436 1 11437
spec 72 117 16747
subst 16740 16741 16676 16746 16748
refl 16704
law 16750
subst 16739 16702 16676 16749 16751
subst 16708 16709 16678 16737 16752
* 16673 1
+ 70 1088
= 16754 16755
* 140 1
+ 243 59
= 16757 16758
all 16759
spec 80 5 1611
spec 16760 369 16761
spec 16756 5461 16762
subst 16675 16704 16678 16753 16763
subst 16675 16678 16667 16701 16764
* 7528 118
* 16673 5418
= 16767 16754
refl 16766
law 16769
subst 16768 118 5461 16260 16770
* 1 5418
= 16669 16772
spec 7253 5 7254
refl 16668
law 16775
subst 16773 480 7528 16774 16776
subst 16671 16766 16672 16771 16777
subst 16671 16672 16667 16765 16778
subst 16670 16668 16667 16779 16776
+ 4803 4789
+ 64 16781
+ 4729 16782
+ 4805 1163
+ 4939 16784
+ 4740 16785
= 16786 1
+ 4729 16781
+ 64 16788
+ 4740 16784
+ 4939 16790
= 16791 12057
= 16790 1
+ 4729 4789
+ 4803 16794
+ 4740 1163
+ 4805 16796
= 16797 4888
+ 4740 1
+ 1 4740
= 16799 16800
spec 15 4729 1611
spec 16801 4789 16802
refl 16795
law 16804
subst 16798 16794 16665 16803 16805
+ 4740 4888
+ 4805 16799
= 16807 16808
* 369 524
+ 16810 8
+ 16810 1
+ 5 16812
= 16811 16813
all 16814
spec 34 4729 1611
spec 16815 4803 16816
spec 16809 4789 16817
subst 16793 16795 16666 16806 16818
refl 16789
law 16820
subst 16792 16788 16666 16819 16821
+ 4740 12057
+ 4939 16799
= 16823 16824
spec 16815 64 16816
spec 16825 16781 16826
subst 16787 16789 16667 16822 16827
* 480 1
+ 4789 16829
+ 4729 16830
+ 4740 16655
= 16832 16799
= 16655 1
+ 64 4803
+ 4789 16835
+ 4939 4805
+ 1163 16837
= 16838 1
+ 4789 4803
+ 64 16840
+ 1163 4805
+ 4939 16842
= 16843 12057
spec 14198 4803 14199
refl 16841
law 16846
subst 16844 16840 16781 16845 16847
+ 1163 12057
= 16849 16697
spec 14374 64 14375
spec 16850 4803 16851
subst 16839 16841 16782 16848 16852
= 16655 13351
= 16654 1
* 7528 1
* 16673 5
= 16857 1
+ 59 770
+ 69 1086
= 16860 1
+ 64 770
+ 4939 1086
= 16863 12057
refl 16862
law 16865
subst 16864 770 4803 4816 16866
= 16860 5432
refl 16859
law 16869
subst 16868 59 64 13411 16870
subst 16861 16862 16835 16867 16871
spec 16756 1 16762
subst 16858 16859 16835 16872 16873
= 16654 64
refl 16829
law 16876
subst 16875 480 7528 16774 16877
subst 16855 16856 16835 16874 16878
refl 16830
law 16880
subst 16854 16829 16835 16879 16881
subst 16834 16836 16782 16853 16882
refl 16831
law 16884
subst 16833 16830 16782 16883 16885
+ 1 16655
= 16656 16887
+ 1179 16830
refl 16889
law 16890
subst 16888 1179 4729 16719 16891
subst 16664 16831 16783 16886 16892
subst 16664 16783 16667 16828 16893
subst 16664 16667 16668 16780 16894
subst 16658 118 17 16663 16895
subst 16648 480 132 16653 16896
mp 16644 16645 16897
intro 16898
mp 16641 1611 16899
intro 16900
gen 16901
mp 121 1611 16902
intro 16903
dne 16904
mp 16636 1611 16905
intro 16906
gen 16907
mp 136 1611 16908
intro 16909
dne 16910
intro 16911
intro 16912
gen 16913
gen 16914
gen 16915
gen 16916
mp 163 16631 16917
intro 16918
+ 1132 1
= 16920 138
imp 16921 89
all 16922
imp 16923 89
+ 5235 1
= 16925 1132
imp 16926 89
all 16927
imp 16928 89
+ 1132 8
= 16930 138
spec 16927 8 1611
+ 5235 18
= 16933 5461
= 16933 7792
= 16933 1
+ 5 5500
+ 1 16937
+ 480 118
+ 5285 5418
= 1 16940
= 16940 1
+ 7528 5461
+ 16673 7521
= 16944 1
+ 1 5500
+ 5 16946
spec 32 5500 11685
+ 369 5461
+ 5 16949
+ 517 7521
+ 17 16951
= 16952 25
= 16951 1
+ 1 1132
+ 5 5235
= 16956 8
spec 7253 117 7254
refl 16955
law 16959
subst 16957 1132 5500 16958 16960
+ 524 8
+ 5 4415
= 16962 16963
all 16964
spec 34 369 1611
spec 16965 1 16966
spec 7138 117 16967
subst 16954 16955 16946 16961 16968
refl 16950
law 16970
subst 16953 16949 16946 16969 16971
+ 16673 1
+ 17 3239
= 16973 16974
spec 11333 369 11334
spec 16975 5461 16976
subst 16945 16950 16947 16972 16977
subst 16945 16947 16938 16948 16978
+ 7528 118
+ 16673 5418
= 16981 16973
refl 16980
law 16983
subst 16982 118 5461 16260 16984
+ 1 5418
= 16940 16986
refl 16939
law 16988
subst 16987 480 7528 16774 16989
subst 16942 16980 16943 16985 16990
subst 16942 16943 16938 16979 16991
subst 16941 16939 16938 16992 16989
+ 5500 13
+ 8129 7609
= 16995 1
+ 1 7528
+ 117 16997
+ 5 16673
+ 132 16999
= 17000 1
+ 117 7528
+ 1 17002
+ 132 16673
+ 5 17004
= 17005 8
+ 132 25
= 17007 16584
spec 11819 5 11820
spec 17008 369 17009
refl 17003
law 17011
subst 17006 17002 16937 17010 17012
spec 5403 7528 11827
subst 17001 17003 16938 17013 17014
+ 369 13
+ 117 17016
+ 517 7609
+ 132 17018
= 17019 133
= 17018 1
+ 1 480
+ 5 5285
= 17023 8
refl 17022
law 17025
subst 17024 480 7528 16774 17026
spec 7138 5 16967
subst 17021 17022 16997 17027 17028
refl 17017
law 17030
subst 17020 17016 16997 17029 17031
+ 8129 1
+ 132 3239
= 17033 17034
= 8452 11816
all 17036
spec 23 117 1611
spec 17037 369 17038
spec 17035 13 17039
subst 16996 17017 16998 17032 17040
subst 16996 16998 16938 17015 17041
+ 5500 8
+ 8129 18
= 17044 17033
refl 17043
law 17046
subst 17045 8 13 8407 17047
+ 1 18
= 16933 17049
refl 16930
law 17051
subst 17050 1132 5500 16958 17052
subst 16936 17043 16994 17048 17053
subst 16936 16994 16938 17042 17054
subst 16936 16938 16939 16993 17055
subst 16935 118 17 16663 17056
subst 16934 480 132 16653 17057
mp 16931 16932 17058
intro 17059
mp 16929 1611 17060
intro 17061
gen 17062
mp 121 1611 17063
intro 17064
dne 17065
mp 16924 1611 17066
intro 17067
gen 17068
mp 136 1611 17069
intro 17070
dne 17071
intro 17072
intro 17073
gen 17074
gen 17075
gen 17076
gen 17077
mp 150 16919 17078
intro 17079
= 5401 17
spec 6584 8 1611
+ 369 18
= 17083 1
= 17083 13
= 1 5287
subst 17086 5418 117 1611 8984
refl 117
law 17088
subst 1654 117 5418 17087 17089
+ 1 7521
+ 5287 5
= 1 17092
= 17092 1
+ 5337 5
= 17095 1
+ 5 4903
spec 32 132 11685
+ 17 480
= 17099 25
spec 4978 1 4979
refl 5402
law 17102
subst 17100 133 4903 17101 17103
+ 17 4976
= 7663 17105
spec 11333 132 11334
spec 17106 1 17107
subst 17096 5402 17097 17104 17108
subst 17096 17097 17091 17098 17109
= 17092 13
spec 4978 5 4979
refl 5419
law 17113
subst 17111 5418 7521 17112 17114
subst 17094 16605 17091 17110 17115
subst 17093 5419 17091 17116 17114
+ 132 13
+ 369 7609
= 17119 1
+ 5 5287
= 17121 8
refl 16986
law 17123
subst 17122 5418 7521 17112 17124
spec 7139 1 7140
spec 11818 5 17126
subst 17120 16986 17091 17125 17127
= 17083 4976
refl 5401
law 17130
subst 17129 8 13 8407 17131
subst 17084 17118 17091 17128 17132
subst 17084 17091 5419 17117 17133
subst 17085 5418 117 17090 17134
subst 17084 118 17 16663 17135
mp 17081 17082 17136
intro 17137
mp 6586 1611 17138
intro 17139
gen 17140
mp 121 1611 17141
intro 17142
dne 17143
mp 7704 1611 17144
intro 17145
gen 17146
mp 121 1611 17147
intro 17148
dne 17149
intro 17150
intro 17151
gen 17152
gen 17153
gen 17154
mp 131 17080 17155
intro 17156
= 7995 1
spec 111 0 1611
= 5941 1
subst 17160 5 1 1611 7998
mp 17158 17159 17161
intro 17162
intro 17163
gen 17164
gen 17165
mp 116 17157 17166
intro 17167
= 13935 198
spec 105 51 1611
= 1 6
subst 17171 198 221 13954 16408
subst 13939 221 198 17172 13937
mp 17169 17170 17173
intro 17174
gen 17175
mp 108 17168 17176
intro 17177
spec 100 1 1611
mp 3 17179 6286
intro 17180
gen 17181
mp 103 17178 17182
intro 17183
= 13940 1
spec 95 0 1611
mp 17185 17186 13944
intro 17187
gen 17188
mp 98 17184 17189
intro 17190
* 1 0
= 17192 0
spec 90 0 1611
mul0 1
law 17195
mp 17193 17194 17196
intro 17197
gen 17198
mp 93 17191 17199
intro 17200
* 69 198
* 5 198
* 17 17203
= 17202 17204
imp 84 17205
all 17206
* 59 0
* 5 17192
= 17208 17209
ind 84
* 69 0
= 17212 1
= 6003 70
= 1 6011
refl 17192
law 17216
subst 17215 17192 0 17196 17217
refl 6011
law 17219
subst 17214 0 17192 17218 17220
= 1 6003
mul0 5
law 17223
subst 17222 6011 0 17224 17220
subst 3344 6011 17209 17221 17225
mul0 59
law 17227
subst 17213 0 17209 17226 17228
mp 17210 17211 17229
* 353 6
= 17231 1
+ 82 69
* 353 5
+ 17234 353
= 17235 1
+ 83 69
+ 14622 353
= 17238 1
+ 59 5
* 17 17240
+ 69 17
* 117 17242
= 17243 243
* 17 6
= 1 17245
mulS 5 1
law 17247
refl 17203
law 17249
subst 17246 17203 17240 17248 17250
refl 17241
law 17252
subst 17244 17240 17203 17251 17253
= 1 17243
* 117 894
+ 14622 243
= 17256 17257
spec 4895 59 4896
spec 17258 5 17259
subst 17255 17241 17237 17260 17253
subst 17239 17241 17204 17254 17261
= 17235 13699
refl 17233
law 17264
subst 17263 82 83 1611 17265
subst 17236 17237 17204 17262 17266
mulS 69 1
law 17268
subst 17232 17233 17204 17267 17269
intro 17270
gen 17271
mp 17207 17230 17272
gen 17273
gen 17274
mp 87 17201 17275
intro 17276
* 825 5
= 17278 1
* 1 18
* 5 825
= 17281 1
+ 4787 64
+ 4789 4939
= 17284 1
+ 70 64
+ 153 4939
= 17287 6026
spec 66 1 1611
spec 65 5 17289
refl 17286
law 17291
subst 17288 64 59 17290 17292
+ 1 4939
= 17284 17294
spec 65 17 17289
refl 17283
law 17297
subst 17295 4787 70 17296 17298
subst 17285 17286 77 17293 17299
* 5 118
+ 4789 59
= 17301 17302
spec 73 17 11473
spec 17303 5 17304
subst 17282 17283 77 17300 17305
* 825 1
* 1 825
= 17307 17308
spec 66 18 1611
spec 17309 1 17310
subst 17279 17280 77 17306 17311
gen 17312
gen 17313
gen 17314
mp 81 17277 17315
intro 17316
* 17 16431
* 17 198
+ 69 17319
= 17318 17320
imp 72 17321
all 17322
* 5 13940
+ 59 6011
= 17324 17325
ind 72
* 17 7995
= 17328 1
= 69 1
+ 59 0
+ 69 0
= 17332 894
refl 17331
law 17334
subst 17333 0 6011 17225 17335
= 1 17332
add0 59
law 17338
subst 17337 17331 59 17339 17335
subst 17330 17331 17325 17336 17340
= 17328 70
refl 17324
law 17343
subst 17342 13940 1 13944 17344
subst 17329 59 17325 17341 17345
mp 17326 17327 17346
* 117 16445
= 17348 1
* 17 9
s 18
* 117 17351
= 17352 1
+ 68 17
* 117 18
+ 17355 117
= 17356 1
+ 71 17
+ 353 153
+ 17359 117
= 17360 1
+ 70 17
+ 69 17362
+ 153 117
+ 353 17364
= 17365 915
* 117 6
= 1 17367
mulS 17 1
law 17369
refl 17319
law 17371
subst 17368 17319 17362 17370 17372
refl 17363
law 17374
subst 17366 17362 17319 17373 17375
+ 17359 1
+ 353 6026
= 17377 17378
+ 6345 1
+ 946 8
= 17380 17381
all 17382
spec 23 69 1611
spec 17383 70 17384
spec 17379 17 17385
subst 17361 17363 17320 17376 17386
= 17356 5461
refl 17354
law 17389
subst 17388 68 71 1611 17390
subst 17357 17358 17320 17387 17391
mulS 17 8
law 17393
subst 17353 17354 17320 17392 17394
= 17348 243
addS 5 1
law 17397
refl 17318
law 17399
subst 17396 16431 9 17398 17400
subst 17349 17350 17320 17395 17401
intro 17402
gen 17403
mp 17323 17347 17404
gen 17405
gen 17406
mp 75 17317 17407
intro 17408
= 17203 15476
imp 65 17410
all 17411
= 17192 48
ind 65
= 6011 1
= 1 1037
refl 48
law 17417
subst 17416 48 0 5945 17418
subst 17415 0 48 17419 17196
mp 17413 17414 17420
= 17245 1
= 17242 1
+ 64 5
* 6 17
= 1 17425
spec 62 1 1611
spec 61 5 17427
refl 15476
law 17429
subst 17426 15476 17424 17428 17430
= 17242 42
refl 17240
law 17433
subst 17432 59 64 1611 17434
subst 17423 17424 15476 17431 17435
subst 17422 17240 15476 17436 17248
intro 17437
gen 17438
mp 17412 17421 17439
gen 17440
mp 67 17409 17441
intro 17442
* 6 198
+ 17203 198
= 17444 17445
imp 61 17446
all 17447
+ 17192 0
= 15594 17449
ind 61
= 15598 1
+ 6011 0
= 1 17453
add0 17192
law 17455
refl 17449
law 17457
subst 17454 17449 17192 17456 17458
subst 3344 17192 17449 17459 17218
subst 17452 0 17449 17460 15602
mp 17450 17451 17461
* 173 6
= 17463 1
+ 6616 173
= 17465 1
+ 60 6
+ 69 5
+ 17468 173
= 17469 1
+ 60 5
s 17471
+ 17468 17
s 17473
= 17474 1
+ 17240 1
s 17476
+ 17242 5
s 17478
= 17479 1
+ 17240 198
+ 17242 6
= 17482 16433
refl 17481
law 17484
subst 17483 17240 17203 17251 17485
= 1 17482
addS 17240 1
law 17488
subst 17487 17481 17477 17489 17485
subst 17480 17481 17445 17486 17490
= 17474 198
+ 17468 1
+ 894 5
= 17493 17494
+ 450 1
+ 915 5
= 17496 17497
all 17498
spec 29 59 1611
spec 17499 1 17500
spec 17495 5 17501
refl 17472
law 17503
subst 17492 17471 17476 17502 17504
subst 17475 17477 17445 17491 17505
addS 60 5
law 17507
subst 17470 17472 17445 17506 17508
= 17465 16437
subst 17510 58 60 1611 15725
subst 17466 17467 17445 17509 17511
mulS 6 1
law 17513
subst 17464 15723 17445 17512 17514
intro 17515
gen 17516
mp 17448 17462 17517
gen 17518
mp 63 17443 17519
intro 17520
* 51 198
= 17522 198
imp 56 17523
all 17524
* 51 0
= 17526 0
ind 56
mul0 51
law 17529
mp 17527 17528 17530
* 51 6
= 17532 1
+ 55 51
+ 11869 51
= 17535 1
+ 55 0
s 17537
+ 11869 0
s 17539
= 17540 1
s 55
s 11869
= 17543 198
refl 17542
law 17545
subst 17544 55 1 1611 17546
= 17540 198
add0 55
law 17549
refl 17538
law 17551
subst 17548 17537 55 17550 17552
subst 17541 17542 198 17547 17553
addS 55 0
law 17555
subst 17536 17538 198 17554 17556
mulS 51 1
law 17558
subst 17533 17534 198 17557 17559
intro 17560
gen 17561
mp 17525 17531 17562
mp 57 17521 17563
intro 17564
= 11419 1
+ 17192 1
+ 6011 5
= 17568 1
= 17568 13
refl 17567
law 17571
subst 17570 17192 0 17196 17572
subst 17569 2 1 6286 17573
mulS 1 0
law 17575
subst 17566 17567 1 17574 17576
gen 17577
mp 54 17565 17578
intro 17579
* 0 198
= 17581 0
imp 49 17582
all 17583
* 0 0
= 17585 0
ind 49
mul0 0
law 17588
mp 17586 17587 17589
* 0 6
= 17591 1
+ 48 0
+ 1037 0
= 17594 1
add0 48
law 17596
subst 17595 48 0 1611 17597
mulS 0 1
law 17599
subst 17592 17593 0 17598 17600
intro 17601
gen 17602
mp 17584 17590 17603
mp 50 17580 17604
intro 17605
= 118 25
imp 17607 5828
= 133 8
imp 17609 6360
all 17610
spec 40 17 1611
spec 17611 5 17612
spec 17608 1 17613
= 852 1
spec 14 5 13936
subst 17615 13 8 17616 1611
subst 7881 42 8 17617 7183
mp 36 17614 17618
intro 17619
gen 17620
gen 17621
gen 17622
mp 47 17606 17623
intro 17624
+ 17 198
= 17626 16431
imp 17627 37
imp 38 17628
all 17629
= 7995 13940
imp 17631 109
ind 38
subst 17160 13940 1 13944 1611
subst 962 7995 1 17634 8001
intro 17635
mp 17632 17633 17636
= 16480 9
inj 25 8
law 17639
+ 117 6
= 17641 1
subst 17642 16431 9 17398 1611
= 1 17641
addS 17 1
law 17645
refl 17626
law 17647
subst 17644 17626 16480 17646 17648
subst 16483 17626 9 17643 17649
mp 17638 17640 17650
mp 36 1611 17651
intro 17652
intro 17653
gen 17654
mp 17630 17637 17655
gen 17656
gen 17657
mp 41 17625 17658
intro 17659
+ 117 18
= 17661 1
+ 825 5
= 17663 1
+ 7609 1
= 842 12084
spec 11333 17 11334
spec 17666 1 17667
= 17663 13
refl 19
law 17670
subst 17669 18 7609 7623 17671
subst 17664 17665 31 17668 17672
= 1 17663
+ 825 1
= 17675 12083
spec 5421 5 5422
spec 17676 1 17677
subst 17674 19 20 17678 17671
subst 17662 19 31 17673 17679
gen 17680
gen 17681
gen 17682
mp 35 17660 17683
intro 17684
+ 17 13
+ 140 17
= 1 17687
spec 5421 1 5422
spec 11332 5 17689
refl 26
law 17691
subst 17688 26 17686 17690 17692
= 17661 118
refl 20
law 17695
subst 17694 8 13 8407 17696
subst 17662 17686 26 17693 17697
subst 17664 20 26 17698 17678
gen 17699
gen 17700
gen 17701
mp 30 17685 17702
intro 17703
+ 18 198
+ 17 16431
= 17705 17706
imp 21 17707
all 17708
+ 8 0
+ 5 13940
= 17710 17711
ind 21
+ 18 0
= 17714 1
= 18 25
= 1 7995
refl 13940
law 17718
subst 17717 13940 1 13944 17719
subst 17716 1 13940 17720 8003
add0 8
law 17722
subst 17715 8 17711 17721 17723
mp 17712 17713 17724
+ 825 6
= 17726 1
s 19
s 17663
= 17729 1
s 20
s 17661
= 17732 1
+ 17 9
+ 117 17351
= 17735 118
= 1 16445
subst 17737 16431 9 17398 16457
refl 17734
law 17739
subst 17736 9 16431 17738 17740
= 1 17735
addS 17 8
law 17743
subst 17742 17734 17731 17744 17740
subst 17733 17734 17706 17741 17745
= 17729 198
refl 17728
law 17748
subst 17747 19 20 1611 17749
subst 17730 17731 17706 17746 17750
addS 18 1
law 17752
subst 17727 17728 17706 17751 17753
intro 17754
gen 17755
mp 17709 17725 17756
gen 17757
gen 17758
mp 24 17704 17759
intro 17760
= 16431 13882
imp 14 17762
all 17763
= 13940 2
ind 14
= 1 8442
refl 2
law 17768
subst 17767 2 1 6286 17769
subst 17158 1 2 17770 13944
mp 17765 17766 17771
= 17351 1
s 13
= 1 13885
spec 11 1 1611
spec 10 5 17776
subst 17775 13882 17774 17777 13956
= 17351 198
refl 9
law 17780
subst 17779 8 13 1611 17781
subst 17773 17774 13882 17778 17782
subst 16446 9 13882 17783 17398
intro 17784
gen 17785
mp 17764 17772 17786
gen 17787
mp 16 17761 17788
intro 17789
+ 6 198
s 16431
= 17791 17792
imp 10 17793
all 17794
+ 198 0
= 17796 13941
ind 10
+ 6 0
= 17799 1
subst 16386 1 13940 17720 16408
add0 198
law 17802
subst 17800 198 13941 17801 17803
mp 17797 17798 17804
+ 173 6
= 17806 1
s 7
s 13888
= 17809 1
s 9
s 17351
= 17812 198
refl 17811
law 17814
subst 17813 9 16431 17738 17815
= 17809 198
refl 17808
law 17818
subst 17817 7 9 1611 17819
subst 17810 17811 17792 17816 17820
addS 6 1
law 17822
subst 17807 17808 17792 17821 17823
intro 17824
gen 17825
mp 17795 17805 17826
gen 17827
mp 12 17790 17828
intro 17829
+ 0 198
= 17831 198
imp 3 17832
all 17833
+ 0 0
= 17835 0
ind 3
add0 0
law 17838
mp 17836 17837 17839
+ 0 6
= 17841 1
s 2
s 8442
= 17844 198
refl 17843
law 17846
subst 17845 2 1 1611 17847
addS 0 1
law 17849
subst 17842 17843 198 17848 17850
intro 17851
gen 17852
mp 17834 17840 17853
mp 4 17830 17854"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 8
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 8 result7
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n4) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n13) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n13) * n3))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (n16 + (n5 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n1))) + (n16 + (n5 * n14)))) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n16 + (n6 * n15))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n3))) + (n16 + (n6 * n15)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((n7 = 0) → (n10 = n5)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n7) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n7) → False)) → False) → (((∀ n13 : Nat, ((((n7 * n13) + n10) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n10 = n6)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n7) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n7) → False)) → False) → (((∀ n13 : Nat, ((((n7 * n13) + n10) = n6) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n11 = n8)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n7) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((∀ n13 : Nat, ((((n7 * n13) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → (((((n7 = 0) → (n12 = n9)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n7) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n7) → False)) → False) → (((∀ n13 : Nat, ((((n7 * n13) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → (n11 = n12))))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n4) * n3))) + n9)))) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n13) * n1))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n13) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n13) * n3))) + n15)))) → (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (n16 + (n5 * n14))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n1))) + (n16 + (n5 * n14)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n16 + (n6 * n15))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n3))) + (n16 + (n6 * n15)))))))))))))) → ((((n7 = 0) → (n10 = n5)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n7)) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n7)) ∧ (∃ n13 : Nat, (((n7 * n13) + n10) = n5))))) → ((((n7 = 0) → (n10 = n6)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n7)) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n7)) ∧ (∃ n13 : Nat, (((n7 * n13) + n10) = n6))))) → ((((n7 = 0) → (n11 = n8)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n7)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) ∧ (∃ n13 : Nat, (((n7 * n13) + n11) = n8))))) → ((((n7 = 0) → (n12 = n9)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n7)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n7)) ∧ (∃ n13 : Nat, (((n7 * n13) + n12) = n9))))) → (n11 = n12)))))))))))))))))))))))) :=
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
