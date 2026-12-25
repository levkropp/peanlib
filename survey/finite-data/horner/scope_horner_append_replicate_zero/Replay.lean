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
* 83 4
s 85
= 84 86
imp 87 10
all 88
imp 89 10
v n5
* 2 86
+ 92 82
= 91 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 90 98
imp 99 10
* 1 4
s 101
= 32 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 6
= 91 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
= 25 91
imp 116 10
all 117
imp 118 10
* 24 26
s 120
= 32 121
imp 122 10
all 123
imp 124 10
* 2 121
+ 126 6
= 33 127
imp 128 10
all 129
imp 130 10
imp 131 10
imp 125 132
imp 133 10
= 2 82
* 91 14
+ 6 136
s 137
+ 138 2
s 1
* 140 33
s 141
= 139 142
imp 143 10
all 144
imp 145 10
* 2 142
+ 147 137
= 40 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 146 153
imp 154 10
imp 155 10
imp 135 156
imp 157 10
imp 158 10
all 159
imp 160 10
imp 134 161
imp 119 162
all 163
all 164
imp 165 135
imp 115 166
imp 100 167
all 168
all 169
all 170
all 171
all 172
v n10
* 83 174
s 175
= 84 176
imp 177 10
all 178
imp 179 10
v n11
* 2 176
+ 182 82
= 181 183
imp 184 10
all 185
imp 186 10
imp 187 10
imp 180 188
imp 189 10
* 83 40
s 191
= 84 192
imp 193 10
all 194
imp 195 10
v n9
* 2 192
+ 198 82
= 197 199
imp 200 10
all 201
imp 202 10
imp 203 10
imp 196 204
imp 205 10
s 83
+ 207 2
* 83 26
s 209
= 208 210
imp 211 10
all 212
imp 213 10
* 2 210
+ 215 83
= 33 216
imp 217 10
all 218
imp 219 10
imp 220 10
imp 214 221
imp 222 10
s 91
* 224 174
s 225
= 3 226
imp 227 10
all 228
imp 229 10
* 2 226
+ 231 0
= 181 232
imp 233 10
all 234
imp 235 10
imp 236 10
imp 230 237
imp 238 10
* 224 40
s 240
= 25 241
imp 242 10
all 243
imp 244 10
* 2 241
+ 246 14
= 197 247
imp 248 10
all 249
imp 250 10
imp 251 10
imp 245 252
imp 253 10
* 224 26
s 255
= 32 256
imp 257 10
all 258
imp 259 10
* 2 256
+ 261 6
= 33 262
imp 263 10
all 264
imp 265 10
imp 266 10
imp 260 267
imp 268 10
+ 5 2
= 270 197
imp 271 10
all 272
imp 273 10
v n14
* 5 275
s 276
= 3 277
imp 278 10
all 279
imp 280 10
v n15
* 2 277
+ 283 0
= 282 284
imp 285 10
all 286
imp 287 10
imp 288 10
imp 281 289
imp 290 10
v n12
* 5 292
s 293
= 25 294
imp 295 10
all 296
imp 297 10
v n13
* 2 294
+ 300 14
= 299 301
imp 302 10
all 303
imp 304 10
imp 305 10
imp 298 306
imp 307 10
* 5 174
s 309
= 32 310
imp 311 10
all 312
imp 313 10
* 2 310
+ 315 6
= 181 316
imp 317 10
all 318
imp 319 10
imp 320 10
imp 314 321
imp 322 10
* 197 4
+ 6 324
s 325
+ 326 2
s 224
* 328 282
s 329
= 327 330
imp 331 10
all 332
imp 333 10
v n16
* 2 330
+ 336 325
= 335 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 334 342
imp 343 10
* 197 0
+ 6 345
s 346
+ 347 2
* 328 299
s 349
= 348 350
imp 351 10
all 352
imp 353 10
* 2 350
+ 355 346
= 275 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 354 361
imp 362 10
* 14 197
s 364
+ 365 2
* 328 181
s 367
= 366 368
imp 369 10
all 370
imp 371 10
* 2 368
+ 373 364
= 292 374
imp 375 10
all 376
imp 377 10
imp 378 10
imp 372 379
imp 380 10
imp 381 10
imp 363 382
imp 383 10
imp 384 10
imp 344 385
imp 386 10
imp 387 10
all 388
imp 389 10
imp 323 390
imp 308 391
imp 291 392
imp 274 393
all 394
all 395
all 396
all 397
= 14 6
imp 398 399
imp 269 400
imp 254 401
imp 239 402
imp 223 403
imp 206 404
imp 190 405
all 406
all 407
all 408
all 409
all 410
all 411
all 412
all 413
all 414
all 415
all 416
imp 417 10
imp 173 418
imp 419 10
imp 420 10
imp 81 421
imp 422 10"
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
* 51 127
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 364 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 364 17
+ 5 732
s 733
+ 734 1
s 283
* 736 519
s 737
= 735 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 733
= 690 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
imp 751 89
imp 191 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 528 757
imp 511 758
all 759
all 760
imp 761 191
imp 624 762
imp 731 763
all 764
all 765
all 766
all 767
all 768
v n11
* 51 770
s 771
= 562 772
imp 773 89
all 774
imp 775 89
v n12
* 1 772
+ 778 127
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
v n9
* 51 787
s 788
= 216 789
imp 790 89
all 791
imp 792 89
v n10
* 1 789
+ 795 0
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
s 51
+ 804 1
* 51 519
s 806
= 805 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 51
= 690 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
s 512
* 821 770
s 822
= 665 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 112
= 777 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
* 821 787
s 837
= 169 838
imp 839 89
all 840
imp 841 89
* 1 838
+ 843 17
= 794 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 842 849
imp 850 89
* 821 519
s 852
= 7 853
imp 854 89
all 855
imp 856 89
* 1 853
+ 858 5
= 690 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 857 864
imp 865 89
= 562 794
imp 867 89
all 868
imp 869 89
v n15
* 561 871
s 872
= 665 873
imp 874 89
all 875
imp 876 89
v n16
* 1 873
+ 879 112
= 878 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 877 885
imp 886 89
v n13
* 561 888
s 889
= 169 890
imp 891 89
all 892
imp 893 89
v n14
* 1 890
+ 896 17
= 895 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 894 902
imp 903 89
* 561 770
s 905
= 7 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 5
= 777 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
* 794 127
+ 5 920
s 921
+ 922 1
s 563
* 924 878
s 925
= 923 926
imp 927 89
all 928
imp 929 89
v n17
* 1 926
+ 932 921
= 931 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 930 938
imp 939 89
* 794 112
+ 5 941
s 942
+ 943 1
* 924 895
s 945
= 944 946
imp 947 89
all 948
imp 949 89
* 1 946
+ 951 942
= 871 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 950 957
imp 958 89
* 17 794
s 960
+ 961 1
* 924 777
s 963
= 962 964
imp 965 89
all 966
imp 967 89
* 1 964
+ 969 960
= 888 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 968 975
imp 976 89
imp 977 89
imp 959 978
imp 979 89
imp 980 89
imp 940 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 919 986
imp 904 987
imp 887 988
imp 870 989
all 990
all 991
all 992
all 993
* 1 112
+ 5 995
= 17 996
imp 994 997
imp 866 998
imp 851 999
imp 836 1000
imp 820 1001
imp 803 1002
imp 786 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
* 51 794
s 1017
= 216 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 0
= 770 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
* 51 690
s 1032
= 216 1033
imp 1034 89
all 1035
imp 1036 89
* 1 1033
+ 1038 0
= 787 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1037 1044
imp 1045 89
* 51 512
s 1047
= 805 1048
imp 1049 89
all 1050
imp 1051 89
* 1 1048
+ 1053 51
= 519 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1052 1059
imp 1060 89
* 563 794
s 1062
= 665 1063
imp 1064 89
all 1065
imp 1066 89
* 1 1063
+ 1068 112
= 770 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1067 1074
imp 1075 89
* 563 690
s 1077
= 169 1078
imp 1079 89
all 1080
imp 1081 89
* 1 1078
+ 1083 17
= 787 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1082 1089
imp 1090 89
* 563 512
s 1092
= 7 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 5
= 519 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
= 562 787
imp 1107 89
all 1108
imp 1109 89
* 561 895
s 1111
= 665 1112
imp 1113 89
all 1114
imp 1115 89
* 1 1112
+ 1117 112
= 871 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1116 1123
imp 1124 89
* 561 777
s 1126
= 169 1127
imp 1128 89
all 1129
imp 1130 89
* 1 1127
+ 1132 17
= 888 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1131 1138
imp 1139 89
* 561 794
s 1141
= 7 1142
imp 1143 89
all 1144
imp 1145 89
* 1 1142
+ 1147 5
= 770 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1146 1153
imp 1154 89
* 787 127
+ 5 1156
s 1157
+ 1158 1
* 924 871
s 1160
= 1159 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 1157
= 878 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
* 787 112
+ 5 1175
s 1176
+ 1177 1
* 924 888
s 1179
= 1178 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 1176
= 895 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
* 17 787
s 1194
+ 1195 1
* 924 770
s 1197
= 1196 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 1194
= 777 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1211 89
imp 1193 1212
imp 1213 89
imp 1214 89
imp 1174 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1155 1220
imp 1140 1221
imp 1125 1222
imp 1110 1223
all 1224
all 1225
all 1226
all 1227
imp 1228 37
imp 1106 1229
imp 1091 1230
imp 1076 1231
imp 1061 1232
imp 1046 1233
imp 1031 1234
all 1235
all 1236
all 1237
all 1238
all 1239
all 1240
all 1241
all 1242
all 1243
all 1244
all 1245
imp 1246 89
imp 769 1247
imp 1248 89
hyp
mp 716 1250 1250
mp 769 1250 1250
mp 1246 1252 1250
intro 1253
mp 1249 1251 1254
intro 1255
intro 1256
= 112 1
* 1 0
+ 5 1259
* 5 0
+ 17 1261
= 1262 1
+ 5 0
add0 5
law 1265
= 1262 25
mul0 1
law 1268
refl 1260
law 1270
subst 1267 1259 0 1269 1271
subst 1263 1264 5 1266 1272
= 216 772
imp 1274 89
all 1275
imp 1276 89
+ 778 0
= 777 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1277 1283
imp 1284 89
= 562 823
imp 1286 89
all 1287
imp 1288 89
+ 828 127
= 777 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
= 665 838
imp 1298 89
all 1299
imp 1300 89
+ 843 112
= 794 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1301 1307
imp 1308 89
+ 17 1259
= 112 1310
imp 994 1311
imp 866 1312
imp 1309 1313
imp 1297 1314
imp 820 1315
imp 803 1316
imp 1285 1317
* 51 777
s 1319
= 216 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 0
= 888 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
= 805 1033
imp 1334 89
all 1335
imp 1336 89
+ 1038 51
= 787 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
+ 563 1
s 519
* 1347 777
s 1348
= 1346 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 364
= 888 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
* 1347 794
s 1363
= 169 1364
imp 1365 89
all 1366
imp 1367 89
* 1 1364
+ 1369 17
= 770 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1368 1375
imp 1376 89
* 1347 690
s 1378
= 7 1379
imp 1380 89
all 1381
imp 1382 89
* 1 1379
+ 1384 5
= 787 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1383 1390
imp 1391 89
= 562 770
imp 1393 89
all 1394
imp 1395 89
* 561 878
s 1397
= 665 1398
imp 1399 89
all 1400
imp 1401 89
* 1 1398
+ 1403 112
= 931 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
imp 1402 1409
imp 1410 89
= 169 1112
imp 1412 89
all 1413
imp 1414 89
+ 1117 17
= 871 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1415 1421
imp 1422 89
= 7 1127
imp 1424 89
all 1425
imp 1426 89
+ 1132 5
= 888 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
* 770 127
+ 5 1436
s 1437
+ 1438 1
* 924 931
s 1440
= 1439 1441
imp 1442 89
all 1443
imp 1444 89
v n18
* 1 1441
+ 1447 1437
= 1446 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1445 1453
imp 1454 89
* 770 112
+ 5 1456
s 1457
+ 1458 1
= 1459 1161
imp 1460 89
all 1461
imp 1462 89
+ 1166 1457
= 878 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1463 1469
imp 1470 89
* 17 770
s 1472
+ 1473 1
= 1474 1180
imp 1475 89
all 1476
imp 1477 89
+ 1185 1472
= 895 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1478 1484
imp 1485 89
imp 1486 89
imp 1471 1487
imp 1488 89
imp 1489 89
imp 1455 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1435 1495
imp 1423 1496
imp 1411 1497
imp 1396 1498
all 1499
all 1500
all 1501
all 1502
= 127 1260
imp 1503 1504
imp 1392 1505
imp 1377 1506
imp 1362 1507
imp 1345 1508
imp 1031 1509
imp 1333 1510
all 1511
* 51 888
s 1513
= 216 1514
imp 1515 89
all 1516
imp 1517 89
* 1 1514
+ 1519 0
= 895 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1518 1525
imp 1526 89
= 805 789
imp 1528 89
all 1529
imp 1530 89
+ 795 51
= 794 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
s 690
* 1540 888
s 1541
= 665 1542
imp 1543 89
all 1544
imp 1545 89
* 1 1542
+ 1547 112
= 895 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1546 1553
imp 1554 89
* 1540 770
s 1556
= 169 1557
imp 1558 89
all 1559
imp 1560 89
* 1 1557
+ 1562 17
= 777 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1561 1568
imp 1569 89
* 1540 787
s 1571
= 7 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 5
= 794 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
= 562 777
imp 1586 89
all 1587
imp 1588 89
* 561 931
s 1590
= 665 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 112
= 1446 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
= 169 873
imp 1605 89
all 1606
imp 1607 89
+ 879 17
= 878 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
= 7 890
imp 1617 89
all 1618
imp 1619 89
+ 896 5
= 895 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1620 1626
imp 1627 89
* 777 127
+ 5 1629
s 1630
+ 1631 1
* 924 1446
s 1633
= 1632 1634
imp 1635 89
all 1636
imp 1637 89
v n19
* 1 1634
+ 1640 1630
= 1639 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1638 1646
imp 1647 89
* 777 112
+ 5 1649
s 1650
+ 1651 1
= 1652 926
imp 1653 89
all 1654
imp 1655 89
+ 932 1650
= 931 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
* 17 777
s 1665
+ 1666 1
= 1667 946
imp 1668 89
all 1669
imp 1670 89
+ 951 1665
= 871 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
imp 1679 89
imp 1664 1680
imp 1681 89
imp 1682 89
imp 1648 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1628 1688
imp 1616 1689
imp 1604 1690
imp 1589 1691
all 1692
all 1693
all 1694
all 1695
= 17 1260
imp 1696 1697
imp 1585 1698
imp 1570 1699
imp 1555 1700
imp 1539 1701
imp 1285 1702
imp 1527 1703
all 1704
all 1705
* 51 895
s 1707
= 562 1708
imp 1709 89
all 1710
imp 1711 89
* 1 1708
+ 1713 127
= 871 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1712 1719
imp 1720 89
= 805 1018
imp 1722 89
all 1723
imp 1724 89
+ 1023 51
= 770 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1725 1731
imp 1732 89
s 787
* 1734 895
s 1735
= 665 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 112
= 871 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
* 1734 777
s 1750
= 169 1751
imp 1752 89
all 1753
imp 1754 89
* 1 1751
+ 1756 17
= 888 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1755 1762
imp 1763 89
* 1734 794
s 1765
= 7 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 5
= 770 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
= 562 888
imp 1780 89
all 1781
imp 1782 89
* 561 1446
s 1784
= 665 1785
imp 1786 89
all 1787
imp 1788 89
* 1 1785
+ 1790 112
= 1639 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1789 1796
imp 1797 89
= 169 1398
imp 1799 89
all 1800
imp 1801 89
+ 1403 17
= 931 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1802 1808
imp 1809 89
= 7 1112
imp 1811 89
all 1812
imp 1813 89
+ 1117 5
= 871 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
* 888 127
+ 5 1823
s 1824
+ 1825 1
* 924 1639
s 1827
= 1826 1828
imp 1829 89
all 1830
imp 1831 89
v n20
* 1 1828
+ 1834 1824
= 1833 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1832 1840
imp 1841 89
* 888 112
+ 5 1843
s 1844
+ 1845 1
= 1846 1441
imp 1847 89
all 1848
imp 1849 89
+ 1447 1844
= 1446 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1850 1856
imp 1857 89
* 17 888
s 1859
+ 1860 1
= 1861 1161
imp 1862 89
all 1863
imp 1864 89
+ 1166 1859
= 878 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1865 1871
imp 1872 89
imp 1873 89
imp 1858 1874
imp 1875 89
imp 1876 89
imp 1842 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1822 1882
imp 1810 1883
imp 1798 1884
imp 1783 1885
all 1886
all 1887
all 1888
all 1889
imp 1890 997
imp 1779 1891
imp 1764 1892
imp 1749 1893
imp 1733 1894
imp 1333 1895
imp 1721 1896
all 1897
all 1898
all 1899
* 51 871
s 1901
= 562 1902
imp 1903 89
all 1904
imp 1905 89
* 1 1902
+ 1907 127
= 878 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1906 1913
imp 1914 89
= 805 772
imp 1916 89
all 1917
imp 1918 89
+ 778 51
= 777 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
s 794
* 1928 871
s 1929
= 665 1930
imp 1931 89
all 1932
imp 1933 89
* 1 1930
+ 1935 112
= 878 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1934 1941
imp 1942 89
* 1928 888
s 1944
= 169 1945
imp 1946 89
all 1947
imp 1948 89
* 1 1945
+ 1950 17
= 895 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1949 1956
imp 1957 89
* 1928 770
s 1959
= 7 1960
imp 1961 89
all 1962
imp 1963 89
* 1 1960
+ 1965 5
= 777 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1964 1971
imp 1972 89
= 562 895
imp 1974 89
all 1975
imp 1976 89
* 561 1639
s 1978
= 665 1979
imp 1980 89
all 1981
imp 1982 89
* 1 1979
+ 1984 112
= 1833 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1983 1990
imp 1991 89
= 169 1591
imp 1993 89
all 1994
imp 1995 89
+ 1596 17
= 1446 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1996 2002
imp 2003 89
= 7 873
imp 2005 89
all 2006
imp 2007 89
+ 879 5
= 878 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2008 2014
imp 2015 89
* 924 1833
s 2017
= 923 2018
imp 2019 89
all 2020
imp 2021 89
v n21
* 1 2018
+ 2024 921
= 2023 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2022 2030
imp 2031 89
= 944 1634
imp 2033 89
all 2034
imp 2035 89
+ 1640 942
= 1639 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2036 2042
imp 2043 89
= 962 926
imp 2045 89
all 2046
imp 2047 89
+ 932 960
= 931 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2048 2054
imp 2055 89
imp 2056 89
imp 2044 2057
imp 2058 89
imp 2059 89
imp 2032 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2016 2065
imp 2004 2066
imp 1992 2067
imp 1977 2068
all 2069
all 2070
all 2071
all 2072
imp 2073 997
imp 1973 2074
imp 1958 2075
imp 1943 2076
imp 1927 2077
imp 1527 2078
imp 1915 2079
all 2080
all 2081
all 2082
all 2083
* 51 878
s 2085
= 562 2086
imp 2087 89
all 2088
imp 2089 89
* 1 2086
+ 2091 127
= 931 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2090 2097
imp 2098 89
= 216 1708
imp 2100 89
all 2101
imp 2102 89
+ 1713 0
= 871 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2103 2109
imp 2110 89
= 805 1320
imp 2112 89
all 2113
imp 2114 89
+ 1325 51
= 888 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2115 2121
imp 2122 89
* 821 878
s 2124
= 665 2125
imp 2126 89
all 2127
imp 2128 89
* 1 2125
+ 2130 112
= 931 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
* 821 895
s 2139
= 169 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 17
= 871 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
* 821 777
s 2154
= 7 2155
imp 2156 89
all 2157
imp 2158 89
* 1 2155
+ 2160 5
= 888 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2159 2166
imp 2167 89
* 561 1833
s 2169
= 665 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 112
= 2023 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
= 169 1785
imp 2184 89
all 2185
imp 2186 89
+ 1790 17
= 1639 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2187 2193
imp 2194 89
= 7 1398
imp 2196 89
all 2197
imp 2198 89
+ 1403 5
= 931 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2199 2205
imp 2206 89
* 924 2023
s 2208
= 923 2209
imp 2210 89
all 2211
imp 2212 89
v n22
* 1 2209
+ 2215 921
= 2214 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2213 2221
imp 2222 89
= 944 1828
imp 2224 89
all 2225
imp 2226 89
+ 1834 942
= 1833 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2227 2233
imp 2234 89
= 962 1441
imp 2236 89
all 2237
imp 2238 89
+ 1447 960
= 1446 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2239 2245
imp 2246 89
imp 2247 89
imp 2235 2248
imp 2249 89
imp 2250 89
imp 2223 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2207 2256
imp 2195 2257
imp 2183 2258
imp 870 2259
all 2260
all 2261
all 2262
all 2263
imp 2264 997
imp 2168 2265
imp 2153 2266
imp 2138 2267
imp 2123 2268
imp 2111 2269
imp 2099 2270
all 2271
all 2272
all 2273
all 2274
all 2275
* 51 931
s 2277
= 562 2278
imp 2279 89
all 2280
imp 2281 89
* 1 2278
+ 2283 127
= 1446 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2282 2289
imp 2290 89
= 216 1902
imp 2292 89
all 2293
imp 2294 89
+ 1907 0
= 878 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2295 2301
imp 2302 89
= 895 813
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 811 2308
imp 2309 89
* 821 931
s 2311
= 665 2312
imp 2313 89
all 2314
imp 2315 89
* 1 2312
+ 2317 112
= 1446 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2316 2323
imp 2324 89
* 821 871
s 2326
= 169 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 17
= 878 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
= 895 859
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 857 2345
imp 2346 89
* 561 2023
s 2348
= 665 2349
imp 2350 89
all 2351
imp 2352 89
* 1 2349
+ 2354 112
= 2214 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2353 2360
imp 2361 89
= 169 1979
imp 2363 89
all 2364
imp 2365 89
+ 1984 17
= 1833 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2366 2372
imp 2373 89
= 1446 912
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 910 2379
imp 2380 89
* 924 2214
s 2382
= 923 2383
imp 2384 89
all 2385
imp 2386 89
v n23
* 1 2383
+ 2389 921
= 2388 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2387 2395
imp 2396 89
= 944 2018
imp 2398 89
all 2399
imp 2400 89
+ 2024 942
= 2023 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2401 2407
imp 2408 89
= 1639 970
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 968 2414
imp 2415 89
imp 2416 89
imp 2409 2417
imp 2418 89
imp 2419 89
imp 2397 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2381 2425
imp 2374 2426
imp 2362 2427
imp 870 2428
all 2429
all 2430
all 2431
all 2432
imp 2433 997
imp 2347 2434
imp 2340 2435
imp 2325 2436
imp 2310 2437
imp 2303 2438
imp 2291 2439
all 2440
all 2441
all 2442
all 2443
all 2444
all 2445
* 51 1446
s 2447
= 562 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 127
= 1639 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
= 216 2086
imp 2462 89
all 2463
imp 2464 89
+ 2091 0
= 931 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
* 821 1446
s 2474
= 665 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 112
= 1639 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
= 169 2125
imp 2489 89
all 2490
imp 2491 89
+ 2130 17
= 931 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
* 561 2214
s 2501
= 665 2502
imp 2503 89
all 2504
imp 2505 89
* 1 2502
+ 2507 112
= 2388 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2506 2513
imp 2514 89
= 169 2170
imp 2516 89
all 2517
imp 2518 89
+ 2175 17
= 2023 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2519 2525
imp 2526 89
* 924 2388
s 2528
= 923 2529
imp 2530 89
all 2531
imp 2532 89
v n24
* 1 2529
+ 2535 921
= 2534 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2533 2541
imp 2542 89
= 944 2209
imp 2544 89
all 2545
imp 2546 89
+ 2215 942
= 2214 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2547 2553
imp 2554 89
imp 2555 978
imp 2556 89
imp 2557 89
imp 2543 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 919 2563
imp 2527 2564
imp 2515 2565
imp 870 2566
all 2567
all 2568
all 2569
all 2570
imp 2571 997
imp 866 2572
imp 2500 2573
imp 2488 2574
imp 820 2575
imp 2473 2576
imp 2461 2577
all 2578
all 2579
all 2580
all 2581
all 2582
all 2583
all 2584
* 51 1639
s 2586
= 562 2587
imp 2588 89
all 2589
imp 2590 89
* 1 2587
+ 2592 127
= 1833 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
= 1446 796
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 793 2605
imp 2606 89
* 821 1639
s 2608
= 665 2609
imp 2610 89
all 2611
imp 2612 89
* 1 2609
+ 2614 112
= 1833 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2613 2620
imp 2621 89
= 1446 844
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 842 2627
imp 2628 89
* 561 2388
s 2630
= 665 2631
imp 2632 89
all 2633
imp 2634 89
* 1 2631
+ 2636 112
= 2534 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2635 2642
imp 2643 89
= 2214 897
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 894 2649
imp 2650 89
* 924 2534
s 2652
= 923 2653
imp 2654 89
all 2655
imp 2656 89
v n25
* 1 2653
+ 2659 921
= 2658 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2657 2665
imp 2666 89
= 2388 952
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 950 2672
imp 2673 89
imp 2674 978
imp 2675 89
imp 2676 89
imp 2667 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 919 2682
imp 2651 2683
imp 2644 2684
imp 870 2685
all 2686
all 2687
all 2688
all 2689
imp 2690 997
imp 866 2691
imp 2629 2692
imp 2622 2693
imp 820 2694
imp 2607 2695
imp 2600 2696
all 2697
all 2698
all 2699
all 2700
all 2701
all 2702
all 2703
all 2704
* 51 1833
s 2706
= 562 2707
imp 2708 89
all 2709
imp 2710 89
* 1 2707
+ 2712 127
= 2023 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2711 2718
imp 2719 89
* 821 1833
s 2721
= 665 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 112
= 2023 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
* 561 2534
s 2736
= 665 2737
imp 2738 89
all 2739
imp 2740 89
* 1 2737
+ 2742 112
= 2658 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2741 2748
imp 2749 89
* 924 2658
s 2751
= 923 2752
imp 2753 89
all 2754
imp 2755 89
v n26
* 1 2752
+ 2758 921
= 2757 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2756 2764
imp 2765 89
imp 2766 981
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 919 2771
imp 904 2772
imp 2750 2773
imp 870 2774
all 2775
all 2776
all 2777
all 2778
imp 2779 997
imp 866 2780
imp 851 2781
imp 2735 2782
imp 820 2783
imp 803 2784
imp 2720 2785
all 2786
all 2787
all 2788
all 2789
all 2790
all 2791
all 2792
all 2793
all 2794
= 2214 779
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 776 2800
imp 2801 89
= 2214 829
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 827 2807
imp 2808 89
= 2757 880
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 877 2814
imp 2815 89
v n27
= 2817 933
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 930 2822
imp 2823 89
imp 2824 981
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 919 2829
imp 904 2830
imp 2816 2831
imp 870 2832
all 2833
all 2834
all 2835
all 2836
imp 2837 997
imp 866 2838
imp 851 2839
imp 2809 2840
imp 820 2841
imp 803 2842
imp 2802 2843
all 2844
all 2845
all 2846
all 2847
all 2848
all 2849
all 2850
all 2851
all 2852
all 2853
spec 1015 794 1250
spec 2854 787 2855
spec 2795 690 2856
spec 2705 519 2857
spec 2585 512 2858
spec 2446 364 2859
spec 2276 127 2860
spec 2084 112 2861
spec 1900 0 2862
spec 1706 17 2863
spec 1512 5 2864
spec 1318 1 2865
mp 1031 2866 1250
mp 1046 2867 1250
mp 1061 2868 1250
mp 1076 2869 1250
mp 1091 2870 1250
mp 1106 2871 1250
mp 1228 2872 1250
subst 1258 1260 5 1273 2873
intro 2874
intro 2875
intro 2876
intro 2877
intro 2878
intro 2879
intro 2880
gen 2881
gen 2882
gen 2883
gen 2884
gen 2885
gen 2886
gen 2887
gen 2888
gen 2889
gen 2890
gen 2891
mp 1246 1257 2892
intro 2893
= 8 519
imp 2895 89
all 2896
imp 2897 89
* 1 519
+ 5 2899
= 17 2900
imp 919 2901
imp 904 2902
imp 887 2903
all 2904
all 2905
all 2906
imp 2898 2907
all 2908
= 562 1349
imp 2910 89
all 2911
imp 2912 89
+ 1354 127
= 888 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
= 665 1364
imp 2922 89
all 2923
imp 2924 89
+ 1369 112
= 770 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
* 1 127
+ 17 2934
= 112 2935
imp 1392 2936
imp 2933 2937
imp 2921 2938
= 1346 1542
imp 2940 89
all 2941
imp 2942 89
+ 1547 364
= 895 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2943 2949
imp 2950 89
* 1 364
+ 5 2952
= 127 2953
imp 1585 2954
imp 1570 2955
imp 2951 2956
all 2957
* 1 512
+ 5 2959
= 17 2960
imp 1779 2961
imp 1764 2962
imp 1749 2963
all 2964
all 2965
+ 512 1
= 2967 512
imp 2968 89
all 2969
imp 2970 89
spec 2908 364 1250
spec 92 364 1250
mp 2971 2972 2973
spec 2966 17 2974
spec 2958 5 2975
spec 2939 1 2976
mp 836 2977 1250
mp 851 2978 1250
mp 866 2979 1250
intro 2980
= 7 519
imp 2982 89
all 2983
imp 2984 89
s 561
* 2986 871
s 2987
= 665 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 112
= 878 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
* 2986 888
s 3002
= 169 3003
imp 3004 89
all 3005
imp 3006 89
* 1 3003
+ 3008 17
= 895 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3007 3014
imp 3015 89
* 2986 770
s 3017
= 7 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 5
= 777 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
imp 3031 2901
imp 3016 3032
imp 3001 3033
all 3034
all 3035
all 3036
imp 2985 3037
imp 2908 3038
all 3039
= 2 512
imp 3041 89
all 3042
imp 3043 89
= 665 1708
imp 3045 89
all 3046
imp 3047 89
+ 1713 112
= 871 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3048 3054
imp 3055 89
= 169 1320
imp 3057 89
all 3058
imp 3059 89
+ 1325 17
= 888 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3060 3066
imp 3067 89
= 7 1018
imp 3069 89
all 3070
imp 3071 89
+ 1023 5
= 770 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3072 3078
imp 3079 89
imp 3080 2961
imp 3068 3081
imp 3056 3082
all 3083
all 3084
all 3085
imp 3044 3086
ind 2908
+ 17 2899
= 112 3089
= 7 772
imp 3091 89
all 3092
imp 3093 89
+ 778 5
= 777 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3094 3100
imp 3101 89
= 51 1
imp 3102 3103
imp 1927 3104
= 7 1320
imp 3106 89
all 3107
imp 3108 89
+ 1325 5
= 888 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3109 3115
imp 3116 89
imp 3117 104
imp 3068 3118
all 3119
* 283 888
s 3121
= 169 3122
imp 3123 89
all 3124
imp 3125 89
* 1 3122
+ 3127 17
= 895 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3126 3133
imp 3134 89
= 7 3122
imp 3136 89
all 3137
imp 3138 89
+ 3127 5
= 895 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3139 3145
imp 3146 89
imp 3147 104
imp 3135 3148
all 3149
all 3150
= 871 462
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 460 3156
imp 3157 89
= 871 617
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 616 3163
imp 3164 89
imp 3165 104
imp 3158 3166
all 3167
all 3168
all 3169
spec 630 794 1250
spec 3170 787 3171
spec 3151 0 3172
spec 3120 51 3173
spec 3105 1 3174
mp 1733 3175 1250
mp 3080 3176 1250
+ 1 806
= 112 3178
= 7 1514
imp 3180 89
all 3181
imp 3182 89
+ 1519 5
= 895 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3183 3189
imp 3190 89
= 0 1
imp 3191 3192
imp 1527 3193
= 169 1708
imp 3195 89
all 3196
imp 3197 89
+ 1713 17
= 871 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
= 7 1708
imp 3207 89
all 3208
imp 3209 89
+ 1713 5
= 871 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3210 3216
imp 3217 89
imp 3218 104
imp 3206 3219
all 3220
* 283 871
s 3222
= 169 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 17
= 878 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
= 7 3223
imp 3237 89
all 3238
imp 3239 89
+ 3228 5
= 878 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3240 3246
imp 3247 89
imp 3248 104
imp 3236 3249
all 3250
all 3251
= 931 462
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 460 3257
imp 3258 89
= 931 617
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 616 3264
imp 3265 89
imp 3266 104
imp 3259 3267
all 3268
all 3269
all 3270
spec 630 777 1250
spec 3271 770 3272
spec 3252 0 3273
spec 3221 0 3274
spec 3194 5 3275
mp 1333 3276 1250
mp 3068 3277 1250
+ 0 806
= 1 3279
+ 1347 1
= 3281 1708
imp 3282 89
all 3283
imp 3284 89
+ 1713 519
= 871 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3285 3291
imp 3292 89
+ 1540 1
= 3294 1902
imp 3295 89
all 3296
imp 3297 89
+ 1907 690
= 878 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
= 7 1902
imp 3307 89
all 3308
imp 3309 89
+ 1907 5
= 878 3311
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 3310 3316
imp 3317 89
= 519 1
imp 3318 3319
imp 3306 3320
= 169 2086
imp 3322 89
all 3323
imp 3324 89
+ 2091 17
= 931 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3325 3331
imp 3332 89
= 7 2086
imp 3334 89
all 3335
imp 3336 89
+ 2091 5
= 931 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3337 3343
imp 3344 89
imp 3345 104
imp 3333 3346
all 3347
* 283 931
s 3349
= 169 3350
imp 3351 89
all 3352
imp 3353 89
* 1 3350
+ 3355 17
= 1446 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
= 7 3350
imp 3364 89
all 3365
imp 3366 89
+ 3355 5
= 1446 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3367 3373
imp 3374 89
imp 3375 104
imp 3363 3376
all 3377
all 3378
= 1639 462
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 460 3384
imp 3385 89
= 1639 617
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 616 3391
imp 3392 89
imp 3393 104
imp 3386 3394
all 3395
all 3396
all 3397
spec 630 895 1250
spec 3398 888 3399
spec 3379 0 3400
spec 3348 512 3401
spec 3321 17 3402
mp 3293 3403 1250
mp 3056 3404 1250
+ 0 1047
= 3279 1
+ 0 512
spec 3 512 1250
= 3279 2
spec 56 512 1250
refl 3406
law 3412
subst 3410 1047 512 3411 3413
subst 3407 3408 512 3409 3414
subst 3280 3406 512 3415 3413
subst 3280 512 17 3405 3416
subst 3179 0 5 3278 3417
subst 3090 51 1 3177 3418
intro 3419
intro 3420
intro 3421
gen 3422
gen 3423
gen 3424
intro 3425
mp 3087 3088 3426
* 563 878
s 3428
= 7 3429
imp 3430 89
all 3431
imp 3432 89
* 1 3429
+ 3434 5
= 931 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3433 3440
imp 3441 89
imp 3442 89
all 3443
* 168 931
s 3445
= 7 3446
imp 3447 89
all 3448
imp 3449 89
* 1 3446
+ 3451 5
= 1446 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3450 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
= 1639 318
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 307 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
all 3472
spec 335 871 1250
spec 3473 895 3474
spec 3462 112 3475
* 5 690
+ 17 3477
= 112 3478
= 7 2327
imp 3480 89
all 3481
imp 3482 89
+ 2332 5
= 878 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3483 3489
imp 3490 89
imp 3491 89
all 3492
* 168 878
s 3494
= 7 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 5
= 931 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
= 1446 318
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 307 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
all 3521
spec 335 895 1250
spec 3522 888 3523
spec 3511 127 3524
+ 112 1194
= 127 3526
* 1347 895
s 3528
= 7 3529
imp 3530 89
all 3531
imp 3532 89
* 1 3529
+ 3534 5
= 871 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
imp 3542 89
all 3543
* 168 871
s 3545
= 7 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 5
= 878 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
= 931 318
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 307 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
all 3572
spec 335 888 1250
spec 3573 777 3574
spec 3562 364 3575
* 112 794
+ 127 3577
= 364 3578
s 1540
* 3580 1639
s 3581
= 1826 3582
imp 3583 89
all 3584
imp 3585 89
* 1 3582
+ 3587 1824
= 1833 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3586 3593
imp 3594 89
* 3580 931
s 3596
= 1846 3597
imp 3598 89
all 3599
imp 3600 89
* 1 3597
+ 3602 1844
= 1446 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3601 3608
imp 3609 89
* 3580 871
s 3611
= 1861 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 1859
= 878 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
imp 3625 89
imp 3610 3626
imp 3627 89
imp 3628 89
imp 3595 3629
imp 3630 89
imp 3631 89
all 3632
* 1347 878
s 3634
= 169 3635
imp 3636 89
all 3637
imp 3638 89
* 1 3635
+ 3640 17
= 931 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3639 3646
imp 3647 89
* 1347 1446
s 3649
= 665 3650
imp 3651 89
all 3652
imp 3653 89
* 1 3650
+ 3655 112
= 1639 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3654 3661
imp 3662 89
= 3281 888
imp 3664 89
all 3665
imp 3666 89
= 3294 895
imp 3668 89
all 3669
imp 3670 89
* 1540 1639
s 3672
= 562 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 127
= 1833 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
* 1540 931
s 3687
= 665 3688
imp 3689 89
all 3690
imp 3691 89
* 1 3688
+ 3693 112
= 1446 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3692 3699
imp 3700 89
* 1540 871
s 3702
= 7 3703
imp 3704 89
all 3705
imp 3706 89
* 1 3703
+ 3708 5
= 878 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3707 3714
imp 3715 89
* 895 364
+ 5 3717
s 3718
+ 3719 1
s 1734
* 3721 1833
s 3722
= 3720 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 3718
= 2023 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
* 895 127
+ 5 3737
s 3738
+ 3739 1
* 3721 1446
s 3741
= 3740 3742
imp 3743 89
all 3744
imp 3745 89
* 1 3742
+ 3747 3738
= 1639 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3746 3753
imp 3754 89
* 17 895
s 3756
+ 3757 1
* 3721 878
s 3759
= 3758 3760
imp 3761 89
all 3762
imp 3763 89
* 1 3760
+ 3765 3756
= 931 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3764 3771
imp 3772 89
imp 3773 89
imp 3755 3774
imp 3775 89
imp 3776 89
imp 3736 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3716 3782
imp 3701 3783
imp 3686 3784
imp 3671 3785
+ 1734 1
= 3787 871
imp 3788 89
all 3789
imp 3790 89
* 1734 1833
s 3792
= 1346 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 364
= 2023 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
* 1734 1446
s 3807
= 169 3808
imp 3809 89
all 3810
imp 3811 89
* 1 3808
+ 3813 17
= 1639 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3812 3819
imp 3820 89
* 1734 878
s 3822
= 7 3823
imp 3824 89
all 3825
imp 3826 89
* 1 3823
+ 3828 5
= 931 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3827 3834
imp 3835 89
* 871 512
+ 5 3837
s 3838
+ 3839 1
s 1928
* 3841 2023
s 3842
= 3840 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 3838
= 2214 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
* 871 112
+ 5 3857
s 3858
+ 3859 1
* 3841 1639
s 3861
= 3860 3862
imp 3863 89
all 3864
imp 3865 89
* 1 3862
+ 3867 3858
= 1833 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3866 3873
imp 3874 89
* 17 871
s 3876
+ 3877 1
* 3841 931
s 3879
= 3878 3880
imp 3881 89
all 3882
imp 3883 89
* 1 3880
+ 3885 3876
= 1446 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3884 3891
imp 3892 89
imp 3893 89
imp 3875 3894
imp 3895 89
imp 3896 89
imp 3856 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3836 3902
imp 3821 3903
imp 3806 3904
imp 3791 3905
all 3906
+ 1928 1
= 3908 878
imp 3909 89
all 3910
imp 3911 89
* 1928 2023
s 3913
= 665 3914
imp 3915 89
all 3916
imp 3917 89
* 1 3914
+ 3919 112
= 2214 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3918 3925
imp 3926 89
* 1928 1639
s 3928
= 169 3929
imp 3930 89
all 3931
imp 3932 89
* 1 3929
+ 3934 17
= 1833 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3933 3940
imp 3941 89
* 1928 931
s 3943
= 7 3944
imp 3945 89
all 3946
imp 3947 89
* 1 3944
+ 3949 5
= 1446 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3948 3955
imp 3956 89
* 878 127
+ 5 3958
s 3959
+ 3960 1
s 770
s 3962
* 3963 2214
s 3964
= 3961 3965
imp 3966 89
all 3967
imp 3968 89
* 1 3965
+ 3970 3959
= 2388 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
* 878 112
+ 5 3979
s 3980
+ 3981 1
* 3963 1833
s 3983
= 3982 3984
imp 3985 89
all 3986
imp 3987 89
* 1 3984
+ 3989 3980
= 2023 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3988 3995
imp 3996 89
* 17 878
s 3998
+ 3999 1
* 3963 1446
s 4001
= 4000 4002
imp 4003 89
all 4004
imp 4005 89
* 1 4002
+ 4007 3998
= 1639 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4006 4013
imp 4014 89
imp 4015 89
imp 3997 4016
imp 4017 89
imp 4018 89
imp 3978 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 3957 4024
imp 3942 4025
imp 3927 4026
imp 3912 4027
all 4028
all 4029
= 562 931
imp 4031 89
all 4032
imp 4033 89
= 7 1785
imp 4035 89
all 4036
imp 4037 89
+ 1790 5
= 1639 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4038 4044
imp 4045 89
* 931 127
+ 5 4047
s 4048
+ 4049 1
= 4050 2529
imp 4051 89
all 4052
imp 4053 89
+ 2535 4048
= 2534 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4054 4060
imp 4061 89
* 931 112
+ 5 4063
s 4064
+ 4065 1
= 4066 2209
imp 4067 89
all 4068
imp 4069 89
+ 2215 4064
= 2214 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4070 4076
imp 4077 89
* 17 931
s 4079
+ 4080 1
= 4081 1828
imp 4082 89
all 4083
imp 4084 89
+ 1834 4079
= 1833 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4085 4091
imp 4092 89
imp 4093 89
imp 4078 4094
imp 4095 89
imp 4096 89
imp 4062 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4046 4102
imp 2527 4103
imp 2515 4104
imp 4034 4105
all 4106
all 4107
all 4108
spec 4109 512 1250
spec 4030 17 4110
spec 3907 5 4111
spec 3786 1 4112
mp 3667 4113 1250
mp 3663 4114 1250
mp 3648 4115 1250
mp 3542 4116 1250
* 127 770
+ 364 4118
= 512 4119
* 1 777
+ 512 4121
= 519 4122
* 5 777
= 1346 3612
imp 4125 89
all 4126
imp 4127 89
+ 3617 364
= 878 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 4128 4134
imp 4135 89
* 112 895
s 4137
+ 4138 1
= 4139 3760
imp 4140 89
all 4141
imp 4142 89
+ 3765 4137
= 931 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4143 4149
imp 4150 89
= 7 3760
imp 4152 89
all 4153
imp 4154 89
+ 3765 5
= 931 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4155 4161
imp 4162 89
= 1859 1
imp 4163 4164
imp 4151 4165
= 169 3880
imp 4167 89
all 4168
imp 4169 89
+ 3885 17
= 1446 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4170 4176
imp 4177 89
= 7 3880
imp 4179 89
all 4180
imp 4181 89
+ 3885 5
= 1446 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4182 4188
imp 4189 89
imp 4190 104
imp 4178 4191
all 4192
* 283 1446
s 4194
= 169 4195
imp 4196 89
all 4197
imp 4198 89
* 1 4195
+ 4200 17
= 1639 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4199 4206
imp 4207 89
= 7 4195
imp 4209 89
all 4210
imp 4211 89
+ 4200 5
= 1639 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 4220 104
imp 4208 4221
all 4222
all 4223
= 1833 462
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 460 4229
imp 4230 89
= 1833 617
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 616 4236
imp 4237 89
imp 4238 104
imp 4231 4239
all 4240
all 4241
all 4242
spec 630 871 1250
spec 4243 895 4244
spec 4224 1347 4245
spec 4193 4124 4246
spec 4166 127 4247
mp 3625 4248 1250
mp 4136 4249 1250
* 1859 777
+ 1 4251
= 519 4252
* 777 17
+ 1 4254
+ 821 1
= 4256 3597
imp 4257 89
all 4258
imp 4259 89
+ 3602 512
= 1446 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4260 4266
imp 4267 89
+ 17 3737
s 4269
+ 4270 1
= 4271 3742
imp 4272 89
all 4273
imp 4274 89
+ 3747 4269
= 1639 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4275 4281
imp 4282 89
= 7 3742
imp 4284 89
all 4285
imp 4286 89
+ 3747 5
= 1639 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4287 4293
imp 4294 89
= 1844 1
imp 4295 4296
imp 4283 4297
= 169 3862
imp 4299 89
all 4300
imp 4301 89
+ 3867 17
= 1833 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4302 4308
imp 4309 89
= 7 3862
imp 4311 89
all 4312
imp 4313 89
+ 3867 5
= 1833 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4314 4320
imp 4321 89
imp 4322 104
imp 4310 4323
all 4324
* 283 1833
s 4326
= 169 4327
imp 4328 89
all 4329
imp 4330 89
* 1 4327
+ 4332 17
= 2023 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4331 4338
imp 4339 89
= 7 4327
imp 4341 89
all 4342
imp 4343 89
+ 4332 5
= 2023 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4344 4350
imp 4351 89
imp 4352 104
imp 4340 4353
all 4354
all 4355
= 2214 462
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 460 4361
imp 4362 89
= 2214 617
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 616 4368
imp 4369 89
imp 4370 104
imp 4363 4371
all 4372
all 4373
all 4374
spec 630 931 1250
spec 4375 878 4376
spec 4356 1347 4377
spec 4325 4255 4378
spec 4298 364 4379
mp 3610 4380 1250
mp 4268 4381 1250
+ 1844 4251
= 1 4383
+ 1 1649
= 3281 3582
imp 4386 89
all 4387
imp 4388 89
+ 3587 519
= 1833 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4389 4395
imp 4396 89
+ 17 3717
s 4398
+ 4399 1
= 4400 3723
imp 4401 89
all 4402
imp 4403 89
+ 3728 4398
= 2023 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4404 4410
imp 4411 89
= 7 3723
imp 4413 89
all 4414
imp 4415 89
+ 3728 5
= 2023 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4416 4422
imp 4423 89
= 1824 1
imp 4424 4425
imp 4412 4426
= 169 3843
imp 4428 89
all 4429
imp 4430 89
+ 3848 17
= 2214 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4431 4437
imp 4438 89
= 7 3843
imp 4440 89
all 4441
imp 4442 89
+ 3848 5
= 2214 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4443 4449
imp 4450 89
imp 4451 104
imp 4439 4452
all 4453
* 283 2214
s 4455
= 169 4456
imp 4457 89
all 4458
imp 4459 89
* 1 4456
+ 4461 17
= 2388 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4460 4467
imp 4468 89
= 7 4456
imp 4470 89
all 4471
imp 4472 89
+ 4461 5
= 2388 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
imp 4473 4479
imp 4480 89
imp 4481 104
imp 4469 4482
all 4483
all 4484
= 2534 462
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 460 4490
imp 4491 89
= 2534 617
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 616 4497
imp 4498 89
imp 4499 104
imp 4492 4500
all 4501
all 4502
all 4503
spec 630 1639 1250
spec 4504 1446 4505
spec 4485 1347 4506
spec 4454 4385 4507
spec 4427 512 4508
mp 3595 4509 1250
mp 4397 4510 1250
* 888 1
+ 5 4512
= 4513 4383
* 5 770
+ 17 4515
= 1 127
= 169 3703
imp 4518 89
all 4519
imp 4520 89
+ 3708 17
= 878 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4521 4527
imp 4528 89
= 562 3808
imp 4530 89
all 4531
imp 4532 89
+ 3813 127
= 1639 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4533 4539
imp 4540 89
+ 112 4121
= 127 4542
imp 3836 4543
imp 4541 4544
imp 3806 4545
= 4256 3914
imp 4547 89
all 4548
imp 4549 89
+ 3919 512
= 2214 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4550 4556
imp 4557 89
* 1 888
+ 5 4559
= 364 4560
imp 3957 4561
imp 3942 4562
imp 4558 4563
all 4564
* 3962 2214
s 4566
= 665 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 112
= 2388 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
* 3962 1833
s 4581
= 169 4582
imp 4583 89
all 4584
imp 4585 89
* 1 4582
+ 4587 17
= 2023 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
* 3962 1446
s 4596
= 7 4597
imp 4598 89
all 4599
imp 4600 89
* 1 4597
+ 4602 5
= 1639 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4601 4608
imp 4609 89
* 1 895
+ 5 4611
= 17 4612
imp 4610 4613
imp 4595 4614
imp 4580 4615
all 4616
all 4617
+ 690 1
= 4619 895
imp 4620 89
all 4621
imp 4622 89
= 4619 1540
imp 4624 89
all 4625
imp 4626 89
+ 787 1
= 4628 1734
imp 4629 89
all 4630
imp 4631 89
= 3787 5
imp 4633 89
all 4634
imp 4635 89
= 4628 5
imp 4637 89
all 4638
imp 4639 89
imp 4636 4640
imp 4632 4641
+ 794 1
= 4643 17
imp 4644 89
all 4645
imp 4646 89
= 4643 5
imp 4648 89
all 4649
imp 4650 89
imp 108 4651
imp 4647 4652
all 4653
spec 125 519 1250
spec 4654 1347 4655
spec 4642 888 4656
spec 102 519 1250
mp 4627 4657 4658
mp 3671 4659 1250
mp 4623 1250 4660
spec 4618 112 4661
spec 4565 17 4662
spec 4546 5 4663
mp 3686 4664 1250
mp 3701 4665 1250
mp 4529 4666 1250
refl 112
law 4668
subst 4517 112 4516 4667 4669
+ 112 1665
* 888 4671
+ 5 4672
= 4673 1
* 770 777
* 5 4675
+ 4676 1665
+ 1 4677
* 4124 770
+ 4255 4679
= 4383 1
+ 1 1665
+ 4682 4676
* 112 888
+ 5 4684
* 777 888
* 17 4686
+ 4685 4687
= 4688 1
+ 1665 4676
+ 1 4690
+ 4684 4687
+ 5 4692
= 4693 8
+ 4684 1
+ 1 4684
= 4695 4696
spec 15 1665 1250
spec 4697 4676 4698
refl 4691
law 4700
subst 4694 4690 4677 4699 4701
+ 4685 1
+ 5 4695
= 4703 4704
spec 23 1 1250
spec 22 1665 4706
spec 4705 4676 4707
subst 4689 4691 4678 4702 4708
+ 4682 4679
+ 4685 4251
= 4711 4703
= 4251 1
* 777 770
* 5 4714
* 888 777
* 17 4716
= 4717 70
= 4512 4559
spec 66 777 1250
spec 4719 770 4720
refl 4715
law 4722
subst 4718 4714 4675 4721 4723
* 1859 1
* 17 4512
= 4725 4726
* 148 1
* 112 59
= 4728 4729
all 4730
spec 86 5 1250
spec 4731 777 4732
spec 4727 770 4733
subst 4713 4715 4676 4724 4734
refl 4710
law 4736
subst 4712 4679 4676 4735 4737
= 4383 4252
= 1844 8
spec 4719 17 4720
refl 4255
law 4742
subst 4740 4254 1665 4741 4743
refl 4680
law 4745
subst 4739 4255 4682 4744 4746
subst 4681 4710 4683 4738 4747
subst 4681 4683 4678 4709 4748
subst 4384 4680 4678 4749 4746
= 4673 8
* 777 4516
= 4672 1
+ 4515 17
* 777 4754
+ 1665 112
* 888 4756
= 4757 1
* 777 4515
+ 4759 4254
* 888 1665
+ 4761 1843
= 4762 1
+ 4676 4254
+ 4687 1843
+ 4687 1
= 4765 4766
refl 4764
law 4768
subst 4767 4254 1665 4741 4769
+ 1 1843
= 4762 4771
= 4761 1
* 777 5
* 4774 770
* 888 17
* 4776 777
= 4777 4121
spec 4719 5 4720
refl 4775
law 4780
subst 4778 4774 4124 4779 4781
= 1 4777
* 4776 1
* 888 70
= 4784 4785
* 895 5
* 4787 1
* 895 59
= 4788 4789
all 4790
spec 86 777 1250
spec 4791 5 4792
spec 4786 770 4793
subst 4783 4775 4759 4794 4781
subst 4773 4775 4679 4782 4795
subst 4773 4679 4715 4734 4796
subst 4773 4715 4676 4724 4797
refl 4760
law 4799
subst 4772 4759 4676 4798 4800
subst 4763 4764 4677 4770 4801
+ 1665 1
* 888 4803
+ 4761 4512
= 4804 4805
* 895 8
* 895 1
+ 4787 4808
= 4807 4809
all 4810
spec 74 777 1250
spec 4811 4515 4812
spec 4806 17 4813
subst 4758 4760 4677 4802 4814
= 4672 4512
+ 1 112
= 113 4817
spec 15 17 1250
spec 4818 4515 4819
refl 4752
law 4821
subst 4816 4516 4754 4820 4822
subst 4753 4755 4677 4815 4823
+ 1 4752
refl 4825
law 4826
subst 4751 4752 4677 4824 4827
subst 4674 4678 4680 4750 4828
subst 4514 4516 112 4670 4829
subst 4384 4385 512 4511 4830
subst 4253 4255 364 4382 4831
subst 4123 4124 127 4250 4832
intro 4833
mp 3625 1250 1250
intro 4835
intro 4836
mp 3627 1250 4837
intro 4838
dne 4839
mp 3625 4834 4840
intro 4841
mp 3610 1250 1250
intro 4843
intro 4844
mp 3627 1250 4845
intro 4846
dne 4847
mp 3610 4842 4848
intro 4849
mp 3628 1250 1250
intro 4851
intro 4852
mp 3630 1250 4853
intro 4854
dne 4855
mp 3628 4850 4856
intro 4857
mp 3595 1250 1250
intro 4859
intro 4860
mp 3630 1250 4861
intro 4862
dne 4863
mp 3595 4858 4864
intro 4865
mp 3631 4866 1250
mp 4120 1250 4867
intro 4868
gen 4869
mp 3633 4117 4870
intro 4871
dne 4872
mp 3579 1250 4873
intro 4874
gen 4875
mp 3544 3576 4876
intro 4877
dne 4878
mp 3527 1250 4879
intro 4880
gen 4881
mp 3493 3525 4882
intro 4883
dne 4884
mp 3479 1250 4885
intro 4886
gen 4887
mp 3444 3476 4888
intro 4889
dne 4890
intro 4891
intro 4892
intro 4893
gen 4894
gen 4895
gen 4896
intro 4897
intro 4898
gen 4899
mp 3040 3427 4900
mp 2909 2981 4901
intro 4902
intro 4903
intro 4904
intro 4905
intro 4906
intro 4907
intro 4908
gen 4909
gen 4910
gen 4911
gen 4912
gen 4913
gen 4914
gen 4915
gen 4916
gen 4917
gen 4918
gen 4919
gen 4920
mp 1016 2894 4921
intro 4922
imp 528 191
all 4924
imp 363 4925
all 4926
* 561 364
s 4928
= 7 4929
imp 4930 89
all 4931
imp 4932 89
* 1 4929
+ 4934 5
= 512 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 4933 4940
imp 4941 89
imp 4942 191
= 113 112
imp 4944 89
all 4945
imp 4946 89
spec 4926 17 1250
spec 92 17 1250
mp 4947 4948 4949
spec 4943 1 4950
mp 624 4951 1250
intro 4952
= 7 127
imp 4954 89
all 4955
imp 4956 89
s 168
* 4958 512
s 4959
= 7 4960
imp 4961 89
all 4962
imp 4963 89
* 1 4960
+ 4965 5
= 519 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4964 4971
imp 4972 89
imp 4973 191
all 4974
imp 4957 4975
imp 4926 4976
all 4977
= 2 112
imp 4979 89
all 4980
imp 4981 89
* 51 364
s 4983
= 7 4984
imp 4985 89
all 4986
imp 4987 89
* 1 4984
+ 4989 5
= 512 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4988 4995
imp 4996 89
imp 4997 191
all 4998
imp 4982 4999
ind 4926
= 216 4984
imp 5002 89
all 5003
imp 5004 89
+ 4989 0
= 512 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5005 5011
imp 5012 89
= 216 1048
imp 5014 89
all 5015
imp 5016 89
+ 1053 0
= 519 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5017 5023
imp 5024 89
= 7 1048
imp 5026 89
all 5027
imp 5028 89
+ 1053 5
= 519 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5029 5035
imp 5036 89
imp 5037 3192
imp 5025 5038
= 169 807
imp 5040 89
all 5041
imp 5042 89
+ 812 17
= 690 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5043 5049
imp 5050 89
= 7 807
imp 5052 89
all 5053
imp 5054 89
+ 812 5
= 690 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
imp 5063 104
imp 5051 5064
all 5065
* 283 690
s 5067
= 169 5068
imp 5069 89
all 5070
imp 5071 89
* 1 5068
+ 5073 17
= 787 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5072 5079
imp 5080 89
= 7 5068
imp 5082 89
all 5083
imp 5084 89
+ 5073 5
= 787 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
imp 5093 104
imp 5081 5094
all 5095
all 5096
= 794 462
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 460 5102
imp 5103 89
= 794 617
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 616 5109
imp 5110 89
imp 5111 104
imp 5104 5112
all 5113
all 5114
all 5115
spec 630 364 1250
spec 5116 127 5117
spec 5097 0 5118
spec 5066 0 5119
spec 5039 1 5120
mp 5013 5121 1250
mp 4997 5122 1250
refl 0
law 5124
subst 191 0 1 5123 5125
intro 5126
gen 5127
intro 5128
mp 5000 5001 5129
* 283 519
s 5131
= 7 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 5
= 690 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
imp 5145 89
all 5146
* 168 690
s 5148
= 7 5149
imp 5150 89
all 5151
imp 5152 89
* 1 5149
+ 5154 5
= 787 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5153 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
= 794 318
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 307 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
all 5175
spec 335 512 1250
spec 5176 364 5177
spec 5165 5 5178
= 5 0
* 512 17
+ 5 5181
s 5182
+ 5183 1
* 2986 690
s 5185
= 5184 5186
imp 5187 89
all 5188
imp 5189 89
* 1 5186
+ 5191 5182
= 787 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5190 5197
imp 5198 89
imp 5199 89
imp 191 5200
imp 5201 89
imp 5202 89
all 5203
= 665 512
imp 5205 89
all 5206
imp 5207 89
= 562 519
imp 5209 89
all 5210
imp 5211 89
* 561 690
s 5213
= 7 5214
imp 5215 89
all 5216
imp 5217 89
* 1 5214
+ 5219 5
= 787 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5218 5225
imp 5226 89
* 519 17
+ 5 5228
s 5229
+ 5230 1
* 924 787
s 5232
= 5231 5233
imp 5234 89
all 5235
imp 5236 89
* 1 5233
+ 5238 5229
= 794 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5237 5244
imp 5245 89
imp 5246 89
imp 191 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5227 5252
imp 5212 5253
= 169 690
imp 5255 89
all 5256
imp 5257 89
* 168 787
s 5259
= 7 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 5
= 794 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
* 690 17
+ 5 5274
s 5275
+ 5276 1
* 736 794
s 5278
= 5277 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 5275
= 770 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
imp 5292 89
imp 191 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5273 5298
imp 5258 5299
all 5300
spec 5301 17 1250
spec 5254 1 5302
mp 5208 5303 1250
mp 5145 5304 1250
= 17 0
* 364 5
+ 1 5307
= 665 5186
imp 5309 89
all 5310
imp 5311 89
+ 5191 112
= 787 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5312 5318
imp 5319 89
* 519 112
+ 17 5321
s 5322
+ 5323 1
= 5324 5233
imp 5325 89
all 5326
imp 5327 89
+ 5238 5322
= 794 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5328 5334
imp 5335 89
= 7 5233
imp 5337 89
all 5338
imp 5339 89
+ 5238 5
= 794 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5340 5346
imp 5347 89
= 5182 1
imp 5348 5349
imp 5336 5350
s 821
* 5352 794
s 5353
= 169 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 17
= 770 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
= 7 5354
imp 5368 89
all 5369
imp 5370 89
+ 5359 5
= 770 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5371 5377
imp 5378 89
imp 5379 104
imp 5367 5380
all 5381
* 283 770
s 5383
= 169 5384
imp 5385 89
all 5386
imp 5387 89
* 1 5384
+ 5389 17
= 777 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5388 5395
imp 5396 89
= 7 5384
imp 5398 89
all 5399
imp 5400 89
+ 5389 5
= 777 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5401 5407
imp 5408 89
imp 5409 104
imp 5397 5410
all 5411
all 5412
= 888 462
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 460 5418
imp 5419 89
= 888 617
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 616 5425
imp 5426 89
imp 5427 104
imp 5420 5428
all 5429
all 5430
all 5431
spec 630 690 1250
spec 5432 519 5433
spec 5413 283 5434
spec 5382 5308 5435
spec 5351 17 5436
mp 5199 5437 1250
mp 5320 5438 1250
+ 1 5181
= 5440 0
= 1 5
refl 1
law 5443
subst 5442 1 0 1250 5444
* 512 1
+ 0 5446
= 5447 0
= 1 17
= 169 5214
imp 5450 89
all 5451
imp 5452 89
+ 5219 17
= 787 5454
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 5453 5459
imp 5460 89
* 563 787
s 5462
= 7 5463
imp 5464 89
all 5465
imp 5466 89
* 1 5463
+ 5468 5
= 794 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 5467 5474
imp 5475 89
imp 5476 191
= 128 519
imp 5478 89
all 5479
imp 5480 89
= 128 561
imp 5482 89
all 5483
imp 5484 89
+ 364 1
= 5486 563
imp 5487 89
all 5488
imp 5489 89
= 1346 5
imp 5491 89
all 5492
imp 5493 89
= 5486 5
imp 5495 89
all 5496
imp 5497 89
imp 5494 5498
imp 5490 5499
= 2967 17
imp 5501 89
all 5502
imp 5503 89
= 2967 5
imp 5505 89
all 5506
imp 5507 89
imp 108 5508
imp 5504 5509
all 5510
spec 125 112 1250
spec 5511 283 5512
spec 5500 512 5513
spec 102 112 1250
mp 5485 5514 5515
mp 5212 5516 1250
mp 5481 1250 5517
spec 5477 5 5518
mp 5461 5519 1250
refl 5
law 5521
subst 5449 5 0 5520 5522
* 512 0
+ 0 5524
= 5525 1
+ 0 0
add0 0
law 5528
= 5525 2
* 364 0
mul0 364
law 5532
+ 0 5531
refl 5534
law 5535
subst 5530 5531 0 5533 5536
subst 5526 5527 0 5529 5537
subst 5448 0 5 5523 5538
subst 5441 0 1 5445 5539
subst 191 5308 17 5439 5540
intro 5541
mp 5199 1250 1250
intro 5543
intro 5544
mp 5201 1250 5545
intro 5546
dne 5547
mp 5199 5542 5548
intro 5549
mp 191 1250 1250
intro 5551
intro 5552
mp 5201 1250 5553
intro 5554
dne 5555
mp 191 5550 5556
intro 5557
mp 5202 5558 1250
mp 5306 1250 5559
intro 5560
gen 5561
mp 5204 5305 5562
intro 5563
dne 5564
mp 5180 1250 5565
intro 5566
gen 5567
mp 5147 5179 5568
intro 5569
dne 5570
intro 5571
gen 5572
intro 5573
intro 5574
gen 5575
mp 4978 5130 5576
mp 4927 4953 5577
intro 5578
intro 5579
intro 5580
gen 5581
gen 5582
gen 5583
gen 5584
gen 5585
mp 769 4923 5586
intro 5587
imp 363 268
imp 229 5589
all 5590
+ 364 17
+ 5592 1
= 5593 5
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5591 5598
imp 5599 89
imp 5600 89
imp 229 5601
imp 5602 89
imp 5603 89
all 5604
+ 512 112
+ 5606 1
= 5607 5
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 271 5612
imp 5613 89
imp 5614 89
imp 229 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
spec 281 113 1250
spec 5620 5 5621
* 563 5
s 5623
= 562 5624
imp 5625 89
all 5626
imp 5627 89
* 1 5624
+ 5629 127
= 17 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5628 5635
imp 5636 89
= 169 519
imp 5638 89
all 5639
imp 5640 89
imp 5162 325
imp 5641 5642
all 5643
all 5644
imp 5645 89
imp 5637 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 699 650
imp 683 5655
all 5656
all 5657
imp 5658 89
all 5659
= 8 364
imp 5661 89
all 5662
imp 5663 89
imp 5664 268
imp 229 5665
all 5666
imp 5162 650
imp 5641 5668
all 5669
all 5670
imp 5671 89
all 5672
imp 5673 89
imp 5508 5674
imp 5667 5675
imp 229 5676
+ 519 1
= 5678 5
imp 5679 89
all 5680
imp 5681 89
imp 5273 650
imp 511 5683
all 5684
all 5685
imp 5686 89
all 5687
imp 5688 89
imp 5682 5689
imp 271 5690
imp 229 5691
all 5692
= 4619 5
imp 5694 89
all 5695
imp 5696 89
= 770 521
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 518 5702
imp 5703 89
imp 5704 650
imp 511 5705
all 5706
all 5707
imp 5708 89
all 5709
imp 5710 89
imp 5697 5711
imp 271 5712
imp 229 5713
all 5714
all 5715
spec 663 127 1250
spec 5716 112 5717
spec 5693 17 5718
spec 5677 1 5719
mp 229 5720 1250
mp 5591 5721 1250
= 5486 5592
imp 5723 89
all 5724
imp 5725 89
= 2967 5606
imp 5727 89
all 5728
imp 5729 89
imp 5611 5508
imp 5730 5731
= 5678 17
imp 5733 89
all 5734
imp 5735 89
imp 108 5682
imp 5736 5737
all 5738
+ 127 5
spec 125 127 1250
spec 5739 5740 5741
spec 5732 1 5742
= 5740 5740
spec 5724 5 1250
refl 5740
law 5746
mp 5744 5745 5747
intro 5748
mp 5726 5743 5749
mp 5597 5750 1250
mp 5498 5722 5751
* 821 5
s 5753
= 1346 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 364
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
imp 5273 325
imp 5258 5768
all 5769
all 5770
imp 5771 89
imp 5767 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
* 563 112
s 5781
= 562 5782
imp 5783 89
all 5784
imp 5785 89
* 1 5782
+ 5787 127
= 5 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5786 5793
imp 5794 89
= 7 381
imp 5796 89
all 5797
imp 5798 89
* 1 381
+ 5800 5
= 127 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5799 5806
imp 5807 89
= 112 5801
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5799 5813
imp 5814 89
imp 5808 5815
imp 5641 5816
all 5817
all 5818
imp 5819 89
imp 5795 5820
imp 5821 89
imp 5822 89
all 5823
imp 5664 416
imp 229 5825
all 5826
= 8 512
imp 5828 89
all 5829
imp 5830 89
imp 5831 497
imp 229 5832
all 5833
* 821 127
s 5835
= 169 5836
imp 5837 89
all 5838
imp 5839 89
* 1 5836
+ 5841 17
= 5 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5840 5847
imp 5848 89
= 364 521
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 518 5854
imp 5855 89
imp 5856 535
imp 5258 5857
all 5858
all 5859
imp 5860 89
imp 5849 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 264 5866
imp 5834 5867
imp 493 5868
imp 264 368
imp 229 5870
all 5871
= 169 384
imp 5873 89
all 5874
imp 5875 89
* 1 384
+ 5877 17
= 5 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5876 5883
imp 5884 89
= 512 692
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 689 5890
imp 5891 89
= 112 692
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 689 5897
imp 5898 89
imp 5892 5899
imp 511 5900
all 5901
all 5902
imp 5903 89
imp 5885 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 363 5909
imp 5872 5910
imp 359 5911
all 5912
spec 551 1 1250
spec 550 5 5914
spec 5913 112 5915
spec 5869 17 5916
mp 225 5917 1250
mp 5827 5918 1250
= 5607 17
imp 5920 89
all 5921
imp 5922 89
= 113 5606
imp 5924 89
all 5925
imp 5926 89
+ 519 127
= 128 5928
imp 5929 89
all 5930
imp 5931 89
+ 5928 1
= 5933 5
imp 5934 89
all 5935
imp 5936 89
imp 5937 635
imp 5932 5938
= 5486 17
imp 5940 89
all 5941
imp 5942 89
imp 108 5498
imp 5943 5944
all 5945
spec 125 17 1250
spec 5946 5592 5947
spec 5939 5 5948
+ 17 364
= 5950 5592
spec 5925 364 1250
spec 4818 364 4819
mp 5951 5952 5953
intro 5954
mp 5927 5949 5955
mp 5923 5956 1250
mp 117 5919 5957
* 1347 5
s 5959
= 4256 5960
imp 5961 89
all 5962
imp 5963 89
* 1 5960
+ 5965 512
= 17 5966
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5964 5971
imp 5972 89
= 169 787
imp 5974 89
all 5975
imp 5976 89
* 168 794
s 5978
= 7 5979
imp 5980 89
all 5981
imp 5982 89
* 1 5979
+ 5984 5
= 770 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5983 5990
imp 5991 89
imp 5992 325
imp 5977 5993
all 5994
all 5995
imp 5996 89
imp 5973 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
spec 6003 1 1250
imp 5162 5815
imp 5641 6007
all 6008
all 6009
imp 6010 89
imp 5795 6011
imp 6012 89
spec 5775 17 1250
mp 5795 1250 1250
= 665 690
imp 6016 89
all 6017
imp 6018 89
* 283 512
s 6020
= 7 6021
imp 6022 89
all 6023
imp 6024 89
* 1 6021
+ 6026 5
= 364 6027
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
imp 6025 6032
imp 6033 89
= 127 6027
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
imp 6025 6039
imp 6040 89
imp 6034 6041
imp 6019 6042
= 364 692
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 689 6048
imp 6049 89
imp 5892 6050
imp 5977 6051
all 6052
spec 6053 5 1250
spec 6043 1 6054
mp 5641 6055 1250
* 283 787
s 6057
= 7 6058
imp 6059 89
all 6060
imp 6061 89
* 1 6058
+ 6063 5
= 794 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6062 6069
imp 6070 89
imp 6071 6034
imp 6019 6072
imp 5992 5892
imp 5977 6074
all 6075
spec 6076 5 1250
spec 6073 1 6077
mp 5641 6078 1250
mp 5162 6079 1250
mp 5808 6056 6080
intro 6081
intro 6082
gen 6083
gen 6084
mp 6010 6015 6085
intro 6086
mp 6013 6014 6087
intro 6088
mp 5777 6006 6089
intro 6090
intro 6091
mp 5819 1250 1250
intro 6093
intro 6094
mp 5821 1250 6095
intro 6096
dne 6097
mp 5819 6092 6098
intro 6099
intro 6015
intro 6101
mp 5821 1250 6102
intro 6103
dne 6104
mp 5795 6100 6105
intro 6106
mp 5822 6107 1250
mp 6005 1250 6108
intro 6109
gen 6110
mp 5824 5958 6111
intro 6112
dne 6113
mp 5780 1250 6114
intro 6115
gen 6116
mp 5660 5752 6117
intro 6118
dne 6119
intro 6120
mp 5597 1250 1250
intro 6122
intro 6123
mp 5599 1250 6124
intro 6125
dne 6126
mp 5597 6121 6127
intro 6128
mp 5591 1250 1250
intro 6130
intro 6131
mp 5599 1250 6132
intro 6133
dne 6134
mp 5591 6129 6135
intro 6136
mp 5600 1250 1250
intro 6138
intro 6139
mp 5602 1250 6140
intro 6141
dne 6142
mp 5600 6137 6143
intro 6144
mp 229 1250 1250
intro 6146
intro 6147
mp 5602 1250 6148
intro 6149
dne 6150
mp 229 6145 6151
intro 6152
mp 5603 6153 1250
mp 5654 1250 6154
intro 6155
gen 6156
mp 5605 5622 6157
intro 6158
dne 6159
gen 6160
gen 6161
gen 6162
gen 6163
mp 716 5588 6164
intro 6165
= 169 127
imp 6167 89
all 6168
imp 6169 89
imp 699 5815
imp 6170 6171
all 6172
all 6173
imp 6174 89
all 6175
imp 6176 89
imp 264 6177
all 6178
= 25 17
imp 6180 89
all 6181
imp 6182 89
spec 6178 5 1250
spec 92 5 1250
mp 6183 6184 6185
intro 6186
= 169 561
imp 6188 89
all 6189
imp 6190 89
imp 6191 6171
all 6192
all 6193
imp 6194 89
all 6195
imp 6196 89
imp 423 6197
imp 6178 6198
all 6199
= 2 17
imp 6201 89
all 6202
imp 6203 89
= 169 0
imp 6205 89
all 6206
imp 6207 89
imp 6208 651
all 6209
all 6210
imp 6211 89
all 6212
imp 6213 89
imp 6204 6214
ind 6178
= 512 5801
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 5799 6221
imp 6222 89
= 0 318
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 307 6228
imp 6229 89
imp 6223 6230
imp 6208 6231
all 6232
all 6233
spec 6212 0 1250
= 169 17
imp 6236 89
all 6237
imp 6238 89
spec 181 5 1250
= 665 0
imp 6241 89
all 6242
imp 6243 89
= 665 5
imp 6245 89
all 6246
imp 6247 89
imp 97 6248
imp 6244 6249
= 562 17
imp 6251 89
all 6252
imp 6253 89
= 562 5
imp 6255 89
all 6256
imp 6257 89
imp 108 6258
imp 6254 6259
all 6260
spec 125 6 1250
spec 6261 0 6262
spec 6250 5 6263
mp 6208 6264 1250
spec 97 5 1250
mp 6204 6265 6266
mp 6239 6240 6267
intro 6268
dne 6269
intro 6270
intro 6271
gen 6272
gen 6273
mp 6234 6235 6274
intro 6275
intro 6276
mp 6215 6216 6277
mp 264 1250 1250
= 169 563
imp 6280 89
all 6281
imp 6282 89
imp 5162 535
imp 6283 6284
all 6285
all 6286
imp 6287 89
all 6288
imp 6289 89
= 519 6027
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6025 6295
imp 6296 89
imp 6297 89
all 6298
imp 699 89
all 6300
imp 6301 89
= 787 318
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 307 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
all 6312
spec 335 364 1250
spec 6313 127 6314
spec 6302 5 6315
= 169 821
imp 6317 89
all 6318
imp 6319 89
imp 5273 5899
imp 6320 6321
all 6322
all 6323
imp 6324 89
all 6325
imp 6326 89
= 169 4929
imp 6328 89
all 6329
imp 6330 89
+ 4934 17
= 5 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6331 6337
imp 6338 89
imp 6050 5899
imp 683 6340
all 6341
all 6342
imp 6343 89
imp 6339 6344
imp 6345 89
imp 6346 89
all 6347
= 216 364
imp 6349 89
all 6350
imp 6351 89
= 59 512
imp 6353 89
all 6354
imp 6355 89
imp 5664 6356
imp 229 6357
all 6358
= 169 1093
imp 6360 89
all 6361
imp 6362 89
+ 1098 17
= 5 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 6363 6369
imp 6370 89
= 512 5155
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 5153 6376
imp 6377 89
= 112 5155
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 5153 6383
imp 6384 89
imp 6378 6385
imp 5641 6386
all 6387
all 6388
imp 6389 89
imp 6371 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 5664 6395
imp 6359 6396
imp 6352 6397
= 216 512
imp 6399 89
all 6400
imp 6401 89
= 59 519
imp 6403 89
all 6404
imp 6405 89
imp 264 6406
imp 229 6407
all 6408
= 169 5132
imp 6410 89
all 6411
imp 6412 89
+ 5137 17
= 5 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
= 519 5266
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 5264 6426
imp 6427 89
= 112 5266
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 5264 6433
imp 6434 89
imp 6428 6435
imp 511 6436
all 6437
all 6438
imp 6439 89
imp 6421 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 5831 6445
imp 6409 6446
imp 6402 6447
all 6448
= 690 521
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 518 6454
imp 6455 89
imp 6456 535
imp 511 6457
all 6458
all 6459
imp 6460 89
imp 507 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 264 6466
imp 500 6467
imp 493 6468
all 6469
all 6470
spec 551 5 1250
spec 6471 112 6472
spec 6449 17 6473
spec 6398 1 6474
mp 359 6475 1250
imp 2898 6356
imp 229 6477
spec 6478 1 1250
mp 229 6479 1250
= 128 512
imp 6481 89
all 6482
imp 6483 89
= 25 364
imp 6485 89
all 6486
imp 6487 89
imp 5498 108
imp 6488 6489
spec 125 1 1250
spec 124 112 6491
spec 6490 364 6492
mp 363 6493 1250
mp 6484 6494 1250
mp 5831 6480 6495
intro 6496
intro 6497
gen 6498
mp 371 6476 6499
= 5678 127
imp 6501 89
all 6502
imp 6503 89
= 25 690
imp 6505 89
all 6506
imp 6507 89
imp 5697 108
imp 6508 6509
spec 124 512 6491
spec 6510 112 6511
* 561 519
s 6513
= 7 6514
imp 6515 89
all 6516
imp 6517 89
* 1 6514
+ 6519 5
= 690 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6518 6525
imp 6526 89
= 8 690
imp 6528 89
all 6529
imp 6530 89
imp 6527 6531
= 8 787
imp 6533 89
all 6534
imp 6535 89
imp 5162 6536
all 6537
= 8 794
imp 6539 89
all 6540
imp 6541 89
imp 5172 6542
all 6543
all 6544
spec 556 512 1250
spec 6545 364 6546
spec 6538 17 6547
spec 6532 1 6548
mp 6297 6549 1250
mp 2898 6512 6550
mp 6504 6551 1250
mp 363 6500 6552
= 169 1347
imp 6554 89
all 6555
imp 6556 89
imp 5992 6385
imp 6557 6558
all 6559
all 6560
imp 6561 89
all 6562
imp 6563 89
spec 6562 1 1250
= 5 364
imp 6566 89
= 665 519
imp 6568 89
all 6569
imp 6570 89
= 512 5086
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 5085 6576
imp 6577 89
= 127 5086
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 5085 6583
imp 6584 89
imp 6578 6585
imp 6571 6586
= 364 5266
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 5264 6592
imp 6593 89
imp 6428 6594
imp 5258 6595
all 6596
spec 6597 5 1250
spec 6587 1 6598
mp 683 6599 1250
* 283 794
s 6601
= 7 6602
imp 6603 89
all 6604
imp 6605 89
* 1 6602
+ 6607 5
= 770 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6606 6613
imp 6614 89
imp 6615 6578
imp 6571 6616
* 168 770
s 6618
= 7 6619
imp 6620 89
all 6621
imp 6622 89
* 1 6619
+ 6624 5
= 777 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 6623 6630
imp 6631 89
imp 6632 6428
imp 5258 6633
all 6634
spec 6635 5 1250
spec 6617 1 6636
mp 683 6637 1250
mp 5273 6638 1250
mp 6050 6600 6639
intro 6640
= 25 512
imp 6642 89
all 6643
imp 6644 89
= 17 1
imp 6646 89
imp 6647 6248
imp 121 6648
spec 210 5 1250
spec 6649 364 6650
= 665 6
imp 6652 89
all 6653
imp 6654 89
imp 6655 121
spec 252 5 1250
spec 6656 364 6657
mp 6320 6658 1250
mp 6645 6651 6659
mp 6567 6660 1250
mp 683 6641 6661
mp 5899 1250 6662
intro 6663
* 6 690
s 6665
= 169 6666
imp 6667 89
all 6668
imp 6669 89
* 1 6666
+ 6671 17
= 127 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6670 6677
imp 6678 89
subst 5449 5 364 1250 5522
= 7 838
imp 6681 89
all 6682
imp 6683 89
+ 843 5
= 794 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
= 127 1385
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 1383 6697
imp 6698 89
= 562 838
imp 6700 89
all 6701
imp 6702 89
+ 843 127
= 794 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6703 6709
imp 6710 89
= 1346 1364
imp 6712 89
all 6713
imp 6714 89
+ 1369 364
= 770 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6715 6721
imp 6722 89
= 7 1364
imp 6724 89
all 6725
imp 6726 89
+ 1369 5
= 770 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 6727 6733
imp 6734 89
= 127 1
imp 6735 6736
imp 6723 6737
= 7 1557
imp 6739 89
all 6740
imp 6741 89
+ 1562 5
= 777 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6742 6748
imp 6749 89
imp 6750 104
imp 1570 6751
all 6752
* 283 777
s 6754
= 169 6755
imp 6756 89
all 6757
imp 6758 89
* 1 6755
+ 6760 17
= 888 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6759 6766
imp 6767 89
= 7 6755
imp 6769 89
all 6770
imp 6771 89
+ 6760 5
= 888 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6772 6778
imp 6779 89
imp 6780 104
imp 6768 6781
all 6782
all 6783
= 895 462
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 460 6789
imp 6790 89
= 895 617
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 616 6796
imp 6797 89
imp 6798 104
imp 6791 6799
all 6800
all 6801
all 6802
spec 630 787 1250
spec 6803 690 6804
spec 6784 364 6805
spec 6753 112 6806
spec 6738 1 6807
mp 6711 6808 1250
mp 6692 6809 1250
subst 6699 112 1 6810 1250
intro 6811
* 6 794
s 6813
= 169 6814
imp 6815 89
all 6816
imp 6817 89
* 1 6814
+ 6819 17
= 770 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6818 6825
imp 6826 89
= 1 512
refl 364
law 6829
subst 6828 364 5 6680 6830
subst 6827 5 364 6831 1250
mp 6692 6812 6832
subst 6679 364 5 6680 6833
mp 5899 1250 6834
intro 6835
mp 6567 6664 6836
intro 6837
dne 6838
intro 6839
intro 6840
gen 6841
gen 6842
mp 6324 6565 6843
intro 6844
intro 6845
mp 6343 1250 1250
intro 6847
intro 6848
mp 6345 1250 6849
intro 6850
dne 6851
mp 6343 6846 6852
intro 6853
mp 6339 1250 1250
intro 6855
intro 6856
mp 6345 1250 6857
intro 6858
dne 6859
mp 6339 6854 6860
intro 6861
mp 6346 6862 1250
mp 6564 1250 6863
intro 6864
gen 6865
mp 6348 6553 6866
intro 6867
dne 6868
mp 6327 1250 6869
intro 6870
gen 6871
mp 6299 6316 6872
intro 6873
dne 6874
mp 6290 1250 6875
intro 6876
gen 6877
mp 6176 6279 6878
intro 6879
dne 6880
intro 6881
= 25 168
imp 6883 89
all 6884
imp 6885 89
imp 186 108
imp 6886 6887
spec 124 193 6491
spec 6888 17 6889
spec 102 1 1250
mp 102 6890 6891
mp 423 6892 1250
mp 264 6882 6893
intro 6894
intro 6895
gen 6896
mp 6200 6278 6897
mp 6179 6187 6898
intro 6899
intro 6900
intro 6901
gen 6902
gen 6903
gen 6904
gen 6905
mp 664 6166 6906
intro 6907
+ 470 5
= 6909 364
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 616 6914
imp 6915 89
+ 470 17
= 6917 364
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 460 6922
imp 6923 89
= 665 4929
imp 6925 89
all 6926
imp 6927 89
* 4929 1
+ 6929 112
= 6930 512
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6928 6935
imp 6936 89
+ 6929 5
= 6938 512
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 4933 6943
imp 6944 89
imp 6945 6646
imp 6937 6946
* 1093 1
+ 6948 17
= 6949 519
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6363 6954
imp 6955 89
+ 6948 5
= 6957 519
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 1097 6962
imp 6963 89
imp 6964 104
imp 6956 6965
all 6966
= 587 690
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 586 6972
imp 6973 89
= 289 690
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 287 6979
imp 6980 89
imp 6981 104
imp 6974 6982
all 6983
all 6984
spec 606 127 1250
spec 6985 302 6986
spec 6967 5 6987
spec 6947 1 6988
imp 4942 6945
* 514 1
+ 6991 5
= 6992 519
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 518 6997
imp 6998 89
imp 528 6999
all 7000
= 690 318
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 307 7006
imp 7007 89
= 309 690
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 307 7013
imp 7014 89
imp 7008 7015
all 7016
all 7017
spec 611 127 1250
spec 7018 112 7019
spec 7001 17 7020
spec 6990 5 7021
mp 469 7022 1250
mp 6924 6989 7023
spec 6990 1 7021
mp 624 7025 1250
mp 6916 7024 7026
intro 7027
intro 7028
gen 7029
gen 7030
gen 7031
gen 7032
gen 7033
mp 631 6908 7034
intro 7035
mp 307 1250 1250
intro 7037
intro 7038
mp 324 1250 7039
intro 7040
dne 7041
mp 307 1250 7042
mp 322 1250 1250
intro 7044
intro 7045
mp 324 1250 7046
intro 7047
dne 7048
spec 6919 1 1250
* 428 5
+ 7051 17
= 7052 1
= 1 364
refl 127
law 7055
subst 7054 127 318 1250 7056
= 7052 42
= 470 461
spec 66 303 1250
spec 7059 1 7060
refl 309
law 7062
subst 7058 308 317 7061 7063
subst 7053 318 127 7057 7064
mp 310 7050 7065
intro 7066
mp 6921 1250 7067
intro 7068
gen 7069
mp 321 7049 7070
intro 7071
dne 7072
mp 313 7043 7073
intro 7074
intro 7075
gen 7076
gen 7077
gen 7078
gen 7079
mp 612 7036 7080
intro 7081
imp 573 89
all 7083
= 112 17
+ 568 17
= 569 7086
+ 1 127
= 7088 4817
= 127 112
imp 7089 7090
+ 1 364
= 7092 13
= 364 5
imp 7093 7094
all 7095
spec 46 112 1250
spec 7096 17 7097
spec 7091 568 7098
* 563 17
+ 7100 127
= 7101 1
= 512 1
* 563 1
+ 7104 112
+ 7100 112
= 7105 7106
imp 264 6646
imp 121 7108
spec 214 5 1250
spec 7109 1 7110
= 665 563
imp 7112 89
all 7113
imp 7114 89
= 562 821
imp 7116 89
all 7117
imp 7118 89
+ 5623 112
= 7120 512
+ 7104 127
= 7122 512
imp 7123 204
imp 7121 7124
imp 7119 7125
= 1346 1347
imp 7127 89
all 7128
imp 7129 89
+ 5753 127
= 7131 519
* 821 1
+ 7133 364
= 7134 519
imp 7135 204
imp 7132 7136
imp 7130 7137
all 7138
= 4256 1540
imp 7140 89
all 7141
imp 7142 89
+ 5959 364
= 7144 690
* 1347 1
+ 7146 17
= 7147 690
imp 7148 204
imp 7145 7149
imp 7143 7150
all 7151
all 7152
= 562 1734
imp 7154 89
all 7155
imp 7156 89
* 1540 5
+ 7158 112
= 7159 787
* 1540 1
+ 7161 17
= 7162 787
imp 7163 204
imp 7160 7164
imp 7157 7165
all 7166
all 7167
all 7168
= 569 794
= 572 794
imp 7171 204
imp 7170 7172
imp 567 7173
all 7174
all 7175
all 7176
all 7177
spec 581 364 1250
spec 7178 127 7179
spec 7169 17 7180
spec 7153 112 7181
spec 7139 1 7182
spec 7126 5 7183
mp 7115 7184 1250
mp 573 7185 1250
mp 570 7186 1250
mp 108 7111 7187
= 1346 821
imp 7189 89
all 7190
imp 7191 89
= 7101 512
= 7105 512
imp 7194 264
imp 7193 7195
imp 7192 7196
= 4256 1347
imp 7198 89
all 7199
imp 7200 89
+ 5753 364
= 7202 519
+ 7133 127
= 7204 519
imp 7205 204
imp 7203 7206
imp 7201 7207
all 7208
= 3281 1540
imp 7210 89
all 7211
imp 7212 89
+ 5959 512
= 7214 690
imp 7215 7149
imp 7213 7216
all 7217
all 7218
spec 7169 112 7180
spec 7219 17 7220
spec 7209 5 7221
spec 7197 1 7222
mp 567 7223 1250
mp 570 7224 1250
mp 573 7225 1250
mp 204 7188 7226
subst 5449 5 1 7227 5522
subst 5442 1 5 7228 5444
refl 7086
law 7230
subst 7107 5 1 7229 7231
= 1 7120
refl 572
law 7234
subst 7233 572 364 1250 7235
subst 7103 572 7086 7232 7236
subst 7102 364 7086 7237 1250
mp 7087 7099 7238
mp 7085 1250 7239
intro 7240
gen 7241
mp 7084 1250 7242
intro 7243
dne 7244
mp 37 1250 7245
intro 7246
gen 7247
mp 590 1250 7248
intro 7249
dne 7250
intro 7251
mp 598 1250 1250
intro 7253
intro 7254
mp 600 1250 7255
intro 7256
dne 7257
mp 598 7252 7258
intro 7259
mp 287 1250 1250
intro 7261
intro 7262
mp 600 1250 7263
intro 7264
dne 7265
mp 287 7260 7266
intro 7267
mp 601 7268 1250
intro 7269
mp 591 1250 1250
intro 7271
intro 7272
mp 593 1250 7273
intro 7274
dne 7275
mp 591 7270 7276
intro 7277
mp 586 1250 1250
intro 7279
intro 7280
mp 593 1250 7281
intro 7282
dne 7283
mp 586 7278 7284
intro 7285
mp 594 7286 1250
intro 7287
intro 7288
gen 7289
gen 7290
gen 7291
gen 7292
mp 607 7082 7293
intro 7294
s 7101
+ 7296 1
= 7297 7101
imp 7298 89
all 7299
imp 7300 89
spec 181 569 1250
+ 7120 1
= 7303 7101
imp 7304 89
all 7305
imp 7306 89
= 7297 7120
imp 7308 89
all 7309
imp 7310 89
* 821 112
+ 7312 364
s 7313
+ 7314 1
* 821 17
+ 7316 127
= 7315 7317
imp 7318 89
all 7319
imp 7320 89
+ 7317 1
= 7322 5
imp 7323 89
all 7324
imp 7325 89
= 7315 5
imp 7327 89
all 7328
imp 7329 89
imp 7326 7330
imp 7321 7331
* 1347 127
+ 7333 512
s 7334
+ 7335 1
= 7336 17
imp 7337 89
all 7338
imp 7339 89
= 7336 5
imp 7341 89
all 7342
imp 7343 89
imp 108 7344
imp 7340 7345
all 7346
s 569
spec 125 7348 1250
spec 7347 572 7349
spec 7332 569 7350
+ 7100 563
+ 7352 1
= 7353 7120
imp 7354 89
all 7355
imp 7356 89
= 7297 7352
imp 7358 89
all 7359
imp 7360 89
+ 7312 821
= 7315 7362
imp 7363 89
all 7364
imp 7365 89
+ 7362 1
= 7367 5
imp 7368 89
all 7369
imp 7370 89
imp 7371 7330
imp 7366 7372
+ 568 561
spec 7347 7374 7349
spec 7373 572 7375
+ 7100 561
+ 7377 1
= 7378 7352
imp 7379 89
all 7380
imp 7381 89
= 7297 7377
imp 7383 89
all 7384
imp 7385 89
+ 7312 563
= 7315 7387
imp 7388 89
all 7389
imp 7390 89
+ 7387 1
= 7392 5
imp 7393 89
all 7394
imp 7395 89
imp 7396 7330
imp 7391 7397
+ 568 283
spec 7347 7399 7349
spec 7398 7374 7400
= 7348 7399
= 7296 1
imp 7403 7330
spec 110 7348 1250
spec 7404 7399 7405
= 1 7377
addS 568 112
law 7408
refl 7399
law 7410
subst 7407 7399 7348 7409 7411
mp 7402 7406 7412
mp 7386 7401 7413
+ 7100 1
= 7415 7100
imp 7416 89
all 7417
imp 7418 89
+ 7312 1
= 7420 7312
imp 7421 89
all 7422
imp 7423 89
+ 7312 5
= 7392 7425
imp 7426 89
all 7427
imp 7428 89
imp 5494 7429
imp 7424 7430
+ 7333 1
= 7432 7333
imp 7433 89
all 7434
imp 7435 89
+ 7333 17
+ 7437 1
+ 7333 5
= 7438 7439
imp 7440 89
all 7441
imp 7442 89
imp 108 7443
imp 7436 7444
all 7445
* 1540 364
+ 7447 1
= 7448 112
imp 7449 89
all 7450
imp 7451 89
+ 7447 17
+ 7453 1
= 7454 135
imp 7455 89
all 7456
imp 7457 89
imp 108 7458
imp 7452 7459
all 7460
all 7461
spec 144 568 1250
spec 7462 568 7463
spec 7446 283 7464
spec 7431 561 7465
spec 92 568 1250
mp 7419 7466 7467
mp 567 7468 1250
mp 7382 7414 7469
mp 7361 7376 7470
+ 5623 1
= 7472 7120
imp 7473 89
all 7474
imp 7475 89
= 7353 5623
imp 7477 89
all 7478
imp 7479 89
= 7367 7316
imp 7481 89
all 7482
imp 7483 89
+ 7316 1
= 7485 5
imp 7486 89
all 7487
imp 7488 89
imp 7489 7371
imp 7484 7490
+ 7333 1347
+ 7492 1
= 7493 17
imp 7494 89
all 7495
imp 7496 89
= 7493 5
imp 7498 89
all 7499
imp 7500 89
imp 108 7501
imp 7497 7502
all 7503
spec 125 7374 1250
spec 7504 571 7505
spec 7491 572 7506
* 563 168
+ 7508 1
= 7509 5623
imp 7510 89
all 7511
imp 7512 89
= 7353 7508
imp 7514 89
all 7515
imp 7516 89
* 821 283
= 7367 7518
imp 7519 89
all 7520
imp 7521 89
+ 7518 1
= 7523 5
imp 7524 89
all 7525
imp 7526 89
imp 7527 7371
imp 7522 7528
* 561 6
spec 7504 7530 7505
spec 7529 571 7531
= 7374 7530
= 7352 1
imp 7534 7371
spec 110 7374 1250
spec 7535 7530 7536
= 1 7508
mulS 561 5
law 7539
refl 7530
law 7541
subst 7538 7530 7374 7540 7542
mp 7533 7537 7543
mp 7517 7532 7544
= 1346 563
imp 7546 89
all 7547
imp 7548 89
= 4256 821
imp 7550 89
all 7551
imp 7552 89
= 7523 5753
imp 7554 89
all 7555
imp 7556 89
imp 6248 7557
imp 7553 7558
= 3281 1347
imp 7560 89
all 7561
imp 7562 89
* 1347 17
+ 7564 1
= 7565 5959
imp 7566 89
all 7567
imp 7568 89
imp 108 7569
imp 7563 7570
all 7571
= 3294 112
imp 7573 89
all 7574
imp 7575 89
* 1540 17
+ 7577 1
= 7578 148
imp 7579 89
all 7580
imp 7581 89
imp 108 7582
imp 7576 7583
all 7584
all 7585
spec 157 561 1250
spec 7586 561 7587
spec 7572 6 7588
spec 7559 1 7589
spec 92 561 1250
mp 7549 7590 7591
mp 186 7592 1250
mp 7513 7545 7593
mp 7480 7507 7594
= 572 572
spec 7474 17 1250
mp 7596 7597 7235
intro 7598
mp 7476 7595 7599
mp 7357 7471 7600
mp 7311 7351 7601
= 572 569
= 7120 1
imp 7604 7326
spec 110 572 1250
spec 7605 569 7606
= 1 7101
refl 569
law 7609
subst 7608 569 364 1250 7610
subst 7604 364 569 7611 1250
mp 7603 7607 7612
mp 7307 7602 7613
mp 7301 7302 7614
intro 7615
imp 204 89
spec 559 1 1250
spec 558 5 7618
mp 7617 7619 1250
mp 186 7616 7620
intro 7621
dne 7622
intro 7623
intro 7624
intro 7625
gen 7626
gen 7627
gen 7628
gen 7629
gen 7630
gen 7631
mp 582 7295 7632
intro 7633
imp 5442 89
spec 210 1 1250
spec 209 5 7636
imp 272 264
spec 206 5 1250
spec 7638 1 7639
mp 200 7640 1250
mp 204 7637 7641
imp 6646 121
spec 110 5 1250
spec 7643 1 7644
subst 5442 1 5 1250 5444
mp 104 7645 7646
mp 108 1250 7647
intro 7648
mp 7635 7642 7649
intro 7650
gen 7651
gen 7652
mp 560 7634 7653
intro 7654
+ 5 317
= 7656 127
spec 6486 317 1250
* 5 428
+ 17 7659
= 7660 1
= 25 42
spec 15 5 1250
spec 7662 317 7663
subst 7661 318 127 7057 7664
mp 7657 7658 7665
intro 7666
mp 6488 1250 7667
intro 7668
gen 7669
mp 321 7049 7670
intro 7671
dne 7672
intro 7673
gen 7674
gen 7675
gen 7676
gen 7677
mp 557 7655 7678
intro 7679
* 6 364
s 7681
* 7682 1
* 4929 17
s 7684
= 7683 7685
imp 7686 89
all 7687
imp 7688 89
imp 4957 7689
all 7690
imp 7691 89
all 7692
imp 204 368
imp 229 7694
all 7695
* 6 512
s 7697
* 7698 1
* 6021 17
s 7700
= 7699 7701
imp 7702 89
all 7703
imp 7704 89
imp 423 7705
all 7706
imp 7707 89
all 7708
imp 7709 89
imp 7696 7710
imp 359 7711
spec 442 17 1250
spec 7712 5 7713
mp 493 7714 1250
mp 500 7715 1250
+ 4934 112
= 5 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 6928 7722
imp 7723 89
imp 699 5899
imp 683 7725
all 7726
all 7727
imp 7728 89
imp 7724 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
s 7051
* 427 364
+ 7736 17
* 7735 7737
+ 364 7738
= 7739 462
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 460 7744
imp 7745 89
* 1093 112
s 7747
* 1092 519
+ 7749 127
* 7748 7750
+ 519 7751
= 7752 521
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 518 7757
imp 7758 89
imp 528 7759
imp 511 7760
all 7761
all 7762
imp 7763 89
imp 7746 7764
imp 7765 89
s 308
* 302 127
+ 7768 5
* 7767 7769
+ 127 7770
spec 7732 7771 1250
= 25 427
imp 7773 89
all 7774
imp 7775 89
imp 121 6655
spec 175 5 1250
spec 7777 302 7778
= 128 427
imp 7780 89
all 7781
imp 7782 89
= 25 127
imp 7784 89
all 7785
imp 7786 89
= 113 364
imp 7788 89
all 7789
imp 7790 89
imp 5498 121
imp 7791 7792
= 128 17
imp 7794 89
all 7795
imp 7796 89
imp 108 635
imp 7797 7798
all 7799
spec 125 5 1250
spec 7800 112 7801
spec 7793 302 7802
mp 7787 7803 1250
+ 717 1
= 7805 427
imp 7806 89
all 7807
imp 7808 89
= 128 717
imp 7810 89
all 7811
imp 7812 89
= 5486 4983
imp 7814 89
all 7815
imp 7816 89
+ 4983 1
= 7818 5
imp 7819 89
all 7820
imp 7821 89
imp 7822 5498
imp 7817 7823
* 51 112
spec 5511 7825 5512
spec 7824 302 7826
= 112 7825
imp 6736 5498
spec 110 112 1250
spec 7829 7825 7830
= 1 717
spec 56 112 1250
refl 7825
law 7834
subst 7832 7825 112 7833 7835
mp 7828 7831 7836
mp 7813 7827 7837
= 128 127
imp 7839 89
all 7840
imp 7841 89
= 216 283
imp 7843 89
all 7844
imp 7845 89
= 216 561
imp 7847 89
all 7848
imp 7849 89
= 7818 568
imp 7851 89
all 7852
imp 7853 89
imp 5498 7854
imp 7850 7855
= 216 563
imp 7857 89
all 7858
imp 7859 89
* 51 17
+ 7861 1
= 7862 5623
imp 7863 89
all 7864
imp 7865 89
imp 108 7866
imp 7860 7867
all 7868
= 7862 148
imp 7870 89
all 7871
imp 7872 89
imp 108 7873
imp 493 7874
all 7875
all 7876
spec 157 51 1250
spec 7877 168 7878
spec 7869 112 7879
spec 7856 112 7880
spec 220 17 1250
mp 7846 7881 7882
spec 92 112 1250
mp 7842 7883 7884
mp 7809 7838 7885
mp 7783 7804 7886
mp 7776 7779 7887
mp 460 1250 7888
* 1 7769
+ 7890 127
* 7891 303
+ 7892 5
= 7771 7893
spec 7741 7891 1250
s 470
* 7896 7737
+ 364 7897
* 1 7737
+ 7899 364
* 7900 428
+ 7901 17
= 7898 7902
s 6929
* 4928 512
+ 7905 5
* 7904 7906
+ 512 7907
* 1 7906
+ 7909 512
* 7910 4929
+ 7911 5
= 7908 7912
all 7913
s 6948
* 1092 17
+ 7916 5
* 7915 7917
+ 17 7918
* 1 7917
+ 7920 17
* 7921 1093
+ 7922 5
= 7919 7923
all 7924
all 7925
spec 455 302 1250
spec 7926 127 7927
spec 7914 5 7928
spec 7903 1 7929
mp 7894 7895 7930
intro 7931
mp 7743 7889 7932
intro 7933
mp 7746 1250 7934
= 6991 7751
imp 7936 89
all 7937
imp 7938 89
= 690 6414
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 6413 7944
imp 7945 89
* 5132 1
= 7947 5
imp 7948 89
all 7949
imp 7950 89
+ 690 5
= 7952 6414
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 6413 7957
imp 7958 89
imp 7951 7959
imp 7946 7960
+ 7905 112
* 7685 7962
* 5214 1
= 7964 5
imp 7965 89
all 7966
imp 7967 89
+ 787 5
= 7969 5454
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 5453 7974
imp 7975 89
imp 7968 7976
imp 5461 7977
all 7978
= 169 6058
imp 7980 89
all 7981
imp 7982 89
+ 6063 17
= 794 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7983 7989
imp 7990 89
* 6058 1
= 7992 5
imp 7993 89
all 7994
imp 7995 89
+ 794 5
= 7997 7984
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7983 8002
imp 8003 89
imp 7996 8004
imp 7991 8005
all 8006
all 8007
= 770 462
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 460 8013
imp 8014 89
+ 770 5
= 8016 462
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 460 8021
imp 8022 89
imp 474 8023
imp 8015 8024
all 8025
all 8026
all 8027
spec 488 512 1250
spec 8028 364 8029
spec 8008 5 8030
spec 7979 1 8031
spec 7961 7963 8032
mp 528 8033 1250
= 6991 7748
imp 8035 89
all 8036
imp 8037 89
* 853 127
s 8039
= 7947 8040
imp 8041 89
all 8042
imp 8043 89
* 8040 5
= 7947 8045
imp 8046 89
all 8047
imp 8048 89
imp 8044 8049
= 7964 17
imp 8051 89
all 8052
imp 8053 89
= 7964 69
imp 8055 89
all 8056
imp 8057 89
imp 8054 8058
all 8059
spec 249 7682 1250
spec 8060 7685 8061
spec 8050 7962 8062
= 7 512
imp 8064 89
all 8065
imp 8066 89
* 6 519
s 8068
* 8069 1
= 8070 8040
imp 8071 89
all 8072
imp 8073 89
imp 8067 8074
spec 8075 5 1250
mp 511 8076 1250
mp 8038 8063 8077
mp 7939 8034 8078
intro 8079
intro 8080
gen 8081
gen 8082
mp 7763 7935 8083
intro 8084
mp 7766 7772 8085
intro 8086
mp 7734 1250 8087
intro 8088
gen 8089
mp 7693 7716 8090
intro 8091
dne 8092
intro 8093
intro 8094
intro 8095
gen 8096
gen 8097
gen 8098
gen 8099
mp 552 7680 8100
intro 8101
mp 460 1250 1250
intro 8103
intro 8104
mp 468 1250 8105
intro 8106
dne 8107
mp 460 1250 8108
mp 466 1250 1250
intro 8110
intro 8111
mp 468 1250 8112
intro 8113
dne 8114
+ 512 17
= 8116 7717
imp 8117 89
all 8118
imp 8119 89
= 6929 17
imp 8121 89
all 8122
+ 519 112
+ 1098 127
= 8124 8125
imp 8126 89
all 8127
imp 8128 89
* 8 4929
+ 8130 112
= 8116 8131
spec 8127 8 1250
* 18 1093
+ 8134 127
= 4817 8135
* 5 4929
+ 8137 112
= 1 519
refl 512
law 8140
subst 8139 512 8138 1250 8141
* 17 1093
+ 8143 127
+ 8144 1
= 8145 8135
= 1 112
* 1093 5
= 1 8148
refl 6929
law 8150
subst 8149 6929 17 1250 8151
refl 17
law 8153
subst 8147 17 6929 8152 8154
+ 8144 8148
= 8156 1
* 127 364
* 1 8158
* 5 8158
* 5 364
+ 8161 112
+ 8160 8162
+ 5 8163
+ 2952 8164
+ 8159 8165
+ 1 8166
= 1 8135
= 8135 1
+ 8160 8161
+ 5 8170
+ 2952 8171
+ 8159 8172
+ 1 8173
+ 8174 112
* 364 512
* 5 8176
* 5 512
* 17 8176
* 17 512
+ 8179 8180
+ 17 8181
+ 8178 8182
+ 8177 8183
+ 5 8184
+ 8185 127
= 8186 1
+ 8173 112
+ 1 8188
+ 8184 127
+ 5 8190
= 8191 8
= 8190 1
+ 8172 112
+ 8159 8194
+ 8183 127
+ 8177 8196
+ 8177 1
= 8197 8198
= 8196 1
+ 8171 112
+ 2952 8201
+ 8182 127
+ 8178 8203
+ 8178 1
= 8204 8205
= 8203 1
+ 8170 112
+ 5 8208
+ 8181 127
+ 17 8210
= 8211 25
+ 8181 1
+ 8180 1
+ 8179 8214
= 8213 8215
* 512 519
* 112 8217
+ 8218 5
+ 8219 1
+ 8218 8
= 8220 8221
all 8222
spec 23 8160 1250
spec 8223 8161 8224
spec 8216 112 8225
refl 8209
law 8227
subst 8212 8208 8163 8226 8228
+ 8182 1
+ 17 8213
= 8230 8231
+ 112 8
= 159 8233
all 8234
spec 23 5 1250
spec 8235 8170 8236
spec 8232 112 8237
subst 8207 8209 8164 8229 8238
refl 8202
law 8240
subst 8206 8201 8164 8239 8241
+ 8183 1
+ 8178 8230
= 8243 8244
* 17 519
+ 8246 5
+ 8247 1
+ 8246 8
= 8248 8249
all 8250
spec 23 2952 1250
spec 8251 8171 8252
spec 8245 112 8253
subst 8200 8202 8165 8242 8254
refl 8195
law 8256
subst 8199 8194 8165 8255 8257
+ 8184 1
+ 8177 8243
= 8259 8260
* 17 8217
+ 8262 5
+ 8263 1
+ 8262 8
= 8264 8265
all 8266
spec 23 8159 1250
spec 8267 8172 8268
spec 8261 112 8269
subst 8193 8195 8166 8258 8270
refl 8189
law 8272
subst 8192 8188 8166 8271 8273
+ 8185 1
+ 5 8259
= 8275 8276
spec 22 8173 4706
spec 8277 112 8278
subst 8187 8189 8167 8274 8279
= 8135 7088
= 8134 1
+ 8158 364
+ 51 8283
* 13 8284
+ 5 17
+ 8176 512
+ 51 8287
* 8286 8288
= 8289 1
+ 8159 2952
+ 1 8291
+ 8292 8171
+ 8177 8178
+ 5 8294
+ 8295 8182
= 8296 1
+ 8291 8171
+ 1 8298
+ 8294 8182
+ 5 8300
= 8301 8
+ 8294 1
+ 8177 8205
= 8303 8304
spec 8267 2952 8268
spec 8305 8171 8306
refl 8299
law 8308
subst 8302 8298 8173 8307 8309
+ 8295 1
+ 5 8303
= 8311 8312
spec 22 8291 4706
spec 8313 8171 8314
subst 8297 8299 8174 8310 8315
* 1 8284
* 5 8284
+ 8317 8318
* 5 8288
* 17 8288
+ 8320 8321
= 8322 1
+ 8292 8318
+ 8295 8321
= 8325 8311
= 8321 1
* 5 51
* 5 8283
+ 8328 8329
* 17 51
* 17 8287
+ 8331 8332
= 8333 1
+ 5 8329
+ 17 8332
= 8336 25
+ 8176 1
* 17 8338
+ 8179 70
= 8339 8340
* 112 8
+ 148 238
= 8342 8343
all 8344
spec 74 5 1250
spec 8345 8158 8346
spec 8341 364 8347
refl 8335
law 8349
subst 8337 8329 8170 8348 8350
+ 1 8332
= 8333 8352
spec 53 5 1250
refl 8330
law 8355
subst 8353 8328 5 8354 8356
subst 8334 8335 8171 8351 8357
* 17 216
+ 8331 70
= 8359 8360
spec 8345 51 8346
spec 8361 8283 8362
subst 8327 8330 8171 8358 8363
refl 8324
law 8365
subst 8326 8318 8171 8364 8366
+ 1 8321
= 8322 8368
= 8320 1
* 1 8283
+ 52 8371
* 5 8287
+ 8328 8373
= 8374 1
+ 1 8371
+ 5 8373
= 8377 8
* 5 8338
+ 8177 59
= 8379 8380
spec 74 1 1250
spec 73 8158 8382
spec 8381 364 8383
refl 8376
law 8385
subst 8378 8371 8291 8384 8386
+ 1 8373
= 8374 8388
spec 53 1 1250
refl 8372
law 8391
subst 8389 52 1 8390 8392
subst 8375 8376 8292 8387 8393
* 5 216
+ 8328 59
= 8395 8396
spec 73 51 8382
spec 8397 8283 8398
subst 8370 8372 8292 8394 8399
refl 8319
law 8401
subst 8369 8317 8292 8400 8402
subst 8323 8324 8293 8367 8403
* 8286 1
+ 59 70
= 8405 8406
spec 80 1 1250
spec 79 5 8408
spec 8407 8284 8409
subst 8290 8319 8293 8404 8410
subst 8290 8293 8174 8316 8411
* 13 4929
* 8286 1093
= 8414 8405
= 1093 1
+ 8283 51
+ 8287 51
= 8418 1
+ 51 364
+ 8158 8420
+ 8176 216
+ 51 8338
= 8422 8423
+ 8217 8
+ 8217 1
+ 5 8426
= 8425 8427
all 8428
spec 34 8158 1250
spec 8429 51 8430
spec 8424 364 8431
+ 364 51
+ 8158 8433
+ 512 51
+ 8176 8435
= 8436 8338
+ 1 512
= 2967 8438
spec 15 364 1250
spec 8439 51 8440
refl 8434
law 8442
subst 8437 8433 8420 8441 8443
+ 8287 1
+ 8176 2967
= 8445 8446
+ 8217 5
+ 8448 1
= 8449 8425
all 8450
spec 23 8158 1250
spec 8451 364 8452
spec 8447 51 8453
subst 8419 8434 8421 8444 8454
subst 8419 8421 8284 8432 8455
s 8283
= 1 8418
+ 8283 0
s 8459
+ 8287 0
s 8461
= 8462 193
add0 8283
law 8464
refl 8460
law 8466
subst 8463 8459 8283 8465 8467
addS 8283 0
law 8469
subst 8419 8460 8457 8468 8470
refl 8417
law 8472
subst 8458 8417 8457 8471 8473
= 1093 193
= 1092 1
+ 51 127
* 8477 364
* 8420 512
= 8479 1
+ 364 8158
spec 8439 8158 8440
+ 4983 8158
+ 1047 8176
+ 1 8176
= 8484 8485
spec 56 364 1250
refl 8483
law 8488
subst 8486 4983 364 8487 8489
* 8420 1
* 364 1
+ 55 8492
= 8491 8493
+ 51 5
* 8495 1
+ 55 59
= 8496 8497
all 8498
spec 80 51 1250
spec 8499 127 8500
spec 8494 364 8501
subst 8480 8483 8481 8490 8502
subst 8480 8481 8283 8482 8503
= 1092 2959
= 563 1
+ 127 51
= 5486 7092
spec 15 127 1250
spec 8508 51 8509
= 1 8433
= 8433 1
+ 127 0
s 8513
+ 364 0
s 8515
= 8516 193
add0 127
law 8518
refl 8514
law 8520
subst 8517 8513 127 8519 8521
addS 127 0
law 8523
subst 8512 8514 561 8522 8524
refl 8507
law 8526
subst 8511 8507 561 8525 8527
subst 8506 8507 8477 8510 8528
refl 4928
law 8530
subst 8505 561 8477 8529 8531
subst 8476 8478 8283 8504 8532
refl 4929
law 8534
subst 8475 4928 8283 8533 8535
subst 8416 8457 8417 8474 8536
subst 8416 8417 8284 8456 8537
refl 8413
law 8539
subst 8415 4929 8284 8538 8540
= 8134 1098
spec 7662 1 7663
refl 8130
law 8544
subst 8542 8 13 8543 8545
subst 8282 8413 8285 8541 8546
subst 8282 8285 8174 8412 8547
refl 8131
law 8549
subst 8281 8130 8174 8548 8550
subst 8169 8175 8167 8280 8551
subst 8168 8131 8167 8552 8550
+ 8164 8292
+ 8180 127
+ 8179 8555
+ 17 8556
+ 8557 8295
= 8558 1
+ 2952 8163
+ 8159 8560
+ 1 8561
+ 5 8562
+ 8178 8556
+ 8177 8564
+ 5 8565
+ 17 8566
= 8567 1
+ 5 8561
+ 1 8569
+ 17 8565
+ 5 8571
= 8572 8
= 8571 1
+ 5 8560
+ 8159 8575
+ 17 8564
+ 8177 8577
= 8578 8198
+ 17 8205
+ 8178 25
= 8580 8581
+ 5 113
= 8233 8583
all 8584
spec 34 5 1250
spec 8585 2952 8586
spec 8582 8163 8587
refl 8576
law 8589
subst 8579 8575 8165 8588 8590
+ 17 8198
+ 8177 25
= 8592 8593
spec 8585 8159 8586
spec 8594 8560 8595
subst 8574 8576 8166 8591 8596
refl 8570
law 8598
subst 8573 8569 8166 8597 8599
spec 8585 1 8586
spec 32 8561 8601
subst 8568 8570 8167 8600 8602
+ 8163 8292
+ 5 8604
+ 8556 8295
+ 17 8606
= 8607 25
= 8606 1
+ 2952 8162
+ 8159 8610
+ 1 8611
+ 8160 8612
+ 8178 8555
+ 8177 8614
+ 5 8615
+ 8179 8616
= 8617 1
+ 8160 8611
+ 1 8619
+ 8179 8615
+ 5 8621
= 8622 8
= 8621 1
+ 8160 8610
+ 8159 8625
+ 8179 8614
+ 8177 8627
= 8628 8198
+ 8179 8205
+ 8179 1
+ 8178 8631
= 8630 8632
+ 8218 1
+ 5 8634
= 8221 8635
all 8636
spec 34 8160 1250
spec 8637 2952 8638
spec 8633 8162 8639
refl 8626
law 8641
subst 8629 8625 8560 8640 8642
+ 8179 8198
+ 8177 8631
= 8644 8645
spec 8637 8159 8638
spec 8646 8610 8647
subst 8624 8626 8561 8643 8648
refl 8620
law 8650
subst 8623 8619 8561 8649 8651
+ 8179 8
+ 5 8631
= 8653 8654
spec 8637 1 8638
spec 8655 8611 8656
subst 8618 8620 8562 8652 8657
+ 8162 8292
+ 8160 8659
+ 8555 8295
+ 8179 8661
= 8662 8631
= 8661 1
+ 2952 112
+ 8159 8665
+ 1 8666
+ 8161 8667
+ 8178 127
+ 8177 8669
+ 5 8670
+ 8180 8671
= 8672 1
+ 8161 8666
+ 1 8674
+ 8180 8670
+ 5 8676
= 8677 8
= 8676 1
+ 8161 8665
+ 8159 8680
+ 8180 8669
+ 8177 8682
= 8683 8198
+ 8180 8205
+ 8178 8214
= 8685 8686
* 112 519
+ 8688 8
+ 8688 1
+ 5 8690
= 8689 8691
all 8692
spec 34 8161 1250
spec 8693 2952 8694
spec 8687 112 8695
refl 8681
law 8697
subst 8684 8680 8610 8696 8698
+ 8180 8198
+ 8177 8214
= 8700 8701
spec 8693 8159 8694
spec 8702 8665 8703
subst 8679 8681 8611 8699 8704
refl 8675
law 8706
subst 8678 8674 8611 8705 8707
+ 8180 8
+ 5 8214
= 8709 8710
spec 8693 1 8694
spec 8711 8666 8712
subst 8673 8675 8612 8708 8713
+ 112 8292
+ 8161 8715
+ 127 8295
+ 8180 8717
= 8718 8214
= 8717 1
+ 112 8291
+ 1 8721
+ 127 8294
+ 5 8723
= 8724 8
= 8723 1
+ 112 2952
+ 8159 8727
+ 127 8178
+ 8177 8729
= 8730 8198
= 128 7088
spec 15 112 1250
spec 8732 2952 8733
refl 8728
law 8735
subst 8731 8727 8665 8734 8736
+ 127 8198
+ 8177 128
= 8738 8739
+ 364 8
+ 5 5486
= 8741 8742
all 8743
spec 34 112 1250
spec 8744 8159 8745
spec 8740 2952 8746
subst 8726 8728 8666 8737 8747
refl 8722
law 8749
subst 8725 8721 8666 8748 8750
+ 127 8
+ 5 128
= 8752 8753
spec 8744 1 8745
spec 8754 8291 8755
subst 8720 8722 8667 8751 8756
refl 8716
law 8758
subst 8719 8715 8667 8757 8759
+ 8555 1
+ 8180 128
= 8761 8762
+ 8688 5
+ 8764 1
= 8765 8689
all 8766
spec 23 8161 1250
spec 8767 112 8768
spec 8763 8292 8769
subst 8664 8716 8668 8760 8770
subst 8664 8668 8612 8714 8771
refl 8660
law 8773
subst 8663 8659 8612 8772 8774
+ 8556 1
+ 8179 8761
= 8776 8777
spec 8223 8162 8224
spec 8778 8292 8779
subst 8609 8660 8613 8775 8780
subst 8609 8613 8562 8658 8781
refl 8605
law 8783
subst 8608 8604 8562 8782 8784
+ 8557 1
+ 17 8776
= 8786 8787
spec 8235 8163 8236
spec 8788 8292 8789
subst 8559 8605 8563 8785 8790
subst 8559 8563 8167 8603 8791
+ 8164 6929
+ 8557 8148
= 8794 8786
= 8148 1
* 8284 1
* 8288 5
= 8798 1
* 8283 1
+ 55 8800
* 51 5
* 8287 5
+ 8802 8803
= 8804 1
+ 1 8800
+ 5 8803
= 8807 8
= 8803 1
* 8158 1
+ 8810 8492
* 8176 5
* 512 5
+ 8812 8813
= 8814 1
+ 8159 8492
+ 8177 8813
= 8817 8198
= 5446 2959
spec 66 364 1250
spec 8819 1 8820
refl 8816
law 8822
subst 8818 8492 2952 8821 8823
+ 1 8813
= 8814 8825
= 8812 1
* 127 2952
* 364 8178
= 8829 1
* 2934 364
* 8161 1
* 5 8492
= 8832 8833
spec 86 1 1250
spec 85 127 8835
spec 8834 364 8836
* 127 1
* 8838 364
* 5307 512
= 8840 2959
= 8492 2952
spec 66 127 1250
spec 8842 1 8843
refl 8839
law 8845
subst 8841 8838 2934 8844 8846
= 1 8840
* 5307 1
* 364 59
= 8849 8850
* 8813 1
* 512 59
= 8852 8853
all 8854
spec 86 127 1250
spec 8855 1 8856
spec 8851 364 8857
subst 8848 8839 8828 8858 8846
subst 8830 8839 8831 8847 8859
subst 8830 8831 8159 8837 8860
* 127 8492
* 364 8813
= 8863 8492
refl 8862
law 8865
subst 8864 8492 2952 8821 8866
* 8176 1
* 364 5446
= 8868 8869
spec 8855 364 8856
spec 8870 1 8871
subst 8827 8862 8828 8867 8872
subst 8827 8828 8159 8861 8873
refl 8811
law 8875
subst 8826 8810 8159 8874 8876
subst 8815 8816 8291 8824 8877
* 8287 1
+ 8868 5446
= 8879 8880
* 8448 1
* 8217 1
+ 8883 59
= 8882 8884
all 8885
spec 80 8158 1250
spec 8886 364 8887
spec 8881 1 8888
subst 8809 8811 8291 8878 8889
refl 8806
law 8891
subst 8808 8800 8291 8890 8892
+ 1 8803
= 8804 8894
spec 56 1 1250
refl 8801
law 8897
subst 8895 55 1 8896 8898
subst 8805 8806 8292 8893 8899
* 8288 1
+ 55 8879
= 8901 8902
spec 8499 8283 8500
spec 8903 1 8904
subst 8799 8801 8292 8900 8905
= 8148 64
subst 8907 4929 8284 8538 8151
subst 8796 8797 8292 8906 8908
refl 8793
law 8910
subst 8795 6929 8292 8909 8911
+ 1 8148
= 8156 8913
= 8144 1
= 8144 7088
= 8143 1
= 8143 70
refl 8137
law 8919
subst 8918 4929 8284 8538 8920
subst 8917 8318 8171 8364 8921
refl 8138
law 8923
subst 8916 8137 8171 8922 8924
subst 8915 8201 8164 8239 8925
+ 8138 6929
refl 8927
law 8928
subst 8914 8138 8164 8926 8929
subst 8157 8793 8554 8912 8930
subst 8157 8554 8167 8792 8931
subst 8157 8167 8131 8553 8932
subst 8146 6929 17 8155 8933
subst 8136 8138 512 8142 8934
mp 8132 8133 8935
intro 8936
mp 8129 1250 8937
intro 8938
gen 8939
mp 8123 1250 8940
intro 8941
dne 8942
mp 8120 1250 8943
intro 8944
gen 8945
mp 465 8115 8946
intro 8947
dne 8948
mp 479 8109 8949
intro 8950
intro 8951
intro 8952
gen 8953
gen 8954
gen 8955
gen 8956
gen 8957
mp 489 8102 8958
intro 8959
* 127 112
+ 8961 17
* 666 8962
+ 112 8963
= 8964 1
* 5 112
* 1 8966
* 17 112
* 1 8968
* 112 112
* 17 8970
* 1 8971
+ 17 8968
+ 5 8973
+ 8972 8974
+ 8969 8975
+ 8967 8976
+ 64 8977
* 5 8962
+ 8979 112
* 8980 561
+ 8981 17
= 1 8982
= 8982 1
+ 8972 8973
+ 8969 8985
+ 8967 8986
+ 64 8987
+ 8988 5
* 5 17
* 17 127
* 5 8991
* 112 127
* 5 8993
* 127 127
* 112 8995
* 5 8996
+ 112 8993
+ 8997 8998
+ 8994 8999
+ 8992 9000
+ 8990 9001
+ 9002 17
= 9003 1
+ 8987 5
+ 64 9005
+ 9001 17
+ 8990 9007
+ 8990 1
= 9008 9009
= 9007 1
+ 8986 5
+ 8967 9012
+ 9000 17
+ 8992 9014
+ 8992 1
= 9015 9016
= 9014 1
+ 8985 5
+ 8969 9019
+ 8999 17
+ 8994 9021
+ 8994 1
= 9022 9023
= 9021 1
+ 8973 5
+ 8972 9026
+ 8998 17
+ 8997 9028
+ 8997 1
= 9029 9030
= 9028 1
+ 5 8968
+ 17 9033
+ 112 25
+ 17 113
= 9035 9036
all 8754
spec 34 17 1250
spec 9038 5 9039
spec 9037 8968 9040
+ 8968 5
+ 17 9042
+ 8993 17
+ 112 9044
= 9045 113
+ 8993 1
+ 1 8993
= 9047 9048
spec 15 8968 1250
spec 9049 5 9050
refl 9043
law 9052
subst 9046 9042 9033 9051 9053
+ 8998 1
+ 112 9047
= 9055 9056
+ 5740 1
= 9058 8752
all 9059
spec 23 17 1250
spec 9060 8968 9061
spec 9057 5 9062
subst 9032 9043 9034 9054 9063
subst 9032 9034 8974 9041 9064
refl 9027
law 9066
subst 9031 9026 8974 9065 9067
+ 8999 1
+ 8997 9055
= 9069 9070
* 364 364
* 127 9072
* 17 9073
+ 9074 5
+ 9075 1
+ 9074 8
= 9076 9077
all 9078
spec 23 8972 1250
spec 9079 8973 9080
spec 9071 5 9081
subst 9025 9027 8975 9068 9082
refl 9020
law 9084
subst 9024 9019 8975 9083 9085
+ 9000 1
+ 8994 9069
= 9087 9088
* 17 8158
+ 9090 5
+ 9091 1
+ 9090 8
= 9092 9093
all 9094
spec 23 8969 1250
spec 9095 8985 9096
spec 9089 5 9097
subst 9018 9020 8976 9086 9098
refl 9013
law 9100
subst 9017 9012 8976 9099 9101
+ 9001 1
+ 8992 9087
= 9103 9104
* 112 364
* 17 9106
+ 9107 5
+ 9108 1
+ 9107 8
= 9109 9110
all 9111
spec 23 8967 1250
spec 9112 8986 9113
spec 9105 5 9114
subst 9011 9013 8977 9102 9115
refl 9006
law 9117
subst 9010 9005 8977 9116 9118
+ 9002 1
+ 8990 9103
= 9120 9121
+ 9042 1
+ 8968 8
= 9123 9124
all 9125
spec 23 64 1250
spec 9126 8987 9127
spec 9122 5 9128
subst 9004 9006 8978 9119 9129
= 8982 42
= 8981 1
+ 8969 17
+ 64 9133
+ 51 112
* 9134 9135
+ 8994 112
+ 8990 9137
* 9138 8477
= 9139 1
+ 64 8967
+ 9141 8986
+ 8990 8992
+ 9143 1
+ 8990 9016
= 9144 9145
spec 9126 8967 9127
spec 9146 8986 9147
* 64 9135
* 9133 9135
+ 9149 9150
* 8990 8477
* 9137 8477
+ 9152 9153
= 9154 1
+ 9141 9150
+ 9143 9153
= 9157 9144
= 9153 1
+ 8969 8972
+ 9160 8973
+ 8994 8997
+ 9162 1
+ 8994 9030
= 9163 9164
spec 9095 8972 9096
spec 9165 8973 9166
* 8969 9135
* 17 9135
+ 9168 9169
* 8994 8477
* 112 8477
+ 9171 9172
= 9173 1
+ 9160 9169
+ 9162 9172
= 9176 9163
= 9172 1
+ 8331 8968
* 112 51
+ 9180 8993
= 9181 9048
spec 53 17 1250
refl 9179
law 9184
subst 9182 8331 17 9183 9185
* 112 216
+ 9180 238
= 9187 9188
* 127 8
* 127 5
+ 9191 8838
= 9190 9192
all 9193
spec 74 17 1250
spec 9194 51 9195
spec 9189 112 9196
subst 9178 9179 8973 9186 9197
refl 9175
law 9199
subst 9177 9169 8973 9198 9200
+ 1 9172
= 9173 9202
= 9171 1
* 8969 51
* 8969 112
+ 9205 9206
* 8994 51
* 8994 127
+ 9208 9209
= 9210 1
+ 8969 9206
+ 8994 9209
= 9213 9023
= 9209 1
* 8968 112
* 1 9216
* 8993 127
* 5 9218
= 9219 59
* 8993 1
* 112 8838
= 9221 9222
* 9191 1
* 127 59
= 9224 9225
all 9226
spec 86 17 1250
spec 9227 112 9228
spec 9223 112 9229
refl 9217
law 9231
subst 9220 9216 8971 9230 9232
* 8994 1
* 5 9221
= 9234 9235
spec 85 8968 8835
spec 9236 112 9237
subst 9215 9217 8972 9233 9238
refl 9212
law 9240
subst 9214 9206 8972 9239 9241
+ 1 9209
= 9210 9243
spec 53 8969 1250
refl 9207
law 9246
subst 9244 9205 8969 9245 9247
subst 9211 9212 9160 9242 9248
* 8994 216
+ 9208 9234
= 9250 9251
* 9090 8
* 9090 5
* 9090 1
+ 9254 9255
= 9253 9256
all 9257
spec 74 8969 1250
spec 9258 51 9259
spec 9252 112 9260
subst 9204 9207 9160 9249 9261
refl 9170
law 9263
subst 9203 9168 9160 9262 9264
subst 9174 9175 9161 9201 9265
* 9137 1
+ 9234 238
= 9267 9268
* 9091 1
+ 9255 59
= 9270 9271
all 9272
spec 80 8969 1250
spec 9273 17 9274
spec 9269 9135 9275
subst 9159 9170 9161 9266 9276
subst 9159 9161 8986 9167 9277
refl 9156
law 9279
subst 9158 9150 8986 9278 9280
+ 1 9153
= 9154 9282
= 9152 1
* 64 51
* 64 112
+ 9285 9286
* 8990 51
* 8990 127
+ 9288 9289
= 9290 1
+ 64 9286
+ 8990 9289
= 9293 9009
* 8990 1
* 5 70
= 9295 9296
spec 85 5 8835
spec 9297 112 9298
refl 9292
law 9300
subst 9294 9286 8967 9299 9301
+ 1 9289
= 9290 9303
spec 53 64 1250
refl 9287
law 9306
subst 9304 9285 64 9305 9307
subst 9291 9292 9141 9302 9308
* 8990 216
+ 9288 9295
= 9310 9311
* 8968 8
* 8968 5
* 8968 1
+ 9314 9315
= 9313 9316
all 9317
spec 74 64 1250
spec 9318 51 9319
spec 9312 112 9320
subst 9284 9287 9141 9309 9321
refl 9151
law 9323
subst 9283 9149 9141 9322 9324
subst 9155 9156 9142 9281 9325
* 9138 1
+ 9295 9267
= 9327 9328
* 9042 1
+ 9315 59
= 9330 9331
all 9332
spec 80 64 1250
spec 9333 9133 9334
spec 9329 9135 9335
subst 9140 9151 9142 9326 9336
subst 9140 9142 8988 9148 9337
* 9134 283
* 9138 561
= 9340 9327
= 561 1
+ 112 51
spec 8732 51 8733
= 1 8507
= 8507 1
+ 112 0
s 9347
= 8514 193
add0 112
law 9350
refl 9348
law 9352
subst 9349 9347 112 9351 9353
addS 112 0
law 9355
subst 9346 9348 283 9354 9356
refl 9343
law 9358
subst 9345 9343 283 9357 9359
subst 9342 9343 9135 9344 9360
refl 9339
law 9362
subst 9341 283 9135 9361 9363
* 1 561
= 8981 9365
= 8980 1
+ 64 8969
+ 9368 17
+ 8990 8994
+ 9370 1
+ 8990 9023
= 9371 9372
spec 9126 8969 9127
spec 9373 17 9374
= 8980 4817
= 8979 1
* 1 9033
* 5 25
+ 8990 59
= 9379 9380
spec 73 5 8382
spec 9381 8968 9382
= 8979 59
= 8962 1
= 8962 42
= 8838 2934
spec 66 112 1250
spec 9387 17 9388
refl 445
law 9390
subst 9386 348 8968 9389 9391
subst 9385 9042 9033 9051 9392
refl 448
law 9394
subst 9384 445 9033 9393 9395
subst 9377 9378 9368 9383 9396
refl 449
law 9398
subst 9376 448 9368 9397 9399
subst 9367 9369 9134 9375 9400
refl 450
law 9402
subst 9366 449 9134 9401 9403
subst 9132 9339 9136 9364 9404
subst 9132 9136 8988 9338 9405
refl 451
law 9407
subst 9131 450 8988 9406 9408
subst 8984 8989 8978 9130 9409
subst 8983 451 8978 9410 9408
+ 8972 9033
+ 8969 9412
+ 8967 9413
+ 64 9414
+ 17 9415
+ 17 8993
+ 8997 9417
+ 8994 9418
+ 8992 9419
+ 8990 9420
+ 112 9421
= 9422 1
+ 17 9414
+ 64 9424
+ 112 9420
+ 8990 9426
= 9427 9009
= 9426 1
+ 17 9413
+ 8967 9430
+ 112 9419
+ 8992 9432
= 9433 9016
= 9432 1
+ 17 9412
+ 8969 9436
+ 112 9418
+ 8994 9438
= 9439 9023
= 9438 1
+ 8972 9034
+ 112 9417
+ 8997 9443
= 9444 9030
refl 9442
law 9446
subst 9445 9034 8974 9041 9447
+ 112 9030
+ 8997 113
= 9449 9450
spec 9038 8972 9039
spec 9451 9033 9452
subst 9441 9442 8975 9448 9453
refl 9437
law 9455
subst 9440 9436 8975 9454 9456
+ 112 9023
+ 8994 113
= 9458 9459
spec 9038 8969 9039
spec 9460 9412 9461
subst 9435 9437 8976 9457 9462
refl 9431
law 9464
subst 9434 9430 8976 9463 9465
+ 112 9016
+ 8992 113
= 9467 9468
spec 9038 8967 9039
spec 9469 9413 9470
subst 9429 9431 8977 9466 9471
refl 9425
law 9473
subst 9428 9424 8977 9472 9474
+ 112 9009
+ 8990 113
= 9476 9477
spec 9038 64 9039
spec 9478 9414 9479
subst 9423 9425 8978 9475 9480
= 8964 113
= 8963 1
+ 1 995
+ 51 9484
* 9485 9033
* 5 127
+ 5 9487
+ 51 9488
* 9489 9417
= 9490 1
+ 8967 9160
+ 64 9492
+ 9033 9493
+ 8992 9162
+ 8990 9495
+ 9417 9496
= 9497 1
+ 8972 8968
+ 8969 9499
+ 8967 9500
+ 64 9501
+ 5 9502
+ 8997 8993
+ 8994 9504
+ 8992 9505
+ 8990 9506
+ 17 9507
= 9508 1
+ 5 9501
+ 64 9510
+ 17 9506
+ 8990 9512
= 9513 9009
= 9512 1
+ 5 9500
+ 8967 9516
+ 17 9505
+ 8992 9518
= 9519 9016
= 9518 1
+ 5 9499
+ 8969 9522
+ 17 9504
+ 8994 9524
= 9525 9023
+ 17 9030
+ 8997 25
= 9527 9528
spec 8585 8972 8586
spec 9529 8968 9530
refl 9523
law 9532
subst 9526 9522 9412 9531 9533
+ 17 9023
+ 8994 25
= 9535 9536
spec 8585 8969 8586
spec 9537 9499 9538
subst 9521 9523 9413 9534 9539
refl 9517
law 9541
subst 9520 9516 9413 9540 9542
+ 17 9016
+ 8992 25
= 9544 9545
spec 8585 8967 8586
spec 9546 9500 9547
subst 9515 9517 9414 9543 9548
refl 9511
law 9550
subst 9514 9510 9414 9549 9551
+ 17 9009
+ 8990 25
= 9553 9554
spec 8585 64 8586
spec 9555 9501 9556
subst 9509 9511 9415 9552 9557
+ 8968 9493
+ 5 9559
+ 8993 9496
+ 17 9561
= 9562 25
= 9561 1
+ 8968 9492
+ 64 9565
+ 8993 9495
+ 8990 9567
= 9568 9009
= 9567 1
+ 8968 9160
+ 8967 9571
+ 8993 9162
+ 8992 9573
= 9574 9016
= 9573 1
+ 8968 8972
+ 8969 9577
+ 8993 8997
+ 8994 9579
= 9580 9023
spec 9049 8972 9050
refl 9578
law 9583
subst 9581 9577 9499 9582 9584
+ 8993 9023
+ 8994 9047
= 9586 9587
+ 8158 8
+ 8158 1
+ 5 9590
= 9589 9591
all 9592
spec 34 8968 1250
spec 9593 8969 9594
spec 9588 8972 9595
subst 9576 9578 9500 9585 9596
refl 9572
law 9598
subst 9575 9571 9500 9597 9599
+ 8993 9016
+ 8992 9047
= 9601 9602
spec 9593 8967 9594
spec 9603 9160 9604
subst 9570 9572 9501 9600 9605
refl 9566
law 9607
subst 9569 9565 9501 9606 9608
+ 8993 9009
+ 8990 9047
= 9610 9611
spec 9593 64 9594
spec 9612 9492 9613
subst 9564 9566 9502 9609 9614
refl 9560
law 9616
subst 9563 9559 9502 9615 9617
+ 9417 1
+ 17 9047
= 9619 9620
spec 8235 8968 8236
spec 9621 9493 9622
subst 9498 9560 9503 9618 9623
subst 9498 9503 9415 9558 9624
* 51 9033
* 9484 9033
+ 9626 9627
* 51 9417
* 9488 9417
+ 9629 9630
= 9631 1
+ 9033 9627
+ 9417 9630
= 9634 9619
= 9630 1
+ 8967 8972
+ 9368 9637
+ 8992 8997
+ 9370 9639
= 9640 1
+ 8969 9637
+ 64 9642
+ 8994 9639
+ 8990 9644
= 9645 9009
+ 8994 9016
+ 8992 9023
= 9647 9648
+ 9090 1
+ 5 9650
= 9093 9651
all 9652
spec 34 8969 1250
spec 9653 8967 9654
spec 9649 8972 9655
refl 9643
law 9657
subst 9646 9642 9492 9656 9658
spec 9373 9637 9374
subst 9641 9643 9493 9659 9660
* 995 9033
+ 9378 9662
* 5 9417
* 9487 9417
+ 9664 9665
= 9666 1
+ 9368 9662
+ 9370 9665
= 9669 9371
= 9665 1
* 995 5
* 995 8968
+ 9672 9673
* 9487 17
* 9487 8993
+ 9675 9676
= 9677 1
+ 8967 9673
+ 8992 9676
= 9680 9016
= 9676 1
* 112 8968
* 1 9683
* 127 8993
* 5 9685
= 9686 59
= 9685 1
* 348 112
* 8961 127
= 9690 2934
refl 9689
law 9692
subst 9691 348 8968 9389 9693
= 1 9690
* 8961 1
* 127 238
= 9696 9697
all 8851
spec 86 112 1250
spec 9699 17 9700
spec 9698 112 9701
subst 9695 9689 9683 9702 9693
subst 9688 9689 9216 9694 9703
subst 9688 9216 8971 9230 9704
refl 9684
law 9706
subst 9687 9683 8971 9705 9707
* 9487 1
* 5 8838
= 9709 9710
spec 85 112 8835
spec 9711 8968 9712
subst 9682 9684 8972 9708 9713
refl 9679
law 9715
subst 9681 9673 8972 9714 9716
+ 1 9676
= 9677 9718
= 9675 1
* 1 148
* 5 146
= 9722 59
spec 9387 5 9388
refl 9721
law 9725
subst 9723 148 8966 9724 9726
spec 9711 5 9712
subst 9720 9721 8967 9727 9728
refl 9674
law 9730
subst 9719 9672 8967 9729 9731
subst 9678 9679 9637 9717 9732
* 9487 25
+ 9675 9709
= 9734 9735
* 17 364
* 9737 8
* 9737 5
* 9737 1
+ 9739 9740
= 9738 9741
all 9742
spec 74 995 1250
spec 9743 5 9744
spec 9736 8968 9745
subst 9671 9674 9637 9733 9746
refl 9668
law 9748
subst 9670 9662 9637 9747 9749
+ 1 9665
= 9666 9751
refl 9663
law 9753
subst 9752 9378 9368 9383 9754
subst 9667 9668 9638 9750 9755
* 9488 1
+ 59 9709
= 9757 9758
spec 79 995 8408
spec 9759 9033 9760
subst 9636 9663 9638 9756 9761
subst 9636 9638 9493 9661 9762
refl 9633
law 9764
subst 9635 9627 9493 9763 9765
+ 1 9630
= 9631 9767
= 9629 1
* 51 8968
+ 8802 9770
* 51 8993
+ 7861 9772
= 9773 1
+ 5 9770
+ 17 9772
= 9776 25
spec 56 8968 1250
refl 9775
law 9779
subst 9777 9770 8968 9778 9780
+ 1 9772
= 9773 9782
spec 56 5 1250
refl 9771
law 9785
subst 9783 8802 5 9784 9786
subst 9774 9775 9033 9781 9787
* 51 25
+ 7861 55
= 9789 9790
* 51 8
+ 8802 55
= 9792 9793
all 9794
spec 74 51 1250
spec 9795 5 9796
spec 9791 8968 9797
subst 9769 9771 9033 9788 9798
refl 9628
law 9800
subst 9768 9626 9033 9799 9801
subst 9632 9633 9494 9766 9802
* 9489 1
+ 55 9757
= 9804 9805
spec 8499 9484 8500
spec 9806 9033 9807
subst 9491 9628 9494 9803 9808
subst 9491 9494 9415 9625 9809
* 9485 445
* 9489 8962
= 9812 9804
refl 9811
law 9814
subst 9813 445 9033 9393 9815
* 1 8962
= 8963 9817
= 666 1
+ 9484 51
+ 9488 51
= 9821 1
+ 51 995
+ 1 9823
+ 5 216
+ 51 8
= 9825 9826
spec 34 1 1250
spec 33 51 9828
spec 9827 995 9829
+ 995 51
+ 1 9831
+ 9487 51
+ 5 9833
= 9834 8
+ 9487 1
+ 1 9487
= 9836 9837
spec 15 995 1250
spec 9838 51 9839
refl 9832
law 9841
subst 9835 9831 9823 9840 9842
+ 9488 1
+ 5 9836
= 9844 9845
spec 22 995 4706
spec 9846 51 9847
subst 9822 9832 9824 9843 9848
subst 9822 9824 9485 9830 9849
s 9484
= 1 9821
+ 9484 0
s 9853
+ 9488 0
s 9855
= 9856 193
add0 9484
law 9858
refl 9854
law 9860
subst 9857 9853 9484 9859 9861
addS 9484 0
law 9863
subst 9822 9854 9851 9862 9864
refl 9820
law 9866
subst 9852 9820 9851 9865 9867
= 666 193
= 568 1
* 9135 1
* 8477 5
= 9872 1
+ 55 238
+ 8802 9191
= 9875 1
+ 1 238
+ 5 9191
= 9878 8
spec 9387 1 9388
refl 9877
law 9881
subst 9879 238 995 9880 9882
+ 1 9191
= 9875 9884
refl 9874
law 9886
subst 9885 55 1 8896 9887
subst 9876 9877 9484 9883 9888
* 8477 1
+ 55 8838
= 9890 9891
spec 8499 112 8500
spec 9892 1 9893
subst 9873 9874 9484 9889 9894
= 568 64
refl 288
law 9897
subst 9896 283 9135 9361 9898
subst 9870 9871 9484 9895 9899
refl 444
law 9901
subst 9869 288 9484 9900 9902
subst 9819 9851 9820 9868 9903
subst 9819 9820 9485 9850 9904
refl 446
law 9906
subst 9818 444 9485 9905 9907
subst 9483 9811 9486 9816 9908
subst 9483 9486 9415 9810 9909
refl 447
law 9911
subst 9482 446 9415 9910 9912
subst 8965 9416 8978 9481 9913
subst 8965 8978 451 9411 9914
gen 9915
gen 9916
gen 9917
gen 9918
mp 456 8960 9919
intro 9920
imp 423 7689
all 9922
imp 9923 89
all 9924
imp 9925 89
imp 204 9926
all 9927
spec 9927 1 1250
spec 92 1 1250
mp 92 9929 9930
intro 9931
imp 287 7689
all 9933
imp 9934 89
all 9935
imp 9936 89
imp 379 9937
imp 9927 9938
all 9939
= 7 0
imp 9941 89
all 9942
imp 9943 89
imp 9944 434
all 9945
imp 9946 89
all 9947
imp 9948 89
imp 97 9949
ind 9927
* 6 112
s 9952
* 9953 1
* 303 0
s 9955
= 9954 9956
imp 9957 89
all 9958
imp 9959 89
imp 9944 9960
all 9961
spec 9947 0 1250
spec 181 1 1250
imp 97 186
imp 6208 9965
= 665 17
imp 9967 89
all 9968
imp 9969 89
imp 108 6248
imp 9970 9971
all 9972
spec 125 193 1250
spec 9973 0 9974
spec 9966 1 9975
mp 9944 9976 1250
spec 97 1 1250
mp 97 9977 9978
mp 180 9964 9979
intro 9980
dne 9981
intro 9982
gen 9983
mp 9962 9963 9984
intro 9985
intro 9986
mp 9950 9951 9987
spec 6888 5 6889
mp 102 9989 6891
mp 379 9990 1250
mp 204 1250 9991
= 7 561
imp 9993 89
all 9994
imp 9995 89
* 1093 17
s 9997
= 7699 9998
imp 9999 89
all 10000
imp 10001 89
imp 9996 10002
all 10003
imp 10004 89
all 10005
imp 10006 89
* 384 5
= 10008 7904
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
all 10013
= 169 112
imp 10015 89
all 10016
imp 10017 89
* 514 5
= 10019 7915
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 4957 10026
imp 7842 10027
imp 6359 10028
imp 6352 10029
imp 5831 6406
imp 229 10031
all 10032
* 685 5
s 7947
= 10034 10035
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 379 10042
imp 6488 10043
imp 10033 10044
imp 6402 10045
all 10046
= 216 519
imp 10048 89
all 10049
imp 10050 89
= 59 690
imp 10052 89
all 10053
imp 10054 89
imp 363 10055
imp 229 10056
all 10057
* 5149 5
* 5068 1
s 10060
= 10059 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 379 10068
imp 375 10069
imp 10058 10070
imp 10051 10071
all 10072
all 10073
spec 400 112 1250
spec 10074 17 10075
spec 10047 17 10076
spec 10030 5 10077
mp 359 10078 1250
mp 371 10079 1250
mp 4947 10080 4949
mp 10018 10081 1250
= 7 563
imp 10083 89
all 10084
imp 10085 89
* 853 17
s 10087
= 8070 10088
imp 10089 89
all 10090
imp 10091 89
imp 10086 10092
all 10093
imp 10094 89
all 10095
imp 10096 89
= 7 821
imp 10098 89
all 10099
imp 10100 89
* 6666 1
* 1379 17
s 10103
= 10102 10104
imp 10105 89
all 10106
imp 10107 89
imp 10101 10108
all 10109
imp 10110 89
all 10111
imp 10112 89
* 127 10088
+ 10114 17
* 853 10115
s 10116
= 8070 10117
imp 10118 89
all 10119
imp 10120 89
imp 10086 10121
all 10122
* 17 7904
+ 10124 1
spec 10111 10125 1250
* 5149 1
= 10127 5
imp 10128 89
all 10129
imp 10130 89
s 8148
* 7748 10132
* 112 10132
+ 10134 5
* 1093 10135
s 10136
= 1 10117
* 853 1
s 10139
* 127 10140
+ 10141 1
* 853 10142
s 10143
* 8040 10140
= 10144 10145
* 1379 1
s 10147
* 5 10148
+ 10149 1
* 1379 10150
s 10151
* 1379 5
s 10153
* 10154 10148
= 10152 10155
all 10156
spec 411 1093 1250
spec 10157 112 10158
spec 10146 5 10159
refl 10137
law 10161
subst 10138 10137 10133 10160 10162
imp 4517 89
* 8040 10088
= 8070 10165
imp 10166 89
all 10167
imp 10168 89
* 1379 364
s 10170
= 10127 10171
imp 10172 89
all 10173
imp 10174 89
* 10171 5
= 10127 10176
imp 10177 89
all 10178
imp 10179 89
imp 10175 10180
= 7992 17
imp 10182 89
all 10183
imp 10184 89
= 7992 69
imp 10186 89
all 10187
imp 10188 89
imp 10185 10189
all 10190
* 193 512
s 10192
spec 249 10193 1250
spec 10191 7748 10194
spec 10181 10132 10195
= 7 364
imp 10197 89
all 10198
imp 10199 89
= 10102 10171
imp 10201 89
all 10202
imp 10203 89
imp 8067 10204
spec 10205 1 1250
spec 209 127 7636
spec 252 1 1250
spec 251 127 10208
mp 10086 10209 1250
mp 5664 10207 10210
mp 10164 10211 1250
mp 10200 10206 10212
mp 8074 10196 10213
mp 10169 1250 10214
intro 10215
* 1379 112
s 10217
* 10171 10218
= 10102 10219
imp 10220 89
all 10221
imp 10222 89
subst 5442 1 127 1250 5444
* 821 690
s 10225
* 10226 1
= 10227 5
imp 10228 89
all 10229
imp 10230 89
* 10132 7748
= 1 10165
* 8040 1
* 1 8040
= 10234 10235
spec 66 7748 1250
spec 10236 10132 10237
refl 10133
law 10239
subst 10233 10133 10232 10238 10240
* 563 519
s 10242
* 10243 1
= 10244 10088
imp 10245 89
all 10246
imp 10247 89
= 10227 10218
imp 10249 89
all 10250
imp 10251 89
* 10218 5
= 10227 10253
imp 10254 89
all 10255
imp 10256 89
imp 10252 10257
* 1347 787
s 10259
* 10260 1
= 10261 17
imp 10262 89
all 10263
imp 10264 89
= 10261 69
imp 10266 89
all 10267
imp 10268 89
imp 10265 10269
all 10270
* 561 512
s 10272
spec 249 10273 1250
spec 10271 10132 10274
spec 10258 7748 10275
* 10273 17
= 10277 10132
spec 10246 17 1250
mp 10278 10279 1250
intro 10280
mp 10248 10276 10281
subst 10231 10232 10133 10241 10282
subst 10223 127 1 10224 10283
mp 10169 1250 10284
intro 10285
mp 10164 10216 10286
intro 10287
dne 10288
subst 10131 10133 10137 10163 10289
intro 10290
gen 10291
mp 10123 10126 10292
intro 10293
mp 10113 1250 10294
intro 10295
gen 10296
mp 10011 1250 10297
intro 10298
dne 10299
mp 10097 1250 10300
intro 10301
gen 10302
mp 10014 10082 10303
intro 10304
dne 10305
mp 10007 1250 10306
intro 10307
gen 10308
mp 9925 9992 10309
intro 10310
dne 10311
intro 10312
intro 10313
gen 10314
mp 9940 9988 10315
mp 9928 9932 10316
intro 10317
intro 10318
gen 10319
gen 10320
mp 443 9921 10321
intro 10322
s 148
* 17 10324
+ 10325 5
* 112 10326
s 10327
= 10328 1
* 17 17
* 5 10330
* 1 10331
* 1 17
+ 10333 8990
+ 10332 10334
+ 51 10335
s 348
* 10337 10324
= 1 10338
= 10338 1
+ 51 8990
+ 51 10333
* 10341 10342
+ 51 8968
+ 51 8966
* 10344 10345
= 10346 1
+ 10332 8990
+ 10342 10348
* 5 8971
+ 10350 8968
+ 10345 10351
= 10352 1
+ 10333 10348
+ 51 10354
+ 8966 10351
+ 51 10356
= 10357 216
+ 10350 1
+ 8966 10359
+ 8966 1
+ 10350 10361
= 10360 10362
+ 8991 8
+ 8991 1
+ 5 10365
= 10364 10366
all 10367
spec 34 10333 1250
spec 10368 10332 10369
spec 10363 8990 10370
refl 10355
law 10372
subst 10358 10354 10335 10371 10373
+ 10345 1
+ 51 10361
= 10375 10376
+ 8495 1
= 10378 9826
all 10379
spec 23 51 1250
spec 10380 10333 10381
spec 10377 10348 10382
subst 10353 10355 10336 10374 10383
* 51 10342
* 8990 10342
+ 10385 10386
* 51 10345
* 8968 10345
+ 10388 10389
= 10390 1
+ 10342 10386
+ 10345 10389
= 10393 10375
= 10389 1
+ 8990 10332
+ 8968 1
+ 1 8968
= 10397 10398
spec 15 8990 1250
spec 10399 10332 10400
* 8990 10333
+ 9288 10402
* 8968 51
* 8968 8966
+ 10404 10405
= 10406 1
+ 8990 10402
+ 8968 10405
= 10409 10397
= 10405 1
* 1 10330
* 5 10412
* 5 8970
* 17 10414
= 10415 1
* 64 10330
spec 9297 10330 9298
* 59 10330
* 69 8970
* 1 8970
= 10420 10421
= 70 10333
spec 66 5 1250
spec 10423 1 10424
refl 10419
law 10426
subst 10422 59 64 10425 10427
= 1 10420
spec 4731 1 4732
spec 84 10330 10430
subst 10429 10419 10413 10431 10427
subst 10416 10419 10417 10428 10432
subst 10416 10417 10332 10418 10433
* 17 10333
* 5 10435
* 112 8966
* 17 10437
= 10438 70
= 10437 1
* 10333 17
* 8966 1
* 5 238
= 10442 10443
spec 85 17 8835
spec 10444 17 10445
* 70 17
* 148 112
= 10448 995
= 238 995
spec 66 17 1250
spec 10450 1 10451
refl 10447
law 10453
subst 10449 70 10333 10452 10454
= 1 10448
spec 9227 1 9228
spec 4730 17 10457
subst 10456 10447 10435 10458 10454
subst 10440 10447 10441 10455 10459
subst 10440 10441 10412 10446 10460
refl 10436
law 10462
subst 10439 10435 10412 10461 10463
* 17 238
= 9315 10465
spec 4731 17 4732
spec 10466 10333 10467
subst 10411 10436 10413 10464 10468
subst 10411 10413 10332 10434 10469
refl 10408
law 10471
subst 10410 10402 10332 10470 10472
+ 1 10405
= 10406 10474
spec 53 8990 1250
refl 10403
law 10477
subst 10475 9288 8990 10476 10478
subst 10407 10408 10396 10473 10479
* 8968 216
+ 10404 9315
= 10481 10482
* 8993 8
* 8993 5
+ 10485 9221
= 10484 10486
all 10487
spec 74 8990 1250
spec 10488 51 10489
spec 10483 10333 10490
subst 10395 10403 10396 10480 10491
subst 10395 10396 10348 10401 10492
refl 10392
law 10494
subst 10394 10386 10348 10493 10495
+ 1 10389
= 10390 10497
= 10388 1
* 51 51
* 51 10333
+ 10500 10501
* 51 8966
+ 10500 10503
= 10504 1
+ 51 10501
+ 51 10503
= 10507 216
spec 56 10333 1250
refl 10506
law 10510
subst 10508 10501 10333 10509 10511
+ 1 10503
= 10504 10513
spec 56 51 1250
refl 10502
law 10516
subst 10514 10500 51 10515 10517
subst 10505 10506 10342 10512 10518
* 51 216
+ 10500 55
= 10520 10521
spec 9795 51 9796
spec 10522 10333 10523
subst 10499 10502 10342 10519 10524
refl 10387
law 10526
subst 10498 10385 10342 10525 10527
subst 10391 10392 10349 10496 10528
* 10344 1
+ 55 9315
= 10530 10531
spec 8499 8990 8500
spec 10532 10342 10533
subst 10347 10387 10349 10529 10534
subst 10347 10349 10336 10384 10535
* 10341 402
* 10344 10324
= 10538 10530
= 10324 1
+ 10333 51
+ 1 8966
= 10361 10542
spec 15 10333 1250
spec 10543 51 10544
s 10333
+ 8966 51
= 1 10547
= 10547 1
+ 10333 0
s 10550
+ 8966 0
s 10552
= 10553 193
add0 10333
law 10555
refl 10551
law 10557
subst 10554 10550 10333 10556 10558
addS 10333 0
law 10560
subst 10549 10551 10546 10559 10561
refl 10541
law 10563
subst 10548 10541 10546 10562 10564
= 10324 193
refl 402
law 10567
subst 10566 70 10333 10452 10568
subst 10540 10546 10541 10565 10569
subst 10540 10541 10342 10545 10570
refl 10537
law 10572
subst 10539 402 10342 10571 10573
* 1 10324
= 10338 10575
= 10337 1
+ 8990 51
spec 10399 51 10400
s 8990
+ 8968 51
= 1 10581
= 10581 1
+ 8990 0
s 10584
+ 8968 0
s 10586
= 10587 193
add0 8990
law 10589
refl 10585
law 10591
subst 10588 10584 8990 10590 10592
addS 8990 0
law 10594
subst 10583 10585 10580 10593 10595
refl 10578
law 10597
subst 10582 10578 10580 10596 10598
= 10337 193
spec 10450 5 10451
refl 407
law 10602
subst 10600 69 8990 10601 10603
subst 10577 10580 10578 10599 10604
subst 10577 10578 10341 10579 10605
refl 408
law 10607
subst 10576 407 10341 10606 10608
subst 10340 10537 10343 10574 10609
subst 10340 10343 10336 10536 10610
subst 10339 408 10336 10611 10608
+ 10335 51
+ 8966 8968
+ 10350 10614
+ 10615 51
= 10616 1
+ 51 10334
+ 10332 10618
+ 10350 216
+ 51 10359
= 10620 10621
* 17 8996
+ 10623 8
+ 10623 1
+ 5 10625
= 10624 10626
all 10627
spec 34 10332 1250
spec 10628 51 10629
spec 10622 10334 10630
+ 10334 51
+ 10332 10632
+ 10614 51
+ 10350 10634
= 10635 10359
= 10634 1
+ 10333 10341
+ 8966 216
= 10639 10376
spec 10368 51 10369
spec 10640 8990 10641
+ 10333 10578
+ 8966 10581
= 10644 10361
refl 10643
law 10646
subst 10645 10578 10341 10579 10647
+ 10614 1
+ 8966 10397
= 10649 10650
+ 8991 5
+ 10652 1
= 10653 10364
all 10654
spec 23 10333 1250
spec 10655 8990 10656
spec 10651 51 10657
subst 10637 10643 10638 10648 10658
subst 10637 10638 10618 10642 10659
refl 10633
law 10661
subst 10636 10632 10618 10660 10662
+ 10615 1
+ 10350 10649
= 10664 10665
+ 10623 5
+ 10667 1
= 10668 10624
all 10669
spec 23 10332 1250
spec 10670 10334 10671
spec 10666 51 10672
subst 10617 10633 10619 10663 10673
subst 10617 10619 10336 10631 10674
s 10335
= 1 10616
+ 10335 0
s 10678
+ 10615 0
s 10680
= 10681 193
add0 10335
law 10683
refl 10679
law 10685
subst 10682 10678 10335 10684 10686
addS 10335 0
law 10688
subst 10617 10679 10676 10687 10689
refl 10613
law 10691
subst 10677 10613 10676 10690 10692
= 10328 193
= 10327 1
* 1 8990
+ 10696 5
+ 1 10697
* 17 10698
* 5 8968
+ 10700 17
+ 5 10701
* 112 10702
= 10703 1
* 17 10697
+ 70 10705
* 112 10701
+ 148 10707
= 10708 1
+ 10333 10705
+ 8966 10707
= 10711 10361
= 10707 1
* 17 10696
+ 10714 69
* 112 10700
+ 10716 348
= 10717 1
+ 10332 69
+ 10350 348
= 10720 10359
refl 10719
law 10722
subst 10721 69 8990 10601 10723
+ 1 348
= 10717 10725
= 10716 1
* 17 8990
* 1 10728
* 5 9683
= 10730 59
= 9683 1
* 8990 17
spec 10466 17 10467
* 69 17
= 9689 995
refl 10735
law 10737
subst 10736 69 8990 10601 10738
= 1 9689
* 348 1
* 112 70
= 10741 10742
spec 9227 5 9228
spec 10743 17 10744
subst 10740 10735 10728 10745 10738
subst 10732 10735 10733 10739 10746
subst 10732 10733 10331 10734 10747
refl 10729
law 10749
subst 10731 10728 10331 10748 10750
* 10333 8990
spec 10444 8990 10445
* 70 8990
* 148 8968
= 10755 8969
refl 10754
law 10757
subst 10756 70 10333 10452 10758
= 1 10755
spec 4730 8990 10457
subst 10760 10754 10714 10761 10758
subst 10727 10754 10752 10759 10762
subst 10727 10752 10729 10753 10763
subst 10727 10729 10332 10751 10764
refl 10715
law 10766
subst 10726 10714 10332 10765 10767
subst 10718 10719 10348 10724 10768
+ 10700 1
* 112 10770
+ 10716 238
= 10771 10772
spec 9194 10696 9195
spec 10773 5 10774
subst 10713 10715 10348 10769 10775
refl 10710
law 10777
subst 10712 10705 10348 10776 10778
+ 1 10707
= 10708 10780
refl 10706
law 10782
subst 10781 70 10333 10452 10783
subst 10709 10710 10354 10779 10784
spec 9194 1 9195
spec 8344 10697 10786
subst 10704 10706 10354 10785 10787
subst 10704 10354 10335 10371 10788
= 10327 238
= 10326 1
+ 10697 1
+ 10701 5
= 10793 1
+ 10696 13
+ 10700 8
+ 5 10770
= 10796 10797
* 17 8993
+ 10799 8
+ 10799 1
+ 5 10801
= 10800 10802
all 10803
spec 34 10696 1250
spec 10804 1 10805
spec 10798 5 10806
+ 10696 8
+ 10700 18
= 10809 10770
refl 10808
law 10811
subst 10810 8 13 8543 10812
+ 10701 1
+ 10700 25
= 10814 10815
+ 10799 5
+ 10817 1
= 10818 10800
all 10819
spec 23 10696 1250
spec 10820 5 10821
spec 10816 1 10822
subst 10794 10808 10795 10813 10823
subst 10794 10795 10698 10807 10824
= 10326 13
= 10325 1
* 5 10342
* 17 10345
= 10829 1
+ 5 10696
spec 7662 10696 7663
* 5 10333
+ 8328 10833
* 17 8966
+ 8331 10835
= 10836 1
+ 5 10833
+ 17 10835
= 10839 25
= 10835 1
* 64 17
spec 9297 17 9298
* 59 17
* 69 112
= 10845 995
refl 10844
law 10847
subst 10846 59 64 10425 10848
= 1 10845
spec 84 17 10430
subst 10850 10844 10833 10851 10848
subst 10841 10844 10842 10849 10852
subst 10841 10842 10696 10843 10853
refl 10838
law 10855
subst 10840 10833 10696 10854 10856
+ 1 10835
= 10836 10858
refl 10834
law 10860
subst 10859 8328 5 8354 10861
subst 10837 10838 10831 10857 10862
spec 8361 10333 8362
subst 10830 10834 10831 10863 10864
subst 10830 10831 10697 10832 10865
= 10325 70
refl 403
law 10868
subst 10867 402 10342 10571 10869
subst 10827 10828 10697 10866 10870
refl 404
law 10872
subst 10826 403 10697 10871 10873
subst 10791 10792 10698 10825 10874
refl 405
law 10876
subst 10790 404 10698 10875 10877
subst 10695 10699 10335 10789 10878
refl 406
law 10880
subst 10694 405 10335 10879 10881
subst 10329 10676 10613 10693 10882
subst 10329 10613 10336 10675 10883
subst 10329 10336 408 10612 10884
gen 10885
gen 10886
gen 10887
mp 412 10323 10888
intro 10889
* 6021 5
* 10273 1
s 10892
= 10891 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
= 58 364
imp 10901 89
all 10902
spec 6358 193 1250
spec 220 1 1250
mp 220 10904 10905
= 113 127
imp 10907 89
all 10908
imp 10909 89
imp 635 186
imp 6170 10911
spec 9973 17 9974
spec 10912 112 10913
+ 193 5
= 10915 17
spec 421 5 1250
+ 6 17
= 10918 1
+ 51 13
+ 168 5
= 1 10921
= 10921 1
+ 51 17
+ 10924 5
= 10925 1
+ 51 18
= 10927 216
refl 9826
law 10929
subst 10928 8 13 8543 10930
+ 10924 1
+ 51 25
= 10932 10933
spec 10380 5 10381
spec 10934 1 10935
subst 10926 9826 10920 10931 10936
= 10921 13
= 168 1
+ 5 51
spec 7662 51 7663
+ 17 51
= 1 10942
= 10942 1
s 1264
+ 17 0
s 10946
= 10947 193
refl 10945
law 10949
subst 10948 1264 5 1266 10950
addS 5 0
law 10952
subst 10944 10945 6 10951 10953
refl 10940
law 10955
subst 10943 10940 6 10954 10956
subst 10939 10940 8495 10941 10957
refl 7
law 10959
subst 10938 6 8495 10958 10960
subst 10923 10378 10920 10937 10961
subst 10922 7 10920 10962 10960
+ 216 5
spec 10380 1 10381
spec 10379 5 10965
= 10918 42
= 6 1
+ 1 51
spec 15 1 1250
spec 14 51 10970
= 1 10940
= 10940 1
+ 1 0
s 10974
= 10945 193
add0 1
law 10977
refl 10975
law 10979
subst 10976 10974 1 10978 10980
addS 1 0
law 10982
subst 10973 10975 193 10981 10983
refl 10969
law 10985
subst 10972 10969 193 10984 10986
subst 10968 10969 216 10971 10987
refl 10915
law 10989
subst 10967 193 216 10988 10990
subst 10919 10964 10920 10966 10991
subst 10919 10920 7 10963 10992
subst 10919 7 17 1250 10993
mp 10916 10917 10994
intro 10995
mp 423 10914 10996
mp 10910 10997 1250
mp 4957 10906 10998
* 6514 5
s 10244
= 11000 11001
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
* 6021 1
* 6020 6020
* 6020 11010
s 11011
= 11009 11012
imp 11013 89
all 11014
= 216 6020
imp 11016 89
all 11017
imp 11018 89
spec 346 380 1250
= 216 568
imp 11021 89
all 11022
imp 11023 89
imp 229 11024
imp 7850 11025
spec 236 168 1250
spec 11026 364 11027
mp 7846 11028 7882
mp 6402 11029 1250
mp 11019 11020 11030
* 1078 5
s 10227
= 11032 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
* 561 17
* 561 6513
* 11041 11042
+ 11043 5
* 6514 11044
= 11045 11001
imp 11046 89
all 11047
imp 11048 89
* 283 5
* 283 6020
* 11050 11051
+ 11052 1
spec 11038 11053 1250
* 6021 11053
* 10273 11052
s 11056
= 11055 11057
spec 11047 11052 1250
= 11045 1
* 6021 11052
+ 11061 11009
* 6514 11043
+ 11063 11000
= 11064 1
+ 11061 11012
* 6513 6513
* 6513 11067
s 11068
+ 11063 11069
= 11070 1
* 513 11052
s 11072
+ 11061 11073
* 5131 11043
s 11075
+ 11063 11076
= 11077 1
+ 6021 513
* 11079 11052
s 11080
+ 6514 5131
* 11082 11043
s 11083
* 1 11043
s 11085
= 11084 11086
= 1 10243
= 10243 1
+ 283 168
* 11090 512
s 11091
+ 561 283
* 11093 519
s 11094
= 11095 1
+ 6020 513
s 11097
= 1 11082
+ 6514 1
+ 6513 1
s 11101
= 11100 11102
spec 11 6020 1250
spec 11103 513 11104
refl 11079
law 11106
subst 11099 11079 11098 11105 11107
= 11095 193
* 11093 1
+ 571 288
= 11110 11111
+ 563 5
* 11113 1
+ 7104 59
= 11114 11115
all 11116
spec 80 283 1250
spec 11117 168 11118
spec 11112 512 11119
refl 11092
law 11121
subst 11109 11091 11097 11120 11122
subst 11096 11098 11079 11108 11123
s 2899
= 10243 11125
+ 283 17
s 11127
= 1 11093
addS 283 17
law 11130
refl 11090
law 11132
subst 11129 11090 11128 11131 11133
= 563 193
+ 561 112
= 1 11136
refl 11127
law 11138
subst 11137 11127 127 1250 11139
refl 561
law 11141
subst 11135 127 11127 11140 11142
subst 8506 11128 11090 11134 11143
refl 10273
law 11145
subst 11126 561 11090 11144 11146
subst 11089 11092 11079 11124 11147
subst 11088 10273 11079 11148 11146
refl 11081
law 11150
subst 11087 11079 10273 11149 11151
+ 11061 11072
s 11153
+ 11063 11075
s 11155
= 11156 193
= 1 11083
* 11082 1
* 6514 1
* 5131 1
+ 11160 11161
= 11159 11162
+ 1078 5
* 11164 1
* 1078 1
+ 11166 59
= 11165 11167
all 11168
spec 80 6021 1250
spec 11169 513 11170
spec 11163 11052 11171
refl 11080
law 11173
subst 11158 11080 11153 11172 11174
refl 11154
law 11176
subst 11157 11153 11080 11175 11177
addS 11061 11072
law 11179
subst 11078 11154 11081 11178 11180
subst 11078 11081 11057 11152 11181
+ 11063 193
= 11070 11183
= 1 11075
= 11075 1
* 168 11050
* 512 11051
* 11187 11188
* 519 11042
* 1 11190
= 11191 11068
* 283 11041
= 1 11193
= 11193 1
* 168 5
* 283 11196
* 283 17
* 561 11198
= 11199 571
refl 11197
law 11201
subst 11200 11196 512 1250 11202
+ 10700 8966
+ 8990 11204
+ 5 11205
= 1 11199
= 11199 1
+ 5 8990
* 9135 11209
* 8477 8973
= 11211 1
+ 11209 11204
+ 8973 1
+ 17 10397
= 11214 11215
spec 8235 8990 8236
spec 11216 11204 11217
* 51 11209
* 112 11209
+ 11219 11220
* 51 8973
* 127 8973
+ 11222 11223
= 11224 1
+ 11209 11220
+ 8973 11223
= 11227 11214
= 11223 1
+ 8966 10700
+ 1 8991
= 10365 11231
spec 15 8966 1250
spec 11232 10700 11233
* 112 8990
+ 148 11235
* 127 8968
+ 146 11237
= 11238 1
+ 8966 11235
+ 8991 11237
= 11241 10365
= 11237 1
* 5 348
* 17 8961
= 11245 70
refl 11244
law 11247
subst 11246 348 8968 9389 11248
* 8966 17
* 8991 1
* 17 8838
= 11251 11252
spec 4731 112 4732
spec 11253 17 11254
* 148 17
* 146 112
= 11257 995
refl 11256
law 11259
subst 11258 148 8966 9724 11260
= 1 11257
* 146 1
* 127 70
= 11263 11264
spec 9699 5 9700
spec 11265 17 11266
subst 11262 11256 11235 11267 11260
subst 11243 11256 11250 11261 11268
subst 11243 11250 11244 11255 11269
subst 11243 11244 10700 11249 11270
refl 11240
law 11272
subst 11242 11235 10700 11271 11273
+ 1 11237
= 11238 11275
refl 11236
law 11277
subst 11276 148 8966 9724 11278
subst 11239 11240 11230 11274 11279
* 127 25
+ 146 8838
= 11281 11282
* 364 8
+ 5307 8492
= 11284 11285
all 11286
spec 74 112 1250
spec 11287 5 11288
spec 11283 8990 11289
subst 11229 11236 11230 11280 11290
subst 11229 11230 11204 11234 11291
refl 11226
law 11293
subst 11228 11220 11204 11292 11294
+ 1 11223
= 11224 11296
= 11222 1
* 51 8990
+ 8802 11299
+ 7861 9770
= 11301 1
+ 5 11299
+ 17 9770
= 11304 25
spec 56 8990 1250
refl 11303
law 11307
subst 11305 11299 8990 11306 11308
+ 1 9770
= 11301 11310
refl 11300
law 11312
subst 11311 8802 5 9784 11313
subst 11302 11303 11209 11309 11314
spec 9791 8990 9797
subst 11298 11300 11209 11315 11316
refl 11221
law 11318
subst 11297 11219 11209 11317 11319
subst 11225 11226 11213 11295 11320
spec 9892 11209 9893
subst 11212 11221 11213 11321 11322
subst 11212 11213 11206 11218 11323
* 9135 11196
* 8477 11198
= 11326 9890
= 11198 1
* 10924 5
* 9135 17
= 11330 1
+ 8802 69
+ 7861 348
= 11333 1
+ 5 69
+ 17 348
= 11336 25
refl 11335
law 11338
subst 11337 69 8990 10601 11339
= 11333 10725
refl 11332
law 11342
subst 11341 8802 5 9784 11343
subst 11334 11335 11209 11340 11344
= 9871 9874
spec 8499 17 8500
spec 11346 5 11347
subst 11331 11332 11209 11345 11348
= 11198 10333
= 283 1
spec 4818 51 4819
= 1 9343
= 9343 1
= 9348 193
add0 17
law 11356
refl 10947
law 11358
subst 11355 10946 17 11357 11359
addS 17 0
law 11361
subst 11354 10947 168 11360 11362
refl 10942
law 11364
subst 11353 10942 168 11363 11365
subst 11351 10942 10924 11352 11366
refl 11196
law 11368
subst 11350 168 10924 11367 11369
subst 11328 11329 11209 11349 11370
refl 11325
law 11372
subst 11327 11196 11209 11371 11373
* 1 11198
= 11199 11375
subst 11376 283 9135 9361 11202
subst 11208 11325 11210 11374 11377
subst 11208 11210 11206 11324 11378
subst 11207 11197 11206 11379 11202
+ 5 8966
* 10924 11381
+ 17 8991
* 9135 11383
= 11384 1
+ 8990 10700
+ 11381 11386
+ 8968 10799
+ 11383 11388
= 11389 1
+ 8966 11386
+ 5 11391
+ 8991 11388
+ 17 11393
= 11394 25
= 11393 1
+ 8990 11230
+ 8991 10799
+ 8968 11398
= 11399 10397
refl 11397
law 11401
subst 11400 11230 11204 11234 11402
+ 8991 10397
+ 8968 10365
= 11404 11405
+ 9106 8
+ 9106 1
+ 5 11408
= 11407 11409
all 11410
spec 34 8966 1250
spec 11411 8990 11412
spec 11406 10700 11413
subst 11396 11397 11205 11403 11414
refl 11392
law 11416
subst 11395 11391 11205 11415 11417
+ 11383 1
+ 17 10365
= 11419 11420
spec 8235 8966 8236
spec 11421 11386 11422
subst 11390 11392 11206 11418 11423
* 51 11381
* 17 11381
+ 11425 11426
* 51 11383
* 112 11383
+ 11428 11429
= 11430 1
+ 11381 11426
+ 11383 11429
= 11433 11419
= 11429 1
+ 69 10835
* 112 8991
+ 348 11437
= 11438 1
+ 8990 10835
+ 8968 11437
= 11441 10397
= 11437 1
* 8990 112
spec 10466 112 10467
* 348 127
= 11446 2934
refl 10845
law 11448
subst 11447 69 8990 10601 11449
= 1 11446
spec 10743 112 10744
subst 11451 10845 10835 11452 11449
subst 11443 10845 11444 11450 11453
subst 11443 11444 10700 11445 11454
refl 11440
law 11456
subst 11442 10835 10700 11455 11457
+ 1 11437
= 11438 11459
refl 11436
law 11461
subst 11460 69 8990 10601 11462
subst 11439 11440 11386 11458 11463
* 112 25
+ 348 238
= 11465 11466
spec 9194 5 9195
spec 11467 8966 11468
subst 11435 11436 11386 11464 11469
refl 11432
law 11471
subst 11434 11426 11386 11470 11472
+ 1 11429
= 11430 11474
= 11428 1
+ 8802 10503
* 51 8991
+ 7861 11478
= 11479 1
+ 5 10503
+ 17 11478
= 11482 25
spec 56 8966 1250
refl 11481
law 11485
subst 11483 10503 8966 11484 11486
+ 1 11478
= 11479 11488
refl 11477
law 11490
subst 11489 8802 5 9784 11491
subst 11480 11481 11381 11487 11492
spec 9791 8966 9797
subst 11476 11477 11381 11493 11494
refl 11427
law 11496
subst 11475 11425 11381 11495 11497
subst 11431 11432 11387 11473 11498
spec 11346 11381 11347
subst 11385 11427 11387 11499 11500
subst 11385 11387 11206 11424 11501
* 10924 11050
* 9135 11041
= 11504 9871
= 11041 1
* 9135 5
* 8477 17
= 11508 1
+ 8802 148
+ 7861 146
= 11511 1
+ 5 148
+ 17 146
= 11514 25
refl 11513
law 11516
subst 11515 148 8966 9724 11517
+ 1 146
= 11511 11519
refl 11510
law 11521
subst 11520 8802 5 9784 11522
subst 11512 11513 11381 11518 11523
spec 9892 5 9893
subst 11509 11510 11381 11524 11525
= 11041 10333
refl 11050
law 11528
subst 11527 283 9135 9361 11529
subst 11506 11507 11381 11526 11530
refl 11503
law 11532
subst 11505 11050 11381 11531 11533
* 1 11041
= 11193 11535
refl 11187
law 11537
subst 11536 168 10924 11367 11538
subst 11195 11503 11382 11534 11539
subst 11195 11382 11206 11502 11540
subst 11195 11206 11197 11380 11541
subst 11195 11197 6020 11203 11542
subst 11194 11187 6020 11543 11538
* 6513 1
= 11545 11068
= 1 11190
= 11190 1
* 512 283
* 11549 6020
* 519 561
* 11551 6513
* 1 6513
= 11552 11553
* 519 1
= 11555 2899
spec 66 512 1250
spec 11556 283 11557
refl 11550
law 11559
subst 11554 11549 6020 11558 11560
= 1 11552
* 11551 1
* 519 571
= 11563 11564
* 690 5
* 11566 1
* 690 59
= 11567 11568
all 11569
spec 86 512 1250
spec 11570 283 11571
spec 11565 6020 11572
subst 11562 11550 11188 11573 11560
subst 11548 11550 11010 11561 11574
refl 11188
law 11576
subst 11547 11188 11010 11575 11577
refl 11011
law 11579
subst 11546 11010 11188 11578 11580
subst 11192 6020 11187 11544 11581
* 11041 1
* 5131 11583
* 11193 11555
= 11584 11585
* 5213 59
* 690 1
* 568 11588
= 11587 11589
all 11590
* 7100 59
* 5623 70
= 11592 11593
all 11594
all 11595
spec 354 168 1250
spec 11596 512 11597
spec 11591 11050 11598
spec 11586 11051 11599
subst 11186 11189 11011 11582 11600
refl 11072
law 11602
subst 11185 11072 11011 11601 11603
refl 11066
law 11605
subst 11184 11011 11072 11604 11606
subst 11071 11074 11057 11182 11607
+ 11063 1
= 11064 11609
refl 11062
law 11611
subst 11610 11009 11012 1250 11612
subst 11065 11066 11057 11608 11613
+ 11043 1
* 6514 11615
+ 11063 11160
= 11616 11617
* 1078 8
+ 11032 11166
= 11619 11620
all 11621
spec 74 6021 1250
spec 11622 11052 11623
spec 11618 1 11624
subst 11060 11062 11057 11614 11625
mp 11058 11059 11626
intro 11627
mp 11049 11054 11628
intro 11629
mp 11040 1250 11630
intro 11631
gen 11632
mp 11015 11031 11633
intro 11634
dne 11635
mp 11008 1250 11636
intro 11637
gen 11638
mp 10903 10999 11639
intro 11640
dne 11641
mp 10900 1250 11642
intro 11643
gen 11644
mp 378 1250 11645
intro 11646
dne 11647
intro 11648
intro 11649
intro 11650
intro 11651
gen 11652
gen 11653
gen 11654
gen 11655
mp 401 10890 11656
intro 11657
* 8961 69
= 11659 1
* 112 83
* 112 69
* 127 11662
= 11663 1
* 112 9296
* 146 148
= 1 11666
spec 11265 70 11266
refl 350
law 11669
subst 11667 350 11665 11668 11670
= 11663 8838
= 11662 1
* 17 148
= 1 11674
= 11674 1
= 11674 70
refl 9296
law 11678
subst 11677 70 10333 10452 11679
subst 11676 10833 10696 10854 11680
subst 11675 9296 10696 11681 11679
* 17 64
= 11235 1
* 1 69
= 11244 59
refl 11685
law 11687
subst 11686 69 8990 10601 11688
* 10333 5
spec 10444 5 10445
* 70 5
= 11256 10333
refl 11692
law 11694
subst 11693 70 10333 10452 11695
= 1 11256
spec 4730 5 10457
subst 11697 11692 11683 11698 11695
subst 11684 11692 11690 11696 11699
subst 11684 11690 11685 11691 11700
subst 11684 11685 10696 11689 11701
= 11662 238
refl 83
law 11704
subst 11703 59 64 10425 11705
subst 11673 11683 10696 11702 11706
subst 11673 10696 9296 11682 11707
refl 11661
law 11709
subst 11672 83 9296 11708 11710
subst 11664 11665 350 11671 11711
spec 9698 59 9701
subst 11660 11661 350 11712 11713
gen 11714
gen 11715
gen 11716
gen 11717
mp 355 11658 11718
intro 11719
spec 337 1 1250
mp 229 11721 1250
* 168 1
* 17 10330
s 11724
= 11723 11725
imp 11726 89
all 11727
imp 11728 89
s 59
* 6 11730
= 11731 341
spec 11727 11730 1250
s 64
* 193 11734
* 1 1
* 1 11736
s 11737
= 11735 11738
subst 5449 5 193 1250 5522
s 6
* 6 5
s 11742
* 11741 11743
= 11744 1
+ 11736 11737
+ 11736 11746
+ 11736 11747
+ 1 11748
+ 1 11749
+ 1 11750
+ 51 11751
+ 51 11752
* 193 193
* 193 11754
s 11755
* 6 6
* 6 11757
s 11758
= 1 11759
= 11759 1
+ 11752 51
+ 339 340
+ 339 11763
+ 339 11764
+ 5 11765
+ 5 11766
+ 5 11767
+ 51 11768
+ 11769 51
= 11770 1
+ 11751 51
+ 51 11772
+ 11768 51
+ 51 11774
= 11775 216
= 11774 1
+ 51 11750
+ 1 11778
spec 9827 11750 9829
+ 11750 51
+ 1 11781
+ 11767 51
+ 5 11783
= 11784 8
= 11783 1
+ 51 11749
+ 1 11787
spec 9827 11749 9829
+ 11749 51
+ 1 11790
+ 11766 51
+ 5 11792
= 11793 8
= 11792 1
+ 51 11748
+ 1 11796
spec 9827 11748 9829
+ 11748 51
+ 1 11799
+ 11765 51
+ 5 11801
= 11802 8
= 11801 1
+ 51 11747
+ 11736 11805
+ 339 216
+ 339 1
+ 51 11808
= 11807 11809
+ 10330 8
+ 10330 1
+ 5 11812
= 11811 11813
all 11814
spec 34 11736 1250
spec 11815 51 11816
spec 11810 11747 11817
+ 11747 51
+ 11736 11819
+ 11764 51
+ 339 11821
= 11822 11808
= 11821 1
+ 51 11746
+ 11736 11825
spec 11810 11746 11817
+ 11746 51
+ 11736 11828
+ 11763 51
+ 339 11830
= 11831 11808
= 11830 1
+ 51 11737
+ 11736 11834
spec 11810 11737 11817
+ 11737 51
+ 11736 11837
+ 340 51
+ 339 11839
= 11840 11808
+ 340 1
+ 1 340
= 11842 11843
spec 15 11737 1250
spec 11844 51 11845
refl 11838
law 11847
subst 11841 11837 11834 11846 11848
+ 11763 1
+ 339 11842
= 11850 11851
+ 10330 5
+ 11853 1
= 11854 11811
all 11855
spec 23 11736 1250
spec 11856 11737 11857
spec 11852 51 11858
subst 11833 11838 11835 11849 11859
subst 11833 11835 11825 11836 11860
refl 11829
law 11862
subst 11832 11828 11825 11861 11863
+ 11764 1
+ 339 11850
= 11865 11866
spec 11856 11746 11857
spec 11867 51 11868
subst 11824 11829 11826 11864 11869
subst 11824 11826 11805 11827 11870
refl 11820
law 11872
subst 11823 11819 11805 11871 11873
+ 11765 1
+ 339 11865
= 11875 11876
spec 11856 11747 11857
spec 11877 51 11878
subst 11804 11820 11806 11874 11879
subst 11804 11806 11796 11818 11880
refl 11800
law 11882
subst 11803 11799 11796 11881 11883
+ 11766 1
+ 5 11875
= 11885 11886
spec 22 11748 4706
spec 11887 51 11888
subst 11795 11800 11797 11884 11889
subst 11795 11797 11787 11798 11890
refl 11791
law 11892
subst 11794 11790 11787 11891 11893
+ 11767 1
+ 5 11885
= 11895 11896
spec 22 11749 4706
spec 11897 51 11898
subst 11786 11791 11788 11894 11899
subst 11786 11788 11778 11789 11900
refl 11782
law 11902
subst 11785 11781 11778 11901 11903
+ 11768 1
+ 5 11895
= 11905 11906
spec 22 11750 4706
spec 11907 51 11908
subst 11777 11782 11779 11904 11909
subst 11777 11779 11752 11780 11910
refl 11773
law 11912
subst 11776 11772 11752 11911 11913
+ 11769 1
+ 51 11905
= 11915 11916
spec 10380 11751 10381
spec 11917 51 11918
subst 11771 11773 11753 11914 11919
s 11752
= 1 11770
+ 11752 0
s 11923
+ 11769 0
s 11925
= 11926 193
add0 11752
law 11928
refl 11924
law 11930
subst 11927 11923 11752 11929 11931
addS 11752 0
law 11933
subst 11771 11924 11921 11932 11934
refl 11762
law 11936
subst 11922 11762 11921 11935 11937
= 11759 193
= 11758 1
+ 1 11736
+ 1 11941
+ 51 11942
* 216 11943
+ 5 339
+ 5 11945
+ 51 11946
* 8495 11947
= 11948 1
+ 1 11747
+ 11943 11950
+ 5 11764
+ 11947 11952
= 11953 1
+ 11942 11950
+ 51 11955
+ 11946 11952
+ 51 11957
= 11958 216
= 11957 1
+ 11941 11950
+ 1 11961
+ 11945 11952
+ 5 11963
= 11964 8
= 11963 1
+ 11736 11950
+ 1 11967
+ 339 11952
+ 5 11969
= 11970 8
+ 339 8
+ 5 11808
= 11972 11973
spec 11815 1 11816
spec 11974 11747 11975
refl 11968
law 11977
subst 11971 11967 11749 11976 11978
+ 11945 1
= 11980 11973
spec 22 11736 4706
spec 11981 11950 11982
subst 11966 11968 11750 11979 11983
refl 11962
law 11985
subst 11965 11961 11750 11984 11986
+ 11946 1
+ 5 11980
= 11988 11989
spec 22 11941 4706
spec 11990 11950 11991
subst 11960 11962 11751 11987 11992
refl 11956
law 11994
subst 11959 11955 11751 11993 11995
+ 11947 1
+ 51 11988
= 11997 11998
spec 10380 11942 10381
spec 11999 11950 12000
subst 11954 11956 11752 11996 12001
* 51 11943
* 1 11943
+ 12003 12004
* 51 11947
* 5 11947
+ 12006 12007
= 12008 1
+ 11943 12004
+ 11947 12007
= 12011 11997
= 12007 1
* 1 11942
+ 52 12014
* 5 11946
+ 8328 12016
= 12017 1
+ 1 12014
+ 5 12016
= 12020 8
= 12016 1
* 1 11941
+ 11736 12023
* 5 11945
+ 339 12025
= 12026 11808
* 5 8
+ 339 59
= 12028 12029
spec 73 1 8382
spec 12030 11736 12031
refl 12024
law 12033
subst 12027 12023 11746 12032 12034
spec 12030 11941 12031
subst 12022 12024 11747 12035 12036
refl 12019
law 12038
subst 12021 12014 11747 12037 12039
+ 1 12016
= 12017 12041
refl 12015
law 12043
subst 12042 52 1 8390 12044
subst 12018 12019 11950 12040 12045
spec 8397 11942 8398
subst 12013 12015 11950 12046 12047
refl 12010
law 12049
subst 12012 12004 11950 12048 12050
+ 1 12007
= 12008 12052
= 12006 1
* 51 11942
+ 10500 12055
* 51 11946
+ 10500 12057
= 12058 1
+ 51 12055
+ 51 12057
= 12061 216
= 12057 1
* 51 11941
+ 55 12064
* 51 11945
+ 8802 12066
= 12067 1
+ 1 12064
+ 5 12066
= 12070 8
= 12066 1
* 51 11736
+ 55 12073
* 51 339
+ 8802 12075
= 12076 1
+ 1 12073
+ 5 12075
= 12079 8
spec 56 11736 1250
refl 12078
law 12082
subst 12080 12073 11736 12081 12083
+ 1 12075
= 12076 12085
refl 12074
law 12087
subst 12086 55 1 8896 12088
subst 12077 12078 11941 12084 12089
spec 9795 1 9796
spec 9794 11736 12091
subst 12072 12074 11941 12090 12092
refl 12069
law 12094
subst 12071 12064 11941 12093 12095
+ 1 12066
= 12067 12097
refl 12065
law 12099
subst 12098 55 1 8896 12100
subst 12068 12069 11942 12096 12101
spec 9794 11941 12091
subst 12063 12065 11942 12102 12103
refl 12060
law 12105
subst 12062 12055 11942 12104 12106
+ 1 12057
= 12058 12108
refl 12056
law 12110
subst 12109 10500 51 10515 12111
subst 12059 12060 11943 12107 12112
spec 10522 11942 10523
subst 12054 12056 11943 12113 12114
refl 12005
law 12116
subst 12053 12003 11943 12115 12117
subst 12009 12010 11951 12051 12118
spec 8499 1 8500
spec 8498 11943 12120
subst 11949 12005 11951 12119 12121
subst 11949 11951 11752 12002 12122
* 216 11754
* 8495 11757
= 12125 8496
= 11757 1
* 216 216
* 8495 8495
= 12129 1
+ 216 11941
spec 10379 11941 10965
* 1 216
+ 10520 12133
* 51 8495
* 5 8495
+ 12135 12136
= 12137 1
+ 216 12133
+ 8495 12136
= 12140 10378
= 12136 1
+ 52 11736
+ 8328 339
+ 1 339
= 12144 12145
refl 12143
law 12147
subst 12146 52 1 8390 12148
spec 8397 1 8398
subst 12142 12143 11941 12149 12150
refl 12139
law 12152
subst 12141 12133 11941 12151 12153
+ 1 12136
= 12137 12155
= 12135 1
+ 10500 8802
= 12158 1
+ 51 55
+ 51 8802
= 12161 216
refl 12160
law 12163
subst 12162 55 1 8896 12164
+ 1 8802
= 12158 12166
refl 10521
law 12168
subst 12167 10500 51 10515 12169
subst 12159 12160 216 12165 12170
spec 10522 1 10523
subst 12157 10521 216 12171 12172
refl 12134
law 12174
subst 12156 10520 216 12173 12175
subst 12138 12139 12131 12154 12176
spec 8498 216 12120
subst 12130 12134 12131 12177 12178
subst 12130 12131 11943 12132 12179
* 216 193
* 8495 6
= 12182 8496
refl 12181
law 12184
subst 12183 193 216 10988 12185
* 1 6
= 11757 12187
refl 11754
law 12189
subst 12188 193 216 10988 12190
subst 12127 12181 12128 12186 12191
subst 12127 12128 11943 12180 12192
refl 12124
law 12194
subst 12126 11754 11943 12193 12195
* 1 11757
= 11758 12197
refl 11755
law 12199
subst 12198 193 216 10988 12200
subst 11940 12124 11944 12196 12201
subst 11940 11944 11752 12123 12202
refl 11756
law 12204
subst 11939 11755 11752 12203 12205
subst 11761 11921 11762 11938 12206
subst 11761 11762 11753 11920 12207
subst 11760 11756 11753 12208 12205
+ 51 216
+ 51 11941
* 12210 12211
+ 51 8495
+ 51 11945
* 12213 12214
= 12215 1
+ 1 11950
+ 51 12217
+ 12211 12218
+ 5 11952
+ 51 12220
+ 12214 12221
= 12222 1
+ 11941 12218
+ 51 12224
+ 11945 12221
+ 51 12226
= 12227 216
= 12226 1
+ 11736 12218
+ 1 12230
+ 339 12221
+ 5 12232
= 12233 8
= 12232 1
+ 11736 12217
+ 51 12236
+ 339 12220
+ 51 12238
= 12239 216
= 12238 1
spec 11974 11950 11975
subst 12241 11968 11750 11979 12242
refl 12237
law 12244
subst 12240 12236 11750 12243 12245
spec 11810 12217 11817
subst 12235 12237 11778 12246 12247
refl 12231
law 12249
subst 12234 12230 11778 12248 12250
spec 11981 12218 11982
subst 12229 12231 11779 12251 12252
subst 12229 11779 11752 11780 12253
refl 12225
law 12255
subst 12228 12224 11752 12254 12256
+ 12214 1
+ 51 11980
= 12258 12259
spec 10380 11941 10381
spec 12260 12218 12261
subst 12223 12225 11753 12257 12262
* 51 12211
* 216 12211
+ 12264 12265
* 51 12214
* 8495 12214
+ 12267 12268
= 12269 1
+ 12211 12265
+ 12214 12268
= 12272 12258
= 12268 1
+ 1 11746
+ 12211 12275
+ 5 11763
+ 12214 12277
= 12278 1
+ 11941 12275
+ 51 12280
+ 11945 12277
+ 51 12282
= 12283 216
= 12282 1
+ 11736 12275
+ 1 12286
+ 339 12277
+ 5 12288
= 12289 8
spec 11974 11746 11975
refl 12287
law 12292
subst 12290 12286 11950 12291 12293
spec 11981 12275 11982
subst 12285 12287 12217 12294 12295
refl 12281
law 12297
subst 12284 12280 12217 12296 12298
spec 12260 12275 12261
subst 12279 12281 12218 12299 12300
* 1 12211
+ 12264 12302
* 5 12214
+ 12267 12304
= 12305 1
+ 12211 12302
+ 12214 12304
= 12308 12258
= 12304 1
+ 52 12023
+ 8328 12025
= 12312 1
+ 1 12023
+ 5 12025
= 12315 8
refl 12314
law 12317
subst 12316 12023 11746 12032 12318
+ 1 12025
= 12312 12320
refl 12311
law 12322
subst 12321 52 1 8390 12323
subst 12313 12314 12275 12319 12324
spec 8397 11941 8398
subst 12310 12311 12275 12325 12326
refl 12307
law 12328
subst 12309 12302 12275 12327 12329
+ 1 12304
= 12305 12331
= 12267 1
+ 10500 12064
+ 10500 12066
= 12335 1
+ 51 12064
+ 51 12066
= 12338 216
refl 12337
law 12340
subst 12339 12064 11941 12093 12341
= 12335 12097
refl 12334
law 12344
subst 12343 10500 51 10515 12345
subst 12336 12337 12211 12342 12346
spec 10522 11941 10523
subst 12333 12334 12211 12347 12348
refl 12303
law 12350
subst 12332 12264 12211 12349 12351
subst 12306 12307 12276 12330 12352
spec 8498 12211 12120
subst 12274 12303 12276 12353 12354
subst 12274 12276 12218 12301 12355
refl 12271
law 12357
subst 12273 12265 12218 12356 12358
+ 1 12268
= 12269 12360
refl 12266
law 12362
subst 12361 12264 12211 12349 12363
subst 12270 12271 12219 12359 12364
* 12213 1
+ 55 8496
= 12366 12367
spec 8499 216 8500
spec 12368 12211 12369
subst 12216 12266 12219 12365 12370
subst 12216 12219 11753 12263 12371
* 193 1
s 12373
* 12210 12374
* 12213 11743
= 12376 12366
= 11743 1
+ 11941 51
+ 11945 51
= 12380 1
+ 51 11736
+ 1 12382
spec 9827 11736 9829
+ 11736 51
+ 1 12385
+ 339 51
+ 5 12387
= 12388 8
= 11808 12145
spec 15 11736 1250
spec 12390 51 12391
refl 12386
law 12393
subst 12389 12385 12382 12392 12394
spec 11981 51 11982
subst 12381 12386 12383 12395 12396
subst 12381 12383 12211 12384 12397
s 11941
= 1 12380
+ 11941 0
s 12401
+ 11945 0
s 12403
= 12404 193
add0 11941
law 12406
refl 12402
law 12408
subst 12405 12401 11941 12407 12409
addS 11941 0
law 12411
subst 12381 12402 12399 12410 12412
refl 12379
law 12414
subst 12400 12379 12399 12413 12415
= 11743 193
= 11742 1
* 216 1
* 8495 5
= 12420 1
+ 55 11736
+ 8802 339
= 12423 12145
refl 12422
law 12425
subst 12424 55 1 8896 12426
spec 8498 1 12120
subst 12421 12422 11941 12427 12428
= 11742 64
refl 12373
law 12431
subst 12430 193 216 10988 12432
subst 12418 12419 11941 12429 12433
refl 12374
law 12435
subst 12417 12373 11941 12434 12436
subst 12378 12399 12379 12416 12437
subst 12378 12379 12211 12398 12438
refl 12375
law 12440
subst 12377 12374 12211 12439 12441
* 1 11743
= 11744 12443
s 193
= 11741 1
+ 216 51
+ 8495 51
= 12448 1
+ 51 10969
+ 51 10940
= 12451 216
refl 12450
law 12453
subst 12452 10969 216 10971 12454
spec 10379 51 10965
subst 12449 12450 12210 12455 12456
s 216
= 1 12448
+ 216 0
s 12460
+ 8495 0
s 12462
= 12463 193
add0 216
law 12465
refl 12461
law 12467
subst 12464 12460 216 12466 12468
addS 216 0
law 12470
subst 12449 12461 12458 12469 12471
refl 12447
law 12473
subst 12459 12447 12458 12472 12474
= 11741 193
refl 12445
law 12477
subst 12476 193 216 10988 12478
subst 12446 12458 12447 12475 12479
subst 12446 12447 12210 12457 12480
* 12445 12374
refl 12482
law 12483
subst 12444 12445 12210 12481 12484
subst 11745 12375 12212 12442 12485
subst 11745 12212 11753 12372 12486
subst 11745 11753 11756 12209 12487
subst 11739 193 5 11740 12488
mp 11732 11733 12489
intro 12490
mp 11729 1250 12491
intro 12492
gen 12493
mp 196 11722 12494
intro 12495
dne 12496
intro 12497
gen 12498
mp 347 11720 12499
intro 12500
spec 198 1 1250
imp 3192 89
imp 229 12503
spec 189 0 1250
spec 12504 1 12505
mp 229 12506 1250
mp 3192 12507 5445
intro 12508
mp 192 12502 12509
intro 12510
gen 12511
mp 338 12501 12512
intro 12513
imp 316 89
all 12515
= 6909 17
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 616 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
* 193 5
spec 300 12527 1250
spec 12526 17 12528
imp 624 89
all 12530
imp 12531 89
spec 12530 1 1250
imp 6916 624
* 381 1
+ 12535 5
= 12536 512
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
imp 5799 12541
imp 12542 89
imp 12543 6223
all 12544
= 309 519
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 307 12550
imp 12551 89
= 519 318
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
imp 307 12557
imp 12558 89
imp 12552 12559
all 12560
all 12561
spec 329 112 1250
spec 12562 17 12563
spec 12545 5 12564
spec 12534 1 12565
mp 316 12566 1250
mp 325 12533 12567
intro 12568
mp 12532 1250 12569
intro 12570
gen 12571
mp 12516 12529 12572
intro 12573
dne 12574
gen 12575
gen 12576
gen 12577
mp 336 12514 12578
intro 12579
mp 315 1250 7039
intro 12581
dne 12582
mp 307 1250 12583
mp 313 1250 1250
intro 12585
intro 12586
mp 315 1250 12587
intro 12588
dne 12589
spec 464 1 1250
= 364 1
= 1 7052
subst 12593 309 127 1250 7063
subst 12592 309 318 7064 12594
mp 319 12591 12595
intro 12596
mp 466 1250 12597
intro 12598
gen 12599
mp 312 12590 12600
intro 12601
dne 12602
mp 322 12584 12603
intro 12604
intro 12605
gen 12606
gen 12607
gen 12608
gen 12609
mp 330 12580 12610
intro 12611
= 289 168
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 287 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 299 12622
all 12623
= 7 168
imp 12625 89
all 12626
imp 12627 89
+ 11723 5
= 12629 0
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
imp 12628 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
ind 299
+ 58 0
= 12641 0
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 220 12646
imp 12647 89
spec 12637 0 1250
mp 220 1250 10905
* 193 0
+ 12651 0
= 12652 0
spec 12643 0 1250
* 6 0
+ 12655 0
= 12656 1
mul0 193
law 12658
add0 12651
law 12660
subst 12657 12651 0 12659 12661
mp 12653 12654 12662
intro 12663
mp 12645 12650 12664
intro 12665
mp 12648 12649 12666
intro 12667
mp 12639 12640 12668
+ 571 5
= 12670 283
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 9996 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
mp 293 1250 1250
intro 12681
intro 12682
mp 295 1250 12683
intro 12684
dne 12685
+ 7104 5
= 12687 561
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 10086 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
= 6 283
imp 12698 89
+ 4958 1
= 12700 561
imp 12701 89
all 12702
imp 12703 89
+ 571 168
= 12705 283
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12704 12710
imp 12711 89
spec 12695 6 1250
imp 10939 89
+ 736 1
= 12715 5
imp 12716 89
all 12717
imp 12718 89
imp 12714 12719
imp 6248 12720
spec 210 6 1250
spec 12721 283 12722
mp 6191 12723 1250
mp 12699 12724 1250
mp 12704 1250 12725
+ 288 6
= 12727 168
spec 12707 1 1250
+ 568 168
= 12730 1
s 289
s 7086
= 12733 193
refl 12732
law 12735
subst 12734 289 17 1250 12736
addS 288 5
law 12738
subst 12731 12732 168 12737 12739
mp 12728 12729 12740
intro 12741
mp 12709 12726 12742
intro 12743
mp 12712 12713 12744
intro 12745
mp 12697 1250 12746
intro 12747
+ 571 0
= 12749 283
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 7850 12754
imp 12755 89
spec 12695 0 1250
spec 220 112 1250
mp 7850 1250 12758
* 283 193
+ 12760 0
= 12761 168
spec 12751 193 1250
+ 7530 0
= 12764 1
+ 288 283
= 7374 1
+ 64 1
+ 64 168
= 12768 12769
= 1 561
= 1 168
refl 6
law 12773
subst 12772 6 283 1250 12774
refl 283
law 12776
subst 12771 283 6 12775 12777
+ 58 6
refl 12779
law 12780
subst 12770 6 283 12778 12781
subst 12767 12727 168 12740 12782
mulS 283 1
law 12784
add0 12760
law 12786
subst 12765 12760 12766 12785 12787
subst 12765 12766 168 12783 12788
mp 12762 12763 12789
intro 12790
mp 12753 12759 12791
intro 12792
mp 12756 12757 12793
intro 12794
mp 12697 1250 12795
intro 12796
mp 12699 12748 12797
intro 12798
dne 12799
mp 12697 1250 12800
intro 12801
gen 12802
mp 292 12686 12803
intro 12804
dne 12805
intro 12806
mp 295 1250 7263
intro 12808
dne 12809
mp 287 12807 12810
mp 12680 1250 12811
intro 12812
gen 12813
mp 298 1250 12814
intro 12815
dne 12816
intro 12817
gen 12818
mp 12624 12669 12819
gen 12820
mp 301 12612 12821
intro 12822
= 8 283
imp 12824 89
all 12825
imp 12826 89
imp 12827 268
imp 229 12828
all 12829
imp 12830 272
imp 12831 89
imp 12832 89
imp 229 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 280 12838
all 12839
= 8 0
imp 12841 89
all 12842
imp 12843 89
imp 12844 268
imp 229 12845
all 12846
imp 12847 200
imp 12848 89
imp 12849 89
imp 229 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
ind 280
= 59 168
imp 12857 89
all 12858
imp 12859 89
imp 12844 12860
imp 229 12861
all 12862
imp 102 89
imp 12863 12864
imp 12865 89
imp 12866 89
imp 220 12867
imp 12868 89
spec 12853 193 1250
= 216 0
imp 12871 89
all 12872
imp 12873 89
spec 181 0 1250
imp 108 229
imp 225 12876
all 12877
spec 125 51 1250
spec 12878 1 12879
spec 12877 0 12880
mp 229 12881 1250
mp 12844 12882 1250
mp 12874 12875 12883
intro 12884
dne 12885
intro 12886
intro 12887
gen 12888
mp 12863 1250 12889
mp 102 12890 6891
intro 12891
mp 12866 12650 12892
intro 12893
mp 12869 12870 12894
intro 12895
mp 12855 12856 12896
= 8 561
imp 12898 89
all 12899
imp 12900 89
imp 12901 268
imp 229 12902
all 12903
imp 635 89
imp 12904 12905
imp 12906 89
imp 12907 89
imp 229 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
* 5 168
= 216 12914
imp 12915 89
all 12916
imp 12917 89
* 17 283
= 59 12919
imp 12920 89
all 12921
imp 12922 89
imp 12827 12923
imp 229 12924
all 12925
= 113 12914
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12926 12931
imp 12932 89
imp 12933 89
imp 12918 12934
imp 12935 89
spec 12911 12187 1250
= 216 168
imp 12938 89
all 12939
imp 12940 89
spec 236 1 1250
spec 235 6 12942
mp 229 12943 1250
spec 220 5 1250
mp 12941 12944 12945
mp 12918 1250 12946
imp 12772 89
= 70 112
imp 12949 89
all 12950
imp 12951 89
= 70 148
imp 12953 89
all 12954
imp 12955 89
imp 12952 12956
spec 249 1 1250
spec 248 5 12958
spec 12957 168 12959
imp 363 416
imp 229 12961
spec 12962 1 1250
mp 229 12963 1250
spec 251 17 10208
spec 209 168 7636
mp 12827 12966 1250
mp 12948 12967 1250
mp 287 12965 12968
mp 264 12964 12969
mp 268 12960 12970
mp 12923 1250 12971
intro 12972
= 64 12914
spec 12921 5 1250
= 10333 12919
subst 5442 1 168 1250 5444
* 1 283
= 288 12978
spec 66 168 1250
spec 12979 5 12980
subst 12976 168 1 12977 12981
mp 12974 12975 12982
intro 12983
mp 12923 1250 12984
intro 12985
mp 12948 12973 12986
intro 12987
dne 12988
intro 12989
intro 12990
gen 12991
mp 12926 1250 12992
= 8 12914
imp 12994 89
all 12995
imp 12996 89
spec 5946 1 5947
spec 7799 12187 12998
mp 121 12999 1250
spec 259 1 1250
spec 258 6 13001
mp 12941 13002 12945
mp 12997 13000 13003
mp 12930 12993 13004
intro 13005
mp 12933 12947 13006
intro 13007
mp 12936 12937 13008
intro 13009
intro 13010
mp 121 1250 1250
intro 13012
intro 13013
mp 273 1250 13014
intro 13015
dne 13016
mp 121 13011 13017
intro 13018
mp 271 1250 1250
intro 13020
intro 13021
mp 273 1250 13022
intro 13023
dne 13024
mp 271 13019 13025
intro 13026
mp 274 1250 1250
intro 13028
intro 13029
mp 276 1250 13030
intro 13031
dne 13032
mp 274 13027 13033
intro 13034
mp 276 1250 6148
intro 13036
dne 13037
mp 229 13035 13038
intro 13039
mp 277 13040 1250
mp 12913 1250 13041
intro 13042
gen 13043
mp 279 1250 13044
intro 13045
dne 13046
intro 13047
gen 13048
mp 12840 12897 13049
gen 13050
mp 282 12823 13051
intro 13052
+ 8331 1
= 13054 69
imp 13055 89
all 13056
imp 13057 89
= 25 8331
imp 13059 89
all 13060
imp 13061 89
= 113 9180
imp 13063 89
all 13064
imp 13065 89
+ 9180 1
= 13067 5
imp 13068 89
all 13069
imp 13070 89
imp 13071 121
imp 13066 13072
spec 7800 8328 7801
spec 13073 59 13074
= 5 8328
spec 7643 8328 7644
= 1 8331
refl 8328
law 13079
subst 13078 8328 5 8354 13080
mp 13076 13077 13081
mp 13062 13075 13082
= 13067 148
imp 13084 89
all 13085
imp 13086 89
imp 229 13087
imp 4947 13088
= 147 9191
imp 13090 89
all 13091
imp 13092 89
imp 108 13093
imp 7842 13094
all 13095
= 5486 112
imp 13097 89
all 13098
imp 13099 89
+ 732 1
= 13101 148
imp 13102 89
all 13103
imp 13104 89
imp 108 13105
imp 13100 13106
all 13107
all 13108
spec 157 5 1250
spec 13109 5 13110
spec 13096 51 13111
spec 13089 1 13112
mp 6183 13113 6185
mp 229 13114 1250
mp 13058 13083 13115
intro 13116
gen 13117
gen 13118
mp 260 13053 13119
intro 13120
+ 10942 1
= 13122 10940
imp 13123 89
all 13124
imp 13125 89
= 9058 18
imp 13127 89
all 13128
imp 13129 89
imp 13130 7797
all 13131
spec 166 5 1250
spec 13132 1 13133
spec 164 51 13134
= 169 10940
imp 13136 89
all 13137
imp 13138 89
= 13122 168
imp 13140 89
all 13141
imp 13142 89
+ 9343 1
= 13144 283
imp 13145 89
all 13146
imp 13147 89
= 13144 5
imp 13149 89
all 13150
imp 13151 89
imp 6248 13152
imp 13148 13153
+ 8507 1
= 13155 17
imp 13156 89
all 13157
imp 13158 89
= 13155 5
imp 13160 89
all 13161
imp 13162 89
imp 108 13163
imp 13159 13164
all 13165
spec 125 10940 1250
spec 13166 6 13167
spec 13154 10969 13168
= 10940 6
imp 10944 13152
spec 110 10940 1250
spec 13171 6 13172
subst 12772 6 8495 10958 12774
subst 10944 8495 6 13174 10941
mp 13170 13173 13175
mp 13143 13169 13176
= 7 10940
imp 13178 89
all 13179
imp 13180 89
= 665 168
imp 13182 89
all 13183
imp 13184 89
imp 186 6248
imp 13185 13186
spec 6261 193 6262
spec 13187 10969 13188
mp 173 13189 1250
= 193 10969
imp 10968 186
spec 110 193 1250
spec 13192 10969 13193
subst 10972 10969 216 10971 10986
subst 10968 216 10969 13195 10988
mp 13191 13194 13196
mp 13181 13190 13197
mp 13139 13177 13198
mp 13126 13135 13199
intro 13200
gen 13201
gen 13202
mp 253 13121 13203
intro 13204
= 8838 348
imp 13206 89
all 13207
imp 13208 89
* 112 64
= 13210 69
spec 13207 64 1250
* 127 8990
= 13213 1
* 238 5
* 9191 17
= 13216 10333
refl 13215
law 13218
subst 13217 238 17 1250 13219
= 1 13216
spec 9699 1 9700
spec 9226 5 13222
subst 13221 13215 13210 13223 13219
subst 13214 13215 69 13220 13224
mp 13211 13212 13225
intro 13226
mp 13209 1250 13227
intro 13228
gen 13229
mp 241 1250 13230
intro 13231
dne 13232
intro 13233
gen 13234
gen 13235
gen 13236
mp 250 13205 13237
intro 13238
+ 10500 1
= 13240 69
imp 13241 89
all 13242
imp 13243 89
= 216 10500
imp 13245 89
all 13246
imp 13247 89
= 13240 5
imp 13249 89
all 13250
imp 13251 89
imp 13252 229
imp 13248 13253
spec 12878 10500 12879
spec 13254 59 13255
= 51 10500
imp 3103 229
spec 110 51 1250
spec 13258 10500 13259
= 1 10500
refl 10500
law 13262
subst 13261 10500 51 10515 13263
mp 13257 13260 13264
mp 13248 13256 13265
= 13240 148
imp 13267 89
all 13268
imp 13269 89
imp 229 13270
imp 493 13271
= 7862 9191
imp 13273 89
all 13274
imp 13275 89
imp 108 13276
imp 359 13277
all 13278
spec 7877 5 7878
spec 13279 51 13280
spec 13272 1 13281
mp 225 13282 1250
mp 229 13283 1250
mp 13244 13266 13284
intro 13285
intro 13286
gen 13287
gen 13288
mp 237 13239 13289
intro 13290
imp 97 220
spec 175 0 1250
spec 13292 1 13293
mp 97 13294 9978
gen 13295
mp 221 13291 13296
intro 13297
spec 6261 1 6262
spec 9972 5 13299
spec 6649 1 6650
mp 108 13301 1250
mp 187 13302 1250
mp 186 13300 13303
mp 204 13304 1250
mp 6239 6240 13305
intro 13306
dne 13307
intro 13308
intro 13309
gen 13310
gen 13311
mp 215 13298 13312
intro 13313
mp 192 12502 1250
= 562 112
imp 13316 89
all 13317
imp 13318 89
spec 13317 1 1250
+ 561 5
= 13321 1
= 1 133
refl 135
law 13324
subst 13323 135 17 1250 13325
subst 8147 17 135 13326 8154
= 13321 128
+ 51 4817
+ 112 193
+ 127 6
= 1 13331
= 13331 1
+ 112 216
+ 127 8495
= 13335 1
+ 51 113
+ 51 5740
= 13338 216
spec 8732 1 8733
refl 13337
law 13341
subst 13339 113 4817 13340 13342
+ 127 216
+ 51 128
= 13344 13345
spec 8744 51 8745
spec 13346 1 13347
subst 13336 13337 13329 13343 13348
= 13331 128
refl 13330
law 13351
subst 13350 193 216 10988 13352
subst 13333 13334 13329 13349 13353
subst 13332 13330 13329 13354 13352
+ 9135 1
+ 8477 5
= 13357 1
+ 8477 1
= 13359 13345
spec 10380 112 10381
spec 13360 1 13361
subst 13358 13337 13329 13343 13362
= 13321 13
refl 665
law 13365
subst 13364 283 9135 9361 13366
subst 13322 13356 13329 13363 13367
subst 13322 13329 13330 13355 13368
subst 13328 193 5 11740 13369
subst 13322 135 17 13327 13370
mp 9967 13320 13371
intro 13372
mp 13319 1250 13373
intro 13374
gen 13375
mp 196 13315 13376
intro 13377
dne 13378
mp 9970 1250 13379
intro 13380
= 112 113
= 1 9347
refl 10946
law 13384
subst 13383 10946 17 11357 13385
subst 13382 0 1 5445 13386
subst 1258 25 5 1250 13387
mp 37 1250 13388
intro 13389
dne 13390
mp 9970 1250 13391
intro 13392
mp 192 13381 13393
intro 13394
dne 13395
mp 9970 1250 13396
intro 13397
gen 13398
mp 107 1250 13399
intro 13400
dne 13401
intro 13402
intro 13403
gen 13404
gen 13405
mp 211 13314 13406
intro 13407
imp 186 89
= 8 168
imp 13410 89
all 13411
imp 13412 89
imp 13409 13413
all 13414
imp 206 13415
all 13416
imp 97 89
imp 13418 12844
all 13419
ind 206
mp 97 1250 9978
intro 13422
dne 13423
intro 13424
gen 13425
mp 13420 13421 13426
= 25 283
imp 13428 89
all 13429
imp 13430 89
spec 175 1 1250
spec 174 17 13432
imp 12905 363
spec 13434 1 1250
= 562 6
imp 13436 89
all 13437
imp 13438 89
imp 635 13439
spec 175 17 1250
spec 13440 1 13441
mp 121 13442 1250
subst 6258 193 5 11740 13443
mp 9970 1250 13444
intro 13445
mp 272 13435 13446
mp 264 13433 13447
subst 12901 193 5 11740 13448
mp 13431 1250 13449
intro 13450
gen 13451
mp 196 13315 13452
intro 13453
dne 13454
mp 13413 1250 13455
intro 13456
spec 97 6 1250
subst 12827 0 1 5445 13458
mp 13413 1250 13459
intro 13460
mp 192 13457 13461
intro 13462
dne 13463
intro 13464
gen 13465
intro 13466
gen 13467
mp 13417 13427 13468
mp 207 13408 13469
intro 13470
= 193 0
imp 13472 89
= 6 193
imp 13474 89
all 13475
imp 13476 89
imp 13473 13477
imp 198 13478
all 13479
= 0 0
imp 13481 89
= 0 193
imp 13483 89
all 13484
imp 13485 89
imp 13482 13486
ind 198
mp 13481 1250 5125
intro 13489
dne 13490
intro 13491
mp 13487 13488 13492
= 193 193
spec 13475 1 1250
refl 193
law 13496
mp 13494 13495 13497
intro 13498
intro 13499
intro 13500
gen 13501
mp 13480 13493 13502
mp 199 13471 13503
intro 13504
mp 186 13300 1250
spec 110 1 1250
spec 109 5 13507
subst 5449 5 1 1250 5522
mp 5442 13508 13509
mp 204 13506 13510
mp 6239 6240 13511
intro 13512
intro 13513
gen 13514
gen 13515
mp 190 13505 13516
intro 13517
nz 1
law 13519
+ 5 193
= 13521 1264
+ 1 6
= 13523 10974
= 6 0
imp 13524 13525
+ 1 168
= 13527 13
= 168 5
imp 13528 13529
all 13530
spec 46 193 1250
spec 13531 0 13532
spec 13526 5 13533
+ 17 6
= 13535 1
= 1 10946
refl 1264
law 13538
subst 13537 1264 5 1266 13539
subst 10923 5 1264 13540 1250
+ 17 8495
= 13542 1
+ 17 216
= 13544 10933
spec 8585 51 8586
spec 13545 1 13546
subst 13543 9826 10920 10931 13547
= 13535 25
refl 13521
law 13550
subst 13549 193 216 10988 13551
subst 13536 9825 10920 13548 13552
subst 13536 10920 7 10963 13553
subst 13536 7 1264 13541 13554
mp 13522 13534 13555
mp 13472 13520 13556
mp 89 1250 13557
intro 13558
gen 13559
mp 179 1250 13560
intro 13561
dne 13562
intro 13563
gen 13564
mp 182 13518 13565
intro 13566
spec 13183 1 1250
+ 283 5
= 13569 193
= 1 135
refl 25
law 13572
subst 13571 25 5 1250 13573
subst 5449 5 25 13574 5522
= 13569 1
+ 51 42
s 25
s 135
= 1 13579
= 13579 1
+ 42 51
+ 5 112
+ 13583 51
= 13584 1
+ 1 10924
spec 9827 17 9829
+ 1 10942
+ 5 9343
= 13589 8
refl 13588
law 13591
subst 13590 10942 10924 11352 13592
+ 13583 1
= 13594 8583
spec 22 17 4706
spec 13595 51 13596
subst 13585 13588 13586 13593 13597
subst 13585 13586 13577 13587 13598
s 42
= 1 13584
+ 42 0
s 13602
+ 13583 0
s 13604
= 13605 193
add0 42
law 13607
refl 13603
law 13609
subst 13606 13602 42 13608 13610
addS 42 0
law 13612
subst 13585 13603 13600 13611 13613
refl 13582
law 13615
subst 13601 13582 13600 13614 13616
= 13579 193
spec 4818 1 4819
refl 13578
law 13620
subst 13618 25 42 13619 13621
subst 13581 13600 13582 13617 13622
subst 13581 13582 13577 13599 13623
subst 13580 13578 13577 13624 13621
+ 9135 5
= 13626 1
+ 51 135
= 13628 216
refl 10933
law 13630
subst 13629 25 42 13619 13631
= 13356 13337
spec 10380 17 10381
spec 13633 1 13634
subst 13627 10933 13577 13632 13635
= 13569 13
refl 169
law 13638
subst 13637 168 10924 11367 13639
subst 13576 10932 13577 13636 13640
subst 13576 13577 13578 13625 13641
subst 13570 25 5 13575 13642
mp 170 13568 13643
intro 13644
mp 13185 1250 13645
intro 13646
gen 13647
mp 107 1250 13648
intro 13649
dne 13650
intro 13651
gen 13652
gen 13653
mp 176 13567 13654
intro 13655
spec 130 1 1250
+ 113 5
= 13658 18
= 9058 113
= 5740 112
imp 13660 13661
= 5593 8
= 5592 5
imp 13663 13664
all 13665
spec 40 113 1250
spec 13666 17 13667
spec 13662 5 13668
+ 5740 17
= 13670 1
+ 1 13583
+ 133 5
= 1 13673
= 13673 1
+ 17 127
+ 13676 5
= 13677 1
+ 5 4817
spec 32 112 8601
+ 17 5740
= 13681 25
refl 8583
law 13683
subst 13682 113 4817 13340 13684
+ 13676 1
+ 17 128
= 13686 13687
spec 8235 112 8236
spec 13688 1 13689
subst 13678 8583 13679 13685 13690
subst 13678 13679 13672 13680 13691
= 13673 13
spec 8732 5 8733
refl 159
law 13695
subst 13693 135 13583 13694 13696
subst 13675 13594 13672 13692 13697
subst 13674 159 13672 13698 13696
+ 4817 5
+ 5 127
+ 13701 17
= 13702 1
+ 1 135
+ 5 133
= 13705 8
refl 13704
law 13707
subst 13706 135 13583 13694 13708
+ 13701 1
= 13710 8753
spec 22 112 4706
spec 13711 5 13712
subst 13703 13704 13672 13709 13713
= 13670 42
refl 13658
law 13716
subst 13715 113 4817 13340 13717
subst 13671 13700 13672 13714 13718
subst 13671 13672 159 13699 13719
subst 13671 159 18 1250 13720
mp 13659 13669 13721
mp 114 13657 13722
intro 13723
mp 132 1250 13724
intro 13725
gen 13726
mp 162 1250 13727
intro 13728
dne 13729
intro 13730
gen 13731
gen 13732
gen 13733
mp 167 13656 13734
intro 13735
* 364 112
+ 13737 1
= 13738 146
imp 13739 89
all 13740
imp 13741 89
* 512 127
+ 13743 1
= 13744 13737
imp 13745 89
all 13746
imp 13747 89
+ 8966 8838
+ 13737 13749
= 13750 146
spec 13746 13749 1250
+ 8991 64
+ 13743 13753
= 13754 995
= 1 8116
refl 475
law 13757
subst 13756 475 127 1250 13758
subst 7054 127 475 13759 7056
* 8116 5
+ 8991 13761
+ 13743 13762
* 8116 1
= 13763 13764
= 1 5740
refl 113
law 13767
subst 13766 113 17 1250 13768
subst 8147 17 113 13769 8154
= 13763 1
+ 8966 9106
+ 2952 13772
+ 64 13773
* 475 113
* 8116 5740
= 1 13776
= 13776 1
+ 5 364
* 13779 4817
+ 17 512
* 13781 13701
= 13782 1
+ 64 8966
+ 2952 9106
+ 13784 13785
+ 8990 8991
* 127 512
+ 8178 13788
+ 13787 13789
= 13790 1
+ 8966 13785
+ 64 13792
+ 8991 13789
+ 8990 13794
= 13795 9009
+ 8991 8205
+ 8178 10365
= 13797 13798
spec 11411 2952 11412
spec 13799 9106 13800
refl 13793
law 13802
subst 13796 13792 13773 13801 13803
+ 13787 1
+ 8990 10365
= 13805 13806
spec 9126 8966 9127
spec 13807 13785 13808
subst 13791 13793 13774 13804 13809
* 5 4817
* 364 4817
+ 13811 13812
* 17 13701
* 512 13701
+ 13814 13815
= 13816 1
+ 13784 13812
+ 13787 13815
= 13819 13805
= 13815 1
+ 8492 13737
+ 8813 13743
= 13823 1
+ 2952 13737
+ 8178 13743
= 13826 8205
spec 8819 112 8820
refl 13825
law 13829
subst 13827 13737 9106 13828 13830
+ 1 13743
= 13823 13832
refl 13822
law 13834
subst 13833 8492 2952 8821 13835
subst 13824 13825 13785 13831 13836
* 512 8
+ 8813 5446
= 13838 13839
* 519 8
* 519 5
+ 13842 11555
= 13841 13843
all 13844
spec 74 364 1250
spec 13845 1 13846
spec 13840 112 13847
subst 13821 13822 13785 13837 13848
refl 13818
law 13850
subst 13820 13812 13785 13849 13851
+ 1 13815
= 13816 13853
= 13814 1
+ 59 8966
+ 69 8991
= 13857 11231
refl 13856
law 13859
subst 13858 59 64 10425 13860
spec 8345 1 8346
spec 72 112 13862
subst 13855 13856 13784 13861 13863
refl 13813
law 13865
subst 13854 13811 13784 13864 13866
subst 13817 13818 13786 13852 13867
* 13781 1
+ 70 5446
= 13869 13870
* 135 1
+ 238 59
= 13872 13873
all 13874
spec 80 5 1250
spec 13875 364 13876
spec 13871 4817 13877
subst 13783 13813 13786 13868 13878
subst 13783 13786 13774 13810 13879
* 13779 113
* 13781 5740
= 13882 13869
refl 13881
law 13884
subst 13883 113 4817 13340 13885
* 1 5740
= 13776 13887
spec 8439 5 8440
refl 13775
law 13890
subst 13888 475 13779 13889 13891
subst 13778 13881 13780 13886 13892
subst 13778 13780 13774 13880 13893
subst 13777 13775 13774 13894 13891
+ 2952 8966
+ 64 13896
+ 9106 13897
+ 8178 8991
+ 8990 13899
+ 13788 13900
= 13901 1
+ 9106 13896
+ 64 13903
+ 13788 13899
+ 8990 13905
= 13906 9009
= 13905 1
+ 9106 8966
+ 2952 13909
+ 13788 8991
+ 8178 13911
= 13912 8205
+ 13788 1
+ 1 13788
= 13914 13915
spec 15 9106 1250
spec 13916 8966 13917
refl 13910
law 13919
subst 13913 13909 13772 13918 13920
+ 13788 8205
+ 8178 13914
= 13922 13923
* 364 519
+ 13925 8
+ 13925 1
+ 5 13927
= 13926 13928
all 13929
spec 34 9106 1250
spec 13930 2952 13931
spec 13924 8966 13932
subst 13908 13910 13773 13921 13933
refl 13904
law 13935
subst 13907 13903 13773 13934 13936
+ 13788 9009
+ 8990 13914
= 13938 13939
spec 13930 64 13931
spec 13940 13896 13941
subst 13902 13904 13774 13937 13942
* 475 1
+ 8966 13944
+ 9106 13945
+ 13788 13762
= 13947 13914
= 13762 1
+ 64 2952
+ 8966 13950
+ 8990 8178
+ 8991 13952
= 13953 1
+ 8966 2952
+ 64 13955
+ 8991 8178
+ 8990 13957
= 13958 9009
spec 11232 2952 11233
refl 13956
law 13961
subst 13959 13955 13896 13960 13962
+ 8991 9009
= 13964 13806
spec 11411 64 11412
spec 13965 2952 13966
subst 13954 13956 13897 13963 13967
= 13762 10365
= 13761 1
* 13779 1
* 13781 5
= 13972 1
+ 59 8492
+ 69 8813
= 13975 1
+ 64 8492
+ 8990 8813
= 13978 9009
refl 13977
law 13980
subst 13979 8492 2952 8821 13981
= 13975 8825
refl 13974
law 13984
subst 13983 59 64 10425 13985
subst 13976 13977 13950 13982 13986
spec 13871 1 13877
subst 13973 13974 13950 13987 13988
= 13761 64
refl 13944
law 13991
subst 13990 475 13779 13889 13992
subst 13970 13971 13950 13989 13993
refl 13945
law 13995
subst 13969 13944 13950 13994 13996
subst 13949 13951 13897 13968 13997
refl 13946
law 13999
subst 13948 13945 13897 13998 14000
+ 1 13762
= 13763 14002
+ 13737 13945
refl 14004
law 14005
subst 14003 13737 9106 13828 14006
subst 13771 13946 13898 14001 14007
subst 13771 13898 13774 13943 14008
subst 13771 13774 13775 13895 14009
subst 13765 113 17 13770 14010
subst 13755 475 127 13760 14011
mp 13751 13752 14012
intro 14013
mp 13748 1250 14014
intro 14015
gen 14016
mp 116 1250 14017
intro 14018
dne 14019
mp 13742 1250 14020
intro 14021
gen 14022
mp 131 1250 14023
intro 14024
dne 14025
intro 14026
intro 14027
gen 14028
gen 14029
gen 14030
gen 14031
mp 158 13736 14032
intro 14033
+ 364 112
+ 14035 1
= 14036 133
imp 14037 89
all 14038
imp 14039 89
+ 512 127
+ 14041 1
= 14042 14035
imp 14043 89
all 14044
imp 14045 89
+ 14035 8
= 14047 133
spec 14044 8 1250
+ 14041 18
= 14050 4817
+ 8116 1
= 14050 14052
= 14050 1
+ 112 364
+ 5 14055
+ 1 14056
+ 475 113
+ 8116 5740
= 1 14059
= 14059 1
+ 13779 4817
+ 13781 13701
= 14063 1
+ 1 14055
+ 5 14065
spec 32 14055 8601
+ 364 4817
+ 5 14068
+ 512 13701
+ 17 14070
= 14071 25
= 14070 1
+ 1 14035
+ 5 14041
= 14075 8
spec 8439 112 8440
refl 14074
law 14078
subst 14076 14035 14055 14077 14079
+ 512 8
+ 5 2967
= 14081 14082
+ 519 8
+ 5 5678
= 14084 14085
all 14086
spec 34 364 1250
spec 14087 1 14088
spec 14083 112 14089
subst 14073 14074 14065 14080 14090
refl 14069
law 14092
subst 14072 14068 14065 14091 14093
+ 13781 1
+ 17 2967
= 14095 14096
spec 8235 364 8236
spec 14097 4817 14098
subst 14064 14069 14066 14094 14099
subst 14064 14066 14057 14067 14100
+ 13779 113
+ 13781 5740
= 14103 14095
refl 14102
law 14105
subst 14104 113 4817 13340 14106
+ 1 5740
= 14059 14108
refl 14058
law 14110
subst 14109 475 13779 13889 14111
subst 14061 14102 14062 14107 14112
subst 14061 14062 14057 14101 14113
subst 14060 14058 14057 14114 14111
+ 14055 13
+ 127 512
+ 14117 8286
= 14118 1
+ 1 13779
+ 112 14120
+ 5 13781
+ 127 14122
= 14123 1
+ 112 13779
+ 1 14125
+ 127 13781
+ 5 14127
= 14128 8
+ 127 25
= 14130 13687
spec 8744 5 8745
spec 14131 364 14132
refl 14126
law 14134
subst 14129 14125 14056 14133 14135
spec 8754 13779 8755
subst 14124 14126 14057 14136 14137
+ 364 13
+ 112 14139
+ 512 8286
+ 127 14141
= 14142 128
= 14141 1
+ 1 475
+ 5 8116
= 14146 8
refl 14145
law 14148
subst 14147 475 13779 13889 14149
spec 14083 5 14089
subst 14144 14145 14120 14150 14151
refl 14140
law 14153
subst 14143 14139 14120 14152 14154
+ 14117 1
+ 127 2967
= 14156 14157
+ 475 1
= 14159 8741
all 14160
spec 23 112 1250
spec 14161 364 14162
spec 14158 13 14163
subst 14119 14140 14121 14155 14164
subst 14119 14121 14057 14138 14165
+ 14055 8
+ 14117 18
= 14168 14156
refl 14167
law 14170
subst 14169 8 13 8543 14171
+ 1 18
= 14050 14173
refl 14047
law 14175
subst 14174 14035 14055 14077 14176
subst 14054 14167 14116 14172 14177
subst 14054 14116 14057 14166 14178
subst 14054 14057 14058 14115 14179
subst 14053 113 17 13770 14180
subst 14051 475 127 13760 14181
mp 14048 14049 14182
intro 14183
mp 14046 1250 14184
intro 14185
gen 14186
mp 116 1250 14187
intro 14188
dne 14189
mp 14040 1250 14190
intro 14191
gen 14192
mp 131 1250 14193
intro 14194
dne 14195
intro 14196
intro 14197
gen 14198
gen 14199
gen 14200
gen 14201
mp 145 14034 14202
intro 14203
= 8752 17
spec 13098 8 1250
+ 364 18
= 14207 1
= 14207 13
= 1 5592
subst 14210 5740 112 1250 5747
subst 4517 112 5740 14211 4669
+ 1 13701
+ 5592 5
= 1 14214
= 14214 1
+ 5950 5
= 14217 1
+ 5 7088
spec 32 127 8601
+ 17 475
= 14221 25
spec 8508 1 8509
refl 8753
law 14224
subst 14222 128 7088 14223 14225
+ 5950 1
+ 17 5486
= 14227 14228
spec 8235 127 8236
spec 14229 1 14230
subst 14218 8753 14219 14226 14231
subst 14218 14219 14213 14220 14232
= 14214 13
spec 8508 5 8509
refl 9058
law 14236
subst 14234 5740 13701 14235 14237
subst 14216 13710 14213 14233 14238
subst 14215 9058 14213 14239 14237
+ 127 13
+ 364 8286
= 14242 1
+ 5 5592
= 14244 8
refl 14108
law 14246
subst 14245 5740 13701 14235 14247
all 14083
spec 34 127 1250
spec 14249 1 14250
spec 8743 5 14251
subst 14243 14108 14213 14248 14252
= 14207 5486
refl 8752
law 14255
subst 14254 8 13 8543 14256
subst 14208 14241 14213 14253 14257
subst 14208 14213 9058 14240 14258
subst 14209 5740 112 14212 14259
subst 14208 113 17 13770 14260
mp 14205 14206 14261
intro 14262
mp 13100 1250 14263
intro 14264
gen 14265
mp 116 1250 14266
intro 14267
dne 14268
mp 7797 1250 14269
intro 14270
gen 14271
mp 116 1250 14272
intro 14273
dne 14274
intro 14275
intro 14276
gen 14277
gen 14278
gen 14279
mp 126 14204 14280
intro 14281
= 1264 1
spec 106 0 1250
= 10946 1
subst 14285 5 1 1250 1266
mp 14283 14284 14286
intro 14287
intro 14288
gen 14289
gen 14290
mp 111 14282 14291
intro 14292
= 10969 193
spec 100 51 1250
= 1 6
subst 14296 193 216 10988 13497
subst 10973 216 193 14297 10971
mp 14294 14295 14298
intro 14299
gen 14300
mp 103 14293 14301
intro 14302
spec 95 1 1250
spec 3 1 1250
mp 3 14304 14305
intro 14306
gen 14307
mp 98 14303 14308
intro 14309
= 10974 1
spec 90 0 1250
mp 14311 14312 10978
intro 14313
gen 14314
mp 93 14310 14315
intro 14316
* 69 193
* 5 193
* 17 14319
= 14318 14320
imp 84 14321
all 14322
* 59 0
* 5 1259
= 14324 14325
ind 84
* 69 0
= 14328 1
* 17 0
= 14330 70
= 1 1261
refl 1259
law 14333
subst 14332 1259 0 1269 14334
refl 1261
law 14336
subst 14331 0 1259 14335 14337
= 1 14330
mul0 5
law 14340
subst 14339 1261 0 14341 14337
subst 3192 1261 14325 14338 14342
mul0 59
law 14344
subst 14329 0 14325 14343 14345
mp 14326 14327 14346
* 348 6
= 14348 1
+ 82 69
* 348 5
+ 14351 348
= 14352 1
+ 83 69
+ 11662 348
= 14355 1
+ 59 5
* 17 14357
+ 69 17
* 112 14359
= 14360 238
* 17 6
= 1 14362
mulS 5 1
law 14364
refl 14319
law 14366
subst 14363 14319 14357 14365 14367
refl 14358
law 14369
subst 14361 14357 14319 14368 14370
= 1 14360
+ 69 1
* 112 14373
+ 11662 238
= 14374 14375
spec 9194 59 9195
spec 14376 5 14377
subst 14372 14358 14354 14378 14370
subst 14356 14358 14320 14371 14379
= 14352 10725
refl 14350
law 14382
subst 14381 82 83 1250 14383
subst 14353 14354 14320 14380 14384
mulS 69 1
law 14386
subst 14349 14350 14320 14385 14387
intro 14388
gen 14389
mp 14323 14347 14390
gen 14391
gen 14392
mp 87 14317 14393
intro 14394
+ 112 17
* 14396 5
= 14397 1
* 1 18
* 5 14396
= 14400 1
+ 10333 64
+ 8966 8990
= 14403 1
+ 70 64
+ 148 8990
+ 148 1
= 14406 14407
spec 66 1 1250
spec 65 5 14409
refl 14405
law 14411
subst 14408 64 59 14410 14412
+ 1 8990
= 14403 14414
spec 65 17 14409
refl 14402
law 14417
subst 14415 10333 70 14416 14418
subst 14404 14405 77 14413 14419
* 5 113
+ 8966 59
= 14421 14422
spec 73 17 8382
spec 14423 5 14424
subst 14401 14402 77 14420 14425
* 14396 1
* 1 14396
= 14427 14428
spec 66 18 1250
spec 14429 1 14430
subst 14398 14399 77 14426 14431
gen 14432
gen 14433
gen 14434
mp 81 14395 14435
intro 14436
* 17 13521
* 17 193
+ 69 14439
= 14438 14440
imp 72 14441
all 14442
* 5 10974
+ 59 1261
= 14444 14445
ind 72
* 17 1264
= 14448 1
= 69 1
+ 59 0
+ 69 0
= 14452 14373
refl 14451
law 14454
subst 14453 0 1261 14342 14455
= 1 14452
add0 59
law 14458
subst 14457 14451 59 14459 14455
subst 14450 14451 14445 14456 14460
= 14448 70
refl 14444
law 14463
subst 14462 10974 1 10978 14464
subst 14449 59 14445 14461 14465
mp 14446 14447 14466
* 112 13535
= 14468 1
* 17 9
s 18
* 112 14471
= 14472 1
+ 68 17
* 112 18
+ 14475 112
= 14476 1
+ 71 17
+ 348 148
+ 14479 112
= 14480 1
+ 70 17
+ 69 14482
+ 148 112
+ 348 14484
+ 348 1
= 14485 14486
* 112 6
= 1 14488
mulS 17 1
law 14490
refl 14439
law 14492
subst 14489 14439 14482 14491 14493
refl 14483
law 14495
subst 14487 14482 14439 14494 14496
+ 14479 1
+ 348 14407
= 14498 14499
+ 8961 5
+ 14501 1
+ 8961 8
= 14502 14503
all 14504
spec 23 69 1250
spec 14505 70 14506
spec 14500 17 14507
subst 14481 14483 14440 14497 14508
= 14476 4817
refl 14474
law 14511
subst 14510 68 71 1250 14512
subst 14477 14478 14440 14509 14513
mulS 17 8
law 14515
subst 14473 14474 14440 14514 14516
= 14468 238
addS 5 1
law 14519
refl 14438
law 14521
subst 14518 13521 9 14520 14522
subst 14469 14470 14440 14517 14523
intro 14524
gen 14525
mp 14443 14467 14526
gen 14527
gen 14528
mp 75 14437 14529
intro 14530
= 14319 12527
imp 65 14532
all 14533
= 1259 48
ind 65
= 1261 1
* 0 5
= 1 14538
spec 49 1 1250
refl 48
law 14541
subst 14539 48 0 14540 14542
subst 14537 0 48 14543 1269
mp 14535 14536 14544
= 14362 1
= 14359 1
+ 64 5
* 6 17
= 1 14549
spec 62 1 1250
spec 61 5 14551
refl 12527
law 14553
subst 14550 12527 14548 14552 14554
= 14359 42
refl 14357
law 14557
subst 14556 59 64 1250 14558
subst 14547 14548 12527 14555 14559
subst 14546 14357 12527 14560 14365
intro 14561
gen 14562
mp 14534 14545 14563
gen 14564
mp 67 14531 14565
intro 14566
* 6 193
+ 14319 193
= 14568 14569
imp 61 14570
all 14571
+ 1259 0
= 12651 14573
ind 61
= 12655 1
+ 1261 0
= 1 14577
add0 1259
law 14579
refl 14573
law 14581
subst 14578 14573 1259 14580 14582
subst 3192 1259 14573 14583 14335
subst 14576 0 14573 14584 12659
mp 14574 14575 14585
* 168 6
= 14587 1
+ 11196 168
= 14589 1
+ 60 6
+ 69 5
+ 14592 168
= 14593 1
+ 60 5
s 14595
+ 14592 17
s 14597
= 14598 1
+ 14357 1
s 14600
+ 14359 5
s 14602
= 14603 1
+ 14357 193
+ 14359 6
= 14606 13523
refl 14605
law 14608
subst 14607 14357 14319 14368 14609
= 1 14606
addS 14357 1
law 14612
subst 14611 14605 14601 14613 14609
subst 14604 14605 14569 14610 14614
= 14598 193
+ 14592 1
+ 14373 5
= 14617 14618
+ 445 1
+ 14486 5
= 14620 14621
all 14622
spec 29 59 1250
spec 14623 1 14624
spec 14619 5 14625
refl 14596
law 14627
subst 14616 14595 14600 14626 14628
subst 14599 14601 14569 14615 14629
addS 60 5
law 14631
subst 14594 14596 14569 14630 14632
= 14589 13527
subst 14634 58 60 1250 12781
subst 14590 14591 14569 14633 14635
mulS 6 1
law 14637
subst 14588 12779 14569 14636 14638
intro 14639
gen 14640
mp 14572 14586 14641
gen 14642
mp 63 14567 14643
intro 14644
* 51 193
= 14646 193
imp 56 14647
all 14648
* 51 0
= 14650 0
ind 56
mul0 51
law 14653
mp 14651 14652 14654
* 51 6
= 14656 1
+ 55 51
+ 8802 51
= 14659 1
+ 55 0
s 14661
+ 8802 0
s 14663
= 14664 1
s 55
s 8802
= 14667 193
refl 14666
law 14669
subst 14668 55 1 1250 14670
= 14664 193
add0 55
law 14673
refl 14662
law 14675
subst 14672 14661 55 14674 14676
subst 14665 14666 193 14671 14677
addS 55 0
law 14679
subst 14660 14662 193 14678 14680
mulS 51 1
law 14682
subst 14657 14658 193 14681 14683
intro 14684
gen 14685
mp 14649 14655 14686
mp 57 14645 14687
intro 14688
= 8328 1
+ 1259 1
+ 1261 5
= 14692 1
= 14692 13
refl 14691
law 14695
subst 14694 1259 0 1269 14696
subst 14693 2 1 14305 14697
mulS 1 0
law 14699
subst 14690 14691 1 14698 14700
gen 14701
mp 54 14689 14702
intro 14703
* 0 193
= 14705 0
imp 49 14706
all 14707
* 0 0
= 14709 0
ind 49
mul0 0
law 14712
mp 14710 14711 14713
* 0 6
= 14715 1
+ 48 0
+ 14538 0
= 14718 1
add0 48
law 14720
subst 14719 48 0 1250 14721
mulS 0 1
law 14723
subst 14716 14717 0 14722 14724
intro 14725
gen 14726
mp 14708 14714 14727
mp 50 14704 14728
intro 14729
= 113 25
imp 14731 7085
= 128 8
= 127 5
imp 14733 14734
all 14735
spec 40 17 1250
spec 14736 5 14737
spec 14732 1 14738
= 135 1
= 13583 1
spec 14 5 10970
subst 14741 13 8 14742 1250
subst 14740 42 8 14743 13619
mp 36 14739 14744
intro 14745
gen 14746
gen 14747
gen 14748
mp 47 14730 14749
intro 14750
+ 17 193
= 14752 13521
imp 14753 37
imp 38 14754
all 14755
= 1264 10974
imp 14757 104
ind 38
subst 14285 10974 1 10978 1250
subst 6646 1264 1 14760 13540
intro 14761
mp 14758 14759 14762
= 13578 9
inj 25 8
law 14765
+ 112 6
= 14767 1
subst 14768 13521 9 14520 1250
= 1 14767
addS 17 1
law 14771
refl 14752
law 14773
subst 14770 14752 13578 14772 14774
subst 13581 14752 9 14769 14775
mp 14764 14766 14776
mp 36 1250 14777
intro 14778
intro 14779
gen 14780
mp 14756 14763 14781
gen 14782
gen 14783
mp 41 14751 14784
intro 14785
+ 112 18
= 14787 1
+ 14396 5
= 14789 1
+ 8286 1
+ 17 112
+ 14792 1
= 14793 9036
spec 8235 17 8236
spec 14794 1 14795
= 14789 13
spec 4818 5 4819
refl 19
law 14799
subst 14797 18 8286 14798 14800
subst 14790 14791 31 14796 14801
= 1 14789
+ 14396 1
= 14804 9035
spec 9060 5 9061
spec 14805 1 14806
subst 14803 19 20 14807 14800
subst 14788 19 31 14802 14808
gen 14809
gen 14810
gen 14811
mp 35 14786 14812
intro 14813
+ 17 13
+ 135 17
= 1 14816
spec 9060 1 9061
spec 8234 5 14818
refl 26
law 14820
subst 14817 26 14815 14819 14821
= 14787 113
refl 20
law 14824
subst 14823 8 13 8543 14825
subst 14788 14815 26 14822 14826
subst 14790 20 26 14827 14807
gen 14828
gen 14829
gen 14830
mp 30 14814 14831
intro 14832
+ 18 193
+ 17 13521
= 14834 14835
imp 21 14836
all 14837
+ 8 0
+ 5 10974
= 14839 14840
ind 21
+ 18 0
= 14843 1
= 18 25
= 1 1264
refl 10974
law 14847
subst 14846 10974 1 10978 14848
refl 8
law 14850
subst 14845 1 10974 14849 14851
add0 8
law 14853
subst 14844 8 14840 14852 14854
mp 14841 14842 14855
+ 14396 6
= 14857 1
s 19
s 14789
= 14860 1
s 20
s 14787
= 14863 1
+ 17 9
+ 112 14471
= 14866 113
= 1 13535
subst 14868 13521 9 14520 13551
refl 14865
law 14870
subst 14867 9 13521 14869 14871
= 1 14866
addS 17 8
law 14874
subst 14873 14865 14862 14875 14871
subst 14864 14865 14835 14872 14876
= 14860 193
refl 14859
law 14879
subst 14878 19 20 1250 14880
subst 14861 14862 14835 14877 14881
addS 18 1
law 14883
subst 14858 14859 14835 14882 14884
intro 14885
gen 14886
mp 14838 14856 14887
gen 14888
gen 14889
mp 24 14833 14890
intro 14891
= 13521 10915
imp 14 14893
all 14894
= 10974 2
ind 14
+ 0 5
= 1 14898
refl 2
law 14900
subst 14899 2 1 14305 14901
subst 14283 1 2 14902 10978
mp 14896 14897 14903
= 14471 1
s 13
= 1 10918
spec 11 1 1250
spec 10 5 14908
subst 14907 10915 14906 14909 10990
= 14471 193
refl 9
law 14912
subst 14911 8 13 1250 14913
subst 14905 14906 10915 14910 14914
subst 13536 9 10915 14915 14520
intro 14916
gen 14917
mp 14895 14904 14918
gen 14919
mp 16 14892 14920
intro 14921
+ 6 193
s 13521
= 14923 14924
imp 10 14925
all 14926
+ 193 0
= 14928 10975
ind 10
+ 6 0
= 14931 1
subst 13474 1 10974 14849 13497
add0 193
law 14934
subst 14932 193 10975 14933 14935
mp 14929 14930 14936
+ 168 6
= 14938 1
s 7
s 10921
= 14941 1
s 9
s 14471
= 14944 193
refl 14943
law 14946
subst 14945 9 13521 14869 14947
= 14941 193
refl 14940
law 14950
subst 14949 7 9 1250 14951
subst 14942 14943 14924 14948 14952
addS 6 1
law 14954
subst 14939 14940 14924 14953 14955
intro 14956
gen 14957
mp 14927 14937 14958
gen 14959
mp 12 14922 14960
intro 14961
+ 0 193
= 14963 193
imp 3 14964
all 14965
= 5527 0
ind 3
mp 14967 14968 5529
+ 0 6
= 14970 1
s 2
s 14898
= 14973 193
refl 14972
law 14975
subst 14974 2 1 1250 14976
addS 0 1
law 14978
subst 14971 14972 193 14977 14979
intro 14980
gen 14981
mp 14966 14969 14982
mp 4 14962 14983"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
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
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((n7 = 0) → (((((∀ n8 : Nat, ((((Nat.succ (n7 + (n3 * n6))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n7 + (n3 * n6)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (n4 = 0))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n11) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n11) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n11) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n11) * n5))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (n15 + (n7 * n12))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) + (n15 + (n7 * n12)))) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ (n15 + (n7 * n13))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n15 + (n7 * n13)))) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 * n7)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) → False)) → False) → (((∀ n16 : Nat, ((n4 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + (n14 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → (n8 = n9))))))))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n7 = 0) ∧ ((∃ n8 : Nat, (((Nat.succ (n7 + (n3 * n6))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n7 + (n3 * n6)))))))))))) → (n4 = 0))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n10)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n11) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n11) * n1))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n11) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ n11) * n3))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n11) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n11) * n5))) + n14)))) → (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (n15 + (n7 * n12))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n1))) + (n15 + (n7 * n12)))))) ∧ (((∃ n16 : Nat, (((Nat.succ (n15 + (n7 * n13))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n3))) + (n15 + (n7 * n13)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 * n7)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n5)))) ∧ (∃ n16 : Nat, (n4 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n5))) + (n14 * n7)))))))))))))))) → (n8 = n9))))))))))))))))))))) :=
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
