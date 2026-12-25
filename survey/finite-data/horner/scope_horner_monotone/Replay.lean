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
* 83 40
s 85
= 84 86
imp 87 10
all 88
imp 89 10
v n9
* 2 86
+ 92 82
= 91 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 90 98
imp 99 10
* 83 26
s 101
= 84 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 82
= 33 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
v n5
s 116
* 117 40
s 118
= 25 119
imp 120 10
all 121
imp 122 10
* 2 119
+ 124 14
= 91 125
imp 126 10
all 127
imp 128 10
imp 129 10
imp 123 130
imp 131 10
* 117 26
s 133
= 32 134
imp 135 10
all 136
imp 137 10
* 2 134
+ 139 6
= 33 140
imp 141 10
all 142
imp 143 10
imp 144 10
imp 138 145
imp 146 10
= 3 40
imp 148 10
all 149
imp 150 10
v n11
* 1 152
s 153
= 25 154
imp 155 10
all 156
imp 157 10
v n12
* 2 154
+ 160 14
= 159 161
imp 162 10
all 163
imp 164 10
imp 165 10
imp 158 166
imp 167 10
* 1 91
s 169
= 32 170
imp 171 10
all 172
imp 173 10
v n10
* 2 170
+ 176 6
= 175 177
imp 178 10
all 179
imp 180 10
imp 181 10
imp 174 182
imp 183 10
* 40 0
+ 6 185
s 186
+ 187 2
s 5
* 189 159
s 190
= 188 191
imp 192 10
all 193
imp 194 10
v n13
* 2 191
+ 197 186
= 196 198
imp 199 10
all 200
imp 201 10
imp 202 10
imp 195 203
imp 204 10
* 33 14
+ 6 206
s 207
+ 208 2
* 189 175
s 210
= 209 211
imp 212 10
all 213
imp 214 10
* 2 211
+ 216 207
= 152 217
imp 218 10
all 219
imp 220 10
imp 221 10
imp 215 222
imp 223 10
imp 224 10
imp 205 225
imp 226 10
imp 227 10
all 228
imp 229 10
imp 184 230
imp 168 231
imp 151 232
all 233
all 234
all 235
+ 4 2
= 237 0
imp 238 10
all 239
imp 240 10
+ 14 2
= 242 6
imp 243 10
all 244
imp 245 10
imp 241 246
imp 236 247
imp 147 248
imp 132 249
imp 115 250
imp 100 251
all 252
all 253
all 254
all 255
all 256
all 257
all 258
all 259
all 260
imp 261 10
imp 81 262
imp 263 10"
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
* 51 690
s 717
= 216 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 0
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
* 51 512
s 733
= 216 734
imp 735 89
all 736
imp 737 89
* 1 734
+ 739 0
= 519 740
imp 741 89
all 742
imp 743 89
imp 744 89
imp 738 745
imp 746 89
* 563 690
s 748
= 169 749
imp 750 89
all 751
imp 752 89
* 1 749
+ 754 17
= 723 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 753 760
imp 761 89
* 563 512
s 763
= 7 764
imp 765 89
all 766
imp 767 89
* 1 764
+ 769 5
= 519 770
imp 771 89
all 772
imp 773 89
imp 774 89
imp 768 775
imp 776 89
= 665 690
imp 778 89
all 779
imp 780 89
v n11
* 283 782
s 783
= 169 784
imp 785 89
all 786
imp 787 89
v n12
* 1 784
+ 790 17
= 789 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 788 796
imp 797 89
* 283 723
s 799
= 7 800
imp 801 89
all 802
imp 803 89
v n10
* 1 800
+ 806 5
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 804 812
imp 813 89
* 690 112
+ 5 815
s 816
+ 817 1
s 561
* 819 789
s 820
= 818 821
imp 822 89
all 823
imp 824 89
v n13
* 1 821
+ 827 816
= 826 828
imp 829 89
all 830
imp 831 89
imp 832 89
imp 825 833
imp 834 89
* 519 17
+ 5 836
s 837
+ 838 1
* 819 805
s 840
= 839 841
imp 842 89
all 843
imp 844 89
* 1 841
+ 846 837
= 782 847
imp 848 89
all 849
imp 850 89
imp 851 89
imp 845 852
imp 853 89
imp 854 89
imp 835 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 814 860
imp 798 861
imp 781 862
all 863
all 864
all 865
imp 132 108
imp 866 867
imp 777 868
imp 762 869
imp 747 870
imp 732 871
all 872
all 873
all 874
all 875
all 876
all 877
all 878
all 879
all 880
hyp
mp 716 882 882
mp 881 883 882
intro 884
intro 885
= 8 512
imp 887 89
all 888
imp 889 89
imp 814 108
imp 798 891
all 892
all 893
imp 890 894
all 895
s 512
* 897 723
s 898
= 665 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 112
= 805 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
* 897 519
s 913
= 7 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 5
= 690 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 927 121
imp 912 928
s 519
* 930 805
s 931
= 169 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 17
= 782 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
* 930 690
s 946
= 7 947
imp 948 89
all 949
imp 950 89
* 1 947
+ 952 5
= 723 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 951 958
imp 959 89
imp 960 108
imp 945 961
all 962
+ 364 1
= 964 364
imp 965 89
all 966
imp 967 89
spec 895 127 882
spec 92 127 882
mp 968 969 970
spec 963 5 971
spec 929 1 972
mp 762 973 882
mp 777 974 882
intro 975
= 7 512
imp 977 89
all 978
imp 979 89
s 283
* 981 782
s 982
= 169 983
imp 984 89
all 985
imp 986 89
* 1 983
+ 988 17
= 789 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 987 994
imp 995 89
* 981 723
s 997
= 7 998
imp 999 89
all 1000
imp 1001 89
* 1 998
+ 1003 5
= 805 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1002 1009
imp 1010 89
imp 1011 108
imp 996 1012
all 1013
all 1014
imp 980 1015
imp 895 1016
all 1017
= 2 364
imp 1019 89
all 1020
imp 1021 89
* 51 805
s 1023
= 169 1024
imp 1025 89
all 1026
imp 1027 89
* 1 1024
+ 1029 17
= 782 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1028 1035
imp 1036 89
= 7 718
imp 1038 89
all 1039
imp 1040 89
+ 724 5
= 723 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1041 1047
imp 1048 89
imp 1049 108
imp 1037 1050
all 1051
all 1052
imp 1022 1053
ind 895
* 51 723
s 1056
= 216 1057
imp 1058 89
all 1059
imp 1060 89
* 1 1057
+ 1062 0
= 805 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
= 7 1057
imp 1071 89
all 1072
imp 1073 89
+ 1062 5
= 805 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
= 0 1
imp 1082 1083
imp 1070 1084
= 7 1024
imp 1086 89
all 1087
imp 1088 89
+ 1029 5
= 782 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1089 1095
imp 1096 89
imp 1097 104
imp 1037 1098
all 1099
= 7 784
imp 1101 89
all 1102
imp 1103 89
+ 790 5
= 789 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1104 1110
imp 1111 89
imp 1112 104
imp 798 1113
all 1114
all 1115
= 826 462
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 460 1121
imp 1122 89
= 826 617
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 616 1128
imp 1129 89
imp 1130 104
imp 1123 1131
all 1132
all 1133
all 1134
spec 630 690 882
spec 1135 519 1136
spec 1116 0 1137
spec 1100 0 1138
spec 1085 1 1139
mp 732 1140 882
mp 1049 1141 882
= 8 0
imp 1143 89
all 1144
imp 1145 89
= 216 1024
imp 1147 89
all 1148
imp 1149 89
+ 1029 0
= 782 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1150 1156
imp 1157 89
* 51 782
s 1159
= 216 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 0
= 789 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
= 7 1160
imp 1174 89
all 1175
imp 1176 89
+ 1165 5
= 789 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1177 1183
imp 1184 89
imp 1185 1083
imp 1173 1186
* 51 789
s 1188
= 169 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 17
= 826 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
= 7 1189
imp 1203 89
all 1204
imp 1205 89
+ 1194 5
= 826 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1206 1212
imp 1213 89
imp 1214 104
imp 1202 1215
all 1216
* 283 826
s 1218
= 169 1219
imp 1220 89
all 1221
imp 1222 89
v n14
* 1 1219
+ 1225 17
= 1224 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1223 1231
imp 1232 89
= 7 1219
imp 1234 89
all 1235
imp 1236 89
+ 1225 5
= 1224 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1237 1243
imp 1244 89
imp 1245 104
imp 1233 1246
all 1247
all 1248
v n15
= 1250 462
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 460 1255
imp 1256 89
= 1250 617
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 616 1262
imp 1263 89
imp 1264 104
imp 1257 1265
all 1266
all 1267
all 1268
spec 630 805 882
spec 1269 723 1270
spec 1249 0 1271
spec 1217 0 1272
spec 1187 5 1273
mp 1158 1274 882
mp 1037 1275 882
spec 92 0 882
subst 1146 0 5 1276 1277
subst 121 0 1 1142 1278
intro 1279
intro 1280
gen 1281
gen 1282
intro 1283
mp 1054 1055 1284
* 561 789
s 1286
= 7 1287
imp 1288 89
all 1289
imp 1290 89
* 1 1287
+ 1292 5
= 826 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1291 1298
imp 1299 89
imp 1300 89
all 1301
* 168 826
s 1303
= 7 1304
imp 1305 89
all 1306
imp 1307 89
* 1 1304
+ 1309 5
= 1224 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1308 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 1250 318
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 307 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
all 1330
spec 335 782 882
spec 1331 805 1332
spec 1320 17 1333
* 563 782
s 1335
= 7 1336
imp 1337 89
all 1338
imp 1339 89
* 1 1336
+ 1341 5
= 789 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1340 1347
imp 1348 89
imp 1349 89
all 1350
* 168 789
s 1352
= 7 1353
imp 1354 89
all 1355
imp 1356 89
* 1 1353
+ 1358 5
= 826 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1357 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
= 1224 318
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 307 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
all 1379
spec 335 805 882
spec 1380 723 1381
spec 1369 112 1382
* 805 112
+ 5 1384
s 1385
+ 1386 1
s 897
* 1388 1224
s 1389
= 1387 1390
imp 1391 89
all 1392
imp 1393 89
* 1 1390
+ 1395 1385
= 1250 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1394 1401
imp 1402 89
* 723 17
+ 5 1404
s 1405
+ 1406 1
* 1388 789
s 1408
= 1407 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 1405
= 826 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1422 89
imp 1403 1423
imp 1424 89
imp 1425 89
all 1426
* 563 826
s 1428
= 169 1429
imp 1430 89
all 1431
imp 1432 89
* 1 1429
+ 1434 17
= 1224 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1433 1440
imp 1441 89
+ 563 1
= 1443 805
imp 1444 89
all 1445
imp 1446 89
+ 897 1
= 1448 782
imp 1449 89
all 1450
imp 1451 89
* 897 1224
s 1453
= 665 1454
imp 1455 89
all 1456
imp 1457 89
* 1 1454
+ 1459 112
= 1250 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1458 1465
imp 1466 89
* 897 789
s 1468
= 7 1469
imp 1470 89
all 1471
imp 1472 89
* 1 1469
+ 1474 5
= 826 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1473 1480
imp 1481 89
* 782 127
+ 5 1483
s 1484
+ 1485 1
s 930
* 1487 1250
s 1488
= 1486 1489
imp 1490 89
all 1491
imp 1492 89
v n16
* 1 1489
+ 1495 1484
= 1494 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1493 1501
imp 1502 89
* 805 17
+ 5 1504
s 1505
+ 1506 1
* 1487 826
s 1508
= 1507 1509
imp 1510 89
all 1511
imp 1512 89
* 1 1509
+ 1514 1505
= 1224 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1513 1520
imp 1521 89
imp 1522 89
imp 1503 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1482 1528
imp 1467 1529
imp 1452 1530
+ 930 1
= 1532 789
imp 1533 89
all 1534
imp 1535 89
* 930 1250
s 1537
= 169 1538
imp 1539 89
all 1540
imp 1541 89
* 1 1538
+ 1543 17
= 1494 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
* 930 826
s 1552
= 7 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 5
= 1224 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
* 789 112
+ 5 1567
s 1568
+ 1569 1
s 690
s 1571
* 1572 1494
s 1573
= 1570 1574
imp 1575 89
all 1576
imp 1577 89
v n17
* 1 1574
+ 1580 1568
= 1579 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1578 1586
imp 1587 89
* 782 17
+ 5 1589
s 1590
+ 1591 1
* 1572 1224
s 1593
= 1592 1594
imp 1595 89
all 1596
imp 1597 89
* 1 1594
+ 1599 1590
= 1250 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1598 1605
imp 1606 89
imp 1607 89
imp 1588 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1566 1613
imp 1551 1614
imp 1536 1615
all 1616
= 665 826
imp 1618 89
all 1619
imp 1620 89
* 283 1494
s 1622
= 169 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 17
= 1579 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
* 283 1224
s 1637
= 7 1638
imp 1639 89
all 1640
imp 1641 89
* 1 1638
+ 1643 5
= 1250 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1642 1649
imp 1650 89
* 826 112
+ 5 1652
s 1653
+ 1654 1
* 819 1579
s 1656
= 1655 1657
imp 1658 89
all 1659
imp 1660 89
v n18
* 1 1657
+ 1663 1653
= 1662 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1661 1669
imp 1670 89
* 789 17
+ 5 1672
s 1673
+ 1674 1
* 819 1250
s 1676
= 1675 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 1673
= 1494 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
imp 1690 89
imp 1671 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1651 1696
imp 1636 1697
imp 1621 1698
all 1699
all 1700
spec 1701 127 882
spec 1617 5 1702
spec 1531 1 1703
mp 1447 1704 882
mp 1442 1705 882
mp 1349 1706 882
= 964 127
imp 1708 89
all 1709
imp 1710 89
+ 512 1
= 1712 5
imp 1713 89
all 1714
imp 1715 89
* 690 5
+ 1 1717
= 562 1409
imp 1719 89
all 1720
imp 1721 89
+ 1414 127
= 826 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1722 1728
imp 1729 89
+ 17 1384
s 1731
+ 1732 1
= 1733 1509
imp 1734 89
all 1735
imp 1736 89
+ 1514 1731
= 1224 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1737 1743
imp 1744 89
= 7 1509
imp 1746 89
all 1747
imp 1748 89
+ 1514 5
= 1224 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1749 1755
imp 1756 89
= 1405 1
imp 1757 1758
imp 1745 1759
= 169 1594
imp 1761 89
all 1762
imp 1763 89
+ 1599 17
= 1250 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1764 1770
imp 1771 89
= 7 1594
imp 1773 89
all 1774
imp 1775 89
+ 1599 5
= 1250 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 104
imp 1772 1785
all 1786
* 283 1250
s 1788
= 169 1789
imp 1790 89
all 1791
imp 1792 89
* 1 1789
+ 1794 17
= 1494 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
= 7 1789
imp 1803 89
all 1804
imp 1805 89
+ 1794 5
= 1494 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 1814 104
imp 1802 1815
all 1816
all 1817
= 1579 462
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 460 1823
imp 1824 89
= 1579 617
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 616 1830
imp 1831 89
imp 1832 104
imp 1825 1833
all 1834
all 1835
all 1836
spec 630 789 882
spec 1837 782 1838
spec 1818 563 1839
spec 1787 1718 1840
spec 1760 112 1841
mp 1422 1842 882
mp 1730 1843 882
= 8 1731
imp 1845 89
all 1846
imp 1847 89
+ 1 1404
= 1443 1390
imp 1850 89
all 1851
imp 1852 89
+ 1395 364
= 1250 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1853 1859
imp 1860 89
+ 17 1483
s 1862
+ 1863 1
= 1864 1489
imp 1865 89
all 1866
imp 1867 89
+ 1495 1862
= 1494 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
= 7 1489
imp 1877 89
all 1878
imp 1879 89
+ 1495 5
= 1494 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1880 1886
imp 1887 89
= 1385 1
imp 1888 1889
imp 1876 1890
= 169 1574
imp 1892 89
all 1893
imp 1894 89
+ 1580 17
= 1579 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1895 1901
imp 1902 89
= 7 1574
imp 1904 89
all 1905
imp 1906 89
+ 1580 5
= 1579 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1907 1913
imp 1914 89
imp 1915 104
imp 1903 1916
all 1917
* 283 1579
s 1919
= 169 1920
imp 1921 89
all 1922
imp 1923 89
* 1 1920
+ 1925 17
= 1662 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1924 1931
imp 1932 89
= 7 1920
imp 1934 89
all 1935
imp 1936 89
+ 1925 5
= 1662 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1937 1943
imp 1944 89
imp 1945 104
imp 1933 1946
all 1947
all 1948
v n19
= 1950 462
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 460 1955
imp 1956 89
= 1950 617
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 616 1962
imp 1963 89
imp 1964 104
imp 1957 1965
all 1966
all 1967
all 1968
spec 630 1224 882
spec 1969 826 1970
spec 1949 563 1971
spec 1918 1849 1972
spec 1891 127 1973
mp 1403 1974 882
mp 1861 1975 882
+ 1384 1
= 1977 1404
imp 1978 89
all 1979
imp 1980 89
= 25 17
imp 1982 89
all 1983
imp 1984 89
+ 1483 1
= 1986 5
imp 1987 89
all 1988
imp 1989 89
+ 1862 1
= 1991 18
imp 1992 89
all 1993
imp 1994 89
imp 1990 1995
imp 1985 1996
= 113 112
imp 1998 89
all 1999
imp 2000 89
+ 112 17
+ 2002 1
= 2003 135
imp 2004 89
all 2005
imp 2006 89
imp 108 2007
imp 2001 2008
all 2009
spec 144 1 882
spec 143 1 2011
spec 2010 1404 2012
spec 1997 1717 2013
spec 92 1 882
mp 92 2014 2015
+ 805 1
= 2017 723
imp 2018 89
all 2019
imp 2020 89
+ 782 1
= 2022 805
imp 2023 89
all 2024
imp 2025 89
* 805 5
= 1986 2027
imp 2028 89
all 2029
imp 2030 89
imp 635 2031
imp 2026 2032
+ 789 1
= 2034 782
imp 2035 89
all 2036
imp 2037 89
+ 1672 1
* 782 5
= 2039 2040
imp 2041 89
all 2042
imp 2043 89
imp 108 2044
imp 2038 2045
all 2046
+ 826 1
= 2048 112
imp 2049 89
all 2050
imp 2051 89
* 826 17
+ 2053 1
= 2054 148
imp 2055 89
all 2056
imp 2057 89
imp 108 2058
imp 2052 2059
all 2060
all 2061
spec 157 723 882
spec 2062 690 2063
spec 2047 17 2064
spec 2033 5 2065
mp 2021 2066 882
= 169 1469
imp 2068 89
all 2069
imp 2070 89
+ 1474 17
= 826 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2071 2077
imp 2078 89
= 562 1538
imp 2080 89
all 2081
imp 2082 89
+ 1543 127
= 1494 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2083 2089
imp 2090 89
imp 1566 635
imp 2091 2092
* 1571 1494
s 2094
= 169 2095
imp 2096 89
all 2097
imp 2098 89
* 1 2095
+ 2100 17
= 1579 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2099 2106
imp 2107 89
* 1571 1224
s 2109
= 7 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 5
= 1250 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
imp 2123 108
imp 2108 2124
all 2125
= 1712 782
imp 2127 89
all 2128
imp 2129 89
= 1712 897
imp 2131 89
all 2132
imp 2133 89
+ 519 1
= 2135 930
imp 2136 89
all 2137
imp 2138 89
= 1532 5
imp 2140 89
all 2141
imp 2142 89
= 2135 5
imp 2144 89
all 2145
imp 2146 89
imp 2143 2147
imp 2139 2148
+ 690 1
= 2150 17
imp 2151 89
all 2152
imp 2153 89
= 2150 5
imp 2155 89
all 2156
imp 2157 89
imp 108 2158
imp 2154 2159
all 2160
spec 125 364 882
spec 2161 563 2162
spec 2149 805 2163
spec 102 364 882
mp 2134 2164 2165
mp 1452 2166 882
mp 2130 882 2167
spec 2126 17 2168
spec 2093 5 2169
mp 1467 2170 882
mp 2079 2171 882
mp 117 2067 2172
mp 1981 2016 2173
subst 1848 1849 127 1976 2174
subst 1716 1718 112 1844 2175
intro 2176
mp 1422 882 882
intro 2178
intro 2179
mp 1424 882 2180
intro 2181
dne 2182
mp 1422 2177 2183
intro 2184
mp 1403 882 882
intro 2186
intro 2187
mp 1424 882 2188
intro 2189
dne 2190
mp 1403 2185 2191
intro 2192
mp 1425 2193 882
mp 1711 882 2194
intro 2195
gen 2196
mp 1427 1707 2197
intro 2198
dne 2199
mp 132 882 2200
intro 2201
gen 2202
mp 1351 1383 2203
intro 2204
dne 2205
mp 117 882 2206
intro 2207
gen 2208
mp 1302 1334 2209
intro 2210
dne 2211
intro 2212
intro 2213
gen 2214
gen 2215
intro 2216
intro 2217
gen 2218
mp 1018 1285 2219
mp 896 976 2220
intro 2221
intro 2222
intro 2223
intro 2224
intro 2225
intro 2226
gen 2227
gen 2228
gen 2229
gen 2230
gen 2231
gen 2232
gen 2233
gen 2234
gen 2235
mp 881 886 2236
intro 2237
imp 363 268
imp 229 2239
all 2240
+ 364 17
+ 2242 1
= 2243 5
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
imp 2250 89
imp 229 2251
imp 2252 89
imp 2253 89
all 2254
+ 512 112
+ 2256 1
= 2257 5
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 271 2262
imp 2263 89
imp 2264 89
imp 229 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
spec 281 113 882
spec 2270 5 2271
* 563 5
s 2273
= 562 2274
imp 2275 89
all 2276
imp 2277 89
* 1 2274
+ 2279 127
= 17 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
= 169 519
imp 2288 89
all 2289
imp 2290 89
* 168 690
s 2292
= 7 2293
imp 2294 89
all 2295
imp 2296 89
* 1 2293
+ 2298 5
= 723 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2297 2304
imp 2305 89
imp 2306 325
imp 2291 2307
all 2308
all 2309
imp 2310 89
imp 2287 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 699 650
imp 683 2320
all 2321
all 2322
imp 2323 89
all 2324
= 964 5
imp 2326 89
all 2327
imp 2328 89
= 8 364
imp 2330 89
all 2331
imp 2332 89
imp 2333 268
imp 229 2334
all 2335
imp 2306 650
imp 2291 2337
all 2338
all 2339
imp 2340 89
all 2341
imp 2342 89
imp 1716 2343
imp 2336 2344
imp 229 2345
* 168 723
s 2347
= 7 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 5
= 805 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
imp 2361 650
imp 511 2362
all 2363
all 2364
imp 2365 89
all 2366
imp 2367 89
imp 2147 2368
imp 271 2369
imp 229 2370
all 2371
= 782 521
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 518 2377
imp 2378 89
imp 2379 650
imp 511 2380
all 2381
all 2382
imp 2383 89
all 2384
imp 2385 89
imp 2158 2386
imp 271 2387
imp 229 2388
all 2389
all 2390
spec 663 127 882
spec 2391 112 2392
spec 2372 17 2393
spec 2346 1 2394
mp 229 2395 882
mp 2241 2396 882
= 964 2242
imp 2398 89
all 2399
imp 2400 89
= 1712 2256
imp 2402 89
all 2403
imp 2404 89
imp 2261 1716
imp 2405 2406
= 2135 17
imp 2408 89
all 2409
imp 2410 89
imp 108 2147
imp 2411 2412
all 2413
+ 127 5
spec 125 127 882
spec 2414 2415 2416
spec 2407 1 2417
= 2415 2415
spec 2399 5 882
refl 2415
law 2421
mp 2419 2420 2422
intro 2423
mp 2401 2418 2424
mp 2247 2425 882
mp 2329 2397 2426
* 897 5
s 2428
= 1443 2429
imp 2430 89
all 2431
imp 2432 89
* 1 2429
+ 2434 364
= 17 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2433 2440
imp 2441 89
= 169 690
imp 2443 89
all 2444
imp 2445 89
imp 2361 325
imp 2446 2447
all 2448
all 2449
imp 2450 89
imp 2442 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
* 563 112
s 2460
= 562 2461
imp 2462 89
all 2463
imp 2464 89
* 1 2461
+ 2466 127
= 5 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2465 2472
imp 2473 89
= 7 381
imp 2475 89
all 2476
imp 2477 89
* 1 381
+ 2479 5
= 127 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
= 112 2480
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2478 2492
imp 2493 89
imp 2487 2494
imp 2291 2495
all 2496
all 2497
imp 2498 89
imp 2474 2499
imp 2500 89
imp 2501 89
all 2502
imp 2333 416
imp 229 2504
all 2505
imp 890 497
imp 229 2507
all 2508
* 897 127
s 2510
= 169 2511
imp 2512 89
all 2513
imp 2514 89
* 1 2511
+ 2516 17
= 5 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2515 2522
imp 2523 89
= 364 521
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 518 2529
imp 2530 89
imp 2531 535
imp 2446 2532
all 2533
all 2534
imp 2535 89
imp 2524 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 264 2541
imp 2509 2542
imp 493 2543
imp 264 368
imp 229 2545
all 2546
= 169 384
imp 2548 89
all 2549
imp 2550 89
* 1 384
+ 2552 17
= 5 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
= 512 692
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 689 2565
imp 2566 89
= 112 692
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 689 2572
imp 2573 89
imp 2567 2574
imp 511 2575
all 2576
all 2577
imp 2578 89
imp 2560 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 363 2584
imp 2547 2585
imp 359 2586
all 2587
spec 551 1 882
spec 550 5 2589
spec 2588 112 2590
spec 2544 17 2591
mp 225 2592 882
mp 2506 2593 882
= 2257 17
imp 2595 89
all 2596
imp 2597 89
= 113 2256
imp 2599 89
all 2600
imp 2601 89
+ 519 127
= 128 2603
imp 2604 89
all 2605
imp 2606 89
+ 2603 1
= 2608 5
imp 2609 89
all 2610
imp 2611 89
imp 2612 635
imp 2607 2613
= 964 17
imp 2615 89
all 2616
imp 2617 89
imp 108 2329
imp 2618 2619
all 2620
spec 125 17 882
spec 2621 2242 2622
spec 2614 5 2623
+ 17 364
= 2625 2242
spec 2600 364 882
+ 1 112
= 113 2628
spec 15 17 882
spec 2629 364 2630
mp 2626 2627 2631
intro 2632
mp 2602 2624 2633
mp 2598 2634 882
mp 117 2594 2635
* 930 5
s 2637
= 1448 2638
imp 2639 89
all 2640
imp 2641 89
* 1 2638
+ 2643 512
= 17 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2642 2649
imp 2650 89
= 169 723
imp 2652 89
all 2653
imp 2654 89
* 168 805
s 2656
= 7 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 5
= 782 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
imp 2670 325
imp 2655 2671
all 2672
all 2673
imp 2674 89
imp 2651 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
spec 2681 1 882
imp 2306 2494
imp 2291 2685
all 2686
all 2687
imp 2688 89
imp 2474 2689
imp 2690 89
spec 2454 17 882
mp 2474 882 882
* 283 512
s 2694
= 7 2695
imp 2696 89
all 2697
imp 2698 89
* 1 2695
+ 2700 5
= 364 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
= 127 2701
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2699 2713
imp 2714 89
imp 2708 2715
imp 781 2716
= 364 692
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 689 2722
imp 2723 89
imp 2567 2724
imp 2655 2725
all 2726
spec 2727 5 882
spec 2717 1 2728
mp 2291 2729 882
imp 814 2708
imp 781 2731
imp 2670 2567
imp 2655 2733
all 2734
spec 2735 5 882
spec 2732 1 2736
mp 2291 2737 882
mp 2306 2738 882
mp 2487 2730 2739
intro 2740
intro 2741
gen 2742
gen 2743
mp 2688 2693 2744
intro 2745
mp 2691 2692 2746
intro 2747
mp 2456 2684 2748
intro 2749
intro 2750
mp 2498 882 882
intro 2752
intro 2753
mp 2500 882 2754
intro 2755
dne 2756
mp 2498 2751 2757
intro 2758
intro 2693
intro 2760
mp 2500 882 2761
intro 2762
dne 2763
mp 2474 2759 2764
intro 2765
mp 2501 2766 882
mp 2683 882 2767
intro 2768
gen 2769
mp 2503 2636 2770
intro 2771
dne 2772
mp 2459 882 2773
intro 2774
gen 2775
mp 2325 2427 2776
intro 2777
dne 2778
intro 2779
mp 2247 882 882
intro 2781
intro 2782
mp 2249 882 2783
intro 2784
dne 2785
mp 2247 2780 2786
intro 2787
mp 2241 882 882
intro 2789
intro 2790
mp 2249 882 2791
intro 2792
dne 2793
mp 2241 2788 2794
intro 2795
mp 2250 882 882
intro 2797
intro 2798
mp 2252 882 2799
intro 2800
dne 2801
mp 2250 2796 2802
intro 2803
mp 229 882 882
intro 2805
intro 2806
mp 2252 882 2807
intro 2808
dne 2809
mp 229 2804 2810
intro 2811
mp 2253 2812 882
mp 2319 882 2813
intro 2814
gen 2815
mp 2255 2272 2816
intro 2817
dne 2818
gen 2819
gen 2820
gen 2821
gen 2822
mp 716 2238 2823
intro 2824
= 169 127
imp 2826 89
all 2827
imp 2828 89
imp 699 2494
imp 2829 2830
all 2831
all 2832
imp 2833 89
all 2834
imp 2835 89
imp 264 2836
all 2837
spec 2837 5 882
spec 92 5 882
mp 1985 2839 2840
intro 2841
= 169 561
imp 2843 89
all 2844
imp 2845 89
imp 2846 2830
all 2847
all 2848
imp 2849 89
all 2850
imp 2851 89
imp 423 2852
imp 2837 2853
all 2854
= 2 17
imp 2856 89
all 2857
imp 2858 89
= 169 0
imp 2860 89
all 2861
imp 2862 89
imp 2863 651
all 2864
all 2865
imp 2866 89
all 2867
imp 2868 89
imp 2859 2869
ind 2837
= 512 2480
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2478 2876
imp 2877 89
= 0 318
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 307 2883
imp 2884 89
imp 2878 2885
imp 2863 2886
all 2887
all 2888
spec 2867 0 882
= 169 17
imp 2891 89
all 2892
imp 2893 89
spec 181 5 882
= 665 0
imp 2896 89
all 2897
imp 2898 89
= 665 5
imp 2900 89
all 2901
imp 2902 89
imp 97 2903
imp 2899 2904
= 562 17
imp 2906 89
all 2907
imp 2908 89
= 562 5
imp 2910 89
all 2911
imp 2912 89
imp 108 2913
imp 2909 2914
all 2915
spec 125 6 882
spec 2916 0 2917
spec 2905 5 2918
mp 2863 2919 882
spec 97 5 882
mp 2859 2920 2921
mp 2894 2895 2922
intro 2923
dne 2924
intro 2925
intro 2926
gen 2927
gen 2928
mp 2889 2890 2929
intro 2930
intro 2931
mp 2870 2871 2932
mp 264 882 882
= 169 563
imp 2935 89
all 2936
imp 2937 89
imp 2306 535
imp 2938 2939
all 2940
all 2941
imp 2942 89
all 2943
imp 2944 89
= 519 2701
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2699 2950
imp 2951 89
imp 2952 89
all 2953
imp 699 89
all 2955
imp 2956 89
= 723 318
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 307 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
all 2967
spec 335 364 882
spec 2968 127 2969
spec 2957 5 2970
= 169 897
imp 2972 89
all 2973
imp 2974 89
imp 2361 2574
imp 2975 2976
all 2977
all 2978
imp 2979 89
all 2980
imp 2981 89
* 561 364
s 2983
= 169 2984
imp 2985 89
all 2986
imp 2987 89
* 1 2984
+ 2989 17
= 5 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2988 2995
imp 2996 89
imp 2724 2574
imp 683 2998
all 2999
all 3000
imp 3001 89
imp 2997 3002
imp 3003 89
imp 3004 89
all 3005
= 216 364
imp 3007 89
all 3008
imp 3009 89
= 59 512
imp 3011 89
all 3012
imp 3013 89
imp 2333 3014
imp 229 3015
all 3016
= 169 764
imp 3018 89
all 3019
imp 3020 89
+ 769 17
= 5 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3021 3027
imp 3028 89
= 512 2299
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 2297 3034
imp 3035 89
= 112 2299
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 2297 3041
imp 3042 89
imp 3036 3043
imp 2291 3044
all 3045
all 3046
imp 3047 89
imp 3029 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 2333 3053
imp 3017 3054
imp 3010 3055
= 216 512
imp 3057 89
all 3058
imp 3059 89
= 59 519
imp 3061 89
all 3062
imp 3063 89
imp 264 3064
imp 229 3065
all 3066
* 283 519
s 3068
= 169 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 17
= 5 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
= 519 2354
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 2352 3087
imp 3088 89
= 112 2354
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 2352 3094
imp 3095 89
imp 3089 3096
imp 511 3097
all 3098
all 3099
imp 3100 89
imp 3082 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 890 3106
imp 3067 3107
imp 3060 3108
all 3109
= 690 521
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 518 3115
imp 3116 89
imp 3117 535
imp 511 3118
all 3119
all 3120
imp 3121 89
imp 507 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 264 3127
imp 500 3128
imp 493 3129
all 3130
all 3131
spec 551 5 882
spec 3132 112 3133
spec 3110 17 3134
spec 3056 1 3135
mp 359 3136 882
= 8 519
imp 3138 89
all 3139
imp 3140 89
imp 3141 3014
imp 229 3142
spec 3143 1 882
mp 229 3144 882
= 128 512
imp 3146 89
all 3147
imp 3148 89
= 25 364
imp 3150 89
all 3151
imp 3152 89
imp 2329 108
imp 3153 3154
spec 125 1 882
spec 124 112 3156
spec 3155 364 3157
mp 363 3158 882
mp 3149 3159 882
mp 890 3145 3160
intro 3161
intro 3162
gen 3163
mp 371 3137 3164
= 2135 127
imp 3166 89
all 3167
imp 3168 89
= 25 690
imp 3170 89
all 3171
imp 3172 89
imp 2158 108
imp 3173 3174
spec 124 512 3156
spec 3175 112 3176
* 561 519
s 3178
= 7 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 5
= 690 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3183 3190
imp 3191 89
= 8 690
imp 3193 89
all 3194
imp 3195 89
imp 3192 3196
= 8 723
imp 3198 89
all 3199
imp 3200 89
imp 2306 3201
all 3202
= 805 318
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 307 3208
imp 3209 89
= 8 805
imp 3211 89
all 3212
imp 3213 89
imp 3210 3214
all 3215
all 3216
spec 556 512 882
spec 3217 364 3218
spec 3203 17 3219
spec 3197 1 3220
mp 2952 3221 882
mp 3141 3177 3222
mp 3169 3223 882
mp 363 3165 3224
= 169 930
imp 3226 89
all 3227
imp 3228 89
imp 2670 3043
imp 3229 3230
all 3231
all 3232
imp 3233 89
all 3234
imp 3235 89
spec 3234 1 882
= 5 364
imp 3238 89
= 665 519
imp 3240 89
all 3241
imp 3242 89
* 283 690
s 3244
= 7 3245
imp 3246 89
all 3247
imp 3248 89
* 1 3245
+ 3250 5
= 512 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
= 127 3251
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3249 3263
imp 3264 89
imp 3258 3265
imp 3243 3266
= 364 2354
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 2352 3272
imp 3273 89
imp 3089 3274
imp 2446 3275
all 3276
spec 3277 5 882
spec 3267 1 3278
mp 683 3279 882
* 283 805
s 3281
= 7 3282
imp 3283 89
all 3284
imp 3285 89
* 1 3282
+ 3287 5
= 782 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3286 3293
imp 3294 89
imp 3295 3258
imp 3243 3296
* 168 782
s 3298
= 7 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 5
= 789 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
imp 3312 3089
imp 2446 3313
all 3314
spec 3315 5 882
spec 3297 1 3316
mp 683 3317 882
mp 2361 3318 882
mp 2724 3280 3319
intro 3320
= 25 512
imp 3322 89
all 3323
imp 3324 89
= 17 1
imp 3326 89
imp 3327 2903
imp 121 3328
spec 210 5 882
spec 3329 364 3330
= 665 6
imp 3332 89
all 3333
imp 3334 89
imp 3335 121
spec 252 5 882
spec 3336 364 3337
mp 2975 3338 882
mp 3325 3331 3339
mp 3239 3340 882
mp 683 3321 3341
mp 2574 882 3342
intro 3343
* 6 690
s 3345
= 169 3346
imp 3347 89
all 3348
imp 3349 89
* 1 3346
+ 3351 17
= 127 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
= 1 17
refl 5
law 3361
subst 3360 5 364 882 3362
= 7 899
imp 3364 89
all 3365
imp 3366 89
+ 904 5
= 805 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3367 3373
imp 3374 89
= 127 953
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 951 3380
imp 3381 89
= 562 899
imp 3383 89
all 3384
imp 3385 89
+ 904 127
= 805 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
= 1443 932
imp 3395 89
all 3396
imp 3397 89
+ 937 364
= 782 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3398 3404
imp 3405 89
= 7 932
imp 3407 89
all 3408
imp 3409 89
+ 937 5
= 782 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3410 3416
imp 3417 89
= 127 1
imp 3418 3419
imp 3406 3420
* 1571 782
s 3422
= 169 3423
imp 3424 89
all 3425
imp 3426 89
* 1 3423
+ 3428 17
= 789 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3427 3434
imp 3435 89
= 7 3423
imp 3437 89
all 3438
imp 3439 89
+ 3428 5
= 789 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3440 3446
imp 3447 89
imp 3448 104
imp 3436 3449
all 3450
* 283 789
s 3452
= 169 3453
imp 3454 89
all 3455
imp 3456 89
* 1 3453
+ 3458 17
= 826 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3457 3464
imp 3465 89
= 7 3453
imp 3467 89
all 3468
imp 3469 89
+ 3458 5
= 826 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
imp 3478 104
imp 3466 3479
all 3480
all 3481
= 1224 462
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 460 3487
imp 3488 89
= 1224 617
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 616 3494
imp 3495 89
imp 3496 104
imp 3489 3497
all 3498
all 3499
all 3500
spec 630 723 882
spec 3501 690 3502
spec 3482 364 3503
spec 3451 112 3504
spec 3421 1 3505
mp 3394 3506 882
mp 3375 3507 882
subst 3382 112 1 3508 882
intro 3509
* 6 805
s 3511
= 169 3512
imp 3513 89
all 3514
imp 3515 89
* 1 3512
+ 3517 17
= 782 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3516 3523
imp 3524 89
= 1 512
refl 364
law 3527
subst 3526 364 5 3363 3528
subst 3525 5 364 3529 882
mp 3375 3510 3530
subst 3359 364 5 3363 3531
mp 2574 882 3532
intro 3533
mp 3239 3344 3534
intro 3535
dne 3536
intro 3537
intro 3538
gen 3539
gen 3540
mp 2979 3237 3541
intro 3542
intro 3543
mp 3001 882 882
intro 3545
intro 3546
mp 3003 882 3547
intro 3548
dne 3549
mp 3001 3544 3550
intro 3551
mp 2997 882 882
intro 3553
intro 3554
mp 3003 882 3555
intro 3556
dne 3557
mp 2997 3552 3558
intro 3559
mp 3004 3560 882
mp 3236 882 3561
intro 3562
gen 3563
mp 3006 3225 3564
intro 3565
dne 3566
mp 2982 882 3567
intro 3568
gen 3569
mp 2954 2971 3570
intro 3571
dne 3572
mp 2945 882 3573
intro 3574
gen 3575
mp 2835 2934 3576
intro 3577
dne 3578
intro 3579
= 25 168
imp 3581 89
all 3582
imp 3583 89
imp 186 108
imp 3584 3585
spec 124 193 3156
spec 3586 17 3587
spec 102 1 882
mp 102 3588 3589
mp 423 3590 882
mp 264 3580 3591
intro 3592
intro 3593
gen 3594
mp 2855 2933 3595
mp 2838 2842 3596
intro 3597
intro 3598
intro 3599
gen 3600
gen 3601
gen 3602
gen 3603
mp 664 2825 3604
intro 3605
+ 470 5
= 3607 364
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 616 3612
imp 3613 89
+ 470 17
= 3615 364
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 460 3620
imp 3621 89
= 665 2984
imp 3623 89
all 3624
imp 3625 89
* 2984 1
+ 3627 112
= 3628 512
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3626 3633
imp 3634 89
= 7 2984
imp 3636 89
all 3637
imp 3638 89
+ 3627 5
= 3640 512
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3639 3645
imp 3646 89
imp 3647 3326
imp 3635 3648
* 764 1
+ 3650 17
= 3651 519
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3021 3656
imp 3657 89
+ 3650 5
= 3659 519
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 768 3664
imp 3665 89
imp 3666 104
imp 3658 3667
all 3668
= 587 690
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 586 3674
imp 3675 89
= 289 690
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 287 3681
imp 3682 89
imp 3683 104
imp 3676 3684
all 3685
all 3686
spec 606 127 882
spec 3687 302 3688
spec 3669 5 3689
spec 3649 1 3690
+ 2989 5
= 512 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3639 3697
imp 3698 89
imp 3699 3647
* 514 1
+ 3701 5
= 3702 519
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 518 3707
imp 3708 89
imp 528 3709
all 3710
= 690 318
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 307 3716
imp 3717 89
= 309 690
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 307 3723
imp 3724 89
imp 3718 3725
all 3726
all 3727
spec 611 127 882
spec 3728 112 3729
spec 3711 17 3730
spec 3700 5 3731
mp 469 3732 882
mp 3622 3691 3733
spec 3700 1 3731
mp 624 3735 882
mp 3614 3734 3736
intro 3737
intro 3738
gen 3739
gen 3740
gen 3741
gen 3742
gen 3743
mp 631 3606 3744
intro 3745
mp 307 882 882
intro 3747
intro 3748
mp 324 882 3749
intro 3750
dne 3751
mp 307 882 3752
mp 322 882 882
intro 3754
intro 3755
mp 324 882 3756
intro 3757
dne 3758
spec 3617 1 882
* 428 5
+ 3761 17
= 3762 1
= 1 364
refl 127
law 3765
subst 3764 127 318 882 3766
= 3762 42
= 470 461
spec 66 303 882
spec 3769 1 3770
refl 309
law 3772
subst 3768 308 317 3771 3773
subst 3763 318 127 3767 3774
mp 310 3760 3775
intro 3776
mp 3619 882 3777
intro 3778
gen 3779
mp 321 3759 3780
intro 3781
dne 3782
mp 313 3753 3783
intro 3784
intro 3785
gen 3786
gen 3787
gen 3788
gen 3789
mp 612 3746 3790
intro 3791
imp 573 89
all 3793
= 112 17
+ 568 17
= 569 3796
+ 1 127
= 3798 2628
= 127 112
imp 3799 3800
+ 1 364
= 3802 13
= 364 5
imp 3803 3804
all 3805
spec 46 112 882
spec 3806 17 3807
spec 3801 568 3808
* 563 17
+ 3810 127
= 3811 1
= 512 1
* 563 1
+ 3814 112
+ 3810 112
= 3815 3816
= 1 5
imp 264 3326
imp 121 3819
spec 214 5 882
spec 3820 1 3821
= 665 563
imp 3823 89
all 3824
imp 3825 89
= 562 897
imp 3827 89
all 3828
imp 3829 89
+ 2273 112
= 3831 512
+ 3814 127
= 3833 512
imp 3834 204
imp 3832 3835
imp 3830 3836
= 1443 930
imp 3838 89
all 3839
imp 3840 89
+ 2428 127
= 3842 519
* 897 1
+ 3844 364
= 3845 519
imp 3846 204
imp 3843 3847
imp 3841 3848
all 3849
= 1448 1571
imp 3851 89
all 3852
imp 3853 89
+ 2637 364
= 3855 690
* 930 1
+ 3857 17
= 3858 690
imp 3859 204
imp 3856 3860
imp 3854 3861
all 3862
all 3863
s 723
= 562 3865
imp 3866 89
all 3867
imp 3868 89
* 1571 5
+ 3870 112
= 3871 723
* 1571 1
+ 3873 17
= 3874 723
imp 3875 204
imp 3872 3876
imp 3869 3877
all 3878
all 3879
all 3880
= 569 805
= 572 805
imp 3883 204
imp 3882 3884
imp 567 3885
all 3886
all 3887
all 3888
all 3889
spec 581 364 882
spec 3890 127 3891
spec 3881 17 3892
spec 3864 112 3893
spec 3850 1 3894
spec 3837 5 3895
mp 3826 3896 882
mp 573 3897 882
mp 570 3898 882
mp 108 3822 3899
= 1443 897
imp 3901 89
all 3902
imp 3903 89
= 3811 512
= 3815 512
imp 3906 264
imp 3905 3907
imp 3904 3908
= 1448 930
imp 3910 89
all 3911
imp 3912 89
+ 2428 364
= 3914 519
+ 3844 127
= 3916 519
imp 3917 204
imp 3915 3918
imp 3913 3919
all 3920
= 1532 1571
imp 3922 89
all 3923
imp 3924 89
+ 2637 512
= 3926 690
imp 3927 3860
imp 3925 3928
all 3929
all 3930
spec 3881 112 3892
spec 3931 17 3932
spec 3921 5 3933
spec 3909 1 3934
mp 567 3935 882
mp 570 3936 882
mp 573 3937 882
mp 204 3900 3938
subst 3360 5 1 3939 3362
refl 1
law 3941
subst 3818 1 5 3940 3942
refl 3796
law 3944
subst 3817 5 1 3943 3945
= 1 3831
refl 572
law 3948
subst 3947 572 364 882 3949
subst 3813 572 3796 3946 3950
subst 3812 364 3796 3951 882
mp 3797 3809 3952
mp 3795 882 3953
intro 3954
gen 3955
mp 3794 882 3956
intro 3957
dne 3958
mp 37 882 3959
intro 3960
gen 3961
mp 590 882 3962
intro 3963
dne 3964
intro 3965
mp 598 882 882
intro 3967
intro 3968
mp 600 882 3969
intro 3970
dne 3971
mp 598 3966 3972
intro 3973
mp 287 882 882
intro 3975
intro 3976
mp 600 882 3977
intro 3978
dne 3979
mp 287 3974 3980
intro 3981
mp 601 3982 882
intro 3983
mp 591 882 882
intro 3985
intro 3986
mp 593 882 3987
intro 3988
dne 3989
mp 591 3984 3990
intro 3991
mp 586 882 882
intro 3993
intro 3994
mp 593 882 3995
intro 3996
dne 3997
mp 586 3992 3998
intro 3999
mp 594 4000 882
intro 4001
intro 4002
gen 4003
gen 4004
gen 4005
gen 4006
mp 607 3792 4007
intro 4008
s 3811
+ 4010 1
= 4011 3811
imp 4012 89
all 4013
imp 4014 89
spec 181 569 882
+ 3831 1
= 4017 3811
imp 4018 89
all 4019
imp 4020 89
= 4011 3831
imp 4022 89
all 4023
imp 4024 89
* 897 112
+ 4026 364
s 4027
+ 4028 1
* 897 17
+ 4030 127
= 4029 4031
imp 4032 89
all 4033
imp 4034 89
+ 4031 1
= 4036 5
imp 4037 89
all 4038
imp 4039 89
= 4029 5
imp 4041 89
all 4042
imp 4043 89
imp 4040 4044
imp 4035 4045
* 930 127
+ 4047 512
s 4048
+ 4049 1
= 4050 17
imp 4051 89
all 4052
imp 4053 89
= 4050 5
imp 4055 89
all 4056
imp 4057 89
imp 108 4058
imp 4054 4059
all 4060
s 569
spec 125 4062 882
spec 4061 572 4063
spec 4046 569 4064
+ 3810 563
+ 4066 1
= 4067 3831
imp 4068 89
all 4069
imp 4070 89
= 4011 4066
imp 4072 89
all 4073
imp 4074 89
+ 4026 897
= 4029 4076
imp 4077 89
all 4078
imp 4079 89
+ 4076 1
= 4081 5
imp 4082 89
all 4083
imp 4084 89
imp 4085 4044
imp 4080 4086
+ 568 561
spec 4061 4088 4063
spec 4087 572 4089
+ 3810 561
+ 4091 1
= 4092 4066
imp 4093 89
all 4094
imp 4095 89
= 4011 4091
imp 4097 89
all 4098
imp 4099 89
+ 4026 563
= 4029 4101
imp 4102 89
all 4103
imp 4104 89
+ 4101 1
= 4106 5
imp 4107 89
all 4108
imp 4109 89
imp 4110 4044
imp 4105 4111
+ 568 283
spec 4061 4113 4063
spec 4112 4088 4114
= 4062 4113
= 4010 1
imp 4117 4044
spec 110 4062 882
spec 4118 4113 4119
= 1 4091
addS 568 112
law 4122
refl 4113
law 4124
subst 4121 4113 4062 4123 4125
mp 4116 4120 4126
mp 4100 4115 4127
+ 3810 1
= 4129 3810
imp 4130 89
all 4131
imp 4132 89
+ 4026 1
= 4134 4026
imp 4135 89
all 4136
imp 4137 89
= 1443 5
imp 4139 89
all 4140
imp 4141 89
+ 4026 5
= 4106 4143
imp 4144 89
all 4145
imp 4146 89
imp 4142 4147
imp 4138 4148
+ 4047 1
= 4150 4047
imp 4151 89
all 4152
imp 4153 89
+ 4047 17
+ 4155 1
+ 4047 5
= 4156 4157
imp 4158 89
all 4159
imp 4160 89
imp 108 4161
imp 4154 4162
all 4163
* 1571 364
+ 4165 1
= 4166 112
imp 4167 89
all 4168
imp 4169 89
+ 4165 17
+ 4171 1
= 4172 135
imp 4173 89
all 4174
imp 4175 89
imp 108 4176
imp 4170 4177
all 4178
all 4179
spec 144 568 882
spec 4180 568 4181
spec 4164 283 4182
spec 4149 561 4183
spec 92 568 882
mp 4133 4184 4185
mp 567 4186 882
mp 4096 4128 4187
mp 4075 4090 4188
+ 2273 1
= 4190 3831
imp 4191 89
all 4192
imp 4193 89
= 4067 2273
imp 4195 89
all 4196
imp 4197 89
= 4081 4030
imp 4199 89
all 4200
imp 4201 89
+ 4030 1
= 4203 5
imp 4204 89
all 4205
imp 4206 89
imp 4207 4085
imp 4202 4208
+ 4047 930
+ 4210 1
= 4211 17
imp 4212 89
all 4213
imp 4214 89
= 4211 5
imp 4216 89
all 4217
imp 4218 89
imp 108 4219
imp 4215 4220
all 4221
spec 125 4088 882
spec 4222 571 4223
spec 4209 572 4224
* 563 168
+ 4226 1
= 4227 2273
imp 4228 89
all 4229
imp 4230 89
= 4067 4226
imp 4232 89
all 4233
imp 4234 89
* 897 283
= 4081 4236
imp 4237 89
all 4238
imp 4239 89
+ 4236 1
= 4241 5
imp 4242 89
all 4243
imp 4244 89
imp 4245 4085
imp 4240 4246
* 561 6
spec 4222 4248 4223
spec 4247 571 4249
= 4088 4248
= 4066 1
imp 4252 4085
spec 110 4088 882
spec 4253 4248 4254
= 1 4226
mulS 561 5
law 4257
refl 4248
law 4259
subst 4256 4248 4088 4258 4260
mp 4251 4255 4261
mp 4235 4250 4262
= 1443 563
imp 4264 89
all 4265
imp 4266 89
= 1448 897
imp 4268 89
all 4269
imp 4270 89
= 4241 2428
imp 4272 89
all 4273
imp 4274 89
imp 2903 4275
imp 4271 4276
= 1532 930
imp 4278 89
all 4279
imp 4280 89
* 930 17
+ 4282 1
= 4283 2637
imp 4284 89
all 4285
imp 4286 89
imp 108 4287
imp 4281 4288
all 4289
+ 1571 1
= 4291 112
imp 4292 89
all 4293
imp 4294 89
* 1571 17
+ 4296 1
= 4297 148
imp 4298 89
all 4299
imp 4300 89
imp 108 4301
imp 4295 4302
all 4303
all 4304
spec 157 561 882
spec 4305 561 4306
spec 4290 6 4307
spec 4277 1 4308
spec 92 561 882
mp 4267 4309 4310
mp 186 4311 882
mp 4231 4263 4312
mp 4198 4225 4313
= 572 572
spec 4192 17 882
mp 4315 4316 3949
intro 4317
mp 4194 4314 4318
mp 4071 4189 4319
mp 4025 4065 4320
= 572 569
= 3831 1
imp 4323 4040
spec 110 572 882
spec 4324 569 4325
= 1 3811
refl 569
law 4328
subst 4327 569 364 882 4329
subst 4323 364 569 4330 882
mp 4322 4326 4331
mp 4021 4321 4332
mp 4015 4016 4333
intro 4334
imp 204 89
spec 559 1 882
spec 558 5 4337
mp 4336 4338 882
mp 186 4335 4339
intro 4340
dne 4341
intro 4342
intro 4343
intro 4344
gen 4345
gen 4346
gen 4347
gen 4348
gen 4349
gen 4350
mp 582 4009 4351
intro 4352
imp 3818 89
spec 210 1 882
spec 209 5 4355
imp 272 264
spec 206 5 882
spec 4357 1 4358
mp 200 4359 882
mp 204 4356 4360
imp 3326 121
spec 110 5 882
spec 4362 1 4363
subst 3818 1 5 882 3942
mp 104 4364 4365
mp 108 882 4366
intro 4367
mp 4354 4361 4368
intro 4369
gen 4370
gen 4371
mp 560 4353 4372
intro 4373
+ 5 317
= 4375 127
spec 3151 317 882
* 5 428
+ 17 4378
= 4379 1
= 25 42
spec 15 5 882
spec 4381 317 4382
subst 4380 318 127 3767 4383
mp 4376 4377 4384
intro 4385
mp 3153 882 4386
intro 4387
gen 4388
mp 321 3759 4389
intro 4390
dne 4391
intro 4392
gen 4393
gen 4394
gen 4395
gen 4396
mp 557 4374 4397
intro 4398
= 7 127
imp 4400 89
all 4401
imp 4402 89
* 6 364
s 4404
* 4405 1
* 2984 17
s 4407
= 4406 4408
imp 4409 89
all 4410
imp 4411 89
imp 4403 4412
all 4413
imp 4414 89
all 4415
imp 204 368
imp 229 4417
all 4418
* 6 512
s 4420
* 4421 1
* 2695 17
s 4423
= 4422 4424
imp 4425 89
all 4426
imp 4427 89
imp 423 4428
all 4429
imp 4430 89
all 4431
imp 4432 89
imp 4419 4433
imp 359 4434
spec 442 17 882
spec 4435 5 4436
mp 493 4437 882
mp 500 4438 882
+ 2989 112
= 5 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 3626 4445
imp 4446 89
imp 699 2574
imp 683 4448
all 4449
all 4450
imp 4451 89
imp 4447 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
s 3761
* 427 364
+ 4459 17
* 4458 4460
+ 364 4461
= 4462 462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 460 4467
imp 4468 89
* 764 112
s 4470
* 763 519
+ 4472 127
* 4471 4473
+ 519 4474
= 4475 521
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 518 4480
imp 4481 89
imp 528 4482
imp 511 4483
all 4484
all 4485
imp 4486 89
imp 4469 4487
imp 4488 89
s 308
* 302 127
+ 4491 5
* 4490 4492
+ 127 4493
spec 4455 4494 882
= 25 427
imp 4496 89
all 4497
imp 4498 89
imp 121 3335
spec 175 5 882
spec 4500 302 4501
= 128 427
imp 4503 89
all 4504
imp 4505 89
= 25 127
imp 4507 89
all 4508
imp 4509 89
= 113 364
imp 4511 89
all 4512
imp 4513 89
imp 2329 121
imp 4514 4515
= 128 17
imp 4517 89
all 4518
imp 4519 89
imp 108 635
imp 4520 4521
all 4522
spec 125 5 882
spec 4523 112 4524
spec 4516 302 4525
mp 4510 4526 882
* 51 127
+ 4528 1
= 4529 427
imp 4530 89
all 4531
imp 4532 89
= 128 4528
imp 4534 89
all 4535
imp 4536 89
* 51 364
= 964 4538
imp 4539 89
all 4540
imp 4541 89
+ 4538 1
= 4543 5
imp 4544 89
all 4545
imp 4546 89
imp 4547 2329
imp 4542 4548
= 1712 17
imp 4550 89
all 4551
imp 4552 89
imp 108 1716
imp 4553 4554
all 4555
* 51 112
spec 125 112 882
spec 4556 4557 4558
spec 4549 302 4559
= 112 4557
imp 3419 2329
spec 110 112 882
spec 4562 4557 4563
= 1 4528
spec 56 112 882
refl 4557
law 4567
subst 4565 4557 112 4566 4568
mp 4561 4564 4569
mp 4537 4560 4570
= 128 127
imp 4572 89
all 4573
imp 4574 89
= 216 283
imp 4576 89
all 4577
imp 4578 89
= 216 561
imp 4580 89
all 4581
imp 4582 89
= 4543 568
imp 4584 89
all 4585
imp 4586 89
imp 2329 4587
imp 4583 4588
= 216 563
imp 4590 89
all 4591
imp 4592 89
* 51 17
+ 4594 1
= 4595 2273
imp 4596 89
all 4597
imp 4598 89
imp 108 4599
imp 4593 4600
all 4601
= 4595 148
imp 4603 89
all 4604
imp 4605 89
imp 108 4606
imp 493 4607
all 4608
all 4609
spec 157 51 882
spec 4610 168 4611
spec 4602 112 4612
spec 4589 112 4613
spec 220 17 882
mp 4579 4614 4615
spec 92 112 882
mp 4575 4616 4617
mp 4533 4571 4618
mp 4506 4527 4619
mp 4499 4502 4620
mp 460 882 4621
* 1 4492
+ 4623 127
* 4624 303
+ 4625 5
= 4494 4626
spec 4464 4624 882
s 470
* 4629 4460
+ 364 4630
* 1 4460
+ 4632 364
* 4633 428
+ 4634 17
= 4631 4635
s 3627
* 2983 512
+ 4638 5
* 4637 4639
+ 512 4640
* 1 4639
+ 4642 512
* 4643 2984
+ 4644 5
= 4641 4645
all 4646
s 3650
* 763 17
+ 4649 5
* 4648 4650
+ 17 4651
* 1 4650
+ 4653 17
* 4654 764
+ 4655 5
= 4652 4656
all 4657
all 4658
spec 455 302 882
spec 4659 127 4660
spec 4647 5 4661
spec 4636 1 4662
mp 4627 4628 4663
intro 4664
mp 4466 4622 4665
intro 4666
mp 4469 882 4667
= 3701 4474
imp 4669 89
all 4670
imp 4671 89
= 690 3075
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 3073 4677
imp 4678 89
* 3069 1
= 4680 5
imp 4681 89
all 4682
imp 4683 89
+ 690 5
= 4685 3075
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 3073 4690
imp 4691 89
imp 4684 4692
imp 4679 4693
+ 4638 112
* 4408 4695
* 561 690
s 4697
= 169 4698
imp 4699 89
all 4700
imp 4701 89
* 1 4698
+ 4703 17
= 723 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4702 4709
imp 4710 89
* 4698 1
= 4712 5
imp 4713 89
all 4714
imp 4715 89
+ 723 5
= 4717 4704
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4702 4722
imp 4723 89
imp 4716 4724
imp 4711 4725
all 4726
= 169 800
imp 4728 89
all 4729
imp 4730 89
+ 806 17
= 805 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4731 4737
imp 4738 89
* 800 1
= 4740 5
imp 4741 89
all 4742
imp 4743 89
+ 805 5
= 4745 4732
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4731 4750
imp 4751 89
imp 4744 4752
imp 4739 4753
all 4754
all 4755
= 782 462
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 460 4761
imp 4762 89
+ 782 5
= 4764 462
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 460 4769
imp 4770 89
imp 474 4771
imp 4763 4772
all 4773
all 4774
all 4775
spec 488 512 882
spec 4776 364 4777
spec 4756 5 4778
spec 4727 1 4779
spec 4694 4696 4780
mp 528 4781 882
= 3701 4471
imp 4783 89
all 4784
imp 4785 89
* 914 127
s 4787
= 4680 4788
imp 4789 89
all 4790
imp 4791 89
* 4788 5
= 4680 4793
imp 4794 89
all 4795
imp 4796 89
imp 4792 4797
= 4712 17
imp 4799 89
all 4800
imp 4801 89
= 4712 69
imp 4803 89
all 4804
imp 4805 89
imp 4802 4806
all 4807
spec 249 4405 882
spec 4808 4408 4809
spec 4798 4695 4810
* 6 519
s 4812
* 4813 1
= 4814 4788
imp 4815 89
all 4816
imp 4817 89
imp 980 4818
spec 4819 5 882
mp 511 4820 882
mp 4786 4811 4821
mp 4672 4782 4822
intro 4823
intro 4824
gen 4825
gen 4826
mp 4486 4668 4827
intro 4828
mp 4489 4495 4829
intro 4830
mp 4457 882 4831
intro 4832
gen 4833
mp 4416 4439 4834
intro 4835
dne 4836
intro 4837
intro 4838
intro 4839
gen 4840
gen 4841
gen 4842
gen 4843
mp 552 4399 4844
intro 4845
mp 460 882 882
intro 4847
intro 4848
mp 468 882 4849
intro 4850
dne 4851
mp 460 882 4852
mp 466 882 882
intro 4854
intro 4855
mp 468 882 4856
intro 4857
dne 4858
+ 512 17
= 4860 4440
imp 4861 89
all 4862
imp 4863 89
= 3627 17
imp 4865 89
all 4866
+ 519 112
+ 769 127
= 4868 4869
imp 4870 89
all 4871
imp 4872 89
* 8 2984
+ 4874 112
= 4860 4875
spec 4871 8 882
* 18 764
+ 4878 127
= 2628 4879
* 5 2984
+ 4881 112
= 1 519
refl 512
law 4884
subst 4883 512 4882 882 4885
* 17 764
+ 4887 127
+ 4888 1
= 4889 4879
= 1 112
* 764 5
= 1 4892
refl 3627
law 4894
subst 4893 3627 17 882 4895
refl 17
law 4897
subst 4891 17 3627 4896 4898
+ 4888 4892
= 4900 1
* 127 364
* 1 4902
* 1 364
* 5 4902
* 5 364
+ 4906 112
+ 4905 4907
+ 5 4908
+ 4904 4909
+ 4903 4910
+ 1 4911
= 1 4879
= 4879 1
+ 4905 4906
+ 5 4915
+ 4904 4916
+ 4903 4917
+ 1 4918
+ 4919 112
* 364 512
* 5 4921
* 5 512
* 17 4921
* 17 512
+ 4924 4925
+ 17 4926
+ 4923 4927
+ 4922 4928
+ 5 4929
+ 4930 127
= 4931 1
+ 4918 112
+ 1 4933
+ 4929 127
+ 5 4935
= 4936 8
= 4935 1
+ 4917 112
+ 4903 4939
+ 4928 127
+ 4922 4941
+ 4922 1
= 4942 4943
= 4941 1
+ 4916 112
+ 4904 4946
+ 4927 127
+ 4923 4948
+ 4923 1
= 4949 4950
= 4948 1
+ 4915 112
+ 5 4953
+ 4926 127
+ 17 4955
= 4956 25
+ 4926 1
+ 4925 1
+ 4924 4959
= 4958 4960
* 512 519
* 112 4962
+ 4963 5
+ 4964 1
+ 4963 8
= 4965 4966
all 4967
spec 23 4905 882
spec 4968 4906 4969
spec 4961 112 4970
refl 4954
law 4972
subst 4957 4953 4908 4971 4973
+ 4927 1
+ 17 4958
= 4975 4976
+ 112 8
= 159 4978
all 4979
spec 23 5 882
spec 4980 4915 4981
spec 4977 112 4982
subst 4952 4954 4909 4974 4983
refl 4947
law 4985
subst 4951 4946 4909 4984 4986
+ 4928 1
+ 4923 4975
= 4988 4989
* 17 519
+ 4991 5
+ 4992 1
+ 4991 8
= 4993 4994
all 4995
spec 23 4904 882
spec 4996 4916 4997
spec 4990 112 4998
subst 4945 4947 4910 4987 4999
refl 4940
law 5001
subst 4944 4939 4910 5000 5002
+ 4929 1
+ 4922 4988
= 5004 5005
* 17 4962
+ 5007 5
+ 5008 1
+ 5007 8
= 5009 5010
all 5011
spec 23 4903 882
spec 5012 4917 5013
spec 5006 112 5014
subst 4938 4940 4911 5003 5015
refl 4934
law 5017
subst 4937 4933 4911 5016 5018
+ 4930 1
+ 5 5004
= 5020 5021
spec 23 1 882
spec 22 4918 5023
spec 5022 112 5024
subst 4932 4934 4912 5019 5025
= 4879 3798
= 4878 1
+ 4902 364
+ 51 5029
* 13 5030
+ 5 17
+ 4921 512
+ 51 5033
* 5032 5034
= 5035 1
+ 4903 4904
+ 1 5037
+ 5038 4916
+ 4922 4923
+ 5 5040
+ 5041 4927
= 5042 1
+ 5037 4916
+ 1 5044
+ 5040 4927
+ 5 5046
= 5047 8
+ 5040 1
+ 4922 4950
= 5049 5050
spec 5012 4904 5013
spec 5051 4916 5052
refl 5045
law 5054
subst 5048 5044 4918 5053 5055
+ 5041 1
+ 5 5049
= 5057 5058
spec 22 5037 5023
spec 5059 4916 5060
subst 5043 5045 4919 5056 5061
* 1 5030
* 5 5030
+ 5063 5064
* 5 5034
* 17 5034
+ 5066 5067
= 5068 1
+ 5038 5064
+ 5041 5067
= 5071 5057
= 5067 1
* 5 51
* 5 5029
+ 5074 5075
* 17 51
* 17 5033
+ 5077 5078
= 5079 1
+ 5 5075
+ 17 5078
= 5082 25
+ 4921 1
* 17 5084
+ 4924 70
= 5085 5086
* 112 8
+ 148 238
= 5088 5089
all 5090
spec 74 5 882
spec 5091 4902 5092
spec 5087 364 5093
refl 5081
law 5095
subst 5083 5075 4915 5094 5096
+ 1 5078
= 5079 5098
spec 53 5 882
refl 5076
law 5101
subst 5099 5074 5 5100 5102
subst 5080 5081 4916 5097 5103
* 17 216
+ 5077 70
= 5105 5106
spec 5091 51 5092
spec 5107 5029 5108
subst 5073 5076 4916 5104 5109
refl 5070
law 5111
subst 5072 5064 4916 5110 5112
+ 1 5067
= 5068 5114
= 5066 1
* 1 5029
+ 52 5117
* 5 5033
+ 5074 5119
= 5120 1
+ 1 5117
+ 5 5119
= 5123 8
* 5 5084
+ 4922 59
= 5125 5126
spec 74 1 882
spec 73 4902 5128
spec 5127 364 5129
refl 5122
law 5131
subst 5124 5117 5037 5130 5132
+ 1 5119
= 5120 5134
spec 53 1 882
refl 5118
law 5137
subst 5135 52 1 5136 5138
subst 5121 5122 5038 5133 5139
* 5 216
+ 5074 59
= 5141 5142
spec 73 51 5128
spec 5143 5029 5144
subst 5116 5118 5038 5140 5145
refl 5065
law 5147
subst 5115 5063 5038 5146 5148
subst 5069 5070 5039 5113 5149
* 5032 1
+ 59 70
= 5151 5152
spec 80 1 882
spec 79 5 5154
spec 5153 5030 5155
subst 5036 5065 5039 5150 5156
subst 5036 5039 4919 5062 5157
* 13 2984
* 5032 764
= 5160 5151
= 764 1
+ 5029 51
+ 5033 51
= 5164 1
+ 51 364
+ 4902 5166
+ 4921 216
+ 51 5084
= 5168 5169
+ 4962 8
+ 4962 1
+ 5 5172
= 5171 5173
all 5174
spec 34 4902 882
spec 5175 51 5176
spec 5170 364 5177
+ 364 51
+ 4902 5179
+ 512 51
+ 4921 5181
= 5182 5084
+ 1 512
= 1712 5184
spec 15 364 882
spec 5185 51 5186
refl 5180
law 5188
subst 5183 5179 5166 5187 5189
+ 5033 1
+ 4921 1712
= 5191 5192
+ 4962 5
+ 5194 1
= 5195 5171
all 5196
spec 23 4902 882
spec 5197 364 5198
spec 5193 51 5199
subst 5165 5180 5167 5190 5200
subst 5165 5167 5030 5178 5201
s 5029
= 1 5164
+ 5029 0
s 5205
+ 5033 0
s 5207
= 5208 193
add0 5029
law 5210
refl 5206
law 5212
subst 5209 5205 5029 5211 5213
addS 5029 0
law 5215
subst 5165 5206 5203 5214 5216
refl 5163
law 5218
subst 5204 5163 5203 5217 5219
= 764 193
= 763 1
+ 51 127
* 5223 364
* 5166 512
= 5225 1
+ 364 4902
spec 5185 4902 5186
+ 4538 4902
+ 733 4921
+ 1 4921
= 5230 5231
spec 56 364 882
refl 5229
law 5234
subst 5232 4538 364 5233 5235
* 5166 1
* 364 1
+ 55 5238
= 5237 5239
+ 51 5
* 5241 1
+ 55 59
= 5242 5243
all 5244
spec 80 51 882
spec 5245 127 5246
spec 5240 364 5247
subst 5226 5229 5227 5236 5248
subst 5226 5227 5029 5228 5249
* 1 512
= 763 5251
= 563 1
+ 127 51
= 964 3802
spec 15 127 882
spec 5255 51 5256
= 1 5179
= 5179 1
+ 127 0
s 5260
+ 364 0
s 5262
= 5263 193
add0 127
law 5265
refl 5261
law 5267
subst 5264 5260 127 5266 5268
addS 127 0
law 5270
subst 5259 5261 561 5269 5271
refl 5254
law 5273
subst 5258 5254 561 5272 5274
subst 5253 5254 5223 5257 5275
refl 2983
law 5277
subst 5252 561 5223 5276 5278
subst 5222 5224 5029 5250 5279
refl 2984
law 5281
subst 5221 2983 5029 5280 5282
subst 5162 5203 5163 5220 5283
subst 5162 5163 5030 5202 5284
refl 5159
law 5286
subst 5161 2984 5030 5285 5287
= 4878 769
spec 4381 1 4382
refl 4874
law 5291
subst 5289 8 13 5290 5292
subst 5028 5159 5031 5288 5293
subst 5028 5031 4919 5158 5294
refl 4875
law 5296
subst 5027 4874 4919 5295 5297
subst 4914 4920 4912 5026 5298
subst 4913 4875 4912 5299 5297
+ 4909 5038
+ 4925 127
+ 4924 5302
+ 17 5303
+ 5304 5041
= 5305 1
+ 4904 4908
+ 4903 5307
+ 1 5308
+ 5 5309
+ 4923 5303
+ 4922 5311
+ 5 5312
+ 17 5313
= 5314 1
+ 5 5308
+ 1 5316
+ 17 5312
+ 5 5318
= 5319 8
= 5318 1
+ 5 5307
+ 4903 5322
+ 17 5311
+ 4922 5324
= 5325 4943
+ 17 4950
+ 4923 25
= 5327 5328
+ 5 113
= 4978 5330
all 5331
spec 34 5 882
spec 5332 4904 5333
spec 5329 4908 5334
refl 5323
law 5336
subst 5326 5322 4910 5335 5337
+ 17 4943
+ 4922 25
= 5339 5340
spec 5332 4903 5333
spec 5341 5307 5342
subst 5321 5323 4911 5338 5343
refl 5317
law 5345
subst 5320 5316 4911 5344 5346
spec 5332 1 5333
spec 32 5308 5348
subst 5315 5317 4912 5347 5349
+ 4908 5038
+ 5 5351
+ 5303 5041
+ 17 5353
= 5354 25
= 5353 1
+ 4904 4907
+ 4903 5357
+ 1 5358
+ 4905 5359
+ 4923 5302
+ 4922 5361
+ 5 5362
+ 4924 5363
= 5364 1
+ 4905 5358
+ 1 5366
+ 4924 5362
+ 5 5368
= 5369 8
= 5368 1
+ 4905 5357
+ 4903 5372
+ 4924 5361
+ 4922 5374
= 5375 4943
+ 4924 4950
+ 4924 1
+ 4923 5378
= 5377 5379
+ 4963 1
+ 5 5381
= 4966 5382
all 5383
spec 34 4905 882
spec 5384 4904 5385
spec 5380 4907 5386
refl 5373
law 5388
subst 5376 5372 5307 5387 5389
+ 4924 4943
+ 4922 5378
= 5391 5392
spec 5384 4903 5385
spec 5393 5357 5394
subst 5371 5373 5308 5390 5395
refl 5367
law 5397
subst 5370 5366 5308 5396 5398
+ 4924 8
+ 5 5378
= 5400 5401
spec 5384 1 5385
spec 5402 5358 5403
subst 5365 5367 5309 5399 5404
+ 4907 5038
+ 4905 5406
+ 5302 5041
+ 4924 5408
= 5409 5378
= 5408 1
+ 4904 112
+ 4903 5412
+ 1 5413
+ 4906 5414
+ 4923 127
+ 4922 5416
+ 5 5417
+ 4925 5418
= 5419 1
+ 4906 5413
+ 1 5421
+ 4925 5417
+ 5 5423
= 5424 8
= 5423 1
+ 4906 5412
+ 4903 5427
+ 4925 5416
+ 4922 5429
= 5430 4943
+ 4925 4950
+ 4923 4959
= 5432 5433
* 112 519
+ 5435 8
+ 5435 1
+ 5 5437
= 5436 5438
all 5439
spec 34 4906 882
spec 5440 4904 5441
spec 5434 112 5442
refl 5428
law 5444
subst 5431 5427 5357 5443 5445
+ 4925 4943
+ 4922 4959
= 5447 5448
spec 5440 4903 5441
spec 5449 5412 5450
subst 5426 5428 5358 5446 5451
refl 5422
law 5453
subst 5425 5421 5358 5452 5454
+ 4925 8
+ 5 4959
= 5456 5457
spec 5440 1 5441
spec 5458 5413 5459
subst 5420 5422 5359 5455 5460
+ 112 5038
+ 4906 5462
+ 127 5041
+ 4925 5464
= 5465 4959
= 5464 1
+ 112 5037
+ 1 5468
+ 127 5040
+ 5 5470
= 5471 8
= 5470 1
+ 112 4904
+ 4903 5474
+ 127 4923
+ 4922 5476
= 5477 4943
= 128 3798
spec 15 112 882
spec 5479 4904 5480
refl 5475
law 5482
subst 5478 5474 5412 5481 5483
+ 127 4943
+ 4922 128
= 5485 5486
+ 364 8
+ 5 964
= 5488 5489
all 5490
spec 34 112 882
spec 5491 4903 5492
spec 5487 4904 5493
subst 5473 5475 5413 5484 5494
refl 5469
law 5496
subst 5472 5468 5413 5495 5497
+ 127 8
+ 5 128
= 5499 5500
spec 5491 1 5492
spec 5501 5037 5502
subst 5467 5469 5414 5498 5503
refl 5463
law 5505
subst 5466 5462 5414 5504 5506
+ 5302 1
+ 4925 128
= 5508 5509
+ 5435 5
+ 5511 1
= 5512 5436
all 5513
spec 23 4906 882
spec 5514 112 5515
spec 5510 5038 5516
subst 5411 5463 5415 5507 5517
subst 5411 5415 5359 5461 5518
refl 5407
law 5520
subst 5410 5406 5359 5519 5521
+ 5303 1
+ 4924 5508
= 5523 5524
spec 4968 4907 4969
spec 5525 5038 5526
subst 5356 5407 5360 5522 5527
subst 5356 5360 5309 5405 5528
refl 5352
law 5530
subst 5355 5351 5309 5529 5531
+ 5304 1
+ 17 5523
= 5533 5534
spec 4980 4908 4981
spec 5535 5038 5536
subst 5306 5352 5310 5532 5537
subst 5306 5310 4912 5350 5538
+ 4909 3627
+ 5304 4892
= 5541 5533
= 4892 1
* 5030 1
* 5034 5
= 5545 1
* 5029 1
+ 55 5547
* 51 5
* 5033 5
+ 5549 5550
= 5551 1
+ 1 5547
+ 5 5550
= 5554 8
= 5550 1
* 4902 1
+ 5557 5238
* 4921 5
* 512 5
+ 5559 5560
= 5561 1
+ 4903 5238
+ 4922 5560
= 5564 4943
* 512 1
= 5566 5251
spec 66 364 882
spec 5567 1 5568
refl 5563
law 5570
subst 5565 5238 4904 5569 5571
+ 1 5560
= 5561 5573
= 5559 1
* 127 4904
* 364 4923
= 5577 1
* 1 127
* 5579 364
* 4906 1
* 5 5238
= 5581 5582
spec 86 1 882
spec 85 127 5584
spec 5583 364 5585
* 127 1
* 5587 364
* 364 5
* 5589 512
= 5590 5251
= 5238 4904
spec 66 127 882
spec 5592 1 5593
refl 5588
law 5595
subst 5591 5587 5579 5594 5596
= 1 5590
* 5589 1
* 364 59
= 5599 5600
* 5560 1
* 512 59
= 5602 5603
all 5604
spec 86 127 882
spec 5605 1 5606
spec 5601 364 5607
subst 5598 5588 5576 5608 5596
subst 5578 5588 5580 5597 5609
subst 5578 5580 4903 5586 5610
* 127 5238
* 364 5560
= 5613 5238
refl 5612
law 5615
subst 5614 5238 4904 5569 5616
* 4921 1
* 364 5566
= 5618 5619
spec 5605 364 5606
spec 5620 1 5621
subst 5575 5612 5576 5617 5622
subst 5575 5576 4903 5611 5623
refl 5558
law 5625
subst 5574 5557 4903 5624 5626
subst 5562 5563 5037 5572 5627
* 5033 1
+ 5618 5566
= 5629 5630
* 5194 1
* 4962 1
+ 5633 59
= 5632 5634
all 5635
spec 80 4902 882
spec 5636 364 5637
spec 5631 1 5638
subst 5556 5558 5037 5628 5639
refl 5553
law 5641
subst 5555 5547 5037 5640 5642
+ 1 5550
= 5551 5644
spec 56 1 882
refl 5548
law 5647
subst 5645 55 1 5646 5648
subst 5552 5553 5038 5643 5649
* 5034 1
+ 55 5629
= 5651 5652
spec 5245 5029 5246
spec 5653 1 5654
subst 5546 5548 5038 5650 5655
= 4892 64
subst 5657 2984 5030 5285 4895
subst 5543 5544 5038 5656 5658
refl 5540
law 5660
subst 5542 3627 5038 5659 5661
+ 1 4892
= 4900 5663
= 4888 1
= 4888 3798
= 4887 1
= 4887 70
refl 4881
law 5669
subst 5668 2984 5030 5285 5670
subst 5667 5064 4916 5110 5671
refl 4882
law 5673
subst 5666 4881 4916 5672 5674
subst 5665 4946 4909 4984 5675
+ 4882 3627
refl 5677
law 5678
subst 5664 4882 4909 5676 5679
subst 4901 5540 5301 5662 5680
subst 4901 5301 4912 5539 5681
subst 4901 4912 4875 5300 5682
subst 4890 3627 17 4899 5683
subst 4880 4882 512 4886 5684
mp 4876 4877 5685
intro 5686
mp 4873 882 5687
intro 5688
gen 5689
mp 4867 882 5690
intro 5691
dne 5692
mp 4864 882 5693
intro 5694
gen 5695
mp 465 4859 5696
intro 5697
dne 5698
mp 479 4853 5699
intro 5700
intro 5701
intro 5702
gen 5703
gen 5704
gen 5705
gen 5706
gen 5707
mp 489 4846 5708
intro 5709
* 127 112
+ 5711 17
* 666 5712
+ 112 5713
= 5714 1
* 5 112
* 1 5716
* 17 112
* 1 5718
* 112 112
* 17 5720
* 1 5721
+ 17 5718
+ 5 5723
+ 5722 5724
+ 5719 5725
+ 5717 5726
+ 64 5727
* 5 5712
+ 5729 112
* 5730 561
+ 5731 17
= 1 5732
= 5732 1
+ 5722 5723
+ 5719 5735
+ 5717 5736
+ 64 5737
+ 5738 5
* 5 17
* 17 127
* 5 5741
* 112 127
* 5 5743
* 127 127
* 112 5745
* 5 5746
+ 112 5743
+ 5747 5748
+ 5744 5749
+ 5742 5750
+ 5740 5751
+ 5752 17
= 5753 1
+ 5737 5
+ 64 5755
+ 5751 17
+ 5740 5757
+ 5740 1
= 5758 5759
= 5757 1
+ 5736 5
+ 5717 5762
+ 5750 17
+ 5742 5764
+ 5742 1
= 5765 5766
= 5764 1
+ 5735 5
+ 5719 5769
+ 5749 17
+ 5744 5771
+ 5744 1
= 5772 5773
= 5771 1
+ 5723 5
+ 5722 5776
+ 5748 17
+ 5747 5778
+ 5747 1
= 5779 5780
= 5778 1
+ 5 5718
+ 17 5783
+ 112 25
+ 17 113
= 5785 5786
all 5501
spec 34 17 882
spec 5788 5 5789
spec 5787 5718 5790
+ 5718 5
+ 17 5792
+ 5743 17
+ 112 5794
= 5795 113
+ 5743 1
+ 1 5743
= 5797 5798
spec 15 5718 882
spec 5799 5 5800
refl 5793
law 5802
subst 5796 5792 5783 5801 5803
+ 5748 1
+ 112 5797
= 5805 5806
+ 2415 1
= 5808 5499
all 5809
spec 23 17 882
spec 5810 5718 5811
spec 5807 5 5812
subst 5782 5793 5784 5804 5813
subst 5782 5784 5724 5791 5814
refl 5777
law 5816
subst 5781 5776 5724 5815 5817
+ 5749 1
+ 5747 5805
= 5819 5820
* 364 364
* 127 5822
* 17 5823
+ 5824 5
+ 5825 1
+ 5824 8
= 5826 5827
all 5828
spec 23 5722 882
spec 5829 5723 5830
spec 5821 5 5831
subst 5775 5777 5725 5818 5832
refl 5770
law 5834
subst 5774 5769 5725 5833 5835
+ 5750 1
+ 5744 5819
= 5837 5838
* 17 4902
+ 5840 5
+ 5841 1
+ 5840 8
= 5842 5843
all 5844
spec 23 5719 882
spec 5845 5735 5846
spec 5839 5 5847
subst 5768 5770 5726 5836 5848
refl 5763
law 5850
subst 5767 5762 5726 5849 5851
+ 5751 1
+ 5742 5837
= 5853 5854
* 112 364
* 17 5856
+ 5857 5
+ 5858 1
+ 5857 8
= 5859 5860
all 5861
spec 23 5717 882
spec 5862 5736 5863
spec 5855 5 5864
subst 5761 5763 5727 5852 5865
refl 5756
law 5867
subst 5760 5755 5727 5866 5868
+ 5752 1
+ 5740 5853
= 5870 5871
+ 5792 1
+ 5718 8
= 5873 5874
all 5875
spec 23 64 882
spec 5876 5737 5877
spec 5872 5 5878
subst 5754 5756 5728 5869 5879
= 5732 42
= 5731 1
+ 5719 17
+ 64 5883
+ 51 112
* 5884 5885
+ 5744 112
+ 5740 5887
* 5888 5223
= 5889 1
+ 64 5717
+ 5891 5736
+ 5740 5742
+ 5893 1
+ 5740 5766
= 5894 5895
spec 5876 5717 5877
spec 5896 5736 5897
* 64 5885
* 5883 5885
+ 5899 5900
* 5740 5223
* 5887 5223
+ 5902 5903
= 5904 1
+ 5891 5900
+ 5893 5903
= 5907 5894
= 5903 1
+ 5719 5722
+ 5910 5723
+ 5744 5747
+ 5912 1
+ 5744 5780
= 5913 5914
spec 5845 5722 5846
spec 5915 5723 5916
* 5719 5885
* 17 5885
+ 5918 5919
* 5744 5223
* 112 5223
+ 5921 5922
= 5923 1
+ 5910 5919
+ 5912 5922
= 5926 5913
= 5922 1
+ 5077 5718
* 112 51
+ 5930 5743
= 5931 5798
spec 53 17 882
refl 5929
law 5934
subst 5932 5077 17 5933 5935
* 112 216
+ 5930 238
= 5937 5938
* 127 8
* 127 5
+ 5941 5587
= 5940 5942
all 5943
spec 74 17 882
spec 5944 51 5945
spec 5939 112 5946
subst 5928 5929 5723 5936 5947
refl 5925
law 5949
subst 5927 5919 5723 5948 5950
+ 1 5922
= 5923 5952
= 5921 1
* 5719 51
* 5719 112
+ 5955 5956
* 5744 51
* 5744 127
+ 5958 5959
= 5960 1
+ 5719 5956
+ 5744 5959
= 5963 5773
= 5959 1
* 5718 112
* 1 5966
* 5743 127
* 5 5968
= 5969 59
* 5743 1
* 112 5587
= 5971 5972
* 5941 1
* 127 59
= 5974 5975
all 5976
spec 86 17 882
spec 5977 112 5978
spec 5973 112 5979
refl 5967
law 5981
subst 5970 5966 5721 5980 5982
* 5744 1
* 5 5971
= 5984 5985
spec 85 5718 5584
spec 5986 112 5987
subst 5965 5967 5722 5983 5988
refl 5962
law 5990
subst 5964 5956 5722 5989 5991
+ 1 5959
= 5960 5993
spec 53 5719 882
refl 5957
law 5996
subst 5994 5955 5719 5995 5997
subst 5961 5962 5910 5992 5998
* 5744 216
+ 5958 5984
= 6000 6001
* 5840 8
* 5840 5
* 5840 1
+ 6004 6005
= 6003 6006
all 6007
spec 74 5719 882
spec 6008 51 6009
spec 6002 112 6010
subst 5954 5957 5910 5999 6011
refl 5920
law 6013
subst 5953 5918 5910 6012 6014
subst 5924 5925 5911 5951 6015
* 5887 1
+ 5984 238
= 6017 6018
* 5841 1
+ 6005 59
= 6020 6021
all 6022
spec 80 5719 882
spec 6023 17 6024
spec 6019 5885 6025
subst 5909 5920 5911 6016 6026
subst 5909 5911 5736 5917 6027
refl 5906
law 6029
subst 5908 5900 5736 6028 6030
+ 1 5903
= 5904 6032
= 5902 1
* 64 51
* 64 112
+ 6035 6036
* 5740 51
* 5740 127
+ 6038 6039
= 6040 1
+ 64 6036
+ 5740 6039
= 6043 5759
* 5740 1
* 5 70
= 6045 6046
spec 85 5 5584
spec 6047 112 6048
refl 6042
law 6050
subst 6044 6036 5717 6049 6051
+ 1 6039
= 6040 6053
spec 53 64 882
refl 6037
law 6056
subst 6054 6035 64 6055 6057
subst 6041 6042 5891 6052 6058
* 5740 216
+ 6038 6045
= 6060 6061
* 5718 8
* 5718 5
* 5718 1
+ 6064 6065
= 6063 6066
all 6067
spec 74 64 882
spec 6068 51 6069
spec 6062 112 6070
subst 6034 6037 5891 6059 6071
refl 5901
law 6073
subst 6033 5899 5891 6072 6074
subst 5905 5906 5892 6031 6075
* 5888 1
+ 6045 6017
= 6077 6078
* 5792 1
+ 6065 59
= 6080 6081
all 6082
spec 80 64 882
spec 6083 5883 6084
spec 6079 5885 6085
subst 5890 5901 5892 6076 6086
subst 5890 5892 5738 5898 6087
* 5884 283
* 5888 561
= 6090 6077
= 561 1
+ 112 51
spec 5479 51 5480
= 1 5254
= 5254 1
+ 112 0
s 6097
= 5261 193
add0 112
law 6100
refl 6098
law 6102
subst 6099 6097 112 6101 6103
addS 112 0
law 6105
subst 6096 6098 283 6104 6106
refl 6093
law 6108
subst 6095 6093 283 6107 6109
subst 6092 6093 5885 6094 6110
refl 6089
law 6112
subst 6091 283 5885 6111 6113
* 1 561
= 5731 6115
= 5730 1
+ 64 5719
+ 6118 17
+ 5740 5744
+ 6120 1
+ 5740 5773
= 6121 6122
spec 5876 5719 5877
spec 6123 17 6124
= 5730 2628
= 5729 1
* 1 5783
* 5 25
+ 5740 59
= 6129 6130
spec 73 5 5128
spec 6131 5718 6132
= 5729 59
= 5712 1
= 5712 42
= 5587 5579
spec 66 112 882
spec 6137 17 6138
refl 445
law 6140
subst 6136 348 5718 6139 6141
subst 6135 5792 5783 5801 6142
refl 448
law 6144
subst 6134 445 5783 6143 6145
subst 6127 6128 6118 6133 6146
refl 449
law 6148
subst 6126 448 6118 6147 6149
subst 6117 6119 5884 6125 6150
refl 450
law 6152
subst 6116 449 5884 6151 6153
subst 5882 6089 5886 6114 6154
subst 5882 5886 5738 6088 6155
refl 451
law 6157
subst 5881 450 5738 6156 6158
subst 5734 5739 5728 5880 6159
subst 5733 451 5728 6160 6158
+ 5722 5783
+ 5719 6162
+ 5717 6163
+ 64 6164
+ 17 6165
+ 17 5743
+ 5747 6167
+ 5744 6168
+ 5742 6169
+ 5740 6170
+ 112 6171
= 6172 1
+ 17 6164
+ 64 6174
+ 112 6170
+ 5740 6176
= 6177 5759
= 6176 1
+ 17 6163
+ 5717 6180
+ 112 6169
+ 5742 6182
= 6183 5766
= 6182 1
+ 17 6162
+ 5719 6186
+ 112 6168
+ 5744 6188
= 6189 5773
= 6188 1
+ 5722 5784
+ 112 6167
+ 5747 6193
= 6194 5780
refl 6192
law 6196
subst 6195 5784 5724 5791 6197
+ 112 5780
+ 5747 113
= 6199 6200
spec 5788 5722 5789
spec 6201 5783 6202
subst 6191 6192 5725 6198 6203
refl 6187
law 6205
subst 6190 6186 5725 6204 6206
+ 112 5773
+ 5744 113
= 6208 6209
spec 5788 5719 5789
spec 6210 6162 6211
subst 6185 6187 5726 6207 6212
refl 6181
law 6214
subst 6184 6180 5726 6213 6215
+ 112 5766
+ 5742 113
= 6217 6218
spec 5788 5717 5789
spec 6219 6163 6220
subst 6179 6181 5727 6216 6221
refl 6175
law 6223
subst 6178 6174 5727 6222 6224
+ 112 5759
+ 5740 113
= 6226 6227
spec 5788 64 5789
spec 6228 6164 6229
subst 6173 6175 5728 6225 6230
= 5714 113
= 5713 1
* 1 112
+ 1 6234
+ 51 6235
* 6236 5783
* 5 127
+ 5 6238
+ 51 6239
* 6240 6167
= 6241 1
+ 5717 5910
+ 64 6243
+ 5783 6244
+ 5742 5912
+ 5740 6246
+ 6167 6247
= 6248 1
+ 5722 5718
+ 5719 6250
+ 5717 6251
+ 64 6252
+ 5 6253
+ 5747 5743
+ 5744 6255
+ 5742 6256
+ 5740 6257
+ 17 6258
= 6259 1
+ 5 6252
+ 64 6261
+ 17 6257
+ 5740 6263
= 6264 5759
= 6263 1
+ 5 6251
+ 5717 6267
+ 17 6256
+ 5742 6269
= 6270 5766
= 6269 1
+ 5 6250
+ 5719 6273
+ 17 6255
+ 5744 6275
= 6276 5773
+ 17 5780
+ 5747 25
= 6278 6279
spec 5332 5722 5333
spec 6280 5718 6281
refl 6274
law 6283
subst 6277 6273 6162 6282 6284
+ 17 5773
+ 5744 25
= 6286 6287
spec 5332 5719 5333
spec 6288 6250 6289
subst 6272 6274 6163 6285 6290
refl 6268
law 6292
subst 6271 6267 6163 6291 6293
+ 17 5766
+ 5742 25
= 6295 6296
spec 5332 5717 5333
spec 6297 6251 6298
subst 6266 6268 6164 6294 6299
refl 6262
law 6301
subst 6265 6261 6164 6300 6302
+ 17 5759
+ 5740 25
= 6304 6305
spec 5332 64 5333
spec 6306 6252 6307
subst 6260 6262 6165 6303 6308
+ 5718 6244
+ 5 6310
+ 5743 6247
+ 17 6312
= 6313 25
= 6312 1
+ 5718 6243
+ 64 6316
+ 5743 6246
+ 5740 6318
= 6319 5759
= 6318 1
+ 5718 5910
+ 5717 6322
+ 5743 5912
+ 5742 6324
= 6325 5766
= 6324 1
+ 5718 5722
+ 5719 6328
+ 5743 5747
+ 5744 6330
= 6331 5773
spec 5799 5722 5800
refl 6329
law 6334
subst 6332 6328 6250 6333 6335
+ 5743 5773
+ 5744 5797
= 6337 6338
+ 4902 8
+ 4902 1
+ 5 6341
= 6340 6342
all 6343
spec 34 5718 882
spec 6344 5719 6345
spec 6339 5722 6346
subst 6327 6329 6251 6336 6347
refl 6323
law 6349
subst 6326 6322 6251 6348 6350
+ 5743 5766
+ 5742 5797
= 6352 6353
spec 6344 5717 6345
spec 6354 5910 6355
subst 6321 6323 6252 6351 6356
refl 6317
law 6358
subst 6320 6316 6252 6357 6359
+ 5743 5759
+ 5740 5797
= 6361 6362
spec 6344 64 6345
spec 6363 6243 6364
subst 6315 6317 6253 6360 6365
refl 6311
law 6367
subst 6314 6310 6253 6366 6368
+ 6167 1
+ 17 5797
= 6370 6371
spec 4980 5718 4981
spec 6372 6244 6373
subst 6249 6311 6254 6369 6374
subst 6249 6254 6165 6309 6375
* 51 5783
* 6235 5783
+ 6377 6378
* 51 6167
* 6239 6167
+ 6380 6381
= 6382 1
+ 5783 6378
+ 6167 6381
= 6385 6370
= 6381 1
+ 5717 5722
+ 6118 6388
+ 5742 5747
+ 6120 6390
= 6391 1
+ 5719 6388
+ 64 6393
+ 5744 6390
+ 5740 6395
= 6396 5759
+ 5744 5766
+ 5742 5773
= 6398 6399
+ 5840 1
+ 5 6401
= 5843 6402
all 6403
spec 34 5719 882
spec 6404 5717 6405
spec 6400 5722 6406
refl 6394
law 6408
subst 6397 6393 6243 6407 6409
spec 6123 6388 6124
subst 6392 6394 6244 6410 6411
* 6234 5783
+ 6128 6413
* 5 6167
* 6238 6167
+ 6415 6416
= 6417 1
+ 6118 6413
+ 6120 6416
= 6420 6121
= 6416 1
* 6234 5
* 6234 5718
+ 6423 6424
* 6238 17
* 6238 5743
+ 6426 6427
= 6428 1
+ 5717 6424
+ 5742 6427
= 6431 5766
= 6427 1
* 112 5718
* 1 6434
* 127 5743
* 5 6436
= 6437 59
= 6436 1
* 348 112
* 5711 127
= 6441 5579
refl 6440
law 6443
subst 6442 348 5718 6139 6444
= 1 6441
* 5711 1
* 127 238
= 6447 6448
all 5601
spec 86 112 882
spec 6450 17 6451
spec 6449 112 6452
subst 6446 6440 6434 6453 6444
subst 6439 6440 5966 6445 6454
subst 6439 5966 5721 5980 6455
refl 6435
law 6457
subst 6438 6434 5721 6456 6458
* 6238 1
* 5 5587
= 6460 6461
spec 85 112 5584
spec 6462 5718 6463
subst 6433 6435 5722 6459 6464
refl 6430
law 6466
subst 6432 6424 5722 6465 6467
+ 1 6427
= 6428 6469
= 6426 1
* 1 148
* 5 146
= 6473 59
spec 6137 5 6138
refl 6472
law 6476
subst 6474 148 5716 6475 6477
spec 6462 5 6463
subst 6471 6472 5717 6478 6479
refl 6425
law 6481
subst 6470 6423 5717 6480 6482
subst 6429 6430 6388 6468 6483
* 6238 25
+ 6426 6460
= 6485 6486
* 17 364
* 6488 8
* 6488 5
* 6488 1
+ 6490 6491
= 6489 6492
all 6493
spec 74 6234 882
spec 6494 5 6495
spec 6487 5718 6496
subst 6422 6425 6388 6484 6497
refl 6419
law 6499
subst 6421 6413 6388 6498 6500
+ 1 6416
= 6417 6502
refl 6414
law 6504
subst 6503 6128 6118 6133 6505
subst 6418 6419 6389 6501 6506
* 6239 1
+ 59 6460
= 6508 6509
spec 79 6234 5154
spec 6510 5783 6511
subst 6387 6414 6389 6507 6512
subst 6387 6389 6244 6412 6513
refl 6384
law 6515
subst 6386 6378 6244 6514 6516
+ 1 6381
= 6382 6518
= 6380 1
* 51 5718
+ 5549 6521
* 51 5743
+ 4594 6523
= 6524 1
+ 5 6521
+ 17 6523
= 6527 25
spec 56 5718 882
refl 6526
law 6530
subst 6528 6521 5718 6529 6531
+ 1 6523
= 6524 6533
spec 56 5 882
refl 6522
law 6536
subst 6534 5549 5 6535 6537
subst 6525 6526 5783 6532 6538
* 51 25
+ 4594 55
= 6540 6541
* 51 8
+ 5549 55
= 6543 6544
all 6545
spec 74 51 882
spec 6546 5 6547
spec 6542 5718 6548
subst 6520 6522 5783 6539 6549
refl 6379
law 6551
subst 6519 6377 5783 6550 6552
subst 6383 6384 6245 6517 6553
* 6240 1
+ 55 6508
= 6555 6556
spec 5245 6235 5246
spec 6557 5783 6558
subst 6242 6379 6245 6554 6559
subst 6242 6245 6165 6376 6560
* 6236 445
* 6240 5712
= 6563 6555
refl 6562
law 6565
subst 6564 445 5783 6143 6566
* 1 5712
= 5713 6568
= 666 1
+ 6235 51
+ 6239 51
= 6572 1
+ 51 6234
+ 1 6574
+ 5 216
+ 51 8
= 6576 6577
spec 34 1 882
spec 33 51 6579
spec 6578 6234 6580
+ 6234 51
+ 1 6582
+ 6238 51
+ 5 6584
= 6585 8
+ 6238 1
+ 1 6238
= 6587 6588
spec 15 6234 882
spec 6589 51 6590
refl 6583
law 6592
subst 6586 6582 6574 6591 6593
+ 6239 1
+ 5 6587
= 6595 6596
spec 22 6234 5023
spec 6597 51 6598
subst 6573 6583 6575 6594 6599
subst 6573 6575 6236 6581 6600
s 6235
= 1 6572
+ 6235 0
s 6604
+ 6239 0
s 6606
= 6607 193
add0 6235
law 6609
refl 6605
law 6611
subst 6608 6604 6235 6610 6612
addS 6235 0
law 6614
subst 6573 6605 6602 6613 6615
refl 6571
law 6617
subst 6603 6571 6602 6616 6618
= 666 193
= 568 1
* 5885 1
* 5223 5
= 6623 1
+ 55 238
+ 5549 5941
= 6626 1
+ 1 238
+ 5 5941
= 6629 8
spec 6137 1 6138
refl 6628
law 6632
subst 6630 238 6234 6631 6633
+ 1 5941
= 6626 6635
refl 6625
law 6637
subst 6636 55 1 5646 6638
subst 6627 6628 6235 6634 6639
* 5223 1
+ 55 5587
= 6641 6642
spec 5245 112 5246
spec 6643 1 6644
subst 6624 6625 6235 6640 6645
= 568 64
refl 288
law 6648
subst 6647 283 5885 6111 6649
subst 6621 6622 6235 6646 6650
refl 444
law 6652
subst 6620 288 6235 6651 6653
subst 6570 6602 6571 6619 6654
subst 6570 6571 6236 6601 6655
refl 446
law 6657
subst 6569 444 6236 6656 6658
subst 6233 6562 6237 6567 6659
subst 6233 6237 6165 6561 6660
refl 447
law 6662
subst 6232 446 6165 6661 6663
subst 5715 6166 5728 6231 6664
subst 5715 5728 451 6161 6665
gen 6666
gen 6667
gen 6668
gen 6669
mp 456 5710 6670
intro 6671
imp 423 4412
all 6673
imp 6674 89
all 6675
imp 6676 89
imp 204 6677
all 6678
spec 6678 1 882
mp 92 6680 2015
intro 6681
imp 287 4412
all 6683
imp 6684 89
all 6685
imp 6686 89
imp 379 6687
imp 6678 6688
all 6689
= 7 0
imp 6691 89
all 6692
imp 6693 89
imp 6694 434
all 6695
imp 6696 89
all 6697
imp 6698 89
imp 97 6699
ind 6678
* 6 112
s 6702
* 6703 1
* 303 0
s 6705
= 6704 6706
imp 6707 89
all 6708
imp 6709 89
imp 6694 6710
all 6711
spec 6697 0 882
spec 181 1 882
imp 97 186
imp 2863 6715
= 665 17
imp 6717 89
all 6718
imp 6719 89
imp 108 2903
imp 6720 6721
all 6722
spec 125 193 882
spec 6723 0 6724
spec 6716 1 6725
mp 6694 6726 882
spec 97 1 882
mp 97 6727 6728
mp 180 6714 6729
intro 6730
dne 6731
intro 6732
gen 6733
mp 6712 6713 6734
intro 6735
intro 6736
mp 6700 6701 6737
spec 3586 5 3587
mp 102 6739 3589
mp 379 6740 882
mp 204 882 6741
= 7 561
imp 6743 89
all 6744
imp 6745 89
* 764 17
s 6747
= 4422 6748
imp 6749 89
all 6750
imp 6751 89
imp 6746 6752
all 6753
imp 6754 89
all 6755
imp 6756 89
* 384 5
= 6758 4637
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
= 169 112
imp 6765 89
all 6766
imp 6767 89
* 514 5
= 6769 4648
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 4403 6776
imp 4575 6777
imp 3017 6778
imp 3010 6779
imp 890 3064
imp 229 6781
all 6782
* 685 5
s 4680
= 6784 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 379 6792
imp 3153 6793
imp 6783 6794
imp 3060 6795
all 6796
= 216 519
imp 6798 89
all 6799
imp 6800 89
= 59 690
imp 6802 89
all 6803
imp 6804 89
imp 363 6805
imp 229 6806
all 6807
* 2293 5
* 3245 1
s 6810
= 6809 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 379 6818
imp 375 6819
imp 6808 6820
imp 6801 6821
all 6822
all 6823
spec 400 112 882
spec 6824 17 6825
spec 6797 17 6826
spec 6780 5 6827
mp 359 6828 882
mp 371 6829 882
spec 92 17 882
mp 2001 6830 6831
mp 6768 6832 882
= 7 563
imp 6834 89
all 6835
imp 6836 89
* 914 17
s 6838
= 4814 6839
imp 6840 89
all 6841
imp 6842 89
imp 6837 6843
all 6844
imp 6845 89
all 6846
imp 6847 89
= 7 897
imp 6849 89
all 6850
imp 6851 89
* 3346 1
* 947 17
s 6854
= 6853 6855
imp 6856 89
all 6857
imp 6858 89
imp 6852 6859
all 6860
imp 6861 89
all 6862
imp 6863 89
* 127 6839
+ 6865 17
* 914 6866
s 6867
= 4814 6868
imp 6869 89
all 6870
imp 6871 89
imp 6837 6872
all 6873
* 17 4637
+ 6875 1
spec 6862 6876 882
* 2293 1
= 6878 5
imp 6879 89
all 6880
imp 6881 89
s 4892
* 4471 6883
* 112 6883
+ 6885 5
* 764 6886
s 6887
= 1 6868
* 914 1
s 6890
* 127 6891
+ 6892 1
* 914 6893
s 6894
* 4788 6891
= 6895 6896
* 947 1
s 6898
* 5 6899
+ 6900 1
* 947 6901
s 6902
* 947 5
s 6904
* 6905 6899
= 6903 6906
all 6907
spec 411 764 882
spec 6908 112 6909
spec 6897 5 6910
refl 6888
law 6912
subst 6889 6888 6884 6911 6913
= 1 127
imp 6915 89
* 4788 6839
= 4814 6917
imp 6918 89
all 6919
imp 6920 89
* 947 364
s 6922
= 6878 6923
imp 6924 89
all 6925
imp 6926 89
* 6923 5
= 6878 6928
imp 6929 89
all 6930
imp 6931 89
imp 6927 6932
= 4740 17
imp 6934 89
all 6935
imp 6936 89
= 4740 69
imp 6938 89
all 6939
imp 6940 89
imp 6937 6941
all 6942
* 193 512
s 6944
spec 249 6945 882
spec 6943 4471 6946
spec 6933 6883 6947
= 7 364
imp 6949 89
all 6950
imp 6951 89
= 6853 6923
imp 6953 89
all 6954
imp 6955 89
imp 980 6956
spec 6957 1 882
spec 209 127 4355
spec 252 1 882
spec 251 127 6960
mp 6837 6961 882
mp 2333 6959 6962
mp 6916 6963 882
mp 6952 6958 6964
mp 4818 6948 6965
mp 6921 882 6966
intro 6967
* 947 112
s 6969
* 6923 6970
= 6853 6971
imp 6972 89
all 6973
imp 6974 89
subst 3818 1 127 882 3942
* 897 690
s 6977
* 6978 1
= 6979 5
imp 6980 89
all 6981
imp 6982 89
* 6883 4471
= 1 6917
* 4788 1
* 1 4788
= 6986 6987
spec 66 4471 882
spec 6988 6883 6989
refl 6884
law 6991
subst 6985 6884 6984 6990 6992
* 563 519
s 6994
* 6995 1
= 6996 6839
imp 6997 89
all 6998
imp 6999 89
= 6979 6970
imp 7001 89
all 7002
imp 7003 89
* 6970 5
= 6979 7005
imp 7006 89
all 7007
imp 7008 89
imp 7004 7009
* 930 723
s 7011
* 7012 1
= 7013 17
imp 7014 89
all 7015
imp 7016 89
= 7013 69
imp 7018 89
all 7019
imp 7020 89
imp 7017 7021
all 7022
* 561 512
s 7024
spec 249 7025 882
spec 7023 6883 7026
spec 7010 4471 7027
* 7025 17
= 7029 6883
spec 6998 17 882
mp 7030 7031 882
intro 7032
mp 7000 7028 7033
subst 6983 6984 6884 6993 7034
subst 6975 127 1 6976 7035
mp 6921 882 7036
intro 7037
mp 6916 6968 7038
intro 7039
dne 7040
subst 6882 6884 6888 6914 7041
intro 7042
gen 7043
mp 6874 6877 7044
intro 7045
mp 6864 882 7046
intro 7047
gen 7048
mp 6761 882 7049
intro 7050
dne 7051
mp 6848 882 7052
intro 7053
gen 7054
mp 6764 6833 7055
intro 7056
dne 7057
mp 6757 882 7058
intro 7059
gen 7060
mp 6676 6742 7061
intro 7062
dne 7063
intro 7064
intro 7065
gen 7066
mp 6690 6738 7067
mp 6679 6682 7068
intro 7069
intro 7070
gen 7071
gen 7072
mp 443 6672 7073
intro 7074
s 148
* 17 7076
+ 7077 5
* 112 7078
s 7079
= 7080 1
* 17 17
* 5 7082
* 1 7083
* 1 17
+ 7085 5740
+ 7084 7086
+ 51 7087
s 348
* 7089 7076
= 1 7090
= 7090 1
+ 51 5740
+ 51 7085
* 7093 7094
+ 51 5718
+ 51 5716
* 7096 7097
= 7098 1
+ 7084 5740
+ 7094 7100
* 5 5721
+ 7102 5718
+ 7097 7103
= 7104 1
+ 7085 7100
+ 51 7106
+ 5716 7103
+ 51 7108
= 7109 216
+ 7102 1
+ 5716 7111
+ 5716 1
+ 7102 7113
= 7112 7114
+ 5741 8
+ 5741 1
+ 5 7117
= 7116 7118
all 7119
spec 34 7085 882
spec 7120 7084 7121
spec 7115 5740 7122
refl 7107
law 7124
subst 7110 7106 7087 7123 7125
+ 7097 1
+ 51 7113
= 7127 7128
+ 5241 1
= 7130 6577
all 7131
spec 23 51 882
spec 7132 7085 7133
spec 7129 7100 7134
subst 7105 7107 7088 7126 7135
* 51 7094
* 5740 7094
+ 7137 7138
* 51 7097
* 5718 7097
+ 7140 7141
= 7142 1
+ 7094 7138
+ 7097 7141
= 7145 7127
= 7141 1
+ 5740 7084
+ 5718 1
+ 1 5718
= 7149 7150
spec 15 5740 882
spec 7151 7084 7152
* 5740 7085
+ 6038 7154
* 5718 51
* 5718 5716
+ 7156 7157
= 7158 1
+ 5740 7154
+ 5718 7157
= 7161 7149
= 7157 1
* 1 7082
* 5 7164
* 5 5720
* 17 7166
= 7167 1
* 64 7082
spec 6047 7082 6048
* 59 7082
* 69 5720
* 1 5720
= 7172 7173
= 70 7085
spec 66 5 882
spec 7175 1 7176
refl 7171
law 7178
subst 7174 59 64 7177 7179
= 1 7172
* 148 1
* 112 59
= 7182 7183
all 7184
spec 86 5 882
spec 7185 1 7186
spec 84 7082 7187
subst 7181 7171 7165 7188 7179
subst 7168 7171 7169 7180 7189
subst 7168 7169 7084 7170 7190
* 17 7085
* 5 7192
* 112 5716
* 17 7194
= 7195 70
= 7194 1
* 7085 17
* 5716 1
* 5 238
= 7199 7200
spec 85 17 5584
spec 7201 17 7202
* 70 17
* 148 112
= 7205 6234
= 238 6234
spec 66 17 882
spec 7207 1 7208
refl 7204
law 7210
subst 7206 70 7085 7209 7211
= 1 7205
spec 5977 1 5978
spec 7184 17 7214
subst 7213 7204 7192 7215 7211
subst 7197 7204 7198 7212 7216
subst 7197 7198 7164 7203 7217
refl 7193
law 7219
subst 7196 7192 7164 7218 7220
* 17 238
= 6065 7222
spec 7185 17 7186
spec 7223 7085 7224
subst 7163 7193 7165 7221 7225
subst 7163 7165 7084 7191 7226
refl 7160
law 7228
subst 7162 7154 7084 7227 7229
+ 1 7157
= 7158 7231
spec 53 5740 882
refl 7155
law 7234
subst 7232 6038 5740 7233 7235
subst 7159 7160 7148 7230 7236
* 5718 216
+ 7156 6065
= 7238 7239
* 5743 8
* 5743 5
+ 7242 5971
= 7241 7243
all 7244
spec 74 5740 882
spec 7245 51 7246
spec 7240 7085 7247
subst 7147 7155 7148 7237 7248
subst 7147 7148 7100 7153 7249
refl 7144
law 7251
subst 7146 7138 7100 7250 7252
+ 1 7141
= 7142 7254
= 7140 1
* 51 51
* 51 7085
+ 7257 7258
* 51 5716
+ 7257 7260
= 7261 1
+ 51 7258
+ 51 7260
= 7264 216
spec 56 7085 882
refl 7263
law 7267
subst 7265 7258 7085 7266 7268
+ 1 7260
= 7261 7270
spec 56 51 882
refl 7259
law 7273
subst 7271 7257 51 7272 7274
subst 7262 7263 7094 7269 7275
* 51 216
+ 7257 55
= 7277 7278
spec 6546 51 6547
spec 7279 7085 7280
subst 7256 7259 7094 7276 7281
refl 7139
law 7283
subst 7255 7137 7094 7282 7284
subst 7143 7144 7101 7253 7285
* 7096 1
+ 55 6065
= 7287 7288
spec 5245 5740 5246
spec 7289 7094 7290
subst 7099 7139 7101 7286 7291
subst 7099 7101 7088 7136 7292
* 7093 402
* 7096 7076
= 7295 7287
= 7076 1
+ 7085 51
+ 1 5716
= 7113 7299
spec 15 7085 882
spec 7300 51 7301
s 7085
+ 5716 51
= 1 7304
= 7304 1
+ 7085 0
s 7307
+ 5716 0
s 7309
= 7310 193
add0 7085
law 7312
refl 7308
law 7314
subst 7311 7307 7085 7313 7315
addS 7085 0
law 7317
subst 7306 7308 7303 7316 7318
refl 7298
law 7320
subst 7305 7298 7303 7319 7321
= 7076 193
refl 402
law 7324
subst 7323 70 7085 7209 7325
subst 7297 7303 7298 7322 7326
subst 7297 7298 7094 7302 7327
refl 7294
law 7329
subst 7296 402 7094 7328 7330
* 1 7076
= 7090 7332
= 7089 1
+ 5740 51
spec 7151 51 7152
s 5740
+ 5718 51
= 1 7338
= 7338 1
+ 5740 0
s 7341
+ 5718 0
s 7343
= 7344 193
add0 5740
law 7346
refl 7342
law 7348
subst 7345 7341 5740 7347 7349
addS 5740 0
law 7351
subst 7340 7342 7337 7350 7352
refl 7335
law 7354
subst 7339 7335 7337 7353 7355
= 7089 193
spec 7207 5 7208
refl 407
law 7359
subst 7357 69 5740 7358 7360
subst 7334 7337 7335 7356 7361
subst 7334 7335 7093 7336 7362
refl 408
law 7364
subst 7333 407 7093 7363 7365
subst 7092 7294 7095 7331 7366
subst 7092 7095 7088 7293 7367
subst 7091 408 7088 7368 7365
+ 7087 51
+ 5716 5718
+ 7102 7371
+ 7372 51
= 7373 1
+ 51 7086
+ 7084 7375
+ 7102 216
+ 51 7111
= 7377 7378
* 17 5746
+ 7380 8
+ 7380 1
+ 5 7382
= 7381 7383
all 7384
spec 34 7084 882
spec 7385 51 7386
spec 7379 7086 7387
+ 7086 51
+ 7084 7389
+ 7371 51
+ 7102 7391
= 7392 7111
= 7391 1
+ 7085 7093
+ 5716 216
= 7396 7128
spec 7120 51 7121
spec 7397 5740 7398
+ 7085 7335
+ 5716 7338
= 7401 7113
refl 7400
law 7403
subst 7402 7335 7093 7336 7404
+ 7371 1
+ 5716 7149
= 7406 7407
+ 5741 5
+ 7409 1
= 7410 7116
all 7411
spec 23 7085 882
spec 7412 5740 7413
spec 7408 51 7414
subst 7394 7400 7395 7405 7415
subst 7394 7395 7375 7399 7416
refl 7390
law 7418
subst 7393 7389 7375 7417 7419
+ 7372 1
+ 7102 7406
= 7421 7422
+ 7380 5
+ 7424 1
= 7425 7381
all 7426
spec 23 7084 882
spec 7427 7086 7428
spec 7423 51 7429
subst 7374 7390 7376 7420 7430
subst 7374 7376 7088 7388 7431
s 7087
= 1 7373
+ 7087 0
s 7435
+ 7372 0
s 7437
= 7438 193
add0 7087
law 7440
refl 7436
law 7442
subst 7439 7435 7087 7441 7443
addS 7087 0
law 7445
subst 7374 7436 7433 7444 7446
refl 7370
law 7448
subst 7434 7370 7433 7447 7449
= 7080 193
= 7079 1
* 1 5740
+ 7453 5
+ 1 7454
* 17 7455
* 5 5718
+ 7457 17
+ 5 7458
* 112 7459
= 7460 1
* 17 7454
+ 70 7462
* 112 7458
+ 148 7464
= 7465 1
+ 7085 7462
+ 5716 7464
= 7468 7113
= 7464 1
* 17 7453
+ 7471 69
* 112 7457
+ 7473 348
= 7474 1
+ 7084 69
+ 7102 348
= 7477 7111
refl 7476
law 7479
subst 7478 69 5740 7358 7480
+ 1 348
= 7474 7482
= 7473 1
* 17 5740
* 1 7485
* 5 6434
= 7487 59
= 6434 1
* 5740 17
spec 7223 17 7224
* 69 17
= 6440 6234
refl 7492
law 7494
subst 7493 69 5740 7358 7495
= 1 6440
* 348 1
* 112 70
= 7498 7499
spec 5977 5 5978
spec 7500 17 7501
subst 7497 7492 7485 7502 7495
subst 7489 7492 7490 7496 7503
subst 7489 7490 7083 7491 7504
refl 7486
law 7506
subst 7488 7485 7083 7505 7507
* 7085 5740
spec 7201 5740 7202
* 70 5740
* 148 5718
= 7512 5719
refl 7511
law 7514
subst 7513 70 7085 7209 7515
= 1 7512
spec 7184 5740 7214
subst 7517 7511 7471 7518 7515
subst 7484 7511 7509 7516 7519
subst 7484 7509 7486 7510 7520
subst 7484 7486 7084 7508 7521
refl 7472
law 7523
subst 7483 7471 7084 7522 7524
subst 7475 7476 7100 7481 7525
+ 7457 1
* 112 7527
+ 7473 238
= 7528 7529
spec 5944 7453 5945
spec 7530 5 7531
subst 7470 7472 7100 7526 7532
refl 7467
law 7534
subst 7469 7462 7100 7533 7535
+ 1 7464
= 7465 7537
refl 7463
law 7539
subst 7538 70 7085 7209 7540
subst 7466 7467 7106 7536 7541
spec 5944 1 5945
spec 5090 7454 7543
subst 7461 7463 7106 7542 7544
subst 7461 7106 7087 7123 7545
= 7079 238
= 7078 1
+ 7454 1
+ 7458 5
= 7550 1
+ 7453 13
+ 7457 8
+ 5 7527
= 7553 7554
* 17 5743
+ 7556 8
+ 7556 1
+ 5 7558
= 7557 7559
all 7560
spec 34 7453 882
spec 7561 1 7562
spec 7555 5 7563
+ 7453 8
+ 7457 18
= 7566 7527
refl 7565
law 7568
subst 7567 8 13 5290 7569
+ 7458 1
+ 7457 25
= 7571 7572
+ 7556 5
+ 7574 1
= 7575 7557
all 7576
spec 23 7453 882
spec 7577 5 7578
spec 7573 1 7579
subst 7551 7565 7552 7570 7580
subst 7551 7552 7455 7564 7581
= 7078 13
= 7077 1
* 5 7094
* 17 7097
= 7586 1
+ 5 7453
spec 4381 7453 4382
* 5 7085
+ 5074 7590
* 17 5716
+ 5077 7592
= 7593 1
+ 5 7590
+ 17 7592
= 7596 25
= 7592 1
* 64 17
spec 6047 17 6048
* 59 17
* 69 112
= 7602 6234
refl 7601
law 7604
subst 7603 59 64 7177 7605
= 1 7602
spec 84 17 7187
subst 7607 7601 7590 7608 7605
subst 7598 7601 7599 7606 7609
subst 7598 7599 7453 7600 7610
refl 7595
law 7612
subst 7597 7590 7453 7611 7613
+ 1 7592
= 7593 7615
refl 7591
law 7617
subst 7616 5074 5 5100 7618
subst 7594 7595 7588 7614 7619
spec 5107 7085 5108
subst 7587 7591 7588 7620 7621
subst 7587 7588 7454 7589 7622
= 7077 70
refl 403
law 7625
subst 7624 402 7094 7328 7626
subst 7584 7585 7454 7623 7627
refl 404
law 7629
subst 7583 403 7454 7628 7630
subst 7548 7549 7455 7582 7631
refl 405
law 7633
subst 7547 404 7455 7632 7634
subst 7452 7456 7087 7546 7635
refl 406
law 7637
subst 7451 405 7087 7636 7638
subst 7081 7433 7370 7450 7639
subst 7081 7370 7088 7432 7640
subst 7081 7088 408 7369 7641
gen 7642
gen 7643
gen 7644
mp 412 7075 7645
intro 7646
* 2695 5
* 7025 1
s 7649
= 7648 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
= 58 364
imp 7658 89
all 7659
spec 3016 193 882
spec 220 1 882
mp 220 7661 7662
= 113 127
imp 7664 89
all 7665
imp 7666 89
imp 635 186
imp 2829 7668
spec 6723 17 6724
spec 7669 112 7670
+ 193 5
= 7672 17
spec 421 5 882
+ 6 17
= 7675 1
+ 51 13
+ 168 5
= 1 7678
= 7678 1
+ 51 17
+ 7681 5
= 7682 1
+ 51 18
= 7684 216
refl 6577
law 7686
subst 7685 8 13 5290 7687
+ 7681 1
+ 51 25
= 7689 7690
spec 7132 5 7133
spec 7691 1 7692
subst 7683 6577 7677 7688 7693
= 7678 13
= 168 1
+ 5 51
spec 4381 51 4382
+ 17 51
= 1 7699
= 7699 1
+ 5 0
s 7702
+ 17 0
s 7704
= 7705 193
add0 5
law 7707
refl 7703
law 7709
subst 7706 7702 5 7708 7710
addS 5 0
law 7712
subst 7701 7703 6 7711 7713
refl 7697
law 7715
subst 7700 7697 6 7714 7716
subst 7696 7697 5241 7698 7717
refl 7
law 7719
subst 7695 6 5241 7718 7720
subst 7680 7130 7677 7694 7721
subst 7679 7 7677 7722 7720
+ 216 5
spec 7132 1 7133
spec 7131 5 7725
= 7675 42
= 6 1
+ 1 51
spec 15 1 882
spec 14 51 7730
= 1 7697
= 7697 1
+ 1 0
s 7734
= 7703 193
add0 1
law 7737
refl 7735
law 7739
subst 7736 7734 1 7738 7740
addS 1 0
law 7742
subst 7733 7735 193 7741 7743
refl 7729
law 7745
subst 7732 7729 193 7744 7746
subst 7728 7729 216 7731 7747
refl 7672
law 7749
subst 7727 193 216 7748 7750
subst 7676 7724 7677 7726 7751
subst 7676 7677 7 7723 7752
subst 7676 7 17 882 7753
mp 7673 7674 7754
intro 7755
mp 423 7671 7756
mp 7667 7757 882
mp 4403 7663 7758
* 3179 5
s 6996
= 7760 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
* 2695 1
* 2694 2694
* 2694 7770
s 7771
= 7769 7772
imp 7773 89
all 7774
= 216 2694
imp 7776 89
all 7777
imp 7778 89
spec 346 380 882
= 216 568
imp 7781 89
all 7782
imp 7783 89
imp 229 7784
imp 4583 7785
spec 236 168 882
spec 7786 364 7787
mp 4579 7788 4615
mp 3060 7789 882
mp 7779 7780 7790
* 749 5
s 6979
= 7792 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
* 561 17
* 561 3178
* 7801 7802
+ 7803 5
* 3179 7804
= 7805 7761
imp 7806 89
all 7807
imp 7808 89
* 283 5
* 283 2694
* 7810 7811
+ 7812 1
spec 7798 7813 882
* 2695 7813
* 7025 7812
s 7816
= 7815 7817
spec 7807 7812 882
= 7805 1
* 2695 7812
+ 7821 7769
* 3179 7803
+ 7823 7760
= 7824 1
+ 7821 7772
* 3178 3178
* 3178 7827
s 7828
+ 7823 7829
= 7830 1
* 513 7812
s 7832
+ 7821 7833
* 3068 7803
s 7835
+ 7823 7836
= 7837 1
+ 2695 513
* 7839 7812
s 7840
+ 3179 3068
* 7842 7803
s 7843
* 1 7803
s 7845
= 7844 7846
= 1 6995
= 6995 1
+ 283 168
* 7850 512
s 7851
+ 561 283
* 7853 519
s 7854
= 7855 1
+ 2694 513
s 7857
= 1 7842
+ 3179 1
+ 3178 1
s 7861
= 7860 7862
spec 11 2694 882
spec 7863 513 7864
refl 7839
law 7866
subst 7859 7839 7858 7865 7867
= 7855 193
* 7853 1
+ 571 288
= 7870 7871
+ 563 5
* 7873 1
+ 3814 59
= 7874 7875
all 7876
spec 80 283 882
spec 7877 168 7878
spec 7872 512 7879
refl 7852
law 7881
subst 7869 7851 7857 7880 7882
subst 7856 7858 7839 7868 7883
* 1 519
s 7885
= 6995 7886
+ 283 17
s 7888
= 1 7853
addS 283 17
law 7891
refl 7850
law 7893
subst 7890 7850 7889 7892 7894
= 563 193
+ 561 112
= 1 7897
refl 7888
law 7899
subst 7898 7888 127 882 7900
refl 561
law 7902
subst 7896 127 7888 7901 7903
subst 5253 7889 7850 7895 7904
refl 7025
law 7906
subst 7887 561 7850 7905 7907
subst 7849 7852 7839 7884 7908
subst 7848 7025 7839 7909 7907
refl 7841
law 7911
subst 7847 7839 7025 7910 7912
+ 7821 7832
s 7914
+ 7823 7835
s 7916
= 7917 193
= 1 7843
* 7842 1
* 3179 1
* 3068 1
+ 7921 7922
= 7920 7923
+ 749 5
* 7925 1
* 749 1
+ 7927 59
= 7926 7928
all 7929
spec 80 2695 882
spec 7930 513 7931
spec 7924 7812 7932
refl 7840
law 7934
subst 7919 7840 7914 7933 7935
refl 7915
law 7937
subst 7918 7914 7840 7936 7938
addS 7821 7832
law 7940
subst 7838 7915 7841 7939 7941
subst 7838 7841 7817 7913 7942
+ 7823 193
= 7830 7944
= 1 7835
= 7835 1
* 168 7810
* 512 7811
* 7948 7949
* 519 7802
* 1 7951
= 7952 7828
* 283 7801
= 1 7954
= 7954 1
* 168 5
* 283 7957
* 283 17
* 561 7959
= 7960 571
refl 7958
law 7962
subst 7961 7957 512 882 7963
+ 7457 5716
+ 5740 7965
+ 5 7966
= 1 7960
= 7960 1
+ 5 5740
* 5885 7970
* 5223 5723
= 7972 1
+ 7970 7965
+ 5723 1
+ 17 7149
= 7975 7976
spec 4980 5740 4981
spec 7977 7965 7978
* 51 7970
* 112 7970
+ 7980 7981
* 51 5723
* 127 5723
+ 7983 7984
= 7985 1
+ 7970 7981
+ 5723 7984
= 7988 7975
= 7984 1
+ 5716 7457
+ 1 5741
= 7117 7992
spec 15 5716 882
spec 7993 7457 7994
* 112 5740
+ 148 7996
* 127 5718
+ 146 7998
= 7999 1
+ 5716 7996
+ 5741 7998
= 8002 7117
= 7998 1
* 5 348
* 17 5711
= 8006 70
refl 8005
law 8008
subst 8007 348 5718 6139 8009
* 5716 17
* 5741 1
* 17 5587
= 8012 8013
spec 7185 112 7186
spec 8014 17 8015
* 148 17
* 146 112
= 8018 6234
refl 8017
law 8020
subst 8019 148 5716 6475 8021
= 1 8018
* 146 1
* 127 70
= 8024 8025
spec 6450 5 6451
spec 8026 17 8027
subst 8023 8017 7996 8028 8021
subst 8004 8017 8011 8022 8029
subst 8004 8011 8005 8016 8030
subst 8004 8005 7457 8010 8031
refl 8001
law 8033
subst 8003 7996 7457 8032 8034
+ 1 7998
= 7999 8036
refl 7997
law 8038
subst 8037 148 5716 6475 8039
subst 8000 8001 7991 8035 8040
* 127 25
+ 146 5587
= 8042 8043
* 364 8
+ 5589 5238
= 8045 8046
all 8047
spec 74 112 882
spec 8048 5 8049
spec 8044 5740 8050
subst 7990 7997 7991 8041 8051
subst 7990 7991 7965 7995 8052
refl 7987
law 8054
subst 7989 7981 7965 8053 8055
+ 1 7984
= 7985 8057
= 7983 1
* 51 5740
+ 5549 8060
+ 4594 6521
= 8062 1
+ 5 8060
+ 17 6521
= 8065 25
spec 56 5740 882
refl 8064
law 8068
subst 8066 8060 5740 8067 8069
+ 1 6521
= 8062 8071
refl 8061
law 8073
subst 8072 5549 5 6535 8074
subst 8063 8064 7970 8070 8075
spec 6542 5740 6548
subst 8059 8061 7970 8076 8077
refl 7982
law 8079
subst 8058 7980 7970 8078 8080
subst 7986 7987 7974 8056 8081
spec 6643 7970 6644
subst 7973 7982 7974 8082 8083
subst 7973 7974 7967 7979 8084
* 5885 7957
* 5223 7959
= 8087 6641
= 7959 1
* 7681 5
* 5885 17
= 8091 1
+ 5549 69
+ 4594 348
= 8094 1
+ 5 69
+ 17 348
= 8097 25
refl 8096
law 8099
subst 8098 69 5740 7358 8100
= 8094 7482
refl 8093
law 8103
subst 8102 5549 5 6535 8104
subst 8095 8096 7970 8101 8105
= 6622 6625
spec 5245 17 5246
spec 8107 5 8108
subst 8092 8093 7970 8106 8109
= 7959 7085
= 283 1
spec 2629 51 2630
= 1 6093
= 6093 1
= 6098 193
add0 17
law 8117
refl 7705
law 8119
subst 8116 7704 17 8118 8120
addS 17 0
law 8122
subst 8115 7705 168 8121 8123
refl 7699
law 8125
subst 8114 7699 168 8124 8126
subst 8112 7699 7681 8113 8127
refl 7957
law 8129
subst 8111 168 7681 8128 8130
subst 8089 8090 7970 8110 8131
refl 8086
law 8133
subst 8088 7957 7970 8132 8134
* 1 7959
= 7960 8136
subst 8137 283 5885 6111 7963
subst 7969 8086 7971 8135 8138
subst 7969 7971 7967 8085 8139
subst 7968 7958 7967 8140 7963
+ 5 5716
* 7681 8142
+ 17 5741
* 5885 8144
= 8145 1
+ 5740 7457
+ 8142 8147
+ 5718 7556
+ 8144 8149
= 8150 1
+ 5716 8147
+ 5 8152
+ 5741 8149
+ 17 8154
= 8155 25
= 8154 1
+ 5740 7991
+ 5741 7556
+ 5718 8159
= 8160 7149
refl 8158
law 8162
subst 8161 7991 7965 7995 8163
+ 5741 7149
+ 5718 7117
= 8165 8166
+ 5856 8
+ 5856 1
+ 5 8169
= 8168 8170
all 8171
spec 34 5716 882
spec 8172 5740 8173
spec 8167 7457 8174
subst 8157 8158 7966 8164 8175
refl 8153
law 8177
subst 8156 8152 7966 8176 8178
+ 8144 1
+ 17 7117
= 8180 8181
spec 4980 5716 4981
spec 8182 8147 8183
subst 8151 8153 7967 8179 8184
* 51 8142
* 17 8142
+ 8186 8187
* 51 8144
* 112 8144
+ 8189 8190
= 8191 1
+ 8142 8187
+ 8144 8190
= 8194 8180
= 8190 1
+ 69 7592
* 112 5741
+ 348 8198
= 8199 1
+ 5740 7592
+ 5718 8198
= 8202 7149
= 8198 1
* 5740 112
spec 7223 112 7224
* 348 127
= 8207 5579
refl 7602
law 8209
subst 8208 69 5740 7358 8210
= 1 8207
spec 7500 112 7501
subst 8212 7602 7592 8213 8210
subst 8204 7602 8205 8211 8214
subst 8204 8205 7457 8206 8215
refl 8201
law 8217
subst 8203 7592 7457 8216 8218
+ 1 8198
= 8199 8220
refl 8197
law 8222
subst 8221 69 5740 7358 8223
subst 8200 8201 8147 8219 8224
* 112 25
+ 348 238
= 8226 8227
spec 5944 5 5945
spec 8228 5716 8229
subst 8196 8197 8147 8225 8230
refl 8193
law 8232
subst 8195 8187 8147 8231 8233
+ 1 8190
= 8191 8235
= 8189 1
+ 5549 7260
* 51 5741
+ 4594 8239
= 8240 1
+ 5 7260
+ 17 8239
= 8243 25
spec 56 5716 882
refl 8242
law 8246
subst 8244 7260 5716 8245 8247
+ 1 8239
= 8240 8249
refl 8238
law 8251
subst 8250 5549 5 6535 8252
subst 8241 8242 8142 8248 8253
spec 6542 5716 6548
subst 8237 8238 8142 8254 8255
refl 8188
law 8257
subst 8236 8186 8142 8256 8258
subst 8192 8193 8148 8234 8259
spec 8107 8142 8108
subst 8146 8188 8148 8260 8261
subst 8146 8148 7967 8185 8262
* 7681 7810
* 5885 7801
= 8265 6622
= 7801 1
* 5885 5
* 5223 17
= 8269 1
+ 5549 148
+ 4594 146
= 8272 1
+ 5 148
+ 17 146
= 8275 25
refl 8274
law 8277
subst 8276 148 5716 6475 8278
+ 1 146
= 8272 8280
refl 8271
law 8282
subst 8281 5549 5 6535 8283
subst 8273 8274 8142 8279 8284
spec 6643 5 6644
subst 8270 8271 8142 8285 8286
= 7801 7085
refl 7810
law 8289
subst 8288 283 5885 6111 8290
subst 8267 8268 8142 8287 8291
refl 8264
law 8293
subst 8266 7810 8142 8292 8294
* 1 7801
= 7954 8296
refl 7948
law 8298
subst 8297 168 7681 8128 8299
subst 7956 8264 8143 8295 8300
subst 7956 8143 7967 8263 8301
subst 7956 7967 7958 8141 8302
subst 7956 7958 2694 7964 8303
subst 7955 7948 2694 8304 8299
* 3178 1
= 8306 7828
= 1 7951
= 7951 1
* 512 283
* 8310 2694
* 519 561
* 8312 3178
* 1 3178
= 8313 8314
* 519 1
= 8316 7885
spec 66 512 882
spec 8317 283 8318
refl 8311
law 8320
subst 8315 8310 2694 8319 8321
= 1 8313
* 8312 1
* 519 571
= 8324 8325
* 1717 1
* 690 59
= 8327 8328
all 8329
spec 86 512 882
spec 8330 283 8331
spec 8326 2694 8332
subst 8323 8311 7949 8333 8321
subst 8309 8311 7770 8322 8334
refl 7949
law 8336
subst 8308 7949 7770 8335 8337
refl 7771
law 8339
subst 8307 7770 7949 8338 8340
subst 7953 2694 7948 8305 8341
* 7801 1
* 3068 8343
* 7954 8316
= 8344 8345
* 4697 59
* 690 1
* 568 8348
= 8347 8349
all 8350
* 3810 59
* 2273 70
= 8352 8353
all 8354
all 8355
spec 354 168 882
spec 8356 512 8357
spec 8351 7810 8358
spec 8346 7811 8359
subst 7947 7950 7771 8342 8360
refl 7832
law 8362
subst 7946 7832 7771 8361 8363
refl 7826
law 8365
subst 7945 7771 7832 8364 8366
subst 7831 7834 7817 7943 8367
+ 7823 1
= 7824 8369
refl 7822
law 8371
subst 8370 7769 7772 882 8372
subst 7825 7826 7817 8368 8373
+ 7803 1
* 3179 8375
+ 7823 7921
= 8376 8377
* 749 8
+ 7792 7927
= 8379 8380
all 8381
spec 74 2695 882
spec 8382 7812 8383
spec 8378 1 8384
subst 7820 7822 7817 8374 8385
mp 7818 7819 8386
intro 8387
mp 7809 7814 8388
intro 8389
mp 7800 882 8390
intro 8391
gen 8392
mp 7775 7791 8393
intro 8394
dne 8395
mp 7768 882 8396
intro 8397
gen 8398
mp 7660 7759 8399
intro 8400
dne 8401
mp 7657 882 8402
intro 8403
gen 8404
mp 378 882 8405
intro 8406
dne 8407
intro 8408
intro 8409
intro 8410
intro 8411
gen 8412
gen 8413
gen 8414
gen 8415
mp 401 7647 8416
intro 8417
* 5711 69
= 8419 1
* 112 83
* 112 69
* 127 8422
= 8423 1
* 112 6046
* 146 148
= 1 8426
spec 8026 70 8027
refl 350
law 8429
subst 8427 350 8425 8428 8430
= 8423 5587
= 8422 1
* 17 148
= 1 8434
= 8434 1
= 8434 70
refl 6046
law 8438
subst 8437 70 7085 7209 8439
subst 8436 7590 7453 7611 8440
subst 8435 6046 7453 8441 8439
* 17 64
= 7996 1
* 1 69
= 8005 59
refl 8445
law 8447
subst 8446 69 5740 7358 8448
* 7085 5
spec 7201 5 7202
* 70 5
= 8017 7085
refl 8452
law 8454
subst 8453 70 7085 7209 8455
= 1 8017
spec 7184 5 7214
subst 8457 8452 8443 8458 8455
subst 8444 8452 8450 8456 8459
subst 8444 8450 8445 8451 8460
subst 8444 8445 7453 8449 8461
= 8422 238
refl 83
law 8464
subst 8463 59 64 7177 8465
subst 8433 8443 7453 8462 8466
subst 8433 7453 6046 8442 8467
refl 8421
law 8469
subst 8432 83 6046 8468 8470
subst 8424 8425 350 8431 8471
spec 6449 59 6452
subst 8420 8421 350 8472 8473
gen 8474
gen 8475
gen 8476
gen 8477
mp 355 8418 8478
intro 8479
spec 337 1 882
mp 229 8481 882
* 168 1
* 17 7082
s 8484
= 8483 8485
imp 8486 89
all 8487
imp 8488 89
s 59
* 6 8490
= 8491 341
spec 8487 8490 882
s 64
* 193 8494
* 1 1
* 1 8496
s 8497
= 8495 8498
subst 3360 5 193 882 3362
s 6
* 6 5
s 8502
* 8501 8503
= 8504 1
+ 8496 8497
+ 8496 8506
+ 8496 8507
+ 1 8508
+ 1 8509
+ 1 8510
+ 51 8511
+ 51 8512
* 193 193
* 193 8514
s 8515
* 6 6
* 6 8517
s 8518
= 1 8519
= 8519 1
+ 8512 51
+ 339 340
+ 339 8523
+ 339 8524
+ 5 8525
+ 5 8526
+ 5 8527
+ 51 8528
+ 8529 51
= 8530 1
+ 8511 51
+ 51 8532
+ 8528 51
+ 51 8534
= 8535 216
= 8534 1
+ 51 8510
+ 1 8538
spec 6578 8510 6580
+ 8510 51
+ 1 8541
+ 8527 51
+ 5 8543
= 8544 8
= 8543 1
+ 51 8509
+ 1 8547
spec 6578 8509 6580
+ 8509 51
+ 1 8550
+ 8526 51
+ 5 8552
= 8553 8
= 8552 1
+ 51 8508
+ 1 8556
spec 6578 8508 6580
+ 8508 51
+ 1 8559
+ 8525 51
+ 5 8561
= 8562 8
= 8561 1
+ 51 8507
+ 8496 8565
+ 339 216
+ 339 1
+ 51 8568
= 8567 8569
+ 7082 8
+ 7082 1
+ 5 8572
= 8571 8573
all 8574
spec 34 8496 882
spec 8575 51 8576
spec 8570 8507 8577
+ 8507 51
+ 8496 8579
+ 8524 51
+ 339 8581
= 8582 8568
= 8581 1
+ 51 8506
+ 8496 8585
spec 8570 8506 8577
+ 8506 51
+ 8496 8588
+ 8523 51
+ 339 8590
= 8591 8568
= 8590 1
+ 51 8497
+ 8496 8594
spec 8570 8497 8577
+ 8497 51
+ 8496 8597
+ 340 51
+ 339 8599
= 8600 8568
+ 340 1
+ 1 340
= 8602 8603
spec 15 8497 882
spec 8604 51 8605
refl 8598
law 8607
subst 8601 8597 8594 8606 8608
+ 8523 1
+ 339 8602
= 8610 8611
+ 7082 5
+ 8613 1
= 8614 8571
all 8615
spec 23 8496 882
spec 8616 8497 8617
spec 8612 51 8618
subst 8593 8598 8595 8609 8619
subst 8593 8595 8585 8596 8620
refl 8589
law 8622
subst 8592 8588 8585 8621 8623
+ 8524 1
+ 339 8610
= 8625 8626
spec 8616 8506 8617
spec 8627 51 8628
subst 8584 8589 8586 8624 8629
subst 8584 8586 8565 8587 8630
refl 8580
law 8632
subst 8583 8579 8565 8631 8633
+ 8525 1
+ 339 8625
= 8635 8636
spec 8616 8507 8617
spec 8637 51 8638
subst 8564 8580 8566 8634 8639
subst 8564 8566 8556 8578 8640
refl 8560
law 8642
subst 8563 8559 8556 8641 8643
+ 8526 1
+ 5 8635
= 8645 8646
spec 22 8508 5023
spec 8647 51 8648
subst 8555 8560 8557 8644 8649
subst 8555 8557 8547 8558 8650
refl 8551
law 8652
subst 8554 8550 8547 8651 8653
+ 8527 1
+ 5 8645
= 8655 8656
spec 22 8509 5023
spec 8657 51 8658
subst 8546 8551 8548 8654 8659
subst 8546 8548 8538 8549 8660
refl 8542
law 8662
subst 8545 8541 8538 8661 8663
+ 8528 1
+ 5 8655
= 8665 8666
spec 22 8510 5023
spec 8667 51 8668
subst 8537 8542 8539 8664 8669
subst 8537 8539 8512 8540 8670
refl 8533
law 8672
subst 8536 8532 8512 8671 8673
+ 8529 1
+ 51 8665
= 8675 8676
spec 7132 8511 7133
spec 8677 51 8678
subst 8531 8533 8513 8674 8679
s 8512
= 1 8530
+ 8512 0
s 8683
+ 8529 0
s 8685
= 8686 193
add0 8512
law 8688
refl 8684
law 8690
subst 8687 8683 8512 8689 8691
addS 8512 0
law 8693
subst 8531 8684 8681 8692 8694
refl 8522
law 8696
subst 8682 8522 8681 8695 8697
= 8519 193
= 8518 1
+ 1 8496
+ 1 8701
+ 51 8702
* 216 8703
+ 5 339
+ 5 8705
+ 51 8706
* 5241 8707
= 8708 1
+ 1 8507
+ 8703 8710
+ 5 8524
+ 8707 8712
= 8713 1
+ 8702 8710
+ 51 8715
+ 8706 8712
+ 51 8717
= 8718 216
= 8717 1
+ 8701 8710
+ 1 8721
+ 8705 8712
+ 5 8723
= 8724 8
= 8723 1
+ 8496 8710
+ 1 8727
+ 339 8712
+ 5 8729
= 8730 8
+ 339 8
+ 5 8568
= 8732 8733
spec 8575 1 8576
spec 8734 8507 8735
refl 8728
law 8737
subst 8731 8727 8509 8736 8738
+ 8705 1
= 8740 8733
spec 22 8496 5023
spec 8741 8710 8742
subst 8726 8728 8510 8739 8743
refl 8722
law 8745
subst 8725 8721 8510 8744 8746
+ 8706 1
+ 5 8740
= 8748 8749
spec 22 8701 5023
spec 8750 8710 8751
subst 8720 8722 8511 8747 8752
refl 8716
law 8754
subst 8719 8715 8511 8753 8755
+ 8707 1
+ 51 8748
= 8757 8758
spec 7132 8702 7133
spec 8759 8710 8760
subst 8714 8716 8512 8756 8761
* 51 8703
* 1 8703
+ 8763 8764
* 51 8707
* 5 8707
+ 8766 8767
= 8768 1
+ 8703 8764
+ 8707 8767
= 8771 8757
= 8767 1
* 1 8702
+ 52 8774
* 5 8706
+ 5074 8776
= 8777 1
+ 1 8774
+ 5 8776
= 8780 8
= 8776 1
* 1 8701
+ 8496 8783
* 5 8705
+ 339 8785
= 8786 8568
* 5 8
+ 339 59
= 8788 8789
spec 73 1 5128
spec 8790 8496 8791
refl 8784
law 8793
subst 8787 8783 8506 8792 8794
spec 8790 8701 8791
subst 8782 8784 8507 8795 8796
refl 8779
law 8798
subst 8781 8774 8507 8797 8799
+ 1 8776
= 8777 8801
refl 8775
law 8803
subst 8802 52 1 5136 8804
subst 8778 8779 8710 8800 8805
spec 5143 8702 5144
subst 8773 8775 8710 8806 8807
refl 8770
law 8809
subst 8772 8764 8710 8808 8810
+ 1 8767
= 8768 8812
= 8766 1
* 51 8702
+ 7257 8815
* 51 8706
+ 7257 8817
= 8818 1
+ 51 8815
+ 51 8817
= 8821 216
= 8817 1
* 51 8701
+ 55 8824
* 51 8705
+ 5549 8826
= 8827 1
+ 1 8824
+ 5 8826
= 8830 8
= 8826 1
* 51 8496
+ 55 8833
* 51 339
+ 5549 8835
= 8836 1
+ 1 8833
+ 5 8835
= 8839 8
spec 56 8496 882
refl 8838
law 8842
subst 8840 8833 8496 8841 8843
+ 1 8835
= 8836 8845
refl 8834
law 8847
subst 8846 55 1 5646 8848
subst 8837 8838 8701 8844 8849
spec 6546 1 6547
spec 6545 8496 8851
subst 8832 8834 8701 8850 8852
refl 8829
law 8854
subst 8831 8824 8701 8853 8855
+ 1 8826
= 8827 8857
refl 8825
law 8859
subst 8858 55 1 5646 8860
subst 8828 8829 8702 8856 8861
spec 6545 8701 8851
subst 8823 8825 8702 8862 8863
refl 8820
law 8865
subst 8822 8815 8702 8864 8866
+ 1 8817
= 8818 8868
refl 8816
law 8870
subst 8869 7257 51 7272 8871
subst 8819 8820 8703 8867 8872
spec 7279 8702 7280
subst 8814 8816 8703 8873 8874
refl 8765
law 8876
subst 8813 8763 8703 8875 8877
subst 8769 8770 8711 8811 8878
spec 5245 1 5246
spec 5244 8703 8880
subst 8709 8765 8711 8879 8881
subst 8709 8711 8512 8762 8882
* 216 8514
* 5241 8517
= 8885 5242
= 8517 1
* 216 216
* 5241 5241
= 8889 1
+ 216 8701
spec 7131 8701 7725
* 1 216
+ 7277 8893
* 51 5241
* 5 5241
+ 8895 8896
= 8897 1
+ 216 8893
+ 5241 8896
= 8900 7130
= 8896 1
+ 52 8496
+ 5074 339
+ 1 339
= 8904 8905
refl 8903
law 8907
subst 8906 52 1 5136 8908
spec 5143 1 5144
subst 8902 8903 8701 8909 8910
refl 8899
law 8912
subst 8901 8893 8701 8911 8913
+ 1 8896
= 8897 8915
= 8895 1
+ 7257 5549
= 8918 1
+ 51 55
+ 51 5549
= 8921 216
refl 8920
law 8923
subst 8922 55 1 5646 8924
+ 1 5549
= 8918 8926
refl 7278
law 8928
subst 8927 7257 51 7272 8929
subst 8919 8920 216 8925 8930
spec 7279 1 7280
subst 8917 7278 216 8931 8932
refl 8894
law 8934
subst 8916 7277 216 8933 8935
subst 8898 8899 8891 8914 8936
spec 5244 216 8880
subst 8890 8894 8891 8937 8938
subst 8890 8891 8703 8892 8939
* 216 193
* 5241 6
= 8942 5242
refl 8941
law 8944
subst 8943 193 216 7748 8945
* 1 6
= 8517 8947
refl 8514
law 8949
subst 8948 193 216 7748 8950
subst 8887 8941 8888 8946 8951
subst 8887 8888 8703 8940 8952
refl 8884
law 8954
subst 8886 8514 8703 8953 8955
* 1 8517
= 8518 8957
refl 8515
law 8959
subst 8958 193 216 7748 8960
subst 8700 8884 8704 8956 8961
subst 8700 8704 8512 8883 8962
refl 8516
law 8964
subst 8699 8515 8512 8963 8965
subst 8521 8681 8522 8698 8966
subst 8521 8522 8513 8680 8967
subst 8520 8516 8513 8968 8965
+ 51 216
+ 51 8701
* 8970 8971
+ 51 5241
+ 51 8705
* 8973 8974
= 8975 1
+ 1 8710
+ 51 8977
+ 8971 8978
+ 5 8712
+ 51 8980
+ 8974 8981
= 8982 1
+ 8701 8978
+ 51 8984
+ 8705 8981
+ 51 8986
= 8987 216
= 8986 1
+ 8496 8978
+ 1 8990
+ 339 8981
+ 5 8992
= 8993 8
= 8992 1
+ 8496 8977
+ 51 8996
+ 339 8980
+ 51 8998
= 8999 216
= 8998 1
spec 8734 8710 8735
subst 9001 8728 8510 8739 9002
refl 8997
law 9004
subst 9000 8996 8510 9003 9005
spec 8570 8977 8577
subst 8995 8997 8538 9006 9007
refl 8991
law 9009
subst 8994 8990 8538 9008 9010
spec 8741 8978 8742
subst 8989 8991 8539 9011 9012
subst 8989 8539 8512 8540 9013
refl 8985
law 9015
subst 8988 8984 8512 9014 9016
+ 8974 1
+ 51 8740
= 9018 9019
spec 7132 8701 7133
spec 9020 8978 9021
subst 8983 8985 8513 9017 9022
* 51 8971
* 216 8971
+ 9024 9025
* 51 8974
* 5241 8974
+ 9027 9028
= 9029 1
+ 8971 9025
+ 8974 9028
= 9032 9018
= 9028 1
+ 1 8506
+ 8971 9035
+ 5 8523
+ 8974 9037
= 9038 1
+ 8701 9035
+ 51 9040
+ 8705 9037
+ 51 9042
= 9043 216
= 9042 1
+ 8496 9035
+ 1 9046
+ 339 9037
+ 5 9048
= 9049 8
spec 8734 8506 8735
refl 9047
law 9052
subst 9050 9046 8710 9051 9053
spec 8741 9035 8742
subst 9045 9047 8977 9054 9055
refl 9041
law 9057
subst 9044 9040 8977 9056 9058
spec 9020 9035 9021
subst 9039 9041 8978 9059 9060
* 1 8971
+ 9024 9062
* 5 8974
+ 9027 9064
= 9065 1
+ 8971 9062
+ 8974 9064
= 9068 9018
= 9064 1
+ 52 8783
+ 5074 8785
= 9072 1
+ 1 8783
+ 5 8785
= 9075 8
refl 9074
law 9077
subst 9076 8783 8506 8792 9078
+ 1 8785
= 9072 9080
refl 9071
law 9082
subst 9081 52 1 5136 9083
subst 9073 9074 9035 9079 9084
spec 5143 8701 5144
subst 9070 9071 9035 9085 9086
refl 9067
law 9088
subst 9069 9062 9035 9087 9089
+ 1 9064
= 9065 9091
= 9027 1
+ 7257 8824
+ 7257 8826
= 9095 1
+ 51 8824
+ 51 8826
= 9098 216
refl 9097
law 9100
subst 9099 8824 8701 8853 9101
= 9095 8857
refl 9094
law 9104
subst 9103 7257 51 7272 9105
subst 9096 9097 8971 9102 9106
spec 7279 8701 7280
subst 9093 9094 8971 9107 9108
refl 9063
law 9110
subst 9092 9024 8971 9109 9111
subst 9066 9067 9036 9090 9112
spec 5244 8971 8880
subst 9034 9063 9036 9113 9114
subst 9034 9036 8978 9061 9115
refl 9031
law 9117
subst 9033 9025 8978 9116 9118
+ 1 9028
= 9029 9120
refl 9026
law 9122
subst 9121 9024 8971 9109 9123
subst 9030 9031 8979 9119 9124
* 8973 1
+ 55 5242
= 9126 9127
spec 5245 216 5246
spec 9128 8971 9129
subst 8976 9026 8979 9125 9130
subst 8976 8979 8513 9023 9131
* 193 1
s 9133
* 8970 9134
* 8973 8503
= 9136 9126
= 8503 1
+ 8701 51
+ 8705 51
= 9140 1
+ 51 8496
+ 1 9142
spec 6578 8496 6580
+ 8496 51
+ 1 9145
+ 339 51
+ 5 9147
= 9148 8
= 8568 8905
spec 15 8496 882
spec 9150 51 9151
refl 9146
law 9153
subst 9149 9145 9142 9152 9154
spec 8741 51 8742
subst 9141 9146 9143 9155 9156
subst 9141 9143 8971 9144 9157
s 8701
= 1 9140
+ 8701 0
s 9161
+ 8705 0
s 9163
= 9164 193
add0 8701
law 9166
refl 9162
law 9168
subst 9165 9161 8701 9167 9169
addS 8701 0
law 9171
subst 9141 9162 9159 9170 9172
refl 9139
law 9174
subst 9160 9139 9159 9173 9175
= 8503 193
= 8502 1
* 216 1
* 5241 5
= 9180 1
+ 55 8496
+ 5549 339
= 9183 8905
refl 9182
law 9185
subst 9184 55 1 5646 9186
spec 5244 1 8880
subst 9181 9182 8701 9187 9188
= 8502 64
refl 9133
law 9191
subst 9190 193 216 7748 9192
subst 9178 9179 8701 9189 9193
refl 9134
law 9195
subst 9177 9133 8701 9194 9196
subst 9138 9159 9139 9176 9197
subst 9138 9139 8971 9158 9198
refl 9135
law 9200
subst 9137 9134 8971 9199 9201
* 1 8503
= 8504 9203
s 193
= 8501 1
+ 216 51
+ 5241 51
= 9208 1
+ 51 7729
+ 51 7697
= 9211 216
refl 9210
law 9213
subst 9212 7729 216 7731 9214
spec 7131 51 7725
subst 9209 9210 8970 9215 9216
s 216
= 1 9208
+ 216 0
s 9220
+ 5241 0
s 9222
= 9223 193
add0 216
law 9225
refl 9221
law 9227
subst 9224 9220 216 9226 9228
addS 216 0
law 9230
subst 9209 9221 9218 9229 9231
refl 9207
law 9233
subst 9219 9207 9218 9232 9234
= 8501 193
refl 9205
law 9237
subst 9236 193 216 7748 9238
subst 9206 9218 9207 9235 9239
subst 9206 9207 8970 9217 9240
* 9205 9134
refl 9242
law 9243
subst 9204 9205 8970 9241 9244
subst 8505 9135 8972 9202 9245
subst 8505 8972 8513 9132 9246
subst 8505 8513 8516 8969 9247
subst 8499 193 5 8500 9248
mp 8492 8493 9249
intro 9250
mp 8489 882 9251
intro 9252
gen 9253
mp 196 8482 9254
intro 9255
dne 9256
intro 9257
gen 9258
mp 347 8480 9259
intro 9260
spec 198 1 882
imp 1083 89
imp 229 9263
spec 189 0 882
spec 9264 1 9265
mp 229 9266 882
subst 3818 1 0 882 3942
mp 1083 9267 9268
intro 9269
mp 192 9262 9270
intro 9271
gen 9272
mp 338 9261 9273
intro 9274
imp 316 89
all 9276
= 3607 17
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
imp 616 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
* 193 5
spec 300 9288 882
spec 9287 17 9289
imp 624 89
all 9291
imp 9292 89
spec 9291 1 882
imp 3614 624
* 381 1
+ 9296 5
= 9297 512
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 2478 9302
imp 9303 89
imp 9304 2878
all 9305
= 309 519
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 307 9311
imp 9312 89
= 519 318
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 307 9318
imp 9319 89
imp 9313 9320
all 9321
all 9322
spec 329 112 882
spec 9323 17 9324
spec 9306 5 9325
spec 9295 1 9326
mp 316 9327 882
mp 325 9294 9328
intro 9329
mp 9293 882 9330
intro 9331
gen 9332
mp 9277 9290 9333
intro 9334
dne 9335
gen 9336
gen 9337
gen 9338
mp 336 9275 9339
intro 9340
mp 315 882 3749
intro 9342
dne 9343
mp 307 882 9344
mp 313 882 882
intro 9346
intro 9347
mp 315 882 9348
intro 9349
dne 9350
spec 464 1 882
= 364 1
= 1 3762
subst 9354 309 127 882 3773
subst 9353 309 318 3774 9355
mp 319 9352 9356
intro 9357
mp 466 882 9358
intro 9359
gen 9360
mp 312 9351 9361
intro 9362
dne 9363
mp 322 9345 9364
intro 9365
intro 9366
gen 9367
gen 9368
gen 9369
gen 9370
mp 330 9341 9371
intro 9372
= 289 168
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 287 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 299 9383
all 9384
= 7 168
imp 9386 89
all 9387
imp 9388 89
+ 8483 5
= 9390 0
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 9389 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
ind 299
+ 58 0
= 9402 0
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 220 9407
imp 9408 89
spec 9398 0 882
mp 220 882 7662
* 193 0
+ 9412 0
= 9413 0
spec 9404 0 882
* 6 0
+ 9416 0
= 9417 1
mul0 193
law 9419
add0 9412
law 9421
subst 9418 9412 0 9420 9422
mp 9414 9415 9423
intro 9424
mp 9406 9411 9425
intro 9426
mp 9409 9410 9427
intro 9428
mp 9400 9401 9429
+ 571 5
= 9431 283
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 6746 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
mp 293 882 882
intro 9442
intro 9443
mp 295 882 9444
intro 9445
dne 9446
+ 3814 5
= 9448 561
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 6837 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
= 6 283
imp 9459 89
s 168
+ 9461 1
= 9462 561
imp 9463 89
all 9464
imp 9465 89
+ 571 168
= 9467 283
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9466 9472
imp 9473 89
spec 9456 6 882
imp 7696 89
+ 981 1
= 9477 5
imp 9478 89
all 9479
imp 9480 89
imp 9476 9481
imp 2903 9482
spec 210 6 882
spec 9483 283 9484
mp 2846 9485 882
mp 9460 9486 882
mp 9466 882 9487
+ 288 6
= 9489 168
spec 9469 1 882
+ 568 168
= 9492 1
s 289
s 3796
= 9495 193
refl 9494
law 9497
subst 9496 289 17 882 9498
addS 288 5
law 9500
subst 9493 9494 168 9499 9501
mp 9490 9491 9502
intro 9503
mp 9471 9488 9504
intro 9505
mp 9474 9475 9506
intro 9507
mp 9458 882 9508
intro 9509
+ 571 0
= 9511 283
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
imp 4583 9516
imp 9517 89
spec 9456 0 882
spec 220 112 882
mp 4583 882 9520
* 283 193
+ 9522 0
= 9523 168
spec 9513 193 882
+ 4248 0
= 9526 1
+ 288 283
= 4088 1
+ 64 1
+ 64 168
= 9530 9531
= 1 561
= 1 168
refl 6
law 9535
subst 9534 6 283 882 9536
refl 283
law 9538
subst 9533 283 6 9537 9539
+ 58 6
refl 9541
law 9542
subst 9532 6 283 9540 9543
subst 9529 9489 168 9502 9544
mulS 283 1
law 9546
add0 9522
law 9548
subst 9527 9522 9528 9547 9549
subst 9527 9528 168 9545 9550
mp 9524 9525 9551
intro 9552
mp 9515 9521 9553
intro 9554
mp 9518 9519 9555
intro 9556
mp 9458 882 9557
intro 9558
mp 9460 9510 9559
intro 9560
dne 9561
mp 9458 882 9562
intro 9563
gen 9564
mp 292 9447 9565
intro 9566
dne 9567
intro 9568
mp 295 882 3977
intro 9570
dne 9571
mp 287 9569 9572
mp 9441 882 9573
intro 9574
gen 9575
mp 298 882 9576
intro 9577
dne 9578
intro 9579
gen 9580
mp 9385 9430 9581
gen 9582
mp 301 9373 9583
intro 9584
= 8 283
imp 9586 89
all 9587
imp 9588 89
imp 9589 268
imp 229 9590
all 9591
imp 9592 272
imp 9593 89
imp 9594 89
imp 229 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 280 9600
all 9601
imp 1146 268
imp 229 9603
all 9604
imp 9605 200
imp 9606 89
imp 9607 89
imp 229 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
ind 280
= 59 168
imp 9615 89
all 9616
imp 9617 89
imp 1146 9618
imp 229 9619
all 9620
imp 102 89
imp 9621 9622
imp 9623 89
imp 9624 89
imp 220 9625
imp 9626 89
spec 9611 193 882
= 216 0
imp 9629 89
all 9630
imp 9631 89
spec 181 0 882
imp 108 229
imp 225 9634
all 9635
spec 125 51 882
spec 9636 1 9637
spec 9635 0 9638
mp 229 9639 882
mp 1146 9640 882
mp 9632 9633 9641
intro 9642
dne 9643
intro 9644
intro 9645
gen 9646
mp 9621 882 9647
mp 102 9648 3589
intro 9649
mp 9624 9411 9650
intro 9651
mp 9627 9628 9652
intro 9653
mp 9613 9614 9654
= 8 561
imp 9656 89
all 9657
imp 9658 89
imp 9659 268
imp 229 9660
all 9661
imp 635 89
imp 9662 9663
imp 9664 89
imp 9665 89
imp 229 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
* 5 168
= 216 9672
imp 9673 89
all 9674
imp 9675 89
* 17 283
= 59 9677
imp 9678 89
all 9679
imp 9680 89
imp 9589 9681
imp 229 9682
all 9683
= 113 9672
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9684 9689
imp 9690 89
imp 9691 89
imp 9676 9692
imp 9693 89
spec 9669 8947 882
= 216 168
imp 9696 89
all 9697
imp 9698 89
spec 236 1 882
spec 235 6 9700
mp 229 9701 882
spec 220 5 882
mp 9699 9702 9703
mp 9676 882 9704
imp 9534 89
= 70 112
imp 9707 89
all 9708
imp 9709 89
= 70 148
imp 9711 89
all 9712
imp 9713 89
imp 9710 9714
spec 249 1 882
spec 248 5 9716
spec 9715 168 9717
imp 363 416
imp 229 9719
spec 9720 1 882
mp 229 9721 882
spec 251 17 6960
spec 209 168 4355
mp 9589 9724 882
mp 9706 9725 882
mp 287 9723 9726
mp 264 9722 9727
mp 268 9718 9728
mp 9681 882 9729
intro 9730
= 64 9672
spec 9679 5 882
= 7085 9677
subst 3818 1 168 882 3942
* 1 283
= 288 9736
spec 66 168 882
spec 9737 5 9738
subst 9734 168 1 9735 9739
mp 9732 9733 9740
intro 9741
mp 9681 882 9742
intro 9743
mp 9706 9731 9744
intro 9745
dne 9746
intro 9747
intro 9748
gen 9749
mp 9684 882 9750
= 8 9672
imp 9752 89
all 9753
imp 9754 89
spec 2621 1 2622
spec 4522 8947 9756
mp 121 9757 882
spec 259 1 882
spec 258 6 9759
mp 9699 9760 9703
mp 9755 9758 9761
mp 9688 9751 9762
intro 9763
mp 9691 9705 9764
intro 9765
mp 9694 9695 9766
intro 9767
intro 9768
mp 121 882 882
intro 9770
intro 9771
mp 273 882 9772
intro 9773
dne 9774
mp 121 9769 9775
intro 9776
mp 271 882 882
intro 9778
intro 9779
mp 273 882 9780
intro 9781
dne 9782
mp 271 9777 9783
intro 9784
mp 274 882 882
intro 9786
intro 9787
mp 276 882 9788
intro 9789
dne 9790
mp 274 9785 9791
intro 9792
mp 276 882 2807
intro 9794
dne 9795
mp 229 9793 9796
intro 9797
mp 277 9798 882
mp 9671 882 9799
intro 9800
gen 9801
mp 279 882 9802
intro 9803
dne 9804
intro 9805
gen 9806
mp 9602 9655 9807
gen 9808
mp 282 9585 9809
intro 9810
+ 5077 1
= 9812 69
imp 9813 89
all 9814
imp 9815 89
= 25 5077
imp 9817 89
all 9818
imp 9819 89
= 113 5930
imp 9821 89
all 9822
imp 9823 89
+ 5930 1
= 9825 5
imp 9826 89
all 9827
imp 9828 89
imp 9829 121
imp 9824 9830
spec 4523 5074 4524
spec 9831 59 9832
= 5 5074
spec 4362 5074 4363
= 1 5077
refl 5074
law 9837
subst 9836 5074 5 5100 9838
mp 9834 9835 9839
mp 9820 9833 9840
= 9825 148
imp 9842 89
all 9843
imp 9844 89
imp 229 9845
imp 2001 9846
= 147 5941
imp 9848 89
all 9849
imp 9850 89
imp 108 9851
imp 4575 9852
all 9853
= 964 112
imp 9855 89
all 9856
imp 9857 89
* 364 17
+ 9859 1
= 9860 148
imp 9861 89
all 9862
imp 9863 89
imp 108 9864
imp 9858 9865
all 9866
all 9867
spec 157 5 882
spec 9868 5 9869
spec 9854 51 9870
spec 9847 1 9871
mp 1985 9872 2840
mp 229 9873 882
mp 9816 9841 9874
intro 9875
gen 9876
gen 9877
mp 260 9811 9878
intro 9879
+ 7699 1
= 9881 7697
imp 9882 89
all 9883
imp 9884 89
= 5808 18
imp 9886 89
all 9887
imp 9888 89
imp 9889 4520
all 9890
spec 166 5 882
spec 9891 1 9892
spec 164 51 9893
= 169 7697
imp 9895 89
all 9896
imp 9897 89
= 9881 168
imp 9899 89
all 9900
imp 9901 89
+ 6093 1
= 9903 283
imp 9904 89
all 9905
imp 9906 89
= 9903 5
imp 9908 89
all 9909
imp 9910 89
imp 2903 9911
imp 9907 9912
+ 5254 1
= 9914 17
imp 9915 89
all 9916
imp 9917 89
= 9914 5
imp 9919 89
all 9920
imp 9921 89
imp 108 9922
imp 9918 9923
all 9924
spec 125 7697 882
spec 9925 6 9926
spec 9913 7729 9927
= 7697 6
imp 7701 9911
spec 110 7697 882
spec 9930 6 9931
subst 9534 6 5241 7718 9536
subst 7701 5241 6 9933 7698
mp 9929 9932 9934
mp 9902 9928 9935
= 7 7697
imp 9937 89
all 9938
imp 9939 89
= 665 168
imp 9941 89
all 9942
imp 9943 89
imp 186 2903
imp 9944 9945
spec 2916 193 2917
spec 9946 7729 9947
mp 173 9948 882
= 193 7729
imp 7728 186
spec 110 193 882
spec 9951 7729 9952
subst 7732 7729 216 7731 7746
subst 7728 216 7729 9954 7748
mp 9950 9953 9955
mp 9940 9949 9956
mp 9898 9936 9957
mp 9885 9894 9958
intro 9959
gen 9960
gen 9961
mp 253 9880 9962
intro 9963
= 5587 348
imp 9965 89
all 9966
imp 9967 89
* 112 64
= 9969 69
spec 9966 64 882
* 127 5740
= 9972 1
* 238 5
* 5941 17
= 9975 7085
refl 9974
law 9977
subst 9976 238 17 882 9978
= 1 9975
spec 6450 1 6451
spec 5976 5 9981
subst 9980 9974 9969 9982 9978
subst 9973 9974 69 9979 9983
mp 9970 9971 9984
intro 9985
mp 9968 882 9986
intro 9987
gen 9988
mp 241 882 9989
intro 9990
dne 9991
intro 9992
gen 9993
gen 9994
gen 9995
mp 250 9964 9996
intro 9997
+ 7257 1
= 9999 69
imp 10000 89
all 10001
imp 10002 89
= 216 7257
imp 10004 89
all 10005
imp 10006 89
= 9999 5
imp 10008 89
all 10009
imp 10010 89
imp 10011 229
imp 10007 10012
spec 9636 7257 9637
spec 10013 59 10014
= 51 7257
= 51 1
imp 10017 229
spec 110 51 882
spec 10018 7257 10019
= 1 7257
refl 7257
law 10022
subst 10021 7257 51 7272 10023
mp 10016 10020 10024
mp 10007 10015 10025
= 9999 148
imp 10027 89
all 10028
imp 10029 89
imp 229 10030
imp 493 10031
= 4595 5941
imp 10033 89
all 10034
imp 10035 89
imp 108 10036
imp 359 10037
all 10038
spec 4610 5 4611
spec 10039 51 10040
spec 10032 1 10041
mp 225 10042 882
mp 229 10043 882
mp 10003 10026 10044
intro 10045
intro 10046
gen 10047
gen 10048
mp 237 9998 10049
intro 10050
imp 97 220
spec 175 0 882
spec 10052 1 10053
mp 97 10054 6728
gen 10055
mp 221 10051 10056
intro 10057
spec 2916 1 2917
spec 6722 5 10059
spec 3329 1 3330
mp 108 10061 882
mp 187 10062 882
mp 186 10060 10063
mp 204 10064 882
mp 2894 2895 10065
intro 10066
dne 10067
intro 10068
intro 10069
gen 10070
gen 10071
mp 215 10058 10072
intro 10073
mp 192 9262 882
= 562 112
imp 10076 89
all 10077
imp 10078 89
spec 10077 1 882
+ 561 5
= 10081 1
= 1 133
refl 135
law 10084
subst 10083 135 17 882 10085
subst 4891 17 135 10086 4898
= 10081 128
+ 51 2628
+ 112 193
+ 127 6
= 1 10091
= 10091 1
+ 112 216
+ 127 5241
= 10095 1
+ 51 113
+ 51 2415
= 10098 216
spec 5479 1 5480
refl 10097
law 10101
subst 10099 113 2628 10100 10102
+ 127 216
+ 51 128
= 10104 10105
spec 5491 51 5492
spec 10106 1 10107
subst 10096 10097 10089 10103 10108
= 10091 128
refl 10090
law 10111
subst 10110 193 216 7748 10112
subst 10093 10094 10089 10109 10113
subst 10092 10090 10089 10114 10112
+ 5885 1
+ 5223 5
= 10117 1
+ 5223 1
= 10119 10105
spec 7132 112 7133
spec 10120 1 10121
subst 10118 10097 10089 10103 10122
= 10081 13
refl 665
law 10125
subst 10124 283 5885 6111 10126
subst 10082 10116 10089 10123 10127
subst 10082 10089 10090 10115 10128
subst 10088 193 5 8500 10129
subst 10082 135 17 10087 10130
mp 6717 10080 10131
intro 10132
mp 10079 882 10133
intro 10134
gen 10135
mp 196 10075 10136
intro 10137
dne 10138
mp 6720 882 10139
intro 10140
= 112 1
= 112 113
= 1 6097
refl 7704
law 10145
subst 10144 7704 17 8118 10146
subst 10143 0 1 9268 10147
subst 10142 25 5 882 10148
mp 37 882 10149
intro 10150
dne 10151
mp 6720 882 10152
intro 10153
mp 192 10141 10154
intro 10155
dne 10156
mp 6720 882 10157
intro 10158
gen 10159
mp 107 882 10160
intro 10161
dne 10162
intro 10163
intro 10164
gen 10165
gen 10166
mp 211 10074 10167
intro 10168
imp 186 89
= 8 168
imp 10171 89
all 10172
imp 10173 89
imp 10170 10174
all 10175
imp 206 10176
all 10177
imp 97 89
imp 10179 1146
all 10180
ind 206
mp 97 882 6728
intro 10183
dne 10184
intro 10185
gen 10186
mp 10181 10182 10187
= 25 283
imp 10189 89
all 10190
imp 10191 89
spec 175 1 882
spec 174 17 10193
imp 9663 363
spec 10195 1 882
= 562 6
imp 10197 89
all 10198
imp 10199 89
imp 635 10200
spec 175 17 882
spec 10201 1 10202
mp 121 10203 882
subst 2913 193 5 8500 10204
mp 6720 882 10205
intro 10206
mp 272 10196 10207
mp 264 10194 10208
subst 9659 193 5 8500 10209
mp 10192 882 10210
intro 10211
gen 10212
mp 196 10075 10213
intro 10214
dne 10215
mp 10174 882 10216
intro 10217
spec 97 6 882
subst 9589 0 1 9268 10219
mp 10174 882 10220
intro 10221
mp 192 10218 10222
intro 10223
dne 10224
intro 10225
gen 10226
intro 10227
gen 10228
mp 10178 10188 10229
mp 207 10169 10230
intro 10231
= 193 0
imp 10233 89
= 6 193
imp 10235 89
all 10236
imp 10237 89
imp 10234 10238
imp 198 10239
all 10240
= 0 0
imp 10242 89
= 0 193
imp 10244 89
all 10245
imp 10246 89
imp 10243 10247
ind 198
refl 0
law 10250
mp 10242 882 10251
intro 10252
dne 10253
intro 10254
mp 10248 10249 10255
= 193 193
spec 10236 1 882
refl 193
law 10259
mp 10257 10258 10260
intro 10261
intro 10262
intro 10263
gen 10264
mp 10241 10256 10265
mp 199 10232 10266
intro 10267
mp 186 10060 882
spec 110 1 882
spec 109 5 10270
subst 3360 5 1 882 3362
mp 3818 10271 10272
mp 204 10269 10273
mp 2894 2895 10274
intro 10275
intro 10276
gen 10277
gen 10278
mp 190 10268 10279
intro 10280
nz 1
law 10282
+ 5 193
= 10284 7702
+ 1 6
= 10286 7734
= 6 0
imp 10287 10288
+ 1 168
= 10290 13
= 168 5
imp 10291 10292
all 10293
spec 46 193 882
spec 10294 0 10295
spec 10289 5 10296
+ 17 6
= 10298 1
= 1 7704
refl 7702
law 10301
subst 10300 7702 5 7708 10302
subst 7680 5 7702 10303 882
+ 17 5241
= 10305 1
+ 17 216
= 10307 7690
spec 5332 51 5333
spec 10308 1 10309
subst 10306 6577 7677 7688 10310
= 10298 25
refl 10284
law 10313
subst 10312 193 216 7748 10314
subst 10299 6576 7677 10311 10315
subst 10299 7677 7 7723 10316
subst 10299 7 7702 10304 10317
mp 10285 10297 10318
mp 10233 10283 10319
mp 89 882 10320
intro 10321
gen 10322
mp 179 882 10323
intro 10324
dne 10325
intro 10326
gen 10327
mp 182 10281 10328
intro 10329
spec 9942 1 882
+ 283 5
= 10332 193
= 1 135
refl 25
law 10335
subst 10334 25 5 882 10336
subst 3360 5 25 10337 3362
= 10332 1
+ 51 42
s 25
s 135
= 1 10342
= 10342 1
+ 42 51
+ 5 112
+ 10346 51
= 10347 1
+ 1 7681
spec 6578 17 6580
+ 1 7699
+ 5 6093
= 10352 8
refl 10351
law 10354
subst 10353 7699 7681 8113 10355
+ 10346 1
= 10357 5330
spec 22 17 5023
spec 10358 51 10359
subst 10348 10351 10349 10356 10360
subst 10348 10349 10340 10350 10361
s 42
= 1 10347
+ 42 0
s 10365
+ 10346 0
s 10367
= 10368 193
add0 42
law 10370
refl 10366
law 10372
subst 10369 10365 42 10371 10373
addS 42 0
law 10375
subst 10348 10366 10363 10374 10376
refl 10345
law 10378
subst 10364 10345 10363 10377 10379
= 10342 193
spec 2629 1 2630
refl 10341
law 10383
subst 10381 25 42 10382 10384
subst 10344 10363 10345 10380 10385
subst 10344 10345 10340 10362 10386
subst 10343 10341 10340 10387 10384
+ 5885 5
= 10389 1
+ 51 135
= 10391 216
refl 7690
law 10393
subst 10392 25 42 10382 10394
= 10116 10097
spec 7132 17 7133
spec 10396 1 10397
subst 10390 7690 10340 10395 10398
= 10332 13
refl 169
law 10401
subst 10400 168 7681 8128 10402
subst 10339 7689 10340 10399 10403
subst 10339 10340 10341 10388 10404
subst 10333 25 5 10338 10405
mp 170 10331 10406
intro 10407
mp 9944 882 10408
intro 10409
gen 10410
mp 107 882 10411
intro 10412
dne 10413
intro 10414
gen 10415
gen 10416
mp 176 10330 10417
intro 10418
spec 130 1 882
+ 113 5
= 10421 18
= 5808 113
= 2415 112
imp 10423 10424
= 2243 8
= 2242 5
imp 10426 10427
all 10428
spec 40 113 882
spec 10429 17 10430
spec 10425 5 10431
+ 2415 17
= 10433 1
+ 1 10346
+ 133 5
= 1 10436
= 10436 1
+ 17 127
+ 10439 5
= 10440 1
+ 5 2628
spec 32 112 5348
+ 17 2415
= 10444 25
refl 5330
law 10446
subst 10445 113 2628 10100 10447
+ 10439 1
+ 17 128
= 10449 10450
spec 4980 112 4981
spec 10451 1 10452
subst 10441 5330 10442 10448 10453
subst 10441 10442 10435 10443 10454
= 10436 13
spec 5479 5 5480
refl 159
law 10458
subst 10456 135 10346 10457 10459
subst 10438 10357 10435 10455 10460
subst 10437 159 10435 10461 10459
+ 2628 5
+ 5 127
+ 10464 17
= 10465 1
+ 1 135
+ 5 133
= 10468 8
refl 10467
law 10470
subst 10469 135 10346 10457 10471
+ 10464 1
= 10473 5500
spec 22 112 5023
spec 10474 5 10475
subst 10466 10467 10435 10472 10476
= 10433 42
refl 10421
law 10479
subst 10478 113 2628 10100 10480
subst 10434 10463 10435 10477 10481
subst 10434 10435 159 10462 10482
subst 10434 159 18 882 10483
mp 10422 10432 10484
mp 114 10420 10485
intro 10486
mp 132 882 10487
intro 10488
gen 10489
mp 162 882 10490
intro 10491
dne 10492
intro 10493
gen 10494
gen 10495
gen 10496
mp 167 10419 10497
intro 10498
* 364 112
+ 10500 1
= 10501 146
imp 10502 89
all 10503
imp 10504 89
* 512 127
+ 10506 1
= 10507 10500
imp 10508 89
all 10509
imp 10510 89
+ 5716 5587
+ 10500 10512
= 10513 146
spec 10509 10512 882
+ 5741 64
+ 10506 10516
= 10517 6234
= 1 4860
refl 475
law 10520
subst 10519 475 127 882 10521
subst 3764 127 475 10522 3766
* 4860 5
+ 5741 10524
+ 10506 10525
* 4860 1
= 10526 10527
= 1 2415
refl 113
law 10530
subst 10529 113 17 882 10531
subst 4891 17 113 10532 4898
= 10526 1
+ 5716 5856
+ 4904 10535
+ 64 10536
* 475 113
* 4860 2415
= 1 10539
= 10539 1
+ 5 364
* 10542 2628
+ 17 512
* 10544 10464
= 10545 1
+ 64 5716
+ 4904 5856
+ 10547 10548
+ 5740 5741
* 127 512
+ 4923 10551
+ 10550 10552
= 10553 1
+ 5716 10548
+ 64 10555
+ 5741 10552
+ 5740 10557
= 10558 5759
+ 5741 4950
+ 4923 7117
= 10560 10561
spec 8172 4904 8173
spec 10562 5856 10563
refl 10556
law 10565
subst 10559 10555 10536 10564 10566
+ 10550 1
+ 5740 7117
= 10568 10569
spec 5876 5716 5877
spec 10570 10548 10571
subst 10554 10556 10537 10567 10572
* 5 2628
* 364 2628
+ 10574 10575
* 17 10464
* 512 10464
+ 10577 10578
= 10579 1
+ 10547 10575
+ 10550 10578
= 10582 10568
= 10578 1
+ 5238 10500
+ 5560 10506
= 10586 1
+ 4904 10500
+ 4923 10506
= 10589 4950
spec 5567 112 5568
refl 10588
law 10592
subst 10590 10500 5856 10591 10593
+ 1 10506
= 10586 10595
refl 10585
law 10597
subst 10596 5238 4904 5569 10598
subst 10587 10588 10548 10594 10599
* 512 8
+ 5560 5566
= 10601 10602
* 519 8
* 519 5
+ 10605 8316
= 10604 10606
all 10607
spec 74 364 882
spec 10608 1 10609
spec 10603 112 10610
subst 10584 10585 10548 10600 10611
refl 10581
law 10613
subst 10583 10575 10548 10612 10614
+ 1 10578
= 10579 10616
= 10577 1
+ 59 5716
+ 69 5741
= 10620 7992
refl 10619
law 10622
subst 10621 59 64 7177 10623
spec 5091 1 5092
spec 72 112 10625
subst 10618 10619 10547 10624 10626
refl 10576
law 10628
subst 10617 10574 10547 10627 10629
subst 10580 10581 10549 10615 10630
* 10544 1
+ 70 5566
= 10632 10633
* 135 1
+ 238 59
= 10635 10636
all 10637
spec 80 5 882
spec 10638 364 10639
spec 10634 2628 10640
subst 10546 10576 10549 10631 10641
subst 10546 10549 10537 10573 10642
* 10542 113
* 10544 2415
= 10645 10632
refl 10644
law 10647
subst 10646 113 2628 10100 10648
* 1 2415
= 10539 10650
spec 5185 5 5186
refl 10538
law 10653
subst 10651 475 10542 10652 10654
subst 10541 10644 10543 10649 10655
subst 10541 10543 10537 10643 10656
subst 10540 10538 10537 10657 10654
+ 4904 5716
+ 64 10659
+ 5856 10660
+ 4923 5741
+ 5740 10662
+ 10551 10663
= 10664 1
+ 5856 10659
+ 64 10666
+ 10551 10662
+ 5740 10668
= 10669 5759
= 10668 1
+ 5856 5716
+ 4904 10672
+ 10551 5741
+ 4923 10674
= 10675 4950
+ 10551 1
+ 1 10551
= 10677 10678
spec 15 5856 882
spec 10679 5716 10680
refl 10673
law 10682
subst 10676 10672 10535 10681 10683
+ 10551 4950
+ 4923 10677
= 10685 10686
* 364 519
+ 10688 8
+ 10688 1
+ 5 10690
= 10689 10691
all 10692
spec 34 5856 882
spec 10693 4904 10694
spec 10687 5716 10695
subst 10671 10673 10536 10684 10696
refl 10667
law 10698
subst 10670 10666 10536 10697 10699
+ 10551 5759
+ 5740 10677
= 10701 10702
spec 10693 64 10694
spec 10703 10659 10704
subst 10665 10667 10537 10700 10705
* 475 1
+ 5716 10707
+ 5856 10708
+ 10551 10525
= 10710 10677
= 10525 1
+ 64 4904
+ 5716 10713
+ 5740 4923
+ 5741 10715
= 10716 1
+ 5716 4904
+ 64 10718
+ 5741 4923
+ 5740 10720
= 10721 5759
spec 7993 4904 7994
refl 10719
law 10724
subst 10722 10718 10659 10723 10725
+ 5741 5759
= 10727 10569
spec 8172 64 8173
spec 10728 4904 10729
subst 10717 10719 10660 10726 10730
= 10525 7117
= 10524 1
* 10542 1
* 10544 5
= 10735 1
+ 59 5238
+ 69 5560
= 10738 1
+ 64 5238
+ 5740 5560
= 10741 5759
refl 10740
law 10743
subst 10742 5238 4904 5569 10744
= 10738 5573
refl 10737
law 10747
subst 10746 59 64 7177 10748
subst 10739 10740 10713 10745 10749
spec 10634 1 10640
subst 10736 10737 10713 10750 10751
= 10524 64
refl 10707
law 10754
subst 10753 475 10542 10652 10755
subst 10733 10734 10713 10752 10756
refl 10708
law 10758
subst 10732 10707 10713 10757 10759
subst 10712 10714 10660 10731 10760
refl 10709
law 10762
subst 10711 10708 10660 10761 10763
+ 1 10525
= 10526 10765
+ 10500 10708
refl 10767
law 10768
subst 10766 10500 5856 10591 10769
subst 10534 10709 10661 10764 10770
subst 10534 10661 10537 10706 10771
subst 10534 10537 10538 10658 10772
subst 10528 113 17 10533 10773
subst 10518 475 127 10523 10774
mp 10514 10515 10775
intro 10776
mp 10511 882 10777
intro 10778
gen 10779
mp 116 882 10780
intro 10781
dne 10782
mp 10505 882 10783
intro 10784
gen 10785
mp 131 882 10786
intro 10787
dne 10788
intro 10789
intro 10790
gen 10791
gen 10792
gen 10793
gen 10794
mp 158 10499 10795
intro 10796
+ 364 112
+ 10798 1
= 10799 133
imp 10800 89
all 10801
imp 10802 89
+ 512 127
+ 10804 1
= 10805 10798
imp 10806 89
all 10807
imp 10808 89
+ 10798 8
= 10810 133
spec 10807 8 882
+ 10804 18
= 10813 2628
+ 4860 1
= 10813 10815
= 10813 1
+ 112 364
+ 5 10818
+ 1 10819
+ 475 113
+ 4860 2415
= 1 10822
= 10822 1
+ 10542 2628
+ 10544 10464
= 10826 1
+ 1 10818
+ 5 10828
spec 32 10818 5348
+ 364 2628
+ 5 10831
+ 512 10464
+ 17 10833
= 10834 25
= 10833 1
+ 1 10798
+ 5 10804
= 10838 8
spec 5185 112 5186
refl 10837
law 10841
subst 10839 10798 10818 10840 10842
+ 512 8
+ 5 1712
= 10844 10845
+ 519 8
+ 5 2135
= 10847 10848
all 10849
spec 34 364 882
spec 10850 1 10851
spec 10846 112 10852
subst 10836 10837 10828 10843 10853
refl 10832
law 10855
subst 10835 10831 10828 10854 10856
+ 10544 1
+ 17 1712
= 10858 10859
spec 4980 364 4981
spec 10860 2628 10861
subst 10827 10832 10829 10857 10862
subst 10827 10829 10820 10830 10863
+ 10542 113
+ 10544 2415
= 10866 10858
refl 10865
law 10868
subst 10867 113 2628 10100 10869
+ 1 2415
= 10822 10871
refl 10821
law 10873
subst 10872 475 10542 10652 10874
subst 10824 10865 10825 10870 10875
subst 10824 10825 10820 10864 10876
subst 10823 10821 10820 10877 10874
+ 10818 13
+ 127 512
+ 10880 5032
= 10881 1
+ 1 10542
+ 112 10883
+ 5 10544
+ 127 10885
= 10886 1
+ 112 10542
+ 1 10888
+ 127 10544
+ 5 10890
= 10891 8
+ 127 25
= 10893 10450
spec 5491 5 5492
spec 10894 364 10895
refl 10889
law 10897
subst 10892 10888 10819 10896 10898
spec 5501 10542 5502
subst 10887 10889 10820 10899 10900
+ 364 13
+ 112 10902
+ 512 5032
+ 127 10904
= 10905 128
= 10904 1
+ 1 475
+ 5 4860
= 10909 8
refl 10908
law 10911
subst 10910 475 10542 10652 10912
spec 10846 5 10852
subst 10907 10908 10883 10913 10914
refl 10903
law 10916
subst 10906 10902 10883 10915 10917
+ 10880 1
+ 127 1712
= 10919 10920
+ 475 1
= 10922 5488
all 10923
spec 23 112 882
spec 10924 364 10925
spec 10921 13 10926
subst 10882 10903 10884 10918 10927
subst 10882 10884 10820 10901 10928
+ 10818 8
+ 10880 18
= 10931 10919
refl 10930
law 10933
subst 10932 8 13 5290 10934
+ 1 18
= 10813 10936
refl 10810
law 10938
subst 10937 10798 10818 10840 10939
subst 10817 10930 10879 10935 10940
subst 10817 10879 10820 10929 10941
subst 10817 10820 10821 10878 10942
subst 10816 113 17 10533 10943
subst 10814 475 127 10523 10944
mp 10811 10812 10945
intro 10946
mp 10809 882 10947
intro 10948
gen 10949
mp 116 882 10950
intro 10951
dne 10952
mp 10803 882 10953
intro 10954
gen 10955
mp 131 882 10956
intro 10957
dne 10958
intro 10959
intro 10960
gen 10961
gen 10962
gen 10963
gen 10964
mp 145 10797 10965
intro 10966
= 5499 17
spec 9856 8 882
+ 364 18
= 10970 1
= 10970 13
= 1 2242
subst 10973 2415 112 882 2422
refl 112
law 10975
subst 6915 112 2415 10974 10976
+ 1 10464
+ 2242 5
= 1 10979
= 10979 1
+ 2625 5
= 10982 1
+ 5 3798
spec 32 127 5348
+ 17 475
= 10986 25
spec 5255 1 5256
refl 5500
law 10989
subst 10987 128 3798 10988 10990
+ 2625 1
+ 17 964
= 10992 10993
spec 4980 127 4981
spec 10994 1 10995
subst 10983 5500 10984 10991 10996
subst 10983 10984 10978 10985 10997
= 10979 13
spec 5255 5 5256
refl 5808
law 11001
subst 10999 2415 10464 11000 11002
subst 10981 10473 10978 10998 11003
subst 10980 5808 10978 11004 11002
+ 127 13
+ 364 5032
= 11007 1
+ 5 2242
= 11009 8
refl 10871
law 11011
subst 11010 2415 10464 11000 11012
all 10846
spec 34 127 882
spec 11014 1 11015
spec 5490 5 11016
subst 11008 10871 10978 11013 11017
= 10970 964
refl 5499
law 11020
subst 11019 8 13 5290 11021
subst 10971 11006 10978 11018 11022
subst 10971 10978 5808 11005 11023
subst 10972 2415 112 10977 11024
subst 10971 113 17 10533 11025
mp 10968 10969 11026
intro 11027
mp 9858 882 11028
intro 11029
gen 11030
mp 116 882 11031
intro 11032
dne 11033
mp 4520 882 11034
intro 11035
gen 11036
mp 116 882 11037
intro 11038
dne 11039
intro 11040
intro 11041
gen 11042
gen 11043
gen 11044
mp 126 10967 11045
intro 11046
= 7702 1
spec 106 0 882
= 7704 1
subst 11050 5 1 882 7708
mp 11048 11049 11051
intro 11052
intro 11053
gen 11054
gen 11055
mp 111 11047 11056
intro 11057
= 7729 193
spec 100 51 882
= 1 6
subst 11061 193 216 7748 10260
subst 7733 216 193 11062 7731
mp 11059 11060 11063
intro 11064
gen 11065
mp 103 11058 11066
intro 11067
spec 95 1 882
spec 3 1 882
mp 3 11069 11070
intro 11071
gen 11072
mp 98 11068 11073
intro 11074
= 7734 1
spec 90 0 882
mp 11076 11077 7738
intro 11078
gen 11079
mp 93 11075 11080
intro 11081
* 69 193
* 5 193
* 17 11084
= 11083 11085
imp 84 11086
all 11087
* 59 0
* 1 0
* 5 11090
= 11089 11091
ind 84
* 69 0
= 11094 1
* 5 0
* 17 0
= 11097 70
= 1 11096
mul0 1
law 11100
refl 11090
law 11102
subst 11099 11090 0 11101 11103
refl 11096
law 11105
subst 11098 0 11090 11104 11106
= 1 11097
mul0 5
law 11109
subst 11108 11096 0 11110 11106
subst 1083 11096 11091 11107 11111
mul0 59
law 11113
subst 11095 0 11091 11112 11114
mp 11092 11093 11115
* 348 6
= 11117 1
+ 82 69
* 348 5
+ 11120 348
= 11121 1
+ 83 69
+ 8422 348
= 11124 1
+ 59 5
* 17 11126
+ 69 17
* 112 11128
= 11129 238
* 17 6
= 1 11131
mulS 5 1
law 11133
refl 11084
law 11135
subst 11132 11084 11126 11134 11136
refl 11127
law 11138
subst 11130 11126 11084 11137 11139
= 1 11129
+ 69 1
* 112 11142
+ 8422 238
= 11143 11144
spec 5944 59 5945
spec 11145 5 11146
subst 11141 11127 11123 11147 11139
subst 11125 11127 11085 11140 11148
= 11121 7482
refl 11119
law 11151
subst 11150 82 83 882 11152
subst 11122 11123 11085 11149 11153
mulS 69 1
law 11155
subst 11118 11119 11085 11154 11156
intro 11157
gen 11158
mp 11088 11116 11159
gen 11160
gen 11161
mp 87 11082 11162
intro 11163
* 2002 5
= 11165 1
* 1 18
* 5 2002
= 11168 1
+ 7085 64
+ 5716 5740
= 11171 1
+ 70 64
+ 148 5740
+ 148 1
= 11174 11175
spec 66 1 882
spec 65 5 11177
refl 11173
law 11179
subst 11176 64 59 11178 11180
+ 1 5740
= 11171 11182
spec 65 17 11177
refl 11170
law 11185
subst 11183 7085 70 11184 11186
subst 11172 11173 77 11181 11187
* 5 113
+ 5716 59
= 11189 11190
spec 73 17 5128
spec 11191 5 11192
subst 11169 11170 77 11188 11193
* 2002 1
* 1 2002
= 11195 11196
spec 66 18 882
spec 11197 1 11198
subst 11166 11167 77 11194 11199
gen 11200
gen 11201
gen 11202
mp 81 11164 11203
intro 11204
* 17 10284
* 17 193
+ 69 11207
= 11206 11208
imp 72 11209
all 11210
* 5 7734
+ 59 11096
= 11212 11213
ind 72
* 17 7702
= 11216 1
= 69 1
+ 59 0
+ 69 0
= 11220 11142
refl 11219
law 11222
subst 11221 0 11096 11111 11223
= 1 11220
add0 59
law 11226
subst 11225 11219 59 11227 11223
subst 11218 11219 11213 11224 11228
= 11216 70
refl 11212
law 11231
subst 11230 7734 1 7738 11232
subst 11217 59 11213 11229 11233
mp 11214 11215 11234
* 112 10298
= 11236 1
* 17 9
s 18
* 112 11239
= 11240 1
+ 68 17
* 112 18
+ 11243 112
= 11244 1
+ 71 17
+ 348 148
+ 11247 112
= 11248 1
+ 70 17
+ 69 11250
+ 148 112
+ 348 11252
+ 348 1
= 11253 11254
* 112 6
= 1 11256
mulS 17 1
law 11258
refl 11207
law 11260
subst 11257 11207 11250 11259 11261
refl 11251
law 11263
subst 11255 11250 11207 11262 11264
+ 11247 1
+ 348 11175
= 11266 11267
+ 5711 5
+ 11269 1
+ 5711 8
= 11270 11271
all 11272
spec 23 69 882
spec 11273 70 11274
spec 11268 17 11275
subst 11249 11251 11208 11265 11276
= 11244 2628
refl 11242
law 11279
subst 11278 68 71 882 11280
subst 11245 11246 11208 11277 11281
mulS 17 8
law 11283
subst 11241 11242 11208 11282 11284
= 11236 238
addS 5 1
law 11287
refl 11206
law 11289
subst 11286 10284 9 11288 11290
subst 11237 11238 11208 11285 11291
intro 11292
gen 11293
mp 11211 11235 11294
gen 11295
gen 11296
mp 75 11205 11297
intro 11298
= 11084 9288
imp 65 11300
all 11301
= 11090 48
ind 65
= 11096 1
* 0 5
= 1 11306
spec 49 1 882
refl 48
law 11309
subst 11307 48 0 11308 11310
subst 11305 0 48 11311 11101
mp 11303 11304 11312
= 11131 1
= 11128 1
+ 64 5
* 6 17
= 1 11317
spec 62 1 882
spec 61 5 11319
refl 9288
law 11321
subst 11318 9288 11316 11320 11322
= 11128 42
refl 11126
law 11325
subst 11324 59 64 882 11326
subst 11315 11316 9288 11323 11327
subst 11314 11126 9288 11328 11134
intro 11329
gen 11330
mp 11302 11313 11331
gen 11332
mp 67 11299 11333
intro 11334
* 6 193
+ 11084 193
= 11336 11337
imp 61 11338
all 11339
+ 11090 0
= 9412 11341
ind 61
= 9416 1
+ 11096 0
= 1 11345
add0 11090
law 11347
refl 11341
law 11349
subst 11346 11341 11090 11348 11350
subst 1083 11090 11341 11351 11104
subst 11344 0 11341 11352 9420
mp 11342 11343 11353
* 168 6
= 11355 1
+ 7957 168
= 11357 1
+ 60 6
+ 69 5
+ 11360 168
= 11361 1
+ 60 5
s 11363
+ 11360 17
s 11365
= 11366 1
+ 11126 1
s 11368
+ 11128 5
s 11370
= 11371 1
+ 11126 193
+ 11128 6
= 11374 10286
refl 11373
law 11376
subst 11375 11126 11084 11137 11377
= 1 11374
addS 11126 1
law 11380
subst 11379 11373 11369 11381 11377
subst 11372 11373 11337 11378 11382
= 11366 193
+ 11360 1
+ 11142 5
= 11385 11386
+ 445 1
+ 11254 5
= 11388 11389
all 11390
spec 29 59 882
spec 11391 1 11392
spec 11387 5 11393
refl 11364
law 11395
subst 11384 11363 11368 11394 11396
subst 11367 11369 11337 11383 11397
addS 60 5
law 11399
subst 11362 11364 11337 11398 11400
= 11357 10290
subst 11402 58 60 882 9543
subst 11358 11359 11337 11401 11403
mulS 6 1
law 11405
subst 11356 9541 11337 11404 11406
intro 11407
gen 11408
mp 11340 11354 11409
gen 11410
mp 63 11335 11411
intro 11412
* 51 193
= 11414 193
imp 56 11415
all 11416
* 51 0
= 11418 0
ind 56
mul0 51
law 11421
mp 11419 11420 11422
* 51 6
= 11424 1
+ 55 51
+ 5549 51
= 11427 1
+ 55 0
s 11429
+ 5549 0
s 11431
= 11432 1
s 55
s 5549
= 11435 193
refl 11434
law 11437
subst 11436 55 1 882 11438
= 11432 193
add0 55
law 11441
refl 11430
law 11443
subst 11440 11429 55 11442 11444
subst 11433 11434 193 11439 11445
addS 55 0
law 11447
subst 11428 11430 193 11446 11448
mulS 51 1
law 11450
subst 11425 11426 193 11449 11451
intro 11452
gen 11453
mp 11417 11423 11454
mp 57 11413 11455
intro 11456
= 5074 1
+ 11090 1
+ 11096 5
= 11460 1
= 11460 13
refl 11459
law 11463
subst 11462 11090 0 11101 11464
subst 11461 2 1 11070 11465
mulS 1 0
law 11467
subst 11458 11459 1 11466 11468
gen 11469
mp 54 11457 11470
intro 11471
* 0 193
= 11473 0
imp 49 11474
all 11475
* 0 0
= 11477 0
ind 49
mul0 0
law 11480
mp 11478 11479 11481
* 0 6
= 11483 1
+ 48 0
+ 11306 0
= 11486 1
add0 48
law 11488
subst 11487 48 0 882 11489
mulS 0 1
law 11491
subst 11484 11485 0 11490 11492
intro 11493
gen 11494
mp 11476 11482 11495
mp 50 11472 11496
intro 11497
= 113 25
imp 11499 3795
= 128 8
= 127 5
imp 11501 11502
all 11503
spec 40 17 882
spec 11504 5 11505
spec 11500 1 11506
= 135 1
= 10346 1
spec 14 5 7730
subst 11509 13 8 11510 882
subst 11508 42 8 11511 10382
mp 36 11507 11512
intro 11513
gen 11514
gen 11515
gen 11516
mp 47 11498 11517
intro 11518
+ 17 193
= 11520 10284
imp 11521 37
imp 38 11522
all 11523
= 7702 7734
imp 11525 104
ind 38
subst 11050 7734 1 7738 882
subst 3326 7702 1 11528 10303
intro 11529
mp 11526 11527 11530
= 10341 9
inj 25 8
law 11533
+ 112 6
= 11535 1
subst 11536 10284 9 11288 882
= 1 11535
addS 17 1
law 11539
refl 11520
law 11541
subst 11538 11520 10341 11540 11542
subst 10344 11520 9 11537 11543
mp 11532 11534 11544
mp 36 882 11545
intro 11546
intro 11547
gen 11548
mp 11524 11531 11549
gen 11550
gen 11551
mp 41 11519 11552
intro 11553
+ 112 18
= 11555 1
+ 2002 5
= 11557 1
+ 5032 1
+ 17 112
+ 11560 1
= 11561 5786
spec 4980 17 4981
spec 11562 1 11563
= 11557 13
spec 2629 5 2630
refl 19
law 11567
subst 11565 18 5032 11566 11568
subst 11558 11559 31 11564 11569
= 1 11557
= 2003 5785
spec 5810 5 5811
spec 11572 1 11573
subst 11571 19 20 11574 11568
subst 11556 19 31 11570 11575
gen 11576
gen 11577
gen 11578
mp 35 11554 11579
intro 11580
+ 17 13
+ 135 17
= 1 11583
spec 5810 1 5811
spec 4979 5 11585
refl 26
law 11587
subst 11584 26 11582 11586 11588
= 11555 113
refl 20
law 11591
subst 11590 8 13 5290 11592
subst 11556 11582 26 11589 11593
subst 11558 20 26 11594 11574
gen 11595
gen 11596
gen 11597
mp 30 11581 11598
intro 11599
+ 18 193
+ 17 10284
= 11601 11602
imp 21 11603
all 11604
+ 8 0
+ 5 7734
= 11606 11607
ind 21
+ 18 0
= 11610 1
= 18 25
= 1 7702
refl 7734
law 11614
subst 11613 7734 1 7738 11615
refl 8
law 11617
subst 11612 1 7734 11616 11618
add0 8
law 11620
subst 11611 8 11607 11619 11621
mp 11608 11609 11622
+ 2002 6
= 11624 1
s 19
s 11557
= 11627 1
s 20
s 11555
= 11630 1
+ 17 9
+ 112 11239
= 11633 113
= 1 10298
subst 11635 10284 9 11288 10314
refl 11632
law 11637
subst 11634 9 10284 11636 11638
= 1 11633
addS 17 8
law 11641
subst 11640 11632 11629 11642 11638
subst 11631 11632 11602 11639 11643
= 11627 193
refl 11626
law 11646
subst 11645 19 20 882 11647
subst 11628 11629 11602 11644 11648
addS 18 1
law 11650
subst 11625 11626 11602 11649 11651
intro 11652
gen 11653
mp 11605 11623 11654
gen 11655
gen 11656
mp 24 11600 11657
intro 11658
= 10284 7672
imp 14 11660
all 11661
= 7734 2
ind 14
+ 0 5
= 1 11665
refl 2
law 11667
subst 11666 2 1 11070 11668
subst 11048 1 2 11669 7738
mp 11663 11664 11670
= 11239 1
s 13
= 1 7675
spec 11 1 882
spec 10 5 11675
subst 11674 7672 11673 11676 7750
= 11239 193
refl 9
law 11679
subst 11678 8 13 882 11680
subst 11672 11673 7672 11677 11681
subst 10299 9 7672 11682 11288
intro 11683
gen 11684
mp 11662 11671 11685
gen 11686
mp 16 11659 11687
intro 11688
+ 6 193
s 10284
= 11690 11691
imp 10 11692
all 11693
+ 193 0
= 11695 7735
ind 10
+ 6 0
= 11698 1
subst 10235 1 7734 11616 10260
add0 193
law 11701
subst 11699 193 7735 11700 11702
mp 11696 11697 11703
+ 168 6
= 11705 1
s 7
s 7678
= 11708 1
s 9
s 11239
= 11711 193
refl 11710
law 11713
subst 11712 9 10284 11636 11714
= 11708 193
refl 11707
law 11717
subst 11716 7 9 882 11718
subst 11709 11710 11691 11715 11719
addS 6 1
law 11721
subst 11706 11707 11691 11720 11722
intro 11723
gen 11724
mp 11694 11704 11725
gen 11726
mp 12 11689 11727
intro 11728
+ 0 193
= 11730 193
imp 3 11731
all 11732
+ 0 0
= 11734 0
ind 3
add0 0
law 11737
mp 11735 11736 11738
+ 0 6
= 11740 1
s 2
s 11665
= 11743 193
refl 11742
law 11745
subst 11744 2 1 882 11746
addS 0 1
law 11748
subst 11741 11742 193 11747 11749
intro 11750
gen 11751
mp 11733 11739 11752
mp 4 11729 11753"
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
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (n12 + (n5 * n10))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + (n12 + (n5 * n10)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n12 + (n6 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n12 + (n6 * n11)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((∀ n9 : Nat, (((n5 + n9) = n6) → False)) → False) → ((∀ n9 : Nat, (((n7 + n9) = n8) → False)) → False)))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (n12 + (n5 * n10))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + (n12 + (n5 * n10)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n12 + (n6 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + (n12 + (n6 * n11)))))))))))))) → ((∃ n9 : Nat, ((n5 + n9) = n6)) → (∃ n9 : Nat, ((n7 + n9) = n8)))))))))))))))))) :=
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
