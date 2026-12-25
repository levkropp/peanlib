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
imp 173 10
imp 81 174
imp 175 10"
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
hyp
mp 716 770 770
mp 769 771 770
intro 772
intro 773
imp 528 191
all 775
imp 363 776
all 777
* 561 364
s 779
= 7 780
imp 781 89
all 782
imp 783 89
* 1 780
+ 785 5
= 512 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
imp 793 191
= 113 112
imp 795 89
all 796
imp 797 89
spec 777 17 770
spec 92 17 770
mp 798 799 800
spec 794 1 801
mp 624 802 770
intro 803
= 7 127
imp 805 89
all 806
imp 807 89
s 168
* 809 512
s 810
= 7 811
imp 812 89
all 813
imp 814 89
* 1 811
+ 816 5
= 519 817
imp 818 89
all 819
imp 820 89
imp 821 89
imp 815 822
imp 823 89
imp 824 191
all 825
imp 808 826
imp 777 827
all 828
= 2 112
imp 830 89
all 831
imp 832 89
* 51 364
s 834
= 7 835
imp 836 89
all 837
imp 838 89
* 1 835
+ 840 5
= 512 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 839 846
imp 847 89
imp 848 191
all 849
imp 833 850
ind 777
= 216 835
imp 853 89
all 854
imp 855 89
+ 840 0
= 512 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 856 862
imp 863 89
* 51 512
s 865
= 216 866
imp 867 89
all 868
imp 869 89
* 1 866
+ 871 0
= 519 872
imp 873 89
all 874
imp 875 89
imp 876 89
imp 870 877
imp 878 89
= 7 866
imp 880 89
all 881
imp 882 89
+ 871 5
= 519 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 883 889
imp 890 89
= 0 1
imp 891 892
imp 879 893
* 51 519
s 895
= 169 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 17
= 690 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 900 907
imp 908 89
= 7 896
imp 910 89
all 911
imp 912 89
+ 901 5
= 690 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 913 919
imp 920 89
imp 921 104
imp 909 922
all 923
* 283 690
s 925
= 169 926
imp 927 89
all 928
imp 929 89
v n9
* 1 926
+ 932 17
= 931 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 930 938
imp 939 89
= 7 926
imp 941 89
all 942
imp 943 89
+ 932 5
= 931 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 104
imp 940 953
all 954
all 955
v n10
= 957 462
imp 958 89
all 959
imp 960 89
imp 961 89
imp 460 962
imp 963 89
= 957 617
imp 965 89
all 966
imp 967 89
imp 968 89
imp 616 969
imp 970 89
imp 971 104
imp 964 972
all 973
all 974
all 975
spec 630 364 770
spec 976 127 977
spec 956 0 978
spec 924 0 979
spec 894 1 980
mp 864 981 770
mp 848 982 770
refl 0
law 984
subst 191 0 1 983 985
intro 986
gen 987
intro 988
mp 851 852 989
* 283 519
s 991
= 7 992
imp 993 89
all 994
imp 995 89
* 1 992
+ 997 5
= 690 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 996 1003
imp 1004 89
imp 1005 89
all 1006
* 168 690
s 1008
= 7 1009
imp 1010 89
all 1011
imp 1012 89
* 1 1009
+ 1014 5
= 931 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1013 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
= 957 318
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 307 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
all 1035
spec 335 512 770
spec 1036 364 1037
spec 1025 5 1038
= 5 0
* 512 17
+ 5 1041
s 1042
+ 1043 1
s 561
* 1045 690
s 1046
= 1044 1047
imp 1048 89
all 1049
imp 1050 89
* 1 1047
+ 1052 1042
= 931 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1051 1058
imp 1059 89
imp 1060 89
imp 191 1061
imp 1062 89
imp 1063 89
all 1064
= 665 512
imp 1066 89
all 1067
imp 1068 89
= 562 519
imp 1070 89
all 1071
imp 1072 89
* 561 690
s 1074
= 7 1075
imp 1076 89
all 1077
imp 1078 89
* 1 1075
+ 1080 5
= 931 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1079 1086
imp 1087 89
* 519 17
+ 5 1089
s 1090
+ 1091 1
s 563
* 1093 931
s 1094
= 1092 1095
imp 1096 89
all 1097
imp 1098 89
* 1 1095
+ 1100 1090
= 957 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1099 1106
imp 1107 89
imp 1108 89
imp 191 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1088 1114
imp 1073 1115
= 169 690
imp 1117 89
all 1118
imp 1119 89
* 168 931
s 1121
= 7 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 5
= 957 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
* 690 17
+ 5 1136
s 1137
+ 1138 1
* 736 957
s 1140
= 1139 1141
imp 1142 89
all 1143
imp 1144 89
v n11
* 1 1141
+ 1147 1137
= 1146 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1145 1153
imp 1154 89
imp 1155 89
imp 191 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1135 1161
imp 1120 1162
all 1163
spec 1164 17 770
spec 1116 1 1165
mp 1069 1166 770
mp 1005 1167 770
= 17 0
* 364 5
+ 1 1170
= 665 1047
imp 1172 89
all 1173
imp 1174 89
+ 1052 112
= 931 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1175 1181
imp 1182 89
* 519 112
+ 17 1184
s 1185
+ 1186 1
= 1187 1095
imp 1188 89
all 1189
imp 1190 89
+ 1100 1185
= 957 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1191 1197
imp 1198 89
= 7 1095
imp 1200 89
all 1201
imp 1202 89
+ 1100 5
= 957 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1203 1209
imp 1210 89
= 1042 1
imp 1211 1212
imp 1199 1213
s 512
s 1215
* 1216 957
s 1217
= 169 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 17
= 1146 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
= 7 1218
imp 1232 89
all 1233
imp 1234 89
+ 1223 5
= 1146 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1235 1241
imp 1242 89
imp 1243 104
imp 1231 1244
all 1245
* 283 1146
s 1247
= 169 1248
imp 1249 89
all 1250
imp 1251 89
v n12
* 1 1248
+ 1254 17
= 1253 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1252 1260
imp 1261 89
= 7 1248
imp 1263 89
all 1264
imp 1265 89
+ 1254 5
= 1253 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1266 1272
imp 1273 89
imp 1274 104
imp 1262 1275
all 1276
all 1277
v n13
= 1279 462
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
imp 460 1284
imp 1285 89
= 1279 617
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
imp 616 1291
imp 1292 89
imp 1293 104
imp 1286 1294
all 1295
all 1296
all 1297
spec 630 690 770
spec 1298 519 1299
spec 1278 283 1300
spec 1246 1171 1301
spec 1214 17 1302
mp 1060 1303 770
mp 1183 1304 770
+ 1 1041
= 1306 0
= 1 5
refl 1
law 1309
subst 1308 1 0 770 1310
* 512 1
+ 0 1312
= 1313 0
= 1 17
= 169 1075
imp 1316 89
all 1317
imp 1318 89
+ 1080 17
= 931 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
* 563 931
s 1328
= 7 1329
imp 1330 89
all 1331
imp 1332 89
* 1 1329
+ 1334 5
= 957 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1333 1340
imp 1341 89
imp 1342 191
= 128 519
imp 1344 89
all 1345
imp 1346 89
= 128 561
imp 1348 89
all 1349
imp 1350 89
+ 364 1
= 1352 563
imp 1353 89
all 1354
imp 1355 89
+ 563 1
= 1357 5
imp 1358 89
all 1359
imp 1360 89
= 1352 5
imp 1362 89
all 1363
imp 1364 89
imp 1361 1365
imp 1356 1366
+ 512 1
= 1368 17
imp 1369 89
all 1370
imp 1371 89
= 1368 5
imp 1373 89
all 1374
imp 1375 89
imp 108 1376
imp 1372 1377
all 1378
spec 125 112 770
spec 1379 283 1380
spec 1367 512 1381
spec 102 112 770
mp 1351 1382 1383
mp 1073 1384 770
mp 1347 770 1385
spec 1343 5 1386
mp 1327 1387 770
refl 5
law 1389
subst 1315 5 0 1388 1390
* 512 0
+ 0 1392
= 1393 1
+ 0 0
add0 0
law 1396
= 1393 2
* 364 0
mul0 364
law 1400
+ 0 1399
refl 1402
law 1403
subst 1398 1399 0 1401 1404
subst 1394 1395 0 1397 1405
subst 1314 0 5 1391 1406
subst 1307 0 1 1311 1407
subst 191 1171 17 1305 1408
intro 1409
mp 1060 770 770
intro 1411
intro 1412
mp 1062 770 1413
intro 1414
dne 1415
mp 1060 1410 1416
intro 1417
mp 191 770 770
intro 1419
intro 1420
mp 1062 770 1421
intro 1422
dne 1423
mp 191 1418 1424
intro 1425
mp 1063 1426 770
mp 1169 770 1427
intro 1428
gen 1429
mp 1065 1168 1430
intro 1431
dne 1432
mp 1040 770 1433
intro 1434
gen 1435
mp 1007 1039 1436
intro 1437
dne 1438
intro 1439
gen 1440
intro 1441
intro 1442
gen 1443
mp 829 990 1444
mp 778 804 1445
intro 1446
intro 1447
intro 1448
gen 1449
gen 1450
gen 1451
gen 1452
gen 1453
mp 769 774 1454
intro 1455
imp 363 268
imp 229 1457
all 1458
+ 364 17
+ 1460 1
= 1461 5
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
imp 1468 89
imp 229 1469
imp 1470 89
imp 1471 89
all 1472
+ 512 112
+ 1474 1
= 1475 5
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 271 1480
imp 1481 89
imp 1482 89
imp 229 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
spec 281 113 770
spec 1488 5 1489
* 563 5
s 1491
= 562 1492
imp 1493 89
all 1494
imp 1495 89
* 1 1492
+ 1497 127
= 17 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1496 1503
imp 1504 89
= 169 519
imp 1506 89
all 1507
imp 1508 89
imp 1022 325
imp 1509 1510
all 1511
all 1512
imp 1513 89
imp 1505 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 699 650
imp 683 1523
all 1524
all 1525
imp 1526 89
all 1527
= 8 364
imp 1529 89
all 1530
imp 1531 89
imp 1532 268
imp 229 1533
all 1534
imp 1022 650
imp 1509 1536
all 1537
all 1538
imp 1539 89
all 1540
imp 1541 89
imp 1376 1542
imp 1535 1543
imp 229 1544
+ 519 1
= 1546 5
imp 1547 89
all 1548
imp 1549 89
imp 1135 650
imp 511 1551
all 1552
all 1553
imp 1554 89
all 1555
imp 1556 89
imp 1550 1557
imp 271 1558
imp 229 1559
all 1560
+ 690 1
= 1562 5
imp 1563 89
all 1564
imp 1565 89
= 1146 521
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 518 1571
imp 1572 89
imp 1573 650
imp 511 1574
all 1575
all 1576
imp 1577 89
all 1578
imp 1579 89
imp 1566 1580
imp 271 1581
imp 229 1582
all 1583
all 1584
spec 663 127 770
spec 1585 112 1586
spec 1561 17 1587
spec 1545 1 1588
mp 229 1589 770
mp 1459 1590 770
= 1352 1460
imp 1592 89
all 1593
imp 1594 89
= 1368 1474
imp 1596 89
all 1597
imp 1598 89
imp 1479 1376
imp 1599 1600
= 1546 17
imp 1602 89
all 1603
imp 1604 89
imp 108 1550
imp 1605 1606
all 1607
+ 127 5
spec 125 127 770
spec 1608 1609 1610
spec 1601 1 1611
= 1609 1609
spec 1593 5 770
refl 1609
law 1615
mp 1613 1614 1616
intro 1617
mp 1595 1612 1618
mp 1465 1619 770
mp 1365 1591 1620
* 1215 5
s 1622
= 1357 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 364
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1135 325
imp 1120 1637
all 1638
all 1639
imp 1640 89
imp 1636 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
* 563 112
s 1650
= 562 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 127
= 5 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
= 7 381
imp 1665 89
all 1666
imp 1667 89
* 1 381
+ 1669 5
= 127 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
= 112 1670
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1668 1682
imp 1683 89
imp 1677 1684
imp 1509 1685
all 1686
all 1687
imp 1688 89
imp 1664 1689
imp 1690 89
imp 1691 89
all 1692
imp 1532 416
imp 229 1694
all 1695
= 8 512
imp 1697 89
all 1698
imp 1699 89
imp 1700 497
imp 229 1701
all 1702
* 1215 127
s 1704
= 169 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 17
= 5 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
= 364 521
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 518 1723
imp 1724 89
imp 1725 535
imp 1120 1726
all 1727
all 1728
imp 1729 89
imp 1718 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 264 1735
imp 1703 1736
imp 493 1737
imp 264 368
imp 229 1739
all 1740
= 169 384
imp 1742 89
all 1743
imp 1744 89
* 1 384
+ 1746 17
= 5 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1745 1752
imp 1753 89
= 512 692
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 689 1759
imp 1760 89
= 112 692
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 689 1766
imp 1767 89
imp 1761 1768
imp 511 1769
all 1770
all 1771
imp 1772 89
imp 1754 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 363 1778
imp 1741 1779
imp 359 1780
all 1781
spec 551 1 770
spec 550 5 1783
spec 1782 112 1784
spec 1738 17 1785
mp 225 1786 770
mp 1696 1787 770
= 1475 17
imp 1789 89
all 1790
imp 1791 89
= 113 1474
imp 1793 89
all 1794
imp 1795 89
+ 519 127
= 128 1797
imp 1798 89
all 1799
imp 1800 89
+ 1797 1
= 1802 5
imp 1803 89
all 1804
imp 1805 89
imp 1806 635
imp 1801 1807
= 1352 17
imp 1809 89
all 1810
imp 1811 89
imp 108 1365
imp 1812 1813
all 1814
spec 125 17 770
spec 1815 1460 1816
spec 1808 5 1817
+ 17 364
= 1819 1460
spec 1794 364 770
+ 1 112
= 113 1822
spec 15 17 770
spec 1823 364 1824
mp 1820 1821 1825
intro 1826
mp 1796 1818 1827
mp 1792 1828 770
mp 117 1788 1829
+ 1215 1
s 519
* 1832 5
s 1833
= 1831 1834
imp 1835 89
all 1836
imp 1837 89
* 1 1834
+ 1839 512
= 17 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1838 1845
imp 1846 89
= 169 931
imp 1848 89
all 1849
imp 1850 89
* 168 957
s 1852
= 7 1853
imp 1854 89
all 1855
imp 1856 89
* 1 1853
+ 1858 5
= 1146 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
imp 1866 325
imp 1851 1867
all 1868
all 1869
imp 1870 89
imp 1847 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
spec 1877 1 770
imp 1022 1684
imp 1509 1881
all 1882
all 1883
imp 1884 89
imp 1664 1885
imp 1886 89
spec 1644 17 770
mp 1664 770 770
= 665 690
imp 1890 89
all 1891
imp 1892 89
* 283 512
s 1894
= 7 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 5
= 364 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
= 127 1901
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1899 1913
imp 1914 89
imp 1908 1915
imp 1893 1916
= 364 692
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 689 1922
imp 1923 89
imp 1761 1924
imp 1851 1925
all 1926
spec 1927 5 770
spec 1917 1 1928
mp 1509 1929 770
* 283 931
s 1931
= 7 1932
imp 1933 89
all 1934
imp 1935 89
* 1 1932
+ 1937 5
= 957 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1936 1943
imp 1944 89
imp 1945 1908
imp 1893 1946
imp 1866 1761
imp 1851 1948
all 1949
spec 1950 5 770
spec 1947 1 1951
mp 1509 1952 770
mp 1022 1953 770
mp 1677 1930 1954
intro 1955
intro 1956
gen 1957
gen 1958
mp 1884 1889 1959
intro 1960
mp 1887 1888 1961
intro 1962
mp 1646 1880 1963
intro 1964
intro 1965
mp 1688 770 770
intro 1967
intro 1968
mp 1690 770 1969
intro 1970
dne 1971
mp 1688 1966 1972
intro 1973
intro 1889
intro 1975
mp 1690 770 1976
intro 1977
dne 1978
mp 1664 1974 1979
intro 1980
mp 1691 1981 770
mp 1879 770 1982
intro 1983
gen 1984
mp 1693 1830 1985
intro 1986
dne 1987
mp 1649 770 1988
intro 1989
gen 1990
mp 1528 1621 1991
intro 1992
dne 1993
intro 1994
mp 1465 770 770
intro 1996
intro 1997
mp 1467 770 1998
intro 1999
dne 2000
mp 1465 1995 2001
intro 2002
mp 1459 770 770
intro 2004
intro 2005
mp 1467 770 2006
intro 2007
dne 2008
mp 1459 2003 2009
intro 2010
mp 1468 770 770
intro 2012
intro 2013
mp 1470 770 2014
intro 2015
dne 2016
mp 1468 2011 2017
intro 2018
mp 229 770 770
intro 2020
intro 2021
mp 1470 770 2022
intro 2023
dne 2024
mp 229 2019 2025
intro 2026
mp 1471 2027 770
mp 1522 770 2028
intro 2029
gen 2030
mp 1473 1490 2031
intro 2032
dne 2033
gen 2034
gen 2035
gen 2036
gen 2037
mp 716 1456 2038
intro 2039
= 169 127
imp 2041 89
all 2042
imp 2043 89
imp 699 1684
imp 2044 2045
all 2046
all 2047
imp 2048 89
all 2049
imp 2050 89
imp 264 2051
all 2052
= 25 17
imp 2054 89
all 2055
imp 2056 89
spec 2052 5 770
spec 92 5 770
mp 2057 2058 2059
intro 2060
= 169 561
imp 2062 89
all 2063
imp 2064 89
imp 2065 2045
all 2066
all 2067
imp 2068 89
all 2069
imp 2070 89
imp 423 2071
imp 2052 2072
all 2073
= 2 17
imp 2075 89
all 2076
imp 2077 89
= 169 0
imp 2079 89
all 2080
imp 2081 89
imp 2082 651
all 2083
all 2084
imp 2085 89
all 2086
imp 2087 89
imp 2078 2088
ind 2052
= 512 1670
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 1668 2095
imp 2096 89
= 0 318
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 307 2102
imp 2103 89
imp 2097 2104
imp 2082 2105
all 2106
all 2107
spec 2086 0 770
= 169 17
imp 2110 89
all 2111
imp 2112 89
spec 181 5 770
= 665 0
imp 2115 89
all 2116
imp 2117 89
= 665 5
imp 2119 89
all 2120
imp 2121 89
imp 97 2122
imp 2118 2123
= 562 17
imp 2125 89
all 2126
imp 2127 89
= 562 5
imp 2129 89
all 2130
imp 2131 89
imp 108 2132
imp 2128 2133
all 2134
spec 125 6 770
spec 2135 0 2136
spec 2124 5 2137
mp 2082 2138 770
spec 97 5 770
mp 2078 2139 2140
mp 2113 2114 2141
intro 2142
dne 2143
intro 2144
intro 2145
gen 2146
gen 2147
mp 2108 2109 2148
intro 2149
intro 2150
mp 2089 2090 2151
mp 264 770 770
= 169 563
imp 2154 89
all 2155
imp 2156 89
imp 1022 535
imp 2157 2158
all 2159
all 2160
imp 2161 89
all 2162
imp 2163 89
= 519 1901
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 1899 2169
imp 2170 89
imp 2171 89
all 2172
imp 699 89
all 2174
imp 2175 89
= 931 318
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 307 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
all 2186
spec 335 364 770
spec 2187 127 2188
spec 2176 5 2189
= 169 1215
imp 2191 89
all 2192
imp 2193 89
imp 1135 1768
imp 2194 2195
all 2196
all 2197
imp 2198 89
all 2199
imp 2200 89
= 169 780
imp 2202 89
all 2203
imp 2204 89
+ 785 17
= 5 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
imp 1924 1768
imp 683 2214
all 2215
all 2216
imp 2217 89
imp 2213 2218
imp 2219 89
imp 2220 89
all 2221
= 216 364
imp 2223 89
all 2224
imp 2225 89
= 59 512
imp 2227 89
all 2228
imp 2229 89
imp 1532 2230
imp 229 2231
all 2232
* 563 512
s 2234
= 169 2235
imp 2236 89
all 2237
imp 2238 89
* 1 2235
+ 2240 17
= 5 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2239 2246
imp 2247 89
= 512 1015
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 1013 2253
imp 2254 89
= 112 1015
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 1013 2260
imp 2261 89
imp 2255 2262
imp 1509 2263
all 2264
all 2265
imp 2266 89
imp 2248 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 1532 2272
imp 2233 2273
imp 2226 2274
= 216 512
imp 2276 89
all 2277
imp 2278 89
= 59 519
imp 2280 89
all 2281
imp 2282 89
imp 264 2283
imp 229 2284
all 2285
= 169 992
imp 2287 89
all 2288
imp 2289 89
+ 997 17
= 5 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
= 519 1128
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 1126 2303
imp 2304 89
= 112 1128
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 1126 2310
imp 2311 89
imp 2305 2312
imp 511 2313
all 2314
all 2315
imp 2316 89
imp 2298 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 1700 2322
imp 2286 2323
imp 2279 2324
all 2325
= 690 521
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 518 2331
imp 2332 89
imp 2333 535
imp 511 2334
all 2335
all 2336
imp 2337 89
imp 507 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 264 2343
imp 500 2344
imp 493 2345
all 2346
all 2347
spec 551 5 770
spec 2348 112 2349
spec 2326 17 2350
spec 2275 1 2351
mp 359 2352 770
= 8 519
imp 2354 89
all 2355
imp 2356 89
imp 2357 2230
imp 229 2358
spec 2359 1 770
mp 229 2360 770
= 128 512
imp 2362 89
all 2363
imp 2364 89
= 25 364
imp 2366 89
all 2367
imp 2368 89
imp 1365 108
imp 2369 2370
spec 125 1 770
spec 124 112 2372
spec 2371 364 2373
mp 363 2374 770
mp 2365 2375 770
mp 1700 2361 2376
intro 2377
intro 2378
gen 2379
mp 371 2353 2380
= 1546 127
imp 2382 89
all 2383
imp 2384 89
= 25 690
imp 2386 89
all 2387
imp 2388 89
imp 1566 108
imp 2389 2390
spec 124 512 2372
spec 2391 112 2392
* 561 519
s 2394
= 7 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 5
= 690 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
= 8 690
imp 2409 89
all 2410
imp 2411 89
imp 2408 2412
= 8 931
imp 2414 89
all 2415
imp 2416 89
imp 1022 2417
all 2418
= 8 957
imp 2420 89
all 2421
imp 2422 89
imp 1032 2423
all 2424
all 2425
spec 556 512 770
spec 2426 364 2427
spec 2419 17 2428
spec 2413 1 2429
mp 2171 2430 770
mp 2357 2393 2431
mp 2385 2432 770
mp 363 2381 2433
= 169 1832
imp 2435 89
all 2436
imp 2437 89
imp 1866 2262
imp 2438 2439
all 2440
all 2441
imp 2442 89
all 2443
imp 2444 89
spec 2443 1 770
= 5 364
imp 2447 89
= 665 519
imp 2449 89
all 2450
imp 2451 89
= 512 945
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 944 2457
imp 2458 89
= 127 945
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 944 2464
imp 2465 89
imp 2459 2466
imp 2452 2467
= 364 1128
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 1126 2473
imp 2474 89
imp 2305 2475
imp 1120 2476
all 2477
spec 2478 5 770
spec 2468 1 2479
mp 683 2480 770
* 283 957
s 2482
= 7 2483
imp 2484 89
all 2485
imp 2486 89
* 1 2483
+ 2488 5
= 1146 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2487 2494
imp 2495 89
imp 2496 2459
imp 2452 2497
* 168 1146
s 2499
= 7 2500
imp 2501 89
all 2502
imp 2503 89
* 1 2500
+ 2505 5
= 1253 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2504 2511
imp 2512 89
imp 2513 2305
imp 1120 2514
all 2515
spec 2516 5 770
spec 2498 1 2517
mp 683 2518 770
mp 1135 2519 770
mp 1924 2481 2520
intro 2521
= 25 512
imp 2523 89
all 2524
imp 2525 89
= 17 1
imp 2527 89
imp 2528 2122
imp 121 2529
spec 210 5 770
spec 2530 364 2531
= 665 6
imp 2533 89
all 2534
imp 2535 89
imp 2536 121
spec 252 5 770
spec 2537 364 2538
mp 2194 2539 770
mp 2526 2532 2540
mp 2448 2541 770
mp 683 2522 2542
mp 1768 770 2543
intro 2544
* 6 690
s 2546
= 169 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 17
= 127 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
subst 1315 5 364 770 1390
* 1215 931
s 2562
= 7 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 5
= 957 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
* 1832 690
s 2577
= 7 2578
imp 2579 89
all 2580
imp 2581 89
* 1 2578
+ 2583 5
= 127 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2582 2589
imp 2590 89
= 562 2563
imp 2592 89
all 2593
imp 2594 89
+ 2568 127
= 957 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2595 2601
imp 2602 89
* 1832 957
s 2604
= 1357 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 364
= 1146 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
= 7 2605
imp 2619 89
all 2620
imp 2621 89
+ 2610 5
= 1146 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2622 2628
imp 2629 89
= 127 1
imp 2630 2631
imp 2618 2632
s 690
* 2634 1146
s 2635
= 169 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 17
= 1253 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
= 7 2636
imp 2650 89
all 2651
imp 2652 89
+ 2641 5
= 1253 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2653 2659
imp 2660 89
imp 2661 104
imp 2649 2662
all 2663
* 283 1253
s 2665
= 169 2666
imp 2667 89
all 2668
imp 2669 89
* 1 2666
+ 2671 17
= 1279 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2670 2677
imp 2678 89
= 7 2666
imp 2680 89
all 2681
imp 2682 89
+ 2671 5
= 1279 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 2691 104
imp 2679 2692
all 2693
all 2694
v n14
= 2696 462
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 460 2701
imp 2702 89
= 2696 617
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 616 2708
imp 2709 89
imp 2710 104
imp 2703 2711
all 2712
all 2713
all 2714
spec 630 931 770
spec 2715 690 2716
spec 2695 364 2717
spec 2664 112 2718
spec 2633 1 2719
mp 2603 2720 770
mp 2576 2721 770
subst 2591 112 1 2722 770
intro 2723
* 6 957
s 2725
= 169 2726
imp 2727 89
all 2728
imp 2729 89
* 1 2726
+ 2731 17
= 1146 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2730 2737
imp 2738 89
= 1 512
refl 364
law 2741
subst 2740 364 5 2561 2742
subst 2739 5 364 2743 770
mp 2576 2724 2744
subst 2560 364 5 2561 2745
mp 1768 770 2746
intro 2747
mp 2448 2545 2748
intro 2749
dne 2750
intro 2751
intro 2752
gen 2753
gen 2754
mp 2198 2446 2755
intro 2756
intro 2757
mp 2217 770 770
intro 2759
intro 2760
mp 2219 770 2761
intro 2762
dne 2763
mp 2217 2758 2764
intro 2765
mp 2213 770 770
intro 2767
intro 2768
mp 2219 770 2769
intro 2770
dne 2771
mp 2213 2766 2772
intro 2773
mp 2220 2774 770
mp 2445 770 2775
intro 2776
gen 2777
mp 2222 2434 2778
intro 2779
dne 2780
mp 2201 770 2781
intro 2782
gen 2783
mp 2173 2190 2784
intro 2785
dne 2786
mp 2164 770 2787
intro 2788
gen 2789
mp 2050 2153 2790
intro 2791
dne 2792
intro 2793
= 25 168
imp 2795 89
all 2796
imp 2797 89
imp 186 108
imp 2798 2799
spec 124 193 2372
spec 2800 17 2801
spec 102 1 770
mp 102 2802 2803
mp 423 2804 770
mp 264 2794 2805
intro 2806
intro 2807
gen 2808
mp 2074 2152 2809
mp 2053 2061 2810
intro 2811
intro 2812
intro 2813
gen 2814
gen 2815
gen 2816
gen 2817
mp 664 2040 2818
intro 2819
+ 470 5
= 2821 364
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 616 2826
imp 2827 89
+ 470 17
= 2829 364
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 460 2834
imp 2835 89
= 665 780
imp 2837 89
all 2838
imp 2839 89
* 780 1
+ 2841 112
= 2842 512
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2840 2847
imp 2848 89
+ 2841 5
= 2850 512
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 784 2855
imp 2856 89
imp 2857 2527
imp 2849 2858
* 2235 1
+ 2860 17
= 2861 519
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2239 2866
imp 2867 89
= 7 2235
imp 2869 89
all 2870
imp 2871 89
+ 2860 5
= 2873 519
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2872 2878
imp 2879 89
imp 2880 104
imp 2868 2881
all 2882
= 587 690
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 586 2888
imp 2889 89
= 289 690
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 287 2895
imp 2896 89
imp 2897 104
imp 2890 2898
all 2899
all 2900
spec 606 127 770
spec 2901 302 2902
spec 2883 5 2903
spec 2859 1 2904
imp 793 2857
* 514 1
+ 2907 5
= 2908 519
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 518 2913
imp 2914 89
imp 528 2915
all 2916
= 690 318
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 307 2922
imp 2923 89
= 309 690
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 307 2929
imp 2930 89
imp 2924 2931
all 2932
all 2933
spec 611 127 770
spec 2934 112 2935
spec 2917 17 2936
spec 2906 5 2937
mp 469 2938 770
mp 2836 2905 2939
spec 2906 1 2937
mp 624 2941 770
mp 2828 2940 2942
intro 2943
intro 2944
gen 2945
gen 2946
gen 2947
gen 2948
gen 2949
mp 631 2820 2950
intro 2951
mp 307 770 770
intro 2953
intro 2954
mp 324 770 2955
intro 2956
dne 2957
mp 307 770 2958
mp 322 770 770
intro 2960
intro 2961
mp 324 770 2962
intro 2963
dne 2964
spec 2831 1 770
* 428 5
+ 2967 17
= 2968 1
= 1 364
refl 127
law 2971
subst 2970 127 318 770 2972
= 2968 42
= 470 461
spec 66 303 770
spec 2975 1 2976
refl 309
law 2978
subst 2974 308 317 2977 2979
subst 2969 318 127 2973 2980
mp 310 2966 2981
intro 2982
mp 2833 770 2983
intro 2984
gen 2985
mp 321 2965 2986
intro 2987
dne 2988
mp 313 2959 2989
intro 2990
intro 2991
gen 2992
gen 2993
gen 2994
gen 2995
mp 612 2952 2996
intro 2997
imp 573 89
all 2999
= 112 17
+ 568 17
= 569 3002
+ 1 127
= 3004 1822
= 127 112
imp 3005 3006
+ 1 364
= 3008 13
= 364 5
imp 3009 3010
all 3011
spec 46 112 770
spec 3012 17 3013
spec 3007 568 3014
* 563 17
+ 3016 127
= 3017 1
= 512 1
* 563 1
+ 3020 112
+ 3016 112
= 3021 3022
imp 264 2527
imp 121 3024
spec 214 5 770
spec 3025 1 3026
= 665 563
imp 3028 89
all 3029
imp 3030 89
= 562 1215
imp 3032 89
all 3033
imp 3034 89
+ 1491 112
= 3036 512
+ 3020 127
= 3038 512
imp 3039 204
imp 3037 3040
imp 3035 3041
= 1357 1832
imp 3043 89
all 3044
imp 3045 89
+ 1622 127
= 3047 519
* 1215 1
+ 3049 364
= 3050 519
imp 3051 204
imp 3048 3052
imp 3046 3053
all 3054
= 1831 2634
imp 3056 89
all 3057
imp 3058 89
+ 1833 364
= 3060 690
* 1832 1
+ 3062 17
= 3063 690
imp 3064 204
imp 3061 3065
imp 3059 3066
all 3067
all 3068
s 931
= 562 3070
imp 3071 89
all 3072
imp 3073 89
* 2634 5
+ 3075 112
= 3076 931
* 2634 1
+ 3078 17
= 3079 931
imp 3080 204
imp 3077 3081
imp 3074 3082
all 3083
all 3084
all 3085
= 569 957
= 572 957
imp 3088 204
imp 3087 3089
imp 567 3090
all 3091
all 3092
all 3093
all 3094
spec 581 364 770
spec 3095 127 3096
spec 3086 17 3097
spec 3069 112 3098
spec 3055 1 3099
spec 3042 5 3100
mp 3031 3101 770
mp 573 3102 770
mp 570 3103 770
mp 108 3027 3104
= 1357 1215
imp 3106 89
all 3107
imp 3108 89
= 3017 512
= 3021 512
imp 3111 264
imp 3110 3112
imp 3109 3113
= 1831 1832
imp 3115 89
all 3116
imp 3117 89
+ 1622 364
= 3119 519
+ 3049 127
= 3121 519
imp 3122 204
imp 3120 3123
imp 3118 3124
all 3125
+ 1832 1
= 3127 2634
imp 3128 89
all 3129
imp 3130 89
+ 1833 512
= 3132 690
imp 3133 3065
imp 3131 3134
all 3135
all 3136
spec 3086 112 3097
spec 3137 17 3138
spec 3126 5 3139
spec 3114 1 3140
mp 567 3141 770
mp 570 3142 770
mp 573 3143 770
mp 204 3105 3144
subst 1315 5 1 3145 1390
subst 1308 1 5 3146 1310
refl 3002
law 3148
subst 3023 5 1 3147 3149
= 1 3036
refl 572
law 3152
subst 3151 572 364 770 3153
subst 3019 572 3002 3150 3154
subst 3018 364 3002 3155 770
mp 3003 3015 3156
mp 3001 770 3157
intro 3158
gen 3159
mp 3000 770 3160
intro 3161
dne 3162
mp 37 770 3163
intro 3164
gen 3165
mp 590 770 3166
intro 3167
dne 3168
intro 3169
mp 598 770 770
intro 3171
intro 3172
mp 600 770 3173
intro 3174
dne 3175
mp 598 3170 3176
intro 3177
mp 287 770 770
intro 3179
intro 3180
mp 600 770 3181
intro 3182
dne 3183
mp 287 3178 3184
intro 3185
mp 601 3186 770
intro 3187
mp 591 770 770
intro 3189
intro 3190
mp 593 770 3191
intro 3192
dne 3193
mp 591 3188 3194
intro 3195
mp 586 770 770
intro 3197
intro 3198
mp 593 770 3199
intro 3200
dne 3201
mp 586 3196 3202
intro 3203
mp 594 3204 770
intro 3205
intro 3206
gen 3207
gen 3208
gen 3209
gen 3210
mp 607 2998 3211
intro 3212
s 3017
+ 3214 1
= 3215 3017
imp 3216 89
all 3217
imp 3218 89
spec 181 569 770
+ 3036 1
= 3221 3017
imp 3222 89
all 3223
imp 3224 89
= 3215 3036
imp 3226 89
all 3227
imp 3228 89
* 1215 112
+ 3230 364
s 3231
+ 3232 1
* 1215 17
+ 3234 127
= 3233 3235
imp 3236 89
all 3237
imp 3238 89
+ 3235 1
= 3240 5
imp 3241 89
all 3242
imp 3243 89
= 3233 5
imp 3245 89
all 3246
imp 3247 89
imp 3244 3248
imp 3239 3249
* 1832 127
+ 3251 512
s 3252
+ 3253 1
= 3254 17
imp 3255 89
all 3256
imp 3257 89
= 3254 5
imp 3259 89
all 3260
imp 3261 89
imp 108 3262
imp 3258 3263
all 3264
s 569
spec 125 3266 770
spec 3265 572 3267
spec 3250 569 3268
+ 3016 563
+ 3270 1
= 3271 3036
imp 3272 89
all 3273
imp 3274 89
= 3215 3270
imp 3276 89
all 3277
imp 3278 89
+ 3230 1215
= 3233 3280
imp 3281 89
all 3282
imp 3283 89
+ 3280 1
= 3285 5
imp 3286 89
all 3287
imp 3288 89
imp 3289 3248
imp 3284 3290
+ 568 561
spec 3265 3292 3267
spec 3291 572 3293
+ 3016 561
+ 3295 1
= 3296 3270
imp 3297 89
all 3298
imp 3299 89
= 3215 3295
imp 3301 89
all 3302
imp 3303 89
+ 3230 563
= 3233 3305
imp 3306 89
all 3307
imp 3308 89
+ 3305 1
= 3310 5
imp 3311 89
all 3312
imp 3313 89
imp 3314 3248
imp 3309 3315
+ 568 283
spec 3265 3317 3267
spec 3316 3292 3318
= 3266 3317
= 3214 1
imp 3321 3248
spec 110 3266 770
spec 3322 3317 3323
= 1 3295
addS 568 112
law 3326
refl 3317
law 3328
subst 3325 3317 3266 3327 3329
mp 3320 3324 3330
mp 3304 3319 3331
+ 3016 1
= 3333 3016
imp 3334 89
all 3335
imp 3336 89
+ 3230 1
= 3338 3230
imp 3339 89
all 3340
imp 3341 89
+ 3230 5
= 3310 3343
imp 3344 89
all 3345
imp 3346 89
imp 1361 3347
imp 3342 3348
+ 3251 1
= 3350 3251
imp 3351 89
all 3352
imp 3353 89
+ 3251 17
+ 3355 1
+ 3251 5
= 3356 3357
imp 3358 89
all 3359
imp 3360 89
imp 108 3361
imp 3354 3362
all 3363
* 2634 364
+ 3365 1
= 3366 112
imp 3367 89
all 3368
imp 3369 89
+ 3365 17
+ 3371 1
= 3372 135
imp 3373 89
all 3374
imp 3375 89
imp 108 3376
imp 3370 3377
all 3378
all 3379
spec 144 568 770
spec 3380 568 3381
spec 3364 283 3382
spec 3349 561 3383
spec 92 568 770
mp 3337 3384 3385
mp 567 3386 770
mp 3300 3332 3387
mp 3279 3294 3388
+ 1491 1
= 3390 3036
imp 3391 89
all 3392
imp 3393 89
= 3271 1491
imp 3395 89
all 3396
imp 3397 89
= 3285 3234
imp 3399 89
all 3400
imp 3401 89
+ 3234 1
= 3403 5
imp 3404 89
all 3405
imp 3406 89
imp 3407 3289
imp 3402 3408
+ 3251 1832
+ 3410 1
= 3411 17
imp 3412 89
all 3413
imp 3414 89
= 3411 5
imp 3416 89
all 3417
imp 3418 89
imp 108 3419
imp 3415 3420
all 3421
spec 125 3292 770
spec 3422 571 3423
spec 3409 572 3424
* 563 168
+ 3426 1
= 3427 1491
imp 3428 89
all 3429
imp 3430 89
= 3271 3426
imp 3432 89
all 3433
imp 3434 89
* 1215 283
= 3285 3436
imp 3437 89
all 3438
imp 3439 89
+ 3436 1
= 3441 5
imp 3442 89
all 3443
imp 3444 89
imp 3445 3289
imp 3440 3446
* 561 6
spec 3422 3448 3423
spec 3447 571 3449
= 3292 3448
= 3270 1
imp 3452 3289
spec 110 3292 770
spec 3453 3448 3454
= 1 3426
mulS 561 5
law 3457
refl 3448
law 3459
subst 3456 3448 3292 3458 3460
mp 3451 3455 3461
mp 3435 3450 3462
= 1357 563
imp 3464 89
all 3465
imp 3466 89
= 1831 1215
imp 3468 89
all 3469
imp 3470 89
= 3441 1622
imp 3472 89
all 3473
imp 3474 89
imp 2122 3475
imp 3471 3476
= 3127 1832
imp 3478 89
all 3479
imp 3480 89
* 1832 17
+ 3482 1
= 3483 1833
imp 3484 89
all 3485
imp 3486 89
imp 108 3487
imp 3481 3488
all 3489
+ 2634 1
= 3491 112
imp 3492 89
all 3493
imp 3494 89
* 2634 17
+ 3496 1
= 3497 148
imp 3498 89
all 3499
imp 3500 89
imp 108 3501
imp 3495 3502
all 3503
all 3504
spec 157 561 770
spec 3505 561 3506
spec 3490 6 3507
spec 3477 1 3508
spec 92 561 770
mp 3467 3509 3510
mp 186 3511 770
mp 3431 3463 3512
mp 3398 3425 3513
= 572 572
spec 3392 17 770
mp 3515 3516 3153
intro 3517
mp 3394 3514 3518
mp 3275 3389 3519
mp 3229 3269 3520
= 572 569
= 3036 1
imp 3523 3244
spec 110 572 770
spec 3524 569 3525
= 1 3017
refl 569
law 3528
subst 3527 569 364 770 3529
subst 3523 364 569 3530 770
mp 3522 3526 3531
mp 3225 3521 3532
mp 3219 3220 3533
intro 3534
imp 204 89
spec 559 1 770
spec 558 5 3537
mp 3536 3538 770
mp 186 3535 3539
intro 3540
dne 3541
intro 3542
intro 3543
intro 3544
gen 3545
gen 3546
gen 3547
gen 3548
gen 3549
gen 3550
mp 582 3213 3551
intro 3552
imp 1308 89
spec 210 1 770
spec 209 5 3555
imp 272 264
spec 206 5 770
spec 3557 1 3558
mp 200 3559 770
mp 204 3556 3560
imp 2527 121
spec 110 5 770
spec 3562 1 3563
subst 1308 1 5 770 1310
mp 104 3564 3565
mp 108 770 3566
intro 3567
mp 3554 3561 3568
intro 3569
gen 3570
gen 3571
mp 560 3553 3572
intro 3573
+ 5 317
= 3575 127
spec 2367 317 770
* 5 428
+ 17 3578
= 3579 1
= 25 42
spec 15 5 770
spec 3581 317 3582
subst 3580 318 127 2973 3583
mp 3576 3577 3584
intro 3585
mp 2369 770 3586
intro 3587
gen 3588
mp 321 2965 3589
intro 3590
dne 3591
intro 3592
gen 3593
gen 3594
gen 3595
gen 3596
mp 557 3574 3597
intro 3598
* 6 364
s 3600
* 3601 1
* 780 17
s 3603
= 3602 3604
imp 3605 89
all 3606
imp 3607 89
imp 808 3608
all 3609
imp 3610 89
all 3611
imp 204 368
imp 229 3613
all 3614
* 6 512
s 3616
* 3617 1
* 1895 17
s 3619
= 3618 3620
imp 3621 89
all 3622
imp 3623 89
imp 423 3624
all 3625
imp 3626 89
all 3627
imp 3628 89
imp 3615 3629
imp 359 3630
spec 442 17 770
spec 3631 5 3632
mp 493 3633 770
mp 500 3634 770
+ 785 112
= 5 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 2840 3641
imp 3642 89
imp 699 1768
imp 683 3644
all 3645
all 3646
imp 3647 89
imp 3643 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
s 2967
* 427 364
+ 3655 17
* 3654 3656
+ 364 3657
= 3658 462
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 460 3663
imp 3664 89
* 2235 112
s 3666
* 2234 519
+ 3668 127
* 3667 3669
+ 519 3670
= 3671 521
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 518 3676
imp 3677 89
imp 528 3678
imp 511 3679
all 3680
all 3681
imp 3682 89
imp 3665 3683
imp 3684 89
s 308
* 302 127
+ 3687 5
* 3686 3688
+ 127 3689
spec 3651 3690 770
= 25 427
imp 3692 89
all 3693
imp 3694 89
imp 121 2536
spec 175 5 770
spec 3696 302 3697
= 128 427
imp 3699 89
all 3700
imp 3701 89
= 25 127
imp 3703 89
all 3704
imp 3705 89
= 113 364
imp 3707 89
all 3708
imp 3709 89
imp 1365 121
imp 3710 3711
= 128 17
imp 3713 89
all 3714
imp 3715 89
imp 108 635
imp 3716 3717
all 3718
spec 125 5 770
spec 3719 112 3720
spec 3712 302 3721
mp 3706 3722 770
+ 717 1
= 3724 427
imp 3725 89
all 3726
imp 3727 89
= 128 717
imp 3729 89
all 3730
imp 3731 89
= 1352 834
imp 3733 89
all 3734
imp 3735 89
+ 834 1
= 3737 5
imp 3738 89
all 3739
imp 3740 89
imp 3741 1365
imp 3736 3742
* 51 112
spec 1379 3744 1380
spec 3743 302 3745
= 112 3744
imp 2631 1365
spec 110 112 770
spec 3748 3744 3749
= 1 717
spec 56 112 770
refl 3744
law 3753
subst 3751 3744 112 3752 3754
mp 3747 3750 3755
mp 3732 3746 3756
= 128 127
imp 3758 89
all 3759
imp 3760 89
= 216 283
imp 3762 89
all 3763
imp 3764 89
= 216 561
imp 3766 89
all 3767
imp 3768 89
= 3737 568
imp 3770 89
all 3771
imp 3772 89
imp 1365 3773
imp 3769 3774
= 216 563
imp 3776 89
all 3777
imp 3778 89
* 51 17
+ 3780 1
= 3781 1491
imp 3782 89
all 3783
imp 3784 89
imp 108 3785
imp 3779 3786
all 3787
= 3781 148
imp 3789 89
all 3790
imp 3791 89
imp 108 3792
imp 493 3793
all 3794
all 3795
spec 157 51 770
spec 3796 168 3797
spec 3788 112 3798
spec 3775 112 3799
spec 220 17 770
mp 3765 3800 3801
spec 92 112 770
mp 3761 3802 3803
mp 3728 3757 3804
mp 3702 3723 3805
mp 3695 3698 3806
mp 460 770 3807
* 1 3688
+ 3809 127
* 3810 303
+ 3811 5
= 3690 3812
spec 3660 3810 770
s 470
* 3815 3656
+ 364 3816
* 1 3656
+ 3818 364
* 3819 428
+ 3820 17
= 3817 3821
s 2841
* 779 512
+ 3824 5
* 3823 3825
+ 512 3826
* 1 3825
+ 3828 512
* 3829 780
+ 3830 5
= 3827 3831
all 3832
s 2860
* 2234 17
+ 3835 5
* 3834 3836
+ 17 3837
* 1 3836
+ 3839 17
* 3840 2235
+ 3841 5
= 3838 3842
all 3843
all 3844
spec 455 302 770
spec 3845 127 3846
spec 3833 5 3847
spec 3822 1 3848
mp 3813 3814 3849
intro 3850
mp 3662 3808 3851
intro 3852
mp 3665 770 3853
= 2907 3670
imp 3855 89
all 3856
imp 3857 89
= 690 2291
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 2290 3863
imp 3864 89
* 992 1
= 3866 5
imp 3867 89
all 3868
imp 3869 89
+ 690 5
= 3871 2291
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 2290 3876
imp 3877 89
imp 3870 3878
imp 3865 3879
+ 3824 112
* 3604 3881
* 1075 1
= 3883 5
imp 3884 89
all 3885
imp 3886 89
+ 931 5
= 3888 1320
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 1319 3893
imp 3894 89
imp 3887 3895
imp 1327 3896
all 3897
= 169 1932
imp 3899 89
all 3900
imp 3901 89
+ 1937 17
= 957 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3902 3908
imp 3909 89
* 1932 1
= 3911 5
imp 3912 89
all 3913
imp 3914 89
+ 957 5
= 3916 3903
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3902 3921
imp 3922 89
imp 3915 3923
imp 3910 3924
all 3925
all 3926
= 1146 462
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 460 3932
imp 3933 89
+ 1146 5
= 3935 462
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 460 3940
imp 3941 89
imp 474 3942
imp 3934 3943
all 3944
all 3945
all 3946
spec 488 512 770
spec 3947 364 3948
spec 3927 5 3949
spec 3898 1 3950
spec 3880 3882 3951
mp 528 3952 770
= 2907 3667
imp 3954 89
all 3955
imp 3956 89
* 1215 519
s 3958
* 3959 127
s 3960
= 3866 3961
imp 3962 89
all 3963
imp 3964 89
* 3961 5
= 3866 3966
imp 3967 89
all 3968
imp 3969 89
imp 3965 3970
= 3883 17
imp 3972 89
all 3973
imp 3974 89
= 3883 69
imp 3976 89
all 3977
imp 3978 89
imp 3975 3979
all 3980
spec 249 3601 770
spec 3981 3604 3982
spec 3971 3881 3983
= 7 512
imp 3985 89
all 3986
imp 3987 89
* 6 519
s 3989
* 3990 1
= 3991 3961
imp 3992 89
all 3993
imp 3994 89
imp 3988 3995
spec 3996 5 770
mp 511 3997 770
mp 3957 3984 3998
mp 3858 3953 3999
intro 4000
intro 4001
gen 4002
gen 4003
mp 3682 3854 4004
intro 4005
mp 3685 3691 4006
intro 4007
mp 3653 770 4008
intro 4009
gen 4010
mp 3612 3635 4011
intro 4012
dne 4013
intro 4014
intro 4015
intro 4016
gen 4017
gen 4018
gen 4019
gen 4020
mp 552 3599 4021
intro 4022
mp 460 770 770
intro 4024
intro 4025
mp 468 770 4026
intro 4027
dne 4028
mp 460 770 4029
mp 466 770 770
intro 4031
intro 4032
mp 468 770 4033
intro 4034
dne 4035
+ 512 17
= 4037 3636
imp 4038 89
all 4039
imp 4040 89
= 2841 17
imp 4042 89
all 4043
+ 519 112
+ 2240 127
= 4045 4046
imp 4047 89
all 4048
imp 4049 89
* 8 780
+ 4051 112
= 4037 4052
spec 4048 8 770
* 18 2235
+ 4055 127
= 1822 4056
* 5 780
+ 4058 112
= 1 519
refl 512
law 4061
subst 4060 512 4059 770 4062
* 17 2235
+ 4064 127
+ 4065 1
= 4066 4056
= 1 112
* 2235 5
= 1 4069
refl 2841
law 4071
subst 4070 2841 17 770 4072
refl 17
law 4074
subst 4068 17 2841 4073 4075
+ 4065 4069
= 4077 1
* 127 364
* 1 4079
* 1 364
* 5 4079
* 5 364
+ 4083 112
+ 4082 4084
+ 5 4085
+ 4081 4086
+ 4080 4087
+ 1 4088
= 1 4056
= 4056 1
+ 4082 4083
+ 5 4092
+ 4081 4093
+ 4080 4094
+ 1 4095
+ 4096 112
* 364 512
* 5 4098
* 5 512
* 17 4098
* 17 512
+ 4101 4102
+ 17 4103
+ 4100 4104
+ 4099 4105
+ 5 4106
+ 4107 127
= 4108 1
+ 4095 112
+ 1 4110
+ 4106 127
+ 5 4112
= 4113 8
= 4112 1
+ 4094 112
+ 4080 4116
+ 4105 127
+ 4099 4118
+ 4099 1
= 4119 4120
= 4118 1
+ 4093 112
+ 4081 4123
+ 4104 127
+ 4100 4125
+ 4100 1
= 4126 4127
= 4125 1
+ 4092 112
+ 5 4130
+ 4103 127
+ 17 4132
= 4133 25
+ 4103 1
+ 4102 1
+ 4101 4136
= 4135 4137
* 512 519
* 112 4139
+ 4140 5
+ 4141 1
+ 4140 8
= 4142 4143
all 4144
spec 23 4082 770
spec 4145 4083 4146
spec 4138 112 4147
refl 4131
law 4149
subst 4134 4130 4085 4148 4150
+ 4104 1
+ 17 4135
= 4152 4153
+ 112 8
= 159 4155
all 4156
spec 23 5 770
spec 4157 4092 4158
spec 4154 112 4159
subst 4129 4131 4086 4151 4160
refl 4124
law 4162
subst 4128 4123 4086 4161 4163
+ 4105 1
+ 4100 4152
= 4165 4166
* 17 519
+ 4168 5
+ 4169 1
+ 4168 8
= 4170 4171
all 4172
spec 23 4081 770
spec 4173 4093 4174
spec 4167 112 4175
subst 4122 4124 4087 4164 4176
refl 4117
law 4178
subst 4121 4116 4087 4177 4179
+ 4106 1
+ 4099 4165
= 4181 4182
* 17 4139
+ 4184 5
+ 4185 1
+ 4184 8
= 4186 4187
all 4188
spec 23 4080 770
spec 4189 4094 4190
spec 4183 112 4191
subst 4115 4117 4088 4180 4192
refl 4111
law 4194
subst 4114 4110 4088 4193 4195
+ 4107 1
+ 5 4181
= 4197 4198
spec 23 1 770
spec 22 4095 4200
spec 4199 112 4201
subst 4109 4111 4089 4196 4202
= 4056 3004
= 4055 1
+ 4079 364
+ 51 4206
* 13 4207
+ 5 17
+ 4098 512
+ 51 4210
* 4209 4211
= 4212 1
+ 4080 4081
+ 1 4214
+ 4215 4093
+ 4099 4100
+ 5 4217
+ 4218 4104
= 4219 1
+ 4214 4093
+ 1 4221
+ 4217 4104
+ 5 4223
= 4224 8
+ 4217 1
+ 4099 4127
= 4226 4227
spec 4189 4081 4190
spec 4228 4093 4229
refl 4222
law 4231
subst 4225 4221 4095 4230 4232
+ 4218 1
+ 5 4226
= 4234 4235
spec 22 4214 4200
spec 4236 4093 4237
subst 4220 4222 4096 4233 4238
* 1 4207
* 5 4207
+ 4240 4241
* 5 4211
* 17 4211
+ 4243 4244
= 4245 1
+ 4215 4241
+ 4218 4244
= 4248 4234
= 4244 1
* 5 51
* 5 4206
+ 4251 4252
* 17 51
* 17 4210
+ 4254 4255
= 4256 1
+ 5 4252
+ 17 4255
= 4259 25
+ 4098 1
* 17 4261
+ 4101 70
= 4262 4263
* 112 8
+ 148 238
= 4265 4266
all 4267
spec 74 5 770
spec 4268 4079 4269
spec 4264 364 4270
refl 4258
law 4272
subst 4260 4252 4092 4271 4273
+ 1 4255
= 4256 4275
spec 53 5 770
refl 4253
law 4278
subst 4276 4251 5 4277 4279
subst 4257 4258 4093 4274 4280
* 17 216
+ 4254 70
= 4282 4283
spec 4268 51 4269
spec 4284 4206 4285
subst 4250 4253 4093 4281 4286
refl 4247
law 4288
subst 4249 4241 4093 4287 4289
+ 1 4244
= 4245 4291
= 4243 1
* 1 4206
+ 52 4294
* 5 4210
+ 4251 4296
= 4297 1
+ 1 4294
+ 5 4296
= 4300 8
* 5 4261
+ 4099 59
= 4302 4303
spec 74 1 770
spec 73 4079 4305
spec 4304 364 4306
refl 4299
law 4308
subst 4301 4294 4214 4307 4309
+ 1 4296
= 4297 4311
spec 53 1 770
refl 4295
law 4314
subst 4312 52 1 4313 4315
subst 4298 4299 4215 4310 4316
* 5 216
+ 4251 59
= 4318 4319
spec 73 51 4305
spec 4320 4206 4321
subst 4293 4295 4215 4317 4322
refl 4242
law 4324
subst 4292 4240 4215 4323 4325
subst 4246 4247 4216 4290 4326
* 4209 1
+ 59 70
= 4328 4329
spec 80 1 770
spec 79 5 4331
spec 4330 4207 4332
subst 4213 4242 4216 4327 4333
subst 4213 4216 4096 4239 4334
* 13 780
* 4209 2235
= 4337 4328
= 2235 1
+ 4206 51
+ 4210 51
= 4341 1
+ 51 364
+ 4079 4343
+ 4098 216
+ 51 4261
= 4345 4346
+ 4139 8
+ 4139 1
+ 5 4349
= 4348 4350
all 4351
spec 34 4079 770
spec 4352 51 4353
spec 4347 364 4354
+ 364 51
+ 4079 4356
+ 512 51
+ 4098 4358
= 4359 4261
+ 1 512
= 1368 4361
spec 15 364 770
spec 4362 51 4363
refl 4357
law 4365
subst 4360 4356 4343 4364 4366
+ 4210 1
+ 4098 1368
= 4368 4369
+ 4139 5
+ 4371 1
= 4372 4348
all 4373
spec 23 4079 770
spec 4374 364 4375
spec 4370 51 4376
subst 4342 4357 4344 4367 4377
subst 4342 4344 4207 4355 4378
s 4206
= 1 4341
+ 4206 0
s 4382
+ 4210 0
s 4384
= 4385 193
add0 4206
law 4387
refl 4383
law 4389
subst 4386 4382 4206 4388 4390
addS 4206 0
law 4392
subst 4342 4383 4380 4391 4393
refl 4340
law 4395
subst 4381 4340 4380 4394 4396
= 2235 193
= 2234 1
+ 51 127
* 4400 364
* 4343 512
= 4402 1
+ 364 4079
spec 4362 4079 4363
+ 834 4079
+ 865 4098
+ 1 4098
= 4407 4408
spec 56 364 770
refl 4406
law 4411
subst 4409 834 364 4410 4412
* 4343 1
* 364 1
+ 55 4415
= 4414 4416
+ 51 5
* 4418 1
+ 55 59
= 4419 4420
all 4421
spec 80 51 770
spec 4422 127 4423
spec 4417 364 4424
subst 4403 4406 4404 4413 4425
subst 4403 4404 4206 4405 4426
* 1 512
= 2234 4428
= 563 1
+ 127 51
= 1352 3008
spec 15 127 770
spec 4432 51 4433
= 1 4356
= 4356 1
+ 127 0
s 4437
+ 364 0
s 4439
= 4440 193
add0 127
law 4442
refl 4438
law 4444
subst 4441 4437 127 4443 4445
addS 127 0
law 4447
subst 4436 4438 561 4446 4448
refl 4431
law 4450
subst 4435 4431 561 4449 4451
subst 4430 4431 4400 4434 4452
refl 779
law 4454
subst 4429 561 4400 4453 4455
subst 4399 4401 4206 4427 4456
refl 780
law 4458
subst 4398 779 4206 4457 4459
subst 4339 4380 4340 4397 4460
subst 4339 4340 4207 4379 4461
refl 4336
law 4463
subst 4338 780 4207 4462 4464
= 4055 2240
spec 3581 1 3582
refl 4051
law 4468
subst 4466 8 13 4467 4469
subst 4205 4336 4208 4465 4470
subst 4205 4208 4096 4335 4471
refl 4052
law 4473
subst 4204 4051 4096 4472 4474
subst 4091 4097 4089 4203 4475
subst 4090 4052 4089 4476 4474
+ 4086 4215
+ 4102 127
+ 4101 4479
+ 17 4480
+ 4481 4218
= 4482 1
+ 4081 4085
+ 4080 4484
+ 1 4485
+ 5 4486
+ 4100 4480
+ 4099 4488
+ 5 4489
+ 17 4490
= 4491 1
+ 5 4485
+ 1 4493
+ 17 4489
+ 5 4495
= 4496 8
= 4495 1
+ 5 4484
+ 4080 4499
+ 17 4488
+ 4099 4501
= 4502 4120
+ 17 4127
+ 4100 25
= 4504 4505
+ 5 113
= 4155 4507
all 4508
spec 34 5 770
spec 4509 4081 4510
spec 4506 4085 4511
refl 4500
law 4513
subst 4503 4499 4087 4512 4514
+ 17 4120
+ 4099 25
= 4516 4517
spec 4509 4080 4510
spec 4518 4484 4519
subst 4498 4500 4088 4515 4520
refl 4494
law 4522
subst 4497 4493 4088 4521 4523
spec 4509 1 4510
spec 32 4485 4525
subst 4492 4494 4089 4524 4526
+ 4085 4215
+ 5 4528
+ 4480 4218
+ 17 4530
= 4531 25
= 4530 1
+ 4081 4084
+ 4080 4534
+ 1 4535
+ 4082 4536
+ 4100 4479
+ 4099 4538
+ 5 4539
+ 4101 4540
= 4541 1
+ 4082 4535
+ 1 4543
+ 4101 4539
+ 5 4545
= 4546 8
= 4545 1
+ 4082 4534
+ 4080 4549
+ 4101 4538
+ 4099 4551
= 4552 4120
+ 4101 4127
+ 4101 1
+ 4100 4555
= 4554 4556
+ 4140 1
+ 5 4558
= 4143 4559
all 4560
spec 34 4082 770
spec 4561 4081 4562
spec 4557 4084 4563
refl 4550
law 4565
subst 4553 4549 4484 4564 4566
+ 4101 4120
+ 4099 4555
= 4568 4569
spec 4561 4080 4562
spec 4570 4534 4571
subst 4548 4550 4485 4567 4572
refl 4544
law 4574
subst 4547 4543 4485 4573 4575
+ 4101 8
+ 5 4555
= 4577 4578
spec 4561 1 4562
spec 4579 4535 4580
subst 4542 4544 4486 4576 4581
+ 4084 4215
+ 4082 4583
+ 4479 4218
+ 4101 4585
= 4586 4555
= 4585 1
+ 4081 112
+ 4080 4589
+ 1 4590
+ 4083 4591
+ 4100 127
+ 4099 4593
+ 5 4594
+ 4102 4595
= 4596 1
+ 4083 4590
+ 1 4598
+ 4102 4594
+ 5 4600
= 4601 8
= 4600 1
+ 4083 4589
+ 4080 4604
+ 4102 4593
+ 4099 4606
= 4607 4120
+ 4102 4127
+ 4100 4136
= 4609 4610
* 112 519
+ 4612 8
+ 4612 1
+ 5 4614
= 4613 4615
all 4616
spec 34 4083 770
spec 4617 4081 4618
spec 4611 112 4619
refl 4605
law 4621
subst 4608 4604 4534 4620 4622
+ 4102 4120
+ 4099 4136
= 4624 4625
spec 4617 4080 4618
spec 4626 4589 4627
subst 4603 4605 4535 4623 4628
refl 4599
law 4630
subst 4602 4598 4535 4629 4631
+ 4102 8
+ 5 4136
= 4633 4634
spec 4617 1 4618
spec 4635 4590 4636
subst 4597 4599 4536 4632 4637
+ 112 4215
+ 4083 4639
+ 127 4218
+ 4102 4641
= 4642 4136
= 4641 1
+ 112 4214
+ 1 4645
+ 127 4217
+ 5 4647
= 4648 8
= 4647 1
+ 112 4081
+ 4080 4651
+ 127 4100
+ 4099 4653
= 4654 4120
= 128 3004
spec 15 112 770
spec 4656 4081 4657
refl 4652
law 4659
subst 4655 4651 4589 4658 4660
+ 127 4120
+ 4099 128
= 4662 4663
+ 364 8
+ 5 1352
= 4665 4666
all 4667
spec 34 112 770
spec 4668 4080 4669
spec 4664 4081 4670
subst 4650 4652 4590 4661 4671
refl 4646
law 4673
subst 4649 4645 4590 4672 4674
+ 127 8
+ 5 128
= 4676 4677
spec 4668 1 4669
spec 4678 4214 4679
subst 4644 4646 4591 4675 4680
refl 4640
law 4682
subst 4643 4639 4591 4681 4683
+ 4479 1
+ 4102 128
= 4685 4686
+ 4612 5
+ 4688 1
= 4689 4613
all 4690
spec 23 4083 770
spec 4691 112 4692
spec 4687 4215 4693
subst 4588 4640 4592 4684 4694
subst 4588 4592 4536 4638 4695
refl 4584
law 4697
subst 4587 4583 4536 4696 4698
+ 4480 1
+ 4101 4685
= 4700 4701
spec 4145 4084 4146
spec 4702 4215 4703
subst 4533 4584 4537 4699 4704
subst 4533 4537 4486 4582 4705
refl 4529
law 4707
subst 4532 4528 4486 4706 4708
+ 4481 1
+ 17 4700
= 4710 4711
spec 4157 4085 4158
spec 4712 4215 4713
subst 4483 4529 4487 4709 4714
subst 4483 4487 4089 4527 4715
+ 4086 2841
+ 4481 4069
= 4718 4710
= 4069 1
* 4207 1
* 4211 5
= 4722 1
* 4206 1
+ 55 4724
* 51 5
* 4210 5
+ 4726 4727
= 4728 1
+ 1 4724
+ 5 4727
= 4731 8
= 4727 1
* 4079 1
+ 4734 4415
* 4098 5
* 512 5
+ 4736 4737
= 4738 1
+ 4080 4415
+ 4099 4737
= 4741 4120
= 1312 4428
spec 66 364 770
spec 4743 1 4744
refl 4740
law 4746
subst 4742 4415 4081 4745 4747
+ 1 4737
= 4738 4749
= 4736 1
* 127 4081
* 364 4100
= 4753 1
* 1 127
* 4755 364
* 4083 1
* 5 4415
= 4757 4758
spec 86 1 770
spec 85 127 4760
spec 4759 364 4761
* 127 1
* 4763 364
* 1170 512
= 4765 4428
= 4415 4081
spec 66 127 770
spec 4767 1 4768
refl 4764
law 4770
subst 4766 4763 4755 4769 4771
= 1 4765
* 1170 1
* 364 59
= 4774 4775
* 4737 1
* 512 59
= 4777 4778
all 4779
spec 86 127 770
spec 4780 1 4781
spec 4776 364 4782
subst 4773 4764 4752 4783 4771
subst 4754 4764 4756 4772 4784
subst 4754 4756 4080 4762 4785
* 127 4415
* 364 4737
= 4788 4415
refl 4787
law 4790
subst 4789 4415 4081 4745 4791
* 4098 1
* 364 1312
= 4793 4794
spec 4780 364 4781
spec 4795 1 4796
subst 4751 4787 4752 4792 4797
subst 4751 4752 4080 4786 4798
refl 4735
law 4800
subst 4750 4734 4080 4799 4801
subst 4739 4740 4214 4748 4802
* 4210 1
+ 4793 1312
= 4804 4805
* 4371 1
* 4139 1
+ 4808 59
= 4807 4809
all 4810
spec 80 4079 770
spec 4811 364 4812
spec 4806 1 4813
subst 4733 4735 4214 4803 4814
refl 4730
law 4816
subst 4732 4724 4214 4815 4817
+ 1 4727
= 4728 4819
spec 56 1 770
refl 4725
law 4822
subst 4820 55 1 4821 4823
subst 4729 4730 4215 4818 4824
* 4211 1
+ 55 4804
= 4826 4827
spec 4422 4206 4423
spec 4828 1 4829
subst 4723 4725 4215 4825 4830
= 4069 64
subst 4832 780 4207 4462 4072
subst 4720 4721 4215 4831 4833
refl 4717
law 4835
subst 4719 2841 4215 4834 4836
+ 1 4069
= 4077 4838
= 4065 1
= 4065 3004
= 4064 1
= 4064 70
refl 4058
law 4844
subst 4843 780 4207 4462 4845
subst 4842 4241 4093 4287 4846
refl 4059
law 4848
subst 4841 4058 4093 4847 4849
subst 4840 4123 4086 4161 4850
+ 4059 2841
refl 4852
law 4853
subst 4839 4059 4086 4851 4854
subst 4078 4717 4478 4837 4855
subst 4078 4478 4089 4716 4856
subst 4078 4089 4052 4477 4857
subst 4067 2841 17 4076 4858
subst 4057 4059 512 4063 4859
mp 4053 4054 4860
intro 4861
mp 4050 770 4862
intro 4863
gen 4864
mp 4044 770 4865
intro 4866
dne 4867
mp 4041 770 4868
intro 4869
gen 4870
mp 465 4036 4871
intro 4872
dne 4873
mp 479 4030 4874
intro 4875
intro 4876
intro 4877
gen 4878
gen 4879
gen 4880
gen 4881
gen 4882
mp 489 4023 4883
intro 4884
* 127 112
+ 4886 17
* 666 4887
+ 112 4888
= 4889 1
* 5 112
* 1 4891
* 17 112
* 1 4893
* 112 112
* 17 4895
* 1 4896
+ 17 4893
+ 5 4898
+ 4897 4899
+ 4894 4900
+ 4892 4901
+ 64 4902
* 5 4887
+ 4904 112
* 4905 561
+ 4906 17
= 1 4907
= 4907 1
+ 4897 4898
+ 4894 4910
+ 4892 4911
+ 64 4912
+ 4913 5
* 5 17
* 17 127
* 5 4916
* 112 127
* 5 4918
* 127 127
* 112 4920
* 5 4921
+ 112 4918
+ 4922 4923
+ 4919 4924
+ 4917 4925
+ 4915 4926
+ 4927 17
= 4928 1
+ 4912 5
+ 64 4930
+ 4926 17
+ 4915 4932
+ 4915 1
= 4933 4934
= 4932 1
+ 4911 5
+ 4892 4937
+ 4925 17
+ 4917 4939
+ 4917 1
= 4940 4941
= 4939 1
+ 4910 5
+ 4894 4944
+ 4924 17
+ 4919 4946
+ 4919 1
= 4947 4948
= 4946 1
+ 4898 5
+ 4897 4951
+ 4923 17
+ 4922 4953
+ 4922 1
= 4954 4955
= 4953 1
+ 5 4893
+ 17 4958
+ 112 25
+ 17 113
= 4960 4961
all 4678
spec 34 17 770
spec 4963 5 4964
spec 4962 4893 4965
+ 4893 5
+ 17 4967
+ 4918 17
+ 112 4969
= 4970 113
+ 4918 1
+ 1 4918
= 4972 4973
spec 15 4893 770
spec 4974 5 4975
refl 4968
law 4977
subst 4971 4967 4958 4976 4978
+ 4923 1
+ 112 4972
= 4980 4981
+ 1609 1
= 4983 4676
all 4984
spec 23 17 770
spec 4985 4893 4986
spec 4982 5 4987
subst 4957 4968 4959 4979 4988
subst 4957 4959 4899 4966 4989
refl 4952
law 4991
subst 4956 4951 4899 4990 4992
+ 4924 1
+ 4922 4980
= 4994 4995
* 364 364
* 127 4997
* 17 4998
+ 4999 5
+ 5000 1
+ 4999 8
= 5001 5002
all 5003
spec 23 4897 770
spec 5004 4898 5005
spec 4996 5 5006
subst 4950 4952 4900 4993 5007
refl 4945
law 5009
subst 4949 4944 4900 5008 5010
+ 4925 1
+ 4919 4994
= 5012 5013
* 17 4079
+ 5015 5
+ 5016 1
+ 5015 8
= 5017 5018
all 5019
spec 23 4894 770
spec 5020 4910 5021
spec 5014 5 5022
subst 4943 4945 4901 5011 5023
refl 4938
law 5025
subst 4942 4937 4901 5024 5026
+ 4926 1
+ 4917 5012
= 5028 5029
* 112 364
* 17 5031
+ 5032 5
+ 5033 1
+ 5032 8
= 5034 5035
all 5036
spec 23 4892 770
spec 5037 4911 5038
spec 5030 5 5039
subst 4936 4938 4902 5027 5040
refl 4931
law 5042
subst 4935 4930 4902 5041 5043
+ 4927 1
+ 4915 5028
= 5045 5046
+ 4967 1
+ 4893 8
= 5048 5049
all 5050
spec 23 64 770
spec 5051 4912 5052
spec 5047 5 5053
subst 4929 4931 4903 5044 5054
= 4907 42
= 4906 1
+ 4894 17
+ 64 5058
+ 51 112
* 5059 5060
+ 4919 112
+ 4915 5062
* 5063 4400
= 5064 1
+ 64 4892
+ 5066 4911
+ 4915 4917
+ 5068 1
+ 4915 4941
= 5069 5070
spec 5051 4892 5052
spec 5071 4911 5072
* 64 5060
* 5058 5060
+ 5074 5075
* 4915 4400
* 5062 4400
+ 5077 5078
= 5079 1
+ 5066 5075
+ 5068 5078
= 5082 5069
= 5078 1
+ 4894 4897
+ 5085 4898
+ 4919 4922
+ 5087 1
+ 4919 4955
= 5088 5089
spec 5020 4897 5021
spec 5090 4898 5091
* 4894 5060
* 17 5060
+ 5093 5094
* 4919 4400
* 112 4400
+ 5096 5097
= 5098 1
+ 5085 5094
+ 5087 5097
= 5101 5088
= 5097 1
+ 4254 4893
* 112 51
+ 5105 4918
= 5106 4973
spec 53 17 770
refl 5104
law 5109
subst 5107 4254 17 5108 5110
* 112 216
+ 5105 238
= 5112 5113
* 127 8
* 127 5
+ 5116 4763
= 5115 5117
all 5118
spec 74 17 770
spec 5119 51 5120
spec 5114 112 5121
subst 5103 5104 4898 5111 5122
refl 5100
law 5124
subst 5102 5094 4898 5123 5125
+ 1 5097
= 5098 5127
= 5096 1
* 4894 51
* 4894 112
+ 5130 5131
* 4919 51
* 4919 127
+ 5133 5134
= 5135 1
+ 4894 5131
+ 4919 5134
= 5138 4948
= 5134 1
* 4893 112
* 1 5141
* 4918 127
* 5 5143
= 5144 59
* 4918 1
* 112 4763
= 5146 5147
* 5116 1
* 127 59
= 5149 5150
all 5151
spec 86 17 770
spec 5152 112 5153
spec 5148 112 5154
refl 5142
law 5156
subst 5145 5141 4896 5155 5157
* 4919 1
* 5 5146
= 5159 5160
spec 85 4893 4760
spec 5161 112 5162
subst 5140 5142 4897 5158 5163
refl 5137
law 5165
subst 5139 5131 4897 5164 5166
+ 1 5134
= 5135 5168
spec 53 4894 770
refl 5132
law 5171
subst 5169 5130 4894 5170 5172
subst 5136 5137 5085 5167 5173
* 4919 216
+ 5133 5159
= 5175 5176
* 5015 8
* 5015 5
* 5015 1
+ 5179 5180
= 5178 5181
all 5182
spec 74 4894 770
spec 5183 51 5184
spec 5177 112 5185
subst 5129 5132 5085 5174 5186
refl 5095
law 5188
subst 5128 5093 5085 5187 5189
subst 5099 5100 5086 5126 5190
* 5062 1
+ 5159 238
= 5192 5193
* 5016 1
+ 5180 59
= 5195 5196
all 5197
spec 80 4894 770
spec 5198 17 5199
spec 5194 5060 5200
subst 5084 5095 5086 5191 5201
subst 5084 5086 4911 5092 5202
refl 5081
law 5204
subst 5083 5075 4911 5203 5205
+ 1 5078
= 5079 5207
= 5077 1
* 64 51
* 64 112
+ 5210 5211
* 4915 51
* 4915 127
+ 5213 5214
= 5215 1
+ 64 5211
+ 4915 5214
= 5218 4934
* 4915 1
* 5 70
= 5220 5221
spec 85 5 4760
spec 5222 112 5223
refl 5217
law 5225
subst 5219 5211 4892 5224 5226
+ 1 5214
= 5215 5228
spec 53 64 770
refl 5212
law 5231
subst 5229 5210 64 5230 5232
subst 5216 5217 5066 5227 5233
* 4915 216
+ 5213 5220
= 5235 5236
* 4893 8
* 4893 5
* 4893 1
+ 5239 5240
= 5238 5241
all 5242
spec 74 64 770
spec 5243 51 5244
spec 5237 112 5245
subst 5209 5212 5066 5234 5246
refl 5076
law 5248
subst 5208 5074 5066 5247 5249
subst 5080 5081 5067 5206 5250
* 5063 1
+ 5220 5192
= 5252 5253
* 4967 1
+ 5240 59
= 5255 5256
all 5257
spec 80 64 770
spec 5258 5058 5259
spec 5254 5060 5260
subst 5065 5076 5067 5251 5261
subst 5065 5067 4913 5073 5262
* 5059 283
* 5063 561
= 5265 5252
= 561 1
+ 112 51
spec 4656 51 4657
= 1 4431
= 4431 1
+ 112 0
s 5272
= 4438 193
add0 112
law 5275
refl 5273
law 5277
subst 5274 5272 112 5276 5278
addS 112 0
law 5280
subst 5271 5273 283 5279 5281
refl 5268
law 5283
subst 5270 5268 283 5282 5284
subst 5267 5268 5060 5269 5285
refl 5264
law 5287
subst 5266 283 5060 5286 5288
* 1 561
= 4906 5290
= 4905 1
+ 64 4894
+ 5293 17
+ 4915 4919
+ 5295 1
+ 4915 4948
= 5296 5297
spec 5051 4894 5052
spec 5298 17 5299
= 4905 1822
= 4904 1
* 1 4958
* 5 25
+ 4915 59
= 5304 5305
spec 73 5 4305
spec 5306 4893 5307
= 4904 59
= 4887 1
= 4887 42
= 4763 4755
spec 66 112 770
spec 5312 17 5313
refl 445
law 5315
subst 5311 348 4893 5314 5316
subst 5310 4967 4958 4976 5317
refl 448
law 5319
subst 5309 445 4958 5318 5320
subst 5302 5303 5293 5308 5321
refl 449
law 5323
subst 5301 448 5293 5322 5324
subst 5292 5294 5059 5300 5325
refl 450
law 5327
subst 5291 449 5059 5326 5328
subst 5057 5264 5061 5289 5329
subst 5057 5061 4913 5263 5330
refl 451
law 5332
subst 5056 450 4913 5331 5333
subst 4909 4914 4903 5055 5334
subst 4908 451 4903 5335 5333
+ 4897 4958
+ 4894 5337
+ 4892 5338
+ 64 5339
+ 17 5340
+ 17 4918
+ 4922 5342
+ 4919 5343
+ 4917 5344
+ 4915 5345
+ 112 5346
= 5347 1
+ 17 5339
+ 64 5349
+ 112 5345
+ 4915 5351
= 5352 4934
= 5351 1
+ 17 5338
+ 4892 5355
+ 112 5344
+ 4917 5357
= 5358 4941
= 5357 1
+ 17 5337
+ 4894 5361
+ 112 5343
+ 4919 5363
= 5364 4948
= 5363 1
+ 4897 4959
+ 112 5342
+ 4922 5368
= 5369 4955
refl 5367
law 5371
subst 5370 4959 4899 4966 5372
+ 112 4955
+ 4922 113
= 5374 5375
spec 4963 4897 4964
spec 5376 4958 5377
subst 5366 5367 4900 5373 5378
refl 5362
law 5380
subst 5365 5361 4900 5379 5381
+ 112 4948
+ 4919 113
= 5383 5384
spec 4963 4894 4964
spec 5385 5337 5386
subst 5360 5362 4901 5382 5387
refl 5356
law 5389
subst 5359 5355 4901 5388 5390
+ 112 4941
+ 4917 113
= 5392 5393
spec 4963 4892 4964
spec 5394 5338 5395
subst 5354 5356 4902 5391 5396
refl 5350
law 5398
subst 5353 5349 4902 5397 5399
+ 112 4934
+ 4915 113
= 5401 5402
spec 4963 64 4964
spec 5403 5339 5404
subst 5348 5350 4903 5400 5405
= 4889 113
= 4888 1
* 1 112
+ 1 5409
+ 51 5410
* 5411 4958
* 5 127
+ 5 5413
+ 51 5414
* 5415 5342
= 5416 1
+ 4892 5085
+ 64 5418
+ 4958 5419
+ 4917 5087
+ 4915 5421
+ 5342 5422
= 5423 1
+ 4897 4893
+ 4894 5425
+ 4892 5426
+ 64 5427
+ 5 5428
+ 4922 4918
+ 4919 5430
+ 4917 5431
+ 4915 5432
+ 17 5433
= 5434 1
+ 5 5427
+ 64 5436
+ 17 5432
+ 4915 5438
= 5439 4934
= 5438 1
+ 5 5426
+ 4892 5442
+ 17 5431
+ 4917 5444
= 5445 4941
= 5444 1
+ 5 5425
+ 4894 5448
+ 17 5430
+ 4919 5450
= 5451 4948
+ 17 4955
+ 4922 25
= 5453 5454
spec 4509 4897 4510
spec 5455 4893 5456
refl 5449
law 5458
subst 5452 5448 5337 5457 5459
+ 17 4948
+ 4919 25
= 5461 5462
spec 4509 4894 4510
spec 5463 5425 5464
subst 5447 5449 5338 5460 5465
refl 5443
law 5467
subst 5446 5442 5338 5466 5468
+ 17 4941
+ 4917 25
= 5470 5471
spec 4509 4892 4510
spec 5472 5426 5473
subst 5441 5443 5339 5469 5474
refl 5437
law 5476
subst 5440 5436 5339 5475 5477
+ 17 4934
+ 4915 25
= 5479 5480
spec 4509 64 4510
spec 5481 5427 5482
subst 5435 5437 5340 5478 5483
+ 4893 5419
+ 5 5485
+ 4918 5422
+ 17 5487
= 5488 25
= 5487 1
+ 4893 5418
+ 64 5491
+ 4918 5421
+ 4915 5493
= 5494 4934
= 5493 1
+ 4893 5085
+ 4892 5497
+ 4918 5087
+ 4917 5499
= 5500 4941
= 5499 1
+ 4893 4897
+ 4894 5503
+ 4918 4922
+ 4919 5505
= 5506 4948
spec 4974 4897 4975
refl 5504
law 5509
subst 5507 5503 5425 5508 5510
+ 4918 4948
+ 4919 4972
= 5512 5513
+ 4079 8
+ 4079 1
+ 5 5516
= 5515 5517
all 5518
spec 34 4893 770
spec 5519 4894 5520
spec 5514 4897 5521
subst 5502 5504 5426 5511 5522
refl 5498
law 5524
subst 5501 5497 5426 5523 5525
+ 4918 4941
+ 4917 4972
= 5527 5528
spec 5519 4892 5520
spec 5529 5085 5530
subst 5496 5498 5427 5526 5531
refl 5492
law 5533
subst 5495 5491 5427 5532 5534
+ 4918 4934
+ 4915 4972
= 5536 5537
spec 5519 64 5520
spec 5538 5418 5539
subst 5490 5492 5428 5535 5540
refl 5486
law 5542
subst 5489 5485 5428 5541 5543
+ 5342 1
+ 17 4972
= 5545 5546
spec 4157 4893 4158
spec 5547 5419 5548
subst 5424 5486 5429 5544 5549
subst 5424 5429 5340 5484 5550
* 51 4958
* 5410 4958
+ 5552 5553
* 51 5342
* 5414 5342
+ 5555 5556
= 5557 1
+ 4958 5553
+ 5342 5556
= 5560 5545
= 5556 1
+ 4892 4897
+ 5293 5563
+ 4917 4922
+ 5295 5565
= 5566 1
+ 4894 5563
+ 64 5568
+ 4919 5565
+ 4915 5570
= 5571 4934
+ 4919 4941
+ 4917 4948
= 5573 5574
+ 5015 1
+ 5 5576
= 5018 5577
all 5578
spec 34 4894 770
spec 5579 4892 5580
spec 5575 4897 5581
refl 5569
law 5583
subst 5572 5568 5418 5582 5584
spec 5298 5563 5299
subst 5567 5569 5419 5585 5586
* 5409 4958
+ 5303 5588
* 5 5342
* 5413 5342
+ 5590 5591
= 5592 1
+ 5293 5588
+ 5295 5591
= 5595 5296
= 5591 1
* 5409 5
* 5409 4893
+ 5598 5599
* 5413 17
* 5413 4918
+ 5601 5602
= 5603 1
+ 4892 5599
+ 4917 5602
= 5606 4941
= 5602 1
* 112 4893
* 1 5609
* 127 4918
* 5 5611
= 5612 59
= 5611 1
* 348 112
* 4886 127
= 5616 4755
refl 5615
law 5618
subst 5617 348 4893 5314 5619
= 1 5616
* 4886 1
* 127 238
= 5622 5623
all 4776
spec 86 112 770
spec 5625 17 5626
spec 5624 112 5627
subst 5621 5615 5609 5628 5619
subst 5614 5615 5141 5620 5629
subst 5614 5141 4896 5155 5630
refl 5610
law 5632
subst 5613 5609 4896 5631 5633
* 5413 1
* 5 4763
= 5635 5636
spec 85 112 4760
spec 5637 4893 5638
subst 5608 5610 4897 5634 5639
refl 5605
law 5641
subst 5607 5599 4897 5640 5642
+ 1 5602
= 5603 5644
= 5601 1
* 1 148
* 5 146
= 5648 59
spec 5312 5 5313
refl 5647
law 5651
subst 5649 148 4891 5650 5652
spec 5637 5 5638
subst 5646 5647 4892 5653 5654
refl 5600
law 5656
subst 5645 5598 4892 5655 5657
subst 5604 5605 5563 5643 5658
* 5413 25
+ 5601 5635
= 5660 5661
* 17 364
* 5663 8
* 5663 5
* 5663 1
+ 5665 5666
= 5664 5667
all 5668
spec 74 5409 770
spec 5669 5 5670
spec 5662 4893 5671
subst 5597 5600 5563 5659 5672
refl 5594
law 5674
subst 5596 5588 5563 5673 5675
+ 1 5591
= 5592 5677
refl 5589
law 5679
subst 5678 5303 5293 5308 5680
subst 5593 5594 5564 5676 5681
* 5414 1
+ 59 5635
= 5683 5684
spec 79 5409 4331
spec 5685 4958 5686
subst 5562 5589 5564 5682 5687
subst 5562 5564 5419 5587 5688
refl 5559
law 5690
subst 5561 5553 5419 5689 5691
+ 1 5556
= 5557 5693
= 5555 1
* 51 4893
+ 4726 5696
* 51 4918
+ 3780 5698
= 5699 1
+ 5 5696
+ 17 5698
= 5702 25
spec 56 4893 770
refl 5701
law 5705
subst 5703 5696 4893 5704 5706
+ 1 5698
= 5699 5708
spec 56 5 770
refl 5697
law 5711
subst 5709 4726 5 5710 5712
subst 5700 5701 4958 5707 5713
* 51 25
+ 3780 55
= 5715 5716
* 51 8
+ 4726 55
= 5718 5719
all 5720
spec 74 51 770
spec 5721 5 5722
spec 5717 4893 5723
subst 5695 5697 4958 5714 5724
refl 5554
law 5726
subst 5694 5552 4958 5725 5727
subst 5558 5559 5420 5692 5728
* 5415 1
+ 55 5683
= 5730 5731
spec 4422 5410 4423
spec 5732 4958 5733
subst 5417 5554 5420 5729 5734
subst 5417 5420 5340 5551 5735
* 5411 445
* 5415 4887
= 5738 5730
refl 5737
law 5740
subst 5739 445 4958 5318 5741
* 1 4887
= 4888 5743
= 666 1
+ 5410 51
+ 5414 51
= 5747 1
+ 51 5409
+ 1 5749
+ 5 216
+ 51 8
= 5751 5752
spec 34 1 770
spec 33 51 5754
spec 5753 5409 5755
+ 5409 51
+ 1 5757
+ 5413 51
+ 5 5759
= 5760 8
+ 5413 1
+ 1 5413
= 5762 5763
spec 15 5409 770
spec 5764 51 5765
refl 5758
law 5767
subst 5761 5757 5749 5766 5768
+ 5414 1
+ 5 5762
= 5770 5771
spec 22 5409 4200
spec 5772 51 5773
subst 5748 5758 5750 5769 5774
subst 5748 5750 5411 5756 5775
s 5410
= 1 5747
+ 5410 0
s 5779
+ 5414 0
s 5781
= 5782 193
add0 5410
law 5784
refl 5780
law 5786
subst 5783 5779 5410 5785 5787
addS 5410 0
law 5789
subst 5748 5780 5777 5788 5790
refl 5746
law 5792
subst 5778 5746 5777 5791 5793
= 666 193
= 568 1
* 5060 1
* 4400 5
= 5798 1
+ 55 238
+ 4726 5116
= 5801 1
+ 1 238
+ 5 5116
= 5804 8
spec 5312 1 5313
refl 5803
law 5807
subst 5805 238 5409 5806 5808
+ 1 5116
= 5801 5810
refl 5800
law 5812
subst 5811 55 1 4821 5813
subst 5802 5803 5410 5809 5814
* 4400 1
+ 55 4763
= 5816 5817
spec 4422 112 4423
spec 5818 1 5819
subst 5799 5800 5410 5815 5820
= 568 64
refl 288
law 5823
subst 5822 283 5060 5286 5824
subst 5796 5797 5410 5821 5825
refl 444
law 5827
subst 5795 288 5410 5826 5828
subst 5745 5777 5746 5794 5829
subst 5745 5746 5411 5776 5830
refl 446
law 5832
subst 5744 444 5411 5831 5833
subst 5408 5737 5412 5742 5834
subst 5408 5412 5340 5736 5835
refl 447
law 5837
subst 5407 446 5340 5836 5838
subst 4890 5341 4903 5406 5839
subst 4890 4903 451 5336 5840
gen 5841
gen 5842
gen 5843
gen 5844
mp 456 4885 5845
intro 5846
imp 423 3608
all 5848
imp 5849 89
all 5850
imp 5851 89
imp 204 5852
all 5853
spec 5853 1 770
spec 92 1 770
mp 92 5855 5856
intro 5857
imp 287 3608
all 5859
imp 5860 89
all 5861
imp 5862 89
imp 379 5863
imp 5853 5864
all 5865
= 7 0
imp 5867 89
all 5868
imp 5869 89
imp 5870 434
all 5871
imp 5872 89
all 5873
imp 5874 89
imp 97 5875
ind 5853
* 6 112
s 5878
* 5879 1
* 303 0
s 5881
= 5880 5882
imp 5883 89
all 5884
imp 5885 89
imp 5870 5886
all 5887
spec 5873 0 770
spec 181 1 770
imp 97 186
imp 2082 5891
= 665 17
imp 5893 89
all 5894
imp 5895 89
imp 108 2122
imp 5896 5897
all 5898
spec 125 193 770
spec 5899 0 5900
spec 5892 1 5901
mp 5870 5902 770
spec 97 1 770
mp 97 5903 5904
mp 180 5890 5905
intro 5906
dne 5907
intro 5908
gen 5909
mp 5888 5889 5910
intro 5911
intro 5912
mp 5876 5877 5913
spec 2800 5 2801
mp 102 5915 2803
mp 379 5916 770
mp 204 770 5917
= 7 561
imp 5919 89
all 5920
imp 5921 89
* 2235 17
s 5923
= 3618 5924
imp 5925 89
all 5926
imp 5927 89
imp 5922 5928
all 5929
imp 5930 89
all 5931
imp 5932 89
* 384 5
= 5934 3823
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
= 169 112
imp 5941 89
all 5942
imp 5943 89
* 514 5
= 5945 3834
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 808 5952
imp 3761 5953
imp 2233 5954
imp 2226 5955
imp 1700 2283
imp 229 5957
all 5958
* 685 5
s 3866
= 5960 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 379 5968
imp 2369 5969
imp 5959 5970
imp 2279 5971
all 5972
= 216 519
imp 5974 89
all 5975
imp 5976 89
= 59 690
imp 5978 89
all 5979
imp 5980 89
imp 363 5981
imp 229 5982
all 5983
* 1009 5
* 926 1
s 5986
= 5985 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 379 5994
imp 375 5995
imp 5984 5996
imp 5977 5997
all 5998
all 5999
spec 400 112 770
spec 6000 17 6001
spec 5973 17 6002
spec 5956 5 6003
mp 359 6004 770
mp 371 6005 770
mp 798 6006 800
mp 5944 6007 770
= 7 563
imp 6009 89
all 6010
imp 6011 89
* 3959 17
s 6013
= 3991 6014
imp 6015 89
all 6016
imp 6017 89
imp 6012 6018
all 6019
imp 6020 89
all 6021
imp 6022 89
= 7 1215
imp 6024 89
all 6025
imp 6026 89
* 2547 1
* 2578 17
s 6029
= 6028 6030
imp 6031 89
all 6032
imp 6033 89
imp 6027 6034
all 6035
imp 6036 89
all 6037
imp 6038 89
* 127 6014
+ 6040 17
* 3959 6041
s 6042
= 3991 6043
imp 6044 89
all 6045
imp 6046 89
imp 6012 6047
all 6048
* 17 3823
+ 6050 1
spec 6037 6051 770
* 1009 1
= 6053 5
imp 6054 89
all 6055
imp 6056 89
s 4069
* 3667 6058
* 112 6058
+ 6060 5
* 2235 6061
s 6062
= 1 6043
* 3959 1
s 6065
* 127 6066
+ 6067 1
* 3959 6068
s 6069
* 3961 6066
= 6070 6071
* 2578 1
s 6073
* 5 6074
+ 6075 1
* 2578 6076
s 6077
* 2578 5
s 6079
* 6080 6074
= 6078 6081
all 6082
spec 411 2235 770
spec 6083 112 6084
spec 6072 5 6085
refl 6063
law 6087
subst 6064 6063 6059 6086 6088
= 1 127
imp 6090 89
* 3961 6014
= 3991 6092
imp 6093 89
all 6094
imp 6095 89
* 2578 364
s 6097
= 6053 6098
imp 6099 89
all 6100
imp 6101 89
* 6098 5
= 6053 6103
imp 6104 89
all 6105
imp 6106 89
imp 6102 6107
= 3911 17
imp 6109 89
all 6110
imp 6111 89
= 3911 69
imp 6113 89
all 6114
imp 6115 89
imp 6112 6116
all 6117
* 193 512
s 6119
spec 249 6120 770
spec 6118 3667 6121
spec 6108 6058 6122
= 7 364
imp 6124 89
all 6125
imp 6126 89
= 6028 6098
imp 6128 89
all 6129
imp 6130 89
imp 3988 6131
spec 6132 1 770
spec 209 127 3555
spec 252 1 770
spec 251 127 6135
mp 6012 6136 770
mp 1532 6134 6137
mp 6091 6138 770
mp 6127 6133 6139
mp 3995 6123 6140
mp 6096 770 6141
intro 6142
* 2578 112
s 6144
* 6098 6145
= 6028 6146
imp 6147 89
all 6148
imp 6149 89
subst 1308 1 127 770 1310
* 1215 690
s 6152
* 6153 1
= 6154 5
imp 6155 89
all 6156
imp 6157 89
* 6058 3667
= 1 6092
* 3961 1
* 1 3961
= 6161 6162
spec 66 3667 770
spec 6163 6058 6164
refl 6059
law 6166
subst 6160 6059 6159 6165 6167
* 563 519
s 6169
* 6170 1
= 6171 6014
imp 6172 89
all 6173
imp 6174 89
= 6154 6145
imp 6176 89
all 6177
imp 6178 89
* 6145 5
= 6154 6180
imp 6181 89
all 6182
imp 6183 89
imp 6179 6184
* 1832 931
s 6186
* 6187 1
= 6188 17
imp 6189 89
all 6190
imp 6191 89
= 6188 69
imp 6193 89
all 6194
imp 6195 89
imp 6192 6196
all 6197
* 561 512
s 6199
spec 249 6200 770
spec 6198 6058 6201
spec 6185 3667 6202
* 6200 17
= 6204 6058
spec 6173 17 770
mp 6205 6206 770
intro 6207
mp 6175 6203 6208
subst 6158 6159 6059 6168 6209
subst 6150 127 1 6151 6210
mp 6096 770 6211
intro 6212
mp 6091 6143 6213
intro 6214
dne 6215
subst 6057 6059 6063 6089 6216
intro 6217
gen 6218
mp 6049 6052 6219
intro 6220
mp 6039 770 6221
intro 6222
gen 6223
mp 5937 770 6224
intro 6225
dne 6226
mp 6023 770 6227
intro 6228
gen 6229
mp 5940 6008 6230
intro 6231
dne 6232
mp 5933 770 6233
intro 6234
gen 6235
mp 5851 5918 6236
intro 6237
dne 6238
intro 6239
intro 6240
gen 6241
mp 5866 5914 6242
mp 5854 5858 6243
intro 6244
intro 6245
gen 6246
gen 6247
mp 443 5847 6248
intro 6249
s 148
* 17 6251
+ 6252 5
* 112 6253
s 6254
= 6255 1
* 17 17
* 5 6257
* 1 6258
* 1 17
+ 6260 4915
+ 6259 6261
+ 51 6262
s 348
* 6264 6251
= 1 6265
= 6265 1
+ 51 4915
+ 51 6260
* 6268 6269
+ 51 4893
+ 51 4891
* 6271 6272
= 6273 1
+ 6259 4915
+ 6269 6275
* 5 4896
+ 6277 4893
+ 6272 6278
= 6279 1
+ 6260 6275
+ 51 6281
+ 4891 6278
+ 51 6283
= 6284 216
+ 6277 1
+ 4891 6286
+ 4891 1
+ 6277 6288
= 6287 6289
+ 4916 8
+ 4916 1
+ 5 6292
= 6291 6293
all 6294
spec 34 6260 770
spec 6295 6259 6296
spec 6290 4915 6297
refl 6282
law 6299
subst 6285 6281 6262 6298 6300
+ 6272 1
+ 51 6288
= 6302 6303
+ 4418 1
= 6305 5752
all 6306
spec 23 51 770
spec 6307 6260 6308
spec 6304 6275 6309
subst 6280 6282 6263 6301 6310
* 51 6269
* 4915 6269
+ 6312 6313
* 51 6272
* 4893 6272
+ 6315 6316
= 6317 1
+ 6269 6313
+ 6272 6316
= 6320 6302
= 6316 1
+ 4915 6259
+ 4893 1
+ 1 4893
= 6324 6325
spec 15 4915 770
spec 6326 6259 6327
* 4915 6260
+ 5213 6329
* 4893 51
* 4893 4891
+ 6331 6332
= 6333 1
+ 4915 6329
+ 4893 6332
= 6336 6324
= 6332 1
* 1 6257
* 5 6339
* 5 4895
* 17 6341
= 6342 1
* 64 6257
spec 5222 6257 5223
* 59 6257
* 69 4895
* 1 4895
= 6347 6348
= 70 6260
spec 66 5 770
spec 6350 1 6351
refl 6346
law 6353
subst 6349 59 64 6352 6354
= 1 6347
* 148 1
* 112 59
= 6357 6358
all 6359
spec 86 5 770
spec 6360 1 6361
spec 84 6257 6362
subst 6356 6346 6340 6363 6354
subst 6343 6346 6344 6355 6364
subst 6343 6344 6259 6345 6365
* 17 6260
* 5 6367
* 112 4891
* 17 6369
= 6370 70
= 6369 1
* 6260 17
* 4891 1
* 5 238
= 6374 6375
spec 85 17 4760
spec 6376 17 6377
* 70 17
* 148 112
= 6380 5409
= 238 5409
spec 66 17 770
spec 6382 1 6383
refl 6379
law 6385
subst 6381 70 6260 6384 6386
= 1 6380
spec 5152 1 5153
spec 6359 17 6389
subst 6388 6379 6367 6390 6386
subst 6372 6379 6373 6387 6391
subst 6372 6373 6339 6378 6392
refl 6368
law 6394
subst 6371 6367 6339 6393 6395
* 17 238
= 5240 6397
spec 6360 17 6361
spec 6398 6260 6399
subst 6338 6368 6340 6396 6400
subst 6338 6340 6259 6366 6401
refl 6335
law 6403
subst 6337 6329 6259 6402 6404
+ 1 6332
= 6333 6406
spec 53 4915 770
refl 6330
law 6409
subst 6407 5213 4915 6408 6410
subst 6334 6335 6323 6405 6411
* 4893 216
+ 6331 5240
= 6413 6414
* 4918 8
* 4918 5
+ 6417 5146
= 6416 6418
all 6419
spec 74 4915 770
spec 6420 51 6421
spec 6415 6260 6422
subst 6322 6330 6323 6412 6423
subst 6322 6323 6275 6328 6424
refl 6319
law 6426
subst 6321 6313 6275 6425 6427
+ 1 6316
= 6317 6429
= 6315 1
* 51 51
* 51 6260
+ 6432 6433
* 51 4891
+ 6432 6435
= 6436 1
+ 51 6433
+ 51 6435
= 6439 216
spec 56 6260 770
refl 6438
law 6442
subst 6440 6433 6260 6441 6443
+ 1 6435
= 6436 6445
spec 56 51 770
refl 6434
law 6448
subst 6446 6432 51 6447 6449
subst 6437 6438 6269 6444 6450
* 51 216
+ 6432 55
= 6452 6453
spec 5721 51 5722
spec 6454 6260 6455
subst 6431 6434 6269 6451 6456
refl 6314
law 6458
subst 6430 6312 6269 6457 6459
subst 6318 6319 6276 6428 6460
* 6271 1
+ 55 5240
= 6462 6463
spec 4422 4915 4423
spec 6464 6269 6465
subst 6274 6314 6276 6461 6466
subst 6274 6276 6263 6311 6467
* 6268 402
* 6271 6251
= 6470 6462
= 6251 1
+ 6260 51
+ 1 4891
= 6288 6474
spec 15 6260 770
spec 6475 51 6476
s 6260
+ 4891 51
= 1 6479
= 6479 1
+ 6260 0
s 6482
+ 4891 0
s 6484
= 6485 193
add0 6260
law 6487
refl 6483
law 6489
subst 6486 6482 6260 6488 6490
addS 6260 0
law 6492
subst 6481 6483 6478 6491 6493
refl 6473
law 6495
subst 6480 6473 6478 6494 6496
= 6251 193
refl 402
law 6499
subst 6498 70 6260 6384 6500
subst 6472 6478 6473 6497 6501
subst 6472 6473 6269 6477 6502
refl 6469
law 6504
subst 6471 402 6269 6503 6505
* 1 6251
= 6265 6507
= 6264 1
+ 4915 51
spec 6326 51 6327
s 4915
+ 4893 51
= 1 6513
= 6513 1
+ 4915 0
s 6516
+ 4893 0
s 6518
= 6519 193
add0 4915
law 6521
refl 6517
law 6523
subst 6520 6516 4915 6522 6524
addS 4915 0
law 6526
subst 6515 6517 6512 6525 6527
refl 6510
law 6529
subst 6514 6510 6512 6528 6530
= 6264 193
spec 6382 5 6383
refl 407
law 6534
subst 6532 69 4915 6533 6535
subst 6509 6512 6510 6531 6536
subst 6509 6510 6268 6511 6537
refl 408
law 6539
subst 6508 407 6268 6538 6540
subst 6267 6469 6270 6506 6541
subst 6267 6270 6263 6468 6542
subst 6266 408 6263 6543 6540
+ 6262 51
+ 4891 4893
+ 6277 6546
+ 6547 51
= 6548 1
+ 51 6261
+ 6259 6550
+ 6277 216
+ 51 6286
= 6552 6553
* 17 4921
+ 6555 8
+ 6555 1
+ 5 6557
= 6556 6558
all 6559
spec 34 6259 770
spec 6560 51 6561
spec 6554 6261 6562
+ 6261 51
+ 6259 6564
+ 6546 51
+ 6277 6566
= 6567 6286
= 6566 1
+ 6260 6268
+ 4891 216
= 6571 6303
spec 6295 51 6296
spec 6572 4915 6573
+ 6260 6510
+ 4891 6513
= 6576 6288
refl 6575
law 6578
subst 6577 6510 6268 6511 6579
+ 6546 1
+ 4891 6324
= 6581 6582
+ 4916 5
+ 6584 1
= 6585 6291
all 6586
spec 23 6260 770
spec 6587 4915 6588
spec 6583 51 6589
subst 6569 6575 6570 6580 6590
subst 6569 6570 6550 6574 6591
refl 6565
law 6593
subst 6568 6564 6550 6592 6594
+ 6547 1
+ 6277 6581
= 6596 6597
+ 6555 5
+ 6599 1
= 6600 6556
all 6601
spec 23 6259 770
spec 6602 6261 6603
spec 6598 51 6604
subst 6549 6565 6551 6595 6605
subst 6549 6551 6263 6563 6606
s 6262
= 1 6548
+ 6262 0
s 6610
+ 6547 0
s 6612
= 6613 193
add0 6262
law 6615
refl 6611
law 6617
subst 6614 6610 6262 6616 6618
addS 6262 0
law 6620
subst 6549 6611 6608 6619 6621
refl 6545
law 6623
subst 6609 6545 6608 6622 6624
= 6255 193
= 6254 1
* 1 4915
+ 6628 5
+ 1 6629
* 17 6630
* 5 4893
+ 6632 17
+ 5 6633
* 112 6634
= 6635 1
* 17 6629
+ 70 6637
* 112 6633
+ 148 6639
= 6640 1
+ 6260 6637
+ 4891 6639
= 6643 6288
= 6639 1
* 17 6628
+ 6646 69
* 112 6632
+ 6648 348
= 6649 1
+ 6259 69
+ 6277 348
= 6652 6286
refl 6651
law 6654
subst 6653 69 4915 6533 6655
+ 1 348
= 6649 6657
= 6648 1
* 17 4915
* 1 6660
* 5 5609
= 6662 59
= 5609 1
* 4915 17
spec 6398 17 6399
* 69 17
= 5615 5409
refl 6667
law 6669
subst 6668 69 4915 6533 6670
= 1 5615
* 348 1
* 112 70
= 6673 6674
spec 5152 5 5153
spec 6675 17 6676
subst 6672 6667 6660 6677 6670
subst 6664 6667 6665 6671 6678
subst 6664 6665 6258 6666 6679
refl 6661
law 6681
subst 6663 6660 6258 6680 6682
* 6260 4915
spec 6376 4915 6377
* 70 4915
* 148 4893
= 6687 4894
refl 6686
law 6689
subst 6688 70 6260 6384 6690
= 1 6687
spec 6359 4915 6389
subst 6692 6686 6646 6693 6690
subst 6659 6686 6684 6691 6694
subst 6659 6684 6661 6685 6695
subst 6659 6661 6259 6683 6696
refl 6647
law 6698
subst 6658 6646 6259 6697 6699
subst 6650 6651 6275 6656 6700
+ 6632 1
* 112 6702
+ 6648 238
= 6703 6704
spec 5119 6628 5120
spec 6705 5 6706
subst 6645 6647 6275 6701 6707
refl 6642
law 6709
subst 6644 6637 6275 6708 6710
+ 1 6639
= 6640 6712
refl 6638
law 6714
subst 6713 70 6260 6384 6715
subst 6641 6642 6281 6711 6716
spec 5119 1 5120
spec 4267 6629 6718
subst 6636 6638 6281 6717 6719
subst 6636 6281 6262 6298 6720
= 6254 238
= 6253 1
+ 6629 1
+ 6633 5
= 6725 1
+ 6628 13
+ 6632 8
+ 5 6702
= 6728 6729
* 17 4918
+ 6731 8
+ 6731 1
+ 5 6733
= 6732 6734
all 6735
spec 34 6628 770
spec 6736 1 6737
spec 6730 5 6738
+ 6628 8
+ 6632 18
= 6741 6702
refl 6740
law 6743
subst 6742 8 13 4467 6744
+ 6633 1
+ 6632 25
= 6746 6747
+ 6731 5
+ 6749 1
= 6750 6732
all 6751
spec 23 6628 770
spec 6752 5 6753
spec 6748 1 6754
subst 6726 6740 6727 6745 6755
subst 6726 6727 6630 6739 6756
= 6253 13
= 6252 1
* 5 6269
* 17 6272
= 6761 1
+ 5 6628
spec 3581 6628 3582
* 5 6260
+ 4251 6765
* 17 4891
+ 4254 6767
= 6768 1
+ 5 6765
+ 17 6767
= 6771 25
= 6767 1
* 64 17
spec 5222 17 5223
* 59 17
* 69 112
= 6777 5409
refl 6776
law 6779
subst 6778 59 64 6352 6780
= 1 6777
spec 84 17 6362
subst 6782 6776 6765 6783 6780
subst 6773 6776 6774 6781 6784
subst 6773 6774 6628 6775 6785
refl 6770
law 6787
subst 6772 6765 6628 6786 6788
+ 1 6767
= 6768 6790
refl 6766
law 6792
subst 6791 4251 5 4277 6793
subst 6769 6770 6763 6789 6794
spec 4284 6260 4285
subst 6762 6766 6763 6795 6796
subst 6762 6763 6629 6764 6797
= 6252 70
refl 403
law 6800
subst 6799 402 6269 6503 6801
subst 6759 6760 6629 6798 6802
refl 404
law 6804
subst 6758 403 6629 6803 6805
subst 6723 6724 6630 6757 6806
refl 405
law 6808
subst 6722 404 6630 6807 6809
subst 6627 6631 6262 6721 6810
refl 406
law 6812
subst 6626 405 6262 6811 6813
subst 6256 6608 6545 6625 6814
subst 6256 6545 6263 6607 6815
subst 6256 6263 408 6544 6816
gen 6817
gen 6818
gen 6819
mp 412 6250 6820
intro 6821
* 1895 5
* 6200 1
s 6824
= 6823 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
= 58 364
imp 6833 89
all 6834
spec 2232 193 770
spec 220 1 770
mp 220 6836 6837
= 113 127
imp 6839 89
all 6840
imp 6841 89
imp 635 186
imp 2044 6843
spec 5899 17 5900
spec 6844 112 6845
+ 193 5
= 6847 17
spec 421 5 770
+ 6 17
= 6850 1
+ 51 13
+ 168 5
= 1 6853
= 6853 1
+ 51 17
+ 6856 5
= 6857 1
+ 51 18
= 6859 216
refl 5752
law 6861
subst 6860 8 13 4467 6862
+ 6856 1
+ 51 25
= 6864 6865
spec 6307 5 6308
spec 6866 1 6867
subst 6858 5752 6852 6863 6868
= 6853 13
= 168 1
+ 5 51
spec 3581 51 3582
+ 17 51
= 1 6874
= 6874 1
+ 5 0
s 6877
+ 17 0
s 6879
= 6880 193
add0 5
law 6882
refl 6878
law 6884
subst 6881 6877 5 6883 6885
addS 5 0
law 6887
subst 6876 6878 6 6886 6888
refl 6872
law 6890
subst 6875 6872 6 6889 6891
subst 6871 6872 4418 6873 6892
refl 7
law 6894
subst 6870 6 4418 6893 6895
subst 6855 6305 6852 6869 6896
subst 6854 7 6852 6897 6895
+ 216 5
spec 6307 1 6308
spec 6306 5 6900
= 6850 42
= 6 1
+ 1 51
spec 15 1 770
spec 14 51 6905
= 1 6872
= 6872 1
+ 1 0
s 6909
= 6878 193
add0 1
law 6912
refl 6910
law 6914
subst 6911 6909 1 6913 6915
addS 1 0
law 6917
subst 6908 6910 193 6916 6918
refl 6904
law 6920
subst 6907 6904 193 6919 6921
subst 6903 6904 216 6906 6922
refl 6847
law 6924
subst 6902 193 216 6923 6925
subst 6851 6899 6852 6901 6926
subst 6851 6852 7 6898 6927
subst 6851 7 17 770 6928
mp 6848 6849 6929
intro 6930
mp 423 6846 6931
mp 6842 6932 770
mp 808 6838 6933
* 2395 5
s 6171
= 6935 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
* 1895 1
* 1894 1894
* 1894 6945
s 6946
= 6944 6947
imp 6948 89
all 6949
= 216 1894
imp 6951 89
all 6952
imp 6953 89
spec 346 380 770
= 216 568
imp 6956 89
all 6957
imp 6958 89
imp 229 6959
imp 3769 6960
spec 236 168 770
spec 6961 364 6962
mp 3765 6963 3801
mp 2279 6964 770
mp 6954 6955 6965
* 563 690
s 6967
* 6968 5
s 6154
= 6969 6970
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
* 561 17
* 561 2394
* 6978 6979
+ 6980 5
* 2395 6981
= 6982 6936
imp 6983 89
all 6984
imp 6985 89
* 283 5
* 283 1894
* 6987 6988
+ 6989 1
spec 6975 6990 770
* 1895 6990
* 6200 6989
s 6993
= 6992 6994
spec 6984 6989 770
= 6982 1
* 1895 6989
+ 6998 6944
* 2395 6980
+ 7000 6935
= 7001 1
+ 6998 6947
* 2394 2394
* 2394 7004
s 7005
+ 7000 7006
= 7007 1
* 513 6989
s 7009
+ 6998 7010
* 991 6980
s 7012
+ 7000 7013
= 7014 1
+ 1895 513
* 7016 6989
s 7017
+ 2395 991
* 7019 6980
s 7020
* 1 6980
s 7022
= 7021 7023
= 1 6170
= 6170 1
+ 283 168
* 7027 512
s 7028
+ 561 283
* 7030 519
s 7031
= 7032 1
+ 1894 513
s 7034
= 1 7019
+ 2395 1
+ 2394 1
s 7038
= 7037 7039
spec 11 1894 770
spec 7040 513 7041
refl 7016
law 7043
subst 7036 7016 7035 7042 7044
= 7032 193
* 7030 1
+ 571 288
= 7047 7048
+ 563 5
* 7050 1
+ 3020 59
= 7051 7052
all 7053
spec 80 283 770
spec 7054 168 7055
spec 7049 512 7056
refl 7029
law 7058
subst 7046 7028 7034 7057 7059
subst 7033 7035 7016 7045 7060
* 1 519
s 7062
= 6170 7063
+ 283 17
s 7065
= 1 7030
addS 283 17
law 7068
refl 7027
law 7070
subst 7067 7027 7066 7069 7071
= 563 193
+ 561 112
= 1 7074
refl 7065
law 7076
subst 7075 7065 127 770 7077
refl 561
law 7079
subst 7073 127 7065 7078 7080
subst 4430 7066 7027 7072 7081
refl 6200
law 7083
subst 7064 561 7027 7082 7084
subst 7026 7029 7016 7061 7085
subst 7025 6200 7016 7086 7084
refl 7018
law 7088
subst 7024 7016 6200 7087 7089
+ 6998 7009
s 7091
+ 7000 7012
s 7093
= 7094 193
= 1 7020
* 7019 1
* 2395 1
* 991 1
+ 7098 7099
= 7097 7100
+ 6968 5
* 7102 1
* 6968 1
+ 7104 59
= 7103 7105
all 7106
spec 80 1895 770
spec 7107 513 7108
spec 7101 6989 7109
refl 7017
law 7111
subst 7096 7017 7091 7110 7112
refl 7092
law 7114
subst 7095 7091 7017 7113 7115
addS 6998 7009
law 7117
subst 7015 7092 7018 7116 7118
subst 7015 7018 6994 7090 7119
+ 7000 193
= 7007 7121
= 1 7012
= 7012 1
* 168 6987
* 512 6988
* 7125 7126
* 519 6979
* 1 7128
= 7129 7005
* 283 6978
= 1 7131
= 7131 1
* 168 5
* 283 7134
* 283 17
* 561 7136
= 7137 571
refl 7135
law 7139
subst 7138 7134 512 770 7140
+ 6632 4891
+ 4915 7142
+ 5 7143
= 1 7137
= 7137 1
+ 5 4915
* 5060 7147
* 4400 4898
= 7149 1
+ 7147 7142
+ 4898 1
+ 17 6324
= 7152 7153
spec 4157 4915 4158
spec 7154 7142 7155
* 51 7147
* 112 7147
+ 7157 7158
* 51 4898
* 127 4898
+ 7160 7161
= 7162 1
+ 7147 7158
+ 4898 7161
= 7165 7152
= 7161 1
+ 4891 6632
+ 1 4916
= 6292 7169
spec 15 4891 770
spec 7170 6632 7171
* 112 4915
+ 148 7173
* 127 4893
+ 146 7175
= 7176 1
+ 4891 7173
+ 4916 7175
= 7179 6292
= 7175 1
* 5 348
* 17 4886
= 7183 70
refl 7182
law 7185
subst 7184 348 4893 5314 7186
* 4891 17
* 4916 1
* 17 4763
= 7189 7190
spec 6360 112 6361
spec 7191 17 7192
* 148 17
* 146 112
= 7195 5409
refl 7194
law 7197
subst 7196 148 4891 5650 7198
= 1 7195
* 146 1
* 127 70
= 7201 7202
spec 5625 5 5626
spec 7203 17 7204
subst 7200 7194 7173 7205 7198
subst 7181 7194 7188 7199 7206
subst 7181 7188 7182 7193 7207
subst 7181 7182 6632 7187 7208
refl 7178
law 7210
subst 7180 7173 6632 7209 7211
+ 1 7175
= 7176 7213
refl 7174
law 7215
subst 7214 148 4891 5650 7216
subst 7177 7178 7168 7212 7217
* 127 25
+ 146 4763
= 7219 7220
* 364 8
+ 1170 4415
= 7222 7223
all 7224
spec 74 112 770
spec 7225 5 7226
spec 7221 4915 7227
subst 7167 7174 7168 7218 7228
subst 7167 7168 7142 7172 7229
refl 7164
law 7231
subst 7166 7158 7142 7230 7232
+ 1 7161
= 7162 7234
= 7160 1
* 51 4915
+ 4726 7237
+ 3780 5696
= 7239 1
+ 5 7237
+ 17 5696
= 7242 25
spec 56 4915 770
refl 7241
law 7245
subst 7243 7237 4915 7244 7246
+ 1 5696
= 7239 7248
refl 7238
law 7250
subst 7249 4726 5 5710 7251
subst 7240 7241 7147 7247 7252
spec 5717 4915 5723
subst 7236 7238 7147 7253 7254
refl 7159
law 7256
subst 7235 7157 7147 7255 7257
subst 7163 7164 7151 7233 7258
spec 5818 7147 5819
subst 7150 7159 7151 7259 7260
subst 7150 7151 7144 7156 7261
* 5060 7134
* 4400 7136
= 7264 5816
= 7136 1
* 6856 5
* 5060 17
= 7268 1
+ 4726 69
+ 3780 348
= 7271 1
+ 5 69
+ 17 348
= 7274 25
refl 7273
law 7276
subst 7275 69 4915 6533 7277
= 7271 6657
refl 7270
law 7280
subst 7279 4726 5 5710 7281
subst 7272 7273 7147 7278 7282
= 5797 5800
spec 4422 17 4423
spec 7284 5 7285
subst 7269 7270 7147 7283 7286
= 7136 6260
= 283 1
spec 1823 51 1824
= 1 5268
= 5268 1
= 5273 193
add0 17
law 7294
refl 6880
law 7296
subst 7293 6879 17 7295 7297
addS 17 0
law 7299
subst 7292 6880 168 7298 7300
refl 6874
law 7302
subst 7291 6874 168 7301 7303
subst 7289 6874 6856 7290 7304
refl 7134
law 7306
subst 7288 168 6856 7305 7307
subst 7266 7267 7147 7287 7308
refl 7263
law 7310
subst 7265 7134 7147 7309 7311
* 1 7136
= 7137 7313
subst 7314 283 5060 5286 7140
subst 7146 7263 7148 7312 7315
subst 7146 7148 7144 7262 7316
subst 7145 7135 7144 7317 7140
+ 5 4891
* 6856 7319
+ 17 4916
* 5060 7321
= 7322 1
+ 4915 6632
+ 7319 7324
+ 4893 6731
+ 7321 7326
= 7327 1
+ 4891 7324
+ 5 7329
+ 4916 7326
+ 17 7331
= 7332 25
= 7331 1
+ 4915 7168
+ 4916 6731
+ 4893 7336
= 7337 6324
refl 7335
law 7339
subst 7338 7168 7142 7172 7340
+ 4916 6324
+ 4893 6292
= 7342 7343
+ 5031 8
+ 5031 1
+ 5 7346
= 7345 7347
all 7348
spec 34 4891 770
spec 7349 4915 7350
spec 7344 6632 7351
subst 7334 7335 7143 7341 7352
refl 7330
law 7354
subst 7333 7329 7143 7353 7355
+ 7321 1
+ 17 6292
= 7357 7358
spec 4157 4891 4158
spec 7359 7324 7360
subst 7328 7330 7144 7356 7361
* 51 7319
* 17 7319
+ 7363 7364
* 51 7321
* 112 7321
+ 7366 7367
= 7368 1
+ 7319 7364
+ 7321 7367
= 7371 7357
= 7367 1
+ 69 6767
* 112 4916
+ 348 7375
= 7376 1
+ 4915 6767
+ 4893 7375
= 7379 6324
= 7375 1
* 4915 112
spec 6398 112 6399
* 348 127
= 7384 4755
refl 6777
law 7386
subst 7385 69 4915 6533 7387
= 1 7384
spec 6675 112 6676
subst 7389 6777 6767 7390 7387
subst 7381 6777 7382 7388 7391
subst 7381 7382 6632 7383 7392
refl 7378
law 7394
subst 7380 6767 6632 7393 7395
+ 1 7375
= 7376 7397
refl 7374
law 7399
subst 7398 69 4915 6533 7400
subst 7377 7378 7324 7396 7401
* 112 25
+ 348 238
= 7403 7404
spec 5119 5 5120
spec 7405 4891 7406
subst 7373 7374 7324 7402 7407
refl 7370
law 7409
subst 7372 7364 7324 7408 7410
+ 1 7367
= 7368 7412
= 7366 1
+ 4726 6435
* 51 4916
+ 3780 7416
= 7417 1
+ 5 6435
+ 17 7416
= 7420 25
spec 56 4891 770
refl 7419
law 7423
subst 7421 6435 4891 7422 7424
+ 1 7416
= 7417 7426
refl 7415
law 7428
subst 7427 4726 5 5710 7429
subst 7418 7419 7319 7425 7430
spec 5717 4891 5723
subst 7414 7415 7319 7431 7432
refl 7365
law 7434
subst 7413 7363 7319 7433 7435
subst 7369 7370 7325 7411 7436
spec 7284 7319 7285
subst 7323 7365 7325 7437 7438
subst 7323 7325 7144 7362 7439
* 6856 6987
* 5060 6978
= 7442 5797
= 6978 1
* 5060 5
* 4400 17
= 7446 1
+ 4726 148
+ 3780 146
= 7449 1
+ 5 148
+ 17 146
= 7452 25
refl 7451
law 7454
subst 7453 148 4891 5650 7455
+ 1 146
= 7449 7457
refl 7448
law 7459
subst 7458 4726 5 5710 7460
subst 7450 7451 7319 7456 7461
spec 5818 5 5819
subst 7447 7448 7319 7462 7463
= 6978 6260
refl 6987
law 7466
subst 7465 283 5060 5286 7467
subst 7444 7445 7319 7464 7468
refl 7441
law 7470
subst 7443 6987 7319 7469 7471
* 1 6978
= 7131 7473
refl 7125
law 7475
subst 7474 168 6856 7305 7476
subst 7133 7441 7320 7472 7477
subst 7133 7320 7144 7440 7478
subst 7133 7144 7135 7318 7479
subst 7133 7135 1894 7141 7480
subst 7132 7125 1894 7481 7476
* 2394 1
= 7483 7005
= 1 7128
= 7128 1
* 512 283
* 7487 1894
* 519 561
* 7489 2394
* 1 2394
= 7490 7491
* 519 1
= 7493 7062
spec 66 512 770
spec 7494 283 7495
refl 7488
law 7497
subst 7492 7487 1894 7496 7498
= 1 7490
* 7489 1
* 519 571
= 7501 7502
* 690 5
* 7504 1
* 690 59
= 7505 7506
all 7507
spec 86 512 770
spec 7508 283 7509
spec 7503 1894 7510
subst 7500 7488 7126 7511 7498
subst 7486 7488 6945 7499 7512
refl 7126
law 7514
subst 7485 7126 6945 7513 7515
refl 6946
law 7517
subst 7484 6945 7126 7516 7518
subst 7130 1894 7125 7482 7519
* 6978 1
* 991 7521
* 7131 7493
= 7522 7523
* 1074 59
* 690 1
* 568 7526
= 7525 7527
all 7528
* 3016 59
* 1491 70
= 7530 7531
all 7532
all 7533
spec 354 168 770
spec 7534 512 7535
spec 7529 6987 7536
spec 7524 6988 7537
subst 7124 7127 6946 7520 7538
refl 7009
law 7540
subst 7123 7009 6946 7539 7541
refl 7003
law 7543
subst 7122 6946 7009 7542 7544
subst 7008 7011 6994 7120 7545
+ 7000 1
= 7001 7547
refl 6999
law 7549
subst 7548 6944 6947 770 7550
subst 7002 7003 6994 7546 7551
+ 6980 1
* 2395 7553
+ 7000 7098
= 7554 7555
* 6968 8
+ 6969 7104
= 7557 7558
all 7559
spec 74 1895 770
spec 7560 6989 7561
spec 7556 1 7562
subst 6997 6999 6994 7552 7563
mp 6995 6996 7564
intro 7565
mp 6986 6991 7566
intro 7567
mp 6977 770 7568
intro 7569
gen 7570
mp 6950 6966 7571
intro 7572
dne 7573
mp 6943 770 7574
intro 7575
gen 7576
mp 6835 6934 7577
intro 7578
dne 7579
mp 6832 770 7580
intro 7581
gen 7582
mp 378 770 7583
intro 7584
dne 7585
intro 7586
intro 7587
intro 7588
intro 7589
gen 7590
gen 7591
gen 7592
gen 7593
mp 401 6822 7594
intro 7595
* 4886 69
= 7597 1
* 112 83
* 112 69
* 127 7600
= 7601 1
* 112 5221
* 146 148
= 1 7604
spec 7203 70 7204
refl 350
law 7607
subst 7605 350 7603 7606 7608
= 7601 4763
= 7600 1
* 17 148
= 1 7612
= 7612 1
= 7612 70
refl 5221
law 7616
subst 7615 70 6260 6384 7617
subst 7614 6765 6628 6786 7618
subst 7613 5221 6628 7619 7617
* 17 64
= 7173 1
* 1 69
= 7182 59
refl 7623
law 7625
subst 7624 69 4915 6533 7626
* 6260 5
spec 6376 5 6377
* 70 5
= 7194 6260
refl 7630
law 7632
subst 7631 70 6260 6384 7633
= 1 7194
spec 6359 5 6389
subst 7635 7630 7621 7636 7633
subst 7622 7630 7628 7634 7637
subst 7622 7628 7623 7629 7638
subst 7622 7623 6628 7627 7639
= 7600 238
refl 83
law 7642
subst 7641 59 64 6352 7643
subst 7611 7621 6628 7640 7644
subst 7611 6628 5221 7620 7645
refl 7599
law 7647
subst 7610 83 5221 7646 7648
subst 7602 7603 350 7609 7649
spec 5624 59 5627
subst 7598 7599 350 7650 7651
gen 7652
gen 7653
gen 7654
gen 7655
mp 355 7596 7656
intro 7657
spec 337 1 770
mp 229 7659 770
* 168 1
* 17 6257
s 7662
= 7661 7663
imp 7664 89
all 7665
imp 7666 89
s 59
* 6 7668
= 7669 341
spec 7665 7668 770
s 64
* 193 7672
* 1 1
* 1 7674
s 7675
= 7673 7676
subst 1315 5 193 770 1390
s 6
* 6 5
s 7680
* 7679 7681
= 7682 1
+ 7674 7675
+ 7674 7684
+ 7674 7685
+ 1 7686
+ 1 7687
+ 1 7688
+ 51 7689
+ 51 7690
* 193 193
* 193 7692
s 7693
* 6 6
* 6 7695
s 7696
= 1 7697
= 7697 1
+ 7690 51
+ 339 340
+ 339 7701
+ 339 7702
+ 5 7703
+ 5 7704
+ 5 7705
+ 51 7706
+ 7707 51
= 7708 1
+ 7689 51
+ 51 7710
+ 7706 51
+ 51 7712
= 7713 216
= 7712 1
+ 51 7688
+ 1 7716
spec 5753 7688 5755
+ 7688 51
+ 1 7719
+ 7705 51
+ 5 7721
= 7722 8
= 7721 1
+ 51 7687
+ 1 7725
spec 5753 7687 5755
+ 7687 51
+ 1 7728
+ 7704 51
+ 5 7730
= 7731 8
= 7730 1
+ 51 7686
+ 1 7734
spec 5753 7686 5755
+ 7686 51
+ 1 7737
+ 7703 51
+ 5 7739
= 7740 8
= 7739 1
+ 51 7685
+ 7674 7743
+ 339 216
+ 339 1
+ 51 7746
= 7745 7747
+ 6257 8
+ 6257 1
+ 5 7750
= 7749 7751
all 7752
spec 34 7674 770
spec 7753 51 7754
spec 7748 7685 7755
+ 7685 51
+ 7674 7757
+ 7702 51
+ 339 7759
= 7760 7746
= 7759 1
+ 51 7684
+ 7674 7763
spec 7748 7684 7755
+ 7684 51
+ 7674 7766
+ 7701 51
+ 339 7768
= 7769 7746
= 7768 1
+ 51 7675
+ 7674 7772
spec 7748 7675 7755
+ 7675 51
+ 7674 7775
+ 340 51
+ 339 7777
= 7778 7746
+ 340 1
+ 1 340
= 7780 7781
spec 15 7675 770
spec 7782 51 7783
refl 7776
law 7785
subst 7779 7775 7772 7784 7786
+ 7701 1
+ 339 7780
= 7788 7789
+ 6257 5
+ 7791 1
= 7792 7749
all 7793
spec 23 7674 770
spec 7794 7675 7795
spec 7790 51 7796
subst 7771 7776 7773 7787 7797
subst 7771 7773 7763 7774 7798
refl 7767
law 7800
subst 7770 7766 7763 7799 7801
+ 7702 1
+ 339 7788
= 7803 7804
spec 7794 7684 7795
spec 7805 51 7806
subst 7762 7767 7764 7802 7807
subst 7762 7764 7743 7765 7808
refl 7758
law 7810
subst 7761 7757 7743 7809 7811
+ 7703 1
+ 339 7803
= 7813 7814
spec 7794 7685 7795
spec 7815 51 7816
subst 7742 7758 7744 7812 7817
subst 7742 7744 7734 7756 7818
refl 7738
law 7820
subst 7741 7737 7734 7819 7821
+ 7704 1
+ 5 7813
= 7823 7824
spec 22 7686 4200
spec 7825 51 7826
subst 7733 7738 7735 7822 7827
subst 7733 7735 7725 7736 7828
refl 7729
law 7830
subst 7732 7728 7725 7829 7831
+ 7705 1
+ 5 7823
= 7833 7834
spec 22 7687 4200
spec 7835 51 7836
subst 7724 7729 7726 7832 7837
subst 7724 7726 7716 7727 7838
refl 7720
law 7840
subst 7723 7719 7716 7839 7841
+ 7706 1
+ 5 7833
= 7843 7844
spec 22 7688 4200
spec 7845 51 7846
subst 7715 7720 7717 7842 7847
subst 7715 7717 7690 7718 7848
refl 7711
law 7850
subst 7714 7710 7690 7849 7851
+ 7707 1
+ 51 7843
= 7853 7854
spec 6307 7689 6308
spec 7855 51 7856
subst 7709 7711 7691 7852 7857
s 7690
= 1 7708
+ 7690 0
s 7861
+ 7707 0
s 7863
= 7864 193
add0 7690
law 7866
refl 7862
law 7868
subst 7865 7861 7690 7867 7869
addS 7690 0
law 7871
subst 7709 7862 7859 7870 7872
refl 7700
law 7874
subst 7860 7700 7859 7873 7875
= 7697 193
= 7696 1
+ 1 7674
+ 1 7879
+ 51 7880
* 216 7881
+ 5 339
+ 5 7883
+ 51 7884
* 4418 7885
= 7886 1
+ 1 7685
+ 7881 7888
+ 5 7702
+ 7885 7890
= 7891 1
+ 7880 7888
+ 51 7893
+ 7884 7890
+ 51 7895
= 7896 216
= 7895 1
+ 7879 7888
+ 1 7899
+ 7883 7890
+ 5 7901
= 7902 8
= 7901 1
+ 7674 7888
+ 1 7905
+ 339 7890
+ 5 7907
= 7908 8
+ 339 8
+ 5 7746
= 7910 7911
spec 7753 1 7754
spec 7912 7685 7913
refl 7906
law 7915
subst 7909 7905 7687 7914 7916
+ 7883 1
= 7918 7911
spec 22 7674 4200
spec 7919 7888 7920
subst 7904 7906 7688 7917 7921
refl 7900
law 7923
subst 7903 7899 7688 7922 7924
+ 7884 1
+ 5 7918
= 7926 7927
spec 22 7879 4200
spec 7928 7888 7929
subst 7898 7900 7689 7925 7930
refl 7894
law 7932
subst 7897 7893 7689 7931 7933
+ 7885 1
+ 51 7926
= 7935 7936
spec 6307 7880 6308
spec 7937 7888 7938
subst 7892 7894 7690 7934 7939
* 51 7881
* 1 7881
+ 7941 7942
* 51 7885
* 5 7885
+ 7944 7945
= 7946 1
+ 7881 7942
+ 7885 7945
= 7949 7935
= 7945 1
* 1 7880
+ 52 7952
* 5 7884
+ 4251 7954
= 7955 1
+ 1 7952
+ 5 7954
= 7958 8
= 7954 1
* 1 7879
+ 7674 7961
* 5 7883
+ 339 7963
= 7964 7746
* 5 8
+ 339 59
= 7966 7967
spec 73 1 4305
spec 7968 7674 7969
refl 7962
law 7971
subst 7965 7961 7684 7970 7972
spec 7968 7879 7969
subst 7960 7962 7685 7973 7974
refl 7957
law 7976
subst 7959 7952 7685 7975 7977
+ 1 7954
= 7955 7979
refl 7953
law 7981
subst 7980 52 1 4313 7982
subst 7956 7957 7888 7978 7983
spec 4320 7880 4321
subst 7951 7953 7888 7984 7985
refl 7948
law 7987
subst 7950 7942 7888 7986 7988
+ 1 7945
= 7946 7990
= 7944 1
* 51 7880
+ 6432 7993
* 51 7884
+ 6432 7995
= 7996 1
+ 51 7993
+ 51 7995
= 7999 216
= 7995 1
* 51 7879
+ 55 8002
* 51 7883
+ 4726 8004
= 8005 1
+ 1 8002
+ 5 8004
= 8008 8
= 8004 1
* 51 7674
+ 55 8011
* 51 339
+ 4726 8013
= 8014 1
+ 1 8011
+ 5 8013
= 8017 8
spec 56 7674 770
refl 8016
law 8020
subst 8018 8011 7674 8019 8021
+ 1 8013
= 8014 8023
refl 8012
law 8025
subst 8024 55 1 4821 8026
subst 8015 8016 7879 8022 8027
spec 5721 1 5722
spec 5720 7674 8029
subst 8010 8012 7879 8028 8030
refl 8007
law 8032
subst 8009 8002 7879 8031 8033
+ 1 8004
= 8005 8035
refl 8003
law 8037
subst 8036 55 1 4821 8038
subst 8006 8007 7880 8034 8039
spec 5720 7879 8029
subst 8001 8003 7880 8040 8041
refl 7998
law 8043
subst 8000 7993 7880 8042 8044
+ 1 7995
= 7996 8046
refl 7994
law 8048
subst 8047 6432 51 6447 8049
subst 7997 7998 7881 8045 8050
spec 6454 7880 6455
subst 7992 7994 7881 8051 8052
refl 7943
law 8054
subst 7991 7941 7881 8053 8055
subst 7947 7948 7889 7989 8056
spec 4422 1 4423
spec 4421 7881 8058
subst 7887 7943 7889 8057 8059
subst 7887 7889 7690 7940 8060
* 216 7692
* 4418 7695
= 8063 4419
= 7695 1
* 216 216
* 4418 4418
= 8067 1
+ 216 7879
spec 6306 7879 6900
* 1 216
+ 6452 8071
* 51 4418
* 5 4418
+ 8073 8074
= 8075 1
+ 216 8071
+ 4418 8074
= 8078 6305
= 8074 1
+ 52 7674
+ 4251 339
+ 1 339
= 8082 8083
refl 8081
law 8085
subst 8084 52 1 4313 8086
spec 4320 1 4321
subst 8080 8081 7879 8087 8088
refl 8077
law 8090
subst 8079 8071 7879 8089 8091
+ 1 8074
= 8075 8093
= 8073 1
+ 6432 4726
= 8096 1
+ 51 55
+ 51 4726
= 8099 216
refl 8098
law 8101
subst 8100 55 1 4821 8102
+ 1 4726
= 8096 8104
refl 6453
law 8106
subst 8105 6432 51 6447 8107
subst 8097 8098 216 8103 8108
spec 6454 1 6455
subst 8095 6453 216 8109 8110
refl 8072
law 8112
subst 8094 6452 216 8111 8113
subst 8076 8077 8069 8092 8114
spec 4421 216 8058
subst 8068 8072 8069 8115 8116
subst 8068 8069 7881 8070 8117
* 216 193
* 4418 6
= 8120 4419
refl 8119
law 8122
subst 8121 193 216 6923 8123
* 1 6
= 7695 8125
refl 7692
law 8127
subst 8126 193 216 6923 8128
subst 8065 8119 8066 8124 8129
subst 8065 8066 7881 8118 8130
refl 8062
law 8132
subst 8064 7692 7881 8131 8133
* 1 7695
= 7696 8135
refl 7693
law 8137
subst 8136 193 216 6923 8138
subst 7878 8062 7882 8134 8139
subst 7878 7882 7690 8061 8140
refl 7694
law 8142
subst 7877 7693 7690 8141 8143
subst 7699 7859 7700 7876 8144
subst 7699 7700 7691 7858 8145
subst 7698 7694 7691 8146 8143
+ 51 216
+ 51 7879
* 8148 8149
+ 51 4418
+ 51 7883
* 8151 8152
= 8153 1
+ 1 7888
+ 51 8155
+ 8149 8156
+ 5 7890
+ 51 8158
+ 8152 8159
= 8160 1
+ 7879 8156
+ 51 8162
+ 7883 8159
+ 51 8164
= 8165 216
= 8164 1
+ 7674 8156
+ 1 8168
+ 339 8159
+ 5 8170
= 8171 8
= 8170 1
+ 7674 8155
+ 51 8174
+ 339 8158
+ 51 8176
= 8177 216
= 8176 1
spec 7912 7888 7913
subst 8179 7906 7688 7917 8180
refl 8175
law 8182
subst 8178 8174 7688 8181 8183
spec 7748 8155 7755
subst 8173 8175 7716 8184 8185
refl 8169
law 8187
subst 8172 8168 7716 8186 8188
spec 7919 8156 7920
subst 8167 8169 7717 8189 8190
subst 8167 7717 7690 7718 8191
refl 8163
law 8193
subst 8166 8162 7690 8192 8194
+ 8152 1
+ 51 7918
= 8196 8197
spec 6307 7879 6308
spec 8198 8156 8199
subst 8161 8163 7691 8195 8200
* 51 8149
* 216 8149
+ 8202 8203
* 51 8152
* 4418 8152
+ 8205 8206
= 8207 1
+ 8149 8203
+ 8152 8206
= 8210 8196
= 8206 1
+ 1 7684
+ 8149 8213
+ 5 7701
+ 8152 8215
= 8216 1
+ 7879 8213
+ 51 8218
+ 7883 8215
+ 51 8220
= 8221 216
= 8220 1
+ 7674 8213
+ 1 8224
+ 339 8215
+ 5 8226
= 8227 8
spec 7912 7684 7913
refl 8225
law 8230
subst 8228 8224 7888 8229 8231
spec 7919 8213 7920
subst 8223 8225 8155 8232 8233
refl 8219
law 8235
subst 8222 8218 8155 8234 8236
spec 8198 8213 8199
subst 8217 8219 8156 8237 8238
* 1 8149
+ 8202 8240
* 5 8152
+ 8205 8242
= 8243 1
+ 8149 8240
+ 8152 8242
= 8246 8196
= 8242 1
+ 52 7961
+ 4251 7963
= 8250 1
+ 1 7961
+ 5 7963
= 8253 8
refl 8252
law 8255
subst 8254 7961 7684 7970 8256
+ 1 7963
= 8250 8258
refl 8249
law 8260
subst 8259 52 1 4313 8261
subst 8251 8252 8213 8257 8262
spec 4320 7879 4321
subst 8248 8249 8213 8263 8264
refl 8245
law 8266
subst 8247 8240 8213 8265 8267
+ 1 8242
= 8243 8269
= 8205 1
+ 6432 8002
+ 6432 8004
= 8273 1
+ 51 8002
+ 51 8004
= 8276 216
refl 8275
law 8278
subst 8277 8002 7879 8031 8279
= 8273 8035
refl 8272
law 8282
subst 8281 6432 51 6447 8283
subst 8274 8275 8149 8280 8284
spec 6454 7879 6455
subst 8271 8272 8149 8285 8286
refl 8241
law 8288
subst 8270 8202 8149 8287 8289
subst 8244 8245 8214 8268 8290
spec 4421 8149 8058
subst 8212 8241 8214 8291 8292
subst 8212 8214 8156 8239 8293
refl 8209
law 8295
subst 8211 8203 8156 8294 8296
+ 1 8206
= 8207 8298
refl 8204
law 8300
subst 8299 8202 8149 8287 8301
subst 8208 8209 8157 8297 8302
* 8151 1
+ 55 4419
= 8304 8305
spec 4422 216 4423
spec 8306 8149 8307
subst 8154 8204 8157 8303 8308
subst 8154 8157 7691 8201 8309
* 193 1
s 8311
* 8148 8312
* 8151 7681
= 8314 8304
= 7681 1
+ 7879 51
+ 7883 51
= 8318 1
+ 51 7674
+ 1 8320
spec 5753 7674 5755
+ 7674 51
+ 1 8323
+ 339 51
+ 5 8325
= 8326 8
= 7746 8083
spec 15 7674 770
spec 8328 51 8329
refl 8324
law 8331
subst 8327 8323 8320 8330 8332
spec 7919 51 7920
subst 8319 8324 8321 8333 8334
subst 8319 8321 8149 8322 8335
s 7879
= 1 8318
+ 7879 0
s 8339
+ 7883 0
s 8341
= 8342 193
add0 7879
law 8344
refl 8340
law 8346
subst 8343 8339 7879 8345 8347
addS 7879 0
law 8349
subst 8319 8340 8337 8348 8350
refl 8317
law 8352
subst 8338 8317 8337 8351 8353
= 7681 193
= 7680 1
* 216 1
* 4418 5
= 8358 1
+ 55 7674
+ 4726 339
= 8361 8083
refl 8360
law 8363
subst 8362 55 1 4821 8364
spec 4421 1 8058
subst 8359 8360 7879 8365 8366
= 7680 64
refl 8311
law 8369
subst 8368 193 216 6923 8370
subst 8356 8357 7879 8367 8371
refl 8312
law 8373
subst 8355 8311 7879 8372 8374
subst 8316 8337 8317 8354 8375
subst 8316 8317 8149 8336 8376
refl 8313
law 8378
subst 8315 8312 8149 8377 8379
* 1 7681
= 7682 8381
s 193
= 7679 1
+ 216 51
+ 4418 51
= 8386 1
+ 51 6904
+ 51 6872
= 8389 216
refl 8388
law 8391
subst 8390 6904 216 6906 8392
spec 6306 51 6900
subst 8387 8388 8148 8393 8394
s 216
= 1 8386
+ 216 0
s 8398
+ 4418 0
s 8400
= 8401 193
add0 216
law 8403
refl 8399
law 8405
subst 8402 8398 216 8404 8406
addS 216 0
law 8408
subst 8387 8399 8396 8407 8409
refl 8385
law 8411
subst 8397 8385 8396 8410 8412
= 7679 193
refl 8383
law 8415
subst 8414 193 216 6923 8416
subst 8384 8396 8385 8413 8417
subst 8384 8385 8148 8395 8418
* 8383 8312
refl 8420
law 8421
subst 8382 8383 8148 8419 8422
subst 7683 8313 8150 8380 8423
subst 7683 8150 7691 8310 8424
subst 7683 7691 7694 8147 8425
subst 7677 193 5 7678 8426
mp 7670 7671 8427
intro 8428
mp 7667 770 8429
intro 8430
gen 8431
mp 196 7660 8432
intro 8433
dne 8434
intro 8435
gen 8436
mp 347 7658 8437
intro 8438
spec 198 1 770
imp 892 89
imp 229 8441
spec 189 0 770
spec 8442 1 8443
mp 229 8444 770
mp 892 8445 1311
intro 8446
mp 192 8440 8447
intro 8448
gen 8449
mp 338 8439 8450
intro 8451
imp 316 89
all 8453
= 2821 17
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 616 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
* 193 5
spec 300 8465 770
spec 8464 17 8466
imp 624 89
all 8468
imp 8469 89
spec 8468 1 770
imp 2828 624
* 381 1
+ 8473 5
= 8474 512
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 1668 8479
imp 8480 89
imp 8481 2097
all 8482
= 309 519
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 307 8488
imp 8489 89
= 519 318
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 307 8495
imp 8496 89
imp 8490 8497
all 8498
all 8499
spec 329 112 770
spec 8500 17 8501
spec 8483 5 8502
spec 8472 1 8503
mp 316 8504 770
mp 325 8471 8505
intro 8506
mp 8470 770 8507
intro 8508
gen 8509
mp 8454 8467 8510
intro 8511
dne 8512
gen 8513
gen 8514
gen 8515
mp 336 8452 8516
intro 8517
mp 315 770 2955
intro 8519
dne 8520
mp 307 770 8521
mp 313 770 770
intro 8523
intro 8524
mp 315 770 8525
intro 8526
dne 8527
spec 464 1 770
= 364 1
= 1 2968
subst 8531 309 127 770 2979
subst 8530 309 318 2980 8532
mp 319 8529 8533
intro 8534
mp 466 770 8535
intro 8536
gen 8537
mp 312 8528 8538
intro 8539
dne 8540
mp 322 8522 8541
intro 8542
intro 8543
gen 8544
gen 8545
gen 8546
gen 8547
mp 330 8518 8548
intro 8549
= 289 168
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 287 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 299 8560
all 8561
= 7 168
imp 8563 89
all 8564
imp 8565 89
+ 7661 5
= 8567 0
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8566 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
ind 299
+ 58 0
= 8579 0
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 220 8584
imp 8585 89
spec 8575 0 770
mp 220 770 6837
* 193 0
+ 8589 0
= 8590 0
spec 8581 0 770
* 6 0
+ 8593 0
= 8594 1
mul0 193
law 8596
add0 8589
law 8598
subst 8595 8589 0 8597 8599
mp 8591 8592 8600
intro 8601
mp 8583 8588 8602
intro 8603
mp 8586 8587 8604
intro 8605
mp 8577 8578 8606
+ 571 5
= 8608 283
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
imp 5922 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
mp 293 770 770
intro 8619
intro 8620
mp 295 770 8621
intro 8622
dne 8623
+ 3020 5
= 8625 561
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 6012 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
= 6 283
imp 8636 89
+ 809 1
= 8638 561
imp 8639 89
all 8640
imp 8641 89
+ 571 168
= 8643 283
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8642 8648
imp 8649 89
spec 8633 6 770
imp 6871 89
+ 736 1
= 8653 5
imp 8654 89
all 8655
imp 8656 89
imp 8652 8657
imp 2122 8658
spec 210 6 770
spec 8659 283 8660
mp 2065 8661 770
mp 8637 8662 770
mp 8642 770 8663
+ 288 6
= 8665 168
spec 8645 1 770
+ 568 168
= 8668 1
s 289
s 3002
= 8671 193
refl 8670
law 8673
subst 8672 289 17 770 8674
addS 288 5
law 8676
subst 8669 8670 168 8675 8677
mp 8666 8667 8678
intro 8679
mp 8647 8664 8680
intro 8681
mp 8650 8651 8682
intro 8683
mp 8635 770 8684
intro 8685
+ 571 0
= 8687 283
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 3769 8692
imp 8693 89
spec 8633 0 770
spec 220 112 770
mp 3769 770 8696
* 283 193
+ 8698 0
= 8699 168
spec 8689 193 770
+ 3448 0
= 8702 1
+ 288 283
= 3292 1
+ 64 1
+ 64 168
= 8706 8707
= 1 561
= 1 168
refl 6
law 8711
subst 8710 6 283 770 8712
refl 283
law 8714
subst 8709 283 6 8713 8715
+ 58 6
refl 8717
law 8718
subst 8708 6 283 8716 8719
subst 8705 8665 168 8678 8720
mulS 283 1
law 8722
add0 8698
law 8724
subst 8703 8698 8704 8723 8725
subst 8703 8704 168 8721 8726
mp 8700 8701 8727
intro 8728
mp 8691 8697 8729
intro 8730
mp 8694 8695 8731
intro 8732
mp 8635 770 8733
intro 8734
mp 8637 8686 8735
intro 8736
dne 8737
mp 8635 770 8738
intro 8739
gen 8740
mp 292 8624 8741
intro 8742
dne 8743
intro 8744
mp 295 770 3181
intro 8746
dne 8747
mp 287 8745 8748
mp 8618 770 8749
intro 8750
gen 8751
mp 298 770 8752
intro 8753
dne 8754
intro 8755
gen 8756
mp 8562 8607 8757
gen 8758
mp 301 8550 8759
intro 8760
= 8 283
imp 8762 89
all 8763
imp 8764 89
imp 8765 268
imp 229 8766
all 8767
imp 8768 272
imp 8769 89
imp 8770 89
imp 229 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 280 8776
all 8777
= 8 0
imp 8779 89
all 8780
imp 8781 89
imp 8782 268
imp 229 8783
all 8784
imp 8785 200
imp 8786 89
imp 8787 89
imp 229 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
ind 280
= 59 168
imp 8795 89
all 8796
imp 8797 89
imp 8782 8798
imp 229 8799
all 8800
imp 102 89
imp 8801 8802
imp 8803 89
imp 8804 89
imp 220 8805
imp 8806 89
spec 8791 193 770
= 216 0
imp 8809 89
all 8810
imp 8811 89
spec 181 0 770
imp 108 229
imp 225 8814
all 8815
spec 125 51 770
spec 8816 1 8817
spec 8815 0 8818
mp 229 8819 770
mp 8782 8820 770
mp 8812 8813 8821
intro 8822
dne 8823
intro 8824
intro 8825
gen 8826
mp 8801 770 8827
mp 102 8828 2803
intro 8829
mp 8804 8588 8830
intro 8831
mp 8807 8808 8832
intro 8833
mp 8793 8794 8834
= 8 561
imp 8836 89
all 8837
imp 8838 89
imp 8839 268
imp 229 8840
all 8841
imp 635 89
imp 8842 8843
imp 8844 89
imp 8845 89
imp 229 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
* 5 168
= 216 8852
imp 8853 89
all 8854
imp 8855 89
* 17 283
= 59 8857
imp 8858 89
all 8859
imp 8860 89
imp 8765 8861
imp 229 8862
all 8863
= 113 8852
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 8864 8869
imp 8870 89
imp 8871 89
imp 8856 8872
imp 8873 89
spec 8849 8125 770
= 216 168
imp 8876 89
all 8877
imp 8878 89
spec 236 1 770
spec 235 6 8880
mp 229 8881 770
spec 220 5 770
mp 8879 8882 8883
mp 8856 770 8884
imp 8710 89
= 70 112
imp 8887 89
all 8888
imp 8889 89
= 70 148
imp 8891 89
all 8892
imp 8893 89
imp 8890 8894
spec 249 1 770
spec 248 5 8896
spec 8895 168 8897
imp 363 416
imp 229 8899
spec 8900 1 770
mp 229 8901 770
spec 251 17 6135
spec 209 168 3555
mp 8765 8904 770
mp 8886 8905 770
mp 287 8903 8906
mp 264 8902 8907
mp 268 8898 8908
mp 8861 770 8909
intro 8910
= 64 8852
spec 8859 5 770
= 6260 8857
subst 1308 1 168 770 1310
* 1 283
= 288 8916
spec 66 168 770
spec 8917 5 8918
subst 8914 168 1 8915 8919
mp 8912 8913 8920
intro 8921
mp 8861 770 8922
intro 8923
mp 8886 8911 8924
intro 8925
dne 8926
intro 8927
intro 8928
gen 8929
mp 8864 770 8930
= 8 8852
imp 8932 89
all 8933
imp 8934 89
spec 1815 1 1816
spec 3718 8125 8936
mp 121 8937 770
spec 259 1 770
spec 258 6 8939
mp 8879 8940 8883
mp 8935 8938 8941
mp 8868 8931 8942
intro 8943
mp 8871 8885 8944
intro 8945
mp 8874 8875 8946
intro 8947
intro 8948
mp 121 770 770
intro 8950
intro 8951
mp 273 770 8952
intro 8953
dne 8954
mp 121 8949 8955
intro 8956
mp 271 770 770
intro 8958
intro 8959
mp 273 770 8960
intro 8961
dne 8962
mp 271 8957 8963
intro 8964
mp 274 770 770
intro 8966
intro 8967
mp 276 770 8968
intro 8969
dne 8970
mp 274 8965 8971
intro 8972
mp 276 770 2022
intro 8974
dne 8975
mp 229 8973 8976
intro 8977
mp 277 8978 770
mp 8851 770 8979
intro 8980
gen 8981
mp 279 770 8982
intro 8983
dne 8984
intro 8985
gen 8986
mp 8778 8835 8987
gen 8988
mp 282 8761 8989
intro 8990
+ 4254 1
= 8992 69
imp 8993 89
all 8994
imp 8995 89
= 25 4254
imp 8997 89
all 8998
imp 8999 89
= 113 5105
imp 9001 89
all 9002
imp 9003 89
+ 5105 1
= 9005 5
imp 9006 89
all 9007
imp 9008 89
imp 9009 121
imp 9004 9010
spec 3719 4251 3720
spec 9011 59 9012
= 5 4251
spec 3562 4251 3563
= 1 4254
refl 4251
law 9017
subst 9016 4251 5 4277 9018
mp 9014 9015 9019
mp 9000 9013 9020
= 9005 148
imp 9022 89
all 9023
imp 9024 89
imp 229 9025
imp 798 9026
= 147 5116
imp 9028 89
all 9029
imp 9030 89
imp 108 9031
imp 3761 9032
all 9033
= 1352 112
imp 9035 89
all 9036
imp 9037 89
+ 732 1
= 9039 148
imp 9040 89
all 9041
imp 9042 89
imp 108 9043
imp 9038 9044
all 9045
all 9046
spec 157 5 770
spec 9047 5 9048
spec 9034 51 9049
spec 9027 1 9050
mp 2057 9051 2059
mp 229 9052 770
mp 8996 9021 9053
intro 9054
gen 9055
gen 9056
mp 260 8991 9057
intro 9058
+ 6874 1
= 9060 6872
imp 9061 89
all 9062
imp 9063 89
= 4983 18
imp 9065 89
all 9066
imp 9067 89
imp 9068 3716
all 9069
spec 166 5 770
spec 9070 1 9071
spec 164 51 9072
= 169 6872
imp 9074 89
all 9075
imp 9076 89
= 9060 168
imp 9078 89
all 9079
imp 9080 89
+ 5268 1
= 9082 283
imp 9083 89
all 9084
imp 9085 89
= 9082 5
imp 9087 89
all 9088
imp 9089 89
imp 2122 9090
imp 9086 9091
+ 4431 1
= 9093 17
imp 9094 89
all 9095
imp 9096 89
= 9093 5
imp 9098 89
all 9099
imp 9100 89
imp 108 9101
imp 9097 9102
all 9103
spec 125 6872 770
spec 9104 6 9105
spec 9092 6904 9106
= 6872 6
imp 6876 9090
spec 110 6872 770
spec 9109 6 9110
subst 8710 6 4418 6893 8712
subst 6876 4418 6 9112 6873
mp 9108 9111 9113
mp 9081 9107 9114
= 7 6872
imp 9116 89
all 9117
imp 9118 89
= 665 168
imp 9120 89
all 9121
imp 9122 89
imp 186 2122
imp 9123 9124
spec 2135 193 2136
spec 9125 6904 9126
mp 173 9127 770
= 193 6904
imp 6903 186
spec 110 193 770
spec 9130 6904 9131
subst 6907 6904 216 6906 6921
subst 6903 216 6904 9133 6923
mp 9129 9132 9134
mp 9119 9128 9135
mp 9077 9115 9136
mp 9064 9073 9137
intro 9138
gen 9139
gen 9140
mp 253 9059 9141
intro 9142
= 4763 348
imp 9144 89
all 9145
imp 9146 89
* 112 64
= 9148 69
spec 9145 64 770
* 127 4915
= 9151 1
* 238 5
* 5116 17
= 9154 6260
refl 9153
law 9156
subst 9155 238 17 770 9157
= 1 9154
spec 5625 1 5626
spec 5151 5 9160
subst 9159 9153 9148 9161 9157
subst 9152 9153 69 9158 9162
mp 9149 9150 9163
intro 9164
mp 9147 770 9165
intro 9166
gen 9167
mp 241 770 9168
intro 9169
dne 9170
intro 9171
gen 9172
gen 9173
gen 9174
mp 250 9143 9175
intro 9176
+ 6432 1
= 9178 69
imp 9179 89
all 9180
imp 9181 89
= 216 6432
imp 9183 89
all 9184
imp 9185 89
= 9178 5
imp 9187 89
all 9188
imp 9189 89
imp 9190 229
imp 9186 9191
spec 8816 6432 8817
spec 9192 59 9193
= 51 6432
= 51 1
imp 9196 229
spec 110 51 770
spec 9197 6432 9198
= 1 6432
refl 6432
law 9201
subst 9200 6432 51 6447 9202
mp 9195 9199 9203
mp 9186 9194 9204
= 9178 148
imp 9206 89
all 9207
imp 9208 89
imp 229 9209
imp 493 9210
= 3781 5116
imp 9212 89
all 9213
imp 9214 89
imp 108 9215
imp 359 9216
all 9217
spec 3796 5 3797
spec 9218 51 9219
spec 9211 1 9220
mp 225 9221 770
mp 229 9222 770
mp 9182 9205 9223
intro 9224
intro 9225
gen 9226
gen 9227
mp 237 9177 9228
intro 9229
imp 97 220
spec 175 0 770
spec 9231 1 9232
mp 97 9233 5904
gen 9234
mp 221 9230 9235
intro 9236
spec 2135 1 2136
spec 5898 5 9238
spec 2530 1 2531
mp 108 9240 770
mp 187 9241 770
mp 186 9239 9242
mp 204 9243 770
mp 2113 2114 9244
intro 9245
dne 9246
intro 9247
intro 9248
gen 9249
gen 9250
mp 215 9237 9251
intro 9252
mp 192 8440 770
= 562 112
imp 9255 89
all 9256
imp 9257 89
spec 9256 1 770
+ 561 5
= 9260 1
= 1 133
refl 135
law 9263
subst 9262 135 17 770 9264
subst 4068 17 135 9265 4075
= 9260 128
+ 51 1822
+ 112 193
+ 127 6
= 1 9270
= 9270 1
+ 112 216
+ 127 4418
= 9274 1
+ 51 113
+ 51 1609
= 9277 216
spec 4656 1 4657
refl 9276
law 9280
subst 9278 113 1822 9279 9281
+ 127 216
+ 51 128
= 9283 9284
spec 4668 51 4669
spec 9285 1 9286
subst 9275 9276 9268 9282 9287
= 9270 128
refl 9269
law 9290
subst 9289 193 216 6923 9291
subst 9272 9273 9268 9288 9292
subst 9271 9269 9268 9293 9291
+ 5060 1
+ 4400 5
= 9296 1
+ 4400 1
= 9298 9284
spec 6307 112 6308
spec 9299 1 9300
subst 9297 9276 9268 9282 9301
= 9260 13
refl 665
law 9304
subst 9303 283 5060 5286 9305
subst 9261 9295 9268 9302 9306
subst 9261 9268 9269 9294 9307
subst 9267 193 5 7678 9308
subst 9261 135 17 9266 9309
mp 5893 9259 9310
intro 9311
mp 9258 770 9312
intro 9313
gen 9314
mp 196 9254 9315
intro 9316
dne 9317
mp 5896 770 9318
intro 9319
= 112 1
= 112 113
= 1 5272
refl 6879
law 9324
subst 9323 6879 17 7295 9325
subst 9322 0 1 1311 9326
subst 9321 25 5 770 9327
mp 37 770 9328
intro 9329
dne 9330
mp 5896 770 9331
intro 9332
mp 192 9320 9333
intro 9334
dne 9335
mp 5896 770 9336
intro 9337
gen 9338
mp 107 770 9339
intro 9340
dne 9341
intro 9342
intro 9343
gen 9344
gen 9345
mp 211 9253 9346
intro 9347
imp 186 89
= 8 168
imp 9350 89
all 9351
imp 9352 89
imp 9349 9353
all 9354
imp 206 9355
all 9356
imp 97 89
imp 9358 8782
all 9359
ind 206
mp 97 770 5904
intro 9362
dne 9363
intro 9364
gen 9365
mp 9360 9361 9366
= 25 283
imp 9368 89
all 9369
imp 9370 89
spec 175 1 770
spec 174 17 9372
imp 8843 363
spec 9374 1 770
= 562 6
imp 9376 89
all 9377
imp 9378 89
imp 635 9379
spec 175 17 770
spec 9380 1 9381
mp 121 9382 770
subst 2132 193 5 7678 9383
mp 5896 770 9384
intro 9385
mp 272 9375 9386
mp 264 9373 9387
subst 8839 193 5 7678 9388
mp 9371 770 9389
intro 9390
gen 9391
mp 196 9254 9392
intro 9393
dne 9394
mp 9353 770 9395
intro 9396
spec 97 6 770
subst 8765 0 1 1311 9398
mp 9353 770 9399
intro 9400
mp 192 9397 9401
intro 9402
dne 9403
intro 9404
gen 9405
intro 9406
gen 9407
mp 9357 9367 9408
mp 207 9348 9409
intro 9410
= 193 0
imp 9412 89
= 6 193
imp 9414 89
all 9415
imp 9416 89
imp 9413 9417
imp 198 9418
all 9419
= 0 0
imp 9421 89
= 0 193
imp 9423 89
all 9424
imp 9425 89
imp 9422 9426
ind 198
mp 9421 770 985
intro 9429
dne 9430
intro 9431
mp 9427 9428 9432
= 193 193
spec 9415 1 770
refl 193
law 9436
mp 9434 9435 9437
intro 9438
intro 9439
intro 9440
gen 9441
mp 9420 9433 9442
mp 199 9411 9443
intro 9444
mp 186 9239 770
spec 110 1 770
spec 109 5 9447
subst 1315 5 1 770 1390
mp 1308 9448 9449
mp 204 9446 9450
mp 2113 2114 9451
intro 9452
intro 9453
gen 9454
gen 9455
mp 190 9445 9456
intro 9457
nz 1
law 9459
+ 5 193
= 9461 6877
+ 1 6
= 9463 6909
= 6 0
imp 9464 9465
+ 1 168
= 9467 13
= 168 5
imp 9468 9469
all 9470
spec 46 193 770
spec 9471 0 9472
spec 9466 5 9473
+ 17 6
= 9475 1
= 1 6879
refl 6877
law 9478
subst 9477 6877 5 6883 9479
subst 6855 5 6877 9480 770
+ 17 4418
= 9482 1
+ 17 216
= 9484 6865
spec 4509 51 4510
spec 9485 1 9486
subst 9483 5752 6852 6863 9487
= 9475 25
refl 9461
law 9490
subst 9489 193 216 6923 9491
subst 9476 5751 6852 9488 9492
subst 9476 6852 7 6898 9493
subst 9476 7 6877 9481 9494
mp 9462 9474 9495
mp 9412 9460 9496
mp 89 770 9497
intro 9498
gen 9499
mp 179 770 9500
intro 9501
dne 9502
intro 9503
gen 9504
mp 182 9458 9505
intro 9506
spec 9121 1 770
+ 283 5
= 9509 193
= 1 135
refl 25
law 9512
subst 9511 25 5 770 9513
subst 1315 5 25 9514 1390
= 9509 1
+ 51 42
s 25
s 135
= 1 9519
= 9519 1
+ 42 51
+ 5 112
+ 9523 51
= 9524 1
+ 1 6856
spec 5753 17 5755
+ 1 6874
+ 5 5268
= 9529 8
refl 9528
law 9531
subst 9530 6874 6856 7290 9532
+ 9523 1
= 9534 4507
spec 22 17 4200
spec 9535 51 9536
subst 9525 9528 9526 9533 9537
subst 9525 9526 9517 9527 9538
s 42
= 1 9524
+ 42 0
s 9542
+ 9523 0
s 9544
= 9545 193
add0 42
law 9547
refl 9543
law 9549
subst 9546 9542 42 9548 9550
addS 42 0
law 9552
subst 9525 9543 9540 9551 9553
refl 9522
law 9555
subst 9541 9522 9540 9554 9556
= 9519 193
spec 1823 1 1824
refl 9518
law 9560
subst 9558 25 42 9559 9561
subst 9521 9540 9522 9557 9562
subst 9521 9522 9517 9539 9563
subst 9520 9518 9517 9564 9561
+ 5060 5
= 9566 1
+ 51 135
= 9568 216
refl 6865
law 9570
subst 9569 25 42 9559 9571
= 9295 9276
spec 6307 17 6308
spec 9573 1 9574
subst 9567 6865 9517 9572 9575
= 9509 13
refl 169
law 9578
subst 9577 168 6856 7305 9579
subst 9516 6864 9517 9576 9580
subst 9516 9517 9518 9565 9581
subst 9510 25 5 9515 9582
mp 170 9508 9583
intro 9584
mp 9123 770 9585
intro 9586
gen 9587
mp 107 770 9588
intro 9589
dne 9590
intro 9591
gen 9592
gen 9593
mp 176 9507 9594
intro 9595
spec 130 1 770
+ 113 5
= 9598 18
= 4983 113
= 1609 112
imp 9600 9601
= 1461 8
= 1460 5
imp 9603 9604
all 9605
spec 40 113 770
spec 9606 17 9607
spec 9602 5 9608
+ 1609 17
= 9610 1
+ 1 9523
+ 133 5
= 1 9613
= 9613 1
+ 17 127
+ 9616 5
= 9617 1
+ 5 1822
spec 32 112 4525
+ 17 1609
= 9621 25
refl 4507
law 9623
subst 9622 113 1822 9279 9624
+ 9616 1
+ 17 128
= 9626 9627
spec 4157 112 4158
spec 9628 1 9629
subst 9618 4507 9619 9625 9630
subst 9618 9619 9612 9620 9631
= 9613 13
spec 4656 5 4657
refl 159
law 9635
subst 9633 135 9523 9634 9636
subst 9615 9534 9612 9632 9637
subst 9614 159 9612 9638 9636
+ 1822 5
+ 5 127
+ 9641 17
= 9642 1
+ 1 135
+ 5 133
= 9645 8
refl 9644
law 9647
subst 9646 135 9523 9634 9648
+ 9641 1
= 9650 4677
spec 22 112 4200
spec 9651 5 9652
subst 9643 9644 9612 9649 9653
= 9610 42
refl 9598
law 9656
subst 9655 113 1822 9279 9657
subst 9611 9640 9612 9654 9658
subst 9611 9612 159 9639 9659
subst 9611 159 18 770 9660
mp 9599 9609 9661
mp 114 9597 9662
intro 9663
mp 132 770 9664
intro 9665
gen 9666
mp 162 770 9667
intro 9668
dne 9669
intro 9670
gen 9671
gen 9672
gen 9673
mp 167 9596 9674
intro 9675
* 364 112
+ 9677 1
= 9678 146
imp 9679 89
all 9680
imp 9681 89
* 512 127
+ 9683 1
= 9684 9677
imp 9685 89
all 9686
imp 9687 89
+ 4891 4763
+ 9677 9689
= 9690 146
spec 9686 9689 770
+ 4916 64
+ 9683 9693
= 9694 5409
= 1 4037
refl 475
law 9697
subst 9696 475 127 770 9698
subst 2970 127 475 9699 2972
* 4037 5
+ 4916 9701
+ 9683 9702
* 4037 1
= 9703 9704
= 1 1609
refl 113
law 9707
subst 9706 113 17 770 9708
subst 4068 17 113 9709 4075
= 9703 1
+ 4891 5031
+ 4081 9712
+ 64 9713
* 475 113
* 4037 1609
= 1 9716
= 9716 1
+ 5 364
* 9719 1822
+ 17 512
* 9721 9641
= 9722 1
+ 64 4891
+ 4081 5031
+ 9724 9725
+ 4915 4916
* 127 512
+ 4100 9728
+ 9727 9729
= 9730 1
+ 4891 9725
+ 64 9732
+ 4916 9729
+ 4915 9734
= 9735 4934
+ 4916 4127
+ 4100 6292
= 9737 9738
spec 7349 4081 7350
spec 9739 5031 9740
refl 9733
law 9742
subst 9736 9732 9713 9741 9743
+ 9727 1
+ 4915 6292
= 9745 9746
spec 5051 4891 5052
spec 9747 9725 9748
subst 9731 9733 9714 9744 9749
* 5 1822
* 364 1822
+ 9751 9752
* 17 9641
* 512 9641
+ 9754 9755
= 9756 1
+ 9724 9752
+ 9727 9755
= 9759 9745
= 9755 1
+ 4415 9677
+ 4737 9683
= 9763 1
+ 4081 9677
+ 4100 9683
= 9766 4127
spec 4743 112 4744
refl 9765
law 9769
subst 9767 9677 5031 9768 9770
+ 1 9683
= 9763 9772
refl 9762
law 9774
subst 9773 4415 4081 4745 9775
subst 9764 9765 9725 9771 9776
* 512 8
+ 4737 1312
= 9778 9779
* 519 8
* 519 5
+ 9782 7493
= 9781 9783
all 9784
spec 74 364 770
spec 9785 1 9786
spec 9780 112 9787
subst 9761 9762 9725 9777 9788
refl 9758
law 9790
subst 9760 9752 9725 9789 9791
+ 1 9755
= 9756 9793
= 9754 1
+ 59 4891
+ 69 4916
= 9797 7169
refl 9796
law 9799
subst 9798 59 64 6352 9800
spec 4268 1 4269
spec 72 112 9802
subst 9795 9796 9724 9801 9803
refl 9753
law 9805
subst 9794 9751 9724 9804 9806
subst 9757 9758 9726 9792 9807
* 9721 1
+ 70 1312
= 9809 9810
* 135 1
+ 238 59
= 9812 9813
all 9814
spec 80 5 770
spec 9815 364 9816
spec 9811 1822 9817
subst 9723 9753 9726 9808 9818
subst 9723 9726 9714 9750 9819
* 9719 113
* 9721 1609
= 9822 9809
refl 9821
law 9824
subst 9823 113 1822 9279 9825
* 1 1609
= 9716 9827
spec 4362 5 4363
refl 9715
law 9830
subst 9828 475 9719 9829 9831
subst 9718 9821 9720 9826 9832
subst 9718 9720 9714 9820 9833
subst 9717 9715 9714 9834 9831
+ 4081 4891
+ 64 9836
+ 5031 9837
+ 4100 4916
+ 4915 9839
+ 9728 9840
= 9841 1
+ 5031 9836
+ 64 9843
+ 9728 9839
+ 4915 9845
= 9846 4934
= 9845 1
+ 5031 4891
+ 4081 9849
+ 9728 4916
+ 4100 9851
= 9852 4127
+ 9728 1
+ 1 9728
= 9854 9855
spec 15 5031 770
spec 9856 4891 9857
refl 9850
law 9859
subst 9853 9849 9712 9858 9860
+ 9728 4127
+ 4100 9854
= 9862 9863
* 364 519
+ 9865 8
+ 9865 1
+ 5 9867
= 9866 9868
all 9869
spec 34 5031 770
spec 9870 4081 9871
spec 9864 4891 9872
subst 9848 9850 9713 9861 9873
refl 9844
law 9875
subst 9847 9843 9713 9874 9876
+ 9728 4934
+ 4915 9854
= 9878 9879
spec 9870 64 9871
spec 9880 9836 9881
subst 9842 9844 9714 9877 9882
* 475 1
+ 4891 9884
+ 5031 9885
+ 9728 9702
= 9887 9854
= 9702 1
+ 64 4081
+ 4891 9890
+ 4915 4100
+ 4916 9892
= 9893 1
+ 4891 4081
+ 64 9895
+ 4916 4100
+ 4915 9897
= 9898 4934
spec 7170 4081 7171
refl 9896
law 9901
subst 9899 9895 9836 9900 9902
+ 4916 4934
= 9904 9746
spec 7349 64 7350
spec 9905 4081 9906
subst 9894 9896 9837 9903 9907
= 9702 6292
= 9701 1
* 9719 1
* 9721 5
= 9912 1
+ 59 4415
+ 69 4737
= 9915 1
+ 64 4415
+ 4915 4737
= 9918 4934
refl 9917
law 9920
subst 9919 4415 4081 4745 9921
= 9915 4749
refl 9914
law 9924
subst 9923 59 64 6352 9925
subst 9916 9917 9890 9922 9926
spec 9811 1 9817
subst 9913 9914 9890 9927 9928
= 9701 64
refl 9884
law 9931
subst 9930 475 9719 9829 9932
subst 9910 9911 9890 9929 9933
refl 9885
law 9935
subst 9909 9884 9890 9934 9936
subst 9889 9891 9837 9908 9937
refl 9886
law 9939
subst 9888 9885 9837 9938 9940
+ 1 9702
= 9703 9942
+ 9677 9885
refl 9944
law 9945
subst 9943 9677 5031 9768 9946
subst 9711 9886 9838 9941 9947
subst 9711 9838 9714 9883 9948
subst 9711 9714 9715 9835 9949
subst 9705 113 17 9710 9950
subst 9695 475 127 9700 9951
mp 9691 9692 9952
intro 9953
mp 9688 770 9954
intro 9955
gen 9956
mp 116 770 9957
intro 9958
dne 9959
mp 9682 770 9960
intro 9961
gen 9962
mp 131 770 9963
intro 9964
dne 9965
intro 9966
intro 9967
gen 9968
gen 9969
gen 9970
gen 9971
mp 158 9676 9972
intro 9973
+ 364 112
+ 9975 1
= 9976 133
imp 9977 89
all 9978
imp 9979 89
+ 512 127
+ 9981 1
= 9982 9975
imp 9983 89
all 9984
imp 9985 89
+ 9975 8
= 9987 133
spec 9984 8 770
+ 9981 18
= 9990 1822
+ 4037 1
= 9990 9992
= 9990 1
+ 112 364
+ 5 9995
+ 1 9996
+ 475 113
+ 4037 1609
= 1 9999
= 9999 1
+ 9719 1822
+ 9721 9641
= 10003 1
+ 1 9995
+ 5 10005
spec 32 9995 4525
+ 364 1822
+ 5 10008
+ 512 9641
+ 17 10010
= 10011 25
= 10010 1
+ 1 9975
+ 5 9981
= 10015 8
spec 4362 112 4363
refl 10014
law 10018
subst 10016 9975 9995 10017 10019
+ 512 8
+ 5 1368
= 10021 10022
+ 519 8
+ 5 1546
= 10024 10025
all 10026
spec 34 364 770
spec 10027 1 10028
spec 10023 112 10029
subst 10013 10014 10005 10020 10030
refl 10009
law 10032
subst 10012 10008 10005 10031 10033
+ 9721 1
+ 17 1368
= 10035 10036
spec 4157 364 4158
spec 10037 1822 10038
subst 10004 10009 10006 10034 10039
subst 10004 10006 9997 10007 10040
+ 9719 113
+ 9721 1609
= 10043 10035
refl 10042
law 10045
subst 10044 113 1822 9279 10046
+ 1 1609
= 9999 10048
refl 9998
law 10050
subst 10049 475 9719 9829 10051
subst 10001 10042 10002 10047 10052
subst 10001 10002 9997 10041 10053
subst 10000 9998 9997 10054 10051
+ 9995 13
+ 127 512
+ 10057 4209
= 10058 1
+ 1 9719
+ 112 10060
+ 5 9721
+ 127 10062
= 10063 1
+ 112 9719
+ 1 10065
+ 127 9721
+ 5 10067
= 10068 8
+ 127 25
= 10070 9627
spec 4668 5 4669
spec 10071 364 10072
refl 10066
law 10074
subst 10069 10065 9996 10073 10075
spec 4678 9719 4679
subst 10064 10066 9997 10076 10077
+ 364 13
+ 112 10079
+ 512 4209
+ 127 10081
= 10082 128
= 10081 1
+ 1 475
+ 5 4037
= 10086 8
refl 10085
law 10088
subst 10087 475 9719 9829 10089
spec 10023 5 10029
subst 10084 10085 10060 10090 10091
refl 10080
law 10093
subst 10083 10079 10060 10092 10094
+ 10057 1
+ 127 1368
= 10096 10097
+ 475 1
= 10099 4665
all 10100
spec 23 112 770
spec 10101 364 10102
spec 10098 13 10103
subst 10059 10080 10061 10095 10104
subst 10059 10061 9997 10078 10105
+ 9995 8
+ 10057 18
= 10108 10096
refl 10107
law 10110
subst 10109 8 13 4467 10111
+ 1 18
= 9990 10113
refl 9987
law 10115
subst 10114 9975 9995 10017 10116
subst 9994 10107 10056 10112 10117
subst 9994 10056 9997 10106 10118
subst 9994 9997 9998 10055 10119
subst 9993 113 17 9710 10120
subst 9991 475 127 9700 10121
mp 9988 9989 10122
intro 10123
mp 9986 770 10124
intro 10125
gen 10126
mp 116 770 10127
intro 10128
dne 10129
mp 9980 770 10130
intro 10131
gen 10132
mp 131 770 10133
intro 10134
dne 10135
intro 10136
intro 10137
gen 10138
gen 10139
gen 10140
gen 10141
mp 145 9974 10142
intro 10143
= 4676 17
spec 9036 8 770
+ 364 18
= 10147 1
= 10147 13
= 1 1460
subst 10150 1609 112 770 1616
refl 112
law 10152
subst 6090 112 1609 10151 10153
+ 1 9641
+ 1460 5
= 1 10156
= 10156 1
+ 1819 5
= 10159 1
+ 5 3004
spec 32 127 4525
+ 17 475
= 10163 25
spec 4432 1 4433
refl 4677
law 10166
subst 10164 128 3004 10165 10167
+ 1819 1
+ 17 1352
= 10169 10170
spec 4157 127 4158
spec 10171 1 10172
subst 10160 4677 10161 10168 10173
subst 10160 10161 10155 10162 10174
= 10156 13
spec 4432 5 4433
refl 4983
law 10178
subst 10176 1609 9641 10177 10179
subst 10158 9650 10155 10175 10180
subst 10157 4983 10155 10181 10179
+ 127 13
+ 364 4209
= 10184 1
+ 5 1460
= 10186 8
refl 10048
law 10188
subst 10187 1609 9641 10177 10189
all 10023
spec 34 127 770
spec 10191 1 10192
spec 4667 5 10193
subst 10185 10048 10155 10190 10194
= 10147 1352
refl 4676
law 10197
subst 10196 8 13 4467 10198
subst 10148 10183 10155 10195 10199
subst 10148 10155 4983 10182 10200
subst 10149 1609 112 10154 10201
subst 10148 113 17 9710 10202
mp 10145 10146 10203
intro 10204
mp 9038 770 10205
intro 10206
gen 10207
mp 116 770 10208
intro 10209
dne 10210
mp 3716 770 10211
intro 10212
gen 10213
mp 116 770 10214
intro 10215
dne 10216
intro 10217
intro 10218
gen 10219
gen 10220
gen 10221
mp 126 10144 10222
intro 10223
= 6877 1
spec 106 0 770
= 6879 1
subst 10227 5 1 770 6883
mp 10225 10226 10228
intro 10229
intro 10230
gen 10231
gen 10232
mp 111 10224 10233
intro 10234
= 6904 193
spec 100 51 770
= 1 6
subst 10238 193 216 6923 9437
subst 6908 216 193 10239 6906
mp 10236 10237 10240
intro 10241
gen 10242
mp 103 10235 10243
intro 10244
spec 95 1 770
spec 3 1 770
mp 3 10246 10247
intro 10248
gen 10249
mp 98 10245 10250
intro 10251
= 6909 1
spec 90 0 770
mp 10253 10254 6913
intro 10255
gen 10256
mp 93 10252 10257
intro 10258
* 69 193
* 5 193
* 17 10261
= 10260 10262
imp 84 10263
all 10264
* 59 0
* 1 0
* 5 10267
= 10266 10268
ind 84
* 69 0
= 10271 1
* 5 0
* 17 0
= 10274 70
= 1 10273
mul0 1
law 10277
refl 10267
law 10279
subst 10276 10267 0 10278 10280
refl 10273
law 10282
subst 10275 0 10267 10281 10283
= 1 10274
mul0 5
law 10286
subst 10285 10273 0 10287 10283
subst 892 10273 10268 10284 10288
mul0 59
law 10290
subst 10272 0 10268 10289 10291
mp 10269 10270 10292
* 348 6
= 10294 1
+ 82 69
* 348 5
+ 10297 348
= 10298 1
+ 83 69
+ 7600 348
= 10301 1
+ 59 5
* 17 10303
+ 69 17
* 112 10305
= 10306 238
* 17 6
= 1 10308
mulS 5 1
law 10310
refl 10261
law 10312
subst 10309 10261 10303 10311 10313
refl 10304
law 10315
subst 10307 10303 10261 10314 10316
= 1 10306
+ 69 1
* 112 10319
+ 7600 238
= 10320 10321
spec 5119 59 5120
spec 10322 5 10323
subst 10318 10304 10300 10324 10316
subst 10302 10304 10262 10317 10325
= 10298 6657
refl 10296
law 10328
subst 10327 82 83 770 10329
subst 10299 10300 10262 10326 10330
mulS 69 1
law 10332
subst 10295 10296 10262 10331 10333
intro 10334
gen 10335
mp 10265 10293 10336
gen 10337
gen 10338
mp 87 10259 10339
intro 10340
+ 112 17
* 10342 5
= 10343 1
* 1 18
* 5 10342
= 10346 1
+ 6260 64
+ 4891 4915
= 10349 1
+ 70 64
+ 148 4915
+ 148 1
= 10352 10353
spec 66 1 770
spec 65 5 10355
refl 10351
law 10357
subst 10354 64 59 10356 10358
+ 1 4915
= 10349 10360
spec 65 17 10355
refl 10348
law 10363
subst 10361 6260 70 10362 10364
subst 10350 10351 77 10359 10365
* 5 113
+ 4891 59
= 10367 10368
spec 73 17 4305
spec 10369 5 10370
subst 10347 10348 77 10366 10371
* 10342 1
* 1 10342
= 10373 10374
spec 66 18 770
spec 10375 1 10376
subst 10344 10345 77 10372 10377
gen 10378
gen 10379
gen 10380
mp 81 10341 10381
intro 10382
* 17 9461
* 17 193
+ 69 10385
= 10384 10386
imp 72 10387
all 10388
* 5 6909
+ 59 10273
= 10390 10391
ind 72
* 17 6877
= 10394 1
= 69 1
+ 59 0
+ 69 0
= 10398 10319
refl 10397
law 10400
subst 10399 0 10273 10288 10401
= 1 10398
add0 59
law 10404
subst 10403 10397 59 10405 10401
subst 10396 10397 10391 10402 10406
= 10394 70
refl 10390
law 10409
subst 10408 6909 1 6913 10410
subst 10395 59 10391 10407 10411
mp 10392 10393 10412
* 112 9475
= 10414 1
* 17 9
s 18
* 112 10417
= 10418 1
+ 68 17
* 112 18
+ 10421 112
= 10422 1
+ 71 17
+ 348 148
+ 10425 112
= 10426 1
+ 70 17
+ 69 10428
+ 148 112
+ 348 10430
+ 348 1
= 10431 10432
* 112 6
= 1 10434
mulS 17 1
law 10436
refl 10385
law 10438
subst 10435 10385 10428 10437 10439
refl 10429
law 10441
subst 10433 10428 10385 10440 10442
+ 10425 1
+ 348 10353
= 10444 10445
+ 4886 5
+ 10447 1
+ 4886 8
= 10448 10449
all 10450
spec 23 69 770
spec 10451 70 10452
spec 10446 17 10453
subst 10427 10429 10386 10443 10454
= 10422 1822
refl 10420
law 10457
subst 10456 68 71 770 10458
subst 10423 10424 10386 10455 10459
mulS 17 8
law 10461
subst 10419 10420 10386 10460 10462
= 10414 238
addS 5 1
law 10465
refl 10384
law 10467
subst 10464 9461 9 10466 10468
subst 10415 10416 10386 10463 10469
intro 10470
gen 10471
mp 10389 10413 10472
gen 10473
gen 10474
mp 75 10383 10475
intro 10476
= 10261 8465
imp 65 10478
all 10479
= 10267 48
ind 65
= 10273 1
* 0 5
= 1 10484
spec 49 1 770
refl 48
law 10487
subst 10485 48 0 10486 10488
subst 10483 0 48 10489 10278
mp 10481 10482 10490
= 10308 1
= 10305 1
+ 64 5
* 6 17
= 1 10495
spec 62 1 770
spec 61 5 10497
refl 8465
law 10499
subst 10496 8465 10494 10498 10500
= 10305 42
refl 10303
law 10503
subst 10502 59 64 770 10504
subst 10493 10494 8465 10501 10505
subst 10492 10303 8465 10506 10311
intro 10507
gen 10508
mp 10480 10491 10509
gen 10510
mp 67 10477 10511
intro 10512
* 6 193
+ 10261 193
= 10514 10515
imp 61 10516
all 10517
+ 10267 0
= 8589 10519
ind 61
= 8593 1
+ 10273 0
= 1 10523
add0 10267
law 10525
refl 10519
law 10527
subst 10524 10519 10267 10526 10528
subst 892 10267 10519 10529 10281
subst 10522 0 10519 10530 8597
mp 10520 10521 10531
* 168 6
= 10533 1
+ 7134 168
= 10535 1
+ 60 6
+ 69 5
+ 10538 168
= 10539 1
+ 60 5
s 10541
+ 10538 17
s 10543
= 10544 1
+ 10303 1
s 10546
+ 10305 5
s 10548
= 10549 1
+ 10303 193
+ 10305 6
= 10552 9463
refl 10551
law 10554
subst 10553 10303 10261 10314 10555
= 1 10552
addS 10303 1
law 10558
subst 10557 10551 10547 10559 10555
subst 10550 10551 10515 10556 10560
= 10544 193
+ 10538 1
+ 10319 5
= 10563 10564
+ 445 1
+ 10432 5
= 10566 10567
all 10568
spec 29 59 770
spec 10569 1 10570
spec 10565 5 10571
refl 10542
law 10573
subst 10562 10541 10546 10572 10574
subst 10545 10547 10515 10561 10575
addS 60 5
law 10577
subst 10540 10542 10515 10576 10578
= 10535 9467
subst 10580 58 60 770 8719
subst 10536 10537 10515 10579 10581
mulS 6 1
law 10583
subst 10534 8717 10515 10582 10584
intro 10585
gen 10586
mp 10518 10532 10587
gen 10588
mp 63 10513 10589
intro 10590
* 51 193
= 10592 193
imp 56 10593
all 10594
* 51 0
= 10596 0
ind 56
mul0 51
law 10599
mp 10597 10598 10600
* 51 6
= 10602 1
+ 55 51
+ 4726 51
= 10605 1
+ 55 0
s 10607
+ 4726 0
s 10609
= 10610 1
s 55
s 4726
= 10613 193
refl 10612
law 10615
subst 10614 55 1 770 10616
= 10610 193
add0 55
law 10619
refl 10608
law 10621
subst 10618 10607 55 10620 10622
subst 10611 10612 193 10617 10623
addS 55 0
law 10625
subst 10606 10608 193 10624 10626
mulS 51 1
law 10628
subst 10603 10604 193 10627 10629
intro 10630
gen 10631
mp 10595 10601 10632
mp 57 10591 10633
intro 10634
= 4251 1
+ 10267 1
+ 10273 5
= 10638 1
= 10638 13
refl 10637
law 10641
subst 10640 10267 0 10278 10642
subst 10639 2 1 10247 10643
mulS 1 0
law 10645
subst 10636 10637 1 10644 10646
gen 10647
mp 54 10635 10648
intro 10649
* 0 193
= 10651 0
imp 49 10652
all 10653
* 0 0
= 10655 0
ind 49
mul0 0
law 10658
mp 10656 10657 10659
* 0 6
= 10661 1
+ 48 0
+ 10484 0
= 10664 1
add0 48
law 10666
subst 10665 48 0 770 10667
mulS 0 1
law 10669
subst 10662 10663 0 10668 10670
intro 10671
gen 10672
mp 10654 10660 10673
mp 50 10650 10674
intro 10675
= 113 25
imp 10677 3001
= 128 8
= 127 5
imp 10679 10680
all 10681
spec 40 17 770
spec 10682 5 10683
spec 10678 1 10684
= 135 1
= 9523 1
spec 14 5 6905
subst 10687 13 8 10688 770
subst 10686 42 8 10689 9559
mp 36 10685 10690
intro 10691
gen 10692
gen 10693
gen 10694
mp 47 10676 10695
intro 10696
+ 17 193
= 10698 9461
imp 10699 37
imp 38 10700
all 10701
= 6877 6909
imp 10703 104
ind 38
subst 10227 6909 1 6913 770
subst 2527 6877 1 10706 9480
intro 10707
mp 10704 10705 10708
= 9518 9
inj 25 8
law 10711
+ 112 6
= 10713 1
subst 10714 9461 9 10466 770
= 1 10713
addS 17 1
law 10717
refl 10698
law 10719
subst 10716 10698 9518 10718 10720
subst 9521 10698 9 10715 10721
mp 10710 10712 10722
mp 36 770 10723
intro 10724
intro 10725
gen 10726
mp 10702 10709 10727
gen 10728
gen 10729
mp 41 10697 10730
intro 10731
+ 112 18
= 10733 1
+ 10342 5
= 10735 1
+ 4209 1
+ 17 112
+ 10738 1
= 10739 4961
spec 4157 17 4158
spec 10740 1 10741
= 10735 13
spec 1823 5 1824
refl 19
law 10745
subst 10743 18 4209 10744 10746
subst 10736 10737 31 10742 10747
= 1 10735
+ 10342 1
= 10750 4960
spec 4985 5 4986
spec 10751 1 10752
subst 10749 19 20 10753 10746
subst 10734 19 31 10748 10754
gen 10755
gen 10756
gen 10757
mp 35 10732 10758
intro 10759
+ 17 13
+ 135 17
= 1 10762
spec 4985 1 4986
spec 4156 5 10764
refl 26
law 10766
subst 10763 26 10761 10765 10767
= 10733 113
refl 20
law 10770
subst 10769 8 13 4467 10771
subst 10734 10761 26 10768 10772
subst 10736 20 26 10773 10753
gen 10774
gen 10775
gen 10776
mp 30 10760 10777
intro 10778
+ 18 193
+ 17 9461
= 10780 10781
imp 21 10782
all 10783
+ 8 0
+ 5 6909
= 10785 10786
ind 21
+ 18 0
= 10789 1
= 18 25
= 1 6877
refl 6909
law 10793
subst 10792 6909 1 6913 10794
refl 8
law 10796
subst 10791 1 6909 10795 10797
add0 8
law 10799
subst 10790 8 10786 10798 10800
mp 10787 10788 10801
+ 10342 6
= 10803 1
s 19
s 10735
= 10806 1
s 20
s 10733
= 10809 1
+ 17 9
+ 112 10417
= 10812 113
= 1 9475
subst 10814 9461 9 10466 9491
refl 10811
law 10816
subst 10813 9 9461 10815 10817
= 1 10812
addS 17 8
law 10820
subst 10819 10811 10808 10821 10817
subst 10810 10811 10781 10818 10822
= 10806 193
refl 10805
law 10825
subst 10824 19 20 770 10826
subst 10807 10808 10781 10823 10827
addS 18 1
law 10829
subst 10804 10805 10781 10828 10830
intro 10831
gen 10832
mp 10784 10802 10833
gen 10834
gen 10835
mp 24 10779 10836
intro 10837
= 9461 6847
imp 14 10839
all 10840
= 6909 2
ind 14
+ 0 5
= 1 10844
refl 2
law 10846
subst 10845 2 1 10247 10847
subst 10225 1 2 10848 6913
mp 10842 10843 10849
= 10417 1
s 13
= 1 6850
spec 11 1 770
spec 10 5 10854
subst 10853 6847 10852 10855 6925
= 10417 193
refl 9
law 10858
subst 10857 8 13 770 10859
subst 10851 10852 6847 10856 10860
subst 9476 9 6847 10861 10466
intro 10862
gen 10863
mp 10841 10850 10864
gen 10865
mp 16 10838 10866
intro 10867
+ 6 193
s 9461
= 10869 10870
imp 10 10871
all 10872
+ 193 0
= 10874 6910
ind 10
+ 6 0
= 10877 1
subst 9414 1 6909 10795 9437
add0 193
law 10880
subst 10878 193 6910 10879 10881
mp 10875 10876 10882
+ 168 6
= 10884 1
s 7
s 6853
= 10887 1
s 9
s 10417
= 10890 193
refl 10889
law 10892
subst 10891 9 9461 10815 10893
= 10887 193
refl 10886
law 10896
subst 10895 7 9 770 10897
subst 10888 10889 10870 10894 10898
addS 6 1
law 10900
subst 10885 10886 10870 10899 10901
intro 10902
gen 10903
mp 10873 10883 10904
gen 10905
mp 12 10868 10906
intro 10907
+ 0 193
= 10909 193
imp 3 10910
all 10911
= 1395 0
ind 3
mp 10913 10914 1397
+ 0 6
= 10916 1
s 2
s 10844
= 10919 193
refl 10918
law 10921
subst 10920 2 1 770 10922
addS 0 1
law 10924
subst 10917 10918 193 10923 10925
intro 10926
gen 10927
mp 10912 10915 10928
mp 4 10908 10929"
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
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((n7 = 0) → (((((∀ n8 : Nat, ((((Nat.succ (n7 + (n3 * n6))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n7 + (n3 * n6)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (n4 = 0))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, ((n7 = 0) ∧ ((∃ n8 : Nat, (((Nat.succ (n7 + (n3 * n6))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n7 + (n3 * n6)))))))))))) → (n4 = 0)))))))))) :=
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
