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
* 33 6
* 40 14
+ 206 207
s 208
+ 209 2
* 189 175
s 211
= 210 212
imp 213 10
all 214
imp 215 10
* 2 212
+ 217 208
= 152 218
imp 219 10
all 220
imp 221 10
imp 222 10
imp 216 223
imp 224 10
imp 225 10
imp 205 226
imp 227 10
imp 228 10
all 229
imp 230 10
imp 184 231
imp 168 232
imp 151 233
all 234
all 235
all 236
* 14 6
= 2 238
imp 237 239
imp 147 240
imp 132 241
imp 115 242
imp 100 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
all 251
all 252
imp 253 10
imp 81 254
imp 255 10"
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
* 519 5
* 690 17
+ 836 837
s 838
+ 839 1
* 819 805
s 841
= 840 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 838
= 782 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 835 856
imp 857 89
imp 858 89
all 859
imp 860 89
imp 814 861
imp 798 862
imp 781 863
all 864
all 865
all 866
= 1 69
imp 867 868
imp 777 869
imp 762 870
imp 747 871
imp 732 872
all 873
all 874
all 875
all 876
all 877
all 878
all 879
all 880
all 881
hyp
mp 716 883 883
mp 882 884 883
intro 885
intro 886
= 8 512
imp 888 89
all 889
imp 890 89
* 364 5
= 1 892
imp 814 893
imp 798 894
all 895
all 896
imp 891 897
all 898
s 512
* 900 723
s 901
= 665 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 112
= 805 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
* 900 519
s 916
= 7 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 5
= 690 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
= 1 348
imp 930 931
imp 915 932
s 519
* 934 805
s 935
= 169 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 17
= 782 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
* 934 690
s 950
= 7 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 5
= 723 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
* 127 5
= 1 965
imp 964 966
imp 949 967
all 968
+ 364 1
= 970 364
imp 971 89
all 972
imp 973 89
spec 898 127 883
spec 92 127 883
mp 974 975 976
spec 969 5 977
spec 933 1 978
mp 762 979 883
mp 777 980 883
intro 981
= 7 512
imp 983 89
all 984
imp 985 89
s 283
* 987 782
s 988
= 169 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 17
= 789 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
* 987 723
s 1003
= 7 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 5
= 805 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 893
imp 1002 1018
all 1019
all 1020
imp 986 1021
imp 898 1022
all 1023
= 2 364
imp 1025 89
all 1026
imp 1027 89
* 51 805
s 1029
= 169 1030
imp 1031 89
all 1032
imp 1033 89
* 1 1030
+ 1035 17
= 782 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1034 1041
imp 1042 89
= 7 718
imp 1044 89
all 1045
imp 1046 89
+ 724 5
= 723 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1047 1053
imp 1054 89
imp 1055 966
imp 1043 1056
all 1057
all 1058
imp 1028 1059
ind 898
* 364 17
= 1 1062
* 51 723
s 1064
= 216 1065
imp 1066 89
all 1067
imp 1068 89
* 1 1065
+ 1070 0
= 805 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1069 1076
imp 1077 89
= 7 1065
imp 1079 89
all 1080
imp 1081 89
+ 1070 5
= 805 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1082 1088
imp 1089 89
= 0 1
imp 1090 1091
imp 1078 1092
= 7 1030
imp 1094 89
all 1095
imp 1096 89
+ 1035 5
= 782 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1097 1103
imp 1104 89
imp 1105 104
imp 1043 1106
all 1107
= 7 784
imp 1109 89
all 1110
imp 1111 89
+ 790 5
= 789 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
imp 1112 1118
imp 1119 89
imp 1120 104
imp 798 1121
all 1122
all 1123
= 826 462
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 460 1129
imp 1130 89
= 826 617
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 616 1136
imp 1137 89
imp 1138 104
imp 1131 1139
all 1140
all 1141
all 1142
spec 630 690 883
spec 1143 519 1144
spec 1124 0 1145
spec 1108 0 1146
spec 1093 1 1147
mp 732 1148 883
mp 1055 1149 883
* 364 1
= 0 1151
= 216 1030
imp 1153 89
all 1154
imp 1155 89
+ 1035 0
= 782 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1156 1162
imp 1163 89
* 51 782
s 1165
= 216 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 0
= 789 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
= 7 1166
imp 1180 89
all 1181
imp 1182 89
+ 1171 5
= 789 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1183 1189
imp 1190 89
imp 1191 1091
imp 1179 1192
* 51 789
s 1194
= 169 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 17
= 826 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
= 7 1195
imp 1209 89
all 1210
imp 1211 89
+ 1200 5
= 826 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1212 1218
imp 1219 89
imp 1220 104
imp 1208 1221
all 1222
* 283 826
s 1224
= 169 1225
imp 1226 89
all 1227
imp 1228 89
v n14
* 1 1225
+ 1231 17
= 1230 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1229 1237
imp 1238 89
= 7 1225
imp 1240 89
all 1241
imp 1242 89
+ 1231 5
= 1230 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1243 1249
imp 1250 89
imp 1251 104
imp 1239 1252
all 1253
all 1254
v n15
= 1256 462
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 460 1261
imp 1262 89
= 1256 617
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 616 1268
imp 1269 89
imp 1270 104
imp 1263 1271
all 1272
all 1273
all 1274
spec 630 805 883
spec 1275 723 1276
spec 1255 0 1277
spec 1223 0 1278
spec 1193 5 1279
mp 1164 1280 883
mp 1043 1281 883
* 364 0
= 1 1283
* 127 0
mul0 127
law 1286
refl 1285
law 1288
subst 1284 1285 0 1287 1289
subst 1152 0 5 1282 1290
subst 1063 0 1 1150 1291
intro 1292
intro 1293
gen 1294
gen 1295
intro 1296
mp 1060 1061 1297
* 561 789
s 1299
= 7 1300
imp 1301 89
all 1302
imp 1303 89
* 1 1300
+ 1305 5
= 826 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1304 1311
imp 1312 89
imp 1313 89
all 1314
* 168 826
s 1316
= 7 1317
imp 1318 89
all 1319
imp 1320 89
* 1 1317
+ 1322 5
= 1230 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
imp 1321 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
= 1256 318
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 307 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
all 1343
spec 335 782 883
spec 1344 805 1345
spec 1333 17 1346
* 512 17
= 5 1348
* 563 782
s 1350
= 7 1351
imp 1352 89
all 1353
imp 1354 89
* 1 1351
+ 1356 5
= 789 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
imp 1364 89
all 1365
* 168 789
s 1367
= 7 1368
imp 1369 89
all 1370
imp 1371 89
* 1 1368
+ 1373 5
= 826 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1372 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
= 1230 318
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 307 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
all 1394
spec 335 805 883
spec 1395 723 1396
spec 1384 112 1397
* 519 112
= 17 1399
* 805 112
+ 5 1401
s 1402
+ 1403 1
s 900
* 1405 1230
s 1406
= 1404 1407
imp 1408 89
all 1409
imp 1410 89
* 1 1407
+ 1412 1402
= 1256 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1411 1418
imp 1419 89
* 723 5
* 805 17
+ 1421 1422
s 1423
+ 1424 1
* 1405 789
s 1426
= 1425 1427
imp 1428 89
all 1429
imp 1430 89
* 1 1427
+ 1432 1423
= 826 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1431 1438
imp 1439 89
imp 1440 89
imp 1420 1441
imp 1442 89
imp 1443 89
all 1444
* 563 826
s 1446
= 169 1447
imp 1448 89
all 1449
imp 1450 89
* 1 1447
+ 1452 17
= 1230 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 1451 1458
imp 1459 89
+ 563 1
= 1461 805
imp 1462 89
all 1463
imp 1464 89
+ 900 1
= 1466 782
imp 1467 89
all 1468
imp 1469 89
* 900 1230
s 1471
= 665 1472
imp 1473 89
all 1474
imp 1475 89
* 1 1472
+ 1477 112
= 1256 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1476 1483
imp 1484 89
* 900 789
s 1486
= 7 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 5
= 826 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
* 782 127
+ 5 1501
s 1502
+ 1503 1
s 934
* 1505 1256
s 1506
= 1504 1507
imp 1508 89
all 1509
imp 1510 89
v n16
* 1 1507
+ 1513 1502
= 1512 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1511 1519
imp 1520 89
* 805 5
* 782 17
+ 1522 1523
s 1524
+ 1525 1
* 1505 826
s 1527
= 1526 1528
imp 1529 89
all 1530
imp 1531 89
* 1 1528
+ 1533 1524
= 1230 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
imp 1541 89
imp 1521 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1500 1547
imp 1485 1548
imp 1470 1549
+ 934 1
= 1551 789
imp 1552 89
all 1553
imp 1554 89
* 934 1256
s 1556
= 169 1557
imp 1558 89
all 1559
imp 1560 89
* 1 1557
+ 1562 17
= 1512 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1561 1568
imp 1569 89
* 934 826
s 1571
= 7 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 5
= 1230 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
* 789 112
+ 5 1586
s 1587
+ 1588 1
s 690
s 1590
* 1591 1512
s 1592
= 1589 1593
imp 1594 89
all 1595
imp 1596 89
v n17
* 1 1593
+ 1599 1587
= 1598 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1597 1605
imp 1606 89
* 782 5
* 789 17
+ 1608 1609
s 1610
+ 1611 1
* 1591 1230
s 1613
= 1612 1614
imp 1615 89
all 1616
imp 1617 89
* 1 1614
+ 1619 1610
= 1256 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
imp 1618 1625
imp 1626 89
imp 1627 89
imp 1607 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1585 1633
imp 1570 1634
imp 1555 1635
all 1636
= 665 826
imp 1638 89
all 1639
imp 1640 89
* 283 1512
s 1642
= 169 1643
imp 1644 89
all 1645
imp 1646 89
* 1 1643
+ 1648 17
= 1598 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1647 1654
imp 1655 89
* 283 1230
s 1657
= 7 1658
imp 1659 89
all 1660
imp 1661 89
* 1 1658
+ 1663 5
= 1256 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1662 1669
imp 1670 89
* 826 112
+ 5 1672
s 1673
+ 1674 1
* 819 1598
s 1676
= 1675 1677
imp 1678 89
all 1679
imp 1680 89
v n18
* 1 1677
+ 1683 1673
= 1682 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1681 1689
imp 1690 89
* 789 5
* 826 17
+ 1692 1693
s 1694
+ 1695 1
* 819 1256
s 1697
= 1696 1698
imp 1699 89
all 1700
imp 1701 89
* 1 1698
+ 1703 1694
= 1512 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1702 1709
imp 1710 89
imp 1711 89
imp 1691 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1671 1717
imp 1656 1718
imp 1641 1719
all 1720
all 1721
spec 1722 127 883
spec 1637 5 1723
spec 1550 1 1724
mp 1465 1725 883
mp 1460 1726 883
mp 1364 1727 883
* 690 127
= 112 1729
* 723 364
= 1 1731
* 690 1
+ 1733 1421
= 562 1427
imp 1735 89
all 1736
imp 1737 89
+ 1432 127
= 826 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1738 1744
imp 1745 89
* 782 112
+ 1422 1747
s 1748
+ 1749 1
= 1750 1528
imp 1751 89
all 1752
imp 1753 89
+ 1533 1748
= 1230 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1754 1760
imp 1761 89
= 7 1528
imp 1763 89
all 1764
imp 1765 89
+ 1533 5
= 1230 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1766 1772
imp 1773 89
= 1423 1
imp 1774 1775
imp 1762 1776
= 169 1614
imp 1778 89
all 1779
imp 1780 89
+ 1619 17
= 1256 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
= 7 1614
imp 1790 89
all 1791
imp 1792 89
+ 1619 5
= 1256 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1793 1799
imp 1800 89
imp 1801 104
imp 1789 1802
all 1803
* 283 1256
s 1805
= 169 1806
imp 1807 89
all 1808
imp 1809 89
* 1 1806
+ 1811 17
= 1512 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1810 1817
imp 1818 89
= 7 1806
imp 1820 89
all 1821
imp 1822 89
+ 1811 5
= 1512 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1823 1829
imp 1830 89
imp 1831 104
imp 1819 1832
all 1833
all 1834
= 1598 462
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 460 1840
imp 1841 89
= 1598 617
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 616 1847
imp 1848 89
imp 1849 104
imp 1842 1850
all 1851
all 1852
all 1853
spec 630 789 883
spec 1854 782 1855
spec 1835 563 1856
spec 1804 1734 1857
spec 1777 112 1858
mp 1440 1859 883
mp 1746 1860 883
* 723 1
= 1423 1862
* 723 17
+ 1 1864
= 1461 1407
imp 1866 89
all 1867
imp 1868 89
+ 1412 364
= 1256 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1869 1875
imp 1876 89
+ 17 1501
s 1878
+ 1879 1
= 1880 1507
imp 1881 89
all 1882
imp 1883 89
+ 1513 1878
= 1512 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
= 7 1507
imp 1893 89
all 1894
imp 1895 89
+ 1513 5
= 1512 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1896 1902
imp 1903 89
= 1402 1
imp 1904 1905
imp 1892 1906
= 169 1593
imp 1908 89
all 1909
imp 1910 89
+ 1599 17
= 1598 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1911 1917
imp 1918 89
= 7 1593
imp 1920 89
all 1921
imp 1922 89
+ 1599 5
= 1598 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1923 1929
imp 1930 89
imp 1931 104
imp 1919 1932
all 1933
* 283 1598
s 1935
= 169 1936
imp 1937 89
all 1938
imp 1939 89
* 1 1936
+ 1941 17
= 1682 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1940 1947
imp 1948 89
= 7 1936
imp 1950 89
all 1951
imp 1952 89
+ 1941 5
= 1682 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1953 1959
imp 1960 89
imp 1961 104
imp 1949 1962
all 1963
all 1964
v n19
= 1966 462
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 460 1971
imp 1972 89
= 1966 617
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 616 1978
imp 1979 89
imp 1980 104
imp 1973 1981
all 1982
all 1983
all 1984
spec 630 1230 883
spec 1985 826 1986
spec 1965 563 1987
spec 1934 1865 1988
spec 1907 127 1989
mp 1420 1990 883
mp 1877 1991 883
* 805 1
+ 1421 1993
* 723 1402
= 1994 1995
= 1 17
= 169 1487
imp 1998 89
all 1999
imp 2000 89
+ 1492 17
= 826 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
= 562 1557
imp 2010 89
all 2011
imp 2012 89
+ 1562 127
= 1512 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
* 723 112
= 1 2022
imp 1585 2023
imp 2021 2024
* 1590 1512
s 2026
= 169 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 17
= 1598 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
* 1590 1230
s 2041
= 7 2042
imp 2043 89
all 2044
imp 2045 89
* 1 2042
+ 2047 5
= 1256 2048
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 2046 2053
imp 2054 89
= 1 1522
imp 2055 2056
imp 2040 2057
all 2058
+ 512 1
= 2060 782
imp 2061 89
all 2062
imp 2063 89
= 2060 900
imp 2065 89
all 2066
imp 2067 89
+ 519 1
= 2069 934
imp 2070 89
all 2071
imp 2072 89
= 1551 5
imp 2074 89
all 2075
imp 2076 89
= 2069 5
imp 2078 89
all 2079
imp 2080 89
imp 2077 2081
imp 2073 2082
+ 690 1
= 2084 17
imp 2085 89
all 2086
imp 2087 89
= 2084 5
imp 2089 89
all 2090
imp 2091 89
imp 108 2092
imp 2088 2093
all 2094
spec 125 364 883
spec 2095 563 2096
spec 2083 805 2097
spec 102 364 883
mp 2068 2098 2099
mp 1470 2100 883
mp 2064 883 2101
spec 2059 17 2102
spec 2025 5 2103
mp 1485 2104 883
mp 2009 2105 883
refl 5
law 2107
subst 1997 5 837 2106 2108
* 805 2022
+ 1421 2110
= 2111 1
* 1 690
* 690 723
* 17 2114
+ 2113 2115
* 690 1865
= 1 1995
= 1995 1
* 17 723
+ 1 2120
* 690 2121
* 112 805
+ 5 2123
* 723 2124
= 2125 1
* 690 2120
+ 1733 2127
* 723 2123
+ 1421 2129
= 2130 1
+ 2113 2127
* 5 723
+ 2133 2129
+ 2133 1
= 2134 2135
= 2129 1
* 17 690
* 2138 723
* 112 723
* 2140 1
* 112 1862
= 2141 2142
* 965 1
* 127 59
= 2144 2145
all 2146
spec 86 17 883
spec 2147 690 2148
spec 2143 723 2149
* 837 723
* 2022 805
* 1 805
= 2152 2153
* 1 723
= 1862 2155
spec 66 690 883
spec 2156 17 2157
refl 2151
law 2159
subst 2154 837 2138 2158 2160
= 1 2152
* 2022 1
* 723 238
= 2163 2164
* 1522 1
* 805 59
= 2166 2167
all 2168
spec 86 690 883
spec 2169 17 2170
spec 2165 723 2171
subst 2162 2151 2127 2172 2160
subst 2137 2151 2139 2161 2173
subst 2137 2139 2115 2150 2174
refl 2132
law 2176
subst 2136 2127 2115 2175 2177
+ 1 2129
= 2130 2179
spec 2156 1 2157
refl 2128
law 2182
subst 2180 1733 2113 2181 2183
subst 2131 2132 2116 2178 2184
* 723 8
+ 1421 1862
= 2186 2187
* 805 8
+ 1522 1993
= 2189 2190
all 2191
spec 74 690 883
spec 2192 1 2193
spec 2188 2120 2194
subst 2126 2128 2116 2185 2195
= 1995 1862
= 1402 8
= 1993 2153
spec 66 723 883
spec 2199 17 2200
refl 1865
law 2202
subst 2198 1864 2120 2201 2203
refl 2117
law 2205
subst 2197 1865 2121 2204 2206
subst 2119 2122 2116 2196 2207
subst 2118 2117 2116 2208 2206
* 723 837
+ 2113 2210
+ 2133 2110
= 2212 2135
= 2110 1
* 723 2138
* 805 2140
= 2216 1
* 723 690
* 17 2218
* 805 723
* 112 2220
= 2221 238
spec 2199 690 2200
refl 2219
law 2224
subst 2222 2218 2114 2223 2225
* 2120 690
* 2123 1
* 112 1993
= 2228 2229
spec 2147 723 2148
spec 2230 690 2231
* 1864 690
* 1401 723
= 2234 2155
refl 2233
law 2236
subst 2235 1864 2120 2201 2237
= 1 2234
* 1401 1
* 805 238
= 2240 2241
* 1608 1
* 782 59
= 2243 2244
all 2245
spec 86 723 883
spec 2246 17 2247
spec 2242 690 2248
subst 2239 2233 2215 2249 2237
subst 2217 2233 2227 2238 2250
subst 2217 2227 2219 2232 2251
subst 2217 2219 2115 2226 2252
= 2110 1993
refl 2210
law 2255
subst 2254 837 2138 2158 2256
subst 2214 2215 2115 2253 2257
refl 2211
law 2259
subst 2213 2210 2115 2258 2260
+ 1 2110
= 2111 2262
+ 1733 2210
refl 2264
law 2265
subst 2263 1733 2113 2181 2266
subst 2112 2211 2116 2261 2267
subst 2112 2116 2117 2209 2268
subst 1996 837 5 2109 2269
subst 1863 1865 127 1992 2270
subst 1732 1734 112 1861 2271
intro 2272
mp 1440 883 883
intro 2274
intro 2275
mp 1442 883 2276
intro 2277
dne 2278
mp 1440 2273 2279
intro 2280
mp 1420 883 883
intro 2282
intro 2283
mp 1442 883 2284
intro 2285
dne 2286
mp 1420 2281 2287
intro 2288
mp 1443 2289 883
mp 1730 883 2290
intro 2291
gen 2292
mp 1445 1728 2293
intro 2294
dne 2295
mp 1400 883 2296
intro 2297
gen 2298
mp 1366 1398 2299
intro 2300
dne 2301
mp 1349 883 2302
intro 2303
gen 2304
mp 1315 1347 2305
intro 2306
dne 2307
intro 2308
intro 2309
gen 2310
gen 2311
intro 2312
intro 2313
gen 2314
mp 1024 1298 2315
mp 899 982 2316
intro 2317
intro 2318
intro 2319
intro 2320
intro 2321
gen 2322
gen 2323
gen 2324
gen 2325
gen 2326
gen 2327
gen 2328
gen 2329
gen 2330
mp 882 887 2331
intro 2332
imp 363 268
imp 229 2334
all 2335
+ 364 17
+ 2337 1
= 2338 5
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
imp 2345 89
imp 229 2346
imp 2347 89
imp 2348 89
all 2349
+ 512 112
+ 2351 1
= 2352 5
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 271 2357
imp 2358 89
imp 2359 89
imp 229 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
spec 281 113 883
spec 2365 5 2366
* 563 5
s 2368
= 562 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 127
= 17 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
= 169 519
imp 2383 89
all 2384
imp 2385 89
* 168 690
s 2387
= 7 2388
imp 2389 89
all 2390
imp 2391 89
* 1 2388
+ 2393 5
= 723 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2392 2399
imp 2400 89
imp 2401 325
imp 2386 2402
all 2403
all 2404
imp 2405 89
imp 2382 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 699 650
imp 683 2415
all 2416
all 2417
imp 2418 89
all 2419
= 970 5
imp 2421 89
all 2422
imp 2423 89
= 8 364
imp 2425 89
all 2426
imp 2427 89
imp 2428 268
imp 229 2429
all 2430
= 2060 5
imp 2432 89
all 2433
imp 2434 89
imp 2401 650
imp 2386 2436
all 2437
all 2438
imp 2439 89
all 2440
imp 2441 89
imp 2435 2442
imp 2431 2443
imp 229 2444
* 168 723
s 2446
= 7 2447
imp 2448 89
all 2449
imp 2450 89
* 1 2447
+ 2452 5
= 805 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2451 2458
imp 2459 89
imp 2460 650
imp 511 2461
all 2462
all 2463
imp 2464 89
all 2465
imp 2466 89
imp 2081 2467
imp 271 2468
imp 229 2469
all 2470
= 782 521
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 518 2476
imp 2477 89
imp 2478 650
imp 511 2479
all 2480
all 2481
imp 2482 89
all 2483
imp 2484 89
imp 2092 2485
imp 271 2486
imp 229 2487
all 2488
all 2489
spec 663 127 883
spec 2490 112 2491
spec 2471 17 2492
spec 2445 1 2493
mp 229 2494 883
mp 2336 2495 883
= 970 2337
imp 2497 89
all 2498
imp 2499 89
= 2060 2351
imp 2501 89
all 2502
imp 2503 89
imp 2356 2435
imp 2504 2505
= 2069 17
imp 2507 89
all 2508
imp 2509 89
imp 108 2081
imp 2510 2511
all 2512
+ 127 5
spec 125 127 883
spec 2513 2514 2515
spec 2506 1 2516
= 2514 2514
spec 2498 5 883
refl 2514
law 2520
mp 2518 2519 2521
intro 2522
mp 2500 2517 2523
mp 2342 2524 883
mp 2424 2496 2525
* 900 5
s 2527
= 1461 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 364
= 17 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
= 169 690
imp 2542 89
all 2543
imp 2544 89
imp 2460 325
imp 2545 2546
all 2547
all 2548
imp 2549 89
imp 2541 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
* 563 112
s 2559
= 562 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 127
= 5 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
= 7 381
imp 2574 89
all 2575
imp 2576 89
* 1 381
+ 2578 5
= 127 2579
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 2577 2584
imp 2585 89
= 112 2579
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2577 2591
imp 2592 89
imp 2586 2593
imp 2386 2594
all 2595
all 2596
imp 2597 89
imp 2573 2598
imp 2599 89
imp 2600 89
all 2601
imp 2428 416
imp 229 2603
all 2604
imp 891 497
imp 229 2606
all 2607
* 900 127
s 2609
= 169 2610
imp 2611 89
all 2612
imp 2613 89
* 1 2610
+ 2615 17
= 5 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2614 2621
imp 2622 89
= 364 521
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 518 2628
imp 2629 89
imp 2630 535
imp 2545 2631
all 2632
all 2633
imp 2634 89
imp 2623 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 264 2640
imp 2608 2641
imp 493 2642
imp 264 368
imp 229 2644
all 2645
= 169 384
imp 2647 89
all 2648
imp 2649 89
* 1 384
+ 2651 17
= 5 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2650 2657
imp 2658 89
= 512 692
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 689 2664
imp 2665 89
= 112 692
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 689 2671
imp 2672 89
imp 2666 2673
imp 511 2674
all 2675
all 2676
imp 2677 89
imp 2659 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 363 2683
imp 2646 2684
imp 359 2685
all 2686
spec 551 1 883
spec 550 5 2688
spec 2687 112 2689
spec 2643 17 2690
mp 225 2691 883
mp 2605 2692 883
= 2352 17
imp 2694 89
all 2695
imp 2696 89
= 113 2351
imp 2698 89
all 2699
imp 2700 89
+ 519 127
= 128 2702
imp 2703 89
all 2704
imp 2705 89
+ 2702 1
= 2707 5
imp 2708 89
all 2709
imp 2710 89
imp 2711 635
imp 2706 2712
= 970 17
imp 2714 89
all 2715
imp 2716 89
imp 108 2424
imp 2717 2718
all 2719
spec 125 17 883
spec 2720 2337 2721
spec 2713 5 2722
+ 17 364
= 2724 2337
spec 2699 364 883
+ 1 112
= 113 2727
spec 15 17 883
spec 2728 364 2729
mp 2725 2726 2730
intro 2731
mp 2701 2723 2732
mp 2697 2733 883
mp 117 2693 2734
* 934 5
s 2736
= 1466 2737
imp 2738 89
all 2739
imp 2740 89
* 1 2737
+ 2742 512
= 17 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2741 2748
imp 2749 89
= 169 723
imp 2751 89
all 2752
imp 2753 89
* 168 805
s 2755
= 7 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 5
= 782 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
imp 2769 325
imp 2754 2770
all 2771
all 2772
imp 2773 89
imp 2750 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
spec 2780 1 883
imp 2401 2593
imp 2386 2784
all 2785
all 2786
imp 2787 89
imp 2573 2788
imp 2789 89
spec 2553 17 883
mp 2573 883 883
* 283 512
s 2793
= 7 2794
imp 2795 89
all 2796
imp 2797 89
* 1 2794
+ 2799 5
= 364 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2798 2805
imp 2806 89
= 127 2800
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2798 2812
imp 2813 89
imp 2807 2814
imp 781 2815
= 364 692
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 689 2821
imp 2822 89
imp 2666 2823
imp 2754 2824
all 2825
spec 2826 5 883
spec 2816 1 2827
mp 2386 2828 883
imp 814 2807
imp 781 2830
imp 2769 2666
imp 2754 2832
all 2833
spec 2834 5 883
spec 2831 1 2835
mp 2386 2836 883
mp 2401 2837 883
mp 2586 2829 2838
intro 2839
intro 2840
gen 2841
gen 2842
mp 2787 2792 2843
intro 2844
mp 2790 2791 2845
intro 2846
mp 2555 2783 2847
intro 2848
intro 2849
mp 2597 883 883
intro 2851
intro 2852
mp 2599 883 2853
intro 2854
dne 2855
mp 2597 2850 2856
intro 2857
intro 2792
intro 2859
mp 2599 883 2860
intro 2861
dne 2862
mp 2573 2858 2863
intro 2864
mp 2600 2865 883
mp 2782 883 2866
intro 2867
gen 2868
mp 2602 2735 2869
intro 2870
dne 2871
mp 2558 883 2872
intro 2873
gen 2874
mp 2420 2526 2875
intro 2876
dne 2877
intro 2878
mp 2342 883 883
intro 2880
intro 2881
mp 2344 883 2882
intro 2883
dne 2884
mp 2342 2879 2885
intro 2886
mp 2336 883 883
intro 2888
intro 2889
mp 2344 883 2890
intro 2891
dne 2892
mp 2336 2887 2893
intro 2894
mp 2345 883 883
intro 2896
intro 2897
mp 2347 883 2898
intro 2899
dne 2900
mp 2345 2895 2901
intro 2902
mp 229 883 883
intro 2904
intro 2905
mp 2347 883 2906
intro 2907
dne 2908
mp 229 2903 2909
intro 2910
mp 2348 2911 883
mp 2414 883 2912
intro 2913
gen 2914
mp 2350 2367 2915
intro 2916
dne 2917
gen 2918
gen 2919
gen 2920
gen 2921
mp 716 2333 2922
intro 2923
= 169 127
imp 2925 89
all 2926
imp 2927 89
imp 699 2593
imp 2928 2929
all 2930
all 2931
imp 2932 89
all 2933
imp 2934 89
imp 264 2935
all 2936
= 25 17
imp 2938 89
all 2939
imp 2940 89
spec 2936 5 883
spec 92 5 883
mp 2941 2942 2943
intro 2944
= 169 561
imp 2946 89
all 2947
imp 2948 89
imp 2949 2929
all 2950
all 2951
imp 2952 89
all 2953
imp 2954 89
imp 423 2955
imp 2936 2956
all 2957
= 2 17
imp 2959 89
all 2960
imp 2961 89
= 169 0
imp 2963 89
all 2964
imp 2965 89
imp 2966 651
all 2967
all 2968
imp 2969 89
all 2970
imp 2971 89
imp 2962 2972
ind 2936
= 512 2579
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2577 2979
imp 2980 89
= 0 318
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 307 2986
imp 2987 89
imp 2981 2988
imp 2966 2989
all 2990
all 2991
spec 2970 0 883
= 169 17
imp 2994 89
all 2995
imp 2996 89
spec 181 5 883
= 665 0
imp 2999 89
all 3000
imp 3001 89
= 665 5
imp 3003 89
all 3004
imp 3005 89
imp 97 3006
imp 3002 3007
= 562 17
imp 3009 89
all 3010
imp 3011 89
= 562 5
imp 3013 89
all 3014
imp 3015 89
imp 108 3016
imp 3012 3017
all 3018
spec 125 6 883
spec 3019 0 3020
spec 3008 5 3021
mp 2966 3022 883
spec 97 5 883
mp 2962 3023 3024
mp 2997 2998 3025
intro 3026
dne 3027
intro 3028
intro 3029
gen 3030
gen 3031
mp 2992 2993 3032
intro 3033
intro 3034
mp 2973 2974 3035
mp 264 883 883
= 169 563
imp 3038 89
all 3039
imp 3040 89
imp 2401 535
imp 3041 3042
all 3043
all 3044
imp 3045 89
all 3046
imp 3047 89
= 519 2800
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 2798 3053
imp 3054 89
imp 3055 89
all 3056
imp 699 89
all 3058
imp 3059 89
= 723 318
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 307 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
all 3070
spec 335 364 883
spec 3071 127 3072
spec 3060 5 3073
= 169 900
imp 3075 89
all 3076
imp 3077 89
imp 2460 2673
imp 3078 3079
all 3080
all 3081
imp 3082 89
all 3083
imp 3084 89
* 561 364
s 3086
= 169 3087
imp 3088 89
all 3089
imp 3090 89
* 1 3087
+ 3092 17
= 5 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3091 3098
imp 3099 89
imp 2823 2673
imp 683 3101
all 3102
all 3103
imp 3104 89
imp 3100 3105
imp 3106 89
imp 3107 89
all 3108
= 216 364
imp 3110 89
all 3111
imp 3112 89
= 59 512
imp 3114 89
all 3115
imp 3116 89
imp 2428 3117
imp 229 3118
all 3119
= 169 764
imp 3121 89
all 3122
imp 3123 89
+ 769 17
= 5 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3124 3130
imp 3131 89
= 512 2394
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 2392 3137
imp 3138 89
= 112 2394
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 2392 3144
imp 3145 89
imp 3139 3146
imp 2386 3147
all 3148
all 3149
imp 3150 89
imp 3132 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 2428 3156
imp 3120 3157
imp 3113 3158
= 216 512
imp 3160 89
all 3161
imp 3162 89
= 59 519
imp 3164 89
all 3165
imp 3166 89
imp 264 3167
imp 229 3168
all 3169
* 283 519
s 3171
= 169 3172
imp 3173 89
all 3174
imp 3175 89
* 1 3172
+ 3177 17
= 5 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3176 3183
imp 3184 89
= 519 2453
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 2451 3190
imp 3191 89
= 112 2453
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 2451 3197
imp 3198 89
imp 3192 3199
imp 511 3200
all 3201
all 3202
imp 3203 89
imp 3185 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 891 3209
imp 3170 3210
imp 3163 3211
all 3212
= 690 521
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 518 3218
imp 3219 89
imp 3220 535
imp 511 3221
all 3222
all 3223
imp 3224 89
imp 507 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 264 3230
imp 500 3231
imp 493 3232
all 3233
all 3234
spec 551 5 883
spec 3235 112 3236
spec 3213 17 3237
spec 3159 1 3238
mp 359 3239 883
= 8 519
imp 3241 89
all 3242
imp 3243 89
imp 3244 3117
imp 229 3245
spec 3246 1 883
mp 229 3247 883
= 128 512
imp 3249 89
all 3250
imp 3251 89
= 25 364
imp 3253 89
all 3254
imp 3255 89
imp 2424 108
imp 3256 3257
spec 125 1 883
spec 124 112 3259
spec 3258 364 3260
mp 363 3261 883
mp 3252 3262 883
mp 891 3248 3263
intro 3264
intro 3265
gen 3266
mp 371 3240 3267
= 2069 127
imp 3269 89
all 3270
imp 3271 89
= 25 690
imp 3273 89
all 3274
imp 3275 89
imp 2092 108
imp 3276 3277
spec 124 512 3259
spec 3278 112 3279
* 561 519
s 3281
= 7 3282
imp 3283 89
all 3284
imp 3285 89
* 1 3282
+ 3287 5
= 690 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3286 3293
imp 3294 89
= 8 690
imp 3296 89
all 3297
imp 3298 89
imp 3295 3299
= 8 723
imp 3301 89
all 3302
imp 3303 89
imp 2401 3304
all 3305
= 805 318
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 307 3311
imp 3312 89
= 8 805
imp 3314 89
all 3315
imp 3316 89
imp 3313 3317
all 3318
all 3319
spec 556 512 883
spec 3320 364 3321
spec 3306 17 3322
spec 3300 1 3323
mp 3055 3324 883
mp 3244 3280 3325
mp 3272 3326 883
mp 363 3268 3327
= 169 934
imp 3329 89
all 3330
imp 3331 89
imp 2769 3146
imp 3332 3333
all 3334
all 3335
imp 3336 89
all 3337
imp 3338 89
spec 3337 1 883
= 5 364
imp 3341 89
= 665 519
imp 3343 89
all 3344
imp 3345 89
* 283 690
s 3347
= 7 3348
imp 3349 89
all 3350
imp 3351 89
* 1 3348
+ 3353 5
= 512 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3352 3359
imp 3360 89
= 127 3354
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3352 3366
imp 3367 89
imp 3361 3368
imp 3346 3369
= 364 2453
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 2451 3375
imp 3376 89
imp 3192 3377
imp 2545 3378
all 3379
spec 3380 5 883
spec 3370 1 3381
mp 683 3382 883
* 283 805
s 3384
= 7 3385
imp 3386 89
all 3387
imp 3388 89
* 1 3385
+ 3390 5
= 782 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3389 3396
imp 3397 89
imp 3398 3361
imp 3346 3399
* 168 782
s 3401
= 7 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 5
= 789 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 3192
imp 2545 3416
all 3417
spec 3418 5 883
spec 3400 1 3419
mp 683 3420 883
mp 2460 3421 883
mp 2823 3383 3422
intro 3423
= 25 512
imp 3425 89
all 3426
imp 3427 89
= 17 1
imp 3429 89
imp 3430 3006
imp 121 3431
spec 210 5 883
spec 3432 364 3433
= 665 6
imp 3435 89
all 3436
imp 3437 89
imp 3438 121
spec 252 5 883
spec 3439 364 3440
mp 3078 3441 883
mp 3428 3434 3442
mp 3342 3443 883
mp 683 3424 3444
mp 2673 883 3445
intro 3446
* 6 690
s 3448
= 169 3449
imp 3450 89
all 3451
imp 3452 89
* 1 3449
+ 3454 17
= 127 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3453 3460
imp 3461 89
subst 1997 5 364 883 2108
= 7 902
imp 3464 89
all 3465
imp 3466 89
+ 907 5
= 805 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3467 3473
imp 3474 89
= 127 957
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 955 3480
imp 3481 89
= 562 902
imp 3483 89
all 3484
imp 3485 89
+ 907 127
= 805 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3486 3492
imp 3493 89
= 1461 936
imp 3495 89
all 3496
imp 3497 89
+ 941 364
= 782 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3498 3504
imp 3505 89
= 7 936
imp 3507 89
all 3508
imp 3509 89
+ 941 5
= 782 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
= 127 1
imp 3518 3519
imp 3506 3520
* 1590 782
s 3522
= 169 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 17
= 789 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
= 7 3523
imp 3537 89
all 3538
imp 3539 89
+ 3528 5
= 789 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3540 3546
imp 3547 89
imp 3548 104
imp 3536 3549
all 3550
* 283 789
s 3552
= 169 3553
imp 3554 89
all 3555
imp 3556 89
* 1 3553
+ 3558 17
= 826 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3557 3564
imp 3565 89
= 7 3553
imp 3567 89
all 3568
imp 3569 89
+ 3558 5
= 826 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3570 3576
imp 3577 89
imp 3578 104
imp 3566 3579
all 3580
all 3581
= 1230 462
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 460 3587
imp 3588 89
= 1230 617
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 616 3594
imp 3595 89
imp 3596 104
imp 3589 3597
all 3598
all 3599
all 3600
spec 630 723 883
spec 3601 690 3602
spec 3582 364 3603
spec 3551 112 3604
spec 3521 1 3605
mp 3494 3606 883
mp 3475 3607 883
subst 3482 112 1 3608 883
intro 3609
* 6 805
s 3611
= 169 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 17
= 782 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
= 1 512
refl 364
law 3627
subst 3626 364 5 3463 3628
subst 3625 5 364 3629 883
mp 3475 3610 3630
subst 3462 364 5 3463 3631
mp 2673 883 3632
intro 3633
mp 3342 3447 3634
intro 3635
dne 3636
intro 3637
intro 3638
gen 3639
gen 3640
mp 3082 3340 3641
intro 3642
intro 3643
mp 3104 883 883
intro 3645
intro 3646
mp 3106 883 3647
intro 3648
dne 3649
mp 3104 3644 3650
intro 3651
mp 3100 883 883
intro 3653
intro 3654
mp 3106 883 3655
intro 3656
dne 3657
mp 3100 3652 3658
intro 3659
mp 3107 3660 883
mp 3339 883 3661
intro 3662
gen 3663
mp 3109 3328 3664
intro 3665
dne 3666
mp 3085 883 3667
intro 3668
gen 3669
mp 3057 3074 3670
intro 3671
dne 3672
mp 3048 883 3673
intro 3674
gen 3675
mp 2934 3037 3676
intro 3677
dne 3678
intro 3679
= 25 168
imp 3681 89
all 3682
imp 3683 89
imp 186 108
imp 3684 3685
spec 124 193 3259
spec 3686 17 3687
spec 102 1 883
mp 102 3688 3689
mp 423 3690 883
mp 264 3680 3691
intro 3692
intro 3693
gen 3694
mp 2958 3036 3695
mp 2937 2945 3696
intro 3697
intro 3698
intro 3699
gen 3700
gen 3701
gen 3702
gen 3703
mp 664 2924 3704
intro 3705
+ 470 5
= 3707 364
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 616 3712
imp 3713 89
+ 470 17
= 3715 364
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 460 3720
imp 3721 89
= 665 3087
imp 3723 89
all 3724
imp 3725 89
* 3087 1
+ 3727 112
= 3728 512
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3726 3733
imp 3734 89
= 7 3087
imp 3736 89
all 3737
imp 3738 89
+ 3727 5
= 3740 512
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3739 3745
imp 3746 89
imp 3747 3429
imp 3735 3748
* 764 1
+ 3750 17
= 3751 519
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3124 3756
imp 3757 89
+ 3750 5
= 3759 519
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 768 3764
imp 3765 89
imp 3766 104
imp 3758 3767
all 3768
= 587 690
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 586 3774
imp 3775 89
= 289 690
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 287 3781
imp 3782 89
imp 3783 104
imp 3776 3784
all 3785
all 3786
spec 606 127 883
spec 3787 302 3788
spec 3769 5 3789
spec 3749 1 3790
+ 3092 5
= 512 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3739 3797
imp 3798 89
imp 3799 3747
* 514 1
+ 3801 5
= 3802 519
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 518 3807
imp 3808 89
imp 528 3809
all 3810
= 690 318
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 307 3816
imp 3817 89
= 309 690
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 307 3823
imp 3824 89
imp 3818 3825
all 3826
all 3827
spec 611 127 883
spec 3828 112 3829
spec 3811 17 3830
spec 3800 5 3831
mp 469 3832 883
mp 3722 3791 3833
spec 3800 1 3831
mp 624 3835 883
mp 3714 3834 3836
intro 3837
intro 3838
gen 3839
gen 3840
gen 3841
gen 3842
gen 3843
mp 631 3706 3844
intro 3845
mp 307 883 883
intro 3847
intro 3848
mp 324 883 3849
intro 3850
dne 3851
mp 307 883 3852
mp 322 883 883
intro 3854
intro 3855
mp 324 883 3856
intro 3857
dne 3858
spec 3717 1 883
* 428 5
+ 3861 17
= 3862 1
= 1 364
refl 127
law 3865
subst 3864 127 318 883 3866
= 3862 42
= 470 461
spec 66 303 883
spec 3869 1 3870
refl 309
law 3872
subst 3868 308 317 3871 3873
subst 3863 318 127 3867 3874
mp 310 3860 3875
intro 3876
mp 3719 883 3877
intro 3878
gen 3879
mp 321 3859 3880
intro 3881
dne 3882
mp 313 3853 3883
intro 3884
intro 3885
gen 3886
gen 3887
gen 3888
gen 3889
mp 612 3846 3890
intro 3891
imp 573 89
all 3893
= 112 17
+ 568 17
= 569 3896
+ 1 127
= 3898 2727
= 127 112
imp 3899 3900
+ 1 364
= 3902 13
= 364 5
imp 3903 3904
all 3905
spec 46 112 883
spec 3906 17 3907
spec 3901 568 3908
* 563 17
+ 3910 127
= 3911 1
= 512 1
* 563 1
+ 3914 112
+ 3910 112
= 3915 3916
= 1 5
imp 264 3429
imp 121 3919
spec 214 5 883
spec 3920 1 3921
= 665 563
imp 3923 89
all 3924
imp 3925 89
= 562 900
imp 3927 89
all 3928
imp 3929 89
+ 2368 112
= 3931 512
+ 3914 127
= 3933 512
imp 3934 204
imp 3932 3935
imp 3930 3936
= 1461 934
imp 3938 89
all 3939
imp 3940 89
+ 2527 127
= 3942 519
* 900 1
+ 3944 364
= 3945 519
imp 3946 204
imp 3943 3947
imp 3941 3948
all 3949
= 1466 1590
imp 3951 89
all 3952
imp 3953 89
+ 2736 364
= 3955 690
* 934 1
+ 3957 17
= 3958 690
imp 3959 204
imp 3956 3960
imp 3954 3961
all 3962
all 3963
s 723
= 562 3965
imp 3966 89
all 3967
imp 3968 89
* 1590 5
+ 3970 112
= 3971 723
* 1590 1
+ 3973 17
= 3974 723
imp 3975 204
imp 3972 3976
imp 3969 3977
all 3978
all 3979
all 3980
= 569 805
= 572 805
imp 3983 204
imp 3982 3984
imp 567 3985
all 3986
all 3987
all 3988
all 3989
spec 581 364 883
spec 3990 127 3991
spec 3981 17 3992
spec 3964 112 3993
spec 3950 1 3994
spec 3937 5 3995
mp 3926 3996 883
mp 573 3997 883
mp 570 3998 883
mp 108 3922 3999
= 1461 900
imp 4001 89
all 4002
imp 4003 89
= 3911 512
= 3915 512
imp 4006 264
imp 4005 4007
imp 4004 4008
= 1466 934
imp 4010 89
all 4011
imp 4012 89
+ 2527 364
= 4014 519
+ 3944 127
= 4016 519
imp 4017 204
imp 4015 4018
imp 4013 4019
all 4020
= 1551 1590
imp 4022 89
all 4023
imp 4024 89
+ 2736 512
= 4026 690
imp 4027 3960
imp 4025 4028
all 4029
all 4030
spec 3981 112 3992
spec 4031 17 4032
spec 4021 5 4033
spec 4009 1 4034
mp 567 4035 883
mp 570 4036 883
mp 573 4037 883
mp 204 4000 4038
subst 1997 5 1 4039 2108
refl 1
law 4041
subst 3918 1 5 4040 4042
refl 3896
law 4044
subst 3917 5 1 4043 4045
= 1 3931
refl 572
law 4048
subst 4047 572 364 883 4049
subst 3913 572 3896 4046 4050
subst 3912 364 3896 4051 883
mp 3897 3909 4052
mp 3895 883 4053
intro 4054
gen 4055
mp 3894 883 4056
intro 4057
dne 4058
mp 37 883 4059
intro 4060
gen 4061
mp 590 883 4062
intro 4063
dne 4064
intro 4065
mp 598 883 883
intro 4067
intro 4068
mp 600 883 4069
intro 4070
dne 4071
mp 598 4066 4072
intro 4073
mp 287 883 883
intro 4075
intro 4076
mp 600 883 4077
intro 4078
dne 4079
mp 287 4074 4080
intro 4081
mp 601 4082 883
intro 4083
mp 591 883 883
intro 4085
intro 4086
mp 593 883 4087
intro 4088
dne 4089
mp 591 4084 4090
intro 4091
mp 586 883 883
intro 4093
intro 4094
mp 593 883 4095
intro 4096
dne 4097
mp 586 4092 4098
intro 4099
mp 594 4100 883
intro 4101
intro 4102
gen 4103
gen 4104
gen 4105
gen 4106
mp 607 3892 4107
intro 4108
s 3911
+ 4110 1
= 4111 3911
imp 4112 89
all 4113
imp 4114 89
spec 181 569 883
+ 3931 1
= 4117 3911
imp 4118 89
all 4119
imp 4120 89
= 4111 3931
imp 4122 89
all 4123
imp 4124 89
* 900 112
+ 4126 364
s 4127
+ 4128 1
* 900 17
+ 4130 127
= 4129 4131
imp 4132 89
all 4133
imp 4134 89
+ 4131 1
= 4136 5
imp 4137 89
all 4138
imp 4139 89
= 4129 5
imp 4141 89
all 4142
imp 4143 89
imp 4140 4144
imp 4135 4145
* 934 127
+ 4147 512
s 4148
+ 4149 1
= 4150 17
imp 4151 89
all 4152
imp 4153 89
= 4150 5
imp 4155 89
all 4156
imp 4157 89
imp 108 4158
imp 4154 4159
all 4160
s 569
spec 125 4162 883
spec 4161 572 4163
spec 4146 569 4164
+ 3910 563
+ 4166 1
= 4167 3931
imp 4168 89
all 4169
imp 4170 89
= 4111 4166
imp 4172 89
all 4173
imp 4174 89
+ 4126 900
= 4129 4176
imp 4177 89
all 4178
imp 4179 89
+ 4176 1
= 4181 5
imp 4182 89
all 4183
imp 4184 89
imp 4185 4144
imp 4180 4186
+ 568 561
spec 4161 4188 4163
spec 4187 572 4189
+ 3910 561
+ 4191 1
= 4192 4166
imp 4193 89
all 4194
imp 4195 89
= 4111 4191
imp 4197 89
all 4198
imp 4199 89
+ 4126 563
= 4129 4201
imp 4202 89
all 4203
imp 4204 89
+ 4201 1
= 4206 5
imp 4207 89
all 4208
imp 4209 89
imp 4210 4144
imp 4205 4211
+ 568 283
spec 4161 4213 4163
spec 4212 4188 4214
= 4162 4213
= 4110 1
imp 4217 4144
spec 110 4162 883
spec 4218 4213 4219
= 1 4191
addS 568 112
law 4222
refl 4213
law 4224
subst 4221 4213 4162 4223 4225
mp 4216 4220 4226
mp 4200 4215 4227
+ 3910 1
= 4229 3910
imp 4230 89
all 4231
imp 4232 89
+ 4126 1
= 4234 4126
imp 4235 89
all 4236
imp 4237 89
= 1461 5
imp 4239 89
all 4240
imp 4241 89
+ 4126 5
= 4206 4243
imp 4244 89
all 4245
imp 4246 89
imp 4242 4247
imp 4238 4248
+ 4147 1
= 4250 4147
imp 4251 89
all 4252
imp 4253 89
+ 4147 17
+ 4255 1
+ 4147 5
= 4256 4257
imp 4258 89
all 4259
imp 4260 89
imp 108 4261
imp 4254 4262
all 4263
* 1590 364
+ 4265 1
= 4266 112
imp 4267 89
all 4268
imp 4269 89
+ 4265 17
+ 4271 1
= 4272 135
imp 4273 89
all 4274
imp 4275 89
imp 108 4276
imp 4270 4277
all 4278
all 4279
spec 144 568 883
spec 4280 568 4281
spec 4264 283 4282
spec 4249 561 4283
spec 92 568 883
mp 4233 4284 4285
mp 567 4286 883
mp 4196 4228 4287
mp 4175 4190 4288
+ 2368 1
= 4290 3931
imp 4291 89
all 4292
imp 4293 89
= 4167 2368
imp 4295 89
all 4296
imp 4297 89
= 4181 4130
imp 4299 89
all 4300
imp 4301 89
+ 4130 1
= 4303 5
imp 4304 89
all 4305
imp 4306 89
imp 4307 4185
imp 4302 4308
+ 4147 934
+ 4310 1
= 4311 17
imp 4312 89
all 4313
imp 4314 89
= 4311 5
imp 4316 89
all 4317
imp 4318 89
imp 108 4319
imp 4315 4320
all 4321
spec 125 4188 883
spec 4322 571 4323
spec 4309 572 4324
* 563 168
+ 4326 1
= 4327 2368
imp 4328 89
all 4329
imp 4330 89
= 4167 4326
imp 4332 89
all 4333
imp 4334 89
* 900 283
= 4181 4336
imp 4337 89
all 4338
imp 4339 89
+ 4336 1
= 4341 5
imp 4342 89
all 4343
imp 4344 89
imp 4345 4185
imp 4340 4346
* 561 6
spec 4322 4348 4323
spec 4347 571 4349
= 4188 4348
= 4166 1
imp 4352 4185
spec 110 4188 883
spec 4353 4348 4354
= 1 4326
mulS 561 5
law 4357
refl 4348
law 4359
subst 4356 4348 4188 4358 4360
mp 4351 4355 4361
mp 4335 4350 4362
= 1461 563
imp 4364 89
all 4365
imp 4366 89
= 1466 900
imp 4368 89
all 4369
imp 4370 89
= 4341 2527
imp 4372 89
all 4373
imp 4374 89
imp 3006 4375
imp 4371 4376
= 1551 934
imp 4378 89
all 4379
imp 4380 89
* 934 17
+ 4382 1
= 4383 2736
imp 4384 89
all 4385
imp 4386 89
imp 108 4387
imp 4381 4388
all 4389
+ 1590 1
= 4391 112
imp 4392 89
all 4393
imp 4394 89
* 1590 17
+ 4396 1
= 4397 148
imp 4398 89
all 4399
imp 4400 89
imp 108 4401
imp 4395 4402
all 4403
all 4404
spec 157 561 883
spec 4405 561 4406
spec 4390 6 4407
spec 4377 1 4408
spec 92 561 883
mp 4367 4409 4410
mp 186 4411 883
mp 4331 4363 4412
mp 4298 4325 4413
= 572 572
spec 4292 17 883
mp 4415 4416 4049
intro 4417
mp 4294 4414 4418
mp 4171 4289 4419
mp 4125 4165 4420
= 572 569
= 3931 1
imp 4423 4140
spec 110 572 883
spec 4424 569 4425
= 1 3911
refl 569
law 4428
subst 4427 569 364 883 4429
subst 4423 364 569 4430 883
mp 4422 4426 4431
mp 4121 4421 4432
mp 4115 4116 4433
intro 4434
imp 204 89
spec 559 1 883
spec 558 5 4437
mp 4436 4438 883
mp 186 4435 4439
intro 4440
dne 4441
intro 4442
intro 4443
intro 4444
gen 4445
gen 4446
gen 4447
gen 4448
gen 4449
gen 4450
mp 582 4109 4451
intro 4452
imp 3918 89
spec 210 1 883
spec 209 5 4455
imp 272 264
spec 206 5 883
spec 4457 1 4458
mp 200 4459 883
mp 204 4456 4460
imp 3429 121
spec 110 5 883
spec 4462 1 4463
subst 3918 1 5 883 4042
mp 104 4464 4465
mp 108 883 4466
intro 4467
mp 4454 4461 4468
intro 4469
gen 4470
gen 4471
mp 560 4453 4472
intro 4473
+ 5 317
= 4475 127
spec 3254 317 883
* 5 428
+ 17 4478
= 4479 1
= 25 42
spec 15 5 883
spec 4481 317 4482
subst 4480 318 127 3867 4483
mp 4476 4477 4484
intro 4485
mp 3256 883 4486
intro 4487
gen 4488
mp 321 3859 4489
intro 4490
dne 4491
intro 4492
gen 4493
gen 4494
gen 4495
gen 4496
mp 557 4474 4497
intro 4498
= 7 127
imp 4500 89
all 4501
imp 4502 89
* 6 364
s 4504
* 4505 1
* 3087 17
s 4507
= 4506 4508
imp 4509 89
all 4510
imp 4511 89
imp 4503 4512
all 4513
imp 4514 89
all 4515
imp 204 368
imp 229 4517
all 4518
* 6 512
s 4520
* 4521 1
* 2794 17
s 4523
= 4522 4524
imp 4525 89
all 4526
imp 4527 89
imp 423 4528
all 4529
imp 4530 89
all 4531
imp 4532 89
imp 4519 4533
imp 359 4534
spec 442 17 883
spec 4535 5 4536
mp 493 4537 883
mp 500 4538 883
+ 3092 112
= 5 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 3726 4545
imp 4546 89
imp 699 2673
imp 683 4548
all 4549
all 4550
imp 4551 89
imp 4547 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
s 3861
* 427 364
+ 4559 17
* 4558 4560
+ 364 4561
= 4562 462
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 460 4567
imp 4568 89
* 764 112
s 4570
* 763 519
+ 4572 127
* 4571 4573
+ 519 4574
= 4575 521
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 518 4580
imp 4581 89
imp 528 4582
imp 511 4583
all 4584
all 4585
imp 4586 89
imp 4569 4587
imp 4588 89
s 308
* 302 127
+ 4591 5
* 4590 4592
+ 127 4593
spec 4555 4594 883
= 25 427
imp 4596 89
all 4597
imp 4598 89
imp 121 3438
spec 175 5 883
spec 4600 302 4601
= 128 427
imp 4603 89
all 4604
imp 4605 89
= 25 127
imp 4607 89
all 4608
imp 4609 89
= 113 364
imp 4611 89
all 4612
imp 4613 89
imp 2424 121
imp 4614 4615
= 128 17
imp 4617 89
all 4618
imp 4619 89
imp 108 635
imp 4620 4621
all 4622
spec 125 5 883
spec 4623 112 4624
spec 4616 302 4625
mp 4610 4626 883
* 51 127
+ 4628 1
= 4629 427
imp 4630 89
all 4631
imp 4632 89
= 128 4628
imp 4634 89
all 4635
imp 4636 89
* 51 364
= 970 4638
imp 4639 89
all 4640
imp 4641 89
+ 4638 1
= 4643 5
imp 4644 89
all 4645
imp 4646 89
imp 4647 2424
imp 4642 4648
= 2060 17
imp 4650 89
all 4651
imp 4652 89
imp 108 2435
imp 4653 4654
all 4655
* 51 112
spec 125 112 883
spec 4656 4657 4658
spec 4649 302 4659
= 112 4657
imp 3519 2424
spec 110 112 883
spec 4662 4657 4663
= 1 4628
spec 56 112 883
refl 4657
law 4667
subst 4665 4657 112 4666 4668
mp 4661 4664 4669
mp 4637 4660 4670
= 128 127
imp 4672 89
all 4673
imp 4674 89
= 216 283
imp 4676 89
all 4677
imp 4678 89
= 216 561
imp 4680 89
all 4681
imp 4682 89
= 4643 568
imp 4684 89
all 4685
imp 4686 89
imp 2424 4687
imp 4683 4688
= 216 563
imp 4690 89
all 4691
imp 4692 89
* 51 17
+ 4694 1
= 4695 2368
imp 4696 89
all 4697
imp 4698 89
imp 108 4699
imp 4693 4700
all 4701
= 4695 148
imp 4703 89
all 4704
imp 4705 89
imp 108 4706
imp 493 4707
all 4708
all 4709
spec 157 51 883
spec 4710 168 4711
spec 4702 112 4712
spec 4689 112 4713
spec 220 17 883
mp 4679 4714 4715
spec 92 112 883
mp 4675 4716 4717
mp 4633 4671 4718
mp 4606 4627 4719
mp 4599 4602 4720
mp 460 883 4721
* 1 4592
+ 4723 127
* 4724 303
+ 4725 5
= 4594 4726
spec 4564 4724 883
s 470
* 4729 4560
+ 364 4730
* 1 4560
+ 4732 364
* 4733 428
+ 4734 17
= 4731 4735
s 3727
* 3086 512
+ 4738 5
* 4737 4739
+ 512 4740
* 1 4739
+ 4742 512
* 4743 3087
+ 4744 5
= 4741 4745
all 4746
s 3750
* 763 17
+ 4749 5
* 4748 4750
+ 17 4751
* 1 4750
+ 4753 17
* 4754 764
+ 4755 5
= 4752 4756
all 4757
all 4758
spec 455 302 883
spec 4759 127 4760
spec 4747 5 4761
spec 4736 1 4762
mp 4727 4728 4763
intro 4764
mp 4566 4722 4765
intro 4766
mp 4569 883 4767
= 3801 4574
imp 4769 89
all 4770
imp 4771 89
= 690 3178
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 3176 4777
imp 4778 89
* 3172 1
= 4780 5
imp 4781 89
all 4782
imp 4783 89
+ 690 5
= 4785 3178
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 3176 4790
imp 4791 89
imp 4784 4792
imp 4779 4793
+ 4738 112
* 4508 4795
* 561 690
s 4797
= 169 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 17
= 723 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
* 4798 1
= 4812 5
imp 4813 89
all 4814
imp 4815 89
+ 723 5
= 4817 4804
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4802 4822
imp 4823 89
imp 4816 4824
imp 4811 4825
all 4826
= 169 800
imp 4828 89
all 4829
imp 4830 89
+ 806 17
= 805 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
* 800 1
= 4840 5
imp 4841 89
all 4842
imp 4843 89
+ 805 5
= 4845 4832
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4831 4850
imp 4851 89
imp 4844 4852
imp 4839 4853
all 4854
all 4855
= 782 462
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 460 4861
imp 4862 89
+ 782 5
= 4864 462
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 460 4869
imp 4870 89
imp 474 4871
imp 4863 4872
all 4873
all 4874
all 4875
spec 488 512 883
spec 4876 364 4877
spec 4856 5 4878
spec 4827 1 4879
spec 4794 4796 4880
mp 528 4881 883
= 3801 4571
imp 4883 89
all 4884
imp 4885 89
* 917 127
s 4887
= 4780 4888
imp 4889 89
all 4890
imp 4891 89
* 4888 5
= 4780 4893
imp 4894 89
all 4895
imp 4896 89
imp 4892 4897
= 4812 17
imp 4899 89
all 4900
imp 4901 89
= 4812 69
imp 4903 89
all 4904
imp 4905 89
imp 4902 4906
all 4907
spec 249 4505 883
spec 4908 4508 4909
spec 4898 4795 4910
* 6 519
s 4912
* 4913 1
= 4914 4888
imp 4915 89
all 4916
imp 4917 89
imp 986 4918
spec 4919 5 883
mp 511 4920 883
mp 4886 4911 4921
mp 4772 4882 4922
intro 4923
intro 4924
gen 4925
gen 4926
mp 4586 4768 4927
intro 4928
mp 4589 4595 4929
intro 4930
mp 4557 883 4931
intro 4932
gen 4933
mp 4516 4539 4934
intro 4935
dne 4936
intro 4937
intro 4938
intro 4939
gen 4940
gen 4941
gen 4942
gen 4943
mp 552 4499 4944
intro 4945
mp 460 883 883
intro 4947
intro 4948
mp 468 883 4949
intro 4950
dne 4951
mp 460 883 4952
mp 466 883 883
intro 4954
intro 4955
mp 468 883 4956
intro 4957
dne 4958
+ 512 17
= 4960 4540
imp 4961 89
all 4962
imp 4963 89
= 3727 17
imp 4965 89
all 4966
+ 519 112
+ 769 127
= 4968 4969
imp 4970 89
all 4971
imp 4972 89
* 8 3087
+ 4974 112
= 4960 4975
spec 4971 8 883
* 18 764
+ 4978 127
= 2727 4979
* 5 3087
+ 4981 112
= 1 519
refl 512
law 4984
subst 4983 512 4982 883 4985
* 17 764
+ 4987 127
+ 4988 1
= 4989 4979
= 1 112
* 764 5
= 1 4992
refl 3727
law 4994
subst 4993 3727 17 883 4995
refl 17
law 4997
subst 4991 17 3727 4996 4998
+ 4988 4992
= 5000 1
* 127 364
* 1 5002
* 1 364
* 5 5002
* 5 364
+ 5006 112
+ 5005 5007
+ 5 5008
+ 5004 5009
+ 5003 5010
+ 1 5011
= 1 4979
= 4979 1
+ 5005 5006
+ 5 5015
+ 5004 5016
+ 5003 5017
+ 1 5018
+ 5019 112
* 364 512
* 5 5021
* 5 512
* 17 5021
* 17 512
+ 5024 5025
+ 17 5026
+ 5023 5027
+ 5022 5028
+ 5 5029
+ 5030 127
= 5031 1
+ 5018 112
+ 1 5033
+ 5029 127
+ 5 5035
= 5036 8
= 5035 1
+ 5017 112
+ 5003 5039
+ 5028 127
+ 5022 5041
+ 5022 1
= 5042 5043
= 5041 1
+ 5016 112
+ 5004 5046
+ 5027 127
+ 5023 5048
+ 5023 1
= 5049 5050
= 5048 1
+ 5015 112
+ 5 5053
+ 5026 127
+ 17 5055
= 5056 25
+ 5026 1
+ 5025 1
+ 5024 5059
= 5058 5060
* 512 519
* 112 5062
+ 5063 5
+ 5064 1
+ 5063 8
= 5065 5066
all 5067
spec 23 5005 883
spec 5068 5006 5069
spec 5061 112 5070
refl 5054
law 5072
subst 5057 5053 5008 5071 5073
+ 5027 1
+ 17 5058
= 5075 5076
+ 112 8
= 159 5078
all 5079
spec 23 5 883
spec 5080 5015 5081
spec 5077 112 5082
subst 5052 5054 5009 5074 5083
refl 5047
law 5085
subst 5051 5046 5009 5084 5086
+ 5028 1
+ 5023 5075
= 5088 5089
* 17 519
+ 5091 5
+ 5092 1
+ 5091 8
= 5093 5094
all 5095
spec 23 5004 883
spec 5096 5016 5097
spec 5090 112 5098
subst 5045 5047 5010 5087 5099
refl 5040
law 5101
subst 5044 5039 5010 5100 5102
+ 5029 1
+ 5022 5088
= 5104 5105
* 17 5062
+ 5107 5
+ 5108 1
+ 5107 8
= 5109 5110
all 5111
spec 23 5003 883
spec 5112 5017 5113
spec 5106 112 5114
subst 5038 5040 5011 5103 5115
refl 5034
law 5117
subst 5037 5033 5011 5116 5118
+ 5030 1
+ 5 5104
= 5120 5121
spec 23 1 883
spec 22 5018 5123
spec 5122 112 5124
subst 5032 5034 5012 5119 5125
= 4979 3898
= 4978 1
+ 5002 364
+ 51 5129
* 13 5130
+ 5 17
+ 5021 512
+ 51 5133
* 5132 5134
= 5135 1
+ 5003 5004
+ 1 5137
+ 5138 5016
+ 5022 5023
+ 5 5140
+ 5141 5027
= 5142 1
+ 5137 5016
+ 1 5144
+ 5140 5027
+ 5 5146
= 5147 8
+ 5140 1
+ 5022 5050
= 5149 5150
spec 5112 5004 5113
spec 5151 5016 5152
refl 5145
law 5154
subst 5148 5144 5018 5153 5155
+ 5141 1
+ 5 5149
= 5157 5158
spec 22 5137 5123
spec 5159 5016 5160
subst 5143 5145 5019 5156 5161
* 1 5130
* 5 5130
+ 5163 5164
* 5 5134
* 17 5134
+ 5166 5167
= 5168 1
+ 5138 5164
+ 5141 5167
= 5171 5157
= 5167 1
* 5 51
* 5 5129
+ 5174 5175
* 17 51
* 17 5133
+ 5177 5178
= 5179 1
+ 5 5175
+ 17 5178
= 5182 25
+ 5021 1
* 17 5184
+ 5024 70
= 5185 5186
* 112 8
+ 148 238
= 5188 5189
all 5190
spec 74 5 883
spec 5191 5002 5192
spec 5187 364 5193
refl 5181
law 5195
subst 5183 5175 5015 5194 5196
+ 1 5178
= 5179 5198
spec 53 5 883
refl 5176
law 5201
subst 5199 5174 5 5200 5202
subst 5180 5181 5016 5197 5203
* 17 216
+ 5177 70
= 5205 5206
spec 5191 51 5192
spec 5207 5129 5208
subst 5173 5176 5016 5204 5209
refl 5170
law 5211
subst 5172 5164 5016 5210 5212
+ 1 5167
= 5168 5214
= 5166 1
* 1 5129
+ 52 5217
* 5 5133
+ 5174 5219
= 5220 1
+ 1 5217
+ 5 5219
= 5223 8
* 5 5184
+ 5022 59
= 5225 5226
spec 74 1 883
spec 73 5002 5228
spec 5227 364 5229
refl 5222
law 5231
subst 5224 5217 5137 5230 5232
+ 1 5219
= 5220 5234
spec 53 1 883
refl 5218
law 5237
subst 5235 52 1 5236 5238
subst 5221 5222 5138 5233 5239
* 5 216
+ 5174 59
= 5241 5242
spec 73 51 5228
spec 5243 5129 5244
subst 5216 5218 5138 5240 5245
refl 5165
law 5247
subst 5215 5163 5138 5246 5248
subst 5169 5170 5139 5213 5249
* 5132 1
+ 59 70
= 5251 5252
spec 80 1 883
spec 79 5 5254
spec 5253 5130 5255
subst 5136 5165 5139 5250 5256
subst 5136 5139 5019 5162 5257
* 13 3087
* 5132 764
= 5260 5251
= 764 1
+ 5129 51
+ 5133 51
= 5264 1
+ 51 364
+ 5002 5266
+ 5021 216
+ 51 5184
= 5268 5269
+ 5062 8
+ 5062 1
+ 5 5272
= 5271 5273
all 5274
spec 34 5002 883
spec 5275 51 5276
spec 5270 364 5277
+ 364 51
+ 5002 5279
+ 512 51
+ 5021 5281
= 5282 5184
+ 1 512
= 2060 5284
spec 15 364 883
spec 5285 51 5286
refl 5280
law 5288
subst 5283 5279 5266 5287 5289
+ 5133 1
+ 5021 2060
= 5291 5292
+ 5062 5
+ 5294 1
= 5295 5271
all 5296
spec 23 5002 883
spec 5297 364 5298
spec 5293 51 5299
subst 5265 5280 5267 5290 5300
subst 5265 5267 5130 5278 5301
s 5129
= 1 5264
+ 5129 0
s 5305
+ 5133 0
s 5307
= 5308 193
add0 5129
law 5310
refl 5306
law 5312
subst 5309 5305 5129 5311 5313
addS 5129 0
law 5315
subst 5265 5306 5303 5314 5316
refl 5263
law 5318
subst 5304 5263 5303 5317 5319
= 764 193
= 763 1
+ 51 127
* 5323 364
* 5266 512
= 5325 1
+ 364 5002
spec 5285 5002 5286
+ 4638 5002
+ 733 5021
+ 1 5021
= 5330 5331
spec 56 364 883
refl 5329
law 5334
subst 5332 4638 364 5333 5335
* 5266 1
+ 55 1151
= 5337 5338
+ 51 5
* 5340 1
+ 55 59
= 5341 5342
all 5343
spec 80 51 883
spec 5344 127 5345
spec 5339 364 5346
subst 5326 5329 5327 5336 5347
subst 5326 5327 5129 5328 5348
* 1 512
= 763 5350
= 563 1
+ 127 51
= 970 3902
spec 15 127 883
spec 5354 51 5355
= 1 5279
= 5279 1
+ 127 0
s 5359
+ 364 0
s 5361
= 5362 193
add0 127
law 5364
refl 5360
law 5366
subst 5363 5359 127 5365 5367
addS 127 0
law 5369
subst 5358 5360 561 5368 5370
refl 5353
law 5372
subst 5357 5353 561 5371 5373
subst 5352 5353 5323 5356 5374
refl 3086
law 5376
subst 5351 561 5323 5375 5377
subst 5322 5324 5129 5349 5378
refl 3087
law 5380
subst 5321 3086 5129 5379 5381
subst 5262 5303 5263 5320 5382
subst 5262 5263 5130 5302 5383
refl 5259
law 5385
subst 5261 3087 5130 5384 5386
= 4978 769
spec 4481 1 4482
refl 4974
law 5390
subst 5388 8 13 5389 5391
subst 5128 5259 5131 5387 5392
subst 5128 5131 5019 5258 5393
refl 4975
law 5395
subst 5127 4974 5019 5394 5396
subst 5014 5020 5012 5126 5397
subst 5013 4975 5012 5398 5396
+ 5009 5138
+ 5025 127
+ 5024 5401
+ 17 5402
+ 5403 5141
= 5404 1
+ 5004 5008
+ 5003 5406
+ 1 5407
+ 5 5408
+ 5023 5402
+ 5022 5410
+ 5 5411
+ 17 5412
= 5413 1
+ 5 5407
+ 1 5415
+ 17 5411
+ 5 5417
= 5418 8
= 5417 1
+ 5 5406
+ 5003 5421
+ 17 5410
+ 5022 5423
= 5424 5043
+ 17 5050
+ 5023 25
= 5426 5427
+ 5 113
= 5078 5429
all 5430
spec 34 5 883
spec 5431 5004 5432
spec 5428 5008 5433
refl 5422
law 5435
subst 5425 5421 5010 5434 5436
+ 17 5043
+ 5022 25
= 5438 5439
spec 5431 5003 5432
spec 5440 5406 5441
subst 5420 5422 5011 5437 5442
refl 5416
law 5444
subst 5419 5415 5011 5443 5445
spec 5431 1 5432
spec 32 5407 5447
subst 5414 5416 5012 5446 5448
+ 5008 5138
+ 5 5450
+ 5402 5141
+ 17 5452
= 5453 25
= 5452 1
+ 5004 5007
+ 5003 5456
+ 1 5457
+ 5005 5458
+ 5023 5401
+ 5022 5460
+ 5 5461
+ 5024 5462
= 5463 1
+ 5005 5457
+ 1 5465
+ 5024 5461
+ 5 5467
= 5468 8
= 5467 1
+ 5005 5456
+ 5003 5471
+ 5024 5460
+ 5022 5473
= 5474 5043
+ 5024 5050
+ 5024 1
+ 5023 5477
= 5476 5478
+ 5063 1
+ 5 5480
= 5066 5481
all 5482
spec 34 5005 883
spec 5483 5004 5484
spec 5479 5007 5485
refl 5472
law 5487
subst 5475 5471 5406 5486 5488
+ 5024 5043
+ 5022 5477
= 5490 5491
spec 5483 5003 5484
spec 5492 5456 5493
subst 5470 5472 5407 5489 5494
refl 5466
law 5496
subst 5469 5465 5407 5495 5497
+ 5024 8
+ 5 5477
= 5499 5500
spec 5483 1 5484
spec 5501 5457 5502
subst 5464 5466 5408 5498 5503
+ 5007 5138
+ 5005 5505
+ 5401 5141
+ 5024 5507
= 5508 5477
= 5507 1
+ 5004 112
+ 5003 5511
+ 1 5512
+ 5006 5513
+ 5023 127
+ 5022 5515
+ 5 5516
+ 5025 5517
= 5518 1
+ 5006 5512
+ 1 5520
+ 5025 5516
+ 5 5522
= 5523 8
= 5522 1
+ 5006 5511
+ 5003 5526
+ 5025 5515
+ 5022 5528
= 5529 5043
+ 5025 5050
+ 5023 5059
= 5531 5532
* 112 519
+ 5534 8
+ 5534 1
+ 5 5536
= 5535 5537
all 5538
spec 34 5006 883
spec 5539 5004 5540
spec 5533 112 5541
refl 5527
law 5543
subst 5530 5526 5456 5542 5544
+ 5025 5043
+ 5022 5059
= 5546 5547
spec 5539 5003 5540
spec 5548 5511 5549
subst 5525 5527 5457 5545 5550
refl 5521
law 5552
subst 5524 5520 5457 5551 5553
+ 5025 8
+ 5 5059
= 5555 5556
spec 5539 1 5540
spec 5557 5512 5558
subst 5519 5521 5458 5554 5559
+ 112 5138
+ 5006 5561
+ 127 5141
+ 5025 5563
= 5564 5059
= 5563 1
+ 112 5137
+ 1 5567
+ 127 5140
+ 5 5569
= 5570 8
= 5569 1
+ 112 5004
+ 5003 5573
+ 127 5023
+ 5022 5575
= 5576 5043
= 128 3898
spec 15 112 883
spec 5578 5004 5579
refl 5574
law 5581
subst 5577 5573 5511 5580 5582
+ 127 5043
+ 5022 128
= 5584 5585
+ 364 8
+ 5 970
= 5587 5588
all 5589
spec 34 112 883
spec 5590 5003 5591
spec 5586 5004 5592
subst 5572 5574 5512 5583 5593
refl 5568
law 5595
subst 5571 5567 5512 5594 5596
+ 127 8
+ 5 128
= 5598 5599
spec 5590 1 5591
spec 5600 5137 5601
subst 5566 5568 5513 5597 5602
refl 5562
law 5604
subst 5565 5561 5513 5603 5605
+ 5401 1
+ 5025 128
= 5607 5608
+ 5534 5
+ 5610 1
= 5611 5535
all 5612
spec 23 5006 883
spec 5613 112 5614
spec 5609 5138 5615
subst 5510 5562 5514 5606 5616
subst 5510 5514 5458 5560 5617
refl 5506
law 5619
subst 5509 5505 5458 5618 5620
+ 5402 1
+ 5024 5607
= 5622 5623
spec 5068 5007 5069
spec 5624 5138 5625
subst 5455 5506 5459 5621 5626
subst 5455 5459 5408 5504 5627
refl 5451
law 5629
subst 5454 5450 5408 5628 5630
+ 5403 1
+ 17 5622
= 5632 5633
spec 5080 5008 5081
spec 5634 5138 5635
subst 5405 5451 5409 5631 5636
subst 5405 5409 5012 5449 5637
+ 5009 3727
+ 5403 4992
= 5640 5632
= 4992 1
* 5130 1
* 5134 5
= 5644 1
* 5129 1
+ 55 5646
* 51 5
* 5133 5
+ 5648 5649
= 5650 1
+ 1 5646
+ 5 5649
= 5653 8
= 5649 1
* 5002 1
+ 5656 1151
* 5021 5
* 512 5
+ 5658 5659
= 5660 1
+ 5003 1151
+ 5022 5659
= 5663 5043
* 512 1
= 5665 5350
spec 66 364 883
spec 5666 1 5667
refl 5662
law 5669
subst 5664 1151 5004 5668 5670
+ 1 5659
= 5660 5672
= 5658 1
* 127 5004
* 364 5023
= 5676 1
* 1 127
* 5678 364
* 5006 1
* 5 1151
= 5680 5681
spec 86 1 883
spec 85 127 5683
spec 5682 364 5684
* 127 1
* 5686 364
* 892 512
= 5688 5350
= 1151 5004
spec 66 127 883
spec 5690 1 5691
refl 5687
law 5693
subst 5689 5686 5678 5692 5694
= 1 5688
* 892 1
* 364 59
= 5697 5698
* 5659 1
* 512 59
= 5700 5701
all 5702
spec 86 127 883
spec 5703 1 5704
spec 5699 364 5705
subst 5696 5687 5675 5706 5694
subst 5677 5687 5679 5695 5707
subst 5677 5679 5003 5685 5708
* 127 1151
* 364 5659
= 5711 1151
refl 5710
law 5713
subst 5712 1151 5004 5668 5714
* 5021 1
* 364 5665
= 5716 5717
spec 5703 364 5704
spec 5718 1 5719
subst 5674 5710 5675 5715 5720
subst 5674 5675 5003 5709 5721
refl 5657
law 5723
subst 5673 5656 5003 5722 5724
subst 5661 5662 5137 5671 5725
* 5133 1
+ 5716 5665
= 5727 5728
* 5294 1
* 5062 1
+ 5731 59
= 5730 5732
all 5733
spec 80 5002 883
spec 5734 364 5735
spec 5729 1 5736
subst 5655 5657 5137 5726 5737
refl 5652
law 5739
subst 5654 5646 5137 5738 5740
+ 1 5649
= 5650 5742
spec 56 1 883
refl 5647
law 5745
subst 5743 55 1 5744 5746
subst 5651 5652 5138 5741 5747
* 5134 1
+ 55 5727
= 5749 5750
spec 5344 5129 5345
spec 5751 1 5752
subst 5645 5647 5138 5748 5753
= 4992 64
subst 5755 3087 5130 5384 4995
subst 5642 5643 5138 5754 5756
refl 5639
law 5758
subst 5641 3727 5138 5757 5759
+ 1 4992
= 5000 5761
= 4988 1
= 4988 3898
= 4987 1
= 4987 70
refl 4981
law 5767
subst 5766 3087 5130 5384 5768
subst 5765 5164 5016 5210 5769
refl 4982
law 5771
subst 5764 4981 5016 5770 5772
subst 5763 5046 5009 5084 5773
+ 4982 3727
refl 5775
law 5776
subst 5762 4982 5009 5774 5777
subst 5001 5639 5400 5760 5778
subst 5001 5400 5012 5638 5779
subst 5001 5012 4975 5399 5780
subst 4990 3727 17 4999 5781
subst 4980 4982 512 4986 5782
mp 4976 4977 5783
intro 5784
mp 4973 883 5785
intro 5786
gen 5787
mp 4967 883 5788
intro 5789
dne 5790
mp 4964 883 5791
intro 5792
gen 5793
mp 465 4959 5794
intro 5795
dne 5796
mp 479 4953 5797
intro 5798
intro 5799
intro 5800
gen 5801
gen 5802
gen 5803
gen 5804
gen 5805
mp 489 4946 5806
intro 5807
* 127 112
+ 5809 17
* 666 5810
+ 112 5811
= 5812 1
* 5 112
* 1 5814
* 17 112
* 1 5816
* 112 112
* 17 5818
* 1 5819
+ 17 5816
+ 5 5821
+ 5820 5822
+ 5817 5823
+ 5815 5824
+ 64 5825
* 5 5810
+ 5827 112
* 5828 561
+ 5829 17
= 1 5830
= 5830 1
+ 5820 5821
+ 5817 5833
+ 5815 5834
+ 64 5835
+ 5836 5
* 5 17
* 17 127
* 5 5839
* 112 127
* 5 5841
* 127 127
* 112 5843
* 5 5844
+ 112 5841
+ 5845 5846
+ 5842 5847
+ 5840 5848
+ 5838 5849
+ 5850 17
= 5851 1
+ 5835 5
+ 64 5853
+ 5849 17
+ 5838 5855
+ 5838 1
= 5856 5857
= 5855 1
+ 5834 5
+ 5815 5860
+ 5848 17
+ 5840 5862
+ 5840 1
= 5863 5864
= 5862 1
+ 5833 5
+ 5817 5867
+ 5847 17
+ 5842 5869
+ 5842 1
= 5870 5871
= 5869 1
+ 5821 5
+ 5820 5874
+ 5846 17
+ 5845 5876
+ 5845 1
= 5877 5878
= 5876 1
+ 5 5816
+ 17 5881
+ 112 25
+ 17 113
= 5883 5884
all 5600
spec 34 17 883
spec 5886 5 5887
spec 5885 5816 5888
+ 5816 5
+ 17 5890
+ 5841 17
+ 112 5892
= 5893 113
+ 5841 1
+ 1 5841
= 5895 5896
spec 15 5816 883
spec 5897 5 5898
refl 5891
law 5900
subst 5894 5890 5881 5899 5901
+ 5846 1
+ 112 5895
= 5903 5904
+ 2514 1
= 5906 5598
all 5907
spec 23 17 883
spec 5908 5816 5909
spec 5905 5 5910
subst 5880 5891 5882 5902 5911
subst 5880 5882 5822 5889 5912
refl 5875
law 5914
subst 5879 5874 5822 5913 5915
+ 5847 1
+ 5845 5903
= 5917 5918
* 364 364
* 127 5920
* 17 5921
+ 5922 5
+ 5923 1
+ 5922 8
= 5924 5925
all 5926
spec 23 5820 883
spec 5927 5821 5928
spec 5919 5 5929
subst 5873 5875 5823 5916 5930
refl 5868
law 5932
subst 5872 5867 5823 5931 5933
+ 5848 1
+ 5842 5917
= 5935 5936
* 17 5002
+ 5938 5
+ 5939 1
+ 5938 8
= 5940 5941
all 5942
spec 23 5817 883
spec 5943 5833 5944
spec 5937 5 5945
subst 5866 5868 5824 5934 5946
refl 5861
law 5948
subst 5865 5860 5824 5947 5949
+ 5849 1
+ 5840 5935
= 5951 5952
* 112 364
* 17 5954
+ 5955 5
+ 5956 1
+ 5955 8
= 5957 5958
all 5959
spec 23 5815 883
spec 5960 5834 5961
spec 5953 5 5962
subst 5859 5861 5825 5950 5963
refl 5854
law 5965
subst 5858 5853 5825 5964 5966
+ 5850 1
+ 5838 5951
= 5968 5969
+ 5890 1
+ 5816 8
= 5971 5972
all 5973
spec 23 64 883
spec 5974 5835 5975
spec 5970 5 5976
subst 5852 5854 5826 5967 5977
= 5830 42
= 5829 1
+ 5817 17
+ 64 5981
+ 51 112
* 5982 5983
+ 5842 112
+ 5838 5985
* 5986 5323
= 5987 1
+ 64 5815
+ 5989 5834
+ 5838 5840
+ 5991 1
+ 5838 5864
= 5992 5993
spec 5974 5815 5975
spec 5994 5834 5995
* 64 5983
* 5981 5983
+ 5997 5998
* 5838 5323
* 5985 5323
+ 6000 6001
= 6002 1
+ 5989 5998
+ 5991 6001
= 6005 5992
= 6001 1
+ 5817 5820
+ 6008 5821
+ 5842 5845
+ 6010 1
+ 5842 5878
= 6011 6012
spec 5943 5820 5944
spec 6013 5821 6014
* 5817 5983
* 17 5983
+ 6016 6017
* 5842 5323
* 112 5323
+ 6019 6020
= 6021 1
+ 6008 6017
+ 6010 6020
= 6024 6011
= 6020 1
+ 5177 5816
* 112 51
+ 6028 5841
= 6029 5896
spec 53 17 883
refl 6027
law 6032
subst 6030 5177 17 6031 6033
* 112 216
+ 6028 238
= 6035 6036
* 127 8
+ 965 5686
= 6038 6039
all 6040
spec 74 17 883
spec 6041 51 6042
spec 6037 112 6043
subst 6026 6027 5821 6034 6044
refl 6023
law 6046
subst 6025 6017 5821 6045 6047
+ 1 6020
= 6021 6049
= 6019 1
* 5817 51
* 5817 112
+ 6052 6053
* 5842 51
* 5842 127
+ 6055 6056
= 6057 1
+ 5817 6053
+ 5842 6056
= 6060 5871
= 6056 1
* 5816 112
* 1 6063
* 5841 127
* 5 6065
= 6066 59
* 5841 1
* 112 5686
= 6068 6069
spec 2147 112 2148
spec 6070 112 6071
refl 6064
law 6073
subst 6067 6063 5819 6072 6074
* 5842 1
* 5 6068
= 6076 6077
spec 85 5816 5683
spec 6078 112 6079
subst 6062 6064 5820 6075 6080
refl 6059
law 6082
subst 6061 6053 5820 6081 6083
+ 1 6056
= 6057 6085
spec 53 5817 883
refl 6054
law 6088
subst 6086 6052 5817 6087 6089
subst 6058 6059 6008 6084 6090
* 5842 216
+ 6055 6076
= 6092 6093
* 5938 8
* 5938 5
* 5938 1
+ 6096 6097
= 6095 6098
all 6099
spec 74 5817 883
spec 6100 51 6101
spec 6094 112 6102
subst 6051 6054 6008 6091 6103
refl 6018
law 6105
subst 6050 6016 6008 6104 6106
subst 6022 6023 6009 6048 6107
* 5985 1
+ 6076 238
= 6109 6110
* 5939 1
+ 6097 59
= 6112 6113
all 6114
spec 80 5817 883
spec 6115 17 6116
spec 6111 5983 6117
subst 6007 6018 6009 6108 6118
subst 6007 6009 5834 6015 6119
refl 6004
law 6121
subst 6006 5998 5834 6120 6122
+ 1 6001
= 6002 6124
= 6000 1
* 64 51
* 64 112
+ 6127 6128
* 5838 51
* 5838 127
+ 6130 6131
= 6132 1
+ 64 6128
+ 5838 6131
= 6135 5857
* 5838 1
* 5 70
= 6137 6138
spec 85 5 5683
spec 6139 112 6140
refl 6134
law 6142
subst 6136 6128 5815 6141 6143
+ 1 6131
= 6132 6145
spec 53 64 883
refl 6129
law 6148
subst 6146 6127 64 6147 6149
subst 6133 6134 5989 6144 6150
* 5838 216
+ 6130 6137
= 6152 6153
* 5816 8
* 5816 5
* 5816 1
+ 6156 6157
= 6155 6158
all 6159
spec 74 64 883
spec 6160 51 6161
spec 6154 112 6162
subst 6126 6129 5989 6151 6163
refl 5999
law 6165
subst 6125 5997 5989 6164 6166
subst 6003 6004 5990 6123 6167
* 5986 1
+ 6137 6109
= 6169 6170
* 5890 1
+ 6157 59
= 6172 6173
all 6174
spec 80 64 883
spec 6175 5981 6176
spec 6171 5983 6177
subst 5988 5999 5990 6168 6178
subst 5988 5990 5836 5996 6179
* 5982 283
* 5986 561
= 6182 6169
= 561 1
+ 112 51
spec 5578 51 5579
= 1 5353
= 5353 1
+ 112 0
s 6189
= 5360 193
add0 112
law 6192
refl 6190
law 6194
subst 6191 6189 112 6193 6195
addS 112 0
law 6197
subst 6188 6190 283 6196 6198
refl 6185
law 6200
subst 6187 6185 283 6199 6201
subst 6184 6185 5983 6186 6202
refl 6181
law 6204
subst 6183 283 5983 6203 6205
* 1 561
= 5829 6207
= 5828 1
+ 64 5817
+ 6210 17
+ 5838 5842
+ 6212 1
+ 5838 5871
= 6213 6214
spec 5974 5817 5975
spec 6215 17 6216
= 5828 2727
= 5827 1
* 1 5881
* 5 25
+ 5838 59
= 6221 6222
spec 73 5 5228
spec 6223 5816 6224
= 5827 59
= 5810 1
= 5810 42
= 5686 5678
spec 66 112 883
spec 6229 17 6230
refl 445
law 6232
subst 6228 348 5816 6231 6233
subst 6227 5890 5881 5899 6234
refl 448
law 6236
subst 6226 445 5881 6235 6237
subst 6219 6220 6210 6225 6238
refl 449
law 6240
subst 6218 448 6210 6239 6241
subst 6209 6211 5982 6217 6242
refl 450
law 6244
subst 6208 449 5982 6243 6245
subst 5980 6181 5984 6206 6246
subst 5980 5984 5836 6180 6247
refl 451
law 6249
subst 5979 450 5836 6248 6250
subst 5832 5837 5826 5978 6251
subst 5831 451 5826 6252 6250
+ 5820 5881
+ 5817 6254
+ 5815 6255
+ 64 6256
+ 17 6257
+ 17 5841
+ 5845 6259
+ 5842 6260
+ 5840 6261
+ 5838 6262
+ 112 6263
= 6264 1
+ 17 6256
+ 64 6266
+ 112 6262
+ 5838 6268
= 6269 5857
= 6268 1
+ 17 6255
+ 5815 6272
+ 112 6261
+ 5840 6274
= 6275 5864
= 6274 1
+ 17 6254
+ 5817 6278
+ 112 6260
+ 5842 6280
= 6281 5871
= 6280 1
+ 5820 5882
+ 112 6259
+ 5845 6285
= 6286 5878
refl 6284
law 6288
subst 6287 5882 5822 5889 6289
+ 112 5878
+ 5845 113
= 6291 6292
spec 5886 5820 5887
spec 6293 5881 6294
subst 6283 6284 5823 6290 6295
refl 6279
law 6297
subst 6282 6278 5823 6296 6298
+ 112 5871
+ 5842 113
= 6300 6301
spec 5886 5817 5887
spec 6302 6254 6303
subst 6277 6279 5824 6299 6304
refl 6273
law 6306
subst 6276 6272 5824 6305 6307
+ 112 5864
+ 5840 113
= 6309 6310
spec 5886 5815 5887
spec 6311 6255 6312
subst 6271 6273 5825 6308 6313
refl 6267
law 6315
subst 6270 6266 5825 6314 6316
+ 112 5857
+ 5838 113
= 6318 6319
spec 5886 64 5887
spec 6320 6256 6321
subst 6265 6267 5826 6317 6322
= 5812 113
= 5811 1
* 1 112
+ 1 6326
+ 51 6327
* 6328 5881
* 5 127
+ 5 6330
+ 51 6331
* 6332 6259
= 6333 1
+ 5815 6008
+ 64 6335
+ 5881 6336
+ 5840 6010
+ 5838 6338
+ 6259 6339
= 6340 1
+ 5820 5816
+ 5817 6342
+ 5815 6343
+ 64 6344
+ 5 6345
+ 5845 5841
+ 5842 6347
+ 5840 6348
+ 5838 6349
+ 17 6350
= 6351 1
+ 5 6344
+ 64 6353
+ 17 6349
+ 5838 6355
= 6356 5857
= 6355 1
+ 5 6343
+ 5815 6359
+ 17 6348
+ 5840 6361
= 6362 5864
= 6361 1
+ 5 6342
+ 5817 6365
+ 17 6347
+ 5842 6367
= 6368 5871
+ 17 5878
+ 5845 25
= 6370 6371
spec 5431 5820 5432
spec 6372 5816 6373
refl 6366
law 6375
subst 6369 6365 6254 6374 6376
+ 17 5871
+ 5842 25
= 6378 6379
spec 5431 5817 5432
spec 6380 6342 6381
subst 6364 6366 6255 6377 6382
refl 6360
law 6384
subst 6363 6359 6255 6383 6385
+ 17 5864
+ 5840 25
= 6387 6388
spec 5431 5815 5432
spec 6389 6343 6390
subst 6358 6360 6256 6386 6391
refl 6354
law 6393
subst 6357 6353 6256 6392 6394
+ 17 5857
+ 5838 25
= 6396 6397
spec 5431 64 5432
spec 6398 6344 6399
subst 6352 6354 6257 6395 6400
+ 5816 6336
+ 5 6402
+ 5841 6339
+ 17 6404
= 6405 25
= 6404 1
+ 5816 6335
+ 64 6408
+ 5841 6338
+ 5838 6410
= 6411 5857
= 6410 1
+ 5816 6008
+ 5815 6414
+ 5841 6010
+ 5840 6416
= 6417 5864
= 6416 1
+ 5816 5820
+ 5817 6420
+ 5841 5845
+ 5842 6422
= 6423 5871
spec 5897 5820 5898
refl 6421
law 6426
subst 6424 6420 6342 6425 6427
+ 5841 5871
+ 5842 5895
= 6429 6430
+ 5002 8
+ 5002 1
+ 5 6433
= 6432 6434
all 6435
spec 34 5816 883
spec 6436 5817 6437
spec 6431 5820 6438
subst 6419 6421 6343 6428 6439
refl 6415
law 6441
subst 6418 6414 6343 6440 6442
+ 5841 5864
+ 5840 5895
= 6444 6445
spec 6436 5815 6437
spec 6446 6008 6447
subst 6413 6415 6344 6443 6448
refl 6409
law 6450
subst 6412 6408 6344 6449 6451
+ 5841 5857
+ 5838 5895
= 6453 6454
spec 6436 64 6437
spec 6455 6335 6456
subst 6407 6409 6345 6452 6457
refl 6403
law 6459
subst 6406 6402 6345 6458 6460
+ 6259 1
+ 17 5895
= 6462 6463
spec 5080 5816 5081
spec 6464 6336 6465
subst 6341 6403 6346 6461 6466
subst 6341 6346 6257 6401 6467
* 51 5881
* 6327 5881
+ 6469 6470
* 51 6259
* 6331 6259
+ 6472 6473
= 6474 1
+ 5881 6470
+ 6259 6473
= 6477 6462
= 6473 1
+ 5815 5820
+ 6210 6480
+ 5840 5845
+ 6212 6482
= 6483 1
+ 5817 6480
+ 64 6485
+ 5842 6482
+ 5838 6487
= 6488 5857
+ 5842 5864
+ 5840 5871
= 6490 6491
+ 5938 1
+ 5 6493
= 5941 6494
all 6495
spec 34 5817 883
spec 6496 5815 6497
spec 6492 5820 6498
refl 6486
law 6500
subst 6489 6485 6335 6499 6501
spec 6215 6480 6216
subst 6484 6486 6336 6502 6503
* 6326 5881
+ 6220 6505
* 5 6259
* 6330 6259
+ 6507 6508
= 6509 1
+ 6210 6505
+ 6212 6508
= 6512 6213
= 6508 1
* 6326 5
* 6326 5816
+ 6515 6516
* 6330 17
* 6330 5841
+ 6518 6519
= 6520 1
+ 5815 6516
+ 5840 6519
= 6523 5864
= 6519 1
* 112 5816
* 1 6526
* 127 5841
* 5 6528
= 6529 59
= 6528 1
* 348 112
* 5809 127
= 6533 5678
refl 6532
law 6535
subst 6534 348 5816 6231 6536
= 1 6533
* 5809 1
* 127 238
= 6539 6540
all 5699
spec 86 112 883
spec 6542 17 6543
spec 6541 112 6544
subst 6538 6532 6526 6545 6536
subst 6531 6532 6063 6537 6546
subst 6531 6063 5819 6072 6547
refl 6527
law 6549
subst 6530 6526 5819 6548 6550
* 6330 1
* 5 5686
= 6552 6553
spec 85 112 5683
spec 6554 5816 6555
subst 6525 6527 5820 6551 6556
refl 6522
law 6558
subst 6524 6516 5820 6557 6559
+ 1 6519
= 6520 6561
= 6518 1
* 1 148
* 5 146
= 6565 59
spec 6229 5 6230
refl 6564
law 6568
subst 6566 148 5814 6567 6569
spec 6554 5 6555
subst 6563 6564 5815 6570 6571
refl 6517
law 6573
subst 6562 6515 5815 6572 6574
subst 6521 6522 6480 6560 6575
* 6330 25
+ 6518 6552
= 6577 6578
* 17 364
* 6580 8
* 6580 5
* 6580 1
+ 6582 6583
= 6581 6584
all 6585
spec 74 6326 883
spec 6586 5 6587
spec 6579 5816 6588
subst 6514 6517 6480 6576 6589
refl 6511
law 6591
subst 6513 6505 6480 6590 6592
+ 1 6508
= 6509 6594
refl 6506
law 6596
subst 6595 6220 6210 6225 6597
subst 6510 6511 6481 6593 6598
* 6331 1
+ 59 6552
= 6600 6601
spec 79 6326 5254
spec 6602 5881 6603
subst 6479 6506 6481 6599 6604
subst 6479 6481 6336 6504 6605
refl 6476
law 6607
subst 6478 6470 6336 6606 6608
+ 1 6473
= 6474 6610
= 6472 1
* 51 5816
+ 5648 6613
* 51 5841
+ 4694 6615
= 6616 1
+ 5 6613
+ 17 6615
= 6619 25
spec 56 5816 883
refl 6618
law 6622
subst 6620 6613 5816 6621 6623
+ 1 6615
= 6616 6625
spec 56 5 883
refl 6614
law 6628
subst 6626 5648 5 6627 6629
subst 6617 6618 5881 6624 6630
* 51 25
+ 4694 55
= 6632 6633
* 51 8
+ 5648 55
= 6635 6636
all 6637
spec 74 51 883
spec 6638 5 6639
spec 6634 5816 6640
subst 6612 6614 5881 6631 6641
refl 6471
law 6643
subst 6611 6469 5881 6642 6644
subst 6475 6476 6337 6609 6645
* 6332 1
+ 55 6600
= 6647 6648
spec 5344 6327 5345
spec 6649 5881 6650
subst 6334 6471 6337 6646 6651
subst 6334 6337 6257 6468 6652
* 6328 445
* 6332 5810
= 6655 6647
refl 6654
law 6657
subst 6656 445 5881 6235 6658
* 1 5810
= 5811 6660
= 666 1
+ 6327 51
+ 6331 51
= 6664 1
+ 51 6326
+ 1 6666
+ 5 216
+ 51 8
= 6668 6669
spec 34 1 883
spec 33 51 6671
spec 6670 6326 6672
+ 6326 51
+ 1 6674
+ 6330 51
+ 5 6676
= 6677 8
+ 6330 1
+ 1 6330
= 6679 6680
spec 15 6326 883
spec 6681 51 6682
refl 6675
law 6684
subst 6678 6674 6666 6683 6685
+ 6331 1
+ 5 6679
= 6687 6688
spec 22 6326 5123
spec 6689 51 6690
subst 6665 6675 6667 6686 6691
subst 6665 6667 6328 6673 6692
s 6327
= 1 6664
+ 6327 0
s 6696
+ 6331 0
s 6698
= 6699 193
add0 6327
law 6701
refl 6697
law 6703
subst 6700 6696 6327 6702 6704
addS 6327 0
law 6706
subst 6665 6697 6694 6705 6707
refl 6663
law 6709
subst 6695 6663 6694 6708 6710
= 666 193
= 568 1
* 5983 1
* 5323 5
= 6715 1
+ 55 238
+ 5648 965
= 6718 1
+ 1 238
+ 5 965
= 6721 8
spec 6229 1 6230
refl 6720
law 6724
subst 6722 238 6326 6723 6725
+ 1 965
= 6718 6727
refl 6717
law 6729
subst 6728 55 1 5744 6730
subst 6719 6720 6327 6726 6731
* 5323 1
+ 55 5686
= 6733 6734
spec 5344 112 5345
spec 6735 1 6736
subst 6716 6717 6327 6732 6737
= 568 64
refl 288
law 6740
subst 6739 283 5983 6203 6741
subst 6713 6714 6327 6738 6742
refl 444
law 6744
subst 6712 288 6327 6743 6745
subst 6662 6694 6663 6711 6746
subst 6662 6663 6328 6693 6747
refl 446
law 6749
subst 6661 444 6328 6748 6750
subst 6325 6654 6329 6659 6751
subst 6325 6329 6257 6653 6752
refl 447
law 6754
subst 6324 446 6257 6753 6755
subst 5813 6258 5826 6323 6756
subst 5813 5826 451 6253 6757
gen 6758
gen 6759
gen 6760
gen 6761
mp 456 5808 6762
intro 6763
imp 423 4512
all 6765
imp 6766 89
all 6767
imp 6768 89
imp 204 6769
all 6770
spec 6770 1 883
spec 92 1 883
mp 92 6772 6773
intro 6774
imp 287 4512
all 6776
imp 6777 89
all 6778
imp 6779 89
imp 379 6780
imp 6770 6781
all 6782
= 7 0
imp 6784 89
all 6785
imp 6786 89
imp 6787 434
all 6788
imp 6789 89
all 6790
imp 6791 89
imp 97 6792
ind 6770
* 6 112
s 6795
* 6796 1
* 303 0
s 6798
= 6797 6799
imp 6800 89
all 6801
imp 6802 89
imp 6787 6803
all 6804
spec 6790 0 883
spec 181 1 883
imp 97 186
imp 2966 6808
= 665 17
imp 6810 89
all 6811
imp 6812 89
imp 108 3006
imp 6813 6814
all 6815
spec 125 193 883
spec 6816 0 6817
spec 6809 1 6818
mp 6787 6819 883
spec 97 1 883
mp 97 6820 6821
mp 180 6807 6822
intro 6823
dne 6824
intro 6825
gen 6826
mp 6805 6806 6827
intro 6828
intro 6829
mp 6793 6794 6830
spec 3686 5 3687
mp 102 6832 3689
mp 379 6833 883
mp 204 883 6834
= 7 561
imp 6836 89
all 6837
imp 6838 89
* 764 17
s 6840
= 4522 6841
imp 6842 89
all 6843
imp 6844 89
imp 6839 6845
all 6846
imp 6847 89
all 6848
imp 6849 89
* 384 5
= 6851 4737
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
= 169 112
imp 6858 89
all 6859
imp 6860 89
= 113 112
imp 6862 89
all 6863
imp 6864 89
* 514 5
= 6866 4748
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 4503 6873
imp 4675 6874
imp 3120 6875
imp 3113 6876
imp 891 3167
imp 229 6878
all 6879
* 685 5
s 4780
= 6881 6882
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 379 6889
imp 3256 6890
imp 6880 6891
imp 3163 6892
all 6893
= 216 519
imp 6895 89
all 6896
imp 6897 89
= 59 690
imp 6899 89
all 6900
imp 6901 89
imp 363 6902
imp 229 6903
all 6904
* 2388 5
* 3348 1
s 6907
= 6906 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 379 6915
imp 375 6916
imp 6905 6917
imp 6898 6918
all 6919
all 6920
spec 400 112 883
spec 6921 17 6922
spec 6894 17 6923
spec 6877 5 6924
mp 359 6925 883
mp 371 6926 883
spec 92 17 883
mp 6865 6927 6928
mp 6861 6929 883
= 7 563
imp 6931 89
all 6932
imp 6933 89
* 917 17
s 6935
= 4914 6936
imp 6937 89
all 6938
imp 6939 89
imp 6934 6940
all 6941
imp 6942 89
all 6943
imp 6944 89
= 7 900
imp 6946 89
all 6947
imp 6948 89
* 3449 1
* 951 17
s 6951
= 6950 6952
imp 6953 89
all 6954
imp 6955 89
imp 6949 6956
all 6957
imp 6958 89
all 6959
imp 6960 89
* 127 6936
+ 6962 17
* 917 6963
s 6964
= 4914 6965
imp 6966 89
all 6967
imp 6968 89
imp 6934 6969
all 6970
* 17 4737
+ 6972 1
spec 6959 6973 883
* 2388 1
= 6975 5
imp 6976 89
all 6977
imp 6978 89
s 4992
* 4571 6980
* 112 6980
+ 6982 5
* 764 6983
s 6984
= 1 6965
* 917 1
s 6987
* 127 6988
+ 6989 1
* 917 6990
s 6991
* 4888 6988
= 6992 6993
* 951 1
s 6995
* 5 6996
+ 6997 1
* 951 6998
s 6999
* 951 5
s 7001
* 7002 6996
= 7000 7003
all 7004
spec 411 764 883
spec 7005 112 7006
spec 6994 5 7007
refl 6985
law 7009
subst 6986 6985 6981 7008 7010
= 1 127
imp 7012 89
* 4888 6936
= 4914 7014
imp 7015 89
all 7016
imp 7017 89
* 951 364
s 7019
= 6975 7020
imp 7021 89
all 7022
imp 7023 89
* 7020 5
= 6975 7025
imp 7026 89
all 7027
imp 7028 89
imp 7024 7029
= 4840 17
imp 7031 89
all 7032
imp 7033 89
= 4840 69
imp 7035 89
all 7036
imp 7037 89
imp 7034 7038
all 7039
* 193 512
s 7041
spec 249 7042 883
spec 7040 4571 7043
spec 7030 6980 7044
= 7 364
imp 7046 89
all 7047
imp 7048 89
= 6950 7020
imp 7050 89
all 7051
imp 7052 89
imp 986 7053
spec 7054 1 883
spec 209 127 4455
spec 252 1 883
spec 251 127 7057
mp 6934 7058 883
mp 2428 7056 7059
mp 7013 7060 883
mp 7049 7055 7061
mp 4918 7045 7062
mp 7018 883 7063
intro 7064
* 951 112
s 7066
* 7020 7067
= 6950 7068
imp 7069 89
all 7070
imp 7071 89
subst 3918 1 127 883 4042
* 900 690
s 7074
* 7075 1
= 7076 5
imp 7077 89
all 7078
imp 7079 89
* 6980 4571
= 1 7014
* 4888 1
* 1 4888
= 7083 7084
spec 66 4571 883
spec 7085 6980 7086
refl 6981
law 7088
subst 7082 6981 7081 7087 7089
* 563 519
s 7091
* 7092 1
= 7093 6936
imp 7094 89
all 7095
imp 7096 89
= 7076 7067
imp 7098 89
all 7099
imp 7100 89
* 7067 5
= 7076 7102
imp 7103 89
all 7104
imp 7105 89
imp 7101 7106
* 934 723
s 7108
* 7109 1
= 7110 17
imp 7111 89
all 7112
imp 7113 89
= 7110 69
imp 7115 89
all 7116
imp 7117 89
imp 7114 7118
all 7119
* 561 512
s 7121
spec 249 7122 883
spec 7120 6980 7123
spec 7107 4571 7124
* 7122 17
= 7126 6980
spec 7095 17 883
mp 7127 7128 883
intro 7129
mp 7097 7125 7130
subst 7080 7081 6981 7090 7131
subst 7072 127 1 7073 7132
mp 7018 883 7133
intro 7134
mp 7013 7065 7135
intro 7136
dne 7137
subst 6979 6981 6985 7011 7138
intro 7139
gen 7140
mp 6971 6974 7141
intro 7142
mp 6961 883 7143
intro 7144
gen 7145
mp 6854 883 7146
intro 7147
dne 7148
mp 6945 883 7149
intro 7150
gen 7151
mp 6857 6930 7152
intro 7153
dne 7154
mp 6850 883 7155
intro 7156
gen 7157
mp 6768 6835 7158
intro 7159
dne 7160
intro 7161
intro 7162
gen 7163
mp 6783 6831 7164
mp 6771 6775 7165
intro 7166
intro 7167
gen 7168
gen 7169
mp 443 6764 7170
intro 7171
s 148
* 17 7173
+ 7174 5
* 112 7175
s 7176
= 7177 1
* 17 17
* 5 7179
* 1 7180
* 1 17
+ 7182 5838
+ 7181 7183
+ 51 7184
s 348
* 7186 7173
= 1 7187
= 7187 1
+ 51 5838
+ 51 7182
* 7190 7191
+ 51 5816
+ 51 5814
* 7193 7194
= 7195 1
+ 7181 5838
+ 7191 7197
* 5 5819
+ 7199 5816
+ 7194 7200
= 7201 1
+ 7182 7197
+ 51 7203
+ 5814 7200
+ 51 7205
= 7206 216
+ 7199 1
+ 5814 7208
+ 5814 1
+ 7199 7210
= 7209 7211
+ 5839 8
+ 5839 1
+ 5 7214
= 7213 7215
all 7216
spec 34 7182 883
spec 7217 7181 7218
spec 7212 5838 7219
refl 7204
law 7221
subst 7207 7203 7184 7220 7222
+ 7194 1
+ 51 7210
= 7224 7225
+ 5340 1
= 7227 6669
all 7228
spec 23 51 883
spec 7229 7182 7230
spec 7226 7197 7231
subst 7202 7204 7185 7223 7232
* 51 7191
* 5838 7191
+ 7234 7235
* 51 7194
* 5816 7194
+ 7237 7238
= 7239 1
+ 7191 7235
+ 7194 7238
= 7242 7224
= 7238 1
+ 5838 7181
+ 5816 1
+ 1 5816
= 7246 7247
spec 15 5838 883
spec 7248 7181 7249
* 5838 7182
+ 6130 7251
* 5816 51
* 5816 5814
+ 7253 7254
= 7255 1
+ 5838 7251
+ 5816 7254
= 7258 7246
= 7254 1
* 1 7179
* 5 7261
* 5 5818
* 17 7263
= 7264 1
* 64 7179
spec 6139 7179 6140
* 59 7179
* 69 5818
* 1 5818
= 7269 7270
= 70 7182
spec 66 5 883
spec 7272 1 7273
refl 7268
law 7275
subst 7271 59 64 7274 7276
= 1 7269
* 148 1
* 112 59
= 7279 7280
all 7281
spec 86 5 883
spec 7282 1 7283
spec 84 7179 7284
subst 7278 7268 7262 7285 7276
subst 7265 7268 7266 7277 7286
subst 7265 7266 7181 7267 7287
* 17 7182
* 5 7289
* 112 5814
* 17 7291
= 7292 70
= 7291 1
* 7182 17
* 5814 1
* 5 238
= 7296 7297
spec 85 17 5683
spec 7298 17 7299
* 70 17
* 148 112
= 7302 6326
= 238 6326
spec 66 17 883
spec 7304 1 7305
refl 7301
law 7307
subst 7303 70 7182 7306 7308
= 1 7302
spec 2147 1 2148
spec 7281 17 7311
subst 7310 7301 7289 7312 7308
subst 7294 7301 7295 7309 7313
subst 7294 7295 7261 7300 7314
refl 7290
law 7316
subst 7293 7289 7261 7315 7317
* 17 238
= 6157 7319
spec 7282 17 7283
spec 7320 7182 7321
subst 7260 7290 7262 7318 7322
subst 7260 7262 7181 7288 7323
refl 7257
law 7325
subst 7259 7251 7181 7324 7326
+ 1 7254
= 7255 7328
spec 53 5838 883
refl 7252
law 7331
subst 7329 6130 5838 7330 7332
subst 7256 7257 7245 7327 7333
* 5816 216
+ 7253 6157
= 7335 7336
* 5841 8
* 5841 5
+ 7339 6068
= 7338 7340
all 7341
spec 74 5838 883
spec 7342 51 7343
spec 7337 7182 7344
subst 7244 7252 7245 7334 7345
subst 7244 7245 7197 7250 7346
refl 7241
law 7348
subst 7243 7235 7197 7347 7349
+ 1 7238
= 7239 7351
= 7237 1
* 51 51
* 51 7182
+ 7354 7355
* 51 5814
+ 7354 7357
= 7358 1
+ 51 7355
+ 51 7357
= 7361 216
spec 56 7182 883
refl 7360
law 7364
subst 7362 7355 7182 7363 7365
+ 1 7357
= 7358 7367
spec 56 51 883
refl 7356
law 7370
subst 7368 7354 51 7369 7371
subst 7359 7360 7191 7366 7372
* 51 216
+ 7354 55
= 7374 7375
spec 6638 51 6639
spec 7376 7182 7377
subst 7353 7356 7191 7373 7378
refl 7236
law 7380
subst 7352 7234 7191 7379 7381
subst 7240 7241 7198 7350 7382
* 7193 1
+ 55 6157
= 7384 7385
spec 5344 5838 5345
spec 7386 7191 7387
subst 7196 7236 7198 7383 7388
subst 7196 7198 7185 7233 7389
* 7190 402
* 7193 7173
= 7392 7384
= 7173 1
+ 7182 51
+ 1 5814
= 7210 7396
spec 15 7182 883
spec 7397 51 7398
s 7182
+ 5814 51
= 1 7401
= 7401 1
+ 7182 0
s 7404
+ 5814 0
s 7406
= 7407 193
add0 7182
law 7409
refl 7405
law 7411
subst 7408 7404 7182 7410 7412
addS 7182 0
law 7414
subst 7403 7405 7400 7413 7415
refl 7395
law 7417
subst 7402 7395 7400 7416 7418
= 7173 193
refl 402
law 7421
subst 7420 70 7182 7306 7422
subst 7394 7400 7395 7419 7423
subst 7394 7395 7191 7399 7424
refl 7391
law 7426
subst 7393 402 7191 7425 7427
* 1 7173
= 7187 7429
= 7186 1
+ 5838 51
spec 7248 51 7249
s 5838
+ 5816 51
= 1 7435
= 7435 1
+ 5838 0
s 7438
+ 5816 0
s 7440
= 7441 193
add0 5838
law 7443
refl 7439
law 7445
subst 7442 7438 5838 7444 7446
addS 5838 0
law 7448
subst 7437 7439 7434 7447 7449
refl 7432
law 7451
subst 7436 7432 7434 7450 7452
= 7186 193
spec 7304 5 7305
refl 407
law 7456
subst 7454 69 5838 7455 7457
subst 7431 7434 7432 7453 7458
subst 7431 7432 7190 7433 7459
refl 408
law 7461
subst 7430 407 7190 7460 7462
subst 7189 7391 7192 7428 7463
subst 7189 7192 7185 7390 7464
subst 7188 408 7185 7465 7462
+ 7184 51
+ 5814 5816
+ 7199 7468
+ 7469 51
= 7470 1
+ 51 7183
+ 7181 7472
+ 7199 216
+ 51 7208
= 7474 7475
* 17 5844
+ 7477 8
+ 7477 1
+ 5 7479
= 7478 7480
all 7481
spec 34 7181 883
spec 7482 51 7483
spec 7476 7183 7484
+ 7183 51
+ 7181 7486
+ 7468 51
+ 7199 7488
= 7489 7208
= 7488 1
+ 7182 7190
+ 5814 216
= 7493 7225
spec 7217 51 7218
spec 7494 5838 7495
+ 7182 7432
+ 5814 7435
= 7498 7210
refl 7497
law 7500
subst 7499 7432 7190 7433 7501
+ 7468 1
+ 5814 7246
= 7503 7504
+ 5839 5
+ 7506 1
= 7507 7213
all 7508
spec 23 7182 883
spec 7509 5838 7510
spec 7505 51 7511
subst 7491 7497 7492 7502 7512
subst 7491 7492 7472 7496 7513
refl 7487
law 7515
subst 7490 7486 7472 7514 7516
+ 7469 1
+ 7199 7503
= 7518 7519
+ 7477 5
+ 7521 1
= 7522 7478
all 7523
spec 23 7181 883
spec 7524 7183 7525
spec 7520 51 7526
subst 7471 7487 7473 7517 7527
subst 7471 7473 7185 7485 7528
s 7184
= 1 7470
+ 7184 0
s 7532
+ 7469 0
s 7534
= 7535 193
add0 7184
law 7537
refl 7533
law 7539
subst 7536 7532 7184 7538 7540
addS 7184 0
law 7542
subst 7471 7533 7530 7541 7543
refl 7467
law 7545
subst 7531 7467 7530 7544 7546
= 7177 193
= 7176 1
* 1 5838
+ 7550 5
+ 1 7551
* 17 7552
* 5 5816
+ 7554 17
+ 5 7555
* 112 7556
= 7557 1
* 17 7551
+ 70 7559
* 112 7555
+ 148 7561
= 7562 1
+ 7182 7559
+ 5814 7561
= 7565 7210
= 7561 1
* 17 7550
+ 7568 69
* 112 7554
+ 7570 348
= 7571 1
+ 7181 69
+ 7199 348
= 7574 7208
refl 7573
law 7576
subst 7575 69 5838 7455 7577
+ 1 348
= 7571 7579
= 7570 1
* 17 5838
* 1 7582
* 5 6526
= 7584 59
= 6526 1
* 5838 17
spec 7320 17 7321
* 69 17
= 6532 6326
refl 7589
law 7591
subst 7590 69 5838 7455 7592
= 1 6532
* 348 1
* 112 70
= 7595 7596
spec 2147 5 2148
spec 7597 17 7598
subst 7594 7589 7582 7599 7592
subst 7586 7589 7587 7593 7600
subst 7586 7587 7180 7588 7601
refl 7583
law 7603
subst 7585 7582 7180 7602 7604
* 7182 5838
spec 7298 5838 7299
* 70 5838
* 148 5816
= 7609 5817
refl 7608
law 7611
subst 7610 70 7182 7306 7612
= 1 7609
spec 7281 5838 7311
subst 7614 7608 7568 7615 7612
subst 7581 7608 7606 7613 7616
subst 7581 7606 7583 7607 7617
subst 7581 7583 7181 7605 7618
refl 7569
law 7620
subst 7580 7568 7181 7619 7621
subst 7572 7573 7197 7578 7622
+ 7554 1
* 112 7624
+ 7570 238
= 7625 7626
spec 6041 7550 6042
spec 7627 5 7628
subst 7567 7569 7197 7623 7629
refl 7564
law 7631
subst 7566 7559 7197 7630 7632
+ 1 7561
= 7562 7634
refl 7560
law 7636
subst 7635 70 7182 7306 7637
subst 7563 7564 7203 7633 7638
spec 6041 1 6042
spec 5190 7551 7640
subst 7558 7560 7203 7639 7641
subst 7558 7203 7184 7220 7642
= 7176 238
= 7175 1
+ 7551 1
+ 7555 5
= 7647 1
+ 7550 13
+ 7554 8
+ 5 7624
= 7650 7651
* 17 5841
+ 7653 8
+ 7653 1
+ 5 7655
= 7654 7656
all 7657
spec 34 7550 883
spec 7658 1 7659
spec 7652 5 7660
+ 7550 8
+ 7554 18
= 7663 7624
refl 7662
law 7665
subst 7664 8 13 5389 7666
+ 7555 1
+ 7554 25
= 7668 7669
+ 7653 5
+ 7671 1
= 7672 7654
all 7673
spec 23 7550 883
spec 7674 5 7675
spec 7670 1 7676
subst 7648 7662 7649 7667 7677
subst 7648 7649 7552 7661 7678
= 7175 13
= 7174 1
* 5 7191
* 17 7194
= 7683 1
+ 5 7550
spec 4481 7550 4482
* 5 7182
+ 5174 7687
* 17 5814
+ 5177 7689
= 7690 1
+ 5 7687
+ 17 7689
= 7693 25
= 7689 1
* 64 17
spec 6139 17 6140
* 59 17
* 69 112
= 7699 6326
refl 7698
law 7701
subst 7700 59 64 7274 7702
= 1 7699
spec 84 17 7284
subst 7704 7698 7687 7705 7702
subst 7695 7698 7696 7703 7706
subst 7695 7696 7550 7697 7707
refl 7692
law 7709
subst 7694 7687 7550 7708 7710
+ 1 7689
= 7690 7712
refl 7688
law 7714
subst 7713 5174 5 5200 7715
subst 7691 7692 7685 7711 7716
spec 5207 7182 5208
subst 7684 7688 7685 7717 7718
subst 7684 7685 7551 7686 7719
= 7174 70
refl 403
law 7722
subst 7721 402 7191 7425 7723
subst 7681 7682 7551 7720 7724
refl 404
law 7726
subst 7680 403 7551 7725 7727
subst 7645 7646 7552 7679 7728
refl 405
law 7730
subst 7644 404 7552 7729 7731
subst 7549 7553 7184 7643 7732
refl 406
law 7734
subst 7548 405 7184 7733 7735
subst 7178 7530 7467 7547 7736
subst 7178 7467 7185 7529 7737
subst 7178 7185 408 7466 7738
gen 7739
gen 7740
gen 7741
mp 412 7172 7742
intro 7743
* 2794 5
* 7122 1
s 7746
= 7745 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
= 58 364
imp 7755 89
all 7756
spec 3119 193 883
spec 220 1 883
mp 220 7758 7759
= 113 127
imp 7761 89
all 7762
imp 7763 89
imp 635 186
imp 2928 7765
spec 6816 17 6817
spec 7766 112 7767
+ 193 5
= 7769 17
spec 421 5 883
+ 6 17
= 7772 1
+ 51 13
+ 168 5
= 1 7775
= 7775 1
+ 51 17
+ 7778 5
= 7779 1
+ 51 18
= 7781 216
refl 6669
law 7783
subst 7782 8 13 5389 7784
+ 7778 1
+ 51 25
= 7786 7787
spec 7229 5 7230
spec 7788 1 7789
subst 7780 6669 7774 7785 7790
= 7775 13
= 168 1
+ 5 51
spec 4481 51 4482
+ 17 51
= 1 7796
= 7796 1
+ 5 0
s 7799
+ 17 0
s 7801
= 7802 193
add0 5
law 7804
refl 7800
law 7806
subst 7803 7799 5 7805 7807
addS 5 0
law 7809
subst 7798 7800 6 7808 7810
refl 7794
law 7812
subst 7797 7794 6 7811 7813
subst 7793 7794 5340 7795 7814
refl 7
law 7816
subst 7792 6 5340 7815 7817
subst 7777 7227 7774 7791 7818
subst 7776 7 7774 7819 7817
+ 216 5
spec 7229 1 7230
spec 7228 5 7822
= 7772 42
= 6 1
+ 1 51
spec 15 1 883
spec 14 51 7827
= 1 7794
= 7794 1
+ 1 0
s 7831
= 7800 193
add0 1
law 7834
refl 7832
law 7836
subst 7833 7831 1 7835 7837
addS 1 0
law 7839
subst 7830 7832 193 7838 7840
refl 7826
law 7842
subst 7829 7826 193 7841 7843
subst 7825 7826 216 7828 7844
refl 7769
law 7846
subst 7824 193 216 7845 7847
subst 7773 7821 7774 7823 7848
subst 7773 7774 7 7820 7849
subst 7773 7 17 883 7850
mp 7770 7771 7851
intro 7852
mp 423 7768 7853
mp 7764 7854 883
mp 4503 7760 7855
* 3282 5
s 7093
= 7857 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
* 2794 1
* 2793 2793
* 2793 7867
s 7868
= 7866 7869
imp 7870 89
all 7871
= 216 2793
imp 7873 89
all 7874
imp 7875 89
spec 346 380 883
= 216 568
imp 7878 89
all 7879
imp 7880 89
imp 229 7881
imp 4683 7882
spec 236 168 883
spec 7883 364 7884
mp 4679 7885 4715
mp 3163 7886 883
mp 7876 7877 7887
* 749 5
s 7076
= 7889 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
* 561 17
* 561 3281
* 7898 7899
+ 7900 5
* 3282 7901
= 7902 7858
imp 7903 89
all 7904
imp 7905 89
* 283 5
* 283 2793
* 7907 7908
+ 7909 1
spec 7895 7910 883
* 2794 7910
* 7122 7909
s 7913
= 7912 7914
spec 7904 7909 883
= 7902 1
* 2794 7909
+ 7918 7866
* 3282 7900
+ 7920 7857
= 7921 1
+ 7918 7869
* 3281 3281
* 3281 7924
s 7925
+ 7920 7926
= 7927 1
* 513 7909
s 7929
+ 7918 7930
* 3171 7900
s 7932
+ 7920 7933
= 7934 1
+ 2794 513
* 7936 7909
s 7937
+ 3282 3171
* 7939 7900
s 7940
* 1 7900
s 7942
= 7941 7943
= 1 7092
= 7092 1
+ 283 168
* 7947 512
s 7948
+ 561 283
* 7950 519
s 7951
= 7952 1
+ 2793 513
s 7954
= 1 7939
+ 3282 1
+ 3281 1
s 7958
= 7957 7959
spec 11 2793 883
spec 7960 513 7961
refl 7936
law 7963
subst 7956 7936 7955 7962 7964
= 7952 193
* 7950 1
+ 571 288
= 7967 7968
+ 563 5
* 7970 1
+ 3914 59
= 7971 7972
all 7973
spec 80 283 883
spec 7974 168 7975
spec 7969 512 7976
refl 7949
law 7978
subst 7966 7948 7954 7977 7979
subst 7953 7955 7936 7965 7980
* 1 519
s 7982
= 7092 7983
+ 283 17
s 7985
= 1 7950
addS 283 17
law 7988
refl 7947
law 7990
subst 7987 7947 7986 7989 7991
= 563 193
+ 561 112
= 1 7994
refl 7985
law 7996
subst 7995 7985 127 883 7997
refl 561
law 7999
subst 7993 127 7985 7998 8000
subst 5352 7986 7947 7992 8001
refl 7122
law 8003
subst 7984 561 7947 8002 8004
subst 7946 7949 7936 7981 8005
subst 7945 7122 7936 8006 8004
refl 7938
law 8008
subst 7944 7936 7122 8007 8009
+ 7918 7929
s 8011
+ 7920 7932
s 8013
= 8014 193
= 1 7940
* 7939 1
* 3282 1
* 3171 1
+ 8018 8019
= 8017 8020
+ 749 5
* 8022 1
* 749 1
+ 8024 59
= 8023 8025
all 8026
spec 80 2794 883
spec 8027 513 8028
spec 8021 7909 8029
refl 7937
law 8031
subst 8016 7937 8011 8030 8032
refl 8012
law 8034
subst 8015 8011 7937 8033 8035
addS 7918 7929
law 8037
subst 7935 8012 7938 8036 8038
subst 7935 7938 7914 8010 8039
+ 7920 193
= 7927 8041
= 1 7932
= 7932 1
* 168 7907
* 512 7908
* 8045 8046
* 519 7899
* 1 8048
= 8049 7925
* 283 7898
= 1 8051
= 8051 1
* 168 5
* 283 8054
* 283 17
* 561 8056
= 8057 571
refl 8055
law 8059
subst 8058 8054 512 883 8060
+ 7554 5814
+ 5838 8062
+ 5 8063
= 1 8057
= 8057 1
+ 5 5838
* 5983 8067
* 5323 5821
= 8069 1
+ 8067 8062
+ 5821 1
+ 17 7246
= 8072 8073
spec 5080 5838 5081
spec 8074 8062 8075
* 51 8067
* 112 8067
+ 8077 8078
* 51 5821
* 127 5821
+ 8080 8081
= 8082 1
+ 8067 8078
+ 5821 8081
= 8085 8072
= 8081 1
+ 5814 7554
+ 1 5839
= 7214 8089
spec 15 5814 883
spec 8090 7554 8091
* 112 5838
+ 148 8093
* 127 5816
+ 146 8095
= 8096 1
+ 5814 8093
+ 5839 8095
= 8099 7214
= 8095 1
* 5 348
* 17 5809
= 8103 70
refl 8102
law 8105
subst 8104 348 5816 6231 8106
* 5814 17
* 5839 1
* 17 5686
= 8109 8110
spec 7282 112 7283
spec 8111 17 8112
* 148 17
* 146 112
= 8115 6326
refl 8114
law 8117
subst 8116 148 5814 6567 8118
= 1 8115
* 146 1
* 127 70
= 8121 8122
spec 6542 5 6543
spec 8123 17 8124
subst 8120 8114 8093 8125 8118
subst 8101 8114 8108 8119 8126
subst 8101 8108 8102 8113 8127
subst 8101 8102 7554 8107 8128
refl 8098
law 8130
subst 8100 8093 7554 8129 8131
+ 1 8095
= 8096 8133
refl 8094
law 8135
subst 8134 148 5814 6567 8136
subst 8097 8098 8088 8132 8137
* 127 25
+ 146 5686
= 8139 8140
* 364 8
+ 892 1151
= 8142 8143
all 8144
spec 74 112 883
spec 8145 5 8146
spec 8141 5838 8147
subst 8087 8094 8088 8138 8148
subst 8087 8088 8062 8092 8149
refl 8084
law 8151
subst 8086 8078 8062 8150 8152
+ 1 8081
= 8082 8154
= 8080 1
* 51 5838
+ 5648 8157
+ 4694 6613
= 8159 1
+ 5 8157
+ 17 6613
= 8162 25
spec 56 5838 883
refl 8161
law 8165
subst 8163 8157 5838 8164 8166
+ 1 6613
= 8159 8168
refl 8158
law 8170
subst 8169 5648 5 6627 8171
subst 8160 8161 8067 8167 8172
spec 6634 5838 6640
subst 8156 8158 8067 8173 8174
refl 8079
law 8176
subst 8155 8077 8067 8175 8177
subst 8083 8084 8071 8153 8178
spec 6735 8067 6736
subst 8070 8079 8071 8179 8180
subst 8070 8071 8064 8076 8181
* 5983 8054
* 5323 8056
= 8184 6733
= 8056 1
* 7778 5
* 5983 17
= 8188 1
+ 5648 69
+ 4694 348
= 8191 1
+ 5 69
+ 17 348
= 8194 25
refl 8193
law 8196
subst 8195 69 5838 7455 8197
= 8191 7579
refl 8190
law 8200
subst 8199 5648 5 6627 8201
subst 8192 8193 8067 8198 8202
= 6714 6717
spec 5344 17 5345
spec 8204 5 8205
subst 8189 8190 8067 8203 8206
= 8056 7182
= 283 1
spec 2728 51 2729
= 1 6185
= 6185 1
= 6190 193
add0 17
law 8214
refl 7802
law 8216
subst 8213 7801 17 8215 8217
addS 17 0
law 8219
subst 8212 7802 168 8218 8220
refl 7796
law 8222
subst 8211 7796 168 8221 8223
subst 8209 7796 7778 8210 8224
refl 8054
law 8226
subst 8208 168 7778 8225 8227
subst 8186 8187 8067 8207 8228
refl 8183
law 8230
subst 8185 8054 8067 8229 8231
* 1 8056
= 8057 8233
subst 8234 283 5983 6203 8060
subst 8066 8183 8068 8232 8235
subst 8066 8068 8064 8182 8236
subst 8065 8055 8064 8237 8060
+ 5 5814
* 7778 8239
+ 17 5839
* 5983 8241
= 8242 1
+ 5838 7554
+ 8239 8244
+ 5816 7653
+ 8241 8246
= 8247 1
+ 5814 8244
+ 5 8249
+ 5839 8246
+ 17 8251
= 8252 25
= 8251 1
+ 5838 8088
+ 5839 7653
+ 5816 8256
= 8257 7246
refl 8255
law 8259
subst 8258 8088 8062 8092 8260
+ 5839 7246
+ 5816 7214
= 8262 8263
+ 5954 8
+ 5954 1
+ 5 8266
= 8265 8267
all 8268
spec 34 5814 883
spec 8269 5838 8270
spec 8264 7554 8271
subst 8254 8255 8063 8261 8272
refl 8250
law 8274
subst 8253 8249 8063 8273 8275
+ 8241 1
+ 17 7214
= 8277 8278
spec 5080 5814 5081
spec 8279 8244 8280
subst 8248 8250 8064 8276 8281
* 51 8239
* 17 8239
+ 8283 8284
* 51 8241
* 112 8241
+ 8286 8287
= 8288 1
+ 8239 8284
+ 8241 8287
= 8291 8277
= 8287 1
+ 69 7689
* 112 5839
+ 348 8295
= 8296 1
+ 5838 7689
+ 5816 8295
= 8299 7246
= 8295 1
* 5838 112
spec 7320 112 7321
* 348 127
= 8304 5678
refl 7699
law 8306
subst 8305 69 5838 7455 8307
= 1 8304
spec 7597 112 7598
subst 8309 7699 7689 8310 8307
subst 8301 7699 8302 8308 8311
subst 8301 8302 7554 8303 8312
refl 8298
law 8314
subst 8300 7689 7554 8313 8315
+ 1 8295
= 8296 8317
refl 8294
law 8319
subst 8318 69 5838 7455 8320
subst 8297 8298 8244 8316 8321
* 112 25
+ 348 238
= 8323 8324
spec 6041 5 6042
spec 8325 5814 8326
subst 8293 8294 8244 8322 8327
refl 8290
law 8329
subst 8292 8284 8244 8328 8330
+ 1 8287
= 8288 8332
= 8286 1
+ 5648 7357
* 51 5839
+ 4694 8336
= 8337 1
+ 5 7357
+ 17 8336
= 8340 25
spec 56 5814 883
refl 8339
law 8343
subst 8341 7357 5814 8342 8344
+ 1 8336
= 8337 8346
refl 8335
law 8348
subst 8347 5648 5 6627 8349
subst 8338 8339 8239 8345 8350
spec 6634 5814 6640
subst 8334 8335 8239 8351 8352
refl 8285
law 8354
subst 8333 8283 8239 8353 8355
subst 8289 8290 8245 8331 8356
spec 8204 8239 8205
subst 8243 8285 8245 8357 8358
subst 8243 8245 8064 8282 8359
* 7778 7907
* 5983 7898
= 8362 6714
= 7898 1
* 5983 5
* 5323 17
= 8366 1
+ 5648 148
+ 4694 146
= 8369 1
+ 5 148
+ 17 146
= 8372 25
refl 8371
law 8374
subst 8373 148 5814 6567 8375
+ 1 146
= 8369 8377
refl 8368
law 8379
subst 8378 5648 5 6627 8380
subst 8370 8371 8239 8376 8381
spec 6735 5 6736
subst 8367 8368 8239 8382 8383
= 7898 7182
refl 7907
law 8386
subst 8385 283 5983 6203 8387
subst 8364 8365 8239 8384 8388
refl 8361
law 8390
subst 8363 7907 8239 8389 8391
* 1 7898
= 8051 8393
refl 8045
law 8395
subst 8394 168 7778 8225 8396
subst 8053 8361 8240 8392 8397
subst 8053 8240 8064 8360 8398
subst 8053 8064 8055 8238 8399
subst 8053 8055 2793 8061 8400
subst 8052 8045 2793 8401 8396
* 3281 1
= 8403 7925
= 1 8048
= 8048 1
* 512 283
* 8407 2793
* 519 561
* 8409 3281
* 1 3281
= 8410 8411
* 519 1
= 8413 7982
spec 66 512 883
spec 8414 283 8415
refl 8408
law 8417
subst 8412 8407 2793 8416 8418
= 1 8410
* 8409 1
* 519 571
= 8421 8422
* 690 5
* 8424 1
* 690 59
= 8425 8426
all 8427
spec 86 512 883
spec 8428 283 8429
spec 8423 2793 8430
subst 8420 8408 8046 8431 8418
subst 8406 8408 7867 8419 8432
refl 8046
law 8434
subst 8405 8046 7867 8433 8435
refl 7868
law 8437
subst 8404 7867 8046 8436 8438
subst 8050 2793 8045 8402 8439
* 7898 1
* 3171 8441
* 8051 8413
= 8442 8443
* 4797 59
* 568 1733
= 8445 8446
all 8447
* 3910 59
* 2368 70
= 8449 8450
all 8451
all 8452
spec 354 168 883
spec 8453 512 8454
spec 8448 7907 8455
spec 8444 7908 8456
subst 8044 8047 7868 8440 8457
refl 7929
law 8459
subst 8043 7929 7868 8458 8460
refl 7923
law 8462
subst 8042 7868 7929 8461 8463
subst 7928 7931 7914 8040 8464
+ 7920 1
= 7921 8466
refl 7919
law 8468
subst 8467 7866 7869 883 8469
subst 7922 7923 7914 8465 8470
+ 7900 1
* 3282 8472
+ 7920 8018
= 8473 8474
* 749 8
+ 7889 8024
= 8476 8477
all 8478
spec 74 2794 883
spec 8479 7909 8480
spec 8475 1 8481
subst 7917 7919 7914 8471 8482
mp 7915 7916 8483
intro 8484
mp 7906 7911 8485
intro 8486
mp 7897 883 8487
intro 8488
gen 8489
mp 7872 7888 8490
intro 8491
dne 8492
mp 7865 883 8493
intro 8494
gen 8495
mp 7757 7856 8496
intro 8497
dne 8498
mp 7754 883 8499
intro 8500
gen 8501
mp 378 883 8502
intro 8503
dne 8504
intro 8505
intro 8506
intro 8507
intro 8508
gen 8509
gen 8510
gen 8511
gen 8512
mp 401 7744 8513
intro 8514
* 5809 69
= 8516 1
* 112 83
* 112 69
* 127 8519
= 8520 1
* 112 6138
* 146 148
= 1 8523
spec 8123 70 8124
refl 350
law 8526
subst 8524 350 8522 8525 8527
= 8520 5686
= 8519 1
* 17 148
= 1 8531
= 8531 1
= 8531 70
refl 6138
law 8535
subst 8534 70 7182 7306 8536
subst 8533 7687 7550 7708 8537
subst 8532 6138 7550 8538 8536
* 17 64
= 8093 1
* 1 69
= 8102 59
refl 8542
law 8544
subst 8543 69 5838 7455 8545
* 7182 5
spec 7298 5 7299
* 70 5
= 8114 7182
refl 8549
law 8551
subst 8550 70 7182 7306 8552
= 1 8114
spec 7281 5 7311
subst 8554 8549 8540 8555 8552
subst 8541 8549 8547 8553 8556
subst 8541 8547 8542 8548 8557
subst 8541 8542 7550 8546 8558
= 8519 238
refl 83
law 8561
subst 8560 59 64 7274 8562
subst 8530 8540 7550 8559 8563
subst 8530 7550 6138 8539 8564
refl 8518
law 8566
subst 8529 83 6138 8565 8567
subst 8521 8522 350 8528 8568
spec 6541 59 6544
subst 8517 8518 350 8569 8570
gen 8571
gen 8572
gen 8573
gen 8574
mp 355 8515 8575
intro 8576
spec 337 1 883
mp 229 8578 883
* 168 1
* 17 7179
s 8581
= 8580 8582
imp 8583 89
all 8584
imp 8585 89
s 59
* 6 8587
= 8588 341
spec 8584 8587 883
s 64
* 193 8591
* 1 1
* 1 8593
s 8594
= 8592 8595
subst 1997 5 193 883 2108
s 6
* 6 5
s 8599
* 8598 8600
= 8601 1
+ 8593 8594
+ 8593 8603
+ 8593 8604
+ 1 8605
+ 1 8606
+ 1 8607
+ 51 8608
+ 51 8609
* 193 193
* 193 8611
s 8612
* 6 6
* 6 8614
s 8615
= 1 8616
= 8616 1
+ 8609 51
+ 339 340
+ 339 8620
+ 339 8621
+ 5 8622
+ 5 8623
+ 5 8624
+ 51 8625
+ 8626 51
= 8627 1
+ 8608 51
+ 51 8629
+ 8625 51
+ 51 8631
= 8632 216
= 8631 1
+ 51 8607
+ 1 8635
spec 6670 8607 6672
+ 8607 51
+ 1 8638
+ 8624 51
+ 5 8640
= 8641 8
= 8640 1
+ 51 8606
+ 1 8644
spec 6670 8606 6672
+ 8606 51
+ 1 8647
+ 8623 51
+ 5 8649
= 8650 8
= 8649 1
+ 51 8605
+ 1 8653
spec 6670 8605 6672
+ 8605 51
+ 1 8656
+ 8622 51
+ 5 8658
= 8659 8
= 8658 1
+ 51 8604
+ 8593 8662
+ 339 216
+ 339 1
+ 51 8665
= 8664 8666
+ 7179 8
+ 7179 1
+ 5 8669
= 8668 8670
all 8671
spec 34 8593 883
spec 8672 51 8673
spec 8667 8604 8674
+ 8604 51
+ 8593 8676
+ 8621 51
+ 339 8678
= 8679 8665
= 8678 1
+ 51 8603
+ 8593 8682
spec 8667 8603 8674
+ 8603 51
+ 8593 8685
+ 8620 51
+ 339 8687
= 8688 8665
= 8687 1
+ 51 8594
+ 8593 8691
spec 8667 8594 8674
+ 8594 51
+ 8593 8694
+ 340 51
+ 339 8696
= 8697 8665
+ 340 1
+ 1 340
= 8699 8700
spec 15 8594 883
spec 8701 51 8702
refl 8695
law 8704
subst 8698 8694 8691 8703 8705
+ 8620 1
+ 339 8699
= 8707 8708
+ 7179 5
+ 8710 1
= 8711 8668
all 8712
spec 23 8593 883
spec 8713 8594 8714
spec 8709 51 8715
subst 8690 8695 8692 8706 8716
subst 8690 8692 8682 8693 8717
refl 8686
law 8719
subst 8689 8685 8682 8718 8720
+ 8621 1
+ 339 8707
= 8722 8723
spec 8713 8603 8714
spec 8724 51 8725
subst 8681 8686 8683 8721 8726
subst 8681 8683 8662 8684 8727
refl 8677
law 8729
subst 8680 8676 8662 8728 8730
+ 8622 1
+ 339 8722
= 8732 8733
spec 8713 8604 8714
spec 8734 51 8735
subst 8661 8677 8663 8731 8736
subst 8661 8663 8653 8675 8737
refl 8657
law 8739
subst 8660 8656 8653 8738 8740
+ 8623 1
+ 5 8732
= 8742 8743
spec 22 8605 5123
spec 8744 51 8745
subst 8652 8657 8654 8741 8746
subst 8652 8654 8644 8655 8747
refl 8648
law 8749
subst 8651 8647 8644 8748 8750
+ 8624 1
+ 5 8742
= 8752 8753
spec 22 8606 5123
spec 8754 51 8755
subst 8643 8648 8645 8751 8756
subst 8643 8645 8635 8646 8757
refl 8639
law 8759
subst 8642 8638 8635 8758 8760
+ 8625 1
+ 5 8752
= 8762 8763
spec 22 8607 5123
spec 8764 51 8765
subst 8634 8639 8636 8761 8766
subst 8634 8636 8609 8637 8767
refl 8630
law 8769
subst 8633 8629 8609 8768 8770
+ 8626 1
+ 51 8762
= 8772 8773
spec 7229 8608 7230
spec 8774 51 8775
subst 8628 8630 8610 8771 8776
s 8609
= 1 8627
+ 8609 0
s 8780
+ 8626 0
s 8782
= 8783 193
add0 8609
law 8785
refl 8781
law 8787
subst 8784 8780 8609 8786 8788
addS 8609 0
law 8790
subst 8628 8781 8778 8789 8791
refl 8619
law 8793
subst 8779 8619 8778 8792 8794
= 8616 193
= 8615 1
+ 1 8593
+ 1 8798
+ 51 8799
* 216 8800
+ 5 339
+ 5 8802
+ 51 8803
* 5340 8804
= 8805 1
+ 1 8604
+ 8800 8807
+ 5 8621
+ 8804 8809
= 8810 1
+ 8799 8807
+ 51 8812
+ 8803 8809
+ 51 8814
= 8815 216
= 8814 1
+ 8798 8807
+ 1 8818
+ 8802 8809
+ 5 8820
= 8821 8
= 8820 1
+ 8593 8807
+ 1 8824
+ 339 8809
+ 5 8826
= 8827 8
+ 339 8
+ 5 8665
= 8829 8830
spec 8672 1 8673
spec 8831 8604 8832
refl 8825
law 8834
subst 8828 8824 8606 8833 8835
+ 8802 1
= 8837 8830
spec 22 8593 5123
spec 8838 8807 8839
subst 8823 8825 8607 8836 8840
refl 8819
law 8842
subst 8822 8818 8607 8841 8843
+ 8803 1
+ 5 8837
= 8845 8846
spec 22 8798 5123
spec 8847 8807 8848
subst 8817 8819 8608 8844 8849
refl 8813
law 8851
subst 8816 8812 8608 8850 8852
+ 8804 1
+ 51 8845
= 8854 8855
spec 7229 8799 7230
spec 8856 8807 8857
subst 8811 8813 8609 8853 8858
* 51 8800
* 1 8800
+ 8860 8861
* 51 8804
* 5 8804
+ 8863 8864
= 8865 1
+ 8800 8861
+ 8804 8864
= 8868 8854
= 8864 1
* 1 8799
+ 52 8871
* 5 8803
+ 5174 8873
= 8874 1
+ 1 8871
+ 5 8873
= 8877 8
= 8873 1
* 1 8798
+ 8593 8880
* 5 8802
+ 339 8882
= 8883 8665
* 5 8
+ 339 59
= 8885 8886
spec 73 1 5228
spec 8887 8593 8888
refl 8881
law 8890
subst 8884 8880 8603 8889 8891
spec 8887 8798 8888
subst 8879 8881 8604 8892 8893
refl 8876
law 8895
subst 8878 8871 8604 8894 8896
+ 1 8873
= 8874 8898
refl 8872
law 8900
subst 8899 52 1 5236 8901
subst 8875 8876 8807 8897 8902
spec 5243 8799 5244
subst 8870 8872 8807 8903 8904
refl 8867
law 8906
subst 8869 8861 8807 8905 8907
+ 1 8864
= 8865 8909
= 8863 1
* 51 8799
+ 7354 8912
* 51 8803
+ 7354 8914
= 8915 1
+ 51 8912
+ 51 8914
= 8918 216
= 8914 1
* 51 8798
+ 55 8921
* 51 8802
+ 5648 8923
= 8924 1
+ 1 8921
+ 5 8923
= 8927 8
= 8923 1
* 51 8593
+ 55 8930
* 51 339
+ 5648 8932
= 8933 1
+ 1 8930
+ 5 8932
= 8936 8
spec 56 8593 883
refl 8935
law 8939
subst 8937 8930 8593 8938 8940
+ 1 8932
= 8933 8942
refl 8931
law 8944
subst 8943 55 1 5744 8945
subst 8934 8935 8798 8941 8946
spec 6638 1 6639
spec 6637 8593 8948
subst 8929 8931 8798 8947 8949
refl 8926
law 8951
subst 8928 8921 8798 8950 8952
+ 1 8923
= 8924 8954
refl 8922
law 8956
subst 8955 55 1 5744 8957
subst 8925 8926 8799 8953 8958
spec 6637 8798 8948
subst 8920 8922 8799 8959 8960
refl 8917
law 8962
subst 8919 8912 8799 8961 8963
+ 1 8914
= 8915 8965
refl 8913
law 8967
subst 8966 7354 51 7369 8968
subst 8916 8917 8800 8964 8969
spec 7376 8799 7377
subst 8911 8913 8800 8970 8971
refl 8862
law 8973
subst 8910 8860 8800 8972 8974
subst 8866 8867 8808 8908 8975
spec 5344 1 5345
spec 5343 8800 8977
subst 8806 8862 8808 8976 8978
subst 8806 8808 8609 8859 8979
* 216 8611
* 5340 8614
= 8982 5341
= 8614 1
* 216 216
* 5340 5340
= 8986 1
+ 216 8798
spec 7228 8798 7822
* 1 216
+ 7374 8990
* 51 5340
* 5 5340
+ 8992 8993
= 8994 1
+ 216 8990
+ 5340 8993
= 8997 7227
= 8993 1
+ 52 8593
+ 5174 339
+ 1 339
= 9001 9002
refl 9000
law 9004
subst 9003 52 1 5236 9005
spec 5243 1 5244
subst 8999 9000 8798 9006 9007
refl 8996
law 9009
subst 8998 8990 8798 9008 9010
+ 1 8993
= 8994 9012
= 8992 1
+ 7354 5648
= 9015 1
+ 51 55
+ 51 5648
= 9018 216
refl 9017
law 9020
subst 9019 55 1 5744 9021
+ 1 5648
= 9015 9023
refl 7375
law 9025
subst 9024 7354 51 7369 9026
subst 9016 9017 216 9022 9027
spec 7376 1 7377
subst 9014 7375 216 9028 9029
refl 8991
law 9031
subst 9013 7374 216 9030 9032
subst 8995 8996 8988 9011 9033
spec 5343 216 8977
subst 8987 8991 8988 9034 9035
subst 8987 8988 8800 8989 9036
* 216 193
* 5340 6
= 9039 5341
refl 9038
law 9041
subst 9040 193 216 7845 9042
* 1 6
= 8614 9044
refl 8611
law 9046
subst 9045 193 216 7845 9047
subst 8984 9038 8985 9043 9048
subst 8984 8985 8800 9037 9049
refl 8981
law 9051
subst 8983 8611 8800 9050 9052
* 1 8614
= 8615 9054
refl 8612
law 9056
subst 9055 193 216 7845 9057
subst 8797 8981 8801 9053 9058
subst 8797 8801 8609 8980 9059
refl 8613
law 9061
subst 8796 8612 8609 9060 9062
subst 8618 8778 8619 8795 9063
subst 8618 8619 8610 8777 9064
subst 8617 8613 8610 9065 9062
+ 51 216
+ 51 8798
* 9067 9068
+ 51 5340
+ 51 8802
* 9070 9071
= 9072 1
+ 1 8807
+ 51 9074
+ 9068 9075
+ 5 8809
+ 51 9077
+ 9071 9078
= 9079 1
+ 8798 9075
+ 51 9081
+ 8802 9078
+ 51 9083
= 9084 216
= 9083 1
+ 8593 9075
+ 1 9087
+ 339 9078
+ 5 9089
= 9090 8
= 9089 1
+ 8593 9074
+ 51 9093
+ 339 9077
+ 51 9095
= 9096 216
= 9095 1
spec 8831 8807 8832
subst 9098 8825 8607 8836 9099
refl 9094
law 9101
subst 9097 9093 8607 9100 9102
spec 8667 9074 8674
subst 9092 9094 8635 9103 9104
refl 9088
law 9106
subst 9091 9087 8635 9105 9107
spec 8838 9075 8839
subst 9086 9088 8636 9108 9109
subst 9086 8636 8609 8637 9110
refl 9082
law 9112
subst 9085 9081 8609 9111 9113
+ 9071 1
+ 51 8837
= 9115 9116
spec 7229 8798 7230
spec 9117 9075 9118
subst 9080 9082 8610 9114 9119
* 51 9068
* 216 9068
+ 9121 9122
* 51 9071
* 5340 9071
+ 9124 9125
= 9126 1
+ 9068 9122
+ 9071 9125
= 9129 9115
= 9125 1
+ 1 8603
+ 9068 9132
+ 5 8620
+ 9071 9134
= 9135 1
+ 8798 9132
+ 51 9137
+ 8802 9134
+ 51 9139
= 9140 216
= 9139 1
+ 8593 9132
+ 1 9143
+ 339 9134
+ 5 9145
= 9146 8
spec 8831 8603 8832
refl 9144
law 9149
subst 9147 9143 8807 9148 9150
spec 8838 9132 8839
subst 9142 9144 9074 9151 9152
refl 9138
law 9154
subst 9141 9137 9074 9153 9155
spec 9117 9132 9118
subst 9136 9138 9075 9156 9157
* 1 9068
+ 9121 9159
* 5 9071
+ 9124 9161
= 9162 1
+ 9068 9159
+ 9071 9161
= 9165 9115
= 9161 1
+ 52 8880
+ 5174 8882
= 9169 1
+ 1 8880
+ 5 8882
= 9172 8
refl 9171
law 9174
subst 9173 8880 8603 8889 9175
+ 1 8882
= 9169 9177
refl 9168
law 9179
subst 9178 52 1 5236 9180
subst 9170 9171 9132 9176 9181
spec 5243 8798 5244
subst 9167 9168 9132 9182 9183
refl 9164
law 9185
subst 9166 9159 9132 9184 9186
+ 1 9161
= 9162 9188
= 9124 1
+ 7354 8921
+ 7354 8923
= 9192 1
+ 51 8921
+ 51 8923
= 9195 216
refl 9194
law 9197
subst 9196 8921 8798 8950 9198
= 9192 8954
refl 9191
law 9201
subst 9200 7354 51 7369 9202
subst 9193 9194 9068 9199 9203
spec 7376 8798 7377
subst 9190 9191 9068 9204 9205
refl 9160
law 9207
subst 9189 9121 9068 9206 9208
subst 9163 9164 9133 9187 9209
spec 5343 9068 8977
subst 9131 9160 9133 9210 9211
subst 9131 9133 9075 9158 9212
refl 9128
law 9214
subst 9130 9122 9075 9213 9215
+ 1 9125
= 9126 9217
refl 9123
law 9219
subst 9218 9121 9068 9206 9220
subst 9127 9128 9076 9216 9221
* 9070 1
+ 55 5341
= 9223 9224
spec 5344 216 5345
spec 9225 9068 9226
subst 9073 9123 9076 9222 9227
subst 9073 9076 8610 9120 9228
* 193 1
s 9230
* 9067 9231
* 9070 8600
= 9233 9223
= 8600 1
+ 8798 51
+ 8802 51
= 9237 1
+ 51 8593
+ 1 9239
spec 6670 8593 6672
+ 8593 51
+ 1 9242
+ 339 51
+ 5 9244
= 9245 8
= 8665 9002
spec 15 8593 883
spec 9247 51 9248
refl 9243
law 9250
subst 9246 9242 9239 9249 9251
spec 8838 51 8839
subst 9238 9243 9240 9252 9253
subst 9238 9240 9068 9241 9254
s 8798
= 1 9237
+ 8798 0
s 9258
+ 8802 0
s 9260
= 9261 193
add0 8798
law 9263
refl 9259
law 9265
subst 9262 9258 8798 9264 9266
addS 8798 0
law 9268
subst 9238 9259 9256 9267 9269
refl 9236
law 9271
subst 9257 9236 9256 9270 9272
= 8600 193
= 8599 1
* 216 1
* 5340 5
= 9277 1
+ 55 8593
+ 5648 339
= 9280 9002
refl 9279
law 9282
subst 9281 55 1 5744 9283
spec 5343 1 8977
subst 9278 9279 8798 9284 9285
= 8599 64
refl 9230
law 9288
subst 9287 193 216 7845 9289
subst 9275 9276 8798 9286 9290
refl 9231
law 9292
subst 9274 9230 8798 9291 9293
subst 9235 9256 9236 9273 9294
subst 9235 9236 9068 9255 9295
refl 9232
law 9297
subst 9234 9231 9068 9296 9298
* 1 8600
= 8601 9300
s 193
= 8598 1
+ 216 51
+ 5340 51
= 9305 1
+ 51 7826
+ 51 7794
= 9308 216
refl 9307
law 9310
subst 9309 7826 216 7828 9311
spec 7228 51 7822
subst 9306 9307 9067 9312 9313
s 216
= 1 9305
+ 216 0
s 9317
+ 5340 0
s 9319
= 9320 193
add0 216
law 9322
refl 9318
law 9324
subst 9321 9317 216 9323 9325
addS 216 0
law 9327
subst 9306 9318 9315 9326 9328
refl 9304
law 9330
subst 9316 9304 9315 9329 9331
= 8598 193
refl 9302
law 9334
subst 9333 193 216 7845 9335
subst 9303 9315 9304 9332 9336
subst 9303 9304 9067 9314 9337
* 9302 9231
refl 9339
law 9340
subst 9301 9302 9067 9338 9341
subst 8602 9232 9069 9299 9342
subst 8602 9069 8610 9229 9343
subst 8602 8610 8613 9066 9344
subst 8596 193 5 8597 9345
mp 8589 8590 9346
intro 9347
mp 8586 883 9348
intro 9349
gen 9350
mp 196 8579 9351
intro 9352
dne 9353
intro 9354
gen 9355
mp 347 8577 9356
intro 9357
spec 198 1 883
imp 1091 89
imp 229 9360
spec 189 0 883
spec 9361 1 9362
mp 229 9363 883
subst 3918 1 0 883 4042
mp 1091 9364 9365
intro 9366
mp 192 9359 9367
intro 9368
gen 9369
mp 338 9358 9370
intro 9371
imp 316 89
all 9373
= 3707 17
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 616 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
* 193 5
spec 300 9385 883
spec 9384 17 9386
imp 624 89
all 9388
imp 9389 89
spec 9388 1 883
imp 3714 624
* 381 1
+ 9393 5
= 9394 512
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 2577 9399
imp 9400 89
imp 9401 2981
all 9402
= 309 519
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 307 9408
imp 9409 89
= 519 318
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 307 9415
imp 9416 89
imp 9410 9417
all 9418
all 9419
spec 329 112 883
spec 9420 17 9421
spec 9403 5 9422
spec 9392 1 9423
mp 316 9424 883
mp 325 9391 9425
intro 9426
mp 9390 883 9427
intro 9428
gen 9429
mp 9374 9387 9430
intro 9431
dne 9432
gen 9433
gen 9434
gen 9435
mp 336 9372 9436
intro 9437
mp 315 883 3849
intro 9439
dne 9440
mp 307 883 9441
mp 313 883 883
intro 9443
intro 9444
mp 315 883 9445
intro 9446
dne 9447
spec 464 1 883
= 364 1
= 1 3862
subst 9451 309 127 883 3873
subst 9450 309 318 3874 9452
mp 319 9449 9453
intro 9454
mp 466 883 9455
intro 9456
gen 9457
mp 312 9448 9458
intro 9459
dne 9460
mp 322 9442 9461
intro 9462
intro 9463
gen 9464
gen 9465
gen 9466
gen 9467
mp 330 9438 9468
intro 9469
= 289 168
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 287 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 299 9480
all 9481
= 7 168
imp 9483 89
all 9484
imp 9485 89
+ 8580 5
= 9487 0
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9486 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
ind 299
+ 58 0
= 9499 0
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 220 9504
imp 9505 89
spec 9495 0 883
mp 220 883 7759
* 193 0
+ 9509 0
= 9510 0
spec 9501 0 883
* 6 0
+ 9513 0
= 9514 1
mul0 193
law 9516
add0 9509
law 9518
subst 9515 9509 0 9517 9519
mp 9511 9512 9520
intro 9521
mp 9503 9508 9522
intro 9523
mp 9506 9507 9524
intro 9525
mp 9497 9498 9526
+ 571 5
= 9528 283
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 6839 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
mp 293 883 883
intro 9539
intro 9540
mp 295 883 9541
intro 9542
dne 9543
+ 3914 5
= 9545 561
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 6934 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
= 6 283
imp 9556 89
s 168
+ 9558 1
= 9559 561
imp 9560 89
all 9561
imp 9562 89
+ 571 168
= 9564 283
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 9563 9569
imp 9570 89
spec 9553 6 883
imp 7793 89
+ 987 1
= 9574 5
imp 9575 89
all 9576
imp 9577 89
imp 9573 9578
imp 3006 9579
spec 210 6 883
spec 9580 283 9581
mp 2949 9582 883
mp 9557 9583 883
mp 9563 883 9584
+ 288 6
= 9586 168
spec 9566 1 883
+ 568 168
= 9589 1
s 289
s 3896
= 9592 193
refl 9591
law 9594
subst 9593 289 17 883 9595
addS 288 5
law 9597
subst 9590 9591 168 9596 9598
mp 9587 9588 9599
intro 9600
mp 9568 9585 9601
intro 9602
mp 9571 9572 9603
intro 9604
mp 9555 883 9605
intro 9606
+ 571 0
= 9608 283
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 4683 9613
imp 9614 89
spec 9553 0 883
spec 220 112 883
mp 4683 883 9617
* 283 193
+ 9619 0
= 9620 168
spec 9610 193 883
+ 4348 0
= 9623 1
+ 288 283
= 4188 1
+ 64 1
+ 64 168
= 9627 9628
= 1 561
= 1 168
refl 6
law 9632
subst 9631 6 283 883 9633
refl 283
law 9635
subst 9630 283 6 9634 9636
+ 58 6
refl 9638
law 9639
subst 9629 6 283 9637 9640
subst 9626 9586 168 9599 9641
mulS 283 1
law 9643
add0 9619
law 9645
subst 9624 9619 9625 9644 9646
subst 9624 9625 168 9642 9647
mp 9621 9622 9648
intro 9649
mp 9612 9618 9650
intro 9651
mp 9615 9616 9652
intro 9653
mp 9555 883 9654
intro 9655
mp 9557 9607 9656
intro 9657
dne 9658
mp 9555 883 9659
intro 9660
gen 9661
mp 292 9544 9662
intro 9663
dne 9664
intro 9665
mp 295 883 4077
intro 9667
dne 9668
mp 287 9666 9669
mp 9538 883 9670
intro 9671
gen 9672
mp 298 883 9673
intro 9674
dne 9675
intro 9676
gen 9677
mp 9482 9527 9678
gen 9679
mp 301 9470 9680
intro 9681
= 8 283
imp 9683 89
all 9684
imp 9685 89
imp 9686 268
imp 229 9687
all 9688
imp 9689 272
imp 9690 89
imp 9691 89
imp 229 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 280 9697
all 9698
= 8 0
imp 9700 89
all 9701
imp 9702 89
imp 9703 268
imp 229 9704
all 9705
imp 9706 200
imp 9707 89
imp 9708 89
imp 229 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
ind 280
= 59 168
imp 9716 89
all 9717
imp 9718 89
imp 9703 9719
imp 229 9720
all 9721
imp 102 89
imp 9722 9723
imp 9724 89
imp 9725 89
imp 220 9726
imp 9727 89
spec 9712 193 883
= 216 0
imp 9730 89
all 9731
imp 9732 89
spec 181 0 883
imp 108 229
imp 225 9735
all 9736
spec 125 51 883
spec 9737 1 9738
spec 9736 0 9739
mp 229 9740 883
mp 9703 9741 883
mp 9733 9734 9742
intro 9743
dne 9744
intro 9745
intro 9746
gen 9747
mp 9722 883 9748
mp 102 9749 3689
intro 9750
mp 9725 9508 9751
intro 9752
mp 9728 9729 9753
intro 9754
mp 9714 9715 9755
= 8 561
imp 9757 89
all 9758
imp 9759 89
imp 9760 268
imp 229 9761
all 9762
imp 635 89
imp 9763 9764
imp 9765 89
imp 9766 89
imp 229 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
* 5 168
= 216 9773
imp 9774 89
all 9775
imp 9776 89
* 17 283
= 59 9778
imp 9779 89
all 9780
imp 9781 89
imp 9686 9782
imp 229 9783
all 9784
= 113 9773
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9785 9790
imp 9791 89
imp 9792 89
imp 9777 9793
imp 9794 89
spec 9770 9044 883
= 216 168
imp 9797 89
all 9798
imp 9799 89
spec 236 1 883
spec 235 6 9801
mp 229 9802 883
spec 220 5 883
mp 9800 9803 9804
mp 9777 883 9805
imp 9631 89
= 70 112
imp 9808 89
all 9809
imp 9810 89
= 70 148
imp 9812 89
all 9813
imp 9814 89
imp 9811 9815
spec 249 1 883
spec 248 5 9817
spec 9816 168 9818
imp 363 416
imp 229 9820
spec 9821 1 883
mp 229 9822 883
spec 251 17 7057
spec 209 168 4455
mp 9686 9825 883
mp 9807 9826 883
mp 287 9824 9827
mp 264 9823 9828
mp 268 9819 9829
mp 9782 883 9830
intro 9831
= 64 9773
spec 9780 5 883
= 7182 9778
subst 3918 1 168 883 4042
* 1 283
= 288 9837
spec 66 168 883
spec 9838 5 9839
subst 9835 168 1 9836 9840
mp 9833 9834 9841
intro 9842
mp 9782 883 9843
intro 9844
mp 9807 9832 9845
intro 9846
dne 9847
intro 9848
intro 9849
gen 9850
mp 9785 883 9851
= 8 9773
imp 9853 89
all 9854
imp 9855 89
spec 2720 1 2721
spec 4622 9044 9857
mp 121 9858 883
spec 259 1 883
spec 258 6 9860
mp 9800 9861 9804
mp 9856 9859 9862
mp 9789 9852 9863
intro 9864
mp 9792 9806 9865
intro 9866
mp 9795 9796 9867
intro 9868
intro 9869
mp 121 883 883
intro 9871
intro 9872
mp 273 883 9873
intro 9874
dne 9875
mp 121 9870 9876
intro 9877
mp 271 883 883
intro 9879
intro 9880
mp 273 883 9881
intro 9882
dne 9883
mp 271 9878 9884
intro 9885
mp 274 883 883
intro 9887
intro 9888
mp 276 883 9889
intro 9890
dne 9891
mp 274 9886 9892
intro 9893
mp 276 883 2906
intro 9895
dne 9896
mp 229 9894 9897
intro 9898
mp 277 9899 883
mp 9772 883 9900
intro 9901
gen 9902
mp 279 883 9903
intro 9904
dne 9905
intro 9906
gen 9907
mp 9699 9756 9908
gen 9909
mp 282 9682 9910
intro 9911
+ 5177 1
= 9913 69
imp 9914 89
all 9915
imp 9916 89
= 25 5177
imp 9918 89
all 9919
imp 9920 89
= 113 6028
imp 9922 89
all 9923
imp 9924 89
+ 6028 1
= 9926 5
imp 9927 89
all 9928
imp 9929 89
imp 9930 121
imp 9925 9931
spec 4623 5174 4624
spec 9932 59 9933
= 5 5174
spec 4462 5174 4463
= 1 5177
refl 5174
law 9938
subst 9937 5174 5 5200 9939
mp 9935 9936 9940
mp 9921 9934 9941
= 9926 148
imp 9943 89
all 9944
imp 9945 89
imp 229 9946
imp 6865 9947
= 147 965
imp 9949 89
all 9950
imp 9951 89
imp 108 9952
imp 4675 9953
all 9954
= 970 112
imp 9956 89
all 9957
imp 9958 89
+ 1062 1
= 9960 148
imp 9961 89
all 9962
imp 9963 89
imp 108 9964
imp 9959 9965
all 9966
all 9967
spec 157 5 883
spec 9968 5 9969
spec 9955 51 9970
spec 9948 1 9971
mp 2941 9972 2943
mp 229 9973 883
mp 9917 9942 9974
intro 9975
gen 9976
gen 9977
mp 260 9912 9978
intro 9979
+ 7796 1
= 9981 7794
imp 9982 89
all 9983
imp 9984 89
= 5906 18
imp 9986 89
all 9987
imp 9988 89
imp 9989 4620
all 9990
spec 166 5 883
spec 9991 1 9992
spec 164 51 9993
= 169 7794
imp 9995 89
all 9996
imp 9997 89
= 9981 168
imp 9999 89
all 10000
imp 10001 89
+ 6185 1
= 10003 283
imp 10004 89
all 10005
imp 10006 89
= 10003 5
imp 10008 89
all 10009
imp 10010 89
imp 3006 10011
imp 10007 10012
+ 5353 1
= 10014 17
imp 10015 89
all 10016
imp 10017 89
= 10014 5
imp 10019 89
all 10020
imp 10021 89
imp 108 10022
imp 10018 10023
all 10024
spec 125 7794 883
spec 10025 6 10026
spec 10013 7826 10027
= 7794 6
imp 7798 10011
spec 110 7794 883
spec 10030 6 10031
subst 9631 6 5340 7815 9633
subst 7798 5340 6 10033 7795
mp 10029 10032 10034
mp 10002 10028 10035
= 7 7794
imp 10037 89
all 10038
imp 10039 89
= 665 168
imp 10041 89
all 10042
imp 10043 89
imp 186 3006
imp 10044 10045
spec 3019 193 3020
spec 10046 7826 10047
mp 173 10048 883
= 193 7826
imp 7825 186
spec 110 193 883
spec 10051 7826 10052
subst 7829 7826 216 7828 7843
subst 7825 216 7826 10054 7845
mp 10050 10053 10055
mp 10040 10049 10056
mp 9998 10036 10057
mp 9985 9994 10058
intro 10059
gen 10060
gen 10061
mp 253 9980 10062
intro 10063
= 5686 348
imp 10065 89
all 10066
imp 10067 89
* 112 64
= 10069 69
spec 10066 64 883
* 127 5838
= 10072 1
* 238 5
* 965 17
= 10075 7182
refl 10074
law 10077
subst 10076 238 17 883 10078
= 1 10075
spec 6542 1 6543
spec 2146 5 10081
subst 10080 10074 10069 10082 10078
subst 10073 10074 69 10079 10083
mp 10070 10071 10084
intro 10085
mp 10068 883 10086
intro 10087
gen 10088
mp 241 883 10089
intro 10090
dne 10091
intro 10092
gen 10093
gen 10094
gen 10095
mp 250 10064 10096
intro 10097
+ 7354 1
= 10099 69
imp 10100 89
all 10101
imp 10102 89
= 216 7354
imp 10104 89
all 10105
imp 10106 89
= 10099 5
imp 10108 89
all 10109
imp 10110 89
imp 10111 229
imp 10107 10112
spec 9737 7354 9738
spec 10113 59 10114
= 51 7354
= 51 1
imp 10117 229
spec 110 51 883
spec 10118 7354 10119
= 1 7354
refl 7354
law 10122
subst 10121 7354 51 7369 10123
mp 10116 10120 10124
mp 10107 10115 10125
= 10099 148
imp 10127 89
all 10128
imp 10129 89
imp 229 10130
imp 493 10131
= 4695 965
imp 10133 89
all 10134
imp 10135 89
imp 108 10136
imp 359 10137
all 10138
spec 4710 5 4711
spec 10139 51 10140
spec 10132 1 10141
mp 225 10142 883
mp 229 10143 883
mp 10103 10126 10144
intro 10145
intro 10146
gen 10147
gen 10148
mp 237 10098 10149
intro 10150
imp 97 220
spec 175 0 883
spec 10152 1 10153
mp 97 10154 6821
gen 10155
mp 221 10151 10156
intro 10157
spec 3019 1 3020
spec 6815 5 10159
spec 3432 1 3433
mp 108 10161 883
mp 187 10162 883
mp 186 10160 10163
mp 204 10164 883
mp 2997 2998 10165
intro 10166
dne 10167
intro 10168
intro 10169
gen 10170
gen 10171
mp 215 10158 10172
intro 10173
mp 192 9359 883
= 562 112
imp 10176 89
all 10177
imp 10178 89
spec 10177 1 883
+ 561 5
= 10181 1
= 1 133
refl 135
law 10184
subst 10183 135 17 883 10185
subst 4991 17 135 10186 4998
= 10181 128
+ 51 2727
+ 112 193
+ 127 6
= 1 10191
= 10191 1
+ 112 216
+ 127 5340
= 10195 1
+ 51 113
+ 51 2514
= 10198 216
spec 5578 1 5579
refl 10197
law 10201
subst 10199 113 2727 10200 10202
+ 127 216
+ 51 128
= 10204 10205
spec 5590 51 5591
spec 10206 1 10207
subst 10196 10197 10189 10203 10208
= 10191 128
refl 10190
law 10211
subst 10210 193 216 7845 10212
subst 10193 10194 10189 10209 10213
subst 10192 10190 10189 10214 10212
+ 5983 1
+ 5323 5
= 10217 1
+ 5323 1
= 10219 10205
spec 7229 112 7230
spec 10220 1 10221
subst 10218 10197 10189 10203 10222
= 10181 13
refl 665
law 10225
subst 10224 283 5983 6203 10226
subst 10182 10216 10189 10223 10227
subst 10182 10189 10190 10215 10228
subst 10188 193 5 8597 10229
subst 10182 135 17 10187 10230
mp 6810 10180 10231
intro 10232
mp 10179 883 10233
intro 10234
gen 10235
mp 196 10175 10236
intro 10237
dne 10238
mp 6813 883 10239
intro 10240
= 112 1
= 112 113
= 1 6189
refl 7801
law 10245
subst 10244 7801 17 8215 10246
subst 10243 0 1 9365 10247
subst 10242 25 5 883 10248
mp 37 883 10249
intro 10250
dne 10251
mp 6813 883 10252
intro 10253
mp 192 10241 10254
intro 10255
dne 10256
mp 6813 883 10257
intro 10258
gen 10259
mp 107 883 10260
intro 10261
dne 10262
intro 10263
intro 10264
gen 10265
gen 10266
mp 211 10174 10267
intro 10268
imp 186 89
= 8 168
imp 10271 89
all 10272
imp 10273 89
imp 10270 10274
all 10275
imp 206 10276
all 10277
imp 97 89
imp 10279 9703
all 10280
ind 206
mp 97 883 6821
intro 10283
dne 10284
intro 10285
gen 10286
mp 10281 10282 10287
= 25 283
imp 10289 89
all 10290
imp 10291 89
spec 175 1 883
spec 174 17 10293
imp 9764 363
spec 10295 1 883
= 562 6
imp 10297 89
all 10298
imp 10299 89
imp 635 10300
spec 175 17 883
spec 10301 1 10302
mp 121 10303 883
subst 3016 193 5 8597 10304
mp 6813 883 10305
intro 10306
mp 272 10296 10307
mp 264 10294 10308
subst 9760 193 5 8597 10309
mp 10292 883 10310
intro 10311
gen 10312
mp 196 10175 10313
intro 10314
dne 10315
mp 10274 883 10316
intro 10317
spec 97 6 883
subst 9686 0 1 9365 10319
mp 10274 883 10320
intro 10321
mp 192 10318 10322
intro 10323
dne 10324
intro 10325
gen 10326
intro 10327
gen 10328
mp 10278 10288 10329
mp 207 10269 10330
intro 10331
= 193 0
imp 10333 89
= 6 193
imp 10335 89
all 10336
imp 10337 89
imp 10334 10338
imp 198 10339
all 10340
= 0 0
imp 10342 89
= 0 193
imp 10344 89
all 10345
imp 10346 89
imp 10343 10347
ind 198
refl 0
law 10350
mp 10342 883 10351
intro 10352
dne 10353
intro 10354
mp 10348 10349 10355
= 193 193
spec 10336 1 883
refl 193
law 10359
mp 10357 10358 10360
intro 10361
intro 10362
intro 10363
gen 10364
mp 10341 10356 10365
mp 199 10332 10366
intro 10367
mp 186 10160 883
spec 110 1 883
spec 109 5 10370
subst 1997 5 1 883 2108
mp 3918 10371 10372
mp 204 10369 10373
mp 2997 2998 10374
intro 10375
intro 10376
gen 10377
gen 10378
mp 190 10368 10379
intro 10380
nz 1
law 10382
+ 5 193
= 10384 7799
+ 1 6
= 10386 7831
= 6 0
imp 10387 10388
+ 1 168
= 10390 13
= 168 5
imp 10391 10392
all 10393
spec 46 193 883
spec 10394 0 10395
spec 10389 5 10396
+ 17 6
= 10398 1
= 1 7801
refl 7799
law 10401
subst 10400 7799 5 7805 10402
subst 7777 5 7799 10403 883
+ 17 5340
= 10405 1
+ 17 216
= 10407 7787
spec 5431 51 5432
spec 10408 1 10409
subst 10406 6669 7774 7785 10410
= 10398 25
refl 10384
law 10413
subst 10412 193 216 7845 10414
subst 10399 6668 7774 10411 10415
subst 10399 7774 7 7820 10416
subst 10399 7 7799 10404 10417
mp 10385 10397 10418
mp 10333 10383 10419
mp 89 883 10420
intro 10421
gen 10422
mp 179 883 10423
intro 10424
dne 10425
intro 10426
gen 10427
mp 182 10381 10428
intro 10429
spec 10042 1 883
+ 283 5
= 10432 193
= 1 135
refl 25
law 10435
subst 10434 25 5 883 10436
subst 1997 5 25 10437 2108
= 10432 1
+ 51 42
s 25
s 135
= 1 10442
= 10442 1
+ 42 51
+ 5 112
+ 10446 51
= 10447 1
+ 1 7778
spec 6670 17 6672
+ 1 7796
+ 5 6185
= 10452 8
refl 10451
law 10454
subst 10453 7796 7778 8210 10455
+ 10446 1
= 10457 5429
spec 22 17 5123
spec 10458 51 10459
subst 10448 10451 10449 10456 10460
subst 10448 10449 10440 10450 10461
s 42
= 1 10447
+ 42 0
s 10465
+ 10446 0
s 10467
= 10468 193
add0 42
law 10470
refl 10466
law 10472
subst 10469 10465 42 10471 10473
addS 42 0
law 10475
subst 10448 10466 10463 10474 10476
refl 10445
law 10478
subst 10464 10445 10463 10477 10479
= 10442 193
spec 2728 1 2729
refl 10441
law 10483
subst 10481 25 42 10482 10484
subst 10444 10463 10445 10480 10485
subst 10444 10445 10440 10462 10486
subst 10443 10441 10440 10487 10484
+ 5983 5
= 10489 1
+ 51 135
= 10491 216
refl 7787
law 10493
subst 10492 25 42 10482 10494
= 10216 10197
spec 7229 17 7230
spec 10496 1 10497
subst 10490 7787 10440 10495 10498
= 10432 13
refl 169
law 10501
subst 10500 168 7778 8225 10502
subst 10439 7786 10440 10499 10503
subst 10439 10440 10441 10488 10504
subst 10433 25 5 10438 10505
mp 170 10431 10506
intro 10507
mp 10044 883 10508
intro 10509
gen 10510
mp 107 883 10511
intro 10512
dne 10513
intro 10514
gen 10515
gen 10516
mp 176 10430 10517
intro 10518
spec 130 1 883
+ 113 5
= 10521 18
= 5906 113
= 2514 112
imp 10523 10524
= 2338 8
= 2337 5
imp 10526 10527
all 10528
spec 40 113 883
spec 10529 17 10530
spec 10525 5 10531
+ 2514 17
= 10533 1
+ 1 10446
+ 133 5
= 1 10536
= 10536 1
+ 17 127
+ 10539 5
= 10540 1
+ 5 2727
spec 32 112 5447
+ 17 2514
= 10544 25
refl 5429
law 10546
subst 10545 113 2727 10200 10547
+ 10539 1
+ 17 128
= 10549 10550
spec 5080 112 5081
spec 10551 1 10552
subst 10541 5429 10542 10548 10553
subst 10541 10542 10535 10543 10554
= 10536 13
spec 5578 5 5579
refl 159
law 10558
subst 10556 135 10446 10557 10559
subst 10538 10457 10535 10555 10560
subst 10537 159 10535 10561 10559
+ 2727 5
+ 5 127
+ 10564 17
= 10565 1
+ 1 135
+ 5 133
= 10568 8
refl 10567
law 10570
subst 10569 135 10446 10557 10571
+ 10564 1
= 10573 5599
spec 22 112 5123
spec 10574 5 10575
subst 10566 10567 10535 10572 10576
= 10533 42
refl 10521
law 10579
subst 10578 113 2727 10200 10580
subst 10534 10563 10535 10577 10581
subst 10534 10535 159 10562 10582
subst 10534 159 18 883 10583
mp 10522 10532 10584
mp 114 10520 10585
intro 10586
mp 132 883 10587
intro 10588
gen 10589
mp 162 883 10590
intro 10591
dne 10592
intro 10593
gen 10594
gen 10595
gen 10596
mp 167 10519 10597
intro 10598
* 364 112
+ 10600 1
= 10601 146
imp 10602 89
all 10603
imp 10604 89
* 512 127
+ 10606 1
= 10607 10600
imp 10608 89
all 10609
imp 10610 89
+ 5814 5686
+ 10600 10612
= 10613 146
spec 10609 10612 883
+ 5839 64
+ 10606 10616
= 10617 6326
= 1 4960
refl 475
law 10620
subst 10619 475 127 883 10621
subst 3864 127 475 10622 3866
* 4960 5
+ 5839 10624
+ 10606 10625
* 4960 1
= 10626 10627
= 1 2514
refl 113
law 10630
subst 10629 113 17 883 10631
subst 4991 17 113 10632 4998
= 10626 1
+ 5814 5954
+ 5004 10635
+ 64 10636
* 475 113
* 4960 2514
= 1 10639
= 10639 1
+ 5 364
* 10642 2727
+ 17 512
* 10644 10564
= 10645 1
+ 64 5814
+ 5004 5954
+ 10647 10648
+ 5838 5839
* 127 512
+ 5023 10651
+ 10650 10652
= 10653 1
+ 5814 10648
+ 64 10655
+ 5839 10652
+ 5838 10657
= 10658 5857
+ 5839 5050
+ 5023 7214
= 10660 10661
spec 8269 5004 8270
spec 10662 5954 10663
refl 10656
law 10665
subst 10659 10655 10636 10664 10666
+ 10650 1
+ 5838 7214
= 10668 10669
spec 5974 5814 5975
spec 10670 10648 10671
subst 10654 10656 10637 10667 10672
* 5 2727
* 364 2727
+ 10674 10675
* 17 10564
* 512 10564
+ 10677 10678
= 10679 1
+ 10647 10675
+ 10650 10678
= 10682 10668
= 10678 1
+ 1151 10600
+ 5659 10606
= 10686 1
+ 5004 10600
+ 5023 10606
= 10689 5050
spec 5666 112 5667
refl 10688
law 10692
subst 10690 10600 5954 10691 10693
+ 1 10606
= 10686 10695
refl 10685
law 10697
subst 10696 1151 5004 5668 10698
subst 10687 10688 10648 10694 10699
* 512 8
+ 5659 5665
= 10701 10702
* 519 8
+ 836 8413
= 10704 10705
all 10706
spec 74 364 883
spec 10707 1 10708
spec 10703 112 10709
subst 10684 10685 10648 10700 10710
refl 10681
law 10712
subst 10683 10675 10648 10711 10713
+ 1 10678
= 10679 10715
= 10677 1
+ 59 5814
+ 69 5839
= 10719 8089
refl 10718
law 10721
subst 10720 59 64 7274 10722
spec 5191 1 5192
spec 72 112 10724
subst 10717 10718 10647 10723 10725
refl 10676
law 10727
subst 10716 10674 10647 10726 10728
subst 10680 10681 10649 10714 10729
* 10644 1
+ 70 5665
= 10731 10732
* 135 1
+ 238 59
= 10734 10735
all 10736
spec 80 5 883
spec 10737 364 10738
spec 10733 2727 10739
subst 10646 10676 10649 10730 10740
subst 10646 10649 10637 10673 10741
* 10642 113
* 10644 2514
= 10744 10731
refl 10743
law 10746
subst 10745 113 2727 10200 10747
* 1 2514
= 10639 10749
spec 5285 5 5286
refl 10638
law 10752
subst 10750 475 10642 10751 10753
subst 10641 10743 10643 10748 10754
subst 10641 10643 10637 10742 10755
subst 10640 10638 10637 10756 10753
+ 5004 5814
+ 64 10758
+ 5954 10759
+ 5023 5839
+ 5838 10761
+ 10651 10762
= 10763 1
+ 5954 10758
+ 64 10765
+ 10651 10761
+ 5838 10767
= 10768 5857
= 10767 1
+ 5954 5814
+ 5004 10771
+ 10651 5839
+ 5023 10773
= 10774 5050
+ 10651 1
+ 1 10651
= 10776 10777
spec 15 5954 883
spec 10778 5814 10779
refl 10772
law 10781
subst 10775 10771 10635 10780 10782
+ 10651 5050
+ 5023 10776
= 10784 10785
* 364 519
+ 10787 8
+ 10787 1
+ 5 10789
= 10788 10790
all 10791
spec 34 5954 883
spec 10792 5004 10793
spec 10786 5814 10794
subst 10770 10772 10636 10783 10795
refl 10766
law 10797
subst 10769 10765 10636 10796 10798
+ 10651 5857
+ 5838 10776
= 10800 10801
spec 10792 64 10793
spec 10802 10758 10803
subst 10764 10766 10637 10799 10804
* 475 1
+ 5814 10806
+ 5954 10807
+ 10651 10625
= 10809 10776
= 10625 1
+ 64 5004
+ 5814 10812
+ 5838 5023
+ 5839 10814
= 10815 1
+ 5814 5004
+ 64 10817
+ 5839 5023
+ 5838 10819
= 10820 5857
spec 8090 5004 8091
refl 10818
law 10823
subst 10821 10817 10758 10822 10824
+ 5839 5857
= 10826 10669
spec 8269 64 8270
spec 10827 5004 10828
subst 10816 10818 10759 10825 10829
= 10625 7214
= 10624 1
* 10642 1
* 10644 5
= 10834 1
+ 59 1151
+ 69 5659
= 10837 1
+ 64 1151
+ 5838 5659
= 10840 5857
refl 10839
law 10842
subst 10841 1151 5004 5668 10843
= 10837 5672
refl 10836
law 10846
subst 10845 59 64 7274 10847
subst 10838 10839 10812 10844 10848
spec 10733 1 10739
subst 10835 10836 10812 10849 10850
= 10624 64
refl 10806
law 10853
subst 10852 475 10642 10751 10854
subst 10832 10833 10812 10851 10855
refl 10807
law 10857
subst 10831 10806 10812 10856 10858
subst 10811 10813 10759 10830 10859
refl 10808
law 10861
subst 10810 10807 10759 10860 10862
+ 1 10625
= 10626 10864
+ 10600 10807
refl 10866
law 10867
subst 10865 10600 5954 10691 10868
subst 10634 10808 10760 10863 10869
subst 10634 10760 10637 10805 10870
subst 10634 10637 10638 10757 10871
subst 10628 113 17 10633 10872
subst 10618 475 127 10623 10873
mp 10614 10615 10874
intro 10875
mp 10611 883 10876
intro 10877
gen 10878
mp 116 883 10879
intro 10880
dne 10881
mp 10605 883 10882
intro 10883
gen 10884
mp 131 883 10885
intro 10886
dne 10887
intro 10888
intro 10889
gen 10890
gen 10891
gen 10892
gen 10893
mp 158 10599 10894
intro 10895
+ 364 112
+ 10897 1
= 10898 133
imp 10899 89
all 10900
imp 10901 89
+ 512 127
+ 10903 1
= 10904 10897
imp 10905 89
all 10906
imp 10907 89
+ 10897 8
= 10909 133
spec 10906 8 883
+ 10903 18
= 10912 2727
+ 4960 1
= 10912 10914
= 10912 1
+ 112 364
+ 5 10917
+ 1 10918
+ 475 113
+ 4960 2514
= 1 10921
= 10921 1
+ 10642 2727
+ 10644 10564
= 10925 1
+ 1 10917
+ 5 10927
spec 32 10917 5447
+ 364 2727
+ 5 10930
+ 512 10564
+ 17 10932
= 10933 25
= 10932 1
+ 1 10897
+ 5 10903
= 10937 8
spec 5285 112 5286
refl 10936
law 10940
subst 10938 10897 10917 10939 10941
+ 512 8
+ 5 2060
= 10943 10944
+ 519 8
+ 5 2069
= 10946 10947
all 10948
spec 34 364 883
spec 10949 1 10950
spec 10945 112 10951
subst 10935 10936 10927 10942 10952
refl 10931
law 10954
subst 10934 10930 10927 10953 10955
+ 10644 1
+ 17 2060
= 10957 10958
spec 5080 364 5081
spec 10959 2727 10960
subst 10926 10931 10928 10956 10961
subst 10926 10928 10919 10929 10962
+ 10642 113
+ 10644 2514
= 10965 10957
refl 10964
law 10967
subst 10966 113 2727 10200 10968
+ 1 2514
= 10921 10970
refl 10920
law 10972
subst 10971 475 10642 10751 10973
subst 10923 10964 10924 10969 10974
subst 10923 10924 10919 10963 10975
subst 10922 10920 10919 10976 10973
+ 10917 13
+ 127 512
+ 10979 5132
= 10980 1
+ 1 10642
+ 112 10982
+ 5 10644
+ 127 10984
= 10985 1
+ 112 10642
+ 1 10987
+ 127 10644
+ 5 10989
= 10990 8
+ 127 25
= 10992 10550
spec 5590 5 5591
spec 10993 364 10994
refl 10988
law 10996
subst 10991 10987 10918 10995 10997
spec 5600 10642 5601
subst 10986 10988 10919 10998 10999
+ 364 13
+ 112 11001
+ 512 5132
+ 127 11003
= 11004 128
= 11003 1
+ 1 475
+ 5 4960
= 11008 8
refl 11007
law 11010
subst 11009 475 10642 10751 11011
spec 10945 5 10951
subst 11006 11007 10982 11012 11013
refl 11002
law 11015
subst 11005 11001 10982 11014 11016
+ 10979 1
+ 127 2060
= 11018 11019
+ 475 1
= 11021 5587
all 11022
spec 23 112 883
spec 11023 364 11024
spec 11020 13 11025
subst 10981 11002 10983 11017 11026
subst 10981 10983 10919 11000 11027
+ 10917 8
+ 10979 18
= 11030 11018
refl 11029
law 11032
subst 11031 8 13 5389 11033
+ 1 18
= 10912 11035
refl 10909
law 11037
subst 11036 10897 10917 10939 11038
subst 10916 11029 10978 11034 11039
subst 10916 10978 10919 11028 11040
subst 10916 10919 10920 10977 11041
subst 10915 113 17 10633 11042
subst 10913 475 127 10623 11043
mp 10910 10911 11044
intro 11045
mp 10908 883 11046
intro 11047
gen 11048
mp 116 883 11049
intro 11050
dne 11051
mp 10902 883 11052
intro 11053
gen 11054
mp 131 883 11055
intro 11056
dne 11057
intro 11058
intro 11059
gen 11060
gen 11061
gen 11062
gen 11063
mp 145 10896 11064
intro 11065
= 5598 17
spec 9957 8 883
+ 364 18
= 11069 1
= 11069 13
= 1 2337
subst 11072 2514 112 883 2521
refl 112
law 11074
subst 7012 112 2514 11073 11075
+ 1 10564
+ 2337 5
= 1 11078
= 11078 1
+ 2724 5
= 11081 1
+ 5 3898
spec 32 127 5447
+ 17 475
= 11085 25
spec 5354 1 5355
refl 5599
law 11088
subst 11086 128 3898 11087 11089
+ 2724 1
+ 17 970
= 11091 11092
spec 5080 127 5081
spec 11093 1 11094
subst 11082 5599 11083 11090 11095
subst 11082 11083 11077 11084 11096
= 11078 13
spec 5354 5 5355
refl 5906
law 11100
subst 11098 2514 10564 11099 11101
subst 11080 10573 11077 11097 11102
subst 11079 5906 11077 11103 11101
+ 127 13
+ 364 5132
= 11106 1
+ 5 2337
= 11108 8
refl 10970
law 11110
subst 11109 2514 10564 11099 11111
all 10945
spec 34 127 883
spec 11113 1 11114
spec 5589 5 11115
subst 11107 10970 11077 11112 11116
= 11069 970
refl 5598
law 11119
subst 11118 8 13 5389 11120
subst 11070 11105 11077 11117 11121
subst 11070 11077 5906 11104 11122
subst 11071 2514 112 11076 11123
subst 11070 113 17 10633 11124
mp 11067 11068 11125
intro 11126
mp 9959 883 11127
intro 11128
gen 11129
mp 116 883 11130
intro 11131
dne 11132
mp 4620 883 11133
intro 11134
gen 11135
mp 116 883 11136
intro 11137
dne 11138
intro 11139
intro 11140
gen 11141
gen 11142
gen 11143
mp 126 11066 11144
intro 11145
= 7799 1
spec 106 0 883
= 7801 1
subst 11149 5 1 883 7805
mp 11147 11148 11150
intro 11151
intro 11152
gen 11153
gen 11154
mp 111 11146 11155
intro 11156
= 7826 193
spec 100 51 883
= 1 6
subst 11160 193 216 7845 10360
subst 7830 216 193 11161 7828
mp 11158 11159 11162
intro 11163
gen 11164
mp 103 11157 11165
intro 11166
spec 95 1 883
spec 3 1 883
mp 3 11168 11169
intro 11170
gen 11171
mp 98 11167 11172
intro 11173
= 7831 1
spec 90 0 883
mp 11175 11176 7835
intro 11177
gen 11178
mp 93 11174 11179
intro 11180
* 69 193
* 5 193
* 17 11183
= 11182 11184
imp 84 11185
all 11186
* 59 0
* 1 0
* 5 11189
= 11188 11190
ind 84
* 69 0
= 11193 1
* 5 0
* 17 0
= 11196 70
= 1 11195
mul0 1
law 11199
refl 11189
law 11201
subst 11198 11189 0 11200 11202
refl 11195
law 11204
subst 11197 0 11189 11203 11205
= 1 11196
mul0 5
law 11208
subst 11207 11195 0 11209 11205
subst 1091 11195 11190 11206 11210
mul0 59
law 11212
subst 11194 0 11190 11211 11213
mp 11191 11192 11214
* 348 6
= 11216 1
+ 82 69
* 348 5
+ 11219 348
= 11220 1
+ 83 69
+ 8519 348
= 11223 1
+ 59 5
* 17 11225
+ 69 17
* 112 11227
= 11228 238
* 17 6
= 1 11230
mulS 5 1
law 11232
refl 11183
law 11234
subst 11231 11183 11225 11233 11235
refl 11226
law 11237
subst 11229 11225 11183 11236 11238
= 1 11228
+ 69 1
* 112 11241
+ 8519 238
= 11242 11243
spec 6041 59 6042
spec 11244 5 11245
subst 11240 11226 11222 11246 11238
subst 11224 11226 11184 11239 11247
= 11220 7579
refl 11218
law 11250
subst 11249 82 83 883 11251
subst 11221 11222 11184 11248 11252
mulS 69 1
law 11254
subst 11217 11218 11184 11253 11255
intro 11256
gen 11257
mp 11187 11215 11258
gen 11259
gen 11260
mp 87 11181 11261
intro 11262
+ 112 17
* 11264 5
= 11265 1
* 1 18
* 5 11264
= 11268 1
+ 7182 64
+ 5814 5838
= 11271 1
+ 70 64
+ 148 5838
+ 148 1
= 11274 11275
spec 66 1 883
spec 65 5 11277
refl 11273
law 11279
subst 11276 64 59 11278 11280
+ 1 5838
= 11271 11282
spec 65 17 11277
refl 11270
law 11285
subst 11283 7182 70 11284 11286
subst 11272 11273 77 11281 11287
* 5 113
+ 5814 59
= 11289 11290
spec 73 17 5228
spec 11291 5 11292
subst 11269 11270 77 11288 11293
* 11264 1
* 1 11264
= 11295 11296
spec 66 18 883
spec 11297 1 11298
subst 11266 11267 77 11294 11299
gen 11300
gen 11301
gen 11302
mp 81 11263 11303
intro 11304
* 17 10384
* 17 193
+ 69 11307
= 11306 11308
imp 72 11309
all 11310
* 5 7831
+ 59 11195
= 11312 11313
ind 72
* 17 7799
= 11316 1
= 69 1
+ 59 0
+ 69 0
= 11320 11241
refl 11319
law 11322
subst 11321 0 11195 11210 11323
= 1 11320
add0 59
law 11326
subst 11325 11319 59 11327 11323
subst 11318 11319 11313 11324 11328
= 11316 70
refl 11312
law 11331
subst 11330 7831 1 7835 11332
subst 11317 59 11313 11329 11333
mp 11314 11315 11334
* 112 10398
= 11336 1
* 17 9
s 18
* 112 11339
= 11340 1
+ 68 17
* 112 18
+ 11343 112
= 11344 1
+ 71 17
+ 348 148
+ 11347 112
= 11348 1
+ 70 17
+ 69 11350
+ 148 112
+ 348 11352
+ 348 1
= 11353 11354
* 112 6
= 1 11356
mulS 17 1
law 11358
refl 11307
law 11360
subst 11357 11307 11350 11359 11361
refl 11351
law 11363
subst 11355 11350 11307 11362 11364
+ 11347 1
+ 348 11275
= 11366 11367
+ 5809 5
+ 11369 1
+ 5809 8
= 11370 11371
all 11372
spec 23 69 883
spec 11373 70 11374
spec 11368 17 11375
subst 11349 11351 11308 11365 11376
= 11344 2727
refl 11342
law 11379
subst 11378 68 71 883 11380
subst 11345 11346 11308 11377 11381
mulS 17 8
law 11383
subst 11341 11342 11308 11382 11384
= 11336 238
addS 5 1
law 11387
refl 11306
law 11389
subst 11386 10384 9 11388 11390
subst 11337 11338 11308 11385 11391
intro 11392
gen 11393
mp 11311 11335 11394
gen 11395
gen 11396
mp 75 11305 11397
intro 11398
= 11183 9385
imp 65 11400
all 11401
= 11189 48
ind 65
= 11195 1
* 0 5
= 1 11406
spec 49 1 883
refl 48
law 11409
subst 11407 48 0 11408 11410
subst 11405 0 48 11411 11200
mp 11403 11404 11412
= 11230 1
= 11227 1
+ 64 5
* 6 17
= 1 11417
spec 62 1 883
spec 61 5 11419
refl 9385
law 11421
subst 11418 9385 11416 11420 11422
= 11227 42
refl 11225
law 11425
subst 11424 59 64 883 11426
subst 11415 11416 9385 11423 11427
subst 11414 11225 9385 11428 11233
intro 11429
gen 11430
mp 11402 11413 11431
gen 11432
mp 67 11399 11433
intro 11434
* 6 193
+ 11183 193
= 11436 11437
imp 61 11438
all 11439
+ 11189 0
= 9509 11441
ind 61
= 9513 1
+ 11195 0
= 1 11445
add0 11189
law 11447
refl 11441
law 11449
subst 11446 11441 11189 11448 11450
subst 1091 11189 11441 11451 11203
subst 11444 0 11441 11452 9517
mp 11442 11443 11453
* 168 6
= 11455 1
+ 8054 168
= 11457 1
+ 60 6
+ 69 5
+ 11460 168
= 11461 1
+ 60 5
s 11463
+ 11460 17
s 11465
= 11466 1
+ 11225 1
s 11468
+ 11227 5
s 11470
= 11471 1
+ 11225 193
+ 11227 6
= 11474 10386
refl 11473
law 11476
subst 11475 11225 11183 11236 11477
= 1 11474
addS 11225 1
law 11480
subst 11479 11473 11469 11481 11477
subst 11472 11473 11437 11478 11482
= 11466 193
+ 11460 1
+ 11241 5
= 11485 11486
+ 445 1
+ 11354 5
= 11488 11489
all 11490
spec 29 59 883
spec 11491 1 11492
spec 11487 5 11493
refl 11464
law 11495
subst 11484 11463 11468 11494 11496
subst 11467 11469 11437 11483 11497
addS 60 5
law 11499
subst 11462 11464 11437 11498 11500
= 11457 10390
subst 11502 58 60 883 9640
subst 11458 11459 11437 11501 11503
mulS 6 1
law 11505
subst 11456 9638 11437 11504 11506
intro 11507
gen 11508
mp 11440 11454 11509
gen 11510
mp 63 11435 11511
intro 11512
* 51 193
= 11514 193
imp 56 11515
all 11516
* 51 0
= 11518 0
ind 56
mul0 51
law 11521
mp 11519 11520 11522
* 51 6
= 11524 1
+ 55 51
+ 5648 51
= 11527 1
+ 55 0
s 11529
+ 5648 0
s 11531
= 11532 1
s 55
s 5648
= 11535 193
refl 11534
law 11537
subst 11536 55 1 883 11538
= 11532 193
add0 55
law 11541
refl 11530
law 11543
subst 11540 11529 55 11542 11544
subst 11533 11534 193 11539 11545
addS 55 0
law 11547
subst 11528 11530 193 11546 11548
mulS 51 1
law 11550
subst 11525 11526 193 11549 11551
intro 11552
gen 11553
mp 11517 11523 11554
mp 57 11513 11555
intro 11556
= 5174 1
+ 11189 1
+ 11195 5
= 11560 1
= 11560 13
refl 11559
law 11563
subst 11562 11189 0 11200 11564
subst 11561 2 1 11169 11565
mulS 1 0
law 11567
subst 11558 11559 1 11566 11568
gen 11569
mp 54 11557 11570
intro 11571
* 0 193
= 11573 0
imp 49 11574
all 11575
* 0 0
= 11577 0
ind 49
mul0 0
law 11580
mp 11578 11579 11581
* 0 6
= 11583 1
+ 48 0
+ 11406 0
= 11586 1
add0 48
law 11588
subst 11587 48 0 883 11589
mulS 0 1
law 11591
subst 11584 11585 0 11590 11592
intro 11593
gen 11594
mp 11576 11582 11595
mp 50 11572 11596
intro 11597
= 113 25
imp 11599 3895
= 128 8
= 127 5
imp 11601 11602
all 11603
spec 40 17 883
spec 11604 5 11605
spec 11600 1 11606
= 135 1
= 10446 1
spec 14 5 7827
subst 11609 13 8 11610 883
subst 11608 42 8 11611 10482
mp 36 11607 11612
intro 11613
gen 11614
gen 11615
gen 11616
mp 47 11598 11617
intro 11618
+ 17 193
= 11620 10384
imp 11621 37
imp 38 11622
all 11623
= 7799 7831
imp 11625 104
ind 38
subst 11149 7831 1 7835 883
subst 3429 7799 1 11628 10403
intro 11629
mp 11626 11627 11630
= 10441 9
inj 25 8
law 11633
+ 112 6
= 11635 1
subst 11636 10384 9 11388 883
= 1 11635
addS 17 1
law 11639
refl 11620
law 11641
subst 11638 11620 10441 11640 11642
subst 10444 11620 9 11637 11643
mp 11632 11634 11644
mp 36 883 11645
intro 11646
intro 11647
gen 11648
mp 11624 11631 11649
gen 11650
gen 11651
mp 41 11619 11652
intro 11653
+ 112 18
= 11655 1
+ 11264 5
= 11657 1
+ 5132 1
+ 17 112
+ 11660 1
= 11661 5884
spec 5080 17 5081
spec 11662 1 11663
= 11657 13
spec 2728 5 2729
refl 19
law 11667
subst 11665 18 5132 11666 11668
subst 11658 11659 31 11664 11669
= 1 11657
+ 11264 1
= 11672 5883
spec 5908 5 5909
spec 11673 1 11674
subst 11671 19 20 11675 11668
subst 11656 19 31 11670 11676
gen 11677
gen 11678
gen 11679
mp 35 11654 11680
intro 11681
+ 17 13
+ 135 17
= 1 11684
spec 5908 1 5909
spec 5079 5 11686
refl 26
law 11688
subst 11685 26 11683 11687 11689
= 11655 113
refl 20
law 11692
subst 11691 8 13 5389 11693
subst 11656 11683 26 11690 11694
subst 11658 20 26 11695 11675
gen 11696
gen 11697
gen 11698
mp 30 11682 11699
intro 11700
+ 18 193
+ 17 10384
= 11702 11703
imp 21 11704
all 11705
+ 8 0
+ 5 7831
= 11707 11708
ind 21
+ 18 0
= 11711 1
= 18 25
= 1 7799
refl 7831
law 11715
subst 11714 7831 1 7835 11716
refl 8
law 11718
subst 11713 1 7831 11717 11719
add0 8
law 11721
subst 11712 8 11708 11720 11722
mp 11709 11710 11723
+ 11264 6
= 11725 1
s 19
s 11657
= 11728 1
s 20
s 11655
= 11731 1
+ 17 9
+ 112 11339
= 11734 113
= 1 10398
subst 11736 10384 9 11388 10414
refl 11733
law 11738
subst 11735 9 10384 11737 11739
= 1 11734
addS 17 8
law 11742
subst 11741 11733 11730 11743 11739
subst 11732 11733 11703 11740 11744
= 11728 193
refl 11727
law 11747
subst 11746 19 20 883 11748
subst 11729 11730 11703 11745 11749
addS 18 1
law 11751
subst 11726 11727 11703 11750 11752
intro 11753
gen 11754
mp 11706 11724 11755
gen 11756
gen 11757
mp 24 11701 11758
intro 11759
= 10384 7769
imp 14 11761
all 11762
= 7831 2
ind 14
+ 0 5
= 1 11766
refl 2
law 11768
subst 11767 2 1 11169 11769
subst 11147 1 2 11770 7835
mp 11764 11765 11771
= 11339 1
s 13
= 1 7772
spec 11 1 883
spec 10 5 11776
subst 11775 7769 11774 11777 7847
= 11339 193
refl 9
law 11780
subst 11779 8 13 883 11781
subst 11773 11774 7769 11778 11782
subst 10399 9 7769 11783 11388
intro 11784
gen 11785
mp 11763 11772 11786
gen 11787
mp 16 11760 11788
intro 11789
+ 6 193
s 10384
= 11791 11792
imp 10 11793
all 11794
+ 193 0
= 11796 7832
ind 10
+ 6 0
= 11799 1
subst 10335 1 7831 11717 10360
add0 193
law 11802
subst 11800 193 7832 11801 11803
mp 11797 11798 11804
+ 168 6
= 11806 1
s 7
s 7775
= 11809 1
s 9
s 11339
= 11812 193
refl 11811
law 11814
subst 11813 9 10384 11737 11815
= 11809 193
refl 11808
law 11818
subst 11817 7 9 883 11819
subst 11810 11811 11792 11816 11820
addS 6 1
law 11822
subst 11807 11808 11792 11821 11823
intro 11824
gen 11825
mp 11795 11805 11826
gen 11827
mp 12 11790 11828
intro 11829
+ 0 193
= 11831 193
imp 3 11832
all 11833
+ 0 0
= 11835 0
ind 3
add0 0
law 11838
mp 11836 11837 11839
+ 0 6
= 11841 1
s 2
s 11766
= 11844 193
refl 11843
law 11846
subst 11845 2 1 883 11847
addS 0 1
law 11849
subst 11842 11843 193 11848 11850
intro 11851
gen 11852
mp 11834 11840 11853
mp 4 11830 11854"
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
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (n12 + (n5 * n10))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + (n12 + (n5 * n10)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ ((n6 * n12) + (n5 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + ((n6 * n12) + (n5 * n11)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n8 = (n6 * n7)))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n4) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n4) * n3))) + n8)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n9) * n3))) + n11)))) → (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (n12 + (n5 * n10))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + (n12 + (n5 * n10)))))) ∧ ((∃ n13 : Nat, (((Nat.succ ((n6 * n12) + (n5 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n3))) + ((n6 * n12) + (n5 * n11)))))))))))))) → (n8 = (n6 * n7))))))))))))))))) :=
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
