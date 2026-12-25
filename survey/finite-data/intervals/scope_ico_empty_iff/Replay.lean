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
  peanis_table% "v n3
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
+ 3 1
v n1
= 9 10
imp 8 11
= 9 0
imp 13 5
all 14
imp 15 5
z
= 1 17
imp 16 18
imp 19 5
imp 12 20
imp 21 5
imp 18 16
imp 23 20
imp 24 5
imp 22 25
all 26
all 27
all 28"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 2 5
bot
imp 31 32
all 33
imp 34 32
all 35
= 8 6
imp 37 32
all 38
imp 39 32
all 40
= 5 1
= 25 5
imp 43 32
all 44
imp 45 32
imp 42 46
all 47
all 48
v n3
+ 50 1
= 51 17
imp 52 32
all 53
imp 54 32
= 51 5
imp 56 32
all 57
imp 58 32
imp 46 59
imp 55 60
all 61
all 62
all 63
s 17
+ 65 1
= 66 6
imp 67 32
all 68
imp 69 32
imp 46 70
all 71
all 72
= 1 0
imp 74 32
s 1
= 5 76
imp 77 32
all 78
imp 79 32
imp 75 80
all 81
imp 46 32
= 8 17
imp 84 32
all 85
imp 86 32
imp 83 87
all 88
all 89
imp 42 32
= 66 5
imp 92 32
all 93
imp 94 32
imp 91 95
imp 46 96
all 97
all 98
= 25 50
imp 100 32
all 101
imp 102 32
imp 103 84
imp 55 74
imp 105 32
imp 104 106
imp 107 32
imp 108 104
all 109
all 110
all 111
= 7 17
imp 113 32
all 114
imp 115 32
imp 83 116
all 117
all 118
imp 108 105
all 120
all 121
all 122
imp 103 74
imp 74 103
hyp
imp 103 32
= 5 17
= 17 1
imp 129 59
spec 48 5 126
spec 130 17 131
= 51 50
= 1 5
refl 1
law 135
subst 134 1 0 126 136
add0 17
law 138
subst 133 0 1 137 139
+ 50 5
= 1 141
refl 25
law 143
subst 142 25 5 126 144
subst 129 25 17 140 145
mp 128 132 146
intro 147
imp 55 43
imp 124 32
imp 149 150
imp 151 32
v n4
+ 153 1
= 154 50
imp 155 32
all 156
imp 157 32
imp 158 52
= 51 153
imp 160 32
all 161
imp 162 32
imp 163 74
imp 164 32
imp 159 165
imp 166 32
imp 167 159
= 25 153
imp 169 32
all 170
imp 171 32
= 8 50
imp 172 173
= 154 17
imp 175 32
all 176
imp 177 32
imp 178 74
imp 179 32
imp 174 180
imp 181 32
imp 182 174
all 183
spec 111 5 126
spec 184 17 185
spec 168 1 186
mp 152 187 126
s 50
+ 189 1
= 190 17
imp 191 32
all 192
imp 193 32
= 51 189
imp 195 32
all 196
imp 197 32
s 153
= 154 199
imp 200 32
all 201
imp 202 32
+ 199 1
= 204 5
imp 205 32
all 206
imp 207 32
= 154 5
imp 209 32
all 210
imp 211 32
imp 208 212
imp 203 213
v n5
+ 215 1
= 216 17
imp 217 32
all 218
imp 219 32
= 216 5
imp 221 32
all 222
imp 223 32
imp 46 224
imp 220 225
all 226
spec 63 17 126
spec 227 65 228
spec 214 5 229
spec 40 17 126
mp 198 230 231
imp 59 32
= 7 50
imp 234 32
all 235
imp 236 32
imp 233 237
spec 118 5 126
spec 238 17 239
mp 127 240 126
mp 194 232 241
mp 55 188 242
mp 43 148 243
mp 103 126 244
intro 245
mp 103 126 126
intro 247
mp 127 246 248
intro 249
dne 250
intro 251
mp 125 126 252
imp 167 164
imp 182 179
all 255
spec 122 5 126
spec 256 17 257
spec 254 1 258
mp 152 259 126
mp 103 260 126
intro 261
mp 124 253 262
intro 263
intro 264
gen 265
gen 266
gen 267
intro 268
mp 105 126 126
intro 270
intro 271
mp 107 126 272
intro 273
dne 274
mp 55 275 126
intro 276
intro 277
gen 278
gen 279
gen 280
mp 123 269 281
intro 282
imp 134 32
spec 98 1 126
spec 97 5 285
imp 173 32
all 287
imp 288 32
imp 233 289
spec 89 5 126
spec 290 1 291
mp 83 292 126
mp 87 286 293
spec 130 1 131
subst 134 1 5 126 136
mp 42 295 296
mp 46 126 297
intro 298
mp 284 294 299
intro 300
gen 301
gen 302
mp 119 283 303
intro 304
mp 104 126 126
intro 306
intro 307
mp 107 126 308
intro 309
dne 310
mp 103 311 126
intro 312
intro 313
gen 314
gen 315
gen 316
mp 112 305 317
intro 318
spec 81 1 126
mp 75 320 126
= 204 50
imp 322 32
all 323
imp 324 32
spec 323 1 126
+ 199 5
= 327 1
= 1 50
+ 153 17
= 1 330
refl 141
law 332
subst 331 141 17 126 333
refl 17
law 335
subst 329 17 141 334 336
= 327 154
= 1 17
refl 5
law 340
subst 339 5 76 126 341
s 0
+ 1 50
+ 343 344
+ 50 76
+ 153 6
= 1 347
= 347 1
+ 343 1
+ 50 350
+ 343 5
+ 153 352
= 353 1
+ 343 51
+ 153 5
+ 343 356
= 357 350
+ 1 153
= 154 359
spec 15 50 126
spec 360 1 361
refl 355
law 363
subst 358 51 344 362 364
+ 153 350
+ 343 154
= 366 367
+ 215 8
+ 5 216
= 369 370
all 371
spec 29 50 126
spec 372 343 373
spec 368 1 374
subst 354 355 345 365 375
= 347 154
= 6 1
+ 1 343
spec 15 1 126
spec 14 343 380
+ 5 343
= 1 382
= 382 1
+ 1 0
s 385
+ 5 0
s 387
= 388 76
add0 1
law 390
refl 386
law 392
subst 389 385 1 391 393
addS 1 0
law 395
subst 384 386 76 394 396
refl 379
law 398
subst 383 379 76 397 399
subst 378 379 350 381 400
refl 346
law 402
subst 377 76 350 401 403
subst 349 351 345 376 404
subst 348 346 345 405 403
+ 343 50
+ 407 1
+ 343 153
+ 409 5
= 410 1
+ 409 1
= 412 367
+ 352 1
+ 343 8
= 414 415
all 416
spec 23 343 126
spec 417 50 418
spec 413 1 419
subst 411 355 345 365 420
= 327 13
= 199 1
+ 50 343
spec 360 343 361
+ 153 343
= 1 426
= 426 1
+ 50 0
s 429
+ 153 0
s 431
= 432 76
add0 50
law 434
refl 430
law 436
subst 433 429 50 435 437
addS 50 0
law 439
subst 428 430 189 438 440
refl 424
law 442
subst 427 424 189 441 443
subst 423 424 407 425 444
refl 190
law 446
subst 422 189 407 445 447
subst 328 408 345 421 448
subst 328 345 346 406 449
subst 338 76 5 342 450
subst 328 141 17 337 451
mp 191 326 452
intro 453
mp 325 126 454
intro 455
gen 456
mp 79 321 457
intro 458
dne 459
mp 194 126 460
intro 461
= 17 5
= 50 1
= 50 51
= 1 429
+ 17 0
refl 467
law 468
subst 466 467 17 139 469
subst 465 0 1 137 470
subst 464 25 5 126 471
mp 463 126 472
intro 473
dne 474
mp 194 126 475
intro 476
mp 75 462 477
intro 478
dne 479
mp 194 126 480
intro 481
gen 482
mp 45 126 483
intro 484
dne 485
intro 486
intro 487
gen 488
gen 489
mp 99 319 490
intro 491
imp 95 32
= 8 65
imp 494 32
all 495
imp 496 32
imp 493 497
all 498
imp 89 499
all 500
imp 35 32
= 8 0
imp 503 32
all 504
imp 505 32
imp 502 506
all 507
ind 89
spec 35 1 126
mp 35 126 510
intro 511
dne 512
intro 513
gen 514
mp 508 509 515
= 25 189
imp 517 32
all 518
imp 519 32
= 8 199
imp 521 32
all 522
imp 523 32
spec 72 1 126
spec 71 17 525
imp 212 32
= 8 153
imp 528 32
all 529
imp 530 32
imp 527 531
spec 532 1 126
= 204 6
imp 534 32
all 535
imp 536 32
imp 212 537
spec 72 17 126
spec 538 1 539
mp 59 540 126
subst 208 76 5 342 541
mp 194 126 542
intro 543
mp 233 533 544
mp 289 526 545
subst 524 76 5 342 546
mp 520 126 547
intro 548
gen 549
mp 79 321 550
intro 551
dne 552
mp 497 126 553
intro 554
= 8 189
imp 556 32
all 557
imp 558 32
spec 35 6 126
subst 559 0 1 137 560
mp 497 126 561
intro 562
mp 75 555 563
intro 564
dne 565
intro 566
gen 567
intro 568
gen 569
mp 501 516 570
mp 90 492 571
intro 572
= 76 0
imp 574 32
= 6 76
imp 576 32
all 577
imp 578 32
imp 575 579
imp 81 580
all 581
= 0 0
imp 583 32
= 0 76
imp 585 32
all 586
imp 587 32
imp 584 588
ind 81
refl 0
law 591
mp 583 126 592
intro 593
dne 594
intro 595
mp 589 590 596
= 76 76
spec 577 1 126
refl 76
law 600
mp 598 599 601
intro 602
intro 603
intro 604
gen 605
mp 582 597 606
mp 82 573 607
intro 608
= 190 65
imp 610 32
all 611
imp 612 32
spec 611 1 126
+ 189 5
= 615 76
subst 339 5 25 145 341
= 615 1
+ 1 17
+ 343 619
s 25
s 141
= 1 622
= 622 1
+ 619 343
+ 5 50
+ 626 343
= 627 1
+ 343 17
+ 1 629
+ 5 350
= 631 415
spec 29 1 126
spec 28 343 633
spec 632 17 634
+ 17 343
+ 1 636
+ 5 424
= 638 8
= 51 344
spec 15 17 126
spec 640 343 641
refl 637
law 643
subst 639 636 629 642 644
+ 626 1
+ 5 51
= 646 647
spec 23 1 126
spec 22 17 649
spec 648 343 650
subst 628 637 630 645 651
subst 628 630 620 635 652
s 619
= 1 627
+ 619 0
s 656
+ 626 0
s 658
= 659 76
add0 619
law 661
refl 657
law 663
subst 660 656 619 662 664
addS 619 0
law 666
subst 628 657 654 665 667
refl 625
law 669
subst 655 625 654 668 670
= 622 76
spec 640 1 641
refl 621
law 674
subst 672 25 619 673 675
subst 624 654 625 671 676
subst 624 625 620 653 677
subst 623 621 620 678 675
+ 629 1
+ 407 5
= 681 1
+ 343 25
+ 343 141
= 684 350
refl 683
law 686
subst 685 25 619 673 687
= 408 355
spec 417 17 418
spec 689 1 690
subst 682 683 620 688 691
= 615 13
= 189 1
= 1 424
= 424 1
s 467
= 430 76
refl 697
law 699
subst 698 467 17 139 700
addS 17 0
law 702
subst 696 697 65 701 703
refl 636
law 705
subst 695 636 65 704 706
subst 694 636 629 642 707
refl 66
law 709
subst 693 65 629 708 710
subst 618 680 620 692 711
subst 618 620 621 679 712
subst 616 25 5 617 713
mp 67 614 714
intro 715
mp 613 126 716
intro 717
gen 718
mp 45 126 719
intro 720
dne 721
intro 722
gen 723
gen 724
mp 73 609 725
intro 726
= 216 50
imp 728 32
all 729
imp 730 32
+ 153 8
= 732 17
spec 729 8 126
+ 215 18
= 735 1
= 1 356
refl 51
law 738
subst 737 51 17 126 739
subst 329 17 51 740 336
= 735 13
= 1 153
+ 215 17
= 1 744
refl 356
law 746
subst 745 356 50 126 747
refl 50
law 749
subst 743 50 356 748 750
+ 5 153
+ 1 752
+ 356 1
+ 744 5
= 1 755
= 755 1
+ 752 1
+ 17 215
+ 759 5
= 760 1
+ 5 359
+ 50 8
= 763 647
all 764
spec 29 5 126
spec 765 1 766
spec 27 153 767
+ 5 154
+ 215 5
+ 17 770
= 771 25
+ 1 215
= 216 773
spec 15 153 126
spec 774 1 775
refl 769
law 777
subst 772 154 359 776 778
+ 759 1
+ 17 216
= 780 781
+ 141 1
= 783 763
all 784
spec 23 5 126
spec 785 153 786
spec 782 1 787
subst 761 769 762 779 788
subst 761 762 753 768 789
= 755 13
spec 774 5 775
refl 754
law 793
subst 791 356 752 792 794
subst 757 758 753 790 795
subst 756 754 753 796 794
+ 153 13
+ 5 17
+ 215 799
= 800 1
+ 1 356
+ 5 744
= 803 8
refl 802
law 805
subst 804 356 752 792 806
v n6
+ 808 8
+ 808 1
+ 5 810
= 809 811
all 812
spec 29 153 126
spec 813 1 814
spec 371 5 815
subst 801 802 753 807 816
= 735 216
= 25 619
spec 15 5 126
spec 819 1 820
refl 732
law 822
subst 818 8 13 821 823
subst 736 798 753 817 824
subst 736 753 754 797 825
subst 742 356 50 751 826
subst 736 51 17 741 827
mp 733 734 828
intro 829
mp 731 126 830
intro 831
gen 832
mp 54 126 833
intro 834
dne 835
mp 178 126 836
intro 837
gen 838
mp 54 126 839
intro 840
dne 841
intro 842
intro 843
gen 844
gen 845
gen 846
mp 64 727 847
intro 848
= 387 1
spec 44 0 126
= 467 1
add0 5
law 853
subst 852 5 1 126 854
mp 850 851 855
intro 856
intro 857
gen 858
gen 859
mp 49 849 860
intro 861
= 379 76
spec 38 343 126
= 1 6
subst 865 76 350 401 601
subst 384 350 76 866 381
mp 863 864 867
intro 868
gen 869
mp 41 862 870
intro 871
spec 33 1 126
spec 3 1 126
mp 3 873 874
intro 875
gen 876
mp 36 872 877
intro 878
+ 50 18
= 880 1
+ 50 17
+ 882 5
= 883 1
+ 799 1
+ 17 50
+ 886 1
+ 17 51
= 887 888
spec 785 17 786
spec 889 1 890
= 883 13
spec 640 5 641
refl 19
law 894
subst 892 18 799 893 895
subst 884 885 26 891 896
= 1 883
+ 882 1
+ 50 25
= 899 900
= 754 732
all 902
spec 23 17 126
spec 903 5 904
spec 901 1 905
subst 898 19 20 906 895
subst 881 19 26 897 907
gen 908
gen 909
gen 910
mp 30 879 911
intro 912
+ 18 76
+ 5 76
+ 17 915
= 914 916
imp 21 917
all 918
+ 8 0
+ 5 385
= 920 921
ind 21
+ 18 0
= 924 1
= 18 25
= 1 387
refl 385
law 928
subst 927 385 1 391 929
refl 8
law 931
subst 926 1 385 930 932
add0 8
law 934
subst 925 8 921 933 935
mp 922 923 936
+ 882 6
= 938 1
s 19
s 883
= 941 1
s 20
s 880
= 944 1
+ 17 9
s 18
+ 50 947
= 948 51
+ 17 6
= 1 950
addS 5 1
law 952
refl 915
law 954
subst 951 915 9 953 955
refl 946
law 957
subst 949 9 915 956 958
= 1 948
addS 17 8
law 961
subst 960 946 943 962 958
subst 945 946 916 959 963
= 941 76
refl 940
law 966
subst 965 19 20 126 967
subst 942 943 916 964 968
addS 18 1
law 970
subst 939 940 916 969 971
intro 972
gen 973
mp 919 937 974
gen 975
gen 976
mp 24 913 977
intro 978
+ 76 5
= 915 980
imp 14 981
all 982
= 385 2
ind 14
+ 0 5
= 1 986
refl 2
law 988
subst 987 2 1 874 989
subst 850 1 2 990 391
mp 984 985 991
= 950 1
= 947 1
s 13
+ 6 17
= 1 996
spec 11 1 126
spec 10 5 998
refl 980
law 1000
subst 997 980 995 999 1001
= 947 76
refl 9
law 1004
subst 1003 8 13 126 1005
subst 994 995 980 1002 1006
subst 993 9 980 1007 953
intro 1008
gen 1009
mp 983 992 1010
gen 1011
mp 16 979 1012
intro 1013
+ 6 76
s 915
= 1015 1016
imp 10 1017
all 1018
+ 76 0
= 1020 386
ind 10
+ 6 0
= 1023 1
subst 576 1 385 930 601
add0 76
law 1026
subst 1024 76 386 1025 1027
mp 1021 1022 1028
+ 65 6
= 1030 1
s 7
+ 65 5
s 1033
= 1034 1
s 9
s 947
= 1037 76
refl 1036
law 1039
subst 1038 9 915 956 1040
= 1034 76
refl 1032
law 1043
subst 1042 7 9 126 1044
subst 1035 1036 1016 1041 1045
addS 6 1
law 1047
subst 1031 1032 1016 1046 1048
intro 1049
gen 1050
mp 1019 1029 1051
gen 1052
mp 12 1014 1053
intro 1054
+ 0 76
= 1056 76
imp 3 1057
all 1058
+ 0 0
= 1060 0
ind 3
add0 0
law 1063
mp 1061 1062 1064
+ 0 6
= 1066 1
s 2
s 986
= 1069 76
refl 1068
law 1071
subst 1070 2 1 126 1072
addS 0 1
law 1074
subst 1067 1068 76 1073 1075
intro 1076
gen 1077
mp 1059 1065 1078
mp 4 1055 1079"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → ((((n2 = 0) → ((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → (((n2 = 0) → (∃ n3 : Nat, ((n1 + n3) = n0))) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))))))) :=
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
