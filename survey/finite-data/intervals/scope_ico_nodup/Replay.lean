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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
+ 4 10
+ 4 2
= 17 18
= 10 2
imp 19 20
imp 16 21
imp 9 22
all 23
all 24
all 25
all 26"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
imp 166 83
imp 182 158
all 183
all 184
= 96 8
= 20 0
+ 96 20
= 188 11
imp 187 189
imp 186 190
all 191
all 192
all 193
all 194
+ 54 0
= 147 196
all 197
* 1 20
+ 199 0
= 8 200
imp 88 201
all 202
all 203
all 204
v n6
v n5
+ 206 207
= 208 20
+ 111 96
= 210 8
* 206 0
+ 212 111
* 207 0
+ 214 96
+ 213 215
+ 70 8
= 216 217
imp 211 218
imp 209 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
= 21 28
imp 228 88
all 229
all 230
all 231
= 119 97
= 117 112
imp 234 187
+ 207 8
+ 207 0
= 236 237
imp 238 88
all 239
hyp
spec 231 96 241
spec 240 8 242
spec 235 0 243
mp 233 244 241
intro 245
intro 246
intro 247
gen 248
gen 249
gen 250
gen 251
intro 252
= 11 96
imp 254 83
all 255
imp 256 83
imp 257 187
imp 105 258
spec 173 8 241
spec 259 0 260
imp 178 83
spec 184 0 241
spec 183 8 263
+ 119 20
s 265
+ 266 0
= 267 265
imp 268 83
all 269
imp 270 83
spec 143 29 241
+ 188 9
+ 273 0
= 274 265
imp 275 83
all 276
imp 277 83
= 267 273
imp 279 83
all 280
imp 281 83
+ 117 96
s 283
+ 284 0
+ 210 130
= 285 286
imp 287 83
all 288
imp 289 83
+ 286 0
= 291 8
imp 292 83
all 293
imp 294 83
= 285 8
imp 296 83
all 297
imp 298 83
imp 295 299
imp 290 300
+ 207 96
+ 302 111
s 303
+ 304 0
= 305 20
imp 306 83
all 307
imp 308 83
= 305 8
imp 310 83
all 311
imp 312 83
imp 92 313
imp 309 314
all 315
+ 21 147
s 29
spec 109 318 241
spec 316 317 319
spec 301 29 320
+ 318 1
= 322 317
spec 280 1 241
+ 266 1
= 325 0
* 54 8
* 54 20
+ 328 54
+ 327 329
+ 55 330
= 0 273
= 273 0
+ 328 1
+ 327 334
+ 51 335
* 1 8
+ 199 54
+ 337 338
+ 55 339
+ 336 340
+ 335 339
= 342 330
+ 1 54
= 344 54
* 54 96
+ 346 1
+ 328 347
* 1 96
+ 349 54
+ 199 350
+ 348 351
+ 346 54
+ 328 353
= 352 354
+ 51 348
+ 55 351
+ 356 357
+ 55 354
= 358 359
imp 355 360
imp 345 361
* 54 111
+ 363 1
+ 346 364
* 1 111
+ 366 54
+ 349 367
+ 365 368
= 369 8
+ 51 365
+ 55 368
+ 371 372
+ 55 8
= 373 374
imp 370 375
imp 345 376
all 377
= 344 20
* 54 207
+ 380 1
+ 363 381
* 1 207
+ 383 54
+ 366 384
+ 382 385
= 386 8
+ 51 382
+ 55 385
+ 388 389
= 390 217
imp 387 391
imp 379 392
all 393
all 394
* 54 206
+ 396 1
+ 380 397
+ 398 96
= 399 8
+ 51 398
+ 55 96
+ 401 402
= 403 217
imp 400 404
imp 379 405
all 406
all 407
all 408
+ 51 111
+ 410 402
= 411 217
imp 211 412
imp 379 413
all 414
all 415
all 416
all 417
+ 1 207
= 419 20
+ 410 215
= 421 217
imp 211 422
imp 420 423
all 424
all 425
all 426
all 427
all 428
spec 226 1 241
spec 429 54 430
spec 418 335 431
spec 409 339 432
spec 395 54 433
spec 378 330 434
spec 362 0 435
spec 6 54 241
mp 345 436 437
+ 334 338
= 439 329
+ 54 1
= 441 54
+ 347 350
= 443 353
+ 55 347
+ 51 350
+ 445 446
+ 55 353
= 447 448
imp 444 449
imp 442 450
+ 364 367
= 452 8
+ 55 364
+ 51 367
+ 454 455
= 456 374
imp 453 457
imp 442 458
all 459
= 441 20
+ 381 384
= 462 8
+ 55 381
+ 51 384
+ 464 465
= 466 217
imp 463 467
imp 461 468
all 469
all 470
+ 397 96
= 472 8
+ 55 397
+ 51 96
+ 474 475
= 476 217
imp 473 477
imp 461 478
all 479
all 480
all 481
+ 55 111
+ 483 475
= 484 217
imp 211 485
imp 461 486
all 487
all 488
all 489
all 490
+ 54 207
= 492 20
+ 483 215
= 494 217
imp 211 495
imp 493 496
all 497
all 498
all 499
all 500
all 501
spec 226 54 241
spec 502 1 503
spec 491 334 504
spec 482 338 505
spec 471 54 506
spec 460 329 507
spec 451 8 508
spec 3 54 241
mp 442 509 510
+ 55 1
+ 51 54
+ 512 513
+ 55 54
= 514 515
imp 345 516
imp 442 517
= 344 8
= 514 374
imp 519 520
imp 442 521
all 522
= 514 217
imp 519 524
imp 461 525
all 526
all 527
+ 1 96
= 529 8
+ 512 475
= 531 217
imp 530 532
imp 461 533
all 534
all 535
all 536
spec 491 1 504
spec 537 54 538
spec 528 54 539
spec 523 54 540
spec 518 20 541
mp 442 542 510
mp 345 543 437
mp 440 511 544
mp 343 438 545
= 147 340
= 21 336
+ 337 348
= 188 549
= 9 0
+ 549 0
= 273 552
imp 551 553
imp 550 554
= 130 0
= 286 11
imp 556 557
imp 211 558
all 559
+ 207 111
= 561 8
+ 561 20
= 563 11
imp 187 564
imp 562 565
all 566
all 567
spec 194 21 241
spec 568 147 569
spec 560 336 570
spec 555 340 571
= 188 0
+ 337 334
+ 51 574
+ 199 1
+ 327 576
+ 51 577
+ 575 578
+ 574 577
= 580 335
+ 1 1
= 582 1
+ 199 347
+ 349 1
+ 328 585
+ 584 586
= 587 348
+ 51 584
+ 51 586
+ 589 590
= 591 356
imp 588 592
imp 583 593
+ 349 364
+ 366 1
+ 346 596
+ 595 597
= 598 8
+ 51 595
+ 51 597
+ 600 601
+ 51 8
= 602 603
imp 599 604
imp 583 605
all 606
= 582 20
+ 366 381
+ 383 1
+ 363 610
+ 609 611
= 612 8
+ 51 609
+ 51 611
+ 614 615
= 616 217
imp 613 617
imp 608 618
all 619
all 620
+ 383 397
+ 622 96
= 623 8
+ 51 622
+ 625 475
= 626 217
imp 624 627
imp 608 628
all 629
all 630
all 631
+ 410 475
= 633 217
imp 211 634
imp 608 635
all 636
all 637
all 638
all 639
spec 429 1 430
spec 640 574 641
spec 632 577 642
spec 621 1 643
spec 607 335 644
spec 594 0 645
spec 3 1 241
mp 583 646 647
+ 334 576
= 649 334
+ 347 585
= 651 347
+ 51 347
+ 55 585
+ 653 654
= 655 445
imp 652 656
imp 345 657
+ 364 596
= 659 8
+ 51 364
+ 55 596
+ 661 662
= 663 374
imp 660 664
imp 345 665
all 666
+ 381 610
= 668 8
+ 51 381
+ 55 610
+ 670 671
= 672 217
imp 669 673
imp 379 674
all 675
all 676
+ 51 397
+ 678 402
= 679 217
imp 473 680
imp 379 681
all 682
all 683
all 684
spec 418 334 431
spec 685 576 686
spec 677 54 687
spec 667 334 688
spec 658 8 689
mp 345 690 437
+ 51 1
+ 512 692
= 693 512
imp 583 694
imp 442 695
= 582 8
= 693 374
imp 697 698
imp 442 699
all 700
= 693 217
imp 697 702
imp 461 703
all 704
all 705
spec 537 1 538
spec 706 54 707
spec 701 1 708
spec 696 20 709
mp 442 710 510
mp 583 711 647
mp 650 691 712
mp 581 648 713
= 8 578
= 20 575
+ 337 584
= 96 717
+ 717 0
= 188 719
imp 187 720
imp 718 721
= 111 8
= 96 0
= 210 11
imp 724 725
imp 723 726
all 727
= 207 8
+ 207 20
= 730 11
imp 187 731
imp 729 732
all 733
all 734
spec 194 20 241
spec 735 8 736
spec 728 575 737
spec 722 578 738
= 0 717
= 717 0
+ 1 20
spec 6 20 241
+ 1 574
+ 1 584
= 745 5
= 584 0
+ 1 334
+ 1 347
= 749 5
= 347 0
+ 20 1
add0 20
law 753
= 347 2
spec 56 20 241
refl 334
law 757
subst 755 328 20 756 758
subst 751 752 20 754 759
refl 748
law 761
subst 750 334 20 760 762
+ 0 347
= 584 764
spec 52 8 241
refl 574
law 767
subst 765 337 1 766 768
subst 747 748 742 763 769
subst 747 742 20 743 770
refl 744
law 772
subst 746 574 20 771 773
+ 0 584
= 717 775
spec 52 0 241
refl 575
law 778
subst 776 51 1 777 779
subst 741 744 742 774 780
subst 741 742 20 743 781
subst 740 575 20 782 779
mp 716 739 783
+ 337 586
= 0 785
= 785 0
+ 1 8
spec 6 8 241
+ 1 577
+ 1 586
= 791 5
= 586 0
+ 8 1
add0 8
law 795
+ 8 576
+ 20 585
= 798 28
= 585 0
add0 1
law 801
= 585 2
spec 52 20 241
refl 576
law 805
subst 803 199 1 804 806
subst 800 582 1 802 807
refl 797
law 809
subst 799 576 1 808 810
+ 0 585
= 586 812
spec 56 8 241
refl 577
law 815
subst 813 327 8 814 816
subst 793 797 794 811 817
subst 793 794 8 796 818
refl 790
law 820
subst 792 577 8 819 821
+ 0 586
= 785 823
refl 578
law 825
subst 824 51 1 777 826
subst 787 790 788 822 827
subst 787 788 8 789 828
subst 786 578 8 829 826
mp 715 784 830
subst 573 579 336 714 831
mp 548 572 832
+ 54 8
= 834 0
+ 51 339
+ 337 576
+ 55 837
+ 836 838
+ 339 837
= 840 339
+ 199 585
+ 351 842
= 843 351
+ 51 351
+ 55 842
+ 845 846
= 847 357
imp 844 848
imp 345 849
+ 349 596
+ 368 851
= 852 8
+ 51 368
+ 55 851
+ 854 855
= 856 374
imp 853 857
imp 345 858
all 859
+ 366 610
+ 385 861
= 862 8
+ 51 385
+ 55 861
+ 864 865
= 866 217
imp 863 867
imp 379 868
all 869
all 870
* 1 206
+ 872 54
+ 383 873
+ 874 96
= 875 8
+ 51 874
+ 877 402
= 878 217
imp 876 879
imp 379 880
all 881
all 882
all 883
spec 418 339 431
spec 884 837 885
spec 871 54 886
spec 860 339 887
spec 850 0 888
mp 345 889 437
+ 338 576
= 891 338
+ 350 585
= 893 350
+ 51 585
+ 446 895
= 896 446
imp 894 897
imp 583 898
+ 367 596
= 900 8
+ 51 596
+ 455 902
= 903 603
imp 901 904
imp 583 905
all 906
+ 384 610
= 908 8
+ 51 610
+ 465 910
= 911 217
imp 909 912
imp 608 913
all 914
all 915
+ 873 96
= 917 8
+ 51 873
+ 919 475
= 920 217
imp 918 921
imp 608 922
all 923
all 924
all 925
spec 640 338 641
spec 926 576 927
spec 916 1 928
spec 907 338 929
spec 899 8 930
mp 583 931 647
+ 513 692
= 933 513
imp 442 934
imp 583 935
= 441 8
= 933 603
imp 937 938
imp 583 939
all 940
= 933 217
imp 937 942
imp 608 943
all 944
all 945
+ 54 96
= 947 8
+ 513 475
= 949 217
imp 948 950
imp 608 951
all 952
all 953
all 954
spec 640 54 641
spec 955 1 956
spec 946 1 957
spec 941 54 958
spec 936 20 959
mp 583 960 647
mp 442 961 510
mp 892 932 962
mp 841 890 963
= 0 838
= 54 836
+ 337 351
= 54 967
+ 967 0
= 834 969
imp 88 970
imp 968 971
= 54 8
+ 54 20
= 974 11
imp 187 975
imp 973 976
all 977
all 978
spec 194 54 241
spec 979 0 980
spec 978 836 981
spec 972 838 982
= 54 339
= 54 0
+ 337 0
= 54 986
imp 985 987
spec 204 0 241
spec 203 54 989
spec 988 339 990
= 54 338
= 54 200
imp 985 993
+ 349 0
= 8 995
imp 88 996
all 997
spec 204 8 241
spec 998 54 999
spec 994 338 1000
= 54 54
= 54 995
imp 985 1003
+ 366 0
= 8 1005
imp 88 1006
all 1007
spec 204 20 241
spec 1008 54 1009
spec 1004 54 1010
refl 54
law 1012
mp 1002 1011 1013
mp 992 1001 1014
mp 984 991 1015
mp 966 983 1016
+ 327 842
= 0 1018
= 1018 0
add0 0
law 1021
+ 0 837
+ 8 842
= 1024 11
= 842 0
+ 1 576
+ 1 585
= 1028 5
refl 1027
law 1030
subst 1029 576 1 808 1031
= 842 812
refl 837
law 1034
subst 1033 337 1 766 1035
subst 1026 1027 582 1032 1036
subst 1026 582 1 802 1037
refl 1023
law 1039
subst 1025 837 1 1038 1040
+ 0 842
= 1018 1042
spec 56 0 241
refl 838
law 1045
subst 1043 55 0 1044 1046
subst 1020 1023 2 1041 1047
subst 1020 2 0 1022 1048
subst 1019 838 0 1049 1046
mp 965 1017 1050
subst 835 839 340 964 1051
spec 197 0 241
subst 551 196 340 1052 1053
mp 547 833 1054
subst 333 341 331 546 1055
refl 317
law 1057
subst 332 317 331 1056 1058
+ 51 837
+ 331 1060
+ 330 837
= 1062 330
+ 354 842
= 1064 354
+ 51 842
+ 359 1066
= 1067 359
imp 1065 1068
imp 442 1069
+ 363 54
+ 346 1071
+ 1072 851
= 1073 8
+ 55 1072
+ 51 851
+ 1075 1076
= 1077 374
imp 1074 1078
imp 442 1079
all 1080
+ 380 54
+ 363 1082
+ 1083 861
= 1084 8
+ 55 1083
+ 51 861
+ 1086 1087
= 1088 217
imp 1085 1089
imp 461 1090
all 1091
all 1092
+ 396 54
+ 380 1094
+ 1095 96
= 1096 8
+ 55 1095
+ 1098 475
= 1099 217
imp 1097 1100
imp 461 1101
all 1102
all 1103
all 1104
spec 491 330 504
spec 1105 837 1106
spec 1093 54 1107
spec 1081 330 1108
spec 1070 0 1109
mp 442 1110 510
+ 329 576
= 1112 329
+ 353 585
= 1114 353
+ 448 895
= 1116 448
imp 1115 1117
imp 442 1118
+ 1071 596
= 1120 8
+ 55 1071
+ 1122 902
= 1123 374
imp 1121 1124
imp 442 1125
all 1126
+ 1082 610
= 1128 8
+ 55 1082
+ 1130 910
= 1131 217
imp 1129 1132
imp 461 1133
all 1134
all 1135
+ 1094 96
= 1137 8
+ 55 1094
+ 1139 475
= 1140 217
imp 1138 1141
imp 461 1142
all 1143
all 1144
all 1145
spec 491 329 504
spec 1146 576 1147
spec 1136 54 1148
spec 1127 329 1149
spec 1119 8 1150
mp 442 1151 510
+ 515 692
= 1153 515
imp 442 1154
imp 442 1155
= 1153 374
imp 937 1157
imp 442 1158
all 1159
= 1153 217
imp 937 1161
imp 461 1162
all 1163
all 1164
+ 515 475
= 1166 217
imp 948 1167
imp 461 1168
all 1169
all 1170
all 1171
spec 491 54 504
spec 1172 1 1173
spec 1165 54 1174
spec 1160 54 1175
spec 1156 20 1176
mp 442 1177 510
mp 442 1178 510
mp 1113 1152 1179
mp 1063 1111 1180
= 1 1060
= 318 331
+ 327 354
= 266 1184
= 1 0
+ 1184 0
= 325 1187
imp 1186 1188
imp 1185 1189
= 284 8
+ 284 1
= 1192 11
imp 1186 1193
imp 1191 1194
all 1195
= 304 8
+ 304 20
= 1198 11
imp 187 1199
imp 1197 1200
all 1201
all 1202
spec 194 318 241
spec 1203 1 1204
spec 1196 331 1205
spec 1190 1060 1206
= 266 0
+ 54 29
+ 54 265
= 1210 0
+ 55 335
+ 836 1212
+ 339 335
= 1214 330
+ 351 348
= 1216 354
+ 55 348
+ 845 1218
= 1219 359
imp 1217 1220
imp 345 1221
+ 368 365
= 1223 8
+ 55 365
+ 854 1225
= 1226 374
imp 1224 1227
imp 345 1228
all 1229
+ 385 382
= 1231 8
+ 55 382
+ 864 1233
= 1234 217
imp 1232 1235
imp 379 1236
all 1237
all 1238
spec 884 335 885
spec 1239 54 1240
spec 1230 330 1241
spec 1222 0 1242
mp 345 1243 437
+ 338 334
= 1245 329
+ 350 347
= 1247 353
+ 446 445
= 1249 448
imp 1248 1250
imp 345 1251
+ 367 364
= 1253 8
+ 455 454
= 1255 374
imp 1254 1256
imp 345 1257
all 1258
+ 384 381
= 1260 8
+ 465 464
= 1262 217
imp 1261 1263
imp 379 1264
all 1265
all 1266
+ 919 402
= 1268 217
imp 918 1269
imp 379 1270
all 1271
all 1272
all 1273
spec 418 338 431
spec 1274 334 1275
spec 1267 54 1276
spec 1259 329 1277
spec 1252 8 1278
mp 345 1279 437
+ 513 512
= 1281 515
imp 442 1282
imp 345 1283
= 1281 374
imp 937 1285
imp 345 1286
all 1287
= 1281 217
imp 937 1289
imp 379 1290
all 1291
all 1292
+ 513 402
= 1294 217
imp 948 1295
imp 379 1296
all 1297
all 1298
all 1299
spec 418 54 431
spec 1300 1 1301
spec 1293 54 1302
spec 1288 54 1303
spec 1284 20 1304
mp 345 1305 437
mp 442 1306 510
mp 1246 1280 1307
mp 1215 1244 1308
= 29 1212
= 265 0
= 1210 969
imp 1311 1312
imp 968 1313
= 283 0
+ 54 283
= 1316 11
imp 1315 1317
imp 973 1318
all 1319
spec 979 29 980
spec 1320 836 1321
spec 1314 1212 1322
mp 966 1323 1016
+ 55 574
+ 1325 578
+ 55 584
+ 1327 590
= 1328 1218
imp 588 1329
imp 442 1330
+ 55 595
+ 1332 601
= 1333 374
imp 599 1334
imp 442 1335
all 1336
+ 55 609
+ 1338 615
= 1339 217
imp 613 1340
imp 461 1341
all 1342
all 1343
+ 55 622
+ 1345 475
= 1346 217
imp 624 1347
imp 461 1348
all 1349
all 1350
all 1351
spec 491 574 504
spec 1352 577 1353
spec 1344 54 1354
spec 1337 335 1355
spec 1331 0 1356
mp 442 1357 510
mp 581 1358 713
= 28 1325
+ 327 584
= 119 1361
+ 1361 0
= 265 1363
imp 187 1364
imp 1362 1365
= 117 8
= 283 11
imp 724 1368
imp 1367 1369
all 1370
= 302 8
+ 302 20
= 1373 11
imp 187 1374
imp 1372 1375
all 1376
all 1377
spec 194 28 241
spec 1378 8 1379
spec 1371 1325 1380
spec 1366 578 1381
= 119 0
+ 575 838
+ 574 837
= 1385 574
+ 584 842
= 1387 584
+ 589 846
= 1389 1327
imp 1388 1390
imp 345 1391
+ 595 851
= 1393 8
+ 600 855
= 1395 374
imp 1394 1396
imp 345 1397
all 1398
+ 609 861
= 1400 8
+ 614 865
= 1402 217
imp 1401 1403
imp 379 1404
all 1405
all 1406
+ 625 402
= 1408 217
imp 624 1409
imp 379 1410
all 1411
all 1412
all 1413
spec 418 574 431
spec 1414 837 1415
spec 1407 54 1416
spec 1399 574 1417
spec 1392 0 1418
mp 345 1419 437
+ 653 895
= 1421 653
imp 652 1422
imp 583 1423
+ 661 902
= 1425 603
imp 660 1426
imp 583 1427
all 1428
+ 670 910
= 1430 217
imp 669 1431
imp 608 1432
all 1433
all 1434
+ 678 475
= 1436 217
imp 473 1437
imp 608 1438
all 1439
all 1440
all 1441
spec 640 334 641
spec 1442 576 1443
spec 1435 1 1444
spec 1429 334 1445
spec 1424 8 1446
mp 583 1447 647
mp 650 1448 712
mp 1386 1420 1449
= 119 719
imp 88 1451
imp 718 1452
= 117 11
imp 187 1454
imp 723 1455
all 1456
spec 735 0 736
spec 1457 575 1458
spec 1453 838 1459
mp 716 1460 783
mp 965 1461 1050
subst 1383 1384 1325 1450 1462
mp 1360 1382 1463
mp 715 1464 830
subst 1311 1326 1212 1359 1465
mp 1310 1324 1466
subst 1211 1213 331 1309 1467
spec 197 29 241
subst 1208 1209 331 1468 1469
mp 1183 1207 1470
= 1 837
= 1 986
imp 1186 1473
spec 203 1 989
spec 1474 837 1475
= 1 576
= 1 200
imp 1186 1478
spec 998 1 999
spec 1479 576 1480
= 1 1
= 1 995
imp 1186 1483
spec 1008 1 1009
spec 1484 1 1485
refl 1
law 1487
mp 1482 1486 1488
mp 1477 1481 1489
mp 1472 1476 1490
mp 1182 1471 1491
subst 326 1061 331 1181 1492
subst 326 331 317 1059 1493
mp 323 324 1494
intro 1495
mp 282 321 1496
+ 188 0
= 1498 119
imp 1499 83
all 1500
imp 1501 83
+ 210 0
= 1503 117
imp 1504 83
all 1505
imp 1506 83
+ 117 8
= 291 1508
imp 1509 83
all 1510
imp 1511 83
imp 166 1512
imp 1507 1513
+ 561 0
= 1515 302
imp 1516 83
all 1517
imp 1518 83
+ 563 0
+ 302 8
= 1520 1521
imp 1522 83
all 1523
imp 1524 83
imp 92 1525
imp 1519 1526
all 1527
+ 208 0
= 1529 96
imp 1530 83
all 1531
imp 1532 83
+ 208 20
+ 1534 0
= 1535 119
imp 1536 83
all 1537
imp 1538 83
imp 92 1539
imp 1533 1540
all 1541
all 1542
spec 128 21 241
spec 1543 28 1544
spec 1528 147 1545
spec 1514 8 1546
= 1503 8
imp 1548 83
all 1549
imp 1550 83
imp 573 1551
spec 94 21 241
spec 1552 28 1553
mp 228 1554 241
mp 1502 1547 1555
mp 178 1556 241
mp 278 1497 1557
mp 271 272 1558
intro 1559
mp 262 264 1560
mp 92 261 1561
s 96
+ 1563 0
= 1564 8
imp 1565 83
all 1566
imp 1567 83
imp 1568 83
imp 1569 257
spec 184 8 241
spec 1570 0 1571
+ 188 8
s 1573
+ 1574 0
= 1575 1573
imp 1576 83
all 1577
imp 1578 83
spec 143 22 241
+ 119 130
+ 1581 0
= 1582 1573
imp 1583 83
all 1584
imp 1585 83
= 1575 1581
imp 1587 83
all 1588
imp 1589 83
+ 210 20
s 1591
+ 1592 0
+ 117 1563
= 1593 1594
imp 1595 83
all 1596
imp 1597 83
+ 1594 0
= 1599 8
imp 1600 83
all 1601
imp 1602 83
= 1593 8
imp 1604 83
all 1605
imp 1606 83
imp 1603 1607
imp 1598 1608
+ 561 96
s 1610
+ 1611 0
= 1612 20
imp 1613 83
all 1614
imp 1615 83
= 1612 8
imp 1617 83
all 1618
imp 1619 83
imp 92 1620
imp 1616 1621
all 1622
+ 28 9
s 22
spec 109 1625 241
spec 1623 1624 1626
spec 1609 22 1627
+ 1625 1
= 1629 1624
spec 1588 1 241
+ 1574 1
= 1632 0
= 0 1581
= 1581 0
+ 327 338
+ 51 1636
+ 1325 1637
+ 574 1636
= 1639 330
+ 328 350
+ 584 1641
= 1642 354
+ 51 1641
+ 1327 1644
= 1645 359
imp 1643 1646
imp 442 1647
+ 346 367
+ 595 1649
= 1650 8
+ 51 1649
+ 1332 1652
= 1653 374
imp 1651 1654
imp 442 1655
all 1656
+ 363 384
+ 609 1658
= 1659 8
+ 51 1658
+ 1338 1661
= 1662 217
imp 1660 1663
imp 461 1664
all 1665
all 1666
spec 1352 1636 1353
spec 1667 54 1668
spec 1657 330 1669
spec 1648 0 1670
mp 442 1671 510
+ 55 350
+ 653 1673
= 1674 448
imp 444 1675
imp 345 1676
+ 55 367
+ 661 1678
= 1679 374
imp 453 1680
imp 345 1681
all 1682
+ 55 384
+ 670 1684
= 1685 217
imp 463 1686
imp 379 1687
all 1688
all 1689
spec 685 338 686
spec 1690 54 1691
spec 1683 329 1692
spec 1677 8 1693
mp 345 1694 437
mp 440 1695 544
mp 1640 1672 1696
= 9 1637
= 1581 1363
imp 556 1699
imp 1362 1700
= 1563 0
= 1594 11
imp 1702 1703
imp 1367 1704
all 1705
spec 1378 9 1379
spec 1706 1325 1707
spec 1701 1637 1708
mp 1360 1709 1463
= 974 0
+ 836 578
+ 339 577
= 1713 1636
+ 351 586
= 1715 1641
+ 845 590
= 1717 1644
imp 1716 1718
imp 583 1719
+ 368 597
= 1721 8
+ 854 601
= 1723 603
imp 1722 1724
imp 583 1725
all 1726
+ 385 611
= 1728 8
+ 864 615
= 1730 217
imp 1729 1731
imp 608 1732
all 1733
all 1734
+ 877 475
= 1736 217
imp 876 1737
imp 608 1738
all 1739
all 1740
all 1741
spec 640 339 641
spec 1742 577 1743
spec 1735 1 1744
spec 1727 1636 1745
spec 1720 0 1746
mp 583 1747 647
+ 446 654
= 1749 1673
imp 894 1750
imp 345 1751
+ 455 662
= 1753 374
imp 901 1754
imp 345 1755
all 1756
+ 465 671
= 1758 217
imp 909 1759
imp 379 1760
all 1761
all 1762
spec 1274 576 1275
spec 1763 54 1764
spec 1757 338 1765
spec 1752 8 1766
mp 345 1767 437
mp 892 1768 962
mp 1714 1748 1769
= 974 969
imp 187 1771
imp 968 1772
= 947 11
imp 724 1774
imp 973 1775
all 1776
spec 979 8 980
spec 1777 836 1778
spec 1773 578 1779
mp 966 1780 1016
mp 715 1781 830
subst 1711 1712 1637 1770 1782
spec 197 8 241
subst 556 834 1637 1783 1784
mp 1698 1710 1785
subst 1635 1638 331 1697 1786
refl 1624
law 1788
subst 1634 1624 331 1787 1789
= 1625 331
= 1574 1184
= 1632 1187
imp 1186 1793
imp 1792 1794
= 1592 8
+ 1592 1
= 1797 11
imp 1186 1798
imp 1796 1799
all 1800
= 1611 8
+ 1611 20
= 1803 11
imp 187 1804
imp 1802 1805
all 1806
all 1807
spec 194 1625 241
spec 1808 1 1809
spec 1801 331 1810
spec 1795 1060 1811
= 1574 0
+ 54 22
+ 54 1573
= 1815 0
= 22 1212
= 1573 0
= 1815 969
imp 1818 1819
imp 968 1820
= 1591 0
+ 54 1591
= 1823 11
imp 1822 1824
imp 973 1825
all 1826
spec 979 22 980
spec 1827 836 1828
spec 1821 1212 1829
mp 966 1830 1016
+ 336 838
+ 335 837
= 1833 335
+ 348 842
= 1835 348
+ 356 846
= 1837 1218
imp 1836 1838
imp 345 1839
+ 365 851
= 1841 8
+ 371 855
= 1843 374
imp 1842 1844
imp 345 1845
all 1846
+ 382 861
= 1848 8
+ 388 865
= 1850 217
imp 1849 1851
imp 379 1852
all 1853
all 1854
spec 409 837 432
spec 1855 54 1856
spec 1847 335 1857
spec 1840 0 1858
mp 345 1859 437
+ 445 895
= 1861 445
imp 652 1862
imp 442 1863
+ 454 902
= 1865 374
imp 660 1866
imp 442 1867
all 1868
+ 464 910
= 1870 217
imp 669 1871
imp 461 1872
all 1873
all 1874
spec 482 576 505
spec 1875 54 1876
spec 1869 334 1877
spec 1864 8 1878
mp 442 1879 510
mp 650 1880 712
mp 1834 1860 1881
= 1573 552
imp 88 1883
imp 550 1884
= 1591 11
imp 187 1886
imp 211 1887
all 1888
spec 568 0 569
spec 1889 336 1890
spec 1885 838 1891
mp 548 1892 832
mp 965 1893 1050
subst 1818 1832 1212 1882 1894
mp 1817 1831 1895
subst 1816 1213 331 1309 1896
spec 197 22 241
subst 1813 1814 331 1897 1898
mp 1791 1812 1899
mp 1182 1900 1491
subst 1633 1061 331 1181 1901
subst 1633 331 1624 1790 1902
mp 1630 1631 1903
intro 1904
mp 1590 1628 1905
+ 119 0
= 1907 188
imp 1908 83
all 1909
imp 1910 83
= 118 210
imp 1912 83
all 1913
imp 1914 83
+ 210 8
= 1599 1916
imp 1917 83
all 1918
imp 1919 83
imp 1568 1920
imp 1915 1921
+ 302 0
= 1923 561
imp 1924 83
all 1925
imp 1926 83
+ 1373 0
+ 561 8
= 1928 1929
imp 1930 83
all 1931
imp 1932 83
imp 92 1933
imp 1927 1934
all 1935
+ 206 111
+ 1937 0
= 1938 96
imp 1939 83
all 1940
imp 1941 83
+ 1937 20
+ 1943 0
= 1944 119
imp 1945 83
all 1946
imp 1947 83
imp 92 1948
imp 1942 1949
all 1950
all 1951
spec 128 28 241
spec 1952 21 1953
spec 1936 9 1954
spec 1922 0 1955
= 28 21
= 118 8
imp 1958 83
all 1959
imp 1960 83
imp 1383 1961
spec 94 28 241
spec 1962 21 1963
= 0 188
refl 21
law 1966
subst 1965 21 28 241 1967
mp 1957 1964 1968
mp 1911 1956 1969
mp 166 1970 241
mp 1586 1906 1971
mp 1579 1580 1972
intro 1973
mp 182 1572 1974
mp 158 1562 1975
intro 1976
gen 1977
gen 1978
gen 1979
mp 232 253 1980
intro 1981
v n7
* 1983 8
+ 1984 207
* 206 8
+ 1986 111
+ 1985 1987
= 1988 0
* 208 0
+ 1990 210
+ 1983 206
* 1992 8
+ 1993 561
= 1994 0
+ 70 210
* 96 8
+ 1997 561
+ 1997 0
= 1998 1999
refl 1996
law 2001
subst 2000 210 8 241 2002
+ 64 561
= 1994 2004
refl 1991
law 2006
subst 2005 208 20 241 2007
subst 1995 1996 217 2003 2008
* 0 207
* 0 206
+ 96 111
+ 2011 2012
+ 2010 2013
= 0 1994
+ 2010 2011
+ 2016 2012
* 8 206
* 8 1983
+ 2018 2019
+ 2020 0
+ 2019 0
+ 2018 2022
= 2021 2023
* 20 1983
+ 2025 8
+ 2026 0
+ 2025 11
= 2027 2028
all 2029
spec 26 2010 241
spec 2030 2011 2031
spec 2024 2012 2032
+ 2016 210
+ 2020 561
= 2035 2021
+ 0 207
= 237 2037
spec 18 111 241
spec 2038 96 2039
refl 2034
law 2041
subst 2036 210 2012 2040 2042
+ 0 561
= 1994 2044
= 1993 0
+ 207 206
* 2047 0
+ 206 1983
* 2049 8
= 2050 0
+ 214 212
+ 1986 1984
= 2053 0
+ 2010 212
+ 2018 1984
+ 2018 0
= 2056 2057
* 1983 0
* 0 1983
= 2059 2060
spec 66 206 241
spec 2061 0 2062
refl 2055
law 2064
subst 2058 212 2011 2063 2065
+ 0 1984
= 2053 2067
= 212 2011
spec 66 207 241
spec 2069 0 2070
refl 2052
law 2072
subst 2068 214 2010 2071 2073
subst 2054 2055 2016 2066 2074
* 2049 0
+ 212 2059
= 2076 2077
+ 1983 8
* 2079 0
+ 2059 59
= 2080 2081
all 2082
spec 80 207 241
spec 2083 206 2084
spec 2078 0 2085
subst 2051 2052 2016 2075 2086
= 1993 64
+ 1983 0
+ 0 1983
= 2089 2090
spec 18 206 241
spec 2091 207 2092
refl 1990
law 2094
subst 2088 208 2047 2093 2095
subst 2046 2048 2016 2087 2096
subst 2045 1990 2016 2097 2007
subst 1995 2034 2017 2043 2098
subst 1995 2017 2014 2033 2099
subst 2015 1991 2014 2100 2007
+ 2011 111
+ 2010 96
+ 2102 2103
+ 2019 207
+ 2018 111
+ 2105 2106
= 2107 0
+ 2010 2012
+ 2011 2109
+ 2019 2057
= 2111 2023
v n8
* 20 2113
+ 2114 11
+ 2114 0
+ 8 2116
= 2115 2117
all 2118
spec 37 2011 241
spec 2119 2010 2120
spec 2112 2012 2121
+ 111 2103
+ 2011 2123
+ 207 2106
+ 2019 2125
= 2126 2022
= 2125 0
+ 2010 210
+ 2018 561
= 2130 2057
refl 2129
law 2132
subst 2131 210 2012 2040 2133
+ 207 2057
+ 2018 237
= 2135 2136
+ 206 11
+ 206 0
+ 8 2139
= 2138 2140
all 2141
spec 37 111 241
spec 2142 2010 2143
spec 2137 96 2144
subst 2128 2129 2109 2134 2145
refl 2124
law 2147
subst 2127 2123 2109 2146 2148
+ 2105 0
+ 2019 237
= 2150 2151
+ 2114 8
+ 2153 0
= 2154 2115
all 2155
spec 26 2011 241
spec 2156 111 2157
spec 2152 2103 2158
subst 2108 2124 2110 2149 2159
subst 2108 2110 2014 2122 2160
+ 2102 215
+ 2105 1987
= 2163 2150
+ 0 111
= 1987 2165
refl 215
law 2167
subst 2166 214 2010 2071 2168
refl 2162
law 2170
subst 2164 215 2103 2169 2171
+ 0 1987
= 1988 2173
= 1985 2037
refl 213
law 2176
subst 2175 212 2011 2063 2177
refl 216
law 2179
subst 2174 213 2102 2178 2180
subst 1989 2162 2104 2172 2181
subst 1989 2104 2014 2161 2182
subst 1989 2014 1991 2101 2183
subst 1989 1991 217 2009 2184
intro 2185
intro 2186
gen 2187
gen 2188
gen 2189
gen 2190
gen 2191
gen 2192
gen 2193
mp 227 1982 2194
intro 2195
+ 349 8
= 0 2197
= 2197 0
spec 6 0 241
= 2197 16
refl 200
law 2202
subst 2201 199 1 804 2203
subst 2199 5 0 2200 2204
subst 2198 200 0 2205 2203
subst 187 0 200 2206 241
intro 2207
gen 2208
gen 2209
gen 2210
mp 205 2196 2211
intro 2212
+ 0 54
spec 18 0 241
spec 17 54 2215
+ 8 54
= 0 2217
= 2217 0
s 2
s 794
= 2221 147
refl 2220
law 2223
subst 2222 2 0 1022 2224
addS 0 1
law 2226
subst 2219 2220 147 2225 2227
refl 2214
law 2229
subst 2218 2214 147 2228 2230
subst 551 2214 196 2216 2231
gen 2232
mp 198 2213 2233
intro 2234
= 210 0
+ 8 20
+ 20 96
= 2238 28
refl 2237
law 2240
subst 2239 20 0 241 2241
+ 0 96
= 210 2243
refl 188
law 2245
subst 2244 96 8 241 2246
subst 2236 2237 11 2242 2247
intro 2248
intro 2249
gen 2250
gen 2251
gen 2252
gen 2253
mp 195 2235 2254
intro 2255
imp 158 83
spec 180 0 241
spec 179 8 2258
mp 2257 2259 241
mp 166 241 2260
intro 2261
dne 2262
intro 2263
gen 2264
gen 2265
mp 185 2256 2266
intro 2267
= 0 8
imp 2269 83
spec 169 0 241
spec 168 8 2271
imp 105 83
imp 2273 257
spec 160 8 241
spec 2274 0 2275
mp 154 2276 241
mp 158 2272 2277
imp 187 105
spec 94 8 241
spec 2279 0 2280
refl 0
law 2282
subst 2269 0 8 241 2283
mp 88 2281 2284
mp 92 241 2285
intro 2286
mp 2270 2278 2287
intro 2288
gen 2289
gen 2290
mp 181 2268 2291
intro 2292
= 131 20
imp 2294 83
all 2295
imp 2296 83
spec 143 8 241
= 1564 20
imp 2299 83
all 2300
imp 2301 83
imp 92 1568
imp 2302 2303
s 111
+ 2305 0
= 2306 20
imp 2307 83
all 2308
imp 2309 83
= 2306 8
imp 2311 83
all 2312
imp 2313 83
imp 92 2314
imp 2310 2315
all 2316
spec 109 9 241
spec 2317 0 2318
spec 2304 8 2319
imp 187 83
imp 2321 1568
imp 105 2322
spec 169 8 241
spec 2323 0 2324
mp 92 2325 241
mp 162 2326 241
mp 166 2320 2327
mp 158 2328 241
mp 2297 2298 2329
intro 2330
dne 2331
intro 2332
intro 2333
gen 2334
gen 2335
mp 174 2293 2336
intro 2337
spec 152 0 241
mp 146 2339 241
= 2306 96
imp 2341 83
all 2342
imp 2343 83
spec 2342 0 241
+ 2305 8
= 2346 0
= 0 96
= 0 117
refl 119
law 2350
subst 2349 119 20 241 2351
refl 20
law 2353
subst 2348 20 119 2352 2354
= 2346 112
= 0 20
refl 8
law 2358
subst 2357 8 147 241 2359
+ 54 2243
+ 96 147
+ 111 9
= 0 2363
= 2363 0
+ 96 196
+ 111 834
= 2367 0
+ 54 97
+ 111 8
+ 54 2370
= 2371 196
= 112 2165
spec 18 96 241
spec 2373 0 2374
refl 2369
law 2376
subst 2372 97 2243 2375 2377
+ 111 196
+ 54 112
= 2379 2380
+ 207 11
+ 8 237
= 2382 2383
all 2384
spec 37 96 241
spec 2385 54 2386
spec 2381 0 2387
subst 2368 2369 2361 2378 2388
= 2363 112
refl 2362
law 2391
subst 2390 147 196 2232 2392
subst 2365 2366 2361 2389 2393
subst 2364 2362 2361 2394 2392
+ 947 0
+ 54 111
+ 2397 8
= 2398 0
+ 2397 0
= 2400 2380
+ 834 0
+ 54 11
= 2402 2403
all 2404
spec 26 54 241
spec 2405 96 2406
spec 2401 0 2407
subst 2399 2369 2361 2378 2408
= 2346 16
= 2305 0
+ 96 54
spec 2373 54 2374
+ 111 54
= 0 2414
= 2414 0
+ 96 1
s 2417
+ 111 1
s 2419
= 2420 147
add0 96
law 2422
refl 2418
law 2424
subst 2421 2417 96 2423 2425
addS 96 1
law 2427
subst 2416 2418 1563 2426 2428
refl 2412
law 2430
subst 2415 2412 1563 2429 2431
subst 2411 2412 947 2413 2432
refl 1564
law 2434
subst 2410 1563 947 2433 2435
subst 2347 2396 2361 2409 2436
subst 2347 2361 2362 2395 2437
subst 2356 147 8 2360 2438
subst 2347 119 20 2355 2439
mp 2299 2345 2440
intro 2441
mp 2344 241 2442
intro 2443
gen 2444
mp 150 2340 2445
intro 2446
dne 2447
mp 2302 241 2448
intro 2449
= 96 97
subst 2269 0 1 241 2283
= 0 2417
refl 752
law 2454
subst 2453 752 20 754 2455
subst 2451 1 0 2452 2456
subst 724 28 8 241 2457
mp 40 241 2458
intro 2459
dne 2460
mp 2302 241 2461
intro 2462
mp 146 2450 2463
intro 2464
dne 2465
mp 2302 241 2466
intro 2467
gen 2468
mp 91 241 2469
intro 2470
dne 2471
intro 2472
intro 2473
gen 2474
gen 2475
mp 170 2338 2476
intro 2477
= 11 130
imp 2479 83
all 2480
imp 2481 83
imp 182 2482
all 2483
imp 160 2484
all 2485
imp 86 83
= 11 1
imp 2488 83
all 2489
imp 2490 83
imp 2487 2491
all 2492
ind 160
spec 86 0 241
mp 86 241 2495
intro 2496
dne 2497
intro 2498
gen 2499
mp 2493 2494 2500
= 28 1563
imp 2502 83
all 2503
imp 2504 83
= 11 2305
imp 2506 83
all 2507
imp 2508 83
spec 137 0 241
spec 136 20 2510
= 112 8
imp 2512 83
all 2513
imp 2514 83
imp 2515 83
= 11 111
imp 2517 83
all 2518
imp 2519 83
imp 2516 2520
spec 2521 0 241
= 2306 9
imp 2523 83
all 2524
imp 2525 83
imp 2515 2526
spec 137 20 241
spec 2527 0 2528
mp 105 2529 241
subst 2314 147 8 2360 2530
mp 2302 241 2531
intro 2532
mp 2273 2522 2533
mp 257 2511 2534
subst 2509 147 8 2360 2535
mp 2505 241 2536
intro 2537
gen 2538
mp 150 2340 2539
intro 2540
dne 2541
mp 2482 241 2542
intro 2543
= 11 1563
imp 2545 83
all 2546
imp 2547 83
spec 86 9 241
subst 2548 1 0 2452 2549
mp 2482 241 2550
intro 2551
mp 146 2544 2552
intro 2553
dne 2554
intro 2555
gen 2556
intro 2557
gen 2558
mp 2486 2501 2559
mp 161 2478 2560
intro 2561
= 147 1
imp 2563 83
= 9 147
imp 2565 83
all 2566
imp 2567 83
imp 2564 2568
imp 152 2569
all 2570
imp 1482 83
= 1 147
imp 2573 83
all 2574
imp 2575 83
imp 2572 2576
ind 152
mp 1482 241 1488
intro 2579
dne 2580
intro 2581
mp 2577 2578 2582
= 147 147
spec 2566 0 241
refl 147
law 2586
mp 2584 2585 2587
intro 2588
intro 2589
intro 2590
gen 2591
mp 2571 2583 2592
mp 153 2562 2593
intro 2594
nz 0
law 2596
+ 8 147
= 2598 794
+ 0 9
= 2600 2
= 9 1
imp 2601 2602
+ 0 130
= 2604 16
= 130 8
imp 2605 2606
all 2607
spec 49 147 241
spec 2608 1 2609
spec 2603 8 2610
+ 20 9
= 2612 0
+ 130 8
= 2614 0
= 0 752
refl 794
law 2617
subst 2616 794 8 796 2618
subst 2615 8 794 2619 241
+ 54 16
= 0 2614
+ 974 8
= 2623 0
+ 54 21
= 2625 196
= 28 45
spec 18 8 241
spec 2627 0 2628
refl 2403
law 2630
subst 2626 11 16 2629 2631
+ 974 0
+ 54 28
= 2633 2634
spec 2405 8 2406
spec 2635 0 2636
subst 2624 2403 2621 2632 2637
= 2614 16
spec 2627 54 2628
+ 20 54
= 0 2641
= 2641 0
s 752
= 2644 147
refl 2221
law 2646
subst 2645 794 8 796 2647
addS 8 1
law 2649
subst 2643 2221 9 2648 2650
refl 2217
law 2652
subst 2642 2217 9 2651 2653
subst 556 2217 834 2640 2654
refl 10
law 2656
subst 2639 9 834 2655 2657
subst 2615 2402 2621 2638 2658
subst 2622 10 2621 2659 2657
+ 8 196
+ 20 834
= 2662 0
+ 20 196
= 2664 2634
+ 96 11
+ 8 97
= 2666 2667
all 2668
spec 37 8 241
spec 2669 54 2670
spec 2665 0 2671
subst 2663 2403 2621 2632 2672
= 2612 28
refl 2598
law 2675
subst 2674 147 196 2232 2676
subst 2613 2661 2621 2673 2677
subst 2613 2621 10 2660 2678
subst 2613 10 794 2620 2679
mp 2599 2611 2680
mp 2563 2597 2681
mp 83 241 2682
intro 2683
gen 2684
mp 141 241 2685
intro 2686
dne 2687
intro 2688
gen 2689
mp 144 2595 2690
intro 2691
= 1564 130
imp 2693 83
all 2694
imp 2695 83
spec 2694 0 241
+ 1563 8
= 2698 147
= 0 119
refl 28
law 2701
subst 2700 28 8 241 2702
subst 2357 8 28 2703 2359
= 2698 0
+ 54 45
s 28
s 119
= 0 2708
= 2708 0
+ 45 54
+ 8 96
+ 2712 54
= 2713 0
+ 0 974
= 2661 2403
spec 37 0 241
spec 36 54 2717
spec 2716 20 2718
+ 0 2641
+ 8 2412
= 2721 11
= 97 2243
spec 18 20 241
spec 2723 54 2724
refl 2720
law 2726
subst 2722 2641 974 2725 2727
+ 2712 0
= 2729 2667
spec 26 0 241
spec 25 20 2731
spec 2730 54 2732
subst 2714 2720 2715 2728 2733
subst 2714 2715 2706 2719 2734
s 45
= 0 2713
+ 45 1
s 2738
+ 2712 1
s 2740
= 2741 147
add0 45
law 2743
refl 2739
law 2745
subst 2742 2738 45 2744 2746
addS 45 1
law 2748
subst 2714 2739 2736 2747 2749
refl 2711
law 2751
subst 2737 2711 2736 2750 2752
= 2708 147
spec 2723 0 2724
refl 2707
law 2756
subst 2754 28 45 2755 2757
subst 2710 2736 2711 2753 2758
subst 2710 2711 2706 2735 2759
subst 2709 2707 2706 2760 2757
+ 947 8
= 2762 0
+ 54 119
= 2764 196
refl 2634
law 2766
subst 2765 28 45 2755 2767
= 2396 2369
spec 2405 20 2406
spec 2769 0 2770
subst 2763 2634 2706 2768 2771
= 2698 16
= 0 2412
= 2412 0
= 2418 147
refl 2644
law 2777
subst 2776 752 20 754 2778
addS 20 1
law 2780
subst 2775 2644 130 2779 2781
refl 2641
law 2783
subst 2774 2641 130 2782 2784
subst 1702 2641 974 2725 2785
refl 131
law 2787
subst 2773 130 974 2786 2788
subst 2705 2633 2706 2772 2789
subst 2705 2706 2707 2761 2790
subst 2699 28 8 2704 2791
mp 132 2697 2792
intro 2793
mp 2696 241 2794
intro 2795
gen 2796
mp 91 241 2797
intro 2798
dne 2799
intro 2800
gen 2801
gen 2802
mp 138 2692 2803
intro 2804
= 1923 117
imp 2806 83
all 2807
imp 2808 83
= 1938 302
imp 2810 83
all 2811
imp 2812 83
+ 302 11
= 2814 117
spec 2811 11 241
+ 1937 21
= 2817 2243
= 0 207
+ 206 20
= 0 2820
refl 236
law 2822
subst 2821 236 111 241 2823
refl 111
law 2825
subst 2819 111 236 2824 2826
+ 2820 0
= 2817 2828
= 0 2370
refl 97
law 2831
subst 2830 97 20 241 2832
subst 2348 20 97 2833 2354
= 2817 0
+ 96 207
+ 8 2836
+ 0 2837
+ 236 97
+ 2820 2370
= 0 2840
= 2840 0
+ 8 207
+ 2843 2243
+ 20 206
+ 8 111
+ 2845 2846
= 2847 0
+ 0 2836
+ 8 2849
spec 2669 0 2670
spec 35 2836 2851
+ 207 2243
+ 8 2853
+ 206 2846
+ 20 2855
= 2856 28
= 2855 0
+ 0 302
+ 8 1937
= 2860 11
+ 0 206
= 2139 2862
spec 18 207 241
spec 2863 96 2864
refl 2859
law 2866
subst 2861 302 2836 2865 2867
+ 1983 11
+ 8 2089
= 2869 2870
all 2871
spec 37 207 241
spec 2872 0 2873
spec 2141 96 2874
subst 2858 2859 2849 2868 2875
refl 2854
law 2877
subst 2857 2853 2849 2876 2878
+ 2845 0
+ 20 2139
= 2880 2881
= 1907 2666
all 2883
spec 26 8 241
spec 2884 207 2885
spec 2882 2243 2886
subst 2848 2854 2850 2879 2887
subst 2848 2850 2838 2852 2888
+ 2843 97
+ 2845 2370
= 2891 2880
refl 2890
law 2893
subst 2892 97 2243 2375 2894
+ 0 2370
= 2840 2896
spec 2863 8 2864
refl 2839
law 2899
subst 2897 236 2843 2898 2900
subst 2842 2890 2844 2895 2901
subst 2842 2844 2838 2889 2902
subst 2841 2839 2838 2903 2900
+ 2836 16
+ 111 206
+ 2906 2237
= 2907 0
+ 0 2843
+ 96 2909
+ 8 2845
+ 111 2911
= 2912 0
+ 96 2843
+ 0 2914
+ 111 2845
+ 8 2916
= 2917 11
+ 111 28
+ 20 112
= 2919 2920
spec 2385 8 2386
spec 2921 207 2922
refl 2915
law 2924
subst 2918 2914 2837 2923 2925
+ 111 11
+ 8 112
= 2927 2928
spec 2385 0 2386
spec 2929 2843 2930
subst 2913 2915 2838 2926 2931
+ 207 16
+ 96 2933
+ 206 2237
+ 111 2935
= 2936 112
= 2935 0
+ 0 236
+ 8 2820
= 2940 11
refl 2939
law 2942
subst 2941 236 2843 2898 2943
spec 2141 8 2874
subst 2938 2939 2909 2944 2945
refl 2934
law 2947
subst 2937 2933 2909 2946 2948
+ 2906 0
+ 111 2139
= 2950 2951
+ 236 0
= 2953 2382
all 2954
spec 26 96 241
spec 2955 207 2956
spec 2952 16 2957
subst 2908 2934 2910 2949 2958
subst 2908 2910 2838 2932 2959
+ 2836 11
+ 2906 21
= 2962 2950
refl 2961
law 2964
subst 2963 11 16 2629 2965
+ 0 21
= 2817 2967
refl 2814
law 2969
subst 2968 302 2836 2865 2970
subst 2835 2961 2905 2966 2971
subst 2835 2905 2838 2960 2972
subst 2835 2838 2839 2904 2973
subst 2829 97 20 2834 2974
subst 2818 236 111 2827 2975
mp 2815 2816 2976
intro 2977
mp 2813 241 2978
intro 2979
gen 2980
mp 100 241 2981
intro 2982
dne 2983
mp 2809 241 2984
intro 2985
gen 2986
mp 115 241 2987
intro 2988
dne 2989
intro 2990
intro 2991
gen 2992
gen 2993
gen 2994
gen 2995
mp 129 2805 2996
intro 2997
= 112 20
imp 2999 83
all 3000
imp 3001 83
= 237 96
imp 3003 83
all 3004
imp 3005 83
= 2927 20
spec 3004 11 241
+ 207 21
= 3009 0
= 3009 16
= 0 111
= 0 730
refl 2370
law 3014
subst 3013 2370 96 241 3015
refl 96
law 3017
subst 3012 96 2370 3016 3018
+ 0 2846
+ 2370 0
+ 730 8
= 0 3022
= 3022 0
+ 2846 0
+ 20 207
+ 3026 8
= 3027 0
+ 8 2165
spec 35 111 2851
+ 20 236
= 3031 28
spec 2038 0 2039
refl 2928
law 3034
subst 3032 112 2165 3033 3035
+ 3026 0
+ 20 237
= 3037 3038
spec 2884 111 2885
spec 3039 0 3040
subst 3028 2928 3029 3036 3041
subst 3028 3029 3020 3030 3042
= 3022 16
spec 2038 8 2039
refl 3021
law 3046
subst 3044 2370 2846 3045 3047
subst 3024 3025 3020 3043 3048
subst 3023 3021 3020 3049 3047
+ 111 16
+ 207 2237
= 3052 0
+ 8 730
= 3054 11
refl 2896
law 3056
subst 3055 2370 2846 3045 3057
spec 2142 0 2143
spec 2384 8 3059
subst 3053 2896 3020 3058 3060
= 3009 237
refl 2927
law 3063
subst 3062 11 16 2629 3064
subst 3010 3051 3020 3061 3065
subst 3010 3020 3021 3050 3066
subst 3011 2370 96 3019 3067
subst 3010 97 20 2834 3068
mp 3007 3008 3069
intro 3070
mp 3006 241 3071
intro 3072
gen 3073
mp 100 241 3074
intro 3075
dne 3076
mp 3002 241 3077
intro 3078
gen 3079
mp 100 241 3080
intro 3081
dne 3082
intro 3083
intro 3084
gen 3085
gen 3086
gen 3087
mp 110 2998 3088
intro 3089
= 794 0
spec 90 1 241
= 752 0
subst 3093 8 0 241 796
mp 3091 3092 3094
intro 3095
intro 3096
gen 3097
gen 3098
mp 95 3090 3099
intro 3100
spec 84 0 241
mp 6 3102 2200
intro 3103
gen 3104
mp 87 3101 3105
intro 3106
* 188 8
= 3108 0
* 0 21
* 8 188
= 3111 0
* 0 20
+ 3113 64
* 8 96
* 8 20
+ 3115 3116
= 3117 0
+ 70 64
+ 1997 3116
= 3120 1999
spec 66 0 241
spec 65 8 3122
refl 3119
law 3124
subst 3121 64 59 3123 3125
+ 0 3116
= 3117 3127
spec 65 20 3122
refl 3114
law 3130
subst 3128 3113 70 3129 3131
subst 3118 3119 77 3126 3132
* 8 97
+ 3115 59
= 3134 3135
spec 74 0 241
spec 73 20 3137
spec 3136 8 3138
subst 3112 3114 77 3133 3139
* 188 0
* 0 188
= 3141 3142
spec 66 21 241
spec 3143 0 3144
subst 3109 3110 77 3140 3145
gen 3146
gen 3147
gen 3148
mp 81 3107 3149
intro 3150
* 20 2598
* 20 147
+ 69 3153
= 3152 3154
imp 72 3155
all 3156
* 8 2
* 8 1
+ 59 3159
= 3158 3160
ind 72
* 20 794
= 3163 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3167 3168
* 20 1
= 0 3170
mul0 8
law 3172
refl 3159
law 3174
subst 3171 3159 1 3173 3175
refl 3166
law 3177
subst 3169 1 3159 3176 3178
= 0 3167
add0 59
law 3181
subst 3180 3166 59 3182 3178
subst 3165 3166 3160 3179 3183
= 3163 70
refl 3158
law 3186
subst 3185 2 0 1022 3187
subst 3164 59 3160 3184 3188
mp 3161 3162 3189
* 96 2612
= 3191 0
* 20 12
s 21
* 96 3194
= 3195 0
+ 68 20
* 96 21
+ 3198 96
= 3199 0
+ 71 20
* 96 20
+ 3202 1997
+ 3203 96
= 3204 0
+ 70 20
+ 69 3206
+ 1997 96
+ 3202 3208
+ 3202 0
= 3209 3210
* 96 9
= 0 3212
mulS 20 0
law 3214
refl 3153
law 3216
subst 3213 3153 3206 3215 3217
refl 3207
law 3219
subst 3211 3206 3153 3218 3220
+ 3203 0
+ 3202 1999
= 3222 3223
* 111 96
+ 3225 8
+ 3226 0
+ 3225 11
= 3227 3228
all 3229
spec 26 69 241
spec 3230 70 3231
spec 3224 20 3232
subst 3205 3207 3154 3221 3233
= 3199 2243
refl 3197
law 3236
subst 3235 68 71 241 3237
subst 3200 3201 3154 3234 3238
mulS 20 11
law 3240
subst 3196 3197 3154 3239 3241
* 96 0
= 3191 3243
addS 8 0
law 3245
refl 3152
law 3247
subst 3244 2598 12 3246 3248
subst 3192 3193 3154 3242 3249
intro 3250
gen 3251
mp 3157 3190 3252
gen 3253
gen 3254
mp 75 3151 3255
intro 3256
* 8 147
* 147 8
= 3258 3259
imp 65 3260
all 3261
* 0 1
= 3263 51
ind 65
= 3159 0
= 0 337
refl 51
law 3268
subst 3267 51 1 777 3269
mul0 0
law 3271
subst 3266 1 51 3270 3272
mp 3264 3265 3273
* 20 9
= 3275 0
+ 59 8
+ 69 20
= 3278 0
+ 64 8
* 9 20
= 0 3281
spec 62 0 241
spec 61 8 3283
refl 3259
law 3285
subst 3282 3259 3280 3284 3286
= 3278 45
refl 3277
law 3289
subst 3288 59 64 241 3290
subst 3279 3280 3259 3287 3291
mulS 8 0
law 3293
subst 3276 3277 3259 3292 3294
intro 3295
gen 3296
mp 3262 3274 3297
gen 3298
mp 67 3257 3299
intro 3300
* 9 147
+ 3258 147
= 3302 3303
imp 61 3304
all 3305
* 147 1
+ 3263 1
= 3307 3308
ind 61
* 9 1
= 3311 0
+ 3159 1
= 0 3313
add0 3263
law 3315
refl 3308
law 3317
subst 3314 3308 3263 3316 3318
= 0 3159
refl 3263
law 3321
subst 3320 3263 1 3272 3322
subst 1186 3263 3308 3319 3323
mul0 147
law 3325
subst 3312 1 3308 3324 3326
mp 3309 3310 3327
* 130 9
= 3329 0
+ 58 9
* 130 8
+ 3332 130
= 3333 0
+ 60 9
+ 69 8
+ 3336 130
= 3337 0
+ 60 8
s 3339
+ 3336 20
s 3341
= 3342 0
+ 3277 0
s 3344
+ 3278 8
s 3346
= 3347 0
+ 3277 147
+ 3278 9
= 3350 2600
= 0 3275
refl 3258
law 3353
subst 3352 3258 3277 3294 3354
refl 3349
law 3356
subst 3351 3277 3258 3355 3357
= 0 3350
addS 3277 0
law 3360
subst 3359 3349 3345 3361 3357
subst 3348 3349 3303 3358 3362
= 3342 147
+ 3336 0
+ 3168 8
= 3365 3366
+ 3202 8
+ 3368 0
+ 3210 8
= 3369 3370
all 3371
spec 32 59 241
spec 3372 0 3373
spec 3367 8 3374
refl 3340
law 3376
subst 3364 3339 3344 3375 3377
subst 3343 3345 3303 3363 3378
addS 60 8
law 3380
subst 3338 3340 3303 3379 3381
= 3333 2604
refl 3331
law 3384
subst 3383 58 60 241 3385
subst 3334 3335 3303 3382 3386
mulS 9 0
law 3388
subst 3330 3331 3303 3387 3389
intro 3390
gen 3391
mp 3306 3328 3392
gen 3393
mp 63 3301 3394
intro 3395
* 54 147
= 3397 147
imp 56 3398
all 3399
* 54 1
= 3401 1
ind 56
mul0 54
law 3404
mp 3402 3403 3405
* 54 9
= 3407 0
+ 327 54
= 3409 0
s 512
+ 327 1
s 3412
= 3413 0
s 55
s 327
= 3416 147
refl 3415
law 3418
subst 3417 55 0 241 3419
= 3413 147
add0 55
law 3422
refl 3411
law 3424
subst 3421 512 55 3423 3425
subst 3414 3415 147 3420 3426
addS 55 1
law 3428
subst 3410 3411 147 3427 3429
mulS 54 0
law 3431
subst 3408 515 147 3430 3432
intro 3433
gen 3434
mp 3400 3406 3435
mp 57 3396 3436
intro 3437
* 1 147
= 3439 1
imp 52 3440
all 3441
* 1 1
= 3443 1
ind 52
mul0 1
law 3446
mp 3444 3445 3447
* 1 9
= 3449 0
+ 337 1
= 3451 0
add0 51
law 3453
subst 3452 51 1 241 3454
mulS 1 0
law 3456
subst 3450 692 1 3455 3457
intro 3458
gen 3459
mp 3442 3448 3460
mp 53 3438 3461
intro 3462
= 97 28
= 96 20
imp 3464 3465
= 112 11
imp 3467 723
all 3468
spec 43 20 241
spec 3469 8 3470
spec 3466 0 3471
= 2712 0
spec 17 8 2215
subst 3473 16 11 3474 241
subst 1383 45 11 3475 2755
mp 39 3472 3476
intro 3477
gen 3478
gen 3479
gen 3480
mp 50 3463 3481
intro 3482
+ 20 147
= 3484 2598
imp 3485 40
imp 41 3486
all 3487
= 794 2
imp 3489 88
ind 41
subst 3093 2 0 1022 241
subst 187 794 0 3492 2619
intro 3493
mp 3490 3491 3494
= 2707 12
inj 28 11
law 3497
+ 96 9
= 3499 0
subst 3500 2598 12 3246 241
= 0 3499
addS 20 0
law 3503
refl 3484
law 3505
subst 3502 3484 2707 3504 3506
subst 2710 3484 12 3501 3507
mp 3496 3498 3508
mp 39 241 3509
intro 3510
intro 3511
gen 3512
mp 3488 3495 3513
gen 3514
gen 3515
mp 44 3483 3516
intro 3517
+ 96 21
= 3519 0
+ 2237 0
+ 2238 0
+ 20 97
= 3522 3523
spec 2884 20 2885
spec 3524 0 3525
= 1573 16
spec 2723 8 2724
refl 22
law 3529
subst 3527 21 2237 3528 3530
subst 1818 3521 34 3526 3531
= 0 1573
+ 96 28
= 1498 3534
= 3021 2927
all 3536
spec 26 20 241
spec 3537 8 3538
spec 3535 0 3539
subst 3533 22 23 3540 3530
subst 3520 22 34 3532 3541
gen 3542
gen 3543
gen 3544
mp 38 3518 3545
intro 3546
+ 20 16
= 0 265
spec 3537 0 3538
spec 2883 8 3550
refl 29
law 3552
subst 3549 29 3548 3551 3553
= 3519 97
refl 23
law 3556
subst 3555 11 16 2629 3557
subst 3520 3548 29 3554 3558
subst 1818 23 29 3559 3540
gen 3560
gen 3561
gen 3562
mp 33 3547 3563
intro 3564
+ 20 2598
= 317 3566
imp 24 3567
all 3568
+ 11 1
+ 8 2
= 3570 3571
ind 24
+ 21 1
= 3574 0
= 0 794
refl 2
law 3577
subst 3576 2 0 1022 3578
refl 11
law 3580
subst 228 0 2 3579 3581
add0 11
law 3583
subst 3575 11 3571 3582 3584
mp 3572 3573 3585
s 23
s 3519
= 3588 0
+ 20 12
+ 96 3194
= 3591 97
= 0 2612
subst 3593 2598 12 3246 2676
refl 3590
law 3595
subst 3592 12 2598 3594 3596
= 0 3591
addS 20 11
law 3599
subst 3598 3590 3587 3600 3596
subst 3589 3590 3566 3597 3601
= 1574 147
refl 1625
law 3604
subst 3603 22 23 241 3605
subst 1813 3587 3566 3602 3606
addS 21 0
law 3608
subst 333 1625 3566 3607 3609
intro 3610
gen 3611
mp 3569 3586 3612
gen 3613
gen 3614
mp 27 3565 3615
intro 3616
+ 147 8
= 2598 3618
imp 17 3619
all 3620
= 2 5
ind 17
= 0 788
refl 5
law 3625
subst 3624 5 0 2200 3626
subst 3091 0 5 3627 1022
mp 3622 3623 3628
= 3194 0
s 16
+ 9 20
= 0 3632
spec 14 0 241
spec 13 8 3634
refl 3618
law 3636
subst 3633 3618 3631 3635 3637
= 3194 147
refl 12
law 3640
subst 3639 11 16 241 3641
subst 3630 3631 3618 3638 3642
subst 2613 12 3618 3643 3246
intro 3644
gen 3645
mp 3621 3629 3646
gen 3647
mp 19 3617 3648
intro 3649
+ 9 147
s 2598
= 3651 3652
imp 13 3653
all 3654
+ 147 1
= 3656 2220
ind 13
+ 9 1
= 3659 0
subst 2565 0 2 3579 2587
add0 147
law 3662
subst 3660 147 2220 3661 3663
mp 3657 3658 3664
+ 130 9
= 3666 0
s 10
s 2614
= 3669 0
s 12
s 3194
= 3672 147
refl 3671
law 3674
subst 3673 12 2598 3594 3675
= 3669 147
refl 3668
law 3678
subst 3677 10 12 241 3679
subst 3670 3671 3652 3676 3680
addS 9 0
law 3682
subst 3667 3668 3652 3681 3683
intro 3684
gen 3685
mp 3655 3665 3686
gen 3687
mp 15 3650 3688
intro 3689
+ 1 147
= 3691 147
imp 6 3692
all 3693
ind 6
mp 583 3695 802
+ 1 9
= 3697 0
s 5
s 788
= 3700 147
refl 3699
law 3702
subst 3701 5 0 241 3703
addS 1 0
law 3705
subst 3698 3699 147 3704 3706
intro 3707
gen 3708
mp 3694 3696 3709
mp 7 3690 3710
intro 3711
gen 1022
mp 4 3712 3713"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((n0 + n2) = (n0 + n3)) → (n2 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → (((n0 + n2) = (n0 + n3)) → (n2 = n3)))))))) :=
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
