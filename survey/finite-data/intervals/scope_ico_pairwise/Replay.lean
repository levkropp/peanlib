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
= 3 10
imp 17 6
all 18
imp 19 6
v n4
+ 21 0
s 22
+ 23 2
+ 21 10
= 24 25
imp 26 6
all 27
imp 28 6
imp 20 29
imp 16 30
imp 9 31
all 32
all 33
all 34
all 35"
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
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
= 96 8
= 20 0
+ 96 20
= 180 11
imp 179 181
imp 178 182
all 183
all 184
all 185
all 186
+ 54 0
= 147 188
all 189
* 1 20
+ 191 0
= 8 192
imp 88 193
all 194
all 195
all 196
v n6
v n5
+ 198 199
= 200 20
+ 111 96
= 202 8
* 198 0
+ 204 111
* 199 0
+ 206 96
+ 205 207
+ 70 8
= 208 209
imp 203 210
imp 201 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
s 180
+ 220 0
= 221 119
imp 222 83
all 223
imp 224 83
imp 166 225
all 226
all 227
all 228
s 96
+ 230 0
= 231 8
imp 232 83
all 233
imp 234 83
+ 199 96
s 236
+ 237 0
+ 199 8
= 238 239
imp 240 83
all 241
imp 242 83
imp 235 243
+ 198 20
s 245
+ 246 0
+ 198 8
= 247 248
imp 249 83
all 250
imp 251 83
imp 166 252
all 253
hyp
spec 228 96 255
spec 254 8 256
spec 244 0 257
mp 166 258 255
intro 259
intro 260
intro 261
gen 262
gen 263
gen 264
gen 265
intro 266
+ 119 0
= 268 180
imp 269 83
all 270
imp 271 83
imp 272 83
= 118 8
imp 274 83
all 275
imp 276 83
imp 277 83
= 10 117
imp 279 83
all 280
imp 281 83
imp 278 282
spec 176 28 255
spec 283 21 284
+ 8 180
s 286
+ 287 0
= 288 286
imp 289 83
all 290
imp 291 83
+ 0 21
spec 143 293 255
+ 130 119
+ 295 0
= 296 286
imp 297 83
all 298
imp 299 83
= 288 295
imp 301 83
all 302
imp 303 83
+ 20 202
s 305
+ 306 0
+ 230 117
= 307 308
imp 309 83
all 310
imp 311 83
+ 308 0
= 313 8
imp 314 83
all 315
imp 316 83
= 307 8
imp 318 83
all 319
imp 320 83
imp 317 321
imp 312 322
+ 199 111
+ 96 324
s 325
+ 326 0
= 327 20
imp 328 83
all 329
imp 330 83
= 327 8
imp 332 83
all 333
imp 334 83
imp 92 335
imp 331 336
all 337
+ 9 28
s 293
spec 109 340 255
spec 338 339 341
spec 323 293 342
+ 340 1
= 344 339
spec 302 1 255
+ 287 1
= 347 0
* 54 8
* 54 20
+ 350 54
+ 349 351
+ 55 352
= 0 295
= 295 0
+ 191 54
+ 349 356
+ 51 357
* 1 8
+ 350 1
+ 359 360
+ 55 361
+ 358 362
+ 357 361
= 364 352
+ 1 54
= 366 54
* 1 96
+ 368 54
+ 350 369
* 54 96
+ 371 1
+ 191 372
+ 370 373
+ 371 54
+ 350 375
= 374 376
+ 51 370
+ 55 373
+ 378 379
+ 55 376
= 380 381
imp 377 382
imp 367 383
* 1 111
+ 385 54
+ 371 386
* 54 111
+ 388 1
+ 368 389
+ 387 390
= 391 8
+ 51 387
+ 55 390
+ 393 394
+ 55 8
= 395 396
imp 392 397
imp 367 398
all 399
= 366 20
* 1 199
+ 402 54
+ 388 403
* 54 199
+ 405 1
+ 385 406
+ 404 407
= 408 8
+ 51 404
+ 55 407
+ 410 411
= 412 209
imp 409 413
imp 401 414
all 415
all 416
* 1 198
+ 418 54
+ 405 419
+ 420 96
= 421 8
+ 51 420
+ 55 96
+ 423 424
= 425 209
imp 422 426
imp 401 427
all 428
all 429
all 430
+ 51 111
+ 432 424
= 433 209
imp 203 434
imp 401 435
all 436
all 437
all 438
all 439
+ 1 199
= 441 20
+ 432 207
= 443 209
imp 203 444
imp 442 445
all 446
all 447
all 448
all 449
all 450
spec 218 1 255
spec 451 54 452
spec 440 357 453
spec 431 361 454
spec 417 54 455
spec 400 352 456
spec 384 0 457
spec 6 54 255
mp 367 458 459
+ 356 360
= 461 351
+ 54 1
= 463 54
+ 369 372
= 465 375
+ 55 369
+ 51 372
+ 467 468
+ 55 375
= 469 470
imp 466 471
imp 464 472
+ 386 389
= 474 8
+ 55 386
+ 51 389
+ 476 477
= 478 396
imp 475 479
imp 464 480
all 481
= 463 20
+ 403 406
= 484 8
+ 55 403
+ 51 406
+ 486 487
= 488 209
imp 485 489
imp 483 490
all 491
all 492
+ 419 96
= 494 8
+ 55 419
+ 51 96
+ 496 497
= 498 209
imp 495 499
imp 483 500
all 501
all 502
all 503
+ 55 111
+ 505 497
= 506 209
imp 203 507
imp 483 508
all 509
all 510
all 511
all 512
+ 54 199
= 514 20
+ 505 207
= 516 209
imp 203 517
imp 515 518
all 519
all 520
all 521
all 522
all 523
spec 218 54 255
spec 524 1 525
spec 513 356 526
spec 504 360 527
spec 493 54 528
spec 482 351 529
spec 473 8 530
spec 3 54 255
mp 464 531 532
+ 51 54
+ 55 1
+ 534 535
+ 55 54
= 536 537
imp 464 538
imp 367 539
= 463 8
= 536 396
imp 541 542
imp 367 543
all 544
= 536 209
imp 541 546
imp 401 547
all 548
all 549
+ 54 96
= 551 8
+ 534 424
= 553 209
imp 552 554
imp 401 555
all 556
all 557
all 558
spec 440 54 453
spec 559 1 560
spec 550 54 561
spec 545 54 562
spec 540 20 563
mp 367 564 459
mp 464 565 532
mp 462 533 566
mp 365 460 567
= 28 362
= 9 358
+ 359 370
= 130 571
= 119 0
+ 571 0
= 295 574
imp 573 575
imp 572 576
= 230 8
= 117 0
= 308 11
imp 579 580
imp 578 581
all 582
s 111
= 584 8
+ 584 20
= 586 11
imp 179 587
imp 585 588
all 589
all 590
spec 186 9 255
spec 591 28 592
spec 583 358 593
spec 577 362 594
= 130 0
+ 54 8
+ 54 20
= 598 0
+ 359 356
+ 51 600
+ 191 1
+ 349 602
+ 51 603
+ 601 604
+ 600 603
= 606 357
+ 1 1
= 608 1
+ 191 369
+ 368 1
+ 350 611
+ 610 612
= 613 370
+ 51 610
+ 51 612
+ 615 616
= 617 378
imp 614 618
imp 609 619
+ 368 386
+ 385 1
+ 371 622
+ 621 623
= 624 8
+ 51 621
+ 51 623
+ 626 627
+ 51 8
= 628 629
imp 625 630
imp 609 631
all 632
= 608 20
+ 385 403
+ 402 1
+ 388 636
+ 635 637
= 638 8
+ 51 635
+ 51 637
+ 640 641
= 642 209
imp 639 643
imp 634 644
all 645
all 646
+ 402 419
+ 648 96
= 649 8
+ 51 648
+ 651 497
= 652 209
imp 650 653
imp 634 654
all 655
all 656
all 657
+ 432 497
= 659 209
imp 203 660
imp 634 661
all 662
all 663
all 664
all 665
spec 451 1 452
spec 666 600 667
spec 658 603 668
spec 647 1 669
spec 633 357 670
spec 620 0 671
spec 3 1 255
mp 609 672 673
+ 356 602
= 675 356
+ 369 611
= 677 369
+ 51 369
+ 55 611
+ 679 680
= 681 467
imp 678 682
imp 367 683
+ 386 622
= 685 8
+ 51 386
+ 55 622
+ 687 688
= 689 396
imp 686 690
imp 367 691
all 692
+ 403 636
= 694 8
+ 51 403
+ 55 636
+ 696 697
= 698 209
imp 695 699
imp 401 700
all 701
all 702
+ 51 419
+ 704 424
= 705 209
imp 495 706
imp 401 707
all 708
all 709
all 710
spec 440 356 453
spec 711 602 712
spec 703 54 713
spec 693 356 714
spec 684 8 715
mp 367 716 459
+ 51 1
+ 534 718
= 719 534
imp 464 720
imp 609 721
= 719 629
imp 541 723
imp 609 724
all 725
= 719 209
imp 541 727
imp 634 728
all 729
all 730
+ 534 497
= 732 209
imp 552 733
imp 634 734
all 735
all 736
all 737
spec 666 54 667
spec 738 1 739
spec 731 1 740
spec 726 54 741
spec 722 20 742
mp 609 743 673
mp 464 744 532
mp 676 717 745
mp 607 674 746
= 8 604
= 54 601
+ 359 610
= 54 750
+ 750 0
= 598 752
imp 179 753
imp 751 754
= 54 8
= 96 0
= 551 11
imp 757 758
imp 756 759
all 760
= 598 11
imp 179 762
imp 756 763
all 764
all 765
spec 186 54 255
spec 766 8 767
spec 761 601 768
spec 755 604 769
= 54 600
= 54 0
+ 359 0
= 54 773
imp 772 774
spec 196 0 255
spec 195 54 776
spec 775 600 777
= 54 356
= 54 192
imp 772 780
+ 368 0
= 8 782
imp 88 783
all 784
spec 196 8 255
spec 785 54 786
spec 781 356 787
= 54 54
= 54 782
imp 772 790
+ 385 0
= 8 792
imp 88 793
all 794
spec 196 20 255
spec 795 54 796
spec 791 54 797
refl 54
law 799
mp 789 798 800
mp 779 788 801
mp 771 778 802
mp 749 770 803
+ 359 612
= 0 805
= 805 0
+ 1 8
spec 6 8 255
+ 1 603
+ 1 612
= 811 5
= 612 0
+ 8 1
add0 8
law 815
+ 8 602
+ 20 611
= 818 28
= 611 0
add0 1
law 821
= 611 2
spec 52 20 255
refl 602
law 825
subst 823 191 1 824 826
subst 820 608 1 822 827
refl 817
law 829
subst 819 602 1 828 830
+ 0 611
= 612 832
spec 56 8 255
refl 603
law 835
subst 833 349 8 834 836
subst 813 817 814 831 837
subst 813 814 8 816 838
refl 810
law 840
subst 812 603 8 839 841
+ 0 612
= 805 843
spec 52 0 255
refl 604
law 846
subst 844 51 1 845 847
subst 807 810 808 842 848
subst 807 808 8 809 849
subst 806 604 8 850 847
mp 748 804 851
subst 599 605 358 747 852
spec 189 8 255
subst 596 597 358 853 854
mp 570 595 855
+ 51 361
+ 359 602
+ 55 858
+ 857 859
+ 361 858
= 861 361
+ 191 611
+ 373 863
= 864 373
+ 51 373
+ 55 863
+ 866 867
= 868 379
imp 865 869
imp 367 870
+ 368 622
+ 390 872
= 873 8
+ 51 390
+ 55 872
+ 875 876
= 877 396
imp 874 878
imp 367 879
all 880
+ 385 636
+ 407 882
= 883 8
+ 51 407
+ 55 882
+ 885 886
= 887 209
imp 884 888
imp 401 889
all 890
all 891
* 54 198
+ 893 1
+ 402 894
+ 895 96
= 896 8
+ 51 895
+ 898 424
= 899 209
imp 897 900
imp 401 901
all 902
all 903
all 904
spec 440 361 453
spec 905 858 906
spec 892 54 907
spec 881 361 908
spec 871 0 909
mp 367 910 459
+ 360 602
= 912 360
+ 372 611
= 914 372
+ 51 611
+ 468 916
= 917 468
imp 915 918
imp 609 919
+ 389 622
= 921 8
+ 51 622
+ 477 923
= 924 629
imp 922 925
imp 609 926
all 927
+ 406 636
= 929 8
+ 51 636
+ 487 931
= 932 209
imp 930 933
imp 634 934
all 935
all 936
+ 894 96
= 938 8
+ 51 894
+ 940 497
= 941 209
imp 939 942
imp 634 943
all 944
all 945
all 946
spec 666 360 667
spec 947 602 948
spec 937 1 949
spec 928 360 950
spec 920 8 951
mp 609 952 673
+ 535 718
= 954 535
imp 609 955
imp 464 956
= 608 8
= 954 396
imp 958 959
imp 464 960
all 961
= 954 209
imp 958 963
imp 483 964
all 965
all 966
+ 1 96
= 968 8
+ 535 497
= 970 209
imp 969 971
imp 483 972
all 973
all 974
all 975
spec 513 1 526
spec 976 1 977
spec 967 54 978
spec 962 1 979
spec 957 20 980
mp 464 981 532
mp 609 982 673
mp 913 953 983
mp 862 911 984
= 0 859
= 20 857
+ 359 373
= 96 988
+ 988 0
= 119 990
imp 88 991
imp 989 992
= 111 8
= 117 11
imp 179 995
imp 994 996
all 997
= 199 8
+ 199 20
= 1000 11
imp 179 1001
imp 999 1002
all 1003
all 1004
spec 186 20 255
spec 1005 0 1006
spec 998 857 1007
spec 993 859 1008
= 0 988
= 988 0
+ 1 20
spec 6 20 255
+ 1 361
+ 1 373
= 1015 5
= 373 0
+ 1 360
+ 1 372
= 1019 5
= 372 0
+ 20 1
add0 20
law 1023
= 372 2
spec 56 20 255
refl 360
law 1027
subst 1025 350 20 1026 1028
subst 1021 1022 20 1024 1029
refl 1018
law 1031
subst 1020 360 20 1030 1032
+ 0 372
= 373 1034
spec 52 8 255
refl 361
law 1037
subst 1035 359 1 1036 1038
subst 1017 1018 1012 1033 1039
subst 1017 1012 20 1013 1040
refl 1014
law 1042
subst 1016 361 20 1041 1043
+ 0 373
= 988 1045
refl 857
law 1047
subst 1046 51 1 845 1048
subst 1011 1014 1012 1044 1049
subst 1011 1012 20 1013 1050
subst 1010 857 20 1051 1048
mp 987 1009 1052
+ 349 863
= 0 1054
= 1054 0
add0 0
law 1057
+ 0 858
+ 8 863
= 1060 11
= 863 0
+ 1 602
+ 1 611
= 1064 5
refl 1063
law 1066
subst 1065 602 1 828 1067
= 863 832
refl 858
law 1070
subst 1069 359 1 1036 1071
subst 1062 1063 608 1068 1072
subst 1062 608 1 822 1073
refl 1059
law 1075
subst 1061 858 1 1074 1076
+ 0 863
= 1054 1078
spec 56 0 255
refl 859
law 1081
subst 1079 55 0 1080 1082
subst 1056 1059 2 1077 1083
subst 1056 2 0 1058 1084
subst 1055 859 0 1085 1082
mp 986 1053 1086
subst 573 860 362 985 1087
mp 569 856 1088
subst 355 363 353 568 1089
refl 339
law 1091
subst 354 339 353 1090 1092
+ 51 858
+ 353 1094
+ 352 858
= 1096 352
+ 376 863
= 1098 376
+ 51 863
+ 381 1100
= 1101 381
imp 1099 1102
imp 464 1103
+ 388 54
+ 371 1105
+ 1106 872
= 1107 8
+ 55 1106
+ 51 872
+ 1109 1110
= 1111 396
imp 1108 1112
imp 464 1113
all 1114
+ 405 54
+ 388 1116
+ 1117 882
= 1118 8
+ 55 1117
+ 51 882
+ 1120 1121
= 1122 209
imp 1119 1123
imp 483 1124
all 1125
all 1126
+ 893 54
+ 405 1128
+ 1129 96
= 1130 8
+ 55 1129
+ 1132 497
= 1133 209
imp 1131 1134
imp 483 1135
all 1136
all 1137
all 1138
spec 513 352 526
spec 1139 858 1140
spec 1127 54 1141
spec 1115 352 1142
spec 1104 0 1143
mp 464 1144 532
+ 351 602
= 1146 351
+ 375 611
= 1148 375
+ 470 916
= 1150 470
imp 1149 1151
imp 464 1152
+ 1105 622
= 1154 8
+ 55 1105
+ 1156 923
= 1157 396
imp 1155 1158
imp 464 1159
all 1160
+ 1116 636
= 1162 8
+ 55 1116
+ 1164 931
= 1165 209
imp 1163 1166
imp 483 1167
all 1168
all 1169
+ 1128 96
= 1171 8
+ 55 1128
+ 1173 497
= 1174 209
imp 1172 1175
imp 483 1176
all 1177
all 1178
all 1179
spec 513 351 526
spec 1180 602 1181
spec 1170 54 1182
spec 1161 351 1183
spec 1153 8 1184
mp 464 1185 532
+ 537 718
= 1187 537
imp 464 1188
imp 464 1189
= 1187 396
imp 541 1191
imp 464 1192
all 1193
= 1187 209
imp 541 1195
imp 483 1196
all 1197
all 1198
+ 537 497
= 1200 209
imp 552 1201
imp 483 1202
all 1203
all 1204
all 1205
spec 513 54 526
spec 1206 1 1207
spec 1199 54 1208
spec 1194 54 1209
spec 1190 20 1210
mp 464 1211 532
mp 464 1212 532
mp 1147 1186 1213
mp 1097 1145 1214
= 1 1094
= 340 353
+ 349 376
= 287 1218
= 1 0
+ 1218 0
= 347 1221
imp 1220 1222
imp 1219 1223
= 306 8
+ 306 1
= 1226 11
imp 1220 1227
imp 1225 1228
all 1229
= 326 8
+ 326 20
= 1232 11
imp 179 1233
imp 1231 1234
all 1235
all 1236
spec 186 340 255
spec 1237 1 1238
spec 1230 353 1239
spec 1224 1094 1240
= 287 0
+ 54 293
+ 54 286
= 1244 0
+ 349 360
+ 55 1246
+ 601 1247
+ 600 1246
= 1249 352
+ 350 372
+ 610 1251
= 1252 376
+ 55 1251
+ 615 1254
= 1255 381
imp 1253 1256
imp 367 1257
+ 371 389
+ 621 1259
= 1260 8
+ 55 1259
+ 626 1262
= 1263 396
imp 1261 1264
imp 367 1265
all 1266
+ 388 406
+ 635 1268
= 1269 8
+ 55 1268
+ 640 1271
= 1272 209
imp 1270 1273
imp 401 1274
all 1275
all 1276
+ 651 424
= 1278 209
imp 650 1279
imp 401 1280
all 1281
all 1282
all 1283
spec 440 600 453
spec 1284 1246 1285
spec 1277 54 1286
spec 1267 352 1287
spec 1258 0 1288
mp 367 1289 459
+ 55 372
+ 679 1291
= 1292 470
imp 466 1293
imp 367 1294
+ 55 389
+ 687 1296
= 1297 396
imp 475 1298
imp 367 1299
all 1300
+ 55 406
+ 696 1302
= 1303 209
imp 485 1304
imp 401 1305
all 1306
all 1307
spec 711 360 712
spec 1308 54 1309
spec 1301 351 1310
spec 1295 8 1311
mp 367 1312 459
mp 462 1313 566
mp 1250 1290 1314
= 293 1247
= 286 0
= 1244 752
imp 1317 1318
imp 751 1319
= 305 0
+ 54 305
= 1322 11
imp 1321 1323
imp 756 1324
all 1325
spec 766 293 767
spec 1326 601 1327
spec 1320 1247 1328
mp 749 1329 803
+ 51 1246
+ 859 1331
+ 858 1246
= 1333 1246
+ 863 1251
= 1335 1251
+ 51 1251
+ 867 1337
= 1338 1254
imp 1336 1339
imp 464 1340
+ 872 1259
= 1342 8
+ 51 1259
+ 876 1344
= 1345 396
imp 1343 1346
imp 464 1347
all 1348
+ 882 1268
= 1350 8
+ 51 1268
+ 886 1352
= 1353 209
imp 1351 1354
imp 483 1355
all 1356
all 1357
+ 418 1
+ 402 1359
+ 1360 96
= 1361 8
+ 55 1360
+ 1363 497
= 1364 209
imp 1362 1365
imp 483 1366
all 1367
all 1368
all 1369
spec 513 858 526
spec 1370 1246 1371
spec 1358 54 1372
spec 1349 1246 1373
spec 1341 0 1374
mp 464 1375 532
+ 602 360
= 1377 360
+ 611 372
= 1379 372
+ 916 1291
= 1381 1291
imp 1380 1382
imp 367 1383
+ 622 389
= 1385 8
+ 923 1296
= 1387 396
imp 1386 1388
imp 367 1389
all 1390
+ 636 406
= 1392 8
+ 931 1302
= 1394 209
imp 1393 1395
imp 401 1396
all 1397
all 1398
+ 1359 96
= 1400 8
+ 51 1359
+ 1402 424
= 1403 209
imp 1401 1404
imp 401 1405
all 1406
all 1407
all 1408
spec 440 602 453
spec 1409 360 1410
spec 1399 54 1411
spec 1391 360 1412
spec 1384 8 1413
mp 367 1414 459
+ 718 535
= 1416 535
imp 609 1417
imp 367 1418
= 1416 396
imp 958 1420
imp 367 1421
all 1422
= 1416 209
imp 958 1424
imp 401 1425
all 1426
all 1427
+ 718 424
= 1429 209
imp 969 1430
imp 401 1431
all 1432
all 1433
all 1434
spec 440 1 453
spec 1435 1 1436
spec 1428 54 1437
spec 1423 1 1438
spec 1419 20 1439
mp 367 1440 459
mp 609 1441 673
mp 1378 1415 1442
mp 1334 1376 1443
= 21 1331
= 8 1054
= 180 0
+ 1054 0
= 286 1448
imp 1447 1449
imp 1446 1450
= 202 0
= 305 11
imp 1452 1453
imp 40 1454
all 1455
spec 186 0 255
spec 185 21 1457
spec 1456 859 1458
spec 1451 1331 1459
mp 986 1460 1086
+ 857 604
+ 361 603
= 1463 1246
+ 373 612
= 1465 1251
+ 866 616
= 1467 1337
imp 1466 1468
imp 609 1469
+ 390 623
= 1471 8
+ 875 627
= 1473 629
imp 1472 1474
imp 609 1475
all 1476
+ 407 637
= 1478 8
+ 885 641
= 1480 209
imp 1479 1481
imp 634 1482
all 1483
all 1484
+ 898 497
= 1486 209
imp 897 1487
imp 634 1488
all 1489
all 1490
all 1491
spec 666 361 667
spec 1492 603 1493
spec 1485 1 1494
spec 1477 1246 1495
spec 1470 0 1496
mp 609 1497 673
+ 468 680
= 1499 1291
imp 915 1500
imp 367 1501
+ 477 688
= 1503 396
imp 922 1504
imp 367 1505
all 1506
+ 487 697
= 1508 209
imp 930 1509
imp 401 1510
all 1511
all 1512
+ 940 424
= 1514 209
imp 939 1515
imp 401 1516
all 1517
all 1518
all 1519
spec 440 360 453
spec 1520 602 1521
spec 1513 54 1522
spec 1507 360 1523
spec 1502 8 1524
mp 367 1525 459
mp 913 1526 983
mp 1464 1498 1527
= 180 990
imp 179 1529
imp 989 1530
= 202 11
imp 757 1532
imp 994 1533
all 1534
spec 1005 8 1006
spec 1535 857 1536
spec 1531 604 1537
mp 987 1538 1052
mp 748 1539 851
subst 1447 1462 1331 1528 1540
mp 1445 1461 1541
subst 1317 1332 1247 1444 1542
mp 1316 1330 1543
subst 1245 1248 353 1315 1544
spec 189 293 255
subst 1242 1243 353 1545 1546
mp 1217 1241 1547
= 1 858
= 1 773
imp 1220 1550
spec 195 1 776
spec 1551 858 1552
= 1 602
= 1 192
imp 1220 1555
spec 785 1 786
spec 1556 602 1557
= 1 1
= 1 782
imp 1220 1560
spec 795 1 796
spec 1561 1 1562
refl 1
law 1564
mp 1559 1563 1565
mp 1554 1558 1566
mp 1549 1553 1567
mp 1216 1548 1568
subst 348 1095 353 1215 1569
subst 348 353 339 1093 1570
mp 345 346 1571
intro 1572
mp 304 343 1573
= 231 20
imp 1575 83
all 1576
imp 1577 83
= 313 21
imp 1579 83
all 1580
imp 1581 83
imp 277 1582
imp 1578 1583
+ 584 0
= 1585 96
imp 1586 83
all 1587
imp 1588 83
+ 586 0
= 1590 119
imp 1591 83
all 1592
imp 1593 83
imp 92 1594
imp 1589 1595
all 1596
s 199
+ 1598 0
= 1599 96
imp 1600 83
all 1601
imp 1602 83
+ 1598 20
+ 1604 0
= 1605 119
imp 1606 83
all 1607
imp 1608 83
imp 92 1609
imp 1603 1610
all 1611
all 1612
spec 128 9 255
spec 1613 0 1614
spec 1597 28 1615
spec 1584 21 1616
mp 166 1617 255
mp 272 1618 255
mp 300 1574 1619
mp 292 294 1620
intro 1621
mp 273 285 1622
intro 1623
gen 1624
gen 1625
gen 1626
mp 229 267 1627
intro 1628
v n7
* 1630 8
+ 1631 199
* 198 8
+ 1633 111
+ 1632 1634
= 1635 0
* 200 0
+ 1637 202
+ 1630 198
* 1639 8
+ 1640 324
= 1641 0
+ 70 202
* 96 8
+ 1644 324
+ 1644 0
= 1645 1646
refl 1643
law 1648
subst 1647 202 8 255 1649
+ 64 324
= 1641 1651
refl 1638
law 1653
subst 1652 200 20 255 1654
subst 1642 1643 209 1650 1655
* 0 199
* 0 198
+ 96 111
+ 1658 1659
+ 1657 1660
= 0 1641
+ 1657 1658
+ 1663 1659
* 8 198
* 8 1630
+ 1665 1666
+ 1667 0
+ 1666 0
+ 1665 1669
= 1668 1670
* 20 1630
+ 1672 8
+ 1673 0
+ 1672 11
= 1674 1675
all 1676
spec 26 1657 255
spec 1677 1658 1678
spec 1671 1659 1679
+ 1663 202
+ 1667 324
= 1682 1668
+ 199 0
+ 0 199
= 1684 1685
spec 18 111 255
spec 1686 96 1687
refl 1681
law 1689
subst 1683 202 1659 1688 1690
+ 0 324
= 1641 1692
= 1640 0
+ 199 198
* 1695 0
+ 198 1630
* 1697 8
= 1698 0
+ 206 204
+ 1633 1631
= 1701 0
+ 1657 204
+ 1665 1631
+ 1665 0
= 1704 1705
* 1630 0
* 0 1630
= 1707 1708
spec 66 198 255
spec 1709 0 1710
refl 1703
law 1712
subst 1706 204 1658 1711 1713
+ 0 1631
= 1701 1715
= 204 1658
spec 66 199 255
spec 1717 0 1718
refl 1700
law 1720
subst 1716 206 1657 1719 1721
subst 1702 1703 1663 1714 1722
* 1697 0
+ 204 1707
= 1724 1725
+ 1630 8
* 1727 0
+ 1707 59
= 1728 1729
all 1730
spec 80 199 255
spec 1731 198 1732
spec 1726 0 1733
subst 1699 1700 1663 1723 1734
= 1640 64
+ 1630 0
+ 0 1630
= 1737 1738
spec 18 198 255
spec 1739 199 1740
refl 1637
law 1742
subst 1736 200 1695 1741 1743
subst 1694 1696 1663 1735 1744
subst 1693 1637 1663 1745 1654
subst 1642 1681 1664 1691 1746
subst 1642 1664 1661 1680 1747
subst 1662 1638 1661 1748 1654
+ 1658 111
+ 1657 96
+ 1750 1751
+ 1666 199
+ 1665 111
+ 1753 1754
= 1755 0
+ 1657 1659
+ 1658 1757
+ 1666 1705
= 1759 1670
v n8
* 20 1761
+ 1762 11
+ 1762 0
+ 8 1764
= 1763 1765
all 1766
spec 37 1658 255
spec 1767 1657 1768
spec 1760 1659 1769
+ 111 1751
+ 1658 1771
+ 199 1754
+ 1666 1773
= 1774 1669
= 1773 0
+ 1657 202
+ 1665 324
= 1778 1705
refl 1777
law 1780
subst 1779 202 1659 1688 1781
+ 199 1705
+ 1665 1684
= 1783 1784
+ 198 11
+ 198 0
+ 8 1787
= 1786 1788
all 1789
spec 37 111 255
spec 1790 1657 1791
spec 1785 96 1792
subst 1776 1777 1757 1782 1793
refl 1772
law 1795
subst 1775 1771 1757 1794 1796
+ 1753 0
+ 1666 1684
= 1798 1799
+ 1762 8
+ 1801 0
= 1802 1763
all 1803
spec 26 1658 255
spec 1804 111 1805
spec 1800 1751 1806
subst 1756 1772 1758 1797 1807
subst 1756 1758 1661 1770 1808
+ 1750 207
+ 1753 1634
= 1811 1798
+ 0 111
= 1634 1813
refl 207
law 1815
subst 1814 206 1657 1719 1816
refl 1810
law 1818
subst 1812 207 1751 1817 1819
+ 0 1634
= 1635 1821
= 1632 1685
refl 205
law 1824
subst 1823 204 1658 1711 1825
refl 208
law 1827
subst 1822 205 1750 1826 1828
subst 1636 1810 1752 1820 1829
subst 1636 1752 1661 1809 1830
subst 1636 1661 1638 1749 1831
subst 1636 1638 209 1656 1832
intro 1833
intro 1834
gen 1835
gen 1836
gen 1837
gen 1838
gen 1839
gen 1840
gen 1841
mp 219 1629 1842
intro 1843
+ 368 8
= 0 1845
= 1845 0
spec 6 0 255
= 1845 16
refl 192
law 1850
subst 1849 191 1 824 1851
subst 1847 5 0 1848 1852
subst 1846 192 0 1853 1851
subst 179 0 192 1854 255
intro 1855
gen 1856
gen 1857
gen 1858
mp 197 1844 1859
intro 1860
= 9 0
+ 0 54
spec 18 0 255
spec 17 54 1864
+ 8 54
= 0 1866
= 1866 0
s 2
s 814
= 1870 147
refl 1869
law 1872
subst 1871 2 0 1058 1873
addS 0 1
law 1875
subst 1868 1869 147 1874 1876
refl 1863
law 1878
subst 1867 1863 147 1877 1879
subst 1862 1863 188 1865 1880
gen 1881
mp 190 1861 1882
intro 1883
+ 8 20
+ 20 96
= 1886 28
refl 1885
law 1888
subst 1887 20 0 255 1889
+ 0 96
= 202 1891
refl 180
law 1893
subst 1892 96 8 255 1894
subst 1452 1885 11 1890 1895
intro 1896
intro 1897
gen 1898
gen 1899
gen 1900
gen 1901
mp 187 1884 1902
intro 1903
= 0 8
imp 1905 83
spec 169 0 255
spec 168 8 1907
imp 105 83
= 11 96
imp 1910 83
all 1911
imp 1912 83
imp 1909 1913
spec 160 8 255
spec 1914 0 1915
mp 154 1916 255
mp 158 1908 1917
imp 179 105
spec 94 8 255
spec 1919 0 1920
refl 0
law 1922
subst 1905 0 8 255 1923
mp 88 1921 1924
mp 92 255 1925
intro 1926
mp 1906 1918 1927
intro 1928
gen 1929
gen 1930
mp 177 1904 1931
intro 1932
spec 152 0 255
mp 146 1934 255
spec 1587 0 255
+ 584 8
= 1937 0
= 0 96
= 0 117
refl 119
law 1941
subst 1940 119 20 255 1942
refl 20
law 1944
subst 1939 20 119 1943 1945
= 1937 112
= 0 20
refl 8
law 1949
subst 1948 8 147 255 1950
+ 54 1891
+ 96 147
+ 111 9
= 0 1954
= 1954 0
+ 96 188
+ 111 597
= 1958 0
+ 54 97
+ 111 8
+ 54 1961
= 1962 188
= 112 1813
spec 18 96 255
spec 1964 0 1965
refl 1960
law 1967
subst 1963 97 1891 1966 1968
+ 111 188
+ 54 112
= 1970 1971
+ 199 11
+ 8 1684
= 1973 1974
all 1975
spec 37 96 255
spec 1976 54 1977
spec 1972 0 1978
subst 1959 1960 1952 1969 1979
= 1954 112
refl 1953
law 1982
subst 1981 147 188 1881 1983
subst 1956 1957 1952 1980 1984
subst 1955 1953 1952 1985 1983
+ 551 0
+ 54 111
+ 1988 8
= 1989 0
+ 1988 0
= 1991 1971
+ 597 0
+ 54 11
= 1993 1994
all 1995
spec 26 54 255
spec 1996 96 1997
spec 1992 0 1998
subst 1990 1960 1952 1969 1999
= 1937 16
= 584 0
+ 96 54
spec 1964 54 1965
+ 111 54
= 0 2005
= 2005 0
+ 96 1
s 2008
+ 111 1
s 2010
= 2011 147
add0 96
law 2013
refl 2009
law 2015
subst 2012 2008 96 2014 2016
addS 96 1
law 2018
subst 2007 2009 230 2017 2019
refl 2003
law 2021
subst 2006 2003 230 2020 2022
subst 2002 2003 551 2004 2023
refl 231
law 2025
subst 2001 230 551 2024 2026
subst 1938 1987 1952 2000 2027
subst 1938 1952 1953 1986 2028
subst 1947 147 8 1951 2029
subst 1938 119 20 1946 2030
mp 1575 1936 2031
intro 2032
mp 1589 255 2033
intro 2034
gen 2035
mp 150 1935 2036
intro 2037
dne 2038
mp 1578 255 2039
intro 2040
= 96 97
subst 1905 0 1 255 1923
= 0 2008
refl 1022
law 2045
subst 2044 1022 20 1024 2046
subst 2042 1 0 2043 2047
subst 757 28 8 255 2048
mp 40 255 2049
intro 2050
dne 2051
mp 1578 255 2052
intro 2053
mp 146 2041 2054
intro 2055
dne 2056
mp 1578 255 2057
intro 2058
gen 2059
mp 91 255 2060
intro 2061
dne 2062
intro 2063
intro 2064
gen 2065
gen 2066
mp 170 1933 2067
intro 2068
imp 166 83
= 11 130
imp 2071 83
all 2072
imp 2073 83
imp 2070 2074
all 2075
imp 160 2076
all 2077
imp 86 83
= 11 1
imp 2080 83
all 2081
imp 2082 83
imp 2079 2083
all 2084
ind 160
spec 86 0 255
mp 86 255 2087
intro 2088
dne 2089
intro 2090
gen 2091
mp 2085 2086 2092
= 28 230
imp 2094 83
all 2095
imp 2096 83
= 11 584
imp 2098 83
all 2099
imp 2100 83
spec 137 0 255
spec 136 20 2102
= 112 8
imp 2104 83
all 2105
imp 2106 83
imp 2107 83
= 11 111
imp 2109 83
all 2110
imp 2111 83
imp 2108 2112
spec 2113 0 255
= 1585 8
imp 2115 83
all 2116
imp 2117 83
= 1585 9
imp 2119 83
all 2120
imp 2121 83
imp 2107 2122
spec 137 20 255
spec 2123 0 2124
mp 105 2125 255
subst 2118 147 8 1951 2126
mp 1578 255 2127
intro 2128
mp 1909 2114 2129
mp 1913 2103 2130
subst 2101 147 8 1951 2131
mp 2097 255 2132
intro 2133
gen 2134
mp 150 1935 2135
intro 2136
dne 2137
mp 2074 255 2138
intro 2139
= 11 230
imp 2141 83
all 2142
imp 2143 83
spec 86 9 255
subst 2144 1 0 2043 2145
mp 2074 255 2146
intro 2147
mp 146 2140 2148
intro 2149
dne 2150
intro 2151
gen 2152
intro 2153
gen 2154
mp 2078 2093 2155
mp 161 2069 2156
intro 2157
= 147 1
imp 2159 83
= 9 147
imp 2161 83
all 2162
imp 2163 83
imp 2160 2164
imp 152 2165
all 2166
imp 1559 83
= 1 147
imp 2169 83
all 2170
imp 2171 83
imp 2168 2172
ind 152
mp 1559 255 1565
intro 2175
dne 2176
intro 2177
mp 2173 2174 2178
= 147 147
spec 2162 0 255
refl 147
law 2182
mp 2180 2181 2183
intro 2184
intro 2185
intro 2186
gen 2187
mp 2167 2179 2188
mp 153 2158 2189
intro 2190
nz 0
law 2192
+ 8 147
= 2194 814
+ 0 9
= 2196 2
= 9 1
imp 2197 2198
+ 0 130
= 2200 16
= 130 8
imp 2201 2202
all 2203
spec 49 147 255
spec 2204 1 2205
spec 2199 8 2206
+ 20 9
= 2208 0
+ 130 8
= 2210 0
= 0 1022
refl 814
law 2213
subst 2212 814 8 816 2214
subst 2211 8 814 2215 255
+ 54 16
= 0 2210
+ 598 8
= 2219 0
+ 54 21
= 2221 188
= 28 45
spec 18 8 255
spec 2223 0 2224
refl 1994
law 2226
subst 2222 11 16 2225 2227
+ 598 0
+ 54 28
= 2229 2230
spec 1996 8 1997
spec 2231 0 2232
subst 2220 1994 2217 2228 2233
= 2210 16
spec 2223 54 2224
+ 20 54
= 0 2237
= 2237 0
s 1022
= 2240 147
refl 1870
law 2242
subst 2241 814 8 816 2243
addS 8 1
law 2245
subst 2239 1870 9 2244 2246
refl 1866
law 2248
subst 2238 1866 9 2247 2249
subst 596 1866 597 2236 2250
refl 10
law 2252
subst 2235 9 597 2251 2253
subst 2211 1993 2217 2234 2254
subst 2218 10 2217 2255 2253
+ 8 188
+ 20 597
= 2258 0
+ 20 188
= 2260 2230
+ 96 11
+ 8 97
= 2262 2263
all 2264
spec 37 8 255
spec 2265 54 2266
spec 2261 0 2267
subst 2259 1994 2217 2228 2268
= 2208 28
refl 2194
law 2271
subst 2270 147 188 1881 2272
subst 2209 2257 2217 2269 2273
subst 2209 2217 10 2256 2274
subst 2209 10 814 2216 2275
mp 2195 2207 2276
mp 2159 2193 2277
mp 83 255 2278
intro 2279
gen 2280
mp 141 255 2281
intro 2282
dne 2283
intro 2284
gen 2285
mp 144 2191 2286
intro 2287
= 231 130
imp 2289 83
all 2290
imp 2291 83
spec 2290 0 255
+ 230 8
= 2294 147
= 0 119
refl 28
law 2297
subst 2296 28 8 255 2298
subst 1948 8 28 2299 1950
= 2294 0
+ 54 45
s 28
s 119
= 0 2304
= 2304 0
+ 45 54
+ 8 96
+ 2308 54
= 2309 0
+ 0 598
= 2257 1994
spec 37 0 255
spec 36 54 2313
spec 2312 20 2314
+ 0 2237
+ 8 2003
= 2317 11
= 97 1891
spec 18 20 255
spec 2319 54 2320
refl 2316
law 2322
subst 2318 2237 598 2321 2323
+ 2308 0
= 2325 2263
spec 26 0 255
spec 25 20 2327
spec 2326 54 2328
subst 2310 2316 2311 2324 2329
subst 2310 2311 2302 2315 2330
s 45
= 0 2309
+ 45 1
s 2334
+ 2308 1
s 2336
= 2337 147
add0 45
law 2339
refl 2335
law 2341
subst 2338 2334 45 2340 2342
addS 45 1
law 2344
subst 2310 2335 2332 2343 2345
refl 2307
law 2347
subst 2333 2307 2332 2346 2348
= 2304 147
spec 2319 0 2320
refl 2303
law 2352
subst 2350 28 45 2351 2353
subst 2306 2332 2307 2349 2354
subst 2306 2307 2302 2331 2355
subst 2305 2303 2302 2356 2353
+ 551 8
= 2358 0
+ 54 119
= 2360 188
refl 2230
law 2362
subst 2361 28 45 2351 2363
= 1987 1960
spec 1996 20 1997
spec 2365 0 2366
subst 2359 2230 2302 2364 2367
= 2294 16
= 230 0
= 0 2003
= 2003 0
= 2009 147
refl 2240
law 2374
subst 2373 1022 20 1024 2375
addS 20 1
law 2377
subst 2372 2240 130 2376 2378
refl 2237
law 2380
subst 2371 2237 130 2379 2381
subst 2370 2237 598 2321 2382
refl 131
law 2384
subst 2369 130 598 2383 2385
subst 2301 2229 2302 2368 2386
subst 2301 2302 2303 2357 2387
subst 2295 28 8 2300 2388
mp 132 2293 2389
intro 2390
mp 2292 255 2391
intro 2392
gen 2393
mp 91 255 2394
intro 2395
dne 2396
intro 2397
gen 2398
gen 2399
mp 138 2288 2400
intro 2401
+ 236 0
= 2403 117
imp 2404 83
all 2405
imp 2406 83
+ 198 111
+ 2408 0
= 2409 236
imp 2410 83
all 2411
imp 2412 83
+ 236 11
= 2414 117
spec 2411 11 255
+ 2408 21
= 2417 1891
= 0 199
= 0 245
refl 239
law 2421
subst 2420 239 111 255 2422
refl 111
law 2424
subst 2419 111 239 2423 2425
+ 245 0
= 2417 2427
= 0 1961
refl 97
law 2430
subst 2429 97 20 255 2431
subst 1939 20 97 2432 1945
= 2417 0
+ 96 199
+ 8 2435
+ 0 2436
+ 239 97
+ 245 1961
= 0 2439
= 2439 0
+ 8 199
+ 2442 1891
+ 20 198
+ 8 111
+ 2444 2445
= 2446 0
+ 0 2435
+ 8 2448
spec 2265 0 2266
spec 35 2435 2450
+ 199 1891
+ 8 2452
+ 198 2445
+ 20 2454
= 2455 28
= 2454 0
+ 0 236
+ 8 2408
= 2459 11
+ 0 198
= 1787 2461
spec 18 199 255
spec 2462 96 2463
refl 2458
law 2465
subst 2460 236 2435 2464 2466
+ 1630 11
+ 8 1737
= 2468 2469
all 2470
spec 37 199 255
spec 2471 0 2472
spec 1789 96 2473
subst 2457 2458 2448 2467 2474
refl 2453
law 2476
subst 2456 2452 2448 2475 2477
+ 2444 0
+ 20 1787
= 2479 2480
= 268 2262
all 2482
spec 26 8 255
spec 2483 199 2484
spec 2481 1891 2485
subst 2447 2453 2449 2478 2486
subst 2447 2449 2437 2451 2487
+ 2442 97
+ 2444 1961
= 2490 2479
refl 2489
law 2492
subst 2491 97 1891 1966 2493
+ 0 1961
= 2439 2495
spec 2462 8 2463
refl 2438
law 2498
subst 2496 239 2442 2497 2499
subst 2441 2489 2443 2494 2500
subst 2441 2443 2437 2488 2501
subst 2440 2438 2437 2502 2499
+ 2435 16
+ 111 198
+ 2505 1885
= 2506 0
+ 0 2442
+ 96 2508
+ 8 2444
+ 111 2510
= 2511 0
+ 96 2442
+ 0 2513
+ 111 2444
+ 8 2515
= 2516 11
+ 111 28
+ 20 112
= 2518 2519
spec 1976 8 1977
spec 2520 199 2521
refl 2514
law 2523
subst 2517 2513 2436 2522 2524
+ 111 11
+ 8 112
= 2526 2527
spec 1976 0 1977
spec 2528 2442 2529
subst 2512 2514 2437 2525 2530
+ 199 16
+ 96 2532
+ 198 1885
+ 111 2534
= 2535 112
= 2534 0
+ 0 239
+ 8 245
= 2539 11
refl 2538
law 2541
subst 2540 239 2442 2497 2542
spec 1789 8 2473
subst 2537 2538 2508 2543 2544
refl 2533
law 2546
subst 2536 2532 2508 2545 2547
+ 2505 0
+ 111 1787
= 2549 2550
+ 239 0
= 2552 1973
all 2553
spec 26 96 255
spec 2554 199 2555
spec 2551 16 2556
subst 2507 2533 2509 2548 2557
subst 2507 2509 2437 2531 2558
+ 2435 11
+ 2505 21
= 2561 2549
refl 2560
law 2563
subst 2562 11 16 2225 2564
= 2417 293
refl 2414
law 2567
subst 2566 236 2435 2464 2568
subst 2434 2560 2504 2565 2569
subst 2434 2504 2437 2559 2570
subst 2434 2437 2438 2503 2571
subst 2428 97 20 2433 2572
subst 2418 239 111 2426 2573
mp 2415 2416 2574
intro 2575
mp 2413 255 2576
intro 2577
gen 2578
mp 100 255 2579
intro 2580
dne 2581
mp 2407 255 2582
intro 2583
gen 2584
mp 115 255 2585
intro 2586
dne 2587
intro 2588
intro 2589
gen 2590
gen 2591
gen 2592
gen 2593
mp 129 2402 2594
intro 2595
= 112 20
imp 2597 83
all 2598
imp 2599 83
= 1684 96
imp 2601 83
all 2602
imp 2603 83
= 2526 20
spec 2602 11 255
+ 199 21
= 2607 0
= 2607 16
= 0 111
= 0 1000
refl 1961
law 2612
subst 2611 1961 96 255 2613
refl 96
law 2615
subst 2610 96 1961 2614 2616
+ 0 2445
+ 1961 0
+ 1000 8
= 0 2620
= 2620 0
+ 2445 0
+ 20 199
+ 2624 8
= 2625 0
+ 8 1813
spec 35 111 2450
+ 20 239
= 2629 28
spec 1686 0 1687
refl 2527
law 2632
subst 2630 112 1813 2631 2633
+ 2624 0
+ 20 1684
= 2635 2636
spec 2483 111 2484
spec 2637 0 2638
subst 2626 2527 2627 2634 2639
subst 2626 2627 2618 2628 2640
= 2620 16
spec 1686 8 1687
refl 2619
law 2644
subst 2642 1961 2445 2643 2645
subst 2622 2623 2618 2641 2646
subst 2621 2619 2618 2647 2645
+ 111 16
+ 199 1885
= 2650 0
+ 8 1000
= 2652 11
refl 2495
law 2654
subst 2653 1961 2445 2643 2655
spec 1790 0 1791
spec 1975 8 2657
subst 2651 2495 2618 2656 2658
= 2607 1684
refl 2526
law 2661
subst 2660 11 16 2225 2662
subst 2608 2649 2618 2659 2663
subst 2608 2618 2619 2648 2664
subst 2609 1961 96 2617 2665
subst 2608 97 20 2433 2666
mp 2605 2606 2667
intro 2668
mp 2604 255 2669
intro 2670
gen 2671
mp 100 255 2672
intro 2673
dne 2674
mp 2600 255 2675
intro 2676
gen 2677
mp 100 255 2678
intro 2679
dne 2680
intro 2681
intro 2682
gen 2683
gen 2684
gen 2685
mp 110 2596 2686
intro 2687
= 814 0
spec 90 1 255
= 1022 0
subst 2691 8 0 255 816
mp 2689 2690 2692
intro 2693
intro 2694
gen 2695
gen 2696
mp 95 2688 2697
intro 2698
spec 84 0 255
mp 6 2700 1848
intro 2701
gen 2702
mp 87 2699 2703
intro 2704
* 180 8
= 2706 0
* 0 21
* 8 180
= 2709 0
* 0 20
+ 2711 64
* 8 96
* 8 20
+ 2713 2714
= 2715 0
+ 70 64
+ 1644 2714
= 2718 1646
spec 66 0 255
spec 65 8 2720
refl 2717
law 2722
subst 2719 64 59 2721 2723
+ 0 2714
= 2715 2725
spec 65 20 2720
refl 2712
law 2728
subst 2726 2711 70 2727 2729
subst 2716 2717 77 2724 2730
* 8 97
+ 2713 59
= 2732 2733
spec 74 0 255
spec 73 20 2735
spec 2734 8 2736
subst 2710 2712 77 2731 2737
* 180 0
* 0 180
= 2739 2740
spec 66 21 255
spec 2741 0 2742
subst 2707 2708 77 2738 2743
gen 2744
gen 2745
gen 2746
mp 81 2705 2747
intro 2748
* 20 2194
* 20 147
+ 69 2751
= 2750 2752
imp 72 2753
all 2754
* 8 2
* 8 1
+ 59 2757
= 2756 2758
ind 72
* 20 814
= 2761 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2765 2766
* 20 1
= 0 2768
mul0 8
law 2770
refl 2757
law 2772
subst 2769 2757 1 2771 2773
refl 2764
law 2775
subst 2767 1 2757 2774 2776
= 0 2765
add0 59
law 2779
subst 2778 2764 59 2780 2776
subst 2763 2764 2758 2777 2781
= 2761 70
refl 2756
law 2784
subst 2783 2 0 1058 2785
subst 2762 59 2758 2782 2786
mp 2759 2760 2787
* 96 2208
= 2789 0
* 20 12
s 21
* 96 2792
= 2793 0
+ 68 20
* 96 21
+ 2796 96
= 2797 0
+ 71 20
* 96 20
+ 2800 1644
+ 2801 96
= 2802 0
+ 70 20
+ 69 2804
+ 1644 96
+ 2800 2806
+ 2800 0
= 2807 2808
* 96 9
= 0 2810
mulS 20 0
law 2812
refl 2751
law 2814
subst 2811 2751 2804 2813 2815
refl 2805
law 2817
subst 2809 2804 2751 2816 2818
+ 2801 0
+ 2800 1646
= 2820 2821
* 111 96
+ 2823 8
+ 2824 0
+ 2823 11
= 2825 2826
all 2827
spec 26 69 255
spec 2828 70 2829
spec 2822 20 2830
subst 2803 2805 2752 2819 2831
= 2797 1891
refl 2795
law 2834
subst 2833 68 71 255 2835
subst 2798 2799 2752 2832 2836
mulS 20 11
law 2838
subst 2794 2795 2752 2837 2839
* 96 0
= 2789 2841
addS 8 0
law 2843
refl 2750
law 2845
subst 2842 2194 12 2844 2846
subst 2790 2791 2752 2840 2847
intro 2848
gen 2849
mp 2755 2788 2850
gen 2851
gen 2852
mp 75 2749 2853
intro 2854
* 8 147
* 147 8
= 2856 2857
imp 65 2858
all 2859
* 0 1
= 2861 51
ind 65
= 2757 0
= 0 359
refl 51
law 2866
subst 2865 51 1 845 2867
mul0 0
law 2869
subst 2864 1 51 2868 2870
mp 2862 2863 2871
* 20 9
= 2873 0
+ 59 8
+ 69 20
= 2876 0
+ 64 8
* 9 20
= 0 2879
spec 62 0 255
spec 61 8 2881
refl 2857
law 2883
subst 2880 2857 2878 2882 2884
= 2876 45
refl 2875
law 2887
subst 2886 59 64 255 2888
subst 2877 2878 2857 2885 2889
mulS 8 0
law 2891
subst 2874 2875 2857 2890 2892
intro 2893
gen 2894
mp 2860 2872 2895
gen 2896
mp 67 2855 2897
intro 2898
* 9 147
+ 2856 147
= 2900 2901
imp 61 2902
all 2903
* 147 1
+ 2861 1
= 2905 2906
ind 61
* 9 1
= 2909 0
+ 2757 1
= 0 2911
add0 2861
law 2913
refl 2906
law 2915
subst 2912 2906 2861 2914 2916
= 0 2757
refl 2861
law 2919
subst 2918 2861 1 2870 2920
subst 1220 2861 2906 2917 2921
mul0 147
law 2923
subst 2910 1 2906 2922 2924
mp 2907 2908 2925
* 130 9
= 2927 0
+ 58 9
* 130 8
+ 2930 130
= 2931 0
+ 60 9
+ 69 8
+ 2934 130
= 2935 0
+ 60 8
s 2937
+ 2934 20
s 2939
= 2940 0
+ 2875 0
s 2942
+ 2876 8
s 2944
= 2945 0
+ 2875 147
+ 2876 9
= 2948 2196
= 0 2873
refl 2856
law 2951
subst 2950 2856 2875 2892 2952
refl 2947
law 2954
subst 2949 2875 2856 2953 2955
= 0 2948
addS 2875 0
law 2958
subst 2957 2947 2943 2959 2955
subst 2946 2947 2901 2956 2960
= 2940 147
+ 2934 0
+ 2766 8
= 2963 2964
+ 2800 8
+ 2966 0
+ 2808 8
= 2967 2968
all 2969
spec 32 59 255
spec 2970 0 2971
spec 2965 8 2972
refl 2938
law 2974
subst 2962 2937 2942 2973 2975
subst 2941 2943 2901 2961 2976
addS 60 8
law 2978
subst 2936 2938 2901 2977 2979
= 2931 2200
refl 2929
law 2982
subst 2981 58 60 255 2983
subst 2932 2933 2901 2980 2984
mulS 9 0
law 2986
subst 2928 2929 2901 2985 2987
intro 2988
gen 2989
mp 2904 2926 2990
gen 2991
mp 63 2899 2992
intro 2993
* 54 147
= 2995 147
imp 56 2996
all 2997
* 54 1
= 2999 1
ind 56
mul0 54
law 3002
mp 3000 3001 3003
* 54 9
= 3005 0
+ 349 54
= 3007 0
s 535
+ 349 1
s 3010
= 3011 0
s 55
s 349
= 3014 147
refl 3013
law 3016
subst 3015 55 0 255 3017
= 3011 147
add0 55
law 3020
refl 3009
law 3022
subst 3019 535 55 3021 3023
subst 3012 3013 147 3018 3024
addS 55 1
law 3026
subst 3008 3009 147 3025 3027
mulS 54 0
law 3029
subst 3006 537 147 3028 3030
intro 3031
gen 3032
mp 2998 3004 3033
mp 57 2994 3034
intro 3035
* 1 147
= 3037 1
imp 52 3038
all 3039
* 1 1
= 3041 1
ind 52
mul0 1
law 3044
mp 3042 3043 3045
* 1 9
= 3047 0
+ 359 1
= 3049 0
add0 51
law 3051
subst 3050 51 1 255 3052
mulS 1 0
law 3054
subst 3048 718 1 3053 3055
intro 3056
gen 3057
mp 3040 3046 3058
mp 53 3036 3059
intro 3060
= 97 28
= 96 20
imp 3062 3063
= 112 11
imp 3065 994
all 3066
spec 43 20 255
spec 3067 8 3068
spec 3064 0 3069
= 2308 0
spec 17 8 1864
subst 3071 16 11 3072 255
subst 573 45 11 3073 2351
mp 39 3070 3074
intro 3075
gen 3076
gen 3077
gen 3078
mp 50 3061 3079
intro 3080
+ 20 147
= 3082 2194
imp 3083 40
imp 41 3084
all 3085
= 814 2
imp 3087 88
ind 41
subst 2691 2 0 1058 255
subst 179 814 0 3090 2215
intro 3091
mp 3088 3089 3092
= 2303 12
inj 28 11
law 3095
+ 96 9
= 3097 0
subst 3098 2194 12 2844 255
= 0 3097
addS 20 0
law 3101
refl 3082
law 3103
subst 3100 3082 2303 3102 3104
subst 2306 3082 12 3099 3105
mp 3094 3096 3106
mp 39 255 3107
intro 3108
intro 3109
gen 3110
mp 3086 3093 3111
gen 3112
gen 3113
mp 44 3081 3114
intro 3115
+ 96 21
= 3117 0
+ 180 8
= 3119 0
+ 1885 0
+ 1886 0
+ 20 97
= 3122 3123
spec 2483 20 2484
spec 3124 0 3125
= 3119 16
spec 2319 8 2320
refl 22
law 3129
subst 3127 21 1885 3128 3130
subst 3120 3121 34 3126 3131
= 0 3119
+ 180 0
+ 96 28
= 3134 3135
= 2619 2526
all 3137
spec 26 20 255
spec 3138 8 3139
spec 3136 0 3140
subst 3133 22 23 3141 3130
subst 3118 22 34 3132 3142
gen 3143
gen 3144
gen 3145
mp 38 3116 3146
intro 3147
+ 20 16
+ 119 20
= 0 3150
spec 3138 0 3139
spec 2482 8 3152
refl 29
law 3154
subst 3151 29 3149 3153 3155
= 3117 97
refl 23
law 3158
subst 3157 11 16 2225 3159
subst 3118 3149 29 3156 3160
subst 3120 23 29 3161 3141
gen 3162
gen 3163
gen 3164
mp 33 3148 3165
intro 3166
+ 21 147
+ 20 2194
= 3168 3169
imp 24 3170
all 3171
+ 11 1
+ 8 2
= 3173 3174
ind 24
+ 21 1
= 3177 0
= 21 28
= 0 814
refl 2
law 3181
subst 3180 2 0 1058 3182
refl 11
law 3184
subst 3179 0 2 3183 3185
add0 11
law 3187
subst 3178 11 3174 3186 3188
mp 3175 3176 3189
+ 180 9
= 3191 0
s 22
s 3119
= 3194 0
s 23
s 3117
= 3197 0
+ 20 12
+ 96 2792
= 3200 97
= 0 2208
subst 3202 2194 12 2844 2272
refl 3199
law 3204
subst 3201 12 2194 3203 3205
= 0 3200
addS 20 11
law 3208
subst 3207 3199 3196 3209 3205
subst 3198 3199 3169 3206 3210
= 3194 147
refl 3193
law 3213
subst 3212 22 23 255 3214
subst 3195 3196 3169 3211 3215
addS 21 0
law 3217
subst 3192 3193 3169 3216 3218
intro 3219
gen 3220
mp 3172 3190 3221
gen 3222
gen 3223
mp 27 3167 3224
intro 3225
+ 147 8
= 2194 3227
imp 17 3228
all 3229
= 2 5
ind 17
= 0 808
refl 5
law 3234
subst 3233 5 0 1848 3235
subst 2689 0 5 3236 1058
mp 3231 3232 3237
= 2792 0
s 16
+ 9 20
= 0 3241
spec 14 0 255
spec 13 8 3243
refl 3227
law 3245
subst 3242 3227 3240 3244 3246
= 2792 147
refl 12
law 3249
subst 3248 11 16 255 3250
subst 3239 3240 3227 3247 3251
subst 2209 12 3227 3252 2844
intro 3253
gen 3254
mp 3230 3238 3255
gen 3256
mp 19 3226 3257
intro 3258
+ 9 147
s 2194
= 3260 3261
imp 13 3262
all 3263
+ 147 1
= 3265 1869
ind 13
+ 9 1
= 3268 0
subst 2161 0 2 3183 2183
add0 147
law 3271
subst 3269 147 1869 3270 3272
mp 3266 3267 3273
+ 130 9
= 3275 0
s 10
s 2210
= 3278 0
s 12
s 2792
= 3281 147
refl 3280
law 3283
subst 3282 12 2194 3203 3284
= 3278 147
refl 3277
law 3287
subst 3286 10 12 255 3288
subst 3279 3280 3261 3285 3289
addS 9 0
law 3291
subst 3276 3277 3261 3290 3292
intro 3293
gen 3294
mp 3264 3274 3295
gen 3296
mp 15 3259 3297
intro 3298
+ 1 147
= 3300 147
imp 6 3301
all 3302
ind 6
mp 609 3304 822
+ 1 9
= 3306 0
s 5
s 808
= 3309 147
refl 3308
law 3311
subst 3310 5 0 255 3312
addS 1 0
law 3314
subst 3307 3308 147 3313 3315
intro 3316
gen 3317
mp 3303 3305 3318
mp 7 3299 3319
intro 3320
gen 1058
mp 4 3321 3322"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 + n2)) + n4) = (n0 + n3)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n0 + n2)) + n4) = (n0 + n3)))))))))) :=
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
