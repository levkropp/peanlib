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
  peanis_table% "v n1
z
= 0 1
v n0
v n2
= 3 4
imp 2 5
s 1
+ 7 3
= 8 4
bot
imp 9 10
all 11
imp 12 10
s 0
+ 14 3
= 15 4
imp 16 10
all 17
imp 18 10
* 4 3
+ 20 0
v n3
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 6 31
imp 32 10
s 22
+ 34 3
= 35 4
imp 36 10
all 37
imp 38 10
imp 39 5
imp 33 40
all 41
all 42
all 43
= 22 1
v n4
= 4 46
imp 45 47
= 8 46
imp 49 10
all 50
imp 51 10
= 35 46
imp 53 10
all 54
imp 55 10
* 46 3
+ 57 22
v n5
= 58 59
imp 60 10
all 61
imp 62 10
imp 63 10
imp 56 64
imp 65 10
imp 52 66
imp 67 10
imp 48 68
imp 69 10
+ 59 46
= 0 71
imp 45 72
s 4
+ 74 3
= 75 46
imp 76 10
all 77
imp 78 10
+ 57 4
v n6
+ 81 59
= 80 82
imp 83 10
all 84
imp 85 10
imp 86 10
imp 79 87
imp 88 10
imp 52 89
imp 90 10
imp 73 91
imp 92 10
+ 59 4
= 3 94
imp 45 95
= 15 46
imp 97 10
all 98
imp 99 10
+ 57 0
+ 81 22
= 101 102
imp 103 10
all 104
imp 105 10
imp 106 10
imp 100 107
imp 108 10
imp 52 109
imp 110 10
imp 96 111
imp 112 10
= 0 3
imp 113 114
imp 93 115
imp 70 116
all 117
all 118
all 119
all 120
all 121
all 122
= 4 1
= 0 22
imp 124 125
= 8 22
imp 127 10
all 128
imp 129 10
= 75 22
imp 131 10
all 132
imp 133 10
* 22 3
+ 135 4
= 136 46
imp 137 10
all 138
imp 139 10
imp 140 10
imp 134 141
imp 142 10
imp 130 143
imp 144 10
imp 126 145
imp 146 10
= 3 0
imp 124 148
= 15 22
imp 150 10
all 151
imp 152 10
+ 135 0
= 154 4
imp 155 10
all 156
imp 157 10
imp 158 10
imp 153 159
imp 160 10
imp 130 161
imp 162 10
imp 149 163
imp 164 10
imp 165 148
imp 147 166
all 167
all 168
all 169
all 170
= 35 81
imp 172 10
all 173
imp 174 10
s 59
+ 176 3
= 177 81
imp 178 10
all 179
imp 180 10
+ 46 22
= 182 59
+ 22 0
= 184 4
= 59 1
+ 4 46
= 3 187
imp 186 188
= 8 81
imp 190 10
all 191
imp 192 10
= 15 81
imp 194 10
all 195
imp 196 10
* 81 3
+ 198 0
+ 22 59
= 199 200
imp 201 10
all 202
imp 203 10
imp 204 10
imp 197 205
imp 206 10
imp 193 207
imp 208 10
imp 189 209
imp 210 10
imp 211 148
imp 185 212
imp 183 213
imp 181 214
imp 175 215
all 216
all 217
all 218
all 219
all 220
all 221
= 81 1
+ 59 22
= 4 224
imp 223 225
v n7
= 8 227
imp 228 10
all 229
imp 230 10
= 35 227
imp 232 10
all 233
imp 234 10
* 227 3
+ 236 22
+ 81 46
= 237 238
imp 239 10
all 240
imp 241 10
imp 242 10
imp 235 243
imp 244 10
imp 231 245
imp 246 10
imp 226 247
imp 248 10
= 0 187
imp 223 250
= 75 227
imp 252 10
all 253
imp 254 10
+ 236 4
= 256 200
imp 257 10
all 258
imp 259 10
imp 260 10
imp 255 261
imp 262 10
imp 231 263
imp 264 10
imp 251 265
imp 266 10
+ 59 182
= 3 268
imp 223 269
= 15 227
imp 271 10
all 272
imp 273 10
+ 236 0
+ 81 71
= 275 276
imp 277 10
all 278
imp 279 10
imp 280 10
imp 274 281
imp 282 10
imp 231 283
imp 284 10
imp 270 285
imp 286 10
imp 287 114
imp 267 288
imp 249 289
all 290
all 291
all 292
all 293
all 294
all 295
all 296
+ 0 3
= 298 4
+ 3 0
= 300 4
imp 299 301
all 302
all 303
all 304
* 4 0
= 3 306
imp 124 307
* 22 4
= 154 309
imp 310 10
all 311
imp 312 10
imp 313 10
imp 153 314
imp 315 10
imp 130 316
imp 317 10
imp 308 318
imp 319 10
= 3 1
imp 320 321
all 322
all 323
all 324
= 46 1
= 4 22
imp 326 327
= 8 59
imp 329 10
all 330
imp 331 10
= 35 59
imp 333 10
all 334
imp 335 10
* 59 3
+ 337 22
= 338 46
imp 339 10
all 340
imp 341 10
imp 342 10
imp 336 343
imp 344 10
imp 332 345
imp 346 10
imp 328 347
imp 348 10
+ 4 0
= 350 46
= 3 184
imp 326 352
= 15 59
imp 354 10
all 355
imp 356 10
+ 337 0
+ 46 4
= 358 359
imp 360 10
all 361
imp 362 10
imp 363 10
imp 357 364
imp 365 10
imp 332 366
imp 367 10
imp 353 368
imp 369 10
imp 370 321
imp 351 371
imp 349 372
all 373
all 374
all 375
all 376
all 377
= 0 74
s 3
= 380 0
imp 381 5
imp 379 382
all 383
all 384
all 385
imp 386 10
imp 378 387
imp 388 10
imp 389 10
imp 325 390
imp 391 10
imp 392 10
imp 305 393
imp 394 10
imp 395 10
imp 297 396
imp 397 10
imp 398 10
imp 222 399
imp 400 10
imp 401 10
imp 171 402
imp 403 10
imp 404 10
imp 123 405
imp 406 10
imp 407 10
imp 44 408
imp 409 10"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
imp 216 193
all 217
= 7 17
imp 219 80
all 220
imp 221 80
imp 196 222
all 223
all 224
s 123
+ 226 1
v n5
s 228
= 227 229
imp 230 80
all 231
imp 232 80
* 226 5
+ 234 108
= 235 228
* 226 1
+ 237 17
= 238 228
imp 239 200
imp 236 240
imp 233 241
all 242
all 243
all 244
all 245
all 246
all 247
s 108
+ 249 1
= 250 228
imp 251 80
all 252
imp 253 80
* 123 108
+ 255 17
= 256 228
imp 257 80
imp 254 258
imp 259 80
= 7 228
imp 261 80
all 262
imp 263 80
* 123 5
+ 265 1
= 266 228
imp 267 80
imp 264 268
imp 269 80
= 108 5
= 17 1
imp 272 80
imp 271 273
imp 274 80
imp 270 275
imp 260 276
all 277
all 278
all 279
all 280
all 281
all 282
= 17 0
= 5 108
imp 284 285
= 212 108
imp 287 80
all 288
imp 289 80
= 165 108
imp 291 80
all 292
imp 293 80
* 108 1
+ 295 17
= 296 123
imp 297 80
all 298
imp 299 80
imp 300 80
imp 294 301
imp 302 80
imp 290 303
imp 304 80
imp 286 305
imp 306 80
= 1 108
imp 284 308
= 7 108
imp 310 80
all 311
imp 312 80
+ 295 5
= 314 123
imp 315 80
all 316
imp 317 80
imp 318 80
imp 313 319
imp 320 80
imp 290 321
imp 322 80
imp 309 323
imp 324 80
imp 325 100
imp 307 326
all 327
all 328
all 329
all 330
+ 66 1
= 332 108
imp 333 80
imp 313 334
imp 335 80
imp 336 325
all 337
all 338
all 339
all 340
= 5 0
= 1 17
imp 342 343
= 212 17
imp 345 80
all 346
imp 347 80
+ 67 5
= 349 108
imp 350 80
all 351
imp 352 80
imp 353 80
imp 222 354
imp 355 80
imp 348 356
imp 357 80
imp 344 358
imp 359 80
= 250 17
imp 361 80
all 362
imp 363 80
imp 364 343
imp 360 365
all 366
all 367
all 368
= 25 66
imp 370 80
all 371
imp 372 80
imp 216 373
all 374
all 375
= 67 5
imp 377 80
all 378
imp 379 80
imp 188 104
imp 380 381
all 382
all 383
= 8 0
imp 385 80
all 386
imp 387 80
imp 388 187
all 389
= 295 17
imp 391 80
all 392
imp 393 80
= 295 18
imp 395 80
all 396
imp 397 80
= 295 5
imp 399 80
all 400
imp 401 80
imp 398 402
imp 394 403
all 404
all 405
all 406
imp 398 394
imp 402 408
all 409
all 410
all 411
+ 17 144
+ 0 295
= 413 414
imp 415 80
all 416
imp 417 80
imp 418 80
all 419
imp 420 80
imp 421 380
all 422
all 423
+ 17 123
* 228 5
+ 425 426
+ 17 108
* 228 1
+ 428 429
= 427 430
imp 431 80
all 432
imp 433 80
imp 434 80
all 435
imp 436 80
+ 123 426
+ 108 429
= 438 439
imp 440 80
all 441
imp 442 80
imp 443 80
all 444
imp 445 80
imp 437 446
all 447
all 448
all 449
all 450
+ 108 265
* 123 1
+ 17 453
= 452 454
imp 455 80
all 456
imp 457 80
imp 458 80
all 459
imp 460 80
+ 17 265
+ 108 453
= 462 463
imp 464 80
all 465
imp 466 80
imp 467 80
all 468
imp 469 80
imp 461 470
all 471
all 472
all 473
imp 446 437
all 475
all 476
all 477
all 478
imp 380 421
all 480
all 481
+ 108 17
+ 483 453
= 452 484
imp 485 80
all 486
imp 487 80
imp 488 80
all 489
imp 490 80
imp 491 402
imp 402 491
imp 493 80
imp 492 494
imp 495 80
all 496
all 497
all 498
+ 428 1
= 500 5
imp 501 80
all 502
imp 503 80
imp 182 504
imp 461 505
all 506
all 507
all 508
+ 5 108
= 165 510
imp 511 80
all 512
imp 513 80
imp 514 104
imp 461 515
all 516
all 517
all 518
imp 313 100
imp 294 520
imp 461 521
all 522
all 523
all 524
+ 108 426
+ 17 429
= 526 527
imp 528 80
all 529
imp 530 80
imp 531 80
all 532
imp 533 80
= 438 527
imp 535 80
all 536
imp 537 80
imp 538 80
all 539
imp 540 80
imp 534 541
imp 446 542
all 543
all 544
all 545
all 546
= 212 6
imp 548 80
all 549
imp 550 80
all 551
= 7 249
imp 553 80
all 554
imp 555 80
* 249 1
+ 557 5
= 558 17
imp 559 80
all 560
imp 561 80
imp 562 80
imp 556 563
imp 564 80
imp 565 80
all 566
imp 567 80
all 568
all 569
imp 336 80
all 571
imp 572 80
imp 573 80
all 574
imp 575 80
imp 216 576
all 577
all 578
imp 284 342
= 7 123
imp 581 80
all 582
imp 583 80
* 108 17
+ 585 1
= 586 123
imp 587 80
imp 584 588
imp 589 80
imp 590 80
all 591
imp 592 80
imp 290 593
imp 594 80
imp 580 595
imp 596 80
imp 336 597
all 598
all 599
all 600
all 601
imp 342 187
imp 348 573
imp 604 80
imp 603 605
imp 606 80
imp 607 80
all 608
imp 609 80
all 610
all 611
imp 325 336
imp 597 613
imp 290 614
all 615
all 616
all 617
all 618
imp 325 333
imp 597 620
all 621
all 622
all 623
all 624
+ 123 295
= 413 626
imp 627 80
all 628
imp 629 80
imp 630 80
all 631
imp 632 80
imp 360 633
all 634
all 635
all 636
+ 17 295
= 413 638
imp 639 80
all 640
imp 641 80
imp 642 80
all 643
imp 644 80
all 645
all 646
* 0 5
+ 108 648
+ 17 48
= 649 650
imp 651 80
all 652
imp 653 80
imp 654 80
all 655
imp 656 80
imp 657 100
imp 100 657
imp 659 80
imp 658 660
imp 661 80
all 662
all 663
= 123 0
imp 665 285
= 212 228
imp 667 80
all 668
imp 669 80
= 165 228
imp 671 80
all 672
imp 673 80
+ 429 17
= 675 123
imp 676 80
all 677
imp 678 80
imp 679 80
imp 674 680
imp 681 80
imp 670 682
imp 683 80
imp 666 684
imp 685 80
imp 665 343
+ 429 5
= 688 108
imp 689 80
all 690
imp 691 80
imp 692 80
imp 264 693
imp 694 80
imp 670 695
imp 696 80
imp 687 697
imp 698 80
v n6
* 700 5
+ 228 701
* 700 1
+ 123 703
= 702 704
imp 705 80
all 706
imp 707 80
imp 708 80
all 709
imp 710 80
imp 711 100
imp 100 711
imp 713 80
imp 712 714
imp 715 80
imp 699 716
imp 686 717
all 718
all 719
all 720
all 721
all 722
= 108 0
= 17 123
imp 724 725
= 212 123
imp 727 80
all 728
imp 729 80
= 250 123
imp 731 80
all 732
imp 733 80
+ 453 108
= 735 228
imp 736 80
all 737
imp 738 80
imp 739 80
imp 734 740
imp 741 80
imp 730 742
imp 743 80
imp 726 744
imp 745 80
+ 228 123
= 5 747
imp 724 748
= 165 123
imp 750 80
all 751
imp 752 80
+ 453 17
+ 700 228
= 754 755
imp 756 80
all 757
imp 758 80
imp 759 80
imp 753 760
imp 761 80
imp 730 762
imp 763 80
imp 749 764
imp 765 80
+ 228 17
= 1 767
imp 724 768
+ 453 5
+ 700 108
= 770 771
imp 772 80
all 773
imp 774 80
imp 775 80
imp 584 776
imp 777 80
imp 730 778
imp 779 80
imp 769 780
imp 781 80
imp 782 100
imp 766 783
imp 746 784
all 785
all 786
all 787
all 788
all 789
all 790
= 1 5
imp 284 792
= 314 17
imp 794 80
all 795
imp 796 80
imp 797 80
imp 313 798
imp 799 80
imp 290 800
imp 801 80
imp 793 802
imp 803 80
imp 804 792
imp 307 805
all 806
all 807
all 808
all 809
s 131
+ 811 1
= 812 18
imp 813 80
all 814
imp 815 80
imp 816 364
all 817
all 818
all 819
= 250 700
imp 821 80
all 822
imp 823 80
+ 229 1
= 825 700
imp 826 80
all 827
imp 828 80
+ 123 108
= 830 228
= 131 17
= 228 0
= 1 425
imp 833 834
= 212 700
imp 836 80
all 837
imp 838 80
= 7 700
imp 840 80
all 841
imp 842 80
+ 703 5
+ 108 228
= 844 845
imp 846 80
all 847
imp 848 80
imp 849 80
imp 843 850
imp 851 80
imp 839 852
imp 853 80
imp 835 854
imp 855 80
imp 856 792
imp 832 857
imp 831 858
imp 829 859
imp 824 860
all 861
all 862
all 863
all 864
all 865
all 866
+ 129 426
+ 483 429
= 868 869
imp 870 80
all 871
imp 872 80
imp 873 80
all 874
imp 875 80
imp 446 876
all 877
all 878
all 879
all 880
= 700 0
+ 228 108
= 17 883
imp 882 884
v n7
= 212 886
imp 887 80
all 888
imp 889 80
= 250 886
imp 891 80
all 892
imp 893 80
* 886 1
+ 895 108
+ 700 123
= 896 897
imp 898 80
all 899
imp 900 80
imp 901 80
imp 894 902
imp 903 80
imp 890 904
imp 905 80
imp 885 906
imp 907 80
= 5 425
imp 882 909
= 165 886
imp 911 80
all 912
imp 913 80
+ 895 17
= 915 845
imp 916 80
all 917
imp 918 80
imp 919 80
imp 914 920
imp 921 80
imp 890 922
imp 923 80
imp 910 924
imp 925 80
+ 228 830
= 1 927
imp 882 928
= 7 886
imp 930 80
all 931
imp 932 80
+ 895 5
+ 700 747
= 934 935
imp 936 80
all 937
imp 938 80
imp 939 80
imp 933 940
imp 941 80
imp 890 942
imp 943 80
imp 929 944
imp 945 80
imp 946 100
imp 926 947
imp 908 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
= 13 17
imp 197 957
all 958
all 959
all 960
imp 360 80
all 962
imp 963 80
all 964
all 965
= 349 0
imp 967 80
all 968
imp 969 80
imp 970 80
imp 222 971
imp 972 80
imp 348 973
imp 974 80
imp 603 975
imp 976 80
imp 977 187
all 978
all 979
= 67 108
imp 981 80
all 982
imp 983 80
imp 187 984
imp 984 187
imp 986 80
imp 985 987
imp 988 80
imp 360 989
all 990
all 991
all 992
= 1 66
imp 284 994
= 314 585
imp 996 80
all 997
imp 998 80
imp 999 80
imp 313 1000
imp 1001 80
imp 290 1002
imp 1003 80
imp 995 1004
imp 1005 80
imp 1006 187
all 1007
all 1008
all 1009
= 17 108
imp 665 1011
+ 429 108
= 1013 123
imp 1014 80
all 1015
imp 1016 80
imp 1017 80
imp 254 1018
imp 1019 80
imp 670 1020
imp 1021 80
imp 1012 1022
imp 1023 80
= 18 123
= 1 131
imp 665 1026
= 688 129
imp 1028 80
all 1029
imp 1030 80
imp 1031 80
imp 264 1032
imp 1033 80
imp 670 1034
imp 1035 80
imp 1027 1036
imp 1037 80
imp 1038 187
imp 1025 1039
imp 1024 1040
all 1041
all 1042
all 1043
all 1044
all 1045
= 5 164
= 189 5
imp 1048 343
imp 1047 1049
all 1050
all 1051
all 1052
imp 1053 80
imp 1046 1054
imp 1055 80
imp 1056 80
imp 1010 1057
imp 1058 80
imp 1059 80
imp 961 1060
imp 1061 80
imp 1062 80
imp 956 1063
imp 1064 80
imp 1065 80
imp 867 1066
imp 1067 80
imp 1068 80
imp 810 1069
imp 1070 80
imp 1071 80
imp 791 1072
imp 1073 80
hyp
mp 369 1075 1075
mp 791 1075 1075
mp 810 1075 1075
mp 867 1075 1075
mp 956 1075 1075
mp 961 1075 1075
mp 1010 1075 1075
mp 1046 1075 1075
mp 1053 1083 1075
intro 1084
mp 1056 1082 1085
intro 1086
mp 1059 1081 1087
intro 1088
mp 1062 1080 1089
intro 1090
mp 1065 1079 1091
intro 1092
mp 1068 1078 1093
intro 1094
mp 1071 1077 1095
intro 1096
mp 1074 1076 1097
intro 1098
intro 1099
+ 51 17
= 212 1101
+ 1 108
= 13 1103
imp 1104 285
spec 46 1 1075
spec 45 17 1106
spec 1105 51 1107
+ 51 5
= 1109 1
= 6 1
= 249 1
+ 17 51
= 109 1103
spec 15 17 1075
spec 1114 51 1115
+ 108 51
= 1 1117
= 1117 1
+ 17 0
s 1120
+ 108 0
s 1122
= 1123 189
add0 17
law 1125
refl 1121
law 1127
subst 1124 1120 17 1126 1128
addS 17 0
law 1130
subst 1119 1121 164 1129 1131
refl 1113
law 1133
subst 1118 1113 164 1132 1134
subst 1112 1113 1101 1116 1135
subst 272 164 1101 1136 1075
subst 1111 5 1101 1137 1075
= 1 6
+ 1 51
spec 15 1 1075
spec 14 51 1141
+ 5 51
= 1 1143
= 1143 1
+ 1 0
s 1146
+ 5 0
s 1148
= 1149 189
add0 1
law 1151
refl 1147
law 1153
subst 1150 1146 1 1152 1154
addS 1 0
law 1156
subst 1145 1147 189 1155 1157
refl 1140
law 1159
subst 1144 1140 189 1158 1160
subst 1111 1140 212 1142 1161
refl 189
law 1163
subst 1139 189 212 1162 1164
subst 1110 189 1101 1138 1165
mp 1102 1108 1166
intro 1167
intro 1168
gen 1169
gen 1170
gen 1171
mp 1053 1100 1172
intro 1173
= 429 228
imp 1175 80
all 1176
imp 1177 80
= 1 228
imp 833 1179
= 844 700
imp 1181 80
all 1182
imp 1183 80
imp 1184 80
imp 843 1185
imp 1186 80
imp 839 1187
imp 1188 80
imp 1180 1189
imp 1190 80
imp 1191 80
all 1192
= 1 700
imp 342 1194
= 349 886
imp 1196 80
all 1197
imp 1198 80
imp 1199 80
imp 222 1200
imp 1201 80
imp 348 1202
imp 1203 80
imp 1195 1204
imp 1205 80
imp 1206 80
all 1207
imp 1208 80
spec 965 123 1075
spec 1209 123 1210
* 886 5
+ 897 1212
+ 886 895
= 1213 1214
imp 1215 80
all 1216
imp 1217 80
imp 1218 80
all 1219
imp 1220 80
imp 1221 100
imp 100 1221
imp 1223 80
imp 1222 1224
= 5 129
imp 833 1226
= 165 700
imp 1228 80
all 1229
imp 1230 80
+ 703 17
= 1232 883
imp 1233 80
all 1234
imp 1235 80
imp 1236 80
imp 1231 1237
imp 1238 80
imp 839 1239
imp 1240 80
imp 1227 1241
imp 1242 80
imp 882 1194
= 934 886
imp 1245 80
all 1246
imp 1247 80
imp 1248 80
imp 933 1249
imp 1250 80
imp 890 1251
imp 1252 80
imp 1244 1253
imp 1254 80
+ 886 228
v n8
* 1257 5
+ 1256 1258
* 1257 1
+ 1257 1260
= 1259 1261
imp 1262 80
all 1263
imp 1264 80
imp 1265 80
all 1266
imp 1267 80
imp 1268 272
imp 272 1268
imp 1270 80
imp 1269 1271
imp 1272 80
imp 1255 1273
imp 908 1274
= 886 0
= 5 897
imp 1276 1277
= 212 1257
imp 1279 80
all 1280
imp 1281 80
= 165 1257
imp 1283 80
all 1284
imp 1285 80
+ 1260 17
= 1287 1256
imp 1288 80
all 1289
imp 1290 80
imp 1291 80
imp 1286 1292
imp 1293 80
imp 1282 1294
imp 1295 80
imp 1278 1296
imp 1297 80
= 1 886
imp 1276 1299
= 7 1257
imp 1301 80
all 1302
imp 1303 80
+ 1260 5
= 1305 1257
imp 1306 80
all 1307
imp 1308 80
imp 1309 80
imp 1304 1310
imp 1311 80
imp 1282 1312
imp 1313 80
imp 1300 1314
imp 1315 80
+ 1257 700
v n9
* 1318 5
+ 1317 1319
* 1318 1
+ 1318 1321
= 1320 1322
imp 1323 80
all 1324
imp 1325 80
imp 1326 80
all 1327
imp 1328 80
imp 1329 100
imp 100 1329
imp 1331 80
imp 1330 1332
imp 1333 80
imp 1316 1334
imp 1298 1335
all 1336
= 1257 0
= 5 1256
imp 1338 1339
= 212 1318
imp 1341 80
all 1342
imp 1343 80
= 165 1318
imp 1345 80
all 1346
imp 1347 80
+ 1321 17
= 1349 1317
imp 1350 80
all 1351
imp 1352 80
imp 1353 80
imp 1348 1354
imp 1355 80
imp 1344 1356
imp 1357 80
imp 1340 1358
imp 1359 80
imp 1338 343
= 7 1318
imp 1362 80
all 1363
imp 1364 80
+ 1321 5
= 1366 108
imp 1367 80
all 1368
imp 1369 80
imp 1370 80
imp 1365 1371
imp 1372 80
imp 1344 1373
imp 1374 80
imp 1361 1375
imp 1376 80
+ 1318 886
v n10
* 1379 5
+ 1378 1380
* 1379 1
+ 123 1382
= 1381 1383
imp 1384 80
all 1385
imp 1386 80
imp 1387 80
all 1388
imp 1389 80
imp 1390 100
imp 100 1390
imp 1392 80
imp 1391 1393
imp 1394 80
imp 1377 1395
imp 1360 1396
all 1397
all 1398
= 1318 0
imp 1400 285
= 212 1379
imp 1402 80
all 1403
imp 1404 80
= 165 1379
imp 1406 80
all 1407
imp 1408 80
+ 1382 17
= 1410 123
imp 1411 80
all 1412
imp 1413 80
imp 1414 80
imp 1409 1415
imp 1416 80
imp 1405 1417
imp 1418 80
imp 1401 1419
imp 1420 80
imp 1400 343
= 7 1379
imp 1423 80
all 1424
imp 1425 80
+ 1382 5
= 1427 108
imp 1428 80
all 1429
imp 1430 80
imp 1431 80
imp 1426 1432
imp 1433 80
imp 1405 1434
imp 1435 80
imp 1422 1436
imp 1437 80
v n11
* 1439 5
+ 228 1440
* 1439 1
+ 123 1442
= 1441 1443
imp 1444 80
all 1445
imp 1446 80
imp 1447 80
all 1448
imp 1449 80
imp 1450 100
imp 100 1450
imp 1452 80
imp 1451 1453
imp 1454 80
imp 1438 1455
imp 1421 1456
all 1457
all 1458
all 1459
spec 722 228 1075
spec 1460 129 1461
spec 1399 228 1462
spec 1337 5 1463
spec 1275 1 1464
mp 1243 1465 1075
mp 1191 1466 1075
mp 1222 1075 1075
intro 1468
intro 1469
mp 1225 1467 1470
intro 1471
dne 1472
+ 17 1260
= 1259 1474
imp 1475 80
all 1476
imp 1477 80
imp 1478 80
all 1479
imp 1480 80
+ 17 1258
+ 755 1260
= 1482 1483
imp 1484 80
all 1485
imp 1486 80
imp 1487 80
all 1488
imp 1489 80
refl 129
law 1491
+ 700 1212
+ 228 895
= 1493 1494
imp 1495 80
all 1496
imp 1497 80
imp 1498 80
all 1499
imp 1500 80
+ 886 1258
+ 700 1260
= 1502 1503
imp 1504 80
all 1505
imp 1506 80
imp 1507 80
all 1508
imp 1509 80
+ 886 17
+ 1511 1258
+ 700 17
+ 1513 1260
= 1512 1514
imp 1515 80
all 1516
imp 1517 80
imp 1518 80
all 1519
imp 1520 80
imp 1510 1521
+ 1257 1319
+ 108 1321
= 1523 1524
imp 1525 80
all 1526
imp 1527 80
imp 1528 80
all 1529
imp 1530 80
+ 1257 17
+ 1532 1319
+ 483 1321
= 1533 1534
imp 1535 80
all 1536
imp 1537 80
imp 1538 80
all 1539
imp 1540 80
imp 1531 1541
all 1542
+ 123 1380
+ 108 1382
= 1544 1545
imp 1546 80
all 1547
imp 1548 80
imp 1549 80
all 1550
imp 1551 80
+ 129 1380
+ 483 1382
= 1553 1554
imp 1555 80
all 1556
imp 1557 80
imp 1558 80
all 1559
imp 1560 80
imp 1552 1561
all 1562
all 1563
spec 880 228 1075
spec 1564 123 1565
spec 1543 108 1566
spec 1522 17 1567
+ 228 1212
+ 700 895
= 1569 1570
imp 1571 80
all 1572
imp 1573 80
imp 1574 80
all 1575
imp 1576 80
+ 700 1258
= 1578 1474
imp 1579 80
all 1580
imp 1581 80
imp 1582 80
all 1583
imp 1584 80
= 1482 1503
imp 1586 80
all 1587
imp 1588 80
imp 1589 80
all 1590
imp 1591 80
imp 1585 1592
+ 108 1319
+ 17 1321
= 1594 1595
imp 1596 80
all 1597
imp 1598 80
imp 1599 80
all 1600
imp 1601 80
+ 17 1319
= 1603 1524
imp 1604 80
all 1605
imp 1606 80
imp 1607 80
all 1608
imp 1609 80
imp 1602 1610
all 1611
spec 473 228 1075
spec 1612 108 1613
spec 1593 123 1614
= 108 123
imp 833 1616
= 227 700
imp 1618 80
all 1619
imp 1620 80
+ 703 123
= 1622 228
imp 1623 80
all 1624
imp 1625 80
imp 1626 80
imp 1621 1627
imp 1628 80
imp 839 1629
imp 1630 80
imp 1617 1631
imp 1632 80
imp 882 1179
= 934 700
imp 1635 80
all 1636
imp 1637 80
imp 1638 80
imp 933 1639
imp 1640 80
imp 890 1641
imp 1642 80
imp 1634 1643
imp 1644 80
+ 886 1260
= 1482 1646
imp 1647 80
all 1648
imp 1649 80
imp 1650 80
all 1651
imp 1652 80
imp 1645 1653
+ 1257 295
= 413 1655
imp 1656 80
all 1657
imp 1658 80
imp 1659 80
all 1660
imp 1661 80
imp 1206 1662
all 1663
spec 636 123 1075
spec 1664 228 1665
spec 1654 108 1666
mp 1633 1667 1075
mp 1577 1615 1668
mp 1501 1568 1669
subst 1490 129 129 1492 1670
subst 1481 483 228 1075 1671
mp 1221 1473 1672
subst 272 1 0 1075 1673
intro 1674
= 703 700
imp 1676 80
all 1677
imp 1678 80
imp 187 1679
imp 1679 187
imp 1681 80
imp 1680 1682
= 895 886
imp 1684 80
all 1685
imp 1686 80
imp 187 1687
imp 1687 187
imp 1689 80
imp 1688 1690
imp 1691 80
imp 1255 1692
imp 342 1299
= 349 1257
imp 1695 80
all 1696
imp 1697 80
imp 1698 80
imp 222 1699
imp 1700 80
imp 348 1701
imp 1702 80
imp 1694 1703
imp 1704 80
= 67 1257
imp 1706 80
all 1707
imp 1708 80
imp 187 1709
imp 1709 187
imp 1711 80
imp 1710 1712
imp 1713 80
imp 1705 1714
all 1715
spec 992 228 1075
spec 1716 228 1717
spec 1693 1 1718
mp 1191 1719 1075
mp 1681 1075 1075
intro 1721
intro 1722
mp 1683 1720 1723
intro 1724
dne 1725
mp 1679 1726 1075
mp 187 1675 1727
mp 342 1075 1728
intro 1729
gen 1730
mp 1193 1211 1731
intro 1732
dne 1733
intro 1734
* 123 51
= 1736 123
spec 1176 51 1075
spec 53 123 1075
mp 1737 1738 1739
intro 1740
mp 1178 1735 1741
intro 1742
intro 1743
intro 1744
gen 1745
gen 1746
gen 1747
gen 1748
gen 1749
mp 1046 1174 1750
intro 1751
= 295 585
imp 1753 80
all 1754
imp 1755 80
imp 187 1756
imp 1756 187
imp 1758 80
imp 1757 1759
= 1 585
imp 724 1761
= 770 255
imp 1763 80
all 1764
imp 1765 80
imp 1766 80
imp 584 1767
imp 1768 80
imp 730 1769
imp 1770 80
imp 1762 1771
imp 1772 80
= 453 255
imp 1774 80
all 1775
imp 1776 80
imp 187 1777
imp 1777 187
imp 1779 80
imp 1778 1780
imp 1781 80
imp 1773 1782
= 1 255
imp 342 1784
* 228 123
= 349 1786
imp 1787 80
all 1788
imp 1789 80
imp 1790 80
imp 222 1791
imp 1792 80
imp 348 1793
imp 1794 80
imp 1785 1795
imp 1796 80
= 67 1786
imp 1798 80
all 1799
imp 1800 80
imp 187 1801
imp 1801 187
imp 1803 80
imp 1802 1804
imp 1805 80
imp 1797 1806
all 1807
spec 992 66 1075
spec 1808 17 1809
spec 1783 1 1810
mp 1006 1811 1075
mp 1758 1075 1075
intro 1813
intro 1814
mp 1760 1812 1815
intro 1816
dne 1817
= 66 66
spec 1754 5 1075
refl 66
law 1821
mp 1819 1820 1822
intro 1823
mp 1756 1818 1824
intro 1825
gen 1826
gen 1827
gen 1828
mp 1010 1752 1829
intro 1830
+ 123 144
= 1832 414
imp 1833 80
all 1834
imp 1835 80
imp 1836 80
all 1837
imp 1838 80
+ 0 453
= 462 1840
imp 1841 80
all 1842
imp 1843 80
imp 1844 80
all 1845
imp 1846 80
imp 1847 402
spec 423 5 1075
spec 1848 17 1849
+ 228 265
= 1851 454
imp 1852 80
all 1853
imp 1854 80
imp 1855 80
all 1856
imp 1857 80
+ 17 426
= 1859 439
imp 1860 80
all 1861
imp 1862 80
imp 1863 80
all 1864
imp 1865 80
imp 534 1866
all 1867
spec 473 5 1075
spec 1868 1 1869
spec 471 17 1870
+ 228 453
= 462 1872
imp 1873 80
all 1874
imp 1875 80
imp 1876 80
all 1877
imp 1878 80
imp 325 1879
= 1 123
imp 342 1881
= 349 228
imp 1883 80
all 1884
imp 1885 80
imp 1886 80
imp 222 1887
imp 1888 80
imp 348 1889
imp 1890 80
imp 1882 1891
imp 1892 80
+ 700 295
= 413 1894
imp 1895 80
all 1896
imp 1897 80
imp 1898 80
all 1899
imp 1900 80
imp 1893 1901
all 1902
spec 636 17 1075
spec 1903 5 1904
spec 1880 1 1905
mp 360 1906 1075
mp 633 1871 1907
subst 1858 1 0 1075 1908
mp 1839 1850 1909
intro 1910
mp 985 1075 1911
imp 284 187
= 314 0
imp 1914 80
all 1915
imp 1916 80
imp 1917 80
imp 313 1918
imp 1919 80
imp 290 1920
imp 1921 80
imp 1913 1922
imp 1923 80
imp 1924 80
all 1925
imp 977 80
all 1927
imp 1928 80
spec 965 0 1075
spec 1929 5 1930
imp 724 187
= 770 0
imp 1933 80
all 1934
imp 1935 80
imp 1936 80
imp 584 1937
imp 1938 80
imp 730 1939
imp 1940 80
imp 1932 1941
imp 1942 80
imp 1943 187
spec 979 17 1075
spec 1944 1 1945
mp 1924 1946 1075
= 1851 1840
imp 1948 80
all 1949
imp 1950 80
imp 1951 80
all 1952
imp 1953 80
imp 1954 100
imp 100 1954
imp 1956 80
imp 1955 1957
+ 700 426
+ 0 429
= 1959 1960
imp 1961 80
all 1962
imp 1963 80
imp 1964 80
all 1965
imp 1966 80
imp 1967 272
imp 272 1967
imp 1969 80
imp 1968 1970
imp 1971 80
imp 1943 1972
imp 746 1973
= 5 228
imp 665 1975
= 675 700
imp 1977 80
all 1978
imp 1979 80
imp 1980 80
imp 674 1981
imp 1982 80
imp 670 1983
imp 1984 80
imp 1976 1985
imp 1986 80
imp 665 187
= 688 0
imp 1989 80
all 1990
imp 1991 80
imp 1992 80
imp 264 1993
imp 1994 80
imp 670 1995
imp 1996 80
imp 1988 1997
imp 1998 80
+ 886 701
+ 0 703
= 2000 2001
imp 2002 80
all 2003
imp 2004 80
imp 2005 80
all 2006
imp 2007 80
imp 2008 100
imp 100 2008
imp 2010 80
imp 2009 2011
imp 2012 80
imp 1999 2013
imp 1987 2014
all 2015
= 5 700
imp 833 2017
= 1232 886
imp 2019 80
all 2020
imp 2021 80
imp 2022 80
imp 1231 2023
imp 2024 80
imp 839 2025
imp 2026 80
imp 2018 2027
imp 2028 80
imp 833 343
= 844 108
imp 2031 80
all 2032
imp 2033 80
imp 2034 80
imp 843 2035
imp 2036 80
imp 839 2037
imp 2038 80
imp 2030 2039
imp 2040 80
+ 1257 1212
+ 123 895
= 2042 2043
imp 2044 80
all 2045
imp 2046 80
imp 2047 80
all 2048
imp 2049 80
imp 2050 100
imp 100 2050
imp 2052 80
imp 2051 2053
imp 2054 80
imp 2041 2055
imp 2029 2056
all 2057
all 2058
imp 882 285
= 915 123
imp 2061 80
all 2062
imp 2063 80
imp 2064 80
imp 914 2065
imp 2066 80
imp 890 2067
imp 2068 80
imp 2060 2069
imp 2070 80
imp 882 343
= 934 108
imp 2073 80
all 2074
imp 2075 80
imp 2076 80
imp 933 2077
imp 2078 80
imp 890 2079
imp 2080 80
imp 2072 2081
imp 2082 80
+ 228 1258
+ 123 1260
= 2084 2085
imp 2086 80
all 2087
imp 2088 80
imp 2089 80
all 2090
imp 2091 80
imp 2092 100
imp 100 2092
imp 2094 80
imp 2093 2095
imp 2096 80
imp 2083 2097
imp 2071 2098
all 2099
all 2100
all 2101
spec 722 17 1075
spec 2102 108 2103
spec 2059 0 2104
spec 2016 5 2105
spec 1974 1 2106
mp 307 2107 1075
mp 1924 2108 1075
mp 1955 1075 1075
intro 2110
intro 2111
mp 1958 2109 2112
intro 2113
dne 2114
= 295 123
imp 2116 80
all 2117
imp 2118 80
= 453 5
imp 2120 80
all 2121
imp 2122 80
= 1859 1960
imp 2124 80
all 2125
imp 2126 80
imp 2127 80
all 2128
imp 2129 80
imp 2123 2130
spec 481 17 1075
spec 2131 108 2132
mp 2119 2133 1075
mp 1954 2115 2134
subst 272 1 0 1947 2135
mp 342 1075 2136
intro 2137
gen 2138
mp 1926 1931 2139
intro 2140
dne 2141
intro 2142
mp 986 1912 2143
intro 2144
intro 2145
gen 2146
gen 2147
gen 2148
mp 993 1831 2149
intro 2150
= 0 0
imp 342 2152
+ 67 0
= 2154 0
imp 2155 80
all 2156
imp 2157 80
imp 2158 80
imp 348 2159
imp 2160 80
imp 348 2161
imp 2162 80
imp 2153 2163
imp 2164 80
= 296 0
imp 2166 80
all 2167
imp 2168 80
imp 2169 80
imp 294 2170
imp 2171 80
imp 290 2172
imp 2173 80
imp 580 2174
imp 2175 80
imp 1924 100
imp 2176 2177
imp 724 342
= 754 0
imp 2180 80
all 2181
imp 2182 80
imp 2183 80
imp 753 2184
imp 2185 80
imp 730 2186
imp 2187 80
imp 2179 2188
imp 2189 80
imp 1943 100
imp 2190 2191
all 2192
all 2178
all 2194
spec 330 0 1075
spec 2195 5 2196
spec 2193 1 2197
spec 2178 0 2198
mp 977 2199 1075
refl 0
law 2201
intro 2202
mp 2153 1075 2203
mp 348 1075 1075
* 5 0
+ 2206 0
= 2207 0
spec 2156 0 1075
* 17 0
+ 2210 0
= 2211 1
+ 0 0
add0 0
law 2214
= 2211 1146
mul0 5
law 2217
refl 2207
law 2219
subst 2216 2206 0 2218 2220
subst 2212 2213 0 2215 2221
mp 2208 2209 2222
intro 2223
mp 2158 2205 2224
intro 2225
intro 2226
mp 2162 2204 2227
intro 2228
mp 2165 2200 2229
intro 2230
gen 2231
gen 2232
mp 980 2151 2233
intro 2234
= 332 123
imp 2236 80
imp 313 2237
imp 2238 80
imp 2239 80
all 2240
imp 2241 80
imp 2242 80
all 2243
imp 2244 80
imp 216 2245
spec 578 5 1075
spec 2246 1 2247
= 0 1
imp 2249 80
imp 2250 216
imp 93 2251
spec 206 0 1075
spec 2252 1 2253
spec 93 1 1075
mp 93 2254 2255
subst 187 0 1 1075 2202
mp 187 1075 2257
intro 2258
mp 2250 2256 2259
mp 216 2248 2260
imp 325 80
all 2262
imp 2263 80
imp 724 1881
= 770 228
imp 2266 80
all 2267
imp 2268 80
imp 2269 80
imp 584 2270
imp 2271 80
imp 730 2272
imp 2273 80
imp 2265 2274
imp 2275 80
imp 2276 80
all 2277
imp 2278 80
spec 2277 1 1075
imp 590 2276
imp 665 1179
= 688 700
imp 2283 80
all 2284
imp 2285 80
imp 2286 80
imp 264 2287
imp 2288 80
imp 670 2289
imp 2290 80
imp 2282 2291
imp 2292 80
imp 270 2293
all 2294
= 332 700
imp 2296 80
imp 313 2297
imp 2298 80
imp 284 1194
= 314 886
imp 2301 80
all 2302
imp 2303 80
imp 2304 80
imp 313 2305
imp 2306 80
imp 290 2307
imp 2308 80
imp 2300 2309
imp 2310 80
imp 2299 2311
all 2312
all 2313
spec 340 108 1075
spec 2314 17 2315
spec 2295 5 2316
spec 2281 1 2317
mp 336 2318 1075
mp 325 2280 2319
intro 2320
mp 2279 1075 2321
intro 2322
gen 2323
mp 572 1075 2324
intro 2325
dne 2326
mp 2264 1075 2327
intro 2328
gen 2329
mp 575 2261 2330
intro 2331
dne 2332
mp 964 1075 2333
intro 2334
= 5 5
imp 187 2336
+ 56 17
= 2338 17
imp 2339 80
all 2340
imp 2341 80
imp 2342 80
imp 182 2343
imp 2344 80
imp 216 2345
imp 2346 80
imp 2337 2347
imp 2348 80
spec 962 5 1075
refl 5
law 2351
intro 2352
mp 2337 1075 2353
imp 216 2250
spec 185 0 1075
spec 2355 1 2356
mp 216 2357 1075
refl 1
law 2359
subst 792 1 0 1075 2360
mp 2249 2358 2361
intro 2362
dne 2363
intro 2364
mp 2346 2354 2365
intro 2366
mp 2349 2350 2367
intro 2368
mp 964 1075 2369
intro 2370
mp 188 2335 2371
intro 2372
dne 2373
gen 2374
gen 2375
mp 966 2235 2376
intro 2377
+ 5 17
= 2379 1
= 1 18
= 25 42
spec 15 5 1075
spec 2382 1 2383
refl 8
law 2385
subst 2381 8 13 2384 2386
subst 2380 8 17 1075 2387
intro 2388
gen 2389
gen 2390
gen 2391
mp 961 2378 2392
intro 2393
+ 123 700
+ 2395 1258
+ 886 755
+ 2397 1260
= 2396 2398
imp 2399 80
all 2400
imp 2401 80
imp 2402 80
all 2403
imp 2404 80
imp 2405 100
imp 100 2405
imp 2407 80
imp 2406 2408
= 17 845
imp 1276 2410
= 250 1257
imp 2412 80
all 2413
imp 2414 80
+ 1260 108
= 2416 2395
imp 2417 80
all 2418
imp 2419 80
imp 2420 80
imp 2415 2421
imp 2422 80
imp 1282 2423
imp 2424 80
imp 2411 2425
imp 2426 80
= 1 935
imp 1276 2428
= 1305 2397
imp 2430 80
all 2431
imp 2432 80
imp 2433 80
imp 1304 2434
imp 2435 80
imp 1282 2436
imp 2437 80
imp 2429 2438
imp 2439 80
+ 228 886
+ 2441 1319
+ 886 700
+ 1257 2443
+ 2444 1321
= 2442 2445
imp 2446 80
all 2447
imp 2448 80
imp 2449 80
all 2450
imp 2451 80
imp 2452 272
imp 272 2452
imp 2454 80
imp 2453 2455
imp 2456 80
imp 2440 2457
imp 2427 2458
= 5 2395
imp 1338 2460
= 1349 2441
imp 2462 80
all 2463
imp 2464 80
imp 2465 80
imp 1348 2466
imp 2467 80
imp 1344 2468
imp 2469 80
imp 2461 2470
imp 2471 80
= 1 2397
imp 1338 2473
= 1366 2444
imp 2475 80
all 2476
imp 2477 80
imp 2478 80
imp 1365 2479
imp 2480 80
imp 1344 2481
imp 2482 80
imp 2474 2483
imp 2484 80
+ 700 1257
+ 2486 1380
+ 1257 886
+ 1318 2488
+ 2489 1382
= 2487 2490
imp 2491 80
all 2492
imp 2493 80
imp 2494 80
all 2495
imp 2496 80
imp 2497 100
imp 100 2497
imp 2499 80
imp 2498 2500
imp 2501 80
imp 2485 2502
imp 2472 2503
all 2504
= 5 2441
imp 1400 2506
= 1410 2486
imp 2508 80
all 2509
imp 2510 80
imp 2511 80
imp 1409 2512
imp 2513 80
imp 1405 2514
imp 2515 80
imp 2507 2516
imp 2517 80
+ 886 1318
+ 2519 1440
= 2520 1443
imp 2521 80
all 2522
imp 2523 80
imp 2524 80
all 2525
imp 2526 80
imp 2527 100
imp 100 2527
imp 2529 80
imp 2528 2530
imp 2531 80
imp 1438 2532
imp 2518 2533
all 2534
all 2535
= 1379 0
imp 2537 285
= 212 1439
imp 2539 80
all 2540
imp 2541 80
= 165 1439
imp 2543 80
all 2544
imp 2545 80
+ 1442 17
= 2547 123
imp 2548 80
all 2549
imp 2550 80
imp 2551 80
imp 2546 2552
imp 2553 80
imp 2542 2554
imp 2555 80
imp 2538 2556
imp 2557 80
imp 2537 343
= 7 1439
imp 2560 80
all 2561
imp 2562 80
+ 1442 5
= 2564 108
imp 2565 80
all 2566
imp 2567 80
imp 2568 80
imp 2563 2569
imp 2570 80
imp 2542 2571
imp 2572 80
imp 2559 2573
imp 2574 80
v n12
* 2576 5
+ 228 2577
* 2576 1
+ 123 2579
= 2578 2580
imp 2581 80
all 2582
imp 2583 80
imp 2584 80
all 2585
imp 2586 80
imp 2587 100
imp 100 2587
imp 2589 80
imp 2588 2590
imp 2591 80
imp 2575 2592
imp 2558 2593
all 2594
all 2595
all 2596
spec 722 700 1075
spec 2597 425 2598
spec 2536 927 2599
spec 2505 5 2600
spec 2459 1 2601
mp 926 2602 1075
mp 946 2603 1075
mp 2406 1075 1075
intro 2605
intro 2606
mp 2409 2604 2607
intro 2608
dne 2609
= 2442 1595
imp 2611 80
all 2612
imp 2613 80
imp 2614 80
all 2615
imp 2616 80
+ 883 123
+ 897 228
= 2619 1
+ 123 228
+ 108 2621
= 935 1
+ 108 123
+ 228 2624
+ 700 2621
= 2626 1
+ 108 747
+ 123 755
= 2629 124
+ 700 1
+ 1 700
= 2631 2632
spec 15 228 1075
spec 2633 123 2634
refl 2628
law 2636
subst 2630 747 2621 2635 2637
+ 700 124
+ 123 2631
= 2639 2640
+ 886 8
+ 886 1
+ 5 2643
= 2642 2644
all 2645
spec 34 228 1075
spec 2646 108 2647
spec 2641 123 2648
subst 2627 2628 2622 2638 2649
= 935 2631
+ 228 1
+ 1 228
= 2652 2653
spec 15 123 1075
spec 2654 108 2655
refl 927
law 2657
subst 2651 830 2624 2656 2658
subst 2623 2625 2622 2650 2659
subst 2428 927 2622 2660 2658
+ 845 123
+ 2395 228
= 2663 1
+ 2395 1
= 2665 2640
+ 228 5
+ 2667 1
+ 228 8
= 2668 2669
all 2670
spec 23 108 1075
spec 2671 228 2672
spec 2666 123 2673
subst 2664 2628 2622 2638 2674
= 2619 2653
spec 2633 108 2634
refl 2618
law 2678
subst 2676 883 845 2677 2679
subst 2620 2662 2622 2675 2680
subst 2620 2622 927 2661 2681
+ 1317 886
+ 2683 1321
= 1603 2684
imp 2685 80
all 2686
imp 2687 80
imp 2688 80
all 2689
imp 2690 80
refl 425
law 2692
+ 123 1258
+ 1256 1260
= 2694 2695
imp 2696 80
all 2697
imp 2698 80
imp 2699 80
all 2700
imp 2701 80
+ 228 1319
+ 1317 1321
= 2703 2704
imp 2705 80
all 2706
imp 2707 80
imp 2708 80
all 2709
imp 2710 80
+ 767 1319
+ 1317 17
+ 2713 1321
= 2712 2714
imp 2715 80
all 2716
imp 2717 80
imp 2718 80
all 2719
imp 2720 80
imp 2711 2721
+ 700 1380
= 2723 1545
imp 2724 80
all 2725
imp 2726 80
imp 2727 80
all 2728
imp 2729 80
+ 1513 1380
= 2731 1554
imp 2732 80
all 2733
imp 2734 80
imp 2735 80
all 2736
imp 2737 80
imp 2730 2738
all 2739
+ 123 1440
+ 108 1442
= 2741 2742
imp 2743 80
all 2744
imp 2745 80
imp 2746 80
all 2747
imp 2748 80
+ 129 1440
+ 483 1442
= 2750 2751
imp 2752 80
all 2753
imp 2754 80
imp 2755 80
all 2756
imp 2757 80
imp 2749 2758
all 2759
all 2760
spec 880 700 1075
spec 2761 17 2762
spec 2740 883 2763
spec 2722 123 2764
= 1 897
imp 1276 2766
= 1305 1256
imp 2768 80
all 2769
imp 2770 80
imp 2771 80
imp 1304 2772
imp 2773 80
imp 1282 2774
imp 2775 80
imp 2767 2776
imp 2777 80
= 1603 2704
imp 2779 80
all 2780
imp 2781 80
imp 2782 80
all 2783
imp 2784 80
imp 2778 2785
= 1 1256
imp 342 2787
= 349 1317
imp 2789 80
all 2790
imp 2791 80
imp 2792 80
imp 222 2793
imp 2794 80
imp 348 2795
imp 2796 80
imp 2788 2797
imp 2798 80
+ 1378 295
= 413 2800
imp 2801 80
all 2802
imp 2803 80
imp 2804 80
all 2805
imp 2806 80
imp 2799 2807
all 2808
spec 636 883 1075
spec 2809 700 2810
spec 2786 17 2811
mp 908 2812 1075
mp 2702 2765 2813
subst 2691 425 425 2693 2814
subst 2617 2618 927 2682 2815
mp 2405 2610 2816
intro 2817
intro 2818
intro 2819
gen 2820
gen 2821
gen 2822
gen 2823
gen 2824
gen 2825
gen 2826
mp 956 2394 2827
intro 2828
+ 883 701
+ 830 703
= 2830 2831
imp 2832 80
all 2833
imp 2834 80
imp 2835 80
all 2836
imp 2837 80
+ 747 895
= 1213 2839
imp 2840 80
all 2841
imp 2842 80
imp 2843 80
all 2844
imp 2845 80
* 700 17
+ 883 2847
= 2848 2831
imp 2849 80
all 2850
imp 2851 80
spec 2844 5 1075
spec 2850 1 1075
= 2848 1
+ 438 17
+ 228 2847
+ 2857 108
= 2858 1
+ 439 17
+ 123 701
+ 2861 108
= 2862 1
* 1 228
+ 2864 428
+ 830 701
= 1 2866
= 2866 1
+ 428 2864
* 5 700
+ 2624 2870
= 2871 1
+ 2864 108
+ 17 2873
+ 2870 1
+ 108 2875
+ 2870 109
= 2876 2877
+ 123 8
+ 5 124
= 2879 2880
all 2881
spec 34 17 1075
spec 2882 2864 2883
spec 2878 108 2884
+ 108 2864
+ 17 2886
+ 123 2870
+ 108 2888
= 2889 109
+ 1 123
= 124 2891
spec 15 108 1075
spec 2892 2864 2893
refl 2887
law 2895
subst 2890 2886 2873 2894 2896
+ 2624 1
+ 108 124
= 2898 2899
+ 123 5
+ 2901 1
= 2902 2879
all 2903
spec 23 17 1075
spec 2904 108 2905
spec 2900 2864 2906
subst 2872 2887 2874 2897 2907
subst 2872 2874 2865 2885 2908
+ 2624 701
= 2910 2898
* 1 700
= 703 2912
spec 63 228 1075
spec 2913 1 2914
refl 430
law 2916
subst 2911 429 2864 2915 2917
+ 1 701
= 2866 2919
spec 2892 17 2893
refl 869
law 2922
subst 2920 483 428 2921 2923
subst 2868 430 2869 2918 2924
subst 2868 2869 2865 2909 2925
subst 2867 869 2865 2926 2923
+ 2873 17
+ 2870 123
+ 2929 108
= 2930 1
+ 2864 483
+ 2870 830
= 2933 2875
refl 2932
law 2935
subst 2934 483 428 2921 2936
+ 2929 1
+ 2870 124
= 2938 2939
* 17 886
+ 2941 5
+ 2942 1
+ 2941 8
= 2943 2944
all 2945
spec 23 2864 1075
spec 2946 108 2947
spec 2940 17 2948
subst 2931 2932 2865 2937 2949
= 2862 1103
= 2861 1
= 2861 124
refl 439
law 2954
subst 2953 429 2864 2915 2955
subst 2952 2886 2873 2894 2956
refl 2860
law 2958
subst 2951 439 2873 2957 2959
subst 2863 2928 2865 2950 2960
subst 2863 2865 869 2927 2961
= 2858 1103
refl 2856
law 2964
subst 2963 438 439 1075 2965
subst 2859 2860 869 2962 2966
* 5 228
+ 2968 425
= 1 2858
+ 2968 123
+ 2971 17
* 17 700
+ 2973 228
+ 2974 108
= 2975 1
+ 2968 129
+ 2973 883
+ 2973 1
= 2978 2979
spec 2654 17 2655
refl 2977
law 2982
subst 2980 129 425 2981 2983
+ 2974 1
+ 2973 2652
= 2985 2986
* 108 886
+ 2988 5
+ 2989 1
+ 2988 8
= 2990 2991
all 2992
spec 23 2968 1075
spec 2993 123 2994
spec 2987 17 2995
subst 2976 2977 2969 2984 2996
= 2857 1
+ 123 2968
spec 2654 2968 2655
= 2857 2652
spec 2913 5 2914
refl 438
law 3003
subst 3001 426 2968 3002 3004
subst 2998 2999 2971 3000 3005
subst 2963 438 2971 3006 2965
subst 2859 2972 2969 2997 3007
subst 2970 2856 2969 3008 2965
+ 425 2968
+ 845 2973
= 3011 1
+ 17 2971
+ 108 2979
+ 2973 109
= 3014 3015
spec 2882 2968 2883
spec 3016 123 3017
+ 17 2999
+ 228 2973
+ 108 3020
= 3021 109
refl 3019
law 3023
subst 3022 2999 2971 3000 3024
+ 845 1
+ 108 2652
= 3026 3027
spec 2904 123 2905
spec 3028 2968 3029
subst 3012 3019 3013 3025 3030
subst 3012 3013 2969 3018 3031
+ 845 2847
= 3033 3026
refl 427
law 3035
subst 3034 426 2968 3002 3036
+ 1 2847
= 2848 3038
refl 868
law 3040
subst 3039 129 425 2981 3041
subst 2855 427 3010 3037 3042
subst 2855 3010 2969 3032 3043
subst 2855 2969 2856 3009 3044
subst 2855 2856 869 2967 3045
mp 870 2854 3046
intro 3047
mp 2852 2853 3048
intro 3049
mp 2846 1075 3050
intro 3051
gen 3052
mp 442 1075 3053
intro 3054
dne 3055
mp 2838 1075 3056
intro 3057
gen 3058
mp 445 1075 3059
intro 3060
dne 3061
intro 3062
gen 3063
gen 3064
gen 3065
gen 3066
mp 881 2829 3067
intro 3068
imp 833 909
= 1232 845
imp 3071 80
all 3072
imp 3073 80
imp 3074 80
imp 1231 3075
imp 3076 80
imp 839 3077
imp 3078 80
imp 3070 3079
imp 3080 80
= 5 845
imp 882 3082
= 915 2395
imp 3084 80
all 3085
imp 3086 80
imp 3087 80
imp 914 3088
imp 3089 80
imp 890 3090
imp 3091 80
imp 3083 3092
imp 3093 80
= 1 845
imp 882 3095
= 934 2395
imp 3097 80
all 3098
imp 3099 80
imp 3100 80
imp 933 3101
imp 3102 80
imp 890 3103
imp 3104 80
imp 3096 3105
imp 3106 80
imp 3107 100
imp 3094 3108
imp 1276 2460
= 1287 2441
imp 3111 80
all 3112
imp 3113 80
imp 3114 80
imp 1286 3115
imp 3116 80
imp 1282 3117
imp 3118 80
imp 3110 3119
imp 3120 80
= 1 2395
imp 1276 3122
= 1305 2441
imp 3124 80
all 3125
imp 3126 80
imp 3127 80
imp 1304 3128
imp 3129 80
imp 1282 3130
imp 3131 80
imp 3123 3132
imp 3133 80
imp 3134 100
imp 3121 3135
all 3136
imp 284 2506
= 296 2486
imp 3139 80
all 3140
imp 3141 80
imp 3142 80
imp 294 3143
imp 3144 80
imp 290 3145
imp 3146 80
imp 3138 3147
imp 3148 80
= 1 2441
imp 284 3150
= 314 2486
imp 3152 80
all 3153
imp 3154 80
imp 3155 80
imp 313 3156
imp 3157 80
imp 290 3158
imp 3159 80
imp 3151 3160
imp 3161 80
imp 3162 100
imp 3149 3163
all 3164
all 3165
spec 330 425 1075
spec 3166 228 3167
spec 3137 1 3168
spec 3109 5 3169
mp 856 3170 1075
* 228 51
+ 3172 5
= 3173 425
imp 3174 80
imp 1231 3175
imp 3176 80
* 700 51
+ 3178 1
= 3179 845
imp 3180 80
imp 933 3181
imp 3182 80
imp 3183 3107
+ 1212 1
= 3185 2395
imp 3186 80
imp 1304 3187
imp 3188 80
imp 3189 3134
all 3190
= 332 2441
imp 3192 80
imp 313 3193
imp 3194 80
imp 3195 3162
all 3196
all 3197
spec 340 425 1075
spec 3198 228 3199
spec 3191 51 3200
spec 3184 5 3201
= 2652 700
imp 3203 80
all 3204
imp 3205 80
= 2631 5
imp 3207 80
all 3208
imp 3209 80
= 250 5
imp 3211 80
all 3212
imp 3213 80
imp 3210 3214
imp 824 3215
= 227 17
imp 3217 80
all 3218
imp 3219 80
= 227 5
imp 3221 80
all 3222
imp 3223 80
imp 104 3224
imp 3220 3225
all 3226
spec 121 6 1075
spec 3227 123 3228
spec 3216 228 3229
s 425
+ 3231 1
= 3232 747
imp 3233 80
all 3234
imp 3235 80
+ 700 5
= 812 3237
imp 3238 80
all 3239
imp 3240 80
imp 3241 824
s 2901
+ 3243 1
= 3244 18
imp 3245 80
all 3246
imp 3247 80
imp 3248 3220
all 3249
spec 819 5 1075
spec 3250 123 3251
spec 3242 108 3252
s 845
+ 3254 1
= 3255 5
imp 3256 80
all 3257
imp 3258 80
= 1 747
refl 830
law 3261
subst 3260 830 228 1075 3262
= 108 1
spec 2892 5 2893
= 1 129
refl 131
law 3267
subst 3266 131 17 1075 3268
subst 3264 131 510 3265 3269
subst 933 17 510 3270 1075
subst 3259 228 830 3263 3271
mp 3236 3253 3272
mp 674 3230 3273
= 2652 229
imp 3275 80
all 3276
imp 3277 80
s 700
= 2631 3279
imp 3280 80
all 3281
imp 3282 80
+ 3279 1
= 3284 5
imp 3285 80
all 3286
imp 3287 80
imp 3288 3210
imp 3283 3289
= 2643 17
imp 3291 80
all 3292
imp 3293 80
= 2643 5
imp 3295 80
all 3296
imp 3297 80
imp 104 3298
imp 3294 3299
all 3300
spec 121 123 1075
spec 3301 226 3302
spec 3290 228 3303
spec 98 123 1075
mp 3278 3304 3305
mp 829 3306 1075
mp 3206 3274 3307
mp 1231 1075 3308
+ 3178 17
= 3310 1
= 1513 1
+ 830 5
+ 747 17
= 3314 1
+ 5 830
+ 17 747
= 3317 1
+ 131 123
+ 129 228
= 3320 2653
refl 3319
law 3322
subst 3321 131 17 1075 3323
+ 5 2624
= 1 3320
= 3320 1
+ 510 123
+ 425 1
+ 17 124
= 3329 3330
+ 108 8
= 155 3332
all 3333
spec 23 5 1075
spec 3334 108 3335
spec 3331 123 3336
subst 3321 131 510 3265 3323
subst 3327 3328 3325 3337 3338
subst 3326 3319 3325 3339 3323
= 3317 25
refl 3316
law 3342
subst 3341 830 2624 2656 3343
subst 3318 3325 3319 3340 3344
subst 3318 3319 425 3324 3345
= 1 3317
subst 3347 3316 3325 3344 3343
+ 2624 5
+ 2621 17
= 3350 1
+ 5 123
+ 108 3352
+ 123 25
= 3354 3330
+ 5 2652
= 2669 3356
all 3357
spec 34 108 1075
spec 3358 5 3359
spec 3355 123 3360
+ 108 2901
+ 123 767
= 3363 124
spec 2654 5 2655
refl 3362
law 3366
subst 3364 2901 3352 3365 3367
+ 2621 1
+ 123 2652
= 3369 3370
spec 2671 123 2672
spec 3371 5 3372
subst 3351 3362 3353 3368 3373
subst 3351 3353 3325 3361 3374
= 3314 42
refl 3313
law 3377
subst 3376 830 2624 2656 3378
subst 3315 3349 3325 3375 3379
subst 3315 3325 3316 3348 3380
subst 3315 3316 425 3346 3381
= 1513 42
refl 2667
law 3384
subst 3383 228 830 3263 3385
subst 3312 3313 425 3382 3386
+ 5 228
= 1 1513
spec 2633 5 2634
subst 3389 2667 3388 3390 3385
= 3310 42
spec 53 228 1075
refl 3173
law 3394
subst 3392 3172 228 3393 3395
subst 3311 2667 3388 3390 3396
subst 3311 3388 2667 3391 3397
subst 3311 2667 425 3387 3398
mp 3174 3309 3399
intro 3400
mp 3177 3202 3401
mp 3081 3171 3402
intro 3403
intro 3404
intro 3405
intro 3406
intro 3407
gen 3408
gen 3409
gen 3410
gen 3411
gen 3412
gen 3413
mp 867 3069 3414
intro 3415
+ 249 5
+ 3417 1
= 3418 18
imp 3419 80
all 3420
imp 3421 80
+ 226 5
+ 3423 1
= 3424 131
imp 3425 80
all 3426
imp 3427 80
= 227 108
imp 3429 80
all 3430
imp 3431 80
imp 3428 3432
+ 229 5
+ 3434 1
= 3435 18
imp 3436 80
all 3437
imp 3438 80
= 825 17
imp 3440 80
all 3441
imp 3442 80
imp 3439 3443
all 3444
spec 162 164 1075
spec 3445 5 3446
spec 3433 1 3447
= 3418 811
imp 3449 80
all 3450
imp 3451 80
+ 226 17
+ 3453 1
s 129
= 3454 3455
imp 3456 80
all 3457
imp 3458 80
+ 3455 1
= 3460 5
imp 3461 80
all 3462
imp 3463 80
= 3454 5
imp 3465 80
all 3466
imp 3467 80
imp 3464 3468
imp 3459 3469
+ 229 108
+ 3471 1
= 3472 17
imp 3473 80
all 3474
imp 3475 80
= 3472 5
imp 3477 80
all 3478
imp 3479 80
imp 104 3480
imp 3476 3481
all 3482
s 25
spec 121 165 1075
spec 3483 3484 3485
spec 3470 8 3486
= 165 3484
= 3417 1
imp 3489 3468
spec 106 165 1075
spec 3490 3484 3491
s 109
= 250 3493
spec 11 17 1075
spec 3494 1 3495
mp 3488 3492 3496
mp 3452 3487 3497
mp 816 3498 1075
mp 3422 3448 3499
intro 3500
gen 3501
gen 3502
gen 3503
mp 820 3416 3504
intro 3505
= 452 1872
imp 3507 80
all 3508
imp 3509 80
imp 3510 80
all 3511
imp 3512 80
imp 3513 792
imp 792 3513
imp 3515 80
imp 3514 3516
= 5 17
imp 724 3518
= 754 108
imp 3520 80
all 3521
imp 3522 80
imp 3523 80
imp 753 3524
imp 3525 80
imp 730 3526
imp 3527 80
imp 3519 3528
imp 3529 80
+ 700 429
= 438 3531
imp 3532 80
all 3533
imp 3534 80
imp 3535 80
all 3536
imp 3537 80
imp 3538 100
imp 100 3538
imp 3540 80
imp 3539 3541
imp 3542 80
imp 2276 3543
imp 3530 3544
+ 886 703
= 702 3546
imp 3547 80
all 3548
imp 3549 80
imp 3550 80
all 3551
imp 3552 80
imp 3553 100
imp 100 3553
imp 3555 80
imp 3554 3556
imp 3557 80
imp 2293 3558
imp 686 3559
all 3560
= 5 123
imp 833 3562
= 1232 228
imp 3564 80
all 3565
imp 3566 80
imp 3567 80
imp 1231 3568
imp 3569 80
imp 839 3570
imp 3571 80
imp 3563 3572
imp 3573 80
= 1493 2043
imp 3575 80
all 3576
imp 3577 80
imp 3578 80
all 3579
imp 3580 80
imp 3581 100
imp 100 3581
imp 3583 80
imp 3582 3584
imp 3585 80
imp 2041 3586
imp 3574 3587
all 3588
all 3589
spec 2102 5 2103
spec 3590 108 3591
spec 3561 1 3592
spec 3545 5 3593
mp 804 3594 1075
mp 307 3595 1075
mp 3514 1075 1075
intro 3597
intro 3598
mp 3517 3596 3599
intro 3600
dne 3601
= 1859 3531
imp 3603 80
all 3604
imp 3605 80
imp 3606 80
all 3607
imp 3608 80
imp 2276 3609
imp 342 1179
= 349 700
imp 3612 80
all 3613
imp 3614 80
imp 3615 80
imp 222 3616
imp 3617 80
imp 348 3618
imp 3619 80
imp 3611 3620
imp 3621 80
+ 886 295
= 413 3623
imp 3624 80
all 3625
imp 3626 80
imp 3627 80
all 3628
imp 3629 80
imp 3622 3630
all 3631
spec 636 108 1075
spec 3632 17 3633
spec 3610 5 3634
mp 307 3635 1075
mp 3513 3602 3636
intro 3637
intro 3638
gen 3639
gen 3640
gen 3641
gen 3642
mp 810 3506 3643
intro 3644
+ 886 123
+ 3646 426
+ 2443 429
= 3647 3648
imp 3649 80
all 3650
imp 3651 80
imp 3652 80
all 3653
imp 3654 80
imp 3655 792
imp 792 3655
imp 3657 80
imp 3656 3658
= 5 771
imp 665 3660
= 675 3646
imp 3662 80
all 3663
imp 3664 80
imp 3665 80
imp 674 3666
imp 3667 80
imp 670 3668
imp 3669 80
imp 3661 3670
imp 3671 80
= 1 755
imp 665 3673
= 688 2443
imp 3675 80
all 3676
imp 3677 80
imp 3678 80
imp 264 3679
imp 3680 80
imp 670 3681
imp 3682 80
imp 3674 3683
imp 3684 80
+ 1257 228
+ 3686 701
+ 2488 703
= 3687 3688
imp 3689 80
all 3690
imp 3691 80
imp 3692 80
all 3693
imp 3694 80
imp 3695 100
imp 100 3695
imp 3697 80
imp 3696 3698
imp 3699 80
imp 3685 3700
imp 3672 3701
= 5 3646
imp 833 3703
= 1232 3686
imp 3705 80
all 3706
imp 3707 80
imp 3708 80
imp 1231 3709
imp 3710 80
imp 839 3711
imp 3712 80
imp 3704 3713
imp 3714 80
= 1 2443
imp 833 3716
= 844 2488
imp 3718 80
all 3719
imp 3720 80
imp 3721 80
imp 843 3722
imp 3723 80
imp 839 3724
imp 3725 80
imp 3717 3726
imp 3727 80
+ 1318 700
+ 3729 1212
+ 1318 1257
+ 3731 895
= 3730 3732
imp 3733 80
all 3734
imp 3735 80
imp 3736 80
all 3737
imp 3738 80
imp 3739 100
imp 100 3739
imp 3741 80
imp 3740 3742
imp 3743 80
imp 3728 3744
imp 3715 3745
all 3746
= 5 3686
imp 882 3748
= 915 3729
imp 3750 80
all 3751
imp 3752 80
imp 3753 80
imp 914 3754
imp 3755 80
imp 890 3756
imp 3757 80
imp 3749 3758
imp 3759 80
+ 1379 886
+ 3761 1258
= 3762 2085
imp 3763 80
all 3764
imp 3765 80
imp 3766 80
all 3767
imp 3768 80
imp 3769 100
imp 100 3769
imp 3771 80
imp 3770 3772
imp 3773 80
imp 2083 3774
imp 3760 3775
all 3776
all 3777
imp 1276 285
= 1287 123
imp 3780 80
all 3781
imp 3782 80
imp 3783 80
imp 1286 3784
imp 3785 80
imp 1282 3786
imp 3787 80
imp 3779 3788
imp 3789 80
imp 1276 343
= 1305 108
imp 3792 80
all 3793
imp 3794 80
imp 3795 80
imp 1304 3796
imp 3797 80
imp 1282 3798
imp 3799 80
imp 3791 3800
imp 3801 80
+ 123 1321
= 2703 3803
imp 3804 80
all 3805
imp 3806 80
imp 3807 80
all 3808
imp 3809 80
imp 3810 100
imp 100 3810
imp 3812 80
imp 3811 3813
imp 3814 80
imp 3802 3815
imp 3790 3816
all 3817
all 3818
all 3819
spec 722 108 1075
spec 3820 767 3821
spec 3778 747 3822
spec 3747 1 3823
spec 3702 5 3824
mp 782 3825 1075
mp 766 3826 1075
mp 3656 1075 1075
intro 3828
intro 3829
mp 3659 3827 3830
intro 3831
dne 3832
+ 17 228
+ 3834 701
+ 17 886
+ 3836 703
= 3835 3837
imp 3838 80
all 3839
imp 3840 80
imp 3841 80
all 3842
imp 3843 80
imp 3553 3844
+ 108 895
= 1493 3846
imp 3847 80
all 3848
imp 3849 80
imp 3850 80
all 3851
imp 3852 80
+ 17 700
+ 3854 1212
+ 428 895
= 3855 3856
imp 3857 80
all 3858
imp 3859 80
imp 3860 80
all 3861
imp 3862 80
imp 3853 3863
all 3864
+ 108 1260
= 2694 3866
imp 3867 80
all 3868
imp 3869 80
imp 3870 80
all 3871
imp 3872 80
+ 425 1258
+ 428 1260
= 3874 3875
imp 3876 80
all 3877
imp 3878 80
imp 3879 80
all 3880
imp 3881 80
imp 3873 3882
all 3883
all 3884
spec 478 108 1075
spec 3885 17 3886
spec 3865 123 3887
spec 3845 228 3888
+ 17 701
= 3890 3546
imp 3891 80
all 3892
imp 3893 80
imp 3894 80
all 3895
imp 3896 80
imp 2293 3897
spec 1664 108 1665
spec 3898 17 3899
mp 746 3900 1075
mp 3538 3889 3901
mp 3655 3833 3902
subst 792 1 5 3903 2360
intro 3904
intro 3905
intro 3906
gen 3907
gen 3908
gen 3909
gen 3910
gen 3911
gen 3912
mp 791 3645 3913
intro 3914
imp 665 80
+ 108 701
+ 17 703
= 3917 3918
imp 3919 80
all 3920
imp 3921 80
imp 3922 80
all 3923
imp 3924 80
+ 123 1212
+ 17 895
= 3926 3927
imp 3928 80
all 3929
imp 3930 80
imp 3931 80
all 3932
imp 3933 80
imp 843 272
imp 824 3935
imp 3934 3936
+ 108 1258
= 3938 1474
imp 3939 80
all 3940
imp 3941 80
imp 3942 80
all 3943
imp 3944 80
imp 933 100
imp 914 3946
imp 3945 3947
all 3948
spec 524 123 1075
spec 3949 5 3950
spec 3937 1 3951
= 702 3918
imp 3953 80
all 3954
imp 3955 80
imp 3956 80
all 3957
imp 3958 80
+ 228 703
= 3917 3960
imp 3961 80
all 3962
imp 3963 80
imp 3964 80
all 3965
imp 3966 80
= 3926 1570
imp 3968 80
all 3969
imp 3970 80
imp 3971 80
all 3972
imp 3973 80
= 1493 3927
imp 3975 80
all 3976
imp 3977 80
imp 3978 80
all 3979
imp 3980 80
imp 3981 3934
imp 3974 3982
= 2084 3866
imp 3984 80
all 3985
imp 3986 80
imp 3987 80
all 3988
imp 3989 80
= 2084 1474
imp 3991 80
all 3992
imp 3993 80
imp 3994 80
all 3995
imp 3996 80
imp 3945 3997
imp 3990 3998
all 3999
+ 123 1319
= 4001 1524
imp 4002 80
all 4003
imp 4004 80
imp 4005 80
all 4006
imp 4007 80
= 4001 1595
imp 4009 80
all 4010
imp 4011 80
imp 4012 80
all 4013
imp 4014 80
imp 1602 4015
imp 4008 4016
all 4017
all 4018
spec 546 123 1075
spec 4019 5 4020
spec 4000 108 4021
spec 3983 1 4022
imp 833 1881
= 844 228
imp 4025 80
all 4026
imp 4027 80
imp 4028 80
imp 843 4029
imp 4030 80
imp 839 4031
imp 4032 80
imp 4024 4033
imp 4034 80
+ 17 1212
= 4036 1570
imp 4037 80
all 4038
imp 4039 80
imp 4040 80
all 4041
imp 4042 80
imp 4035 4043
spec 3632 123 3633
spec 4044 5 4045
mp 686 4046 1075
mp 3967 4023 4047
= 2861 3918
imp 4049 80
all 4050
imp 4051 80
imp 4052 80
all 4053
imp 4054 80
= 1569 3927
imp 4056 80
all 4057
imp 4058 80
imp 4059 80
all 4060
imp 4061 80
imp 4062 3981
imp 1501 4063
= 1502 3866
imp 4065 80
all 4066
imp 4067 80
imp 4068 80
all 4069
imp 4070 80
= 1502 1474
imp 4072 80
all 4073
imp 4074 80
imp 4075 80
all 4076
imp 4077 80
imp 3945 4078
imp 4071 4079
all 4080
spec 4019 108 4020
spec 4081 17 4082
spec 4064 1 4083
mp 711 4084 1075
= 3890 704
imp 4086 80
all 4087
imp 4088 80
imp 4089 80
all 4090
imp 4091 80
+ 108 1212
= 4093 3927
imp 4094 80
all 4095
imp 4096 80
imp 4097 80
all 4098
imp 4099 80
= 4036 3846
imp 4101 80
all 4102
imp 4103 80
imp 4104 80
all 4105
imp 4106 80
imp 4100 4107
= 1482 3866
imp 4109 80
all 4110
imp 4111 80
imp 4112 80
all 4113
imp 4114 80
imp 3945 4115
all 4116
spec 473 123 1075
spec 4117 1 4118
spec 4108 17 4119
imp 833 308
= 844 123
imp 4122 80
all 4123
imp 4124 80
imp 4125 80
imp 843 4126
imp 4127 80
imp 839 4128
imp 4129 80
imp 4121 4130
imp 4131 80
= 4036 1494
imp 4133 80
all 4134
imp 4135 80
imp 4136 80
all 4137
imp 4138 80
imp 4132 4139
spec 1903 123 1904
spec 4140 1 4141
mp 699 4142 1075
mp 4092 4120 4143
mp 4055 4085 4144
mp 3959 4048 4145
mp 3925 3952 4146
mp 683 1075 1075
intro 4148
intro 4149
mp 685 1075 4150
intro 4151
dne 4152
= 0 123
imp 4154 80
= 2 228
imp 4156 80
all 4157
imp 4158 80
spec 2252 123 2253
spec 93 123 1075
mp 4159 4160 4161
subst 187 0 123 1075 2202
mp 665 1075 4163
intro 4164
mp 4155 4162 4165
mp 670 4153 4166
mp 674 1075 1075
intro 4168
intro 4169
mp 681 4167 4170
intro 4171
dne 4172
mp 674 4147 4173
mp 696 1075 1075
intro 4175
intro 4176
mp 698 1075 4177
intro 4178
dne 4179
mp 670 4180 4166
mp 264 1075 1075
intro 4182
intro 4183
mp 694 4181 4184
intro 4185
dne 4186
mp 264 4174 4187
mp 100 1075 4188
intro 4189
= 123 1
mp 687 1075 1075
intro 4192
intro 4193
mp 698 1075 4194
intro 4195
dne 4196
mp 665 4197 1075
subst 792 1 17 4198 2360
+ 228 648
+ 123 48
= 4200 4201
imp 4202 80
all 4203
imp 4204 80
imp 4205 80
all 4206
imp 4207 80
= 108 17
imp 4208 4209
imp 4209 4208
imp 4211 80
imp 4210 4212
+ 700 648
= 4214 650
imp 4215 80
all 4216
imp 4217 80
imp 4218 80
all 4219
imp 4220 80
imp 4221 4191
imp 4191 4221
imp 4223 80
imp 4222 4224
imp 4225 80
spec 663 108 1075
spec 4226 17 4227
mp 4210 1075 1075
intro 4229
intro 4230
mp 4213 4228 4231
intro 4232
dne 4233
+ 700 66
+ 228 67
= 4235 4236
imp 4237 80
all 4238
imp 4239 80
imp 4240 80
all 4241
imp 4242 80
subst 4243 123 0 1075 1075
mp 4208 4234 4244
subst 4191 17 1 4199 4245
mp 666 1075 1075
intro 4247
intro 4248
mp 685 1075 4249
intro 4250
dne 4251
mp 665 4252 1075
subst 272 108 1 4246 4253
mp 100 1075 4254
intro 4255
mp 3916 4190 4256
intro 4257
dne 4258
intro 4259
mp 712 1075 4260
= 3917 704
imp 4262 80
all 4263
imp 4264 80
imp 4265 80
all 4266
imp 4267 80
+ 108 703
= 702 4269
imp 4270 80
all 4271
imp 4272 80
imp 4273 80
all 4274
imp 4275 80
imp 3934 3981
imp 3581 4277
spec 4081 5 4082
spec 4278 17 4279
= 4036 2043
imp 4281 80
all 4282
imp 4283 80
imp 4284 80
all 4285
imp 4286 80
imp 3934 4287
spec 4117 5 4118
spec 4288 108 4289
mp 3967 4290 4047
mp 4276 4280 4291
subst 343 5 1 1075 2352
subst 4139 1 5 4293 4143
mp 4268 4292 4294
intro 4295
mp 713 4261 4296
intro 4297
intro 4298
intro 4299
gen 4300
gen 4301
gen 4302
gen 4303
gen 4304
mp 723 3915 4305
intro 4306
* 0 17
+ 123 4308
= 4309 1
= 649 1
= 649 109
spec 49 1 1075
refl 650
law 4314
subst 4312 48 0 4313 4315
subst 4311 1120 17 1126 4316
subst 4310 650 17 4317 1075
= 1 4309
add0 108
law 4320
= 4309 124
spec 49 5 1075
refl 649
law 4324
subst 4322 648 0 4323 4325
subst 4310 1122 108 4321 4326
subst 4319 649 108 4327 4325
subst 4191 649 17 4318 4328
mp 4209 1075 4329
intro 4330
gen 4331
mp 653 1075 4332
intro 4333
dne 4334
mp 37 1075 4335
intro 4336
gen 4337
mp 656 1075 4338
intro 4339
dne 4340
intro 4341
mp 658 1075 4342
+ 123 648
= 4344 650
imp 4345 80
all 4346
imp 4347 80
imp 4348 80
all 4349
imp 4350 80
+ 17 648
= 4352 650
imp 4353 80
all 4354
imp 4355 80
imp 4356 80
all 4357
imp 4358 80
spec 646 0 1075
spec 4359 5 4360
subst 4351 5 1 1075 4361
intro 4362
mp 659 4343 4363
intro 4364
gen 4365
gen 4366
mp 664 4307 4367
intro 4368
+ 5 2210
+ 5 67
= 4370 4371
imp 4372 80
all 4373
imp 4374 80
spec 643 0 1075
+ 1 2206
= 4377 4377
spec 4373 0 1075
refl 4377
law 4380
mp 4378 4379 4381
intro 4382
mp 4375 4376 4383
intro 4384
gen 4385
gen 4386
mp 647 4369 4387
intro 4388
+ 144 1
= 4390 123
imp 4391 80
imp 584 4392
imp 4393 80
imp 4394 80
all 4395
imp 4396 80
imp 290 4397
imp 4398 80
imp 1913 4399
imp 4400 80
imp 4401 80
all 4402
= 332 228
imp 4404 80
imp 313 4405
imp 4406 80
imp 4407 80
all 4408
imp 4409 80
imp 348 4410
imp 4411 80
imp 603 4412
imp 4413 80
imp 4414 80
all 4415
imp 4416 80
spec 611 17 1075
spec 4417 5 4418
spec 3511 1 1075
+ 108 2210
= 4371 4421
spec 628 0 1075
= 413 1
+ 144 17
= 4425 1
* 108 0
+ 123 4427
= 1 4428
= 4428 1
= 4428 124
mul0 17
law 4432
refl 4421
law 4434
subst 4431 2210 0 4433 4435
subst 4430 1122 108 4321 4436
subst 4429 4421 108 4437 4435
= 143 228
imp 4439 80
imp 264 4440
imp 4441 80
imp 4442 80
all 4443
imp 4444 80
imp 730 4445
imp 4446 80
imp 2179 4447
imp 4448 80
imp 2276 4391
imp 4449 4450
imp 665 342
* 228 17
+ 4453 1
= 4454 700
imp 4455 80
imp 843 4456
imp 4457 80
imp 4458 80
all 4459
imp 4460 80
imp 670 4461
imp 4462 80
imp 4452 4463
imp 4464 80
imp 2293 267
imp 4465 4466
all 4467
= 586 886
imp 4469 80
imp 584 4470
imp 4471 80
imp 4472 80
all 4473
imp 4474 80
imp 290 4475
imp 4476 80
imp 580 4477
imp 4478 80
imp 2311 2296
imp 4479 4480
all 4481
all 4482
spec 624 108 1075
spec 4483 17 4484
spec 4468 1 4485
spec 4451 5 4486
mp 4401 4487 1075
mp 307 4488 1075
subst 4426 108 4421 4438 4489
* 1 17
+ 4491 5
= 1 4425
= 4425 42
* 1 108
= 295 4495
spec 63 17 1075
spec 4496 1 4497
refl 349
law 4499
subst 4494 67 4491 4498 4500
subst 4493 349 4492 4501 4500
+ 5 4491
spec 2382 4491 2383
= 413 25
refl 4371
law 4506
subst 4505 67 4491 4498 4507
subst 4424 4503 4492 4504 4508
subst 4424 4492 349 4502 4509
subst 4424 349 4421 4490 4510
mp 4422 4423 4511
intro 4512
mp 630 4420 4513
intro 4514
mp 3513 1075 4515
intro 4516
gen 4517
mp 4403 4419 4518
intro 4519
dne 4520
intro 4521
gen 4522
gen 4523
gen 4524
mp 637 4389 4525
intro 4526
imp 284 80
imp 724 284
+ 255 1
= 4530 228
imp 4531 80
imp 264 4532
imp 4533 80
imp 4534 80
all 4535
imp 4536 80
imp 730 4537
imp 4538 80
imp 4529 4539
imp 4540 80
imp 2276 590
imp 4541 4542
imp 730 4543
imp 2293 270
imp 4465 4545
imp 670 4546
all 4547
imp 2311 2299
imp 4479 4549
imp 290 4550
all 4551
all 4552
spec 618 108 1075
spec 4553 17 4554
spec 4548 5 4555
spec 4544 1 4556
= 0 17
imp 4558 80
= 2 108
imp 4560 80
all 4561
imp 4562 80
spec 2252 17 2253
spec 93 17 1075
mp 4563 4564 4565
subst 187 0 17 1075 2202
mp 284 1075 4567
intro 4568
mp 4559 4566 4569
mp 290 4557 4570
mp 597 4571 1075
mp 325 4572 1075
mp 333 1075 1075
intro 4574
intro 4575
mp 335 4573 4576
intro 4577
dne 4578
mp 333 1075 4579
intro 4580
+ 585 5
= 4582 1
mp 309 1075 1075
intro 4584
intro 4585
mp 324 1075 4586
intro 4587
dne 4588
mp 284 4589 1075
spec 3 1 1075
= 4582 13
= 585 1
= 585 4491
subst 4594 17 0 1075 1822
subst 4593 648 0 4323 4595
refl 332
law 4597
subst 4592 66 0 4596 4598
subst 4583 2 1 4591 4599
subst 4583 1 108 4590 4600
mp 333 1075 4601
intro 4602
mp 4528 4581 4603
intro 4604
dne 4605
intro 4606
intro 4607
gen 4608
gen 4609
gen 4610
gen 4611
mp 625 4527 4612
intro 4613
mp 594 1075 1075
intro 4615
intro 4616
mp 596 1075 4617
intro 4618
dne 4619
mp 290 4620 1075
= 4582 123
imp 4622 80
imp 753 4623
imp 4624 80
= 754 228
imp 4626 80
all 4627
imp 4628 80
imp 4629 80
imp 753 4630
imp 4631 80
imp 254 4627
imp 4633 80
+ 1786 1
= 4635 700
imp 4636 80
imp 843 4637
imp 4638 80
imp 3518 80
imp 3264 4640
+ 255 5
= 4642 228
imp 4643 80
imp 674 4644
imp 4645 80
+ 1786 17
= 4647 700
imp 4648 80
imp 824 4649
imp 4650 80
+ 426 1
= 4652 700
imp 4653 80
imp 843 4654
imp 4655 80
= 123 5
imp 4657 273
imp 4658 80
imp 4656 4659
imp 4651 4660
= 227 886
imp 4662 80
all 4663
imp 4664 80
* 700 228
+ 4666 108
= 4667 886
imp 4668 80
imp 4665 4669
imp 4670 80
+ 701 1
= 4672 886
imp 4673 80
imp 933 4674
imp 4675 80
= 228 5
imp 3264 80
imp 4677 4678
imp 4679 80
imp 4676 4680
imp 4671 4681
all 4682
* 886 700
+ 4684 17
= 4685 1257
imp 4686 80
imp 2415 4687
imp 4688 80
= 3185 1257
imp 4690 80
imp 1304 4691
imp 4692 80
= 700 5
imp 4694 273
imp 4695 80
imp 4693 4696
imp 4689 4697
all 4698
all 4699
= 250 1318
imp 4701 80
all 4702
imp 4703 80
* 1257 108
+ 4705 17
= 4706 1318
imp 4707 80
imp 4704 4708
imp 4709 80
+ 1258 1
= 4711 1318
imp 4712 80
imp 1365 4713
imp 4714 80
imp 4715 275
imp 4710 4716
all 4717
all 4718
all 4719
= 256 1379
imp 4721 80
imp 254 4722
imp 4723 80
= 266 1379
imp 4725 80
imp 264 4726
imp 4727 80
imp 4728 275
imp 4724 4729
all 4730
all 4731
all 4732
all 4733
spec 282 228 1075
spec 4734 123 4735
spec 4720 108 4736
spec 4700 5 4737
spec 4683 1 4738
spec 4661 17 4739
mp 4646 4740 1075
mp 4634 4741 1075
mp 3518 1075 1075
intro 4743
intro 4744
mp 4641 4742 4745
intro 4746
dne 4747
subst 4639 5 17 4748 1075
intro 4749
mp 254 1075 1075
mp 4626 4751 1075
intro 4752
mp 4634 4750 4753
mp 260 1075 4754
intro 4755
gen 4756
mp 4628 1075 4757
intro 4758
dne 4759
intro 4760
mp 4629 1075 1075
intro 4762
intro 4763
mp 4631 1075 4764
intro 4765
dne 4766
mp 4629 4761 4767
intro 4768
mp 753 1075 1075
intro 4770
intro 4771
mp 4631 1075 4772
intro 4773
dne 4774
mp 753 4769 4775
intro 4776
imp 724 3562
imp 730 4632
imp 4779 80
imp 4778 4780
mp 4779 1075 1075
intro 4782
intro 4783
mp 4781 1075 4784
intro 4785
dne 4786
mp 730 4787 1075
mp 4632 4777 4788
intro 4789
mp 587 1075 1075
intro 4791
intro 4792
mp 589 1075 4793
intro 4794
dne 4795
mp 587 4790 4796
intro 4797
mp 584 1075 1075
intro 4799
intro 4800
mp 589 1075 4801
intro 4802
dne 4803
mp 584 4798 4804
intro 4805
mp 590 4806 1075
mp 4625 1075 4807
intro 4808
gen 4809
mp 592 4621 4810
intro 4811
dne 4812
intro 4813
intro 4814
intro 4815
gen 4816
gen 4817
gen 4818
gen 4819
mp 619 4614 4820
intro 4821
imp 4403 80
imp 270 80
all 4824
imp 4825 80
imp 730 4826
imp 4827 80
imp 1932 4828
imp 4829 80
imp 4830 80
all 4831
imp 4832 80
spec 4831 5 1075
imp 590 4541
imp 270 4465
all 4836
imp 2299 4479
all 4838
all 4839
spec 601 108 1075
spec 4840 17 4841
spec 4837 5 4842
spec 4835 1 4843
mp 336 4844 1075
mp 597 4834 4845
intro 4846
mp 4833 1075 4847
intro 4848
gen 4849
mp 572 1075 4850
intro 4851
dne 4852
mp 4823 1075 4853
intro 4854
gen 4855
mp 575 2261 4856
intro 4857
dne 4858
mp 610 1075 4859
intro 4860
imp 187 2152
+ 2206 1
= 4863 17
imp 4864 80
imp 222 4865
imp 4866 80
imp 4867 80
all 4868
imp 4869 80
imp 216 4870
imp 4871 80
imp 4862 4872
imp 4873 80
spec 608 0 1075
mp 4862 1075 2203
mp 4871 4876 2365
intro 4877
mp 4874 4875 4878
intro 4879
mp 610 1075 4880
intro 4881
mp 188 4861 4882
intro 4883
dne 4884
gen 4885
gen 4886
mp 612 4822 4887
intro 4888
spec 2355 17 2356
= 212 164
imp 4891 80
all 4892
imp 4893 80
imp 182 216
imp 4894 4895
imp 104 216
imp 348 4897
all 4898
spec 121 51 1075
spec 4899 189 4900
spec 4896 17 4901
imp 93 551
spec 171 0 1075
spec 4903 1 4904
mp 93 4905 2255
mp 551 4902 4906
mp 313 1075 1075
intro 4908
intro 4909
mp 335 1075 4910
intro 4911
dne 4912
mp 313 4907 4913
mp 290 4890 4914
refl 17
law 4916
subst 308 17 0 1075 4917
mp 4558 4915 4918
intro 4919
dne 4920
intro 4921
mp 580 1075 4922
spec 591 1 1075
mp 336 4924 1075
intro 4925
intro 4926
mp 594 4923 4927
intro 4928
intro 4929
gen 4930
gen 4931
gen 4932
gen 4933
mp 602 4889 4934
intro 4935
spec 217 1 1075
mp 216 4937 1075
imp 4397 80
all 4939
imp 4940 80
imp 4410 80
all 4942
imp 4943 80
subst 343 5 189 1075 2352
= 7 164
imp 4946 80
all 4947
imp 4948 80
* 164 1
+ 4950 5
= 4951 123
imp 4952 80
all 4953
imp 4954 80
imp 4955 80
imp 4949 4956
imp 4957 80
imp 4958 80
all 4959
spec 569 1 1075
spec 568 17 4961
= 7 226
imp 4963 80
all 4964
imp 4965 80
* 249 5
+ 4967 1
= 4968 228
imp 4969 80
imp 4966 4970
imp 4971 80
imp 4972 80
all 4973
imp 4974 80
imp 4975 80
all 4976
imp 4977 80
= 7 229
imp 4979 80
all 4980
imp 4981 80
+ 234 1
= 4983 700
imp 4984 80
imp 4982 4985
imp 4986 80
imp 4987 80
all 4988
imp 4989 80
imp 4990 80
all 4991
imp 4992 80
spec 4991 1 1075
= 165 249
imp 4995 80
all 4996
imp 4997 80
imp 4998 4953
imp 4999 80
spec 4973 5 1075
mp 4998 1075 1075
mp 4952 5002 1075
intro 5003
mp 5000 5001 5004
intro 5005
mp 4975 4994 5006
intro 5007
mp 4993 1075 5008
intro 5009
gen 5010
mp 4954 1075 5011
intro 5012
dne 5013
intro 5014
mp 4955 1075 1075
intro 5016
intro 5017
mp 4957 1075 5018
intro 5019
dne 5020
mp 4955 5015 5021
intro 5022
mp 4949 1075 1075
intro 5024
intro 5025
mp 4957 1075 5026
intro 5027
dne 5028
mp 4949 5023 5029
intro 5030
mp 4958 5031 1075
mp 4978 1075 5032
intro 5033
gen 5034
mp 4960 4962 5035
intro 5036
dne 5037
subst 4944 189 5 4945 5038
mp 4941 1075 5039
intro 5040
gen 5041
mp 192 4938 5042
intro 5043
dne 5044
intro 5045
gen 5046
gen 5047
mp 579 4936 5048
intro 5049
= 558 164
imp 5051 80
all 5052
imp 5053 80
imp 5054 80
imp 556 5055
imp 5056 80
imp 5057 80
all 5058
imp 5059 80
imp 568 5060
all 5061
= 4951 0
imp 5063 80
all 5064
imp 5065 80
imp 5066 80
imp 4949 5067
imp 5068 80
imp 5069 80
all 5070
imp 5071 80
ind 568
+ 55 0
= 5074 0
imp 5075 80
all 5076
imp 5077 80
imp 5078 80
imp 551 5079
imp 5080 80
spec 5070 0 1075
spec 551 1 1075
mp 551 1075 5083
* 189 0
+ 5085 0
= 5086 0
spec 5076 0 1075
* 6 0
+ 5089 0
= 5090 1
mul0 189
law 5092
add0 5085
law 5094
subst 5091 5085 0 5093 5095
mp 5087 5088 5096
intro 5097
mp 5078 5084 5098
intro 5099
mp 5081 5082 5100
intro 5101
mp 5072 5073 5102
+ 237 5
= 5104 249
imp 5105 80
all 5106
imp 5107 80
imp 5108 80
imp 4966 5109
imp 5110 80
imp 5111 80
all 5112
imp 5113 80
mp 562 1075 1075
intro 5115
intro 5116
mp 564 1075 5117
intro 5118
dne 5119
* 229 1
+ 5121 5
= 5122 226
imp 5123 80
all 5124
imp 5125 80
imp 5126 80
imp 4982 5127
imp 5128 80
imp 5129 80
all 5130
imp 5131 80
= 6 249
imp 5133 80
s 164
+ 5135 1
= 5136 226
imp 5137 80
all 5138
imp 5139 80
+ 237 164
= 5141 249
imp 5142 80
all 5143
imp 5144 80
imp 5145 80
imp 5140 5146
imp 5147 80
spec 5130 6 1075
= 165 226
imp 5150 80
all 5151
imp 5152 80
= 164 1
imp 5154 80
s 249
+ 5156 1
= 5157 5
imp 5158 80
all 5159
imp 5160 80
imp 5155 5161
imp 3214 5162
spec 206 6 1075
spec 5163 249 5164
mp 5153 5165 1075
mp 5134 5166 1075
mp 5140 1075 5167
+ 557 6
= 5169 164
spec 5143 1 1075
+ 234 164
= 5172 1
s 558
+ 234 17
s 5175
= 5176 189
refl 5174
law 5178
subst 5177 558 17 1075 5179
addS 557 5
law 5181
subst 5173 5174 164 5180 5182
mp 5170 5171 5183
intro 5184
mp 5145 5168 5185
intro 5186
mp 5148 5149 5187
intro 5188
mp 5132 1075 5189
intro 5190
= 212 226
imp 5192 80
all 5193
imp 5194 80
+ 237 0
= 5196 249
imp 5197 80
all 5198
imp 5199 80
imp 5200 80
imp 5195 5201
imp 5202 80
spec 5130 0 1075
spec 551 108 1075
mp 5195 1075 5205
* 249 189
+ 5207 0
= 5208 164
spec 5198 189 1075
* 226 6
+ 5211 0
= 5212 1
+ 557 249
+ 234 226
= 5215 1
+ 61 1
+ 61 164
= 5217 5218
= 1 226
= 1 164
refl 6
law 5222
subst 5221 6 249 1075 5223
refl 249
law 5225
subst 5220 249 6 5224 5226
+ 55 6
refl 5228
law 5229
subst 5219 6 249 5227 5230
subst 5216 5169 164 5183 5231
mulS 249 1
law 5233
add0 5207
law 5235
subst 5213 5207 5214 5234 5236
subst 5213 5214 164 5232 5237
mp 5209 5210 5238
intro 5239
mp 5200 5206 5240
intro 5241
mp 5203 5204 5242
intro 5243
mp 5132 1075 5244
intro 5245
mp 5134 5191 5246
intro 5247
dne 5248
mp 5132 1075 5249
intro 5250
gen 5251
mp 561 5120 5252
intro 5253
dne 5254
intro 5255
mp 556 1075 1075
intro 5257
intro 5258
mp 564 1075 5259
intro 5260
dne 5261
mp 556 5256 5262
mp 5114 1075 5263
intro 5264
gen 5265
mp 567 1075 5266
intro 5267
dne 5268
intro 5269
gen 5270
mp 5062 5103 5271
gen 5272
mp 570 5050 5273
intro 5274
gen 4906
mp 552 5275 5276
intro 5277
= 1569 2043
imp 5279 80
all 5280
imp 5281 80
imp 5282 80
all 5283
+ 228 1260
= 1502 5285
imp 5286 80
all 5287
imp 5288 80
imp 5289 80
all 5290
imp 5291 80
+ 700 1321
= 1523 5293
imp 5294 80
all 5295
imp 5296 80
imp 5297 80
all 5298
imp 5299 80
* 1257 129
+ 886 5301
= 5302 5285
imp 5303 80
all 5304
imp 5305 80
spec 5298 131 1075
* 886 131
+ 700 5308
* 886 25
+ 123 5310
= 5309 5311
spec 5304 25 1075
= 5302 1
* 886 108
+ 700 5315
+ 5316 1212
* 1257 123
+ 886 5318
* 1257 17
+ 5319 5320
= 5321 1
* 886 17
+ 228 5323
+ 5324 1212
+ 700 4705
+ 5326 5320
= 5327 1
+ 1569 5323
+ 700 5320
+ 5330 4705
= 5331 1
+ 2043 5323
+ 2084 4705
= 5334 1
* 1 886
+ 2941 123
+ 5336 5337
* 1257 131
+ 228 5339
= 1 5340
= 5340 1
+ 5336 2941
+ 123 5343
* 5 1257
* 108 1257
+ 5345 5346
+ 228 5347
= 5348 1
+ 123 2941
+ 5336 5350
+ 228 5346
+ 5345 5352
+ 5345 1
= 5353 5354
spec 2654 2941 2655
refl 5351
law 5357
subst 5355 5350 5337 5356 5358
+ 228 5354
+ 5345 2652
= 5360 5361
+ 700 8
+ 5 2631
= 5363 5364
all 5365
spec 34 123 1075
spec 5366 5336 5367
spec 5362 2941 5368
subst 5349 5351 5338 5359 5369
= 5340 2652
= 5339 1
* 886 42
* 1257 510
= 5374 1
+ 895 5323
+ 1258 4705
= 5377 1
+ 5336 5323
+ 5345 4705
= 5380 5354
* 1 1257
= 1260 5382
spec 63 886 1075
spec 5383 17 5384
refl 5379
law 5386
subst 5381 5323 2941 5385 5387
+ 1 4705
= 5377 5389
spec 5383 1 5384
refl 5376
law 5392
subst 5390 895 5336 5391 5393
subst 5378 5379 5343 5388 5394
* 1257 8
+ 1258 1260
= 5396 5397
* 1318 8
+ 1319 1321
= 5399 5400
all 5401
spec 71 886 1075
spec 5402 1 5403
spec 5398 17 5404
subst 5375 5376 5343 5395 5405
= 5339 1260
spec 1114 1 1115
refl 5310
law 5409
subst 5407 25 42 5408 5410
subst 5372 5373 5343 5406 5411
refl 5311
law 5413
subst 5371 5310 5343 5412 5414
subst 5342 5344 5338 5370 5415
subst 5341 5311 5338 5416 5414
+ 5336 123
+ 5418 2941
+ 5345 228
+ 5420 5346
= 5421 1
+ 5420 1
= 5423 5361
* 17 1318
+ 5425 5
+ 5426 1
+ 5425 8
= 5427 5428
all 5429
spec 23 5336 1075
spec 5430 123 5431
spec 5424 2941 5432
subst 5422 5351 5338 5359 5433
+ 5418 5323
+ 5420 4705
= 5436 5423
refl 5435
law 5438
subst 5437 5323 2941 5385 5439
= 5334 5389
= 2084 1
+ 123 5336
spec 2654 5336 2655
= 2084 2652
refl 2043
law 5446
subst 5445 895 5336 5391 5447
subst 5442 5443 5418 5444 5448
refl 5333
law 5450
subst 5441 2043 5418 5449 5451
subst 5335 5435 5419 5440 5452
subst 5335 5419 5338 5434 5453
subst 5335 5338 5311 5417 5454
= 5331 5389
refl 5329
law 5457
subst 5456 1569 2043 1075 5458
subst 5332 5333 5311 5455 5459
* 5 886
+ 2941 228
+ 5461 5462
= 1 5331
+ 5461 228
+ 5465 2941
* 17 1257
+ 5467 700
+ 5468 5346
= 5469 1
+ 228 2941
+ 5461 5471
+ 700 5346
+ 5467 5473
+ 5467 1
= 5474 5475
spec 2633 2941 2634
refl 5472
law 5478
subst 5476 5471 5462 5477 5479
+ 5468 1
+ 5467 2631
= 5481 5482
* 108 1318
+ 5484 5
+ 5485 1
+ 5484 8
= 5486 5487
all 5488
spec 23 5461 1075
spec 5489 228 5490
spec 5483 2941 5491
subst 5470 5472 5463 5480 5492
+ 5465 5323
+ 5468 4705
= 5495 5481
refl 5494
law 5497
subst 5496 5323 2941 5385 5498
= 5330 1
+ 228 5461
spec 2633 5461 2634
= 5330 2631
spec 5383 5 5384
refl 1569
law 5505
subst 5503 1212 5461 5504 5506
subst 5500 5501 5465 5502 5507
subst 5456 1569 5465 5508 5458
subst 5332 5494 5466 5499 5509
subst 5332 5466 5463 5493 5510
subst 5464 5329 5463 5511 5458
+ 5462 5461
+ 5346 700
+ 5514 5467
= 5515 1
+ 2941 5465
+ 5346 5475
+ 5346 1
+ 5467 5519
= 5518 5520
* 123 1318
+ 5522 8
+ 5522 1
+ 5 5524
= 5523 5525
all 5526
spec 34 2941 1075
spec 5527 5461 5528
spec 5521 228 5529
+ 2941 5501
+ 700 5467
+ 5346 5532
= 5533 5519
refl 5531
law 5535
subst 5534 5501 5465 5502 5536
+ 5514 1
+ 5346 2631
= 5538 5539
+ 5522 5
+ 5541 1
= 5542 5523
all 5543
spec 23 2941 1075
spec 5544 228 5545
spec 5540 5461 5546
subst 5516 5531 5517 5537 5547
subst 5516 5517 5463 5530 5548
+ 5462 1212
+ 5514 5320
= 5551 5538
refl 5550
law 5553
subst 5552 1212 5461 5504 5554
+ 1 5320
= 5327 5556
= 5326 1
= 5326 2631
refl 5324
law 5560
subst 5559 5323 2941 5385 5561
subst 5558 5471 5462 5477 5562
refl 5325
law 5564
subst 5557 5324 5462 5563 5565
subst 5328 5550 5513 5555 5566
subst 5328 5513 5463 5549 5567
subst 5328 5463 5329 5512 5568
subst 5328 5329 5311 5460 5569
= 5321 5556
refl 5317
law 5572
subst 5571 5316 5324 1075 5573
subst 5322 5325 5311 5570 5574
+ 2988 700
+ 5461 5576
= 1 5321
+ 5576 5461
* 123 1257
+ 5580 886
+ 5581 5467
= 5582 1
+ 5461 700
+ 2988 5584
+ 5580 5475
+ 5580 1
+ 5467 5587
= 5586 5588
* 228 1318
+ 5590 8
+ 5590 1
+ 5 5592
= 5591 5593
all 5594
spec 34 2988 1075
spec 5595 5461 5596
spec 5589 700 5597
+ 700 5461
+ 2988 5599
+ 886 5467
+ 5580 5601
= 5602 5587
+ 1 886
= 2643 5604
spec 15 700 1075
spec 5605 5461 5606
refl 5600
law 5608
subst 5603 5599 5584 5607 5609
+ 5581 1
+ 5580 2643
= 5611 5612
+ 5590 5
+ 5614 1
= 5615 5591
all 5616
spec 23 2988 1075
spec 5617 700 5618
spec 5613 5461 5619
subst 5583 5600 5585 5610 5620
subst 5583 5585 5577 5598 5621
+ 5576 1212
+ 5581 5320
= 5624 5611
refl 5623
law 5626
subst 5625 1212 5461 5504 5627
= 5319 1
+ 700 2988
spec 5605 2988 5606
= 5319 2643
spec 5383 108 5384
refl 5316
law 5634
subst 5632 5315 2988 5633 5635
subst 5629 5630 5576 5631 5636
subst 5571 5316 5576 5637 5573
subst 5322 5623 5579 5628 5638
subst 5322 5579 5577 5622 5639
subst 5578 5317 5577 5640 5573
+ 5461 2988
+ 700 5642
+ 5467 5580
+ 886 5644
= 5645 1
+ 5461 5630
+ 886 5580
+ 5467 5648
= 5649 5475
refl 5647
law 5651
subst 5650 5630 5576 5631 5652
+ 886 5475
+ 5467 2643
= 5654 5655
+ 1257 8
+ 1257 1
+ 5 5658
= 5657 5659
all 5660
spec 34 700 1075
spec 5661 5461 5662
spec 5656 2988 5663
subst 5646 5647 5577 5653 5664
= 5302 2643
= 5301 1
* 886 510
* 1257 425
= 5669 1
+ 1212 5315
+ 5320 5318
= 5672 1
+ 5461 5315
+ 5467 5318
= 5675 5475
refl 5674
law 5677
subst 5676 5315 2988 5633 5678
+ 1 5318
= 5672 5680
refl 5671
law 5682
subst 5681 1212 5461 5504 5683
subst 5673 5674 5642 5679 5684
* 1257 25
+ 5320 1260
= 5686 5687
spec 5402 5 5403
spec 5688 108 5689
subst 5670 5671 5642 5685 5690
= 5301 1260
refl 5308
law 5693
subst 5692 131 510 3265 5694
subst 5667 5668 5642 5691 5695
refl 5309
law 5697
subst 5666 5308 5642 5696 5698
subst 5314 5643 5577 5665 5699
subst 5314 5577 5317 5641 5700
subst 5314 5317 5311 5575 5701
mp 5312 5313 5702
intro 5703
mp 5306 5307 5704
intro 5705
mp 5300 1075 5706
intro 5707
gen 5708
mp 5281 1075 5709
intro 5710
dne 5711
mp 5292 1075 5712
intro 5713
gen 5714
mp 5284 1075 5715
intro 5716
dne 5717
mp 3581 1075 5718
intro 5719
gen 5720
mp 442 1075 5721
intro 5722
dne 5723
mp 4276 1075 5724
intro 5725
gen 5726
mp 445 1075 5727
intro 5728
dne 5729
intro 5730
intro 5731
gen 5732
gen 5733
gen 5734
gen 5735
mp 547 5278 5736
intro 5737
= 8 108
imp 5739 80
all 5740
imp 5741 80
imp 5742 272
imp 117 5743
spec 210 5 1075
spec 5744 1 5745
= 250 3352
imp 5747 80
all 5748
imp 5749 80
imp 5750 117
imp 541 5751
= 165 3388
imp 5753 80
all 5754
imp 5755 80
imp 5756 104
imp 3925 5757
all 5758
spec 518 17 1075
spec 5759 5 5760
spec 5752 1 5761
mp 461 5762 1075
= 109 510
imp 5764 80
all 5765
imp 5766 80
= 124 5
imp 5768 80
all 5769
imp 5770 80
imp 5771 3214
imp 734 5772
spec 3227 17 3228
spec 5773 42 5774
mp 294 5775 1075
spec 5765 1 1075
mp 2382 5777 5408
intro 5778
mp 5767 5776 5779
mp 514 5763 5780
mp 104 5746 5781
= 7 428
imp 5783 80
all 5784
imp 5785 80
= 165 3352
imp 5787 80
all 5788
imp 5789 80
imp 5790 104
imp 534 5791
spec 5759 1 5760
spec 5792 5 5793
+ 123 429
= 1859 5795
imp 5796 80
all 5797
imp 5798 80
imp 5799 80
all 5800
imp 5801 80
imp 541 5802
= 3890 4269
imp 5804 80
all 5805
imp 5806 80
imp 5807 80
all 5808
imp 5809 80
imp 3925 5810
all 5811
spec 473 17 1075
spec 5812 5 5813
spec 5803 1 5814
mp 461 5815 1075
mp 470 5794 5816
= 109 428
imp 5818 80
all 5819
imp 5820 80
imp 5771 182
imp 753 5822
imp 104 3214
imp 364 5824
all 5825
spec 121 189 1075
spec 5826 17 5827
spec 5823 2379 5828
mp 313 5829 1075
= 18 2379
spec 5819 5 1075
spec 1114 5 1115
mp 5831 5832 5833
intro 5834
mp 5821 5830 5835
mp 5786 5817 5836
mp 200 5782 5837
intro 5838
intro 5839
intro 5840
gen 5841
gen 5842
gen 5843
mp 525 5738 5844
intro 5845
= 165 17
imp 5847 80
all 5848
imp 5849 80
spec 177 5 1075
+ 510 1
= 5852 17
imp 5853 80
all 5854
imp 5855 80
= 250 425
imp 5857 80
all 5858
imp 5859 80
= 3329 5
imp 5861 80
all 5862
imp 5863 80
imp 5864 3214
imp 5860 5865
spec 3227 42 3228
spec 5866 5 5867
mp 514 5868 1075
imp 182 5864
imp 534 5870
+ 3834 1
= 5872 5
imp 5873 80
all 5874
imp 5875 80
imp 182 5876
imp 3925 5877
all 5878
spec 508 17 1075
spec 5879 1 5880
spec 5871 5 5881
mp 470 5882 5816
imp 117 80
imp 5884 313
spec 224 5 1075
spec 5885 1 5886
mp 196 5887 1075
mp 222 5883 5888
mp 5856 5869 5889
mp 5850 5851 5890
intro 5891
dne 5892
intro 5893
intro 5894
gen 5895
gen 5896
gen 5897
mp 519 5846 5898
intro 5899
= 25 164
imp 5901 80
all 5902
imp 5903 80
= 109 249
imp 5905 80
all 5906
imp 5907 80
imp 3214 117
imp 5908 5909
= 124 17
imp 5911 80
all 5912
imp 5913 80
imp 104 5771
imp 5914 5915
all 5916
spec 121 5 1075
spec 5917 6 5918
spec 5910 1 5919
spec 98 5 1075
mp 5904 5920 5921
mp 182 5922 1075
= 2898 17
imp 5924 80
all 5925
imp 5926 80
= 155 17
imp 5928 80
all 5929
imp 5930 80
= 2898 131
imp 5932 80
all 5933
imp 5934 80
= 3369 129
imp 5936 80
all 5937
imp 5938 80
= 130 5
imp 5940 80
all 5941
imp 5942 80
= 3369 5
imp 5944 80
all 5945
imp 5946 80
imp 5943 5947
imp 5939 5948
+ 228 700
+ 5950 1
= 5951 17
imp 5952 80
all 5953
imp 5954 80
= 5951 5
imp 5956 80
all 5957
imp 5958 80
imp 104 5959
imp 5955 5960
all 5961
spec 121 428 1075
spec 5962 25 5963
spec 5949 5 5964
= 109 108
imp 5966 80
all 5967
imp 5968 80
= 124 123
imp 5970 80
all 5971
imp 5972 80
= 2652 5
imp 5974 80
all 5975
imp 5976 80
= 3369 2901
imp 5978 80
all 5979
imp 5980 80
imp 5977 5981
imp 5973 5982
= 2652 228
imp 5984 80
all 5985
imp 5986 80
+ 767 1
= 5988 2667
imp 5989 80
all 5990
imp 5991 80
imp 104 5992
imp 5987 5993
all 5994
= 2631 108
imp 5996 80
all 5997
imp 5998 80
+ 1513 1
= 6000 131
imp 6001 80
all 6002
imp 6003 80
imp 104 6004
imp 5999 6005
all 6006
all 6007
spec 140 17 1075
spec 6008 17 6009
spec 5995 108 6010
spec 5983 1 6011
spec 88 17 1075
mp 5969 6012 6013
= 429 5
imp 6015 80
all 6016
imp 6017 80
imp 188 5977
imp 6018 6019
spec 383 108 1075
spec 6020 1 6021
+ 129 429
= 438 6023
imp 6024 80
all 6025
imp 6026 80
imp 6027 80
all 6028
imp 6029 80
imp 6030 2123
imp 2123 6030
imp 6032 80
imp 6031 6033
+ 767 703
= 702 6035
imp 6036 80
all 6037
imp 6038 80
imp 6039 80
all 6040
imp 6041 80
imp 6042 6018
imp 6018 6042
imp 6044 80
imp 6043 6045
imp 6046 80
+ 483 895
= 4093 6048
imp 6049 80
all 6050
imp 6051 80
imp 6052 80
all 6053
imp 6054 80
= 703 5
imp 6056 80
all 6057
imp 6058 80
imp 6055 6059
imp 6059 6055
imp 6061 80
imp 6060 6062
imp 6063 80
all 6064
spec 498 108 1075
spec 6065 17 6066
spec 6047 1 6067
mp 6031 1075 1075
intro 6069
intro 6070
mp 6034 6068 6071
intro 6072
dne 6073
refl 25
law 6075
subst 1026 25 5 1075 6076
subst 3959 5 25 6077 1075
mp 6030 6074 6078
mp 2123 6022 6079
mp 188 6080 1075
mp 5771 6014 6081
mp 5935 5965 6082
= 131 1
imp 6084 5943
spec 106 25 1075
spec 6085 5 6086
mp 101 6087 1075
mp 5931 6083 6088
intro 6089
imp 3224 4678
spec 185 17 1075
spec 6091 5 6092
mp 364 6093 1075
= 1122 1
= 1122 109
refl 1120
law 6097
subst 6096 0 1 2361 6098
subst 6095 25 5 1075 6099
= 1 1122
subst 6101 1120 17 1126 6098
subst 3264 1120 5 6100 6102
mp 37 6094 6103
intro 6104
mp 188 6090 6105
mp 5927 1075 6106
intro 6107
gen 6108
mp 103 5923 6109
intro 6110
dne 6111
intro 6112
intro 6113
gen 6114
gen 6115
gen 6116
mp 509 5900 6117
intro 6118
imp 2130 2123
spec 423 17 1075
spec 6120 1 6121
+ 483 265
+ 1122 453
= 6123 6124
imp 6125 80
all 6126
imp 6127 80
imp 6128 80
all 6129
imp 6130 80
+ 428 426
+ 1120 429
= 6132 6133
imp 6134 80
all 6135
imp 6136 80
imp 6137 80
all 6138
imp 6139 80
= 526 1960
imp 6141 80
all 6142
imp 6143 80
imp 6144 80
all 6145
imp 6146 80
imp 6140 6147
+ 425 701
+ 428 703
= 6149 6150
imp 6151 80
all 6152
imp 6153 80
imp 6154 80
all 6155
imp 6156 80
= 2861 4269
imp 6158 80
all 6159
imp 6160 80
imp 6161 80
all 6162
imp 6163 80
imp 6157 6164
all 6165
+ 425 1212
= 6167 3856
imp 6168 80
all 6169
imp 6170 80
imp 6171 80
all 6172
imp 6173 80
= 3926 3846
imp 6175 80
all 6176
imp 6177 80
imp 6178 80
all 6179
imp 6180 80
imp 6174 6181
all 6182
all 6183
spec 450 17 1075
spec 6184 1 6185
spec 6166 0 6186
spec 6148 5 6187
+ 830 426
= 6189 527
imp 6190 80
all 6191
imp 6192 80
imp 6193 80
all 6194
imp 6195 80
= 1 1120
add0 5
law 6198
refl 1148
law 6200
subst 6197 1148 5 6199 6201
spec 5803 8 5814
mp 491 6203 1075
subst 5802 8 8 2386 6204
subst 6196 5 1148 6202 6205
mp 6131 6188 6206
mp 1847 6122 6207
intro 6208
mp 492 1075 6209
= 6123 463
imp 6211 80
all 6212
imp 6213 80
imp 6214 80
all 6215
imp 6216 80
+ 830 429
= 1859 6218
imp 6219 80
all 6220
imp 6221 80
imp 6222 80
all 6223
imp 6224 80
imp 6196 6225
spec 5812 8 5813
spec 6226 5 6227
+ 123 0
+ 6229 429
= 1859 6230
imp 6231 80
all 6232
imp 6233 80
imp 6234 80
all 6235
imp 6236 80
imp 6147 6140
imp 6164 6157
all 6239
imp 6181 6174
all 6241
all 6242
spec 478 17 1075
spec 6243 1 6244
spec 6240 0 6245
spec 6238 5 6246
spec 2131 1 2132
mp 402 6248 1075
mp 1847 6247 6249
subst 6237 8 8 2386 6250
subst 6196 1148 5 6199 6251
mp 6217 6228 6252
intro 6253
mp 493 6210 6254
intro 6255
gen 6256
gen 6257
gen 6258
mp 499 6119 6259
intro 6260
= 452 1840
imp 6262 80
all 6263
imp 6264 80
imp 6265 80
all 6266
imp 6267 80
+ 17 4427
= 6269 414
imp 6270 80
all 6271
imp 6272 80
spec 6266 0 1075
+ 0 67
= 4370 6275
spec 6271 1 1075
= 6269 1
= 144 1
+ 0 144
= 1 6280
= 6280 1
+ 0 4491
spec 3 4491 1075
= 6280 2
refl 6275
law 6286
subst 6285 67 4491 4498 6287
subst 6282 6283 4491 6284 6288
subst 6281 6275 4491 6289 6287
subst 6279 4491 6275 6290 4498
= 1 144
refl 67
law 6293
subst 6292 67 5 1075 6294
subst 272 67 6275 6291 6295
= 6269 25
refl 4370
law 6298
subst 6297 2210 0 4433 6299
subst 6278 1148 5 6199 6300
subst 6278 5 6275 6296 6301
mp 6276 6277 6302
intro 6303
mp 6273 6274 6304
intro 6305
mp 6268 1075 6306
intro 6307
gen 6308
mp 379 1075 6309
intro 6310
dne 6311
intro 6312
gen 6313
gen 6314
mp 482 6261 6315
intro 6316
+ 845 701
+ 2624 703
= 6318 6319
imp 6320 80
all 6321
imp 6322 80
imp 6323 80
all 6324
imp 6325 80
+ 2395 1212
+ 2621 895
= 6327 6328
imp 6329 80
all 6330
imp 6331 80
imp 6332 80
all 6333
imp 6334 80
= 3033 6319
imp 6336 80
all 6337
imp 6338 80
spec 6333 5 1075
spec 6337 1 1075
= 3033 1
+ 17 438
+ 108 2857
= 6344 1
+ 17 439
+ 108 2861
= 6347 1
= 1 2910
= 2910 1
subst 6350 2869 2865 2909 2918
subst 6349 430 2865 6351 2917
= 6347 109
refl 6346
law 6354
subst 6353 439 2873 2957 6355
subst 6348 2874 2865 2885 6356
subst 6348 2865 430 6352 6357
= 6344 109
refl 6343
law 6360
subst 6359 438 439 1075 6361
subst 6345 6346 430 6358 6362
= 1 6344
subst 6359 438 2971 3006 6361
subst 6345 3013 2969 3018 6365
subst 6364 6343 2969 6366 6361
subst 6342 3010 2969 3032 3037
subst 6342 2969 6343 6367 6368
subst 6342 6343 430 6363 6369
mp 431 6341 6370
intro 6371
mp 6339 6340 6372
intro 6373
mp 6335 1075 6374
intro 6375
gen 6376
mp 442 1075 6377
intro 6378
dne 6379
mp 6326 1075 6380
intro 6381
gen 6382
mp 445 1075 6383
intro 6384
dne 6385
intro 6386
gen 6387
gen 6388
gen 6389
gen 6390
mp 479 6317 6391
intro 6392
= 526 5795
imp 6394 80
all 6395
imp 6396 80
imp 6397 80
all 6398
imp 6399 80
= 2861 3960
imp 6401 80
all 6402
imp 6403 80
imp 6404 80
all 6405
imp 6406 80
spec 6405 1 1075
= 454 452
spec 6395 5 1075
+ 123 4453
= 1 6411
refl 452
law 6413
subst 6412 452 454 1075 6414
mp 6409 6410 6415
intro 6416
mp 6397 6408 6417
intro 6418
mp 6407 1075 6419
intro 6420
gen 6421
mp 457 1075 6422
intro 6423
dne 6424
mp 6400 1075 6425
intro 6426
gen 6427
mp 460 1075 6428
intro 6429
dne 6430
intro 6431
gen 6432
gen 6433
gen 6434
mp 474 6393 6435
intro 6436
= 2857 704
imp 6438 80
all 6439
imp 6440 80
spec 1499 5 1075
spec 6439 1 1075
= 6343 6346
+ 1 2857
+ 1 2861
= 6445 6446
= 2857 2861
imp 6447 6448
+ 1 5316
= 6450 13
= 5316 5
imp 6451 6452
all 6453
spec 46 438 1075
spec 6454 439 6455
spec 6449 17 6456
= 1 6347
subst 6458 6346 2865 6357 6355
subst 6350 2865 6346 6459 6351
subst 6342 430 6346 6460 1075
= 1 3033
subst 6462 427 2969 6368 3036
subst 6345 2969 427 6463 6366
subst 6345 427 6346 6461 6464
mp 6444 6457 6465
mp 440 6443 6466
intro 6467
mp 6441 6442 6468
intro 6469
mp 1501 1075 6470
intro 6471
gen 6472
mp 433 1075 6473
intro 6474
dne 6475
mp 711 1075 6476
intro 6477
gen 6478
mp 436 1075 6479
intro 6480
dne 6481
intro 6482
gen 6483
gen 6484
gen 6485
gen 6486
mp 451 6437 6487
intro 6488
= 453 108
imp 6490 80
all 6491
imp 6492 80
+ 108 142
= 453 6494
imp 6495 80
all 6496
imp 6497 80
= 453 142
imp 6499 80
all 6500
imp 6501 80
= 429 2901
imp 6503 80
all 6504
imp 6505 80
= 429 123
imp 6507 80
all 6508
imp 6509 80
imp 6506 6510
imp 6018 6511
= 703 18
imp 6513 80
all 6514
imp 6515 80
= 703 17
imp 6517 80
all 6518
imp 6519 80
imp 6516 6520
imp 6059 6521
all 6522
spec 411 108 1075
spec 6523 17 6524
spec 6512 144 6525
= 144 144
spec 6500 5 1075
refl 144
law 6529
mp 6527 6528 6530
intro 6531
mp 6502 6526 6532
= 295 413
spec 6496 1 1075
= 265 1
= 1 6494
refl 413
law 6538
subst 6537 413 414 1075 6539
+ 0 265
= 1 6541
= 6541 1
+ 0 4495
spec 3 4495 1075
= 6541 2
* 1 123
= 453 6547
spec 63 108 1075
spec 6548 1 6549
refl 414
law 6551
subst 6546 295 4495 6550 6552
subst 6543 6544 4495 6545 6553
subst 6542 414 4495 6554 6552
subst 6536 4495 414 6555 6550
subst 6536 414 413 6540 6556
mp 6534 6535 6557
intro 6558
mp 6498 6533 6559
mp 6493 1075 6560
intro 6561
gen 6562
mp 417 1075 6563
intro 6564
dne 6565
mp 394 1075 6566
intro 6567
gen 6568
mp 420 1075 6569
intro 6570
dne 6571
intro 6572
gen 6573
gen 6574
mp 424 6489 6575
intro 6576
= 295 2379
imp 6578 80
all 6579
imp 6580 80
= 453 17
imp 6582 80
all 6583
imp 6584 80
= 453 18
imp 6586 80
all 6587
imp 6588 80
imp 6589 2123
imp 6585 6590
= 429 17
imp 6592 80
all 6593
imp 6594 80
= 429 18
imp 6596 80
all 6597
imp 6598 80
imp 6599 6018
imp 6595 6600
all 6601
spec 406 17 1075
spec 6602 1 6603
spec 6591 5 6604
mp 402 6605 1075
subst 2123 8 13 2384 1075
mp 6581 6606 6607
intro 6608
intro 6609
gen 6610
gen 6611
gen 6612
mp 412 6577 6613
intro 6614
= 453 483
imp 6616 80
all 6617
= 429 108
imp 6619 80
all 6620
imp 6621 80
+ 830 1
= 6623 123
imp 6624 80
all 6625
imp 6626 80
spec 83 123 1075
subst 6059 0 17 4918 6628
intro 6629
= 109 0
imp 6631 80
all 6632
imp 6633 80
spec 389 17 1075
+ 0 123
= 2898 6636
imp 6637 80
all 6638
imp 6639 80
+ 0 5
= 2902 6641
imp 6642 80
all 6643
imp 6644 80
= 124 0
imp 6646 80
all 6647
imp 6648 80
imp 6645 6649
= 2668 18
imp 6651 80
all 6652
imp 6653 80
= 2652 17
imp 6655 80
all 6656
imp 6657 80
imp 6654 6658
all 6659
spec 162 17 1075
spec 6660 0 6661
spec 6650 108 6662
= 6623 6636
imp 6664 80
all 6665
imp 6666 80
= 2898 830
imp 6668 80
all 6669
imp 6670 80
= 3369 747
imp 6672 80
all 6673
imp 6674 80
+ 747 1
= 6676 5
imp 6677 80
all 6678
imp 6679 80
imp 6680 5947
imp 6675 6681
+ 0 108
spec 5962 483 5963
spec 6682 6683 6684
= 428 483
= 2624 1
imp 6687 5947
spec 106 428 1075
spec 6688 483 6689
= 1 830
refl 483
law 6692
subst 6691 483 428 2921 6693
mp 6686 6690 6694
mp 6671 6685 6695
= 124 6636
imp 6697 80
all 6698
imp 6699 80
= 6676 228
imp 6701 80
all 6702
imp 6703 80
imp 5977 6680
imp 6704 6705
+ 755 1
= 6707 17
imp 6708 80
all 6709
imp 6710 80
= 6707 5
imp 6712 80
all 6713
imp 6714 80
imp 104 6715
imp 6711 6716
all 6717
spec 121 483 1075
spec 6718 108 6719
spec 6706 6683 6720
mp 6627 6721 1075
= 108 6683
imp 4191 5977
spec 106 108 1075
spec 6724 6683 6725
= 1 6636
spec 3 108 1075
refl 6683
law 6729
subst 6727 6683 108 6728 6730
mp 6723 6726 6731
mp 6700 6722 6732
mp 6667 6696 6733
mp 6640 6663 6734
mp 6634 6635 6735
mp 284 6630 6736
intro 6737
= 4652 123
imp 6739 80
all 6740
imp 6741 80
= 6623 426
imp 6743 80
all 6744
imp 6745 80
= 6676 2847
imp 6747 80
all 6748
imp 6749 80
+ 2847 1
= 6751 5
imp 6752 80
all 6753
imp 6754 80
imp 6755 6680
imp 6750 6756
spec 6718 453 6719
spec 6757 108 6758
= 483 453
= 830 1
imp 6761 6680
spec 106 483 1075
spec 6762 453 6763
= 1 426
refl 453
law 6766
subst 6765 453 483 1075 6767
mp 6760 6764 6768
mp 6746 6759 6769
= 4454 123
imp 6771 80
all 6772
imp 6773 80
= 4652 4453
imp 6775 80
all 6776
imp 6777 80
* 700 108
= 6751 6779
imp 6780 80
all 6781
imp 6782 80
+ 6779 1
= 6784 5
imp 6785 80
all 6786
imp 6787 80
imp 6788 6755
imp 6783 6789
+ 5315 1
= 6791 17
imp 6792 80
all 6793
imp 6794 80
= 6791 5
imp 6796 80
all 6797
imp 6798 80
imp 104 6799
imp 6795 6800
all 6801
spec 121 453 1075
spec 6802 265 6803
spec 6790 108 6804
= 2631 700
imp 6806 80
all 6807
imp 6808 80
= 6751 701
imp 6810 80
all 6811
imp 6812 80
imp 104 6813
imp 6809 6814
= 2643 886
imp 6816 80
all 6817
imp 6818 80
+ 5323 1
= 6820 1212
imp 6821 80
all 6822
imp 6823 80
imp 104 6824
imp 6819 6825
all 6826
= 5658 108
imp 6828 80
all 6829
imp 6830 80
+ 5320 1
= 6832 144
imp 6833 80
all 6834
imp 6835 80
imp 104 6836
imp 6831 6837
all 6838
all 6839
spec 153 123 1075
spec 6840 123 6841
spec 6827 1 6842
spec 6815 5 6843
spec 88 123 1075
mp 5987 6844 6845
imp 5884 5742
spec 202 5 1075
spec 6847 1 6848
mp 196 6849 1075
mp 200 6846 6850
mp 6778 6805 6851
= 265 108
= 4453 1
imp 6854 6788
spec 106 265 1075
spec 6855 108 6856
mp 6853 6857 1075
mp 6774 6852 6858
mp 6742 6770 6859
mp 6627 6738 6860
mp 6622 1075 6861
intro 6862
= 703 123
imp 6864 80
all 6865
imp 6866 80
spec 6865 1 1075
= 5795 830
= 2919 2891
= 701 123
imp 6870 6871
+ 1 5323
= 6873 13
= 5323 5
imp 6874 6875
all 6876
spec 46 429 1075
spec 6877 108 6878
spec 6872 123 6879
= 702 1
+ 4453 429
+ 6779 701
= 6883 1
* 228 25
* 700 131
= 6886 1
= 6886 703
refl 6885
law 6889
subst 6888 25 5 1075 6890
subst 6887 426 830 1075 6891
= 1 6886
* 700 109
+ 6779 703
= 6894 6895
* 886 8
+ 1212 895
= 6897 6898
all 6899
spec 71 228 1075
spec 6900 17 6901
spec 6896 1 6902
subst 6893 6885 6882 6903 6890
subst 6884 6885 830 6892 6904
= 702 2919
= 1 6779
refl 4453
law 6908
subst 6907 4453 123 1075 6909
refl 5795
law 6911
subst 6906 123 4453 6910 6912
subst 6881 6882 830 6905 6913
mp 6869 6880 6914
mp 6619 6868 6915
intro 6916
mp 6867 1075 6917
intro 6918
gen 6919
mp 103 1075 6920
intro 6921
dne 6922
mp 6622 1075 6923
intro 6924
mp 196 6863 6925
intro 6926
dne 6927
mp 6622 1075 6928
intro 6929
gen 6930
mp 6618 1075 6931
intro 6932
dne 6933
mp 6585 1075 6934
intro 6935
gen 6936
mp 393 1075 6937
intro 6938
dne 6939
intro 6940
intro 6941
gen 6942
gen 6943
gen 6944
mp 407 6615 6945
intro 6946
spec 210 1 1075
spec 209 0 6948
mp 388 6949 1075
mp 93 6950 2255
intro 6951
gen 6952
mp 390 6947 6953
intro 6954
= 4390 17
imp 6956 80
all 6957
imp 6958 80
= 109 144
imp 6960 80
all 6961
imp 6962 80
= 124 142
imp 6964 80
all 6965
imp 6966 80
= 143 5
imp 6968 80
all 6969
imp 6970 80
imp 6971 5771
imp 6967 6972
imp 104 5977
imp 6658 6974
all 6975
spec 121 17 1075
spec 6976 67 6977
spec 6973 5 6978
= 124 265
imp 6980 80
all 6981
imp 6982 80
imp 216 6983
spec 375 17 1075
spec 6984 1 6985
mp 216 6986 2260
mp 6963 6979 6987
imp 6279 6971
spec 106 67 1075
spec 6989 5 6990
mp 377 6991 1075
mp 6959 6988 6992
intro 6993
= 144 295
subst 6995 1 0 1075 6294
subst 6279 2210 0 4433 6996
subst 272 67 0 6997 6295
mp 342 1075 6998
intro 6999
mp 188 6994 7000
mp 113 1075 7001
intro 7002
gen 7003
mp 379 1075 7004
intro 7005
dne 7006
intro 7007
intro 7008
gen 7009
gen 7010
mp 384 6955 7011
intro 7012
* 17 51
+ 7014 1
= 7015 66
imp 7016 80
all 7017
imp 7018 80
= 25 7014
imp 7020 80
all 7021
imp 7022 80
* 108 51
= 109 7024
imp 7025 80
all 7026
imp 7027 80
+ 7024 1
= 7029 5
imp 7030 80
all 7031
imp 7032 80
imp 7033 117
imp 7028 7034
* 5 51
spec 5917 7036 5918
spec 7035 56 7037
= 5 7036
imp 272 117
spec 106 5 1075
spec 7040 7036 7041
= 1 7014
spec 53 5 1075
refl 7036
law 7045
subst 7043 7036 5 7044 7046
mp 7039 7042 7047
mp 7023 7038 7048
= 25 17
imp 7050 80
all 7051
imp 7052 80
= 7029 144
imp 7054 80
all 7055
imp 7056 80
imp 216 7057
imp 5969 7058
= 143 265
imp 7060 80
all 7061
imp 7062 80
imp 104 7063
imp 5973 7064
all 7065
= 2652 108
imp 7067 80
all 7068
imp 7069 80
= 4454 144
imp 7071 80
all 7072
imp 7073 80
imp 104 7074
imp 7070 7075
all 7076
all 7077
spec 153 5 1075
spec 7078 5 7079
spec 7066 51 7080
spec 7059 1 7081
spec 88 5 1075
mp 7053 7082 7083
mp 216 7084 1075
mp 7019 7049 7085
intro 7086
gen 7087
gen 7088
mp 376 7013 7089
intro 7090
= 17 17
imp 342 7092
+ 67 108
= 7094 108
imp 7095 80
all 7096
imp 7097 80
imp 7098 80
imp 364 7099
imp 7100 80
imp 348 7101
imp 7102 80
imp 7093 7103
imp 7104 80
imp 4781 80
imp 2276 100
imp 7106 7107
all 7108
imp 284 1975
= 296 700
imp 7111 80
all 7112
imp 7113 80
imp 7114 80
imp 294 7115
imp 7116 80
imp 290 7117
imp 7118 80
imp 7110 7119
imp 7120 80
imp 284 1179
= 314 700
imp 7123 80
all 7124
imp 7125 80
imp 7126 80
imp 313 7127
imp 7128 80
imp 290 7129
imp 7130 80
imp 7122 7131
imp 7132 80
imp 7133 100
imp 7121 7134
all 7135
all 7136
spec 330 17 1075
spec 7137 5 7138
spec 7109 1 7139
spec 327 17 7140
mp 360 7141 1075
+ 2206 17
= 7143 17
imp 7144 80
imp 364 7145
imp 7146 80
+ 2210 1
= 7148 108
imp 7149 80
imp 313 7150
imp 7151 80
imp 7152 325
imp 4394 2276
all 7154
imp 4407 7133
all 7156
all 7157
spec 340 17 1075
spec 7158 5 7159
spec 7155 0 7160
spec 7153 17 7161
mp 364 1075 1075
+ 2210 108
= 7164 1
+ 0 17
spec 3 17 1075
= 7164 1103
refl 7143
law 7169
subst 7168 2206 0 2218 7170
subst 7165 7166 17 7167 7171
mp 7144 7163 7172
intro 7173
mp 7147 7162 7174
mp 7105 7142 7175
intro 7176
intro 7177
gen 7178
gen 7179
gen 7180
mp 369 7091 7181
intro 7182
mp 309 1075 4922
mp 313 1075 4913
spec 316 5 1075
mp 335 1075 4576
intro 7187
dne 7188
mp 333 7186 7189
intro 7190
mp 318 7185 7191
intro 7192
intro 7193
mp 322 7184 7194
intro 7195
intro 7196
gen 7197
gen 7198
gen 7199
gen 7200
mp 341 7183 7201
intro 7202
imp 734 298
imp 7204 80
imp 4209 80
imp 100 7206
= 227 228
imp 7208 80
all 7209
imp 7210 80
+ 265 108
= 7212 228
imp 7213 80
imp 7211 7214
imp 7215 80
+ 4453 123
= 7217 700
imp 7218 80
imp 829 7219
imp 7220 80
imp 4191 80
imp 37 7222
imp 7223 80
imp 4656 7224
imp 7221 7225
= 3284 886
imp 7227 80
all 7228
imp 7229 80
+ 6779 228
= 7231 886
imp 7232 80
imp 7230 7233
imp 7234 80
= 228 1
imp 7236 80
imp 271 7237
imp 7238 80
imp 4676 7239
imp 7235 7240
all 7241
* 886 123
+ 7243 17
= 7244 1257
imp 7245 80
imp 2415 7246
imp 7247 80
imp 4693 4659
imp 7248 7249
all 7250
all 7251
spec 4720 5 4736
spec 7252 108 7253
spec 7242 1 7254
spec 7226 17 7255
mp 7216 7256 1075
mp 4634 7257 1075
mp 4209 1075 1075
intro 7259
intro 7260
mp 7207 7258 7261
intro 7262
dne 7263
intro 7264
mp 4634 7265 4753
mp 4209 1075 7266
intro 7267
gen 7268
mp 4628 1075 7269
intro 7270
dne 7271
intro 7272
mp 4629 7273 4767
intro 7274
mp 753 7275 4775
intro 7276
= 0 108
imp 7278 80
= 2 123
imp 7280 80
all 7281
imp 7282 80
spec 2252 108 2253
spec 93 108 1075
mp 7283 7284 7285
subst 187 0 108 1075 2202
mp 724 1075 7287
intro 7288
mp 7279 7286 7289
mp 730 4787 7290
mp 4632 7277 7291
intro 7292
mp 734 1075 1075
mp 297 7294 1075
intro 7295
mp 7205 7293 7296
mp 37 1075 7297
intro 7298
gen 7299
mp 299 1075 7300
intro 7301
dne 7302
intro 7303
mp 300 1075 1075
intro 7305
intro 7306
mp 302 1075 7307
intro 7308
dne 7309
mp 300 7304 7310
intro 7311
mp 294 1075 1075
intro 7313
intro 7314
mp 302 1075 7315
intro 7316
dne 7317
mp 294 7312 7318
intro 7319
mp 304 1075 1075
intro 7321
intro 7322
mp 306 1075 7323
intro 7324
dne 7325
mp 290 7326 4570
mp 303 7320 7327
mp 100 1075 7328
intro 7329
subst 792 1 108 4590 2360
mp 286 1075 1075
intro 7332
intro 7333
mp 306 1075 7334
intro 7335
dne 7336
mp 284 7337 1075
subst 272 108 1 7331 7338
mp 100 1075 7339
intro 7340
mp 4528 7330 7341
intro 7342
dne 7343
intro 7344
intro 7345
gen 7346
gen 7347
gen 7348
gen 7349
mp 331 7203 7350
intro 7351
= 228 189
imp 7353 80
all 7354
spec 217 123 1075
= 212 249
imp 7357 80
all 7358
imp 7359 80
imp 3224 216
imp 5195 7361
spec 4899 164 4900
spec 7362 123 7363
spec 4903 17 4904
mp 4563 7365 4565
mp 7360 7364 7366
intro 4751
intro 7368
mp 259 1075 7369
intro 7370
dne 7371
mp 254 7367 7372
mp 670 7356 7373
= 123 17
imp 271 80
imp 7375 7376
imp 7377 80
= 227 6
imp 7379 80
all 7380
imp 7381 80
* 189 123
+ 7383 108
= 7384 700
imp 7385 80
imp 7382 7386
imp 7387 80
* 189 17
+ 7389 5
= 7390 700
imp 7391 80
imp 169 7392
imp 7393 80
= 109 228
imp 7395 80
all 7396
imp 7397 80
= 8 700
imp 7399 80
all 7400
imp 7401 80
imp 7402 7236
imp 3210 7403
spec 210 123 1075
spec 7404 17 7405
= 250 164
imp 7407 80
all 7408
imp 7409 80
* 6 108
+ 7411 17
= 7412 886
+ 55 123
= 7414 886
= 8 123
imp 7416 80
all 7417
imp 7418 80
imp 7415 7419
imp 7413 7420
imp 7410 7421
= 227 249
imp 7423 80
all 7424
imp 7425 80
* 164 5
+ 7427 108
= 7428 1257
+ 4950 228
= 7430 1257
imp 7431 200
imp 7429 7432
imp 7426 7433
all 7434
= 825 226
imp 7436 80
all 7437
imp 7438 80
+ 4967 123
= 7440 1318
+ 557 17
= 7442 1318
imp 7443 200
imp 7441 7444
imp 7439 7445
all 7446
all 7447
= 235 1379
= 238 1379
imp 7450 200
imp 7449 7451
imp 233 7452
all 7453
all 7454
all 7455
= 235 1439
= 238 1439
imp 7458 200
imp 7457 7459
imp 233 7460
all 7461
all 7462
all 7463
all 7464
spec 247 700 1075
spec 7465 1 7466
spec 7456 5 7467
spec 7448 108 7468
spec 7435 17 7469
spec 7422 123 7470
mp 169 7471 1075
mp 7391 7472 1075
mp 7385 7473 1075
mp 7070 7406 7474
= 825 164
imp 7476 80
all 7477
imp 7478 80
* 6 228
+ 7480 123
= 7481 886
+ 55 17
= 7483 886
imp 7484 7402
imp 7482 7485
imp 7479 7486
= 3284 249
imp 7488 80
all 7489
imp 7490 80
+ 7427 228
= 7492 1257
+ 4950 108
= 7494 1257
imp 7495 200
imp 7493 7496
imp 7491 7497
all 7498
s 886
+ 7500 1
= 7501 226
imp 7502 80
all 7503
imp 7504 80
+ 4967 700
= 7506 1318
imp 7507 7444
imp 7505 7508
all 7509
all 7510
spec 7456 108 7467
spec 7511 5 7512
spec 7499 123 7513
spec 7487 17 7514
mp 7382 7515 1075
mp 7385 7516 1075
mp 7391 7517 1075
mp 7398 7475 7518
mp 7375 1075 7519
+ 7383 5
= 7384 7521
= 2891 42
imp 7523 7375
= 2653 13
imp 7525 4677
all 7526
spec 46 108 1075
spec 7527 5 7528
spec 7524 7383 7529
= 7481 1
= 886 1
= 7412 7483
refl 123
law 7534
subst 1179 123 17 7519 7535
refl 7390
law 7537
subst 7533 17 123 7536 7538
= 1 7412
subst 7540 7390 700 1075 7538
subst 7532 7390 7521 7539 7541
subst 7531 700 7521 7542 1075
mp 7522 7530 7543
mp 271 7520 7544
intro 7545
intro 7546
mp 7391 1075 1075
intro 7548
intro 7549
mp 7393 1075 7550
intro 7551
dne 7552
mp 7391 7547 7553
intro 7554
mp 169 1075 1075
intro 7556
intro 7557
mp 7393 1075 7558
intro 7559
dne 7560
mp 169 7555 7561
intro 7562
+ 4495 17
= 7564 886
imp 7565 80
imp 3214 7566
imp 7567 80
subst 7568 228 189 1075 1075
mp 7394 7563 7569
intro 7570
mp 7385 1075 1075
intro 7572
intro 7573
mp 7387 1075 7574
intro 7575
dne 7576
mp 7385 7571 7577
intro 7578
mp 7382 1075 1075
intro 7580
intro 7581
mp 7387 1075 7582
intro 7583
dne 7584
mp 7382 7579 7585
intro 7586
= 825 5
imp 7588 80
all 7589
imp 7590 80
+ 2864 123
= 7592 886
imp 7593 80
imp 7591 7594
imp 7595 80
subst 7596 228 189 1075 1075
mp 7388 7587 7597
mp 7378 1075 7598
intro 7599
gen 7600
mp 7355 7374 7601
intro 7602
dne 7603
intro 7604
intro 7605
gen 7606
gen 7607
gen 7608
gen 7609
gen 7610
gen 7611
mp 283 7352 7612
intro 7613
* 229 17
+ 7615 123
s 7616
+ 7617 1
= 7618 7616
imp 7619 80
all 7620
imp 7621 80
spec 177 235 1075
* 229 5
+ 7624 108
+ 7625 1
= 7626 7616
imp 7627 80
all 7628
imp 7629 80
= 7618 7625
imp 7631 80
all 7632
imp 7633 80
* 3279 108
+ 7635 228
s 7636
+ 7637 1
* 3279 17
+ 7639 123
= 7638 7640
imp 7641 80
all 7642
imp 7643 80
+ 7640 1
= 7645 5
imp 7646 80
all 7647
imp 7648 80
= 7638 5
imp 7650 80
all 7651
imp 7652 80
imp 7649 7653
imp 7644 7654
* 7500 123
+ 7656 700
s 7657
+ 7658 1
= 7659 17
imp 7660 80
all 7661
imp 7662 80
= 7659 5
imp 7664 80
all 7665
imp 7666 80
imp 104 7667
imp 7663 7668
all 7669
s 235
spec 121 7671 1075
spec 7670 238 7672
spec 7655 235 7673
+ 7615 229
+ 7675 1
= 7676 7625
imp 7677 80
all 7678
imp 7679 80
= 7618 7675
imp 7681 80
all 7682
imp 7683 80
+ 7635 3279
= 7638 7685
imp 7686 80
all 7687
imp 7688 80
+ 7685 1
= 7690 5
imp 7691 80
all 7692
imp 7693 80
imp 7694 7653
imp 7689 7695
spec 7670 5215 7672
spec 7696 238 7697
+ 7615 226
+ 7699 1
= 7700 7675
imp 7701 80
all 7702
imp 7703 80
= 7618 7699
imp 7705 80
all 7706
imp 7707 80
+ 7635 229
= 7638 7709
imp 7710 80
all 7711
imp 7712 80
+ 7709 1
= 7714 5
imp 7715 80
all 7716
imp 7717 80
imp 7718 7653
imp 7713 7719
+ 234 249
spec 7670 7721 7672
spec 7720 5215 7722
= 7671 7721
= 7617 1
imp 7725 7653
spec 106 7671 1075
spec 7726 7721 7727
= 1 7699
addS 234 108
law 7730
refl 7721
law 7732
subst 7729 7721 7671 7731 7733
mp 7724 7728 7734
mp 7708 7723 7735
+ 7615 1
= 7737 7615
imp 7738 80
all 7739
imp 7740 80
+ 7635 1
= 7742 7635
imp 7743 80
all 7744
imp 7745 80
+ 7635 5
= 7714 7747
imp 7748 80
all 7749
imp 7750 80
imp 7591 7751
imp 7746 7752
+ 7656 1
= 7754 7656
imp 7755 80
all 7756
imp 7757 80
+ 7656 17
+ 7759 1
+ 7656 5
= 7760 7761
imp 7762 80
all 7763
imp 7764 80
imp 104 7765
imp 7758 7766
all 7767
s 1257
* 7769 228
+ 7770 1
= 7771 108
imp 7772 80
all 7773
imp 7774 80
+ 7770 17
+ 7776 1
= 7777 131
imp 7778 80
all 7779
imp 7780 80
imp 104 7781
imp 7775 7782
all 7783
all 7784
spec 140 234 1075
spec 7785 234 7786
spec 7768 249 7787
spec 7753 226 7788
spec 88 234 1075
mp 7741 7789 7790
mp 233 7791 1075
mp 7704 7736 7792
mp 7684 7698 7793
+ 7624 1
= 7795 7625
imp 7796 80
all 7797
imp 7798 80
= 7676 7624
imp 7800 80
all 7801
imp 7802 80
= 7690 7639
imp 7804 80
all 7805
imp 7806 80
+ 7639 1
= 7808 5
imp 7809 80
all 7810
imp 7811 80
imp 7812 7694
imp 7807 7813
+ 7656 7500
+ 7815 1
= 7816 17
imp 7817 80
all 7818
imp 7819 80
= 7816 5
imp 7821 80
all 7822
imp 7823 80
imp 104 7824
imp 7820 7825
all 7826
spec 121 5215 1075
spec 7827 237 7828
spec 7814 238 7829
* 229 164
+ 7831 1
= 7832 7624
imp 7833 80
all 7834
imp 7835 80
= 7676 7831
imp 7837 80
all 7838
imp 7839 80
* 3279 249
= 7690 7841
imp 7842 80
all 7843
imp 7844 80
+ 7841 1
= 7846 5
imp 7847 80
all 7848
imp 7849 80
imp 7850 7694
imp 7845 7851
spec 7827 5211 7828
spec 7852 237 7853
= 5215 5211
= 7675 1
imp 7856 7694
spec 106 5215 1075
spec 7857 5211 7858
= 1 7831
mulS 226 5
law 7861
refl 5211
law 7863
subst 7860 5211 5215 7862 7864
mp 7855 7859 7865
mp 7840 7854 7866
= 825 229
imp 7868 80
all 7869
imp 7870 80
= 3284 3279
imp 7872 80
all 7873
imp 7874 80
* 3279 5
= 7846 7876
imp 7877 80
all 7878
imp 7879 80
imp 3214 7880
imp 7875 7881
= 7501 7500
imp 7883 80
all 7884
imp 7885 80
* 7500 17
+ 7887 1
* 7500 5
= 7888 7889
imp 7890 80
all 7891
imp 7892 80
imp 104 7893
imp 7886 7894
all 7895
+ 7769 1
= 7897 108
imp 7898 80
all 7899
imp 7900 80
* 7769 17
+ 7902 1
= 7903 144
imp 7904 80
all 7905
imp 7906 80
imp 104 7907
imp 7901 7908
all 7909
all 7910
spec 153 226 1075
spec 7911 226 7912
spec 7896 6 7913
spec 7882 1 7914
spec 88 226 1075
mp 7871 7915 7916
mp 182 7917 1075
mp 7836 7867 7918
mp 7803 7830 7919
= 238 238
spec 7797 17 1075
refl 238
law 7923
mp 7921 7922 7924
intro 7925
mp 7799 7920 7926
mp 7680 7794 7927
mp 7634 7674 7928
= 238 235
= 7625 1
imp 7931 7649
spec 106 238 1075
spec 7932 235 7933
= 1 7616
refl 235
law 7936
subst 7935 235 228 1075 7937
subst 7931 228 235 7938 1075
mp 7930 7934 7939
mp 7630 7929 7940
mp 7622 7623 7941
intro 7942
imp 200 80
spec 224 1 1075
spec 223 5 7945
mp 7944 7946 1075
mp 182 7943 7947
intro 7948
dne 7949
intro 7950
intro 7951
intro 7952
gen 7953
gen 7954
gen 7955
gen 7956
gen 7957
gen 7958
mp 248 7614 7959
intro 7960
imp 792 80
spec 206 1 1075
spec 205 5 7963
mp 200 7964 6850
spec 7040 1 7041
subst 792 1 5 1075 2360
mp 100 7966 7967
mp 104 1075 7968
intro 7969
mp 7962 7965 7970
intro 7971
gen 7972
gen 7973
mp 225 7961 7974
intro 7975
spec 194 1 1075
mp 188 7977 2363
intro 7978
gen 7979
mp 218 7976 7980
intro 7981
spec 3227 1 3228
spec 5825 5 7983
imp 273 3214
imp 117 7985
spec 206 5 1075
spec 7986 1 7987
mp 104 7988 1075
mp 183 7989 1075
mp 182 7984 7990
mp 200 7991 1075
mp 5850 5851 7992
intro 7993
dne 7994
intro 7995
intro 7996
gen 7997
gen 7998
mp 211 7982 7999
intro 8000
mp 188 7977 1075
spec 3430 1 1075
= 3423 1
subst 308 17 131 3269 4917
= 3423 124
+ 51 1103
+ 108 189
+ 123 6
= 1 8009
= 8009 1
+ 108 212
+ 123 1109
= 8013 1
+ 51 109
+ 51 2901
= 8016 212
spec 2892 1 2893
refl 8015
law 8019
subst 8017 109 1103 8018 8020
+ 123 212
+ 51 124
= 8022 8023
spec 3358 51 3359
spec 8024 1 8025
subst 8014 8015 8007 8021 8026
= 8009 124
refl 8008
law 8029
subst 8028 189 212 1162 8030
subst 8011 8012 8007 8027 8031
subst 8010 8008 8007 8032 8030
+ 51 108
+ 8034 1
+ 51 123
+ 8036 5
= 8037 1
+ 8036 1
= 8039 8023
+ 1109 1
+ 51 8
= 8041 8042
all 8043
spec 23 51 1075
spec 8044 108 8045
spec 8040 1 8046
subst 8038 8015 8007 8021 8047
= 3423 13
= 226 1
spec 2892 51 2893
+ 123 51
= 1 8052
= 8052 1
s 6229
= 8055 189
refl 1123
law 8057
subst 8056 1122 108 4321 8058
addS 108 0
law 8060
subst 8054 1123 249 8059 8061
refl 1117
law 8063
subst 8053 1117 249 8062 8064
subst 8050 1117 8034 8051 8065
refl 250
law 8067
subst 8049 249 8034 8066 8068
subst 8004 8035 8007 8048 8069
subst 8004 8007 8008 8033 8070
subst 8006 189 5 4945 8071
subst 8004 131 17 8005 8072
mp 361 8003 8073
intro 8074
mp 3432 1075 8075
intro 8076
gen 8077
mp 192 8002 8078
intro 8079
dne 8080
mp 364 1075 8081
intro 8082
= 108 109
subst 8084 0 1 2361 6102
subst 3264 25 5 1075 8085
mp 37 1075 8086
intro 8087
dne 8088
mp 364 1075 8089
intro 8090
mp 188 8083 8091
intro 8092
dne 8093
mp 364 1075 8094
intro 8095
gen 8096
mp 103 1075 8097
intro 8098
dne 8099
intro 8100
intro 8101
gen 8102
gen 8103
mp 207 8001 8104
intro 8105
imp 182 80
= 8 164
imp 8108 80
all 8109
imp 8110 80
imp 8107 8111
all 8112
imp 202 8113
all 8114
imp 93 80
imp 8116 388
all 8117
ind 202
mp 93 1075 2255
intro 8120
dne 8121
intro 8122
gen 8123
mp 8118 8119 8124
= 25 249
imp 8126 80
all 8127
imp 8128 80
= 8 226
imp 8130 80
all 8131
imp 8132 80
spec 171 1 1075
spec 170 17 8134
imp 5771 80
imp 8136 7419
spec 8137 1 1075
imp 5771 7382
spec 171 17 1075
spec 8139 1 8140
mp 117 8141 1075
subst 3224 189 5 4945 8142
mp 364 1075 8143
intro 8144
mp 5884 8138 8145
mp 5742 8135 8146
subst 8133 189 5 4945 8147
mp 8129 1075 8148
intro 8149
gen 8150
mp 192 8002 8151
intro 8152
dne 8153
mp 8111 1075 8154
intro 8155
= 8 249
imp 8157 80
all 8158
imp 8159 80
spec 93 6 1075
subst 8160 0 1 2361 8161
mp 8111 1075 8162
intro 8163
mp 188 8156 8164
intro 8165
dne 8166
intro 8167
gen 8168
intro 8169
gen 8170
mp 8115 8125 8171
mp 203 8106 8172
intro 8173
= 189 0
imp 8175 80
= 6 189
imp 8177 80
all 8178
imp 8179 80
imp 8176 8180
imp 194 8181
all 8182
imp 2152 80
= 0 189
imp 8185 80
all 8186
imp 8187 80
imp 8184 8188
ind 194
mp 2152 1075 2202
intro 8191
dne 8192
intro 8193
mp 8189 8190 8194
= 189 189
spec 8178 1 1075
mp 8196 8197 1164
intro 8198
intro 8199
intro 8200
gen 8201
mp 8183 8195 8202
mp 195 8174 8203
intro 8204
mp 182 7984 1075
spec 106 1 1075
spec 105 5 8207
mp 792 8208 4293
mp 200 8206 8209
mp 5850 5851 8210
intro 8211
intro 8212
gen 8213
gen 8214
mp 186 8205 8215
intro 8216
nz 1
law 8218
+ 5 189
= 8220 1148
+ 1 6
= 8222 1146
= 6 0
imp 8223 8224
+ 1 164
= 8226 13
= 164 5
imp 8227 8228
all 8229
spec 46 189 1075
spec 8230 0 8231
spec 8225 5 8232
+ 17 6
= 8234 1
+ 164 5
= 8236 1
subst 8237 5 1148 6202 1075
+ 51 13
= 1 8236
+ 1101 5
= 8241 1
+ 51 18
= 8243 212
refl 8042
law 8245
subst 8244 8 13 2384 8246
+ 1101 1
+ 51 25
= 8248 8249
spec 8044 5 8045
spec 8250 1 8251
subst 8242 8042 8239 8247 8252
= 8236 13
spec 2382 51 2383
= 1 1113
= 1113 1
= 1121 189
refl 1149
law 8259
subst 8258 1148 5 6199 8260
addS 5 0
law 8262
subst 8257 1149 6 8261 8263
refl 1143
law 8265
subst 8256 1143 6 8264 8266
subst 5154 1143 1109 8255 8267
refl 7
law 8269
subst 8254 6 1109 8268 8270
subst 8237 8041 8239 8253 8271
subst 8240 7 8239 8272 8270
+ 5 212
+ 17 1109
= 8275 1
+ 17 212
= 8277 8249
+ 5 109
= 3332 8279
all 8280
spec 34 5 1075
spec 8281 51 8282
spec 8278 1 8283
subst 8276 8042 8239 8247 8284
= 8234 25
refl 8220
law 8287
subst 8286 189 212 1162 8288
subst 8235 8274 8239 8285 8289
subst 8235 8239 7 8273 8290
subst 8235 7 1148 8238 8291
mp 8221 8233 8292
mp 8175 8219 8293
mp 80 1075 8294
intro 8295
gen 8296
mp 175 1075 8297
intro 8298
dne 8299
intro 8300
gen 8301
mp 178 8217 8302
intro 8303
spec 7408 1 1075
= 3417 189
subst 343 5 25 6077 2352
+ 51 42
= 1 811
= 811 1
+ 42 51
+ 510 51
= 8312 1
+ 1 1101
= 8274 8042
spec 34 1 1075
spec 33 51 8316
spec 8315 17 8317
+ 1 1113
+ 5 1117
= 8320 8
refl 8319
law 8322
subst 8321 1113 1101 1116 8323
= 5852 8279
spec 23 1 1075
spec 22 17 8326
spec 8325 51 8327
subst 8313 8319 8314 8324 8328
subst 8313 8314 8308 8318 8329
s 42
= 1 8312
+ 42 0
s 8333
+ 510 0
s 8335
= 8336 189
add0 42
law 8338
refl 8334
law 8340
subst 8337 8333 42 8339 8341
addS 42 0
law 8343
subst 8313 8334 8331 8342 8344
refl 8311
law 8346
subst 8332 8311 8331 8345 8347
= 811 189
refl 3484
law 8350
subst 8349 25 42 5408 8351
subst 8310 8331 8311 8348 8352
subst 8310 8311 8308 8330 8353
subst 8309 3484 8308 8354 8351
+ 8034 5
= 8356 1
+ 51 131
= 8358 212
refl 8249
law 8360
subst 8359 25 42 5408 8361
= 8035 8015
spec 8044 17 8045
spec 8363 1 8364
subst 8357 8249 8308 8362 8365
= 3417 13
refl 165
law 8368
subst 8367 164 1101 1136 8369
subst 3489 8248 8308 8366 8370
subst 3489 8308 3484 8355 8371
subst 8306 25 5 8307 8372
mp 166 8305 8373
intro 8374
mp 7410 1075 8375
intro 8376
gen 8377
mp 103 1075 8378
intro 8379
dne 8380
intro 8381
gen 8382
gen 8383
mp 172 8304 8384
intro 8385
spec 126 1 1075
+ 109 5
= 8388 18
= 2902 109
= 2901 108
imp 8390 8391
= 5988 8
= 767 5
imp 8393 8394
all 8395
spec 40 109 1075
spec 8396 17 8397
spec 8392 5 8398
+ 2901 17
= 8400 1
+ 1 510
+ 129 5
= 1 8403
= 8403 1
+ 425 5
= 8406 1
+ 5 1103
spec 8281 1 8282
spec 32 108 8409
+ 17 2901
= 8411 25
refl 8279
law 8413
subst 8412 109 1103 8018 8414
spec 3331 1 3336
subst 8407 8279 8408 8415 8416
subst 8407 8408 8402 8410 8417
= 8403 13
refl 155
law 8420
subst 8419 131 510 3265 8421
subst 8405 5852 8402 8418 8422
subst 8404 155 8402 8423 8421
+ 1103 5
+ 3352 17
= 8426 1
+ 1 131
+ 5 129
= 8429 8
refl 8428
law 8431
subst 8430 131 510 3265 8432
+ 3352 1
= 8434 2880
spec 22 108 8326
spec 8435 5 8436
subst 8427 8428 8402 8433 8437
= 8400 42
refl 8388
law 8440
subst 8439 109 1103 8018 8441
subst 8401 8425 8402 8438 8442
subst 8401 8402 155 8424 8443
subst 8401 155 18 1075 8444
mp 8389 8399 8445
mp 110 8387 8446
intro 8447
mp 128 1075 8448
intro 8449
gen 8450
mp 158 1075 8451
intro 8452
dne 8453
intro 8454
gen 8455
gen 8456
gen 8457
mp 163 8386 8458
intro 8459
* 228 108
+ 8461 1
= 8462 142
imp 8463 80
all 8464
imp 8465 80
* 700 123
+ 8467 1
= 8468 8461
imp 8469 80
all 8470
imp 8471 80
* 5 108
+ 8473 453
+ 8461 8474
= 8475 142
spec 8470 8474 1075
* 17 123
+ 8478 61
+ 8467 8479
= 8480 4495
subst 3389 2667 123 1075 3385
subst 1179 123 2667 8482 7535
* 1513 5
+ 8478 8484
+ 8467 8485
* 1513 1
= 8486 8487
= 1 2901
refl 109
law 8490
subst 8489 109 17 1075 8491
subst 308 17 109 8492 4917
= 8486 1
* 108 228
+ 8473 8495
+ 2864 8496
+ 61 8497
* 2667 109
* 1513 2901
= 1 8500
= 8500 1
* 3388 1103
* 3854 3352
= 8504 1
+ 61 8473
+ 2864 8495
+ 8506 8507
* 5 17
+ 8509 8478
* 123 700
+ 2870 8511
+ 8510 8512
= 8513 1
+ 8473 8507
+ 61 8515
+ 8478 8512
+ 8509 8517
+ 8509 1
= 8518 8519
+ 8478 2875
+ 8478 1
+ 2870 8522
= 8521 8523
+ 8495 8
+ 8495 1
+ 5 8526
= 8525 8527
all 8528
spec 34 8473 1075
spec 8529 2864 8530
spec 8524 8495 8531
refl 8516
law 8533
subst 8520 8515 8497 8532 8534
+ 8510 1
+ 8509 8522
= 8536 8537
* 17 108
+ 8539 5
+ 8540 1
+ 8539 8
= 8541 8542
all 8543
spec 23 61 1075
spec 8544 8473 8545
spec 8538 8507 8546
subst 8514 8516 8498 8535 8547
* 5 1103
* 228 1103
+ 8549 8550
* 17 3352
* 700 3352
+ 8552 8553
= 8554 1
+ 8506 8550
+ 8510 8553
= 8557 8536
= 8553 1
+ 429 8461
+ 701 8467
= 8561 1
+ 2864 8461
+ 2870 8467
= 8564 2875
spec 2913 108 2914
refl 8563
law 8567
subst 8565 8461 8495 8566 8568
+ 1 8467
= 8561 8570
refl 8560
law 8572
subst 8571 429 2864 2915 8573
subst 8562 8563 8507 8569 8574
* 700 8
+ 701 703
= 8576 8577
spec 6900 1 6901
spec 8578 108 8579
subst 8559 8560 8507 8575 8580
refl 8556
law 8582
subst 8558 8550 8507 8581 8583
+ 1 8553
= 8554 8585
= 8552 1
+ 56 8473
+ 66 8478
+ 1 8478
= 8589 8590
= 67 4491
spec 63 5 1075
spec 8592 1 8593
refl 8588
law 8595
subst 8591 56 61 8594 8596
* 108 8
+ 144 295
= 8598 8599
all 8600
spec 71 5 1075
spec 8601 1 8602
spec 69 108 8603
subst 8587 8588 8506 8597 8604
refl 8551
law 8606
subst 8586 8549 8506 8605 8607
subst 8555 8556 8508 8584 8608
* 3854 1
+ 67 703
= 8610 8611
* 131 1
+ 295 56
= 8613 8614
all 8615
spec 77 5 1075
spec 8616 228 8617
spec 8612 1103 8618
subst 8505 8551 8508 8609 8619
subst 8505 8508 8498 8548 8620
* 3388 109
* 3854 2901
= 8623 8610
refl 8622
law 8625
subst 8624 109 1103 8018 8626
* 1 2901
= 8500 8628
refl 8499
law 8630
subst 8629 2667 3388 3390 8631
subst 8502 8622 8503 8627 8632
subst 8502 8503 8498 8621 8633
subst 8501 8499 8498 8634 8631
+ 2864 8473
+ 61 8636
+ 8495 8637
+ 2870 8478
+ 8509 8639
+ 8511 8640
= 8641 1
+ 8495 8636
+ 61 8643
+ 8511 8639
+ 8509 8645
= 8646 8519
= 8645 1
+ 8495 8473
+ 2864 8649
+ 8511 8478
+ 2870 8651
= 8652 2875
+ 8511 1
+ 1 8511
= 8654 8655
spec 15 8495 1075
spec 8656 8473 8657
refl 8650
law 8659
subst 8653 8649 8496 8658 8660
+ 8511 2875
+ 2870 8654
= 8662 8663
* 228 886
+ 8665 8
+ 8665 1
+ 5 8667
= 8666 8668
all 8669
spec 34 8495 1075
spec 8670 2864 8671
spec 8664 8473 8672
subst 8648 8650 8497 8661 8673
refl 8644
law 8675
subst 8647 8643 8497 8674 8676
+ 8511 8519
+ 8509 8654
= 8678 8679
spec 8670 61 8671
spec 8680 8636 8681
subst 8642 8644 8498 8677 8682
* 2667 1
+ 8473 8684
+ 8495 8685
+ 8511 8485
= 8687 8654
= 8485 1
+ 61 2864
+ 8473 8690
+ 8509 2870
+ 8478 8692
= 8693 1
+ 8473 2864
+ 61 8695
+ 8478 2870
+ 8509 8697
= 8698 8519
= 8522 8590
spec 15 8473 1075
spec 8700 2864 8701
refl 8696
law 8703
subst 8699 8695 8636 8702 8704
+ 8478 8519
= 8706 8537
spec 8529 61 8530
spec 8707 2864 8708
subst 8694 8696 8637 8705 8709
= 8485 8522
= 8484 1
* 3388 1
* 3854 5
= 8714 1
+ 56 429
+ 66 701
= 8717 1
+ 61 429
+ 8509 701
= 8720 8519
refl 8719
law 8722
subst 8721 429 2864 2915 8723
= 8717 2919
refl 8716
law 8726
subst 8725 56 61 8594 8727
subst 8718 8719 8690 8724 8728
spec 8612 1 8618
subst 8715 8716 8690 8729 8730
= 8484 61
refl 8684
law 8733
subst 8732 2667 3388 3390 8734
subst 8712 8713 8690 8731 8735
refl 8685
law 8737
subst 8711 8684 8690 8736 8738
subst 8689 8691 8637 8710 8739
refl 8686
law 8741
subst 8688 8685 8637 8740 8742
+ 1 8485
= 8486 8744
+ 8461 8685
refl 8746
law 8747
subst 8745 8461 8495 8566 8748
subst 8494 8686 8638 8743 8749
subst 8494 8638 8498 8683 8750
subst 8494 8498 8499 8635 8751
subst 8488 109 17 8493 8752
subst 8481 2667 123 8483 8753
mp 8476 8477 8754
intro 8755
mp 8472 1075 8756
intro 8757
gen 8758
mp 112 1075 8759
intro 8760
dne 8761
mp 8466 1075 8762
intro 8763
gen 8764
mp 127 1075 8765
intro 8766
dne 8767
intro 8768
intro 8769
gen 8770
gen 8771
gen 8772
gen 8773
mp 154 8460 8774
intro 8775
+ 883 1
= 8777 129
imp 8778 80
all 8779
imp 8780 80
+ 897 1
= 8782 883
imp 8783 80
all 8784
imp 8785 80
+ 883 8
= 8787 129
spec 8784 8 1075
+ 897 18
= 8790 1103
= 8790 6000
= 8790 1
+ 5 845
+ 1 8794
+ 2667 109
+ 1513 2901
= 1 8797
= 8797 1
+ 3388 1103
+ 3854 3352
= 8801 1
+ 1 845
+ 5 8803
spec 32 845 8409
+ 228 1103
+ 5 8806
+ 700 3352
+ 17 8808
= 8809 25
= 8808 1
+ 1 883
+ 5 897
= 8813 8
refl 8812
law 8815
subst 8814 883 845 2677 8816
spec 2646 1 2647
spec 5365 108 8818
subst 8811 8812 8803 8817 8819
refl 8807
law 8821
subst 8810 8806 8803 8820 8822
+ 3854 1
+ 17 2631
= 8824 8825
spec 3334 228 3335
spec 8826 1103 8827
subst 8802 8807 8804 8823 8828
subst 8802 8804 8795 8805 8829
+ 3388 109
+ 3854 2901
= 8832 8824
refl 8831
law 8834
subst 8833 109 1103 8018 8835
+ 1 2901
= 8797 8837
refl 8796
law 8839
subst 8838 2667 3388 3390 8840
subst 8799 8831 8800 8836 8841
subst 8799 8800 8795 8830 8842
subst 8798 8796 8795 8843 8840
+ 845 13
+ 2395 2379
= 8846 1
+ 1 3388
+ 108 8848
+ 5 3854
+ 123 8850
= 8851 1
+ 108 3388
+ 1 8853
+ 123 3854
+ 5 8855
= 8856 8
spec 3355 228 3360
refl 8854
law 8859
subst 8857 8853 8794 8858 8860
spec 3358 1 3359
spec 2881 3388 8862
subst 8852 8854 8795 8861 8863
+ 228 13
+ 108 8865
+ 700 2379
+ 123 8867
= 8868 124
= 8867 1
+ 1 2667
+ 5 1513
= 8872 8
refl 8871
law 8874
subst 8873 2667 3388 3390 8875
spec 5365 5 8818
subst 8870 8871 8848 8876 8877
refl 8866
law 8879
subst 8869 8865 8848 8878 8880
spec 2666 13 2673
subst 8847 8866 8849 8881 8882
subst 8847 8849 8795 8864 8883
+ 845 8
+ 2395 18
= 8886 2665
refl 8885
law 8888
subst 8887 8 13 2384 8889
+ 1 18
= 8790 8891
refl 8787
law 8893
subst 8892 883 845 2677 8894
subst 8793 8885 8845 8890 8895
subst 8793 8845 8795 8884 8896
subst 8793 8795 8796 8844 8897
subst 8792 109 17 8493 8898
subst 8791 2667 123 8483 8899
mp 8788 8789 8900
intro 8901
mp 8786 1075 8902
intro 8903
gen 8904
mp 112 1075 8905
intro 8906
dne 8907
mp 8781 1075 8908
intro 8909
gen 8910
mp 127 1075 8911
intro 8912
dne 8913
intro 8914
intro 8915
gen 8916
gen 8917
gen 8918
gen 8919
mp 141 8776 8920
intro 8921
= 2879 17
spec 7068 8 1075
+ 228 18
= 8925 1
= 8925 13
refl 2901
law 8928
subst 768 2901 108 1075 8929
refl 108
law 8931
subst 1881 108 2901 8930 8932
+ 1 3352
+ 767 5
= 1 8935
= 8935 1
+ 3834 5
= 8938 1
+ 5 2891
spec 32 123 8409
+ 17 2667
= 8942 25
spec 2654 1 2655
refl 2880
law 8945
subst 8943 124 2891 8944 8946
+ 17 2652
= 5872 8948
spec 3334 123 3335
spec 8949 1 8950
subst 8939 2880 8940 8947 8951
subst 8939 8940 8934 8941 8952
= 8935 13
refl 2902
law 8955
subst 8954 2901 3352 3365 8956
subst 8937 8434 8934 8953 8957
subst 8936 2902 8934 8958 8956
+ 123 13
+ 228 2379
= 8961 1
+ 5 767
= 8963 8
refl 8837
law 8965
subst 8964 2901 3352 3365 8966
spec 5366 1 5367
spec 3357 5 8968
subst 8962 8837 8934 8967 8969
= 8925 2652
refl 2879
law 8972
subst 8971 8 13 2384 8973
subst 8926 8960 8934 8970 8974
subst 8926 8934 2902 8959 8975
subst 8927 2901 108 8933 8976
subst 8926 109 17 8493 8977
mp 8923 8924 8978
intro 8979
mp 7070 1075 8980
intro 8981
gen 8982
mp 112 1075 8983
intro 8984
dne 8985
mp 5914 1075 8986
intro 8987
gen 8988
mp 112 1075 8989
intro 8990
dne 8991
intro 8992
intro 8993
gen 8994
gen 8995
gen 8996
mp 122 8922 8997
intro 8998
= 1148 1
spec 102 0 1075
= 1120 1
subst 9002 5 1 1075 6199
mp 9000 9001 9003
intro 9004
intro 9005
gen 9006
gen 9007
mp 107 8999 9008
intro 9009
= 1140 189
spec 96 51 1075
subst 1145 212 189 1165 1142
mp 9011 9012 9013
intro 9014
gen 9015
mp 99 9010 9016
intro 9017
spec 91 1 1075
mp 3 9019 4591
intro 9020
gen 9021
mp 94 9018 9022
intro 9023
= 1146 1
spec 86 0 1075
mp 9025 9026 1152
intro 9027
gen 9028
mp 89 9024 9029
intro 9030
* 1 0
= 9032 0
spec 81 0 1075
mul0 1
law 9035
mp 9033 9034 9036
intro 9037
gen 9038
mp 84 9031 9039
intro 9040
* 483 5
= 9042 1
* 1 18
* 5 483
= 9045 1
+ 4491 61
+ 8473 8509
= 9048 1
+ 67 61
+ 144 8509
= 9051 4390
spec 63 1 1075
spec 62 5 9053
refl 9050
law 9055
subst 9052 61 56 9054 9056
+ 1 8509
= 9048 9058
spec 62 17 9053
refl 9047
law 9061
subst 9059 4491 67 9060 9062
subst 9049 9050 74 9057 9063
* 5 109
+ 8473 56
= 9065 9066
spec 71 1 1075
spec 70 17 9068
spec 9067 5 9069
subst 9046 9047 74 9064 9070
* 483 1
* 1 483
= 9072 9073
spec 63 18 1075
spec 9074 1 9075
subst 9043 9044 74 9071 9076
gen 9077
gen 9078
gen 9079
mp 78 9041 9080
intro 9081
* 17 8220
* 17 189
+ 66 9084
= 9083 9085
imp 69 9086
all 9087
* 5 1146
+ 56 2206
= 9089 9090
ind 69
* 17 1148
= 9093 1
= 66 1
+ 56 0
+ 66 0
= 9097 332
= 1 2210
refl 2206
law 9100
subst 9099 2206 0 2218 9101
refl 9096
law 9103
subst 9098 0 2206 9102 9104
= 1 9097
add0 56
law 9107
subst 9106 9096 56 9108 9104
subst 9095 9096 9090 9105 9109
= 9093 67
refl 9089
law 9112
subst 9111 1146 1 1152 9113
subst 9094 56 9090 9110 9114
mp 9091 9092 9115
* 108 8234
= 9117 1
* 17 9
s 18
* 108 9120
= 9121 1
+ 65 17
* 108 18
+ 9124 108
= 9125 1
+ 68 17
+ 585 144
+ 9128 108
= 9129 1
+ 67 17
+ 66 9131
+ 144 108
+ 585 9133
= 9134 586
* 108 6
= 1 9136
mulS 17 1
law 9138
refl 9084
law 9140
subst 9137 9084 9131 9139 9141
refl 9132
law 9143
subst 9135 9131 9084 9142 9144
+ 9128 1
+ 585 4390
= 9146 9147
+ 4642 1
+ 255 8
= 9149 9150
all 9151
spec 23 66 1075
spec 9152 67 9153
spec 9148 17 9154
subst 9130 9132 9085 9145 9155
= 9125 1103
refl 9123
law 9158
subst 9157 65 68 1075 9159
subst 9126 9127 9085 9156 9160
mulS 17 8
law 9162
subst 9122 9123 9085 9161 9163
= 9117 295
addS 5 1
law 9166
refl 9083
law 9168
subst 9165 8220 9 9167 9169
subst 9118 9119 9085 9164 9170
intro 9171
gen 9172
mp 9088 9116 9173
gen 9174
gen 9175
mp 72 9082 9176
intro 9177
* 5 189
* 189 5
= 9179 9180
imp 62 9181
all 9182
= 9032 48
ind 62
= 2206 1
= 1 648
refl 48
law 9188
subst 9187 48 0 4313 9189
subst 9186 0 48 9190 9036
mp 9184 9185 9191
* 17 6
= 9193 1
+ 56 5
+ 66 17
= 9196 1
+ 61 5
* 6 17
= 1 9199
spec 59 1 1075
spec 58 5 9201
refl 9180
law 9203
subst 9200 9180 9198 9202 9204
= 9196 42
refl 9195
law 9207
subst 9206 56 61 1075 9208
subst 9197 9198 9180 9205 9209
mulS 5 1
law 9211
subst 9194 9195 9180 9210 9212
intro 9213
gen 9214
mp 9183 9192 9215
gen 9216
mp 64 9178 9217
intro 9218
* 6 189
+ 9179 189
= 9220 9221
imp 58 9222
all 9223
+ 9032 0
= 5085 9225
ind 58
= 5089 1
= 1 2207
add0 9032
law 9230
refl 9225
law 9232
subst 9229 9225 9032 9231 9233
= 1 2206
refl 9032
law 9236
subst 9235 9032 0 9036 9237
subst 2249 9032 9225 9234 9238
subst 9228 0 9225 9239 5093
mp 9226 9227 9240
* 164 6
= 9242 1
+ 7427 164
= 9244 1
+ 57 6
+ 66 5
+ 9247 164
= 9248 1
+ 57 5
s 9250
+ 9247 17
s 9252
= 9253 1
+ 9195 1
s 9255
+ 9196 5
s 9257
= 9258 1
+ 9195 189
+ 9196 6
= 9261 8222
= 1 9193
refl 9179
law 9264
subst 9263 9179 9195 9212 9265
refl 9260
law 9267
subst 9262 9195 9179 9266 9268
= 1 9261
addS 9195 1
law 9271
subst 9270 9260 9256 9272 9268
subst 9259 9260 9221 9269 9273
= 9253 189
+ 9247 1
+ 332 5
= 9276 9277
+ 4582 1
+ 586 5
= 9279 9280
all 9281
spec 29 56 1075
spec 9282 1 9283
spec 9278 5 9284
refl 9251
law 9286
subst 9275 9250 9255 9285 9287
subst 9254 9256 9221 9274 9288
addS 57 5
law 9290
subst 9249 9251 9221 9289 9291
= 9244 8226
subst 9293 55 57 1075 5230
subst 9245 9246 9221 9292 9294
mulS 6 1
law 9296
subst 9243 5228 9221 9295 9297
intro 9298
gen 9299
mp 9224 9241 9300
gen 9301
mp 60 9219 9302
intro 9303
= 7036 1
+ 9032 1
+ 2206 5
= 9307 1
= 9307 13
refl 9306
law 9310
subst 9309 9032 0 9036 9311
subst 9308 2 1 4591 9312
mulS 1 0
law 9314
subst 9305 9306 1 9313 9315
gen 9316
mp 54 9304 9317
intro 9318
* 0 189
= 9320 0
imp 49 9321
all 9322
* 0 0
= 9324 0
ind 49
mul0 0
law 9327
mp 9325 9326 9328
* 0 6
= 9330 1
+ 48 0
+ 648 0
= 9333 1
add0 48
law 9335
subst 9334 48 0 1075 9336
mulS 0 1
law 9338
subst 9331 9332 0 9337 9339
intro 9340
gen 9341
mp 9323 9329 9342
mp 50 9319 9343
intro 9344
= 109 25
imp 9346 4209
= 124 8
imp 9348 4657
all 9349
spec 40 17 1075
spec 9350 5 9351
spec 9347 1 9352
= 510 1
spec 14 5 1141
subst 9354 13 8 9355 1075
subst 6084 42 8 9356 5408
mp 36 9353 9357
intro 9358
gen 9359
gen 9360
gen 9361
mp 47 9345 9362
intro 9363
+ 17 189
= 9365 8220
imp 9366 37
imp 38 9367
all 9368
= 1148 1146
imp 9370 100
ind 38
subst 9002 1146 1 1152 1075
subst 272 1148 1 9373 6202
intro 9374
mp 9371 9372 9375
= 3484 9
inj 25 8
law 9378
+ 108 6
= 9380 1
subst 9381 8220 9 9167 1075
= 1 9380
addS 17 1
law 9384
refl 9365
law 9386
subst 9383 9365 3484 9385 9387
subst 8310 9365 9 9382 9388
mp 9377 9379 9389
mp 36 1075 9390
intro 9391
intro 9392
gen 9393
mp 9369 9376 9394
gen 9395
gen 9396
mp 41 9364 9397
intro 9398
+ 108 18
= 9400 1
+ 483 5
= 9402 1
+ 2379 1
+ 17 109
= 500 9405
spec 3334 17 3335
spec 9406 1 9407
= 9402 13
refl 19
law 9410
subst 9409 18 2379 5833 9411
subst 9403 9404 31 9408 9412
= 1 9402
+ 483 1
+ 108 25
= 9415 9416
spec 2904 5 2905
spec 9417 1 9418
subst 9414 19 20 9419 9411
subst 9401 19 31 9413 9420
gen 9421
gen 9422
gen 9423
mp 35 9399 9424
intro 9425
+ 17 13
+ 131 17
= 1 9428
spec 2904 1 2905
spec 3333 5 9430
refl 26
law 9432
subst 9429 26 9427 9431 9433
= 9400 109
refl 20
law 9436
subst 9435 8 13 2384 9437
subst 9401 9427 26 9434 9438
subst 9403 20 26 9439 9419
gen 9440
gen 9441
gen 9442
mp 30 9426 9443
intro 9444
+ 18 189
+ 17 8220
= 9446 9447
imp 21 9448
all 9449
+ 8 0
+ 5 1146
= 9451 9452
ind 21
+ 18 0
= 9455 1
= 18 25
= 1 1148
refl 1146
law 9459
subst 9458 1146 1 1152 9460
subst 9457 1 1146 9461 2386
add0 8
law 9463
subst 9456 8 9452 9462 9464
mp 9453 9454 9465
+ 483 6
= 9467 1
s 19
s 9402
= 9470 1
s 20
s 9400
= 9473 1
+ 17 9
+ 108 9120
= 9476 109
= 1 8234
subst 9478 8220 9 9167 8288
refl 9475
law 9480
subst 9477 9 8220 9479 9481
= 1 9476
addS 17 8
law 9484
subst 9483 9475 9472 9485 9481
subst 9474 9475 9447 9482 9486
= 9470 189
refl 9469
law 9489
subst 9488 19 20 1075 9490
subst 9471 9472 9447 9487 9491
addS 18 1
law 9493
subst 9468 9469 9447 9492 9494
intro 9495
gen 9496
mp 9450 9466 9497
gen 9498
gen 9499
mp 24 9445 9500
intro 9501
+ 189 5
= 8220 9503
imp 14 9504
all 9505
= 1146 2
ind 14
= 1 6641
refl 2
law 9510
subst 9509 2 1 4591 9511
subst 9000 1 2 9512 1152
mp 9507 9508 9513
= 9120 1
s 13
+ 6 17
= 1 9517
spec 11 1 1075
spec 10 5 9519
refl 9503
law 9521
subst 9518 9503 9516 9520 9522
= 9120 189
refl 9
law 9525
subst 9524 8 13 1075 9526
subst 9515 9516 9503 9523 9527
subst 8235 9 9503 9528 9167
intro 9529
gen 9530
mp 9506 9514 9531
gen 9532
mp 16 9502 9533
intro 9534
+ 6 189
s 8220
= 9536 9537
imp 10 9538
all 9539
+ 189 0
= 9541 1147
ind 10
+ 6 0
= 9544 1
subst 8177 1 1146 9461 1164
add0 189
law 9547
subst 9545 189 1147 9546 9548
mp 9542 9543 9549
+ 164 6
= 9551 1
s 7
s 8236
= 9554 1
s 9
s 9120
= 9557 189
refl 9556
law 9559
subst 9558 9 8220 9479 9560
= 9554 189
refl 9553
law 9563
subst 9562 7 9 1075 9564
subst 9555 9556 9537 9561 9565
addS 6 1
law 9567
subst 9552 9553 9537 9566 9568
intro 9569
gen 9570
mp 9540 9550 9571
gen 9572
mp 12 9535 9573
intro 9574
+ 0 189
= 9576 189
imp 3 9577
all 9578
= 2213 0
ind 3
mp 9580 9581 2215
+ 0 6
= 9583 1
s 2
s 6641
= 9586 189
refl 9585
law 9588
subst 9587 2 1 1075 9589
addS 0 1
law 9591
subst 9584 9585 189 9590 9592
intro 9593
gen 9594
mp 9579 9582 9595
mp 4 9575 9596"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 12
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 12 result4
    (link Peanis.Theory.pa target part4.rest 10 result5 bodyOk))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = n1)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = (n0 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n4) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = (n0 + n3))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n5) = (n0 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n5)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → (((((n0 = 0) → (n5 = (n3 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n4)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 = 0) → (n4 = (n1 + n3))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n4) = (n1 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (n4 + n2))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n5) = (n4 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = (n1 + (n2 + n3)))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n6) = (n1 + (n2 + n3))) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n6))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n2 + n1) = n0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = (n0 * n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n2 + n3) = n0) → (((((n0 = 0) → (n4 = (n1 + n3))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n4) = (n1 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = 0))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 = (Nat.succ n0)) → (((Nat.succ n2) = n1) → (n2 = n0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n3) = n1))))) → ((((n2 = 0) → (n4 = (n0 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n4) = (n0 + n1)))))) → ((((n2 = 0) → (n5 = (n0 + n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n5) = (n0 + n3)))))) → (n4 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n2) = n0))))) → ((((n1 = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n2))))) → (n3 = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → ((((n0 = 0) → (n5 = (n3 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = (n3 + n1)))))) → (n5 = n4)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n4 = (n1 + n3))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = (n1 + n3)))))) → ((((n0 = 0) → (n5 = (n4 + n2))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n4 + n2)))))) → ((((n0 = 0) → (n6 = (n1 + (n2 + n3)))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n1 + (n2 + n3))))))) → (n5 = n6))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n2 + n1) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = (n0 * n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = (n0 * n1)))))) → (n2 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n2) = n1))))) → (((n2 + n3) = n0) → ((((n0 = 0) → (n4 = (n1 + n3))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n4) = (n1 + n3)))))) → (n4 = 0))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n1 = (Nat.succ n0)) → (((Nat.succ n2) = n1) → (n2 = n0)))))))))))))) :=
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
