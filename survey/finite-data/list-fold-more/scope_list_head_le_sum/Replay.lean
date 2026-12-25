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
* 83 33
s 84
= 3 85
imp 86 10
all 87
imp 88 10
* 2 85
+ 90 0
= 40 91
imp 92 10
all 93
imp 94 10
imp 95 10
imp 89 96
imp 97 10
+ 83 2
v n5
* 83 100
s 101
= 99 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 82
= 26 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
* 5 33
s 116
= 25 117
imp 118 10
all 119
imp 120 10
* 2 117
+ 122 14
= 40 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 121 128
imp 129 10
* 5 100
s 131
= 32 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 6
= 26 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
= 3 33
imp 146 10
all 147
imp 148 10
v n10
* 1 150
s 151
= 25 152
imp 153 10
all 154
imp 155 10
v n11
* 2 152
+ 158 14
= 157 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 156 164
imp 165 10
* 1 40
s 167
= 32 168
imp 169 10
all 170
imp 171 10
v n9
* 2 168
+ 174 6
= 173 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 172 180
imp 181 10
+ 0 6
s 183
+ 184 2
s 5
* 186 157
s 187
= 185 188
imp 189 10
all 190
imp 191 10
v n12
* 2 188
+ 194 183
= 193 195
imp 196 10
all 197
imp 198 10
imp 199 10
imp 192 200
imp 201 10
+ 14 6
s 203
+ 204 2
* 186 173
s 206
= 205 207
imp 208 10
all 209
imp 210 10
* 2 207
+ 212 203
= 150 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 211 218
imp 219 10
imp 220 10
imp 202 221
imp 222 10
imp 223 10
all 224
imp 225 10
imp 182 226
imp 166 227
imp 149 228
all 229
all 230
all 231
+ 0 2
= 233 14
imp 234 10
all 235
imp 236 10
imp 232 237
imp 145 238
imp 130 239
imp 115 240
imp 98 241
all 242
all 243
all 244
all 245
all 246
all 247
all 248
all 249
imp 250 10
imp 81 251
imp 252 10"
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
* 51 519
s 717
= 665 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 112
= 690 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 51 364
s 732
= 216 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 0
= 512 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
* 561 519
s 747
= 169 748
imp 749 89
all 750
imp 751 89
* 1 748
+ 753 17
= 690 754
imp 755 89
all 756
imp 757 89
imp 758 89
imp 752 759
imp 760 89
* 561 364
s 762
= 7 763
imp 764 89
all 765
imp 766 89
* 1 763
+ 768 5
= 512 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 767 774
imp 775 89
= 665 519
imp 777 89
all 778
imp 779 89
v n10
* 283 781
s 782
= 169 783
imp 784 89
all 785
imp 786 89
v n11
* 1 783
+ 789 17
= 788 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 787 795
imp 796 89
* 283 690
s 798
= 7 799
imp 800 89
all 801
imp 802 89
v n9
* 1 799
+ 805 5
= 804 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 803 811
imp 812 89
s 135
+ 814 1
s 561
* 816 788
s 817
= 815 818
imp 819 89
all 820
imp 821 89
v n12
* 1 818
+ 824 135
= 823 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 822 830
imp 831 89
s 18
+ 833 1
* 816 804
s 835
= 834 836
imp 837 89
all 838
imp 839 89
* 1 836
+ 841 18
= 781 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 840 847
imp 848 89
imp 849 89
imp 832 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 813 855
imp 797 856
imp 780 857
all 858
all 859
all 860
= 5 25
imp 861 862
imp 776 863
imp 761 864
imp 746 865
imp 731 866
all 867
all 868
all 869
all 870
all 871
all 872
all 873
all 874
imp 861 117
imp 776 876
imp 761 877
imp 746 878
imp 731 879
all 880
all 881
all 882
all 883
all 884
all 885
all 886
all 887
hyp
mp 716 889 889
mp 888 890 889
intro 891
intro 892
spec 115 1 889
= 1 17
* 51 690
s 896
= 562 897
imp 898 89
all 899
imp 900 89
* 1 897
+ 902 127
= 804 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 901 908
imp 909 89
* 51 512
s 911
= 216 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 0
= 519 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
* 563 690
s 926
= 665 927
imp 928 89
all 929
imp 930 89
* 1 927
+ 932 112
= 804 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 931 938
imp 939 89
* 563 512
s 941
= 7 942
imp 943 89
all 944
imp 945 89
* 1 942
+ 947 5
= 519 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 946 953
imp 954 89
= 665 690
imp 956 89
all 957
imp 958 89
* 283 788
s 960
= 169 961
imp 962 89
all 963
imp 964 89
* 1 961
+ 966 17
= 823 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 965 972
imp 973 89
* 283 804
s 975
= 7 976
imp 977 89
all 978
imp 979 89
* 1 976
+ 981 5
= 781 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 980 987
imp 988 89
* 816 823
s 990
= 815 991
imp 992 89
all 993
imp 994 89
v n13
* 1 991
+ 997 135
= 996 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 995 1003
imp 1004 89
* 816 781
s 1006
= 834 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 18
= 788 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
imp 1020 89
imp 1005 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 989 1026
imp 974 1027
imp 959 1028
all 1029
all 1030
all 1031
= 17 113
imp 1032 1033
imp 955 1034
imp 940 1035
imp 925 1036
imp 910 1037
+ 563 1
* 51 804
s 1040
= 1039 1041
imp 1042 89
all 1043
imp 1044 89
* 1 1041
+ 1046 364
= 781 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1045 1052
imp 1053 89
= 216 718
imp 1055 89
all 1056
imp 1057 89
+ 723 0
= 690 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
s 512
* 1067 804
s 1068
= 169 1069
imp 1070 89
all 1071
imp 1072 89
* 1 1069
+ 1074 17
= 781 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1073 1080
imp 1081 89
* 1067 519
s 1083
= 7 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 5
= 690 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
= 665 804
imp 1098 89
all 1099
imp 1100 89
* 283 823
s 1102
= 169 1103
imp 1104 89
all 1105
imp 1106 89
* 1 1103
+ 1108 17
= 996 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1107 1114
imp 1115 89
= 7 783
imp 1117 89
all 1118
imp 1119 89
+ 789 5
= 788 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1120 1126
imp 1127 89
* 816 996
s 1129
= 815 1130
imp 1131 89
all 1132
imp 1133 89
v n14
* 1 1130
+ 1136 135
= 1135 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1134 1142
imp 1143 89
= 834 818
imp 1145 89
all 1146
imp 1147 89
+ 824 18
= 823 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1148 1154
imp 1155 89
imp 1156 89
imp 1144 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1128 1162
imp 1116 1163
imp 1101 1164
all 1165
all 1166
all 1167
= 5 128
imp 1168 1169
imp 1097 1170
imp 1082 1171
imp 1066 1172
imp 1054 1173
all 1174
* 51 781
s 1176
= 665 1177
imp 1178 89
all 1179
imp 1180 89
* 1 1177
+ 1182 112
= 788 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1181 1188
imp 1189 89
= 216 897
imp 1191 89
all 1192
imp 1193 89
+ 902 0
= 804 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
s 519
* 1203 781
s 1204
= 169 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 17
= 788 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
* 1203 690
s 1219
= 7 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 5
= 804 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
= 665 781
imp 1234 89
all 1235
imp 1236 89
* 283 996
s 1238
= 169 1239
imp 1240 89
all 1241
imp 1242 89
* 1 1239
+ 1244 17
= 1135 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
= 7 961
imp 1253 89
all 1254
imp 1255 89
+ 966 5
= 823 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
* 816 1135
s 1265
= 815 1266
imp 1267 89
all 1268
imp 1269 89
v n15
* 1 1266
+ 1272 135
= 1271 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1270 1278
imp 1279 89
= 834 991
imp 1281 89
all 1282
imp 1283 89
+ 997 18
= 996 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 1292 89
imp 1280 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1264 1298
imp 1252 1299
imp 1237 1300
all 1301
all 1302
all 1303
imp 1304 862
imp 1233 1305
imp 1218 1306
imp 1202 1307
imp 1190 1308
all 1309
all 1310
* 51 788
s 1312
= 665 1313
imp 1314 89
all 1315
imp 1316 89
* 1 1313
+ 1318 112
= 823 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1317 1324
imp 1325 89
= 216 1041
imp 1327 89
all 1328
imp 1329 89
+ 1046 0
= 781 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
imp 1330 1336
imp 1337 89
* 561 788
s 1339
= 169 1340
imp 1341 89
all 1342
imp 1343 89
* 1 1340
+ 1345 17
= 823 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
* 561 804
s 1354
= 7 1355
imp 1356 89
all 1357
imp 1358 89
* 1 1355
+ 1360 5
= 781 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 1359 1366
imp 1367 89
* 283 1135
s 1369
= 169 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 17
= 1271 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
= 7 1103
imp 1384 89
all 1385
imp 1386 89
+ 1108 5
= 996 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1387 1393
imp 1394 89
* 816 1271
s 1396
= 815 1397
imp 1398 89
all 1399
imp 1400 89
v n16
* 1 1397
+ 1403 135
= 1402 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
imp 1401 1409
imp 1410 89
= 834 1130
imp 1412 89
all 1413
imp 1414 89
+ 1136 18
= 1135 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1415 1421
imp 1422 89
imp 1423 89
imp 1411 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1395 1429
imp 1383 1430
imp 780 1431
all 1432
all 1433
all 1434
imp 1435 862
imp 1368 1436
imp 1353 1437
imp 1338 1438
imp 1326 1439
all 1440
all 1441
all 1442
* 51 823
s 1444
= 665 1445
imp 1446 89
all 1447
imp 1448 89
* 1 1445
+ 1450 112
= 996 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1449 1456
imp 1457 89
= 788 739
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 737 1463
imp 1464 89
* 561 823
s 1466
= 169 1467
imp 1468 89
all 1469
imp 1470 89
* 1 1467
+ 1472 17
= 996 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1471 1478
imp 1479 89
= 788 769
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 767 1485
imp 1486 89
* 283 1271
s 1488
= 169 1489
imp 1490 89
all 1491
imp 1492 89
* 1 1489
+ 1494 17
= 1402 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1493 1500
imp 1501 89
= 1135 806
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 803 1507
imp 1508 89
* 816 1402
s 1510
= 815 1511
imp 1512 89
all 1513
imp 1514 89
v n17
* 1 1511
+ 1517 135
= 1516 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1515 1523
imp 1524 89
= 1271 842
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 840 1530
imp 1531 89
imp 1532 89
imp 1525 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1509 1538
imp 1502 1539
imp 780 1540
all 1541
all 1542
all 1543
imp 1544 862
imp 1487 1545
imp 1480 1546
imp 1465 1547
imp 1458 1548
all 1549
all 1550
all 1551
all 1552
* 51 996
s 1554
= 665 1555
imp 1556 89
all 1557
imp 1558 89
* 1 1555
+ 1560 112
= 1135 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1559 1566
imp 1567 89
* 561 996
s 1569
= 169 1570
imp 1571 89
all 1572
imp 1573 89
* 1 1570
+ 1575 17
= 1135 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1574 1581
imp 1582 89
* 283 1402
s 1584
= 169 1585
imp 1586 89
all 1587
imp 1588 89
* 1 1585
+ 1590 17
= 1516 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1589 1596
imp 1597 89
* 816 1516
s 1599
= 815 1600
imp 1601 89
all 1602
imp 1603 89
v n18
* 1 1600
+ 1606 135
= 1605 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1604 1612
imp 1613 89
imp 1614 850
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 813 1619
imp 1598 1620
imp 780 1621
all 1622
all 1623
all 1624
imp 1625 862
imp 776 1626
imp 1583 1627
imp 746 1628
imp 1568 1629
all 1630
all 1631
all 1632
all 1633
all 1634
= 1271 724
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 722 1640
imp 1641 89
= 1271 754
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 752 1647
imp 1648 89
= 1605 790
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 787 1654
imp 1655 89
v n19
= 1657 825
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 822 1662
imp 1663 89
imp 1664 850
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 813 1669
imp 1656 1670
imp 780 1671
all 1672
all 1673
all 1674
imp 1675 862
imp 776 1676
imp 1649 1677
imp 746 1678
imp 1642 1679
all 1680
all 1681
all 1682
all 1683
all 1684
all 1685
spec 874 519 889
spec 1686 512 1687
spec 1635 364 1688
spec 1553 127 1689
spec 1443 112 1690
spec 1311 17 1691
spec 1175 5 1692
spec 1038 1 1693
mp 731 1694 889
mp 746 1695 889
mp 761 1696 889
mp 776 1697 889
mp 861 1698 889
refl 5
law 1700
subst 895 5 25 1699 1701
mp 105 894 1702
intro 1703
intro 1704
intro 1705
intro 1706
intro 1707
intro 1708
gen 1709
gen 1710
gen 1711
gen 1712
gen 1713
gen 1714
gen 1715
gen 1716
mp 888 893 1717
intro 1718
= 8 364
imp 1720 89
all 1721
imp 1722 89
+ 364 1
= 5 1724
imp 813 1725
imp 797 1726
all 1727
all 1728
imp 1723 1729
all 1730
imp 955 1033
imp 940 1732
imp 1097 1169
imp 1082 1734
all 1735
= 128 127
imp 1737 89
all 1738
imp 1739 89
spec 1730 112 889
spec 92 112 889
mp 1740 1741 1742
spec 1736 5 1743
spec 1733 1 1744
mp 761 1745 889
mp 776 1746 889
intro 1747
= 7 364
imp 1749 89
all 1750
imp 1751 89
s 283
* 1753 781
s 1754
= 169 1755
imp 1756 89
all 1757
imp 1758 89
* 1 1755
+ 1760 17
= 788 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1759 1766
imp 1767 89
* 1753 690
s 1769
= 7 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 5
= 804 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 1725
imp 1768 1784
all 1785
all 1786
imp 1752 1787
imp 1730 1788
all 1789
= 2 127
imp 1791 89
all 1792
imp 1793 89
= 169 1041
imp 1795 89
all 1796
imp 1797 89
+ 1046 17
= 781 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1798 1804
imp 1805 89
= 7 718
imp 1807 89
all 1808
imp 1809 89
+ 723 5
= 690 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 1169
imp 1806 1819
all 1820
all 1821
imp 1794 1822
ind 1730
= 17 1
= 364 1
+ 127 0
+ 364 0
= 1828 1724
= 1 5
= 169 897
imp 1831 89
all 1832
imp 1833 89
+ 902 17
= 804 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1834 1840
imp 1841 89
= 7 897
imp 1843 89
all 1844
imp 1845 89
+ 902 5
= 804 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1846 1852
imp 1853 89
imp 1854 104
imp 1842 1855
= 7 1041
imp 1857 89
all 1858
imp 1859 89
+ 1046 5
= 781 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1860 1866
imp 1867 89
imp 1868 104
imp 1806 1869
all 1870
imp 1128 104
imp 797 1872
all 1873
all 1874
= 823 462
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 460 1880
imp 1881 89
= 823 617
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 616 1887
imp 1888 89
imp 1889 104
imp 1882 1890
all 1891
all 1892
all 1893
spec 630 519 889
spec 1894 512 1895
spec 1875 0 1896
spec 1871 1 1897
spec 1856 0 1898
mp 1818 1899 889
mp 1066 1900 889
refl 1
law 1902
subst 1830 1 0 1901 1903
refl 1827
law 1905
subst 1829 0 1 1904 1906
= 1 1828
add0 127
law 1909
subst 1908 1827 127 1910 1906
subst 1826 1827 128 1907 1911
= 7 1177
imp 1913 89
all 1914
imp 1915 89
+ 1182 5
= 788 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1916 1922
imp 1923 89
imp 1924 1825
imp 1190 1925
= 169 1313
imp 1927 89
all 1928
imp 1929 89
+ 1318 17
= 823 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
= 7 1313
imp 1939 89
all 1940
imp 1941 89
+ 1318 5
= 823 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1942 1948
imp 1949 89
imp 1950 104
imp 1938 1951
all 1952
imp 1395 104
imp 1116 1954
all 1955
all 1956
= 1135 462
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 460 1962
imp 1963 89
= 1135 617
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 616 1969
imp 1970 89
imp 1971 104
imp 1964 1972
all 1973
all 1974
all 1975
spec 630 804 889
spec 1976 690 1977
spec 1957 0 1978
spec 1953 5 1979
spec 1926 127 1980
mp 1806 1981 889
mp 1054 1982 889
subst 1825 127 128 1912 1983
intro 1984
intro 1985
gen 1986
gen 1987
intro 1988
mp 1823 1824 1989
= 7 1340
imp 1991 89
all 1992
imp 1993 89
+ 1345 5
= 823 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1994 2000
imp 2001 89
imp 2002 89
all 2003
* 168 823
s 2005
= 7 2006
imp 2007 89
all 2008
imp 2009 89
* 1 2006
+ 2011 5
= 996 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2010 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
= 1135 318
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 307 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
all 2032
spec 335 781 889
spec 2033 804 2034
spec 2022 17 2035
+ 512 5
= 17 2037
* 563 781
s 2039
= 7 2040
imp 2041 89
all 2042
imp 2043 89
* 1 2040
+ 2045 5
= 788 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2044 2051
imp 2052 89
imp 2053 89
all 2054
* 168 788
s 2056
= 7 2057
imp 2058 89
all 2059
imp 2060 89
* 1 2057
+ 2062 5
= 823 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 2061 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
= 996 318
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 307 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
all 2083
spec 335 804 889
spec 2084 690 2085
spec 2073 112 2086
+ 519 17
= 112 2088
s 1067
* 2090 996
s 2091
= 815 2092
imp 2093 89
all 2094
imp 2095 89
* 1 2092
+ 2097 135
= 1135 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2096 2103
imp 2104 89
* 2090 788
s 2106
= 834 2107
imp 2108 89
all 2109
imp 2110 89
* 1 2107
+ 2112 18
= 823 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2111 2118
imp 2119 89
imp 2120 89
imp 2105 2121
imp 2122 89
imp 2123 89
all 2124
* 563 823
s 2126
= 169 2127
imp 2128 89
all 2129
imp 2130 89
* 1 2127
+ 2132 17
= 996 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2131 2138
imp 2139 89
= 1039 804
imp 2141 89
all 2142
imp 2143 89
+ 1067 1
= 2145 781
imp 2146 89
all 2147
imp 2148 89
* 1067 996
s 2150
= 665 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 112
= 1135 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
* 1067 788
s 2165
= 7 2166
imp 2167 89
all 2168
imp 2169 89
* 1 2166
+ 2171 5
= 823 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
+ 127 5
s 2180
+ 2181 1
s 1203
* 2183 1135
s 2184
= 2182 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 2180
= 1271 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
* 2183 823
s 2199
= 834 2200
imp 2201 89
all 2202
imp 2203 89
* 1 2200
+ 2205 18
= 996 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2204 2211
imp 2212 89
imp 2213 89
imp 2198 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2179 2219
imp 2164 2220
imp 2149 2221
+ 1203 1
= 2223 788
imp 2224 89
all 2225
imp 2226 89
* 1203 1135
s 2228
= 169 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 17
= 1271 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
* 1203 823
s 2243
= 7 2244
imp 2245 89
all 2246
imp 2247 89
* 1 2244
+ 2249 5
= 996 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
s 690
s 2258
* 2259 1271
s 2260
= 815 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 135
= 1402 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
* 2259 996
s 2275
= 834 2276
imp 2277 89
all 2278
imp 2279 89
* 1 2276
+ 2281 18
= 1135 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2280 2287
imp 2288 89
imp 2289 89
imp 2274 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2257 2295
imp 2242 2296
imp 2227 2297
all 2298
= 665 823
imp 2300 89
all 2301
imp 2302 89
= 7 1239
imp 2304 89
all 2305
imp 2306 89
+ 1244 5
= 1135 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2307 2313
imp 2314 89
= 834 1266
imp 2316 89
all 2317
imp 2318 89
+ 1272 18
= 1271 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2319 2325
imp 2326 89
imp 2327 89
imp 1525 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2315 2333
imp 1502 2334
imp 2303 2335
all 2336
all 2337
spec 2338 127 889
spec 2299 5 2339
spec 2222 1 2340
mp 2144 2341 889
mp 2140 2342 889
mp 2053 2343 889
+ 690 112
= 127 2345
= 135 1
+ 690 5
+ 2348 1
+ 804 17
+ 2350 5
= 2351 1
+ 690 8
+ 804 1
+ 804 127
= 2354 2355
= 1 18
= 562 2107
imp 2358 89
all 2359
imp 2360 89
+ 2112 127
= 823 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 2361 2367
imp 2368 89
+ 112 17
s 2370
+ 2371 1
= 2372 2200
imp 2373 89
all 2374
imp 2375 89
+ 2205 2370
= 996 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2376 2382
imp 2383 89
= 7 2200
imp 2385 89
all 2386
imp 2387 89
+ 2205 5
= 996 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2388 2394
imp 2395 89
= 18 1
imp 2396 2397
imp 2384 2398
= 169 2276
imp 2400 89
all 2401
imp 2402 89
+ 2281 17
= 1135 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
= 7 2276
imp 2412 89
all 2413
imp 2414 89
+ 2281 5
= 1135 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
imp 2423 104
imp 2411 2424
all 2425
= 7 1370
imp 2427 89
all 2428
imp 2429 89
+ 1375 5
= 1271 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 2438 104
imp 1383 2439
all 2440
all 2441
= 1402 462
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 460 2447
imp 2448 89
= 1402 617
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 616 2454
imp 2455 89
imp 2456 104
imp 2449 2457
all 2458
all 2459
all 2460
spec 630 788 889
spec 2461 781 2462
spec 2442 563 2463
spec 2426 8 2464
spec 2399 112 2465
mp 2120 2466 889
mp 2369 2467 889
refl 8
law 2469
subst 2357 8 112 2468 2470
refl 2345
law 2472
subst 2356 112 8 2471 2473
+ 5 690
+ 1 2475
+ 804 18
= 1 2477
= 2477 1
+ 690 13
+ 5 17
+ 804 2481
= 2482 1
+ 1 2348
+ 5 2350
= 2485 8
+ 1 804
= 2354 2487
spec 15 690 889
spec 2488 5 2489
refl 2484
law 2491
subst 2486 2348 2475 2490 2492
+ 804 8
+ 5 2354
= 2494 2495
+ 781 8
+ 781 1
+ 5 2498
= 2497 2499
all 2500
spec 34 690 889
spec 2501 1 2502
spec 2496 5 2503
subst 2483 2484 2476 2493 2504
= 2477 2354
= 25 42
spec 15 5 889
spec 2507 1 2508
refl 2353
law 2510
subst 2506 8 13 2509 2511
subst 2479 2480 2476 2505 2512
subst 2478 2353 2476 2513 2511
+ 2475 1
+ 17 804
+ 2516 5
= 2517 1
+ 1 690
+ 5 2519
+ 112 8
+ 5 113
= 2521 2522
all 2523
spec 34 5 889
spec 2524 1 2525
spec 32 690 2526
+ 690 1
+ 5 2528
+ 804 5
+ 17 2530
= 2531 25
spec 2488 1 2489
refl 2529
law 2534
subst 2532 2528 2519 2533 2535
+ 2516 1
+ 17 2354
= 2537 2538
= 159 2521
all 2540
spec 23 5 889
spec 2541 690 2542
spec 2539 1 2543
subst 2518 2529 2520 2536 2544
subst 2518 2520 2476 2527 2545
= 2351 13
refl 2349
law 2548
subst 2547 2348 2475 2490 2549
subst 2352 2515 2476 2546 2550
subst 2352 2476 2353 2514 2551
subst 2352 2353 2345 2474 2552
= 13 2351
= 1 112
= 169 2166
imp 2556 89
all 2557
imp 2558 89
+ 2171 17
= 823 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2559 2565
imp 2566 89
= 562 2229
imp 2568 89
all 2569
imp 2570 89
+ 2234 127
= 1271 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
= 112 2354
imp 2257 2580
imp 2579 2581
* 2258 1271
s 2583
= 169 2584
imp 2585 89
all 2586
imp 2587 89
* 1 2584
+ 2589 17
= 1402 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2588 2595
imp 2596 89
* 2258 996
s 2598
= 7 2599
imp 2600 89
all 2601
imp 2602 89
* 1 2599
+ 2604 5
= 1135 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2603 2610
imp 2611 89
= 5 2498
imp 2612 2613
imp 2597 2614
all 2615
+ 512 1
= 2617 781
imp 2618 89
all 2619
imp 2620 89
= 2617 1067
imp 2622 89
all 2623
imp 2624 89
+ 519 1
= 2626 1203
imp 2627 89
all 2628
imp 2629 89
= 2223 5
imp 2631 89
all 2632
imp 2633 89
= 2626 5
imp 2635 89
all 2636
imp 2637 89
imp 2634 2638
imp 2630 2639
= 2528 17
imp 2641 89
all 2642
imp 2643 89
= 2528 5
imp 2645 89
all 2646
imp 2647 89
imp 108 2648
imp 2644 2649
all 2650
spec 125 364 889
spec 2651 563 2652
spec 2640 804 2653
spec 102 364 889
mp 2625 2654 2655
mp 2149 2656 889
mp 2621 889 2657
spec 2616 17 2658
spec 2582 5 2659
mp 2164 2660 889
mp 2567 2661 889
refl 17
law 2663
subst 2555 17 2348 2662 2664
subst 2554 2348 17 2665 2549
subst 2347 2349 2345 2553 2666
= 1039 2092
imp 2668 89
all 2669
imp 2670 89
+ 2097 364
= 1135 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
= 2145 2185
imp 2680 89
all 2681
imp 2682 89
+ 2190 512
= 1271 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
= 7 2185
imp 2692 89
all 2693
imp 2694 89
+ 2190 5
= 1271 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
imp 2703 1826
imp 2691 2704
= 169 2261
imp 2706 89
all 2707
imp 2708 89
+ 2266 17
= 1402 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2709 2715
imp 2716 89
= 7 2261
imp 2718 89
all 2719
imp 2720 89
+ 2266 5
= 1402 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 2729 104
imp 2717 2730
all 2731
= 7 1585
imp 2733 89
all 2734
imp 2735 89
+ 1590 5
= 1516 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2736 2742
imp 2743 89
imp 2744 104
imp 1598 2745
all 2746
all 2747
= 1605 462
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 460 2753
imp 2754 89
= 1605 617
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 616 2760
imp 2761 89
imp 2762 104
imp 2755 2763
all 2764
all 2765
all 2766
spec 630 996 889
spec 2767 823 2768
spec 2748 563 2769
spec 2732 127 2770
spec 2705 25 2771
mp 2679 2772 889
mp 2105 2773 889
subst 1826 25 2345 2667 2774
intro 2775
mp 2120 889 889
intro 2777
intro 2778
mp 2122 889 2779
intro 2780
dne 2781
mp 2120 2776 2782
intro 2783
mp 2105 889 889
intro 2785
intro 2786
mp 2122 889 2787
intro 2788
dne 2789
mp 2105 2784 2790
intro 2791
mp 2123 2792 889
mp 2346 889 2793
intro 2794
gen 2795
mp 2125 2344 2796
intro 2797
dne 2798
mp 2089 889 2799
intro 2800
gen 2801
mp 2055 2087 2802
intro 2803
dne 2804
mp 2038 889 2805
intro 2806
gen 2807
mp 2004 2036 2808
intro 2809
dne 2810
intro 2811
intro 2812
gen 2813
gen 2814
intro 2815
intro 2816
gen 2817
mp 1790 1990 2818
mp 1731 1748 2819
intro 2820
intro 2821
intro 2822
intro 2823
intro 2824
gen 2825
gen 2826
gen 2827
gen 2828
gen 2829
gen 2830
gen 2831
gen 2832
mp 875 1719 2833
intro 2834
imp 363 268
imp 229 2836
all 2837
+ 364 17
+ 2839 1
= 2840 5
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2838 2845
imp 2846 89
imp 2847 89
imp 229 2848
imp 2849 89
imp 2850 89
all 2851
+ 512 112
+ 2853 1
= 2854 5
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 271 2859
imp 2860 89
imp 2861 89
imp 229 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
spec 281 113 889
spec 2867 5 2868
* 563 5
s 2870
= 562 2871
imp 2872 89
all 2873
imp 2874 89
* 1 2871
+ 2876 127
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2875 2882
imp 2883 89
= 169 519
imp 2885 89
all 2886
imp 2887 89
* 168 690
s 2889
= 7 2890
imp 2891 89
all 2892
imp 2893 89
* 1 2890
+ 2895 5
= 804 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2894 2901
imp 2902 89
imp 2903 325
imp 2888 2904
all 2905
all 2906
imp 2907 89
imp 2884 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 699 650
imp 683 2917
all 2918
all 2919
imp 2920 89
all 2921
= 1724 5
imp 2923 89
all 2924
imp 2925 89
imp 1723 268
imp 229 2927
all 2928
= 2617 5
imp 2930 89
all 2931
imp 2932 89
imp 2903 650
imp 2888 2934
all 2935
all 2936
imp 2937 89
all 2938
imp 2939 89
imp 2933 2940
imp 2929 2941
imp 229 2942
* 168 804
s 2944
= 7 2945
imp 2946 89
all 2947
imp 2948 89
* 1 2945
+ 2950 5
= 781 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2949 2956
imp 2957 89
imp 2958 650
imp 511 2959
all 2960
all 2961
imp 2962 89
all 2963
imp 2964 89
imp 2638 2965
imp 271 2966
imp 229 2967
all 2968
= 788 521
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 518 2974
imp 2975 89
imp 2976 650
imp 511 2977
all 2978
all 2979
imp 2980 89
all 2981
imp 2982 89
imp 2648 2983
imp 271 2984
imp 229 2985
all 2986
all 2987
spec 663 127 889
spec 2988 112 2989
spec 2969 17 2990
spec 2943 1 2991
mp 229 2992 889
mp 2838 2993 889
= 1724 2839
imp 2995 89
all 2996
imp 2997 89
= 2617 2853
imp 2999 89
all 3000
imp 3001 89
imp 2858 2933
imp 3002 3003
= 2626 17
imp 3005 89
all 3006
imp 3007 89
imp 108 2638
imp 3008 3009
all 3010
spec 125 127 889
spec 3011 2180 3012
spec 3004 1 3013
= 2180 2180
spec 2996 5 889
refl 2180
law 3017
mp 3015 3016 3018
intro 3019
mp 2998 3014 3020
mp 2844 3021 889
mp 2926 2994 3022
* 1067 5
s 3024
= 1039 3025
imp 3026 89
all 3027
imp 3028 89
* 1 3025
+ 3030 364
= 17 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3029 3036
imp 3037 89
= 169 690
imp 3039 89
all 3040
imp 3041 89
imp 2958 325
imp 3042 3043
all 3044
all 3045
imp 3046 89
imp 3038 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
* 563 112
s 3056
= 562 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 127
= 5 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
= 7 381
imp 3071 89
all 3072
imp 3073 89
* 1 381
+ 3075 5
= 127 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3074 3081
imp 3082 89
= 112 3076
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3074 3088
imp 3089 89
imp 3083 3090
imp 2888 3091
all 3092
all 3093
imp 3094 89
imp 3070 3095
imp 3096 89
imp 3097 89
all 3098
imp 1723 416
imp 229 3100
all 3101
= 8 512
imp 3103 89
all 3104
imp 3105 89
imp 3106 497
imp 229 3107
all 3108
* 1067 127
s 3110
= 169 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 17
= 5 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
= 364 521
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 518 3129
imp 3130 89
imp 3131 535
imp 3042 3132
all 3133
all 3134
imp 3135 89
imp 3124 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 264 3141
imp 3109 3142
imp 493 3143
imp 264 368
imp 229 3145
all 3146
= 169 384
imp 3148 89
all 3149
imp 3150 89
* 1 384
+ 3152 17
= 5 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
= 512 692
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 689 3165
imp 3166 89
= 112 692
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 689 3172
imp 3173 89
imp 3167 3174
imp 511 3175
all 3176
all 3177
imp 3178 89
imp 3160 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 363 3184
imp 3147 3185
imp 359 3186
all 3187
spec 551 1 889
spec 550 5 3189
spec 3188 112 3190
spec 3144 17 3191
mp 225 3192 889
mp 3102 3193 889
= 2854 17
imp 3195 89
all 3196
imp 3197 89
= 113 2853
imp 3199 89
all 3200
imp 3201 89
+ 519 127
= 128 3203
imp 3204 89
all 3205
imp 3206 89
+ 3203 1
= 3208 5
imp 3209 89
all 3210
imp 3211 89
imp 3212 635
imp 3207 3213
= 1724 17
imp 3215 89
all 3216
imp 3217 89
imp 108 2926
imp 3218 3219
all 3220
spec 125 17 889
spec 3221 2839 3222
spec 3214 5 3223
+ 17 364
= 3225 2839
spec 3200 364 889
+ 1 112
= 113 3228
spec 15 17 889
spec 3229 364 3230
mp 3226 3227 3231
intro 3232
mp 3202 3224 3233
mp 3198 3234 889
mp 117 3194 3235
* 1203 5
s 3237
= 2145 3238
imp 3239 89
all 3240
imp 3241 89
* 1 3238
+ 3243 512
= 17 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
= 169 804
imp 3252 89
all 3253
imp 3254 89
* 168 781
s 3256
= 7 3257
imp 3258 89
all 3259
imp 3260 89
* 1 3257
+ 3262 5
= 788 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3261 3268
imp 3269 89
imp 3270 325
imp 3255 3271
all 3272
all 3273
imp 3274 89
imp 3251 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
spec 3281 1 889
imp 2903 3090
imp 2888 3285
all 3286
all 3287
imp 3288 89
imp 3070 3289
imp 3290 89
spec 3050 17 889
mp 3070 889 889
* 283 512
s 3294
= 7 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 5
= 364 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
= 127 3301
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3299 3313
imp 3314 89
imp 3308 3315
imp 959 3316
= 364 692
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 689 3322
imp 3323 89
imp 3167 3324
imp 3255 3325
all 3326
spec 3327 5 889
spec 3317 1 3328
mp 2888 3329 889
imp 989 3308
imp 959 3331
imp 3270 3167
imp 3255 3333
all 3334
spec 3335 5 889
spec 3332 1 3336
mp 2888 3337 889
mp 2903 3338 889
mp 3083 3330 3339
intro 3340
intro 3341
gen 3342
gen 3343
mp 3288 3293 3344
intro 3345
mp 3291 3292 3346
intro 3347
mp 3052 3284 3348
intro 3349
intro 3350
mp 3094 889 889
intro 3352
intro 3353
mp 3096 889 3354
intro 3355
dne 3356
mp 3094 3351 3357
intro 3358
intro 3293
intro 3360
mp 3096 889 3361
intro 3362
dne 3363
mp 3070 3359 3364
intro 3365
mp 3097 3366 889
mp 3283 889 3367
intro 3368
gen 3369
mp 3099 3236 3370
intro 3371
dne 3372
mp 3055 889 3373
intro 3374
gen 3375
mp 2922 3023 3376
intro 3377
dne 3378
intro 3379
mp 2844 889 889
intro 3381
intro 3382
mp 2846 889 3383
intro 3384
dne 3385
mp 2844 3380 3386
intro 3387
mp 2838 889 889
intro 3389
intro 3390
mp 2846 889 3391
intro 3392
dne 3393
mp 2838 3388 3394
intro 3395
mp 2847 889 889
intro 3397
intro 3398
mp 2849 889 3399
intro 3400
dne 3401
mp 2847 3396 3402
intro 3403
mp 229 889 889
intro 3405
intro 3406
mp 2849 889 3407
intro 3408
dne 3409
mp 229 3404 3410
intro 3411
mp 2850 3412 889
mp 2916 889 3413
intro 3414
gen 3415
mp 2852 2869 3416
intro 3417
dne 3418
gen 3419
gen 3420
gen 3421
gen 3422
mp 716 2835 3423
intro 3424
= 169 127
imp 3426 89
all 3427
imp 3428 89
imp 699 3090
imp 3429 3430
all 3431
all 3432
imp 3433 89
all 3434
imp 3435 89
imp 264 3436
all 3437
= 25 17
imp 3439 89
all 3440
imp 3441 89
spec 3437 5 889
spec 92 5 889
mp 3442 3443 3444
intro 3445
= 169 561
imp 3447 89
all 3448
imp 3449 89
imp 3450 3430
all 3451
all 3452
imp 3453 89
all 3454
imp 3455 89
imp 423 3456
imp 3437 3457
all 3458
= 2 17
imp 3460 89
all 3461
imp 3462 89
= 169 0
imp 3464 89
all 3465
imp 3466 89
imp 3467 651
all 3468
all 3469
imp 3470 89
all 3471
imp 3472 89
imp 3463 3473
ind 3437
= 512 3076
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 3074 3480
imp 3481 89
= 0 318
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 307 3487
imp 3488 89
imp 3482 3489
imp 3467 3490
all 3491
all 3492
spec 3471 0 889
= 169 17
imp 3495 89
all 3496
imp 3497 89
spec 181 5 889
= 665 0
imp 3500 89
all 3501
imp 3502 89
= 665 5
imp 3504 89
all 3505
imp 3506 89
imp 97 3507
imp 3503 3508
= 562 17
imp 3510 89
all 3511
imp 3512 89
= 562 5
imp 3514 89
all 3515
imp 3516 89
imp 108 3517
imp 3513 3518
all 3519
spec 125 6 889
spec 3520 0 3521
spec 3509 5 3522
mp 3467 3523 889
spec 97 5 889
mp 3463 3524 3525
mp 3498 3499 3526
intro 3527
dne 3528
intro 3529
intro 3530
gen 3531
gen 3532
mp 3493 3494 3533
intro 3534
intro 3535
mp 3474 3475 3536
mp 264 889 889
= 169 563
imp 3539 89
all 3540
imp 3541 89
imp 2903 535
imp 3542 3543
all 3544
all 3545
imp 3546 89
all 3547
imp 3548 89
= 519 3301
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3299 3554
imp 3555 89
imp 3556 89
all 3557
imp 699 89
all 3559
imp 3560 89
= 804 318
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 307 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
all 3571
spec 335 364 889
spec 3572 127 3573
spec 3561 5 3574
= 169 1067
imp 3576 89
all 3577
imp 3578 89
imp 2958 3174
imp 3579 3580
all 3581
all 3582
imp 3583 89
all 3584
imp 3585 89
= 169 763
imp 3587 89
all 3588
imp 3589 89
+ 768 17
= 5 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3590 3596
imp 3597 89
imp 3324 3174
imp 683 3599
all 3600
all 3601
imp 3602 89
imp 3598 3603
imp 3604 89
imp 3605 89
all 3606
= 216 364
imp 3608 89
all 3609
imp 3610 89
= 59 512
imp 3612 89
all 3613
imp 3614 89
imp 1723 3615
imp 229 3616
all 3617
= 169 942
imp 3619 89
all 3620
imp 3621 89
+ 947 17
= 5 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3622 3628
imp 3629 89
= 512 2896
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 2894 3635
imp 3636 89
= 112 2896
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 2894 3642
imp 3643 89
imp 3637 3644
imp 2888 3645
all 3646
all 3647
imp 3648 89
imp 3630 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 1723 3654
imp 3618 3655
imp 3611 3656
= 216 512
imp 3658 89
all 3659
imp 3660 89
= 59 519
imp 3662 89
all 3663
imp 3664 89
imp 264 3665
imp 229 3666
all 3667
* 283 519
s 3669
= 169 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 17
= 5 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
= 519 2951
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 2949 3688
imp 3689 89
= 112 2951
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 2949 3695
imp 3696 89
imp 3690 3697
imp 511 3698
all 3699
all 3700
imp 3701 89
imp 3683 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3106 3707
imp 3668 3708
imp 3661 3709
all 3710
= 690 521
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 518 3716
imp 3717 89
imp 3718 535
imp 511 3719
all 3720
all 3721
imp 3722 89
imp 507 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 264 3728
imp 500 3729
imp 493 3730
all 3731
all 3732
spec 551 5 889
spec 3733 112 3734
spec 3711 17 3735
spec 3657 1 3736
mp 359 3737 889
= 8 519
imp 3739 89
all 3740
imp 3741 89
imp 3742 3615
imp 229 3743
spec 3744 1 889
mp 229 3745 889
= 128 512
imp 3747 89
all 3748
imp 3749 89
= 25 364
imp 3751 89
all 3752
imp 3753 89
imp 2926 108
imp 3754 3755
spec 125 1 889
spec 124 112 3757
spec 3756 364 3758
mp 363 3759 889
mp 3750 3760 889
mp 3106 3746 3761
intro 3762
intro 3763
gen 3764
mp 371 3738 3765
= 2626 127
imp 3767 89
all 3768
imp 3769 89
= 25 690
imp 3771 89
all 3772
imp 3773 89
imp 2648 108
imp 3774 3775
spec 124 512 3757
spec 3776 112 3777
= 7 748
imp 3779 89
all 3780
imp 3781 89
+ 753 5
= 690 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3782 3788
imp 3789 89
= 8 690
imp 3791 89
all 3792
imp 3793 89
imp 3790 3794
= 8 804
imp 3796 89
all 3797
imp 3798 89
imp 2903 3799
all 3800
= 781 318
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 307 3806
imp 3807 89
= 8 781
imp 3809 89
all 3810
imp 3811 89
imp 3808 3812
all 3813
all 3814
spec 556 512 889
spec 3815 364 3816
spec 3801 17 3817
spec 3795 1 3818
mp 3556 3819 889
mp 3742 3778 3820
mp 3770 3821 889
mp 363 3766 3822
= 169 1203
imp 3824 89
all 3825
imp 3826 89
imp 3270 3644
imp 3827 3828
all 3829
all 3830
imp 3831 89
all 3832
imp 3833 89
spec 3832 1 889
= 5 364
imp 3836 89
= 512 806
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 803 3842
imp 3843 89
= 127 806
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 803 3849
imp 3850 89
imp 3844 3851
imp 780 3852
= 364 2951
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 2949 3858
imp 3859 89
imp 3690 3860
imp 3042 3861
all 3862
spec 3863 5 889
spec 3853 1 3864
mp 683 3865 889
imp 1128 3844
imp 780 3867
imp 2070 3690
imp 3042 3869
all 3870
spec 3871 5 889
spec 3868 1 3872
mp 683 3873 889
mp 2958 3874 889
mp 3324 3866 3875
intro 3876
= 25 512
imp 3878 89
all 3879
imp 3880 89
imp 1825 89
imp 3882 3507
imp 121 3883
spec 210 5 889
spec 3884 364 3885
= 665 6
imp 3887 89
all 3888
imp 3889 89
imp 3890 121
spec 252 5 889
spec 3891 364 3892
mp 3579 3893 889
mp 3881 3886 3894
mp 3837 3895 889
mp 683 3877 3896
mp 3174 889 3897
intro 3898
* 6 690
s 3900
= 169 3901
imp 3902 89
all 3903
imp 3904 89
* 1 3901
+ 3906 17
= 127 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3905 3912
imp 3913 89
subst 895 5 364 889 1701
= 7 1069
imp 3916 89
all 3917
imp 3918 89
+ 1074 5
= 781 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3919 3925
imp 3926 89
= 127 1226
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 1224 3932
imp 3933 89
= 562 1069
imp 3935 89
all 3936
imp 3937 89
+ 1074 127
= 781 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3938 3944
imp 3945 89
= 1039 1205
imp 3947 89
all 3948
imp 3949 89
+ 1210 364
= 788 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
= 7 1205
imp 3959 89
all 3960
imp 3961 89
+ 1210 5
= 788 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
= 127 1
imp 3970 3971
imp 3958 3972
* 2258 788
s 3974
= 169 3975
imp 3976 89
all 3977
imp 3978 89
* 1 3975
+ 3980 17
= 823 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3979 3986
imp 3987 89
= 7 3975
imp 3989 89
all 3990
imp 3991 89
+ 3980 5
= 823 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3992 3998
imp 3999 89
imp 4000 104
imp 3988 4001
all 4002
spec 1957 364 1978
spec 4003 112 4004
spec 3973 1 4005
mp 3946 4006 889
mp 3927 4007 889
subst 3934 112 1 4008 889
intro 4009
* 6 781
s 4011
= 169 4012
imp 4013 89
all 4014
imp 4015 89
* 1 4012
+ 4017 17
= 788 4018
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 4016 4023
imp 4024 89
= 1 512
refl 364
law 4027
subst 4026 364 5 3915 4028
subst 4025 5 364 4029 889
mp 3927 4010 4030
subst 3914 364 5 3915 4031
mp 3174 889 4032
intro 4033
mp 3837 3899 4034
intro 4035
dne 4036
intro 4037
intro 4038
gen 4039
gen 4040
mp 3583 3835 4041
intro 4042
intro 4043
mp 3602 889 889
intro 4045
intro 4046
mp 3604 889 4047
intro 4048
dne 4049
mp 3602 4044 4050
intro 4051
mp 3598 889 889
intro 4053
intro 4054
mp 3604 889 4055
intro 4056
dne 4057
mp 3598 4052 4058
intro 4059
mp 3605 4060 889
mp 3834 889 4061
intro 4062
gen 4063
mp 3607 3823 4064
intro 4065
dne 4066
mp 3586 889 4067
intro 4068
gen 4069
mp 3558 3575 4070
intro 4071
dne 4072
mp 3549 889 4073
intro 4074
gen 4075
mp 3435 3538 4076
intro 4077
dne 4078
intro 4079
= 25 168
imp 4081 89
all 4082
imp 4083 89
imp 186 108
imp 4084 4085
spec 124 193 3757
spec 4086 17 4087
spec 102 1 889
mp 102 4088 4089
mp 423 4090 889
mp 264 4080 4091
intro 4092
intro 4093
gen 4094
mp 3459 3537 4095
mp 3438 3446 4096
intro 4097
intro 4098
intro 4099
gen 4100
gen 4101
gen 4102
gen 4103
mp 664 3425 4104
intro 4105
+ 470 5
= 4107 364
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 616 4112
imp 4113 89
+ 470 17
= 4115 364
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 460 4120
imp 4121 89
= 665 763
imp 4123 89
all 4124
imp 4125 89
* 763 1
+ 4127 112
= 4128 512
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4126 4133
imp 4134 89
+ 4127 5
= 4136 512
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 767 4141
imp 4142 89
imp 4143 1825
imp 4135 4144
* 942 1
+ 4146 17
= 4147 519
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 3622 4152
imp 4153 89
+ 4146 5
= 4155 519
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 946 4160
imp 4161 89
imp 4162 104
imp 4154 4163
all 4164
= 587 690
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 586 4170
imp 4171 89
= 289 690
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 287 4177
imp 4178 89
imp 4179 104
imp 4172 4180
all 4181
all 4182
spec 606 127 889
spec 4183 302 4184
spec 4165 5 4185
spec 4145 1 4186
imp 776 4143
* 514 1
+ 4189 5
= 4190 519
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 518 4195
imp 4196 89
imp 528 4197
all 4198
= 690 318
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 307 4204
imp 4205 89
= 309 690
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 307 4211
imp 4212 89
imp 4206 4213
all 4214
all 4215
spec 611 127 889
spec 4216 112 4217
spec 4199 17 4218
spec 4188 5 4219
mp 469 4220 889
mp 4122 4187 4221
spec 4188 1 4219
mp 624 4223 889
mp 4114 4222 4224
intro 4225
intro 4226
gen 4227
gen 4228
gen 4229
gen 4230
gen 4231
mp 631 4106 4232
intro 4233
mp 307 889 889
intro 4235
intro 4236
mp 324 889 4237
intro 4238
dne 4239
mp 307 889 4240
mp 322 889 889
intro 4242
intro 4243
mp 324 889 4244
intro 4245
dne 4246
spec 4117 1 889
* 428 5
+ 4249 17
= 4250 1
= 1 364
refl 127
law 4253
subst 4252 127 318 889 4254
= 4250 42
= 470 461
spec 66 303 889
spec 4257 1 4258
refl 309
law 4260
subst 4256 308 317 4259 4261
subst 4251 318 127 4255 4262
mp 310 4248 4263
intro 4264
mp 4119 889 4265
intro 4266
gen 4267
mp 321 4247 4268
intro 4269
dne 4270
mp 313 4241 4271
intro 4272
intro 4273
gen 4274
gen 4275
gen 4276
gen 4277
mp 612 4234 4278
intro 4279
imp 573 89
all 4281
= 112 17
+ 568 17
= 569 4284
+ 1 127
= 4286 3228
= 127 112
imp 4287 4288
+ 1 364
= 4290 13
= 364 5
imp 4291 4292
all 4293
spec 46 112 889
spec 4294 17 4295
spec 4289 568 4296
* 563 17
+ 4298 127
= 4299 1
= 512 1
* 563 1
+ 4302 112
+ 4298 112
= 4303 4304
imp 264 1825
imp 121 4306
spec 214 5 889
spec 4307 1 4308
= 665 563
imp 4310 89
all 4311
imp 4312 89
= 562 1067
imp 4314 89
all 4315
imp 4316 89
+ 2870 112
= 4318 512
+ 4302 127
= 4320 512
imp 4321 204
imp 4319 4322
imp 4317 4323
= 1039 1203
imp 4325 89
all 4326
imp 4327 89
+ 3024 127
= 4329 519
* 1067 1
+ 4331 364
= 4332 519
imp 4333 204
imp 4330 4334
imp 4328 4335
all 4336
= 2145 2258
imp 4338 89
all 4339
imp 4340 89
+ 3237 364
= 4342 690
* 1203 1
+ 4344 17
= 4345 690
imp 4346 204
imp 4343 4347
imp 4341 4348
all 4349
all 4350
s 804
= 562 4352
imp 4353 89
all 4354
imp 4355 89
* 2258 5
+ 4357 112
= 4358 804
* 2258 1
+ 4360 17
= 4361 804
imp 4362 204
imp 4359 4363
imp 4356 4364
all 4365
all 4366
all 4367
= 569 781
= 572 781
imp 4370 204
imp 4369 4371
imp 567 4372
all 4373
all 4374
all 4375
all 4376
spec 581 364 889
spec 4377 127 4378
spec 4368 17 4379
spec 4351 112 4380
spec 4337 1 4381
spec 4324 5 4382
mp 4313 4383 889
mp 573 4384 889
mp 570 4385 889
mp 108 4309 4386
= 1039 1067
imp 4388 89
all 4389
imp 4390 89
= 4299 512
= 4303 512
imp 4393 264
imp 4392 4394
imp 4391 4395
= 2145 1203
imp 4397 89
all 4398
imp 4399 89
+ 3024 364
= 4401 519
+ 4331 127
= 4403 519
imp 4404 204
imp 4402 4405
imp 4400 4406
all 4407
= 2223 2258
imp 4409 89
all 4410
imp 4411 89
+ 3237 512
= 4413 690
imp 4414 4347
imp 4412 4415
all 4416
all 4417
spec 4368 112 4379
spec 4418 17 4419
spec 4408 5 4420
spec 4396 1 4421
mp 567 4422 889
mp 570 4423 889
mp 573 4424 889
mp 204 4387 4425
subst 895 5 1 4426 1701
subst 1830 1 5 4427 1903
refl 4284
law 4429
subst 4305 5 1 4428 4430
= 1 4318
refl 572
law 4433
subst 4432 572 364 889 4434
subst 4301 572 4284 4431 4435
subst 4300 364 4284 4436 889
mp 4285 4297 4437
mp 4283 889 4438
intro 4439
gen 4440
mp 4282 889 4441
intro 4442
dne 4443
mp 37 889 4444
intro 4445
gen 4446
mp 590 889 4447
intro 4448
dne 4449
intro 4450
mp 598 889 889
intro 4452
intro 4453
mp 600 889 4454
intro 4455
dne 4456
mp 598 4451 4457
intro 4458
mp 287 889 889
intro 4460
intro 4461
mp 600 889 4462
intro 4463
dne 4464
mp 287 4459 4465
intro 4466
mp 601 4467 889
intro 4468
mp 591 889 889
intro 4470
intro 4471
mp 593 889 4472
intro 4473
dne 4474
mp 591 4469 4475
intro 4476
mp 586 889 889
intro 4478
intro 4479
mp 593 889 4480
intro 4481
dne 4482
mp 586 4477 4483
intro 4484
mp 594 4485 889
intro 4486
intro 4487
gen 4488
gen 4489
gen 4490
gen 4491
mp 607 4280 4492
intro 4493
s 4299
+ 4495 1
= 4496 4299
imp 4497 89
all 4498
imp 4499 89
spec 181 569 889
+ 4318 1
= 4502 4299
imp 4503 89
all 4504
imp 4505 89
= 4496 4318
imp 4507 89
all 4508
imp 4509 89
* 1067 112
+ 4511 364
s 4512
+ 4513 1
* 1067 17
+ 4515 127
= 4514 4516
imp 4517 89
all 4518
imp 4519 89
+ 4516 1
= 4521 5
imp 4522 89
all 4523
imp 4524 89
= 4514 5
imp 4526 89
all 4527
imp 4528 89
imp 4525 4529
imp 4520 4530
* 1203 127
+ 4532 512
s 4533
+ 4534 1
= 4535 17
imp 4536 89
all 4537
imp 4538 89
= 4535 5
imp 4540 89
all 4541
imp 4542 89
imp 108 4543
imp 4539 4544
all 4545
s 569
spec 125 4547 889
spec 4546 572 4548
spec 4531 569 4549
+ 4298 563
+ 4551 1
= 4552 4318
imp 4553 89
all 4554
imp 4555 89
= 4496 4551
imp 4557 89
all 4558
imp 4559 89
+ 4511 1067
= 4514 4561
imp 4562 89
all 4563
imp 4564 89
+ 4561 1
= 4566 5
imp 4567 89
all 4568
imp 4569 89
imp 4570 4529
imp 4565 4571
+ 568 561
spec 4546 4573 4548
spec 4572 572 4574
+ 4298 561
+ 4576 1
= 4577 4551
imp 4578 89
all 4579
imp 4580 89
= 4496 4576
imp 4582 89
all 4583
imp 4584 89
+ 4511 563
= 4514 4586
imp 4587 89
all 4588
imp 4589 89
+ 4586 1
= 4591 5
imp 4592 89
all 4593
imp 4594 89
imp 4595 4529
imp 4590 4596
+ 568 283
spec 4546 4598 4548
spec 4597 4573 4599
= 4547 4598
= 4495 1
imp 4602 4529
spec 110 4547 889
spec 4603 4598 4604
= 1 4576
addS 568 112
law 4607
refl 4598
law 4609
subst 4606 4598 4547 4608 4610
mp 4601 4605 4611
mp 4585 4600 4612
+ 4298 1
= 4614 4298
imp 4615 89
all 4616
imp 4617 89
+ 4511 1
= 4619 4511
imp 4620 89
all 4621
imp 4622 89
= 1039 5
imp 4624 89
all 4625
imp 4626 89
+ 4511 5
= 4591 4628
imp 4629 89
all 4630
imp 4631 89
imp 4627 4632
imp 4623 4633
+ 4532 1
= 4635 4532
imp 4636 89
all 4637
imp 4638 89
+ 4532 17
+ 4640 1
+ 4532 5
= 4641 4642
imp 4643 89
all 4644
imp 4645 89
imp 108 4646
imp 4639 4647
all 4648
* 2258 364
+ 4650 1
= 4651 112
imp 4652 89
all 4653
imp 4654 89
+ 4650 17
+ 4656 1
= 4657 135
imp 4658 89
all 4659
imp 4660 89
imp 108 4661
imp 4655 4662
all 4663
all 4664
spec 144 568 889
spec 4665 568 4666
spec 4649 283 4667
spec 4634 561 4668
spec 92 568 889
mp 4618 4669 4670
mp 567 4671 889
mp 4581 4613 4672
mp 4560 4575 4673
+ 2870 1
= 4675 4318
imp 4676 89
all 4677
imp 4678 89
= 4552 2870
imp 4680 89
all 4681
imp 4682 89
= 4566 4515
imp 4684 89
all 4685
imp 4686 89
+ 4515 1
= 4688 5
imp 4689 89
all 4690
imp 4691 89
imp 4692 4570
imp 4687 4693
+ 4532 1203
+ 4695 1
= 4696 17
imp 4697 89
all 4698
imp 4699 89
= 4696 5
imp 4701 89
all 4702
imp 4703 89
imp 108 4704
imp 4700 4705
all 4706
spec 125 4573 889
spec 4707 571 4708
spec 4694 572 4709
* 563 168
+ 4711 1
= 4712 2870
imp 4713 89
all 4714
imp 4715 89
= 4552 4711
imp 4717 89
all 4718
imp 4719 89
* 1067 283
= 4566 4721
imp 4722 89
all 4723
imp 4724 89
+ 4721 1
= 4726 5
imp 4727 89
all 4728
imp 4729 89
imp 4730 4570
imp 4725 4731
* 561 6
spec 4707 4733 4708
spec 4732 571 4734
= 4573 4733
= 4551 1
imp 4737 4570
spec 110 4573 889
spec 4738 4733 4739
= 1 4711
mulS 561 5
law 4742
refl 4733
law 4744
subst 4741 4733 4573 4743 4745
mp 4736 4740 4746
mp 4720 4735 4747
= 1039 563
imp 4749 89
all 4750
imp 4751 89
= 2145 1067
imp 4753 89
all 4754
imp 4755 89
= 4726 3024
imp 4757 89
all 4758
imp 4759 89
imp 3507 4760
imp 4756 4761
= 2223 1203
imp 4763 89
all 4764
imp 4765 89
* 1203 17
+ 4767 1
= 4768 3237
imp 4769 89
all 4770
imp 4771 89
imp 108 4772
imp 4766 4773
all 4774
+ 2258 1
= 4776 112
imp 4777 89
all 4778
imp 4779 89
* 2258 17
+ 4781 1
= 4782 148
imp 4783 89
all 4784
imp 4785 89
imp 108 4786
imp 4780 4787
all 4788
all 4789
spec 157 561 889
spec 4790 561 4791
spec 4775 6 4792
spec 4762 1 4793
spec 92 561 889
mp 4752 4794 4795
mp 186 4796 889
mp 4716 4748 4797
mp 4683 4710 4798
= 572 572
spec 4677 17 889
mp 4800 4801 4434
intro 4802
mp 4679 4799 4803
mp 4556 4674 4804
mp 4510 4550 4805
= 572 569
= 4318 1
imp 4808 4525
spec 110 572 889
spec 4809 569 4810
= 1 4299
refl 569
law 4813
subst 4812 569 364 889 4814
subst 4808 364 569 4815 889
mp 4807 4811 4816
mp 4506 4806 4817
mp 4500 4501 4818
intro 4819
imp 204 89
spec 559 1 889
spec 558 5 4822
mp 4821 4823 889
mp 186 4820 4824
intro 4825
dne 4826
intro 4827
intro 4828
intro 4829
gen 4830
gen 4831
gen 4832
gen 4833
gen 4834
gen 4835
mp 582 4494 4836
intro 4837
imp 1830 89
spec 210 1 889
spec 209 5 4840
imp 272 264
spec 206 5 889
spec 4842 1 4843
mp 200 4844 889
mp 204 4841 4845
imp 1825 121
spec 110 5 889
spec 4847 1 4848
subst 1830 1 5 889 1903
mp 104 4849 4850
mp 108 889 4851
intro 4852
mp 4839 4846 4853
intro 4854
gen 4855
gen 4856
mp 560 4838 4857
intro 4858
+ 5 317
= 4860 127
spec 3752 317 889
* 5 428
+ 17 4863
= 4864 1
spec 2507 317 2508
subst 4865 318 127 4255 4866
mp 4861 4862 4867
intro 4868
mp 3754 889 4869
intro 4870
gen 4871
mp 321 4247 4872
intro 4873
dne 4874
intro 4875
gen 4876
gen 4877
gen 4878
gen 4879
mp 557 4859 4880
intro 4881
= 7 127
imp 4883 89
all 4884
imp 4885 89
* 6 364
s 4887
* 4888 1
* 763 17
s 4890
= 4889 4891
imp 4892 89
all 4893
imp 4894 89
imp 4886 4895
all 4896
imp 4897 89
all 4898
imp 204 368
imp 229 4900
all 4901
* 6 512
s 4903
* 4904 1
* 3295 17
s 4906
= 4905 4907
imp 4908 89
all 4909
imp 4910 89
imp 423 4911
all 4912
imp 4913 89
all 4914
imp 4915 89
imp 4902 4916
imp 359 4917
spec 442 17 889
spec 4918 5 4919
mp 493 4920 889
mp 500 4921 889
+ 768 112
= 5 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4126 4928
imp 4929 89
imp 699 3174
imp 683 4931
all 4932
all 4933
imp 4934 89
imp 4930 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
s 4249
* 427 364
+ 4942 17
* 4941 4943
+ 364 4944
= 4945 462
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 460 4950
imp 4951 89
* 942 112
s 4953
* 941 519
+ 4955 127
* 4954 4956
+ 519 4957
= 4958 521
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 518 4963
imp 4964 89
imp 528 4965
imp 511 4966
all 4967
all 4968
imp 4969 89
imp 4952 4970
imp 4971 89
s 308
* 302 127
+ 4974 5
* 4973 4975
+ 127 4976
spec 4938 4977 889
= 25 427
imp 4979 89
all 4980
imp 4981 89
imp 121 3890
spec 175 5 889
spec 4983 302 4984
= 128 427
imp 4986 89
all 4987
imp 4988 89
= 25 127
imp 4990 89
all 4991
imp 4992 89
= 113 364
imp 4994 89
all 4995
imp 4996 89
imp 2926 121
imp 4997 4998
= 128 17
imp 5000 89
all 5001
imp 5002 89
imp 108 635
imp 5003 5004
all 5005
spec 125 5 889
spec 5006 112 5007
spec 4999 302 5008
mp 4993 5009 889
* 51 127
+ 5011 1
= 5012 427
imp 5013 89
all 5014
imp 5015 89
= 128 5011
imp 5017 89
all 5018
imp 5019 89
= 1724 732
imp 5021 89
all 5022
imp 5023 89
+ 732 1
= 5025 5
imp 5026 89
all 5027
imp 5028 89
imp 5029 2926
imp 5024 5030
= 2617 17
imp 5032 89
all 5033
imp 5034 89
imp 108 2933
imp 5035 5036
all 5037
* 51 112
spec 125 112 889
spec 5038 5039 5040
spec 5031 302 5041
= 112 5039
imp 3971 2926
spec 110 112 889
spec 5044 5039 5045
= 1 5011
spec 56 112 889
refl 5039
law 5049
subst 5047 5039 112 5048 5050
mp 5043 5046 5051
mp 5020 5042 5052
= 216 283
imp 5054 89
all 5055
imp 5056 89
= 216 561
imp 5058 89
all 5059
imp 5060 89
= 5025 568
imp 5062 89
all 5063
imp 5064 89
imp 2926 5065
imp 5061 5066
= 216 563
imp 5068 89
all 5069
imp 5070 89
* 51 17
+ 5072 1
= 5073 2870
imp 5074 89
all 5075
imp 5076 89
imp 108 5077
imp 5071 5078
all 5079
= 5073 148
imp 5081 89
all 5082
imp 5083 89
imp 108 5084
imp 493 5085
all 5086
all 5087
spec 157 51 889
spec 5088 168 5089
spec 5080 112 5090
spec 5067 112 5091
spec 220 17 889
mp 5057 5092 5093
mp 1740 5094 1742
mp 5016 5053 5095
mp 4989 5010 5096
mp 4982 4985 5097
mp 460 889 5098
* 1 4975
+ 5100 127
* 5101 303
+ 5102 5
= 4977 5103
spec 4947 5101 889
s 470
* 5106 4943
+ 364 5107
* 1 4943
+ 5109 364
* 5110 428
+ 5111 17
= 5108 5112
s 4127
* 762 512
+ 5115 5
* 5114 5116
+ 512 5117
* 1 5116
+ 5119 512
* 5120 763
+ 5121 5
= 5118 5122
all 5123
s 4146
* 941 17
+ 5126 5
* 5125 5127
+ 17 5128
* 1 5127
+ 5130 17
* 5131 942
+ 5132 5
= 5129 5133
all 5134
all 5135
spec 455 302 889
spec 5136 127 5137
spec 5124 5 5138
spec 5113 1 5139
mp 5104 5105 5140
intro 5141
mp 4949 5099 5142
intro 5143
mp 4952 889 5144
= 4189 4957
imp 5146 89
all 5147
imp 5148 89
= 690 3676
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 3674 5154
imp 5155 89
* 3670 1
= 5157 5
imp 5158 89
all 5159
imp 5160 89
= 2348 3676
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 3674 5166
imp 5167 89
imp 5161 5168
imp 5156 5169
+ 5115 112
* 4891 5171
* 561 690
s 5173
= 169 5174
imp 5175 89
all 5176
imp 5177 89
* 1 5174
+ 5179 17
= 804 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5178 5185
imp 5186 89
* 5174 1
= 5188 5
imp 5189 89
all 5190
imp 5191 89
= 2530 5180
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5178 5197
imp 5198 89
imp 5192 5199
imp 5187 5200
all 5201
= 169 976
imp 5203 89
all 5204
imp 5205 89
+ 981 17
= 781 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5206 5212
imp 5213 89
* 976 1
= 5215 5
imp 5216 89
all 5217
imp 5218 89
+ 781 5
= 5220 5207
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5206 5225
imp 5226 89
imp 5219 5227
imp 5214 5228
all 5229
all 5230
= 788 462
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 460 5236
imp 5237 89
+ 788 5
= 5239 462
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 460 5244
imp 5245 89
imp 474 5246
imp 5238 5247
all 5248
all 5249
all 5250
spec 488 512 889
spec 5251 364 5252
spec 5231 5 5253
spec 5202 1 5254
spec 5170 5172 5255
mp 528 5256 889
= 4189 4954
imp 5258 89
all 5259
imp 5260 89
* 1084 127
s 5262
= 5157 5263
imp 5264 89
all 5265
imp 5266 89
* 5263 5
= 5157 5268
imp 5269 89
all 5270
imp 5271 89
imp 5267 5272
= 5188 17
imp 5274 89
all 5275
imp 5276 89
= 5188 69
imp 5278 89
all 5279
imp 5280 89
imp 5277 5281
all 5282
spec 249 4888 889
spec 5283 4891 5284
spec 5273 5171 5285
= 7 512
imp 5287 89
all 5288
imp 5289 89
* 6 519
s 5291
* 5292 1
= 5293 5263
imp 5294 89
all 5295
imp 5296 89
imp 5290 5297
spec 5298 5 889
mp 511 5299 889
mp 5261 5286 5300
mp 5149 5257 5301
intro 5302
intro 5303
gen 5304
gen 5305
mp 4969 5145 5306
intro 5307
mp 4972 4978 5308
intro 5309
mp 4940 889 5310
intro 5311
gen 5312
mp 4899 4922 5313
intro 5314
dne 5315
intro 5316
intro 5317
intro 5318
gen 5319
gen 5320
gen 5321
gen 5322
mp 552 4882 5323
intro 5324
mp 460 889 889
intro 5326
intro 5327
mp 468 889 5328
intro 5329
dne 5330
mp 460 889 5331
mp 466 889 889
intro 5333
intro 5334
mp 468 889 5335
intro 5336
dne 5337
+ 512 17
= 5339 4923
imp 5340 89
all 5341
imp 5342 89
= 4127 17
imp 5344 89
all 5345
+ 519 112
+ 947 127
= 5347 5348
imp 5349 89
all 5350
imp 5351 89
* 8 763
+ 5353 112
= 5339 5354
spec 5350 8 889
* 18 942
+ 5357 127
= 3228 5358
* 5 763
+ 5360 112
= 1 519
refl 512
law 5363
subst 5362 512 5361 889 5364
* 17 942
+ 5366 127
+ 5367 1
= 5368 5358
* 942 5
= 1 5370
refl 4127
law 5372
subst 5371 4127 17 889 5373
subst 2555 17 4127 5374 2664
+ 5367 5370
= 5376 1
* 127 364
* 1 5378
* 1 364
* 5 5378
* 5 364
+ 5382 112
+ 5381 5383
+ 5 5384
+ 5380 5385
+ 5379 5386
+ 1 5387
= 1 5358
= 5358 1
+ 5381 5382
+ 5 5391
+ 5380 5392
+ 5379 5393
+ 1 5394
+ 5395 112
* 364 512
* 5 5397
* 5 512
* 17 5397
* 17 512
+ 5400 5401
+ 17 5402
+ 5399 5403
+ 5398 5404
+ 5 5405
+ 5406 127
= 5407 1
+ 5394 112
+ 1 5409
+ 5405 127
+ 5 5411
= 5412 8
= 5411 1
+ 5393 112
+ 5379 5415
+ 5404 127
+ 5398 5417
+ 5398 1
= 5418 5419
= 5417 1
+ 5392 112
+ 5380 5422
+ 5403 127
+ 5399 5424
+ 5399 1
= 5425 5426
= 5424 1
+ 5391 112
+ 5 5429
+ 5402 127
+ 17 5431
= 5432 25
+ 5402 1
+ 5401 1
+ 5400 5435
= 5434 5436
* 512 519
* 112 5438
+ 5439 5
+ 5440 1
+ 5439 8
= 5441 5442
all 5443
spec 23 5381 889
spec 5444 5382 5445
spec 5437 112 5446
refl 5430
law 5448
subst 5433 5429 5384 5447 5449
+ 5403 1
+ 17 5434
= 5451 5452
spec 2541 5391 2542
spec 5453 112 5454
subst 5428 5430 5385 5450 5455
refl 5423
law 5457
subst 5427 5422 5385 5456 5458
+ 5404 1
+ 5399 5451
= 5460 5461
* 17 519
+ 5463 5
+ 5464 1
+ 5463 8
= 5465 5466
all 5467
spec 23 5380 889
spec 5468 5392 5469
spec 5462 112 5470
subst 5421 5423 5386 5459 5471
refl 5416
law 5473
subst 5420 5415 5386 5472 5474
+ 5405 1
+ 5398 5460
= 5476 5477
* 17 5438
+ 5479 5
+ 5480 1
+ 5479 8
= 5481 5482
all 5483
spec 23 5379 889
spec 5484 5393 5485
spec 5478 112 5486
subst 5414 5416 5387 5475 5487
refl 5410
law 5489
subst 5413 5409 5387 5488 5490
+ 5406 1
+ 5 5476
= 5492 5493
spec 23 1 889
spec 22 5394 5495
spec 5494 112 5496
subst 5408 5410 5388 5491 5497
= 5358 4286
= 5357 1
+ 5378 364
+ 51 5501
* 13 5502
+ 5397 512
+ 51 5504
* 2481 5505
= 5506 1
+ 5379 5380
+ 1 5508
+ 5509 5392
+ 5398 5399
+ 5 5511
+ 5512 5403
= 5513 1
+ 5508 5392
+ 1 5515
+ 5511 5403
+ 5 5517
= 5518 8
+ 5511 1
+ 5398 5426
= 5520 5521
spec 5484 5380 5485
spec 5522 5392 5523
refl 5516
law 5525
subst 5519 5515 5394 5524 5526
+ 5512 1
+ 5 5520
= 5528 5529
spec 22 5508 5495
spec 5530 5392 5531
subst 5514 5516 5395 5527 5532
* 1 5502
* 5 5502
+ 5534 5535
* 5 5505
* 17 5505
+ 5537 5538
= 5539 1
+ 5509 5535
+ 5512 5538
= 5542 5528
= 5538 1
* 5 51
* 5 5501
+ 5545 5546
* 17 51
* 17 5504
+ 5548 5549
= 5550 1
+ 5 5546
+ 17 5549
= 5553 25
+ 5397 1
* 17 5555
+ 5400 70
= 5556 5557
* 112 8
+ 148 238
= 5559 5560
all 5561
spec 74 5 889
spec 5562 5378 5563
spec 5558 364 5564
refl 5552
law 5566
subst 5554 5546 5391 5565 5567
+ 1 5549
= 5550 5569
spec 53 5 889
refl 5547
law 5572
subst 5570 5545 5 5571 5573
subst 5551 5552 5392 5568 5574
* 17 216
+ 5548 70
= 5576 5577
spec 5562 51 5563
spec 5578 5501 5579
subst 5544 5547 5392 5575 5580
refl 5541
law 5582
subst 5543 5535 5392 5581 5583
+ 1 5538
= 5539 5585
= 5537 1
* 1 5501
+ 52 5588
* 5 5504
+ 5545 5590
= 5591 1
+ 1 5588
+ 5 5590
= 5594 8
* 5 5555
+ 5398 59
= 5596 5597
spec 74 1 889
spec 73 5378 5599
spec 5598 364 5600
refl 5593
law 5602
subst 5595 5588 5508 5601 5603
+ 1 5590
= 5591 5605
spec 53 1 889
refl 5589
law 5608
subst 5606 52 1 5607 5609
subst 5592 5593 5509 5604 5610
* 5 216
+ 5545 59
= 5612 5613
spec 73 51 5599
spec 5614 5501 5615
subst 5587 5589 5509 5611 5616
refl 5536
law 5618
subst 5586 5534 5509 5617 5619
subst 5540 5541 5510 5584 5620
* 2481 1
+ 59 70
= 5622 5623
spec 80 1 889
spec 79 5 5625
spec 5624 5502 5626
subst 5507 5536 5510 5621 5627
subst 5507 5510 5395 5533 5628
* 13 763
* 2481 942
= 5631 5622
= 942 1
+ 5501 51
+ 5504 51
= 5635 1
+ 51 364
+ 5378 5637
+ 5397 216
+ 51 5555
= 5639 5640
+ 5438 8
+ 5438 1
+ 5 5643
= 5642 5644
all 5645
spec 34 5378 889
spec 5646 51 5647
spec 5641 364 5648
+ 364 51
+ 5378 5650
+ 512 51
+ 5397 5652
= 5653 5555
+ 1 512
= 2617 5655
spec 15 364 889
spec 5656 51 5657
refl 5651
law 5659
subst 5654 5650 5637 5658 5660
+ 5504 1
+ 5397 2617
= 5662 5663
+ 5438 5
+ 5665 1
= 5666 5642
all 5667
spec 23 5378 889
spec 5668 364 5669
spec 5664 51 5670
subst 5636 5651 5638 5661 5671
subst 5636 5638 5502 5649 5672
s 5501
= 1 5635
+ 5501 0
s 5676
+ 5504 0
s 5678
= 5679 193
add0 5501
law 5681
refl 5677
law 5683
subst 5680 5676 5501 5682 5684
addS 5501 0
law 5686
subst 5636 5677 5674 5685 5687
refl 5634
law 5689
subst 5675 5634 5674 5688 5690
= 942 193
= 941 1
+ 51 127
* 5694 364
* 5637 512
= 5696 1
+ 364 5378
spec 5656 5378 5657
+ 732 5378
+ 911 5397
+ 1 5397
= 5701 5702
spec 56 364 889
refl 5700
law 5705
subst 5703 732 364 5704 5706
* 5637 1
* 364 1
+ 55 5709
= 5708 5710
+ 51 5
* 5712 1
+ 55 59
= 5713 5714
all 5715
spec 80 51 889
spec 5716 127 5717
spec 5711 364 5718
subst 5697 5700 5698 5707 5719
subst 5697 5698 5501 5699 5720
* 1 512
= 941 5722
= 563 1
+ 127 51
= 1724 4290
spec 15 127 889
spec 5726 51 5727
= 1 5650
= 5650 1
s 1827
s 1828
= 5732 193
refl 5731
law 5734
subst 5733 1827 127 1910 5735
addS 127 0
law 5737
subst 5730 5731 561 5736 5738
refl 5725
law 5740
subst 5729 5725 561 5739 5741
subst 5724 5725 5694 5728 5742
refl 762
law 5744
subst 5723 561 5694 5743 5745
subst 5693 5695 5501 5721 5746
refl 763
law 5748
subst 5692 762 5501 5747 5749
subst 5633 5674 5634 5691 5750
subst 5633 5634 5502 5673 5751
refl 5630
law 5753
subst 5632 763 5502 5752 5754
= 5357 947
refl 5353
law 5757
subst 5756 8 13 2509 5758
subst 5500 5630 5503 5755 5759
subst 5500 5503 5395 5629 5760
refl 5354
law 5762
subst 5499 5353 5395 5761 5763
subst 5390 5396 5388 5498 5764
subst 5389 5354 5388 5765 5763
+ 5385 5509
+ 5401 127
+ 5400 5768
+ 17 5769
+ 5770 5512
= 5771 1
+ 5380 5384
+ 5379 5773
+ 1 5774
+ 5 5775
+ 5399 5769
+ 5398 5777
+ 5 5778
+ 17 5779
= 5780 1
+ 5 5774
+ 1 5782
+ 17 5778
+ 5 5784
= 5785 8
= 5784 1
+ 5 5773
+ 5379 5788
+ 17 5777
+ 5398 5790
= 5791 5419
+ 17 5426
+ 5399 25
= 5793 5794
spec 2524 5380 2525
spec 5795 5384 5796
refl 5789
law 5798
subst 5792 5788 5386 5797 5799
+ 17 5419
+ 5398 25
= 5801 5802
spec 2524 5379 2525
spec 5803 5773 5804
subst 5787 5789 5387 5800 5805
refl 5783
law 5807
subst 5786 5782 5387 5806 5808
spec 32 5774 2526
subst 5781 5783 5388 5809 5810
+ 5384 5509
+ 5 5812
+ 5769 5512
+ 17 5814
= 5815 25
= 5814 1
+ 5380 5383
+ 5379 5818
+ 1 5819
+ 5381 5820
+ 5399 5768
+ 5398 5822
+ 5 5823
+ 5400 5824
= 5825 1
+ 5381 5819
+ 1 5827
+ 5400 5823
+ 5 5829
= 5830 8
= 5829 1
+ 5381 5818
+ 5379 5833
+ 5400 5822
+ 5398 5835
= 5836 5419
+ 5400 5426
+ 5400 1
+ 5399 5839
= 5838 5840
+ 5439 1
+ 5 5842
= 5442 5843
all 5844
spec 34 5381 889
spec 5845 5380 5846
spec 5841 5383 5847
refl 5834
law 5849
subst 5837 5833 5773 5848 5850
+ 5400 5419
+ 5398 5839
= 5852 5853
spec 5845 5379 5846
spec 5854 5818 5855
subst 5832 5834 5774 5851 5856
refl 5828
law 5858
subst 5831 5827 5774 5857 5859
+ 5400 8
+ 5 5839
= 5861 5862
spec 5845 1 5846
spec 5863 5819 5864
subst 5826 5828 5775 5860 5865
+ 5383 5509
+ 5381 5867
+ 5768 5512
+ 5400 5869
= 5870 5839
= 5869 1
+ 5380 112
+ 5379 5873
+ 1 5874
+ 5382 5875
+ 5399 127
+ 5398 5877
+ 5 5878
+ 5401 5879
= 5880 1
+ 5382 5874
+ 1 5882
+ 5401 5878
+ 5 5884
= 5885 8
= 5884 1
+ 5382 5873
+ 5379 5888
+ 5401 5877
+ 5398 5890
= 5891 5419
+ 5401 5426
+ 5399 5435
= 5893 5894
* 112 519
+ 5896 8
+ 5896 1
+ 5 5898
= 5897 5899
all 5900
spec 34 5382 889
spec 5901 5380 5902
spec 5895 112 5903
refl 5889
law 5905
subst 5892 5888 5818 5904 5906
+ 5401 5419
+ 5398 5435
= 5908 5909
spec 5901 5379 5902
spec 5910 5873 5911
subst 5887 5889 5819 5907 5912
refl 5883
law 5914
subst 5886 5882 5819 5913 5915
+ 5401 8
+ 5 5435
= 5917 5918
spec 5901 1 5902
spec 5919 5874 5920
subst 5881 5883 5820 5916 5921
+ 112 5509
+ 5382 5923
+ 127 5512
+ 5401 5925
= 5926 5435
= 5925 1
+ 112 5508
+ 1 5929
+ 127 5511
+ 5 5931
= 5932 8
= 5931 1
+ 112 5380
+ 5379 5935
+ 127 5399
+ 5398 5937
= 5938 5419
= 128 4286
spec 15 112 889
spec 5940 5380 5941
refl 5936
law 5943
subst 5939 5935 5873 5942 5944
+ 127 5419
+ 5398 128
= 5946 5947
+ 364 8
+ 5 1724
= 5949 5950
all 5951
spec 34 112 889
spec 5952 5379 5953
spec 5948 5380 5954
subst 5934 5936 5874 5945 5955
refl 5930
law 5957
subst 5933 5929 5874 5956 5958
+ 127 8
+ 5 128
= 5960 5961
spec 5952 1 5953
spec 5962 5508 5963
subst 5928 5930 5875 5959 5964
refl 5924
law 5966
subst 5927 5923 5875 5965 5967
+ 5768 1
+ 5401 128
= 5969 5970
+ 5896 5
+ 5972 1
= 5973 5897
all 5974
spec 23 5382 889
spec 5975 112 5976
spec 5971 5509 5977
subst 5872 5924 5876 5968 5978
subst 5872 5876 5820 5922 5979
refl 5868
law 5981
subst 5871 5867 5820 5980 5982
+ 5769 1
+ 5400 5969
= 5984 5985
spec 5444 5383 5445
spec 5986 5509 5987
subst 5817 5868 5821 5983 5988
subst 5817 5821 5775 5866 5989
refl 5813
law 5991
subst 5816 5812 5775 5990 5992
+ 5770 1
+ 17 5984
= 5994 5995
spec 2541 5384 2542
spec 5996 5509 5997
subst 5772 5813 5776 5993 5998
subst 5772 5776 5388 5811 5999
+ 5385 4127
+ 5770 5370
= 6002 5994
= 5370 1
* 5502 1
* 5505 5
= 6006 1
* 5501 1
+ 55 6008
* 51 5
* 5504 5
+ 6010 6011
= 6012 1
+ 1 6008
+ 5 6011
= 6015 8
= 6011 1
* 5378 1
+ 6018 5709
* 5397 5
* 512 5
+ 6020 6021
= 6022 1
+ 5379 5709
+ 5398 6021
= 6025 5419
* 512 1
= 6027 5722
spec 66 364 889
spec 6028 1 6029
refl 6024
law 6031
subst 6026 5709 5380 6030 6032
+ 1 6021
= 6022 6034
= 6020 1
* 127 5380
* 364 5399
= 6038 1
* 1 127
* 6040 364
* 5382 1
* 5 5709
= 6042 6043
spec 86 1 889
spec 85 127 6045
spec 6044 364 6046
* 127 1
* 6048 364
* 364 5
* 6050 512
= 6051 5722
= 5709 5380
spec 66 127 889
spec 6053 1 6054
refl 6049
law 6056
subst 6052 6048 6040 6055 6057
= 1 6051
* 6050 1
* 364 59
= 6060 6061
* 6021 1
* 512 59
= 6063 6064
all 6065
spec 86 127 889
spec 6066 1 6067
spec 6062 364 6068
subst 6059 6049 6037 6069 6057
subst 6039 6049 6041 6058 6070
subst 6039 6041 5379 6047 6071
* 127 5709
* 364 6021
= 6074 5709
refl 6073
law 6076
subst 6075 5709 5380 6030 6077
* 5397 1
* 364 6027
= 6079 6080
spec 6066 364 6067
spec 6081 1 6082
subst 6036 6073 6037 6078 6083
subst 6036 6037 5379 6072 6084
refl 6019
law 6086
subst 6035 6018 5379 6085 6087
subst 6023 6024 5508 6033 6088
* 5504 1
+ 6079 6027
= 6090 6091
* 5665 1
* 5438 1
+ 6094 59
= 6093 6095
all 6096
spec 80 5378 889
spec 6097 364 6098
spec 6092 1 6099
subst 6017 6019 5508 6089 6100
refl 6014
law 6102
subst 6016 6008 5508 6101 6103
+ 1 6011
= 6012 6105
spec 56 1 889
refl 6009
law 6108
subst 6106 55 1 6107 6109
subst 6013 6014 5509 6104 6110
* 5505 1
+ 55 6090
= 6112 6113
spec 5716 5501 5717
spec 6114 1 6115
subst 6007 6009 5509 6111 6116
= 5370 64
subst 6118 763 5502 5752 5373
subst 6004 6005 5509 6117 6119
refl 6001
law 6121
subst 6003 4127 5509 6120 6122
+ 1 5370
= 5376 6124
= 5367 1
= 5367 4286
= 5366 1
= 5366 70
refl 5360
law 6130
subst 6129 763 5502 5752 6131
subst 6128 5535 5392 5581 6132
refl 5361
law 6134
subst 6127 5360 5392 6133 6135
subst 6126 5422 5385 5456 6136
+ 5361 4127
refl 6138
law 6139
subst 6125 5361 5385 6137 6140
subst 5377 6001 5767 6123 6141
subst 5377 5767 5388 6000 6142
subst 5377 5388 5354 5766 6143
subst 5369 4127 17 5375 6144
subst 5359 5361 512 5365 6145
mp 5355 5356 6146
intro 6147
mp 5352 889 6148
intro 6149
gen 6150
mp 5346 889 6151
intro 6152
dne 6153
mp 5343 889 6154
intro 6155
gen 6156
mp 465 5338 6157
intro 6158
dne 6159
mp 479 5332 6160
intro 6161
intro 6162
intro 6163
gen 6164
gen 6165
gen 6166
gen 6167
gen 6168
mp 489 5325 6169
intro 6170
* 127 112
+ 6172 17
* 666 6173
+ 112 6174
= 6175 1
* 5 112
* 1 6177
* 17 112
* 1 6179
* 112 112
* 17 6181
* 1 6182
+ 17 6179
+ 5 6184
+ 6183 6185
+ 6180 6186
+ 6178 6187
+ 64 6188
* 5 6173
+ 6190 112
* 6191 561
+ 6192 17
= 1 6193
= 6193 1
+ 6183 6184
+ 6180 6196
+ 6178 6197
+ 64 6198
+ 6199 5
* 5 17
* 17 127
* 5 6202
* 112 127
* 5 6204
* 127 127
* 112 6206
* 5 6207
+ 112 6204
+ 6208 6209
+ 6205 6210
+ 6203 6211
+ 6201 6212
+ 6213 17
= 6214 1
+ 6198 5
+ 64 6216
+ 6212 17
+ 6201 6218
+ 6201 1
= 6219 6220
= 6218 1
+ 6197 5
+ 6178 6223
+ 6211 17
+ 6203 6225
+ 6203 1
= 6226 6227
= 6225 1
+ 6196 5
+ 6180 6230
+ 6210 17
+ 6205 6232
+ 6205 1
= 6233 6234
= 6232 1
+ 6184 5
+ 6183 6237
+ 6209 17
+ 6208 6239
+ 6208 1
= 6240 6241
= 6239 1
+ 5 6179
+ 17 6244
+ 112 25
+ 17 113
= 6246 6247
all 5962
spec 34 17 889
spec 6249 5 6250
spec 6248 6179 6251
+ 6179 5
+ 17 6253
+ 6204 17
+ 112 6255
= 6256 113
+ 6204 1
+ 1 6204
= 6258 6259
spec 15 6179 889
spec 6260 5 6261
refl 6254
law 6263
subst 6257 6253 6244 6262 6264
+ 6209 1
+ 112 6258
= 6266 6267
+ 2180 1
= 6269 5960
all 6270
spec 23 17 889
spec 6271 6179 6272
spec 6268 5 6273
subst 6243 6254 6245 6265 6274
subst 6243 6245 6185 6252 6275
refl 6238
law 6277
subst 6242 6237 6185 6276 6278
+ 6210 1
+ 6208 6266
= 6280 6281
* 364 364
* 127 6283
* 17 6284
+ 6285 5
+ 6286 1
+ 6285 8
= 6287 6288
all 6289
spec 23 6183 889
spec 6290 6184 6291
spec 6282 5 6292
subst 6236 6238 6186 6279 6293
refl 6231
law 6295
subst 6235 6230 6186 6294 6296
+ 6211 1
+ 6205 6280
= 6298 6299
* 17 5378
+ 6301 5
+ 6302 1
+ 6301 8
= 6303 6304
all 6305
spec 23 6180 889
spec 6306 6196 6307
spec 6300 5 6308
subst 6229 6231 6187 6297 6309
refl 6224
law 6311
subst 6228 6223 6187 6310 6312
+ 6212 1
+ 6203 6298
= 6314 6315
* 112 364
* 17 6317
+ 6318 5
+ 6319 1
+ 6318 8
= 6320 6321
all 6322
spec 23 6178 889
spec 6323 6197 6324
spec 6316 5 6325
subst 6222 6224 6188 6313 6326
refl 6217
law 6328
subst 6221 6216 6188 6327 6329
+ 6213 1
+ 6201 6314
= 6331 6332
+ 6253 1
+ 6179 8
= 6334 6335
all 6336
spec 23 64 889
spec 6337 6198 6338
spec 6333 5 6339
subst 6215 6217 6189 6330 6340
= 6193 42
= 6192 1
+ 6180 17
+ 64 6344
+ 51 112
* 6345 6346
+ 6205 112
+ 6201 6348
* 6349 5694
= 6350 1
+ 64 6178
+ 6352 6197
+ 6201 6203
+ 6354 1
+ 6201 6227
= 6355 6356
spec 6337 6178 6338
spec 6357 6197 6358
* 64 6346
* 6344 6346
+ 6360 6361
* 6201 5694
* 6348 5694
+ 6363 6364
= 6365 1
+ 6352 6361
+ 6354 6364
= 6368 6355
= 6364 1
+ 6180 6183
+ 6371 6184
+ 6205 6208
+ 6373 1
+ 6205 6241
= 6374 6375
spec 6306 6183 6307
spec 6376 6184 6377
* 6180 6346
* 17 6346
+ 6379 6380
* 6205 5694
* 112 5694
+ 6382 6383
= 6384 1
+ 6371 6380
+ 6373 6383
= 6387 6374
= 6383 1
+ 5548 6179
* 112 51
+ 6391 6204
= 6392 6259
spec 53 17 889
refl 6390
law 6395
subst 6393 5548 17 6394 6396
* 112 216
+ 6391 238
= 6398 6399
* 127 8
* 127 5
+ 6402 6048
= 6401 6403
all 6404
spec 74 17 889
spec 6405 51 6406
spec 6400 112 6407
subst 6389 6390 6184 6397 6408
refl 6386
law 6410
subst 6388 6380 6184 6409 6411
+ 1 6383
= 6384 6413
= 6382 1
* 6180 51
* 6180 112
+ 6416 6417
* 6205 51
* 6205 127
+ 6419 6420
= 6421 1
+ 6180 6417
+ 6205 6420
= 6424 6234
= 6420 1
* 6179 112
* 1 6427
* 6204 127
* 5 6429
= 6430 59
* 6204 1
* 112 6048
= 6432 6433
* 6402 1
* 127 59
= 6435 6436
all 6437
spec 86 17 889
spec 6438 112 6439
spec 6434 112 6440
refl 6428
law 6442
subst 6431 6427 6182 6441 6443
* 6205 1
* 5 6432
= 6445 6446
spec 85 6179 6045
spec 6447 112 6448
subst 6426 6428 6183 6444 6449
refl 6423
law 6451
subst 6425 6417 6183 6450 6452
+ 1 6420
= 6421 6454
spec 53 6180 889
refl 6418
law 6457
subst 6455 6416 6180 6456 6458
subst 6422 6423 6371 6453 6459
* 6205 216
+ 6419 6445
= 6461 6462
* 6301 8
* 6301 5
* 6301 1
+ 6465 6466
= 6464 6467
all 6468
spec 74 6180 889
spec 6469 51 6470
spec 6463 112 6471
subst 6415 6418 6371 6460 6472
refl 6381
law 6474
subst 6414 6379 6371 6473 6475
subst 6385 6386 6372 6412 6476
* 6348 1
+ 6445 238
= 6478 6479
* 6302 1
+ 6466 59
= 6481 6482
all 6483
spec 80 6180 889
spec 6484 17 6485
spec 6480 6346 6486
subst 6370 6381 6372 6477 6487
subst 6370 6372 6197 6378 6488
refl 6367
law 6490
subst 6369 6361 6197 6489 6491
+ 1 6364
= 6365 6493
= 6363 1
* 64 51
* 64 112
+ 6496 6497
* 6201 51
* 6201 127
+ 6499 6500
= 6501 1
+ 64 6497
+ 6201 6500
= 6504 6220
* 6201 1
* 5 70
= 6506 6507
spec 85 5 6045
spec 6508 112 6509
refl 6503
law 6511
subst 6505 6497 6178 6510 6512
+ 1 6500
= 6501 6514
spec 53 64 889
refl 6498
law 6517
subst 6515 6496 64 6516 6518
subst 6502 6503 6352 6513 6519
* 6201 216
+ 6499 6506
= 6521 6522
* 6179 8
* 6179 5
* 6179 1
+ 6525 6526
= 6524 6527
all 6528
spec 74 64 889
spec 6529 51 6530
spec 6523 112 6531
subst 6495 6498 6352 6520 6532
refl 6362
law 6534
subst 6494 6360 6352 6533 6535
subst 6366 6367 6353 6492 6536
* 6349 1
+ 6506 6478
= 6538 6539
* 6253 1
+ 6526 59
= 6541 6542
all 6543
spec 80 64 889
spec 6544 6344 6545
spec 6540 6346 6546
subst 6351 6362 6353 6537 6547
subst 6351 6353 6199 6359 6548
* 6345 283
* 6349 561
= 6551 6538
= 561 1
+ 112 51
spec 5940 51 5941
= 1 5725
= 5725 1
+ 112 0
s 6558
= 5731 193
add0 112
law 6561
refl 6559
law 6563
subst 6560 6558 112 6562 6564
addS 112 0
law 6566
subst 6557 6559 283 6565 6567
refl 6554
law 6569
subst 6556 6554 283 6568 6570
subst 6553 6554 6346 6555 6571
refl 6550
law 6573
subst 6552 283 6346 6572 6574
* 1 561
= 6192 6576
= 6191 1
+ 64 6180
+ 6579 17
+ 6201 6205
+ 6581 1
+ 6201 6234
= 6582 6583
spec 6337 6180 6338
spec 6584 17 6585
= 6191 3228
= 6190 1
* 1 6244
* 5 25
+ 6201 59
= 6590 6591
spec 73 5 5599
spec 6592 6179 6593
= 6190 59
= 6173 1
= 6173 42
= 6048 6040
spec 66 112 889
spec 6598 17 6599
refl 445
law 6601
subst 6597 348 6179 6600 6602
subst 6596 6253 6244 6262 6603
refl 448
law 6605
subst 6595 445 6244 6604 6606
subst 6588 6589 6579 6594 6607
refl 449
law 6609
subst 6587 448 6579 6608 6610
subst 6578 6580 6345 6586 6611
refl 450
law 6613
subst 6577 449 6345 6612 6614
subst 6343 6550 6347 6575 6615
subst 6343 6347 6199 6549 6616
refl 451
law 6618
subst 6342 450 6199 6617 6619
subst 6195 6200 6189 6341 6620
subst 6194 451 6189 6621 6619
+ 6183 6244
+ 6180 6623
+ 6178 6624
+ 64 6625
+ 17 6626
+ 17 6204
+ 6208 6628
+ 6205 6629
+ 6203 6630
+ 6201 6631
+ 112 6632
= 6633 1
+ 17 6625
+ 64 6635
+ 112 6631
+ 6201 6637
= 6638 6220
= 6637 1
+ 17 6624
+ 6178 6641
+ 112 6630
+ 6203 6643
= 6644 6227
= 6643 1
+ 17 6623
+ 6180 6647
+ 112 6629
+ 6205 6649
= 6650 6234
= 6649 1
+ 6183 6245
+ 112 6628
+ 6208 6654
= 6655 6241
refl 6653
law 6657
subst 6656 6245 6185 6252 6658
+ 112 6241
+ 6208 113
= 6660 6661
spec 6249 6183 6250
spec 6662 6244 6663
subst 6652 6653 6186 6659 6664
refl 6648
law 6666
subst 6651 6647 6186 6665 6667
+ 112 6234
+ 6205 113
= 6669 6670
spec 6249 6180 6250
spec 6671 6623 6672
subst 6646 6648 6187 6668 6673
refl 6642
law 6675
subst 6645 6641 6187 6674 6676
+ 112 6227
+ 6203 113
= 6678 6679
spec 6249 6178 6250
spec 6680 6624 6681
subst 6640 6642 6188 6677 6682
refl 6636
law 6684
subst 6639 6635 6188 6683 6685
+ 112 6220
+ 6201 113
= 6687 6688
spec 6249 64 6250
spec 6689 6625 6690
subst 6634 6636 6189 6686 6691
= 6175 113
= 6174 1
* 1 112
+ 1 6695
+ 51 6696
* 6697 6244
* 5 127
+ 5 6699
+ 51 6700
* 6701 6628
= 6702 1
+ 6178 6371
+ 64 6704
+ 6244 6705
+ 6203 6373
+ 6201 6707
+ 6628 6708
= 6709 1
+ 6183 6179
+ 6180 6711
+ 6178 6712
+ 64 6713
+ 5 6714
+ 6208 6204
+ 6205 6716
+ 6203 6717
+ 6201 6718
+ 17 6719
= 6720 1
+ 5 6713
+ 64 6722
+ 17 6718
+ 6201 6724
= 6725 6220
= 6724 1
+ 5 6712
+ 6178 6728
+ 17 6717
+ 6203 6730
= 6731 6227
= 6730 1
+ 5 6711
+ 6180 6734
+ 17 6716
+ 6205 6736
= 6737 6234
+ 17 6241
+ 6208 25
= 6739 6740
spec 2524 6183 2525
spec 6741 6179 6742
refl 6735
law 6744
subst 6738 6734 6623 6743 6745
+ 17 6234
+ 6205 25
= 6747 6748
spec 2524 6180 2525
spec 6749 6711 6750
subst 6733 6735 6624 6746 6751
refl 6729
law 6753
subst 6732 6728 6624 6752 6754
+ 17 6227
+ 6203 25
= 6756 6757
spec 2524 6178 2525
spec 6758 6712 6759
subst 6727 6729 6625 6755 6760
refl 6723
law 6762
subst 6726 6722 6625 6761 6763
+ 17 6220
+ 6201 25
= 6765 6766
spec 2524 64 2525
spec 6767 6713 6768
subst 6721 6723 6626 6764 6769
+ 6179 6705
+ 5 6771
+ 6204 6708
+ 17 6773
= 6774 25
= 6773 1
+ 6179 6704
+ 64 6777
+ 6204 6707
+ 6201 6779
= 6780 6220
= 6779 1
+ 6179 6371
+ 6178 6783
+ 6204 6373
+ 6203 6785
= 6786 6227
= 6785 1
+ 6179 6183
+ 6180 6789
+ 6204 6208
+ 6205 6791
= 6792 6234
spec 6260 6183 6261
refl 6790
law 6795
subst 6793 6789 6711 6794 6796
+ 6204 6234
+ 6205 6258
= 6798 6799
+ 5378 8
+ 5378 1
+ 5 6802
= 6801 6803
all 6804
spec 34 6179 889
spec 6805 6180 6806
spec 6800 6183 6807
subst 6788 6790 6712 6797 6808
refl 6784
law 6810
subst 6787 6783 6712 6809 6811
+ 6204 6227
+ 6203 6258
= 6813 6814
spec 6805 6178 6806
spec 6815 6371 6816
subst 6782 6784 6713 6812 6817
refl 6778
law 6819
subst 6781 6777 6713 6818 6820
+ 6204 6220
+ 6201 6258
= 6822 6823
spec 6805 64 6806
spec 6824 6704 6825
subst 6776 6778 6714 6821 6826
refl 6772
law 6828
subst 6775 6771 6714 6827 6829
+ 6628 1
+ 17 6258
= 6831 6832
spec 2541 6179 2542
spec 6833 6705 6834
subst 6710 6772 6715 6830 6835
subst 6710 6715 6626 6770 6836
* 51 6244
* 6696 6244
+ 6838 6839
* 51 6628
* 6700 6628
+ 6841 6842
= 6843 1
+ 6244 6839
+ 6628 6842
= 6846 6831
= 6842 1
+ 6178 6183
+ 6579 6849
+ 6203 6208
+ 6581 6851
= 6852 1
+ 6180 6849
+ 64 6854
+ 6205 6851
+ 6201 6856
= 6857 6220
+ 6205 6227
+ 6203 6234
= 6859 6860
+ 6301 1
+ 5 6862
= 6304 6863
all 6864
spec 34 6180 889
spec 6865 6178 6866
spec 6861 6183 6867
refl 6855
law 6869
subst 6858 6854 6704 6868 6870
spec 6584 6849 6585
subst 6853 6855 6705 6871 6872
* 6695 6244
+ 6589 6874
* 5 6628
* 6699 6628
+ 6876 6877
= 6878 1
+ 6579 6874
+ 6581 6877
= 6881 6582
= 6877 1
* 6695 5
* 6695 6179
+ 6884 6885
* 6699 17
* 6699 6204
+ 6887 6888
= 6889 1
+ 6178 6885
+ 6203 6888
= 6892 6227
= 6888 1
* 112 6179
* 1 6895
* 127 6204
* 5 6897
= 6898 59
= 6897 1
* 348 112
* 6172 127
= 6902 6040
refl 6901
law 6904
subst 6903 348 6179 6600 6905
= 1 6902
* 6172 1
* 127 238
= 6908 6909
all 6062
spec 86 112 889
spec 6911 17 6912
spec 6910 112 6913
subst 6907 6901 6895 6914 6905
subst 6900 6901 6427 6906 6915
subst 6900 6427 6182 6441 6916
refl 6896
law 6918
subst 6899 6895 6182 6917 6919
* 6699 1
* 5 6048
= 6921 6922
spec 85 112 6045
spec 6923 6179 6924
subst 6894 6896 6183 6920 6925
refl 6891
law 6927
subst 6893 6885 6183 6926 6928
+ 1 6888
= 6889 6930
= 6887 1
* 1 148
* 5 146
= 6934 59
spec 6598 5 6599
refl 6933
law 6937
subst 6935 148 6177 6936 6938
spec 6923 5 6924
subst 6932 6933 6178 6939 6940
refl 6886
law 6942
subst 6931 6884 6178 6941 6943
subst 6890 6891 6849 6929 6944
* 6699 25
+ 6887 6921
= 6946 6947
* 17 364
* 6949 8
* 6949 5
* 6949 1
+ 6951 6952
= 6950 6953
all 6954
spec 74 6695 889
spec 6955 5 6956
spec 6948 6179 6957
subst 6883 6886 6849 6945 6958
refl 6880
law 6960
subst 6882 6874 6849 6959 6961
+ 1 6877
= 6878 6963
refl 6875
law 6965
subst 6964 6589 6579 6594 6966
subst 6879 6880 6850 6962 6967
* 6700 1
+ 59 6921
= 6969 6970
spec 79 6695 5625
spec 6971 6244 6972
subst 6848 6875 6850 6968 6973
subst 6848 6850 6705 6873 6974
refl 6845
law 6976
subst 6847 6839 6705 6975 6977
+ 1 6842
= 6843 6979
= 6841 1
* 51 6179
+ 6010 6982
* 51 6204
+ 5072 6984
= 6985 1
+ 5 6982
+ 17 6984
= 6988 25
spec 56 6179 889
refl 6987
law 6991
subst 6989 6982 6179 6990 6992
+ 1 6984
= 6985 6994
spec 56 5 889
refl 6983
law 6997
subst 6995 6010 5 6996 6998
subst 6986 6987 6244 6993 6999
* 51 25
+ 5072 55
= 7001 7002
* 51 8
+ 6010 55
= 7004 7005
all 7006
spec 74 51 889
spec 7007 5 7008
spec 7003 6179 7009
subst 6981 6983 6244 7000 7010
refl 6840
law 7012
subst 6980 6838 6244 7011 7013
subst 6844 6845 6706 6978 7014
* 6701 1
+ 55 6969
= 7016 7017
spec 5716 6696 5717
spec 7018 6244 7019
subst 6703 6840 6706 7015 7020
subst 6703 6706 6626 6837 7021
* 6697 445
* 6701 6173
= 7024 7016
refl 7023
law 7026
subst 7025 445 6244 6604 7027
* 1 6173
= 6174 7029
= 666 1
+ 6696 51
+ 6700 51
= 7033 1
+ 51 6695
+ 1 7035
+ 5 216
+ 51 8
= 7037 7038
spec 34 1 889
spec 33 51 7040
spec 7039 6695 7041
+ 6695 51
+ 1 7043
+ 6699 51
+ 5 7045
= 7046 8
+ 6699 1
+ 1 6699
= 7048 7049
spec 15 6695 889
spec 7050 51 7051
refl 7044
law 7053
subst 7047 7043 7035 7052 7054
+ 6700 1
+ 5 7048
= 7056 7057
spec 22 6695 5495
spec 7058 51 7059
subst 7034 7044 7036 7055 7060
subst 7034 7036 6697 7042 7061
s 6696
= 1 7033
+ 6696 0
s 7065
+ 6700 0
s 7067
= 7068 193
add0 6696
law 7070
refl 7066
law 7072
subst 7069 7065 6696 7071 7073
addS 6696 0
law 7075
subst 7034 7066 7063 7074 7076
refl 7032
law 7078
subst 7064 7032 7063 7077 7079
= 666 193
= 568 1
* 6346 1
* 5694 5
= 7084 1
+ 55 238
+ 6010 6402
= 7087 1
+ 1 238
+ 5 6402
= 7090 8
spec 6598 1 6599
refl 7089
law 7093
subst 7091 238 6695 7092 7094
+ 1 6402
= 7087 7096
refl 7086
law 7098
subst 7097 55 1 6107 7099
subst 7088 7089 6696 7095 7100
* 5694 1
+ 55 6048
= 7102 7103
spec 5716 112 5717
spec 7104 1 7105
subst 7085 7086 6696 7101 7106
= 568 64
refl 288
law 7109
subst 7108 283 6346 6572 7110
subst 7082 7083 6696 7107 7111
refl 444
law 7113
subst 7081 288 6696 7112 7114
subst 7031 7063 7032 7080 7115
subst 7031 7032 6697 7062 7116
refl 446
law 7118
subst 7030 444 6697 7117 7119
subst 6694 7023 6698 7028 7120
subst 6694 6698 6626 7022 7121
refl 447
law 7123
subst 6693 446 6626 7122 7124
subst 6176 6627 6189 6692 7125
subst 6176 6189 451 6622 7126
gen 7127
gen 7128
gen 7129
gen 7130
mp 456 6171 7131
intro 7132
imp 423 4895
all 7134
imp 7135 89
all 7136
imp 7137 89
imp 204 7138
all 7139
spec 7139 1 889
spec 92 1 889
mp 92 7141 7142
intro 7143
imp 287 4895
all 7145
imp 7146 89
all 7147
imp 7148 89
imp 379 7149
imp 7139 7150
all 7151
= 7 0
imp 7153 89
all 7154
imp 7155 89
imp 7156 434
all 7157
imp 7158 89
all 7159
imp 7160 89
imp 97 7161
ind 7139
* 6 112
s 7164
* 7165 1
* 303 0
s 7167
= 7166 7168
imp 7169 89
all 7170
imp 7171 89
imp 7156 7172
all 7173
spec 7159 0 889
spec 181 1 889
imp 97 186
imp 3467 7177
= 665 17
imp 7179 89
all 7180
imp 7181 89
imp 108 3507
imp 7182 7183
all 7184
spec 125 193 889
spec 7185 0 7186
spec 7178 1 7187
mp 7156 7188 889
spec 97 1 889
mp 97 7189 7190
mp 180 7176 7191
intro 7192
dne 7193
intro 7194
gen 7195
mp 7174 7175 7196
intro 7197
intro 7198
mp 7162 7163 7199
spec 4086 5 4087
mp 102 7201 4089
mp 379 7202 889
mp 204 889 7203
= 7 561
imp 7205 89
all 7206
imp 7207 89
* 942 17
s 7209
= 4905 7210
imp 7211 89
all 7212
imp 7213 89
imp 7208 7214
all 7215
imp 7216 89
all 7217
imp 7218 89
* 384 5
= 7220 5114
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
= 169 112
imp 7227 89
all 7228
imp 7229 89
= 113 112
imp 7231 89
all 7232
imp 7233 89
* 514 5
= 7235 5125
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 4886 7242
imp 1740 7243
imp 3618 7244
imp 3611 7245
imp 3106 3665
imp 229 7247
all 7248
* 685 5
s 5157
= 7250 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 379 7258
imp 3754 7259
imp 7249 7260
imp 3661 7261
all 7262
= 216 519
imp 7264 89
all 7265
imp 7266 89
= 59 690
imp 7268 89
all 7269
imp 7270 89
imp 363 7271
imp 229 7272
all 7273
* 2890 5
* 799 1
s 7276
= 7275 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 379 7284
imp 375 7285
imp 7274 7286
imp 7267 7287
all 7288
all 7289
spec 400 112 889
spec 7290 17 7291
spec 7263 17 7292
spec 7246 5 7293
mp 359 7294 889
mp 371 7295 889
spec 92 17 889
mp 7234 7296 7297
mp 7230 7298 889
= 7 563
imp 7300 89
all 7301
imp 7302 89
* 1084 17
s 7304
= 5293 7305
imp 7306 89
all 7307
imp 7308 89
imp 7303 7309
all 7310
imp 7311 89
all 7312
imp 7313 89
= 7 1067
imp 7315 89
all 7316
imp 7317 89
* 3901 1
* 1220 17
s 7320
= 7319 7321
imp 7322 89
all 7323
imp 7324 89
imp 7318 7325
all 7326
imp 7327 89
all 7328
imp 7329 89
* 127 7305
+ 7331 17
* 1084 7332
s 7333
= 5293 7334
imp 7335 89
all 7336
imp 7337 89
imp 7303 7338
all 7339
* 17 5114
+ 7341 1
spec 7328 7342 889
* 2890 1
= 7344 5
imp 7345 89
all 7346
imp 7347 89
s 5370
* 4954 7349
* 112 7349
+ 7351 5
* 942 7352
s 7353
= 1 7334
* 1084 1
s 7356
* 127 7357
+ 7358 1
* 1084 7359
s 7360
* 5263 7357
= 7361 7362
* 1220 1
s 7364
* 5 7365
+ 7366 1
* 1220 7367
s 7368
* 1220 5
s 7370
* 7371 7365
= 7369 7372
all 7373
spec 411 942 889
spec 7374 112 7375
spec 7363 5 7376
refl 7354
law 7378
subst 7355 7354 7350 7377 7379
= 1 127
imp 7381 89
* 5263 7305
= 5293 7383
imp 7384 89
all 7385
imp 7386 89
* 1220 364
s 7388
= 7344 7389
imp 7390 89
all 7391
imp 7392 89
* 7389 5
= 7344 7394
imp 7395 89
all 7396
imp 7397 89
imp 7393 7398
= 5215 17
imp 7400 89
all 7401
imp 7402 89
= 5215 69
imp 7404 89
all 7405
imp 7406 89
imp 7403 7407
all 7408
* 193 512
s 7410
spec 249 7411 889
spec 7409 4954 7412
spec 7399 7349 7413
= 7319 7389
imp 7415 89
all 7416
imp 7417 89
imp 5290 7418
spec 7419 1 889
spec 209 127 4840
spec 252 1 889
spec 251 127 7422
mp 7303 7423 889
mp 1723 7421 7424
mp 7382 7425 889
mp 1752 7420 7426
mp 5297 7414 7427
mp 7387 889 7428
intro 7429
* 1220 112
s 7431
* 7389 7432
= 7319 7433
imp 7434 89
all 7435
imp 7436 89
subst 1830 1 127 889 1903
* 1067 690
s 7439
* 7440 1
= 7441 5
imp 7442 89
all 7443
imp 7444 89
* 7349 4954
= 1 7383
* 5263 1
* 1 5263
= 7448 7449
spec 66 4954 889
spec 7450 7349 7451
refl 7350
law 7453
subst 7447 7350 7446 7452 7454
* 563 519
s 7456
* 7457 1
= 7458 7305
imp 7459 89
all 7460
imp 7461 89
= 7441 7432
imp 7463 89
all 7464
imp 7465 89
* 7432 5
= 7441 7467
imp 7468 89
all 7469
imp 7470 89
imp 7466 7471
* 1203 804
s 7473
* 7474 1
= 7475 17
imp 7476 89
all 7477
imp 7478 89
= 7475 69
imp 7480 89
all 7481
imp 7482 89
imp 7479 7483
all 7484
* 561 512
s 7486
spec 249 7487 889
spec 7485 7349 7488
spec 7472 4954 7489
* 7487 17
= 7491 7349
spec 7460 17 889
mp 7492 7493 889
intro 7494
mp 7462 7490 7495
subst 7445 7446 7350 7455 7496
subst 7437 127 1 7438 7497
mp 7387 889 7498
intro 7499
mp 7382 7430 7500
intro 7501
dne 7502
subst 7348 7350 7354 7380 7503
intro 7504
gen 7505
mp 7340 7343 7506
intro 7507
mp 7330 889 7508
intro 7509
gen 7510
mp 7223 889 7511
intro 7512
dne 7513
mp 7314 889 7514
intro 7515
gen 7516
mp 7226 7299 7517
intro 7518
dne 7519
mp 7219 889 7520
intro 7521
gen 7522
mp 7137 7204 7523
intro 7524
dne 7525
intro 7526
intro 7527
gen 7528
mp 7152 7200 7529
mp 7140 7144 7530
intro 7531
intro 7532
gen 7533
gen 7534
mp 443 7133 7535
intro 7536
s 148
* 17 7538
+ 7539 5
* 112 7540
s 7541
= 7542 1
* 17 17
* 5 7544
* 1 7545
* 1 17
+ 7547 6201
+ 7546 7548
+ 51 7549
s 348
* 7551 7538
= 1 7552
= 7552 1
+ 51 6201
+ 51 7547
* 7555 7556
+ 51 6179
+ 51 6177
* 7558 7559
= 7560 1
+ 7546 6201
+ 7556 7562
* 5 6182
+ 7564 6179
+ 7559 7565
= 7566 1
+ 7547 7562
+ 51 7568
+ 6177 7565
+ 51 7570
= 7571 216
+ 7564 1
+ 6177 7573
+ 6177 1
+ 7564 7575
= 7574 7576
+ 6202 8
+ 6202 1
+ 5 7579
= 7578 7580
all 7581
spec 34 7547 889
spec 7582 7546 7583
spec 7577 6201 7584
refl 7569
law 7586
subst 7572 7568 7549 7585 7587
+ 7559 1
+ 51 7575
= 7589 7590
+ 5712 1
= 7592 7038
all 7593
spec 23 51 889
spec 7594 7547 7595
spec 7591 7562 7596
subst 7567 7569 7550 7588 7597
* 51 7556
* 6201 7556
+ 7599 7600
* 51 7559
* 6179 7559
+ 7602 7603
= 7604 1
+ 7556 7600
+ 7559 7603
= 7607 7589
= 7603 1
+ 6201 7546
+ 6179 1
+ 1 6179
= 7611 7612
spec 15 6201 889
spec 7613 7546 7614
* 6201 7547
+ 6499 7616
* 6179 51
* 6179 6177
+ 7618 7619
= 7620 1
+ 6201 7616
+ 6179 7619
= 7623 7611
= 7619 1
* 1 7544
* 5 7626
* 5 6181
* 17 7628
= 7629 1
* 64 7544
spec 6508 7544 6509
* 59 7544
* 69 6181
* 1 6181
= 7634 7635
= 70 7547
spec 66 5 889
spec 7637 1 7638
refl 7633
law 7640
subst 7636 59 64 7639 7641
= 1 7634
* 148 1
* 112 59
= 7644 7645
all 7646
spec 86 5 889
spec 7647 1 7648
spec 84 7544 7649
subst 7643 7633 7627 7650 7641
subst 7630 7633 7631 7642 7651
subst 7630 7631 7546 7632 7652
* 17 7547
* 5 7654
* 112 6177
* 17 7656
= 7657 70
= 7656 1
* 7547 17
* 6177 1
* 5 238
= 7661 7662
spec 85 17 6045
spec 7663 17 7664
* 70 17
* 148 112
= 7667 6695
= 238 6695
spec 66 17 889
spec 7669 1 7670
refl 7666
law 7672
subst 7668 70 7547 7671 7673
= 1 7667
spec 6438 1 6439
spec 7646 17 7676
subst 7675 7666 7654 7677 7673
subst 7659 7666 7660 7674 7678
subst 7659 7660 7626 7665 7679
refl 7655
law 7681
subst 7658 7654 7626 7680 7682
* 17 238
= 6526 7684
spec 7647 17 7648
spec 7685 7547 7686
subst 7625 7655 7627 7683 7687
subst 7625 7627 7546 7653 7688
refl 7622
law 7690
subst 7624 7616 7546 7689 7691
+ 1 7619
= 7620 7693
spec 53 6201 889
refl 7617
law 7696
subst 7694 6499 6201 7695 7697
subst 7621 7622 7610 7692 7698
* 6179 216
+ 7618 6526
= 7700 7701
* 6204 8
* 6204 5
+ 7704 6432
= 7703 7705
all 7706
spec 74 6201 889
spec 7707 51 7708
spec 7702 7547 7709
subst 7609 7617 7610 7699 7710
subst 7609 7610 7562 7615 7711
refl 7606
law 7713
subst 7608 7600 7562 7712 7714
+ 1 7603
= 7604 7716
= 7602 1
* 51 51
* 51 7547
+ 7719 7720
* 51 6177
+ 7719 7722
= 7723 1
+ 51 7720
+ 51 7722
= 7726 216
spec 56 7547 889
refl 7725
law 7729
subst 7727 7720 7547 7728 7730
+ 1 7722
= 7723 7732
spec 56 51 889
refl 7721
law 7735
subst 7733 7719 51 7734 7736
subst 7724 7725 7556 7731 7737
* 51 216
+ 7719 55
= 7739 7740
spec 7007 51 7008
spec 7741 7547 7742
subst 7718 7721 7556 7738 7743
refl 7601
law 7745
subst 7717 7599 7556 7744 7746
subst 7605 7606 7563 7715 7747
* 7558 1
+ 55 6526
= 7749 7750
spec 5716 6201 5717
spec 7751 7556 7752
subst 7561 7601 7563 7748 7753
subst 7561 7563 7550 7598 7754
* 7555 402
* 7558 7538
= 7757 7749
= 7538 1
+ 7547 51
+ 1 6177
= 7575 7761
spec 15 7547 889
spec 7762 51 7763
s 7547
+ 6177 51
= 1 7766
= 7766 1
+ 7547 0
s 7769
+ 6177 0
s 7771
= 7772 193
add0 7547
law 7774
refl 7770
law 7776
subst 7773 7769 7547 7775 7777
addS 7547 0
law 7779
subst 7768 7770 7765 7778 7780
refl 7760
law 7782
subst 7767 7760 7765 7781 7783
= 7538 193
refl 402
law 7786
subst 7785 70 7547 7671 7787
subst 7759 7765 7760 7784 7788
subst 7759 7760 7556 7764 7789
refl 7756
law 7791
subst 7758 402 7556 7790 7792
* 1 7538
= 7552 7794
= 7551 1
+ 6201 51
spec 7613 51 7614
s 6201
+ 6179 51
= 1 7800
= 7800 1
+ 6201 0
s 7803
+ 6179 0
s 7805
= 7806 193
add0 6201
law 7808
refl 7804
law 7810
subst 7807 7803 6201 7809 7811
addS 6201 0
law 7813
subst 7802 7804 7799 7812 7814
refl 7797
law 7816
subst 7801 7797 7799 7815 7817
= 7551 193
spec 7669 5 7670
refl 407
law 7821
subst 7819 69 6201 7820 7822
subst 7796 7799 7797 7818 7823
subst 7796 7797 7555 7798 7824
refl 408
law 7826
subst 7795 407 7555 7825 7827
subst 7554 7756 7557 7793 7828
subst 7554 7557 7550 7755 7829
subst 7553 408 7550 7830 7827
+ 7549 51
+ 6177 6179
+ 7564 7833
+ 7834 51
= 7835 1
+ 51 7548
+ 7546 7837
+ 7564 216
+ 51 7573
= 7839 7840
* 17 6207
+ 7842 8
+ 7842 1
+ 5 7844
= 7843 7845
all 7846
spec 34 7546 889
spec 7847 51 7848
spec 7841 7548 7849
+ 7548 51
+ 7546 7851
+ 7833 51
+ 7564 7853
= 7854 7573
= 7853 1
+ 7547 7555
+ 6177 216
= 7858 7590
spec 7582 51 7583
spec 7859 6201 7860
+ 7547 7797
+ 6177 7800
= 7863 7575
refl 7862
law 7865
subst 7864 7797 7555 7798 7866
+ 7833 1
+ 6177 7611
= 7868 7869
+ 6202 5
+ 7871 1
= 7872 7578
all 7873
spec 23 7547 889
spec 7874 6201 7875
spec 7870 51 7876
subst 7856 7862 7857 7867 7877
subst 7856 7857 7837 7861 7878
refl 7852
law 7880
subst 7855 7851 7837 7879 7881
+ 7834 1
+ 7564 7868
= 7883 7884
+ 7842 5
+ 7886 1
= 7887 7843
all 7888
spec 23 7546 889
spec 7889 7548 7890
spec 7885 51 7891
subst 7836 7852 7838 7882 7892
subst 7836 7838 7550 7850 7893
s 7549
= 1 7835
+ 7549 0
s 7897
+ 7834 0
s 7899
= 7900 193
add0 7549
law 7902
refl 7898
law 7904
subst 7901 7897 7549 7903 7905
addS 7549 0
law 7907
subst 7836 7898 7895 7906 7908
refl 7832
law 7910
subst 7896 7832 7895 7909 7911
= 7542 193
= 7541 1
* 1 6201
+ 7915 5
+ 1 7916
* 17 7917
* 5 6179
+ 7919 17
+ 5 7920
* 112 7921
= 7922 1
* 17 7916
+ 70 7924
* 112 7920
+ 148 7926
= 7927 1
+ 7547 7924
+ 6177 7926
= 7930 7575
= 7926 1
* 17 7915
+ 7933 69
* 112 7919
+ 7935 348
= 7936 1
+ 7546 69
+ 7564 348
= 7939 7573
refl 7938
law 7941
subst 7940 69 6201 7820 7942
+ 1 348
= 7936 7944
= 7935 1
* 17 6201
* 1 7947
* 5 6895
= 7949 59
= 6895 1
* 6201 17
spec 7685 17 7686
* 69 17
= 6901 6695
refl 7954
law 7956
subst 7955 69 6201 7820 7957
= 1 6901
* 348 1
* 112 70
= 7960 7961
spec 6438 5 6439
spec 7962 17 7963
subst 7959 7954 7947 7964 7957
subst 7951 7954 7952 7958 7965
subst 7951 7952 7545 7953 7966
refl 7948
law 7968
subst 7950 7947 7545 7967 7969
* 7547 6201
spec 7663 6201 7664
* 70 6201
* 148 6179
= 7974 6180
refl 7973
law 7976
subst 7975 70 7547 7671 7977
= 1 7974
spec 7646 6201 7676
subst 7979 7973 7933 7980 7977
subst 7946 7973 7971 7978 7981
subst 7946 7971 7948 7972 7982
subst 7946 7948 7546 7970 7983
refl 7934
law 7985
subst 7945 7933 7546 7984 7986
subst 7937 7938 7562 7943 7987
+ 7919 1
* 112 7989
+ 7935 238
= 7990 7991
spec 6405 7915 6406
spec 7992 5 7993
subst 7932 7934 7562 7988 7994
refl 7929
law 7996
subst 7931 7924 7562 7995 7997
+ 1 7926
= 7927 7999
refl 7925
law 8001
subst 8000 70 7547 7671 8002
subst 7928 7929 7568 7998 8003
spec 6405 1 6406
spec 5561 7916 8005
subst 7923 7925 7568 8004 8006
subst 7923 7568 7549 7585 8007
= 7541 238
= 7540 1
+ 7916 1
+ 7920 5
= 8012 1
+ 7915 13
+ 7919 8
+ 5 7989
= 8015 8016
* 17 6204
+ 8018 8
+ 8018 1
+ 5 8020
= 8019 8021
all 8022
spec 34 7915 889
spec 8023 1 8024
spec 8017 5 8025
+ 7915 8
+ 7919 18
= 8028 7989
refl 8027
law 8030
subst 8029 8 13 2509 8031
+ 7920 1
+ 7919 25
= 8033 8034
+ 8018 5
+ 8036 1
= 8037 8019
all 8038
spec 23 7915 889
spec 8039 5 8040
spec 8035 1 8041
subst 8013 8027 8014 8032 8042
subst 8013 8014 7917 8026 8043
= 7540 13
= 7539 1
* 5 7556
* 17 7559
= 8048 1
+ 5 7915
spec 2507 7915 2508
* 5 7547
+ 5545 8052
* 17 6177
+ 5548 8054
= 8055 1
+ 5 8052
+ 17 8054
= 8058 25
= 8054 1
* 64 17
spec 6508 17 6509
* 59 17
* 69 112
= 8064 6695
refl 8063
law 8066
subst 8065 59 64 7639 8067
= 1 8064
spec 84 17 7649
subst 8069 8063 8052 8070 8067
subst 8060 8063 8061 8068 8071
subst 8060 8061 7915 8062 8072
refl 8057
law 8074
subst 8059 8052 7915 8073 8075
+ 1 8054
= 8055 8077
refl 8053
law 8079
subst 8078 5545 5 5571 8080
subst 8056 8057 8050 8076 8081
spec 5578 7547 5579
subst 8049 8053 8050 8082 8083
subst 8049 8050 7916 8051 8084
= 7539 70
refl 403
law 8087
subst 8086 402 7556 7790 8088
subst 8046 8047 7916 8085 8089
refl 404
law 8091
subst 8045 403 7916 8090 8092
subst 8010 8011 7917 8044 8093
refl 405
law 8095
subst 8009 404 7917 8094 8096
subst 7914 7918 7549 8008 8097
refl 406
law 8099
subst 7913 405 7549 8098 8100
subst 7543 7895 7832 7912 8101
subst 7543 7832 7550 7894 8102
subst 7543 7550 408 7831 8103
gen 8104
gen 8105
gen 8106
mp 412 7537 8107
intro 8108
* 3295 5
* 7487 1
s 8111
= 8110 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
= 58 364
imp 8120 89
all 8121
spec 3617 193 889
spec 220 1 889
mp 220 8123 8124
= 113 127
imp 8126 89
all 8127
imp 8128 89
imp 635 186
imp 3429 8130
spec 7185 17 7186
spec 8131 112 8132
+ 193 5
= 8134 17
spec 421 5 889
+ 6 17
= 8137 1
+ 51 13
+ 168 5
= 1 8140
= 8140 1
+ 51 17
+ 8143 5
= 8144 1
+ 51 18
= 8146 216
refl 7038
law 8148
subst 8147 8 13 2509 8149
+ 8143 1
+ 51 25
= 8151 8152
spec 7594 5 7595
spec 8153 1 8154
subst 8145 7038 8139 8150 8155
= 8140 13
= 168 1
+ 5 51
spec 2507 51 2508
+ 17 51
= 1 8161
= 8161 1
+ 5 0
s 8164
+ 17 0
s 8166
= 8167 193
add0 5
law 8169
refl 8165
law 8171
subst 8168 8164 5 8170 8172
addS 5 0
law 8174
subst 8163 8165 6 8173 8175
refl 8159
law 8177
subst 8162 8159 6 8176 8178
subst 8158 8159 5712 8160 8179
refl 7
law 8181
subst 8157 6 5712 8180 8182
subst 8142 7592 8139 8156 8183
subst 8141 7 8139 8184 8182
+ 216 5
spec 7594 1 7595
spec 7593 5 8187
= 8137 42
= 6 1
+ 1 51
spec 15 1 889
spec 14 51 8192
= 1 8159
= 8159 1
+ 1 0
s 8196
= 8165 193
add0 1
law 8199
refl 8197
law 8201
subst 8198 8196 1 8200 8202
addS 1 0
law 8204
subst 8195 8197 193 8203 8205
refl 8191
law 8207
subst 8194 8191 193 8206 8208
subst 8190 8191 216 8193 8209
refl 8134
law 8211
subst 8189 193 216 8210 8212
subst 8138 8186 8139 8188 8213
subst 8138 8139 7 8185 8214
subst 8138 7 17 889 8215
mp 8135 8136 8216
intro 8217
mp 423 8133 8218
mp 8129 8219 889
mp 4886 8125 8220
* 748 5
s 7458
= 8222 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
* 3295 1
* 3294 3294
* 3294 8232
s 8233
= 8231 8234
imp 8235 89
all 8236
= 216 3294
imp 8238 89
all 8239
imp 8240 89
spec 346 380 889
= 216 568
imp 8243 89
all 8244
imp 8245 89
imp 229 8246
imp 5061 8247
spec 236 168 889
spec 8248 364 8249
mp 5057 8250 5093
mp 3661 8251 889
mp 8241 8242 8252
* 927 5
s 7441
= 8254 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
* 561 17
* 561 747
* 8263 8264
+ 8265 5
* 748 8266
= 8267 8223
imp 8268 89
all 8269
imp 8270 89
* 283 5
* 283 3294
* 8272 8273
+ 8274 1
spec 8260 8275 889
* 3295 8275
* 7487 8274
s 8278
= 8277 8279
spec 8269 8274 889
= 8267 1
* 3295 8274
+ 8283 8231
* 748 8265
+ 8285 8222
= 8286 1
+ 8283 8234
* 747 747
* 747 8289
s 8290
+ 8285 8291
= 8292 1
* 513 8274
s 8294
+ 8283 8295
* 3669 8265
s 8297
+ 8285 8298
= 8299 1
+ 3295 513
* 8301 8274
s 8302
+ 748 3669
* 8304 8265
s 8305
* 1 8265
s 8307
= 8306 8308
= 1 7457
= 7457 1
+ 283 168
* 8312 512
s 8313
+ 561 283
* 8315 519
s 8316
= 8317 1
+ 3294 513
s 8319
= 1 8304
+ 748 1
+ 747 1
s 8323
= 8322 8324
spec 11 3294 889
spec 8325 513 8326
refl 8301
law 8328
subst 8321 8301 8320 8327 8329
= 8317 193
* 8315 1
+ 571 288
= 8332 8333
+ 563 5
* 8335 1
+ 4302 59
= 8336 8337
all 8338
spec 80 283 889
spec 8339 168 8340
spec 8334 512 8341
refl 8314
law 8343
subst 8331 8313 8319 8342 8344
subst 8318 8320 8301 8330 8345
* 1 519
s 8347
= 7457 8348
+ 283 17
s 8350
= 1 8315
addS 283 17
law 8353
refl 8312
law 8355
subst 8352 8312 8351 8354 8356
= 563 193
+ 561 112
= 1 8359
refl 8350
law 8361
subst 8360 8350 127 889 8362
refl 561
law 8364
subst 8358 127 8350 8363 8365
subst 5724 8351 8312 8357 8366
refl 7487
law 8368
subst 8349 561 8312 8367 8369
subst 8311 8314 8301 8346 8370
subst 8310 7487 8301 8371 8369
refl 8303
law 8373
subst 8309 8301 7487 8372 8374
+ 8283 8294
s 8376
+ 8285 8297
s 8378
= 8379 193
= 1 8305
* 8304 1
* 748 1
* 3669 1
+ 8383 8384
= 8382 8385
+ 927 5
* 8387 1
* 927 1
+ 8389 59
= 8388 8390
all 8391
spec 80 3295 889
spec 8392 513 8393
spec 8386 8274 8394
refl 8302
law 8396
subst 8381 8302 8376 8395 8397
refl 8377
law 8399
subst 8380 8376 8302 8398 8400
addS 8283 8294
law 8402
subst 8300 8377 8303 8401 8403
subst 8300 8303 8279 8375 8404
+ 8285 193
= 8292 8406
= 1 8297
= 8297 1
* 168 8272
* 512 8273
* 8410 8411
* 519 8264
* 1 8413
= 8414 8290
* 283 8263
= 1 8416
= 8416 1
* 168 5
* 283 8419
* 283 17
* 561 8421
= 8422 571
refl 8420
law 8424
subst 8423 8419 512 889 8425
+ 7919 6177
+ 6201 8427
+ 5 8428
= 1 8422
= 8422 1
+ 5 6201
* 6346 8432
* 5694 6184
= 8434 1
+ 8432 8427
+ 6184 1
+ 17 7611
= 8437 8438
spec 2541 6201 2542
spec 8439 8427 8440
* 51 8432
* 112 8432
+ 8442 8443
* 51 6184
* 127 6184
+ 8445 8446
= 8447 1
+ 8432 8443
+ 6184 8446
= 8450 8437
= 8446 1
+ 6177 7919
+ 1 6202
= 7579 8454
spec 15 6177 889
spec 8455 7919 8456
* 112 6201
+ 148 8458
* 127 6179
+ 146 8460
= 8461 1
+ 6177 8458
+ 6202 8460
= 8464 7579
= 8460 1
* 5 348
* 17 6172
= 8468 70
refl 8467
law 8470
subst 8469 348 6179 6600 8471
* 6177 17
* 6202 1
* 17 6048
= 8474 8475
spec 7647 112 7648
spec 8476 17 8477
* 148 17
* 146 112
= 8480 6695
refl 8479
law 8482
subst 8481 148 6177 6936 8483
= 1 8480
* 146 1
* 127 70
= 8486 8487
spec 6911 5 6912
spec 8488 17 8489
subst 8485 8479 8458 8490 8483
subst 8466 8479 8473 8484 8491
subst 8466 8473 8467 8478 8492
subst 8466 8467 7919 8472 8493
refl 8463
law 8495
subst 8465 8458 7919 8494 8496
+ 1 8460
= 8461 8498
refl 8459
law 8500
subst 8499 148 6177 6936 8501
subst 8462 8463 8453 8497 8502
* 127 25
+ 146 6048
= 8504 8505
* 364 8
+ 6050 5709
= 8507 8508
all 8509
spec 74 112 889
spec 8510 5 8511
spec 8506 6201 8512
subst 8452 8459 8453 8503 8513
subst 8452 8453 8427 8457 8514
refl 8449
law 8516
subst 8451 8443 8427 8515 8517
+ 1 8446
= 8447 8519
= 8445 1
* 51 6201
+ 6010 8522
+ 5072 6982
= 8524 1
+ 5 8522
+ 17 6982
= 8527 25
spec 56 6201 889
refl 8526
law 8530
subst 8528 8522 6201 8529 8531
+ 1 6982
= 8524 8533
refl 8523
law 8535
subst 8534 6010 5 6996 8536
subst 8525 8526 8432 8532 8537
spec 7003 6201 7009
subst 8521 8523 8432 8538 8539
refl 8444
law 8541
subst 8520 8442 8432 8540 8542
subst 8448 8449 8436 8518 8543
spec 7104 8432 7105
subst 8435 8444 8436 8544 8545
subst 8435 8436 8429 8441 8546
* 6346 8419
* 5694 8421
= 8549 7102
= 8421 1
* 8143 5
* 6346 17
= 8553 1
+ 6010 69
+ 5072 348
= 8556 1
+ 5 69
+ 17 348
= 8559 25
refl 8558
law 8561
subst 8560 69 6201 7820 8562
= 8556 7944
refl 8555
law 8565
subst 8564 6010 5 6996 8566
subst 8557 8558 8432 8563 8567
= 7083 7086
spec 5716 17 5717
spec 8569 5 8570
subst 8554 8555 8432 8568 8571
= 8421 7547
= 283 1
spec 3229 51 3230
= 1 6554
= 6554 1
= 6559 193
add0 17
law 8579
refl 8167
law 8581
subst 8578 8166 17 8580 8582
addS 17 0
law 8584
subst 8577 8167 168 8583 8585
refl 8161
law 8587
subst 8576 8161 168 8586 8588
subst 8574 8161 8143 8575 8589
refl 8419
law 8591
subst 8573 168 8143 8590 8592
subst 8551 8552 8432 8572 8593
refl 8548
law 8595
subst 8550 8419 8432 8594 8596
* 1 8421
= 8422 8598
subst 8599 283 6346 6572 8425
subst 8431 8548 8433 8597 8600
subst 8431 8433 8429 8547 8601
subst 8430 8420 8429 8602 8425
+ 5 6177
* 8143 8604
+ 17 6202
* 6346 8606
= 8607 1
+ 6201 7919
+ 8604 8609
+ 6179 8018
+ 8606 8611
= 8612 1
+ 6177 8609
+ 5 8614
+ 6202 8611
+ 17 8616
= 8617 25
= 8616 1
+ 6201 8453
+ 6202 8018
+ 6179 8621
= 8622 7611
refl 8620
law 8624
subst 8623 8453 8427 8457 8625
+ 6202 7611
+ 6179 7579
= 8627 8628
+ 6317 8
+ 6317 1
+ 5 8631
= 8630 8632
all 8633
spec 34 6177 889
spec 8634 6201 8635
spec 8629 7919 8636
subst 8619 8620 8428 8626 8637
refl 8615
law 8639
subst 8618 8614 8428 8638 8640
+ 8606 1
+ 17 7579
= 8642 8643
spec 2541 6177 2542
spec 8644 8609 8645
subst 8613 8615 8429 8641 8646
* 51 8604
* 17 8604
+ 8648 8649
* 51 8606
* 112 8606
+ 8651 8652
= 8653 1
+ 8604 8649
+ 8606 8652
= 8656 8642
= 8652 1
+ 69 8054
* 112 6202
+ 348 8660
= 8661 1
+ 6201 8054
+ 6179 8660
= 8664 7611
= 8660 1
* 6201 112
spec 7685 112 7686
* 348 127
= 8669 6040
refl 8064
law 8671
subst 8670 69 6201 7820 8672
= 1 8669
spec 7962 112 7963
subst 8674 8064 8054 8675 8672
subst 8666 8064 8667 8673 8676
subst 8666 8667 7919 8668 8677
refl 8663
law 8679
subst 8665 8054 7919 8678 8680
+ 1 8660
= 8661 8682
refl 8659
law 8684
subst 8683 69 6201 7820 8685
subst 8662 8663 8609 8681 8686
* 112 25
+ 348 238
= 8688 8689
spec 6405 5 6406
spec 8690 6177 8691
subst 8658 8659 8609 8687 8692
refl 8655
law 8694
subst 8657 8649 8609 8693 8695
+ 1 8652
= 8653 8697
= 8651 1
+ 6010 7722
* 51 6202
+ 5072 8701
= 8702 1
+ 5 7722
+ 17 8701
= 8705 25
spec 56 6177 889
refl 8704
law 8708
subst 8706 7722 6177 8707 8709
+ 1 8701
= 8702 8711
refl 8700
law 8713
subst 8712 6010 5 6996 8714
subst 8703 8704 8604 8710 8715
spec 7003 6177 7009
subst 8699 8700 8604 8716 8717
refl 8650
law 8719
subst 8698 8648 8604 8718 8720
subst 8654 8655 8610 8696 8721
spec 8569 8604 8570
subst 8608 8650 8610 8722 8723
subst 8608 8610 8429 8647 8724
* 8143 8272
* 6346 8263
= 8727 7083
= 8263 1
* 6346 5
* 5694 17
= 8731 1
+ 6010 148
+ 5072 146
= 8734 1
+ 5 148
+ 17 146
= 8737 25
refl 8736
law 8739
subst 8738 148 6177 6936 8740
+ 1 146
= 8734 8742
refl 8733
law 8744
subst 8743 6010 5 6996 8745
subst 8735 8736 8604 8741 8746
spec 7104 5 7105
subst 8732 8733 8604 8747 8748
= 8263 7547
refl 8272
law 8751
subst 8750 283 6346 6572 8752
subst 8729 8730 8604 8749 8753
refl 8726
law 8755
subst 8728 8272 8604 8754 8756
* 1 8263
= 8416 8758
refl 8410
law 8760
subst 8759 168 8143 8590 8761
subst 8418 8726 8605 8757 8762
subst 8418 8605 8429 8725 8763
subst 8418 8429 8420 8603 8764
subst 8418 8420 3294 8426 8765
subst 8417 8410 3294 8766 8761
* 747 1
= 8768 8290
= 1 8413
= 8413 1
* 512 283
* 8772 3294
* 519 561
* 8774 747
* 1 747
= 8775 8776
* 519 1
= 8778 8347
spec 66 512 889
spec 8779 283 8780
refl 8773
law 8782
subst 8777 8772 3294 8781 8783
= 1 8775
* 8774 1
* 519 571
= 8786 8787
* 690 5
* 8789 1
* 690 59
= 8790 8791
all 8792
spec 86 512 889
spec 8793 283 8794
spec 8788 3294 8795
subst 8785 8773 8411 8796 8783
subst 8771 8773 8232 8784 8797
refl 8411
law 8799
subst 8770 8411 8232 8798 8800
refl 8233
law 8802
subst 8769 8232 8411 8801 8803
subst 8415 3294 8410 8767 8804
* 8263 1
* 3669 8806
* 8416 8778
= 8807 8808
* 5173 59
* 690 1
* 568 8811
= 8810 8812
all 8813
* 4298 59
* 2870 70
= 8815 8816
all 8817
all 8818
spec 354 168 889
spec 8819 512 8820
spec 8814 8272 8821
spec 8809 8273 8822
subst 8409 8412 8233 8805 8823
refl 8294
law 8825
subst 8408 8294 8233 8824 8826
refl 8288
law 8828
subst 8407 8233 8294 8827 8829
subst 8293 8296 8279 8405 8830
+ 8285 1
= 8286 8832
refl 8284
law 8834
subst 8833 8231 8234 889 8835
subst 8287 8288 8279 8831 8836
+ 8265 1
* 748 8838
+ 8285 8383
= 8839 8840
* 927 8
+ 8254 8389
= 8842 8843
all 8844
spec 74 3295 889
spec 8845 8274 8846
spec 8841 1 8847
subst 8282 8284 8279 8837 8848
mp 8280 8281 8849
intro 8850
mp 8271 8276 8851
intro 8852
mp 8262 889 8853
intro 8854
gen 8855
mp 8237 8253 8856
intro 8857
dne 8858
mp 8230 889 8859
intro 8860
gen 8861
mp 8122 8221 8862
intro 8863
dne 8864
mp 8119 889 8865
intro 8866
gen 8867
mp 378 889 8868
intro 8869
dne 8870
intro 8871
intro 8872
intro 8873
intro 8874
gen 8875
gen 8876
gen 8877
gen 8878
mp 401 8109 8879
intro 8880
* 6172 69
= 8882 1
* 112 83
* 112 69
* 127 8885
= 8886 1
* 112 6507
* 146 148
= 1 8889
spec 8488 70 8489
refl 350
law 8892
subst 8890 350 8888 8891 8893
= 8886 6048
= 8885 1
* 17 148
= 1 8897
= 8897 1
= 8897 70
refl 6507
law 8901
subst 8900 70 7547 7671 8902
subst 8899 8052 7915 8073 8903
subst 8898 6507 7915 8904 8902
* 17 64
= 8458 1
* 1 69
= 8467 59
refl 8908
law 8910
subst 8909 69 6201 7820 8911
* 7547 5
spec 7663 5 7664
* 70 5
= 8479 7547
refl 8915
law 8917
subst 8916 70 7547 7671 8918
= 1 8479
spec 7646 5 7676
subst 8920 8915 8906 8921 8918
subst 8907 8915 8913 8919 8922
subst 8907 8913 8908 8914 8923
subst 8907 8908 7915 8912 8924
= 8885 238
refl 83
law 8927
subst 8926 59 64 7639 8928
subst 8896 8906 7915 8925 8929
subst 8896 7915 6507 8905 8930
refl 8884
law 8932
subst 8895 83 6507 8931 8933
subst 8887 8888 350 8894 8934
spec 6910 59 6913
subst 8883 8884 350 8935 8936
gen 8937
gen 8938
gen 8939
gen 8940
mp 355 8881 8941
intro 8942
spec 337 1 889
mp 229 8944 889
* 168 1
* 17 7544
s 8947
= 8946 8948
imp 8949 89
all 8950
imp 8951 89
s 59
* 6 8953
= 8954 341
spec 8950 8953 889
s 64
* 193 8957
* 1 1
* 1 8959
s 8960
= 8958 8961
subst 895 5 193 889 1701
s 6
* 6 5
s 8965
* 8964 8966
= 8967 1
+ 8959 8960
+ 8959 8969
+ 8959 8970
+ 1 8971
+ 1 8972
+ 1 8973
+ 51 8974
+ 51 8975
* 193 193
* 193 8977
s 8978
* 6 6
* 6 8980
s 8981
= 1 8982
= 8982 1
+ 8975 51
+ 339 340
+ 339 8986
+ 339 8987
+ 5 8988
+ 5 8989
+ 5 8990
+ 51 8991
+ 8992 51
= 8993 1
+ 8974 51
+ 51 8995
+ 8991 51
+ 51 8997
= 8998 216
= 8997 1
+ 51 8973
+ 1 9001
spec 7039 8973 7041
+ 8973 51
+ 1 9004
+ 8990 51
+ 5 9006
= 9007 8
= 9006 1
+ 51 8972
+ 1 9010
spec 7039 8972 7041
+ 8972 51
+ 1 9013
+ 8989 51
+ 5 9015
= 9016 8
= 9015 1
+ 51 8971
+ 1 9019
spec 7039 8971 7041
+ 8971 51
+ 1 9022
+ 8988 51
+ 5 9024
= 9025 8
= 9024 1
+ 51 8970
+ 8959 9028
+ 339 216
+ 339 1
+ 51 9031
= 9030 9032
+ 7544 8
+ 7544 1
+ 5 9035
= 9034 9036
all 9037
spec 34 8959 889
spec 9038 51 9039
spec 9033 8970 9040
+ 8970 51
+ 8959 9042
+ 8987 51
+ 339 9044
= 9045 9031
= 9044 1
+ 51 8969
+ 8959 9048
spec 9033 8969 9040
+ 8969 51
+ 8959 9051
+ 8986 51
+ 339 9053
= 9054 9031
= 9053 1
+ 51 8960
+ 8959 9057
spec 9033 8960 9040
+ 8960 51
+ 8959 9060
+ 340 51
+ 339 9062
= 9063 9031
+ 340 1
+ 1 340
= 9065 9066
spec 15 8960 889
spec 9067 51 9068
refl 9061
law 9070
subst 9064 9060 9057 9069 9071
+ 8986 1
+ 339 9065
= 9073 9074
+ 7544 5
+ 9076 1
= 9077 9034
all 9078
spec 23 8959 889
spec 9079 8960 9080
spec 9075 51 9081
subst 9056 9061 9058 9072 9082
subst 9056 9058 9048 9059 9083
refl 9052
law 9085
subst 9055 9051 9048 9084 9086
+ 8987 1
+ 339 9073
= 9088 9089
spec 9079 8969 9080
spec 9090 51 9091
subst 9047 9052 9049 9087 9092
subst 9047 9049 9028 9050 9093
refl 9043
law 9095
subst 9046 9042 9028 9094 9096
+ 8988 1
+ 339 9088
= 9098 9099
spec 9079 8970 9080
spec 9100 51 9101
subst 9027 9043 9029 9097 9102
subst 9027 9029 9019 9041 9103
refl 9023
law 9105
subst 9026 9022 9019 9104 9106
+ 8989 1
+ 5 9098
= 9108 9109
spec 22 8971 5495
spec 9110 51 9111
subst 9018 9023 9020 9107 9112
subst 9018 9020 9010 9021 9113
refl 9014
law 9115
subst 9017 9013 9010 9114 9116
+ 8990 1
+ 5 9108
= 9118 9119
spec 22 8972 5495
spec 9120 51 9121
subst 9009 9014 9011 9117 9122
subst 9009 9011 9001 9012 9123
refl 9005
law 9125
subst 9008 9004 9001 9124 9126
+ 8991 1
+ 5 9118
= 9128 9129
spec 22 8973 5495
spec 9130 51 9131
subst 9000 9005 9002 9127 9132
subst 9000 9002 8975 9003 9133
refl 8996
law 9135
subst 8999 8995 8975 9134 9136
+ 8992 1
+ 51 9128
= 9138 9139
spec 7594 8974 7595
spec 9140 51 9141
subst 8994 8996 8976 9137 9142
s 8975
= 1 8993
+ 8975 0
s 9146
+ 8992 0
s 9148
= 9149 193
add0 8975
law 9151
refl 9147
law 9153
subst 9150 9146 8975 9152 9154
addS 8975 0
law 9156
subst 8994 9147 9144 9155 9157
refl 8985
law 9159
subst 9145 8985 9144 9158 9160
= 8982 193
= 8981 1
+ 1 8959
+ 1 9164
+ 51 9165
* 216 9166
+ 5 339
+ 5 9168
+ 51 9169
* 5712 9170
= 9171 1
+ 1 8970
+ 9166 9173
+ 5 8987
+ 9170 9175
= 9176 1
+ 9165 9173
+ 51 9178
+ 9169 9175
+ 51 9180
= 9181 216
= 9180 1
+ 9164 9173
+ 1 9184
+ 9168 9175
+ 5 9186
= 9187 8
= 9186 1
+ 8959 9173
+ 1 9190
+ 339 9175
+ 5 9192
= 9193 8
+ 339 8
+ 5 9031
= 9195 9196
spec 9038 1 9039
spec 9197 8970 9198
refl 9191
law 9200
subst 9194 9190 8972 9199 9201
+ 9168 1
= 9203 9196
spec 22 8959 5495
spec 9204 9173 9205
subst 9189 9191 8973 9202 9206
refl 9185
law 9208
subst 9188 9184 8973 9207 9209
+ 9169 1
+ 5 9203
= 9211 9212
spec 22 9164 5495
spec 9213 9173 9214
subst 9183 9185 8974 9210 9215
refl 9179
law 9217
subst 9182 9178 8974 9216 9218
+ 9170 1
+ 51 9211
= 9220 9221
spec 7594 9165 7595
spec 9222 9173 9223
subst 9177 9179 8975 9219 9224
* 51 9166
* 1 9166
+ 9226 9227
* 51 9170
* 5 9170
+ 9229 9230
= 9231 1
+ 9166 9227
+ 9170 9230
= 9234 9220
= 9230 1
* 1 9165
+ 52 9237
* 5 9169
+ 5545 9239
= 9240 1
+ 1 9237
+ 5 9239
= 9243 8
= 9239 1
* 1 9164
+ 8959 9246
* 5 9168
+ 339 9248
= 9249 9031
* 5 8
+ 339 59
= 9251 9252
spec 73 1 5599
spec 9253 8959 9254
refl 9247
law 9256
subst 9250 9246 8969 9255 9257
spec 9253 9164 9254
subst 9245 9247 8970 9258 9259
refl 9242
law 9261
subst 9244 9237 8970 9260 9262
+ 1 9239
= 9240 9264
refl 9238
law 9266
subst 9265 52 1 5607 9267
subst 9241 9242 9173 9263 9268
spec 5614 9165 5615
subst 9236 9238 9173 9269 9270
refl 9233
law 9272
subst 9235 9227 9173 9271 9273
+ 1 9230
= 9231 9275
= 9229 1
* 51 9165
+ 7719 9278
* 51 9169
+ 7719 9280
= 9281 1
+ 51 9278
+ 51 9280
= 9284 216
= 9280 1
* 51 9164
+ 55 9287
* 51 9168
+ 6010 9289
= 9290 1
+ 1 9287
+ 5 9289
= 9293 8
= 9289 1
* 51 8959
+ 55 9296
* 51 339
+ 6010 9298
= 9299 1
+ 1 9296
+ 5 9298
= 9302 8
spec 56 8959 889
refl 9301
law 9305
subst 9303 9296 8959 9304 9306
+ 1 9298
= 9299 9308
refl 9297
law 9310
subst 9309 55 1 6107 9311
subst 9300 9301 9164 9307 9312
spec 7007 1 7008
spec 7006 8959 9314
subst 9295 9297 9164 9313 9315
refl 9292
law 9317
subst 9294 9287 9164 9316 9318
+ 1 9289
= 9290 9320
refl 9288
law 9322
subst 9321 55 1 6107 9323
subst 9291 9292 9165 9319 9324
spec 7006 9164 9314
subst 9286 9288 9165 9325 9326
refl 9283
law 9328
subst 9285 9278 9165 9327 9329
+ 1 9280
= 9281 9331
refl 9279
law 9333
subst 9332 7719 51 7734 9334
subst 9282 9283 9166 9330 9335
spec 7741 9165 7742
subst 9277 9279 9166 9336 9337
refl 9228
law 9339
subst 9276 9226 9166 9338 9340
subst 9232 9233 9174 9274 9341
spec 5716 1 5717
spec 5715 9166 9343
subst 9172 9228 9174 9342 9344
subst 9172 9174 8975 9225 9345
* 216 8977
* 5712 8980
= 9348 5713
= 8980 1
* 216 216
* 5712 5712
= 9352 1
+ 216 9164
spec 7593 9164 8187
* 1 216
+ 7739 9356
* 51 5712
* 5 5712
+ 9358 9359
= 9360 1
+ 216 9356
+ 5712 9359
= 9363 7592
= 9359 1
+ 52 8959
+ 5545 339
+ 1 339
= 9367 9368
refl 9366
law 9370
subst 9369 52 1 5607 9371
spec 5614 1 5615
subst 9365 9366 9164 9372 9373
refl 9362
law 9375
subst 9364 9356 9164 9374 9376
+ 1 9359
= 9360 9378
= 9358 1
+ 7719 6010
= 9381 1
+ 51 55
+ 51 6010
= 9384 216
refl 9383
law 9386
subst 9385 55 1 6107 9387
+ 1 6010
= 9381 9389
refl 7740
law 9391
subst 9390 7719 51 7734 9392
subst 9382 9383 216 9388 9393
spec 7741 1 7742
subst 9380 7740 216 9394 9395
refl 9357
law 9397
subst 9379 7739 216 9396 9398
subst 9361 9362 9354 9377 9399
spec 5715 216 9343
subst 9353 9357 9354 9400 9401
subst 9353 9354 9166 9355 9402
* 216 193
* 5712 6
= 9405 5713
refl 9404
law 9407
subst 9406 193 216 8210 9408
* 1 6
= 8980 9410
refl 8977
law 9412
subst 9411 193 216 8210 9413
subst 9350 9404 9351 9409 9414
subst 9350 9351 9166 9403 9415
refl 9347
law 9417
subst 9349 8977 9166 9416 9418
* 1 8980
= 8981 9420
refl 8978
law 9422
subst 9421 193 216 8210 9423
subst 9163 9347 9167 9419 9424
subst 9163 9167 8975 9346 9425
refl 8979
law 9427
subst 9162 8978 8975 9426 9428
subst 8984 9144 8985 9161 9429
subst 8984 8985 8976 9143 9430
subst 8983 8979 8976 9431 9428
+ 51 216
+ 51 9164
* 9433 9434
+ 51 5712
+ 51 9168
* 9436 9437
= 9438 1
+ 1 9173
+ 51 9440
+ 9434 9441
+ 5 9175
+ 51 9443
+ 9437 9444
= 9445 1
+ 9164 9441
+ 51 9447
+ 9168 9444
+ 51 9449
= 9450 216
= 9449 1
+ 8959 9441
+ 1 9453
+ 339 9444
+ 5 9455
= 9456 8
= 9455 1
+ 8959 9440
+ 51 9459
+ 339 9443
+ 51 9461
= 9462 216
= 9461 1
spec 9197 9173 9198
subst 9464 9191 8973 9202 9465
refl 9460
law 9467
subst 9463 9459 8973 9466 9468
spec 9033 9440 9040
subst 9458 9460 9001 9469 9470
refl 9454
law 9472
subst 9457 9453 9001 9471 9473
spec 9204 9441 9205
subst 9452 9454 9002 9474 9475
subst 9452 9002 8975 9003 9476
refl 9448
law 9478
subst 9451 9447 8975 9477 9479
+ 9437 1
+ 51 9203
= 9481 9482
spec 7594 9164 7595
spec 9483 9441 9484
subst 9446 9448 8976 9480 9485
* 51 9434
* 216 9434
+ 9487 9488
* 51 9437
* 5712 9437
+ 9490 9491
= 9492 1
+ 9434 9488
+ 9437 9491
= 9495 9481
= 9491 1
+ 1 8969
+ 9434 9498
+ 5 8986
+ 9437 9500
= 9501 1
+ 9164 9498
+ 51 9503
+ 9168 9500
+ 51 9505
= 9506 216
= 9505 1
+ 8959 9498
+ 1 9509
+ 339 9500
+ 5 9511
= 9512 8
spec 9197 8969 9198
refl 9510
law 9515
subst 9513 9509 9173 9514 9516
spec 9204 9498 9205
subst 9508 9510 9440 9517 9518
refl 9504
law 9520
subst 9507 9503 9440 9519 9521
spec 9483 9498 9484
subst 9502 9504 9441 9522 9523
* 1 9434
+ 9487 9525
* 5 9437
+ 9490 9527
= 9528 1
+ 9434 9525
+ 9437 9527
= 9531 9481
= 9527 1
+ 52 9246
+ 5545 9248
= 9535 1
+ 1 9246
+ 5 9248
= 9538 8
refl 9537
law 9540
subst 9539 9246 8969 9255 9541
+ 1 9248
= 9535 9543
refl 9534
law 9545
subst 9544 52 1 5607 9546
subst 9536 9537 9498 9542 9547
spec 5614 9164 5615
subst 9533 9534 9498 9548 9549
refl 9530
law 9551
subst 9532 9525 9498 9550 9552
+ 1 9527
= 9528 9554
= 9490 1
+ 7719 9287
+ 7719 9289
= 9558 1
+ 51 9287
+ 51 9289
= 9561 216
refl 9560
law 9563
subst 9562 9287 9164 9316 9564
= 9558 9320
refl 9557
law 9567
subst 9566 7719 51 7734 9568
subst 9559 9560 9434 9565 9569
spec 7741 9164 7742
subst 9556 9557 9434 9570 9571
refl 9526
law 9573
subst 9555 9487 9434 9572 9574
subst 9529 9530 9499 9553 9575
spec 5715 9434 9343
subst 9497 9526 9499 9576 9577
subst 9497 9499 9441 9524 9578
refl 9494
law 9580
subst 9496 9488 9441 9579 9581
+ 1 9491
= 9492 9583
refl 9489
law 9585
subst 9584 9487 9434 9572 9586
subst 9493 9494 9442 9582 9587
* 9436 1
+ 55 5713
= 9589 9590
spec 5716 216 5717
spec 9591 9434 9592
subst 9439 9489 9442 9588 9593
subst 9439 9442 8976 9486 9594
* 193 1
s 9596
* 9433 9597
* 9436 8966
= 9599 9589
= 8966 1
+ 9164 51
+ 9168 51
= 9603 1
+ 51 8959
+ 1 9605
spec 7039 8959 7041
+ 8959 51
+ 1 9608
+ 339 51
+ 5 9610
= 9611 8
= 9031 9368
spec 15 8959 889
spec 9613 51 9614
refl 9609
law 9616
subst 9612 9608 9605 9615 9617
spec 9204 51 9205
subst 9604 9609 9606 9618 9619
subst 9604 9606 9434 9607 9620
s 9164
= 1 9603
+ 9164 0
s 9624
+ 9168 0
s 9626
= 9627 193
add0 9164
law 9629
refl 9625
law 9631
subst 9628 9624 9164 9630 9632
addS 9164 0
law 9634
subst 9604 9625 9622 9633 9635
refl 9602
law 9637
subst 9623 9602 9622 9636 9638
= 8966 193
= 8965 1
* 216 1
* 5712 5
= 9643 1
+ 55 8959
+ 6010 339
= 9646 9368
refl 9645
law 9648
subst 9647 55 1 6107 9649
spec 5715 1 9343
subst 9644 9645 9164 9650 9651
= 8965 64
refl 9596
law 9654
subst 9653 193 216 8210 9655
subst 9641 9642 9164 9652 9656
refl 9597
law 9658
subst 9640 9596 9164 9657 9659
subst 9601 9622 9602 9639 9660
subst 9601 9602 9434 9621 9661
refl 9598
law 9663
subst 9600 9597 9434 9662 9664
* 1 8966
= 8967 9666
s 193
= 8964 1
+ 216 51
+ 5712 51
= 9671 1
+ 51 8191
+ 51 8159
= 9674 216
refl 9673
law 9676
subst 9675 8191 216 8193 9677
spec 7593 51 8187
subst 9672 9673 9433 9678 9679
s 216
= 1 9671
+ 216 0
s 9683
+ 5712 0
s 9685
= 9686 193
add0 216
law 9688
refl 9684
law 9690
subst 9687 9683 216 9689 9691
addS 216 0
law 9693
subst 9672 9684 9681 9692 9694
refl 9670
law 9696
subst 9682 9670 9681 9695 9697
= 8964 193
refl 9668
law 9700
subst 9699 193 216 8210 9701
subst 9669 9681 9670 9698 9702
subst 9669 9670 9433 9680 9703
* 9668 9597
refl 9705
law 9706
subst 9667 9668 9433 9704 9707
subst 8968 9598 9435 9665 9708
subst 8968 9435 8976 9595 9709
subst 8968 8976 8979 9432 9710
subst 8962 193 5 8963 9711
mp 8955 8956 9712
intro 9713
mp 8952 889 9714
intro 9715
gen 9716
mp 196 8945 9717
intro 9718
dne 9719
intro 9720
gen 9721
mp 347 8943 9722
intro 9723
spec 198 1 889
= 0 1
imp 9726 89
imp 229 9727
spec 189 0 889
spec 9728 1 9729
mp 229 9730 889
subst 1830 1 0 889 1903
mp 9726 9731 9732
intro 9733
mp 192 9725 9734
intro 9735
gen 9736
mp 338 9724 9737
intro 9738
imp 316 89
all 9740
= 4107 17
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 616 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
* 193 5
spec 300 9752 889
spec 9751 17 9753
imp 624 89
all 9755
imp 9756 89
spec 9755 1 889
imp 4114 624
* 381 1
+ 9760 5
= 9761 512
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
imp 3074 9766
imp 9767 89
imp 9768 3482
all 9769
= 309 519
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 307 9775
imp 9776 89
= 519 318
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
imp 307 9782
imp 9783 89
imp 9777 9784
all 9785
all 9786
spec 329 112 889
spec 9787 17 9788
spec 9770 5 9789
spec 9759 1 9790
mp 316 9791 889
mp 325 9758 9792
intro 9793
mp 9757 889 9794
intro 9795
gen 9796
mp 9741 9754 9797
intro 9798
dne 9799
gen 9800
gen 9801
gen 9802
mp 336 9739 9803
intro 9804
mp 315 889 4237
intro 9806
dne 9807
mp 307 889 9808
mp 313 889 889
intro 9810
intro 9811
mp 315 889 9812
intro 9813
dne 9814
spec 464 1 889
= 1 4250
subst 9817 309 127 889 4261
subst 1826 309 318 4262 9818
mp 319 9816 9819
intro 9820
mp 466 889 9821
intro 9822
gen 9823
mp 312 9815 9824
intro 9825
dne 9826
mp 322 9809 9827
intro 9828
intro 9829
gen 9830
gen 9831
gen 9832
gen 9833
mp 330 9805 9834
intro 9835
= 289 168
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 287 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 299 9846
all 9847
= 7 168
imp 9849 89
all 9850
imp 9851 89
+ 8946 5
= 9853 0
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 9852 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
ind 299
+ 58 0
= 9865 0
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 220 9870
imp 9871 89
spec 9861 0 889
mp 220 889 8124
* 193 0
+ 9875 0
= 9876 0
spec 9867 0 889
* 6 0
+ 9879 0
= 9880 1
mul0 193
law 9882
add0 9875
law 9884
subst 9881 9875 0 9883 9885
mp 9877 9878 9886
intro 9887
mp 9869 9874 9888
intro 9889
mp 9872 9873 9890
intro 9891
mp 9863 9864 9892
+ 571 5
= 9894 283
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
imp 7208 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
mp 293 889 889
intro 9905
intro 9906
mp 295 889 9907
intro 9908
dne 9909
+ 4302 5
= 9911 561
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 7303 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
= 6 283
imp 9922 89
s 168
+ 9924 1
= 9925 561
imp 9926 89
all 9927
imp 9928 89
+ 571 168
= 9930 283
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 9929 9935
imp 9936 89
spec 9919 6 889
imp 8158 89
+ 1753 1
= 9940 5
imp 9941 89
all 9942
imp 9943 89
imp 9939 9944
imp 3507 9945
spec 210 6 889
spec 9946 283 9947
mp 3450 9948 889
mp 9923 9949 889
mp 9929 889 9950
+ 288 6
= 9952 168
spec 9932 1 889
+ 568 168
= 9955 1
s 289
s 4284
= 9958 193
refl 9957
law 9960
subst 9959 289 17 889 9961
addS 288 5
law 9963
subst 9956 9957 168 9962 9964
mp 9953 9954 9965
intro 9966
mp 9934 9951 9967
intro 9968
mp 9937 9938 9969
intro 9970
mp 9921 889 9971
intro 9972
+ 571 0
= 9974 283
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 5061 9979
imp 9980 89
spec 9919 0 889
spec 220 112 889
mp 5061 889 9983
* 283 193
+ 9985 0
= 9986 168
spec 9976 193 889
+ 4733 0
= 9989 1
+ 288 283
= 4573 1
+ 64 1
+ 64 168
= 9993 9994
= 1 561
= 1 168
refl 6
law 9998
subst 9997 6 283 889 9999
refl 283
law 10001
subst 9996 283 6 10000 10002
+ 58 6
refl 10004
law 10005
subst 9995 6 283 10003 10006
subst 9992 9952 168 9965 10007
mulS 283 1
law 10009
add0 9985
law 10011
subst 9990 9985 9991 10010 10012
subst 9990 9991 168 10008 10013
mp 9987 9988 10014
intro 10015
mp 9978 9984 10016
intro 10017
mp 9981 9982 10018
intro 10019
mp 9921 889 10020
intro 10021
mp 9923 9973 10022
intro 10023
dne 10024
mp 9921 889 10025
intro 10026
gen 10027
mp 292 9910 10028
intro 10029
dne 10030
intro 10031
mp 295 889 4462
intro 10033
dne 10034
mp 287 10032 10035
mp 9904 889 10036
intro 10037
gen 10038
mp 298 889 10039
intro 10040
dne 10041
intro 10042
gen 10043
mp 9848 9893 10044
gen 10045
mp 301 9836 10046
intro 10047
= 8 283
imp 10049 89
all 10050
imp 10051 89
imp 10052 268
imp 229 10053
all 10054
imp 10055 272
imp 10056 89
imp 10057 89
imp 229 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 280 10063
all 10064
= 8 0
imp 10066 89
all 10067
imp 10068 89
imp 10069 268
imp 229 10070
all 10071
imp 10072 200
imp 10073 89
imp 10074 89
imp 229 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
ind 280
= 59 168
imp 10082 89
all 10083
imp 10084 89
imp 10069 10085
imp 229 10086
all 10087
imp 102 89
imp 10088 10089
imp 10090 89
imp 10091 89
imp 220 10092
imp 10093 89
spec 10078 193 889
= 216 0
imp 10096 89
all 10097
imp 10098 89
spec 181 0 889
imp 108 229
imp 225 10101
all 10102
spec 125 51 889
spec 10103 1 10104
spec 10102 0 10105
mp 229 10106 889
mp 10069 10107 889
mp 10099 10100 10108
intro 10109
dne 10110
intro 10111
intro 10112
gen 10113
mp 10088 889 10114
mp 102 10115 4089
intro 10116
mp 10091 9874 10117
intro 10118
mp 10094 10095 10119
intro 10120
mp 10080 10081 10121
= 8 561
imp 10123 89
all 10124
imp 10125 89
imp 10126 268
imp 229 10127
all 10128
imp 635 89
imp 10129 10130
imp 10131 89
imp 10132 89
imp 229 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
* 5 168
= 216 10139
imp 10140 89
all 10141
imp 10142 89
* 17 283
= 59 10144
imp 10145 89
all 10146
imp 10147 89
imp 10052 10148
imp 229 10149
all 10150
= 113 10139
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 10151 10156
imp 10157 89
imp 10158 89
imp 10143 10159
imp 10160 89
spec 10136 9410 889
= 216 168
imp 10163 89
all 10164
imp 10165 89
spec 236 1 889
spec 235 6 10167
mp 229 10168 889
spec 220 5 889
mp 10166 10169 10170
mp 10143 889 10171
imp 9997 89
= 70 112
imp 10174 89
all 10175
imp 10176 89
= 70 148
imp 10178 89
all 10179
imp 10180 89
imp 10177 10181
spec 249 1 889
spec 248 5 10183
spec 10182 168 10184
imp 363 416
imp 229 10186
spec 10187 1 889
mp 229 10188 889
spec 251 17 7422
spec 209 168 4840
mp 10052 10191 889
mp 10173 10192 889
mp 287 10190 10193
mp 264 10189 10194
mp 268 10185 10195
mp 10148 889 10196
intro 10197
= 64 10139
spec 10146 5 889
= 7547 10144
subst 1830 1 168 889 1903
* 1 283
= 288 10203
spec 66 168 889
spec 10204 5 10205
subst 10201 168 1 10202 10206
mp 10199 10200 10207
intro 10208
mp 10148 889 10209
intro 10210
mp 10173 10198 10211
intro 10212
dne 10213
intro 10214
intro 10215
gen 10216
mp 10151 889 10217
= 8 10139
imp 10219 89
all 10220
imp 10221 89
spec 3221 1 3222
spec 5005 9410 10223
mp 121 10224 889
spec 259 1 889
spec 258 6 10226
mp 10166 10227 10170
mp 10222 10225 10228
mp 10155 10218 10229
intro 10230
mp 10158 10172 10231
intro 10232
mp 10161 10162 10233
intro 10234
intro 10235
mp 121 889 889
intro 10237
intro 10238
mp 273 889 10239
intro 10240
dne 10241
mp 121 10236 10242
intro 10243
mp 271 889 889
intro 10245
intro 10246
mp 273 889 10247
intro 10248
dne 10249
mp 271 10244 10250
intro 10251
mp 274 889 889
intro 10253
intro 10254
mp 276 889 10255
intro 10256
dne 10257
mp 274 10252 10258
intro 10259
mp 276 889 3407
intro 10261
dne 10262
mp 229 10260 10263
intro 10264
mp 277 10265 889
mp 10138 889 10266
intro 10267
gen 10268
mp 279 889 10269
intro 10270
dne 10271
intro 10272
gen 10273
mp 10065 10122 10274
gen 10275
mp 282 10048 10276
intro 10277
+ 5548 1
= 10279 69
imp 10280 89
all 10281
imp 10282 89
= 25 5548
imp 10284 89
all 10285
imp 10286 89
= 113 6391
imp 10288 89
all 10289
imp 10290 89
+ 6391 1
= 10292 5
imp 10293 89
all 10294
imp 10295 89
imp 10296 121
imp 10291 10297
spec 5006 5545 5007
spec 10298 59 10299
= 5 5545
spec 4847 5545 4848
= 1 5548
refl 5545
law 10304
subst 10303 5545 5 5571 10305
mp 10301 10302 10306
mp 10287 10300 10307
= 10292 148
imp 10309 89
all 10310
imp 10311 89
imp 229 10312
imp 7234 10313
= 147 6402
imp 10315 89
all 10316
imp 10317 89
imp 108 10318
imp 1740 10319
all 10320
= 1724 112
imp 10322 89
all 10323
imp 10324 89
* 364 17
+ 10326 1
= 10327 148
imp 10328 89
all 10329
imp 10330 89
imp 108 10331
imp 10325 10332
all 10333
all 10334
spec 157 5 889
spec 10335 5 10336
spec 10321 51 10337
spec 10314 1 10338
mp 3442 10339 3444
mp 229 10340 889
mp 10283 10308 10341
intro 10342
gen 10343
gen 10344
mp 260 10278 10345
intro 10346
+ 8161 1
= 10348 8159
imp 10349 89
all 10350
imp 10351 89
= 6269 18
imp 10353 89
all 10354
imp 10355 89
imp 10356 5003
all 10357
spec 166 5 889
spec 10358 1 10359
spec 164 51 10360
= 169 8159
imp 10362 89
all 10363
imp 10364 89
= 10348 168
imp 10366 89
all 10367
imp 10368 89
+ 6554 1
= 10370 283
imp 10371 89
all 10372
imp 10373 89
= 10370 5
imp 10375 89
all 10376
imp 10377 89
imp 3507 10378
imp 10374 10379
+ 5725 1
= 10381 17
imp 10382 89
all 10383
imp 10384 89
= 10381 5
imp 10386 89
all 10387
imp 10388 89
imp 108 10389
imp 10385 10390
all 10391
spec 125 8159 889
spec 10392 6 10393
spec 10380 8191 10394
= 8159 6
imp 8163 10378
spec 110 8159 889
spec 10397 6 10398
subst 9997 6 5712 8180 9999
subst 8163 5712 6 10400 8160
mp 10396 10399 10401
mp 10369 10395 10402
= 7 8159
imp 10404 89
all 10405
imp 10406 89
= 665 168
imp 10408 89
all 10409
imp 10410 89
imp 186 3507
imp 10411 10412
spec 3520 193 3521
spec 10413 8191 10414
mp 173 10415 889
= 193 8191
imp 8190 186
spec 110 193 889
spec 10418 8191 10419
subst 8194 8191 216 8193 8208
subst 8190 216 8191 10421 8210
mp 10417 10420 10422
mp 10407 10416 10423
mp 10365 10403 10424
mp 10352 10361 10425
intro 10426
gen 10427
gen 10428
mp 253 10347 10429
intro 10430
= 6048 348
imp 10432 89
all 10433
imp 10434 89
* 112 64
= 10436 69
spec 10433 64 889
* 127 6201
= 10439 1
* 238 5
* 6402 17
= 10442 7547
refl 10441
law 10444
subst 10443 238 17 889 10445
= 1 10442
spec 6911 1 6912
spec 6437 5 10448
subst 10447 10441 10436 10449 10445
subst 10440 10441 69 10446 10450
mp 10437 10438 10451
intro 10452
mp 10435 889 10453
intro 10454
gen 10455
mp 241 889 10456
intro 10457
dne 10458
intro 10459
gen 10460
gen 10461
gen 10462
mp 250 10431 10463
intro 10464
+ 7719 1
= 10466 69
imp 10467 89
all 10468
imp 10469 89
= 216 7719
imp 10471 89
all 10472
imp 10473 89
= 10466 5
imp 10475 89
all 10476
imp 10477 89
imp 10478 229
imp 10474 10479
spec 10103 7719 10104
spec 10480 59 10481
= 51 7719
= 51 1
imp 10484 229
spec 110 51 889
spec 10485 7719 10486
= 1 7719
refl 7719
law 10489
subst 10488 7719 51 7734 10490
mp 10483 10487 10491
mp 10474 10482 10492
= 10466 148
imp 10494 89
all 10495
imp 10496 89
imp 229 10497
imp 493 10498
= 5073 6402
imp 10500 89
all 10501
imp 10502 89
imp 108 10503
imp 359 10504
all 10505
spec 5088 5 5089
spec 10506 51 10507
spec 10499 1 10508
mp 225 10509 889
mp 229 10510 889
mp 10470 10493 10511
intro 10512
intro 10513
gen 10514
gen 10515
mp 237 10465 10516
intro 10517
imp 97 220
spec 175 0 889
spec 10519 1 10520
mp 97 10521 7190
gen 10522
mp 221 10518 10523
intro 10524
spec 3520 1 3521
spec 7184 5 10526
spec 3884 1 3885
mp 108 10528 889
mp 187 10529 889
mp 186 10527 10530
mp 204 10531 889
mp 3498 3499 10532
intro 10533
dne 10534
intro 10535
intro 10536
gen 10537
gen 10538
mp 215 10525 10539
intro 10540
mp 192 9725 889
= 562 112
imp 10543 89
all 10544
imp 10545 89
spec 10544 1 889
+ 561 5
= 10548 1
= 1 133
refl 135
law 10551
subst 10550 135 17 889 10552
subst 2555 17 135 10553 2664
= 10548 128
+ 51 3228
+ 112 193
+ 127 6
= 1 10558
= 10558 1
+ 112 216
+ 127 5712
= 10562 1
+ 51 113
+ 51 2180
= 10565 216
spec 5940 1 5941
refl 10564
law 10568
subst 10566 113 3228 10567 10569
+ 127 216
+ 51 128
= 10571 10572
spec 5952 51 5953
spec 10573 1 10574
subst 10563 10564 10556 10570 10575
= 10558 128
refl 10557
law 10578
subst 10577 193 216 8210 10579
subst 10560 10561 10556 10576 10580
subst 10559 10557 10556 10581 10579
+ 6346 1
+ 5694 5
= 10584 1
+ 5694 1
= 10586 10572
spec 7594 112 7595
spec 10587 1 10588
subst 10585 10564 10556 10570 10589
= 10548 13
refl 665
law 10592
subst 10591 283 6346 6572 10593
subst 10549 10583 10556 10590 10594
subst 10549 10556 10557 10582 10595
subst 10555 193 5 8963 10596
subst 10549 135 17 10554 10597
mp 7179 10547 10598
intro 10599
mp 10546 889 10600
intro 10601
gen 10602
mp 196 10542 10603
intro 10604
dne 10605
mp 7182 889 10606
intro 10607
= 112 1
= 112 113
= 1 6558
refl 8166
law 10612
subst 10611 8166 17 8580 10613
subst 10610 0 1 9732 10614
subst 10609 25 5 889 10615
mp 37 889 10616
intro 10617
dne 10618
mp 7182 889 10619
intro 10620
mp 192 10608 10621
intro 10622
dne 10623
mp 7182 889 10624
intro 10625
gen 10626
mp 107 889 10627
intro 10628
dne 10629
intro 10630
intro 10631
gen 10632
gen 10633
mp 211 10541 10634
intro 10635
imp 186 89
= 8 168
imp 10638 89
all 10639
imp 10640 89
imp 10637 10641
all 10642
imp 206 10643
all 10644
imp 97 89
imp 10646 10069
all 10647
ind 206
mp 97 889 7190
intro 10650
dne 10651
intro 10652
gen 10653
mp 10648 10649 10654
= 25 283
imp 10656 89
all 10657
imp 10658 89
spec 175 1 889
spec 174 17 10660
imp 10130 363
spec 10662 1 889
= 562 6
imp 10664 89
all 10665
imp 10666 89
imp 635 10667
spec 175 17 889
spec 10668 1 10669
mp 121 10670 889
subst 3517 193 5 8963 10671
mp 7182 889 10672
intro 10673
mp 272 10663 10674
mp 264 10661 10675
subst 10126 193 5 8963 10676
mp 10659 889 10677
intro 10678
gen 10679
mp 196 10542 10680
intro 10681
dne 10682
mp 10641 889 10683
intro 10684
spec 97 6 889
subst 10052 0 1 9732 10686
mp 10641 889 10687
intro 10688
mp 192 10685 10689
intro 10690
dne 10691
intro 10692
gen 10693
intro 10694
gen 10695
mp 10645 10655 10696
mp 207 10636 10697
intro 10698
= 193 0
imp 10700 89
= 6 193
imp 10702 89
all 10703
imp 10704 89
imp 10701 10705
imp 198 10706
all 10707
= 0 0
imp 10709 89
= 0 193
imp 10711 89
all 10712
imp 10713 89
imp 10710 10714
ind 198
refl 0
law 10717
mp 10709 889 10718
intro 10719
dne 10720
intro 10721
mp 10715 10716 10722
= 193 193
spec 10703 1 889
refl 193
law 10726
mp 10724 10725 10727
intro 10728
intro 10729
intro 10730
gen 10731
mp 10708 10723 10732
mp 199 10699 10733
intro 10734
mp 186 10527 889
spec 110 1 889
spec 109 5 10737
subst 895 5 1 889 1701
mp 1830 10738 10739
mp 204 10736 10740
mp 3498 3499 10741
intro 10742
intro 10743
gen 10744
gen 10745
mp 190 10735 10746
intro 10747
nz 1
law 10749
+ 5 193
= 10751 8164
+ 1 6
= 10753 8196
= 6 0
imp 10754 10755
+ 1 168
= 10757 13
= 168 5
imp 10758 10759
all 10760
spec 46 193 889
spec 10761 0 10762
spec 10756 5 10763
+ 17 6
= 10765 1
= 1 8166
refl 8164
law 10768
subst 10767 8164 5 8170 10769
subst 8142 5 8164 10770 889
+ 17 5712
= 10772 1
+ 17 216
= 10774 8152
spec 2524 51 2525
spec 10775 1 10776
subst 10773 7038 8139 8150 10777
= 10765 25
refl 10751
law 10780
subst 10779 193 216 8210 10781
subst 10766 7037 8139 10778 10782
subst 10766 8139 7 8185 10783
subst 10766 7 8164 10771 10784
mp 10752 10764 10785
mp 10700 10750 10786
mp 89 889 10787
intro 10788
gen 10789
mp 179 889 10790
intro 10791
dne 10792
intro 10793
gen 10794
mp 182 10748 10795
intro 10796
spec 10409 1 889
+ 283 5
= 10799 193
= 1 135
refl 25
law 10802
subst 10801 25 5 889 10803
subst 895 5 25 10804 1701
= 10799 1
+ 51 42
s 25
= 1 814
= 814 1
+ 42 51
+ 5 112
+ 10812 51
= 10813 1
+ 1 8143
spec 7039 17 7041
+ 1 8161
+ 5 6554
= 10818 8
refl 10817
law 10820
subst 10819 8161 8143 8575 10821
+ 10812 1
= 10823 2522
spec 22 17 5495
spec 10824 51 10825
subst 10814 10817 10815 10822 10826
subst 10814 10815 10807 10816 10827
s 42
= 1 10813
+ 42 0
s 10831
+ 10812 0
s 10833
= 10834 193
add0 42
law 10836
refl 10832
law 10838
subst 10835 10831 42 10837 10839
addS 42 0
law 10841
subst 10814 10832 10829 10840 10842
refl 10811
law 10844
subst 10830 10811 10829 10843 10845
= 814 193
spec 3229 1 3230
refl 10808
law 10849
subst 10847 25 42 10848 10850
subst 10810 10829 10811 10846 10851
subst 10810 10811 10807 10828 10852
subst 10809 10808 10807 10853 10850
+ 6346 5
= 10855 1
+ 51 135
= 10857 216
refl 8152
law 10859
subst 10858 25 42 10848 10860
= 10583 10564
spec 7594 17 7595
spec 10862 1 10863
subst 10856 8152 10807 10861 10864
= 10799 13
refl 169
law 10867
subst 10866 168 8143 8590 10868
subst 10806 8151 10807 10865 10869
subst 10806 10807 10808 10854 10870
subst 10800 25 5 10805 10871
mp 170 10798 10872
intro 10873
mp 10411 889 10874
intro 10875
gen 10876
mp 107 889 10877
intro 10878
dne 10879
intro 10880
gen 10881
gen 10882
mp 176 10797 10883
intro 10884
spec 130 1 889
+ 113 5
= 10887 18
= 6269 113
= 2180 112
imp 10889 10890
= 2840 8
= 2839 5
imp 10892 10893
all 10894
spec 40 113 889
spec 10895 17 10896
spec 10891 5 10897
+ 2180 17
= 10899 1
+ 1 10812
+ 133 5
= 1 10902
= 10902 1
+ 17 127
+ 10905 5
= 10906 1
+ 5 3228
spec 32 112 2526
+ 17 2180
= 10910 25
refl 2522
law 10912
subst 10911 113 3228 10567 10913
+ 10905 1
+ 17 128
= 10915 10916
spec 2541 112 2542
spec 10917 1 10918
subst 10907 2522 10908 10914 10919
subst 10907 10908 10901 10909 10920
= 10902 13
spec 5940 5 5941
refl 159
law 10924
subst 10922 135 10812 10923 10925
subst 10904 10823 10901 10921 10926
subst 10903 159 10901 10927 10925
+ 3228 5
+ 5 127
+ 10930 17
= 10931 1
+ 1 135
+ 5 133
= 10934 8
refl 10933
law 10936
subst 10935 135 10812 10923 10937
+ 10930 1
= 10939 5961
spec 22 112 5495
spec 10940 5 10941
subst 10932 10933 10901 10938 10942
= 10899 42
refl 10887
law 10945
subst 10944 113 3228 10567 10946
subst 10900 10929 10901 10943 10947
subst 10900 10901 159 10928 10948
subst 10900 159 18 889 10949
mp 10888 10898 10950
mp 114 10886 10951
intro 10952
mp 132 889 10953
intro 10954
gen 10955
mp 162 889 10956
intro 10957
dne 10958
intro 10959
gen 10960
gen 10961
gen 10962
mp 167 10885 10963
intro 10964
* 364 112
+ 10966 1
= 10967 146
imp 10968 89
all 10969
imp 10970 89
* 512 127
+ 10972 1
= 10973 10966
imp 10974 89
all 10975
imp 10976 89
+ 6177 6048
+ 10966 10978
= 10979 146
spec 10975 10978 889
+ 6202 64
+ 10972 10982
= 10983 6695
= 1 5339
refl 475
law 10986
subst 10985 475 127 889 10987
subst 4252 127 475 10988 4254
* 5339 5
+ 6202 10990
+ 10972 10991
* 5339 1
= 10992 10993
= 1 2180
refl 113
law 10996
subst 10995 113 17 889 10997
subst 2555 17 113 10998 2664
= 10992 1
+ 6177 6317
+ 5380 11001
+ 64 11002
* 475 113
* 5339 2180
= 1 11005
= 11005 1
+ 5 364
* 11008 3228
+ 17 512
* 11010 10930
= 11011 1
+ 64 6177
+ 5380 6317
+ 11013 11014
+ 6201 6202
* 127 512
+ 5399 11017
+ 11016 11018
= 11019 1
+ 6177 11014
+ 64 11021
+ 6202 11018
+ 6201 11023
= 11024 6220
+ 6202 5426
+ 5399 7579
= 11026 11027
spec 8634 5380 8635
spec 11028 6317 11029
refl 11022
law 11031
subst 11025 11021 11002 11030 11032
+ 11016 1
+ 6201 7579
= 11034 11035
spec 6337 6177 6338
spec 11036 11014 11037
subst 11020 11022 11003 11033 11038
* 5 3228
* 364 3228
+ 11040 11041
* 17 10930
* 512 10930
+ 11043 11044
= 11045 1
+ 11013 11041
+ 11016 11044
= 11048 11034
= 11044 1
+ 5709 10966
+ 6021 10972
= 11052 1
+ 5380 10966
+ 5399 10972
= 11055 5426
spec 6028 112 6029
refl 11054
law 11058
subst 11056 10966 6317 11057 11059
+ 1 10972
= 11052 11061
refl 11051
law 11063
subst 11062 5709 5380 6030 11064
subst 11053 11054 11014 11060 11065
* 512 8
+ 6021 6027
= 11067 11068
* 519 8
* 519 5
+ 11071 8778
= 11070 11072
all 11073
spec 74 364 889
spec 11074 1 11075
spec 11069 112 11076
subst 11050 11051 11014 11066 11077
refl 11047
law 11079
subst 11049 11041 11014 11078 11080
+ 1 11044
= 11045 11082
= 11043 1
+ 59 6177
+ 69 6202
= 11086 8454
refl 11085
law 11088
subst 11087 59 64 7639 11089
spec 5562 1 5563
spec 72 112 11091
subst 11084 11085 11013 11090 11092
refl 11042
law 11094
subst 11083 11040 11013 11093 11095
subst 11046 11047 11015 11081 11096
* 11010 1
+ 70 6027
= 11098 11099
* 135 1
+ 238 59
= 11101 11102
all 11103
spec 80 5 889
spec 11104 364 11105
spec 11100 3228 11106
subst 11012 11042 11015 11097 11107
subst 11012 11015 11003 11039 11108
* 11008 113
* 11010 2180
= 11111 11098
refl 11110
law 11113
subst 11112 113 3228 10567 11114
* 1 2180
= 11005 11116
spec 5656 5 5657
refl 11004
law 11119
subst 11117 475 11008 11118 11120
subst 11007 11110 11009 11115 11121
subst 11007 11009 11003 11109 11122
subst 11006 11004 11003 11123 11120
+ 5380 6177
+ 64 11125
+ 6317 11126
+ 5399 6202
+ 6201 11128
+ 11017 11129
= 11130 1
+ 6317 11125
+ 64 11132
+ 11017 11128
+ 6201 11134
= 11135 6220
= 11134 1
+ 6317 6177
+ 5380 11138
+ 11017 6202
+ 5399 11140
= 11141 5426
+ 11017 1
+ 1 11017
= 11143 11144
spec 15 6317 889
spec 11145 6177 11146
refl 11139
law 11148
subst 11142 11138 11001 11147 11149
+ 11017 5426
+ 5399 11143
= 11151 11152
* 364 519
+ 11154 8
+ 11154 1
+ 5 11156
= 11155 11157
all 11158
spec 34 6317 889
spec 11159 5380 11160
spec 11153 6177 11161
subst 11137 11139 11002 11150 11162
refl 11133
law 11164
subst 11136 11132 11002 11163 11165
+ 11017 6220
+ 6201 11143
= 11167 11168
spec 11159 64 11160
spec 11169 11125 11170
subst 11131 11133 11003 11166 11171
* 475 1
+ 6177 11173
+ 6317 11174
+ 11017 10991
= 11176 11143
= 10991 1
+ 64 5380
+ 6177 11179
+ 6201 5399
+ 6202 11181
= 11182 1
+ 6177 5380
+ 64 11184
+ 6202 5399
+ 6201 11186
= 11187 6220
spec 8455 5380 8456
refl 11185
law 11190
subst 11188 11184 11125 11189 11191
+ 6202 6220
= 11193 11035
spec 8634 64 8635
spec 11194 5380 11195
subst 11183 11185 11126 11192 11196
= 10991 7579
= 10990 1
* 11008 1
* 11010 5
= 11201 1
+ 59 5709
+ 69 6021
= 11204 1
+ 64 5709
+ 6201 6021
= 11207 6220
refl 11206
law 11209
subst 11208 5709 5380 6030 11210
= 11204 6034
refl 11203
law 11213
subst 11212 59 64 7639 11214
subst 11205 11206 11179 11211 11215
spec 11100 1 11106
subst 11202 11203 11179 11216 11217
= 10990 64
refl 11173
law 11220
subst 11219 475 11008 11118 11221
subst 11199 11200 11179 11218 11222
refl 11174
law 11224
subst 11198 11173 11179 11223 11225
subst 11178 11180 11126 11197 11226
refl 11175
law 11228
subst 11177 11174 11126 11227 11229
+ 1 10991
= 10992 11231
+ 10966 11174
refl 11233
law 11234
subst 11232 10966 6317 11057 11235
subst 11000 11175 11127 11230 11236
subst 11000 11127 11003 11172 11237
subst 11000 11003 11004 11124 11238
subst 10994 113 17 10999 11239
subst 10984 475 127 10989 11240
mp 10980 10981 11241
intro 11242
mp 10977 889 11243
intro 11244
gen 11245
mp 116 889 11246
intro 11247
dne 11248
mp 10971 889 11249
intro 11250
gen 11251
mp 131 889 11252
intro 11253
dne 11254
intro 11255
intro 11256
gen 11257
gen 11258
gen 11259
gen 11260
mp 158 10965 11261
intro 11262
+ 364 112
+ 11264 1
= 11265 133
imp 11266 89
all 11267
imp 11268 89
+ 512 127
+ 11270 1
= 11271 11264
imp 11272 89
all 11273
imp 11274 89
+ 11264 8
= 11276 133
spec 11273 8 889
+ 11270 18
= 11279 3228
+ 5339 1
= 11279 11281
= 11279 1
+ 112 364
+ 5 11284
+ 1 11285
+ 475 113
+ 5339 2180
= 1 11288
= 11288 1
+ 11008 3228
+ 11010 10930
= 11292 1
+ 1 11284
+ 5 11294
spec 32 11284 2526
+ 364 3228
+ 5 11297
+ 512 10930
+ 17 11299
= 11300 25
= 11299 1
+ 1 11264
+ 5 11270
= 11304 8
spec 5656 112 5657
refl 11303
law 11307
subst 11305 11264 11284 11306 11308
+ 512 8
+ 5 2617
= 11310 11311
+ 519 8
+ 5 2626
= 11313 11314
all 11315
spec 34 364 889
spec 11316 1 11317
spec 11312 112 11318
subst 11302 11303 11294 11309 11319
refl 11298
law 11321
subst 11301 11297 11294 11320 11322
+ 11010 1
+ 17 2617
= 11324 11325
spec 2541 364 2542
spec 11326 3228 11327
subst 11293 11298 11295 11323 11328
subst 11293 11295 11286 11296 11329
+ 11008 113
+ 11010 2180
= 11332 11324
refl 11331
law 11334
subst 11333 113 3228 10567 11335
+ 1 2180
= 11288 11337
refl 11287
law 11339
subst 11338 475 11008 11118 11340
subst 11290 11331 11291 11336 11341
subst 11290 11291 11286 11330 11342
subst 11289 11287 11286 11343 11340
+ 11284 13
+ 127 512
+ 11346 2481
= 11347 1
+ 1 11008
+ 112 11349
+ 5 11010
+ 127 11351
= 11352 1
+ 112 11008
+ 1 11354
+ 127 11010
+ 5 11356
= 11357 8
+ 127 25
= 11359 10916
spec 5952 5 5953
spec 11360 364 11361
refl 11355
law 11363
subst 11358 11354 11285 11362 11364
spec 5962 11008 5963
subst 11353 11355 11286 11365 11366
+ 364 13
+ 112 11368
+ 512 2481
+ 127 11370
= 11371 128
= 11370 1
+ 1 475
+ 5 5339
= 11375 8
refl 11374
law 11377
subst 11376 475 11008 11118 11378
spec 11312 5 11318
subst 11373 11374 11349 11379 11380
refl 11369
law 11382
subst 11372 11368 11349 11381 11383
+ 11346 1
+ 127 2617
= 11385 11386
+ 475 1
= 11388 5949
all 11389
spec 23 112 889
spec 11390 364 11391
spec 11387 13 11392
subst 11348 11369 11350 11384 11393
subst 11348 11350 11286 11367 11394
+ 11284 8
+ 11346 18
= 11397 11385
refl 11396
law 11399
subst 11398 8 13 2509 11400
+ 1 18
= 11279 11402
refl 11276
law 11404
subst 11403 11264 11284 11306 11405
subst 11283 11396 11345 11401 11406
subst 11283 11345 11286 11395 11407
subst 11283 11286 11287 11344 11408
subst 11282 113 17 10999 11409
subst 11280 475 127 10989 11410
mp 11277 11278 11411
intro 11412
mp 11275 889 11413
intro 11414
gen 11415
mp 116 889 11416
intro 11417
dne 11418
mp 11269 889 11419
intro 11420
gen 11421
mp 131 889 11422
intro 11423
dne 11424
intro 11425
intro 11426
gen 11427
gen 11428
gen 11429
gen 11430
mp 145 11263 11431
intro 11432
= 5960 17
spec 10323 8 889
+ 364 18
= 11436 1
= 11436 13
= 1 2839
subst 11439 2180 112 889 3018
refl 112
law 11441
subst 7381 112 2180 11440 11442
+ 1 10930
+ 2839 5
= 1 11445
= 11445 1
+ 3225 5
= 11448 1
+ 5 4286
spec 32 127 2526
+ 17 475
= 11452 25
spec 5726 1 5727
refl 5961
law 11455
subst 11453 128 4286 11454 11456
+ 3225 1
+ 17 1724
= 11458 11459
spec 2541 127 2542
spec 11460 1 11461
subst 11449 5961 11450 11457 11462
subst 11449 11450 11444 11451 11463
= 11445 13
spec 5726 5 5727
refl 6269
law 11467
subst 11465 2180 10930 11466 11468
subst 11447 10939 11444 11464 11469
subst 11446 6269 11444 11470 11468
+ 127 13
+ 364 2481
= 11473 1
+ 5 2839
= 11475 8
refl 11337
law 11477
subst 11476 2180 10930 11466 11478
all 11312
spec 34 127 889
spec 11480 1 11481
spec 5951 5 11482
subst 11474 11337 11444 11479 11483
= 11436 1724
refl 5960
law 11486
subst 11485 8 13 2509 11487
subst 11437 11472 11444 11484 11488
subst 11437 11444 6269 11471 11489
subst 11438 2180 112 11443 11490
subst 11437 113 17 10999 11491
mp 11434 11435 11492
intro 11493
mp 10325 889 11494
intro 11495
gen 11496
mp 116 889 11497
intro 11498
dne 11499
mp 5003 889 11500
intro 11501
gen 11502
mp 116 889 11503
intro 11504
dne 11505
intro 11506
intro 11507
gen 11508
gen 11509
gen 11510
mp 126 11433 11511
intro 11512
= 8164 1
spec 106 0 889
= 8166 1
subst 11516 5 1 889 8170
mp 11514 11515 11517
intro 11518
intro 11519
gen 11520
gen 11521
mp 111 11513 11522
intro 11523
= 8191 193
spec 100 51 889
= 1 6
subst 11527 193 216 8210 10727
subst 8195 216 193 11528 8193
mp 11525 11526 11529
intro 11530
gen 11531
mp 103 11524 11532
intro 11533
spec 95 1 889
spec 3 1 889
mp 3 11535 11536
intro 11537
gen 11538
mp 98 11534 11539
intro 11540
= 8196 1
spec 90 0 889
mp 11542 11543 8200
intro 11544
gen 11545
mp 93 11541 11546
intro 11547
* 69 193
* 5 193
* 17 11550
= 11549 11551
imp 84 11552
all 11553
* 59 0
* 1 0
* 5 11556
= 11555 11557
ind 84
* 69 0
= 11560 1
* 5 0
* 17 0
= 11563 70
= 1 11562
mul0 1
law 11566
refl 11556
law 11568
subst 11565 11556 0 11567 11569
refl 11562
law 11571
subst 11564 0 11556 11570 11572
= 1 11563
mul0 5
law 11575
subst 11574 11562 0 11576 11572
subst 9726 11562 11557 11573 11577
mul0 59
law 11579
subst 11561 0 11557 11578 11580
mp 11558 11559 11581
* 348 6
= 11583 1
+ 82 69
* 348 5
+ 11586 348
= 11587 1
+ 83 69
+ 8885 348
= 11590 1
+ 59 5
* 17 11592
+ 69 17
* 112 11594
= 11595 238
* 17 6
= 1 11597
mulS 5 1
law 11599
refl 11550
law 11601
subst 11598 11550 11592 11600 11602
refl 11593
law 11604
subst 11596 11592 11550 11603 11605
= 1 11595
+ 69 1
* 112 11608
+ 8885 238
= 11609 11610
spec 6405 59 6406
spec 11611 5 11612
subst 11607 11593 11589 11613 11605
subst 11591 11593 11551 11606 11614
= 11587 7944
refl 11585
law 11617
subst 11616 82 83 889 11618
subst 11588 11589 11551 11615 11619
mulS 69 1
law 11621
subst 11584 11585 11551 11620 11622
intro 11623
gen 11624
mp 11554 11582 11625
gen 11626
gen 11627
mp 87 11548 11628
intro 11629
* 2370 5
= 11631 1
* 1 18
* 5 2370
= 11634 1
+ 7547 64
+ 6177 6201
= 11637 1
+ 70 64
+ 148 6201
+ 148 1
= 11640 11641
spec 66 1 889
spec 65 5 11643
refl 11639
law 11645
subst 11642 64 59 11644 11646
+ 1 6201
= 11637 11648
spec 65 17 11643
refl 11636
law 11651
subst 11649 7547 70 11650 11652
subst 11638 11639 77 11647 11653
* 5 113
+ 6177 59
= 11655 11656
spec 73 17 5599
spec 11657 5 11658
subst 11635 11636 77 11654 11659
* 2370 1
* 1 2370
= 11661 11662
spec 66 18 889
spec 11663 1 11664
subst 11632 11633 77 11660 11665
gen 11666
gen 11667
gen 11668
mp 81 11630 11669
intro 11670
* 17 10751
* 17 193
+ 69 11673
= 11672 11674
imp 72 11675
all 11676
* 5 8196
+ 59 11562
= 11678 11679
ind 72
* 17 8164
= 11682 1
= 69 1
+ 59 0
+ 69 0
= 11686 11608
refl 11685
law 11688
subst 11687 0 11562 11577 11689
= 1 11686
add0 59
law 11692
subst 11691 11685 59 11693 11689
subst 11684 11685 11679 11690 11694
= 11682 70
refl 11678
law 11697
subst 11696 8196 1 8200 11698
subst 11683 59 11679 11695 11699
mp 11680 11681 11700
* 112 10765
= 11702 1
* 17 9
* 112 833
= 11705 1
+ 68 17
* 112 18
+ 11708 112
= 11709 1
+ 71 17
+ 348 148
+ 11712 112
= 11713 1
+ 70 17
+ 69 11715
+ 148 112
+ 348 11717
+ 348 1
= 11718 11719
* 112 6
= 1 11721
mulS 17 1
law 11723
refl 11673
law 11725
subst 11722 11673 11715 11724 11726
refl 11716
law 11728
subst 11720 11715 11673 11727 11729
+ 11712 1
+ 348 11641
= 11731 11732
+ 6172 5
+ 11734 1
+ 6172 8
= 11735 11736
all 11737
spec 23 69 889
spec 11738 70 11739
spec 11733 17 11740
subst 11714 11716 11674 11730 11741
= 11709 3228
refl 11707
law 11744
subst 11743 68 71 889 11745
subst 11710 11711 11674 11742 11746
mulS 17 8
law 11748
subst 11706 11707 11674 11747 11749
= 11702 238
addS 5 1
law 11752
refl 11672
law 11754
subst 11751 10751 9 11753 11755
subst 11703 11704 11674 11750 11756
intro 11757
gen 11758
mp 11677 11701 11759
gen 11760
gen 11761
mp 75 11671 11762
intro 11763
= 11550 9752
imp 65 11765
all 11766
= 11556 48
ind 65
= 11562 1
* 0 5
= 1 11771
spec 49 1 889
refl 48
law 11774
subst 11772 48 0 11773 11775
subst 11770 0 48 11776 11567
mp 11768 11769 11777
= 11597 1
= 11594 1
+ 64 5
* 6 17
= 1 11782
spec 62 1 889
spec 61 5 11784
refl 9752
law 11786
subst 11783 9752 11781 11785 11787
= 11594 42
refl 11592
law 11790
subst 11789 59 64 889 11791
subst 11780 11781 9752 11788 11792
subst 11779 11592 9752 11793 11600
intro 11794
gen 11795
mp 11767 11778 11796
gen 11797
mp 67 11764 11798
intro 11799
* 6 193
+ 11550 193
= 11801 11802
imp 61 11803
all 11804
+ 11556 0
= 9875 11806
ind 61
= 9879 1
+ 11562 0
= 1 11810
add0 11556
law 11812
refl 11806
law 11814
subst 11811 11806 11556 11813 11815
subst 9726 11556 11806 11816 11570
subst 11809 0 11806 11817 9883
mp 11807 11808 11818
* 168 6
= 11820 1
+ 8419 168
= 11822 1
+ 60 6
+ 69 5
+ 11825 168
= 11826 1
+ 60 5
s 11828
+ 11825 17
s 11830
= 11831 1
+ 11592 1
s 11833
+ 11594 5
s 11835
= 11836 1
+ 11592 193
+ 11594 6
= 11839 10753
refl 11838
law 11841
subst 11840 11592 11550 11603 11842
= 1 11839
addS 11592 1
law 11845
subst 11844 11838 11834 11846 11842
subst 11837 11838 11802 11843 11847
= 11831 193
+ 11825 1
+ 11608 5
= 11850 11851
+ 445 1
+ 11719 5
= 11853 11854
all 11855
spec 29 59 889
spec 11856 1 11857
spec 11852 5 11858
refl 11829
law 11860
subst 11849 11828 11833 11859 11861
subst 11832 11834 11802 11848 11862
addS 60 5
law 11864
subst 11827 11829 11802 11863 11865
= 11822 10757
subst 11867 58 60 889 10006
subst 11823 11824 11802 11866 11868
mulS 6 1
law 11870
subst 11821 10004 11802 11869 11871
intro 11872
gen 11873
mp 11805 11819 11874
gen 11875
mp 63 11800 11876
intro 11877
* 51 193
= 11879 193
imp 56 11880
all 11881
* 51 0
= 11883 0
ind 56
mul0 51
law 11886
mp 11884 11885 11887
* 51 6
= 11889 1
+ 55 51
+ 6010 51
= 11892 1
+ 55 0
s 11894
+ 6010 0
s 11896
= 11897 1
s 55
s 6010
= 11900 193
refl 11899
law 11902
subst 11901 55 1 889 11903
= 11897 193
add0 55
law 11906
refl 11895
law 11908
subst 11905 11894 55 11907 11909
subst 11898 11899 193 11904 11910
addS 55 0
law 11912
subst 11893 11895 193 11911 11913
mulS 51 1
law 11915
subst 11890 11891 193 11914 11916
intro 11917
gen 11918
mp 11882 11888 11919
mp 57 11878 11920
intro 11921
= 5545 1
+ 11556 1
+ 11562 5
= 11925 1
= 11925 13
refl 11924
law 11928
subst 11927 11556 0 11567 11929
subst 11926 2 1 11536 11930
mulS 1 0
law 11932
subst 11923 11924 1 11931 11933
gen 11934
mp 54 11922 11935
intro 11936
* 0 193
= 11938 0
imp 49 11939
all 11940
* 0 0
= 11942 0
ind 49
mul0 0
law 11945
mp 11943 11944 11946
* 0 6
= 11948 1
+ 48 0
+ 11771 0
= 11951 1
add0 48
law 11953
subst 11952 48 0 889 11954
mulS 0 1
law 11956
subst 11949 11950 0 11955 11957
intro 11958
gen 11959
mp 11941 11947 11960
mp 50 11937 11961
intro 11962
= 113 25
imp 11964 4283
= 128 8
= 127 5
imp 11966 11967
all 11968
spec 40 17 889
spec 11969 5 11970
spec 11965 1 11971
= 10812 1
spec 14 5 8192
subst 11973 13 8 11974 889
subst 2347 42 8 11975 10848
mp 36 11972 11976
intro 11977
gen 11978
gen 11979
gen 11980
mp 47 11963 11981
intro 11982
+ 17 193
= 11984 10751
imp 11985 37
imp 38 11986
all 11987
= 8164 8196
imp 11989 104
ind 38
subst 11516 8196 1 8200 889
subst 1825 8164 1 11992 10770
intro 11993
mp 11990 11991 11994
= 10808 9
inj 25 8
law 11997
+ 112 6
= 11999 1
subst 12000 10751 9 11753 889
= 1 11999
addS 17 1
law 12003
refl 11984
law 12005
subst 12002 11984 10808 12004 12006
subst 10810 11984 9 12001 12007
mp 11996 11998 12008
mp 36 889 12009
intro 12010
intro 12011
gen 12012
mp 11988 11995 12013
gen 12014
gen 12015
mp 41 11983 12016
intro 12017
+ 112 18
= 12019 1
+ 2370 5
= 12021 1
+ 2481 1
+ 17 112
+ 12024 1
= 12025 6247
spec 2541 17 2542
spec 12026 1 12027
= 12021 13
spec 3229 5 3230
refl 19
law 12031
subst 12029 18 2481 12030 12032
subst 12022 12023 31 12028 12033
= 1 12021
+ 2370 1
= 12036 6246
spec 6271 5 6272
spec 12037 1 12038
subst 12035 19 20 12039 12032
subst 12020 19 31 12034 12040
gen 12041
gen 12042
gen 12043
mp 35 12018 12044
intro 12045
+ 17 13
+ 135 17
= 1 12048
spec 6271 1 6272
spec 2540 5 12050
refl 26
law 12052
subst 12049 26 12047 12051 12053
= 12019 113
refl 20
law 12056
subst 12055 8 13 2509 12057
subst 12020 12047 26 12054 12058
subst 12022 20 26 12059 12039
gen 12060
gen 12061
gen 12062
mp 30 12046 12063
intro 12064
+ 18 193
+ 17 10751
= 12066 12067
imp 21 12068
all 12069
+ 8 0
+ 5 8196
= 12071 12072
ind 21
+ 18 0
= 12075 1
= 18 25
= 1 8164
refl 8196
law 12079
subst 12078 8196 1 8200 12080
subst 12077 1 8196 12081 2470
add0 8
law 12083
subst 12076 8 12072 12082 12084
mp 12073 12074 12085
+ 2370 6
= 12087 1
s 19
s 12021
= 12090 1
s 20
s 12019
= 12093 1
+ 17 9
+ 112 833
= 12096 113
= 1 10765
subst 12098 10751 9 11753 10781
refl 12095
law 12100
subst 12097 9 10751 12099 12101
= 1 12096
addS 17 8
law 12104
subst 12103 12095 12092 12105 12101
subst 12094 12095 12067 12102 12106
= 12090 193
refl 12089
law 12109
subst 12108 19 20 889 12110
subst 12091 12092 12067 12107 12111
addS 18 1
law 12113
subst 12088 12089 12067 12112 12114
intro 12115
gen 12116
mp 12070 12086 12117
gen 12118
gen 12119
mp 24 12065 12120
intro 12121
= 10751 8134
imp 14 12123
all 12124
= 8196 2
ind 14
+ 0 5
= 1 12128
refl 2
law 12130
subst 12129 2 1 11536 12131
subst 11514 1 2 12132 8200
mp 12126 12127 12133
= 833 1
s 13
= 1 8137
spec 11 1 889
spec 10 5 12138
subst 12137 8134 12136 12139 8212
= 833 193
refl 9
law 12142
subst 12141 8 13 889 12143
subst 12135 12136 8134 12140 12144
subst 10766 9 8134 12145 11753
intro 12146
gen 12147
mp 12125 12134 12148
gen 12149
mp 16 12122 12150
intro 12151
+ 6 193
s 10751
= 12153 12154
imp 10 12155
all 12156
+ 193 0
= 12158 8197
ind 10
+ 6 0
= 12161 1
subst 10702 1 8196 12081 10727
add0 193
law 12164
subst 12162 193 8197 12163 12165
mp 12159 12160 12166
+ 168 6
= 12168 1
s 7
s 8140
= 12171 1
s 9
s 833
= 12174 193
refl 12173
law 12176
subst 12175 9 10751 12099 12177
= 12171 193
refl 12170
law 12180
subst 12179 7 9 889 12181
subst 12172 12173 12154 12178 12182
addS 6 1
law 12184
subst 12169 12170 12154 12183 12185
intro 12186
gen 12187
mp 12157 12167 12188
gen 12189
mp 12 12152 12190
intro 12191
+ 0 193
= 12193 193
imp 3 12194
all 12195
+ 0 0
= 12197 0
ind 3
add0 0
law 12200
mp 12198 12199 12201
+ 0 6
= 12203 1
s 2
s 12128
= 12206 193
refl 12205
law 12208
subst 12207 2 1 889 12209
addS 0 1
law 12211
subst 12204 12205 193 12210 12212
intro 12213
gen 12214
mp 12196 12202 12215
mp 4 12192 12216"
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
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n8 : Nat, (((n5 + n8) = n6) → False)) → False)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))))))))))))) → (∃ n8 : Nat, ((n5 + n8) = n6)))))))))))))))) :=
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
